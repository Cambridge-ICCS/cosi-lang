{-# LANGUAGE ViewPatterns #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ImplicitParams #-}
{-# LANGUAGE OrPatterns #-}

module Lang.Types where

import Lang.Syntax
import Lang.PrettyPrint
import Lang.Substitution
import Lang.Kinding
import Lang.Primitives
import Lang.Descriptions
import Lang.TypeHelpers
import Lang.TypeError
import Data.List (intercalate)
import Control.Monad (foldM)
import qualified Data.Map as Map
import qualified Data.Set as Set

import Data.Maybe (isJust)
import Data.Either (isRight)
import Data.Bifunctor (first)

-- | Collect the type constructors declared by the (top-level) class
-- declarations, to augment open types, before type checking. Returns the
-- given type constructors extended with the newly declared ones.
--
-- The class names are ignored (could be `_`)
-- TODO: think about whether want something else with class names later
buildTypes :: TypeConstructors -> Program p -> Either TypeError TypeConstructors
buildTypes inScope defs = do
  members <- concat <$> sequence [ classMembers kind cs | ClassDef _ kind cs <- defs ]
  foldM declare inScope members
  where
    classMembers kind cs
      -- Check that this is even an 'open' type
      | kind `notElem` openKinds = Left $ ClosedKindExtension kind
      | otherwise                = mapM (member kind) cs
    -- Check that we are building constructors that actually match the head class
    member kind (c, k)
      | k /= kind = Left $ ClassMemberKindMismatch c kind k
      | otherwise = Right (c, k)
    -- Add a constructor, rejecting one already declared at the same kind. The
    -- same name at a different kind is deliberately not checked.
    declare tcs (c, k)
      | Map.lookup c tcs == Just k = Left $ ConstructorRedeclared c k
      | otherwise                  = Right (Map.insert c k tcs)

-- Infer the type of an entire program, given the typing context of anything
-- it imports
--
-- Statements are checked following PurePy's statement judgement: each
-- statement has a static outcome ('Outcome'), either falling through to the
-- next statement with an updated scope, or definitely returning. The scope
-- tracks, for each variable, whether it is definitely assigned, or has been
-- declared (`x : T`) but is definitely or possibly unassigned.
typeCheckProgram :: HasTypeConstructors => Context -> Program 'Desugared -> Either TypeError (Context, Type 0)
typeCheckProgram imported = typeCheckProgram' imported (imported ++ builtInFunctions) -- puts builtInFunctions in scope for type checking

-- | Type check a program given the names it imports, in a context of those
-- and the built-ins. As in PurePy, the imported names are bound by the
-- module's scope, so cannot be redeclared, whereas a built-in is not bound by
-- the module, so a declaration may shadow it.
typeCheckProgram' :: HasTypeConstructors => Context -> Context -> Program 'Desugared -> Either TypeError (Context, Type 0)
typeCheckProgram' imported gamma program = do
  let scope0 = Scope { vars      = [ (x, (ty, Assigned)) | (x, ty) <- firstOccurrences gamma ]
                     , boundHere = Map.fromList [ (x, Imported) | (x, _) <- imported ] }
  (outcome, returnTy) <- checkBlock Nothing scope0 program
  case (outcome, returnTy) of
    -- A top-level `return` gives the program's type
    (Returns scope, Just ty) -> return (assignedContext scope, ty)
    -- Falling through: fall back to `it`, else Unit
    (Falls scope, Nothing) ->
      case lookup "it" (assignedContext scope) of
        Just ty -> return (assignedContext scope, ty)
        Nothing -> return (assignedContext scope, tyCon0 "Unit")
    -- Some, but not all, paths through the program return
    (_, Just ty) -> Left $ TypeMismatch { expected = ty, actual = tyCon0 "Unit" }
    (Returns scope, Nothing) -> return (assignedContext scope, tyCon0 "Unit")

-- | Whether a variable in scope is assigned: definitely, or (when it has been
-- declared) definitely not, or only on some paths to the current statement.
-- With a type, these are PurePy's context entries τ, DU τ and PU τ.
data Assignment = Assigned | DefinitelyUnassigned | PossiblyUnassigned
  deriving (Eq, Show)

-- | How a name came to be bound by the scope that binds it
data Binder = Imported | Parameter | Local
  deriving (Eq, Show)

-- | The variables in scope at a statement, and the names bound by the scope
-- itself (the body of the enclosing function, or the module)
data Scope = Scope
  { -- Each variable in scope, at most once, with its type and whether it is
    -- assigned. This is path-sensitive: the branches of a conditional each
    -- start from the scope before it, and are merged afterwards.
    vars      :: [(Identifier, (Type 0, Assignment))]
    -- The names bound by this scope so far, on any path (including the other
    -- branches of an enclosing conditional): its imports or parameters, and
    -- the names it declares, assigns or defines. This only grows, and a
    -- declaration cannot rebind these names.
  , boundHere :: Map.Map Identifier Binder
  }

-- A simple context maps vars to types (i.e., filters out assignment info)
type Context = [(Identifier, Type 0)]

-- | The assigned variables of a scope, as a context for checking expressions
assignedContext :: Scope -> Context
assignedContext scope = [ (x, ty) | (x, (ty, Assigned)) <- vars scope ]

-- | Bind a variable in a scope, shadowing any existing binding of it
bindVar :: Identifier -> Type 0 -> Assignment -> Scope -> Scope
bindVar v ty a scope =
  scope { vars      = (v, (ty, a)) : filter ((/= v) . fst) (vars scope)
        , boundHere = Map.insertWith (\_new old -> old) v Local (boundHere scope) }

-- | Keep only the first binding of each name in a context (the one that
-- 'lookup' finds)
firstOccurrences :: [(Identifier, a)] -> [(Identifier, a)]
firstOccurrences = go Set.empty
  where go _ [] = []
        go seen ((x, a):rest)
          | x `Set.member` seen = go seen rest
          | otherwise           = (x, a) : go (Set.insert x seen) rest

-- | The scope that a statement's outcome leaves
outcomeScope :: Outcome -> Scope
outcomeScope (Falls scope)   = scope
outcomeScope (Returns scope) = scope

-- | Static outcome of a statement: control either falls through to the next
-- statement, with the scope after the statement, or definitely returns (with
-- the scope at the `return`, which matters only at the top level)
data Outcome = Falls Scope | Returns Scope

-- | The type that `return` statements check against: the declared return type
-- of the enclosing function, or else the type synthesised for the first
-- `return` (Nothing until one is seen)
type ReturnTy = Maybe (Type 0)

-- | Check a block of statements in sequence (rule seq)
checkBlock :: HasTypeConstructors => ReturnTy -> Scope -> [Def 'Desugared] -> Either TypeError (Outcome, ReturnTy)
checkBlock returnTy scope [] = return (Falls scope, returnTy)
checkBlock returnTy scope (def:defs) = do
  (outcome, returnTy') <- checkStmt returnTy scope def
  case (outcome, defs) of
    (Falls scope', _)  -> checkBlock returnTy' scope' defs
    (Returns _, [])    -> return (outcome, returnTy')
    -- Statements after one that definitely returns can never run
    (Returns _, def':_) -> Left $ maybe id Located (defPos def') UnreachableStatement

-- | Check a single statement, giving its static outcome
checkStmt :: HasTypeConstructors => ReturnTy -> Scope -> Def 'Desugared -> Either TypeError (Outcome, ReturnTy)

-- Declaration of a variable, without assigning it (rule declare)
checkStmt returnTy scope (Declare v ty) = do
  alreadyDeclared v scope
  (ty', _) <- synthKind ty
  ty'' <- normaliseType ty'
  -- Any existing binding of the name (from an enclosing scope) is shadowed
  return (Falls (bindVar v ty'' DefinitelyUnassigned scope), returnTy)

-- Definition with a type signature (rule declare-assign)
checkStmt returnTy scope (ValDef (VarLhs v (Just ty)) e) = do
  annotateWith (exprPos e) (alreadyDeclared v scope)
  -- Synthesise the kind (which will elaborate the type)
  (ty', _) <- synthKind ty
  -- Normalise the type (helps with equality and coherence); this can
  -- fail (e.g. descriptor conflicts) so locate errors at the definition
  ty'' <- annotateWith (exprPos e) (normaliseType ty')
  ()   <- inScope scope $ check (assignedContext scope) e ty''
  return (Falls (bindVar v ty'' Assigned scope), returnTy)

-- Definition without a type signature: either the assignment of a
-- declared variable (rule assign), or (as a cosi extension) a definition
-- whose type is inferred
checkStmt returnTy scope (ValDef (VarLhs v Nothing) e) =
  case lookup v (vars scope) of
    Just (ty, a) | a /= Assigned -> do
      ()  <- inScope scope $ check (assignedContext scope) e ty
      return (Falls (bindVar v ty Assigned scope), returnTy)
    _ -> do
      ty <- inScope scope $ synth (assignedContext scope) e
      return (Falls (bindVar v ty Assigned scope), returnTy)

-- Function definition
checkStmt returnTy scope (FunDefElaborated v typeParams params optionalReturnTy body) = do
  params' <- traverse elaborateParameter params
  elaboratedReturnTy <-
     case optionalReturnTy of
      Nothing -> return Nothing
      Just ty -> Just <$> checkKind ty type0
  -- The body is a new scope, binding the parameters, which sees the variables
  -- of the enclosing scope (those not assigned yet remain unassigned in the
  -- body, since a function closes over the values in scope at its definition)
  let paramNames = map fst params'
      bodyScope  = Scope
        { vars      = [ (x, (ty, Assigned)) | (x, ty) <- params' ]
                      ++ filter ((`notElem` paramNames) . fst) (vars scope)
        , boundHere = Map.fromList [ (x, Parameter) | x <- paramNames ] }
  (outcome, bodyReturnTy) <- checkBlock elaboratedReturnTy bodyScope body
  resultType <-
    case (outcome, bodyReturnTy) of
      (Returns _, Just ty) -> return ty
      -- Fell through without a `return`, and has no declared return type:
      -- it's Unit (must not fall back to an enclosing `it`)
      (Falls _, Nothing)   -> return (tyCon0 "Unit")
      -- Fell through (on some path), but declares (or elsewhere returns)
      -- a type: that's a type error, not a silent Unit
      (Falls _, Just ty)   -> Left $ TypeMismatch { expected = ty, actual = tyCon0 "Unit" }
      (Returns _, Nothing) -> return (tyCon0 "Unit")
  -- Generalise over the function's declared type parameters
  let funTy  = FunTy (map snd params') resultType
      polyTy = foldr Forall funTy typeParams
  return (Falls (bindVar v polyTy Assigned scope), returnTy)
  where
    elaborateParameter (name, ty) = do
      ty' <- checkKind ty type0
      return (name, ty')

-- Return (rule return): if there is no type to check against yet, then we must
-- infer, and later returns check against the inferred type
checkStmt returnTy scope (Return e) =
  case returnTy of
    Nothing -> do
      ty <- inScope scope $ synth (assignedContext scope) e
      return (Returns scope, Just ty)
    Just ty -> do
      _ <- inScope scope $ check (assignedContext scope) e ty
      return (Returns scope, Just ty)

-- Conditional (rules if, if-else): each guard is a boolean, and the outcomes
-- of the branches are merged; with no `else`, the empty else block merges in
-- the scope before the conditional
checkStmt returnTy scope (IfDef branches els) = do
  mapM_ (checkGuard . fst) branches
  (outcomes, returnTy', bound) <- checkBranches returnTy (boundHere scope) (map snd branches ++ [els])
  outcome <- annotateWith (defPos (IfDef branches els)) (mergeOutcomes scope outcomes)
  -- The names bound by any branch stay bound in the enclosing scope
  return (withBound bound outcome, returnTy')
  where
    checkGuard guard = do
      ty <- inScope scope $ synth (assignedContext scope) guard
      case isGradableBooleanType ty of
        Just _  -> return ()
        Nothing -> annotateWith (exprPos guard) (Left $ ExpectingBooleanType ty)
    -- Check each branch from the scope before the conditional, threading
    -- through the type that returns check against, and the names bound so
    -- far (so that two branches cannot both declare a name)
    checkBranches rt bound [] = return ([], rt, bound)
    checkBranches rt bound (block:blocks) = do
      (outcome, rt') <- checkBlock rt (scope { boundHere = bound }) block
      (outcomes, rt'', bound') <- checkBranches rt' (boundHere (outcomeScope outcome)) blocks
      return (outcome : outcomes, rt'', bound')
    withBound bound (Falls s)   = Falls (s { boundHere = bound })
    withBound bound (Returns s) = Returns (s { boundHere = bound })

checkStmt returnTy scope _ = return (Falls scope, returnTy)

-- | A variable may be declared only once in a scope, and not once it has
-- otherwise been bound by the scope (e.g. assigned, as a parameter, or by an
-- import)
alreadyDeclared :: Identifier -> Scope -> Either TypeError ()
alreadyDeclared v scope =
  case Map.lookup v (boundHere scope) of
    Just Imported -> Left $ ImportedNameRedeclared v
    Just _        -> Left $ VariableAlreadyDeclared v
    Nothing       -> Right ()

-- | Explain the use of a variable that is not found in the context of
-- assigned variables but is in scope, as the use of an unassigned variable
inScope :: Scope -> Either TypeError a -> Either TypeError a
inScope scope = first explain
  where
    explain err@(VariableNotFound x) =
      case lookup x (vars scope) of
        Just (_, a) | a /= Assigned -> UnassignedVariable x (a == PossiblyUnassigned)
        _                           -> err
    explain (Located p err)                    = Located p (explain err)
    explain (ChainedError err1 err2)           = ChainedError (explain err1) (explain err2)
    explain (ExplicitSignatureCheckFailure t err) = ExplicitSignatureCheckFailure t (explain err)
    explain (BinaryOperatorTypeError op err)   = BinaryOperatorTypeError op (explain err)
    explain (UnaryOperatorTypeError op err)    = UnaryOperatorTypeError op (explain err)
    explain err = err

-- | Merge the outcomes of the branches of a conditional, given the scope
-- before it. Branches that definitely return do not contribute (they are the
-- unit of merging); if all of them return, so does the conditional.
mergeOutcomes :: Scope -> [Outcome] -> Either TypeError Outcome
mergeOutcomes scope0 outcomes =
  case [ scope | Falls scope <- outcomes ] of
    []     -> return (Returns scope0)
    scopes -> Falls <$> mergeScopes scope0 scopes

-- | Merge the scopes after the branches of a conditional that fall through,
-- given the scope before the conditional (PurePy's merge of contexts). A
-- variable is definitely assigned after the conditional if it is so after
-- every branch, and definitely unassigned if it is so after every branch;
-- otherwise (including when some branch does not bind it at all) it is
-- possibly unassigned. The branches must agree on the type of a variable.
mergeScopes :: Scope -> [Scope] -> Either TypeError Scope
mergeScopes scope0 scopes = do
  merged <- mapM mergeVar changed
  return scope0
    { vars = merged ++ filter ((`notElem` changed) . fst) (vars scope0) }
  where
    -- the variables whose entry is changed by some branch
    changed = firstNames [ x | s <- scopes, (x, _) <- vars s
                             , any (\s' -> lookup x (vars s') /= lookup x (vars scope0)) scopes ]
    firstNames = map fst . firstOccurrences . map (\x -> (x, ()))

    mergeVar x = do
      -- the entry for x after each branch, if it binds x
      let entries = map (lookup x . vars) scopes
      ty <- case [ t | Just (t, _) <- entries ] of
        []       -> Left $ VariableNotFound x -- impossible: x is changed
        (t:rest) -> mapM_ (agree x t) rest >> return t
      let assignment
            | all (== Just Assigned) (map (fmap snd) entries)             = Assigned
            | all (== Just DefinitelyUnassigned) (map (fmap snd) entries) = DefinitelyUnassigned
            | otherwise                                                    = PossiblyUnassigned
      return (x, (ty, assignment))

    agree x t1 t2 =
      case typeEquality t1 (IsSpec t2) of
        Right () -> Right ()
        Left _   -> Left $ BranchTypeMismatch x t1 t2


{-

Bidirectional checking
*********************************
G |- e <= A    check a term has a type
**********************************
-}

check :: HasTypeConstructors => Context -> Expr -> Type 0 -> Either TypeError ()
check gamma e ty = annotateWith (exprPos e) (check_ gamma e ty)

check_ :: HasTypeConstructors => Context -> Expr -> Type 0 -> Either TypeError ()

check_ gamma (Var x) ty =
  case lookup x gamma <|> lookup x dataConstructors of
    Nothing -> Left $ VariableNotFound x
    Just t ->
      case typeSubsumption t (IsSpec ty) of
        Right () -> Right ()
        Left err -> Left $ TypeCheckFailure t ty (let ?srcFile = "" in errorToString err)

check_ gamma (NumFloat n) ty =
  case isGradableNumericType ty of
    Just (base, _, d) | base == "Float" -> normalisationByEvaluation d >> checkScalarValue (rationalOfFloat n) d
    _ -> Left $ TypeCheckFailure (floatTy unitDescription) ty "Expecting Float type."

check_ gamma (NumInteger n) ty =
  case isGradableNumericType ty of
    Just (base, _, d) | base == "Integer" -> normalisationByEvaluation d >> checkScalarValue (fromInteger n) d
    _ -> Left $ TypeCheckFailure (integerTy unitDescription) ty "Expecting Integer type."

check_ gamma (StringConst _) ty =
  case isGradableType ty of
    Just (base, _, d) | base == "String" -> normalisationByEvaluation d >> Right ()
    _ -> Left $ TypeCheckFailure (integerTy unitDescription) ty "Expecting String type."

check_ gamma (Sig e tyA) ty =
  case checkKind tyA type0 of
    Left err -> Left err
    Right tyA' ->
      case typeSubsumption tyA' (IsSpec ty) of
        Right () -> check_ gamma e tyA'
        Left err -> Left $ TypeCheckFailure tyA' ty (let ?srcFile = "" in errorToString err)

{--

G, x : A |- e <= B
--------------------------- abs
G |- (\x -> e) <= A -> B

-}
-- Curry/Church style, mixed per-parameter. A n-ary function type can be
-- matched either by one fully-applied abstraction or by nested abstractions
-- taking fewer parameters at a time (currying).
check_ gamma (Abs params expr) (FunTy tyAs tyB)
  | length params <= length tyAs = do
      let (tyAsHere, tyAsRest) = splitAt (length params) tyAs
      typedParams <- checkAbsParams params tyAsHere
      let remainingTy = if null tyAsRest then tyB else FunTy tyAsRest tyB
      check (typedParams ++ gamma) expr remainingTy
  | otherwise = Left $ ContextualError "Function abstraction has the wrong number of arguments"

check_ gamma (Pair e1 e2) (ProdTy t1 t2) = do
  check gamma e1 t1
  check gamma e2 t2

check_ gamma (ArrayLit es) (TyApp (TyCon _ "array") [elemTy]) =
  mapM_ (\e -> check gamma e elemTy) es -- check each element is the same type as the array's element type

-- A numeric expression built only from literals is itself a literal, so it
-- can be checked at any numeric type, e.g. x : Float[Unit[s] & Point] = 3.0 * 2.0
check_ gamma e ty@(isGradableNumericType -> Just (_, _, desc))
  | isCompound e, Just c <- constantScalar e =
      normalisationByEvaluation desc >> checkScalarValue c desc
  where
    isCompound (BinOp {}) = True
    isCompound (UnOp {})  = True
    isCompound _          = False

-- Operators have their type synthesised from their operands and compared
check_ gamma e@(BinOp {}) ty = synth gamma e >>= \ty' -> typeSubsumption ty' (IsSpec ty)
check_ gamma e@(UnOp {})  ty = synth gamma e >>= \ty' -> typeSubsumption ty' (IsSpec ty)

check_ gamma (ArrayLit _) ty = Left $ ExpectingArrayType ty

check_ gamma (Pair _ _) t = Left $ NonProductTypeToPair t

check_ gamma (Fst e) t =
  case synth gamma e of
    Right (ProdTy t1 t2) -> typeSubsumption t1 (IsSpec t)
    _ -> Left $ ExpectingProductType e t

check_ gamma (Snd e) t =
  case synth gamma e of
    Right (ProdTy t1 t2) -> typeSubsumption t2 (IsSpec t)
    _ -> Left $ ExpectingProductType e t

check_ gamma (Case e (x,e1) (y,e2)) t =
  case synth gamma e of
    Right (SumTy t1 t2) -> do
      check ([(x,t1)] ++ gamma) e1 t
      check ([(y,t2)] ++ gamma) e2 t
    Right _ -> Left $ ExpectingSumType e
    Left err -> Left err

check_ gamma (Cond e1 e2_guard e3) t = do
  case synth gamma e2_guard of
    Right (isGradableBooleanType -> Just _) -> do
      check gamma e1 t
      check gamma e3 t
    Right ty -> Left $ ExpectingBooleanType ty
    Left err -> Left err

{--

G |- e => A'   A' <: A
--------------------------- synthCheck
G |- e <= A

--}

check_ gamma expr tyA =
  case synth gamma expr of
    Left err -> Left $ ChainedError err (CannotSynthType expr)
    Right tyA' ->
      case typeSubsumption tyA' (IsSpec tyA) of
        Right () -> Right ()
        Left err -> Left $ ChainedError err (TypeMismatch tyA tyA')

{-
Bidirectional synthesis
**********************************
 G |- e => A    synth
**********************************
-}

synth :: HasTypeConstructors => Context -> Expr -> Either TypeError (Type 0)
synth gamma e = annotateWith (exprPos e) (synth_ gamma e)

synth_ :: HasTypeConstructors => Context -> Expr -> Either TypeError (Type 0)

{-

(x : A) in G
--------------- var
G |- x => A

-}

synth_ gamma (Var x) =
 case lookup x gamma of
    Just ty -> Right ty
    Nothing ->
        case lookup x dataConstructors of
          Just ty -> Right ty
          Nothing -> Left $ VariableNotFound x

synth_ gamma (Let x e1 e2) = do
  ty1 <- synth gamma e1
  synth ((x, ty1) : gamma) e2


{-

The following is a special form of (app) which
is useful for doing top-level definitions in our style,
which are of the form (\x -> e) (e' : A).

This is equivalent to combining the synthesis for general
application (below, (app) rule) with the synthesis rule we can have
if we have Church-style syntax

      G, x : A |- e => B
      -------------------------------------- abs-Church
      G |- (\(x : A) -> e) => A -> B

i.e., we know we have a signature for the argument.

-}

-- app (special for form of top-level definitions)
synth_ gamma (App (Abs [(x, Nothing)] e1) [Sig e2 tyA]) =
  case checkKind tyA type0 of
    Left err -> Left err
    Right tyA ->
      case check gamma e2 tyA of
        Right () -> synth ((x, tyA) : gamma) e1
        Left err -> Left err


-- abs-Church (actually rule)
synth_ gamma (Abs params e)
  | all (isJust . snd) params = do
      typedParams <- traverse elaborateAbsParam params
      tyB <- synth (typedParams ++ gamma) e
      Right (FunTy (map snd typedParams) tyB)
  | otherwise = Left $ CannotSynthType (Abs params e)
  where
    elaborateAbsParam (x, Just tyA) = do
      tyA' <- checkKind tyA type0
      return (x, tyA')
    elaborateAbsParam (_, Nothing) = Left $ CannotSynthType (Abs params e)

-- Type checking e[args]: either a type specialisation (id[Float[1]])
-- or an array subscript (xs[0]). Decide by looking at the type of e.
synth_ gamma (Index e args) = do
  ty <- synth gamma e
  case ty of
    -- e is polymorphic: the args are types (e.g. id[Float[1]], or Quantity[Angle]])
    Forall _ _ -> do
      tys  <- traverse exprToType args
      tys' <- traverse (`checkKind` type0) tys
      applyTypeArgs ty tys' -- apply the type arguments to the polymorphic type

    -- e is an array: the arg is a position (e.g. xs[0])
    TyApp (TyCon _ "array") [elemTy] ->
      case args of
        [i] -> do
          check gamma i (tyCon0 "int")
          return elemTy
        _ -> Left $ ArrayIndexArity (length args)

    -- anything else can't be indexed (e.g. xs[0] where xs : Float[1])
    _ -> Left $ ExpectingIndexableType ty
  where
    applyTypeArgs ty [] = Right ty -- E.g. id[] is valid, and just returns the polymorphic type
    applyTypeArgs (Forall alpha tau) (t:ts) =
      applyTypeArgs (substituteType tau (alpha, t)) ts -- 
    applyTypeArgs ty (_:_) = Left $ ExpectingPolymorphicType ty

{-

  G |- e1 => A -> B    G |- e2 <= A
  ----------------------------------- app
  G |- e1 e2 => B

-}

-- special case primitive: sqrt
-- infer the argument's description and halve every exponent in it,
-- e.g. an argument described by [M^2] yields a result described by [M]
synth_ gamma (App (Var "sqrt") [e]) = do
  t <- synth gamma e
  case isGradableNumericType t of
    Just ("Float", gradeType, d) -> do
      d' <- normalisationByEvaluation (ExponentTy d 0.5)
      Right $ TyApp (ImplicitTyApp (tyCon0 "Float") gradeType) [d']
    _ -> Left $ ContextualError $ "sqrt expects a Float argument but got " <> pprint t

-- special case primitives: sin, cos, tan
-- the argument must be dimensionless and, if it has a kind of quantity,
-- that quantity must be Angle; the result drops the Angle quantity,
-- e.g. an argument described by [Unit[1] & Quantity[Angle]] yields [Unit[1]]
synth_ gamma (App (Var f) [e]) | f `elem` ["sin", "cos", "tan"] = do
  t <- synth gamma e
  case isGradableNumericType t of
    Just ("Float", _, d) -> do
      assert (not (descriptionHasAffine d) || descriptionIsScalar d || descriptionAffineWeight d == Just 0) $
        ContextualError $ f <> " cannot be applied to an affine-space (Point/Vector) value " <> pprint t
      units      <- descriptionComponent "Unit" d
      dimensions <- descriptionComponent "Dimension" d
      quantity   <- descriptionComponent "Quantity" d
      assert (units `absentOrEqual` [unitTy (tyCon0 "1")] && dimensions `absentOrEqual` [dimensionTy (tyCon0 "1")]) $
        ContextualError $ f <> " expects a dimensionless argument but got " <> pprint t
      assert (quantity `absentOrEqual` [quantityTy (tyCon0 "1"), angleQuantity]) $
        ContextualError $ f <> " expects an argument of quantity Angle but got " <> pprint t
      d' <- dropDescriptionComponent "Quantity" d
      floatWithDescription d'
    _ -> Left $ ContextualError $ f <> " expects a Float argument but got " <> pprint t

-- special case primitive: atan2
-- both arguments must have the same type; the result is their ratio
-- (so units and dimensions cancel) with quantity Angle, i.e.,
--   atan2 : Float[d] -> Float[d] -> Float[d/d & Quantity[Angle]]
-- Vector components are fine, but a Point has no meaningful direction
synth_ gamma (App (Var "atan2") [e1, e2]) = do
  t <- synth gamma e1
  () <- check gamma e2 t
  case isGradableNumericType t of
    Just ("Float", _, d) -> do
      assert (not (descriptionIsPoint d)) $
        ContextualError $ "atan2 cannot be applied to Points (only Vectors) but got " <> pprint t
      d' <- dropAffine d
      ratio <- dropDescriptionComponent "Quantity" (ProdTy d' (reciprocalType d'))
      floatWithDescription (WithTy ratio angleQuantity)
    _ -> Left $ ContextualError $ "atan2 expects Float arguments but got " <> pprint t

-- TODO: will go away once we have more powerful first-class polymorphism
-- with row polymorphism
synth_ gamma (App (Var "to_SI") [e]) = do
    t <- synth gamma e
    case isGradableNumericType t of
      Just ("Float", _, d) -> do
        d' <- normalisationByEvaluation (TyApp (tyCon0 "SI") [d])
        -- Re-elaborate `Float[d']` so that its grade kind is computed from the
        -- new description (as for a source annotation), rather than patched
        (t', _) <- synthKind (TyApp (tyCon0 "Float") [d'])
        Right t'
      _ -> Left $ ContextualError $ "to_SI expects a Float argument but got " <> pprint t

-- The inverse of to_SI: forget an SI unit in favour of its dimension
synth_ gamma (App (Var "from_SI") [e]) = do
    t <- synth gamma e
    case isGradableNumericType t of
      Just ("Float", _, d) -> do
        d' <- normalisationByEvaluation (TyApp (tyCon0 "FromSI") [d])
        (t', _) <- synthKind (TyApp (tyCon0 "Float") [d'])
        Right t'
      _ -> Left $ ContextualError $ "from_SI expects a Float argument but got " <> pprint t

synth_ gamma (App (Var "fill") [n, x]) = do
  check gamma n (tyCon0 "int")
  t <- synth gamma x
  Right (TyApp (tyCon0 "array") [t])

synth_ gamma (App (Var "len") [xs]) = do
  t <- synth gamma xs
  case t of
    TyApp (TyCon _ "array") [_] -> Right (tyCon0 "int")
    _ -> Left $ ExpectingArrayType t

synth_ gamma (App (Var "max") [xs]) = do
  t <- synth gamma xs
  case t of
    TyApp (TyCon _ "array") [elemTy] -> Right elemTy
    _ -> Left $ ExpectingArrayType t

synth_ gamma (App (Var "min") [xs]) = do
  t <- synth gamma xs
  case t of
    TyApp (TyCon _ "array") [elemTy] -> Right elemTy
    _ -> Left $ ExpectingArrayType t

synth_ gamma (App (Var "sum") [xs]) = do
  t <- synth gamma xs
  case t of
    TyApp (TyCon _ "array") [ty] -> do
      assert (isJust $ isGradableNumericType ty) (ExpectingNumericType ty) -- Confirm that it's a numeric type. If not, prints error message
      Right ty
    _ -> Left $ ExpectingArrayType t

synth_ gamma (App e1 es) =
  -- Synth the left-hand side
  case synth gamma e1 of
    Right (FunTy tys tyB) -> do
      checkArguments gamma es tys
      Right tyB

    Right t ->
      Left $ ExpectingFunctionType e1 t

    Left err -> Left err

-- PCF rules
synth_ gamma Zero =
  Right natTy

synth_ gamma Succ =
  Right (FunTy [natTy] natTy)

synth_ gamma (ArrayLit []) =
  Right (TyApp (tyCon0 "array") [tyCon0 "float"])

synth_ gamma (ArrayLit (e:es)) = do
  t <- synth gamma e -- Get the type of the first element
  mapM_ (\e' -> check gamma e' t) es -- Confirm the rest of the elements have the same type
  Right (TyApp (tyCon0 "array") [t]) -- Create the array type with the element type

synth_ gamma (Pair e1 e2) =
  case synth gamma e1 of
    Right t1 ->
      case synth gamma e2 of
        Right t2 -> Right (ProdTy t1 t2)
        Left err -> Left err
    Left err -> Left err

synth_ gamma (Fst e) =
  case synth gamma e of
    Right (ProdTy t1 t2) -> Right t1
    Right t -> Left $ ExpectingProductType e t
    Left err -> Left err

synth_ gamma (Snd e) =
  case synth gamma e of
    Right (ProdTy t1 t2) -> Right t2
    Right t -> Left $ ExpectingProductType e t
    Left err -> Left err

synth_ gamma (Case e (x,e1) (y,e2)) =
  case synth gamma e of
    Right (SumTy t1 t2) -> (
      case synth ([(x,t1)] ++ gamma) e1 of
        Right t ->
          case check ([(y,t2)] ++ gamma) e2 t of
            Right () -> Right t
            Left err -> Left err
        Left err -> do
          t <- synth ([(y,t2)] ++ gamma) e2
          case check ([(x,t1)] ++ gamma) e1 t of
            Right () -> Right t
            Left err -> Left err
      )
    Right t -> Left $ ExpectingSumType e
    Left err -> Left $ err

synth_ gamma (NumFloat n) =
  Right (floatTy unitDescription)

synth_ gamma (NumInteger n) =
  Right (integerTy unitDescription)

synth_ gamma (Lift e d) = do
  -- Infer the descriptor argument and ensure its kind lives in the Descriptor sort
  -- (e.g. UoM, KoQ, or a composed descriptor kind).
  (d', kd) <- synthKind d
  _ <- checkSort kd desc2

  -- A scalar of known value, Scalar[w], can only be given to a constant of
  -- that value (a Point or Vector can be given to anything, since their
  -- values are not fixed by their weights)
  case descriptionAffine d' of
    Just (Scalar w) ->
      case constantScalar e of
        Just c  -> checkScalarValue c d'
        Nothing -> Left $ ContextualError $ "Only a constant can be labelled with the scalar type "
                     <> pprint (scalarDescription w) <> ", since its value must be " <> pprint (TyRat w)
    _ -> Right ()

  -- Infer the expression being lifted; lift only applies to Float-indexed values.
  t <- synth gamma e
  case isGradableType t of
    Just (baseType, _, d1) ->
          -- Lift from T[D1] to T[D1 & D]. If descriptor normalisation fails,
          -- treat that as an invalid lift (e.g. conflicting overlapping keys).
          case normalisationByEvaluation (WithTy d1 d') of
            Left err -> Left err
            Right lifted -> do
              (lifted', liftedKind) <- synthKind lifted
              Right $ TyApp (ImplicitTyApp (tyCon0 baseType) liftedKind) [lifted']
    _ -> Left $ ContextualError $ "lift expects a gradable type but got " <> pprint t

synth_ gamma (StringConst _) =
  Right (tyCon0 "str")

synth_ gamma (UnOp op e) =
  case op of
    UnOpNegate -> do
      t <- synth gamma e
      case isGradableNumericType t of
        Nothing -> Left (ExpectingNumericType t)
        Just (baseType, gradeType, d) -> do
          d' <- normalisationByEvaluation (NegTy d)
          Right $ TyApp (ImplicitTyApp (tyCon0 baseType) gradeType) [d']
    UnOpNot -> do
      t <- synth gamma e
      assert (isJust $ isGradableBooleanType t) (ExpectingBooleanType t)
      Right t

synth_ gamma (BinOp op e1 e2) | op `elem` [BinOpAnd, BinOpOr] = do
  -- Synth both sides
  t1 <- synth gamma e1
  t2 <- synth gamma e2
  -- Check that we have gradable boolean types
  (baseType1, desc1, g1) <- tryM (isGradableBooleanType t1) (Left $ ExpectingBooleanType t1)
  (baseType2, desc2, g2) <- tryM (isGradableBooleanType t2) (Left $ ExpectingBooleanType t2)
  -- Check base types agree
  assert (baseType1 == baseType2) (BinaryOperatorTypeError op (BaseTypeMismatch baseType1 baseType2))
  -- Check that the descriptor kinds and the grades match
  kindEquality desc1 (IsSpec desc2)
  assert (isRight (descriptionEquality g1 (IsSpec g2))) (BinaryOperatorDescriptionMismatch op g1 g2)
  g <- normalisationByEvaluation g1
  return $ TyApp (ImplicitTyApp (tyCon0 baseType1) desc1) [g]

-- Binary operators that are numerical
synth_ gamma (BinOp op e1 e2) | op `elem` [BinOpPlus, BinOpMinus, BinOpTimes, BinOpDivide, BinOpDivideInteger, BinOpExp] = do
  -- Synth both sides
  t1 <- synth gamma e1
  t2 <- synth gamma e2
  -- Check that we have gradable numeric types
  (baseType1, desc1, g1) <- tryM (isGradableNumericType t1) (Left $ ExpectingNumericType t1)
  (baseType2, desc2, g2) <- tryM (isGradableNumericType t2) (Left $ ExpectingNumericType t2)
  -- Check base types agree
  assert (baseType1 == baseType2) (BinaryOperatorTypeError op (BaseTypeMismatch baseType1 baseType2))
  -- If either side is a literal then recompute its grade
  -- (note if both are literals we end up with the base grade, w.l.o.g.)
  (g1, desc1) <- case constantScalar e1 of
                  Nothing -> return (g1, desc1)
                  -- literal based on the other descriptor
                  Just r1 -> do
                    g1' <- liftLiteral desc2 r1
                    -- now use the desc2 as the descriptor for this literal
                    return (g1', desc2)
            
  (g2, desc2) <- case constantScalar e2 of
                  Nothing -> return (g2, desc2)
                  Just r2 -> do
                    g2' <- liftLiteral desc1 r2
                    return (g2', desc1)
  -- Bring the descriptions to the same components (the exponent of `^` is
  -- not a description being combined)
  (a1, a2) <- if op == BinOpExp then return (g1, g2) else alignDescriptions g1 g2
  let -- report a failure to combine in terms of the descriptions as written,
      -- rather than with the components that alignment filled in
      asWritten t | t == a1                 = g1
                  | t == a2                 = g2
                  | t == reciprocalType a2  = reciprocalType g2
                  | otherwise               = t
      reportAsWritten (AffineSpaceProductUndefined t1 t2) =
        AffineSpaceProductUndefined (asWritten t1) (asWritten t2)
      reportAsWritten err = err
  g <- first reportAsWritten $ case op of
        BinOpExp ->
          case e2 of
            NumFloat n -> do
              () <- rejectAffineScaling op a1
              normalisationByEvaluation (ExponentTy a1 (rationalOfFloat n))
            _ -> error "Bug"
        BinOpTimes  -> normalisationByEvaluation (ProdTy a1 a2)
        BinOpDivide -> normalisationByEvaluation (ProdTy a1 (reciprocalType a2))
        -- integer division combines descriptions as division does
        BinOpDivideInteger -> normalisationByEvaluation (ProdTy a1 (reciprocalType a2))
        BinOpPlus   -> normalisationByEvaluation (SumTy a1 a2)
        -- subtraction is addition of the negated second operand, so a
        -- mismatch arising from that sum is reported against `-` and the
        -- second operand as written (not its negation)
        BinOpMinus  -> first asMinus $ normalisationByEvaluation (SumTy a1 (NegTy a2))
          where
            asMinus (BinaryOperatorDescriptionMismatch BinOpPlus t1 _) =
              BinaryOperatorDescriptionMismatch BinOpMinus t1
                (either (const a2) id (normalisationByEvaluation a2))
            asMinus err = err
        _           -> Left $ ContextualError $ "Unexpected operator " <> pprint op
  -- the kind of the result is that of its description
  (g', desc) <- synthKind g
  return $ TyApp (ImplicitTyApp (tyCon0 baseType1) desc) [g']

{-

  G |- e <= A
  ------------------- checkSynth
  G |- (e : A) => A

-}

-- checkSynth
{-
  G |- e2 => Bool   G |- e1 => A   G |- e3 => A
  ----------------------------------------------- cond-syn
  G |- e1 if e2 else e3 => A

  (PurePy joins the branches' types; without unions, cosi requires them to
  be equal)
-}
synth_ gamma (Cond e1 e2_guard e3) = do
  guardTy <- synth gamma e2_guard
  case isGradableBooleanType guardTy of
    Just _  -> return ()
    Nothing -> Left $ ExpectingBooleanType guardTy
  ty1 <- synth gamma e1
  ty3 <- synth gamma e3
  case typeEquality ty1 (IsSpec ty3) of
    Right () -> return ty1
    Left err -> Left $ ChainedError err (ConditionalBranchMismatch ty1 ty3)

synth_ gamma (Sig e ty) =
  case checkKind ty type0 of
    Left err -> Left err
    -- Get elaborated type
    Right ty' ->
      case check gamma e ty' of
        Right () -> Right ty'
        Left err -> Left $ ExplicitSignatureCheckFailure ty err

-- catch all (cannot synth here)
synth_ gamma e =
   Left $ CannotSynthType e

checkArguments :: HasTypeConstructors => Context -> [Expr] -> [Type 0] -> Either TypeError ()
checkArguments gamma expressions types
  | length expressions /= length types =
      Left $ ContextualError "Function application has the wrong number of arguments"
  | otherwise = sequence_ (zipWith (check gamma) expressions types)

-- | Match each abstraction parameter (with an optional annotation) against
-- its expected domain type, requiring annotations to agree when present.
checkAbsParams :: [(Identifier, Maybe (Type 0))] -> [Type 0] -> Either TypeError Context
checkAbsParams [] [] = Right []
checkAbsParams ((x, Nothing):params) (tyA:tyAs) = do
  rest <- checkAbsParams params tyAs
  return ((x, tyA) : rest)
checkAbsParams ((x, Just tyA'):params) (tyA:tyAs) =
  case typeEquality tyA' (IsSpec tyA) of
    Right () -> do
      rest <- checkAbsParams params tyAs
      return ((x, tyA) : rest)
    Left err -> Left $ ChainedError (FunctionAbstractionTypeMismatch tyA tyA') err
checkAbsParams _ _ = Left $ ContextualError "Function abstraction has the wrong number of arguments"

---------------------------------
-- # Type equality
---------------------------------

-- Ask if two types are equal, where the second one is taken as the specification
-- i.e., it already has some constraints associated with it.
-- | Whether types are compared for equality, or for subsumption of the first
-- (actual) type by the second (expected) one
data TypeRelation = Equal | Subsumed deriving Eq

typeEquality :: Type 0 -> Specificational (Type 0) -> Either TypeError ()
typeEquality = typeRelation Equal

-- | `typeSubsumption actual (IsSpec expected)`: the actual type can be used
-- where the expected one is, e.g. Scalar[c] where a Vector is expected
typeSubsumption :: Type 0 -> Specificational (Type 0) -> Either TypeError ()
typeSubsumption = typeRelation Subsumed

typeRelation :: TypeRelation -> Type 0 -> Specificational (Type 0) -> Either TypeError ()
typeRelation rel (isGradableNumericType -> Just (baseType1, gradeType1, d1))
     (IsSpec (isGradableNumericType -> Just (baseType2, gradeType2, d2))) =
  if baseType1 == baseType2
    then do
      -- compare the descriptions once brought to the same components; the
      -- kinds follow from the descriptions
      (d1', d2') <- alignDescriptions d1 d2
      if rel == Subsumed
        then descriptionSubsumption d1' (IsSpec d2')
        else descriptionEquality d1' (IsSpec d2')

    else Left $ BaseTypeMismatch baseType1 baseType2
typeRelation rel (WithTy t1 t2) (IsSpec (WithTy t1' t2')) =
  (typeRelation rel t1 (IsSpec t1') >> typeRelation rel t2 (IsSpec t2')) <|>
  (typeRelation rel t1 (IsSpec t2') >> typeRelation rel t2 (IsSpec t1'))

typeRelation _ t1 (IsSpec t2) =
  if t1 == t2
    then Right ()
    else
      -- Investigate type aliases
      -- trying a lookup and type equality, applied in both directions
      applyPredicateSymmetrically
        (\t1 t2 ->
          case t1 of
            TyCon _ id ->
              case lookup id typeAliases of
                Just t1' -> typeEquality t1' (IsSpec t2)
                Nothing ->  Left $ TypeMismatch t1 t2
            _ -> Left $ TypeMismatch t1 t2) t2 t1

-- Given a binary predicate, try to apply to arguments
-- in both directions
applyPredicateSymmetrically ::
       (a -> a -> Either e b)
    -> (a -> a -> Either e b)
applyPredicateSymmetrically pred x y =
  case pred x y of
    Left err ->
      pred y x
    Right res -> return res

---------------------------------

errorToString :: (?srcFile :: FilePath) => TypeError -> String
errorToString (VariableNotFound x) =
  "Variable " <> x <> " not found in context."

errorToString (TypeMismatch expected actual) =
  "Expecting type " <> pprint (normalise expected) <> " but got " <> pprint (normalise actual)

errorToString (TypeCheckFailure inferred checked reason) =
  reason <> "\nTrying to check at " <> pprint (normalise checked)
  <> " but got type " <> pprint (normalise inferred)

errorToString (CannotSynthType e) =
  "Cannot synth the type for " ++ pprint e

errorToString (ExpectingNumericType t) =
  "Expecting numeric type but got " ++ pprint (normalise t)

errorToString (ExpectingBooleanType t) =
  "Expecting boolean type but got " ++ pprint (normalise t)

errorToString (ExpectingFunctionType e t) =
  "Expecting (" ++ pprint e ++ ") to have function type but got " ++ pprint (normalise t)

errorToString (ExpectingProductType e t) =
  "Expecting (" ++ pprint e ++ ") to have product type but got " ++ pprint (normalise t)

errorToString (ExpectingSumType e) =
  "Expecting sum type for " <> pprint e

errorToString (ExpectingPolymorphicType t) =
  "Expecting polymorphic type but got `" <> pprint (normalise t) <> "`"

errorToString (NonProductTypeToPair t) =
  "Trying to assign non-product type " <> pprint (normalise t) <> " to pair."

errorToString (FunctionAbstractionTypeMismatch expected actual) =
  "In function abstraction, expecting argument type " <> pprint (normalise expected)
  <> " but got " <> pprint (normalise actual)

errorToString (ExplicitSignatureCheckFailure ty err) =
  errorToString err <> "\nTrying to check explicit signature " ++ pprint (normalise ty)

errorToString (CannotProjectFromType t reason) =
  "Cannot project out of " <> pprint (normalise t) <> " as the kinds are " <> reason

errorToString (DescriptionEqualityFailure t1 t2) =
  "Description equality failed between " ++ pprint (normalise t1) ++ " and " ++ pprint (normalise t2)

errorToString (CannotComputeDescriptionRepresentation t) =
  "Cannot compute a descriptor representation for " ++ pprint (normalise t)

errorToString (OverlappingDescriptionConflict key left right) =
  "Overlapping descriptor key `" <> key <> "` conflicts: "
  <> pprint (normalise left) <> " vs " <> pprint (normalise right)

errorToString (DescriptionKeyMismatch expected actual) =
  "Expecting description keys " <> show expected <> " but got " <> show actual

errorToString (AbelianGroupMismatch expected actual) =
  "Expecting descriptor `" <> pprint (normalise expected) <> "` but got `" <> pprint (normalise actual) <> "`"

errorToString (TypeTreeMismatch expected actual) =
  "Expecting type tree " <> pprint (normalise expected) <> " but got " <> pprint (normalise actual)

errorToString MismatchedDescriptionReprTypes =
  "Mismatched description representation types"

errorToString (BaseTypeMismatch expected actual) =
  "Mismatch between base type of graded types, expected " <> expected <> " but got " <> actual

errorToString (DimensionAndUnitIncoherence dimension unit) =
  "Incoherence between grade " <> pprint dimension <> " and " <> pprint unit
errorToString (DescriptionIncoherence component other) =
  "Incoherence between grade " <> pprint component <> " and " <> pprint other

errorToString (AffineSpaceProductUndefined t1 t2) =
  "The product of " <> pprint (normalise t1) <> " and " <> pprint (normalise t2)
  <> " is not defined for affine spaces: a position can only be scaled by a scalar of known value"

errorToString (AffineSpacePowerUndefined t) =
  "The power " <> pprint (normalise t) <> " is not defined for affine spaces: a position cannot be "
  <> "squared or inverted, and a scalar's value needs an integer power (and 0 has no inverse)"

errorToString (DescriptionAlignmentFailure k t other) =
  "Cannot combine " <> pprint (normalise t) <> " with " <> pprint (normalise other)
  <> ": the " <> k <> " component of " <> pprint (normalise t)
  <> " is not determined by the rest of its description" <> hint
  where
    hint = case k of
      "Affine" -> " (declare whether it is a Point or a Vector, e.g. Float[Vector])"
      "Unit"   -> " (give its unit)"
      _        -> ""

errorToString (AffineSpaceScalingUnsupported op t reason) =
  "Cannot use " <> pprint op <> " with the affine-space value " <> pprint (normalise t)
  <> ": " <> reason

errorToString (KindMismatch expectedK actualK (Just t)) =
  "For " <> pprint (normalise t) <> ", expecting kind " <> pprint expectedK
  <> " but got " <> pprint actualK

errorToString (KindMismatch expectedK actualK Nothing) =
  "Expecting kind " <> pprint expectedK
  <> " but got " <> pprint actualK

errorToString (SortMismatch expectedK actualK t) =
  "For " <> pprint t <> ", expecting sort " <> pprint expectedK
  <> " but got " <> pprint actualK


errorToString (UnknownTypeConstructor c) =
  "Unknown type constructor " <> c

errorToString (ExpectingFunctionKind k) =
  "Expecting a function kind but got " <> pprint k

errorToString (ExpectingFunctionSort k) =
  "Expecting a function sort but got " <> pprint k


errorToString (CannotInferKind t) =
  "Cannot infer kind for " <> pprint (normalise t)

errorToString (BinaryOperatorTypeError op err) =
  errorToString err <> "\nError infering type for operator " ++ pprint op

errorToString (BinaryOperatorDescriptionMismatch op t1 t2) =
  "Expecting descriptions to be the same but got " <> pprint (normalise t1)
  <> " and " <> pprint (normalise t2) <> " for operator " ++ pprint op

errorToString (UnaryOperatorTypeError op err) =
  errorToString err <> "\nError infering type for operator " ++ pprint op

errorToString (FreeVariablesInAbstraction vars) =
  "Free variables " <> unwords (map show vars)

errorToString (TermLevelTypeAbstraction alpha) =
  "Term-level type abstraction on `" <> alpha
  <> "` is not yet supported (requires a polymorphic inference algorithm)"

errorToString TypeApplicationExpectsType =
  "Type application expects a type"

errorToString (UnassignedVariable x possibly) =
  "Variable `" <> x <> "` is "
    <> (if possibly then "possibly unassigned here (it is not assigned on every path to here)"
                    else "definitely unassigned here (it is declared, but not yet assigned)")

errorToString (ImportedNameRedeclared x) =
  "Variable `" <> x <> "` is already bound by an import, so cannot be declared"

errorToString (VariableAlreadyDeclared x) =
  "Variable `" <> x <> "` is already declared (or otherwise bound) in this scope"

errorToString (BranchTypeMismatch x t1 t2) =
  "Branches of a conditional disagree on the type of `" <> x <> "`: "
    <> pprint (normalise t1) <> " vs " <> pprint (normalise t2)

errorToString (ConditionalBranchMismatch t1 t2) =
  "Branches of a conditional expression have different types: "
    <> pprint (normalise t1) <> " vs " <> pprint (normalise t2)

errorToString UnreachableStatement =
  "Unreachable statement: every path before it returns"
errorToString (NotAType e) =
  "Expected a type in type application but got '" <> pprint e <> "'"

errorToString (ExpectingIndexableType t) =
  "Expecting an indexable type but got '" <> pprint (normalise t) <> "'"

errorToString (ArrayIndexArity n) =
  "Array expects exactly one index but got " <> show n

errorToString (ExpectingArrayType t) =
  "Expecting an array type but got '" <> pprint (normalise t) <> "'"

errorToString (WellFormednessError err) =
  "Malformed program: " <> case err of
    MissingParameterAnnotation parameter ->
      "function parameter `" <> parameter <> "` has no type annotation"
    DuplicateParameterAnnotation parameter ->
      "function parameter `" <> parameter <> "` is annotated in both the header and body"
    NestedClassDeclaration constructors ->
      "class declaration (of " <> intercalate ", " (map (\c -> "`" <> c <> "`") constructors)
        <> ") is inside a function or conditional; class declarations are static (compile-time) "
        <> "and must appear at the top level"

errorToString (ClosedKindExtension kind) =
  "Cannot declare new constructors of kind " <> pprint kind <> ": it is not an open kind"
    <> " (open kinds: " <> intercalate ", " (map pprint openKinds) <> ")"

errorToString (ClassMemberKindMismatch c classKind memberKind) =
  "`" <> c <> "` is declared with kind " <> pprint memberKind
    <> " in a class extending kind " <> pprint classKind

errorToString (ConstructorRedeclared c kind) =
  "`" <> c <> "` is already declared with kind " <> pprint kind

errorToString (ContextualError msg) =
  msg

errorToString (ChainedError err1 err2) =
  errorToString err1 <> "\n" <> errorToString err2

errorToString (Located (SrcPos l c) err) =
  ?srcFile <> ":" <> show l <> ":" <> show c <> ": " <> errorToString err

-- | Normalize a type (useful for displaying information to the user)
normalise :: Type 0 -> Type 0
normalise t =
    if normalise' t == t
      then t
      else normalise (normalise' t)
  where
    normalise' t = either (const t) id (normaliseType t)

normaliseType :: Type 0 -> Either TypeError (Type 0)
normaliseType (FunTy ts t2) = (<$$>) FunTy (mapM normaliseType ts) (normaliseType t2)
normaliseType (isGradableNumericType -> Just (baseType, gradeType, desc)) = do
  desc' <- normalisationByEvaluation desc
  return $ TyApp (ImplicitTyApp (tyCon0 baseType) gradeType) [desc']
normaliseType (TyApp t1 ts) = (<$$>) TyApp (normaliseType t1) (mapM normaliseType ts)
normaliseType (Forall x t) = (Forall x) <$> (normaliseType t)
normaliseType (ProdTy t1 t2) = (<$$>) ProdTy(normaliseType t1) (normaliseType t2)
normaliseType (SumTy t1 t2) = (<$$>) SumTy (normaliseType t1) (normaliseType t2)
normaliseType (WithTy t (TyCon ZeroP "1")) = normaliseType t
normaliseType (WithTy (TyCon ZeroP "1") t) = normaliseType t
-- Right associate WithTy
normaliseType (WithTy t1 (WithTy t2 t3)) = do
     t1' <- normaliseType t1
     t2' <- normaliseType t2
     t3' <- normaliseType t3
     t   <- normaliseType (WithTy t1 t2)
     return $ WithTy t t3'
normaliseType (WithTy t1 t2) = (<$$>) WithTy (normaliseType t1) (normaliseType t2)
normaliseType (NegTy t) = NegTy <$> normaliseType t
normaliseType (ExponentTy t n) = (<$$>) ExponentTy (normaliseType t) (return n)
normaliseType t = Right t  -- Base case: TyCon, TyVar, etc.

-- Helper
(<$$>) :: Monad m => (a -> b -> c) -> m a -> m b -> m c
(<$$>) f mx my = do
  x <- mx
  y <- my
  return $ f x y

assert :: Bool -> a -> Either a ()
assert True _ = Right ()
assert False x = Left x

-- | A description component is either absent or equal to one of the given ones
absentOrEqual :: Maybe (Type 0) -> [Type 0] -> Bool
absentOrEqual Nothing  _   = True
absentOrEqual (Just t) tys = any (\t' -> isRight (descriptionEquality t (IsSpec t'))) tys

-- | Build a (kind-elaborated) Float type with the given description
floatWithDescription :: HasTypeConstructors => Type 0 -> Either TypeError (Type 0)
floatWithDescription d = do
  d' <- normalisationByEvaluation d
  checkKind (TyApp (tyCon0 "Float") [d']) type0

-- | Affine-space (Point/Vector/NPoint) values cannot be raised to a power:
-- reject `^` when the description involves one.
rejectAffineScaling :: BinOp -> Type 0 -> Either TypeError ()
rejectAffineScaling op d
  | descriptionHasAffine d && not (descriptionIsScalar d) && descriptionAffineWeight d /= Just 0 =
      Left $ AffineSpaceScalingUnsupported op d "affine-space values (Point/Vector/NPoint) cannot be raised to a power"
  | otherwise               = Right ()

-- | A constant checked at a scalar type, Scalar[w], must have the value w;
-- at any other type it is just a value
checkScalarValue :: Rational -> Type 0 -> Either TypeError ()
checkScalarValue c d = case descriptionAffine d of
  Just (Scalar w) | w /= c ->
    Left $ ContextualError $ "The constant " <> pprint (TyRat c) <> " does not have the value " <> pprint (TyRat w)
      <> " of the scalar type " <> pprint (scalarDescription w)
  _ -> Right ()

-- `liftLiteral d l` takes a descriptor kind `d` and computes a grade `g : d`
-- based on a lifting of the literal `l`: the scalar of weight `l` for an
-- affine space component, and the unit (a dimensionless number) for any
-- other component. For example,
--   liftLiteral (UoM & AffineSpace) l = Unit[1] & Scalar[l]
liftLiteral :: Type 1 -> Rational -> Either TypeError (Type 0)
liftLiteral (WithTy d1 d2) l = WithTy <$> liftLiteral d1 l <*> liftLiteral d2 l
liftLiteral (TyCon _ "AffineSpace") l = Right $ scalarTy l
-- the other components are the dimensionless element of the kind's descriptor
liftLiteral (TyCon _ "UoM") _         = Right $ unitTy (tyCon0 "1")
liftLiteral (TyCon _ "Dim") _         = Right $ dimensionTy (tyCon0 "1")
liftLiteral (TyCon _ "KoQ") _         = Right $ quantityTy (tyCon0 "1")
liftLiteral (TyCon _ "SpeciesType") _ = Right $ speciesTy (tyCon0 "1")
liftLiteral (TyCon _ "BasisType") _   = Right $ basisTy (tyCon0 "1")
liftLiteral (TyCon _ _) _ = Right $ tyCon0 "1"
liftLiteral t _ = Left $ ContextualError $ "Cannot lift literal for type " <> pprint t

-- | The value of a numeric expression built only from literals
constantScalar :: Expr -> Maybe Rational
constantScalar (NumFloat n)   = Just (rationalOfFloat n)
constantScalar (NumInteger n) = Just (fromInteger n)
constantScalar (UnOp UnOpNegate e) = negate <$> constantScalar e
constantScalar (BinOp op e1 e2) = do
  c1 <- constantScalar e1
  c2 <- constantScalar e2
  case op of
    BinOpPlus   -> Just (c1 + c2)
    BinOpMinus  -> Just (c1 - c2)
    BinOpTimes  -> Just (c1 * c2)
    BinOpDivide | c2 /= 0 -> Just (c1 / c2)
    _           -> Nothing
constantScalar _ = Nothing

tryM :: Monad m => Maybe a -> m a -> m a
tryM Nothing error = error
tryM (Just x) _    = return x

exprToType :: Expr -> Either TypeError (Type 0)
exprToType (Var x)          = Right (tyCon0 x)                              -- Float, m, T
exprToType (NumInteger n)   = Right (tyCon0 (show n))                       -- 1
exprToType (NumFloat n)     = Right (TyRat (rationalOfFloat n))             -- 1.0
exprToType (Index e es)     = TyApp <$> exprToType e <*> mapM exprToType es -- T[1], T[2]
-- Binary operators that are numerical
exprToType (BinOp BinOpTimes a b) =                                         -- T1 * T2
  ProdTy <$> exprToType a <*> exprToType b
exprToType (BinOp BinOpDivide a b) =                                        -- T1 / T2
  ProdTy <$> exprToType a <*> (reciprocalType <$> exprToType b)
exprToType (BinOp BinOpExp a b) =                                           -- T1 ^ 2.0
  case constantScalar b of
    Just r -> (\ta -> ExponentTy ta r) <$> exprToType a
    Nothing -> Left (NotAType b)
exprToType (BinOp BinOpPlus a b) =                                          -- T1 + T2
  SumTy <$> exprToType a <*> exprToType b
exprToType (UnOp UnOpNegate a) =                                            -- -1
  NegTy <$> exprToType a

exprToType e = Left (NotAType e)