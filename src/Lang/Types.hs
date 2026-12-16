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
typeCheckProgram :: HasTypeConstructors => Context -> Program 'Desugared -> Either TypeError (Context, Type 0)
typeCheckProgram imported = typeCheckProgram' [] (imported ++ builtInFunctions) -- puts builtInFunctions in scope for type checking
  where
    -- Type check a program
    --   * First argument is a stack of optional return types for function blocks
    --   * Second argument is type context
    --   * Third is the program under checking
    typeCheckProgram' :: HasTypeConstructors => [Maybe (Type 0)] -> Context -> Program 'Desugared -> Either TypeError (Context, Type 0)
    -- Top level (not inside a function body): fall back to `it`, else Unit
    typeCheckProgram' [] gamma [] =
      case lookup "it" gamma of
        Just ty -> return (gamma, ty)
        Nothing -> return (gamma, tyCon0 "Unit")  -- Return unit type when no return statement

    -- Function body fell through without a `return`, and has no declared
    -- return type: it's Unit (must not fall back to an enclosing `it`)
    typeCheckProgram' (Nothing : _) gamma [] =
      return (gamma, tyCon0 "Unit")

    -- Function body fell through without a `return`, but declares a return
    -- type: that's a type error, not a silent Unit
    typeCheckProgram' (Just ty : _) _gamma [] =
      Left $ TypeMismatch { expected = ty, actual = tyCon0 "Unit" }

    -- Definition with a type signature
    typeCheckProgram' stack gamma ((ValDef (VarLhs v (Just ty)) e):defs) = do
      -- Synthesise the kind (which will elaborate thet ype)
      (ty', kind) <- synthKind ty
      -- Normalise the type (helps with equality and coherence); this can
      -- fail (e.g. descriptor conflicts) so locate errors at the definition
      ty'' <- annotateWith (exprPos e) (normaliseType ty')
      ()   <- check gamma e ty''
      typeCheckProgram' stack ((v, ty'') : gamma) defs

    -- Definition without a type signature
    typeCheckProgram' stack gamma ((ValDef (VarLhs v Nothing) e):defs) =
      case synth gamma e of
        Right ty -> typeCheckProgram' stack ((v, ty) : gamma) defs
        Left err -> Left err

    -- Function definition
    typeCheckProgram' stack gamma ((FunDefElaborated v typeParams params optionalReturnTy body):defs) = do
      params' <- traverse elaborateParameter params
      elaboratedReturnTy <-
         case optionalReturnTy of
          Nothing -> return Nothing
          Just returnTy -> checkKind returnTy type0 >>= (return . Just)

      (_, resultType) <- typeCheckProgram' (elaboratedReturnTy : stack) (params' ++ gamma) body
      -- Generalise over the function's declared type parameters
      let funTy = FunTy (map snd params') resultType
          polyTy = foldr Forall funTy typeParams
      -- rest of the program
      typeCheckProgram' stack ((v, polyTy) : gamma) defs

    typeCheckProgram' stack gamma ((Return e):defs) = do
      case stack of
        -- If the stack is empty or has no return type
        -- then we must infer
        ([] ; (Nothing:_)) -> do
          ty <- synth gamma e
          return (gamma, ty)

        -- But if we have a type (which came from a signature on a function)
        -- then use it for checking
        (Just ty : stack) -> do
          _ <- check gamma e ty
          return (gamma, ty)

    typeCheckProgram' stack gamma ((DataDef v constrs ty):defs) =
      typeCheckProgram' stack gamma defs

    typeCheckProgram' stack gamma (_:defs) = typeCheckProgram' stack gamma defs

    elaborateParameter (name, ty) = do
      ty' <- checkKind ty type0
      return (name, ty')

-- Represent contexts as lists
type Context = [(Identifier, Type 0)]

-- | Annotate a type error with a source position if it isn't already annotated
annotateWith :: Maybe SrcPos -> Either TypeError a -> Either TypeError a
annotateWith (Just p) (Left err) | not (isLocated err) = Left (Located p err)
annotateWith _ r = r

isLocated :: TypeError -> Bool
isLocated (Located _ _) = True
isLocated _ = False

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
        <> ") is inside a function; class declarations are static (compile-time) "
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