{-# LANGUAGE DataKinds #-}
{-# LANGUAGE GADTs #-}

module Lang.Desugar where

-- Lowers a program into a desugared state (for simpler interpreter)

import Lang.Syntax
import Lang.TypeError

import Control.Monad.Trans.State
import Control.Monad.Trans.Class     (lift)

import Data.Foldable                 (traverse_)
import qualified Data.Map.Lazy as Map

-- Desugarer state
data ST = ST
    { next_var :: Integer
      -- Stack of the annotations of function parameters found in function
      -- bodies, one map per nested function body being desugared
    , pendingAnnotations :: [Map.Map Identifier (Type 0)]
      -- Stack of desugared defs, one list per nested block (function body or
      -- branch of a conditional) being desugared
    , outputDefs :: [[Def 'Desugared]]
      -- Parameters of the function whose body is being desugared, if
      -- directly in its body (not in a nested block): an annotation of one
      -- of these gives the parameter's type rather than declaring a variable
    , currentParams :: [Identifier]
    }

initState :: ST
initState = ST 0 [Map.empty] [[]] []

-- Desugarer monad
type Desugar = StateT ST (Either TypeError)

freshVar :: Desugar Identifier
freshVar = do
    st <- get
    let i = next_var st
    put $ st { next_var = i + 1 }
    -- `%` cannot appear in a user identifier, so fresh names never clash
    -- with (or get captured by) names in the source program
    return $ "%" ++ show i

-- Convert from a parsed program to a desugared one
desugar :: Program 'Parsed -> Either TypeError (Program 'Desugared)
desugar p = fst . popStack . outputDefs <$> execStateT (traverse_ desugarDef p) initState

-- | Pop the top of a stack maintained non-empty by construction (pushes and
-- pops on 'outputDefs'/'pendingAnnotations' are always balanced).
popStack :: [a] -> (a, [a])
popStack (top:rest) = (top, rest)
popStack []         = error "Lang.Desugar: stack invariant violated"

-- | Add desugared definitions to the top of the output stack.
emitDefs :: [Def 'Desugared] -> Desugar ()
emitDefs defs = modify $ \st ->
  let (top, rest) = popStack (outputDefs st)
  in st { outputDefs = (top ++ defs) : rest }

desugarDef :: Def 'Parsed -> Desugar ()
desugarDef (TypeDef id ty1 ty2) = emitDefs [TypeDef id ty1 ty2]
desugarDef (DataDef id cs ty)   = emitDefs [DataDef id cs ty]
desugarDef (ImportDef spec)     = emitDefs [ImportDef spec]

-- Class declarations are static, so only allowed at the top level (where the
-- output stack has a single frame: function bodies and the branches of
-- conditionals push further frames)
desugarDef (ClassDef name kind constrs) = do
  st <- get
  case outputDefs st of
    [_] -> emitDefs [ClassDef name kind constrs]
    _   -> lift $ Left $ WellFormednessError $ NestedClassDeclaration (map fst constrs)
desugarDef (Return e)           = emitDefs [Return e]

desugarDef (AnnDef id ty) = do
  st <- get
  if id `elem` currentParams st
    -- The annotation of a parameter of the enclosing function: record it
    -- (into the head stack) to resolve the parameter's type
    then put $ st { pendingAnnotations =
                      let (top, rest) = popStack (pendingAnnotations st)
                      in Map.insert id ty top : rest }
    -- Otherwise a declaration of a variable, to be assigned later
    else emitDefs [Declare id ty]

desugarDef (FunDef id typeParams args returnTy body) = do
  -- Push a new annotation map onto its stack, and desugar the body as a block
  -- in which annotations of the function's parameters are recognised
  modify $ \st -> st { pendingAnnotations = Map.empty : pendingAnnotations st }
  body' <- desugarBlock (map fst args) body
  -- Pop the body's parameter annotations off their stack
  st <- get
  let (headAnnotations, annotationsRest) = popStack (pendingAnnotations st)
  put (st { pendingAnnotations = annotationsRest })
  -- Resolve the types into the parameters
  typedParams <- lift $ resolveFunctionParameterTypes args headAnnotations
  -- Occurrences of a declared type parameter's name in the parameter/return
  -- types are references to that type variable, not to a type constructor
  -- of the same name
  let typedParams' = map (\(n, t) -> (n, markTypeVars typeParams t)) typedParams
      returnTy'     = fmap (markTypeVars typeParams) returnTy
  emitDefs [FunDefElaborated id typeParams typedParams' returnTy' body']

-- Each branch of a conditional is desugared as a block of its own, in which
-- annotations declare variables (even of the names of parameters)
desugarDef (IfDef branches els) = do
  branches' <- mapM (\(guard, body) -> (,) guard <$> desugarBlock [] body) branches
  els'      <- desugarBlock [] els
  emitDefs [IfDef branches' els']

desugarDef (ValDef lhs e) = desugarVal lhs e

-- | Desugar a block of definitions (a function body or a branch), given the
-- names of the parameters whose annotations it may contain, returning the
-- desugared block
desugarBlock :: [Identifier] -> [Def 'Parsed] -> Desugar [Def 'Desugared]
desugarBlock params body = do
  -- Push a new defs list onto its stack
  outerParams <- gets currentParams
  modify $ \st -> st { outputDefs = [] : outputDefs st, currentParams = params }
  traverse_ desugarDef body
  -- Pop the block's desugared defs off the stack
  st <- get
  let (body', outputRest) = popStack (outputDefs st)
  put (st { outputDefs = outputRest, currentParams = outerParams })
  return body'

-- | Resolve the declared types of a function's parameters before lowering its
-- body to a lambda expression. Parameters can come with their type or have
-- their type given as a standalon annotation in the body
-- There should be exactly one of these, not both
resolveFunctionParameterTypes :: [(Identifier, Maybe (Type 0))] -> Map.Map Identifier (Type 0) -> Either TypeError [(Identifier, Type 0)]
resolveFunctionParameterTypes args annotations = mapM fillIn args
    where
      fillIn (param_var, Nothing) = 
        case Map.lookup param_var annotations of
          Nothing -> Left $ WellFormednessError $ MissingParameterAnnotation param_var
          Just ty -> Right (param_var, ty)
      fillIn (param_var, Just ty) =
        case Map.lookup param_var annotations of
          Nothing  -> Right (param_var, ty)
          Just ty' -> Left $ WellFormednessError $ DuplicateParameterAnnotation param_var

-- (a, (b1, b2)) = c
-- %0 = c
-- a = fst %0
-- %1 = snd %0
-- b1 = fst %1
-- b2 = snd %1

desugarVal :: Lhs p -> Expr -> Desugar ()
desugarVal (VarLhs x ty) e = emitDefs [ValDef (VarLhs x ty) e]

desugarVal (PairLhs l1 l2) e = do
    tmp <- freshVar
    emitDefs [ValDef (VarLhs tmp Nothing) e]
    desugarVal l1 (Fst (Var tmp))
    desugarVal l2 (Snd (Var tmp))

-- | Rewrite bare type-constructor references that name one of a function's
-- declared type parameters (e.g. `T` in `def id[T](x : T) -> T:`) into
-- genuine type variables, so they can later be generalised into a `Forall`
-- and instantiated by explicit type application.
markTypeVars :: [Identifier] -> Type 0 -> Type 0
markTypeVars typeParams = go
  where
    go (TyCon p c) | c `elem` typeParams = TyVar c
    go t@(TyCon _ _)         = t
    go (FunTy ts t2)         = FunTy (map go ts) (go t2)
    go (TyApp t1 ts)         = TyApp (go t1) (map go ts)
    go (ImplicitTyApp t1 t2) = ImplicitTyApp (go t1) t2
    go (ProdTy t1 t2)        = ProdTy (go t1) (go t2)
    go (SumTy t1 t2)         = SumTy (go t1) (go t2)
    go (WithTy t1 t2)        = WithTy (go t1) (go t2)
    go (ExponentTy t n)      = ExponentTy (go t) n
    go t@(TyVar _)           = t
    go t@(TyRat _)           = t
    go (NegTy t)             = NegTy (go t)
    go (Forall v t)
      | v `elem` typeParams  = Forall v t
      | otherwise            = Forall v (go t)