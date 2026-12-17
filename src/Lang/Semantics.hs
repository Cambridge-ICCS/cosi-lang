{-# LANGUAGE DataKinds #-}
{-# LANGUAGE GADTs #-}

module Lang.Semantics where

import Lang.Syntax
import Lang.Options
import Data.Array
import Lang.PrettyPrint
import Lang.Primitives (dataConstructors)
import qualified Data.Map.Lazy as Map
import Data.List (intercalate)
import Control.Monad
-- import Debug.Trace

-- **************************************
-- ** Evaluation context and values
-- **************************************

-- Result of evaluating is a value which is either a (normal form) expression
-- or a function closure
data Value =
    VClosure   { closureParams :: [Identifier], closureBody :: [Def 'Desugared], closureEnv :: Env }
  | VPrimitive { primitiveName :: String, primitiveFunc :: [Value] -> Either String Value }
  | VArray     { arrayData :: Array Integer Value }
  | ValExpr Expr

instance PrettyPrint Value where
  pprint (ValExpr e) = pprint e
  pprint (VPrimitive name _) = "<primitive:" ++ name ++ ">"
  pprint (VClosure params _ _) = "<function/" ++ show (length params) ++ ">"
  pprint (VArray arr) = "<array:[" ++ intercalate ", " (map pprint (elems arr)) ++ "]>"

-- | Project a normal-form expression out of a value
-- (closures have no expression form)
valueToExpr :: Value -> Either String Expr
valueToExpr (ValExpr e) = Right e
valueToExpr VClosure{}  = Left "Cannot use a function value here"
valueToExpr VPrimitive{} = Left "Cannot use a primitive value here"
valueToExpr VArray{} = Left "Cannot use an array here"

-- Environment
data Env = Env
    { bindings :: Map.Map Identifier Value
    , parent   :: Maybe Env
    }

primitives :: [(Identifier, Value)]
primitives = [ ("sqrt", VPrimitive "sqrt" sqrtFunc)
              , ("sin", VPrimitive "sin" (floatFunc1 "sin" sin))
              , ("cos", VPrimitive "cos" (floatFunc1 "cos" cos))
              , ("tan", VPrimitive "tan" (floatFunc1 "tan" tan))
              , ("atan2", VPrimitive "atan2" atan2Func)
              , ("to_SI", VPrimitive "to_SI" idFunc)
              , ("from_SI", VPrimitive "from_SI" idFunc)
              
              -- array primitives
              , ("ones", VPrimitive "ones" (filled (ValExpr (NumInteger 1))))
              , ("zeros", VPrimitive "zeros" (filled (ValExpr (NumInteger 0))))
              , ("fill", VPrimitive "fill" fillFunc)
              , ("range", VPrimitive "range" rangeFunc)
              , ("len", VPrimitive "len" lenFunc)
              , ("max", VPrimitive "max" (foldArray "max" GT))
              , ("min", VPrimitive "min" (foldArray "min" LT))
              , ("sum", VPrimitive "sum" sumFunc)
              ]
  where
    floatFunc1 _ f [ValExpr (NumFloat n)] = Right $ ValExpr $ NumFloat $ f n
    floatFunc1 name _ _ = Left $ "cosi bug: " <> name <> " expects a single float argument"

    atan2Func [ValExpr (NumFloat y), ValExpr (NumFloat x)] = Right $ ValExpr $ NumFloat $ atan2 y x
    atan2Func _ = Left "cosi bug: atan2 expects two float arguments"

    idFunc [x] = Right x
    idFunc _   = Left "cosi bug: identity(conversion) expects a single argument"

    sqrtFunc [ValExpr (NumFloat n)] = Right $ ValExpr $ NumFloat $ sqrt n
    sqrtFunc _ = Left "cosi bug: sqrt expects a single float argument"

    -- Array functions
    -- ones(n)/zeros(n): an array of n copies of a fixed value x
    filled x [ValExpr (NumInteger n)] = fillN n x
    filled _ _ = Left "ones/zeros expects a single integer argument"

    -- fill(n, x): an array of n copies of any value x
    fillFunc [ValExpr (NumInteger n), x] = fillN n x
    fillFunc _ = Left "fill expects an integer size and a value"

    -- shared helper: check the size, then build the array
    fillN n x
      | n >= 0    = Right $ mkArray (replicate (fromInteger n) x)
      | otherwise = Left "Array size must not be negative"

    rangeFunc [ValExpr (NumInteger start), ValExpr (NumInteger stop), ValExpr (NumInteger step)]
      | step > 0 = Right $ mkArray $ map (ValExpr . NumInteger) $ takeWhile (< stop) [start, start + step ..]
      | step < 0 = Right $ mkArray $ map (ValExpr . NumInteger) $ takeWhile (> stop) [start, start + step ..]
      | otherwise = Left "Step must not be zero"
    rangeFunc _ = Left "range expects three integer arguments"

    lenFunc [VArray arr] = Right $ ValExpr $ NumInteger $ toInteger $ length arr
    lenFunc _ = Left "len expects an array argument"

    sumFunc [VArray arr] = do
      let elemsList = elems arr
      case elemsList of
        [] -> Left "Sum expects a non-empty array argument"
        (first:rest) -> foldM add first rest
      where
        add (ValExpr (NumFloat n1)) (ValExpr (NumFloat n2)) = Right $ ValExpr $ NumFloat $ n1 + n2
        add (ValExpr (NumInteger n1)) (ValExpr (NumInteger n2)) = Right $ ValExpr $ NumInteger $ n1 + n2
        add _ _ = Left "Sum expects an array of numbers"
    sumFunc _ = Left "Sum expects an array argument"

    -- Fold over an array, using a comparison function to determine the result
    foldArray name want [VArray arr] =
      case elems arr of
        [] -> Left $ name ++ " expects a non-empty array argument"
        (first:rest) -> foldM pick first rest
      where
        pick acc x = do
          order <- case (acc, x) of
            (ValExpr (NumFloat n1), ValExpr (NumFloat n2)) -> Right (compare n2 n1)
            (ValExpr (NumInteger n1), ValExpr (NumInteger n2)) -> Right (compare n2 n1)
            _ -> Left $ name ++ " expects an array of numbers"
          Right $ if order == want then x else acc
    foldArray name _ _ = Left $ name ++ " expects an array argument"

-- | Make an array value from a list, indexed at 0
mkArray :: [Value] -> Value
mkArray xs = VArray $ listArray (0, fromIntegral (length xs) - 1) xs

-- Empty env (at top of lexical scope)
emptyEnv :: Env
emptyEnv = Env (Map.fromList primitives) Nothing

-- Add binding in the current frame
bindHere :: Identifier -> Value -> Env -> Env
bindHere id val (Env bindings parent) =
  Env (Map.insert id val bindings) parent

lookupBinding :: Identifier -> Env -> Either String Value
lookupBinding name env =
  case Map.lookup name (bindings env) of
    Just value -> Right value
    Nothing ->
      case parent env of
        Just outer -> lookupBinding name outer
        Nothing    -> Left $ "Unbound variable: " ++ name

-- **************************************
-- ** Interpreter for definitions
-- ***************************************

-- Evaluate a program to normal form
interpret :: [Option] -> Program 'Desugared -> (Env, Value)
interpret = interpretWith emptyEnv

-- | Evaluate a program to normal form in an initial environment (e.g. one
-- holding the values it imports)
interpretWith :: Env -> [Option] -> Program 'Desugared -> (Env, Value)
interpretWith env0 opts program =
  let (env, v) = interpretDefs env0 opts program
  in
    -- prefer the `it` binding if there is one, else the value produced
    -- by the last definition (e.g. an explicit `return`)
    case lookupBinding "it" env of
      Right v' -> (env, v')
      Left _   -> (env, v)


-- | The result of executing statements: control either falls through, with
-- the environment built so far, or a `return` produced a value
data Flow = Continue Env | Returned Env Value

-- Interpret the definitions, including building an environment
-- for the rest of the program
interpretDefs :: Env -> [Option] -> Program 'Desugared -> (Env, Value)
interpretDefs env opts defs =
  case execDefs env opts defs of
    Continue env'   -> (env', ValExpr (Con "None" []))
    Returned env' v -> (env', v)

-- | Execute a block of statements in sequence, stopping at a `return`
execDefs :: Env -> [Option] -> [Def 'Desugared] -> Flow
execDefs env _ [] = Continue env
execDefs env opts (def:defs) =
  case execDef env opts def of
    Continue env' -> execDefs env' opts defs
    returned      -> returned

execDef :: Env -> [Option] -> Def 'Desugared -> Flow
execDef env opts (ValDef (VarLhs id _) e) =
  case bigStep env opts e of
    Right v -> Continue (bindHere id v env)
    Left err -> error err

execDef env opts (FunDefElaborated id _typeParams params _ body) =
  -- Make a closure capturing the environment and proceed
  -- (type parameters are erased at runtime: type application only affects
  -- typechecking, not evaluation)
  Continue (bindHere id (VClosure (map fst params) body env) env)

-- Return expression
execDef env opts (Return e) =
  case bigStep env opts e of
    Right v -> Returned env v
    Left err -> error err

-- Conditional: run the block of the first guard that holds, else the else
-- block. Blocks are not scopes of their own: what they assign stays bound.
execDef env opts (IfDef branches els) = go branches
  where
    go [] = execDefs env opts els
    go ((guard, block):rest) =
      case bigStep env opts guard of
        Right (ValExpr (Con "True" []))  -> execDefs env opts block
        Right (ValExpr (Con "False" [])) -> go rest
        Right _  -> error "Condition expects a boolean"
        Left err -> error err

-- Declarations only matter for typechecking
execDef env _ Declare{}   = Continue env
-- TODO: work out what handling we need here
execDef env _ TypeDef{}   = Continue env
execDef env _ DataDef{}   = Continue env
execDef env _ ImportDef{} = Continue env
execDef env _ ClassDef{}  = Continue env

-- **************************************
-- ** Interpreter for expressions
-- ***************************************

bigStep :: Env -> [Option] -> Expr -> Either String Value

bigStep env opts (App e1 es) = do
  v1 <- bigStep env opts e1
  apply v1 es
  where
    -- local loop: a Value cannot be wrapped back into an App node, and
    -- over-application must re-apply the resulting value to the leftover args
    apply (VClosure params body capturedEnv) es
      -- full or partial (curried) application
      | length es <= length params = do
          let (paramsHere, paramsRest) = splitAt (length es) params
          -- Evaluate the arguments
          vs <- mapM (bigStep env opts) es
          -- Make new environment for the closure, binding the parameters to the evaluated arguments
          let env' = Env { bindings = Map.fromList (zip paramsHere vs), parent = Just capturedEnv }
          if null paramsRest
            then Right $ snd $ interpretDefs env' opts body
            else Right $ VClosure paramsRest body env'

      -- over-application: apply the arguments this closure takes, then apply
      -- the resulting value to the rest
      | otherwise = do
          let (esHere, esRest) = splitAt (length params) es
          vs <- mapM (bigStep env opts) esHere
          let env' = Env { bindings = Map.fromList (zip params vs), parent = Just capturedEnv }
          apply (snd (interpretDefs env' opts body)) esRest

    apply (VPrimitive _ f) es = do
      vs <- mapM (bigStep env opts) es
      f vs

    apply _ _ = Left "Application expects a function"

-- e[args]: if e is an array, fetch an item. Otherwise it was a type
-- application, and types don't exist at runtime, so return e unchanged.
bigStep env opts (Index e args) = do
  v <- bigStep env opts e
  case (v, args) of
    (VArray arr, [i]) -> do
      iv <- bigStep env opts i
      case iv of
        ValExpr (NumInteger n)
          | inRange (bounds arr) n -> Right (arr ! n)
          | otherwise -> Left $ "Array index " ++ show n ++ " is out of bounds"
        _ -> Left "Array index must be an integer"
    (VArray _, _) -> Left "Array subscript expects exactly one index"
    _ -> Right v

bigStep env opts (Sig e _) = bigStep env opts e
bigStep env opts (Cast e) = bigStep env opts e
bigStep env opts (Var x) =
  case lookupBinding x env of
    Right v  -> Right v
    Left _   ->
      -- If the variable is not bound, check if it is a data constructor
      -- If so, return the constructor with no arguments
      case lookup x dataConstructors of
        Just _  -> Right (ValExpr (Con x []))
        Nothing -> Left $ "Unbound variable: " ++ x

bigStep env opts (Let x e1 e2) = do
  v1 <- bigStep env opts e1
  bigStep (bindHere x v1 env) opts e2

bigStep env opts (Case eg branchl branchr) = do
  error "Not implemented yet"
--   v <- bigStep env opts eg
--   case v of
--     Inl e1 -> bigStep ((fst branchl, e1) : env) opts (snd branchl)
--     Inr e2 -> bigStep ((fst branchr, e2) : env) opts (snd branchr)
--     _      -> Left "case expects a sum type"

bigStep env opts (Fst e) = do
  v <- bigStep env opts e
  case v of
    -- pair components are already in normal form
    ValExpr (Pair e1 _) -> Right $ ValExpr e1
    _         -> Left "fst expects a pair"
bigStep env opts (Snd e) = do
  v <- bigStep env opts e
  case v of
    ValExpr (Pair _ e2) -> Right $ ValExpr e2
    _         -> Left "snd expects a pair"

bigStep env opts (Pair e1 e2) = do
  v1 <- bigStep env opts e1 >>= valueToExpr
  v2 <- bigStep env opts e2 >>= valueToExpr
  return $ ValExpr $ Pair v1 v2
bigStep env opts (Lift e _) = bigStep env opts e
bigStep env opts (BinOp op e1 e2) = do
  v1 <- bigStep env opts e1 >>= valueToExpr
  v2 <- bigStep env opts e2 >>= valueToExpr
  ValExpr <$> case (v1, v2) of
    (NumFloat n1, NumFloat n2) ->
      case op of
        BinOpExp    -> return $ NumFloat $ n1 ** n2
        BinOpPlus   -> return $ NumFloat $ n1 + n2
        BinOpTimes  -> return $ NumFloat $ n1 * n2
        BinOpMinus  -> return $ NumFloat $ n1 - n2
        BinOpDivide -> if n2 /= 0
                      then return $ NumFloat $ n1 / n2
                      else Left "Division by zero"
        BinOpDivideInteger -> if n2 /= 0
                      then return $ NumFloat $ fromInteger (floor (n1 / n2) :: Integer)
                      else Left "Division by zero"
        BinOpAnd    -> Left "Logical AND is not defined for floats"
        BinOpOr     -> Left "Logical OR is not defined for floats"
    (NumInteger n1, NumInteger n2) ->
      case op of
        BinOpExp    -> return $ NumInteger $ floor $ ((fromInteger n1 ** fromInteger n2) :: Float)
        BinOpPlus   -> return $ NumInteger $ n1 + n2
        BinOpTimes  -> return $ NumInteger $ n1 * n2
        BinOpMinus  -> return $ NumInteger $ n1 - n2
        BinOpDivide -> if n2 /= 0
                      then return $ NumInteger $ n1 `div` n2
                      else Left "Division by zero"
        BinOpDivideInteger -> if n2 /= 0
                      then return $ NumInteger $ n1 `div` n2
                      else Left "Division by zero"
        BinOpAnd    -> Left "Logical AND is not defined for integers"
        BinOpOr     -> Left "Logical OR is not defined for integers"
    (Con b1 [], Con b2 []) ->
      case op of
        BinOpAnd ->
          case (b1, b2) of
            ("True", "True")   -> return $ Con "True" []
            ("True", "False")  -> return $ Con "False" []
            ("False", "True")  -> return $ Con "False" []
            ("False", "False") -> return $ Con "False" []
            _ -> Left "Logical AND operation expects two booleans"
        BinOpOr  ->
          case (b1, b2) of
            ("True", "True")   -> return $ Con "True" []
            ("True", "False")  -> return $ Con "True" []
            ("False", "True")  -> return $ Con "True" []
            ("False", "False") -> return $ Con "False" []
            _ -> Left "Logical OR operation expects two booleans"
        _ -> Left "Binary operation undefined for given inputs"
    _ -> Left "Error in binary operation evaluation"
bigStep env opts (UnOp op e) = do
  v <- bigStep env opts e >>= valueToExpr
  ValExpr <$> case v of
    (NumFloat n) ->
      case op of
        UnOpNegate -> return $ NumFloat $ -n
        UnOpNot    -> Left "Logical NOT is not defined for floats"
    (NumInteger n) ->
      case op of
        UnOpNegate -> return $ NumInteger $ -n
        UnOpNot    -> Left "Logical NOT is not defined for integers"
    (Con b []) ->
      case op of
        UnOpNot ->
          case b of
            "True" -> return $ Con "False" []
            "False" -> return $ Con "True" []
            _ -> Left "Logical NOT operation expects a boolean"
        UnOpNegate -> Left "Negation is not defined for booleans"
    _ -> Left "Error in unary operation evaluation"
bigStep env opts (Cond e1 e2 e3) = do
  v2 <- bigStep env opts e2
  case v2 of
    ValExpr (Con "True" [])  -> bigStep env opts e1
    ValExpr (Con "False" []) -> bigStep env opts e3
    _              -> Left "Condition expects a boolean"

-- Values
bigStep env opts (NumFloat f) = Right $ ValExpr $ NumFloat f
bigStep env opts (NumInteger n) = Right $ ValExpr $ NumInteger n
bigStep env opts (StringConst s) = Right $ ValExpr $ StringConst s
bigStep env opts Succ = Right $ ValExpr Succ
bigStep env opts Zero = Right $ ValExpr Zero
-- A lambda closes over its environment; its body becomes a single-return block
bigStep env opts (Abs params body) = Right $ VClosure (map fst params) [Return body] env
bigStep env opts (Con c es) = do
  vs <- mapM (\e -> bigStep env opts e >>= valueToExpr) es
  return $ ValExpr $ Con c vs

-- Array literal, e.g. [1.0, x * 2.0]
-- Evaluate each element, check it is a float, then build the array
-- Currently only works with floats
bigStep env opts (ArrayLit es) = do
  vs <- mapM (bigStep env opts) es -- evaluate each element to a Value
  return $ mkArray vs -- build an array from the Values