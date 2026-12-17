{-# LANGUAGE DataKinds #-}
{-# LANGUAGE GADTs #-}

-- | Extracts a cosi program into an equivalent Python program.
--
-- This works by pretty printing the AST in much the same shape as
-- Lang.PrettyPrint" but erasing everything that has no run-time meaning
-- once translated to Python: type signatures, casts, lifts, and type
-- abstraction/application. These are all erasable accroding to the Lang.Semantics
-- so dropping them and keeping the underlying term preserves cosi's behaviour.
module Lang.ExtractPy (extractProgram, extractModule) where

import Lang.Syntax
import Lang.PrettyPrint (pprint, isLexicallyAtomic)

import Data.List (intercalate, isInfixOf)

-- | Render a whole (parsed) cosi program as Python source.
--
-- The result always ends by printing `it`, seeded to `None` up front so a
-- program that never binds it still prints something -- this mirrors
-- "Lang.Semantics".`interpretDefs`'s own fallback (@lookup "it" env@,
-- defaulting to @None@), so the printed value matches what @cosi@ itself
-- prints for the same program.
extractProgram :: Maybe String -> Program 'Parsed -> String
extractProgram original defs =
  let (imports, body) = extractTopLevel defs
      preamble = ["it = None"]
      trailer  = ["print(it)"]
  in unlines (extractHeader original body ++ imports ++ preamble ++ body ++ trailer)

-- | Render an imported module as Python source: as for a program, but without
-- setting up and printing `it`, which would otherwise happen on import.
extractModule :: String -> Program 'Parsed -> String
extractModule original defs =
  let (imports, body) = extractTopLevel defs
  in unlines (extractHeader (Just original) body ++ imports ++ body)

extractHeader :: Maybe String -> [String] -> [String]
extractHeader original body =
  let whence = case original of
                 Nothing -> "a cosi program"
                 Just filename -> "cosi program " ++ filename
  in ("# Generated from " ++ whence ++ " by --extract-py")
     : if any ("math.sqrt(" `isInfixOf`) body then ["import math", ""] else [""]

-- | Split the top level into imports and the rest, as imports go first (so
-- that a program's `it` is set to `None` after anything they bring in)
extractTopLevel :: Program 'Parsed -> ([String], [String])
extractTopLevel defs =
  ( [ extractImport spec | ImportDef spec <- defs ]
  , concatMap (extractDef TopLevel) (filter (not . isImport) defs) )
  where
    isImport (ImportDef _) = True
    isImport _             = False

-- | Whether a definition sits at the top level of the program or inside a
-- function body: a top-level @return@ sets @it@, whereas inside a @def@ it
-- is a real Python @return@.
data Scope = TopLevel | InFunction

extractDef :: Scope -> Def 'Parsed -> [String]
extractDef _ (ValDef lhs e)   = [extractLhs lhs ++ " = " ++ pyExpr e]
extractDef TopLevel (Return e)   = ["it = " ++ pyExpr e]
extractDef InFunction (Return e) = ["return " ++ pyExpr e]
extractDef _ (FunDef name _ params _ body) =
  ("def " ++ name ++ "(" ++ intercalate ", " (map fst params) ++ "):")
  : map ("    " ++) (orPass (concatMap (extractDef InFunction) body))
extractDef scope (IfDef ((guard, block):elifs) els) =
  (("if " ++ pyExpr guard ++ ":") : indentBlock block)
  ++ concat [ ("elif " ++ pyExpr g ++ ":") : indentBlock b | (g, b) <- elifs ]
  ++ (if null els then [] else "else:" : indentBlock els)
  where indentBlock b = map ("    " ++) (orPass (concatMap (extractDef scope) b))
extractDef _ (IfDef [] els) = concatMap (extractDef TopLevel) els
extractDef _ (AnnDef _ _)     = []
extractDef _ (TypeDef _ _ _)  = []
extractDef _ (DataDef _ _ _)  = []
extractDef _ (ClassDef _ _ _) = []
extractDef _ (ImportDef spec) = [extractImport spec]

-- | A Python block must have at least one statement
orPass :: [String] -> [String]
orPass [] = ["pass"]
orPass ls = ls

-- | Assignment targets, mirroring the source: a plain variable, or a
-- (possibly nested) pair, which becomes Python's native tuple unpacking.
extractLhs :: Lhs 'Parsed -> String
extractLhs (VarLhs x _)    = x
extractLhs (PairLhs l1 l2) = "(" ++ extractLhs l1 ++ ", " ++ extractLhs l2 ++ ")"

extractImport :: ImportSpec -> String
extractImport (ImportModule m)   = "import " ++ m
extractImport (ImportAll m)      = "from " ++ m ++ " import *"
extractImport (ImportOnly m ids) = "from " ++ m ++ " import " ++ intercalate ", " ids

--------------------------------------------------------------------------------
-- Expressions
--------------------------------------------------------------------------------

bracketPy :: Expr -> String
bracketPy e | isLexicallyAtomic e = pyExpr e
            | otherwise    = "(" ++ pyExpr e ++ ")"

-- | Pretty print a cosi expression as Python.
pyExpr :: Expr -> String
pyExpr (Abs params e)         = "lambda " ++ intercalate ", " (map fst params) ++ ": " ++ pyExpr e
pyExpr (App (Var "sqrt") [e]) = "math.sqrt(" ++ pyExpr e ++ ")"
-- SI conversions only change the type (they are the identity on values)
pyExpr (App (Var f) [e]) | f `elem` ["to_SI", "from_SI"] = "(" ++ pyExpr e ++ ")"
pyExpr (App e1 es)            = bracketPy e1 ++ "(" ++ intercalate ", " (map pyExpr es) ++ ")"
pyExpr (Var var)              = var
-- Type indexing/application, signatures, casts and lifts are all
-- run-time identities: erase them and keep the underlying term.
pyExpr (Index e _)            = pyExpr e
pyExpr (Sig e _)              = pyExpr e
pyExpr (Cast e)               = pyExpr e
-- let becomes an immediately-applied lambda
pyExpr (Let x e1 e2)          = "(lambda " ++ x ++ ": " ++ pyExpr e2 ++ ")(" ++ pyExpr e1 ++ ")"
pyExpr Zero                   = "0"
pyExpr Succ                   = "(lambda _n: _n + 1)"
pyExpr (Pair e1 e2)          = "(" ++ pyExpr e1 ++ ", " ++ pyExpr e2 ++ ")"
pyExpr (Fst e)                = bracketPy e ++ "[0]"
pyExpr (Snd e)                = bracketPy e ++ "[1]"
-- Sum types/case are not implemented in Lang.Semantics either, so there is
-- no behaviour to preserve here; fail loudly if it's ever evaluated.
pyExpr (Case _ _ _)           =
  "throw(NotImplementedError(\"case is not supported by --extract-py\"))"
pyExpr (BinOp op e1 e2)       = bracketPy e1 ++ " " ++ pprint op ++ " " ++ bracketPy e2
pyExpr (UnOp op e)            = pprint op ++ bracketPy e
pyExpr (Lift e _)             = pyExpr e
pyExpr (NumFloat f)           = show f
pyExpr (NumInteger n)         = show n
pyExpr (StringConst s)        = pyStringLit s
pyExpr (Cond e1 e2 e3)        = pyExpr e1 ++ " if " ++ pyExpr e2 ++ " else " ++ pyExpr e3
pyExpr (Con c [])             = c
pyExpr (Con c es)             = c ++ "(" ++ intercalate ", " (map pyExpr es) ++ ")"
pyExpr (ArrayLit es)          = "[" ++ intercalate ", " (map pyExpr es) ++ "]"

-- | Render a Haskell string as a Python string literal, escaping only the
-- characters that need it and passing everything else through untouched.
pyStringLit :: String -> String
pyStringLit s = "\"" ++ concatMap escape s ++ "\""
  where
    escape '"'  = "\\\""
    escape '\\' = "\\\\"
    escape '\n' = "\\n"
    escape '\t' = "\\t"
    escape '\r' = "\\r"
    escape c    = [c]
