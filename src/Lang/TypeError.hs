{-# LANGUAGE DataKinds #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE FlexibleInstances #-}

module Lang.TypeError where

import Lang.Syntax

-- | Comprehensive type error type for the cosi language
data TypeError
  -- Variable errors
  = VariableNotFound Identifier
    -- A declared variable used where it is definitely (False) or possibly
    -- (True) unassigned
  | UnassignedVariable Identifier Bool
  | VariableAlreadyDeclared Identifier
  | ImportedNameRedeclared Identifier

  -- Statement errors
    -- Branches of a conditional assign a variable at different types
  | BranchTypeMismatch Identifier (Type 0) (Type 0)
  | UnreachableStatement
    -- Branches of a conditional expression synthesise different types
  | ConditionalBranchMismatch (Type 0) (Type 0)
  
  -- Type checking errors
  | TypeMismatch { expected :: Type 0, actual :: Type 0 }
  | TypeCheckFailure { inferredType :: Type 0, checkType :: Type 0, reason :: String }
  | CannotSynthType Expr
  | ExpectingNumericType (Type 0)
  | ExpectingBooleanType (Type 0)
  | ExpectingFunctionType Expr (Type 0)
  | ExpectingProductType Expr (Type 0)
  | ExpectingSumType Expr
  | ExpectingPolymorphicType (Type 0)
  | NonProductTypeToPair (Type 0)
  | FunctionAbstractionTypeMismatch { expectedArg :: Type 0, actualArg :: Type 0 }
  | ExplicitSignatureCheckFailure (Type 0) TypeError
  | CannotProjectFromType (Type 0) String
  
  -- Description/grading errors  
  | DescriptionEqualityFailure (Type 0) (Type 0)
  | CannotComputeDescriptionRepresentation (Type 0)
  | OverlappingDescriptionConflict Identifier (Type 0) (Type 0)
  | DescriptionKeyMismatch [Identifier] [Identifier]
  | AbelianGroupMismatch (Type 0) (Type 0)
  | TypeTreeMismatch (Type 0) (Type 0)
  | MismatchedDescriptionReprTypes
  | BaseTypeMismatch Identifier Identifier
  | DimensionAndUnitIncoherence { dimension :: Type 0, unit :: Type 0}
  -- | Two components of a description that a coherence map relates but which
  -- do not agree: the first, and the one which determines it otherwise
  | DescriptionIncoherence (Type 0) (Type 0)
  | AffineSpaceScalingUnsupported BinOp (Type 0) String
  | AffineSpaceProductUndefined (Type 0) (Type 0)
  | AffineSpacePowerUndefined (Type 0)
  | DescriptionAlignmentFailure Identifier (Type 0) (Type 0)
  
  -- Kinding errors
  | KindMismatch { expectedKind :: Type 1, actualKind :: Type 1, typeInQuestion :: Maybe (Type 0) }
  | UnknownTypeConstructor Identifier
  | ExpectingFunctionKind (Type 1)
  | ExpectingFunctionSort (Type 2)
  | CannotInferKind (Type 0)
  | SortMismatch { expectedSort :: Type 2, actualSort :: Type 2, kindInQuestion :: Type 1 }
  
  -- Operator errors
  | BinaryOperatorTypeError BinOp TypeError
  | BinaryOperatorDescriptionMismatch BinOp (Type 0) (Type 0)
  | UnaryOperatorTypeError UnOp TypeError
  
  -- Abstraction and polymorphism errors
  | FreeVariablesInAbstraction [Identifier]
  | TermLevelTypeAbstraction Identifier
  | TypeApplicationExpectsType
  | NotAType Expr -- E.g. id[3.5 + x] doesn't work
  | ExpectingIndexableType (Type 0) -- e.g. 5.0[0] doesn't work
  | ArrayIndexArity Int -- e.g. arr[1,2] when arr is a 1D array doesn't work
  | ExpectingArrayType (Type 0) -- e.g. x : float = [1.0, 2.0] doesn't work

  -- Program well-formedness errors
  | WellFormednessError WellFormednessError

  -- Class declaration errors
  | ClosedKindExtension (Type 1)                       -- class extends a kind that is not open
  | ClassMemberKindMismatch Identifier (Type 1) (Type 1) -- member, class kind, member kind
  | ConstructorRedeclared Identifier (Type 1)          -- constructor declared twice at this kind
  
  -- Generic/contextual errors
  | ContextualError String
  
  -- Nested/chained errors
  | ChainedError TypeError TypeError

  -- Source location annotation
  | Located SrcPos TypeError

  deriving (Show)

data WellFormednessError
  = MissingParameterAnnotation Identifier
  | DuplicateParameterAnnotation Identifier
    -- A class declaration (declaring the given constructors) inside a function
  | NestedClassDeclaration [Identifier]
  deriving (Show)

class MonadAlt m where
  (<|>) :: m a -> m a -> m a

instance MonadAlt (Either TypeError) where
  Left err <|> Left err' = Left err
  Right x <|> _ = Right x
  _ <|> Right x = Right x

instance MonadAlt Maybe where
  Nothing <|> Nothing = Nothing
  Just x <|> _ = Just x
  _ <|> Just x = Just x

-- | Annotate a type error with a source position if it isn't already annotated
annotateWith :: Maybe SrcPos -> Either TypeError a -> Either TypeError a
annotateWith (Just p) (Left err) | not (isLocated err) = Left (Located p err)
annotateWith _ r = r

isLocated :: TypeError -> Bool
isLocated (Located _ _) = True
isLocated _ = False

