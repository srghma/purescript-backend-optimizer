import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.CoreFn

namespace PureScript.Backend.Optimizer.Syntax

open PureScript.Backend.Optimizer.CoreFn

structure Level where
  value : Int
deriving BEq, Ord, Hashable, Repr

structure Pair (a : Type) where
  fst : a
  snd : a
deriving BEq, Hashable, Repr

inductive BackendAccessor
  | GetProp (name : String)
  | GetIndex (index : Int)
  | GetCtorField (typeName : Qualified Ident) (constructorType : ConstructorType) (properName : ProperName) (ident : Ident) (fieldName : String) (index : Int)
deriving BEq, Ord, Hashable, Repr

inductive BackendOperatorOrd
  | OpEq
  | OpNotEq
  | OpGt
  | OpGte
  | OpLt
  | OpLte
deriving BEq, Ord, Hashable, Repr

inductive BackendOperatorNum
  | OpAdd
  | OpDivide
  | OpMultiply
  | OpSubtract
deriving BEq, Ord, Hashable, Repr

inductive BackendOperator1
  | OpBooleanNot
  | OpIntBitNot
  | OpIntNegate
  | OpNumberNegate
  | OpArrayLength
  | OpIsTag (typeName : Qualified Ident)
deriving BEq, Ord, Hashable, Repr

inductive BackendOperator2
  | OpArrayIndex
  | OpBooleanAnd
  | OpBooleanOr
  | OpBooleanOrd (op : BackendOperatorOrd)
  | OpCharOrd (op : BackendOperatorOrd)
  | OpIntBitAnd
  | OpIntBitOr
  | OpIntBitShiftLeft
  | OpIntBitShiftRight
  | OpIntBitXor
  | OpIntBitZeroFillShiftRight
  | OpIntNum (op : BackendOperatorNum)
  | OpIntOrd (op : BackendOperatorOrd)
  | OpNumberNum (op : BackendOperatorNum)
  | OpNumberOrd (op : BackendOperatorOrd)
  | OpStringAppend
  | OpStringOrd (op : BackendOperatorOrd)
deriving BEq, Ord, Hashable, Repr

inductive BackendOperator (a : Type)
  | Op1 (op : BackendOperator1) (val : a)
  | Op2 (op : BackendOperator2) (left : a) (right : a)
deriving BEq, Repr

inductive BackendEffect (a : Type)
  | EffectRefNew (val : a)
  | EffectRefRead (ref : a)
  | EffectRefWrite (ref : a) (val : a)
deriving BEq, Repr

structure BackendProp (a : Type) where
  key : String
  value : a
deriving BEq, Repr

inductive BackendSyntax (a : Type)
  | Var (name : Qualified Ident)
  | Local (ident : Option Ident) (level : Level)
  | Lit (literal : Literal a)
  | App (abstraction : a) (arguments : Array a)
  | Abs (arguments : Array (Option Ident × Level)) (body : a)
  | UncurriedApp (abstraction : a) (arguments : Array a)
  | UncurriedAbs (arguments : Array (Option Ident × Level)) (body : a)
  | UncurriedEffectApp (abstraction : a) (arguments : Array a)
  | UncurriedEffectAbs (arguments : Array (Option Ident × Level)) (body : a)
  | Accessor (expression : a) (accessor : BackendAccessor)
  | Update (expression : a) (updates : Array (BackendProp a))
  | CtorSaturated (name : Qualified Ident) (constructorType : ConstructorType) (properName : ProperName) (ident : Ident) (fields : Array (String × a))
  | CtorDef (constructorType : ConstructorType) (properName : ProperName) (ident : Ident) (fieldNames : Array String)
  | LetRec (level : Level) (bindings : Array (Ident × a)) (body : a)
  | Let (ident : Option Ident) (level : Level) (value : a) (body : a)
  | EffectBind (ident : Option Ident) (level : Level) (value : a) (body : a)
  | EffectPure (value : a)
  | EffectDefer (value : a)
  | Branch (branches : Array (Pair a)) (default : a)
  | PrimOp (op : BackendOperator a)
  | PrimEffect (effect : BackendEffect a)
  | PrimUndefined
  | Fail (message : String)
deriving BEq, Repr

class HasSyntax (a : Type) where
  syntaxOf : a -> Option (BackendSyntax a)

end PureScript.Backend.Optimizer.Syntax
