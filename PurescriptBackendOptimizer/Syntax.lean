module
public import PurescriptBackendOptimizer.CoreFn.Basic
public import PurescriptLanguageCstParser.Types.PType.FromToJson
public import NonEmpty.String
import Std.Data.TreeMap
import Std.Data.TreeSet

namespace PurescriptBackendOptimizer.Syntax

open PurescriptLanguageCstParser.Types (Ident ModuleName SourcePos)
open PurescriptBackendOptimizer.CoreFn
open NonEmpty.String

structure Level where
  value : Int
deriving BEq, Ord, Hashable, Repr

structure LocalRef where
  ident : Option Ident
  level : Level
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

def BackendOperator.map {a b : Type} (f : a → b) : BackendOperator a → BackendOperator b
  | .Op1 op val => .Op1 op (f val)
  | .Op2 op left right => .Op2 op (f left) (f right)

inductive BackendEffect (a : Type)
  | EffectRefNew (val : a)
  | EffectRefRead (ref : a)
  | EffectRefWrite (ref : a) (val : a)
deriving BEq, Repr

def BackendEffect.map {a b : Type} (f : a → b) : BackendEffect a → BackendEffect b
  | .EffectRefNew val => .EffectRefNew (f val)
  | .EffectRefRead ref => .EffectRefRead (f ref)
  | .EffectRefWrite ref val => .EffectRefWrite (f ref) (f val)

structure BackendProp (a : Type) where
  key : String
  value : a
deriving BEq, Repr

inductive BackendSyntax (a : Type)
  | Var (name : Qualified Ident)
  | Local (ident : Option Ident) (level : Level)
  | Lit (literal : Literal a)
  | App (abstraction : a) (arguments : Array a)
  | Abs (arguments : Array LocalRef) (body : a)
  | UncurriedApp (abstraction : a) (arguments : Array a)
  | UncurriedAbs (arguments : Array LocalRef) (body : a)
  | UncurriedEffectApp (abstraction : a) (arguments : Array a)
  | UncurriedEffectAbs (arguments : Array LocalRef) (body : a)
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

def BackendSyntax.map {a b : Type} (f : a → b) : BackendSyntax a → BackendSyntax b
  | .Var name => .Var name
  | .Local ident level => .Local ident level
  | .Lit literal => .Lit (literal.map f)
  | .App abstraction arguments => .App (f abstraction) (arguments.map f)
  | .Abs arguments body => .Abs arguments (f body)
  | .UncurriedApp abstraction arguments => .UncurriedApp (f abstraction) (arguments.map f)
  | .UncurriedAbs arguments body => .UncurriedAbs arguments (f body)
  | .UncurriedEffectApp abstraction arguments => .UncurriedEffectApp (f abstraction) (arguments.map f)
  | .UncurriedEffectAbs arguments body => .UncurriedEffectAbs arguments (f body)
  | .Accessor expression accessor => .Accessor (f expression) accessor
  | .Update expression updates =>
      .Update (f expression) (updates.map fun prop => { prop with value := f prop.value })
  | .CtorSaturated name constructorType properName ident fields =>
      .CtorSaturated name constructorType properName ident (fields.map fun (field, value) => (field, f value))
  | .CtorDef constructorType properName ident fieldNames =>
      .CtorDef constructorType properName ident fieldNames
  | .LetRec level bindings body =>
      .LetRec level (bindings.map fun (ident, value) => (ident, f value)) (f body)
  | .Let ident level value body =>
      .Let ident level (f value) (f body)
  | .EffectBind ident level value body =>
      .EffectBind ident level (f value) (f body)
  | .EffectPure value => .EffectPure (f value)
  | .EffectDefer value => .EffectDefer (f value)
  | .Branch branches default =>
      .Branch (branches.map fun pair => { fst := f pair.fst, snd := f pair.snd }) (f default)
  | .PrimOp op => .PrimOp (op.map f)
  | .PrimEffect effect => .PrimEffect (effect.map f)
  | .PrimUndefined => .PrimUndefined
  | .Fail message => .Fail message

def opChildren {a : Type} : BackendOperator a → Array a
  | .Op1 _ val => #[val]
  | .Op2 _ left right => #[left, right]

def effectChildren {a : Type} : BackendEffect a → Array a
  | .EffectRefNew val => #[val]
  | .EffectRefRead ref => #[ref]
  | .EffectRefWrite ref val => #[ref, val]

class HasSyntax (a : Type) where
  syntaxOf : a → Option (BackendSyntax a)

end Syntax
