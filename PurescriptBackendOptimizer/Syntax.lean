module
public import PurescriptBackendOptimizer.CoreFn.Basic
public import PurescriptLanguageCstParser.Types.PType.FromToJson
public import NonEmpty.String
import Std.Data.TreeMap
import Std.Data.TreeSet
import NonEmpty.ArrayUtil
import NonEmpty.ArrayCorrectByConstruction.Basic
public import PurescriptBackendOptimizer.Pair
@[expose] public section
namespace PurescriptBackendOptimizer.Syntax

open PurescriptLanguageCstParser.Types (Ident ModuleName SourcePos)
open PurescriptBackendOptimizer.CoreFn
open NonEmpty.ArrayCorrectByConstruction
open NonEmpty.String

def Level := Int
deriving BEq, Ord, Hashable, Repr

structure LocalRef where
  ident : Option Ident
  level : Level
deriving BEq, Ord, Hashable, Repr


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

namespace BackendOperator

def map (f : α → β) : BackendOperator α → BackendOperator β
  | .Op1 op val => .Op1 op (f val)
  | .Op2 op left right => .Op2 op (f left) (f right)

def mapM [Monad m] (f : α → m β) : BackendOperator α → m (BackendOperator β)
  | .Op1 op val => .Op1 op <$> f val
  | .Op2 op left right => .Op2 op <$> f left <*> f right

def foldMap (op : ω → ω → ω) (f : α → ω) : BackendOperator α → ω
  | .Op1 _ val => f val
  | .Op2 _ left right => op (f left) (f right)

def foldl (f : β → α → β) (init : β) : BackendOperator α → β
  | .Op1 _ val => f init val
  | .Op2 _ left right => f (f init left) right

def foldr (f : α → β → β) (init : β) : BackendOperator α → β
  | .Op1 _ val => f val init
  | .Op2 _ left right => f left (f right init)

end BackendOperator

instance : Functor BackendOperator where
  map := BackendOperator.map

inductive BackendEffect (a : Type)
  | EffectRefNew (val : a)
  | EffectRefRead (ref : a)
  | EffectRefWrite (ref : a) (val : a)
deriving BEq, Repr

namespace BackendEffect

def map (f : α → β) : BackendEffect α → BackendEffect β
  | .EffectRefNew val => .EffectRefNew (f val)
  | .EffectRefRead ref => .EffectRefRead (f ref)
  | .EffectRefWrite ref val => .EffectRefWrite (f ref) (f val)

def mapM [Monad m] (f : α → m β) : BackendEffect α → m (BackendEffect β)
  | .EffectRefNew val => .EffectRefNew <$> f val
  | .EffectRefRead ref => .EffectRefRead <$> f ref
  | .EffectRefWrite ref val => .EffectRefWrite <$> f ref <*> f val

def foldMap (op : ω → ω → ω) (f : α → ω) : BackendEffect α → ω
  | .EffectRefNew val => f val
  | .EffectRefRead ref => f ref
  | .EffectRefWrite ref val => op (f ref) (f val)

def foldl (f : β → α → β) (init : β) : BackendEffect α → β
  | .EffectRefNew val => f init val
  | .EffectRefRead ref => f init ref
  | .EffectRefWrite ref val => f (f init ref) val

def foldr (f : α → β → β) (init : β) : BackendEffect α → β
  | .EffectRefNew val => f val init
  | .EffectRefRead ref => f ref init
  | .EffectRefWrite ref val => f ref (f val init)

end BackendEffect

instance : Functor BackendEffect where
  map := BackendEffect.map

structure BackendProp (a : Type) where
  key : String
  value : a
deriving BEq, Repr

namespace BackendProp

def map (f : α → β) (p : BackendProp α) : BackendProp β :=
  { p with value := f p.value }

def mapM [Monad m] (f : α → m β) (p : BackendProp α) : m (BackendProp β) :=
  BackendProp.mk p.key <$> f p.value

end BackendProp

instance : Functor BackendProp where
  map := BackendProp.map

inductive BackendSyntax (a : Type)
  | Var (name : Qualified Ident)
  | Local (ident : Option Ident) (level : Level)
  | Lit (literal : Literal a)
  | App (abstraction : a) (arguments : NonEmptyArray a)
  | Abs (arguments : NonEmptyArray LocalRef) (body : a)
  | UncurriedApp (abstraction : a) (arguments : Array a)
  | UncurriedAbs (arguments : Array LocalRef) (body : a)
  | UncurriedEffectApp (abstraction : a) (arguments : Array a)
  | UncurriedEffectAbs (arguments : Array LocalRef) (body : a)
  | Accessor (expression : a) (accessor : BackendAccessor)
  | Update (expression : a) (updates : Array (BackendProp a))
  | CtorSaturated (name : Qualified Ident) (constructorType : ConstructorType) (properName : ProperName) (ident : Ident) (fields : Array (String × a))
  | CtorDef (constructorType : ConstructorType) (properName : ProperName) (ident : Ident) (fieldNames : Array String)
  | LetRec (level : Level) (bindings : NonEmptyArray (Ident × a)) (body : a)
  | Let (ident : Option Ident) (level : Level) (value : a) (body : a)
  | EffectBind (ident : Option Ident) (level : Level) (value : a) (body : a)
  | EffectPure (value : a)
  | EffectDefer (value : a)
  | Branch (branches : NonEmptyArray (Pair a)) (default : a)
  | PrimOp (op : BackendOperator a)
  | PrimEffect (effect : BackendEffect a)
  | PrimUndefined
  | Fail (message : String)
deriving BEq, Repr

namespace BackendSyntax

open NonEmptyArray



def mapM [Monad m] (f : α → m β) : BackendSyntax α → m (BackendSyntax β)
  | .Var name => pure (.Var name)
  | .Local ident level => pure (.Local ident level)
  | .Lit literal => .Lit <$> literal.mapM f
  | .App abstraction arguments => .App <$> f abstraction <*> arguments.mapM f
  | .Abs arguments body => .Abs arguments <$> f body
  | .UncurriedApp abstraction arguments => .UncurriedApp <$> f abstraction <*> arguments.mapM f
  | .UncurriedAbs args body => .UncurriedAbs args <$> f body
  | .UncurriedEffectApp abstraction arguments => .UncurriedEffectApp <$> f abstraction <*> arguments.mapM f
  | .UncurriedEffectAbs arguments body => .UncurriedEffectAbs arguments <$> f body
  | .Accessor expression accessor => flip .Accessor accessor <$> f expression
  | .Update expression updates => .Update <$> f expression <*> updates.mapM (fun prop => prop.mapM f)
  | .CtorSaturated name constructorType properName ident fields =>
      .CtorSaturated name constructorType properName ident <$> fields.mapM (fun (field, value) => (field, ·) <$> f value)
  | .CtorDef constructorType properName ident fieldNames => pure (.CtorDef constructorType properName ident fieldNames)
  | .LetRec level bindings body => .LetRec level <$> bindings.mapM (fun (ident, value) => (ident, ·) <$> f value) <*> f body
  | .Let ident level value body => .Let ident level <$> f value <*> f body
  | .EffectBind ident level value body => .EffectBind ident level <$> f value <*> f body
  | .EffectPure value => .EffectPure <$> f value
  | .EffectDefer value => .EffectDefer <$> f value
  | .Branch branches default => .Branch <$> branches.mapM (fun pair => pair.mapM f) <*> f default
  | .PrimOp op => .PrimOp <$> op.mapM f
  | .PrimEffect effect => .PrimEffect <$> effect.mapM f
  | .PrimUndefined => pure .PrimUndefined
  | .Fail message => pure (.Fail message)

def map (f : α → β) (expr : BackendSyntax α) : BackendSyntax β :=
  Id.run (expr.mapM (fun a => pure (f a)))

def foldMap (op : ω → ω → ω) (init : ω) (f : α → ω) : BackendSyntax α → ω
  | .Var _ => init
  | .Local _ _ => init
  | .Lit literal => literal.foldMap op init f
  | .App abstraction arguments => op (f abstraction) (arguments.foldMap op f)
  | .Abs _ body => f body
  | .UncurriedApp abstraction arguments =>
      NonEmpty.ArrayUtil.foldMap op f (f abstraction) arguments
  | .UncurriedAbs _ body => f body
  | .UncurriedEffectApp abstraction arguments =>
      NonEmpty.ArrayUtil.foldMap op f (f abstraction) arguments
  | .UncurriedEffectAbs _ body => f body
  | .Accessor expression _ => f expression
  | .Update expression updates =>
      NonEmpty.ArrayUtil.foldMap op (fun x => f x.value) (f expression) updates
  | .CtorSaturated _ _ _ _ fields =>
      NonEmpty.ArrayUtil.foldMap op (fun (_, value) => f value) init fields
  | .CtorDef _ _ _ _ => init
  | .LetRec _ bindings body => op (bindings.foldMap op (fun (_, value) => f value)) (f body)
  | .Let _ _ value body => op (f value) (f body)
  | .EffectBind _ _ value body => op (f value) (f body)
  | .EffectPure value => f value
  | .EffectDefer value => f value
  | .Branch branches default => op (branches.foldMap op (fun pair => pair.foldMap op f)) (f default)
  | .PrimOp op_val => op_val.foldMap op f
  | .PrimEffect effect => effect.foldMap op f
  | .PrimUndefined => init
  | .Fail _ => init

def foldl (f : β → α → β) (init : β) : BackendSyntax α → β
  | .Var _ => init
  | .Local _ _ => init
  | .Lit literal => literal.foldl f init
  | .App abstraction arguments => arguments.toArr.foldl f (f init abstraction)
  | .Abs _ body => f init body
  | .UncurriedApp abstraction arguments => arguments.foldl f (f init abstraction)
  | .UncurriedAbs _ body => f init body
  | .UncurriedEffectApp abstraction arguments => arguments.foldl f (f init abstraction)
  | .UncurriedEffectAbs _ body => f init body
  | .Accessor expression _ => f init expression
  | .Update expression updates => updates.foldl (fun acc x => f acc x.value) (f init expression)
  | .CtorSaturated _ _ _ _ fields => fields.foldl (fun acc (_, value) => f acc value) init
  | .CtorDef _ _ _ _ => init
  | .LetRec _ bindings body => f (bindings.toArr.foldl (fun acc (_, value) => f acc value) init) body
  | .Let _ _ value body => f (f init value) body
  | .EffectBind _ _ value body => f (f init value) body
  | .EffectPure value => f init value
  | .EffectDefer value => f init value
  | .Branch branches default => f (branches.toArr.foldl (fun acc pair => pair.foldl f acc) init) default
  | .PrimOp op => op.foldl f init
  | .PrimEffect effect => effect.foldl f init
  | .PrimUndefined => init
  | .Fail _ => init

def foldr (f : α → β → β) (init : β) : BackendSyntax α → β
  | .Var _ => init
  | .Local _ _ => init
  | .Lit literal => literal.foldr f init
  | .App abstraction arguments => f abstraction (arguments.toArr.foldr f init)
  | .Abs _ body => f body init
  | .UncurriedApp abstraction arguments => f abstraction (arguments.foldr f init)
  | .UncurriedAbs _ body => f body init
  | .UncurriedEffectApp abstraction arguments => f abstraction (arguments.foldr f init)
  | .UncurriedEffectAbs _ body => f body init
  | .Accessor expression _ => f expression init
  | .Update expression updates => f expression (updates.foldr (fun x acc => f x.value acc) init)
  | .CtorSaturated _ _ _ _ fields => fields.foldr (fun (_, value) acc => f value acc) init
  | .CtorDef _ _ _ _ => init
  | .LetRec _ bindings body => bindings.toArr.foldr (fun (_, value) acc => f value acc) (f body init)
  | .Let _ _ value body => f value (f body init)
  | .EffectBind _ _ value body => f value (f body init)
  | .EffectPure value => f value init
  | .EffectDefer value => f value init
  | .Branch branches default => branches.toArr.foldr (fun pair acc => pair.foldr f acc) (f default init)
  | .PrimOp op => op.foldr f init
  | .PrimEffect effect => effect.foldr f init
  | .PrimUndefined => init
  | .Fail _ => init

end BackendSyntax

instance : Functor BackendSyntax where
  map := BackendSyntax.map

def opChildren : BackendOperator a → Array a
  | .Op1 _ val => #[val]
  | .Op2 _ left right => #[left, right]

def effectChildren : BackendEffect a → Array a
  | .EffectRefNew val => #[val]
  | .EffectRefRead ref => #[ref]
  | .EffectRefWrite ref val => #[ref, val]

class HasSyntax (a : Type) where
  syntaxOf : a → Option (BackendSyntax a)

end Syntax
