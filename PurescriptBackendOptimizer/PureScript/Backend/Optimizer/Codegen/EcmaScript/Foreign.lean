import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.CoreFn
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Semantics
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Semantics.Foreign
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Syntax
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Utils
import Std.Data.TreeMap

namespace PureScript.Backend.Optimizer.Codegen.EcmaScript.Foreign

open PureScript.Backend.Optimizer.CoreFn
open PureScript.Backend.Optimizer.Semantics
open PureScript.Backend.Optimizer.Semantics.Foreign
open PureScript.Backend.Optimizer.Syntax
open PureScript.Backend.Optimizer.Utils

private def litInt (n : Int) : BackendSemantics :=
  .NeutLit (.LitInt n)

private def litNumber (n : Float) : BackendSemantics :=
  .NeutLit (.LitNumber n)

private def litChar (c : Char) : BackendSemantics :=
  .NeutLit (.LitChar c)

private def litString (s : String) : BackendSemantics :=
  .NeutLit (.LitString s)

private def mkEvalEnv (env : SemEnv) : Env :=
  { currentModule := env.currentModule
    , locals := env.locals
    , directives := env.directives
    , implementations := ∅
    , foreignSemantics := ∅
  }

private def showLit (matcher : BackendSemantics → Option String) : ForeignEval :=
  fun _ _ _ spine =>
    match spine with
    | #[.ExternApp #[sem]] =>
        match matcher sem with
        | some value => some (litString value)
        | none => none
    | _ => none

private def posInf : Float :=
  Float.ofBits (0x7ff0000000000000 : UInt64)

private def negInf : Float :=
  Float.ofBits (0xfff0000000000000 : UInt64)

private def dataArrayIndexImpl : ForeignSemantics :=
  (qualified "Data.Array" "indexImpl", fun fuel env _ spine =>
    match spine with
    | #[.ExternUncurriedApp #[just, nothing, arr, ix]] =>
        let evalEnv := mkEvalEnv env
        let cond :=
          evalPrimOp fuel evalEnv
            (.Op2 .OpBooleanAnd
              (evalPrimOp fuel evalEnv (.Op2 (.OpIntOrd .OpGte) ix (liftInt 0)))
              (evalPrimOp fuel evalEnv (.Op2 (.OpIntOrd .OpLt) ix (evalPrimOp fuel evalEnv (.Op1 .OpArrayLength arr)))))
        let hit :=
          evalApp fuel evalEnv just #[evalPrimOp fuel evalEnv (.Op2 .OpArrayIndex arr ix)]
        some <|
          evalBranches fuel
            #[((fun _ => cond), (fun _ => hit))]
            (fun _ => nothing)
    | _ => none)

private def unsafeSTCoerce : ForeignEval :=
  fun _ _ _ spine =>
    match spine with
    | #[.ExternApp #[ref]] => some (.SemEffectPure ref)
    | _ => none

private def dataArrayStUnsafeFreeze : ForeignSemantics :=
  (qualified "Data.Array.ST" "unsafeFreeze", unsafeSTCoerce)

private def dataBoundedTopInt : ForeignSemantics :=
  (qualified "Data.Bounded" "topInt", fun _ _ _ spine => if spine.isEmpty then some (litInt 2147483647) else none)

private def dataBoundedBottomInt : ForeignSemantics :=
  (qualified "Data.Bounded" "bottomInt", fun _ _ _ spine => if spine.isEmpty then some (litInt (-2147483648)) else none)

private def dataBoundedTopNumber : ForeignSemantics :=
  (qualified "Data.Bounded" "topNumber", fun _ _ _ spine => if spine.isEmpty then some (litNumber posInf) else none)

private def dataBoundedBottomNumber : ForeignSemantics :=
  (qualified "Data.Bounded" "bottomNumber", fun _ _ _ spine => if spine.isEmpty then some (litNumber negInf) else none)

private def dataBoundedTopChar : ForeignSemantics :=
  (qualified "Data.Bounded" "topChar", fun _ _ _ spine => if spine.isEmpty then some (litChar (Char.ofNat 0x10FFFF)) else none)

private def dataBoundedBottomChar : ForeignSemantics :=
  (qualified "Data.Bounded" "bottomChar", fun _ _ _ spine => if spine.isEmpty then some (litChar '\x00') else none)

private def dataEnumToCharCode : ForeignSemantics :=
  (qualified "Data.Enum" "toCharCode", fun _ _ _ spine =>
    match spine with
    | #[.ExternApp #[.NeutLit (.LitChar c)]] => some (litInt (Int.ofNat c.val.toNat))
    | _ => none)

private def dataShowShowStringImpl : ForeignSemantics :=
  (qualified "Data.Show" "showStringImpl", showLit (fun
    | .NeutLit (.LitString s) => some (reprStr s)
    | _ => none))

private def dataShowShowIntImpl : ForeignSemantics :=
  (qualified "Data.Show" "showIntImpl", showLit (fun
    | .NeutLit (.LitInt n) => some (toString n)
    | _ => none))

private def dataShowShowNumberImpl : ForeignSemantics :=
  (qualified "Data.Show" "showNumberImpl", showLit (fun
    | .NeutLit (.LitNumber n) => some (toString n)
    | _ => none))

private def dataShowShowCharImpl : ForeignSemantics :=
  (qualified "Data.Show" "showCharImpl", showLit (fun
    | .NeutLit (.LitChar c) => some (reprStr c)
    | _ => none))

private def dataShowShowArrayImpl : ForeignSemantics :=
  (qualified "Data.Show" "showArrayImpl", fun fuel env _ spine =>
    match spine with
    | #[.ExternApp #[showDict, .NeutLit (.LitArray arr)]] =>
        let evalEnv := mkEvalEnv env
        let appendStrings (l r : BackendSemantics) := evalPrimOp fuel evalEnv (.Op2 .OpStringAppend l r)
        let showVal (value : BackendSemantics) := evalApp fuel evalEnv showDict #[value]
        match foldr1Array (fun next acc => appendStrings (showVal next) (appendStrings (litString ",") acc))
            (fun last => appendStrings (showVal last) (litString "]")) arr with
        | some tail => some (appendStrings (litString "[") tail)
        | none => some (litString "[]")
    | _ => none)

private def dataUnitUnit : ForeignSemantics :=
  (qualified "Data.Unit" "unit", fun _ _ _ spine => if spine.isEmpty then some .NeutPrimUndefined else none)

private def foreignObjectMember : ForeignSemantics :=
  (qualified "Foreign.Object" "member", fun _ _ qual spine =>
    if spine.isEmpty then some (.NeutStop qual) else none)

private def foreignObjectStUnsafeUnsafeFreeze : ForeignSemantics :=
  (qualified "Foreign.Object.ST.Unsafe" "unsafeFreeze", unsafeSTCoerce)

def esForeignSemantics : Std.TreeMap (Qualified Ident) ForeignEval :=
  (∅ : Std.TreeMap (Qualified Ident) ForeignEval)
    |>.insert dataArrayIndexImpl.1 dataArrayIndexImpl.2
    |>.insert dataArrayStUnsafeFreeze.1 dataArrayStUnsafeFreeze.2
    |>.insert dataBoundedTopInt.1 dataBoundedTopInt.2
    |>.insert dataBoundedBottomInt.1 dataBoundedBottomInt.2
    |>.insert dataBoundedTopChar.1 dataBoundedTopChar.2
    |>.insert dataBoundedBottomChar.1 dataBoundedBottomChar.2
    |>.insert dataBoundedTopNumber.1 dataBoundedTopNumber.2
    |>.insert dataBoundedBottomNumber.1 dataBoundedBottomNumber.2
    |>.insert dataEnumToCharCode.1 dataEnumToCharCode.2
    |>.insert dataShowShowCharImpl.1 dataShowShowCharImpl.2
    |>.insert dataShowShowIntImpl.1 dataShowShowIntImpl.2
    |>.insert dataShowShowNumberImpl.1 dataShowShowNumberImpl.2
    |>.insert dataShowShowStringImpl.1 dataShowShowStringImpl.2
    |>.insert dataShowShowArrayImpl.1 dataShowShowArrayImpl.2
    |>.insert dataUnitUnit.1 dataUnitUnit.2
    |>.insert foreignObjectMember.1 foreignObjectMember.2
    |>.insert foreignObjectStUnsafeUnsafeFreeze.1 foreignObjectStUnsafeUnsafeFreeze.2

end PureScript.Backend.Optimizer.Codegen.EcmaScript.Foreign
