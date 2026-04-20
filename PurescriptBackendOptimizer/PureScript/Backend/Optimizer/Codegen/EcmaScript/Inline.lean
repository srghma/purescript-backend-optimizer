import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Codegen.EcmaScript.Convert
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Codegen.EcmaScript.Syntax
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Codegen.Tco
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.CoreFn
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Syntax
import Std.Data.TreeMap

namespace PureScript.Backend.Optimizer.Codegen.EcmaScript.Inline

open PureScript.Backend.Optimizer.Codegen.EcmaScript.Convert
open PureScript.Backend.Optimizer.Codegen.EcmaScript.Syntax
open PureScript.Backend.Optimizer.Codegen.Tco
open PureScript.Backend.Optimizer.CoreFn
open PureScript.Backend.Optimizer.Syntax

def EsInlineCall := CodegenFunctions → CodegenEnv → Qualified Ident → InlineSpine TcoExpr → Option EsExpr

def EsInlineMap := Std.TreeMap (Qualified Ident) EsInlineCall

def makeThunk (expr : EsExpr) : EsExpr :=
  esArrowFunction #[] #[build (.EsReturn (some expr))]

def makeUnitThunk (expr : EsExpr) : EsExpr :=
  esArrowFunction #[] #[expr, build (.EsReturn (some (build .EsUndefined)))]

def isEsIdent (qual : Qualified Ident) (expr : EsExpr) : Bool :=
  match expr with
  | .mk _ (.EsIdent { moduleName := mn, value := .Embedded ident "" }) =>
      qual.moduleName == mn && qual.value == ident
  | _ => false

def flattenBinCall (qual : Qualified Ident) (expr : EsExpr) : Array EsExpr :=
  let rec go (e : EsExpr) : Array EsExpr :=
    match e with
    | .mk _ (.EsCall (.mk _ (.EsCall fn #[.EsArrayValue lhs])) #[.EsArrayValue rhs]) =>
        if isEsIdent qual fn then
          go lhs ++ go rhs
        else
          #[e]
    | _ => #[e]
  go expr

def spreadConcatArray (qual : Qualified Ident) (expr : EsExpr) : Array EsArrayElement :=
  flattenBinCall qual expr |>.foldl (init := #[]) fun acc e =>
    match e with
    | .mk _ (.EsArray elements) => acc ++ elements
    | _ => acc.push (.EsArraySpread e)

def control_monad_st_internal_run : Qualified Ident × EsInlineCall :=
  ( { moduleName := some { name := "Control.Monad.ST.Internal" }, value := { name := "run" } }
  , fun funs env _ spine =>
      match spine with
      | .InlineApp #[eff] => some (build (.EsCall (funs.expr env eff) #[]))
      | _ => none
  )

def effect_unsafe_unsafePerformEffect : Qualified Ident × EsInlineCall :=
  ( { moduleName := some { name := "Effect.Unsafe" }, value := { name := "unsafePerformEffect" } }
  , fun funs env _ spine =>
      match spine with
      | .InlineApp #[eff] => some (build (.EsCall (funs.expr env eff) #[]))
      | _ => none
  )

def foreign_object_runST : Qualified Ident × EsInlineCall :=
  ( { moduleName := some { name := "Foreign.Object" }, value := { name := "runST" } }
  , fun funs env _ spine =>
      match spine with
      | .InlineApp #[eff] => some (build (.EsCall (funs.expr env eff) #[]))
      | _ => none
  )

def control_monad_st_internal_while : Qualified Ident × EsInlineCall :=
  ( { moduleName := some { name := "Control.Monad.ST.Internal" }, value := { name := "while" } }
  , fun funs env _ spine =>
      match spine with
      | .InlineApp #[cond, body] =>
          let loopHead := build (.EsCall (funs.expr env cond) #[])
          let loopBody := funs.block effectLoopMode env body
          some (makeUnitThunk (build (.EsWhile loopHead loopBody)))
      | _ => none
  )

def effect_whileE : Qualified Ident × EsInlineCall :=
  ( { moduleName := some { name := "Effect" }, value := { name := "whileE" } }
  , fun funs env _ spine =>
      match spine with
      | .InlineApp #[cond, body] =>
          let loopHead := build (.EsCall (funs.expr env cond) #[])
          let loopBody := funs.block effectLoopMode env body
          some (makeUnitThunk (build (.EsWhile loopHead loopBody)))
      | _ => none
  )

def esInlineMap : EsInlineMap :=
  (∅ : EsInlineMap)
    .insert control_monad_st_internal_run.1 control_monad_st_internal_run.2
    .insert effect_unsafe_unsafePerformEffect.1 effect_unsafe_unsafePerformEffect.2
    .insert foreign_object_runST.1 foreign_object_runST.2
    .insert control_monad_st_internal_while.1 control_monad_st_internal_while.2
    .insert effect_whileE.1 effect_whileE.2

def esInliner : Inliner := fun funs env qual spine =>
  esInlineMap.get? qual >>= (· funs env qual spine)

end PureScript.Backend.Optimizer.Codegen.EcmaScript.Inline
