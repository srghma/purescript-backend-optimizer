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

private def mkQual (modName ident : String) : Qualified Ident :=
  { moduleName := some { name := modName }, value := { name := ident } }

def EsInlineCall :=
  (CodegenEnv → TcoExpr → EsExpr) →
  (CodegenEnv → BlockMode → TcoExpr → Array EsExpr) →
  CodegenEnv → Qualified Ident → InlineSpine TcoExpr → Option EsExpr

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

private def concatArrayQual : Qualified Ident :=
  mkQual "Data.Semigroup" "concatArray"

private def arrayCopy : Qualified Ident × EsInlineCall :=
  let go : EsInlineCall := fun exprF _ env _ spine =>
    match spine with
    | .InlineEffectApp #[a] => some (build (.EsArray #[.EsArraySpread (exprF env a)]))
    | _ => none
  (mkQual "Data.Array.ST" "freezeImpl", go)

private def arrayThaw : Qualified Ident × EsInlineCall :=
  let go : EsInlineCall := fun exprF _ env _ spine =>
    match spine with
    | .InlineEffectApp #[a] => some (build (.EsArray #[.EsArraySpread (exprF env a)]))
    | _ => none
  (mkQual "Data.Array.ST" "thawImpl", go)

private def data_array_st_unsafeThawImpl : Qualified Ident × EsInlineCall :=
  ( mkQual "Data.Array.ST" "unsafeThawImpl"
  , fun exprF _ env _ spine =>
      match spine with
      | .InlineEffectApp #[.TcoExpr _ (.Lit (.LitArray arr))] =>
          some (build (.EsArray (arr.map fun a => .EsArrayValue (exprF env a))))
      | _ => none
  )

private def data_array_st_new : Qualified Ident × EsInlineCall :=
  ( mkQual "Data.Array.ST" "new"
  , fun _ _ _ _ spine =>
      match spine with
      | .InlineApp #[] => some (makeThunk (build (.EsArray #[])))
      | _ => none
  )

private def arraySTAll (method : String) : EsInlineCall := fun exprF _ env _ spine =>
  match spine with
  | .InlineApp #[.TcoExpr _ (.Lit (.LitArray vals)), arr] =>
      let args := vals.map fun a => .EsArrayValue (exprF env a)
      some (makeThunk (build (.EsCall (build (.EsAccess (exprF env arr) method)) args)))
  | .InlineApp #[vals, arr] =>
      some (makeThunk (build (.EsCall (build (.EsAccess (exprF env arr) method)) (spreadConcatArray concatArrayQual (exprF env vals)))))
  | _ => none

private def arraySTAllImpl (method : String) : EsInlineCall := fun exprF _ env _ spine =>
  match spine with
  | .InlineEffectApp #[.TcoExpr _ (.Lit (.LitArray vals)), arr] =>
      let args := vals.map fun a => .EsArrayValue (exprF env a)
      some (build (.EsCall (build (.EsAccess (exprF env arr) method)) args))
  | .InlineEffectApp #[vals, arr] =>
      some (build (.EsCall (build (.EsAccess (exprF env arr) method)) (spreadConcatArray concatArrayQual (exprF env vals))))
  | _ => none

private def arraySTImpl (method : String) : EsInlineCall := fun exprF _ env _ spine =>
  match spine with
  | .InlineEffectApp #[val, arr] =>
      some (build (.EsCall (build (.EsAccess (exprF env arr) method)) #[.EsArrayValue (exprF env val)]))
  | _ => none

private def data_array_st_pushAll : Qualified Ident × EsInlineCall :=
  (mkQual "Data.Array.ST" "pushAll", arraySTAll "push")

private def data_array_st_pushAllImpl : Qualified Ident × EsInlineCall :=
  (mkQual "Data.Array.ST" "pushAllImpl", arraySTAllImpl "push")

private def data_array_st_pushImpl : Qualified Ident × EsInlineCall :=
  (mkQual "Data.Array.ST" "pushImpl", arraySTImpl "push")

private def data_array_st_unshiftAll : Qualified Ident × EsInlineCall :=
  (mkQual "Data.Array.ST" "unshiftAll", arraySTAll "unshift")

private def data_array_st_unshiftAllImpl : Qualified Ident × EsInlineCall :=
  (mkQual "Data.Array.ST" "unshiftAllImpl", arraySTAllImpl "unshift")

private def data_semigroup_concatArray : Qualified Ident × EsInlineCall :=
  ( mkQual "Data.Semigroup" "concatArray"
  , fun exprF _ env _ spine =>
      match spine with
      | .InlineApp #[a, b] =>
          some (build (.EsArray (spreadConcatArray concatArrayQual (exprF env a) ++ spreadConcatArray concatArrayQual (exprF env b))))
      | _ => none
  )

private def forRangeLoop : EsInlineCall := fun exprF blockF env _ spine =>
  match spine with
  | .InlineApp #[lo, hi, .TcoExpr _ (.Abs #[arg] body)] =>
      let (ident', env') := freshName .RefStrict arg.ident arg.level env
      let loopHead := build (.EsRuntime (.EsRange (exprF env' lo) (exprF env' hi)))
      let loopBody := blockF env' effectLoopMode body
      some (makeUnitThunk (build (.EsForOf (.EsBindingIdent (ToEsIdent.toEsIdent ident')) loopHead loopBody)))
  | _ => none

private def foreachLoop : EsInlineCall := fun exprF blockF env _ spine =>
  match spine with
  | .InlineApp #[arr, .TcoExpr _ (.Abs #[arg] body)] =>
      let (ident', env') := freshName .RefStrict arg.ident arg.level env
      let loopHead := exprF env' arr
      let loopBody := blockF env' effectLoopMode body
      some (makeUnitThunk (build (.EsForOf (.EsBindingIdent (ToEsIdent.toEsIdent ident')) loopHead loopBody)))
  | _ => none

private def control_monad_st_internal_for : Qualified Ident × EsInlineCall :=
  (mkQual "Control.Monad.ST.Internal" "for", forRangeLoop)

private def control_monad_st_internal_foreach : Qualified Ident × EsInlineCall :=
  (mkQual "Control.Monad.ST.Internal" "foreach", foreachLoop)

def control_monad_st_internal_run : Qualified Ident × EsInlineCall :=
  ( mkQual "Control.Monad.ST.Internal" "run"
  , fun exprF _ env _ spine =>
      match spine with
      | .InlineApp #[eff] => some (build (.EsCall (exprF env eff) #[]))
      | _ => none
  )

def effect_unsafe_unsafePerformEffect : Qualified Ident × EsInlineCall :=
  ( mkQual "Effect.Unsafe" "unsafePerformEffect"
  , fun exprF _ env _ spine =>
      match spine with
      | .InlineApp #[eff] => some (build (.EsCall (exprF env eff) #[]))
      | _ => none
  )

def foreign_object_runST : Qualified Ident × EsInlineCall :=
  ( mkQual "Foreign.Object" "runST"
  , fun exprF _ env _ spine =>
      match spine with
      | .InlineApp #[eff] => some (build (.EsCall (exprF env eff) #[]))
      | _ => none
  )

def control_monad_st_internal_while : Qualified Ident × EsInlineCall :=
  ( mkQual "Control.Monad.ST.Internal" "while"
  , fun exprF blockF env _ spine =>
      match spine with
      | .InlineApp #[cond, body] =>
          let loopHead := build (.EsCall (exprF env cond) #[])
          let loopBody := blockF env effectLoopMode body
          some (makeUnitThunk (build (.EsWhile loopHead loopBody)))
      | _ => none
  )

def effect_whileE : Qualified Ident × EsInlineCall :=
  ( mkQual "Effect" "whileE"
  , fun exprF blockF env _ spine =>
      match spine with
      | .InlineApp #[cond, body] =>
          let loopHead := build (.EsCall (exprF env cond) #[])
          let loopBody := blockF env effectLoopMode body
          some (makeUnitThunk (build (.EsWhile loopHead loopBody)))
      | _ => none
  )

private def effect_forE : Qualified Ident × EsInlineCall :=
  (mkQual "Effect" "forE", forRangeLoop)

private def effect_foreachE : Qualified Ident × EsInlineCall :=
  (mkQual "Effect" "foreachE", foreachLoop)

private def foreign_object_copyST : Qualified Ident × EsInlineCall :=
  ( mkQual "Foreign.Object" "_copyST"
  , fun exprF _ env _ spine =>
      match spine with
      | .InlineApp #[eff] => some (makeThunk (build (.EsObject #[.EsObjectSpread (exprF env eff)])))
      | _ => none
  )

private def objectCtorExpr (name : String) : EsExpr :=
  build (.EsIdent { moduleName := none, value := .Generated name })

private def foreign_object_keys : Qualified Ident × EsInlineCall :=
  ( mkQual "Foreign.Object" "keys"
  , fun exprF _ env _ spine =>
      match spine with
      | .InlineApp #[a] =>
          some (build (.EsCall (build (.EsAccess (objectCtorExpr "Object") "keys")) #[.EsArrayValue (exprF env a)]))
      | _ => none
  )

private def foreign_object_member : Qualified Ident × EsInlineCall :=
  ( mkQual "Foreign.Object" "member"
  , fun exprF _ env _ spine =>
      match spine with
      | .InlineApp #[a, b] =>
          some (build (.EsCall (build (.EsAccess (objectCtorExpr "Object") "hasOwn")) #[.EsArrayValue (exprF env b), .EsArrayValue (exprF env a)]))
      | _ => none
  )

private def foreign_object_st_new : Qualified Ident × EsInlineCall :=
  ( mkQual "Foreign.Object.ST" "new"
  , fun _ _ _ _ spine =>
      match spine with
      | .InlineApp #[] => some (makeThunk (build (.EsObject #[])))
      | _ => none
  )

private def foreign_object_st_delete : Qualified Ident × EsInlineCall :=
  ( mkQual "Foreign.Object.ST" "delete"
  , fun exprF _ env _ spine =>
      match spine with
      | .InlineApp #[.TcoExpr _ (.Lit (.LitString key)), b] =>
          some (makeThunk (build (.EsUnary .EsDelete (build (.EsAccess (exprF env b) key)))))
      | .InlineApp #[a, b] =>
          some (makeThunk (build (.EsUnary .EsDelete (build (.EsIndex (exprF env b) (exprF env a))))))
      | _ => none
  )

private def foreign_object_st_poke : Qualified Ident × EsInlineCall :=
  ( mkQual "Foreign.Object.ST" "poke"
  , fun exprF _ env _ spine =>
      match spine with
      | .InlineApp #[.TcoExpr _ (.Lit (.LitString key)), b, c] =>
          some (makeThunk (build (.EsAssign (build (.EsAccess (exprF env c) key)) (exprF env b))))
      | .InlineApp #[a, b, c] =>
          some (makeThunk (build (.EsAssign (build (.EsIndex (exprF env c) (exprF env a))) (exprF env b))))
      | _ => none
  )

private def foreign_object_unsafe_unsafeIndex : Qualified Ident × EsInlineCall :=
  ( mkQual "Foreign.Object.Unsafe" "unsafeIndex"
  , fun exprF _ env _ spine =>
      match spine with
      | .InlineApp #[obj, .TcoExpr _ (.Lit (.LitString key))] =>
          some (build (.EsAccess (exprF env obj) key))
      | .InlineApp #[obj, key] =>
          some (build (.EsIndex (exprF env obj) (exprF env key)))
      | _ => none
  )

private def record_unsafe_union_unsafeUnionFn : Qualified Ident × EsInlineCall :=
  ( mkQual "Record.Unsafe.Union" "unsafeUnionFn"
  , fun exprF _ env _ spine =>
      match spine with
      | .InlineApp #[lhs, .TcoExpr _ (.Lit (.LitRecord props))] =>
          let fields := props.map fun prop => .EsObjectField prop.key (exprF env prop.value)
          some (build (.EsObject (fields.push (.EsObjectSpread (exprF env lhs)))))
      | .InlineApp #[.TcoExpr _ (.Lit (.LitRecord props)), rhs] =>
          let fields := props.map fun prop => .EsObjectField prop.key (exprF env prop.value)
          some (build (.EsObject (#[.EsObjectSpread (exprF env rhs)] ++ fields)))
      | _ => none
  )

def esInlineMap : EsInlineMap :=
  let m0 : EsInlineMap := Std.TreeMap.empty
  let entries : Array (Qualified Ident × EsInlineCall) :=
    #[
      control_monad_st_internal_for,
      control_monad_st_internal_foreach,
      control_monad_st_internal_run,
      control_monad_st_internal_while,
      arrayCopy,
      arrayThaw,
      data_array_st_new,
      data_array_st_pushAll,
      data_array_st_pushAllImpl,
      data_array_st_pushImpl,
      data_array_st_unsafeThawImpl,
      data_array_st_unshiftAll,
      data_array_st_unshiftAllImpl,
      data_semigroup_concatArray,
      effect_forE,
      effect_foreachE,
      effect_whileE,
      effect_unsafe_unsafePerformEffect,
      foreign_object_copyST,
      foreign_object_keys,
      foreign_object_member,
      foreign_object_runST,
      foreign_object_st_new,
      foreign_object_st_delete,
      foreign_object_st_poke,
      foreign_object_unsafe_unsafeIndex,
      record_unsafe_union_unsafeUnionFn
    ]
  entries.foldl (init := m0) fun acc (qual, inlineCall) => acc.insert qual inlineCall

def esInliner : Inliner := fun exprF blockF env qual spine =>
  esInlineMap.get? qual >>= fun inlineCall => inlineCall exprF blockF env qual spine

end PureScript.Backend.Optimizer.Codegen.EcmaScript.Inline
