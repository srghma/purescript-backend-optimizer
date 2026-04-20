import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Analysis
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Codegen.EcmaScript.Builder
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Codegen.EcmaScript.Common
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Codegen.EcmaScript.Syntax
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Codegen.Tco
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Convert
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.CoreFn
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Semantics
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Syntax
import Std.Data.TreeMap
import Std.Data.TreeSet

set_option autoImplicit false

namespace PureScript.Backend.Optimizer.Codegen.EcmaScript.Convert

open PureScript.Backend.Optimizer.Analysis
open PureScript.Backend.Optimizer.Codegen.EcmaScript.Builder
open PureScript.Backend.Optimizer.Codegen.EcmaScript.Common
open PureScript.Backend.Optimizer.Codegen.EcmaScript.Syntax
open PureScript.Backend.Optimizer.Codegen.Tco
open PureScript.Backend.Optimizer.Convert
open PureScript.Backend.Optimizer.CoreFn
open PureScript.Backend.Optimizer.Semantics
open PureScript.Backend.Optimizer.Syntax

variable {α : Type}

structure CodegenOptions where
  intTags : Bool := false
deriving BEq, Ord, Repr, Inhabited

inductive InlineSpine (β : Type)
  | InlineApp (args : Array β)
  | InlineEffectApp (args : Array β)
deriving Repr, Inhabited

inductive CodegenRef where
  | CodegenLocal (ref : LocalRef)
  | CodegenTopLevel (ident : Ident)
deriving BEq, Ord, Hashable, Repr

inductive CodegenRefType
  | RefStrict
  | RefUnboxed
  | RefLazy
deriving BEq, Ord, Hashable, Repr

structure CodegenName where
  ident : Ident
  refType : CodegenRefType
deriving BEq, Ord, Hashable, Repr

structure CodegenEnv where
  names : Std.TreeMap CodegenRef CodegenName
  currentModule : ModuleName
  implementations : ImplMap
  bound : Std.TreeMap Ident Int
  options : CodegenOptions

def CodegenEnv.withBound (env : CodegenEnv) (bound : Std.TreeMap Ident Int) : CodegenEnv :=
  { env with bound }
def CodegenEnv.withNames (env : CodegenEnv) (names : Std.TreeMap CodegenRef CodegenName) : CodegenEnv :=
  { env with names }
def CodegenEnv.withCurrentModule (env : CodegenEnv) (currentModule : ModuleName) : CodegenEnv :=
  { env with currentModule }

inductive ReturnMode
  | Return
  | Discard
  | Continue
deriving BEq, Repr, Inhabited

structure BlockMode where
  effect : Bool
  «return» : ReturnMode
  tco : Bool
  tcoScope : TcoScope
  tcoJoins : Std.TreeSet LocalRef

def Inliner := (CodegenEnv → TcoExpr → EsExpr) → (CodegenEnv → BlockMode → TcoExpr → Array EsExpr) → CodegenEnv → Qualified Ident → InlineSpine TcoExpr → Option EsExpr

structure TcoBinding where
  arguments : Array LocalRef
  body : TcoExpr
  name : Ident

structure TcoJoin where
  curried : Bool
  arguments : Array LocalRef
  body : TcoExpr

def pureMode : BlockMode :=
  { effect := false, «return» := .Return, tco := false, tcoScope := [], tcoJoins := default }

def effectMode : BlockMode :=
  { pureMode with effect := true }

def effectLoopMode : BlockMode :=
  { effectMode with «return» := .Continue }

def pushTcoScope (scopeItem : TcoScopeItem) (mode : BlockMode) : BlockMode :=
  { mode with tco := true, tcoScope := scopeItem :: mode.tcoScope }

def pushTcoJoin (ref : LocalRef) (mode : BlockMode) : BlockMode :=
  { mode with tcoJoins := mode.tcoJoins.insert ref }

def noTco (mode : BlockMode) : BlockMode :=
  { mode with tco := false, tcoScope := [], tcoJoins := default }

def toTcoBinding (name : Ident) : TcoExpr → Option TcoBinding
  | .TcoExpr _ syn =>
      match syn with
      | .Abs arguments body => some { arguments, body, name }
      | _ => none

def toTcoBindings (role : TcoRole) (bindings : Array (Ident × TcoExpr)) : Option (Array TcoBinding) :=
  if !role.isLoop then
    none
  else
    bindings.foldl
      (init := some #[])
      (fun acc (pair : Ident × TcoExpr) => do
        let bindings' ← acc
        let binding ← toTcoBinding pair.fst pair.snd
        some (bindings'.push binding))

def isTcoJoin (tcoScope : TcoScope) (role : TcoRole) : Bool :=
  role.joins.any (fun ref => inTcoScope ref tcoScope)

def toTcoJoin (tcoScope : TcoScope) (role : TcoRole) : TcoExpr → Option TcoJoin
  | .TcoExpr _ syn =>
      match syn with
      | .Abs args body =>
          if isTcoJoin tcoScope role then
            some { curried := true, arguments := args, body }
          else
            none
      | .UncurriedAbs args body =>
          if isTcoJoin tcoScope role then
            some { curried := false, arguments := args, body }
          else
            none
      | _ => none

def boundTopLevel (ident : Ident) (env : CodegenEnv) : CodegenEnv :=
  env.withBound (env.bound.insert ident 1)

def genName (env : CodegenEnv) : Ident × CodegenEnv :=
  match env.bound.get? (Ident.mk "") with
  | none =>
      let fresh := Ident.mk "$0"
      (fresh, env.withBound (env.bound.insert (Ident.mk "") 1))
  | some n =>
      let fresh := Ident.mk s!"${n}"
      (fresh, env.withBound (env.bound.insert (Ident.mk "") (n + 1)))

def freshName (refType : CodegenRefType) (ident : Option Ident) (lvl : Level) (env : CodegenEnv) :
    Ident × CodegenEnv :=
  let base := ident.map (·.name) |>.getD ""
  match env.bound.get? (Ident.mk base) with
  | none =>
      let fresh :=
        if base.isEmpty then Ident.mk "$0" else Ident.mk base
      ( fresh
      , env.withBound (env.bound.insert (Ident.mk base) 1) |>.withNames
          (env.names.insert (.CodegenLocal { ident, level := lvl }) { ident := fresh, refType })
      )
  | some n =>
      let fresh := Ident.mk s!"{base}${n}"
      ( fresh
      , env.withBound (env.bound.insert (Ident.mk base) (n + 1)) |>.withNames
          (env.names.insert (.CodegenLocal { ident, level := lvl }) { ident := fresh, refType })
      )

def freshNames (refType : CodegenRefType) (env : CodegenEnv) (refs : Array LocalRef) :
    Array Ident × CodegenEnv :=
  refs.foldl
    (init := (#[], env))
    (fun (acc : Array Ident × CodegenEnv) (ref : LocalRef) =>
      let (newIdent, env'') := freshName refType ref.ident ref.level acc.snd
      (acc.fst.push newIdent, env''))

def freshBindingGroup {β : Type} (refType : CodegenRefType) (level : Level) (env : CodegenEnv)
    (bindings : Array (Ident × β)) : Array (Ident × β) × CodegenEnv :=
  bindings.foldl
    (init := (#[], env))
    (fun (acc : Array (Ident × β) × CodegenEnv) (pair : Ident × β) =>
      let (newIdent, env'') := freshName refType (some pair.fst) level acc.snd
      (acc.fst.push (newIdent, pair.snd), env''))

def lazyTopLevel (ident : Ident) (env : CodegenEnv) : CodegenEnv :=
  env.withNames (env.names.insert (.CodegenTopLevel ident) { ident, refType := .RefLazy })

def strictCodegenRef (ref : CodegenRef) (env : CodegenEnv) : CodegenEnv :=
  match env.names.get? ref with
  | some name => env.withNames (env.names.insert ref { name with refType := .RefStrict })
  | none => env

def esLocalIdent (mb : Option Ident) (level : Level) : Ident :=
  match mb with
  | some ident => Ident.mk s!"{ident.name}${level.value}"
  | none => Ident.mk s!"${level.value}"

def renameLocal (ident : Option Ident) (lvl : Level) (env : CodegenEnv) : CodegenName :=
  env.names.get? (.CodegenLocal { ident, level := lvl }) |>.getD { ident := esLocalIdent ident lvl, refType := .RefStrict }

def renameTopLevel (ident : Ident) (env : CodegenEnv) : CodegenName :=
  env.names.get? (.CodegenTopLevel ident) |>.getD { ident, refType := .RefStrict }

def asTcoLoopIdent {β : Type} [ToEsIdent β] (value : β) : EsIdent :=
  ToEsIdent.toEsIdentWith "c" value

def asTcoReturnIdent {β : Type} [ToEsIdent β] (value : β) : EsIdent :=
  ToEsIdent.toEsIdentWith "r" value

def asTcoBranchIdent {β : Type} [ToEsIdent β] (value : β) : EsIdent :=
  ToEsIdent.toEsIdentWith "b" value

def asTcoArgIdent {β : Type} [ToEsIdent β] (ix : Int) (value : β) : EsIdent :=
  ToEsIdent.toEsIdentWith s!"a{ix}" value

def asTcoCopyIdent {β : Type} [ToEsIdent β] (value : β) : EsIdent :=
  ToEsIdent.toEsIdentWith "copy" value

def asTcoMutualIdent (idents : Array Ident) : Ident :=
  match idents.toList with
  | [ident] => ident
  | _ =>
      Ident.mk <| "$" ++ String.intercalate "" (idents.toList.map fun ident' => esEscapeIdent (ident'.name.take 5 |>.toString))

def asLazyIdent {β : Type} [ToEsIdent β] (value : β) : EsIdent :=
  ToEsIdent.toEsIdentWith "lazy" value

def asCtorIdent (name : ProperName) : EsIdent :=
  .Generated ("$" ++ esEscapeIdent name.name)

def codegenTag (opts : CodegenOptions) (tag : Ident) (ctorMeta : CtorMeta) : EsExpr :=
  if opts.intTags then
    build (.EsCommentTrailing (build (.EsInt ctorMeta.tag)) tag.name)
  else
    build (.EsString tag.name)

def lookupCtorInfo (env : CodegenEnv) (qual : Qualified Ident) : CtorMeta × Int :=
  match (env.implementations.get? qual : Option (BackendAnalysis × ExternImpl)) with
  | some (_, .ExternCtor datatypeMeta _ _ tag _) =>
      match datatypeMeta.constructors.get? tag with
      | some ctorMeta => (ctorMeta, datatypeMeta.size)
      | none => ({ fields := #[], tag := 0 }, 0)
  | _ => ({ fields := #[], tag := 0 }, 0)

def codegenName (name : CodegenName) : EsExpr :=
  match name.refType with
  | .RefStrict | .RefUnboxed =>
      build (.EsIdent { moduleName := none, value := ToEsIdent.toEsIdent name.ident })
  | .RefLazy =>
      build (.EsCall (build (.EsIdent { moduleName := none, value := asLazyIdent name.ident })) #[])

private def ctorEntries (datatypeMeta : DataTypeMeta) : Array (Ident × CtorMeta) :=
  datatypeMeta.constructors.foldl (init := #[]) fun acc key value => acc.push (key, value)

def codegenCtorForType (opts : CodegenOptions) (name : ProperName) (datatypeMeta : DataTypeMeta) : EsExpr :=
  let fieldArgs : Array EsIdent :=
    if datatypeMeta.size > 0 then
      (List.range datatypeMeta.size.toNat).toArray.map (fun ix => .Generated s!"_{ix + 1}")
    else
      #[]
  match ctorEntries datatypeMeta with
  | #[(ctor, ctorMeta)] =>
      let args : Array EsObjectElement :=
        if opts.intTags then
          fieldArgs.map .EsObjectPun
        else
          #[.EsObjectField "tag" (codegenTag opts ctor ctorMeta)] ++ fieldArgs.map .EsObjectPun
      esBinding (asCtorIdent name) <|
        esArrowFunction fieldArgs #[
          build (.EsReturn (some (build (.EsObject args))))
        ]
  | ctors =>
      let args : Array EsIdent := #[.Generated "tag"] ++ fieldArgs
      let value :=
        EsSyntax.EsObject (args.map .EsObjectPun)
      let ctorCases :=
        ctors.map fun (ctor, ctorMeta) =>
          let cond := build (.EsBinary .EsEquals
            (build (.EsIdent { moduleName := none, value := .Generated "tag" }))
            (codegenTag opts ctor ctorMeta))
          build (.EsIfElse cond
            #[build (.EsReturn (some (build value)))]
            #[])
      esBinding (asCtorIdent name) <|
        esArrowFunction args <|
          ctorCases ++ #[build (.EsReturn (some (build value)))]

def codegenCtor (opts : CodegenOptions) (currentModule : ModuleName) (mod : ModuleName) (ct : ConstructorType) (name : ProperName) (tag : Ident) (values : Array EsExpr) : EsExpr :=
  let ctorName := build (.EsIdent { moduleName := if mod == currentModule then none else some mod, value := asCtorIdent name })
  let ctorValues := values.map EsArrayElement.EsArrayValue
  match ct with
  | .SumType =>
      let ctorMeta := { fields := #[], tag := 0 } -- Fallback, should be handled better
      build (EsSyntax.EsCall ctorName (#[EsArrayElement.EsArrayValue (codegenTag opts tag ctorMeta)] ++ ctorValues))
  | .ProductType =>
      build (EsSyntax.EsCall ctorName ctorValues)

def codegenObjectElement (exprF : CodegenEnv → TcoExpr → EsExpr) (env : CodegenEnv) (prop : CoreProp TcoExpr) : EsObjectElement :=
  let value := exprF env prop.value
  match value with
  | .mk _ (.EsIdent { moduleName := none, value := .Embedded ident "" }) =>
      if ident.name == prop.key then .EsObjectPun (.Embedded ident "") else .EsObjectField prop.key value
  | _ => .EsObjectField prop.key value

def codegenLit (exprF : CodegenEnv → TcoExpr → EsExpr) (env : CodegenEnv) (lit : Literal TcoExpr) : EsExpr :=
  match lit with
  | .LitInt n => build (EsSyntax.EsInt n)
  | .LitNumber n => build (EsSyntax.EsNumber n)
  | .LitString s => build (EsSyntax.EsString s)
  | .LitChar c => build (EsSyntax.EsString c.toString)
  | .LitBoolean b => build (EsSyntax.EsBoolean b)
  | .LitArray as => build (EsSyntax.EsArray ((as : Array TcoExpr).map (fun a => EsArrayElement.EsArrayValue (exprF env a))))
  | .LitRecord props => build (EsSyntax.EsObject ((props : Array (CoreProp TcoExpr)).map (codegenObjectElement exprF env)))

def codegenPrimOp (exprF : CodegenEnv → TcoExpr → EsExpr) (env : CodegenEnv) (op : BackendOperator TcoExpr) : EsExpr :=
  match op with
  | .Op1 op' v =>
      let arg := exprF env v
      match op' with
      | .OpBooleanNot => build (.EsUnary .EsNot arg)
      | .OpIntBitNot => build (.EsUnary .EsBitNegate arg)
      | .OpIntNegate | .OpNumberNegate => build (.EsUnary .EsNegate arg)
      | .OpArrayLength => build (.EsAccess arg "length")
      | .OpIsTag _ => build .EsUndefined -- Should be handled by Branch
  | .Op2 op' l r =>
      let lhs := exprF env l
      let rhs := exprF env r
      match op' with
      | .OpArrayIndex => build (.EsIndex lhs rhs)
      | .OpBooleanAnd => build (.EsBinary .EsAnd lhs rhs)
      | .OpBooleanOr => build (.EsBinary .EsOr lhs rhs)
      | .OpBooleanOrd .OpEq | .OpCharOrd .OpEq | .OpIntOrd .OpEq | .OpNumberOrd .OpEq | .OpStringOrd .OpEq => build (.EsBinary .EsEquals lhs rhs)
      | .OpBooleanOrd .OpNotEq | .OpCharOrd .OpNotEq | .OpIntOrd .OpNotEq | .OpNumberOrd .OpNotEq | .OpStringOrd .OpNotEq => build (.EsBinary .EsNotEquals lhs rhs)
      | .OpIntNum .OpAdd | .OpNumberNum .OpAdd | .OpStringAppend => build (.EsBinary .EsAdd lhs rhs)
      | .OpIntNum .OpSubtract | .OpNumberNum .OpSubtract => build (.EsBinary .EsSubtract lhs rhs)
      | .OpIntNum .OpMultiply | .OpNumberNum .OpMultiply => build (.EsBinary .EsMultiply lhs rhs)
      | .OpIntNum .OpDivide | .OpNumberNum .OpDivide => build (.EsBinary .EsDivide lhs rhs)
      | _ => build .EsUndefined

mutual
  partial def codegenExpr (inliner : Inliner) (env : CodegenEnv) (tcoExpr : TcoExpr) : EsExpr :=
    match tcoExpr with
    | .TcoExpr _ syn =>
        match syn with
        | .Var qual =>
            match qual.moduleName with
            | some mn =>
                if mn == env.currentModule then
                  codegenName (renameTopLevel qual.value env)
                else
                  build (.EsIdent { moduleName := some mn, value := ToEsIdent.toEsIdent qual.value })
            | none =>
                build (.EsIdent { moduleName := none, value := ToEsIdent.toEsIdent qual.value })
        | .Local ident lvl =>
            codegenName (renameLocal ident lvl env)
        | .Lit lit =>
            codegenLit (fun env' te => codegenExpr inliner env' te) env lit
        | .App abstraction args =>
            match abstraction with
            | .TcoExpr _ (.Var qual) =>
                match inliner (codegenExpr inliner) (codegenBlockStatements inliner) env qual (.InlineApp args) with
                | some inlined => inlined
                | none =>
                    build (EsSyntax.EsCall (codegenExpr inliner env abstraction) (args.map (fun a => EsArrayElement.EsArrayValue (codegenExpr inliner env a))))
            | _ =>
                build (EsSyntax.EsCall (codegenExpr inliner env abstraction) (args.map (fun a => EsArrayElement.EsArrayValue (codegenExpr inliner env a))))
        | .Abs args body =>
            let (idents, env') := freshNames .RefStrict env args
            esCurriedFunction (idents.map (fun i => ToEsIdent.toEsIdent (α := Ident) i)) (codegenBlockStatements inliner env' pureMode body)
        | .UncurriedApp abstraction args =>
            match abstraction with
            | .TcoExpr _ (.Var qual) =>
                match inliner (codegenExpr inliner) (codegenBlockStatements inliner) env qual (.InlineApp args) with
                | some inlined => inlined
                | none =>
                    build (EsSyntax.EsCall (codegenExpr inliner env abstraction) (args.map (fun a => EsArrayElement.EsArrayValue (codegenExpr inliner env a))))
            | _ =>
                build (EsSyntax.EsCall (codegenExpr inliner env abstraction) (args.map (fun a => EsArrayElement.EsArrayValue (codegenExpr inliner env a))))
        | .UncurriedEffectApp abstraction args =>
            match abstraction with
            | .TcoExpr _ (.Var qual) =>
                match inliner (codegenExpr inliner) (codegenBlockStatements inliner) env qual (.InlineEffectApp args) with
                | some inlined => inlined
                | none =>
                    build (EsSyntax.EsCall (codegenExpr inliner env abstraction) (args.map (fun a => EsArrayElement.EsArrayValue (codegenExpr inliner env a))))
            | _ =>
                build (EsSyntax.EsCall (codegenExpr inliner env abstraction) (args.map (fun a => EsArrayElement.EsArrayValue (codegenExpr inliner env a))))
        | .UncurriedAbs args body =>
            let (idents, env') := freshNames .RefStrict env args
            esArrowFunction (idents.map (fun i => ToEsIdent.toEsIdent (α := Ident) i)) (codegenBlockStatements inliner env' pureMode body)
        | .UncurriedEffectAbs args body =>
            let (idents, env') := freshNames .RefStrict env args
            esArrowFunction (idents.map (fun i => ToEsIdent.toEsIdent (α := Ident) i)) (codegenBlockStatements inliner env' effectMode body)
        | .Accessor e acc =>
            match acc with
            | .GetProp prop => build (.EsAccess (codegenExpr inliner env e) prop)
            | .GetIndex ix => build (.EsIndex (codegenExpr inliner env e) (build (.EsInt ix)))
            | .GetCtorField _ _ _ _ field _ => build (.EsAccess (codegenExpr inliner env e) field)
        | .Update e updates =>
            build (.EsObject (#[.EsObjectSpread (codegenExpr inliner env e)] ++ updates.map (fun p => .EsObjectField p.key (codegenExpr inliner env p.value))))
        | .CtorSaturated _ ct name tag vals =>
            codegenCtor env.options env.currentModule env.currentModule ct name tag (vals.map (fun v => codegenExpr inliner env v.snd))
        | .CtorDef ct name tag fields =>
            codegenCtorForType env.options name 
              { constructors := (Std.TreeMap.empty : Std.TreeMap Ident CtorMeta).insert tag { fields := fields, tag := 0 }
              , size := if ct == .SumType then 2 else 1
              }
        | .LetRec lvl bindings body =>
            let (identPairs, env') := freshBindingGroup .RefStrict lvl env bindings
            let esBindings := identPairs.map (fun pair => (ToEsIdent.toEsIdent (α := Ident) pair.fst, some (codegenExpr inliner env' pair.snd)))
            build (EsSyntax.EsArrowFunction #[] (#[build (EsSyntax.EsLet esBindings)] ++ codegenBlockStatements inliner env' pureMode body))
        | .Let ident lvl value body =>
            let (ident', env') := freshName .RefStrict ident lvl env
            let esBinding := (ToEsIdent.toEsIdent (α := Ident) ident', some (codegenExpr inliner env value))
            build (EsSyntax.EsArrowFunction #[] (#[build (EsSyntax.EsLet #[esBinding])] ++ codegenBlockStatements inliner env' pureMode body))
        | .Branch branches default =>
            let defaultExpr := codegenExpr inliner env default
            let esBranches := branches.map (fun p => Pair.mk (codegenExpr inliner env p.fst) (codegenExpr inliner env p.snd))
            esBranches.foldr (init := defaultExpr) fun pair acc =>
              build (EsSyntax.EsTernary pair.fst pair.snd acc)
        | .EffectBind ident lvl value body =>
            let (ident', env') := freshName .RefStrict ident lvl env
            let esBinding := (ToEsIdent.toEsIdent (α := Ident) ident', some (build (EsSyntax.EsCall (codegenExpr inliner env value) #[])))
            build (EsSyntax.EsArrowFunction #[] (#[build (EsSyntax.EsLet #[esBinding])] ++ codegenBlockStatements inliner env' effectMode body))
        | .EffectPure value =>
            esArrowFunction #[] #[build (EsSyntax.EsReturn (some (codegenExpr inliner env value)))]
        | .EffectDefer value =>
            esArrowFunction #[] (codegenBlockStatements inliner env effectMode value)
        | .PrimOp op =>
            codegenPrimOp (fun env' te => codegenExpr inliner env' te) env op
        | .PrimEffect eff =>
            match eff with
            | .EffectRefNew v => build (.EsCall (build (.EsIdent { moduleName := none, value := .Generated "$runtime.ref" })) #[.EsArrayValue (codegenExpr inliner env v)])
            | .EffectRefRead r => build (.EsAccess (codegenExpr inliner env r) "value")
            | .EffectRefWrite r v => build (.EsAssign (build (.EsAccess (codegenExpr inliner env r) "value")) (codegenExpr inliner env v))
        | .PrimUndefined => build .EsUndefined
        | .Fail msg => build (.EsRuntime .EsFail)

  partial def codegenBlockStatements (inliner : Inliner) (env : CodegenEnv) (mode : BlockMode) (tcoExpr : TcoExpr) : Array EsExpr :=
    let rec go (env' : CodegenEnv) (te : TcoExpr) (acc : Array EsExpr) : Array EsExpr :=
      match te with
      | .TcoExpr _ syn =>
          match syn with
          | .Let ident lvl value body =>
              let (ident', env'') := freshName .RefStrict ident lvl env'
              let letStmt := build (EsSyntax.EsLet #[(ToEsIdent.toEsIdent (α := Ident) ident', some (codegenExpr inliner env' value))])
              go env'' body (acc.push letStmt)
          | .LetRec lvl bindings body =>
              let (identPairs, env'') := freshBindingGroup .RefStrict lvl env' bindings
              let esBindings := identPairs.map (fun pair => (ToEsIdent.toEsIdent (α := Ident) pair.fst, some (codegenExpr inliner env'' pair.snd)))
              let letStmt := build (EsSyntax.EsLet esBindings)
              go env'' body (acc.push letStmt)
          | .Branch (branches : Array (Pair TcoExpr)) default =>
              let esBranches := branches.map (fun (p : Pair TcoExpr) => (codegenExpr inliner env' p.fst, codegenBlockStatements inliner env' mode p.snd))
              let defaultBlock := codegenBlockStatements inliner env' mode default
              let ifElse := esBranches.foldr (init := defaultBlock) (fun (pair : EsExpr × Array EsExpr) accInner => #[build (EsSyntax.EsIfElse pair.fst pair.snd accInner)])
              acc.append ifElse
          | _ =>
              if mode.effect then
                  match syn with
                  | .EffectBind ident lvl value body =>
                      let (ident', env'') := freshName .RefStrict ident lvl env'
                      let letStmt := build (EsSyntax.EsLet #[(ToEsIdent.toEsIdent (α := Ident) ident', some (build (EsSyntax.EsCall (codegenExpr inliner env' value) #[])))])
                      go env'' body (acc.push letStmt)
                  | .EffectPure value =>
                      acc.push (build (EsSyntax.EsReturn (some (build (EsSyntax.EsCall (codegenExpr inliner env' value) #[])))))
                  | .EffectDefer value =>
                      acc.push (build (EsSyntax.EsReturn (some (build (EsSyntax.EsCall (codegenExpr inliner env' value) #[])))))
                  | _ =>
                      acc.push (build (EsSyntax.EsReturn (some (codegenExpr inliner env' (.TcoExpr ∅ syn)))))
              else
                  acc.push (build (EsSyntax.EsReturn (some (codegenExpr inliner env' (.TcoExpr ∅ syn)))))
    go env tcoExpr #[]

  partial def codegenTopLevelBindingGroup (inliner : Inliner) (env : CodegenEnv) (group : BackendBindingGroup) : Array EsExpr × CodegenEnv :=
    let env' :=
      if group.recursive then
        (freshBindingGroup (β := NeutralExpr) .RefStrict (Level.mk 0) env group.bindings).snd
      else
        env
    let tcoEnv := topLevelTcoEnvGroup env.currentModule group.bindings
    let results := group.bindings.map (fun pair =>
      let tcoExpr : TcoExpr := PureScript.Backend.Optimizer.Codegen.Tco.analyze tcoEnv pair.snd
      (pair.fst, codegenExpr inliner env' tcoExpr))
    (results.map (fun pair => (esBinding (ToEsIdent.toEsIdent (α := Ident) pair.fst) pair.snd : EsExpr)), env')

  partial def isLazyBinding (currentModule : ModuleName) (group : Array CodegenRef) (tcoExpr : TcoExpr) : Bool :=
    let rec go (te : TcoExpr) : Bool :=
      match te with
      | .TcoExpr _ syn =>
          match syn with
          | .Abs .. | .UncurriedAbs .. | .UncurriedEffectAbs .. | .CtorDef ..
          | .EffectBind .. | .EffectPure .. | .EffectDefer .. => true
          | .Var qual =>
              match qual.moduleName with
              | some mn =>
                  if mn == currentModule then !group.contains (CodegenRef.CodegenTopLevel qual.value) else true
              | none => true
          | .Local ident level => !group.contains (CodegenRef.CodegenLocal { ident, level })
          | .Lit lit => (PureScript.Backend.Optimizer.CoreFn.Literal.map (fun _ => ()) lit |> (fun _ => true)) -- Simplified check
          | .Accessor a _ => go a
          | .Update a b => go a && b.all (go ∘ (·.value))
          | .CtorSaturated _ _ _ _ fields => fields.all (go ∘ (·.snd))
          | .PrimOp op' => match op' with | .Op1 _ v => go v | .Op2 _ l r => go l && go r
          | .Fail _ | .PrimEffect _ | .PrimUndefined | .LetRec .. | .Let .. | .Branch ..
          | .App .. | .UncurriedApp .. | .UncurriedEffectApp .. => false
    go tcoExpr
end

def totalUsagesOf (ref : TcoRef) (analysis : TcoAnalysis) : Int :=
  match analysis.usages.get? ref with
  | some usage => usage.total
  | none => 0

def canUnboxRef (ref : TcoRef) (analysis : TcoAnalysis) : Bool :=
  match analysis.usages.get? ref with
  | some usage => usage.total == usage.readWrite
  | none => false

end Convert
