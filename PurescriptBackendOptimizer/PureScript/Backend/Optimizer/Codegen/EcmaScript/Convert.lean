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

structure CodegenOptions where
  intTags : Bool := false
deriving BEq, Ord, Repr

inductive InlineSpine (α : Type)
  | InlineApp (args : Array α)
  | InlineEffectApp (args : Array α)
deriving Repr

inductive CodegenRef where
  | CodegenLocal (ident : Option Ident) (level : Level)
  | CodegenTopLevel (ident : Ident)
deriving BEq, Ord, Hashable, Repr

inductive CodegenRefType
  | RefStrict
  | RefUnboxed
  | RefLazy
deriving BEq, Ord, Hashable, Repr

def CodegenName := Ident × CodegenRefType

structure CodegenEnv where
  names : Std.TreeMap CodegenRef CodegenName
  currentModule : ModuleName
  implementations : ImplMap
  bound : Std.TreeMap Ident Int
  options : CodegenOptions
deriving Repr

def CodegenEnv.withBound (env : CodegenEnv) (bound : Std.TreeMap Ident Int) : CodegenEnv :=
  { env with bound }
def CodegenEnv.withNames (env : CodegenEnv) (names : Std.TreeMap CodegenRef CodegenName) : CodegenEnv :=
  { env with names }
def CodegenEnv.withCurrentModule (env : CodegenEnv) (currentModule : ModuleName) : CodegenEnv :=
  { env with currentModule }

structure CodegenFunctions where
  expr : CodegenEnv → TcoExpr → EsExpr
  block : BlockMode → CodegenEnv → TcoExpr → Array EsExpr

def Inliner := CodegenFunctions → CodegenEnv → Qualified Ident → InlineSpine TcoExpr → Option EsExpr

structure TcoBinding where
  arguments : Array (Option Ident × Level)
  body : TcoExpr
  name : Ident
deriving Repr

structure TcoJoin where
  curried : Bool
  arguments : Array (Option Ident × Level)
  body : TcoExpr
deriving Repr

inductive ReturnMode
  | Return
  | Discard
  | Continue
deriving BEq, Repr

structure BlockMode where
  effect : Bool
  «return» : ReturnMode
  tco : Bool
  tcoScope : TcoScope
  tcoJoins : Std.TreeSet LocalRef
deriving Repr

def pureMode : BlockMode :=
  { effect := false, «return» := .Return, tco := false, tcoScope := [], tcoJoins := ∅ }

def effectMode : BlockMode :=
  { pureMode with effect := true }

def effectLoopMode : BlockMode :=
  { effectMode with «return» := .Continue }

def pushTcoScope (scopeItem : TcoScopeItem) (mode : BlockMode) : BlockMode :=
  { mode with tco := true, tcoScope := scopeItem :: mode.tcoScope }

def pushTcoJoin (ref : LocalRef) (mode : BlockMode) : BlockMode :=
  { mode with tcoJoins := mode.tcoJoins.insert ref }

def noTco (mode : BlockMode) : BlockMode :=
  { mode with tco := false, tcoScope := [], tcoJoins := ∅ }

def toTcoBinding (name : Ident) : TcoExpr → Option TcoBinding
  | .TcoExpr _ (.Abs arguments body) =>
      some { arguments, body, name }
  | _ => none

def toTcoBindings (role : TcoRole) (bindings : Array (Ident × TcoExpr)) : Option (Array TcoBinding) :=
  if !role.isLoop then
    none
  else
    bindings.foldl
      (init := some #[])
      (fun acc (ident, expr) => do
        let bindings' ← acc
        let binding ← toTcoBinding ident expr
        some (bindings'.push binding))

def isTcoJoin (tcoScope : TcoScope) (role : TcoRole) : Bool :=
  role.joins.any (fun ref => inTcoScope ref tcoScope)

def toTcoJoin (tcoScope : TcoScope) (role : TcoRole) : TcoExpr → Option TcoJoin
  | .TcoExpr _ (.Abs args body) =>
      if isTcoJoin tcoScope role then
        some { curried := true, arguments := args, body }
      else
        none
  | .TcoExpr _ (.UncurriedAbs args body) =>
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
          (env.names.insert (.CodegenLocal ident lvl) (fresh, refType))
      )
  | some n =>
      let fresh := Ident.mk s!"{base}${n}"
      ( fresh
      , env.withBound (env.bound.insert (Ident.mk base) (n + 1)) |>.withNames
          (env.names.insert (.CodegenLocal ident lvl) (fresh, refType))
      )

def freshNames (refType : CodegenRefType) (env : CodegenEnv) (refs : Array LocalRef) :
    Array Ident × CodegenEnv :=
  refs.foldl
    (init := (#[], env))
    (fun (idents, env') (ident, level) =>
      let (newIdent, env'') := freshName refType ident level env'
      (idents.push newIdent, env''))

def freshBindingGroup (refType : CodegenRefType) (level : Level) (env : CodegenEnv)
    (bindings : Array (Ident × α)) : Array (Ident × α) × CodegenEnv :=
  bindings.foldl
    (init := (#[], env))
    (fun (acc, env') (ident, binding) =>
      let (newIdent, env'') := freshName refType (some ident) level env'
      (acc.push (newIdent, binding), env''))

def lazyTopLevel (ident : Ident) (env : CodegenEnv) : CodegenEnv :=
  env.withNames (env.names.insert (.CodegenTopLevel ident) (ident, .RefLazy))

def strictCodegenRef (ref : CodegenRef) (env : CodegenEnv) : CodegenEnv :=
  match env.names.get? ref with
  | some (ident, _) => env.withNames (env.names.insert ref (ident, .RefStrict))
  | none => env

def esLocalIdent (mb : Option Ident) (level : Level) : Ident :=
  match mb with
  | some ident => Ident.mk s!"{ident.name}${level.value}"
  | none => Ident.mk s!"${level.value}"

def renameLocal (ident : Option Ident) (lvl : Level) (env : CodegenEnv) : CodegenName :=
  match env.names.get? (.CodegenLocal ident lvl) with
  | some name => name
  | none => (esLocalIdent ident lvl, .RefStrict)

def renameTopLevel (ident : Ident) (env : CodegenEnv) : CodegenName :=
  env.names.get? (.CodegenTopLevel ident) |>.getD (ident, .RefStrict)

def asTcoLoopIdent [ToEsIdent α] (value : α) : EsIdent :=
  ToEsIdent.toEsIdentWith "c" value

def asTcoReturnIdent [ToEsIdent α] (value : α) : EsIdent :=
  ToEsIdent.toEsIdentWith "r" value

def asTcoBranchIdent [ToEsIdent α] (value : α) : EsIdent :=
  ToEsIdent.toEsIdentWith "b" value

def asTcoArgIdent [ToEsIdent α] (ix : Int) (value : α) : EsIdent :=
  ToEsIdent.toEsIdentWith s!"a{ix}" value

def asTcoCopyIdent [ToEsIdent α] (value : α) : EsIdent :=
  ToEsIdent.toEsIdentWith "copy" value

def asTcoMutualIdent (idents : Array Ident) : Ident :=
  match idents.toList with
  | [ident] => ident
  | _ =>
      Ident.mk <| "$" ++ String.intercalate "" (idents.toList.map fun ident => esEscapeIdent (ident.name.take 5 |>.toString))

def asLazyIdent [ToEsIdent α] (value : α) : EsIdent :=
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

def codegenName : CodegenName → EsExpr
  | (ident, .RefStrict) =>
      build (.EsIdent { moduleName := none, value := ToEsIdent.toEsIdent ident })
  | (ident, .RefUnboxed) =>
      build (.EsIdent { moduleName := none, value := ToEsIdent.toEsIdent ident })
  | (ident, .RefLazy) =>
      build (.EsCall (build (.EsIdent { moduleName := none, value := asLazyIdent ident })) #[])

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

mutual
  partial def codegenExpr (inliner : Inliner) (env : CodegenEnv) : TcoExpr → EsExpr
    | .TcoExpr _ expr =>
        let funs : CodegenFunctions := { expr := codegenExpr inliner, block := codegenBlockStatements inliner }
        match expr with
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
            codegenLit inliner env lit
        | .App abstraction args =>
            match abstraction with
            | .TcoExpr _ (.Var qual) =>
                match inliner funs env qual (.InlineApp args) with
                | some inlined => inlined
                | none =>
                    build (EsSyntax.EsCall (codegenExpr inliner env abstraction) (args.map (fun a => EsArrayElement.EsArrayValue (codegenExpr inliner env a))))
            | _ =>
                build (EsSyntax.EsCall (codegenExpr inliner env abstraction) (args.map (fun a => EsArrayElement.EsArrayValue (codegenExpr inliner env a))))
        | .Abs args body =>
            let (idents, env') := freshNames .RefStrict env args
            esCurriedFunction (idents.map ToEsIdent.toEsIdent) (codegenBlockStatements inliner pureMode env' body)
        | .UncurriedApp abstraction args =>
            match abstraction with
            | .TcoExpr _ (.Var qual) =>
                match inliner funs env qual (.InlineApp args) with
                | some inlined => inlined
                | none =>
                    build (EsSyntax.EsCall (codegenExpr inliner env abstraction) (args.map (fun a => EsArrayElement.EsArrayValue (codegenExpr inliner env a))))
            | _ =>
                build (EsSyntax.EsCall (codegenExpr inliner env abstraction) (args.map (fun a => EsArrayElement.EsArrayValue (codegenExpr inliner env a))))
        | .UncurriedAbs args body =>
            let (idents, env') := freshNames .RefStrict env args
            esArrowFunction (idents.map ToEsIdent.toEsIdent) (codegenBlockStatements inliner pureMode env' body)
        | .UncurriedEffectAbs args body =>
            let (idents, env') := freshNames .RefStrict env args
            esArrowFunction (idents.map ToEsIdent.toEsIdent) (codegenBlockStatements inliner effectMode env' body)
        | .Accessor e acc =>
            match acc with
            | .GetProp prop => build (.EsAccess (codegenExpr inliner env e) prop)
            | .GetIndex ix => build (.EsIndex (codegenExpr inliner env e) (build (.EsInt ix)))
            | .GetCtorField _ _ _ _ field _ => build (.EsAccess (codegenExpr inliner env e) field)
        | .Update e updates =>
            build (.EsObject (#[.EsObjectSpread (codegenExpr inliner env e)] ++ updates.map (fun p => .EsObjectField p.key (codegenExpr inliner env p.value))))
        | .CtorSaturated _ ct name tag vals =>
            codegenCtor inliner env env.currentModule ct name tag (vals.map (fun v => codegenExpr inliner env v.snd))
        | .CtorDef ct name tag fields =>
            codegenCtorForType env.options name { constructors := (∅ : Std.TreeMap Ident CtorMeta).insert tag { fields, tag := 0 }, size := if ct == .SumType then 2 else 1 }
        | .LetRec lvl bindings body =>
            let (identPairs, env') := freshBindingGroup .RefStrict lvl env bindings
            let esBindings := (identPairs : Array (Ident × TcoExpr)).map (fun (ident, e) => (ToEsIdent.toEsIdent ident, some (codegenExpr inliner env' e)))
            build (EsSyntax.EsArrowFunction #[] (#[build (EsSyntax.EsLet esBindings)] ++ codegenBlockStatements inliner pureMode env' body))
        | .Let ident lvl value body =>
            let (ident', env') := freshName .RefStrict ident lvl env
            let esBinding := (ToEsIdent.toEsIdent ident', some (codegenExpr inliner env value))
            build (EsSyntax.EsArrowFunction #[] (#[build (EsSyntax.EsLet #[esBinding])] ++ codegenBlockStatements inliner pureMode env' body))
        | .Branch branches default =>
            match (branches.map (fun p => Pair.mk (codegenExpr inliner env p.fst) (codegenExpr inliner env p.snd))).toList with
            | [] => codegenExpr inliner env default
            | esBranches :: _ =>
                build (EsSyntax.EsTernary esBranches.fst esBranches.snd (codegenExpr inliner env default)) -- Simplified for now
        | .EffectBind ident lvl value body =>
            let (ident', env') := freshName .RefStrict ident lvl env
            let esBinding := (ToEsIdent.toEsIdent ident', some (build (EsSyntax.EsCall (codegenExpr inliner env value) #[])))
            build (EsSyntax.EsArrowFunction #[] (#[build (EsSyntax.EsLet #[esBinding])] ++ codegenBlockStatements inliner effectMode env' body))
        | .EffectPure value =>
            esArrowFunction #[] #[build (EsSyntax.EsReturn (some (codegenExpr inliner env value)))]
        | .EffectDefer value =>
            esArrowFunction #[] (codegenBlockStatements inliner effectMode env value)
        | .PrimOp op =>
            codegenPrimOp inliner env op
        | .PrimEffect eff =>
            match eff with
            | .EffectRefNew v => build (.EsCall (build (.EsIdent { moduleName := none, value := .Generated "$runtime.ref" })) #[.EsArrayValue (codegenExpr inliner env v)])
            | .EffectRefRead r => build (.EsAccess (codegenExpr inliner env r) "value")
            | .EffectRefWrite r v => build (.EsAssign (build (.EsAccess (codegenExpr inliner env r) "value")) (codegenExpr inliner env v))
        | .PrimUndefined => build .EsUndefined
        | .Fail msg => build (.EsRuntime .EsFail)

  partial def codegenBlockStatements (inliner : Inliner) (mode : BlockMode) (env : CodegenEnv) : TcoExpr → Array EsExpr
    | .TcoExpr _ expr =>
        match expr with
        | .Let ident lvl value body =>
            let (ident', env') := freshName .RefStrict ident lvl env
            #[build (EsSyntax.EsLet #[(ToEsIdent.toEsIdent ident', some (codegenExpr inliner env value))])] ++ codegenBlockStatements inliner mode env' body
        | .LetRec lvl bindings body =>
            let (identPairs, env') := freshBindingGroup .RefStrict lvl env bindings
            let esBindings := (identPairs : Array (Ident × TcoExpr)).map (fun (ident, e) => (ToEsIdent.toEsIdent ident, some (codegenExpr inliner env' e)))
            #[build (EsSyntax.EsLet esBindings)] ++ codegenBlockStatements inliner mode env' body
        | .Branch (branches : Array (Pair TcoExpr)) default =>
            if mode.tco then
              -- Handle TCO branches
              #[build (EsSyntax.EsReturn (some (codegenExpr inliner env (.TcoExpr ∅ expr))))] -- Fallback
            else
              let esBranches := (branches : Array (Pair TcoExpr)).map (fun (p : Pair TcoExpr) => (codegenExpr inliner env p.fst, codegenBlockStatements inliner mode env p.snd))
              let defaultBlock := codegenBlockStatements inliner mode env default
              let ifElse := (esBranches : Array (EsExpr × Array EsExpr)).foldr (init := defaultBlock) (fun (cond, yes) acc => #[build (EsSyntax.EsIfElse cond yes acc)])
              ifElse
        | _ =>
            let esExpr := codegenExpr inliner env (.TcoExpr ∅ expr)
            if mode.effect then
                match expr with
                | .EffectBind ident lvl value body =>
                    let (ident', env') := freshName .RefStrict ident lvl env
                    #[build (EsSyntax.EsLet #[(ToEsIdent.toEsIdent ident', some (build (EsSyntax.EsCall (codegenExpr inliner env value) #[])))])] ++ codegenBlockStatements inliner mode env' body
                | .EffectPure .. | .EffectDefer .. =>
                    #[build (EsSyntax.EsReturn (some (build (EsSyntax.EsCall esExpr #[]))))]
                | _ =>
                    #[build (EsSyntax.EsReturn (some esExpr))]
            else
                #[build (EsSyntax.EsReturn (some esExpr))]

  partial def codegenLit (inliner : Inliner) (env : CodegenEnv) : Literal TcoExpr → EsExpr
    | .LitInt n => build (EsSyntax.EsInt n)
    | .LitNumber n => build (EsSyntax.EsNumber n)
    | .LitString s => build (EsSyntax.EsString s)
    | .LitChar c => build (EsSyntax.EsString c.toString)
    | .LitBoolean b => build (EsSyntax.EsBoolean b)
    | .LitArray as => build (EsSyntax.EsArray ((as : Array TcoExpr).map (fun a => EsArrayElement.EsArrayValue (codegenExpr inliner env a))))
    | .LitRecord props => build (EsSyntax.EsObject ((props : Array (CoreProp TcoExpr)).map (codegenObjectElement inliner env)))

  partial def codegenObjectElement (inliner : Inliner) (env : CodegenEnv) (prop : CoreProp TcoExpr) : EsObjectElement :=
    let value := codegenExpr inliner env prop.value
    match value with
    | .mk _ (.EsIdent { moduleName := none, value := .Embedded ident "" }) =>
        if ident.name == prop.key then .EsObjectPun (.Embedded ident "") else .EsObjectField prop.key value
    | _ => .EsObjectField prop.key value

  partial def codegenPrimOp (inliner : Inliner) (env : CodegenEnv) : BackendOperator TcoExpr → EsExpr
    | .Op1 op v =>
        let arg := codegenExpr inliner env v
        match op with
        | .OpBooleanNot => build (.EsUnary .EsNot arg)
        | .OpIntBitNot => build (.EsUnary .EsBitNegate arg)
        | .OpIntNegate | .OpNumberNegate => build (.EsUnary .EsNegate arg)
        | .OpArrayLength => build (.EsAccess arg "length")
        | .OpIsTag _ => build .EsUndefined -- Should be handled by Branch
    | .Op2 op l r =>
        let lhs := codegenExpr inliner env l
        let rhs := codegenExpr inliner env r
        match op with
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

  partial def codegenCtor (inliner : Inliner) (env : CodegenEnv) (mod : ModuleName) (ct : ConstructorType) (name : ProperName) (tag : Ident) (values : Array EsExpr) : EsExpr :=
    let ctorName := build (.EsIdent { moduleName := if mod == env.currentModule then none else some mod, value := asCtorIdent name })
    let ctorValues := values.map EsArrayElement.EsArrayValue
    match ct with
    | .SumType =>
        let (ctorMeta, _) := lookupCtorInfo env { moduleName := some mod, value := tag }
        build (EsSyntax.EsCall ctorName (#[EsArrayElement.EsArrayValue (codegenTag env.options tag ctorMeta)] ++ ctorValues))
    | .ProductType =>
        build (EsSyntax.EsCall ctorName ctorValues)
end

def codegenTopLevelBindingGroup (inliner : Inliner) (env : CodegenEnv) (group : BackendBindingGroup) : Array EsExpr × CodegenEnv :=
  let env' :=
    if group.recursive then
      (freshBindingGroup .RefStrict (Level.mk 0) env group.bindings).snd
    else
      env
  let tcoEnv := topLevelTcoEnvGroup env.currentModule group.bindings
  let results := (group.bindings : Array (Ident × BackendExpr)).map (fun (ident, expr) =>
    let tcoExpr := analyze tcoEnv expr
    (ident, codegenExpr inliner env' tcoExpr))
  ((results : Array (Ident × EsExpr)).map (fun (ident, es) => esBinding (ToEsIdent.toEsIdent ident) es), env')

partial def isLazyBinding (currentModule : ModuleName) (group : Array CodegenRef) : (Ident × TcoExpr) → Bool
  | (_, tcoExpr) =>
      let rec go : TcoExpr → Bool
        | .TcoExpr _ expr =>
            match expr with
            | .Abs .. | .UncurriedAbs .. | .UncurriedEffectAbs .. | .CtorDef ..
            | .EffectBind .. | .EffectPure .. | .EffectDefer .. => true
            | .Var qual =>
                match qual.moduleName with
                | some mn =>
                    if mn == currentModule then !group.contains (CodegenRef.CodegenTopLevel qual.value) else true
                | none => true
            | .Local ident lvl => !group.contains (CodegenRef.CodegenLocal ident lvl)
            | .Lit lit => (litChildren lit).all go
            | .Accessor a _ => go a
            | .Update a b => go a && b.all (go ∘ (·.value))
            | .CtorSaturated _ _ _ _ vals => vals.all (go ∘ (·.snd))
            | .PrimOp op => (opChildren op).all go
            | .Fail _ | .PrimEffect _ | .PrimUndefined | .LetRec .. | .Let .. | .Branch ..
            | .App .. | .UncurriedApp .. | .UncurriedEffectApp .. => false
      go tcoExpr

def totalUsagesOf (ref : TcoRef) (analysis : TcoAnalysis) : Int :=
  match analysis.usages.get? ref with
  | some usage => usage.total
  | none => 0

def canUnboxRef (ref : TcoRef) (analysis : TcoAnalysis) : Bool :=
  match analysis.usages.get? ref with
  | some usage => usage.total == usage.readWrite
  | none => false

end PureScript.Backend.Optimizer.Codegen.EcmaScript.Convert
