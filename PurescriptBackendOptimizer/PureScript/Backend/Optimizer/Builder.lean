import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Analysis
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Convert
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.CoreFn
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Directives
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Semantics
import Std.Data.HashSet
import Std.Data.TreeMap

namespace PureScript.Backend.Optimizer.Builder

open PureScript.Backend.Optimizer.Analysis
open PureScript.Backend.Optimizer.Convert
open PureScript.Backend.Optimizer.CoreFn
open PureScript.Backend.Optimizer.Directives
open PureScript.Backend.Optimizer.Semantics
open PureScript.Backend.Optimizer.Syntax

structure BuildEnv where
  implementations : Std.TreeMap (Qualified Ident) (BackendAnalysis × ExternImpl)
  moduleCount : Nat
  moduleIndex : Nat

structure BuildOptions (m : Type → Type) where
  analyzeCustom : Ctx → BackendSyntax BackendExpr → Option BackendAnalysis
  directives : InlineDirectiveMap
  foreignSemantics : Std.TreeMap (Qualified Ident) ForeignEval
  onPrepareModule : BuildEnv → Module Ann → m (Module Ann)
  onCodegenModule : BuildEnv → Module Ann → BackendModule → OptimizationSteps → m Unit
  onTrace : String → m Unit
  traceIdents : Std.HashSet (Qualified Ident)
  traceModules : Std.HashSet ModuleName
  failOnBinding : Option (ModuleName × String)
  failOnPhase : Option (ModuleName × String)

private structure BuildState where
  directives : InlineDirectiveMap
  implementations : Std.TreeMap (Qualified Ident) (BackendAnalysis × ExternImpl)
  moduleIndex : Nat

private def bindingNames : Bind Ann → Array String
  | .NonRec (.mk _ ident _) => #[ident.name]
  | .Rec bindings => bindings.map (fun
      | .mk _ ident _ => ident.name)

private def buildTracedModule [Monad m]
    (options : BuildOptions m)
    (state : BuildState)
    (mod : Module Ann) :
    m (OptimizationSteps × BackendModule) := do
  let envBase : ConvertEnv :=
    { analyzeCustom := options.analyzeCustom
    , currentLevel := 0
    , currentModule := mod.name
    , dataTypes := ∅
    , toLevel := ∅
    , implementations := state.implementations
    , moduleImplementations := ∅
    , optimizationSteps := #[]
    , directives := state.directives
    , foreignSemantics := options.foreignSemantics
    , rewriteLimit := 10000
    , traceIdents := options.traceIdents
    , traceModules := options.traceModules
    , failOnBinding := options.failOnBinding
    , failOnPhase := options.failOnPhase
    }
  options.onTrace s!"[trace-module] start {mod.name.name}"
  options.onTrace s!"[trace-module] parseDirectiveHeader {mod.name.name}"
  let directives := parseDirectiveHeader mod.name mod.comments
  options.onTrace s!"[trace-module] buildDataTypes {mod.name.name}"
  let dataTypes := buildDataTypes (extractConstructors mod.decls)
  let env := { envBase with dataTypes }
  options.onTrace s!"[trace-module] rawBindings:start {mod.name.name}"
  let rawBindings ← mod.decls.foldlM (init := #[]) fun acc decl => do
    let names := bindingNames decl
    let label :=
      match names.toList with
      | [] => "<empty>"
      | xs => String.intercalate "," xs
    options.onTrace s!"[trace-module] binding:start {mod.name.name} {label}"
    let group := toBackendBindingGroup env decl
    options.onTrace s!"[trace-module] binding:done {mod.name.name} {label}"
    pure (acc.push group)
  options.onTrace s!"[trace-module] optimizeModuleBindings:start {mod.name.name}"
  let allowTransitiveDirectives := env.currentModule.name.startsWith "Snapshot."
  let initOptState :
      Array BackendBindingGroup ×
      Std.TreeMap (Qualified Ident) (BackendAnalysis × ExternImpl) ×
      OptimizationSteps ×
      InlineDirectiveMap :=
    (#[], env.implementations, #[], env.directives)
  let (optimizedBindings, allImplementations, optimizationSteps, _) ←
    rawBindings.foldlM (init := initOptState) fun (groupsAcc, implsAcc, stepsAcc, dirsAcc) group => do
      let (newBindings, newImpls, newStepsAcc, newDirsAcc) ←
        group.bindings.foldlM (init := (#[], implsAcc, stepsAcc, dirsAcc)) fun
            (bindingsAcc, localImplsAcc, localStepsAcc, localDirsAcc) binding => do
          let label := binding.1.name
          options.onTrace s!"[trace-module] optimizeBinding:start {mod.name.name} {label}"
          let (binding', qual, impl, steps) := optimizeTopLevelBinding env localImplsAcc binding
          options.onTrace s!"[trace-module] optimizeBinding:done {mod.name.name} {label}"
          let nextDirs :=
            if allowTransitiveDirectives then
              match inferTransitiveDirective localDirsAcc impl.2 with
              | some dirs =>
                  match localDirsAcc.get? (.EvalExtern qual) with
                  | some oldDirs =>
                      localDirsAcc.insert (.EvalExtern qual)
                        (dirs.foldl (fun acc key value => acc.insert key value) oldDirs)
                  | none => localDirsAcc.insert (.EvalExtern qual) dirs
              | none => localDirsAcc
            else
              localDirsAcc
          pure (bindingsAcc.push binding', localImplsAcc.insert qual impl, localStepsAcc ++ steps, nextDirs)
      pure (groupsAcc.push { group with bindings := newBindings }, newImpls, newStepsAcc, newDirsAcc)
  options.onTrace s!"[trace-module] optimizeModuleBindings:done {mod.name.name}"
  let localExports := Std.HashSet.ofArray mod.exports
  let (keptBindings, neededLocals) := filterUsedBindings mod.name mod.exports optimizedBindings
  options.onTrace s!"[trace-module] filterUsedBindings:done {mod.name.name}"
  let implementations :=
    allImplementations.foldl (fun acc qual impl =>
      if neededLocals.contains qual then acc.insert qual impl else acc
    ) (∅ : Std.TreeMap (Qualified Ident) (BackendAnalysis × ExternImpl))
  let usedImports :=
    keptBindings.foldl (fun acc group =>
      group.bindings.foldl (fun inner (_, expr) => Std.HashSet.union inner (exprImports mod.name expr)) acc
    ) ∅
  options.onTrace s!"[trace-module] finish {mod.name.name}"
  pure
    ( optimizationSteps,
      { name := mod.name
      , comments := mod.comments
      , imports := usedImports
      , dataTypes
      , bindings := keptBindings
      , exports := localExports
      , reExports := Std.HashSet.ofArray mod.reExports
      , foreign := Std.HashSet.ofArray mod.foreign
      , implementations := implementations
      , directives := directives.exports
      } )

def buildModules [Monad m] (options : BuildOptions m) (coreFnModules : List (Module Ann)) : m Unit := do
  let moduleCount := coreFnModules.length
  let rec go
      (state : BuildState)
      (mods : List (Module Ann)) : m Unit := do
      match mods with
      | [] => pure ()
      | mod :: rest =>
          let buildEnv : BuildEnv :=
            { implementations := state.implementations, moduleCount, moduleIndex := state.moduleIndex }
          let mod' ← options.onPrepareModule buildEnv mod
          let traced := options.traceModules.contains mod'.name
          let (optimizationSteps, backendMod) ←
            if traced then
              buildTracedModule options state mod'
            else
              pure <| toBackendModule mod'
                { analyzeCustom := options.analyzeCustom
                , currentLevel := 0
                , currentModule := mod'.name
                , dataTypes := ∅
                , toLevel := ∅
                , implementations := state.implementations
                , moduleImplementations := ∅
                , optimizationSteps := #[]
                , directives := state.directives
                , foreignSemantics := options.foreignSemantics
                , rewriteLimit := 10000
                , traceIdents := options.traceIdents
                , traceModules := options.traceModules
                , failOnBinding := options.failOnBinding
                , failOnPhase := options.failOnPhase
                }
          let newImplementations :=
            backendMod.implementations.foldl (fun acc key value => acc.insert key value) state.implementations
          let nextDirectives :=
            backendMod.directives.foldl (fun acc key value => acc.insert key value) state.directives
          let nextBuildEnv : BuildEnv :=
            { implementations := newImplementations, moduleCount, moduleIndex := state.moduleIndex }
          options.onCodegenModule nextBuildEnv mod' backendMod optimizationSteps
          go
            { directives := nextDirectives
            , implementations := newImplementations
            , moduleIndex := state.moduleIndex + 1
            }
            rest
  go { directives := options.directives, implementations := ∅, moduleIndex := 0 } coreFnModules

end PureScript.Backend.Optimizer.Builder
