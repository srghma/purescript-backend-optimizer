module
import PurescriptBackendOptimizer.Analysis
import PurescriptBackendOptimizer.Convert
import PurescriptBackendOptimizer.CoreFn.Basic
import PurescriptBackendOptimizer.Directives
import PurescriptBackendOptimizer.Semantics
import Std.Data.HashSet
import Std.Data.HashMap

namespace PurescriptBackendOptimizer.Builder

open PurescriptBackendOptimizer.Analysis
open PurescriptBackendOptimizer.Convert
open PurescriptBackendOptimizer.CoreFn
open PurescriptBackendOptimizer.Directives
open PurescriptBackendOptimizer.Semantics
open PurescriptBackendOptimizer.Syntax

structure BuildEnv where
  implementations : Std.HashMap (Qualified Ident) (BackendAnalysis × ExternImpl)
  moduleCount : Nat
  moduleIndex : Nat

structure BuildOptions (m : Type → Type) where
  analyzeCustom : Ctx → BackendSyntax BackendExpr → Option BackendAnalysis
  directives : InlineDirectiveMap
  foreignSemantics : Std.HashMap (Qualified Ident) ForeignEval
  onPrepareModule : BuildEnv → Module Ann → m (Module Ann)
  onCodegenModule : BuildEnv → Module Ann → BackendModule → OptimizationSteps → m Unit
  onTrace : String → m Unit
  traceIdents : Std.HashSet (Qualified Ident)
  traceModules : Std.HashSet ModuleName
  failOnBinding : Option (ModuleName × String)
  failOnPhase : Option (ModuleName × String)

private structure BuildState where
  directives : InlineDirectiveMap
  implementations : Std.HashMap (Qualified Ident) (BackendAnalysis × ExternImpl)
  moduleIndex : Nat

private def bindingNames : Bind Ann → Array String
  | .NonRec (.mk _ ident _) => #[ident.toString]
  | .Rec bindings => bindings.map (fun
      | .mk _ ident _ => ident.toString)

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
  options.onTrace s!"[trace-module] start {mod.name.toString}"
  options.onTrace s!"[trace-module] parseDirectiveHeader {mod.name.toString}"
  let directives := parseDirectiveHeader mod.name mod.comments
  options.onTrace s!"[trace-module] buildDataTypes {mod.name.toString}"
  let dataTypes := buildDataTypes (extractConstructors mod.decls)
  let env := { envBase with dataTypes }
  options.onTrace s!"[trace-module] rawBindings:start {mod.name.toString}"
  let rawBindings ← mod.decls.foldlM (init := #[]) fun acc decl => do
    let names := bindingNames decl
    let label :=
      match names.toList with
      | [] => "<empty>"
      | xs => String.intercalate "," xs
    options.onTrace s!"[trace-module] binding:start {mod.name.toString} {label}"
    let group := toBackendBindingGroup env decl
    options.onTrace s!"[trace-module] binding:done {mod.name.toString} {label}"
    pure (acc.push group)
  options.onTrace s!"[trace-module] optimizeModuleBindings:start {mod.name.toString}"
  let allowTransitiveDirectives := env.currentModule.toString.startsWith "Snapshot."
  let initOptState :
      Array BackendBindingGroup ×
      Std.HashMap (Qualified Ident) (BackendAnalysis × ExternImpl) ×
      OptimizationSteps ×
      InlineDirectiveMap :=
    (#[], env.implementations, #[], env.directives)
  let (optimizedBindings, allImplementations, optimizationSteps, _) ←
    rawBindings.foldlM (init := initOptState) fun (groupsAcc, implsAcc, stepsAcc, dirsAcc) group => do
      let (newBindings, newImpls, newStepsAcc, newDirsAcc) ←
        group.bindings.foldlM (init := (#[], implsAcc, stepsAcc, dirsAcc)) fun
            (bindingsAcc, localImplsAcc, localStepsAcc, localDirsAcc) binding => do
          let label := binding.1.toString
          options.onTrace s!"[trace-module] optimizeBinding:start {mod.name.toString} {label}"
          let (binding', qual, impl, steps) := optimizeTopLevelBinding env localImplsAcc binding
          options.onTrace s!"[trace-module] optimizeBinding:done {mod.name.toString} {label}"
          let nextDirs :=
            if allowTransitiveDirectives then
              match inferTransitiveDirective localDirsAcc impl.2 with
              | some dirs =>
                  match localDirsAcc.get? (.EvalExtern qual) with
                  | some oldDirs =>
                      localDirsAcc.insert (.EvalExtern qual)
                        (dirs.fold (fun acc key value => acc.push (key, value)) oldDirs)
                  | none => localDirsAcc.insert (.EvalExtern qual) dirs.toArray
              | none => localDirsAcc
            else
              localDirsAcc
          pure (bindingsAcc.push binding', localImplsAcc.insert qual impl, localStepsAcc ++ steps, nextDirs)
      pure (groupsAcc.push { group with bindings := newBindings }, newImpls, newStepsAcc, newDirsAcc)
  options.onTrace s!"[trace-module] optimizeModuleBindings:done {mod.name.toString}"
  let localExports := mod.exports.foldl (fun acc x => acc.insert x) (∅ : Std.HashSet Ident)
  let (keptBindings, neededLocals) := filterUsedBindings mod.name mod.exports optimizedBindings
  options.onTrace s!"[trace-module] filterUsedBindings:done {mod.name.toString}"
  let implementations :=
    allImplementations.foldl (fun acc key value =>
      if neededLocals.contains key then acc.insert key value else acc
    ) (∅ : Std.HashMap (Qualified Ident) (BackendAnalysis × ExternImpl))
  let usedImports :=
    keptBindings.foldl (fun acc group =>
      group.bindings.foldl (fun inner (_, expr) => Std.HashSet.union inner (exprImports mod.name expr)) acc
    ) (∅ : Std.HashSet ModuleName)
  options.onTrace s!"[trace-module] finish {mod.name.toString}"
  pure
    ( optimizationSteps,
      { name := mod.name
      , comments := mod.comments
      , imports := usedImports
      , dataTypes
      , bindings := keptBindings
      , exports := localExports
      , reExports := mod.reExports.foldl (fun acc x => acc.insert x) (∅ : Std.HashSet ReExport)
      , foreign := mod.foreign.foldl (fun acc x => acc.insert x) (∅ : Std.HashSet Ident)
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

end Builder
