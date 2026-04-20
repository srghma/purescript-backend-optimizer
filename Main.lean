import PurescriptBackendOptimizer
import Lean.Data.Json
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Codegen.EcmaScript.Foreign
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Semantics.Foreign

open PureScript.Backend.Optimizer.Builder
open PureScript.Backend.Optimizer.Codegen.EcmaScript
open PureScript.Backend.Optimizer.Codegen.EcmaScript.Builder
open PureScript.Backend.Optimizer.Codegen.EcmaScript.Foreign
open PureScript.Backend.Optimizer.Convert
open PureScript.Backend.Optimizer.CoreFn
open PureScript.Backend.Optimizer.Semantics

private def mergeForeignSemantics
    (lhs rhs : Std.TreeMap (Qualified Ident) ForeignEval) :
    Std.TreeMap (Qualified Ident) ForeignEval :=
  rhs.foldl (fun acc key value => acc.insert key value) lhs

private structure BuildArgs where
  coreFnDir : System.FilePath := "output"
  outputDir : System.FilePath := "output-es"

private def parseModuleSet (raw : String) : Std.HashSet ModuleName :=
  raw.splitOn "," |>.foldl
    (fun acc name =>
      let trimmed := name.trimAscii.toString
      if trimmed.isEmpty then acc else acc.insert (ModuleName.mk trimmed))
    ∅

private def parseBindingProbe (raw : String) : Option (ModuleName × String) :=
  let pieces := raw.splitOn "."
  match pieces.reverse with
  | [] | [_] => none
  | ident :: revMod =>
      let modName := String.intercalate "." revMod.reverse
      if modName.isEmpty || ident.isEmpty then none else some (ModuleName.mk modName, ident)

private def parseBuildArgs : List String → BuildArgs
  | [] => {}
  | arg :: rest =>
      if arg.startsWith "--corefn-dir=" then
        { (parseBuildArgs rest) with coreFnDir := System.FilePath.mk (arg.drop 13).toString }
      else if arg.startsWith "--output-dir=" then
        { (parseBuildArgs rest) with outputDir := System.FilePath.mk (arg.drop 13).toString }
      else
        parseBuildArgs rest

private def writeModuleOutput (outputDir : System.FilePath) (backendMod : BackendModule) : IO Unit := do
  let moduleDir := outputDir / backendMod.name.name
  IO.FS.createDirAll moduleDir
  let filePath := moduleDir / "index.js"
  let contents := codegenModule { intTags := false } backendMod.implementations backendMod
  IO.FS.writeFile filePath contents

private def copyRuntime (outputDir : System.FilePath) : IO Unit := do
  let runtimePath : System.FilePath := "backend-es/runtime.js"
  if ← runtimePath.pathExists then
    IO.FS.writeFile (outputDir / "runtime.js") (← IO.FS.readFile runtimePath)

private def runBuild (args : BuildArgs) : IO UInt32 := do
  let traceModules :=
    match (← IO.getEnv "PBO_TRACE_MODULE_BINDINGS") with
    | some raw => parseModuleSet raw
    | none => ∅
  let failOnBinding := (← IO.getEnv "PBO_FAIL_ON_BINDING") >>= parseBindingProbe
  let failOnPhase := (← IO.getEnv "PBO_FAIL_ON_PHASE") >>= parseBindingProbe
  match ← coreFnModulesFromOutput args.coreFnDir with
  | .error errors =>
      for (path, err) in errors do
        IO.eprintln s!"{path}: {err}"
      pure 1
  | .ok modules => do
      IO.FS.createDirAll args.outputDir
      copyRuntime args.outputDir
      let options : BuildOptions IO :=
        { analyzeCustom := fun _ _ => none
        , directives := defaultDirectiveMap
        , foreignSemantics := mergeForeignSemantics
            PureScript.Backend.Optimizer.Semantics.Foreign.coreForeignSemantics
            esForeignSemantics
        , onPrepareModule := fun build mod => do
            IO.eprintln s!"[{build.moduleIndex + 1}/{build.moduleCount}] {mod.name.name}"
            pure mod
        , onCodegenModule := fun _ _ backendMod _ => writeModuleOutput args.outputDir backendMod
        , onTrace := IO.eprintln
        , traceIdents := ∅
        , traceModules
        , failOnBinding
        , failOnPhase
        }
      buildModules options modules
      pure 0

def main (args : List String) : IO UInt32 :=
  match args with
  | "build" :: rest => runBuild (parseBuildArgs rest)
  | _ => do
      IO.eprintln "usage: purescript-backend-optimizer build [--corefn-dir=PATH] [--output-dir=PATH]"
      pure 1
