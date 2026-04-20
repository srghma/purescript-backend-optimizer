this is a purescript project that generates optimized js from json files created by purs program, `spago test` passes, in .spago dir You can find purescript libs, in ./src/ we have lib, in ./backend-es/ - executable that is using lib.

Need to rewrite this purescript implementation in lean. Each purescript file should be rewritten in lean. I have already started. Goal - tests in backend-es should pass. Dont change test files. Instead of Dodo try to use Format from leans Std, if not possible - rewrite Dodo in lean (code You can find in .spago dir). Some if need to rewrite other libs (e.g. language-cst-parser, though I have started). Lean std You can find in /home/srghma/.elan/toolchains/leanprover--lean4---v4.30.0-rc2/src/lean

dont use unsafe defs and structs etc rather check what was the idea of original purescript implementation and reimplement in lean way. After each big change run `lake build` to see if there are no errors

Goals:
- make tests pass. Tests should: 1. run `purs` on `backend-es/test-snapshots/src/*.purs`. 2. run our app on `corefn.json` (if I am correct). 3. compare generated js to expected (`backend-es/test-snapshots/snapshots-out/*.purs`)
- each purs module should be converted to lean. (but lets not use unsafe keyword. ok? if purs has
recursive structures - we should think about idea and rewrite in lean way. Tnx)

Now lets go, friend!! :)

------

 ~/projects/purescript-backend-optimizer   main ±✚  find . -name '*.lean' -print | sort
./Main.lean
./PurescriptBackendOptimizer.lean
./PurescriptBackendOptimizer/PureScript/Backend/Optimizer/Analysis.lean
./PurescriptBackendOptimizer/PureScript/Backend/Optimizer/Builder.lean
./PurescriptBackendOptimizer/PureScript/Backend/Optimizer/Codegen/EcmaScript/Builder.lean
./PurescriptBackendOptimizer/PureScript/Backend/Optimizer/Codegen/EcmaScript/Common.lean
./PurescriptBackendOptimizer/PureScript/Backend/Optimizer/Codegen/EcmaScript.lean
./PurescriptBackendOptimizer/PureScript/Backend/Optimizer/Codegen/EcmaScript/Syntax.lean
./PurescriptBackendOptimizer/PureScript/Backend/Optimizer/Convert.lean
./PurescriptBackendOptimizer/PureScript/Backend/Optimizer/CoreFn/Json.lean
./PurescriptBackendOptimizer/PureScript/Backend/Optimizer/CoreFn.lean
./PurescriptBackendOptimizer/PureScript/Backend/Optimizer/CoreFn/Sort.lean
./PurescriptBackendOptimizer/PureScript/Backend/Optimizer/Directives/Defaults.lean
./PurescriptBackendOptimizer/PureScript/Backend/Optimizer/Directives.lean
./PurescriptBackendOptimizer/PureScript/Backend/Optimizer/Semantics/Foreign.lean
./PurescriptBackendOptimizer/PureScript/Backend/Optimizer/Semantics.lean
./PurescriptBackendOptimizer/PureScript/Backend/Optimizer/Syntax.lean
./PurescriptBackendOptimizer/PureScript/Backend/Optimizer/Tracer/Printer.lean
./PurescriptBackendOptimizer/PureScript/Backend/Optimizer/Utils.lean

vs

./src/PureScript/Backend/Optimizer/Analysis.purs
./src/PureScript/Backend/Optimizer/Builder.purs
./src/PureScript/Backend/Optimizer/Codegen/Tco.purs
./src/PureScript/Backend/Optimizer/Convert.purs
./src/PureScript/Backend/Optimizer/CoreFn/Json.purs
./src/PureScript/Backend/Optimizer/CoreFn.purs
./src/PureScript/Backend/Optimizer/CoreFn/Sort.purs
./src/PureScript/Backend/Optimizer/Debug.purs
./src/PureScript/Backend/Optimizer/Directives/Defaults.purs
./src/PureScript/Backend/Optimizer/Directives.purs
./src/PureScript/Backend/Optimizer/Semantics/Foreign.purs
./src/PureScript/Backend/Optimizer/Semantics.purs
./src/PureScript/Backend/Optimizer/Syntax.purs
./src/PureScript/Backend/Optimizer/Tracer/Printer.purs
./src/PureScript/Backend/Optimizer/Utils.purs
./backend-es/src/Main.purs
./backend-es/src/PureScript/Backend/Optimizer/Codegen/EcmaScript/Builder.purs
./backend-es/src/PureScript/Backend/Optimizer/Codegen/EcmaScript/Common.purs
./backend-es/src/PureScript/Backend/Optimizer/Codegen/EcmaScript/Convert.purs
./backend-es/src/PureScript/Backend/Optimizer/Codegen/EcmaScript/Foreign.purs
./backend-es/src/PureScript/Backend/Optimizer/Codegen/EcmaScript/Inline.purs
./backend-es/src/PureScript/Backend/Optimizer/Codegen/EcmaScript.purs
./backend-es/src/PureScript/Backend/Optimizer/Codegen/EcmaScript/Syntax.purs
./backend-es/src/Version.purs

in purs with have lib in src and exe in backend-es

lean should be just a translation of purs files

which modules present in purescript, but not reimplemented in lean? Shouldn't we implement them?
which modules implemented in lean but didnt exist in purescript? Why extra exist?


also note that in src/PureScript/Backend/Optimizer/Convert.purs algorithm is used

-- | ### Algorithm Summary for Optimized Pattern Matching Conversion
-- |
-- | The algorithm used for converting `ExprCase` into `BackendExpr` is based on two papers:
-- | 1. https://www.cs.tufts.edu/comp/150FP/archive/luc-maranget/jun08.pdf - "Compiling Pattern Matching to Good Decision Trees" (CPMtGDT paper)
-- | 2. https://julesjacobs.com/notes/patternmatching/patternmatching.pdf - "How to compile pattern matching"

we should use same algorithm idea

-----

last output was:

I added real constructor/datatype emission to PurescriptBackendOptimizer/PureScript/Backend/Optimizer/Codegen/EcmaScript/Convert.lean via codegenCtorForType, and I wired PurescriptBackendOptimizer/PureScript/Backend/Optimizer/
Codegen/EcmaScript.lean to emit those top-level ctor bindings. lake build passes.

I also ran a targeted snapshot check. The result is clear: constructor emission is now participating, but the dominant failures are still in the simplified expression/codegen path. The diffs show the next real work is:

1. replace the simplified backend-expression emitter in EcmaScript.lean with the Codegen.Tco + EcmaScript.Convert pipeline,
2. port EcmaScript.Inline,
3. then handle the pattern-match/codegen control-flow shape that is still exploding into bad nested ternaries and wrong constructor access.

The targeted snapshots I checked still fail: Snapshot.BranchSpecialization01, Snapshot.CaptureDerefRegression01, Snapshot.CaseHeuristics, Snapshot.KnownConstructors01, and Snapshot.KnownConstructors02. The diffs confirm the
problem is no longer “missing modules”; it is now “wrong main codegen algorithm.”

let continue making all tests pass.

are we progressing? which tests have passed, which are todo? lets keep progress in some file.
