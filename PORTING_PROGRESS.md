# Lean Port Progress

Last updated: 2026-04-20

## Module inventory

All current PureScript modules now have Lean counterparts.

PureScript modules that were previously missing in Lean but are now present:
- `PureScript.Backend.Optimizer.Codegen.Tco`
- `PureScript.Backend.Optimizer.Debug`
- `PureScript.Backend.Optimizer.Codegen.EcmaScript.Convert`
- `PureScript.Backend.Optimizer.Codegen.EcmaScript.Foreign`
- `PureScript.Backend.Optimizer.Codegen.EcmaScript.Inline`
- `Version`

Lean-only top-level files that do not correspond 1:1 to a PureScript module:
- `Main.lean`
- `PurescriptBackendOptimizer.lean`

Why those extra Lean files exist:
- `Main.lean` is the executable entrypoint replacing the `backend-es` executable wiring.
- `PurescriptBackendOptimizer.lean` is an aggregator import file for the Lean project.

## Build status

- `lake build`: passing
- `spago test`: user reported passing before port work
- Full snapshot suite against current Lean binary: failing

## Snapshot baseline

Command used:

```bash
bash scripts/run-snapshot-check.sh
```

Snapshot totals:
- Total snapshots: 147
- Passing: 2
- Failing: 145

Currently passing:
- `Snapshot.BackendSemantics02`
- `Snapshot.FunctionCompose01`

Currently failing:
- `Snapshot.AssocArrayAppend`
- `Snapshot.AssocIntOps`
- `Snapshot.AssocNumberOps`
- `Snapshot.AssocStringAppend`
- `Snapshot.BackendSemantics01`
- `Snapshot.BranchSpecialization01`
- `Snapshot.CaptureDerefRegression01`
- `Snapshot.CaseArray`
- `Snapshot.CaseBoolean`
- `Snapshot.CaseChar`
- `Snapshot.CaseGrafting`
- `Snapshot.CaseGuarded`
- `Snapshot.CaseHeuristics`
- `Snapshot.CaseInt`
- `Snapshot.CaseJacobs`
- `Snapshot.CaseLeafTco`
- `Snapshot.CaseMulti`
- `Snapshot.CaseNamed`
- `Snapshot.CaseNewtype`
- `Snapshot.CaseNumber`
- `Snapshot.CasePartial`
- `Snapshot.CaseProduct`
- `Snapshot.CaseRecord`
- `Snapshot.CaseRedBlackTree`
- `Snapshot.CaseString`
- `Snapshot.CaseSum`
- `Snapshot.ConvertableOptions01`
- `Snapshot.Cps01`
- `Snapshot.Cps02`
- `Snapshot.DefaultRulesEq01`
- `Snapshot.DefaultRulesEq02`
- `Snapshot.DefaultRulesFunction01`
- `Snapshot.DefaultRulesFunctor01`
- `Snapshot.DefaultRulesMonoid01`
- `Snapshot.DefaultRulesSemigroup01`
- `Snapshot.DefaultRulesSemigroup02`
- `Snapshot.EffectBind01`
- `Snapshot.EffectBind02`
- `Snapshot.EffectBind03`
- `Snapshot.EffectBind04`
- `Snapshot.EffectBind05`
- `Snapshot.EffectBind06`
- `Snapshot.EffectBind07`
- `Snapshot.EffectBind08`
- `Snapshot.EffectBind09`
- `Snapshot.EffectLoopCaseRegression`
- `Snapshot.EffectLoops01`
- `Snapshot.EffectLoops02`
- `Snapshot.EffectLoops03`
- `Snapshot.EffectPure01`
- `Snapshot.EffectRefs01`
- `Snapshot.EffectRefs02`
- `Snapshot.EffectUnsafe01`
- `Snapshot.EsPrecedence01`
- `Snapshot.EsPrecedence02`
- `Snapshot.EsPrecedence03`
- `Snapshot.EsSharedElse`
- `Snapshot.EscapeIdentifiers`
- `Snapshot.EtaReduceRegression01`
- `Snapshot.FloatLetRegression01`
- `Snapshot.FunctionCompose02`
- `Snapshot.FunctionCompose03`
- `Snapshot.Fusion01`
- `Snapshot.Fusion02`
- `Snapshot.HalogenVDomST01`
- `Snapshot.HalogenVDomST02`
- `Snapshot.HelloWorld01`
- `Snapshot.Heterogeneous01`
- `Snapshot.Html`
- `Snapshot.InlineArrayIndex`
- `Snapshot.InlineCase01`
- `Snapshot.InlineCase02`
- `Snapshot.InlineDirectivePropSpine01`
- `Snapshot.InlineDirectivePropSpine02`
- `Snapshot.InlineNever`
- `Snapshot.InlineReferenceIfThenElse`
- `Snapshot.InlineReferenceOpArrayLength`
- `Snapshot.InlineReferenceOpIsTag`
- `Snapshot.InlineReferencePrimOpBoolean`
- `Snapshot.InlineReferencePrimOpInt`
- `Snapshot.InlineReferencePrimOpNumber`
- `Snapshot.InlineReferenceRecordUpdate`
- `Snapshot.KnownConstructor07`
- `Snapshot.KnownConstructors01`
- `Snapshot.KnownConstructors02`
- `Snapshot.KnownConstructors03`
- `Snapshot.KnownConstructors04`
- `Snapshot.KnownConstructors05`
- `Snapshot.KnownConstructors06`
- `Snapshot.Object01`
- `Snapshot.PrimOpArray01`
- `Snapshot.PrimOpBoolean01`
- `Snapshot.PrimOpBoolean02`
- `Snapshot.PrimOpBooleanNotRegression`
- `Snapshot.PrimOpChar01`
- `Snapshot.PrimOpChar02`
- `Snapshot.PrimOpInt01`
- `Snapshot.PrimOpInt02`
- `Snapshot.PrimOpInt03`
- `Snapshot.PrimOpIntBit01`
- `Snapshot.PrimOpIntBit02`
- `Snapshot.PrimOpIntDiv`
- `Snapshot.PrimOpNumber01`
- `Snapshot.PrimOpNumber02`
- `Snapshot.PrimOpString01`
- `Snapshot.PrimOpString02`
- `Snapshot.PrimOpString03`
- `Snapshot.ProfunctorLenses01`
- `Snapshot.ProfunctorLenses02`
- `Snapshot.RecordUnion01`
- `Snapshot.RecursionSchemes01`
- `Snapshot.RecursiveBindingGroup01`
- `Snapshot.RecursiveBindingGroup02`
- `Snapshot.STArray01`
- `Snapshot.STArray02`
- `Snapshot.STArray03`
- `Snapshot.STArray04`
- `Snapshot.STArray05`
- `Snapshot.STArrayUnsafeThawFreezeLengthRegression`
- `Snapshot.STLoops01`
- `Snapshot.STLoops02`
- `Snapshot.STLoops03`
- `Snapshot.STObject01`
- `Snapshot.STRun01`
- `Snapshot.ShowLiterals`
- `Snapshot.StringLiteral01`
- `Snapshot.Tco01`
- `Snapshot.Tco02`
- `Snapshot.Tco03`
- `Snapshot.Tco04`
- `Snapshot.Tco05`
- `Snapshot.Tco06`
- `Snapshot.TopLevelHygiene01`
- `Snapshot.TopLevelHygiene02`
- `Snapshot.UncurriedEffectFns01`
- `Snapshot.UncurriedEffectFns02`
- `Snapshot.UncurriedFns01`
- `Snapshot.UncurriedLocalAbs01`
- `Snapshot.UncurriedSTFns01`
- `Snapshot.UncurriedSTFns02`
- `Snapshot.UnpackArray01`
- `Snapshot.UnsafePerformEffect`
- `Snapshot.VanLaarhovenTraversals01`
- `Snapshot.Variant01`
- `Snapshot.Variant02`

## Completed since last checkpoint

- Restored a clean `lake build` after `LocalRef`-related compile drift in:
  - `Semantics.lean`
  - `Semantics/Foreign.lean`
  - `Convert.lean`
  - `Codegen/Tco.lean`
  - `Codegen/EcmaScript/Inline.lean`
  - `Codegen/EcmaScript.lean`
  - `Main.lean`
- Expanded `EcmaScript.Inline.lean` to include many of the original PureScript inline rules:
  - ST array helpers
  - object helpers
  - `concatArray`
  - `for` / `foreach` loop inliners
- Kept constructor/datatype emission in the JS backend.
- Fixed a definite Lean codegen bug where expression-position `Branch` only emitted the first ternary arm.
- Ported part of the original `Semantics.purs` behavior back into `Semantics.lean`:
  - `shouldInlineLet`
  - rewrite-node evaluation for `RewriteInline`, `RewriteUnpackOp`, `RewriteDistBranchesLet`, `RewriteDistBranchesOp`
  - local group lookup
  - initial uncurried abstraction handling
  - initial `evalMkFn` / `evalUncurriedBeta` plumbing

## Current diagnosis

The dominant problem is not missing modules anymore. It is that the generated JS still does not match the original backend behavior in several core areas:

- pattern-match compilation shape is wrong
- constructor representation and field access are still inconsistent in multiple places
- semantics still contains placeholder/stub behavior in critical paths
- the current JS codegen path is still behaviorally far from the original `Codegen.Tco` + `EcmaScript.Convert` + `EcmaScript.Inline` pipeline

Examples from failing snapshots:
- `Snapshot.CaseHeuristics`: malformed duplicated nested case tree
- `Snapshot.CaptureDerefRegression01`: wrong constructor payload handling and dereference behavior
- `Snapshot.KnownConstructors01`: known-constructor simplification is wrong
- `Snapshot.Variant01` and `Snapshot.Variant02`: foreign/inlining behavior is still largely stubbed or incorrect
- `Snapshot.FunctionCompose02` and `Snapshot.FunctionCompose03`: function-composition semantics are still wrong
- `Snapshot.UncurriedFns01` and `Snapshot.UncurriedEffectFns01`: now much closer in shape, but still missing the original staging/capture behavior

Obvious remaining stubs identified in Lean:
- `Semantics.evalMkFn`
- `Semantics.mkFnFromArgs`
- `Semantics.mkUncurriedAppRewrite`
- several `Semantics` cases that still fall back to `NeutPrimUndefined`

## Next work order

1. Finish porting `EcmaScript.Inline` to cover the original PureScript inliners, not just the small current subset.
2. Replace remaining simplified expression/codegen behavior with the actual original `Tco` + `EcmaScript.Convert` path semantics.
3. Fix constructor layout and accessor assumptions consistently across semantics and JS codegen.
4. Re-run the full snapshot suite after each major codegen milestone and update this file.
