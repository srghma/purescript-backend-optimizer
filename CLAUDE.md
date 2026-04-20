this is a purescript project that generates optimized js from json files created by purs program, `spago test` passes, in .spago dir You can find purescript libs, in ./src/ we have lib, in ./backend-es/ - executable that is using lib.

Need to rewrite this purescript implementation in lean. Each purescript file should be rewritten in lean. I have already started. Goal - tests in backend-es should pass. Dont change test files. Instead of Dodo try to use Format from leans Std, if not possible - rewrite Dodo in lean (code You can find in .spago dir). Some if need to rewrite other libs (e.g. language-cst-parser, though I have started). Lean std You can find in /home/srghma/.elan/toolchains/leanprover--lean4---v4.30.0-rc2/src/lean

dont use unsafe defs and structs etc rather check what was the idea of original purescript implementation and reimplement in lean way. After each big change run `lake build` to see if there are no errors

Goals:
- make tests pass. Tests should: 1. run `purs` on `backend-es/test-snapshots/src/*.purs`. 2. run our app on `corefn.json` (if I am correct). 3. compare generated js to expected (`backend-es/test-snapshots/snapshots-out/*.purs`)
- each purs module should be converted to lean. (but lets not use unsafe keyword. ok? if purs has
recursive structures - we should think about idea and rewrite in lean way. Tnx)

The current progress is in PORDTING_PROGRESS.md. When new test passes - add it to the list. When working on new tests make sure that old tests dont break.

Now lets go, friend!! :)

----

rn there is a memory leak

[276/438] Data.Map.Internal

ERROR: Memory limit exceeded (8GB). Killing process tree...

[PROFILER] Heaptrack report saved to: /home/srghma/projects/purescript-backend-optimizer/backend-es/test-snapshots/heaptrack.pbo.1776668292.gz.zst
[PROFILER] Analyze with: heaptrack --analyze /home/srghma/projects/purescript-backend-optimizer/backend-es/test-snapshots/heaptrack.pbo.1776668292.gz.zst
FAILED: Process killed due to memory leak (> 8GB). Peak: 8280MB
Build successful in 25s (Peak Memory: 8280MB)
MISSING Snapshot.AssocArrayAppend
DIFF Snapshot.AssocIntOps
--- snapshots-out/Snapshot.AssocIntOps.js       2026-04-18 20:02:08.163982631 +0700
+++ output-es-lean/Snapshot.AssocIntOps/index.js        2026-04-20 13:58:14.547342392 +0700
@@ -1,7 +1,7 @@
-const test6 = x => (((((((((2 * x | 0) * x | 0) * x | 0) * x | 0) * 60 | 0) * x | 0) * x | 0) * x | 0) * x | 0) * 42 | 0;
-const test5 = x => ((((2 * x | 0) * x | 0) * x | 0) * x | 0) * 12 | 0;
-const test4 = x => ((((2 * x | 0) * x | 0) * x | 0) * x | 0) * 12 | 0;
-const test3 = x => (((((((((3 + x | 0) + x | 0) + x | 0) + x | 0) + 12 | 0) + x | 0) + x | 0) + x | 0) + x | 0) + 13 | 0;
-const test2 = x => ((((3 + x | 0) + x | 0) + x | 0) + x | 0) + 7 | 0;


~/projects/purescript-backend-optimizer/backend-es/test-snapshots  ↱ main ±✚  heaptrack_print backend-es/test-snapshots/heaptrack.pbo.1776668292.gz.zst --print-peaks --print-allocators --merge-backtraces=1 --shorten-templates=1 | head -1000
Failed to open heaptrack log file: backend-es/test-snapshots/heaptrack.pbo.1776668292.gz.zst
reading file "backend-es/test-snapshots/heaptrack.pbo.1776668292.gz.zst" - please wait, this might take some time...
~/projects/purescript-backend-optimizer/backend-es/test-snapshots  ↱ main ±✚  heaptrack_print backend-es/test-snapshots/heaptrack.pbo.1776668017.gz.zst --print-peaks --print-allocators --merge-backtraces=1 --shorten-templates=1 | head -1000
Failed to open heaptrack log file: backend-es/test-snapshots/heaptrack.pbo.1776668017.gz.zst
reading file "backend-es/test-snapshots/heaptrack.pbo.1776668017.gz.zst" - please wait, this might take some time...
~/projects/purescript-backend-optimizer/backend-es/test-snapshots  ↱ main ±✚  heaptrack_print backend-es/test-snapshots/heaptrack.pbo.1776668292.gz.zst --print-peaks --print-allocators --merge-backtraces=1 --shorten-templates=1 | head -1000
Failed to open heaptrack log file: backend-es/test-snapshots/heaptrack.pbo.1776668292.gz.zst
reading file "backend-es/test-snapshots/heaptrack.pbo.1776668292.gz.zst" - please wait, this might take some time...
~/projects/purescript-backend-optimizer/backend-es/test-snapshots  ↱ main ±✚  ...
~/projects/purescript-backend-optimizer  ↱ main ±✚  heaptrack_print backend-es/test-snapshots/heaptrack.pbo.1776668292.gz.zst --print-peaks --print-allocators --merge-backtraces=1 --shorten-templates=1 | head -1000
reading file "backend-es/test-snapshots/heaptrack.pbo.1776668292.gz.zst" - please wait, this might take some time...
Debuggee command was: /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer build --corefn-dir=output --output-dir=output-es-lean
finished reading file, now analyzing data:

MOST CALLS TO ALLOCATION FUNCTIONS
330390 calls to allocation functions with 0B peak consumption from
lean::utf8_decode(std::__1::basic_string<> const&, std::__1::vector<>&)
 in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
16895 calls with 0B peak consumption from:
   lean_string_data
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lp_purescript_x2dbackend_x2doptimizer_PureScript_Backend_Optimizer_Codegen_EcmaScript_Common_esEscapeIdent
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lean_apply_1
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lp_purescript_x2dbackend_x2doptimizer___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_PurescriptBackendOptimizer_PureScript_Backend_Optimizer_Codegen_EcmaScript_0__PureScript_Backend_Optimizer_Codegen_EcmaScript_sortEsIdents_spec__0___redArg___lam__0___boxed
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lean_apply_2
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___redArg
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lp_purescript_x2dbackend_x2doptimizer___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_PurescriptBackendOptimizer_PureScript_Backend_Optimizer_Codegen_EcmaScript_0__PureScript_Backend_Optimizer_Codegen_EcmaScript_sortEsIdents_spec__0___redArg
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lp_purescript_x2dbackend_x2doptimizer_PureScript_Backend_Optimizer_Codegen_EcmaScript_codegenModule
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lp_purescript_x2dbackend_x2doptimizer___private_Main_0__writeModuleOutput
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lp_purescript_x2dbackend_x2doptimizer___private_Main_0__runBuild___lam__2___boxed
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lean_apply_5
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lp_purescript_x2dbackend_x2doptimizer_PureScript_Backend_Optimizer_Builder_buildModules_go___at___00PureScript_Backend_Optimizer_Builder_buildModules___at___00__private_Main_0__runBuild_spec__1_spec__1
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lp_purescript_x2dbackend_x2doptimizer___private_Main_0__runBuild
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   std::__1::__function::__func<>::operator()()
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lean::lthread::imp::_main(void*)
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   start_thread
     in /nix/store/jms7zxzm7w1whczwny5m3gkgdjghmi2r-glibc-2.42-51/lib/libc.so.6
   __clone3
     in /nix/store/jms7zxzm7w1whczwny5m3gkgdjghmi2r-glibc-2.42-51/lib/libc.so.6
16356 calls with 0B peak consumption from:
   lean_string_data
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lp_purescript_x2dbackend_x2doptimizer_PureScript_Backend_Optimizer_Codegen_EcmaScript_Common_esEscapeIdent
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lean_apply_1
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lp_purescript_x2dbackend_x2doptimizer___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_PurescriptBackendOptimizer_PureScript_Backend_Optimizer_Codegen_EcmaScript_0__PureScript_Backend_Optimizer_Codegen_EcmaScript_sortEsIdents_spec__0___redArg___lam__0___boxed
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lean_apply_2
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___redArg
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lp_purescript_x2dbackend_x2doptimizer___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_PurescriptBackendOptimizer_PureScript_Backend_Optimizer_Codegen_EcmaScript_0__PureScript_Backend_Optimizer_Codegen_EcmaScript_sortEsIdents_spec__0___redArg
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lp_purescript_x2dbackend_x2doptimizer_PureScript_Backend_Optimizer_Codegen_EcmaScript_codegenModule
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lp_purescript_x2dbackend_x2doptimizer___private_Main_0__writeModuleOutput
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lp_purescript_x2dbackend_x2doptimizer___private_Main_0__runBuild___lam__2___boxed
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lean_apply_5
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lp_purescript_x2dbackend_x2doptimizer_PureScript_Backend_Optimizer_Builder_buildModules_go___at___00PureScript_Backend_Optimizer_Builder_buildModules___at___00__private_Main_0__runBuild_spec__1_spec__1
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lp_purescript_x2dbackend_x2doptimizer___private_Main_0__runBuild
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   std::__1::__function::__func<>::operator()()
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lean::lthread::imp::_main(void*)
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   start_thread
     in /nix/store/jms7zxzm7w1whczwny5m3gkgdjghmi2r-glibc-2.42-51/lib/libc.so.6
   __clone3
     in /nix/store/jms7zxzm7w1whczwny5m3gkgdjghmi2r-glibc-2.42-51/lib/libc.so.6
12605 calls with 0B peak consumption from:
   lean_string_data
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lp_purescript_x2dbackend_x2doptimizer_PureScript_Backend_Optimizer_Codegen_EcmaScript_Common_esEscapeIdent
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lp_purescript_x2dbackend_x2doptimizer___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00PureScript_Backend_Optimizer_Codegen_EcmaScript_codegenModule_spec__2
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lp_purescript_x2dbackend_x2doptimizer_PureScript_Backend_Optimizer_Codegen_EcmaScript_codegenModule
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lp_purescript_x2dbackend_x2doptimizer___private_Main_0__writeModuleOutput
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lp_purescript_x2dbackend_x2doptimizer___private_Main_0__runBuild___lam__2___boxed
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lean_apply_5
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lp_purescript_x2dbackend_x2doptimizer_PureScript_Backend_Optimizer_Builder_buildModules_go___at___00PureScript_Backend_Optimizer_Builder_buildModules___at___00__private_Main_0__runBuild_spec__1_spec__1
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lp_purescript_x2dbackend_x2doptimizer___private_Main_0__runBuild
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   std::__1::__function::__func<>::operator()()
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lean::lthread::imp::_main(void*)
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   start_thread
     in /nix/store/jms7zxzm7w1whczwny5m3gkgdjghmi2r-glibc-2.42-51/lib/libc.so.6
   __clone3
     in /nix/store/jms7zxzm7w1whczwny5m3gkgdjghmi2r-glibc-2.42-51/lib/libc.so.6
11230 calls with 0B peak consumption from:
   lean_string_data
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lp_purescript_x2dbackend_x2doptimizer_PureScript_Backend_Optimizer_Codegen_EcmaScript_Common_esEscapeIdent
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lean_apply_1
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lp_purescript_x2dbackend_x2doptimizer___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_PurescriptBackendOptimizer_PureScript_Backend_Optimizer_Codegen_EcmaScript_0__PureScript_Backend_Optimizer_Codegen_EcmaScript_sortEsIdents_spec__0___redArg___lam__0___boxed
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lean_apply_2
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___redArg
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lp_purescript_x2dbackend_x2doptimizer___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_PurescriptBackendOptimizer_PureScript_Backend_Optimizer_Codegen_EcmaScript_0__PureScript_Backend_Optimizer_Codegen_EcmaScript_sortEsIdents_spec__0___redArg
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lp_purescript_x2dbackend_x2doptimizer___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_PurescriptBackendOptimizer_PureScript_Backend_Optimizer_Codegen_EcmaScript_0__PureScript_Backend_Optimizer_Codegen_EcmaScript_sortEsIdents_spec__0___redArg
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lp_purescript_x2dbackend_x2doptimizer_PureScript_Backend_Optimizer_Codegen_EcmaScript_codegenModule
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lp_purescript_x2dbackend_x2doptimizer___private_Main_0__writeModuleOutput
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lp_purescript_x2dbackend_x2doptimizer___private_Main_0__runBuild___lam__2___boxed
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lean_apply_5
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lp_purescript_x2dbackend_x2doptimizer_PureScript_Backend_Optimizer_Builder_buildModules_go___at___00PureScript_Backend_Optimizer_Builder_buildModules___at___00__private_Main_0__runBuild_spec__1_spec__1
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lp_purescript_x2dbackend_x2doptimizer___private_Main_0__runBuild
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   std::__1::__function::__func<>::operator()()
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lean::lthread::imp::_main(void*)
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   start_thread
     in /nix/store/jms7zxzm7w1whczwny5m3gkgdjghmi2r-glibc-2.42-51/lib/libc.so.6
   __clone3
     in /nix/store/jms7zxzm7w1whczwny5m3gkgdjghmi2r-glibc-2.42-51/lib/libc.so.6
10997 calls with 0B peak consumption from:
   lean_string_data
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lp_purescript_x2dbackend_x2doptimizer_PureScript_Backend_Optimizer_Codegen_EcmaScript_Common_esEscapeIdent
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lean_apply_1
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lp_purescript_x2dbackend_x2doptimizer___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_PurescriptBackendOptimizer_PureScript_Backend_Optimizer_Codegen_EcmaScript_0__PureScript_Backend_Optimizer_Codegen_EcmaScript_sortEsIdents_spec__0___redArg___lam__0___boxed
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lean_apply_2
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___redArg
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lp_purescript_x2dbackend_x2doptimizer___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_PurescriptBackendOptimizer_PureScript_Backend_Optimizer_Codegen_EcmaScript_0__PureScript_Backend_Optimizer_Codegen_EcmaScript_sortEsIdents_spec__0___redArg
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lp_purescript_x2dbackend_x2doptimizer___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_PurescriptBackendOptimizer_PureScript_Backend_Optimizer_Codegen_EcmaScript_0__PureScript_Backend_Optimizer_Codegen_EcmaScript_sortEsIdents_spec__0___redArg
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lp_purescript_x2dbackend_x2doptimizer_PureScript_Backend_Optimizer_Codegen_EcmaScript_codegenModule
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lp_purescript_x2dbackend_x2doptimizer___private_Main_0__writeModuleOutput
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lp_purescript_x2dbackend_x2doptimizer___private_Main_0__runBuild___lam__2___boxed
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lean_apply_5
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lp_purescript_x2dbackend_x2doptimizer_PureScript_Backend_Optimizer_Builder_buildModules_go___at___00PureScript_Backend_Optimizer_Builder_buildModules___at___00__private_Main_0__runBuild_spec__1_spec__1
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lp_purescript_x2dbackend_x2doptimizer___private_Main_0__runBuild
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   std::__1::__function::__func<>::operator()()
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lean::lthread::imp::_main(void*)
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   start_thread
     in /nix/store/jms7zxzm7w1whczwny5m3gkgdjghmi2r-glibc-2.42-51/lib/libc.so.6
   __clone3
     in /nix/store/jms7zxzm7w1whczwny5m3gkgdjghmi2r-glibc-2.42-51/lib/libc.so.6
 and 262307 from 12722 other places

15603 calls to allocation functions with 0B peak consumption from
lean_mark_mt
 in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
7 calls with 0B peak consumption from:
   lean_st_ref_set
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   l_Lean_Meta_Simp_registerBuiltinSimprocCore
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   runtime_initialize_Lean_Elab_Tactic_BVDecide_Frontend_Normalize_Simproc
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   initialize_Lean_Elab_Tactic_BVDecide_Frontend_Normalize_Simproc
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   initialize_Lean_Elab_Tactic_BVDecide_Frontend_Normalize
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   initialize_Lean_Elab_Tactic_BVDecide_Frontend_BVDecide
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   initialize_Lean_Elab_Tactic_BVDecide_Frontend_BVCheck
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   initialize_Lean_Elab_Tactic_BVDecide_Frontend
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   initialize_Lean_Elab_Tactic_BVDecide
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   initialize_Lean_Elab_Tactic
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   initialize_Lean_Elab
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   initialize_Lean
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lean_initialize
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   main
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
7 calls with 0B peak consumption from:
   lean_st_ref_set
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   l_Lean_KeyedDeclsAttribute_addBuiltin___redArg
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   runtime_initialize_Lean_Meta_Tactic_Grind_Parser
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   initialize_Lean_Meta_Tactic_Grind_Parser
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   initialize_Lean_Elab_Tactic_Grind_Main
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   initialize_Lean_Elab_Tactic_Grind
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   initialize_Lean_Elab_Tactic
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   initialize_Lean_Elab
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   initialize_Lean
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   lean_initialize
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   main
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
7 calls with 0B peak consumption from:
   lean_st_ref_set
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   l_Lean_KeyedDeclsAttribute_addBuiltin___redArg
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   runtime_initialize_Lean_Meta_Tactic_Grind_Parser
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   initialize_Lean_Meta_Tactic_Grind_Parser
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   initialize_Lean_Elab_Tactic_Grind_Main
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   initialize_Lean_Elab_Tactic_Grind
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
   initialize_Lean_Elab_Tactic
     in /home/srghma/projects/purescript-backend-optimizer/.lake/build/bin/purescript-backend-optimizer
....
