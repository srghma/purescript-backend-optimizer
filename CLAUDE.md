this is a purescript project that generates optimized js from json files created by purs program, `spago test` passes, in .spago dir You can find purescript libs, in ./src/ we have lib, in ./backend-es/ - executable that is using lib.
Need to rewrite this purescript implementation in lean. Each purescript file should be rewritten in lean. I have already started. Goal - tests in backend-es should pass. Dont change test files. Instead of Dodo try to use Format from leans Std, if not possible - rewrite Dodo in lean (code You can find in .spago dir). Some if need to rewrite other libs (e.g. language-cst-parser, though I have started). Lean std You can find in /home/srghma/.elan/toolchains/leanprover--lean4---v4.30.0-rc2/src/lean

# claude --resume 985436ed-7a67-4dc2-b0c2-8bd67b773675
