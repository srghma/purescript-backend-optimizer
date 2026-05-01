import Lake
open Lake DSL
package "purescript-backend-optimizer" where
lean_lib PureScript where
@[default_target]
lean_exe "purs-backend-es" where
  root := `Main
require std from git "https://github.com/leanprover/std4" @ "main"
