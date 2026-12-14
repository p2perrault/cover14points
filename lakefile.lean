import Lake
open Lake DSL

package «fourteenCover» where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.15.0"

lean_lib «FCComp» where
  precompileModules := true

@[default_target]
lean_lib «FourteenCover» where




lean_exe kbench4 where
  root := `Bench.KBench4

lean_exe arctest where
  root := `Bench.ArcTest

lean_exe sweeptest where
  root := `Bench.SweepTest

lean_exe bbtest where
  root := `Bench.BBTest

lean_exe fodriver where
  root := `Bench.FODriver

lean_exe tabcheck where
  root := `Bench.TabCheck

lean_exe fodriver2 where
  root := `Bench.FODriver

lean_exe fosample where
  root := `Bench.FOSample

lean_exe bbteste where
  root := `Bench.BBTestE
