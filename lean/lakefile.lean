import Lake

open System Lake DSL

/-
Lean companion to "Circulant Butson Hadamard matrices BH(n,4) with few odd prime
factors" (same release). Toolchain and Mathlib are pinned to exactly what
openai/math pins at commit fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb
(leanprover/lean4:v4.34.1, Mathlib tag v4.34.1 = d13f23b7...).

The upstream files under `OAI/` are vendored unmodified (Apache-2.0, see NOTICE).
openai/math is not required as a Lake package: its lakefile pulls about 25 large
unrelated dependencies and patches several of them while Lake resolves them.
-/

package CBH where
  version := v!"0.1.0"
  fixedToolchain := true
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

-- Vendored, unmodified: openai/math lean/OAI/LinearAlgebra/CirculantHadamard*.
lean_lib OAI where
  roots := #[`OAI.LinearAlgebra.CirculantHadamard]
  globs := #[`OAI.LinearAlgebra.CirculantHadamard.+]

-- New material for this paper.
@[default_target] lean_lib CBH where
  roots := #[`CBH]
  globs := #[`CBH.+]
