# Lean formalization

This directory is a Lean 4 formalization in progress for the paper in this repository. It was developed in a separate private repository and copied here unchanged at that repository's commit `e9a0220`; only this README and the workflow paths were changed.

**Target.** Theorem 2 of the paper:
- (a) there is no circulant $BH(2m,2^b)$ with $m>1$ odd and $b\ge2$;
- (b) there is no perfect quaternary sequence of length $4m$ with $m>1$ odd.

**Proved without `sorry`.** [`CBH/Audit.lean`](CBH/Audit.lean) prints the axioms used by each declaration below. The list is only `propext`, `Classical.choice` and `Quot.sound`. The CI run is recorded in [VERIFICATION.md](../VERIFICATION.md).
- The local lemma at the prime above 2, which is the paper's Lemma 3.2: `mem_ringE_iff`, `local_lemma` and `principal_not_mem_ringE`.
- Steps 1 and 2 of the proof of Theorem 2(a): `butson_step_one` and `butson_step_two`.
- The witnesses at lengths 2 and 4, and the equivalence between perfect sequences and circulant $BH(n,4)$: `perfect_length_two`, `perfect_length_four` and `existsCirculantBH_iff`.

**Not yet proved.** The four main statements of Theorem 2 are stated in [`CBH/Statements.lean`](CBH/Statements.lean) and still end in `sorry`. [SCOPE.md](SCOPE.md) lists the missing pieces and the points where the paper and the upstream development differ.

**Build.** The toolchain is Lean v4.34.1 with Mathlib v4.34.1, matching upstream. Run `lake build CBH` in this directory. GitHub Actions ([`../.github/workflows/lean.yml`](../.github/workflows/lean.yml)) builds every push to `main` that touches Lean inputs.

**License.** Released under GPL-3.0-only, like the rest of the repository; see [LICENSE](LICENSE). The files under `OAI/` are copied unmodified from [openai/math](https://github.com/openai/math) at commit `fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb`. They remain under the Apache License 2.0; see [NOTICE](NOTICE) and [LICENSES/](LICENSES/).
