# Lean scope: Theorem 2 (`th:small2`)

Status (2026-12-06, milestone 3). The laptop has no Lean, so all compiling
runs in GitHub Actions. Pinned statements are unchanged from milestone 2.

Proved without `sorry`. In CI run 47682678452 (commit `4ed53e5`), `#print axioms`
in `CBH/Audit.lean` lists only `propext`, `Classical.choice`, `Quot.sound` for:

| declaration | paper | note |
|---|---|---|
| `mem_ringE_iff` | §3.2, definition of `E` | `(T²/π)² ∈ R` from `T⁴ = 2(1-2Z+3Z²-2Z³)` and `π² = 2ι` (`tau_sq`) |
| `local_lemma` | §3.2, `lem:local` | `T`-coordinates; case split on whether `α₀` or `β₀` is a unit, or both are `π`·unit |
| `principal_not_mem_ringE` | §3.2, after `lem:local` | |
| `butson_step_one` | §3.1 Step 1 | hypothesis `he : 1 ≤ e` is unused (harmless; the linter flags it) |
| `butson_step_two` | §3.1 Step 2 | |
| `perfect_length_two`, `perfect_length_four` | remarks after §3.1, §3.2 | `m = 1` witnesses |
| `openai_lemma_3_1` | §2, `lem:openai` | upstream wrapper |

`existsCirculantBH_iff` (bridge, item 1): also proved without `sorry`, in CI run 47683394145 (commit `323f7ee`), with the same three axioms. The case `n = 0` is handled separately; for `n > 0` it reindexes by `Equiv.addRight`.

Still `sorry`: the four main theorems, `no_circulant_BH_two_mul_odd`, its sequence
form, and the two statements of Theorem 2(b). They were out of scope for this
lane. What they need is scope-table items 3, 5, 7, 11, 13 and 14: the
group-ring transfer, the alternating product of odd characters, the dyadic DVR,
and the assembly. The 2(a) Step 3 gap recorded in §9 is still open.

Helpers that are not pinned (`mk4`, `mk2`, `toK4_*`, `tau_sq`, `transfer_E`,
`E_identity_O`, `augNormalized_mem`, `dyadic_core`, `step_one_core`,
`mul_star_of_pow_eq_one`, …) sit in `CBH/Statements.lean` beside the
declarations they serve. Every `linear_combination` certificate was first
checked symbolically with sympy.

Paper: `paper/main.tex`, Theorem 2 (§3):
(a) for odd `m > 1` and `b ≥ 2` there is no circulant `BH(2m, 2^b)`
(§3.1, `sec:butson`);
(b) for odd `m > 1` there is no perfect quaternary sequence of length `4m`
(§3.2, `sec:4m`, Lemma `lem:local`).

Upstream: `openai/math` at `fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb`,
`lean/OAI/LinearAlgebra/CirculantHadamard/` (68 files, 9496 lines, about 850
declarations), toolchain `leanprover/lean4:v4.34.1`, Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`, which is the Mathlib tag `v4.34.1`.

## 1. Upstream declarations, quoted exactly

All names live under `OAI.CirculantHadamard`.

**OpenAI Lemma 3.1 (local comparison).** `LocalComparison.lean`:

```lean
def OrderPCompared (p e : ℕ) [NeZero p] (F : Elem A (p ^ (e + 1))) : Prop :=
  ∃ u : (RamifiedLocal.Extension A p 0)ˣ,
    orderPValue A p e F = (u : RamifiedLocal.Extension A p 0) *
      algebraMap A (RamifiedLocal.Extension A p 0) (augmentation (p ^ (e + 1)) F) ∧
    (u : RamifiedLocal.Extension A p 0) - 1 ∈
      Ideal.span {RamifiedLocal.uniformizer A p 0}

variable [IsDomain A] [CharZero A] [IsDiscreteValuationRing A]

theorem local_character_comparison (p : ℕ) [NeZero p] (hp : p.Prime)
    (hmax : IsLocalRing.maximalIdeal A = Ideal.span {(p : A)})
    (e : ℕ) (b : Aˣ) (F K : Elem A (p ^ (e + 1)))
    (hFK : F * K = scalar (p ^ (e + 1)) ((p : A) ^ (e + 1) * (b : A))) :
    OrderPCompared A p e F ∧ OrderPCompared A p e K
```

Here `Elem A n = AddMonoidAlgebra A (ZMod n)`,
`RamifiedLocal.Extension A p k = AdjoinRoot (cyclotomic (p ^ (k + 1)) A)`,
`orderPValue` evaluates at `AdjoinRoot.root (cyclotomic p A)`, and
`uniformizer A p 0 = root - 1`.

The transport to an actual root in a global ring is
`AlternatingLocalization.actual_local_character_association`:

```lean
theorem actual_local_character_association
    (f : A₀ →+* R) (m : MaximalSpectrum R)
    [IsDomain (AtComap f m)] [CharZero (AtComap f m)]
    [IsDiscreteValuationRing (AtComap f m)]
    (p : ℕ) [NeZero p] (hp : p.Prime) (hpm : (p : R) ∈ m.asIdeal)
    (hmax : IsLocalRing.maximalIdeal (AtComap f m) =
      Ideal.span {(p : AtComap f m)})
    (rho : R) (hrho : rho ^ p = 1)
    (hroot : (Polynomial.cyclotomic p R).eval rho = 0)
    (n e c : ℕ) [NeZero n] (hn : n = p ^ (e + 1))
    (hrhon : rho ^ n = 1) (hc : IsUnit (c : AtComap f m))
    (F K : Elem A₀ n)
    (hFK : F * K = scalar n ((p : A₀) ^ (e + 1) * (c : A₀))) :
    LocalComparison.ResidueOneAssociated (IsLocalRing.residue (AtMaximal R m))
      (algebraMap R (AtMaximal R m)
        (evaluate f (CyclicPolynomial.powerCharacter n rho hrhon) F))
      (algebraMap R (AtMaximal R m) (evaluate f 1 F))
```

with `ResidueOneAssociated residue x y := ∃ u : Sˣ, x = u * y ∧ residue u = 1`.

**Kronecker.** `Kronecker.lean`, `CyclotomicTorsion.lean`:

```lean
theorem root_of_unity_of_norm_embeddings (K : Type uK) [Field K] [NumberField K]
    {z : K} (hzi : IsIntegral ℤ z)
    (hz : ∀ σ : K →+* ℂ, ‖σ z‖ = 1) :
    ∃ n : ℕ, 0 < n ∧ z ^ n = 1

theorem finite_adjoin_root_of_unity (s : Set ℂ) (hs : s.Finite)
    (hroots : ∀ ζ ∈ s, ∃ n : ℕ, 0 < n ∧ ζ ^ n = 1)
    (z : Algebra.adjoin ℤ s)
    (hz : ∀ σ : Algebra.adjoin ℤ s →+* ℂ, ‖σ z‖ = 1) :
    ∃ n : ℕ, 0 < n ∧ z ^ n = 1

theorem B_root_of_unity (u : ℕ) (z : CyclotomicRings.B u)
    (hz : ∀ σ : CyclotomicRings.B u →+* ℂ, ‖σ z‖ = 1) :
    ∃ n : ℕ, 0 < n ∧ z ^ n = 1
```

The first is a wrapper of Mathlib's `NumberField.Embeddings.pow_eq_one_of_norm_eq_one`.
Here `B u = rootRing u.primeFactors` and
`rootRing s = Algebra.adjoin ℤ ({Complex.I} ∪ rho '' s)`, with
`rho p = Complex.exp (2 * Real.pi * Complex.I / p)`.

**Torsion lemma (paper `lem:torsion`).** `ResidueTorsion.lean`, with
`[CommRing R] [IsDomain R] [Field K]`:

```lean
theorem eq_one_of_residue_one_of_not_dvd {p m : ℕ} [CharP K p]
    (f : R →+* K) (z : R) (hmap : f z = 1) (hpow : z ^ m = 1)
    (hm : ¬ p ∣ m) : z = 1

theorem exists_prime_power_of_residue_one {p : ℕ} [CharP K p]
    (f : R →+* K) (z : R) (hp : p.Prime) (hmap : f z = 1)
    (hfinite : ∃ N : ℕ, 0 < N ∧ z ^ N = 1) :
    ∃ a : ℕ, z ^ (p ^ a) = 1

theorem units_eq_one_of_residue_one_of_odd [CharP K 2]
    (f : R →+* K) (u : Rˣ) (hmap : f (u : R) = 1)
    (hfinite : ∃ m : ℕ, 0 < m ∧ Odd m ∧ u ^ m = 1) : u = 1
```

**Alternating product.** `AlternatingProducts.lean` (generic):

```lean
def alternatingProduct (t : Finset I) (x : Finset I → G) : G :=
  ∏ S ∈ t.powerset, (x S) ^ subsetSign S        -- subsetSign S = (-1) ^ S.card
```

`AlternatingLocalization.lean` and `AlternatingTorsion.lean`. These are
specialized; see §2.

```lean
theorem exists_integral_alternatingProduct (u : ℕ) [NeZero (u ^ 2)]
    (hu : 0 < u) (huodd : Odd u)
    (x : Elem GaussianRing (u ^ 2))
    (hx : x * ringStar x = scalar (u ^ 2) ((u ^ 2 : ℕ) : GaussianRing)) :
    ∃ z : B u, algebraMap (B u) (FractionRing (B u)) z =
      alternatingProduct (Finset.univ : Finset (PrimeIndex u))
        (fun S => algebraMap (B u) (FractionRing (B u)) (subsetEvaluation u hu S x))

theorem alternatingProduct_prime_power_torsion (u : ℕ) [NeZero (u ^ 2)]
    (hu : 1 < u) (huodd : Odd u) (x : CyclicRing.Elem GaussianRing (u ^ 2))
    (hx : x * CyclicRing.ringStar x =
      CyclicRing.scalar (u ^ 2) ((u ^ 2 : ℕ) : GaussianRing))
    (p : PrimeIndex u) :
    ∃ a : ℕ, (alternatingValue u (lt_trans Nat.zero_lt_one hu) x) ^ (p.val ^ a) = 1

theorem alternatingProduct_odd_torsion (u : ℕ) [NeZero (u ^ 2)]
    (hu : 1 < u) (huodd : Odd u) (x : CyclicRing.Elem GaussianRing (u ^ 2))
    (hx : x * CyclicRing.ringStar x =
      CyclicRing.scalar (u ^ 2) ((u : GaussianRing) ^ 2)) :
    ∃ m : ℕ, 0 < m ∧ Odd m ∧
      (alternatingValue u (lt_trans Nat.zero_lt_one hu) x) ^ m = 1
```

Here `subsetEvaluation u hu S : Elem GaussianRing (u ^ 2) →+* B u` evaluates the
odd part at the product of the fixed order-`p` characters for `p ∈ S`.

**Final theorem.** `Main.lean`, `BinaryContradiction.lean`:

```lean
theorem exists_iff_order_one_or_four (n : ℕ) (hn : 0 < n) :
    ExistsRealCirculantHadamard n ↔ n = 1 ∨ n = 4

theorem not_exists_four_mul_odd_square {u : ℕ}
    (hu : 1 < u) (hodd : Odd u) :
    ¬ ExistsRealCirculantHadamard (4 * u ^ 2)
```

### How upstream's 2-adic step plugs in

`binary_sign_norm_impossible` splits the length-`4u²` sign row by CRT into four
blocks on `C_{u²}`. It forms three Gaussian-coefficient elements `C, D, G` of
`Elem GaussianRing (u²)`, each with norm `u²`. Their alternating products have
odd torsion (`alternatingProduct_odd_torsion`). Then
`BinaryLocalFamily.contradiction_of_evaluated_data` works in `O u`, the
localization of `B u` at some maximal ideal containing 2. Since `u²` is odd,
every subset evaluation is a unit there (`BinaryLocalRing.norm_isUnit`). A
residue-sum identity modulo 2 (`BinaryCharacterSum`, `BinaryResidue`)
contradicts `units_eq_one_of_residue_one_of_odd`.

Upstream never needs a valuation at 2: every element it meets at 2 is a unit.
Our norms `4m` and `2m` are even, so the paper's dyadic step needs a discrete
valuation ring at 2. That ring, the ring `E`, and the step 1 valuation argument
have no upstream counterpart. From `Binary*`, only generic helpers carry over
(`BinaryLocalization.residue_char_two`, `map_i_eq_one`, `odd_power_of_map`).

## 2. Does upstream Lemma 3.1 match the paper's use?

Yes, at the local level. Upstream is slightly more general than the paper's
`lem:openai`:

| paper `lem:openai` | upstream `local_character_comparison` |
|---|---|
| `p` odd | any prime `p` |
| `O` = localization, at a prime above `p`, of the ring of integers of a number field unramified at `p` | any char-0 DVR `A` with `maximalIdeal A = (p)`, which is exactly "unramified at `p`" |
| `x, y ∈ O[C_{p^e}]`, `xy = s`, `v_p(s) = e` | `F K : Elem A (p^(e+1))`, `F*K = p^(e+1)·b` with `b` a unit (same, with the exponent shifted by one) |
| `χ_η(x)/χ_1(x)` is a unit with residue 1 | `χ_η(F) = u · aug(F)` with `u - 1 ∈ (root - 1)`, the maximal ideal of `A[x]/Φ_p`, for both `F` and `K`. With `aug F ≠ 0` (`local_character_comparison_denominators`) this is the ratio statement. |
| `η` a root of order `p` in the field | abstract root of `Φ_p` over `A`, transported to the actual `ρ_p` by `actual_local_character_association` |

The paper applies it with group `C_{p^e}` the full Sylow subgroup of `C_m`,
scalar `4m` or `2m` (so `c = 4m/p^e` or `2m/p^e`, prime to `p`), and
coefficient ring `ℤ[ζ_{2^b}, ζ_{p'} : p' ≠ p]` localized at a prime above `p`.
These meet upstream's hypotheses. The `IsDiscreteValuationRing` and `hmax`
instances must be supplied for that ring.

The global layer does **not** match the paper's use and must be redone.
`PrimeComponents.exponent u p := (u^2).factorization p`, every lemma in
`PrimeCharacterEvaluations` / `AlternatingLocalization` / `AlternatingTorsion` /
`BinaryLocalFamily` takes `x : Elem GaussianRing (u ^ 2)` with
`x * ringStar x = u²`, and `exists_base_of_edges_and_norm` assumes norm `u²`.
The paper needs:

- group order `m` (not a square) with scalar `4m` or `2m`;
- integrality at primes above 2 that comes from the dyadic step, not from an
  odd norm (upstream treats every maximal ideal off `p | u` by "norm is a unit");
- for (a), the coefficient ring `ℤ[ζ_{2^b}]` and `ℤ[ζ_{2^b}, ρ_p]` instead of
  `GaussianRing` and `B u`. Upstream's `rootRing` always adjoins `Complex.I`;
  `etaOf s = I * ∏ ρ_q` has order `4 ∏ q`.

`CyclotomicLocalBase` (DVR of `ℤ[η]` at `p ∤ ord η`), `RamifiedLocal`,
`LocalComparison*`, `Kronecker.finite_adjoin_root_of_unity`, `ResidueTorsion`,
`AlternatingProducts`, `AlternatingField`, `exists_unit_of_edges` and
`exists_unit_of_factor_units` are generic and can be reused as they are.

## 3. Scope table

Difficulty: S under 100 lines, M 100–500, L over 500 or new theory.

| # | statement | paper location | difficulty | in/out | upstream reuse |
|---|---|---|---|---|---|
| 1 | `IsPerfectSeq`, `ExistsCirculantBH`, bridge `existsCirculantBH_iff` | §1.1 definition; "equivalently" | M | in | pattern of `MatrixBridge` (real case); `rowCirculant` |
| 2 | witnesses at `m = 1`: `(1,i)`, `(1,1,1,-1)` | Remarks after §3.1, §3.2 | S | in | none |
| 3 | row ⇒ group ring `h h* = n` in `Elem ℤ[ζ] n`; dyadic split `C_n = C_{2^a} × C_m`; `A_S`, `B_S`, coefficients in `(π)` for `S ≠ ∅` | §2 preliminaries, §3.1, §3.2 | M | in | `weightedProjection`, `evaluate`, `coefficientMap`, `PrimeComponents.crt` pattern |
| 4 | `lem:openai` (local) | §2 | — | in, reused | `local_character_comparison`, `actual_local_character_association` unchanged |
| 5 | alternating product of odd characters for group `m`, scalar `c·m`, `gcd(c,m)=1`: integral at `p ∣ m` and a unit with residue 1 there | §3.1 Step 3, §3.2 proof | M–L (bulk) | in | adapt `PrimeComponents`, `PrimeCharacterEvaluations`, `AlternatingLocalization` §ActualAlternatingProduct, `CyclotomicAwayLocal` |
| 6 | `lem:kron`, `lem:torsion` | §2 | S | in, reused | `finite_adjoin_root_of_unity`, `exists_prime_power_of_residue_one` |
| 7 | dyadic DVR: `ℤ[ζ_{2^b}, ρ_p]` localized at a prime above 2 is a DVR with maximal ideal `(1 - ζ_{2^b})`; for `b = 2` this is `(1+i)` | §3.1 "fix a dyadic place, v(λ)=1"; §3.2 "unramified at 2" | L | in | `CyclotomicLocalBase` (with `p = 2`, `L` odd), `RamifiedLocal` (with `p = 2`), `LocalDVR` |
| 8 | `ringE`, `mem_ringE_iff` | §3.2 definition of `E` | S–M | in | `coefficientMap`, `scalar` |
| 9 | `local_lemma` (`lem:local`) | §3.2 | M–L | in | none (new) |
| 10 | `principal_not_mem_ringE` | §3.2 after `lem:local` | S | in | none |
| 11 | assembly (b): `Q_k = 1`; evaluation at the 4 fourth roots is injective on `K[C_4]`; `U_∅ ∈ Eˣ`, contradiction | §3.2 proof | M | in | `exists_unit_of_factor_units`, `units_eq_one_of_residue_one_of_odd` pattern |
| 12 | `butson_step_one`, `butson_step_two` | §3.1 Steps 1–2 | S–M | in | none (new) |
| 13 | generalize items 5 and 7 from `ℤ[i]` to `ℤ[ζ_{2^b}]` (`rootRing` with `ζ_{2^b}`, its star structure, its `Order η` presentation) | §3.1 | M | in (for (a)) | adapt `CyclotomicRings`, `CyclotomicAwayLocal` |
| 14 | assembly (a) | §3.1 Steps 3–4 | M | in | as 11 |
| 15 | Theorems 1, 3, 4, 5; field descent; coset tools | §§4–8 | — | out | — |
| 16 | arithmetic certificates (§10) | Remark `rem:911`, §8 | S each | optional | none |

## 4. Effort estimate

Calibration: the previous formalization (subpower doublings, 2026-12-04) was
about 2000 lines, ten pinned items, seven CI runs and about 38 CI minutes.
Upstream's real case is 9496 lines.

**(b) first, alone:** about **120–165 new declarations, 3000–4500 lines**.
Breakdown: items 1–3 about 25; item 5 about 50–70 (mechanical but index-heavy:
it re-instantiates about 1200–1800 lines of upstream for `(m, 4m)`); item 7
about 15–30; items 8–10 about 20–25; item 11 about 10–15. (b) can keep
upstream's `GaussianRing`, `B u = ℤ[i, ρ_p]`, `CyclotomicAwayLocal` and
`B_root_of_unity` unchanged, because its coefficient ring is `ℤ[i]`. Expect
15–30 CI runs.

**(a) after (b):** about **+45–70 declarations, +1000–1500 lines**: item 13
about 25–40 (replace `I` by `ζ_{2^b}` throughout the ring layer), item 12 about
10, the `C_2` split and item 14 about 15–20. **(a) alone from scratch** costs
about as much as (b) alone. The 2-adic algebra is easier, but the ring layer
must be generalized first.

**Hardest step:** item 7, the dyadic DVR. Upstream never builds one. Planned
route, which needs no linear-disjointness argument:
1. Let `A₂` be the localization of `ℤ[ρ_p : p ∣ m]` (no `i`) at the contraction of
   a maximal ideal `𝔪` of `B` above 2. `CyclotomicLocalBase.isDiscreteValuationRing`
   and `maximalIdeal_eq_span` with `p = 2`, `L = ∏ p` odd make it a DVR with
   maximal ideal `(2)`.
2. Upstream `RamifiedLocal` with `p = 2`, `k = b - 1` makes
   `A₂[x]/Φ_{2^b}` a DVR with uniformizer `root - 1` and `2 = unit · (root-1)^{2^{b-1}}`
   (`exists_unit_mul_uniformizer_pow`).
3. The map `root ↦ ζ_{2^b}` into `B_𝔪` (as upstream's `comparisonToLocal`) is
   surjective. Its image `A₂[ζ]` contains `B`, and it is local as a quotient of
   a local ring, so it contains the inverses of `B ∖ 𝔪`. So the maximal ideal
   of `B_𝔪` is `(ζ_{2^b} - 1)`, and `B_𝔪` is a DVR by
   `LocalDVR.isDiscreteValuationRing_of_maximalIdeal_eq_span`.

The second-largest cost is item 5. It is bulk, not depth.

**Conditional fallback.** If item 7 stalls (stall rule: three consecutive
failures), ship the assembly with item 7 as an explicit hypothesis ("the
localization at 2 is unramified over `ℤ_2[ζ_{2^b}]`"). The release text must
then name that hypothesis.

## 5. Recommended order

1. Cold statement-fidelity audit of `CBH/Statements.lean`, then the first CI
   run (statements only).
2. Milestone 3, the easiest new lemmas, all over an abstract DVR with no global
   rings: `butson_step_two`, `butson_step_one`, `mem_ringE_iff`,
   `principal_not_mem_ringE`, then `local_lemma`. Decide here whether to go on.
3. Items 1–2 (bridge, witnesses), then item 3.
4. Item 5 for `(m, c·m)` over `ℤ[i]`, then item 7 for `b = 2`, then item 11:
   **Theorem 2(b)**.
5. Item 13, generalizing to `ζ_{2^b}`, then item 14: **Theorem 2(a)**.
   Alternative: write items 5 and 7 generically in `b` from the start. That
   avoids a second pass, but delays the first complete theorem.

## 6. Project layout and the vendoring choice

- `lean-toolchain`: `leanprover/lean4:v4.34.1`, byte-identical to upstream's.
- `lakefile.lean`: requires only Mathlib at `d13f23b7…`, which is what upstream
  pins. Two libraries: `OAI` (vendored) and `CBH` (new, default target).
- `lake-manifest.json`: generated from upstream's manifest by a script. It
  contains Mathlib and Mathlib's own dependencies, and I checked that their
  revisions equal those in Mathlib's own manifest at the tag. If Lake rejects
  it on the first run, regenerate it with `lake update` and commit the result.
- `OAI/LinearAlgebra/CirculantHadamard{.lean,/*.lean}`: the 69 upstream files,
  unmodified. Each git blob hash equals upstream's (checked).
  `NOTICE` and `LICENSES/Apache-2.0-openai-math.txt` (upstream's license file,
  byte-identical).

**Why vendor rather than `require` openai/math.** Upstream's `lean/lakefile.lean`
requires about 25 large unrelated packages, among them PrimeNumberTheoremAnd,
carleson, ClassFieldTheory, sphere-eversion, gromov, iut and doc-gen4. Its
`run_cmd` clones eleven of them and applies `patches/*-lean4341.patch` while
Lake elaborates the configuration. A `require` would clone and patch all of
them on every cold CI run and pin all of them in our manifest. The 68 Circulant
Hadamard files import only Mathlib (`Model.lean` imports all of `Mathlib`) and
each other, so vendoring is complete and costs nothing at build time. It also
fixes the code we build on even if upstream rewrites history.

The Mathlib cache: `d13f23b7` is not on Mathlib `master`, but it is the release
tag `v4.34.1`. The cache for release tags is normally published. This is
expected but unconfirmed until the first CI run.

## 7. Pinned statements: degenerate tests (checked by hand)

| statement | test | result |
|---|---|---|
| Thm 2(a), both forms | `m = 1`, `b ≥ 2` | false: `(1, i)` is perfect (autocorrelation at shift 1 is `-i + i = 0`). `hm : 1 < m` is needed; recorded as `perfect_length_two`. |
| | `m = 0` | false: `n = 0`, and the empty matrix satisfies `ExistsCirculantBH 0 q`. Excluded by `hm`. |
| | `m = 2`, `b = 2` | false: `(1,1,1,-1)` is perfect with `q = 4`. `hodd` is needed. |
| | `b = 1` (`q = 2`) | true (real case, order `2m ≡ 2 mod 4`, Turyn), but not covered by this proof, because Step 1 needs `e₀ = 2^(b-1)` even. `hb` is a restriction of the method, not of the truth. |
| | `b = 0` (`q = 1`) | true (an all-ones row is not perfect for `n ≥ 2`); excluded. |
| Thm 2(b), both forms | `m = 1` | false: `(1,1,1,-1)`; recorded as `perfect_length_four`. |
| | `m = 0`; `m = 2` | false (empty matrix; length 8 exists). `hm`, `hodd` needed. |
| `existsCirculantBH_iff` | `q = 0` | both sides true (`H = √n·I`; `x = 0`, since `0^0 = 1`). The hypothesis `0 < q` is not needed for truth but is kept for the entrywise proof. |
| | `n = 0` | both sides true (empty). |
| `local_lemma` | residue characteristic not 2 | impossible under the hypotheses: `(1+ι)² = 2ι ∈ 𝔪`. |
| | `1 + ι = 0` | impossible: `hmax` would make the maximal ideal `⊥`, but a DVR is not a field. |
| `principal_not_mem_ringE` | `A(1) = 0` | without `ht0` the statement is **false**: `augNormalized A = 0 ∈ E`. Hence `ht0`. |
| `butson_step_one` | `e = 0` | hypotheses inconsistent: `2` would be a unit while `A(1)B(1) = 2c ∈ 𝔪`. `he : 1 ≤ e` keeps the paper's range (`e = 2^(b-2)`). |
| `butson_step_two` | `e = 0` | true (`2a₁` is a unit, the right side is in `𝔪`). |
| `mem_ringE_iff` | `1 + ι = 0` | true: `0⁻¹ = 0`, both sides equal `R`. |

## 8. Non-vacuity notes for the conditional statements

`theorem`s 2(a)/(b) take only numeric hypotheses (`m = 3`, `b = 2` satisfy them).
For the abstract dyadic lemmas, all instances are built from Mathlib's `ℤ_[2]`
(`PadicInt.maximalIdeal_eq_span_p`, the `IsDiscreteValuationRing ℤ_[p]` and
`CharZero ℤ_[p]` instances; supply `Fact (Nat.Prime 2)` as `⟨Nat.prime_two⟩`)
and upstream `RamifiedLocal`:

- `local_lemma`, `mem_ringE_iff`: `O = RamifiedLocal.Extension ℤ_[2] 2 1 = ℤ_[2][x]/Φ₄`
  (DVR by `RamifiedLocal.isDomain`, `isLocalRing`, `isDiscreteValuationRing`),
  with `ι = AdjoinRoot.root _` (`ι² = -1` from `Φ₄ = 1 + X²`, via
  `Polynomial.cyclotomic_prime_pow_eq_geom_sum`). `hmax` follows from
  `RamifiedLocal.maximalIdeal_eq_span`, because `1 + ι = (ι - 1)·(-ι)`. Take
  `A = (1+ι)²·Z`, `B = (1+ι)²·Z³`, `c = 1`. Then `A * B = (1+ι)⁴` and `U = Z`.
- `principal_not_mem_ringE`: the same `O`, `A = 1 + Z + Z² - Z³` (the row
  `(1,1,1,-1)`). The coefficients are units, `A(1) = 2 = -ι(1+ι)² ≠ 0`. This is
  the paper's remark at `m = 1`.
- `butson_step_one`: `O = RamifiedLocal.Extension ℤ_[2] 2 (b-1)`,
  `lam = RamifiedLocal.uniformizer _ 2 (b-1)`, `e = 2^(b-2)`, and `w` from
  `RamifiedLocal.exists_unit_mul_uniformizer_pow` (`2 = u·lam^{(2-1)·2^{b-1}}`).
  Take `A = lam^e·Z`, `B = lam^e·w·Z`, `c = 1`.
- `butson_step_two`: the same `O`, with `A = 1 + ζ^{2^{b-2}}·Z` (the row `(1, i)`).
- `openai_lemma_3_1`: `A = ℤ_[p]`, `F = p^(e+1)`, `K = 1`, `b = 1`.

Write these as Lean `example`s at milestone 5. Only the existence of each
instance is claimed here; none has been compiled.

## 9. Mismatches and gaps found (paper vs. upstream, and inside the paper)

**Status, 6 December 2026.** The paper's version 0.1.0 candidate (commit `44b8a9f` of `jeff-kline/circulant-butson-hadamard-few-odd-primes`) resolves items 1, 3 and 4 below:
- **Item 1:** Step 3 of the proof of 2(a) now shows $Q\equiv1$ at every prime above 2, so the order of $Q$ is also a power of 2.
- **Item 3:** §3.1 now says why $K$ is unramified over $\mathbb{Q}(\zeta)$ at 2.
- **Item 4:** the proof of 2(b) gives the residue-field reason for the principal values.

The items are kept below as written, for the record. Items 2, 5 and 6 need no change.

1. **Gap in the written proof of 2(a), Step 3.** The text says "Q is a root of
   unity whose order is a power of each `p ∈ I`; since `m > 1`, `Q = 1`." When
   `m = p^e` is a prime power, `I = {p}`, and this only gives order `p^a`. The
   missing input is available: Steps 1–2 give `U_S(-1) ≡ 1 (mod λ)` for every
   `S`, including `S = ∅`, where `v(2c_∅) = e₀/2 ≥ 1`. So `Q` has residue 1 at
   the dyadic place, its order is also a power of 2, and `Q = 1`. The proof of
   2(b) says this correctly ("a power of 2 and of every `p ∈ I`"). Upstream does
   the same with `units_eq_one_of_residue_one_of_odd`. Suggested one-line fix
   for §3.1: "Moreover `Q ≡ 1` at every dyadic prime (Steps 1–2), so its order
   is also a power of 2."
2. **"We use the odd-prime comparison of [openai] without change"** (§1.4) is
   right mathematically. In Lean, only the local theorem carries over unchanged;
   the global wrappers are specialized to `(u², u², ℤ[i])` (§2).
3. **Dyadic uniformizer in §3.1.** "Fix a dyadic place of K, with `v(λ) = 1`"
   uses the fact that `ℚ(ζ_{2^b}, ζ_p)/ℚ(ζ_{2^b})` is unramified at 2. §3.2 states
   the analogous fact; §3.1 does not. The formalization must prove it (item 7).
4. **Principal residue in the proof of 2(b).** The principal values
   `F_{k,∅}/F_{0,∅}` are units of residue 1 because they lie in `ℚ(i)`, whose
   residue field at `(1+i)` is `F₂`. The paper does not give this reason; the
   formal proof needs it.
5. **Paper `lem:openai` against upstream** (§2): the paper version is a special
   case (odd `p`, number-field localization). No conflict.
6. Upstream's 2-adic argument (odd norms, residue sums) is a different proof
   from the paper's `E`-ring argument. The paper does not claim otherwise.

## 10. Arithmetic certificates

The kernel evaluates `Nat.pow`, `Nat.mod` and `Nat.div` on literals with GMP
(checked in `src/kernel/type_checker.cpp` at Lean `v4.34.1`). The exponent must
fit in 32 bits, and results are capped at `LEAN_NAT_MAX_SIZE`, 128 MB by
default. So `decide` should reach the following without `native_decide`. This
is unconfirmed until CI; the fallback is `norm_num`. I recomputed every value
below with Python (venv), and all agree with the paper:

| certificate | Lean form | size |
|---|---|---|
| Wieferich residue, `r = 911`: 183 | `(318917 ^ 910 - 1) / 911 ^ 2 % 911 = 183` | about 5000 digits |
| Wieferich residue, `r = 318917`: 242589 | `(911 ^ 318916 - 1) / 318917 ^ 2 % 318917 = 242589` | `911^318916` has about 3.19·10⁶ bits (about 400 KB): under the cap |
| `318917 ≡ 1 (mod 4)` | `318917 % 4 = 1` | trivial |
| the open length | `8 * 911 ^ 2 * 318917 ^ 2 = 675277191693534152` | trivial |
| `2` moved at `3511` | `2 ^ 3510 % 3511 ^ 2 = 1` | trivial |
| descent at 7 (Prop. `prop:176400`, Thm 5 row 4) | `2^3 % 49 = 8`, `3^6 % 49 = 43`, `5^6 % 49 = 43`, `11^3 % 49 = 8` | trivial |
| pair congruences in the 22-row table | `3^10 % 121 = 1`, `11^70 % 71^2 = 1`, `19^42 % 43^2 = 1` | trivial |
| capacity inequalities | `¬ (6 * (2/3) * (10/11) * (1/2) ≤ (48/49 : ℚ))`, `¬ (6 * (8/15) * (1/2) ≤ (48/49 : ℚ))` | `norm_num` |
| exact orders | `orderOf (a : ZMod N) = d` via Mathlib `orderOf_eq_of_pow_and_pow_div_prime` (name checked); each `a ^ (d/q) ≠ 1` by `decide` | S per order; the prime-divisor hypothesis needs a hand factorization of `d` |

**The 22-row table of Theorem 5 is not cheap.** The enumeration runs over all
odd powerful `m ≤ 1.25·10⁶`, which needs factorization in the kernel: infeasible
for `decide`, possible with `native_decide`, or with a structured certificate
(M). One route: a literal list of the 72 odd primes up to 372, a `decide` screen
of the 2553 pairs `q < p` with `p ≥ 11` for `q^(p-1) ≡ 1 (mod p²)`, then a combinatorial
enumeration. My Python run finds 14 such pairs, and the enumeration reproduces
exactly the paper's 22 values. The table is meaningful only together with
Theorem 4, which is out of scope. Recommendation: certify the per-row
arithmetic facts, and leave the enumeration to the release's `make verify`.
The "no Wieferich prime of the special form below 10⁷" claim is out of scope.

## 11. Names checked against pinned sources

Upstream (read at `fd4aeeb`): `CyclicRing.{Elem, scalar, ringStar, augmentation,
coefficientMap}`, `rowCirculant`, `LocalComparison.{OrderPCompared,
local_character_comparison}`, `RamifiedLocal.{Extension, uniformizer,
isDomain, isLocalRing, isDiscreteValuationRing, maximalIdeal_eq_span,
exists_unit_mul_uniformizer_pow}`, `LocalDVR.isDiscreteValuationRing_of_maximalIdeal_eq_span`
(cited in `RamifiedLocal`), `CyclotomicLocalBase.{isDiscreteValuationRing, maximalIdeal_eq_span}`,
and the declarations quoted in §1. The use of `.coeff` on `Elem` follows upstream.

Mathlib (read at `d13f23b7`): `Matrix.conjTranspose`
(`LinearAlgebra/Matrix/ConjTranspose.lean`), `Subring.closure`
(`Algebra/Ring/Subring/Basic.lean`), `FractionRing` and its `Field` instance
(`RingTheory/Localization/FractionRing.lean`), `PadicInt.maximalIdeal_eq_span_p`
and the `ℤ_[p]` DVR/`CharZero` instances, `Polynomial.cyclotomic_prime_pow_eq_geom_sum`,
`orderOf_eq_of_pow_and_pow_div_prime`. `IsLocalRing.maximalIdeal`,
`IsDiscreteValuationRing`, `Ideal.span`, `AddMonoidAlgebra.single`,
`Complex.I` and the `star` on `ℂ` are used in the same way in the upstream files,
which compile at this pin.

Not checked by a compiler: everything. `Fin` addition and subtraction come
from Lean core, as in upstream's `IsCirculant`; the `![…]` vector notation is
Mathlib's.
