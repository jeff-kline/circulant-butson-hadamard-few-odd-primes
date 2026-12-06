import Mathlib
import OAI.LinearAlgebra.CirculantHadamard.Basic
import OAI.LinearAlgebra.CirculantHadamard.CoefficientEvaluation
import OAI.LinearAlgebra.CirculantHadamard.LocalComparison

/-!
# Pinned statements: Theorem 2 of the paper (`th:small2`)

Milestone 3. Proved: the §3.2 dyadic lemmas (`mem_ringE_iff`, `local_lemma`,
`principal_not_mem_ringE`), the §3.1 steps (`butson_step_one`, `butson_step_two`),
the `m = 1` witnesses, the bridge `existsCirculantBH_iff`, and the wrapper
`openai_lemma_3_1`, which applies the upstream theorem unchanged. The four main
theorems still use `sorry` on purpose (see `SCOPE.md`, status).

Paper: "Circulant Butson Hadamard matrices BH(n,4) with few odd prime factors"
(same release), Section 3.

* Theorem 2(a): for odd `m > 1` and `b ≥ 2` there is no circulant `BH(2m, 2^b)`.
* Theorem 2(b): for odd `m > 1` there is no perfect quaternary sequence of
  length `4m`.
* Lemma `lem:local` and the principal-character step of §3.2, stated over an
  abstract discrete valuation ring, as are Steps 1 and 2 of the proof of 2(a).
* Lemma `lem:openai` (OpenAI Lemma 3.1), quoted from upstream.

Conventions. Group rings are upstream's `Elem R n = AddMonoidAlgebra R (ZMod n)`,
with `scalar`, `augmentation` (evaluation at the trivial character) and
`coefficientMap` from `OAI.CirculantHadamard.CyclicRing`. Sequences are indexed
by `Fin n`, whose addition and subtraction are taken modulo `n`, as in upstream's
`rowCirculant`.
-/

namespace CBH

open OAI.CirculantHadamard
open OAI.CirculantHadamard.CyclicRing

/-! ## Helpers: explicit coordinates in `R[C_2]` and `R[C_4]`

These lemmas are not part of the pinned statements. They write an element of
`Elem R 4` as `a₀ + a₁Z + a₂Z² + a₃Z³` (and of `Elem R 2` as `a₀ + a₁Z`), so that
products and the coefficient equations of a norm relation become explicit. -/

section Helpers

variable {R : Type*} [CommRing R]

/-- `scalar` as a ring homomorphism. -/
noncomputable def scH (R : Type*) [CommRing R] (n : ℕ) : R →+* Elem R n :=
  AddMonoidAlgebra.singleZeroRingHom

theorem scalar_eq_scH (n : ℕ) (r : R) : scalar n r = scH R n r := rfl

theorem scalar_one' (n : ℕ) : scalar n (1 : R) = 1 :=
  AddMonoidAlgebra.one_def.symm

theorem scalar_mul_scalar (n : ℕ) (a b : R) : scalar n a * scalar n b = scalar n (a * b) := by
  simp [scalar, AddMonoidAlgebra.single_mul_single]

theorem coeff_scalar_mul (n : ℕ) (r : R) (f : Elem R n) (a : ZMod n) :
    (scalar n r * f).coeff a = r * f.coeff a := by
  simp [scalar]

theorem augmentation_single (n : ℕ) (a : ZMod n) (r : R) :
    augmentation n (AddMonoidAlgebra.single a r) = r := by
  change AddMonoidAlgebra.liftNC (RingHom.id R).toAddMonoidHom
    (1 : Multiplicative (ZMod n) →* R) (AddMonoidAlgebra.single a r) = r
  simp

theorem coeff_coefficientMap {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ)
    (f : Elem R n) (a : ZMod n) : (coefficientMap φ n f).coeff a = φ (f.coeff a) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single b r =>
    rw [coefficientMap_single]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> simp

/-! ### `R[C_4]` -/

theorem zmod4_cases (k : ZMod 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  revert k; decide

/-- `a₀ + a₁Z + a₂Z² + a₃Z³`. -/
noncomputable def mk4 (a0 a1 a2 a3 : R) : Elem R 4 :=
  AddMonoidAlgebra.single 0 a0 + AddMonoidAlgebra.single 1 a1 +
    AddMonoidAlgebra.single 2 a2 + AddMonoidAlgebra.single 3 a3

theorem mk4_coeff (a0 a1 a2 a3 : R) :
    (mk4 a0 a1 a2 a3).coeff 0 = a0 ∧ (mk4 a0 a1 a2 a3).coeff 1 = a1 ∧
      (mk4 a0 a1 a2 a3).coeff 2 = a2 ∧ (mk4 a0 a1 a2 a3).coeff 3 = a3 := by
  simp +decide [mk4, Finsupp.single_apply]

theorem eq_mk4 (f : Elem R 4) : f = mk4 (f.coeff 0) (f.coeff 1) (f.coeff 2) (f.coeff 3) := by
  apply AddMonoidAlgebra.coeff_injective
  ext k
  rcases zmod4_cases k with rfl | rfl | rfl | rfl
  · exact (mk4_coeff _ _ _ _).1.symm
  · exact (mk4_coeff _ _ _ _).2.1.symm
  · exact (mk4_coeff _ _ _ _).2.2.1.symm
  · exact (mk4_coeff _ _ _ _).2.2.2.symm

theorem mk4_inj {a0 a1 a2 a3 b0 b1 b2 b3 : R}
    (h : mk4 a0 a1 a2 a3 = mk4 b0 b1 b2 b3) : a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by
  obtain ⟨e0, e1, e2, e3⟩ := mk4_coeff a0 a1 a2 a3
  obtain ⟨f0, f1, f2, f3⟩ := mk4_coeff b0 b1 b2 b3
  rw [h] at e0 e1 e2 e3
  exact ⟨e0.symm.trans f0, e1.symm.trans f1, e2.symm.trans f2, e3.symm.trans f3⟩

theorem gen4_sq : (AddMonoidAlgebra.single (1 : ZMod 4) (1 : R)) ^ 2 =
    AddMonoidAlgebra.single 2 1 := by
  rw [pow_two, AddMonoidAlgebra.single_mul_single, mul_one,
    show (1 : ZMod 4) + 1 = 2 by decide]

theorem gen4_cube : (AddMonoidAlgebra.single (1 : ZMod 4) (1 : R)) ^ 3 =
    AddMonoidAlgebra.single 3 1 := by
  rw [pow_succ, gen4_sq, AddMonoidAlgebra.single_mul_single, mul_one,
    show (2 : ZMod 4) + 1 = 3 by decide]

theorem gen4_pow_four : (AddMonoidAlgebra.single (1 : ZMod 4) (1 : R)) ^ 4 = 1 := by
  rw [pow_succ, gen4_cube, AddMonoidAlgebra.single_mul_single, mul_one,
    show (3 : ZMod 4) + 1 = 0 by decide, ← AddMonoidAlgebra.one_def]

theorem mk4_poly (a0 a1 a2 a3 : R) :
    mk4 a0 a1 a2 a3 = scalar 4 a0 + scalar 4 a1 * AddMonoidAlgebra.single (1 : ZMod 4) (1 : R) +
      scalar 4 a2 * (AddMonoidAlgebra.single (1 : ZMod 4) (1 : R)) ^ 2 +
      scalar 4 a3 * (AddMonoidAlgebra.single (1 : ZMod 4) (1 : R)) ^ 3 := by
  rw [gen4_sq, gen4_cube]
  simp only [mk4, scalar, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

theorem scalar_eq_mk4 (r : R) : scalar 4 r = mk4 r 0 0 0 := by
  simp [scalar, mk4]

theorem augmentation_mk4 (a0 a1 a2 a3 : R) :
    augmentation 4 (mk4 a0 a1 a2 a3) = a0 + a1 + a2 + a3 := by
  simp only [mk4, map_add, augmentation_single]

theorem mk4_mul (a0 a1 a2 a3 b0 b1 b2 b3 : R) :
    mk4 a0 a1 a2 a3 * mk4 b0 b1 b2 b3 =
      mk4 (a0 * b0 + a1 * b3 + a2 * b2 + a3 * b1) (a0 * b1 + a1 * b0 + a2 * b3 + a3 * b2)
        (a0 * b2 + a1 * b1 + a2 * b0 + a3 * b3) (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) := by
  have h4 := gen4_pow_four (R := R)
  simp only [mk4_poly, scalar_eq_scH, map_add, map_mul]
  set Z := AddMonoidAlgebra.single (1 : ZMod 4) (1 : R)
  linear_combination (scH R 4 a1 * scH R 4 b3 + scH R 4 a2 * scH R 4 b2 +
    scH R 4 a3 * scH R 4 b1 + (scH R 4 a2 * scH R 4 b3 + scH R 4 a3 * scH R 4 b2) * Z +
    scH R 4 a3 * scH R 4 b3 * Z ^ 2) * h4

/-! ### `R[C_2]` -/

theorem zmod2_cases (k : ZMod 2) : k = 0 ∨ k = 1 := by
  revert k; decide

/-- `a₀ + a₁Z`. -/
noncomputable def mk2 (a0 a1 : R) : Elem R 2 :=
  AddMonoidAlgebra.single 0 a0 + AddMonoidAlgebra.single 1 a1

theorem mk2_coeff (a0 a1 : R) : (mk2 a0 a1).coeff 0 = a0 ∧ (mk2 a0 a1).coeff 1 = a1 := by
  simp +decide [mk2, Finsupp.single_apply]

theorem eq_mk2 (f : Elem R 2) : f = mk2 (f.coeff 0) (f.coeff 1) := by
  apply AddMonoidAlgebra.coeff_injective
  ext k
  rcases zmod2_cases k with rfl | rfl
  · exact (mk2_coeff _ _).1.symm
  · exact (mk2_coeff _ _).2.symm

theorem mk2_inj {a0 a1 b0 b1 : R} (h : mk2 a0 a1 = mk2 b0 b1) : a0 = b0 ∧ a1 = b1 := by
  obtain ⟨e0, e1⟩ := mk2_coeff a0 a1
  obtain ⟨f0, f1⟩ := mk2_coeff b0 b1
  rw [h] at e0 e1
  exact ⟨e0.symm.trans f0, e1.symm.trans f1⟩

theorem gen2_sq : (AddMonoidAlgebra.single (1 : ZMod 2) (1 : R)) ^ 2 = 1 := by
  rw [pow_two, AddMonoidAlgebra.single_mul_single, mul_one,
    show (1 : ZMod 2) + 1 = 0 by decide, ← AddMonoidAlgebra.one_def]

theorem mk2_poly (a0 a1 : R) :
    mk2 a0 a1 = scalar 2 a0 + scalar 2 a1 * AddMonoidAlgebra.single (1 : ZMod 2) (1 : R) := by
  simp only [mk2, scalar, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

theorem scalar_eq_mk2 (r : R) : scalar 2 r = mk2 r 0 := by
  simp [scalar, mk2]

theorem augmentation_mk2 (a0 a1 : R) : augmentation 2 (mk2 a0 a1) = a0 + a1 := by
  simp only [mk2, map_add, augmentation_single]

theorem mk2_mul (a0 a1 b0 b1 : R) :
    mk2 a0 a1 * mk2 b0 b1 = mk2 (a0 * b0 + a1 * b1) (a0 * b1 + a1 * b0) := by
  have h2 := gen2_sq (R := R)
  simp only [mk2_poly, scalar_eq_scH, map_add, map_mul]
  linear_combination (scH R 2 a1 * scH R 2 b1) * h2

end Helpers

/-! ## Helpers: divisibility in a local domain with a prime uniformizer -/

section Divisibility

variable {O : Type*} [CommRing O] [IsDomain O]

theorem dvd_of_dvd_unit_mul {u x y : O} (hu : IsUnit u) (h : x ∣ u * y) : x ∣ y := by
  obtain ⟨v, rfl⟩ := hu
  have h' := Dvd.dvd.mul_left h (↑v⁻¹ : O)
  rwa [← mul_assoc, Units.inv_mul, one_mul] at h'

theorem mul_unit_dvd_of_dvd {u x y : O} (hu : IsUnit u) (h : x ∣ y) : x * u ∣ y := by
  obtain ⟨v, rfl⟩ := hu
  obtain ⟨k, rfl⟩ := h
  exact ⟨↑v⁻¹ * k, by linear_combination (-(x * k)) * Units.mul_inv v⟩

/-- Lemma `lem:local`, the case where `A(1)/π` is a unit. -/
theorem core_unit (ϖ : O) (c : Oˣ) {α0 α1 α2 α3 β0 β1 β2 β3 : O} (hu : IsUnit α0)
    (h0 : α0 * β0 = ϖ ^ 2 * c) (h1 : ϖ ^ 4 ∣ α0 * β1 + α1 * β0)
    (h2 : ϖ ^ 2 ∣ α0 * β2 + α1 * β1 + α2 * β0)
    (h3 : ϖ ^ 2 ∣ α0 * β3 + α1 * β2 + α2 * β1 + α3 * β0) :
    (α0 ∣ α1 ∧ α0 ∣ ϖ * α2 ∧ α0 ∣ ϖ * α3) ∧ (β0 ∣ β1 ∧ β0 ∣ ϖ * β2 ∧ β0 ∣ ϖ * β3) := by
  have hβ0 : ϖ ^ 2 ∣ β0 := dvd_of_dvd_unit_mul hu ⟨(c : O), h0⟩
  have hβ0' : β0 ∣ ϖ ^ 2 := by
    obtain ⟨u, rfl⟩ := hu
    exact ⟨↑u * ↑c⁻¹, by linear_combination (-(↑c⁻¹ : O)) * h0 - ϖ ^ 2 * Units.mul_inv c⟩
  have hβ1 : ϖ ^ 2 ∣ β1 := by
    apply dvd_of_dvd_unit_mul hu
    have t1 : ϖ ^ 2 ∣ α0 * β1 + α1 * β0 :=
      dvd_trans (pow_dvd_pow ϖ (by norm_num : 2 ≤ 4)) h1
    exact (dvd_add_left (hβ0.mul_left α1)).mp t1
  have hβ2 : ϖ ^ 2 ∣ β2 := by
    apply dvd_of_dvd_unit_mul hu
    have t1 : ϖ ^ 2 ∣ α0 * β2 + α1 * β1 := (dvd_add_left (hβ0.mul_left α2)).mp h2
    exact (dvd_add_left (hβ1.mul_left α1)).mp t1
  have hβ3 : ϖ ^ 2 ∣ β3 := by
    apply dvd_of_dvd_unit_mul hu
    have t1 : ϖ ^ 2 ∣ α0 * β3 + α1 * β2 + α2 * β1 := (dvd_add_left (hβ0.mul_left α3)).mp h3
    have t2 : ϖ ^ 2 ∣ α0 * β3 + α1 * β2 := (dvd_add_left (hβ1.mul_left α2)).mp t1
    exact (dvd_add_left (hβ2.mul_left α1)).mp t2
  exact ⟨⟨hu.dvd, hu.dvd, hu.dvd⟩,
    ⟨dvd_trans hβ0' hβ1, dvd_trans hβ0' (hβ2.mul_left ϖ), dvd_trans hβ0' (hβ3.mul_left ϖ)⟩⟩

/-- Lemma `lem:local`, the case `v(A(1)) = v(B(1)) = 2`. -/
theorem core_mid (ϖ : O) (hϖ : ϖ ≠ 0) (hprime : ∀ x y : O, ϖ ∣ x * y → ϖ ∣ x ∨ ϖ ∣ y)
    {a b α0 α1 α2 α3 β0 β1 β2 β3 : O} (ha : IsUnit a) (hb : IsUnit b)
    (hα0 : α0 = ϖ * a) (hβ0 : β0 = ϖ * b)
    (h1 : ϖ ^ 4 ∣ α0 * β1 + α1 * β0) (h2 : ϖ ^ 2 ∣ α0 * β2 + α1 * β1 + α2 * β0) :
    (α0 ∣ α1 ∧ α0 ∣ ϖ * α2 ∧ α0 ∣ ϖ * α3) ∧ (β0 ∣ β1 ∧ β0 ∣ ϖ * β2 ∧ β0 ∣ ϖ * β3) := by
  subst hα0 hβ0
  have hab1 : ϖ ∣ a * β1 + b * α1 := by
    have e : ϖ * a * β1 + α1 * (ϖ * b) = ϖ * (a * β1 + b * α1) := by ring
    have h44 : ϖ * ϖ ∣ ϖ ^ 4 := ⟨ϖ ^ 2, by ring⟩
    have t : ϖ * ϖ ∣ ϖ * (a * β1 + b * α1) := by
      rw [← e]; exact dvd_trans h44 h1
    exact (mul_dvd_mul_iff_left hϖ).mp t
  have hab2 : ϖ ∣ α1 * β1 := by
    have t : ϖ ∣ ϖ * a * β2 + α1 * β1 + α2 * (ϖ * b) :=
      dvd_trans (dvd_pow_self ϖ two_ne_zero) h2
    have t2 : ϖ ∣ α2 * (ϖ * b) := ⟨α2 * b, by ring⟩
    have t1 : ϖ ∣ ϖ * a * β2 + α1 * β1 := (dvd_add_left t2).mp t
    have t3 : ϖ ∣ ϖ * a * β2 := ⟨a * β2, by ring⟩
    exact (dvd_add_right t3).mp t1
  have key : ϖ ∣ α1 ∧ ϖ ∣ β1 := by
    rcases hprime _ _ hab2 with h | h
    · exact ⟨h, dvd_of_dvd_unit_mul ha ((dvd_add_left (h.mul_left b)).mp hab1)⟩
    · exact ⟨dvd_of_dvd_unit_mul hb ((dvd_add_right (h.mul_left a)).mp hab1), h⟩
  exact ⟨⟨mul_unit_dvd_of_dvd ha key.1, mul_unit_dvd_of_dvd ha (dvd_mul_right ϖ α2),
      mul_unit_dvd_of_dvd ha (dvd_mul_right ϖ α3)⟩,
    ⟨mul_unit_dvd_of_dvd hb key.2, mul_unit_dvd_of_dvd hb (dvd_mul_right ϖ β2),
      mul_unit_dvd_of_dvd hb (dvd_mul_right ϖ β3)⟩⟩

/-- The valuation core of Lemma `lem:local`, stated for the `T`-coordinates
`α_j, β_j` of `A/π` and `B/π`, where `T = Z - 1`. -/
theorem dyadic_core (ϖ : O) (hϖ : ϖ ≠ 0) (hprime : ∀ x y : O, ϖ ∣ x * y → ϖ ∣ x ∨ ϖ ∣ y)
    (hunit : ∀ x : O, IsUnit x ∨ ϖ ∣ x) (c : Oˣ) {α0 α1 α2 α3 β0 β1 β2 β3 : O}
    (h0 : α0 * β0 = ϖ ^ 2 * c) (h1 : ϖ ^ 4 ∣ α0 * β1 + α1 * β0)
    (h2 : ϖ ^ 2 ∣ α0 * β2 + α1 * β1 + α2 * β0)
    (h3 : ϖ ^ 2 ∣ α0 * β3 + α1 * β2 + α2 * β1 + α3 * β0) :
    (α0 ∣ α1 ∧ α0 ∣ ϖ * α2 ∧ α0 ∣ ϖ * α3) ∧ (β0 ∣ β1 ∧ β0 ∣ ϖ * β2 ∧ β0 ∣ ϖ * β3) := by
  rcases hunit α0 with hα | ⟨a, ha⟩
  · exact core_unit ϖ c hα h0 h1 h2 h3
  · have h0' : a * β0 = ϖ * c :=
      mul_left_cancel₀ hϖ (by rw [ha] at h0; linear_combination h0)
    rcases hunit a with ⟨u, hu⟩ | ⟨a', ha'⟩
    · have hβ0 : β0 = ϖ * (↑u⁻¹ * c) := by
        rw [← hu] at h0'
        linear_combination (↑u⁻¹ : O) * h0' - β0 * Units.inv_mul u
      exact core_mid ϖ hϖ hprime ⟨u, hu⟩ ((Units.isUnit u⁻¹).mul (Units.isUnit c)) ha hβ0 h1 h2
    · have h0'' : a' * β0 = c :=
        mul_left_cancel₀ hϖ (by rw [ha'] at h0'; linear_combination h0')
      have hβu : IsUnit β0 := IsUnit.of_mul_eq_one (a' * ↑c⁻¹)
        (by linear_combination (↑c⁻¹ : O) * h0'' + Units.mul_inv c)
      have hs := core_unit (α0 := β0) (α1 := β1) (α2 := β2) (α3 := β3) (β0 := α0) (β1 := α1)
        (β2 := α2) (β3 := α3) ϖ c hβu (by linear_combination h0)
        (by rw [show β0 * α1 + β1 * α0 = α0 * β1 + α1 * β0 by ring]; exact h1)
        (by rw [show β0 * α2 + β1 * α1 + β2 * α0 = α0 * β2 + α1 * β1 + α2 * β0 by ring]; exact h2)
        (by
          rw [show β0 * α3 + β1 * α2 + β2 * α1 + β3 * α0 =
            α0 * β3 + α1 * β2 + α2 * β1 + α3 * β0 by ring]
          exact h3)
      exact ⟨hs.2, hs.1⟩

/-- In a DVR, a generator of the maximal ideal is nonzero. -/
theorem uniformizer_ne_zero [IsDiscreteValuationRing O] {ϖ : O}
    (hmax : IsLocalRing.maximalIdeal O = Ideal.span {ϖ}) : ϖ ≠ 0 := by
  intro h
  apply IsDiscreteValuationRing.not_a_field O
  rw [hmax, h, Ideal.span_singleton_eq_bot]

/-- The integral core of Theorem 2(a), Step 1, for one factor. -/
theorem step_one_core [IsDiscreteValuationRing O] (lam : O) (hlam : lam ≠ 0)
    (hirr : Irreducible lam) (e : ℕ) (w : Oˣ) (h2 : (2 : O) = lam ^ (2 * e) * (w : O))
    (c : Oˣ) {a0 a1 b0 b1 : O} (ha1 : lam ∣ a1) (hb1 : lam ∣ b1)
    (h0 : a0 * b0 + a1 * b1 = 2 * c) (h1 : a0 * b1 + a1 * b0 = 0) :
    lam ^ (e + 1) * (a0 + a1) ∣ 2 * a1 := by
  have key : 2 * (c : O) * a1 = -b1 * (a0 + a1) * (a0 + a1 - 2 * a1) := by
    linear_combination (-a1) * h0 + a0 * h1
  have ht0 : a0 + a1 ≠ 0 := by
    intro h
    have h2c : (2 : O) * c = 0 := by linear_combination (b0 + b1) * h - h0 - h1
    rw [h2] at h2c
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hlam) w.ne_zero) c.ne_zero h2c
  obtain ⟨τ, u, htu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ht0 hirr
  rw [htu] at key ⊢
  rcases le_total e τ with hle | hle
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    obtain ⟨b1', rfl⟩ := hb1
    refine ⟨-(↑c⁻¹ : O) * b1' * (↑u * lam ^ k - lam ^ e * ↑w * a1), ?_⟩
    linear_combination (↑c⁻¹ : O) * key - 2 * a1 * Units.mul_inv c +
      ((↑c⁻¹ : O) * b1' * lam * ↑u * lam ^ (e + k) * a1) * h2
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    obtain ⟨a1', rfl⟩ := ha1
    refine ⟨↑u⁻¹ * lam ^ k * ↑w * a1', ?_⟩
    linear_combination (lam * a1') * h2 -
      (lam ^ (2 * (τ + k)) * lam * ↑w * a1') * Units.inv_mul u

end Divisibility

/-! ## Sequences and circulant matrices -/

/-- A sequence `x₀, …, x_{n-1}` over the `q`-th roots of unity is *perfect* if
`∑ⱼ xⱼ · conj x_{j+t} = 0` for `1 ≤ t < n`, with indices mod `n` (paper §1.1;
`q = 4` is a perfect quaternary sequence). -/
def IsPerfectSeq (q : ℕ) {n : ℕ} (x : Fin n → ℂ) : Prop :=
  (∀ j, x j ^ q = 1) ∧
    ∀ t : Fin n, t.val ≠ 0 → ∑ j : Fin n, x j * star (x (j + t)) = 0

/-- A complex circulant matrix: `H i j = h (j - i)`, as upstream's `IsCirculant`
and `rowCirculant`, with complex entries. -/
def IsCirculantC {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ h : Fin n → ℂ, ∀ i j, H i j = h (j - i)

/-- A Butson Hadamard matrix `BH(n, q)`: every entry is a `q`-th root of unity and
`H Hᴴ = n I`. This is upstream's `IsSignHadamard` with `IsSign` replaced by
`· ^ q = 1` and the transpose by the conjugate transpose. -/
def IsButsonHadamard (q : ℕ) {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ i j, H i j ^ q = 1) ∧
    H * H.conjTranspose = (n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)

/-- A circulant `BH(n, q)` exists (compare upstream `ExistsRealCirculantHadamard`). -/
def ExistsCirculantBH (n q : ℕ) : Prop :=
  ∃ H : Matrix (Fin n) (Fin n) ℂ, IsCirculantC H ∧ IsButsonHadamard q H

/-- A root of unity has modulus one: `z · conj z = 1`. -/
theorem mul_star_of_pow_eq_one {z : ℂ} {q : ℕ} (h : z ^ q = 1) (hq : q ≠ 0) :
    z * star z = 1 := by
  have hn := Complex.norm_eq_one_of_pow_eq_one h hq
  change z * (starRingEnd ℂ) z = 1
  rw [Complex.mul_conj', hn]
  norm_num

/-- Bridge: a circulant `BH(n, q)` is the same as a perfect sequence over `μ_q`
(its first row). With `0 < q`, every entry has modulus one, so the diagonal of
`H Hᴴ` is `n` and the off-diagonal entries are the autocorrelations. When `q = 0`,
`z ^ 0 = 1` holds for every `z`, the junk value. Both sides are then true for
trivial reasons (`H = √n · I` and `x = 0`), but not by this argument, so the
hypothesis is kept. -/
theorem existsCirculantBH_iff (n q : ℕ) (hq : 0 < q) :
    ExistsCirculantBH n q ↔ ∃ x : Fin n → ℂ, IsPerfectSeq q x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · constructor
    · intro _
      exact ⟨Fin.elim0, fun j => Fin.elim0 j, fun t => Fin.elim0 t⟩
    · intro _
      refine ⟨0, ⟨0, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i, ?_⟩
      ext i j
      exact Fin.elim0 i
  haveI : NeZero n := ⟨hn.ne'⟩
  constructor
  · rintro ⟨H, ⟨h, hH⟩, hent, hprod⟩
    refine ⟨h, fun j => ?_, fun t ht => ?_⟩
    · have hj := hent 0 j
      rwa [hH, sub_zero] at hj
    · have ht0 : t ≠ 0 := by
        rintro rfl
        exact ht (by simp)
      have e := congrFun (congrFun hprod t) 0
      rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_ne ht0, smul_zero] at e
      refine (Fintype.sum_equiv (Equiv.addRight t) _ _ (fun k => ?_)).trans e
      simp only [Equiv.coe_addRight, Matrix.conjTranspose_apply, hH, sub_zero,
        add_sub_cancel_right]
  · rintro ⟨x, hx1, hx2⟩
    have hunit : ∀ j, x j * star (x j) = 1 := fun j => mul_star_of_pow_eq_one (hx1 j) hq.ne'
    obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin n) (Fin n) ℂ, ∀ i j, M i j = x (j - i) :=
      ⟨Matrix.of fun i j => x (j - i), fun _ _ => rfl⟩
    refine ⟨M, ⟨x, hM⟩, fun i j => by rw [hM]; exact hx1 _, ?_⟩
    ext i j
    have key : ∑ k, M i k * M.conjTranspose k j = ∑ l, x l * star (x (l + (i - j))) :=
      (Fintype.sum_equiv (Equiv.addRight i) _ _ (fun l => by
        simp only [Equiv.coe_addRight, Matrix.conjTranspose_apply, hM, add_sub_cancel_right,
          add_sub_assoc, sub_self, add_zero])).symm
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, key]
    split_ifs with hij
    · subst hij
      simp only [sub_self, add_zero, hunit, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, smul_eq_mul, mul_one]
    · rw [smul_zero]
      refine hx2 (i - j) (fun hv => hij (sub_eq_zero.mp (Fin.ext ?_)))
      rw [hv]
      simp

/-! ## Theorem 2 -/

/-- **Theorem 2(a)** (`th:small2`(a), §3.1): for odd `m > 1` and `b ≥ 2` there is
no circulant `BH(2m, 2^b)`. -/
theorem no_circulant_BH_two_mul_odd {m b : ℕ} (hm : 1 < m) (hodd : Odd m)
    (hb : 2 ≤ b) : ¬ ExistsCirculantBH (2 * m) (2 ^ b) := by
  sorry

/-- **Theorem 2(a)**, sequence form. -/
theorem no_perfect_seq_two_mul_odd {m b : ℕ} (hm : 1 < m) (hodd : Odd m)
    (hb : 2 ≤ b) (x : Fin (2 * m) → ℂ) : ¬ IsPerfectSeq (2 ^ b) x := by
  sorry

/-- **Theorem 2(b)** (`th:small2`(b), §3.2): for odd `m > 1` there is no circulant
`BH(4m, 4)`. -/
theorem no_circulant_BH4_four_mul_odd {m : ℕ} (hm : 1 < m) (hodd : Odd m) :
    ¬ ExistsCirculantBH (4 * m) 4 := by
  sorry

/-- **Theorem 2(b)**, sequence form: no perfect quaternary sequence of length
`4m` for odd `m > 1`. -/
theorem no_perfect_quaternary_four_mul_odd {m : ℕ} (hm : 1 < m) (hodd : Odd m)
    (x : Fin (4 * m) → ℂ) : ¬ IsPerfectSeq 4 x := by
  sorry

/-! ## The hypothesis `1 < m` is needed (degenerate case `m = 1`) -/

/-- At `m = 1`, part (a) fails: `(1, i)` is perfect over `μ_{2^b}` for `b ≥ 2`. -/
theorem perfect_length_two {b : ℕ} (hb : 2 ≤ b) :
    IsPerfectSeq (2 ^ b) ![(1 : ℂ), Complex.I] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb
  have hI4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Complex.I_sq]; norm_num
  have hI : Complex.I ^ (2 ^ (2 + k)) = 1 := by
    rw [pow_add, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num, hI4, one_pow]
  refine ⟨?_, ?_⟩
  · intro j
    fin_cases j
    · simp
    · simpa using hI
  · intro t ht
    fin_cases t
    · simp at ht
    · simp [Fin.sum_univ_two]

/-- At `m = 1`, part (b) fails: `(1, 1, 1, -1)` is a perfect quaternary sequence. -/
theorem perfect_length_four : IsPerfectSeq 4 ![(1 : ℂ), 1, 1, -1] := by
  refine ⟨?_, ?_⟩
  · intro j
    fin_cases j <;> norm_num
  · intro t ht
    fin_cases t
    · simp at ht
    all_goals norm_num [Fin.sum_univ_four]

/-! ## OpenAI Lemma 3.1 (`lem:openai`), quoted from upstream

Upstream states it over any characteristic-zero DVR `A` whose maximal ideal is
generated by the prime `p` (that is, `p` is unramified), on the full cyclic group
`C_{p^(e+1)}`. The product of the two factors is `p^(e+1)` times a unit. The
conclusion is that the value at the abstract order-`p` root, in
`A[x]/Φ_p(x)`, is the augmentation times a unit `≡ 1` modulo `root - 1`, for
both factors. The paper's version has `p` odd; upstream does not need that. -/
theorem openai_lemma_3_1 {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [IsDiscreteValuationRing A] (p : ℕ) [NeZero p] (hp : p.Prime)
    (hmax : IsLocalRing.maximalIdeal A = Ideal.span {(p : A)})
    (e : ℕ) (b : Aˣ) (F K : Elem A (p ^ (e + 1)))
    (hFK : F * K = scalar (p ^ (e + 1)) ((p : A) ^ (e + 1) * (b : A))) :
    LocalComparison.OrderPCompared A p e F ∧ LocalComparison.OrderPCompared A p e K :=
  LocalComparison.local_character_comparison A p hp hmax e b F K hFK

/-! ## The dyadic step for length `4m` (§3.2, Lemma `lem:local`)

`O` stands for the localization of `ℤ[i, ζ_p : p ∣ m]` at a prime above `2`, and
`K = Frac O`. The dyadic coordinate stays unevaluated: `A = A_S` and `B = B_S` lie
in `O[C_4]`. -/

section FourM

variable {O : Type*} [CommRing O] [IsDomain O]

/-- `T = Z - 1` in `R[C_4]`. -/
noncomputable def T4 (R : Type*) [CommRing R] : Elem R 4 :=
  AddMonoidAlgebra.single 1 1 - 1

/-- `R = O[C_4]` inside `K[C_4]`. -/
noncomputable def toK4 (R : Type*) [CommRing R] :
    Elem R 4 →+* Elem (FractionRing R) 4 :=
  coefficientMap (algebraMap R (FractionRing R)) 4

/-- The ring `E = R + (T²/π) R` of §3.2, defined as the subring of `K[C_4]`
generated by `R` and `T²/π`. `mem_ringE_iff` shows that it equals `R + (T²/π) R`
when `π = 1 + ι` with `ι² = -1`. -/
noncomputable def ringE (ϖ : O) : Subring (Elem (FractionRing O) 4) :=
  Subring.closure
    (Set.range (toK4 O) ∪
      {scalar 4 ((algebraMap O (FractionRing O) ϖ)⁻¹) * T4 (FractionRing O) ^ 2})

/-- The normalized factor `U = A / A(1)` in `K[C_4]`. -/
noncomputable def augNormalized (A : Elem O 4) : Elem (FractionRing O) 4 :=
  scalar 4 ((algebraMap O (FractionRing O) (augmentation 4 A))⁻¹) * toK4 O A

/-! ### Helpers for §3.2 (not pinned) -/

theorem toK4_scalar (r : O) :
    toK4 O (scalar 4 r) = scalar 4 (algebraMap O (FractionRing O) r) :=
  coefficientMap_scalar _ _ _

theorem toK4_scH (r : O) :
    toK4 O (scH O 4 r) = scH (FractionRing O) 4 (algebraMap O (FractionRing O) r) :=
  toK4_scalar r

theorem toK4_T4 : toK4 O (T4 O) = T4 (FractionRing O) := by
  simp only [toK4, T4, map_sub, map_one, coefficientMap_single]

theorem toK4_gen :
    toK4 O (AddMonoidAlgebra.single (1 : ZMod 4) (1 : O)) =
      AddMonoidAlgebra.single (1 : ZMod 4) (1 : FractionRing O) := by
  simp only [toK4, coefficientMap_single, map_one]

theorem coeff_toK4 (f : Elem O 4) (k : ZMod 4) :
    (toK4 O f).coeff k = algebraMap O (FractionRing O) (f.coeff k) :=
  coeff_coefficientMap _ _ _ _

theorem toK4_injective : Function.Injective (toK4 O) := by
  intro f g h
  apply AddMonoidAlgebra.coeff_injective
  ext k
  apply IsFractionRing.injective O (FractionRing O)
  rw [← coeff_toK4, ← coeff_toK4, h]

theorem algebraMap_ne_zero' {x : O} (hx : x ≠ 0) : algebraMap O (FractionRing O) x ≠ 0 :=
  fun h => hx (IsFractionRing.injective O (FractionRing O) (by rw [h, map_zero]))

theorem scalar_mul_inv_self {K : Type*} [Field K] {a : K} (ha : a ≠ 0) :
    scalar 4 a * scalar 4 a⁻¹ = 1 := by
  rw [scalar_mul_scalar, mul_inv_cancel₀ ha, scalar_one']

/-- `(T²/π)² ∈ R`, from `T⁴ = 2(1 - 2Z + 3Z² - 2Z³)` and `π² = 2ι`. -/
theorem tau_sq (ι : O) (hι : ι ^ 2 = -1) : ∃ q : Elem O 4,
    scalar 4 ((algebraMap O (FractionRing O) (1 + ι))⁻¹) * T4 (FractionRing O) ^ 2 *
      (scalar 4 ((algebraMap O (FractionRing O) (1 + ι))⁻¹) * T4 (FractionRing O) ^ 2) =
      toK4 O q := by
  by_cases h0 : algebraMap O (FractionRing O) (1 + ι) = 0
  · refine ⟨0, ?_⟩
    rw [h0, inv_zero, map_zero]
    simp [scalar]
  · refine ⟨scalar 4 (-ι) * (1 - 2 * AddMonoidAlgebra.single (1 : ZMod 4) (1 : O) +
      3 * (AddMonoidAlgebra.single (1 : ZMod 4) (1 : O)) ^ 2 -
      2 * (AddMonoidAlgebra.single (1 : ZMod 4) (1 : O)) ^ 3), ?_⟩
    have hZ4 := gen4_pow_four (R := FractionRing O)
    have hιK : (algebraMap O (FractionRing O) ι) ^ 2 = -1 := by
      rw [← map_pow, hι, map_neg, map_one]
    have hi : (scH (FractionRing O) 4 (algebraMap O (FractionRing O) ι)) ^ 2 = -1 := by
      rw [← map_pow, hιK, map_neg, map_one]
    have hu : (1 + scH (FractionRing O) 4 (algebraMap O (FractionRing O) ι)) *
        scH (FractionRing O) 4 ((algebraMap O (FractionRing O) (1 + ι))⁻¹) = 1 := by
      have e : (1 : Elem (FractionRing O) 4) +
          scH (FractionRing O) 4 (algebraMap O (FractionRing O) ι) =
          scH (FractionRing O) 4 (algebraMap O (FractionRing O) (1 + ι)) := by
        rw [map_add (algebraMap O (FractionRing O)), map_one, map_add, map_one]
      rw [e, ← map_mul, mul_inv_cancel₀ h0, map_one]
    generalize (algebraMap O (FractionRing O) (1 + ι))⁻¹ = v at hu ⊢
    simp only [map_mul, map_sub, map_add, map_one, map_pow, map_ofNat, toK4_gen, T4,
      scalar_eq_scH, map_neg, toK4_scH]
    set Zk := AddMonoidAlgebra.single (1 : ZMod 4) (1 : FractionRing O)
    set si := scH (FractionRing O) 4 (algebraMap O (FractionRing O) ι)
    set sw := scH (FractionRing O) 4 v
    linear_combination sw ^ 2 * hZ4 +
      (1 - 2 * Zk + 3 * Zk ^ 2 - 2 * Zk ^ 3) * (2 + si) * sw ^ 2 * hi -
      (1 - 2 * Zk + 3 * Zk ^ 2 - 2 * Zk ^ 3) * si * (1 + (1 + si) * sw) * hu

/-- From `ϖ A = d (ϖ r + T² s)` in `O[C_4]` to `A/d = r + (T²/ϖ) s` in `K[C_4]`. -/
theorem transfer_E (ϖ d : O) (hϖ : ϖ ≠ 0) (hd : d ≠ 0) (A r s : Elem O 4)
    (h : scalar 4 ϖ * A = scalar 4 d * (scalar 4 ϖ * r + T4 O ^ 2 * s)) :
    scalar 4 ((algebraMap O (FractionRing O) d)⁻¹) * toK4 O A =
      toK4 O r + scalar 4 ((algebraMap O (FractionRing O) ϖ)⁻¹) *
        T4 (FractionRing O) ^ 2 * toK4 O s := by
  have h' := congrArg (toK4 O) h
  simp only [map_mul, map_add, map_pow, toK4_scalar, toK4_T4] at h'
  have hP := scalar_mul_inv_self (algebraMap_ne_zero' hϖ)
  have hQ := scalar_mul_inv_self (algebraMap_ne_zero' hd)
  linear_combination
    (scalar 4 ((algebraMap O (FractionRing O) d)⁻¹) *
      scalar 4 ((algebraMap O (FractionRing O) ϖ)⁻¹)) * h' +
    (toK4 O r - scalar 4 ((algebraMap O (FractionRing O) d)⁻¹) * toK4 O A) * hP +
    (toK4 O r * scalar 4 (algebraMap O (FractionRing O) ϖ) *
        scalar 4 ((algebraMap O (FractionRing O) ϖ)⁻¹) +
      scalar 4 ((algebraMap O (FractionRing O) ϖ)⁻¹) * T4 (FractionRing O) ^ 2 *
        toK4 O s) * hQ

/-- The converse of `transfer_E`. -/
theorem transfer_back (ϖ d : O) (hϖ : ϖ ≠ 0) (hd : d ≠ 0) (A r s : Elem O 4)
    (h : scalar 4 ((algebraMap O (FractionRing O) d)⁻¹) * toK4 O A =
      toK4 O r + scalar 4 ((algebraMap O (FractionRing O) ϖ)⁻¹) *
        T4 (FractionRing O) ^ 2 * toK4 O s) :
    scalar 4 ϖ * A = scalar 4 d * (scalar 4 ϖ * r + T4 O ^ 2 * s) := by
  apply toK4_injective
  have hP := scalar_mul_inv_self (algebraMap_ne_zero' hϖ)
  have hQ := scalar_mul_inv_self (algebraMap_ne_zero' hd)
  simp only [map_mul, map_add, map_pow, toK4_scalar, toK4_T4]
  linear_combination
    (scalar 4 (algebraMap O (FractionRing O) d) *
      scalar 4 (algebraMap O (FractionRing O) ϖ)) * h -
    (scalar 4 (algebraMap O (FractionRing O) ϖ) * toK4 O A) * hQ +
    (scalar 4 (algebraMap O (FractionRing O) d) * T4 (FractionRing O) ^ 2 * toK4 O s) * hP

/-- The identity `ϖ A = A(1) (ϖ r + T² s)` in `O[C_4]` behind `A/A(1) ∈ E`. -/
theorem E_identity_O (ϖ x0 x1 x2 x3 r1 s2 s3 : O)
    (h1 : x1 + 2 * x2 + 3 * x3 = (x0 + x1 + x2 + x3) * r1)
    (h2 : ϖ * (x2 + 3 * x3) = (x0 + x1 + x2 + x3) * s2)
    (h3 : ϖ * x3 = (x0 + x1 + x2 + x3) * s3) :
    scalar 4 ϖ * mk4 (x0 * ϖ) (x1 * ϖ) (x2 * ϖ) (x3 * ϖ) =
      scalar 4 (ϖ * (x0 + x1 + x2 + x3)) *
        (scalar 4 ϖ * (1 + scalar 4 r1 * T4 O) +
          T4 O ^ 2 * (scalar 4 s2 + scalar 4 s3 * T4 O)) := by
  have h1' := congrArg (scH O 4) h1
  have h2' := congrArg (scH O 4) h2
  have h3' := congrArg (scH O 4) h3
  simp only [map_mul, map_add, map_ofNat] at h1' h2' h3'
  rw [mk4_poly]
  simp only [T4, scalar_eq_scH, map_mul, map_add]
  set Z := AddMonoidAlgebra.single (1 : ZMod 4) (1 : O)
  linear_combination (scH O 4 ϖ ^ 2 * (Z - 1)) * h1' + (scH O 4 ϖ * (Z - 1) ^ 2) * h2' +
    (scH O 4 ϖ * (Z - 1) ^ 3) * h3'

/-- `E = R + (T²/π) R`. The proof uses `T⁴ = -4T - 6T² - 4T³` and
`π² = 2ι`, so `(T²/π)² ∈ R`. -/
theorem mem_ringE_iff (ι : O) (hι : ι ^ 2 = -1) (U : Elem (FractionRing O) 4) :
    U ∈ ringE (1 + ι) ↔ ∃ r s : Elem O 4,
      U = toK4 O r +
        scalar 4 ((algebraMap O (FractionRing O) (1 + ι))⁻¹) *
          T4 (FractionRing O) ^ 2 * toK4 O s := by
  obtain ⟨q, hq⟩ := tau_sq ι hι
  unfold ringE
  constructor
  · intro hU
    refine Subring.closure_induction
      (p := fun x _ => ∃ r s : Elem O 4, x = toK4 O r +
        scalar 4 ((algebraMap O (FractionRing O) (1 + ι))⁻¹) *
          T4 (FractionRing O) ^ 2 * toK4 O s) ?_ ?_ ?_ ?_ ?_ ?_ hU
    · rintro x (⟨r, rfl⟩ | hx)
      · exact ⟨r, 0, by simp⟩
      · rw [Set.mem_singleton_iff] at hx
        exact ⟨0, 1, by rw [hx]; simp⟩
    · exact ⟨0, 0, by simp⟩
    · exact ⟨1, 0, by simp⟩
    · rintro x y _ _ ⟨r₁, s₁, rfl⟩ ⟨r₂, s₂, rfl⟩
      exact ⟨r₁ + r₂, s₁ + s₂, by simp only [map_add]; ring⟩
    · rintro x _ ⟨r, s, rfl⟩
      exact ⟨-r, -s, by simp only [map_neg]; ring⟩
    · rintro x y _ _ ⟨r₁, s₁, rfl⟩ ⟨r₂, s₂, rfl⟩
      refine ⟨r₁ * r₂ + q * s₁ * s₂, r₁ * s₂ + s₁ * r₂, ?_⟩
      simp only [map_add (toK4 O), map_mul (toK4 O)]
      linear_combination (toK4 O s₁ * toK4 O s₂) * hq
  · rintro ⟨r, s, rfl⟩
    refine Subring.add_mem _
      (Subring.subset_closure (Set.mem_union_left _ (Set.mem_range_self r))) ?_
    exact Subring.mul_mem _ (Subring.subset_closure (Set.mem_union_right _ (Set.mem_singleton _)))
      (Subring.subset_closure (Set.mem_union_left _ (Set.mem_range_self s)))

/-- If `A = π X` with the `T`-coordinates `α` of `X` satisfying `α₀ ∣ α₁`,
`α₀ ∣ π α₂`, `α₀ ∣ π α₃`, then `A/A(1) ∈ E`. -/
theorem augNormalized_mem (ι : O) (hι : ι ^ 2 = -1) (hϖ : (1 + ι) ≠ 0) (A : Elem O 4)
    {x0 x1 x2 x3 : O}
    (hA : A = mk4 (x0 * (1 + ι)) (x1 * (1 + ι)) (x2 * (1 + ι)) (x3 * (1 + ι)))
    (h0 : x0 + x1 + x2 + x3 ≠ 0)
    (h1 : x0 + x1 + x2 + x3 ∣ x1 + 2 * x2 + 3 * x3)
    (h2 : x0 + x1 + x2 + x3 ∣ (1 + ι) * (x2 + 3 * x3))
    (h3 : x0 + x1 + x2 + x3 ∣ (1 + ι) * x3) :
    augNormalized A ∈ ringE (1 + ι) := by
  obtain ⟨r1, hr1⟩ := h1
  obtain ⟨s2, hs2⟩ := h2
  obtain ⟨s3, hs3⟩ := h3
  have hd : augmentation 4 A = (1 + ι) * (x0 + x1 + x2 + x3) := by
    rw [hA, augmentation_mk4]; ring
  have hdne : augmentation 4 A ≠ 0 := by rw [hd]; exact mul_ne_zero hϖ h0
  rw [mem_ringE_iff ι hι]
  refine ⟨1 + scalar 4 r1 * T4 O, scalar 4 s2 + scalar 4 s3 * T4 O, ?_⟩
  unfold augNormalized
  apply transfer_E (1 + ι) _ hϖ hdne
  rw [hd, hA]
  exact E_identity_O (1 + ι) x0 x1 x2 x3 r1 s2 s3 hr1 hs2 hs3

theorem scalar_inv_mul_inv {K : Type*} [Field K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (X Y : Elem K 4) (hXY : X * Y = scalar 4 (a * b)) :
    scalar 4 a⁻¹ * X * (scalar 4 b⁻¹ * Y) = 1 := by
  calc scalar 4 a⁻¹ * X * (scalar 4 b⁻¹ * Y)
      = scalar 4 a⁻¹ * scalar 4 b⁻¹ * (X * Y) := by ring
    _ = scalar 4 (a⁻¹ * b⁻¹ * (a * b)) := by rw [hXY, scalar_mul_scalar, scalar_mul_scalar]
    _ = 1 := by
      rw [mul_mul_mul_comm, inv_mul_cancel₀ ha, inv_mul_cancel₀ hb, one_mul, scalar_one']

theorem augNormalized_mul_eq_one (A B : Elem O 4) (r : O) (hr : r ≠ 0)
    (hAB : A * B = scalar 4 r) : augNormalized A * augNormalized B = 1 := by
  have haug : augmentation 4 A * augmentation 4 B = r := by
    have := congrArg (augmentation 4) hAB
    rwa [map_mul, augmentation_scalar] at this
  have hne : augmentation 4 A * augmentation 4 B ≠ 0 := by rw [haug]; exact hr
  have ha : augmentation 4 A ≠ 0 := left_ne_zero_of_mul hne
  have hb : augmentation 4 B ≠ 0 := right_ne_zero_of_mul hne
  unfold augNormalized
  apply scalar_inv_mul_inv (algebraMap_ne_zero' ha) (algebraMap_ne_zero' hb)
  rw [← map_mul (toK4 O), hAB, toK4_scalar, ← haug, map_mul (algebraMap O (FractionRing O))]

/-- **Lemma `lem:local`.** Suppose `O` is a DVR with `ι² = -1` whose maximal ideal
is generated by `π = 1 + ι`. (For the paper's ring this holds because adjoining
odd roots of unity to `ℚ(i)` is unramified at `2`.) Let `A, B ∈ O[C_4]` have
every coefficient in `πO` and satisfy `A * B = π⁴ · c` with `c` a unit; the
paper's case is `4m = -π⁴ m`. Then `U = A/A(1)` and `U⁻¹ = B/B(1)` both lie in
`E`, so `U ∈ Eˣ`. -/
theorem local_lemma [IsDiscreteValuationRing O] (ι : O) (hι : ι ^ 2 = -1)
    (hmax : IsLocalRing.maximalIdeal O = Ideal.span {1 + ι})
    (c : Oˣ) (A B : Elem O 4)
    (hA : ∀ a, A.coeff a ∈ IsLocalRing.maximalIdeal O)
    (hB : ∀ a, B.coeff a ∈ IsLocalRing.maximalIdeal O)
    (hAB : A * B = scalar 4 ((1 + ι) ^ 4 * (c : O))) :
    augNormalized A ∈ ringE (1 + ι) ∧ augNormalized B ∈ ringE (1 + ι) ∧
      augNormalized A * augNormalized B = 1 := by
  have hϖ : (1 + ι) ≠ 0 := uniformizer_ne_zero hmax
  have hϖ2 : (1 + ι) ^ 2 ≠ 0 := pow_ne_zero 2 hϖ
  have hprime : ∀ x y : O, (1 + ι) ∣ x * y → (1 + ι) ∣ x ∨ (1 + ι) ∣ y := by
    intro x y hxy
    have hP : (IsLocalRing.maximalIdeal O).IsPrime :=
      (IsLocalRing.maximalIdeal.isMaximal O).isPrime
    rw [hmax] at hP
    have h := hP.mem_or_mem (Ideal.mem_span_singleton.mpr hxy)
    rwa [Ideal.mem_span_singleton, Ideal.mem_span_singleton] at h
  have hunit : ∀ x : O, IsUnit x ∨ (1 + ι) ∣ x := by
    intro x
    by_cases hx : IsUnit x
    · exact Or.inl hx
    · right
      have hxm : x ∈ IsLocalRing.maximalIdeal O := by
        by_contra h
        exact hx (IsLocalRing.notMem_maximalIdeal.mp h)
      rw [hmax] at hxm
      exact Ideal.mem_span_singleton.mp hxm
  have hdiv : ∀ z : O, z ∈ IsLocalRing.maximalIdeal O → ∃ y, y * (1 + ι) = z := by
    intro z hz
    rw [hmax] at hz
    exact Ideal.mem_span_singleton'.mp hz
  obtain ⟨x0, hx0⟩ := hdiv _ (hA 0)
  obtain ⟨x1, hx1⟩ := hdiv _ (hA 1)
  obtain ⟨x2, hx2⟩ := hdiv _ (hA 2)
  obtain ⟨x3, hx3⟩ := hdiv _ (hA 3)
  obtain ⟨y0, hy0⟩ := hdiv _ (hB 0)
  obtain ⟨y1, hy1⟩ := hdiv _ (hB 1)
  obtain ⟨y2, hy2⟩ := hdiv _ (hB 2)
  obtain ⟨y3, hy3⟩ := hdiv _ (hB 3)
  have hAe : A = mk4 (x0 * (1 + ι)) (x1 * (1 + ι)) (x2 * (1 + ι)) (x3 * (1 + ι)) := by
    rw [hx0, hx1, hx2, hx3]; exact eq_mk4 A
  have hBe : B = mk4 (y0 * (1 + ι)) (y1 * (1 + ι)) (y2 * (1 + ι)) (y3 * (1 + ι)) := by
    rw [hy0, hy1, hy2, hy3]; exact eq_mk4 B
  have hprod := hAB
  rw [hAe, hBe, mk4_mul, scalar_eq_mk4] at hprod
  obtain ⟨e0, e1, e2, e3⟩ := mk4_inj hprod
  have hX0 : x0 * y0 + x1 * y3 + x2 * y2 + x3 * y1 = (1 + ι) ^ 2 * c :=
    mul_left_cancel₀ hϖ2 (by linear_combination e0)
  have hX1 : x0 * y1 + x1 * y0 + x2 * y3 + x3 * y2 = 0 :=
    mul_left_cancel₀ hϖ2 (by linear_combination e1)
  have hX2 : x0 * y2 + x1 * y1 + x2 * y0 + x3 * y3 = 0 :=
    mul_left_cancel₀ hϖ2 (by linear_combination e2)
  have hX3 : x0 * y3 + x1 * y2 + x2 * y1 + x3 * y0 = 0 :=
    mul_left_cancel₀ hϖ2 (by linear_combination e3)
  have E0 : (x0 + x1 + x2 + x3) * (y0 + y1 + y2 + y3) = (1 + ι) ^ 2 * c := by
    linear_combination hX0 + hX1 + hX2 + hX3
  have E1 : (1 + ι) ^ 4 ∣ (x0 + x1 + x2 + x3) * (y1 + 2 * y2 + 3 * y3) +
      (x1 + 2 * x2 + 3 * x3) * (y0 + y1 + y2 + y3) :=
    ⟨-(x1 * y3 + x2 * y2 + x2 * y3 + x3 * y1 + x3 * y2 + x3 * y3), by
      linear_combination hX1 + 2 * hX2 + 3 * hX3 +
        (x1 * y3 + x2 * y2 + x2 * y3 + x3 * y1 + x3 * y2 + x3 * y3) *
          (ι ^ 2 + 4 * ι + 5) * hι⟩
  have E2 : (1 + ι) ^ 2 ∣ (x0 + x1 + x2 + x3) * (y2 + 3 * y3) +
      (x1 + 2 * x2 + 3 * x3) * (y1 + 2 * y2 + 3 * y3) +
      (x2 + 3 * x3) * (y0 + y1 + y2 + y3) :=
    ⟨-ι * (3 * x1 * y3 + 3 * x2 * y2 + 5 * x2 * y3 + 3 * x3 * y1 + 5 * x3 * y2 +
        7 * x3 * y3), by
      linear_combination hX2 + 3 * hX3 +
        (3 * x1 * y3 + 3 * x2 * y2 + 5 * x2 * y3 + 3 * x3 * y1 + 5 * x3 * y2 +
          7 * x3 * y3) * (ι + 2) * hι⟩
  have E3 : (1 + ι) ^ 2 ∣ (x0 + x1 + x2 + x3) * y3 +
      (x1 + 2 * x2 + 3 * x3) * (y2 + 3 * y3) + (x2 + 3 * x3) * (y1 + 2 * y2 + 3 * y3) +
      x3 * (y0 + y1 + y2 + y3) :=
    ⟨-ι * (2 * x1 * y3 + 2 * x2 * y2 + 5 * x2 * y3 + 2 * x3 * y1 + 5 * x3 * y2 +
        10 * x3 * y3), by
      linear_combination hX3 +
        (2 * x1 * y3 + 2 * x2 * y2 + 5 * x2 * y3 + 2 * x3 * y1 + 5 * x3 * y2 +
          10 * x3 * y3) * (ι + 2) * hι⟩
  obtain ⟨⟨hA1, hA2, hA3⟩, ⟨hB1, hB2, hB3⟩⟩ :=
    dyadic_core (1 + ι) hϖ hprime hunit c E0 E1 E2 E3
  have hc0 : (1 + ι) ^ 2 * (c : O) ≠ 0 := mul_ne_zero hϖ2 c.ne_zero
  have hα0 : x0 + x1 + x2 + x3 ≠ 0 := by
    intro h; rw [h, zero_mul] at E0; exact hc0 E0.symm
  have hβ0 : y0 + y1 + y2 + y3 ≠ 0 := by
    intro h; rw [h, mul_zero] at E0; exact hc0 E0.symm
  refine ⟨augNormalized_mem ι hι hϖ A hAe hα0 hA1 hA2 hA3,
    augNormalized_mem ι hι hϖ B hBe hβ0 hB1 hB2 hB3, ?_⟩
  exact augNormalized_mul_eq_one A B _ (mul_ne_zero (pow_ne_zero 4 hϖ) c.ne_zero) hAB

/-- **Principal character (§3.2).** If every coefficient of `A` is a unit and
`0 ≠ A(1) ∈ π²O`, then `A/A(1) ∉ E`. In the paper `A = A_∅`, whose coefficients
`H_j(1)` are sums of `m` Gaussian units with `m` odd, and `v(t_∅) = 2`. The
condition `A(1) ≠ 0` is needed: otherwise `augNormalized A = 0 ∈ E`. -/
theorem principal_not_mem_ringE [IsDiscreteValuationRing O] (ι : O) (hι : ι ^ 2 = -1)
    (hmax : IsLocalRing.maximalIdeal O = Ideal.span {1 + ι})
    (A : Elem O 4) (hunit : ∀ a, IsUnit (A.coeff a))
    (ht : augmentation 4 A ∈ Ideal.span {(1 + ι) ^ 2})
    (ht0 : augmentation 4 A ≠ 0) :
    augNormalized A ∉ ringE (1 + ι) := by
  intro hmem
  rw [mem_ringE_iff ι hι] at hmem
  obtain ⟨r, s, hrs⟩ := hmem
  obtain ⟨t', ht'⟩ := Ideal.mem_span_singleton'.mp ht
  have hϖ : (1 + ι) ≠ 0 := by
    intro h; apply ht0; rw [← ht', h]; ring
  have hO := transfer_back (1 + ι) (augmentation 4 A) hϖ ht0 A r s hrs
  have hc := congrArg (fun f : Elem O 4 => f.coeff 0) hO
  simp only [coeff_scalar_mul] at hc
  rw [← ht'] at hc
  generalize (scalar 4 (1 + ι) * r + T4 O ^ 2 * s).coeff 0 = y at hc
  have hA0 : A.coeff 0 = (1 + ι) * (t' * y) :=
    mul_left_cancel₀ hϖ (by linear_combination hc)
  have hm : A.coeff 0 ∈ IsLocalRing.maximalIdeal O := by
    rw [hmax, hA0]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  exact IsLocalRing.notMem_maximalIdeal.mpr (hunit 0) hm

end FourM

/-! ## The dyadic step for `BH(2m, 2^b)` (§3.1, Steps 1 and 2)

`O` is a DVR with uniformizer `λ`, and `2 = λ^(2e) · w` with `w` a unit. In the
paper `λ = 1 - ζ_{2^b}` and `2e = e₀ = 2^(b-1)`. For `A = a₀ + a₁Z` we have
`U(-1) = 1 - 2a₁/A(1)`, so `U(-1) ≡ 1 (mod λ^(e+1))` is the integral statement
`2a₁ ∈ λ^(e+1) A(1) O`. -/

section TwoM

variable {O : Type*} [CommRing O] [IsDomain O]

/-- **Theorem 2(a), Step 1.** Let `A, B ∈ O[C_2]` have every coefficient in the
maximal ideal and satisfy `A * B = 2c` with `c` a unit; in the paper `A = χ_S(h)`
with `S ≠ ∅`, `B = χ_S(h*)`, and `c = m`. Then `U_A(-1) ≡ 1` and
`U_B(-1) = U_A(-1)⁻¹ ≡ 1` modulo `λ^(e+1)`. -/
theorem butson_step_one [IsDiscreteValuationRing O] (lam : O)
    (hmax : IsLocalRing.maximalIdeal O = Ideal.span {lam})
    (e : ℕ) (he : 1 ≤ e) (w : Oˣ) (h2 : (2 : O) = lam ^ (2 * e) * (w : O))
    (c : Oˣ) (A B : Elem O 2)
    (hA : ∀ a, A.coeff a ∈ IsLocalRing.maximalIdeal O)
    (hB : ∀ a, B.coeff a ∈ IsLocalRing.maximalIdeal O)
    (hAB : A * B = scalar 2 (2 * (c : O))) :
    2 * A.coeff 1 ∈ Ideal.span {lam ^ (e + 1) * augmentation 2 A} ∧
      2 * B.coeff 1 ∈ Ideal.span {lam ^ (e + 1) * augmentation 2 B} := by
  have hlam : lam ≠ 0 := uniformizer_ne_zero hmax
  have hirr : Irreducible lam :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer lam).mpr hmax
  have hdv : ∀ x : O, x ∈ IsLocalRing.maximalIdeal O → lam ∣ x := by
    intro x hx
    rw [hmax] at hx
    exact Ideal.mem_span_singleton.mp hx
  have hprod : mk2 (A.coeff 0) (A.coeff 1) * mk2 (B.coeff 0) (B.coeff 1) =
      scalar 2 (2 * (c : O)) := by
    rw [← eq_mk2 A, ← eq_mk2 B]; exact hAB
  rw [mk2_mul, scalar_eq_mk2] at hprod
  obtain ⟨e0, e1⟩ := mk2_inj hprod
  have hAa : augmentation 2 A = A.coeff 0 + A.coeff 1 := by
    have h := augmentation_mk2 (A.coeff 0) (A.coeff 1)
    rwa [← eq_mk2 A] at h
  have hBa : augmentation 2 B = B.coeff 0 + B.coeff 1 := by
    have h := augmentation_mk2 (B.coeff 0) (B.coeff 1)
    rwa [← eq_mk2 B] at h
  rw [hAa, hBa]
  constructor
  · exact Ideal.mem_span_singleton.mpr
      (step_one_core lam hlam hirr e w h2 c (hdv _ (hA 1)) (hdv _ (hB 1)) e0 e1)
  · exact Ideal.mem_span_singleton.mpr
      (step_one_core (a0 := B.coeff 0) (a1 := B.coeff 1) (b0 := A.coeff 0) (b1 := A.coeff 1)
        lam hlam hirr e w h2 c (hdv _ (hB 1)) (hdv _ (hA 1))
        (by linear_combination e0) (by linear_combination e1))

/-- **Theorem 2(a), Step 2.** If `a₁` is a unit and `A(1) ∈ λ^e O`, then
`U_A(-1) ≢ 1 (mod λ^(e+1))`. In the paper `A = A_∅`: `a₁ = H_1(1)` is a sum of
`m` roots of unity `≡ 1 (mod λ)` with `m` odd, and `v(t_∅) = e₀/2 = e`. -/
theorem butson_step_two [IsDiscreteValuationRing O] (lam : O)
    (hmax : IsLocalRing.maximalIdeal O = Ideal.span {lam})
    (e : ℕ) (w : Oˣ) (h2 : (2 : O) = lam ^ (2 * e) * (w : O))
    (A : Elem O 2) (hunit : IsUnit (A.coeff 1))
    (ht : augmentation 2 A ∈ Ideal.span {lam ^ e}) :
    2 * A.coeff 1 ∉ Ideal.span {lam ^ (e + 1) * augmentation 2 A} := by
  intro h
  have hlam : lam ≠ 0 := uniformizer_ne_zero hmax
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp h
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp ht
  rw [← hy] at hx
  have key : lam ^ (2 * e) * ((w : O) * A.coeff 1) = lam ^ (2 * e) * (lam * (x * y)) := by
    linear_combination -hx - A.coeff 1 * h2
  have key' := mul_left_cancel₀ (pow_ne_zero _ hlam) key
  have hu : IsUnit ((w : O) * A.coeff 1) := w.isUnit.mul hunit
  rw [key'] at hu
  have hm : lam * (x * y) ∈ IsLocalRing.maximalIdeal O := by
    rw [hmax]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  exact IsLocalRing.notMem_maximalIdeal.mpr hu hm

end TwoM

end CBH
