# W1 notes: Lemmas openai, dyadic, odddescent, quarter

Drop-in LaTeX: `W1.tex` (same folder). It compiles against the paper's preamble; the test was a scratch document with `\input{W1.tex}`, which gave no errors and only the expected undefined references. Every proof below is a hand proof that I re-derived. None has been audited by anyone else.

| Task | Label | One line |
|---|---|---|
| 1 Lemma openai | CORRECTION (wording), uses OK | The paraphrase uses a broader ring than OpenAI and does not say where "residue 1" holds. All four uses satisfy OpenAI's exact hypotheses. |
| 1b Lemma descent proof | CORRECTION (minor) | For ℓ=2 the exponent sum is 2+n/2, not ℓ, mod n. The conclusion ε=±1 still holds. |
| 2 Lemma dyadic | PROVED | Full proof through the new Lemma `lem:step`. Iterated descent keeps the norm exactly n, and each step's condition depends only on the current power of 2. |
| 3 Lemma odddescent | PROVED + CORRECTION | The hypothesis a≥2 must be added, and "any combination" must be made precise. With those, the general claim holds and is slightly stronger: M(p−1) ≤ 4(p²−1)/p. |
| 3b Theorem 1 proof | GAP (minor, fixed) | The proof never treats a ≤ 1, but Lemmas fourterm and odddescent need a≥2. One sentence closes this. |
| 4 Lemma quarter | PROVED | New Lemma `lem:residue` with the full Gauss-weight proof. It holds at every dyadic prime, so Proposition oneway is covered even though σ moves the dyadic primes there. |
| 4b Prop 217800 Step 4 | GAP (check, outside scope) | Step 4 applies the residue lemma to the derived array b. That needs the norm 8712 at all eight dyadic frequencies. |

---

## Task 1. Lemma openai against OpenAI Lemma 3.1

### Source, verbatim

From `sources/openai-circulant-hadamard-2026-09-23.txt`. The PDF-extracted layout is flattened to one line.

Lemma 2.1, where `A` is defined (line 210 ff.):

> Lemma 2.1. Let p be a prime, let η be a primitive L-th root of unity with p ∤ L, and let A be the localization of A0 = Z[η] at a maximal ideal containing p. The case L = 1 is allowed. Then A has maximal ideal pA, and every nonzero element of A is a unit times a nonnegative integral power of p.

Lemma 3.1 (line 371 ff.):

> Lemma 3.1 (Character comparison). Let A be as in Lemma 2.1. Suppose that e ≥ 1 and F, K ∈ A[C_{p^e}], F K = p^e b, b ∈ A^×. For a primitive p-th root ρ, both ratios F(ρ)/F(1), K(ρ)/K(1) are units in A[ρ] with residue 1 at its maximal ideal.

Remark 3.2 (line 408) says the scalar valuation cannot exceed the group exponent. Its counterexample is F = p − 2J on C_p with FF* = p², where F(ρ)/F(1) = −1. The step from a residue in A[ρ] to a residue at the primes of the big ring B is in the proof of Proposition 3.4: "Every denominator inverted in A lies outside m, so the natural inclusion of A[ρ_p] in B_m is defined … ρ_p − 1 has residue zero, and the units in (3.4) retain residue 1 in B_m."

### Comparison with the paper's paraphrase (main.tex lines 157–159)

| Item | OpenAI | Paper | Verdict |
|---|---|---|---|
| prime | any prime p | odd p | fine (narrower) |
| ring | localization of Z[η], η of order L with p ∤ L | localization at a prime above p of the ring of integers of *any* number field unramified at p | broader than the source |
| factors | F, K ∈ A[C_{p^e}] | x, y ∈ O[C_{p^e}] | same |
| scalar | p^e·b, b ∈ A^× | "s of p-adic valuation exactly e" | same (s = xy ∈ O, so s = p^e·unit) |
| character | generator ↦ primitive p-th root ρ | generator ↦ η of order p | same; the notation clashes with η in Lemma column (primitive p^e-th root) |
| conclusion | both ratios are units of A[ρ] with residue 1 at its maximal ideal | χ_η(x)/χ_1(x) is "a unit of residue 1" | does not say in which ring; the uses need it at every prime above p of a larger cyclotomic field |

**Is the broader ring wrong?** No. OpenAI's proof uses only three facts: A is a Noetherian local domain, its maximal ideal is pA, and Φ_{p^k}(1+Y) is Eisenstein over A. All three hold for the localization of O_F at a prime above p when F is unramified at p. So the paraphrase is a true statement. It is not, however, the statement of [openai, Lemma 3.1]. Every use in the paper has coefficients in some Z[η] with p ∤ ord(η), so OpenAI's exact hypothesis suffices.

**CORRECTION.** Replace the lemma with OpenAI's exact statement, and add Corollary `cor:openai`, which gives residue 1 at every prime above p of any field containing η and ρ (W1.tex, Task 1). The corollary's proof is the passage quoted above from OpenAI's Proposition 3.4.

### Every use, checked

Notation: "ring" is the coefficient ring after evaluating everything except the cyclic Sylow factor. "Scalar" is the product of the two specialized factors.

| Use | Cyclic factor | Ring = Z[η], ord(η) | p ∤ ord(η)? | Scalar, v_p | Character compared | Residue needed where | OK? |
|---|---|---|---|---|---|---|---|
| Thm 2(a) Step 3 | C_{p^e}, p^e ∥ m | Z[ζ_{2^b}, ζ_{p'} : p' ∈ I∖{p}], order 2^b∏p' | yes | 2m, v_p = e | χ_S vs χ_{S∪{p}} (order p on C_{p^e}), at Z = 1 and Z = −1 | every prime of K above p | yes |
| Thm 2(b) | C_{p^e}, p^e ∥ m | Z[i, ζ_{p'}], order 4∏p' | yes | 4m, v_p = e | order p vs trivial, at Z = i^k and Z = 1 | every prime of K above p | yes |
| Prop 217800 Step 1 | C_25 | Z[ζ_8, ζ_9, ζ_121] = Z[ζ_8712] | yes | n = 217800, v_5 = 2 = exponent of C_25 | β of order 5 vs β = 1 | every place of L above 5 (then σR/R) | yes |
| Lemma transfer (a) | C_{q^f}, q^f ∥ m | Z[ζ_{n/q^f}] (contains i since 4 ∣ 2^a) | yes | n, v_q = f | β of order q vs trivial; β = 1 is trivial | every place above q, because σ moves them | yes |

Remarks on the uses:

* **Thm 2(a)/(b).** The pairing is right. For example U_S(i^k)/U_{S∪{p}}(i^k) = [F_{k,S}/F_{k,S∪p}]·[F_{0,S∪p}/F_{0,S}], a product of two units of residue 1 given by the lemma at Z = i^k and at Z = 1.
* **Transfer (a).** It needs residue 1 at *every* place above q. σ moves those places (q is the bad prime), and the next step uses σ(R) ≡ 1 at every place above q. The corollary gives exactly that. One wording error: "the localization at a prime above q of Q(ζ_{n/q^f})" should name the ring Z[ζ_{n/q^f}], not the field. Replacement text is in W1.tex.
* **217800 Step 1.** σ (top 3-step) fixes the places above 5 because 5 is fixed at 3. In any case the corollary gives residue 1 at all of them.
* No use has a scalar valuation above the exponent. That is the condition behind OpenAI's Remark 3.2.

### 1b. Related: Lemma descent, ℓ = 2 (main.tex line 172)

The proof says "The exponent sum Σ_{s<ℓ}(1+n/ℓ)^s is congruent to ℓ modulo n." For ℓ = 2 the sum is 2 + n/2, not 2, modulo n. The conclusion ε = ±1 survives: gcd(2 + n/2, n) = 2 when 8 ∣ n, so n/2 ∣ c where ε = ζ_n^c. **CORRECTION (minor).** Replacement sentence is in W1.tex. Lemma dyadic depends on this, so Lemma `lem:step` proves the ℓ = 2 case directly.

---

## Task 2. Lemma dyadic — PROVED

Source: single-prime-uniform.md §2. I re-derived every step.

**Structure.** A new Lemma `lem:step` (one descent step) is needed. Lemma descent (Schmidt), as stated in the paper, assumes X ∈ Z[ζ_n] with XX̄ = n, where n is the group order. After the first step the group is C_m with m < n, but the value still has norm n. Lemma step allows any norm N whose prime factors divide m. Its proof is Schmidt's, with the ℓ = 2 exponent sum done correctly.

**Review question 1: is the norm preserved at each step?** Yes, exactly. The step writes Y = ζ_m^r·Y_r, where Y_r is the faithful value of the restricted row, so |Y_r|² = |Y|² = n. The norm is n, not m: it does not halve. The prime support {2, p} is unchanged. That support is what Lemma step needs, since the ideal of Y must be fixed by σ.

**Review question 2: does each later step's descent condition hold in the smaller group?** Yes. At level m = 2^j p^e, Gal(Q(ζ_m)/Q) = (Z/2^j)^× × (Z/p^e)^× and σ = (1+2^{j−1}, 1).

* σ is in the inertia group of 2, so it fixes the primes above 2.
* The decomposition group of p is ⟨p mod 2^j⟩ × (Z/p^e)^×. So σ fixes the primes above p iff 1+2^{j−1} ∈ ⟨p mod 2^j⟩, which holds iff j > B.
* Proof of "if": put q = p or p², so v_2(q−1) = B ≥ 2. Then v_2(q^{2^t}−1) = B+t, so q^{2^{j−1−B}} ≡ 1+2^{j−1} (mod 2^j).
* The condition depends only on j, so it holds at every level j = a, a−1, …, B+1. Each such j is ≥ 3, which the ±1 argument needs (8 ∣ m).
* I also checked the converse ("only if") for p ≤ 257 and 3 ≤ j ≤ 13 by exact enumeration: 0 mismatches.

**Inequality chain.** After a − B steps, c is a quaternary row on C_{h₀}, h₀ = 2^B p^e. Its faithful value Y has |Y|² = n, and so do its conjugates over Q(i): φ(h₀)/2 distinct characters (4 ∣ h₀ because B ≥ 2). Parseval gives

  n·φ(h₀)/2 ≤ h₀·Σ|c_t|² = h₀²
  ⇔ 2^a p^e · 2^{B−2} p^{e−1}(p−1) ≤ 2^{2B} p^{2e}
  ⇔ 2^{a−B}(p−1) ≤ 4p
  ⇔ 2^{a−B} ≤ 4p/(p−1) ≤ 6 (p ≥ 3)
  ⇒ a − B ≤ 2.

The lemma needs neither e ≥ 2 nor perfection of the restricted rows.

---

## Task 3. Lemma odddescent — PROVED, with CORRECTION to the statement

Source: single-prime-uniform.md §3, which includes the "Strictness and combined steps" paragraph.

**What must change.**

1. **Add a ≥ 2.** The base field Q(ζ_{m/p}) must contain i, or the coefficients Y_r are not in the base field. Also, the count φ(h₀)/2 of conjugates over Q(i) needs 4 ∣ h₀. The paper's lemma states neither.
2. **Make "any combination of dyadic and odd descent steps" precise.** A step is *available* at the current level 2^j p^k as follows:
   * dyadic step: j > B;
   * odd step: k > w, where w = v_p(2^{p−1}−1).

   The odd steps also need j ≥ 2. That is automatic once the final level has j ≥ 2, because j never increases. The paper states the first part only for w = 1. The general version costs nothing.
3. **Strengthening (optional).** The proof gives M(p−1) ≤ 4(p²−1)/p, which implies M(p−1) < 4p. It also gives p^{e−2}(p−1) < 4 in place of ≤ 4.

**Combinability, checked.** When the second step happens inside the coset found by the first, three things change: the group (C_m → C_{m/ℓ}), the field (Q(ζ_m) → Q(ζ_{m/ℓ})) and the row (it is no longer perfect). The norm of the faithful value does not change. Lemma step needs only:

1. the row is quaternary;
2. the faithful value at the current level has norm N = n, with prime support {2, p};
3. σ at the current level fixes the primes above 2 and p.

The step preserves (1) and (2). For (3), the conditions depend only on (j, k):

* dyadic step: the condition is in Task 2.
* odd step: σ = (1, 1+m/p) is in the inertia group of p. The decomposition group of 2 is (Z/2^j)^× × ⟨2 mod p^k⟩. Order lifting gives ord(2 mod p^k) = ord_p(2)·p^{max(0,k−w)}, using v_p(2^{ord_p 2}−1) = w. So p ∣ ord(2 mod p^k) iff k > w. In that case ⟨2⟩ contains the unique order-p subgroup {x ≡ 1 mod p^{k−1}}, which contains 1+m/p. I checked the equivalence by exact computation for p ≤ 13, k ≤ 4: 0 mismatches.

So steps can be taken in any order, each one available at the level where it is taken. The general claim is justified in this precise form.

**Strict count.** The final row c on C_{h₀} is quaternary (a translate of a coset restriction). Let K be its order-p subgroup. Projecting c to C_{h₀}/K gives coefficients that are sums of p fourth roots of unity. Each is ≡ 1 mod π, hence nonzero with |·|² ≥ 1. So the characters trivial on K, which are not faithful, carry at least (h₀/p)². With φ(h₀)/2 = h₀(p−1)/(4p):

  n·h₀(p−1)/(4p) + h₀²/p² ≤ h₀² ⇔ M(p−1)/(4p) ≤ 1 − 1/p² ⇔ M(p−1) ≤ 4(p²−1)/p < 4p.

**First statement (w = 1).** Take e − 1 odd steps, k = e, …, 2 (each k > 1 = w). This gives h₀ = 2^a p and M = p^{e−1}, so p^{e−1}(p−1) < 4p, that is, p^{e−2}(p−1) < 4.

**Uses in the proof of Theorem 1, checked.**

* 3136 = 2^6·7²: w = v_7(63) = 1, and 6 < 4 fails. Covered.
* Even f, 5 ≤ p ≤ 32: by an exact check, no odd p ≤ 32 has p² ∣ 2^{p−1}−1, so w = 1. One odd step at k = e ≥ 2 ends at h₀ = 2^a p^{e−1} with M = p, and 4p ∣ h₀ needs a ≥ 2. Then p(p−1) < 4p fails for p ≥ 5. At p = 5 the strict form is needed: 20 < 20 fails, while the paper's "≤ 4" form would allow e = 2. Covered.
* p = 3: a = 4, because Lemma compress gives a ≥ 4 and Lemma fourterm gives a ≤ 4. Here B = 3 < 4 and w = 1 < e. The two steps can come in either order (dyadic then odd at level (3, e); odd then dyadic at level (4, e−1)). Both end at h₀ = 2^3·3^{e−1}, with 12 ∣ h₀ and M = 6, and 12 < 12 fails. Covered.

**GAP in the proof of Theorem 1 (minor).** The proof says it does not need Theorem 2, but it never treats a ≤ 1. The even-f branch applies Lemma fourterm (needs 4 ∣ d) and an odd step with 4p ∣ h₀ (needs a ≥ 2) without saying a ≥ 2. The conclusions are still true for a ≤ 1:

* a = 0: parity excludes it.
* a = 1: Lemma column gives p^{e−1} ≤ 4, so p = 3 and e = 2. Then Lemma compress gives 3 ≤ 2^{max(1−2,0)} = 1.

The replacement sentence is in W1.tex. Alternatively, cite Theorem 2 and parity.

---

## Task 4. Lemma quarter — PROVED (new Lemma `lem:residue`)

Sources: higher-two-prime-energy.md §1, eight-row-proof.md, and single-prime-all-a.md ("What the weight proves at every center"). I re-derived everything below.

**Lemma residue (stated in W1.tex).** Hypotheses:

* d = 2^a with a ≥ 2;
* G is abelian of odd order, and b ∈ Z[i][C_d × G] has μ_4 entries;
* χ is a nonprincipal character of G;
* Y_k = b(ζ_d^k, χ), and Y_k·Ȳ_k = N for **all** k ∈ C_d, where 2^{a+1} ∤ N.

Conclusion: Y_{k+d/4}/Y_k is a unit of residue 1 at every prime above 2 of K = Q(ζ_d, χ), and hence of any larger field.

**Proof outline (full text in W1.tex).**

1. c_j = Σ_x b_{j,x}χ(x) ∈ πO, because each entry is ≡ 1 mod π and Σχ = 0.
2. Twist by z^k and divide by π and π̄. This gives F, G′ ∈ O[C_d] with F·G′ = N/2. The identity holds pointwise at all d evaluations, and evaluation is injective. This is where the norm at all d frequencies is used.
3. Take degree-<d representatives f, g in T = Z−1. Then fg − N/2 = R·Q with R = (1+T)^d − 1 monic and Q ∈ O[T].
4. Define the weight W = min_j(v(u_j) + j/4), with v(2) = 1. It is multiplicative: substitute T = 2^{1/4}T′ and apply Gauss's lemma.
5. v_2 C(2^a, j) = a − v_2(j) for 1 ≤ j ≤ d. With t = v_2(j), we have j ≥ 2^t and 2^t/4 − t ≥ −1, so W(R) ≥ a − 1. Exact computation for 2 ≤ a ≤ 12 gives W(R) = a − 1, attained at j = 4 and 8 (j = 4 only when a = 2).
6. W(f) + W(g) ≥ min(v(N/2), a−1) = v(N/2) = v(f_0) + v(g_0), and W(f) ≤ v(f_0), W(g) ≤ v(g_0). Hence v(f_j/f_0) ≥ −j/4 for all j, and likewise for g.
7. At ζ = z^{d/4} = ±i, v(ζ−1) = 1/2. The j-th term of f(ζ−1)/f(0) − 1 has valuation ≥ j/4 > 0, so the ratio has residue 1. The same holds for g, and the two ratios are reciprocal, so the ratio is a unit.

The proof also gives integrality, hence unit-ness, at shift d/8 when a ≥ 3, since v(ζ_8 − 1) = 1/4. But the residue there need not be 1; eight-row-proof.md has an explicit example. The paper does not use this, so it is left out of the statement.

**Lemma quarter.** σ multiplies P_t by ρ^t, with ρ = ζ_p^{c·d·u}. R = X_{k+d/4}/X_k has residue 1 at every dyadic prime of L, and σ permutes those primes, so σ(R) has residue 1 at every dyadic prime too. Hence σ(R)/R = ρ^{r′−r} ≡ 1 at a dyadic prime. Since 1 − ρ^j divides p, a unit at 2, r′ = r. The paper's proof said "σ fixes that place". That is true in §4, where p descends, but it is not needed, and the new proof does not use it. The hypothesis a ≥ 3 in Lemma quarter could be relaxed to a ≥ 2; I left it unchanged.

**Proposition oneway at a = 3, at every dyadic place.** There 2 is the only prime moved at s, so the top s-step σ does **not** fix the dyadic primes. Lemma residue applies with b = h (perfect), G = C_{s^e} × C_{P^f}, χ = the primitive pair (nonprincipal), N = n, v_2(n) = 3 = a. It gives residue 1 at *every* dyadic prime of L. Because the property holds at all of them, σ(R) has residue 1 at every dyadic prime, and the quotient of the two μ_s multipliers is 1. So the "Closing" paragraph is correct as written once its citation points to Lemma residue rather than to the proof of Lemma quarter, whose old wording relied on σ fixing the place. **Covered.**

**Other uses, for the coordinator.**

* (a) Theorem largest (p ≤ 7 case) and the census proof (row 3^a 7^b 11²) use Lemma quarter with 7 descending at a = 3. Covered.
* (b) Section two, cases a = 4, 5, 6: Lemma quarter at a ≥ 4 with p = 3 descending. Covered.
* (c) Proposition 217800, Step 1: shift by 2 on the original perfect row; the odd character is nonprincipal because the 9- and 121-parts are primitive. Covered by Lemma residue.
* (d) **Proposition 217800, Step 4 (GAP to check; outside my four tasks).** The residue lemma is applied there to the derived quaternary array b on C_8 × C_3 × C_5 × C_121, which is not perfect. Lemma residue needs |Y_k|² = 8712 at **all eight** dyadic k for that fixed odd character. I did not check that Step 1's "indicated sector" covers every k, though the text ("both parities") suggests it does. That v_2(8712) = 3 = a is fine.

**Falsification test (exact arithmetic).** I tested the lemma's conclusion at d = 8 on synthetic elements. Each was B = Σ_k (1+i)³ω_k e_k in Q(ζ_24)[C_8], with ω_k ∈ μ_3 and e_k the idempotents, so BB^♯ = 8. All 3^8 = 6561 choices of (ω_k) were enumerated. Exactly 9 have every coefficient in πZ[ζ_24]. All 9 satisfy ω_{k+2} = ω_k, as the lemma predicts, and they are precisely the 9 period-2 patterns. The lemma is sharp here: the even and odd classes are independent, which matches the eight-row note.

---

## Computations run

Each run was short and single-core, through `python`. The scripts are in the session scratchpad, which is not durable:

* `session scratchpad (not kept): w1check.py`. It checks:
  * W((1+T)^d − 1) = a − 1 for 2 ≤ a ≤ 12;
  * no odd p ≤ 32 has p² ∣ 2^{p−1} − 1;
  * the dyadic availability criterion (1+2^{j−1} ∈ ⟨p⟩ ⇔ j > B) for 13 primes and 3 ≤ j ≤ 13;
  * the odd availability criterion (p ∣ ord(2 mod p^k) ⇔ k > w) for p ≤ 13, k ≤ 4.

  All passed.
* `session scratchpad (not kept): w1residue.py`: the d = 8 falsification test above, with output "π-divisible configurations: 9, violations: 0".

## Not checked

* The rest of Proposition 217800 (Steps 2–4), apart from item (d) above.
* Lemma transfer (b) and the rank statements. I checked only the use of Lemma openai in part (a).
* Priority and novelty of Lemma residue. Its a = 3 case is the eight-row note, and its general form is in single-prime-all-a.md.
