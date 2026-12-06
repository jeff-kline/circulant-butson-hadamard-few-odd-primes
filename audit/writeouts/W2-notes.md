# W2 notes: Theorem 3 cases (iii) at a=3, (iv), (v); joint {3,5} descent; Proposition 217800 family

Drop-in LaTeX: `W2.tex` (compiles cleanly inside the paper's preamble with stub labels; no undefined references).
Checks: `W2-code/check_w2.py`, log `W2-code/check_w2.log`. Exact integer arithmetic, 0 failures, about 9 s on one core.
Replay: `python -I -B check_w2.py > check_w2.log` in `W2-code/`.

Every step below was re-derived by hand. Each order or congruence claim was also checked by the script. Nothing here has been audited by anyone else.

---

## Task 1. Case (iii), a=3 (marker "Insert the d=8 argument"): PROVED

Argument. By Lemma quarter (d/4=2), the coset that carries k=1 also carries 3, 5 and 7. So |S_r| >= 4 = d/2. With p=3 and u=q^f, (eq:capacity) reads 2(1-1/q)(1/2) <= 8/9, so q <= 9. This contradicts q >= 11. Equivalently, it contradicts the paper's |S_r| < d/2.

Count. In Lemma parseval's normalization, T is the set of 4·φ(3^{e-1})·φ(q^f) restricted characters (k, α|_H, β) with k odd. The source's "|T| = 4φ(u)" counts only the complementary characters; each one carries φ(3^{e-1}) restricted odd characters. Both counts give the same inequality.

Coverage of case (iii) at a=3:
- A descending prime >= 5 is handled by the case (ii) paragraph.
- If 3 descends and q ∈ {5,7}, then q descends (the lifting test with bases 2 and 3), and case (ii) applies.
  - This was checked by proof, and numerically for 3<=a<=10 and 2<=e,f<=5.
  - The auxiliary orders ord_{2^a}(3)=2^{a-2} and ord_{3^e}(2)=2·3^{e-1} have no factor q.
- If 3 descends and q >= 11, the new a=3 paragraph applies.

The capacity threshold is sharp. q=5 and q=7 pass the inequality, so the q ∈ {5,7} route is genuinely needed.

Dependency. The paragraph relies on Lemma quarter, whose Gauss-weight proof is still a `\review` marker (line 338). The paragraphs for a=4, 5 and 6 rely on it too.

## Task 2. Case (iv), a=3 with p≡q≡3 mod 4 (marker "Insert the compression argument with d₀=4r^j"): PROVED

Orientation. QR gives (p/q)(q/p) = -1, so exactly one prime s is a nonresidue modulo the other prime r.
- ord_r(s) is even and divides r-1 = 2·odd. Lifting to r^j multiplies the order by a power of r, so ord_{r^j}(s) = 2t with t odd.
- -1 is the only element of order 2 in the cyclic group (Z/r^j)^×, so s^t ≡ -1 mod r^j. Also s^t ≡ -1 mod 4, since t is odd and s ≡ 3 mod 4.
- Script: all 780 pairs p<q<400 with p≡q≡3 mod 4, j=1..3.

Compression. This is Lemma compress with an odd factor in d₀, written out in full. The paper's Lemma compress only covers a dyadic d₀ for one prime, so the block does not cite it.
- d₀ = 4r^j and D = n/s^E = 8r^j.
- Complex conjugation lies in the decomposition group of s in Q(ζ_{d₀ s^E}), so v(X) = E/2.
- Lemma column's basis argument applies over Q(ζ_{d₀}), which is unramified at s.
- E is even because s is inert in Z[i].
- A nonzero fibre difference that is divisible by π·s^{E/2} has Gaussian ℓ¹ norm >= 2s^{E/2} >= 6. But its ℓ¹ norm is at most 2D/d₀ = 4.

Answers to the checks:
- No descent hypothesis is used. Only the decomposition group of s, which always contains the Frobenius at s, is needed.
- Every e,f >= 2 is covered. In fact any E >= 1 and j >= 0 works, since E odd is already impossible.
- Both orderings of p,q are covered: the labels s,r are chosen by QR and do not depend on which prime is smaller.
- Example: 8712 gives s=11, r=3, and 11^3 ≡ -1 mod 36 (checked).

Optional, not in the block. For general a the same argument gives s^{E/2} <= 2^{a-2}. So case (iv) also covers a=4 unless s^{E/2} <= 4, and so on. The paper does not claim this.

## Task 3. Case (v) (marker "write out the dyadic-step failure conditions"): PROVED; statement matches; one editorial observation

Descent at q (q >= 5, p=3): q fails to descend if and only if q^f | 2^{q-1}-1 or q^f | 3^{q-1}-1.
- Proof: order lifting, ord_{q^j}(b) = ord_q(b)·q^{max(0, j-w)} with w = v_q(b^{q-1}-1). The auxiliary orders 2·3^{e-1} and 2^{a-2} have no factor q.
- Checked by brute force on 2340 cases, including q=11 (3^5 ≡ 1 mod 121) and q=1093.

Descent at 2 (a >= 4). Failure of the dyadic step implies q ≡ 1 mod 2^{a-2} or q ≡ -1 mod 2^{a-1}. The exact criteria are sharper:
- 3 is moved at 2 ⇔ 2^{a-2} | ord_{q^f}(3). This needs 2^{a-2} | q-1.
- For q ≡ 1 mod 4 with t = v₂(q-1): q is moved at 2 ⇔ t >= a, or (t = a-1 and v₂(ord_{3^e} q) = 1). Either way q ≡ 1 mod 2^{a-1}.
- For q ≡ 3 mod 4: q is moved at 2 ⇔ v₂(q+1) >= a-1.
- Both the necessary condition and the exact criteria were checked on 8560 cases (q<3000, 3<=a<=12).

Joint {2,3} step. This uses Lemma jointdescent (Task 4) with M=6.
- n·φ(h)/2 = (1-1/q)h² for h = n/6, checked.
- The h²/9 term comes from Parseval on the projection along the order-3 subgroup of the index-6 coset's group. This is Lemma parseval's argument, but that lemma is stated for an index-ℓ coset, so the block says "as in the proof of".

Sieve, re-verified exactly:
- There are 62226 primes 11 <= q <= 10^7 with q ≡ 1 mod 32 or q ≡ -1 mod 64.
- None of them has q² | 2^{q-1}-1 or q² | 3^{q-1}-1.
- Control: the same test over all primes <= 10^7 finds exactly 1093 and 3511 (base 2) and 11 and 1006003 (base 3). Their residues mod 64 are 5, 55, 11 and 51.

Statement versus proof:
- Theorem 3(v) as stated, with q², is proved. If q² divides neither number, then q^f divides neither (f >= 2), so q descends and case (ii) applies. If 2 descends, the index-6 step applies.
- The intro sentence "By (v), if 3 descends and a >= 7, ... no such prime below 10^7" is correct.
- The marker at line 95 is right that q² is the uniform-in-f necessary condition. The exact criterion is q^f, and that is what makes the sieve independent of f. The marker can be deleted. Wieferich search limits need citing only if the claim is extended beyond 10^7.
- Editorial observation, not a correction. The first branch of (v) ("q² ∤ 2^{q-1}-1 and q² ∤ 3^{q-1}-1") is a special case of (ii), since it makes q >= 5 descend, and it does not even use the hypothesis that 3 descends. The new content of (v) is therefore "3 and 2 both descend", together with the Wieferich consequence in the intro. The coordinator may want to restate (v) as "p=3 and 2 both descend in n" and keep the sieve as the remark.

## Task 4. Joint {3,5} descent in case (ii) (marker "commuting eigenspaces ... not yet checked"): PROVED, plus a minor CORRECTION and a needed remark

Lemma jointdescent (new label). Let ℓ₁,…,ℓ_k be distinct primes, each descending in n, and M = their product.
- Basis: since ℓ_i | n/M, the degree is [Q(ζ_n) : Q(ζ_{n/M})] = M, and 1, ζ_n, …, ζ_n^{M-1} is a Z[ζ_{n/M}]-basis of Z[ζ_n] (minimal polynomial T^M - ζ_n^M).
- Eigenvalues: each σ_i is diagonal on this basis, with eigenvalue ω_i^r on ζ_n^r.
- Lemma descent gives ε_i ∈ μ_{ℓ_i}, which lies in the base field. Comparing coefficients leaves one r mod M (by CRT), and Y·Ȳ = X·X̄ = n.
- Commutation of the σ_i is automatic but is not needed.

Case (ii), q=3:
- The paper asserted, without proof, that 3 descends in 2^a 3^f 5^e. It holds for all a and all e,f >= 2. The proof is now in the block, and it was checked for 1<=a<=8 and 2<=e,f<=5.
- The closing "2 <= 1" is exact. With h₀ = n/15 = 2^a 3^{f-1} 5^{e-1}, φ(h₀)/h₀ = 4/15, so n·φ(h₀)/2 = 2h₀². This holds for every a >= 2 and e,f >= 2 (4 | h₀ is needed for the count over Q(i)).
- The joint step really is needed: p=5, q=3 passes the one-step capacity, since (2/3)/4 <= 6/25.

CORRECTION (proof of Lemma descent; it affects every use with ℓ=2, i.e. case (v) and Lemma dyadic).
- The sentence "The exponent sum ∑_{s<ℓ}(1+n/ℓ)^s is congruent to ℓ modulo n" is false for ℓ=2. There the sum is 2 + n/2.
- The conclusion ε = ±1 still holds: 2 + n/2 = 2(1 + n/4), and 1 + n/4 is a unit mod n when 8 | n. Checked.
- Replacement wording:

  > The exponent sum $\sum_{s<\ell}(1+n/\ell)^s$ is congruent to $\ell$ modulo $n$ for odd $\ell$, and to $2(1+n/4)$ for $\ell=2$, where $1+n/4$ is prime to $n$ because $8\mid n$; either way $\varepsilon^\ell=1$.

Remark lowerlevel (new label). As stated, Lemma descent covers only X ∈ Z[ζ_n] with X·X̄ = n.
- Iterated steps need it for X ∈ Z[ζ_{n'}] with X·X̄ = n, where n' | n has the same prime factors and the prime descends in n'. The proof is verbatim.
- Uses: Task 5 (a >= 3, two 3-steps), and also the "Iterating down" in the sketch of Lemma dyadic and the "combination of dyadic and odd descent steps" in Lemma odddescent.
- This addresses the "norm preserved" part of the line-288 marker. The rest of that marker (Lemma dyadic line by line) is outside W2.

## Task 5. Proposition 217800, exponents ≠ (2,2,2) (marker "family.md: check the descent claims"): PROVED, no GAP

Every claim in family.md was checked and is correct.

| Case | Descending prime | Bound that fails |
|---|---|---|
| c >= 3 | 11 descends for all a, b. 2^10 ≢ 1 and 5^5 ≢ 1 mod 121; v₁₁(3^5-1) = 2, so the order of 3 grows from level c-1 to c iff c >= 3. | Lemma quarter + capacity: 8/3 <= 120/121, false |
| a >= 3 | 3 descends in n and in n/3. The orders of 2, 5, 11 mod 3^j are 2·3^{j-1}; the auxiliary unit groups have no factor 3. | Two steps (needs Remark lowerlevel) leave index 9. With h = n/9, φ(h)/h = 8/33 and n·φ(h)/2 = (12/11)h² > h². This is the A0 product 48/11 > 4. |
| b >= 3 | 5 descends for all a, c. The 5-part of the order is 5^{b-1} vs at most 5^{max(1,b-2)}. The masking factor 5 sits once in ord_{11^c}(2) = 10·11^{c-1} and in ord_{11^c}(3). | Capacity: 40/33 <= 24/25, false |

Coverage. The script checked every 2 <= a,b,c <= 6. 3 always descends. It descends again at n/3 iff a >= 3; 5 descends iff b >= 3; 11 descends iff c >= 3. The only triple not covered is (2,2,2).

Why (2,2,2) needs the long proof:
- 3 is moved at 11 (3^5 ≡ 1 mod 121).
- 2 is moved at 5 (110 = ord_121(2) contains 5).
- One 3-step passes capacity, since 8/11 <= 8/9.

The block appends this as one sentence.

Dependencies: Lemma quarter (the line-338 marker) and Remark lowerlevel (above).

---

## Summary of dependencies created or exposed
1. Lemma quarter (unwritten Gauss-weight proof): Task 1, Task 5 (c >= 3, b >= 3), and also a=4..6 and Props 176400/217800.
2. Remark lowerlevel (new): Task 5 (a >= 3), Lemma dyadic, Lemma odddescent.
3. Lemma descent's ℓ=2 exponent-sum sentence (CORRECTION above): case (v), Lemma dyadic.
4. Notation clash: Proposition 217800 uses a, b, c for the exponents of 3, 5, 11, while Section 5 uses a for log₂ d. The Task 5 block writes d=8 explicitly.
