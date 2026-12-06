# Audit round 1: summary and disposition (2026-12-06)

The root agent launched six read-only lanes after the author approved the abstract and README introduction. Each lane reported through the agent interface. This file records each verdict and what the root agent changed. The claims lane has its own file: [E-claims-prose-privacy-2026-12-06.md](E-claims-prose-privacy-2026-12-06.md).

| Lane | Scope | Verdict |
|---|---|---|
| P-A | §§2–5 (Theorems 1, 2; lemmas of §5) | No step broken. Two gaps, both fillable, now filled (below) |
| P-B | §§6, 7, 8.1; Theorems 3, 4, 5 | All VERIFIED; citation and wording items only |
| P-C | §§8.2–8.4; Table 1 | All VERIFIED except one missing hypothesis in a statement, now added |
| C | Computations | `make verify` ALL MATCH twice. One false inequality in the text (Cor 8.8, "≥4") is fixed; some headline outputs were not asserted |
| P1 | Prior art, bibliography | No anticipation found. ADM 2002, Ma–Ng 2009, Schmidt LNM 1797 and Leung–Chue–Zhao 2025 are unread (paywalled) |
| E | Claims, rendering, text layer, privacy | Claims match their theorems. Fixes are listed in its own file |

## Mathematical fixes

- **§5 setup (P-A, gap A).** At even dyadic frequencies the value lies in a smaller cyclotomic ring. Added a proof that $p$ still descends at that level, and cited Remark 2.6.
- **Lemma 5.3 (P-A, gap B).** When $u=1$, the coefficients are divisible by $\pi$ because $\sum_{x\equiv r}\alpha(x)=0$. This now covers the case of trivial $\beta$.
- **Lemma 8.1 (P-C).** "Rank at most $f$" needs $p\nmid q-1$; the hypothesis is now stated. Proposition 8.11 uses only part (a).
- **Lemma 8.7 (P-C).** The statement now says $4\mid n'/M$ explicitly.
- **Lemma 8.4 (P-C).** The conclusion now reads "no such $X$ exists", and the determinant is given as "absolute value 11".
- **Corollary 8.8 (C, P-C).** The ratio bound now reads $\ge 20/11>1$, which the script asserts.
- **Proposition 7.2 (P-B).** The trace-gap convexity step is now stated, and Corollary 7.1 says where it uses $s\mid P-1$.
- **Theorem 5 proof (P-B).** It now cites Lemma 4.8 for "powerful".
- **Corollary 8.9 (P-C).** The proof now treats $m=1$ (Turyn).

## Citation and credit fixes

- Removed the three red review markers.
  - Column lemma: no earlier statement found in the sources read (Arasu's survey, Lemmas 4.8–4.10). ADM and Ma–Ng are unread.
  - AM–GM step: now credited to Cassels' $M$ via Leung–Schmidt 2016, §2.
  - Transfer lemma: no earlier statement found.
- Remark 7.3: the Keller–Richstein range is restricted to $a,p>5$ and cites §1. Pairs involving 3 or 5 now cite the base-3 and base-5 searches.
- Removed the unproved claim that Leung–Schmidt give an independent route to $8\cdot1093^f3511^e$, in §1.4 and §6.
- Turyn sentence: notes that Parraud credits $2^a$ to Chung and Kumar.
- OpenAI URL now points to the preprint folder; the acprk entry gives commit f1660eb.
- Checked Smyth 1984 against the Numdam scan: the bound 1.7719 and all five exceptional polynomials match. Checked Dorais–Klyve: base 3 to $9.7\cdot10^{14}$ (P1 lane).
- Lemma 8.7 is described as elementary, and the README no longer presents it as new.

## Computation fixes

- Added assertions to pq_exhaust (2/8/32), largest_prime_8m (22), known_wieferich_pairs (both congruences), prime_pair_911_check (both congruences), status_table_counts (no uncovered two-prime length) and radical_supports_check (smallest ratio 20/11).
- The Theorem 3(v) sieve control now searches all primes below $10^7$ and finds exactly 1093, 3511 (base 2) and 11, 1006003 (base 3). §10 now counts the sieve among the six computations that enter proofs.
- Removed the stale `square_pair` block from one_way_check, which certified an argument no longer in the paper. Relabelled the family names in status_table_counts.

## Open items for the author

- Leung, Chue and Zhao, *On vanishing sums and cyclic Butson matrices*, Des. Codes Cryptogr. 93 (2025) 5143–5157, is unread. It treats cyclic Butson matrices of order $2p$, which is close to Theorem 2(a) with $m=p$.
- ADM 2002 and Ma–Ng 2009 are unread; they bear on the priority of the column lemma.
