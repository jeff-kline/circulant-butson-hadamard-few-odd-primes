# Audit E: claims, rendering, text layer, privacy (2026-12-06)

Read-only lane (Sonnet). The full report was returned through the agent interface. This file condenses it and records the root's disposition of each finding.

## Verdict

Every headline claim matches its theorem: the abstract, §1, Table 1 (all 40 counts match `evidence/status_table_counts.log`) and the README "What is new" list. No stale "open" wording about 911/318917 or the old 10^6 bound remains. The README renders 64 of 64 math spans. No email address other than the noreply address appears, and there are no tokens.

## Findings and disposition

| # | Finding | Disposition |
|---|---|---|
| 1 | Three `\review{}` markers print in the PDF (main.tex:325, 537, 684); one shows a private path | Remove after the P1 verdicts |
| 2 | README says "Lemma 4.7 is the cyclic case of acprk"; it is Lemma 4.8 | Fix |
| 3 | README scope paragraph omits the open two-prime lengths without descent; "every structural lemma … holds for flat integral rows with zero entries" and "a uniform proof must use that the entries are odd" go beyond §9 items 3 and 6 | Rewrite to match §9 |
| 4a | §1.5 and the §8 intro still say Section 8 treats "two examples" with three odd primes | Fix |
| 4b | README item 2 ties the local ring at 1+i to all of Theorem 2; it serves only part (b) | Fix |
| 4c | "contains the real case $4u^2$" needs $u>1$ | Fix |
| 4d | Abstract: "every length $4m$, $m$ odd" | No change. The conjecture's statement already allows length 4 |
| 4e | The Wieferich sieve behind the Theorem 3(v) remark (bounded-entry-all-a-check.py) is not counted among the computations that enter proofs | Fix §10 and checks.tsv |
| 4f | The figure 9.7·10^14 for the base-3 Wieferich search is not checked against its source | Check (P1 lane covers the bibliography) |
| 5 | The PDF metadata title was the old title | FIXED 2026-12-06 |
| 6 | Private paths in audit/writeouts/*.md, audit/p1/search-log.md:60, code/coset_count_census.py:2, code/cw121_81_orbit_valuations.py:1; PLAN.md is internal | Scrub; keep PLAN.md out of the public tree |
| 7a | "explicit objects that pass every test used here" is vague | Author-approved abstract; §9 says what the objects are. No change unless the author asks |
| 7b | §1 uses terms not yet defined (faithful character, principal value, …) | Add short glosses where cheap |
| 7c | Table 1 shading carries meaning through colour only | Cells also carry their labels; add "shading" to the caption key only if needed |
| D | One Type 3 font (F72, two glyphs, the itemize bullet) | Investigate and fix |
| D | The PDF text layer extracts the author name, ligatures and "Rifà" correctly | OK |

Fixes that touch `paper/main.tex` or `code/` wait until the proof and computation lanes finish, so that their line references stay valid.
