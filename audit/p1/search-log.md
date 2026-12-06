# Prior-work search log

Each search is logged with its date and query. "NOT PERFORMED" marks a search that failed. It is not evidence of absence.

## GitHub (root agent, 6 December 2026)

### `gh search code`

| Query | Relevant hits | Verdict |
|---|---|---|
| "perfect quaternary sequence" | dblp entries only; `Heman10x-NGU/solved-conjectures-H` (quaternion, unrelated) | none |
| "circulant butson hadamard" | `google-deepmind/formal-papers` CirculantHadamard.lean; `drakestapleton/omega-principia` (2-circulant BH(2m,6)); `omar7550/butson-bh-19-15-nonexistence`; `qedavid/solverz` (signed difference sets) | read below |
| "butson hadamard circulant lean" | none | |
| "Arasu de Launey Ma circulant" | none | |
| "quaternary perfect sequence nonexistence" | none | |
| "BH(n,4) circulant" | none | |
| "quaternary circulant" | none | |
| "perfect quaternary" | dblp only | none |
| "Butson Hadamard BH(n,4)" | none | |
| "group invariant Butson" | an RSS archive, a corpus file, a site post | none on circulant BH(n,4) |
| "circulant complex Hadamard quaternary" | none (rerun 6 Dec after rate limit) | none |
| "Do Duc conjecture" | none (rerun 6 Dec after rate limit) | none |
| "perfect quaternary sequences Lean" | none | none |
| "BH(4m,4)" | none | none |

### `gh search repos`

| Query | Relevant hits |
|---|---|
| "butson hadamard" | `acprk/butson-hadamard-prime-once` (2026-10-10, cited); `zblore/butson-hadamard-lean` (Butson's p∣n); `yooeonwoo/butson-hadamard-lean` (p∣n; no H(3,15)); `omar7550/butson-bh-19-15-nonexistence`; `chengyiinong/BH-C_5-C_5-12-Classification` |
| "circulant hadamard" | `teobanica/040` (5 Dec 2026, survey); `TomasOrtega/circulant-Hadamard` (SAIR Mathathon 76, report on the real case); `0thernes/barker-hadamard-frontier` (Barker) |
| "perfect quaternary", "quaternary sequences" | none |
| "perfect sequences" | `stblake/psf` (2019 finder); `QwersykBot/perfect-sequence-covering-bound` (covering arrays, unrelated) |

### Files read
- `google-deepmind/formal-papers` `PaperLib/LinearAlgebra/Matrix/CirculantHadamard.lean`:
  - circulant BH(n,n) ↔ bent vectors;
  - Craigen–Kharaghani finite-order obstruction;
  - Ryser reduced to an abelian bent root property;
  - orders 2 and 3.
  - Nothing on BH(n,4). No overlap.
- `drakestapleton/omega-principia` `GeneralBH2CTheorem.lean`: 2-circulant BH(2m,6) sufficiency identities. No overlap.
- `teobanica/040` (T. Banica with Opus 5.5, "Circulant Hadamard matrices, old and new", December 2026), read through `040.tex`:
  - It surveys Turyn self-conjugacy, Schmidt field descent and the OpenAI proof.
  - It tabulates exhaustive counts of circulant Butson rows with h₀ = 1 for N ≤ 10 and q ≤ 8. Its q=4 column (2, 0, 8, 0, 0, 0, 32, 0, 0 at N=2..10) agrees with `evidence/pq_exhaust.log`; its N=4, q=8 count 16 agrees with `evidence/butson_2m_search.log`.
  - It states no nonexistence result for circulant BH(n,4) beyond the small counts, nothing on lengths 2m, 4m or 8m, and nothing on Wieferich conditions.
  - Its new results concern cyclic roots, spin models, two-valued matrices and almost Hadamard matrices.
  - Verdict: no overlap. Cite as a recent survey, and note that the counts agree.
- `TomasOrtega/circulant-Hadamard`: competition report on the real conjecture. Not read further, since its README restricts it to the real case. INFERENCE, to confirm.
- Zenodo record 24572638 (Claude F and T. Banica, "Arithmetic aspects of complex Hadamard matrices", 26 Nov 2026), cited by the survey: read the description via the Zenodo API. It treats Weil numbers and abelian varieties at prime order, Fourier-equivalent matrices and McNulty–Weigert matrices. Nothing on circulant BH(n,4). No overlap.

## Other corpora (delegated lane, 6 December 2026)
Full log: [scan-2026-12-06.md](scan-2026-12-06.md). The corpora searched were arXiv, aiXiv, Hexagon, Zenodo, and OpenAlex citing works of ADM 2002, Do Duc 2020, BBR 2021 and Ma–Ng 2009. No source states Theorems 1–5 or their equivalents.

Root follow-up on the same day:
- arXiv 2611.39328 (Leung, Schmidt et al., 29 Nov 2026): classifies circulant Butson matrices of odd order $p^2$. It does not overlap the results here.
- Parraud 2001 (LNCS 2260, DOI 10.1007/3-540-45624-4_22): the Springer page returned only a short page with no abstract. Full text NOT PERFORMED. It must be read before tagging.

## Sources supplied by the author (6 December 2026)
Saved locally by the author; not distributed.

- **Parraud 2001**, AAECC-14, LNCS 2227, pp. 210–218. Only pp. 210–211 were available (PARTIAL).
  - The pages read contain the conjecture (perfect quaternary sequences exist only at periods 4, 8, 16) and a counting identity on the symbol frequencies (Theorem 2.1).
  - Ding et al., as reported in the earlier notes, describe the paper as giving necessary conditions only.
  - Indirect evidence: Arasu's 2010 survey still lists 260 = 4·65, 340 = 4·85 and 468 = 4·117 as open. Theorem 2(b) excludes all three. So no source before 2010 known to Arasu, Parraud included, excluded every length 4m.
  - Verdict: no overlap found in the pages read; pp. 212–218 unread.
  - The paper now cites Parraud for the conjecture.
- **Leung–Schmidt**, JCTA 139 (2016), the published version: Lemma 5.2 keeps its number and statement (orbit map k(i) ≡ ti mod r). The credit in the paper stands.
- **Keller–Richstein**, Math. Comp. 74 (2005):
  - §1 and §4 list the pairs (3,1006003), (5,1645333507), (5,188748146801), (83,4871), (2903,18787) and (911,318917).
  - §4 reports no further pair with a < 10^6, p < max(10^11, a²).
  - Remark 7.3 now cites this bound and no longer cites OEIS.
- **Not available to the author:** Arasu–de Launey–Ma 2002, Ma–Ng 2009, Leung–Schmidt 2005. P1 stays PARTIAL for the priority of the column lemma and the coset count. Schmidt LNM 1797 was not supplied either.

## Rescan, 6 December 2026 (audit lane P1)

The P1 lane reran arXiv, Hexagon, GitHub (repos and code), Zenodo and web searches on 6 December 2026. The queries and the results are in [../reports/round1-summary-2026-12-06.md](../reports/round1-summary-2026-12-06.md). No source states Theorems 1–5 or the results of Section 8. Lemma 8.7 is presented as elementary.

Leung, Chue and Zhao, *On vanishing sums and cyclic Butson matrices*, Des. Codes Cryptogr. 93 (2025) 5143–5157 (DOI 10.1007/s10623-025-01723-8), could not be read. The publisher's page requires sign-in, the author does not have access, no arXiv version exists, and Crossref and Semantic Scholar carry no abstract. Secondary descriptions say it treats Butson matrices over groups of prime order and cyclic Butson matrices of order $2p$. That is close to Theorem 2(a) with $m=p$. The paper cites it as related work without describing its content. The novelty of Theorem 2(a) for $b\ge3$ at prime $m$ is therefore unchecked against this source.

Arasu, de Launey and Ma (2002), Ma and Ng (2009), and Schmidt's LNM 1797 remain unread (paywalled). They bear on the priority of the column lemma (Lemma 4.1) and of the partial AM–GM version in Proposition 6.1. Arasu's survey, Lemmas 4.8–4.10, does not contain the column lemma.

## Final rescan before publication, 6 December 2026

The root agent reran the searches after the candidate commit `44b8a9f`.

- **arXiv**, newest first:
  - Queries: "perfect quaternary"; "circulant" and "Butson"; "circulant complex Hadamard"; "circulant Hadamard"; "field descent" in abstracts; "quaternary sequence" with "autocorrelation" and "nonexistence".
  - New relevant items: none. The most recent related preprints are 2611.39328 (Leung, Schmidt and Zhao, order $p^2$; odd order, so it does not bear on $h=4$) and 2511.11230 (Czifra, Matolcsi and Szöllősi). Both were already recorded above.
- **Hexagon**, RSS feed of all deposits (50 items, through 6 December 2026):
  - Matching items: 2612.00559 (signed Hadamard blocks, real case) and 2612.00522 (Landau–Siegel zeros).
  - Neither bears on circulant Butson matrices. The Banica survey (2612.00493) was read earlier.
- **GitHub repositories** ("circulant butson", "perfect quaternary", "butson hadamard", "circulant hadamard", by last update):
  - New items: none beyond those recorded above.
  - `TomasOrtega/circulant-Hadamard` (last push 5 December 2026) has no code hits for "butson" or "quaternary", which confirms the earlier inference that it treats only the real case.
  - `teobanica/040` was last pushed on 5 December 2026, before the earlier read.
- **GitHub code** ("perfect quaternary"): no relevant hits.
- **Zenodo** ("circulant" and "Butson" or "quaternary", most recent first):
  - Matching records: 24851265 (the Banica survey, already read), and a series of 2–3 December 2026 records on constructions of $BH(n,6)$ and $BH(38,10)$ and on 2-circulant parity.
  - None treats circulant $BH(n,4)$.

Verdict: no anticipation of Theorems 1–5 or of the results of Section 8. The four unread sources listed above remain unread.
