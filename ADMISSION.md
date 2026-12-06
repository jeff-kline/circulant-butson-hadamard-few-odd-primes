# Release candidate, v0.1.0

**Verdict: NOT YET ADMITTED.** The author approved the abstract and the README introduction on 6 December 2026. No version DOI has been assigned.

| Gate | Private candidate status |
|---|---|
| P1, prior work | The searches on 6 December 2026 covered arXiv, Hexagon, aiXiv, Zenodo, GitHub (repositories and code) and the web. They found no earlier statement of Theorems 1 to 5 or of the results of Section 8. The closest work is credited in the paper: Turyn; Bailera, Borges and Rifà; the acprk Lean development; Schmidt's field descent; Leung and Schmidt's coefficient-orbit lemma; and OpenAI's odd-prime comparison. Four sources could not be read: Arasu, de Launey and Ma (2002); Ma and Ng (2009); Schmidt's LNM 1797; and Leung, Chue and Zhao (2025), which treats cyclic Butson matrices of order $2p$. The priority of the column lemma, of the partial AM–GM step, and of Theorem 2(a) for $b\ge3$ at prime $m$ is therefore unchecked against those sources. The final rescan on 6 December 2026, after the candidate commit, found nothing new. [Prior-art search](audit/p1/search-log.md) |
| A1, claims and proof | Six fresh Claude agents audited the candidate in parallel, read-only. Three checked the proofs of Sections 2–8 step by step, one the computations, one the prior work and bibliography, and one the claims, rendering and privacy. None found a broken proof. The root agent filled two gaps and added one missing hypothesis, all recorded in the audit summary. These are same-platform AI checks, not peer review. The author approved the abstract and README introduction on 6 December 2026. [Audit](audit/README.md) |
| R1, reproducibility and stewardship | The [verification record](VERIFICATION.md) gives the build, the hashes and the replay of all 28 scripts. The intended archive route is the GitHub–Zenodo integration used for the predecessors. The tag, the GitHub Release, the archive and any site entry each await the author's approval. |

Independent expert review is pending. A Lean 4 formalization of Lemma 3.2 and Steps 1–2 of Theorem 2(a) is in [`lean/`](lean/). It is optional and does not gate the release.
