# Admission record

Current verdict: ADMITTED

Version 0.1.0 was released, archived and admitted on 6 December 2026 under the project's [public research standard](https://jeff-kline.github.io/posts/research-program/index.html). Admission records the release checks below. Independent expert peer review and external certification of correctness remain outstanding.

| Gate | Decision and evidence |
|---|---|
| P1 · Prior work and credit | Pass. The closest work is credited in the paper: Turyn; Bailera, Borges and Rifà; the acprk Lean development; Schmidt's field descent; Leung and Schmidt's coefficient-orbit lemma; Cassels' function; and OpenAI's odd-prime comparison. Searches of arXiv, Hexagon, aiXiv, Zenodo, GitHub (repositories and code) and the web through 6 December 2026, including the rescan after the candidate commit, found no earlier statement of Theorems 1 to 5 or of the results of Section 8. Four sources could not be read: Arasu, de Launey and Ma (2002); Ma and Ng (2009); Schmidt's LNM 1797; and Leung, Chue and Zhao (2025). The priority of the column lemma, of the partial AM–GM step, and of Theorem 2(a) for $b\ge3$ at prime $m$ is therefore unchecked against those sources. [Prior-art search](audit/p1/search-log.md) |
| A1 · Claims and proof | Pass. The author approved the abstract and the README introduction on 6 December 2026. Six fresh Claude agents audited the candidate in parallel, read-only. Three checked the proofs of Sections 2–8 step by step, one the computations, one the prior work and bibliography, and one the claims, rendering and privacy. None found a broken proof. The root agent filled two gaps and added one missing hypothesis, all recorded in the audit summary. These are same-platform AI checks, not peer review. [Audit](audit/README.md) |
| R1 · Reproducibility and archive | Pass. `make paper` rebuilds the reading copy with byte-identical output, and `make verify` replays all 28 scripts against their pinned outputs. The Lean build of `lean/` passed in GitHub Actions. The Zenodo file is byte-identical to GitHub's archive of the tag. The deployed Public Work entry links the canonical repository and the version DOI. [Verification](VERIFICATION.md) · [Site entry](https://jeff-kline.github.io/#project-circulant-butson-few-odd-primes) |

| Item | Verified value |
|---|---|
| Release | [v0.1.0](https://github.com/jeff-kline/circulant-butson-hadamard-few-odd-primes/releases/tag/v0.1.0) at [dd4fb2bb30c63f21e1d11d4ac23093f247caee61](https://github.com/jeff-kline/circulant-butson-hadamard-few-odd-primes/commit/dd4fb2bb30c63f21e1d11d4ac23093f247caee61) |
| Version DOI | [10.5281/zenodo.24901975](https://doi.org/10.5281/zenodo.24901975) |
| All-versions DOI | [10.5281/zenodo.24901974](https://doi.org/10.5281/zenodo.24901974) |
| Zenodo file | `jeff-kline/circulant-butson-hadamard-few-odd-primes-v0.1.0.zip`, 910838 bytes. [Public record](https://zenodo.org/records/24901975) |
| SHA-256 | `4639efdd777f3af92fdd8f7df23298049f983793d822a92dd473c6f65f390e5b` |
| Provider MD5 | `8c8137be84364a4c905a5c684cb0713a` |
| GitHub tag archive | Two downloads of the API zipball for `v0.1.0` were byte-identical to the Zenodo file. Its 165 files match `git archive v0.1.0`. |
| Lean build | [GitHub Actions run 47686978570](https://github.com/jeff-kline/circulant-butson-hadamard-few-odd-primes/actions/runs/47686978570) |
| Public Work listing | [Site commit 5efd55f](https://github.com/jeff-kline/jeff-kline.github.io/commit/5efd55f6262a4e136bebab94bc4427bb09586407) · [Successful Pages deployment](https://github.com/jeff-kline/jeff-kline.github.io/actions/runs/47687862421) |

Zenodo lists Jeffery Kline as the creator and GPL-3.0 as the licence, and classifies the repository snapshot as software, dated 6 December 2026. The tagged files retain their candidate wording. The default branch gives the active version DOI. [Version history](CORRECTIONS.md)
