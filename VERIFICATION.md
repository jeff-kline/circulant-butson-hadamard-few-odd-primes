# Candidate verification

**Paper.** Build with GNU make and pdfLaTeX by running `make paper` in the repository root. The build runs two TeX passes with a fixed timestamp. It fails on any LaTeX warning, overfull box or unresolved reference, and it is byte-reproducible: two consecutive builds gave the same PDF.
- Candidate source SHA-256: `2d1d128a555f1f42a8d0df879322229fe11353a175e878c70bec94bd9a6c4618`.
- Candidate PDF SHA-256: `1dc2e29d89e3fd122f449ae4a48d2b41e761f7c9185b838c2647914df25e3584`.
- The PDF has 26 pages, and every embedded font is Type 1.
- The reference build used pdfTeX 1.40.22 (TeX Live 2021, MacPorts 2021.58693_2) and GNU Make 3.81.

**Computations.** `make verify PY=/path/to/python` reruns the 28 scripts listed in `code/checks.tsv`, each under `python -I`, and compares each output byte for byte with its pinned log in `evidence/`. On the candidate tree it printed `ALL MATCH`. The reference run used Python 3.9.6 with NumPy 2.0.2, SymPy 1.14.0 and mpmath 1.3.0, on one core, in under two minutes.
- Six of these computations enter proofs: `largest_prime_8m.py`, `one_way_check.py`, `bounded-entry-all-a-check.py` (the sieve for Theorem 3(v)), `status_table_counts.py`, `radical_supports_check.py` and `prime_pair_911_check.py`.
- Each of these asserts its conclusions instead of only printing them. The others confirm statements independently or check the examples of Section 9.

**Audit.** The six audit lanes of round 1 examined the manuscript as it stood on 6 December 2026, during and just before the fixes listed in the [audit summary](audit/reports/round1-summary-2026-12-06.md). After those fixes the source changed in the following ways, and none of these changes alters a theorem statement:
- the Leung–Chue–Zhao and Leung–Schmidt–Zhao citations;
- version 0.1.0 on the title page;
- the sentence on the Lean formalization in §10, which points to `lean/`;
- one script whose output had trailing spaces (`largest_prime_8m.py`), with its log regenerated.

**Lean.** The Lean 4 formalization of Lemma 3.2 and Steps 1–2 of Theorem 2(a) is in [`lean/`](lean/). It was developed in a separate private repository and copied here unchanged at that repository's commit `e9a0220`.
- In that repository, GitHub Actions run 47683394145 built commit `323f7ee`. The Lean sources at `e9a0220` are identical to those at `323f7ee`; the later commits changed only documentation and the license.
- In this repository, GitHub Actions builds the `CBH` target on every push that touches Lean inputs. `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound` for those declarations.
- The main statements of Theorem 2 are stated there with `sorry`.

**Manifest.** `MANIFEST.sha256` lists the SHA-256 of every tracked file except itself.
