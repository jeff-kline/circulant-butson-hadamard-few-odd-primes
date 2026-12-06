# Candidate verification

**Paper.** Build with GNU make and pdfLaTeX by running `make paper` in the repository root. The build runs two TeX passes with a fixed timestamp. It fails on any LaTeX warning, overfull box or unresolved reference, and it is byte-reproducible: two consecutive builds gave the same PDF.
- Candidate source SHA-256: `ccb64598895e2e56d6c249e066a8d646bac349dee2330c5db1249dcbd7a562ef`.
- Candidate PDF SHA-256: `26289c17e4b341993852a9555ef04436cb643c2bb7e7be74cf2910ae2e9d60d7`.
- The PDF has 26 pages, and every embedded font is Type 1.
- The reference build used pdfTeX 1.40.22 (TeX Live 2021, MacPorts 2021.58693_2) and GNU Make 3.81.

**Computations.** `make verify PY=/path/to/python` reruns the 28 scripts listed in `code/checks.tsv`, each under `python -I`, and compares each output byte for byte with its pinned log in `evidence/`. On the candidate tree it printed `ALL MATCH`. The reference run used Python 3.9.6 with NumPy 2.0.2, SymPy 1.14.0 and mpmath 1.3.0, on one core, in under two minutes.
- Six of these computations enter proofs: `largest_prime_8m.py`, `one_way_check.py`, `bounded-entry-all-a-check.py` (the sieve for Theorem 3(v)), `status_table_counts.py`, `radical_supports_check.py` and `prime_pair_911_check.py`.
- Each of these asserts its conclusions instead of only printing them. The others confirm statements independently or check the examples of Section 9.

**Audit.** The six audit lanes of round 1 examined the manuscript as it stood on 6 December 2026, during and just before the fixes listed in the [audit summary](audit/reports/round1-summary-2026-12-06.md). After those fixes the source changed in the following ways, and none of these changes alters a theorem statement:
- the Leung–Chue–Zhao citation;
- version 0.1.0 on the title page;
- the sentence on the Lean formalization in §10;
- one script whose output had trailing spaces (`largest_prime_8m.py`), with its log regenerated.

**Lean.** The Lean 4 formalization of Lemma 3.2 and Steps 1–2 of Theorem 2(a) is in the separate repository `jeff-kline/circulant-butson-hadamard-few-odd-primes-lean`, which is private for now.
- At commit `323f7ee`, GitHub Actions run 47683394145 built it, and `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound` for those declarations.
- The main statements of Theorem 2 are stated there with `sorry`.

**Manifest.** `MANIFEST.sha256` lists the SHA-256 of every tracked file except itself.
