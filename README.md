# Circulant Butson Hadamard matrices BH(n,4) with few odd prime factors

Jeffery Kline

**Status: version 0.1.0 admitted 6 December 2026.** Independent expert review is pending. [Tagged preprint](https://github.com/jeff-kline/circulant-butson-hadamard-few-odd-primes/releases/tag/v0.1.0) · [Version DOI](https://doi.org/10.5281/zenodo.24901975) · [All versions](https://doi.org/10.5281/zenodo.24901974) · [Admission record](ADMISSION.md)

A perfect quaternary sequence of length $n$ is a sequence of $n$ fourth roots of unity whose periodic autocorrelation vanishes at every nonzero shift. Equivalently, it is the first row of a circulant Butson Hadamard matrix $BH(n,4)$. Such sequences exist at lengths 1, 2, 4, 8 and 16, and it is conjectured that there are no others. We prove this for every length with at most one distinct odd prime factor, and for every length $4m$ with $m$ odd.

Further results, under arithmetic conditions on the primes, exclude many lengths with two or more odd prime factors; the list below states them. Together they prove the conjecture for every length up to $10^7$. We also give explicit objects that pass every test used here.

## What is new

Turyn excluded the lengths $2^a$ with $a\ge5$ and the lengths $2p^e$. Bailera, Borges and Rifà excluded every length $2m$ with $m>1$ odd. A Lean development by acprk excludes every length divisible by an odd prime exactly once. Field descent and self-conjugacy, due to Schmidt, Leung and Schmidt, Arasu, de Launey and Ma, Ma and Ng, and Do Duc and Schmidt, exclude many further lengths, one length or one family at a time. In September 2026 OpenAI released a proof of the real circulant Hadamard conjecture; it compares character values on each odd cyclic Sylow subgroup.

1. **One odd prime (principal result, Theorem 1).** There is no perfect quaternary sequence of length $2^a p^e$ for an odd prime $p$ and $e\ge1$. So the conjecture holds for every length with at most one distinct odd prime factor.
2. **Length $4m$ and Butson matrices of length $2m$ (Theorem 2).** For odd $m>1$ there is no perfect quaternary sequence of length $4m$. There is also no circulant $BH(2m,2^b)$ for any $b\ge2$; for $b=2$ this is the result of Bailera, Borges and Rifà. For length $4m$ the new step is 2-adic: a local ring at $1+i$ that contains every nonprincipal normalized factor but not the principal one.
3. **Two odd primes (Theorem 3).** Let $n=2^a p^e q^f$ with $e,f\ge2$. There is no perfect quaternary sequence of length $n$ when $a\le2$, when a prime at least 5 among $p$ and $q$ descends in $n$, when $a\le6$ and either prime descends, and in three further cases listed in the paper. Section 1 of the paper defines "descends".
4. **The largest prime at $2$-part 8 (Theorem 4 and Proposition 7.2).** A perfect sequence of length $8m$ needs $q^{p-1}\equiv 1\pmod{p^e}$, where $p^e$ is the exact power of the largest prime $p$ dividing $m$ and $q<p$ is some prime dividing $m$. It also needs $e\ge2$ and $p\ge11$. With two odd primes, the congruence must hold in both directions at the full prime powers.
5. **Lengths $8m$ below $10^7$, and one more (Theorem 5 and Proposition 8.11).** There is no perfect quaternary sequence of length $8m\le 10^7$ for odd $m>1$. The proof is a table of 22 lengths, each excluded by an earlier result. The known pairs of primes that satisfy both congruences leave one length, $8\cdot 911^2\cdot 318917^2$. Proposition 8.11 excludes it with an integral normalization and a trace count.
6. **Every length up to $10^7$ (Corollaries 8.8 and 8.9).** Propositions 8.2 and 8.6 exclude the lengths $2^a3^b5^c7^e$ with $a\ge4$ and $2^a3^b5^c11^e$ with $a\ge2$, where $b,c,e\ge2$. The second uses a new single-coset criterion at a ramified prime (Proposition 8.5). A descent count, once it succeeds, holds for all larger exponents (Lemma 8.7), so every length $2^am$ with $a\ge4$ whose odd part has at least three primes, each squared, with product at most 790, is excluded. With the theorems above, no length up to $10^7$ other than 1, 2, 4, 8 and 16 is left.
7. **Where the method stops (Section 9).** We give explicit objects that pass every test used here.

The descent lemma is Schmidt's. The way a moved prime permutes occupied cosets (Lemma 6.3) adapts Leung and Schmidt's anti-field-descent argument. The comparison at odd primes is OpenAI's, used without change. Lemma 4.8 is the cyclic case of acprk's theorem, with a short proof. The averaging step in Proposition 6.1 is the arithmetic–geometric mean bound for Cassels' function, as in Leung and Schmidt's work. Lemma 8.7 is an elementary property of multiplicative orders. Leung, Schmidt and Zhao ([arXiv:2611.39328](https://arxiv.org/abs/2611.39328)) also combine a local ring with field descent, to classify the circulant Butson matrices of order $p^2$. The search through 6 December 2026 found no earlier statement of Theorems 1 to 5 or of the results in Section 8. [Prior-art search](audit/p1/search-log.md)

## Earlier work and scope

Arasu, de Launey and Ma studied circulant complex Hadamard matrices systematically, and Bailera, Borges and Rifà attribute the conjecture to them. Arasu's survey lists the orders up to 1000 that were open in 2010. Banica's December 2026 survey covers the circulant Butson case; its exhaustive counts at small orders agree with ours. Do Duc's conjecture on group-invariant Butson Hadamard matrices contains this one as the case $h=4$.

The conjecture remains open in general. The open lengths include $8p^eq^f$ with two odd primes (the open problem at the end of Section 9), lengths with two odd primes and $2$-part at least 16 at which neither prime descends, and lengths with three or more odd primes outside the families of Section 8. None of them lies below $10^7$ (Corollary 8.9). Section 9 gives flat integral rows with zero entries that satisfy several of our structural lemmas, so those lemmas alone cannot settle the conjecture.

## Paper and verification

[Paper](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Computations](code/checks.tsv) · [Verification](VERIFICATION.md) · [Audit](audit/README.md)

| Claim | Status |
|---|---|
| Theorem 1, one odd prime | Proved on paper |
| Theorem 2, lengths $4m$ and $BH(2m,2^b)$ | Proved on paper |
| Theorem 3, two odd primes | Proved on paper, with a certified sieve for case (v) |
| Theorem 4, largest prime at $2$-part 8 | Proved on paper |
| Proposition 7.2, the one-way branch | Proved on paper, with a certified computation |
| Theorem 5, lengths $8m\le 10^7$ | Proved on paper, with a certified enumeration |
| Proposition 8.11, length $8\cdot 911^2\cdot 318917^2$ | Proved on paper, with a certified computation |
| Corollary 8.8, odd primes with product at most 790 | Proved on paper, with a certified computation |
| Corollary 8.9, every $n\le 10^7$ | Proved on paper, with a certified computation |
| Examples in Section 9 | Computation, except the 911/318917 values, which are proved by hand |
| Lemma 3.2 and Steps 1–2 of Theorem 2(a) | Also formalized in Lean 4 in [`lean/`](lean/); Theorem 2 itself is not yet formalized |

Run `make paper` to rebuild the paper. Run `make verify PY=/path/to/python` to rerun every script listed in `code/checks.tsv` and compare it byte for byte with `evidence/`. This needs Python 3.9 or later with the packages in `code/requirements.txt`, and takes under two minutes on one core. AI assisted the derivations, checks and exposition under the author's direction. The checks are process-separated AI reviews, not peer review.

The repository is licensed under GPL-3.0-only.

## Citation

Jeffery Kline. *Circulant Butson Hadamard matrices* $BH(n,4)$ *with few odd prime factors*. Version 0.1.0, 6 December 2026. [DOI 10.5281/zenodo.24901975](https://doi.org/10.5281/zenodo.24901975)

[Citation metadata](CITATION.cff) · [Corrections and version history](CORRECTIONS.md)
