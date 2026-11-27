# Erratum — Version 1.5.3

**Date:** 26 November 2026  
**Affected publication:** Version 1.5.3 (Scope-Hardened Publication Final), [Zenodo DOI 10.5281/zenodo.22054459](https://doi.org/10.5281/zenodo.22054459).

## 1. Location and mathematical correction

In the subsection **Classical $\pi$ and its limit are granted** of the archived manuscript, the displayed definition of the Gregory–Leibniz partial sum contains an off-by-one indexing error.

**As printed (incorrect for the stated nonempty-stage convention):**

$$
P_n=4\sum_{i=0}^{n-1}\frac{(-1)^i}{2i+1}.
$$

**Corrected definition:**

$$
\boxed{P_n=4\sum_{i=0}^{n}\frac{(-1)^i}{2i+1}.}
$$

For every natural index $n\geq 0$, stage $n$ contains $n+1$ terms. In particular, $P_0=4$, $P_1=8/3$, and $P_2=52/15$. The former expression is a valid alternative convention when indexed by the number of terms, but is inconsistent with the zero-based nonempty-stage convention used in this manuscript.

## 2. Consistency with the existing recurrence

Subtracting consecutive corrected sums gives

$$
\Delta\pi_n=P_{n+1}-P_n=\frac{4(-1)^{n+1}}{2n+3}\neq0.
$$

For a nonzero radius $r$, with $C_n=2rP_n$,

$$
\Delta C_n=C_{n+1}-C_n=\frac{8r(-1)^{n+1}}{2n+3}\neq0.
$$

These are the recurrence relations already stated in the archived manuscript. The corrected indexing also agrees with its translation from the Lean term-count convention: the paper stage $P_n$ corresponds to the rational stage `gregoryPartialQ (n+1)`. See [ClassicalEuclideanGregoryStageBridge.lean](CLASSICAL_ADVERSARIAL_BRIDGE/ClassicalEuclideanGregoryStageBridge.lean), including `gregory_partial_q_stage_recursion`.

The classical limit $\lim_{n\to\infty}P_n=\pi$ and $\lim_{n\to\infty}C_n=2r\pi$ are unchanged. The nonzero successive correction proves non-stabilisation of consecutive stages, not by itself non-attainment of the limit; the separate classical irrationality argument establishes non-attainment for finite rational Gregory stages.

## 3. Scope and provenance

This is a correction of the mathematical notation in the public V1.5.3 manuscript, not a change to the Gregory–Leibniz series or to its classical limit. No Lean source or theorem statement has been changed by this erratum. No new kernel run is claimed here.

- [Corrected V1.5.3 LaTeX source](PAPER/OPERATIONAL_VS_SEMANTIC_EQUALITY_V1_5_3_ERRATUM_CORRECTED.tex) — only the erroneous summation bound is changed.
- [Original archived PDF](PAPER/OPERATIONAL_VS_SEMANTIC_EQUALITY_V1_5_3_SCOPE_HARDENED_FINAL.pdf) and [original archived LaTeX](PAPER/OPERATIONAL_VS_SEMANTIC_EQUALITY_V1_5_3_SCOPE_HARDENED_FINAL.tex) — preserved for release provenance. Read the archived PDF together with this erratum.
- The original version-specific DOI and release history remain unchanged. The corrected source is a post-release erratum copy; no corrected PDF build is included in this update.
