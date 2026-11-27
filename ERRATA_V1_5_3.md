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

## 3. Existing Lean proof of the corrected indexing

The correction is supported by the original public V1.5.3 formal development, not by a newly introduced axiom or a new proof from a subsequent manuscript. The excerpts below reproduce the existing declarations verbatim (omitting their surrounding imports, namespace and section context). The linked complete modules are authoritative.

### 3.1. Definition and correspondence

Original source: [ClassicalEuclideanGregoryBridge.lean](https://github.com/dammroze/operational-vs-semantic-equality/blob/247e4dab47bd3c81f55d628368748d7a4314543b/CLASSICAL_ADVERSARIAL_BRIDGE/ClassicalEuclideanGregoryBridge.lean).

```lean
def leibnizPartialQ
    (n : ℕ) :
    ℚ :=

  ∑ i ∈ Finset.range n,
    (-1 : ℚ) ^ i /
    (2 * (i : ℚ) + 1)


def gregoryPartialQ
    (n : ℕ) :
    ℚ :=

  4 * leibnizPartialQ n
```

`Finset.range k` contains the natural indices 0 through k−1. Therefore `gregoryPartialQ (n + 1)` is precisely the corrected paper stage $P_n$, with indices 0 through n. The empty implementation stage `gregoryPartialQ 0` is not paper stage $P_0$.

### 3.2. Exact rational recurrence — existing Lean proof

Original source: [ClassicalEuclideanGregoryStageBridge.lean](https://github.com/dammroze/operational-vs-semantic-equality/blob/247e4dab47bd3c81f55d628368748d7a4314543b/CLASSICAL_ADVERSARIAL_BRIDGE/ClassicalEuclideanGregoryStageBridge.lean).

```lean
def gregoryNextCorrectionQ
    (n : ℕ) :
    ℚ :=

  ((-1 : ℚ) ^ (n + 1) * 4)
  /
  (2 * (n : ℚ) + 3)


theorem gregory_next_correction_q_denominator_form
    (n : ℕ) :

    gregoryNextCorrectionQ n
    =
    (
      (-1 : ℚ) ^ (n + 1) * 4
    )
    /
    (
      2 * ((n + 1 : ℕ) : ℚ) + 1
    ) := by

  unfold gregoryNextCorrectionQ

  congr 1

  push_cast

  ring


theorem gregory_partial_q_stage_recursion
    (n : ℕ) :

    gregoryPartialQ (n + 2)
    =
    gregoryPartialQ (n + 1)
    +
    gregoryNextCorrectionQ n := by

  unfold gregoryPartialQ leibnizPartialQ

  rw [
    show n + 2 = (n + 1) + 1 by omega,
    Finset.sum_range_succ
  ]

  rw [gregory_next_correction_q_denominator_form]

  ring
```

Under the paper convention, the two arguments `n + 2` and `n + 1` are respectively $P_{n+1}$ and $P_n$. The proof uses `Finset.sum_range_succ` to add exactly the next term. Thus the original formal recurrence supports the corrected inclusive summation bound.

### 3.3. Transfer to the real and circumference recurrences

From the same original module:

```lean
theorem gregory_next_correction_q_cast
    (n : ℕ) :

    (gregoryNextCorrectionQ n : ℝ)
    =
    gregoryCorrectionR n := by

  unfold
    gregoryNextCorrectionQ
    gregoryCorrectionR

  push_cast

  ring


/- ============================================================
   III. REAL GREGORY STAGE RECURSION
   ============================================================ -/


theorem gregory_partial_real_stage_recursion
    (n : ℕ) :

    gregoryPartialR (n + 2)
    =
    gregoryPartialR (n + 1)
    +
    gregoryCorrectionR n := by

  unfold gregoryPartialR

  rw [
    ← gregory_next_correction_q_cast n
  ]

  exact_mod_cast
    gregory_partial_q_stage_recursion n


/- ============================================================
   IV. CIRCUMFERENCE STAGE RECURSION
   ============================================================ -/


theorem finite_gregory_circumference_stage_recursion
    (r : ℝ)
    (n : ℕ) :

    finiteGregoryCircumference r (n + 2)
    =
    finiteGregoryCircumference r (n + 1)
    +
    classicalCircumferenceCorrection r n := by

  unfold
    finiteGregoryCircumference
    classicalCircumferenceCorrection

  rw [gregory_partial_real_stage_recursion]

  ring
```

### 3.4. Existing axiom audit

The original [AuditClassicalEuclideanGregoryStageBridge.lean](https://github.com/dammroze/operational-vs-semantic-equality/blob/247e4dab47bd3c81f55d628368748d7a4314543b/CLASSICAL_ADVERSARIAL_BRIDGE/AuditClassicalEuclideanGregoryStageBridge.lean) contains the following relevant queries:

```lean
#print axioms PiQuasiClassicalBridge.gregory_next_correction_q_denominator_form
#print axioms PiQuasiClassicalBridge.gregory_partial_q_stage_recursion
#print axioms PiQuasiClassicalBridge.gregory_next_correction_q_cast
#print axioms PiQuasiClassicalBridge.gregory_partial_real_stage_recursion
#print axioms PiQuasiClassicalBridge.finite_gregory_circumference_stage_recursion
```

These commands belong to the classical Mathlib comparison layer. Run the complete original audit module in its original Lean/Mathlib environment with its transitive imports available; these documentation excerpts are not standalone compilation units. No new kernel execution or new axiom-audit result is claimed by this erratum update.

### 3.5. Supplementary Lean module with explicit corrected paper indices

- [GregoryPaperIndexErratumV153.lean](CLASSICAL_ADVERSARIAL_BRIDGE/GregoryPaperIndexErratumV153.lean) defines the paper stage using `gregoryPartialQ (n + 1)` and states the inclusive finite sum and the exact recurrence in the paper convention. It also transports the existing circumference recurrence to the same convention.
- [AuditGregoryPaperIndexErratumV153.lean](CLASSICAL_ADVERSARIAL_BRIDGE/AuditGregoryPaperIndexErratumV153.lean) contains four axiom queries for the supplementary declarations.

The adapter reuses the existing public V1.5.3 proofs; the original term-count definitions and proofs are unchanged. The supplementary source and audit commands are supplied for reproducibility. The adapter was compiled and its four declarations audited successfully in GitHub Actions. See the [scoped verification record](ERRATA_V1_5_3_VERIFICATION.md) and [successful run](https://github.com/dammroze/operational-vs-semantic-equality/actions/runs/45920785732). The original machine-checked results are not contingent on this supplementary adapter.

## 4. Scope and provenance

This is a correction of the mathematical notation in the public V1.5.3 manuscript, not a change to the Gregory–Leibniz series or to its classical limit. No original Lean source or theorem statement has been changed by this erratum; the separately added paper-index adapter is supplementary. The subsequent GitHub Actions run verified the supplementary adapter only; see the [verification record](ERRATA_V1_5_3_VERIFICATION.md).

- [Corrected V1.5.3 LaTeX source](PAPER/OPERATIONAL_VS_SEMANTIC_EQUALITY_V1_5_3_ERRATUM_CORRECTED.tex) — only the erroneous summation bound is changed.
- [Original archived PDF](PAPER/OPERATIONAL_VS_SEMANTIC_EQUALITY_V1_5_3_SCOPE_HARDENED_FINAL.pdf) and [original archived LaTeX](PAPER/OPERATIONAL_VS_SEMANTIC_EQUALITY_V1_5_3_SCOPE_HARDENED_FINAL.tex) — preserved for release provenance. Read the archived PDF together with this erratum.
- The original version-specific DOI and release history remain unchanged. The corrected source is a post-release erratum copy; no corrected PDF build is included in this update.
