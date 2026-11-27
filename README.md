# Operational vs Semantic Equality

## A Machine-Checked Separation of Completion and Finite Attainment in the Gregory-Leibniz Construction of Pi

> **Public erratum — 26 November 2026 (V1.5.3):** The Gregory–Leibniz partial-sum definition in the subsection *Classical π and its limit are granted* is corrected from an upper summation index of `n-1` to `n`, consistently with the nonempty-stage convention and existing recurrence. See [ERRATA_V1_5_3.md](ERRATA_V1_5_3.md) and the [corrected LaTeX source](PAPER/OPERATIONAL_VS_SEMANTIC_EQUALITY_V1_5_3_ERRATUM_CORRECTED.tex). The erratum includes the original Lean definitions, exact rational and circumference recurrence proofs, and axiom-audit references. A [supplementary Lean module using the corrected paper indexing](CLASSICAL_ADVERSARIAL_BRIDGE/GregoryPaperIndexErratumV153.lean) and its [axiom audit](CLASSICAL_ADVERSARIAL_BRIDGE/AuditGregoryPaperIndexErratumV153.lean) are provided ([scoped HARDPASS verified](ERRATA_V1_5_3_VERIFICATION.md)). The archived PDF and original LaTeX remain unchanged; read the PDF together with the erratum.

## Publication and DOI

**Zenodo record:** https://zenodo.org/records/22054459  
**DOI:** https://doi.org/10.5281/zenodo.22054459  
**Version:** 1.5.3  
**Publication date:** 2026-08-22  
**Paper license:** CC BY 4.0

Recommended citation:

> Eduardo Martinez Dammroze (2026). *Operational vs Semantic Equality: A Machine-Checked Separation of Completion and Finite Attainment in the Gregory-Leibniz Construction of Pi*. Version 1.5.3. Zenodo. https://doi.org/10.5281/zenodo.22054459

The GitHub repository and the exact `v1.5.3` release are recorded in Zenodo as supplementary formal-source identifiers.

### Headline

**Completion is not a finite-witness extractor.**

The claim is deliberately narrower than "pi does not close."

The completed classical Euclidean identity

    G_r(2*pi*r) = G_r(0)

is granted.

The finite core proves that the paper's local full-tail zero
criterion does not universally entail a finite exact-zero witness.

The classical adversarial layer additionally proves:

    Real.mk(G) = pi

while:

    for every finite n, G_n != pi

and, for nonzero radius, no nonempty finite Gregory traversal stage
returns exactly to its starting point.

The publication does not claim inconsistency of classical real
analysis, nonexistence of traditional real pi, or failure of the
completed Euclidean circle to close.

Formal inventory:

- 62 finite-core Lean modules
- 8 classical adversarial Lean modules
- 70 Lean modules in the archived release (excluding the supplementary erratum adapter and audit)
- NPi is not used

Final TeX SHA-256:

    7a0f939392ff82cce0c1220440fced23110396d50298a3c24b21929cc1b1d3e9

Final PDF SHA-256:

    b62389205b3760a21a5d768aaa6eee27f41d26ba5f2eacdcdfb6da9acaf6986c


## GitHub Actions verification — HARDPASS_V153_ORIGINAL_REPLAY_SCOPE

The scoped replay completed successfully. See [permanent verification record](ORIGINAL_V153_REPLAY_VERIFICATION.md) and [execution logs](https://github.com/dammroze/operational-vs-semantic-equality/actions/runs/45921539130). The immutable V1.5.3 release: 70 Lean files (62 finite, 8 classical), including 33 audit files. All 70 source hashes matched the historical manifest. This run is separate from the four-declaration erratum audit.
