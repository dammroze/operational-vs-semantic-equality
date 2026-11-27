# Changelog

All notable publication and formal-development changes are recorded
here.

The project follows immutable-release provenance: frozen releases are
not rewritten after promotion.

## [1.5.3] — Public erratum (2026-11-26)

- Corrected the upper bound of the displayed Gregory–Leibniz partial sum from `n-1` to `n` in the subsection *Classical π and its limit are granted*, in accordance with the existing nonempty-stage convention and recurrence.
- Added [ERRATA_V1_5_3.md](ERRATA_V1_5_3.md) and a [corrected LaTeX copy](PAPER/OPERATIONAL_VS_SEMANTIC_EQUALITY_V1_5_3_ERRATUM_CORRECTED.tex).
- Incorporated verbatim excerpts of the existing Lean definitions and recurrence proofs, with commit-pinned source links and the original axiom-audit queries, in the public erratum.
- Added the supplementary [paper-index Lean adapter](CLASSICAL_ADVERSARIAL_BRIDGE/GregoryPaperIndexErratumV153.lean) and [axiom-audit module](CLASSICAL_ADVERSARIAL_BRIDGE/AuditGregoryPaperIndexErratumV153.lean). These express the corrected inclusive indexing and reuse the original recurrence proofs; fresh compilation and all four axiom queries completed successfully in [GitHub Actions](https://github.com/dammroze/operational-vs-semantic-equality/actions/runs/45920785732). See the [scoped verification record](ERRATA_V1_5_3_VERIFICATION.md).
- Preserved the archived V1.5.3 PDF, original LaTeX, DOI, release history, and all original Lean sources. The subsequent CI run verifies only the supplementary erratum, not the full archived development.

## [1.5.3] - Semantic

### Scope-Hardened Publication Final

Canonical publication title:

**Operational**

Canonical headline:

**Completion is not a finite-witness extractor.**

The final publication framing makes explicit that the machine-checked
counterexample concerns the implication from semantic completion or
semantic equality, by itself, to a finite terminal witness in the
generating process.

It does not claim:

- inconsistency of classical real analysis;
- nonexistence of traditional real pi;
- failure of completed classical Euclidean closure;
- that convergence-versus-attainment is itself a new mathematical
  observation;
- that a richer formalism could not explicitly carry additional finite
  witness data.

### Added in the V1.5.3 formal chain

- finite Euclidean return-to-start barrier for nonempty finite
  Gregory-generated stages at nonzero radius;
- explicit host-metatheory/object-level-finiteness boundary;
- concrete Mathlib completion provenance;
- simultaneous formal comparison

  `Real.mk(G) = pi`

  with

  `for every finite n, G_n != pi`.

### Publication hardening

- title changed from the earlier ultrafinitary/pi-centered framing to
  an operational-versus-semantic equality framing;
- abstract foregrounds the exact negative-scope claims;
- Introduction begins with the foundational completion/attainment
  distinction;
- Conclusion states the surviving theorem scope explicitly;
- machine-style `FINAL_STATUS` flags are identified as scoped audit
  records rather than global metaphysical assertions;
- Mathlib dependencies `propext`, `Classical.choice`, and `Quot.sound`
  are reported as external dependencies of the classical comparison
  layer, not identified as a theorem-level unique source of actual
  infinity.

### Formal inventory

- 62 finite-core Lean modules;
- 8 classical adversarial bridge modules;
- 70 active Lean modules total;
- no Lean source modified by the final publication-framing passes;
- NPi is not used in this publication.

### Canonical publication hashes

TeX SHA-256:

`7a0f939392ff82cce0c1220440fced23110396d50298a3c24b21929cc1b1d3e9`

PDF SHA-256:

`b62389205b3760a21a5d768aaa6eee27f41d26ba5f2eacdcdfb6da9acaf6986c`

## [1.5.2]

Foundational publication baseline preceding the V1.5.3 adversarial
hardening.

V1.5.2 introduced no new formal theorem. Its role was publication
integration, scope control, and consolidation of the existing formal
chain before the V1.5.3 additions.

## Earlier development

Earlier frozen checkpoints remain preserved in the project's
`FROZEN_CHECKPOINTS` provenance chain. They are historical
checkpoints, not the current canonical publication.


## GitHub Actions verification — HARDPASS_V153_ORIGINAL_REPLAY_SCOPE

The scoped replay completed successfully. See [permanent verification record](ORIGINAL_V153_REPLAY_VERIFICATION.md) and [execution logs](https://github.com/dammroze/operational-vs-semantic-equality/actions/runs/45921539130). The immutable V1.5.3 release: 70 Lean files (62 finite, 8 classical), including 33 audit files. All 70 source hashes matched the historical manifest. This run is separate from the four-declaration erratum audit.
