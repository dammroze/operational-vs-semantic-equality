# V1.5.3 erratum — scoped verification record

**Result:** `HARDPASS_V153_ERRATUM_SCOPE` — GitHub Actions job completed successfully.

**Date:** 2026-11-27 UTC (2026-11-26 in Brazil).  
**Executed commit:** `40cbee4c7bf940c6e0189fd3c8819b03670d8bcb`.  
**Run:** [45920785732](https://github.com/dammroze/operational-vs-semantic-equality/actions/runs/45920785732); job `140250780959`.  
**Workflow:** [exact executed version](https://github.com/dammroze/operational-vs-semantic-equality/blob/40cbee4c7bf940c6e0189fd3c8819b03670d8bcb/.github/workflows/v153-erratum-lean.yml).

Four local modules compiled successfully: the three existing classical dependency modules and the supplementary paper-index adapter. Four supplementary declarations were audited. The accepted dependency set for this classical layer is `propext`, `Classical.choice`, and `Quot.sound`; all four reports contain precisely this set. No `sorryAx` or unexpected axiom was accepted. This is not an axiom-free finite-core claim.

## Selected execution-log lines

The following are selected actual output lines, not the echoed workflow source:

```text
2026-11-27T01:08:03.5034440Z [AVANCO]=PUBLIC_SOURCE_CHECKOUT
2026-11-27T01:08:03.5045950Z 40cbee4c7bf940c6e0189fd3c8819b03670d8bcb
2026-11-27T01:08:03.6076930Z 5410ea6a3f10485689d96b74aa7c1accc886acc40ea6612a4c14bc015cb7f529  ./AuditGregoryPaperIndexErratumV153.lean
2026-11-27T01:08:03.6079690Z eedf3c37fb64157ffa26d1915b64a37bf5c9d2d1d95c7983f3f72e4e15dd3553  ./ClassicalEuclideanGregoryBridge.lean
2026-11-27T01:08:03.6083880Z 41fcc9fbc65e099d42aee09dc8c16e01e38ec7578b25c3d80e94a98db191d8e1  ./ClassicalEuclideanGregoryStageBridge.lean
2026-11-27T01:08:03.6086680Z e375a76ff01e280813d8a61eb9d98c4fd1a1fabb704f6307c886d271a2ec0e4b  ./ClassicalEuclideanTraversalStep.lean
2026-11-27T01:08:03.6114370Z 84aa22fa0f40ea5947c1ef638acf038d4800b488dffa7670d0440c720b3e3983  ./GregoryPaperIndexErratumV153.lean
2026-11-27T01:08:34.2416410Z Lean (version 4.33.0-rc1, arm64-apple-darwin24.6.0, commit 62eed1db4d67327ec8120be05f1a1b0847d74561, Release)
2026-11-27T01:08:34.3552050Z Lake version 5.0.0-src+62eed1d (Lean version 4.33.0-rc1)
2026-11-27T01:08:34.3613450Z 79d0395a1825a6264ad5d269e35e60537518955e
2026-11-27T01:08:34.3643600Z arm64
2026-11-27T01:09:46.2106190Z [AVANCO]=DEPENDENCIES_READY
2026-11-27T01:10:34.3068720Z [AVANCO]=COMPILED:ClassicalEuclideanGregoryBridge
2026-11-27T01:10:47.1417770Z [AVANCO]=COMPILED:ClassicalEuclideanTraversalStep
2026-11-27T01:10:58.3286110Z [AVANCO]=COMPILED:ClassicalEuclideanGregoryStageBridge
2026-11-27T01:11:08.7618220Z [AVANCO]=COMPILED:GregoryPaperIndexErratumV153
2026-11-27T01:11:17.6700320Z 'PiQuasiClassicalBridge.paper_gregory_q_inclusive_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-11-27T01:11:17.6751030Z 'PiQuasiClassicalBridge.paper_gregory_q_stage_recursion' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-11-27T01:11:17.6756750Z 'PiQuasiClassicalBridge.paper_gregory_q_explicit_recursion' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-11-27T01:11:17.6757900Z 'PiQuasiClassicalBridge.paper_gregory_circumference_stage_recursion' depends on axioms: [propext,
2026-11-27T01:11:17.6758420Z  Classical.choice,
2026-11-27T01:11:17.6759050Z  Quot.sound]
2026-11-27T01:11:18.2625430Z [KERNEL_AUDIT_CLEAN]=4
2026-11-27T01:11:18.2629600Z [FINAL_STATUS]=HARDPASS_V153_ERRATUM_SCOPE
```

## Evidence artifact

- [v153-erratum-evidence.zip](https://github.com/dammroze/operational-vs-semantic-equality/actions/runs/45920785732/artifacts/15163798485), artifact ID 15163798485, 6399 bytes.
- SHA-256 reported by GitHub: `9646ca19a90bfac90e67f046ae71279c6c3ff13f9564ab33385063c8eee3ee7d`.
- Reported expiry: 2026-12-27T01:11:18Z. Download before expiration for long-term retention.
- This record preserves the selected log lines; the artifact bytes were not independently downloaded or hashed in this documentation update.

The Lean version and pinned Mathlib revision are reported above. Mathlib's compiled cache was used; a complete rebuild of Mathlib and identity with the historical installation are not asserted. This run verifies the supplementary erratum only, not a replay of the entire original 70-module archive. No original mathematical source, PDF, release tag or DOI is modified.
