# HARDPASS_V153_ORIGINAL_REPLAY_SCOPE

**Successful GitHub-hosted Lean replay — 27 November 2026 UTC (26 November in Brazil).**

- [Execution](https://github.com/dammroze/operational-vs-semantic-equality/actions/runs/45921539130), job 140253160774.
- Source snapshot: `9373fda26f404c741e195181555706898b0997b2`.
- [Executed workflow](https://github.com/dammroze/operational-vs-semantic-equality/blob/df9d8c5842fed749921e94d4b12fde75e8475b67/.github/workflows/v153-original-full-replay.yml).
- Lean 4.33.0-rc1 (62eed1db4d67327ec8120be05f1a1b0847d74561); Lake 5.0.0-src+62eed1d; Mathlib 79d0395a1825a6264ad5d269e35e60537518955e; hosted macOS ARM64.

The immutable V1.5.3 release: 70 Lean files (62 finite, 8 classical), including 33 audit files. All 70 source hashes matched the historical manifest. This run is separate from the four-declaration erratum audit.

The job completed successfully. Direct parsing of the actual axiom output found 305 reports, 265 with no additional axioms, and 40 with only the authorized classical dependencies. No unexpected axiom was accepted. Counts are queries, not additive independent discoveries. The underlying Lean type theory remains in use. Mathlib's compiled cache was reused, not rebuilt from source.

## Selected actual execution output

```text
2026-11-27T01:15:41.8479640Z 9373fda26f404c741e195181555706898b0997b2
2026-11-27T01:15:42.4018820Z [AVANCO]=ARCHIVAL_SOURCE_HASHES_VERIFIED:70
2026-11-27T01:16:16.0641250Z Lean (version 4.33.0-rc1, arm64-apple-darwin24.6.0, commit 62eed1db4d67327ec8120be05f1a1b0847d74561, Release)
2026-11-27T01:16:16.1696540Z Lake version 5.0.0-src+62eed1d (Lean version 4.33.0-rc1)
2026-11-27T01:16:16.1777570Z 79d0395a1825a6264ad5d269e35e60537518955e
2026-11-27T01:16:20.1464670Z [AVANCO]=finite:COMPILED_AND_AUDITED:1/62:PiQuasi.FinitePotential
2026-11-27T01:16:20.4855360Z [AVANCO]=finite:COMPILED_AND_AUDITED:2/62:PiQuasi.QuasiCircle
2026-11-27T01:16:20.8049810Z [AVANCO]=finite:COMPILED_AND_AUDITED:3/62:PiQuasi.FiniteRadix
2026-11-27T01:16:21.0779560Z [AVANCO]=finite:COMPILED_AND_AUDITED:4/62:PiQuasi.FiniteRadixExclusion
2026-11-27T01:16:21.3347320Z [AVANCO]=finite:COMPILED_AND_AUDITED:5/62:PiQuasi.SignedExact
2026-11-27T01:16:21.6271180Z [AVANCO]=finite:COMPILED_AND_AUDITED:6/62:PiQuasi.FinitePiBracket
2026-11-27T01:16:21.9184640Z [AVANCO]=finite:COMPILED_AND_AUDITED:7/62:PiQuasi.TraditionalPiPotential
2026-11-27T01:16:22.1748140Z [AVANCO]=finite:COMPILED_AND_AUDITED:8/62:PiQuasi.PiQuasiCircleFinal
2026-11-27T01:16:22.4665820Z [AVANCO]=finite:COMPILED_AND_AUDITED:9/62:PiQuasi.ClosureNecessityFinal
2026-11-27T01:16:22.7673440Z [AVANCO]=finite:COMPILED_AND_AUDITED:10/62:PiQuasi.ActualInfinityDemotion
2026-11-27T01:16:22.9907980Z [AVANCO]=finite:COMPILED_AND_AUDITED:11/62:PiQuasi.CompletionNotAttainment
2026-11-27T01:16:23.3003570Z [AVANCO]=finite:COMPILED_AND_AUDITED:12/62:PiQuasi.CompletedTotalityDemotion
2026-11-27T01:16:23.6384230Z [AVANCO]=finite:COMPILED_AND_AUDITED:13/62:PiQuasi.FiniteFPBarrier
2026-11-27T01:16:24.1695120Z [AVANCO]=finite:COMPILED_AND_AUDITED:14/62:PiQuasi.FiniteRepresentationExactnessBarrier
2026-11-27T01:16:24.5836610Z [AVANCO]=finite:COMPILED_AND_AUDITED:15/62:PiQuasi.UltrafinitaryPiFinalBarrier
2026-11-27T01:16:25.1516690Z [AVANCO]=finite:COMPILED_AND_AUDITED:16/62:PiQuasi.IndependentClosureInterface
2026-11-27T01:16:25.7082070Z [AVANCO]=finite:COMPILED_AND_AUDITED:17/62:PiQuasi.AdversarialClassificationFinal
2026-11-27T01:16:26.2165380Z [AVANCO]=finite:COMPILED_AND_AUDITED:18/62:PiQuasi.ArbitraryPrecisionWithoutAttainment
2026-11-27T01:16:26.6443160Z [AVANCO]=finite:COMPILED_AND_AUDITED:19/62:PiQuasi.Audit
2026-11-27T01:16:27.0541980Z [AVANCO]=finite:COMPILED_AND_AUDITED:20/62:PiQuasi.AuditActualInfinityDemotion
2026-11-27T01:16:27.4640790Z [AVANCO]=finite:COMPILED_AND_AUDITED:21/62:PiQuasi.AuditAdversarialClassificationFinal
2026-11-27T01:16:27.9082900Z [AVANCO]=finite:COMPILED_AND_AUDITED:22/62:PiQuasi.AuditArbitraryPrecisionWithoutAttainment
2026-11-27T01:16:28.2762650Z [AVANCO]=finite:COMPILED_AND_AUDITED:23/62:PiQuasi.AuditClosureNecessityFinal
2026-11-27T01:16:28.6388520Z [AVANCO]=finite:COMPILED_AND_AUDITED:24/62:PiQuasi.AuditCompletedTotalityDemotion
2026-11-27T01:16:28.9200200Z [AVANCO]=finite:COMPILED_AND_AUDITED:25/62:PiQuasi.AuditCompletionNotAttainment
2026-11-27T01:16:29.3275150Z [AVANCO]=finite:COMPILED_AND_AUDITED:26/62:PiQuasi.IndependentFiniteProgressBridge
2026-11-27T01:16:29.6800310Z [AVANCO]=finite:COMPILED_AND_AUDITED:27/62:PiQuasi.EuclideanClosureReduction
2026-11-27T01:16:29.9954450Z [AVANCO]=finite:COMPILED_AND_AUDITED:28/62:PiQuasi.AuditEuclideanClosureReduction
2026-11-27T01:16:30.3719250Z [AVANCO]=finite:COMPILED_AND_AUDITED:29/62:PiQuasi.TraditionalPiUltradeterministCircumference
2026-11-27T01:16:30.6853750Z [AVANCO]=finite:COMPILED_AND_AUDITED:30/62:PiQuasi.ExternalLimitAttainmentBoundary
2026-11-27T01:16:31.0255260Z [AVANCO]=finite:COMPILED_AND_AUDITED:31/62:PiQuasi.AuditExternalLimitAttainmentBoundary
2026-11-27T01:16:31.3380190Z [AVANCO]=finite:COMPILED_AND_AUDITED:32/62:PiQuasi.AuditFinal
2026-11-27T01:16:31.7305170Z [AVANCO]=finite:COMPILED_AND_AUDITED:33/62:PiQuasi.FinalActualCompletionSeparation
2026-11-27T01:16:32.0014010Z [AVANCO]=finite:COMPILED_AND_AUDITED:34/62:PiQuasi.AuditFinalActualCompletionSeparation
2026-11-27T01:16:32.3134920Z [AVANCO]=finite:COMPILED_AND_AUDITED:35/62:PiQuasi.FiniteExactClosureCertification
2026-11-27T01:16:32.6250030Z [AVANCO]=finite:COMPILED_AND_AUDITED:36/62:PiQuasi.AuditFiniteExactClosureCertification
2026-11-27T01:16:32.9563190Z [AVANCO]=finite:COMPILED_AND_AUDITED:37/62:PiQuasi.AuditFiniteFPBarrier
2026-11-27T01:16:33.3745030Z [AVANCO]=finite:COMPILED_AND_AUDITED:38/62:PiQuasi.AuditFiniteRepresentationExactnessBarrier
2026-11-27T01:16:33.8753750Z [AVANCO]=finite:COMPILED_AND_AUDITED:39/62:PiQuasi.AuditGate2A
2026-11-27T01:16:34.2369130Z [AVANCO]=finite:COMPILED_AND_AUDITED:40/62:PiQuasi.AuditGate2A1
2026-11-27T01:16:34.6028040Z [AVANCO]=finite:COMPILED_AND_AUDITED:41/62:PiQuasi.AuditGate2B0
2026-11-27T01:16:35.1295080Z [AVANCO]=finite:COMPILED_AND_AUDITED:42/62:PiQuasi.FinitePolynomial
2026-11-27T01:16:35.4255460Z [AVANCO]=finite:COMPILED_AND_AUDITED:43/62:PiQuasi.AuditGate2B1
2026-11-27T01:16:35.7321720Z [AVANCO]=finite:COMPILED_AND_AUDITED:44/62:PiQuasi.NivenPolynomial
2026-11-27T01:16:36.0112920Z [AVANCO]=finite:COMPILED_AND_AUDITED:45/62:PiQuasi.AuditGate2B2
2026-11-27T01:16:36.3166920Z [AVANCO]=finite:COMPILED_AND_AUDITED:46/62:PiQuasi.AuditGate2B3
2026-11-27T01:16:36.5884380Z [AVANCO]=finite:COMPILED_AND_AUDITED:47/62:PiQuasi.AuditIndependentClosureInterface
2026-11-27T01:16:36.8310290Z [AVANCO]=finite:COMPILED_AND_AUDITED:48/62:PiQuasi.AuditIndependentFiniteProgressBridge
2026-11-27T01:16:37.1172330Z [AVANCO]=finite:COMPILED_AND_AUDITED:49/62:PiQuasi.WaterBalloonLeakage
2026-11-27T01:16:37.4410120Z [AVANCO]=finite:COMPILED_AND_AUDITED:50/62:PiQuasi.SpatialSeamLeakage
2026-11-27T01:16:37.7643350Z [AVANCO]=finite:COMPILED_AND_AUDITED:51/62:PiQuasi.PotentiallyUnboundedFluidLeakage
2026-11-27T01:16:38.0034180Z [AVANCO]=finite:COMPILED_AND_AUDITED:52/62:PiQuasi.AuditPotentiallyUnboundedFluidLeakage
2026-11-27T01:16:38.2778440Z [AVANCO]=finite:COMPILED_AND_AUDITED:53/62:PiQuasi.SafetyCriticalLeakageGate
2026-11-27T01:16:38.5792600Z [AVANCO]=finite:COMPILED_AND_AUDITED:54/62:PiQuasi.AuditSafetyCriticalLeakageGate
2026-11-27T01:16:39.0218870Z [AVANCO]=finite:COMPILED_AND_AUDITED:55/62:PiQuasi.AuditSpatialSeamLeakage
2026-11-27T01:16:39.3292460Z [AVANCO]=finite:COMPILED_AND_AUDITED:56/62:PiQuasi.TraditionalPiNormalizedClosureOne
2026-11-27T01:16:39.5881860Z [AVANCO]=finite:COMPILED_AND_AUDITED:57/62:PiQuasi.AuditTraditionalPiNormalizedClosureOne
2026-11-27T01:16:39.8405180Z [AVANCO]=finite:COMPILED_AND_AUDITED:58/62:PiQuasi.AuditTraditionalPiPotential
2026-11-27T01:16:40.0821320Z [AVANCO]=finite:COMPILED_AND_AUDITED:59/62:PiQuasi.AuditTraditionalPiUltradeterministCircumference
2026-11-27T01:16:40.3199030Z [AVANCO]=finite:COMPILED_AND_AUDITED:60/62:PiQuasi.AuditUltrafinitaryPiFinalBarrier
2026-11-27T01:16:40.5751900Z [AVANCO]=finite:COMPILED_AND_AUDITED:61/62:PiQuasi.AuditWaterBalloonLeakage
2026-11-27T01:16:40.9607110Z [AVANCO]=finite:COMPILED_AND_AUDITED:62/62:PiQuasi.CauchyEquivalenceDoesNotImplyFiniteAttainment
2026-11-27T01:16:40.9607760Z [LAYER_COMPLETE]=finite:62
2026-11-27T01:17:48.6800470Z [AVANCO]=CLASSICAL_DEPENDENCIES_READY
2026-11-27T01:18:54.6633700Z [AVANCO]=classical:COMPILED_AND_AUDITED:1/8:ClassicalEuclideanGregoryBridge
2026-11-27T01:19:09.3768830Z [AVANCO]=classical:COMPILED_AND_AUDITED:2/8:AuditClassicalEuclideanGregoryBridge
2026-11-27T01:19:22.3952170Z [AVANCO]=classical:COMPILED_AND_AUDITED:3/8:ClassicalEuclideanTraversalStep
2026-11-27T01:19:35.0861410Z [AVANCO]=classical:COMPILED_AND_AUDITED:4/8:ClassicalEuclideanGregoryStageBridge
2026-11-27T01:19:47.0095530Z [AVANCO]=classical:COMPILED_AND_AUDITED:5/8:AuditClassicalEuclideanGregoryStageBridge
2026-11-27T01:19:59.4328370Z [AVANCO]=classical:COMPILED_AND_AUDITED:6/8:AuditClassicalEuclideanTraversalStep
2026-11-27T01:20:16.6765340Z [AVANCO]=classical:COMPILED_AND_AUDITED:7/8:ClassicalEuclideanFiniteReturnToStart
2026-11-27T01:20:32.0466330Z [AVANCO]=classical:COMPILED_AND_AUDITED:8/8:ClassicalRealCompletionProvenance
2026-11-27T01:20:32.0467360Z [LAYER_COMPLETE]=classical:8
2026-11-27T01:20:32.3128320Z [FINITE_FILES_REPLAYED]=62
2026-11-27T01:20:32.3129280Z [CLASSICAL_FILES_REPLAYED]=8
2026-11-27T01:20:32.3130220Z [AUDIT_FILES_REPLAYED]=33
2026-11-27T01:20:32.3131200Z [FINITE_AXIOM_QUERIES]=265
2026-11-27T01:20:32.3131880Z [CLASSICAL_AXIOM_QUERIES]=40
2026-11-27T01:20:32.3133000Z [FINAL_STATUS]=HARDPASS_V153_ORIGINAL_REPLAY_SCOPE
```

## Axiom output (normalized from actual logs)

```text
'PiQuasi.extend_ne_self' does not depend on any axioms
'PiQuasi.no_terminal' does not depend on any axioms
'PiQuasi.no_completed_witness' does not depend on any axioms
'PiQuasi.refine_pi_ne_self' does not depend on any axioms
'PiQuasi.no_finite_pi_closure' does not depend on any axioms
'PiQuasi.every_finite_pi_arc_is_open' does not depend on any axioms
'PiQuasi.actual_completion_ne_finite' does not depend on any axioms
'PiQuasi.actual_completion_ne_finite_iteration' does not depend on any axioms
'PiQuasi.actual_completion_has_no_finite_preimage' does not depend on any axioms
'PiQuasi.completion_is_strictly_outside_finite_image' does not depend on any axioms
'PiQuasi.pi_actual_completion_ne_finite' does not depend on any axioms
'PiQuasi.pi_actual_completion_ne_any_finite_refinement' does not depend on any axioms
'PiQuasi.pi_actual_completion_has_no_finite_preimage' does not depend on any axioms
'PiQuasi.added_actual_completion_is_closed' does not depend on any axioms
'PiQuasi.no_finite_pi_extension_is_closed' does not depend on any axioms
'PiQuasi.no_finite_refinement_reaches_completion_closure' does not depend on any axioms
'PiQuasi.completion_closed_implies_added_constructor' does not depend on any axioms
'PiQuasi.completion_closure_not_in_finite_image' does not depend on any axioms
'PiQuasi.no_finite_stage_realizes_pi_circle_completion' does not depend on any axioms
'PiQuasi.no_finite_stage_realizes_watertight_pi_balloon' does not depend on any axioms
'PiQuasi.actual_completion_separation' does not depend on any axioms
'PiQuasi.unconditional_finite_core' does not depend on any axioms
'PiQuasi.conditional_geometric_barrier' does not depend on any axioms
'PiQuasi.geometry_result_requires_explicit_bridge' does not depend on any axioms
'PiQuasi.adversarially_classified_final' does not depend on any axioms
'PiQuasi.dyadic_denominator_successor' does not depend on any axioms
'PiQuasi.dyadic_residual_nonzero' does not depend on any axioms
'PiQuasi.every_finite_dyadic_precision_request_is_reachable' does not depend on any axioms
'PiQuasi.every_finite_precision_request_has_nonzero_residual' does not depend on any axioms
'PiQuasi.arbitrary_finite_dyadic_precision' does not depend on any axioms
'PiQuasi.no_dyadic_exact_target_attainment' does not depend on any axioms
'PiQuasi.arbitrary_finite_precision_does_not_imply_exact_attainment' does not depend on any axioms
'PiQuasi.arbitrary_precision_without_attainment' does not depend on any axioms
'PiQuasi.closed_circle_implies_pi_terminal' does not depend on any axioms
'PiQuasi.finite_pi_circle_not_geometrically_closed' does not depend on any axioms
'PiQuasi.no_finite_closed_traditional_pi_circle_witness' does not depend on any axioms
'PiQuasi.water_tight_implies_closed_circle' does not depend on any axioms
'PiQuasi.water_tight_implies_pi_terminal' does not depend on any axioms
'PiQuasi.every_finite_traditional_pi_balloon_leaks' does not depend on any axioms
'PiQuasi.no_finite_watertight_pi_balloon_witness' does not depend on any axioms
'PiQuasi.persistent_pi_balloon_leakage' does not depend on any axioms
'PiQuasi.stage_le_refl' does not depend on any axioms
'PiQuasi.successor_not_in_own_initial_segment' does not depend on any axioms
'PiQuasi.every_finite_totality_misses_successor' does not depend on any axioms
'PiQuasi.no_finite_totality_contains_all' does not depend on any axioms
'PiQuasi.no_finite_completed_totality_witness' does not depend on any axioms
'PiQuasi.completed_totality_contains_all' does not depend on any axioms
'PiQuasi.lifted_finite_totality_not_complete' does not depend on any axioms
'PiQuasi.contains_all_implies_completed_constructor' does not depend on any axioms
'PiQuasi.completed_totality_has_no_finite_origin' does not depend on any axioms
'PiQuasi.completed_totality_ne_any_finite_totality' does not depend on any axioms
'PiQuasi.finite_exhaustion_impossible' does not depend on any axioms
'PiQuasi.extended_completed_totality_exists' does not depend on any axioms
'PiQuasi.completed_totality_separation' does not depend on any axioms
'PiQuasi.finite_totality_self_defeat' does not depend on any axioms
'PiQuasi.finite_pi_never_eventually_closes' does not depend on any axioms
'PiQuasi.added_completion_carries_closure' does not depend on any axioms
'PiQuasi.completion_closed_has_no_finite_pi_origin' does not depend on any axioms
'PiQuasi.added_completion_has_no_finite_pi_origin' does not depend on any axioms
'PiQuasi.pi_closure_without_finite_attainment' does not depend on any axioms
'PiQuasi.completion_closure_is_not_finite_attainment_result' does not depend on any axioms
'PiQuasi.no_last_finite_closure_witness' does not depend on any axioms
'PiQuasi.traditional_pi_circle_never_closes_at_finite_refinement' does not depend on any axioms
'PiQuasi.traditional_pi_balloon_never_becomes_watertight' does not depend on any axioms
'PiQuasi.euclidean_closure_forces_pi_terminal' does not depend on any axioms
'PiQuasi.euclidean_endpoint_closure_impossible' does not depend on any axioms
'PiQuasi.no_finite_euclidean_closure_witness' does not depend on any axioms
'PiQuasi.euclidean_closure_reduction_result' does not depend on any axioms
'PiQuasi.external_limit_claim_does_not_force_pi_finite_attainment' does not depend on any axioms
'PiQuasi.external_limit_claim_does_not_force_eventual_finite_stabilization' does not depend on any axioms
'PiQuasi.external_limit_claim_does_not_force_dyadic_finite_attainment' does not depend on any axioms
'PiQuasi.external_limit_compatible_with_no_finite_attainment' does not depend on any axioms
'PiQuasi.no_finite_closed_traditional_pi_circle' does not depend on any axioms
'PiQuasi.finite_traditional_pi_circle_is_quasi' does not depend on any axioms
'PiQuasi.traditional_pi_has_no_finite_terminal' does not depend on any axioms
'PiQuasi.actual_completion_is_closed' does not depend on any axioms
'PiQuasi.no_finite_completion_closure_attainment' does not depend on any axioms
'PiQuasi.actual_completion_has_no_finite_origin' does not depend on any axioms
'PiQuasi.every_closed_extension_is_the_added_completion' does not depend on any axioms
'PiQuasi.final_every_finite_stage_nonterminal' does not depend on any axioms
'PiQuasi.final_every_finite_progress_stage_nonclosed' does not depend on any axioms
'PiQuasi.final_no_finite_progress_closure_witness' does not depend on any axioms
'PiQuasi.final_no_eventual_finite_closure' does not depend on any axioms
'PiQuasi.final_no_last_finite_closure_witness' does not depend on any axioms
'PiQuasi.completion_does_not_retroactively_create_finite_attainment' does not depend on any axioms
'PiQuasi.completion_does_not_retroactively_create_finite_progress_closure' does not depend on any axioms
'PiQuasi.completed_closure_without_finite_attainment' does not depend on any axioms
'PiQuasi.final_actual_completion_separation' does not depend on any axioms
'PiQuasi.no_native_finite_exact_closure_certificate_under_bridge' does not depend on any axioms
'PiQuasi.exact_closure_certification_requires_external_correction' does not depend on any axioms
'PiQuasi.finite_process_not_natively_sufficient_under_bridge' does not depend on any axioms
'PiQuasi.safety_critical_admission_requires_external_correction' does not depend on any axioms
'PiQuasi.finite_closure_certification_separation' does not depend on any axioms
'PiQuasi.u_next_ne_self' does not depend on any axioms
'PiQuasi.finite_precision_ne_terminal' does not depend on any axioms
'PiQuasi.every_finitely_increased_precision_is_nonterminal' does not depend on any axioms
'PiQuasi.finite_fp_source_ne_actual_completion' does not depend on any axioms
'PiQuasi.finite_fp_pi_never_closed' does not depend on any axioms
'PiQuasi.increased_precision_still_not_closed' does not depend on any axioms
'PiQuasi.arbitrary_finite_precision_still_not_closed' does not depend on any axioms
'PiQuasi.no_finite_precision_eventually_closes' does not depend on any axioms
'PiQuasi.every_finite_fp_wrapped_balloon_leaks' does not depend on any axioms
'PiQuasi.leakage_survives_any_finite_precision_increase' does not depend on any axioms
'PiQuasi.finite_precision_never_repairs_leakage' does not depend on any axioms
'PiQuasi.fp_bottleneck_persists' does not depend on any axioms
'PiQuasi.fp_bottleneck_persists_after_any_finite_growth' does not depend on any axioms
'PiQuasi.finite_representation_not_exact' does not depend on any axioms
'PiQuasi.finite_representation_not_actual_completion' does not depend on any axioms
'PiQuasi.arbitrary_finite_reencoding_not_exact' does not depend on any axioms
'PiQuasi.arbitrary_finite_reencoding_not_completion' does not depend on any axioms
'PiQuasi.finite_code_growth_never_creates_exactness' does not depend on any axioms
'PiQuasi.no_finite_encoding_scheme_creates_exactness' does not depend on any axioms
'PiQuasi.no_finite_encoding_scheme_creates_completion' does not depend on any axioms
'PiQuasi.every_finitely_encoded_pi_balloon_leaks' does not depend on any axioms
'PiQuasi.arbitrary_finite_balloon_reencoding_still_leaks' does not depend on any axioms
'PiQuasi.finite_representation_barrier' does not depend on any axioms
'PiQuasi.finite_radix_has_fraction' does not depend on any axioms
'PiQuasi.finite_radix_implies_fraction' does not depend on any axioms
'PiQuasi.no_fraction_implies_no_finite_radix' does not depend on any axioms
'PiQuasi.no_fraction_implies_no_exact_finite_arc' does not depend on any axioms
'PiQuasi.no_fraction_implies_no_exact_finite_closed' does not depend on any axioms
'PiQuasi.no_exact_finite_closed_by_refinement' does not depend on any axioms
'PiQuasi.signed_eq_refl' does not depend on any axioms
'PiQuasi.signed_eq_symm' does not depend on any axioms
'PiQuasi.signed_neg_neg' does not depend on any axioms
'PiQuasi.signed_add_zero_right' does not depend on any axioms
'PiQuasi.exact_eq_refl' does not depend on any axioms
'PiQuasi.exact_eq_symm' does not depend on any axioms
'PiQuasi.finite_fraction_has_exact_signed_form' does not depend on any axioms
'PiQuasi.finite_radix_has_exact_signed_form' does not depend on any axioms
'PiQuasi.poly_add_constructible' does not depend on any axioms
'PiQuasi.poly_mul_constructible' does not depend on any axioms
'PiQuasi.poly_pow_constructible' does not depend on any axioms
'PiQuasi.poly_derivative_constructible' does not depend on any axioms
'PiQuasi.poly_derivative_iter_constructible' does not depend on any axioms
'PiQuasi.poly_eval_constructible' does not depend on any axioms
'PiQuasi.factorial_constructible' does not depend on any axioms
'PiQuasi.positive_power_constructible' does not depend on any axioms
'PiQuasi.niven_raw_constructible' does not depend on any axioms
'PiQuasi.niven_scale_constructible' does not depend on any axioms
'PiQuasi.niven_polynomial_constructible' does not depend on any axioms
'PiQuasi.niven_polynomial_is_scaled_product' does not depend on any axioms
'PiQuasi.pToU_ne_zero' does not depend on any axioms
'PiQuasi.positive_fraction_numerator_ne_zero' does not depend on any axioms
'PiQuasi.finite_pi_bracket_ne_collapsed' does not depend on any axioms
'PiQuasi.traditional_pi_finite_state_not_exact' does not depend on any axioms
'PiQuasi.no_finite_exact_pi_witness' does not depend on any axioms
'PiQuasi.traditional_pi_circle_attempt_not_closed' does not depend on any axioms
'PiQuasi.leakage_numerator_ne_zero' does not depend on any axioms
'PiQuasi.every_finite_traditional_pi_attempt_is_quasi' does not depend on any axioms
'PiQuasi.endpoint_closure_impossible_under_bridge' does not depend on any axioms
'PiQuasi.no_finite_endpoint_closure_witness_under_bridge' does not depend on any axioms
'PiQuasi.progress_uAdd_zero_left' does not depend on any axioms
'PiQuasi.progress_uAdd_comm' does not depend on any axioms
'PiQuasi.progress_uAdd_right_cancel' does not depend on any axioms
'PiQuasi.progress_uAdd_eq_self_implies_zero' does not depend on any axioms
'PiQuasi.progress_uMul_pToU_eq_zero_implies_left_zero' does not depend on any axioms
'PiQuasi.progress_signed_add_eq_self_implies_zero' does not depend on any axioms
'PiQuasi.traditional_pi_progress_finish_is_exact_add_numerator' does not depend on any axioms
'PiQuasi.traditional_pi_progress_closure_forces_terminal' does not depend on any axioms
'PiQuasi.traditional_pi_finite_progress_not_closed' does not depend on any axioms
'PiQuasi.no_traditional_pi_finite_progress_closure_witness' does not depend on any axioms
'PiQuasi.independent_finite_progress_bridge_result' does not depend on any axioms
'PiQuasi.delay_successor_not_le_self' does not depend on any axioms
'PiQuasi.no_finite_delay_ceiling' does not depend on any axioms
'PiQuasi.fluid_run_next_delay_escapes' does not depend on any axioms
'PiQuasi.open_boundary_potentially_unbounded_operational_leakage' does not depend on any axioms
'PiQuasi.spatial_pi_model_potentially_unbounded_operational_leakage' does not depend on any axioms
'PiQuasi.potentially_unbounded_physical_leakage_under_bridge' does not depend on any axioms
'PiQuasi.open_boundary_not_exactly_no_escape' does not depend on any axioms
'PiQuasi.open_boundary_rejected_by_exact_safety_policy' does not depend on any axioms
'PiQuasi.spatial_pi_operational_model_not_exactly_no_escape' does not depend on any axioms
'PiQuasi.spatial_pi_operational_model_rejected_by_exact_safety_policy' does not depend on any axioms
'PiQuasi.potentially_unbounded_delay_does_not_restore_exact_containment' does not depend on any axioms
'PiQuasi.pFour_to_uFour' does not depend on any axioms
'PiQuasi.pi_seam_gap_numerator_nonzero' does not depend on any axioms
'PiQuasi.seam_end_ne_start' does not depend on any axioms
'PiQuasi.spatial_seam_open_every_finite_stage' does not depend on any axioms
'PiQuasi.spatial_water_leakage_every_finite_stage' does not depend on any axioms
'PiQuasi.spatial_water_leakage_after_refinement' does not depend on any axioms
'PiQuasi.operational_leakage_iff_spatial_leakage' does not depend on any axioms
'PiQuasi.no_finite_spatial_watertight_witness' does not depend on any axioms
'PiQuasi.persistent_spatial_leakage' does not depend on any axioms
'PiQuasi.every_finite_spatial_pi_balloon_leaks' does not depend on any axioms
'PiQuasi.no_finite_spatial_nonleaking_balloon' does not depend on any axioms
'PiQuasi.closure_one_ne_zero' does not depend on any axioms
'PiQuasi.normalized_closure_one_impossible' does not depend on any axioms
'PiQuasi.normalized_closure_one_impossible_after_any_finite_refinement' does not depend on any axioms
'PiQuasi.excel_style_closure_one_impossible' does not depend on any axioms
'PiQuasi.traditional_pi_normalized_closure_final' does not depend on any axioms
'PiQuasi.uFour_ne_zero' does not depend on any axioms
'PiQuasi.gregory_pi_term_nonzero' does not depend on any axioms
'PiQuasi.traditional_pi_stage_ne_terminal' does not depend on any axioms
'PiQuasi.no_traditional_pi_finite_final_witness' does not depend on any axioms
'PiQuasi.traditional_pi_operational_circle_not_closed' does not depend on any axioms
'PiQuasi.every_finite_traditional_pi_circle_is_quasi' does not depend on any axioms
'PiQuasi.circumference_debt_numerator_formula' does not depend on any axioms
'PiQuasi.circumference_debt_denominator_formula' does not depend on any axioms
'PiQuasi.circumference_debt_sign_formula' does not depend on any axioms
'PiQuasi.circumference_debt_zero_forces_terminal' does not depend on any axioms
'PiQuasi.circumference_closure_debt_nonzero' does not depend on any axioms
'PiQuasi.no_constructed_stage_closes_circumference' does not depend on any axioms
'PiQuasi.no_traditional_pi_circumference_closure_witness' does not depend on any axioms
'PiQuasi.every_finite_continuation_has_nonzero_closure_debt' does not depend on any axioms
'PiQuasi.every_finite_continuation_remains_nonclosed' does not depend on any axioms
'PiQuasi.traditional_pi_circumference_never_eventually_closes' does not depend on any axioms
'PiQuasi.traditional_pi_ultradeterminist_circumference_nonclosure' does not depend on any axioms
'PiQuasi.no_finite_representation_bridges_completion' does not depend on any axioms
'PiQuasi.no_finite_encoding_creates_exact_pi' does not depend on any axioms
'PiQuasi.no_finite_pi_closure_attainment' does not depend on any axioms
'PiQuasi.no_finite_closed_pi_circle' does not depend on any axioms
'PiQuasi.no_finite_watertight_pi_balloon' does not depend on any axioms
'PiQuasi.no_finite_encoded_watertight_pi_balloon' does not depend on any axioms
'PiQuasi.final_no_finite_exhaustion' does not depend on any axioms
'PiQuasi.final_completed_totality_has_no_finite_origin' does not depend on any axioms
'PiQuasi.final_extension_contains_completed_totality' does not depend on any axioms
'PiQuasi.final_added_completion_carries_closure' does not depend on any axioms
'PiQuasi.final_completion_closure_not_in_finite_chain' does not depend on any axioms
'PiQuasi.ultrafinitary_pi_barrier' does not depend on any axioms
'PiQuasi.operational_actual_infinity_demotion' does not depend on any axioms
'PiQuasi.pi_seal_defect_nonzero' does not depend on any axioms
'PiQuasi.membrane_never_sealed_at_finite_stage' does not depend on any axioms
'PiQuasi.water_leakage_at_every_finite_stage' does not depend on any axioms
'PiQuasi.water_leakage_after_refinement' does not depend on any axioms
'PiQuasi.no_finite_water_tight_witness' does not depend on any axioms
'PiQuasi.persistent_potential_leakage' does not depend on any axioms
'PiQuasi.every_finite_pi_water_balloon_leaks' does not depend on any axioms
'PiQuasi.no_finite_nonleaking_pi_balloon' does not depend on any axioms
'PiQuasi.self_lt_gregoryDen' does not depend on any axioms
'PiQuasi.gregory_delta_nonzero' does not depend on any axioms
'PiQuasi.gregory_no_finite_zero_attainment' does not depend on any axioms
'PiQuasi.gregory_explicit_zero_modulus' does not depend on any axioms
'PiQuasi.gregory_modulus_and_nonattainment' does not depend on any axioms
'PiQuasi.explicit_zero_modulus_does_not_force_finite_attainment' does not depend on any axioms
'PiQuasi.gregory_zero_modulus_not_finite_zero' does not depend on any axioms
'PiQuasi.add_assoc_private' does not depend on any axioms
'PiQuasi.base_lt_gregoryDen_tail' does not depend on any axioms
'PiQuasi.gregory_explicit_tail_zero_modulus' does not depend on any axioms
'PiQuasi.gregory_constructive_tail_eq_zero' does not depend on any axioms
'PiQuasi.gregory_tail_equivalence_and_nonattainment' does not depend on any axioms
'PiQuasi.constructive_tail_eq_zero_does_not_force_finite_attainment' does not depend on any axioms
'PiQuasi.tail_equivalence_with_pointwise_nonzero' does not depend on any axioms
'PiQuasi.gregory_tail_eq_zero' does not depend on any axioms
'PiQuasi.gregory_not_stage_eq_zero' does not depend on any axioms
'PiQuasi.gregory_tail_eq_without_stage_eq' does not depend on any axioms
'PiQuasi.tail_eq_zero_does_not_imply_stage_eq_zero' does not depend on any axioms
'PiQuasi.completion_accepting_tail_zero_has_nonattained_equal_object' does not depend on any axioms
'PiQuasi.completion_eq_zero_does_not_force_finite_stage' does not depend on any axioms
'PiQuasi.tail_acceptance_incompatible_with_universal_stage_attainment' does not depend on any axioms
'PiQuasi.finite_core_semantic_gap_certificate' does not depend on any axioms
'PiQuasi.tail_eq_zero_not_equivalent_to_stage_eq_zero' does not depend on any axioms
'PiQuasi.no_tail_zero_finite_stage_extractor' does not depend on any axioms
'PiQuasi.no_completion_zero_finite_stage_extractor' does not depend on any axioms
'PiQuasi.no_completion_zero_to_stage_attainment_bridge' does not depend on any axioms
'PiQuasi.gregory_tail_proof_with_permanent_stage_failure' does not depend on any axioms
'PiQuasi.gregory_total_family_has_no_exact_zero_stage' does not depend on any axioms
'PiQuasi.zeroFracCode_exact' does not depend on any axioms
'PiQuasi.zeroSequence_exact' does not depend on any axioms
'PiQuasi.gregory_cauchy_eq_zero' does not depend on any axioms
'PiQuasi.gregory_cauchy_zero_without_pointwise_zero' does not depend on any axioms
'PiQuasi.cauchy_eq_zero_does_not_imply_finite_zero' does not depend on any axioms
'PiQuasi.no_cauchy_zero_finite_witness_extractor' does not depend on any axioms
'PiQuasi.gregory_semantic_zero_not_operational_zero' does not depend on any axioms
'PiQuasi.cauchy_semantic_zero_not_universally_operational_zero' does not depend on any axioms
'PiQuasi.completed_equality_accepting_cauchy_has_nonattained_case' does not depend on any axioms
'PiQuasiClassicalBridge.classical_leibniz_limit_is_granted' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiQuasiClassicalBridge.finite_gregory_stage_ne_classical_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiQuasiClassicalBridge.finite_gregory_circumference_ne_classical' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiQuasiClassicalBridge.stereo_on_unit_circle' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiQuasiClassicalBridge.stereo_eq_start_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiQuasiClassicalBridge.classical_pi_residual_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiQuasiClassicalBridge.euclidean_residual_endpoint_ne_start' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiQuasiClassicalBridge.classical_euclidean_adversarial_closure' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiQuasiClassicalBridge.gregory_next_correction_q_denominator_form' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiQuasiClassicalBridge.gregory_partial_q_stage_recursion' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiQuasiClassicalBridge.gregory_next_correction_q_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiQuasiClassicalBridge.gregory_partial_real_stage_recursion' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiQuasiClassicalBridge.finite_gregory_circumference_stage_recursion' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiQuasiClassicalBridge.gregory_stage_endpoint_on_circle' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiQuasiClassicalBridge.consecutive_gregory_euclidean_endpoints_differ' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiQuasiClassicalBridge.no_consecutive_gregory_euclidean_stabilization' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiQuasiClassicalBridge.classical_gregory_stage_euclidean_bridge' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiQuasiClassicalBridge.gregory_correction_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiQuasiClassicalBridge.traversal_angle_step_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiQuasiClassicalBridge.abs_gregory_correction' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiQuasiClassicalBridge.abs_traversal_angle_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiQuasiClassicalBridge.traversal_angle_step_abs_le_eight_thirds' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiQuasiClassicalBridge.traversal_angle_step_abs_lt_two_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiQuasiClassicalBridge.radius_circle_point_is_euclidean' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiQuasiClassicalBridge.radius_circle_point_changes_under_gregory_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiQuasiClassicalBridge.circumference_correction_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiQuasiClassicalBridge.circumference_correction_over_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiQuasiClassicalBridge.circle_traversal_by_length_is_on_circle' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiQuasiClassicalBridge.euclidean_endpoint_changes_under_every_gregory_circumference_correction' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiQuasiClassicalBridge.classical_euclidean_traversal_step_closure' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiQuasiClassicalBridge.leibniz_nonempty_partial_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiQuasiClassicalBridge.gregory_nonempty_partial_q_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiQuasiClassicalBridge.gregory_nonempty_partial_r_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiQuasiClassicalBridge.gregory_nonempty_partial_r_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiQuasiClassicalBridge.finite_gregory_euclidean_endpoint_ne_start' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiQuasiClassicalBridge.no_nontrivial_finite_gregory_return_to_start' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiQuasiClassicalBridge.nontrivial_gregory_endpoint_on_circle_and_ne_start' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiQuasiClassicalBridge.gregory_partial_q_isCauSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiQuasiClassicalBridge.gregory_concrete_real_completion_eq_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiQuasiClassicalBridge.concrete_gregory_completion_without_finite_attainment' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Evidence artifact

[v153-original-replay-evidence.zip](https://github.com/dammroze/operational-vs-semantic-equality/actions/runs/45921539130/artifacts/15164980477), 54135 bytes. GitHub-reported digest: `sha256:b8f46d02372786771e3275459cda536f6f7fca9213c0219b2a9a44868a4f4c2a`. Reported expiry: 2026-12-27T01:20:33Z. The artifact bytes have not been independently downloaded and hashed in this documentation update. This committed record preserves the selected execution lines and normalized axiom output beyond the artifact expiry.

No original source, manuscript, DOI or historical tag was changed. This is a scoped verification, not journal acceptance.
