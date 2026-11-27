import ClassicalEuclideanGregoryStageBridge

set_option autoImplicit false

namespace PiQuasiClassicalBridge

noncomputable section

/-!
Public V1.5.3 erratum: paper indices count from zero through n inclusive.
The archived gregoryPartialQ argument counts terms instead.
This adapter preserves the original definitions and proofs.
No new kernel execution is asserted for this supplementary module.
-/

def paperGregoryQ (n : ℕ) : ℚ :=
  gregoryPartialQ (n + 1)

theorem paper_gregory_q_inclusive_sum (n : ℕ) :
    paperGregoryQ n =
      4 * (∑ i ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ i / (2 * (i : ℚ) + 1)) := by
  rfl

theorem paper_gregory_q_stage_recursion (n : ℕ) :
    paperGregoryQ (n + 1) =
      paperGregoryQ n + gregoryNextCorrectionQ n := by
  exact gregory_partial_q_stage_recursion n

theorem paper_gregory_q_explicit_recursion (n : ℕ) :
    paperGregoryQ (n + 1) =
      paperGregoryQ n +
        ((-1 : ℚ) ^ (n + 1) * 4) / (2 * (n : ℚ) + 3) := by
  exact paper_gregory_q_stage_recursion n

def paperGregoryCircumference (r : ℝ) (n : ℕ) : ℝ :=
  finiteGregoryCircumference r (n + 1)

theorem paper_gregory_circumference_stage_recursion
    (r : ℝ) (n : ℕ) :
    paperGregoryCircumference r (n + 1) =
      paperGregoryCircumference r n +
        classicalCircumferenceCorrection r n := by
  exact finite_gregory_circumference_stage_recursion r n

end

end PiQuasiClassicalBridge
