module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import GridRadial
import GridDiscGeom
import GridDiscDiff
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! Transport the center bound by a disc automorphism. The exported
maximum bound keeps the original everywhere-differentiable hypothesis. -/

open Complex
open scoped ComplexConjugate

namespace GridBounds

public theorem disc_max {f : ℂ → ℂ} {C : ℝ} {z : ℂ}
    (hf : Differentiable ℂ f)
    (bd : ∀ s ∈ frontier (Metric.ball (0 : ℂ) 1), ‖f s‖ ≤ C)
    (hz : z ∈ closure (Metric.ball (0 : ℂ) 1)) : ‖f z‖ ≤ C := by
  have hzle : ‖z‖ ≤ 1 := by
    rwa [closure_ball _ one_ne_zero, Metric.mem_closedBall, dist_zero_right] at hz
  have hsphere (s : ℂ) (hs : ‖s‖ = 1) : ‖f s‖ ≤ C := by
    apply bd s
    rwa [frontier_ball _ one_ne_zero, Metric.mem_sphere, dist_zero_right]
  by_cases hzb : ‖z‖ = 1
  · exact hsphere z hzb
  have hzlt : ‖z‖ < 1 := lt_of_le_of_ne hzle hzb
  let φ : ℂ → ℂ := fun w => (w + z) / (1 + conj z * w)
  have h := center_max (f := f ∘ φ)
    (fun w hw => diffAt_comp_disc_fraction (a := conj z) (z := z) (w := w)
      (hf (φ w)) (disc_mobius_den z w hzlt hw))
    (fun w hw => hsphere (φ w) (disc_mobius_circle z w hzlt hw))
  simpa only [Function.comp_apply, φ, zero_add, mul_zero, add_zero, div_one] using h

end GridBounds
