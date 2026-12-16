module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import GridExpStrip
import GridStrip

namespace GridBounds

public theorem center_max {f : ℂ → ℂ} {M : ℝ}
    (hf : ∀ z : ℂ, ‖z‖ ≤ 1 → DifferentiableAt ℂ f z)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ ≤ M) : ‖f (0 : ℂ)‖ ≤ M := by
  obtain ⟨T, F, hT, hF, hP, hB, hN⟩ := center_strip_data hf hb
  exact strip_center_bound (T := T) (F := F) (q := f 0) hT hF hP hB hN

end GridBounds
