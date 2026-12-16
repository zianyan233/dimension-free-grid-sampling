module

public import GridDyadicRect
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import GridDyadicSubbox
import Mathlib.Tactic.Abel

/-! Extract just the local affine bound from differentiability at each point.
All finite rectangle induction remains in the separate upstream module. -/

open Complex

namespace GridBounds

public theorem contour_eventually_small (F : ℂ → ℂ) (a b c d : ℝ) (hab : a < b) (hcd : c < d)
    (hf : ∀ x y : ℝ, a ≤ x → x ≤ b → c ≤ y → y ≤ d → DifferentiableAt ℂ F (xy x y))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ‖contour F n a b c d‖ ≤ ε * ((b - a) + (d - c)) ^ 2 := by
  refine contour_small_of_affine F a b c d hab hcd ?_ hε
  intro x y hxa hxb hyc hyd γ hγ
  let z := xy x y
  obtain ⟨D, hD⟩ := hf x y hxa hxb hyc hyd
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp (hD.isLittleO.bound hγ)
  refine ⟨δ, hδ, F z - z * D 1, D 1, ?_⟩
  intro w hw
  have hlin : D (w - z) = (w - z) * D 1 := by
    simpa only [smul_eq_mul, mul_one] using D.map_smul (w - z) (1 : ℂ)
  have he : F w - ((F z - z * D 1) + w * D 1) = F w - F z - D (w - z) := by
    rw [hlin, sub_mul]
    abel
  rw [he]
  exact hnear hw

end GridBounds
