module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import GridDiscGeom
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! The difference quotient of the fractional-linear map is continuous at
each non-pole. No reciprocal-derivative or higher calculus import. -/

open Asymptotics Filter
open scoped Topology

namespace GridBounds

private theorem diffAt_disc_fraction {a z w : ℂ} (hw : 1 + a * w ≠ 0) :
    DifferentiableAt ℂ (fun x : ℂ => (x + z) / (1 + a * x)) w := by
  let c : ℂ → ℂ := fun x => (1 - a * z) / ((1 + a * w) * (1 + a * x))
  have hd : ContinuousAt (fun x : ℂ => 1 + a * x) w :=
    continuousAt_const.add (continuousAt_const.mul (continuousAt_id' w))
  have hc : ContinuousAt c w :=
    continuousAt_const.div (continuousAt_const.mul hd) (mul_ne_zero hw hw)
  let D : ℂ →L[ℂ] ℂ := (ContinuousLinearMap.id ℂ ℂ).smulRight (c w)
  refine ⟨D, ?_⟩
  apply HasFDerivAt.of_isLittleO
  refine IsLittleO.of_bound ?_
  intro ε hε
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp hc ε hε
  filter_upwards [Metric.ball_mem_nhds w hδ, hd.eventually_ne hw] with x hx hxden
  have hcnear : ‖c x - c w‖ < ε := by
    simpa only [dist_eq_norm] using hnear (show dist x w < δ from hx)
  have heq : (x + z) / (1 + a * x) - (w + z) / (1 + a * w) =
      (x - w) * c x := disc_mobius_difference a z w x hw hxden
  have hD : D (x - w) = (x - w) * c w := by
    simp only [D, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  change ‖(x + z) / (1 + a * x) - (w + z) / (1 + a * w) - D (x - w)‖ ≤ ε * ‖x - w‖
  rw [heq, hD, ← mul_sub, norm_mul]
  exact (mul_le_mul_of_nonneg_left hcnear.le (norm_nonneg (x - w))).trans_eq (mul_comm _ _)

public theorem diffAt_comp_disc_fraction {f : ℂ → ℂ} {a z w : ℂ}
    (hf : DifferentiableAt ℂ f ((w + z) / (1 + a * w))) (hw : 1 + a * w ≠ 0) :
    DifferentiableAt ℂ (f ∘ fun x : ℂ => (x + z) / (1 + a * x)) w :=
  hf.comp w (diffAt_disc_fraction (z := z) hw)

end GridBounds
