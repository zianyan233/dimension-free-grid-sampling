module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! Algebra and circle preservation for the fractional-linear map.
There are no calculus imports in this module. -/

open Complex
open scoped ComplexConjugate

namespace GridBounds

private theorem disc_fraction_gap (z w : ℂ) :
    normSq (1 + conj z * w) - normSq (w + z) =
      (1 - normSq z) * (1 - normSq w) := by
  simp only [normSq_apply, add_re, add_im, mul_re, mul_im, one_re, one_im, conj_re, conj_im]
  ring

public theorem disc_mobius_den (z w : ℂ) (hzlt : ‖z‖ < 1) (hw : ‖w‖ ≤ 1) :
    1 + conj z * w ≠ 0 := by
  intro hh
  have hp : conj z * w = (-1 : ℂ) := by
    have h := congrArg (fun q : ℂ => q - 1) hh
    simpa only [add_comm (1 : ℂ), add_sub_cancel_right, zero_sub] using h
  have hc : ‖conj z * w‖ < 1 := calc
    ‖conj z * w‖ = ‖z‖ * ‖w‖ := by rw [norm_mul, Complex.norm_conj]
    _ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left hw (norm_nonneg z)
    _ < 1 := by simpa only [mul_one] using hzlt
  rw [hp, norm_neg, norm_one] at hc
  exact (lt_irrefl (1 : ℝ)) hc

public theorem disc_mobius_circle (z w : ℂ) (hzlt : ‖z‖ < 1) (hw : ‖w‖ = 1) :
    ‖(w + z) / (1 + conj z * w)‖ = 1 := by
  have h0 : normSq (1 + conj z * w) - normSq (w + z) = 0 := by
    rw [disc_fraction_gap]
    simp only [Complex.normSq_eq_norm_sq, hw, one_pow, sub_self, mul_zero]
  have hpower : ‖1 + conj z * w‖ ^ 2 = ‖w + z‖ ^ 2 := by
    simpa only [Complex.normSq_eq_norm_sq] using sub_eq_zero.mp h0
  have hsq' := sq_le_sq₀ (norm_nonneg (w + z)) (norm_nonneg (1 + conj z * w))
  have hsq'' := sq_le_sq₀ (norm_nonneg (1 + conj z * w)) (norm_nonneg (w + z))
  have heq : ‖w + z‖ = ‖1 + conj z * w‖ :=
    le_antisymm (hsq'.mp hpower.ge) (hsq''.mp hpower.le)
  rw [norm_div, heq, div_self ((norm_pos_iff.mpr (disc_mobius_den z w hzlt hw.le)).ne')]

public theorem disc_mobius_difference (a z w x : ℂ)
    (hw : 1 + a * w ≠ 0) (hx : 1 + a * x ≠ 0) :
    (x + z) / (1 + a * x) - (w + z) / (1 + a * w) =
      (x - w) * ((1 - a * z) / ((1 + a * w) * (1 + a * x))) := by
  rw [div_sub_div _ _ hx hw, ← mul_div_assoc]
  have htop : (x + z) * (1 + a * w) - (1 + a * x) * (w + z) =
      (x - w) * (1 - a * z) := by ring
  rw [htop, mul_comm (1 + a * x) (1 + a * w)]

end GridBounds
