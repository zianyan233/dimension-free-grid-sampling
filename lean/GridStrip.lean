module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import GridDyadicGoursat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Abstract logarithmic strip bounds by finite contours. This module does
not need the exponential, trigonometry, or any integration. -/

open Complex

namespace GridBounds

public theorem strip_center_bound {F : ℂ → ℂ} {T M : ℝ} {q : ℂ}
    (hT : 0 < T)
    (hd : ∀ z : ℂ, z.re ≤ 0 → DifferentiableAt ℂ F z)
    (hper : ∀ x : ℝ, F (x : ℂ) = F ((x : ℂ) + (T : ℂ) * I))
    (hb : ∀ y : ℝ, ‖F ((y : ℂ) * I)‖ ≤ M)
    (hnear : ∀ η : ℝ, 0 < η → ∃ a : ℝ, a < 0 ∧
      ∀ y : ℝ, ‖F ((a : ℂ) + (y : ℂ) * I) - q‖ ≤ η) :
    ‖q‖ ≤ M := by
  have hRe (x y : ℝ) : (xy x y).re = x := by simp [xy]
  have hP (x : ℝ) : F (xy x 0) = F (xy x T) := by simpa [xy] using hper x
  have hB (y : ℝ) : ‖F (xy 0 y)‖ ≤ M := by simpa [xy] using hb y
  by_contra hbad
  have hlt : M < ‖q‖ := lt_of_not_ge hbad
  let η := (‖q‖ - M) / 3
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨a, ha, hE⟩ := hnear η hη
  let S := (0 - a) + (T - 0)
  have hpos : 0 < 1 + S ^ 2 := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg S)
  let ε := η * T / (1 + S ^ 2)
  have hε : 0 < ε := div_pos (mul_pos hη hT) hpos
  have hscale : ε * S ^ 2 ≤ η * T := calc
    _ = (η * T) * (S ^ 2 / (1 + S ^ 2)) := by dsimp only [ε]; ring
    _ ≤ (η * T) * 1 := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ hpos).2 (by rw [one_mul]; linarith)) (mul_nonneg hη.le hT.le)
    _ = _ := mul_one _
  have hdf (x y : ℝ) (_hl : a ≤ x) (hr : x ≤ 0) (_hb : 0 ≤ y) (_ht : y ≤ T) :
      DifferentiableAt ℂ F (xy x y) :=
    hd (xy x y) (by rwa [hRe])
  obtain ⟨N, hN⟩ := contour_eventually_small F a 0 0 T ha hT hdf hε
  let J : ℝ → ℂ := fun x => edge (fun y => F (xy x y)) N 0 T
  have hDiff : ‖J 0 - J a‖ ≤ η * T := by
    have h := (hN N le_rfl).trans hscale
    rw [contour_period F N a 0 0 T hP, norm_mul, norm_I, one_mul] at h
    exact h
  have hJ0 : ‖J 0‖ ≤ M * T := by
    simpa only [J, sub_zero] using
      edge_norm (fun y => F (xy 0 y)) N 0 T M hT.le (fun y _ _ => hB y)
  have hErr : ‖J a - (T : ℂ) * q‖ ≤ η * T := by
    have h := edge_norm (fun y => F (xy a y) - q) N 0 T η hT.le (fun y _ _ => hE y)
    rw [edge_sub (fun y => F (xy a y)) (fun _ => q), edge_const] at h
    simpa only [J, sub_zero] using h
  have hJa : ‖J a‖ ≤ M * T + η * T := calc
    _ ≤ ‖J 0‖ + ‖J 0 - J a‖ := by
      simpa only [sub_sub_self] using norm_sub_le (J 0) (J 0 - J a)
    _ ≤ _ := add_le_add hJ0 hDiff
  have hfin : ‖q‖ * T ≤ (M + 2 * η) * T := calc
    _ = ‖(T : ℂ) * q‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hT.le, mul_comm]
    _ ≤ ‖J a‖ + ‖J a - (T : ℂ) * q‖ := by
      simpa only [sub_sub_self] using norm_sub_le (J a) (J a - (T : ℂ) * q)
    _ ≤ (M * T + η * T) + η * T := add_le_add hJa hErr
    _ = _ := by ring
  have hh := le_of_mul_le_mul_right hfin hT
  dsimp only [η] at hh
  linarith

end GridBounds
