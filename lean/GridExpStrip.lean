module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import GridCexp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Use the exponential to produce logarithmic strip data. The exported
theorem has no exponential or trigonometric constants in its type. -/

open Complex Filter Set
open scoped Topology

namespace GridBounds

public theorem center_strip_data {f : ℂ → ℂ} {M : ℝ}
    (hf : ∀ z : ℂ, ‖z‖ ≤ 1 → DifferentiableAt ℂ f z)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ ≤ M) :
    ∃ (T : ℝ) (F : ℂ → ℂ), 0 < T ∧
      (∀ z : ℂ, z.re ≤ 0 → DifferentiableAt ℂ F z) ∧
      (∀ x : ℝ, F (x : ℂ) = F ((x : ℂ) + (T : ℂ) * I)) ∧
      (∀ y : ℝ, ‖F ((y : ℂ) * I)‖ ≤ M) ∧
      (∀ η : ℝ, 0 < η → ∃ a : ℝ, a < 0 ∧
        ∀ y : ℝ, ‖F ((a : ℂ) + (y : ℂ) * I) - f 0‖ ≤ η) := by
  let T : ℝ := 2 * Real.pi
  have hT : 0 < T := mul_pos two_pos Real.pi_pos
  let F : ℂ → ℂ := f ∘ Complex.exp
  refine ⟨T, F, hT, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have h : ‖Complex.exp z‖ ≤ 1 := by
      rw [Complex.norm_exp, ← Real.exp_zero]
      exact Real.exp_le_exp.mpr hz
    exact diffAt_comp_cexp (hf (Complex.exp z) h)
  · intro x
    have h : Complex.exp ((x : ℂ) + (2 * (Real.pi : ℂ)) * I) = Complex.exp (x : ℂ) :=
      Complex.exp_periodic (x : ℂ)
    simpa [F, T] using (congrArg f h).symm
  · intro y
    apply hb
    exact Complex.norm_exp_ofReal_mul_I y
  · intro η hη
    obtain ⟨D, hD⟩ := hf (0 : ℂ) (by simp)
    obtain ⟨ρ, hρ, hρnear⟩ :=
      Metric.eventually_nhds_iff.mp (hD.isLittleO.bound (show 0 < (1 : ℝ) from zero_lt_one))
    have hhalf : 0 < η / 2 := div_pos hη zero_lt_two
    have hc : ContinuousAt D (0 : ℂ) := D.continuous.continuousAt
    obtain ⟨σ, hσ, hσnear⟩ := Metric.continuousAt_iff.mp hc (η / 2) hhalf
    let δ := min ρ (min σ (η / 2))
    have hδ : 0 < δ := lt_min hρ (lt_min hσ hhalf)
    have hNear (w : ℂ) (hw : dist w (0 : ℂ) < δ) : ‖f w - f 0‖ ≤ η := by
      have hρw : dist w (0 : ℂ) < ρ := hw.trans_le (min_le_left ρ _)
      have hσw : dist w (0 : ℂ) < σ :=
        hw.trans_le ((min_le_right ρ (min σ (η / 2))).trans (min_le_left σ _))
      have hηdist : dist w (0 : ℂ) < η / 2 :=
        hw.trans_le ((min_le_right ρ (min σ (η / 2))).trans (min_le_right σ _))
      have hηw : ‖w‖ < η / 2 := by simpa only [dist_zero_right] using hηdist
      have hR : ‖f w - f 0 - D w‖ ≤ ‖w‖ := by
        simpa only [sub_zero, one_mul] using hρnear hρw
      have hL : ‖D w‖ < η / 2 := by
        simpa only [map_zero, dist_zero_right] using hσnear hσw
      calc
        _ ≤ ‖f w - f 0 - D w‖ + ‖D w‖ := by
          simpa only [sub_add_cancel] using norm_add_le (f w - f 0 - D w) (D w)
        _ ≤ ‖w‖ + ‖D w‖ := add_le_add hR le_rfl
        _ ≤ η / 2 + η / 2 := add_le_add hηw.le hL.le
        _ = η := add_halves η
    have he : ∀ᶠ x : ℝ in atBot, Real.exp x < δ :=
      Real.tendsto_exp_atBot.eventually (Iio_mem_nhds hδ)
    obtain ⟨l, hl⟩ := eventually_atBot.mp he
    let a := min l (-1)
    have ha : a < 0 := (min_le_right l (-1)).trans_lt (neg_lt_zero.mpr zero_lt_one)
    have hea : Real.exp a < δ := hl a (min_le_left _ _)
    refine ⟨a, ha, ?_⟩
    intro y
    have hh : dist (Complex.exp ((a : ℂ) + (y : ℂ) * I)) 0 < δ := by
      rw [dist_zero_right, Complex.norm_exp]
      simpa using hea
    simpa only [F, Function.comp_apply] using hNear (Complex.exp ((a : ℂ) + (y : ℂ) * I)) hh

end GridBounds
