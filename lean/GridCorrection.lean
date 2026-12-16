module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The frequency-one separated-grid correction. -/

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace GridBounds

section Correction
/-- Frequency-one correction equation for separated grids. -/
theorem reflection_cancel (E : ℂ) (r : ℝ) (hr : 0 < r) (h : r < 1) :
    let a := (((r : ℂ)^2) * conj E - E) / (1 - (r : ℂ)^4)
    E + a + (r : ℂ)^2 * conj a = 0 := by
  have hd : (1 - (r : ℂ)^4) ≠ 0 := by
    have hd' : 0 < 1 - r^4 := sub_pos.mpr (pow_lt_one₀ hr.le h (by decide))
    exact_mod_cast hd'.ne'
  dsimp only
  simp only [map_div₀, map_sub, map_mul, map_one, map_pow, conj_ofReal, starRingEnd_self_apply]
  field_simp
  ring
end Correction

end GridBounds
