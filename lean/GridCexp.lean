module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.Ring

/-! Only the quadratic exponential remainder, without trigonometry or
regularity beyond the first derivative. -/

open Complex Filter Asymptotics
open scoped Topology

namespace GridBounds

private theorem cexp_first_derivative (x : ℂ) : HasDerivAt Complex.exp (Complex.exp x) x := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have h : (1 : ℕ) < 2 := by decide
  refine (IsBigO.of_bound ‖Complex.exp x‖ ?_).trans_isLittleO (isLittleO_pow_id h)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with w hw
  rw [Metric.mem_ball, dist_zero_right] at hw
  have hrem : Complex.exp (x + w) - Complex.exp x - w • Complex.exp x =
      Complex.exp x * (Complex.exp w - 1 - w) := by
    rw [Complex.exp_add, smul_eq_mul]
    ring
  rw [hrem, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_sub_id_le hw.le) (norm_nonneg _)

public theorem diffAt_comp_cexp {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f (Complex.exp z)) :
    DifferentiableAt ℂ (f ∘ Complex.exp) z :=
  hf.comp z (cexp_first_derivative z).differentiableAt

end GridBounds
