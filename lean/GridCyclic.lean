module

public import GridRootFormula
public import GridTransfer
import GridPolyDiff
import Mathlib.Tactic.Linarith

/-! Apply analytic transfer to the cyclic masses. -/

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace GridBounds

section Roots

theorem scaled_diff (K : ℕ) (r : ℝ) (z : ℂ) (k : ℕ) :
    Differentiable ℂ (scaled K r z k) := by
  unfold scaled
  split_ifs
  · exact grid_diff_const 1
  · simp only [div_eq_mul_inv]
    have hp : Differentiable ℂ (fun s : ℂ => s ^ K) := grid_diff_pow grid_diff_id K
    exact grid_diff_mul
      (grid_diff_add
        (grid_diff_mul
          (grid_diff_sub (grid_diff_const 1) (grid_diff_mul (grid_diff_const _) hp))
          (grid_diff_const _))
        (grid_diff_mul (grid_diff_sub hp (grid_diff_const _)) (grid_diff_const _)))
      (grid_diff_const _)

variable {K : ℕ} {q : ℂ}

theorem cyclic_upper {n d : ℕ} {A : Type} [Fintype A] (g : Generator K q)
    (hk : 1 ≤ K) (z : Fin n → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    (c : A → ℂ) (e : A → Fin n → ℕ)
    (he : ∀ a i, e a i < K) (hd : ∀ a, ∑ i, e a i ≤ d)
    (r M : ℝ) (hr : 0 < r) (hr1 : r < 1) (small : 16*r^K ≤ 1-r)
    (hb : ∀ j : Fin n → Fin K, ‖value c e (fun i => q ^ (j i).val)‖ ≤ M) :
    r ^ d * ‖value c e z‖ ≤ M := by
  refine transfer (fun _ j => q^j.val) z c e he hd r M hr.le hr1.le
    (fun i => scaled K r (z i)) (fun i => scaled_diff _ _ _) ?_ ?_ hb
  · exact fun i k _ => scaled_eval _ _ _ _ (by linarith) hr.le
  intro s hs
  have hw (j : Fin K) : ‖q^j.val‖ = 1 := by rw [norm_pow, g.unit, one_pow]
  have hK (j : Fin K) : (q^j.val)^K = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, g.period, one_pow]
  let p := fun i j => weight K r (z i) s (q^(j : Fin K).val)
  have hc (i : Fin n) (k : ℕ) (h : k < K) :
      scaled K r (z i) k s = s ^ k * ∑ j, (p i j : ℂ) * (q^j.val)^k := by
    rw [inversion g hs r (z i) k h]
    congr 1
    exact sum_congr rfl fun j _ => by
      rw [kernel_formula hs (hw j) (hK j) hk]
      simp only [p, weight, ofReal_div, ofReal_natCast]
  refine ⟨p, fun i j => weight_pos hk hs (hw j) (hz i) hr hr1 small, ?_, hc⟩
  intro i
  apply Complex.ofReal_injective
  simpa only [scaled, if_true, pow_zero, mul_one, one_mul, ofReal_sum, ofReal_one]
    using (hc i 0 hk).symm
end Roots

end GridBounds
