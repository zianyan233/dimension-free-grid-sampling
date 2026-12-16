module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
import GridDisc
import GridPolyDiff
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Probability transfer and the arbitrary differentiable scaled moments. -/

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace GridBounds

section Transfer
variable {n K d : ℕ} {A : Type} [Fintype A]

def value (c : A → ℂ) (e : A → Fin n → ℕ) (x : Fin n → ℂ) : ℂ :=
  ∑ a, c a * ∏ i, x i ^ e a i

theorem avg_bound (X : Fin n → Fin K → ℂ) (p : Fin n → Fin K → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hs : ∀ i, ∑ j, p i j = 1)
    (c : A → ℂ) (e : A → Fin n → ℕ) (M : ℝ)
    (hb : ∀ j : Fin n → Fin K, ‖value c e (fun i => X i (j i))‖ ≤ M) :
    ‖∑ a, c a * ∏ i, ∑ j, (p i j : ℂ) * X i j ^ e a i‖ ≤ M := by
  let w := fun j : Fin n → Fin K => ∏ i, p i (j i)
  have hw (j) : 0 ≤ w j := prod_nonneg (fun i _ => hp i _)
  have hw1 : ∑ j, w j = 1 := by
    unfold w
    rw [← Fintype.prod_sum (κ := fun _ : Fin n => Fin K) p]
    simp [hs]
  have he : (∑ a, c a * ∏ i, ∑ j, (p i j : ℂ) * X i j ^ e a i) =
      ∑ j : Fin n → Fin K, (w j : ℂ) * value c e (fun i => X i (j i)) := by
    simp_rw [Fintype.prod_sum (κ := fun _ : Fin n => Fin K)
      (fun i j => (p i j : ℂ) * X i j ^ e _ i), Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [value, w, ofReal_prod, Finset.mul_sum, Finset.prod_mul_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j, w j * M := by
      refine sum_le_sum fun j _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw j)]
      exact mul_le_mul_of_nonneg_left (hb j) (hw j)
    _ = M := by rw [← Finset.sum_mul, hw1, one_mul]

/-- Transfer for any product grid with analytic scaled moments and probability
representations on the boundary. There is no factor depending on n. -/
theorem transfer (X : Fin n → Fin K → ℂ) (z : Fin n → ℂ)
    (c : A → ℂ) (e : A → Fin n → ℕ)
    (he : ∀ a i, e a i < K) (hd : ∀ a, ∑ i, e a i ≤ d)
    (r M : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (H : Fin n → ℕ → ℂ → ℂ)
    (ha : ∀ i k, Differentiable ℂ (H i k))
    (hv : ∀ i k, k < K → H i k r = (r : ℂ) ^ k * z i ^ k)
    (hc : ∀ s : ℂ, ‖s‖ = 1 → ∃ p : Fin n → Fin K → ℝ,
      (∀ i j, 0 ≤ p i j) ∧ (∀ i, ∑ j, p i j = 1) ∧
      ∀ i k, k < K → H i k s = s ^ k * ∑ j, (p i j : ℂ) * X i j ^ k)
    (hb : ∀ j : Fin n → Fin K, ‖value c e (fun i => X i (j i))‖ ≤ M) :
    r ^ d * ‖value c e z‖ ≤ M := by
  let F := fun s : ℂ => ∑ a, c a * (s ^ (d - ∑ i, e a i) * ∏ i, H i (e a i) s)
  have hf : Differentiable ℂ F := by
    unfold F
    exact grid_diff_sum univ
      (f := fun a s => c a * (s ^ (d - ∑ i, e a i) * ∏ i, H i (e a i) s))
      (fun a _ => grid_diff_mul (grid_diff_const (c a))
        (grid_diff_mul (grid_diff_pow grid_diff_id (d - ∑ i, e a i))
          (grid_diff_prod univ (f := fun i => H i (e a i)) (fun i _ => ha i (e a i)))))
  have fac (s : ℂ) (u : A → Fin n → ℂ)
      (hu : ∀ a i, H i (e a i) s = s ^ e a i * u a i) :
      F s = s ^ d * ∑ a, c a * ∏ i, u a i := by
    unfold F
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    simp_rw [hu, prod_mul_distrib, prod_pow_eq_pow_sum]
    rw [← mul_assoc (s ^ _) (s ^ _), ← pow_add, Nat.sub_add_cancel (hd a)]
    ring
  have bd : ∀ s ∈ frontier (Metric.ball (0 : ℂ) 1), ‖F s‖ ≤ M := by
    intro s hs
    rw [frontier_ball _ one_ne_zero, Metric.mem_sphere, dist_zero_right] at hs
    obtain ⟨p, hp, hs1, hh⟩ := hc s hs
    rw [fac s (fun a i => ∑ j, (p i j : ℂ) * X i j ^ e a i)
        (fun a i => hh i _ (he a i)), norm_mul, norm_pow, hs, one_pow, one_mul]
    exact avg_bound X p hp hs1 c e M hb
  have hmem : (r : ℂ) ∈ closure (Metric.ball (0 : ℂ) 1) := by
    rwa [closure_ball _ one_ne_zero, Metric.mem_closedBall, dist_zero_right,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  have h := disc_max hf bd hmem
  rw [fac r (fun a i => z i ^ e a i) (fun a i => hv i _ (he a i)), norm_mul,
    norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr] at h
  exact h

end Transfer

end GridBounds
