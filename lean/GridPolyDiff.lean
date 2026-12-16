module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Ring

/-! First-order algebra of entire functions used by the grid proof.
The product remainder is the sum of two little-o terms and a quadratic term. -/

open Asymptotics Filter Finset
open scoped Topology

namespace GridBounds

public theorem grid_diff_const (c : ℂ) : Differentiable ℂ (fun _ : ℂ => c) := by
  intro w
  refine ⟨0, HasFDerivAt.of_isLittleO (IsLittleO.of_bound ?_)⟩
  intro ε hε
  exact Filter.Eventually.of_forall (fun x => by
    simpa only [sub_self, zero_apply, norm_zero] using
      mul_nonneg hε.le (norm_nonneg (x - w)))

public theorem grid_diff_id : Differentiable ℂ (fun x : ℂ => x) := by
  intro w
  refine ⟨ContinuousLinearMap.id ℂ ℂ, HasFDerivAt.of_isLittleO (IsLittleO.of_bound ?_)⟩
  intro ε hε
  exact Filter.Eventually.of_forall (fun x => by
    simpa only [ContinuousLinearMap.id_apply, sub_self, norm_zero] using
      mul_nonneg hε.le (norm_nonneg (x - w)))

public theorem grid_diff_add {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) :
    Differentiable ℂ (fun x => f x + g x) := by
  intro w
  obtain ⟨A, hA⟩ := hf w
  obtain ⟨B, hB⟩ := hg w
  refine ⟨A + B, HasFDerivAt.of_isLittleO ?_⟩
  apply (hA.isLittleO.add hB.isLittleO).congr_left
  intro x
  simp only [add_apply]
  ring

public theorem grid_diff_sub {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) :
    Differentiable ℂ (fun x => f x - g x) := by
  intro w
  obtain ⟨A, hA⟩ := hf w
  obtain ⟨B, hB⟩ := hg w
  refine ⟨A - B, HasFDerivAt.of_isLittleO ?_⟩
  apply (hA.isLittleO.sub hB.isLittleO).congr_left
  intro x
  simp only [sub_apply]
  ring

private theorem grid_increment_bigO {f : ℂ → ℂ} {A : ℂ →L[ℂ] ℂ} {w : ℂ}
    (hf : HasFDerivAt f A w) :
    (fun x => f x - f w) =O[𝓝 w] (fun x => x - w) := by
  have hA : (fun x : ℂ => A (x - w)) =O[𝓝 w] (fun x => x - w) :=
    IsBigO.of_bound ‖A‖ (Filter.Eventually.of_forall (fun x => A.le_opNorm (x - w)))
  exact (hf.isLittleO.add_isBigO hA).congr_left (fun x => sub_add_cancel _ _)

private theorem grid_increment_sq_littleO (w : ℂ) :
    (fun x : ℂ => (x - w) * (x - w)) =o[𝓝 w] (fun x => x - w) := by
  refine IsLittleO.of_bound ?_
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds w hε] with x hx
  have hh : ‖x - w‖ < ε := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg (x - w))

public theorem grid_diff_mul {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) :
    Differentiable ℂ (fun x => f x * g x) := by
  intro w
  obtain ⟨A, hA⟩ := hf w
  obtain ⟨B, hB⟩ := hg w
  refine ⟨g w • A + f w • B, HasFDerivAt.of_isLittleO ?_⟩
  have h₂ := ((grid_increment_bigO hA).mul (grid_increment_bigO hB)).trans_isLittleO
    (grid_increment_sq_littleO w)
  apply (((hA.isLittleO.const_mul_left (g w)).add
    (hB.isLittleO.const_mul_left (f w))).add h₂).congr_left
  intro x
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

public theorem grid_diff_pow {f : ℂ → ℂ} (hf : Differentiable ℂ f) (n : ℕ) :
    Differentiable ℂ (fun x => f x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using grid_diff_const 1
  | succ n ih => simpa only [pow_succ] using grid_diff_mul ih hf

public theorem grid_diff_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ s, Differentiable ℂ (f i)) :
    Differentiable ℂ (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using grid_diff_const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact grid_diff_add (hf i (mem_insert_self i s))
      (ih (fun j hj => hf j (mem_insert_of_mem hj)))

public theorem grid_diff_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ s, Differentiable ℂ (f i)) :
    Differentiable ℂ (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using grid_diff_const 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact grid_diff_mul (hf i (mem_insert_self i s))
      (ih (fun j hj => hf j (mem_insert_of_mem hj)))

end GridBounds
