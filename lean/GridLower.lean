module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
import GridRootFormula
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The diagonal witness and its bound on a half-rotated cyclic grid. -/

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace GridBounds

section Lower
def geometric (m : ℕ) (w : ℂ) := ∑ j ∈ range m, w^j

theorem bounded_geometric (m : ℕ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖(1 - conj w) * geometric m w‖ ≤ 2 := by
  have he : ‖1 - conj w‖ = ‖1 - w‖ := by
    rw [← map_one (conj : ℂ →+* ℂ), ← map_sub, norm_conj, map_one]
  rw [norm_mul, he, ← norm_mul]
  unfold geometric
  rw [mul_neg_geom_sum]
  have h := norm_sub_le (1 : ℂ) (w ^ m)
  rw [norm_one, norm_pow] at h
  linarith [show ‖w‖ ^ m ≤ 1 from pow_le_one₀ (norm_nonneg w) hw]

theorem geometric_change (m : ℕ) {w v : ℂ} (hw : ‖w‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖geometric m v - geometric m w‖ ≤ (m : ℝ) ^ 2 * ‖v - w‖ := by
  have hp (j : ℕ) : ‖v^j - w^j‖ ≤ (j : ℝ) * ‖v - w‖ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, pow_succ, show v^j * v - w^j * w =
        (v^j - w^j) * v + w^j * (v - w) by ring, Nat.cast_succ, add_mul, one_mul]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_pow]
      exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hv).trans ih)
        (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg w) hw))
  unfold geometric
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range m, (m : ℝ) * ‖v - w‖ := by
      refine sum_le_sum fun j hj => (hp j).trans ?_
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp hj).le) (norm_nonneg _)
    _ = _ := by simp [sq, mul_assoc]

variable {n : ℕ}

def mean (x : Fin n → ℂ) : ℂ := (∑ i, x i) / n
def replaceOne (x : Fin n → ℂ) (i : Fin n) := fun j => if j = i then (1 : ℂ) else x j

def witness (K m : ℕ) (x : Fin n → ℂ) :=
  geometric m (mean x) + mean (fun i => x i ^ (K-1) * geometric m (mean (replaceOne x i)))

lemma mean_bound {x : Fin n → ℂ} {B : ℝ} (hn : 0 < n) (hx : ∀ i, ‖x i‖ ≤ B) :
    ‖mean x‖ ≤ B := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold mean
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hn']
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => hx i)).trans ?_)
  simp [mul_comm]

theorem diagonal (K m : ℕ) (hn : 0 < n) :
    witness K m (fun _ : Fin n => 1) = 2 * (m : ℂ) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [witness, geometric, mean, replaceOne, hn', mul_div_cancel_left₀, two_mul]

theorem grid_bound {K : ℕ} (hK : 1 ≤ K) (m : ℕ) (x : Fin n → ℂ) (hn : 0 < n)
    (hx : ∀ i, ‖x i‖ = 1) (hp : ∀ i, x i ^ K = -1) :
    ‖witness K m x‖ ≤ 2 + (m : ℝ)^2 * (2 / n) := by
  have hw : ‖mean x‖ ≤ 1 := mean_bound hn (fun i => (hx i).le)
  have hv (i) : ‖mean (replaceOne x i)‖ ≤ 1 := by
    apply mean_bound hn
    intro j
    unfold replaceOne
    split <;> simp [hx]
  have hd (i) : ‖mean (replaceOne x i) - mean x‖ ≤ 2 / (n : ℝ) := by
    have he (j) : replaceOne x i j - x j = if j = i then 1 - x i else 0 := by
      by_cases h : j = i <;> simp [replaceOne, h]
    unfold mean
    rw [← sub_div, ← sum_sub_distrib]
    simp_rw [he]
    simp only [sum_ite_eq', mem_univ, if_true, norm_div, Complex.norm_natCast]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    simpa [hx, one_add_one_eq_two] using norm_sub_le (1 : ℂ) (x i)
  have ht (i) : x i ^ (K-1) = -conj (x i) := by
    have hn' : x i ≠ 0 := norm_ne_zero_iff.mp (by rw [hx i]; exact one_ne_zero)
    rw [unit_conj (hx i), ← one_div, ← neg_div, eq_div_iff hn', ← pow_succ,
      Nat.sub_add_cancel hK, hp]
  let E := fun i => x i ^ (K-1) * (geometric m (mean (replaceOne x i)) - geometric m (mean x))
  have he : witness K m x = (1 - conj (mean x)) * geometric m (mean x) + mean E := by
    have hs : (∑ i, x i ^ (K-1)) / (n : ℂ) = -conj (mean x) := by
      simp [ht, mean, map_sum, neg_div]
    unfold witness
    rw [sub_mul, one_mul, sub_eq_add_neg, ← neg_mul, ← hs, add_assoc]
    congr 1
    unfold E mean
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, sub_div, div_mul_eq_mul_div]
    ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add (bounded_geometric m hw) (mean_bound hn ?_))
  intro i
  unfold E
  rw [norm_mul, norm_pow, hx, one_pow, one_mul]
  exact (geometric_change m hw (hv i)).trans
    (mul_le_mul_of_nonneg_left (hd i) (sq_nonneg _))

end Lower

end GridBounds
