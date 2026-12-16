module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! The positive corrected geometric tail. -/

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace GridBounds

section Positive
def tailSum (K : ℕ) (u : ℂ) : ℂ := ∑ k ∈ Ico 1 K, u ^ k

theorem tail_mul {K : ℕ} (hk : 1 ≤ K) (u : ℂ) :
    tailSum K u * (1 - u) = u - u ^ K := by
  have h := geom_sum_mul_neg u K
  rw [← sum_range_add_sum_Ico _ hk, sum_range_one, pow_zero, add_mul, one_mul] at h
  unfold tailSum
  linear_combination h

theorem poisson (u : ℂ) (hu : ‖u‖ < 1) :
    (1 + 2 * (u / (1 - u)).re) * ‖1 - u‖ ^ 2 = 1 - ‖u‖ ^ 2 := by
  have hn : 1 - u ≠ 0 := sub_ne_zero.mpr (by
    intro e
    rw [← e, norm_one] at hu
    exact lt_irrefl _ hu)
  have hz : normSq (1 - u) ≠ 0 := by rw [normSq_eq_norm_sq]; positivity
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, div_re, mul_add, add_mul, add_mul,
    mul_assoc 2 (_ / _) (normSq _), div_mul_cancel₀ _ hz,
    mul_assoc 2 (_ / _) (normSq _), div_mul_cancel₀ _ hz]
  simp only [normSq_apply, sub_re, sub_im, one_re, one_im]
  ring

theorem margin {r b D : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b)
    (h : 16 * b ≤ 1 - r) (hd : 0 ≤ D) (hd' : D ≤ 2) :
    b^2 * D^2 + 2 * (3*b) * D ≤ 1 - r^2 := by
  have hb1 : b ≤ 1 := by linarith
  have h1 : b^2 * D^2 ≤ b * 4 := by
    calc
      _ ≤ b ^ 2 * 2 ^ 2 := by gcongr
      _ ≤ b * 4 := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left hd' hb
  have hr1 : r ≤ 1 := by linarith
  nlinarith

/-- The real part of the corrected geometric tail gives nonnegative masses. -/
theorem positive {K : ℕ} (hk : 1 ≤ K) {u v : ℂ} (hu : ‖u‖ < 1)
    (hv : ‖v‖ = ‖u‖ ^ K) (small : 16 * ‖u‖ ^ K ≤ 1 - ‖u‖) :
    0 ≤ 1 - (‖u‖ ^ K)^2 + 2 * ((1 - v) * tailSum K u).re := by
  let b := ‖u‖ ^ K
  let D := ‖1 - u‖
  have hb : 0 ≤ b := by unfold b; positivity
  have hb1 : b ≤ 1 := by unfold b; linarith [norm_nonneg u]
  have hD : 0 < D := norm_pos_iff.mpr (sub_ne_zero.mpr (by
    intro e
    rw [← e, norm_one] at hu
    exact lt_irrefl _ hu))
  have hD2 : D ≤ 2 := by
    unfold D
    linarith [norm_sub_le (1 : ℂ) u, norm_one (α := ℂ)]
  let a := (1 - v) * tailSum K u
  let p := u / (1 - u)
  have herr : ‖p - a‖ * D ≤ 3 * b := by
    have hn : 1 - u ≠ 0 := norm_pos_iff.mp hD
    have hmul : (p - a) * (1 - u) = u^K + v * (u - u ^ K) := by
      unfold p a
      rw [sub_mul, div_mul_cancel₀ _ hn, mul_assoc, tail_mul hk]
      ring
    unfold D
    rw [← norm_mul, hmul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hv, norm_pow]
    have hs : ‖u - u^K‖ ≤ 2 := by
      have hn' := norm_sub_le u (u^K)
      rw [norm_pow] at hn'
      unfold b at hb1
      linarith
    change b + b * ‖u - u ^ K‖ ≤ 3 * b
    nlinarith
  have he : (p.re - a.re) * D ≤ 3 * b := by
    rw [← sub_re]
    exact (mul_le_mul_of_nonneg_right (re_le_norm _) hD.le).trans herr
  have hmain : (1 + 2 * p.re) * D ^ 2 = 1 - ‖u‖ ^ 2 := poisson u hu
  have hm := margin (norm_nonneg u) hb small hD.le hD2
  change 0 ≤ 1 - b ^ 2 + 2 * a.re
  apply nonneg_of_mul_nonneg_left _ (pow_pos hD 2)
  nlinarith only [hmain, hm, mul_le_mul_of_nonneg_right he hD.le]
end Positive

end GridBounds
