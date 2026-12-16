module

public import GridPositive
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pure finite algebra of the cyclic weights, inversion, and scaled expression. -/

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace GridBounds

section Roots
private theorem grid_complex_sum_div {ι : Type*} (s : Finset ι) (f : ι → ℂ) (a : ℂ) :
    (∑ i ∈ s, f i) / a = ∑ i ∈ s, f i / a := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

def scaled (K : ℕ) (r : ℝ) (z : ℂ) (k : ℕ) (s : ℂ) : ℂ :=
  if k = 0 then 1 else
  ((1 - (r : ℂ)^K * s^K) * (r * z)^k +
    (s^K - (r : ℂ)^K) * (r * conj z)^(K-k)) / (1 - ((r : ℂ)^K)^2)

theorem scaled_eval (K : ℕ) (r : ℝ) (z : ℂ) (k : ℕ) (hb : r^K < 1) (hr : 0 ≤ r) :
    scaled K r z k r = (r : ℂ)^k * z^k := by
  have hd : (1 - ((r : ℂ)^K)^2) ≠ 0 := by
    have h : 0 < 1 - (r^K)^2 := by nlinarith [pow_nonneg hr K]
    exact_mod_cast h.ne'
  unfold scaled
  split_ifs with h
  · simp [h]
  · rw [sub_self, zero_mul, add_zero, ← sq, mul_div_cancel_left₀ _ hd, mul_pow]

def kernel (K : ℕ) (r : ℝ) (z s w : ℂ) : ℂ :=
  ∑ k ∈ range K, scaled K r z k s / (s * w)^k

lemma unit_conj {x : ℂ} (hx : ‖x‖ = 1) : conj x = x⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [mul_comm, mul_conj, normSq_eq_norm_sq, hx]
  simp

lemma kernel_term {K k : ℕ} {s w : ℂ} (hs : ‖s‖ = 1) (hw : ‖w‖ = 1)
    (hwK : w^K = 1) (hk : k ∈ Ico 1 K) (r : ℝ) (z : ℂ) :
    scaled K r z k s / (s*w)^k =
    let a := 1 - (r : ℂ)^K * s^K
    let u := (r : ℂ) * z / (s*w)
    (a * u^k + conj (a * u^(K-k))) / (1 - ((r : ℂ)^K)^2) := by
  obtain ⟨hk1,hkK⟩ := mem_Ico.mp hk
  have hs0 : s ≠ 0 := norm_ne_zero_iff.mp (by rw [hs]; exact one_ne_zero)
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)
  have hpow : (s*w)^(K-k) = s^K / (s*w)^k := by
    rw [eq_div_iff (pow_ne_zero _ (mul_ne_zero hs0 hw0)), ← pow_add,
        Nat.sub_add_cancel hkK.le, mul_pow, hwK, mul_one]
  unfold scaled
  rw [if_neg (by omega)]
  dsimp only
  rw [map_mul, map_sub, map_one, map_mul, map_pow, conj_ofReal, map_pow,
    unit_conj hs, map_pow, map_div₀, map_mul, conj_ofReal,
    unit_conj (show ‖s*w‖ = 1 by rw [norm_mul, hs, hw, one_mul]),
    div_inv_eq_mul, mul_pow (_ * conj z), hpow, inv_pow, div_pow]
  rw [div_right_comm, add_div, mul_div_assoc, mul_div_assoc]
  congr 2
  have hc : (s*w)^k ≠ 0 := pow_ne_zero _ (mul_ne_zero hs0 hw0)
  have hd : s^K ≠ 0 := pow_ne_zero _ hs0
  field_simp

theorem kernel_formula {K : ℕ} {s w : ℂ} (hs : ‖s‖ = 1) (hw : ‖w‖ = 1)
    (hwK : w^K = 1) (hk : 1 ≤ K) (r : ℝ) (z : ℂ) :
    kernel K r z s w = ((1 + 2 * ((1 - (r : ℂ)^K * s^K) *
       tailSum K (r * z / (s*w))).re / (1 - (r^K)^2) : ℝ) : ℂ) := by
  let a := 1 - (r : ℂ)^K * s^K
  let u := (r : ℂ)*z / (s*w)
  have h := sum_Ico_reflect (fun k => conj (a * u^k)) 1 (m := K) (n := K) (by omega)
  rw [show K+1-K = 1 by omega, show K+1-1 = K by omega] at h
  unfold kernel
  rw [← sum_range_add_sum_Ico _ hk, sum_range_one, pow_zero, div_one,
      show scaled K r z 0 s = 1 by simp [scaled]]
  rw [sum_congr (s₁ := Ico 1 K) rfl (fun k h' => kernel_term hs hw hwK h' r z)]
  dsimp only
  rw [← grid_complex_sum_div, sum_add_distrib, h, ← map_sum, ← mul_sum, add_conj]
  simp only [ofReal_add, ofReal_one, ofReal_div, ofReal_sub, ofReal_pow, tailSum]

/-- The primitive root conditions written out to avoid choosing an argument. -/
structure Generator (K : ℕ) (q : ℂ) : Prop where
  unit : ‖q‖ = 1
  period : q ^ K = 1
  inj : ∀ k l : ℕ, k < K → l < K → q^k = q^l → k = l

variable {K : ℕ} {q : ℂ}

lemma orthogonal (g : Generator K q) {k l : ℕ} (hk : k < K) (hl : l < K) :
    (∑ j : Fin K, (q ^ j.val)^k / (q ^ j.val)^l) = if l = k then (K : ℂ) else 0 := by
  have hn : q ≠ 0 := norm_ne_zero_iff.mp (by rw [g.unit]; exact one_ne_zero)
  have eq (j : ℕ) : (q^j)^k / (q^j)^l = (q^k / q^l)^j := by
    rw [div_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm j k, mul_comm j l]
  simp_rw [eq]
  rw [Fin.sum_univ_eq_sum_range (fun j => (q^k / q^l)^j)]
  split_ifs with h
  · subst l
    simp [div_self (pow_ne_zero _ hn)]
  · have hd : 1 - q^k / q^l ≠ 0 := by
      apply sub_ne_zero.mpr
      exact fun he => h (g.inj k l hk hl ((div_eq_one_iff_eq (pow_ne_zero _ hn)).mp he.symm)).symm
    have h0 := geom_sum_mul_neg (q^k / q^l) K
    rw [div_pow, ← pow_mul, ← pow_mul, mul_comm k K, mul_comm l K,
        pow_mul, pow_mul, g.period, one_pow, one_pow, div_one, sub_self] at h0
    exact (mul_eq_zero.mp h0).resolve_right hd

lemma inversion (g : Generator K q) {s : ℂ} (hs : ‖s‖ = 1) (r : ℝ) (z : ℂ)
    (k : ℕ) (hk : k < K) :
    scaled K r z k s = s^k * ∑ j : Fin K,
      (kernel K r z s (q^j.val) / K) * (q^j.val)^k := by
  have hK : (K : ℂ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have hs0 : s ≠ 0 := norm_ne_zero_iff.mp (by rw [hs]; exact one_ne_zero)
  have eq (j : Fin K) (l : ℕ) :
      scaled K r z l s / (s*q^j.val)^l / (K : ℂ) * (q^j.val)^k =
      (scaled K r z l s / s^l / K) * ((q^j.val)^k / (q^j.val)^l) := by
    rw [mul_pow]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  unfold kernel
  simp_rw [grid_complex_sum_div, sum_mul, eq]
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [sum_congr (s₁ := range K) rfl (fun l hl =>
    congrArg (fun x => scaled K r z l s / s^l / K * x) (orthogonal g hk (mem_range.mp hl)))]
  simp only [mul_ite, mul_zero, sum_ite_eq', mem_range, hk, if_true]
  field_simp

def weight (K : ℕ) (r : ℝ) (z s w : ℂ) : ℝ :=
  (1 + 2 * ((1 - (r : ℂ)^K * s^K) * tailSum K (r * z / (s*w))).re /
    (1 - (r^K)^2)) / K

theorem weight_pos {s w z : ℂ} (hk : 1 ≤ K) (hs : ‖s‖ = 1) (hw : ‖w‖ = 1)
    (hz : ‖z‖ = 1) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (small : 16*r^K ≤ 1-r) : 0 ≤ weight K r z s w := by
  have ht : ‖(r : ℂ)*z / (s*w)‖ = r := by
    rw [norm_div, norm_mul, norm_mul, hz, hs, hw, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr, mul_one, mul_one, div_one]
  have hv : ‖(r : ℂ)^K * s^K‖ = r^K := by
    rw [norm_mul, norm_pow, norm_pow, hs, one_pow, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr]
  have h := positive hk (ht.trans_lt hr1) (hv.trans (congrArg (· ^ K) ht.symm)) (by rwa [ht])
  rw [ht] at h
  have hd : 0 < 1 - (r^K)^2 := by
    have : r^K < 1 := by linarith
    nlinarith [pow_pos hr K]
  unfold weight
  apply div_nonneg _ (Nat.cast_nonneg _)
  rw [← neg_le_iff_add_nonneg, ← neg_div, div_le_iff₀ hd]
  linarith
end Roots

end GridBounds
