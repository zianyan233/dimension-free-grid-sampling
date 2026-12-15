import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! Finite-grid interpolation. The disc variable s is the reciprocal Laurent parameter.
All moments are scaled by s^k to make them entire. -/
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
    fun_prop (disch := exact ha _ _)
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
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
    hf.diffContOnCl bd hmem
  rw [fac r (fun a i => z i ^ e a i) (fun a i => hv i _ (he a i)), norm_mul,
    norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr] at h
  exact h

end Transfer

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

section Roots
def scaled (K : ℕ) (r : ℝ) (z : ℂ) (k : ℕ) (s : ℂ) : ℂ :=
  if k = 0 then 1 else
  ((1 - (r : ℂ)^K * s^K) * (r * z)^k +
    (s^K - (r : ℂ)^K) * (r * conj z)^(K-k)) / (1 - ((r : ℂ)^K)^2)

theorem scaled_diff (K : ℕ) (r : ℝ) (z : ℂ) (k : ℕ) :
    Differentiable ℂ (scaled K r z k) := by
  unfold scaled
  split_ifs <;> fun_prop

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
  rw [← sum_div, sum_add_distrib, h, ← map_sum, ← mul_sum, add_conj]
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
  simp_rw [sum_div, sum_mul, eq]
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

#print axioms transfer
#print axioms positive
#print axioms cyclic_upper
#print axioms diagonal
#print axioms grid_bound
#print axioms reflection_cancel
end GridBounds
