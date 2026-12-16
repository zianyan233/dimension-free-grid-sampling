module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite repeated midpoint subdivision of the two-endpoint quadrature rule. -/

@[expose] public section
noncomputable section

namespace GridBounds
open Complex

def edge (f : ℝ → ℂ) : ℕ → ℝ → ℝ → ℂ
  | 0, a, b => (((b - a) / 2 : ℝ) : ℂ) * (f a + f b)
  | n + 1, a, b => edge f n a ((a + b) / 2) + edge f n ((a + b) / 2) b

theorem edge_zero (f : ℝ → ℂ) (a b : ℝ) :
    edge f 0 a b = (((b - a) / 2 : ℝ) : ℂ) * (f a + f b) := rfl

theorem edge_succ (f : ℝ → ℂ) (n : ℕ) (a b : ℝ) :
    edge f (n + 1) a b = edge f n a ((a + b) / 2) + edge f n ((a + b) / 2) b := rfl

theorem edge_const (z : ℂ) (n : ℕ) (a b : ℝ) :
    edge (fun _ => z) n a b = ((b - a : ℝ) : ℂ) * z := by
  induction n generalizing a b with
  | zero =>
    simp only [edge_zero, ofReal_div, ofReal_sub, ofReal_ofNat]
    ring
  | succ n ih =>
    simp only [edge_succ, ih, ofReal_sub, ofReal_add, ofReal_div, ofReal_ofNat]
    ring

theorem edge_sub (f g : ℝ → ℂ) (n : ℕ) (a b : ℝ) :
    edge (fun x => f x - g x) n a b = edge f n a b - edge g n a b := by
  induction n generalizing a b with
  | zero => simp only [edge_zero, mul_sub, mul_add]; abel
  | succ n ih => simp only [edge_succ, ih]; abel

theorem edge_norm (f : ℝ → ℂ) (n : ℕ) (a b M : ℝ) (hab : a ≤ b)
    (hb : ∀ x : ℝ, a ≤ x → x ≤ b → ‖f x‖ ≤ M) :
    ‖edge f n a b‖ ≤ M * (b - a) := by
  induction n generalizing a b with
  | zero =>
    have hm : 0 ≤ (b - a) / 2 := div_nonneg (sub_nonneg.mpr hab) (zero_le_two : (0 : ℝ) ≤ 2)
    rw [edge_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm]
    calc
      _ ≤ ((b - a) / 2) * (‖f a‖ + ‖f b‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) hm
      _ ≤ ((b - a) / 2) * (M + M) :=
        mul_le_mul_of_nonneg_left (add_le_add (hb a le_rfl hab) (hb b hab le_rfl)) hm
      _ = _ := by ring
  | succ n ih =>
    let m := (a + b) / 2
    have ham : a ≤ m := by dsimp [m]; linarith
    have hmb : m ≤ b := by dsimp [m]; linarith
    have hL := ih (a := a) (b := m) ham (fun x hxa hxm => hb x hxa (hxm.trans hmb))
    have hR := ih (a := m) (b := b) hmb (fun x hxm hxb => hb x (ham.trans hxm) hxb)
    change ‖edge f n a m + edge f n m b‖ ≤ M * (b - a)
    calc
      _ ≤ ‖edge f n a m‖ + ‖edge f n m b‖ := norm_add_le _ _
      _ ≤ M * (m - a) + M * (b - m) := add_le_add hL hR
      _ = _ := by ring

end GridBounds
