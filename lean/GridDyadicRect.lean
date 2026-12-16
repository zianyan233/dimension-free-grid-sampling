module

public import GridDyadicEdge
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Discrete contour algebra. All edges are finite and opposing interior
edges cancel at equal subdivision depths. -/

@[expose] public section
noncomputable section

namespace GridBounds
open Complex

def xy (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * I

def contour (F : ℂ → ℂ) (n : ℕ) (a b c d : ℝ) : ℂ :=
  edge (fun x => F (xy x c)) n a b - edge (fun x => F (xy x d)) n a b +
    I * (edge (fun y => F (xy b y)) n c d - edge (fun y => F (xy a y)) n c d)

theorem contour_succ (F : ℂ → ℂ) (n : ℕ) (a b c d : ℝ) :
    let x := (a + b) / 2
    let y := (c + d) / 2
    contour F (n + 1) a b c d =
      contour F n a x c y + contour F n x b c y +
      contour F n a x y d + contour F n x b y d := by
  dsimp only
  simp only [contour, edge_succ, mul_add, mul_sub]
  abel

theorem contour_sub (F G : ℂ → ℂ) (n : ℕ) (a b c d : ℝ) :
    contour (fun z => F z - G z) n a b c d = contour F n a b c d - contour G n a b c d := by
  unfold contour
  rw [edge_sub (fun x => F (xy x c)) (fun x => G (xy x c)),
    edge_sub (fun x => F (xy x d)) (fun x => G (xy x d)),
    edge_sub (fun y => F (xy b y)) (fun y => G (xy b y)),
    edge_sub (fun y => F (xy a y)) (fun y => G (xy a y))]
  simp only [mul_sub]
  abel

theorem contour_affine (A B : ℂ) (n : ℕ) (a b c d : ℝ) :
    contour (fun z => A + z * B) n a b c d = 0 := by
  induction n generalizing a b c d with
  | zero =>
    simp only [contour, edge_zero, xy, ofReal_div, ofReal_sub, ofReal_ofNat]
    ring
  | succ n ih => simp only [contour_succ, ih, add_zero]

theorem contour_norm (F : ℂ → ℂ) (n : ℕ) (a b c d M : ℝ)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hM : ∀ x y : ℝ, a ≤ x → x ≤ b → c ≤ y → y ≤ d → ‖F (xy x y)‖ ≤ M) :
    ‖contour F n a b c d‖ ≤ 2 * M * ((b - a) + (d - c)) := by
  let B := edge (fun x => F (xy x c)) n a b
  let T := edge (fun x => F (xy x d)) n a b
  let R := edge (fun y => F (xy b y)) n c d
  let L := edge (fun y => F (xy a y)) n c d
  have hB : ‖B‖ ≤ M * (b - a) :=
    edge_norm _ n a b M hab (fun x hx hx' => hM x c hx hx' le_rfl hcd)
  have hT : ‖T‖ ≤ M * (b - a) :=
    edge_norm _ n a b M hab (fun x hx hx' => hM x d hx hx' hcd le_rfl)
  have hR : ‖R‖ ≤ M * (d - c) :=
    edge_norm _ n c d M hcd (fun y hy hy' => hM b y hab le_rfl hy hy')
  have hL : ‖L‖ ≤ M * (d - c) :=
    edge_norm _ n c d M hcd (fun y hy hy' => hM a y le_rfl hab hy hy')
  change ‖B - T + I * (R - L)‖ ≤ _
  calc
    _ ≤ ‖B - T‖ + ‖I * (R - L)‖ := norm_add_le _ _
    _ = ‖B - T‖ + ‖R - L‖ := by rw [norm_mul, norm_I, one_mul]
    _ ≤ (‖B‖ + ‖T‖) + (‖R‖ + ‖L‖) := add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
    _ ≤ (M * (b - a) + M * (b - a)) + (M * (d - c) + M * (d - c)) :=
      add_le_add (add_le_add hB hT) (add_le_add hR hL)
    _ = _ := by ring

theorem contour_period (F : ℂ → ℂ) (n : ℕ) (a b c d : ℝ)
    (hp : ∀ x : ℝ, F (xy x c) = F (xy x d)) :
    contour F n a b c d =
      I * (edge (fun y => F (xy b y)) n c d - edge (fun y => F (xy a y)) n c d) := by
  have h : (fun x => F (xy x c)) = (fun x => F (xy x d)) := funext hp
  rw [contour, h, sub_self, zero_add]

end GridBounds
