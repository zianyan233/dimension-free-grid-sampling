module

public import GridDyadicRect
import Mathlib.Analysis.BoxIntegral.Box.SubboxInduction
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A discrete contour estimate by midpoint induction on geometric boxes.
This proof uses a point-local affine bound and has no integrals or calculus imports. -/

open Complex Set Filter BoxIntegral
open scoped Topology

namespace GridBounds

private abbrev Box2 := Box (Fin 2)

private noncomputable def boxXY (p : Fin 2 → ℝ) : ℂ := xy (p 0) (p 1)

private theorem continuous_boxXY : Continuous boxXY := by
  unfold boxXY xy
  have h0 : Continuous (fun p : Fin 2 → ℝ => p 0) := continuous_apply 0
  have h1 : Continuous (fun p : Fin 2 → ℝ => p 1) := continuous_apply 1
  exact (Complex.continuous_ofReal.comp h0).add
    ((Complex.continuous_ofReal.comp h1).mul continuous_const)

private noncomputable def boxLength (J : Box2) : ℝ :=
  (J.upper 0 - J.lower 0) + (J.upper 1 - J.lower 1)

private noncomputable def boxContour (F : ℂ → ℂ) (n : ℕ) (J : Box2) : ℂ :=
  contour F n (J.lower 0) (J.upper 0) (J.lower 1) (J.upper 1)

private theorem boxLength_split (J : Box2) (s : Set (Fin 2)) :
    boxLength (J.splitCenterBox s) = boxLength J / 2 := by
  unfold boxLength
  simp only [Box.upper_sub_lower_splitCenterBox]
  ring

private theorem boxContour_split (F : ℂ → ℂ) (n : ℕ) (J : Box2) :
    boxContour F (n + 1) J =
      boxContour F n (J.splitCenterBox ∅) +
      boxContour F n (J.splitCenterBox {0}) +
      boxContour F n (J.splitCenterBox {1}) +
      boxContour F n (J.splitCenterBox univ) := by
  classical
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := Ne.symm h01
  simp [boxContour, contour_succ, Box.splitCenterBox, Set.piecewise, h01, h10]

private theorem box_dist_le (J : Box2) {p q : Fin 2 → ℝ}
    (hp : p ∈ Box.Icc J) (hq : q ∈ Box.Icc J) :
    ‖boxXY p - boxXY q‖ ≤ boxLength J := by
  have hA : |p 0 - q 0| ≤ J.upper 0 - J.lower 0 :=
    abs_le.mpr ⟨by linarith [hp.1 0, hq.2 0], by linarith [hp.2 0, hq.1 0]⟩
  have hB : |p 1 - q 1| ≤ J.upper 1 - J.lower 1 :=
    abs_le.mpr ⟨by linarith [hp.1 1, hq.2 1], by linarith [hp.2 1, hq.1 1]⟩
  have he : boxXY p - boxXY q =
      ((p 0 - q 0 : ℝ) : ℂ) + ((p 1 - q 1 : ℝ) : ℂ) * I := by
    simp only [boxXY, xy, ofReal_sub]
    ring
  rw [he]
  calc
    _ ≤ ‖((p 0 - q 0 : ℝ) : ℂ)‖ + ‖((p 1 - q 1 : ℝ) : ℂ) * I‖ := norm_add_le _ _
    _ = |p 0 - q 0| + |p 1 - q 1| := by
      simp only [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ _ := add_le_add hA hB

private theorem boxContour_small (F : ℂ → ℂ) (I₀ : Box2)
    (hf : ∀ p ∈ Box.Icc I₀, ∀ γ : ℝ, 0 < γ →
      ∃ δ > 0, ∃ A B : ℂ, ∀ w : ℂ, dist w (boxXY p) < δ →
        ‖F w - (A + w * B)‖ ≤ γ * ‖w - boxXY p‖)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ‖boxContour F n I₀‖ ≤ ε * boxLength I₀ ^ 2 := by
  classical
  let P : Box2 → Prop := fun J =>
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ‖boxContour F n J‖ ≤ ε * boxLength J ^ 2
  change P I₀
  refine Box.subbox_induction_on' (p := P) I₀ ?_ ?_
  · intro J _hle hchild
    obtain ⟨N00, h00⟩ := hchild (∅ : Set (Fin 2))
    obtain ⟨N10, h10⟩ := hchild ({0} : Set (Fin 2))
    obtain ⟨N01, h01⟩ := hchild ({1} : Set (Fin 2))
    obtain ⟨N11, h11⟩ := hchild (univ : Set (Fin 2))
    let N := max (max N00 N10) (max N01 N11)
    have hN00 : N00 ≤ N := (le_max_left N00 N10).trans (le_max_left _ _)
    have hN10 : N10 ≤ N := (le_max_right N00 N10).trans (le_max_left _ _)
    have hN01 : N01 ≤ N := (le_max_left N01 N11).trans (le_max_right _ _)
    have hN11 : N11 ≤ N := (le_max_right N01 N11).trans (le_max_right _ _)
    refine ⟨N + 1, ?_⟩
    intro n hn
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero N hn)
    | succ n =>
      have hN : N ≤ n := Nat.succ_le_succ_iff.mp hn
      let Z00 := boxContour F n (J.splitCenterBox ∅)
      let Z10 := boxContour F n (J.splitCenterBox {0})
      let Z01 := boxContour F n (J.splitCenterBox {1})
      let Z11 := boxContour F n (J.splitCenterBox univ)
      let C := ε * (boxLength J / 2)^2
      have hZ00 : ‖Z00‖ ≤ C := by simpa only [Z00, C, boxLength_split] using h00 n (hN00.trans hN)
      have hZ10 : ‖Z10‖ ≤ C := by simpa only [Z10, C, boxLength_split] using h10 n (hN10.trans hN)
      have hZ01 : ‖Z01‖ ≤ C := by simpa only [Z01, C, boxLength_split] using h01 n (hN01.trans hN)
      have hZ11 : ‖Z11‖ ≤ C := by simpa only [Z11, C, boxLength_split] using h11 n (hN11.trans hN)
      rw [boxContour_split]
      change ‖Z00 + Z10 + Z01 + Z11‖ ≤ ε * boxLength J ^ 2
      calc
        _ ≤ ‖Z00 + Z10 + Z01‖ + ‖Z11‖ := norm_add_le _ _
        _ ≤ (‖Z00 + Z10‖ + ‖Z01‖) + ‖Z11‖ :=
          add_le_add_left (norm_add_le (Z00 + Z10) Z01) ‖Z11‖
        _ ≤ ((‖Z00‖ + ‖Z10‖) + ‖Z01‖) + ‖Z11‖ :=
          add_le_add_left (add_le_add_left (norm_add_le Z00 Z10) ‖Z01‖) ‖Z11‖
        _ ≤ C + C + C + C := add_le_add (add_le_add (add_le_add hZ00 hZ10) hZ01) hZ11
        _ = _ := by dsimp only [C]; ring
  · intro z hz
    let zc := boxXY z
    have hhalf : 0 < ε / 2 := div_pos hε zero_lt_two
    obtain ⟨δ, hδ, A, B, hnear⟩ := hf z hz (ε / 2) hhalf
    let U := boxXY ⁻¹' Metric.ball zc δ
    have hU : U ∈ 𝓝 z :=
      continuous_boxXY.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds zc hδ)
    refine ⟨U, mem_nhdsWithin_of_mem_nhds hU, ?_⟩
    intro J _hJI _m hzJ hJU _hlen
    let L : ℂ → ℂ := fun w => A + w * B
    have hM (x y : ℝ) (hxa : J.lower 0 ≤ x) (hxb : x ≤ J.upper 0)
        (hyc : J.lower 1 ≤ y) (hyd : y ≤ J.upper 1) :
        ‖F (xy x y) - L (xy x y)‖ ≤ (ε / 2) * boxLength J := by
      let p : Fin 2 → ℝ := ![x, y]
      have hp : p ∈ Box.Icc J := by
        constructor
        · intro i
          fin_cases i
          · exact hxa
          · exact hyc
        · intro i
          fin_cases i
          · exact hxb
          · exact hyd
      have hdist : dist (boxXY p) zc < δ := hJU hp
      have hbound : ‖boxXY p - zc‖ ≤ boxLength J := box_dist_le J hp hzJ
      change ‖F (boxXY p) - (A + boxXY p * B)‖ ≤ _
      exact (hnear (boxXY p) hdist).trans (mul_le_mul_of_nonneg_left hbound hhalf.le)
    refine ⟨0, ?_⟩
    intro n _hn
    have hnorm := contour_norm (fun w => F w - L w) n
      (J.lower 0) (J.upper 0) (J.lower 1) (J.upper 1) ((ε / 2) * boxLength J)
      (J.lower_lt_upper 0).le (J.lower_lt_upper 1).le hM
    have hL : contour L n (J.lower 0) (J.upper 0) (J.lower 1) (J.upper 1) = 0 :=
      contour_affine A B n (J.lower 0) (J.upper 0) (J.lower 1) (J.upper 1)
    rw [contour_sub F L, hL, sub_zero] at hnorm
    calc
      _ ≤ 2 * ((ε / 2) * boxLength J) * boxLength J := hnorm
      _ = _ := by ring

public theorem contour_small_of_affine (F : ℂ → ℂ) (a b c d : ℝ) (hab : a < b) (hcd : c < d)
    (hf : ∀ x y : ℝ, a ≤ x → x ≤ b → c ≤ y → y ≤ d → ∀ γ : ℝ, 0 < γ →
      ∃ δ > 0, ∃ A B : ℂ, ∀ w : ℂ, dist w (xy x y) < δ →
        ‖F w - (A + w * B)‖ ≤ γ * ‖w - xy x y‖)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ‖contour F n a b c d‖ ≤ ε * ((b - a) + (d - c)) ^ 2 := by
  let J : Box2 :=
    ⟨![a, c], ![b, d], by
      intro i
      fin_cases i
      · exact hab
      · exact hcd⟩
  exact boxContour_small F J
    (fun p hp => hf (p 0) (p 1) (hp.1 0) (hp.2 0) (hp.1 1) (hp.2 1)) hε

end GridBounds
