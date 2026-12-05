module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bertschinger, Henry Förster, Fabian
   Klute, Irene Parada, Patrick Schnider, Birgit Vogtenhuber, "Bowties and Hourglasses:
   Intersections of Double-Wedges (or Stabbing and Avoiding Line Segments)", arXiv:2604.23330,
   https://arxiv.org/abs/2604.23330. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23330.Defs
public import Papers.arxiv_2604_23330.GallaiUpper
public import Mathlib.Data.Finset.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regular 9-Gon Construction, Claim 3.4 (`T(3)`), and Two-Line Witness for Literal Claim 3.5

This module constructs the regular 9-gon family `paperNineGonFamily` (`main.tex:287-354`) and its
Case-1 repair `repairedNineGonFamily`, proves Claim 3.4 (`lem:3piercing`, `main.tex:356-358`) and
the `T(3)` property of the repaired family (`repairedNineGonFamily_hasT3`), and constructs the
explicit two-line piercing witness (`paperNineGonFamily_prolonged_pierceable_by_two`) refuting the
literal second half of Claim 3.5 (`lem:2missing`, `main.tex:378-380`). The companion module
`GallaiLower` proves the incidence identities, `not_one_line_pierces_green`,
`not_claim_2missing_literal`, non-2-pierceability of `repairedNineGonFamily`, and Theorem 3.3.

## Main definitions

* `ngPt`, `greenSeg`, `redAntiSeg`, `wPt`, `uPt`, `purpleAntiSeg`, `purpleTildeAntiSeg`:
  regular 9-gon vertices and the 36 literal family elements (`main.tex:288-354`).
* `paperNineGonFamily`: the literal 36-element family `ℱ`.
* `step3AntiSeg`, `repairedNineGonFamily`: the Case-1 repaired 45-element family `ℱ'`.

## Main results

* `paperNineGonFamily_prolonged_pierceable_by_two`: two-line piercing witness for literal `ℱ`
  (even with `ε`-prolonged purple anti-segments for `0 ≤ ε ≤ 1/16`).
* `repairedNineGonFamily_hasT3`, `claim_3piercing`: `T(3)` property for `ℱ'` and `ℱ` (Claim 3.4).
-/

public section

noncomputable section

namespace Papers.arxiv_2604_23330

/-! ### Circle geometry and regular 9-gon construction (`main.tex:288-354`) -/

/-- The unit-circle point `(cos θ, sin θ)`. -/
@[expose] def circlePt (θ : ℝ) : Pt := mkPt (Real.cos θ) (Real.sin θ)

@[simp] theorem circlePt_coord0 (θ : ℝ) : circlePt θ 0 = Real.cos θ := mkPt_zero _ _
@[simp] theorem circlePt_coord1 (θ : ℝ) : circlePt θ 1 = Real.sin θ := mkPt_one _ _

/-- Exact 3-point determinant on the unit circle:
`det(p(α), p(β), p(γ)) = 4 sin((β - α)/2) sin((γ - β)/2) sin((γ - α)/2)`. -/
theorem circle_det_eq (α β γ : ℝ) :
    (Real.cos β - Real.cos α) * (Real.sin γ - Real.sin α) -
      (Real.sin β - Real.sin α) * (Real.cos γ - Real.cos α) =
    4 * Real.sin ((β - α) / 2) * Real.sin ((γ - β) / 2) * Real.sin ((γ - α) / 2) := by
  have h1 : (Real.cos β - Real.cos α) * (Real.sin γ - Real.sin α) -
      (Real.sin β - Real.sin α) * (Real.cos γ - Real.cos α) =
      Real.sin (β - α) + Real.sin (γ - β) - Real.sin (γ - α) := by
    rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
  rw [h1]
  set A : ℝ := (β - α) / 2
  set B : ℝ := (γ - β) / 2
  have hba : β - α = 2 * A := by dsimp [A]; ring
  have hgb : γ - β = 2 * B := by dsimp [B]; ring
  have hga2 : (γ - α) / 2 = A + B := by dsimp [A, B]; ring
  have hga : γ - α = 2 * (A + B) := by dsimp [A, B]; ring
  rw [hga2, hba, hgb, hga, Real.sin_two_mul, Real.sin_two_mul, Real.sin_two_mul,
    Real.sin_add, Real.cos_add]
  have hA := Real.sin_sq_add_cos_sq A
  have hB := Real.sin_sq_add_cos_sq B
  linear_combination -2 * Real.sin A * Real.cos A * hB - 2 * Real.sin B * Real.cos B * hA

/-- Positive orientation of three counter-clockwise points on the unit circle. -/
theorem circle_det_pos {α β γ : ℝ} (h1 : α < β) (h2 : β < γ)
    (h3 : γ < α + 2 * Real.pi) :
    0 < (Real.cos β - Real.cos α) * (Real.sin γ - Real.sin α) -
        (Real.sin β - Real.sin α) * (Real.cos γ - Real.cos α) := by
  rw [circle_det_eq]
  have hs1 : 0 < Real.sin ((β - α) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs2 : 0 < Real.sin ((γ - β) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs3 : 0 < Real.sin ((γ - α) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  positivity

private theorem circlePt_ne {α β : ℝ} (h1 : α < β) (h2 : β < α + 2 * Real.pi) :
    circlePt α ≠ circlePt β := by
  intro h
  have h0 : Real.cos α = Real.cos β := by
    have := congrArg (fun p : Pt ↦ p 0) h; simpa [circlePt] using this
  have h1' : Real.sin α = Real.sin β := by
    have := congrArg (fun p : Pt ↦ p 1) h; simpa [circlePt] using this
  have hcos : Real.cos (β - α) = 1 := by
    rw [Real.cos_sub, ← h0, ← h1', ← sq, ← sq, Real.cos_sq_add_sin_sq]
  have hsin_pos : 0 < Real.sin ((β - α) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h2mul : Real.cos (β - α) = 2 * Real.cos ((β - α) / 2) ^ 2 - 1 := by
    have h2 : 2 * ((β - α) / 2) = β - α := by ring
    simpa only [h2] using Real.cos_two_mul ((β - α) / 2)
  have hcs := Real.sin_sq_add_cos_sq ((β - α) / 2)
  nlinarith [sq_pos_of_pos hsin_pos]

/-- The `k`-th vertex `p_k = (cos(2πk/9), sin(2πk/9))` of the regular 9-gon (`main.tex:289`). -/
@[expose] def ngPt (k : Fin 9) : Pt :=
  circlePt (2 * Real.pi / 9 * (k.val : ℝ))

theorem ngPt_eq_circlePt (k : Fin 9) : ngPt k = circlePt (2 * Real.pi / 9 * (k.val : ℝ)) := rfl

theorem ngPt_angle_eq (m : ℕ) :
    circlePt (2 * Real.pi / 9 * (m : ℝ)) = ngPt ⟨m % 9, Nat.mod_lt m (by decide)⟩ := by
  have hdiv : (m : ℝ) = ((m % 9 : ℕ) : ℝ) + 9 * ((m / 9 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div m 9).symm
  have hcast : (((m / 9 : ℕ) : ℤ) : ℝ) = ((m / 9 : ℕ) : ℝ) := Int.cast_natCast _
  have hang : 2 * Real.pi / 9 * (m : ℝ) =
      2 * Real.pi / 9 * ((m % 9 : ℕ) : ℝ) + ((m / 9 : ℕ) : ℤ) * (2 * Real.pi) := by
    rw [hdiv, hcast]; ring
  dsimp [ngPt, circlePt]
  rw [hang, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem ngPt_injective : Function.Injective ngPt := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hpi := Real.pi_pos
    have h1 : 2 * Real.pi / 9 * (i.val : ℝ) < 2 * Real.pi / 9 * (j.val : ℝ) := by
      have : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hlt
      nlinarith
    have h2 : 2 * Real.pi / 9 * (j.val : ℝ) < 2 * Real.pi / 9 * (i.val : ℝ) + 2 * Real.pi := by
      have : (j.val : ℝ) - (i.val : ℝ) < 9 := by
        have hi : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
        have hj : (j.val : ℝ) < 9 := by exact_mod_cast j.isLt
        linarith
      nlinarith
    exact circlePt_ne h1 h2 hij
  · have hpi := Real.pi_pos
    have h1 : 2 * Real.pi / 9 * (j.val : ℝ) < 2 * Real.pi / 9 * (i.val : ℝ) := by
      have : (j.val : ℝ) < (i.val : ℝ) := by exact_mod_cast hgt
      nlinarith
    have h2 : 2 * Real.pi / 9 * (i.val : ℝ) < 2 * Real.pi / 9 * (j.val : ℝ) + 2 * Real.pi := by
      have : (i.val : ℝ) - (j.val : ℝ) < 9 := by
        have hj : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
        have hi : (i.val : ℝ) < 9 := by exact_mod_cast i.isLt
        linarith
      nlinarith
    exact circlePt_ne h1 h2 hij.symm

/-- Scale constant `λ = 1 / (2 cos(2π/9)) ≈ 0.6527036` governing `w_k` and `u_k`. -/
@[expose] def ngLam : ℝ := 1 / (2 * Real.cos (2 * Real.pi / 9))

theorem ngLam_eq : ngLam = 1 / (2 * Real.cos (2 * Real.pi / 9)) := rfl

theorem cos_two_pi_div_nine_pos : 0 < Real.cos (2 * Real.pi / 9) := by
  have hpi := Real.pi_pos
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

theorem ngLam_pos : 0 < ngLam := by
  dsimp [ngLam]; have := cos_two_pi_div_nine_pos; positivity

/-- The `k`-th green segment `g_k = [p_k, p_{k+3}]` (`main.tex:293`). -/
@[expose] def greenSeg (k : Fin 9) : Segment2D where
  p := ngPt k
  q := ngPt (k + 3)
  hne := fun h ↦ absurd (ngPt_injective h) (by fin_cases k <;> decide)

@[simp] theorem greenSeg_p (k : Fin 9) : (greenSeg k).p = ngPt k := rfl
@[simp] theorem greenSeg_q (k : Fin 9) : (greenSeg k).q = ngPt (k + 3) := rfl

/-- The `k`-th red anti-segment `r_k` avoiding the open segment `(p_k, p_{k+4})`
(`main.tex:349`). -/
@[expose] def redAntiSeg (k : Fin 9) : AntiSegment2D where
  comp := ⟨ngPt k, ngPt (k + 4), fun h ↦ absurd (ngPt_injective h) (by fin_cases k <;> decide)⟩
  openComplement := true

/-- The `k`-th outer vertex `w_k = line(p_{k-1}, p_k) ∩ line(p_{k+1}, p_{k+2})`
(`main.tex:352`). -/
@[expose] def wPt (k : Fin 9) : Pt := ngLam • (ngPt k + ngPt (k + 1))

theorem wPt_eq (k : Fin 9) : wPt k = ngLam • (ngPt k + ngPt (k + 1)) := rfl

/-- The `k`-th inner intersection vertex `u_k = g_{k+2} ∩ g_{k+4}` (`main.tex:352`).
Note that the second endpoint of `q̃_k` (`g_{k+3} ∩ g_{k+5}`) is `uPt (k + 1)`. -/
@[expose] def uPt (k : Fin 9) : Pt :=
  ngLam • circlePt (2 * Real.pi / 9 * ((k.val : ℝ) + 9 / 2))

theorem uPt_eq (k : Fin 9) :
    uPt k = ngLam • circlePt (2 * Real.pi / 9 * ((k.val : ℝ) + 9 / 2)) := rfl

/-! ### Fixed-point integer interval arithmetic for exact trig verification -/

private abbrev ivD : ℤ := 100000

private structure Iv where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq

private def ivContains (I : Iv) (x : ℝ) : Prop :=
  (I.lo : ℝ) / (ivD : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ) / (ivD : ℝ)

private def ivAdd (a b : Iv) : Iv := ⟨a.lo + b.lo, a.hi + b.hi⟩
private def ivNeg (a : Iv) : Iv := ⟨-a.hi, -a.lo⟩
private def ivSub (a b : Iv) : Iv := ⟨a.lo - b.hi, a.hi - b.lo⟩
private def ivScale (k : ℤ) (a : Iv) : Iv :=
  if 0 ≤ k then ⟨k * a.lo, k * a.hi⟩ else ⟨k * a.hi, k * a.lo⟩

private def ivMul (a b : Iv) : Iv :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  let mn := min (min p1 p2) (min p3 p4)
  let mx := max (max p1 p2) (max p3 p4)
  ⟨mn / ivD, -((-mx) / ivD)⟩

private def ivPos (a : Iv) : Bool := decide (0 < a.lo)

private theorem ivD_pos : (0 : ℝ) < (ivD : ℝ) := by norm_num [ivD]

private theorem ivContains_add {a b : Iv} {x y : ℝ}
    (hx : ivContains a x) (hy : ivContains b y) : ivContains (ivAdd a b) (x + y) := by
  refine ⟨?_, ?_⟩ <;> simp only [ivAdd, Int.cast_add, add_div] <;> linarith [hx.1, hx.2, hy.1, hy.2]

private theorem ivContains_neg {a : Iv} {x : ℝ} (hx : ivContains a x) :
    ivContains (ivNeg a) (-x) := by
  refine ⟨?_, ?_⟩ <;> simp only [ivNeg, Int.cast_neg, neg_div] <;> linarith [hx.1, hx.2]

private theorem ivContains_sub {a b : Iv} {x y : ℝ}
    (hx : ivContains a x) (hy : ivContains b y) : ivContains (ivSub a b) (x - y) := by
  refine ⟨?_, ?_⟩ <;> simp only [ivSub, Int.cast_sub, sub_div] <;> linarith [hx.1, hx.2, hy.1, hy.2]

private theorem ivContains_scale (k : ℤ) {a : Iv} {x : ℝ} (hx : ivContains a x) :
    ivContains (ivScale k a) ((k : ℝ) * x) := by
  dsimp [ivScale, ivContains] at hx ⊢
  split_ifs with hk
  · have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    simp only [Int.cast_mul, mul_div_assoc]
    exact ⟨mul_le_mul_of_nonneg_left hx.1 hkR, mul_le_mul_of_nonneg_left hx.2 hkR⟩
  · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hk
    simp only [Int.cast_mul, mul_div_assoc]
    exact ⟨mul_le_mul_of_nonpos_left hx.2 hkR, mul_le_mul_of_nonpos_left hx.1 hkR⟩

private theorem ivContains_mul {a b : Iv} {x y : ℝ}
    (hx : ivContains a x) (hy : ivContains b y) : ivContains (ivMul a b) (x * y) := by
  have hD := ivD_pos
  have hx' : (a.lo : ℝ) ≤ x * (ivD : ℝ) ∧ x * (ivD : ℝ) ≤ (a.hi : ℝ) :=
    ⟨(div_le_iff₀ hD).1 hx.1, (le_div_iff₀ hD).1 hx.2⟩
  have hy' : (b.lo : ℝ) ≤ y * (ivD : ℝ) ∧ y * (ivD : ℝ) ≤ (b.hi : ℝ) :=
    ⟨(div_le_iff₀ hD).1 hy.1, (le_div_iff₀ hD).1 hy.2⟩
  set mn : ℤ := min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi))
  set mx : ℤ := max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))
  have hprod_ge : (mn : ℝ) ≤ (x * (ivD : ℝ)) * (y * (ivD : ℝ)) := by
    have h1 : (mn : ℝ) ≤ (a.lo : ℝ) * (b.lo : ℝ) := by
      exact_mod_cast (min_le_left _ _).trans (min_le_left _ _)
    have h2 : (mn : ℝ) ≤ (a.lo : ℝ) * (b.hi : ℝ) := by
      exact_mod_cast (min_le_left _ _).trans (min_le_right _ _)
    have h3 : (mn : ℝ) ≤ (a.hi : ℝ) * (b.lo : ℝ) := by
      exact_mod_cast (min_le_right _ _).trans (min_le_left _ _)
    have h4 : (mn : ℝ) ≤ (a.hi : ℝ) * (b.hi : ℝ) := by
      exact_mod_cast (min_le_right _ _).trans (min_le_right _ _)
    rcases le_total 0 (x * (ivD : ℝ)) with hx0 | hx0
    · have hlo : (x * (ivD : ℝ)) * (b.lo : ℝ) ≤ (x * (ivD : ℝ)) * (y * (ivD : ℝ)) :=
        mul_le_mul_of_nonneg_left hy'.1 hx0
      rcases le_total 0 (b.lo : ℝ) with hb0 | hb0 <;> nlinarith
    · have hhi : (x * (ivD : ℝ)) * (b.hi : ℝ) ≤ (x * (ivD : ℝ)) * (y * (ivD : ℝ)) :=
        mul_le_mul_of_nonpos_left hy'.2 hx0
      rcases le_total 0 (b.hi : ℝ) with hb0 | hb0 <;> nlinarith
  have hprod_le : (x * (ivD : ℝ)) * (y * (ivD : ℝ)) ≤ (mx : ℝ) := by
    have h1 : (a.lo : ℝ) * (b.lo : ℝ) ≤ (mx : ℝ) := by
      exact_mod_cast (le_max_left _ _).trans (le_max_left _ _)
    have h2 : (a.lo : ℝ) * (b.hi : ℝ) ≤ (mx : ℝ) := by
      exact_mod_cast (le_max_right _ _).trans (le_max_left _ _)
    have h3 : (a.hi : ℝ) * (b.lo : ℝ) ≤ (mx : ℝ) := by
      exact_mod_cast (le_max_left _ _).trans (le_max_right _ _)
    have h4 : (a.hi : ℝ) * (b.hi : ℝ) ≤ (mx : ℝ) := by
      exact_mod_cast (le_max_right _ _).trans (le_max_right _ _)
    rcases le_total 0 (x * (ivD : ℝ)) with hx0 | hx0
    · have hhi : (x * (ivD : ℝ)) * (y * (ivD : ℝ)) ≤ (x * (ivD : ℝ)) * (b.hi : ℝ) :=
        mul_le_mul_of_nonneg_left hy'.2 hx0
      rcases le_total 0 (b.hi : ℝ) with hb0 | hb0 <;> nlinarith
    · have hlo : (x * (ivD : ℝ)) * (y * (ivD : ℝ)) ≤ (x * (ivD : ℝ)) * (b.lo : ℝ) :=
        mul_le_mul_of_nonpos_left hy'.1 hx0
      rcases le_total 0 (b.lo : ℝ) with hb0 | hb0 <;> nlinarith
  have hfl : ((mn / ivD : ℤ) : ℝ) * (ivD : ℝ) ≤ (mn : ℝ) := by
    have : mn / ivD * ivD ≤ mn := by dsimp [ivD]; omega
    exact_mod_cast this
  have hce : (mx : ℝ) ≤ ((-((-mx) / ivD) : ℤ) : ℝ) * (ivD : ℝ) := by
    have : mx ≤ (-((-mx) / ivD)) * ivD := by dsimp [ivD]; omega
    exact_mod_cast this
  have hre : (x * (ivD : ℝ)) * (y * (ivD : ℝ)) = (x * y * (ivD : ℝ)) * (ivD : ℝ) := by ring
  constructor
  · change ((mn / ivD : ℤ) : ℝ) / (ivD : ℝ) ≤ x * y
    rw [div_le_iff₀ hD]
    exact le_of_mul_le_mul_right (hfl.trans (hprod_ge.trans hre.le)) hD
  · change x * y ≤ ((-((-mx) / ivD) : ℤ) : ℝ) / (ivD : ℝ)
    rw [le_div_iff₀ hD]
    exact le_of_mul_le_mul_right (hre.symm.le.trans (hprod_le.trans hce)) hD

private theorem pos_of_ivPos {a : Iv} {x : ℝ} (hx : ivContains a x) (hp : ivPos a = true) :
    0 < x := by
  have hlo : (0 : ℝ) < (a.lo : ℝ) := by exact_mod_cast of_decide_eq_true hp
  exact lt_of_lt_of_le (div_pos hlo ivD_pos) hx.1

/-- Tight enclosures for `cos(π/9)`, `sin(π/9)` via `8 cos³(π/9) - 6 cos(π/9) = 1`. -/
private def ivC1 : Iv := ⟨93969, 93970⟩
private def ivS1 : Iv := ⟨34199, 34204⟩
private def ivLam : Iv := ⟨65266, 65274⟩

private theorem ivContains_cos_pi_div_9 : ivContains ivC1 (Real.cos (Real.pi / 9)) := by
  set c := Real.cos (Real.pi / 9)
  have hcubic : 8 * c ^ 3 - 6 * c - 1 = 0 := by
    have h3 : Real.cos (3 * (Real.pi / 9)) = 1 / 2 := by
      have : 3 * (Real.pi / 9) = Real.pi / 3 := by ring
      rw [this, Real.cos_pi_div_three]
    have htri := Real.cos_three_mul (Real.pi / 9)
    rw [h3] at htri; dsimp [c]; linarith
  have hc_ge : 1 / 2 ≤ c := by
    have hpi := Real.pi_pos
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith : (0 : ℝ) ≤ Real.pi / 9)
      (by linarith : Real.pi / 3 ≤ Real.pi) (by linarith : Real.pi / 9 ≤ Real.pi / 3)
    rw [Real.cos_pi_div_three] at this; exact this
  have hmono : ∀ a b : ℝ, 1 / 2 ≤ a → a ≤ b →
      8 * a ^ 3 - 6 * a - 1 ≤ 8 * b ^ 3 - 6 * b - 1 := by
    intro a b ha hab
    have hfac : (8 * b ^ 3 - 6 * b - 1) - (8 * a ^ 3 - 6 * a - 1) =
        (b - a) * (8 * (a ^ 2 + a * b + b ^ 2) - 6) := by ring
    have := mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ 8 * (a ^ 2 + a * b + b ^ 2) - 6 by nlinarith)
    linarith
  constructor
  · by_contra hlt; push Not at hlt
    have hm := hmono c ((93969 : ℝ) / 100000) hc_ge hlt.le
    dsimp [ivC1, ivD] at hlt ⊢; norm_num at hm; linarith
  · by_contra hgt; push Not at hgt
    have hm := hmono ((93970 : ℝ) / 100000) c (by norm_num) hgt.le
    dsimp [ivC1, ivD] at hgt ⊢; norm_num at hm; linarith

private theorem ivContains_sin_pi_div_9 : ivContains ivS1 (Real.sin (Real.pi / 9)) := by
  have hc := ivContains_cos_pi_div_9
  have hpi := Real.pi_pos
  have hs_pos : 0 < Real.sin (Real.pi / 9) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcs := Real.sin_sq_add_cos_sq (Real.pi / 9)
  dsimp [ivContains, ivC1, ivS1, ivD] at hc ⊢
  exact ⟨by nlinarith, by nlinarith⟩

private def ivCosSinStep (p : Iv × Iv) : Iv × Iv :=
  (ivSub (ivMul p.1 ivC1) (ivMul p.2 ivS1), ivAdd (ivMul p.2 ivC1) (ivMul p.1 ivS1))

private def ivCosSinTable (m : Fin 18) : Iv × Iv :=
  match m.val with
  | 0 => (⟨100000, 100000⟩, ⟨0, 0⟩)
  | 1 => (⟨93969, 93970⟩, ⟨34199, 34204⟩)
  | 2 => (⟨76601, 76609⟩, ⟨64272, 64284⟩)
  | 3 => (⟨49993, 50010⟩, ⟨86591, 86612⟩)
  | 4 => (⟨17352, 17382⟩, ⟨98465, 98496⟩)
  | 5 => (⟨-17385, -17340⟩, ⟨98460, 98503⟩)
  | 6 => (⟨-50029, -49966⟩, ⟨86574, 86634⟩)
  | 7 => (⟨-76646, -76559⟩, ⟨64240, 64323⟩)
  | 8 => (⟨-94027, -93910⟩, ⟨34149, 34263⟩)
  | 9 => (⟨-100078, -99924⟩, ⟨-72, 81⟩)
  | 10 => (⟨-94072, -93872⟩, ⟨-34299, -34096⟩)
  | 11 => (⟨-76740, -76478⟩, ⟨-64408, -64142⟩)
  | 12 => (⟨-50178, -49834⟩, ⟨-86774, -86427⟩)
  | 13 => (⟨-17596, -17147⟩, ⟨-98705, -98256⟩)
  | 14 => (⟨17067, 17650⟩, ⟨-98773, -98194⟩)
  | 15 => (⟨49618, 50371⟩, ⟨-86981, -86233⟩)
  | 16 => (⟨76115, 77085⟩, ⟨-64769, -63803⟩)
  | _ => (⟨93343, 94591⟩, ⟨-34834, -33588⟩)

private theorem ivCosSinTable_succ (m : Fin 17) :
    ivCosSinTable ⟨m.val + 1, by omega⟩ = ivCosSinStep (ivCosSinTable ⟨m.val, by omega⟩) := by
  fin_cases m <;> decide

private theorem ivContains_ivCosSinTable (m : Fin 18) :
    ivContains (ivCosSinTable m).1 (Real.cos ((m.val : ℝ) * (Real.pi / 9))) ∧
    ivContains (ivCosSinTable m).2 (Real.sin ((m.val : ℝ) * (Real.pi / 9))) := by
  rcases m with ⟨n, hn⟩
  induction n with
  | zero => simp [ivCosSinTable, ivContains]
  | succ k ih =>
    have hstep : ivCosSinTable ⟨k + 1, hn⟩ = ivCosSinStep (ivCosSinTable ⟨k, by omega⟩) :=
      ivCosSinTable_succ ⟨k, by omega⟩
    have ih' := ih (by omega)
    have hang : ((k + 1 : ℕ) : ℝ) * (Real.pi / 9) = (k : ℝ) * (Real.pi / 9) + Real.pi / 9 := by
      push_cast; ring
    rw [hstep, hang, Real.cos_add, Real.sin_add]
    exact ⟨ivContains_sub (ivContains_mul ih'.1 ivContains_cos_pi_div_9)
              (ivContains_mul ih'.2 ivContains_sin_pi_div_9),
           ivContains_add (ivContains_mul ih'.2 ivContains_cos_pi_div_9)
              (ivContains_mul ih'.1 ivContains_sin_pi_div_9)⟩

private theorem ivContains_ngLam : ivContains ivLam ngLam := by
  have hc2 := (ivContains_ivCosSinTable ⟨2, by decide⟩).1
  have hc2_eq : ((2 : ℕ) : ℝ) * (Real.pi / 9) = 2 * Real.pi / 9 := by push_cast; ring
  rw [hc2_eq] at hc2
  have h2c_pos : 0 < 2 * Real.cos (2 * Real.pi / 9) := by linarith [cos_two_pi_div_nine_pos]
  dsimp [ivContains, ivCosSinTable, ivLam, ivD, ngLam] at hc2 ⊢
  constructor
  · rw [le_div_iff₀ h2c_pos]; norm_num at hc2 ⊢; linarith
  · rw [div_le_iff₀ h2c_pos]; norm_num at hc2 ⊢; linarith

private def ivPt (k : Fin 9) : Iv × Iv := ivCosSinTable ⟨2 * k.val, by omega⟩

private def ivW : Fin 9 → Iv × Iv
  | ⟨0, _⟩ => (⟨115260, 115280⟩, ⟨41947, 41961⟩)
  | ⟨1, _⟩ => (⟨61319, 61352⟩, ⟨106211, 106254⟩)
  | ⟨2, _⟩ => (⟨-21330, -21266⟩, ⟨120767, 120842⟩)
  | ⟨3, _⟩ => (⟨-94032, -93902⟩, ⟨78791, 78915⟩)
  | ⟨4, _⟩ => (⟨-122780, -122557⟩, ⟨-98, 110⟩)
  | ⟨5, _⟩ => (⟨-94158, -93791⟩, ⟨-79030, -78660⟩)
  | ⟨6, _⟩ => (⟨-21613, -21005⟩, ⟨-121114, -120494⟩)
  | ⟨7, _⟩ => (⟨60816, 61838⟩, ⟨-106751, -105728⟩)
  | ⟨_, _⟩ => (⟨114943, 115591⟩, ⟨-42278, -41641⟩)

private def ivU : Fin 9 → Iv × Iv
  | ⟨0, _⟩ => (⟨-65325, -65216⟩, ⟨-47, 53⟩)
  | ⟨1, _⟩ => (⟨-50092, -49914⟩, ⟨-42042, -41862⟩)
  | ⟨2, _⟩ => (⟨-11486, -11191⟩, ⟨-64429, -64127⟩)
  | ⟨3, _⟩ => (⟨32383, 32880⟩, ⟨-56776, -56280⟩)
  | ⟨4, _⟩ => (⟨60921, 61744⟩, ⟨-22738, -21921⟩)
  | ⟨5, _⟩ => (⟨61329, 61338⟩, ⟨22320, 22327⟩)
  | ⟨6, _⟩ => (⟨32628, 32644⟩, ⟨56514, 56536⟩)
  | ⟨7, _⟩ => (⟨-11348, -11317⟩, ⟨64260, 64297⟩)
  | ⟨_, _⟩ => (⟨-50030, -49966⟩, ⟨41926, 41987⟩)

private theorem ivContains_ngPt (k : Fin 9) :
    ivContains (ivPt k).1 (ngPt k 0) ∧ ivContains (ivPt k).2 (ngPt k 1) := by
  have h := ivContains_ivCosSinTable ⟨2 * k.val, by omega⟩
  have hang : ((2 * k.val : ℕ) : ℝ) * (Real.pi / 9) = 2 * Real.pi / 9 * (k.val : ℝ) := by
    push_cast; ring
  rw [hang] at h
  simpa only [ivPt, ngPt, circlePt, mkPt_zero, mkPt_one] using h

private theorem ivContains_wPt (k : Fin 9) :
    ivContains (ivW k).1 (wPt k 0) ∧ ivContains (ivW k).2 (wPt k 1) := by
  have heq : ivW k = (ivMul ivLam (ivAdd (ivPt k).1 (ivPt (k + 1)).1),
      ivMul ivLam (ivAdd (ivPt k).2 (ivPt (k + 1)).2)) := by fin_cases k <;> decide
  have h1 := ivContains_ngPt k
  have h2 := ivContains_ngPt (k + 1)
  rw [heq]
  simpa only [wPt, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] using
    And.intro (ivContains_mul ivContains_ngLam (ivContains_add h1.1 h2.1))
      (ivContains_mul ivContains_ngLam (ivContains_add h1.2 h2.2))

private theorem ivContains_uPt (k : Fin 9) :
    ivContains (ivU k).1 (uPt k 0) ∧ ivContains (ivU k).2 (uPt k 1) := by
  let idx : Fin 18 := ⟨(2 * k.val + 9) % 18, Nat.mod_lt _ (by decide)⟩
  have heq : ivU k = (ivMul ivLam (ivCosSinTable idx).1, ivMul ivLam (ivCosSinTable idx).2) := by
    fin_cases k <;> decide
  have h := ivContains_ivCosSinTable idx
  have hdiv : ((2 * k.val + 9 : ℕ) : ℝ) =
      (((2 * k.val + 9) % 18 : ℕ) : ℝ) + 18 * (((2 * k.val + 9) / 18 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div (2 * k.val + 9) 18).symm
  have hang : 2 * Real.pi / 9 * ((k.val : ℝ) + 9 / 2) =
      (idx.val : ℝ) * (Real.pi / 9) + (((2 * k.val + 9) / 18 : ℕ) : ℤ) * (2 * Real.pi) := by
    have h' : 2 * Real.pi / 9 * ((k.val : ℝ) + 9 / 2) =
        ((2 * k.val + 9 : ℕ) : ℝ) * (Real.pi / 9) := by push_cast; ring
    dsimp only [idx]; rw [h', hdiv, Int.cast_natCast]; ring
  have hc : Real.cos (2 * Real.pi / 9 * ((k.val : ℝ) + 9 / 2)) =
      Real.cos ((idx.val : ℝ) * (Real.pi / 9)) := by
    rw [hang, Real.cos_add_int_mul_two_pi]
  have hs : Real.sin (2 * Real.pi / 9 * ((k.val : ℝ) + 9 / 2)) =
      Real.sin ((idx.val : ℝ) * (Real.pi / 9)) := by
    rw [hang, Real.sin_add_int_mul_two_pi]
  rw [heq]
  simp only [uPt, circlePt, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one, hc, hs]
  exact ⟨ivContains_mul ivContains_ngLam h.1, ivContains_mul ivContains_ngLam h.2⟩

theorem wPt_ne_uPt (k j : Fin 9) : wPt k ≠ uPt j := by
  intro heq
  have h0 : wPt k 0 = uPt j 0 := congrArg (fun p : Pt ↦ p 0) heq
  have h1 : wPt k 1 = uPt j 1 := congrArg (fun p : Pt ↦ p 1) heq
  have hw := ivContains_wPt k; have hu := ivContains_uPt j
  have hchk : ∀ a b : Fin 9,
      ivPos (ivSub (ivW a).1 (ivU b).1) || ivPos (ivSub (ivU b).1 (ivW a).1) ||
      ivPos (ivSub (ivW a).2 (ivU b).2) || ivPos (ivSub (ivU b).2 (ivW a).2) = true := by
    decide
  have h := hchk k j
  simp only [Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · have := pos_of_ivPos (ivContains_sub hw.1 hu.1) h; linarith
  · have := pos_of_ivPos (ivContains_sub hu.1 hw.1) h; linarith
  · have := pos_of_ivPos (ivContains_sub hw.2 hu.2) h; linarith
  · have := pos_of_ivPos (ivContains_sub hu.2 hw.2) h; linarith

/-- The `k`-th first purple anti-segment `q_k` with closed complement `[w_k, u_k]`
(`main.tex:351-352`). -/
@[expose] def purpleAntiSeg (k : Fin 9) : AntiSegment2D where
  comp := ⟨wPt k, uPt k, wPt_ne_uPt k k⟩
  openComplement := false

/-- The `k`-th second purple anti-segment `q̃_k` with closed complement `[w_k, u_{k+1}]`
(`main.tex:351-352`). -/
@[expose] def purpleTildeAntiSeg (k : Fin 9) : AntiSegment2D where
  comp := ⟨wPt k, uPt (k + 1), wPt_ne_uPt k (k + 1)⟩
  openComplement := false

/-- The `k`-th open step-3 anti-segment `o_k` avoiding `(p_k, p_{k+3})`, added in the Case-1
repair of Claim 3.5 to form `repairedNineGonFamily`. -/
@[expose] def step3AntiSeg (k : Fin 9) : AntiSegment2D where
  comp := greenSeg k
  openComplement := true

/-- Literal 36-element regular 9-gon family `ℱ` of `main.tex:287-354`:
9 green segments, 9 red anti-segments, and 18 purple anti-segments. -/
def paperNineGonFamily : Finset GeoObj :=
  let _ : DecidableEq GeoObj := Classical.decEq GeoObj
  (Finset.univ.image fun k : Fin 9 ↦ GeoObj.seg (greenSeg k)) ∪
  (Finset.univ.image fun k : Fin 9 ↦ GeoObj.antiSeg (redAntiSeg k)) ∪
  (Finset.univ.image fun k : Fin 9 ↦ GeoObj.antiSeg (purpleAntiSeg k)) ∪
  (Finset.univ.image fun k : Fin 9 ↦ GeoObj.antiSeg (purpleTildeAntiSeg k))

/-- Case-1 repaired 45-element family `ℱ'`: adds the 9 open step-3 anti-segments `o_k`
to `paperNineGonFamily`. -/
def repairedNineGonFamily : Finset GeoObj :=
  let _ : DecidableEq GeoObj := Classical.decEq GeoObj
  paperNineGonFamily ∪ (Finset.univ.image fun k : Fin 9 ↦ GeoObj.antiSeg (step3AntiSeg k))

theorem mem_paperNineGonFamily {g : GeoObj} :
    g ∈ paperNineGonFamily ↔
      (∃ k : Fin 9, g = .seg (greenSeg k)) ∨
      (∃ k : Fin 9, g = .antiSeg (redAntiSeg k)) ∨
      (∃ k : Fin 9, g = .antiSeg (purpleAntiSeg k)) ∨
      (∃ k : Fin 9, g = .antiSeg (purpleTildeAntiSeg k)) := by
  classical
  simp only [paperNineGonFamily, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    eq_comm]
  tauto

theorem mem_repairedNineGonFamily {g : GeoObj} :
    g ∈ repairedNineGonFamily ↔
      g ∈ paperNineGonFamily ∨ ∃ k : Fin 9, g = .antiSeg (step3AntiSeg k) := by
  classical
  simp only [repairedNineGonFamily, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    eq_comm]

/-! ### Anti-segment piercing criteria and interval checker -/

private theorem pierces_anti_of_same_sign_margin (ℓ : Line2D) (a : AntiSegment2D)
    {num den : ℕ} (hden : 0 < den)
    (h : ((0 < ℓ.eval a.comp.p ∧ 0 < ℓ.eval a.comp.q) ∧
            ((ℓ.eval a.comp.p < ℓ.eval a.comp.q ∧
              (num : ℝ) * ℓ.eval a.comp.q ≤ ((den + num : ℕ) : ℝ) * ℓ.eval a.comp.p) ∨
             (ℓ.eval a.comp.q < ℓ.eval a.comp.p ∧
              (num : ℝ) * ℓ.eval a.comp.p ≤ ((den + num : ℕ) : ℝ) * ℓ.eval a.comp.q))) ∨
         ((ℓ.eval a.comp.p < 0 ∧ ℓ.eval a.comp.q < 0) ∧
            ((ℓ.eval a.comp.q < ℓ.eval a.comp.p ∧
              (num : ℝ) * (-ℓ.eval a.comp.q) ≤ ((den + num : ℕ) : ℝ) * (-ℓ.eval a.comp.p)) ∨
             (ℓ.eval a.comp.p < ℓ.eval a.comp.q ∧
              (num : ℝ) * (-ℓ.eval a.comp.p) ≤ ((den + num : ℕ) : ℝ) * (-ℓ.eval a.comp.q))))) :
    ∃ t : ℝ, (t ≤ -((num : ℝ) / (den : ℝ)) ∨ 1 + (num : ℝ) / (den : ℝ) ≤ t) ∧
      (t < 0 ∨ 1 < t) ∧
      (1 - t) • a.comp.p + t • a.comp.q ∈ ℓ.toSet ∧
      (1 - t) • a.comp.p + t • a.comp.q ∈ a.toSet := by
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  set ep := ℓ.eval a.comp.p; set eq := ℓ.eval a.comp.q
  have hne : ep - eq ≠ 0 := by
    rcases h with ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> linarith
  let t : ℝ := ep / (ep - eq)
  have ht_bounds : (t ≤ -((num : ℝ) / (den : ℝ)) ∨ 1 + (num : ℝ) / (den : ℝ) ≤ t) ∧
      (t < 0 ∨ 1 < t) := by
    rcases h with ⟨⟨hp, hq⟩, ⟨hlt, hmar⟩ | ⟨hlt, hmar⟩⟩ |
                  ⟨⟨hp, hq⟩, ⟨hlt, hmar⟩ | ⟨hlt, hmar⟩⟩
    · have hsub : ep - eq < 0 := by linarith
      refine ⟨Or.inl ?_, Or.inl (div_neg_of_pos_of_neg hp hsub)⟩
      dsimp [t]; rw [div_le_iff_of_neg hsub]
      have hmul : -((num : ℝ) / (den : ℝ)) * (ep - eq) * (den : ℝ) ≤ ep * (den : ℝ) := by
        have h1 : -((num : ℝ) / (den : ℝ)) * (ep - eq) * (den : ℝ) = -(num : ℝ) * (ep - eq) := by
          field_simp [hdenR.ne']
        rw [h1]; push_cast at hmar; nlinarith
      exact le_of_mul_le_mul_right hmul hdenR
    · have hsub : 0 < ep - eq := by linarith
      refine ⟨Or.inr ?_, Or.inr (by dsimp [t]; rw [lt_div_iff₀ hsub]; linarith)⟩
      dsimp [t]; rw [le_div_iff₀ hsub]
      have hmul : (1 + (num : ℝ) / (den : ℝ)) * (ep - eq) * (den : ℝ) ≤ ep * (den : ℝ) := by
        have h1 : (1 + (num : ℝ) / (den : ℝ)) * (ep - eq) * (den : ℝ) =
            ((den : ℝ) + (num : ℝ)) * (ep - eq) := by field_simp [hdenR.ne']
        rw [h1]; push_cast at hmar; nlinarith
      exact le_of_mul_le_mul_right hmul hdenR
    · have hsub : 0 < ep - eq := by linarith
      refine ⟨Or.inl ?_, Or.inl (div_neg_of_neg_of_pos hp hsub)⟩
      dsimp [t]; rw [div_le_iff₀ hsub]
      have hmul : ep * (den : ℝ) ≤ -((num : ℝ) / (den : ℝ)) * (ep - eq) * (den : ℝ) := by
        have h1 : -((num : ℝ) / (den : ℝ)) * (ep - eq) * (den : ℝ) = -(num : ℝ) * (ep - eq) := by
          field_simp [hdenR.ne']
        rw [h1]; push_cast at hmar; nlinarith
      exact le_of_mul_le_mul_right hmul hdenR
    · have hsub : ep - eq < 0 := by linarith
      refine ⟨Or.inr ?_, Or.inr (by dsimp [t]; rw [lt_div_iff_of_neg hsub]; linarith)⟩
      dsimp [t]; rw [le_div_iff_of_neg hsub]
      have hmul : ep * (den : ℝ) ≤ (1 + (num : ℝ) / (den : ℝ)) * (ep - eq) * (den : ℝ) := by
        have h1 : (1 + (num : ℝ) / (den : ℝ)) * (ep - eq) * (den : ℝ) =
            ((den : ℝ) + (num : ℝ)) * (ep - eq) := by field_simp [hdenR.ne']
        rw [h1]; push_cast at hmar; nlinarith
      exact le_of_mul_le_mul_right hmul hdenR
  let x : Pt := (1 - t) • a.comp.p + t • a.comp.q
  have hxℓ : x ∈ ℓ.toSet := by
    rw [Line2D.mem_toSet_iff_eval, Line2D.eval_affine_comb]
    change (1 - t) * ep + t * eq = 0
    dsimp [t]; field_simp [hne]; ring
  have hxsupp : x ∈ a.comp.supportingLine.toSet := by
    rw [Line2D.mem_toSet_iff_eval, Line2D.eval_affine_comb]
    have hL : a.comp.supportingLine.eval a.comp.p = 0 :=
      (Line2D.mem_toSet_iff_eval _ _).1 (Line2D.left_mem_ofPoints _)
    have hR : a.comp.supportingLine.eval a.comp.q = 0 :=
      (Line2D.mem_toSet_iff_eval _ _).1 (Line2D.right_mem_ofPoints _)
    rw [hL, hR]; ring
  have hx_not_closed : x ∉ a.comp.toClosedSet := by
    intro hmem
    rw [Segment2D.toClosedSet_eq_segment, segment_eq_image] at hmem
    obtain ⟨u, ⟨hu0, hu1⟩, hu_eq⟩ := hmem
    dsimp only at hu_eq
    have hsub : (t - u) • (a.comp.q - a.comp.p) = 0 := by
      calc (t - u) • (a.comp.q - a.comp.p)
          = ((1 - t) • a.comp.p + t • a.comp.q) - ((1 - u) • a.comp.p + u • a.comp.q) := by
            rw [smul_sub, sub_smul, sub_smul, sub_smul, one_smul, sub_smul, one_smul]; abel
        _ = x - x := by rw [hu_eq]
        _ = 0 := sub_self x
    have htu : t - u = 0 := (smul_eq_zero.1 hsub).resolve_right (sub_ne_zero.mpr a.comp.hne.symm)
    rcases ht_bounds.2 with ht_lt | ht_gt <;> linarith
  refine ⟨t, ht_bounds.1, ht_bounds.2, hxℓ, ?_⟩
  cases hflag : a.openComplement
  · rw [AntiSegment2D.toSet_openComplement_false hflag]; exact ⟨hxsupp, hx_not_closed⟩
  · rw [AntiSegment2D.toSet_openComplement_true hflag]
    exact ⟨hxsupp, fun hopen ↦ hx_not_closed (a.comp.toOpenSet_subset_toClosedSet hopen)⟩

private theorem pierces_open_anti_of_endpoint (ℓ : Line2D) (a : AntiSegment2D)
    (ho : a.openComplement = true) (h : a.comp.p ∈ ℓ.toSet ∨ a.comp.q ∈ ℓ.toSet) :
    ℓ.Pierces a.toSet := by
  have hnot_open : ∀ u v : Pt, u ≠ v → u ∉ openSegment ℝ u v ∧ v ∉ openSegment ℝ u v := by
    intro u v huv
    constructor
    · intro hm; rw [openSegment_eq_image] at hm; obtain ⟨t, ⟨ht0, _⟩, ht⟩ := hm
      dsimp only at ht
      have hsub : t • (v - u) = 0 := by
        calc t • (v - u) = (1 - t) • u + t • v - u := by rw [smul_sub, sub_smul, one_smul]; abel
          _ = u - u := by rw [ht]
          _ = 0 := sub_self u
      have := (smul_eq_zero.1 hsub).resolve_right (sub_ne_zero.mpr huv.symm); linarith
    · intro hm; rw [openSegment_eq_image] at hm; obtain ⟨t, ⟨_, ht1⟩, ht⟩ := hm
      dsimp only at ht
      have hsub : (1 - t) • (u - v) = 0 := by
        calc (1 - t) • (u - v) = (1 - t) • u + t • v - v := by
              rw [smul_sub, sub_smul, one_smul, sub_smul, one_smul]; abel
          _ = v - v := by rw [ht]
          _ = 0 := sub_self v
      have := (smul_eq_zero.1 hsub).resolve_right (sub_ne_zero.mpr huv); linarith
  rcases h with hp | hq
  · refine ⟨a.comp.p, hp, ?_⟩
    rw [AntiSegment2D.toSet_openComplement_true ho]
    exact ⟨Line2D.left_mem_ofPoints _, (hnot_open _ _ a.comp.hne).1⟩
  · refine ⟨a.comp.q, hq, ?_⟩
    rw [AntiSegment2D.toSet_openComplement_true ho]
    exact ⟨Line2D.right_mem_ofPoints _, (hnot_open _ _ a.comp.hne).2⟩

private structure IvLine where
  a : Iv
  b : Iv
  c : Iv

private def ivLineContains (L : IvLine) (ℓ : Line2D) : Prop :=
  ivContains L.a ℓ.a ∧ ivContains L.b ℓ.b ∧ ivContains L.c ℓ.c

private def ivLineOf (p q : Iv × Iv) : IvLine :=
  let a := ivNeg (ivSub q.2 p.2)
  let b := ivSub q.1 p.1
  ⟨a, b, ivAdd (ivMul a p.1) (ivMul b p.2)⟩

private theorem ivLineContains_ofPoints {P Q : Iv × Iv} {u v : Pt} (huv : u ≠ v)
    (hu : ivContains P.1 (u 0) ∧ ivContains P.2 (u 1))
    (hv : ivContains Q.1 (v 0) ∧ ivContains Q.2 (v 1)) :
    ivLineContains (ivLineOf P Q) (Line2D.ofPoints u v huv) := by
  have ha := ivContains_neg (ivContains_sub hv.2 hu.2)
  have hb := ivContains_sub hv.1 hu.1
  exact ⟨ha, hb, ivContains_add (ivContains_mul ha hu.1) (ivContains_mul hb hu.2)⟩

private def ivEval (L : IvLine) (p : Iv × Iv) : Iv :=
  ivSub (ivAdd (ivMul L.a p.1) (ivMul L.b p.2)) L.c

private theorem ivContains_eval {L : IvLine} {ℓ : Line2D} {P : Iv × Iv} {p : Pt}
    (hL : ivLineContains L ℓ) (hp : ivContains P.1 (p 0) ∧ ivContains P.2 (p 1)) :
    ivContains (ivEval L P) (ℓ.eval p) :=
  ivContains_sub (ivContains_add (ivContains_mul hL.1 hp.1) (ivContains_mul hL.2.1 hp.2)) hL.2.2

private def ivCheckSameSignHalf (ep eq : Iv) (num den : ℕ) : Bool :=
  ivPos ep && ivPos eq &&
  ((ivPos (ivSub eq ep) &&
      (decide (num = 0) ||
        ivPos (ivSub (ivScale ((den + num : ℕ) : ℤ) ep) (ivScale (num : ℤ) eq)))) ||
   (ivPos (ivSub ep eq) &&
      (decide (num = 0) ||
        ivPos (ivSub (ivScale ((den + num : ℕ) : ℤ) eq) (ivScale (num : ℤ) ep)))))

private def ivCheckAnti (L : IvLine) (P Q : Iv × Iv) (num den : ℕ) : Bool :=
  let ep := ivEval L P; let eq := ivEval L Q
  ivCheckSameSignHalf ep eq num den || ivCheckSameSignHalf (ivNeg ep) (ivNeg eq) num den

private theorem pierces_anti_of_ivCheck (a : AntiSegment2D) {L : IvLine} {ℓ : Line2D}
    {P Q : Iv × Iv} {num den : ℕ} (hden : 0 < den)
    (hL : ivLineContains L ℓ)
    (hP : ivContains P.1 (a.comp.p 0) ∧ ivContains P.2 (a.comp.p 1))
    (hQ : ivContains Q.1 (a.comp.q 0) ∧ ivContains Q.2 (a.comp.q 1))
    (hchk : ivCheckAnti L P Q num den = true) :
    ∃ t : ℝ, (t ≤ -((num : ℝ) / (den : ℝ)) ∨ 1 + (num : ℝ) / (den : ℝ) ≤ t) ∧
      (t < 0 ∨ 1 < t) ∧
      (1 - t) • a.comp.p + t • a.comp.q ∈ ℓ.toSet ∧
      (1 - t) • a.comp.p + t • a.comp.q ∈ a.toSet := by
  have hep := ivContains_eval hL hP
  have heq := ivContains_eval hL hQ
  have hhalf : ∀ {I J : Iv} {x y : ℝ}, ivContains I x → ivContains J y →
      ivCheckSameSignHalf I J num den = true →
      (0 < x ∧ 0 < y) ∧
        ((x < y ∧ (num : ℝ) * y ≤ ((den + num : ℕ) : ℝ) * x) ∨
         (y < x ∧ (num : ℝ) * x ≤ ((den + num : ℕ) : ℝ) * y)) := by
    intro I J x y hx hy hb
    simp only [ivCheckSameSignHalf, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hb
    obtain ⟨⟨hpx, hpy⟩, hdir⟩ := hb
    have hxpos := pos_of_ivPos hx hpx
    have hypos := pos_of_ivPos hy hpy
    refine ⟨⟨hxpos, hypos⟩, ?_⟩
    rcases hdir with ⟨hlt, hmar⟩ | ⟨hlt, hmar⟩
    · left
      have hxy : x < y := by have := pos_of_ivPos (ivContains_sub hy hx) hlt; linarith
      refine ⟨hxy, ?_⟩
      rcases hmar with rfl | hmp
      · simp only [Nat.cast_zero, zero_mul, add_zero]; positivity
      · have hpos := pos_of_ivPos (ivContains_sub (ivContains_scale _ hx)
          (ivContains_scale _ hy)) hmp
        push_cast at hpos ⊢; linarith
    · right
      have hyx : y < x := by have := pos_of_ivPos (ivContains_sub hx hy) hlt; linarith
      refine ⟨hyx, ?_⟩
      rcases hmar with rfl | hmp
      · simp only [Nat.cast_zero, zero_mul, add_zero]; positivity
      · have hpos := pos_of_ivPos (ivContains_sub (ivContains_scale _ hy)
          (ivContains_scale _ hx)) hmp
        push_cast at hpos ⊢; linarith
  simp only [ivCheckAnti, Bool.or_eq_true] at hchk
  apply pierces_anti_of_same_sign_margin ℓ a hden
  rcases hchk with h1 | h2
  · exact Or.inl (hhalf hep heq h1)
  · right
    have hr := hhalf (ivContains_neg hep) (ivContains_neg heq) h2
    refine ⟨⟨by linarith [hr.1.1], by linarith [hr.1.2]⟩, ?_⟩
    rcases hr.2 with ⟨hlt, hm⟩ | ⟨hlt, hm⟩
    · exact Or.inl ⟨by linarith, hm⟩
    · exact Or.inr ⟨by linarith, hm⟩

/-- Positive orientation of any three strictly increasing vertices of the regular 9-gon. -/
theorem ngPt_det_pos {a b c : Fin 9} (hab : a < b) (hbc : b < c) :
    0 < (ngPt b 0 - ngPt a 0) * (ngPt c 1 - ngPt a 1) -
        (ngPt b 1 - ngPt a 1) * (ngPt c 0 - ngPt a 0) := by
  have hpi := Real.pi_pos
  have h1 : 2 * Real.pi / 9 * (a.val : ℝ) < 2 * Real.pi / 9 * (b.val : ℝ) := by
    have : (a.val : ℝ) < (b.val : ℝ) := by exact_mod_cast hab
    nlinarith
  have h2 : 2 * Real.pi / 9 * (b.val : ℝ) < 2 * Real.pi / 9 * (c.val : ℝ) := by
    have : (b.val : ℝ) < (c.val : ℝ) := by exact_mod_cast hbc
    nlinarith
  have h3 : 2 * Real.pi / 9 * (c.val : ℝ) < 2 * Real.pi / 9 * (a.val : ℝ) + 2 * Real.pi := by
    have ha0 : (0 : ℝ) ≤ (a.val : ℝ) := Nat.cast_nonneg _
    have hc9 : (c.val : ℝ) < 9 := by exact_mod_cast c.isLt
    nlinarith
  simpa only [ngPt, circlePt, mkPt_zero, mkPt_one] using circle_det_pos h1 h2 h3

private theorem chord_pierces_ngSeg {i j a b : Fin 9} (hij : i < j)
    (h : ¬((i.val < a.val ∧ a.val < j.val ∧ i.val < b.val ∧ b.val < j.val) ∨
           ((a.val < i.val ∨ j.val < a.val) ∧ (b.val < i.val ∨ j.val < b.val)))) :
    (Line2D.ofPoints (ngPt i) (ngPt j) (fun heq ↦ absurd (ngPt_injective heq) hij.ne)).Pierces
      (segment ℝ (ngPt a) (ngPt b)) := by
  let ℓ := Line2D.ofPoints (ngPt i) (ngPt j) (fun heq ↦ absurd (ngPt_injective heq) hij.ne)
  change ℓ.Pierces (segment ℝ (ngPt a) (ngPt b))
  rw [Line2D.pierces_segment_iff]
  have heval_sign : ∀ m : Fin 9,
      (m = i ∨ m = j → ℓ.eval (ngPt m) = 0) ∧
      (i.val < m.val ∧ m.val < j.val → ℓ.eval (ngPt m) < 0) ∧
      (m.val < i.val ∨ j.val < m.val → 0 < ℓ.eval (ngPt m)) := by
    intro m
    refine ⟨?_, ?_, ?_⟩
    · rintro (rfl | rfl)
      · exact (Line2D.mem_toSet_iff_eval _ _).1 (Line2D.left_mem_ofPoints _)
      · exact (Line2D.mem_toSet_iff_eval _ _).1 (Line2D.right_mem_ofPoints _)
    · rintro ⟨him, hmj⟩
      dsimp only [ℓ]; rw [Line2D.eval_ofPoints]
      have hpos := ngPt_det_pos (a := i) (b := m) (c := j) him hmj
      linarith
    · intro hmj
      dsimp only [ℓ]; rw [Line2D.eval_ofPoints]
      rcases hmj with hmi | hjm
      · have hpos := ngPt_det_pos (a := m) (b := i) (c := j) hmi hij
        linarith
      · have hpos := ngPt_det_pos (a := i) (b := j) (c := m) hij hjm
        linarith
  by_cases ha : a = i ∨ a = j
  · rw [(heval_sign a).1 ha, zero_mul]
  · by_cases hb : b = i ∨ b = j
    · rw [(heval_sign b).1 hb, mul_zero]
    · have ha_ne : a.val ≠ i.val ∧ a.val ≠ j.val :=
        ⟨fun e ↦ ha (Or.inl (Fin.ext e)), fun e ↦ ha (Or.inr (Fin.ext e))⟩
      have hb_ne : b.val ≠ i.val ∧ b.val ≠ j.val :=
        ⟨fun e ↦ hb (Or.inl (Fin.ext e)), fun e ↦ hb (Or.inr (Fin.ext e))⟩
      by_cases ha_in : i.val < a.val ∧ a.val < j.val
      · have hb_out : b.val < i.val ∨ j.val < b.val := by
          by_contra hnot; apply h; left; exact ⟨ha_in.1, ha_in.2, by omega, by omega⟩
        exact mul_nonpos_of_nonpos_of_nonneg ((heval_sign a).2.1 ha_in).le
          ((heval_sign b).2.2 hb_out).le
      · have ha_out : a.val < i.val ∨ j.val < a.val := by omega
        have hb_in : i.val < b.val ∧ b.val < j.val := by
          by_contra hnot; apply h; right; exact ⟨ha_out, by omega⟩
        exact mul_nonpos_of_nonneg_of_nonpos ((heval_sign a).2.2 ha_out).le
          ((heval_sign b).2.1 hb_in).le

private theorem chord_pierces_greenSeg {i j k : Fin 9} (hij : i < j)
    (h : ¬((i.val < k.val ∧ k.val < j.val ∧ i.val < (k + 3).val ∧ (k + 3).val < j.val) ∨
           ((k.val < i.val ∨ j.val < k.val) ∧
             ((k + 3).val < i.val ∨ j.val < (k + 3).val)))) :
    (Line2D.ofPoints (ngPt i) (ngPt j) (fun heq ↦ absurd (ngPt_injective heq) hij.ne)).Pierces
      (greenSeg k).toClosedSet :=
  chord_pierces_ngSeg hij h

/-! ### Two-line piercing witness for literal `paperNineGonFamily` (`main.tex:378-380`) -/

/-- **Counterexample witness for literal Claim 3.5 (`lem:2missing`, `main.tex:378-380`)**:
the two lines `L₁ = line(p₀, p₂)` and `L₂ = line(p₃, p₅)` pierce ALL 36 elements of the literal
regular 9-gon family `paperNineGonFamily` — and even pierce every `ε`-prolonged open purple
anti-segment for every `0 ≤ ε ≤ 1/16` (`main.tex:351`). -/
theorem paperNineGonFamily_prolonged_pierceable_by_two :
    let L₁ : Line2D := Line2D.ofPoints (ngPt 0) (ngPt 2)
      (fun h ↦ absurd (ngPt_injective h) (by decide))
    let L₂ : Line2D := Line2D.ofPoints (ngPt 3) (ngPt 5)
      (fun h ↦ absurd (ngPt_injective h) (by decide))
    (∀ k : Fin 9, L₁.Pierces (greenSeg k).toClosedSet ∨ L₂.Pierces (greenSeg k).toClosedSet) ∧
    (∀ k : Fin 9, L₁.Pierces (redAntiSeg k).toSet ∨ L₂.Pierces (redAntiSeg k).toSet) ∧
    (∀ k : Fin 9,
      (∃ t : ℝ, (t ≤ -(1 / 16 : ℝ) ∨ 1 + 1 / 16 ≤ t) ∧
        (1 - t) • (purpleAntiSeg k).comp.p + t • (purpleAntiSeg k).comp.q ∈
          (L₁.toSet ∩ (purpleAntiSeg k).toSet) ∪ (L₂.toSet ∩ (purpleAntiSeg k).toSet)) ∧
      (∃ t : ℝ, (t ≤ -(1 / 16 : ℝ) ∨ 1 + 1 / 16 ≤ t) ∧
        (1 - t) • (purpleTildeAntiSeg k).comp.p + t • (purpleTildeAntiSeg k).comp.q ∈
          (L₁.toSet ∩ (purpleTildeAntiSeg k).toSet) ∪
            (L₂.toSet ∩ (purpleTildeAntiSeg k).toSet))) := by
  intro L₁ L₂
  have hL1_iv : ivLineContains (ivLineOf (ivPt 0) (ivPt 2)) L₁ :=
    ivLineContains_ofPoints _ (ivContains_ngPt 0) (ivContains_ngPt 2)
  have hL2_iv : ivLineContains (ivLineOf (ivPt 3) (ivPt 5)) L₂ :=
    ivLineContains_ofPoints _ (ivContains_ngPt 3) (ivContains_ngPt 5)
  refine ⟨?_, ?_, ?_⟩
  · intro k
    fin_cases k
    · left; exact chord_pierces_greenSeg (by decide : (0 : Fin 9) < 2) (by decide)
    · left; exact chord_pierces_greenSeg (by decide : (0 : Fin 9) < 2) (by decide)
    · left; exact chord_pierces_greenSeg (by decide : (0 : Fin 9) < 2) (by decide)
    · right; exact chord_pierces_greenSeg (by decide : (3 : Fin 9) < 5) (by decide)
    · right; exact chord_pierces_greenSeg (by decide : (3 : Fin 9) < 5) (by decide)
    · right; exact chord_pierces_greenSeg (by decide : (3 : Fin 9) < 5) (by decide)
    · left; exact chord_pierces_greenSeg (by decide : (0 : Fin 9) < 2) (by decide)
    · left; exact chord_pierces_greenSeg (by decide : (0 : Fin 9) < 2) (by decide)
    · left; exact chord_pierces_greenSeg (by decide : (0 : Fin 9) < 2) (by decide)
  · have hred_chk : ∀ k : Fin 9,
        (ivCheckAnti (ivLineOf (ivPt 0) (ivPt 2)) (ivPt k) (ivPt (k + 4)) 0 1 ||
         decide (k = 0 ∨ k = 2 ∨ k + 4 = 0 ∨ k + 4 = 2)) ||
        (ivCheckAnti (ivLineOf (ivPt 3) (ivPt 5)) (ivPt k) (ivPt (k + 4)) 0 1 ||
         decide (k = 3 ∨ k = 5 ∨ k + 4 = 3 ∨ k + 4 = 5)) = true := by decide
    intro k
    have hc := hred_chk k
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
    rcases hc with (h1 | h1) | (h2 | h2)
    · left
      obtain ⟨_, -, -, hx1, hx2⟩ := pierces_anti_of_ivCheck (redAntiSeg k) (by decide : 0 < 1)
        hL1_iv (ivContains_ngPt k) (ivContains_ngPt (k + 4)) h1
      exact ⟨_, hx1, hx2⟩
    · left
      refine pierces_open_anti_of_endpoint L₁ (redAntiSeg k) rfl ?_
      rcases h1 with rfl | rfl | h | h
      · exact Or.inl (Line2D.left_mem_ofPoints _)
      · exact Or.inl (Line2D.right_mem_ofPoints _)
      · right; dsimp only [redAntiSeg]; rw [h]; exact Line2D.left_mem_ofPoints _
      · right; dsimp only [redAntiSeg]; rw [h]; exact Line2D.right_mem_ofPoints _
    · right
      obtain ⟨_, -, -, hx1, hx2⟩ := pierces_anti_of_ivCheck (redAntiSeg k) (by decide : 0 < 1)
        hL2_iv (ivContains_ngPt k) (ivContains_ngPt (k + 4)) h2
      exact ⟨_, hx1, hx2⟩
    · right
      refine pierces_open_anti_of_endpoint L₂ (redAntiSeg k) rfl ?_
      rcases h2 with rfl | rfl | h | h
      · exact Or.inl (Line2D.left_mem_ofPoints _)
      · exact Or.inl (Line2D.right_mem_ofPoints _)
      · right; dsimp only [redAntiSeg]; rw [h]; exact Line2D.left_mem_ofPoints _
      · right; dsimp only [redAntiSeg]; rw [h]; exact Line2D.right_mem_ofPoints _
  · have hq_chk : ∀ k : Fin 9,
        ivCheckAnti (ivLineOf (ivPt 0) (ivPt 2)) (ivW k) (ivU k) 1 16 ||
        ivCheckAnti (ivLineOf (ivPt 3) (ivPt 5)) (ivW k) (ivU k) 1 16 = true := by decide
    have hqt_chk : ∀ k : Fin 9,
        ivCheckAnti (ivLineOf (ivPt 0) (ivPt 2)) (ivW k) (ivU (k + 1)) 1 16 ||
        ivCheckAnti (ivLineOf (ivPt 3) (ivPt 5)) (ivW k) (ivU (k + 1)) 1 16 = true := by decide
    intro k
    constructor
    · have hc := hq_chk k; simp only [Bool.or_eq_true] at hc
      rcases hc with h1 | h2
      · obtain ⟨t, hm, -, hx1, hx2⟩ := pierces_anti_of_ivCheck (purpleAntiSeg k)
          (by decide : 0 < 16) hL1_iv (ivContains_wPt k) (ivContains_uPt k) h1
        exact ⟨t, by simpa using hm, Or.inl ⟨hx1, hx2⟩⟩
      · obtain ⟨t, hm, -, hx1, hx2⟩ := pierces_anti_of_ivCheck (purpleAntiSeg k)
          (by decide : 0 < 16) hL2_iv (ivContains_wPt k) (ivContains_uPt k) h2
        exact ⟨t, by simpa using hm, Or.inr ⟨hx1, hx2⟩⟩
    · have hc := hqt_chk k; simp only [Bool.or_eq_true] at hc
      rcases hc with h1 | h2
      · obtain ⟨t, hm, -, hx1, hx2⟩ := pierces_anti_of_ivCheck (purpleTildeAntiSeg k)
          (by decide : 0 < 16) hL1_iv (ivContains_wPt k) (ivContains_uPt (k + 1)) h1
        exact ⟨t, by simpa using hm, Or.inl ⟨hx1, hx2⟩⟩
      · obtain ⟨t, hm, -, hx1, hx2⟩ := pierces_anti_of_ivCheck (purpleTildeAntiSeg k)
          (by decide : 0 < 16) hL2_iv (ivContains_wPt k) (ivContains_uPt (k + 1)) h2
        exact ⟨t, by simpa using hm, Or.inr ⟨hx1, hx2⟩⟩

/-! ### Rotational symmetry and `T(3)` property (Claim 3.4 & Repaired Family) -/

/-- Counter-clockwise rotation by `2π r / 9` around the origin. -/
def rot9 (r : Fin 9) (p : Pt) : Pt :=
  let θ := 2 * Real.pi / 9 * (r.val : ℝ)
  mkPt (Real.cos θ * p 0 - Real.sin θ * p 1) (Real.sin θ * p 0 + Real.cos θ * p 1)

theorem rot9_add (r : Fin 9) (p q : Pt) : rot9 r (p + q) = rot9 r p + rot9 r q := by
  apply pt_ext <;> simp only [rot9, PiLp.add_apply, mkPt_zero, mkPt_one] <;> ring

theorem rot9_smul (r : Fin 9) (t : ℝ) (p : Pt) : rot9 r (t • p) = t • rot9 r p := by
  apply pt_ext <;> simp only [rot9, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one] <;> ring

private theorem rot9_circlePt (r : Fin 9) (α : ℝ) :
    rot9 r (circlePt α) = circlePt (α + 2 * Real.pi / 9 * (r.val : ℝ)) := by
  apply pt_ext <;>
    simp only [rot9, circlePt, mkPt_zero, mkPt_one, Real.cos_add, Real.sin_add] <;> ring

theorem rot9_ngPt (r k : Fin 9) : rot9 r (ngPt k) = ngPt (k + r) := by
  dsimp [ngPt]
  rw [rot9_circlePt]
  have hang : 2 * Real.pi / 9 * (k.val : ℝ) + 2 * Real.pi / 9 * (r.val : ℝ) =
      2 * Real.pi / 9 * ((k.val + r.val : ℕ) : ℝ) := by push_cast; ring
  rw [hang, ngPt_angle_eq]
  rfl

private theorem rot9_wPt (r k : Fin 9) : rot9 r (wPt k) = wPt (k + r) := by
  simp only [wPt, rot9_smul, rot9_add, rot9_ngPt]
  rw [(by decide : ∀ a b : Fin 9, a + 1 + b = a + b + 1) k r]

private theorem rot9_uPt (r k : Fin 9) : rot9 r (uPt k) = uPt (k + r) := by
  simp only [uPt, rot9_smul, rot9_circlePt]
  congr 1
  have hdiv : ((k.val + r.val : ℕ) : ℝ) =
      (((k.val + r.val) % 9 : ℕ) : ℝ) + 9 * (((k.val + r.val) / 9 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div (k.val + r.val) 9).symm
  have hang : 2 * Real.pi / 9 * ((k.val : ℝ) + 9 / 2) + 2 * Real.pi / 9 * (r.val : ℝ) =
      2 * Real.pi / 9 * (((k + r).val : ℝ) + 9 / 2) +
        (((k.val + r.val) / 9 : ℕ) : ℤ) * (2 * Real.pi) := by
    have hval : ((k + r).val : ℝ) = (((k.val + r.val) % 9 : ℕ) : ℝ) := by simp [Fin.val_add]
    rw [hval]
    have hkr : (k.val : ℝ) + (r.val : ℝ) = ((k.val + r.val : ℕ) : ℝ) := by push_cast; ring
    have h1 : 2 * Real.pi / 9 * ((k.val : ℝ) + 9 / 2) + 2 * Real.pi / 9 * (r.val : ℝ) =
        2 * Real.pi / 9 * ((k.val + r.val : ℕ) : ℝ) + Real.pi := by rw [← hkr]; ring
    rw [h1, hdiv, Int.cast_natCast]; ring
  dsimp [circlePt]
  rw [hang, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private def rotLine (r : Fin 9) (ℓ : Line2D) : Line2D where
  a := Real.cos (2 * Real.pi / 9 * (r.val : ℝ)) * ℓ.a -
       Real.sin (2 * Real.pi / 9 * (r.val : ℝ)) * ℓ.b
  b := Real.sin (2 * Real.pi / 9 * (r.val : ℝ)) * ℓ.a +
       Real.cos (2 * Real.pi / 9 * (r.val : ℝ)) * ℓ.b
  c := ℓ.c
  nondegenerate := by
    set θ := 2 * Real.pi / 9 * (r.val : ℝ)
    by_contra h; push Not at h
    have hsq : (Real.cos θ * ℓ.a - Real.sin θ * ℓ.b) ^ 2 +
        (Real.sin θ * ℓ.a + Real.cos θ * ℓ.b) ^ 2 = ℓ.a ^ 2 + ℓ.b ^ 2 := by
      have hcs := Real.sin_sq_add_cos_sq θ
      nlinarith [sq_nonneg ℓ.a, sq_nonneg ℓ.b]
    rw [h.1, h.2] at hsq
    rcases ℓ.nondegenerate with ha | hb
    · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg ℓ.b]
    · nlinarith [sq_pos_of_ne_zero hb, sq_nonneg ℓ.a]

private theorem rotLine_mem_iff (r : Fin 9) (ℓ : Line2D) (p : Pt) :
    rot9 r p ∈ (rotLine r ℓ).toSet ↔ p ∈ ℓ.toSet := by
  simp only [Line2D.mem_toSet_iff, rotLine, rot9, mkPt_zero, mkPt_one]
  set θ := 2 * Real.pi / 9 * (r.val : ℝ)
  have hcs := Real.sin_sq_add_cos_sq θ
  have heq : (Real.cos θ * ℓ.a - Real.sin θ * ℓ.b) * (Real.cos θ * p 0 - Real.sin θ * p 1) +
      (Real.sin θ * ℓ.a + Real.cos θ * ℓ.b) * (Real.sin θ * p 0 + Real.cos θ * p 1) =
      ℓ.a * p 0 + ℓ.b * p 1 := by
    linear_combination (ℓ.a * p 0 + ℓ.b * p 1) * hcs
  rw [heq]

private theorem rot9_pierces_seg (r : Fin 9) (ℓ : Line2D) (s₁ s₂ : Segment2D)
    (hp : rot9 r s₁.p = s₂.p) (hq : rot9 r s₁.q = s₂.q)
    (h : ℓ.Pierces s₁.toClosedSet) : (rotLine r ℓ).Pierces s₂.toClosedSet := by
  obtain ⟨x, hxℓ, hxseg⟩ := h
  rw [Segment2D.toClosedSet_eq_segment, segment_eq_image] at hxseg ⊢
  obtain ⟨t, ht, rfl⟩ := hxseg
  refine ⟨rot9 r ((1 - t) • s₁.p + t • s₁.q), (rotLine_mem_iff r ℓ _).2 hxℓ, t, ht, ?_⟩
  rw [rot9_add, rot9_smul, rot9_smul, hp, hq]

/-- Every point on a segment's supporting line is an affine combination of its endpoints. -/
theorem mem_supportingLine_affine (s : Segment2D) {x : Pt} (hx : x ∈ s.supportingLine.toSet) :
    ∃ t : ℝ, x = (1 - t) • s.p + t • s.q := by
  rw [Segment2D.supportingLine_eq_ofPoints, Line2D.mem_toSet_iff_eval, Line2D.eval_ofPoints] at hx
  by_cases hdx : s.q 0 - s.p 0 ≠ 0
  · refine ⟨(x 0 - s.p 0) / (s.q 0 - s.p 0), pt_ext ?_ ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hdx]; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hdx]; linarith
  · push Not at hdx
    have hdy : s.q 1 - s.p 1 ≠ 0 := fun h ↦ s.hne (pt_ext (by linarith) (by linarith))
    refine ⟨(x 1 - s.p 1) / (s.q 1 - s.p 1), pt_ext ?_ ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hdy]; linarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hdy]; ring

private theorem rot9_pierces_anti (r : Fin 9) (ℓ : Line2D) (a₁ a₂ : AntiSegment2D)
    (hp : rot9 r a₁.comp.p = a₂.comp.p) (hq : rot9 r a₁.comp.q = a₂.comp.q)
    (ho : a₁.openComplement = a₂.openComplement)
    (h : ℓ.Pierces a₁.toSet) : (rotLine r ℓ).Pierces a₂.toSet := by
  obtain ⟨x, hxℓ, hxa⟩ := h
  have hxsupp : x ∈ a₁.comp.supportingLine.toSet := by
    cases hflag : a₁.openComplement
    · rw [AntiSegment2D.toSet_openComplement_false hflag] at hxa; exact hxa.1
    · rw [AntiSegment2D.toSet_openComplement_true hflag] at hxa; exact hxa.1
  have hnot_seg : (a₁.openComplement = true → x ∉ a₁.comp.toOpenSet) ∧
      (a₁.openComplement = false → x ∉ a₁.comp.toClosedSet) :=
    ⟨fun hflag ↦ by rw [AntiSegment2D.toSet_openComplement_true hflag] at hxa; exact hxa.2,
     fun hflag ↦ by rw [AntiSegment2D.toSet_openComplement_false hflag] at hxa; exact hxa.2⟩
  obtain ⟨t, rfl⟩ := mem_supportingLine_affine a₁.comp hxsupp
  have hrot_eq : rot9 r ((1 - t) • a₁.comp.p + t • a₁.comp.q) =
      (1 - t) • a₂.comp.p + t • a₂.comp.q := by
    rw [rot9_add, rot9_smul, rot9_smul, hp, hq]
  refine ⟨rot9 r ((1 - t) • a₁.comp.p + t • a₁.comp.q), (rotLine_mem_iff r ℓ _).2 hxℓ, ?_⟩
  rw [hrot_eq]
  have hsupp2 : (1 - t) • a₂.comp.p + t • a₂.comp.q ∈ a₂.comp.supportingLine.toSet := by
    rw [Line2D.mem_toSet_iff_eval, Line2D.eval_affine_comb]
    have hL : a₂.comp.supportingLine.eval a₂.comp.p = 0 :=
      (Line2D.mem_toSet_iff_eval _ _).1 (Line2D.left_mem_ofPoints _)
    have hR : a₂.comp.supportingLine.eval a₂.comp.q = 0 :=
      (Line2D.mem_toSet_iff_eval _ _).1 (Line2D.right_mem_ofPoints _)
    rw [hL, hR]; ring
  have huniq : ∀ u : ℝ, (1 - u) • a₂.comp.p + u • a₂.comp.q =
      (1 - t) • a₂.comp.p + t • a₂.comp.q → t = u := by
    intro u hu_eq
    have hsub : (t - u) • (a₂.comp.q - a₂.comp.p) = 0 := by
      calc (t - u) • (a₂.comp.q - a₂.comp.p)
          = ((1 - t) • a₂.comp.p + t • a₂.comp.q) - ((1 - u) • a₂.comp.p + u • a₂.comp.q) := by
            rw [smul_sub, sub_smul, sub_smul, sub_smul, one_smul, sub_smul, one_smul]; abel
        _ = 0 := by rw [hu_eq, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 hsub).resolve_right (sub_ne_zero.mpr a₂.comp.hne.symm))
  cases hflag : a₂.openComplement
  · rw [AntiSegment2D.toSet_openComplement_false hflag]
    refine ⟨hsupp2, fun hmem ↦ hnot_seg.2 (ho.trans hflag) ?_⟩
    rw [Segment2D.toClosedSet_eq_segment, segment_eq_image] at hmem ⊢
    obtain ⟨u, hu, hu_eq⟩ := hmem; dsimp only at hu_eq
    exact ⟨t, huniq u hu_eq ▸ hu, rfl⟩
  · rw [AntiSegment2D.toSet_openComplement_true hflag]
    refine ⟨hsupp2, fun hmem ↦ hnot_seg.1 (ho.trans hflag) ?_⟩
    rw [Segment2D.toOpenSet_eq_openSegment, openSegment_eq_image] at hmem ⊢
    obtain ⟨u, hu, hu_eq⟩ := hmem; dsimp only at hu_eq
    exact ⟨t, huniq u hu_eq ▸ hu, rfl⟩

/-- Index type for all 36 anti-segments in `repairedNineGonFamily`. -/
abbrev AntiIdx := Fin 4 × Fin 9

/-- Lookup for the 36 anti-segments in `repairedNineGonFamily`. -/
@[expose] def antiOfIdx (idx : AntiIdx) : AntiSegment2D :=
  match idx.1 with
  | ⟨0, _⟩ => redAntiSeg idx.2
  | ⟨1, _⟩ => step3AntiSeg idx.2
  | ⟨2, _⟩ => purpleAntiSeg idx.2
  | ⟨3, _⟩ => purpleTildeAntiSeg idx.2

private def ivAntiEndpoints (idx : AntiIdx) : (Iv × Iv) × (Iv × Iv) :=
  match idx.1 with
  | ⟨0, _⟩ => (ivPt idx.2, ivPt (idx.2 + 4))
  | ⟨1, _⟩ => (ivPt idx.2, ivPt (idx.2 + 3))
  | ⟨2, _⟩ => (ivW idx.2, ivU idx.2)
  | ⟨3, _⟩ => (ivW idx.2, ivU (idx.2 + 1))

private theorem ivContains_antiEndpoints (idx : AntiIdx) :
    (ivContains (ivAntiEndpoints idx).1.1 ((antiOfIdx idx).comp.p 0) ∧
     ivContains (ivAntiEndpoints idx).1.2 ((antiOfIdx idx).comp.p 1)) ∧
    (ivContains (ivAntiEndpoints idx).2.1 ((antiOfIdx idx).comp.q 0) ∧
     ivContains (ivAntiEndpoints idx).2.2 ((antiOfIdx idx).comp.q 1)) := by
  rcases idx with ⟨t, k⟩
  fin_cases t
  · exact ⟨ivContains_ngPt k, ivContains_ngPt (k + 4)⟩
  · exact ⟨ivContains_ngPt k, ivContains_ngPt (k + 3)⟩
  · exact ⟨ivContains_wPt k, ivContains_uPt k⟩
  · exact ⟨ivContains_wPt k, ivContains_uPt (k + 1)⟩

private def ivHasAnchor (anchors : List (Fin 9)) (idx : AntiIdx) : Bool :=
  match idx.1 with
  | ⟨0, _⟩ => anchors.contains idx.2 || anchors.contains (idx.2 + 4)
  | ⟨1, _⟩ => anchors.contains idx.2 || anchors.contains (idx.2 + 3)
  | _ => false

private def ivCoversAnti (L : IvLine) (anchors : List (Fin 9)) (idx : AntiIdx) : Bool :=
  let ep := ivAntiEndpoints idx
  ivCheckAnti L ep.1 ep.2 0 1 || ivHasAnchor anchors idx

private theorem pierces_anti_of_ivCovers {L : IvLine} {ℓ : Line2D} {anchors : List (Fin 9)}
    {idx : AntiIdx} (hL : ivLineContains L ℓ)
    (hanc : ∀ m ∈ anchors, ngPt m ∈ ℓ.toSet)
    (hchk : ivCoversAnti L anchors idx = true) :
    ℓ.Pierces (antiOfIdx idx).toSet := by
  simp only [ivCoversAnti, Bool.or_eq_true] at hchk
  rcases hchk with h1 | h2
  · have hend := ivContains_antiEndpoints idx
    obtain ⟨_, -, -, hx1, hx2⟩ :=
      pierces_anti_of_ivCheck (antiOfIdx idx) (by decide : 0 < 1) hL hend.1 hend.2 h1
    exact ⟨_, hx1, hx2⟩
  · rcases idx with ⟨t, k⟩
    fin_cases t
    · simp only [ivHasAnchor, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h2
      refine pierces_open_anti_of_endpoint ℓ (redAntiSeg k) rfl ?_
      rcases h2 with h | h
      · exact Or.inl (hanc k h)
      · exact Or.inr (hanc (k + 4) h)
    · simp only [ivHasAnchor, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h2
      refine pierces_open_anti_of_endpoint ℓ (step3AntiSeg k) rfl ?_
      rcases h2 with h | h
      · exact Or.inl (hanc k h)
      · exact Or.inr (hanc (k + 3) h)
    · simp [ivHasAnchor] at h2
    · simp [ivHasAnchor] at h2

private def ptRotNormalLine (p : Pt) (nx ny : ℤ) (m : Fin 18) (hne : nx ≠ 0 ∨ ny ≠ 0) : Line2D :=
  let θ := (m.val : ℝ) * (Real.pi / 9)
  let a := Real.cos θ * (nx : ℝ) - Real.sin θ * (ny : ℝ)
  let b := Real.sin θ * (nx : ℝ) + Real.cos θ * (ny : ℝ)
  ⟨a, b, a * p 0 + b * p 1, by
    by_contra h; push Not at h
    have hsq : a ^ 2 + b ^ 2 = (nx : ℝ) ^ 2 + (ny : ℝ) ^ 2 := by
      dsimp [a, b]; have hcs := Real.sin_sq_add_cos_sq θ
      nlinarith [sq_nonneg (nx : ℝ), sq_nonneg (ny : ℝ)]
    rw [h.1, h.2] at hsq
    rcases hne with hx | hy
    · have : (nx : ℝ) ≠ 0 := by exact_mod_cast hx
      nlinarith [sq_pos_of_ne_zero this, sq_nonneg (ny : ℝ)]
    · have : (ny : ℝ) ≠ 0 := by exact_mod_cast hy
      nlinarith [sq_pos_of_ne_zero this, sq_nonneg (nx : ℝ)]⟩

private def ivPtRotNormal (P : Iv × Iv) (nx ny : ℤ) (m : Fin 18) : IvLine :=
  let cs := ivCosSinTable m
  let a := ivSub (ivScale nx cs.1) (ivScale ny cs.2)
  let b := ivAdd (ivScale nx cs.2) (ivScale ny cs.1)
  ⟨a, b, ivAdd (ivMul a P.1) (ivMul b P.2)⟩

private theorem ivLineContains_ptRotNormal {P : Iv × Iv} {p : Pt} (nx ny : ℤ) (m : Fin 18)
    (hne : nx ≠ 0 ∨ ny ≠ 0) (hp : ivContains P.1 (p 0) ∧ ivContains P.2 (p 1)) :
    ivLineContains (ivPtRotNormal P nx ny m) (ptRotNormalLine p nx ny m hne) := by
  have hcs := ivContains_ivCosSinTable m
  have ha : ivContains (ivSub (ivScale nx (ivCosSinTable m).1) (ivScale ny (ivCosSinTable m).2))
      (Real.cos ((m.val : ℝ) * (Real.pi / 9)) * (nx : ℝ) -
        Real.sin ((m.val : ℝ) * (Real.pi / 9)) * (ny : ℝ)) := by
    have := ivContains_sub (ivContains_scale nx hcs.1) (ivContains_scale ny hcs.2)
    simpa [mul_comm] using this
  have hb : ivContains (ivAdd (ivScale nx (ivCosSinTable m).2) (ivScale ny (ivCosSinTable m).1))
      (Real.sin ((m.val : ℝ) * (Real.pi / 9)) * (nx : ℝ) +
        Real.cos ((m.val : ℝ) * (Real.pi / 9)) * (ny : ℝ)) := by
    have := ivContains_add (ivContains_scale nx hcs.2) (ivContains_scale ny hcs.1)
    simpa [mul_comm] using this
  exact ⟨ha, hb, ivContains_add (ivContains_mul ha hp.1) (ivContains_mul hb hp.2)⟩

private theorem mem_ptRotNormalLine (p : Pt) (nx ny : ℤ) (m : Fin 18) (hne : nx ≠ 0 ∨ ny ≠ 0) :
    p ∈ (ptRotNormalLine p nx ny m hne).toSet := by
  rw [Line2D.mem_toSet_iff]; rfl

private theorem pierces_anti_of_ptRotNormal (v : Fin 9) (nx ny : ℤ) (m : Fin 18)
    (hne : nx ≠ 0 ∨ ny ≠ 0) {idx : AntiIdx}
    (hchk : ivCoversAnti (ivPtRotNormal (ivPt v) nx ny m) [v] idx = true) :
    (ptRotNormalLine (ngPt v) nx ny m hne).Pierces (antiOfIdx idx).toSet :=
  pierces_anti_of_ivCovers (ivLineContains_ptRotNormal nx ny m hne (ivContains_ngPt v))
    (fun w hw ↦ by
      simp only [List.mem_singleton] at hw; subst hw; exact mem_ptRotNormalLine ..) hchk

private def maskLookup (bs : List Bool) (x : AntiIdx) : Bool :=
  bs.getD (9 * x.1.val + x.2.val) false

/-- One green segment `g₀` plus any two anti-segments of `repairedNineGonFamily` are pierced by
one of 4 explicit lines through `p₀` or `p₃`. -/
private theorem repaired_T3_one_green_zero (a b : AntiIdx) :
    ∃ ℓ : Line2D, ℓ.Pierces (greenSeg 0).toClosedSet ∧
      ℓ.Pierces (antiOfIdx a).toSet ∧ ℓ.Pierces (antiOfIdx b).toSet := by
  let m0 : List Bool :=
    [true, true, true, true, true, true, true, true, true,
     true, true, true, true, true, true, true, true, true,
     false, true, true, true, true, true, true, true, false,
     false, true, true, true, true, true, true, true, false]
  let m1 : List Bool :=
    [true, true, true, true, true, true, true, true, true,
     true, true, true, true, true, true, true, true, true,
     true, true, false, false, true, true, true, true, true,
     true, true, false, false, true, true, true, true, true]
  let m2 : List Bool :=
    [true, true, true, true, false, true, true, true, false,
     true, true, true, true, true, false, true, true, false,
     true, true, true, true, true, true, true, false, false,
     true, true, true, true, true, true, true, false, false]
  let m3 : List Bool :=
    [true, false, true, true, true, true, false, true, true,
     true, false, true, true, true, true, true, false, true,
     false, false, true, true, true, true, true, true, true,
     false, false, true, true, true, true, true, true, true]
  have hc0 : ∀ x : AntiIdx, maskLookup m0 x = true →
      ivCoversAnti (ivPtRotNormal (ivPt 0) 4 1 ⟨0, by decide⟩) [0] x = true := by decide
  have hc1 : ∀ x : AntiIdx, maskLookup m1 x = true →
      ivCoversAnti (ivPtRotNormal (ivPt 3) 4 1 ⟨6, by decide⟩) [3] x = true := by decide
  have hc2 : ∀ x : AntiIdx, maskLookup m2 x = true →
      ivCoversAnti (ivPtRotNormal (ivPt 0) 5 (-2) ⟨0, by decide⟩) [0] x = true := by decide
  have hc3 : ∀ x : AntiIdx, maskLookup m3 x = true →
      ivCoversAnti (ivPtRotNormal (ivPt 0) 5 2 ⟨0, by decide⟩) [0] x = true := by decide
  have hpair : ∀ x y : AntiIdx,
      (maskLookup m0 x = true ∧ maskLookup m0 y = true) ∨
      (maskLookup m1 x = true ∧ maskLookup m1 y = true) ∨
      (maskLookup m2 x = true ∧ maskLookup m2 y = true) ∨
      (maskLookup m3 x = true ∧ maskLookup m3 y = true) := by decide
  have hg0_p0 : ngPt 0 ∈ (greenSeg 0).toClosedSet := left_mem_segment ℝ _ _
  have hg0_p3 : ngPt 3 ∈ (greenSeg 0).toClosedSet := right_mem_segment ℝ _ _
  rcases hpair a b with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ⟨ptRotNormalLine (ngPt 0) 4 1 ⟨0, by decide⟩ (Or.inl (by decide)),
      ⟨ngPt 0, mem_ptRotNormalLine .., hg0_p0⟩,
      pierces_anti_of_ptRotNormal 0 4 1 ⟨0, by decide⟩ (Or.inl (by decide)) (hc0 _ ha),
      pierces_anti_of_ptRotNormal 0 4 1 ⟨0, by decide⟩ (Or.inl (by decide)) (hc0 _ hb)⟩
  · exact ⟨ptRotNormalLine (ngPt 3) 4 1 ⟨6, by decide⟩ (Or.inl (by decide)),
      ⟨ngPt 3, mem_ptRotNormalLine .., hg0_p3⟩,
      pierces_anti_of_ptRotNormal 3 4 1 ⟨6, by decide⟩ (Or.inl (by decide)) (hc1 _ ha),
      pierces_anti_of_ptRotNormal 3 4 1 ⟨6, by decide⟩ (Or.inl (by decide)) (hc1 _ hb)⟩
  · exact ⟨ptRotNormalLine (ngPt 0) 5 (-2) ⟨0, by decide⟩ (Or.inl (by decide)),
      ⟨ngPt 0, mem_ptRotNormalLine .., hg0_p0⟩,
      pierces_anti_of_ptRotNormal 0 5 (-2) ⟨0, by decide⟩ (Or.inl (by decide)) (hc2 _ ha),
      pierces_anti_of_ptRotNormal 0 5 (-2) ⟨0, by decide⟩ (Or.inl (by decide)) (hc2 _ hb)⟩
  · exact ⟨ptRotNormalLine (ngPt 0) 5 2 ⟨0, by decide⟩ (Or.inl (by decide)),
      ⟨ngPt 0, mem_ptRotNormalLine .., hg0_p0⟩,
      pierces_anti_of_ptRotNormal 0 5 2 ⟨0, by decide⟩ (Or.inl (by decide)) (hc3 _ ha),
      pierces_anti_of_ptRotNormal 0 5 2 ⟨0, by decide⟩ (Or.inl (by decide)) (hc3 _ hb)⟩

/-- Two green segments `g₀` and `g_k` (`1 ≤ k ≤ 4`) plus any anti-segment of
`repairedNineGonFamily` are pierced by an explicit line. -/
private theorem repaired_T3_two_greens_zero (k : Fin 9) (hk : 1 ≤ k.val ∧ k.val ≤ 4) (a : AntiIdx) :
    ∃ ℓ : Line2D, ℓ.Pierces (greenSeg 0).toClosedSet ∧ ℓ.Pierces (greenSeg k).toClosedSet ∧
      ℓ.Pierces (antiOfIdx a).toSet := by
  have mkChord : ∀ (i j : Fin 9) (hij : i ≠ j),
      (i = 0 ∨ i = 3) → (j = k ∨ j = k + 3) →
      ivCoversAnti (ivLineOf (ivPt i) (ivPt j)) [i, j] a = true →
      ∃ ℓ : Line2D, ℓ.Pierces (greenSeg 0).toClosedSet ∧ ℓ.Pierces (greenSeg k).toClosedSet ∧
        ℓ.Pierces (antiOfIdx a).toSet := by
    intro i j hij hi hj hcov
    let ℓ := Line2D.ofPoints (ngPt i) (ngPt j) (fun h ↦ hij (ngPt_injective h))
    have hanc : ∀ m ∈ ([i, j] : List (Fin 9)), ngPt m ∈ ℓ.toSet := by
      intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact Line2D.left_mem_ofPoints _
      · exact Line2D.right_mem_ofPoints _
    refine ⟨ℓ, ?_, ?_, pierces_anti_of_ivCovers
      (ivLineContains_ofPoints _ (ivContains_ngPt i) (ivContains_ngPt j)) hanc hcov⟩
    · rcases hi with h1 | h2
      · exact ⟨ngPt i, Line2D.left_mem_ofPoints _, h1 ▸ left_mem_segment ℝ _ _⟩
      · exact ⟨ngPt i, Line2D.left_mem_ofPoints _, h2 ▸ right_mem_segment ℝ _ _⟩
    · rcases hj with h1 | h2
      · exact ⟨ngPt j, Line2D.right_mem_ofPoints _, h1 ▸ left_mem_segment ℝ _ _⟩
      · exact ⟨ngPt j, Line2D.right_mem_ofPoints _, h2 ▸ right_mem_segment ℝ _ _⟩
  fin_cases k
  · simp at hk
  · have hchk : ∀ x : AntiIdx,
        ivCoversAnti (ivLineOf (ivPt 0) (ivPt 1)) [0, 1] x ||
        ivCoversAnti (ivLineOf (ivPt 3) (ivPt 4)) [3, 4] x ||
        ivCoversAnti (ivLineOf (ivPt 0) (ivPt 4)) [0, 4] x ||
        ivCoversAnti (ivLineOf (ivPt 3) (ivPt 1)) [3, 1] x = true := by decide
    have hc := hchk a; simp only [Bool.or_eq_true] at hc
    rcases hc with ((h | h) | h) | h
    · exact mkChord 0 1 (by decide) (Or.inl rfl) (Or.inl rfl) h
    · exact mkChord 3 4 (by decide) (Or.inr rfl) (Or.inr rfl) h
    · exact mkChord 0 4 (by decide) (Or.inl rfl) (Or.inr rfl) h
    · exact mkChord 3 1 (by decide) (Or.inr rfl) (Or.inl rfl) h
  · have hchk : ∀ x : AntiIdx,
        ivCoversAnti (ivLineOf (ivPt 0) (ivPt 2)) [0, 2] x ||
        ivCoversAnti (ivLineOf (ivPt 3) (ivPt 5)) [3, 5] x ||
        ivCoversAnti (ivLineOf (ivPt 0) (ivPt 5)) [0, 5] x ||
        ivCoversAnti (ivLineOf (ivPt 3) (ivPt 2)) [3, 2] x ||
        ivCoversAnti (ivLineOf (ivPt 1) (ivPt 4)) [1, 4] x = true := by decide
    have hc := hchk a; simp only [Bool.or_eq_true] at hc
    rcases hc with (((h | h) | h) | h) | h
    · exact mkChord 0 2 (by decide) (Or.inl rfl) (Or.inl rfl) h
    · exact mkChord 3 5 (by decide) (Or.inr rfl) (Or.inr rfl) h
    · exact mkChord 0 5 (by decide) (Or.inl rfl) (Or.inr rfl) h
    · exact mkChord 3 2 (by decide) (Or.inr rfl) (Or.inl rfl) h
    · let ℓ := Line2D.ofPoints (ngPt 1) (ngPt 4) (fun e ↦ absurd (ngPt_injective e) (by decide))
      have hanc : ∀ m ∈ ([1, 4] : List (Fin 9)), ngPt m ∈ ℓ.toSet := by
        intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact Line2D.left_mem_ofPoints _
        · exact Line2D.right_mem_ofPoints _
      exact ⟨ℓ, chord_pierces_greenSeg (by decide : (1 : Fin 9) < 4) (by decide),
        chord_pierces_greenSeg (by decide : (1 : Fin 9) < 4) (by decide),
        pierces_anti_of_ivCovers
          (ivLineContains_ofPoints _ (ivContains_ngPt 1) (ivContains_ngPt 4)) hanc h⟩
  · have hchk : ∀ x : AntiIdx,
        ivCoversAnti (ivPtRotNormal (ivPt 3) 4 1 ⟨6, by decide⟩) [3] x ||
        ivCoversAnti (ivPtRotNormal (ivPt 3) 5 (-2) ⟨6, by decide⟩) [3] x ||
        ivCoversAnti (ivPtRotNormal (ivPt 3) 5 2 ⟨6, by decide⟩) [3] x = true := by decide
    have hc := hchk a; simp only [Bool.or_eq_true] at hc
    rcases hc with (h | h) | h
    · exact ⟨ptRotNormalLine (ngPt 3) 4 1 ⟨6, by decide⟩ (Or.inl (by decide)),
        ⟨ngPt 3, mem_ptRotNormalLine .., right_mem_segment ℝ _ _⟩,
        ⟨ngPt 3, mem_ptRotNormalLine .., left_mem_segment ℝ _ _⟩,
        pierces_anti_of_ptRotNormal 3 4 1 ⟨6, by decide⟩ (Or.inl (by decide)) h⟩
    · exact ⟨ptRotNormalLine (ngPt 3) 5 (-2) ⟨6, by decide⟩ (Or.inl (by decide)),
        ⟨ngPt 3, mem_ptRotNormalLine .., right_mem_segment ℝ _ _⟩,
        ⟨ngPt 3, mem_ptRotNormalLine .., left_mem_segment ℝ _ _⟩,
        pierces_anti_of_ptRotNormal 3 5 (-2) ⟨6, by decide⟩ (Or.inl (by decide)) h⟩
    · exact ⟨ptRotNormalLine (ngPt 3) 5 2 ⟨6, by decide⟩ (Or.inl (by decide)),
        ⟨ngPt 3, mem_ptRotNormalLine .., right_mem_segment ℝ _ _⟩,
        ⟨ngPt 3, mem_ptRotNormalLine .., left_mem_segment ℝ _ _⟩,
        pierces_anti_of_ptRotNormal 3 5 2 ⟨6, by decide⟩ (Or.inl (by decide)) h⟩
  · let qPt : Pt := (19 / 20 : ℝ) • ngPt 4 + (1 / 20 : ℝ) • ngPt 7
    let ivQ : Iv × Iv :=
      (ivAdd (ivMul ⟨95000, 95000⟩ (ivPt 4).1) (ivMul ⟨5000, 5000⟩ (ivPt 7).1),
       ivAdd (ivMul ⟨95000, 95000⟩ (ivPt 4).2) (ivMul ⟨5000, 5000⟩ (ivPt 7).2))
    have hq_iv : ivContains ivQ.1 (qPt 0) ∧ ivContains ivQ.2 (qPt 1) := by
      have h95 : ivContains ⟨95000, 95000⟩ (19 / 20 : ℝ) := by dsimp [ivContains, ivD]; norm_num
      have h05 : ivContains ⟨5000, 5000⟩ (1 / 20 : ℝ) := by dsimp [ivContains, ivD]; norm_num
      have h4 := ivContains_ngPt 4; have h7 := ivContains_ngPt 7
      simpa only [ivQ, qPt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using And.intro
        (ivContains_add (ivContains_mul h95 h4.1) (ivContains_mul h05 h7.1))
        (ivContains_add (ivContains_mul h95 h4.2) (ivContains_mul h05 h7.2))
    have hq_ne : ngPt 3 ≠ qPt := by
      intro heq
      have h3 := ivContains_ngPt 3
      have h0 : ngPt 3 0 = qPt 0 := congrArg (fun p : Pt ↦ p 0) heq
      have hp : ivPos (ivSub (ivPt 3).1 ivQ.1) = true := by decide
      have := pos_of_ivPos (ivContains_sub h3.1 hq_iv.1) hp
      linarith
    have hchk : ∀ x : AntiIdx,
        ivCoversAnti (ivLineOf (ivPt 3) (ivPt 4)) [3, 4] x ||
        ivCoversAnti (ivLineOf (ivPt 0) (ivPt 7)) [0, 7] x ||
        ivCoversAnti (ivLineOf (ivPt 3) ivQ) [3] x ||
        ivCoversAnti (ivLineOf (ivPt 0) (ivPt 4)) [0, 4] x = true := by decide
    have hc := hchk a; simp only [Bool.or_eq_true] at hc
    rcases hc with ((h | h) | h) | h
    · exact mkChord 3 4 (by decide) (Or.inr rfl) (Or.inl rfl) h
    · exact mkChord 0 7 (by decide) (Or.inl rfl) (Or.inr rfl) h
    · let ℓ := Line2D.ofPoints (ngPt 3) qPt hq_ne
      have hanc : ∀ m ∈ ([3] : List (Fin 9)), ngPt m ∈ ℓ.toSet := by
        intro m hm; simp only [List.mem_singleton] at hm; subst hm
        exact Line2D.left_mem_ofPoints _
      have hq_mem : qPt ∈ (greenSeg 4).toClosedSet := by
        rw [Segment2D.toClosedSet_eq_segment, segment_eq_image]
        refine ⟨1 / 20, ⟨by norm_num, by norm_num⟩, ?_⟩
        dsimp [qPt, greenSeg]; norm_num
      exact ⟨ℓ, ⟨ngPt 3, Line2D.left_mem_ofPoints _, right_mem_segment ℝ _ _⟩,
        ⟨qPt, Line2D.right_mem_ofPoints _, hq_mem⟩,
        pierces_anti_of_ivCovers (ivLineContains_ofPoints _ (ivContains_ngPt 3) hq_iv) hanc h⟩
    · exact mkChord 0 4 (by decide) (Or.inl rfl) (Or.inl rfl) h
  · simp at hk
  · simp at hk
  · simp at hk
  · simp at hk

private theorem three_greens_pierceable (a b c : Fin 9) :
    ∃ ℓ : Line2D, ℓ.Pierces (greenSeg a).toClosedSet ∧
      ℓ.Pierces (greenSeg b).toClosedSet ∧ ℓ.Pierces (greenSeg c).toClosedSet := by
  let chordHits (i j k : Fin 9) : Bool :=
    let p := k.val; let q := (k + 3).val
    !((i.val < p && p < j.val && i.val < q && q < j.val) ||
      ((p < i.val || j.val < p) && (q < i.val || j.val < q)))
  have hex : ∀ x y z : Fin 9, ∃ i j : Fin 9, i < j ∧
      chordHits i j x = true ∧ chordHits i j y = true ∧ chordHits i j z = true := by decide
  obtain ⟨i, j, hij, hx, hy, hz⟩ := hex a b c
  refine ⟨Line2D.ofPoints (ngPt i) (ngPt j) (fun h ↦ absurd (ngPt_injective h) hij.ne),
    chord_pierces_greenSeg hij ?_, chord_pierces_greenSeg hij ?_,
    chord_pierces_greenSeg hij ?_⟩ <;>
    simp only [chordHits, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff,
      decide_eq_false_iff_not] at hx hy hz <;> omega

/-- **Repaired family `T(3)` theorem**: any three elements of the 45-element family
`repairedNineGonFamily` can be pierced by a line. -/
theorem repairedNineGonFamily_hasT3 :
    HasTkProperty 3 (GeoObj.toSet '' (repairedNineGonFamily : Set GeoObj)) := by
  rw [hasTkProperty_three_iff]
  have hmem_elim : ∀ S ∈ GeoObj.toSet '' (repairedNineGonFamily : Set GeoObj),
      (∃ k : Fin 9, S = (greenSeg k).toClosedSet) ∨
      (∃ idx : AntiIdx, S = (antiOfIdx idx).toSet) := by
    rintro _ ⟨g, hgF, rfl⟩
    simp only [Finset.mem_coe, repairedNineGonFamily, paperNineGonFamily, Finset.mem_union,
      Finset.mem_image, Finset.mem_univ, true_and] at hgF
    rcases hgF with (((⟨k, rfl⟩ | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩
    · exact Or.inl ⟨k, rfl⟩
    · exact Or.inr ⟨(0, k), rfl⟩
    · exact Or.inr ⟨(2, k), rfl⟩
    · exact Or.inr ⟨(3, k), rfl⟩
    · exact Or.inr ⟨(1, k), rfl⟩
  have hrot_anti : ∀ (r : Fin 9) (ℓ : Line2D) (idx : AntiIdx),
      ℓ.Pierces (antiOfIdx (idx.1, idx.2 - r)).toSet →
      (rotLine r ℓ).Pierces (antiOfIdx idx).toSet := by
    intro r ℓ ⟨t, k⟩ h
    have h4 : k - r + 4 + r = k + 4 := (by decide : ∀ a b : Fin 9, a - b + 4 + b = a + 4) k r
    have h3 : k - r + 3 + r = k + 3 := (by decide : ∀ a b : Fin 9, a - b + 3 + b = a + 3) k r
    have h1 : k - r + 1 + r = k + 1 := (by decide : ∀ a b : Fin 9, a - b + 1 + b = a + 1) k r
    have h0 : k - r + r = k := (by decide : ∀ a b : Fin 9, a - b + b = a) k r
    fin_cases t
    · exact rot9_pierces_anti r ℓ (antiOfIdx (0, k - r)) (antiOfIdx (0, k))
        (by simp [antiOfIdx, redAntiSeg, rot9_ngPt, h0])
        (by simp [antiOfIdx, redAntiSeg, rot9_ngPt, h4]) rfl h
    · exact rot9_pierces_anti r ℓ (antiOfIdx (1, k - r)) (antiOfIdx (1, k))
        (by simp [antiOfIdx, step3AntiSeg, greenSeg, rot9_ngPt, h0])
        (by simp [antiOfIdx, step3AntiSeg, greenSeg, rot9_ngPt, h3]) rfl h
    · exact rot9_pierces_anti r ℓ (antiOfIdx (2, k - r)) (antiOfIdx (2, k))
        (by simp [antiOfIdx, purpleAntiSeg, rot9_wPt, h0])
        (by simp [antiOfIdx, purpleAntiSeg, rot9_uPt, h0]) rfl h
    · exact rot9_pierces_anti r ℓ (antiOfIdx (3, k - r)) (antiOfIdx (3, k))
        (by simp [antiOfIdx, purpleTildeAntiSeg, rot9_wPt, h0])
        (by simp [antiOfIdx, purpleTildeAntiSeg, rot9_uPt, h1]) rfl h
  have hrot_green : ∀ (r : Fin 9) (ℓ : Line2D) (k : Fin 9),
      ℓ.Pierces (greenSeg (k - r)).toClosedSet →
      (rotLine r ℓ).Pierces (greenSeg k).toClosedSet := by
    intro r ℓ k h
    have h0 : k - r + r = k := (by decide : ∀ a b : Fin 9, a - b + b = a) k r
    have h3 : k - r + 3 + r = k + 3 := (by decide : ∀ a b : Fin 9, a - b + 3 + b = a + 3) k r
    exact rot9_pierces_seg r ℓ (greenSeg (k - r)) (greenSeg k)
      (by simp [greenSeg, rot9_ngPt, h0]) (by simp [greenSeg, rot9_ngPt, h3]) h
  have h1g : ∀ (k : Fin 9) (a b : AntiIdx),
      ∃ ℓ : Line2D, ℓ.Pierces (greenSeg k).toClosedSet ∧
        ℓ.Pierces (antiOfIdx a).toSet ∧ ℓ.Pierces (antiOfIdx b).toSet := by
    intro k a b
    obtain ⟨ℓ, hg, ha, hb⟩ := repaired_T3_one_green_zero (a.1, a.2 - k) (b.1, b.2 - k)
    refine ⟨rotLine k ℓ, hrot_green k ℓ k (by simpa using hg),
      hrot_anti k ℓ a ha, hrot_anti k ℓ b hb⟩
  have h2g : ∀ (k₁ k₂ : Fin 9) (a : AntiIdx),
      ∃ ℓ : Line2D, ℓ.Pierces (greenSeg k₁).toClosedSet ∧
        ℓ.Pierces (greenSeg k₂).toClosedSet ∧ ℓ.Pierces (antiOfIdx a).toSet := by
    intro k₁ k₂ a
    by_cases heq : k₁ = k₂
    · subst heq; obtain ⟨ℓ, hg, ha, -⟩ := h1g k₁ a a; exact ⟨ℓ, hg, hg, ha⟩
    · let d : Fin 9 := k₂ - k₁
      by_cases hd : d.val ≤ 4
      · have hd1 : 1 ≤ d.val := by
          have : d ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
          have : d.val ≠ 0 := fun h ↦ this (Fin.ext h)
          omega
        obtain ⟨ℓ, hg0, hgd, ha⟩ := repaired_T3_two_greens_zero d ⟨hd1, hd⟩ (a.1, a.2 - k₁)
        refine ⟨rotLine k₁ ℓ, hrot_green k₁ ℓ k₁ (by simpa using hg0),
          hrot_green k₁ ℓ k₂ (by simpa [d] using hgd), hrot_anti k₁ ℓ a ha⟩
      · let d' : Fin 9 := k₁ - k₂
        have hd' : 1 ≤ d'.val ∧ d'.val ≤ 4 := by
          have hsum : d + d' = 0 := (by decide : ∀ x y : Fin 9, (y - x) + (x - y) = 0) k₁ k₂
          have hd0 : d.val ≠ 0 := fun h ↦ (sub_ne_zero.mpr (Ne.symm heq)) (Fin.ext h)
          have hval : (d.val + d'.val) % 9 = 0 := congrArg Fin.val hsum
          omega
        obtain ⟨ℓ, hg0, hgd, ha⟩ := repaired_T3_two_greens_zero d' hd' (a.1, a.2 - k₂)
        refine ⟨rotLine k₂ ℓ, hrot_green k₂ ℓ k₁ (by simpa [d'] using hgd),
          hrot_green k₂ ℓ k₂ (by simpa using hg0), hrot_anti k₂ ℓ a ha⟩
  intro S₁ h₁ S₂ h₂ S₃ h₃
  rcases hmem_elim S₁ h₁ with ⟨k₁, rfl⟩ | ⟨a₁, rfl⟩ <;>
    rcases hmem_elim S₂ h₂ with ⟨k₂, rfl⟩ | ⟨a₂, rfl⟩ <;>
    rcases hmem_elim S₃ h₃ with ⟨k₃, rfl⟩ | ⟨a₃, rfl⟩
  · exact three_greens_pierceable k₁ k₂ k₃
  · exact h2g k₁ k₂ a₃
  · obtain ⟨ℓ, h1, h3, h2⟩ := h2g k₁ k₃ a₂; exact ⟨ℓ, h1, h2, h3⟩
  · exact h1g k₁ a₂ a₃
  · obtain ⟨ℓ, h2, h3, h1⟩ := h2g k₂ k₃ a₁; exact ⟨ℓ, h1, h2, h3⟩
  · obtain ⟨ℓ, h2, h1, h3⟩ := h1g k₂ a₁ a₃; exact ⟨ℓ, h1, h2, h3⟩
  · obtain ⟨ℓ, h3, h1, h2⟩ := h1g k₃ a₁ a₂; exact ⟨ℓ, h1, h2, h3⟩
  · classical
    obtain ⟨ℓ, hℓ⟩ := exists_line_piercing_all_antiSegments
      ({antiOfIdx a₁, antiOfIdx a₂, antiOfIdx a₃} : Finset AntiSegment2D)
    exact ⟨ℓ, hℓ _ (by simp), hℓ _ (by simp), hℓ _ (by simp)⟩

/-- **Claim 3.4 (`lem:3piercing`, `main.tex:356-358`)**: any three elements of the literal regular
9-gon family `paperNineGonFamily` can be pierced by a line. -/
theorem claim_3piercing :
    HasTkProperty 3 (GeoObj.toSet '' (paperNineGonFamily : Set GeoObj)) := by
  classical
  refine hasTkProperty_mono ?_ repairedNineGonFamily_hasT3
  exact Set.image_mono (Finset.coe_subset.2 Finset.subset_union_left)

end Papers.arxiv_2604_23330
