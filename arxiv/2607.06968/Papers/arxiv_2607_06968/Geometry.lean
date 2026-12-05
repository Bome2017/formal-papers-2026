module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvin Chiu, David Eppstein, Michael T.
   Goodrich, Songyu Liu, "Layer-Respecting Linear Graph Layouts", arXiv:2607.06968,
   https://arxiv.org/abs/2607.06968. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Sym.Sym2

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Plane Geometry for Arc Diagrams, Layered Drawings, and Linear Cylindric Drawings

This module formalizes the geometric models and crossing characterizations from Sections 2.3, 3.1,
and 3.2 of Chiu, Eppstein, Goodrich, and Liu, *Layer-Respecting Linear Graph Layouts*
(`arXiv:2607.06968`, `main.tex`).

## Main definitions

- `ArcSide`: side of a horizontal line (`above` or `below`).
- `CylindricEdgeMode`: the four drawing modes of an edge in an unrolled cylinder (Style 5).
- `chordLo`, `chordHi`, `IsChordCrossing`: spine endpoint order and interleaving crossing relation
  for undirected edges (`main.tex:397-400`).
- `openSemicircleArc`, `openQuarterCircleArc`, `openSegment2D`: open interior point sets in
  `ℝ × ℝ` of semicircular arcs, quarter-circle arcs, and straight line segments.
- `IsProperArcCurve`: continuous `x`-monotone proper arc on a given side of the horizontal line.

## Main results

- `spacing_ge_max_implies_angle_ge_45`, `spacing_gt_sqrt2_sub_one_implies_quarterCircles_disjoint`:
  exact vertical-spacing sufficiency proofs for Constraints 2 and 3 (`main.tex:377-378`).
- `openSemicircleArc_disjoint_iff_not_isChordCrossing`,
  `openQuarterCircleArc_disjoint_iff_not_isChordCrossing`, and `lemma_arc_cross_iff`
  (Section 3.1, Lemma 3, `main.tex:402-404`): crossing characterizations
  for semicircular arcs, quarter-circle arcs, and general continuous `x`-monotone proper arcs.
- `lemma_interlayer_cross_iff` (Section 3.2, Lemma 4, `main.tex:465-470`):
  straight-line interlayer segment crossing criterion `(τ u - τ u') * (τ v - τ v') ≥ 0`.
- `lemma_mixed_aboveBot_cross_iff`, `lemma_mixed_belowTop_cross_iff` (Section 3.2, Lemma 5,
  `main.tex:472-474`): mixed crossing criterion between a quarter-circle
  intralayer arc and a straight interlayer segment of angle at least 45 degrees.
-/

public section

namespace Papers.arxiv_2607_06968

/-- Side of a horizontal line on which a proper arc is drawn. -/
inductive ArcSide where
  /-- Drawn above the horizontal line. -/
  | above
  /-- Drawn below the horizontal line. -/
  | below
  deriving DecidableEq, Repr

/-- Signed vertical direction (`+1` for `above`, `-1` for `below`). -/
def ArcSide.sign : ArcSide → ℝ
  | .above => 1
  | .below => -1

@[simp]
theorem ArcSide.sign_above : ArcSide.above.sign = 1 := by rfl

@[simp]
theorem ArcSide.sign_below : ArcSide.below.sign = -1 := by rfl

theorem ArcSide.sign_mul_sign (s : ArcSide) : s.sign * s.sign = 1 := by
  cases s <;> norm_num

theorem ArcSide.sign_ne_zero (s : ArcSide) : s.sign ≠ 0 := by
  cases s <;> norm_num

/-- All four drawing modes for an undirected edge in an unrolled linear cylindric drawing
(Style 5, `main.tex:619-620`). -/
inductive CylindricEdgeMode where
  /-- Quarter-circle arc drawn below the top line. -/
  | arcBelowTop
  /-- Quarter-circle arc drawn above the bottom line. -/
  | arcAboveBot
  /-- Straight line segment going upward from left-bottom to right-top. -/
  | straightUp
  /-- Straight line segment going downward from left-top to right-bottom. -/
  | straightDown
  deriving DecidableEq, Repr

/-! ### Endpoint ordering and chord crossing (`main.tex:397-400`) -/

section ChordCrossing

variable {V α γ : Type*}

/-- Smaller endpoint position of an undirected edge `e : Sym2 V` under `pos : V → α`. -/
def chordLo [LinearOrder α] (pos : V → α) : Sym2 V → α :=
  Sym2.lift ⟨fun u v ↦ min (pos u) (pos v), fun _ _ ↦ min_comm _ _⟩

/-- Larger endpoint position of an undirected edge `e : Sym2 V` under `pos : V → α`. -/
def chordHi [LinearOrder α] (pos : V → α) : Sym2 V → α :=
  Sym2.lift ⟨fun u v ↦ max (pos u) (pos v), fun _ _ ↦ max_comm _ _⟩

@[simp]
theorem chordLo_mk [LinearOrder α] (pos : V → α) (u v : V) :
    chordLo pos s(u, v) = min (pos u) (pos v) := by
  rfl

@[simp]
theorem chordHi_mk [LinearOrder α] (pos : V → α) (u v : V) :
    chordHi pos s(u, v) = max (pos u) (pos v) := by
  rfl

/-- Two edges `e₁, e₂ : Sym2 V` cross with respect to `pos` if their endpoints strictly
interleave (`main.tex:397-400`): `lo(e₁) < lo(e₂) < hi(e₁) < hi(e₂)` or symmetrically
`lo(e₂) < lo(e₁) < hi(e₂) < hi(e₁)`. -/
def IsChordCrossing [LinearOrder α] (pos : V → α) (e₁ e₂ : Sym2 V) : Prop :=
  (chordLo pos e₁ < chordLo pos e₂ ∧ chordLo pos e₂ < chordHi pos e₁ ∧
    chordHi pos e₁ < chordHi pos e₂) ∨
  (chordLo pos e₂ < chordLo pos e₁ ∧ chordLo pos e₁ < chordHi pos e₂ ∧
    chordHi pos e₂ < chordHi pos e₁)

theorem isChordCrossing_iff [LinearOrder α] (pos : V → α) (e₁ e₂ : Sym2 V) :
    IsChordCrossing pos e₁ e₂ ↔
      (chordLo pos e₁ < chordLo pos e₂ ∧ chordLo pos e₂ < chordHi pos e₁ ∧
        chordHi pos e₁ < chordHi pos e₂) ∨
      (chordLo pos e₂ < chordLo pos e₁ ∧ chordLo pos e₁ < chordHi pos e₂ ∧
        chordHi pos e₂ < chordHi pos e₁) := by
  rfl

instance instDecidableRelIsChordCrossing [LinearOrder α] (pos : V → α) :
    DecidableRel (IsChordCrossing pos) :=
  fun e₁ e₂ ↦ decidable_of_iff' _ (isChordCrossing_iff pos e₁ e₂)

theorem isChordCrossing_symm [LinearOrder α] {pos : V → α} {e₁ e₂ : Sym2 V}
    (h : IsChordCrossing pos e₁ e₂) : IsChordCrossing pos e₂ e₁ := by
  rw [isChordCrossing_iff] at h ⊢
  exact h.symm

theorem isChordCrossing_irrefl [LinearOrder α] (pos : V → α) (e : Sym2 V) :
    ¬ IsChordCrossing pos e e := by
  rw [isChordCrossing_iff]
  rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact lt_irrefl _ h

theorem chordLo_comp_strictMono [LinearOrder α] [LinearOrder γ]
    (pos : V → α) {f : α → γ} (hf : StrictMono f) (e : Sym2 V) :
    chordLo (f ∘ pos) e = f (chordLo pos e) := by
  induction e using Sym2.ind with
  | _ u v => simp [hf.monotone.map_min]

theorem chordHi_comp_strictMono [LinearOrder α] [LinearOrder γ]
    (pos : V → α) {f : α → γ} (hf : StrictMono f) (e : Sym2 V) :
    chordHi (f ∘ pos) e = f (chordHi pos e) := by
  induction e using Sym2.ind with
  | _ u v => simp [hf.monotone.map_max]

theorem isChordCrossing_comp_strictMono_iff [LinearOrder α] [LinearOrder γ]
    (pos : V → α) {f : α → γ} (hf : StrictMono f) (e₁ e₂ : Sym2 V) :
    IsChordCrossing (f ∘ pos) e₁ e₂ ↔ IsChordCrossing pos e₁ e₂ := by
  simp only [isChordCrossing_iff, chordLo_comp_strictMono _ hf, chordHi_comp_strictMono _ hf,
    hf.lt_iff_lt]

end ChordCrossing

/-! ### Semicircular arcs, quarter-circle arcs, and straight line segments -/

/-- Height of a semicircle on `[a, b]` at horizontal coordinate `x`. -/
noncomputable def semicircleHeight (a b x : ℝ) : ℝ :=
  Real.sqrt ((x - a) * (b - x))

/-- Open interior of a semicircular arc joining `(a, y₀)` to `(b, y₀)` on side `side` of
`y = y₀`. -/
def openSemicircleArc (a b y₀ : ℝ) (side : ArcSide) : Set (ℝ × ℝ) :=
  { p | a < p.1 ∧ p.1 < b ∧ p.2 = y₀ + side.sign * semicircleHeight a b p.1 }

/-- Height of a 90-degree quarter-circle arc on `[a, b]` at horizontal coordinate `x`:
the unique nonnegative root `h` of `h^2 + (b - a) * h = (x - a) * (b - x)`. -/
noncomputable def quarterCircleHeight (a b x : ℝ) : ℝ :=
  (Real.sqrt ((b - a) ^ 2 + 4 * (x - a) * (b - x)) - (b - a)) / 2

/-- Open interior of a quarter-circle arc joining `(a, y₀)` to `(b, y₀)` on side `side` of
`y = y₀`. -/
def openQuarterCircleArc (a b y₀ : ℝ) (side : ArcSide) : Set (ℝ × ℝ) :=
  { p | a < p.1 ∧ p.1 < b ∧ p.2 = y₀ + side.sign * quarterCircleHeight a b p.1 }

/-- Open straight line segment between `p` and `q` in `ℝ × ℝ`. -/
def openSegment2D (p q : ℝ × ℝ) : Set (ℝ × ℝ) :=
  { r | ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      r.1 = (1 - t) * p.1 + t * q.1 ∧ r.2 = (1 - t) * p.2 + t * q.2 }

/-- Membership characterization for `openSemicircleArc`. -/
theorem mem_openSemicircleArc_iff {a b y₀ : ℝ} {side : ArcSide} {p : ℝ × ℝ} :
    p ∈ openSemicircleArc a b y₀ side ↔
      a < p.1 ∧ p.1 < b ∧ p.2 = y₀ + side.sign * semicircleHeight a b p.1 := by
  rfl

/-- Membership characterization for `openQuarterCircleArc`. -/
theorem mem_openQuarterCircleArc_iff {a b y₀ : ℝ} {side : ArcSide} {p : ℝ × ℝ} :
    p ∈ openQuarterCircleArc a b y₀ side ↔
      a < p.1 ∧ p.1 < b ∧ p.2 = y₀ + side.sign * quarterCircleHeight a b p.1 := by
  rfl

/-- Membership characterization for `openSegment2D`. -/
theorem mem_openSegment2D_iff {p q r : ℝ × ℝ} :
    r ∈ openSegment2D p q ↔
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧
        r.1 = (1 - t) * p.1 + t * q.1 ∧ r.2 = (1 - t) * p.2 + t * q.2 := by
  rfl

/-- A continuous `x`-monotone proper arc on `[a, b]` on side `side` of `y = y₀`:
the graph of a continuous function `f` on `[a, b]` with `f a = y₀`, `f b = y₀`, and
`0 < side.sign * (f x - y₀)` for all `x ∈ (a, b)`. -/
def IsProperArcCurve (a b y₀ : ℝ) (side : ArcSide) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Set.Icc a b) ∧ f a = y₀ ∧ f b = y₀ ∧
    ∀ x, a < x → x < b → 0 < side.sign * (f x - y₀)

/-- Open interior point set of a proper arc curve `f` on `(a, b)`. -/
def properArcGraph (a b : ℝ) (f : ℝ → ℝ) : Set (ℝ × ℝ) :=
  { p | a < p.1 ∧ p.1 < b ∧ p.2 = f p.1 }

theorem semicircleHeight_pos {a b x : ℝ} (hax : a < x) (hxb : x < b) :
    0 < semicircleHeight a b x :=
  Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr hax) (sub_pos.mpr hxb))

theorem semicircleHeight_left (a b : ℝ) : semicircleHeight a b a = 0 := by
  simp [semicircleHeight]

theorem semicircleHeight_right (a b : ℝ) : semicircleHeight a b b = 0 := by
  simp [semicircleHeight]

theorem semicircleHeight_sq {a b x : ℝ} (hax : a ≤ x) (hxb : x ≤ b) :
    semicircleHeight a b x ^ 2 = (x - a) * (b - x) :=
  Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hax) (sub_nonneg.mpr hxb))

/-- Semicircular arcs are proper `x`-monotone arc curves. -/
theorem isProperArcCurve_semicircle (a b y₀ : ℝ) (side : ArcSide) :
    IsProperArcCurve a b y₀ side (fun x ↦ y₀ + side.sign * semicircleHeight a b x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold semicircleHeight; fun_prop
  · simp [semicircleHeight_left]
  · simp [semicircleHeight_right]
  · intro x hax hxb
    rw [add_sub_cancel_left, ← mul_assoc, side.sign_mul_sign, one_mul]
    exact semicircleHeight_pos hax hxb

/-- Every point on `openSemicircleArc a b y₀ side` lies on the circle of diameter `[a, b]`. -/
theorem mem_openSemicircleArc_circle_eq {a b y₀ : ℝ} {side : ArcSide} {p : ℝ × ℝ}
    (hp : p ∈ openSemicircleArc a b y₀ side) :
    (p.1 - (a + b) / 2) ^ 2 + (p.2 - y₀) ^ 2 = ((b - a) / 2) ^ 2 := by
  rcases hp with ⟨hax, hxb, hy⟩
  have hsq : (p.2 - y₀) ^ 2 = (p.1 - a) * (b - p.1) := by
    rw [hy, add_sub_cancel_left, mul_pow]
    have hs : side.sign ^ 2 = 1 := by cases side <;> norm_num
    rw [hs, one_mul, semicircleHeight_sq hax.le hxb.le]
  linarith [show (p.1 - (a + b) / 2) ^ 2 + (p.1 - a) * (b - p.1) = ((b - a) / 2) ^ 2 by ring]

theorem quarterCircleHeight_left {a b : ℝ} (hab : a ≤ b) : quarterCircleHeight a b a = 0 := by
  unfold quarterCircleHeight
  have h0 : (b - a) ^ 2 + 4 * (a - a) * (b - a) = (b - a) ^ 2 := by ring
  rw [h0, Real.sqrt_sq (sub_nonneg.mpr hab)]
  ring

theorem quarterCircleHeight_right {a b : ℝ} (hab : a ≤ b) : quarterCircleHeight a b b = 0 := by
  unfold quarterCircleHeight
  have h0 : (b - a) ^ 2 + 4 * (b - a) * (b - b) = (b - a) ^ 2 := by ring
  rw [h0, Real.sqrt_sq (sub_nonneg.mpr hab)]
  ring

theorem quarterCircleHeight_pos {a b x : ℝ} (hax : a < x) (hxb : x < b) :
    0 < quarterCircleHeight a b x := by
  unfold quarterCircleHeight
  have hprod : 0 < (x - a) * (b - x) := mul_pos (sub_pos.mpr hax) (sub_pos.mpr hxb)
  have hba : 0 < b - a := by linarith
  have hlt : b - a < Real.sqrt ((b - a) ^ 2 + 4 * (x - a) * (b - x)) :=
    calc b - a = Real.sqrt ((b - a) ^ 2) := (Real.sqrt_sq hba.le).symm
      _ < Real.sqrt ((b - a) ^ 2 + 4 * (x - a) * (b - x)) :=
          Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  linarith

theorem quarterCircleHeight_eq_quad {a b x : ℝ} (hax : a ≤ x) (hxb : x ≤ b) :
    quarterCircleHeight a b x ^ 2 + (b - a) * quarterCircleHeight a b x = (x - a) * (b - x) := by
  unfold quarterCircleHeight
  have hnn : 0 ≤ (b - a) ^ 2 + 4 * (x - a) * (b - x) :=
    add_nonneg (sq_nonneg _) (by nlinarith)
  have hsq := Real.sq_sqrt hnn
  nlinarith

/-- Quarter-circle arcs are proper `x`-monotone arc curves. -/
theorem isProperArcCurve_quarterCircle {a b : ℝ} (hab : a ≤ b) (y₀ : ℝ) (side : ArcSide) :
    IsProperArcCurve a b y₀ side (fun x ↦ y₀ + side.sign * quarterCircleHeight a b x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold quarterCircleHeight; fun_prop
  · simp [quarterCircleHeight_left hab]
  · simp [quarterCircleHeight_right hab]
  · intro x hax hxb
    rw [add_sub_cancel_left, ← mul_assoc, side.sign_mul_sign, one_mul]
    exact quarterCircleHeight_pos hax hxb

/-- Every point on `openQuarterCircleArc a b y₀ side` lies on the quarter-circle of radius
`(b - a) / √2` centered at `((a + b) / 2, y₀ - side.sign * (b - a) / 2)`. -/
theorem mem_openQuarterCircleArc_circle_eq {a b y₀ : ℝ} {side : ArcSide} {p : ℝ × ℝ}
    (hp : p ∈ openQuarterCircleArc a b y₀ side) :
    (p.1 - (a + b) / 2) ^ 2 + (p.2 - (y₀ - side.sign * (b - a) / 2)) ^ 2 =
      (b - a) ^ 2 / 2 := by
  rcases hp with ⟨hax, hxb, hy⟩
  have hq := quarterCircleHeight_eq_quad hax.le hxb.le
  have hs : side.sign ^ 2 = 1 := by cases side <;> norm_num
  have hdiff : p.2 - (y₀ - side.sign * (b - a) / 2) =
      side.sign * (quarterCircleHeight a b p.1 + (b - a) / 2) := by
    rw [hy]
    ring
  rw [hdiff, mul_pow, hs, one_mul]
  nlinarith

/-- Maximum vertical height of a quarter-circle arc on `[a, b]` is `(√2 - 1) / 2 * (b - a)`. -/
theorem quarterCircleHeight_le_apex {a b x : ℝ} (hax : a ≤ x) (hxb : x ≤ b) :
    quarterCircleHeight a b x ≤ (Real.sqrt 2 - 1) / 2 * (b - a) := by
  unfold quarterCircleHeight
  have hba : 0 ≤ b - a := by linarith
  have h4 : 4 * (x - a) * (b - x) ≤ (b - a) ^ 2 := by
    nlinarith [sq_nonneg ((x - a) - (b - x))]
  have hle : (b - a) ^ 2 + 4 * (x - a) * (b - x) ≤ 2 * (b - a) ^ 2 := by linarith
  have hsqrt : Real.sqrt ((b - a) ^ 2 + 4 * (x - a) * (b - x)) ≤ Real.sqrt 2 * (b - a) := by
    calc Real.sqrt ((b - a) ^ 2 + 4 * (x - a) * (b - x))
        ≤ Real.sqrt (2 * (b - a) ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt 2 * Real.sqrt ((b - a) ^ 2) := Real.sqrt_mul (by norm_num) _
      _ = Real.sqrt 2 * (b - a) := by rw [Real.sqrt_sq hba]
  linarith

/-- Quarter-circle tangent cone bound at the left endpoint: `h(x) < x - a` on `(a, b)`. -/
theorem quarterCircleHeight_lt_sub_left {a b x : ℝ} (hax : a < x) (hxb : x < b) :
    quarterCircleHeight a b x < x - a := by
  have hpos := quarterCircleHeight_pos hax hxb
  have hq := quarterCircleHeight_eq_quad hax.le hxb.le
  by_contra hge
  push Not at hge
  have h1 : (x - a) ^ 2 + (b - a) * (x - a) ≤ (x - a) * (b - x) := by nlinarith
  nlinarith

/-- Quarter-circle tangent cone bound at the right endpoint: `h(x) < b - x` on `(a, b)`. -/
theorem quarterCircleHeight_lt_sub_right {a b x : ℝ} (hax : a < x) (hxb : x < b) :
    quarterCircleHeight a b x < b - x := by
  have hpos := quarterCircleHeight_pos hax hxb
  have hq := quarterCircleHeight_eq_quad hax.le hxb.le
  by_contra hge
  push Not at hge
  have h1 : (b - x) ^ 2 + (b - a) * (b - x) ≤ (x - a) * (b - x) := by nlinarith
  nlinarith

/-! ### Layer vertical spacing sufficiency (Section 2.3, `main.tex:377-378`) -/

/-- **Constraint 2 spacing sufficiency** (`main.tex:377`): if the vertical distance `yTop - yBot`
between consecutive layers is at least `max |rPrev - lCurr| |lPrev - rCurr|`, then every
interlayer straight segment between `[lPrev, rPrev]` and `[lCurr, rCurr]` has horizontal span
at most `yTop - yBot` (angle at least 45 degrees with respect to the horizontal). -/
theorem spacing_ge_max_implies_angle_ge_45 {lPrev rPrev lCurr rCurr yTop yBot x₁ x₂ : ℝ}
    (hx₁ : lPrev ≤ x₁ ∧ x₁ ≤ rPrev) (hx₂ : lCurr ≤ x₂ ∧ x₂ ≤ rCurr)
    (hdist : max |rPrev - lCurr| |lPrev - rCurr| ≤ yTop - yBot) :
    |x₁ - x₂| ≤ yTop - yBot := by
  have h1 : |rPrev - lCurr| ≤ yTop - yBot := le_trans (le_max_left _ _) hdist
  have h2 : |lPrev - rCurr| ≤ yTop - yBot := le_trans (le_max_right _ _) hdist
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

/-- **Constraint 3 spacing sufficiency** (`main.tex:378`): if the vertical distance `yTop - yBot`
strictly exceeds `(√2 - 1) * max (rPrev - lPrev) (rCurr - lCurr)`, then every open quarter-circle
arc below layer `yTop` is disjoint from every open quarter-circle arc above layer `yBot`. -/
theorem spacing_gt_sqrt2_sub_one_implies_quarterCircles_disjoint
    {lPrev rPrev lCurr rCurr yTop yBot a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : lPrev ≤ a₁ ∧ a₁ < b₁ ∧ b₁ ≤ rPrev) (h₂ : lCurr ≤ a₂ ∧ a₂ < b₂ ∧ b₂ ≤ rCurr)
    (hdist : (Real.sqrt 2 - 1) * max (rPrev - lPrev) (rCurr - lCurr) < yTop - yBot) :
    Disjoint (openQuarterCircleArc a₁ b₁ yTop .below)
      (openQuarterCircleArc a₂ b₂ yBot .above) := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  rcases hp₁ with ⟨ha₁, hb₁, hy₁⟩
  rcases hp₂ with ⟨ha₂, hb₂, hy₂⟩
  have hq₁ := quarterCircleHeight_le_apex ha₁.le hb₁.le
  have hq₂ := quarterCircleHeight_le_apex ha₂.le hb₂.le
  have hsqrt2 : 0 < Real.sqrt 2 - 1 := by
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hm₁ : b₁ - a₁ ≤ max (rPrev - lPrev) (rCurr - lCurr) :=
    le_trans (by linarith) (le_max_left _ _)
  have hm₂ : b₂ - a₂ ≤ max (rPrev - lPrev) (rCurr - lCurr) :=
    le_trans (by linarith) (le_max_right _ _)
  have hsum : quarterCircleHeight a₁ b₁ p.1 + quarterCircleHeight a₂ b₂ p.1 ≤
      (Real.sqrt 2 - 1) * max (rPrev - lPrev) (rCurr - lCurr) := by
    nlinarith
  simp only [ArcSide.sign_below, ArcSide.sign_above, neg_mul, one_mul] at hy₁ hy₂
  linarith

/-! ### Lemma 3: Arc diagram crossings (`\label{lemma:cross}`, `main.tex:402-404`) -/

private lemma interval_trichotomy {a b c d : ℝ}
    (hne : a ≠ c ∨ b ≠ d) :
    ((a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b)) ∨
    (b ≤ c ∨ d ≤ a) ∨
    ((a ≤ c ∧ d ≤ b) ∨ (c ≤ a ∧ b ≤ d)) := by
  rcases lt_trichotomy a c with hac | rfl | hca
  · rcases le_or_gt b c with hbc | hcb
    · exact Or.inr (Or.inl (Or.inl hbc))
    · rcases lt_or_ge b d with hbd | hdb
      · exact Or.inl (Or.inl ⟨hac, hcb, hbd⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hac.le, hdb⟩))
  · rcases lt_or_gt_of_ne (hne.resolve_left (not_not.mpr rfl)) with hbd | hdb
    · exact Or.inr (Or.inr (Or.inr ⟨le_rfl, hbd.le⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨le_rfl, hdb.le⟩))
  · rcases le_or_gt d a with hda | had
    · exact Or.inr (Or.inl (Or.inr hda))
    · rcases lt_or_ge d b with hdb | hbd
      · exact Or.inl (Or.inr ⟨hca, had, hdb⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨hca.le, hbd⟩))

private lemma exists_inter_properArcCurves_of_interleave {a b c d y₀ : ℝ} {side : ArcSide}
    {f g : ℝ → ℝ} (hf : IsProperArcCurve a b y₀ side f) (hg : IsProperArcCurve c d y₀ side g)
    (h1 : a < c) (h2 : c < b) (h3 : b < d) :
    ∃ p : ℝ × ℝ, p ∈ properArcGraph a b f ∧ p ∈ properArcGraph c d g := by
  let diff : ℝ → ℝ := fun x ↦ side.sign * (f x - g x)
  have hsub₁ : Set.Icc c b ⊆ Set.Icc a b := Set.Icc_subset_Icc h1.le le_rfl
  have hsub₂ : Set.Icc c b ⊆ Set.Icc c d := Set.Icc_subset_Icc le_rfl h3.le
  have hcont : ContinuousOn diff (Set.Icc c b) :=
    continuousOn_const.mul ((hf.1.mono hsub₁).sub (hg.1.mono hsub₂))
  have hc_pos : 0 < diff c := by
    dsimp only [diff]
    rw [hg.2.1]
    exact hf.2.2.2 c h1 h2
  have hb_neg : diff b < 0 := by
    dsimp only [diff]
    rw [hf.2.2.1]
    have hg_pos := hg.2.2.2 b h2 h3
    have : side.sign * (y₀ - g b) = -(side.sign * (g b - y₀)) := by ring
    linarith
  obtain ⟨x, hxIcc, hdiff0⟩ := intermediate_value_Icc' h2.le hcont ⟨hb_neg.le, hc_pos.le⟩
  have hcx : c < x := by
    rcases eq_or_lt_of_le hxIcc.1 with rfl | hlt
    · linarith
    · exact hlt
  have hxb : x < b := by
    rcases eq_or_lt_of_le hxIcc.2 with rfl | hlt
    · linarith
    · exact hlt
  have heq : f x = g x := by
    dsimp only [diff] at hdiff0
    have h0 := (mul_eq_zero.mp hdiff0).resolve_left side.sign_ne_zero
    linarith
  exact ⟨(x, f x), ⟨by linarith, hxb, rfl⟩, ⟨hcx, by linarith, heq⟩⟩

private lemma semicircleHeight_lt_of_nested {a b c d x : ℝ}
    (hac : a ≤ c) (hdb : d ≤ b) (hne : a ≠ c ∨ b ≠ d) (hcx : c < x) (hxd : x < d) :
    semicircleHeight c d x < semicircleHeight a b x := by
  unfold semicircleHeight
  refine Real.sqrt_lt_sqrt (mul_nonneg (sub_nonneg.mpr hcx.le) (sub_nonneg.mpr hxd.le)) ?_
  rcases hne with hne | hne
  · have hlt : a < c := lt_of_le_of_ne hac hne
    nlinarith
  · have hlt : d < b := lt_of_le_of_ne hdb (Ne.symm hne)
    nlinarith

private lemma quarterCircleHeight_lt_of_nested {a b c d x : ℝ}
    (hac : a ≤ c) (hdb : d ≤ b) (hne : a ≠ c ∨ b ≠ d) (hcx : c < x) (hxd : x < d) :
    quarterCircleHeight c d x < quarterCircleHeight a b x := by
  set h₁ := quarterCircleHeight c d x
  set h₂ := quarterCircleHeight a b x
  have h1pos : 0 < h₁ := quarterCircleHeight_pos hcx hxd
  have h2pos : 0 < h₂ := quarterCircleHeight_pos (by linarith) (by linarith)
  have hq₁ := quarterCircleHeight_eq_quad hcx.le hxd.le
  have hq₂ := quarterCircleHeight_eq_quad (a := a) (b := b) (x := x) (by linarith) (by linarith)
  have hltL : h₁ < x - c := quarterCircleHeight_lt_sub_left hcx hxd
  have hltR : h₁ < d - x := quarterCircleHeight_lt_sub_right hcx hxd
  have hdiff_neg : h₁ ^ 2 + (b - a) * h₁ - (x - a) * (b - x) < 0 := by
    have hid : h₁ ^ 2 + (b - a) * h₁ - (x - a) * (b - x) =
        (c - a) * (h₁ - (d - x)) + (b - d) * (h₁ - (x - c)) - (c - a) * (b - d) := by
      linarith [hq₁, show (x - a) * (b - x) - (x - c) * (d - x) =
        (c - a) * (d - x) + (b - d) * (x - c) + (c - a) * (b - d) by ring]
    rw [hid]
    rcases hne with hne | hne
    · have hca : 0 < c - a := sub_pos.mpr (lt_of_le_of_ne hac hne)
      nlinarith
    · have hbd : 0 < b - d := sub_pos.mpr (lt_of_le_of_ne hdb (Ne.symm hne))
      nlinarith
  have hfac : (h₁ - h₂) * (h₁ + h₂ + (b - a)) < 0 := by nlinarith
  have hsum_pos : 0 < h₁ + h₂ + (b - a) := by linarith
  nlinarith

private lemma chord_endpoints_ne {V : Type*} (σ : V → ℝ) (hσ : Function.Injective σ)
    {u v u' v' : V} (hne : s(u, v) ≠ s(u', v')) :
    chordLo σ s(u, v) ≠ chordLo σ s(u', v') ∨ chordHi σ s(u, v) ≠ chordHi σ s(u', v') := by
  by_contra h
  push Not at h
  rcases h with ⟨hac, hbd⟩
  simp only [chordLo_mk, chordHi_mk] at hac hbd
  apply hne
  rcases le_total (σ u) (σ v) with h1 | h1 <;> rcases le_total (σ u') (σ v') with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2] at hac
    rw [max_eq_right h1, max_eq_right h2] at hbd
    rw [hσ hac, hσ hbd]
  · rw [min_eq_left h1, min_eq_right h2] at hac
    rw [max_eq_right h1, max_eq_left h2] at hbd
    rw [hσ hac, hσ hbd, Sym2.eq_swap]
  · rw [min_eq_right h1, min_eq_left h2] at hac
    rw [max_eq_left h1, max_eq_right h2] at hbd
    rw [hσ hac, hσ hbd, Sym2.eq_swap]
  · rw [min_eq_right h1, min_eq_right h2] at hac
    rw [max_eq_left h1, max_eq_left h2] at hbd
    rw [hσ hac, hσ hbd]

/-- Geometric characterization of semicircular arc crossings (Lemma 3 for semicircles):
two distinct open semicircular arcs on the same side of `y = y₀` are disjoint if and only if
their endpoints do not interleave (`¬ IsChordCrossing`). -/
theorem openSemicircleArc_disjoint_iff_not_isChordCrossing {V : Type*} (σ : V → ℝ)
    (hσ : Function.Injective σ) {u v u' v' : V} (huv : u ≠ v) (huv' : u' ≠ v')
    (hne : s(u, v) ≠ s(u', v')) (y₀ : ℝ) (side : ArcSide) :
    Disjoint (openSemicircleArc (chordLo σ s(u, v)) (chordHi σ s(u, v)) y₀ side)
      (openSemicircleArc (chordLo σ s(u', v')) (chordHi σ s(u', v')) y₀ side) ↔
    ¬ IsChordCrossing σ s(u, v) s(u', v') := by
  set a := chordLo σ s(u, v)
  set b := chordHi σ s(u, v)
  set c := chordLo σ s(u', v')
  set d := chordHi σ s(u', v')
  have hab : a < b := by simp only [a, b, chordLo_mk, chordHi_mk]; exact min_lt_max.mpr (hσ.ne huv)
  have hcd : c < d := by simp only [c, d, chordLo_mk, chordHi_mk]; exact min_lt_max.mpr (hσ.ne huv')
  have habcd_ne : a ≠ c ∨ b ≠ d := chord_endpoints_ne σ hσ hne
  rw [isChordCrossing_iff]
  change Disjoint (openSemicircleArc a b y₀ side) (openSemicircleArc c d y₀ side) ↔
    ¬ ((a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b))
  constructor
  · intro hdisj hcross
    rcases hcross with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · obtain ⟨p, hp₁, hp₂⟩ := exists_inter_properArcCurves_of_interleave
        (isProperArcCurve_semicircle a b y₀ side) (isProperArcCurve_semicircle c d y₀ side)
        h1 h2 h3
      exact Set.disjoint_left.mp hdisj hp₁ hp₂
    · obtain ⟨p, hp₂, hp₁⟩ := exists_inter_properArcCurves_of_interleave
        (isProperArcCurve_semicircle c d y₀ side) (isProperArcCurve_semicircle a b y₀ side)
        h1 h2 h3
      exact Set.disjoint_left.mp hdisj hp₁ hp₂
  · intro hnot
    rcases interval_trichotomy habcd_ne with hcross | hsep | hnest
    · exact (hnot hcross).elim
    · rw [Set.disjoint_left]
      rintro p ⟨ha, hb, _⟩ ⟨hc, hd, _⟩
      rcases hsep with hbc | hda <;> linarith
    · rw [Set.disjoint_left]
      rintro p ⟨ha, hb, hy₁⟩ ⟨hc, hd, hy₂⟩
      have hsame : semicircleHeight c d p.1 = semicircleHeight a b p.1 := by
        have hmul :
            side.sign * semicircleHeight a b p.1 = side.sign * semicircleHeight c d p.1 := by
          linarith
        exact (mul_left_cancel₀ side.sign_ne_zero hmul).symm
      rcases hnest with ⟨hac, hdb⟩ | ⟨hca, hbd⟩
      · exact (semicircleHeight_lt_of_nested hac hdb habcd_ne hc hd).ne hsame
      · exact (semicircleHeight_lt_of_nested hca hbd
          (habcd_ne.imp Ne.symm Ne.symm) ha hb).ne hsame.symm

/-- Geometric characterization of quarter-circle arc crossings (Lemma 3 for quarter-circles):
two distinct open quarter-circle arcs on the same side of `y = y₀` are disjoint if and only if
their endpoints do not interleave (`¬ IsChordCrossing`). -/
theorem openQuarterCircleArc_disjoint_iff_not_isChordCrossing {V : Type*} (σ : V → ℝ)
    (hσ : Function.Injective σ) {u v u' v' : V} (huv : u ≠ v) (huv' : u' ≠ v')
    (hne : s(u, v) ≠ s(u', v')) (y₀ : ℝ) (side : ArcSide) :
    Disjoint (openQuarterCircleArc (chordLo σ s(u, v)) (chordHi σ s(u, v)) y₀ side)
      (openQuarterCircleArc (chordLo σ s(u', v')) (chordHi σ s(u', v')) y₀ side) ↔
    ¬ IsChordCrossing σ s(u, v) s(u', v') := by
  set a := chordLo σ s(u, v)
  set b := chordHi σ s(u, v)
  set c := chordLo σ s(u', v')
  set d := chordHi σ s(u', v')
  have hab : a < b := by simp only [a, b, chordLo_mk, chordHi_mk]; exact min_lt_max.mpr (hσ.ne huv)
  have hcd : c < d := by simp only [c, d, chordLo_mk, chordHi_mk]; exact min_lt_max.mpr (hσ.ne huv')
  have habcd_ne : a ≠ c ∨ b ≠ d := chord_endpoints_ne σ hσ hne
  rw [isChordCrossing_iff]
  change Disjoint (openQuarterCircleArc a b y₀ side) (openQuarterCircleArc c d y₀ side) ↔
    ¬ ((a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b))
  constructor
  · intro hdisj hcross
    rcases hcross with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · obtain ⟨p, hp₁, hp₂⟩ := exists_inter_properArcCurves_of_interleave
        (isProperArcCurve_quarterCircle hab.le y₀ side)
        (isProperArcCurve_quarterCircle hcd.le y₀ side) h1 h2 h3
      exact Set.disjoint_left.mp hdisj hp₁ hp₂
    · obtain ⟨p, hp₂, hp₁⟩ := exists_inter_properArcCurves_of_interleave
        (isProperArcCurve_quarterCircle hcd.le y₀ side)
        (isProperArcCurve_quarterCircle hab.le y₀ side) h1 h2 h3
      exact Set.disjoint_left.mp hdisj hp₁ hp₂
  · intro hnot
    rcases interval_trichotomy habcd_ne with hcross | hsep | hnest
    · exact (hnot hcross).elim
    · rw [Set.disjoint_left]
      rintro p ⟨ha, hb, _⟩ ⟨hc, hd, _⟩
      rcases hsep with hbc | hda <;> linarith
    · rw [Set.disjoint_left]
      rintro p ⟨ha, hb, hy₁⟩ ⟨hc, hd, hy₂⟩
      have hsame : quarterCircleHeight c d p.1 = quarterCircleHeight a b p.1 := by
        have hmul : side.sign * quarterCircleHeight a b p.1 =
            side.sign * quarterCircleHeight c d p.1 := by
          linarith
        exact (mul_left_cancel₀ side.sign_ne_zero hmul).symm
      rcases hnest with ⟨hac, hdb⟩ | ⟨hca, hbd⟩
      · exact (quarterCircleHeight_lt_of_nested hac hdb habcd_ne hc hd).ne hsame
      · exact (quarterCircleHeight_lt_of_nested hca hbd
          (habcd_ne.imp Ne.symm Ne.symm) ha hb).ne hsame.symm

/-- **Lemma 3 (Agrawal et al.)** (`\label{lemma:cross}`, `main.tex:402-404`):
In an arc diagram with injective vertex placement `σ : V → ℝ`, two distinct edges `s(u, v)` and
`s(u', v')` can be drawn as continuous `x`-monotone proper arcs on the same side `side` of the
horizontal line without interior crossings if and only if they do not cross with respect to `σ`
(`¬ IsChordCrossing σ s(u, v) s(u', v')`). -/
theorem lemma_arc_cross_iff {V : Type*} (σ : V → ℝ) (hσ : Function.Injective σ)
    {u v u' v' : V} (huv : u ≠ v) (huv' : u' ≠ v') (hne : s(u, v) ≠ s(u', v'))
    (side : ArcSide) :
    (∃ f g : ℝ → ℝ,
      IsProperArcCurve (chordLo σ s(u, v)) (chordHi σ s(u, v)) 0 side f ∧
      IsProperArcCurve (chordLo σ s(u', v')) (chordHi σ s(u', v')) 0 side g ∧
      Disjoint (properArcGraph (chordLo σ s(u, v)) (chordHi σ s(u, v)) f)
        (properArcGraph (chordLo σ s(u', v')) (chordHi σ s(u', v')) g)) ↔
    ¬ IsChordCrossing σ s(u, v) s(u', v') := by
  constructor
  · rintro ⟨f, g, hf, hg, hdisj⟩ hcross
    rw [isChordCrossing_iff] at hcross
    rcases hcross with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · obtain ⟨p, hp₁, hp₂⟩ := exists_inter_properArcCurves_of_interleave hf hg h1 h2 h3
      exact Set.disjoint_left.mp hdisj hp₁ hp₂
    · obtain ⟨p, hp₂, hp₁⟩ := exists_inter_properArcCurves_of_interleave hg hf h1 h2 h3
      exact Set.disjoint_left.mp hdisj hp₁ hp₂
  · intro hnot
    refine ⟨fun x ↦ 0 + side.sign * semicircleHeight (chordLo σ s(u, v)) (chordHi σ s(u, v)) x,
      fun x ↦ 0 + side.sign * semicircleHeight (chordLo σ s(u', v')) (chordHi σ s(u', v')) x,
      isProperArcCurve_semicircle _ _ 0 side, isProperArcCurve_semicircle _ _ 0 side, ?_⟩
    exact (openSemicircleArc_disjoint_iff_not_isChordCrossing σ hσ huv huv' hne 0 side).mpr hnot

/-! ### Lemma 4: Interlayer crossings (`\label{lemma:inter}`, `main.tex:465-470`) -/

/-- **Lemma 4 (Interlayer crossings)** (`\label{lemma:inter}`, `main.tex:465-470`):
Two distinct straight-line interlayer edges `(u, v)` and `(u', v')` joining top layer height `yTop`
to bottom layer height `yBot` (`yBot < yTop`) do not cross in their open interiors if and only if
`(τ u - τ u') * (τ v - τ v') ≥ 0`. -/
theorem lemma_interlayer_cross_iff {V : Type*} (τ : V → ℝ) {yTop yBot : ℝ} (hy : yBot < yTop)
    {u v u' v' : V} (hne : τ u ≠ τ u' ∨ τ v ≠ τ v') :
    Disjoint (openSegment2D (τ u, yTop) (τ v, yBot))
      (openSegment2D (τ u', yTop) (τ v', yBot)) ↔
    0 ≤ (τ u - τ u') * (τ v - τ v') := by
  constructor
  · intro hdisj
    by_contra hneg
    push Not at hneg
    have hdiff_ne : (τ u - τ u') - (τ v - τ v') ≠ 0 := by
      intro h0
      have heq : τ u - τ u' = τ v - τ v' := sub_eq_zero.mp h0
      rw [heq] at hneg
      nlinarith [sq_nonneg (τ v - τ v')]
    let t : ℝ := (τ u - τ u') / ((τ u - τ u') - (τ v - τ v'))
    have ht0 : 0 < t := by
      dsimp only [t]
      rcases lt_or_gt_of_ne (by intro h0; rw [h0, zero_mul] at hneg; linarith :
          τ u - τ u' ≠ 0) with hpos | hpos
      · have hv : 0 < τ v - τ v' := by nlinarith
        exact div_pos_of_neg_of_neg hpos (by linarith)
      · have hv : τ v - τ v' < 0 := by nlinarith
        exact div_pos hpos (by linarith)
    have ht1 : t < 1 := by
      dsimp only [t]
      rcases lt_or_gt_of_ne (by intro h0; rw [h0, zero_mul] at hneg; linarith :
          τ u - τ u' ≠ 0) with hpos | hpos
      · have hv : 0 < τ v - τ v' := by nlinarith
        rw [div_lt_one_of_neg (by linarith)]
        linarith
      · have hv : τ v - τ v' < 0 := by nlinarith
        rw [div_lt_one (by linarith)]
        linarith
    have hx : (1 - t) * τ u + t * τ v = (1 - t) * τ u' + t * τ v' := by
      dsimp only [t]
      field_simp [hdiff_ne]
      ring
    let p : ℝ × ℝ := ((1 - t) * τ u + t * τ v, (1 - t) * yTop + t * yBot)
    have hp₁ : p ∈ openSegment2D (τ u, yTop) (τ v, yBot) := ⟨t, ht0, ht1, rfl, rfl⟩
    have hp₂ : p ∈ openSegment2D (τ u', yTop) (τ v', yBot) := ⟨t, ht0, ht1, hx, rfl⟩
    exact Set.disjoint_left.mp hdisj hp₁ hp₂
  · intro hnn
    rw [Set.disjoint_left]
    rintro p ⟨t₁, ht₁0, ht₁1, hx₁, hy₁⟩ ⟨t₂, ht₂0, ht₂1, hx₂, hy₂⟩
    have ht_eq : t₁ = t₂ := by
      have : (t₁ - t₂) * (yTop - yBot) = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_right (sub_pos.mpr hy).ne'
      linarith
    subst ht_eq
    have hcomb : (1 - t₁) * (τ u - τ u') + t₁ * (τ v - τ v') = 0 := by linarith
    rcases hne with hu | hv
    · have h1 : τ u - τ u' ≠ 0 := sub_ne_zero.mpr hu
      rcases lt_or_gt_of_ne h1 with hneg | hpos
      · have hvle : τ v - τ v' ≤ 0 := by nlinarith
        nlinarith
      · have hvge : 0 ≤ τ v - τ v' := by nlinarith
        nlinarith
    · have h1 : τ v - τ v' ≠ 0 := sub_ne_zero.mpr hv
      rcases lt_or_gt_of_ne h1 with hneg | hpos
      · have hule : τ u - τ u' ≤ 0 := by nlinarith
        nlinarith
      · have huge : 0 ≤ τ u - τ u' := by nlinarith
        nlinarith

/-! ### Lemma 5: Mixed crossings (`\label{lemma:mixed}`, `main.tex:472-474`) -/

/-- **Lemma 5 (Mixed crossings, arc above lower layer)** (`\label{lemma:mixed}`,
`main.tex:472-474`): an interlayer segment from `(xTop, yTop)` to `(xBot, yBot)` satisfying
Constraint 2 (`|xTop - xBot| ≤ yTop - yBot`) and an upper quarter-circle arc on `[a, b]` at
height `yBot` with `yTop - yBot > (√2 - 1) / 2 * (b - a)` are disjoint in their open interiors
if and only if `xBot` does not lie in the open interval `(a, b)`. -/
theorem lemma_mixed_aboveBot_cross_iff {xTop xBot yTop yBot a b : ℝ}
    (hy : yBot < yTop) (hab : a < b)
    (hangle : |xTop - xBot| ≤ yTop - yBot)
    (hclear : (Real.sqrt 2 - 1) / 2 * (b - a) < yTop - yBot) :
    Disjoint (openSegment2D (xTop, yTop) (xBot, yBot))
      (openQuarterCircleArc a b yBot .above) ↔
    ¬ (a < xBot ∧ xBot < b) := by
  constructor
  · intro hdisj ⟨hax, hxb⟩
    let P : ℝ → ℝ := fun s ↦
      let x := xBot + s * (xTop - xBot)
      let dy := s * (yTop - yBot)
      (x - a) * (x - b) + dy ^ 2 + (b - a) * dy
    have hP_cont : ContinuousOn P (Set.Icc 0 1) := by
      unfold P; fun_prop
    have hP0 : P 0 < 0 := by
      dsimp only [P]
      have : (xBot - a) * (xBot - b) < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr hax)
        (sub_neg.mpr hxb)
      linarith
    have hP1 : 0 < P 1 := by
      dsimp only [P]
      have hsq_pos : 0 < (yTop - yBot + (b - a) / 2) ^ 2 - (b - a) ^ 2 / 2 := by
        have h1 : Real.sqrt 2 / 2 * (b - a) < yTop - yBot + (b - a) / 2 := by linarith
        have h0 : 0 ≤ Real.sqrt 2 / 2 * (b - a) := by positivity
        have hsq : (Real.sqrt 2 / 2 * (b - a)) ^ 2 = (b - a) ^ 2 / 2 := by
          rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
          ring
        nlinarith
      have hid : (xTop - a) * (xTop - b) + (yTop - yBot) ^ 2 + (b - a) * (yTop - yBot) =
          (xTop - (a + b) / 2) ^ 2 + ((yTop - yBot + (b - a) / 2) ^ 2 - (b - a) ^ 2 / 2) := by
        ring
      have h1' : (xBot + 1 * (xTop - xBot) - a) * (xBot + 1 * (xTop - xBot) - b) +
          (1 * (yTop - yBot)) ^ 2 + (b - a) * (1 * (yTop - yBot)) =
          (xTop - a) * (xTop - b) + (yTop - yBot) ^ 2 + (b - a) * (yTop - yBot) := by ring
      rw [h1', hid]
      nlinarith [sq_nonneg (xTop - (a + b) / 2)]
    obtain ⟨s, hsIcc, hPs⟩ := intermediate_value_Icc zero_le_one hP_cont ⟨hP0.le, hP1.le⟩
    have hs0 : 0 < s := by
      rcases eq_or_lt_of_le hsIcc.1 with rfl | hlt
      · linarith
      · exact hlt
    have hs1 : s < 1 := by
      rcases eq_or_lt_of_le hsIcc.2 with rfl | hlt
      · linarith
      · exact hlt
    set x := xBot + s * (xTop - xBot)
    set dy := s * (yTop - yBot)
    have hdy_pos : 0 < dy := mul_pos hs0 (sub_pos.mpr hy)
    have hprod_neg : (x - a) * (x - b) < 0 := by
      dsimp only [P] at hPs
      change (x - a) * (x - b) + dy ^ 2 + (b - a) * dy = 0 at hPs
      nlinarith
    have hx_bounds : a < x ∧ x < b := by
      by_cases hxa : a < x
      · exact ⟨hxa, by nlinarith⟩
      · have : x - a ≤ 0 := by linarith
        have : x - b < 0 := by linarith
        nlinarith
    have hdy_eq : dy = quarterCircleHeight a b x := by
      have hq := quarterCircleHeight_eq_quad hx_bounds.1.le hx_bounds.2.le
      have hqpos := quarterCircleHeight_pos hx_bounds.1 hx_bounds.2
      dsimp only [P] at hPs
      change (x - a) * (x - b) + dy ^ 2 + (b - a) * dy = 0 at hPs
      have hsame : dy ^ 2 + (b - a) * dy =
          quarterCircleHeight a b x ^ 2 + (b - a) * quarterCircleHeight a b x := by
        linarith
      have hfac : (dy - quarterCircleHeight a b x) *
          (dy + quarterCircleHeight a b x + (b - a)) = 0 := by linarith
      have hsum : 0 < dy + quarterCircleHeight a b x + (b - a) := by linarith
      linarith [(mul_eq_zero.mp hfac).resolve_right hsum.ne']
    let p : ℝ × ℝ := (x, yBot + dy)
    have hp₁ : p ∈ openSegment2D (xTop, yTop) (xBot, yBot) := by
      refine ⟨1 - s, by linarith, by linarith, ?_, ?_⟩
      · change x = (1 - (1 - s)) * xTop + (1 - s) * xBot
        dsimp only [x]; ring
      · change yBot + dy = (1 - (1 - s)) * yTop + (1 - s) * yBot
        dsimp only [dy]; ring
    have hp₂ : p ∈ openQuarterCircleArc a b yBot .above := by
      refine ⟨hx_bounds.1, hx_bounds.2, ?_⟩
      change yBot + dy = yBot + 1 * quarterCircleHeight a b x
      rw [one_mul, hdy_eq]
    exact Set.disjoint_left.mp hdisj hp₁ hp₂
  · intro hnot
    rw [Set.disjoint_left]
    rintro p ⟨t, ht0, ht1, hx, hy_eq⟩ ⟨hpa, hpb, hpy⟩
    simp only [ArcSide.sign_above, one_mul] at hpy
    have hs_pos : 0 < 1 - t := by linarith
    have hdy : p.2 - yBot = (1 - t) * (yTop - yBot) := by linarith
    have hdx_abs : |p.1 - xBot| ≤ p.2 - yBot := by
      have hdx : p.1 - xBot = (1 - t) * (xTop - xBot) := by linarith
      rw [hdx, abs_mul, abs_of_pos hs_pos, hdy]
      exact mul_le_mul_of_nonneg_left hangle hs_pos.le
    rw [abs_le] at hdx_abs
    have hqL := quarterCircleHeight_lt_sub_left hpa hpb
    have hqR := quarterCircleHeight_lt_sub_right hpa hpb
    have hcases : xBot ≤ a ∨ b ≤ xBot := by
      by_contra h
      push Not at h
      exact hnot h
    rcases hcases with hle | hge <;> linarith

/-- **Lemma 5 (Mixed crossings, arc below upper layer)** (`\label{lemma:mixed}`,
`main.tex:472-474`): an interlayer segment from `(xTop, yTop)` to `(xBot, yBot)` satisfying
Constraint 2 (`|xTop - xBot| ≤ yTop - yBot`) and a lower quarter-circle arc on `[a, b]` below
height `yTop` with `yTop - yBot > (√2 - 1) / 2 * (b - a)` are disjoint in their open interiors
if and only if `xTop` does not lie in the open interval `(a, b)`. -/
theorem lemma_mixed_belowTop_cross_iff {xTop xBot yTop yBot a b : ℝ}
    (hy : yBot < yTop) (hab : a < b)
    (hangle : |xTop - xBot| ≤ yTop - yBot)
    (hclear : (Real.sqrt 2 - 1) / 2 * (b - a) < yTop - yBot) :
    Disjoint (openSegment2D (xTop, yTop) (xBot, yBot))
      (openQuarterCircleArc a b yTop .below) ↔
    ¬ (a < xTop ∧ xTop < b) := by
  have hrefl : Disjoint (openSegment2D (xTop, yTop) (xBot, yBot))
      (openQuarterCircleArc a b yTop .below) ↔
      Disjoint (openSegment2D (xBot, -yBot) (xTop, -yTop))
        (openQuarterCircleArc a b (-yTop) .above) := by
    constructor <;> intro hdisj <;> rw [Set.disjoint_left] at hdisj ⊢
    · rintro ⟨x, y⟩ ⟨t, ht0, ht1, hx, hy'⟩ ⟨ha, hb, hpy⟩
      apply hdisj (a := (x, -y))
      · refine ⟨1 - t, by linarith, by linarith, ?_, ?_⟩
        · dsimp only; linarith
        · dsimp only; linarith
      · refine ⟨ha, hb, ?_⟩
        simp only [ArcSide.sign_above, one_mul] at hpy
        simp only [ArcSide.sign_below, neg_mul, one_mul]
        linarith
    · rintro ⟨x, y⟩ ⟨t, ht0, ht1, hx, hy'⟩ ⟨ha, hb, hpy⟩
      apply hdisj (a := (x, -y))
      · refine ⟨1 - t, by linarith, by linarith, ?_, ?_⟩
        · dsimp only; linarith
        · dsimp only; linarith
      · refine ⟨ha, hb, ?_⟩
        simp only [ArcSide.sign_below, neg_mul, one_mul] at hpy
        simp only [ArcSide.sign_above, one_mul]
        linarith
  rw [hrefl]
  have hangle' : |xBot - xTop| ≤ -yBot - -yTop := by
    rw [abs_sub_comm]; linarith
  exact lemma_mixed_aboveBot_cross_iff (by linarith) hab hangle' (by linarith)

end Papers.arxiv_2607_06968
