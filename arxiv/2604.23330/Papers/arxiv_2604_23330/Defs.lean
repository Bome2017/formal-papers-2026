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

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Preliminaries for Double-Wedge Arrangements

This module formalizes Section 1 and Section 2 (`sec:preliminaries`) of
Bertschinger–Förster–Klute–Parada–Schnider–Vogtenhuber (`arXiv:2604.23330`),
*Bowties and Hourglasses: Intersections of Double-Wedges (or Stabbing and Avoiding Line Segments)*.

## Main definitions

* `Pt`, `mkPt`: points in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`.
* `Line2D`, `NonVerticalLine`: affine lines in the plane.
* `WedgeKind`, `DoubleWedge`: closed and open double-wedges (bowties and hourglasses) defined as
  the closure of the symmetric difference of two half-planes bounded by non-parallel lines.
* `DoubleWedge.origin`, `DoubleWedge.upperTrace`, `DoubleWedge.lowerTrace`,
  `DoubleWedge.CoversSlope`: origin, upper/lower traces, and slope coverage.
* `Segment2D`, `AntiSegment2D`, `GeoObj`: line segments and anti-segments in the plane.
* `dualLine`, `dualPoint`, `Segment2D.dualBowtie`, `Segment2D.dualHourglass`: projective duality
  `T : (p_x, p_y) ↦ (y = p_x * x - p_y)`.
* `DoubleWedgeIntersection`, `StabbingAvoidingSegments`, `GeomBase`, `ThreeSumInt`,
  `ThreeSumReal`: decision problems.

## Main results

* `DoubleWedge.mem_toSet_bowtie_iff`, `DoubleWedge.mem_toSet_hourglass_iff`: exact coordinate
  characterization of `closure (symmDiff h₁ h₂)`.
* `DoubleWedge.not_vertical_subset_bowtie`, `DoubleWedge.vertical_origin_subset_hourglass`:
  vertical-line characterization of bowties vs. hourglasses.
* `obs_intersectionCharacterization`, `obs_intersectionCharacterization_mixed`:
  Observation 2.1 (`obs:intersectionCharacterization`, `main.tex:172-178`).
* `Segment2D.mem_dualBowtie_iff_pierces`, `Segment2D.mem_dualHourglass_open_iff_avoids`:
  projective duality between double-wedges and stabbing/avoiding segments.
* `geomBase_iff_arith`: arithmetic characterization of `GeomBase`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_23330

/-! ### Planar points and lines -/

/-- A point in the Euclidean plane `ℝ²`. -/
abbrev Pt : Type := EuclideanSpace ℝ (Fin 2)

/-- Construct a planar point `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def mkPt (x y : ℝ) : Pt := WithLp.toLp 2 ![x, y]

@[simp] theorem mkPt_zero (x y : ℝ) : mkPt x y 0 = x := by simp [mkPt]

@[simp] theorem mkPt_one (x y : ℝ) : mkPt x y 1 = y := by simp [mkPt]

/-- Extensionality for planar points via their two coordinates. -/
theorem pt_ext {p q : Pt} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

@[simp] theorem mkPt_eta (p : Pt) : mkPt (p 0) (p 1) = p :=
  pt_ext (mkPt_zero _ _) (mkPt_one _ _)

theorem mkPt_inj {x₁ y₁ x₂ y₂ : ℝ} :
    mkPt x₁ y₁ = mkPt x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    have h0 := congrArg (fun p : Pt ↦ p 0) h
    have h1 := congrArg (fun p : Pt ↦ p 1) h
    simp only [mkPt_zero, mkPt_one] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩; rfl

@[simp] theorem mkPt_add (x₁ y₁ x₂ y₂ : ℝ) :
    mkPt x₁ y₁ + mkPt x₂ y₂ = mkPt (x₁ + x₂) (y₁ + y₂) :=
  pt_ext (by simp) (by simp)

@[simp] theorem mkPt_sub (x₁ y₁ x₂ y₂ : ℝ) :
    mkPt x₁ y₁ - mkPt x₂ y₂ = mkPt (x₁ - x₂) (y₁ - y₂) :=
  pt_ext (by simp) (by simp)

@[simp] theorem mkPt_smul (t x y : ℝ) :
    t • mkPt x y = mkPt (t * x) (t * y) :=
  pt_ext (by simp) (by simp)

@[simp] theorem mkPt_neg (x y : ℝ) : -mkPt x y = mkPt (-x) (-y) :=
  pt_ext (by simp) (by simp)

@[fun_prop] theorem continuous_mkPt : Continuous (fun p : ℝ × ℝ ↦ mkPt p.1 p.2) := by
  have h : (fun p : ℝ × ℝ ↦ mkPt p.1 p.2) =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘ fun p : ℝ × ℝ ↦ ![p.1, p.2] := rfl
  rw [h]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · simpa using continuous_fst
  · simpa using continuous_snd

theorem norm_sq_pt (p : Pt) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

theorem dist_mkPt_le (x₁ y₁ x₂ y₂ : ℝ) :
    dist (mkPt x₁ y₁) (mkPt x₂ y₂) ≤ |x₁ - x₂| + |y₁ - y₂| := by
  rw [dist_eq_norm, mkPt_sub]
  have hsq : ‖mkPt (x₁ - x₂) (y₁ - y₂)‖ ^ 2 ≤
      (|x₁ - x₂| + |y₁ - y₂|) ^ 2 := by
    rw [norm_sq_pt, mkPt_zero, mkPt_one]
    have h1 := abs_nonneg (x₁ - x₂)
    have h2 := abs_nonneg (y₁ - y₂)
    nlinarith [sq_abs (x₁ - x₂), sq_abs (y₁ - y₂)]
  exact le_of_sq_le_sq hsq (by positivity)

/-- A general straight line `{p | a * p 0 + b * p 1 = c}` in `ℝ²` with `(a, b) ≠ (0, 0)`. -/
@[ext]
structure Line2D where
  /-- Coefficient of `x`. -/
  a : ℝ
  /-- Coefficient of `y`. -/
  b : ℝ
  /-- Constant right-hand side. -/
  c : ℝ
  /-- Non-degeneracy: not both normal coordinates vanish. -/
  nondegenerate : a ≠ 0 ∨ b ≠ 0

namespace Line2D

/-- Signed affine evaluation `a * x + b * y - c` of a line at a point. -/
@[expose] def eval (ℓ : Line2D) (p : Pt) : ℝ := ℓ.a * p 0 + ℓ.b * p 1 - ℓ.c

theorem eval_coords (ℓ : Line2D) (p : Pt) : ℓ.eval p = ℓ.a * p 0 + ℓ.b * p 1 - ℓ.c := rfl

@[simp] theorem eval_mk (a b c : ℝ) (h : a ≠ 0 ∨ b ≠ 0) (p : Pt) :
    (Line2D.mk a b c h).eval p = a * p 0 + b * p 1 - c := rfl

@[simp] theorem eval_mkPt (ℓ : Line2D) (x y : ℝ) :
    ℓ.eval (mkPt x y) = ℓ.a * x + ℓ.b * y - ℓ.c := by simp [eval]

/-- Point set of a line in `ℝ²`. -/
def toSet (ℓ : Line2D) : Set Pt := {p | ℓ.a * p 0 + ℓ.b * p 1 = ℓ.c}

theorem mem_toSet_iff (ℓ : Line2D) (p : Pt) :
    p ∈ ℓ.toSet ↔ ℓ.a * p 0 + ℓ.b * p 1 = ℓ.c := Iff.rfl

theorem mem_toSet_iff_eval (ℓ : Line2D) (p : Pt) : p ∈ ℓ.toSet ↔ ℓ.eval p = 0 := by
  simp only [toSet, eval, Set.mem_ofPred_eq, sub_eq_zero]

/-- A line is vertical if its `y`-coefficient vanishes. -/
@[expose] def IsVertical (ℓ : Line2D) : Prop := ℓ.b = 0

/-- A line is horizontal if its `x`-coefficient vanishes. -/
@[expose] def IsHorizontal (ℓ : Line2D) : Prop := ℓ.a = 0

/-- The vertical line `x = x₀`. -/
@[expose] def vertical (x₀ : ℝ) : Line2D where
  a := 1
  b := 0
  c := x₀
  nondegenerate := Or.inl one_ne_zero

@[simp] theorem vertical_a (x₀ : ℝ) : (vertical x₀).a = 1 := rfl
@[simp] theorem vertical_b (x₀ : ℝ) : (vertical x₀).b = 0 := rfl
@[simp] theorem vertical_c (x₀ : ℝ) : (vertical x₀).c = x₀ := rfl
@[simp] theorem eval_vertical (x₀ : ℝ) (p : Pt) : (vertical x₀).eval p = p 0 - x₀ := by
  simp [eval, vertical]

/-- The horizontal line `y = y₀`. -/
@[expose] def horizontal (y₀ : ℝ) : Line2D where
  a := 0
  b := 1
  c := y₀
  nondegenerate := Or.inr one_ne_zero

@[simp] theorem horizontal_a (y₀ : ℝ) : (horizontal y₀).a = 0 := rfl
@[simp] theorem horizontal_b (y₀ : ℝ) : (horizontal y₀).b = 1 := rfl
@[simp] theorem horizontal_c (y₀ : ℝ) : (horizontal y₀).c = y₀ := rfl
@[simp] theorem eval_horizontal (y₀ : ℝ) (p : Pt) : (horizontal y₀).eval p = p 1 - y₀ := by
  simp [eval, horizontal]

theorem mem_vertical_iff (x₀ : ℝ) (p : Pt) : p ∈ (vertical x₀).toSet ↔ p 0 = x₀ := by
  simp [vertical, toSet]

theorem mem_horizontal_iff (y₀ : ℝ) (p : Pt) :
    p ∈ (horizontal y₀).toSet ↔ p 1 = y₀ := by
  simp [horizontal, toSet]

/-- The unique straight line passing through two distinct points `u` and `v`. -/
@[expose] def ofPoints (u v : Pt) (h : u ≠ v) : Line2D where
  a := -(v 1 - u 1)
  b := v 0 - u 0
  c := -(v 1 - u 1) * u 0 + (v 0 - u 0) * u 1
  nondegenerate := by
    by_contra hcon
    push Not at hcon
    exact h (pt_ext (by linarith) (by linarith))

theorem left_mem_ofPoints {u v : Pt} (h : u ≠ v) : u ∈ (ofPoints u v h).toSet := by
  simp [ofPoints, toSet]

theorem right_mem_ofPoints {u v : Pt} (h : u ≠ v) : v ∈ (ofPoints u v h).toSet := by
  simp only [ofPoints, toSet, Set.mem_ofPred_eq]
  ring

theorem eval_affine_comb (ℓ : Line2D) (u v : Pt) (t : ℝ) :
    ℓ.eval ((1 - t) • u + t • v) = (1 - t) * ℓ.eval u + t * ℓ.eval v := by
  simp only [eval, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem eval_ofPoints (u v : Pt) (h : u ≠ v) (p : Pt) :
    (ofPoints u v h).eval p = (v 0 - u 0) * (p 1 - u 1) - (v 1 - u 1) * (p 0 - u 0) := by
  simp only [ofPoints, eval]
  ring

@[simp] theorem ofPoints_a (u v : Pt) (h : u ≠ v) :
    (ofPoints u v h).a = -(v 1 - u 1) := rfl
@[simp] theorem ofPoints_b (u v : Pt) (h : u ≠ v) :
    (ofPoints u v h).b = v 0 - u 0 := rfl
@[simp] theorem ofPoints_c (u v : Pt) (h : u ≠ v) :
    (ofPoints u v h).c = -(v 1 - u 1) * u 0 + (v 0 - u 0) * u 1 := rfl

/-- A line `ℓ` pierces a set `S ⊆ ℝ²` if `ℓ ∩ S` is nonempty. -/
@[expose] def Pierces (ℓ : Line2D) (S : Set Pt) : Prop := (ℓ.toSet ∩ S).Nonempty

theorem pierces_iff_nonempty (ℓ : Line2D) (S : Set Pt) :
    ℓ.Pierces S ↔ (ℓ.toSet ∩ S).Nonempty := Iff.rfl

theorem pierces_iff (ℓ : Line2D) (S : Set Pt) :
    ℓ.Pierces S ↔ ∃ p ∈ S, p ∈ ℓ.toSet := by
  simp [Pierces, Set.Nonempty, and_comm]

private theorem div_nonneg_of_mul_nonneg {x y : ℝ} (h : 0 ≤ x * y) : 0 ≤ x / y := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · exact div_nonneg_of_nonpos (by nlinarith) hy.le
  · simp
  · exact div_nonneg (by nlinarith) hy.le

private theorem div_pos_of_mul_pos {x y : ℝ} (h : 0 < x * y) : 0 < x / y := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · exact div_pos_of_neg_of_neg (by nlinarith) hy
  · simp at h
  · exact div_pos (by nlinarith) hy

/-- A line pierces a closed segment iff its signed evaluations at the endpoints have opposite
signs or at least one vanishes. -/
theorem pierces_segment_iff (ℓ : Line2D) (u v : Pt) :
    ℓ.Pierces (segment ℝ u v) ↔ ℓ.eval u * ℓ.eval v ≤ 0 := by
  constructor
  · rintro ⟨p, hpℓ, hpseg⟩
    rw [segment_eq_image] at hpseg
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hpseg
    have hev : (1 - t) * ℓ.eval u + t * ℓ.eval v = 0 := by
      rw [← eval_affine_comb, ← mem_toSet_iff_eval]
      exact hpℓ
    by_cases h1 : 1 - t = 0
    · have ht : t = 1 := by linarith
      have hv : ℓ.eval v = 0 := by rw [ht] at hev; linarith
      rw [hv, mul_zero]
    · by_cases h2 : t = 0
      · have hu : ℓ.eval u = 0 := by rw [h2] at hev; linarith
        rw [hu, zero_mul]
      · have h1pos : 0 < 1 - t := lt_of_le_of_ne (by linarith) (Ne.symm h1)
        have h2pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h2)
        have hprod_pos : 0 < (1 - t) * t := mul_pos h1pos h2pos
        have hmul : (1 - t) * t * (ℓ.eval u * ℓ.eval v) = -((1 - t) * ℓ.eval u) ^ 2 := by
          have htv : t * ℓ.eval v = -((1 - t) * ℓ.eval u) := by linarith
          calc (1 - t) * t * (ℓ.eval u * ℓ.eval v)
              = ((1 - t) * ℓ.eval u) * (t * ℓ.eval v) := by ring
            _ = -((1 - t) * ℓ.eval u) ^ 2 := by rw [htv]; ring
        have hle : (1 - t) * t * (ℓ.eval u * ℓ.eval v) ≤ 0 := by
          rw [hmul]; exact neg_nonpos.mpr (sq_nonneg _)
        exact nonpos_of_mul_nonpos_right hle hprod_pos
  · intro hmul
    by_cases hu : ℓ.eval u = 0
    · exact ⟨u, (mem_toSet_iff_eval ℓ u).2 hu, left_mem_segment ℝ u v⟩
    · by_cases hv : ℓ.eval v = 0
      · exact ⟨v, (mem_toSet_iff_eval ℓ v).2 hv, right_mem_segment ℝ u v⟩
      · have hne : ℓ.eval u - ℓ.eval v ≠ 0 := by
          intro heq
          have : ℓ.eval u = ℓ.eval v := sub_eq_zero.mp heq
          rw [this] at hmul
          exact hv (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _)))
        let t : ℝ := ℓ.eval u / (ℓ.eval u - ℓ.eval v)
        have ht0 : 0 ≤ t :=
          div_nonneg_of_mul_nonneg (by nlinarith [sq_nonneg (ℓ.eval u)])
        have ht1 : t ≤ 1 := by
          have hsub : 1 - t = (-ℓ.eval v) / (ℓ.eval u - ℓ.eval v) := by
            dsimp [t]; field_simp [hne]; ring
          have : 0 ≤ 1 - t := by
            rw [hsub]
            exact div_nonneg_of_mul_nonneg (by nlinarith [sq_nonneg (ℓ.eval v)])
          linarith
        refine ⟨(1 - t) • u + t • v, ?_, ?_⟩
        · rw [mem_toSet_iff_eval, eval_affine_comb]
          dsimp [t]; field_simp [hne]; ring
        · rw [segment_eq_image]
          exact ⟨t, ⟨ht0, ht1⟩, rfl⟩

/-- A line pierces an open segment iff its signed evaluations at the endpoints have strictly
opposite signs or both vanish. -/
theorem pierces_openSegment_iff (ℓ : Line2D) (u v : Pt) :
    ℓ.Pierces (openSegment ℝ u v) ↔
      ℓ.eval u * ℓ.eval v < 0 ∨ (ℓ.eval u = 0 ∧ ℓ.eval v = 0) := by
  constructor
  · rintro ⟨p, hpℓ, hpseg⟩
    rw [openSegment_eq_image] at hpseg
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hpseg
    have hev : (1 - t) * ℓ.eval u + t * ℓ.eval v = 0 := by
      rw [← eval_affine_comb, ← mem_toSet_iff_eval]
      exact hpℓ
    by_cases hu : ℓ.eval u = 0
    · right
      refine ⟨hu, ?_⟩
      rw [hu, mul_zero, zero_add] at hev
      exact (mul_eq_zero.mp hev).resolve_left (ne_of_gt ht0)
    · left
      have h1pos : 0 < 1 - t := by linarith
      have hprod_pos : 0 < (1 - t) * t := mul_pos h1pos ht0
      have hmul : (1 - t) * t * (ℓ.eval u * ℓ.eval v) = -((1 - t) * ℓ.eval u) ^ 2 := by
        have htv : t * ℓ.eval v = -((1 - t) * ℓ.eval u) := by linarith
        calc (1 - t) * t * (ℓ.eval u * ℓ.eval v)
            = ((1 - t) * ℓ.eval u) * (t * ℓ.eval v) := by ring
          _ = -((1 - t) * ℓ.eval u) ^ 2 := by rw [htv]; ring
      have hsq : 0 < ((1 - t) * ℓ.eval u) ^ 2 :=
        sq_pos_of_ne_zero (mul_ne_zero (ne_of_gt h1pos) hu)
      have hlt : (1 - t) * t * (ℓ.eval u * ℓ.eval v) < 0 := by linarith
      exact neg_of_mul_neg_right hlt hprod_pos.le
  · rintro (hneg | ⟨hu, hv⟩)
    · have hne : ℓ.eval u - ℓ.eval v ≠ 0 := by
        intro heq
        have : ℓ.eval u = ℓ.eval v := sub_eq_zero.mp heq
        rw [this] at hneg
        nlinarith [sq_nonneg (ℓ.eval v)]
      let t : ℝ := ℓ.eval u / (ℓ.eval u - ℓ.eval v)
      have ht0 : 0 < t :=
        div_pos_of_mul_pos (by nlinarith [sq_nonneg (ℓ.eval u)])
      have ht1 : t < 1 := by
        have hsub : 1 - t = (-ℓ.eval v) / (ℓ.eval u - ℓ.eval v) := by
          dsimp [t]; field_simp [hne]; ring
        have : 0 < 1 - t := by
          rw [hsub]
          exact div_pos_of_mul_pos (by nlinarith [sq_nonneg (ℓ.eval v)])
        linarith
      refine ⟨(1 - t) • u + t • v, ?_, ?_⟩
      · rw [mem_toSet_iff_eval, eval_affine_comb]
        dsimp [t]; field_simp [hne]; ring
      · rw [openSegment_eq_image]
        exact ⟨t, ⟨ht0, ht1⟩, rfl⟩
    · refine ⟨(1 - (1 / 2 : ℝ)) • u + (1 / 2 : ℝ) • v, ?_, ?_⟩
      · rw [mem_toSet_iff_eval, eval_affine_comb, hu, hv]; ring
      · rw [openSegment_eq_image]
        exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩

end Line2D

/-- A non-vertical affine line `y = slope * x + intercept` in `ℝ²`. -/
@[ext]
structure NonVerticalLine where
  /-- Slope `a` in `y = a * x + b`. -/
  slope : ℝ
  /-- Vertical intercept `b` in `y = a * x + b`. -/
  intercept : ℝ

namespace NonVerticalLine

/-- Evaluate `y = a * x + b` at `x`. -/
@[expose] def eval (ℓ : NonVerticalLine) (x : ℝ) : ℝ := ℓ.slope * x + ℓ.intercept

/-- View a non-vertical line as a general `Line2D`. -/
@[expose] def toLine2D (ℓ : NonVerticalLine) : Line2D where
  a := ℓ.slope
  b := -1
  c := -ℓ.intercept
  nondegenerate := Or.inr (by norm_num)

theorem eval_coords (ℓ : NonVerticalLine) (x : ℝ) : ℓ.eval x = ℓ.slope * x + ℓ.intercept := rfl

@[simp] theorem eval_mk (a b x : ℝ) : (NonVerticalLine.mk a b).eval x = a * x + b := rfl
@[simp] theorem toLine2D_a (ℓ : NonVerticalLine) : ℓ.toLine2D.a = ℓ.slope := rfl
@[simp] theorem toLine2D_b (ℓ : NonVerticalLine) : ℓ.toLine2D.b = -1 := rfl
@[simp] theorem toLine2D_c (ℓ : NonVerticalLine) : ℓ.toLine2D.c = -ℓ.intercept := rfl
@[simp] theorem eval_toLine2D (ℓ : NonVerticalLine) (p : Pt) :
    ℓ.toLine2D.eval p = ℓ.slope * p 0 - p 1 + ℓ.intercept := by
  simp only [Line2D.eval, toLine2D]; ring

/-- Point set `{(x, y) | y = a * x + b}` of a non-vertical line. -/
def toSet (ℓ : NonVerticalLine) : Set Pt := {p | p 1 = ℓ.eval (p 0)}

theorem toLine2D_toSet (ℓ : NonVerticalLine) : ℓ.toLine2D.toSet = ℓ.toSet := by
  ext p
  simp only [Line2D.toSet, toLine2D, toSet, eval, Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

theorem mem_toSet_iff (ℓ : NonVerticalLine) (p : Pt) :
    p ∈ ℓ.toSet ↔ p 1 = ℓ.slope * p 0 + ℓ.intercept := Iff.rfl

/-- The closed upper half-plane `{p | a * p_x + b ≤ p_y}` bounded by `ℓ`. -/
def upperHalfPlane (ℓ : NonVerticalLine) : Set Pt := {p | ℓ.eval (p 0) ≤ p 1}

/-- The closed lower half-plane `{p | p_y ≤ a * p_x + b}` bounded by `ℓ`. -/
def lowerHalfPlane (ℓ : NonVerticalLine) : Set Pt := {p | p 1 ≤ ℓ.eval (p 0)}

theorem isClosed_upperHalfPlane (ℓ : NonVerticalLine) : IsClosed ℓ.upperHalfPlane := by
  refine isClosed_le ?_ (EuclideanSpace.proj (1 : Fin 2)).continuous
  exact (continuous_const.mul (EuclideanSpace.proj (0 : Fin 2)).continuous).add continuous_const

theorem isClosed_lowerHalfPlane (ℓ : NonVerticalLine) : IsClosed ℓ.lowerHalfPlane := by
  refine isClosed_le (EuclideanSpace.proj (1 : Fin 2)).continuous ?_
  exact (continuous_const.mul (EuclideanSpace.proj (0 : Fin 2)).continuous).add continuous_const

end NonVerticalLine

/-! ### Double-wedges, bowties, hourglasses, and traces -/

/-- A double-wedge is either a bowtie (no vertical line) or an hourglass (contains a vertical
line). -/
inductive WedgeKind
  | bowtie
  | hourglass
  deriving DecidableEq, Repr

/-- A double-wedge bounded by two non-parallel, non-vertical lines `line₁` and `line₂`. -/
@[ext]
structure DoubleWedge where
  /-- First bounding line. -/
  line₁ : NonVerticalLine
  /-- Second bounding line. -/
  line₂ : NonVerticalLine
  /-- The two bounding lines are non-parallel. -/
  hslope : line₁.slope ≠ line₂.slope
  /-- Whether this double-wedge is a bowtie or an hourglass. -/
  kind : WedgeKind

namespace DoubleWedge

/-- Swap bowtie and hourglass on the same pair of bounding lines. -/
@[expose] def flip (d : DoubleWedge) : DoubleWedge where
  line₁ := d.line₁
  line₂ := d.line₂
  hslope := d.hslope
  kind := match d.kind with | .bowtie => .hourglass | .hourglass => .bowtie

/-- The `x`-coordinate of the origin (intersection of the two bounding lines). -/
@[expose] def originX (d : DoubleWedge) : ℝ :=
  (d.line₂.intercept - d.line₁.intercept) / (d.line₁.slope - d.line₂.slope)

/-- The `y`-coordinate of the origin. -/
@[expose] def originY (d : DoubleWedge) : ℝ := d.line₁.eval d.originX

/-- The origin `o_d = ℓ₁ ∩ ℓ₂` of a double-wedge (`main.tex:131`). -/
@[expose] def origin (d : DoubleWedge) : Pt := mkPt d.originX d.originY

theorem origin_mem_line₁ (d : DoubleWedge) : d.origin ∈ d.line₁.toSet := by
  simp [origin, originY, NonVerticalLine.toSet]

theorem origin_mem_line₂ (d : DoubleWedge) : d.origin ∈ d.line₂.toSet := by
  simp only [origin, originY, originX, NonVerticalLine.toSet, NonVerticalLine.eval,
    Set.mem_ofPred_eq, mkPt_zero, mkPt_one]
  have hne : d.line₁.slope - d.line₂.slope ≠ 0 := sub_ne_zero.mpr d.hslope
  field_simp [hne]
  ring

theorem line₂_eval_originX (d : DoubleWedge) : d.line₂.eval d.originX = d.originY := by
  have h2 := d.origin_mem_line₂
  simp only [origin, NonVerticalLine.toSet, Set.mem_ofPred_eq, mkPt_zero, mkPt_one] at h2
  exact h2.symm

theorem eq_origin_of_mem_lines (d : DoubleWedge) {p : Pt}
    (h1 : p ∈ d.line₁.toSet) (h2 : p ∈ d.line₂.toSet) : p = d.origin := by
  have hne : d.line₁.slope - d.line₂.slope ≠ 0 := sub_ne_zero.mpr d.hslope
  rw [NonVerticalLine.mem_toSet_iff] at h1 h2
  have hx : p 0 = d.originX := by
    rw [originX, eq_div_iff hne]
    linarith
  apply pt_ext hx
  rw [h1, origin, mkPt_one, originY, NonVerticalLine.eval, hx]

/-- The line `ℓ` through `o_d` with average slope `(a₁ + a₂) / 2` (`main.tex:133`). -/
def midLine (d : DoubleWedge) : NonVerticalLine where
  slope := (d.line₁.slope + d.line₂.slope) / 2
  intercept := d.originY - ((d.line₁.slope + d.line₂.slope) / 2) * d.originX

theorem midLine_eval (d : DoubleWedge) (x : ℝ) :
    d.midLine.eval x = (d.line₁.eval x + d.line₂.eval x) / 2 := by
  have ho := d.line₂_eval_originX
  simp only [midLine, originY, NonVerticalLine.eval] at ho ⊢
  linarith

/-- The upper envelope value `max (ℓ₁(x)) (ℓ₂(x))`. -/
@[expose] def upperVal (d : DoubleWedge) (x : ℝ) : ℝ := max (d.line₁.eval x) (d.line₂.eval x)

/-- The lower envelope value `min (ℓ₁(x)) (ℓ₂(x))`. -/
@[expose] def lowerVal (d : DoubleWedge) (x : ℝ) : ℝ := min (d.line₁.eval x) (d.line₂.eval x)

theorem upperVal_eq_max (d : DoubleWedge) (x : ℝ) :
    d.upperVal x = max (d.line₁.eval x) (d.line₂.eval x) := rfl

theorem lowerVal_eq_min (d : DoubleWedge) (x : ℝ) :
    d.lowerVal x = min (d.line₁.eval x) (d.line₂.eval x) := rfl

/-- The upper trace of `d`: the two rays of `ℓ₁ ∪ ℓ₂` emerging from `o_d` above `midLine`
(`main.tex:134`). -/
def upperTrace (d : DoubleWedge) : Set Pt :=
  {p | (p ∈ d.line₁.toSet ∨ p ∈ d.line₂.toSet) ∧ d.midLine.eval (p 0) ≤ p 1}

/-- The lower trace of `d`: the two rays of `ℓ₁ ∪ ℓ₂` emerging from `o_d` below `midLine`
(`main.tex:135`). -/
def lowerTrace (d : DoubleWedge) : Set Pt :=
  {p | (p ∈ d.line₁.toSet ∨ p ∈ d.line₂.toSet) ∧ p 1 ≤ d.midLine.eval (p 0)}

theorem mem_upperTrace_iff (d : DoubleWedge) (p : Pt) :
    p ∈ d.upperTrace ↔ p 1 = d.upperVal (p 0) := by
  simp only [upperTrace, upperVal, midLine_eval, NonVerticalLine.toSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1 | h2, hmid⟩
    · rw [h1] at hmid ⊢; exact (max_eq_left (by linarith)).symm
    · rw [h2] at hmid ⊢; exact (max_eq_right (by linarith)).symm
  · intro hp
    rcases le_total (d.line₁.eval (p 0)) (d.line₂.eval (p 0)) with h | h
    · rw [max_eq_right h] at hp; exact ⟨Or.inr hp, by linarith⟩
    · rw [max_eq_left h] at hp; exact ⟨Or.inl hp, by linarith⟩

theorem mem_lowerTrace_iff (d : DoubleWedge) (p : Pt) :
    p ∈ d.lowerTrace ↔ p 1 = d.lowerVal (p 0) := by
  simp only [lowerTrace, lowerVal, midLine_eval, NonVerticalLine.toSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1 | h2, hmid⟩
    · rw [h1] at hmid ⊢; exact (min_eq_left (by linarith)).symm
    · rw [h2] at hmid ⊢; exact (min_eq_right (by linarith)).symm
  · intro hp
    rcases le_total (d.line₁.eval (p 0)) (d.line₂.eval (p 0)) with h | h
    · rw [min_eq_left h] at hp; exact ⟨Or.inl hp, by linarith⟩
    · rw [min_eq_right h] at hp; exact ⟨Or.inr hp, by linarith⟩

/-- First defining half-plane of `d`. -/
def halfPlane₁ (d : DoubleWedge) : Set Pt := d.line₁.upperHalfPlane

/-- Second defining half-plane of `d` (same side for a bowtie, opposite side for an hourglass). -/
def halfPlane₂ (d : DoubleWedge) : Set Pt :=
  match d.kind with
  | .bowtie => d.line₂.upperHalfPlane
  | .hourglass => d.line₂.lowerHalfPlane

/-- The closed double-wedge `⟨h₁, h₂⟩ := closure (h₁ ∆ h₂)` (`main.tex:100,130`). -/
def toSet (d : DoubleWedge) : Set Pt := closure (symmDiff d.halfPlane₁ d.halfPlane₂)

/-- The open double-wedge `interior (toSet d)` (`main.tex:204-207`). -/
def toOpenSet (d : DoubleWedge) : Set Pt := interior d.toSet

/-! #### Perturbation helpers for closure/interior characterizations -/

private theorem dist_vert_lt (p : Pt) {y' ε : ℝ} (h : |p 1 - y'| < ε) :
    dist p (mkPt (p 0) y') < ε := by
  have hdist : dist p (mkPt (p 0) y') ≤ |p 0 - p 0| + |p 1 - y'| := by
    conv_lhs => rw [← mkPt_eta p]
    exact dist_mkPt_le (p 0) (p 1) (p 0) y'
  simp only [sub_self, abs_zero, zero_add] at hdist
  linarith

/-- Any point weakly between the two bounding lines is approximated arbitrarily closely by a
point strictly between them. -/
private theorem exists_close_strictly_between (d : DoubleWedge) (p : Pt) {ε : ℝ} (hε : 0 < ε)
    (hlo : d.lowerVal (p 0) ≤ p 1) (hhi : p 1 ≤ d.upperVal (p 0)) :
    ∃ q : Pt, dist p q < ε ∧ d.lowerVal (q 0) < q 1 ∧ q 1 < d.upperVal (q 0) := by
  by_cases hxeq : d.line₁.eval (p 0) = d.line₂.eval (p 0)
  · have hpy : p 1 = d.line₁.eval (p 0) := by
      simp only [lowerVal, upperVal, hxeq, min_self, max_self] at hlo hhi; linarith
    let M : ℝ := |d.line₁.slope| + |d.line₂.slope| + 2
    have hMpos : 0 < M := by positivity
    let δ : ℝ := ε / (2 * M)
    have hδpos : 0 < δ := by positivity
    let x' : ℝ := p 0 + δ
    let y' : ℝ := (d.line₁.eval x' + d.line₂.eval x') / 2
    refine ⟨mkPt x' y', ?_, ?_⟩
    · have hdist : dist p (mkPt x' y') ≤ |p 0 - x'| + |p 1 - y'| := by
        conv_lhs => rw [← mkPt_eta p]
        exact dist_mkPt_le (p 0) (p 1) x' y'
      have hx' : |p 0 - x'| = δ := by
        simp only [x', sub_add_cancel_left, abs_neg, abs_of_pos hδpos]
      have hy' : |p 1 - y'| ≤ ((|d.line₁.slope| + |d.line₂.slope|) / 2) * δ := by
        have hsub : p 1 - y' = -((d.line₁.slope + d.line₂.slope) / 2) * δ := by
          simp only [y', x', NonVerticalLine.eval] at hxeq hpy ⊢; linarith
        rw [hsub, abs_mul, abs_neg, abs_of_pos hδpos, abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        gcongr; exact abs_add_le _ _
      have hcalc : δ + ((|d.line₁.slope| + |d.line₂.slope|) / 2) * δ = ε / 4 := by
        have h1 : δ + ((|d.line₁.slope| + |d.line₂.slope|) / 2) * δ = (M / 2) * δ := by
          dsimp [M]; ring
        rw [h1]; dsimp [δ]; field_simp [ne_of_gt hMpos]; ring
      linarith
    · have hne' : d.line₁.eval x' ≠ d.line₂.eval x' := by
        simp only [NonVerticalLine.eval, x']
        intro h
        simp only [NonVerticalLine.eval] at hxeq
        have : (d.line₁.slope - d.line₂.slope) * δ = 0 := by linarith
        exact sub_ne_zero.mpr d.hslope ((mul_eq_zero.mp this).resolve_right (ne_of_gt hδpos))
      simp only [mkPt_zero, mkPt_one, lowerVal, upperVal, y']
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · rw [min_eq_left hlt.le, max_eq_right hlt.le]; exact ⟨by linarith, by linarith⟩
      · rw [min_eq_right hgt.le, max_eq_left hgt.le]; exact ⟨by linarith, by linarith⟩
  · have hlt : d.lowerVal (p 0) < d.upperVal (p 0) := by
      simp only [lowerVal, upperVal]
      rcases lt_or_gt_of_ne hxeq with h | h
      · rw [min_eq_left h.le, max_eq_right h.le]; exact h
      · rw [min_eq_right h.le, max_eq_left h.le]; exact h
    let η : ℝ := min (ε / 2) ((d.upperVal (p 0) - d.lowerVal (p 0)) / 2)
    have hηpos : 0 < η := lt_min (by positivity) (by linarith)
    have hηle1 : η ≤ ε / 2 := min_le_left _ _
    have hηle2 : η ≤ (d.upperVal (p 0) - d.lowerVal (p 0)) / 2 := min_le_right _ _
    let y' : ℝ := if p 1 = d.upperVal (p 0) then p 1 - η else
                  if p 1 = d.lowerVal (p 0) then p 1 + η else p 1
    refine ⟨mkPt (p 0) y', dist_vert_lt p ?_, ?_⟩
    · dsimp [y']
      split_ifs
      · simp only [sub_sub_cancel, abs_of_pos hηpos]; linarith
      · simp only [sub_add_cancel_left, abs_neg, abs_of_pos hηpos]; linarith
      · simp only [sub_self, abs_zero]; exact hε
    · simp only [mkPt_zero, mkPt_one, y']
      split_ifs with h1 h2
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨lt_of_le_of_ne hlo (Ne.symm h2), lt_of_le_of_ne hhi h1⟩

/-- Any point weakly outside the two bounding lines is approximated arbitrarily closely by a
point strictly outside them. -/
private theorem exists_close_strictly_outside (d : DoubleWedge) (p : Pt) {ε : ℝ} (hε : 0 < ε)
    (hout : d.upperVal (p 0) ≤ p 1 ∨ p 1 ≤ d.lowerVal (p 0)) :
    ∃ q : Pt, dist p q < ε ∧ (d.upperVal (q 0) < q 1 ∨ q 1 < d.lowerVal (q 0)) := by
  let δ : ℝ := ε / 2
  have hδpos : 0 < δ := by positivity
  have hδlt : δ < ε := by dsimp [δ]; linarith
  rcases hout with hhi | hlo
  · refine ⟨mkPt (p 0) (p 1 + δ), dist_vert_lt p ?_, ?_⟩
    · simp only [sub_add_cancel_left, abs_neg, abs_of_pos hδpos]; exact hδlt
    · simp only [mkPt_zero, mkPt_one]; exact Or.inl (by linarith)
  · refine ⟨mkPt (p 0) (p 1 - δ), dist_vert_lt p ?_, ?_⟩
    · simp only [sub_sub_cancel, abs_of_pos hδpos]; exact hδlt
    · simp only [mkPt_zero, mkPt_one]; exact Or.inr (by linarith)

private theorem isClosed_bowtie_region (d : DoubleWedge) :
    IsClosed {p : Pt | d.lowerVal (p 0) ≤ p 1 ∧ p 1 ≤ d.upperVal (p 0)} := by
  have hc1 : Continuous (fun p : Pt ↦ d.line₁.eval (p 0)) :=
    (continuous_const.mul (EuclideanSpace.proj (0 : Fin 2)).continuous).add continuous_const
  have hc2 : Continuous (fun p : Pt ↦ d.line₂.eval (p 0)) :=
    (continuous_const.mul (EuclideanSpace.proj (0 : Fin 2)).continuous).add continuous_const
  exact (isClosed_le (hc1.min hc2) (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
    (isClosed_le (EuclideanSpace.proj (1 : Fin 2)).continuous (hc1.max hc2))

private theorem isClosed_hourglass_region (d : DoubleWedge) :
    IsClosed {p : Pt | d.upperVal (p 0) ≤ p 1 ∨ p 1 ≤ d.lowerVal (p 0)} := by
  have hc1 : Continuous (fun p : Pt ↦ d.line₁.eval (p 0)) :=
    (continuous_const.mul (EuclideanSpace.proj (0 : Fin 2)).continuous).add continuous_const
  have hc2 : Continuous (fun p : Pt ↦ d.line₂.eval (p 0)) :=
    (continuous_const.mul (EuclideanSpace.proj (0 : Fin 2)).continuous).add continuous_const
  exact (isClosed_le (hc1.max hc2) (EuclideanSpace.proj (1 : Fin 2)).continuous).union
    (isClosed_le (EuclideanSpace.proj (1 : Fin 2)).continuous (hc1.min hc2))

/-- Every closed double-wedge is a closed subset of `ℝ²`. -/
theorem isClosed_toSet (d : DoubleWedge) : IsClosed d.toSet := isClosed_closure

/-- Coordinate characterization of a closed bowtie. -/
theorem mem_toSet_bowtie_iff (d : DoubleWedge) (hk : d.kind = .bowtie) (p : Pt) :
    p ∈ d.toSet ↔ d.lowerVal (p 0) ≤ p 1 ∧ p 1 ≤ d.upperVal (p 0) := by
  constructor
  · intro hp
    refine closure_minimal ?_ (isClosed_bowtie_region d) hp
    intro q hq
    simp only [halfPlane₁, halfPlane₂, hk, NonVerticalLine.upperHalfPlane,
      Set.mem_symmDiff, Set.mem_ofPred_eq, not_le] at hq
    simp only [lowerVal, upperVal, Set.mem_ofPred_eq, min_le_iff, le_max_iff]
    rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨Or.inl h1, Or.inr h2.le⟩
    · exact ⟨Or.inr h1, Or.inl h2.le⟩
  · rintro ⟨hlo, hhi⟩
    rw [toSet, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨q, hdist, hqlo, hqhi⟩ := exists_close_strictly_between d p hε hlo hhi
    refine ⟨q, ?_, hdist⟩
    simp only [halfPlane₁, halfPlane₂, hk, NonVerticalLine.upperHalfPlane,
      Set.mem_symmDiff, Set.mem_ofPred_eq, not_le]
    simp only [lowerVal, upperVal] at hqlo hqhi
    rcases le_total (d.line₁.eval (q 0)) (d.line₂.eval (q 0)) with h | h
    · rw [min_eq_left h] at hqlo; rw [max_eq_right h] at hqhi
      exact Or.inl ⟨hqlo.le, hqhi⟩
    · rw [min_eq_right h] at hqlo; rw [max_eq_left h] at hqhi
      exact Or.inr ⟨hqlo.le, hqhi⟩

/-- Coordinate characterization of a closed hourglass. -/
theorem mem_toSet_hourglass_iff (d : DoubleWedge) (hk : d.kind = .hourglass) (p : Pt) :
    p ∈ d.toSet ↔ d.upperVal (p 0) ≤ p 1 ∨ p 1 ≤ d.lowerVal (p 0) := by
  constructor
  · intro hp
    refine closure_minimal ?_ (isClosed_hourglass_region d) hp
    intro q hq
    simp only [halfPlane₁, halfPlane₂, hk, NonVerticalLine.upperHalfPlane,
      NonVerticalLine.lowerHalfPlane, Set.mem_symmDiff, Set.mem_ofPred_eq,
      not_le] at hq
    simp only [lowerVal, upperVal, Set.mem_ofPred_eq, max_le_iff, le_min_iff]
    rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2.le⟩
    · exact Or.inr ⟨h2.le, h1⟩
  · intro hout
    rw [toSet, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨q, hdist, hqout⟩ := exists_close_strictly_outside d p hε hout
    refine ⟨q, ?_, hdist⟩
    simp only [halfPlane₁, halfPlane₂, hk, NonVerticalLine.upperHalfPlane,
      NonVerticalLine.lowerHalfPlane, Set.mem_symmDiff, Set.mem_ofPred_eq, not_le]
    rcases hqout with hqhi | hqlo
    · simp only [upperVal, max_lt_iff] at hqhi
      exact Or.inl ⟨hqhi.1.le, hqhi.2⟩
    · simp only [lowerVal, lt_min_iff] at hqlo
      exact Or.inr ⟨hqlo.2.le, hqlo.1⟩

/-- Coordinate characterization of an open bowtie (`interior d.toSet`). -/
theorem mem_toOpenSet_bowtie_iff (d : DoubleWedge) (hk : d.kind = .bowtie) (p : Pt) :
    p ∈ d.toOpenSet ↔ d.lowerVal (p 0) < p 1 ∧ p 1 < d.upperVal (p 0) := by
  have hset : d.toSet = {q : Pt | d.lowerVal (q 0) ≤ q 1 ∧ q 1 ≤ d.upperVal (q 0)} := by
    ext q; exact mem_toSet_bowtie_iff d hk q
  rw [toOpenSet, hset]
  constructor
  · intro hp
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp
    obtain ⟨ε, hε, hball⟩ := hp
    by_contra hnot
    push Not at hnot
    have hout : d.upperVal (p 0) ≤ p 1 ∨ p 1 ≤ d.lowerVal (p 0) := by
      by_cases h : d.lowerVal (p 0) < p 1
      · exact Or.inl (hnot h)
      · exact Or.inr (le_of_not_gt h)
    obtain ⟨q, hdist, hqout⟩ := exists_close_strictly_outside d p hε hout
    have hqmem := hball (by rwa [Metric.mem_ball, dist_comm])
    simp only [Set.mem_ofPred_eq] at hqmem
    rcases hqout with hqhi | hqlo <;> linarith
  · rintro ⟨hlo, hhi⟩
    have hopen : IsOpen {q : Pt | d.lowerVal (q 0) < q 1 ∧ q 1 < d.upperVal (q 0)} := by
      have hc1 : Continuous (fun q : Pt ↦ d.line₁.eval (q 0)) :=
        (continuous_const.mul (EuclideanSpace.proj (0 : Fin 2)).continuous).add continuous_const
      have hc2 : Continuous (fun q : Pt ↦ d.line₂.eval (q 0)) :=
        (continuous_const.mul (EuclideanSpace.proj (0 : Fin 2)).continuous).add continuous_const
      exact (isOpen_lt (hc1.min hc2) (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous (hc1.max hc2))
    have hsub : {q : Pt | d.lowerVal (q 0) < q 1 ∧ q 1 < d.upperVal (q 0)} ⊆
        {q : Pt | d.lowerVal (q 0) ≤ q 1 ∧ q 1 ≤ d.upperVal (q 0)} :=
      fun _ h ↦ ⟨h.1.le, h.2.le⟩
    exact interior_maximal hsub hopen ⟨hlo, hhi⟩

/-- Coordinate characterization of an open hourglass (`interior d.toSet`). -/
theorem mem_toOpenSet_hourglass_iff (d : DoubleWedge) (hk : d.kind = .hourglass) (p : Pt) :
    p ∈ d.toOpenSet ↔ d.upperVal (p 0) < p 1 ∨ p 1 < d.lowerVal (p 0) := by
  have hset : d.toSet = {q : Pt | d.upperVal (q 0) ≤ q 1 ∨ q 1 ≤ d.lowerVal (q 0)} := by
    ext q; exact mem_toSet_hourglass_iff d hk q
  rw [toOpenSet, hset]
  constructor
  · intro hp
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp
    obtain ⟨ε, hε, hball⟩ := hp
    by_contra hnot
    push Not at hnot
    obtain ⟨hhi, hlo⟩ := hnot
    obtain ⟨q, hdist, hqlo, hqhi⟩ := exists_close_strictly_between d p hε hlo hhi
    have hqmem := hball (by rwa [Metric.mem_ball, dist_comm])
    simp only [Set.mem_ofPred_eq] at hqmem
    rcases hqmem with hq1 | hq2 <;> linarith
  · intro h
    have hopen : IsOpen {q : Pt | d.upperVal (q 0) < q 1 ∨ q 1 < d.lowerVal (q 0)} := by
      have hc1 : Continuous (fun q : Pt ↦ d.line₁.eval (q 0)) :=
        (continuous_const.mul (EuclideanSpace.proj (0 : Fin 2)).continuous).add continuous_const
      have hc2 : Continuous (fun q : Pt ↦ d.line₂.eval (q 0)) :=
        (continuous_const.mul (EuclideanSpace.proj (0 : Fin 2)).continuous).add continuous_const
      exact (isOpen_lt (hc1.max hc2) (EuclideanSpace.proj (1 : Fin 2)).continuous).union
        (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous (hc1.min hc2))
    have hsub : {q : Pt | d.upperVal (q 0) < q 1 ∨ q 1 < d.lowerVal (q 0)} ⊆
        {q : Pt | d.upperVal (q 0) ≤ q 1 ∨ q 1 ≤ d.lowerVal (q 0)} :=
      fun _ hq ↦ hq.imp le_of_lt le_of_lt
    exact interior_maximal hsub hopen h

/-- A bowtie contains no vertical line (`main.tex:101`). -/
theorem not_vertical_subset_bowtie (d : DoubleWedge) (hk : d.kind = .bowtie) (x₀ : ℝ) :
    ¬(Line2D.vertical x₀).toSet ⊆ d.toSet := by
  intro hsub
  have hp : mkPt x₀ (d.upperVal x₀ + 1) ∈ (Line2D.vertical x₀).toSet := by
    rw [Line2D.mem_vertical_iff, mkPt_zero]
  have hmem := (mem_toSet_bowtie_iff d hk _).1 (hsub hp)
  simp only [mkPt_zero, mkPt_one] at hmem
  linarith

/-- An hourglass contains the vertical line through its origin (`main.tex:102`). -/
theorem vertical_origin_subset_hourglass (d : DoubleWedge) (hk : d.kind = .hourglass) :
    (Line2D.vertical d.originX).toSet ⊆ d.toSet := by
  intro p hp
  rw [Line2D.mem_vertical_iff] at hp
  rw [mem_toSet_hourglass_iff d hk]
  have ho : d.line₁.eval d.originX = d.line₂.eval d.originX := by
    rw [d.line₂_eval_originX]; rfl
  rw [hp, upperVal, lowerVal, ho, max_self, min_self]
  exact le_total _ _

/-- A bowtie and its flipped hourglass are the closures of each other's complements
(`main.tex:103-104`). -/
theorem flip_toSet_eq_closure_compl (d : DoubleWedge) :
    d.flip.toSet = closure (d.toSetᶜ) := by
  cases hk : d.kind
  · have hflip : d.flip.kind = .hourglass := by simp [flip, hk]
    have hopen : d.toSetᶜ = d.flip.toOpenSet := by
      ext p
      simp only [Set.mem_compl_iff, mem_toSet_bowtie_iff d hk,
        mem_toOpenSet_hourglass_iff d.flip hflip, not_and_or, not_le, or_comm]
      rfl
    rw [hopen]
    refine le_antisymm (fun p hp ↦ ?_) (closure_minimal interior_subset isClosed_closure)
    rw [mem_toSet_hourglass_iff d.flip hflip] at hp
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨q, hdist, hqout⟩ := exists_close_strictly_outside d.flip p hε hp
    exact ⟨q, (mem_toOpenSet_hourglass_iff d.flip hflip q).2 hqout, hdist⟩
  · have hflip : d.flip.kind = .bowtie := by simp [flip, hk]
    have hopen : d.toSetᶜ = d.flip.toOpenSet := by
      ext p
      simp only [Set.mem_compl_iff, mem_toSet_hourglass_iff d hk,
        mem_toOpenSet_bowtie_iff d.flip hflip, not_or, not_le, and_comm]
      rfl
    rw [hopen]
    refine le_antisymm (fun p hp ↦ ?_) (closure_minimal interior_subset isClosed_closure)
    rw [mem_toSet_bowtie_iff d.flip hflip] at hp
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨q, hdist, hqlo, hqhi⟩ := exists_close_strictly_between d.flip p hε hp.1 hp.2
    exact ⟨q, (mem_toOpenSet_bowtie_iff d.flip hflip q).2 ⟨hqlo, hqhi⟩, hdist⟩

/-- Point `p` is (weakly) below the upper trace of `d`: a vertical ray in `+y`-direction from `p`
hits `d.upperTrace` (`main.tex:167`). -/
def IsBelowUpperTrace (d : DoubleWedge) (p : Pt) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ mkPt (p 0) (p 1 + t) ∈ d.upperTrace

/-- Point `p` is (weakly) above the lower trace of `d`: a vertical ray in `-y`-direction from `p`
hits `d.lowerTrace` (`main.tex:168`). -/
def IsAboveLowerTrace (d : DoubleWedge) (p : Pt) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ mkPt (p 0) (p 1 - t) ∈ d.lowerTrace

/-- Point `p` is (weakly) above the upper trace of `d`. -/
def IsAboveUpperTrace (d : DoubleWedge) (p : Pt) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ mkPt (p 0) (p 1 - t) ∈ d.upperTrace

/-- Point `p` is (weakly) below the lower trace of `d`. -/
def IsBelowLowerTrace (d : DoubleWedge) (p : Pt) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ mkPt (p 0) (p 1 + t) ∈ d.lowerTrace

theorem isBelowUpperTrace_iff (d : DoubleWedge) (p : Pt) :
    d.IsBelowUpperTrace p ↔ p 1 ≤ d.upperVal (p 0) := by
  simp only [IsBelowUpperTrace, mem_upperTrace_iff, mkPt_zero, mkPt_one]
  exact ⟨fun ⟨_, ht, h⟩ ↦ by linarith,
    fun h ↦ ⟨d.upperVal (p 0) - p 1, by linarith, by ring⟩⟩

theorem isAboveLowerTrace_iff (d : DoubleWedge) (p : Pt) :
    d.IsAboveLowerTrace p ↔ d.lowerVal (p 0) ≤ p 1 := by
  simp only [IsAboveLowerTrace, mem_lowerTrace_iff, mkPt_zero, mkPt_one]
  exact ⟨fun ⟨_, ht, h⟩ ↦ by linarith,
    fun h ↦ ⟨p 1 - d.lowerVal (p 0), by linarith, by ring⟩⟩

theorem isAboveUpperTrace_iff (d : DoubleWedge) (p : Pt) :
    d.IsAboveUpperTrace p ↔ d.upperVal (p 0) ≤ p 1 := by
  simp only [IsAboveUpperTrace, mem_upperTrace_iff, mkPt_zero, mkPt_one]
  exact ⟨fun ⟨_, ht, h⟩ ↦ by linarith,
    fun h ↦ ⟨p 1 - d.upperVal (p 0), by linarith, by ring⟩⟩

theorem isBelowLowerTrace_iff (d : DoubleWedge) (p : Pt) :
    d.IsBelowLowerTrace p ↔ p 1 ≤ d.lowerVal (p 0) := by
  simp only [IsBelowLowerTrace, mem_lowerTrace_iff, mkPt_zero, mkPt_one]
  exact ⟨fun ⟨_, ht, h⟩ ↦ by linarith,
    fun h ↦ ⟨d.lowerVal (p 0) - p 1, by linarith, by ring⟩⟩

/-- A double-wedge `d` covers a slope `a ∈ ℝ ∪ {∞}` if `d` contains a line of slope `a`
(`main.tex:399`). -/
def CoversSlope (d : DoubleWedge) (a : WithTop ℝ) : Prop :=
  match a with
  | ⊤ => ∃ x₀ : ℝ, (Line2D.vertical x₀).toSet ⊆ d.toSet
  | (m : ℝ) => ∃ b : ℝ, (NonVerticalLine.mk m b).toSet ⊆ d.toSet

private theorem eval_from_origin (d : DoubleWedge) (x : ℝ) :
    d.line₁.eval x = d.originY + d.line₁.slope * (x - d.originX) ∧
    d.line₂.eval x = d.originY + d.line₂.slope * (x - d.originX) := by
  have ho := d.line₂_eval_originX
  constructor
  · simp only [originY, NonVerticalLine.eval]; ring
  · simp only [NonVerticalLine.eval] at ho ⊢; linarith

private theorem lowerVal_upperVal_pos (d : DoubleWedge) {t : ℝ} (ht : 0 ≤ t) :
    d.lowerVal (d.originX + t) = d.originY + min d.line₁.slope d.line₂.slope * t ∧
    d.upperVal (d.originX + t) = d.originY + max d.line₁.slope d.line₂.slope * t := by
  obtain ⟨h1, h2⟩ := eval_from_origin d (d.originX + t)
  simp only [add_sub_cancel_left] at h1 h2
  simp only [lowerVal, upperVal, h1, h2]
  rcases le_total d.line₁.slope d.line₂.slope with hs | hs
  · rw [min_eq_left hs, max_eq_right hs,
      min_eq_left (by nlinarith), max_eq_right (by nlinarith)]
    exact ⟨rfl, rfl⟩
  · rw [min_eq_right hs, max_eq_left hs,
      min_eq_right (by nlinarith), max_eq_left (by nlinarith)]
    exact ⟨rfl, rfl⟩

/-- Slope coverage characterization for a bowtie: covers `[min a₁ a₂, max a₁ a₂]`. -/
theorem coversSlope_bowtie_iff (d : DoubleWedge) (hk : d.kind = .bowtie) (a : WithTop ℝ) :
    d.CoversSlope a ↔
      ∃ m : ℝ, a = (m : WithTop ℝ) ∧
        min d.line₁.slope d.line₂.slope ≤ m ∧
        m ≤ max d.line₁.slope d.line₂.slope := by
  cases a with
  | top =>
    simp only [CoversSlope, WithTop.top_ne_coe, false_and, exists_false, iff_false, not_exists]
    exact d.not_vertical_subset_bowtie hk
  | coe m =>
    simp only [CoversSlope, WithTop.coe_eq_coe, exists_eq_left']
    constructor
    · rintro ⟨b, hsub⟩
      have hbound : ∀ t : ℝ, 0 < t →
          min d.line₁.slope d.line₂.slope * t ≤ m * t + (m * d.originX + b - d.originY) ∧
          m * t + (m * d.originX + b - d.originY) ≤
            max d.line₁.slope d.line₂.slope * t := by
        intro t ht
        have hp : mkPt (d.originX + t) (m * (d.originX + t) + b) ∈
            (NonVerticalLine.mk m b).toSet := by
          simp [NonVerticalLine.toSet, NonVerticalLine.eval]
        have hmem := (mem_toSet_bowtie_iff d hk _).1 (hsub hp)
        simp only [mkPt_zero, mkPt_one] at hmem
        obtain ⟨hlo, hhi⟩ := lowerVal_upperVal_pos d ht.le
        rw [hlo, hhi] at hmem
        exact ⟨by linarith, by linarith⟩
      let C := |m * d.originX + b - d.originY| + 1
      have hC : 0 < C := by positivity
      constructor
      · by_contra hlt; push Not at hlt
        have ht : 0 < C / (min d.line₁.slope d.line₂.slope - m) := div_pos hC (by linarith)
        have hb := (hbound _ ht).1
        have hcalc : (min d.line₁.slope d.line₂.slope - m) *
            (C / (min d.line₁.slope d.line₂.slope - m)) = C :=
          mul_div_cancel₀ C (ne_of_gt (by linarith))
        have habs : m * d.originX + b - d.originY < C :=
          lt_of_le_of_lt (le_abs_self _) (lt_add_one _)
        nlinarith
      · by_contra hgt; push Not at hgt
        have ht : 0 < C / (m - max d.line₁.slope d.line₂.slope) := div_pos hC (by linarith)
        have hb := (hbound _ ht).2
        have hcalc : (m - max d.line₁.slope d.line₂.slope) *
            (C / (m - max d.line₁.slope d.line₂.slope)) = C :=
          mul_div_cancel₀ C (ne_of_gt (by linarith))
        have habs : -(m * d.originX + b - d.originY) < C :=
          lt_of_le_of_lt (neg_le_abs _) (lt_add_one _)
        nlinarith
    · rintro ⟨hlo, hhi⟩
      refine ⟨d.originY - m * d.originX, fun p hp ↦ ?_⟩
      rw [NonVerticalLine.mem_toSet_iff] at hp
      rw [mem_toSet_bowtie_iff d hk]
      obtain ⟨h1, h2⟩ := eval_from_origin d (p 0)
      have hp' : p 1 = d.originY + m * (p 0 - d.originX) := by linarith
      simp only [lowerVal, upperVal, h1, h2, hp']
      rcases le_total d.originX (p 0) with hx | hx
      · have hdx : 0 ≤ p 0 - d.originX := sub_nonneg.mpr hx
        rcases le_total d.line₁.slope d.line₂.slope with hs | hs
        · rw [min_eq_left hs] at hlo; rw [max_eq_right hs] at hhi
          rw [min_eq_left (by nlinarith), max_eq_right (by nlinarith)]
          exact ⟨by nlinarith, by nlinarith⟩
        · rw [min_eq_right hs] at hlo; rw [max_eq_left hs] at hhi
          rw [min_eq_right (by nlinarith), max_eq_left (by nlinarith)]
          exact ⟨by nlinarith, by nlinarith⟩
      · have hdx : p 0 - d.originX ≤ 0 := sub_nonpos.mpr hx
        rcases le_total d.line₁.slope d.line₂.slope with hs | hs
        · rw [min_eq_left hs] at hlo; rw [max_eq_right hs] at hhi
          rw [min_eq_right (by nlinarith), max_eq_left (by nlinarith)]
          exact ⟨by nlinarith, by nlinarith⟩
        · rw [min_eq_right hs] at hlo; rw [max_eq_left hs] at hhi
          rw [min_eq_left (by nlinarith), max_eq_right (by nlinarith)]
          exact ⟨by nlinarith, by nlinarith⟩

/-- Slope coverage characterization for an hourglass: covers `⊤` and all slopes outside
`(min a₁ a₂, max a₁ a₂)`. -/
theorem coversSlope_hourglass_iff (d : DoubleWedge) (hk : d.kind = .hourglass) (a : WithTop ℝ) :
    d.CoversSlope a ↔
      a = ⊤ ∨ ∃ m : ℝ, a = (m : WithTop ℝ) ∧
        (m ≤ min d.line₁.slope d.line₂.slope ∨
          max d.line₁.slope d.line₂.slope ≤ m) := by
  cases a with
  | top =>
    simp only [CoversSlope, true_or, iff_true]
    exact ⟨d.originX, d.vertical_origin_subset_hourglass hk⟩
  | coe m =>
    simp only [CoversSlope, WithTop.coe_ne_top, WithTop.coe_eq_coe, exists_eq_left', false_or]
    constructor
    · rintro ⟨b, hsub⟩
      by_contra hnot
      push Not at hnot
      obtain ⟨hlo, hhi⟩ := hnot
      let C := |m * d.originX + b - d.originY| + 1
      have hC : 0 < C := by positivity
      let t : ℝ := max (C / (m - min d.line₁.slope d.line₂.slope))
                       (C / (max d.line₁.slope d.line₂.slope - m))
      have ht : 0 < t := lt_of_lt_of_le (div_pos hC (by linarith)) (le_max_left _ _)
      have hp : mkPt (d.originX + t) (m * (d.originX + t) + b) ∈
          (NonVerticalLine.mk m b).toSet := by
        simp [NonVerticalLine.toSet, NonVerticalLine.eval]
      have hmem := (mem_toSet_hourglass_iff d hk _).1 (hsub hp)
      simp only [mkPt_zero, mkPt_one] at hmem
      obtain ⟨hlo', hhi'⟩ := lowerVal_upperVal_pos d ht.le
      rw [hlo', hhi'] at hmem
      have ht1 : C / (m - min d.line₁.slope d.line₂.slope) ≤ t := le_max_left _ _
      have ht2 : C / (max d.line₁.slope d.line₂.slope - m) ≤ t := le_max_right _ _
      have hc1 : C ≤ (m - min d.line₁.slope d.line₂.slope) * t := by
        rwa [div_le_iff₀ (by linarith), mul_comm] at ht1
      have hc2 : C ≤ (max d.line₁.slope d.line₂.slope - m) * t := by
        rwa [div_le_iff₀ (by linarith), mul_comm] at ht2
      have habs1 : m * d.originX + b - d.originY < C :=
        lt_of_le_of_lt (le_abs_self _) (lt_add_one _)
      have habs2 : -(m * d.originX + b - d.originY) < C :=
        lt_of_le_of_lt (neg_le_abs _) (lt_add_one _)
      rcases hmem with hmem | hmem <;> nlinarith
    · intro hm
      refine ⟨d.originY - m * d.originX, fun p hp ↦ ?_⟩
      rw [NonVerticalLine.mem_toSet_iff] at hp
      rw [mem_toSet_hourglass_iff d hk]
      obtain ⟨h1, h2⟩ := eval_from_origin d (p 0)
      have hp' : p 1 = d.originY + m * (p 0 - d.originX) := by linarith
      simp only [lowerVal, upperVal, h1, h2, hp']
      rcases le_total d.originX (p 0) with hx | hx
      · have hdx : 0 ≤ p 0 - d.originX := sub_nonneg.mpr hx
        rcases hm with hlo | hhi
        · right
          rcases le_total d.line₁.slope d.line₂.slope with hs | hs
          · rw [min_eq_left hs] at hlo; rw [min_eq_left (by nlinarith)]; nlinarith
          · rw [min_eq_right hs] at hlo; rw [min_eq_right (by nlinarith)]; nlinarith
        · left
          rcases le_total d.line₁.slope d.line₂.slope with hs | hs
          · rw [max_eq_right hs] at hhi; rw [max_eq_right (by nlinarith)]; nlinarith
          · rw [max_eq_left hs] at hhi; rw [max_eq_left (by nlinarith)]; nlinarith
      · have hdx : p 0 - d.originX ≤ 0 := sub_nonpos.mpr hx
        rcases hm with hlo | hhi
        · left
          rcases le_total d.line₁.slope d.line₂.slope with hs | hs
          · rw [min_eq_left hs] at hlo; rw [max_eq_left (by nlinarith)]; nlinarith
          · rw [min_eq_right hs] at hlo; rw [max_eq_right (by nlinarith)]; nlinarith
        · right
          rcases le_total d.line₁.slope d.line₂.slope with hs | hs
          · rw [max_eq_right hs] at hhi; rw [min_eq_right (by nlinarith)]; nlinarith
          · rw [max_eq_left hs] at hhi; rw [min_eq_left (by nlinarith)]; nlinarith

end DoubleWedge

/-- **Observation 2.1 (`obs:intersectionCharacterization`, `main.tex:172-178`)**, closed version:
a point `p ∈ ℝ²` lies in the intersection of a family `D` of closed double-wedges iff `p` is
below the upper trace and above the lower trace of every bowtie in `D`, and above the upper trace
or below the lower trace of every hourglass in `D`. -/
theorem obs_intersectionCharacterization (D : Set DoubleWedge) (p : Pt) :
    (∀ d ∈ D, p ∈ d.toSet) ↔
      (∀ d ∈ D, d.kind = .bowtie → d.IsBelowUpperTrace p ∧ d.IsAboveLowerTrace p) ∧
      (∀ d ∈ D, d.kind = .hourglass → d.IsAboveUpperTrace p ∨ d.IsBelowLowerTrace p) := by
  constructor
  · intro h
    refine ⟨fun d hd hk ↦ ?_, fun d hd hk ↦ ?_⟩
    · have hm := (d.mem_toSet_bowtie_iff hk p).1 (h d hd)
      exact ⟨(d.isBelowUpperTrace_iff p).2 hm.2, (d.isAboveLowerTrace_iff p).2 hm.1⟩
    · have hm := (d.mem_toSet_hourglass_iff hk p).1 (h d hd)
      exact hm.imp (d.isAboveUpperTrace_iff p).2 (d.isBelowLowerTrace_iff p).2
  · rintro ⟨hb, hh⟩ d hd
    cases hk : d.kind
    · rw [d.mem_toSet_bowtie_iff hk]
      have ⟨h1, h2⟩ := hb d hd hk
      exact ⟨(d.isAboveLowerTrace_iff p).1 h2, (d.isBelowUpperTrace_iff p).1 h1⟩
    · rw [d.mem_toSet_hourglass_iff hk]
      exact (hh d hd hk).imp (d.isAboveUpperTrace_iff p).1 (d.isBelowLowerTrace_iff p).1

/-- Mixed (closed-bowtie / open-hourglass) set of a double-wedge, dual to closed segments in
`Stabbing and Avoiding Segments` (`main.tex:120-121, 204-207`). -/
@[expose] def DoubleWedge.toMixedSet (d : DoubleWedge) : Set Pt :=
  match d.kind with
  | .bowtie => d.toSet
  | .hourglass => d.toOpenSet

@[simp] theorem DoubleWedge.toMixedSet_bowtie {d : DoubleWedge} (h : d.kind = .bowtie) :
    d.toMixedSet = d.toSet := by simp [toMixedSet, h]

@[simp] theorem DoubleWedge.toMixedSet_hourglass {d : DoubleWedge} (h : d.kind = .hourglass) :
    d.toMixedSet = d.toOpenSet := by simp [toMixedSet, h]

/-- **Observation 2.1 (`obs:intersectionCharacterization`, `main.tex:172-178`)**, mixed
closed-bowtie / open-hourglass version matching the literal negation convention of
`main.tex:167-170`. -/
theorem obs_intersectionCharacterization_mixed (D : Set DoubleWedge) (p : Pt) :
    (∀ d ∈ D, p ∈ d.toMixedSet) ↔
      (∀ d ∈ D, d.kind = .bowtie → d.IsBelowUpperTrace p ∧ d.IsAboveLowerTrace p) ∧
      (∀ d ∈ D, d.kind = .hourglass →
        ¬d.IsBelowUpperTrace p ∨ ¬d.IsAboveLowerTrace p) := by
  constructor
  · intro h
    refine ⟨fun d hd hk ↦ ?_, fun d hd hk ↦ ?_⟩
    · have hm : p ∈ d.toSet := by simpa [DoubleWedge.toMixedSet, hk] using h d hd
      rw [d.mem_toSet_bowtie_iff hk] at hm
      exact ⟨(d.isBelowUpperTrace_iff p).2 hm.2, (d.isAboveLowerTrace_iff p).2 hm.1⟩
    · have hm : p ∈ d.toOpenSet := by simpa [DoubleWedge.toMixedSet, hk] using h d hd
      rw [d.mem_toOpenSet_hourglass_iff hk] at hm
      rw [d.isBelowUpperTrace_iff, d.isAboveLowerTrace_iff, not_le, not_le]
      exact hm
  · rintro ⟨hb, hh⟩ d hd
    cases hk : d.kind
    · simp only [DoubleWedge.toMixedSet, hk]
      rw [d.mem_toSet_bowtie_iff hk]
      have ⟨h1, h2⟩ := hb d hd hk
      exact ⟨(d.isAboveLowerTrace_iff p).1 h2, (d.isBelowUpperTrace_iff p).1 h1⟩
    · simp only [DoubleWedge.toMixedSet, hk]
      rw [d.mem_toOpenSet_hourglass_iff hk]
      have h := hh d hd hk
      rw [d.isBelowUpperTrace_iff, d.isAboveLowerTrace_iff, not_le, not_le] at h
      exact h

/-! ### Segments, anti-segments, and projective duality -/

/-- A non-degenerate line segment in `ℝ²` determined by two distinct endpoints. -/
@[ext]
structure Segment2D where
  /-- First endpoint. -/
  p : Pt
  /-- Second endpoint. -/
  q : Pt
  /-- The endpoints are distinct. -/
  hne : p ≠ q

namespace Segment2D

/-- The closed segment `[p, q]`. -/
@[expose] def toClosedSet (s : Segment2D) : Set Pt := segment ℝ s.p s.q

theorem toClosedSet_eq_segment (s : Segment2D) : s.toClosedSet = segment ℝ s.p s.q := rfl

/-- The open segment `(p, q)`. -/
@[expose] def toOpenSet (s : Segment2D) : Set Pt := openSegment ℝ s.p s.q

theorem toOpenSet_eq_openSegment (s : Segment2D) : s.toOpenSet = openSegment ℝ s.p s.q := rfl

/-- The supporting straight line through `p` and `q`. -/
@[expose] def supportingLine (s : Segment2D) : Line2D := Line2D.ofPoints s.p s.q s.hne

theorem supportingLine_eq_ofPoints (s : Segment2D) :
    s.supportingLine = Line2D.ofPoints s.p s.q s.hne := rfl

theorem toClosedSet_subset_supportingLine (s : Segment2D) :
    s.toClosedSet ⊆ s.supportingLine.toSet := by
  intro x hx
  rw [toClosedSet, segment_eq_image] at hx
  obtain ⟨t, -, rfl⟩ := hx
  rw [Line2D.mem_toSet_iff_eval, Line2D.eval_affine_comb]
  have hp : s.supportingLine.eval s.p = 0 :=
    (Line2D.mem_toSet_iff_eval _ _).1 (Line2D.left_mem_ofPoints s.hne)
  have hq : s.supportingLine.eval s.q = 0 :=
    (Line2D.mem_toSet_iff_eval _ _).1 (Line2D.right_mem_ofPoints s.hne)
  rw [hp, hq]; ring

theorem toOpenSet_subset_toClosedSet (s : Segment2D) : s.toOpenSet ⊆ s.toClosedSet :=
  openSegment_subset_segment ℝ s.p s.q

end Segment2D

/-- An anti-segment in `ℝ²`: a supporting straight line minus an open or closed segment
(`main.tex:116, 349, 351`). -/
@[ext]
structure AntiSegment2D where
  /-- The complement segment removed from its supporting line. -/
  comp : Segment2D
  /-- If `true`, the removed complement segment is open (endpoints remain in the anti-segment);
  if `false`, the removed complement segment is closed. -/
  openComplement : Bool

namespace AntiSegment2D

/-- Point set of an anti-segment in `ℝ²`. -/
@[expose] def toSet (a : AntiSegment2D) : Set Pt :=
  if a.openComplement then
    a.comp.supportingLine.toSet \ a.comp.toOpenSet
  else
    a.comp.supportingLine.toSet \ a.comp.toClosedSet

@[simp] theorem toSet_openComplement_true {a : AntiSegment2D} (h : a.openComplement = true) :
    a.toSet = a.comp.supportingLine.toSet \ a.comp.toOpenSet := by simp [toSet, h]

@[simp] theorem toSet_openComplement_false {a : AntiSegment2D} (h : a.openComplement = false) :
    a.toSet = a.comp.supportingLine.toSet \ a.comp.toClosedSet := by simp [toSet, h]

end AntiSegment2D

/-- A geometric object in Section 3.2: either a closed segment or an anti-segment. -/
inductive GeoObj
  | seg (s : Segment2D)
  | antiSeg (a : AntiSegment2D)

namespace GeoObj

/-- Underlying subset of `ℝ²` of a segment or anti-segment. -/
@[expose] def toSet : GeoObj → Set Pt
  | .seg s => s.toClosedSet
  | .antiSeg a => a.toSet

end GeoObj

/-- Standard projective duality `T`: maps point `p = (p_x, p_y)` to non-vertical line
`p* : y = p_x * x - p_y` (`main.tex:108`). -/
@[expose] def dualLine (p : Pt) : NonVerticalLine where
  slope := p 0
  intercept := -p 1

@[simp] theorem dualLine_slope (p : Pt) : (dualLine p).slope = p 0 := rfl
@[simp] theorem dualLine_intercept (p : Pt) : (dualLine p).intercept = -p 1 := rfl
@[simp] theorem dualLine_eval (p : Pt) (x : ℝ) : (dualLine p).eval x = p 0 * x - p 1 := by
  simp only [dualLine, NonVerticalLine.eval]; ring

/-- Inverse projective duality: maps non-vertical line `ℓ : y = a * x + b` to point `(a, -b)`. -/
@[expose] def dualPoint (ℓ : NonVerticalLine) : Pt := mkPt ℓ.slope (-ℓ.intercept)

@[simp] theorem dualLine_dualPoint (ℓ : NonVerticalLine) : dualLine (dualPoint ℓ) = ℓ := by
  ext <;> simp [dualLine, dualPoint]

@[simp] theorem dualPoint_dualLine (p : Pt) : dualPoint (dualLine p) = p := by
  apply pt_ext <;> simp [dualLine, dualPoint]

/-- Incidence preservation of projective duality: `q ∈ p* ↔ p ∈ q*`. -/
theorem mem_dualLine_iff (p q : Pt) : q ∈ (dualLine p).toSet ↔ p ∈ (dualLine q).toSet := by
  simp only [dualLine, NonVerticalLine.toSet, NonVerticalLine.eval, Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

/-- The dual bowtie of a non-vertical segment `s` (`s.p 0 ≠ s.q 0`, `main.tex:109`). -/
@[expose] def Segment2D.dualBowtie (s : Segment2D) (hnv : s.p 0 ≠ s.q 0) : DoubleWedge where
  line₁ := dualLine s.p
  line₂ := dualLine s.q
  hslope := hnv
  kind := .bowtie

@[simp] theorem Segment2D.dualBowtie_line₁ (s : Segment2D) (hnv : s.p 0 ≠ s.q 0) :
    (s.dualBowtie hnv).line₁ = dualLine s.p := rfl
@[simp] theorem Segment2D.dualBowtie_line₂ (s : Segment2D) (hnv : s.p 0 ≠ s.q 0) :
    (s.dualBowtie hnv).line₂ = dualLine s.q := rfl
@[simp] theorem Segment2D.dualBowtie_kind (s : Segment2D) (hnv : s.p 0 ≠ s.q 0) :
    (s.dualBowtie hnv).kind = .bowtie := rfl

/-- The dual hourglass of a non-vertical segment `s` (`s.p 0 ≠ s.q 0`, `main.tex:116`). -/
@[expose] def Segment2D.dualHourglass (s : Segment2D) (hnv : s.p 0 ≠ s.q 0) : DoubleWedge where
  line₁ := dualLine s.p
  line₂ := dualLine s.q
  hslope := hnv
  kind := .hourglass

@[simp] theorem Segment2D.dualHourglass_line₁ (s : Segment2D) (hnv : s.p 0 ≠ s.q 0) :
    (s.dualHourglass hnv).line₁ = dualLine s.p := rfl
@[simp] theorem Segment2D.dualHourglass_line₂ (s : Segment2D) (hnv : s.p 0 ≠ s.q 0) :
    (s.dualHourglass hnv).line₂ = dualLine s.q := rfl
@[simp] theorem Segment2D.dualHourglass_kind (s : Segment2D) (hnv : s.p 0 ≠ s.q 0) :
    (s.dualHourglass hnv).kind = .hourglass := rfl

/-- Projective duality for bowties (`main.tex:109-110`): `p` lies in the closed dual bowtie of
segment `s` iff the dual line `p*` stabs the closed segment `s`. -/
theorem Segment2D.mem_dualBowtie_iff_pierces (s : Segment2D) (hnv : s.p 0 ≠ s.q 0) (p : Pt) :
    p ∈ (s.dualBowtie hnv).toSet ↔ (dualLine p).toLine2D.Pierces s.toClosedSet := by
  rw [DoubleWedge.mem_toSet_bowtie_iff _ rfl, toClosedSet, Line2D.pierces_segment_iff]
  simp only [dualBowtie, DoubleWedge.lowerVal, DoubleWedge.upperVal, dualLine,
    NonVerticalLine.eval, NonVerticalLine.toLine2D, Line2D.eval]
  have hprod :
      (p 0 * s.p 0 + -1 * s.p 1 - - -p 1) * (p 0 * s.q 0 + -1 * s.q 1 - - -p 1) =
        (s.p 0 * p 0 + -s.p 1 - p 1) * (s.q 0 * p 0 + -s.q 1 - p 1) := by ring
  rw [hprod]
  rcases le_total (s.p 0 * p 0 + -s.p 1) (s.q 0 * p 0 + -s.q 1) with h | h
  · rw [min_eq_left h, max_eq_right h]
    exact ⟨fun ⟨h1, h2⟩ ↦ by nlinarith, fun hle ↦ ⟨by nlinarith, by nlinarith⟩⟩
  · rw [min_eq_right h, max_eq_left h]
    exact ⟨fun ⟨h1, h2⟩ ↦ by nlinarith, fun hle ↦ ⟨by nlinarith, by nlinarith⟩⟩

/-- Projective duality for open hourglasses (`main.tex:116-121`): `p` lies in the open dual
hourglass of segment `s` iff the dual line `p*` avoids the closed segment `s`. -/
theorem Segment2D.mem_dualHourglass_open_iff_avoids (s : Segment2D) (hnv : s.p 0 ≠ s.q 0)
    (p : Pt) :
    p ∈ (s.dualHourglass hnv).toOpenSet ↔
      Disjoint (dualLine p).toLine2D.toSet s.toClosedSet := by
  have hnot : Disjoint (dualLine p).toLine2D.toSet s.toClosedSet ↔
      ¬(dualLine p).toLine2D.Pierces s.toClosedSet := by
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty, Line2D.Pierces]
  rw [hnot, ← s.mem_dualBowtie_iff_pierces hnv p]
  rw [DoubleWedge.mem_toOpenSet_hourglass_iff _ rfl, DoubleWedge.mem_toSet_bowtie_iff _ rfl]
  simp only [dualHourglass, dualBowtie, DoubleWedge.upperVal, DoubleWedge.lowerVal, not_and_or,
    not_le, or_comm]

/-! ### Decision problems (`main.tex:182-202, 482-506`) -/

/-- **Double-Wedge Intersection** (`main.tex:182-188`), closed double-wedge formulation:
does there exist `p ∈ ℝ²` belonging to every double-wedge in `D`? -/
@[expose] def DoubleWedgeIntersection (D : List DoubleWedge) : Prop :=
  ∃ p : Pt, ∀ d ∈ D, p ∈ d.toSet

/-- **Double-Wedge Intersection** (`main.tex:182-188, 204-207`), mixed formulation (closed bowties,
open hourglasses), directly dual to stabbing closed segments `S` while avoiding closed segments
`A`. -/
@[expose] def DoubleWedgeIntersectionMixed (D : List DoubleWedge) : Prop :=
  ∃ p : Pt, ∀ d ∈ D, p ∈ d.toMixedSet

theorem doubleWedgeIntersectionMixed_iff (D : List DoubleWedge) :
    DoubleWedgeIntersectionMixed D ↔ ∃ p : Pt, ∀ d ∈ D, p ∈ d.toMixedSet := Iff.rfl

/-- **Stabbing and Avoiding Segments** (`main.tex:196-202`):
is there a line `ℓ ⊂ ℝ²` intersecting every segment in `S` and disjoint from every segment in
`A`? -/
@[expose] def StabbingAvoidingSegments (S A : List Segment2D) : Prop :=
  ∃ ℓ : Line2D, (∀ s ∈ S, ℓ.Pierces s.toClosedSet) ∧
    (∀ a ∈ A, Disjoint ℓ.toSet a.toClosedSet)

/-- Embed a `GeomBase` grid point `(x, y)` with `y ∈ {0, 1, 2}` into `ℝ²`. -/
@[expose] def geomBasePt (u : ℕ × Fin 3) : Pt := mkPt (u.1 : ℝ) (u.2.val : ℝ)

/-- **GeomBase** (`main.tex:500-506`): given a finite set `U ⊂ ℕ × {0, 1, 2}` of points on the
three horizontal lines `y = 0, 1, 2`, is there a non-horizontal line containing three distinct
points of `U`? -/
@[expose] def GeomBase (U : List (ℕ × Fin 3)) : Prop :=
  ∃ ℓ : Line2D, ¬ℓ.IsHorizontal ∧
    ∃ u₁ ∈ U, ∃ u₂ ∈ U, ∃ u₃ ∈ U,
      u₁ ≠ u₂ ∧ u₂ ≠ u₃ ∧ u₁ ≠ u₃ ∧
      geomBasePt u₁ ∈ ℓ.toSet ∧ geomBasePt u₂ ∈ ℓ.toSet ∧
      geomBasePt u₃ ∈ ℓ.toSet

/-- Arithmetic characterization of `GeomBase`: a non-horizontal line hits each of `y = 0, 1, 2`
at most once, so `GeomBase U` holds iff `U` contains `(a, 0), (b, 1), (c, 2)` with
`a + c = 2 * b`. -/
theorem geomBase_iff_arith (U : List (ℕ × Fin 3)) :
    GeomBase U ↔
      ∃ a b c : ℕ, (a, 0) ∈ U ∧ (b, 1) ∈ U ∧ (c, 2) ∈ U ∧ a + c = 2 * b := by
  constructor
  · rintro ⟨ℓ, hnh, u₁, hu₁, u₂, hu₂, u₃, hu₃, h12, h23, h13,
      hl₁, hl₂, hl₃⟩
    have ha_ne : ℓ.a ≠ 0 := hnh
    have hy_ne : ∀ u v : ℕ × Fin 3, u ≠ v →
        geomBasePt u ∈ ℓ.toSet → geomBasePt v ∈ ℓ.toSet → u.2 ≠ v.2 := by
      intro u v huv hlu hlv hy
      rw [Line2D.mem_toSet_iff] at hlu hlv
      simp only [geomBasePt, mkPt_zero, mkPt_one] at hlu hlv
      rw [hy] at hlu
      have hmul : ℓ.a * ((u.1 : ℝ) - (v.1 : ℝ)) = 0 := by linarith
      have hx : (u.1 : ℝ) = (v.1 : ℝ) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha_ne)
      exact huv (Prod.ext (Nat.cast_injective hx) hy)
    have hy12 : u₁.2 ≠ u₂.2 := hy_ne u₁ u₂ h12 hl₁ hl₂
    have hy23 : u₂.2 ≠ u₃.2 := hy_ne u₂ u₃ h23 hl₂ hl₃
    have hy13 : u₁.2 ≠ u₃.2 := hy_ne u₁ u₃ h13 hl₁ hl₃
    have hex : ∃ a b c : ℕ, (a, (0 : Fin 3)) ∈ U ∧ (b, (1 : Fin 3)) ∈ U ∧
        (c, (2 : Fin 3)) ∈ U ∧ geomBasePt (a, 0) ∈ ℓ.toSet ∧
        geomBasePt (b, 1) ∈ ℓ.toSet ∧ geomBasePt (c, 2) ∈ ℓ.toSet := by
      rcases u₁ with ⟨x₁, y₁⟩
      rcases u₂ with ⟨x₂, y₂⟩
      rcases u₃ with ⟨x₃, y₃⟩
      fin_cases y₁ <;> fin_cases y₂ <;> fin_cases y₃ <;>
        (try exact absurd rfl hy12) <;>
        (try exact absurd rfl hy23) <;>
        (try exact absurd rfl hy13)
      · exact ⟨x₁, x₂, x₃, hu₁, hu₂, hu₃, hl₁, hl₂, hl₃⟩
      · exact ⟨x₁, x₃, x₂, hu₁, hu₃, hu₂, hl₁, hl₃, hl₂⟩
      · exact ⟨x₂, x₁, x₃, hu₂, hu₁, hu₃, hl₂, hl₁, hl₃⟩
      · exact ⟨x₃, x₁, x₂, hu₃, hu₁, hu₂, hl₃, hl₁, hl₂⟩
      · exact ⟨x₂, x₃, x₁, hu₂, hu₃, hu₁, hl₂, hl₃, hl₁⟩
      · exact ⟨x₃, x₂, x₁, hu₃, hu₂, hu₁, hl₃, hl₂, hl₁⟩
    obtain ⟨a, b, c, ha, hb, hc, hla, hlb, hlc⟩ := hex
    refine ⟨a, b, c, ha, hb, hc, ?_⟩
    rw [Line2D.mem_toSet_iff] at hla hlb hlc
    simp only [geomBasePt, mkPt_zero, mkPt_one, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hla hlb hlc
    have hlin : ℓ.a * ((a : ℝ) + (c : ℝ) - 2 * (b : ℝ)) = 0 := by linarith
    have heq : (a : ℝ) + (c : ℝ) = 2 * (b : ℝ) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left ha_ne)
    exact_mod_cast heq
  · rintro ⟨a, b, c, ha, hb, hc, hsum⟩
    let ℓ : Line2D := ⟨1, -((b : ℝ) - (a : ℝ)), (a : ℝ), Or.inl one_ne_zero⟩
    refine ⟨ℓ, one_ne_zero, (a, 0), ha, (b, 1), hb, (c, 2), hc, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; exact absurd (congrArg Prod.snd h) (by simp)
    · intro h; exact absurd (congrArg Prod.snd h) (by simp)
    · intro h; exact absurd (congrArg Prod.snd h) (by simp)
    · simp [ℓ, Line2D.toSet, geomBasePt]
    · simp only [ℓ, Line2D.toSet, geomBasePt, Set.mem_ofPred_eq, mkPt_zero, mkPt_one,
        Fin.val_one, Nat.cast_one]; ring
    · simp only [ℓ, Line2D.toSet, geomBasePt, Set.mem_ofPred_eq, mkPt_zero, mkPt_one,
        Fin.val_two, Nat.cast_ofNat]
      have hsumR : (a : ℝ) + (c : ℝ) = 2 * (b : ℝ) := by exact_mod_cast hsum
      linarith

/-- **Integer 3SUM** (`main.tex:482-488`, integer formulation matching Gajentaan–Overmars 1995 and
`GeomBase`): given a finite list `A` of integers, are there `a, b, c ∈ A` with `a + b + c = 0`? -/
@[expose] def ThreeSumInt (A : List ℤ) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a + b + c = 0

theorem threeSumInt_iff (A : List ℤ) :
    ThreeSumInt A ↔ ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a + b + c = 0 := Iff.rfl

/-- **Real 3SUM** (`main.tex:482-488`): given a finite list `A` of real numbers, are there
`a, b, c ∈ A` with `a + b + c = 0`? -/
@[expose] def ThreeSumReal (A : List ℝ) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a + b + c = 0

theorem threeSumReal_iff (A : List ℝ) :
    ThreeSumReal A ↔ ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a + b + c = 0 := Iff.rfl

/-! ### Non-vacuity witnesses -/

/-- Non-degenerate witness showing `DoubleWedgeIntersection` is inhabited by a mixed arrangement
containing both a bowtie and an hourglass. -/
theorem doubleWedgeIntersection_nonvacuous :
    ∃ D : List DoubleWedge,
      (∃ d ∈ D, d.kind = .bowtie) ∧ (∃ d ∈ D, d.kind = .hourglass) ∧
      DoubleWedgeIntersection D := by
  let b : DoubleWedge := ⟨⟨1, 0⟩, ⟨-1, 0⟩, by norm_num, .bowtie⟩
  let h : DoubleWedge := ⟨⟨1, -2⟩, ⟨-1, 2⟩, by norm_num, .hourglass⟩
  refine ⟨[b, h], ⟨b, by simp, rfl⟩, ⟨h, by simp, rfl⟩, mkPt 2 0, fun d hd ↦ ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · rw [DoubleWedge.mem_toSet_bowtie_iff _ rfl]
    simp [b, DoubleWedge.lowerVal, DoubleWedge.upperVal, NonVerticalLine.eval]
  · rw [DoubleWedge.mem_toSet_hourglass_iff _ rfl]
    simp [h, DoubleWedge.lowerVal, DoubleWedge.upperVal, NonVerticalLine.eval]

/-- Non-degenerate witness showing `StabbingAvoidingSegments` is inhabited with nonempty `S` and
nonempty `A`. -/
theorem stabbingAvoidingSegments_nonvacuous :
    ∃ S A : List Segment2D, S ≠ [] ∧ A ≠ [] ∧ StabbingAvoidingSegments S A := by
  let s : Segment2D := ⟨mkPt 0 (-1), mkPt 0 1, by simp [mkPt_inj]; norm_num⟩
  let a : Segment2D := ⟨mkPt 2 1, mkPt 2 3, by simp [mkPt_inj]⟩
  refine ⟨[s], [a], by simp, by simp, Line2D.horizontal 0, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_singleton] at hx; subst hx
    rw [Segment2D.toClosedSet, Line2D.pierces_segment_iff]
    simp [Line2D.horizontal, Line2D.eval, s]
  · intro x hx
    simp only [List.mem_singleton] at hx; subst hx
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    change ¬(Line2D.horizontal 0).Pierces a.toClosedSet
    rw [Segment2D.toClosedSet, Line2D.pierces_segment_iff]
    simp [Line2D.horizontal, Line2D.eval, a]

end Papers.arxiv_2604_23330
