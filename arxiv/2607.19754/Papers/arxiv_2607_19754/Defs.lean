module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grittin Nuntasombat, Nattawut Phetmak,
   Jittat Fakcharoenphol, "Robust Bichromatic Classification in 3D Using Planes and Slices",
   arXiv:2607.19754, https://arxiv.org/abs/2607.19754, DOI:
   https://doi.org/10.1109/ECTI-CON64996.2025.11100624. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Prod.Lex.Basic
public import Cslib.Algorithms.Lean.TimeM
public import Cslib.Algorithms.Lean.MergeSort.MergeSort
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# Core Definitions for Robust Bichromatic Classification in 3D

This module defines the geometric objects, outlier metrics, optimality notions, point-plane
duality, envelopes, and step-counted Real-RAM `TimeM ℕ` primitives for
Nuntasombat, Phetmak, and Fakcharoenphol,
*Robust Bichromatic Classification in 3D Using Planes and Slices* (`arXiv:2607.19754`).

## Main definitions

- `Point3`, `mkPoint3`, `cross3`: canonical 3D Euclidean space `EuclideanSpace ℝ (Fin 3)` and
  cross product.
- `Plane3`, `SliceClassifier`, `WedgeClassifier`, `DiwedgeClassifier`: the four 3D linear
  classifier families from Section 1 (`main.tex:146-153`), with proved topological interiors.
- `redOutliers`, `blueOutliers`, `totalOutliers`, `OutlierMode`, `IsOptimalClassifier`:
  outlier counts via topological `interior` and set membership (`main.tex:140-144`).
- `NonVerticalPlane`, `dualPlaneEval`, `dualPoint`, `upperEnvelope`, `lowerEnvelope`,
  `InRedCell`: point-plane duality and envelopes from Section 2.1 (`main.tex:483-491`).
- `stepT`, `mapT`, `foldlT`, `flatMapT`, `filterT`, `argMinOptT`, `mergeSortLexT`: step-counted
  Real-RAM combinators built on `Cslib.Algorithms.Lean.TimeM` and
  `Cslib.Algorithms.Lean.MergeSort.MergeSort`.
-/

public section

namespace Papers.arxiv_2607_19754

open Cslib.Algorithms.Lean

/-! ## 3D Euclidean Points and Cross Product -/

/-- Points in 3-dimensional Euclidean space `ℝ³`. -/
public abbrev Point3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Construct a 3D Euclidean point from its `(x, y, z)` coordinates. -/
public def mkPoint3 (x y z : ℝ) : Point3 := WithLp.toLp 2 ![x, y, z]

@[simp] public theorem mkPoint3_zero (x y z : ℝ) : mkPoint3 x y z 0 = x := by rfl

@[simp] public theorem mkPoint3_one (x y z : ℝ) : mkPoint3 x y z 1 = y := by rfl

@[simp] public theorem mkPoint3_two (x y z : ℝ) : mkPoint3 x y z 2 = z := by rfl

/-- Extensionality for `Point3` in terms of its three coordinates. -/
public theorem point3_ext {p q : Point3} (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) :
    p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Standard coordinate formula for the Euclidean inner product on `Point3`. -/
public theorem inner_point3 (u v : Point3) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- Inner product with `mkPoint3`. -/
@[simp] public theorem inner_mkPoint3 (a b c : ℝ) (p : Point3) :
    inner ℝ (mkPoint3 a b c) p = a * p 0 + b * p 1 + c * p 2 := by
  rw [inner_point3, mkPoint3_zero, mkPoint3_one, mkPoint3_two]

/-- Coordinate formula for `mkPoint3` addition. -/
public theorem mkPoint3_add (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    mkPoint3 x₁ y₁ z₁ + mkPoint3 x₂ y₂ z₂ = mkPoint3 (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) := by
  apply point3_ext <;> simp

/-- Coordinate formula for `mkPoint3` scalar multiplication. -/
public theorem smul_mkPoint3 (t x y z : ℝ) :
    t • mkPoint3 x y z = mkPoint3 (t * x) (t * y) (t * z) := by
  apply point3_ext <;> simp

/-- A point `mkPoint3 x y z` is nonzero iff at least one coordinate is nonzero. -/
public theorem mkPoint3_ne_zero_iff (x y z : ℝ) :
    mkPoint3 x y z ≠ 0 ↔ x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    rcases hc with ⟨hx, hy, hz⟩
    apply h
    apply point3_ext <;> simp [hx, hy, hz]
  · intro h h0
    have h0' : x = 0 := by simpa using congr_arg (fun p : Point3 ↦ p 0) h0
    have h1' : y = 0 := by simpa using congr_arg (fun p : Point3 ↦ p 1) h0
    have h2' : z = 0 := by simpa using congr_arg (fun p : Point3 ↦ p 2) h0
    rcases h with hx | hy | hz
    · exact hx h0'
    · exact hy h1'
    · exact hz h2'

/-- Cross product of two vectors in `ℝ³`. -/
public def cross3 (u v : Point3) : Point3 :=
  mkPoint3 (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0)

@[simp] public theorem cross3_zero (u v : Point3) :
    cross3 u v 0 = u 1 * v 2 - u 2 * v 1 := by rfl

@[simp] public theorem cross3_one (u v : Point3) :
    cross3 u v 1 = u 2 * v 0 - u 0 * v 2 := by rfl

@[simp] public theorem cross3_two (u v : Point3) :
    cross3 u v 2 = u 0 * v 1 - u 1 * v 0 := by rfl

/-- `cross3 u v` is orthogonal to `u`. -/
public theorem inner_cross3_left (u v : Point3) : inner ℝ (cross3 u v) u = 0 := by
  rw [inner_point3]
  simp only [cross3_zero, cross3_one, cross3_two]
  ring

/-- `cross3 u v` is orthogonal to `v`. -/
public theorem inner_cross3_right (u v : Point3) : inner ℝ (cross3 u v) v = 0 := by
  rw [inner_point3]
  simp only [cross3_zero, cross3_one, cross3_two]
  ring

/-- `cross3` is antisymmetric. -/
public theorem cross3_comm (u v : Point3) : cross3 u v = -cross3 v u := by
  apply point3_ext <;> simp <;> ring

/-- Lagrange's identity for `cross3`. -/
public theorem inner_cross3_self (u v : Point3) :
    inner ℝ (cross3 u v) (cross3 u v) =
      inner ℝ u u * inner ℝ v v - (inner ℝ u v) ^ 2 := by
  simp only [inner_point3, cross3_zero, cross3_one, cross3_two]
  ring

/-- Two vectors in `ℝ³` have zero cross product iff they are linearly dependent. -/
public theorem cross3_eq_zero_iff (u v : Point3) :
    cross3 u v = 0 ↔ (u = 0 ∨ ∃ t : ℝ, v = t • u) := by
  constructor
  · intro h
    by_cases hu : u = 0
    · exact Or.inl hu
    · right
      have h0 : u 1 * v 2 - u 2 * v 1 = 0 := by
        simpa using congr_arg (fun p : Point3 ↦ p 0) h
      have h1 : u 2 * v 0 - u 0 * v 2 = 0 := by
        simpa using congr_arg (fun p : Point3 ↦ p 1) h
      have h2 : u 0 * v 1 - u 1 * v 0 = 0 := by
        simpa using congr_arg (fun p : Point3 ↦ p 2) h
      have hne : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0 := by
        by_contra hc
        push Not at hc
        apply hu
        apply point3_ext <;> simp [hc.1, hc.2.1, hc.2.2]
      rcases hne with hne0 | hne1 | hne2
      · refine ⟨v 0 / u 0, point3_ext ?_ ?_ ?_⟩
        · simp [div_mul_cancel₀ _ hne0]
        · simp only [PiLp.smul_apply, smul_eq_mul]
          field_simp [hne0]
          linarith
        · simp only [PiLp.smul_apply, smul_eq_mul]
          field_simp [hne0]
          linarith
      · refine ⟨v 1 / u 1, point3_ext ?_ ?_ ?_⟩
        · simp only [PiLp.smul_apply, smul_eq_mul]
          field_simp [hne1]
          linarith
        · simp [div_mul_cancel₀ _ hne1]
        · simp only [PiLp.smul_apply, smul_eq_mul]
          field_simp [hne1]
          linarith
      · refine ⟨v 2 / u 2, point3_ext ?_ ?_ ?_⟩
        · simp only [PiLp.smul_apply, smul_eq_mul]
          field_simp [hne2]
          linarith
        · simp only [PiLp.smul_apply, smul_eq_mul]
          field_simp [hne2]
          linarith
        · simp [div_mul_cancel₀ _ hne2]
  · rintro (rfl | ⟨t, rfl⟩)
    · apply point3_ext <;> simp
    · apply point3_ext <;> simp <;> ring

/-! ## Oriented Planes and Classifier Families -/

/-- An oriented affine plane `{p ∈ ℝ³ | ⟪normal, p⟫ = offset}` with nonzero normal. -/
@[ext]
public structure Plane3 where
  /-- Nonzero normal vector. -/
  normal : Point3
  /-- Offset scalar `d` in `⟪normal, p⟫ = d`. -/
  offset : ℝ
  /-- The normal vector is nonzero. -/
  normal_ne_zero : normal ≠ 0

namespace Plane3

/-- The affine plane `{p | ⟪h.normal, p⟫ = h.offset}`. -/
public def planeSet (h : Plane3) : Set Point3 :=
  {p | inner ℝ h.normal p = h.offset}

/-- The closed positive halfspace `{p | h.offset ≤ ⟪h.normal, p⟫}`. -/
public def closedHalfspace (h : Plane3) : Set Point3 :=
  {p | h.offset ≤ inner ℝ h.normal p}

/-- The open positive halfspace `{p | h.offset < ⟪h.normal, p⟫}`. -/
public def openHalfspace (h : Plane3) : Set Point3 :=
  {p | h.offset < inner ℝ h.normal p}

/-- Reversing the orientation of a plane (negating both normal and offset). -/
public def neg (h : Plane3) : Plane3 where
  normal := -h.normal
  offset := -h.offset
  normal_ne_zero := neg_ne_zero.mpr h.normal_ne_zero

@[simp] public theorem mem_planeSet {h : Plane3} {p : Point3} :
    p ∈ h.planeSet ↔ inner ℝ h.normal p = h.offset := by rfl

@[simp] public theorem mem_closedHalfspace {h : Plane3} {p : Point3} :
    p ∈ h.closedHalfspace ↔ h.offset ≤ inner ℝ h.normal p := by rfl

@[simp] public theorem mem_openHalfspace {h : Plane3} {p : Point3} :
    p ∈ h.openHalfspace ↔ h.offset < inner ℝ h.normal p := by rfl

@[simp] public theorem neg_normal (h : Plane3) : h.neg.normal = -h.normal := by rfl

@[simp] public theorem neg_offset (h : Plane3) : h.neg.offset = -h.offset := by rfl

@[simp] public theorem neg_neg (h : Plane3) : h.neg.neg = h := by
  ext <;> simp

public theorem mem_neg_closedHalfspace {h : Plane3} {p : Point3} :
    p ∈ h.neg.closedHalfspace ↔ inner ℝ h.normal p ≤ h.offset := by
  simp [neg, inner_neg_left]

public theorem mem_neg_openHalfspace {h : Plane3} {p : Point3} :
    p ∈ h.neg.openHalfspace ↔ inner ℝ h.normal p < h.offset := by
  simp [neg, inner_neg_left]

public theorem neg_planeSet (h : Plane3) : h.neg.planeSet = h.planeSet := by
  ext p
  simp [neg, inner_neg_left]

/-- Scaling an oriented plane by a positive factor preserves its halfspaces and plane set. -/
public def scale (h : Plane3) (c : ℝ) (hc : 0 < c) : Plane3 where
  normal := c • h.normal
  offset := c * h.offset
  normal_ne_zero := smul_ne_zero hc.ne' h.normal_ne_zero

@[simp] public theorem scale_normal (h : Plane3) {c : ℝ} (hc : 0 < c) :
    (h.scale c hc).normal = c • h.normal := by rfl

@[simp] public theorem scale_offset (h : Plane3) {c : ℝ} (hc : 0 < c) :
    (h.scale c hc).offset = c * h.offset := by rfl

public theorem scale_closedHalfspace (h : Plane3) {c : ℝ} (hc : 0 < c) :
    (h.scale c hc).closedHalfspace = h.closedHalfspace := by
  ext p
  simp only [mem_closedHalfspace, scale, real_inner_smul_left]
  exact mul_le_mul_iff_right₀ hc

public theorem scale_openHalfspace (h : Plane3) {c : ℝ} (hc : 0 < c) :
    (h.scale c hc).openHalfspace = h.openHalfspace := by
  ext p
  simp only [mem_openHalfspace, scale, real_inner_smul_left]
  exact mul_lt_mul_iff_right₀ hc

public theorem scale_planeSet (h : Plane3) {c : ℝ} (hc : 0 < c) :
    (h.scale c hc).planeSet = h.planeSet := by
  ext p
  simp only [mem_planeSet, scale, real_inner_smul_left]
  exact mul_right_inj' hc.ne'

/-- A closed halfspace is closed in the Euclidean topology on `ℝ³`. -/
public theorem isClosed_closedHalfspace (h : Plane3) : IsClosed h.closedHalfspace :=
  isClosed_le continuous_const (continuous_const.inner continuous_id)

/-- An open halfspace is open in the Euclidean topology on `ℝ³`. -/
public theorem isOpen_openHalfspace (h : Plane3) : IsOpen h.openHalfspace :=
  isOpen_lt continuous_const (continuous_const.inner continuous_id)

/-- A closed halfspace is convex. -/
public theorem convex_closedHalfspace (h : Plane3) : Convex ℝ h.closedHalfspace := by
  intro x hx y hy a b ha hb hab
  simp only [mem_closedHalfspace] at hx hy ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have h1 : a * h.offset ≤ a * inner ℝ h.normal x := mul_le_mul_of_nonneg_left hx ha
  have h2 : b * h.offset ≤ b * inner ℝ h.normal y := mul_le_mul_of_nonneg_left hy hb
  calc h.offset = (a + b) * h.offset := by rw [hab, one_mul]
    _ = a * h.offset + b * h.offset := by ring
    _ ≤ a * inner ℝ h.normal x + b * inner ℝ h.normal y := add_le_add h1 h2

/-- The topological interior of a closed halfspace is the corresponding open halfspace. -/
public theorem interior_closedHalfspace (h : Plane3) :
    interior h.closedHalfspace = h.openHalfspace := by
  apply Set.Subset.antisymm
  · intro p hp
    simp only [mem_openHalfspace]
    have hmem : p ∈ h.closedHalfspace := interior_subset hp
    simp only [mem_closedHalfspace] at hmem
    rcases lt_or_eq_of_le hmem with hlt | heq
    · exact hlt
    · exfalso
      rcases Metric.isOpen_iff.mp isOpen_interior p hp with ⟨ε, hε, hball⟩
      have hnorm : 0 < ‖h.normal‖ := norm_pos_iff.mpr h.normal_ne_zero
      let δ : ℝ := ε / (2 * ‖h.normal‖)
      have hδ : 0 < δ := by positivity
      let q : Point3 := p - δ • h.normal
      have hq_ball : q ∈ Metric.ball p ε := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : q - p = -(δ • h.normal) := by simp [q]
        rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hδ.le]
        have hcalc : δ * ‖h.normal‖ = ε / 2 := by
          dsimp [δ]
          field_simp [hnorm.ne']
        linarith
      have hq_mem : q ∈ h.closedHalfspace := interior_subset (hball hq_ball)
      simp only [mem_closedHalfspace, q, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq] at hq_mem
      have hpos : 0 < δ * ‖h.normal‖ ^ 2 := by positivity
      linarith
  · apply interior_maximal _ h.isOpen_openHalfspace
    intro p hp
    rw [mem_openHalfspace] at hp
    rw [mem_closedHalfspace]
    exact le_of_lt hp

/-- The topological interior of a plane in `ℝ³` is empty. -/
public theorem interior_planeSet (h : Plane3) : interior h.planeSet = ∅ := by
  have hsub : h.planeSet = h.closedHalfspace ∩ h.neg.closedHalfspace := by
    ext p
    simp only [mem_planeSet, Set.mem_inter_iff, mem_closedHalfspace, neg_offset, neg_normal,
      inner_neg_left, neg_le_neg_iff]
    constructor
    · intro hp; exact ⟨hp.ge, hp.le⟩
    · rintro ⟨h1, h2⟩; linarith
  rw [hsub, interior_inter, interior_closedHalfspace, interior_closedHalfspace]
  ext p
  simp only [Set.mem_inter_iff, mem_openHalfspace, neg_offset, neg_normal, inner_neg_left,
    neg_lt_neg_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro h1 h2
  linarith

end Plane3

/-- A slice classifier in `ℝ³` bounded by two parallel planes `{p | lo ≤ ⟪normal, p⟫ ≤ hi}`. -/
@[ext]
public structure SliceClassifier where
  /-- Common nonzero normal vector of the two bounding parallel planes. -/
  normal : Point3
  /-- Lower offset `lo`. -/
  lo : ℝ
  /-- Upper offset `hi`. -/
  hi : ℝ
  /-- Ordering `lo ≤ hi` ensuring the slice is nonempty. -/
  lo_le_hi : lo ≤ hi
  /-- Non-degeneracy of the normal vector. -/
  normal_ne_zero : normal ≠ 0

namespace SliceClassifier

/-- The lower bounding plane `{p | ⟪s.normal, p⟫ = s.lo}`. -/
public def lowerPlane (s : SliceClassifier) : Plane3 where
  normal := s.normal
  offset := s.lo
  normal_ne_zero := s.normal_ne_zero

/-- The upper bounding plane `{p | ⟪s.normal, p⟫ = s.hi}` oriented inward (`⟪-normal, p⟫ ≥ -hi`). -/
public def upperPlane (s : SliceClassifier) : Plane3 where
  normal := -s.normal
  offset := -s.hi
  normal_ne_zero := neg_ne_zero.mpr s.normal_ne_zero

@[simp] public theorem lowerPlane_normal (s : SliceClassifier) :
    s.lowerPlane.normal = s.normal := by rfl

@[simp] public theorem lowerPlane_offset (s : SliceClassifier) :
    s.lowerPlane.offset = s.lo := by rfl

@[simp] public theorem upperPlane_normal (s : SliceClassifier) :
    s.upperPlane.normal = -s.normal := by rfl

@[simp] public theorem upperPlane_offset (s : SliceClassifier) :
    s.upperPlane.offset = -s.hi := by rfl

public theorem mem_lowerPlane_planeSet {s : SliceClassifier} {p : Point3} :
    p ∈ s.lowerPlane.planeSet ↔ inner ℝ s.normal p = s.lo := by rfl

public theorem mem_upperPlane_planeSet {s : SliceClassifier} {p : Point3} :
    p ∈ s.upperPlane.planeSet ↔ inner ℝ s.normal p = s.hi := by
  simp only [Plane3.mem_planeSet, upperPlane_normal, upperPlane_offset, inner_neg_left, neg_inj]

/-- The closed slice region `W_B(h₁, h₂) = {p | s.lo ≤ ⟪s.normal, p⟫ ≤ s.hi}`. -/
public def region (s : SliceClassifier) : Set Point3 :=
  s.lowerPlane.closedHalfspace ∩ s.upperPlane.closedHalfspace

public theorem mem_region {s : SliceClassifier} {p : Point3} :
    p ∈ s.region ↔ s.lo ≤ inner ℝ s.normal p ∧ inner ℝ s.normal p ≤ s.hi := by
  simp only [region, Set.mem_inter_iff, Plane3.mem_closedHalfspace, lowerPlane, upperPlane,
    inner_neg_left, neg_le_neg_iff]

/-- The slice region is closed. -/
public theorem isClosed_region (s : SliceClassifier) : IsClosed s.region :=
  s.lowerPlane.isClosed_closedHalfspace.inter s.upperPlane.isClosed_closedHalfspace

/-- The slice region is convex. -/
public theorem convex_region (s : SliceClassifier) : Convex ℝ s.region :=
  s.lowerPlane.convex_closedHalfspace.inter s.upperPlane.convex_closedHalfspace

/-- The topological interior of a slice is `{p | s.lo < ⟪s.normal, p⟫ < s.hi}`. -/
public theorem interior_region (s : SliceClassifier) :
    interior s.region = {p | s.lo < inner ℝ s.normal p ∧ inner ℝ s.normal p < s.hi} := by
  rw [region, interior_inter, Plane3.interior_closedHalfspace, Plane3.interior_closedHalfspace]
  ext p
  simp only [Set.mem_inter_iff, Plane3.mem_openHalfspace, lowerPlane, upperPlane,
    inner_neg_left, neg_lt_neg_iff, Set.mem_ofPred_eq]

public theorem mem_interior_region {s : SliceClassifier} {p : Point3} :
    p ∈ interior s.region ↔ s.lo < inner ℝ s.normal p ∧ inner ℝ s.normal p < s.hi := by
  rw [interior_region]
  rfl

end SliceClassifier

/-- A wedge classifier in `ℝ³` defined as the intersection of two closed halfspaces. -/
@[ext]
public structure WedgeClassifier where
  /-- First bounding plane. -/
  h₁ : Plane3
  /-- Second bounding plane. -/
  h₂ : Plane3

namespace WedgeClassifier

/-- The closed wedge region `H₁⁺ ∩ H₂⁺`. -/
public def region (w : WedgeClassifier) : Set Point3 :=
  w.h₁.closedHalfspace ∩ w.h₂.closedHalfspace

public theorem mem_region {w : WedgeClassifier} {p : Point3} :
    p ∈ w.region ↔ w.h₁.offset ≤ inner ℝ w.h₁.normal p ∧ w.h₂.offset ≤ inner ℝ w.h₂.normal p := by
  rfl

/-- A wedge region is closed. -/
public theorem isClosed_region (w : WedgeClassifier) : IsClosed w.region :=
  w.h₁.isClosed_closedHalfspace.inter w.h₂.isClosed_closedHalfspace

/-- A wedge region is convex. -/
public theorem convex_region (w : WedgeClassifier) : Convex ℝ w.region :=
  w.h₁.convex_closedHalfspace.inter w.h₂.convex_closedHalfspace

/-- The topological interior of a wedge is the intersection of the two open halfspaces. -/
public theorem interior_region (w : WedgeClassifier) :
    interior w.region = w.h₁.openHalfspace ∩ w.h₂.openHalfspace := by
  rw [region, interior_inter, Plane3.interior_closedHalfspace, Plane3.interior_closedHalfspace]

public theorem mem_interior_region {w : WedgeClassifier} {p : Point3} :
    p ∈ interior w.region ↔
      w.h₁.offset < inner ℝ w.h₁.normal p ∧ w.h₂.offset < inner ℝ w.h₂.normal p := by
  rw [interior_region]
  rfl

end WedgeClassifier

/-- A diwedge (double-wedge) classifier in `ℝ³` formed by two opposing quadrants induced by two
planes whose closed halfspaces are distinct (excluding the trivial full-space degeneration). -/
@[ext]
public structure DiwedgeClassifier where
  /-- First bounding plane. -/
  h₁ : Plane3
  /-- Second bounding plane. -/
  h₂ : Plane3
  /-- Non-degeneracy: the two oriented closed halfspaces are distinct. -/
  halfspaces_ne : h₁.closedHalfspace ≠ h₂.closedHalfspace

namespace DiwedgeClassifier

/-- The closed diwedge region `(H₁⁺ ∩ H₂⁺) ∪ (H₁⁻ ∩ H₂⁻)`. -/
public def region (d : DiwedgeClassifier) : Set Point3 :=
  (d.h₁.closedHalfspace ∩ d.h₂.closedHalfspace) ∪
    (d.h₁.neg.closedHalfspace ∩ d.h₂.neg.closedHalfspace)

public theorem mem_region {d : DiwedgeClassifier} {p : Point3} :
    p ∈ d.region ↔
      (d.h₁.offset ≤ inner ℝ d.h₁.normal p ∧ d.h₂.offset ≤ inner ℝ d.h₂.normal p) ∨
      (inner ℝ d.h₁.normal p ≤ d.h₁.offset ∧ inner ℝ d.h₂.normal p ≤ d.h₂.offset) := by
  simp only [region, Set.mem_union, Set.mem_inter_iff, Plane3.mem_closedHalfspace,
    Plane3.neg_offset, Plane3.neg_normal, inner_neg_left, neg_le_neg_iff]

/-- A diwedge region is closed. -/
public theorem isClosed_region (d : DiwedgeClassifier) : IsClosed d.region :=
  (d.h₁.isClosed_closedHalfspace.inter d.h₂.isClosed_closedHalfspace).union
    (d.h₁.neg.isClosed_closedHalfspace.inter d.h₂.neg.isClosed_closedHalfspace)

/-- Helper: if a point `q` has strict opposite signs on `h₁` and `h₂`, it cannot lie in
`d.region`. -/
private theorem not_mem_region_of_opposite_signs {d : DiwedgeClassifier} {q : Point3}
    (h : (d.h₁.offset < inner ℝ d.h₁.normal q ∧ inner ℝ d.h₂.normal q < d.h₂.offset) ∨
      (inner ℝ d.h₁.normal q < d.h₁.offset ∧ d.h₂.offset < inner ℝ d.h₂.normal q)) :
    q ∉ d.region := by
  rw [mem_region]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rintro (⟨a, b⟩ | ⟨a, b⟩) <;> linarith
  · rintro (⟨a, b⟩ | ⟨a, b⟩) <;> linarith

/-- Helper: step from a point `p` with `⟪n_on, p⟫ = d_on` and `0 < sgn * (⟪n_off, p⟫ - d_off)`
along `-(sgn • δ • n_on)` to find a nearby vector `v` (`‖v‖ < ε`) giving strict opposite signs. -/
private theorem exists_small_step_on_off {n_on n_off p : Point3} {d_on d_off ε : ℝ}
    (hn : n_on ≠ 0) (hε : 0 < ε) (hon : inner ℝ n_on p = d_on)
    (hoff : d_off < inner ℝ n_off p) :
    ∃ v : Point3, ‖v‖ < ε ∧
      inner ℝ n_on (p + v) < d_on ∧ d_off < inner ℝ n_off (p + v) := by
  have hpos : 0 < ‖n_on‖ := norm_pos_iff.mpr hn
  have ha : 0 < inner ℝ n_off p - d_off := sub_pos.mpr hoff
  let δ : ℝ := min (ε / (2 * ‖n_on‖))
    ((inner ℝ n_off p - d_off) / (2 * (|inner ℝ n_off n_on| + 1)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨-(δ • n_on), ?_, ?_, ?_⟩
  · rw [norm_neg, norm_smul, Real.norm_of_nonneg hδ_pos.le]
    have hδ_le1 : δ ≤ ε / (2 * ‖n_on‖) := min_le_left _ _
    have : δ * ‖n_on‖ ≤ ε / 2 := by
      calc δ * ‖n_on‖ ≤ (ε / (2 * ‖n_on‖)) * ‖n_on‖ := by gcongr
        _ = ε / 2 := by field_simp [hpos.ne']
    linarith
  · rw [inner_add_right, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hon]
    have : 0 < δ * ‖n_on‖ ^ 2 := by positivity
    linarith
  · rw [inner_add_right, inner_neg_right, real_inner_smul_right]
    have hδ_le2 : δ ≤ (inner ℝ n_off p - d_off) / (2 * (|inner ℝ n_off n_on| + 1)) :=
      min_le_right _ _
    have h1 : inner ℝ n_off n_on ≤ |inner ℝ n_off n_on| + 1 := by
      linarith [le_abs_self (inner ℝ n_off n_on)]
    have h2 : δ * (|inner ℝ n_off n_on| + 1) ≤ (inner ℝ n_off p - d_off) / 2 := by
      have hpos' : (0 : ℝ) < |inner ℝ n_off n_on| + 1 := by positivity
      calc δ * (|inner ℝ n_off n_on| + 1)
          ≤ ((inner ℝ n_off p - d_off) / (2 * (|inner ℝ n_off n_on| + 1))) *
              (|inner ℝ n_off n_on| + 1) := by gcongr
        _ = (inner ℝ n_off p - d_off) / 2 := by field_simp [hpos'.ne']
    nlinarith

/-- The topological interior of a non-degenerate diwedge is the union of the two opposing
open quadrants. -/
public theorem interior_region (d : DiwedgeClassifier) :
    interior d.region =
      (d.h₁.openHalfspace ∩ d.h₂.openHalfspace) ∪
      (d.h₁.neg.openHalfspace ∩ d.h₂.neg.openHalfspace) := by
  apply Set.Subset.antisymm
  · intro p hp
    have hmem : p ∈ d.region := interior_subset hp
    by_contra hnot
    rcases Metric.isOpen_iff.mp isOpen_interior p hp with ⟨ε, hε, hball⟩
    have hstep : ∀ (v : Point3),
        (d.h₁.offset < inner ℝ d.h₁.normal (p + v) ∧
          inner ℝ d.h₂.normal (p + v) < d.h₂.offset) ∨
        (inner ℝ d.h₁.normal (p + v) < d.h₁.offset ∧
          d.h₂.offset < inner ℝ d.h₂.normal (p + v)) →
        ‖v‖ < ε → False := by
      intro v hv hnorm
      have hq_ball : p + v ∈ Metric.ball p ε := by
        rw [Metric.mem_ball, dist_eq_norm]
        simpa using hnorm
      exact not_mem_region_of_opposite_signs hv (interior_subset (hball hq_ball))
    set a₁ : ℝ := inner ℝ d.h₁.normal p - d.h₁.offset
    set a₂ : ℝ := inner ℝ d.h₂.normal p - d.h₂.offset
    have ha_case : a₁ = 0 ∨ a₂ = 0 := by
      rw [mem_region] at hmem
      simp only [Set.mem_union, Set.mem_inter_iff, Plane3.mem_openHalfspace, Plane3.neg_offset,
        Plane3.neg_normal, inner_neg_left, neg_lt_neg_iff, not_or, not_and] at hnot
      rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases lt_or_eq_of_le h1 with h1' | h1'
        · rcases lt_or_eq_of_le h2 with h2' | h2'
          · exact absurd h2' (hnot.1 h1')
          · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
      · rcases lt_or_eq_of_le h1 with h1' | h1'
        · rcases lt_or_eq_of_le h2 with h2' | h2'
          · exact absurd h2' (hnot.2 h1')
          · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
    rcases lt_trichotomy a₁ 0 with ha1_lt | ha1_eq | ha1_gt
    · have ha2_eq : a₂ = 0 := ha_case.resolve_left ha1_lt.ne
      rcases exists_small_step_on_off (n_on := -d.h₂.normal) (n_off := -d.h₁.normal)
        (d_on := -d.h₂.offset) (d_off := -d.h₁.offset) (neg_ne_zero.mpr d.h₂.normal_ne_zero) hε
        (by rw [inner_neg_left]; linarith) (by rw [inner_neg_left]; linarith) with ⟨v, hv, h2, h1⟩
      rw [inner_neg_left] at h1 h2
      exact hstep v (Or.inr ⟨by linarith, by linarith⟩) hv
    · rcases lt_trichotomy a₂ 0 with ha2_lt | ha2_eq | ha2_gt
      · rcases exists_small_step_on_off (n_on := -d.h₁.normal) (n_off := -d.h₂.normal)
          (d_on := -d.h₁.offset) (d_off := -d.h₂.offset) (neg_ne_zero.mpr d.h₁.normal_ne_zero) hε
          (by rw [inner_neg_left]; linarith) (by rw [inner_neg_left]; linarith) with ⟨v, hv, h1, h2⟩
        rw [inner_neg_left] at h1 h2
        exact hstep v (Or.inl ⟨by linarith, by linarith⟩) hv
      · have hex : ∃ v : Point3, 0 < inner ℝ d.h₁.normal v ∧ inner ℝ d.h₂.normal v < 0 := by
          by_cases hcr : cross3 d.h₁.normal d.h₂.normal = 0
          · rw [cross3_eq_zero_iff] at hcr
            rcases hcr with h0 | ⟨t, ht⟩
            · exact absurd h0 d.h₁.normal_ne_zero
            · rcases lt_trichotomy t 0 with ht_lt | rfl | ht_gt
              · refine ⟨d.h₁.normal, ?_, ?_⟩
                · rw [real_inner_self_eq_norm_sq]
                  exact sq_pos_of_pos (norm_pos_iff.mpr d.h₁.normal_ne_zero)
                · rw [ht, real_inner_smul_left, real_inner_self_eq_norm_sq]
                  have : 0 < ‖d.h₁.normal‖ ^ 2 :=
                    sq_pos_of_pos (norm_pos_iff.mpr d.h₁.normal_ne_zero)
                  nlinarith
              · simp only [zero_smul] at ht
                exact absurd ht d.h₂.normal_ne_zero
              · exfalso
                apply d.halfspaces_ne
                have hd2 : d.h₂.offset = t * d.h₁.offset := by
                  have h1 : inner ℝ d.h₁.normal p = d.h₁.offset := by linarith
                  have h2 : inner ℝ d.h₂.normal p = d.h₂.offset := by linarith
                  rw [← h2, ht, real_inner_smul_left, h1]
                have heq : d.h₂ = d.h₁.scale t ht_gt := by
                  ext <;> simp [Plane3.scale, ht, hd2]
                rw [heq, Plane3.scale_closedHalfspace]
          · let w : Point3 :=
              inner ℝ d.h₁.normal d.h₁.normal • d.h₂.normal -
                inner ℝ d.h₁.normal d.h₂.normal • d.h₁.normal
            have hw1 : inner ℝ d.h₁.normal w = 0 := by
              simp only [w, inner_sub_right, real_inner_smul_right]; ring
            have hw2 : 0 < inner ℝ d.h₂.normal w := by
              have heq : inner ℝ d.h₂.normal w =
                  inner ℝ (cross3 d.h₁.normal d.h₂.normal) (cross3 d.h₁.normal d.h₂.normal) := by
                rw [inner_cross3_self]
                simp only [w, inner_sub_right, real_inner_smul_right,
                  real_inner_comm d.h₂.normal d.h₁.normal]
                ring
              rw [heq, real_inner_self_eq_norm_sq]
              exact sq_pos_of_pos (norm_pos_iff.mpr hcr)
            let s : ℝ := inner ℝ d.h₂.normal w
            let v : Point3 := s • d.h₁.normal - (inner ℝ d.h₂.normal d.h₁.normal + 1) • w
            refine ⟨v, ?_, ?_⟩
            · simp only [v, inner_sub_right, real_inner_smul_right, hw1, mul_zero, sub_zero,
                real_inner_self_eq_norm_sq]
              exact mul_pos hw2 (sq_pos_of_pos (norm_pos_iff.mpr d.h₁.normal_ne_zero))
            · simp only [v, inner_sub_right, real_inner_smul_right]
              dsimp [s] at *; nlinarith
        rcases hex with ⟨v, hv1, hv2⟩
        let δ : ℝ := ε / (2 * (‖v‖ + 1))
        have hδ_pos : 0 < δ := by positivity
        apply hstep (δ • v)
        · left
          rw [inner_add_right, real_inner_smul_right, inner_add_right, real_inner_smul_right]
          constructor <;> nlinarith
        · rw [norm_smul, Real.norm_of_nonneg hδ_pos.le]
          have hpos' : (0 : ℝ) < ‖v‖ + 1 := by positivity
          have : δ * ‖v‖ < δ * (‖v‖ + 1) := by nlinarith
          have hcalc : δ * (‖v‖ + 1) = ε / 2 := by dsimp [δ]; field_simp [hpos'.ne']
          linarith
      · rcases exists_small_step_on_off (n_on := d.h₁.normal) (n_off := d.h₂.normal)
          (d_on := d.h₁.offset) (d_off := d.h₂.offset) d.h₁.normal_ne_zero hε
          (by linarith) (by linarith) with ⟨v, hv, h1, h2⟩
        exact hstep v (Or.inr ⟨h1, h2⟩) hv
    · have ha2_eq : a₂ = 0 := ha_case.resolve_left ha1_gt.ne'
      rcases exists_small_step_on_off (n_on := d.h₂.normal) (n_off := d.h₁.normal)
        (d_on := d.h₂.offset) (d_off := d.h₁.offset) d.h₂.normal_ne_zero hε
        (by linarith) (by linarith) with ⟨v, hv, h2, h1⟩
      exact hstep v (Or.inl ⟨h1, h2⟩) hv
  · apply interior_maximal
    · rintro p (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rw [Plane3.mem_openHalfspace] at h1 h2
        exact Or.inl ⟨le_of_lt h1, le_of_lt h2⟩
      · rw [Plane3.mem_openHalfspace] at h1 h2
        exact Or.inr ⟨le_of_lt h1, le_of_lt h2⟩
    · exact (d.h₁.isOpen_openHalfspace.inter d.h₂.isOpen_openHalfspace).union
        (d.h₁.neg.isOpen_openHalfspace.inter d.h₂.neg.isOpen_openHalfspace)

public theorem mem_interior_region {d : DiwedgeClassifier} {p : Point3} :
    p ∈ interior d.region ↔
      (d.h₁.offset < inner ℝ d.h₁.normal p ∧ d.h₂.offset < inner ℝ d.h₂.normal p) ∨
      (inner ℝ d.h₁.normal p < d.h₁.offset ∧ inner ℝ d.h₂.normal p < d.h₂.offset) := by
  rw [interior_region]
  simp only [Set.mem_union, Set.mem_inter_iff, Plane3.mem_openHalfspace, Plane3.neg_offset,
    Plane3.neg_normal, inner_neg_left, neg_lt_neg_iff]

end DiwedgeClassifier

/-! ## Outliers and Classifier Optimality -/

/-- Number of red outliers `k_R`: red points in the topological interior of `W` (`main.tex:141`). -/
public noncomputable def redOutliers (R : Finset Point3) (W : Set Point3) : ℕ := by
  classical exact (R.filter (· ∈ interior W)).card

/-- Number of blue outliers `k_B`: blue points not contained in `W` (`main.tex:142`). -/
public noncomputable def blueOutliers (B : Finset Point3) (W : Set Point3) : ℕ := by
  classical exact (B.filter (· ∉ W)).card

/-- Total number of outliers `k = k_R + k_B` (`main.tex:144`). -/
public noncomputable def totalOutliers (R B : Finset Point3) (W : Set Point3) : ℕ :=
  redOutliers R W + blueOutliers B W

/-- For any closed region `W`, `p ∉ W` coincides with `p ∈ interior Wᶜ` (`main.tex:142`). -/
public theorem notMem_iff_mem_interior_compl {W : Set Point3} (hW : IsClosed W) (p : Point3) :
    p ∉ W ↔ p ∈ interior Wᶜ := by
  rw [hW.isOpen_compl.interior_eq]
  rfl

/-- `redOutliers R W = 0` iff no red point lies in `interior W`. -/
public theorem redOutliers_eq_zero_iff {R : Finset Point3} {W : Set Point3} :
    redOutliers R W = 0 ↔ ∀ r ∈ R, r ∉ interior W := by
  classical
  simp [redOutliers, Finset.filter_eq_empty_iff]

/-- `blueOutliers B W = 0` iff every blue point belongs to `W`. -/
public theorem blueOutliers_eq_zero_iff {B : Finset Point3} {W : Set Point3} :
    blueOutliers B W = 0 ↔ ∀ b ∈ B, b ∈ W := by
  classical
  simp [blueOutliers, Finset.filter_eq_empty_iff]

/-- Monotonicity of `redOutliers` when `interior W₁ ⊆ interior W₂`. -/
public theorem redOutliers_le_of_subset {R : Finset Point3} {W₁ W₂ : Set Point3}
    (h : ∀ r ∈ R, r ∈ interior W₁ → r ∈ interior W₂) :
    redOutliers R W₁ ≤ redOutliers R W₂ := by
  classical
  unfold redOutliers
  apply Finset.card_le_card
  intro r hr
  simp only [Finset.mem_filter] at hr ⊢
  exact ⟨hr.1, h r hr.1 hr.2⟩

/-- Monotonicity of `blueOutliers` when `B ∩ W₂ ⊆ B ∩ W₁`. -/
public theorem blueOutliers_le_of_subset {B : Finset Point3} {W₁ W₂ : Set Point3}
    (h : ∀ b ∈ B, b ∈ W₂ → b ∈ W₁) :
    blueOutliers B W₁ ≤ blueOutliers B W₂ := by
  classical
  unfold blueOutliers
  apply Finset.card_le_card
  intro b hb
  simp only [Finset.mem_filter] at hb ⊢
  exact ⟨hb.1, fun hb2 ↦ hb.2 (h b hb.1 hb2)⟩

/-- Monotonicity of `totalOutliers` from pointwise preservation of non-outliers. -/
public theorem totalOutliers_le_of_subset {R B : Finset Point3} {W₁ W₂ : Set Point3}
    (hR : ∀ r ∈ R, r ∈ interior W₁ → r ∈ interior W₂)
    (hB : ∀ b ∈ B, b ∈ W₂ → b ∈ W₁) :
    totalOutliers R B W₁ ≤ totalOutliers R B W₂ :=
  Nat.add_le_add (redOutliers_le_of_subset hR) (blueOutliers_le_of_subset hB)

/-- Number of points of `P` lying on the plane `h`. -/
public noncomputable def onPlaneCount (P : Finset Point3) (h : Plane3) : ℕ := by
  classical exact (P.filter (· ∈ h.planeSet)).card

public theorem three_le_onPlaneCount {P : Finset Point3} {h : Plane3} {p₁ p₂ p₃ : Point3}
    (hp₁ : p₁ ∈ P) (hp₂ : p₂ ∈ P) (hp₃ : p₃ ∈ P)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (hon₁ : p₁ ∈ h.planeSet) (hon₂ : p₂ ∈ h.planeSet) (hon₃ : p₃ ∈ h.planeSet) :
    3 ≤ onPlaneCount P h := by
  classical
  unfold onPlaneCount
  have hsub : ({p₁, p₂, p₃} : Finset Point3) ⊆ P.filter (· ∈ h.planeSet) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hp₁, hon₁⟩
    · exact Finset.mem_filter.mpr ⟨hp₂, hon₂⟩
    · exact Finset.mem_filter.mpr ⟨hp₃, hon₃⟩
  have hcard3 : ({p₁, p₂, p₃} : Finset Point3).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h23]
    · simp [h12, h13]
  exact hcard3 ▸ Finset.card_le_card hsub

public theorem two_le_onPlaneCount {P : Finset Point3} {h : Plane3} {p₁ p₂ : Point3}
    (hp₁ : p₁ ∈ P) (hp₂ : p₂ ∈ P) (h12 : p₁ ≠ p₂)
    (hon₁ : p₁ ∈ h.planeSet) (hon₂ : p₂ ∈ h.planeSet) :
    2 ≤ onPlaneCount P h := by
  classical
  unfold onPlaneCount
  have hsub : ({p₁, p₂} : Finset Point3) ⊆ P.filter (· ∈ h.planeSet) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hp₁, hon₁⟩
    · exact Finset.mem_filter.mpr ⟨hp₂, hon₂⟩
  have hcard2 : ({p₁, p₂} : Finset Point3).card = 2 := by
    rw [Finset.card_insert_of_notMem, Finset.card_singleton]
    simp [h12]
  exact hcard2 ▸ Finset.card_le_card hsub

public theorem onPlaneCount_eq_card_of_forall {P : Finset Point3} {h : Plane3}
    (hall : ∀ p ∈ P, p ∈ h.planeSet) :
    onPlaneCount P h = P.card := by
  classical
  unfold onPlaneCount
  rw [Finset.filter_true_of_mem hall]

public theorem exists_two_of_two_le_onPlaneCount {P : Finset Point3} {h : Plane3}
    (h2 : 2 ≤ onPlaneCount P h) :
    ∃ p₁ ∈ P, ∃ p₂ ∈ P, p₁ ≠ p₂ ∧ p₁ ∈ h.planeSet ∧ p₂ ∈ h.planeSet := by
  classical
  unfold onPlaneCount at h2
  have h1lt : 1 < (P.filter (· ∈ h.planeSet)).card := by omega
  rcases Finset.one_lt_card.mp h1lt with ⟨p₁, hp₁, p₂, hp₂, hne⟩
  have h1 := Finset.mem_filter.mp hp₁
  have h2' := Finset.mem_filter.mp hp₂
  exact ⟨p₁, h1.1, p₂, h2'.1, hne, h1.2, h2'.2⟩

public theorem redOutliers_toFinset_eq_countP {R : List Point3} (hR : R.Nodup)
    (W : Set Point3) (p : Point3 → Bool)
    (hp : ∀ r ∈ R, (p r = true) ↔ r ∈ interior W) :
    redOutliers R.toFinset W = R.countP p := by
  classical
  unfold redOutliers
  rw [List.countP_eq_length_filter]
  have hnodup : (R.filter p).Nodup := hR.filter p
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext r
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter]
  constructor
  · rintro ⟨hr, hmem⟩
    exact ⟨hr, (hp r hr).mpr hmem⟩
  · rintro ⟨hr, hpr⟩
    exact ⟨hr, (hp r hr).mp hpr⟩

public theorem blueOutliers_toFinset_eq_countP {B : List Point3} (hB : B.Nodup)
    (W : Set Point3) (p : Point3 → Bool)
    (hp : ∀ b ∈ B, (p b = true) ↔ b ∉ W) :
    blueOutliers B.toFinset W = B.countP p := by
  classical
  unfold blueOutliers
  rw [List.countP_eq_length_filter]
  have hnodup : (B.filter p).Nodup := hB.filter p
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext b
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter]
  constructor
  · rintro ⟨hb, hmem⟩
    exact ⟨hb, (hp b hb).mpr hmem⟩
  · rintro ⟨hb, hpb⟩
    exact ⟨hb, (hp b hb).mp hpb⟩

public theorem totalOutliers_eq_add (R B : Finset Point3) (W : Set Point3) :
    totalOutliers R B W = redOutliers R W + blueOutliers B W := by rfl

public theorem redOutliers_singleton_of_mem {r : Point3} {W : Set Point3}
    (hr : r ∈ interior W) : redOutliers {r} W = 1 := by
  classical
  unfold redOutliers
  rw [Finset.filter_true_of_mem (by intro x hx; rw [Finset.mem_singleton.mp hx]; exact hr),
    Finset.card_singleton]

/-- The three outlier minimization modes (`main.tex:144`):
`red` minimizes `k_R` subject to `k_B = 0`, `blue` minimizes `k_B` subject to `k_R = 0`, and
`both` minimizes `k = k_R + k_B`. -/
public inductive OutlierMode : Type where
  /-- Minimize `k_R` subject to `k_B = 0`. -/
  | red
  /-- Minimize `k_B` subject to `k_R = 0`. -/
  | blue
  /-- Minimize total outliers `k = k_R + k_B`. -/
  | both
  deriving DecidableEq

/-- Feasibility constraint of an `OutlierMode` on a candidate region `W`. -/
public def IsFeasibleFor (mode : OutlierMode) (R B : Finset Point3) (W : Set Point3) : Prop :=
  match mode with
  | .red => blueOutliers B W = 0
  | .blue => redOutliers R W = 0
  | .both => True

@[simp] public theorem isFeasibleFor_red (R B : Finset Point3) (W : Set Point3) :
    IsFeasibleFor .red R B W ↔ blueOutliers B W = 0 := by rfl

@[simp] public theorem isFeasibleFor_blue (R B : Finset Point3) (W : Set Point3) :
    IsFeasibleFor .blue R B W ↔ redOutliers R W = 0 := by rfl

@[simp] public theorem isFeasibleFor_both (R B : Finset Point3) (W : Set Point3) :
    IsFeasibleFor .both R B W ↔ True := by rfl

/-- Objective score minimized by an `OutlierMode`. -/
public noncomputable def outlierScore (mode : OutlierMode) (R B : Finset Point3)
    (W : Set Point3) : ℕ :=
  match mode with
  | .red => redOutliers R W
  | .blue => blueOutliers B W
  | .both => totalOutliers R B W

@[simp] public theorem outlierScore_red (R B : Finset Point3) (W : Set Point3) :
    outlierScore .red R B W = redOutliers R W := by rfl

@[simp] public theorem outlierScore_blue (R B : Finset Point3) (W : Set Point3) :
    outlierScore .blue R B W = blueOutliers B W := by rfl

@[simp] public theorem outlierScore_both (R B : Finset Point3) (W : Set Point3) :
    outlierScore .both R B W = totalOutliers R B W := by rfl

/-- A classifier `c : C` with region map `reg : C → Set Point3` is optimal for `(mode, R, B)` if
it is feasible and achieves the minimum `outlierScore` among all feasible classifiers in `C`. -/
public def IsOptimalClassifier {C : Type*} (reg : C → Set Point3) (mode : OutlierMode)
    (R B : Finset Point3) (c : C) : Prop :=
  IsFeasibleFor mode R B (reg c) ∧
    ∀ c' : C, IsFeasibleFor mode R B (reg c') →
      outlierScore mode R B (reg c) ≤ outlierScore mode R B (reg c')

public theorem isOptimalClassifier_iff {C : Type*} {reg : C → Set Point3} {mode : OutlierMode}
    {R B : Finset Point3} {c : C} :
    IsOptimalClassifier reg mode R B c ↔
      IsFeasibleFor mode R B (reg c) ∧
        ∀ c' : C, IsFeasibleFor mode R B (reg c') →
          outlierScore mode R B (reg c) ≤ outlierScore mode R B (reg c') := by rfl

public theorem IsOptimalClassifier.feasible {C : Type*} {reg : C → Set Point3}
    {mode : OutlierMode} {R B : Finset Point3} {c : C}
    (hopt : IsOptimalClassifier reg mode R B c) :
    IsFeasibleFor mode R B (reg c) := hopt.1

public theorem IsOptimalClassifier.le_of_feasible {C : Type*} {reg : C → Set Point3}
    {mode : OutlierMode} {R B : Finset Point3} {c : C}
    (hopt : IsOptimalClassifier reg mode R B c) (c' : C)
    (hc' : IsFeasibleFor mode R B (reg c')) :
    outlierScore mode R B (reg c) ≤ outlierScore mode R B (reg c') := hopt.2 c' hc'

/-- If `W₁` has no more red outliers and no more blue outliers than `W₂`, then feasibility and
optimality transfer from `W₂` to `W₁`. -/
public theorem isOptimalClassifier_of_le {C : Type*} {reg : C → Set Point3} {mode : OutlierMode}
    {R B : Finset Point3} {c₁ c₂ : C} (hopt : IsOptimalClassifier reg mode R B c₂)
    (hR : redOutliers R (reg c₁) ≤ redOutliers R (reg c₂))
    (hB : blueOutliers B (reg c₁) ≤ blueOutliers B (reg c₂)) :
    IsOptimalClassifier reg mode R B c₁ := by
  rcases hopt with ⟨hfeas, hmin⟩
  cases mode with
  | red =>
    refine ⟨Nat.eq_zero_of_le_zero (hB.trans hfeas.le), fun c' hc' ↦ hR.trans (hmin c' hc')⟩
  | blue =>
    refine ⟨Nat.eq_zero_of_le_zero (hR.trans hfeas.le), fun c' hc' ↦ hB.trans (hmin c' hc')⟩
  | both =>
    exact ⟨trivial, fun c' hc' ↦ (Nat.add_le_add hR hB).trans (hmin c' hc')⟩

/-- Every classifier family admitting at least one feasible classifier admits an optimal one. -/
public theorem exists_optimalClassifier {α : Type*} (region : α → Set Point3)
    (mode : OutlierMode) (R B : Finset Point3)
    (hfeas : ∃ c : α, IsFeasibleFor mode R B (region c)) :
    ∃ c : α, IsOptimalClassifier region mode R B c := by
  classical
  let S : Set ℕ := {k | ∃ c : α, IsFeasibleFor mode R B (region c) ∧
    outlierScore mode R B (region c) = k}
  have hS : S.Nonempty := by
    rcases hfeas with ⟨c, hc⟩
    exact ⟨outlierScore mode R B (region c), c, hc, rfl⟩
  let k := Nat.find hS
  rcases Nat.find_spec hS with ⟨c, hc, hck⟩
  refine ⟨c, hc, fun c' hc' ↦ ?_⟩
  rw [hck]
  exact Nat.find_min' hS ⟨c', hc', rfl⟩

/-! ## Point-Plane Duality and Envelopes (Section 2.1, `main.tex:483-491`) -/

/-- A non-vertical plane `z = a x + b y + c` in `ℝ³`. -/
@[ext]
public structure NonVerticalPlane where
  /-- Slope `a` in `x`. -/
  a : ℝ
  /-- Slope `b` in `y`. -/
  b : ℝ
  /-- Intercept `c`. -/
  c : ℝ

namespace NonVerticalPlane

/-- Evaluate the height `z = a x + b y + c` of a non-vertical plane at `(x, y)`. -/
public def eval (h : NonVerticalPlane) (x y : ℝ) : ℝ :=
  h.a * x + h.b * y + h.c

public theorem eval_eq (h : NonVerticalPlane) (x y : ℝ) :
    h.eval x y = h.a * x + h.b * y + h.c := by rfl

/-- Convert `z = a x + b y + c` to the oriented plane whose closed halfspace is
`{p | p 2 ≥ a p 0 + b p 1 + c}` ("above `h`"). -/
public def toPlane3Above (h : NonVerticalPlane) : Plane3 where
  normal := mkPoint3 (-h.a) (-h.b) 1
  offset := h.c
  normal_ne_zero := (mkPoint3_ne_zero_iff _ _ _).mpr (Or.inr (Or.inr one_ne_zero))

/-- Convert `z = a x + b y + c` to the oriented plane whose closed halfspace is
`{p | p 2 ≤ a p 0 + b p 1 + c}` ("below `h`"). -/
public def toPlane3Below (h : NonVerticalPlane) : Plane3 :=
  h.toPlane3Above.neg

public theorem mem_toPlane3Above_closedHalfspace {h : NonVerticalPlane} {p : Point3} :
    p ∈ h.toPlane3Above.closedHalfspace ↔ h.eval (p 0) (p 1) ≤ p 2 := by
  simp only [Plane3.mem_closedHalfspace, toPlane3Above, inner_mkPoint3, eval]
  constructor <;> intro hp <;> linarith

public theorem mem_toPlane3Above_openHalfspace {h : NonVerticalPlane} {p : Point3} :
    p ∈ h.toPlane3Above.openHalfspace ↔ h.eval (p 0) (p 1) < p 2 := by
  simp only [Plane3.mem_openHalfspace, toPlane3Above, inner_mkPoint3, eval]
  constructor <;> intro hp <;> linarith

public theorem mem_toPlane3Above_planeSet {h : NonVerticalPlane} {p : Point3} :
    p ∈ h.toPlane3Above.planeSet ↔ h.eval (p 0) (p 1) = p 2 := by
  simp only [Plane3.mem_planeSet, toPlane3Above, inner_mkPoint3, eval]
  constructor <;> intro hp <;> linarith

public theorem mem_toPlane3Below_closedHalfspace {h : NonVerticalPlane} {p : Point3} :
    p ∈ h.toPlane3Below.closedHalfspace ↔ p 2 ≤ h.eval (p 0) (p 1) := by
  simp only [toPlane3Below, Plane3.mem_neg_closedHalfspace, toPlane3Above, inner_mkPoint3, eval]
  constructor <;> intro hp <;> linarith

public theorem mem_toPlane3Below_openHalfspace {h : NonVerticalPlane} {p : Point3} :
    p ∈ h.toPlane3Below.openHalfspace ↔ p 2 < h.eval (p 0) (p 1) := by
  simp only [toPlane3Below, Plane3.mem_neg_openHalfspace, toPlane3Above, inner_mkPoint3, eval]
  constructor <;> intro hp <;> linarith

/-- Dual point `h* = (a, b, -c)` of a non-vertical plane `h : z = a x + b y + c`
(`main.tex:484`). -/
public def dualPoint (h : NonVerticalPlane) : Point3 :=
  mkPoint3 h.a h.b (-h.c)

@[simp] public theorem dualPoint_zero (h : NonVerticalPlane) : h.dualPoint 0 = h.a := by rfl

@[simp] public theorem dualPoint_one (h : NonVerticalPlane) : h.dualPoint 1 = h.b := by rfl

@[simp] public theorem dualPoint_two (h : NonVerticalPlane) : h.dualPoint 2 = -h.c := by rfl

/-- Recover the primal non-vertical plane from a dual point `q = (x*, y*, z*)`. -/
public def ofDualPoint (q : Point3) : NonVerticalPlane where
  a := q 0
  b := q 1
  c := -q 2

@[simp] public theorem dualPoint_ofDualPoint (q : Point3) :
    (ofDualPoint q).dualPoint = q := by
  apply point3_ext <;> simp [ofDualPoint, dualPoint]

@[simp] public theorem ofDualPoint_dualPoint (h : NonVerticalPlane) :
    ofDualPoint h.dualPoint = h := by
  ext <;> simp [ofDualPoint, dualPoint]

end NonVerticalPlane

/-- Height of the dual plane `p* : z = p₀ x + p₁ y - p₂` at `(x, y)` (`main.tex:483`). -/
public def dualPlaneEval (p : Point3) (x y : ℝ) : ℝ :=
  p 0 * x + p 1 * y - p 2

public theorem dualPlaneEval_eq (p : Point3) (x y : ℝ) :
    dualPlaneEval p x y = p 0 * x + p 1 * y - p 2 := by rfl

/-- Point-plane duality (`main.tex:485-486`): primal point `p` lies strictly above `h` iff
dual plane `p*` lies strictly below dual point `h*`. -/
public theorem primal_above_iff_dual_below (p : Point3) (h : NonVerticalPlane) :
    h.eval (p 0) (p 1) < p 2 ↔
      dualPlaneEval p (h.dualPoint 0) (h.dualPoint 1) < h.dualPoint 2 := by
  simp only [NonVerticalPlane.eval, dualPlaneEval, NonVerticalPlane.dualPoint_zero,
    NonVerticalPlane.dualPoint_one, NonVerticalPlane.dualPoint_two]
  constructor <;> intro hp <;> linarith

/-- Point-plane duality (weak inequality): `p` lies on or above `h` iff `p*` lies on or below
`h*`. -/
public theorem primal_ge_iff_dual_le (p : Point3) (h : NonVerticalPlane) :
    h.eval (p 0) (p 1) ≤ p 2 ↔
      dualPlaneEval p (h.dualPoint 0) (h.dualPoint 1) ≤ h.dualPoint 2 := by
  simp only [NonVerticalPlane.eval, dualPlaneEval, NonVerticalPlane.dualPoint_zero,
    NonVerticalPlane.dualPoint_one, NonVerticalPlane.dualPoint_two]
  constructor <;> intro hp <;> linarith

/-- Point-plane duality (incidence): `p` lies on `h` iff `h*` lies on `p*`. -/
public theorem primal_on_iff_dual_on (p : Point3) (h : NonVerticalPlane) :
    h.eval (p 0) (p 1) = p 2 ↔
      dualPlaneEval p (h.dualPoint 0) (h.dualPoint 1) = h.dualPoint 2 := by
  simp only [NonVerticalPlane.eval, dualPlaneEval, NonVerticalPlane.dualPoint_zero,
    NonVerticalPlane.dualPoint_one, NonVerticalPlane.dualPoint_two]
  constructor <;> intro hp <;> linarith

/-- Point-plane duality (below): `p` lies strictly below `h` iff `p*` lies strictly above `h*`. -/
public theorem primal_below_iff_dual_above (p : Point3) (h : NonVerticalPlane) :
    p 2 < h.eval (p 0) (p 1) ↔
      h.dualPoint 2 < dualPlaneEval p (h.dualPoint 0) (h.dualPoint 1) := by
  simp only [NonVerticalPlane.eval, dualPlaneEval, NonVerticalPlane.dualPoint_zero,
    NonVerticalPlane.dualPoint_one, NonVerticalPlane.dualPoint_two]
  constructor <;> intro hp <;> linarith

/-- Upper envelope `U(P*)` evaluated at `(x, y)` (`main.tex:489`). -/
public noncomputable def upperEnvelope (P : Finset Point3) (hP : P.Nonempty) (x y : ℝ) : ℝ :=
  P.sup' hP (fun p ↦ dualPlaneEval p x y)

/-- Lower envelope `L(P*)` evaluated at `(x, y)` (`main.tex:489`). -/
public noncomputable def lowerEnvelope (P : Finset Point3) (hP : P.Nonempty) (x y : ℝ) : ℝ :=
  P.inf' hP (fun p ↦ dualPlaneEval p x y)

public theorem lowerEnvelope_le_upperEnvelope (P : Finset Point3) (hP : P.Nonempty) (x y : ℝ) :
    lowerEnvelope P hP x y ≤ upperEnvelope P hP x y := by
  rcases hP with ⟨p, hp⟩
  exact (Finset.inf'_le _ hp).trans (Finset.le_sup' (fun q ↦ dualPlaneEval q x y) hp)

public theorem upperEnvelope_le_iff {P : Finset Point3} {hP : P.Nonempty} {x y z : ℝ} :
    upperEnvelope P hP x y ≤ z ↔ ∀ p ∈ P, dualPlaneEval p x y ≤ z :=
  Finset.sup'_le_iff hP (fun p ↦ dualPlaneEval p x y)

public theorem le_lowerEnvelope_iff {P : Finset Point3} {hP : P.Nonempty} {x y z : ℝ} :
    z ≤ lowerEnvelope P hP x y ↔ ∀ p ∈ P, z ≤ dualPlaneEval p x y :=
  Finset.le_inf'_iff hP (fun p ↦ dualPlaneEval p x y)

public theorem dualPlaneEval_le_upperEnvelope {P : Finset Point3} (hP : P.Nonempty)
    {p : Point3} (hp : p ∈ P) (x y : ℝ) :
    dualPlaneEval p x y ≤ upperEnvelope P hP x y :=
  Finset.le_sup' (fun q ↦ dualPlaneEval q x y) hp

public theorem lowerEnvelope_le_dualPlaneEval {P : Finset Point3} (hP : P.Nonempty)
    {p : Point3} (hp : p ∈ P) (x y : ℝ) :
    lowerEnvelope P hP x y ≤ dualPlaneEval p x y :=
  Finset.inf'_le (fun q ↦ dualPlaneEval q x y) hp

/-- The closed vertical dual segment `[(x, y, z₁), (x, y, z₂)]` lies inside a closed cell of the
arrangement `A(R*)` iff no dual plane `r*` (`r ∈ R`) strictly separates its endpoints
(`main.tex:742,746`). -/
public def InRedCell (R : Finset Point3) (q₁ q₂ : Point3) : Prop :=
  ∀ r ∈ R,
    (dualPlaneEval r (q₁ 0) (q₁ 1) ≤ q₁ 2 ∧ dualPlaneEval r (q₂ 0) (q₂ 1) ≤ q₂ 2) ∨
    (q₁ 2 ≤ dualPlaneEval r (q₁ 0) (q₁ 1) ∧ q₂ 2 ≤ dualPlaneEval r (q₂ 0) (q₂ 1))

public theorem inRedCell_iff {R : Finset Point3} {q₁ q₂ : Point3} :
    InRedCell R q₁ q₂ ↔
      ∀ r ∈ R,
        (dualPlaneEval r (q₁ 0) (q₁ 1) ≤ q₁ 2 ∧ dualPlaneEval r (q₂ 0) (q₂ 1) ≤ q₂ 2) ∨
        (q₁ 2 ≤ dualPlaneEval r (q₁ 0) (q₁ 1) ∧ q₂ 2 ≤ dualPlaneEval r (q₂ 0) (q₂ 1)) := by rfl

/-- A dual point `q` lies on the surface (boundary) of a cell of `A(R*)` iff `q` lies on at least
one red dual plane `r*` (`r ∈ R`). -/
public def OnRedPlane (R : Finset Point3) (q : Point3) : Prop :=
  ∃ r ∈ R, dualPlaneEval r (q 0) (q 1) = q 2

public theorem onRedPlane_iff {R : Finset Point3} {q : Point3} :
    OnRedPlane R q ↔ ∃ r ∈ R, dualPlaneEval r (q 0) (q 1) = q 2 := by rfl

/-- Construct a non-vertical slice `lo ≤ p 2 - a p 0 - b p 1 ≤ hi` from slope `(a, b)` and dual
vertical endpoints `z_lo ≤ z_hi` (so primal offsets are `-z_hi ≤ -z_lo`). -/
public def sliceOfDualSegment (a b z_lo z_hi : ℝ) (hz : z_lo ≤ z_hi) : SliceClassifier where
  normal := mkPoint3 (-a) (-b) 1
  lo := -z_hi
  hi := -z_lo
  lo_le_hi := neg_le_neg hz
  normal_ne_zero := (mkPoint3_ne_zero_iff _ _ _).mpr (Or.inr (Or.inr one_ne_zero))

/-- Membership in `sliceOfDualSegment a b z_lo z_hi` corresponds to the dual plane `p*`
intersecting the vertical dual segment `[z_lo, z_hi]` at `(a, b)` (`main.tex:691`). -/
public theorem mem_sliceOfDualSegment_iff {a b z_lo z_hi : ℝ} (hz : z_lo ≤ z_hi) (p : Point3) :
    p ∈ (sliceOfDualSegment a b z_lo z_hi hz).region ↔
      z_lo ≤ dualPlaneEval p a b ∧ dualPlaneEval p a b ≤ z_hi := by
  rw [SliceClassifier.mem_region]
  simp only [sliceOfDualSegment, inner_mkPoint3, dualPlaneEval]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Membership in the interior of `sliceOfDualSegment a b z_lo z_hi` corresponds to `p*`
strictly intersecting the open vertical segment `(z_lo, z_hi)` at `(a, b)`. -/
public theorem mem_interior_sliceOfDualSegment_iff {a b z_lo z_hi : ℝ} (hz : z_lo ≤ z_hi)
    (p : Point3) :
    p ∈ interior (sliceOfDualSegment a b z_lo z_hi hz).region ↔
      z_lo < dualPlaneEval p a b ∧ dualPlaneEval p a b < z_hi := by
  rw [SliceClassifier.mem_interior_region]
  simp only [sliceOfDualSegment, inner_mkPoint3, dualPlaneEval]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-! ## Step-Counted Real-RAM `TimeM ℕ` Combinators (via `Cslib.Algorithms.Lean.TimeM`) -/

/-- Execute a unit/constant-cost Real-RAM step returning `x` and charging `c` ticks. -/
public def stepT {α : Type} (c : ℕ) (x : α) : TimeM ℕ α := do
  TimeM.tick c
  pure x

@[simp] public theorem ret_stepT {α : Type} (c : ℕ) (x : α) : (stepT c x).ret = x := by
  simp [stepT]

@[simp] public theorem time_stepT {α : Type} (c : ℕ) (x : α) : (stepT c x).time = c := by
  simp [stepT]

/-- Step-counted map over a list, charging `1` loop tick per element plus the body cost. -/
public def mapT {α β : Type} (f : α → TimeM ℕ β) : List α → TimeM ℕ (List β)
  | [] => stepT 1 []
  | x :: xs => do
    TimeM.tick 1
    let y ← f x
    let ys ← mapT f xs
    pure (y :: ys)

public theorem ret_mapT {α β : Type} (f : α → TimeM ℕ β) (xs : List α) :
    (mapT f xs).ret = xs.map (fun x ↦ (f x).ret) := by
  induction xs with
  | nil => simp [mapT]
  | cons x xs ih =>
    simp [mapT, ih]

public theorem time_mapT_le {α β : Type} (f : α → TimeM ℕ β) (B : ℕ)
    (hf : ∀ x, (f x).time ≤ B) (xs : List α) :
    (mapT f xs).time ≤ xs.length * (B + 1) + 1 := by
  induction xs with
  | nil => simp [mapT]
  | cons x xs ih =>
    simp only [mapT, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero, List.length_cons]
    have hx := hf x
    linarith

/-- Step-counted left fold over a list, charging `1` tick per iteration plus the body cost. -/
public def foldlT {α β : Type} (f : β → α → TimeM ℕ β) (init : β) : List α → TimeM ℕ β
  | [] => stepT 1 init
  | x :: xs => do
    TimeM.tick 1
    let acc ← f init x
    foldlT f acc xs

public theorem ret_foldlT {α β : Type} (f : β → α → TimeM ℕ β) (init : β) (xs : List α) :
    (foldlT f init xs).ret = xs.foldl (fun b a ↦ (f b a).ret) init := by
  induction xs generalizing init with
  | nil => simp [foldlT]
  | cons x xs ih =>
    simp [foldlT, ih]

public theorem time_foldlT_le {α β : Type} (f : β → α → TimeM ℕ β) (B : ℕ)
    (hf : ∀ b a, (f b a).time ≤ B) (init : β) (xs : List α) :
    (foldlT f init xs).time ≤ xs.length * (B + 1) + 1 := by
  induction xs generalizing init with
  | nil => simp [foldlT]
  | cons x xs ih =>
    simp only [foldlT, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    have hx := hf init x
    have hxs := ih (f init x).ret
    linarith

/-- Step-counted flatMap over a list, charging `1` tick per outer element plus inner body cost
and output list append cost. -/
public def flatMapT {α β : Type} (f : α → TimeM ℕ (List β)) : List α → TimeM ℕ (List β)
  | [] => stepT 1 []
  | x :: xs => do
    TimeM.tick 1
    let ys ← f x
    let rest ← flatMapT f xs
    TimeM.tick ys.length
    pure (ys ++ rest)

public theorem ret_flatMapT {α β : Type} (f : α → TimeM ℕ (List β)) (xs : List α) :
    (flatMapT f xs).ret = xs.flatMap (fun x ↦ (f x).ret) := by
  induction xs with
  | nil => simp [flatMapT]
  | cons x xs ih =>
    simp [flatMapT, ih]

public theorem time_flatMapT_le {α β : Type} (f : α → TimeM ℕ (List β)) (B L : ℕ)
    (hf : ∀ x, (f x).time ≤ B) (hL : ∀ x, (f x).ret.length ≤ L) (xs : List α) :
    (flatMapT f xs).time ≤ xs.length * (B + L + 1) + 1 := by
  induction xs with
  | nil => simp [flatMapT]
  | cons x xs ih =>
    simp only [flatMapT, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
      List.length_cons]
    have hx := hf x
    have hlx := hL x
    linarith

/-- Step-counted filter over a list. -/
public def filterT {α : Type} (p : α → TimeM ℕ Bool) : List α → TimeM ℕ (List α)
  | [] => stepT 1 []
  | x :: xs => do
    TimeM.tick 1
    let b ← p x
    let rest ← filterT p xs
    pure (if b then x :: rest else rest)

public theorem ret_filterT {α : Type} (p : α → TimeM ℕ Bool) (xs : List α) :
    (filterT p xs).ret = xs.filter (fun x ↦ (p x).ret) := by
  induction xs with
  | nil => simp [filterT]
  | cons x xs ih =>
    simp only [filterT, TimeM.ret_bind, TimeM.ret_pure, ih, List.filter_cons]

public theorem time_filterT_le {α : Type} (p : α → TimeM ℕ Bool) (B : ℕ)
    (hp : ∀ x, (p x).time ≤ B) (xs : List α) :
    (filterT p xs).time ≤ xs.length * (B + 1) + 1 := by
  induction xs with
  | nil => simp [filterT]
  | cons x xs ih =>
    simp only [filterT, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
      List.length_cons]
    have hx := hp x
    linarith

/-- Step-counted argmin over a list of candidates with an initial fallback `(best, bestScore)` and
an evaluator `eval : α → TimeM ℕ (Option ℕ)` returning `some score` when feasible and `none`
when infeasible. -/
public def argMinOptT {α : Type} (eval : α → TimeM ℕ (Option ℕ))
    (init : α × ℕ) (xs : List α) : TimeM ℕ (α × ℕ) :=
  foldlT (fun acc x ↦ do
    let res ← eval x
    TimeM.tick 1
    match res with
    | none => pure acc
    | some s => if s < acc.2 then pure (x, s) else pure acc) init xs

/-- Specification of `argMinOptT`: the returned pair's score is at most `init.2` and at most
every feasible candidate's score, and the returned item is either `init` or some evaluated element
of `xs`. -/
public theorem argMinOptT_spec {α : Type} (eval : α → TimeM ℕ (Option ℕ))
    (init : α × ℕ) (xs : List α) :
    let res := (argMinOptT eval init xs).ret
    res.2 ≤ init.2 ∧
    (res = init ∨ ∃ x ∈ xs, (eval x).ret = some res.2 ∧ res.1 = x) ∧
    (∀ x ∈ xs, ∀ s : ℕ, (eval x).ret = some s → res.2 ≤ s) := by
  induction xs generalizing init with
  | nil =>
    simp [argMinOptT, foldlT]
  | cons x xs ih =>
    simp only [argMinOptT, foldlT, TimeM.ret_bind]
    let next : α × ℕ :=
      match (eval x).ret with
      | none => init
      | some s => if s < init.2 then (x, s) else init
    have hstep : (match (eval x).ret with
        | none => (pure init : TimeM ℕ (α × ℕ))
        | some s => if s < init.2 then pure (x, s) else pure init).ret =
        next := by
      dsimp [next]
      cases (eval x).ret with
      | none => rfl
      | some s => by_cases h : s < init.2 <;> simp [h]
    rw [hstep]
    have hfold : (foldlT (fun acc x ↦ do
        let res ← eval x
        TimeM.tick 1
        match res with
        | none => pure acc
        | some s => if s < acc.2 then pure (x, s) else pure acc) next xs) =
        argMinOptT eval next xs := rfl
    rw [hfold]
    rcases ih next with ⟨hle_next, hsrc, hmin⟩
    have hnext_le : next.2 ≤ init.2 := by
      dsimp [next]
      cases (eval x).ret with
      | none => exact le_rfl
      | some s =>
        by_cases h : s < init.2
        · simp only [h, ↓reduceIte]; omega
        · simp only [h, ↓reduceIte]; exact le_rfl
    refine ⟨hle_next.trans hnext_le, ?_, ?_⟩
    · rcases hsrc with heq | ⟨y, hy, hevaly, hfst⟩
      · cases hfx : (eval x).ret with
        | none =>
          have hnext_eq : next = init := by simp [next, hfx]
          rw [hnext_eq] at heq ⊢
          exact Or.inl heq
        | some s =>
          by_cases hlt : s < init.2
          · have hnext_eq : next = (x, s) := by simp [next, hfx, hlt]
            rw [hnext_eq] at heq ⊢
            right
            exact ⟨x, List.mem_cons_self, by rw [heq, hfx], by rw [heq]⟩
          · have hnext_eq : next = init := by simp [next, hfx, hlt]
            rw [hnext_eq] at heq ⊢
            exact Or.inl heq
      · exact Or.inr ⟨y, List.mem_cons_of_mem x hy, hevaly, hfst⟩
    · intro y hy s hs
      rcases List.mem_cons.mp hy with rfl | hy'
      · have hle_s : next.2 ≤ s := by
          dsimp [next]
          rw [hs]
          by_cases hlt : s < init.2
          · simp only [hlt, ↓reduceIte]; exact le_rfl
          · simp only [hlt, ↓reduceIte]; omega
        exact hle_next.trans hle_s
      · exact hmin y hy' s hs

public theorem time_argMinOptT_le {α : Type} (eval : α → TimeM ℕ (Option ℕ)) (B : ℕ)
    (heval : ∀ x, (eval x).time ≤ B) (init : α × ℕ) (xs : List α) :
    (argMinOptT eval init xs).time ≤ xs.length * (B + 2) + 1 := by
  unfold argMinOptT
  have h := time_foldlT_le
    (fun (acc : α × ℕ) (x : α) ↦ do
      let res ← eval x
      TimeM.tick 1
      match res with
      | none => pure acc
      | some s => if s < acc.2 then pure (x, s) else pure acc)
    (B + 1)
    (by
      intro acc x
      simp only [TimeM.time_bind, TimeM.time_tick]
      have hx := heval x
      cases (eval x).ret with
      | none => simp only [TimeM.time_pure]; omega
      | some s =>
        by_cases hlt : s < acc.2 <;> simp only [hlt, ↓reduceIte, TimeM.time_pure] <;> omega)
    init xs
  simpa [Nat.add_assoc] using h

/-- Step-counted merge sort on lexicographically ordered pairs `α ×ₗ β` (e.g., `ℝ ×ₗ ℤ`, `ℝ ×ₗ ℝ`,
`ℝ ×ₗ ℕ`), directly delegating to `Cslib.Algorithms.Lean.TimeM.mergeSort`. -/
public noncomputable def mergeSortLexT {α β : Type} [LinearOrder α] [LinearOrder β]
    (xs : List (α ×ₗ β)) : TimeM ℕ (List (α ×ₗ β)) :=
  TimeM.mergeSort xs

public theorem mergeSortLexT_sorted {α β : Type} [LinearOrder α] [LinearOrder β]
    (xs : List (α ×ₗ β)) :
    (mergeSortLexT xs).ret.Pairwise (· ≤ ·) :=
  TimeM.mergeSort_sorted xs

public theorem mergeSortLexT_perm {α β : Type} [LinearOrder α] [LinearOrder β]
    (xs : List (α ×ₗ β)) :
    (mergeSortLexT xs).ret.Perm xs :=
  TimeM.mergeSort_perm xs

public theorem mergeSortLexT_length {α β : Type} [LinearOrder α] [LinearOrder β]
    (xs : List (α ×ₗ β)) :
    (mergeSortLexT xs).ret.length = xs.length :=
  TimeM.mergeSort_same_length xs

public theorem time_mergeSortLexT_le {α β : Type} [LinearOrder α] [LinearOrder β]
    (xs : List (α ×ₗ β)) :
    (mergeSortLexT xs).time ≤ xs.length * Nat.clog 2 xs.length :=
  TimeM.mergeSort_time xs

end Papers.arxiv_2607_19754
