module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Cheng, Amitabh Basu, "A centerpoint
   theorem for three planar convex bodies", arXiv:2609.32953v1, https://arxiv.org/abs/2609.32953v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Body
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Geometry.Manifold.Boundary.Model

import Mathlib.MeasureTheory.Measure.Continuity
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Definitions for the Three-Slice Centerpoint Theorem (`arXiv:2609.32953`)

This module formalizes the geometric setup of §1 of Hongyu Cheng and Amitabh Basu,
*"A centerpoint theorem for three planar convex bodies"* (`arXiv:2609.32953`), on the canonical
Euclidean carriers `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 3)` linked via
`TauCeti.euclideanHalfSpaceBoundaryNormalEquiv 2`.

## Main definitions

- `Papers.«arxiv-2609.32953».sliceEmbed`: the continuous linear equivalence `(z, x) ↦ y`
  placing scalar coordinate `z` in coordinate `0` and planar point `x` in coordinates `1, 2`,
  defined via `TauCeti.euclideanHalfSpaceBoundaryNormalEquiv 2`.
- `Papers.«arxiv-2609.32953».sliceFiber`: the horizontal planar fiber `{x ∈ ℝ² | (z, x) ∈ E}`.
- `Papers.«arxiv-2609.32953».threeSliceSet`: the three-slice union
  `S = ⋃ i : Fin 3, {(i : ℝ)} × A i ⊆ ℝ³`.
- `Papers.«arxiv-2609.32953».IsClosedHalfspace`, `Papers.«arxiv-2609.32953».IsOpenHalfspace`:
  closed and open affine halfspaces `{p | ⟪v, p⟫ ≤ c}` and `{p | ⟪v, p⟫ < c}` with `v ≠ 0`.
- `Papers.«arxiv-2609.32953».mixedIntVolumeENN`, `Papers.«arxiv-2609.32953».mixedIntVolume`:
  the mixed-integer volume `μ(E) = ∑' z : ℤ, |{x ∈ ℝ² : (z, x) ∈ E}|` (`§1`, p. 1).
- `Papers.«arxiv-2609.32953».sliceMass`: the mass `μ(S ∩ E)` of a subset `E ⊆ ℝ³` (`§1`, p. 2).
- `Papers.«arxiv-2609.32953».halfspaceDepth`: the halfspace depth
  `h_S(y) = sInf {m | ∃ H, IsClosedHalfspace H ∧ y ∈ H ∧ m = μ(S ∩ H)}` (`§1`, p. 2).
-/

public section

open MeasureTheory Set
open scoped Pointwise RealInnerProductSpace ENNReal

namespace Papers.arxiv_2609_32953

/-- Canonical 3D coordinate embedding `(z, x) ↦ y ∈ EuclideanSpace ℝ (Fin 3)` placing the vertical
slice coordinate `z : ℝ` in slot `0` and `x : EuclideanSpace ℝ (Fin 2)` in slots `1, 2`, built from
`TauCeti.euclideanHalfSpaceBoundaryNormalEquiv 2`. -/
noncomputable def sliceEmbed (z : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  TauCeti.euclideanHalfSpaceBoundaryNormalEquiv 2 (x, z)

/-- Definitional unfolding of `sliceEmbed`. -/
theorem sliceEmbed_def (z : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    sliceEmbed z x = TauCeti.euclideanHalfSpaceBoundaryNormalEquiv 2 (x, z) := by
  rfl

/-- Zeroth coordinate of `sliceEmbed z x` equals `z`. -/
@[simp, grind =]
theorem sliceEmbed_apply_zero (z : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    sliceEmbed z x 0 = z :=
  TauCeti.euclideanHalfSpaceBoundaryNormalEquiv_apply_zero 2 x z

/-- Successor coordinate `i.succ` of `sliceEmbed z x` equals `x i`. -/
@[simp, grind =]
theorem sliceEmbed_apply_succ (z : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    sliceEmbed z x i.succ = x i :=
  TauCeti.euclideanHalfSpaceBoundaryNormalEquiv_apply_succ 2 x z i

/-- `sliceEmbed` preserves vector addition in `(z, x)`. -/
theorem sliceEmbed_add (z₁ z₂ : ℝ) (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) :
    sliceEmbed (z₁ + z₂) (x₁ + x₂) = sliceEmbed z₁ x₁ + sliceEmbed z₂ x₂ :=
  (TauCeti.euclideanHalfSpaceBoundaryNormalEquiv 2).map_add (x₁, z₁) (x₂, z₂)

/-- `sliceEmbed` commutes with real scalar multiplication. -/
theorem sliceEmbed_smul (c z : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    sliceEmbed (c * z) (c • x) = c • sliceEmbed z x :=
  (TauCeti.euclideanHalfSpaceBoundaryNormalEquiv 2).map_smul c (x, z)

/-- `sliceEmbed` is jointly injective in `(z, x)`. -/
theorem sliceEmbed_injective {z₁ z₂ : ℝ} {x₁ x₂ : EuclideanSpace ℝ (Fin 2)}
    (h : sliceEmbed z₁ x₁ = sliceEmbed z₂ x₂) : z₁ = z₂ ∧ x₁ = x₂ := by
  have hinj := (TauCeti.euclideanHalfSpaceBoundaryNormalEquiv 2).injective h
  exact ⟨(Prod.mk.inj hinj).2, (Prod.mk.inj hinj).1⟩

/-- Equality characterization for `sliceEmbed`. -/
@[simp, grind =]
theorem sliceEmbed_inj {z₁ z₂ : ℝ} {x₁ x₂ : EuclideanSpace ℝ (Fin 2)} :
    sliceEmbed z₁ x₁ = sliceEmbed z₂ x₂ ↔ z₁ = z₂ ∧ x₁ = x₂ :=
  ⟨sliceEmbed_injective, fun ⟨hz, hx⟩ ↦ by rw [hz, hx]⟩

/-- Continuity of `x ↦ sliceEmbed z x` for fixed `z : ℝ`. -/
theorem continuous_sliceEmbed (z : ℝ) :
    Continuous (sliceEmbed z) :=
  (TauCeti.euclideanHalfSpaceBoundaryNormalEquiv 2).continuous.comp
    (continuous_id.prodMk continuous_const)

/-- Every `y : EuclideanSpace ℝ (Fin 3)` decomposes uniquely as
`sliceEmbed (y 0) (TauCeti.euclideanHalfSpaceBoundaryProj 2 y)`. -/
theorem sliceEmbed_surj (y : EuclideanSpace ℝ (Fin 3)) :
    sliceEmbed (y 0) (TauCeti.euclideanHalfSpaceBoundaryProj 2 y) = y := by
  have h1 := TauCeti.euclideanHalfSpaceBoundaryNormalEquiv_symm_apply_fst 2 y
  have h2 := TauCeti.euclideanHalfSpaceBoundaryNormalEquiv_symm_apply_snd 2 y
  have hpair : (TauCeti.euclideanHalfSpaceBoundaryProj 2 y, y 0) =
      (TauCeti.euclideanHalfSpaceBoundaryNormalEquiv 2).symm y :=
    Prod.ext h1.symm h2.symm
  rw [sliceEmbed_def, hpair, ContinuousLinearEquiv.apply_symm_apply]

/-- `sliceEmbed 0 0 = 0`. -/
@[simp, grind =]
theorem sliceEmbed_zero : sliceEmbed 0 0 = 0 := by
  simp [sliceEmbed_def]

/-- `sliceEmbed` preserves vector subtraction in `(z, x)`. -/
theorem sliceEmbed_sub (z₁ z₂ : ℝ) (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) :
    sliceEmbed (z₁ - z₂) (x₁ - x₂) = sliceEmbed z₁ x₁ - sliceEmbed z₂ x₂ :=
  (TauCeti.euclideanHalfSpaceBoundaryNormalEquiv 2).map_sub (x₁, z₁) (x₂, z₂)

/-- Inner product decomposition in `EuclideanSpace ℝ (Fin 3)` along `sliceEmbed`:
`⟪sliceEmbed a u, sliceEmbed z x⟫ = a * z + ⟪u, x⟫`. -/
theorem inner_sliceEmbed (a z : ℝ) (u x : EuclideanSpace ℝ (Fin 2)) :
    ⟪sliceEmbed a u, sliceEmbed z x⟫ = a * z + ⟪u, x⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
  have h1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
  have h2 : (2 : Fin 3) = (1 : Fin 2).succ := rfl
  simp only [h1, h2, sliceEmbed_apply_zero, sliceEmbed_apply_succ, star_trivial]
  ring

/-- `sliceEmbed a u = 0` iff `a = 0` and `u = 0`. -/
@[simp, grind =]
theorem sliceEmbed_eq_zero {a : ℝ} {u : EuclideanSpace ℝ (Fin 2)} :
    sliceEmbed a u = 0 ↔ a = 0 ∧ u = 0 := by
  rw [← sliceEmbed_zero, sliceEmbed_inj]

/-- The horizontal planar slice `{x ∈ ℝ² | (z, x) ∈ E}` of a subset `E ⊆ ℝ³` at height `z`. -/
noncomputable def sliceFiber (E : Set (EuclideanSpace ℝ (Fin 3))) (z : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  sliceEmbed z ⁻¹' E

/-- Definitional unfolding of `sliceFiber`. -/
theorem sliceFiber_def (E : Set (EuclideanSpace ℝ (Fin 3))) (z : ℝ) :
    sliceFiber E z = sliceEmbed z ⁻¹' E := by
  rfl

/-- Membership characterization for `sliceFiber`. -/
@[simp, grind =]
theorem mem_sliceFiber_iff (E : Set (EuclideanSpace ℝ (Fin 3))) (z : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ sliceFiber E z ↔ sliceEmbed z x ∈ E := by
  rfl

/-- `sliceFiber` commutes with binary intersection. -/
@[simp, grind =]
theorem sliceFiber_inter (E F : Set (EuclideanSpace ℝ (Fin 3))) (z : ℝ) :
    sliceFiber (E ∩ F) z = sliceFiber E z ∩ sliceFiber F z := by
  rfl

/-- `sliceFiber` commutes with binary union. -/
@[simp, grind =]
theorem sliceFiber_union (E F : Set (EuclideanSpace ℝ (Fin 3))) (z : ℝ) :
    sliceFiber (E ∪ F) z = sliceFiber E z ∪ sliceFiber F z := by
  rfl

/-- `sliceFiber` commutes with set difference. -/
@[simp, grind =]
theorem sliceFiber_diff (E F : Set (EuclideanSpace ℝ (Fin 3))) (z : ℝ) :
    sliceFiber (E \ F) z = sliceFiber E z \ sliceFiber F z := by
  rfl

/-- `sliceFiber` commutes with complement. -/
@[simp, grind =]
theorem sliceFiber_compl (E : Set (EuclideanSpace ℝ (Fin 3))) (z : ℝ) :
    sliceFiber Eᶜ z = (sliceFiber E z)ᶜ := by
  rfl

/-- `sliceFiber` of `univ` is `univ`. -/
@[simp, grind =]
theorem sliceFiber_univ (z : ℝ) :
    sliceFiber univ z = univ := by
  rfl

/-- `sliceFiber` of `∅` is `∅`. -/
@[simp, grind =]
theorem sliceFiber_empty (z : ℝ) :
    sliceFiber ∅ z = ∅ := by
  rfl

/-- `sliceFiber` preserves Borel measurability. -/
theorem measurableSet_sliceFiber {E : Set (EuclideanSpace ℝ (Fin 3))}
    (hE : MeasurableSet E) (z : ℝ) :
    MeasurableSet (sliceFiber E z) :=
  hE.preimage (continuous_sliceEmbed z).measurable

/-- `sliceFiber` preserves convexity. -/
theorem convex_sliceFiber {E : Set (EuclideanSpace ℝ (Fin 3))} (hE : Convex ℝ E) (z : ℝ) :
    Convex ℝ (sliceFiber E z) := by
  intro x hx y hy a b ha hb hab
  rw [mem_sliceFiber_iff] at hx hy ⊢
  have hcomb : sliceEmbed z (a • x + b • y) = a • sliceEmbed z x + b • sliceEmbed z y := by
    have hz : z = a * z + b * z := by linear_combination -z * hab
    conv_lhs => rw [hz]
    rw [sliceEmbed_add, sliceEmbed_smul, sliceEmbed_smul]
  rw [hcomb]
  exact hE hx hy ha hb hab

/-- `sliceFiber` preserves compactness for compact `E ⊆ ℝ³`. -/
theorem isCompact_sliceFiber {E : Set (EuclideanSpace ℝ (Fin 3))} (hE : IsCompact E) (z : ℝ) :
    IsCompact (sliceFiber E z) := by
  obtain ⟨R, hR⟩ := hE.isBounded.subset_closedBall 0
  have hclosed : IsClosed (sliceFiber E z) :=
    hE.isClosed.preimage (continuous_sliceEmbed z)
  refine Metric.isCompact_of_isClosed_isBounded hclosed
    (Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨R, fun x hx ↦ ?_⟩)
  have hy : ‖sliceEmbed z x‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
  have hnorm_le : ‖x‖ ≤ ‖sliceEmbed z x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    rw [Fin.sum_univ_two, Fin.sum_univ_three]
    have h1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
    have h2 : (2 : Fin 3) = (1 : Fin 2).succ := rfl
    rw [h1, h2, sliceEmbed_apply_zero, sliceEmbed_apply_succ, sliceEmbed_apply_succ]
    linarith [sq_nonneg ‖z‖]
  simpa [Metric.mem_closedBall, dist_zero_right] using hnorm_le.trans hy

/-- The three-slice union `S = ⋃ i : Fin 3, {(i : ℝ)} × A i ⊆ ℝ³` (`§1`, p. 2). -/
noncomputable def threeSliceSet (A : Fin 3 → Set (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ i : Fin 3, sliceEmbed (i : ℝ) '' A i

/-- Definitional unfolding of `threeSliceSet`. -/
theorem threeSliceSet_def (A : Fin 3 → Set (EuclideanSpace ℝ (Fin 2))) :
    threeSliceSet A = ⋃ i : Fin 3, sliceEmbed (i : ℝ) '' A i := by
  rfl

/-- Membership characterization for `threeSliceSet`. -/
@[simp, grind =]
theorem mem_threeSliceSet_iff (A : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)))
    (y : EuclideanSpace ℝ (Fin 3)) :
    y ∈ threeSliceSet A ↔ ∃ (i : Fin 3) (x : EuclideanSpace ℝ (Fin 2)),
      x ∈ A i ∧ sliceEmbed (i : ℝ) x = y := by
  simp [threeSliceSet_def]

/-- Embedding a point `x ∈ A i` at height `i : Fin 3` lands in `threeSliceSet A`. -/
theorem sliceEmbed_mem_threeSliceSet {A : Fin 3 → Set (EuclideanSpace ℝ (Fin 2))}
    {i : Fin 3} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ A i) :
    sliceEmbed (i : ℝ) x ∈ threeSliceSet A :=
  (mem_threeSliceSet_iff A _).mpr ⟨i, x, hx, rfl⟩

/-- Fiber of `threeSliceSet A` at `i : Fin 3` recovers `A i`. -/
@[simp, grind =]
theorem sliceFiber_threeSliceSet_fin (A : Fin 3 → Set (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    sliceFiber (threeSliceSet A) (i : ℝ) = A i := by
  ext x
  simp only [mem_sliceFiber_iff, mem_threeSliceSet_iff, sliceEmbed_inj, Nat.cast_inj]
  constructor
  · rintro ⟨j, y, hy, hj, rfl⟩
    have hij : j = i := Fin.ext hj
    simpa [hij] using hy
  · intro hx
    exact ⟨i, x, hx, rfl, rfl⟩

/-- Fiber of `threeSliceSet A` at any integer `z : ℤ` outside `{0, 1, 2}` is empty. -/
theorem sliceFiber_threeSliceSet_int_eq_empty (A : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)))
    {z : ℤ} (hz : z < 0 ∨ 3 ≤ z) :
    sliceFiber (threeSliceSet A) (z : ℝ) = ∅ := by
  ext x
  simp only [mem_sliceFiber_iff, mem_threeSliceSet_iff, sliceEmbed_inj, mem_empty_iff_false,
    iff_false, not_exists, not_and]
  intro i y _ hzi _
  have hcast : ((i : ℕ) : ℤ) = z := by exact_mod_cast hzi
  have hi := i.isLt
  omega

/-- A subset `H` of a real inner product space `V` is a closed halfspace if `H = {p | ⟪v, p⟫ ≤ c}`
for some nonzero normal `v ≠ 0` and threshold `c : ℝ`. -/
def IsClosedHalfspace {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (H : Set V) : Prop :=
  ∃ (v : V) (c : ℝ), v ≠ 0 ∧ H = {p : V | ⟪v, p⟫ ≤ c}

/-- Definitional unfolding of `IsClosedHalfspace`. -/
theorem isClosedHalfspace_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (H : Set V) :
    IsClosedHalfspace H ↔ ∃ (v : V) (c : ℝ), v ≠ 0 ∧ H = {p : V | ⟪v, p⟫ ≤ c} := by
  rfl

/-- A subset `G` of a real inner product space `V` is an open halfspace if `G = {p | ⟪v, p⟫ < c}`
for some nonzero normal `v ≠ 0` and threshold `c : ℝ`. -/
def IsOpenHalfspace {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (G : Set V) : Prop :=
  ∃ (v : V) (c : ℝ), v ≠ 0 ∧ G = {p : V | ⟪v, p⟫ < c}

/-- Definitional unfolding of `IsOpenHalfspace`. -/
theorem isOpenHalfspace_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (G : Set V) :
    IsOpenHalfspace G ↔ ∃ (v : V) (c : ℝ), v ≠ 0 ∧ G = {p : V | ⟪v, p⟫ < c} := by
  rfl

/-- Every `IsClosedHalfspace` is closed. -/
theorem IsClosedHalfspace.isClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {H : Set V} (hH : IsClosedHalfspace H) : IsClosed H := by
  rcases hH with ⟨v, c, _, rfl⟩
  exact isClosed_le (continuous_const.inner continuous_id) continuous_const

/-- Every `IsClosedHalfspace` is Borel measurable. -/
theorem IsClosedHalfspace.measurableSet {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [OpensMeasurableSpace V] {H : Set V} (hH : IsClosedHalfspace H) :
    MeasurableSet H :=
  hH.isClosed.measurableSet

/-- Every `IsClosedHalfspace` is convex. -/
theorem IsClosedHalfspace.convex {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {H : Set V} (hH : IsClosedHalfspace H) : Convex ℝ H := by
  rcases hH with ⟨v, c, _, rfl⟩
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq] at hx hy ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hac : a * ⟪v, x⟫ ≤ a * c := mul_le_mul_of_nonneg_left hx ha
  have hbc : b * ⟪v, y⟫ ≤ b * c := mul_le_mul_of_nonneg_left hy hb
  have hsum : a * c + b * c = c := by linear_combination c * hab
  linarith

/-- Every `IsOpenHalfspace` is open. -/
theorem IsOpenHalfspace.isOpen {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {G : Set V} (hG : IsOpenHalfspace G) : IsOpen G := by
  rcases hG with ⟨v, c, _, rfl⟩
  exact isOpen_lt (continuous_const.inner continuous_id) continuous_const

/-- Every `IsOpenHalfspace` is Borel measurable. -/
theorem IsOpenHalfspace.measurableSet {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [OpensMeasurableSpace V] {G : Set V} (hG : IsOpenHalfspace G) :
    MeasurableSet G :=
  hG.isOpen.measurableSet

/-- Every `IsOpenHalfspace` is convex. -/
theorem IsOpenHalfspace.convex {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {G : Set V} (hG : IsOpenHalfspace G) : Convex ℝ G := by
  rcases hG with ⟨v, c, _, rfl⟩
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq] at hx hy ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    rw [hb1]
    linarith
  · have hac : a * ⟪v, x⟫ < a * c := mul_lt_mul_of_pos_left hx ha_pos
    have hbc : b * ⟪v, y⟫ ≤ b * c := mul_le_mul_of_nonneg_left hy.le hb
    have hsum : a * c + b * c = c := by linear_combination c * hab
    linarith

/-- The complement of an `IsOpenHalfspace` is a closed halfspace, hence closed and convex. -/
theorem IsOpenHalfspace.isClosedHalfspace_compl {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {G : Set V} (hG : IsOpenHalfspace G) :
    IsClosedHalfspace Gᶜ := by
  rcases hG with ⟨v, c, hv, rfl⟩
  refine ⟨-v, -c, neg_ne_zero.mpr hv, ?_⟩
  ext x
  simp only [mem_compl_iff, mem_ofPred_eq, not_lt, inner_neg_left]
  exact ⟨fun h ↦ neg_le_neg h, fun h ↦ by linarith⟩

/-- Extended-real mixed-integer volume `∑' z : ℤ, volume (sliceFiber E z)` of a subset
`E ⊆ ℝ³` (`§1`, p. 1). -/
noncomputable def mixedIntVolumeENN (E : Set (EuclideanSpace ℝ (Fin 3))) : ℝ≥0∞ :=
  ∑' z : ℤ, volume (sliceFiber E (z : ℝ))

/-- Definitional unfolding of `mixedIntVolumeENN`. -/
theorem mixedIntVolumeENN_def (E : Set (EuclideanSpace ℝ (Fin 3))) :
    mixedIntVolumeENN E = ∑' z : ℤ, volume (sliceFiber E (z : ℝ)) := by
  rfl

/-- Real-valued mixed-integer volume `μ(E) = (∑' z : ℤ, volume (sliceFiber E z)).toReal`
for `E ⊆ ℝ³` (`§1`, p. 1). -/
noncomputable def mixedIntVolume (E : Set (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  (mixedIntVolumeENN E).toReal

/-- Definitional unfolding of `mixedIntVolume`. -/
theorem mixedIntVolume_def (E : Set (EuclideanSpace ℝ (Fin 3))) :
    mixedIntVolume E = (mixedIntVolumeENN E).toReal := by
  rfl

/-- Nonnegativity of `mixedIntVolume`. -/
theorem mixedIntVolume_nonneg (E : Set (EuclideanSpace ℝ (Fin 3))) :
    0 ≤ mixedIntVolume E :=
  ENNReal.toReal_nonneg

/-- Monotonicity of `mixedIntVolumeENN`. -/
theorem mixedIntVolumeENN_mono {E F : Set (EuclideanSpace ℝ (Fin 3))} (h : E ⊆ F) :
    mixedIntVolumeENN E ≤ mixedIntVolumeENN F :=
  tsum_le_tsum fun _ ↦ measure_mono (preimage_mono h)

/-- Finite-support evaluation of `mixedIntVolume E` when all integer slices outside `s : Finset ℤ`
have zero planar Lebesgue measure and all slices in `s` have finite planar measure. -/
theorem mixedIntVolume_eq_sum_finset (E : Set (EuclideanSpace ℝ (Fin 3))) (s : Finset ℤ)
    (hzero : ∀ z : ℤ, z ∉ s → volume (sliceFiber E (z : ℝ)) = 0)
    (hfin : ∀ z ∈ s, volume (sliceFiber E (z : ℝ)) ≠ ⊤) :
    mixedIntVolume E = ∑ z ∈ s, volume.real (sliceFiber E (z : ℝ)) := by
  rw [mixedIntVolume_def, mixedIntVolumeENN_def, tsum_eq_sum hzero, ENNReal.toReal_sum hfin]
  rfl

/-- Mass `μ(S ∩ E)` of a subset `E ⊆ ℝ³` on the three-slice union `S = threeSliceSet A`
(`§1`, p. 2). -/
noncomputable def sliceMass (A : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)))
    (E : Set (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  mixedIntVolume (threeSliceSet A ∩ E)

/-- Definitional unfolding of `sliceMass`. -/
theorem sliceMass_def (A : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)))
    (E : Set (EuclideanSpace ℝ (Fin 3))) :
    sliceMass A E = mixedIntVolume (threeSliceSet A ∩ E) := by
  rfl

/-- Nonnegativity of `sliceMass`. -/
theorem sliceMass_nonneg (A : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)))
    (E : Set (EuclideanSpace ℝ (Fin 3))) :
    0 ≤ sliceMass A E :=
  mixedIntVolume_nonneg _

/-- Exact three-slice evaluation of `mixedIntVolumeENN (threeSliceSet A ∩ E)`: only integer
heights `z ∈ {0, 1, 2}` contribute. -/
theorem mixedIntVolumeENN_threeSliceSet_inter (A : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)))
    (E : Set (EuclideanSpace ℝ (Fin 3))) :
    mixedIntVolumeENN (threeSliceSet A ∩ E) =
      ∑ i : Fin 3, volume (A i ∩ sliceFiber E (i : ℝ)) := by
  let s : Finset ℤ := {0, 1, 2}
  rw [mixedIntVolumeENN_def, tsum_eq_sum (s := s)]
  · have hs : ∑ z ∈ s, volume (sliceFiber (threeSliceSet A ∩ E) (z : ℝ)) =
        volume (sliceFiber (threeSliceSet A ∩ E) ((0 : ℤ) : ℝ)) +
        volume (sliceFiber (threeSliceSet A ∩ E) ((1 : ℤ) : ℝ)) +
        volume (sliceFiber (threeSliceSet A ∩ E) ((2 : ℤ) : ℝ)) := by
      simp [s, add_assoc]
    rw [hs, Fin.sum_univ_three]
    have h0 : ((0 : ℤ) : ℝ) = ((0 : Fin 3) : ℝ) := by norm_num
    have h1 : ((1 : ℤ) : ℝ) = ((1 : Fin 3) : ℝ) := by norm_num
    have h2 : ((2 : ℤ) : ℝ) = ((2 : Fin 3) : ℝ) := by norm_num
    rw [h0, h1, h2]
    simp only [sliceFiber_inter, sliceFiber_threeSliceSet_fin]
  · intro z hz
    have hout : z < 0 ∨ 3 ≤ z := by
      simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      omega
    rw [sliceFiber_inter, sliceFiber_threeSliceSet_int_eq_empty A hout, empty_inter, measure_empty]

/-- Exact formula for `sliceMass A E` when all three planar slices `A i` have finite measure:
`μ(S ∩ E) = ∑ i : Fin 3, volume.real (A i ∩ sliceFiber E i)`. -/
theorem sliceMass_eq_sum (A : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)))
    (hfin : ∀ i : Fin 3, volume (A i) ≠ ⊤)
    (E : Set (EuclideanSpace ℝ (Fin 3))) :
    sliceMass A E = ∑ i : Fin 3, volume.real (A i ∩ sliceFiber E (i : ℝ)) := by
  rw [sliceMass_def, mixedIntVolume_def, mixedIntVolumeENN_threeSliceSet_inter,
    ENNReal.toReal_sum]
  · rfl
  · intro i _
    exact ne_top_of_le_ne_top (hfin i) (measure_mono inter_subset_left)

/-- Total mixed-integer volume of `threeSliceSet A` equals `∑ i : Fin 3, volume.real (A i)` when
each `A i` has finite measure. -/
theorem mixedIntVolume_threeSliceSet (A : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)))
    (hfin : ∀ i : Fin 3, volume (A i) ≠ ⊤) :
    mixedIntVolume (threeSliceSet A) = ∑ i : Fin 3, volume.real (A i) := by
  have h := sliceMass_eq_sum A hfin univ
  simpa [sliceMass_def, sliceFiber_def] using h

/-- Monotonicity of `sliceMass A` on subsets of `ℝ³` when `A i` have finite measure. -/
theorem sliceMass_mono (A : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)))
    (hfin : ∀ i : Fin 3, volume (A i) ≠ ⊤)
    {E F : Set (EuclideanSpace ℝ (Fin 3))} (hEF : E ⊆ F) :
    sliceMass A E ≤ sliceMass A F := by
  rw [sliceMass_eq_sum A hfin E, sliceMass_eq_sum A hfin F]
  refine Finset.sum_le_sum fun i _ ↦ ENNReal.toReal_mono ?_
    (measure_mono (inter_subset_inter_right _ (preimage_mono hEF)))
  exact ne_top_of_le_ne_top (hfin i) (measure_mono inter_subset_left)

/-- Inclusion-exclusion for `sliceMass A` on measurable slices `A i` and a measurable subset `F`:
`μ(S ∩ (E ∪ F)) + μ(S ∩ (E ∩ F)) = μ(S ∩ E) + μ(S ∩ F)`. -/
theorem sliceMass_union_add_inter (A : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)))
    (hfin : ∀ i : Fin 3, volume (A i) ≠ ⊤)
    (hmeasA : ∀ i : Fin 3, MeasurableSet (A i))
    {E F : Set (EuclideanSpace ℝ (Fin 3))} (hF : MeasurableSet F) :
    sliceMass A (E ∪ F) + sliceMass A (E ∩ F) = sliceMass A E + sliceMass A F := by
  rw [sliceMass_eq_sum A hfin, sliceMass_eq_sum A hfin,
    sliceMass_eq_sum A hfin, sliceMass_eq_sum A hfin, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hFi : MeasurableSet (A i ∩ sliceFiber F (i : ℝ)) :=
    (hmeasA i).inter (measurableSet_sliceFiber hF (i : ℝ))
  have hu : A i ∩ sliceFiber (E ∪ F) (i : ℝ) =
      (A i ∩ sliceFiber E (i : ℝ)) ∪ (A i ∩ sliceFiber F (i : ℝ)) := by
    rw [sliceFiber_union, inter_union_distrib_left]
  have hi : A i ∩ sliceFiber (E ∩ F) (i : ℝ) =
      (A i ∩ sliceFiber E (i : ℝ)) ∩ (A i ∩ sliceFiber F (i : ℝ)) := by
    ext x
    simp only [mem_inter_iff, mem_sliceFiber_iff]
    tauto
  have hfin_u : volume (A i ∩ sliceFiber (E ∪ F) (i : ℝ)) ≠ ⊤ :=
    ne_top_of_le_ne_top (hfin i) (measure_mono inter_subset_left)
  have hfin_i : volume (A i ∩ sliceFiber (E ∩ F) (i : ℝ)) ≠ ⊤ :=
    ne_top_of_le_ne_top (hfin i) (measure_mono inter_subset_left)
  have hfin_E : volume (A i ∩ sliceFiber E (i : ℝ)) ≠ ⊤ :=
    ne_top_of_le_ne_top (hfin i) (measure_mono inter_subset_left)
  have hfin_F : volume (A i ∩ sliceFiber F (i : ℝ)) ≠ ⊤ :=
    ne_top_of_le_ne_top (hfin i) (measure_mono inter_subset_left)
  have hadd := measure_union_add_inter (μ := volume) (A i ∩ sliceFiber E (i : ℝ)) hFi
  rw [← hu, ← hi] at hadd
  simp only [Measure.real]
  rw [← ENNReal.toReal_add hfin_u hfin_i, hadd, ENNReal.toReal_add hfin_E hfin_F]

/-- Halfspace depth `h_S(y) = inf_{H ∋ y} μ(S ∩ H)` of a point `y ∈ ℝ³` with respect to a subset
`S ⊆ ℝ³`, where `H` ranges over all closed halfspaces in `ℝ³` containing `y` (`§1`, p. 2),
defined via `sInf` on the set of captured masses so no empty-index `0` junk value arises in `ℝ`. -/
noncomputable def halfspaceDepth (S : Set (EuclideanSpace ℝ (Fin 3)))
    (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  sInf {m : ℝ | ∃ H : Set (EuclideanSpace ℝ (Fin 3)),
    IsClosedHalfspace H ∧ y ∈ H ∧ m = mixedIntVolume (S ∩ H)}

/-- Definitional unfolding of `halfspaceDepth`. -/
theorem halfspaceDepth_def (S : Set (EuclideanSpace ℝ (Fin 3)))
    (y : EuclideanSpace ℝ (Fin 3)) :
    halfspaceDepth S y =
      sInf {m : ℝ | ∃ H : Set (EuclideanSpace ℝ (Fin 3)),
        IsClosedHalfspace H ∧ y ∈ H ∧ m = mixedIntVolume (S ∩ H)} := by
  rfl

/-- Every point `y ∈ ℝ³` belongs to at least one closed halfspace (non-emptiness guard for the
infimum in `halfspaceDepth`). -/
theorem exists_closedHalfspace_mem (y : EuclideanSpace ℝ (Fin 3)) :
    ∃ H : Set (EuclideanSpace ℝ (Fin 3)), IsClosedHalfspace H ∧ y ∈ H := by
  let v : EuclideanSpace ℝ (Fin 3) := sliceEmbed 1 0
  have hv : v ≠ 0 := by simp [v]
  exact ⟨{p | ⟪v, p⟫ ≤ ⟪v, y⟫}, ⟨v, ⟪v, y⟫, hv, rfl⟩, show ⟪v, y⟫ ≤ ⟪v, y⟫ from le_rfl⟩

/-- `halfspaceDepth S y ≤ μ(S ∩ H)` for every closed halfspace `H` containing `y` (well-behaved
since `0 ≤ mixedIntVolume (S ∩ H')` bounds the infimum from below). -/
theorem halfspaceDepth_le_of_mem (S : Set (EuclideanSpace ℝ (Fin 3)))
    {y : EuclideanSpace ℝ (Fin 3)} {H : Set (EuclideanSpace ℝ (Fin 3))}
    (hH : IsClosedHalfspace H) (hy : y ∈ H) :
    halfspaceDepth S y ≤ mixedIntVolume (S ∩ H) := by
  rw [halfspaceDepth_def]
  exact csInf_le ⟨0, fun r ⟨_, _, _, hr⟩ ↦ hr ▸ mixedIntVolume_nonneg _⟩ ⟨H, hH, hy, rfl⟩

/-- Characterization of `c ≤ halfspaceDepth S y`: `h_S(y) ≥ c` iff every closed halfspace `H`
containing `y` satisfies `μ(S ∩ H) ≥ c`. -/
theorem le_halfspaceDepth_iff (S : Set (EuclideanSpace ℝ (Fin 3)))
    (y : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    c ≤ halfspaceDepth S y ↔
      ∀ H : Set (EuclideanSpace ℝ (Fin 3)), IsClosedHalfspace H → y ∈ H →
        c ≤ mixedIntVolume (S ∩ H) := by
  constructor
  · intro hc H hH hy
    exact hc.trans (halfspaceDepth_le_of_mem S hH hy)
  · intro hall
    obtain ⟨H₀, hH₀, hy₀⟩ := exists_closedHalfspace_mem y
    rw [halfspaceDepth_def]
    exact le_csInf ⟨_, H₀, hH₀, hy₀, rfl⟩ fun r ⟨H', hH', hy', hr⟩ ↦ hr ▸ hall H' hH' hy'

/-- Dual characterization `halfspaceDepth S y < c`: iff there exists a closed halfspace `H`
containing `y` with `μ(S ∩ H) < c`. -/
theorem halfspaceDepth_lt_iff (S : Set (EuclideanSpace ℝ (Fin 3)))
    (y : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    halfspaceDepth S y < c ↔
      ∃ H : Set (EuclideanSpace ℝ (Fin 3)), IsClosedHalfspace H ∧ y ∈ H ∧
        mixedIntVolume (S ∩ H) < c := by
  rw [← not_le, le_halfspaceDepth_iff]
  push Not
  rfl

/-- Specialization of `halfspaceDepth_le_of_mem` to `threeSliceSet A` in terms of `sliceMass`. -/
theorem halfspaceDepth_threeSliceSet_le_of_mem (A : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)))
    {y : EuclideanSpace ℝ (Fin 3)} {H : Set (EuclideanSpace ℝ (Fin 3))}
    (hH : IsClosedHalfspace H) (hy : y ∈ H) :
    halfspaceDepth (threeSliceSet A) y ≤ sliceMass A H :=
  halfspaceDepth_le_of_mem (threeSliceSet A) hH hy

/-- Specialization of `le_halfspaceDepth_iff` to `threeSliceSet A` in terms of `sliceMass`. -/
theorem le_halfspaceDepth_threeSliceSet_iff (A : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)))
    (y : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    c ≤ halfspaceDepth (threeSliceSet A) y ↔
      ∀ H : Set (EuclideanSpace ℝ (Fin 3)), IsClosedHalfspace H → y ∈ H →
        c ≤ sliceMass A H :=
  le_halfspaceDepth_iff (threeSliceSet A) y c

/-- Nonnegativity of `halfspaceDepth S y`. -/
theorem halfspaceDepth_nonneg (S : Set (EuclideanSpace ℝ (Fin 3)))
    (y : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ halfspaceDepth S y :=
  (le_halfspaceDepth_iff S y 0).mpr fun _ _ _ ↦ mixedIntVolume_nonneg _

end Papers.arxiv_2609_32953
