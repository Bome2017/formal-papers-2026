module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaim Goodman-Strauss, Eugene Sargent, "The
   {\em 4DLO} and other tubing models of $S^3$ symmetry", arXiv:2602.06095 (v2),
   https://arxiv.org/abs/2602.06095. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.RegularPolytope
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2602_06095.PolytopeCompounds

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regularity, Face Combinatorics, and Polar Self-Duality of the 24-Cell in $\mathbb{H}$

This module formalizes the four-dimensional convex polytope geometry, face lattice, flag-transitive
regularity, and metric polar duality of the 24-cell (`polytope24`), its dual (`polytope24Dual`),
the 16-cell (`polytope16Cell`), and the tesseract (`polytopeTesseract`) in $\mathbb{H}$ under
standard Lean axioms, building on `Papers.«arxiv-2602.06095».PolytopeCompounds` and
`PaperLib.Geometry.Convex.RegularPolytope`.

## Main declarations

* `Papers.«arxiv-2602.06095».polytope24`, `Papers.«arxiv-2602.06095».polytope24Dual`,
  `Papers.«arxiv-2602.06095».polytope16Cell`, `Papers.«arxiv-2602.06095».polytopeTesseract`:
  four-dimensional convex hulls in $\mathbb{H}$ of `v24`, `v24Dual`, `v8`, and `v16`, together with
  proofs of `Convex.IsPolytope`, `Convex.IsFullDimensional`, exact extreme-point sets, and
  `Convex.HasCentroidAtOrigin`.
* `Papers.«arxiv-2602.06095».vertexNeighbors24`, `Papers.«arxiv-2602.06095».triangles24`,
  `Papers.«arxiv-2602.06095».octahedralCell`, `Papers.«arxiv-2602.06095».cells24`,
  `Papers.«arxiv-2602.06095».dualOctahedralCell`: cubical `{4, 3}` vertex figures (8 neighbors,
  12 unit edges), 96 equilateral triangular 2-faces (`triangles24.card = edges24.card = 96`), 24
  regular octahedral 3-cells (`cells24.card = 24`, 6 meeting at every vertex), and reciprocal
  normalized cell-center duality between `v24` and `v24Dual`.
* `Papers.«arxiv-2602.06095».quatLeftMulIsometry`,
  `Papers.«arxiv-2602.06095».imagSignedPermIsometry`: quaternionic left-multiplication isometries
  and signed permutations of the imaginary axes $(\mathbf{i}, \mathbf{j}, \mathbf{k})$ generating
  the 1152-element symmetry group of `polytope24`.
* `Papers.«arxiv-2602.06095».isFace_polytope24_iff`,
  `Papers.«arxiv-2602.06095».isRegularPolytope_polytope24`,
  `Papers.«arxiv-2602.06095».isRegularPolytope_polytope24Dual`: complete classification of exposed
  faces and maximal flags of `polytope24`, proving flag-transitive regularity of `polytope24` and
  `polytope24Dual`.
* `Papers.«arxiv-2602.06095».oneSidedPolar_polytope24`,
  `Papers.«arxiv-2602.06095».combinatoriallyEquivalent_oneSidedPolar_polytope24`,
  `Papers.«arxiv-2602.06095».oneSidedPolar_polytope16Cell`: explicit one-sided polars
  $\mathrm{polytope24}^\circ = \sqrt{2}\,\mathrm{polytope24Dual}$ and
  $\mathrm{polytope16Cell}^\circ = 2\,\mathrm{polytopeTesseract}$, establishing polar self-duality
  of the 24-cell and polar duality of the 16-cell and tesseract.

## Source correspondence

* `4DLO_bridges.tex`, lines 105–120 and 185–190 in
  `arXiv:2602.06095v2`.
-/

public section

open Set Finset
open scoped Quaternion InnerProductSpace Pointwise

namespace Papers.arxiv_2602_06095

/-! ### Four-Dimensional Convex Polytope Models, Extreme Points, and Centroids -/

/-- The solid vertex-down 24-cell in $\mathbb{H}$, defined as the convex hull of `v24`. -/
noncomputable def polytope24 : Set ℍ := convexHull ℝ (v24 : Set ℍ)

/-- The solid cell-down dual 24-cell in $\mathbb{H}$, defined as the convex hull of `v24Dual`. -/
noncomputable def polytope24Dual : Set ℍ := convexHull ℝ (v24Dual : Set ℍ)

/-- The solid vertex-down 16-cell in $\mathbb{H}$, defined as the convex hull of `v8`. -/
noncomputable def polytope16Cell : Set ℍ := convexHull ℝ (v8 : Set ℍ)

/-- The solid cell-down tesseract in $\mathbb{H}$, defined as the convex hull of `v16`. -/
noncomputable def polytopeTesseract : Set ℍ := convexHull ℝ (v16 : Set ℍ)

/-- Definitional unfolding of `polytope24`. -/
theorem polytope24_def : polytope24 = convexHull ℝ (v24 : Set ℍ) := by rfl

/-- Definitional unfolding of `polytope24Dual`. -/
theorem polytope24Dual_def : polytope24Dual = convexHull ℝ (v24Dual : Set ℍ) := by rfl

/-- Definitional unfolding of `polytope16Cell`. -/
theorem polytope16Cell_def : polytope16Cell = convexHull ℝ (v8 : Set ℍ) := by rfl

/-- Definitional unfolding of `polytopeTesseract`. -/
theorem polytopeTesseract_def : polytopeTesseract = convexHull ℝ (v16 : Set ℍ) := by rfl

private lemma inner_le_one_and_eq_iff_of_norm_le_one {x v : ℍ} (hx : ‖x‖ ≤ 1) (hv : ‖v‖ = 1) :
    ⟪x, v⟫_ℝ ≤ 1 ∧ (⟪x, v⟫_ℝ = 1 ↔ x = v) := by
  have hle : ⟪x, v⟫_ℝ ≤ 1 :=
    (real_inner_le_norm x v).trans ((mul_le_mul hx hv.le (norm_nonneg v) zero_le_one).trans
      (one_mul 1).le)
  refine ⟨hle, ⟨fun heq ↦ ?_, fun hxv ↦ by rw [hxv, real_inner_self_eq_norm_sq, hv, one_pow]⟩⟩
  have hsub : ‖x - v‖ ^ 2 ≤ 0 := by rw [norm_sub_sq_real, heq, hv]; nlinarith [norm_nonneg x]
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (by nlinarith [norm_nonneg (x - v)]) (norm_nonneg _)))

private lemma extremePoints_convexHull_of_unit {S : Finset ℍ} (hunit : ∀ v ∈ S, ‖v‖ = 1) :
    (convexHull ℝ (S : Set ℍ)).extremePoints ℝ = (S : Set ℍ) := by
  refine Subset.antisymm extremePoints_convexHull_subset fun v hv ↦ ?_
  have hball : convexHull ℝ (S : Set ℍ) ⊆ Metric.closedBall (0 : ℍ) 1 :=
    convexHull_min (fun w hw ↦ by rw [Metric.mem_closedBall, dist_zero_right, hunit w hw])
      (convex_closedBall (0 : ℍ) 1)
  have hv1 : ‖v‖ = 1 := hunit v hv
  rw [mem_extremePoints]
  refine ⟨subset_convexHull ℝ (S : Set ℍ) hv, fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩
  rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
  have hx₁_n : ‖x₁‖ ≤ 1 := by simpa using hball hx₁
  have hx₂_n : ‖x₂‖ ≤ 1 := by simpa using hball hx₂
  have hip₁ := inner_le_one_and_eq_iff_of_norm_le_one hx₁_n hv1
  have hip₂ := inner_le_one_and_eq_iff_of_norm_le_one hx₂_n hv1
  have hv_ip : a * ⟪x₁, v⟫_ℝ + b * ⟪x₂, v⟫_ℝ = 1 := by
    calc a * ⟪x₁, v⟫_ℝ + b * ⟪x₂, v⟫_ℝ
        = ⟪a • x₁ + b • x₂, v⟫_ℝ := by
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      _ = 1 := by rw [hcomb, real_inner_self_eq_norm_sq, hv1, one_pow]
  exact ⟨hip₁.2.mp (by nlinarith [hip₁.1, hip₂.1]), hip₂.2.mp (by nlinarith [hip₁.1, hip₂.1])⟩

/-- Auxiliary polytope/octahedral helper. -/
theorem mem_convexHull_unit_iff {S : Finset ℍ} (hunit : ∀ v ∈ S, ‖v‖ = 1)
    {K : Finset ℍ} (hKS : K ⊆ S) {v : ℍ} (hv : v ∈ S) :
    v ∈ convexHull ℝ (K : Set ℍ) ↔ v ∈ K := by
  refine ⟨fun hmem ↦ ?_, fun hvK ↦ subset_convexHull ℝ (K : Set ℍ) hvK⟩
  have hext : v ∈ (convexHull ℝ (S : Set ℍ)).extremePoints ℝ := by
    rw [extremePoints_convexHull_of_unit hunit]; exact hv
  have hsub : convexHull ℝ (K : Set ℍ) ⊆ convexHull ℝ (S : Set ℍ) :=
    convexHull_mono (Finset.coe_subset.mpr hKS)
  exact extremePoints_convexHull_subset (mem_extremePoints.mpr ⟨hmem, fun x₁ hx₁ x₂ hx₂ hseg ↦
    (mem_extremePoints.mp hext).2 x₁ (hsub hx₁) x₂ (hsub hx₂) hseg⟩)

/-- Auxiliary polytope/octahedral helper. -/
theorem centroid_eq_smul_sum {S : Finset ℍ} (hS : S.Nonempty) :
    S.centroid ℝ id = (S.card : ℝ)⁻¹ • ∑ v ∈ S, v := by
  have hc : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  rw [Finset.centroid_eq_centerMass S hS id, Finset.centerMass]
  simp only [Finset.centroidWeights_apply, id_eq, Finset.sum_const, nsmul_eq_mul,
    mul_inv_cancel₀ hc, inv_one, one_smul, Finset.smul_sum]

private lemma hasCentroidAtOrigin_of_unit_sum_zero {S : Finset ℍ} (hS : S.Nonempty)
    (hunit : ∀ v ∈ S, ‖v‖ = 1) (hsum : ∑ v ∈ S, v = 0) :
    Convex.HasCentroidAtOrigin (convexHull ℝ (S : Set ℍ)) := by
  rw [Convex.hasCentroidAtOrigin_def]
  exact ⟨S, hS, (extremePoints_convexHull_of_unit hunit).symm,
    by rw [centroid_eq_smul_sum hS, hsum, smul_zero]⟩

private lemma span_eq_top_of_mem_units {M : Submodule ℝ ℍ}
    (h1 : (1 : ℍ) ∈ M) (hi : qi ∈ M) (hj : qj ∈ M) (hk : qk ∈ M) : M = ⊤ := by
  rw [Submodule.eq_top_iff']; intro q
  have hdecomp : q = q.re • (1 : ℍ) + q.imI • qi + q.imJ • qj + q.imK • qk := by
    ext <;> simp [qi_def, qj_def, qk_def]
  rw [hdecomp]
  exact M.add_mem (M.add_mem (M.add_mem (M.smul_mem _ h1) (M.smul_mem _ hi))
    (M.smul_mem _ hj)) (M.smul_mem _ hk)

private lemma isFullDimensional_convexHull_of_span_top {S : Finset ℍ} (hS : S.Nonempty)
    (hsum : ∑ v ∈ S, v = 0) (hspan : Submodule.span ℝ (S : Set ℍ) = ⊤) :
    Convex.IsFullDimensional (convexHull ℝ (S : Set ℍ)) := by
  rw [Convex.isFullDimensional_iff, affineSpan_convexHull, eq_top_iff]; intro x _
  have h0_hull : (0 : ℍ) ∈ convexHull ℝ (S : Set ℍ) := by
    have hcent : S.centroid ℝ id ∈ convexHull ℝ (S : Set ℍ) := Finset.centroid_mem_convexHull S hS
    rwa [centroid_eq_smul_sum hS, hsum, smul_zero] at hcent
  have h0_aff : (0 : ℍ) ∈ affineSpan ℝ (S : Set ℍ) := by
    rw [← affineSpan_convexHull]; exact subset_affineSpan ℝ _ h0_hull
  have hdir_sub : (S : Set ℍ) ⊆ ((affineSpan ℝ (S : Set ℍ)).direction : Set ℍ) := fun s hs ↦ by
    simpa [vsub_eq_sub] using
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ (S : Set ℍ) hs) h0_aff
  have hdir_top : (affineSpan ℝ (S : Set ℍ)).direction = ⊤ :=
    top_unique (hspan ▸ Submodule.span_le.mpr hdir_sub)
  simpa using AffineSubspace.vadd_mem_of_mem_direction (hdir_top ▸ Submodule.mem_top : x ∈ _) h0_aff

/-- `polytope24` is a convex polytope in $\mathbb{H}$. -/
theorem isPolytope_polytope24 : Convex.IsPolytope polytope24 :=
  polytope24_def ▸ Convex.isPolytope_convexHull_finset v24

/-- `polytope24Dual` is a convex polytope in $\mathbb{H}$. -/
theorem isPolytope_polytope24Dual : Convex.IsPolytope polytope24Dual :=
  polytope24Dual_def ▸ Convex.isPolytope_convexHull_finset v24Dual

/-- `polytope16Cell` is a convex polytope in $\mathbb{H}$. -/
theorem isPolytope_polytope16Cell : Convex.IsPolytope polytope16Cell :=
  polytope16Cell_def ▸ Convex.isPolytope_convexHull_finset v8

/-- `polytopeTesseract` is a convex polytope in $\mathbb{H}$. -/
theorem isPolytope_polytopeTesseract : Convex.IsPolytope polytopeTesseract :=
  polytopeTesseract_def ▸ Convex.isPolytope_convexHull_finset v16

/-- The extreme points of `polytope24` are precisely the 24 unit quaternions in `v24`. -/
theorem extremePoints_polytope24 : polytope24.extremePoints ℝ = (v24 : Set ℍ) := by
  rw [polytope24_def]; exact extremePoints_convexHull_of_unit fun _ ↦ norm_eq_one_of_mem_v24

/-- The extreme points of `polytope24Dual` are precisely the 24 unit quaternions in `v24Dual`. -/
theorem extremePoints_polytope24Dual : polytope24Dual.extremePoints ℝ = (v24Dual : Set ℍ) := by
  rw [polytope24Dual_def]
  exact extremePoints_convexHull_of_unit fun _ ↦ norm_eq_one_of_mem_v24Dual

/-- The extreme points of `polytope16Cell` are precisely the 8 unit quaternions in `v8`. -/
theorem extremePoints_polytope16Cell : polytope16Cell.extremePoints ℝ = (v8 : Set ℍ) := by
  rw [polytope16Cell_def]; exact extremePoints_convexHull_of_unit fun _ ↦ norm_eq_one_of_mem_v8

/-- The extreme points of `polytopeTesseract` are precisely the 16 unit quaternions in `v16`. -/
theorem extremePoints_polytopeTesseract : polytopeTesseract.extremePoints ℝ = (v16 : Set ℍ) := by
  rw [polytopeTesseract_def]; exact extremePoints_convexHull_of_unit fun _ ↦ norm_eq_one_of_mem_v16

/-- `polytope24` has its vertex centroid at the origin `0`. -/
theorem hasCentroidAtOrigin_polytope24 : Convex.HasCentroidAtOrigin polytope24 := by
  rw [polytope24_def]
  exact hasCentroidAtOrigin_of_unit_sum_zero ⟨1, (mem_v24_iff 1).mpr (Or.inr one_mem_v8)⟩
    (fun _ ↦ norm_eq_one_of_mem_v24) sum_v24

/-- `polytope24Dual` has its vertex centroid at the origin `0`. -/
theorem hasCentroidAtOrigin_polytope24Dual : Convex.HasCentroidAtOrigin polytope24Dual := by
  rw [polytope24Dual_def]
  exact hasCentroidAtOrigin_of_unit_sum_zero ⟨dualShift, dualShift_mem_v24Dual⟩
    (fun _ ↦ norm_eq_one_of_mem_v24Dual) sum_v24Dual

/-- `polytope16Cell` has its vertex centroid at the origin `0`. -/
theorem hasCentroidAtOrigin_polytope16Cell : Convex.HasCentroidAtOrigin polytope16Cell := by
  rw [polytope16Cell_def]
  exact hasCentroidAtOrigin_of_unit_sum_zero ⟨1, one_mem_v8⟩ (fun _ ↦ norm_eq_one_of_mem_v8) sum_v8

/-- `polytopeTesseract` has its vertex centroid at the origin `0`. -/
theorem hasCentroidAtOrigin_polytopeTesseract : Convex.HasCentroidAtOrigin polytopeTesseract := by
  rw [polytopeTesseract_def]
  exact hasCentroidAtOrigin_of_unit_sum_zero ⟨omegaQuat, omegaQuat_mem_v16⟩
    (fun _ ↦ norm_eq_one_of_mem_v16) sum_v16

/-- `polytope16Cell` is full-dimensional in $\mathbb{H}$. -/
theorem isFullDimensional_polytope16Cell : Convex.IsFullDimensional polytope16Cell := by
  rw [polytope16Cell_def]
  exact isFullDimensional_convexHull_of_span_top ⟨1, one_mem_v8⟩ sum_v8
    (span_eq_top_of_mem_units (Submodule.subset_span one_mem_v8)
      (Submodule.subset_span qi_mem_v8) (Submodule.subset_span qj_mem_v8)
      (Submodule.subset_span qk_mem_v8))

/-- `polytope24` is full-dimensional in $\mathbb{H}$. -/
theorem isFullDimensional_polytope24 : Convex.IsFullDimensional polytope24 := by
  rw [polytope24_def]
  have hsub : ∀ q ∈ v8, q ∈ Submodule.span ℝ (v24 : Set ℍ) := fun q hq ↦
    Submodule.subset_span ((mem_v24_iff q).mpr (Or.inr hq))
  exact isFullDimensional_convexHull_of_span_top ⟨1, (mem_v24_iff 1).mpr (Or.inr one_mem_v8)⟩
    sum_v24 (span_eq_top_of_mem_units (hsub 1 one_mem_v8) (hsub qi qi_mem_v8)
      (hsub qj qj_mem_v8) (hsub qk qk_mem_v8))

/-- `polytopeTesseract` is full-dimensional in $\mathbb{H}$. -/
theorem isFullDimensional_polytopeTesseract : Convex.IsFullDimensional polytopeTesseract := by
  rw [polytopeTesseract_def]
  refine isFullDimensional_convexHull_of_span_top ⟨omegaQuat, omegaQuat_mem_v16⟩ sum_v16 ?_
  let M := Submodule.span ℝ (v16 : Set ℍ)
  have hm (a b c d : ℝ) (h : (a = 1 / 2 ∨ a = -1 / 2) ∧ (b = 1 / 2 ∨ b = -1 / 2) ∧
      (c = 1 / 2 ∨ c = -1 / 2) ∧ (d = 1 / 2 ∨ d = -1 / 2)) : (⟨a, b, c, d⟩ : ℍ) ∈ M :=
    Submodule.subset_span ((mem_v16_iff ⟨a, b, c, d⟩).mpr h)
  have hp := hm (1 / 2) (1 / 2) (1 / 2) (1 / 2) ⟨.inl rfl, .inl rfl, .inl rfl, .inl rfl⟩
  refine span_eq_top_of_mem_units ?_ ?_ ?_ ?_
  · convert M.add_mem hp (hm (1 / 2) (-1 / 2) (-1 / 2) (-1 / 2)
      ⟨.inl rfl, .inr rfl, .inr rfl, .inr rfl⟩) using 1; ext <;> norm_num
  · convert M.add_mem hp (hm (-1 / 2) (1 / 2) (-1 / 2) (-1 / 2)
      ⟨.inr rfl, .inl rfl, .inr rfl, .inr rfl⟩) using 1; ext <;> simp [qi_def] <;> norm_num
  · convert M.add_mem hp (hm (-1 / 2) (-1 / 2) (1 / 2) (-1 / 2)
      ⟨.inr rfl, .inr rfl, .inl rfl, .inr rfl⟩) using 1; ext <;> simp [qj_def] <;> norm_num
  · convert M.add_mem hp (hm (-1 / 2) (-1 / 2) (-1 / 2) (1 / 2)
      ⟨.inr rfl, .inr rfl, .inr rfl, .inl rfl⟩) using 1; ext <;> simp [qk_def] <;> norm_num

/-- `polytope24Dual` is full-dimensional in $\mathbb{H}$. -/
theorem isFullDimensional_polytope24Dual : Convex.IsFullDimensional polytope24Dual := by
  rw [polytope24Dual_def]
  refine isFullDimensional_convexHull_of_span_top ⟨dualShift, dualShift_mem_v24Dual⟩ sum_v24Dual ?_
  let M := Submodule.span ℝ (v24Dual : Set ℍ)
  have hpair (b : Fin 4) (hb : (0 : Fin 4) ≠ b) (s : ℝ) (hs : s = 1 ∨ s = -1) :
      (1 / Real.sqrt 2) • ((1 : ℝ) • quatBasis 0 + s • quatBasis b) ∈ M :=
    Submodule.subset_span ((mem_v24Dual_iff _).mpr ⟨0, b, hb, 1, s, .inl rfl, hs, rfl⟩)
  have hc : (Real.sqrt 2 / 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
    rw [one_div, mul_comm, div_eq_mul_inv, ← mul_assoc,
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]; norm_num
  have h1 : (1 : ℍ) ∈ M := by
    convert M.smul_mem (Real.sqrt 2 / 2) (M.add_mem (hpair 1 (by decide) 1 (.inl rfl))
      (hpair 1 (by decide) (-1) (.inr rfl))) using 1
    rw [← smul_add, smul_smul, hc]; ext <;> simp; norm_num
  have hunit (b : Fin 4) (hb : (0 : Fin 4) ≠ b) : quatBasis b ∈ M := by
    convert M.smul_mem (Real.sqrt 2 / 2) (M.sub_mem (hpair b hb 1 (.inl rfl))
      (hpair b hb (-1) (.inr rfl))) using 1
    rw [← smul_sub, smul_smul, hc]; ext <;> simp <;> ring
  exact span_eq_top_of_mem_units h1 (by simpa using hunit 1 (by decide))
    (by simpa using hunit 2 (by decide)) (by simpa using hunit 3 (by decide))

/-! ### Symmetry Isometries of $\mathbb{H}$ Preserving the Polytope Vertex Sets -/

/-- Left multiplication by a unit quaternion `u` (`‖u‖ = 1`) as a linear isometric equivalence of
$\mathbb{H}$. -/
noncomputable def quatLeftMulIsometry (u : ℍ) (hu : ‖u‖ = 1) : ℍ ≃ₗᵢ[ℝ] ℍ where
  toFun x := u * x
  map_add' x y := mul_add u x y
  map_smul' r x := mul_smul_comm r u x
  invFun x := star u * x
  left_inv x := by
    dsimp; have hns : Quaternion.normSq u = 1 := by
      rw [Quaternion.normSq_eq_norm_mul_self, hu, mul_one]
    rw [← mul_assoc, Quaternion.star_mul_self, hns, Quaternion.coe_one, one_mul]
  right_inv x := by
    dsimp; have hns : Quaternion.normSq u = 1 := by
      rw [Quaternion.normSq_eq_norm_mul_self, hu, mul_one]
    rw [← mul_assoc, Quaternion.self_mul_star, hns, Quaternion.coe_one, one_mul]
  norm_map' x := by dsimp; rw [norm_mul, hu, one_mul]

/-- Forward evaluation of `quatLeftMulIsometry`. -/
@[simp, grind =]
theorem quatLeftMulIsometry_apply (u : ℍ) (hu : ‖u‖ = 1) (x : ℍ) :
    quatLeftMulIsometry u hu x = u * x := by rfl

/-- Inverse evaluation of `quatLeftMulIsometry`. -/
@[simp, grind =]
theorem quatLeftMulIsometry_symm_apply (u : ℍ) (hu : ‖u‖ = 1) (x : ℍ) :
    (quatLeftMulIsometry u hu).symm x = star u * x := by rfl

/-- Auxiliary polytope/octahedral definition. -/
def imagProj (q : ℍ) : Fin 3 → ℝ
  | 0 => q.imI
  | 1 => q.imJ
  | 2 => q.imK

theorem imagProj_def (q : ℍ) : imagProj q = ![q.imI, q.imJ, q.imK] := by
  ext i; fin_cases i <;> rfl

@[simp, grind =] theorem imagProj_zero (q : ℍ) : imagProj q 0 = q.imI := by rfl
@[simp, grind =] theorem imagProj_one (q : ℍ) : imagProj q 1 = q.imJ := by rfl
@[simp, grind =] theorem imagProj_two (q : ℍ) : imagProj q 2 = q.imK := by rfl

private lemma imagProj_add (x y : ℍ) (i : Fin 3) :
    imagProj (x + y) i = imagProj x i + imagProj y i := by fin_cases i <;> rfl

private lemma imagProj_smul (r : ℝ) (x : ℍ) (i : Fin 3) :
    imagProj (r • x) i = r * imagProj x i := by fin_cases i <;> rfl

/-- Auxiliary polytope/octahedral definition. -/
def sgnBool (b : Bool) : ℝ := if b then -1 else 1

theorem sgnBool_def (b : Bool) : sgnBool b = if b then -1 else 1 := by rfl

@[simp, grind =] theorem sgnBool_true : sgnBool true = -1 := by rfl
@[simp, grind =] theorem sgnBool_false : sgnBool false = 1 := by rfl

/-- Auxiliary polytope/octahedral helper. -/
theorem sgnBool_sq (b : Bool) : sgnBool b ^ 2 = 1 := by cases b <;> simp [sgnBool]
/-- Auxiliary polytope/octahedral helper. -/
theorem sgnBool_mul_self (b : Bool) (x : ℝ) : sgnBool b * (sgnBool b * x) = x := by
  cases b <;> simp [sgnBool]

/-- Auxiliary polytope/octahedral definition. -/
def imagSignedPermFun (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → Bool) (q : ℍ) : ℍ :=
  ⟨q.re, sgnBool (ε 0) * imagProj q (σ 0), sgnBool (ε 1) * imagProj q (σ 1),
   sgnBool (ε 2) * imagProj q (σ 2)⟩

theorem imagSignedPermFun_def (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → Bool) (q : ℍ) :
    imagSignedPermFun σ ε q =
      ⟨q.re, sgnBool (ε 0) * imagProj q (σ 0), sgnBool (ε 1) * imagProj q (σ 1),
       sgnBool (ε 2) * imagProj q (σ 2)⟩ := by rfl

private lemma imagProj_imagSignedPermFun (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → Bool)
    (q : ℍ) (i : Fin 3) :
    imagProj (imagSignedPermFun σ ε q) i = sgnBool (ε i) * imagProj q (σ i) := by
  fin_cases i <;> rfl

/-- Linear isometric equivalence of $\mathbb{H}$ fixing `re` (and `1`) while applying a signed
permutation `(σ, ε)` to `(imI, imJ, imK)`. -/
noncomputable def imagSignedPermIsometry (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → Bool) :
    ℍ ≃ₗᵢ[ℝ] ℍ where
  toFun := imagSignedPermFun σ ε
  map_add' x y := by ext <;> dsimp [imagSignedPermFun] <;> rw [imagProj_add] <;> ring
  map_smul' r x := by ext <;> dsimp [imagSignedPermFun] <;> rw [imagProj_smul] <;> ring
  invFun := imagSignedPermFun σ.symm (fun j ↦ ε (σ.symm j))
  left_inv q := by
    have h (j : Fin 3) : sgnBool (ε (σ.symm j)) * imagProj (imagSignedPermFun σ ε q) (σ.symm j) =
        imagProj q j := by rw [imagProj_imagSignedPermFun, Equiv.apply_symm_apply, sgnBool_mul_self]
    ext; exacts [rfl, h 0, h 1, h 2]
  right_inv q := by
    have h (i : Fin 3) :
        sgnBool (ε i) * imagProj (imagSignedPermFun σ.symm (fun j ↦ ε (σ.symm j)) q) (σ i) =
          imagProj q i := by
      rw [imagProj_imagSignedPermFun, Equiv.symm_apply_apply, sgnBool_mul_self]
    ext; exacts [rfl, h 0, h 1, h 2]
  norm_map' q := by
    dsimp
    have hns : Quaternion.normSq (imagSignedPermFun σ ε q) = Quaternion.normSq q := by
      have hsum : ∑ i : Fin 3, (sgnBool (ε i) * imagProj q (σ i)) ^ 2 =
          ∑ i : Fin 3, imagProj q i ^ 2 :=
        (Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, sgnBool_sq, one_mul]).trans
          (Equiv.sum_comp σ (fun i ↦ imagProj q i ^ 2))
      rw [Quaternion.normSq_def', Quaternion.normSq_def']
      simp only [Fin.sum_univ_three] at hsum; dsimp [imagSignedPermFun, imagProj] at hsum ⊢
      linarith
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, Quaternion.inner_self,
      Quaternion.inner_self, hns]

/-- Real part under `imagSignedPermIsometry`. -/
@[simp, grind =]
theorem re_imagSignedPermIsometry (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → Bool) (q : ℍ) :
    (imagSignedPermIsometry σ ε q).re = q.re := by rfl

/-- Coordinate formulas for `(imI, imJ, imK)` under `imagSignedPermIsometry`. -/
theorem coords_imagSignedPermIsometry (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → Bool) (q : ℍ) :
    (imagSignedPermIsometry σ ε q).imI =
      (if ε 0 then -1 else 1) * ![q.imI, q.imJ, q.imK] (σ 0) ∧
    (imagSignedPermIsometry σ ε q).imJ =
      (if ε 1 then -1 else 1) * ![q.imI, q.imJ, q.imK] (σ 1) ∧
    (imagSignedPermIsometry σ ε q).imK =
      (if ε 2 then -1 else 1) * ![q.imI, q.imJ, q.imK] (σ 2) := by
  have himg (j : Fin 3) : imagProj q j = ![q.imI, q.imJ, q.imK] j := by fin_cases j <;> rfl
  change sgnBool (ε 0) * imagProj q (σ 0) = _ ∧ sgnBool (ε 1) * imagProj q (σ 1) = _ ∧
    sgnBool (ε 2) * imagProj q (σ 2) = _
  rw [himg (σ 0), himg (σ 1), himg (σ 2)]; exact ⟨rfl, rfl, rfl⟩

/-- `imagSignedPermIsometry` fixes `1`. -/
@[simp, grind =]
theorem imagSignedPermIsometry_one (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → Bool) :
    imagSignedPermIsometry σ ε 1 = 1 := by
  change imagSignedPermFun σ ε 1 = 1
  have hz (i : Fin 3) : imagProj 1 i = 0 := by fin_cases i <;> rfl
  ext <;> simp [imagSignedPermFun, hz]

/-- Inverse of `imagSignedPermIsometry` is again an `imagSignedPermIsometry`. -/
theorem symm_imagSignedPermIsometry (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → Bool) :
    (imagSignedPermIsometry σ ε).symm = imagSignedPermIsometry σ.symm (fun j ↦ ε (σ.symm j)) := by
  ext q <;> rfl

/-- Every signed imaginary-coordinate permutation preserves the 16-cell vertex set `v8`. -/
theorem mem_v8_imagSignedPermIsometry {σ : Equiv.Perm (Fin 3)} {ε : Fin 3 → Bool} {q : ℍ}
    (hq : q ∈ v8) : imagSignedPermIsometry σ ε q ∈ v8 := by
  have himg_unit (j : Fin 3) (b : Bool) :
      (⟨0, if (0 : Fin 3) = j then sgnBool b else 0, if (1 : Fin 3) = j then sgnBool b else 0,
           if (2 : Fin 3) = j then sgnBool b else 0⟩ : ℍ) ∈ v8 := by
    fin_cases j <;> cases b <;>
      first | simpa [qi_def, sgnBool] using qi_mem_v8
            | simpa [qi_def, sgnBool] using neg_qi_mem_v8
            | simpa [qj_def, sgnBool] using qj_mem_v8
            | simpa [qj_def, sgnBool] using neg_qj_mem_v8
            | simpa [qk_def, sgnBool] using qk_mem_v8
            | simpa [qk_def, sgnBool] using neg_qk_mem_v8
  have hunit (k : Fin 3) : imagSignedPermIsometry σ ε
      ⟨0, if (0 : Fin 3) = k then 1 else 0, if (1 : Fin 3) = k then 1 else 0,
          if (2 : Fin 3) = k then 1 else 0⟩ ∈ v8 := by
    let j := σ.symm k
    have hc (i : Fin 3) : sgnBool (ε i) * imagProj
        ⟨0, if (0 : Fin 3) = k then 1 else 0, if (1 : Fin 3) = k then 1 else 0,
            if (2 : Fin 3) = k then 1 else 0⟩ (σ i) = if i = j then sgnBool (ε j) else 0 := by
      have hval : imagProj ⟨0, if (0 : Fin 3) = k then 1 else 0, if (1 : Fin 3) = k then 1 else 0,
          if (2 : Fin 3) = k then 1 else 0⟩ (σ i) = if σ i = k then 1 else 0 := by
        generalize σ i = m; fin_cases m <;> rfl
      rw [hval]; by_cases hij : i = j
      · subst hij; simp [j, Equiv.apply_symm_apply]
      · simp [hij, show σ i ≠ k from fun h ↦ hij (by rw [← σ.symm_apply_apply i, h])]
    convert himg_unit j (ε j) using 1; ext; exacts [rfl, hc 0, hc 1, hc 2]
  rcases (mem_v8_iff q).mp hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [by rw [imagSignedPermIsometry_one]; exact one_mem_v8,
    by rw [map_neg, imagSignedPermIsometry_one]; exact neg_one_mem_v8,
    qi_def ▸ hunit 0, by rw [map_neg, neg_mem_v8_iff, qi_def]; exact hunit 0,
    qj_def ▸ hunit 1, by rw [map_neg, neg_mem_v8_iff, qj_def]; exact hunit 1,
    qk_def ▸ hunit 2, by rw [map_neg, neg_mem_v8_iff, qk_def]; exact hunit 2]

/-- Every signed imaginary-coordinate permutation preserves the tesseract vertex set `v16`. -/
theorem mem_v16_imagSignedPermIsometry {σ : Equiv.Perm (Fin 3)} {ε : Fin 3 → Bool} {q : ℍ}
    (hq : q ∈ v16) : imagSignedPermIsometry σ ε q ∈ v16 := by
  rcases (mem_v16_iff q).mp hq with ⟨h0, h1, h2, h3⟩
  have himg (j : Fin 3) : imagProj q j = 1 / 2 ∨ imagProj q j = -1 / 2 := by
    fin_cases j; exacts [h1, h2, h3]
  have hmul (b : Bool) (r : ℝ) (hr : r = 1 / 2 ∨ r = -1 / 2) :
      sgnBool b * r = 1 / 2 ∨ sgnBool b * r = -1 / 2 := by
    cases b <;> rcases hr with rfl | rfl <;> simp [sgnBool] <;> norm_num
  exact (mem_v16_iff _).mpr ⟨h0, hmul (ε 0) _ (himg (σ 0)), hmul (ε 1) _ (himg (σ 1)),
    hmul (ε 2) _ (himg (σ 2))⟩

/-- Every signed imaginary-coordinate permutation preserves the 24-cell vertex set `v24`. -/
theorem mem_v24_imagSignedPermIsometry {σ : Equiv.Perm (Fin 3)} {ε : Fin 3 → Bool} {q : ℍ}
    (hq : q ∈ v24) : imagSignedPermIsometry σ ε q ∈ v24 :=
  (mem_v24_iff _).mpr <| ((mem_v24_iff q).mp hq).imp
    mem_v16_imagSignedPermIsometry mem_v8_imagSignedPermIsometry

private lemma mem_v24Dual_of_v8_preserving_isometry (L : ℍ ≃ₗᵢ[ℝ] ℍ)
    (hL8 : ∀ u ∈ v8, L u ∈ v8) {c : ℍ} (hc : c ∈ v24Dual) : L c ∈ v24Dual := by
  rcases (mem_v24Dual_iff c).mp hc with ⟨a, b, hne, s₁, s₂, hs₁, hs₂, rfl⟩
  have hv8_smul (s : ℝ) (hs : s = 1 ∨ s = -1) (d : Fin 4) : s • quatBasis d ∈ v8 := by
    rcases hs with rfl | rfl; exacts [by simpa using quatBasis_mem_v8 d,
      by simpa using neg_quatBasis_mem_v8 d]
  have hrep (u : ℍ) (hu : u ∈ v8) :
      ∃ (d : Fin 4) (t : ℝ), (t = 1 ∨ t = -1) ∧ u = t • quatBasis d := by
    rcases (mem_v8_iff u).mp hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, 1, .inl rfl, by simp⟩, ⟨0, -1, .inr rfl, by simp⟩, ⟨1, 1, .inl rfl, by simp⟩,
      ⟨1, -1, .inr rfl, by simp⟩, ⟨2, 1, .inl rfl, by simp⟩, ⟨2, -1, .inr rfl, by simp⟩,
      ⟨3, 1, .inl rfl, by simp⟩, ⟨3, -1, .inr rfl, by simp⟩]
  obtain ⟨a', t₁, ht₁, ha'⟩ := hrep (L (s₁ • quatBasis a)) (hL8 _ (hv8_smul s₁ hs₁ a))
  obtain ⟨b', t₂, ht₂, hb'⟩ := hrep (L (s₂ • quatBasis b)) (hL8 _ (hv8_smul s₂ hs₂ b))
  have horth : ⟪L (s₁ • quatBasis a), L (s₂ • quatBasis b)⟫_ℝ = 0 := by
    rw [L.inner_map_map]; simp [real_inner_smul_left, real_inner_smul_right, hne]
  have hne' : a' ≠ b' := fun heq ↦ by
    subst heq; rw [ha', hb', real_inner_smul_left, real_inner_smul_right] at horth
    simp only [inner_quatBasis, ↓reduceIte, mul_one] at horth
    rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl <;> norm_num at horth
  rw [map_smul, map_add, ha', hb', mem_v24Dual_iff]; exact ⟨a', b', hne', t₁, t₂, ht₁, ht₂, rfl⟩

/-- Every signed imaginary-coordinate permutation preserves the dual 24-cell `v24Dual`. -/
theorem mem_v24Dual_imagSignedPermIsometry {σ : Equiv.Perm (Fin 3)} {ε : Fin 3 → Bool} {c : ℍ}
    (hc : c ∈ v24Dual) : imagSignedPermIsometry σ ε c ∈ v24Dual :=
  mem_v24Dual_of_v8_preserving_isometry (imagSignedPermIsometry σ ε)
    (fun _ hu ↦ mem_v8_imagSignedPermIsometry hu) hc

/-! ### Face Combinatorics: Vertex Figures, 96 Triangles, and 24 Octahedral 3-Cells -/

private lemma two_mul_card_tesseractEdges {S : Finset ℍ} (hunit : ∀ x ∈ S, ‖x‖ = 1) :
    2 * (tesseractEdges S).card =
      ∑ p ∈ S, (by classical exact (S.filter fun q ↦ ⟪p, q⟫_ℝ = 1 / 2).card) := by
  classical
  let P : Finset (ℍ × ℍ) := (S ×ˢ S).filter fun pq ↦ ⟪pq.1, pq.2⟫_ℝ = 1 / 2
  have hP_sum : P.card = ∑ p ∈ S, (S.filter fun q ↦ ⟪p, q⟫_ℝ = 1 / 2).card := by
    simp only [P, Finset.card_filter, Finset.sum_product]
  have hP_fib : P.card = ∑ e ∈ tesseractEdges S, (P.filter fun pq ↦ s(pq.1, pq.2) = e).card :=
    Finset.card_eq_sum_card_fiberwise fun pq hpq ↦
      let ⟨⟨hp, hq⟩, hip⟩ := (Finset.mem_filter.mp hpq).imp Finset.mem_product.mp id
      mem_tesseractEdges_iff.mpr ⟨hp, hq, hip⟩
  have hfib_two : ∀ e ∈ tesseractEdges S, (P.filter fun pq ↦ s(pq.1, pq.2) = e).card = 2 := by
    intro e he; induction e using Sym2.ind with | _ a b =>
    obtain ⟨ha, hb, hip⟩ := mem_tesseractEdges_iff.mp he
    have hab : a ≠ b := fun h ↦ by
      subst h; rw [real_inner_self_eq_norm_sq, hunit a ha] at hip; norm_num at hip
    have heq : (P.filter fun pq ↦ s(pq.1, pq.2) = s(a, b)) = {(a, b), (b, a)} := by
      ext ⟨x, y⟩; simp only [P, Finset.mem_filter, Finset.mem_product, Sym2.eq_iff,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      exact ⟨fun ⟨_, hsym⟩ ↦ hsym, fun h ↦ h.elim
        (fun ⟨hx, hy⟩ ↦ ⟨⟨⟨hx ▸ ha, hy ▸ hb⟩, hx ▸ hy ▸ hip⟩, Or.inl ⟨hx, hy⟩⟩)
        (fun ⟨hx, hy⟩ ↦ ⟨⟨⟨hx ▸ hb, hy ▸ ha⟩, by rw [hx, hy, real_inner_comm, hip]⟩,
          Or.inr ⟨hx, hy⟩⟩)⟩
    rw [heq, Finset.card_pair (fun h ↦ hab (Prod.ext_iff.mp h).1)]
  rw [← hP_sum, hP_fib, Finset.sum_congr rfl hfib_two, Finset.sum_const, smul_eq_mul, mul_comm]

/-- The vertex figure `vertexNeighbors24 v` of a vertex `v` in `v24`, consisting of all `w ∈ v24`
adjacent to `v` (`⟪v, w⟫_ℝ = 1 / 2`, Euclidean chord length `1`). -/
noncomputable def vertexNeighbors24 (v : ℍ) : Finset ℍ := by
  classical exact v24.filter fun w ↦ ⟪v, w⟫_ℝ = 1 / 2

/-- Definitional unfolding of `vertexNeighbors24`. -/
theorem vertexNeighbors24_def (v : ℍ) :
    vertexNeighbors24 v = (by classical exact v24.filter fun w ↦ ⟪v, w⟫_ℝ = 1 / 2) := by rfl

/-- Membership criterion for `vertexNeighbors24`. -/
@[simp, grind =]
theorem mem_vertexNeighbors24_iff {v w : ℍ} :
    w ∈ vertexNeighbors24 v ↔ w ∈ v24 ∧ ⟪v, w⟫_ℝ = 1 / 2 := by
  classical simp [vertexNeighbors24_def]

/-- Coordinate characterization of `vertexNeighbors24 1`: it is the Euclidean 3-cube
$\{\langle 1/2, \pm 1/2, \pm 1/2, \pm 1/2 \rangle\}$ of side length `1` in the hyperplane
$\{q \in \mathbb{H} \mid \mathrm{re}(q) = 1/2\}$. -/
theorem mem_vertexNeighbors24_one_iff {w : ℍ} :
    w ∈ vertexNeighbors24 1 ↔
      w.re = 1 / 2 ∧ (w.imI = 1 / 2 ∨ w.imI = -1 / 2) ∧
      (w.imJ = 1 / 2 ∨ w.imJ = -1 / 2) ∧ (w.imK = 1 / 2 ∨ w.imK = -1 / 2) := by
  have hip1 : ⟪(1 : ℍ), w⟫_ℝ = w.re := by simp [Quaternion.inner_def]
  rw [mem_vertexNeighbors24_iff, hip1, mem_v24_iff]
  constructor
  · rintro ⟨h16 | h8, hre⟩
    · obtain ⟨_, h1, h2, h3⟩ := (mem_v16_iff w).mp h16
      exact ⟨hre, h1, h2, h3⟩
    · rcases (mem_v8_iff w).mp h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [qi_def, qj_def, qk_def] at hre
  · rintro ⟨hre, h1, h2, h3⟩
    exact ⟨Or.inl ((mem_v16_iff w).mpr ⟨Or.inl hre, h1, h2, h3⟩), hre⟩

private noncomputable def cubeVert (f : Fin 3 → Bool) : ℍ :=
  ⟨1 / 2, (1 / 2) * sgnBool (f 0), (1 / 2) * sgnBool (f 1), (1 / 2) * sgnBool (f 2)⟩

private lemma cubeVert_injective : Function.Injective cubeVert := by
  intro f g h
  rw [QuaternionAlgebra.ext_iff] at h
  have hs {x y : Bool} (hxy : (1 / 2 : ℝ) * sgnBool x = (1 / 2) * sgnBool y) : x = y := by
    cases x <;> cases y <;> simp [sgnBool] at hxy ⊢ <;> norm_num at hxy
  ext i; fin_cases i; exacts [hs h.2.1, hs h.2.2.1, hs h.2.2.2]

private lemma image_cubeVert_eq_vertexNeighbors24_one :
    (by classical exact Finset.univ.image cubeVert) = vertexNeighbors24 1 := by
  classical
  ext w
  simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_vertexNeighbors24_one_iff]
  constructor
  · rintro ⟨f, rfl⟩
    have hc (b : Bool) : (1 / 2 : ℝ) * sgnBool b = 1 / 2 ∨ (1 / 2 : ℝ) * sgnBool b = -1 / 2 := by
      cases b <;> norm_num [sgnBool]
    exact ⟨rfl, hc (f 0), hc (f 1), hc (f 2)⟩
  · rintro ⟨hre, h1, h2, h3⟩
    have hb (x : ℝ) (hx : x = 1 / 2 ∨ x = -1 / 2) :
        (1 / 2 : ℝ) * sgnBool (decide (x = -1 / 2)) = x := by
      rcases hx with rfl | rfl <;> norm_num [sgnBool]
    refine ⟨![decide (w.imI = -1 / 2), decide (w.imJ = -1 / 2), decide (w.imK = -1 / 2)], ?_⟩
    ext; exacts [hre.symm, hb w.imI h1, hb w.imJ h2, hb w.imK h3]

/-- At `v = 1`, the vertex figure `vertexNeighbors24 1` has `8` vertices. -/
theorem card_vertexNeighbors24_one : (vertexNeighbors24 1).card = 8 := by
  classical
  rw [← image_cubeVert_eq_vertexNeighbors24_one,
    Finset.card_image_of_injective _ cubeVert_injective, Finset.card_univ]
  decide

/-- Left multiplication by any `v ∈ v24` maps the standard cubical vertex figure
`vertexNeighbors24 1` isometrically onto `vertexNeighbors24 v`. -/
theorem image_quatLeftMulIsometry_vertexNeighbors24_one {v : ℍ} (hv : v ∈ v24) :
    (by classical exact
      (vertexNeighbors24 1).image (quatLeftMulIsometry v (norm_eq_one_of_mem_v24 hv))) =
      vertexNeighbors24 v := by
  classical
  have hisom (a b : ℍ) : ⟪v * a, v * b⟫_ℝ = ⟪a, b⟫_ℝ :=
    (quatLeftMulIsometry v (norm_eq_one_of_mem_v24 hv)).inner_map_map a b
  have hcancel (w : ℍ) : v * (star v * w) = w :=
    (quatLeftMulIsometry v (norm_eq_one_of_mem_v24 hv)).apply_symm_apply w
  ext w
  simp only [Finset.mem_image, quatLeftMulIsometry_apply, mem_vertexNeighbors24_iff]
  constructor
  · rintro ⟨u, ⟨hu24, hip⟩, rfl⟩
    exact ⟨mul_mem_v24 hv hu24, by rw [← mul_one v, mul_assoc, one_mul, hisom 1 u, hip]⟩
  · rintro ⟨hw24, hip⟩
    refine ⟨star v * w, ⟨mul_mem_v24 (star_mem_v24_iff.mpr hv) hw24, ?_⟩, hcancel w⟩
    rw [← hisom 1 (star v * w), mul_one, hcancel w, hip]

/-- Every vertex `v ∈ v24` has degree `8` in the 24-cell (`(vertexNeighbors24 v).card = 8`). -/
theorem card_vertexNeighbors24 {v : ℍ} (hv : v ∈ v24) : (vertexNeighbors24 v).card = 8 := by
  classical
  rw [← image_quatLeftMulIsometry_vertexNeighbors24_one hv,
    Finset.card_image_of_injective _ (quatLeftMulIsometry v (norm_eq_one_of_mem_v24 hv)).injective,
    card_vertexNeighbors24_one]

/-- The 3-cube vertex figure `vertexNeighbors24 1` has `12` unit-length edges. -/
theorem card_tesseractEdges_vertexNeighbors24_one :
    (tesseractEdges (vertexNeighbors24 1)).card = 12 := by
  classical
  let adjCube (f g : Fin 3 → Bool) : Bool :=
    ((if f 0 == g 0 then 1 else 0) + (if f 1 == g 1 then 1 else 0) +
     (if f 2 == g 2 then 1 else 0) : ℕ) == 2
  have hadj_iff (f g : Fin 3 → Bool) :
      ⟪cubeVert f, cubeVert g⟫_ℝ = 1 / 2 ↔ adjCube f g = true := by
    dsimp [cubeVert, adjCube]
    rw [Quaternion.inner_def]
    cases f 0 <;> cases g 0 <;> cases f 1 <;> cases g 1 <;> cases f 2 <;> cases g 2 <;>
      simp [sgnBool] <;> norm_num
  have hadj_card : ∀ f : Fin 3 → Bool, (Finset.univ.filter (fun g ↦ adjCube f g = true)).card = 3 :=
    by decide
  have hunit : ∀ x ∈ vertexNeighbors24 1, ‖x‖ = 1 := fun x hx ↦
    norm_eq_one_of_mem_v24 (mem_vertexNeighbors24_iff.mp hx).1
  have hdeg : ∀ p ∈ vertexNeighbors24 1,
      ((vertexNeighbors24 1).filter fun q ↦ ⟪p, q⟫_ℝ = 1 / 2).card = 3 := by
    intro p hp
    rw [← image_cubeVert_eq_vertexNeighbors24_one] at hp ⊢
    rcases Finset.mem_image.mp hp with ⟨f, _, rfl⟩
    rw [Finset.filter_image, Finset.card_image_of_injective _ cubeVert_injective]
    simp_rw [hadj_iff f]
    exact hadj_card f
  have h2 := two_mul_card_tesseractEdges hunit
  rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul, card_vertexNeighbors24_one] at h2
  omega

/-- For every `v ∈ v24`, the cubical vertex figure `vertexNeighbors24 v` has `12` unit-length
edges. -/
theorem card_tesseractEdges_vertexNeighbors24 {v : ℍ} (hv : v ∈ v24) :
    (tesseractEdges (vertexNeighbors24 v)).card = 12 := by
  classical
  let L := quatLeftMulIsometry v (norm_eq_one_of_mem_v24 hv)
  have heq : tesseractEdges (vertexNeighbors24 v) =
      (tesseractEdges (vertexNeighbors24 1)).image (Sym2.map L) := by
    rw [← image_quatLeftMulIsometry_vertexNeighbors24_one hv]
    ext e; induction e using Sym2.ind with | _ a b =>
    simp only [mem_tesseractEdges_iff, Finset.mem_image]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩, hip⟩
      exact ⟨s(p, q), mem_tesseractEdges_iff.mpr ⟨hp, hq, (L.inner_map_map p q).symm.trans hip⟩,
        rfl⟩
    · rintro ⟨e', he', hee'⟩; induction e' using Sym2.ind with | _ p q =>
      obtain ⟨hp, hq, hip⟩ := mem_tesseractEdges_iff.mp he'
      rcases Sym2.eq_iff.mp hee' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩, by rw [L.inner_map_map, hip]⟩,
        ⟨⟨q, hq, rfl⟩, ⟨p, hp, rfl⟩, by rw [real_inner_comm, L.inner_map_map, hip]⟩]
  rw [heq, Finset.card_image_of_injective _ (Sym2.map.injective L.injective),
    card_tesseractEdges_vertexNeighbors24_one]

/-- The 96 equilateral triangular 2-faces of the vertex-down 24-cell `v24`, represented as
3-element subsets of `v24` whose distinct pairs have inner product `1 / 2` (Euclidean edge length
`1`). -/
noncomputable def triangles24 : Finset (Finset ℍ) := by
  classical
  exact v24.powerset.filter fun T ↦ T.card = 3 ∧ ∀ p ∈ T, ∀ q ∈ T, p ≠ q → ⟪p, q⟫_ℝ = 1 / 2

/-- Definitional unfolding of `triangles24`. -/
theorem triangles24_def :
    triangles24 = (by classical exact v24.powerset.filter fun T ↦
      T.card = 3 ∧ ∀ p ∈ T, ∀ q ∈ T, p ≠ q → ⟪p, q⟫_ℝ = 1 / 2) := by rfl

/-- Membership criterion for `triangles24`. -/
@[simp, grind =]
theorem mem_triangles24_iff {T : Finset ℍ} :
    T ∈ triangles24 ↔ T ⊆ v24 ∧ T.card = 3 ∧ ∀ p ∈ T, ∀ q ∈ T, p ≠ q → ⟪p, q⟫_ℝ = 1 / 2 := by
  classical simp [triangles24_def]

/-- Equilateral chord-length characterization of `triangles24`: a 3-element subset of `v24` belongs
to `triangles24` if and only if every pair of distinct vertices has Euclidean distance `1`. -/
theorem mem_triangles24_iff_norm_sub_eq_one {T : Finset ℍ} :
    T ∈ triangles24 ↔ T ⊆ v24 ∧ T.card = 3 ∧ ∀ p ∈ T, ∀ q ∈ T, p ≠ q → ‖p - q‖ = 1 := by
  rw [mem_triangles24_iff]
  refine and_congr_right fun hsub ↦ and_congr_right fun _ ↦
    forall₂_congr fun p hp ↦ forall₂_congr fun q hq ↦ imp_congr_right fun _ ↦
      (norm_sub_eq_one_iff_inner_eq_half (norm_eq_one_of_mem_v24 (hsub hp))
        (norm_eq_one_of_mem_v24 (hsub hq))).symm

private lemma card_triangles24_containing_one :
    (by classical exact (triangles24.filter fun T ↦ (1 : ℍ) ∈ T).card) = 12 := by
  classical
  let mkTri : Sym2 ℍ → Finset ℍ :=
    Sym2.lift ⟨fun p q ↦ ({1, p, q} : Finset ℍ), fun p q ↦ by ext x; simp; tauto⟩
  have hnot1 {p : ℍ} (hp : p ∈ vertexNeighbors24 1) : (1 : ℍ) ≠ p := fun h ↦ by
    subst h; have hip := (mem_vertexNeighbors24_iff.mp hp).2; norm_num at hip
  have hinj : Set.InjOn mkTri (tesseractEdges (vertexNeighbors24 1) : Set (Sym2 ℍ)) := by
    intro e₁ he₁ e₂ he₂ heq
    induction e₁ using Sym2.ind with | _ p₁ q₁ => induction e₂ using Sym2.ind with | _ p₂ q₂ =>
    obtain ⟨hp₁, hq₁, _⟩ := mem_tesseractEdges_iff.mp he₁
    obtain ⟨hp₂, hq₂, _⟩ := mem_tesseractEdges_iff.mp he₂
    have her : (({1, p₁, q₁} : Finset ℍ)).erase 1 = (({1, p₂, q₂} : Finset ℍ)).erase 1 :=
      congrArg (fun S : Finset ℍ ↦ S.erase 1) heq
    rw [Finset.erase_insert (by simp [hnot1 hp₁, hnot1 hq₁]),
      Finset.erase_insert (by simp [hnot1 hp₂, hnot1 hq₂])] at her
    have hm1 := Finset.ext_iff.mp her p₁; have hm2 := Finset.ext_iff.mp her q₁
    have hm3 := Finset.ext_iff.mp her p₂; have hm4 := Finset.ext_iff.mp her q₂
    simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, true_iff,
      iff_true] at hm1 hm2 hm3 hm4
    rw [Sym2.eq_iff]; tauto
  have himg : (tesseractEdges (vertexNeighbors24 1)).image mkTri =
      triangles24.filter fun T ↦ (1 : ℍ) ∈ T := by
    ext T; simp only [Finset.mem_image, Finset.mem_filter, mem_triangles24_iff]
    constructor
    · rintro ⟨e, he, rfl⟩; induction e using Sym2.ind with | _ p q =>
      obtain ⟨hp, hq, hip⟩ := mem_tesseractEdges_iff.mp he
      obtain ⟨hp24, h1p⟩ := mem_vertexNeighbors24_iff.mp hp
      obtain ⟨hq24, h1q⟩ := mem_vertexNeighbors24_iff.mp hq
      have hpq_ne : p ≠ q := fun h ↦ by
        subst h; rw [real_inner_self_eq_norm_sq, norm_eq_one_of_mem_v24 hp24] at hip
        norm_num at hip
      refine ⟨⟨fun x hx ↦ ?_, (Finset.card_insert_of_notMem (by simp [hnot1 hp, hnot1 hq])).trans
        (congrArg (· + 1) (Finset.card_pair hpq_ne)), fun x hx y hy hxy ↦ ?_⟩, by simp [mkTri]⟩
      · simp only [mkTri, Sym2.lift_mk, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        exacts [(mem_v24_iff 1).mpr (Or.inr one_mem_v8), hp24, hq24]
      · simp only [mkTri, Sym2.lift_mk, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          first | exact (hxy rfl).elim | exact h1p | exact h1q | exact hip | rwa [real_inner_comm]
    · rintro ⟨⟨hsub, hcard, hpairs⟩, h1T⟩
      obtain ⟨p, q, hpq, her⟩ :=
        Finset.card_eq_two.mp ((Finset.card_erase_of_mem h1T).trans (by rw [hcard]))
      have hp_er : p ∈ T.erase 1 := her ▸ Finset.mem_insert_self p {q}
      have hq_er : q ∈ T.erase 1 := her ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
      have hpT := Finset.mem_of_mem_erase hp_er; have hqT := Finset.mem_of_mem_erase hq_er
      refine ⟨s(p, q), mem_tesseractEdges_iff.mpr
        ⟨mem_vertexNeighbors24_iff.mpr ⟨hsub hpT,
           hpairs 1 h1T p hpT (Finset.ne_of_mem_erase hp_er).symm⟩,
         mem_vertexNeighbors24_iff.mpr ⟨hsub hqT,
           hpairs 1 h1T q hqT (Finset.ne_of_mem_erase hq_er).symm⟩,
         hpairs p hpT q hqT hpq⟩, ?_⟩
      change ({1, p, q} : Finset ℍ) = T; rw [← her, Finset.insert_erase h1T]
  rw [← himg, Finset.card_image_of_injOn hinj, card_tesseractEdges_vertexNeighbors24_one]

/-- Every vertex `v ∈ v24` lies in `12` triangular 2-faces of `triangles24`. -/
theorem card_triangles24_containing_vertex {v : ℍ} (hv : v ∈ v24) :
    (by classical exact (triangles24.filter fun T ↦ v ∈ T).card) = 12 := by
  classical
  let L := quatLeftMulIsometry v (norm_eq_one_of_mem_v24 hv)
  have hmap (M : ℍ ≃ₗᵢ[ℝ] ℍ) (hM : ∀ u ∈ v24, M u ∈ v24) {S : Finset ℍ} (hS : S ∈ triangles24) :
      S.image M ∈ triangles24 := by
    obtain ⟨hsub, hcard, hpairs⟩ := mem_triangles24_iff.mp hS
    refine mem_triangles24_iff.mpr ⟨fun x hx ↦ ?_, ?_, fun x hx y hy hxy ↦ ?_⟩
    · rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩; exact hM u (hsub hu)
    · rw [Finset.card_image_of_injective _ M.injective, hcard]
    · rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
      rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
      rw [M.inner_map_map]; exact hpairs x' hx' y' hy' (fun h ↦ hxy (h ▸ rfl))
  have hbij : (triangles24.filter fun T ↦ v ∈ T) =
      (triangles24.filter fun T ↦ (1 : ℍ) ∈ T).image (fun T ↦ T.image L) := by
    ext T; simp only [Finset.mem_filter, Finset.mem_image]
    refine ⟨fun ⟨hT, hvT⟩ ↦ ⟨T.image L.symm, ⟨hmap L.symm
      (fun u hu ↦ mul_mem_v24 (star_mem_v24_iff.mpr hv) hu) hT,
      Finset.mem_image.mpr ⟨v, hvT, by change star v * v = 1; rw [Quaternion.star_mul_self,
        normSq_eq_one_of_mem_v24 hv, Quaternion.coe_one]⟩⟩,
      by rw [Finset.image_image]; ext z; simp⟩,
      fun ⟨S, ⟨hS, h1S⟩, hST⟩ ↦ hST ▸ ⟨hmap L (fun u hu ↦ mul_mem_v24 hv hu) hS,
        Finset.mem_image.mpr ⟨1, h1S, by simp [L]⟩⟩⟩
  have hinj_img : Function.Injective (fun S : Finset ℍ ↦ S.image L) := fun S₁ S₂ h ↦ by
    ext x; simpa [L.injective.eq_iff] using Finset.ext_iff.mp h (L x)
  rw [hbij, Finset.card_image_of_injective _ hinj_img, card_triangles24_containing_one]

/-- The 24-cell has `96` triangular 2-faces. -/
@[simp, grind =]
theorem card_triangles24 : triangles24.card = 96 := by
  classical
  have hswap : ∑ v ∈ v24, (triangles24.filter fun T ↦ v ∈ T).card =
      ∑ T ∈ triangles24, (v24.filter fun v ↦ v ∈ T).card := by
    simp only [Finset.card_filter]; exact Finset.sum_comm
  have hL : ∑ v ∈ v24, (triangles24.filter fun T ↦ v ∈ T).card = 24 * 12 := by
    rw [Finset.sum_congr rfl fun v hv ↦ card_triangles24_containing_vertex hv,
      Finset.sum_const, card_v24, smul_eq_mul]
  have hR : ∑ T ∈ triangles24, (v24.filter fun v ↦ v ∈ T).card = triangles24.card * 3 := by
    refine (Finset.sum_congr rfl fun T hT ↦ ?_).trans (by rw [Finset.sum_const, smul_eq_mul])
    obtain ⟨hsub, hcard, _⟩ := mem_triangles24_iff.mp hT
    have heq : (v24.filter fun v ↦ v ∈ T) = T := by
      ext v; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun hvT ↦ ⟨hsub hvT, hvT⟩⟩
    rw [heq, hcard]
  omega

/-- Self-dual face-edge count of the 24-cell: it has as many triangular 2-faces as edges (`96`). -/
theorem card_triangles24_eq_card_edges24 : triangles24.card = edges24.card := by
  rw [card_triangles24, card_edges24]

/-- The 6-vertex octahedral 3-cell of `v24` in the direction of `c`, consisting of all `v ∈ v24`
with inner product `⟪v, c⟫_ℝ = 1 / √2`. -/
noncomputable def octahedralCell (c : ℍ) : Finset ℍ := by
  classical exact v24.filter fun v ↦ ⟪v, c⟫_ℝ = 1 / Real.sqrt 2

/-- The 24 octahedral 3-cells of the vertex-down 24-cell `v24`, indexed by `v24Dual`. -/
noncomputable def cells24 : Finset (Finset ℍ) := by
  classical exact v24Dual.image octahedralCell

/-- Dually, the 6-vertex octahedral 3-cell of `v24Dual` in the direction of `v ∈ v24`, consisting
of all `c ∈ v24Dual` with `⟪c, v⟫_ℝ = 1 / √2`. -/
noncomputable def dualOctahedralCell (v : ℍ) : Finset ℍ := by
  classical exact v24Dual.filter fun c ↦ ⟪c, v⟫_ℝ = 1 / Real.sqrt 2

/-- Definitional unfolding of `octahedralCell`. -/
theorem octahedralCell_def (c : ℍ) :
    octahedralCell c = (by classical exact v24.filter fun v ↦ ⟪v, c⟫_ℝ = 1 / Real.sqrt 2) := by
  rfl

/-- Definitional unfolding of `cells24`. -/
theorem cells24_def : cells24 = (by classical exact v24Dual.image octahedralCell) := by rfl

/-- Definitional unfolding of `dualOctahedralCell`. -/
theorem dualOctahedralCell_def (v : ℍ) :
    dualOctahedralCell v =
      (by classical exact v24Dual.filter fun c ↦ ⟪c, v⟫_ℝ = 1 / Real.sqrt 2) := by rfl

/-- Membership criterion for `octahedralCell`. -/
@[simp, grind =]
theorem mem_octahedralCell_iff {c v : ℍ} :
    v ∈ octahedralCell c ↔ v ∈ v24 ∧ ⟪v, c⟫_ℝ = 1 / Real.sqrt 2 := by
  classical simp [octahedralCell_def]

/-- Membership criterion for `cells24`. -/
@[simp, grind =]
theorem mem_cells24_iff {C : Finset ℍ} :
    C ∈ cells24 ↔ ∃ c ∈ v24Dual, octahedralCell c = C := by classical simp [cells24_def]

/-- Membership criterion for `dualOctahedralCell`. -/
@[simp, grind =]
theorem mem_dualOctahedralCell_iff {v c : ℍ} :
    c ∈ dualOctahedralCell v ↔ c ∈ v24Dual ∧ ⟪c, v⟫_ℝ = 1 / Real.sqrt 2 := by
  classical simp [dualOctahedralCell_def]

private lemma inner_dualShift_eq (u : ℍ) :
    ⟪u, dualShift⟫_ℝ = (1 / Real.sqrt 2) * (u.re + u.imI) := by
  rw [dualShift_def, Quaternion.inner_def]; simp; ring

private lemma re_add_imI_le_one_of_mem_v24 {u : ℍ} (hu : u ∈ v24) :
    u.re + u.imI ≤ 1 ∧
      (u.re + u.imI = 1 ↔ u = 1 ∨ u = qi ∨ (u ∈ v16 ∧ u.re = 1 / 2 ∧ u.imI = 1 / 2)) := by
  rcases (mem_v24_iff u).mp hu with h16 | h8
  · obtain ⟨h0, h1, _, _⟩ := (mem_v16_iff u).mp h16
    have hnot1 : u ≠ 1 := fun h ↦ by subst h; norm_num at h0
    have hnoti : u ≠ qi := fun h ↦ by subst h; simp [qi_def] at h0; norm_num at h0
    refine ⟨by rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> linarith, ?_⟩
    simp only [hnot1, hnoti, h16, true_and, false_or]
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> constructor <;> intro h <;>
      first | exact ⟨h0, h1⟩ | linarith
  · have hnot16 : u ∉ v16 := Finset.disjoint_right.mp disjoint_v16_v8 h8
    rcases (mem_v8_iff u).mp h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hnot16, QuaternionAlgebra.ext_iff, qi_def, qj_def, qk_def]

/-- Sharp inner-product upper bound between `v24` and `v24Dual`: for every `v ∈ v24` and
`c ∈ v24Dual`, `⟪v, c⟫_ℝ ≤ 1 / √2` (so `octahedralCell c` maximizes `⟪·, c⟫_ℝ` on `v24`). -/
theorem inner_le_inv_sqrt_two_of_mem_v24_v24Dual {v c : ℍ} (hv : v ∈ v24) (hc : c ∈ v24Dual) :
    ⟪v, c⟫_ℝ ≤ 1 / Real.sqrt 2 := by
  let r := c * star dualShift
  have hr : r ∈ v24 := mul_mem_v24_of_v24Dual hc (star_mem_v24Dual_iff.mpr dualShift_mem_v24Dual)
  let L := quatLeftMulIsometry r (norm_eq_one_of_mem_v24 hr)
  have hrc : L dualShift = c := by
    change r * dualShift = c
    dsimp [r]; rw [mul_assoc, Quaternion.star_mul_self, normSq_dualShift, Quaternion.coe_one,
      mul_one]
  have hip : ⟪v, c⟫_ℝ = ⟪L.symm v, dualShift⟫_ℝ := calc
    ⟪v, c⟫_ℝ = ⟪L (L.symm v), L dualShift⟫_ℝ := by rw [L.apply_symm_apply, hrc]
    _ = ⟪L.symm v, dualShift⟫_ℝ := L.inner_map_map _ _
  rw [hip, inner_dualShift_eq]
  exact mul_le_of_le_one_right (by positivity)
    (re_add_imI_le_one_of_mem_v24 (mul_mem_v24 (star_mem_v24_iff.mpr hr) hv)).1

/-- Explicit 6-vertex description of the standard octahedral cell `octahedralCell dualShift`:
`{1, qi} ∪ {⟨1/2, 1/2, ±1/2, ±1/2⟩}`. -/
theorem mem_octahedralCell_dualShift_iff {v : ℍ} :
    v ∈ octahedralCell dualShift ↔
      v = 1 ∨ v = qi ∨
      v = ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩ ∨ v = ⟨1 / 2, 1 / 2, 1 / 2, -1 / 2⟩ ∨
      v = ⟨1 / 2, 1 / 2, -1 / 2, 1 / 2⟩ ∨ v = ⟨1 / 2, 1 / 2, -1 / 2, -1 / 2⟩ := by
  have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  rw [mem_octahedralCell_iff, inner_dualShift_eq,
    show (1 / Real.sqrt 2) * (v.re + v.imI) = 1 / Real.sqrt 2 ↔ v.re + v.imI = 1 from
      ⟨fun h ↦ mul_left_cancel₀ hpos.ne' (h.trans (mul_one _).symm), fun h ↦ by rw [h, mul_one]⟩]
  constructor
  · rintro ⟨hv, hsum⟩
    rcases (re_add_imI_le_one_of_mem_v24 hv).2.mp hsum with rfl | rfl | ⟨hv16, hre, himI⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · obtain ⟨_, _, hj, hk⟩ := (mem_v16_iff v).mp hv16
      rcases hj with hj | hj <;> rcases hk with hk | hk
      exacts [.inr (.inr (.inl (by ext <;> assumption))),
        .inr (.inr (.inr (.inl (by ext <;> assumption)))),
        .inr (.inr (.inr (.inr (.inl (by ext <;> assumption))))),
        .inr (.inr (.inr (.inr (.inr (by ext <;> assumption)))))]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [⟨(mem_v24_iff 1).mpr (.inr one_mem_v8), by norm_num⟩,
      ⟨(mem_v24_iff qi).mpr (.inr qi_mem_v8), by simp [qi_def]⟩,
      ⟨(mem_v24_iff _).mpr (.inl (by rw [mem_v16_iff]; norm_num)), by norm_num⟩,
      ⟨(mem_v24_iff _).mpr (.inl (by rw [mem_v16_iff]; norm_num)), by norm_num⟩,
      ⟨(mem_v24_iff _).mpr (.inl (by rw [mem_v16_iff]; norm_num)), by norm_num⟩,
      ⟨(mem_v24_iff _).mpr (.inl (by rw [mem_v16_iff]; norm_num)), by norm_num⟩]

/-- Auxiliary polytope/octahedral definition. -/
noncomputable def octAxis : Fin 3 × Bool → ℍ
  | (0, false) => 1
  | (0, true) => qi
  | (1, false) => ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩
  | (1, true) => ⟨1 / 2, 1 / 2, -1 / 2, -1 / 2⟩
  | (2, false) => ⟨1 / 2, 1 / 2, 1 / 2, -1 / 2⟩
  | (2, true) => ⟨1 / 2, 1 / 2, -1 / 2, 1 / 2⟩

/-- Auxiliary polytope/octahedral helper. -/
theorem inner_octAxis (p q : Fin 3 × Bool) :
    ⟪octAxis p, octAxis q⟫_ℝ = if p.1 = q.1 then (if p.2 = q.2 then 1 else 0) else 1 / 2 := by
  rw [Quaternion.inner_def]; rcases p with ⟨i, b₁⟩; rcases q with ⟨j, b₂⟩
  fin_cases i <;> fin_cases j <;> cases b₁ <;> cases b₂ <;> simp [octAxis, qi_def] <;> norm_num

/-- Auxiliary polytope/octahedral helper. -/
theorem octAxis_injective : Function.Injective octAxis := by
  intro p q h
  have hip : ⟪octAxis p, octAxis q⟫_ℝ = 1 := by rw [h, inner_octAxis]; simp
  rw [inner_octAxis] at hip
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2] at hip
  exact Prod.ext h1 h2

/-- Auxiliary polytope/octahedral helper. -/
theorem image_octAxis_eq_octahedralCell_dualShift :
    (by classical exact Finset.univ.image octAxis) = octahedralCell dualShift := by
  classical
  ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_octahedralCell_dualShift_iff]
  refine ⟨fun ⟨⟨i, b⟩, h⟩ ↦ by subst h; fin_cases i <;> cases b <;> simp [octAxis], ?_⟩
  rintro (rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [⟨(0, false), rfl⟩, ⟨(0, true), rfl⟩, ⟨(1, false), rfl⟩, ⟨(2, false), rfl⟩,
    ⟨(2, true), rfl⟩, ⟨(1, true), rfl⟩]

private lemma card_and_sum_octahedralCell_dualShift :
    (octahedralCell dualShift).card = 6 ∧
      ∑ v ∈ octahedralCell dualShift, v = (3 * Real.sqrt 2) • dualShift := by
  classical
  rw [← image_octAxis_eq_octahedralCell_dualShift,
    Finset.card_image_of_injective _ octAxis_injective,
    Finset.sum_image (fun _ _ _ _ h ↦ octAxis_injective h)]
  refine ⟨by decide, ?_⟩
  rw [Fintype.sum_prod_type]; simp only [Fin.sum_univ_three, Fintype.sum_bool, octAxis,
    dualShift_def]
  have hsqrt : 3 * Real.sqrt 2 * (1 / Real.sqrt 2) = 3 := by
    rw [one_div, mul_inv_cancel_right₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]
  ext <;> simp [qi_def] <;> linarith

private lemma image_quatLeftMul_octahedralCell_dualShift {c : ℍ} (hc : c ∈ v24Dual) :
    (by classical exact (octahedralCell dualShift).image ((c * star dualShift) * ·)) =
      octahedralCell c := by
  classical
  let r := c * star dualShift
  have hr : r ∈ v24 := mul_mem_v24_of_v24Dual hc (star_mem_v24Dual_iff.mpr dualShift_mem_v24Dual)
  let L := quatLeftMulIsometry r (norm_eq_one_of_mem_v24 hr)
  have hrc : L dualShift = c := by
    change r * dualShift = c
    dsimp [r]; rw [mul_assoc, Quaternion.star_mul_self, normSq_dualShift, Quaternion.coe_one,
      mul_one]
  ext v; simp only [Finset.mem_image, mem_octahedralCell_iff]
  constructor
  · rintro ⟨u, ⟨hu24, hip⟩, hvu⟩
    change r * u = v at hvu
    rw [← hvu]; refine ⟨mul_mem_v24 hr hu24, ?_⟩
    change ⟪L u, c⟫_ℝ = 1 / Real.sqrt 2
    rw [← hrc, L.inner_map_map, hip]
  · rintro ⟨hv24, hip⟩
    refine ⟨L.symm v, ⟨mul_mem_v24 (star_mem_v24_iff.mpr hr) hv24, ?_⟩, L.apply_symm_apply v⟩
    rw [← L.inner_map_map, L.apply_symm_apply, hrc, hip]

/-- Every octahedral cell `octahedralCell c` (`c ∈ v24Dual`) has `6` vertices. -/
theorem card_octahedralCell {c : ℍ} (hc : c ∈ v24Dual) : (octahedralCell c).card = 6 := by
  classical
  have hr := mul_mem_v24_of_v24Dual hc (star_mem_v24Dual_iff.mpr dualShift_mem_v24Dual)
  have hinj : Function.Injective ((c * star dualShift) * · : ℍ → ℍ) :=
    (quatLeftMulIsometry _ (norm_eq_one_of_mem_v24 hr)).injective
  rw [← image_quatLeftMul_octahedralCell_dualShift hc, Finset.card_image_of_injective _ hinj,
    card_and_sum_octahedralCell_dualShift.1]

/-- The Euclidean centroid of `octahedralCell c` (`c ∈ v24Dual`) is `(1 / √2) • c`. -/
theorem centroid_octahedralCell {c : ℍ} (hc : c ∈ v24Dual) :
    (octahedralCell c).centroid ℝ id = (1 / Real.sqrt 2) • c := by
  classical
  have hne : (octahedralCell c).Nonempty :=
    Finset.card_pos.mp (by rw [card_octahedralCell hc]; decide)
  let r := c * star dualShift
  have hr : r ∈ v24 := mul_mem_v24_of_v24Dual hc (star_mem_v24Dual_iff.mpr dualShift_mem_v24Dual)
  have hinj : Function.Injective (r * · : ℍ → ℍ) :=
    (quatLeftMulIsometry r (norm_eq_one_of_mem_v24 hr)).injective
  have hrc : r * dualShift = c := by
    dsimp [r]; rw [mul_assoc, Quaternion.star_mul_self, normSq_dualShift, Quaternion.coe_one,
      mul_one]
  have hcoef : (6 : ℝ)⁻¹ * (3 * Real.sqrt 2) = 1 / Real.sqrt 2 := by
    rw [one_div]; apply eq_inv_of_mul_eq_one_left
    calc (6 : ℝ)⁻¹ * (3 * Real.sqrt 2) * Real.sqrt 2
        = (1 / 2 : ℝ) * (Real.sqrt 2 * Real.sqrt 2) := by ring
      _ = 1 := by rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rw [centroid_eq_smul_sum hne, card_octahedralCell hc, Nat.cast_ofNat,
    ← image_quatLeftMul_octahedralCell_dualShift hc, Finset.sum_image (fun _ _ _ _ h ↦ hinj h),
    ← Finset.mul_sum, card_and_sum_octahedralCell_dualShift.2, mul_smul_comm, hrc, smul_smul,
    hcoef]

/-- Radial normalization of the centroid of `octahedralCell c` (`c ∈ v24Dual`) onto $S^3$ recovers
the dual 24-cell vertex `c`. -/
theorem normalized_centroid_octahedralCell {c : ℍ} (hc : c ∈ v24Dual) :
    ‖(octahedralCell c).centroid ℝ id‖⁻¹ • (octahedralCell c).centroid ℝ id = c := by
  rw [centroid_octahedralCell hc, norm_smul, norm_eq_one_of_mem_v24Dual hc, mul_one,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2), smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul]

/-- `octahedralCell` is injective on `v24Dual`. -/
theorem injOn_octahedralCell_v24Dual : Set.InjOn octahedralCell (v24Dual : Set ℍ) :=
  fun _ hc₁ _ hc₂ heq ↦ by
    rw [← normalized_centroid_octahedralCell hc₁, ← normalized_centroid_octahedralCell hc₂, heq]

/-- The 24-cell has `24` octahedral 3-cells (`cells24.card = 24`). -/
@[simp, grind =]
theorem card_cells24 : cells24.card = 24 := by
  classical rw [cells24_def, Finset.card_image_of_injOn injOn_octahedralCell_v24Dual, card_v24Dual]

/-- The standard octahedral 3-cell `octahedralCell dualShift` has `12` unit-length edges in
`edges24` and `8` equilateral triangular faces in `triangles24`. -/
theorem card_edges_and_triangles_octahedralCell_dualShift :
    (tesseractEdges (octahedralCell dualShift)).card = 12 ∧
      (by classical exact (triangles24.filter fun T ↦ T ⊆ octahedralCell dualShift).card) = 8 := by
  classical
  let K := octahedralCell dualShift
  have hsub24 : K ⊆ v24 := fun x hx ↦ (mem_octahedralCell_iff.mp hx).1
  have hunit : ∀ x ∈ K, ‖x‖ = 1 := fun x hx ↦ norm_eq_one_of_mem_v24 (hsub24 hx)
  have hcard4 : ∀ k : Fin 3, (Finset.univ.filter fun q : Fin 3 × Bool ↦ k ≠ q.1).card = 4 := by
    decide
  have hdeg : ∀ v ∈ K, (K.filter fun w ↦ ⟪v, w⟫_ℝ = 1 / 2).card = 4 := by
    intro v hv; dsimp [K] at hv ⊢
    rw [← image_octAxis_eq_octahedralCell_dualShift] at hv ⊢
    rcases Finset.mem_image.mp hv with ⟨p, _, rfl⟩
    rw [Finset.filter_image, Finset.card_image_of_injective _ octAxis_injective]
    have hfeq : (Finset.univ.filter fun q : Fin 3 × Bool ↦ ⟪octAxis p, octAxis q⟫_ℝ = 1 / 2) =
        Finset.univ.filter fun q : Fin 3 × Bool ↦ p.1 ≠ q.1 := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, inner_octAxis]
      by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2]
    rw [hfeq]; exact hcard4 p.1
  have hedges : (tesseractEdges K).card = 12 := by
    have h2 := two_mul_card_tesseractEdges hunit
    rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul,
      card_and_sum_octahedralCell_dualShift.1] at h2; omega
  refine ⟨hedges, ?_⟩
  let octSets : Finset (Finset (Fin 3 × Bool)) :=
    Finset.univ.filter fun S ↦ S.card = 3 ∧ ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.1 ≠ q.1
  have hoctSets_card : octSets.card = 8 := by decide
  have hbij : (triangles24.filter fun T ↦ T ⊆ K) = octSets.image (fun S ↦ S.image octAxis) := by
    ext T; simp only [Finset.mem_filter, Finset.mem_image, mem_triangles24_iff, octSets,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, hcard, hpairs⟩, hTK⟩
      let S := Finset.univ.filter fun p : Fin 3 × Bool ↦ octAxis p ∈ T
      have hST : S.image octAxis = T := by
        ext x; simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨p, hp, hpx⟩ ↦ hpx ▸ hp, fun hxT ↦ ?_⟩
        have hxK : x ∈ octahedralCell dualShift := hTK hxT
        rw [← image_octAxis_eq_octahedralCell_dualShift] at hxK
        rcases Finset.mem_image.mp hxK with ⟨p, _, hpx⟩
        exact ⟨p, hpx ▸ hxT, hpx⟩
      refine ⟨S, ⟨by rw [← Finset.card_image_of_injective S octAxis_injective, hST, hcard],
        fun p hp q hq hpq h1 ↦ ?_⟩, hST⟩
      have hip := hpairs _ (Finset.mem_filter.mp hp).2 _ (Finset.mem_filter.mp hq).2
        (fun h ↦ hpq (octAxis_injective h))
      rw [inner_octAxis] at hip; by_cases h2 : p.2 = q.2 <;> simp [h1, h2] at hip
    · rintro ⟨S, ⟨hScard, hSpairs⟩, rfl⟩
      have hsubK : S.image octAxis ⊆ K := fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
        dsimp [K]; rw [← image_octAxis_eq_octahedralCell_dualShift]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ p)
      refine ⟨⟨hsubK.trans hsub24, by rw [Finset.card_image_of_injective S octAxis_injective,
        hScard], fun x hx y hy hxy ↦ ?_⟩, hsubK⟩
      rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
      simp [inner_octAxis, hSpairs p hp q hq (fun h ↦ hxy (h ▸ rfl))]
  have hinj_oct : Function.Injective (fun S : Finset (Fin 3 × Bool) ↦ S.image octAxis) :=
    fun S₁ S₂ h ↦ by ext p; simpa [octAxis_injective.eq_iff] using Finset.ext_iff.mp h (octAxis p)
  rw [hbij, Finset.card_image_of_injective _ hinj_oct, hoctSets_card]

private lemma image_dualShift_octahedralCell (v : ℍ) :
    (by classical exact (octahedralCell (star dualShift * v)).image (dualShift * ·)) =
      dualOctahedralCell v := by
  classical
  let c₀ := star dualShift * v
  have hisom (a b : ℍ) := (quatLeftMulIsometry dualShift norm_dualShift).inner_map_map a b
  have hLc₀ : dualShift * c₀ = v := by
    dsimp [c₀]; rw [← mul_assoc, Quaternion.self_mul_star, normSq_dualShift, Quaternion.coe_one,
      one_mul]
  have hcancel (c : ℍ) := (quatLeftMulIsometry dualShift norm_dualShift).apply_symm_apply c
  ext c; simp only [Finset.mem_image, mem_octahedralCell_iff, mem_dualOctahedralCell_iff]
  exact ⟨fun ⟨u, ⟨hu24, hip⟩, hcu⟩ ↦ hcu ▸ ⟨mul_mem_v24Dual_of_v24Dual_v24 dualShift_mem_v24Dual
      hu24, by rw [← hLc₀]; exact (hisom u c₀).trans hip⟩,
    fun ⟨hc, hip⟩ ↦ ⟨star dualShift * c, ⟨mul_mem_v24_of_v24Dual
      (star_mem_v24Dual_iff.mpr dualShift_mem_v24Dual) hc,
      by rw [← hisom (star dualShift * c) c₀]; simpa [quatLeftMulIsometry_apply, hLc₀] using
        congrArg (⟪·, v⟫_ℝ) (hcancel c) |>.trans hip⟩, hcancel c⟩⟩

/-- Dually, for every `v ∈ v24`, the dual octahedral cell `dualOctahedralCell v` in `v24Dual` has
`6` vertices. -/
theorem card_dualOctahedralCell {v : ℍ} (hv : v ∈ v24) : (dualOctahedralCell v).card = 6 := by
  classical
  rw [← image_dualShift_octahedralCell v,
    Finset.card_image_of_injective _ (mul_right_injective₀ dualShift_ne_zero),
    card_octahedralCell
      (mul_mem_v24Dual_of_v24Dual_v24 (star_mem_v24Dual_iff.mpr dualShift_mem_v24Dual) hv)]

/-- Dually, for every `v ∈ v24`, the Euclidean centroid of `dualOctahedralCell v` is
`(1 / √2) • v` (so its radial normalization onto $S^3$ equals `v`). -/
theorem centroid_dualOctahedralCell {v : ℍ} (hv : v ∈ v24) :
    (dualOctahedralCell v).centroid ℝ id = (1 / Real.sqrt 2) • v := by
  classical
  have hne : (dualOctahedralCell v).Nonempty :=
    Finset.card_pos.mp (by rw [card_dualOctahedralCell hv]; decide)
  have hc₀ := mul_mem_v24Dual_of_v24Dual_v24 (star_mem_v24Dual_iff.mpr dualShift_mem_v24Dual) hv
  have hne₀ : (octahedralCell (star dualShift * v)).Nonempty :=
    Finset.card_pos.mp (by rw [card_octahedralCell hc₀]; decide)
  have hsum : ∑ u ∈ octahedralCell (star dualShift * v), u =
      (6 : ℝ) • ((1 / Real.sqrt 2) • (star dualShift * v)) := by
    have hc := centroid_octahedralCell hc₀
    rw [centroid_eq_smul_sum hne₀, card_octahedralCell hc₀] at hc
    simpa [smul_smul] using congrArg ((6 : ℝ) • ·) hc
  rw [centroid_eq_smul_sum hne, card_dualOctahedralCell hv, ← image_dualShift_octahedralCell v,
    Finset.sum_image (fun _ _ _ _ h ↦ mul_right_injective₀ dualShift_ne_zero h),
    ← Finset.mul_sum, hsum, mul_smul_comm, mul_smul_comm, ← mul_assoc, Quaternion.self_mul_star,
    normSq_dualShift, Quaternion.coe_one, one_mul, smul_smul, smul_smul]
  congr 1; norm_num

/-- Radial normalization of the centroid of `dualOctahedralCell v` (`v ∈ v24`) onto $S^3$ recovers
`v`. -/
theorem normalized_centroid_dualOctahedralCell {v : ℍ} (hv : v ∈ v24) :
    ‖(dualOctahedralCell v).centroid ℝ id‖⁻¹ • (dualOctahedralCell v).centroid ℝ id = v := by
  rw [centroid_dualOctahedralCell hv, norm_smul, norm_eq_one_of_mem_v24 hv, mul_one,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2), smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul]

/-- At each vertex `v ∈ v24` of the 24-cell, exactly `6` octahedral 3-cells of `cells24` meet. -/
theorem card_cells24_containing_vertex {v : ℍ} (hv : v ∈ v24) :
    (by classical exact (cells24.filter fun C ↦ v ∈ C).card) = 6 := by
  classical
  have heq : (cells24.filter fun C ↦ v ∈ C) = (dualOctahedralCell v).image octahedralCell := by
    ext C; simp only [Finset.mem_filter, mem_cells24_iff, Finset.mem_image,
      mem_dualOctahedralCell_iff]
    exact ⟨fun ⟨⟨c, hc, hC⟩, hvC⟩ ↦ ⟨c, ⟨hc, by rw [real_inner_comm]; exact
        (mem_octahedralCell_iff.mp (hC ▸ hvC)).2⟩, hC⟩,
      fun ⟨c, ⟨hc, hip⟩, hC⟩ ↦ ⟨⟨c, hc, hC⟩,
        hC ▸ mem_octahedralCell_iff.mpr ⟨hv, by rwa [real_inner_comm]⟩⟩⟩
  rw [heq, Finset.card_image_of_injOn
    (injOn_octahedralCell_v24Dual.mono fun _ hc ↦ (mem_dualOctahedralCell_iff.mp hc).1),
    card_dualOctahedralCell hv]


end Papers.arxiv_2602_06095
