module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuriy Dementiev, Fedor Pribytkov, Danil
   Sagunov, "Subexponential Algorithm for High Multiplicity Fair Division of Mixed Instances via
   Stereometry", arXiv:2607.09327, https://arxiv.org/abs/2607.09327. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Geometry.Polyhedra.Polytope
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2607_09327.Defs

import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spherical Images of Convex Polyhedra: Basics, Facets, and Face Diagonals

This module formalizes Definition 1 (`main.tex:901-906`) of `arXiv:2607.09327` and develops the
spherical-image foundations for full-dimensional 3D convex polytopes: covering of `𝕊²` by vertex
spherical images `s(v)`, spherical convexity of each `s(v)`, pairwise disjoint interiors, unique
outward unit normals of 2D facets, and spherical images of face diagonals. Edge dual arcs and the
complete Alexandrov decomposition theorem (`thm:spherical`) are proved in `PolytopeEdges.lean`.

## Main definitions

- `Papers.arxiv_2607_09327.unitSphere`: the unit sphere `Metric.sphere 0 1` in `ℝᵗ`.
- `Papers.arxiv_2607_09327.IsSupportNormal`, `sphericalImage`: Definition 1 (`s(M)`).
- `Papers.arxiv_2607_09327.supportFace`: the exposed face of `P` maximizing `⟪u, ·⟫`.
- `Papers.arxiv_2607_09327.normalizeVec`, `slerpPoint`, `slerpArc`, `openSlerpArc`,
  `slerpMidpoint`, `IsSphericallyConvex`: spherical geodesic arcs and convexity on `𝕊²`.
- `Papers.arxiv_2607_09327.IsVertex`, `IsEdge`, `IsFacet`, `IsFaceDiagonal`: vertices, edges,
  2D facets, and face diagonals of a 3D convex polytope.
- `Papers.arxiv_2607_09327.facetNormal`: unique outward unit normal of a 2D facet.

## Main results

- `Papers.arxiv_2607_09327.sphericalImage_vertices_cover`
- `Papers.arxiv_2607_09327.sphericalImage_vertex_sphericallyConvex`
- `Papers.arxiv_2607_09327.sphericalImage_vertex_disjoint_interiors`
- `Papers.arxiv_2607_09327.IsFacet.existsUnique_normal`
- `Papers.arxiv_2607_09327.sphericalImage_facet_vertices_inter`
- `Papers.arxiv_2607_09327.sphericalImage_faceDiagonal_eq`
-/

public section

namespace Papers.arxiv_2607_09327

open scoped RealInnerProductSpace

/-- The unit sphere `𝕊^{t-1}` in `ℝᵗ`. -/
@[expose] public noncomputable def unitSphere (t : ℕ) : Set (EuclideanSpace ℝ (Fin t)) :=
  Metric.sphere 0 1

public theorem mem_unitSphere_iff {t : ℕ} {u : EuclideanSpace ℝ (Fin t)} :
    u ∈ unitSphere t ↔ ‖u‖ = 1 := by
  simp [unitSphere]

/-- `u` is an outward unit support normal to `Q` at `p`: `‖u‖ = 1` and `⟪u, x⟫ ≤ ⟪u, p⟫` for all
`x ∈ Q`. -/
public def IsSupportNormal {t : ℕ} (Q : Set (EuclideanSpace ℝ (Fin t)))
    (p u : EuclideanSpace ℝ (Fin t)) : Prop :=
  u ∈ unitSphere t ∧ ∀ x ∈ Q, ⟪u, x⟫ ≤ ⟪u, p⟫

public theorem isSupportNormal_iff {t : ℕ} {Q : Set (EuclideanSpace ℝ (Fin t))}
    {p u : EuclideanSpace ℝ (Fin t)} :
    IsSupportNormal Q p u ↔ u ∈ unitSphere t ∧ ∀ x ∈ Q, ⟪u, x⟫ ≤ ⟪u, p⟫ := Iff.rfl

/-- Definition 1 (`main.tex:901-906`): the spherical image `s(M)` of a point set `M` relative to
a convex set/surface `Q` in `ℝᵗ`. -/
public def sphericalImage {t : ℕ} (Q M : Set (EuclideanSpace ℝ (Fin t))) :
    Set (EuclideanSpace ℝ (Fin t)) :=
  {u | ∃ p ∈ M, IsSupportNormal Q p u}

public theorem mem_sphericalImage_iff {t : ℕ} {Q M : Set (EuclideanSpace ℝ (Fin t))}
    {u : EuclideanSpace ℝ (Fin t)} :
    u ∈ sphericalImage Q M ↔ ∃ p ∈ M, IsSupportNormal Q p u := Iff.rfl

public theorem sphericalImage_subset_unitSphere {t : ℕ}
    (Q M : Set (EuclideanSpace ℝ (Fin t))) :
    sphericalImage Q M ⊆ unitSphere t := by
  rintro u ⟨_, _, hu, _⟩
  exact hu

public theorem mem_sphericalImage_singleton_iff {t : ℕ} {Q : Set (EuclideanSpace ℝ (Fin t))}
    {p u : EuclideanSpace ℝ (Fin t)} :
    u ∈ sphericalImage Q {p} ↔ IsSupportNormal Q p u := by
  simp [mem_sphericalImage_iff]

/-- The exposed face of `P` maximizing `⟪u, ·⟫`. -/
public def supportFace (P : Set Vec3) (u : Vec3) : Set Vec3 :=
  {x ∈ P | ∀ y ∈ P, ⟪u, y⟫ ≤ ⟪u, x⟫}

public theorem mem_supportFace_iff {P : Set Vec3} {u x : Vec3} :
    x ∈ supportFace P u ↔ x ∈ P ∧ ∀ y ∈ P, ⟪u, y⟫ ≤ ⟪u, x⟫ := Iff.rfl

public theorem supportFace_subset (P : Set Vec3) (u : Vec3) : supportFace P u ⊆ P :=
  fun _ hx ↦ hx.1

public theorem supportFace_isExposed (P : Set Vec3) (u : Vec3) :
    IsExposed ℝ P (supportFace P u) :=
  fun _ ↦ ⟨innerSL ℝ u, rfl⟩

public theorem supportFace_isPolytopeFace {P : Set Vec3} (hP : Cslib.Polyhedra.IsPolytope P)
    (u : Vec3) : Cslib.Polyhedra.IsPolytopeFace P (supportFace P u) :=
  Cslib.Polyhedra.IsExposed.isPolytopeFace hP.convex (supportFace_isExposed P u)

public theorem supportFace_nonempty {P : Set Vec3} (hP : Cslib.Polyhedra.IsPolytope P)
    (hne : P.Nonempty) (u : Vec3) : (supportFace P u).Nonempty := by
  obtain ⟨x, hxP, hmax⟩ :=
    hP.isCompact.exists_isMaxOn hne (innerSL ℝ u).continuous.continuousOn
  exact ⟨x, hxP, fun y hy ↦ hmax hy⟩

public theorem supportFace_smul_pos (P : Set Vec3) {u : Vec3} {c : ℝ} (hc : 0 < c) :
    supportFace P (c • u) = supportFace P u := by
  ext x
  simp only [mem_supportFace_iff, real_inner_smul_left]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ mul_le_mul_iff_right₀ hc

/-- Normalize a vector in `ℝ³` to unit length (`0` maps to `0`). -/
@[expose] public noncomputable def normalizeVec (w : Vec3) : Vec3 :=
  ‖w‖⁻¹ • w

public theorem normalizeVec_eq_inv_norm_smul (w : Vec3) :
    normalizeVec w = ‖w‖⁻¹ • w := rfl

public theorem supportFace_normalizeVec (P : Set Vec3) {w : Vec3} (hw : w ≠ 0) :
    supportFace P (normalizeVec w) = supportFace P w :=
  supportFace_smul_pos P (inv_pos.mpr (norm_pos_iff.mpr hw))

public theorem normalizeVec_mem_unitSphere {w : Vec3} (hw : w ≠ 0) :
    normalizeVec w ∈ unitSphere 3 := by
  rw [mem_unitSphere_iff, normalizeVec, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]

public theorem normalizeVec_of_mem_unitSphere {u : Vec3} (hu : u ∈ unitSphere 3) :
    normalizeVec u = u := by
  rw [mem_unitSphere_iff] at hu
  simp [normalizeVec, hu]

public theorem normalizeVec_smul_pos {w : Vec3} {c : ℝ} (hc : 0 < c) :
    normalizeVec (c • w) = normalizeVec w := by
  simp only [normalizeVec, norm_smul, Real.norm_of_nonneg hc.le, mul_inv, smul_smul]
  have h : c⁻¹ * ‖w‖⁻¹ * c = ‖w‖⁻¹ := by
    rw [mul_right_comm, inv_mul_cancel₀ hc.ne', one_mul]
  rw [h]

/-- Point at parameter `t` along the normalized chord from `u` to `w` on `𝕊²`. -/
@[expose] public noncomputable def slerpPoint (u w : Vec3) (t : ℝ) : Vec3 :=
  normalizeVec ((1 - t) • u + t • w)

public theorem slerpPoint_eq_normalizeVec (u w : Vec3) (t : ℝ) :
    slerpPoint u w t = normalizeVec ((1 - t) • u + t • w) := rfl

/-- Closed spherical geodesic arc between `u` and `w` on `𝕊²`. -/
public noncomputable def slerpArc (u w : Vec3) : Set Vec3 :=
  slerpPoint u w '' Set.Icc (0 : ℝ) 1

public theorem mem_slerpArc_iff {u w x : Vec3} :
    x ∈ slerpArc u w ↔ ∃ t ∈ Set.Icc (0 : ℝ) 1, slerpPoint u w t = x := Iff.rfl

/-- Open spherical geodesic arc between `u` and `w` on `𝕊²`. -/
public noncomputable def openSlerpArc (u w : Vec3) : Set Vec3 :=
  slerpPoint u w '' Set.Ioo (0 : ℝ) 1

public theorem mem_openSlerpArc_iff {u w x : Vec3} :
    x ∈ openSlerpArc u w ↔ ∃ t ∈ Set.Ioo (0 : ℝ) 1, slerpPoint u w t = x := Iff.rfl

/-- Spherical midpoint of `u` and `w` on `𝕊²`. -/
@[expose] public noncomputable def slerpMidpoint (u w : Vec3) : Vec3 :=
  slerpPoint u w (1 / 2)

public theorem slerpPoint_zero {u w : Vec3} (hu : u ∈ unitSphere 3) :
    slerpPoint u w 0 = u := by
  simp [slerpPoint, normalizeVec_of_mem_unitSphere hu]

public theorem slerpPoint_one {u w : Vec3} (hw : w ∈ unitSphere 3) :
    slerpPoint u w 1 = w := by
  simp [slerpPoint, normalizeVec_of_mem_unitSphere hw]

public theorem slerpPoint_symm (u w : Vec3) (t : ℝ) :
    slerpPoint u w (1 - t) = slerpPoint w u t := by
  simp only [slerpPoint, sub_sub_cancel, add_comm]

public theorem slerpMidpoint_eq_normalize_add (u w : Vec3) :
    slerpMidpoint u w = normalizeVec (u + w) := by
  have h1 : (1 - (1 / 2 : ℝ)) • u + (1 / 2 : ℝ) • w = (1 / 2 : ℝ) • (u + w) := by
    rw [smul_add]; norm_num
  rw [slerpMidpoint, slerpPoint, h1, normalizeVec_smul_pos (by norm_num)]

public theorem slerpMidpoint_symm (u w : Vec3) :
    slerpMidpoint u w = slerpMidpoint w u := by
  rw [slerpMidpoint_eq_normalize_add, slerpMidpoint_eq_normalize_add, add_comm]

public theorem slerpMidpoint_mem_openSlerpArc (u w : Vec3) :
    slerpMidpoint u w ∈ openSlerpArc u w :=
  ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩

public theorem openSlerpArc_subset_slerpArc (u w : Vec3) :
    openSlerpArc u w ⊆ slerpArc u w :=
  Set.image_mono Set.Ioo_subset_Icc_self

public theorem slerpArc_symm (u w : Vec3) : slerpArc u w = slerpArc w u := by
  ext x
  simp only [slerpArc, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact ⟨1 - t, ⟨by linarith, by linarith⟩, by rw [← slerpPoint_symm, sub_sub_cancel]⟩
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact ⟨1 - t, ⟨by linarith, by linarith⟩, by rw [slerpPoint_symm]⟩

public theorem openSlerpArc_symm (u w : Vec3) : openSlerpArc u w = openSlerpArc w u := by
  ext x
  simp only [openSlerpArc, Set.mem_image, Set.mem_Ioo]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact ⟨1 - t, ⟨by linarith, by linarith⟩, by rw [← slerpPoint_symm, sub_sub_cancel]⟩
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact ⟨1 - t, ⟨by linarith, by linarith⟩, by rw [slerpPoint_symm]⟩

/-- For non-antipodal unit vectors `u, w` and `t ∈ [0, 1]`, `(1 - t) • u + t • w ≠ 0`. -/
public theorem chord_ne_zero_of_nonantipodal {u w : Vec3} (hu : u ∈ unitSphere 3)
    (hw : w ∈ unitSphere 3) (hanti : u + w ≠ 0) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) • u + t • w ≠ 0 := by
  intro h0
  rw [mem_unitSphere_iff] at hu hw
  have h1 : (1 - t) • u = -(t • w) := eq_neg_of_add_eq_zero_left h0
  have hnorm : ‖(1 - t) • u‖ = ‖-(t • w)‖ := congrArg norm h1
  rw [norm_neg, norm_smul, norm_smul, hu, hw, Real.norm_of_nonneg (by linarith),
    Real.norm_of_nonneg ht0, mul_one, mul_one] at hnorm
  have ht_half : t = 1 / 2 := by linarith
  subst ht_half
  have h2 : (1 / 2 : ℝ) • (u + w) = 0 := by
    rw [smul_add]; convert h0 using 2; norm_num
  rcases smul_eq_zero.mp h2 with hzero | hsum
  · norm_num at hzero
  · exact hanti hsum

public theorem slerpPoint_mem_unitSphere {u w : Vec3} (hu : u ∈ unitSphere 3)
    (hw : w ∈ unitSphere 3) (hanti : u + w ≠ 0) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    slerpPoint u w t ∈ unitSphere 3 :=
  normalizeVec_mem_unitSphere (chord_ne_zero_of_nonantipodal hu hw hanti ht0 ht1)

public theorem slerpArc_subset_unitSphere {u w : Vec3} (hu : u ∈ unitSphere 3)
    (hw : w ∈ unitSphere 3) (hanti : u + w ≠ 0) :
    slerpArc u w ⊆ unitSphere 3 := by
  rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
  exact slerpPoint_mem_unitSphere hu hw hanti ht0 ht1

public theorem continuousOn_slerpPoint {u w : Vec3} (hu : u ∈ unitSphere 3)
    (hw : w ∈ unitSphere 3) (hanti : u + w ≠ 0) :
    ContinuousOn (slerpPoint u w) (Set.Icc (0 : ℝ) 1) := by
  intro t ht
  have hlin : Continuous (fun s : ℝ ↦ (1 - s) • u + s • w) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hne : ‖(1 - t) • u + t • w‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (chord_ne_zero_of_nonantipodal hu hw hanti ht.1 ht.2)
  exact ((hlin.norm.continuousAt.inv₀ hne).smul hlin.continuousAt).continuousWithinAt

/-- Two distinct non-antipodal unit vectors are linearly independent. -/
public theorem unit_pair_linind {u w : Vec3} (hu : u ∈ unitSphere 3) (hw : w ∈ unitSphere 3)
    (hne : u ≠ w) (hanti : u + w ≠ 0) {a b : ℝ} (h : a • u + b • w = 0) : a = 0 ∧ b = 0 := by
  rw [mem_unitSphere_iff] at hu hw
  by_cases ha : a = 0
  · subst ha
    simp only [zero_smul, zero_add] at h
    rcases smul_eq_zero.mp h with hb | hw0
    · exact ⟨rfl, hb⟩
    · rw [hw0, norm_zero] at hw; norm_num at hw
  · exfalso
    have heq : a • u = (-b) • w := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left h
    have hnorm : |a| = |b| := by
      have := congrArg norm heq
      rw [norm_smul, norm_smul, hu, hw, mul_one, mul_one, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_neg] at this
      exact this
    rcases abs_eq_abs.mp hnorm with hba | hneg
    · rw [← hba] at h
      have : a • (u + w) = 0 := by rw [smul_add]; exact h
      rcases smul_eq_zero.mp this with h0 | hsum
      · exact ha h0
      · exact hanti hsum
    · have hb : b = -a := by linarith
      rw [hb] at h
      have : a • (u - w) = 0 := by
        rw [smul_sub]
        simpa [neg_smul, sub_eq_add_neg] using h
      rcases smul_eq_zero.mp this with h0 | hdiff
      · exact ha h0
      · exact hne (sub_eq_zero.mp hdiff)

/-- On `[0, 1]`, `slerpPoint u w` is injective whenever `u, w ∈ 𝕊²` are distinct and
non-antipodal. -/
public theorem slerpPoint_injOn {u w : Vec3} (hu : u ∈ unitSphere 3) (hw : w ∈ unitSphere 3)
    (hne : u ≠ w) (hanti : u + w ≠ 0) :
    Set.InjOn (slerpPoint u w) (Set.Icc (0 : ℝ) 1) := by
  intro t₁ ht₁ t₂ ht₂ heq
  set v₁ := (1 - t₁) • u + t₁ • w
  set v₂ := (1 - t₂) • u + t₂ • w
  have hv₁ : ‖v₁‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (chord_ne_zero_of_nonantipodal hu hw hanti ht₁.1 ht₁.2)
  have hv₂ : ‖v₂‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (chord_ne_zero_of_nonantipodal hu hw hanti ht₂.1 ht₂.2)
  set c : ℝ := ‖v₁‖ / ‖v₂‖
  have hv : v₁ = c • v₂ := by
    have h1 : ‖v₁‖⁻¹ • v₁ = ‖v₂‖⁻¹ • v₂ := heq
    have h2 := congrArg (fun z : Vec3 ↦ ‖v₁‖ • z) h1
    simp only [smul_smul, mul_inv_cancel₀ hv₁, one_smul] at h2
    simpa [c, div_eq_mul_inv] using h2
  have hcomb : ((1 - t₁) - c * (1 - t₂)) • u + (t₁ - c * t₂) • w = 0 := by
    have hdiff : v₁ - c • v₂ = 0 := sub_eq_zero.mpr hv
    calc ((1 - t₁) - c * (1 - t₂)) • u + (t₁ - c * t₂) • w
        = ((1 - t₁) • u + t₁ • w) - c • ((1 - t₂) • u + t₂ • w) := by
            simp only [smul_add, smul_sub, sub_smul, smul_smul, mul_sub, mul_one]
            abel
      _ = v₁ - c • v₂ := rfl
      _ = 0 := hdiff
  have ⟨hA, hB⟩ := unit_pair_linind hu hw hne hanti hcomb
  have hc : c = 1 := by linarith
  rw [hc, one_mul] at hB
  linarith

/-- Positive conical combinations of two non-antipodal unit vectors normalize to `slerpArc`. -/
public theorem mem_slerpArc_iff_exists_nonneg {u w x : Vec3} (hu : u ∈ unitSphere 3)
    (hw : w ∈ unitSphere 3) (hanti : u + w ≠ 0) :
    x ∈ slerpArc u w ↔
      x ∈ unitSphere 3 ∧
        ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 < a + b ∧ x = normalizeVec (a • u + b • w) := by
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨slerpPoint_mem_unitSphere hu hw hanti ht0 ht1, 1 - t, t, by linarith, ht0,
      by linarith, rfl⟩
  · rintro ⟨_, a, b, ha, hb, hab, rfl⟩
    refine ⟨b / (a + b), ⟨div_nonneg hb hab.le, (div_le_one hab).mpr (by linarith)⟩, ?_⟩
    have h1 : 1 - b / (a + b) = a / (a + b) := by field_simp; ring
    rw [slerpPoint, h1]
    have h2 : (a / (a + b)) • u + (b / (a + b)) • w = (a + b)⁻¹ • (a • u + b • w) := by
      simp only [smul_add, smul_smul, div_eq_inv_mul]
    rw [h2, normalizeVec_smul_pos (inv_pos.mpr hab)]

/-- Strictly positive conical combinations normalize to `openSlerpArc`. -/
public theorem mem_openSlerpArc_iff_exists_pos {u w x : Vec3} (hu : u ∈ unitSphere 3)
    (hw : w ∈ unitSphere 3) (hanti : u + w ≠ 0) :
    x ∈ openSlerpArc u w ↔
      x ∈ unitSphere 3 ∧ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ x = normalizeVec (a • u + b • w) := by
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact ⟨slerpPoint_mem_unitSphere hu hw hanti ht0.le ht1.le, 1 - t, t, by linarith, ht0, rfl⟩
  · rintro ⟨_, a, b, ha, hb, rfl⟩
    have hab : 0 < a + b := by linarith
    refine ⟨b / (a + b), ⟨div_pos hb hab, (div_lt_one hab).mpr (by linarith)⟩, ?_⟩
    have h1 : 1 - b / (a + b) = a / (a + b) := by field_simp; ring
    rw [slerpPoint, h1]
    have h2 : (a / (a + b)) • u + (b / (a + b)) • w = (a + b)⁻¹ • (a • u + b • w) := by
      simp only [smul_add, smul_smul, div_eq_inv_mul]
    rw [h2, normalizeVec_smul_pos (inv_pos.mpr hab)]

/-- Spherical convexity on `𝕊²`: contained in `𝕊²`, containing no antipodal pair, and closed
under spherical geodesic arcs. -/
public def IsSphericallyConvex (S : Set Vec3) : Prop :=
  S ⊆ unitSphere 3 ∧ ∀ u ∈ S, ∀ w ∈ S, u + w ≠ 0 ∧ slerpArc u w ⊆ S

public theorem isSphericallyConvex_iff {S : Set Vec3} :
    IsSphericallyConvex S ↔
      S ⊆ unitSphere 3 ∧ ∀ u ∈ S, ∀ w ∈ S, u + w ≠ 0 ∧ slerpArc u w ⊆ S := Iff.rfl

/-- A vertex (0-dimensional face / extreme point) of a polytope `P ⊆ ℝ³`. -/
public def IsVertex (P : Set Vec3) (v : Vec3) : Prop :=
  v ∈ P.extremePoints ℝ

public theorem isVertex_iff {P : Set Vec3} {v : Vec3} :
    IsVertex P v ↔ v ∈ P.extremePoints ℝ := Iff.rfl

public theorem IsVertex.mem {P : Set Vec3} {v : Vec3} (hv : IsVertex P v) : v ∈ P :=
  hv.1

/-- An edge (1-dimensional face) of a polytope `P ⊆ ℝ³` connecting distinct vertices `u` and `v`. -/
public def IsEdge (P : Set Vec3) (u v : Vec3) : Prop :=
  u ≠ v ∧ IsVertex P u ∧ IsVertex P v ∧ Cslib.Polyhedra.IsPolytopeFace P (segment ℝ u v)

public theorem isEdge_iff {P : Set Vec3} {u v : Vec3} :
    IsEdge P u v ↔ u ≠ v ∧ IsVertex P u ∧ IsVertex P v ∧
      Cslib.Polyhedra.IsPolytopeFace P (segment ℝ u v) := Iff.rfl

public theorem IsEdge.symm {P : Set Vec3} {u v : Vec3} (h : IsEdge P u v) : IsEdge P v u := by
  refine ⟨h.1.symm, h.2.2.1, h.2.1, ?_⟩
  rw [segment_symm]
  exact h.2.2.2

/-- A 2-dimensional facet of a polytope `P ⊆ ℝ³`. -/
public def IsFacet (P F : Set Vec3) : Prop :=
  Cslib.Polyhedra.IsPolytopeFace P F ∧ F.Nonempty ∧ Module.finrank ℝ (vectorSpan ℝ F) = 2

public theorem isFacet_iff {P F : Set Vec3} :
    IsFacet P F ↔ Cslib.Polyhedra.IsPolytopeFace P F ∧ F.Nonempty ∧
      Module.finrank ℝ (vectorSpan ℝ F) = 2 := Iff.rfl

public theorem IsFacet.isPolytopeFace {P F : Set Vec3} (h : IsFacet P F) :
    Cslib.Polyhedra.IsPolytopeFace P F := h.1

public theorem IsFacet.nonempty {P F : Set Vec3} (h : IsFacet P F) : F.Nonempty := h.2.1

public theorem IsFacet.finrank_eq_two {P F : Set Vec3} (h : IsFacet P F) :
    Module.finrank ℝ (vectorSpan ℝ F) = 2 := h.2.2

/-- A face diagonal of a polytope `P ⊆ ℝ³` on a facet `F`: two distinct vertices of `F` that
do not form an edge of `P`. -/
public def IsFaceDiagonal (P : Set Vec3) (u v : Vec3) (F : Set Vec3) : Prop :=
  u ≠ v ∧ IsFacet P F ∧ IsVertex P u ∧ IsVertex P v ∧ u ∈ F ∧ v ∈ F ∧ ¬ IsEdge P u v

public theorem isFaceDiagonal_iff {P : Set Vec3} {u v : Vec3} {F : Set Vec3} :
    IsFaceDiagonal P u v F ↔
      u ≠ v ∧ IsFacet P F ∧ IsVertex P u ∧ IsVertex P v ∧ u ∈ F ∧ v ∈ F ∧ ¬ IsEdge P u v :=
  Iff.rfl

public theorem IsFaceDiagonal.isFacet {P : Set Vec3} {u v : Vec3} {F : Set Vec3}
    (h : IsFaceDiagonal P u v F) : IsFacet P F := h.2.1

public theorem IsFaceDiagonal.symm {P : Set Vec3} {u v : Vec3} {F : Set Vec3}
    (h : IsFaceDiagonal P u v F) : IsFaceDiagonal P v u F :=
  ⟨h.1.symm, h.2.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.1, fun he ↦ h.2.2.2.2.2.2 he.symm⟩

/-! ### Part 1: Covering, Pointedness, Spherical Convexity, and Disjoint Interiors -/

/-- The vertex spherical images `s(v)` cover `𝕊²`. -/
public theorem sphericalImage_vertices_cover {P : Set Vec3} (hP : Cslib.Polyhedra.IsPolytope P)
    (hne : P.Nonempty) :
    (⋃ v ∈ P.extremePoints ℝ, sphericalImage P {v}) = unitSphere 3 := by
  ext u
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, ⟨_, ⟨_, rfl⟩, hu⟩⟩
    exact sphericalImage_subset_unitSphere P {v} hu
  · intro hu
    have hF_face := supportFace_isPolytopeFace hP u
    have hF_ne := supportFace_nonempty hP hne u
    have hF_ext_ne := (hF_face.isPolytope hP).extremePoints_nonempty hF_ne
    obtain ⟨v, hvF⟩ := hF_ext_ne
    rw [hF_face.extremePoints_eq] at hvF
    refine Set.mem_iUnion₂.mpr ⟨v, hvF.1, ?_⟩
    rw [mem_sphericalImage_singleton_iff, isSupportNormal_iff]
    exact ⟨hu, hvF.2.2⟩

/-- Pointedness of the normal cone at any boundary point of a full-dimensional polytope `P`:
if `ball o r ⊆ P` with `r > 0`, then every outward unit normal `u` at `p ∈ P` satisfies
`r / 2 ≤ ⟪u, p - o⟫`. -/
public theorem inner_sub_interior_pos {P : Set Vec3} {o p u : Vec3} {r : ℝ}
    (hr : 0 < r) (hball : Metric.ball o r ⊆ P) (hu : IsSupportNormal P p u) :
    r / 2 ≤ ⟪u, p - o⟫ := by
  have hu1 : ‖u‖ = 1 := mem_unitSphere_iff.mp hu.1
  have hmem : o + (r / 2) • u ∈ P := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu1,
      Real.norm_of_nonneg (by linarith), mul_one]
    linarith
  have hle := hu.2 (o + (r / 2) • u) hmem
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu1] at hle
  rw [inner_sub_right]
  linarith

/-- Every vertex spherical image `s(v)` of a full-dimensional polytope `P ⊆ ℝ³` is spherically
convex on `𝕊²`. -/
public theorem sphericalImage_vertex_sphericallyConvex {P : Set Vec3}
    (hInt : (interior P).Nonempty) (v : Vec3) :
    IsSphericallyConvex (sphericalImage P {v}) := by
  obtain ⟨o, ho⟩ := hInt
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ho)
  refine ⟨sphericalImage_subset_unitSphere P {v}, fun u hu w hw ↦ ?_⟩
  rw [mem_sphericalImage_singleton_iff] at hu hw
  have hu_pos : r / 2 ≤ ⟪u, v - o⟫ := inner_sub_interior_pos hr hball hu
  have hw_pos : r / 2 ≤ ⟪w, v - o⟫ := inner_sub_interior_pos hr hball hw
  have hanti : u + w ≠ 0 := by
    intro h0
    have : ⟪u + w, v - o⟫ = 0 := by rw [h0, inner_zero_left]
    rw [inner_add_left] at this
    linarith
  refine ⟨hanti, ?_⟩
  rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
  rw [mem_sphericalImage_singleton_iff, isSupportNormal_iff]
  refine ⟨slerpPoint_mem_unitSphere hu.1 hw.1 hanti ht0 ht1, fun x hx ↦ ?_⟩
  have hne := chord_ne_zero_of_nonantipodal hu.1 hw.1 hanti ht0 ht1
  have hinv : 0 < ‖(1 - t) • u + t • w‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hne)
  simp only [slerpPoint, normalizeVec, real_inner_smul_left]
  refine mul_le_mul_of_nonneg_left ?_ hinv.le
  simp only [inner_add_left, real_inner_smul_left]
  have h1 := mul_le_mul_of_nonneg_left (hu.2 x hx) (show 0 ≤ 1 - t by linarith)
  have h2 := mul_le_mul_of_nonneg_left (hw.2 x hx) ht0
  linarith

/-- Pairwise disjoint sphere-relative interiors of vertex spherical images: if `v₁ ≠ v₂` are
points of `P` and `u ∈ s(v₂)`, then no open ball around `u` on `𝕊²` is contained in `s(v₁)`. -/
public theorem sphericalImage_vertex_disjoint_interiors {P : Set Vec3} {v₁ v₂ : Vec3}
    (hne : v₁ ≠ v₂) (hv₁ : v₁ ∈ P) (hv₂ : v₂ ∈ P) {u : Vec3} (hu₂ : u ∈ sphericalImage P {v₂}) :
    ∀ δ : ℝ, 0 < δ → ¬ (Metric.ball u δ ∩ unitSphere 3 ⊆ sphericalImage P {v₁}) := by
  intro δ hδ hsub
  have hu_mem : u ∈ sphericalImage P {v₁} :=
    hsub ⟨Metric.mem_ball_self hδ, sphericalImage_subset_unitSphere P {v₂} hu₂⟩
  rw [mem_sphericalImage_singleton_iff] at hu_mem hu₂
  have hinner_eq : ⟪u, v₂⟫ = ⟪u, v₁⟫ := le_antisymm (hu_mem.2 v₂ hv₂) (hu₂.2 v₁ hv₁)
  set d : Vec3 := v₂ - v₁
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne.symm
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
  have hud : ⟪u, d⟫ = 0 := by rw [inner_sub_right]; linarith
  have hu1 : ‖u‖ = 1 := mem_unitSphere_iff.mp hu_mem.1
  set ε : ℝ := min (1 / (2 * ‖d‖)) (δ / (4 * ‖d‖))
  have hε_pos : 0 < ε := by positivity
  have hεd_δ : ε * ‖d‖ ≤ δ / 4 := by
    have h1 : ε ≤ δ / (4 * ‖d‖) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hd_pos.le
    have h3 : (δ / (4 * ‖d‖)) * ‖d‖ = δ / 4 := by field_simp
    linarith
  set w : Vec3 := u + ε • d
  have hw_sq : ‖w‖ ^ 2 = 1 + (ε * ‖d‖) ^ 2 := by
    rw [norm_add_sq_real, hu1, real_inner_smul_right, hud, norm_smul,
      Real.norm_of_nonneg hε_pos.le]
    ring
  have hw_ge_one : 1 ≤ ‖w‖ := by
    have h1 : (1 : ℝ) ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith [hw_sq, sq_nonneg (ε * ‖d‖)]
    nlinarith [norm_nonneg w]
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  set u' : Vec3 := normalizeVec w
  have hu'_ball : u' ∈ Metric.ball u δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsplit : u' - u = (‖w‖⁻¹ - 1) • w + ε • d := by
      simp only [u', normalizeVec, sub_smul, one_smul, w]
      abel
    have hdiff_norm : |‖w‖ - 1| ≤ ε * ‖d‖ := by
      have h1 : ‖w‖ ≤ 1 + ε * ‖d‖ := by
        calc ‖w‖ = ‖u + ε • d‖ := rfl
          _ ≤ ‖u‖ + ‖ε • d‖ := norm_add_le _ _
          _ = 1 + ε * ‖d‖ := by rw [hu1, norm_smul, Real.norm_of_nonneg hε_pos.le]
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hterm1 : ‖(‖w‖⁻¹ - 1) • w‖ ≤ ε * ‖d‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hw_pos : 0 < ‖w‖ := by linarith
      have heq : |‖w‖⁻¹ - 1| * ‖w‖ = |1 - ‖w‖| := by
        calc |‖w‖⁻¹ - 1| * ‖w‖ = |‖w‖⁻¹ - 1| * |‖w‖| := by rw [abs_of_pos hw_pos]
          _ = |(‖w‖⁻¹ - 1) * ‖w‖| := (abs_mul _ _).symm
          _ = |1 - ‖w‖| := by rw [sub_mul, inv_mul_cancel₀ hw_pos.ne', one_mul]
      rw [heq, abs_sub_comm]
      exact hdiff_norm
    have hterm2 : ‖ε • d‖ = ε * ‖d‖ := by rw [norm_smul, Real.norm_of_nonneg hε_pos.le]
    calc ‖u' - u‖ = ‖(‖w‖⁻¹ - 1) • w + ε • d‖ := by rw [hsplit]
      _ ≤ ‖(‖w‖⁻¹ - 1) • w‖ + ‖ε • d‖ := norm_add_le _ _
      _ ≤ ε * ‖d‖ + ε * ‖d‖ := by linarith
      _ < δ := by linarith
  have hu'_mem : u' ∈ sphericalImage P {v₁} :=
    hsub ⟨hu'_ball, normalizeVec_mem_unitSphere hw_ne⟩
  rw [mem_sphericalImage_singleton_iff] at hu'_mem
  have hle := hu'_mem.2 v₂ hv₂
  have hinner_u' : ⟪u', d⟫ ≤ 0 := by rw [inner_sub_right]; linarith
  have hpos_inner : 0 < ⟪u', d⟫ := by
    simp only [u', normalizeVec, w, real_inner_smul_left, inner_add_left, hud,
      zero_add, real_inner_self_eq_norm_sq]
    have hw_pos : 0 < ‖u + ε • d‖ := by linarith
    positivity
  linarith

/-! ### Part 2: Facets, Unique Outward Unit Normals, and Face Diagonals -/

public theorem finrank_vec3 : Module.finrank ℝ Vec3 = 3 := by simp

public theorem finrank_vectorSpan_eq_three_of_interior_nonempty {S : Set Vec3}
    (hInt : (interior S).Nonempty) : Module.finrank ℝ (vectorSpan ℝ S) = 3 := by
  obtain ⟨o, ho⟩ := hInt
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ho)
  have htop : vectorSpan ℝ S = ⊤ := by
    rw [eq_top_iff]
    intro v _
    by_cases hv : v = 0
    · subst hv; exact Submodule.zero_mem _
    · set t : ℝ := r / (2 * ‖v‖)
      have ht : 0 < t := by positivity
      have hoS : o ∈ S := interior_subset ho
      have hmem : o + t • v ∈ S := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht.le]
        have : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp
        linarith
      have hdiff : t • v ∈ vectorSpan ℝ S := by
        have := vsub_mem_vectorSpan ℝ hmem hoS
        simpa using this
      have := (vectorSpan ℝ S).smul_mem t⁻¹ hdiff
      simpa [smul_smul, inv_mul_cancel₀ ht.ne'] using this
  rw [htop, finrank_top]
  simp

private lemma eq_or_eq_neg_of_finrank_eq_one {W : Submodule ℝ Vec3}
    (hdim : Module.finrank ℝ W = 1) {u n : Vec3} (huW : u ∈ W) (hnW : n ∈ W)
    (hu : u ∈ unitSphere 3) (hn : n ∈ unitSphere 3) : u = n ∨ u = -n := by
  rw [mem_unitSphere_iff] at hu hn
  have hn_ne : (⟨n, hnW⟩ : W) ≠ 0 := by
    intro h0
    have : n = 0 := congrArg Subtype.val h0
    rw [this, norm_zero] at hn; norm_num at hn
  have hspan_top : Submodule.span ℝ {(⟨n, hnW⟩ : W)} = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_singleton hn_ne, hdim]
  have hmem : (⟨u, huW⟩ : W) ∈ Submodule.span ℝ {(⟨n, hnW⟩ : W)} := by
    rw [hspan_top]; trivial
  rw [Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  have huc : u = c • n := (congrArg Subtype.val hc).symm
  have hcnorm : |c| = 1 := by
    have := congrArg norm huc
    rw [hu, norm_smul, hn, mul_one, Real.norm_eq_abs] at this
    exact this.symm
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hcnorm with rfl | rfl
  · left; simpa using huc
  · right; simpa using huc

private lemma mem_orthogonal_vectorSpan_of_subset_supportFace {P F : Set Vec3} {v : Vec3}
    (hsub : F ⊆ supportFace P v) : v ∈ (vectorSpan ℝ F)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro z hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      have haF := hsub ha
      have hbF := hsub hb
      have heq : ⟪v, a⟫ = ⟪v, b⟫ := le_antisymm (hbF.2 a haF.1) (haF.2 b hbF.1)
      dsimp only
      rw [vsub_eq_sub, real_inner_comm, inner_sub_right]
      linarith
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul c x _ hx => rw [real_inner_smul_left, hx, mul_zero]

/-- Every 2D facet `F` of a full-dimensional 3D polytope `P` has a unique outward unit normal
`n ∈ 𝕊²` such that `F = supportFace P n`. -/
public theorem IsFacet.existsUnique_normal {P F : Set Vec3} (hP : Cslib.Polyhedra.IsPolytope P)
    (hInt : (interior P).Nonempty) (hF : IsFacet P F) :
    ∃! n : Vec3, n ∈ unitSphere 3 ∧ F = supportFace P n := by
  obtain ⟨hF_face, hF_ne, hF_dim⟩ := hF
  have hExp := hF_face.isExposed hP
  obtain ⟨ℓ, hℓ⟩ := hExp hF_ne
  set w : Vec3 := (InnerProductSpace.toDual ℝ Vec3).symm ℓ
  have hw_eq : ∀ x : Vec3, ⟪w, x⟫ = ℓ x := fun x ↦ by simp [w]
  have hFw : F = supportFace P w := by
    rw [hℓ]
    ext x
    simp [mem_supportFace_iff, hw_eq]
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hFP : F = P := by
      rw [hFw, hw0]
      ext x
      simp [mem_supportFace_iff]
    have h3 := finrank_vectorSpan_eq_three_of_interior_nonempty (hFP ▸ hInt)
    omega
  set n : Vec3 := normalizeVec w
  have hn_unit : n ∈ unitSphere 3 := normalizeVec_mem_unitSphere hw_ne
  have hFn : F = supportFace P n := by
    rw [hFw, ← supportFace_smul_pos P (inv_pos.mpr (norm_pos_iff.mpr hw_ne))]
    rfl
  refine ⟨n, ⟨hn_unit, hFn⟩, fun u ⟨hu_unit, hFu⟩ ↦ ?_⟩
  have hn_orth := mem_orthogonal_vectorSpan_of_subset_supportFace hFn.subset
  have hu_orth := mem_orthogonal_vectorSpan_of_subset_supportFace hFu.subset
  have hdim_orth : Module.finrank ℝ (vectorSpan ℝ F)ᗮ = 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (vectorSpan ℝ F)
    have h3 : Module.finrank ℝ Vec3 = 3 := by simp
    omega
  rcases eq_or_eq_neg_of_finrank_eq_one hdim_orth hu_orth hn_orth hu_unit hn_unit with rfl | rfl
  · rfl
  · exfalso
    obtain ⟨o, ho⟩ := hInt
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ho)
    obtain ⟨p, hpF⟩ := hF_ne
    have h1 := inner_sub_interior_pos hr hball ⟨hn_unit, (hFn ▸ hpF).2⟩
    have h2 := inner_sub_interior_pos hr hball ⟨hu_unit, (hFu ▸ hpF).2⟩
    rw [inner_neg_left] at h2
    linarith

/-- The unique outward unit normal `n_F ∈ 𝕊²` of a 2D facet `F` of a full-dimensional polytope `P`.
-/
public noncomputable def facetNormal {P F : Set Vec3} (hP : Cslib.Polyhedra.IsPolytope P)
    (hInt : (interior P).Nonempty) (hF : IsFacet P F) : Vec3 :=
  (hF.existsUnique_normal hP hInt).choose

public theorem facetNormal_mem_unitSphere {P F : Set Vec3} (hP : Cslib.Polyhedra.IsPolytope P)
    (hInt : (interior P).Nonempty) (hF : IsFacet P F) :
    facetNormal hP hInt hF ∈ unitSphere 3 :=
  (hF.existsUnique_normal hP hInt).choose_spec.1.1

public theorem supportFace_facetNormal {P F : Set Vec3} (hP : Cslib.Polyhedra.IsPolytope P)
    (hInt : (interior P).Nonempty) (hF : IsFacet P F) :
    supportFace P (facetNormal hP hInt hF) = F :=
  (hF.existsUnique_normal hP hInt).choose_spec.1.2.symm

/-- Any outward unit vector `u ∈ 𝕊²` whose support face contains a 2D facet `F` must equal
`facetNormal hP hInt hF`. -/
public theorem eq_facetNormal_of_subset_supportFace {P F : Set Vec3}
    (hP : Cslib.Polyhedra.IsPolytope P) (hInt : (interior P).Nonempty) (hF : IsFacet P F)
    {u : Vec3} (hu : u ∈ unitSphere 3) (hsub : F ⊆ supportFace P u) :
    u = facetNormal hP hInt hF := by
  set n := facetNormal hP hInt hF
  have hn_unit := facetNormal_mem_unitSphere hP hInt hF
  have hn_sub : F ⊆ supportFace P n := by rw [supportFace_facetNormal]
  have hdim_orth : Module.finrank ℝ (vectorSpan ℝ F)ᗮ = 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (vectorSpan ℝ F)
    have h3 : Module.finrank ℝ Vec3 = 3 := by simp
    have h2 := hF.2.2
    omega
  rcases eq_or_eq_neg_of_finrank_eq_one hdim_orth
      (mem_orthogonal_vectorSpan_of_subset_supportFace hsub)
      (mem_orthogonal_vectorSpan_of_subset_supportFace hn_sub) hu hn_unit with rfl | rfl
  · rfl
  · exfalso
    obtain ⟨o, ho⟩ := hInt
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ho)
    obtain ⟨p, hpF⟩ := hF.2.1
    have h1 := inner_sub_interior_pos hr hball ⟨hn_unit, (hn_sub hpF).2⟩
    have h2 := inner_sub_interior_pos hr hball ⟨hu, (hsub hpF).2⟩
    rw [inner_neg_left] at h2
    linarith

/-- The intersection of `s(v)` over all vertices `v` of a facet `F` is `{facetNormal hP hInt hF}`.
-/
public theorem sphericalImage_facet_vertices_inter {P F : Set Vec3}
    (hP : Cslib.Polyhedra.IsPolytope P) (hInt : (interior P).Nonempty) (hF : IsFacet P F) :
    (⋂ v ∈ P.extremePoints ℝ ∩ F, sphericalImage P {v}) = {facetNormal hP hInt hF} := by
  ext u
  simp only [Set.mem_iInter, mem_sphericalImage_singleton_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    have hVne : (P.extremePoints ℝ ∩ F).Nonempty := by
      rw [← hF.1.extremePoints_eq]
      exact (hF.1.isPolytope hP).extremePoints_nonempty hF.2.1
    obtain ⟨v₀, hv₀⟩ := hVne
    have hu_unit : u ∈ unitSphere 3 := (h v₀ hv₀).1
    refine eq_facetNormal_of_subset_supportFace hP hInt hF hu_unit ?_
    have hhull : F = convexHull ℝ (P.extremePoints ℝ ∩ F) :=
      hF.1.eq_convexHull_extremePoints_inter hP
    rw [hhull]
    refine convexHull_min ?_ (supportFace_isPolytopeFace hP u).convex
    intro v hv
    exact ⟨hF.1.subset hv.2, (h v hv).2⟩
  · rintro rfl v ⟨_, hvF⟩
    rw [← supportFace_facetNormal hP hInt hF] at hvF
    exact ⟨facetNormal_mem_unitSphere hP hInt hF, hvF.2⟩

/-- For any two points `u, v ∈ P`, `s({u}) ∩ s({v}) = s(openSegment ℝ u v)`. -/
public theorem sphericalImage_inter_eq_openSegment {P : Set Vec3} {u v : Vec3}
    (huP : u ∈ P) (hvP : v ∈ P) :
    sphericalImage P {u} ∩ sphericalImage P {v} = sphericalImage P (openSegment ℝ u v) := by
  ext w
  rw [Set.mem_inter_iff, mem_sphericalImage_singleton_iff, mem_sphericalImage_singleton_iff,
    mem_sphericalImage_iff]
  constructor
  · rintro ⟨⟨hw_unit, hwu⟩, ⟨_, hwv⟩⟩
    refine ⟨(1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v,
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩, hw_unit, fun x hx ↦ ?_⟩
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linarith [hwu x hx, hwv x hx]
  · rintro ⟨_, ⟨a, b, ha, hb, hab, rfl⟩, hw_unit, hwp⟩
    have h1 : ⟪w, u⟫ ≤ ⟪w, a • u + b • v⟫ := hwp u huP
    have h2 : ⟪w, v⟫ ≤ ⟪w, a • u + b • v⟫ := hwp v hvP
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at h1 h2
    have h1' : b * ⟪w, u⟫ ≤ b * ⟪w, v⟫ := by
      have hba : 1 - a = b := by linarith
      calc b * ⟪w, u⟫ = (1 - a) * ⟪w, u⟫ := by rw [hba]
        _ = ⟪w, u⟫ - a * ⟪w, u⟫ := by ring
        _ ≤ b * ⟪w, v⟫ := by linarith
    have h2' : a * ⟪w, v⟫ ≤ a * ⟪w, u⟫ := by
      have hab' : 1 - b = a := by linarith
      calc a * ⟪w, v⟫ = (1 - b) * ⟪w, v⟫ := by rw [hab']
        _ = ⟪w, v⟫ - b * ⟪w, v⟫ := by ring
        _ ≤ a * ⟪w, u⟫ := by linarith
    have heq : ⟪w, u⟫ = ⟪w, v⟫ :=
      le_antisymm (le_of_mul_le_mul_left h1' hb) (le_of_mul_le_mul_left h2' ha)
    have hval : ⟪w, a • u + b • v⟫ = ⟪w, u⟫ := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, ← heq, ← add_mul, hab,
        one_mul]
    refine ⟨⟨hw_unit, fun x hx ↦ (hwp x hx).trans_eq hval⟩,
      ⟨hw_unit, fun x hx ↦ (hwp x hx).trans_eq (hval.trans heq)⟩⟩

/-- Any 1-dimensional polytope face containing two distinct vertices `u, v` equals `segment ℝ u v`.
-/
private lemma eq_segment_of_finrank_eq_one {P G : Set Vec3}
    (hG : Cslib.Polyhedra.IsPolytopeFace P G)
    {u v : Vec3} (huv : u ≠ v) (huV : IsVertex P u) (hvV : IsVertex P v)
    (huG : u ∈ G) (hvG : v ∈ G) (hdim : Module.finrank ℝ (vectorSpan ℝ G) = 1) :
    G = segment ℝ u v := by
  apply Set.Subset.antisymm
  · intro x hxG
    have hvu_mem : v - u ∈ vectorSpan ℝ G := by
      simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hvG huG
    have hvu_ne : (⟨v - u, hvu_mem⟩ : vectorSpan ℝ G) ≠ 0 := by
      intro h0
      exact huv (sub_eq_zero.mp (congrArg Subtype.val h0)).symm
    have hspan_top : Submodule.span ℝ {(⟨v - u, hvu_mem⟩ : vectorSpan ℝ G)} = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [finrank_span_singleton hvu_ne, hdim]
    have hxu_mem : x - u ∈ vectorSpan ℝ G := by
      simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hxG huG
    have hmem : (⟨x - u, hxu_mem⟩ : vectorSpan ℝ G) ∈
        Submodule.span ℝ {(⟨v - u, hvu_mem⟩ : vectorSpan ℝ G)} := by
      rw [hspan_top]; trivial
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨t, ht⟩ := hmem
    have hsub : x - u = t • (v - u) := (congrArg Subtype.val ht).symm
    have hxt : x = (1 - t) • u + t • v := by
      have h1 : x = t • (v - u) + u := sub_eq_iff_eq_add.mp hsub
      rw [h1, smul_sub, sub_smul, one_smul]
      abel
    have ht0 : 0 ≤ t := by
      by_contra hlt
      push Not at hlt
      have h1mt : 0 < 1 - t := by linarith
      have hnt : 0 < -t := by linarith
      have hu_open : u ∈ openSegment ℝ x v := by
        refine ⟨1 / (1 - t), -t / (1 - t), by positivity, by positivity, ?_, ?_⟩
        · field_simp; ring
        · rw [hxt, smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
          have c1 : (1 / (1 - t)) * (1 - t) = 1 := by field_simp
          have c2 : (1 / (1 - t)) * t + -t / (1 - t) = 0 := by field_simp; ring
          rw [c1, c2, one_smul, zero_smul, add_zero]
      have hux : x = u := huV.2 (hG.subset hxG) hvV.1 hu_open
      have ht0' : t • (v - u) = 0 := by rw [← hsub, hux, sub_self]
      rcases smul_eq_zero.mp ht0' with htzero | hvu0
      · linarith
      · exact huv (sub_eq_zero.mp hvu0).symm
    have ht1 : t ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have htpos : 0 < t := by linarith
      have htm1 : 0 < t - 1 := by linarith
      have hv_open : v ∈ openSegment ℝ u x := by
        refine ⟨(t - 1) / t, 1 / t, by positivity, by positivity, ?_, ?_⟩
        · field_simp; ring
        · rw [hxt, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
          have c1 : (t - 1) / t + (1 / t) * (1 - t) = 0 := by field_simp; ring
          have c2 : (1 / t) * t = 1 := by field_simp
          rw [c1, c2, zero_smul, zero_add, one_smul]
      exact huv (hvV.2 huV.1 (hG.subset hxG) hv_open)
    exact ⟨1 - t, t, by linarith, ht0, by ring, hxt.symm⟩
  · exact hG.convex.segment_subset huG hvG

/-- For any face diagonal `u v` of a facet `F` of `P`, both `s({u}) ∩ s({v})` and
`s(openSegment ℝ u v)` equal the singleton `{facetNormal hP hInt hF}`. -/
public theorem sphericalImage_faceDiagonal_eq {P F : Set Vec3} (hP : Cslib.Polyhedra.IsPolytope P)
    (hInt : (interior P).Nonempty) {u v : Vec3} (hdiag : IsFaceDiagonal P u v F) :
    sphericalImage P {u} ∩ sphericalImage P {v} = {facetNormal hP hInt hdiag.isFacet} ∧
    sphericalImage P (openSegment ℝ u v) = {facetNormal hP hInt hdiag.isFacet} := by
  obtain ⟨huv, hF, huV, hvV, huF, hvF, hnotEdge⟩ := hdiag
  have hEq : sphericalImage P {u} ∩ sphericalImage P {v} = {facetNormal hP hInt hF} := by
    ext w
    simp only [Set.mem_inter_iff, mem_sphericalImage_singleton_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hwu, hwv⟩
      set G : Set Vec3 := F ∩ supportFace P w
      have hG_face : Cslib.Polyhedra.IsPolytopeFace P G :=
        hF.1.inter (supportFace_isPolytopeFace hP w)
      have huG : u ∈ G := ⟨huF, huV.1, hwu.2⟩
      have hvG : v ∈ G := ⟨hvF, hvV.1, hwv.2⟩
      have hle2 : Module.finrank ℝ (vectorSpan ℝ G) ≤ 2 := by
        rw [← hF.2.2]
        exact Submodule.finrank_mono (vectorSpan_mono ℝ Set.inter_subset_left)
      have hge1 : 1 ≤ Module.finrank ℝ (vectorSpan ℝ G) := by
        have hvu_mem : v - u ∈ vectorSpan ℝ G := by
          simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hvG huG
        have hvu_ne : (⟨v - u, hvu_mem⟩ : vectorSpan ℝ G) ≠ 0 := by
          intro h0; exact huv (sub_eq_zero.mp (congrArg Subtype.val h0)).symm
        have := finrank_span_singleton (K := ℝ) hvu_ne
        have hle := Submodule.finrank_le (Submodule.span ℝ {(⟨v - u, hvu_mem⟩ : vectorSpan ℝ G)})
        omega
      have hdim2 : Module.finrank ℝ (vectorSpan ℝ G) = 2 := by
        by_contra hne2
        have hdim1 : Module.finrank ℝ (vectorSpan ℝ G) = 1 := by omega
        have hGseg : G = segment ℝ u v :=
          eq_segment_of_finrank_eq_one hG_face huv huV hvV huG hvG hdim1
        exact hnotEdge ⟨huv, huV, hvV, hGseg ▸ hG_face⟩
      have hvs_eq : vectorSpan ℝ G = vectorSpan ℝ F :=
        Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ Set.inter_subset_left)
          (by rw [hdim2, hF.2.2])
      have has_eq : affineSpan ℝ G = affineSpan ℝ F := by
        refine AffineSubspace.ext_of_direction_eq ?_ ⟨u, subset_affineSpan ℝ G huG,
          subset_affineSpan ℝ F huF⟩
        rw [direction_affineSpan, direction_affineSpan, hvs_eq]
      have hGF : G = F := by
        rw [← hG_face.inter_affineSpan_eq hP ⟨u, huG⟩, has_eq,
          hF.1.inter_affineSpan_eq hP hF.2.1]
      have hFsub : F ⊆ supportFace P w := hGF ▸ Set.inter_subset_right
      exact eq_facetNormal_of_subset_supportFace hP hInt hF hwu.1 hFsub
    · rintro rfl
      have huSF : u ∈ supportFace P (facetNormal hP hInt hF) := by
        rw [supportFace_facetNormal]; exact huF
      have hvSF : v ∈ supportFace P (facetNormal hP hInt hF) := by
        rw [supportFace_facetNormal]; exact hvF
      exact ⟨⟨facetNormal_mem_unitSphere hP hInt hF, huSF.2⟩,
        ⟨facetNormal_mem_unitSphere hP hInt hF, hvSF.2⟩⟩
  exact ⟨hEq, (sphericalImage_inter_eq_openSegment huV.1 hvV.1).symm.trans hEq⟩

end Papers.arxiv_2607_09327
