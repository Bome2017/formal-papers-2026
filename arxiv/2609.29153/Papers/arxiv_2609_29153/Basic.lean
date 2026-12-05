module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Korotov, "On degeneration of
   tetrahedra under longest-edge n-section refinement", arXiv:2609.29153,
   https://arxiv.org/abs/2609.29153. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.SimplexMetric
public import PaperLib.Geometry.Euclidean.Tetrahedron
public import PaperLib.Geometry.Euclidean.TetrahedronCayleyMenger.Basic
public import PaperLib.Geometry.Euclidean.TetrahedronCayleyMenger.DihedralStiffness
public import PaperLib.LinearAlgebra.AffineSpace.SimplexFace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Geometry.Euclidean.Volume.Def

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.Triangle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tetrahedral Partitions, Angle Conditions, and Shape Regularity

Foundational definitions and geometric bounds for three-dimensional tetrahedral partitions,
element diameters, edge sets, planar and dihedral angle conditions, shape regularity, normalized
volume, Horst's altitude quotient, and Eriksson's vertex sine on top of `Affine.Simplex`.

## Main declarations

- `Vec3`, `Tet`, `mkVec3`, `tetEdgeMatrix`, `tetVolume_eq_abs_det_div_six`
- `faceOpposite_volume_le_half_sq`, `surfaceArea`, `inradius_le_height`,
  `inradius_div_maxEdgeLength_ge`, `minAltitude`, `horstQuotient`, `erikssonVertexSine`
- `edgeLength`, `tetEdges`, `IsLongestEdge`, `IsUniqueLongestEdge`
- `planarAngles`, `dihedralAngles`, `elementAngles`
- `IsTetrahedralPartition`, `IsCommonFace`, `IsConformingPartition`, `meshSize`,
  `HasVanishingMeshSize`, `IsNestedPartitionSeq`, `hasVanishingMeshSize_iff_forall_lt`
- `SatisfiesMinAngleCondition`, `SatisfiesMaxAngleCondition`, `SatisfiesShapeRegularity`,
  `SatisfiesNormalizedVolume`
- `mapTet`, `reindexTet`

## Source correspondence

- `LE-n-Section-Tets-ARXIV.tex` (`arXiv:2609.29153`):
  - Section 2.1, Definition 1 (Partitions and discretization parameter)
  - Section 2.1, Definition 2 (, Minimum and maximum angle
    conditions), shape regularity, and Eriksson's vertex sine
  - Section 4.1 (`horstQuotient`)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_29153

open Filter Topology
open scoped EuclideanGeometry Matrix RealInnerProductSpace

/-! ### 1. Basic 3D Euclidean Carriers and Coordinate Helpers -/

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Nondegenerate closed tetrahedron in `ℝ³`, represented as an affine `3`-simplex. -/
abbrev Tet : Type := Affine.Simplex ℝ Vec3 3

/-- Construct a point in `Vec3` from three Cartesian coordinates. -/
@[expose] noncomputable def mkVec3 (x y z : ℝ) : Vec3 :=
  WithLp.toLp 2 ![x, y, z]

/-- Definitional expansion of `mkVec3`. -/
theorem mkVec3_def (x y z : ℝ) : mkVec3 x y z = WithLp.toLp 2 ![x, y, z] := rfl

@[simp, grind =]
theorem mkVec3_zero (x y z : ℝ) : mkVec3 x y z 0 = x := rfl

@[simp, grind =]
theorem mkVec3_one (x y z : ℝ) : mkVec3 x y z 1 = y := rfl

@[simp, grind =]
theorem mkVec3_two (x y z : ℝ) : mkVec3 x y z 2 = z := rfl

/-- Coordinatewise extensionality for `Vec3`. -/
theorem vec3_ext {u v : Vec3} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i
  fin_cases i <;> assumption

@[simp]
theorem mkVec3_zero_eq : mkVec3 0 0 0 = (0 : Vec3) :=
  vec3_ext rfl rfl rfl

@[simp]
theorem mkVec3_add (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    mkVec3 x₁ y₁ z₁ + mkVec3 x₂ y₂ z₂ = mkVec3 (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) :=
  vec3_ext rfl rfl rfl

@[simp]
theorem mkVec3_sub (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    mkVec3 x₁ y₁ z₁ - mkVec3 x₂ y₂ z₂ = mkVec3 (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) :=
  vec3_ext rfl rfl rfl

@[simp]
theorem mkVec3_neg (x y z : ℝ) : -mkVec3 x y z = mkVec3 (-x) (-y) (-z) :=
  vec3_ext rfl rfl rfl

@[simp]
theorem mkVec3_smul (c x y z : ℝ) :
    c • mkVec3 x y z = mkVec3 (c * x) (c * y) (c * z) :=
  vec3_ext rfl rfl rfl

/-- Squared Euclidean norm of `mkVec3 x y z`. -/
@[simp]
theorem norm_sq_mkVec3 (x y z : ℝ) : ‖mkVec3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

/-- Squared Euclidean distance between two coordinate triples in `Vec3`. -/
@[simp]
theorem dist_sq_mkVec3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    dist (mkVec3 x₁ y₁ z₁) (mkVec3 x₂ y₂ z₂) ^ 2 =
      (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 + (z₁ - z₂) ^ 2 := by
  rw [dist_eq_norm, mkVec3_sub, norm_sq_mkVec3]

/-- Inner product of two coordinate triples in `Vec3`. -/
@[simp]
theorem inner_mkVec3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪mkVec3 x₁ y₁ z₁, mkVec3 x₂ y₂ z₂⟫ = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three, mul_comm]

/-! ### 2. Volume, Surface Area, Inradius, and Altitudes -/

/-- The `3 × 3` matrix whose rows are the edge vectors `T.points i.succ -ᵥ T.points 0`. -/
@[expose] noncomputable def tetEdgeMatrix (T : Tet) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ (T.points i.succ -ᵥ T.points 0) j

/-- Definitional expansion of `tetEdgeMatrix`. -/
theorem tetEdgeMatrix_def (T : Tet) :
    tetEdgeMatrix T = Matrix.of fun i j ↦ (T.points i.succ -ᵥ T.points 0) j := rfl

@[simp, grind =]
theorem tetEdgeMatrix_apply (T : Tet) (i j : Fin 3) :
    tetEdgeMatrix T i j = (T.points i.succ -ᵥ T.points 0) j := rfl

private lemma gram_eq_mul_transpose (v : Fin 3 → Vec3) :
    Matrix.gram ℝ v =
      (Matrix.of fun i j ↦ v i j) * (Matrix.of fun i j ↦ v i j)ᵀ := by
  ext i j
  rw [Matrix.gram_apply, Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct,
    Fin.sum_univ_three]
  simp [dotProduct, Fin.sum_univ_three, mul_comm]

/-- Volume formula for a tetrahedron in `ℝ³`: `|T| = |det (tetEdgeMatrix T)| / 6`. -/
theorem tetVolume_eq_abs_det_div_six (T : Tet) :
    T.volume = |(tetEdgeMatrix T).det| / 6 := by
  have hgram := T.det_gram_eq_factorial_mul_volume_sq
  have hm : Matrix.gram ℝ (fun i : Fin 3 ↦ T.points i.succ -ᵥ T.points 0) =
      tetEdgeMatrix T * (tetEdgeMatrix T)ᵀ := gram_eq_mul_transpose _
  rw [hm, Matrix.det_mul, Matrix.det_transpose, ← sq] at hgram
  have hsq : (6 * T.volume) ^ 2 = |(tetEdgeMatrix T).det| ^ 2 := by
    rw [sq_abs]
    norm_num [Nat.factorial] at hgram
    linarith
  have hpos : 0 ≤ 6 * T.volume := by positivity [T.volume_pos]
  have habs : 6 * T.volume = |(tetEdgeMatrix T).det| := by
    nlinarith [sq_nonneg (6 * T.volume - |(tetEdgeMatrix T).det|),
      abs_nonneg (tetEdgeMatrix T).det]
  linarith

/-- Each triangular face of a tetrahedron `T` has area at most `h_T ^ 2 / 2`. -/
theorem faceOpposite_volume_le_half_sq (T : Tet) (i : Fin 4) :
    (T.faceOpposite i).volume ≤ T.maxEdgeLength ^ 2 / 2 := by
  let t : Affine.Triangle ℝ Vec3 := T.faceOpposite i
  have hvol := Affine.Triangle.volume_eq_mul_sin (t := t) (i₁ := 0) (i₂ := 1) (i₃ := 2)
    (by decide) (by decide) (by decide)
  have hd01 : dist (t.points 0) (t.points 1) ≤ T.maxEdgeLength := by
    simpa [t, Affine.Simplex.faceOpposite_point_eq_point_succAbove] using
      T.dist_points_le_maxEdgeLength _ _
  have hd12 : dist (t.points 1) (t.points 2) ≤ T.maxEdgeLength := by
    simpa [t, Affine.Simplex.faceOpposite_point_eq_point_succAbove] using
      T.dist_points_le_maxEdgeLength _ _
  have hsin : Real.sin (∠ (t.points 0) (t.points 1) (t.points 2)) ≤ 1 := Real.sin_le_one _
  have h01 : 0 ≤ dist (t.points 0) (t.points 1) := dist_nonneg
  have h12 : 0 ≤ dist (t.points 1) (t.points 2) := dist_nonneg
  have hprod : dist (t.points 0) (t.points 1) * dist (t.points 1) (t.points 2) ≤
      T.maxEdgeLength ^ 2 := by
    rw [sq]
    exact mul_le_mul hd01 hd12 h12 (T.maxEdgeLength_nonneg)
  have hmul :
      dist (t.points 0) (t.points 1) * dist (t.points 1) (t.points 2) *
          Real.sin (∠ (t.points 0) (t.points 1) (t.points 2)) ≤ T.maxEdgeLength ^ 2 := by
    calc
      dist (t.points 0) (t.points 1) * dist (t.points 1) (t.points 2) *
          Real.sin (∠ (t.points 0) (t.points 1) (t.points 2))
        ≤ dist (t.points 0) (t.points 1) * dist (t.points 1) (t.points 2) * 1 :=
          mul_le_mul_of_nonneg_left hsin (mul_nonneg h01 h12)
      _ = dist (t.points 0) (t.points 1) * dist (t.points 1) (t.points 2) := mul_one _
      _ ≤ T.maxEdgeLength ^ 2 := hprod
  change t.volume ≤ T.maxEdgeLength ^ 2 / 2
  rw [hvol]
  linarith

/-- Total surface area `S_T` of a tetrahedron `T`. -/
@[expose] noncomputable def surfaceArea (T : Tet) : ℝ :=
  ∑ i : Fin 4, (T.faceOpposite i).volume

/-- Definitional expansion of `surfaceArea`. -/
theorem surfaceArea_def (T : Tet) :
    surfaceArea T = ∑ i : Fin 4, (T.faceOpposite i).volume := rfl

/-- Total surface area of any nondegenerate tetrahedron is strictly positive. -/
theorem surfaceArea_pos (T : Tet) : 0 < surfaceArea T :=
  Finset.sum_pos (fun i _ ↦ (T.faceOpposite i).volume_pos) Finset.univ_nonempty

/-- Total surface area of a tetrahedron satisfies `S_T ≤ 2 * h_T ^ 2`. -/
theorem surfaceArea_le_two_mul_sq (T : Tet) :
    surfaceArea T ≤ 2 * T.maxEdgeLength ^ 2 := by
  have hsum : ∑ i : Fin 4, (T.faceOpposite i).volume ≤
      ∑ _i : Fin 4, (T.maxEdgeLength ^ 2 / 2) :=
    Finset.sum_le_sum fun i _ ↦ faceOpposite_volume_le_half_sq T i
  rw [surfaceArea_def]
  refine hsum.trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Tetrahedral volume-inradius-surface identity `r_T = 3 * |T| / S_T`. -/
theorem inradius_eq_three_mul_volume_div_surfaceArea (T : Tet) :
    T.inradius = 3 * T.volume / surfaceArea T :=
  T.inradius_eq_three_mul_volume_div_sum_faceVolume

/-- The inradius is at most every vertex-to-opposite-face altitude. -/
theorem inradius_le_height (T : Tet) (i : Fin 4) : T.inradius ≤ T.height i := by
  have hi_pos : 0 < (T.height i)⁻¹ := inv_pos.mpr (T.height_pos i)
  have hsum_pos : 0 < ∑ j : Fin 4, T.excenterWeightsUnnorm ∅ j :=
    T.sum_excenterWeightsUnnorm_empty_pos
  have hle : (T.height i)⁻¹ ≤ ∑ j : Fin 4, T.excenterWeightsUnnorm ∅ j := by
    rw [← T.excenterWeightsUnnorm_empty_apply i]
    exact Finset.single_le_sum (fun j _ ↦ by
      rw [T.excenterWeightsUnnorm_empty_apply j]
      exact (inv_pos.mpr (T.height_pos j)).le) (Finset.mem_univ i)
  rw [T.inradius_eq_abs_inv_sum, abs_of_pos (inv_pos.mpr hsum_pos)]
  exact (inv_le_inv₀ hsum_pos hi_pos).mpr hle |>.trans_eq (inv_inv _)

/-- Scale-free lower bound `r_T / h_T ≥ (3 * |T|) / (2 * h_T ^ 3)`. -/
theorem inradius_div_maxEdgeLength_ge (T : Tet) :
    3 * T.volume / (2 * T.maxEdgeLength ^ 3) ≤ T.inradius / T.maxEdgeLength := by
  have hsurf_pos : 0 < surfaceArea T := surfaceArea_pos T
  have hsurf_le : surfaceArea T ≤ 2 * T.maxEdgeLength ^ 2 := surfaceArea_le_two_mul_sq T
  have hmax_pos : 0 < T.maxEdgeLength := T.maxEdgeLength_pos
  have hinr : T.inradius = 3 * T.volume / surfaceArea T :=
    inradius_eq_three_mul_volume_div_surfaceArea T
  rw [hinr, div_div]
  refine div_le_div_of_nonneg_left (by positivity [T.volume_pos])
    (mul_pos hsurf_pos hmax_pos) ?_
  calc
    surfaceArea T * T.maxEdgeLength ≤ (2 * T.maxEdgeLength ^ 2) * T.maxEdgeLength :=
      mul_le_mul_of_nonneg_right hsurf_le hmax_pos.le
    _ = 2 * T.maxEdgeLength ^ 3 := by ring

/-- Normalized volume `|T| / h_T ^ 3`. -/
@[expose] noncomputable def normalizedVolume (T : Tet) : ℝ :=
  T.volume / T.maxEdgeLength ^ 3

theorem normalizedVolume_def (T : Tet) :
    normalizedVolume T = T.volume / T.maxEdgeLength ^ 3 := rfl

theorem normalizedVolume_pos (T : Tet) : 0 < normalizedVolume T :=
  div_pos T.volume_pos (pow_pos T.maxEdgeLength_pos 3)

/-- Shape-regularity aspect quotient `h_T / r_T`. -/
@[expose] noncomputable def shapeRatio (T : Tet) : ℝ :=
  T.maxEdgeLength / T.inradius

theorem shapeRatio_def (T : Tet) :
    shapeRatio T = T.maxEdgeLength / T.inradius := rfl

theorem shapeRatio_pos (T : Tet) : 0 < shapeRatio T :=
  div_pos T.maxEdgeLength_pos T.inradius_pos

/-- Minimum altitude `a_min(T) = min_i h_i(T)`. -/
@[expose] noncomputable def minAltitude (T : Tet) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty T.height

theorem minAltitude_def (T : Tet) :
    minAltitude T = Finset.univ.inf' Finset.univ_nonempty T.height := rfl

theorem minAltitude_le_height (T : Tet) (i : Fin 4) : minAltitude T ≤ T.height i :=
  Finset.inf'_le T.height (Finset.mem_univ i)

theorem minAltitude_pos (T : Tet) : 0 < minAltitude T := by
  rw [minAltitude_def, Finset.lt_inf'_iff]
  exact fun i _ ↦ T.height_pos i

/-- Horst's longest-edge-to-minimum-altitude quotient `q(T) = h_T / a_min(T)`. -/
@[expose] noncomputable def horstQuotient (T : Tet) : ℝ :=
  T.maxEdgeLength / minAltitude T

theorem horstQuotient_def (T : Tet) :
    horstQuotient T = T.maxEdgeLength / minAltitude T := rfl

theorem le_horstQuotient_of_height (T : Tet) (i : Fin 4) :
    T.maxEdgeLength / T.height i ≤ horstQuotient T :=
  div_le_div_of_nonneg_left T.maxEdgeLength_pos.le (minAltitude_pos T)
    (minAltitude_le_height T i)

/-- Eriksson's vertex sine `sin_3(\widehat{A_i} | T) = 9 |T|^2 / (2 ∏_{j ≠ i} |F_j|)`. -/
@[expose] noncomputable def erikssonVertexSine (T : Tet) (i : Fin 4) : ℝ :=
  9 * T.volume ^ 2 / (2 * ∏ j ∈ Finset.univ.erase i, (T.faceOpposite j).volume)

theorem erikssonVertexSine_def (T : Tet) (i : Fin 4) :
    erikssonVertexSine T i =
      9 * T.volume ^ 2 / (2 * ∏ j ∈ Finset.univ.erase i, (T.faceOpposite j).volume) := rfl

/-! ### 3. Unordered Edges and Longest Edges -/

/-- Euclidean length of an unordered point pair `s(u, v) : Sym2 Vec3`. -/
@[expose] noncomputable def edgeLength (e : Sym2 Vec3) : ℝ :=
  Sym2.lift ⟨dist, fun a b ↦ dist_comm a b⟩ e

@[simp, grind =]
theorem edgeLength_mk (u v : Vec3) : edgeLength s(u, v) = dist u v := rfl

theorem edgeLength_nonneg (e : Sym2 Vec3) : 0 ≤ edgeLength e :=
  Sym2.ind (fun u v ↦ (edgeLength_mk u v).symm ▸ dist_nonneg) e

/-- The finite set of six edges of a tetrahedron `T`. -/
noncomputable def tetEdges (T : Tet) : Finset (Sym2 Vec3) :=
  let := Classical.decEq Vec3
  Finset.univ.offDiag.image fun p : Fin 4 × Fin 4 ↦ s(T.points p.1, T.points p.2)

theorem mem_tetEdges_iff {T : Tet} {e : Sym2 Vec3} :
    e ∈ tetEdges T ↔ ∃ i j : Fin 4, i ≠ j ∧ e = s(T.points i, T.points j) := by
  classical
  simp only [tetEdges, Finset.mem_image, Finset.mem_offDiag, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨i, j, hij, rfl⟩
    exact ⟨i, j, hij, rfl⟩
  · rintro ⟨i, j, hij, rfl⟩
    exact ⟨i, j, hij, rfl⟩

theorem mem_tetEdges_of_ne {T : Tet} {i j : Fin 4} (hij : i ≠ j) :
    s(T.points i, T.points j) ∈ tetEdges T :=
  mem_tetEdges_iff.mpr ⟨i, j, hij, rfl⟩

theorem tetEdges_nonempty (T : Tet) : (tetEdges T).Nonempty :=
  ⟨s(T.points 0, T.points 1), mem_tetEdges_of_ne (by decide)⟩

theorem edgeLength_pos_of_mem_tetEdges {T : Tet} {e : Sym2 Vec3} (he : e ∈ tetEdges T) :
    0 < edgeLength e := by
  obtain ⟨i, j, hij, rfl⟩ := mem_tetEdges_iff.mp he
  exact dist_pos.mpr (T.independent.injective.ne hij)

private lemma fin4_lt_mem_sixPairs {i j : Fin 4} (hlt : i < j) :
    (i, j) ∈ ({(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} : Finset (Fin 4 × Fin 4)) := by
  fin_cases i <;> fin_cases j <;> simp_all

private lemma sixPairs_mem_lt {i j : Fin 4}
    (h : (i, j) ∈ ({(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} : Finset (Fin 4 × Fin 4))) :
    i < j := by
  fin_cases i <;> fin_cases j <;> simp_all

/-- Every tetrahedron has at most six edges (in fact, exactly six). -/
theorem card_tetEdges_le_six (T : Tet) : (tetEdges T).card ≤ 6 := by
  classical
  let s : Finset (Fin 4 × Fin 4) := {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)}
  have hsub : tetEdges T ⊆ s.image (fun p ↦ s(T.points p.1, T.points p.2)) := by
    intro e he
    obtain ⟨i, j, hij, rfl⟩ := mem_tetEdges_iff.mp he
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Finset.mem_image.mpr ⟨(i, j), fin4_lt_mem_sixPairs hlt, rfl⟩
    · exact Finset.mem_image.mpr ⟨(j, i), fin4_lt_mem_sixPairs hgt, Sym2.eq_swap⟩
  exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by decide))

/-- Exact card `6` for the edge set of a nondegenerate tetrahedron. -/
theorem card_tetEdges_eq_six (T : Tet) : (tetEdges T).card = 6 := by
  classical
  refine le_antisymm (card_tetEdges_le_six T) ?_
  let f : Fin 4 × Fin 4 → Sym2 Vec3 := fun p ↦ s(T.points p.1, T.points p.2)
  let s : Finset (Fin 4 × Fin 4) := {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)}
  have hsub : s.image f ⊆ tetEdges T := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨⟨i, j⟩, hij, rfl⟩
    exact mem_tetEdges_of_ne (sixPairs_mem_lt hij).ne
  have hinj : Set.InjOn f (s : Set (Fin 4 × Fin 4)) := by
    rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
    have hlt₁ := sixPairs_mem_lt h₁
    have hlt₂ := sixPairs_mem_lt h₂
    rw [Sym2.eq_iff] at heq
    dsimp only at heq
    rcases heq with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · rw [T.independent.injective hi, T.independent.injective hj]
    · have hi' := T.independent.injective hi
      have hj' := T.independent.injective hj
      omega
  calc
    6 = s.card := by decide
    _ = (s.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (tetEdges T).card := Finset.card_le_card hsub

/-- `T.maxEdgeLength` equals the supremum of `edgeLength` over `tetEdges T`. -/
theorem maxEdgeLength_eq_sup'_tetEdges (T : Tet) :
    T.maxEdgeLength = (tetEdges T).sup' (tetEdges_nonempty T) edgeLength := by
  refine le_antisymm ?_ ?_
  · obtain ⟨i, j, hij⟩ := Affine.Simplex.exists_dist_eq_vertexMaxEdgeLength T.points
    rw [Affine.Simplex.maxEdgeLength_def, ← hij]
    by_cases hne : i = j
    · subst hne
      rw [dist_self]
      have he01 : s(T.points 0, T.points 1) ∈ tetEdges T := mem_tetEdges_of_ne (by decide)
      exact (edgeLength_nonneg _).trans (Finset.le_sup' edgeLength he01)
    · exact Finset.le_sup' edgeLength (mem_tetEdges_of_ne hne)
  · refine Finset.sup'_le _ _ fun e he ↦ ?_
    obtain ⟨i, j, _, rfl⟩ := mem_tetEdges_iff.mp he
    exact T.dist_points_le_maxEdgeLength i j

theorem edgeLength_le_maxEdgeLength {T : Tet} {e : Sym2 Vec3} (he : e ∈ tetEdges T) :
    edgeLength e ≤ T.maxEdgeLength := by
  rw [maxEdgeLength_eq_sup'_tetEdges]
  exact Finset.le_sup' edgeLength he

theorem exists_mem_tetEdges_edgeLength_eq (T : Tet) :
    ∃ e ∈ tetEdges T, edgeLength e = T.maxEdgeLength := by
  obtain ⟨e, he, hmax⟩ := Finset.exists_mem_eq_sup' (tetEdges_nonempty T) edgeLength
  exact ⟨e, he, hmax.symm.trans (maxEdgeLength_eq_sup'_tetEdges T).symm⟩

/-- `e` is a longest edge of tetrahedron `T`. -/
@[expose] def IsLongestEdge (T : Tet) (e : Sym2 Vec3) : Prop :=
  e ∈ tetEdges T ∧ edgeLength e = T.maxEdgeLength

theorem isLongestEdge_def (T : Tet) (e : Sym2 Vec3) :
    IsLongestEdge T e = (e ∈ tetEdges T ∧ edgeLength e = T.maxEdgeLength) := rfl

@[simp, grind =]
theorem isLongestEdge_iff {T : Tet} {e : Sym2 Vec3} :
    IsLongestEdge T e ↔ e ∈ tetEdges T ∧ edgeLength e = T.maxEdgeLength := Iff.rfl

/-- `e` is the unique longest edge of tetrahedron `T`. -/
@[expose] def IsUniqueLongestEdge (T : Tet) (e : Sym2 Vec3) : Prop :=
  IsLongestEdge T e ∧ ∀ e' ∈ tetEdges T, edgeLength e' = T.maxEdgeLength → e' = e

theorem isUniqueLongestEdge_def (T : Tet) (e : Sym2 Vec3) :
    IsUniqueLongestEdge T e =
      (IsLongestEdge T e ∧ ∀ e' ∈ tetEdges T, edgeLength e' = T.maxEdgeLength → e' = e) := rfl

@[simp, grind =]
theorem isUniqueLongestEdge_iff {T : Tet} {e : Sym2 Vec3} :
    IsUniqueLongestEdge T e ↔
      IsLongestEdge T e ∧ ∀ e' ∈ tetEdges T, edgeLength e' = T.maxEdgeLength → e' = e := Iff.rfl

theorem isUniqueLongestEdge_of_lt {T : Tet} {e : Sym2 Vec3} (he : e ∈ tetEdges T)
    (hlt : ∀ e' ∈ tetEdges T, e' ≠ e → edgeLength e' < edgeLength e) :
    IsUniqueLongestEdge T e := by
  have hmax : edgeLength e = T.maxEdgeLength := by
    refine le_antisymm (edgeLength_le_maxEdgeLength he) ?_
    rw [maxEdgeLength_eq_sup'_tetEdges]
    refine Finset.sup'_le _ _ fun e' he' ↦ ?_
    by_cases heq : e' = e
    · subst heq; exact le_rfl
    · exact (hlt e' he' heq).le
  refine ⟨⟨he, hmax⟩, fun e' he' hlen' ↦ ?_⟩
  by_contra hne
  linarith [hlt e' he' hne]

/-! ### 4. Planar Face Angles and Interior Dihedral Angles -/

/-- The planar face angles of the four triangular faces of `T`. -/
noncomputable def planarAngles (T : Tet) : Finset ℝ :=
  let := Classical.decEq ℝ
  (Finset.univ.filter fun t : Fin 4 × Fin 4 × Fin 4 ↦
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2).image
    fun t ↦ ∠ (T.points t.1) (T.points t.2.1) (T.points t.2.2)

theorem mem_planarAngles_iff {T : Tet} {θ : ℝ} :
    θ ∈ planarAngles T ↔
      ∃ i j k : Fin 4, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
        θ = ∠ (T.points i) (T.points j) (T.points k) := by
  classical
  simp only [planarAngles, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists]
  constructor
  · rintro ⟨i, j, k, h, rfl⟩
    exact ⟨i, j, k, h.1, h.2.1, h.2.2, rfl⟩
  · rintro ⟨i, j, k, h1, h2, h3, rfl⟩
    exact ⟨i, j, k, ⟨h1, h2, h3⟩, rfl⟩

/-- The interior dihedral angles of `T`. -/
noncomputable def dihedralAngles (T : Tet) : Finset ℝ :=
  let := Classical.decEq ℝ
  Finset.univ.offDiag.image fun p : Fin 4 × Fin 4 ↦ T.dihedralAngle p.1 p.2

theorem mem_dihedralAngles_iff {T : Tet} {θ : ℝ} :
    θ ∈ dihedralAngles T ↔ ∃ k l : Fin 4, k ≠ l ∧ θ = T.dihedralAngle k l := by
  classical
  simp only [dihedralAngles, Finset.mem_image, Finset.mem_offDiag, Finset.mem_univ, true_and,
    Prod.exists]
  constructor
  · rintro ⟨k, l, hkl, rfl⟩; exact ⟨k, l, hkl, rfl⟩
  · rintro ⟨k, l, hkl, rfl⟩; exact ⟨k, l, hkl, rfl⟩

/-- The combined set `𝒜(T)` of planar face angles and interior dihedral angles of `T`. -/
noncomputable def elementAngles (T : Tet) : Finset ℝ :=
  let := Classical.decEq ℝ
  planarAngles T ∪ dihedralAngles T

theorem mem_elementAngles_iff {T : Tet} {θ : ℝ} :
    θ ∈ elementAngles T ↔ θ ∈ planarAngles T ∨ θ ∈ dihedralAngles T := by
  classical
  exact Finset.mem_union

theorem mem_elementAngles_of_planar {T : Tet} {i j k : Fin 4}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ∠ (T.points i) (T.points j) (T.points k) ∈ elementAngles T :=
  mem_elementAngles_iff.mpr (Or.inl (mem_planarAngles_iff.mpr ⟨i, j, k, hij, hjk, hik, rfl⟩))

theorem mem_elementAngles_of_dihedral {T : Tet} {k l : Fin 4} (hkl : k ≠ l) :
    T.dihedralAngle k l ∈ elementAngles T :=
  mem_elementAngles_iff.mpr (Or.inr (mem_dihedralAngles_iff.mpr ⟨k, l, hkl, rfl⟩))

private lemma not_collinear_triple_of_tet (T : Tet) {i j k : Fin 4}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ¬Collinear ℝ ({T.points i, T.points j, T.points k} : Set Vec3) := by
  have hinj : Function.Injective ![i, j, k] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  have haff : AffineIndependent ℝ ![T.points i, T.points j, T.points k] := by
    convert T.independent.comp_embedding ⟨![i, j, k], hinj⟩ using 1
    ext a
    fin_cases a <;> rfl
  exact (affineIndependent_iff_not_collinear_set (k := ℝ)).mp haff

theorem elementAngles_pos {T : Tet} {θ : ℝ} (hθ : θ ∈ elementAngles T) : 0 < θ := by
  rcases mem_elementAngles_iff.mp hθ with hp | hd
  · obtain ⟨i, j, k, hij, hjk, hik, rfl⟩ := mem_planarAngles_iff.mp hp
    exact EuclideanGeometry.angle_pos_of_not_collinear (not_collinear_triple_of_tet T hij hjk hik)
  · obtain ⟨k, l, hkl, rfl⟩ := mem_dihedralAngles_iff.mp hd
    exact T.dihedralAngle_pos (by decide : 2 ≤ 3) hkl

theorem elementAngles_lt_pi {T : Tet} {θ : ℝ} (hθ : θ ∈ elementAngles T) : θ < Real.pi := by
  rcases mem_elementAngles_iff.mp hθ with hp | hd
  · obtain ⟨i, j, k, hij, hjk, hik, rfl⟩ := mem_planarAngles_iff.mp hp
    exact EuclideanGeometry.angle_lt_pi_of_not_collinear
      (not_collinear_triple_of_tet T hij hjk hik)
  · obtain ⟨k, l, hkl, rfl⟩ := mem_dihedralAngles_iff.mp hd
    exact T.dihedralAngle_lt_pi (by decide : 2 ≤ 3) hkl

/-! ### 5. Tetrahedral Partitions, Conformity, and Regularity Criteria -/

/-- A finite collection `𝒯` of closed nondegenerate tetrahedra forms a tetrahedral partition of
`Ω` if distinct elements have disjoint interiors and their closed simplices cover `closure Ω`. -/
@[expose] def IsTetrahedralPartition (Ω : Set Vec3) (𝒯 : Finset Tet) : Prop :=
  (∀ T₁ ∈ 𝒯, ∀ T₂ ∈ 𝒯, T₁ ≠ T₂ → Disjoint T₁.openSimplex T₂.openSimplex) ∧
    (⋃ T ∈ 𝒯, T.closedSimplex) = closure Ω

theorem isTetrahedralPartition_def (Ω : Set Vec3) (𝒯 : Finset Tet) :
    IsTetrahedralPartition Ω 𝒯 =
      ((∀ T₁ ∈ 𝒯, ∀ T₂ ∈ 𝒯, T₁ ≠ T₂ → Disjoint T₁.openSimplex T₂.openSimplex) ∧
        (⋃ T ∈ 𝒯, T.closedSimplex) = closure Ω) := rfl

@[simp, grind =]
theorem isTetrahedralPartition_iff {Ω : Set Vec3} {𝒯 : Finset Tet} :
    IsTetrahedralPartition Ω 𝒯 ↔
      (∀ T₁ ∈ 𝒯, ∀ T₂ ∈ 𝒯, T₁ ≠ T₂ → Disjoint T₁.openSimplex T₂.openSimplex) ∧
        (⋃ T ∈ 𝒯, T.closedSimplex) = closure Ω := Iff.rfl

/-- Two tetrahedra intersect properly (conforming face-to-face condition) if their closed
simplices are disjoint or intersect in a complete common vertex, edge, or triangular face. -/
@[expose] def IsCommonFace (T₁ T₂ : Tet) : Prop :=
  T₁.closedSimplex ∩ T₂.closedSimplex = ∅ ∨
    ∃ V : Finset Vec3, V.Nonempty ∧ V.card ≤ 3 ∧
      (V : Set Vec3) ⊆ Set.range T₁.points ∧ (V : Set Vec3) ⊆ Set.range T₂.points ∧
      T₁.closedSimplex ∩ T₂.closedSimplex = convexHull ℝ (V : Set Vec3)

theorem isCommonFace_def (T₁ T₂ : Tet) :
    IsCommonFace T₁ T₂ =
      (T₁.closedSimplex ∩ T₂.closedSimplex = ∅ ∨
        ∃ V : Finset Vec3, V.Nonempty ∧ V.card ≤ 3 ∧
          (V : Set Vec3) ⊆ Set.range T₁.points ∧ (V : Set Vec3) ⊆ Set.range T₂.points ∧
          T₁.closedSimplex ∩ T₂.closedSimplex = convexHull ℝ (V : Set Vec3)) := rfl

@[simp, grind =]
theorem isCommonFace_iff {T₁ T₂ : Tet} :
    IsCommonFace T₁ T₂ ↔
      T₁.closedSimplex ∩ T₂.closedSimplex = ∅ ∨
        ∃ V : Finset Vec3, V.Nonempty ∧ V.card ≤ 3 ∧
          (V : Set Vec3) ⊆ Set.range T₁.points ∧ (V : Set Vec3) ⊆ Set.range T₂.points ∧
          T₁.closedSimplex ∩ T₂.closedSimplex = convexHull ℝ (V : Set Vec3) := Iff.rfl

theorem isCommonFace_symm {T₁ T₂ : Tet} (h : IsCommonFace T₁ T₂) : IsCommonFace T₂ T₁ := by
  rcases h with hemp | ⟨V, hne, hcard, h1, h2, hinter⟩
  · left; rwa [Set.inter_comm]
  · right; exact ⟨V, hne, hcard, h2, h1, by rwa [Set.inter_comm]⟩

/-- A conforming (face-to-face) tetrahedral partition of `Ω`. -/
@[expose] def IsConformingPartition (Ω : Set Vec3) (𝒯 : Finset Tet) : Prop :=
  IsTetrahedralPartition Ω 𝒯 ∧
    ∀ T₁ ∈ 𝒯, ∀ T₂ ∈ 𝒯, T₁ ≠ T₂ → IsCommonFace T₁ T₂

theorem isConformingPartition_def (Ω : Set Vec3) (𝒯 : Finset Tet) :
    IsConformingPartition Ω 𝒯 =
      (IsTetrahedralPartition Ω 𝒯 ∧
        ∀ T₁ ∈ 𝒯, ∀ T₂ ∈ 𝒯, T₁ ≠ T₂ → IsCommonFace T₁ T₂) := rfl

@[simp, grind =]
theorem isConformingPartition_iff {Ω : Set Vec3} {𝒯 : Finset Tet} :
    IsConformingPartition Ω 𝒯 ↔
      IsTetrahedralPartition Ω 𝒯 ∧
        ∀ T₁ ∈ 𝒯, ∀ T₂ ∈ 𝒯, T₁ ≠ T₂ → IsCommonFace T₁ T₂ := Iff.rfl

/-- Maximal element diameter `h(𝒯) = max_{T ∈ 𝒯} h_T` (`0` if `𝒯` is empty). -/
@[expose] noncomputable def meshSize (𝒯 : Finset Tet) : ℝ :=
  if h : 𝒯.Nonempty then 𝒯.sup' h (fun T ↦ T.maxEdgeLength) else 0

theorem meshSize_def (𝒯 : Finset Tet) :
    meshSize 𝒯 = if h : 𝒯.Nonempty then 𝒯.sup' h (fun T ↦ T.maxEdgeLength) else 0 := rfl

@[simp]
theorem meshSize_empty : meshSize (∅ : Finset Tet) = 0 := by
  simp [meshSize_def]

theorem meshSize_of_nonempty {𝒯 : Finset Tet} (h : 𝒯.Nonempty) :
    meshSize 𝒯 = 𝒯.sup' h (fun T ↦ T.maxEdgeLength) := by
  rw [meshSize_def]
  split_ifs
  rfl

theorem meshSize_nonneg (𝒯 : Finset Tet) : 0 ≤ meshSize 𝒯 := by
  by_cases h : 𝒯.Nonempty
  · rw [meshSize_of_nonempty h]
    obtain ⟨T, hT⟩ := h
    exact (T.maxEdgeLength_nonneg).trans (Finset.le_sup' (fun T : Tet ↦ T.maxEdgeLength) hT)
  · simp [meshSize_def, h]

theorem le_meshSize {𝒯 : Finset Tet} {T : Tet} (hT : T ∈ 𝒯) :
    T.maxEdgeLength ≤ meshSize 𝒯 := by
  have hne : 𝒯.Nonempty := ⟨T, hT⟩
  rw [meshSize_of_nonempty hne]
  exact Finset.le_sup' (fun T : Tet ↦ T.maxEdgeLength) hT

theorem meshSize_le_iff {𝒯 : Finset Tet} (hne : 𝒯.Nonempty) {M : ℝ} :
    meshSize 𝒯 ≤ M ↔ ∀ T ∈ 𝒯, T.maxEdgeLength ≤ M := by
  rw [meshSize_of_nonempty hne, Finset.sup'_le_iff]

theorem exists_mem_meshSize_eq {𝒯 : Finset Tet} (hne : 𝒯.Nonempty) :
    ∃ T ∈ 𝒯, T.maxEdgeLength = meshSize 𝒯 := by
  obtain ⟨T, hT, heq⟩ := Finset.exists_mem_eq_sup' hne (fun T : Tet ↦ T.maxEdgeLength)
  exact ⟨T, hT, heq.symm.trans (meshSize_of_nonempty hne).symm⟩

theorem meshSize_pos_of_nonempty {𝒯 : Finset Tet} (hne : 𝒯.Nonempty) : 0 < meshSize 𝒯 := by
  obtain ⟨T, hT⟩ := hne
  exact T.maxEdgeLength_pos.trans_le (le_meshSize hT)

/-- A partition family has vanishing discretization parameter when `h(𝒯_j) → 0`. -/
@[expose] def HasVanishingMeshSize (ℱ : ℕ → Finset Tet) : Prop :=
  Tendsto (fun j ↦ meshSize (ℱ j)) atTop (nhds 0)

theorem hasVanishingMeshSize_def (ℱ : ℕ → Finset Tet) :
    HasVanishingMeshSize ℱ = Tendsto (fun j ↦ meshSize (ℱ j)) atTop (nhds 0) := rfl

@[simp, grind =]
theorem hasVanishingMeshSize_iff {ℱ : ℕ → Finset Tet} :
    HasVanishingMeshSize ℱ ↔ Tendsto (fun j ↦ meshSize (ℱ j)) atTop (nhds 0) := Iff.rfl

/-- A partition sequence is nested when every element of `ℱ (j + 1)` lies in an element of
`ℱ j`. -/
@[expose] def IsNestedPartitionSeq (ℱ : ℕ → Finset Tet) : Prop :=
  ∀ j : ℕ, ∀ T' ∈ ℱ (j + 1), ∃ T ∈ ℱ j, T'.closedSimplex ⊆ T.closedSimplex

theorem isNestedPartitionSeq_def (ℱ : ℕ → Finset Tet) :
    IsNestedPartitionSeq ℱ =
      (∀ j : ℕ, ∀ T' ∈ ℱ (j + 1), ∃ T ∈ ℱ j, T'.closedSimplex ⊆ T.closedSimplex) := rfl

@[simp, grind =]
theorem isNestedPartitionSeq_iff {ℱ : ℕ → Finset Tet} :
    IsNestedPartitionSeq ℱ ↔
      ∀ j : ℕ, ∀ T' ∈ ℱ (j + 1), ∃ T ∈ ℱ j, T'.closedSimplex ⊆ T.closedSimplex := Iff.rfl

theorem meshSize_antitone_of_isNested {ℱ : ℕ → Finset Tet} (hnest : IsNestedPartitionSeq ℱ) :
    Antitone (fun j ↦ meshSize (ℱ j)) := by
  refine antitone_nat_of_succ_le fun j ↦ ?_
  by_cases hne : (ℱ (j + 1)).Nonempty
  · rw [meshSize_le_iff hne]
    intro T' hT'
    obtain ⟨T, hT, hsub⟩ := hnest j T' hT'
    have hdiam : T'.maxEdgeLength ≤ T.maxEdgeLength := by
      rw [← T'.diam_closedSimplex_eq_maxEdgeLength, ← T.diam_closedSimplex_eq_maxEdgeLength]
      exact Metric.diam_mono hsub T.isCompact_closedSimplex.isBounded
    exact hdiam.trans (le_meshSize hT)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, meshSize_empty]
    exact meshSize_nonneg _

theorem hasVanishingMeshSize_iff_forall_lt {ℱ : ℕ → Finset Tet}
    (hnest : IsNestedPartitionSeq ℱ) :
    HasVanishingMeshSize ℱ ↔ ∀ ε > 0, ∃ j : ℕ, meshSize (ℱ j) < ε := by
  constructor
  · intro h ε hε
    have hev := h.eventually (gt_mem_nhds hε)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    exact ⟨N, hN N le_rfl⟩
  · intro h
    rw [hasVanishingMeshSize_iff, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun j hj ↦ ?_⟩
    have hle := meshSize_antitone_of_isNested hnest hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (meshSize_nonneg _)]
    exact hle.trans_lt hN

/-- Minimum angle condition (eq:minangle) for a partition family. -/
@[expose] def SatisfiesMinAngleCondition (ℱ : ℕ → Finset Tet) : Prop :=
  ∃ α₀ > 0, ∀ j : ℕ, ∀ T ∈ ℱ j, ∀ θ ∈ elementAngles T, α₀ ≤ θ

@[simp, grind =]
theorem satisfiesMinAngleCondition_iff {ℱ : ℕ → Finset Tet} :
    SatisfiesMinAngleCondition ℱ ↔
      ∃ α₀ > 0, ∀ j : ℕ, ∀ T ∈ ℱ j, ∀ θ ∈ elementAngles T, α₀ ≤ θ := Iff.rfl

/-- Maximum angle condition (eq:maxangle) for a partition family. -/
@[expose] def SatisfiesMaxAngleCondition (ℱ : ℕ → Finset Tet) : Prop :=
  ∃ α₁ < Real.pi, ∀ j : ℕ, ∀ T ∈ ℱ j, ∀ θ ∈ elementAngles T, θ ≤ α₁

@[simp, grind =]
theorem satisfiesMaxAngleCondition_iff {ℱ : ℕ → Finset Tet} :
    SatisfiesMaxAngleCondition ℱ ↔
      ∃ α₁ < Real.pi, ∀ j : ℕ, ∀ T ∈ ℱ j, ∀ θ ∈ elementAngles T, θ ≤ α₁ := Iff.rfl

/-- Shape regularity (`h_T / r_T ≤ C` uniformly) for a partition family. -/
@[expose] def SatisfiesShapeRegularity (ℱ : ℕ → Finset Tet) : Prop :=
  ∃ C > 0, ∀ j : ℕ, ∀ T ∈ ℱ j, shapeRatio T ≤ C

@[simp, grind =]
theorem satisfiesShapeRegularity_iff {ℱ : ℕ → Finset Tet} :
    SatisfiesShapeRegularity ℱ ↔
      ∃ C > 0, ∀ j : ℕ, ∀ T ∈ ℱ j, shapeRatio T ≤ C := Iff.rfl

/-- Normalized-volume shape regularity (`|T| / h_T^3 ≥ c > 0` uniformly) for a partition family. -/
@[expose] def SatisfiesNormalizedVolume (ℱ : ℕ → Finset Tet) : Prop :=
  ∃ c > 0, ∀ j : ℕ, ∀ T ∈ ℱ j, c ≤ normalizedVolume T

@[simp, grind =]
theorem satisfiesNormalizedVolume_iff {ℱ : ℕ → Finset Tet} :
    SatisfiesNormalizedVolume ℱ ↔
      ∃ c > 0, ∀ j : ℕ, ∀ T ∈ ℱ j, c ≤ normalizedVolume T := Iff.rfl

/-- Minimum angle condition for an infinite sequence of tetrahedra. -/
@[expose] def SeqSatisfiesMinAngle (T : ℕ → Tet) : Prop :=
  ∃ α₀ > 0, ∀ k : ℕ, ∀ θ ∈ elementAngles (T k), α₀ ≤ θ

/-- Maximum angle condition for an infinite sequence of tetrahedra. -/
@[expose] def SeqSatisfiesMaxAngle (T : ℕ → Tet) : Prop :=
  ∃ α₁ < Real.pi, ∀ k : ℕ, ∀ θ ∈ elementAngles (T k), θ ≤ α₁

/-- Shape regularity for an infinite sequence of tetrahedra. -/
@[expose] def SeqSatisfiesShapeRegularity (T : ℕ → Tet) : Prop :=
  ∃ C > 0, ∀ k : ℕ, shapeRatio (T k) ≤ C

/-- Normalized-volume condition for an infinite sequence of tetrahedra. -/
@[expose] def SeqSatisfiesNormalizedVolume (T : ℕ → Tet) : Prop :=
  ∃ c > 0, ∀ k : ℕ, c ≤ normalizedVolume (T k)

theorem not_satisfiesMinAngleCondition_of_subseq {ℱ : ℕ → Finset Tet} {T : ℕ → Tet}
    (hmem : ∀ k, ∃ j, T k ∈ ℱ j) (hfail : ¬ SeqSatisfiesMinAngle T) :
    ¬ SatisfiesMinAngleCondition ℱ := by
  rintro ⟨α₀, hα₀, hcond⟩
  refine hfail ⟨α₀, hα₀, fun k θ hθ ↦ ?_⟩
  obtain ⟨j, hj⟩ := hmem k
  exact hcond j (T k) hj θ hθ

theorem not_satisfiesMaxAngleCondition_of_subseq {ℱ : ℕ → Finset Tet} {T : ℕ → Tet}
    (hmem : ∀ k, ∃ j, T k ∈ ℱ j) (hfail : ¬ SeqSatisfiesMaxAngle T) :
    ¬ SatisfiesMaxAngleCondition ℱ := by
  rintro ⟨α₁, hα₁, hcond⟩
  refine hfail ⟨α₁, hα₁, fun k θ hθ ↦ ?_⟩
  obtain ⟨j, hj⟩ := hmem k
  exact hcond j (T k) hj θ hθ

theorem not_satisfiesShapeRegularity_of_subseq {ℱ : ℕ → Finset Tet} {T : ℕ → Tet}
    (hmem : ∀ k, ∃ j, T k ∈ ℱ j) (hfail : ¬ SeqSatisfiesShapeRegularity T) :
    ¬ SatisfiesShapeRegularity ℱ := by
  rintro ⟨C, hC, hcond⟩
  refine hfail ⟨C, hC, fun k ↦ ?_⟩
  obtain ⟨j, hj⟩ := hmem k
  exact hcond j (T k) hj

theorem not_satisfiesNormalizedVolume_of_subseq {ℱ : ℕ → Finset Tet} {T : ℕ → Tet}
    (hmem : ∀ k, ∃ j, T k ∈ ℱ j) (hfail : ¬ SeqSatisfiesNormalizedVolume T) :
    ¬ SatisfiesNormalizedVolume ℱ := by
  rintro ⟨c, hc, hcond⟩
  refine hfail ⟨c, hc, fun k ↦ ?_⟩
  obtain ⟨j, hj⟩ := hmem k
  exact hcond j (T k) hj

/-! ### 6. Isometry Covariance of Tetrahedral Invariants -/

/-- Image of a tetrahedron under a global affine isometry equivalence of `ℝ³`. -/
@[expose] noncomputable def mapTet (T : Tet) (f : Vec3 ≃ᵃⁱ[ℝ] Vec3) : Tet :=
  T.map f.toAffineMap f.injective

@[simp]
theorem mapTet_points (T : Tet) (f : Vec3 ≃ᵃⁱ[ℝ] Vec3) (i : Fin 4) :
    (mapTet T f).points i = f (T.points i) := rfl

@[simp]
theorem mapTet_closedSimplex (T : Tet) (f : Vec3 ≃ᵃⁱ[ℝ] Vec3) :
    (mapTet T f).closedSimplex = f '' T.closedSimplex :=
  Affine.Simplex.map_closedSimplex T f.toAffineMap f.injective

@[simp]
theorem mapTet_volume (T : Tet) (f : Vec3 ≃ᵃⁱ[ℝ] Vec3) :
    (mapTet T f).volume = T.volume :=
  T.volume_map f.toAffineIsometry

@[simp]
theorem mapTet_inradius (T : Tet) (f : Vec3 ≃ᵃⁱ[ℝ] Vec3) :
    (mapTet T f).inradius = T.inradius :=
  T.inradius_map f.toAffineIsometry

@[simp]
theorem mapTet_height (T : Tet) (f : Vec3 ≃ᵃⁱ[ℝ] Vec3) (i : Fin 4) :
    (mapTet T f).height i = T.height i :=
  T.height_map f.toAffineIsometry i

@[simp]
theorem mapTet_maxEdgeLength (T : Tet) (f : Vec3 ≃ᵃⁱ[ℝ] Vec3) :
    (mapTet T f).maxEdgeLength = T.maxEdgeLength :=
  Affine.Simplex.maxEdgeLength_map_isometry T f

@[simp]
theorem mapTet_dihedralAngle (T : Tet) (f : Vec3 ≃ᵃⁱ[ℝ] Vec3) (k l : Fin 4) :
    (mapTet T f).dihedralAngle k l = T.dihedralAngle k l :=
  T.dihedralAngle_map f.toAffineIsometry k l

theorem mapTet_planarAngle (T : Tet) (f : Vec3 ≃ᵃⁱ[ℝ] Vec3) (i j k : Fin 4) :
    ∠ ((mapTet T f).points i) ((mapTet T f).points j) ((mapTet T f).points k) =
      ∠ (T.points i) (T.points j) (T.points k) :=
  f.toAffineIsometry.angle_map (T.points i) (T.points j) (T.points k)

theorem mapTet_normalizedVolume (T : Tet) (f : Vec3 ≃ᵃⁱ[ℝ] Vec3) :
    normalizedVolume (mapTet T f) = normalizedVolume T := by
  simp [normalizedVolume_def]

theorem mapTet_shapeRatio (T : Tet) (f : Vec3 ≃ᵃⁱ[ℝ] Vec3) :
    shapeRatio (mapTet T f) = shapeRatio T := by
  simp [shapeRatio_def]

theorem mapTet_elementAngles (T : Tet) (f : Vec3 ≃ᵃⁱ[ℝ] Vec3) :
    elementAngles (mapTet T f) = elementAngles T := by
  ext θ
  simp only [mem_elementAngles_iff, mem_planarAngles_iff, mem_dihedralAngles_iff,
    mapTet_planarAngle, mapTet_dihedralAngle]

theorem mapTet_tetEdges (T : Tet) (f : Vec3 ≃ᵃⁱ[ℝ] Vec3) :
    tetEdges (mapTet T f) = (tetEdges T).image (Sym2.map f) := by
  classical
  ext e
  simp only [Finset.mem_image, mem_tetEdges_iff]
  constructor
  · rintro ⟨i, j, hij, rfl⟩
    exact ⟨s(T.points i, T.points j), ⟨i, j, hij, rfl⟩, rfl⟩
  · rintro ⟨e', ⟨i, j, hij, rfl⟩, rfl⟩
    exact ⟨i, j, hij, rfl⟩

theorem mapTet_isLongestEdge (T : Tet) (f : Vec3 ≃ᵃⁱ[ℝ] Vec3) {u v : Vec3} :
    IsLongestEdge (mapTet T f) s(f u, f v) ↔ IsLongestEdge T s(u, v) := by
  simp only [isLongestEdge_iff, mapTet_tetEdges, mapTet_maxEdgeLength, edgeLength_mk,
    f.dist_map, Finset.mem_image]
  constructor
  · rintro ⟨⟨e', he', heq⟩, hlen⟩
    refine ⟨?_, hlen⟩
    induction e' using Sym2.ind with
    | _ a b =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rwa [f.injective ha, f.injective hb] at he'
      · rw [Sym2.eq_swap]; rwa [f.injective ha, f.injective hb] at he'
  · rintro ⟨he, hlen⟩
    exact ⟨⟨s(u, v), he, rfl⟩, hlen⟩

theorem mapTet_isUniqueLongestEdge (T : Tet) (f : Vec3 ≃ᵃⁱ[ℝ] Vec3) {u v : Vec3} :
    IsUniqueLongestEdge (mapTet T f) s(f u, f v) ↔ IsUniqueLongestEdge T s(u, v) := by
  simp only [isUniqueLongestEdge_iff, mapTet_isLongestEdge]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h e' he' hlen'
    induction e' using Sym2.ind with
    | _ a b =>
      have he'' : s(f a, f b) ∈ tetEdges (mapTet T f) := by
        rw [mapTet_tetEdges]
        exact Finset.mem_image.mpr ⟨s(a, b), he', rfl⟩
      have hlen'' : edgeLength s(f a, f b) = (mapTet T f).maxEdgeLength := by
        simpa [mapTet_maxEdgeLength, f.dist_map] using hlen'
      have heq := h s(f a, f b) he'' hlen''
      simpa [Sym2.eq_iff, f.injective.eq_iff] using heq
  · intro h e' he' hlen'
    rw [mapTet_tetEdges] at he'
    rcases Finset.mem_image.mp he' with ⟨e₀, he₀, rfl⟩
    induction e₀ using Sym2.ind with
    | _ a b =>
      have hlen₀ : edgeLength s(a, b) = T.maxEdgeLength := by
        simpa [mapTet_maxEdgeLength, f.dist_map] using hlen'
      have heq := h s(a, b) he₀ hlen₀
      simpa [Sym2.eq_iff] using congrArg (Sym2.map f) heq

/-- Reindexing vertices preserves `closedSimplex`, `volume`, `inradius`, `maxEdgeLength`,
`tetEdges`, and `elementAngles`. -/
theorem reindexTet_tetEdges (T : Tet) (e : Fin 4 ≃ Fin 4) :
    tetEdges (T.reindex e) = tetEdges T := by
  ext x
  simp only [mem_tetEdges_iff, Affine.Simplex.reindex_points, Function.comp_apply]
  constructor
  · rintro ⟨i, j, hij, rfl⟩
    exact ⟨e.symm i, e.symm j, e.symm.injective.ne hij, rfl⟩
  · rintro ⟨i, j, hij, rfl⟩
    exact ⟨e i, e j, e.injective.ne hij, by simp⟩

theorem reindexTet_maxEdgeLength (T : Tet) (e : Fin 4 ≃ Fin 4) :
    (T.reindex e).maxEdgeLength = T.maxEdgeLength := by
  simp only [maxEdgeLength_eq_sup'_tetEdges, reindexTet_tetEdges]

theorem reindexTet_elementAngles (T : Tet) (e : Fin 4 ≃ Fin 4) :
    elementAngles (T.reindex e) = elementAngles T := by
  ext θ
  simp only [mem_elementAngles_iff, mem_planarAngles_iff, mem_dihedralAngles_iff,
    Affine.Simplex.reindex_points, Function.comp_apply, Affine.Simplex.dihedralAngle_reindex]
  constructor
  · rintro (⟨i, j, k, h1, h2, h3, rfl⟩ | ⟨k, l, hkl, rfl⟩)
    · exact Or.inl ⟨e.symm i, e.symm j, e.symm k,
        e.symm.injective.ne h1, e.symm.injective.ne h2, e.symm.injective.ne h3, rfl⟩
    · exact Or.inr ⟨e.symm k, e.symm l, e.symm.injective.ne hkl, rfl⟩
  · rintro (⟨i, j, k, h1, h2, h3, rfl⟩ | ⟨k, l, hkl, rfl⟩)
    · exact Or.inl ⟨e i, e j, e k,
        e.injective.ne h1, e.injective.ne h2, e.injective.ne h3, by simp⟩
    · exact Or.inr ⟨e k, e l, e.injective.ne hkl, by simp⟩

theorem reindexTet_closedSimplex (T : Tet) (e : Fin 4 ≃ Fin 4) :
    (T.reindex e).closedSimplex = T.closedSimplex := by
  rw [Affine.Simplex.closedSimplex_def, Affine.Simplex.closedSimplex_def,
    Affine.Simplex.reindex_range_points]

theorem reindexTet_isLongestEdge (T : Tet) (e : Fin 4 ≃ Fin 4) {ed : Sym2 Vec3} :
    IsLongestEdge (T.reindex e) ed ↔ IsLongestEdge T ed := by
  simp [isLongestEdge_iff, reindexTet_tetEdges, reindexTet_maxEdgeLength]

theorem reindexTet_isUniqueLongestEdge (T : Tet) (e : Fin 4 ≃ Fin 4) {ed : Sym2 Vec3} :
    IsUniqueLongestEdge (T.reindex e) ed ↔ IsUniqueLongestEdge T ed := by
  simp [isUniqueLongestEdge_iff, reindexTet_tetEdges, reindexTet_maxEdgeLength]

end Papers.arxiv_2609_29153
