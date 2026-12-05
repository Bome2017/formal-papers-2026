module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawel Nurowski, "Continuous Families of
   Central Configurations for Even-Power Homogeneous Potentials", arXiv:2610.04136 (v1),
   https://arxiv.org/abs/2610.04136v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04136.ConcreteDesignFamilies
public import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Platonic Solid Coordinates and Collision-Freeness

Vertex coordinates, sphere-radius norms, and collision-freeness of the five Platonic solids in
$\mathbb{R}^3$ for
`arXiv:2610.04136v1` (*Continuous Families of Central Configurations for Even-Power Homogeneous
Potentials* by Paweł Nurowski).

## Main declarations

* `Papers.arxiv_2610_04136.PlatonicSolid`,
  `Papers.arxiv_2610_04136.PlatonicSolid.numVertices`,
  `Papers.arxiv_2610_04136.PlatonicSolid.designStrength`.
* `Papers.arxiv_2610_04136.platonicVertices`,
  `Papers.arxiv_2610_04136.platonicVertices_smul`,
  `Papers.arxiv_2610_04136.platonicVertices_tetrahedron_one`,
  `Papers.arxiv_2610_04136.platonicVertices_cube_one`,
  `Papers.arxiv_2610_04136.platonicVertices_octahedron`,
  `Papers.arxiv_2610_04136.platonicVertices_dodecahedron_one_castAdd`,
  `Papers.arxiv_2610_04136.platonicVertices_dodecahedron_one_natAdd`,
  `Papers.arxiv_2610_04136.platonicVertices_icosahedron_one`,
  `Papers.arxiv_2610_04136.norm_platonicVertices`,
  `Papers.arxiv_2610_04136.isCollisionFree_platonicVertices`.

## Source correspondence

* `even_power_central_configurations_v024.tex`:
  `\label{tab:platonic-design-strengths}`.

## References

* Paweł Nurowski, *Continuous Families of Central Configurations for Even-Power Homogeneous
  Potentials*, `arXiv:2610.04136v1` (2026), https://arxiv.org/abs/2610.04136v1.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_04136

open MeasureTheory Metric Set Finset
open _root_.Dynamics
open scoped RealInnerProductSpace

/-- The five Platonic solids. -/
inductive PlatonicSolid : Type
  | tetrahedron
  | cube
  | octahedron
  | dodecahedron
  | icosahedron
  deriving DecidableEq, Repr

/-- Number of vertices of each Platonic solid: $4, 8, 6, 20, 12$. -/
@[expose] def PlatonicSolid.numVertices : PlatonicSolid → ℕ
  | .tetrahedron => 4
  | .cube => 8
  | .octahedron => 6
  | .dodecahedron => 20
  | .icosahedron => 12

@[simp] theorem PlatonicSolid.numVertices_tetrahedron :
    PlatonicSolid.tetrahedron.numVertices = 4 := rfl
@[simp] theorem PlatonicSolid.numVertices_cube :
    PlatonicSolid.cube.numVertices = 8 := rfl
@[simp] theorem PlatonicSolid.numVertices_octahedron :
    PlatonicSolid.octahedron.numVertices = 6 := rfl
@[simp] theorem PlatonicSolid.numVertices_dodecahedron :
    PlatonicSolid.dodecahedron.numVertices = 20 := rfl
@[simp] theorem PlatonicSolid.numVertices_icosahedron :
    PlatonicSolid.icosahedron.numVertices = 12 := rfl

/-- Spherical-design strength of the equal-weight vertex set of each Platonic solid:
$2, 3, 3, 5, 5$. -/
@[expose] def PlatonicSolid.designStrength : PlatonicSolid → ℕ
  | .tetrahedron => 2
  | .cube => 3
  | .octahedron => 3
  | .dodecahedron => 5
  | .icosahedron => 5

@[simp] theorem PlatonicSolid.designStrength_tetrahedron :
    PlatonicSolid.tetrahedron.designStrength = 2 := rfl
@[simp] theorem PlatonicSolid.designStrength_cube :
    PlatonicSolid.cube.designStrength = 3 := rfl
@[simp] theorem PlatonicSolid.designStrength_octahedron :
    PlatonicSolid.octahedron.designStrength = 3 := rfl
@[simp] theorem PlatonicSolid.designStrength_dodecahedron :
    PlatonicSolid.dodecahedron.designStrength = 5 := rfl
@[simp] theorem PlatonicSolid.designStrength_icosahedron :
    PlatonicSolid.icosahedron.designStrength = 5 := rfl

private def vec3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x, y, z]
private lemma vec3_apply_zero (x y z : ℝ) : vec3 x y z 0 = x := rfl
private lemma vec3_apply_one (x y z : ℝ) : vec3 x y z 1 = y := rfl
private lemma vec3_apply_two (x y z : ℝ) : vec3 x y z 2 = z := rfl
private lemma vec3_apply_mk0 (x y z : ℝ) (h) : (vec3 x y z).ofLp ⟨0, h⟩ = x := rfl
private lemma vec3_apply_mk1 (x y z : ℝ) (h) : (vec3 x y z).ofLp ⟨1, h⟩ = y := rfl
private lemma vec3_apply_mk2 (x y z : ℝ) (h) : (vec3 x y z).ofLp ⟨2, h⟩ = z := rfl

private lemma norm_smul_vec3 {c x y z : ℝ} (hc : 0 < c)
    (h : c ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) = 1) : ‖c • vec3 x y z‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg hc.le]
  have hsq : (c * ‖vec3 x y z‖) ^ 2 = 1 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
      Real.norm_eq_abs, sq_abs]; exact h
  nlinarith [mul_nonneg hc.le (norm_nonneg (vec3 x y z))]

private lemma inner_vec3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪vec3 x₁ y₁ z₁, vec3 x₂ y₂ z₂⟫ = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [vec3_apply_zero, vec3_apply_one, vec3_apply_two, mul_comm]

private lemma goldenRatio_inv_eq : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 :=
  inv_eq_of_mul_eq_one_right (by linear_combination Real.goldenRatio_sq)

private lemma goldenRatio_pow_four : Real.goldenRatio ^ 4 = 3 * Real.goldenRatio + 2 := by
  linear_combination (Real.goldenRatio ^ 2 + Real.goldenRatio + 2) * Real.goldenRatio_sq

private lemma goldenRatio_inv_sq_add_sq : (Real.goldenRatio⁻¹) ^ 2 + Real.goldenRatio ^ 2 = 3 := by
  rw [goldenRatio_inv_eq]; linear_combination 2 * Real.goldenRatio_sq

private lemma goldenRatio_inv_pow_four_add_pow_four :
    (Real.goldenRatio⁻¹) ^ 4 + Real.goldenRatio ^ 4 = 7 := by
  rw [goldenRatio_inv_eq]
  linear_combination (2 * Real.goldenRatio ^ 2 - 2 * Real.goldenRatio + 6) * Real.goldenRatio_sq

private def tetrahedronUnitVertex : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![((Real.sqrt 3)⁻¹) • vec3 1 1 1, ((Real.sqrt 3)⁻¹) • vec3 1 (-1) (-1),
    ((Real.sqrt 3)⁻¹) • vec3 (-1) 1 (-1), ((Real.sqrt 3)⁻¹) • vec3 (-1) (-1) 1]

private def cubeUnitVertex : Fin 8 → EuclideanSpace ℝ (Fin 3) :=
  ![((Real.sqrt 3)⁻¹) • vec3 1 1 1, ((Real.sqrt 3)⁻¹) • vec3 1 1 (-1),
    ((Real.sqrt 3)⁻¹) • vec3 1 (-1) 1, ((Real.sqrt 3)⁻¹) • vec3 1 (-1) (-1),
    ((Real.sqrt 3)⁻¹) • vec3 (-1) 1 1, ((Real.sqrt 3)⁻¹) • vec3 (-1) 1 (-1),
    ((Real.sqrt 3)⁻¹) • vec3 (-1) (-1) 1, ((Real.sqrt 3)⁻¹) • vec3 (-1) (-1) (-1)]

private def icosahedronUnitVertex : Fin 12 → EuclideanSpace ℝ (Fin 3) :=
  ![((Real.sqrt (Real.goldenRatio + 2))⁻¹) • vec3 0 1 Real.goldenRatio,
    ((Real.sqrt (Real.goldenRatio + 2))⁻¹) • vec3 0 1 (-Real.goldenRatio),
    ((Real.sqrt (Real.goldenRatio + 2))⁻¹) • vec3 0 (-1) Real.goldenRatio,
    ((Real.sqrt (Real.goldenRatio + 2))⁻¹) • vec3 0 (-1) (-Real.goldenRatio),
    ((Real.sqrt (Real.goldenRatio + 2))⁻¹) • vec3 Real.goldenRatio 0 1,
    ((Real.sqrt (Real.goldenRatio + 2))⁻¹) • vec3 Real.goldenRatio 0 (-1),
    ((Real.sqrt (Real.goldenRatio + 2))⁻¹) • vec3 (-Real.goldenRatio) 0 1,
    ((Real.sqrt (Real.goldenRatio + 2))⁻¹) • vec3 (-Real.goldenRatio) 0 (-1),
    ((Real.sqrt (Real.goldenRatio + 2))⁻¹) • vec3 1 Real.goldenRatio 0,
    ((Real.sqrt (Real.goldenRatio + 2))⁻¹) • vec3 1 (-Real.goldenRatio) 0,
    ((Real.sqrt (Real.goldenRatio + 2))⁻¹) • vec3 (-1) Real.goldenRatio 0,
    ((Real.sqrt (Real.goldenRatio + 2))⁻¹) • vec3 (-1) (-Real.goldenRatio) 0]

private def dodecahedronGoldenUnitVertex : Fin 12 → EuclideanSpace ℝ (Fin 3) :=
  ![((Real.sqrt 3)⁻¹) • vec3 0 Real.goldenRatio⁻¹ Real.goldenRatio,
    ((Real.sqrt 3)⁻¹) • vec3 0 Real.goldenRatio⁻¹ (-Real.goldenRatio),
    ((Real.sqrt 3)⁻¹) • vec3 0 (-Real.goldenRatio⁻¹) Real.goldenRatio,
    ((Real.sqrt 3)⁻¹) • vec3 0 (-Real.goldenRatio⁻¹) (-Real.goldenRatio),
    ((Real.sqrt 3)⁻¹) • vec3 Real.goldenRatio 0 Real.goldenRatio⁻¹,
    ((Real.sqrt 3)⁻¹) • vec3 Real.goldenRatio 0 (-Real.goldenRatio⁻¹),
    ((Real.sqrt 3)⁻¹) • vec3 (-Real.goldenRatio) 0 Real.goldenRatio⁻¹,
    ((Real.sqrt 3)⁻¹) • vec3 (-Real.goldenRatio) 0 (-Real.goldenRatio⁻¹),
    ((Real.sqrt 3)⁻¹) • vec3 Real.goldenRatio⁻¹ Real.goldenRatio 0,
    ((Real.sqrt 3)⁻¹) • vec3 Real.goldenRatio⁻¹ (-Real.goldenRatio) 0,
    ((Real.sqrt 3)⁻¹) • vec3 (-Real.goldenRatio⁻¹) Real.goldenRatio 0,
    ((Real.sqrt 3)⁻¹) • vec3 (-Real.goldenRatio⁻¹) (-Real.goldenRatio) 0]

private def dodecahedronUnitVertex : Fin 20 → EuclideanSpace ℝ (Fin 3) :=
  Fin.append cubeUnitVertex dodecahedronGoldenUnitVertex

/-- Standard vertex coordinates of the five Platonic solids on the sphere of radius $R$ in
$\mathbb{R}^3$. -/
def platonicVertices (P : PlatonicSolid) (R : ℝ) :
    Fin P.numVertices → EuclideanSpace ℝ (Fin 3) :=
  match P with
  | .tetrahedron => fun i ↦ R • tetrahedronUnitVertex i
  | .cube => fun i ↦ R • cubeUnitVertex i
  | .octahedron => crossPolytopeVertices (EuclideanSpace.basisFun (Fin 3) ℝ) R
  | .dodecahedron => fun i ↦ R • dodecahedronUnitVertex i
  | .icosahedron => fun i ↦ R • icosahedronUnitVertex i

/-- Radial scaling formula for `platonicVertices`. -/
theorem platonicVertices_smul (P : PlatonicSolid) (R : ℝ) (i : Fin P.numVertices) :
    platonicVertices P R i = R • platonicVertices P 1 i := by
  cases P
  · change R • tetrahedronUnitVertex i = R • ((1 : ℝ) • tetrahedronUnitVertex i); simp
  · change R • cubeUnitVertex i = R • ((1 : ℝ) • cubeUnitVertex i); simp
  · change crossPolytopeVertices (EuclideanSpace.basisFun (Fin 3) ℝ) R i =
      R • crossPolytopeVertices (EuclideanSpace.basisFun (Fin 3) ℝ) 1 i
    revert i
    refine Fin.addCases (m := 3) (n := 3) (fun α ↦ ?_) (fun α ↦ ?_)
    · simp
    · simp [smul_neg]
  · change R • dodecahedronUnitVertex i = R • ((1 : ℝ) • dodecahedronUnitVertex i); simp
  · change R • icosahedronUnitVertex i = R • ((1 : ℝ) • icosahedronUnitVertex i); simp

/-- Explicit unit-sphere tetrahedron vertex coordinates. -/
theorem platonicVertices_tetrahedron_one (i : Fin 4) :
    platonicVertices .tetrahedron 1 i =
      ((Real.sqrt 3)⁻¹) •
        ![WithLp.toLp 2 ![1, 1, 1], WithLp.toLp 2 ![1, -1, -1],
          WithLp.toLp 2 ![-1, 1, -1], WithLp.toLp 2 ![-1, -1, 1]] i := by
  dsimp only [platonicVertices]; rw [one_smul]
  fin_cases i <;> rfl

/-- Explicit unit-sphere cube vertex coordinates. -/
theorem platonicVertices_cube_one (i : Fin 8) :
    platonicVertices .cube 1 i =
      ((Real.sqrt 3)⁻¹) •
        ![WithLp.toLp 2 ![1, 1, 1], WithLp.toLp 2 ![1, 1, -1],
          WithLp.toLp 2 ![1, -1, 1], WithLp.toLp 2 ![1, -1, -1],
          WithLp.toLp 2 ![-1, 1, 1], WithLp.toLp 2 ![-1, 1, -1],
          WithLp.toLp 2 ![-1, -1, 1], WithLp.toLp 2 ![-1, -1, -1]] i := by
  dsimp only [platonicVertices]; rw [one_smul]
  fin_cases i <;> rfl

/-- Explicit octahedron vertex coordinates via `crossPolytopeVertices`. -/
theorem platonicVertices_octahedron (R : ℝ) :
    platonicVertices .octahedron R =
      crossPolytopeVertices (EuclideanSpace.basisFun (Fin 3) ℝ) R := by
  dsimp only [platonicVertices]

/-- Explicit unit-sphere dodecahedron vertex coordinates on the first $8$ (cube) indices. -/
theorem platonicVertices_dodecahedron_one_castAdd (j : Fin 8) :
    platonicVertices .dodecahedron 1 (Fin.castAdd 12 j) = platonicVertices .cube 1 j := by
  dsimp only [platonicVertices, dodecahedronUnitVertex]
  rw [one_smul, one_smul, Fin.append_left]

/-- Explicit unit-sphere dodecahedron vertex coordinates on the $12$ golden-ratio indices. -/
theorem platonicVertices_dodecahedron_one_natAdd (j : Fin 12) :
    platonicVertices .dodecahedron 1 (Fin.natAdd 8 j) =
      ((Real.sqrt 3)⁻¹) •
        ![WithLp.toLp 2 ![0, Real.goldenRatio⁻¹, Real.goldenRatio],
          WithLp.toLp 2 ![0, Real.goldenRatio⁻¹, -Real.goldenRatio],
          WithLp.toLp 2 ![0, -Real.goldenRatio⁻¹, Real.goldenRatio],
          WithLp.toLp 2 ![0, -Real.goldenRatio⁻¹, -Real.goldenRatio],
          WithLp.toLp 2 ![Real.goldenRatio, 0, Real.goldenRatio⁻¹],
          WithLp.toLp 2 ![Real.goldenRatio, 0, -Real.goldenRatio⁻¹],
          WithLp.toLp 2 ![-Real.goldenRatio, 0, Real.goldenRatio⁻¹],
          WithLp.toLp 2 ![-Real.goldenRatio, 0, -Real.goldenRatio⁻¹],
          WithLp.toLp 2 ![Real.goldenRatio⁻¹, Real.goldenRatio, 0],
          WithLp.toLp 2 ![Real.goldenRatio⁻¹, -Real.goldenRatio, 0],
          WithLp.toLp 2 ![-Real.goldenRatio⁻¹, Real.goldenRatio, 0],
          WithLp.toLp 2 ![-Real.goldenRatio⁻¹, -Real.goldenRatio, 0]] j := by
  dsimp only [platonicVertices, dodecahedronUnitVertex]
  rw [one_smul, Fin.append_right]
  fin_cases j <;> rfl

/-- Explicit unit-sphere icosahedron vertex coordinates. -/
theorem platonicVertices_icosahedron_one (i : Fin 12) :
    platonicVertices .icosahedron 1 i =
      ((Real.sqrt (Real.goldenRatio + 2))⁻¹) •
        ![WithLp.toLp 2 ![0, 1, Real.goldenRatio],
          WithLp.toLp 2 ![0, 1, -Real.goldenRatio],
          WithLp.toLp 2 ![0, -1, Real.goldenRatio],
          WithLp.toLp 2 ![0, -1, -Real.goldenRatio],
          WithLp.toLp 2 ![Real.goldenRatio, 0, 1],
          WithLp.toLp 2 ![Real.goldenRatio, 0, -1],
          WithLp.toLp 2 ![-Real.goldenRatio, 0, 1],
          WithLp.toLp 2 ![-Real.goldenRatio, 0, -1],
          WithLp.toLp 2 ![1, Real.goldenRatio, 0],
          WithLp.toLp 2 ![1, -Real.goldenRatio, 0],
          WithLp.toLp 2 ![-1, Real.goldenRatio, 0],
          WithLp.toLp 2 ![-1, -Real.goldenRatio, 0]] i := by
  dsimp only [platonicVertices]; rw [one_smul]
  fin_cases i <;> rfl

private lemma norm_tetrahedronUnitVertex (i : Fin 4) : ‖tetrahedronUnitVertex i‖ = 1 := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hc : 0 < (Real.sqrt 3)⁻¹ := by positivity
  fin_cases i <;> exact norm_smul_vec3 hc (by simp only [inv_pow]; rw [h3]; norm_num)

private lemma norm_cubeUnitVertex (i : Fin 8) : ‖cubeUnitVertex i‖ = 1 := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hc : 0 < (Real.sqrt 3)⁻¹ := by positivity
  fin_cases i <;> exact norm_smul_vec3 hc (by simp only [inv_pow]; rw [h3]; norm_num)

private lemma icosahedron_norm_eq {x y z : ℝ}
    (hsum : x ^ 2 + y ^ 2 + z ^ 2 = 1 + Real.goldenRatio ^ 2) :
    ‖((Real.sqrt (Real.goldenRatio + 2))⁻¹) • vec3 x y z‖ = 1 := by
  have hφ_pos : 0 < Real.goldenRatio + 2 := by linarith [Real.goldenRatio_pos]
  have hsq : (Real.sqrt (Real.goldenRatio + 2)) ^ 2 = Real.goldenRatio + 2 :=
    Real.sq_sqrt hφ_pos.le
  have hc : 0 < (Real.sqrt (Real.goldenRatio + 2))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hφ_pos)
  have hφ_sq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  refine norm_smul_vec3 hc ?_
  rw [hsum, inv_pow, hsq]
  generalize Real.goldenRatio = φ at hφ_pos hφ_sq ⊢
  field_simp [hφ_pos.ne']
  linear_combination hφ_sq

private lemma norm_icosahedronUnitVertex (i : Fin 12) : ‖icosahedronUnitVertex i‖ = 1 := by
  fin_cases i
  · exact icosahedron_norm_eq (by ring)
  · exact icosahedron_norm_eq (by ring)
  · exact icosahedron_norm_eq (by ring)
  · exact icosahedron_norm_eq (by ring)
  · exact icosahedron_norm_eq (by ring)
  · exact icosahedron_norm_eq (by ring)
  · exact icosahedron_norm_eq (by ring)
  · exact icosahedron_norm_eq (by ring)
  · exact icosahedron_norm_eq (by ring)
  · exact icosahedron_norm_eq (by ring)
  · exact icosahedron_norm_eq (by ring)
  · exact icosahedron_norm_eq (by ring)

private lemma dodecahedronGolden_norm_eq {x y z : ℝ}
    (hsum : x ^ 2 + y ^ 2 + z ^ 2 = (Real.goldenRatio⁻¹) ^ 2 + Real.goldenRatio ^ 2) :
    ‖((Real.sqrt 3)⁻¹) • vec3 x y z‖ = 1 := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hc : 0 < (Real.sqrt 3)⁻¹ := by positivity
  refine norm_smul_vec3 hc ?_
  rw [hsum, inv_pow, h3, goldenRatio_inv_sq_add_sq]
  norm_num

private lemma norm_dodecahedronGoldenUnitVertex (i : Fin 12) :
    ‖dodecahedronGoldenUnitVertex i‖ = 1 := by
  fin_cases i
  · exact dodecahedronGolden_norm_eq (by ring)
  · exact dodecahedronGolden_norm_eq (by ring)
  · exact dodecahedronGolden_norm_eq (by ring)
  · exact dodecahedronGolden_norm_eq (by ring)
  · exact dodecahedronGolden_norm_eq (by ring)
  · exact dodecahedronGolden_norm_eq (by ring)
  · exact dodecahedronGolden_norm_eq (by ring)
  · exact dodecahedronGolden_norm_eq (by ring)
  · exact dodecahedronGolden_norm_eq (by ring)
  · exact dodecahedronGolden_norm_eq (by ring)
  · exact dodecahedronGolden_norm_eq (by ring)
  · exact dodecahedronGolden_norm_eq (by ring)

private lemma norm_dodecahedronUnitVertex (i : Fin 20) : ‖dodecahedronUnitVertex i‖ = 1 := by
  refine Fin.addCases (m := 8) (n := 12) (fun j ↦ ?_) (fun j ↦ ?_) i
  · rw [dodecahedronUnitVertex, Fin.append_left]; exact norm_cubeUnitVertex j
  · rw [dodecahedronUnitVertex, Fin.append_right]; exact norm_dodecahedronGoldenUnitVertex j

/-- Every vertex of `platonicVertices P R` lies on the sphere of radius $R$ for $R > 0$. -/
theorem norm_platonicVertices (P : PlatonicSolid) {R : ℝ} (hR : 0 < R)
    (i : Fin P.numVertices) : ‖platonicVertices P R i‖ = R := by
  cases P
  · have h1 : ∀ j : Fin 4, ‖tetrahedronUnitVertex j‖ = 1 := norm_tetrahedronUnitVertex
    rw [platonicVertices, norm_smul, Real.norm_of_nonneg hR.le, h1 (i : Fin 4), mul_one]
  · have h1 : ∀ j : Fin 8, ‖cubeUnitVertex j‖ = 1 := norm_cubeUnitVertex
    rw [platonicVertices, norm_smul, Real.norm_of_nonneg hR.le, h1 (i : Fin 8), mul_one]
  · exact norm_crossPolytopeVertices (EuclideanSpace.basisFun (Fin 3) ℝ) hR i
  · have h1 : ∀ j : Fin 20, ‖dodecahedronUnitVertex j‖ = 1 := norm_dodecahedronUnitVertex
    rw [platonicVertices, norm_smul, Real.norm_of_nonneg hR.le, h1 (i : Fin 20), mul_one]
  · have h1 : ∀ j : Fin 12, ‖icosahedronUnitVertex j‖ = 1 := norm_icosahedronUnitVertex
    rw [platonicVertices, norm_smul, Real.norm_of_nonneg hR.le, h1 (i : Fin 12), mul_one]

private def coordSign (x : ℝ) : ℤ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

private lemma coordSign_pos {x : ℝ} (hx : 0 < x) : coordSign x = 1 := by
  simp [coordSign, hx]

private lemma coordSign_neg {x : ℝ} (hx : x < 0) : coordSign x = -1 := by
  simp [coordSign, hx, hx.not_gt]

private lemma coordSign_zero : coordSign 0 = 0 := by
  simp [coordSign]

private lemma coordSign_mul_pos {c x : ℝ} (hc : 0 < c) : coordSign (c * x) = coordSign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [coordSign_neg (mul_neg_of_pos_of_neg hc hx), coordSign_neg hx]
  · rw [mul_zero]
  · rw [coordSign_pos (mul_pos hc hx), coordSign_pos hx]

private def vecSign (v : EuclideanSpace ℝ (Fin 3)) : ℤ × ℤ × ℤ :=
  (coordSign (v 0), coordSign (v 1), coordSign (v 2))

private lemma vecSign_smul_vec3 {c x y z : ℝ} (hc : 0 < c) {sx sy sz : ℤ}
    (hx : coordSign x = sx) (hy : coordSign y = sy) (hz : coordSign z = sz) :
    vecSign (c • vec3 x y z) = (sx, sy, sz) := by
  simp only [vecSign, PiLp.smul_apply, smul_eq_mul, vec3_apply_zero, vec3_apply_one,
    vec3_apply_two, coordSign_mul_pos hc, hx, hy, hz]

private def tetraSignTable : Fin 4 → ℤ × ℤ × ℤ :=
  ![(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]

private def tetraSignIdx : ℤ × ℤ × ℤ → Fin 4
  | (1, 1, 1) => 0
  | (1, -1, -1) => 1
  | (-1, 1, -1) => 2
  | _ => 3

private lemma tetraSignTable_injective : Function.Injective tetraSignTable := by
  intro i j h
  have hi : tetraSignIdx (tetraSignTable i) = i := by fin_cases i <;> rfl
  have hj : tetraSignIdx (tetraSignTable j) = j := by fin_cases j <;> rfl
  rw [← hi, ← hj, h]

private lemma vecSign_tetrahedron (i : Fin 4) :
    vecSign (tetrahedronUnitVertex i) = tetraSignTable i := by
  have hc : 0 < (Real.sqrt 3)⁻¹ := by positivity
  have h1 : coordSign 1 = 1 := coordSign_pos one_pos
  have hm1 : coordSign (-1) = -1 := coordSign_neg (by norm_num)
  fin_cases i
  · exact vecSign_smul_vec3 hc h1 h1 h1
  · exact vecSign_smul_vec3 hc h1 hm1 hm1
  · exact vecSign_smul_vec3 hc hm1 h1 hm1
  · exact vecSign_smul_vec3 hc hm1 hm1 h1

private lemma tetrahedronUnitVertex_injective : Function.Injective tetrahedronUnitVertex := by
  intro i j hij
  exact tetraSignTable_injective
    ((vecSign_tetrahedron i).symm.trans ((congrArg vecSign hij).trans (vecSign_tetrahedron j)))

private def cubeSignTable : Fin 8 → ℤ × ℤ × ℤ :=
  ![(1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1),
    (-1, 1, 1), (-1, 1, -1), (-1, -1, 1), (-1, -1, -1)]

private def cubeSignIdx : ℤ × ℤ × ℤ → Fin 8
  | (1, 1, 1) => 0
  | (1, 1, -1) => 1
  | (1, -1, 1) => 2
  | (1, -1, -1) => 3
  | (-1, 1, 1) => 4
  | (-1, 1, -1) => 5
  | (-1, -1, 1) => 6
  | _ => 7

private lemma cubeSignTable_injective : Function.Injective cubeSignTable := by
  intro i j h
  have hi : cubeSignIdx (cubeSignTable i) = i := by fin_cases i <;> rfl
  have hj : cubeSignIdx (cubeSignTable j) = j := by fin_cases j <;> rfl
  rw [← hi, ← hj, h]

private lemma vecSign_cube (i : Fin 8) :
    vecSign (cubeUnitVertex i) = cubeSignTable i := by
  have hc : 0 < (Real.sqrt 3)⁻¹ := by positivity
  have h1 : coordSign 1 = 1 := coordSign_pos one_pos
  have hm1 : coordSign (-1) = -1 := coordSign_neg (by norm_num)
  fin_cases i
  · exact vecSign_smul_vec3 hc h1 h1 h1
  · exact vecSign_smul_vec3 hc h1 h1 hm1
  · exact vecSign_smul_vec3 hc h1 hm1 h1
  · exact vecSign_smul_vec3 hc h1 hm1 hm1
  · exact vecSign_smul_vec3 hc hm1 h1 h1
  · exact vecSign_smul_vec3 hc hm1 h1 hm1
  · exact vecSign_smul_vec3 hc hm1 hm1 h1
  · exact vecSign_smul_vec3 hc hm1 hm1 hm1

private lemma cubeUnitVertex_injective : Function.Injective cubeUnitVertex := by
  intro i j hij
  exact cubeSignTable_injective
    ((vecSign_cube i).symm.trans ((congrArg vecSign hij).trans (vecSign_cube j)))

private def goldSignTable : Fin 12 → ℤ × ℤ × ℤ :=
  ![(0, 1, 1), (0, 1, -1), (0, -1, 1), (0, -1, -1),
    (1, 0, 1), (1, 0, -1), (-1, 0, 1), (-1, 0, -1),
    (1, 1, 0), (1, -1, 0), (-1, 1, 0), (-1, -1, 0)]

private def goldSignIdx : ℤ × ℤ × ℤ → Fin 12
  | (0, 1, 1) => 0
  | (0, 1, -1) => 1
  | (0, -1, 1) => 2
  | (0, -1, -1) => 3
  | (1, 0, 1) => 4
  | (1, 0, -1) => 5
  | (-1, 0, 1) => 6
  | (-1, 0, -1) => 7
  | (1, 1, 0) => 8
  | (1, -1, 0) => 9
  | (-1, 1, 0) => 10
  | _ => 11

private lemma goldSignTable_injective : Function.Injective goldSignTable := by
  intro i j h
  have hi : goldSignIdx (goldSignTable i) = i := by fin_cases i <;> rfl
  have hj : goldSignIdx (goldSignTable j) = j := by fin_cases j <;> rfl
  rw [← hi, ← hj, h]

private lemma vecSign_icosahedron (i : Fin 12) :
    vecSign (icosahedronUnitVertex i) = goldSignTable i := by
  have hφ_pos : 0 < Real.goldenRatio + 2 := by linarith [Real.goldenRatio_pos]
  have hc : 0 < (Real.sqrt (Real.goldenRatio + 2))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr hφ_pos)
  have h0 : coordSign 0 = 0 := coordSign_zero
  have h1 : coordSign 1 = 1 := coordSign_pos one_pos
  have hm1 : coordSign (-1) = -1 := coordSign_neg (by norm_num)
  have hφ : coordSign Real.goldenRatio = 1 := coordSign_pos Real.goldenRatio_pos
  have hmφ : coordSign (-Real.goldenRatio) = -1 :=
    coordSign_neg (neg_lt_zero.mpr Real.goldenRatio_pos)
  fin_cases i
  · exact vecSign_smul_vec3 hc h0 h1 hφ
  · exact vecSign_smul_vec3 hc h0 h1 hmφ
  · exact vecSign_smul_vec3 hc h0 hm1 hφ
  · exact vecSign_smul_vec3 hc h0 hm1 hmφ
  · exact vecSign_smul_vec3 hc hφ h0 h1
  · exact vecSign_smul_vec3 hc hφ h0 hm1
  · exact vecSign_smul_vec3 hc hmφ h0 h1
  · exact vecSign_smul_vec3 hc hmφ h0 hm1
  · exact vecSign_smul_vec3 hc h1 hφ h0
  · exact vecSign_smul_vec3 hc h1 hmφ h0
  · exact vecSign_smul_vec3 hc hm1 hφ h0
  · exact vecSign_smul_vec3 hc hm1 hmφ h0

private lemma icosahedronUnitVertex_injective : Function.Injective icosahedronUnitVertex := by
  intro i j hij
  exact goldSignTable_injective
    ((vecSign_icosahedron i).symm.trans ((congrArg vecSign hij).trans (vecSign_icosahedron j)))

private lemma vecSign_dodecahedronGolden (i : Fin 12) :
    vecSign (dodecahedronGoldenUnitVertex i) = goldSignTable i := by
  have hc : 0 < (Real.sqrt 3)⁻¹ := by positivity
  have h0 : coordSign 0 = 0 := coordSign_zero
  have hφ : coordSign Real.goldenRatio = 1 := coordSign_pos Real.goldenRatio_pos
  have hmφ : coordSign (-Real.goldenRatio) = -1 :=
    coordSign_neg (neg_lt_zero.mpr Real.goldenRatio_pos)
  have hφi_pos : 0 < Real.goldenRatio⁻¹ := inv_pos.mpr Real.goldenRatio_pos
  have hφi : coordSign Real.goldenRatio⁻¹ = 1 := coordSign_pos hφi_pos
  have hmφi : coordSign (-Real.goldenRatio⁻¹) = -1 :=
    coordSign_neg (neg_lt_zero.mpr hφi_pos)
  fin_cases i
  · exact vecSign_smul_vec3 hc h0 hφi hφ
  · exact vecSign_smul_vec3 hc h0 hφi hmφ
  · exact vecSign_smul_vec3 hc h0 hmφi hφ
  · exact vecSign_smul_vec3 hc h0 hmφi hmφ
  · exact vecSign_smul_vec3 hc hφ h0 hφi
  · exact vecSign_smul_vec3 hc hφ h0 hmφi
  · exact vecSign_smul_vec3 hc hmφ h0 hφi
  · exact vecSign_smul_vec3 hc hmφ h0 hmφi
  · exact vecSign_smul_vec3 hc hφi hφ h0
  · exact vecSign_smul_vec3 hc hφi hmφ h0
  · exact vecSign_smul_vec3 hc hmφi hφ h0
  · exact vecSign_smul_vec3 hc hmφi hmφ h0

private lemma dodecahedronGoldenUnitVertex_injective :
    Function.Injective dodecahedronGoldenUnitVertex := by
  intro i j hij
  exact goldSignTable_injective
    ((vecSign_dodecahedronGolden i).symm.trans
      ((congrArg vecSign hij).trans (vecSign_dodecahedronGolden j)))

private lemma dodecahedronUnitVertex_injective : Function.Injective dodecahedronUnitVertex := by
  have hcube_nz (i : Fin 8) :
      (cubeSignTable i).1 ≠ 0 ∧ (cubeSignTable i).2.1 ≠ 0 ∧ (cubeSignTable i).2.2 ≠ 0 := by
    fin_cases i <;> decide
  have hgold_z (j : Fin 12) :
      (goldSignTable j).1 = 0 ∨ (goldSignTable j).2.1 = 0 ∨ (goldSignTable j).2.2 = 0 := by
    fin_cases j <;> decide
  have hdisj (i : Fin 8) (j : Fin 12) : cubeUnitVertex i ≠ dodecahedronGoldenUnitVertex j := by
    intro h
    have heq : cubeSignTable i = goldSignTable j :=
      (vecSign_cube i).symm.trans ((congrArg vecSign h).trans (vecSign_dodecahedronGolden j))
    rcases hcube_nz i with ⟨h0, h1, h2⟩
    rcases hgold_z j with g0 | g1 | g2
    · exact h0 (by rw [heq, g0])
    · exact h1 (by rw [heq, g1])
    · exact h2 (by rw [heq, g2])
  intro p q hpq; revert hpq
  refine Fin.addCases (m := 8) (n := 12) (fun i ↦ ?_) (fun i ↦ ?_) p
  · refine Fin.addCases (m := 8) (n := 12) (fun j hpq ↦ ?_) (fun j hpq ↦ ?_) q
    · rw [dodecahedronUnitVertex, Fin.append_left, Fin.append_left] at hpq
      exact congrArg _ (cubeUnitVertex_injective hpq)
    · rw [dodecahedronUnitVertex, Fin.append_left, Fin.append_right] at hpq
      exact absurd hpq (hdisj i j)
  · refine Fin.addCases (m := 8) (n := 12) (fun j hpq ↦ ?_) (fun j hpq ↦ ?_) q
    · rw [dodecahedronUnitVertex, Fin.append_right, Fin.append_left] at hpq
      exact absurd hpq.symm (hdisj j i)
    · rw [dodecahedronUnitVertex, Fin.append_right, Fin.append_right] at hpq
      exact congrArg _ (dodecahedronGoldenUnitVertex_injective hpq)

/-- Every Platonic solid vertex configuration on $S_R(\mathbb{R}^3)$ ($R > 0$) is
collision-free. -/
theorem isCollisionFree_platonicVertices (P : PlatonicSolid) {R : ℝ} (hR : 0 < R) :
    IsCollisionFree (platonicVertices P R) := by
  cases P
  · rw [isCollisionFree_iff]; intro i j hij heq
    exact hij (tetrahedronUnitVertex_injective (smul_right_injective _ hR.ne' heq))
  · rw [isCollisionFree_iff]; intro i j hij heq
    exact hij (cubeUnitVertex_injective (smul_right_injective _ hR.ne' heq))
  · exact isCollisionFree_crossPolytopeVertices (EuclideanSpace.basisFun (Fin 3) ℝ) hR
  · rw [isCollisionFree_iff]; intro i j hij heq
    exact hij (dodecahedronUnitVertex_injective (smul_right_injective _ hR.ne' heq))
  · rw [isCollisionFree_iff]; intro i j hij heq
    exact hij (icosahedronUnitVertex_injective (smul_right_injective _ hR.ne' heq))

end Papers.arxiv_2610_04136
