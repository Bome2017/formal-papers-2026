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

public import Papers.arxiv_2610_04136.PlatonicSimplexDesign
public import Papers.arxiv_2610_04136.PlatonicSolidCoordinates

import Papers.arxiv_2610_04136.PlatonicSolidMoments

/-!
# The Five Platonic Solids as Weighted Spherical Designs

Spherical-design strengths (Table 2) of the five
Platonic solids in $\mathbb{R}^3$ for `arXiv:2610.04136v1` (*Continuous Families of Central
Configurations for Even-Power Homogeneous Potentials* by Paweł Nurowski), building on
`PlatonicSimplexDesign`, `PlatonicSolidCoordinates`, and `PlatonicSolidMoments`.

## Main declarations

* `Papers.arxiv_2610_04136.isWeightedSphericalDesign_platonic`.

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
open Papers.arxiv_2610_04136.Quadrature
open scoped RealInnerProductSpace

/-! ### 1. The five Platonic solids as weighted spherical designs (Table 2) -/

section PlatonicSolids

private def vec3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x, y, z]
private lemma vec3_apply_zero (x y z : ℝ) : vec3 x y z 0 = x := rfl
private lemma vec3_apply_one (x y z : ℝ) : vec3 x y z 1 = y := rfl
private lemma vec3_apply_two (x y z : ℝ) : vec3 x y z 2 = z := rfl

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

private def permOfInvol {n : ℕ} (f : Fin n → Fin n) (hf : ∀ i, f (f i) = i) : Equiv.Perm (Fin n) :=
  ⟨f, f, hf, hf⟩

private def cubeFlipPerm : Fin 3 → Equiv.Perm (Fin 8) :=
  ![permOfInvol ![4, 5, 6, 7, 0, 1, 2, 3] (fun i ↦ by fin_cases i <;> rfl),
    permOfInvol ![2, 3, 0, 1, 6, 7, 4, 5] (fun i ↦ by fin_cases i <;> rfl),
    permOfInvol ![1, 0, 3, 2, 5, 4, 7, 6] (fun i ↦ by fin_cases i <;> rfl)]

private lemma flip_smul_vec3_zero {c x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (hx : x₁ = -x₂) (hy : y₁ = y₂) (hz : z₁ = z₂) (β : Fin 3) :
    (c • vec3 x₁ y₁ z₁) β =
      if β = 0 then -(c • vec3 x₂ y₂ z₂) β else (c • vec3 x₂ y₂ z₂) β := by
  subst hx hy hz
  fin_cases β
  · simp [PiLp.smul_apply, smul_eq_mul, vec3_apply_zero]
  · simp [PiLp.smul_apply, smul_eq_mul, vec3_apply_one]
  · simp [PiLp.smul_apply, smul_eq_mul, vec3_apply_two]

private lemma flip_smul_vec3_one {c x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (hx : x₁ = x₂) (hy : y₁ = -y₂) (hz : z₁ = z₂) (β : Fin 3) :
    (c • vec3 x₁ y₁ z₁) β =
      if β = 1 then -(c • vec3 x₂ y₂ z₂) β else (c • vec3 x₂ y₂ z₂) β := by
  subst hx hy hz
  fin_cases β
  · simp [PiLp.smul_apply, smul_eq_mul, vec3_apply_zero]
  · simp [PiLp.smul_apply, smul_eq_mul, vec3_apply_one]
  · simp [PiLp.smul_apply, smul_eq_mul, vec3_apply_two]

private lemma flip_smul_vec3_two {c x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (hz : z₁ = -z₂) (β : Fin 3) :
    (c • vec3 x₁ y₁ z₁) β =
      if β = 2 then -(c • vec3 x₂ y₂ z₂) β else (c • vec3 x₂ y₂ z₂) β := by
  subst hx hy hz
  fin_cases β
  · simp [PiLp.smul_apply, smul_eq_mul, vec3_apply_zero]
  · simp [PiLp.smul_apply, smul_eq_mul, vec3_apply_one]
  · simp [PiLp.smul_apply, smul_eq_mul, vec3_apply_two]

private lemma cubeUnitVertex_flip0 (i : Fin 8) (β : Fin 3) :
    cubeUnitVertex (cubeFlipPerm 0 i) β =
      if β = 0 then -cubeUnitVertex i β else cubeUnitVertex i β := by
  fin_cases i
  · exact flip_smul_vec3_zero rfl rfl rfl β
  · exact flip_smul_vec3_zero rfl rfl rfl β
  · exact flip_smul_vec3_zero rfl rfl rfl β
  · exact flip_smul_vec3_zero rfl rfl rfl β
  · exact flip_smul_vec3_zero (neg_neg 1).symm rfl rfl β
  · exact flip_smul_vec3_zero (neg_neg 1).symm rfl rfl β
  · exact flip_smul_vec3_zero (neg_neg 1).symm rfl rfl β
  · exact flip_smul_vec3_zero (neg_neg 1).symm rfl rfl β

private lemma cubeUnitVertex_flip1 (i : Fin 8) (β : Fin 3) :
    cubeUnitVertex (cubeFlipPerm 1 i) β =
      if β = 1 then -cubeUnitVertex i β else cubeUnitVertex i β := by
  fin_cases i
  · exact flip_smul_vec3_one rfl rfl rfl β
  · exact flip_smul_vec3_one rfl rfl rfl β
  · exact flip_smul_vec3_one rfl (neg_neg 1).symm rfl β
  · exact flip_smul_vec3_one rfl (neg_neg 1).symm rfl β
  · exact flip_smul_vec3_one rfl rfl rfl β
  · exact flip_smul_vec3_one rfl rfl rfl β
  · exact flip_smul_vec3_one rfl (neg_neg 1).symm rfl β
  · exact flip_smul_vec3_one rfl (neg_neg 1).symm rfl β

private lemma cubeUnitVertex_flip2 (i : Fin 8) (β : Fin 3) :
    cubeUnitVertex (cubeFlipPerm 2 i) β =
      if β = 2 then -cubeUnitVertex i β else cubeUnitVertex i β := by
  fin_cases i
  · exact flip_smul_vec3_two rfl rfl rfl β
  · exact flip_smul_vec3_two rfl rfl (neg_neg 1).symm β
  · exact flip_smul_vec3_two rfl rfl rfl β
  · exact flip_smul_vec3_two rfl rfl (neg_neg 1).symm β
  · exact flip_smul_vec3_two rfl rfl rfl β
  · exact flip_smul_vec3_two rfl rfl (neg_neg 1).symm β
  · exact flip_smul_vec3_two rfl rfl rfl β
  · exact flip_smul_vec3_two rfl rfl (neg_neg 1).symm β

private lemma cubeUnitVertex_flip (α : Fin 3) (i : Fin 8) (β : Fin 3) :
    cubeUnitVertex (cubeFlipPerm α i) β =
      if β = α then -cubeUnitVertex i β else cubeUnitVertex i β := by
  fin_cases α
  · exact cubeUnitVertex_flip0 i β
  · exact cubeUnitVertex_flip1 i β
  · exact cubeUnitVertex_flip2 i β

private lemma cube_vec3_coord_sq {x y z : ℝ} (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (hz : z ^ 2 = 1)
    (k : Fin 3) : (((Real.sqrt 3)⁻¹ • vec3 x y z) k) ^ 2 = 1 / 3 := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [PiLp.smul_apply, smul_eq_mul, mul_pow, inv_pow, h3]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 from by fin_cases k <;> simp) with rfl | rfl | rfl
  · rw [vec3_apply_zero, hx]; norm_num
  · rw [vec3_apply_one, hy]; norm_num
  · rw [vec3_apply_two, hz]; norm_num

private lemma cubeUnitVertex_coord_sq (i : Fin 8) (k : Fin 3) :
    (cubeUnitVertex i k) ^ 2 = 1 / 3 := by
  have h1 : (1 : ℝ) ^ 2 = 1 := one_pow 2
  have hm1 : (-1 : ℝ) ^ 2 = 1 := by norm_num
  fin_cases i
  · exact cube_vec3_coord_sq h1 h1 h1 k
  · exact cube_vec3_coord_sq h1 h1 hm1 k
  · exact cube_vec3_coord_sq h1 hm1 h1 k
  · exact cube_vec3_coord_sq h1 hm1 hm1 k
  · exact cube_vec3_coord_sq hm1 h1 h1 k
  · exact cube_vec3_coord_sq hm1 h1 hm1 k
  · exact cube_vec3_coord_sq hm1 hm1 h1 k
  · exact cube_vec3_coord_sq hm1 hm1 hm1 k

private lemma cubeUnitVertex_sum_sq (α : Fin 3) :
    ∑ i : Fin 8, (cubeUnitVertex i α) ^ 2 = 8 / 3 := by
  simp_rw [cubeUnitVertex_coord_sq]
  norm_num

private lemma cubeUnitVertex_sum_pow_four (α : Fin 3) :
    ∑ i : Fin 8, (cubeUnitVertex i α) ^ 4 = 8 / 9 := by
  have h4 (i : Fin 8) : (cubeUnitVertex i α) ^ 4 = (1 / 3 : ℝ) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, cubeUnitVertex_coord_sq]
  simp_rw [h4]
  norm_num

private lemma cubeUnitVertex_sum_sq_mul_sq (α β : Fin 3) :
    ∑ i : Fin 8, (cubeUnitVertex i α) ^ 2 * (cubeUnitVertex i β) ^ 2 = 8 / 9 := by
  simp_rw [cubeUnitVertex_coord_sq]
  norm_num

private def goldTwelveFlipPerm : Fin 3 → Equiv.Perm (Fin 12) :=
  ![permOfInvol ![0, 1, 2, 3, 6, 7, 4, 5, 10, 11, 8, 9] (fun i ↦ by fin_cases i <;> rfl),
    permOfInvol ![2, 3, 0, 1, 4, 5, 6, 7, 9, 8, 11, 10] (fun i ↦ by fin_cases i <;> rfl),
    permOfInvol ![1, 0, 3, 2, 5, 4, 7, 6, 8, 9, 10, 11] (fun i ↦ by fin_cases i <;> rfl)]

private lemma icosahedronUnitVertex_flip0 (i : Fin 12) (β : Fin 3) :
    icosahedronUnitVertex (goldTwelveFlipPerm 0 i) β =
      if β = 0 then -icosahedronUnitVertex i β else icosahedronUnitVertex i β := by
  fin_cases i
  · exact flip_smul_vec3_zero neg_zero.symm rfl rfl β
  · exact flip_smul_vec3_zero neg_zero.symm rfl rfl β
  · exact flip_smul_vec3_zero neg_zero.symm rfl rfl β
  · exact flip_smul_vec3_zero neg_zero.symm rfl rfl β
  · exact flip_smul_vec3_zero rfl rfl rfl β
  · exact flip_smul_vec3_zero rfl rfl rfl β
  · exact flip_smul_vec3_zero (neg_neg _).symm rfl rfl β
  · exact flip_smul_vec3_zero (neg_neg _).symm rfl rfl β
  · exact flip_smul_vec3_zero rfl rfl rfl β
  · exact flip_smul_vec3_zero rfl rfl rfl β
  · exact flip_smul_vec3_zero (neg_neg 1).symm rfl rfl β
  · exact flip_smul_vec3_zero (neg_neg 1).symm rfl rfl β

private lemma icosahedronUnitVertex_flip1 (i : Fin 12) (β : Fin 3) :
    icosahedronUnitVertex (goldTwelveFlipPerm 1 i) β =
      if β = 1 then -icosahedronUnitVertex i β else icosahedronUnitVertex i β := by
  fin_cases i
  · exact flip_smul_vec3_one rfl rfl rfl β
  · exact flip_smul_vec3_one rfl rfl rfl β
  · exact flip_smul_vec3_one rfl (neg_neg 1).symm rfl β
  · exact flip_smul_vec3_one rfl (neg_neg 1).symm rfl β
  · exact flip_smul_vec3_one rfl neg_zero.symm rfl β
  · exact flip_smul_vec3_one rfl neg_zero.symm rfl β
  · exact flip_smul_vec3_one rfl neg_zero.symm rfl β
  · exact flip_smul_vec3_one rfl neg_zero.symm rfl β
  · exact flip_smul_vec3_one rfl rfl rfl β
  · exact flip_smul_vec3_one rfl (neg_neg _).symm rfl β
  · exact flip_smul_vec3_one rfl rfl rfl β
  · exact flip_smul_vec3_one rfl (neg_neg _).symm rfl β

private lemma icosahedronUnitVertex_flip2 (i : Fin 12) (β : Fin 3) :
    icosahedronUnitVertex (goldTwelveFlipPerm 2 i) β =
      if β = 2 then -icosahedronUnitVertex i β else icosahedronUnitVertex i β := by
  fin_cases i
  · exact flip_smul_vec3_two rfl rfl rfl β
  · exact flip_smul_vec3_two rfl rfl (neg_neg _).symm β
  · exact flip_smul_vec3_two rfl rfl rfl β
  · exact flip_smul_vec3_two rfl rfl (neg_neg _).symm β
  · exact flip_smul_vec3_two rfl rfl rfl β
  · exact flip_smul_vec3_two rfl rfl (neg_neg 1).symm β
  · exact flip_smul_vec3_two rfl rfl rfl β
  · exact flip_smul_vec3_two rfl rfl (neg_neg 1).symm β
  · exact flip_smul_vec3_two rfl rfl neg_zero.symm β
  · exact flip_smul_vec3_two rfl rfl neg_zero.symm β
  · exact flip_smul_vec3_two rfl rfl neg_zero.symm β
  · exact flip_smul_vec3_two rfl rfl neg_zero.symm β

private lemma icosahedronUnitVertex_flip (α : Fin 3) (i : Fin 12) (β : Fin 3) :
    icosahedronUnitVertex (goldTwelveFlipPerm α i) β =
      if β = α then -icosahedronUnitVertex i β else icosahedronUnitVertex i β := by
  fin_cases α
  · exact icosahedronUnitVertex_flip0 i β
  · exact icosahedronUnitVertex_flip1 i β
  · exact icosahedronUnitVertex_flip2 i β

private lemma dodecahedronGoldenUnitVertex_flip0 (i : Fin 12) (β : Fin 3) :
    dodecahedronGoldenUnitVertex (goldTwelveFlipPerm 0 i) β =
      if β = 0 then -dodecahedronGoldenUnitVertex i β else dodecahedronGoldenUnitVertex i β := by
  fin_cases i
  · exact flip_smul_vec3_zero neg_zero.symm rfl rfl β
  · exact flip_smul_vec3_zero neg_zero.symm rfl rfl β
  · exact flip_smul_vec3_zero neg_zero.symm rfl rfl β
  · exact flip_smul_vec3_zero neg_zero.symm rfl rfl β
  · exact flip_smul_vec3_zero rfl rfl rfl β
  · exact flip_smul_vec3_zero rfl rfl rfl β
  · exact flip_smul_vec3_zero (neg_neg _).symm rfl rfl β
  · exact flip_smul_vec3_zero (neg_neg _).symm rfl rfl β
  · exact flip_smul_vec3_zero rfl rfl rfl β
  · exact flip_smul_vec3_zero rfl rfl rfl β
  · exact flip_smul_vec3_zero (neg_neg _).symm rfl rfl β
  · exact flip_smul_vec3_zero (neg_neg _).symm rfl rfl β

private lemma dodecahedronGoldenUnitVertex_flip1 (i : Fin 12) (β : Fin 3) :
    dodecahedronGoldenUnitVertex (goldTwelveFlipPerm 1 i) β =
      if β = 1 then -dodecahedronGoldenUnitVertex i β else dodecahedronGoldenUnitVertex i β := by
  fin_cases i
  · exact flip_smul_vec3_one rfl rfl rfl β
  · exact flip_smul_vec3_one rfl rfl rfl β
  · exact flip_smul_vec3_one rfl (neg_neg _).symm rfl β
  · exact flip_smul_vec3_one rfl (neg_neg _).symm rfl β
  · exact flip_smul_vec3_one rfl neg_zero.symm rfl β
  · exact flip_smul_vec3_one rfl neg_zero.symm rfl β
  · exact flip_smul_vec3_one rfl neg_zero.symm rfl β
  · exact flip_smul_vec3_one rfl neg_zero.symm rfl β
  · exact flip_smul_vec3_one rfl rfl rfl β
  · exact flip_smul_vec3_one rfl (neg_neg _).symm rfl β
  · exact flip_smul_vec3_one rfl rfl rfl β
  · exact flip_smul_vec3_one rfl (neg_neg _).symm rfl β

private lemma dodecahedronGoldenUnitVertex_flip2 (i : Fin 12) (β : Fin 3) :
    dodecahedronGoldenUnitVertex (goldTwelveFlipPerm 2 i) β =
      if β = 2 then -dodecahedronGoldenUnitVertex i β else dodecahedronGoldenUnitVertex i β := by
  fin_cases i
  · exact flip_smul_vec3_two rfl rfl rfl β
  · exact flip_smul_vec3_two rfl rfl (neg_neg _).symm β
  · exact flip_smul_vec3_two rfl rfl rfl β
  · exact flip_smul_vec3_two rfl rfl (neg_neg _).symm β
  · exact flip_smul_vec3_two rfl rfl rfl β
  · exact flip_smul_vec3_two rfl rfl (neg_neg _).symm β
  · exact flip_smul_vec3_two rfl rfl rfl β
  · exact flip_smul_vec3_two rfl rfl (neg_neg _).symm β
  · exact flip_smul_vec3_two rfl rfl neg_zero.symm β
  · exact flip_smul_vec3_two rfl rfl neg_zero.symm β
  · exact flip_smul_vec3_two rfl rfl neg_zero.symm β
  · exact flip_smul_vec3_two rfl rfl neg_zero.symm β

private lemma dodecahedronGoldenUnitVertex_flip (α : Fin 3) (i : Fin 12) (β : Fin 3) :
    dodecahedronGoldenUnitVertex (goldTwelveFlipPerm α i) β =
      if β = α then -dodecahedronGoldenUnitVertex i β else dodecahedronGoldenUnitVertex i β := by
  fin_cases α
  · exact dodecahedronGoldenUnitVertex_flip0 i β
  · exact dodecahedronGoldenUnitVertex_flip1 i β
  · exact dodecahedronGoldenUnitVertex_flip2 i β

private lemma smul_vec3_zero (c x y z : ℝ) : (c • vec3 x y z) 0 = c * x := by
  rw [PiLp.smul_apply, smul_eq_mul, vec3_apply_zero]

private lemma smul_vec3_one (c x y z : ℝ) : (c • vec3 x y z) 1 = c * y := by
  rw [PiLp.smul_apply, smul_eq_mul, vec3_apply_one]

private lemma smul_vec3_two (c x y z : ℝ) : (c • vec3 x y z) 2 = c * z := by
  rw [PiLp.smul_apply, smul_eq_mul, vec3_apply_two]

private lemma ico_sum_eval (f : ℝ → ℝ → ℝ → ℝ) :
    ∑ i : Fin 12,
        f (icosahedronUnitVertex i 0) (icosahedronUnitVertex i 1) (icosahedronUnitVertex i 2) =
      let c := (Real.sqrt (Real.goldenRatio + 2))⁻¹
      let φ := Real.goldenRatio
      f (c * 0) (c * 1) (c * φ) + (f (c * 0) (c * 1) (c * (-φ)) +
      (f (c * 0) (c * (-1)) (c * φ) + (f (c * 0) (c * (-1)) (c * (-φ)) +
      (f (c * φ) (c * 0) (c * 1) + (f (c * φ) (c * 0) (c * (-1)) +
      (f (c * (-φ)) (c * 0) (c * 1) + (f (c * (-φ)) (c * 0) (c * (-1)) +
      (f (c * 1) (c * φ) (c * 0) + (f (c * 1) (c * (-φ)) (c * 0) +
      (f (c * (-1)) (c * φ) (c * 0) + (f (c * (-1)) (c * (-φ)) (c * 0) + 0))))))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, icosahedronUnitVertex,
    Matrix.cons_val_zero, Matrix.cons_val_succ, smul_vec3_zero, smul_vec3_one, smul_vec3_two]

private lemma icosahedronUnitVertex_sum_sq (α : Fin 3) :
    ∑ i : Fin 12, (icosahedronUnitVertex i α) ^ 2 = 4 := by
  have hφ_pos : 0 < Real.goldenRatio + 2 := by linarith [Real.goldenRatio_pos]
  have hsq : (Real.sqrt (Real.goldenRatio + 2)) ^ 2 = Real.goldenRatio + 2 :=
    Real.sq_sqrt hφ_pos.le
  have hne : Real.goldenRatio + 2 ≠ 0 := hφ_pos.ne'
  have hφ_sq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have hval :
      ((Real.sqrt (Real.goldenRatio + 2))⁻¹) ^ 2 * (4 + 4 * Real.goldenRatio ^ 2) = 4 := by
    rw [inv_pow, hsq]
    generalize Real.goldenRatio = φ at hne hφ_sq ⊢
    field_simp [hne]
    linear_combination hφ_sq
  rcases (show α = 0 ∨ α = 1 ∨ α = 2 from by fin_cases α <;> simp) with rfl | rfl | rfl
  · rw [ico_sum_eval (fun x _ _ ↦ x ^ 2), ← hval]; dsimp only; ring
  · rw [ico_sum_eval (fun _ y _ ↦ y ^ 2), ← hval]; dsimp only; ring
  · rw [ico_sum_eval (fun _ _ z ↦ z ^ 2), ← hval]; dsimp only; ring

private lemma icosahedronUnitVertex_sum_pow_four (α : Fin 3) :
    ∑ i : Fin 12, (icosahedronUnitVertex i α) ^ 4 = 12 / 5 := by
  have hφ_pos : 0 < Real.goldenRatio + 2 := by linarith [Real.goldenRatio_pos]
  have hsq : (Real.sqrt (Real.goldenRatio + 2)) ^ 2 = Real.goldenRatio + 2 :=
    Real.sq_sqrt hφ_pos.le
  have hsq4 : (Real.sqrt (Real.goldenRatio + 2)) ^ 4 = (Real.goldenRatio + 2) ^ 2 := by
    rw [show (Real.sqrt (Real.goldenRatio + 2)) ^ 4 =
      ((Real.sqrt (Real.goldenRatio + 2)) ^ 2) ^ 2 by ring, hsq]
  have hne : Real.goldenRatio + 2 ≠ 0 := hφ_pos.ne'
  have hφ_sq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have hφ_four : Real.goldenRatio ^ 4 = 3 * Real.goldenRatio + 2 := goldenRatio_pow_four
  have hval :
      ((Real.sqrt (Real.goldenRatio + 2))⁻¹) ^ 4 * (4 + 4 * Real.goldenRatio ^ 4) = 12 / 5 := by
    rw [inv_pow, hsq4]
    generalize Real.goldenRatio = φ at hne hφ_sq hφ_four ⊢
    field_simp [hne]
    linear_combination 20 * hφ_four - 12 * hφ_sq
  rcases (show α = 0 ∨ α = 1 ∨ α = 2 from by fin_cases α <;> simp) with rfl | rfl | rfl
  · rw [ico_sum_eval (fun x _ _ ↦ x ^ 4), ← hval]; dsimp only; ring
  · rw [ico_sum_eval (fun _ y _ ↦ y ^ 4), ← hval]; dsimp only; ring
  · rw [ico_sum_eval (fun _ _ z ↦ z ^ 4), ← hval]; dsimp only; ring

private lemma icosahedronUnitVertex_sum_sq_mul_sq {α β : Fin 3} (hαβ : α ≠ β) :
    ∑ i : Fin 12, (icosahedronUnitVertex i α) ^ 2 * (icosahedronUnitVertex i β) ^ 2 = 4 / 5 := by
  have hφ_pos : 0 < Real.goldenRatio + 2 := by linarith [Real.goldenRatio_pos]
  have hsq : (Real.sqrt (Real.goldenRatio + 2)) ^ 2 = Real.goldenRatio + 2 :=
    Real.sq_sqrt hφ_pos.le
  have hsq4 : (Real.sqrt (Real.goldenRatio + 2)) ^ 4 = (Real.goldenRatio + 2) ^ 2 := by
    rw [show (Real.sqrt (Real.goldenRatio + 2)) ^ 4 =
      ((Real.sqrt (Real.goldenRatio + 2)) ^ 2) ^ 2 by ring, hsq]
  have hne : Real.goldenRatio + 2 ≠ 0 := hφ_pos.ne'
  have hφ_sq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have hval :
      ((Real.sqrt (Real.goldenRatio + 2))⁻¹) ^ 4 * (4 * Real.goldenRatio ^ 2) = 4 / 5 := by
    rw [inv_pow, hsq4]
    generalize Real.goldenRatio = φ at hne hφ_sq ⊢
    field_simp [hne]
    linear_combination 4 * hφ_sq
  rcases (show α = 0 ∨ α = 1 ∨ α = 2 from by fin_cases α <;> simp) with rfl | rfl | rfl <;>
    rcases (show β = 0 ∨ β = 1 ∨ β = 2 from by fin_cases β <;> simp) with rfl | rfl | rfl
  · exact absurd rfl hαβ
  · rw [ico_sum_eval (fun x y _ ↦ x ^ 2 * y ^ 2), ← hval]; dsimp only; ring
  · rw [ico_sum_eval (fun x _ z ↦ x ^ 2 * z ^ 2), ← hval]; dsimp only; ring
  · rw [ico_sum_eval (fun x y _ ↦ y ^ 2 * x ^ 2), ← hval]; dsimp only; ring
  · exact absurd rfl hαβ
  · rw [ico_sum_eval (fun _ y z ↦ y ^ 2 * z ^ 2), ← hval]; dsimp only; ring
  · rw [ico_sum_eval (fun x _ z ↦ z ^ 2 * x ^ 2), ← hval]; dsimp only; ring
  · rw [ico_sum_eval (fun _ y z ↦ z ^ 2 * y ^ 2), ← hval]; dsimp only; ring
  · exact absurd rfl hαβ

private lemma isWeightedSphericalDesign_icosahedronUnit :
    IsWeightedSphericalDesign 1 5 (fun _ : Fin 12 ↦ (1 : ℝ)) icosahedronUnitVertex := by
  refine isWeightedSphericalDesign_five_of_symmetric_moments (by omega) norm_icosahedronUnitVertex
    (fun α ↦ ⟨goldTwelveFlipPerm α, icosahedronUnitVertex_flip α⟩)
    (fun α ↦ by rw [icosahedronUnitVertex_sum_sq]; norm_num)
    (fun α ↦ by rw [icosahedronUnitVertex_sum_pow_four]; norm_num)
    (fun α β hαβ ↦ by rw [icosahedronUnitVertex_sum_sq_mul_sq hαβ]; norm_num)

private lemma gold_sum_eval (f : ℝ → ℝ → ℝ → ℝ) :
    ∑ i : Fin 12,
        f (dodecahedronGoldenUnitVertex i 0) (dodecahedronGoldenUnitVertex i 1)
          (dodecahedronGoldenUnitVertex i 2) =
      let c := (Real.sqrt 3)⁻¹
      let φ := Real.goldenRatio
      let ψ := Real.goldenRatio⁻¹
      f (c * 0) (c * ψ) (c * φ) + (f (c * 0) (c * ψ) (c * (-φ)) +
      (f (c * 0) (c * (-ψ)) (c * φ) + (f (c * 0) (c * (-ψ)) (c * (-φ)) +
      (f (c * φ) (c * 0) (c * ψ) + (f (c * φ) (c * 0) (c * (-ψ)) +
      (f (c * (-φ)) (c * 0) (c * ψ) + (f (c * (-φ)) (c * 0) (c * (-ψ)) +
      (f (c * ψ) (c * φ) (c * 0) + (f (c * ψ) (c * (-φ)) (c * 0) +
      (f (c * (-ψ)) (c * φ) (c * 0) + (f (c * (-ψ)) (c * (-φ)) (c * 0) + 0))))))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, dodecahedronGoldenUnitVertex,
    Matrix.cons_val_zero, Matrix.cons_val_succ, smul_vec3_zero, smul_vec3_one, smul_vec3_two]

private lemma dodecahedronGoldenUnitVertex_sum_sq (α : Fin 3) :
    ∑ i : Fin 12, (dodecahedronGoldenUnitVertex i α) ^ 2 = 4 := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hval : ((Real.sqrt 3)⁻¹) ^ 2 * 4 *
      ((Real.goldenRatio⁻¹) ^ 2 + Real.goldenRatio ^ 2) = 4 := by
    rw [inv_pow, h3, goldenRatio_inv_sq_add_sq]; norm_num
  rcases (show α = 0 ∨ α = 1 ∨ α = 2 from by fin_cases α <;> simp) with rfl | rfl | rfl
  · rw [gold_sum_eval (fun x _ _ ↦ x ^ 2), ← hval]; dsimp only; ring
  · rw [gold_sum_eval (fun _ y _ ↦ y ^ 2), ← hval]; dsimp only; ring
  · rw [gold_sum_eval (fun _ _ z ↦ z ^ 2), ← hval]; dsimp only; ring

private lemma dodecahedronGoldenUnitVertex_sum_pow_four (α : Fin 3) :
    ∑ i : Fin 12, (dodecahedronGoldenUnitVertex i α) ^ 4 = 28 / 9 := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3_4 : (Real.sqrt 3) ^ 4 = 9 := by
    rw [show (Real.sqrt 3) ^ 4 = ((Real.sqrt 3) ^ 2) ^ 2 by ring, h3]; norm_num
  have hval : ((Real.sqrt 3)⁻¹) ^ 4 * 4 *
      ((Real.goldenRatio⁻¹) ^ 4 + Real.goldenRatio ^ 4) = 28 / 9 := by
    rw [inv_pow, h3_4, goldenRatio_inv_pow_four_add_pow_four]; norm_num
  rcases (show α = 0 ∨ α = 1 ∨ α = 2 from by fin_cases α <;> simp) with rfl | rfl | rfl
  · rw [gold_sum_eval (fun x _ _ ↦ x ^ 4), ← hval]; dsimp only; ring
  · rw [gold_sum_eval (fun _ y _ ↦ y ^ 4), ← hval]; dsimp only; ring
  · rw [gold_sum_eval (fun _ _ z ↦ z ^ 4), ← hval]; dsimp only; ring

private lemma dodecahedronGoldenUnitVertex_sum_sq_mul_sq {α β : Fin 3} (hαβ : α ≠ β) :
    ∑ i : Fin 12, (dodecahedronGoldenUnitVertex i α) ^ 2 *
      (dodecahedronGoldenUnitVertex i β) ^ 2 = 4 / 9 := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3_4 : (Real.sqrt 3) ^ 4 = 9 := by
    rw [show (Real.sqrt 3) ^ 4 = ((Real.sqrt 3) ^ 2) ^ 2 by ring, h3]; norm_num
  have hval : ((Real.sqrt 3)⁻¹) ^ 4 * 4 *
      (Real.goldenRatio⁻¹ * Real.goldenRatio) ^ 2 = 4 / 9 := by
    rw [inv_pow, h3_4, inv_mul_cancel₀ Real.goldenRatio_ne_zero]; norm_num
  rcases (show α = 0 ∨ α = 1 ∨ α = 2 from by fin_cases α <;> simp) with rfl | rfl | rfl <;>
    rcases (show β = 0 ∨ β = 1 ∨ β = 2 from by fin_cases β <;> simp) with rfl | rfl | rfl
  · exact absurd rfl hαβ
  · rw [gold_sum_eval (fun x y _ ↦ x ^ 2 * y ^ 2), ← hval]; dsimp only; ring
  · rw [gold_sum_eval (fun x _ z ↦ x ^ 2 * z ^ 2), ← hval]; dsimp only; ring
  · rw [gold_sum_eval (fun x y _ ↦ y ^ 2 * x ^ 2), ← hval]; dsimp only; ring
  · exact absurd rfl hαβ
  · rw [gold_sum_eval (fun _ y z ↦ y ^ 2 * z ^ 2), ← hval]; dsimp only; ring
  · rw [gold_sum_eval (fun x _ z ↦ z ^ 2 * x ^ 2), ← hval]; dsimp only; ring
  · rw [gold_sum_eval (fun _ y z ↦ z ^ 2 * y ^ 2), ← hval]; dsimp only; ring
  · exact absurd rfl hαβ

private lemma isWeightedSphericalDesign_dodecahedronUnit :
    IsWeightedSphericalDesign 1 5 (fun _ : Fin 20 ↦ (1 : ℝ)) dodecahedronUnitVertex := by
  have hsum20 (f : Fin 20 → ℝ) :
      ∑ i : Fin 20, f i =
        (∑ i : Fin 8, f (Fin.castAdd 12 i)) + ∑ i : Fin 12, f (Fin.natAdd 8 i) :=
    Fin.sum_univ_add (a := 8) (b := 12) f
  refine isWeightedSphericalDesign_five_of_symmetric_moments (by omega) norm_dodecahedronUnitVertex
    (fun α ↦ ?_) (fun α ↦ ?_) (fun α ↦ ?_) (fun α β hαβ ↦ ?_)
  · refine ⟨(finSumFinEquiv (m := 8) (n := 12)).symm.trans
      ((Equiv.sumCongr (cubeFlipPerm α) (goldTwelveFlipPerm α)).trans
        (finSumFinEquiv (m := 8) (n := 12))), fun i β ↦ ?_⟩
    refine Fin.addCases (m := 8) (n := 12) (fun j ↦ ?_) (fun j ↦ ?_) i
    · have hidx :
          ((finSumFinEquiv (m := 8) (n := 12)).symm.trans
            ((Equiv.sumCongr (cubeFlipPerm α) (goldTwelveFlipPerm α)).trans
              (finSumFinEquiv (m := 8) (n := 12))))
            (Fin.castAdd 12 j) = Fin.castAdd 12 (cubeFlipPerm α j) := by
        simp only [Equiv.trans_apply, Equiv.sumCongr_apply, finSumFinEquiv_symm_apply_castAdd,
          Sum.map_inl, finSumFinEquiv_apply_left]
      simp only [hidx, dodecahedronUnitVertex, Fin.append_left]
      exact cubeUnitVertex_flip α j β
    · have hidx :
          ((finSumFinEquiv (m := 8) (n := 12)).symm.trans
            ((Equiv.sumCongr (cubeFlipPerm α) (goldTwelveFlipPerm α)).trans
              (finSumFinEquiv (m := 8) (n := 12))))
            (Fin.natAdd 8 j) = Fin.natAdd 8 (goldTwelveFlipPerm α j) := by
        simp only [Equiv.trans_apply, Equiv.sumCongr_apply, finSumFinEquiv_symm_apply_natAdd,
          Sum.map_inr, finSumFinEquiv_apply_right]
      simp only [hidx, dodecahedronUnitVertex, Fin.append_right]
      exact dodecahedronGoldenUnitVertex_flip α j β
  · rw [hsum20]
    simp only [dodecahedronUnitVertex, Fin.append_left, Fin.append_right, cubeUnitVertex_sum_sq,
      dodecahedronGoldenUnitVertex_sum_sq]
    norm_num
  · rw [hsum20]
    simp only [dodecahedronUnitVertex, Fin.append_left, Fin.append_right,
      cubeUnitVertex_sum_pow_four, dodecahedronGoldenUnitVertex_sum_pow_four]
    norm_num
  · rw [hsum20]
    simp only [dodecahedronUnitVertex, Fin.append_left, Fin.append_right,
      cubeUnitVertex_sum_sq_mul_sq, dodecahedronGoldenUnitVertex_sum_sq_mul_sq hαβ]
    norm_num

private lemma isWeightedSphericalDesign_cubeUnit :
    IsWeightedSphericalDesign 1 3 (fun _ : Fin 8 ↦ (1 : ℝ)) cubeUnitVertex :=
  isWeightedSphericalDesign_three_of_symmetric_moments (by omega)
    norm_cubeUnitVertex (fun α ↦ ⟨cubeFlipPerm α, cubeUnitVertex_flip α⟩)
    (fun α ↦ by rw [cubeUnitVertex_sum_sq]; norm_num)

private def tetraSignTable : Fin 4 → ℤ × ℤ × ℤ :=
  ![(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]

private lemma tetrahedronUnitVertex_eq_sign (i : Fin 4) :
    tetrahedronUnitVertex i = ((Real.sqrt 3)⁻¹) •
      vec3 ((tetraSignTable i).1 : ℝ) ((tetraSignTable i).2.1 : ℝ)
        ((tetraSignTable i).2.2 : ℝ) := by
  fin_cases i
  · simp [tetrahedronUnitVertex, tetraSignTable]
  · simp [tetrahedronUnitVertex, tetraSignTable]
  · simp [tetrahedronUnitVertex, tetraSignTable]
  · simp [tetrahedronUnitVertex, tetraSignTable]

private lemma tetrahedronUnitVertex_inner {i j : Fin 4} (hij : i ≠ j) :
    ⟪tetrahedronUnitVertex i, tetrahedronUnitVertex j⟫ = -1 / 3 := by
  have hdot : ∀ a b : Fin 4, a ≠ b →
      (tetraSignTable a).1 * (tetraSignTable b).1 +
        (tetraSignTable a).2.1 * (tetraSignTable b).2.1 +
        (tetraSignTable a).2.2 * (tetraSignTable b).2.2 = (-1 : ℤ) := by
    decide
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3_inv : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = 1 / 3 := by
    rw [← sq, inv_pow, h3]; norm_num
  have hdotR :
      ((tetraSignTable i).1 : ℝ) * (tetraSignTable j).1 +
        ((tetraSignTable i).2.1 : ℝ) * (tetraSignTable j).2.1 +
        ((tetraSignTable i).2.2 : ℝ) * (tetraSignTable j).2.2 = -1 := by
    exact_mod_cast hdot i j hij
  rw [tetrahedronUnitVertex_eq_sign i, tetrahedronUnitVertex_eq_sign j,
    inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, inner_vec3, hdotR,
    ← mul_assoc, h3_inv]
  norm_num

private lemma platonicVertices_tetrahedron_eq (i : Fin 4) :
    platonicVertices .tetrahedron 1 i = tetrahedronUnitVertex i := by
  rw [platonicVertices_tetrahedron_one i]
  dsimp only [tetrahedronUnitVertex, vec3]
  fin_cases i <;> rfl

private lemma platonicVertices_cube_eq (i : Fin 8) :
    platonicVertices .cube 1 i = cubeUnitVertex i := by
  rw [platonicVertices_cube_one i]
  dsimp only [cubeUnitVertex, vec3]
  fin_cases i <;> rfl

private lemma platonicVertices_icosahedron_eq (i : Fin 12) :
    platonicVertices .icosahedron 1 i = icosahedronUnitVertex i := by
  rw [platonicVertices_icosahedron_one i]
  dsimp only [icosahedronUnitVertex, vec3]
  fin_cases i <;> rfl

private lemma platonicVertices_dodecahedron_eq (i : Fin 20) :
    platonicVertices .dodecahedron 1 i = dodecahedronUnitVertex i := by
  refine Fin.addCases (m := 8) (n := 12) (fun j ↦ ?_) (fun j ↦ ?_) i
  · rw [platonicVertices_dodecahedron_one_castAdd j, dodecahedronUnitVertex, Fin.append_left]
    exact platonicVertices_cube_eq j
  · rw [platonicVertices_dodecahedron_one_natAdd j, dodecahedronUnitVertex, Fin.append_right]
    dsimp only [dodecahedronGoldenUnitVertex, vec3]
    fin_cases j <;> rfl

/-- **Platonic solid spherical design theorem**:
for every Platonic solid $P$ and every $R > 0$, the equal-weight vertex set `platonicVertices P R`
on $S_R(\mathbb{R}^3)$ is a weighted spherical $P.\mathrm{designStrength}$-design (strength $2$ for
the tetrahedron, $3$ for the cube and octahedron, and $5$ for the dodecahedron and icosahedron). -/
theorem isWeightedSphericalDesign_platonic (P : PlatonicSolid) {R : ℝ} (hR : 0 < R) :
    IsWeightedSphericalDesign R P.designStrength
      (fun _ : Fin P.numVertices ↦ (1 : ℝ)) (platonicVertices P R) := by
  cases P
  · have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
    refine isWeightedSphericalDesign_of_simplexInner (by omega) hdim hR
      (norm_platonicVertices .tetrahedron hR) fun i j hij ↦ ?_
    rw [platonicVertices_smul .tetrahedron R i, platonicVertices_smul .tetrahedron R j,
      platonicVertices_tetrahedron_eq i, platonicVertices_tetrahedron_eq j,
      inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      tetrahedronUnitVertex_inner hij]
    ring
  · have hfun : platonicVertices .cube R = fun i ↦ R • cubeUnitVertex i :=
      funext fun i ↦ (platonicVertices_smul .cube R i).trans
        (congrArg (R • ·) (platonicVertices_cube_eq i))
    rw [hfun]
    exact isWeightedSphericalDesign_smul_radius isWeightedSphericalDesign_cubeUnit hR
  · rw [platonicVertices_octahedron R]
    exact isWeightedSphericalDesign_crossPolytope (by omega : 1 ≤ 3)
      (EuclideanSpace.basisFun (Fin 3) ℝ) hR
  · have hfun : platonicVertices .dodecahedron R = fun i ↦ R • dodecahedronUnitVertex i :=
      funext fun i ↦ (platonicVertices_smul .dodecahedron R i).trans
        (congrArg (R • ·) (platonicVertices_dodecahedron_eq i))
    rw [hfun]
    exact isWeightedSphericalDesign_smul_radius isWeightedSphericalDesign_dodecahedronUnit hR
  · have hfun : platonicVertices .icosahedron R = fun i ↦ R • icosahedronUnitVertex i :=
      funext fun i ↦ (platonicVertices_smul .icosahedron R i).trans
        (congrArg (R • ·) (platonicVertices_icosahedron_eq i))
    rw [hfun]
    exact isWeightedSphericalDesign_smul_radius isWeightedSphericalDesign_icosahedronUnit hR

end PlatonicSolids

end Papers.arxiv_2610_04136
