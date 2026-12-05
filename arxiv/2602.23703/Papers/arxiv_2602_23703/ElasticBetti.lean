module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengyu Wu, Jun Liu, Wei Wang, "A Boundary
   Integral-based Neural Operator for Mesh Deformation", arXiv:2602.23703,
   https://arxiv.org/abs/2602.23703. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhengyu Wu, Jun Liu, and Wei Wang,
"A Boundary Integral-based Neural Operator for Mesh Deformation", arXiv:2602.23703 (v1),
https://arxiv.org/abs/2602.23703. Original paper copyright (c) 2026 Zhengyu Wu, Jun Liu,
and Wei Wang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2602_23703/README.md.
-/

public import Papers.arxiv_2602_23703.LinearElasticity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Plane-Strain Equilibrium Operator, Navier–Cauchy, Rigid Motions, and Betti Identities

Plane-strain elastic equilibrium operator $L^T c(E, \nu) L u$, isotropic Cauchy stress and boundary
traction, Navier–Cauchy equivalence, affine and infinitesimal rigid-body displacements, and the
First and Second (reciprocal) Betti identities from Sections 2, 3, and 6 of Zhengyu Wu, Jun Liu,
and Wei Wang, *"A Boundary Integral-based Neural Operator for Mesh Deformation"*
(`arXiv:2602.23703v1`).

## Main declarations

* `Papers.arxiv_2602_23703.planeStrainVoigtStress`,
  `Papers.arxiv_2602_23703.planeStrainElasticOp`, `Papers.arxiv_2602_23703.realCauchyStress`,
  `Papers.arxiv_2602_23703.realStressVecMul`, `Papers.arxiv_2602_23703.realBoundaryTraction`,
  `Papers.arxiv_2602_23703.realCauchyStress_shearModulus_eq_voigtStress`,
  `Papers.arxiv_2602_23703.planeStrainElasticOp_eq_navierCauchy`.
* `Papers.arxiv_2602_23703.planarAffineDisplacement`,
  `Papers.arxiv_2602_23703.infinitesimalRotationField`,
  `Papers.arxiv_2602_23703.planeStrainElasticOp_planarAffineDisplacement`,
  `Papers.arxiv_2602_23703.realBoundaryTraction_planarAffineDisplacement_of_transpose_eq_neg`.
* `Papers.arxiv_2602_23703.realBettiCurrent`,
  `Papers.arxiv_2602_23703.planarRealVecDiv_stressVecMul_eq_firstBetti`,
  `Papers.arxiv_2602_23703.planarRealVecDiv_realBettiCurrent_eq_secondBetti`.

## Source correspondence

* Section 2 (Eq. (1)), Section 3 (line 141, $t = \sigma n$), and Section 6 (Eq. (14)) of
  `arXiv:2602.23703v1`: `planeStrainElasticOp`, `realCauchyStress`, `realBoundaryTraction`,
  `planarAffineDisplacement`, `planarRealVecDiv_stressVecMul_eq_firstBetti`,
  `planarRealVecDiv_realBettiCurrent_eq_secondBetti`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_23703

open Bornology Filter Matrix Metric Set
open scoped ContDiff RealInnerProductSpace Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Section 1: Plane-Strain Elastic Operator $L^T c L u$, Stress, and Navier–Cauchy -/

/-- Plane-strain Voigt stress vector $s(x) = c(E, \nu) \, L u(x) \in \mathbb{R}^3$. -/
def planeStrainVoigtStress (E ν : ℝ) (u : ℝ² → ℝ²) (x : ℝ²) : Fin 3 → ℝ :=
  (planeStrainConstitutiveMatrix E ν).mulVec (planeStrainVoigtOp u x)
/-- Unfolds `planeStrainVoigtStress`. -/
theorem planeStrainVoigtStress_def (E ν : ℝ) (u : ℝ² → ℝ²) (x : ℝ²) :
    planeStrainVoigtStress E ν u x =
      (planeStrainConstitutiveMatrix E ν).mulVec (planeStrainVoigtOp u x) := by rfl
@[simp, grind =] theorem planeStrainVoigtStress_zero (E ν : ℝ) (x : ℝ²) :
    planeStrainVoigtStress E ν 0 x = 0 := by simp [planeStrainVoigtStress]
@[simp, grind =] theorem planeStrainVoigtStress_smul (E ν c : ℝ) (u : ℝ² → ℝ²) (x : ℝ²) :
    planeStrainVoigtStress E ν (c • u) x = c • planeStrainVoigtStress E ν u x := by
  simp [planeStrainVoigtStress, Matrix.mulVec_smul]

/-- Plane-strain linear elastic differential operator $(L^T c(E, \nu) L u)(x)$ in `ℝ²`. -/
def planeStrainElasticOp (E ν : ℝ) (u : ℝ² → ℝ²) (x : ℝ²) : ℝ² :=
  planeStressVoigtDivOp (planeStrainVoigtStress E ν u) x
/-- Unfolds `planeStrainElasticOp`. -/
theorem planeStrainElasticOp_def (E ν : ℝ) (u : ℝ² → ℝ²) (x : ℝ²) :
    planeStrainElasticOp E ν u x = planeStressVoigtDivOp (planeStrainVoigtStress E ν u) x := by rfl
@[simp, grind =] theorem planeStrainElasticOp_zero (E ν : ℝ) (x : ℝ²) :
    planeStrainElasticOp E ν 0 x = 0 := by
  have h0 : planeStrainVoigtStress E ν 0 = 0 := by ext; simp
  rw [planeStrainElasticOp_def, h0, planeStressVoigtDivOp_zero]
@[simp, grind =] theorem planeStrainElasticOp_smul (E ν c : ℝ) (u : ℝ² → ℝ²) (x : ℝ²) :
    planeStrainElasticOp E ν (c • u) x = c • planeStrainElasticOp E ν u x := by
  have hs : planeStrainVoigtStress E ν (c • u) = c • planeStrainVoigtStress E ν u := by ext; simp
  rw [planeStrainElasticOp_def, hs, planeStressVoigtDivOp_smul, ← planeStrainElasticOp_def]
@[simp] theorem planeStrainElasticOp_neg (E ν : ℝ) (u : ℝ² → ℝ²) (x : ℝ²) :
    planeStrainElasticOp E ν (-u) x = -planeStrainElasticOp E ν u x := by
  simpa using planeStrainElasticOp_smul E ν (-1) u x

private lemma differentiableAt_voigtOp_coord {u : ℝ² → ℝ²} {x : ℝ²}
    (hu : ContDiffAt ℝ 2 u x) (i : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ planeStrainVoigtOp u y i) x := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · simpa only [planeStrainVoigtOp_zero_apply] using
      contDiffAt_differentiableAt_planarRealPartial (contDiffAt_planarCoord hu 0) 0
  · simpa only [planeStrainVoigtOp_one_apply] using
      contDiffAt_differentiableAt_planarRealPartial (contDiffAt_planarCoord hu 1) 1
  · rw [show (fun y ↦ planeStrainVoigtOp u y 2) =
        fun y ↦ planarRealPartial 1 (fun z ↦ u z 0) y + planarRealPartial 0 (fun z ↦ u z 1) y from
      funext fun y ↦ planeStrainVoigtOp_two_apply u y]
    exact (contDiffAt_differentiableAt_planarRealPartial (contDiffAt_planarCoord hu 0) 1).add
      (contDiffAt_differentiableAt_planarRealPartial (contDiffAt_planarCoord hu 1) 0)

/-- Pointwise differentiability of the Voigt stress coordinates of a $C^2$ displacement field. -/
theorem differentiableAt_voigtStress_coord {E ν : ℝ} {u : ℝ² → ℝ²} {x : ℝ²}
    (hu : ContDiffAt ℝ 2 u x) (i : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ planeStrainVoigtStress E ν u y i) x := by
  have hfun : (fun y ↦ planeStrainVoigtStress E ν u y i) = fun y ↦
      planeStrainConstitutiveMatrix E ν i 0 * planeStrainVoigtOp u y 0 +
      planeStrainConstitutiveMatrix E ν i 1 * planeStrainVoigtOp u y 1 +
      planeStrainConstitutiveMatrix E ν i 2 * planeStrainVoigtOp u y 2 := by
    ext y; simp [planeStrainVoigtStress_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      add_assoc]
  rw [hfun]
  exact (((differentiableAt_voigtOp_coord hu 0).const_mul _).add
    ((differentiableAt_voigtOp_coord hu 1).const_mul _)).add
    ((differentiableAt_voigtOp_coord hu 2).const_mul _)

/-- Pointwise additivity of `planeStrainElasticOp` at a $C^2$ point `x`. -/
theorem planeStrainElasticOp_add {E ν : ℝ} {u v : ℝ² → ℝ²} {x : ℝ²}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    planeStrainElasticOp E ν (u + v) x =
      planeStrainElasticOp E ν u x + planeStrainElasticOp E ν v x := by
  have hnhds (k : Fin 3) : (fun y ↦ planeStrainVoigtStress E ν (u + v) y k) =ᶠ[𝓝 x]
      fun y ↦ planeStrainVoigtStress E ν u y k + planeStrainVoigtStress E ν v y k := by
    filter_upwards [hu.eventually (by simp), hv.eventually (by simp)] with y hyu hyv
    simp [planeStrainVoigtStress_def, planeStrainVoigtOp_add (hyu.differentiableAt (by norm_num))
      (hyv.differentiableAt (by norm_num)), Matrix.mulVec_add]
  ext k; fin_cases k
  · change planeStrainElasticOp E ν (u + v) x 0 =
      planeStrainElasticOp E ν u x 0 + planeStrainElasticOp E ν v x 0
    simp only [planeStrainElasticOp_def, planeStressVoigtDivOp_zero_apply]
    rw [planarRealPartial_congr_nhds 0 (hnhds 0), planarRealPartial_congr_nhds 1 (hnhds 2),
      planarRealPartial_add 0 (differentiableAt_voigtStress_coord hu 0)
        (differentiableAt_voigtStress_coord hv 0),
      planarRealPartial_add 1 (differentiableAt_voigtStress_coord hu 2)
        (differentiableAt_voigtStress_coord hv 2)]; ring
  · change planeStrainElasticOp E ν (u + v) x 1 =
      planeStrainElasticOp E ν u x 1 + planeStrainElasticOp E ν v x 1
    simp only [planeStrainElasticOp_def, planeStressVoigtDivOp_one_apply]
    rw [planarRealPartial_congr_nhds 1 (hnhds 1), planarRealPartial_congr_nhds 0 (hnhds 2),
      planarRealPartial_add 1 (differentiableAt_voigtStress_coord hu 1)
        (differentiableAt_voigtStress_coord hv 1),
      planarRealPartial_add 0 (differentiableAt_voigtStress_coord hu 2)
        (differentiableAt_voigtStress_coord hv 2)]; ring

/-- Pointwise subtractivity of `planeStrainElasticOp` at a $C^2$ point `x`. -/
theorem planeStrainElasticOp_sub {E ν : ℝ} {u v : ℝ² → ℝ²} {x : ℝ²}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    planeStrainElasticOp E ν (u - v) x =
      planeStrainElasticOp E ν u x - planeStrainElasticOp E ν v x := by
  have hneg : ContDiffAt ℝ 2 (-v) x := hv.neg
  rw [sub_eq_add_neg, planeStrainElasticOp_add hu hneg, planeStrainElasticOp_neg, sub_eq_add_neg]

/-- Planar $2 \times 2$ isotropic Cauchy stress tensor parameterized by `(G, ν)`. -/
def realCauchyStress (G ν : ℝ) (u : ℝ² → ℝ²) (x : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    (2 * G * ν / (1 - 2 * ν)) * planarRealVecDiv u x * (if i = j then 1 else 0) +
      2 * G * realStrainTensor u x i j
/-- Unfolds `realCauchyStress`. -/
theorem realCauchyStress_def (G ν : ℝ) (u : ℝ² → ℝ²) (x : ℝ²) :
    realCauchyStress G ν u x = Matrix.of fun i j ↦
      (2 * G * ν / (1 - 2 * ν)) * planarRealVecDiv u x * (if i = j then 1 else 0) +
        2 * G * realStrainTensor u x i j := by rfl
@[simp, grind =] theorem realCauchyStress_apply (G ν : ℝ) (u : ℝ² → ℝ²) (x : ℝ²) (i j : Fin 2) :
    realCauchyStress G ν u x i j =
      (2 * G * ν / (1 - 2 * ν)) * planarRealVecDiv u x * (if i = j then 1 else 0) +
        2 * G * realStrainTensor u x i j := by rfl
/-- Symmetry of `realCauchyStress G ν u x`. -/
theorem isSymm_realCauchyStress (G ν : ℝ) (u : ℝ² → ℝ²) (x : ℝ²) :
    (realCauchyStress G ν u x).IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]

/-- Action of a $2 \times 2$ stress matrix `σ` on `v : ℝ²`. -/
def realStressVecMul (σ : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ²) : ℝ² :=
  WithLp.toLp 2 (σ.mulVec (WithLp.ofLp v))
/-- Unfolds `realStressVecMul`. -/
theorem realStressVecMul_def (σ : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ²) :
    realStressVecMul σ v = WithLp.toLp 2 (σ.mulVec (WithLp.ofLp v)) := by rfl
@[simp, grind =] theorem realStressVecMul_apply (σ : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ²)
    (i : Fin 2) : realStressVecMul σ v i = σ i 0 * v 0 + σ i 1 * v 1 := by
  simp [realStressVecMul, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Boundary traction vector $t(x) = \sigma(u)(x) \, n$ along normal `n`. -/
def realBoundaryTraction (G ν : ℝ) (n : ℝ²) (u : ℝ² → ℝ²) (x : ℝ²) : ℝ² :=
  realStressVecMul (realCauchyStress G ν u x) n
/-- Unfolds `realBoundaryTraction`. -/
theorem realBoundaryTraction_def (G ν : ℝ) (n : ℝ²) (u : ℝ² → ℝ²) (x : ℝ²) :
    realBoundaryTraction G ν n u x = realStressVecMul (realCauchyStress G ν u x) n := by rfl
@[simp, grind =] theorem realBoundaryTraction_apply (G ν : ℝ) (n : ℝ²) (u : ℝ² → ℝ²) (x : ℝ²)
    (i : Fin 2) :
    realBoundaryTraction G ν n u x i =
      realCauchyStress G ν u x i 0 * n 0 + realCauchyStress G ν u x i 1 * n 1 := by
  simp [realBoundaryTraction]

/-- Exact component bridge identifying `realCauchyStress (shearModulus E ν) ν u x` with
`planeStrainVoigtStress E ν u x` when $1 + \nu \ne 0$ and $1 - 2\nu \ne 0$. -/
theorem realCauchyStress_shearModulus_eq_voigtStress {E ν : ℝ}
    (h1 : 1 + ν ≠ 0) (h2 : 1 - 2 * ν ≠ 0) (u : ℝ² → ℝ²) (x : ℝ²) :
    realCauchyStress (shearModulus E ν) ν u x =
      Matrix.of
        ![![planeStrainVoigtStress E ν u x 0, planeStrainVoigtStress E ν u x 2],
          ![planeStrainVoigtStress E ν u x 2, planeStrainVoigtStress E ν u x 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [realCauchyStress_apply, realStrainTensor_apply, planarRealVecDiv_def,
       two_mul_shearModulus_mul_div_eq_firstLameModulus h1,
       planeStrainVoigtStress_def, planeStrainConstitutiveMatrix_eq_lame h1 h2, Matrix.mulVec,
       dotProduct, Fin.sum_univ_three];
     ring)

/-- Coordinate `0` expansion of
`realStressVecMul (realCauchyStress (shearModulus E ν) ν u y) (v y)`. -/
theorem stressVecMul_zero_eq {E ν : ℝ} (h1 : 1 + ν ≠ 0) (h2 : 1 - 2 * ν ≠ 0)
    (u v : ℝ² → ℝ²) :
    (fun y ↦ realStressVecMul (realCauchyStress (shearModulus E ν) ν u y) (v y) 0) =
      fun y ↦ planeStrainVoigtStress E ν u y 0 * v y 0 +
        planeStrainVoigtStress E ν u y 2 * v y 1 := by
  ext y; simp [realCauchyStress_shearModulus_eq_voigtStress h1 h2]

/-- Coordinate `1` expansion of
`realStressVecMul (realCauchyStress (shearModulus E ν) ν u y) (v y)`. -/
theorem stressVecMul_one_eq {E ν : ℝ} (h1 : 1 + ν ≠ 0) (h2 : 1 - 2 * ν ≠ 0)
    (u v : ℝ² → ℝ²) :
    (fun y ↦ realStressVecMul (realCauchyStress (shearModulus E ν) ν u y) (v y) 1) =
      fun y ↦ planeStrainVoigtStress E ν u y 2 * v y 0 +
        planeStrainVoigtStress E ν u y 1 * v y 1 := by
  ext y; simp [realCauchyStress_shearModulus_eq_voigtStress h1 h2]

/-- Pointwise equivalence between $L^T c(E, \nu) L u$ and the Navier–Cauchy Lamé operator
$G \Delta u + (\lambda + G) \nabla(\nabla \cdot u)$ at any $C^2$ point `x` when $1 + \nu \ne 0$ and
$1 - 2\nu \ne 0$. -/
theorem planeStrainElasticOp_eq_navierCauchy {E ν : ℝ} {u : ℝ² → ℝ²} {x : ℝ²}
    (hu : ContDiffAt ℝ 2 u x) (h1 : 1 + ν ≠ 0) (h2 : 1 - 2 * ν ≠ 0) :
    planeStrainElasticOp E ν u x =
      shearModulus E ν • planarVecRealLaplacian u x +
        (firstLameModulus E ν + shearModulus E ν) • planarRealGrad (planarRealVecDiv u) x := by
  have hu0 := contDiffAt_planarCoord hu 0; have hu1 := contDiffAt_planarCoord hu 1
  have hdiv : planarRealVecDiv u =
      fun z ↦ planarRealPartial 0 (fun w ↦ u w 0) z + planarRealPartial 1 (fun w ↦ u w 1) z :=
    funext fun z ↦ planarRealVecDiv_def u z
  have hs0 : (fun y ↦ planeStrainVoigtStress E ν u y 0) = fun y ↦
      (firstLameModulus E ν + 2 * shearModulus E ν) * planarRealPartial 0 (fun z ↦ u z 0) y +
        firstLameModulus E ν * planarRealPartial 1 (fun z ↦ u z 1) y := by
    ext y; simp [planeStrainVoigtStress_def, planeStrainConstitutiveMatrix_eq_lame h1 h2,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hs1 : (fun y ↦ planeStrainVoigtStress E ν u y 1) = fun y ↦
      firstLameModulus E ν * planarRealPartial 0 (fun z ↦ u z 0) y +
        (firstLameModulus E ν + 2 * shearModulus E ν) * planarRealPartial 1 (fun z ↦ u z 1) y := by
    ext y; simp [planeStrainVoigtStress_def, planeStrainConstitutiveMatrix_eq_lame h1 h2,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hs2 : (fun y ↦ planeStrainVoigtStress E ν u y 2) = fun y ↦
      shearModulus E ν *
        (planarRealPartial 1 (fun z ↦ u z 0) y + planarRealPartial 0 (fun z ↦ u z 1) y) := by
    ext y; simp [planeStrainVoigtStress_def, planeStrainConstitutiveMatrix_eq_lame h1 h2,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ext k; fin_cases k
  · change planeStrainElasticOp E ν u x 0 =
      (shearModulus E ν • planarVecRealLaplacian u x +
        (firstLameModulus E ν + shearModulus E ν) • planarRealGrad (planarRealVecDiv u) x) 0
    simp only [planeStrainElasticOp_def, planeStressVoigtDivOp_zero_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, planarVecRealLaplacian_apply, planarRealGrad_apply,
      planarRealLaplacian_def]
    rw [hs0, hs2, hdiv,
      planarRealPartial_add 0 ((contDiffAt_differentiableAt_planarRealPartial hu0 0).const_mul _)
        ((contDiffAt_differentiableAt_planarRealPartial hu1 1).const_mul _),
      planarRealPartial_const_mul, planarRealPartial_const_mul, planarRealPartial_const_mul,
      planarRealPartial_add 1 (contDiffAt_differentiableAt_planarRealPartial hu0 1)
        (contDiffAt_differentiableAt_planarRealPartial hu1 0),
      planarRealPartial_add 0 (contDiffAt_differentiableAt_planarRealPartial hu0 0)
        (contDiffAt_differentiableAt_planarRealPartial hu1 1),
      contDiffAt_planarRealPartial_comm hu1 1 0]; ring
  · change planeStrainElasticOp E ν u x 1 =
      (shearModulus E ν • planarVecRealLaplacian u x +
        (firstLameModulus E ν + shearModulus E ν) • planarRealGrad (planarRealVecDiv u) x) 1
    simp only [planeStrainElasticOp_def, planeStressVoigtDivOp_one_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, planarVecRealLaplacian_apply, planarRealGrad_apply,
      planarRealLaplacian_def]
    rw [hs1, hs2, hdiv,
      planarRealPartial_add 1 ((contDiffAt_differentiableAt_planarRealPartial hu0 0).const_mul _)
        ((contDiffAt_differentiableAt_planarRealPartial hu1 1).const_mul _),
      planarRealPartial_const_mul, planarRealPartial_const_mul, planarRealPartial_const_mul,
      planarRealPartial_add 0 (contDiffAt_differentiableAt_planarRealPartial hu0 1)
        (contDiffAt_differentiableAt_planarRealPartial hu1 0),
      planarRealPartial_add 1 (contDiffAt_differentiableAt_planarRealPartial hu0 0)
        (contDiffAt_differentiableAt_planarRealPartial hu1 1),
      contDiffAt_planarRealPartial_comm hu0 0 1]; ring

/-! ### Section 2: Affine and Infinitesimal Rigid-Body Displacements -/

/-- Planar affine displacement field $g(x) = M(x - x_c) + b$. -/
def planarAffineDisplacement (M : Matrix (Fin 2) (Fin 2) ℝ) (x_c b x : ℝ²) : ℝ² :=
  WithLp.toLp 2 (M.mulVec (WithLp.ofLp (x - x_c))) + b
/-- Unfolds `planarAffineDisplacement`. -/
theorem planarAffineDisplacement_def (M : Matrix (Fin 2) (Fin 2) ℝ) (x_c b x : ℝ²) :
    planarAffineDisplacement M x_c b x =
      WithLp.toLp 2 (M.mulVec (WithLp.ofLp (x - x_c))) + b := by rfl
@[simp, grind =] theorem planarAffineDisplacement_apply (M : Matrix (Fin 2) (Fin 2) ℝ)
    (x_c b x : ℝ²) (i : Fin 2) :
    planarAffineDisplacement M x_c b x i =
      M i 0 * (x 0 - x_c 0) + M i 1 * (x 1 - x_c 1) + b i := by
  simp [planarAffineDisplacement, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Every affine displacement field `planarAffineDisplacement M x_c b` is globally $C^n$. -/
theorem contDiff_planarAffineDisplacement {n : ℕ∞ω} (M : Matrix (Fin 2) (Fin 2) ℝ)
    (x_c b : ℝ²) : ContDiff ℝ n (planarAffineDisplacement M x_c b) := by
  have hc (i : Fin 2) : ContDiff ℝ n (fun x : ℝ² ↦ planarAffineDisplacement M x_c b x i) := by
    have hfun : (fun x : ℝ² ↦ planarAffineDisplacement M x_c b x i) = fun x : ℝ² ↦
        M i 0 * ((EuclideanSpace.proj 0 : ℝ² →L[ℝ] ℝ) x - x_c 0) +
          M i 1 * ((EuclideanSpace.proj 1 : ℝ² →L[ℝ] ℝ) x - x_c 1) + b i := by
      ext x; exact planarAffineDisplacement_apply M x_c b x i
    rw [hfun]; fun_prop
  have hsum : planarAffineDisplacement M x_c b = fun x ↦
      planarAffineDisplacement M x_c b x 0 • planarRealBasis 0 +
        planarAffineDisplacement M x_c b x 1 • planarRealBasis 1 :=
    funext fun _ ↦ eq_planarRealBasis_sum _
  rw [hsum]; exact ((hc 0).smul contDiff_const).add ((hc 1).smul contDiff_const)

private lemma planarRealPartial_planarAffineDisplacement (M : Matrix (Fin 2) (Fin 2) ℝ)
    (x_c b : ℝ²) (j i : Fin 2) (x : ℝ²) :
    planarRealPartial j (fun y ↦ planarAffineDisplacement M x_c b y i) x = M i j := by
  have dp (k : Fin 2) : DifferentiableAt ℝ (fun y : ℝ² ↦ y k) x :=
    (EuclideanSpace.proj k : ℝ² →L[ℝ] ℝ).differentiableAt
  have hm0 : DifferentiableAt ℝ (fun y : ℝ² ↦ M i 0 * (y 0 - x_c 0)) x :=
    ((dp 0).sub (differentiableAt_const (x_c 0))).const_mul _
  have hm1 : DifferentiableAt ℝ (fun y : ℝ² ↦ M i 1 * (y 1 - x_c 1)) x :=
    ((dp 1).sub (differentiableAt_const (x_c 1))).const_mul _
  have hsum : DifferentiableAt ℝ
      (fun y : ℝ² ↦ M i 0 * (y 0 - x_c 0) + M i 1 * (y 1 - x_c 1)) x := hm0.add hm1
  have hfun : (fun y ↦ planarAffineDisplacement M x_c b y i) =
      fun y ↦ (M i 0 * (y 0 - x_c 0) + M i 1 * (y 1 - x_c 1)) + b i := by
    ext y; exact planarAffineDisplacement_apply M x_c b y i
  rw [hfun, planarRealPartial_add j hsum (differentiableAt_const _), planarRealPartial_const,
    add_zero, planarRealPartial_add j hm0 hm1, planarRealPartial_const_mul,
    planarRealPartial_const_mul, planarRealPartial_sub j (dp 0) (differentiableAt_const _),
    planarRealPartial_sub j (dp 1) (differentiableAt_const _)]
  fin_cases j <;> simp

@[simp] theorem planeStrainVoigtOp_planarAffineDisplacement (M : Matrix (Fin 2) (Fin 2) ℝ)
    (x_c b x : ℝ²) :
    planeStrainVoigtOp (planarAffineDisplacement M x_c b) x = ![M 0 0, M 1 1, M 0 1 + M 1 0] := by
  rw [planeStrainVoigtOp_def]
  simp only [planarRealPartial_planarAffineDisplacement]

@[simp] theorem realStrainTensor_planarAffineDisplacement (M : Matrix (Fin 2) (Fin 2) ℝ)
    (x_c b x : ℝ²) :
    realStrainTensor (planarAffineDisplacement M x_c b) x = (2 : ℝ)⁻¹ • (M + M.transpose) := by
  ext i j; rw [realStrainTensor_apply, planarRealPartial_planarAffineDisplacement,
    planarRealPartial_planarAffineDisplacement]; simp

/-- Every affine displacement satisfies `planeStrainElasticOp E ν u x = 0` everywhere. -/
@[simp] theorem planeStrainElasticOp_planarAffineDisplacement (E ν : ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (x_c b x : ℝ²) :
    planeStrainElasticOp E ν (planarAffineDisplacement M x_c b) x = 0 := by
  have hs : planeStrainVoigtStress E ν (planarAffineDisplacement M x_c b) =
      fun _ ↦ (planeStrainConstitutiveMatrix E ν).mulVec ![M 0 0, M 1 1, M 0 1 + M 1 0] := by
    ext y k; simp [planeStrainVoigtStress_def]
  rw [planeStrainElasticOp_def, hs, planeStressVoigtDivOp_const]

/-- For skew-symmetric `M` ($M^T = -M$), `planeStrainVoigtOp` vanishes identically. -/
theorem planeStrainVoigtOp_planarAffineDisplacement_of_transpose_eq_neg
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.transpose = -M) (x_c b x : ℝ²) :
    planeStrainVoigtOp (planarAffineDisplacement M x_c b) x = 0 := by
  have h00 : M 0 0 = 0 := by
    have := congr_arg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0) hM; simp at this; linarith
  have h11 : M 1 1 = 0 := by
    have := congr_arg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 1 1) hM; simp at this; linarith
  have h01 : M 0 1 + M 1 0 = 0 := by
    have := congr_arg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 1 0) hM; simp at this; linarith
  rw [planeStrainVoigtOp_planarAffineDisplacement, h00, h11, h01]; ext k; fin_cases k <;> rfl

/-- For skew-symmetric `M` ($M^T = -M$), `realStrainTensor` vanishes identically. -/
theorem realStrainTensor_planarAffineDisplacement_of_transpose_eq_neg
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.transpose = -M) (x_c b x : ℝ²) :
    realStrainTensor (planarAffineDisplacement M x_c b) x = 0 := by
  rw [realStrainTensor_planarAffineDisplacement, hM, add_neg_cancel, smul_zero]

/-- For skew-symmetric `M` ($M^T = -M$), `realCauchyStress` vanishes identically. -/
theorem realCauchyStress_planarAffineDisplacement_of_transpose_eq_neg
    (G ν : ℝ) {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.transpose = -M) (x_c b x : ℝ²) :
    realCauchyStress G ν (planarAffineDisplacement M x_c b) x = 0 := by
  have hst := realStrainTensor_planarAffineDisplacement_of_transpose_eq_neg hM x_c b x
  have hdiv : planarRealVecDiv (planarAffineDisplacement M x_c b) x = 0 := by
    rw [← trace_realStrainTensor, hst, Matrix.trace_zero]
  ext i j; rw [realCauchyStress_apply, hdiv, show realStrainTensor _ x i j = 0 from
    by rw [hst]; rfl]; simp

/-- For skew-symmetric `M` ($M^T = -M$), `realBoundaryTraction` vanishes along every normal `n`. -/
theorem realBoundaryTraction_planarAffineDisplacement_of_transpose_eq_neg
    (G ν : ℝ) (n : ℝ²) {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.transpose = -M) (x_c b x : ℝ²) :
    realBoundaryTraction G ν n (planarAffineDisplacement M x_c b) x = 0 := by
  rw [realBoundaryTraction_def,
    realCauchyStress_planarAffineDisplacement_of_transpose_eq_neg G ν hM]; ext i; simp

/-- Canonical nonzero infinitesimal planar rotation field $r(x) = (-x_1, x_0)$. -/
def infinitesimalRotationField (x : ℝ²) : ℝ² :=
  planarAffineDisplacement (Matrix.of ![![0, -1], ![1, 0]]) 0 0 x
/-- Unfolds `infinitesimalRotationField`. -/
theorem infinitesimalRotationField_def (x : ℝ²) :
    infinitesimalRotationField x =
      planarAffineDisplacement (Matrix.of ![![0, -1], ![1, 0]]) 0 0 x := by rfl
/-- `infinitesimalRotationField` is nonzero and produces zero strain, stress, and traction. -/
theorem infinitesimalRotationField_zero_strain_stress_traction (G ν : ℝ) (n : ℝ²) :
    infinitesimalRotationField (planarRealBasis 0) ≠ 0 ∧
      (∀ x, planeStrainVoigtOp infinitesimalRotationField x = 0) ∧
      (∀ x, realCauchyStress G ν infinitesimalRotationField x = 0) ∧
      (∀ x, realBoundaryTraction G ν n infinitesimalRotationField x = 0) := by
  have hskew : (Matrix.of ![![(0 : ℝ), -1], ![1, 0]]).transpose =
      -Matrix.of ![![(0 : ℝ), -1], ![1, 0]] := by ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨fun h0 ↦ ?_,
    planeStrainVoigtOp_planarAffineDisplacement_of_transpose_eq_neg hskew 0 0,
    realCauchyStress_planarAffineDisplacement_of_transpose_eq_neg G ν hskew 0 0,
    realBoundaryTraction_planarAffineDisplacement_of_transpose_eq_neg G ν n hskew 0 0⟩
  have h1 := congr_arg (fun v : ℝ² ↦ v 1) h0; simp [infinitesimalRotationField_def] at h1

/-! ### Section 3: Pointwise First and Second (Reciprocal) Betti–Green Identities -/

/-- Reciprocal Betti current $J_{u,v}(x) = \sigma(u)(x) \, v(x) - \sigma(v)(x) \, u(x)$. -/
def realBettiCurrent (G ν : ℝ) (u v : ℝ² → ℝ²) (x : ℝ²) : ℝ² :=
  realStressVecMul (realCauchyStress G ν u x) (v x) -
    realStressVecMul (realCauchyStress G ν v x) (u x)
/-- Unfolds `realBettiCurrent`. -/
theorem realBettiCurrent_def (G ν : ℝ) (u v : ℝ² → ℝ²) (x : ℝ²) :
    realBettiCurrent G ν u v x =
      realStressVecMul (realCauchyStress G ν u x) (v x) -
        realStressVecMul (realCauchyStress G ν v x) (u x) := by rfl

/-- **Pointwise First Betti Identity**: for `u` $C^2$ at `x`, `v` $C^1$ at `x`, $1 + \nu \ne 0$,
and $1 - 2\nu \ne 0$, $\nabla \cdot (\sigma(u) v)(x) = \langle (L^T c L u)(x), v(x) \rangle
+ (L u)(x)^T c(E, \nu) (L v)(x)$. -/
theorem planarRealVecDiv_stressVecMul_eq_firstBetti {E ν : ℝ} {u v : ℝ² → ℝ²} {x : ℝ²}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 1 v x) (h1 : 1 + ν ≠ 0) (h2 : 1 - 2 * ν ≠ 0) :
    planarRealVecDiv
        (fun y ↦ realStressVecMul (realCauchyStress (shearModulus E ν) ν u y) (v y)) x =
      ⟪planeStrainElasticOp E ν u x, v x⟫ +
        dotProduct (planeStrainVoigtOp u x)
          ((planeStrainConstitutiveMatrix E ν).mulVec (planeStrainVoigtOp v x)) := by
  have hv_diff := hv.differentiableAt one_ne_zero
  have hv0 := differentiableAt_planarCoord hv_diff 0
  have hv1 := differentiableAt_planarCoord hv_diff 1
  have hs0 := differentiableAt_voigtStress_coord (E := E) (ν := ν) hu 0
  have hs1 := differentiableAt_voigtStress_coord (E := E) (ν := ν) hu 1
  have hs2 := differentiableAt_voigtStress_coord (E := E) (ν := ν) hu 2
  have hp00 : DifferentiableAt ℝ (fun y ↦ planeStrainVoigtStress E ν u y 0 * v y 0) x := hs0.mul hv0
  have hp21 : DifferentiableAt ℝ (fun y ↦ planeStrainVoigtStress E ν u y 2 * v y 1) x := hs2.mul hv1
  have hp20 : DifferentiableAt ℝ (fun y ↦ planeStrainVoigtStress E ν u y 2 * v y 0) x := hs2.mul hv0
  have hp11 : DifferentiableAt ℝ (fun y ↦ planeStrainVoigtStress E ν u y 1 * v y 1) x := hs1.mul hv1
  rw [planarRealVecDiv_def, stressVecMul_zero_eq h1 h2, stressVecMul_one_eq h1 h2,
    planarRealPartial_add 0 hp00 hp21, planarRealPartial_add 1 hp20 hp11,
    planarRealPartial_mul 0 hs0 hv0, planarRealPartial_mul 0 hs2 hv1,
    planarRealPartial_mul 1 hs2 hv0, planarRealPartial_mul 1 hs1 hv1]
  have hinner : ⟪planeStrainElasticOp E ν u x, v x⟫ =
      planeStrainElasticOp E ν u x 0 * v x 0 + planeStrainElasticOp E ν u x 1 * v x 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have hsymm : dotProduct (planeStrainVoigtOp u x)
        ((planeStrainConstitutiveMatrix E ν).mulVec (planeStrainVoigtOp v x)) =
      dotProduct (planeStrainVoigtStress E ν u x) (planeStrainVoigtOp v x) := by
    rw [planeStrainVoigtStress_def, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
      (isSymm_planeStrainConstitutiveMatrix E ν).eq]
  rw [hinner, hsymm, planeStrainElasticOp_def, planeStressVoigtDivOp_zero_apply,
    planeStressVoigtDivOp_one_apply]
  simp only [Fin.isValue, dotProduct, Fin.sum_univ_three, planeStrainVoigtOp_zero_apply,
    planeStrainVoigtOp_one_apply, planeStrainVoigtOp_two_apply]; ring

private lemma differentiableAt_stressVecMul {E ν : ℝ} {u v : ℝ² → ℝ²} {x : ℝ²}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 1 v x) (h1 : 1 + ν ≠ 0) (h2 : 1 - 2 * ν ≠ 0) :
    DifferentiableAt ℝ
      (fun y ↦ realStressVecMul (realCauchyStress (shearModulus E ν) ν u y) (v y)) x := by
  have hv_diff := hv.differentiableAt one_ne_zero
  let G : ℝ² → ℝ² := fun y ↦ realStressVecMul (realCauchyStress (shearModulus E ν) ν u y) (v y)
  have hd0 : DifferentiableAt ℝ (fun y ↦ G y 0) x := by
    rw [show (fun y ↦ G y 0) = _ from stressVecMul_zero_eq h1 h2 u v]
    exact ((differentiableAt_voigtStress_coord hu 0).mul
      (differentiableAt_planarCoord hv_diff 0)).add
      ((differentiableAt_voigtStress_coord hu 2).mul (differentiableAt_planarCoord hv_diff 1))
  have hd1 : DifferentiableAt ℝ (fun y ↦ G y 1) x := by
    rw [show (fun y ↦ G y 1) = _ from stressVecMul_one_eq h1 h2 u v]
    exact ((differentiableAt_voigtStress_coord hu 2).mul
      (differentiableAt_planarCoord hv_diff 0)).add
      ((differentiableAt_voigtStress_coord hu 1).mul (differentiableAt_planarCoord hv_diff 1))
  change DifferentiableAt ℝ G x
  rw [show G = fun y ↦ G y 0 • planarRealBasis 0 + G y 1 • planarRealBasis 1 from
    funext fun y ↦ eq_planarRealBasis_sum (G y)]
  exact (hd0.smul_const _).add (hd1.smul_const _)

/-- **Pointwise Second (Reciprocal) Betti Identity**: for `u` and `v` both $C^2$ at `x`,
$1 + \nu \ne 0$, and $1 - 2\nu \ne 0$,
$\nabla \cdot (\sigma(u) v - \sigma(v) u)(x)
= \langle (L^T c L u)(x), v(x) \rangle - \langle u(x), (L^T c L v)(x) \rangle$. -/
theorem planarRealVecDiv_realBettiCurrent_eq_secondBetti {E ν : ℝ} {u v : ℝ² → ℝ²} {x : ℝ²}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) (h1 : 1 + ν ≠ 0) (h2 : 1 - 2 * ν ≠ 0) :
    planarRealVecDiv (realBettiCurrent (shearModulus E ν) ν u v) x =
      ⟪planeStrainElasticOp E ν u x, v x⟫ - ⟪u x, planeStrainElasticOp E ν v x⟫ := by
  have hcur : realBettiCurrent (shearModulus E ν) ν u v =
      (fun y ↦ realStressVecMul (realCauchyStress (shearModulus E ν) ν u y) (v y)) -
        (fun y ↦ realStressVecMul (realCauchyStress (shearModulus E ν) ν v y) (u y)) := rfl
  rw [hcur,
    planarRealVecDiv_sub (differentiableAt_stressVecMul hu (hv.of_le (by norm_num)) h1 h2)
      (differentiableAt_stressVecMul hv (hu.of_le (by norm_num)) h1 h2),
    planarRealVecDiv_stressVecMul_eq_firstBetti hu (hv.of_le (by norm_num)) h1 h2,
    planarRealVecDiv_stressVecMul_eq_firstBetti hv (hu.of_le (by norm_num)) h1 h2]
  have hbilin : dotProduct (planeStrainVoigtOp u x)
        ((planeStrainConstitutiveMatrix E ν).mulVec (planeStrainVoigtOp v x)) =
      dotProduct (planeStrainVoigtOp v x)
        ((planeStrainConstitutiveMatrix E ν).mulVec (planeStrainVoigtOp u x)) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
      (isSymm_planeStrainConstitutiveMatrix E ν).eq, dotProduct_comm]
  rw [hbilin, real_inner_comm (planeStrainElasticOp E ν v x) (u x)]; ring

/-- Divergence-free property of `realBettiCurrent` for $C^2$ homogeneous elastic solutions. -/
theorem planarRealVecDiv_realBettiCurrent_eq_zero_of_elasticOp_eq_zero {E ν : ℝ}
    {u v : ℝ² → ℝ²} {x : ℝ²} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (h1 : 1 + ν ≠ 0) (h2 : 1 - 2 * ν ≠ 0)
    (hu0 : planeStrainElasticOp E ν u x = 0) (hv0 : planeStrainElasticOp E ν v x = 0) :
    planarRealVecDiv (realBettiCurrent (shearModulus E ν) ν u v) x = 0 := by
  rw [planarRealVecDiv_realBettiCurrent_eq_secondBetti hu hv h1 h2, hu0, hv0]; simp

end Papers.arxiv_2602_23703
