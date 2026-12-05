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

public import Papers.arxiv_2602_23703.ElasticDirichlet

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# 2D Plane-Strain Kelvin Displacement and Traction Fundamental Solutions

Two-dimensional plane-strain Kelvin displacement and traction fundamental solutions $U^*$ and $T^*$
(Eqs. (5)–(6)), symmetry and scaling identities, off-diagonal smoothness, exact elastic equilibrium
$L^T c(E, \nu) L (U^* \mathbf{f}) = 0$, and exact boundary traction recovery
$\sigma(U^* \mathbf{f}) \mathbf{n} = T^* \mathbf{f}$ from Section 3 of Zhengyu Wu, Jun Liu, and
Wei Wang, *"A Boundary Integral-based Neural Operator for Mesh Deformation"* (`arXiv:2602.23703v1`).

## Main declarations

* `Papers.arxiv_2602_23703.kelvinDisplacementKernel`,
  `Papers.arxiv_2602_23703.kelvinDisplacementField`,
  `Papers.arxiv_2602_23703.isSymm_kelvinDisplacementKernel`,
  `Papers.arxiv_2602_23703.kelvinDisplacementKernel_symm`,
  `Papers.arxiv_2602_23703.kelvinDisplacementKernel_add_right`,
  `Papers.arxiv_2602_23703.kelvinDisplacementKernel_smul`.
* `Papers.arxiv_2602_23703.contDiffAt_kelvinDisplacementKernel_right`,
  `Papers.arxiv_2602_23703.contDiffAt_kelvinDisplacementField_right`,
  `Papers.arxiv_2602_23703.planeStrainElasticOp_kelvinDisplacementField_eq_zero`.
* `Papers.arxiv_2602_23703.kelvinTractionKernel`,
  `Papers.arxiv_2602_23703.kelvinTractionKernel_symm_points`,
  `Papers.arxiv_2602_23703.kelvinTractionKernel_smul_points`,
  `Papers.arxiv_2602_23703.contDiffAt_kelvinTractionKernel_right`,
  `Papers.arxiv_2602_23703.realBoundaryTraction_kelvinDisplacementField_eq`.

## Source correspondence

* Section 3 (Eqs. (5)–(6), lines 143–156) of `arXiv:2602.23703v1`:
  - Kelvin displacement fundamental solution $U^*_{il}(\mathbf{x}, \mathbf{y})$ (Eq. (5)):
    `kelvinDisplacementKernel`, `planeStrainElasticOp_kelvinDisplacementField_eq_zero`.
  - Kelvin traction fundamental solution $T^*_{il}(\mathbf{x}, \mathbf{y})$ (Eq. (6)):
    `kelvinTractionKernel`, `realBoundaryTraction_kelvinDisplacementField_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_23703

open Bornology Filter Matrix MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Section 1: 2D Kelvin Displacement Fundamental Solution $U^*$ (Eq. 5) -/

/-- Two-dimensional plane-strain Kelvin displacement fundamental solution tensor
$U^*_{il}(\mathbf{x}, \mathbf{y}) = \frac{1}{8\pi G(1-\nu)}
\left[(3-4\nu)\ln\left(\frac{1}{r}\right)\delta_{il} + r_{,i}r_{,l}\right]$,
with $r = \|\mathbf{y} - \mathbf{x}\|$ and $r_{,i} = (y_i - x_i)/r$. -/
def kelvinDisplacementKernel (G ν : ℝ) (x y : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ :=
  let r := ‖y - x‖
  Matrix.of fun i l ↦
    (1 / (8 * Real.pi * G * (1 - ν))) *
      ((3 - 4 * ν) * Real.log (1 / r) * (if i = l then 1 else 0) +
        ((y i - x i) / r) * ((y l - x l) / r))
/-- Unfolds `kelvinDisplacementKernel`. -/
theorem kelvinDisplacementKernel_def (G ν : ℝ) (x y : ℝ²) :
    kelvinDisplacementKernel G ν x y =
      let r := ‖y - x‖
      Matrix.of fun i l ↦
        (1 / (8 * Real.pi * G * (1 - ν))) *
          ((3 - 4 * ν) * Real.log (1 / r) * (if i = l then 1 else 0) +
            ((y i - x i) / r) * ((y l - x l) / r)) := by rfl
@[simp, grind =] theorem kelvinDisplacementKernel_apply (G ν : ℝ) (x y : ℝ²) (i l : Fin 2) :
    kelvinDisplacementKernel G ν x y i l =
      (1 / (8 * Real.pi * G * (1 - ν))) *
        ((3 - 4 * ν) * Real.log (1 / ‖y - x‖) * (if i = l then 1 else 0) +
          ((y i - x i) / ‖y - x‖) * ((y l - x l) / ‖y - x‖)) := by rfl

/-- Index symmetry $U^*_{li}(\mathbf{x}, \mathbf{y}) = U^*_{il}(\mathbf{x}, \mathbf{y})$. -/
theorem isSymm_kelvinDisplacementKernel (G ν : ℝ) (x y : ℝ²) :
    (kelvinDisplacementKernel G ν x y).IsSymm := by
  ext i l; simp [eq_comm, mul_comm]

/-- Spatial reciprocity $U^*(\mathbf{x}, \mathbf{y}) = U^*(\mathbf{y}, \mathbf{x})$. -/
theorem kelvinDisplacementKernel_symm (G ν : ℝ) (x y : ℝ²) :
    kelvinDisplacementKernel G ν x y = kelvinDisplacementKernel G ν y x := by
  ext i l
  simp only [kelvinDisplacementKernel_apply, norm_sub_rev x y]
  have h1 : x i - y i = -(y i - x i) := (neg_sub (y i) (x i)).symm
  have h2 : x l - y l = -(y l - x l) := (neg_sub (y l) (x l)).symm
  rw [h1, h2]; ring

/-- Translation invariance $U^*(\mathbf{x} + \mathbf{z}, \mathbf{y} + \mathbf{z}) =
U^*(\mathbf{x}, \mathbf{y})$. -/
theorem kelvinDisplacementKernel_add_right (G ν : ℝ) (x y z : ℝ²) :
    kelvinDisplacementKernel G ν (x + z) (y + z) = kelvinDisplacementKernel G ν x y := by
  ext i l
  simp only [kelvinDisplacementKernel_apply, add_sub_add_right_eq_sub, PiLp.add_apply]

/-- Dilation scaling law for $U^*$: for $s > 0$ and $\mathbf{x} \ne \mathbf{y}$,
$U^*(s\mathbf{x}, s\mathbf{y}) = U^*(\mathbf{x}, \mathbf{y}) -
\frac{(3-4\nu)\ln s}{8\pi G(1-\nu)} I_2$. -/
theorem kelvinDisplacementKernel_smul {s : ℝ} (hs : 0 < s) {x y : ℝ²} (hxy : x ≠ y) (G ν : ℝ) :
    kelvinDisplacementKernel G ν (s • x) (s • y) =
      kelvinDisplacementKernel G ν x y -
        ((3 - 4 * ν) * Real.log s / (8 * Real.pi * G * (1 - ν))) •
          (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hr_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)
  have hnorm : ‖s • y - s • x‖ = s * ‖y - x‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs.le]
  have hlog : Real.log (1 / (s * ‖y - x‖)) = Real.log (1 / ‖y - x‖) - Real.log s := by
    rw [Real.log_div one_ne_zero (mul_ne_zero hs.ne' hr_pos.ne'),
      Real.log_div one_ne_zero hr_pos.ne', Real.log_mul hs.ne' hr_pos.ne']; ring
  ext i l
  simp only [kelvinDisplacementKernel_apply, hnorm, PiLp.smul_apply, smul_eq_mul, hlog,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  have hdir_i : (s * y i - s * x i) / (s * ‖y - x‖) = (y i - x i) / ‖y - x‖ := by
    rw [← mul_sub, mul_div_mul_left _ _ hs.ne']
  have hdir_l : (s * y l - s * x l) / (s * ‖y - x‖) = (y l - x l) / ‖y - x‖ := by
    rw [← mul_sub, mul_div_mul_left _ _ hs.ne']
  rw [hdir_i, hdir_l]
  split_ifs <;> ring

/-- Kelvin displacement vector field $\mathbf{y} \mapsto U^*(\mathbf{x}, \mathbf{y})\mathbf{f}$
generated by a point force $\mathbf{f} \in \mathbb{R}^2$ at $\mathbf{x}$. -/
def kelvinDisplacementField (G ν : ℝ) (x f y : ℝ²) : ℝ² :=
  WithLp.toLp 2 ((kelvinDisplacementKernel G ν x y).mulVec (WithLp.ofLp f))
/-- Unfolds `kelvinDisplacementField`. -/
theorem kelvinDisplacementField_def (G ν : ℝ) (x f y : ℝ²) :
    kelvinDisplacementField G ν x f y =
      WithLp.toLp 2 ((kelvinDisplacementKernel G ν x y).mulVec (WithLp.ofLp f)) := by rfl
@[simp, grind =] theorem kelvinDisplacementField_apply (G ν : ℝ) (x f y : ℝ²) (i : Fin 2) :
    kelvinDisplacementField G ν x f y i =
      kelvinDisplacementKernel G ν x y i 0 * f 0 +
        kelvinDisplacementKernel G ν x y i 1 * f 1 := by
  simp [kelvinDisplacementField, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-! ### Section 2: Off-Diagonal Smoothness and Exact Kelvin Equilibrium -/

private lemma planarDistSq_eq (x y : ℝ²) : ‖y - x‖ ^ 2 = (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq]

private lemma planarDistSq_pos {x y : ℝ²} (hxy : x ≠ y) :
    0 < (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 := by
  rw [← planarDistSq_eq]
  exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm))

private lemma planarDist_eq_sqrt (x y : ℝ²) :
    ‖y - x‖ = Real.sqrt ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2) := by
  rw [← planarDistSq_eq, Real.sqrt_sq (norm_nonneg _)]

private lemma contDiffAt_planarDistSq {n : ℕ∞ω} (x y : ℝ²) :
    ContDiffAt ℝ n (fun z : ℝ² ↦ (z 0 - x 0) ^ 2 + (z 1 - x 1) ^ 2) y := by
  have hc (k : Fin 2) : ContDiffAt ℝ n (fun z : ℝ² ↦ (z k - x k) ^ 2) y :=
    (((EuclideanSpace.proj k : ℝ² →L[ℝ] ℝ).contDiff.of_le le_top).contDiffAt.sub
      contDiffAt_const).pow 2
  exact (hc 0).add (hc 1)

private lemma planarRealPartial_planarCoord_sub (j k : Fin 2) (c : ℝ) (y : ℝ²) :
    planarRealPartial j (fun z : ℝ² ↦ z k - c) y = if k = j then 1 else 0 := by
  have dp : DifferentiableAt ℝ (fun z : ℝ² ↦ z k) y :=
    (EuclideanSpace.proj k : ℝ² →L[ℝ] ℝ).differentiableAt
  rw [planarRealPartial_sub j dp (differentiableAt_const c), planarRealPartial_const,
    sub_zero, planarRealPartial_coord]

private lemma planarRealPartial_planarDistSq (x y : ℝ²) (j : Fin 2) :
    planarRealPartial j (fun z : ℝ² ↦ (z 0 - x 0) ^ 2 + (z 1 - x 1) ^ 2) y =
      2 * (y j - x j) := by
  have dp (k : Fin 2) : DifferentiableAt ℝ (fun z : ℝ² ↦ z k - x k) y :=
    (EuclideanSpace.proj k : ℝ² →L[ℝ] ℝ).differentiableAt.sub (differentiableAt_const _)
  have hsq (k : Fin 2) :
      planarRealPartial j (fun z : ℝ² ↦ (z k - x k) ^ 2) y =
        2 * (y k - x k) * (if k = j then 1 else 0) := by
    have hfun : (fun z : ℝ² ↦ (z k - x k) ^ 2) = fun z ↦ (z k - x k) * (z k - x k) :=
      funext fun _ ↦ sq _
    rw [hfun, planarRealPartial_mul j (dp k) (dp k), planarRealPartial_planarCoord_sub]; ring
  rw [planarRealPartial_add (f := fun z : ℝ² ↦ (z 0 - x 0) ^ 2)
      (g := fun z : ℝ² ↦ (z 1 - x 1) ^ 2) j ((dp 0).pow 2) ((dp 1).pow 2),
    hsq 0, hsq 1]
  fin_cases j <;> simp

/-- Away from the source point `x ≠ y`, the Euclidean distance `z ↦ ‖z - x‖` is $C^n$ at `y`. -/
theorem contDiffAt_planarDist_right {n : ℕ∞ω} {x y : ℝ²} (hxy : x ≠ y) :
    ContDiffAt ℝ n (fun z : ℝ² ↦ ‖z - x‖) y := by
  have hfun : (fun z : ℝ² ↦ ‖z - x‖) =
      Real.sqrt ∘ (fun z : ℝ² ↦ (z 0 - x 0) ^ 2 + (z 1 - x 1) ^ 2) :=
    funext fun z ↦ planarDist_eq_sqrt x z
  rw [hfun]
  exact (Real.contDiffAt_sqrt (planarDistSq_pos hxy).ne').comp y (contDiffAt_planarDistSq x y)

/-- First coordinate partial derivative $\partial_{y_j} \|\mathbf{y} - \mathbf{x}\| =
(y_j - x_j) / \|\mathbf{y} - \mathbf{x}\|$ for $\mathbf{x} \ne \mathbf{y}$. -/
theorem planarRealPartial_planarDist_right {x y : ℝ²} (hxy : x ≠ y) (j : Fin 2) :
    planarRealPartial j (fun z : ℝ² ↦ ‖z - x‖) y = (y j - x j) / ‖y - x‖ := by
  have hpos := planarDistSq_pos hxy
  have hq_diff : DifferentiableAt ℝ (fun z : ℝ² ↦ (z 0 - x 0) ^ 2 + (z 1 - x 1) ^ 2) y :=
    (contDiffAt_planarDistSq (n := 1) x y).differentiableAt one_ne_zero
  have hcomp : HasFDerivAt (fun z : ℝ² ↦ ‖z - x‖)
      ((1 / (2 * Real.sqrt ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2))) •
        fderiv ℝ (fun z : ℝ² ↦ (z 0 - x 0) ^ 2 + (z 1 - x 1) ^ 2) y) y := by
    have hfun : (fun z : ℝ² ↦ ‖z - x‖) =
        Real.sqrt ∘ fun z : ℝ² ↦ (z 0 - x 0) ^ 2 + (z 1 - x 1) ^ 2 :=
      funext fun z ↦ planarDist_eq_sqrt x z
    rw [hfun]
    exact (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt y hq_diff.hasFDerivAt
  rw [hasFDerivAt_planarRealPartial hcomp j, smul_apply, smul_eq_mul,
    ← planarRealPartial_def, planarRealPartial_planarDistSq, ← planarDist_eq_sqrt]
  have hr_ne : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy.symm)
  field_simp [hr_ne]

/-- Away from `x ≠ y`, `z ↦ Real.log (1 / ‖z - x‖)` is $C^n$ at `y`. -/
theorem contDiffAt_log_inv_planarDist_right {n : ℕ∞ω} {x y : ℝ²} (hxy : x ≠ y) :
    ContDiffAt ℝ n (fun z : ℝ² ↦ Real.log (1 / ‖z - x‖)) y := by
  have hr_ne : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy.symm)
  have hinv : ContDiffAt ℝ n (fun z : ℝ² ↦ 1 / ‖z - x‖) y :=
    contDiffAt_const.div (contDiffAt_planarDist_right hxy) hr_ne
  exact (Real.contDiffAt_log.mpr (one_div_ne_zero hr_ne)).comp y hinv

/-- First coordinate partial derivative $\partial_{y_j} \ln(1 / \|\mathbf{y} - \mathbf{x}\|) =
-(y_j - x_j) / \|\mathbf{y} - \mathbf{x}\|^2$ for $\mathbf{x} \ne \mathbf{y}$. -/
theorem planarRealPartial_log_inv_planarDist_right {x y : ℝ²} (hxy : x ≠ y) (j : Fin 2) :
    planarRealPartial j (fun z : ℝ² ↦ Real.log (1 / ‖z - x‖)) y =
      -(y j - x j) / ‖y - x‖ ^ 2 := by
  have hr_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)
  have hnhds : (fun z : ℝ² ↦ Real.log (1 / ‖z - x‖)) =ᶠ[𝓝 y]
      fun z : ℝ² ↦ -Real.log ‖z - x‖ := by
    have hcont : Continuous (fun z : ℝ² ↦ ‖z - x‖) := by fun_prop
    filter_upwards [(isOpen_Ioi.preimage hcont).mem_nhds hr_pos] with z hz
    rw [Real.log_div one_ne_zero hz.ne', Real.log_one, zero_sub]
  have hd_norm : DifferentiableAt ℝ (fun z : ℝ² ↦ ‖z - x‖) y :=
    (contDiffAt_planarDist_right (n := 1) hxy).differentiableAt one_ne_zero
  have hcomp : HasFDerivAt (Real.log ∘ fun z : ℝ² ↦ ‖z - x‖)
      (‖y - x‖⁻¹ • fderiv ℝ (fun z : ℝ² ↦ ‖z - x‖) y) y :=
    (Real.hasDerivAt_log hr_pos.ne').comp_hasFDerivAt y hd_norm.hasFDerivAt
  rw [planarRealPartial_congr_nhds j hnhds, planarRealPartial_neg]
  change -planarRealPartial j (Real.log ∘ fun z : ℝ² ↦ ‖z - x‖) y = _
  rw [hasFDerivAt_planarRealPartial hcomp j, smul_apply, smul_eq_mul,
    ← planarRealPartial_def, planarRealPartial_planarDist_right hxy j]
  field_simp [hr_pos.ne']

/-- Away from `x ≠ y`, the direction cosine `z ↦ (z i - x i) / ‖z - x‖` is $C^n$ at `y`. -/
theorem contDiffAt_planarDirCosine_right {n : ℕ∞ω} {x y : ℝ²} (hxy : x ≠ y) (i : Fin 2) :
    ContDiffAt ℝ n (fun z : ℝ² ↦ (z i - x i) / ‖z - x‖) y := by
  have hr_ne : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy.symm)
  have hnum : ContDiffAt ℝ n (fun z : ℝ² ↦ z i - x i) y :=
    ((EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).contDiff.of_le le_top).contDiffAt.sub contDiffAt_const
  exact hnum.div (contDiffAt_planarDist_right hxy) hr_ne

/-- First coordinate partial derivative $\partial_{y_j} r_{,i}(\mathbf{x}, \mathbf{y}) =
\frac{\delta_{ij} r^2 - (y_i - x_i)(y_j - x_j)}{r^3}$ for $\mathbf{x} \ne \mathbf{y}$. -/
theorem planarRealPartial_planarDirCosine_right {x y : ℝ²} (hxy : x ≠ y) (j i : Fin 2) :
    planarRealPartial j (fun z : ℝ² ↦ (z i - x i) / ‖z - x‖) y =
      ((if i = j then 1 else 0) * ‖y - x‖ ^ 2 - (y i - x i) * (y j - x j)) / ‖y - x‖ ^ 3 := by
  have hr_ne : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy.symm)
  have hd_num : DifferentiableAt ℝ (fun z : ℝ² ↦ z i - x i) y :=
    (EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).differentiableAt.sub (differentiableAt_const _)
  have hd_den : DifferentiableAt ℝ (fun z : ℝ² ↦ ‖z - x‖) y :=
    (contDiffAt_planarDist_right (n := 1) hxy).differentiableAt one_ne_zero
  have hinv_fderiv : HasFDerivAt (fun z : ℝ² ↦ ‖z - x‖⁻¹)
      ((-(‖y - x‖ ^ 2)⁻¹) • fderiv ℝ (fun z : ℝ² ↦ ‖z - x‖) y) y :=
    (hasDerivAt_inv hr_ne).comp_hasFDerivAt y hd_den.hasFDerivAt
  have hdiv_eq : (fun z : ℝ² ↦ (z i - x i) / ‖z - x‖) =
      fun z : ℝ² ↦ (z i - x i) * ‖z - x‖⁻¹ := funext fun _ ↦ div_eq_mul_inv _ _
  rw [hdiv_eq, planarRealPartial_mul j hd_num hinv_fderiv.differentiableAt,
    planarRealPartial_planarCoord_sub, hasFDerivAt_planarRealPartial hinv_fderiv j,
    smul_apply, smul_eq_mul, ← planarRealPartial_def, planarRealPartial_planarDist_right hxy j]
  field_simp [hr_ne]; ring

/-- Away from `x ≠ y`, every entry `z ↦ kelvinDisplacementKernel G ν x z i l` is $C^n$ at `y`. -/
theorem contDiffAt_kelvinDisplacementKernel_right {n : ℕ∞ω} (G ν : ℝ) {x y : ℝ²} (hxy : x ≠ y)
    (i l : Fin 2) :
    ContDiffAt ℝ n (fun z : ℝ² ↦ kelvinDisplacementKernel G ν x z i l) y := by
  have hfun : (fun z : ℝ² ↦ kelvinDisplacementKernel G ν x z i l) = fun z ↦
      (1 / (8 * Real.pi * G * (1 - ν))) *
        ((3 - 4 * ν) * Real.log (1 / ‖z - x‖) * (if i = l then 1 else 0) +
          ((z i - x i) / ‖z - x‖) * ((z l - x l) / ‖z - x‖)) := by
    ext z; exact kelvinDisplacementKernel_apply G ν x z i l
  rw [hfun]
  exact contDiffAt_const.mul
    (((contDiffAt_const.mul (contDiffAt_log_inv_planarDist_right hxy)).mul contDiffAt_const).add
      ((contDiffAt_planarDirCosine_right hxy i).mul (contDiffAt_planarDirCosine_right hxy l)))

/-- Away from `x ≠ y`, the Kelvin displacement field `kelvinDisplacementField G ν x f` is
$C^n$ at `y`. -/
theorem contDiffAt_kelvinDisplacementField_right {n : ℕ∞ω} (G ν : ℝ) {x y : ℝ²} (hxy : x ≠ y)
    (f : ℝ²) : ContDiffAt ℝ n (kelvinDisplacementField G ν x f) y := by
  have hc (i : Fin 2) : ContDiffAt ℝ n (fun z : ℝ² ↦ kelvinDisplacementField G ν x f z i) y := by
    have hfun : (fun z : ℝ² ↦ kelvinDisplacementField G ν x f z i) = fun z ↦
        kelvinDisplacementKernel G ν x z i 0 * f 0 + kelvinDisplacementKernel G ν x z i 1 * f 1 :=
      funext fun z ↦ kelvinDisplacementField_apply G ν x f z i
    rw [hfun]
    exact ((contDiffAt_kelvinDisplacementKernel_right G ν hxy i 0).mul contDiffAt_const).add
      ((contDiffAt_kelvinDisplacementKernel_right G ν hxy i 1).mul contDiffAt_const)
  have hsum : kelvinDisplacementField G ν x f = fun z ↦
      kelvinDisplacementField G ν x f z 0 • planarRealBasis 0 +
        kelvinDisplacementField G ν x f z 1 • planarRealBasis 1 :=
    funext fun _ ↦ eq_planarRealBasis_sum _
  rw [hsum]; exact ((hc 0).smul contDiffAt_const).add ((hc 1).smul contDiffAt_const)

private lemma planarRealPartial_kelvinDisplacementKernel_right (G ν : ℝ) {x y : ℝ²} (hxy : x ≠ y)
    (j i l : Fin 2) :
    planarRealPartial j (fun z : ℝ² ↦ kelvinDisplacementKernel G ν x z i l) y =
      (1 / (8 * Real.pi * G * (1 - ν))) / ‖y - x‖ ^ 4 *
        (-(3 - 4 * ν) * (if i = l then 1 else 0) * (y j - x j) * ‖y - x‖ ^ 2 +
          ((if i = j then 1 else 0) * (y l - x l) +
            (y i - x i) * (if l = j then 1 else 0)) * ‖y - x‖ ^ 2 -
          2 * (y i - x i) * (y l - x l) * (y j - x j)) := by
  have hr_ne : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy.symm)
  have hd_log : DifferentiableAt ℝ (fun z : ℝ² ↦ Real.log (1 / ‖z - x‖)) y :=
    (contDiffAt_log_inv_planarDist_right (n := 1) hxy).differentiableAt one_ne_zero
  have hd_dir (k : Fin 2) : DifferentiableAt ℝ (fun z : ℝ² ↦ (z k - x k) / ‖z - x‖) y :=
    (contDiffAt_planarDirCosine_right (n := 1) hxy k).differentiableAt one_ne_zero
  have hfun : (fun z : ℝ² ↦ kelvinDisplacementKernel G ν x z i l) = fun z ↦
      (1 / (8 * Real.pi * G * (1 - ν))) *
        (((3 - 4 * ν) * (if i = l then 1 else 0)) * Real.log (1 / ‖z - x‖) +
          ((z i - x i) / ‖z - x‖) * ((z l - x l) / ‖z - x‖)) := by
    ext z; simp only [kelvinDisplacementKernel_apply]; ring
  rw [hfun, planarRealPartial_const_mul,
    planarRealPartial_add
      (f := fun z : ℝ² ↦ ((3 - 4 * ν) * (if i = l then 1 else 0)) * Real.log (1 / ‖z - x‖))
      (g := fun z : ℝ² ↦ ((z i - x i) / ‖z - x‖) * ((z l - x l) / ‖z - x‖))
      j (hd_log.const_mul _) ((hd_dir i).mul (hd_dir l)),
    planarRealPartial_const_mul, planarRealPartial_log_inv_planarDist_right hxy j,
    planarRealPartial_mul j (hd_dir i) (hd_dir l),
    planarRealPartial_planarDirCosine_right hxy j i,
    planarRealPartial_planarDirCosine_right hxy j l]
  field_simp [hr_ne]; ring

private lemma kelvin_col_voigtStress_eq {E ν : ℝ} (hE : E ≠ 0) (h1 : 1 + ν ≠ 0)
    (h2 : 1 - 2 * ν ≠ 0) (h3 : 1 - ν ≠ 0) {x y : ℝ²} (hxy : x ≠ y) (l : Fin 2) :
    let K := 1 / (4 * Real.pi * (1 - ν))
    let r := ‖y - x‖
    (planeStrainVoigtStress E ν
        (kelvinDisplacementField (shearModulus E ν) ν x (planarRealBasis l)) y 0 =
      K / r ^ 4 * ((if l = 0 then 1 else 0) * (-(1 - 2 * ν) * (y 0 - x 0) * r ^ 2 -
        2 * (y 0 - x 0) ^ 3) +
        (if l = 1 then 1 else 0) * ((1 - 2 * ν) * (y 1 - x 1) * r ^ 2 -
          2 * (y 0 - x 0) ^ 2 * (y 1 - x 1)))) ∧
    (planeStrainVoigtStress E ν
        (kelvinDisplacementField (shearModulus E ν) ν x (planarRealBasis l)) y 1 =
      K / r ^ 4 * ((if l = 0 then 1 else 0) * ((1 - 2 * ν) * (y 0 - x 0) * r ^ 2 -
        2 * (y 0 - x 0) * (y 1 - x 1) ^ 2) +
        (if l = 1 then 1 else 0) * (-(1 - 2 * ν) * (y 1 - x 1) * r ^ 2 -
          2 * (y 1 - x 1) ^ 3))) ∧
    (planeStrainVoigtStress E ν
        (kelvinDisplacementField (shearModulus E ν) ν x (planarRealBasis l)) y 2 =
      K / r ^ 4 * ((if l = 0 then 1 else 0) * (-(1 - 2 * ν) * (y 1 - x 1) * r ^ 2 -
        2 * (y 0 - x 0) ^ 2 * (y 1 - x 1)) +
        (if l = 1 then 1 else 0) * (-(1 - 2 * ν) * (y 0 - x 0) * r ^ 2 -
          2 * (y 0 - x 0) * (y 1 - x 1) ^ 2))) := by
  have hr_ne : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy.symm)
  have hG_ne : shearModulus E ν ≠ 0 := by
    rw [shearModulus_def]; exact div_ne_zero hE (mul_ne_zero two_ne_zero h1)
  have hcol (m i : Fin 2) :
      (fun z : ℝ² ↦ kelvinDisplacementField (shearModulus E ν) ν x (planarRealBasis m) z i) =
        fun z ↦ kelvinDisplacementKernel (shearModulus E ν) ν x z i m := by
    ext z; fin_cases m <;> simp [kelvinDisplacementField_apply, planarRealBasis_apply]
  have hr2 : ‖y - x‖ ^ 2 = (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 := planarDistSq_eq x y
  have hr2_ne : (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 ≠ 0 := by
    rw [← hr2]; exact pow_ne_zero 2 hr_ne
  have hr4 : ‖y - x‖ ^ 4 = ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2) ^ 2 := by
    rw [show ‖y - x‖ ^ 4 = (‖y - x‖ ^ 2) ^ 2 by ring, hr2]
  have h2' : 1 - ν * 2 ≠ 0 := by rwa [mul_comm]
  fin_cases l <;>
    (refine ⟨?_, ?_, ?_⟩ <;>
      (simp only [planeStrainVoigtStress_def, planeStrainConstitutiveMatrix_def,
         Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul,
         Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
         Matrix.head_cons, Matrix.tail_cons, planeStrainVoigtOp_zero_apply,
         planeStrainVoigtOp_one_apply, planeStrainVoigtOp_two_apply, hcol,
         planarRealPartial_kelvinDisplacementKernel_right _ ν hxy, hr4, hr2,
         Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero];
       rw [shearModulus_def];
       field_simp [hE, h1, h2, h2', h3, hr2_ne]; ring))

private lemma planarRealPartial_kelvin_stress_aux {x y : ℝ²} (hxy : x ≠ y) (j : Fin 2)
    (a b c d : ℝ) :
    planarRealPartial j
      (fun z : ℝ² ↦ (1 / ‖z - x‖ ^ 4) *
        (a * (z 0 - x 0) * ‖z - x‖ ^ 2 + b * (z 1 - x 1) * ‖z - x‖ ^ 2 +
          c * (z 0 - x 0) ^ 3 + d * (z 0 - x 0) ^ 2 * (z 1 - x 1))) y =
      (1 / ‖y - x‖ ^ 6) *
        ((a * (if j = 0 then 1 else 0) + b * (if j = 1 then 1 else 0)) * ‖y - x‖ ^ 4 +
          (3 * c * (y 0 - x 0) ^ 2 * (if j = 0 then 1 else 0) +
            d * (2 * (y 0 - x 0) * (y 1 - x 1) * (if j = 0 then 1 else 0) +
              (y 0 - x 0) ^ 2 * (if j = 1 then 1 else 0)) -
            2 * (a * (y 0 - x 0) + b * (y 1 - x 1)) * (y j - x j)) * ‖y - x‖ ^ 2 -
          4 * (c * (y 0 - x 0) ^ 3 + d * (y 0 - x 0) ^ 2 * (y 1 - x 1)) * (y j - x j)) := by
  have hr_ne : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy.symm)
  have hd_r : DifferentiableAt ℝ (fun z : ℝ² ↦ ‖z - x‖) y :=
    (contDiffAt_planarDist_right (n := 1) hxy).differentiableAt one_ne_zero
  have hd_c (k : Fin 2) : DifferentiableAt ℝ (fun z : ℝ² ↦ z k - x k) y :=
    (EuclideanSpace.proj k : ℝ² →L[ℝ] ℝ).differentiableAt.sub (differentiableAt_const _)
  have hd_r2 : DifferentiableAt ℝ (fun z : ℝ² ↦ ‖z - x‖ ^ 2) y := hd_r.pow 2
  have hp_r2 : planarRealPartial j (fun z : ℝ² ↦ ‖z - x‖ ^ 2) y = 2 * (y j - x j) := by
    have hfun : (fun z : ℝ² ↦ ‖z - x‖ ^ 2) = fun z ↦ ‖z - x‖ * ‖z - x‖ := funext fun _ ↦ sq _
    rw [hfun, planarRealPartial_mul j hd_r hd_r, planarRealPartial_planarDist_right hxy j]
    field_simp [hr_ne]; ring
  have hd_r4 : DifferentiableAt ℝ (fun z : ℝ² ↦ ‖z - x‖ ^ 4) y := hd_r.pow 4
  have hp_r4 : planarRealPartial j (fun z : ℝ² ↦ ‖z - x‖ ^ 4) y =
      4 * ‖y - x‖ ^ 2 * (y j - x j) := by
    have hfun : (fun z : ℝ² ↦ ‖z - x‖ ^ 4) = fun z ↦ ‖z - x‖ ^ 2 * ‖z - x‖ ^ 2 := by
      ext z; ring
    rw [hfun, planarRealPartial_mul j hd_r2 hd_r2, hp_r2]; ring
  have hinv_fderiv : HasFDerivAt (fun z : ℝ² ↦ (‖z - x‖ ^ 4)⁻¹)
      ((-((‖y - x‖ ^ 4) ^ 2)⁻¹) • fderiv ℝ (fun z : ℝ² ↦ ‖z - x‖ ^ 4) y) y :=
    (hasDerivAt_inv (pow_ne_zero 4 hr_ne)).comp_hasFDerivAt y hd_r4.hasFDerivAt
  have hp_inv : planarRealPartial j (fun z : ℝ² ↦ (‖z - x‖ ^ 4)⁻¹) y =
      -4 * (y j - x j) / ‖y - x‖ ^ 6 := by
    rw [hasFDerivAt_planarRealPartial hinv_fderiv j, smul_apply, smul_eq_mul,
      ← planarRealPartial_def, hp_r4]
    field_simp [hr_ne]
  have hd_c0_3 : DifferentiableAt ℝ (fun z : ℝ² ↦ (z 0 - x 0) ^ 3) y := (hd_c 0).pow 3
  have hp_c0_3 : planarRealPartial j (fun z : ℝ² ↦ (z 0 - x 0) ^ 3) y =
      3 * (y 0 - x 0) ^ 2 * (if j = 0 then 1 else 0) := by
    have hfun : (fun z : ℝ² ↦ (z 0 - x 0) ^ 3) =
        fun z ↦ (z 0 - x 0) * ((z 0 - x 0) * (z 0 - x 0)) := by ext z; ring
    rw [hfun,
      planarRealPartial_mul (f := fun z : ℝ² ↦ z 0 - x 0)
        (g := fun z : ℝ² ↦ (z 0 - x 0) * (z 0 - x 0)) j (hd_c 0) ((hd_c 0).mul (hd_c 0)),
      planarRealPartial_mul (f := fun z : ℝ² ↦ z 0 - x 0) (g := fun z : ℝ² ↦ z 0 - x 0)
        j (hd_c 0) (hd_c 0),
      planarRealPartial_planarCoord_sub]
    fin_cases j <;> simp; ring
  have hd_c0_2 : DifferentiableAt ℝ (fun z : ℝ² ↦ (z 0 - x 0) ^ 2) y := (hd_c 0).pow 2
  have hp_c0_2 : planarRealPartial j (fun z : ℝ² ↦ (z 0 - x 0) ^ 2) y =
      2 * (y 0 - x 0) * (if j = 0 then 1 else 0) := by
    have hfun : (fun z : ℝ² ↦ (z 0 - x 0) ^ 2) = fun z ↦ (z 0 - x 0) * (z 0 - x 0) :=
      funext fun _ ↦ sq _
    rw [hfun, planarRealPartial_mul (f := fun z : ℝ² ↦ z 0 - x 0) (g := fun z : ℝ² ↦ z 0 - x 0)
        j (hd_c 0) (hd_c 0),
      planarRealPartial_planarCoord_sub]
    fin_cases j <;> simp; ring
  have hd_poly : DifferentiableAt ℝ
      (fun z : ℝ² ↦ a * (z 0 - x 0) * ‖z - x‖ ^ 2 + b * (z 1 - x 1) * ‖z - x‖ ^ 2 +
        c * (z 0 - x 0) ^ 3 + d * (z 0 - x 0) ^ 2 * (z 1 - x 1)) y :=
    (((((hd_c 0).const_mul a).mul hd_r2).add (((hd_c 1).const_mul b).mul hd_r2)).add
      (hd_c0_3.const_mul c)).add ((hd_c0_2.const_mul d).mul (hd_c 1))
  have hrewrite : (fun z : ℝ² ↦ (1 / ‖z - x‖ ^ 4) *
      (a * (z 0 - x 0) * ‖z - x‖ ^ 2 + b * (z 1 - x 1) * ‖z - x‖ ^ 2 +
        c * (z 0 - x 0) ^ 3 + d * (z 0 - x 0) ^ 2 * (z 1 - x 1))) =
      fun z : ℝ² ↦ (‖z - x‖ ^ 4)⁻¹ *
        (a * (z 0 - x 0) * ‖z - x‖ ^ 2 + b * (z 1 - x 1) * ‖z - x‖ ^ 2 +
          c * (z 0 - x 0) ^ 3 + d * (z 0 - x 0) ^ 2 * (z 1 - x 1)) := by
    ext z; rw [one_div]
  rw [hrewrite,
    planarRealPartial_mul (f := fun z : ℝ² ↦ (‖z - x‖ ^ 4)⁻¹)
      (g := fun z : ℝ² ↦ a * (z 0 - x 0) * ‖z - x‖ ^ 2 + b * (z 1 - x 1) * ‖z - x‖ ^ 2 +
        c * (z 0 - x 0) ^ 3 + d * (z 0 - x 0) ^ 2 * (z 1 - x 1))
      j hinv_fderiv.differentiableAt hd_poly,
    hp_inv,
    planarRealPartial_add
      (f := fun z : ℝ² ↦ a * (z 0 - x 0) * ‖z - x‖ ^ 2 + b * (z 1 - x 1) * ‖z - x‖ ^ 2 +
        c * (z 0 - x 0) ^ 3)
      (g := fun z : ℝ² ↦ d * (z 0 - x 0) ^ 2 * (z 1 - x 1))
      j (((((hd_c 0).const_mul a).mul hd_r2).add
        (((hd_c 1).const_mul b).mul hd_r2)).add (hd_c0_3.const_mul c))
      ((hd_c0_2.const_mul d).mul (hd_c 1)),
    planarRealPartial_add
      (f := fun z : ℝ² ↦ a * (z 0 - x 0) * ‖z - x‖ ^ 2 + b * (z 1 - x 1) * ‖z - x‖ ^ 2)
      (g := fun z : ℝ² ↦ c * (z 0 - x 0) ^ 3)
      j ((((hd_c 0).const_mul a).mul hd_r2).add
        (((hd_c 1).const_mul b).mul hd_r2)) (hd_c0_3.const_mul c),
    planarRealPartial_add
      (f := fun z : ℝ² ↦ a * (z 0 - x 0) * ‖z - x‖ ^ 2)
      (g := fun z : ℝ² ↦ b * (z 1 - x 1) * ‖z - x‖ ^ 2)
      j (((hd_c 0).const_mul a).mul hd_r2) (((hd_c 1).const_mul b).mul hd_r2),
    planarRealPartial_mul (f := fun z : ℝ² ↦ a * (z 0 - x 0)) (g := fun z : ℝ² ↦ ‖z - x‖ ^ 2)
      j ((hd_c 0).const_mul a) hd_r2,
    planarRealPartial_mul (f := fun z : ℝ² ↦ b * (z 1 - x 1)) (g := fun z : ℝ² ↦ ‖z - x‖ ^ 2)
      j ((hd_c 1).const_mul b) hd_r2,
    planarRealPartial_mul (f := fun z : ℝ² ↦ d * (z 0 - x 0) ^ 2) (g := fun z : ℝ² ↦ z 1 - x 1)
      j (hd_c0_2.const_mul d) (hd_c 1),
    planarRealPartial_const_mul, planarRealPartial_const_mul, planarRealPartial_const_mul,
    planarRealPartial_const_mul, planarRealPartial_planarCoord_sub,
    planarRealPartial_planarCoord_sub, hp_r2, hp_c0_3, hp_c0_2]
  fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one,
    one_ne_zero] <;> (field_simp [hr_ne]; ring)

private lemma planarRealPartial_kelvin_stress_aux' {x y : ℝ²} (hxy : x ≠ y) (j : Fin 2)
    (a b c d : ℝ) :
    planarRealPartial j
      (fun z : ℝ² ↦ (1 / ‖z - x‖ ^ 4) *
        (a * (z 0 - x 0) * ‖z - x‖ ^ 2 + b * (z 1 - x 1) * ‖z - x‖ ^ 2 +
          c * (z 0 - x 0) * (z 1 - x 1) ^ 2 + d * (z 1 - x 1) ^ 3)) y =
      (1 / ‖y - x‖ ^ 6) *
        ((a * (if j = 0 then 1 else 0) + b * (if j = 1 then 1 else 0)) * ‖y - x‖ ^ 4 +
          (c * ((if j = 0 then 1 else 0) * (y 1 - x 1) ^ 2 +
              2 * (y 0 - x 0) * (y 1 - x 1) * (if j = 1 then 1 else 0)) +
            3 * d * (y 1 - x 1) ^ 2 * (if j = 1 then 1 else 0) -
            2 * (a * (y 0 - x 0) + b * (y 1 - x 1)) * (y j - x j)) * ‖y - x‖ ^ 2 -
          4 * (c * (y 0 - x 0) * (y 1 - x 1) ^ 2 + d * (y 1 - x 1) ^ 3) * (y j - x j)) := by
  have hr_ne : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy.symm)
  have hd_r : DifferentiableAt ℝ (fun z : ℝ² ↦ ‖z - x‖) y :=
    (contDiffAt_planarDist_right (n := 1) hxy).differentiableAt one_ne_zero
  have hd_c (k : Fin 2) : DifferentiableAt ℝ (fun z : ℝ² ↦ z k - x k) y :=
    (EuclideanSpace.proj k : ℝ² →L[ℝ] ℝ).differentiableAt.sub (differentiableAt_const _)
  have hd_r2 : DifferentiableAt ℝ (fun z : ℝ² ↦ ‖z - x‖ ^ 2) y := hd_r.pow 2
  have hp_r2 : planarRealPartial j (fun z : ℝ² ↦ ‖z - x‖ ^ 2) y = 2 * (y j - x j) := by
    have hfun : (fun z : ℝ² ↦ ‖z - x‖ ^ 2) = fun z ↦ ‖z - x‖ * ‖z - x‖ := funext fun _ ↦ sq _
    rw [hfun, planarRealPartial_mul j hd_r hd_r, planarRealPartial_planarDist_right hxy j]
    field_simp [hr_ne]; ring
  have hd_r4 : DifferentiableAt ℝ (fun z : ℝ² ↦ ‖z - x‖ ^ 4) y := hd_r.pow 4
  have hp_r4 : planarRealPartial j (fun z : ℝ² ↦ ‖z - x‖ ^ 4) y =
      4 * ‖y - x‖ ^ 2 * (y j - x j) := by
    have hfun : (fun z : ℝ² ↦ ‖z - x‖ ^ 4) = fun z ↦ ‖z - x‖ ^ 2 * ‖z - x‖ ^ 2 := by
      ext z; ring
    rw [hfun, planarRealPartial_mul j hd_r2 hd_r2, hp_r2]; ring
  have hinv_fderiv : HasFDerivAt (fun z : ℝ² ↦ (‖z - x‖ ^ 4)⁻¹)
      ((-((‖y - x‖ ^ 4) ^ 2)⁻¹) • fderiv ℝ (fun z : ℝ² ↦ ‖z - x‖ ^ 4) y) y :=
    (hasDerivAt_inv (pow_ne_zero 4 hr_ne)).comp_hasFDerivAt y hd_r4.hasFDerivAt
  have hp_inv : planarRealPartial j (fun z : ℝ² ↦ (‖z - x‖ ^ 4)⁻¹) y =
      -4 * (y j - x j) / ‖y - x‖ ^ 6 := by
    rw [hasFDerivAt_planarRealPartial hinv_fderiv j, smul_apply, smul_eq_mul,
      ← planarRealPartial_def, hp_r4]
    field_simp [hr_ne]
  have hd_c1_3 : DifferentiableAt ℝ (fun z : ℝ² ↦ (z 1 - x 1) ^ 3) y := (hd_c 1).pow 3
  have hp_c1_3 : planarRealPartial j (fun z : ℝ² ↦ (z 1 - x 1) ^ 3) y =
      3 * (y 1 - x 1) ^ 2 * (if j = 1 then 1 else 0) := by
    have hfun : (fun z : ℝ² ↦ (z 1 - x 1) ^ 3) =
        fun z ↦ (z 1 - x 1) * ((z 1 - x 1) * (z 1 - x 1)) := by ext z; ring
    rw [hfun,
      planarRealPartial_mul (f := fun z : ℝ² ↦ z 1 - x 1)
        (g := fun z : ℝ² ↦ (z 1 - x 1) * (z 1 - x 1)) j (hd_c 1) ((hd_c 1).mul (hd_c 1)),
      planarRealPartial_mul (f := fun z : ℝ² ↦ z 1 - x 1) (g := fun z : ℝ² ↦ z 1 - x 1)
        j (hd_c 1) (hd_c 1),
      planarRealPartial_planarCoord_sub]
    fin_cases j <;> simp; ring
  have hd_c1_2 : DifferentiableAt ℝ (fun z : ℝ² ↦ (z 1 - x 1) ^ 2) y := (hd_c 1).pow 2
  have hp_c1_2 : planarRealPartial j (fun z : ℝ² ↦ (z 1 - x 1) ^ 2) y =
      2 * (y 1 - x 1) * (if j = 1 then 1 else 0) := by
    have hfun : (fun z : ℝ² ↦ (z 1 - x 1) ^ 2) = fun z ↦ (z 1 - x 1) * (z 1 - x 1) :=
      funext fun _ ↦ sq _
    rw [hfun, planarRealPartial_mul (f := fun z : ℝ² ↦ z 1 - x 1) (g := fun z : ℝ² ↦ z 1 - x 1)
        j (hd_c 1) (hd_c 1),
      planarRealPartial_planarCoord_sub]
    fin_cases j <;> simp; ring
  have hd_poly : DifferentiableAt ℝ
      (fun z : ℝ² ↦ a * (z 0 - x 0) * ‖z - x‖ ^ 2 + b * (z 1 - x 1) * ‖z - x‖ ^ 2 +
        c * (z 0 - x 0) * (z 1 - x 1) ^ 2 + d * (z 1 - x 1) ^ 3) y :=
    (((((hd_c 0).const_mul a).mul hd_r2).add (((hd_c 1).const_mul b).mul hd_r2)).add
      (((hd_c 0).const_mul c).mul hd_c1_2)).add (hd_c1_3.const_mul d)
  have hrewrite : (fun z : ℝ² ↦ (1 / ‖z - x‖ ^ 4) *
      (a * (z 0 - x 0) * ‖z - x‖ ^ 2 + b * (z 1 - x 1) * ‖z - x‖ ^ 2 +
        c * (z 0 - x 0) * (z 1 - x 1) ^ 2 + d * (z 1 - x 1) ^ 3)) =
      fun z : ℝ² ↦ (‖z - x‖ ^ 4)⁻¹ *
        (a * (z 0 - x 0) * ‖z - x‖ ^ 2 + b * (z 1 - x 1) * ‖z - x‖ ^ 2 +
          c * (z 0 - x 0) * (z 1 - x 1) ^ 2 + d * (z 1 - x 1) ^ 3) := by
    ext z; rw [one_div]
  rw [hrewrite,
    planarRealPartial_mul (f := fun z : ℝ² ↦ (‖z - x‖ ^ 4)⁻¹)
      (g := fun z : ℝ² ↦ a * (z 0 - x 0) * ‖z - x‖ ^ 2 + b * (z 1 - x 1) * ‖z - x‖ ^ 2 +
        c * (z 0 - x 0) * (z 1 - x 1) ^ 2 + d * (z 1 - x 1) ^ 3)
      j hinv_fderiv.differentiableAt hd_poly,
    hp_inv,
    planarRealPartial_add
      (f := fun z : ℝ² ↦ a * (z 0 - x 0) * ‖z - x‖ ^ 2 + b * (z 1 - x 1) * ‖z - x‖ ^ 2 +
        c * (z 0 - x 0) * (z 1 - x 1) ^ 2)
      (g := fun z : ℝ² ↦ d * (z 1 - x 1) ^ 3)
      j (((((hd_c 0).const_mul a).mul hd_r2).add
        (((hd_c 1).const_mul b).mul hd_r2)).add (((hd_c 0).const_mul c).mul hd_c1_2))
      (hd_c1_3.const_mul d),
    planarRealPartial_add
      (f := fun z : ℝ² ↦ a * (z 0 - x 0) * ‖z - x‖ ^ 2 + b * (z 1 - x 1) * ‖z - x‖ ^ 2)
      (g := fun z : ℝ² ↦ c * (z 0 - x 0) * (z 1 - x 1) ^ 2)
      j ((((hd_c 0).const_mul a).mul hd_r2).add
        (((hd_c 1).const_mul b).mul hd_r2)) (((hd_c 0).const_mul c).mul hd_c1_2),
    planarRealPartial_add
      (f := fun z : ℝ² ↦ a * (z 0 - x 0) * ‖z - x‖ ^ 2)
      (g := fun z : ℝ² ↦ b * (z 1 - x 1) * ‖z - x‖ ^ 2)
      j (((hd_c 0).const_mul a).mul hd_r2) (((hd_c 1).const_mul b).mul hd_r2),
    planarRealPartial_mul (f := fun z : ℝ² ↦ a * (z 0 - x 0)) (g := fun z : ℝ² ↦ ‖z - x‖ ^ 2)
      j ((hd_c 0).const_mul a) hd_r2,
    planarRealPartial_mul (f := fun z : ℝ² ↦ b * (z 1 - x 1)) (g := fun z : ℝ² ↦ ‖z - x‖ ^ 2)
      j ((hd_c 1).const_mul b) hd_r2,
    planarRealPartial_mul (f := fun z : ℝ² ↦ c * (z 0 - x 0)) (g := fun z : ℝ² ↦ (z 1 - x 1) ^ 2)
      j ((hd_c 0).const_mul c) hd_c1_2,
    planarRealPartial_const_mul, planarRealPartial_const_mul, planarRealPartial_const_mul,
    planarRealPartial_const_mul, planarRealPartial_planarCoord_sub,
    planarRealPartial_planarCoord_sub, hp_r2, hp_c1_3, hp_c1_2]
  fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one,
    one_ne_zero] <;> (field_simp [hr_ne]; ring)

private lemma planeStrainElasticOp_kelvin_basis_eq_zero {E ν : ℝ} (hE : E ≠ 0) (h1 : 1 + ν ≠ 0)
    (h2 : 1 - 2 * ν ≠ 0) (h3 : 1 - ν ≠ 0) {x y : ℝ²} (hxy : x ≠ y) (l : Fin 2) :
    planeStrainElasticOp E ν
      (kelvinDisplacementField (shearModulus E ν) ν x (planarRealBasis l)) y = 0 := by
  let u := kelvinDisplacementField (shearModulus E ν) ν x (planarRealBasis l)
  let K := 1 / (4 * Real.pi * (1 - ν))
  have hr_ne : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy.symm)
  have hnhds : {z : ℝ² | z ≠ x} ∈ 𝓝 y := isOpen_ne.mem_nhds hxy.symm
  have hs0 : (fun z : ℝ² ↦ planeStrainVoigtStress E ν u z 0) =ᶠ[𝓝 y] fun z ↦
      K * ((1 / ‖z - x‖ ^ 4) *
        (((if l = 0 then 1 else 0) * -(1 - 2 * ν)) * (z 0 - x 0) * ‖z - x‖ ^ 2 +
          ((if l = 1 then 1 else 0) * (1 - 2 * ν)) * (z 1 - x 1) * ‖z - x‖ ^ 2 +
          ((if l = 0 then 1 else 0) * -2) * (z 0 - x 0) ^ 3 +
          ((if l = 1 then 1 else 0) * -2) * (z 0 - x 0) ^ 2 * (z 1 - x 1))) := by
    filter_upwards [hnhds] with z hzx
    rw [(kelvin_col_voigtStress_eq hE h1 h2 h3 hzx.symm l).1]; dsimp [K]; ring
  have hs1 : (fun z : ℝ² ↦ planeStrainVoigtStress E ν u z 1) =ᶠ[𝓝 y] fun z ↦
      K * ((1 / ‖z - x‖ ^ 4) *
        (((if l = 0 then 1 else 0) * (1 - 2 * ν)) * (z 0 - x 0) * ‖z - x‖ ^ 2 +
          ((if l = 1 then 1 else 0) * -(1 - 2 * ν)) * (z 1 - x 1) * ‖z - x‖ ^ 2 +
          ((if l = 0 then 1 else 0) * -2) * (z 0 - x 0) * (z 1 - x 1) ^ 2 +
          ((if l = 1 then 1 else 0) * -2) * (z 1 - x 1) ^ 3)) := by
    filter_upwards [hnhds] with z hzx
    rw [(kelvin_col_voigtStress_eq hE h1 h2 h3 hzx.symm l).2.1]; dsimp [K]; ring
  have hs2a : (fun z : ℝ² ↦ planeStrainVoigtStress E ν u z 2) =ᶠ[𝓝 y] fun z ↦
      K * ((1 / ‖z - x‖ ^ 4) *
        (((if l = 1 then 1 else 0) * -(1 - 2 * ν)) * (z 0 - x 0) * ‖z - x‖ ^ 2 +
          ((if l = 0 then 1 else 0) * -(1 - 2 * ν)) * (z 1 - x 1) * ‖z - x‖ ^ 2 +
          ((if l = 0 then 1 else 0) * -2) * (z 0 - x 0) ^ 2 * (z 1 - x 1) +
          ((if l = 1 then 1 else 0) * -2) * (z 0 - x 0) ^ 2 * (z 1 - x 1) * 0 +
          ((if l = 1 then 1 else 0) * -2) * (z 0 - x 0) * (z 1 - x 1) ^ 2)) := by
    filter_upwards [hnhds] with z hzx
    rw [(kelvin_col_voigtStress_eq hE h1 h2 h3 hzx.symm l).2.2]; dsimp [K]; ring
  have hs2_1 : (fun z : ℝ² ↦ planeStrainVoigtStress E ν u z 2) =ᶠ[𝓝 y] fun z ↦
      K * ((1 / ‖z - x‖ ^ 4) *
        (((if l = 1 then 1 else 0) * -(1 - 2 * ν)) * (z 0 - x 0) * ‖z - x‖ ^ 2 +
          ((if l = 0 then 1 else 0) * -(1 - 2 * ν)) * (z 1 - x 1) * ‖z - x‖ ^ 2 +
          ((if l = 0 then 1 else 0) * -2) * (z 0 - x 0) ^ 2 * (z 1 - x 1) +
          ((if l = 1 then 1 else 0) * -2) * (z 0 - x 0) * (z 1 - x 1) ^ 2)) := by
    filter_upwards [hs2a] with z hz; rw [hz]; ring
  have hs2_0 : (fun z : ℝ² ↦ planeStrainVoigtStress E ν u z 2) =ᶠ[𝓝 y] fun z ↦
      K * ((1 / ‖z - x‖ ^ 4) *
        (((if l = 1 then 1 else 0) * -(1 - 2 * ν)) * (z 0 - x 0) * ‖z - x‖ ^ 2 +
          ((if l = 0 then 1 else 0) * -(1 - 2 * ν)) * (z 1 - x 1) * ‖z - x‖ ^ 2 +
          ((if l = 1 then 1 else 0) * -2) * (z 0 - x 0) * (z 1 - x 1) ^ 2 +
          ((if l = 0 then 1 else 0) * -2) * (z 0 - x 0) ^ 2 * (z 1 - x 1))) := by
    filter_upwards [hs2_1] with z hz; rw [hz]; ring
  have hr2 : ‖y - x‖ ^ 2 = (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 := planarDistSq_eq x y
  ext k; fin_cases k
  · change planeStrainElasticOp E ν u y 0 = 0
    simp only [planeStrainElasticOp_def, planeStressVoigtDivOp_zero_apply]
    rw [planarRealPartial_congr_nhds 0 hs0, planarRealPartial_congr_nhds 1 hs2_0,
      planarRealPartial_const_mul, planarRealPartial_const_mul,
      planarRealPartial_kelvin_stress_aux hxy 0]
    have h_s2_1 : planarRealPartial 1
        (fun z : ℝ² ↦ (1 / ‖z - x‖ ^ 4) *
          (((if l = 1 then 1 else 0) * -(1 - 2 * ν)) * (z 0 - x 0) * ‖z - x‖ ^ 2 +
            ((if l = 0 then 1 else 0) * -(1 - 2 * ν)) * (z 1 - x 1) * ‖z - x‖ ^ 2 +
            ((if l = 1 then 1 else 0) * -2) * (z 0 - x 0) * (z 1 - x 1) ^ 2 +
            ((if l = 0 then 1 else 0) * -2) * (z 0 - x 0) ^ 2 * (z 1 - x 1))) y =
        (1 / ‖y - x‖ ^ 6) *
          ((if l = 0 then 1 else 0) *
            (-(1 - 2 * ν) * ‖y - x‖ ^ 4 +
              (2 * (1 - 2 * ν) * (y 1 - x 1) ^ 2 - 2 * (y 0 - x 0) ^ 2) * ‖y - x‖ ^ 2 +
              8 * (y 0 - x 0) ^ 2 * (y 1 - x 1) ^ 2) +
           (if l = 1 then 1 else 0) *
            ((2 * (1 - 2 * ν) * (y 0 - x 0) * (y 1 - x 1) -
                4 * (y 0 - x 0) * (y 1 - x 1)) * ‖y - x‖ ^ 2 +
              8 * (y 0 - x 0) * (y 1 - x 1) ^ 3)) := by
      have hid : (fun z : ℝ² ↦ (1 / ‖z - x‖ ^ 4) *
          (((if l = 1 then 1 else 0) * -(1 - 2 * ν)) * (z 0 - x 0) * ‖z - x‖ ^ 2 +
            ((if l = 0 then 1 else 0) * -(1 - 2 * ν)) * (z 1 - x 1) * ‖z - x‖ ^ 2 +
            ((if l = 1 then 1 else 0) * -2) * (z 0 - x 0) * (z 1 - x 1) ^ 2 +
            ((if l = 0 then 1 else 0) * -2) * (z 0 - x 0) ^ 2 * (z 1 - x 1))) =
          fun z : ℝ² ↦ (1 / ‖z - x‖ ^ 4) *
            (((if l = 1 then 1 else 0) * -(1 - 2 * ν)) * (z 0 - x 0) * ‖z - x‖ ^ 2 +
              ((if l = 0 then 1 else 0) * (-(1 - 2 * ν) - 2)) * (z 1 - x 1) * ‖z - x‖ ^ 2 +
              ((if l = 1 then 1 else 0) * -2) * (z 0 - x 0) * (z 1 - x 1) ^ 2 +
              ((if l = 0 then 1 else 0) * 2) * (z 1 - x 1) ^ 3) := by
        ext z; have hz2 := planarDistSq_eq x z
        fin_cases l <;>
          simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one,
            one_ne_zero] <;>
          (congr 1; simp only [hz2]; ring)
      rw [hid, planarRealPartial_kelvin_stress_aux' hxy 1,
        show ‖y - x‖ ^ 4 = (‖y - x‖ ^ 2) ^ 2 by ring,
        show ‖y - x‖ ^ 6 = (‖y - x‖ ^ 2) ^ 3 by ring, hr2]
      fin_cases l <;>
        simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero] <;>
        (field_simp [hr_ne]; ring)
    rw [h_s2_1, show ‖y - x‖ ^ 4 = (‖y - x‖ ^ 2) ^ 2 by ring,
      show ‖y - x‖ ^ 6 = (‖y - x‖ ^ 2) ^ 3 by ring, hr2]
    fin_cases l <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero] <;>
      (field_simp [hr_ne]; ring)
  · change planeStrainElasticOp E ν u y 1 = 0
    simp only [planeStrainElasticOp_def, planeStressVoigtDivOp_one_apply]
    rw [planarRealPartial_congr_nhds 1 hs1, planarRealPartial_congr_nhds 0 hs2_1,
      planarRealPartial_const_mul, planarRealPartial_const_mul,
      planarRealPartial_kelvin_stress_aux' hxy 1]
    have hid : (fun z : ℝ² ↦ (1 / ‖z - x‖ ^ 4) *
        (((if l = 1 then 1 else 0) * -(1 - 2 * ν)) * (z 0 - x 0) * ‖z - x‖ ^ 2 +
          ((if l = 0 then 1 else 0) * -(1 - 2 * ν)) * (z 1 - x 1) * ‖z - x‖ ^ 2 +
          ((if l = 0 then 1 else 0) * -2) * (z 0 - x 0) ^ 2 * (z 1 - x 1) +
          ((if l = 1 then 1 else 0) * -2) * (z 0 - x 0) * (z 1 - x 1) ^ 2)) =
        fun z : ℝ² ↦ (1 / ‖z - x‖ ^ 4) *
          (((if l = 1 then 1 else 0) * (-(1 - 2 * ν) - 2)) * (z 0 - x 0) * ‖z - x‖ ^ 2 +
            ((if l = 0 then 1 else 0) * -(1 - 2 * ν)) * (z 1 - x 1) * ‖z - x‖ ^ 2 +
            ((if l = 1 then 1 else 0) * 2) * (z 0 - x 0) ^ 3 +
            ((if l = 0 then 1 else 0) * -2) * (z 0 - x 0) ^ 2 * (z 1 - x 1)) := by
      ext z; have hz2 := planarDistSq_eq x z
      fin_cases l <;>
        simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero] <;>
        (congr 1; simp only [hz2]; ring)
    rw [hid, planarRealPartial_kelvin_stress_aux hxy 0,
      show ‖y - x‖ ^ 4 = (‖y - x‖ ^ 2) ^ 2 by ring,
      show ‖y - x‖ ^ 6 = (‖y - x‖ ^ 2) ^ 3 by ring, hr2]
    fin_cases l <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero] <;>
      (field_simp [hr_ne]; ring)

/-- **Kelvin Fundamental Equilibrium Theorem**: away from the source point `x ≠ y`, the plane-strain
Kelvin displacement field $\mathbf{y} \mapsto U^*(\mathbf{x}, \mathbf{y})\mathbf{f}$ satisfies
the homogeneous Navier–Cauchy equilibrium equation
$L^T c(E, \nu) L (U^*(\mathbf{x}, \cdot)\mathbf{f}) = 0$. -/
theorem planeStrainElasticOp_kelvinDisplacementField_eq_zero {E ν : ℝ} (hE : E ≠ 0)
    (h1 : 1 + ν ≠ 0) (h2 : 1 - 2 * ν ≠ 0) (h3 : 1 - ν ≠ 0) {x y : ℝ²} (hxy : x ≠ y)
    (f : ℝ²) :
    planeStrainElasticOp E ν (kelvinDisplacementField (shearModulus E ν) ν x f) y = 0 := by
  have hu₀ : ContDiffAt ℝ 2
      (f 0 • kelvinDisplacementField (shearModulus E ν) ν x (planarRealBasis 0)) y :=
    (contDiffAt_kelvinDisplacementField_right (n := 2) (shearModulus E ν) ν hxy
      (planarRealBasis 0)).const_smul (f 0)
  have hu₁ : ContDiffAt ℝ 2
      (f 1 • kelvinDisplacementField (shearModulus E ν) ν x (planarRealBasis 1)) y :=
    (contDiffAt_kelvinDisplacementField_right (n := 2) (shearModulus E ν) ν hxy
      (planarRealBasis 1)).const_smul (f 1)
  have hlin : kelvinDisplacementField (shearModulus E ν) ν x f =
      f 0 • kelvinDisplacementField (shearModulus E ν) ν x (planarRealBasis 0) +
        f 1 • kelvinDisplacementField (shearModulus E ν) ν x (planarRealBasis 1) := by
    ext z i; simp [kelvinDisplacementField_apply, planarRealBasis_apply]; ring
  rw [hlin, planeStrainElasticOp_add hu₀ hu₁,
    planeStrainElasticOp_smul, planeStrainElasticOp_smul,
    planeStrainElasticOp_kelvin_basis_eq_zero hE h1 h2 h3 hxy 0,
    planeStrainElasticOp_kelvin_basis_eq_zero hE h1 h2 h3 hxy 1]
  simp

/-! ### Section 3: 2D Kelvin Traction Fundamental Solution $T^*$ (Eq. 6) and Exact Traction -/

/-- Two-dimensional plane-strain Kelvin traction fundamental solution tensor
$T^*_{il}(\mathbf{x}, \mathbf{y}; \mathbf{n}) = -\frac{1}{4\pi(1-\nu)r}
\left\{\frac{\partial r}{\partial n}\left[(1-2\nu)\delta_{il} + 2r_{,i}r_{,l}\right] +
(1-2\nu)(r_{,i}n_l - r_{,l}n_i)\right\}$,
with $r = \|\mathbf{y} - \mathbf{x}\|$, $r_{,i} = (y_i - x_i)/r$, and
$\frac{\partial r}{\partial n} = r_{,0} n_0 + r_{,1} n_1$. -/
def kelvinTractionKernel (ν : ℝ) (x y n : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ :=
  let r := ‖y - x‖
  let drdn := ((y 0 - x 0) / r) * n 0 + ((y 1 - x 1) / r) * n 1
  Matrix.of fun i l ↦
    -(1 / (4 * Real.pi * (1 - ν) * r)) *
      (drdn * ((1 - 2 * ν) * (if i = l then 1 else 0) +
          2 * ((y i - x i) / r) * ((y l - x l) / r)) +
        (1 - 2 * ν) * (((y i - x i) / r) * n l - ((y l - x l) / r) * n i))
/-- Unfolds `kelvinTractionKernel`. -/
theorem kelvinTractionKernel_def (ν : ℝ) (x y n : ℝ²) :
    kelvinTractionKernel ν x y n =
      let r := ‖y - x‖
      let drdn := ((y 0 - x 0) / r) * n 0 + ((y 1 - x 1) / r) * n 1
      Matrix.of fun i l ↦
        -(1 / (4 * Real.pi * (1 - ν) * r)) *
          (drdn * ((1 - 2 * ν) * (if i = l then 1 else 0) +
              2 * ((y i - x i) / r) * ((y l - x l) / r)) +
            (1 - 2 * ν) * (((y i - x i) / r) * n l - ((y l - x l) / r) * n i)) := by rfl
@[simp, grind =] theorem kelvinTractionKernel_apply (ν : ℝ) (x y n : ℝ²) (i l : Fin 2) :
    kelvinTractionKernel ν x y n i l =
      -(1 / (4 * Real.pi * (1 - ν) * ‖y - x‖)) *
        ((((y 0 - x 0) / ‖y - x‖) * n 0 + ((y 1 - x 1) / ‖y - x‖) * n 1) *
            ((1 - 2 * ν) * (if i = l then 1 else 0) +
              2 * ((y i - x i) / ‖y - x‖) * ((y l - x l) / ‖y - x‖)) +
          (1 - 2 * ν) * (((y i - x i) / ‖y - x‖) * n l - ((y l - x l) / ‖y - x‖) * n i)) := by rfl

/-- Away from `x ≠ y`, every entry `z ↦ kelvinTractionKernel ν x z n i l` is $C^m$ at `y`. -/
theorem contDiffAt_kelvinTractionKernel_right {m : ℕ∞ω} (ν : ℝ) {x y : ℝ²} (hxy : x ≠ y)
    (n : ℝ²) (i l : Fin 2) :
    ContDiffAt ℝ m (fun z : ℝ² ↦ kelvinTractionKernel ν x z n i l) y := by
  have hr_ne : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy.symm)
  have hpre : ContDiffAt ℝ m (fun z : ℝ² ↦ -(1 / (4 * Real.pi * (1 - ν) * ‖z - x‖))) y := by
    have hfun : (fun z : ℝ² ↦ -(1 / (4 * Real.pi * (1 - ν) * ‖z - x‖))) =
        fun z ↦ -(1 / (4 * Real.pi * (1 - ν)) / ‖z - x‖) := by
      ext z; rw [div_mul_eq_div_div]
    rw [hfun]; exact (contDiffAt_const.div (contDiffAt_planarDist_right hxy) hr_ne).neg
  have hc0 := contDiffAt_planarDirCosine_right (n := m) hxy 0
  have hc1 := contDiffAt_planarDirCosine_right (n := m) hxy 1
  have hci := contDiffAt_planarDirCosine_right (n := m) hxy i
  have hcl := contDiffAt_planarDirCosine_right (n := m) hxy l
  have hfun : (fun z : ℝ² ↦ kelvinTractionKernel ν x z n i l) = fun z ↦
      (-(1 / (4 * Real.pi * (1 - ν) * ‖z - x‖))) *
        ((((z 0 - x 0) / ‖z - x‖) * n 0 + ((z 1 - x 1) / ‖z - x‖) * n 1) *
            ((1 - 2 * ν) * (if i = l then 1 else 0) +
              2 * ((z i - x i) / ‖z - x‖) * ((z l - x l) / ‖z - x‖)) +
          (1 - 2 * ν) * (((z i - x i) / ‖z - x‖) * n l - ((z l - x l) / ‖z - x‖) * n i)) := by
    ext z; exact kelvinTractionKernel_apply ν x z n i l
  rw [hfun]
  exact hpre.mul ((((hc0.mul contDiffAt_const).add (hc1.mul contDiffAt_const)).mul
    (contDiffAt_const.add ((contDiffAt_const.mul hci).mul hcl))).add
    (contDiffAt_const.mul ((hci.mul contDiffAt_const).sub (hcl.mul contDiffAt_const))))

/-- Spatial antisymmetry $T^*(\mathbf{y}, \mathbf{x}; \mathbf{n}) =
-T^*(\mathbf{x}, \mathbf{y}; \mathbf{n})$. -/
theorem kelvinTractionKernel_symm_points (ν : ℝ) (x y n : ℝ²) :
    kelvinTractionKernel ν y x n = -kelvinTractionKernel ν x y n := by
  ext i l
  simp only [kelvinTractionKernel_apply, Matrix.neg_apply, norm_sub_rev x y]
  have h0 : x 0 - y 0 = -(y 0 - x 0) := (neg_sub (y 0) (x 0)).symm
  have h1 : x 1 - y 1 = -(y 1 - x 1) := (neg_sub (y 1) (x 1)).symm
  have hi : x i - y i = -(y i - x i) := (neg_sub (y i) (x i)).symm
  have hl : x l - y l = -(y l - x l) := (neg_sub (y l) (x l)).symm
  rw [h0, h1, hi, hl]; ring

/-- Dilation scaling law $T^*(s\mathbf{x}, s\mathbf{y}; \mathbf{n}) =
s^{-1} T^*(\mathbf{x}, \mathbf{y}; \mathbf{n})$ for $s > 0$. -/
theorem kelvinTractionKernel_smul_points {s : ℝ} (hs : 0 < s) (ν : ℝ) (x y n : ℝ²) :
    kelvinTractionKernel ν (s • x) (s • y) n = s⁻¹ • kelvinTractionKernel ν x y n := by
  have hnorm : ‖s • y - s • x‖ = s * ‖y - x‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs.le]
  have hdir (k : Fin 2) : (s * y k - s * x k) / (s * ‖y - x‖) = (y k - x k) / ‖y - x‖ := by
    rw [← mul_sub, mul_div_mul_left _ _ hs.ne']
  ext i l
  simp only [kelvinTractionKernel_apply, hnorm, PiLp.smul_apply, smul_eq_mul, hdir,
    Matrix.smul_apply]
  field_simp [hs.ne']

/-- **Exact Kelvin Traction Theorem**: away from the source point `x ≠ y`, the boundary traction
$\sigma(U^*(\mathbf{x}, \cdot)\mathbf{f})(\mathbf{y})\mathbf{n}$ equals
$T^*(\mathbf{x}, \mathbf{y}; \mathbf{n})\mathbf{f}$. -/
theorem realBoundaryTraction_kelvinDisplacementField_eq {E ν : ℝ} (hE : E ≠ 0) (h1 : 1 + ν ≠ 0)
    (h2 : 1 - 2 * ν ≠ 0) (h3 : 1 - ν ≠ 0) {x y : ℝ²} (hxy : x ≠ y) (f n : ℝ²) :
    realBoundaryTraction (shearModulus E ν) ν n
        (kelvinDisplacementField (shearModulus E ν) ν x f) y =
      WithLp.toLp 2 ((kelvinTractionKernel ν x y n).mulVec (WithLp.ofLp f)) := by
  have hr_ne : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy.symm)
  have hr2 : ‖y - x‖ ^ 2 = (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 := planarDistSq_eq x y
  have hbasis (l : Fin 2) (i : Fin 2) :
      realBoundaryTraction (shearModulus E ν) ν n
          (kelvinDisplacementField (shearModulus E ν) ν x (planarRealBasis l)) y i =
        kelvinTractionKernel ν x y n i l := by
    rw [realBoundaryTraction_apply, realCauchyStress_shearModulus_eq_voigtStress h1 h2]
    fin_cases i <;> fin_cases l
    · simp only [Fin.isValue, Fin.zero_eta, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, kelvinTractionKernel_apply, ↓reduceIte]
      rw [(kelvin_col_voigtStress_eq hE h1 h2 h3 hxy 0).1,
        (kelvin_col_voigtStress_eq hE h1 h2 h3 hxy 0).2.2]
      simp only [↓reduceIte, zero_ne_one]
      field_simp [h3, hr_ne]; simp only [hr2]; ring
    · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, kelvinTractionKernel_apply, ↓reduceIte, zero_ne_one]
      rw [(kelvin_col_voigtStress_eq hE h1 h2 h3 hxy 1).1,
        (kelvin_col_voigtStress_eq hE h1 h2 h3 hxy 1).2.2]
      simp only [↓reduceIte, one_ne_zero]
      field_simp [h3, hr_ne]; simp only [hr2]; ring
    · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, kelvinTractionKernel_apply, ↓reduceIte, one_ne_zero]
      rw [(kelvin_col_voigtStress_eq hE h1 h2 h3 hxy 0).2.2,
        (kelvin_col_voigtStress_eq hE h1 h2 h3 hxy 0).2.1]
      simp only [↓reduceIte, zero_ne_one]
      field_simp [h3, hr_ne]; simp only [hr2]; ring
    · simp only [Fin.isValue, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, kelvinTractionKernel_apply, ↓reduceIte]
      rw [(kelvin_col_voigtStress_eq hE h1 h2 h3 hxy 1).2.2,
        (kelvin_col_voigtStress_eq hE h1 h2 h3 hxy 1).2.1]
      simp only [↓reduceIte, one_ne_zero]
      field_simp [h3, hr_ne]; simp only [hr2]; ring
  let u₀ := kelvinDisplacementField (shearModulus E ν) ν x (planarRealBasis 0)
  let u₁ := kelvinDisplacementField (shearModulus E ν) ν x (planarRealBasis 1)
  have hlin : kelvinDisplacementField (shearModulus E ν) ν x f = f 0 • u₀ + f 1 • u₁ := by
    ext z i; simp [u₀, u₁, kelvinDisplacementField_apply, planarRealBasis_apply]; ring
  have hd (l : Fin 2) (i : Fin 2) :
      DifferentiableAt ℝ
        (fun z ↦ kelvinDisplacementField (shearModulus E ν) ν x (planarRealBasis l) z i) y :=
    contDiffAt_planarCoord (contDiffAt_kelvinDisplacementField_right (n := 1) _ ν hxy _) i
      |>.differentiableAt one_ne_zero
  ext i
  rw [hlin]
  simp only [realBoundaryTraction_apply, realCauchyStress_apply, planarRealVecDiv_def,
    realStrainTensor_apply, Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ← hbasis 0 i, ← hbasis 1 i]
  rw [planarRealPartial_add 0 ((hd 0 0).const_mul _) ((hd 1 0).const_mul _),
    planarRealPartial_add 1 ((hd 0 1).const_mul _) ((hd 1 1).const_mul _),
    planarRealPartial_add 0 ((hd 0 i).const_mul _) ((hd 1 i).const_mul _),
    planarRealPartial_add 1 ((hd 0 i).const_mul _) ((hd 1 i).const_mul _),
    planarRealPartial_add i ((hd 0 0).const_mul _) ((hd 1 0).const_mul _),
    planarRealPartial_add i ((hd 0 1).const_mul _) ((hd 1 1).const_mul _),
    planarRealPartial_const_mul, planarRealPartial_const_mul, planarRealPartial_const_mul,
    planarRealPartial_const_mul, planarRealPartial_const_mul, planarRealPartial_const_mul,
    planarRealPartial_const_mul, planarRealPartial_const_mul, planarRealPartial_const_mul,
    planarRealPartial_const_mul, planarRealPartial_const_mul, planarRealPartial_const_mul]
  fin_cases i <;> simp <;> ring

end Papers.arxiv_2602_23703
