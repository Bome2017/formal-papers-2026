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

public import Papers.arxiv_2602_23703.SomiglianaIdentity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Contour.Curve.Circle.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Circle

/-!
# Dirichlet-Type Plane-Strain Green's Tensor and Closed-Form Disk Green's Function

Genuine plane-strain Dirichlet-type Green's tensor theory $G(\mathbf{x}, \mathbf{y}) =
U^*(\mathbf{x}, \mathbf{y}) - H(\mathbf{x}, \mathbf{y})$ (Eq. (7)), unconditional derivation of the
traction-free boundary integral representation $u(\mathbf{x}) = -\int_{\partial D}
T^G(\mathbf{x}, \mathbf{y})^T u(\mathbf{y})\,d\Gamma_{\mathbf{y}}$ (Eq. (8)) from Somigliana's
identity and Betti boundary reciprocity, a formal counterexample to untransposed traction
contraction on rigid rotations, and an explicit closed-form plane-strain Dirichlet Green's tensor on
Euclidean disks `Metric.ball x₀ R` (`arXiv:2602.23703v1`, Sections 3–4).

## Main declarations

* `Papers.arxiv_2602_23703.not_somigliana_untransposed_kelvinTractionKernel`.
* `Papers.arxiv_2602_23703.kernelColumnField`,
  `Papers.arxiv_2602_23703.correctorTractionKernel`,
  `Papers.arxiv_2602_23703.dirichletGreenTractionKernel`,
  `Papers.arxiv_2602_23703.IsDirichletGreenTensor`,
  `Papers.arxiv_2602_23703.IsDirichletGreenTensor.boundary_eq_zero`,
  `Papers.arxiv_2602_23703.IsDirichletGreenTensor.elasticOp_and_traction_eq`.
* `Papers.arxiv_2602_23703.somigliana_identity_of_isDirichletGreenTensor`,
  `Papers.arxiv_2602_23703.eq_neg_integral_traction_of_isDirichletGreenTensor`,
  `Papers.arxiv_2602_23703.eq_neg_integral_traction_of_isClassicalElasticDirichletSolution`.
* `Papers.arxiv_2602_23703.ballDirichletGreenCorrector`,
  `Papers.arxiv_2602_23703.ballDirichletGreenTensor`,
  `Papers.arxiv_2602_23703.isDirichletGreenTensor_ballDirichletGreenTensor`,
  `Papers.arxiv_2602_23703.isDirichletGreenTensor_ballDirichletGreenTensor_of_pos`,
  `Papers.arxiv_2602_23703.ball_dirichlet_green_representation`.

## Source correspondence

* Section 3 (Eqs. (7)–(8), lines 158–167) and Section 4 (line 171) of `arXiv:2602.23703v1`:
  - Dirichlet-type Green's tensor $G(\mathbf{x}, \mathbf{y}) = 0$ on $\partial D$ (Eq. (7)) and
    associated traction kernel $T^G = \sigma_{\mathbf{y}}(G)\mathbf{n}$:
    `IsDirichletGreenTensor`, `dirichletGreenTractionKernel`,
    `IsDirichletGreenTensor.elasticOp_and_traction_eq`.
  - Traction-eliminated direct representation $u(\mathbf{x}) = -\int_{\partial D}
    T^G(\mathbf{x}, \mathbf{y})^T u(\mathbf{y})\,d\Gamma_{\mathbf{y}}$ (Eq. (8)):
    `somigliana_identity_of_isDirichletGreenTensor`,
    `eq_neg_integral_traction_of_isDirichletGreenTensor`,
    `eq_neg_integral_traction_of_isClassicalElasticDirichletSolution`.
  - Non-vacuous closed-form witness on `Metric.ball x₀ R`:
    `ballDirichletGreenCorrector`, `ballDirichletGreenTensor`,
    `isDirichletGreenTensor_ballDirichletGreenTensor_of_pos`,
    `ball_dirichlet_green_representation`.

## Formalization Notes

* Section 3, Eqs. (4), (6), and (8) (`templateArxiv.tex:138,143,152,163–167`): Eq. (6) defines
  $T^*_{il}(\mathbf{x}, \mathbf{y})$ with field-response index $i$ first and source-force index $l$
  second (line 143), whereas Eqs. (4) and (8) contract field displacement $u_i(\mathbf{y})$ to
  obtain $u_l(\mathbf{x})$ (line 163), i.e. $(T^G(\mathbf{x}, \mathbf{y})^T u(\mathbf{y}))_l$.
  `not_somigliana_untransposed_kelvinTractionKernel` proves that omitting `.transpose` fails on
  rigid rotations. See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_23703

open Bornology Filter Matrix MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff RealInnerProductSpace Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Section 1: Formal Counterexample to Untransposed Traction Contraction -/

/-- Additivity of `kelvinTractionKernel` in the normal vector `n`. -/
theorem kelvinTractionKernel_add_normal (ν : ℝ) (x y n₁ n₂ : ℝ²) :
    kelvinTractionKernel ν x y (n₁ + n₂) =
      kelvinTractionKernel ν x y n₁ + kelvinTractionKernel ν x y n₂ := by
  ext i l; simp [kelvinTractionKernel_apply]; ring

/-- **Formal Counterexample to Untransposed Contraction in Eq. (4)**: for physical moduli
`0 < E`, `-1 < ν`, `ν < 1 / 2`, `infinitesimalRotationField` is globally smooth, solves
`planeStrainElasticOp E ν infinitesimalRotationField = 0`, and has identically zero boundary
traction, yet contracting `kelvinTractionKernel` without `.transpose` on the unit circle around `0`
fails to reproduce `infinitesimalRotationField ((2 : ℝ)⁻¹ • planarRealBasis 0)`. -/
theorem not_somigliana_untransposed_kelvinTractionKernel {E ν : ℝ} (hE : 0 < E)
    (hν₁ : -1 < ν) (hν₂ : ν < 1 / 2) :
    let G := shearModulus E ν
    let u := infinitesimalRotationField
    let x : ℝ² := (2 : ℝ)⁻¹ • planarRealBasis 0
    x ∈ ball (0 : ℝ²) 1 ∧
      (∀ y, planeStrainElasticOp E ν u y = 0) ∧
      (∀ θ, realBoundaryTraction G ν (planarUnitCircle θ) u (planarUnitCircle θ) = 0) ∧
      u x ≠
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (1 : ℝ) • WithLp.toLp 2
            ((kelvinDisplacementKernel G ν x (planarUnitCircle θ)).mulVec
              (WithLp.ofLp (realBoundaryTraction G ν (planarUnitCircle θ) u
                (planarUnitCircle θ))))) -
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (1 : ℝ) • WithLp.toLp 2
            ((kelvinTractionKernel ν x (planarUnitCircle θ) (planarUnitCircle θ)).mulVec
              (WithLp.ofLp (u (planarUnitCircle θ))))) := by
  intro G u x
  have h1 : 1 + ν ≠ 0 := by linarith
  have h2 : 1 - 2 * ν ≠ 0 := by linarith
  have h3 : 1 - ν ≠ 0 := by linarith
  have hx_ball : x ∈ ball (0 : ℝ²) 1 := by
    rw [mem_ball_zero_iff, norm_smul, norm_planarRealBasis, mul_one, Real.norm_eq_abs]; norm_num
  have hu_eq_aff : u = planarAffineDisplacement (Matrix.of ![![0, -1], ![1, 0]]) 0 0 :=
    funext infinitesimalRotationField_def
  have hu_c : ContDiff ℝ 2 u := hu_eq_aff ▸ contDiff_planarAffineDisplacement _ 0 0
  have hu_op : ∀ y, planeStrainElasticOp E ν u y = 0 :=
    hu_eq_aff ▸ planeStrainElasticOp_planarAffineDisplacement E ν _ 0 0
  have hu_tr : ∀ θ,
      realBoundaryTraction (shearModulus E ν) ν (planarUnitCircle θ) u (planarUnitCircle θ) = 0 :=
    fun θ ↦
      (infinitesimalRotationField_zero_strain_stress_traction (shearModulus E ν) ν
        (planarUnitCircle θ)).2.2.2 _
  refine ⟨hx_ball, hu_op, hu_tr, ?_⟩
  intro hbad
  have hgood := somigliana_identity_ball (x₀ := 0) (R := 1) zero_lt_one hE.ne' h1 h2 h3
    isOpen_univ (subset_univ _) hu_c.contDiffOn (fun y _ ↦ hu_op y) hx_ball
  dsimp only [G] at hbad
  simp only [zero_add, one_smul, hu_tr, WithLp.ofLp_zero, Matrix.mulVec_zero,
    WithLp.toLp_zero, intervalIntegral.integral_zero, zero_sub] at hgood hbad
  have heq_vec : -(∫ θ in (0 : ℝ)..(2 * Real.pi),
        WithLp.toLp 2
          ((kelvinTractionKernel ν x (planarUnitCircle θ) (planarUnitCircle θ)).mulVec
            (WithLp.ofLp (u (planarUnitCircle θ))))) =
      -(∫ θ in (0 : ℝ)..(2 * Real.pi),
        WithLp.toLp 2
          ((kelvinTractionKernel ν x (planarUnitCircle θ) (planarUnitCircle θ)).transpose.mulVec
            (WithLp.ofLp (u (planarUnitCircle θ))))) := hbad.symm.trans hgood
  have hne_x : ∀ θ, x ≠ planarUnitCircle θ := fun θ h ↦ by
    have hn := congr_arg norm h
    rw [norm_planarUnitCircle, norm_smul, norm_planarRealBasis, mul_one, Real.norm_eq_abs] at hn
    norm_num at hn
  have hkt (i l : Fin 2) : Continuous fun θ ↦
      kelvinTractionKernel ν x (planarUnitCircle θ) (planarUnitCircle θ) i l := by
    have hlin : (fun θ ↦ kelvinTractionKernel ν x (planarUnitCircle θ) (planarUnitCircle θ) i l) =
        fun θ ↦ Real.cos θ *
            kelvinTractionKernel ν x (planarUnitCircle θ) (planarRealBasis 0) i l +
          Real.sin θ *
            kelvinTractionKernel ν x (planarUnitCircle θ) (planarRealBasis 1) i l := by
      ext θ
      have hu_eq : planarUnitCircle θ =
          Real.cos θ • planarRealBasis 0 + Real.sin θ • planarRealBasis 1 := by
        simpa using eq_planarRealBasis_sum (planarUnitCircle θ)
      conv_lhs => rw [
        show kelvinTractionKernel ν x (planarUnitCircle θ) (planarUnitCircle θ) =
          kelvinTractionKernel ν x (planarUnitCircle θ)
            (Real.cos θ • planarRealBasis 0 + Real.sin θ • planarRealBasis 1) by rw [← hu_eq]]
      rw [kelvinTractionKernel_add_normal, kelvinTractionKernel_smul_normal,
        kelvinTractionKernel_smul_normal]
      simp
    rw [hlin]
    have hc_base (n₀ : ℝ²) : Continuous fun θ ↦
        kelvinTractionKernel ν x (planarUnitCircle θ) n₀ i l :=
      continuous_iff_continuousAt.mpr fun θ ↦
        (contDiffAt_kelvinTractionKernel_right (m := 1) ν (hne_x θ) n₀ i l).continuousAt.comp
          continuous_planarUnitCircle.continuousAt
    exact (Real.continuous_cos.mul (hc_base _)).add (Real.continuous_sin.mul (hc_base _))
  have hint_mat (M : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (hM : ∀ i l, Continuous fun θ ↦ M θ i l) :
      IntervalIntegrable
        (fun θ ↦ WithLp.toLp 2 ((M θ).mulVec (WithLp.ofLp (u (planarUnitCircle θ)))))
        volume 0 (2 * Real.pi) := by
    have hc (i : Fin 2) : IntervalIntegrable
        (fun θ ↦ (WithLp.toLp 2 ((M θ).mulVec (WithLp.ofLp (u (planarUnitCircle θ)))) : ℝ²) i)
        volume 0 (2 * Real.pi) := by
      have hfun : (fun θ ↦
          (WithLp.toLp 2 ((M θ).mulVec (WithLp.ofLp (u (planarUnitCircle θ)))) : ℝ²) i) = fun θ ↦
          M θ i 0 * (-Real.sin θ) + M θ i 1 * Real.cos θ := funext fun θ ↦ by
        rw [toLp_mulVec_apply]
        simp [u, infinitesimalRotationField_def, planarAffineDisplacement_apply]
      rw [hfun]
      exact (((hM i 0).mul Real.continuous_sin.neg).add
        ((hM i 1).mul Real.continuous_cos)).intervalIntegrable _ _
    exact intervalIntegrable_planarVec_of_coords (hc 0) (hc 1)
  have hint_m := hint_mat
    (fun θ ↦ kelvinTractionKernel ν x (planarUnitCircle θ) (planarUnitCircle θ)) hkt
  have hint_t := hint_mat
    (fun θ ↦ (kelvinTractionKernel ν x (planarUnitCircle θ) (planarUnitCircle θ)).transpose)
    fun i l ↦ hkt l i
  have h1_coord := congr_arg (fun w : ℝ² ↦ w 1) (neg_inj.mp heq_vec)
  rw [continuousLinearMap_proj_integral_comm hint_m 1,
    continuousLinearMap_proj_integral_comm hint_t 1, ← sub_eq_zero,
    ← intervalIntegral.integral_sub (intervalIntegrable_planarCoord hint_m 1)
      (intervalIntegrable_planarCoord hint_t 1)] at h1_coord
  have hdiff_fn : (fun θ : ℝ ↦
      (WithLp.toLp 2 ((kelvinTractionKernel ν x (planarUnitCircle θ) (planarUnitCircle θ)).mulVec
        (WithLp.ofLp (u (planarUnitCircle θ)))) : ℝ²) 1 -
      (WithLp.toLp 2 ((kelvinTractionKernel ν x (planarUnitCircle θ)
        (planarUnitCircle θ)).transpose.mulVec
        (WithLp.ofLp (u (planarUnitCircle θ)))) : ℝ²) 1) =
      fun θ ↦ ((1 - 2 * ν) / (4 * Real.pi * (1 - ν))) *
        (Real.sin θ ^ 2 / ‖planarUnitCircle θ - x‖ ^ 2) := by
    ext θ
    have hr_ne : ‖planarUnitCircle θ - x‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne_x θ).symm)
    rw [toLp_mulVec_apply, toLp_mulVec_apply, Matrix.transpose_apply, Matrix.transpose_apply]
    simp only [kelvinTractionKernel_apply, planarUnitCircle_zero_apply, planarUnitCircle_one_apply,
      u, infinitesimalRotationField_def, planarAffineDisplacement_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply, sub_zero, add_zero, x,
      PiLp.smul_apply, planarRealBasis_apply, ↓reduceIte, one_ne_zero, zero_ne_one, smul_eq_mul,
      mul_one, mul_zero]
    field_simp [h3, Real.pi_ne_zero, hr_ne]; ring
  rw [hdiff_fn] at h1_coord
  have hpos_int : 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((1 - 2 * ν) / (4 * Real.pi * (1 - ν))) *
        (Real.sin θ ^ 2 / ‖planarUnitCircle θ - x‖ ^ 2) := by
    have hconst_pos : 0 < (1 - 2 * ν) / (4 * Real.pi * (1 - ν)) :=
      div_pos (by linarith) (mul_pos (by positivity) (by linarith))
    have hc_fn : Continuous fun θ : ℝ ↦
        ((1 - 2 * ν) / (4 * Real.pi * (1 - ν))) *
          (Real.sin θ ^ 2 / ‖planarUnitCircle θ - x‖ ^ 2) := by
      have hc_norm2 : Continuous fun θ : ℝ ↦ ‖planarUnitCircle θ - x‖ ^ 2 :=
        ((continuous_planarUnitCircle.sub continuous_const).norm).pow 2
      exact continuous_const.mul ((Real.continuous_sin.pow 2).div hc_norm2 fun θ ↦
        pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne_x θ).symm)))
    refine intervalIntegral.integral_pos Real.two_pi_pos hc_fn.continuousOn
      (fun θ _ ↦ mul_nonneg hconst_pos.le (div_nonneg (sq_nonneg _) (sq_nonneg _)))
      ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
    refine mul_pos hconst_pos (div_pos ?_ ?_)
    · rw [Real.sin_pi_div_two]; norm_num
    · exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hne_x (Real.pi / 2)).symm))
  linarith

/-! ### Section 2: Genuine Plane-Strain Dirichlet-Type Green's Tensor (Eqs. 7–8) -/

/-- Column displacement vector field $\mathbf{y} \mapsto M(\mathbf{x}, \mathbf{y})\mathbf{e}_l$
extracted from a two-point $2 \times 2$ matrix kernel `M`. -/
def kernelColumnField (M : ℝ² → ℝ² → Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ²) (l : Fin 2)
    (y : ℝ²) : ℝ² :=
  WithLp.toLp 2 ((M x y).mulVec (WithLp.ofLp (planarRealBasis l)))
/-- Unfolds `kernelColumnField`. -/
theorem kernelColumnField_def (M : ℝ² → ℝ² → Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ²) (l : Fin 2)
    (y : ℝ²) :
    kernelColumnField M x l y =
      WithLp.toLp 2 ((M x y).mulVec (WithLp.ofLp (planarRealBasis l))) := by rfl
@[simp, grind =] theorem kernelColumnField_apply (M : ℝ² → ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (x : ℝ²) (l : Fin 2) (y : ℝ²) (i : Fin 2) :
    kernelColumnField M x l y i = M x y i l := by
  fin_cases l <;> simp [kernelColumnField, Matrix.mulVec, dotProduct, planarRealBasis_apply]

/-- Boundary traction matrix kernel $T^H_{il}(\mathbf{x}, \mathbf{y}; \mathbf{n}) =
(\sigma_{\mathbf{y}}(H_{\cdot l}(\mathbf{x}, \cdot))(\mathbf{y})\mathbf{n})_i$ associated with a
corrector displacement tensor `H`. -/
def correctorTractionKernel (G ν : ℝ) (H : ℝ² → ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (x y n : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i l ↦ realBoundaryTraction G ν n (kernelColumnField H x l) y i
/-- Unfolds `correctorTractionKernel`. -/
theorem correctorTractionKernel_def (G ν : ℝ) (H : ℝ² → ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (x y n : ℝ²) :
    correctorTractionKernel G ν H x y n =
      Matrix.of fun i l ↦ realBoundaryTraction G ν n (kernelColumnField H x l) y i := by rfl
@[simp, grind =] theorem correctorTractionKernel_apply (G ν : ℝ)
    (H : ℝ² → ℝ² → Matrix (Fin 2) (Fin 2) ℝ) (x y n : ℝ²) (i l : Fin 2) :
    correctorTractionKernel G ν H x y n i l =
      realBoundaryTraction G ν n (kernelColumnField H x l) y i := by rfl

/-- Boundary traction kernel $T^G(\mathbf{x}, \mathbf{y}; \mathbf{n}) =
T^*(\mathbf{x}, \mathbf{y}; \mathbf{n}) - T^H(\mathbf{x}, \mathbf{y}; \mathbf{n})$ derived by
applying the elastic stress-normal operator to $G(\mathbf{x}, \mathbf{y}) =
U^*(\mathbf{x}, \mathbf{y}) - H(\mathbf{x}, \mathbf{y})$ (Section 3, Eq. (8), and Section 4,
line 171 of `arXiv:2602.23703v1`). -/
def dirichletGreenTractionKernel (G ν : ℝ) (H : ℝ² → ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (x y n : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ :=
  kelvinTractionKernel ν x y n - correctorTractionKernel G ν H x y n
/-- Unfolds `dirichletGreenTractionKernel`. -/
theorem dirichletGreenTractionKernel_def (G ν : ℝ) (H : ℝ² → ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (x y n : ℝ²) :
    dirichletGreenTractionKernel G ν H x y n =
      kelvinTractionKernel ν x y n - correctorTractionKernel G ν H x y n := by rfl
@[simp, grind =] theorem dirichletGreenTractionKernel_apply (G ν : ℝ)
    (H : ℝ² → ℝ² → Matrix (Fin 2) (Fin 2) ℝ) (x y n : ℝ²) (i l : Fin 2) :
    dirichletGreenTractionKernel G ν H x y n i l =
      kelvinTractionKernel ν x y n i l - correctorTractionKernel G ν H x y n i l := by rfl

/-- Plane-strain Dirichlet-type Green's tensor predicate on `D ⊆ ℝ²` (Section 3, Eqs. (7)–(8) of
`arXiv:2602.23703v1`): `G_ten x y = U^*(x, y) - H(x, y)` where for each `x ∈ D`, each column
`kernelColumnField H x l` is $C^2$ on an open neighborhood of `closure D`, solves the homogeneous
plane-strain elastic equation `planeStrainElasticOp E ν (kernelColumnField H x l) = 0` on `D`, and
enforces the homogeneous Dirichlet boundary condition `G_ten x y = 0` on `frontier D` (Eq. (7)). -/
def IsDirichletGreenTensor (E ν : ℝ) (D : Set ℝ²)
    (G_ten H : ℝ² → ℝ² → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ x ∈ D,
    (∀ y, G_ten x y = kelvinDisplacementKernel (shearModulus E ν) ν x y - H x y) ∧
    (∃ V : Set ℝ², IsOpen V ∧ closure D ⊆ V ∧
      ∀ l : Fin 2, ContDiffOn ℝ 2 (kernelColumnField H x l) V) ∧
    (∀ l : Fin 2, ∀ y ∈ D, planeStrainElasticOp E ν (kernelColumnField H x l) y = 0) ∧
    (∀ y ∈ frontier D, G_ten x y = 0)
/-- Unfolds `IsDirichletGreenTensor`. -/
theorem isDirichletGreenTensor_def (E ν : ℝ) (D : Set ℝ²)
    (G_ten H : ℝ² → ℝ² → Matrix (Fin 2) (Fin 2) ℝ) :
    IsDirichletGreenTensor E ν D G_ten H ↔
      ∀ x ∈ D,
        (∀ y, G_ten x y = kelvinDisplacementKernel (shearModulus E ν) ν x y - H x y) ∧
        (∃ V : Set ℝ², IsOpen V ∧ closure D ⊆ V ∧
          ∀ l : Fin 2, ContDiffOn ℝ 2 (kernelColumnField H x l) V) ∧
        (∀ l : Fin 2, ∀ y ∈ D, planeStrainElasticOp E ν (kernelColumnField H x l) y = 0) ∧
        (∀ y ∈ frontier D, G_ten x y = 0) := Iff.rfl
@[simp] theorem isDirichletGreenTensor_iff (E ν : ℝ) (D : Set ℝ²)
    (G_ten H : ℝ² → ℝ² → Matrix (Fin 2) (Fin 2) ℝ) :
    IsDirichletGreenTensor E ν D G_ten H ↔
      ∀ x ∈ D,
        (∀ y, G_ten x y = kelvinDisplacementKernel (shearModulus E ν) ν x y - H x y) ∧
        (∃ V : Set ℝ², IsOpen V ∧ closure D ⊆ V ∧
          ∀ l : Fin 2, ContDiffOn ℝ 2 (kernelColumnField H x l) V) ∧
        (∀ l : Fin 2, ∀ y ∈ D, planeStrainElasticOp E ν (kernelColumnField H x l) y = 0) ∧
        (∀ y ∈ frontier D, G_ten x y = 0) := Iff.rfl

/-- Homogeneous Dirichlet boundary condition $G(\mathbf{x}, \mathbf{y}) = 0$ on $\partial D$
(Eq. (7)) and exact boundary agreement $H(\mathbf{x}, \mathbf{y}) = U^*(\mathbf{x}, \mathbf{y})$
for a Dirichlet-type Green's tensor. -/
theorem IsDirichletGreenTensor.boundary_eq_zero {E ν : ℝ} {D : Set ℝ²}
    {G_ten H : ℝ² → ℝ² → Matrix (Fin 2) (Fin 2) ℝ}
    (hG : IsDirichletGreenTensor E ν D G_ten H) {x : ℝ²} (hx : x ∈ D) {y : ℝ²}
    (hy : y ∈ frontier D) :
    G_ten x y = 0 ∧ H x y = kelvinDisplacementKernel (shearModulus E ν) ν x y := by
  obtain ⟨hdecomp, _, _, hbdy⟩ := hG x hx
  have h0 := hbdy y hy
  refine ⟨h0, (sub_eq_zero.mp (by rw [← hdecomp y, h0])).symm⟩

/-- Off-diagonal homogeneous equilibrium $L^T c(E, \nu) L (G(\mathbf{x}, \cdot)\mathbf{e}_l) = 0$
on $D \setminus \{\mathbf{x}\}$ and exact boundary traction recovery
$\sigma_{\mathbf{y}}(G(\mathbf{x}, \cdot)\mathbf{e}_l)(\mathbf{y})\mathbf{n} =
T^G(\mathbf{x}, \mathbf{y}; \mathbf{n})\mathbf{e}_l$ on $\overline{D} \setminus \{\mathbf{x}\}$
(Section 4, line 171). -/
theorem IsDirichletGreenTensor.elasticOp_and_traction_eq {E ν : ℝ}
    (hE : E ≠ 0) (h1 : 1 + ν ≠ 0) (h2 : 1 - 2 * ν ≠ 0) (h3 : 1 - ν ≠ 0) {D : Set ℝ²}
    {G_ten H : ℝ² → ℝ² → Matrix (Fin 2) (Fin 2) ℝ}
    (hG : IsDirichletGreenTensor E ν D G_ten H) {x : ℝ²} (hx : x ∈ D) (l : Fin 2) :
    (∀ y ∈ D, x ≠ y → planeStrainElasticOp E ν (kernelColumnField G_ten x l) y = 0) ∧
    (∀ y ∈ closure D, x ≠ y → ∀ n : ℝ²,
      realBoundaryTraction (shearModulus E ν) ν n (kernelColumnField G_ten x l) y =
        WithLp.toLp 2
          ((dirichletGreenTractionKernel (shearModulus E ν) ν H x y n).mulVec
            (WithLp.ofLp (planarRealBasis l)))) := by
  obtain ⟨hdecomp, ⟨V, hV_open, hcl_V, hH_c2⟩, hH_op, _⟩ := hG x hx
  set G := shearModulus E ν
  have hcol_eq : kernelColumnField G_ten x l =
      kelvinDisplacementField G ν x (planarRealBasis l) - kernelColumnField H x l := by
    ext z i
    rw [Pi.sub_apply, PiLp.sub_apply, kernelColumnField_apply, hdecomp z, Matrix.sub_apply,
      kernelColumnField_apply, kelvinDisplacementField_apply]
    fin_cases l <;> simp [planarRealBasis_apply]
  refine ⟨fun y hyD hxy ↦ ?_, fun y hy_cl hxy n ↦ ?_⟩
  · have hyV : y ∈ V := hcl_V (subset_closure hyD)
    rw [hcol_eq, planeStrainElasticOp_sub
      (contDiffAt_kelvinDisplacementField_right (n := 2) G ν hxy (planarRealBasis l))
      ((hH_c2 l).contDiffAt (hV_open.mem_nhds hyV)),
      planeStrainElasticOp_kelvinDisplacementField_eq_zero hE h1 h2 h3 hxy _,
      hH_op l y hyD, sub_self]
  · have hyV : y ∈ V := hcl_V hy_cl
    have hd_U (i : Fin 2) :
        DifferentiableAt ℝ (fun z ↦ kelvinDisplacementField G ν x (planarRealBasis l) z i) y :=
      (contDiffAt_planarCoord
        (contDiffAt_kelvinDisplacementField_right (n := 1) G ν hxy (planarRealBasis l))
        i).differentiableAt one_ne_zero
    have hd_H (i : Fin 2) : DifferentiableAt ℝ (fun z ↦ kernelColumnField H x l z i) y :=
      (contDiffAt_planarCoord ((hH_c2 l).contDiffAt (hV_open.mem_nhds hyV))
        i).differentiableAt (by norm_num)
    have htr_U := realBoundaryTraction_kelvinDisplacementField_eq hE h1 h2 h3 hxy
      (planarRealBasis l) n
    ext i
    rw [hcol_eq]
    have hsub_tr : realBoundaryTraction G ν n
        (kelvinDisplacementField G ν x (planarRealBasis l) - kernelColumnField H x l) y i =
        realBoundaryTraction G ν n (kelvinDisplacementField G ν x (planarRealBasis l)) y i -
          realBoundaryTraction G ν n (kernelColumnField H x l) y i := by
      simp only [realBoundaryTraction_apply, realCauchyStress_apply, planarRealVecDiv_def,
        realStrainTensor_apply, Pi.sub_apply, PiLp.sub_apply]
      rw [planarRealPartial_sub 0 (hd_U 0) (hd_H 0), planarRealPartial_sub 1 (hd_U 1) (hd_H 1),
        planarRealPartial_sub 0 (hd_U i) (hd_H i), planarRealPartial_sub 1 (hd_U i) (hd_H i),
        planarRealPartial_sub i (hd_U 0) (hd_H 0), planarRealPartial_sub i (hd_U 1) (hd_H 1)]
      ring
    rw [hsub_tr, htr_U, toLp_mulVec_apply, toLp_mulVec_apply]
    fin_cases l <;>
      simp [dirichletGreenTractionKernel_apply, correctorTractionKernel_apply,
        planarRealBasis_apply]

private lemma intervalIntegrable_jordan_traction_pair {γ : ℝ → ℂ} {a b E ν : ℝ} {W : Set ℝ²}
    (hγ : AbsolutelyContinuousOnInterval γ a b) (h1 : 1 + ν ≠ 0) (h2 : 1 - 2 * ν ≠ 0)
    (hW : IsOpen W) (hγW : ∀ t ∈ uIcc a b, planarComplexEquiv.symm (γ t) ∈ W)
    {w v : ℝ² → ℝ²} (hw : ContDiffOn ℝ 2 w W) (hv : ContDiffOn ℝ 2 v W) :
    let γ_ℝ : ℝ → ℝ² := fun t ↦ planarComplexEquiv.symm (γ t)
    let n_γ : ℝ → ℝ² := jordanOutwardUnitNormal γ a b
    let G := shearModulus E ν
    IntervalIntegrable
      (fun t ↦ ‖deriv γ_ℝ t‖ *
        (w (γ_ℝ t) 0 * realBoundaryTraction G ν (n_γ t) v (γ_ℝ t) 0 +
          w (γ_ℝ t) 1 * realBoundaryTraction G ν (n_γ t) v (γ_ℝ t) 1)) volume a b := by
  intro γ_ℝ n_γ G
  let σ : ℝ := TauCeti.Contour.jordanSign γ a b
  have hγ_cont : ContinuousOn γ_ℝ (uIcc a b) :=
    planarComplexEquiv.symm.continuous.comp_continuousOn hγ.continuousOn
  have hw_c (i : Fin 2) : ContinuousOn (fun t ↦ w (γ_ℝ t) i) (uIcc a b) :=
    ((EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).continuous.comp_continuousOn hw.continuousOn).comp
      hγ_cont hγW
  have hs_c (i j : Fin 2) : ContinuousOn (fun t ↦ realCauchyStress G ν v (γ_ℝ t) i j) (uIcc a b) :=
    (contDiffOn_realCauchyStress_entry E h1 h2 hW hv i j).continuousOn.comp hγ_cont hγW
  have heq : (fun t ↦ ‖deriv γ_ℝ t‖ *
      (w (γ_ℝ t) 0 * realBoundaryTraction G ν (n_γ t) v (γ_ℝ t) 0 +
        w (γ_ℝ t) 1 * realBoundaryTraction G ν (n_γ t) v (γ_ℝ t) 1)) =
      fun t ↦ (σ * (w (γ_ℝ t) 0 * realCauchyStress G ν v (γ_ℝ t) 0 0 +
          w (γ_ℝ t) 1 * realCauchyStress G ν v (γ_ℝ t) 1 0)) * (deriv γ t).im +
        (-(σ * (w (γ_ℝ t) 0 * realCauchyStress G ν v (γ_ℝ t) 0 1 +
          w (γ_ℝ t) 1 * realCauchyStress G ν v (γ_ℝ t) 1 1))) * (deriv γ t).re := by
    ext t
    have hn := norm_deriv_smul_jordanOutwardUnitNormal γ a b t
    have htr := realBoundaryTraction_smul_normal G ν ‖deriv γ_ℝ t‖ (n_γ t) v (γ_ℝ t)
    have hlhs : ‖deriv γ_ℝ t‖ * (w (γ_ℝ t) 0 * realBoundaryTraction G ν (n_γ t) v (γ_ℝ t) 0 +
        w (γ_ℝ t) 1 * realBoundaryTraction G ν (n_γ t) v (γ_ℝ t) 1) =
        w (γ_ℝ t) 0 * realBoundaryTraction G ν (jordanFluxNormal γ a b t) v (γ_ℝ t) 0 +
          w (γ_ℝ t) 1 * realBoundaryTraction G ν (jordanFluxNormal γ a b t) v (γ_ℝ t) 1 := by
      rw [← hn, htr]; simp [PiLp.smul_apply]; ring
    rw [hlhs]; simp [jordanFluxNormal_def, realBoundaryTraction_apply, σ]; ring
  rw [heq]
  exact intervalIntegrable_cont_mul_ac_deriv hγ
    (continuousOn_const.mul (((hw_c 0).mul (hs_c 0 0)).add ((hw_c 1).mul (hs_c 1 0))))
    ((continuousOn_const.mul (((hw_c 0).mul (hs_c 0 1)).add ((hw_c 1).mul (hs_c 1 1)))).neg)

/-- **Somigliana's Identity for a Dirichlet-Type Green's Tensor**: combining
`somigliana_identity_jordan` with Betti boundary reciprocity for the smooth corrector `H` yields
Somigliana's identity with $(U^*, T^*)$ replaced by $(G, T^G)$. -/
theorem somigliana_identity_of_isDirichletGreenTensor {γ : ℝ → ℂ} {a b E ν : ℝ} {U : Set ℝ²}
    {u : ℝ² → ℝ²} {G_ten H : ℝ² → ℝ² → Matrix (Fin 2) (Fin 2) ℝ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Ico a b)) (hE : E ≠ 0) (h1 : 1 + ν ≠ 0) (h2 : 1 - 2 * ν ≠ 0)
    (h3 : 1 - ν ≠ 0) (hU : IsOpen U) (hsub : closure (planarJordanInterior γ a b) ⊆ U)
    (hu : ContDiffOn ℝ 2 u U)
    (hu_sol : ∀ y ∈ planarJordanInterior γ a b, planeStrainElasticOp E ν u y = 0)
    (hG : IsDirichletGreenTensor E ν (planarJordanInterior γ a b) G_ten H)
    {x : ℝ²} (hx : x ∈ planarJordanInterior γ a b) :
    let γ_ℝ : ℝ → ℝ² := fun t ↦ planarComplexEquiv.symm (γ t)
    let n_γ : ℝ → ℝ² := jordanOutwardUnitNormal γ a b
    let G := shearModulus E ν
    u x =
      (∫ t in a..b,
        ‖deriv γ_ℝ t‖ • WithLp.toLp 2
          ((G_ten x (γ_ℝ t)).transpose.mulVec
            (WithLp.ofLp (realBoundaryTraction G ν (n_γ t) u (γ_ℝ t))))) -
      (∫ t in a..b,
        ‖deriv γ_ℝ t‖ • WithLp.toLp 2
          ((dirichletGreenTractionKernel G ν H x (γ_ℝ t) (n_γ t)).transpose.mulVec
            (WithLp.ofLp (u (γ_ℝ t))))) := by
  intro γ_ℝ n_γ G
  set D := planarJordanInterior γ a b
  obtain ⟨hD_open, _⟩ := isOpen_and_isBounded_planarJordanInterior hγ
  obtain ⟨hfr, _⟩ := frontier_and_closure_planarJordanInterior hab hγ hclosed hinj
  obtain ⟨hdecomp, ⟨V, hV_open, hcl_V, hH_c2⟩, hH_op, _⟩ := hG x hx
  have hγ_cl : ∀ t ∈ uIcc a b, γ_ℝ t ∈ closure D := fun t ht ↦
    frontier_subset_closure (by
      rw [hfr]; exact ⟨t, ht, (planarComplexEquiv.apply_symm_apply _).symm⟩)
  have hγU : ∀ t ∈ uIcc a b, γ_ℝ t ∈ U := fun t ht ↦ hsub (hγ_cl t ht)
  have hγUV : ∀ t ∈ uIcc a b, γ_ℝ t ∈ U ∩ V := fun t ht ↦ ⟨hγU t ht, hcl_V (hγ_cl t ht)⟩
  have hγx : ∀ t ∈ uIcc a b, γ_ℝ t ≠ x := fun t ht heq ↦ by
    have hx_fr : x ∈ frontier D := by
      rw [← heq, hfr]; exact ⟨t, ht, (planarComplexEquiv.apply_symm_apply _).symm⟩
    rw [frontier, hD_open.interior_eq] at hx_fr; exact hx_fr.2 hx
  obtain ⟨hintU, hintT⟩ := intervalIntegrable_somigliana_terms (E := E) hγ h1 h2 hU hγU hu hγx
  let σ : ℝ := TauCeti.Contour.jordanSign γ a b
  have hint_H : IntervalIntegrable
      (fun t ↦ ‖deriv γ_ℝ t‖ • WithLp.toLp 2
        ((H x (γ_ℝ t)).transpose.mulVec
          (WithLp.ofLp (realBoundaryTraction G ν (n_γ t) u (γ_ℝ t))))) volume a b := by
    have hc (l : Fin 2) : IntervalIntegrable
        (fun t ↦ (‖deriv γ_ℝ t‖ • WithLp.toLp 2
          ((H x (γ_ℝ t)).transpose.mulVec
            (WithLp.ofLp (realBoundaryTraction G ν (n_γ t) u (γ_ℝ t))))) l) volume a b :=
      (intervalIntegrable_jordan_traction_pair (E := E) hγ h1 h2 (hU.inter hV_open) hγUV
        ((hH_c2 l).mono inter_subset_right) (hu.mono inter_subset_left)).congr fun t _ ↦ by
          dsimp only [γ_ℝ, n_γ, G]; rw [PiLp.smul_apply, toLp_mulVec_apply, smul_eq_mul]; simp
    exact intervalIntegrable_planarVec_of_coords (hc 0) (hc 1)
  have hint_TH : IntervalIntegrable
      (fun t ↦ ‖deriv γ_ℝ t‖ • WithLp.toLp 2
        ((correctorTractionKernel G ν H x (γ_ℝ t) (n_γ t)).transpose.mulVec
          (WithLp.ofLp (u (γ_ℝ t))))) volume a b := by
    have hc (l : Fin 2) : IntervalIntegrable
        (fun t ↦ (‖deriv γ_ℝ t‖ • WithLp.toLp 2
          ((correctorTractionKernel G ν H x (γ_ℝ t) (n_γ t)).transpose.mulVec
            (WithLp.ofLp (u (γ_ℝ t))))) l) volume a b :=
      (intervalIntegrable_jordan_traction_pair (E := E) hγ h1 h2 (hU.inter hV_open) hγUV
        (hu.mono inter_subset_left) ((hH_c2 l).mono inter_subset_right)).congr fun t _ ↦ by
          dsimp only [γ_ℝ, n_γ, G]
          rw [PiLp.smul_apply, toLp_mulVec_apply, smul_eq_mul]; simp [mul_comm]
    exact intervalIntegrable_planarVec_of_coords (hc 0) (hc 1)
  have hH_rec : (∫ t in a..b,
        ‖deriv γ_ℝ t‖ • WithLp.toLp 2
          ((H x (γ_ℝ t)).transpose.mulVec
            (WithLp.ofLp (realBoundaryTraction G ν (n_γ t) u (γ_ℝ t))))) =
      ∫ t in a..b,
        ‖deriv γ_ℝ t‖ • WithLp.toLp 2
          ((correctorTractionKernel G ν H x (γ_ℝ t) (n_γ t)).transpose.mulVec
            (WithLp.ofLp (u (γ_ℝ t)))) := by
    ext l
    rw [continuousLinearMap_proj_integral_comm hint_H l,
      continuousLinearMap_proj_integral_comm hint_TH l, ← sub_eq_zero,
      ← intervalIntegral.integral_sub (intervalIntegrable_planarCoord hint_H l)
        (intervalIntegrable_planarCoord hint_TH l)]
    have hbetti := planar_betti_boundary_reciprocity_jordan hab hγ hclosed hinj h1 h2
      (hU.inter hV_open) (subset_inter hsub hcl_V) (hu.mono inter_subset_left)
      ((hH_c2 l).mono inter_subset_right) hu_sol (hH_op l)
    have hcongr_b : (fun t ↦
        (‖deriv γ_ℝ t‖ • WithLp.toLp 2
          ((H x (γ_ℝ t)).transpose.mulVec
            (WithLp.ofLp (realBoundaryTraction G ν (n_γ t) u (γ_ℝ t))))) l -
        (‖deriv γ_ℝ t‖ • WithLp.toLp 2
          ((correctorTractionKernel G ν H x (γ_ℝ t) (n_γ t)).transpose.mulVec
            (WithLp.ofLp (u (γ_ℝ t))))) l) =
        fun t ↦ σ *
          (realBettiCurrent G ν u (kernelColumnField H x l) (γ_ℝ t) 0 * (deriv γ t).im -
            realBettiCurrent G ν u (kernelColumnField H x l) (γ_ℝ t) 1 * (deriv γ t).re) := by
      ext t
      have hn := norm_deriv_smul_jordanOutwardUnitNormal γ a b t
      have htr_u := realBoundaryTraction_smul_normal G ν ‖deriv γ_ℝ t‖ (n_γ t) u (γ_ℝ t)
      have htr_h := realBoundaryTraction_smul_normal G ν ‖deriv γ_ℝ t‖ (n_γ t)
        (kernelColumnField H x l) (γ_ℝ t)
      have hdot := bettiCurrent_dot_eq G ν u (kernelColumnField H x l) (γ_ℝ t)
        (jordanFluxNormal γ a b t)
      rw [PiLp.smul_apply, PiLp.smul_apply, toLp_mulVec_apply, toLp_mulVec_apply,
        Matrix.transpose_apply, Matrix.transpose_apply, Matrix.transpose_apply,
        Matrix.transpose_apply, correctorTractionKernel_apply, correctorTractionKernel_apply,
        smul_eq_mul, smul_eq_mul]
      have h1_eq : ‖deriv γ_ℝ t‖ *
          (H x (γ_ℝ t) 0 l * realBoundaryTraction G ν (n_γ t) u (γ_ℝ t) 0 +
            H x (γ_ℝ t) 1 l * realBoundaryTraction G ν (n_γ t) u (γ_ℝ t) 1) =
          kernelColumnField H x l (γ_ℝ t) 0 *
              realBoundaryTraction G ν (jordanFluxNormal γ a b t) u (γ_ℝ t) 0 +
            kernelColumnField H x l (γ_ℝ t) 1 *
              realBoundaryTraction G ν (jordanFluxNormal γ a b t) u (γ_ℝ t) 1 := by
        rw [kernelColumnField_apply, kernelColumnField_apply, ← hn, htr_u]
        simp [PiLp.smul_apply]; ring
      have h2_eq : ‖deriv γ_ℝ t‖ *
          (realBoundaryTraction G ν (n_γ t) (kernelColumnField H x l) (γ_ℝ t) 0 * u (γ_ℝ t) 0 +
            realBoundaryTraction G ν (n_γ t) (kernelColumnField H x l) (γ_ℝ t) 1 * u (γ_ℝ t) 1) =
          u (γ_ℝ t) 0 *
              realBoundaryTraction G ν (jordanFluxNormal γ a b t) (kernelColumnField H x l)
                (γ_ℝ t) 0 +
            u (γ_ℝ t) 1 *
              realBoundaryTraction G ν (jordanFluxNormal γ a b t) (kernelColumnField H x l)
                (γ_ℝ t) 1 := by
        rw [← hn, htr_h]; simp [PiLp.smul_apply]; ring
      rw [h1_eq, h2_eq, ← hdot]
      simp [jordanFluxNormal_def, σ]; ring
    rw [hcongr_b, intervalIntegral.integral_const_mul, hbetti, mul_zero]
  have hsom := somigliana_identity_jordan hab hγ hclosed hinj hE h1 h2 h3 hU hsub hu hu_sol hx
  dsimp only at hsom
  have hG_int : (∫ t in a..b,
        ‖deriv γ_ℝ t‖ • WithLp.toLp 2
          ((G_ten x (γ_ℝ t)).transpose.mulVec
            (WithLp.ofLp (realBoundaryTraction G ν (n_γ t) u (γ_ℝ t))))) =
      (∫ t in a..b,
        ‖deriv γ_ℝ t‖ • WithLp.toLp 2
          ((kelvinDisplacementKernel G ν x (γ_ℝ t)).mulVec
            (WithLp.ofLp (realBoundaryTraction G ν (n_γ t) u (γ_ℝ t))))) -
      (∫ t in a..b,
        ‖deriv γ_ℝ t‖ • WithLp.toLp 2
          ((H x (γ_ℝ t)).transpose.mulVec
            (WithLp.ofLp (realBoundaryTraction G ν (n_γ t) u (γ_ℝ t))))) := by
    rw [← intervalIntegral.integral_sub hintU hint_H]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ext i; dsimp only [γ_ℝ, n_γ, G]
    rw [hdecomp (γ_ℝ t), Matrix.transpose_sub,
      (isSymm_kelvinDisplacementKernel G ν x (γ_ℝ t)).eq]
    simp [γ_ℝ, G, Matrix.sub_mulVec, smul_sub]
  have hT_int : (∫ t in a..b,
        ‖deriv γ_ℝ t‖ • WithLp.toLp 2
          ((dirichletGreenTractionKernel G ν H x (γ_ℝ t) (n_γ t)).transpose.mulVec
            (WithLp.ofLp (u (γ_ℝ t))))) =
      (∫ t in a..b,
        ‖deriv γ_ℝ t‖ • WithLp.toLp 2
          ((kelvinTractionKernel ν x (γ_ℝ t) (n_γ t)).transpose.mulVec
            (WithLp.ofLp (u (γ_ℝ t))))) -
      (∫ t in a..b,
        ‖deriv γ_ℝ t‖ • WithLp.toLp 2
          ((correctorTractionKernel G ν H x (γ_ℝ t) (n_γ t)).transpose.mulVec
            (WithLp.ofLp (u (γ_ℝ t))))) := by
    rw [← intervalIntegral.integral_sub hintT hint_TH]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ext i; dsimp only [γ_ℝ, n_γ, G]
    rw [dirichletGreenTractionKernel_def, Matrix.transpose_sub]
    simp [Matrix.sub_mulVec, smul_sub]
  rw [hG_int, hT_int, hH_rec, sub_sub_sub_cancel_right]
  exact hsom

/-- **Unconditional Dirichlet Green's Tensor Direct Representation (Eq. (8))**: for any simple
closed AC curve `γ`, plane-strain Dirichlet-type Green's tensor `(G_ten, H)` on
`planarJordanInterior γ a b`, and $C^2$ homogeneous elastic solution `u` on
`U ⊇ closure (planarJordanInterior γ a b)`, the boundary traction integral vanishes unconditionally
and $u(\mathbf{x}) = -\int_a^b T^G(\mathbf{x}, \gamma_{\mathbb{R}}(t); \mathbf{n}_\gamma(t))^T
u(\gamma_{\mathbb{R}}(t)) \|\gamma_{\mathbb{R}}'(t)\|\,dt$ holds for all
$\mathbf{x} \in \mathrm{planarJordanInterior}\,\gamma\,a\,b$. -/
theorem eq_neg_integral_traction_of_isDirichletGreenTensor {γ : ℝ → ℂ} {a b E ν : ℝ}
    {U : Set ℝ²} {u : ℝ² → ℝ²} {G_ten H : ℝ² → ℝ² → Matrix (Fin 2) (Fin 2) ℝ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Ico a b)) (hE : E ≠ 0) (h1 : 1 + ν ≠ 0) (h2 : 1 - 2 * ν ≠ 0)
    (h3 : 1 - ν ≠ 0) (hU : IsOpen U) (hsub : closure (planarJordanInterior γ a b) ⊆ U)
    (hu : ContDiffOn ℝ 2 u U)
    (hu_sol : ∀ y ∈ planarJordanInterior γ a b, planeStrainElasticOp E ν u y = 0)
    (hG : IsDirichletGreenTensor E ν (planarJordanInterior γ a b) G_ten H) :
    let γ_ℝ : ℝ → ℝ² := fun t ↦ planarComplexEquiv.symm (γ t)
    let n_γ : ℝ → ℝ² := jordanOutwardUnitNormal γ a b
    let G := shearModulus E ν
    ∀ x ∈ planarJordanInterior γ a b,
      u x =
        -(∫ t in a..b,
          ‖deriv γ_ℝ t‖ • WithLp.toLp 2
            ((dirichletGreenTractionKernel G ν H x (γ_ℝ t) (n_γ t)).transpose.mulVec
              (WithLp.ofLp (u (γ_ℝ t))))) := by
  intro γ_ℝ n_γ G x hx
  obtain ⟨hfr, _⟩ := frontier_and_closure_planarJordanInterior hab hγ hclosed hinj
  have hsom := somigliana_identity_of_isDirichletGreenTensor hab hγ hclosed hinj hE h1 h2 h3
    hU hsub hu hu_sol hG hx
  dsimp only at hsom
  have hzero_on : EqOn
      (fun t ↦ ‖deriv γ_ℝ t‖ • WithLp.toLp 2
        ((G_ten x (γ_ℝ t)).transpose.mulVec
          (WithLp.ofLp (realBoundaryTraction G ν (n_γ t) u (γ_ℝ t)))))
      (fun _ ↦ (0 : ℝ²)) (uIcc a b) := fun t ht ↦ by
    have hγ_fr : γ_ℝ t ∈ frontier (planarJordanInterior γ a b) := by
      rw [hfr]; exact ⟨t, ht, (planarComplexEquiv.apply_symm_apply _).symm⟩
    dsimp only
    rw [(hG.boundary_eq_zero hx hγ_fr).1, Matrix.transpose_zero, Matrix.zero_mulVec]
    ext i; simp
  rw [hsom, intervalIntegral.integral_congr hzero_on, intervalIntegral.integral_zero, zero_sub]

/-- **Boundary-Data Direct Integral Representation (Eq. (1) + Eq. (8))**: for any classical $C^2$
Dirichlet solution `IsClassicalElasticDirichletSolution E ν (planarJordanInterior γ a b) u u_b`,
the interior displacement `u x` is determined solely by the prescribed boundary data `u_b`. -/
theorem eq_neg_integral_traction_of_isClassicalElasticDirichletSolution {γ : ℝ → ℂ}
    {a b E ν : ℝ} {U : Set ℝ²} {u u_b : ℝ² → ℝ²}
    {G_ten H : ℝ² → ℝ² → Matrix (Fin 2) (Fin 2) ℝ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Ico a b)) (hE : E ≠ 0) (h1 : 1 + ν ≠ 0) (h2 : 1 - 2 * ν ≠ 0)
    (h3 : 1 - ν ≠ 0) (hU : IsOpen U) (hsub : closure (planarJordanInterior γ a b) ⊆ U)
    (hu : ContDiffOn ℝ 2 u U)
    (hsol : IsClassicalElasticDirichletSolution E ν (planarJordanInterior γ a b) u u_b)
    (hG : IsDirichletGreenTensor E ν (planarJordanInterior γ a b) G_ten H) :
    let γ_ℝ : ℝ → ℝ² := fun t ↦ planarComplexEquiv.symm (γ t)
    let n_γ : ℝ → ℝ² := jordanOutwardUnitNormal γ a b
    let G := shearModulus E ν
    ∀ x ∈ planarJordanInterior γ a b,
      u x =
        -(∫ t in a..b,
          ‖deriv γ_ℝ t‖ • WithLp.toLp 2
            ((dirichletGreenTractionKernel G ν H x (γ_ℝ t) (n_γ t)).transpose.mulVec
              (WithLp.ofLp (u_b (γ_ℝ t))))) := by
  intro γ_ℝ n_γ G x hx
  obtain ⟨hsol_op, hsol_bdy⟩ :=
    (isClassicalElasticDirichletSolution_iff E ν (planarJordanInterior γ a b) u u_b).mp hsol
  obtain ⟨hfr, _⟩ := frontier_and_closure_planarJordanInterior hab hγ hclosed hinj
  have hrep := eq_neg_integral_traction_of_isDirichletGreenTensor hab hγ hclosed hinj hE h1 h2 h3
    hU hsub hu hsol_op hG
  dsimp only at hrep
  rw [hrep x hx]
  congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have hγ_fr : γ_ℝ t ∈ frontier (planarJordanInterior γ a b) := by
    rw [hfr]; exact ⟨t, ht, (planarComplexEquiv.apply_symm_apply _).symm⟩
  rw [hsol_bdy (γ_ℝ t) hγ_fr]

/-! ### Section 3: Closed-Form Plane-Strain Dirichlet Green's Tensor on `Metric.ball x₀ R` -/

private lemma planarComplexEquiv_planarRealBasis_zero :
    planarComplexEquiv (planarRealBasis 0) = 1 := by apply Complex.ext <;> simp

private lemma planarComplexEquiv_planarRealBasis_one :
    planarComplexEquiv (planarRealBasis 1) = Complex.I := by apply Complex.ext <;> simp

private lemma contDiffAt_re_comp_planarComplexEquiv {F : ℂ → ℂ} {y : ℝ²} {n : ℕ∞ω}
    (hF : ContDiffAt ℂ n F (planarComplexEquiv y)) :
    ContDiffAt ℝ n (fun p : ℝ² ↦ (F (planarComplexEquiv p)).re) y := by
  have h1 : ContDiffAt ℝ n planarComplexEquiv y :=
    (planarComplexEquiv.toContinuousLinearMap.contDiff.of_le le_top).contDiffAt
  have h2 : ContDiffAt ℝ n F (planarComplexEquiv y) := hF.restrict_scalars ℝ
  have h3 : ContDiffAt ℝ n Complex.re (F (planarComplexEquiv y)) :=
    (Complex.reCLM.contDiff.of_le le_top).contDiffAt
  exact h3.comp y (h2.comp y h1)

private lemma planarRealPartial_re_comp_planarComplexEquiv {F : ℂ → ℂ} {y : ℝ²}
    (hF : DifferentiableAt ℂ F (planarComplexEquiv y)) :
    planarRealPartial 0 (fun p : ℝ² ↦ (F (planarComplexEquiv p)).re) y =
        (deriv F (planarComplexEquiv y)).re ∧
      planarRealPartial 1 (fun p : ℝ² ↦ (F (planarComplexEquiv p)).re) y =
        (Complex.I * deriv F (planarComplexEquiv y)).re := by
  let w := planarComplexEquiv y
  let F' := deriv F w
  have hd1 : HasFDerivAt planarComplexEquiv planarComplexEquiv.toContinuousLinearMap y :=
    planarComplexEquiv.toContinuousLinearMap.hasFDerivAt
  have hd2 : HasFDerivAt F (F' • (1 : ℂ →L[ℝ] ℂ)) w := hF.hasDerivAt.complexToReal_fderiv
  have hd3 : HasFDerivAt Complex.re Complex.reCLM (F w) := Complex.reCLM.hasFDerivAt
  have hcomp : HasFDerivAt (fun p : ℝ² ↦ (F (planarComplexEquiv p)).re)
      (Complex.reCLM.comp ((F' • (1 : ℂ →L[ℝ] ℂ)).comp
        planarComplexEquiv.toContinuousLinearMap)) y := hd3.comp y (hd2.comp y hd1)
  refine ⟨?_, ?_⟩
  · rw [hasFDerivAt_planarRealPartial hcomp 0]
    change (F' • (planarComplexEquiv (planarRealBasis 0))).re = F'.re
    rw [planarComplexEquiv_planarRealBasis_zero, smul_eq_mul, mul_one]
  · rw [hasFDerivAt_planarRealPartial hcomp 1]
    change (F' • (planarComplexEquiv (planarRealBasis 1))).re = (Complex.I * F').re
    rw [planarComplexEquiv_planarRealBasis_one, smul_eq_mul, mul_comm]

private lemma differentiableAt_deriv_of_contDiffAt_three {F : ℂ → ℂ} {w : ℂ}
    (hF : ContDiffAt ℂ 3 F w) : DifferentiableAt ℂ (deriv F) w := by
  have hf' : ContDiffAt ℂ 2 (fderiv ℂ F) w := hF.fderiv_right (m := 2) (by norm_num)
  have hd : ContDiffAt ℂ 2 (deriv F) w :=
    ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).contDiff.of_le le_top).contDiffAt.comp w hf'
  exact hd.differentiableAt (by norm_num)

private lemma planarRealLaplacian_re_comp_eq_zero {V : Set ℂ} (hV : IsOpen V) {F : ℂ → ℂ}
    (hF : ContDiffOn ℂ 3 F V) {y : ℝ²} (hy : planarComplexEquiv y ∈ V) :
    planarRealLaplacian (fun p : ℝ² ↦ (F (planarComplexEquiv p)).re) y = 0 := by
  have hmem : (planarComplexEquiv ⁻¹' V) ∈ 𝓝 y :=
    (hV.preimage planarComplexEquiv.continuous).mem_nhds hy
  have h0_nhds : planarRealPartial 0 (fun p : ℝ² ↦ (F (planarComplexEquiv p)).re) =ᶠ[𝓝 y]
      fun p : ℝ² ↦ (deriv F (planarComplexEquiv p)).re := by
    filter_upwards [hmem] with p hp
    exact (planarRealPartial_re_comp_planarComplexEquiv
      ((hF.contDiffAt (hV.mem_nhds hp)).differentiableAt (by norm_num))).1
  have h1_nhds : planarRealPartial 1 (fun p : ℝ² ↦ (F (planarComplexEquiv p)).re) =ᶠ[𝓝 y]
      fun p : ℝ² ↦ (Complex.I * deriv F (planarComplexEquiv p)).re := by
    filter_upwards [hmem] with p hp
    exact (planarRealPartial_re_comp_planarComplexEquiv
      ((hF.contDiffAt (hV.mem_nhds hp)).differentiableAt (by norm_num))).2
  have hdF : DifferentiableAt ℂ (deriv F) (planarComplexEquiv y) :=
    differentiableAt_deriv_of_contDiffAt_three (hF.contDiffAt (hV.mem_nhds hy))
  have hdIF : DifferentiableAt ℂ (fun ζ ↦ Complex.I * deriv F ζ) (planarComplexEquiv y) :=
    hdF.const_mul Complex.I
  have hderI : deriv (fun ζ ↦ Complex.I * deriv F ζ) (planarComplexEquiv y) =
      Complex.I * deriv (deriv F) (planarComplexEquiv y) :=
    (hdF.hasDerivAt.const_mul Complex.I).deriv
  rw [planarRealLaplacian_def, planarRealPartial_congr_nhds 0 h0_nhds,
    planarRealPartial_congr_nhds 1 h1_nhds,
    (planarRealPartial_re_comp_planarComplexEquiv hdF).1,
    (planarRealPartial_re_comp_planarComplexEquiv hdIF).2, hderI, ← mul_assoc,
    Complex.I_mul_I, neg_one_mul, Complex.neg_re, add_neg_cancel]

/-- Radial residual $R^2 - \|\mathbf{y}\|^2$ vanishing on the circle `Metric.sphere 0 R`. -/
def diskRadResidual (R : ℝ) (y : ℝ²) : ℝ := R ^ 2 - (y 0 ^ 2 + y 1 ^ 2)
/-- Unfolds `diskRadResidual`. -/
theorem diskRadResidual_def (R : ℝ) (y : ℝ²) :
    diskRadResidual R y = R ^ 2 - (y 0 ^ 2 + y 1 ^ 2) := by rfl

private lemma contDiff_diskRadResidual (R : ℝ) {n : ℕ∞ω} :
    ContDiff ℝ n (diskRadResidual R) := by
  have hc (k : Fin 2) : ContDiff ℝ n (fun y : ℝ² ↦ y k ^ 2) :=
    ((EuclideanSpace.proj k : ℝ² →L[ℝ] ℝ).contDiff.of_le le_top).pow 2
  exact contDiff_const.sub ((hc 0).add (hc 1))

private lemma planarRealPartial_diskRadResidual (R : ℝ) (y : ℝ²) (j : Fin 2) :
    planarRealPartial j (diskRadResidual R) y = -2 * y j := by
  have dp (k : Fin 2) : DifferentiableAt ℝ (fun z : ℝ² ↦ z k) y :=
    (EuclideanSpace.proj k : ℝ² →L[ℝ] ℝ).differentiableAt
  have dpsq (k : Fin 2) : DifferentiableAt ℝ (fun z : ℝ² ↦ z k ^ 2) y := (dp k).fun_pow 2
  have hsq (k : Fin 2) : planarRealPartial j (fun z : ℝ² ↦ z k ^ 2) y =
      2 * y k * (if k = j then 1 else 0) := by
    have hfun : (fun z : ℝ² ↦ z k ^ 2) = fun z ↦ z k * z k := funext fun _ ↦ sq _
    rw [hfun, planarRealPartial_mul j (dp k) (dp k), planarRealPartial_coord]; ring
  change planarRealPartial j (fun z : ℝ² ↦ R ^ 2 - (z 0 ^ 2 + z 1 ^ 2)) y = -2 * y j
  rw [planarRealPartial_sub j (differentiableAt_const _) ((dpsq 0).fun_add (dpsq 1)),
    planarRealPartial_const, planarRealPartial_add j (dpsq 0) (dpsq 1), hsq 0, hsq 1]
  fin_cases j <;> simp

private lemma planarRealLaplacian_diskRadResidual_mul_re {V : Set ℂ} (hV : IsOpen V) (R : ℝ)
    {F : ℂ → ℂ} (hF : ContDiffOn ℂ 3 F V) {y : ℝ²} (hy : planarComplexEquiv y ∈ V) :
    planarRealLaplacian (fun p : ℝ² ↦ diskRadResidual R p * (F (planarComplexEquiv p)).re) y =
      -4 * ((F (planarComplexEquiv y)).re +
        y 0 * (deriv F (planarComplexEquiv y)).re +
        y 1 * (Complex.I * deriv F (planarComplexEquiv y)).re) := by
  let φ : ℝ² → ℝ := fun p ↦ (F (planarComplexEquiv p)).re
  have hmem : (planarComplexEquiv ⁻¹' V) ∈ 𝓝 y :=
    (hV.preimage planarComplexEquiv.continuous).mem_nhds hy
  have hd_r_all (p : ℝ²) : DifferentiableAt ℝ (diskRadResidual R) p :=
    (contDiff_diskRadResidual R (n := 1)).contDiffAt.differentiableAt one_ne_zero
  have h0_nhds : planarRealPartial 0 (fun p ↦ diskRadResidual R p * φ p) =ᶠ[𝓝 y]
      fun p ↦ (-2 * p 0) * φ p + diskRadResidual R p * (deriv F (planarComplexEquiv p)).re := by
    filter_upwards [hmem] with p hp
    have hc := hF.contDiffAt (hV.mem_nhds hp)
    rw [planarRealPartial_mul 0 (hd_r_all p)
        ((contDiffAt_re_comp_planarComplexEquiv hc).differentiableAt (by norm_num)),
      planarRealPartial_diskRadResidual,
      (planarRealPartial_re_comp_planarComplexEquiv (hc.differentiableAt (by norm_num))).1]
  have h1_nhds : planarRealPartial 1 (fun p ↦ diskRadResidual R p * φ p) =ᶠ[𝓝 y]
      fun p ↦ (-2 * p 1) * φ p +
        diskRadResidual R p * (Complex.I * deriv F (planarComplexEquiv p)).re := by
    filter_upwards [hmem] with p hp
    have hc := hF.contDiffAt (hV.mem_nhds hp)
    rw [planarRealPartial_mul 1 (hd_r_all p)
        ((contDiffAt_re_comp_planarComplexEquiv hc).differentiableAt (by norm_num)),
      planarRealPartial_diskRadResidual,
      (planarRealPartial_re_comp_planarComplexEquiv (hc.differentiableAt (by norm_num))).2]
  have hd_F : DifferentiableAt ℂ F (planarComplexEquiv y) :=
    (hF.contDiffAt (hV.mem_nhds hy)).differentiableAt (by norm_num)
  have hd_dF : DifferentiableAt ℂ (deriv F) (planarComplexEquiv y) :=
    differentiableAt_deriv_of_contDiffAt_three (hF.contDiffAt (hV.mem_nhds hy))
  have hd_IdF : DifferentiableAt ℂ (fun ζ ↦ Complex.I * deriv F ζ) (planarComplexEquiv y) :=
    hd_dF.const_mul Complex.I
  have hd_φ : DifferentiableAt ℝ φ y :=
    (contDiffAt_re_comp_planarComplexEquiv
      (hF.contDiffAt (hV.mem_nhds hy))).differentiableAt (by norm_num)
  have hd_r : DifferentiableAt ℝ (diskRadResidual R) y :=
    (contDiff_diskRadResidual R (n := 1)).contDiffAt.differentiableAt one_ne_zero
  have hcd_dF : ContDiffAt ℂ 1 (deriv F) (planarComplexEquiv y) :=
    ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).contDiff.of_le le_top).contDiffAt.comp _
      ((hF.contDiffAt (hV.mem_nhds hy)).fderiv_right (m := 1) (by norm_num))
  have hd_re_dF : DifferentiableAt ℝ (fun p ↦ (deriv F (planarComplexEquiv p)).re) y :=
    (contDiffAt_re_comp_planarComplexEquiv (n := 1) hcd_dF).differentiableAt one_ne_zero
  have hd_re_IdF : DifferentiableAt ℝ
      (fun p ↦ (Complex.I * deriv F (planarComplexEquiv p)).re) y :=
    (contDiffAt_re_comp_planarComplexEquiv (n := 1)
      (contDiffAt_const.mul hcd_dF)).differentiableAt one_ne_zero
  have dp (k : Fin 2) : DifferentiableAt ℝ (fun p : ℝ² ↦ -2 * p k) y :=
    ((EuclideanSpace.proj k : ℝ² →L[ℝ] ℝ).differentiableAt).const_mul (-2)
  have hp_lin (j k : Fin 2) :
      planarRealPartial j (fun p : ℝ² ↦ -2 * p k) y = -2 * (if k = j then 1 else 0) := by
    rw [planarRealPartial_const_mul, planarRealPartial_coord]
  rw [planarRealLaplacian_def, planarRealPartial_congr_nhds 0 h0_nhds,
    planarRealPartial_congr_nhds 1 h1_nhds,
    planarRealPartial_add 0 ((dp 0).fun_mul hd_φ) (hd_r.fun_mul hd_re_dF),
    planarRealPartial_add 1 ((dp 1).fun_mul hd_φ) (hd_r.fun_mul hd_re_IdF),
    planarRealPartial_mul 0 (dp 0) hd_φ, planarRealPartial_mul 0 hd_r hd_re_dF,
    planarRealPartial_mul 1 (dp 1) hd_φ, planarRealPartial_mul 1 hd_r hd_re_IdF,
    hp_lin 0 0, hp_lin 1 1, planarRealPartial_diskRadResidual, planarRealPartial_diskRadResidual,
    (planarRealPartial_re_comp_planarComplexEquiv hd_F).1,
    (planarRealPartial_re_comp_planarComplexEquiv hd_F).2,
    (planarRealPartial_re_comp_planarComplexEquiv hd_dF).1,
    (planarRealPartial_re_comp_planarComplexEquiv hd_IdF).2,
    (hd_dF.hasDerivAt.const_mul Complex.I).deriv, ← mul_assoc, Complex.I_mul_I]
  simp [φ]; ring

private lemma planarRealLaplacian_biharmonicCoord {V : Set ℂ} (hV : IsOpen V) (R : ℝ)
    {A F : ℂ → ℂ} (hA : ContDiffOn ℂ 3 A V) (hF : ContDiffOn ℂ 3 F V) {y : ℝ²}
    (hy : planarComplexEquiv y ∈ V) :
    planarRealLaplacian
        (fun p : ℝ² ↦ (A (planarComplexEquiv p)).re +
          diskRadResidual R p * (F (planarComplexEquiv p)).re) y =
      -4 * ((F (planarComplexEquiv y)).re +
        y 0 * (deriv F (planarComplexEquiv y)).re +
        y 1 * (Complex.I * deriv F (planarComplexEquiv y)).re) := by
  have hcA : ContDiffAt ℝ 2 (fun p ↦ (A (planarComplexEquiv p)).re) y :=
    (contDiffAt_re_comp_planarComplexEquiv (hA.contDiffAt (hV.mem_nhds hy))).of_le (by norm_num)
  have hcF : ContDiffAt ℝ 2
      (fun p ↦ diskRadResidual R p * (F (planarComplexEquiv p)).re) y :=
    (contDiff_diskRadResidual R (n := 2)).contDiffAt.mul
      ((contDiffAt_re_comp_planarComplexEquiv (hF.contDiffAt (hV.mem_nhds hy))).of_le
        (by norm_num))
  have hp (j : Fin 2) : planarRealPartial j
      (fun p : ℝ² ↦ (A (planarComplexEquiv p)).re +
        diskRadResidual R p * (F (planarComplexEquiv p)).re) =ᶠ[𝓝 y]
      fun p ↦ planarRealPartial j (fun q ↦ (A (planarComplexEquiv q)).re) p +
        planarRealPartial j (fun q ↦ diskRadResidual R q * (F (planarComplexEquiv q)).re) p := by
    filter_upwards [hcA.eventually (by simp), hcF.eventually (by simp)] with p hpA hpF
    exact planarRealPartial_add j (hpA.differentiableAt (by norm_num))
      (hpF.differentiableAt (by norm_num))
  have hlap_add : planarRealLaplacian
      (fun p : ℝ² ↦ (A (planarComplexEquiv p)).re +
        diskRadResidual R p * (F (planarComplexEquiv p)).re) y =
      planarRealLaplacian (fun p ↦ (A (planarComplexEquiv p)).re) y +
        planarRealLaplacian
          (fun p ↦ diskRadResidual R p * (F (planarComplexEquiv p)).re) y := by
    rw [planarRealLaplacian_def, planarRealPartial_congr_nhds 0 (hp 0),
      planarRealPartial_congr_nhds 1 (hp 1),
      planarRealPartial_add 0 (contDiffAt_differentiableAt_planarRealPartial hcA 0)
        (contDiffAt_differentiableAt_planarRealPartial hcF 0),
      planarRealPartial_add 1 (contDiffAt_differentiableAt_planarRealPartial hcA 1)
        (contDiffAt_differentiableAt_planarRealPartial hcF 1),
      planarRealLaplacian_def, planarRealLaplacian_def]
    ring
  rw [hlap_add, planarRealLaplacian_re_comp_eq_zero hV hA hy, zero_add,
    planarRealLaplacian_diskRadResidual_mul_re hV R hF hy]

/-- Real displacement ansatz $h(\mathbf{y}) = (\mathrm{Re}\,A_0(w), \mathrm{Re}\,A_1(w)) +
(R^2 - \|\mathbf{y}\|^2)(\mathrm{Re}\,Q(w), \mathrm{Re}(i Q(w)))$ on $\mathbb{R}^2$
associated with holomorphic potentials $(A_0, A_1, Q)$. -/
def biharmonicDiskField (R : ℝ) (A₀ A₁ Q : ℂ → ℂ) (y : ℝ²) : ℝ² :=
  let w := planarComplexEquiv y
  let r2 := diskRadResidual R y
  WithLp.toLp 2 ![(A₀ w).re + r2 * (Q w).re, (A₁ w).re + r2 * (Complex.I * Q w).re]
/-- Unfolds `biharmonicDiskField`. -/
theorem biharmonicDiskField_def (R : ℝ) (A₀ A₁ Q : ℂ → ℂ) (y : ℝ²) :
    biharmonicDiskField R A₀ A₁ Q y =
      let w := planarComplexEquiv y
      let r2 := diskRadResidual R y
      WithLp.toLp 2 ![(A₀ w).re + r2 * (Q w).re, (A₁ w).re + r2 * (Complex.I * Q w).re] := by rfl

private lemma contDiffOn_biharmonicDiskField {V : Set ℂ} (hV : IsOpen V) (R : ℝ)
    {A₀ A₁ Q : ℂ → ℂ} (hA₀ : ContDiffOn ℂ 3 A₀ V) (hA₁ : ContDiffOn ℂ 3 A₁ V)
    (hQ : ContDiffOn ℂ 3 Q V) :
    ContDiffOn ℝ 3 (biharmonicDiskField R A₀ A₁ Q) (planarComplexEquiv ⁻¹' V) := by
  intro y hy
  have hmem := hV.mem_nhds hy
  have hc0 : ContDiffAt ℝ 3 (fun p : ℝ² ↦ biharmonicDiskField R A₀ A₁ Q p 0) y :=
    (contDiffAt_re_comp_planarComplexEquiv (hA₀.contDiffAt hmem)).add
      ((contDiff_diskRadResidual R (n := 3)).contDiffAt.mul
        (contDiffAt_re_comp_planarComplexEquiv (hQ.contDiffAt hmem)))
  have hc1 : ContDiffAt ℝ 3 (fun p : ℝ² ↦ biharmonicDiskField R A₀ A₁ Q p 1) y :=
    (contDiffAt_re_comp_planarComplexEquiv (hA₁.contDiffAt hmem)).add
      ((contDiff_diskRadResidual R (n := 3)).contDiffAt.mul
        (contDiffAt_re_comp_planarComplexEquiv
          (contDiffAt_const.mul (hQ.contDiffAt hmem))))
  have hsum : biharmonicDiskField R A₀ A₁ Q = fun p ↦
      biharmonicDiskField R A₀ A₁ Q p 0 • planarRealBasis 0 +
        biharmonicDiskField R A₀ A₁ Q p 1 • planarRealBasis 1 :=
    funext fun p ↦ eq_planarRealBasis_sum _
  rw [hsum]
  exact ((hc0.smul contDiffAt_const).add (hc1.smul contDiffAt_const)).contDiffWithinAt

private lemma planeStrainElasticOp_biharmonicDiskField_eq_zero {E ν R : ℝ}
    (h1 : 1 + ν ≠ 0) (h2 : 1 - 2 * ν ≠ 0) {V : Set ℂ} (hV : IsOpen V)
    {A₀ A₁ Q : ℂ → ℂ} (hA₀ : ContDiffOn ℂ 3 A₀ V) (hA₁ : ContDiffOn ℂ 3 A₁ V)
    (hQ : ContDiffOn ℂ 3 Q V) {c_const : ℂ}
    (hcompat : ∀ ζ ∈ V,
      deriv A₀ ζ + Complex.I * deriv A₁ ζ - 2 * (3 - 4 * ν : ℂ) * ζ * Q ζ = c_const)
    {y : ℝ²} (hy : planarComplexEquiv y ∈ V) :
    planeStrainElasticOp E ν (biharmonicDiskField R A₀ A₁ Q) y = 0 := by
  let h := biharmonicDiskField R A₀ A₁ Q
  have hh_c2 : ContDiffAt ℝ 2 h y :=
    ((contDiffOn_biharmonicDiskField hV R hA₀ hA₁ hQ).contDiffAt
      ((hV.preimage planarComplexEquiv.continuous).mem_nhds hy)).of_le (by norm_num)
  rw [planeStrainElasticOp_eq_navierCauchy hh_c2 h1 h2, firstLameModulus_add_shearModulus h1 h2]
  have hmem : (planarComplexEquiv ⁻¹' V) ∈ 𝓝 y :=
    (hV.preimage planarComplexEquiv.continuous).mem_nhds hy
  have hdiv_nhds : planarRealVecDiv h =ᶠ[𝓝 y] fun p : ℝ² ↦
      (deriv A₀ (planarComplexEquiv p) + Complex.I * deriv A₁ (planarComplexEquiv p) -
        2 * planarComplexEquiv p * Q (planarComplexEquiv p)).re := by
    filter_upwards [hmem] with p hp
    have hdA₀ : DifferentiableAt ℂ A₀ (planarComplexEquiv p) :=
      (hA₀.contDiffAt (hV.mem_nhds hp)).differentiableAt (by norm_num)
    have hdA₁ : DifferentiableAt ℂ A₁ (planarComplexEquiv p) :=
      (hA₁.contDiffAt (hV.mem_nhds hp)).differentiableAt (by norm_num)
    have hdQ : DifferentiableAt ℂ Q (planarComplexEquiv p) :=
      (hQ.contDiffAt (hV.mem_nhds hp)).differentiableAt (by norm_num)
    have hdIQ : DifferentiableAt ℂ (fun ζ ↦ Complex.I * Q ζ) (planarComplexEquiv p) :=
      hdQ.const_mul Complex.I
    have hdr : DifferentiableAt ℝ (diskRadResidual R) p :=
      (contDiff_diskRadResidual R (n := 1)).contDiffAt.differentiableAt one_ne_zero
    have hdrA₀ : DifferentiableAt ℝ (fun q ↦ (A₀ (planarComplexEquiv q)).re) p :=
      (contDiffAt_re_comp_planarComplexEquiv
        (hA₀.contDiffAt (hV.mem_nhds hp))).differentiableAt (by norm_num)
    have hdrA₁ : DifferentiableAt ℝ (fun q ↦ (A₁ (planarComplexEquiv q)).re) p :=
      (contDiffAt_re_comp_planarComplexEquiv
        (hA₁.contDiffAt (hV.mem_nhds hp))).differentiableAt (by norm_num)
    have hdrQ : DifferentiableAt ℝ (fun q ↦ (Q (planarComplexEquiv q)).re) p :=
      (contDiffAt_re_comp_planarComplexEquiv
        (hQ.contDiffAt (hV.mem_nhds hp))).differentiableAt (by norm_num)
    have hdrIQ : DifferentiableAt ℝ (fun q ↦ (Complex.I * Q (planarComplexEquiv q)).re) p :=
      (contDiffAt_re_comp_planarComplexEquiv
        (contDiffAt_const.mul (hQ.contDiffAt (hV.mem_nhds hp)))).differentiableAt (by norm_num)
    rw [planarRealVecDiv_def]
    dsimp only [h, biharmonicDiskField, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [planarRealPartial_add 0 hdrA₀ (hdr.fun_mul hdrQ),
      planarRealPartial_add 1 hdrA₁ (hdr.fun_mul hdrIQ),
      planarRealPartial_mul 0 hdr hdrQ, planarRealPartial_mul 1 hdr hdrIQ,
      planarRealPartial_diskRadResidual, planarRealPartial_diskRadResidual,
      (planarRealPartial_re_comp_planarComplexEquiv hdA₀).1,
      (planarRealPartial_re_comp_planarComplexEquiv hdA₁).2,
      (planarRealPartial_re_comp_planarComplexEquiv hdQ).1,
      (planarRealPartial_re_comp_planarComplexEquiv hdIQ).2,
      (hdQ.hasDerivAt.const_mul Complex.I).deriv]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, planarComplexEquiv_re,
      planarComplexEquiv_im]
    ring
  have hdiv_eq : planarRealVecDiv h =ᶠ[𝓝 y] fun p : ℝ² ↦
      c_const.re + 2 * (2 - 4 * ν) *
        (planarComplexEquiv p * Q (planarComplexEquiv p)).re := by
    filter_upwards [hdiv_nhds, hmem] with p hp hpin
    rw [hp]
    have hc := congr_arg Complex.re (hcompat (planarComplexEquiv p) hpin)
    have hsplit : (deriv A₀ (planarComplexEquiv p) +
        Complex.I * deriv A₁ (planarComplexEquiv p) -
        2 * planarComplexEquiv p * Q (planarComplexEquiv p)).re =
        (deriv A₀ (planarComplexEquiv p) + Complex.I * deriv A₁ (planarComplexEquiv p) -
          2 * (3 - 4 * ν : ℂ) * planarComplexEquiv p * Q (planarComplexEquiv p)).re +
        2 * (2 - 4 * ν) * (planarComplexEquiv p * Q (planarComplexEquiv p)).re := by
      simp only [Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hsplit, hc]
  have hdQ_y : DifferentiableAt ℂ Q (planarComplexEquiv y) :=
    (hQ.contDiffAt (hV.mem_nhds hy)).differentiableAt (by norm_num)
  have hd_zQ : HasDerivAt (fun ζ : ℂ ↦ ζ * Q ζ)
      (Q (planarComplexEquiv y) + planarComplexEquiv y * deriv Q (planarComplexEquiv y))
      (planarComplexEquiv y) :=
    ((hasDerivAt_id (planarComplexEquiv y)).fun_mul hdQ_y.hasDerivAt).congr_deriv (by simp)
  have hlap0 : planarRealLaplacian (fun p ↦ h p 0) y =
      -4 * planarRealPartial 0
        (fun p ↦ (planarComplexEquiv p * Q (planarComplexEquiv p)).re) y := by
    change planarRealLaplacian
      (fun p ↦ (A₀ (planarComplexEquiv p)).re +
        diskRadResidual R p * (Q (planarComplexEquiv p)).re) y = _
    rw [planarRealLaplacian_biharmonicCoord hV R hA₀ hQ hy,
      (planarRealPartial_re_comp_planarComplexEquiv hd_zQ.differentiableAt).1, hd_zQ.deriv]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      planarComplexEquiv_re, planarComplexEquiv_im]
    ring
  have hlap1 : planarRealLaplacian (fun p ↦ h p 1) y =
      -4 * planarRealPartial 1
        (fun p ↦ (planarComplexEquiv p * Q (planarComplexEquiv p)).re) y := by
    have hIQ : ContDiffOn ℂ 3 (fun ζ ↦ Complex.I * Q ζ) V := contDiffOn_const.mul hQ
    change planarRealLaplacian
      (fun p ↦ (A₁ (planarComplexEquiv p)).re +
        diskRadResidual R p * (Complex.I * Q (planarComplexEquiv p)).re) y = _
    rw [planarRealLaplacian_biharmonicCoord hV R hA₁ hIQ hy,
      (hdQ_y.hasDerivAt.const_mul Complex.I).deriv,
      (planarRealPartial_re_comp_planarComplexEquiv hd_zQ.differentiableAt).2, hd_zQ.deriv]
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.add_im, Complex.I_re,
      Complex.I_im, planarComplexEquiv_re, planarComplexEquiv_im]
    ring
  have hd_re_zQ : DifferentiableAt ℝ
      (fun p ↦ (planarComplexEquiv p * Q (planarComplexEquiv p)).re) y :=
    (contDiffAt_re_comp_planarComplexEquiv (n := 1)
      (contDiffAt_id.mul ((hQ.contDiffAt (hV.mem_nhds hy)).of_le (by norm_num)))).differentiableAt
        one_ne_zero
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, planarVecRealLaplacian_apply, planarRealGrad_apply,
    PiLp.zero_apply, smul_eq_mul]
  rw [planarRealPartial_congr_nhds i hdiv_eq,
    planarRealPartial_add i (differentiableAt_const _) (hd_re_zQ.const_mul _),
    planarRealPartial_const, zero_add, planarRealPartial_const_mul]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, hlap0, hlap1] <;>
    (field_simp [h2]; ring)

/-- Open complex domain $\{w \in \mathbb{C} : \|z\| \|w\| < R^2\}$ containing $\overline{B(0, R)}$
whenever $\|z\| < R$. -/
private def diskReflectDomain (R : ℝ) (z : ℂ) : Set ℂ := {w : ℂ | ‖z‖ * ‖w‖ < R ^ 2}

private lemma isOpen_diskReflectDomain (R : ℝ) (z : ℂ) : IsOpen (diskReflectDomain R z) :=
  isOpen_lt (continuous_const.mul continuous_norm) continuous_const

private lemma closedBall_subset_preimage_diskReflectDomain {R : ℝ} (hR : 0 < R) {x : ℝ²}
    (hx : x ∈ ball (0 : ℝ²) R) :
    closedBall (0 : ℝ²) R ⊆ planarComplexEquiv ⁻¹' diskReflectDomain R (planarComplexEquiv x) := by
  intro y hy
  rw [mem_ball_zero_iff] at hx
  rw [mem_closedBall_zero_iff] at hy
  change ‖planarComplexEquiv x‖ * ‖planarComplexEquiv y‖ < R ^ 2
  rw [planarComplexEquiv.norm_map, planarComplexEquiv.norm_map]
  calc ‖x‖ * ‖y‖
    _ ≤ ‖x‖ * R := mul_le_mul_of_nonneg_left hy (norm_nonneg x)
    _ < R * R := mul_lt_mul_of_pos_right hx hR
    _ = R ^ 2 := (sq R).symm

private lemma denom_mem_slitPlane_of_mem_diskReflectDomain {R : ℝ} {z w : ℂ}
    (hw : w ∈ diskReflectDomain R z) :
    ((R : ℂ) ^ 2 - starRingEnd ℂ z * w) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hle : (starRingEnd ℂ z * w).re ≤ ‖z‖ * ‖w‖ := by
    calc (starRingEnd ℂ z * w).re
      _ ≤ ‖starRingEnd ℂ z * w‖ := Complex.re_le_norm _
      _ = ‖z‖ * ‖w‖ := by rw [norm_mul, Complex.norm_conj]
  have hlt : ‖z‖ * ‖w‖ < R ^ 2 := hw
  have hre : ((R : ℂ) ^ 2 - starRingEnd ℂ z * w).re = R ^ 2 - (starRingEnd ℂ z * w).re := by
    simp [sq]
  linarith

/-- Holomorphic building blocks $(A_0, A_1, Q)$ for column `l` of the closed-form plane-strain
Dirichlet Green's corrector on `Metric.ball 0 R`. -/
def diskCorrectorPotentials (G ν R : ℝ) (z : ℂ) (l : Fin 2) :
    (ℂ → ℂ) × (ℂ → ℂ) × (ℂ → ℂ) :=
  let C₀ : ℂ := (1 / (8 * Real.pi * G * (1 - ν)) : ℝ)
  let κ : ℂ := (3 - 4 * ν : ℝ)
  let zb : ℂ := starRingEnd ℂ z
  let Rc2 : ℂ := (R : ℂ) ^ 2
  let D : ℂ → ℂ := fun w ↦ Rc2 - zb * w
  let f_z : ℂ → ℂ := fun w ↦ w * (w - z) / D w
  let Ψ : ℂ → ℂ := fun w ↦ κ * ((Real.log R : ℂ) - Complex.log (D w)) + (1 / 2 : ℂ)
  let d_A : ℂ → ℂ := fun w ↦ zb ^ 2 / (Rc2 * D w)
  let d_B : ℂ → ℂ := fun w ↦ ((Rc2 - z * zb) / Rc2) * ((2 * Rc2 - zb * w) / (D w) ^ 2)
  if l = 0 then
    (fun w ↦ C₀ * (Ψ w + (1 / 2 : ℂ) * f_z w),
     fun w ↦ C₀ * ((-Complex.I / 2) * f_z w),
     fun w ↦ (C₀ / (2 * κ)) * (κ * d_A w + d_B w))
  else
    (fun w ↦ C₀ * ((-Complex.I / 2) * f_z w),
     fun w ↦ C₀ * (Ψ w - (1 / 2 : ℂ) * f_z w),
     fun w ↦ (C₀ / (2 * κ)) * (Complex.I * κ * d_A w - Complex.I * d_B w))

/-- Closed-form plane-strain Dirichlet Green's corrector tensor $H(\mathbf{x}, \mathbf{y})$ on
`Metric.ball x₀ R`, built from reflected logarithmic and rational biharmonic potentials on
$\{w : \|z\| \|w\| < R^2\}$. -/
def ballDirichletGreenCorrector (G ν : ℝ) (x₀ : ℝ²) (R : ℝ) (x y : ℝ²) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let z := planarComplexEquiv (x - x₀)
  let p0 := diskCorrectorPotentials G ν R z 0
  let p1 := diskCorrectorPotentials G ν R z 1
  let h0 := biharmonicDiskField R p0.1 p0.2.1 p0.2.2 (y - x₀)
  let h1 := biharmonicDiskField R p1.1 p1.2.1 p1.2.2 (y - x₀)
  Matrix.of fun i l ↦ if l = 0 then h0 i else h1 i
/-- Unfolds `ballDirichletGreenCorrector`. -/
theorem ballDirichletGreenCorrector_def (G ν : ℝ) (x₀ : ℝ²) (R : ℝ) (x y : ℝ²) :
    ballDirichletGreenCorrector G ν x₀ R x y =
      let z := planarComplexEquiv (x - x₀)
      let p0 := diskCorrectorPotentials G ν R z 0
      let p1 := diskCorrectorPotentials G ν R z 1
      let h0 := biharmonicDiskField R p0.1 p0.2.1 p0.2.2 (y - x₀)
      let h1 := biharmonicDiskField R p1.1 p1.2.1 p1.2.2 (y - x₀)
      Matrix.of fun i l ↦ if l = 0 then h0 i else h1 i := by rfl

/-- Closed-form plane-strain Dirichlet Green's tensor $G(\mathbf{x}, \mathbf{y}) =
U^*(\mathbf{x}, \mathbf{y}) - H(\mathbf{x}, \mathbf{y})$ on `Metric.ball x₀ R`. -/
def ballDirichletGreenTensor (G ν : ℝ) (x₀ : ℝ²) (R : ℝ) (x y : ℝ²) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  kelvinDisplacementKernel G ν x y - ballDirichletGreenCorrector G ν x₀ R x y
/-- Unfolds `ballDirichletGreenTensor`. -/
theorem ballDirichletGreenTensor_def (G ν : ℝ) (x₀ : ℝ²) (R : ℝ) (x y : ℝ²) :
    ballDirichletGreenTensor G ν x₀ R x y =
      kelvinDisplacementKernel G ν x y - ballDirichletGreenCorrector G ν x₀ R x y := by rfl

private lemma kernelColumnField_ballDirichletGreenCorrector (G ν : ℝ) (x₀ : ℝ²) (R : ℝ)
    (x : ℝ²) (l : Fin 2) :
    kernelColumnField (ballDirichletGreenCorrector G ν x₀ R) x l = fun y ↦
      let p := diskCorrectorPotentials G ν R (planarComplexEquiv (x - x₀)) l
      biharmonicDiskField R p.1 p.2.1 p.2.2 (y - x₀) := by
  ext y i
  rw [kernelColumnField_apply, ballDirichletGreenCorrector_def]
  fin_cases l <;> simp

private lemma contDiffOn_and_compat_diskCorrectorPotentials (G ν : ℝ) {R : ℝ} (hR : 0 < R)
    (h4 : 3 - 4 * ν ≠ 0) (z : ℂ) (l : Fin 2) :
    let p := diskCorrectorPotentials G ν R z l
    ContDiffOn ℂ 3 p.1 (diskReflectDomain R z) ∧
      ContDiffOn ℂ 3 p.2.1 (diskReflectDomain R z) ∧
      ContDiffOn ℂ 3 p.2.2 (diskReflectDomain R z) ∧
      ∃ c_const : ℂ, ∀ w ∈ diskReflectDomain R z,
        deriv p.1 w + Complex.I * deriv p.2.1 w - 2 * (3 - 4 * ν : ℂ) * w * p.2.2 w = c_const := by
  let C₀ : ℂ := (1 / (8 * Real.pi * G * (1 - ν)) : ℝ)
  let κ : ℂ := (3 - 4 * ν : ℝ)
  let zb : ℂ := starRingEnd ℂ z
  let Rc2 : ℂ := (R : ℂ) ^ 2
  let D : ℂ → ℂ := fun w ↦ Rc2 - zb * w
  let f_z : ℂ → ℂ := fun w ↦ w * (w - z) / D w
  let Ψ : ℂ → ℂ := fun w ↦ κ * ((Real.log R : ℂ) - Complex.log (D w)) + (1 / 2 : ℂ)
  let d_A : ℂ → ℂ := fun w ↦ zb ^ 2 / (Rc2 * D w)
  let d_B : ℂ → ℂ := fun w ↦ ((Rc2 - z * zb) / Rc2) * ((2 * Rc2 - zb * w) / (D w) ^ 2)
  have hRc2_ne : Rc2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hR.ne')
  have hκ_ne : κ ≠ 0 := Complex.ofReal_ne_zero.mpr h4
  have hc_fz : ContDiffOn ℂ 3 f_z (diskReflectDomain R z) := fun w hw ↦ by
    have hD_ne := Complex.slitPlane_ne_zero (denom_mem_slitPlane_of_mem_diskReflectDomain hw)
    have hD : ContDiffAt ℂ 3 D w := contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)
    exact ((contDiffAt_id.mul (contDiffAt_id.sub contDiffAt_const)).div hD hD_ne).contDiffWithinAt
  have hc_Ψ : ContDiffOn ℂ 3 Ψ (diskReflectDomain R z) := fun w hw ↦ by
    have hslit : D w ∈ Complex.slitPlane := denom_mem_slitPlane_of_mem_diskReflectDomain hw
    have hD : ContDiffAt ℂ 3 D w := contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)
    have hlog : ContDiffAt ℂ 3 (fun ζ ↦ Complex.log (D ζ)) w :=
      ContDiffAt.comp w (f := D) (g := Complex.log) (Complex.contDiffAt_log hslit) hD
    exact ((contDiffAt_const.mul (contDiffAt_const.sub hlog)).add
      contDiffAt_const).contDiffWithinAt
  have hc_dA : ContDiffOn ℂ 3 d_A (diskReflectDomain R z) := fun w hw ↦ by
    have hD_ne := Complex.slitPlane_ne_zero (denom_mem_slitPlane_of_mem_diskReflectDomain hw)
    have hD : ContDiffAt ℂ 3 D w := contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)
    exact (contDiffAt_const.div (contDiffAt_const.mul hD)
      (mul_ne_zero hRc2_ne hD_ne)).contDiffWithinAt
  have hc_dB : ContDiffOn ℂ 3 d_B (diskReflectDomain R z) := fun w hw ↦ by
    have hD_ne := Complex.slitPlane_ne_zero (denom_mem_slitPlane_of_mem_diskReflectDomain hw)
    have hD : ContDiffAt ℂ 3 D w := contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)
    exact (contDiffAt_const.mul ((contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).div
      (hD.pow 2) (pow_ne_zero 2 hD_ne))).contDiffWithinAt
  have hder_Ψ_fz : ∀ w ∈ diskReflectDomain R z,
      HasDerivAt Ψ (κ * (zb / D w)) w ∧
        HasDerivAt f_z (((2 * w - z) * D w + w * (w - z) * zb) / (D w) ^ 2) w := fun w hw ↦ by
    have hslit : D w ∈ Complex.slitPlane := denom_mem_slitPlane_of_mem_diskReflectDomain hw
    have hD_ne : D w ≠ 0 := Complex.slitPlane_ne_zero hslit
    have hdD : HasDerivAt D (-zb) w :=
      ((hasDerivAt_const w Rc2).fun_sub ((hasDerivAt_id w).const_mul zb)).congr_deriv (by simp)
    have hdlog : HasDerivAt (fun ζ ↦ Complex.log (D ζ)) (-zb / D w) w := hdD.clog hslit
    have hdΨ : HasDerivAt Ψ (κ * (zb / D w)) w :=
      ((((hasDerivAt_const w (Real.log R : ℂ)).fun_sub hdlog).const_mul κ).add_const
        (1 / 2 : ℂ)).congr_deriv (by ring)
    have hdN : HasDerivAt (fun ζ ↦ ζ * (ζ - z)) (2 * w - z) w :=
      ((hasDerivAt_id w).fun_mul ((hasDerivAt_id w).sub_const z)).congr_deriv (by simp; ring)
    have hdfz : HasDerivAt f_z (((2 * w - z) * D w + w * (w - z) * zb) / (D w) ^ 2) w :=
      (hdN.div hdD hD_ne).congr_deriv (by ring)
    exact ⟨hdΨ, hdfz⟩
  fin_cases l
  · simp only [Fin.zero_eta, diskCorrectorPotentials, ↓reduceIte]
    refine ⟨contDiffOn_const.mul (hc_Ψ.add (contDiffOn_const.mul hc_fz)),
      contDiffOn_const.mul (contDiffOn_const.mul hc_fz),
      contDiffOn_const.mul ((contDiffOn_const.mul hc_dA).add hc_dB),
      ⟨C₀ * (κ * zb - z) / Rc2, fun w hw ↦ ?_⟩⟩
    obtain ⟨hdΨ, hdfz⟩ := hder_Ψ_fz w hw
    have hD_def : Rc2 - zb * w ≠ 0 :=
      Complex.slitPlane_ne_zero (denom_mem_slitPlane_of_mem_diskReflectDomain hw)
    have hd0 : deriv (fun ζ ↦ C₀ * (Ψ ζ + (1 / 2 : ℂ) * f_z ζ)) w =
        C₀ * (κ * (zb / D w) + (1 / 2 : ℂ) *
          (((2 * w - z) * D w + w * (w - z) * zb) / (D w) ^ 2)) :=
      ((hdΨ.fun_add (hdfz.const_mul (1 / 2 : ℂ))).const_mul C₀).deriv
    have hd1 : deriv (fun ζ ↦ C₀ * ((-Complex.I / 2) * f_z ζ)) w =
        C₀ * ((-Complex.I / 2) * (((2 * w - z) * D w + w * (w - z) * zb) / (D w) ^ 2)) :=
      ((hdfz.const_mul (-Complex.I / 2)).const_mul C₀).deriv
    change deriv (fun ζ ↦ C₀ * (Ψ ζ + (1 / 2 : ℂ) * f_z ζ)) w +
        Complex.I * deriv (fun ζ ↦ C₀ * ((-Complex.I / 2) * f_z ζ)) w -
        2 * (3 - 4 * ν : ℂ) * w * ((C₀ / (2 * κ)) * (κ * d_A w + d_B w)) =
      C₀ * (κ * zb - z) / Rc2
    rw [hd0, hd1, show (2 : ℂ) * (3 - 4 * ν : ℂ) = 2 * κ by simp [κ]]
    have hI_elim (X : ℂ) :
        Complex.I * (C₀ * ((-Complex.I / 2) * X)) = C₀ * ((1 / 2 : ℂ) * X) := by
      calc Complex.I * (C₀ * ((-Complex.I / 2) * X))
        _ = C₀ * (-(Complex.I * Complex.I) / 2 * X) := by ring
        _ = C₀ * ((1 / 2 : ℂ) * X) := by rw [Complex.I_mul_I]; ring
    rw [hI_elim]
    dsimp only [d_A, d_B, D]
    field_simp [hRc2_ne, hD_def, hκ_ne]
    ring
  · simp only [Fin.mk_one, diskCorrectorPotentials, one_ne_zero, ↓reduceIte]
    refine ⟨contDiffOn_const.mul (contDiffOn_const.mul hc_fz),
      contDiffOn_const.mul (hc_Ψ.sub (contDiffOn_const.mul hc_fz)),
      contDiffOn_const.mul ((contDiffOn_const.mul hc_dA).sub (contDiffOn_const.mul hc_dB)),
      ⟨C₀ * Complex.I * (κ * zb + z) / Rc2, fun w hw ↦ ?_⟩⟩
    obtain ⟨hdΨ, hdfz⟩ := hder_Ψ_fz w hw
    have hD_def : Rc2 - zb * w ≠ 0 :=
      Complex.slitPlane_ne_zero (denom_mem_slitPlane_of_mem_diskReflectDomain hw)
    have hd0 : deriv (fun ζ ↦ C₀ * ((-Complex.I / 2) * f_z ζ)) w =
        C₀ * ((-Complex.I / 2) * (((2 * w - z) * D w + w * (w - z) * zb) / (D w) ^ 2)) :=
      ((hdfz.const_mul (-Complex.I / 2)).const_mul C₀).deriv
    have hd1 : deriv (fun ζ ↦ C₀ * (Ψ ζ - (1 / 2 : ℂ) * f_z ζ)) w =
        C₀ * (κ * (zb / D w) - (1 / 2 : ℂ) *
          (((2 * w - z) * D w + w * (w - z) * zb) / (D w) ^ 2)) :=
      ((hdΨ.fun_sub (hdfz.const_mul (1 / 2 : ℂ))).const_mul C₀).deriv
    change deriv (fun ζ ↦ C₀ * ((-Complex.I / 2) * f_z ζ)) w +
        Complex.I * deriv (fun ζ ↦ C₀ * (Ψ ζ - (1 / 2 : ℂ) * f_z ζ)) w -
        2 * (3 - 4 * ν : ℂ) * w *
          ((C₀ / (2 * κ)) * (Complex.I * κ * d_A w - Complex.I * d_B w)) =
      C₀ * Complex.I * (κ * zb + z) / Rc2
    rw [hd0, hd1, show (2 : ℂ) * (3 - 4 * ν : ℂ) = 2 * κ by simp [κ]]
    dsimp only [d_A, d_B, D]
    have hlhs_I : C₀ * (-Complex.I / 2 *
          (((2 * w - z) * (Rc2 - zb * w) + w * (w - z) * zb) / (Rc2 - zb * w) ^ 2)) +
        Complex.I * (C₀ * (κ * (zb / (Rc2 - zb * w)) - 1 / 2 *
          (((2 * w - z) * (Rc2 - zb * w) + w * (w - z) * zb) / (Rc2 - zb * w) ^ 2))) -
        2 * κ * w * (C₀ / (2 * κ) *
          (Complex.I * κ * (zb ^ 2 / (Rc2 * (Rc2 - zb * w))) -
            Complex.I * ((Rc2 - z * zb) / Rc2 * ((2 * Rc2 - zb * w) / (Rc2 - zb * w) ^ 2)))) =
        Complex.I * (C₀ * (κ * (zb / (Rc2 - zb * w)) -
          (((2 * w - z) * (Rc2 - zb * w) + w * (w - z) * zb) / (Rc2 - zb * w) ^ 2)) -
          2 * κ * w * (C₀ / (2 * κ) *
            (κ * (zb ^ 2 / (Rc2 * (Rc2 - zb * w))) -
              (Rc2 - z * zb) / Rc2 * ((2 * Rc2 - zb * w) / (Rc2 - zb * w) ^ 2)))) := by ring
    rw [hlhs_I, show C₀ * Complex.I * (κ * zb + z) / Rc2 =
      Complex.I * (C₀ * (κ * zb + z) / Rc2) by ring]
    congr 1
    field_simp [hRc2_ne, hD_def, hκ_ne]
    ring

private lemma planeStrainElasticOp_comp_sub_const {E ν : ℝ} {u : ℝ² → ℝ²} {y x₀ : ℝ²}
    (hu : ContDiffAt ℝ 2 u (y - x₀)) :
    planeStrainElasticOp E ν (fun p ↦ u (p - x₀)) y = planeStrainElasticOp E ν u (y - x₀) := by
  have hp_sub (f : ℝ² → ℝ) (q : ℝ²) (hf : DifferentiableAt ℝ f (q - x₀)) (j : Fin 2) :
      planarRealPartial j (fun p ↦ f (p - x₀)) q = planarRealPartial j f (q - x₀) := by
    have hd_sub : HasFDerivAt (fun p : ℝ² ↦ p - x₀) (ContinuousLinearMap.id ℝ ℝ²) q :=
      (hasFDerivAt_id q).sub_const x₀
    have hd : HasFDerivAt (fun p : ℝ² ↦ f (p - x₀)) (fderiv ℝ f (q - x₀)) q :=
      hf.hasFDerivAt.comp q hd_sub
    rw [hasFDerivAt_planarRealPartial hd j, planarRealPartial_def]
  have hvoigt_nhds (k : Fin 3) :
      (fun p ↦ planeStrainVoigtStress E ν (fun r ↦ u (r - x₀)) p k) =ᶠ[𝓝 y]
        fun p ↦ planeStrainVoigtStress E ν u (p - x₀) k := by
    have hmem : (fun p : ℝ² ↦ p - x₀) ⁻¹' {w | ContDiffAt ℝ 2 u w} ∈ 𝓝 y :=
      ((continuous_id.sub continuous_const).continuousAt (x := y)).preimage_mem_nhds
        (hu.eventually (by simp))
    filter_upwards [hmem] with p hp
    have hp_c2 : ContDiffAt ℝ 2 u (p - x₀) := hp
    have hdu : DifferentiableAt ℝ u (p - x₀) := hp_c2.differentiableAt (by norm_num)
    have hv_eq : planeStrainVoigtOp (fun r ↦ u (r - x₀)) p = planeStrainVoigtOp u (p - x₀) := by
      ext m; fin_cases m
      · simp only [Fin.zero_eta, planeStrainVoigtOp_zero_apply]
        exact hp_sub _ p (differentiableAt_planarCoord hdu 0) 0
      · simp only [Fin.mk_one, planeStrainVoigtOp_one_apply]
        exact hp_sub _ p (differentiableAt_planarCoord hdu 1) 1
      · simp only [Fin.reduceFinMk, planeStrainVoigtOp_two_apply]
        rw [hp_sub _ p (differentiableAt_planarCoord hdu 0) 1,
          hp_sub _ p (differentiableAt_planarCoord hdu 1) 0]
    simp [planeStrainVoigtStress_def, hv_eq]
  ext i; fin_cases i
  · change planeStrainElasticOp E ν (fun p ↦ u (p - x₀)) y 0 =
      planeStrainElasticOp E ν u (y - x₀) 0
    simp only [planeStrainElasticOp_def, planeStressVoigtDivOp_zero_apply]
    rw [planarRealPartial_congr_nhds 0 (hvoigt_nhds 0),
      planarRealPartial_congr_nhds 1 (hvoigt_nhds 2),
      hp_sub _ y (differentiableAt_voigtStress_coord hu 0) 0,
      hp_sub _ y (differentiableAt_voigtStress_coord hu 2) 1]
  · change planeStrainElasticOp E ν (fun p ↦ u (p - x₀)) y 1 =
      planeStrainElasticOp E ν u (y - x₀) 1
    simp only [planeStrainElasticOp_def, planeStressVoigtDivOp_one_apply]
    rw [planarRealPartial_congr_nhds 1 (hvoigt_nhds 1),
      planarRealPartial_congr_nhds 0 (hvoigt_nhds 2),
      hp_sub _ y (differentiableAt_voigtStress_coord hu 1) 1,
      hp_sub _ y (differentiableAt_voigtStress_coord hu 2) 0]

private lemma ballDirichletGreenCorrector_eq_kelvin_on_sphere (G ν : ℝ) (x₀ : ℝ²) {R : ℝ}
    (hR : 0 < R) {x y : ℝ²} (hx : x ∈ ball x₀ R) (hy : y ∈ sphere x₀ R) :
    ballDirichletGreenCorrector G ν x₀ R x y = kelvinDisplacementKernel G ν x y := by
  have hkel_trans :
      kelvinDisplacementKernel G ν x y = kelvinDisplacementKernel G ν (x - x₀) (y - x₀) := by
    conv_lhs =>
      rw [← sub_add_cancel x x₀, ← sub_add_cancel y x₀, kelvinDisplacementKernel_add_right]
  rw [hkel_trans, ballDirichletGreenCorrector_def]
  set xr := x - x₀; set yr := y - x₀; set z := planarComplexEquiv xr; set w := planarComplexEquiv yr
  have hxr : ‖xr‖ < R := by simpa [xr, mem_ball, dist_eq_norm] using hx
  have hyr : ‖yr‖ = R := by simpa [yr, mem_sphere, dist_eq_norm] using hy
  have hne : xr ≠ yr := fun h ↦ by linarith [congr_arg norm h]
  have hr_pos : 0 < ‖yr - xr‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hw_norm : ‖w‖ = R := by rw [planarComplexEquiv.norm_map, hyr]
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (hw_norm.symm ▸ hR.ne')
  have hrad0 : diskRadResidual R yr = 0 := by
    have hnsq : yr 0 ^ 2 + yr 1 ^ 2 = R ^ 2 := by
      rw [← hyr, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq]
    dsimp [diskRadResidual]; linarith
  have hbh (A₀ A₁ Q : ℂ → ℂ) :
      biharmonicDiskField R A₀ A₁ Q yr = WithLp.toLp 2 ![(A₀ w).re, (A₁ w).re] := by
    ext k; fin_cases k <;> simp [biharmonicDiskField_def, hrad0, w]
  have hD_fact : (R : ℂ) ^ 2 - starRingEnd ℂ z * w = w * starRingEnd ℂ (w - z) := by
    have hww : w * starRingEnd ℂ w = (R : ℂ) ^ 2 := by rw [Complex.mul_conj', hw_norm]
    rw [map_sub, mul_sub, hww, mul_comm w (starRingEnd ℂ z)]
  have hwz_norm : ‖w - z‖ = ‖yr - xr‖ := by rw [← map_sub, planarComplexEquiv.norm_map]
  have hlog_re : ((Real.log R : ℂ) - Complex.log ((R : ℂ) ^ 2 - starRingEnd ℂ z * w)).re =
      Real.log (1 / ‖yr - xr‖) := by
    rw [Complex.sub_re, Complex.ofReal_re, Complex.log_re, hD_fact, norm_mul, hw_norm,
      Complex.norm_conj, hwz_norm, Real.log_mul hR.ne' hr_pos.ne',
      Real.log_div one_ne_zero hr_pos.ne', Real.log_one]; ring
  have hfz_eq : w * (w - z) / ((R : ℂ) ^ 2 - starRingEnd ℂ z * w) =
      (w - z) ^ 2 / (‖yr - xr‖ ^ 2 : ℂ) := by
    have hprod : (w - z) * starRingEnd ℂ (w - z) = (‖yr - xr‖ ^ 2 : ℂ) := by
      rw [Complex.mul_conj', hwz_norm]
    rw [hD_fact, mul_div_mul_left _ _ hw_ne, ← hprod, sq,
      mul_div_mul_left _ _ (sub_ne_zero.mpr fun hwz ↦ hne (planarComplexEquiv.injective hwz.symm))]
  have hdx_dy : (yr 0 - xr 0) ^ 2 + (yr 1 - xr 1) ^ 2 = ‖yr - xr‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq]
  have hwz_re : (w - z).re = yr 0 - xr 0 := by simp [w, z]
  have hwz_im : (w - z).im = yr 1 - xr 1 := by simp [w, z]
  have hhalf_re (u_c : ℂ) : ((1 / 2 : ℂ) * u_c).re = u_c.re / 2 := by
    rw [one_div_mul_eq_div, Complex.div_ofNat_re]
  have hhalf_one : (1 / 2 : ℂ).re = 1 / 2 := by simp
  have hfz_re : ((1 / 2 : ℂ) * (w * (w - z) / ((R : ℂ) ^ 2 - starRingEnd ℂ z * w))).re =
      ((yr 0 - xr 0) ^ 2 - (yr 1 - xr 1) ^ 2) / (2 * ‖yr - xr‖ ^ 2) := by
    rw [hhalf_re, hfz_eq, sq, ← Complex.ofReal_pow, Complex.div_ofReal_re, Complex.mul_re,
      hwz_re, hwz_im]; ring
  have hfz_im : ((-Complex.I / 2) * (w * (w - z) / ((R : ℂ) ^ 2 - starRingEnd ℂ z * w))).re =
      (yr 0 - xr 0) * (yr 1 - xr 1) / ‖yr - xr‖ ^ 2 := by
    rw [hfz_eq, sq, ← Complex.ofReal_pow]
    simp only [Complex.mul_re, Complex.mul_im, Complex.div_ofReal_re, Complex.div_ofReal_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im, hwz_re, hwz_im]; ring
  ext i l; dsimp only [Matrix.of_apply]; rw [hbh, hbh]; dsimp only [diskCorrectorPotentials]
  fin_cases i <;> fin_cases l <;>
    simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero, zero_ne_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, kelvinDisplacementKernel_apply, mul_one, mul_zero]
  · rw [Complex.re_ofReal_mul, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul,
      hlog_re, hhalf_one, hfz_re]
    congr 1; field_simp [hr_pos.ne']; linear_combination -hdx_dy
  · rw [Complex.re_ofReal_mul, hfz_im]; congr 1; field_simp [hr_pos.ne']; ring
  · rw [Complex.re_ofReal_mul, hfz_im]; congr 1; field_simp [hr_pos.ne']; ring
  · rw [Complex.re_ofReal_mul, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul,
      hlog_re, hhalf_one, hfz_re]
    congr 1; field_simp [hr_pos.ne']; linear_combination -hdx_dy

/-- **Closed-Form Plane-Strain Dirichlet Green's Tensor Theorem on `Metric.ball x₀ R`**: for any
center `x₀ : ℝ²`, radius `R > 0`, and non-degenerate moduli ($E \ne 0$, $1 + \nu \ne 0$,
$1 - 2\nu \ne 0$, $1 - \nu \ne 0$, $3 - 4\nu \ne 0$), `ballDirichletGreenTensor` and
`ballDirichletGreenCorrector` form a genuine plane-strain Dirichlet-type Green's tensor on
`Metric.ball x₀ R`. -/
theorem isDirichletGreenTensor_ballDirichletGreenTensor (x₀ : ℝ²) {R E ν : ℝ} (hR : 0 < R)
    (_hE : E ≠ 0) (h1 : 1 + ν ≠ 0) (h2 : 1 - 2 * ν ≠ 0) (_h3 : 1 - ν ≠ 0)
    (h4 : 3 - 4 * ν ≠ 0) :
    let G := shearModulus E ν
    IsDirichletGreenTensor E ν (ball x₀ R)
      (ballDirichletGreenTensor G ν x₀ R) (ballDirichletGreenCorrector G ν x₀ R) := by
  intro G x hx
  let z := planarComplexEquiv (x - x₀)
  let V_ℂ := diskReflectDomain R z
  let V : Set ℝ² := (fun y : ℝ² ↦ y - x₀) ⁻¹' (planarComplexEquiv ⁻¹' V_ℂ)
  have hx0 : x - x₀ ∈ ball (0 : ℝ²) R := by simpa [mem_ball, dist_eq_norm] using hx
  have hV_open : IsOpen V :=
    ((isOpen_diskReflectDomain R z).preimage planarComplexEquiv.continuous).preimage
      (continuous_id.sub continuous_const)
  have hcl_V : closure (ball x₀ R) ⊆ V := by
    rw [closure_ball x₀ hR.ne']
    intro y hy
    have hy0 : y - x₀ ∈ closedBall (0 : ℝ²) R := by simpa [mem_closedBall, dist_eq_norm] using hy
    exact closedBall_subset_preimage_diskReflectDomain hR hx0 hy0
  refine ⟨fun y ↦ rfl, ⟨V, hV_open, hcl_V, fun l ↦ ?_⟩, fun l y hy ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨hc0, hc1, hcQ, _⟩ := contDiffOn_and_compat_diskCorrectorPotentials G ν hR h4 z l
    rw [kernelColumnField_ballDirichletGreenCorrector]
    have hbase := (contDiffOn_biharmonicDiskField (isOpen_diskReflectDomain R z) R hc0 hc1
      hcQ).of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)
    exact hbase.comp (contDiff_id.sub contDiff_const).contDiffOn fun y hy ↦ hy
  · obtain ⟨hc0, hc1, hcQ, c_const, hcompat⟩ :=
      contDiffOn_and_compat_diskCorrectorPotentials G ν hR h4 z l
    rw [kernelColumnField_ballDirichletGreenCorrector]
    have hyV : planarComplexEquiv (y - x₀) ∈ V_ℂ := hcl_V (subset_closure hy)
    have hc2_u : ContDiffAt ℝ 2
        (biharmonicDiskField R (diskCorrectorPotentials G ν R z l).1
          (diskCorrectorPotentials G ν R z l).2.1 (diskCorrectorPotentials G ν R z l).2.2)
        (y - x₀) :=
      ((contDiffOn_biharmonicDiskField (isOpen_diskReflectDomain R z) R hc0 hc1 hcQ).contDiffAt
        (((isOpen_diskReflectDomain R z).preimage planarComplexEquiv.continuous).mem_nhds
          hyV)).of_le (by norm_num)
    rw [planeStrainElasticOp_comp_sub_const hc2_u]
    exact planeStrainElasticOp_biharmonicDiskField_eq_zero h1 h2 (isOpen_diskReflectDomain R z)
      hc0 hc1 hcQ hcompat hyV
  · rw [frontier_ball x₀ hR.ne'] at hy
    rw [ballDirichletGreenTensor_def,
      ballDirichletGreenCorrector_eq_kelvin_on_sphere G ν x₀ hR hx hy, sub_self]

/-- Physical-parameter specialization of `isDirichletGreenTensor_ballDirichletGreenTensor` for
`0 < R`, `0 < E`, `-1 < ν`, and `ν < 1 / 2`. -/
theorem isDirichletGreenTensor_ballDirichletGreenTensor_of_pos (x₀ : ℝ²) {R E ν : ℝ}
    (hR : 0 < R) (hE : 0 < E) (hν₁ : -1 < ν) (hν₂ : ν < 1 / 2) :
    let G := shearModulus E ν
    IsDirichletGreenTensor E ν (ball x₀ R)
      (ballDirichletGreenTensor G ν x₀ R) (ballDirichletGreenCorrector G ν x₀ R) :=
  isDirichletGreenTensor_ballDirichletGreenTensor x₀ hR hE.ne' (by linarith) (by linarith)
    (by linarith) (by linarith)

/-- **Concrete Closed-Form Boundary Integral Representation on `Metric.ball x₀ R` (Eq. (8))**: for
physical moduli `0 < E`, `-1 < ν < 1 / 2` and any classical $C^2$ Dirichlet solution `u` on
`Metric.ball x₀ R` with boundary displacement `u_b` on `Metric.sphere x₀ R`, `u x` at every interior
point `x ∈ ball x₀ R` is given unconditionally by integrating `u_b` against the closed-form disk
Dirichlet Green's traction kernel. -/
theorem ball_dirichlet_green_representation {x₀ : ℝ²} {R E ν : ℝ} (hR : 0 < R) (hE : 0 < E)
    (hν₁ : -1 < ν) (hν₂ : ν < 1 / 2) {U : Set ℝ²} (hU : IsOpen U) (hsub : closedBall x₀ R ⊆ U)
    {u u_b : ℝ² → ℝ²} (hu : ContDiffOn ℝ 2 u U)
    (hsol : IsClassicalElasticDirichletSolution E ν (ball x₀ R) u u_b)
    {x : ℝ²} (hx : x ∈ ball x₀ R) :
    let G := shearModulus E ν
    let H := ballDirichletGreenCorrector G ν x₀ R
    u x =
      -(∫ θ in (0 : ℝ)..(2 * Real.pi),
        R • WithLp.toLp 2
          ((dirichletGreenTractionKernel G ν H x (x₀ + R • planarUnitCircle θ)
              (planarUnitCircle θ)).transpose.mulVec
            (WithLp.ofLp (u_b (x₀ + R • planarUnitCircle θ))))) := by
  intro G H
  let γ := circleMap (planarComplexEquiv x₀) R
  have hD := planarJordanInterior_circleMap x₀ hR
  have hcl : closure (planarJordanInterior γ 0 (2 * Real.pi)) = closedBall x₀ R := by
    rw [hD, closure_ball x₀ hR.ne']
  have hclosed : γ 0 = γ (2 * Real.pi) := by
    simpa [γ] using (periodic_circleMap (planarComplexEquiv x₀) R 0).symm
  have hG : IsDirichletGreenTensor E ν (planarJordanInterior γ 0 (2 * Real.pi))
      (ballDirichletGreenTensor G ν x₀ R) H :=
    hD.symm ▸ isDirichletGreenTensor_ballDirichletGreenTensor_of_pos x₀ hR hE hν₁ hν₂
  have hrep := eq_neg_integral_traction_of_isClassicalElasticDirichletSolution Real.two_pi_pos
    (TauCeti.absolutelyContinuousOnInterval_circleMap _ R 0 (2 * Real.pi)) hclosed
    (injOn_circleMap_of_abs_sub_le' hR.ne' (by simp)) hE.ne' (by linarith) (by linarith)
    (by linarith) hU (hcl.symm ▸ hsub) hu (hD.symm ▸ hsol) hG
  dsimp only at hrep
  rw [hrep x (hD.symm ▸ hx)]
  congr 1
  have hnorm_d (θ : ℝ) : ‖deriv (fun s ↦ planarComplexEquiv.symm (γ s)) θ‖ = R := by
    rw [norm_deriv_planarComplexEquiv_symm_comp, deriv_circleMap, norm_mul, Complex.norm_I,
      mul_one, norm_circleMap_zero, abs_of_pos hR]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [hnorm_d θ, planarComplexEquiv_symm_circleMap, jordanOutwardUnitNormal_circleMap x₀ hR]

end Papers.arxiv_2602_23703
