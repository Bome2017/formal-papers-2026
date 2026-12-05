module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuliano Pretti, Robert E. Bird, William M.
   Coombs, Charles E. Augarde, "Caveats on formulating finite elasto-plasticity in curvilinear
   coordinates", arXiv:2603.08220 (v1), https://arxiv.org/abs/2603.08220. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2603_08220.Defs
public import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
public import TauCeti.Analysis.Matrix.Exponential.Log
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Elasto-Plastic Jacobians, Stress, Piola Identity, and Equilibrium (`arXiv:2603.08220v1`)

Formalization of Section 3.8 (Goodbrake intermediate metric and elasto-plastic Jacobian
factorization) and Section 4 (stress measures, angular momentum symmetry, Nanson's formula,
curvilinear Piola identity, and strong/weak UL/TL equilibrium equivalence) of Pretti, Bird,
Coombs, and Augarde (`arXiv:2603.08220v1`) under standard Lean axioms.

## Main declarations

* Section 3.8: `isSymm_goodbrakeMetric`, `goodbrakeMetric_inv`,
  `curvilinearLeftCG_elastic_goodbrake`, `det_goodbrakeMetric`, `sqrt_det_goodbrakeMetric`,
  `elasticJacobian_eq_goodbrake_ratio`, `curvilinearJacobian_eq_elastic_mul_plastic`,
  `elasticJacobian_eq_exp_trace`.
* Section 4.1: `kirchhoffStress_eq_plasticJacobian_smul_semi`,
  `firstPiolaKirchhoff_mul_transpose`, `firstPiolaKirchhoff_mul_transpose_apply`,
  `cauchy_symm_iff_pk1_symm`, `nanson_formula_curvilinear`,
  `firstPiolaKirchhoff_mulVec_eq_cauchy`.
* Sections 4.3–4.4: `sum_christoffel_diag_eq_partialDeriv_log_sqrt_det`,
  `twoPointDivPK1_eq_jacobian_mul_covariantDiv`, `strong_equilibrium_UL_iff_TL`,
  `weak_equilibrium_integrand_UL_eq_TL`, `weak_equilibrium_integrand_mixed_UL_eq_TL`,
  `weak_equilibrium_volume_UL_eq_TL`.

## Source correspondence

* `MainArxiv.tex` (`arXiv:2603.08220v1`):
  Section 3.8 (lines 1016–1124), Section 4.1 (lines 1138–1187), Sections 4.3–4.4
  (lines 1208–1313).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_08220

open Matrix PaperLib

/-! ### Bridges for Matrix Exponential Norms -/

section OperatorExpBridge

open scoped Matrix.Norms.Operator

private noncomputable def opExp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : Matrix ι ι ℝ := NormedSpace.exp A

private lemma opExp_series {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (i j : ι) :
    HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (A ^ k) i j) (opExp A i j) :=
  Matrix.exp_series_hasSum_exp_apply A i j

private lemma opExp_eq_mul_half {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    opExp A = opExp ((1 / 2 : ℝ) • A) * opExp ((1 / 2 : ℝ) • A) :=
  Matrix.exp_eq_mul_exp_half A

private lemma det_opExp {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    (opExp A).det = Real.exp A.trace := by rw [opExp, Matrix.det_exp, Real.exp_eq_exp_ℝ]

end OperatorExpBridge

section L2OpExpBridge

open scoped Matrix.Norms.L2Operator

private lemma l2Op_exp_eq_opExp {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    NormedSpace.exp A = opExp A := by
  ext i j; exact (Matrix.exp_series_hasSum_exp_apply A i j).unique (opExp_series A i j)

/-! ### 1. Goodbrake Intermediate Metric and Elasto-Plastic Jacobians (Section 3.8) -/

/-- Symmetry of the Goodbrake pulled-back intermediate metric `g̊ = Xpᵀ * G₀ * Xp`. -/
theorem isSymm_goodbrakeMetric {ι : Type*} [Fintype ι]
    (G₀ Xp : Matrix ι ι ℝ) (hG₀ : G₀.IsSymm) : (goodbrakeMetric G₀ Xp).IsSymm := by
  rw [goodbrakeMetric_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hG₀.eq, Matrix.mul_assoc]

/-- Inverse of the Goodbrake pulled-back intermediate metric (`eq:goodbrake_metric`):
`(Xpᵀ * G₀ * Xp)⁻¹ = Xp⁻¹ * G₀⁻¹ * Xpᵀ⁻¹`. -/
theorem goodbrakeMetric_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G₀ Xp : Matrix ι ι ℝ) (hG₀ : IsUnit G₀.det) (hXp : IsUnit Xp.det) :
    (goodbrakeMetric G₀ Xp)⁻¹ = Xp⁻¹ * G₀⁻¹ * Xpᵀ⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [goodbrakeMetric_def]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Xp Xp⁻¹, Matrix.mul_nonsing_inv Xp hXp, Matrix.one_mul,
    ← Matrix.mul_assoc G₀ G₀⁻¹, Matrix.mul_nonsing_inv G₀ hG₀, Matrix.one_mul,
    Matrix.mul_nonsing_inv Xpᵀ (by rwa [Matrix.det_transpose])]

/-- Goodbrake metric rewrite of the elastic left Cauchy-Green tensor (Eq. (1048)–(1058)):
when `X = Xe * Xp`, `b^e = X * g̊⁻¹ * Xᵀ * Gₜ`. -/
theorem curvilinearLeftCG_elastic_goodbrake {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G₀ Gₜ X Xe Xp : Matrix ι ι ℝ) (hX : X = Xe * Xp)
    (hG₀ : IsUnit G₀.det) (hXp : IsUnit Xp.det) :
    curvilinearLeftCG G₀ Gₜ Xe = X * (goodbrakeMetric G₀ Xp)⁻¹ * Xᵀ * Gₜ := by
  rw [curvilinearLeftCG_def, metricAdjoint_def, hX, Matrix.transpose_mul,
    goodbrakeMetric_inv G₀ Xp hG₀ hXp]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Xp Xp⁻¹, Matrix.mul_nonsing_inv Xp hXp, Matrix.one_mul,
    ← Matrix.mul_assoc Xpᵀ⁻¹ Xpᵀ,
    Matrix.nonsing_inv_mul Xpᵀ (by rwa [Matrix.det_transpose]), Matrix.one_mul]

/-- Determinant of the Goodbrake intermediate metric `det(g̊) = (det Xp)^2 * det(G₀)`. -/
theorem det_goodbrakeMetric {ι : Type*} [Fintype ι] [DecidableEq ι] (G₀ Xp : Matrix ι ι ℝ) :
    (goodbrakeMetric G₀ Xp).det = Xp.det ^ 2 * G₀.det := by
  rw [goodbrakeMetric_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring

/-- Square root determinant identity `√(det g̊) = det(Xp) * √(det G₀)` for `0 ≤ det(Xp)`. -/
theorem sqrt_det_goodbrakeMetric {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G₀ Xp : Matrix ι ι ℝ) (hXp : 0 ≤ Xp.det) :
    Real.sqrt (goodbrakeMetric G₀ Xp).det = Xp.det * Real.sqrt G₀.det := by
  rw [det_goodbrakeMetric, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hXp]

/-- Elastic Jacobian in terms of the total deformation gradient and the Goodbrake metric
(`eq:elastic_Jacobian`, Eq. (1076)–(1081)): `J^e = det(X) * √(det Gₜ) / √(det g̊)`. -/
theorem elasticJacobian_eq_goodbrake_ratio {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G₀ Gₜ X Xp be : Matrix ι ι ℝ)
    (hbe : be = X * (goodbrakeMetric G₀ Xp)⁻¹ * Xᵀ * Gₜ)
    (hX : 0 ≤ X.det) (hGₜ : 0 ≤ Gₜ.det) :
    elasticJacobian be = X.det * (Real.sqrt Gₜ.det / Real.sqrt (goodbrakeMetric G₀ Xp).det) := by
  have hdet : be.det = X.det ^ 2 * (Gₜ.det / (goodbrakeMetric G₀ Xp).det) := by
    rw [hbe, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv,
      Matrix.det_transpose, Ring.inverse_eq_inv']; ring
  rw [elasticJacobian_def, hdet, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hX, Real.sqrt_div hGₜ]

/-- Multiplicative split of the curvilinear volume Jacobian (`eq:elastic_and_plastic_Jacobians`,
Eq. (1085)–(1099)): `J = J^e * J^p`. -/
theorem curvilinearJacobian_eq_elastic_mul_plastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G₀ Gₜ X Xp be : Matrix ι ι ℝ)
    (hbe : be = X * (goodbrakeMetric G₀ Xp)⁻¹ * Xᵀ * Gₜ)
    (hG₀ : 0 < G₀.det) (hGₜ : 0 < Gₜ.det) (hXp : 0 < Xp.det) (hX : 0 ≤ X.det) :
    curvilinearJacobian G₀ Gₜ X = elasticJacobian be * plasticJacobian Xp := by
  rw [elasticJacobian_eq_goodbrake_ratio G₀ Gₜ X Xp be hbe hX hGₜ.le,
    sqrt_det_goodbrakeMetric G₀ Xp hXp.le, plasticJacobian_def, curvilinearJacobian_def]
  field_simp [(Real.sqrt_pos.mpr hG₀).ne', hXp.ne']

/-- Exponential and trace identity for the elastic Jacobian (Eq. (1111)–(1120)):
for positive definite `b^e`, `b^e = exp(ε^e) * exp(ε^e)` and
`J^e = det(exp(ε^e)) = exp(tr(ε^e))`. -/
theorem elasticJacobian_eq_exp_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (be : Matrix ι ι ℝ) (hbe : be.PosDef) :
    be = NormedSpace.exp (logarithmicStrain be) * NormedSpace.exp (logarithmicStrain be) ∧
      elasticJacobian be = (NormedSpace.exp (logarithmicStrain be)).det ∧
      elasticJacobian be = Real.exp (logarithmicStrain be).trace := by
  have hsplit : be =
      NormedSpace.exp (logarithmicStrain be) * NormedSpace.exp (logarithmicStrain be) := by
    conv_lhs => rw [← Matrix.PosDef.exp_cfc_log hbe, l2Op_exp_eq_opExp, opExp_eq_mul_half,
      ← l2Op_exp_eq_opExp, ← logarithmicStrain_def]
  have hdet_exp : (NormedSpace.exp (logarithmicStrain be)).det =
      Real.exp (logarithmicStrain be).trace := by rw [l2Op_exp_eq_opExp, det_opExp]
  have hje : elasticJacobian be = (NormedSpace.exp (logarithmicStrain be)).det := by
    rw [elasticJacobian_def]; conv_lhs => rw [hsplit, Matrix.det_mul, ← sq]
    exact Real.sqrt_sq (by rw [hdet_exp]; exact (Real.exp_pos _).le)
  exact ⟨hsplit, hje, hje.trans hdet_exp⟩

end L2OpExpBridge

/-! ### 2. Stress Measures, Angular Momentum Symmetry, and Nanson's Formula (Section 4.1) -/

/-- Relationship between Kirchhoff stress `τ = J σ` and semi-Kirchhoff stress `ζ = J^e σ`
when `J = J^e * J^p`: `τ = J^p • ζ` (`eq:semi_kirchhoff_stress`). -/
theorem kirchhoffStress_eq_plasticJacobian_smul_semi {ι : Type*} (Je Jp : ℝ) (σ : Matrix ι ι ℝ) :
    kirchhoffStress (Je * Jp) σ = Jp • semiKirchhoffStress Je σ := by
  rw [kirchhoffStress_def, semiKirchhoffStress_def, smul_smul, mul_comm]

/-- First Piola-Kirchhoff stress pushed forward by `Xᵀ` recovers Kirchhoff stress:
`P * Xᵀ = τ = J • σ`. -/
theorem firstPiolaKirchhoff_mul_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : ℝ) (X σ : Matrix ι ι ℝ) (hX : IsUnit X.det) :
    firstPiolaKirchhoff J X σ * Xᵀ = kirchhoffStress J σ := by
  rw [firstPiolaKirchhoff_def, kirchhoffStress_def, Matrix.smul_mul, Matrix.mul_assoc,
    ← Matrix.transpose_mul, Matrix.mul_nonsing_inv X hX, Matrix.transpose_one, Matrix.mul_one]

/-- Componentwise push-forward identity `∑ A, P^{aA} X^b_A = J σ^{ab}` (Eq. (1253)). -/
theorem firstPiolaKirchhoff_mul_transpose_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : ℝ) (X σ : Matrix ι ι ℝ) (hX : IsUnit X.det) (a b : ι) :
    ∑ A : ι, firstPiolaKirchhoff J X σ a A * X b A = J * σ a b := by
  simpa [Matrix.mul_apply, Matrix.transpose_apply, kirchhoffStress_apply] using
    congrFun (congrFun (firstPiolaKirchhoff_mul_transpose J X σ hX) a) b

/-- Balance of angular momentum symmetry equivalence (Eq. (1253)): for `J ≠ 0` and invertible
`X`, the Cauchy stress `σ` is symmetric if and only if `P * Xᵀ` is symmetric. -/
theorem cauchy_symm_iff_pk1_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : ℝ) (X σ : Matrix ι ι ℝ) (hJ : J ≠ 0) (hX : IsUnit X.det) :
    σ.IsSymm ↔ (firstPiolaKirchhoff J X σ * Xᵀ).IsSymm := by
  rw [firstPiolaKirchhoff_mul_transpose J X σ hX, kirchhoffStress_def, Matrix.IsSymm,
    Matrix.IsSymm, Matrix.transpose_smul]
  refine ⟨fun h ↦ by rw [h], fun h ↦ Matrix.ext fun a b ↦ ?_⟩
  exact mul_left_cancel₀ hJ (by simpa using congrFun (congrFun h a) b)

private lemma sqrt_det_metricMatrix {D : ℕ}
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {z : EuclideanSpace ℝ (Fin D)} (hz : 0 < Curvilinear.jacobianDet Φ z) :
    Real.sqrt (metricMatrix Φ z).det = Curvilinear.jacobianDet Φ z := by
  rw [metricMatrix_def, Matrix.det_mul, Matrix.det_transpose,
    ← Curvilinear.jacobianDet_eq_det, ← sq, Real.sqrt_sq hz.le]

/-- Curvilinear Nanson's formula (`eq:Nanson_formula`): the metric-adjoint transpose
`(Xᵀ)_{metric} = G₀⁻¹ * Xᵀ * Gₜ` pulls back the pushed-forward oriented area vector
`n_area = J_{Ψₜ} *ᵥ adj(J_φ)ᵀ *ᵥ (J_{Φ₀} *ᵥ N_area)` to `J • N_area`, and likewise pulls back
spatial covector normals `n_cov = Gₜ *ᵥ n_area` via `Xᵀ` to `J • (G₀ *ᵥ N_area)`. -/
theorem nanson_formula_curvilinear {D : ℕ}
    {Φₜ Ψₜ Φ₀ φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {xₜ x₀ : EuclideanSpace ℝ (Fin D)}
    (hΨₜ : DifferentiableAt ℝ Ψₜ (Φₜ xₜ)) (hΦₜ : DifferentiableAt ℝ Φₜ xₜ)
    (hΨΦₜ : ∀ᶠ y in nhds xₜ, Ψₜ (Φₜ y) = y) (hpt : Φₜ xₜ = φ (Φ₀ x₀))
    (hJₜ : 0 < Curvilinear.jacobianDet Φₜ xₜ) (hJ₀ : 0 < Curvilinear.jacobianDet Φ₀ x₀)
    (N_area : Fin D → ℝ) :
    let J₀ := Curvilinear.jacobianMatrix Φ₀ x₀
    let F := Curvilinear.jacobianMatrix φ (Φ₀ x₀)
    let X := Curvilinear.jacobianMatrix Ψₜ (φ (Φ₀ x₀)) * F * J₀
    let G₀ := metricMatrix Φ₀ x₀
    let Gₜ := metricMatrix Φₜ xₜ
    let n_area :=
      (Curvilinear.jacobianMatrix Ψₜ (φ (Φ₀ x₀))).mulVec (F.adjugateᵀ.mulVec (J₀.mulVec N_area))
    (metricAdjoint G₀ Gₜ X).mulVec n_area = curvilinearJacobian G₀ Gₜ X • N_area ∧
      Xᵀ.mulVec (Gₜ.mulVec n_area) = curvilinearJacobian G₀ Gₜ X • (G₀.mulVec N_area) := by
  dsimp only
  set J₀ := Curvilinear.jacobianMatrix Φ₀ x₀; set Jₜ := Curvilinear.jacobianMatrix Φₜ xₜ
  set F := Curvilinear.jacobianMatrix φ (Φ₀ x₀)
  set X := Curvilinear.jacobianMatrix Ψₜ (φ (Φ₀ x₀)) * F * J₀
  set G₀ := metricMatrix Φ₀ x₀; set Gₜ := metricMatrix Φₜ xₜ
  set n_area :=
    (Curvilinear.jacobianMatrix Ψₜ (φ (Φ₀ x₀))).mulVec (F.adjugateᵀ.mulVec (J₀.mulVec N_area))
  have hJₜ_u : IsUnit Jₜ.det :=
    isUnit_iff_ne_zero.mpr (Curvilinear.jacobianDet_eq_det Φₜ xₜ ▸ hJₜ.ne')
  have hJ₀_u : IsUnit J₀.det :=
    isUnit_iff_ne_zero.mpr (Curvilinear.jacobianDet_eq_det Φ₀ x₀ ▸ hJ₀.ne')
  have hΨ_eq : Curvilinear.jacobianMatrix Ψₜ (φ (Φ₀ x₀)) = Jₜ⁻¹ :=
    hpt ▸ Curvilinear.jacobianMatrix_inv_eq hΨₜ hΦₜ hΨΦₜ
  have hG₀_inv : G₀⁻¹ = J₀⁻¹ * J₀ᵀ⁻¹ := Matrix.inv_eq_right_inv (by
    rw [show G₀ = J₀ᵀ * J₀ from metricMatrix_def Φ₀ x₀, Matrix.mul_assoc J₀ᵀ,
      ← Matrix.mul_assoc J₀ J₀⁻¹, Matrix.mul_nonsing_inv J₀ hJ₀_u, Matrix.one_mul,
      Matrix.mul_nonsing_inv J₀ᵀ (by rwa [Matrix.det_transpose])])
  have hmadj : metricAdjoint G₀ Gₜ X = J₀⁻¹ * Fᵀ * Jₜ := by
    rw [metricAdjoint_def, hG₀_inv, show Gₜ = Jₜᵀ * Jₜ from metricMatrix_def Φₜ xₜ,
      show Xᵀ = J₀ᵀ * Fᵀ * Jₜᵀ⁻¹ by simp only [X, hΨ_eq, Matrix.transpose_mul,
        Matrix.transpose_nonsing_inv, Matrix.mul_assoc]]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc J₀ᵀ⁻¹ J₀ᵀ, Matrix.nonsing_inv_mul J₀ᵀ (by rwa [Matrix.det_transpose]),
      Matrix.one_mul, ← Matrix.mul_assoc Jₜᵀ⁻¹ Jₜᵀ,
      Matrix.nonsing_inv_mul Jₜᵀ (by rwa [Matrix.det_transpose]), Matrix.one_mul]
  have hJ_eq : curvilinearJacobian G₀ Gₜ X = F.det := by
    rw [curvilinearJacobian_def,
      ((sqrt_det_metricMatrix hJₜ).trans (Curvilinear.jacobianDet_eq_det Φₜ xₜ) :
        Real.sqrt Gₜ.det = Jₜ.det),
      ((sqrt_det_metricMatrix hJ₀).trans (Curvilinear.jacobianDet_eq_det Φ₀ x₀) :
        Real.sqrt G₀.det = J₀.det),
      show X.det = Jₜ.det⁻¹ * F.det * J₀.det by
        simp only [X, hΨ_eq, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']]
    field_simp [hJₜ_u.ne_zero, hJ₀_u.ne_zero]
  have hvec : (metricAdjoint G₀ Gₜ X).mulVec n_area = curvilinearJacobian G₀ Gₜ X • N_area := by
    rw [hmadj, hJ_eq]; dsimp only [n_area]; rw [hΨ_eq]
    repeat rw [Matrix.mulVec_mulVec]
    rw [Matrix.mul_assoc (J₀⁻¹ * Fᵀ) Jₜ, Matrix.mul_nonsing_inv Jₜ hJₜ_u, Matrix.mul_one,
      Matrix.mul_assoc J₀⁻¹ Fᵀ,
      show Fᵀ * F.adjugateᵀ = F.det • (1 : Matrix (Fin D) (Fin D) ℝ) by
        rw [← Matrix.transpose_mul, Matrix.adjugate_mul F, Matrix.transpose_smul,
          Matrix.transpose_one],
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul F.det J₀⁻¹ J₀,
      Matrix.nonsing_inv_mul J₀ hJ₀_u, Matrix.smul_mulVec, Matrix.one_mulVec]
  refine ⟨hvec, ?_⟩
  rw [Matrix.mulVec_mulVec, show Xᵀ * Gₜ = G₀ * metricAdjoint G₀ Gₜ X by
    rw [metricAdjoint_def, ← Matrix.mul_assoc G₀, ← Matrix.mul_assoc G₀,
      Matrix.mul_nonsing_inv G₀ (by rw [show G₀ = J₀ᵀ * J₀ from metricMatrix_def Φ₀ x₀,
        Matrix.det_mul, Matrix.det_transpose]; exact hJ₀_u.mul hJ₀_u), Matrix.one_mul],
    ← Matrix.mulVec_mulVec, hvec, Matrix.mulVec_smul]

/-- Piola transformation for surface tractions (`eq:Piola_transformation_applied_tractions`):
if `Xᵀ *ᵥ n_cov = J • N_cov` and `X` is invertible, then `P *ᵥ N_cov = σ *ᵥ n_cov`. -/
theorem firstPiolaKirchhoff_mulVec_eq_cauchy {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : ℝ} {X σ : Matrix ι ι ℝ} {n_cov N_cov : ι → ℝ}
    (hX : IsUnit X.det) (hNanson : Xᵀ.mulVec n_cov = J • N_cov) :
    (firstPiolaKirchhoff J X σ).mulVec N_cov = σ.mulVec n_cov := by
  have hn : n_cov = J • Xᵀ⁻¹.mulVec N_cov := by
    rw [← Matrix.one_mulVec n_cov, ← Matrix.nonsing_inv_mul Xᵀ (by rwa [Matrix.det_transpose]),
      ← Matrix.mulVec_mulVec, hNanson, Matrix.mulVec_smul]
  rw [firstPiolaKirchhoff_def, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hn,
    Matrix.mulVec_smul, Matrix.transpose_nonsing_inv]

/-! ### 3. Curvilinear Piola Identity and UL/TL Equilibrium Equivalence (Sections 4.3–4.4) -/

private theorem coord_contDiffAt {D : ℕ}
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {x : EuclideanSpace ℝ (Fin D)} {n : WithTop ℕ∞} (hΦ : ContDiffAt ℝ n Φ x) (i : Fin D) :
    ContDiffAt ℝ n (fun y ↦ Φ y i) x :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ).contDiff.contDiffAt.comp x hΦ

private theorem christoffelSymbol_symm_aux {D : ℕ}
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {x : EuclideanSpace ℝ (Fin D)} (hΦ : ContDiffAt ℝ 2 Φ x) (C A B : Fin D) :
    christoffelSymbol Φ x C A B = christoffelSymbol Φ x C B A := by
  rw [christoffelSymbol_def, christoffelSymbol_def]
  refine Finset.sum_congr rfl fun J _ ↦ congrArg ((Curvilinear.jacobianMatrix Φ x)⁻¹ C J * ·) ?_
  simp_rw [Curvilinear.jacobianMatrix_apply]
  exact Curvilinear.partialDeriv_comm (coord_contDiffAt hΦ J) B A

private lemma adjugate_eq_det_smul_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.det ≠ 0) : M.adjugate = M.det • M⁻¹ := by
  rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ hM, one_smul]

private lemma sum_mul_inv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsUnit M.det) (c d : ι) :
    ∑ A : ι, M c A * M⁻¹ A d = if c = d then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply] using
    congrFun (congrFun (Matrix.mul_nonsing_inv M hM) c) d

private lemma sum_mul_inv_bilinear {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsUnit M.det) (u v : ι → ℝ) :
    ∑ A : ι, (∑ c : ι, u c * M c A) * (∑ b : ι, M⁻¹ A b * v b) = ∑ b : ι, u b * v b := by
  trans ∑ c : ι, ∑ b : ι, u c * v b * ∑ A : ι, M c A * M⁻¹ A b
  · simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun A _ ↦ by ring
  · simp only [sum_mul_inv_apply hM, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]

private lemma sum_mul_inv_linear {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsUnit M.det) (u : ι → ℝ) (b : ι) :
    ∑ A : ι, M⁻¹ A b * ∑ c : ι, u c * M c A = u b := by
  simpa [mul_comm, Finset.mem_univ] using
    sum_mul_inv_bilinear hM u (fun d ↦ if d = b then 1 else 0)

private lemma sum_adjugate_mul_linear {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (u : ι → ℝ) (b : ι) :
    ∑ A : ι, M.adjugate A b * ∑ c : ι, u c * M c A = M.det * u b := by
  have hadj : ∀ c : ι, ∑ A : ι, M c A * M.adjugate A b = if c = b then M.det else 0 := fun c ↦ by
    simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using
      congrFun (congrFun (Matrix.mul_adjugate M) c) b
  trans ∑ c : ι, u c * ∑ A : ι, M c A * M.adjugate A b
  · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun A _ ↦ by ring
  · simp only [hadj, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_comm]

/-- Voss-Weyl contracted Christoffel identity: for a `C²` coordinate chart `Φ` with invertible
Jacobian at `x`, `∑ b, Γ^b_{ab}(x) = (det J_Φ(x))⁻¹ * ∂_a (det J_Φ)(x)`. -/
theorem sum_christoffel_diag_eq_partialDeriv_log_sqrt_det {D : ℕ}
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {x : EuclideanSpace ℝ (Fin D)} (hΦ : ContDiffAt ℝ 2 Φ x)
    (hJ : IsUnit (Curvilinear.jacobianMatrix Φ x).det) (a : Fin D) :
    ∑ b : Fin D, christoffelSymbol Φ x b a b =
      (Curvilinear.jacobianDet Φ x)⁻¹ *
        Curvilinear.partialDeriv a (Curvilinear.jacobianDet Φ) x := by
  have hjac := Curvilinear.partialDeriv_jacobianDet_adjugate hΦ a
  rw [adjugate_eq_det_smul_inv hJ.ne_zero, ← Curvilinear.jacobianDet_eq_det, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, Matrix.trace, show (∑ b : Fin D,
      ((Curvilinear.jacobianMatrix Φ x)⁻¹ * Matrix.of fun J i ↦
        Curvilinear.partialDeriv a (Curvilinear.partialDeriv i (fun y ↦ Φ y J)) x).diag b) =
      ∑ b : Fin D, christoffelSymbol Φ x b a b from Finset.sum_congr rfl fun b _ ↦ by
      rw [Matrix.diag_apply, Matrix.mul_apply, christoffelSymbol_def]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      simp_rw [Matrix.of_apply, Curvilinear.partialDeriv_comm (coord_contDiffAt hΦ J) a b,
        Curvilinear.jacobianMatrix_apply]] at hjac
  rw [hjac, ← mul_assoc, inv_mul_cancel₀ (Curvilinear.jacobianDet_eq_det Φ x ▸ hJ.ne_zero),
    one_mul]

/-- Curvilinear Piola identity for the two-point divergence of the first Piola-Kirchhoff stress
(lines 1229–1237): `twoPointDivPK1 Φₜ Φ₀ ψ X P x₀ a =
J x₀ * covariantDivContravariant2 Φₜ σ (ψ x₀) a` when `X = J_ψ`,
`J = curvilinearJacobian (metricMatrix Φ₀) (metricMatrix Φₜ ∘ ψ) X`, and
`P = firstPiolaKirchhoff J X (σ ∘ ψ)`. -/
theorem twoPointDivPK1_eq_jacobian_mul_covariantDiv {D : ℕ}
    {Φₜ Φ₀ ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {σ : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ}
    {X P : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ}
    {J : EuclideanSpace ℝ (Fin D) → ℝ} {x₀ : EuclideanSpace ℝ (Fin D)}
    (hΦ₀ : ContDiffAt ℝ 2 Φ₀ x₀) (hJ₀ : 0 < Curvilinear.jacobianDet Φ₀ x₀)
    (hΦₜ : ContDiffAt ℝ 2 Φₜ (ψ x₀)) (hJₜ : 0 < Curvilinear.jacobianDet Φₜ (ψ x₀))
    (hψ : ContDiffAt ℝ 2 ψ x₀) (hX_unit : IsUnit (Curvilinear.jacobianMatrix ψ x₀).det)
    (hσ : ∀ a b : Fin D, DifferentiableAt ℝ (fun z ↦ σ z a b) (ψ x₀))
    (hX : ∀ᶠ y in nhds x₀, X y = Curvilinear.jacobianMatrix ψ y)
    (hJ : ∀ᶠ y in nhds x₀,
      J y = curvilinearJacobian (metricMatrix Φ₀ y) (metricMatrix Φₜ (ψ y)) (X y))
    (hP : ∀ᶠ y in nhds x₀, P y = firstPiolaKirchhoff (J y) (X y) (σ (ψ y)))
    (a : Fin D) :
    twoPointDivPK1 Φₜ Φ₀ ψ X P x₀ a =
      J x₀ * covariantDivContravariant2 Φₜ σ (ψ x₀) a := by
  have hψ_diff : DifferentiableAt ℝ ψ x₀ := hψ.differentiableAt (by norm_num)
  have hj₀_diff := Curvilinear.differentiableAt_jacobianDet hΦ₀
  have hjₜ_diff := Curvilinear.differentiableAt_jacobianDet hΦₜ
  have hj₀_ev := hj₀_diff.continuousAt.eventually (isOpen_Ioi.mem_nhds hJ₀)
  have hjₜ_ev := (hjₜ_diff.continuousAt.comp hψ_diff.continuousAt).eventually
    (isOpen_Ioi.mem_nhds hJₜ)
  have hX_ne : (Curvilinear.jacobianMatrix ψ x₀).det ≠ 0 := hX_unit.ne_zero
  have hX_unit_X : IsUnit (X x₀).det := by rwa [hX.self_of_nhds]
  have hjψ_ev := ((Curvilinear.differentiableAt_jacobianDet hψ).continuousAt.eventually_ne
    (Curvilinear.jacobianDet_eq_det ψ x₀ ▸ hX_ne)).mono fun y hy ↦
      Curvilinear.jacobianDet_eq_det ψ y ▸ hy
  let r : EuclideanSpace ℝ (Fin D) → ℝ :=
    fun y ↦ Curvilinear.jacobianDet Φₜ (ψ y) * (Curvilinear.jacobianDet Φ₀ y)⁻¹
  let K : EuclideanSpace ℝ (Fin D) → Fin D → Fin D → ℝ :=
    fun y A b ↦ (Curvilinear.jacobianMatrix ψ y).adjugate A b * r y
  have hr_diff : DifferentiableAt ℝ r x₀ := (hjₜ_diff.comp x₀ hψ_diff).mul (hj₀_diff.inv hJ₀.ne')
  have hadj_diff := Matrix.differentiableAt_adjugate_apply (Curvilinear.jacobianMatrix ψ) x₀
    (Curvilinear.differentiableAt_jacobianMatrix_entry hψ)
  have hK_diff (A b : Fin D) : DifferentiableAt ℝ (fun y ↦ K y A b) x₀ :=
    (hadj_diff A b).mul hr_diff
  have hσ_diff (b : Fin D) : DifferentiableAt ℝ (fun y ↦ σ (ψ y) a b) x₀ :=
    (hσ a b).comp x₀ hψ_diff
  have hJ_pt : J x₀ = (Curvilinear.jacobianMatrix ψ x₀).det * r x₀ := by
    rw [hJ.self_of_nhds, hX.self_of_nhds, curvilinearJacobian_def, sqrt_det_metricMatrix hJₜ,
      sqrt_det_metricMatrix hJ₀, div_eq_mul_inv]
  have hK_pt (A b : Fin D) : K x₀ A b = J x₀ * (X x₀)⁻¹ A b := by
    simp only [K, hJ_pt, hX.self_of_nhds, adjugate_eq_det_smul_inv hX_ne,
      Matrix.smul_apply, smul_eq_mul]; ring
  have hP_ev (A : Fin D) :
      (fun y ↦ P y a A) =ᶠ[nhds x₀] fun y ↦ ∑ b : Fin D, K y A b * σ (ψ y) a b := by
    filter_upwards [hP, hJ, hX, hj₀_ev, hjₜ_ev, hjψ_ev] with y hyP hyJ hyX hy0 hyt hyψ
    rw [hyP, firstPiolaKirchhoff_apply, hyJ, curvilinearJacobian_def, sqrt_det_metricMatrix hyt,
      sqrt_det_metricMatrix hy0, hyX, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [K, r, adjugate_eq_det_smul_inv hyψ, Matrix.smul_apply, smul_eq_mul,
      div_eq_mul_inv]; ring
  have hderivP : ∑ A : Fin D, Curvilinear.partialDeriv A (fun y ↦ P y a A) x₀ =
      (∑ b : Fin D, (∑ A : Fin D, Curvilinear.partialDeriv A (fun y ↦ K y A b) x₀) *
        σ (ψ x₀) a b) +
      J x₀ * ∑ b : Fin D, Curvilinear.partialDeriv b (fun z ↦ σ z a b) (ψ x₀) := by
    trans ∑ A : Fin D, ∑ b : Fin D, (Curvilinear.partialDeriv A (fun y ↦ K y A b) x₀ *
        σ (ψ x₀) a b + K x₀ A b * Curvilinear.partialDeriv A (fun y ↦ σ (ψ y) a b) x₀)
    · refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [Curvilinear.partialDeriv_congr_eventuallyEq (hP_ev A) A,
        Curvilinear.partialDeriv_finset_sum Finset.univ
          (fun b _ ↦ (hK_diff A b).fun_mul (hσ_diff b)) A]
      exact Finset.sum_congr rfl fun b _ ↦
        Curvilinear.partialDeriv_mul (hK_diff A b) (hσ_diff b) A
    simp_rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ ↦ (Finset.sum_mul ..).symm
    · rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      trans ∑ A : Fin D, J x₀ * ((X x₀)⁻¹ A b * ∑ c : Fin D,
          Curvilinear.partialDeriv c (fun z ↦ σ z a b) (ψ x₀) * X x₀ c A)
      · refine Finset.sum_congr rfl fun A _ ↦ ?_
        rw [hK_pt A b, Curvilinear.partialDeriv_comp (hσ a b) hψ_diff A, mul_assoc]
        simp_rw [← Curvilinear.jacobianMatrix_apply, ← hX.self_of_nhds]
      · simp_rw [← Finset.mul_sum, sum_mul_inv_linear hX_unit_X]
  have hdivK (b : Fin D) :
      ∑ A : Fin D, Curvilinear.partialDeriv A (fun y ↦ K y A b) x₀ =
        J x₀ * (∑ c : Fin D, christoffelSymbol Φₜ (ψ x₀) c c b) -
          J x₀ * ∑ A : Fin D, (X x₀)⁻¹ A b * ∑ B : Fin D, christoffelSymbol Φ₀ x₀ B A B := by
    have hr_deriv (A : Fin D) : Curvilinear.partialDeriv A r x₀ =
        (Curvilinear.jacobianDet Φ₀ x₀)⁻¹ *
          (∑ c : Fin D, Curvilinear.partialDeriv c (Curvilinear.jacobianDet Φₜ) (ψ x₀) *
            Curvilinear.jacobianMatrix ψ x₀ c A) -
          Curvilinear.jacobianDet Φₜ (ψ x₀) *
            (Curvilinear.partialDeriv A (Curvilinear.jacobianDet Φ₀) x₀ /
              Curvilinear.jacobianDet Φ₀ x₀ ^ 2) := by
      have hr₁ : DifferentiableAt ℝ (fun y ↦ Curvilinear.jacobianDet Φₜ (ψ y)) x₀ :=
        hjₜ_diff.comp x₀ hψ_diff
      have hr₂ : DifferentiableAt ℝ (fun y ↦ (Curvilinear.jacobianDet Φ₀ y)⁻¹) x₀ :=
        hj₀_diff.inv hJ₀.ne'
      dsimp only [r]
      rw [Curvilinear.partialDeriv_mul hr₁ hr₂ A,
        Curvilinear.partialDeriv_comp hjₜ_diff hψ_diff A,
        Curvilinear.partialDeriv_inv hj₀_diff hJ₀.ne' A]
      simp_rw [← Curvilinear.jacobianMatrix_apply]; ring
    rw [show (∑ A : Fin D, Curvilinear.partialDeriv A (fun y ↦ K y A b) x₀) =
        ∑ A : Fin D, (Curvilinear.jacobianMatrix ψ x₀).adjugate A b *
          Curvilinear.partialDeriv A r x₀ from by
      dsimp only [K]
      simp_rw [fun A ↦ Curvilinear.partialDeriv_mul (hadj_diff A b) hr_diff A,
        Finset.sum_add_distrib, ← Finset.sum_mul, Curvilinear.piola_identity_adjugate hψ b,
        zero_mul, zero_add]]
    simp_rw [hr_deriv, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · simp_rw [mul_left_comm _ (Curvilinear.jacobianDet Φ₀ x₀)⁻¹, ← Finset.mul_sum,
        sum_adjugate_mul_linear]
      rw [Finset.sum_congr rfl fun c _ ↦ christoffelSymbol_symm_aux hΦₜ c c b,
        sum_christoffel_diag_eq_partialDeriv_log_sqrt_det hΦₜ
          (isUnit_iff_ne_zero.mpr (Curvilinear.jacobianDet_eq_det Φₜ (ψ x₀) ▸ hJₜ.ne')) b,
        hJ_pt]
      simp only [r]; rw [← Curvilinear.jacobianDet_eq_det]; field_simp [hJₜ.ne', hJ₀.ne']
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [hX.self_of_nhds, adjugate_eq_det_smul_inv hX_ne, Matrix.smul_apply, smul_eq_mul,
        sum_christoffel_diag_eq_partialDeriv_log_sqrt_det hΦ₀
          (isUnit_iff_ne_zero.mpr (Curvilinear.jacobianDet_eq_det Φ₀ x₀ ▸ hJ₀.ne')) A, hJ_pt]
      simp only [r]; field_simp [hJ₀.ne']
  have hterm2 : ∑ A : Fin D, ∑ B : Fin D, P x₀ a A * christoffelSymbol Φ₀ x₀ B A B =
      ∑ b : Fin D, (J x₀ * ∑ A : Fin D, (X x₀)⁻¹ A b *
        ∑ B : Fin D, christoffelSymbol Φ₀ x₀ B A B) * σ (ψ x₀) a b := by
    rw [Finset.sum_congr rfl fun A _ ↦ by rw [← Finset.mul_sum, hP.self_of_nhds,
      firstPiolaKirchhoff_apply, mul_comm, Finset.mul_sum, Finset.mul_sum], Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ by
      rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun A _ ↦ by ring
  have hterm3 : ∑ A : Fin D, ∑ b : Fin D, ∑ c : Fin D,
      P x₀ b A * christoffelSymbol Φₜ (ψ x₀) a b c * X x₀ c A =
      J x₀ * ∑ b : Fin D, ∑ c : Fin D, σ (ψ x₀) b c * christoffelSymbol Φₜ (ψ x₀) a b c := by
    trans ∑ b : Fin D, J x₀ * ∑ A : Fin D,
        (∑ c : Fin D, christoffelSymbol Φₜ (ψ x₀) a b c * X x₀ c A) *
          (∑ d : Fin D, (X x₀)⁻¹ A d * σ (ψ x₀) b d)
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A _ ↦ ?_
      simp_rw [mul_assoc, ← Finset.mul_sum]; rw [hP.self_of_nhds, firstPiolaKirchhoff_apply]; ring
    · simp_rw [sum_mul_inv_bilinear hX_unit_X, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
  rw [twoPointDivPK1_def, covariantDivContravariant2_def, hderivP, hterm2, hterm3]
  simp_rw [hdivK, sub_mul]; rw [Finset.sum_sub_distrib]
  rw [show (∑ b : Fin D,
        (J x₀ * ∑ c : Fin D, christoffelSymbol Φₜ (ψ x₀) c c b) * σ (ψ x₀) a b) =
      J x₀ * ∑ b : Fin D, ∑ c : Fin D, σ (ψ x₀) a c * christoffelSymbol Φₜ (ψ x₀) b b c by
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring]; ring

/-- Equivalence of Updated Lagrangian (`eq:UL_strong_form`) and Total Lagrangian
(`eq:TL_strong_form`) strong forms of linear momentum balance. -/
theorem strong_equilibrium_UL_iff_TL {D : ℕ}
    {Φₜ Φ₀ ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {σ : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ}
    {X P : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ}
    {J ρ₀ ρₜ : EuclideanSpace ℝ (Fin D) → ℝ}
    {B_body b_body : EuclideanSpace ℝ (Fin D) → Fin D → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin D)}
    (hΦ₀ : ContDiffAt ℝ 2 Φ₀ x₀) (hJ₀ : 0 < Curvilinear.jacobianDet Φ₀ x₀)
    (hΦₜ : ContDiffAt ℝ 2 Φₜ (ψ x₀)) (hJₜ : 0 < Curvilinear.jacobianDet Φₜ (ψ x₀))
    (hψ : ContDiffAt ℝ 2 ψ x₀)
    (hσ : ∀ a b : Fin D, DifferentiableAt ℝ (fun z ↦ σ z a b) (ψ x₀))
    (hX : ∀ᶠ y in nhds x₀, X y = Curvilinear.jacobianMatrix ψ y)
    (hJ : ∀ᶠ y in nhds x₀,
      J y = curvilinearJacobian (metricMatrix Φ₀ y) (metricMatrix Φₜ (ψ y)) (X y))
    (hP : ∀ᶠ y in nhds x₀, P y = firstPiolaKirchhoff (J y) (X y) (σ (ψ y)))
    (hJ_pos : 0 < J x₀) (hρ : ρ₀ x₀ = J x₀ * ρₜ (ψ x₀))
    (hB : B_body x₀ = b_body (ψ x₀)) (a : Fin D) :
    covariantDivContravariant2 Φₜ σ (ψ x₀) a + ρₜ (ψ x₀) * b_body (ψ x₀) a = 0 ↔
      twoPointDivPK1 Φₜ Φ₀ ψ X P x₀ a + ρ₀ x₀ * B_body x₀ a = 0 := by
  have hX_unit : IsUnit (Curvilinear.jacobianMatrix ψ x₀).det := isUnit_iff_ne_zero.mpr fun h0 ↦
    hJ_pos.ne' (by rw [hJ.self_of_nhds, curvilinearJacobian_def, hX.self_of_nhds, h0, zero_mul])
  rw [twoPointDivPK1_eq_jacobian_mul_covariantDiv hΦ₀ hJ₀ hΦₜ hJₜ hψ hX_unit hσ hX hJ hP a,
    hρ, hB, mul_assoc (J x₀), ← mul_add]; exact (mul_eq_zero_iff_left hJ_pos.ne').symm

/-- Pointwise weak-form stress-power integrand identity (`eq:updated_lagrangian_3D` vs
`eq:total_lagrangian_3D`): for contravariant stress components `σ^{cb}` and `P^{cA}`,
`Grad(W) : P = ∑ a c A, g_{ac} W^a|_A P^{cA} = J * ∑ a c b, g_{ac} w^a|_b σ^{cb}`
when `W a y = w a (ψ y)` and `X x₀ = J_ψ(x₀)` is invertible. -/
theorem weak_equilibrium_integrand_UL_eq_TL {D : ℕ}
    {Φₜ ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {X : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ}
    {W w : Fin D → EuclideanSpace ℝ (Fin D) → ℝ}
    {σ : Matrix (Fin D) (Fin D) ℝ} {x₀ : EuclideanSpace ℝ (Fin D)} {J : ℝ}
    (hΦₜ : ContDiffAt ℝ 2 Φₜ (ψ x₀)) (hψ : DifferentiableAt ℝ ψ x₀)
    (hw : ∀ a : Fin D, DifferentiableAt ℝ (w a) (ψ x₀))
    (hW : ∀ a : Fin D, W a = fun y ↦ w a (ψ y))
    (hX : X x₀ = Curvilinear.jacobianMatrix ψ x₀) (hX_unit : IsUnit (X x₀).det) :
    ∑ a : Fin D, ∑ c : Fin D, ∑ A : Fin D,
      metricMatrix Φₜ (ψ x₀) a c * twoPointCovariantGrad Φₜ ψ X W x₀ a A *
        firstPiolaKirchhoff J (X x₀) σ c A =
      J * ∑ a : Fin D, ∑ c : Fin D, ∑ b : Fin D,
        metricMatrix Φₜ (ψ x₀) a c * covariantDerivVec Φₜ w (ψ x₀) a b * σ c b := by
  have hgrad : ∀ a A : Fin D, twoPointCovariantGrad Φₜ ψ X W x₀ a A =
      ∑ d : Fin D, covariantDerivVec Φₜ w (ψ x₀) a d * X x₀ d A := fun a A ↦ by
    rw [twoPointCovariantGrad_apply, hW a, Curvilinear.partialDeriv_comp (hw a) hψ A]
    simp_rw [covariantDerivVec_apply, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun d _ ↦ by rw [hX, Curvilinear.jacobianMatrix_apply]
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun d _ ↦
        by rw [christoffelSymbol_symm_aux hΦₜ a d b, hW d]; ring
  trans ∑ a : Fin D, ∑ c : Fin D, J * (metricMatrix Φₜ (ψ x₀) a c *
      ∑ A : Fin D, (∑ d : Fin D, covariantDerivVec Φₜ w (ψ x₀) a d * X x₀ d A) *
        ∑ b : Fin D, (X x₀)⁻¹ A b * σ c b)
  · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [hgrad a A, firstPiolaKirchhoff_apply]; ring
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [sum_mul_inv_bilinear hX_unit]; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by ring

/-- Mixed-component weak-form stress-power reduction (`MainArxiv.tex` line 2906): lowering the
first stress index via `metricMatrix Φₜ` gives `σ_mixed = gₜ * σ` and `P_mixed = gₜ * P`, so the
metric-contracted contravariant stress-power coincides with `Grad(W) : P_mixed =
J * (grad(w) : σ_mixed)`. -/
theorem weak_equilibrium_integrand_mixed_UL_eq_TL {D : ℕ}
    {Φₜ ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {X : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ}
    {W w : Fin D → EuclideanSpace ℝ (Fin D) → ℝ}
    {σ : Matrix (Fin D) (Fin D) ℝ} {x₀ : EuclideanSpace ℝ (Fin D)} {J : ℝ}
    (hΦₜ : ContDiffAt ℝ 2 Φₜ (ψ x₀)) (hψ : DifferentiableAt ℝ ψ x₀)
    (hw : ∀ a : Fin D, DifferentiableAt ℝ (w a) (ψ x₀))
    (hW : ∀ a : Fin D, W a = fun y ↦ w a (ψ y))
    (hX : X x₀ = Curvilinear.jacobianMatrix ψ x₀) (hX_unit : IsUnit (X x₀).det) :
    let P_mixed := metricMatrix Φₜ (ψ x₀) * firstPiolaKirchhoff J (X x₀) σ
    let σ_mixed := metricMatrix Φₜ (ψ x₀) * σ
    (∑ a : Fin D, ∑ A : Fin D, twoPointCovariantGrad Φₜ ψ X W x₀ a A * P_mixed a A) =
        ∑ a : Fin D, ∑ c : Fin D, ∑ A : Fin D,
          metricMatrix Φₜ (ψ x₀) a c * twoPointCovariantGrad Φₜ ψ X W x₀ a A *
            firstPiolaKirchhoff J (X x₀) σ c A ∧
      (∑ a : Fin D, ∑ A : Fin D, twoPointCovariantGrad Φₜ ψ X W x₀ a A * P_mixed a A) =
        J * ∑ a : Fin D, ∑ b : Fin D, covariantDerivVec Φₜ w (ψ x₀) a b * σ_mixed a b := by
  intro P_mixed σ_mixed
  have hP_eq :
      (∑ a : Fin D, ∑ A : Fin D, twoPointCovariantGrad Φₜ ψ X W x₀ a A * P_mixed a A) =
        ∑ a : Fin D, ∑ c : Fin D, ∑ A : Fin D,
          metricMatrix Φₜ (ψ x₀) a c * twoPointCovariantGrad Φₜ ψ X W x₀ a A *
            firstPiolaKirchhoff J (X x₀) σ c A := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [P_mixed, Matrix.mul_apply, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun A _ ↦ by ring
  have hσ_eq :
      (∑ a : Fin D, ∑ b : Fin D, covariantDerivVec Φₜ w (ψ x₀) a b * σ_mixed a b) =
        ∑ a : Fin D, ∑ c : Fin D, ∑ b : Fin D,
          metricMatrix Φₜ (ψ x₀) a c * covariantDerivVec Φₜ w (ψ x₀) a b * σ c b := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [σ_mixed, Matrix.mul_apply, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  refine ⟨hP_eq, hP_eq.trans ?_⟩
  rw [weak_equilibrium_integrand_UL_eq_TL hΦₜ hψ hw hW hX hX_unit, hσ_eq]

private lemma continuousLinearMap_det_fderiv_eq {D : ℕ}
    {ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {y : EuclideanSpace ℝ (Fin D)} (hψ : DifferentiableAt ℝ ψ y) :
    (fderiv ℝ ψ y).det = Curvilinear.jacobianDet ψ y := by
  let b := (EuclideanSpace.basisFun (Fin D) ℝ).toBasis
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Curvilinear.jacobianDet_eq_det]
  congr 1; ext i j
  rw [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe]; dsimp only [b]
  rw [EuclideanSpace.basisFun_toBasis, PiLp.basisFun_repr, PiLp.basisFun_apply,
    Curvilinear.jacobianMatrix_apply, Curvilinear.partialDeriv_eq_fderiv]
  have hcomp := ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ).hasFDerivAt.comp y
    hψ.hasFDerivAt).fderiv
  simpa [Function.comp_def] using (congrArg
    (fun L : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ ↦ L (EuclideanSpace.single j 1)) hcomp).symm

/-- Equivalence of Updated Lagrangian (`eq:updated_lagrangian_3D`) and Total Lagrangian
(`eq:total_lagrangian_3D`) volume weak-form integrals via change of variables
(`MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul`). -/
theorem weak_equilibrium_volume_UL_eq_TL {D : ℕ}
    {Φₜ Φ₀ ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {X P : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ}
    {σ : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ}
    {W w B_body b_body : Fin D → EuclideanSpace ℝ (Fin D) → ℝ}
    {J ρ₀ ρₜ : EuclideanSpace ℝ (Fin D) → ℝ}
    {Ω₀ : Set (EuclideanSpace ℝ (Fin D))}
    (hΩ : MeasurableSet Ω₀) (hinj : Set.InjOn ψ Ω₀)
    (hΦₜ : ∀ y ∈ Ω₀, ContDiffAt ℝ 2 Φₜ (ψ y))
    (hψ : ∀ y ∈ Ω₀, DifferentiableAt ℝ ψ y)
    (hdetψ : ∀ y ∈ Ω₀, 0 < (Curvilinear.jacobianMatrix ψ y).det)
    (hdetΦ₀ : ∀ y ∈ Ω₀, Curvilinear.jacobianDet Φ₀ y ≠ 0)
    (hw : ∀ y ∈ Ω₀, ∀ a : Fin D, DifferentiableAt ℝ (w a) (ψ y))
    (hW : ∀ a : Fin D, W a = fun y ↦ w a (ψ y))
    (hB : ∀ y ∈ Ω₀, ∀ a : Fin D, B_body a y = b_body a (ψ y))
    (hX : ∀ y ∈ Ω₀, X y = Curvilinear.jacobianMatrix ψ y)
    (hJ : ∀ y ∈ Ω₀,
      J y = curvilinearJacobian (metricMatrix Φ₀ y) (metricMatrix Φₜ (ψ y)) (X y))
    (hP : ∀ y ∈ Ω₀, P y = firstPiolaKirchhoff (J y) (X y) (σ (ψ y)))
    (hρ : ∀ y ∈ Ω₀, ρ₀ y = J y * ρₜ (ψ y)) :
    ∫ z in ψ '' Ω₀,
        ((∑ a : Fin D, ∑ c : Fin D, ∑ b : Fin D,
            metricMatrix Φₜ z a c * covariantDerivVec Φₜ w z a b * σ z c b) -
          ρₜ z * ∑ a : Fin D, ∑ d : Fin D, metricMatrix Φₜ z a d * w a z * b_body d z) *
          Real.sqrt (metricMatrix Φₜ z).det =
      ∫ y in Ω₀,
        ((∑ a : Fin D, ∑ c : Fin D, ∑ A : Fin D,
            metricMatrix Φₜ (ψ y) a c * twoPointCovariantGrad Φₜ ψ X W y a A * P y c A) -
          ρ₀ y * ∑ a : Fin D, ∑ d : Fin D, metricMatrix Φₜ (ψ y) a d * W a y * B_body d y) *
          Real.sqrt (metricMatrix Φ₀ y).det := by
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul MeasureTheory.volume hΩ
    (fun y hy ↦ (hψ y hy).hasFDerivAt.hasFDerivWithinAt) hinj]
  refine MeasureTheory.setIntegral_congr_fun hΩ fun y hy ↦ ?_
  have hsqrt₀_ne : Real.sqrt (metricMatrix Φ₀ y).det ≠ 0 := by
    rw [metricMatrix_def, Matrix.det_mul, Matrix.det_transpose,
      ← Curvilinear.jacobianDet_eq_det, ← sq, Real.sqrt_sq_eq_abs]
    exact abs_ne_zero.mpr (hdetΦ₀ y hy)
  have hstress := weak_equilibrium_integrand_UL_eq_TL (hΦₜ y hy) (hψ y hy) (hw y hy) hW
    (hX y hy) (by rw [hX y hy]; exact isUnit_iff_ne_zero.mpr (hdetψ y hy).ne')
    (J := J y) (σ := σ (ψ y))
  rw [smul_eq_mul, continuousLinearMap_det_fderiv_eq (hψ y hy), Curvilinear.jacobianDet_eq_det,
    abs_of_pos (hdetψ y hy), hP y hy, hstress, hρ y hy]
  simp_rw [hW, hB y hy]
  rw [mul_comm _ (Real.sqrt _), ← mul_assoc, show (Curvilinear.jacobianMatrix ψ y).det *
    Real.sqrt (metricMatrix Φₜ (ψ y)).det = J y * Real.sqrt (metricMatrix Φ₀ y).det from by
    rw [hJ y hy, curvilinearJacobian_def, hX y hy]; field_simp [hsqrt₀_ne]]; ring

end Papers.arxiv_2603_08220

end
