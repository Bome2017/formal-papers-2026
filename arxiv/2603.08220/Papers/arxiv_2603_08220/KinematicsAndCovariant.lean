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

public import Papers.arxiv_2603_08220.Defs
public import PaperLib.Analysis.Matrix.ContinuumStrain
public import PaperLib.Analysis.Matrix.CompactSVD
public import TauCeti.Analysis.Matrix.Polar

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.FDeriv.Adjugate

/-!
# Curvilinear Kinematics, Tensor Decompositions, and Covariant Calculus (`arXiv:2603.08220v1`)

Formalization of Sections 3.1–3.7 (`MainArxiv.tex` lines 557–1014) under standard Lean axioms.

## Formalization Notes

* Lines 936–938 (`U^A = S^A_a x^a - x^A`): fails in cylindrical coordinates
  (`material_displacement_formula_erratum_counterexample`).
* Line 1011: prints `{^0_{t_n} S}` instead of
  `{^{t_n}_t S}` (`inv_incr_defGrad_shifter_erratum_counterexample`).

Note: Line 727 (`S^T = S^{-1}`) holds for the tensor metric adjoint defined in Section 3.4
(`metricAdjoint_shifterMatrix`), whereas raw component-matrix transpose differs in non-orthonormal
charts (`shifterMatrix_rawTranspose_ne_inv`).
-/

public section

namespace Papers.arxiv_2603_08220

open Matrix PaperLib.Curvilinear
open scoped InnerProductSpace

variable {D : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem diffAt_jMat_inv_entry {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {x : EuclideanSpace ℝ (Fin D)} (hΦ : ContDiffAt ℝ 2 Φ x)
    (hJ : IsUnit (jacobianMatrix Φ x).det) (i j : Fin D) :
    DifferentiableAt ℝ (fun y ↦ (jacobianMatrix Φ y)⁻¹ i j) x := by
  have hfun : (fun y ↦ (jacobianMatrix Φ y)⁻¹ i j) = fun y ↦
      (jacobianDet Φ y)⁻¹ * (jacobianMatrix Φ y).adjugate i j := funext fun y ↦ by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', jacobianDet_eq_det]
  rw [hfun]; exact ((differentiableAt_jacobianDet hΦ).inv
    (jacobianDet_eq_det Φ x ▸ hJ.ne_zero)).mul
    (differentiableAt_adjugate_apply _ x (differentiableAt_jacobianMatrix_entry hΦ) i j)

private theorem diffAt_covariantBasis {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {x : EuclideanSpace ℝ (Fin D)} (hΦ : ContDiffAt ℝ 2 Φ x) (B : Fin D) :
    DifferentiableAt ℝ (fun y ↦ covariantBasis Φ y B) x := by
  have heq : (fun y ↦ covariantBasis Φ y B) = fun y ↦
      ∑ K : Fin D, jacobianMatrix Φ y K B • EuclideanSpace.single K (1 : ℝ) := funext fun y ↦ by
    ext K; simp only [covariantBasis_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
      smul_eq_mul, PiLp.single_apply]; rw [Finset.sum_eq_single K] <;> simp +contextual [Ne.symm]
  rw [heq]; exact DifferentiableAt.fun_sum fun K _ ↦
    (differentiableAt_jacobianMatrix_entry hΦ K B).smul_const _

private theorem jacobianMatrix_smul_id (c : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    jacobianMatrix (fun y : EuclideanSpace ℝ (Fin D) ↦ c • y) x =
      c • (1 : Matrix (Fin D) (Fin D) ℝ) := by
  ext i j; rw [jacobianMatrix_apply, show (fun y : EuclideanSpace ℝ (Fin D) ↦ (c • y) i) =
    fun y ↦ c * y i from rfl, partialDeriv_const_mul, partialDeriv_coord, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply, eq_comm]

/-! ### 1. Polar, SVD, and Shifter Decompositions (Section 3.3) -/
section PolarSVDAndShifter

/-- Right and left polar decompositions (`eq:RU_decomposition`): `X = Q * U = v * Q`. -/
theorem polar_decomposition_of_unit_det (X : Matrix (Fin D) (Fin D) ℝ) (hX : IsUnit X.det) :
    ∃ Q U v : Matrix (Fin D) (Fin D) ℝ,
      Q ∈ orthogonalGroup (Fin D) ℝ ∧ U.PosDef ∧ v.PosDef ∧ X = Q * U ∧ X = v * Q := by
  obtain ⟨⟨v, Q⟩, ⟨hv, hXQ⟩, _⟩ :=
    GeneralLinearGroup.existsUnique_posDef_mul_unitary (nonsingInvUnit X hX)
  let Qm : Matrix (Fin D) (Fin D) ℝ := Q
  have hQ : Qm ∈ orthogonalGroup (Fin D) ℝ := Q.2
  have hQm := (mem_orthogonalGroup_iff (Fin D) ℝ).mp hQ
  have hQm' := (mem_orthogonalGroup_iff' (Fin D) ℝ).mp hQ
  have hU := hv.mul_mul_conjTranspose_same (B := Qmᵀ) (by
    simpa [vecMul_transpose] using show Function.Injective Qm.mulVec from fun x y hxy ↦ by
      have h1 := congrArg Qmᵀ.mulVec hxy
      rwa [mulVec_mulVec, mulVec_mulVec, hQm', one_mulVec, one_mulVec] at h1)
  have hvQ : X = v * Qm := hXQ.symm
  refine ⟨Qm, Qmᵀ * v * Qm, v, hQ, ?_, hv, ?_, hvQ⟩
  · simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using hU
  · rw [hvQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQm, Matrix.one_mul]

/-- Proper orthogonal polar decomposition (`eq:RU_decomposition`): `0 < X.det → Q.det = 1`. -/
theorem polar_decomposition_proper_orthogonal (X : Matrix (Fin D) (Fin D) ℝ) (hX : 0 < X.det) :
    ∃ Q U v : Matrix (Fin D) (Fin D) ℝ, Q ∈ orthogonalGroup (Fin D) ℝ ∧ Q.det = 1 ∧
      U.PosDef ∧ v.PosDef ∧ X = Q * U ∧ X = v * Q := by
  obtain ⟨Q, U, v, hQ, hU, hv, hQU, hvQ⟩ :=
    polar_decomposition_of_unit_det X (isUnit_iff_ne_zero.mpr hX.ne')
  have hQ_sq : Q.det ^ 2 = 1 := by
    have h1 := congrArg Matrix.det ((mem_orthogonalGroup_iff' (Fin D) ℝ).mp hQ)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1; linarith [sq Q.det]
  have hQ_pos : 0 < Q.det := by
    nlinarith [hv.det_pos, show v.det * Q.det = X.det by rw [← Matrix.det_mul, ← hvQ]]
  exact ⟨Q, U, v, hQ, (sq_eq_one_iff.mp hQ_sq).elim id fun h ↦ by linarith, hU, hv, hQU, hvQ⟩

/-- Relation between SVD (`eq:SVD_decomposition`) and polar factors (`eq:RU_decomposition`). -/
theorem svd_to_polar_factors (r S : Matrix (Fin D) (Fin D) ℝ) (ς : Fin D → ℝ)
    (hr : r ∈ orthogonalGroup (Fin D) ℝ) (hS : S ∈ orthogonalGroup (Fin D) ℝ)
    {X : Matrix (Fin D) (Fin D) ℝ} (hX : X = r * diagonal ς * S) :
    let Q := r * S; let U := Sᵀ * diagonal ς * S; let v := r * diagonal ς * rᵀ
    Q ∈ orthogonalGroup (Fin D) ℝ ∧ U.IsSymm ∧ v.IsSymm ∧ X = Q * U ∧ X = v * Q := by
  have hr_mul := (mem_orthogonalGroup_iff' (Fin D) ℝ).mp hr
  have hS_mul := (mem_orthogonalGroup_iff (Fin D) ℝ).mp hS
  refine ⟨?_, by simp [IsSymm, Matrix.mul_assoc], by simp [IsSymm, Matrix.mul_assoc], ?_, ?_⟩
  · rw [mem_orthogonalGroup_iff', Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc rᵀ r S, hr_mul, Matrix.one_mul,
      (mem_orthogonalGroup_iff' (Fin D) ℝ).mp hS]
  · rw [hX]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc S Sᵀ, hS_mul, Matrix.one_mul]
  · rw [hX]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc rᵀ r, hr_mul, Matrix.one_mul]

/-- Existence of SVD-induced polar factors from `Matrix.exists_fullSVD`. -/
theorem exists_svd_polar_factors (X : Matrix (Fin D) (Fin D) ℝ) :
    ∃ r S : Matrix (Fin D) (Fin D) ℝ, ∃ ς : Fin D → ℝ,
      r ∈ orthogonalGroup (Fin D) ℝ ∧ S ∈ orthogonalGroup (Fin D) ℝ ∧ (∀ i, 0 ≤ ς i) ∧
      X = r * diagonal ς * S ∧ (r * S) ∈ orthogonalGroup (Fin D) ℝ ∧
      (Sᵀ * diagonal ς * S).IsSymm ∧ (r * diagonal ς * rᵀ).IsSymm := by
  obtain ⟨F, hF⟩ := exists_fullSVD X
  rcases (FullSVD.isFullSVD_iff F X).mp hF with ⟨hr, hV, hs, _, hX⟩
  let ς : Fin D → ℝ := F.s ∘ Fin.cast (min_self D).symm
  have hS : F.Vᵀ ∈ orthogonalGroup (Fin D) ℝ := (mem_orthogonalGroup_iff' (Fin D) ℝ).mpr <| by
    rw [Matrix.transpose_transpose]; exact (mem_orthogonalGroup_iff (Fin D) ℝ).mp hV
  have hdiag : F.sigmaMatrix = diagonal ς := by
    ext i j; rw [FullSVD.sigmaMatrix_apply, diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceDIte, ↓reduceIte, ς, Function.comp_apply]; rfl
    · simp [hij, show i.1 ≠ j.1 from fun h ↦ hij (Fin.ext h)]
  have hX' : X = F.U * diagonal ς * F.Vᵀ := by rw [hX, FullSVD.eval_def, hdiag]
  obtain ⟨hQ, hU, hv, _, _⟩ := svd_to_polar_factors F.U F.Vᵀ ς hr hS hX'
  exact ⟨F.U, F.Vᵀ, ς, hr, hS, fun i ↦ hs _, hX', hQ, hU, hv⟩

/-- Shifter between identical configurations and coordinates equals the identity matrix. -/
theorem shifterMatrix_self (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) (hJ : IsUnit (jacobianMatrix Φ x).det) :
    shifterMatrix Φ Φ x x = 1 := by rw [shifterMatrix_def, nonsing_inv_mul _ hJ]

/-- Mutual inverse relation for two-point shifters (`eq:shifter_components`, line 727). -/
theorem shifterMatrix_mul_inv (Φₜ Φ₀ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (xₜ x₀ : EuclideanSpace ℝ (Fin D)) (hJₜ : IsUnit (jacobianMatrix Φₜ xₜ).det)
    (hJ₀ : IsUnit (jacobianMatrix Φ₀ x₀).det) :
    shifterMatrix Φₜ Φ₀ xₜ x₀ * shifterMatrix Φ₀ Φₜ x₀ xₜ = 1 ∧
      (shifterMatrix Φₜ Φ₀ xₜ x₀)⁻¹ = shifterMatrix Φ₀ Φₜ x₀ xₜ := by
  have hmul : shifterMatrix Φₜ Φ₀ xₜ x₀ * shifterMatrix Φ₀ Φₜ x₀ xₜ = 1 := by
    rw [shifterMatrix_def, shifterMatrix_def]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (jacobianMatrix Φ₀ x₀), mul_nonsing_inv _ hJ₀, Matrix.one_mul,
      nonsing_inv_mul _ hJₜ]
  exact ⟨hmul, inv_eq_right_inv hmul⟩

/-- In Cartesian coordinates, the shifter reduces to the identity matrix. -/
theorem shifterMatrix_cartesian (xₜ x₀ : EuclideanSpace ℝ (Fin D)) :
    shifterMatrix id id xₜ x₀ = 1 := by
  rw [shifterMatrix_def, jacobianMatrix_id, jacobianMatrix_id, inv_one, Matrix.one_mul]

/-- Metric orthogonality of the two-point shifter: `Sᵀ * gₜ * S = g₀`. -/
theorem shifterMatrix_metric_orthog (Φₜ Φ₀ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (xₜ x₀ : EuclideanSpace ℝ (Fin D)) (hJₜ : IsUnit (jacobianMatrix Φₜ xₜ).det) :
    (shifterMatrix Φₜ Φ₀ xₜ x₀)ᵀ * metricMatrix Φₜ xₜ * shifterMatrix Φₜ Φ₀ xₜ x₀ =
      metricMatrix Φ₀ x₀ := by
  rw [shifterMatrix_def, metricMatrix_def, metricMatrix_def, Matrix.transpose_mul]
  let Jₜ := jacobianMatrix Φₜ xₜ; have hJJ := mul_nonsing_inv Jₜ hJₜ
  have hJJ_t : Jₜ⁻¹ᵀ * Jₜᵀ = 1 := by rw [← Matrix.transpose_mul, hJJ, Matrix.transpose_one]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Jₜ⁻¹ᵀ, hJJ_t, Matrix.one_mul, ← Matrix.mul_assoc Jₜ, hJJ, Matrix.one_mul]

/-- The metric-adjoint transpose of the shifter equals its inverse `^0_t S` (line 727). -/
theorem metricAdjoint_shifterMatrix (Φₜ Φ₀ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (xₜ x₀ : EuclideanSpace ℝ (Fin D)) (hJₜ : IsUnit (jacobianMatrix Φₜ xₜ).det)
    (hJ₀ : IsUnit (jacobianMatrix Φ₀ x₀).det) :
    metricAdjoint (metricMatrix Φ₀ x₀) (metricMatrix Φₜ xₜ) (shifterMatrix Φₜ Φ₀ xₜ x₀) =
      shifterMatrix Φ₀ Φₜ x₀ xₜ := by
  have hG₀ : IsUnit (metricMatrix Φ₀ x₀).det := by
    rw [metricMatrix_def, Matrix.det_mul, Matrix.det_transpose]; exact hJ₀.mul hJ₀
  rw [metricAdjoint_def, show (metricMatrix Φ₀ x₀)⁻¹ * (shifterMatrix Φₜ Φ₀ xₜ x₀)ᵀ *
      metricMatrix Φₜ xₜ = (metricMatrix Φ₀ x₀)⁻¹ * ((shifterMatrix Φₜ Φ₀ xₜ x₀)ᵀ *
        metricMatrix Φₜ xₜ * shifterMatrix Φₜ Φ₀ xₜ x₀) * shifterMatrix Φ₀ Φₜ x₀ xₜ from by
    simp only [Matrix.mul_assoc, (shifterMatrix_mul_inv Φₜ Φ₀ xₜ x₀ hJₜ hJ₀).1, Matrix.mul_one]]
  rw [shifterMatrix_metric_orthog Φₜ Φ₀ xₜ x₀ hJₜ, nonsing_inv_mul _ hG₀, Matrix.one_mul]

/-- Caveat on line 727: while the tensor metric adjoint satisfies `S^T = S⁻¹`
(`metricAdjoint_shifterMatrix`), raw component-matrix transpose `Sᵀ` differs from `S⁻¹` in
non-orthonormal charts. -/
theorem shifterMatrix_rawTranspose_ne_inv :
    let Φ₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let Φₜ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (2 : ℝ) • x
    (shifterMatrix Φₜ Φ₀ 0 0)ᵀ ≠ (shifterMatrix Φₜ Φ₀ 0 0)⁻¹ := by
  intro Φ₀ Φₜ
  have hS : shifterMatrix Φₜ Φ₀ 0 0 = ((2 : ℝ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [shifterMatrix_def, jacobianMatrix_smul_id, jacobianMatrix_id, Matrix.mul_one]
    exact inv_eq_right_inv (by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num)
  have hS_inv : (shifterMatrix Φₜ Φ₀ 0 0)⁻¹ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    hS ▸ inv_eq_right_inv (by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num)
  rw [hS_inv, hS, transpose_smul, Matrix.transpose_one]
  intro heq; have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq; norm_num at h00

/-- Contravariant basis entries equal rows of `J_Φ⁻¹` when `J_Φ` is invertible. -/
theorem contravariantBasis_apply_eq_inv {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {x : EuclideanSpace ℝ (Fin D)} (hJ : IsUnit (jacobianMatrix Φ x).det) (a K : Fin D) :
    contravariantBasis Φ x a K = (jacobianMatrix Φ x)⁻¹ a K := by
  let J := jacobianMatrix Φ x; have hJJ := mul_nonsing_inv J hJ
  have hGinv : (metricMatrix Φ x)⁻¹ = J⁻¹ * J⁻¹ᵀ := inv_eq_right_inv <| by
    rw [metricMatrix_def]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc J, hJJ, Matrix.one_mul, ← Matrix.transpose_mul, nonsing_inv_mul J hJ,
      Matrix.transpose_one]
  have hrow : ∑ b : Fin D, (J⁻¹ * J⁻¹ᵀ) a b * covariantBasis Φ x b K =
      ((J⁻¹ * J⁻¹ᵀ) * Jᵀ) a K := by
    rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun b _ ↦ by
      rw [Matrix.transpose_apply, covariantBasis_apply]
  rw [contravariantBasis_apply, contravariantMetric_def, hGinv, hrow, Matrix.mul_assoc,
    ← Matrix.transpose_mul, hJJ, Matrix.transpose_one, Matrix.mul_one]

/-- Biorthogonality `⟪g^a, g_b⟫ = δ^a_b` between contravariant and covariant basis vectors. -/
theorem inner_contravariantBasis_covariantBasis
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {x : EuclideanSpace ℝ (Fin D)}
    (hJ : IsUnit (jacobianMatrix Φ x).det) (a b : Fin D) :
    ⟪contravariantBasis Φ x a, covariantBasis Φ x b⟫_ℝ = if a = b then 1 else 0 := by
  rw [PiLp.inner_apply]
  simp_rw [RCLike.inner_apply, conj_trivial, mul_comm (covariantBasis Φ x b _)]
  have hsum : ∑ K : Fin D, contravariantBasis Φ x a K * covariantBasis Φ x b K =
      ((jacobianMatrix Φ x)⁻¹ * jacobianMatrix Φ x) a b := by
    rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun K _ ↦ by
      rw [contravariantBasis_apply_eq_inv hJ a K, covariantBasis_apply]
  rw [hsum, nonsing_inv_mul _ hJ, Matrix.one_apply]

/-- Shifter entries equal `⟪g^a(xₜ), g_A(x₀)⟫_ℝ` (`eq:shifter_components`). -/
theorem shifterMatrix_apply_eq_inner (Φₜ Φ₀ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (xₜ x₀ : EuclideanSpace ℝ (Fin D))
    (hJₜ : (jacobianMatrix Φₜ xₜ)⁻¹ * jacobianMatrix Φₜ xₜ = 1) (a A : Fin D) :
    shifterMatrix Φₜ Φ₀ xₜ x₀ a A = ⟪contravariantBasis Φₜ xₜ a, covariantBasis Φ₀ x₀ A⟫_ℝ := by
  have hunit : IsUnit (jacobianMatrix Φₜ xₜ).det := isUnit_iff_ne_zero.mpr
    (right_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hJₜ, Matrix.det_one]))
  rw [shifterMatrix_def, Matrix.mul_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun K _ ↦ by rw [RCLike.inner_apply, conj_trivial, mul_comm,
    covariantBasis_apply, contravariantBasis_apply_eq_inv hunit a K]

end PolarSVDAndShifter

/-! ### 2. Metric-Adjoint Transpose and Mixed Cauchy-Green Tensors (Section 3.4) -/
section MetricAdjointAndCauchyGreen

/-- Inner-product conservation for metric-adjoint (`eq:def_gradient_transpose_components`). -/
theorem metricAdjoint_dot_conservation
    (Φ₀ Φₜ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x₀ xₜ : EuclideanSpace ℝ (Fin D)) (X : Matrix (Fin D) (Fin D) ℝ) (W w : Fin D → ℝ)
    (hG₀ : metricMatrix Φ₀ x₀ * contravariantMetric Φ₀ x₀ = 1) :
    dotProduct ((metricMatrix Φₜ xₜ).mulVec (X.mulVec W)) w =
      dotProduct ((metricMatrix Φ₀ x₀).mulVec W)
        ((metricAdjoint (metricMatrix Φ₀ x₀) (metricMatrix Φₜ xₜ) X).mulVec w) := by
  have hG₀s := (isSymm_metricMatrix Φ₀ x₀).eq; have hGₜs := (isSymm_metricMatrix Φₜ xₜ).eq
  have hG₀_inv : metricMatrix Φ₀ x₀ * (metricMatrix Φ₀ x₀)⁻¹ = 1 := by
    rwa [← contravariantMetric_def]
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hGₜs, dotProduct_mulVec,
    ← mulVec_transpose, mulVec_mulVec, dotProduct_comm]
  conv_rhs => rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hG₀s, mulVec_mulVec,
    metricAdjoint_def, ← Matrix.mul_assoc (metricMatrix Φ₀ x₀),
    ← Matrix.mul_assoc (metricMatrix Φ₀ x₀), hG₀_inv, Matrix.one_mul, dotProduct_comm]

/-- Coordinate formula for metric-adjoint (`eq:def_gradient_transpose_components`). -/
theorem metricAdjoint_eq_tensor_components
    (Φ₀ Φₜ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x₀ xₜ : EuclideanSpace ℝ (Fin D)) (X : Matrix (Fin D) (Fin D) ℝ) (A a : Fin D) :
    metricAdjoint (metricMatrix Φ₀ x₀) (metricMatrix Φₜ xₜ) X A a = ∑ B : Fin D, ∑ b : Fin D,
      X b B * contravariantMetric Φ₀ x₀ B A * metricMatrix Φₜ xₜ a b := by
  rw [metricAdjoint_apply]
  refine Finset.sum_congr rfl fun B _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [contravariantMetric_def, (isSymm_metricMatrix Φ₀ x₀).inv.apply A B,
    (isSymm_metricMatrix Φₜ xₜ).apply b a]; ring

/-- In Cartesian coordinates (`G₀ = Gₜ = 1`), the metric-adjoint reduces to the transpose. -/
theorem metricAdjoint_cartesian (X : Matrix ι ι ℝ) : metricAdjoint 1 1 X = Xᵀ := by
  rw [metricAdjoint_def, inv_one, Matrix.one_mul, Matrix.mul_one]

/-- Explicit component formula for the mixed right Cauchy-Green tensor (`eq:C_def`). -/
theorem curvilinearRightCG_apply (G₀ Gₜ X : Matrix ι ι ℝ) (A B : ι) :
    curvilinearRightCG G₀ Gₜ X A B =
      ∑ a : ι, ∑ C : ι, ∑ b : ι, G₀⁻¹ A C * X b C * Gₜ b a * X a B := by
  rw [curvilinearRightCG_def, Matrix.mul_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [metricAdjoint_apply, Finset.sum_mul]; simp_rw [Finset.sum_mul]

/-- Explicit component formula for the mixed left Cauchy-Green tensor (`eq:b_def`). -/
theorem curvilinearLeftCG_apply (G₀ Gₜ X : Matrix ι ι ℝ) (a b : ι) :
    curvilinearLeftCG G₀ Gₜ X a b =
      ∑ A : ι, ∑ B : ι, ∑ c : ι, X a A * G₀⁻¹ A B * X c B * Gₜ c b := by
  rw [curvilinearLeftCG_def, Matrix.mul_apply]; refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [metricAdjoint_apply, Finset.mul_sum]; simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun B _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring

/-- Trace equality between mixed left and right Cauchy-Green tensors. -/
theorem curvilinearLeftCG_trace_eq_rightCG_trace (G₀ Gₜ X : Matrix ι ι ℝ) :
    (curvilinearLeftCG G₀ Gₜ X).trace = (curvilinearRightCG G₀ Gₜ X).trace := by
  rw [curvilinearLeftCG_def, curvilinearRightCG_def, trace_mul_comm]

/-- Double contraction trace formula for `b` (`tr(b) = b^{ab} g_{ab}`, Eq. (781)). -/
theorem curvilinearLeftCG_trace_eq_double_contract (G₀ Gₜ X : Matrix ι ι ℝ) (hGₜ : Gₜ⁻¹ * Gₜ = 1)
    (hSymm : Gₜ.IsSymm) :
    (curvilinearLeftCG G₀ Gₜ X).trace =
      ∑ a : ι, ∑ b : ι, (curvilinearLeftCG G₀ Gₜ X * Gₜ⁻¹) a b * Gₜ a b := by
  conv_lhs => rw [← Matrix.mul_one (curvilinearLeftCG G₀ Gₜ X), ← hGₜ, ← Matrix.mul_assoc]
  simp only [trace, diag, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [hSymm.apply a b]

end MetricAdjointAndCauchyGreen

/-! ### 3. Coordinate-Invariant Jacobian and Cauchy-Green Determinant (Section 3.5) -/
section JacobianIdentities

/-- Cartesian-curvilinear deformation gradient transformation (`eq:Jacobian_components`). -/
theorem curvilinearDefGrad_cartesian_relation
    {Φₜ Ψₜ Φ₀ φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {x₀ xₜ : EuclideanSpace ℝ (Fin D)} (hΨₜ : DifferentiableAt ℝ Ψₜ (Φₜ xₜ))
    (hΦₜ : DifferentiableAt ℝ Φₜ xₜ) (hΨΦ : ∀ᶠ y in nhds xₜ, Ψₜ (Φₜ y) = y)
    (hpt : Φₜ xₜ = φ (Φ₀ x₀)) (hφ : DifferentiableAt ℝ φ (Φ₀ x₀))
    (hΦ₀ : DifferentiableAt ℝ Φ₀ x₀) (hΦ₀_det : IsUnit (jacobianMatrix Φ₀ x₀).det) :
    jacobianMatrix φ (Φ₀ x₀) =
      jacobianMatrix Φₜ xₜ * curvilinearDefGrad Ψₜ Φ₀ φ x₀ * (jacobianMatrix Φ₀ x₀)⁻¹ := by
  have hΨ_pt : DifferentiableAt ℝ Ψₜ ((φ ∘ Φ₀) x₀) := by rwa [Function.comp_apply, ← hpt]
  have hJₜ : IsUnit (jacobianMatrix Φₜ xₜ).det := isUnit_iff_ne_zero.mpr
    (right_ne_zero_of_mul_eq_one (by
      rw [← Matrix.det_mul, jacobianMatrix_comp_inv_left hΨₜ hΦₜ hΨΦ, Matrix.det_one]))
  rw [curvilinearDefGrad_def, jacobianMatrix_comp (x := x₀) hΨ_pt (hφ.comp x₀ hΦ₀),
    jacobianMatrix_comp (x := x₀) hφ hΦ₀]; dsimp only [Function.comp_apply]
  rw [← hpt, jacobianMatrix_inv_eq hΨₜ hΦₜ hΨΦ]; simp only [Matrix.mul_assoc]
  rw [mul_nonsing_inv _ hΦ₀_det, Matrix.mul_one, ← Matrix.mul_assoc, mul_nonsing_inv _ hJₜ,
    Matrix.one_mul]

/-- Metric determinant identities: `det(g) = (det J_Φ)^2` and `√(det g) = |det J_Φ|`. -/
theorem det_metricMatrix_eq_sq (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) :
    (metricMatrix Φ x).det = jacobianDet Φ x ^ 2 ∧
      Real.sqrt (metricMatrix Φ x).det = |jacobianDet Φ x| := by
  have hdet : (metricMatrix Φ x).det = jacobianDet Φ x ^ 2 := by
    rw [metricMatrix_def, Matrix.det_mul, Matrix.det_transpose, jacobianDet_eq_det, sq]
  exact ⟨hdet, by rw [hdet, Real.sqrt_sq_eq_abs]⟩

/-- Coordinate-invariant Jacobian equals the Cartesian determinant (`eq:Jacobian_components`). -/
theorem curvilinearJacobian_eq_cartesian_det
    {Φₜ Φ₀ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {xₜ x₀ : EuclideanSpace ℝ (Fin D)} (X : Matrix (Fin D) (Fin D) ℝ)
    (hJₜ : 0 < jacobianDet Φₜ xₜ) (hJ₀ : 0 < jacobianDet Φ₀ x₀) :
    curvilinearJacobian (metricMatrix Φ₀ x₀) (metricMatrix Φₜ xₜ) X =
      (jacobianMatrix Φₜ xₜ * X * (jacobianMatrix Φ₀ x₀)⁻¹).det := by
  rw [curvilinearJacobian_def, (det_metricMatrix_eq_sq Φₜ xₜ).2, (det_metricMatrix_eq_sq Φ₀ x₀).2,
    abs_of_pos hJₜ, abs_of_pos hJ₀, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv]
  simp only [Ring.inverse_eq_inv', ← jacobianDet_eq_det]; field_simp [hJ₀.ne']

/-- Cauchy-Green determinant relation (`eq:Jacobian_Cauchy-Green`): `√det C = √det b = |J|`. -/
theorem sqrt_det_cauchyGreen_eq (G₀ Gₜ X : Matrix ι ι ℝ) (hGₜ : 0 ≤ Gₜ.det) :
    Real.sqrt (curvilinearRightCG G₀ Gₜ X).det = |curvilinearJacobian G₀ Gₜ X| ∧
      Real.sqrt (curvilinearLeftCG G₀ Gₜ X).det = |curvilinearJacobian G₀ Gₜ X| := by
  have hdet_r : (curvilinearRightCG G₀ Gₜ X).det = X.det ^ 2 * (Gₜ.det / G₀.det) := by
    rw [curvilinearRightCG_def, metricAdjoint_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_nonsing_inv, Matrix.det_transpose]
    simp only [Ring.inverse_eq_inv']; ring
  have hdet_l : (curvilinearLeftCG G₀ Gₜ X).det = X.det ^ 2 * (Gₜ.det / G₀.det) := by
    rw [curvilinearLeftCG_def, metricAdjoint_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_nonsing_inv, Matrix.det_transpose]
    simp only [Ring.inverse_eq_inv']; ring
  have hsqrt : Real.sqrt (X.det ^ 2 * (Gₜ.det / G₀.det)) = |curvilinearJacobian G₀ Gₜ X| := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_div hGₜ,
      curvilinearJacobian_def, abs_mul,
      abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  exact ⟨hdet_r ▸ hsqrt, hdet_l ▸ hsqrt⟩

/-- Positivity of `curvilinearJacobian` and sign-free `√(det C) = J`. -/
theorem curvilinearJacobian_pos_of_det_pos {G₀ Gₜ X : Matrix ι ι ℝ} (hG₀ : 0 < G₀.det)
    (hGₜ : 0 < Gₜ.det) (hX : 0 < X.det) :
    0 < curvilinearJacobian G₀ Gₜ X ∧
      Real.sqrt (curvilinearRightCG G₀ Gₜ X).det = curvilinearJacobian G₀ Gₜ X := by
  have hJ : 0 < curvilinearJacobian G₀ Gₜ X := by rw [curvilinearJacobian_def]; positivity
  exact ⟨hJ, (sqrt_det_cauchyGreen_eq G₀ Gₜ X hGₜ.le).1.trans (abs_of_pos hJ)⟩

end JacobianIdentities

/-! ### 4. Christoffel Symbols, Covariant Derivatives, and Displacements (Sections 3.6–3.7) -/
section CovariantCalculusAndDisplacements

/-- Symmetry of the Christoffel symbol of the second kind for `C²` charts (Eq. (838)). -/
theorem christoffelSymbol_symm {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {x : EuclideanSpace ℝ (Fin D)} (hΦ : ContDiffAt ℝ 2 Φ x) (C A B : Fin D) :
    christoffelSymbol Φ x C A B = christoffelSymbol Φ x C B A := by
  rw [christoffelSymbol_def, christoffelSymbol_def]
  refine Finset.sum_congr rfl fun J _ ↦ congrArg ((jacobianMatrix Φ x)⁻¹ C J * ·) ?_
  simp_rw [show ∀ y, jacobianMatrix Φ y J A = partialDeriv A (fun z ↦ Φ z J) y from
      fun y ↦ jacobianMatrix_apply Φ y J A,
    show ∀ y, jacobianMatrix Φ y J B = partialDeriv B (fun z ↦ Φ z J) y from
      fun y ↦ jacobianMatrix_apply Φ y J B]
  exact partialDeriv_comm
    ((EuclideanSpace.proj J : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ).contDiff.contDiffAt.comp x hΦ) B A

/-- Partial derivative of a covariant basis vector (`eq:Christoffel_symbol_original`). -/
theorem partialDeriv_covariantBasis {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {x : EuclideanSpace ℝ (Fin D)} (hJ : IsUnit (jacobianMatrix Φ x).det) (A B : Fin D) :
    WithLp.toLp 2 (fun J ↦ partialDeriv B (fun y ↦ covariantBasis Φ y A J) x) =
      ∑ C : Fin D, christoffelSymbol Φ x C A B • covariantBasis Φ x C := by
  ext K; simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  change partialDeriv B (fun y ↦ covariantBasis Φ y A K) x = _
  have hrhs : ∑ C : Fin D, christoffelSymbol Φ x C A B * covariantBasis Φ x C K =
      ∑ J : Fin D, (jacobianMatrix Φ x * (jacobianMatrix Φ x)⁻¹) K J *
        partialDeriv B (fun y ↦ jacobianMatrix Φ y J A) x := by
    simp_rw [christoffelSymbol_def, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ ↦ ?_; rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun C _ ↦ by rw [covariantBasis_apply]; ring
  rw [hrhs, mul_nonsing_inv _ hJ, Finset.sum_eq_single K] <;>
    simp +contextual [covariantBasis_apply, one_apply_ne, Ne.symm]

/-- Partial derivative of a contravariant basis vector (`eq:der_covector_basis`). -/
theorem partialDeriv_contravariantBasis {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {x : EuclideanSpace ℝ (Fin D)} (hΦ : ContDiffAt ℝ 2 Φ x)
    (hJ : IsUnit (jacobianMatrix Φ x).det) (C B : Fin D) :
    WithLp.toLp 2 (fun J ↦ partialDeriv B (fun y ↦ contravariantBasis Φ y C J) x) =
      -∑ A : Fin D, christoffelSymbol Φ x C A B • contravariantBasis Φ x A := by
  have hev_unit : ∀ᶠ y in nhds x, IsUnit (jacobianMatrix Φ y).det :=
    ((differentiableAt_jacobianDet hΦ).continuousAt.eventually_ne
      (jacobianDet_eq_det Φ x ▸ hJ.ne_zero)).mono fun y hy ↦
        isUnit_iff_ne_zero.mpr (jacobianDet_eq_det Φ y ▸ hy)
  have hinv_diff := diffAt_jMat_inv_entry hΦ hJ
  let Jmat := jacobianMatrix Φ x
  let dInv : Fin D → ℝ := fun K ↦ partialDeriv B (fun y ↦ (jacobianMatrix Φ y)⁻¹ C K) x
  have hdiff_row : ∀ E : Fin D,
      ∑ K : Fin D, dInv K * Jmat K E + christoffelSymbol Φ x C E B = 0 := fun E ↦ by
    have hconst : (fun y ↦ ∑ K : Fin D, (jacobianMatrix Φ y)⁻¹ C K * jacobianMatrix Φ y K E)
        =ᶠ[nhds x] fun _ ↦ if C = E then (1 : ℝ) else 0 := hev_unit.mono fun y hy ↦ by
      dsimp only; rw [← Matrix.mul_apply, nonsing_inv_mul _ hy, Matrix.one_apply]
    have hzero := (partialDeriv_congr_eventuallyEq hconst B).trans (partialDeriv_const B _ x)
    rw [partialDeriv_finset_sum Finset.univ (fun K _ ↦
      (hinv_diff C K).fun_mul (differentiableAt_jacobianMatrix_entry hΦ K E)) B] at hzero
    rw [christoffelSymbol_def, ← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl fun K _ ↦ partialDeriv_mul (hinv_diff C K)
      (differentiableAt_jacobianMatrix_entry hΦ K E) B).symm.trans hzero
  ext J; change partialDeriv B (fun y ↦ contravariantBasis Φ y C J) x = _
  rw [partialDeriv_congr_eventuallyEq
    (hev_unit.mono fun y hy ↦ contravariantBasis_apply_eq_inv hy C J) B]
  simp only [PiLp.neg_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  have hcontract : ∑ E : Fin D, (∑ K : Fin D, dInv K * Jmat K E +
      christoffelSymbol Φ x C E B) * Jmat⁻¹ E J = 0 :=
    Finset.sum_eq_zero fun E _ ↦ by rw [hdiff_row E, zero_mul]
  simp_rw [add_mul, Finset.sum_add_distrib] at hcontract
  have hJJ : Jmat * Jmat⁻¹ = 1 := mul_nonsing_inv _ hJ
  have hfirst : ∑ E : Fin D, (∑ K : Fin D, dInv K * Jmat K E) * Jmat⁻¹ E J = dInv J := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    have hmul : ∀ K, ∑ E : Fin D, dInv K * Jmat K E * Jmat⁻¹ E J =
        dInv K * (Jmat * Jmat⁻¹) K J := fun K ↦ by
      rw [Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun E _ ↦ by ring
    simp_rw [hmul, hJJ]; rw [Finset.sum_eq_single J] <;> simp +contextual [one_apply_ne]
  have hsecond : ∑ E : Fin D, christoffelSymbol Φ x C E B * Jmat⁻¹ E J =
      ∑ A : Fin D, christoffelSymbol Φ x C A B * contravariantBasis Φ x A J :=
    Finset.sum_congr rfl fun A _ ↦ by rw [contravariantBasis_apply_eq_inv hJ A J]
  change dInv J = _; linarith

/-- In Cartesian coordinates, all Christoffel symbols vanish (Eq. (857)). -/
theorem christoffelSymbol_cartesian_zero (x : EuclideanSpace ℝ (Fin D)) (C A B : Fin D) :
    christoffelSymbol id x C A B = 0 := by
  rw [christoffelSymbol_def]
  simp_rw [jacobianMatrix_id, partialDeriv_const, mul_zero, Finset.sum_const_zero]

/-- Derivative of a vector field expansion `∂_B (∑ A, W^A g_A) = ∑ A, W^A|_B g_A`. -/
theorem partialDeriv_vector_expansion {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {W : Fin D → EuclideanSpace ℝ (Fin D) → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hΦ : ContDiffAt ℝ 2 Φ x) (hJ : IsUnit (jacobianMatrix Φ x).det)
    (hW : ∀ A, DifferentiableAt ℝ (W A) x) (B K : Fin D) :
    partialDeriv B (fun y ↦ ∑ A : Fin D, W A y * covariantBasis Φ y A K) x =
      ∑ A : Fin D, covariantDerivVec Φ W x A B * covariantBasis Φ x A K := by
  have hg : ∀ A : Fin D, DifferentiableAt ℝ (fun y ↦ covariantBasis Φ y A K) x := fun A ↦ by
    simp_rw [covariantBasis_apply]; exact differentiableAt_jacobianMatrix_entry hΦ K A
  rw [partialDeriv_finset_sum Finset.univ (fun A _ ↦ (hW A).fun_mul (hg A)) B]
  have hprod : ∑ A : Fin D, partialDeriv B (fun y ↦ W A y * covariantBasis Φ y A K) x =
      (∑ A : Fin D, partialDeriv B (W A) x * covariantBasis Φ x A K) + ∑ A : Fin D,
        W A x * ∑ C : Fin D, christoffelSymbol Φ x C A B * covariantBasis Φ x C K := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [partialDeriv_mul (hW A) (hg A) B]
    have hb := congrArg (fun v : EuclideanSpace ℝ (Fin D) ↦ v K)
      (partialDeriv_covariantBasis hJ A B)
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] at hb
    change partialDeriv B (fun y ↦ covariantBasis Φ y A K) x = _ at hb; rw [hb]
  have hswap : ∑ A : Fin D, W A x * ∑ C : Fin D,
      christoffelSymbol Φ x C A B * covariantBasis Φ x C K = ∑ A : Fin D,
      (∑ C : Fin D, christoffelSymbol Φ x A B C * W C x) * covariantBasis Φ x A K := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun C _ ↦ by
      rw [christoffelSymbol_symm hΦ A B C]; ring
  rw [hprod, hswap, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun A _ ↦ by rw [covariantDerivVec_apply]; ring

/-- Partial derivative of the covariant metric tensor (`MainArxiv.tex` lines 830–834):
`∂_A g_{BC} = ∑_E Γ^E_{BA} g_{EC} + ∑_E Γ^E_{CA} g_{BE}`. -/
theorem partialDeriv_metricMatrix
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {x : EuclideanSpace ℝ (Fin D)} (hΦ : ContDiffAt ℝ 2 Φ x)
    (hJ : IsUnit (jacobianMatrix Φ x).det) (A B C : Fin D) :
    partialDeriv A (fun y ↦ metricMatrix Φ y B C) x =
      ∑ E : Fin D, christoffelSymbol Φ x E B A * metricMatrix Φ x E C +
        ∑ E : Fin D, christoffelSymbol Φ x E C A * metricMatrix Φ x B E := by
  have hmet : ∀ y I J, metricMatrix Φ y I J =
      ∑ K : Fin D, jacobianMatrix Φ y K I * jacobianMatrix Φ y K J := fun y I J ↦ by
    rw [metricMatrix_def, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun K _ ↦ by rw [Matrix.transpose_apply]
  have hd : ∀ I, DifferentiableAt ℝ (fun y ↦ jacobianMatrix Φ y I B) x := fun I ↦
    differentiableAt_jacobianMatrix_entry hΦ I B
  have hdC : ∀ I, DifferentiableAt ℝ (fun y ↦ jacobianMatrix Φ y I C) x := fun I ↦
    differentiableAt_jacobianMatrix_entry hΦ I C
  have hcov : ∀ I B' A', partialDeriv A' (fun y ↦ jacobianMatrix Φ y I B') x =
      ∑ E : Fin D, christoffelSymbol Φ x E B' A' * jacobianMatrix Φ x I E := fun I B' A' ↦ by
    have hb := congrArg (fun v : EuclideanSpace ℝ (Fin D) ↦ v I)
      (partialDeriv_covariantBasis hJ B' A')
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] at hb
    simpa only [covariantBasis_apply] using hb
  rw [show (fun y ↦ metricMatrix Φ y B C) =
      fun y ↦ ∑ K : Fin D, jacobianMatrix Φ y K B * jacobianMatrix Φ y K C from
    funext fun y ↦ hmet y B C]
  rw [partialDeriv_finset_sum Finset.univ (fun K _ ↦ (hd K).fun_mul (hdC K)) A]
  simp_rw [fun K ↦ partialDeriv_mul (hd K) (hdC K) A, hcov _ B A, hcov _ C A, Finset.sum_mul,
    Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun E _ ↦ ?_
    rw [hmet x E C, Finset.mul_sum]
    exact Finset.sum_congr rfl fun K _ ↦ by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun E _ ↦ ?_
    rw [hmet x B E, Finset.mul_sum]
    exact Finset.sum_congr rfl fun K _ ↦ by ring

/-- Section 3.6 divergence product rule for a mixed tensor contraction (`MainArxiv.tex` lines
864–872): `Div(V · H) = Grad(V) : H + V · Div(H)` for `W^A = ∑_B V^B H_B^A`. -/
theorem covariantDivVec_mixed_contraction_product
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {V : Fin D → EuclideanSpace ℝ (Fin D) → ℝ}
    {H : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (hΦ : ContDiffAt ℝ 2 Φ x)
    (hV : ∀ B, DifferentiableAt ℝ (V B) x)
    (hH : ∀ B A, DifferentiableAt ℝ (fun y ↦ H y B A) x) :
    covariantDivVec Φ (fun A y ↦ ∑ B : Fin D, V B y * H y B A) x =
      (∑ A : Fin D, ∑ B : Fin D, covariantDerivVec Φ V x B A * H x B A) +
        ∑ B : Fin D, V B x *
          ((∑ A : Fin D, partialDeriv A (fun y ↦ H y B A) x) +
            (∑ A : Fin D, ∑ E : Fin D, christoffelSymbol Φ x A A E * H x B E) -
            ∑ A : Fin D, ∑ E : Fin D, christoffelSymbol Φ x E B A * H x E A) := by
  rw [covariantDivVec_def, Matrix.trace]
  simp_rw [Matrix.diag_apply, covariantDerivVec_apply]
  have hpd : ∀ A : Fin D,
      partialDeriv A (fun y ↦ ∑ B : Fin D, V B y * H y B A) x =
        ∑ B : Fin D, (partialDeriv A (V B) x * H x B A +
          V B x * partialDeriv A (fun y ↦ H y B A) x) := fun A ↦ by
    rw [partialDeriv_finset_sum Finset.univ (fun B _ ↦ (hV B).fun_mul (hH B A)) A]
    exact Finset.sum_congr rfl fun B _ ↦ partialDeriv_mul (hV B) (hH B A) A
  simp only [hpd, Finset.sum_add_distrib]
  have hc1 : (∑ A : Fin D, ∑ B : Fin D,
      (partialDeriv A (V B) x + ∑ E : Fin D, christoffelSymbol Φ x B A E * V E x) *
        H x B A) =
      (∑ A : Fin D, ∑ B : Fin D, partialDeriv A (V B) x * H x B A) +
        ∑ A : Fin D, ∑ B : Fin D, ∑ E : Fin D,
          christoffelSymbol Φ x E B A * V B x * H x E A := by
    simp_rw [add_mul, Finset.sum_add_distrib]; congr 1
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_comm.trans
      (Finset.sum_congr rfl fun B _ ↦ Finset.sum_congr rfl fun E _ ↦ ?_)
    rw [christoffelSymbol_symm hΦ E A B]
  have hchr : (∑ A : Fin D, ∑ E : Fin D,
      christoffelSymbol Φ x A A E * ∑ B : Fin D, V B x * H x B E) =
      ∑ B : Fin D, V B x *
        ∑ A : Fin D, ∑ E : Fin D, christoffelSymbol Φ x A A E * H x B E := by
    calc
      (∑ A : Fin D, ∑ E : Fin D,
          christoffelSymbol Φ x A A E * ∑ B : Fin D, V B x * H x B E)
        = ∑ A : Fin D, ∑ B : Fin D, ∑ E : Fin D,
            christoffelSymbol Φ x A A E * (V B x * H x B E) := by
          refine Finset.sum_congr rfl fun A _ ↦ ?_
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ = ∑ B : Fin D, ∑ A : Fin D, ∑ E : Fin D,
            V B x * (christoffelSymbol Φ x A A E * H x B E) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun B _ ↦ Finset.sum_congr rfl fun A _ ↦
            Finset.sum_congr rfl fun E _ ↦ by ring
      _ = ∑ B : Fin D, V B x *
            ∑ A : Fin D, ∑ E : Fin D, christoffelSymbol Φ x A A E * H x B E := by
          refine Finset.sum_congr rfl fun B _ ↦ ?_; simp_rw [← Finset.mul_sum]
  have hmix : (∑ B : Fin D, V B x * ((∑ A : Fin D, partialDeriv A (fun y ↦ H y B A) x) +
      (∑ A : Fin D, ∑ E : Fin D, christoffelSymbol Φ x A A E * H x B E) -
      ∑ A : Fin D, ∑ E : Fin D, christoffelSymbol Φ x E B A * H x E A)) =
      (∑ A : Fin D, ∑ B : Fin D, V B x * partialDeriv A (fun y ↦ H y B A) x) +
        (∑ B : Fin D, V B x *
          ∑ A : Fin D, ∑ E : Fin D, christoffelSymbol Φ x A A E * H x B E) -
        ∑ A : Fin D, ∑ B : Fin D, ∑ E : Fin D,
          christoffelSymbol Φ x E B A * V B x * H x E A := by
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hm1 : (∑ B : Fin D, V B x * ∑ A : Fin D, partialDeriv A (fun y ↦ H y B A) x) =
        ∑ A : Fin D, ∑ B : Fin D, V B x * partialDeriv A (fun y ↦ H y B A) x := by
      rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    have hm2 : (∑ B : Fin D, V B x *
          ∑ A : Fin D, ∑ E : Fin D, christoffelSymbol Φ x E B A * H x E A) =
        ∑ A : Fin D, ∑ B : Fin D, ∑ E : Fin D,
          christoffelSymbol Φ x E B A * V B x * H x E A := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦
        Finset.sum_congr rfl fun E _ ↦ by ring
    rw [hm1, hm2]
  rw [hc1, hchr, hmix]; ring

/-- Section 3.6 divergence product rule for contravariant tensor `H^{CA}` via `metricMatrix Φ`
(`MainArxiv.tex` lines 864–872): `Div(V · g · H) = Grad(V) : (g * H) + (V · g) · div(H)`. -/
theorem covariantDivVec_contraction_product
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {V : Fin D → EuclideanSpace ℝ (Fin D) → ℝ}
    {H : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (hΦ : ContDiffAt ℝ 2 Φ x)
    (hJ : IsUnit (jacobianMatrix Φ x).det) (hV : ∀ B, DifferentiableAt ℝ (V B) x)
    (hH : ∀ C A, DifferentiableAt ℝ (fun y ↦ H y C A) x) :
    covariantDivVec Φ
        (fun A y ↦ ∑ B : Fin D, ∑ C : Fin D, V B y * metricMatrix Φ y B C * H y C A) x =
      (∑ A : Fin D, ∑ B : Fin D, ∑ C : Fin D,
        covariantDerivVec Φ V x B A * metricMatrix Φ x B C * H x C A) +
        ∑ B : Fin D, ∑ C : Fin D,
          V B x * metricMatrix Φ x B C * covariantDivContravariant2 Φ H x C := by
  let Hm : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ :=
    fun y ↦ metricMatrix Φ y * H y
  have hHm_eq : ∀ y B A, Hm y B A = ∑ C : Fin D, metricMatrix Φ y B C * H y C A :=
    fun y B A ↦ Matrix.mul_apply
  have hg_diff : ∀ B C, DifferentiableAt ℝ (fun y ↦ metricMatrix Φ y B C) x := fun B C ↦ by
    rw [show (fun y ↦ metricMatrix Φ y B C) =
        fun y ↦ ∑ K : Fin D, jacobianMatrix Φ y K B * jacobianMatrix Φ y K C from
      funext fun y ↦ by
        rw [metricMatrix_def, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun K _ ↦ by rw [Matrix.transpose_apply]]
    exact DifferentiableAt.fun_sum fun K _ ↦
      (differentiableAt_jacobianMatrix_entry hΦ K B).fun_mul
        (differentiableAt_jacobianMatrix_entry hΦ K C)
  have hHm_diff : ∀ B A, DifferentiableAt ℝ (fun y ↦ Hm y B A) x := fun B A ↦ by
    rw [show (fun y ↦ Hm y B A) = fun y ↦ ∑ C : Fin D, metricMatrix Φ y B C * H y C A from
      funext fun y ↦ hHm_eq y B A]
    exact DifferentiableAt.fun_sum fun C _ ↦ (hg_diff B C).fun_mul (hH C A)
  have hW : (fun A y ↦ ∑ B : Fin D, ∑ C : Fin D, V B y * metricMatrix Φ y B C * H y C A) =
      fun A y ↦ ∑ B : Fin D, V B y * Hm y B A := by
    ext A y; refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [hHm_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun C _ ↦ mul_assoc _ _ _
  rw [hW, covariantDivVec_mixed_contraction_product hΦ hV hHm_diff]; congr 1
  · refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
    rw [hHm_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun C _ ↦ (mul_assoc _ _ _).symm
  · refine Finset.sum_congr rfl fun B _ ↦ ?_
    trans V B x * ∑ C : Fin D, metricMatrix Φ x B C * covariantDivContravariant2 Φ H x C
    · refine congrArg (V B x * ·) ?_
      have hdp : ∀ A : Fin D, partialDeriv A (fun y ↦ Hm y B A) x =
          (∑ C : Fin D, partialDeriv A (fun y ↦ metricMatrix Φ y B C) x * H x C A) +
            ∑ C : Fin D, metricMatrix Φ x B C * partialDeriv A (fun y ↦ H y C A) x := fun A ↦ by
        rw [show (fun y ↦ Hm y B A) = fun y ↦ ∑ C : Fin D, metricMatrix Φ y B C * H y C A from
            funext fun y ↦ hHm_eq y B A,
          partialDeriv_finset_sum Finset.univ (fun C _ ↦ (hg_diff B C).fun_mul (hH C A)) A,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun C _ ↦ partialDeriv_mul (hg_diff B C) (hH C A) A
      simp_rw [hdp]
      simp_rw [hHm_eq, partialDeriv_metricMatrix hΦ hJ _ B _, covariantDivContravariant2_def]
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      have h1 : (∑ A : Fin D, ∑ C : Fin D, ∑ E : Fin D,
          christoffelSymbol Φ x E B A * metricMatrix Φ x E C * H x C A) =
          ∑ A : Fin D, ∑ E : Fin D, ∑ C : Fin D,
            christoffelSymbol Φ x E B A * (metricMatrix Φ x E C * H x C A) := by
        refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_comm.trans
          (Finset.sum_congr rfl fun E _ ↦ Finset.sum_congr rfl fun C _ ↦ by ring)
      have h2 : (∑ A : Fin D, ∑ C : Fin D, ∑ E : Fin D,
          christoffelSymbol Φ x E C A * metricMatrix Φ x B E * H x C A) =
          ∑ C : Fin D, ∑ b : Fin D, ∑ a : Fin D,
            metricMatrix Φ x B C * (H x b a * christoffelSymbol Φ x C b a) := by
        calc
          (∑ A : Fin D, ∑ C : Fin D, ∑ E : Fin D,
              christoffelSymbol Φ x E C A * metricMatrix Φ x B E * H x C A)
            = ∑ A : Fin D, ∑ E : Fin D, ∑ C : Fin D,
                christoffelSymbol Φ x E C A * metricMatrix Φ x B E * H x C A :=
              Finset.sum_congr rfl fun A _ ↦ Finset.sum_comm
          _ = ∑ E : Fin D, ∑ A : Fin D, ∑ C : Fin D,
                christoffelSymbol Φ x E C A * metricMatrix Φ x B E * H x C A := Finset.sum_comm
          _ = ∑ C : Fin D, ∑ b : Fin D, ∑ a : Fin D,
                metricMatrix Φ x B C * (H x b a * christoffelSymbol Φ x C b a) :=
              Finset.sum_congr rfl fun C _ ↦ Finset.sum_comm.trans
                (Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring)
      have h3 : (∑ A : Fin D, ∑ C : Fin D,
          metricMatrix Φ x B C * partialDeriv A (fun y ↦ H y C A) x) =
          ∑ C : Fin D, ∑ A : Fin D,
            metricMatrix Φ x B C * partialDeriv A (fun y ↦ H y C A) x := Finset.sum_comm
      have h4 : (∑ A : Fin D, ∑ E : Fin D, ∑ C : Fin D,
          christoffelSymbol Φ x A A E * (metricMatrix Φ x B C * H x C E)) =
          ∑ C : Fin D, ∑ A : Fin D, ∑ E : Fin D,
            metricMatrix Φ x B C * (H x C E * christoffelSymbol Φ x A A E) := by
        calc
          (∑ A : Fin D, ∑ E : Fin D, ∑ C : Fin D,
              christoffelSymbol Φ x A A E * (metricMatrix Φ x B C * H x C E))
            = ∑ A : Fin D, ∑ C : Fin D, ∑ E : Fin D,
                christoffelSymbol Φ x A A E * (metricMatrix Φ x B C * H x C E) :=
              Finset.sum_congr rfl fun A _ ↦ Finset.sum_comm
          _ = ∑ C : Fin D, ∑ A : Fin D, ∑ E : Fin D,
                metricMatrix Φ x B C * (H x C E * christoffelSymbol Φ x A A E) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun C _ ↦ Finset.sum_congr rfl fun A _ ↦
                Finset.sum_congr rfl fun E _ ↦ by ring
      rw [h1, h2, h3, h4]
      rw [show ∀ a b c d : ℝ, a + b + c + d - a = b + c + d from fun _ _ _ _ ↦ by ring]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      simp_rw [← Finset.mul_sum]; ring
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun C _ ↦ (mul_assoc _ _ _).symm


/-- Two-point covariant gradient chain rule (`eq:gradient_transformation`). -/
theorem twoPointCovariantGrad_eq_spatial_mul
    {Φₜ ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {X : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ}
    {W w : Fin D → EuclideanSpace ℝ (Fin D) → ℝ} {x₀ : EuclideanSpace ℝ (Fin D)}
    (hΦₜ : ContDiffAt ℝ 2 Φₜ (ψ x₀)) (hψ : DifferentiableAt ℝ ψ x₀)
    (hw : ∀ a, DifferentiableAt ℝ (w a) (ψ x₀)) (hW : ∀ a, W a = fun y ↦ w a (ψ y))
    (hX : X x₀ = jacobianMatrix ψ x₀) :
    twoPointCovariantGrad Φₜ ψ X W x₀ = covariantDerivVec Φₜ w (ψ x₀) * jacobianMatrix ψ x₀ := by
  ext a B; rw [twoPointCovariantGrad_apply, Matrix.mul_apply]
  have hcomp : partialDeriv B (W a) x₀ =
      ∑ c : Fin D, partialDeriv c (w a) (ψ x₀) * jacobianMatrix ψ x₀ c B := by
    rw [hW a, partialDeriv_comp (hw a) hψ B]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [jacobianMatrix_apply]
  rw [hcomp]; symm; simp_rw [covariantDerivVec_apply, add_mul, Finset.sum_add_distrib]; congr 1
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ by
    rw [christoffelSymbol_symm hΦₜ a c b, hX, hW b]; ring

/-- Shifter transformation between material and spatial displacement components
(`eq:displacements_and_shifter`). -/
theorem displacement_and_shifter {Φₜ Φ₀ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {xₜ x₀ : EuclideanSpace ℝ (Fin D)} {u U : Fin D → ℝ} (hJₜ : IsUnit (jacobianMatrix Φₜ xₜ).det)
    (hvec : ∑ a : Fin D, u a • covariantBasis Φₜ xₜ a =
      ∑ B : Fin D, U B • covariantBasis Φ₀ x₀ B) :
    u = (shifterMatrix Φₜ Φ₀ xₜ x₀).mulVec U := by
  ext c
  have hinner := congrArg (fun v : EuclideanSpace ℝ (Fin D) ↦ ⟪contravariantBasis Φₜ xₜ c, v⟫_ℝ)
    hvec
  simp only [inner_sum, inner_smul_right] at hinner
  have hlhs : ∑ a : Fin D, u a * ⟪contravariantBasis Φₜ xₜ c, covariantBasis Φₜ xₜ a⟫_ℝ =
      u c := by
    have heq : ∀ a : Fin D, u a * ⟪contravariantBasis Φₜ xₜ c, covariantBasis Φₜ xₜ a⟫_ℝ =
        if c = a then u a else 0 := fun a ↦ by
      rw [inner_contravariantBasis_covariantBasis hJₜ c a]; split_ifs <;> ring
    simp [heq]
  have hrhs : ∑ B : Fin D, U B * ⟪contravariantBasis Φₜ xₜ c, covariantBasis Φ₀ x₀ B⟫_ℝ =
      (shifterMatrix Φₜ Φ₀ xₜ x₀).mulVec U c := by
    rw [Matrix.mulVec, dotProduct]; exact Finset.sum_congr rfl fun B _ ↦ by
      rw [shifterMatrix_apply_eq_inner Φₜ Φ₀ xₜ x₀ (nonsing_inv_mul _ hJₜ) c B, mul_comm]
  exact hlhs.symm.trans (hinner.trans hrhs)

/-- Total deformation gradient from material displacement
(`eq:deformation_gradient_components_material_displ`): `X = S_{t ← 0} * (1 + Grad U)`. -/
theorem curvilinearDefGrad_from_material_displacement
    {Φₜ Ψₜ Φ₀ φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {U : Fin D → EuclideanSpace ℝ (Fin D) → ℝ} {x₀ xₜ : EuclideanSpace ℝ (Fin D)}
    (hΦ₀ : ContDiffAt ℝ 2 Φ₀ x₀) (hJ₀ : IsUnit (jacobianMatrix Φ₀ x₀).det)
    (hU : ∀ B, DifferentiableAt ℝ (U B) x₀)
    (hdisp : ∀ᶠ y in nhds x₀, φ (Φ₀ y) = Φ₀ y + ∑ B : Fin D, U B y • covariantBasis Φ₀ y B)
    (hΨₜ : DifferentiableAt ℝ Ψₜ (Φₜ xₜ)) (hΦₜ : DifferentiableAt ℝ Φₜ xₜ)
    (hΨΦₜ : ∀ᶠ z in nhds xₜ, Ψₜ (Φₜ z) = z) (hpt : Φₜ xₜ = φ (Φ₀ x₀)) :
    curvilinearDefGrad Ψₜ Φ₀ φ x₀ =
      shifterMatrix Φₜ Φ₀ xₜ x₀ * (1 + covariantDerivVec Φ₀ U x₀) := by
  have hPhi₀_diff := hΦ₀.differentiableAt (by norm_num)
  have hφΦ₀_diff : DifferentiableAt ℝ (fun y ↦ φ (Φ₀ y)) x₀ :=
    (hPhi₀_diff.add (DifferentiableAt.fun_sum fun B _ ↦
      (hU B).smul (diffAt_covariantBasis hΦ₀ B))).congr_of_eventuallyEq hdisp
  ext a A
  have hderiv_comp : ∀ K : Fin D, partialDeriv A (fun y ↦ (φ (Φ₀ y)) K) x₀ =
      ∑ B : Fin D, (1 + covariantDerivVec Φ₀ U x₀) B A * jacobianMatrix Φ₀ x₀ K B := fun K ↦ by
    have hevK : (fun y ↦ (φ (Φ₀ y)) K) =ᶠ[nhds x₀]
        fun y ↦ Φ₀ y K + ∑ B : Fin D, U B y * covariantBasis Φ₀ y B K := hdisp.mono fun y hy ↦ by
      dsimp only; rw [hy]; simp [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
    have hsum_diff : DifferentiableAt ℝ (fun y ↦ ∑ B, U B y * covariantBasis Φ₀ y B K) x₀ :=
      DifferentiableAt.fun_sum fun B _ ↦ by
        simp_rw [covariantBasis_apply]
        exact (hU B).fun_mul (differentiableAt_jacobianMatrix_entry hΦ₀ K B)
    have hPhi₀_K : DifferentiableAt ℝ (fun y ↦ Φ₀ y K) x₀ :=
      (EuclideanSpace.proj K : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ).differentiableAt.comp
        x₀ hPhi₀_diff
    have hJ_single : partialDeriv A (fun y ↦ Φ₀ y K) x₀ =
        ∑ B : Fin D, (1 : Matrix (Fin D) (Fin D) ℝ) B A * jacobianMatrix Φ₀ x₀ K B := by
      rw [Finset.sum_eq_single A] <;> simp +contextual
    rw [partialDeriv_congr_eventuallyEq hevK A, partialDeriv_add hPhi₀_K hsum_diff A,
      partialDeriv_vector_expansion hΦ₀ hJ₀ hU A K, hJ_single, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun B _ ↦ by rw [covariantBasis_apply, Matrix.add_apply]; ring
  have hΨa : DifferentiableAt ℝ (fun z ↦ Ψₜ z a) (φ (Φ₀ x₀)) :=
    (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ).differentiableAt.comp
      (φ (Φ₀ x₀)) (hpt ▸ hΨₜ)
  rw [curvilinearDefGrad_apply, partialDeriv_comp (x := x₀) hΨa hφΦ₀_diff A]
  rw [show ∑ K, partialDeriv K (fun z ↦ Ψₜ z a) (φ (Φ₀ x₀)) *
      partialDeriv A (fun y ↦ φ (Φ₀ y) K) x₀ = ∑ K, (jacobianMatrix Φₜ xₜ)⁻¹ a K *
      ∑ B, (1 + covariantDerivVec Φ₀ U x₀) B A * jacobianMatrix Φ₀ x₀ K B from
    Finset.sum_congr rfl fun K _ ↦ by
      rw [← hpt, ← jacobianMatrix_apply, jacobianMatrix_inv_eq hΨₜ hΦₜ hΨΦₜ, hderiv_comp K]]
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [shifterMatrix_def, Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun K _ ↦ by ring

/-- Curvilinear deformation gradient of the inverse motion from spatial displacement `u`. -/
theorem curvilinearDefGrad_from_spatial_displacement
    {Φ₀ Ψ₀ Φₜ φInv : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {u : Fin D → EuclideanSpace ℝ (Fin D) → ℝ} {x₀ xₜ : EuclideanSpace ℝ (Fin D)}
    (hΦₜ : ContDiffAt ℝ 2 Φₜ xₜ) (hJₜ : IsUnit (jacobianMatrix Φₜ xₜ).det)
    (hu : ∀ a, DifferentiableAt ℝ (u a) xₜ)
    (hdisp : ∀ᶠ y in nhds xₜ, φInv (Φₜ y) = Φₜ y - ∑ a : Fin D, u a y • covariantBasis Φₜ y a)
    (hΨ₀ : DifferentiableAt ℝ Ψ₀ (Φ₀ x₀)) (hΦ₀ : DifferentiableAt ℝ Φ₀ x₀)
    (hΨΦ₀ : ∀ᶠ z in nhds x₀, Ψ₀ (Φ₀ z) = z) (hpt : Φ₀ x₀ = φInv (Φₜ xₜ)) :
    curvilinearDefGrad Ψ₀ Φₜ φInv xₜ =
      shifterMatrix Φ₀ Φₜ x₀ xₜ * (1 - covariantDerivVec Φₜ u xₜ) := by
  have hdisp' : ∀ᶠ y in nhds xₜ,
      φInv (Φₜ y) = Φₜ y + ∑ a : Fin D, (-u a) y • covariantBasis Φₜ y a :=
    hdisp.mono fun y hy ↦ by
      rw [hy, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      exact congrArg (Φₜ y + ·) (Finset.sum_congr rfl fun a _ ↦ (neg_smul (u a y) _).symm)
  have hmat := curvilinearDefGrad_from_material_displacement hΦₜ hJₜ (fun a ↦ (hu a).neg) hdisp'
    hΨ₀ hΦ₀ hΨΦ₀ hpt
  have hneg : covariantDerivVec Φₜ (fun a ↦ -u a) xₜ = -covariantDerivVec Φₜ u xₜ := by
    ext a b; rw [covariantDerivVec_apply, Matrix.neg_apply, covariantDerivVec_apply,
      show (-u a : EuclideanSpace ℝ (Fin D) → ℝ) = fun y ↦ -u a y from rfl,
      partialDeriv_neg b (u a) xₜ]
    dsimp only [Pi.neg_apply]; simp_rw [mul_neg, Finset.sum_neg_distrib]; ring
  rwa [hneg, ← sub_eq_add_neg] at hmat

/-- Inverse deformation gradient from spatial displacement
(`eq:deformation_gradient_components_spatial_displ`): `X⁻¹ = S_{0 ← t} * (1 - grad u)`. -/
theorem inv_curvilinearDefGrad_from_spatial_displacement
    {Φ₀ Ψ₀ Φₜ Ψₜ φ φInv : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {u : Fin D → EuclideanSpace ℝ (Fin D) → ℝ} {x₀ xₜ : EuclideanSpace ℝ (Fin D)}
    (hΦₜ : ContDiffAt ℝ 2 Φₜ xₜ) (hJₜ : IsUnit (jacobianMatrix Φₜ xₜ).det)
    (hu : ∀ a, DifferentiableAt ℝ (u a) xₜ)
    (hdisp : ∀ᶠ y in nhds xₜ, φInv (Φₜ y) = Φₜ y - ∑ a : Fin D, u a y • covariantBasis Φₜ y a)
    (hΨ₀ : DifferentiableAt ℝ Ψ₀ (Φ₀ x₀)) (hΦ₀ : DifferentiableAt ℝ Φ₀ x₀)
    (hΨΦ₀ : ∀ᶠ z in nhds x₀, Ψ₀ (Φ₀ z) = z) (hΨₜ : DifferentiableAt ℝ Ψₜ (φ (Φ₀ x₀)))
    (hΦΨₜ : ∀ᶠ z in nhds (φ (Φ₀ x₀)), Φₜ (Ψₜ z) = z) (hφ : DifferentiableAt ℝ φ (Φ₀ x₀))
    (hφinv : ∀ᶠ w in nhds (Φ₀ x₀), φInv (φ w) = w) (hxₜ : xₜ = Ψₜ (φ (Φ₀ x₀))) :
    (curvilinearDefGrad Ψₜ Φ₀ φ x₀)⁻¹ =
      shifterMatrix Φ₀ Φₜ x₀ xₜ * (1 - covariantDerivVec Φₜ u xₜ) := by
  have hφinv_pt : Φ₀ x₀ = φInv (Φₜ xₜ) := by
    rw [hxₜ, hΦΨₜ.self_of_nhds]; exact hφinv.self_of_nhds.symm
  have hinv_diff : DifferentiableAt ℝ (fun y ↦ φInv (Φₜ y)) xₜ :=
    ((hΦₜ.differentiableAt (by norm_num)).sub (DifferentiableAt.fun_sum fun a _ ↦
      (hu a).smul (diffAt_covariantBasis hΦₜ a))).congr_of_eventuallyEq hdisp
  have hbwd : DifferentiableAt ℝ (Ψ₀ ∘ φInv ∘ Φₜ) ((Ψₜ ∘ φ ∘ Φ₀) x₀) := by
    simpa only [Function.comp_apply, ← hxₜ] using (hφinv_pt ▸ hΨ₀).comp xₜ hinv_diff
  have hev_id : (Ψ₀ ∘ φInv ∘ Φₜ) ∘ (Ψₜ ∘ φ ∘ Φ₀) =ᶠ[nhds x₀] id := by
    have h1 : ∀ᶠ y in nhds x₀, Φₜ (Ψₜ (φ (Φ₀ y))) = φ (Φ₀ y) :=
      (hφ.continuousAt.comp (x := x₀) hΦ₀.continuousAt).eventually hΦΨₜ
    filter_upwards [h1, hΦ₀.continuousAt.eventually hφinv, hΨΦ₀] with y hy1 hy2 hy3
    simp only [Function.comp_apply, id_eq, hy1, hy2, hy3]
  have hcomp_mul : curvilinearDefGrad Ψ₀ Φₜ φInv xₜ * curvilinearDefGrad Ψₜ Φ₀ φ x₀ = 1 := by
    rw [curvilinearDefGrad_def, curvilinearDefGrad_def, hxₜ]
    change jacobianMatrix (Ψ₀ ∘ φInv ∘ Φₜ) ((Ψₜ ∘ φ ∘ Φ₀) x₀) *
      jacobianMatrix (Ψₜ ∘ φ ∘ Φ₀) x₀ = 1
    rw [← jacobianMatrix_comp (x := x₀) hbwd (hΨₜ.comp x₀ (hφ.comp x₀ hΦ₀)),
      jacobianMatrix_congr_eventuallyEq hev_id, jacobianMatrix_id]
  rw [inv_eq_left_inv hcomp_mul]
  exact curvilinearDefGrad_from_spatial_displacement hΦₜ hJₜ hu hdisp hΨ₀ hΦ₀ hΨΦ₀ hφinv_pt

/-- Incremental multiplicative chain rule (`eq:deformation_gradient_incrementally_computed`). -/
theorem curvilinearDefGrad_incremental_chain
    {Ψₜ Φₙ Ψₙ Φ₀ φ₁ φ₂ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {x₀ xₙ : EuclideanSpace ℝ (Fin D)} (hΦₙΨₙ : ∀ᶠ z in nhds (φ₁ (Φ₀ x₀)), Φₙ (Ψₙ z) = z)
    (hxₙ : xₙ = Ψₙ (φ₁ (Φ₀ x₀))) (h₁ : DifferentiableAt ℝ (Ψₙ ∘ φ₁ ∘ Φ₀) x₀)
    (h₂ : DifferentiableAt ℝ (Ψₜ ∘ φ₂ ∘ Φₙ) xₙ) (hφ₁ : ContinuousAt φ₁ (Φ₀ x₀))
    (hΦ₀ : ContinuousAt Φ₀ x₀) :
    curvilinearDefGrad Ψₜ Φ₀ (φ₂ ∘ φ₁) x₀ =
      curvilinearDefGrad Ψₜ Φₙ φ₂ xₙ * curvilinearDefGrad Ψₙ Φ₀ φ₁ x₀ := by
  have hev : (Ψₜ ∘ (φ₂ ∘ φ₁) ∘ Φ₀) =ᶠ[nhds x₀] (Ψₜ ∘ φ₂ ∘ Φₙ) ∘ (Ψₙ ∘ φ₁ ∘ Φ₀) :=
    ((ContinuousAt.comp (x := x₀) hφ₁ hΦ₀).eventually hΦₙΨₙ).mono fun y hy ↦ by
      simp only [Function.comp_apply] at hy ⊢; rw [hy]
  have h₂' : DifferentiableAt ℝ (Ψₜ ∘ φ₂ ∘ Φₙ) ((Ψₙ ∘ φ₁ ∘ Φ₀) x₀) := by
    simpa only [Function.comp_apply, ← hxₙ] using h₂
  rw [curvilinearDefGrad_def, jacobianMatrix_congr_eventuallyEq hev, curvilinearDefGrad_def,
    curvilinearDefGrad_def, hxₙ]
  exact jacobianMatrix_comp (x := x₀) h₂' h₁

/-- Incremental deformation gradient from incremental material displacement
(`eq:increment_deformation_gradient_components_explicit`). -/
theorem curvilinearDefGrad_incremental_from_displacement
    {Φₜ Ψₜ Φₙ φ₂ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {Uinc : Fin D → EuclideanSpace ℝ (Fin D) → ℝ} {xₙ xₜ : EuclideanSpace ℝ (Fin D)}
    (hΦₙ : ContDiffAt ℝ 2 Φₙ xₙ) (hJₙ : IsUnit (jacobianMatrix Φₙ xₙ).det)
    (hU : ∀ B, DifferentiableAt ℝ (Uinc B) xₙ)
    (hdisp : ∀ᶠ y in nhds xₙ, φ₂ (Φₙ y) = Φₙ y + ∑ B : Fin D, Uinc B y • covariantBasis Φₙ y B)
    (hΨₜ : DifferentiableAt ℝ Ψₜ (Φₜ xₜ)) (hΦₜ : DifferentiableAt ℝ Φₜ xₜ)
    (hΨΦₜ : ∀ᶠ z in nhds xₜ, Ψₜ (Φₜ z) = z) (hpt : Φₜ xₜ = φ₂ (Φₙ xₙ)) :
    curvilinearDefGrad Ψₜ Φₙ φ₂ xₙ =
      shifterMatrix Φₜ Φₙ xₜ xₙ * (1 + covariantDerivVec Φₙ Uinc xₙ) :=
  curvilinearDefGrad_from_material_displacement hΦₙ hJₙ hU hdisp hΨₜ hΦₜ hΨΦₜ hpt

/-- Corrected inverse incremental deformation gradient (`eq:inv_incr_deformation_gradient`):
uses `{^{t_n}_t S}` rather than `{^0_{t_n} S}`. -/
theorem inv_curvilinearDefGrad_incremental_from_spatial_displacement
    {Φₙ Ψₙ Φₜ Ψₜ φ₂ φ₂Inv : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {uinc : Fin D → EuclideanSpace ℝ (Fin D) → ℝ} {xₙ xₜ : EuclideanSpace ℝ (Fin D)}
    (hΦₜ : ContDiffAt ℝ 2 Φₜ xₜ) (hJₜ : IsUnit (jacobianMatrix Φₜ xₜ).det)
    (hu : ∀ a, DifferentiableAt ℝ (uinc a) xₜ)
    (hdisp : ∀ᶠ y in nhds xₜ,
      φ₂Inv (Φₜ y) = Φₜ y - ∑ a : Fin D, uinc a y • covariantBasis Φₜ y a)
    (hΨₙ : DifferentiableAt ℝ Ψₙ (Φₙ xₙ)) (hΦₙ : DifferentiableAt ℝ Φₙ xₙ)
    (hΨΦₙ : ∀ᶠ z in nhds xₙ, Ψₙ (Φₙ z) = z) (hΨₜ : DifferentiableAt ℝ Ψₜ (φ₂ (Φₙ xₙ)))
    (hΦΨₜ : ∀ᶠ z in nhds (φ₂ (Φₙ xₙ)), Φₜ (Ψₜ z) = z) (hφ₂ : DifferentiableAt ℝ φ₂ (Φₙ xₙ))
    (hφinv : ∀ᶠ w in nhds (Φₙ xₙ), φ₂Inv (φ₂ w) = w) (hxₜ : xₜ = Ψₜ (φ₂ (Φₙ xₙ))) :
    (curvilinearDefGrad Ψₜ Φₙ φ₂ xₙ)⁻¹ =
      shifterMatrix Φₙ Φₜ xₙ xₜ * (1 - covariantDerivVec Φₜ uinc xₜ) :=
  inv_curvilinearDefGrad_from_spatial_displacement hΦₜ hJₜ hu hdisp hΨₙ hΦₙ hΨΦₙ hΨₜ hΦΨₜ hφ₂
    hφinv hxₜ

/-- Counterexample confirming the erratum in lines 936–938 in cylindrical coordinates. -/
theorem material_displacement_formula_erratum_counterexample :
    let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let xₜ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, Real.pi, 0]
    let Utrue : Fin 3 → ℝ := ![-2, 0, 0]
    cylindricalToCartesian xₜ - cylindricalToCartesian x₀ =
        ∑ B : Fin 3, Utrue B • covariantBasis cylindricalToCartesian x₀ B ∧
      ((shifterMatrix cylindricalToCartesian cylindricalToCartesian x₀ xₜ).mulVec xₜ - x₀) 1 ≠
        Utrue 1 := by
  intro x₀ xₜ Utrue
  have hJ : ∀ x : EuclideanSpace ℝ (Fin 3), jacobianMatrix cylindricalToCartesian x =
      Matrix.of ![![Real.cos (x 1), -x 0 * Real.sin (x 1), 0],
        ![Real.sin (x 1), x 0 * Real.cos (x 1), 0], ![0, 0, 1]] := fun x ↦ by
    have d0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) x :=
      (EuclideanSpace.proj (0 : Fin 3) : _ →L[ℝ] ℝ).differentiableAt
    have d1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1) x :=
      (EuclideanSpace.proj (1 : Fin 3) : _ →L[ℝ] ℝ).differentiableAt
    have h0 : ∀ j, partialDeriv j (fun y ↦ cylindricalToCartesian y 0) x =
        ![Real.cos (x 1), -x 0 * Real.sin (x 1), 0] j := fun j ↦ by
      rw [show (fun y ↦ cylindricalToCartesian y 0) = fun y ↦ y 0 * Real.cos (y 1) from
          funext cylindricalToCartesian_zero, partialDeriv_mul d0 d1.cos, partialDeriv_coord,
        partialDeriv_eq_fderiv, fderiv_cos d1]
      fin_cases j <;> simp [← partialDeriv_eq_fderiv, partialDeriv_coord]
    have h1 : ∀ j, partialDeriv j (fun y ↦ cylindricalToCartesian y 1) x =
        ![Real.sin (x 1), x 0 * Real.cos (x 1), 0] j := fun j ↦ by
      rw [show (fun y ↦ cylindricalToCartesian y 1) = fun y ↦ y 0 * Real.sin (y 1) from
          funext cylindricalToCartesian_one, partialDeriv_mul d0 d1.sin, partialDeriv_coord,
        partialDeriv_eq_fderiv, fderiv_sin d1]
      fin_cases j <;> simp [← partialDeriv_eq_fderiv, partialDeriv_coord]
    have h2 : ∀ j, partialDeriv j (fun y ↦ cylindricalToCartesian y 2) x = ![0, 0, 1] j :=
      fun j ↦ by
        rw [show (fun y ↦ cylindricalToCartesian y 2) = fun y ↦ y 2 from
          funext cylindricalToCartesian_two, partialDeriv_coord]
        fin_cases j <;> simp
    ext i j; rw [jacobianMatrix_apply]; fin_cases i
    · exact h0 j
    · exact h1 j
    · exact h2 j
  have hx₀ : x₀ 0 = 1 ∧ x₀ 1 = 0 ∧ x₀ 2 = 0 := ⟨rfl, rfl, rfl⟩
  have hxₜ : xₜ 0 = 1 ∧ xₜ 1 = Real.pi ∧ xₜ 2 = 0 := ⟨rfl, rfl, rfl⟩
  have hJ0 : jacobianMatrix cylindricalToCartesian x₀ = 1 := by
    rw [hJ x₀]; ext i j; fin_cases i <;> fin_cases j <;> simp [hx₀.1, hx₀.2.1]
  have hJt : jacobianMatrix cylindricalToCartesian xₜ = diagonal ![-1, -1, 1] := by
    rw [hJ xₜ]; ext i j; fin_cases i <;> fin_cases j <;> simp [hxₜ.1, hxₜ.2.1]
  have hvec : cylindricalToCartesian xₜ - cylindricalToCartesian x₀ =
      ∑ B : Fin 3, Utrue B • covariantBasis cylindricalToCartesian x₀ B := by
    ext i; rw [Fin.sum_univ_three]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, covariantBasis_apply,
      hJ0, Utrue]
    (fin_cases i <;> simp [cylindricalToCartesian_zero, cylindricalToCartesian_one,
      cylindricalToCartesian_two, hx₀.1, hx₀.2.1, hx₀.2.2, hxₜ.1, hxₜ.2.1, hxₜ.2.2,
      Matrix.one_apply, Fin.ext_iff]); norm_num
  refine ⟨hvec, ?_⟩; rw [shifterMatrix_def, hJ0, inv_one, Matrix.one_mul, hJt]; intro hfalse
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, x₀, xₜ, Utrue, Real.pi_ne_zero] at hfalse

/-- Counterexample for line 1011 (`eq:inv_incr_deformation_gradient`): `{^0_{t_n} S}` vs
`{^{t_n}_t S}`. -/
theorem inv_incr_defGrad_shifter_erratum_counterexample :
    let Φ₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let Φₙ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (2 : ℝ) • x
    let Φₜ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (3 : ℝ) • x
    let Ψₜ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (3 : ℝ)⁻¹ • x
    (curvilinearDefGrad Ψₜ Φₙ id 0)⁻¹ = shifterMatrix Φₙ Φₜ 0 0 * 1 ∧
      shifterMatrix Φ₀ Φₙ 0 0 * 1 ≠ (curvilinearDefGrad Ψₜ Φₙ id 0)⁻¹ := by
  intro Φ₀ Φₙ Φₜ Ψₜ
  have hinv : ∀ c : ℝ, c ≠ 0 → (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = c⁻¹ • 1 := fun c hc ↦
    inv_eq_right_inv (by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc,
      Matrix.one_mul, one_smul])
  have hX : curvilinearDefGrad Ψₜ Φₙ id 0 = ((2 : ℝ) / 3) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [curvilinearDefGrad_def, show (Ψₜ ∘ id ∘ Φₙ) = fun y ↦ ((2 : ℝ) / 3) • y from
      funext fun y ↦ by simp [Φₙ, Ψₜ, smul_smul]; norm_num, jacobianMatrix_smul_id]
  have hX_inv := hX ▸ hinv (2 / 3) (by norm_num)
  have hS_corr : shifterMatrix Φₙ Φₜ 0 0 = ((3 : ℝ) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [shifterMatrix_def, jacobianMatrix_smul_id, jacobianMatrix_smul_id, hinv 2 (by norm_num),
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]; norm_num
  have hS_paper : shifterMatrix Φ₀ Φₙ 0 0 = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [shifterMatrix_def, jacobianMatrix_id, inv_one, Matrix.one_mul, jacobianMatrix_smul_id]
  refine ⟨by rw [hX_inv, hS_corr, Matrix.mul_one]; norm_num, ?_⟩
  rw [hX_inv, hS_paper, Matrix.mul_one]
  intro heq; have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq; norm_num at h00

end CovariantCalculusAndDisplacements

end Papers.arxiv_2603_08220
