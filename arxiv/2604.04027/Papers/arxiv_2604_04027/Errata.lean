module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kun Cao, Lihua Xie, "Element-based
   Formation Control: a Unified Perspective from Continuum Mechanics", arXiv:2604.04027 (v1),
   https://arxiv.org/abs/2604.04027v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ContinuumStrain
public import Papers.arxiv_2604_04027.Calculus
public import Papers.arxiv_2604_04027.Defs
public import Papers.arxiv_2604_04027.EquilibriaAndInvariance
public import Papers.arxiv_2604_04027.GlobalConvergence
public import Papers.arxiv_2604_04027.RigidityAndConnections

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Source Discrepancy Counterexamples (`arXiv:2604.04027v1`)

Concrete real-carrier counterexamples on canonical matrix, Euclidean, and simplicial-formation
carriers witnessing the mathematical discrepancies documented in
`README.md#formalization-notes`, proved under standard Lean axioms.

## Main declarations

- **Reflection SVD, non-uniqueness, non-differentiability, and non-covariance**: `errataReflMat2`,
  `errata_not_exists_specialOrthogonal_svd_reflMat2`,
  `errata_svd_mul_transpose_not_mem_specialOrthogonalGroup`,
  `errata_psiTR_reflMat2_nonunique_minimizers`, `errata_psiTR_diagonal_perturbation`,
  `errata_not_differentiableAt_psiTR_reflMat2`,
  `errata_not_exists_specialOrthogonal_covariant_proj_at_zero`,
  `errata_exists_specialOrthogonal_stressTR_zero_not_covariant`,
  `errata_localAgentControl_stressTR_not_covariant`, `errataDegMat3`, `errataRotFlip3`,
  `errata_stressTRS_degMat3_not_covariant`, `errataTwoTetFormation`, `errataTwoTetRef`,
  `errata_localAgentControl_stressTRS_not_covariant`.
- **Single-point collapse equilibrium for similarity distortion**:
  `errata_lemma1_psiTRS_collapse_counterexample`.
- **Non-orthogonal edge cosine variation under pure deviatoric strain**: `errataAngleTriRef`,
  `errataEdgeU`, `errataEdgeV`, `errataShearMat`, `errata_affineIndependent_angleTriRef`,
  `errata_rightCauchyGreen_shearMat_decomp`, `errataExactCosErr`, `errataPaperCosApprox`,
  `errata_hasDerivAt_exactCosErr_zero`, `errata_hasDerivAt_paperCosApprox_zero`,
  `errata_one_div_sqrt_two_ne_sqrt_two`, `errata_prop4_angle_cosine_not_isLittleO`.
- **Unbounded scale divergence (`psiTRS → 0` with `deviatoricCauchyGreen ↛ 0`)**:
  `errataUnboundedMat`, `errataUnboundedCfg`, `errata_psiTRS_unboundedMat_tendsto_zero`,
  `errata_deviatoricCauchyGreen_unboundedMat_not_tendsto_zero`,
  `errata_psiTRS_tendsto_zero_deviatoricCauchyGreen_not_tendsto`.

## Source correspondence

- `main.tex` (`arXiv:2604.04027v1`), Section III-B2, Lemma 3, Appendix A-2, and Appendix B:
  orientation-reversing and singular matrices for `SO(d)` SVD projection,
  non-uniqueness, non-differentiability of `psiTR`, and failure of `SO(d)` covariance at `0`
  (`d = 2`, `stressTR`) and rank-1 `diag(1, 0, 0)` (`d = 3`, `stressTRS`).
- Section IV-A, Lemma 1: collapsed zero-energy configurations for `psiTRS`
  lying outside `manifoldTRS`.
- Section IV-C, Proposition 4(1) (`\label{prop:angle}`, eq. (15)): omitted diagonal-strain self-dot
  term in the deformed edge-cosine first variation for non-orthogonal reference edges.
- Section IV-C (`main.tex:608-609`): unbounded `psiTRS → 0` sequence with diverging
  `deviatoricCauchyGreen`.

## Formalization Notes

All declarations in this module are formal counterexamples to the source discrepancies documented
in `README.md#formalization-notes`.
-/

public section
noncomputable section

namespace Papers.arxiv_2604_04027

open Matrix Filter
open scoped Matrix.Norms.Frobenius InnerProductSpace Topology Asymptotics

/-! ### 1. Orientation-Reversing and Singular Counterexamples for `SO(2)` Projection -/

section ReflectionAndZeroCounterexamples

private lemma frobenius_norm_sq_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖M‖ ^ 2 = M 0 0 ^ 2 + M 1 0 ^ 2 + M 0 1 ^ 2 + M 1 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_two]
  ring

private lemma neg_one_mem_specialOrthogonal_fin_two :
    (-1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ specialOrthogonalGroup (Fin 2) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  exact ⟨by simp, by norm_num [Matrix.det_fin_two]⟩

private lemma specialOrthogonal_fin_two_diag_eq_and_abs_le
    {R : Matrix (Fin 2) (Fin 2) ℝ} (hR : R ∈ specialOrthogonalGroup (Fin 2) ℝ) :
    R 0 0 = R 1 1 ∧ |R 0 0| ≤ 1 := by
  obtain ⟨hR_orth, hR_det⟩ := mem_specialOrthogonalGroup_iff.mp hR
  have hRtR := (mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hR_orth
  have h00 : R 0 0 * R 0 0 + R 1 0 * R 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hRtR 0) 0
  have h11 : R 0 1 * R 0 1 + R 1 1 * R 1 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hRtR 1) 1
  have hdet : R 0 0 * R 1 1 - R 0 1 * R 1 0 = 1 := by simpa [Matrix.det_fin_two] using hR_det
  have hsq : (R 0 0 - R 1 1) ^ 2 = 0 :=
    le_antisymm (by nlinarith [sq_nonneg (R 0 1 + R 1 0)]) (sq_nonneg _)
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hsq),
    Matrix.abs_apply_le_one_of_mem_orthogonalGroup hR_orth 0 0⟩

/-- Planar invertible reflection matrix `diag(1, -1)` with negative determinant. -/
def errataReflMat2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (-1 : ℝ)]

theorem errataReflMat2_def : errataReflMat2 = Matrix.diagonal ![1, (-1 : ℝ)] := by rfl

@[simp, grind =]
theorem errataReflMat2_apply (i j : Fin 2) :
    errataReflMat2 i j = Matrix.diagonal ![1, (-1 : ℝ)] i j := by rfl

/-- The planar reflection `errataReflMat2` has determinant `-1`. -/
theorem errata_det_reflMat2 : errataReflMat2.det = -1 := by
  rw [errataReflMat2_def, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num

/-- No factorization `errataReflMat2 = U * diag(σ) * Vᵀ` exists with `U, V ∈ SO(2)` and `σ ≥ 0`. -/
theorem errata_not_exists_specialOrthogonal_svd_reflMat2 :
    ¬ ∃ U ∈ specialOrthogonalGroup (Fin 2) ℝ, ∃ V ∈ specialOrthogonalGroup (Fin 2) ℝ,
      ∃ σ : Fin 2 → ℝ, (∀ i, 0 ≤ σ i) ∧ errataReflMat2 = U * Matrix.diagonal σ * Vᵀ := by
  rintro ⟨U, hU, V, hV, σ, hσ, hF⟩
  have hdet := congrArg Matrix.det hF
  rw [errata_det_reflMat2, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_transpose, (mem_specialOrthogonalGroup_iff.mp hU).2,
    (mem_specialOrthogonalGroup_iff.mp hV).2, Fin.prod_univ_two] at hdet
  linarith [mul_nonneg (hσ 0) (hσ 1)]

/-- For any orthogonal SVD factorization `errataReflMat2 = U * diag(σ) * Vᵀ` with `σ ≥ 0`, the
uncorrected factor `U * Vᵀ` is an improper orthogonal matrix with determinant `-1` and therefore
lies outside `SO(2)`. -/
theorem errata_svd_mul_transpose_not_mem_specialOrthogonalGroup
    {U V : Matrix (Fin 2) (Fin 2) ℝ} (hU : U ∈ orthogonalGroup (Fin 2) ℝ)
    (hV : V ∈ orthogonalGroup (Fin 2) ℝ) {σ : Fin 2 → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (hF : errataReflMat2 = U * Matrix.diagonal σ * Vᵀ) :
    U * Vᵀ ∈ orthogonalGroup (Fin 2) ℝ ∧ (U * Vᵀ).det = -1 ∧
      U * Vᵀ ∉ specialOrthogonalGroup (Fin 2) ℝ := by
  have hUV_orth : U * Vᵀ ∈ orthogonalGroup (Fin 2) ℝ := by
    rw [mem_orthogonalGroup_iff']
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Uᵀ, (mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hU, Matrix.one_mul,
      (mem_orthogonalGroup_iff (Fin 2) ℝ).mp hV]
  have hdet_eq : (U * Vᵀ).det * (σ 0 * σ 1) = -1 := by
    have hdet := congrArg Matrix.det hF
    rw [errata_det_reflMat2, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      Fin.prod_univ_two] at hdet
    rw [Matrix.det_mul]; linarith
  have hUV_det : (U * Vᵀ).det = -1 := by
    rw [← Matrix.kabschSign_eq_det_mul_transpose hU hV] at hdet_eq ⊢
    rcases Matrix.kabschSign_eq_one_or_neg_one U V with h1 | hm1
    · rw [h1] at hdet_eq; linarith [mul_nonneg (hσ 0) (hσ 1)]
    · exact hm1
  exact ⟨hUV_orth, hUV_det, fun hSO ↦ by linarith [(mem_specialOrthogonalGroup_iff.mp hSO).2]⟩

/-- Exact formula for `psiTR` along the diagonal line `t ↦ diag(1 + t, -1)`. -/
theorem errata_psiTR_diagonal_perturbation (t : ℝ) :
    psiTR (Matrix.diagonal ![1 + t, (-1 : ℝ)]) = 4 + 2 * t + t ^ 2 - 2 * |t| := by
  set Ft : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 + t, (-1 : ℝ)]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hFt_sq : ‖Ft‖ ^ 2 = 2 + 2 * t + t ^ 2 := by
    rw [frobenius_norm_sq_fin_two]
    simp only [Ft, Matrix.diagonal_apply, Fin.isValue, h01, h01.symm, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  have hdist {R : Matrix (Fin 2) (Fin 2) ℝ} (hR : R ∈ specialOrthogonalGroup (Fin 2) ℝ) :
      ‖Ft - R‖ ^ 2 = 4 + 2 * t + t ^ 2 - 2 * t * R 0 0 := by
    have hexp := frobenius_sub_smul_sq_of_mem_orthogonalGroup (F := Ft)
      (mem_specialOrthogonalGroup_iff.mp hR).1 1
    simp only [one_smul, one_pow, mul_one, one_mul, Nat.cast_ofNat] at hexp
    have htr : (Rᵀ * Ft).trace = t * R 0 0 := by
      have hdiag := (specialOrthogonal_fin_two_diag_eq_and_abs_le hR).1
      simp only [Ft, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.diagonal_apply, Fin.sum_univ_two, Fin.isValue, h01, h01.symm, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero,
        zero_add]; linarith
    rw [hexp, hFt_sq, htr]; ring
  refine le_antisymm ?_ ?_
  · rcases le_total 0 t with ht | ht
    · have hle := (isLeast_psiTR Ft).2 ⟨1, OneMemClass.one_mem _, rfl⟩
      dsimp only at hle; rw [hdist (OneMemClass.one_mem _), Matrix.one_apply_eq] at hle
      rw [abs_of_nonneg ht]; linarith
    · have hle := (isLeast_psiTR Ft).2 ⟨-1, neg_one_mem_specialOrthogonal_fin_two, rfl⟩
      dsimp only at hle
      rw [hdist neg_one_mem_specialOrthogonal_fin_two, Matrix.neg_apply,
        Matrix.one_apply_eq] at hle
      rw [abs_of_nonpos ht]; linarith
  · obtain ⟨R, hR, hR_eq⟩ := (isLeast_psiTR Ft).1
    dsimp only at hR_eq; rw [← hR_eq, hdist hR]
    have habs : t * R 0 0 ≤ |t| :=
      (le_abs_self _).trans <| (abs_mul t (R 0 0)).trans_le <|
        (mul_le_mul_of_nonneg_left (specialOrthogonal_fin_two_diag_eq_and_abs_le hR).2
          (abs_nonneg t)).trans_eq (mul_one _)
    linarith

/-- Both `1` and `-1` in `SO(2)` attain the minimum squared Frobenius distance `psiTR = 4` to
`errataReflMat2`. -/
theorem errata_psiTR_reflMat2_nonunique_minimizers :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ specialOrthogonalGroup (Fin 2) ℝ ∧
      (-1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ specialOrthogonalGroup (Fin 2) ℝ ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ -1 ∧
      ‖errataReflMat2 - 1‖ ^ 2 = psiTR errataReflMat2 ∧
      ‖errataReflMat2 - (-1)‖ ^ 2 = psiTR errataReflMat2 ∧
      psiTR errataReflMat2 = 4 := by
  have hpsi : psiTR errataReflMat2 = 4 := by
    simpa [errataReflMat2_def] using errata_psiTR_diagonal_perturbation 0
  have hne : (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ -1 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; norm_num at h00
  have hd1 : ‖errataReflMat2 - 1‖ ^ 2 = 4 := by
    rw [frobenius_norm_sq_fin_two]; norm_num [errataReflMat2_apply, Matrix.diagonal_apply]
  have hdm1 : ‖errataReflMat2 - (-1)‖ ^ 2 = 4 := by
    rw [frobenius_norm_sq_fin_two]; norm_num [errataReflMat2_apply, Matrix.diagonal_apply]
  exact ⟨OneMemClass.one_mem _, neg_one_mem_specialOrthogonal_fin_two, hne,
    hd1.trans hpsi.symm, hdm1.trans hpsi.symm, hpsi⟩

/-- The rotation-invariant distortion energy `psiTR` is not differentiable at `errataReflMat2`. -/
theorem errata_not_differentiableAt_psiTR_reflMat2 :
    ¬ DifferentiableAt ℝ psiTR errataReflMat2 := by
  intro hdiff
  let γ : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun t ↦ errataReflMat2 + t • Matrix.single 0 0 (1 : ℝ)
  have hγ_eq (t : ℝ) : γ t = Matrix.diagonal ![1 + t, (-1 : ℝ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [γ, errataReflMat2_apply, Matrix.single]
  have hγ_diff : DifferentiableAt ℝ γ 0 := by dsimp [γ]; fun_prop
  have hγ0 : γ 0 = errataReflMat2 := by simp [γ]
  have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ psiTR (γ t)) 0 := by
    rw [← hγ0] at hdiff; exact hdiff.comp 0 hγ_diff
  have hpoly : DifferentiableAt ℝ (fun t : ℝ ↦ 4 + 2 * t + t ^ 2) 0 := by fun_prop
  have habs : DifferentiableAt ℝ (fun t : ℝ ↦ |t|) 0 := by
    refine ((hpoly.fun_sub hcomp).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [hγ_eq t, errata_psiTR_diagonal_perturbation t]; ring
  set a := deriv (fun t : ℝ ↦ |t|) 0
  have hd : HasDerivAt (fun t : ℝ ↦ |t|) a 0 := habs.hasDerivAt
  have hpos : HasDerivWithinAt (fun t : ℝ ↦ |t|) 1 (Set.Ioi 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ abs_of_pos ht) abs_zero
  have hneg : HasDerivWithinAt (fun t : ℝ ↦ |t|) (-1) (Set.Iio 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).neg.hasDerivWithinAt.congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun t (ht : t < 0) ↦ abs_of_neg ht) (by simp)
  have ha1 : a = 1 := by
    simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
      ((uniqueDiffWithinAt_Ioi (0 : ℝ)).eq hd.hasDerivWithinAt hpos)
  have ham1 : a = -1 := by
    simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
      ((uniqueDiffWithinAt_Iio (0 : ℝ)).eq hd.hasDerivWithinAt hneg)
  linarith

/-- No `SO(2)`-valued projection map can be left-covariant under `SO(2)` at the zero matrix. -/
theorem errata_not_exists_specialOrthogonal_covariant_proj_at_zero :
    ¬ ∃ P : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ M, P M ∈ specialOrthogonalGroup (Fin 2) ℝ) ∧
        ∀ Q ∈ specialOrthogonalGroup (Fin 2) ℝ, P (Q * 0) = Q * P 0 := by
  rintro ⟨P, hPM, hcov⟩
  have h0 := hcov (-1) neg_one_mem_specialOrthogonal_fin_two
  simp only [Matrix.mul_zero, Matrix.neg_mul, Matrix.one_mul] at h0
  have hP0 : P 0 = 0 := by
    ext i j; rw [Matrix.zero_apply]
    have hij := congrFun (congrFun h0 i) j; simp only [Matrix.neg_apply] at hij; linarith
  have hdet : (P 0).det = 1 := (mem_specialOrthogonalGroup_iff.mp (hPM 0)).2
  rw [hP0, Matrix.det_zero] at hdet; norm_num at hdet

/-- The rotation-invariant stress tensor `stressTR` fails `SO(2)` left-covariance at `0`. -/
theorem errata_exists_specialOrthogonal_stressTR_zero_not_covariant :
    ∃ Q ∈ specialOrthogonalGroup (Fin 2) ℝ,
      stressTR (Q * (0 : Matrix (Fin 2) (Fin 2) ℝ)) ≠ Q * stressTR 0 := by
  refine ⟨-1, neg_one_mem_specialOrthogonal_fin_two, fun h ↦ ?_⟩
  simp only [Matrix.mul_zero, Matrix.neg_mul, Matrix.one_mul] at h
  have hP0 : projTR (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
    ext i j; rw [Matrix.zero_apply]
    have hij := congrFun (congrFun h i) j
    simp only [stressTR_def, Matrix.smul_apply, Matrix.neg_apply, zero_sub, smul_eq_mul] at hij
    linarith
  have hdet : (projTR (0 : Matrix (Fin 2) (Fin 2) ℝ)).det = 1 :=
    (mem_specialOrthogonalGroup_iff.mp (projTR_mem_specialOrthogonalGroup 0)).2
  rw [hP0, Matrix.det_zero] at hdet; norm_num at hdet

/-- On the connected non-degenerate planar formation `(twoTriFormation, twoTriRef)` at the
collapsed configuration `0`, `localAgentControl` with `stressTR` fails local-frame `SO(2)`
covariance under `Q _ = -1` when the positive-determinant condition is omitted. -/
theorem errata_localAgentControl_stressTR_not_covariant :
    NonDegenerateReference twoTriFormation twoTriRef ∧
      DualGraphConnected twoTriFormation ∧
      ∃ Q : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ j : Fin 4, Q j ∈ specialOrthogonalGroup (Fin 2) ℝ) ∧
        ∃ i : Fin 4,
          localAgentControl twoTriFormation twoTriRef (volumeWeight twoTriFormation twoTriRef)
            stressTR i (localRelPos Q (0 : Config (Fin 4) 2).ofLp i) ≠
          (Q i).toEuclideanLin
            ((controlField twoTriFormation twoTriRef (volumeWeight twoTriFormation twoTriRef)
              stressTR (0 : Config (Fin 4) 2)).ofLp i) := by
  let Q : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ (-1 : Matrix (Fin 2) (Fin 2) ℝ)
  refine ⟨nonDegenerateReference_twoTri, dualGraphConnected_twoTri, Q,
    fun _ ↦ neg_one_mem_specialOrthogonal_fin_two, 0, fun heq ↦ ?_⟩
  let w := volumeWeight twoTriFormation twoTriRef
  have hw0 : 0 < w 0 := volumeWeight_pos nonDegenerateReference_twoTri 0
  have hF0 (e : Fin 2) :
      deformationGrad twoTriFormation twoTriRef (0 : Config (Fin 4) 2).ofLp e = 0 :=
    deformationGrad_affine nonDegenerateReference_twoTri (A := 0) (t := 0) (by simp)
  have hS0 : shapeMatrix twoTriFormation twoTriRef 0 = 1 := by
    ext r k; fin_cases r <;> fin_cases k <;> simp [shapeMatrix_apply]
  have helem1 : (elemForce twoTriFormation twoTriRef 1 (stressTR 0)).ofLp 0 = 0 := by
    ext r; simp [elemForce_apply, Fin.sum_univ_two]
  have hloc :
      localAgentControl twoTriFormation twoTriRef w stressTR 0
        (localRelPos Q (0 : Config (Fin 4) 2).ofLp 0) =
      (controlField twoTriFormation twoTriRef w stressTR (0 : Config (Fin 4) 2)).ofLp 0 := by
    rw [localAgentControl_def, controlField_def]
    have hsum :
        (-(∑ e : Fin 2, w e • elemForce twoTriFormation twoTriRef e
          (stressTR (deformationGrad twoTriFormation twoTriRef
            (0 : Config (Fin 4) 2).ofLp e)))).ofLp 0 =
        -∑ e : Fin 2, w e • (elemForce twoTriFormation twoTriRef e
          (stressTR (deformationGrad twoTriFormation twoTriRef
            (0 : Config (Fin 4) 2).ofLp e))).ofLp 0 := by
      ext r; simp
    rw [hsum]; congr 1; refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [localDeformationGrad_eq, hF0 e, Matrix.mul_zero]
  rw [hloc] at heq
  have hQ0 : (Q 0).toEuclideanLin
      ((controlField twoTriFormation twoTriRef w stressTR (0 : Config (Fin 4) 2)).ofLp 0) =
      -((controlField twoTriFormation twoTriRef w stressTR (0 : Config (Fin 4) 2)).ofLp 0) := by
    ext r; simp [Q]
  rw [hQ0] at heq
  have hzero : (controlField twoTriFormation twoTriRef w stressTR
      (0 : Config (Fin 4) 2)).ofLp 0 = 0 := by
    ext r; have hr := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp r) heq
    simp only [PiLp.neg_apply, PiLp.zero_apply] at hr ⊢; linarith
  have hctrl : (controlField twoTriFormation twoTriRef w stressTR
      (0 : Config (Fin 4) 2)).ofLp 0 =
      -w 0 • (elemForce twoTriFormation twoTriRef 0 (stressTR 0)).ofLp 0 := by
    have hF0' (e : Fin 2) : deformationGrad twoTriFormation twoTriRef 0 e = 0 := by
      simpa using hF0 e
    ext r; simp [controlField_def, Fin.sum_univ_two, hF0', helem1]
  rw [hctrl, neg_smul, neg_eq_zero, smul_eq_zero] at hzero
  have helem0 : (elemForce twoTriFormation twoTriRef 0 (stressTR 0)).ofLp 0 = 0 :=
    hzero.resolve_left hw0.ne'
  have hmul : (projTR (0 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec ![1, 1] = 0 := by
    ext r
    have hr := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp r) helem0
    simp only [elemForce_apply, hS0, inv_one, Matrix.transpose_one,
      twoTriFormation_verts, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, stressTR_def, zero_sub, smul_neg, Fin.sum_univ_two,
      PiLp.zero_apply, Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply] at hr ⊢
    norm_num at hr
    linarith
  have hdet_ne : (projTR (0 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0 := by
    rw [(mem_specialOrthogonalGroup_iff.mp (projTR_mem_specialOrthogonalGroup 0)).2]
    exact one_ne_zero
  have hv0 := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet_ne hmul) 0
  norm_num at hv0

/-- Rank-1 singular `3 × 3` deformation gradient `diag(1, 0, 0)`. -/
def errataDegMat3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(1 : ℝ), 0, 0]

theorem errataDegMat3_def : errataDegMat3 = Matrix.diagonal ![(1 : ℝ), 0, 0] := by rfl

@[simp, grind =]
theorem errataDegMat3_apply (i j : Fin 3) :
    errataDegMat3 i j = Matrix.diagonal ![(1 : ℝ), 0, 0] i j := by rfl

/-- Three-dimensional `180°` rotation `diag(1, -1, -1)` about the first coordinate axis. -/
def errataRotFlip3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(1 : ℝ), -1, -1]

theorem errataRotFlip3_def : errataRotFlip3 = Matrix.diagonal ![(1 : ℝ), -1, -1] := by rfl

@[simp, grind =]
theorem errataRotFlip3_apply (i j : Fin 3) :
    errataRotFlip3 i j = Matrix.diagonal ![(1 : ℝ), -1, -1] i j := by rfl

private lemma errataRotFlip3_mem_specialOrthogonalGroup :
    errataRotFlip3 ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · rw [errataRotFlip3_def, Matrix.det_diagonal, Fin.prod_univ_three]; norm_num

private lemma errataRotFlip3_mul_degMat3 : errataRotFlip3 * errataDegMat3 = errataDegMat3 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

private lemma one_le_projTR_degMat3_zero_zero :
    1 ≤ projTR errataDegMat3 0 0 := by
  have htr := trace_transpose_mul_le_projTR errataDegMat3
    (OneMemClass.one_mem (specialOrthogonalGroup (Fin 3) ℝ))
  have hlhs : ((1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * errataDegMat3).trace = 1 := by
    simp [Matrix.trace, Fin.sum_univ_three]
  have hrhs : ((projTR errataDegMat3)ᵀ * errataDegMat3).trace = projTR errataDegMat3 0 0 := by
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]
  linarith

private lemma scaleTRS_degMat3_pos : 0 < scaleTRS errataDegMat3 := by
  rw [scaleTRS_def]
  have htr : ((projTR errataDegMat3)ᵀ * errataDegMat3).trace = projTR errataDegMat3 0 0 := by
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]
  rw [htr]
  linarith [one_le_projTR_degMat3_zero_zero]

/-- In dimension `d = 3`, `stressTRS` fails left-`SO(3)` covariance at the rank-1 singular
matrix `errataDegMat3 = diag(1, 0, 0)` under `errataRotFlip3 = diag(1, -1, -1) ∈ SO(3)`. -/
theorem errata_stressTRS_degMat3_not_covariant :
    errataRotFlip3 ∈ specialOrthogonalGroup (Fin 3) ℝ ∧
      stressTRS (errataRotFlip3 * errataDegMat3) ≠ errataRotFlip3 * stressTRS errataDegMat3 := by
  refine ⟨errataRotFlip3_mem_specialOrthogonalGroup, fun hcov ↦ ?_⟩
  rw [errataRotFlip3_mul_degMat3] at hcov
  let R := projTR errataDegMat3
  have hR_orth := (mem_orthogonalGroup_iff (Fin 3) ℝ).mp (projTR_mem_orthogonalGroup errataDegMat3)
  have hscale_ne : scaleTRS errataDegMat3 ≠ 0 := scaleTRS_degMat3_pos.ne'
  have hR_eq : R = errataRotFlip3 * R := by
    ext i j
    have hij := congrFun (congrFun hcov i) j
    have hmul := congrFun (congrFun errataRotFlip3_mul_degMat3 i) j
    simp only [stressTRS_def, projTRS_def, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.mul_smul, Matrix.mul_sub, smul_eq_mul] at hij
    change 2 * (errataDegMat3 i j - scaleTRS errataDegMat3 * R i j) =
      2 * ((errataRotFlip3 * errataDegMat3) i j -
        scaleTRS errataDegMat3 * (errataRotFlip3 * R) i j) at hij
    rw [hmul] at hij
    have hs : scaleTRS errataDegMat3 * R i j =
        scaleTRS errataDegMat3 * (errataRotFlip3 * R) i j := by linarith
    exact mul_left_cancel₀ hscale_ne hs
  have hrow1 (j : Fin 3) : R 1 j = 0 := by
    have hj := congrFun (congrFun hR_eq 1) j
    have hrot : (errataRotFlip3 * R) 1 j = -R 1 j := by
      simp [Matrix.mul_apply, Fin.sum_univ_three]
    linarith
  have h11 : (R * Rᵀ) 1 1 = 1 := by
    simpa using congrFun (congrFun hR_orth 1) 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, hrow1, mul_zero,
    add_zero] at h11
  norm_num at h11

/-- Five-agent, two-tetrahedron 3D simplicial formation sharing face `{1, 2, 3}`. -/
def errataTwoTetFormation : SimplicialFormation (Fin 5) (Fin 2) 3 where
  verts := ![![0, 1, 2, 3], ![1, 2, 3, 4]]
  covers v := by
    fin_cases v
    · exact ⟨0, 0, rfl⟩
    · exact ⟨0, 1, rfl⟩
    · exact ⟨0, 2, rfl⟩
    · exact ⟨0, 3, rfl⟩
    · exact ⟨1, 3, rfl⟩

theorem errataTwoTetFormation_def :
    errataTwoTetFormation.verts = ![![(0 : Fin 5), 1, 2, 3], ![1, 2, 3, 4]] := by rfl

@[simp, grind =]
theorem errataTwoTetFormation_verts (e : Fin 2) (k : Fin 4) :
    errataTwoTetFormation.verts e k =
      (![![(0 : Fin 5), 1, 2, 3], ![1, 2, 3, 4]] : Fin 2 → Fin 4 → Fin 5) e k := by rfl

/-- Standard 3D reference configuration for `errataTwoTetFormation`. -/
def errataTwoTetRef : Fin 5 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0],
    WithLp.toLp 2 ![0, 0, 1], WithLp.toLp 2 ![1, 1, 1]]

theorem errataTwoTetRef_def :
    errataTwoTetRef =
      ![WithLp.toLp 2 ![(0 : ℝ), 0, 0], WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0],
        WithLp.toLp 2 ![0, 0, 1], WithLp.toLp 2 ![1, 1, 1]] := by rfl

@[simp, grind =]
theorem errataTwoTetRef_apply (i : Fin 5) (r : Fin 3) :
    (errataTwoTetRef i).ofLp r =
      (![![(0 : ℝ), 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1]] :
        Fin 5 → Fin 3 → ℝ) i r := by
  fin_cases i <;> rfl

private lemma errata_affineIndependent_of_det_shapeMatrix_ne_zero {V E : Type*} {d : ℕ}
    {F : SimplicialFormation V E d} {q : V → EuclideanSpace ℝ (Fin d)} {e : E}
    (hdet : (shapeMatrix F q e).det ≠ 0) :
    AffineIndependent ℝ (fun k : Fin (d + 1) ↦ q (F.verts e k)) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0, Fintype.linearIndependent_iff]
  intro c hc x; let v : Fin d → ℝ := fun k ↦ c ⟨k.succ, Fin.succ_ne_zero k⟩
  have hmul : (shapeMatrix F q e).mulVec v = 0 := by
    ext r
    have hr := congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u.ofLp r) hc
    simp only [PiLp.zero_apply] at hr
    have hsum : (∑ y : {k : Fin (d + 1) // k ≠ 0},
        c y * ((q (F.verts e y.1)).ofLp r - (q (F.verts e 0)).ofLp r)) = 0 := by
      simpa [Finset.sum_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] using hr
    let equiv : Fin d ≃ {k : Fin (d + 1) // k ≠ 0} :=
      { toFun := fun k ↦ ⟨k.succ, Fin.succ_ne_zero k⟩
        invFun := fun y ↦ y.1.pred y.2
        left_inv := fun k ↦ Fin.pred_succ k
        right_inv := fun y ↦ Subtype.ext (Fin.succ_pred y.1 y.2) }
    rw [← equiv.sum_comp] at hsum
    simpa [equiv, v, Matrix.mulVec, dotProduct, shapeMatrix_apply, mul_comm] using hsum
  have hv0 : v = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hmul
  rw [show x = ⟨(x.1.pred x.2).succ, Fin.succ_ne_zero _⟩ from
    Subtype.ext (Fin.succ_pred x.1 x.2).symm]
  exact congrFun hv0 (x.1.pred x.2)

private lemma nonDegenerateReference_errataTwoTet :
    NonDegenerateReference errataTwoTetFormation errataTwoTetRef := by
  rw [nonDegenerateReference_iff]; intro e
  apply errata_affineIndependent_of_det_shapeMatrix_ne_zero
  fin_cases e
  · norm_num [Matrix.det_fin_three, shapeMatrix_apply]
  · norm_num [Matrix.det_fin_three, shapeMatrix_apply]

private lemma dualGraphConnected_errataTwoTet :
    DualGraphConnected errataTwoTetFormation := by
  rw [dualGraphConnected_iff]
  have hadj : errataTwoTetFormation.dualGraph.Adj 0 1 := by
    rw [SimplicialFormation.dualGraph_adj_iff]
    refine ⟨by decide, ?_⟩
    have hsub : ({1, 2, 3} : Finset (Fin 5)) ⊆
        errataTwoTetFormation.vertexSet 0 ∩ errataTwoTetFormation.vertexSet 1 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_inter.mpr ⟨errataTwoTetFormation.mem_vertexSet_iff.mpr ⟨1, rfl⟩,
          errataTwoTetFormation.mem_vertexSet_iff.mpr ⟨0, rfl⟩⟩
      · exact Finset.mem_inter.mpr ⟨errataTwoTetFormation.mem_vertexSet_iff.mpr ⟨2, rfl⟩,
          errataTwoTetFormation.mem_vertexSet_iff.mpr ⟨1, rfl⟩⟩
      · exact Finset.mem_inter.mpr ⟨errataTwoTetFormation.mem_vertexSet_iff.mpr ⟨3, rfl⟩,
          errataTwoTetFormation.mem_vertexSet_iff.mpr ⟨2, rfl⟩⟩
    calc 3 = ({1, 2, 3} : Finset (Fin 5)).card := by decide
      _ ≤ (errataTwoTetFormation.vertexSet 0 ∩ errataTwoTetFormation.vertexSet 1).card :=
          Finset.card_le_card hsub
  refine ⟨fun a b ↦ ?_⟩; fin_cases a <;> fin_cases b
  · exact SimpleGraph.Reachable.refl _
  · exact hadj.reachable
  · exact hadj.symm.reachable
  · exact SimpleGraph.Reachable.refl _

/-- On the non-degenerate connected two-tetrahedron formation `(errataTwoTetFormation,
errataTwoTetRef)` at the rank-1 configuration `p_i = errataDegMat3 q_i`, `localAgentControl`
with `stressTRS` fails local-frame `SO(3)` covariance under `errataRotFlip3`. -/
theorem errata_localAgentControl_stressTRS_not_covariant :
    NonDegenerateReference errataTwoTetFormation errataTwoTetRef ∧
      DualGraphConnected errataTwoTetFormation ∧
      let p : Config (Fin 5) 3 :=
        WithLp.toLp 2 fun i ↦ errataDegMat3.toEuclideanLin (errataTwoTetRef i)
      ∃ Q : Fin 5 → Matrix (Fin 3) (Fin 3) ℝ,
        (∀ j : Fin 5, Q j ∈ specialOrthogonalGroup (Fin 3) ℝ) ∧
        ∃ i : Fin 5,
          localAgentControl errataTwoTetFormation errataTwoTetRef
            (volumeWeight errataTwoTetFormation errataTwoTetRef) stressTRS i
            (localRelPos Q p.ofLp i) ≠
          (Q i).toEuclideanLin
            ((controlField errataTwoTetFormation errataTwoTetRef
              (volumeWeight errataTwoTetFormation errataTwoTetRef) stressTRS p).ofLp i) := by
  let p : Config (Fin 5) 3 :=
    WithLp.toLp 2 fun i ↦ errataDegMat3.toEuclideanLin (errataTwoTetRef i)
  let Q : Fin 5 → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ errataRotFlip3
  refine ⟨nonDegenerateReference_errataTwoTet, dualGraphConnected_errataTwoTet, Q,
    fun _ ↦ errataRotFlip3_mem_specialOrthogonalGroup, 0, fun heq ↦ ?_⟩
  let w := volumeWeight errataTwoTetFormation errataTwoTetRef
  have hw0 : 0 < w 0 := volumeWeight_pos nonDegenerateReference_errataTwoTet 0
  have hF (e : Fin 2) :
      deformationGrad errataTwoTetFormation errataTwoTetRef p.ofLp e = errataDegMat3 :=
    deformationGrad_affine nonDegenerateReference_errataTwoTet
      (A := errataDegMat3) (t := 0) (by simp [p])
  have hS0 : shapeMatrix errataTwoTetFormation errataTwoTetRef 0 = 1 := by
    ext r k; fin_cases r <;> fin_cases k <;> simp [shapeMatrix_apply]
  have helem1 :
      (elemForce errataTwoTetFormation errataTwoTetRef 1 (stressTRS errataDegMat3)).ofLp 0 = 0 := by
    ext r; simp [elemForce_apply, Fin.sum_univ_three]
  have hloc :
      localAgentControl errataTwoTetFormation errataTwoTetRef w stressTRS 0
        (localRelPos Q p.ofLp 0) =
      (controlField errataTwoTetFormation errataTwoTetRef w stressTRS p).ofLp 0 := by
    rw [localAgentControl_def, controlField_def]
    have hsum :
        (-(∑ e : Fin 2, w e • elemForce errataTwoTetFormation errataTwoTetRef e
          (stressTRS (deformationGrad errataTwoTetFormation errataTwoTetRef
            p.ofLp e)))).ofLp 0 =
        -∑ e : Fin 2, w e • (elemForce errataTwoTetFormation errataTwoTetRef e
          (stressTRS (deformationGrad errataTwoTetFormation errataTwoTetRef
            p.ofLp e))).ofLp 0 := by
      ext r; simp
    rw [hsum]; congr 1; refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [localDeformationGrad_eq, hF e,
      show Q 0 * errataDegMat3 = errataDegMat3 from errataRotFlip3_mul_degMat3]
  rw [hloc] at heq
  have hctrl : (controlField errataTwoTetFormation errataTwoTetRef w stressTRS p).ofLp 0 =
      -w 0 • (elemForce errataTwoTetFormation errataTwoTetRef 0
        (stressTRS errataDegMat3)).ofLp 0 := by
    ext r; simp [controlField_def, Fin.sum_univ_two, hF, helem1]
  rw [hctrl] at heq
  have hr12 (r : Fin 3) (hr : r = 1 ∨ r = 2) :
      ((elemForce errataTwoTetFormation errataTwoTetRef 0
        (stressTRS errataDegMat3)).ofLp 0).ofLp r = 0 := by
    have hcomp := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u.ofLp r) heq
    have hrot : ((Q 0).toEuclideanLin (-w 0 • (elemForce errataTwoTetFormation errataTwoTetRef 0
        (stressTRS errataDegMat3)).ofLp 0)).ofLp r =
        w 0 * ((elemForce errataTwoTetFormation errataTwoTetRef 0
          (stressTRS errataDegMat3)).ofLp 0).ofLp r := by
      rcases hr with rfl | rfl <;>
        simp [Q, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]
    have hval : (-w 0 • (elemForce errataTwoTetFormation errataTwoTetRef 0
        (stressTRS errataDegMat3)).ofLp 0).ofLp r =
        -(w 0 * ((elemForce errataTwoTetFormation errataTwoTetRef 0
          (stressTRS errataDegMat3)).ofLp 0).ofLp r) := by
      simp
    rw [hval, hrot] at hcomp
    have hzero_mul : w 0 * ((elemForce errataTwoTetFormation errataTwoTetRef 0
        (stressTRS errataDegMat3)).ofLp 0).ofLp r = 0 := by linarith
    exact (mul_eq_zero.mp hzero_mul).resolve_left hw0.ne'
  let R := projTR errataDegMat3
  have hsum_row (r : Fin 3) (hr : r = 1 ∨ r = 2) : ∑ k : Fin 3, R r k = 0 := by
    have hu := hr12 r hr
    have hdeg (k : Fin 3) : errataDegMat3 r k = 0 := by
      rcases hr with rfl | rfl <;> fin_cases k <;> simp
    have hsucc : ∀ k : Fin 3, errataTwoTetFormation.verts 0 k.succ ≠ 0 := by decide
    have hzero0 : errataTwoTetFormation.verts 0 0 = 0 := rfl
    simp only [elemForce_apply, hS0, inv_one, Matrix.transpose_one, Matrix.mul_one,
      stressTRS_def, projTRS_def, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      Fin.sum_univ_three, hsucc, hzero0, ↓reduceIte, hdeg] at hu
    have hsum' : 2 * scaleTRS errataDegMat3 * (R r 0 + R r 1 + R r 2) = 0 := by
      dsimp only [R]; linarith
    have hscale_ne : scaleTRS errataDegMat3 ≠ 0 := scaleTRS_degMat3_pos.ne'
    have h0 : R r 0 + R r 1 + R r 2 = 0 := by
      rcases mul_eq_zero.mp hsum' with h2s | hlin
      · exact absurd ((mul_eq_zero.mp h2s).resolve_left two_ne_zero) hscale_ne
      · exact hlin
    rw [Fin.sum_univ_three]; exact h0
  have hR_orth := (mem_orthogonalGroup_iff (Fin 3) ℝ).mp (projTR_mem_orthogonalGroup errataDegMat3)
  have hR_orth' :=
    (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (projTR_mem_orthogonalGroup errataDegMat3)
  have hR00 : 1 ≤ R 0 0 := one_le_projTR_degMat3_zero_zero
  have hrow0 : R 0 0 ^ 2 + R 0 1 ^ 2 + R 0 2 ^ 2 = 1 := by
    have h00 := congrFun (congrFun hR_orth 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
      Fin.sum_univ_three, ← sq] at h00
    exact h00
  have hcol0 : R 0 0 ^ 2 + R 1 0 ^ 2 + R 2 0 ^ 2 = 1 := by
    have h00 := congrFun (congrFun hR_orth' 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
      Fin.sum_univ_three, ← sq] at h00
    exact h00
  have hsq_ge : 1 ≤ R 0 0 ^ 2 := by nlinarith
  have hR01 : R 0 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (R 0 1), sq_nonneg (R 0 2)])
  have hR02 : R 0 2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (R 0 1), sq_nonneg (R 0 2)])
  have hR10 : R 1 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (R 1 0), sq_nonneg (R 2 0)])
  have hR20 : R 2 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (R 1 0), sq_nonneg (R 2 0)])
  have hmul : R.mulVec ![0, 1, 1] = 0 := by
    have h1 := hsum_row 1 (Or.inl rfl)
    have h2 := hsum_row 2 (Or.inr rfl)
    rw [Fin.sum_univ_three] at h1 h2
    have h1' : R 1 1 + R 1 2 = 0 := by linarith
    have h2' : R 2 1 + R 2 2 = 0 := by linarith
    ext r
    fin_cases r <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hR01, hR02, h1', h2']
  have hdet_ne : R.det ≠ 0 := by
    rw [(mem_specialOrthogonalGroup_iff.mp (projTR_mem_specialOrthogonalGroup errataDegMat3)).2]
    exact one_ne_zero
  have hv1 := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet_ne hmul) 1
  norm_num at hv1

end ReflectionAndZeroCounterexamples

/-! ### 2. Single-Point Collapse Equilibrium Counterexample for `psiTRS` -/

section CollapseCounterexample

/-- On `(twoTriFormation, twoTriRef)`, the collapsed configuration `0` satisfies
`psiTRS(F_e(0)) = 0` and zero infimal distance to `similarityCone 2` on every simplex while
`0 ∉ manifoldTRS twoTriRef`. -/
theorem errata_lemma1_psiTRS_collapse_counterexample :
    NonDegenerateReference twoTriFormation twoTriRef ∧
      DualGraphConnected twoTriFormation ∧
      (∀ e : Fin 2, psiTRS (deformationGrad twoTriFormation twoTriRef
        (0 : Config (Fin 4) 2).ofLp e) = 0) ∧
      (∀ e : Fin 2, sInf ((fun X ↦ ‖deformationGrad twoTriFormation twoTriRef
        (0 : Config (Fin 4) 2).ofLp e - X‖ ^ 2) '' similarityCone 2) = 0) ∧
      (0 : Config (Fin 4) 2) ∉ manifoldTRS twoTriRef := by
  have hF0 (e : Fin 2) :
      deformationGrad twoTriFormation twoTriRef (0 : Config (Fin 4) 2).ofLp e = 0 :=
    deformationGrad_affine nonDegenerateReference_twoTri (A := 0) (t := 0) (by simp)
  have hpsi0 (e : Fin 2) :
      psiTRS (deformationGrad twoTriFormation twoTriRef (0 : Config (Fin 4) 2).ofLp e) = 0 := by
    rw [hF0 e]
    exact (psiTRS_eq_zero_iff (by norm_num)).mpr ⟨0, le_rfl, 1, OneMemClass.one_mem _, by simp⟩
  have hsInf0 (e : Fin 2) :
      sInf ((fun X ↦ ‖deformationGrad twoTriFormation twoTriRef
        (0 : Config (Fin 4) 2).ofLp e - X‖ ^ 2) '' similarityCone 2) = 0 := by
    rw [← psiTRS_eq_sInf_similarity (by norm_num), hpsi0 e]
  have hnot_mem : (0 : Config (Fin 4) 2) ∉ manifoldTRS twoTriRef := by
    intro hmem
    obtain ⟨s, hs_pos, R, hR, t, ht⟩ := mem_manifoldTRS_iff.mp hmem
    have hSR : deformationGrad twoTriFormation twoTriRef (0 : Config (Fin 4) 2).ofLp 0 = s • R :=
      deformationGrad_affine nonDegenerateReference_twoTri fun i _ ↦ ht i
    rw [hF0 0] at hSR
    have hdet := congrArg Matrix.det hSR.symm
    rw [Matrix.det_smul, Fintype.card_fin, (mem_specialOrthogonalGroup_iff.mp hR).2, mul_one,
      Matrix.det_zero] at hdet
    exact (pow_ne_zero 2 hs_pos.ne') hdet
  exact ⟨nonDegenerateReference_twoTri, dualGraphConnected_twoTri, hpsi0, hsInf0, hnot_mem⟩

end CollapseCounterexample

/-! ### 3. Non-Orthogonal Edge Cosine First Variation under Pure Deviatoric Strain -/

section AngleCosineCounterexample

private lemma inner_fin_two (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma norm_eq_sqrt_fin_two (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ = Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg x), ← real_inner_self_eq_norm_sq, inner_fin_two]; ring_nf

/-- Planar right-triangle reference vertices `(0, 0)`, `(1, 0)`, `(1, 1)`. -/
def errataAngleTriRef : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 1]]

theorem errataAngleTriRef_def :
    errataAngleTriRef =
      ![WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 1]] := by rfl

@[simp, grind =]
theorem errataAngleTriRef_apply (k : Fin 3) (r : Fin 2) :
    (errataAngleTriRef k).ofLp r =
      (![![(0 : ℝ), 0], ![1, 0], ![1, 1]] : Fin 3 → Fin 2 → ℝ) k r := by
  fin_cases k <;> rfl

/-- First reference edge vector `u = (1, 0)` of `errataAngleTriRef`. -/
def errataEdgeU : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

theorem errataEdgeU_def : errataEdgeU = WithLp.toLp 2 ![(1 : ℝ), 0] := by rfl

@[simp, grind =]
theorem errataEdgeU_apply (r : Fin 2) :
    errataEdgeU.ofLp r = (![(1 : ℝ), 0] : Fin 2 → ℝ) r := by rfl

/-- Second reference edge vector `v = (1, 1)` of `errataAngleTriRef`. -/
def errataEdgeV : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]

theorem errataEdgeV_def : errataEdgeV = WithLp.toLp 2 ![(1 : ℝ), 1] := by rfl

@[simp, grind =]
theorem errataEdgeV_apply (r : Fin 2) :
    errataEdgeV.ofLp r = (![(1 : ℝ), 1] : Fin 2 → ℝ) r := by rfl

/-- `errataAngleTriRef` is affinely independent in `ℝ^2` with incident edges `errataEdgeU` and
`errataEdgeV`. -/
theorem errata_affineIndependent_angleTriRef :
    AffineIndependent ℝ errataAngleTriRef ∧
      errataAngleTriRef 1 - errataAngleTriRef 0 = errataEdgeU ∧
      errataAngleTriRef 2 - errataAngleTriRef 0 = errataEdgeV := by
  refine ⟨?_, by ext r; fin_cases r <;> simp, by ext r; fin_cases r <;> simp⟩
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0, Fintype.linearIndependent_iff]
  intro g hg x
  let y₁ : {k : Fin 3 // k ≠ 0} := ⟨1, by decide⟩
  let y₂ : {k : Fin 3 // k ≠ 0} := ⟨2, by decide⟩
  have huniv : (Finset.univ : Finset {k : Fin 3 // k ≠ 0}) = {y₁, y₂} := by
    ext ⟨k, hk⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    fin_cases k <;> [exact absurd rfl hk; exact Or.inl rfl; exact Or.inr rfl]
  rw [huniv, Finset.sum_pair (by decide : y₁ ≠ y₂)] at hg
  have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0) hg
  have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 1) hg
  norm_num [y₁, y₂, vsub_eq_sub] at h0 h1
  rcases x with ⟨k, hk⟩; fin_cases k
  · exact absurd rfl hk
  · change g y₁ = 0; linarith
  · change g y₂ = 0; linarith

/-- Planar diagonal stretch-compression family `diag(1 + ε, 1 - ε)`. -/
def errataShearMat (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 + ε, 1 - ε]

theorem errataShearMat_def :
    errataShearMat = fun ε : ℝ ↦ Matrix.diagonal ![1 + ε, 1 - ε] := by rfl

@[simp, grind =]
theorem errataShearMat_apply (ε : ℝ) (i j : Fin 2) :
    errataShearMat ε i j = Matrix.diagonal ![1 + ε, 1 - ε] i j := by rfl

/-- Exact isotropic-plus-deviatoric decomposition of `rightCauchyGreen (errataShearMat ε)`. -/
theorem errata_rightCauchyGreen_shearMat_decomp (ε : ℝ) :
    let C := Matrix.rightCauchyGreen (errataShearMat ε)
    C = Matrix.diagonal ![(1 + ε) ^ 2, (1 - ε) ^ 2] ∧
      C.trace / 2 = 1 + ε ^ 2 ∧
      0 < C.trace / 2 ∧
      Elasticity.deviatoric C = Matrix.diagonal ![2 * ε, -2 * ε] ∧
      C = (C.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Elasticity.deviatoric C := by
  dsimp only
  have hC : Matrix.rightCauchyGreen (errataShearMat ε) =
      Matrix.diagonal ![(1 + ε) ^ 2, (1 - ε) ^ 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two] <;> ring
  have htr : (Matrix.rightCauchyGreen (errataShearMat ε)).trace / 2 = 1 + ε ^ 2 := by
    rw [hC]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
      Fin.isValue, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; ring
  have hdev : Elasticity.deviatoric (Matrix.rightCauchyGreen (errataShearMat ε)) =
      Matrix.diagonal ![2 * ε, -2 * ε] := by
    ext i j; rw [Elasticity.deviatoric_apply, Fintype.card_fin, hC]
    fin_cases i <;> fin_cases j <;> simp [Matrix.trace, Fin.sum_univ_two] <;> ring
  refine ⟨hC, htr, by rw [htr]; positivity, hdev, ?_⟩
  rw [htr, hdev, hC]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Exact cosine change between `errataEdgeU` and `errataEdgeV` under `errataShearMat ε`. -/
def errataExactCosErr (ε : ℝ) : ℝ :=
  ⟪(errataShearMat ε).toEuclideanLin errataEdgeU,
      (errataShearMat ε).toEuclideanLin errataEdgeV⟫_ℝ /
    (‖(errataShearMat ε).toEuclideanLin errataEdgeU‖ *
      ‖(errataShearMat ε).toEuclideanLin errataEdgeV‖) -
    ⟪errataEdgeU, errataEdgeV⟫_ℝ / (‖errataEdgeU‖ * ‖errataEdgeV‖)

theorem errataExactCosErr_def :
    errataExactCosErr = fun ε : ℝ ↦
      ⟪(errataShearMat ε).toEuclideanLin errataEdgeU,
          (errataShearMat ε).toEuclideanLin errataEdgeV⟫_ℝ /
        (‖(errataShearMat ε).toEuclideanLin errataEdgeU‖ *
          ‖(errataShearMat ε).toEuclideanLin errataEdgeV‖) -
        ⟪errataEdgeU, errataEdgeV⟫_ℝ / (‖errataEdgeU‖ * ‖errataEdgeV‖) := by rfl

@[simp, grind =]
theorem errataExactCosErr_apply (ε : ℝ) :
    errataExactCosErr ε =
      ⟪(errataShearMat ε).toEuclideanLin errataEdgeU,
          (errataShearMat ε).toEuclideanLin errataEdgeV⟫_ℝ /
        (‖(errataShearMat ε).toEuclideanLin errataEdgeU‖ *
          ‖(errataShearMat ε).toEuclideanLin errataEdgeV‖) -
        ⟪errataEdgeU, errataEdgeV⟫_ℝ / (‖errataEdgeU‖ * ‖errataEdgeV‖) := by rfl

/-- Cross-term approximation to the edge-cosine error along `errataShearMat ε`. -/
def errataPaperCosApprox (ε : ℝ) : ℝ :=
  (1 / (((Matrix.rightCauchyGreen (errataShearMat ε)).trace / 2) *
      ‖errataEdgeU‖ * ‖errataEdgeV‖)) *
    ⟪errataEdgeU,
      (Elasticity.deviatoric
        (Matrix.rightCauchyGreen (errataShearMat ε))).toEuclideanLin errataEdgeV⟫_ℝ

theorem errataPaperCosApprox_def :
    errataPaperCosApprox = fun ε : ℝ ↦
      (1 / (((Matrix.rightCauchyGreen (errataShearMat ε)).trace / 2) *
          ‖errataEdgeU‖ * ‖errataEdgeV‖)) *
        ⟪errataEdgeU,
          (Elasticity.deviatoric
            (Matrix.rightCauchyGreen (errataShearMat ε))).toEuclideanLin errataEdgeV⟫_ℝ := by rfl

@[simp, grind =]
theorem errataPaperCosApprox_apply (ε : ℝ) :
    errataPaperCosApprox ε =
      (1 / (((Matrix.rightCauchyGreen (errataShearMat ε)).trace / 2) *
          ‖errataEdgeU‖ * ‖errataEdgeV‖)) *
        ⟪errataEdgeU,
          (Elasticity.deviatoric
            (Matrix.rightCauchyGreen (errataShearMat ε))).toEuclideanLin errataEdgeV⟫_ℝ := by rfl

private lemma norm_errataEdgeU : ‖errataEdgeU‖ = 1 := by
  rw [norm_eq_sqrt_fin_two]; norm_num [errataEdgeU_apply]

private lemma norm_errataEdgeV : ‖errataEdgeV‖ = Real.sqrt 2 := by
  rw [norm_eq_sqrt_fin_two]; norm_num [errataEdgeV_apply]

private lemma inner_errataEdgeU_V : ⟪errataEdgeU, errataEdgeV⟫_ℝ = 1 := by
  rw [inner_fin_two]; norm_num [errataEdgeU_apply, errataEdgeV_apply]

private lemma errataExactCosErr_eq_of_gt_neg_one {ε : ℝ} (hε : -1 < ε) :
    errataExactCosErr ε = (1 + ε) / Real.sqrt (2 + 2 * ε ^ 2) - 1 / Real.sqrt 2 := by
  have hpos : 0 < 1 + ε := by linarith
  have hU_0 : ((errataShearMat ε).toEuclideanLin errataEdgeU).ofLp 0 = 1 + ε := by
    simp [toEuclideanLin, toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hU_1 : ((errataShearMat ε).toEuclideanLin errataEdgeU).ofLp 1 = 0 := by
    simp [toEuclideanLin, toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hV_0 : ((errataShearMat ε).toEuclideanLin errataEdgeV).ofLp 0 = 1 + ε := by
    simp [toEuclideanLin, toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hV_1 : ((errataShearMat ε).toEuclideanLin errataEdgeV).ofLp 1 = 1 - ε := by
    simp [toEuclideanLin, toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hinner : ⟪(errataShearMat ε).toEuclideanLin errataEdgeU,
      (errataShearMat ε).toEuclideanLin errataEdgeV⟫_ℝ = (1 + ε) ^ 2 := by
    rw [inner_fin_two, hU_0, hU_1, hV_0, hV_1]; ring
  have hnormU : ‖(errataShearMat ε).toEuclideanLin errataEdgeU‖ = 1 + ε := by
    rw [norm_eq_sqrt_fin_two, hU_0, hU_1, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hpos.le]
  have hnormV : ‖(errataShearMat ε).toEuclideanLin errataEdgeV‖ = Real.sqrt (2 + 2 * ε ^ 2) := by
    rw [norm_eq_sqrt_fin_two, hV_0, hV_1]; congr 1; ring
  rw [errataExactCosErr_apply, hinner, hnormU, hnormV, inner_errataEdgeU_V, norm_errataEdgeU,
    norm_errataEdgeV, one_mul, sq, mul_div_mul_left _ _ hpos.ne']

private lemma errataPaperCosApprox_eq (ε : ℝ) :
    errataPaperCosApprox ε = (2 * ε) / ((1 + ε ^ 2) * Real.sqrt 2) := by
  obtain ⟨_, htr, _, hdev, _⟩ := errata_rightCauchyGreen_shearMat_decomp ε
  have hinner : ⟪errataEdgeU, (Matrix.diagonal ![2 * ε, -2 * ε]).toEuclideanLin errataEdgeV⟫_ℝ =
      2 * ε := by
    rw [inner_fin_two]
    simp [toEuclideanLin, toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [errataPaperCosApprox_apply, htr, hdev, hinner, norm_errataEdgeU, norm_errataEdgeV]; ring

/-- The exact deformed edge-cosine error `errataExactCosErr` has derivative `1 / √2` at `0`. -/
theorem errata_hasDerivAt_exactCosErr_zero :
    HasDerivAt errataExactCosErr (1 / Real.sqrt 2) 0 := by
  have hq : HasDerivAt (fun ε : ℝ ↦ 2 + 2 * ε ^ 2) 0 0 :=
    ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 2)).congr_deriv (by norm_num)
  have hsqrt : HasDerivAt (fun ε : ℝ ↦ Real.sqrt (2 + 2 * ε ^ 2)) 0 0 :=
    (hq.sqrt (by norm_num)).congr_deriv (by norm_num)
  have hnum : HasDerivAt (fun ε : ℝ ↦ 1 + ε) 1 0 :=
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id (0 : ℝ))).congr_deriv (by norm_num)
  have hdiv : HasDerivAt (fun ε : ℝ ↦ (1 + ε) / Real.sqrt (2 + 2 * ε ^ 2))
      (1 / Real.sqrt 2) 0 := by
    refine (hnum.div hsqrt (by positivity)).congr_deriv ?_
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    norm_num; field_simp [hne]; exact hsq2
  refine ((hdiv.sub (hasDerivAt_const (0 : ℝ) (1 / Real.sqrt 2))).congr_deriv
    (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with ε hε
  exact errataExactCosErr_eq_of_gt_neg_one hε

/-- The cross-term formula `errataPaperCosApprox` has derivative `√2` at `0`. -/
theorem errata_hasDerivAt_paperCosApprox_zero :
    HasDerivAt errataPaperCosApprox (Real.sqrt 2) 0 := by
  have hnum : HasDerivAt (fun ε : ℝ ↦ 2 * ε) 2 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_mul 2).congr_deriv (by ring)
  have hden : HasDerivAt (fun ε : ℝ ↦ (1 + ε ^ 2) * Real.sqrt 2) 0 0 :=
    (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
      (hasDerivAt_pow 2 (0 : ℝ))).mul_const (Real.sqrt 2)).congr_deriv (by norm_num)
  have hdiv : HasDerivAt (fun ε : ℝ ↦ (2 * ε) / ((1 + ε ^ 2) * Real.sqrt 2))
      (Real.sqrt 2) 0 :=
    (hnum.div hden (by positivity)).congr_deriv (by norm_num)
  exact hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall errataPaperCosApprox_eq)

/-- The exact first-order slope `1 / √2` differs strictly from the stated slope `√2`. -/
theorem errata_one_div_sqrt_two_ne_sqrt_two : (1 / Real.sqrt 2 : ℝ) ≠ Real.sqrt 2 := by
  intro h
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  have hmul : (1 / Real.sqrt 2) * Real.sqrt 2 = Real.sqrt 2 * Real.sqrt 2 :=
    congrArg (fun x ↦ x * Real.sqrt 2) h
  rw [div_mul_cancel₀ 1 hne, Real.mul_self_sqrt (by positivity)] at hmul
  norm_num at hmul

/-- The remainder `errataExactCosErr ε - errataPaperCosApprox ε` fails to be `o(‖deviatoric(C)‖)`
as `ε → 0`. -/
theorem errata_prop4_angle_cosine_not_isLittleO :
    ¬ ((fun ε : ℝ ↦ errataExactCosErr ε - errataPaperCosApprox ε) =o[𝓝 0]
      (fun ε ↦ ‖Elasticity.deviatoric (Matrix.rightCauchyGreen (errataShearMat ε))‖)) := by
  intro ho
  have hBigO :
      (fun ε : ℝ ↦ ‖Elasticity.deviatoric (Matrix.rightCauchyGreen (errataShearMat ε))‖)
        =O[𝓝 0] (fun ε : ℝ ↦ ε) := by
    refine Asymptotics.IsBigO.of_bound 3 (Filter.Eventually.of_forall fun ε ↦ ?_)
    obtain ⟨_, _, _, hdev, _⟩ := errata_rightCauchyGreen_shearMat_decomp ε
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have hsq : ‖Elasticity.deviatoric (Matrix.rightCauchyGreen (errataShearMat ε))‖ ^ 2 ≤
        (3 * |ε|) ^ 2 := by
      rw [hdev, frobenius_norm_sq_fin_two, mul_pow, sq_abs]
      simp only [Matrix.diagonal_apply, Fin.isValue, h01, h01.symm, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      nlinarith [sq_nonneg ε]
    exact le_of_sq_le_sq hsq (by positivity)
  have ho_id := ho.trans_isBigO hBigO
  have h0_exact : errataExactCosErr 0 = 0 := by
    rw [errataExactCosErr_eq_of_gt_neg_one (by norm_num)]; norm_num
  have h0_paper : errataPaperCosApprox 0 = 0 := by
    rw [errataPaperCosApprox_eq 0]; norm_num
  have hderiv0 : HasDerivAt (fun ε : ℝ ↦ errataExactCosErr ε - errataPaperCosApprox ε) 0 0 := by
    rw [hasDerivAt_iff_isLittleO]
    simp only [h0_exact, h0_paper, sub_zero, smul_zero]
    exact ho_id
  have heq := (errata_hasDerivAt_exactCosErr_zero.sub
    errata_hasDerivAt_paperCosApprox_zero).unique hderiv0
  exact errata_one_div_sqrt_two_ne_sqrt_two (sub_eq_zero.mp heq)

end AngleCosineCounterexample

/-! ### 4. Unbounded Scale Divergence in `psiTRS → 0 ⇒ deviatoricCauchyGreen → 0` -/

section UnboundedScaleDivergenceCounterexample

/-- Diagonal positive-determinant sequence `diag(k + 1, k + 1 + (k + 1)^(-1/2))`. -/
def errataUnboundedMat (k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![(k : ℝ) + 1, (k : ℝ) + 1 + (Real.sqrt ((k : ℝ) + 1))⁻¹]

theorem errataUnboundedMat_def (k : ℕ) :
    errataUnboundedMat k =
      Matrix.diagonal ![(k : ℝ) + 1, (k : ℝ) + 1 + (Real.sqrt ((k : ℝ) + 1))⁻¹] := by rfl

@[simp, grind =]
theorem errataUnboundedMat_apply (k : ℕ) (i j : Fin 2) :
    errataUnboundedMat k i j =
      Matrix.diagonal ![(k : ℝ) + 1, (k : ℝ) + 1 + (Real.sqrt ((k : ℝ) + 1))⁻¹] i j := by rfl

/-- Configuration sequence on `(twoTriFormation, twoTriRef)` with deformation gradient
`errataUnboundedMat k` on every simplex. -/
def errataUnboundedCfg (k : ℕ) : Config (Fin 4) 2 :=
  WithLp.toLp 2 fun i ↦ (errataUnboundedMat k).toEuclideanLin (twoTriRef i)

theorem errataUnboundedCfg_def (k : ℕ) :
    errataUnboundedCfg k =
      WithLp.toLp 2 fun i ↦ (errataUnboundedMat k).toEuclideanLin (twoTriRef i) := by rfl

@[simp, grind =]
theorem errataUnboundedCfg_apply (k : ℕ) (i : Fin 4) :
    (errataUnboundedCfg k).ofLp i = (errataUnboundedMat k).toEuclideanLin (twoTriRef i) := by rfl

private lemma errataUnboundedMat_det_pos (k : ℕ) : 0 < (errataUnboundedMat k).det := by
  rw [errataUnboundedMat_def, Matrix.det_diagonal, Fin.prod_univ_two]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  positivity

private lemma projTR_errataUnboundedMat (k : ℕ) : projTR (errataUnboundedMat k) = 1 := by
  refine (eq_projTR_of_mem_specialOrthogonalGroup_of_trace_ge_of_det_pos
    (errataUnboundedMat_det_pos k)
    (OneMemClass.one_mem (specialOrthogonalGroup (Fin 2) ℝ)) ?_).symm
  have hQ := specialOrthogonal_fin_two_diag_eq_and_abs_le
    (projTR_mem_specialOrthogonalGroup (errataUnboundedMat k))
  have hQ00 : projTR (errataUnboundedMat k) 0 0 ≤ 1 := (le_abs_self _).trans hQ.2
  have ha_nn : 0 ≤ (k : ℝ) + 1 := by positivity
  have hb_nn : 0 ≤ (k : ℝ) + 1 + (Real.sqrt ((k : ℝ) + 1))⁻¹ := by positivity
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_two, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), errataUnboundedMat_apply,
    Matrix.diagonal_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero, zero_add]
  nlinarith [hQ.1]

private lemma psiTRS_errataUnboundedMat (k : ℕ) :
    psiTRS (errataUnboundedMat k) = (2 * ((k : ℝ) + 1))⁻¹ := by
  set x : ℝ := (k : ℝ) + 1
  have hx_def : (k : ℝ) + 1 = x := rfl
  have hx : 0 < x := by positivity
  have hP : projTR (errataUnboundedMat k) = 1 := projTR_errataUnboundedMat k
  have hscale : scaleTRS (errataUnboundedMat k) = x + (Real.sqrt x)⁻¹ / 2 := by
    rw [scaleTRS_def, hP]
    simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.trace, Matrix.diag_apply,
      Fin.sum_univ_two, errataUnboundedMat_apply, Matrix.diagonal_apply, Fin.isValue, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.cast_ofNat, hx_def]
    ring
  rw [psiTRS_def, projTRS_def, hP, hscale, frobenius_norm_sq_fin_two]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
    Matrix.one_apply_ne h01, Matrix.one_apply_ne h01.symm, mul_one, mul_zero,
    errataUnboundedMat_apply, Matrix.diagonal_apply, Fin.isValue, h01, h01.symm, ↓reduceIte,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hx_def]
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  ring_nf
  rw [inv_pow, hsq]

/-- `psiTRS (errataUnboundedMat k)` converges to `0` as `k → ∞`. -/
theorem errata_psiTRS_unboundedMat_tendsto_zero :
    Tendsto (fun k : ℕ ↦ psiTRS (errataUnboundedMat k)) atTop (𝓝 0) := by
  have heq : (fun k : ℕ ↦ psiTRS (errataUnboundedMat k)) =
      fun k : ℕ ↦ (1 : ℝ) / (2 * ((k : ℝ) + 1)) := by
    ext k; rw [psiTRS_errataUnboundedMat, one_div]
  rw [heq]
  have hden : Tendsto (fun k : ℕ ↦ 2 * ((k : ℝ) + 1)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
      (by norm_num : (0 : ℝ) < 2)
  exact tendsto_const_nhds.div_atTop hden

/-- Yet `deviatoricCauchyGreen (errataUnboundedMat k) 0 0 ≤ -1` for every `k`, so
`deviatoricCauchyGreen (errataUnboundedMat k)` does not converge to `0`. -/
theorem errata_deviatoricCauchyGreen_unboundedMat_not_tendsto_zero :
    ¬ Tendsto (fun k : ℕ ↦ deviatoricCauchyGreen (errataUnboundedMat k)) atTop (𝓝 0) := by
  intro h
  have h00 : Tendsto (fun k : ℕ ↦ deviatoricCauchyGreen (errataUnboundedMat k) 0 0) atTop (𝓝 0) :=
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h 0) 0).trans (by simp)
  have hle (k : ℕ) : deviatoricCauchyGreen (errataUnboundedMat k) 0 0 ≤ -1 := by
    set x : ℝ := (k : ℝ) + 1
    have hx_def : (k : ℝ) + 1 = x := rfl
    have hx1 : 1 ≤ x := by simp [x]
    have hx_nn : 0 ≤ x := by positivity
    have hsqrt_ge : 1 ≤ Real.sqrt x := by
      simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hx1
    have hmul_sqrt : x * (Real.sqrt x)⁻¹ = Real.sqrt x := by
      calc x * (Real.sqrt x)⁻¹ = (Real.sqrt x * Real.sqrt x) * (Real.sqrt x)⁻¹ := by
            rw [Real.mul_self_sqrt hx_nn]
        _ = Real.sqrt x := by
            rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity)), mul_one]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have hval : deviatoricCauchyGreen (errataUnboundedMat k) 0 0 =
        -(Real.sqrt x + (Real.sqrt x)⁻¹ ^ 2 / 2) := by
      rw [deviatoricCauchyGreen_apply, Elasticity.deviatoric_apply, Fintype.card_fin]
      simp only [Matrix.rightCauchyGreen_def, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
        errataUnboundedMat_apply, Matrix.diagonal_apply, Fin.isValue, h01, h01.symm, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.cast_ofNat,
        hx_def, mul_zero, add_zero, zero_add, mul_one]
      calc x * x - 2⁻¹ * (x * x + (x + (Real.sqrt x)⁻¹) * (x + (Real.sqrt x)⁻¹))
          = -(x * (Real.sqrt x)⁻¹ + (Real.sqrt x)⁻¹ ^ 2 / 2) := by ring
        _ = -(Real.sqrt x + (Real.sqrt x)⁻¹ ^ 2 / 2) := by rw [hmul_sqrt]
    rw [hval]
    have hsq_nn : 0 ≤ (Real.sqrt x)⁻¹ ^ 2 / 2 := by positivity
    linarith
  have hlim := le_of_tendsto h00 (Eventually.of_forall hle)
  linarith

/-- On the connected non-degenerate formation `(twoTriFormation, twoTriRef)`, the configuration
sequence `errataUnboundedCfg k` satisfies `psiTRS(F_e(p_k)) → 0` while
`deviatoricCauchyGreen(F_e(p_k)) ↛ 0` on every simplex. -/
theorem errata_psiTRS_tendsto_zero_deviatoricCauchyGreen_not_tendsto :
    NonDegenerateReference twoTriFormation twoTriRef ∧
      DualGraphConnected twoTriFormation ∧
      (∀ e : Fin 2, Tendsto
        (fun k : ℕ ↦ psiTRS (deformationGrad twoTriFormation twoTriRef
          (errataUnboundedCfg k).ofLp e)) atTop (𝓝 0)) ∧
      ∀ e : Fin 2, ¬ Tendsto
        (fun k : ℕ ↦ deviatoricCauchyGreen (deformationGrad twoTriFormation twoTriRef
          (errataUnboundedCfg k).ofLp e)) atTop (𝓝 0) := by
  have hF (k : ℕ) (e : Fin 2) :
      deformationGrad twoTriFormation twoTriRef (errataUnboundedCfg k).ofLp e =
        errataUnboundedMat k :=
    deformationGrad_affine nonDegenerateReference_twoTri (A := errataUnboundedMat k) (t := 0)
      (by simp)
  refine ⟨nonDegenerateReference_twoTri, dualGraphConnected_twoTri, fun e ↦ ?_, fun e ↦ ?_⟩
  · simpa only [hF] using errata_psiTRS_unboundedMat_tendsto_zero
  · simpa only [hF] using errata_deviatoricCauchyGreen_unboundedMat_not_tendsto_zero

end UnboundedScaleDivergenceCounterexample

end Papers.arxiv_2604_04027

end
