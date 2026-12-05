module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hien Duy Nguyen, Kei Hirose, "Consistency
   of the Bayesian Information Criterion for Model Selection in Exploratory Factor Analysis",
   arXiv:2604.07998v1, https://arxiv.org/abs/2604.07998v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_07998.Defs

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Compactness, Uniform Eigenvalue Bounds, and Criterion Continuity

This module formalizes Proposition 2.1 (compactness of the loading, error-covariance,
model-covariance, and union covariance classes, uniform Loewner eigenvalue bounds
`ψ_min I_p ⪯ Σ ⪯ (M^2 + ψ_max) I_p`, uniform operator-norm and Frobenius-norm bounds on `Σ⁻¹`,
and Lipschitz continuity of matrix inversion on `𝒦`), together with continuity of the Gaussian
log-likelihood, profiled log-likelihood (including attainment of `T_{k,n}` in Proposition 2.2),
and population cross-entropy criterion `Q(Σ)`, and nonemptiness and compactness of every
pseudo-true covariance set `𝒢_k` from Nguyen and Hirose (`arXiv:2604.07998v1`).

## Main declarations

- `Papers.arxiv_2604_07998.isClosed_loadingClass`,
  `Papers.arxiv_2604_07998.isCompact_loadingClass`,
  `Papers.arxiv_2604_07998.isCompact_errorCovClass`,
  `Papers.arxiv_2604_07998.isCompact_covClass`,
  `Papers.arxiv_2604_07998.isCompact_unionCovClass`: compactness of covariance classes.
- `Papers.arxiv_2604_07998.isSymm_of_mem_covClass`,
  `Papers.arxiv_2604_07998.isSymm_of_mem_unionCovClass`,
  `Papers.arxiv_2604_07998.psiMin_smul_one_loewnerLe_of_mem_covClass`,
  `Papers.arxiv_2604_07998.loewnerLe_loadingBound_sq_add_psiMax_of_mem_covClass`,
  `Papers.arxiv_2604_07998.loewnerLe_of_mem_covClass`,
  `Papers.arxiv_2604_07998.psiMin_smul_one_loewnerLe_of_mem_unionCovClass`,
  `Papers.arxiv_2604_07998.loewnerLe_loadingBound_sq_add_psiMax_of_mem_unionCovClass`,
  `Papers.arxiv_2604_07998.loewnerLe_of_mem_unionCovClass`,
  `Papers.arxiv_2604_07998.posDef_of_mem_covClass`,
  `Papers.arxiv_2604_07998.posDef_of_mem_unionCovClass`: symmetry, positive definiteness, and
  uniform Loewner eigenvalue bounds.
- `Papers.arxiv_2604_07998.minEigenvalue_ge_psiMin_of_mem_unionCovClass`,
  `Papers.arxiv_2604_07998.l2_opNorm_inv_le_of_mem_unionCovClass`,
  `Papers.arxiv_2604_07998.frobenius_norm_inv_le_of_mem_unionCovClass`,
  `Papers.arxiv_2604_07998.frobenius_norm_inv_sub_inv_le_of_mem_unionCovClass`,
  `Papers.arxiv_2604_07998.lipschitzOnWith_inv_unionCovClass`,
  `Papers.arxiv_2604_07998.continuousOn_inv_of_posDef`: uniform inverse bounds, Lipschitz
  continuity on `𝒦`, and continuity of matrix inversion on `𝕊_{++}^p`.
- `Papers.arxiv_2604_07998.continuousOn_gaussianLogLik`,
  `Papers.arxiv_2604_07998.continuous_gaussianLogLik_mean`,
  `Papers.arxiv_2604_07998.continuousOn_profiledLogLik`,
  `Papers.arxiv_2604_07998.exists_isMaxOn_profiledLogLik`,
  `Papers.arxiv_2604_07998.continuousOn_popCriterion`,
  `Papers.arxiv_2604_07998.pseudoTrueSet_nonempty`,
  `Papers.arxiv_2604_07998.isCompact_pseudoTrueSet`: criterion continuity, likelihood
  attainment, and compactness of `𝒢_k`.

## Source correspondence

- Section 2.2 (Proposition 2.1), Appendix A.1: `isClosed_loadingClass`,
  `isCompact_loadingClass`, `isCompact_errorCovClass`, `isCompact_covClass`,
  `isCompact_unionCovClass`, `loewnerLe_of_mem_covClass`, `loewnerLe_of_mem_unionCovClass`,
  `posDef_of_mem_covClass`, `posDef_of_mem_unionCovClass`,
  `l2_opNorm_inv_le_of_mem_unionCovClass`, `frobenius_norm_inv_le_of_mem_unionCovClass`,
  `frobenius_norm_inv_sub_inv_le_of_mem_unionCovClass`, `lipschitzOnWith_inv_unionCovClass`.
- Section 2.3 (Proposition 2.2), Appendix A.2: `continuousOn_gaussianLogLik`,
  `continuous_gaussianLogLik_mean`, `continuousOn_profiledLogLik`,
  `exists_isMaxOn_profiledLogLik`.
- Section 2.4 (Definition 2.3): `continuousOn_popCriterion`, `pseudoTrueSet_nonempty`,
  `isCompact_pseudoTrueSet`.
-/

public section

open Filter MeasureTheory Set
open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2604_07998

private lemma continuous_finset_sum {ι α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
    have h1 : ∀ j ∈ s, Continuous (f j) := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have h2 : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a := by
      ext a
      exact Finset.sum_insert hi
    rw [h2]
    exact (hf i (Finset.mem_insert_self i s)).add (ih h1)

private lemma continuousOn_finset_sum {ι α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β} {t : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun a ↦ ∑ i ∈ s, f i a) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert i s hi ih =>
    have h1 : ∀ j ∈ s, ContinuousOn (f j) t := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have h2 : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a := by
      ext a
      exact Finset.sum_insert hi
    rw [h2]
    exact (hf i (Finset.mem_insert_self i s)).add (ih h1)

/-! ### 1. Compactness of Factor Covariance Classes (`prop:compact`, part 1) -/

section Compactness

variable {p q_max m : ℕ}

private lemma continuous_matrix_entry {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {m' n' : Type*} {f : α → Matrix m' n' β} (hf : ∀ i j, Continuous fun a ↦ f a i j) :
    Continuous f :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ hf i j

private lemma continuous_entry {m' n' : Type*} (i : m') (j : n') :
    Continuous (fun A : Matrix m' n' ℝ ↦ A i j) :=
  (continuous_apply j).comp (continuous_apply i)

private lemma continuous_diagonal_real (p' : ℕ) :
    Continuous (Matrix.diagonal : (Fin p' → ℝ) → Matrix (Fin p') (Fin p') ℝ) := by
  refine continuous_matrix_entry fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    simpa only [Matrix.diagonal_apply_eq] using continuous_apply i
  · simpa only [Matrix.diagonal_apply_ne _ hij] using continuous_const

private lemma continuous_mul_transpose_add (p' q' : ℕ) :
    Continuous (fun x : Matrix (Fin p') (Fin q') ℝ × Matrix (Fin p') (Fin p') ℝ ↦
      x.1 * x.1ᵀ + x.2) := by
  refine continuous_matrix_entry fun i j ↦ ?_
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
  refine Continuous.add ?_ ((continuous_entry i j).comp continuous_snd)
  refine continuous_finset_sum Finset.univ fun r _ ↦ ?_
  exact ((continuous_entry i r).comp continuous_fst).mul
    ((continuous_entry j r).comp continuous_fst)

/-- The constrained loading matrix class `ℒ_k` is closed in `Matrix (Fin p) (Fin spec.q) ℝ`. -/
theorem isClosed_loadingClass (params : FactorClassParams) (spec : FactorModelSpec p q_max) :
    IsClosed (loadingClass params spec) := by
  have heq : loadingClass params spec =
      (⋂ j : Fin p, ⋂ h : Fin spec.q, ⋂ (_ : (j, h) ∉ spec.support),
        {L : Matrix (Fin p) (Fin spec.q) ℝ | L j h = 0}) ∩
      {L : Matrix (Fin p) (Fin spec.q) ℝ | ‖L‖ ≤ params.loadingBound} := by
    ext L
    simp only [mem_loadingClass_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  refine IsClosed.inter ?_ (isClosed_le continuous_norm continuous_const)
  refine isClosed_iInter fun j ↦ isClosed_iInter fun h ↦ isClosed_iInter fun _ ↦ ?_
  exact isClosed_eq (continuous_entry j h) continuous_const

/-- **Proposition `prop:compact` (loading class)**: `ℒ_k` is compact in Euclidean/Frobenius
topology. -/
theorem isCompact_loadingClass (params : FactorClassParams) (spec : FactorModelSpec p q_max) :
    IsCompact (loadingClass params spec) := by
  have hbox : IsCompact
      (Set.pi Set.univ (fun _ : Fin p ↦
        Set.pi Set.univ (fun _ : Fin spec.q ↦
          Set.Icc (-params.loadingBound) params.loadingBound))) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine IsCompact.of_isClosed_subset hbox (isClosed_loadingClass params spec) fun L hL ↦ ?_
  rw [mem_loadingClass_iff] at hL
  intro i _ j _
  have hentry : |L i j| ≤ params.loadingBound := by
    simpa only [Real.norm_eq_abs] using
      (Matrix.norm_apply_le_frobenius_norm L i j).trans hL.2
  exact Set.mem_Icc.mpr (abs_le.mp hentry)

/-- **Proposition `prop:compact` (error-covariance class)**: `𝒫_τ` is compact for both
diagonal (`τ = .diag`) and spherical (`τ = .sph`) structures. -/
theorem isCompact_errorCovClass (p : ℕ) (params : FactorClassParams) (τ : ErrorCovType) :
    IsCompact (errorCovClass p params τ) := by
  cases τ with
  | diag =>
    have hbox : IsCompact
        (Set.pi Set.univ (fun _ : Fin p ↦ Set.Icc params.psiMin params.psiMax)) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    have himg : errorCovClass p params .diag =
        Matrix.diagonal ''
          Set.pi Set.univ (fun _ : Fin p ↦ Set.Icc params.psiMin params.psiMax) := by
      ext Ψ
      rw [mem_errorCovClass_diag_iff, Set.mem_image]
      constructor
      · rintro ⟨ψ, hψ, rfl⟩
        exact ⟨ψ, fun j _ ↦ hψ j, rfl⟩
      · rintro ⟨ψ, hψ, rfl⟩
        exact ⟨ψ, fun j ↦ hψ j (Set.mem_univ j), rfl⟩
    rw [himg]
    exact hbox.image (continuous_diagonal_real p)
  | sph =>
    have himg : errorCovClass p params .sph =
        (fun ψ : ℝ ↦ ψ • (1 : Matrix (Fin p) (Fin p) ℝ)) ''
          Set.Icc params.psiMin params.psiMax := by
      ext Ψ
      rw [mem_errorCovClass_sph_iff, Set.mem_image]
      constructor
      · rintro ⟨ψ, hmin, hmax, rfl⟩
        exact ⟨ψ, ⟨hmin, hmax⟩, rfl⟩
      · rintro ⟨ψ, ⟨hmin, hmax⟩, rfl⟩
        exact ⟨ψ, hmin, hmax, rfl⟩
    rw [himg]
    exact isCompact_Icc.image (continuous_id.smul continuous_const)

/-- **Proposition `prop:compact` (model covariance class)**: `ℱ_k` is compact for every
candidate specification `spec`. -/
theorem isCompact_covClass (params : FactorClassParams) (spec : FactorModelSpec p q_max) :
    IsCompact (covClass params spec) := by
  have himg : covClass params spec =
      (fun x : Matrix (Fin p) (Fin spec.q) ℝ × Matrix (Fin p) (Fin p) ℝ ↦ x.1 * x.1ᵀ + x.2) ''
        (loadingClass params spec ×ˢ errorCovClass p params spec.errType) := by
    ext S
    rw [mem_covClass_iff, Set.mem_image]
    constructor
    · rintro ⟨L, hL, Ψ, hΨ, rfl⟩
      exact ⟨(L, Ψ), ⟨hL, hΨ⟩, rfl⟩
    · rintro ⟨⟨L, Ψ⟩, ⟨hL, hΨ⟩, rfl⟩
      exact ⟨L, hL, Ψ, hΨ, rfl⟩
  rw [himg]
  exact ((isCompact_loadingClass params spec).prod
    (isCompact_errorCovClass p params spec.errType)).image
    (continuous_mul_transpose_add p spec.q)

/-- **Proposition `prop:compact` (union covariance class)**: `𝒦 = ⋃_{k ∈ Fin m} ℱ_k` is
compact. -/
theorem isCompact_unionCovClass (params : FactorClassParams)
    (models : Fin m → FactorModelSpec p q_max) :
    IsCompact (unionCovClass params models) := by
  have heq : unionCovClass params models = ⋃ k : Fin m, covClass params (models k) := by
    ext S
    rw [mem_unionCovClass_iff, Set.mem_iUnion]
  rw [heq]
  exact isCompact_iUnion fun k ↦ isCompact_covClass params (models k)

end Compactness

/-! ### 2. Symmetry, Positive Definiteness, and Uniform Loewner Bounds (`prop:compact`, part 2) -/

section LoewnerAndPosDef

variable {p q_max m : ℕ}

private lemma isSymm_of_mem_errorCovClass {params : FactorClassParams} {τ : ErrorCovType}
    {Ψ : Matrix (Fin p) (Fin p) ℝ} (hΨ : Ψ ∈ errorCovClass p params τ) :
    Ψ.IsSymm := by
  cases τ with
  | diag =>
    rw [mem_errorCovClass_diag_iff] at hΨ
    obtain ⟨ψ, -, rfl⟩ := hΨ
    exact Matrix.isSymm_diagonal ψ
  | sph =>
    rw [mem_errorCovClass_sph_iff] at hΨ
    obtain ⟨ψ, -, -, rfl⟩ := hΨ
    exact Matrix.isSymm_one.smul ψ

private lemma errorCov_dotProduct_bounds {params : FactorClassParams} {τ : ErrorCovType}
    {Ψ : Matrix (Fin p) (Fin p) ℝ} (hΨ : Ψ ∈ errorCovClass p params τ) (v : Fin p → ℝ) :
    params.psiMin * dotProduct v v ≤ dotProduct v (Ψ *ᵥ v) ∧
      dotProduct v (Ψ *ᵥ v) ≤ params.psiMax * dotProduct v v := by
  cases τ with
  | diag =>
    rw [mem_errorCovClass_diag_iff] at hΨ
    obtain ⟨ψ, hψ, rfl⟩ := hΨ
    have hquad : dotProduct v (Matrix.diagonal ψ *ᵥ v) = ∑ i : Fin p, ψ i * v i ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal, sq]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hv : dotProduct v v = ∑ i : Fin p, v i ^ 2 := by
      simp only [dotProduct, sq]
    rw [hquad, hv, Finset.mul_sum, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hψ i).1 (sq_nonneg _),
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hψ i).2 (sq_nonneg _)⟩
  | sph =>
    rw [mem_errorCovClass_sph_iff] at hΨ
    obtain ⟨ψ, hmin, hmax, rfl⟩ := hΨ
    have hquad : dotProduct v ((ψ • (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ v) =
        ψ * dotProduct v v := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have hnn : 0 ≤ dotProduct v v := by
      simp only [dotProduct, ← sq]
      exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    rw [hquad]
    exact ⟨mul_le_mul_of_nonneg_right hmin hnn, mul_le_mul_of_nonneg_right hmax hnn⟩

private lemma loading_mul_transpose_dotProduct_bounds {q : ℕ}
    (L : Matrix (Fin p) (Fin q) ℝ) (v : Fin p → ℝ) :
    0 ≤ dotProduct v ((L * Lᵀ) *ᵥ v) ∧
      dotProduct v ((L * Lᵀ) *ᵥ v) ≤ ‖L‖ ^ 2 * dotProduct v v := by
  have hquad : dotProduct v ((L * Lᵀ) *ᵥ v) = ∑ r : Fin q, (∑ i : Fin p, L i r * v i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, sq]
    calc
      ∑ i : Fin p, v i * ∑ j : Fin p, (∑ r : Fin q, L i r * L j r) * v j
          = ∑ i : Fin p, ∑ j : Fin p, ∑ r : Fin q, (L i r * v i) * (L j r * v j) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ by ring
      _ = ∑ r : Fin q, ∑ i : Fin p, ∑ j : Fin p, (L i r * v i) * (L j r * v j) := by
            rw [Finset.sum_comm]
            rw [Finset.sum_congr (M := ℝ) rfl fun _ _ ↦ Finset.sum_comm]
            rw [Finset.sum_comm]
            exact Finset.sum_congr (M := ℝ) rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ r : Fin q, (∑ i : Fin p, L i r * v i) * (∑ j : Fin p, L j r * v j) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  have hnorm_sq : ‖L‖ ^ 2 = ∑ r : Fin q, ∑ i : Fin p, L i r ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
    · simp only [Real.norm_eq_abs, sq_abs, Real.rpow_two]
      rw [Finset.sum_comm]
    · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun r _ ↦ by positivity
  have hv : dotProduct v v = ∑ i : Fin p, v i ^ 2 := by
    simp only [dotProduct, sq]
  rw [hquad]
  refine ⟨Finset.sum_nonneg fun r _ ↦ sq_nonneg _, ?_⟩
  rw [hnorm_sq, hv, Finset.sum_mul]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ L i r) v

private lemma posSemidef_of_isSymm_dotProduct_nonneg {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsSymm) (hquad : ∀ v : Fin p → ℝ, 0 ≤ dotProduct v (A *ᵥ v)) :
    A.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA fun v ↦ ?_
  simpa only [star_trivial] using hquad v

/-- Every covariance matrix `Σ ∈ ℱ_k` is symmetric. -/
theorem isSymm_of_mem_covClass {params : FactorClassParams} {spec : FactorModelSpec p q_max}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S ∈ covClass params spec) :
    S.IsSymm := by
  rw [mem_covClass_iff] at hS
  obtain ⟨L, -, Ψ, hΨ, rfl⟩ := hS
  have hLL : (L * Lᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  exact hLL.add (isSymm_of_mem_errorCovClass hΨ)

/-- Every covariance matrix `Σ ∈ 𝒦` is symmetric. -/
theorem isSymm_of_mem_unionCovClass {params : FactorClassParams}
    {models : Fin m → FactorModelSpec p q_max} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S ∈ unionCovClass params models) :
    S.IsSymm := by
  rw [mem_unionCovClass_iff] at hS
  obtain ⟨k, hk⟩ := hS
  exact isSymm_of_mem_covClass hk

private lemma dotProduct_bounds_of_mem_covClass {params : FactorClassParams}
    {spec : FactorModelSpec p q_max} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S ∈ covClass params spec) (v : Fin p → ℝ) :
    params.psiMin * dotProduct v v ≤ dotProduct v (S *ᵥ v) ∧
      dotProduct v (S *ᵥ v) ≤ (params.loadingBound ^ 2 + params.psiMax) * dotProduct v v := by
  rw [mem_covClass_iff] at hS
  obtain ⟨L, hL, Ψ, hΨ, rfl⟩ := hS
  rw [mem_loadingClass_iff] at hL
  have hLL := loading_mul_transpose_dotProduct_bounds L v
  have hΨ_bounds := errorCov_dotProduct_bounds hΨ v
  have hL_sq : ‖L‖ ^ 2 ≤ params.loadingBound ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg L) hL.2 2
  have hv_nn : 0 ≤ dotProduct v v := by
    simp only [dotProduct, ← sq]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hquad : dotProduct v ((L * Lᵀ + Ψ) *ᵥ v) =
      dotProduct v ((L * Lᵀ) *ᵥ v) + dotProduct v (Ψ *ᵥ v) := by
    rw [Matrix.add_mulVec, dotProduct_add]
  rw [hquad]
  refine ⟨by linarith [hLL.1, hΨ_bounds.1], ?_⟩
  have h1 : ‖L‖ ^ 2 * dotProduct v v ≤ params.loadingBound ^ 2 * dotProduct v v :=
    mul_le_mul_of_nonneg_right hL_sq hv_nn
  linarith [hLL.2, hΨ_bounds.2]

/-- **Proposition `prop:compact` (lower Loewner bound on `ℱ_k`)**:
`ψ_min I_p ⪯ Σ` for every `Σ ∈ ℱ_k`. -/
theorem psiMin_smul_one_loewnerLe_of_mem_covClass {params : FactorClassParams}
    {spec : FactorModelSpec p q_max} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S ∈ covClass params spec) :
    loewnerLe (params.psiMin • (1 : Matrix (Fin p) (Fin p) ℝ)) S := by
  rw [loewnerLe_def]
  refine posSemidef_of_isSymm_dotProduct_nonneg
    ((isSymm_of_mem_covClass hS).sub (Matrix.isSymm_one.smul params.psiMin)) fun v ↦ ?_
  have hquad : dotProduct v ((S - params.psiMin • (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ v) =
      dotProduct v (S *ᵥ v) - params.psiMin * dotProduct v v := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
  rw [hquad]
  linarith [(dotProduct_bounds_of_mem_covClass hS v).1]

/-- **Proposition `prop:compact` (upper Loewner bound on `ℱ_k`)**:
`Σ ⪯ (M^2 + ψ_max) I_p` for every `Σ ∈ ℱ_k`. -/
theorem loewnerLe_loadingBound_sq_add_psiMax_of_mem_covClass {params : FactorClassParams}
    {spec : FactorModelSpec p q_max} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S ∈ covClass params spec) :
    loewnerLe S ((params.loadingBound ^ 2 + params.psiMax) • (1 : Matrix (Fin p) (Fin p) ℝ)) := by
  rw [loewnerLe_def]
  refine posSemidef_of_isSymm_dotProduct_nonneg
    ((Matrix.isSymm_one.smul _).sub (isSymm_of_mem_covClass hS)) fun v ↦ ?_
  have hquad : dotProduct v
      (((params.loadingBound ^ 2 + params.psiMax) • (1 : Matrix (Fin p) (Fin p) ℝ) - S) *ᵥ v) =
      (params.loadingBound ^ 2 + params.psiMax) * dotProduct v v - dotProduct v (S *ᵥ v) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
  rw [hquad]
  linarith [(dotProduct_bounds_of_mem_covClass hS v).2]

/-- **Proposition `prop:compact` (two-sided Loewner sandwich on `ℱ_k`)**:
`ψ_min I_p ⪯ Σ ⪯ (M^2 + ψ_max) I_p` for every `Σ ∈ ℱ_k`. -/
theorem loewnerLe_of_mem_covClass {params : FactorClassParams} {spec : FactorModelSpec p q_max}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S ∈ covClass params spec) :
    loewnerLe (params.psiMin • (1 : Matrix (Fin p) (Fin p) ℝ)) S ∧
      loewnerLe S ((params.loadingBound ^ 2 + params.psiMax) • (1 : Matrix (Fin p) (Fin p) ℝ)) :=
  ⟨psiMin_smul_one_loewnerLe_of_mem_covClass hS,
    loewnerLe_loadingBound_sq_add_psiMax_of_mem_covClass hS⟩

/-- **Proposition `prop:compact` (lower Loewner bound on `𝒦`)**:
`ψ_min I_p ⪯ Σ` for every `Σ ∈ 𝒦`. -/
theorem psiMin_smul_one_loewnerLe_of_mem_unionCovClass {params : FactorClassParams}
    {models : Fin m → FactorModelSpec p q_max} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S ∈ unionCovClass params models) :
    loewnerLe (params.psiMin • (1 : Matrix (Fin p) (Fin p) ℝ)) S := by
  rw [mem_unionCovClass_iff] at hS
  obtain ⟨k, hk⟩ := hS
  exact psiMin_smul_one_loewnerLe_of_mem_covClass hk

/-- **Proposition `prop:compact` (upper Loewner bound on `𝒦`)**:
`Σ ⪯ (M^2 + ψ_max) I_p` for every `Σ ∈ 𝒦`. -/
theorem loewnerLe_loadingBound_sq_add_psiMax_of_mem_unionCovClass {params : FactorClassParams}
    {models : Fin m → FactorModelSpec p q_max} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S ∈ unionCovClass params models) :
    loewnerLe S ((params.loadingBound ^ 2 + params.psiMax) • (1 : Matrix (Fin p) (Fin p) ℝ)) := by
  rw [mem_unionCovClass_iff] at hS
  obtain ⟨k, hk⟩ := hS
  exact loewnerLe_loadingBound_sq_add_psiMax_of_mem_covClass hk

/-- **Proposition `prop:compact` (two-sided Loewner sandwich on `𝒦`)**:
`ψ_min I_p ⪯ Σ ⪯ (M^2 + ψ_max) I_p` for every `Σ ∈ 𝒦`. -/
theorem loewnerLe_of_mem_unionCovClass {params : FactorClassParams}
    {models : Fin m → FactorModelSpec p q_max} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S ∈ unionCovClass params models) :
    loewnerLe (params.psiMin • (1 : Matrix (Fin p) (Fin p) ℝ)) S ∧
      loewnerLe S ((params.loadingBound ^ 2 + params.psiMax) • (1 : Matrix (Fin p) (Fin p) ℝ)) :=
  ⟨psiMin_smul_one_loewnerLe_of_mem_unionCovClass hS,
    loewnerLe_loadingBound_sq_add_psiMax_of_mem_unionCovClass hS⟩

/-- Every matrix in `ℱ_k` is symmetric positive definite (`Σ ∈ 𝕊_{++}^p`). -/
theorem posDef_of_mem_covClass {params : FactorClassParams} {spec : FactorModelSpec p q_max}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S ∈ covClass params spec) :
    S.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isSymm_of_mem_covClass hS, fun v hv ↦ ?_⟩
  simp only [star_trivial]
  have hv_pos : 0 < dotProduct v v := by
    simp only [dotProduct, ← sq]
    by_contra hnot
    push Not at hnot
    have hall : ∀ i : Fin p, v i = 0 := by
      intro i
      have hle : v i ^ 2 ≤ 0 :=
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)).trans hnot
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg (v i)))
    exact hv (funext hall)
  exact lt_of_lt_of_le (mul_pos params.hpsiMin hv_pos)
    (dotProduct_bounds_of_mem_covClass hS v).1

/-- Every matrix in `𝒦` is symmetric positive definite (`Σ ∈ 𝕊_{++}^p`). -/
theorem posDef_of_mem_unionCovClass {params : FactorClassParams}
    {models : Fin m → FactorModelSpec p q_max} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S ∈ unionCovClass params models) :
    S.PosDef := by
  rw [mem_unionCovClass_iff] at hS
  obtain ⟨k, hk⟩ := hS
  exact posDef_of_mem_covClass hk

/-- Inclusion `ℱ_k ⊆ 𝕊_{++}^p`. -/
theorem covClass_subset_posDef (params : FactorClassParams) (spec : FactorModelSpec p q_max) :
    covClass params spec ⊆ {S : Matrix (Fin p) (Fin p) ℝ | S.PosDef} :=
  fun _ hS ↦ posDef_of_mem_covClass hS

/-- Inclusion `𝒦 ⊆ 𝕊_{++}^p`. -/
theorem unionCovClass_subset_posDef (params : FactorClassParams)
    (models : Fin m → FactorModelSpec p q_max) :
    unionCovClass params models ⊆ {S : Matrix (Fin p) (Fin p) ℝ | S.PosDef} :=
  fun _ hS ↦ posDef_of_mem_unionCovClass hS

end LoewnerAndPosDef

/-! ### 3. Uniform Inverse Bounds and Lipschitz Continuity (`prop:compact`, part 3) -/

section InverseBoundsAndLipschitz

variable {p q_max m : ℕ}

private noncomputable def l2OpNorm {l' n' : ℕ} (A : Matrix (Fin l') (Fin n') ℝ) : ℝ :=
  @Norm.norm _ (@NormedAddCommGroup.toNorm _ Matrix.instL2OpNormedAddCommGroup) A

private lemma l2OpNorm_nonneg {l' n' : ℕ} (A : Matrix (Fin l') (Fin n') ℝ) :
    0 ≤ l2OpNorm A :=
  @norm_nonneg _ (@NormedAddCommGroup.toSeminormedAddCommGroup _
    Matrix.instL2OpNormedAddCommGroup).toSeminormedAddGroup A

private lemma l2OpNorm_zero {l' n' : ℕ} :
    l2OpNorm (0 : Matrix (Fin l') (Fin n') ℝ) = 0 :=
  @norm_zero _ (@NormedAddCommGroup.toSeminormedAddCommGroup _
    Matrix.instL2OpNormedAddCommGroup).toSeminormedAddGroup

private lemma frobenius_norm_mul_le_l2_opNorm_mul_frobenius {l' m' n' : ℕ}
    (A : Matrix (Fin l') (Fin m') ℝ) (B : Matrix (Fin m') (Fin n') ℝ) :
    ‖A * B‖ ≤ l2OpNorm A * ‖B‖ := by
  have hop_nn : 0 ≤ l2OpNorm A := l2OpNorm_nonneg A
  have hAB_sq : ‖A * B‖ ^ 2 =
      ∑ j : Fin n', ‖(EuclideanSpace.equiv (Fin l') ℝ).symm
        (A *ᵥ (WithLp.toLp 2 (fun r : Fin m' ↦ B r j)))‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
    · simp only [Real.norm_eq_abs, sq_abs, Real.rpow_two, EuclideanSpace.norm_sq_eq,
        EuclideanSpace.equiv, PiLp.continuousLinearEquiv_symm_apply, Matrix.mul_apply,
        Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm]
    · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
  have hB_sq : ‖B‖ ^ 2 =
      ∑ j : Fin n', ‖(WithLp.toLp 2 (fun r : Fin m' ↦ B r j) : EuclideanSpace ℝ (Fin m'))‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
    · simp only [Real.norm_eq_abs, sq_abs, Real.rpow_two, EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_comm]
    · exact Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
  have hsq : ‖A * B‖ ^ 2 ≤ (l2OpNorm A * ‖B‖) ^ 2 := by
    rw [hAB_sq, mul_pow, hB_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hcol : ‖(EuclideanSpace.equiv (Fin l') ℝ).symm
        (A *ᵥ (WithLp.toLp 2 (fun r : Fin m' ↦ B r j)))‖ ≤
        l2OpNorm A * ‖(WithLp.toLp 2 (fun r : Fin m' ↦ B r j) :
          EuclideanSpace ℝ (Fin m'))‖ :=
      Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 (fun r : Fin m' ↦ B r j))
    calc
      ‖(EuclideanSpace.equiv (Fin l') ℝ).symm
          (A *ᵥ (WithLp.toLp 2 (fun r : Fin m' ↦ B r j)))‖ ^ 2
          ≤ (l2OpNorm A * ‖(WithLp.toLp 2 (fun r : Fin m' ↦ B r j) :
              EuclideanSpace ℝ (Fin m'))‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hcol 2
      _ = l2OpNorm A ^ 2 *
            ‖(WithLp.toLp 2 (fun r : Fin m' ↦ B r j) : EuclideanSpace ℝ (Fin m'))‖ ^ 2 :=
          mul_pow _ _ 2
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hop_nn (norm_nonneg _))).mp hsq

private lemma frobenius_norm_mul_le_frobenius_mul_l2_opNorm {l' m' n' : ℕ}
    (B : Matrix (Fin l') (Fin m') ℝ) (C : Matrix (Fin m') (Fin n') ℝ) :
    ‖B * C‖ ≤ ‖B‖ * l2OpNorm C := by
  have h1 : ‖(B * C)ᵀ‖ ≤ l2OpNorm Cᵀ * ‖Bᵀ‖ := by
    rw [Matrix.transpose_mul]
    exact frobenius_norm_mul_le_l2_opNorm_mul_frobenius Cᵀ Bᵀ
  rw [Matrix.frobenius_norm_transpose, Matrix.frobenius_norm_transpose] at h1
  have hCT : l2OpNorm Cᵀ = l2OpNorm C := by
    simpa only [l2OpNorm, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.l2_opNorm_conjTranspose C
  rw [hCT, mul_comm] at h1
  exact h1

private lemma frobenius_norm_le_sqrt_card_mul_l2_opNorm (p' : ℕ)
    (A : Matrix (Fin p') (Fin p') ℝ) :
    ‖A‖ ≤ Real.sqrt p' * l2OpNorm A := by
  have h1 := frobenius_norm_mul_le_l2_opNorm_mul_frobenius A (1 : Matrix (Fin p') (Fin p') ℝ)
  rw [Matrix.mul_one] at h1
  have hone_sq : ‖(1 : Matrix (Fin p') (Fin p') ℝ)‖ ^ 2 = (p' : ℝ) := by
    have hnn : ‖(1 : Matrix (Fin p') (Fin p') ℝ)‖₊ = NNReal.sqrt p' := by
      simpa using Matrix.frobenius_nnNorm_one (n := Fin p') (α := ℝ)
    calc
      ‖(1 : Matrix (Fin p') (Fin p') ℝ)‖ ^ 2
          = ((‖(1 : Matrix (Fin p') (Fin p') ℝ)‖₊ : ℝ)) ^ 2 := rfl
      _ = ((NNReal.sqrt p' : ℝ)) ^ 2 := by rw [hnn]
      _ = (p' : ℝ) := by exact_mod_cast NNReal.sq_sqrt p'
  have hone : ‖(1 : Matrix (Fin p') (Fin p') ℝ)‖ = Real.sqrt p' := by
    rw [← Real.sqrt_sq (norm_nonneg _), hone_sq]
  rw [hone, mul_comm] at h1
  exact h1

/-- Minimum eigenvalue bound `ψ_min ≤ λ_min(Σ)` for every `Σ ∈ 𝒦` when `[NeZero p]`. -/
theorem minEigenvalue_ge_psiMin_of_mem_unionCovClass [NeZero p] {params : FactorClassParams}
    {models : Fin m → FactorModelSpec p q_max} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S ∈ unionCovClass params models) :
    params.psiMin ≤
      Matrix.IsHermitian.minEigenvalue (posDef_of_mem_unionCovClass hS).isHermitian := by
  have hpos := posDef_of_mem_unionCovClass hS
  have hH := hpos.isHermitian
  obtain ⟨i₀, hi₀⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
  let v : Fin p → ℝ := (hH.eigenvectorBasis i₀).ofLp
  have hv_norm : dotProduct v v = 1 := by
    have h1 := hH.eigenvectorBasis.norm_eq_one i₀
    have hsq : ‖hH.eigenvectorBasis i₀‖ ^ 2 = 1 := by rw [h1, one_pow]
    simpa only [v, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, dotProduct, ← sq] using hsq
  have hv_eig : S *ᵥ v = hH.minEigenvalue • v := by
    rw [← hi₀]
    simpa only [v, RCLike.ofReal_real_eq_id, id_eq] using hH.mulVec_eigenvectorBasis i₀
  have hloew : params.psiMin * dotProduct v v ≤ dotProduct v (S *ᵥ v) := by
    rw [mem_unionCovClass_iff] at hS
    obtain ⟨k, hk⟩ := hS
    exact (dotProduct_bounds_of_mem_covClass hk v).1
  rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_norm, mul_one, mul_one] at hloew
  exact hloew

/-- **Proposition `prop:compact` (uniform inverse operator-norm bound)**:
`‖Σ⁻¹‖_op ≤ ψ_min⁻¹` for every `Σ ∈ 𝒦`. -/
theorem l2_opNorm_inv_le_of_mem_unionCovClass {params : FactorClassParams}
    {models : Fin m → FactorModelSpec p q_max} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S ∈ unionCovClass params models) :
    @Norm.norm _ (@NormedAddCommGroup.toNorm _ Matrix.instL2OpNormedAddCommGroup) S⁻¹ ≤
      params.psiMin⁻¹ := by
  change l2OpNorm S⁻¹ ≤ params.psiMin⁻¹
  cases p with
  | zero =>
    have hzero : S⁻¹ = 0 := Subsingleton.elim _ _
    rw [hzero, l2OpNorm_zero]
    exact inv_nonneg.mpr params.hpsiMin.le
  | succ p' =>
    have hpos := posDef_of_mem_unionCovClass hS
    have heq : l2OpNorm S⁻¹ = (Matrix.IsHermitian.minEigenvalue hpos.isHermitian)⁻¹ :=
      hpos.l2_opNorm_inv_eq_inv_minEigenvalue
    rw [heq]
    exact inv_anti₀ params.hpsiMin (minEigenvalue_ge_psiMin_of_mem_unionCovClass hS)

/-- **Proposition `prop:compact` (uniform inverse Frobenius-norm bound)**:
`‖Σ⁻¹‖_F ≤ √p · ψ_min⁻¹` for every `Σ ∈ 𝒦`. -/
theorem frobenius_norm_inv_le_of_mem_unionCovClass {params : FactorClassParams}
    {models : Fin m → FactorModelSpec p q_max} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S ∈ unionCovClass params models) :
    ‖S⁻¹‖ ≤ Real.sqrt p * params.psiMin⁻¹ := by
  calc
    ‖S⁻¹‖ ≤ Real.sqrt p * l2OpNorm S⁻¹ :=
      frobenius_norm_le_sqrt_card_mul_l2_opNorm p S⁻¹
    _ ≤ Real.sqrt p * params.psiMin⁻¹ :=
      mul_le_mul_of_nonneg_left (l2_opNorm_inv_le_of_mem_unionCovClass hS) (Real.sqrt_nonneg _)

/-- **Proposition `prop:compact` (Lipschitz continuity of matrix inversion on `𝒦`)**:
`‖Σ⁻¹ - Γ⁻¹‖_F ≤ ψ_min⁻² ‖Σ - Γ‖_F` for all `Σ, Γ ∈ 𝒦`. -/
theorem frobenius_norm_inv_sub_inv_le_of_mem_unionCovClass {params : FactorClassParams}
    {models : Fin m → FactorModelSpec p q_max} {S Γ : Matrix (Fin p) (Fin p) ℝ}
    (hS : S ∈ unionCovClass params models) (hΓ : Γ ∈ unionCovClass params models) :
    ‖S⁻¹ - Γ⁻¹‖ ≤ params.psiMin⁻¹ ^ 2 * ‖S - Γ‖ := by
  have hS_unit : IsUnit S := (posDef_of_mem_unionCovClass hS).isUnit
  have hΓ_unit : IsUnit Γ := (posDef_of_mem_unionCovClass hΓ).isUnit
  have hid : S⁻¹ - Γ⁻¹ = S⁻¹ * (Γ - S) * Γ⁻¹ :=
    Matrix.inv_sub_inv_eq hΓ_unit hS_unit
  have hS_inv_op : l2OpNorm S⁻¹ ≤ params.psiMin⁻¹ := l2_opNorm_inv_le_of_mem_unionCovClass hS
  have hΓ_inv_op : l2OpNorm Γ⁻¹ ≤ params.psiMin⁻¹ := l2_opNorm_inv_le_of_mem_unionCovClass hΓ
  rw [hid]
  calc
    ‖S⁻¹ * (Γ - S) * Γ⁻¹‖
        ≤ ‖S⁻¹ * (Γ - S)‖ * l2OpNorm Γ⁻¹ :=
          frobenius_norm_mul_le_frobenius_mul_l2_opNorm (S⁻¹ * (Γ - S)) Γ⁻¹
    _ ≤ (l2OpNorm S⁻¹ * ‖Γ - S‖) * l2OpNorm Γ⁻¹ :=
          mul_le_mul_of_nonneg_right
            (frobenius_norm_mul_le_l2_opNorm_mul_frobenius S⁻¹ (Γ - S))
            (l2OpNorm_nonneg Γ⁻¹)
    _ ≤ (l2OpNorm S⁻¹ * ‖Γ - S‖) * params.psiMin⁻¹ :=
          mul_le_mul_of_nonneg_left hΓ_inv_op
            (mul_nonneg (l2OpNorm_nonneg S⁻¹) (norm_nonneg _))
    _ ≤ (params.psiMin⁻¹ * ‖Γ - S‖) * params.psiMin⁻¹ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hS_inv_op (norm_nonneg _))
            (inv_nonneg.mpr params.hpsiMin.le)
    _ = params.psiMin⁻¹ ^ 2 * ‖S - Γ‖ := by
          rw [norm_sub_rev]
          ring

/-- Bundled `LipschitzOnWith` form of `frobenius_norm_inv_sub_inv_le_of_mem_unionCovClass` on
`𝒦`. -/
theorem lipschitzOnWith_inv_unionCovClass (params : FactorClassParams)
    (models : Fin m → FactorModelSpec p q_max) :
    LipschitzOnWith (Real.toNNReal (params.psiMin⁻¹ ^ 2))
      (fun S : Matrix (Fin p) (Fin p) ℝ ↦ S⁻¹) (unionCovClass params models) := by
  refine LipschitzOnWith.of_dist_le_mul fun S hS Γ hΓ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (sq_nonneg _)]
  exact frobenius_norm_inv_sub_inv_le_of_mem_unionCovClass hS hΓ

/-- Matrix inversion `Σ ↦ Σ⁻¹` is continuous on the positive-definite cone `{Σ | Σ.PosDef}`. -/
theorem continuousOn_inv_of_posDef (p : ℕ) :
    ContinuousOn (fun S : Matrix (Fin p) (Fin p) ℝ ↦ S⁻¹)
      {S : Matrix (Fin p) (Fin p) ℝ | S.PosDef} := by
  have hdet : Continuous (fun S : Matrix (Fin p) (Fin p) ℝ ↦ S.det) :=
    Continuous.matrix_det continuous_id
  have hadj : Continuous (fun S : Matrix (Fin p) (Fin p) ℝ ↦ S.adjugate) :=
    Continuous.matrix_adjugate continuous_id
  have hinv_det : ContinuousOn (fun S : Matrix (Fin p) (Fin p) ℝ ↦ (S.det)⁻¹)
      {S : Matrix (Fin p) (Fin p) ℝ | S.PosDef} :=
    hdet.continuousOn.inv₀ fun S (hS : S.PosDef) ↦ hS.det_pos.ne'
  have hcongr : Set.EqOn (fun S : Matrix (Fin p) (Fin p) ℝ ↦ S⁻¹)
      (fun S : Matrix (Fin p) (Fin p) ℝ ↦ (S.det)⁻¹ • S.adjugate)
      {S : Matrix (Fin p) (Fin p) ℝ | S.PosDef} := by
    intro S _
    dsimp only
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
  exact (hinv_det.smul hadj.continuousOn).congr hcongr

end InverseBoundsAndLipschitz

/-! ### 4. Continuity of Likelihood & Population Criteria and Compactness of `𝒢_k` -/

section ContinuityAndPseudoTrue

variable {Ω : Type*} {p q_max m : ℕ}

private lemma continuousOn_log_det_posDef (p : ℕ) :
    ContinuousOn (fun S : Matrix (Fin p) (Fin p) ℝ ↦ Real.log S.det)
      {S : Matrix (Fin p) (Fin p) ℝ | S.PosDef} := by
  have hdet : Continuous (fun S : Matrix (Fin p) (Fin p) ℝ ↦ S.det) :=
    Continuous.matrix_det continuous_id
  exact hdet.continuousOn.log fun S (hS : S.PosDef) ↦ hS.det_pos.ne'

private lemma continuous_quadForm_matrix (v : Fin p → ℝ) :
    Continuous (fun M : Matrix (Fin p) (Fin p) ℝ ↦ dotProduct v (M *ᵥ v)) := by
  simp only [dotProduct, Matrix.mulVec]
  refine continuous_finset_sum Finset.univ fun i _ ↦ ?_
  refine continuous_const.mul (continuous_finset_sum Finset.univ fun j _ ↦ ?_)
  exact (continuous_entry i j).mul continuous_const

private lemma continuous_trace_mul_left (A : Matrix (Fin p) (Fin p) ℝ) :
    Continuous (fun M : Matrix (Fin p) (Fin p) ℝ ↦ (A * M).trace) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine continuous_finset_sum Finset.univ fun i _ ↦ ?_
  refine continuous_finset_sum Finset.univ fun j _ ↦ ?_
  exact continuous_const.mul (continuous_entry j i)

/-- For fixed observations and mean vector, `Σ ↦ ℓ_n(μ, Σ)` is continuous on `𝕊_{++}^p`. -/
theorem continuousOn_gaussianLogLik (X : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (n : ℕ) (ω : Ω)
    (μ : EuclideanSpace ℝ (Fin p)) :
    ContinuousOn (fun S ↦ gaussianLogLik X n ω μ S)
      {S : Matrix (Fin p) (Fin p) ℝ | S.PosDef} := by
  have hfun : (fun S ↦ gaussianLogLik X n ω μ S) =
      fun S ↦ -((n : ℝ) / 2) * Real.log S.det -
        (1 / 2) * ∑ t ∈ Finset.range n,
          dotProduct (X t ω - μ).ofLp (S⁻¹ *ᵥ (X t ω - μ).ofLp) := by
    ext S
    exact gaussianLogLik_def X n ω μ S
  rw [hfun]
  refine (continuousOn_const.mul (continuousOn_log_det_posDef p)).sub ?_
  refine continuousOn_const.mul (continuousOn_finset_sum _ fun t _ ↦ ?_)
  exact (continuous_quadForm_matrix (X t ω - μ).ofLp).comp_continuousOn
    (continuousOn_inv_of_posDef p)

/-- For fixed observations and covariance matrix, `μ ↦ ℓ_n(μ, Σ)` is continuous on `ℝ^p`. -/
theorem continuous_gaussianLogLik_mean (X : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (n : ℕ) (ω : Ω)
    (S : Matrix (Fin p) (Fin p) ℝ) :
    Continuous (fun μ ↦ gaussianLogLik X n ω μ S) := by
  have hfun : (fun μ ↦ gaussianLogLik X n ω μ S) =
      fun μ ↦ -((n : ℝ) / 2) * Real.log S.det -
        (1 / 2) * ∑ t ∈ Finset.range n,
          dotProduct (X t ω - μ).ofLp (S⁻¹ *ᵥ (X t ω - μ).ofLp) := by
    ext μ
    exact gaussianLogLik_def X n ω μ S
  rw [hfun]
  refine continuous_const.sub (continuous_const.mul (continuous_finset_sum _ fun t _ ↦ ?_))
  have hv : Continuous (fun μ : EuclideanSpace ℝ (Fin p) ↦ (X t ω - μ).ofLp) :=
    (EuclideanSpace.equiv (Fin p) ℝ).continuous.comp (continuous_const.sub continuous_id)
  simp only [dotProduct, Matrix.mulVec]
  refine continuous_finset_sum Finset.univ fun i _ ↦ ?_
  refine ((continuous_apply i).comp hv).mul (continuous_finset_sum Finset.univ fun j _ ↦ ?_)
  exact continuous_const.mul ((continuous_apply j).comp hv)

/-- **Proposition `prop:profile` (continuity of profiled log-likelihood)**:
`Σ ↦ ℓ̃_n(Σ)` is continuous on `𝕊_{++}^p`. -/
theorem continuousOn_profiledLogLik (X : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (n : ℕ) (ω : Ω) :
    ContinuousOn (profiledLogLik X n ω) {S : Matrix (Fin p) (Fin p) ℝ | S.PosDef} := by
  have hfun : profiledLogLik X n ω =
      fun S ↦ -((n : ℝ) / 2) * (Real.log S.det + (sampleCov X n ω * S⁻¹).trace) := by
    ext S
    exact profiledLogLik_def X n ω S
  rw [hfun]
  refine continuousOn_const.mul ((continuousOn_log_det_posDef p).add ?_)
  exact (continuous_trace_mul_left (sampleCov X n ω)).comp_continuousOn
    (continuousOn_inv_of_posDef p)

/-- The image of `ℱ_k` under `ℓ̃_n` is bounded above. -/
theorem bddAbove_image_profiledLogLik (params : FactorClassParams)
    (spec : FactorModelSpec p q_max) (X : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (n : ℕ) (ω : Ω) :
    BddAbove (profiledLogLik X n ω '' covClass params spec) :=
  (isCompact_covClass params spec).bddAbove_image
    ((continuousOn_profiledLogLik X n ω).mono (covClass_subset_posDef params spec))

/-- **Proposition `prop:profile` (attainment of `T_{k,n}`)**:
For every candidate model `k`, the supremum `T_{k,n} = sup_{Σ ∈ ℱ_k} ℓ̃_n(Σ)` is attained at
some `Σ̂_{k,n} ∈ ℱ_k`. -/
theorem exists_isMaxOn_profiledLogLik (params : FactorClassParams)
    (models : Fin m → FactorModelSpec p q_max) (X : ℕ → Ω → EuclideanSpace ℝ (Fin p))
    (k : Fin m) (n : ℕ) (ω : Ω) :
    ∃ S ∈ covClass params (models k),
      IsMaxOn (profiledLogLik X n ω) (covClass params (models k)) S ∧
      profiledLogLik X n ω S = maxProfiledLogLik params models X k n ω := by
  have hcomp := isCompact_covClass params (models k)
  have hne := covClass_nonempty params (models k)
  have hcont : ContinuousOn (profiledLogLik X n ω) (covClass params (models k)) :=
    (continuousOn_profiledLogLik X n ω).mono (covClass_subset_posDef params (models k))
  obtain ⟨S, hS, hmax⟩ := hcomp.exists_isMaxOn hne hcont
  refine ⟨S, hS, hmax, ?_⟩
  rw [maxProfiledLogLik_def]
  refine le_antisymm ?_ ?_
  · exact le_csSup (hcomp.bddAbove_image hcont) (Set.mem_image_of_mem _ hS)
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨Γ, hΓ, rfl⟩
    exact hmax hΓ

/-- **Section 2.4 (continuity of population criterion)**:
`Σ ↦ Q(Σ)` is continuous on `𝕊_{++}^p`. -/
theorem continuousOn_popCriterion (S₀ : Matrix (Fin p) (Fin p) ℝ) :
    ContinuousOn (popCriterion S₀) {S : Matrix (Fin p) (Fin p) ℝ | S.PosDef} := by
  have hfun : popCriterion S₀ =
      fun S ↦ -(1 / 2) * (Real.log S.det + (S₀ * S⁻¹).trace) := by
    ext S
    exact popCriterion_def S₀ S
  rw [hfun]
  refine continuousOn_const.mul ((continuousOn_log_det_posDef p).add ?_)
  exact (continuous_trace_mul_left S₀).comp_continuousOn (continuousOn_inv_of_posDef p)

/-- The image of `ℱ_k` under `Q` is bounded above. -/
theorem bddAbove_image_popCriterion (params : FactorClassParams)
    (spec : FactorModelSpec p q_max) (S₀ : Matrix (Fin p) (Fin p) ℝ) :
    BddAbove (popCriterion S₀ '' covClass params spec) :=
  (isCompact_covClass params spec).bddAbove_image
    ((continuousOn_popCriterion S₀).mono (covClass_subset_posDef params spec))

/-- **Section 2.4 (nonemptiness of pseudo-true covariance set)**:
For every candidate model `k`, `𝒢_k = arg max_{Σ ∈ ℱ_k} Q(Σ)` is nonempty. -/
theorem pseudoTrueSet_nonempty (params : FactorClassParams)
    (models : Fin m → FactorModelSpec p q_max) (S₀ : Matrix (Fin p) (Fin p) ℝ) (k : Fin m) :
    (pseudoTrueSet params models S₀ k).Nonempty := by
  have hcomp := isCompact_covClass params (models k)
  have hne := covClass_nonempty params (models k)
  have hcont : ContinuousOn (popCriterion S₀) (covClass params (models k)) :=
    (continuousOn_popCriterion S₀).mono (covClass_subset_posDef params (models k))
  obtain ⟨S, hS, hmax⟩ := hcomp.exists_isMaxOn hne hcont
  refine ⟨S, ?_⟩
  rw [mem_pseudoTrueSet_iff]
  refine ⟨hS, le_antisymm ?_ ?_⟩
  · rw [pseudoTrueValue_def]
    exact le_csSup (hcomp.bddAbove_image hcont) (Set.mem_image_of_mem _ hS)
  · rw [pseudoTrueValue_def]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨Γ, hΓ, rfl⟩
    exact hmax hΓ

/-- **Section 2.4 (compactness of pseudo-true covariance set)**:
For every candidate model `k`, `𝒢_k` is compact. -/
theorem isCompact_pseudoTrueSet (params : FactorClassParams)
    (models : Fin m → FactorModelSpec p q_max) (S₀ : Matrix (Fin p) (Fin p) ℝ) (k : Fin m) :
    IsCompact (pseudoTrueSet params models S₀ k) := by
  have hcomp := isCompact_covClass params (models k)
  have hcont : ContinuousOn (popCriterion S₀) (covClass params (models k)) :=
    (continuousOn_popCriterion S₀).mono (covClass_subset_posDef params (models k))
  have heq : pseudoTrueSet params models S₀ k =
      covClass params (models k) ∩
        popCriterion S₀ ⁻¹' {pseudoTrueValue params models S₀ k} := by
    ext S
    simp
  rw [heq]
  refine IsCompact.of_isClosed_subset hcomp ?_ Set.inter_subset_left
  exact hcont.preimage_isClosed_of_isClosed hcomp.isClosed isClosed_singleton

end ContinuityAndPseudoTrue

end Papers.arxiv_2604_07998
