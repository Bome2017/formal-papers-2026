module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ohad Sheelo, Tal Golan, Ari Pakman,
   "Gaussian BROJA Partial Information Decomposition in Closed Form", arXiv:2610.13464 (v1),
   https://arxiv.org/abs/2610.13464. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13464.GaussianGarbling
public import Papers.arxiv_2610_13464.InformationLowerBound
public import Papers.arxiv_2610_13464.MaxDetOptimizer

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Closed-Form Gaussian BROJA Partial Information Decomposition

This module formalizes Section 2 (`sec:background`, `d_M = 1` minimum-mutual-information reduction,
Equations (11)–(15)), Section 4.2 (`subsec:lower-bound`, Proposition 2 `prop:broja-lower-bound`,
and Appendix C.1 `supp:proof-broja-lower-bound`), Section 4.3 (`subsec:achievability`, Theorem 1
`thm:gaussian-broja`, Corollary 1 `supp:corollary 1`, and Remark 1 `rem:blackwell`), and
Appendix C.2 (`supp:proof-full-pid`) of `arXiv:2610.13464v1`:

1. **Proposition 2 (`prop:broja-lower-bound`, `brojaUnionInfo_ge`)**:
   for every unrestricted compatible coupling `Q ∈ Δ(P)` of nondegenerate Gaussian target–source
   marginals `(M, X)` and `(M, Y)`, `I_Q(M; X, Y) ≥ (1/2) log_2 (det S_M / det Γ^\star)`, and hence
   `I_∪^{BROJA}(M; X, Y) ≥ (1/2) log_2 (det S_M / det Γ^\star)`.
2. **Optimal Gaussian experiment `Z^\star` (`eq:J-star`, `eq:Z-star`, `eq:Z-star-posterior`)**:
   constructing `J^\star = (Γ^\star)⁻¹ - S_M⁻¹ ⪰ 0` (`optInfoMatrix`, `posSemidef_optInfoMatrix`)
   and `H_{Z^\star} = (J^\star)^{1/2}` (`optExperimentGain`), and proving
   `Cov(M | Z^\star) = Γ^\star` (`gaussianCondCov_optExperiment`) and
   `I_2(M; Z^\star) = (1/2) log_2 (det S_M / det Γ^\star)` (`mutualInfoBase_optExperiment`).
3. **Theorem 1 (`thm:gaussian-broja`, `gaussian_broja_pid`)**:
   attaining the lower bound via a compatible jointly Gaussian coupling `Q^\star ∈ Δ_G(P)`
   (`exists_attaining_compatibleGaussianCoupling`, `brojaUnionInfo_eq_closedForm`,
   `brojaUnionInfo_eq_inf_gaussianCouplings`), and deriving the exact generalized-eigenvalue
   formulas
   `UI_X^{BROJA} = (1/2) ∑ i, max(log_2 λ_i, 0)` (`brojaUniqueInfoX_eq_closedForm`) and
   `UI_Y^{BROJA} = (1/2) ∑ i, max(-log_2 λ_i, 0)` (`brojaUniqueInfoY_eq_closedForm`).
4. **Scalar-target (`d_M = 1`) MMI reduction (`gaussian_broja_mmi_of_unique`)**:
   when `[Unique ιM]`, `RI^{BROJA} = min(I(M; X), I(M; Y))`,
   `UI_X^{BROJA} = max(I(M; X) - I(M; Y), 0)`, `UI_Y^{BROJA} = max(I(M; Y) - I(M; X), 0)`,
   and at least one source has zero unique information (`sec:background`, Equations (11)–(12)).
5. **Corollary 1 (`supp:corollary 1`, Appendix C.2 `supp:proof-full-pid`)**:
   closed-form BROJA redundancy (`brojaRedundancy_eq_closedForm`) and, for a nondegenerate jointly
   Gaussian triple `(M, X, Y)`, closed-form BROJA synergy (`brojaSynergy_eq_closedForm`,
   `gaussian_broja_full_pid`).
6. **Remark 1 (`rem:blackwell`, Blackwell optimality of `Z^\star`)**:
   among all linear-Gaussian experiments `Z` dominating both `X` and `Y` in posterior covariance
   (`Γ_Z ≤ Γ_X` and `Γ_Z ≤ Γ_Y`), `Z^\star` minimizes `I_2(M; Z)`
   (`optExperiment_blackwell_minimal`).

## Main declarations

* `brojaUnionInfo_ge` (Proposition 2 `prop:broja-lower-bound`).
* `optInfoMatrix`, `optInfoMatrix_def`, `posSemidef_optInfoMatrix`, `optExperimentGain`,
  `optExperimentGain_def`, `gaussianCondCov_optExperiment`, `mutualInfoBase_optExperiment`.
* `exists_attaining_compatibleGaussianCoupling`, `brojaUnionInfo_eq_closedForm`,
  `brojaUnionInfo_eq_inf_gaussianCouplings`, `brojaUniqueInfoX_eq_closedForm`,
  `brojaUniqueInfoY_eq_closedForm`, `gaussian_broja_pid` (Theorem 1 `thm:gaussian-broja`).
* `gaussian_broja_mmi_of_unique` (`d_M = 1` scalar MMI reduction).
* `brojaRedundancy_eq_closedForm`, `brojaSynergy_eq_closedForm`, `gaussian_broja_full_pid`
  (Corollary 1 `supp:corollary 1`).
* `optExperiment_blackwell_minimal` (Remark 1 `rem:blackwell`).

## Source correspondence

Formalizes Section 2 (`sec:background`, Equations (11)–(15)), Section 4.2 (`subsec:lower-bound`,
`prop:broja-lower-bound`, `eq:broja-lower-bound`), Section 4.3 (`subsec:achievability`,
`thm:gaussian-broja`, `eq:main-union`–`eq:main-ui-y`, Equations (57)–(78), `supp:corollary 1`,
`rem:blackwell`), Appendix C.1 (`supp:proof-broja-lower-bound`), and Appendix C.2
(`supp:proof-full-pid`) of Ohad Sheelo, Tal Golan, and Ari Pakman, "Gaussian BROJA Partial
Information Decomposition in Closed Form" (`arXiv:2610.13464v1`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Matrix Set
open scoped ENNReal NNReal MatrixOrder

namespace Papers.arxiv_2610_13464

section ClosedFormGaussianPid

/-! ### 1. Gaussian Marginal Properties and Proposition 2 (BROJA Union Information Lower Bound) -/

private lemma hasLaw_sumEquivProd_pair {ιM ιA : Type*}
    [Fintype ιM] [Fintype ιA] [DecidableEq ιM] [DecidableEq ιA]
    (μ : EuclideanSpace ℝ (ιM ⊕ ιA)) (S : Matrix (ιM ⊕ ιA) (ιM ⊕ ιA) ℝ) :
    let P := (multivariateGaussian μ S).map EuclideanSpace.sumEquivProd
    HasLaw (fun p : EuclideanSpace ℝ ιM × EuclideanSpace ℝ ιA ↦
        EuclideanSpace.sumEquivProd.symm (p.1, p.2))
      (multivariateGaussian μ S) P := by
  intro P
  refine ⟨EuclideanSpace.sumEquivProd.symm.continuous.measurable.aemeasurable, ?_⟩
  dsimp only [P]
  rw [Measure.map_map EuclideanSpace.sumEquivProd.symm.continuous.measurable
    EuclideanSpace.sumEquivProd.continuous.measurable]
  have hid : (fun p : EuclideanSpace ℝ ιM × EuclideanSpace ℝ ιA ↦
      EuclideanSpace.sumEquivProd.symm (p.1, p.2)) ∘ EuclideanSpace.sumEquivProd = id := by
    ext x (i | i) <;> simp
  rw [hid, Measure.map_id]

private lemma isProbabilityMeasure_map_sumEquivProd {ιM ιA : Type*}
    [Fintype ιM] [Fintype ιA] [DecidableEq ιM] [DecidableEq ιA]
    (μ : EuclideanSpace ℝ (ιM ⊕ ιA)) (S : Matrix (ιM ⊕ ιA) (ιM ⊕ ιA) ℝ) :
    IsProbabilityMeasure ((multivariateGaussian μ S).map EuclideanSpace.sumEquivProd) :=
  ⟨by rw [Measure.map_apply EuclideanSpace.sumEquivProd.continuous.measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

private lemma mutualInfoBase_gaussian_marginal {ιM ιA : Type*}
    [Fintype ιM] [Fintype ιA] [DecidableEq ιM] [DecidableEq ιA]
    (μ : EuclideanSpace ℝ (ιM ⊕ ιA)) {S : Matrix (ιM ⊕ ιA) (ιM ⊕ ιA) ℝ} (hS : S.PosDef) :
    let P := (multivariateGaussian μ S).map EuclideanSpace.sumEquivProd
    let S_M := S.submatrix Sum.inl Sum.inl
    let Γ_A := S.gaussianCondCov
    Γ_A.PosDef ∧
      avgPostCov Prod.fst Prod.snd P = Γ_A ∧
      mutualInfoBase 2 Prod.fst Prod.snd P =
        (((2 : ℝ)⁻¹ * Real.logb 2 (S_M.det / Γ_A.det) : ℝ) : EReal) := by
  intro P S_M Γ_A
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_map_sumEquivProd μ S
  exact avgPostCov_and_mutualInfoBase_of_joint_multivariateGaussian 2 measurable_snd μ S hS
    (hasLaw_sumEquivProd_pair μ S)

private lemma condKernel_integral_congr {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {ρ₁ ρ₂ : Measure (α × β)} [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
    (hρ : ρ₁ = ρ₂) (f : Measure β → ℝ) :
    ∫ a, f (ρ₁.condKernel a) ∂ρ₁.fst = ∫ a, f (ρ₂.condKernel a) ∂ρ₂.fst := by
  subst hρ; rfl

private lemma avgPostCov_map_pair {Ω αA : Type*}
    [MeasurableSpace Ω] [MeasurableSpace αA]
    {ιM : Type*} [Fintype ιM]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → EuclideanSpace ℝ ιM} (hM : MemLp M 2 P)
    {A : Ω → αA} (hA : Measurable A) :
    avgPostCov M A P = avgPostCov Prod.fst Prod.snd (P.map fun ω ↦ (M ω, A ω)) := by
  have hMA_ae : AEMeasurable (fun ω ↦ (M ω, A ω)) P := hM.aemeasurable.prodMk hA.aemeasurable
  let P_MA := P.map fun ω ↦ (M ω, A ω)
  have _ : IsProbabilityMeasure P_MA :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hMA_ae MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hfst_mem : MemLp Prod.fst 2 P_MA :=
    (memLp_map_measure_iff measurable_fst.aestronglyMeasurable hMA_ae).2 hM
  have hswap : P.map (fun ω ↦ (A ω, M ω)) = P_MA.map (fun p ↦ (p.2, p.1)) := by
    dsimp only [P_MA]
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_snd.prodMk measurable_fst).aemeasurable
      hMA_ae]
    rfl
  ext i j
  exact (avgPostCov_eq_integral_covMatrix_condKernel hM hA i j).trans
    ((condKernel_integral_congr hswap fun μ ↦ TauCeti.covMatrix μ i j).trans
      (avgPostCov_eq_integral_covMatrix_condKernel hfst_mem measurable_snd i j).symm)

/-- **Proposition 2 (`prop:broja-lower-bound`, BROJA union information lower bound)**:
under Assumption 1 (`ass:gaussian-marginals`), for any nondegenerate Gaussian target–source
marginals `P_MX` and `P_MY` sharing the target marginal `(μ_M, S_M)`,
`I_∪^{BROJA}(M; X, Y) ≥ (1/2) log_2 (det S_M / det Γ^\star)`. -/
theorem brojaUnionInfo_ge {ιM ιX ιY : Type*}
    [Fintype ιM] [Fintype ιX] [Fintype ιY]
    [DecidableEq ιM] [DecidableEq ιX] [DecidableEq ιY]
    (μ_MX : EuclideanSpace ℝ (ιM ⊕ ιX)) {S_MX : Matrix (ιM ⊕ ιX) (ιM ⊕ ιX) ℝ} (hS_MX : S_MX.PosDef)
    (μ_MY : EuclideanSpace ℝ (ιM ⊕ ιY)) {S_MY : Matrix (ιM ⊕ ιY) (ιM ⊕ ιY) ℝ}
    (hS_MY : S_MY.PosDef) :
    (((2 : ℝ)⁻¹ * Real.logb 2 ((S_MX.submatrix Sum.inl Sum.inl).det /
        (optPostCov S_MX.gaussianCondCov S_MY.gaussianCondCov
          hS_MY.gaussianCondCov.isHermitian).det) : ℝ) : EReal) ≤
      brojaUnionInfo
        ((multivariateGaussian μ_MX S_MX).map EuclideanSpace.sumEquivProd)
        ((multivariateGaussian μ_MY S_MY).map EuclideanSpace.sumEquivProd) := by
  let P_MX := (multivariateGaussian μ_MX S_MX).map EuclideanSpace.sumEquivProd
  let P_MY := (multivariateGaussian μ_MY S_MY).map EuclideanSpace.sumEquivProd
  let S_M := S_MX.submatrix Sum.inl Sum.inl
  let Γ_X := S_MX.gaussianCondCov
  let Γ_Y := S_MY.gaussianCondCov
  let Γ_star := optPostCov Γ_X Γ_Y hS_MY.gaussianCondCov.isHermitian
  have _ : IsProbabilityMeasure P_MX := isProbabilityMeasure_map_sumEquivProd μ_MX S_MX
  have _ : IsProbabilityMeasure P_MY := isProbabilityMeasure_map_sumEquivProd μ_MY S_MY
  have hS_M : S_M.PosDef := hS_MX.submatrix Sum.inl_injective
  obtain ⟨hΓ_X, hcov_X, _⟩ := mutualInfoBase_gaussian_marginal μ_MX hS_MX
  obtain ⟨hΓ_Y, hcov_Y, _⟩ := mutualInfoBase_gaussian_marginal μ_MY hS_MY
  rw [brojaUnionInfo_def]
  refine le_iInf₂ fun Q hQ ↦ ?_
  have _ : IsProbabilityMeasure Q := isProbabilityMeasure_of_mem_compatibleCouplings hQ
  obtain ⟨hQ_MX, hQ_MY⟩ := (compatibleCouplings_mem_iff P_MX P_MY Q).mp hQ
  have hM_law : HasLaw Prod.fst (multivariateGaussian (EuclideanSpace.sumEquivProd μ_MX).1 S_M)
      Q := by
    refine ⟨measurable_fst.aemeasurable, ?_⟩
    have h1 : Q.map Prod.fst = P_MX.map Prod.fst := by
      rw [← hQ_MX, Measure.map_map measurable_fst (by fun_prop)]
      rfl
    rw [h1]
    dsimp only [P_MX]
    rw [Measure.map_map measurable_fst EuclideanSpace.sumEquivProd.continuous.measurable]
    have hcomp : Prod.fst ∘ (EuclideanSpace.sumEquivProd :
        EuclideanSpace ℝ (ιM ⊕ ιX) → EuclideanSpace ℝ ιM × EuclideanSpace ℝ ιX) =
        fun x ↦ WithLp.toLp 2 fun k ↦ x (Sum.inl k) := by
      ext x i; rfl
    rw [hcomp, TauCeti.Probability.map_comp_multivariateGaussian μ_MX hS_MX.posSemidef Sum.inl]
    rfl
  have hM_mem : MemLp Prod.fst 2 Q :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).1
      (hM_law.map_eq ▸ IsGaussian.memLp_two_id)
  -- Markov chains M - (X,Y) - X and M - (X,Y) - Y via coordinate projections
  have hci_X : Prod.fst ⟂ᵢ[Prod.snd, measurable_snd; Q]
      (Prod.fst ∘ Prod.snd : EuclideanSpace ℝ ιM × EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιY →
        EuclideanSpace ℝ ιX) :=
    condIndepFun_of_comp measurable_fst measurable_snd measurable_fst
  have hci_Y : Prod.fst ⟂ᵢ[Prod.snd, measurable_snd; Q]
      (Prod.snd ∘ Prod.snd : EuclideanSpace ℝ ιM × EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιY →
        EuclideanSpace ℝ ιY) :=
    condIndepFun_of_comp measurable_fst measurable_snd measurable_snd
  have hle_X : avgPostCov Prod.fst Prod.snd Q ≤ Γ_X := by
    calc avgPostCov Prod.fst Prod.snd Q
        ≤ avgPostCov Prod.fst (fun q ↦ q.2.1) Q :=
          avgPostCov_le_of_condIndepFun hM_mem measurable_snd (by fun_prop) hci_X
      _ = avgPostCov Prod.fst Prod.snd (Q.map fun q ↦ (q.1, q.2.1)) :=
          avgPostCov_map_pair hM_mem (by fun_prop)
      _ = Γ_X := by rw [hQ_MX, hcov_X]
  have hle_Y : avgPostCov Prod.fst Prod.snd Q ≤ Γ_Y := by
    calc avgPostCov Prod.fst Prod.snd Q
        ≤ avgPostCov Prod.fst (fun q ↦ q.2.2) Q :=
          avgPostCov_le_of_condIndepFun hM_mem measurable_snd (by fun_prop) hci_Y
      _ = avgPostCov Prod.fst Prod.snd (Q.map fun q ↦ (q.1, q.2.2)) :=
          avgPostCov_map_pair hM_mem (by fun_prop)
      _ = Γ_Y := by rw [hQ_MY, hcov_Y]
  by_cases hpd : (avgPostCov Prod.fst Prod.snd Q).PosDef
  · have hmem : avgPostCov Prod.fst Prod.snd Q ∈ feasiblePostCovs Γ_X Γ_Y :=
      (feasiblePostCovs_mem_iff _ _ _).mpr ⟨hpd, hle_X, hle_Y⟩
    have hdet_le : (avgPostCov Prod.fst Prod.snd Q).det ≤ Γ_star.det :=
      det_le_det_optPostCov_of_mem_feasiblePostCovs hΓ_X hΓ_Y hmem
    have hΓ_star_pd : Γ_star.PosDef := posDef_optPostCov hΓ_X hΓ_Y
    have hdiv_le : S_M.det / Γ_star.det ≤ S_M.det / (avgPostCov Prod.fst Prod.snd Q).det :=
      div_le_div_of_nonneg_left hS_M.det_pos.le hpd.det_pos hdet_le
    have hlog_le : (2 : ℝ)⁻¹ * Real.logb 2 (S_M.det / Γ_star.det) ≤
        (2 : ℝ)⁻¹ * Real.logb 2 (S_M.det / (avgPostCov Prod.fst Prod.snd Q).det) :=
      mul_le_mul_of_nonneg_left
        (Real.logb_le_logb_of_le one_lt_two (div_pos hS_M.det_pos hΓ_star_pd.det_pos) hdiv_le)
        (by positivity)
    exact (EReal.coe_le_coe_iff.mpr hlog_le).trans
      (mutualInfoBase_ge_of_hasLaw_multivariateGaussian one_lt_two hM_law hS_M measurable_snd hpd)
  · rw [mutualInfoBase_eq_top_of_not_posDef_avgPostCov one_lt_two hM_law hS_M measurable_snd hpd]
    exact le_top

/-! ### 2. Optimal Gaussian Experiment `Z^\star` (`eq:J-star`, `eq:Z-star`) -/

/-- Precision-increment matrix `J^\star := (Γ^\star)⁻¹ - S_M⁻¹` (`eq:J-star`). -/
def optInfoMatrix {ιM : Type*} [Fintype ιM] [DecidableEq ιM]
    (S_M Γ_X Γ_Y : Matrix ιM ιM ℝ) (hY : Γ_Y.IsHermitian) : Matrix ιM ιM ℝ :=
  (optPostCov Γ_X Γ_Y hY)⁻¹ - S_M⁻¹

/-- Definitional unfolding of `optInfoMatrix`. -/
theorem optInfoMatrix_def {ιM : Type*} [Fintype ιM] [DecidableEq ιM]
    (S_M Γ_X Γ_Y : Matrix ιM ιM ℝ) (hY : Γ_Y.IsHermitian) :
    optInfoMatrix S_M Γ_X Γ_Y hY = (optPostCov Γ_X Γ_Y hY)⁻¹ - S_M⁻¹ := by
  rfl

/-- `J^\star = (Γ^\star)⁻¹ - S_M⁻¹` is positive semidefinite because `0 ≺ Γ^\star ≤ Γ_X ≤ S_M`. -/
theorem posSemidef_optInfoMatrix {ιM ιX : Type*}
    [Fintype ιM] [Fintype ιX] [DecidableEq ιM] [DecidableEq ιX]
    {S_MX : Matrix (ιM ⊕ ιX) (ιM ⊕ ιX) ℝ} (hS_MX : S_MX.PosDef)
    {Γ_Y : Matrix ιM ιM ℝ} (hΓ_Y : Γ_Y.PosDef) :
    (optInfoMatrix (S_MX.submatrix Sum.inl Sum.inl) S_MX.gaussianCondCov Γ_Y
      hΓ_Y.isHermitian).PosSemidef := by
  let S_M := S_MX.submatrix Sum.inl Sum.inl
  let Γ_X := S_MX.gaussianCondCov
  have hΓ_X : Γ_X.PosDef := hS_MX.gaussianCondCov
  have hΓ_star : (optPostCov Γ_X Γ_Y hΓ_Y.isHermitian).PosDef := posDef_optPostCov hΓ_X hΓ_Y
  have hΓ_X_le_SM : Γ_X ≤ S_M :=
    gaussianCondCov_le_submatrix hS_MX.isHermitian (hS_MX.submatrix Sum.inr_injective)
  have hle : optPostCov Γ_X Γ_Y hΓ_Y.isHermitian ≤ S_M :=
    (optPostCov_le_left hΓ_X hΓ_Y.isHermitian).trans hΓ_X_le_SM
  have hinv_le : S_M⁻¹ ≤ (optPostCov Γ_X Γ_Y hΓ_Y.isHermitian)⁻¹ :=
    hΓ_star.inv_le_inv hle
  exact posSemidef_sub_of_le hinv_le

/-- Gain matrix `H_{Z^\star} := (J^\star)^{1/2}` of the optimal Gaussian experiment `Z^\star`
(`eq:Z-star`). -/
def optExperimentGain {ιM : Type*} [Fintype ιM] [DecidableEq ιM]
    (S_M Γ_X Γ_Y : Matrix ιM ιM ℝ) (hY : Γ_Y.IsHermitian) : Matrix ιM ιM ℝ :=
  CFC.sqrt (optInfoMatrix S_M Γ_X Γ_Y hY)

/-- Definitional unfolding of `optExperimentGain`. -/
theorem optExperimentGain_def {ιM : Type*} [Fintype ιM] [DecidableEq ιM]
    (S_M Γ_X Γ_Y : Matrix ιM ιM ℝ) (hY : Γ_Y.IsHermitian) :
    optExperimentGain S_M Γ_X Γ_Y hY = CFC.sqrt (optInfoMatrix S_M Γ_X Γ_Y hY) := by
  rfl

/-- Posterior covariance of `M` given `Z^\star` (`eq:Z-star-posterior`):
`Cov(M | Z^\star) = Γ^\star`. -/
theorem gaussianCondCov_optExperiment {ιM ιX : Type*}
    [Fintype ιM] [Fintype ιX] [DecidableEq ιM] [DecidableEq ιX]
    {S_MX : Matrix (ιM ⊕ ιX) (ιM ⊕ ιX) ℝ} (hS_MX : S_MX.PosDef)
    {Γ_Y : Matrix ιM ιM ℝ} (hΓ_Y : Γ_Y.PosDef) :
    let S_M := S_MX.submatrix Sum.inl Sum.inl
    let Γ_X := S_MX.gaussianCondCov
    let H_Z := optExperimentGain S_M Γ_X Γ_Y hΓ_Y.isHermitian
    (linearChannelJointCov S_M H_Z 1).gaussianCondCov =
      optPostCov Γ_X Γ_Y hΓ_Y.isHermitian := by
  intro S_M Γ_X H_Z
  have hS_M : S_M.PosDef := hS_MX.submatrix Sum.inl_injective
  have hΓ_X : Γ_X.PosDef := hS_MX.gaussianCondCov
  have hΓ_star : (optPostCov Γ_X Γ_Y hΓ_Y.isHermitian).PosDef := posDef_optPostCov hΓ_X hΓ_Y
  have hJ_psd : (optInfoMatrix S_M Γ_X Γ_Y hΓ_Y.isHermitian).PosSemidef :=
    posSemidef_optInfoMatrix hS_MX hΓ_Y
  obtain ⟨hcond_pd, hcond_inv⟩ :=
    inv_gaussianCondCov_linearChannelJointCov hS_M Matrix.PosDef.one H_Z
  have hHT : H_Zᵀ = H_Z := by
    dsimp only [H_Z]
    rw [optExperimentGain_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
  have hHH : H_Zᵀ * (1 : Matrix ιM ιM ℝ)⁻¹ * H_Z = optInfoMatrix S_M Γ_X Γ_Y hΓ_Y.isHermitian := by
    rw [inv_one, Matrix.mul_one, hHT]
    exact CFC.sqrt_mul_sqrt_self _ hJ_psd.nonneg
  have hinv_eq : (linearChannelJointCov S_M H_Z 1).gaussianCondCov⁻¹ =
      (optPostCov Γ_X Γ_Y hΓ_Y.isHermitian)⁻¹ := by
    rw [hcond_inv, hHH, optInfoMatrix_def, add_sub_cancel]
  calc (linearChannelJointCov S_M H_Z 1).gaussianCondCov
      = ((linearChannelJointCov S_M H_Z 1).gaussianCondCov⁻¹)⁻¹ :=
        (Matrix.nonsing_inv_nonsing_inv _
          ((Matrix.isUnit_iff_isUnit_det _).mp hcond_pd.isUnit)).symm
    _ = ((optPostCov Γ_X Γ_Y hΓ_Y.isHermitian)⁻¹)⁻¹ := by rw [hinv_eq]
    _ = optPostCov Γ_X Γ_Y hΓ_Y.isHermitian :=
        Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hΓ_star.isUnit)

/-- Mutual information of the optimal Gaussian experiment `Z^\star` (`Main_Paper.tex:774-785`):
`I_2(M; Z^\star) = (1/2) log_2 (det S_M / det Γ^\star)`. -/
theorem mutualInfoBase_optExperiment {ιM ιX : Type*}
    [Fintype ιM] [Fintype ιX] [DecidableEq ιM] [DecidableEq ιX]
    (μ_M : EuclideanSpace ℝ ιM)
    {S_MX : Matrix (ιM ⊕ ιX) (ιM ⊕ ιX) ℝ} (hS_MX : S_MX.PosDef)
    {Γ_Y : Matrix ιM ιM ℝ} (hΓ_Y : Γ_Y.PosDef) :
    let S_M := S_MX.submatrix Sum.inl Sum.inl
    let Γ_X := S_MX.gaussianCondCov
    let H_Z := optExperimentGain S_M Γ_X Γ_Y hΓ_Y.isHermitian
    let P_MZ := (multivariateGaussian
      (EuclideanSpace.sumEquivProd.symm (μ_M, (0 : EuclideanSpace ℝ ιM)))
      (linearChannelJointCov S_M H_Z 1)).map EuclideanSpace.sumEquivProd
    mutualInfoBase 2 Prod.fst Prod.snd P_MZ =
      (((2 : ℝ)⁻¹ * Real.logb 2
        (S_M.det / (optPostCov Γ_X Γ_Y hΓ_Y.isHermitian).det) : ℝ) : EReal) := by
  intro S_M Γ_X H_Z P_MZ
  have hS_M : S_M.PosDef := hS_MX.submatrix Sum.inl_injective
  have hS_MZ : (linearChannelJointCov S_M H_Z 1).PosDef :=
    posDef_linearChannelJointCov hS_M Matrix.PosDef.one H_Z
  obtain ⟨_, _, hmi⟩ := mutualInfoBase_gaussian_marginal
    (EuclideanSpace.sumEquivProd.symm (μ_M, (0 : EuclideanSpace ℝ ιM))) hS_MZ
  have hsub : (linearChannelJointCov S_M H_Z 1).submatrix Sum.inl Sum.inl = S_M := by
    ext i j; simp [linearChannelJointCov_def]
  rw [hsub, gaussianCondCov_optExperiment hS_MX hΓ_Y] at hmi
  exact hmi

/-! ### 3. Theorem 1: Closed-Form Gaussian BROJA Union and Unique Information -/

private lemma logb_prod_pos {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 < f i) :
    Real.logb 2 (∏ i ∈ s, f i) = ∑ i ∈ s, Real.logb 2 (f i) := by
  rw [Real.logb, Real.log_prod (f := f) (fun i hi ↦ (hf i hi).ne'), Finset.sum_div]
  rfl

private lemma logb_div_min_one_eq_max {r : ℝ} (hr : 0 < r) :
    Real.logb 2 (r / min 1 r) = max (Real.logb 2 r) 0 := by
  by_cases h1 : 1 ≤ r
  · have hmin : min 1 r = 1 := min_eq_left h1
    have hlog_nonneg : 0 ≤ Real.logb 2 r := Real.logb_nonneg one_lt_two h1
    rw [hmin, div_one, max_eq_left hlog_nonneg]
  · push Not at h1
    have hmin : min 1 r = r := min_eq_right h1.le
    have hlog_neg : Real.logb 2 r ≤ 0 := (Real.logb_neg one_lt_two hr h1).le
    rw [hmin, div_self hr.ne', Real.logb_one, max_eq_right hlog_neg]

/-- **Attainment of the Gaussian BROJA optimum (`thm:gaussian-broja`, achievability)**:
under Assumption 1, there exists a compatible jointly Gaussian coupling
`Q^\star ∈ compatibleGaussianCouplings P_MX P_MY` attaining
`I_{Q^\star}(M; X, Y) = (1/2) log_2 (det S_M / det Γ^\star)`. -/
theorem exists_attaining_compatibleGaussianCoupling {ιM ιX ιY : Type*}
    [Fintype ιM] [Fintype ιX] [Fintype ιY]
    [DecidableEq ιM] [DecidableEq ιX] [DecidableEq ιY]
    (μ_MX : EuclideanSpace ℝ (ιM ⊕ ιX)) {S_MX : Matrix (ιM ⊕ ιX) (ιM ⊕ ιX) ℝ} (hS_MX : S_MX.PosDef)
    (μ_MY : EuclideanSpace ℝ (ιM ⊕ ιY)) {S_MY : Matrix (ιM ⊕ ιY) (ιM ⊕ ιY) ℝ} (hS_MY : S_MY.PosDef)
    (hμ_eq : (EuclideanSpace.sumEquivProd μ_MX).1 = (EuclideanSpace.sumEquivProd μ_MY).1)
    (hS_M_eq : S_MX.submatrix Sum.inl Sum.inl = S_MY.submatrix Sum.inl Sum.inl) :
    ∃ Q ∈ compatibleGaussianCouplings
        ((multivariateGaussian μ_MX S_MX).map EuclideanSpace.sumEquivProd)
        ((multivariateGaussian μ_MY S_MY).map EuclideanSpace.sumEquivProd),
      mutualInfoBase 2 Prod.fst Prod.snd Q =
        (((2 : ℝ)⁻¹ * Real.logb 2 ((S_MX.submatrix Sum.inl Sum.inl).det /
          (optPostCov S_MX.gaussianCondCov S_MY.gaussianCondCov
            hS_MY.gaussianCondCov.isHermitian).det) : ℝ) : EReal) := by
  have hΓ_X : S_MX.gaussianCondCov.PosDef := hS_MX.gaussianCondCov
  have hΓ_Y : S_MY.gaussianCondCov.PosDef := hS_MY.gaussianCondCov
  let H_Z := optExperimentGain (S_MX.submatrix Sum.inl Sum.inl)
    S_MX.gaussianCondCov S_MY.gaussianCondCov hΓ_Y.isHermitian
  have hcond_Z := gaussianCondCov_optExperiment hS_MX hΓ_Y
  have hZ_le_X : (linearChannelJointCov (S_MX.submatrix Sum.inl Sum.inl) H_Z 1).gaussianCondCov ≤
      S_MX.gaussianCondCov := by
    rw [hcond_Z]; exact optPostCov_le_left hΓ_X hΓ_Y.isHermitian
  have hZ_le_Y : (linearChannelJointCov (S_MX.submatrix Sum.inl Sum.inl) H_Z 1).gaussianCondCov ≤
      S_MY.gaussianCondCov := by
    rw [hcond_Z]; exact optPostCov_le_right hΓ_X hΓ_Y.isHermitian
  obtain ⟨Q, hQ_mem, hQ_le⟩ :=
    exists_compatibleGaussianCoupling_of_common_experiment μ_MX hS_MX μ_MY hS_MY
      hμ_eq hS_M_eq H_Z Matrix.PosDef.one hZ_le_X hZ_le_Y
  rw [mutualInfoBase_optExperiment (EuclideanSpace.sumEquivProd μ_MX).1 hS_MX hΓ_Y] at hQ_le
  have hge := (brojaUnionInfo_ge μ_MX hS_MX μ_MY hS_MY).trans
    (brojaUnionInfo_le_of_mem (compatibleGaussianCouplings_subset _ _ hQ_mem))
  exact ⟨Q, hQ_mem, le_antisymm hQ_le hge⟩

/-- **Theorem 1, Part 1 (`eq:main-union`, Closed-form Gaussian BROJA union information)**:
`I_∪^{BROJA}(M; X, Y) = (1/2) log_2 (det S_M / det Γ^\star)`. -/
theorem brojaUnionInfo_eq_closedForm {ιM ιX ιY : Type*}
    [Fintype ιM] [Fintype ιX] [Fintype ιY]
    [DecidableEq ιM] [DecidableEq ιX] [DecidableEq ιY]
    (μ_MX : EuclideanSpace ℝ (ιM ⊕ ιX)) {S_MX : Matrix (ιM ⊕ ιX) (ιM ⊕ ιX) ℝ} (hS_MX : S_MX.PosDef)
    (μ_MY : EuclideanSpace ℝ (ιM ⊕ ιY)) {S_MY : Matrix (ιM ⊕ ιY) (ιM ⊕ ιY) ℝ} (hS_MY : S_MY.PosDef)
    (hμ_eq : (EuclideanSpace.sumEquivProd μ_MX).1 = (EuclideanSpace.sumEquivProd μ_MY).1)
    (hS_M_eq : S_MX.submatrix Sum.inl Sum.inl = S_MY.submatrix Sum.inl Sum.inl) :
    brojaUnionInfo
        ((multivariateGaussian μ_MX S_MX).map EuclideanSpace.sumEquivProd)
        ((multivariateGaussian μ_MY S_MY).map EuclideanSpace.sumEquivProd) =
      (((2 : ℝ)⁻¹ * Real.logb 2 ((S_MX.submatrix Sum.inl Sum.inl).det /
        (optPostCov S_MX.gaussianCondCov S_MY.gaussianCondCov
          hS_MY.gaussianCondCov.isHermitian).det) : ℝ) : EReal) := by
  let P_MX := (multivariateGaussian μ_MX S_MX).map EuclideanSpace.sumEquivProd
  let P_MY := (multivariateGaussian μ_MY S_MY).map EuclideanSpace.sumEquivProd
  obtain ⟨Q, hQ_mem, hQ_eq⟩ :=
    exists_attaining_compatibleGaussianCoupling μ_MX hS_MX μ_MY hS_MY hμ_eq hS_M_eq
  refine le_antisymm ?_ (brojaUnionInfo_ge μ_MX hS_MX μ_MY hS_MY)
  exact (brojaUnionInfo_le_of_mem (compatibleGaussianCouplings_subset P_MX P_MY hQ_mem)).trans_eq
    hQ_eq

/-- **Gaussian optimality for unrestricted BROJA (`sec:background`, `Main_Paper.tex:300-307`)**:
under Assumption 1, restricting the BROJA optimization from all couplings `Δ(P)` to jointly
Gaussian couplings `Δ_G(P)` does not change the infimum. -/
theorem brojaUnionInfo_eq_inf_gaussianCouplings {ιM ιX ιY : Type*}
    [Fintype ιM] [Fintype ιX] [Fintype ιY]
    [DecidableEq ιM] [DecidableEq ιX] [DecidableEq ιY]
    (μ_MX : EuclideanSpace ℝ (ιM ⊕ ιX)) {S_MX : Matrix (ιM ⊕ ιX) (ιM ⊕ ιX) ℝ} (hS_MX : S_MX.PosDef)
    (μ_MY : EuclideanSpace ℝ (ιM ⊕ ιY)) {S_MY : Matrix (ιM ⊕ ιY) (ιM ⊕ ιY) ℝ} (hS_MY : S_MY.PosDef)
    (hμ_eq : (EuclideanSpace.sumEquivProd μ_MX).1 = (EuclideanSpace.sumEquivProd μ_MY).1)
    (hS_M_eq : S_MX.submatrix Sum.inl Sum.inl = S_MY.submatrix Sum.inl Sum.inl) :
    let P_MX := (multivariateGaussian μ_MX S_MX).map EuclideanSpace.sumEquivProd
    let P_MY := (multivariateGaussian μ_MY S_MY).map EuclideanSpace.sumEquivProd
    brojaUnionInfo P_MX P_MY =
      ⨅ Q ∈ compatibleGaussianCouplings P_MX P_MY, mutualInfoBase 2 Prod.fst Prod.snd Q := by
  intro P_MX P_MY
  refine le_antisymm (brojaUnionInfo_le_inf_gaussianCouplings P_MX P_MY) ?_
  obtain ⟨Q, hQ_mem, hQ_eq⟩ :=
    exists_attaining_compatibleGaussianCoupling μ_MX hS_MX μ_MY hS_MY hμ_eq hS_M_eq
  rw [brojaUnionInfo_eq_closedForm μ_MX hS_MX μ_MY hS_MY hμ_eq hS_M_eq]
  exact (biInf_le (fun Q ↦ mutualInfoBase 2 Prod.fst Prod.snd Q) hQ_mem).trans_eq hQ_eq

/-- **Theorem 1, Part 2 (`eq:main-ui-x`, Closed-form BROJA unique information of `X`)**:
`UI_X^{BROJA} = (1/2) ∑ i, max(log_2 λ_i, 0)`. -/
theorem brojaUniqueInfoX_eq_closedForm {ιM ιX ιY : Type*}
    [Fintype ιM] [Fintype ιX] [Fintype ιY]
    [DecidableEq ιM] [DecidableEq ιX] [DecidableEq ιY]
    (μ_MX : EuclideanSpace ℝ (ιM ⊕ ιX)) {S_MX : Matrix (ιM ⊕ ιX) (ιM ⊕ ιX) ℝ} (hS_MX : S_MX.PosDef)
    (μ_MY : EuclideanSpace ℝ (ιM ⊕ ιY)) {S_MY : Matrix (ιM ⊕ ιY) (ιM ⊕ ιY) ℝ} (hS_MY : S_MY.PosDef)
    (hμ_eq : (EuclideanSpace.sumEquivProd μ_MX).1 = (EuclideanSpace.sumEquivProd μ_MY).1)
    (hS_M_eq : S_MX.submatrix Sum.inl Sum.inl = S_MY.submatrix Sum.inl Sum.inl) :
    let P_MX := (multivariateGaussian μ_MX S_MX).map EuclideanSpace.sumEquivProd
    let P_MY := (multivariateGaussian μ_MY S_MY).map EuclideanSpace.sumEquivProd
    let Γ_X := S_MX.gaussianCondCov
    let Γ_Y := S_MY.gaussianCondCov
    brojaUniqueInfoX P_MX P_MY =
      (((2 : ℝ)⁻¹ *
        ∑ i, max (Real.logb 2 (genEigenvalues Γ_X Γ_Y hS_MY.gaussianCondCov.isHermitian i)) 0 :
          ℝ) : EReal) := by
  intro P_MX P_MY Γ_X Γ_Y
  let S_M := S_MX.submatrix Sum.inl Sum.inl
  let Γ_star := optPostCov Γ_X Γ_Y hS_MY.gaussianCondCov.isHermitian
  have hS_M : S_M.PosDef := hS_MX.submatrix Sum.inl_injective
  have hΓ_X : Γ_X.PosDef := hS_MX.gaussianCondCov
  have hΓ_Y : Γ_Y.PosDef := hS_MY.gaussianCondCov
  have hΓ_star : Γ_star.PosDef := posDef_optPostCov hΓ_X hΓ_Y
  obtain ⟨_, _, hmi_Y⟩ := mutualInfoBase_gaussian_marginal μ_MY hS_MY
  rw [← hS_M_eq] at hmi_Y
  have hfin_Y : mutualInfoBase 2 Prod.fst Prod.snd P_MY ≠ ⊤ := by
    rw [hmi_Y]; exact EReal.coe_ne_top _
  rw [brojaUniqueInfoX_eq_brojaUnionInfo_sub P_MX P_MY hfin_Y,
    brojaUnionInfo_eq_closedForm μ_MX hS_MX μ_MY hS_MY hμ_eq hS_M_eq, hmi_Y, ← EReal.coe_sub]
  congr 1
  have hsub_log : (2 : ℝ)⁻¹ * Real.logb 2 (S_M.det / Γ_star.det) -
      (2 : ℝ)⁻¹ * Real.logb 2 (S_M.det / Γ_Y.det) =
      (2 : ℝ)⁻¹ * Real.logb 2 (Γ_Y.det / Γ_star.det) := by
    rw [Real.logb_div hS_M.det_pos.ne' hΓ_star.det_pos.ne',
      Real.logb_div hS_M.det_pos.ne' hΓ_Y.det_pos.ne',
      Real.logb_div hΓ_Y.det_pos.ne' hΓ_star.det_pos.ne']
    ring
  rw [hsub_log, det_right_div_det_optPostCov hΓ_X hΓ_Y,
    logb_prod_pos Finset.univ (fun i _ ↦ div_pos (genEigenvalues_pos hΓ_X hΓ_Y i)
      (by simpa only [optDiagEntries_apply] using optDiagEntries_pos hΓ_X hΓ_Y i))]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ logb_div_min_one_eq_max (genEigenvalues_pos hΓ_X hΓ_Y i)

/-- **Theorem 1, Part 3 (`eq:main-ui-y`, Closed-form BROJA unique information of `Y`)**:
`UI_Y^{BROJA} = (1/2) ∑ i, max(-log_2 λ_i, 0)`. -/
theorem brojaUniqueInfoY_eq_closedForm {ιM ιX ιY : Type*}
    [Fintype ιM] [Fintype ιX] [Fintype ιY]
    [DecidableEq ιM] [DecidableEq ιX] [DecidableEq ιY]
    (μ_MX : EuclideanSpace ℝ (ιM ⊕ ιX)) {S_MX : Matrix (ιM ⊕ ιX) (ιM ⊕ ιX) ℝ} (hS_MX : S_MX.PosDef)
    (μ_MY : EuclideanSpace ℝ (ιM ⊕ ιY)) {S_MY : Matrix (ιM ⊕ ιY) (ιM ⊕ ιY) ℝ} (hS_MY : S_MY.PosDef)
    (hμ_eq : (EuclideanSpace.sumEquivProd μ_MX).1 = (EuclideanSpace.sumEquivProd μ_MY).1)
    (hS_M_eq : S_MX.submatrix Sum.inl Sum.inl = S_MY.submatrix Sum.inl Sum.inl) :
    let P_MX := (multivariateGaussian μ_MX S_MX).map EuclideanSpace.sumEquivProd
    let P_MY := (multivariateGaussian μ_MY S_MY).map EuclideanSpace.sumEquivProd
    let Γ_X := S_MX.gaussianCondCov
    let Γ_Y := S_MY.gaussianCondCov
    brojaUniqueInfoY P_MX P_MY =
      (((2 : ℝ)⁻¹ *
        ∑ i, max (-Real.logb 2 (genEigenvalues Γ_X Γ_Y hS_MY.gaussianCondCov.isHermitian i)) 0 :
          ℝ) : EReal) := by
  intro P_MX P_MY Γ_X Γ_Y
  have _ : IsProbabilityMeasure P_MX := isProbabilityMeasure_map_sumEquivProd μ_MX S_MX
  have _ : IsProbabilityMeasure P_MY := isProbabilityMeasure_map_sumEquivProd μ_MY S_MY
  have hΓ_X : Γ_X.PosDef := hS_MX.gaussianCondCov
  have hΓ_Y : Γ_Y.PosDef := hS_MY.gaussianCondCov
  obtain ⟨_, _, hmi_X⟩ := mutualInfoBase_gaussian_marginal μ_MX hS_MX
  obtain ⟨_, _, hmi_Y⟩ := mutualInfoBase_gaussian_marginal μ_MY hS_MY
  have hfin_X : mutualInfoBase 2 Prod.fst Prod.snd P_MX ≠ ⊤ := by
    rw [hmi_X]; exact EReal.coe_ne_top _
  have hfin_YX : mutualInfoBase 2 Prod.fst Prod.snd P_MX ≠ ⊤ := hfin_X
  have hswap : brojaUniqueInfoY P_MX P_MY = brojaUniqueInfoX P_MY P_MX := by
    rw [brojaUniqueInfoY_eq_brojaUnionInfo_sub P_MX P_MY hfin_X,
      brojaUniqueInfoX_eq_brojaUnionInfo_sub P_MY P_MX hfin_YX,
      brojaUnionInfo_comm P_MX P_MY]
  rw [hswap, brojaUniqueInfoX_eq_closedForm μ_MY hS_MY μ_MX hS_MX hμ_eq.symm hS_M_eq.symm]
  congr 1
  congr 1
  have hsymm := sum_comp_genEigenvalues_symm hΓ_X hΓ_Y (fun x ↦ max (Real.logb 2 x) 0)
  rw [hsymm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.logb_inv]

/-- **Theorem 1 (`thm:gaussian-broja`, Gaussian BROJA union and unique information)**:
bundled closed-form theorem giving `I_∪^{BROJA}(M; X, Y)`, `UI_X^{BROJA}`, `UI_Y^{BROJA}`, and
attainment by a compatible jointly Gaussian coupling. -/
theorem gaussian_broja_pid {ιM ιX ιY : Type*}
    [Fintype ιM] [Fintype ιX] [Fintype ιY]
    [DecidableEq ιM] [DecidableEq ιX] [DecidableEq ιY]
    (μ_MX : EuclideanSpace ℝ (ιM ⊕ ιX)) {S_MX : Matrix (ιM ⊕ ιX) (ιM ⊕ ιX) ℝ} (hS_MX : S_MX.PosDef)
    (μ_MY : EuclideanSpace ℝ (ιM ⊕ ιY)) {S_MY : Matrix (ιM ⊕ ιY) (ιM ⊕ ιY) ℝ} (hS_MY : S_MY.PosDef)
    (hμ_eq : (EuclideanSpace.sumEquivProd μ_MX).1 = (EuclideanSpace.sumEquivProd μ_MY).1)
    (hS_M_eq : S_MX.submatrix Sum.inl Sum.inl = S_MY.submatrix Sum.inl Sum.inl) :
    let P_MX := (multivariateGaussian μ_MX S_MX).map EuclideanSpace.sumEquivProd
    let P_MY := (multivariateGaussian μ_MY S_MY).map EuclideanSpace.sumEquivProd
    brojaUnionInfo P_MX P_MY =
        (((2 : ℝ)⁻¹ * Real.logb 2 ((S_MX.submatrix Sum.inl Sum.inl).det /
          (optPostCov S_MX.gaussianCondCov S_MY.gaussianCondCov
            hS_MY.gaussianCondCov.isHermitian).det) : ℝ) : EReal) ∧
      brojaUniqueInfoX P_MX P_MY =
        (((2 : ℝ)⁻¹ *
          ∑ i, max (Real.logb 2 (genEigenvalues S_MX.gaussianCondCov S_MY.gaussianCondCov
            hS_MY.gaussianCondCov.isHermitian i)) 0 :
            ℝ) : EReal) ∧
      brojaUniqueInfoY P_MX P_MY =
        (((2 : ℝ)⁻¹ *
          ∑ i, max (-Real.logb 2 (genEigenvalues S_MX.gaussianCondCov S_MY.gaussianCondCov
            hS_MY.gaussianCondCov.isHermitian i)) 0 :
            ℝ) : EReal) ∧
      ∃ Q ∈ compatibleGaussianCouplings P_MX P_MY,
        mutualInfoBase 2 Prod.fst Prod.snd Q = brojaUnionInfo P_MX P_MY := by
  intro P_MX P_MY
  have hunion := brojaUnionInfo_eq_closedForm μ_MX hS_MX μ_MY hS_MY hμ_eq hS_M_eq
  refine ⟨hunion, brojaUniqueInfoX_eq_closedForm μ_MX hS_MX μ_MY hS_MY hμ_eq hS_M_eq,
    brojaUniqueInfoY_eq_closedForm μ_MX hS_MX μ_MY hS_MY hμ_eq hS_M_eq, ?_⟩
  obtain ⟨Q, hQ_mem, hQ_eq⟩ :=
    exists_attaining_compatibleGaussianCoupling μ_MX hS_MX μ_MY hS_MY hμ_eq hS_M_eq
  exact ⟨Q, hQ_mem, hQ_eq.trans hunion.symm⟩

/-! ### 4. Scalar Target (`d_M = 1`) Reduction to Minimum Mutual Information -/

/-- **Scalar-target (`d_M = 1`) MMI reduction (`sec:background`, Barrett 2015)**:
when the target index type `ιM` has a single coordinate (`[Unique ιM]`), Gaussian BROJA PID
reduces to the minimum-mutual-information decomposition:
`RI^{BROJA} = min(I(M; X), I(M; Y))`, `UI_X^{BROJA} = max(I(M; X) - I(M; Y), 0)`,
`UI_Y^{BROJA} = max(I(M; Y) - I(M; X), 0)`, and at least one source has zero unique information. -/
theorem gaussian_broja_mmi_of_unique {ιM ιX ιY : Type*}
    [Unique ιM] [Fintype ιX] [Fintype ιY]
    [DecidableEq ιM] [DecidableEq ιX] [DecidableEq ιY]
    (μ_MX : EuclideanSpace ℝ (ιM ⊕ ιX)) {S_MX : Matrix (ιM ⊕ ιX) (ιM ⊕ ιX) ℝ} (hS_MX : S_MX.PosDef)
    (μ_MY : EuclideanSpace ℝ (ιM ⊕ ιY)) {S_MY : Matrix (ιM ⊕ ιY) (ιM ⊕ ιY) ℝ} (hS_MY : S_MY.PosDef)
    (hμ_eq : (EuclideanSpace.sumEquivProd μ_MX).1 = (EuclideanSpace.sumEquivProd μ_MY).1)
    (hS_M_eq : S_MX.submatrix Sum.inl Sum.inl = S_MY.submatrix Sum.inl Sum.inl) :
    let P_MX := (multivariateGaussian μ_MX S_MX).map EuclideanSpace.sumEquivProd
    let P_MY := (multivariateGaussian μ_MY S_MY).map EuclideanSpace.sumEquivProd
    brojaRedundancy P_MX P_MY =
        min (mutualInfoBase 2 Prod.fst Prod.snd P_MX)
          (mutualInfoBase 2 Prod.fst Prod.snd P_MY) ∧
      brojaUniqueInfoX P_MX P_MY =
        max (mutualInfoBase 2 Prod.fst Prod.snd P_MX -
          mutualInfoBase 2 Prod.fst Prod.snd P_MY) 0 ∧
      brojaUniqueInfoY P_MX P_MY =
        max (mutualInfoBase 2 Prod.fst Prod.snd P_MY -
          mutualInfoBase 2 Prod.fst Prod.snd P_MX) 0 ∧
      (brojaUniqueInfoX P_MX P_MY = 0 ∨ brojaUniqueInfoY P_MX P_MY = 0) := by
  intro P_MX P_MY
  let S_M := S_MX.submatrix Sum.inl Sum.inl
  let Γ_X := S_MX.gaussianCondCov
  let Γ_Y := S_MY.gaussianCondCov
  have hS_M : S_M.PosDef := hS_MX.submatrix Sum.inl_injective
  have hΓ_X : Γ_X.PosDef := hS_MX.gaussianCondCov
  have hΓ_Y : Γ_Y.PosDef := hS_MY.gaussianCondCov
  obtain ⟨_, _, hmi_X⟩ := mutualInfoBase_gaussian_marginal μ_MX hS_MX
  obtain ⟨_, _, hmi_Y⟩ := mutualInfoBase_gaussian_marginal μ_MY hS_MY
  rw [← hS_M_eq] at hmi_Y
  let i₀ : ιM := default
  let lam0 : ℝ := genEigenvalues Γ_X Γ_Y hΓ_Y.isHermitian i₀
  have hlam_det : lam0 = Γ_Y.det / Γ_X.det := by
    have h1 := det_right_div_det_optPostCov hΓ_X hΓ_Y
    have h2 := det_optPostCov_eq_det_left_mul hΓ_X hΓ_Y.isHermitian
    rw [Fintype.prod_unique] at h1 h2
    have hmin_pos : 0 < min 1 lam0 := by
      simpa only [optDiagEntries_apply] using optDiagEntries_pos hΓ_X hΓ_Y i₀
    have hX_pos : 0 < Γ_X.det := hΓ_X.det_pos
    change Γ_Y.det / (optPostCov Γ_X Γ_Y hΓ_Y.isHermitian).det = lam0 / min 1 lam0 at h1
    change (optPostCov Γ_X Γ_Y hΓ_Y.isHermitian).det = Γ_X.det * min 1 lam0 at h2
    rw [h2] at h1
    field_simp [hX_pos.ne', hmin_pos.ne'] at h1 ⊢
    linarith
  set ix : ℝ := (2 : ℝ)⁻¹ * Real.logb 2 (S_M.det / Γ_X.det)
  set iy : ℝ := (2 : ℝ)⁻¹ * Real.logb 2 (S_M.det / Γ_Y.det)
  have hlog_lam : (2 : ℝ)⁻¹ * Real.logb 2 lam0 = ix - iy := by
    rw [hlam_det, Real.logb_div hΓ_Y.det_pos.ne' hΓ_X.det_pos.ne']
    dsimp only [ix, iy]
    rw [Real.logb_div hS_M.det_pos.ne' hΓ_X.det_pos.ne',
      Real.logb_div hS_M.det_pos.ne' hΓ_Y.det_pos.ne']
    ring
  have hui_x : brojaUniqueInfoX P_MX P_MY = ((max (ix - iy) 0 : ℝ) : EReal) := by
    rw [brojaUniqueInfoX_eq_closedForm μ_MX hS_MX μ_MY hS_MY hμ_eq hS_M_eq, Fintype.sum_unique]
    congr 1
    calc (2 : ℝ)⁻¹ * max (Real.logb 2 lam0) 0
        = max ((2 : ℝ)⁻¹ * Real.logb 2 lam0) ((2 : ℝ)⁻¹ * 0) :=
          mul_max_of_nonneg _ _ (by positivity)
      _ = max (ix - iy) 0 := by rw [hlog_lam, mul_zero]
  have hui_y : brojaUniqueInfoY P_MX P_MY = ((max (iy - ix) 0 : ℝ) : EReal) := by
    rw [brojaUniqueInfoY_eq_closedForm μ_MX hS_MX μ_MY hS_MY hμ_eq hS_M_eq, Fintype.sum_unique]
    congr 1
    calc (2 : ℝ)⁻¹ * max (-Real.logb 2 lam0) 0
        = max ((2 : ℝ)⁻¹ * (-Real.logb 2 lam0)) ((2 : ℝ)⁻¹ * 0) :=
          mul_max_of_nonneg _ _ (by positivity)
      _ = max (-((2 : ℝ)⁻¹ * Real.logb 2 lam0)) 0 := by
          congr 1 <;> ring
      _ = max (iy - ix) 0 := by rw [hlog_lam, neg_sub]
  have hri : brojaRedundancy P_MX P_MY = ((min ix iy : ℝ) : EReal) := by
    rw [brojaRedundancy_def, hmi_X, hui_x, ← EReal.coe_sub]
    congr 1
    by_cases hle : iy ≤ ix
    · rw [max_eq_left (sub_nonneg.mpr hle), min_eq_right hle]; ring
    · push Not at hle
      rw [max_eq_right (sub_nonpos.mpr hle.le), min_eq_left hle.le]; ring
  have hzero : brojaUniqueInfoX P_MX P_MY = 0 ∨ brojaUniqueInfoY P_MX P_MY = 0 := by
    by_cases hle : ix ≤ iy
    · left
      rw [hui_x, max_eq_right (sub_nonpos.mpr hle), EReal.coe_zero]
    · right
      push Not at hle
      rw [hui_y, max_eq_right (sub_nonpos.mpr hle.le), EReal.coe_zero]
  refine ⟨?_, ?_, ?_, hzero⟩
  · rw [hri, hmi_X, hmi_Y]
    by_cases hle : ix ≤ iy
    · rw [min_eq_left hle, min_eq_left (EReal.coe_le_coe_iff.mpr hle)]
    · push Not at hle
      rw [min_eq_right hle.le, min_eq_right (EReal.coe_le_coe_iff.mpr hle.le)]
  · rw [hui_x, hmi_X, hmi_Y, ← EReal.coe_sub]
    by_cases hle : 0 ≤ ix - iy
    · rw [max_eq_left hle, max_eq_left (EReal.coe_nonneg.mpr hle)]
    · push Not at hle
      rw [max_eq_right hle.le, max_eq_right (EReal.coe_nonpos.mpr hle.le), EReal.coe_zero]
  · rw [hui_y, hmi_X, hmi_Y, ← EReal.coe_sub]
    by_cases hle : 0 ≤ iy - ix
    · rw [max_eq_left hle, max_eq_left (EReal.coe_nonneg.mpr hle)]
    · push Not at hle
      rw [max_eq_right hle.le, max_eq_right (EReal.coe_nonpos.mpr hle.le), EReal.coe_zero]

/-! ### 5. Corollary 1 (Appendix C.2): Closed-Form Redundancy and Synergy -/

/-- **Corollary 1, Redundancy (`supp:proof-full-pid`, `Main_Paper.tex:1419-1424`)**:
under Assumption 1 alone, the Gaussian BROJA redundancy is
`RI^{BROJA} = (1/2) log_2 ((det S_M * det Γ^\star) / (det Γ_X * det Γ_Y))`. -/
theorem brojaRedundancy_eq_closedForm {ιM ιX ιY : Type*}
    [Fintype ιM] [Fintype ιX] [Fintype ιY]
    [DecidableEq ιM] [DecidableEq ιX] [DecidableEq ιY]
    (μ_MX : EuclideanSpace ℝ (ιM ⊕ ιX)) {S_MX : Matrix (ιM ⊕ ιX) (ιM ⊕ ιX) ℝ} (hS_MX : S_MX.PosDef)
    (μ_MY : EuclideanSpace ℝ (ιM ⊕ ιY)) {S_MY : Matrix (ιM ⊕ ιY) (ιM ⊕ ιY) ℝ} (hS_MY : S_MY.PosDef)
    (hμ_eq : (EuclideanSpace.sumEquivProd μ_MX).1 = (EuclideanSpace.sumEquivProd μ_MY).1)
    (hS_M_eq : S_MX.submatrix Sum.inl Sum.inl = S_MY.submatrix Sum.inl Sum.inl) :
    let P_MX := (multivariateGaussian μ_MX S_MX).map EuclideanSpace.sumEquivProd
    let P_MY := (multivariateGaussian μ_MY S_MY).map EuclideanSpace.sumEquivProd
    let S_M := S_MX.submatrix Sum.inl Sum.inl
    let Γ_X := S_MX.gaussianCondCov
    let Γ_Y := S_MY.gaussianCondCov
    let Γ_star := optPostCov Γ_X Γ_Y hS_MY.gaussianCondCov.isHermitian
    brojaRedundancy P_MX P_MY =
      (((2 : ℝ)⁻¹ *
        Real.logb 2 ((S_M.det * Γ_star.det) / (Γ_X.det * Γ_Y.det)) : ℝ) : EReal) := by
  intro P_MX P_MY S_M Γ_X Γ_Y Γ_star
  have hS_M : S_M.PosDef := hS_MX.submatrix Sum.inl_injective
  have hΓ_X : Γ_X.PosDef := hS_MX.gaussianCondCov
  have hΓ_Y : Γ_Y.PosDef := hS_MY.gaussianCondCov
  have hΓ_star : Γ_star.PosDef := posDef_optPostCov hΓ_X hΓ_Y
  obtain ⟨_, _, hmi_X⟩ := mutualInfoBase_gaussian_marginal μ_MX hS_MX
  obtain ⟨_, _, hmi_Y⟩ := mutualInfoBase_gaussian_marginal μ_MY hS_MY
  rw [← hS_M_eq] at hmi_Y
  have hfin_Y : mutualInfoBase 2 Prod.fst Prod.snd P_MY ≠ ⊤ := by
    rw [hmi_Y]; exact EReal.coe_ne_top _
  rw [brojaRedundancy_def, brojaUniqueInfoX_eq_brojaUnionInfo_sub P_MX P_MY hfin_Y,
    brojaUnionInfo_eq_closedForm μ_MX hS_MX μ_MY hS_MY hμ_eq hS_M_eq, hmi_X, hmi_Y,
    ← EReal.coe_sub, ← EReal.coe_sub]
  congr 1
  rw [Real.logb_div hS_M.det_pos.ne' hΓ_X.det_pos.ne',
    Real.logb_div hS_M.det_pos.ne' hΓ_star.det_pos.ne',
    Real.logb_div hS_M.det_pos.ne' hΓ_Y.det_pos.ne',
    Real.logb_div (mul_pos hS_M.det_pos hΓ_star.det_pos).ne'
      (mul_pos hΓ_X.det_pos hΓ_Y.det_pos).ne',
    Real.logb_mul hS_M.det_pos.ne' hΓ_star.det_pos.ne',
    Real.logb_mul hΓ_X.det_pos.ne' hΓ_Y.det_pos.ne']
  ring

private lemma map_triple_marginal_X {ιM ιX ιY : Type*}
    [Fintype ιM] [Fintype ιX] [Fintype ιY]
    [DecidableEq ιM] [DecidableEq ιX] [DecidableEq ιY]
    (μ : EuclideanSpace ℝ (ιM ⊕ (ιX ⊕ ιY)))
    {S : Matrix (ιM ⊕ (ιX ⊕ ιY)) (ιM ⊕ (ιX ⊕ ιY)) ℝ} (hS : S.PosSemidef) :
    let eTriple : EuclideanSpace ℝ (ιM ⊕ (ιX ⊕ ιY)) →
        EuclideanSpace ℝ ιM × EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιY :=
      fun x ↦ ((EuclideanSpace.sumEquivProd x).1,
        EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd x).2)
    let fX : ιM ⊕ ιX → ιM ⊕ (ιX ⊕ ιY) := Sum.map id Sum.inl
    (((multivariateGaussian μ S).map eTriple).map fun q ↦ (q.1, q.2.1)) =
      (multivariateGaussian (WithLp.toLp 2 fun k ↦ μ (fX k)) (S.submatrix fX fX)).map
        EuclideanSpace.sumEquivProd := by
  intro eTriple fX
  have he : Measurable eTriple := by
    dsimp only [eTriple]
    fun_prop
  rw [Measure.map_map (by fun_prop) he,
    ← TauCeti.Probability.map_comp_multivariateGaussian μ hS fX,
    Measure.map_map EuclideanSpace.sumEquivProd.continuous.measurable (by fun_prop)]
  congr 1

private lemma map_triple_marginal_Y {ιM ιX ιY : Type*}
    [Fintype ιM] [Fintype ιX] [Fintype ιY]
    [DecidableEq ιM] [DecidableEq ιX] [DecidableEq ιY]
    (μ : EuclideanSpace ℝ (ιM ⊕ (ιX ⊕ ιY)))
    {S : Matrix (ιM ⊕ (ιX ⊕ ιY)) (ιM ⊕ (ιX ⊕ ιY)) ℝ} (hS : S.PosSemidef) :
    let eTriple : EuclideanSpace ℝ (ιM ⊕ (ιX ⊕ ιY)) →
        EuclideanSpace ℝ ιM × EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιY :=
      fun x ↦ ((EuclideanSpace.sumEquivProd x).1,
        EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd x).2)
    let fY : ιM ⊕ ιY → ιM ⊕ (ιX ⊕ ιY) := Sum.map id Sum.inr
    (((multivariateGaussian μ S).map eTriple).map fun q ↦ (q.1, q.2.2)) =
      (multivariateGaussian (WithLp.toLp 2 fun k ↦ μ (fY k)) (S.submatrix fY fY)).map
        EuclideanSpace.sumEquivProd := by
  intro eTriple fY
  have he : Measurable eTriple := by
    dsimp only [eTriple]
    fun_prop
  rw [Measure.map_map (by fun_prop) he,
    ← TauCeti.Probability.map_comp_multivariateGaussian μ hS fY,
    Measure.map_map EuclideanSpace.sumEquivProd.continuous.measurable (by fun_prop)]
  congr 1

/-- **Corollary 1, Synergy (`supp:proof-full-pid`, `Main_Paper.tex:1427-1431`)**:
for a nondegenerate jointly Gaussian observed triple `(M, X, Y) ~ N(μ, S)` (`S ≻ 0`),
`SI^{BROJA} = (1/2) log_2 (det Γ^\star / det Γ_{XY})`, where `Γ_{XY} = S.gaussianCondCov`. -/
theorem brojaSynergy_eq_closedForm {ιM ιX ιY : Type*}
    [Fintype ιM] [Fintype ιX] [Fintype ιY]
    [DecidableEq ιM] [DecidableEq ιX] [DecidableEq ιY]
    (μ : EuclideanSpace ℝ (ιM ⊕ (ιX ⊕ ιY)))
    {S : Matrix (ιM ⊕ (ιX ⊕ ιY)) (ιM ⊕ (ιX ⊕ ιY)) ℝ} (hS : S.PosDef) :
    let eTriple : EuclideanSpace ℝ (ιM ⊕ (ιX ⊕ ιY)) →
        EuclideanSpace ℝ ιM × EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιY :=
      fun x ↦ ((EuclideanSpace.sumEquivProd x).1,
        EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd x).2)
    let P_MXY := (multivariateGaussian μ S).map eTriple
    let fX : ιM ⊕ ιX → ιM ⊕ (ιX ⊕ ιY) := Sum.map id Sum.inl
    let fY : ιM ⊕ ιY → ιM ⊕ (ιX ⊕ ιY) := Sum.map id Sum.inr
    let S_MX := S.submatrix fX fX
    let S_MY := S.submatrix fY fY
    let Γ_X := S_MX.gaussianCondCov
    let Γ_Y := S_MY.gaussianCondCov
    let Γ_XY := S.gaussianCondCov
    let Γ_star := optPostCov Γ_X Γ_Y (hS.submatrix (Sum.map_injective.mpr
      ⟨Function.injective_id, Sum.inr_injective⟩)).gaussianCondCov.isHermitian
    brojaSynergy P_MXY =
      (((2 : ℝ)⁻¹ * Real.logb 2 (Γ_star.det / Γ_XY.det) : ℝ) : EReal) := by
  intro eTriple P_MXY fX fY S_MX S_MY Γ_X Γ_Y Γ_XY Γ_star
  have hfX_inj : Function.Injective fX :=
    Sum.map_injective.mpr ⟨Function.injective_id, Sum.inl_injective⟩
  have hfY_inj : Function.Injective fY :=
    Sum.map_injective.mpr ⟨Function.injective_id, Sum.inr_injective⟩
  have hS_MX : S_MX.PosDef := hS.submatrix hfX_inj
  have hS_MY : S_MY.PosDef := hS.submatrix hfY_inj
  let μ_MX : EuclideanSpace ℝ (ιM ⊕ ιX) := WithLp.toLp 2 fun k ↦ μ (fX k)
  let μ_MY : EuclideanSpace ℝ (ιM ⊕ ιY) := WithLp.toLp 2 fun k ↦ μ (fY k)
  have hμ_eq : (EuclideanSpace.sumEquivProd μ_MX).1 = (EuclideanSpace.sumEquivProd μ_MY).1 := by
    ext i; rfl
  have hS_M_eq : S_MX.submatrix Sum.inl Sum.inl = S_MY.submatrix Sum.inl Sum.inl := by
    ext i j; rfl
  have he : Measurable eTriple := by dsimp only [eTriple]; fun_prop
  have _ : IsProbabilityMeasure P_MXY :=
    ⟨by rw [Measure.map_apply he MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hlaw_MXY : HasLaw (fun q : EuclideanSpace ℝ ιM × EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιY ↦
      EuclideanSpace.sumEquivProd.symm (q.1, EuclideanSpace.sumEquivProd.symm q.2))
      (multivariateGaussian μ S) P_MXY := by
    refine ⟨(EuclideanSpace.sumEquivProd.symm.continuous.measurable.comp
      (measurable_fst.prodMk
        (EuclideanSpace.sumEquivProd.symm.continuous.measurable.comp
          measurable_snd))).aemeasurable, ?_⟩
    dsimp only [P_MXY]
    rw [Measure.map_map (by fun_prop) he]
    have hid : (fun q : EuclideanSpace ℝ ιM × EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιY ↦
        EuclideanSpace.sumEquivProd.symm (q.1, EuclideanSpace.sumEquivProd.symm q.2)) ∘
        eTriple = id := by
      ext x (i | (j | k)) <;> simp [eTriple]
    rw [hid, Measure.map_id]
  obtain ⟨hΓ_XY, _, hmi_MXY⟩ :=
    avgPostCov_and_mutualInfoBase_of_joint_multivariateGaussian 2
      (EuclideanSpace.sumEquivProd.symm.continuous.measurable.comp measurable_snd)
      μ S hS hlaw_MXY
  rw [Function.comp_def] at hmi_MXY
  have hmi_pair : mutualInfoBase 2 Prod.fst Prod.snd P_MXY =
      mutualInfoBase 2 Prod.fst
        (fun q : EuclideanSpace ℝ ιM × EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιY ↦
          EuclideanSpace.sumEquivProd.symm q.2) P_MXY := by
    refine le_antisymm ?_ ?_
    · have h1 : Prod.snd = (EuclideanSpace.sumEquivProd :
          EuclideanSpace ℝ (ιX ⊕ ιY) → EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιY) ∘
          (fun q : EuclideanSpace ℝ ιM × EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιY ↦
            EuclideanSpace.sumEquivProd.symm q.2) := by
        ext q <;> simp
      conv_lhs => rw [h1]
      exact mutualInfoBase_comp_le one_lt_two measurable_fst.aemeasurable
        (EuclideanSpace.sumEquivProd.symm.continuous.measurable.comp measurable_snd).aemeasurable
        measurable_id EuclideanSpace.sumEquivProd.continuous.measurable
    · exact mutualInfoBase_comp_le one_lt_two measurable_fst.aemeasurable
        measurable_snd.aemeasurable measurable_id
        EuclideanSpace.sumEquivProd.symm.continuous.measurable
  let S_M := S.submatrix Sum.inl Sum.inl
  have hS_M : S_M.PosDef := hS.submatrix Sum.inl_injective
  have hΓ_star : Γ_star.PosDef := posDef_optPostCov hS_MX.gaussianCondCov hS_MY.gaussianCondCov
  have hS_M_MX : S_MX.submatrix Sum.inl Sum.inl = S_M := by ext i j; rfl
  rw [brojaSynergy_def, map_triple_marginal_X μ hS.posSemidef,
    map_triple_marginal_Y μ hS.posSemidef,
    brojaUnionInfo_eq_closedForm μ_MX hS_MX μ_MY hS_MY hμ_eq hS_M_eq,
    hmi_pair, hmi_MXY, hS_M_MX, ← EReal.coe_sub]
  congr 1
  rw [Real.logb_div hS_M.det_pos.ne' hΓ_XY.det_pos.ne',
    Real.logb_div hS_M.det_pos.ne' hΓ_star.det_pos.ne',
    Real.logb_div hΓ_star.det_pos.ne' hΓ_XY.det_pos.ne']
  ring

/-- **Corollary 1 (`supp:corollary 1`, Complete four-component Gaussian BROJA PID)**:
for any nondegenerate jointly Gaussian triple `(M, X, Y) ~ N(μ, S)` (`S ≻ 0`), all four BROJA PID
components (`RI^{BROJA}`, `UI_X^{BROJA}`, `UI_Y^{BROJA}`, `SI^{BROJA}`) have exact closed-form
expressions and sum to `I_2(M; X, Y)`. -/
theorem gaussian_broja_full_pid {ιM ιX ιY : Type*}
    [Fintype ιM] [Fintype ιX] [Fintype ιY]
    [DecidableEq ιM] [DecidableEq ιX] [DecidableEq ιY]
    (μ : EuclideanSpace ℝ (ιM ⊕ (ιX ⊕ ιY)))
    {S : Matrix (ιM ⊕ (ιX ⊕ ιY)) (ιM ⊕ (ιX ⊕ ιY)) ℝ} (hS : S.PosDef) :
    let eTriple : EuclideanSpace ℝ (ιM ⊕ (ιX ⊕ ιY)) →
        EuclideanSpace ℝ ιM × EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιY :=
      fun x ↦ ((EuclideanSpace.sumEquivProd x).1,
        EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd x).2)
    let P_MXY := (multivariateGaussian μ S).map eTriple
    let P_MX := P_MXY.map fun q ↦ (q.1, q.2.1)
    let P_MY := P_MXY.map fun q ↦ (q.1, q.2.2)
    let fX : ιM ⊕ ιX → ιM ⊕ (ιX ⊕ ιY) := Sum.map id Sum.inl
    let fY : ιM ⊕ ιY → ιM ⊕ (ιX ⊕ ιY) := Sum.map id Sum.inr
    let S_M := S.submatrix Sum.inl Sum.inl
    let Γ_X := (S.submatrix fX fX).gaussianCondCov
    let Γ_Y := (S.submatrix fY fY).gaussianCondCov
    let hY_herm := (hS.submatrix (Sum.map_injective.mpr
      ⟨Function.injective_id, Sum.inr_injective⟩)).gaussianCondCov.isHermitian
    let Γ_XY := S.gaussianCondCov
    let Γ_star := optPostCov Γ_X Γ_Y hY_herm
    brojaRedundancy P_MX P_MY =
        (((2 : ℝ)⁻¹ * Real.logb 2 ((S_M.det * Γ_star.det) / (Γ_X.det * Γ_Y.det)) : ℝ) : EReal) ∧
      brojaUniqueInfoX P_MX P_MY =
        (((2 : ℝ)⁻¹ * ∑ i, max (Real.logb 2 (genEigenvalues Γ_X Γ_Y hY_herm i)) 0 : ℝ) : EReal) ∧
      brojaUniqueInfoY P_MX P_MY =
        (((2 : ℝ)⁻¹ * ∑ i, max (-Real.logb 2 (genEigenvalues Γ_X Γ_Y hY_herm i)) 0 : ℝ) : EReal) ∧
      brojaSynergy P_MXY =
        (((2 : ℝ)⁻¹ * Real.logb 2 (Γ_star.det / Γ_XY.det) : ℝ) : EReal) ∧
      mutualInfoBase 2 Prod.fst Prod.snd P_MXY =
        brojaRedundancy P_MX P_MY + brojaUniqueInfoX P_MX P_MY +
          brojaUniqueInfoY P_MX P_MY + brojaSynergy P_MXY := by
  intro eTriple P_MXY P_MX P_MY fX fY S_M Γ_X Γ_Y hY_herm Γ_XY Γ_star
  have hfX_inj : Function.Injective fX :=
    Sum.map_injective.mpr ⟨Function.injective_id, Sum.inl_injective⟩
  have hfY_inj : Function.Injective fY :=
    Sum.map_injective.mpr ⟨Function.injective_id, Sum.inr_injective⟩
  have hS_MX : (S.submatrix fX fX).PosDef := hS.submatrix hfX_inj
  have hS_MY : (S.submatrix fY fY).PosDef := hS.submatrix hfY_inj
  let μ_MX : EuclideanSpace ℝ (ιM ⊕ ιX) := WithLp.toLp 2 fun k ↦ μ (fX k)
  let μ_MY : EuclideanSpace ℝ (ιM ⊕ ιY) := WithLp.toLp 2 fun k ↦ μ (fY k)
  have hμ_eq : (EuclideanSpace.sumEquivProd μ_MX).1 = (EuclideanSpace.sumEquivProd μ_MY).1 := by
    ext i; rfl
  have hS_M_eq : (S.submatrix fX fX).submatrix Sum.inl Sum.inl =
      (S.submatrix fY fY).submatrix Sum.inl Sum.inl := by
    ext i j; rfl
  have hPMX_eq : P_MX = (multivariateGaussian μ_MX (S.submatrix fX fX)).map
      EuclideanSpace.sumEquivProd := map_triple_marginal_X μ hS.posSemidef
  have hPMY_eq : P_MY = (multivariateGaussian μ_MY (S.submatrix fY fY)).map
      EuclideanSpace.sumEquivProd := map_triple_marginal_Y μ hS.posSemidef
  have hSM_sub : (S.submatrix fX fX).submatrix Sum.inl Sum.inl = S_M := by ext i j; rfl
  have hri : brojaRedundancy P_MX P_MY =
      (((2 : ℝ)⁻¹ * Real.logb 2 ((S_M.det * Γ_star.det) / (Γ_X.det * Γ_Y.det)) : ℝ) : EReal) := by
    rw [hPMX_eq, hPMY_eq, brojaRedundancy_eq_closedForm μ_MX hS_MX μ_MY hS_MY hμ_eq hS_M_eq,
      hSM_sub]
  have huix : brojaUniqueInfoX P_MX P_MY =
      (((2 : ℝ)⁻¹ * ∑ i, max (Real.logb 2 (genEigenvalues Γ_X Γ_Y hY_herm i)) 0 : ℝ) : EReal) := by
    rw [hPMX_eq, hPMY_eq]
    exact brojaUniqueInfoX_eq_closedForm μ_MX hS_MX μ_MY hS_MY hμ_eq hS_M_eq
  have huiy : brojaUniqueInfoY P_MX P_MY =
      (((2 : ℝ)⁻¹ * ∑ i, max (-Real.logb 2 (genEigenvalues Γ_X Γ_Y hY_herm i)) 0 : ℝ) :
        EReal) := by
    rw [hPMX_eq, hPMY_eq]
    exact brojaUniqueInfoY_eq_closedForm μ_MX hS_MX μ_MY hS_MY hμ_eq hS_M_eq
  have hsi : brojaSynergy P_MXY =
      (((2 : ℝ)⁻¹ * Real.logb 2 (Γ_star.det / Γ_XY.det) : ℝ) : EReal) :=
    brojaSynergy_eq_closedForm μ hS
  have he : Measurable eTriple := by dsimp only [eTriple]; fun_prop
  have _ : IsProbabilityMeasure P_MXY :=
    ⟨by rw [Measure.map_apply he MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hfin_MXY : mutualInfoBase 2 Prod.fst Prod.snd P_MXY ≠ ⊤ := by
    have hlaw_MXY : HasLaw
        (fun q : EuclideanSpace ℝ ιM × EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιY ↦
          EuclideanSpace.sumEquivProd.symm (q.1, EuclideanSpace.sumEquivProd.symm q.2))
        (multivariateGaussian μ S) P_MXY := by
      refine ⟨(EuclideanSpace.sumEquivProd.symm.continuous.measurable.comp
        (measurable_fst.prodMk
          (EuclideanSpace.sumEquivProd.symm.continuous.measurable.comp
            measurable_snd))).aemeasurable, ?_⟩
      dsimp only [P_MXY]
      rw [Measure.map_map (by fun_prop) he]
      have hid : (fun q : EuclideanSpace ℝ ιM × EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιY ↦
          EuclideanSpace.sumEquivProd.symm (q.1, EuclideanSpace.sumEquivProd.symm q.2)) ∘
          eTriple = id := by
        ext x (i | (j | k)) <;> simp [eTriple]
      rw [hid, Measure.map_id]
    obtain ⟨_, _, hmi_MXY⟩ :=
      avgPostCov_and_mutualInfoBase_of_joint_multivariateGaussian 2
        (EuclideanSpace.sumEquivProd.symm.continuous.measurable.comp measurable_snd)
        μ S hS hlaw_MXY
    rw [Function.comp_def] at hmi_MXY
    have hle : mutualInfoBase 2 Prod.fst Prod.snd P_MXY ≤
        mutualInfoBase 2 Prod.fst
          (fun q : EuclideanSpace ℝ ιM × EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιY ↦
            EuclideanSpace.sumEquivProd.symm q.2) P_MXY := by
      have h1 : Prod.snd = (EuclideanSpace.sumEquivProd :
          EuclideanSpace ℝ (ιX ⊕ ιY) → EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιY) ∘
          (fun q : EuclideanSpace ℝ ιM × EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιY ↦
            EuclideanSpace.sumEquivProd.symm q.2) := by
        ext q <;> simp
      conv_lhs => rw [h1]
      exact mutualInfoBase_comp_le one_lt_two measurable_fst.aemeasurable
        (EuclideanSpace.sumEquivProd.symm.continuous.measurable.comp measurable_snd).aemeasurable
        measurable_id EuclideanSpace.sumEquivProd.continuous.measurable
    exact ne_top_of_le_ne_top (by rw [hmi_MXY]; exact EReal.coe_ne_top _) hle
  exact ⟨hri, huix, huiy, hsi, mutualInfo_eq_brojaPid_sum P_MXY hfin_MXY⟩

/-! ### 6. Remark 1 (`rem:blackwell`): Blackwell Optimality of `Z^\star` -/

/-- **Remark 1 (`rem:blackwell`, Blackwell optimality of the common Gaussian refinement
`Z^\star`)**:
any linear-Gaussian experiment `Z = H_Z (M - μ_M) + N_Z` (`R_Z ≻ 0`) whose posterior covariance
dominates both sources (`Γ_Z ≤ Γ_X` and `Γ_Z ≤ Γ_Y`) induces a compatible jointly Gaussian coupling
`Q_Z ∈ compatibleGaussianCouplings P_MX P_MY` satisfying
`I_2(M; Z^\star) = I_∪^{BROJA}(M; X, Y) ≤ I_{Q_Z}(M; X, Y) ≤ I_2(M; Z)`. -/
theorem optExperiment_blackwell_minimal {ιM ιX ιY ιZ : Type*}
    [Fintype ιM] [Fintype ιX] [Fintype ιY] [Fintype ιZ]
    [DecidableEq ιM] [DecidableEq ιX] [DecidableEq ιY] [DecidableEq ιZ]
    (μ_MX : EuclideanSpace ℝ (ιM ⊕ ιX)) {S_MX : Matrix (ιM ⊕ ιX) (ιM ⊕ ιX) ℝ} (hS_MX : S_MX.PosDef)
    (μ_MY : EuclideanSpace ℝ (ιM ⊕ ιY)) {S_MY : Matrix (ιM ⊕ ιY) (ιM ⊕ ιY) ℝ} (hS_MY : S_MY.PosDef)
    (hμ_eq : (EuclideanSpace.sumEquivProd μ_MX).1 = (EuclideanSpace.sumEquivProd μ_MY).1)
    (hS_M_eq : S_MX.submatrix Sum.inl Sum.inl = S_MY.submatrix Sum.inl Sum.inl)
    (H_Z : Matrix ιZ ιM ℝ) {R_Z : Matrix ιZ ιZ ℝ} (hR_Z : R_Z.PosDef)
    (hΓ_X : (linearChannelJointCov (S_MX.submatrix Sum.inl Sum.inl) H_Z R_Z).gaussianCondCov ≤
      S_MX.gaussianCondCov)
    (hΓ_Y : (linearChannelJointCov (S_MX.submatrix Sum.inl Sum.inl) H_Z R_Z).gaussianCondCov ≤
      S_MY.gaussianCondCov) :
    let P_MX := (multivariateGaussian μ_MX S_MX).map EuclideanSpace.sumEquivProd
    let P_MY := (multivariateGaussian μ_MY S_MY).map EuclideanSpace.sumEquivProd
    let S_M := S_MX.submatrix Sum.inl Sum.inl
    let μ_M := (EuclideanSpace.sumEquivProd μ_MX).1
    let H_Z_star := optExperimentGain S_M S_MX.gaussianCondCov S_MY.gaussianCondCov
      hS_MY.gaussianCondCov.isHermitian
    let P_MZ_star := (multivariateGaussian
      (EuclideanSpace.sumEquivProd.symm (μ_M, (0 : EuclideanSpace ℝ ιM)))
      (linearChannelJointCov S_M H_Z_star 1)).map EuclideanSpace.sumEquivProd
    let P_MZ := (multivariateGaussian
      (EuclideanSpace.sumEquivProd.symm (μ_M, (0 : EuclideanSpace ℝ ιZ)))
      (linearChannelJointCov S_M H_Z R_Z)).map EuclideanSpace.sumEquivProd
    ∃ Q_Z ∈ compatibleGaussianCouplings P_MX P_MY,
      mutualInfoBase 2 Prod.fst Prod.snd P_MZ_star = brojaUnionInfo P_MX P_MY ∧
        brojaUnionInfo P_MX P_MY ≤ mutualInfoBase 2 Prod.fst Prod.snd Q_Z ∧
        mutualInfoBase 2 Prod.fst Prod.snd Q_Z ≤ mutualInfoBase 2 Prod.fst Prod.snd P_MZ := by
  intro P_MX P_MY S_M μ_M H_Z_star P_MZ_star P_MZ
  obtain ⟨Q_Z, hQ_mem, hQ_le⟩ :=
    exists_compatibleGaussianCoupling_of_common_experiment μ_MX hS_MX μ_MY hS_MY
      hμ_eq hS_M_eq H_Z hR_Z hΓ_X hΓ_Y
  refine ⟨Q_Z, hQ_mem, ?_,
    brojaUnionInfo_le_of_mem (compatibleGaussianCouplings_subset P_MX P_MY hQ_mem), hQ_le⟩
  rw [mutualInfoBase_optExperiment μ_M hS_MX hS_MY.gaussianCondCov,
    brojaUnionInfo_eq_closedForm μ_MX hS_MX μ_MY hS_MY hμ_eq hS_M_eq]

end ClosedFormGaussianPid

end Papers.arxiv_2610_13464
