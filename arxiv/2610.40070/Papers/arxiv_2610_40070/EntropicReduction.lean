module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulysse Naepels, Paul Freulon, Victor M.
   Panaretos, "Graphical Modeling from Marginal Information via Optimal Transport",
   arXiv:2610.40070 (v1), https://arxiv.org/abs/2610.40070v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_40070.TransportReduction
public import PaperLib.Analysis.Matrix.LogDet

import PaperLib.Analysis.Matrix.LogDetConcavity
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Entropic Graphical OT Reduction, Uniqueness, Dependence Budget, and Weighted Costs

This module proves the reduction of the entropic multi-marginal graphical optimal transport problem
with centered Gaussian marginals (`prop:entropic-ot-gaussian`), existence and uniqueness of the
covariance and coupling solutions (`lem:uniqueness_entropic`), the dependence-budget
reformulation (`eq:dependence-budget`), and the reduction for general pairwise weighted interactions
(`subsec:weighted`, `eq:entropic-ot-weighted`).

## Main declarations

* `entropicCost`, `weightedCovObj`, `entropicCovObj`, `weightedCovObjEReal`,
  `weightedCovObjEReal_eq_of_posDef`, `weightedCovObjEReal_eq_top_of_not_posDef`,
  `entropicCovObj_eq_weightedCovObj_add`: entropic graphical objectives and covariance forms.
* `totalCorrelation_ne_top`, `totalCorrelation_eq_neg_log_det`,
  `klDiv_coupling_ge_and_not_posDef_top`: Gaussian KL minimization and total correlation formula.
* `existsUnique_weightedEntropicSolution`, `weightedSolution`, `graphSolution`,
  `weightedSolution_mem`, `weightedSolution_posDef`, `weightedSolution_blockDiag`,
  `weightedSolution_isMin`, `weightedSolution_isMin_ereal`, `eq_weightedSolution_of_isMin`,
  `graphSolution_mem`, `graphSolution_posDef`, `graphSolution_blockDiag`, `graphSolution_isMin`,
  `eq_graphSolution_of_isMin`: unique positive-definite variational minimizer and its API.
* `entropicOT_reduction`, `entropicOT_unique_coupling`, `dependenceBudget_reduction`,
  `weightedGroundCost`, `weightedFactorConst`, `weightedEntropicCost`, `weightedCost_reduction`:
  entropic reduction, unique Gaussian attainment, dependence budget, and weighted reduction.

## Source correspondence

* Section 2.2 (`multimargins_main.tex:113-140`) and Appendix A.2 (`appendix.tex:218-250`):
  `prop:entropic-ot-gaussian`, `eq:entropic-ot-gaussian`, `lem:uniqueness_entropic`,
  `eq:dependence-budget`.
* Section 2.4 (`multimargins_main.tex:185-206`): `subsec:weighted`, `eq:entropic-ot-weighted`.
-/

namespace Papers.arxiv_2610_40070

open MeasureTheory ProbabilityTheory InformationTheory Matrix Filter Topology
open scoped Kronecker ENNReal RealInnerProductSpace

public section

/-! ### Entropic Objectives and Gaussian Total Correlation -/

section EntropicObjectives

/-- Extended-real entropic graphical OT objective
`\int c_G\,d\pi + 2\varepsilon\,\mathrm{KL}(\pi \| N(0, \mathrm{diag}^*(\Sigma)))`. -/
noncomputable def entropicCost {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (S : Fin p → Matrix (Fin d) (Fin d) ℝ) (ε : ℝ)
    (π : Measure (EuclideanSpace ℝ (Fin p × Fin d))) : EReal :=
  ((∫ x, graphGroundCost G x ∂π : ℝ) : EReal) +
    ((ENNReal.ofReal (2 * ε) * klDiv π (multivariateGaussian 0 (blockDiagAdj S))).toEReal)

lemma entropicCost_def {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (S : Fin p → Matrix (Fin d) (Fin d) ℝ) (ε : ℝ)
    (π : Measure (EuclideanSpace ℝ (Fin p × Fin d))) :
    entropicCost G S ε π = ((∫ x, graphGroundCost G x ∂π : ℝ) : EReal) +
      ((ENNReal.ofReal (2 * ε) * klDiv π (multivariateGaussian 0 (blockDiagAdj S))).toEReal) := by
  rfl

/-- Real-valued weighted log-determinant covariance objective
`\langle L_w, C \rangle_F - \varepsilon \log \det C`. -/
noncomputable def weightedCovObj {p d : ℕ} (w : WeightTuple p d) (ε : ℝ)
    (C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) : ℝ :=
  frobInner (weightedLaplacian w) C - ε * Real.log C.det

lemma weightedCovObj_def {p d : ℕ} (w : WeightTuple p d) (ε : ℝ)
    (C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) :
    weightedCovObj w ε C = frobInner (weightedLaplacian w) C - ε * Real.log C.det := by rfl

/-- Real-valued entropic covariance objective
`\langle L, C \rangle_F - \varepsilon \log \det(\mathrm{diag}^*(\Sigma^{-1}) C)`. -/
noncomputable def entropicCovObj {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (S : Fin p → Matrix (Fin d) (Fin d) ℝ) (ε : ℝ)
    (C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) : ℝ :=
  frobInner (tensorLaplacian G d) C -
    ε * Real.log ((blockDiagAdj (fun i ↦ (S i)⁻¹) * C).det)

lemma entropicCovObj_def {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (S : Fin p → Matrix (Fin d) (Fin d) ℝ) (ε : ℝ)
    (C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) :
    entropicCovObj G S ε C = frobInner (tensorLaplacian G d) C -
      ε * Real.log ((blockDiagAdj (fun i ↦ (S i)⁻¹) * C).det) := by rfl

/-- Extended-real weighted covariance objective, equal to `⊤` outside `{C | C.PosDef}` when
`0 < ε`. -/
noncomputable def weightedCovObjEReal {p d : ℕ} (w : WeightTuple p d)
    (S : Fin p → Matrix (Fin d) (Fin d) ℝ) (ε : ℝ)
    (C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) : EReal :=
  (frobInner (weightedLaplacian w) C : EReal) +
    (ε : EReal) * (Matrix.negLogDetEReal C + (Real.log (blockDiagAdj S).det : EReal))

lemma weightedCovObjEReal_def {p d : ℕ} (w : WeightTuple p d)
    (S : Fin p → Matrix (Fin d) (Fin d) ℝ) (ε : ℝ)
    (C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) :
    weightedCovObjEReal w S ε C = (frobInner (weightedLaplacian w) C : EReal) +
      (ε : EReal) * (Matrix.negLogDetEReal C + (Real.log (blockDiagAdj S).det : EReal)) := by
  rfl

theorem weightedCovObjEReal_eq_of_posDef {p d : ℕ} (w : WeightTuple p d)
    (S : Fin p → Matrix (Fin d) (Fin d) ℝ) (ε : ℝ)
    {C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ} (hC : C.PosDef) :
    weightedCovObjEReal w S ε C =
      ((weightedCovObj w ε C + ε * Real.log (blockDiagAdj S).det : ℝ) : EReal) := by
  rw [weightedCovObjEReal_def, Matrix.negLogDetEReal_of_posDef hC, weightedCovObj_def]
  norm_cast
  ring

theorem weightedCovObjEReal_eq_top_of_not_posDef {p d : ℕ} (w : WeightTuple p d)
    (S : Fin p → Matrix (Fin d) (Fin d) ℝ) {ε : ℝ} (hε : 0 < ε)
    {C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ} (hC : ¬ C.PosDef) :
    weightedCovObjEReal w S ε C = ⊤ := by
  rw [weightedCovObjEReal_def, Matrix.negLogDetEReal_of_not_posDef hC, EReal.top_add_coe,
    EReal.coe_mul_top_of_pos hε, EReal.coe_add_top]

theorem entropicCovObj_eq_weightedCovObj_add {p d : ℕ} (G : SimpleGraph (Fin p))
    [DecidableRel G.Adj] {S : Fin p → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ i, (S i).PosDef)
    (ε : ℝ) {C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ} (hC : C.PosDef) :
    entropicCovObj G S ε C =
      weightedCovObj (defaultGraphWeights G d) ε C + ε * Real.log (blockDiagAdj S).det := by
  have hS_block : (blockDiagAdj S).PosDef := blockDiagAdj_posDef hS
  have hSinv_det : (blockDiagAdj (fun i ↦ (S i)⁻¹)).det = (blockDiagAdj S).det⁻¹ := by
    simp [det_blockDiagAdj, Matrix.det_nonsing_inv, Finset.prod_inv_distrib]
  rw [entropicCovObj_def, weightedCovObj_def, weightedLaplacian_defaultGraphWeights,
    Matrix.det_mul, hSinv_det, inv_mul_eq_div, Real.log_div hC.det_pos.ne' hS_block.det_pos.ne']
  ring

theorem totalCorrelation_ne_top {p d : ℕ} {S : Fin p → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).PosDef) {C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ} (hC : C.PosDef) :
    totalCorrelation S C ≠ ⊤ := by
  rw [totalCorrelation_def]
  exact klDiv_multivariateGaussian_ne_top hC (blockDiagAdj_posDef hS)

private lemma trace_inv_blockDiagAdj_mul_of_mem {p d : ℕ}
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ i, (S i).PosDef)
    {C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ} (hC : C ∈ CovConstraintSet S) :
    ((blockDiagAdj S)⁻¹ * C).trace = (Fintype.card (Fin p × Fin d) : ℝ) := by
  have hunit : ∀ i, IsUnit (S i).det := fun i ↦ isUnit_iff_ne_zero.mpr (hS i).det_pos.ne'
  rw [inv_blockDiagAdj S hunit]
  have htr : ∀ M : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ,
      M.trace = ∑ i : Fin p, (blockDiag M i).trace := fun M ↦ by
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, blockDiag_apply]
  rw [htr]
  have hmul_diag : ∀ i : Fin p,
      blockDiag ((blockDiagAdj fun i ↦ (S i)⁻¹) * C) i = (S i)⁻¹ * blockDiag C i := fun i ↦ by
    rw [← blockOffDiag_self, blockDiag_mul_blockDiagAdj, blockOffDiag_self]
  have hdiag : ∀ i : Fin p, (S i)⁻¹ * blockDiag C i = 1 := fun i ↦ by
    rw [(mem_covConstraintSet_iff.mp hC).2]
    exact Matrix.nonsing_inv_mul (S i) (hunit i)
  simp [hmul_diag, hdiag, Fintype.card_prod]

theorem totalCorrelation_eq_neg_log_det {p d : ℕ} {S : Fin p → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).PosDef) {C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ}
    (hC_mem : C ∈ CovConstraintSet S) (hC : C.PosDef) {ε : ℝ} (_hε : 0 < ε) :
    totalCorrelation S C ≠ ⊤ ∧
      2 * ε * (totalCorrelation S C).toReal =
        -ε * Real.log ((blockDiagAdj (fun i ↦ (S i)⁻¹) * C).det) := by
  have hne : totalCorrelation S C ≠ ⊤ := totalCorrelation_ne_top hS hC
  have hS_block : (blockDiagAdj S).PosDef := blockDiagAdj_posDef hS
  have hSinv_det : (blockDiagAdj (fun i ↦ (S i)⁻¹)).det = (blockDiagAdj S).det⁻¹ := by
    simp [det_blockDiagAdj, Matrix.det_nonsing_inv, Finset.prod_inv_distrib]
  refine ⟨hne, ?_⟩
  rw [totalCorrelation_def, toReal_klDiv_multivariateGaussian_same_mean 0 hC hS_block,
    trace_inv_blockDiagAdj_mul_of_mem hS hC_mem, sub_add_cancel,
    Real.log_div hS_block.det_pos.ne' hC.det_pos.ne', Matrix.det_mul, hSinv_det,
    Real.log_mul (inv_ne_zero hS_block.det_pos.ne') hC.det_pos.ne', Real.log_inv]
  ring

private lemma klDiv_eq_top_of_not_posDef_coupling {p d : ℕ}
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ i, (S i).PosDef)
    {μ : Fin p → Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : ∀ i, μ i = multivariateGaussian 0 (S i))
    {π : Measure (EuclideanSpace ℝ (Fin p × Fin d))} (hπ : π ∈ CouplingSet μ)
    (hnpd : ¬ (TauCeti.covMatrix π).PosDef) :
    klDiv π (multivariateGaussian 0 (blockDiagAdj S)) = ⊤ := by
  have : IsProbabilityMeasure π := (mem_couplingSet_iff.mp hπ).1
  have hmem := memLp_two_of_mem_couplingSet hμ hπ
  have hm0 := integral_of_mem_couplingSet hμ hπ
  set C := TauCeti.covMatrix π
  have hC_herm : C.IsHermitian := TauCeti.isHermitian_covMatrix π
  have hC_psd : C.PosSemidef := TauCeti.posSemidef_covMatrix π hmem
  have hex : ∃ v : Fin p × Fin d → ℝ, v ≠ 0 ∧ v ⬝ᵥ C *ᵥ v = 0 := by
    by_contra hall
    push Not at hall
    apply hnpd
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hC_herm, fun {v} hv ↦ lt_of_le_of_ne ?_ ?_⟩
    · simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hC_psd).2 v
    · simpa [star_trivial] using (hall v hv).symm
  obtain ⟨v, hv0, hv_quad⟩ := hex
  let u : EuclideanSpace ℝ (Fin p × Fin d) := WithLp.toLp 2 v
  have hu0 : u ≠ 0 := fun h0 ↦ hv0 (by
    ext q; exact congrArg (fun z : EuclideanSpace ℝ (Fin p × Fin d) ↦ z.ofLp q) h0)
  have hu_mem : MemLp (fun x : EuclideanSpace ℝ (Fin p × Fin d) ↦ ⟪u, x⟫) 2 π :=
    (innerSL ℝ u).comp_memLp' hmem
  have hint_sq : Integrable (fun x : EuclideanSpace ℝ (Fin p × Fin d) ↦ ⟪u, x⟫ ^ 2) π := by
    have h := (memLp_two_iff_integrable_sq_norm hu_mem.aestronglyMeasurable).mp hu_mem
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hvar0 : ∫ x : EuclideanSpace ℝ (Fin p × Fin d), ⟪u, x⟫ ^ 2 ∂π = 0 := by
    have hbilin : covarianceBilin π u u = 0 := by
      rw [TauCeti.covarianceBilin_eq_covMatrix π hmem u u]
      have hdot : ⟪u, C.toEuclideanLin u⟫ = v ⬝ᵥ C *ᵥ v := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
          dotProduct, u]
        exact Finset.sum_congr rfl fun q _ ↦ mul_comm _ _
      rw [hdot, hv_quad]
    have hmean0 : ∫ x : EuclideanSpace ℝ (Fin p × Fin d), ⟪u, x⟫ ∂π = 0 := by
      have h := (innerSL ℝ u).integral_comp_comm (hmem.integrable one_le_two)
      simpa [hm0] using h
    rw [covarianceBilin_apply_eq_cov hmem u u] at hbilin
    have hcov_var : cov[fun x ↦ ⟪u, x⟫, fun x ↦ ⟪u, x⟫; π] =
        Var[fun x ↦ ⟪u, x⟫; π] := covariance_self hu_mem.aemeasurable
    rw [hcov_var, variance_eq_integral hu_mem.aemeasurable] at hbilin
    simpa [hmean0] using hbilin
  have hae0 : (fun x : EuclideanSpace ℝ (Fin p × Fin d) ↦ ⟪u, x⟫) =ᵐ[π] 0 := by
    have hsq0 : (fun x : EuclideanSpace ℝ (Fin p × Fin d) ↦ ⟪u, x⟫ ^ 2) =ᵐ[π] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hint_sq).mp hvar0
    filter_upwards [hsq0] with x hx
    exact sq_eq_zero_iff.mp hx
  set K : Set (EuclideanSpace ℝ (Fin p × Fin d)) := {x | ⟪u, x⟫ = 0}
  have hK_pi : π K = 1 := by
    dsimp only [K]
    have hKm : MeasurableSet {x : EuclideanSpace ℝ (Fin p × Fin d) | ⟪u, x⟫ = 0} :=
      (isClosed_eq (by fun_prop) continuous_const).measurableSet
    rw [← prob_compl_eq_zero_iff hKm]
    exact measure_mono_null (fun x hx ↦ hx) (ae_iff.mp hae0)
  have hK_vol : volume K = 0 := by
    have hker : K = (LinearMap.ker (innerSL ℝ u).toLinearMap : Set _) := by
      ext x; simp [K, LinearMap.mem_ker]
    have hne_top : LinearMap.ker (innerSL ℝ u).toLinearMap ≠ ⊤ := fun htop ↦ by
      have hu_ker : u ∈ LinearMap.ker (innerSL ℝ u).toLinearMap := htop.symm ▸ Submodule.mem_top
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
        real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hu_ker
      exact hu0 hu_ker
    rw [hker]
    exact Measure.addHaar_submodule volume _ hne_top
  refine klDiv_of_not_ac fun hac ↦ one_ne_zero (hK_pi ▸ hac
    ((multivariateGaussian_absolutelyContinuous_volume 0 (blockDiagAdj_posDef hS)) hK_vol))

theorem klDiv_coupling_ge_and_not_posDef_top {p d : ℕ}
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ i, (S i).PosDef)
    {μ : Fin p → Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : ∀ i, μ i = multivariateGaussian 0 (S i))
    {π : Measure (EuclideanSpace ℝ (Fin p × Fin d))} (hπ : π ∈ CouplingSet μ) :
    (¬ (TauCeti.covMatrix π).PosDef →
        klDiv π (multivariateGaussian 0 (blockDiagAdj S)) = ⊤) ∧
      ((TauCeti.covMatrix π).PosDef →
        totalCorrelation S (TauCeti.covMatrix π) ≤
          klDiv π (multivariateGaussian 0 (blockDiagAdj S)) ∧
        (klDiv π (multivariateGaussian 0 (blockDiagAdj S)) =
            totalCorrelation S (TauCeti.covMatrix π) ↔
          π = multivariateGaussian 0 (TauCeti.covMatrix π))) := by
  refine ⟨klDiv_eq_top_of_not_posDef_coupling hS hμ hπ, fun hpd ↦ ?_⟩
  have : IsProbabilityMeasure π := (mem_couplingSet_iff.mp hπ).1
  have hmem := memLp_two_of_mem_couplingSet hμ hπ
  have hm0 := integral_of_mem_couplingSet hμ hπ
  have hS_block : (blockDiagAdj S).PosDef := blockDiagAdj_posDef hS
  have hle : totalCorrelation S (TauCeti.covMatrix π) ≤
      klDiv π (multivariateGaussian 0 (blockDiagAdj S)) := by
    have hmean : multivariateGaussian (0 : EuclideanSpace ℝ (Fin p × Fin d))
        (TauCeti.covMatrix π) = multivariateGaussian (∫ x, x ∂π) (TauCeti.covMatrix π) := by
      rw [hm0]
    rw [totalCorrelation_def, hmean]
    exact klDiv_multivariateGaussian_covMatrix_le_klDiv hmem hpd 0 hS_block
  refine ⟨hle, fun heq ↦ ?_, fun hpi ↦ ?_⟩
  · have hfin : klDiv π (multivariateGaussian 0 (blockDiagAdj S)) ≠ ⊤ :=
      heq ▸ totalCorrelation_ne_top hS hpd
    have hiff := klDiv_eq_klDiv_multivariateGaussian_covMatrix_iff hmem hpd hS_block hfin
    rw [hm0, ← totalCorrelation_def S] at hiff
    exact hiff.mp heq
  · rw [totalCorrelation_def, ← hpi]

end EntropicObjectives

/-! ### Existence, Uniqueness, and Solution Operators -/

section WeightedSolutionAPI

/-- Existence and uniqueness of the solution to the weighted log-determinant minimization problem
over `CovConstraintSet S` (`lem:uniqueness_entropic`). -/
theorem existsUnique_weightedEntropicSolution {p d : ℕ} (w : WeightTuple p d)
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : 0 < ε) (hS : ∀ i, (S i).PosDef) :
    ∃! Copt : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ,
      Copt ∈ CovConstraintSet S ∧ Copt.PosDef ∧
        ∀ C ∈ CovConstraintSet S, C.PosDef → weightedCovObj w ε Copt ≤ weightedCovObj w ε C := by
  let K := CovConstraintSet S
  let A₀ := blockDiagAdj S
  have hA₀_mem : A₀ ∈ K := blockDiagAdj_mem_covConstraintSet fun i ↦ (hS i).posSemidef
  have hA₀_pd : A₀.PosDef := blockDiagAdj_posDef hS
  have hlin_cont : Continuous (fun C ↦ frobInner (weightedLaplacian w) C) :=
    continuous_frobInner_left (weightedLaplacian w)
  obtain ⟨Cm, _, hCm_min⟩ := (covConstraintSet_isCompact S).exists_isMinOn ⟨A₀, hA₀_mem⟩
    hlin_cont.continuousOn
  set m : ℝ := frobInner (weightedLaplacian w) Cm
  set v₀ : ℝ := weightedCovObj w ε A₀
  set δ : ℝ := Real.exp ((m - v₀) / ε)
  have hδ_pos : 0 < δ := Real.exp_pos _
  let K₀ : Set (Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) := K ∩ {C | δ ≤ C.det}
  have hK₀_comp : IsCompact K₀ :=
    (covConstraintSet_isCompact S).inter_right
      (isClosed_le continuous_const continuous_id.matrix_det)
  have hA₀_K₀ : A₀ ∈ K₀ := by
    refine ⟨hA₀_mem, ?_⟩
    have hm_le : m ≤ frobInner (weightedLaplacian w) A₀ := hCm_min hA₀_mem
    have hlog : (m - v₀) / ε ≤ Real.log A₀.det := by
      rw [div_le_iff₀ hε]
      simp only [v₀, weightedCovObj_def]
      linarith
    exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log hA₀_pd.det_pos)
  have hK₀_cont : ContinuousOn (weightedCovObj w ε) K₀ := by
    have hfun : weightedCovObj w ε =
        fun C ↦ frobInner (weightedLaplacian w) C - ε * Real.log C.det := by
      ext C; exact weightedCovObj_def w ε C
    rw [hfun]
    refine hlin_cont.continuousOn.sub (continuousOn_const.mul ?_)
    intro C hC
    exact ((continuous_id.matrix_det.continuousAt.continuousWithinAt).log
      (lt_of_lt_of_le hδ_pos hC.2).ne')
  obtain ⟨Copt, hCopt_mem, hCopt_min⟩ := hK₀_comp.exists_isMinOn ⟨A₀, hA₀_K₀⟩ hK₀_cont
  have hCopt_pd : Copt.PosDef :=
    (mem_covConstraintSet_iff.mp hCopt_mem.1).1.posDef_iff_det_ne_zero.mpr
      (lt_of_lt_of_le hδ_pos hCopt_mem.2).ne'
  have hCopt_min_all : ∀ C ∈ K, C.PosDef → weightedCovObj w ε Copt ≤ weightedCovObj w ε C := by
    intro C hC hCpd
    by_cases hC_K₀ : δ ≤ C.det
    · exact hCopt_min ⟨hC, hC_K₀⟩
    · have hlt : Real.log C.det < (m - v₀) / ε := by
        rw [not_le] at hC_K₀
        simpa [δ, Real.log_exp] using Real.log_lt_log hCpd.det_pos hC_K₀
      have hmul : Real.log C.det * ε < m - v₀ := (lt_div_iff₀ hε).mp hlt
      have hmC : m ≤ frobInner (weightedLaplacian w) C := hCm_min hC
      have hv₀_lt : v₀ < weightedCovObj w ε C := by
        simp only [weightedCovObj_def]
        linarith
      exact (hCopt_min hA₀_K₀).trans hv₀_lt.le
  refine ⟨Copt, ⟨hCopt_mem.1, hCopt_pd, hCopt_min_all⟩, ?_⟩
  rintro C ⟨hC_mem, hC_pd, hC_min⟩
  by_contra hne
  let M : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ := (2⁻¹ : ℝ) • C + (2⁻¹ : ℝ) • Copt
  have hhalf : (0 : ℝ) < 2⁻¹ := by norm_num
  have hM_mem : M ∈ K :=
    covConstraintSet_convex S hC_mem hCopt_mem.1 hhalf.le hhalf.le (by norm_num)
  have hM_pd : M.PosDef := (hC_pd.smul hhalf).add (hCopt_pd.smul hhalf)
  have hdet_gt : (1 - (2⁻¹ : ℝ)) * Real.log C.det + (2⁻¹ : ℝ) * Real.log Copt.det <
      Real.log M.det := by
    simpa [M, show (1 - (2⁻¹ : ℝ)) = 2⁻¹ by norm_num] using
      Matrix.PosDef.strictConcave_logDet hC_pd hCopt_pd hne hhalf (by norm_num)
  have hlin_M : frobInner (weightedLaplacian w) M =
      2⁻¹ * frobInner (weightedLaplacian w) C + 2⁻¹ * frobInner (weightedLaplacian w) Copt := by
    simp only [M, frobInner_add_right, frobInner_smul_right]
  have hobj_lt : weightedCovObj w ε M <
      2⁻¹ * weightedCovObj w ε C + 2⁻¹ * weightedCovObj w ε Copt := by
    have := mul_lt_mul_of_pos_left hdet_gt hε
    simp only [weightedCovObj_def, hlin_M]
    linarith
  linarith [hC_min M hM_mem hM_pd, hCopt_min_all M hM_mem hM_pd]

/-- Unique minimizer `C_{\underline{w}}^\varepsilon` of the weighted entropic covariance problem
over `CovConstraintSet S` (defaulting to `1` when `ε ≤ 0` or a marginal block is not `PosDef`). -/
noncomputable def weightedSolution {p d : ℕ} (w : WeightTuple p d)
    (S : Fin p → Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ := by
  classical
  exact if h : 0 < ε ∧ ∀ i, (S i).PosDef then
    Classical.choose (existsUnique_weightedEntropicSolution w h.1 h.2).exists
  else 1

/-- Unique minimizer `C^\varepsilon_G` of the graph entropic covariance problem. -/
noncomputable def graphSolution {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (S : Fin p → Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ :=
  weightedSolution (defaultGraphWeights G d) S ε

lemma graphSolution_def {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (S : Fin p → Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    graphSolution G S ε = weightedSolution (defaultGraphWeights G d) S ε := by rfl

private lemma weightedSolution_spec {p d : ℕ} (w : WeightTuple p d)
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : 0 < ε) (hS : ∀ i, (S i).PosDef) :
    weightedSolution w S ε ∈ CovConstraintSet S ∧
      (weightedSolution w S ε).PosDef ∧
      ∀ C ∈ CovConstraintSet S, C.PosDef →
        weightedCovObj w ε (weightedSolution w S ε) ≤ weightedCovObj w ε C := by
  have h : 0 < ε ∧ ∀ i, (S i).PosDef := ⟨hε, hS⟩
  have heq : weightedSolution w S ε =
      Classical.choose (existsUnique_weightedEntropicSolution w h.1 h.2).exists := by
    rw [weightedSolution, dite_eq_left h]
  rw [heq]
  exact Classical.choose_spec (existsUnique_weightedEntropicSolution w h.1 h.2).exists

lemma weightedSolution_mem {p d : ℕ} (w : WeightTuple p d)
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : 0 < ε) (hS : ∀ i, (S i).PosDef) :
    weightedSolution w S ε ∈ CovConstraintSet S :=
  (weightedSolution_spec w hε hS).1

lemma weightedSolution_posDef {p d : ℕ} (w : WeightTuple p d)
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : 0 < ε) (hS : ∀ i, (S i).PosDef) :
    (weightedSolution w S ε).PosDef :=
  (weightedSolution_spec w hε hS).2.1

lemma weightedSolution_blockDiag {p d : ℕ} (w : WeightTuple p d)
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : 0 < ε) (hS : ∀ i, (S i).PosDef) :
    blockDiag (weightedSolution w S ε) = S :=
  (mem_covConstraintSet_iff.mp (weightedSolution_mem w hε hS)).2

lemma weightedSolution_isMin {p d : ℕ} (w : WeightTuple p d)
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : 0 < ε) (hS : ∀ i, (S i).PosDef)
    {C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ} (hC_mem : C ∈ CovConstraintSet S)
    (hC_pd : C.PosDef) :
    weightedCovObj w ε (weightedSolution w S ε) ≤ weightedCovObj w ε C :=
  (weightedSolution_spec w hε hS).2.2 C hC_mem hC_pd

lemma weightedSolution_isMin_ereal {p d : ℕ} (w : WeightTuple p d)
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : 0 < ε) (hS : ∀ i, (S i).PosDef)
    {C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ} (hC_mem : C ∈ CovConstraintSet S) :
    weightedCovObjEReal w S ε (weightedSolution w S ε) ≤ weightedCovObjEReal w S ε C := by
  by_cases hC_pd : C.PosDef
  · rw [weightedCovObjEReal_eq_of_posDef w S ε (weightedSolution_posDef w hε hS),
      weightedCovObjEReal_eq_of_posDef w S ε hC_pd, EReal.coe_le_coe_iff]
    linarith [weightedSolution_isMin w hε hS hC_mem hC_pd]
  · rw [weightedCovObjEReal_eq_top_of_not_posDef w S hε hC_pd]
    exact le_top

lemma eq_weightedSolution_of_isMin {p d : ℕ} (w : WeightTuple p d)
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : 0 < ε) (hS : ∀ i, (S i).PosDef)
    {C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ} (hC_mem : C ∈ CovConstraintSet S)
    (hC_pd : C.PosDef)
    (hmin : ∀ B ∈ CovConstraintSet S, B.PosDef → weightedCovObj w ε C ≤ weightedCovObj w ε B) :
    C = weightedSolution w S ε :=
  (existsUnique_weightedEntropicSolution w hε hS).unique ⟨hC_mem, hC_pd, hmin⟩
    (weightedSolution_spec w hε hS)

lemma graphSolution_mem {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : 0 < ε) (hS : ∀ i, (S i).PosDef) :
    graphSolution G S ε ∈ CovConstraintSet S :=
  weightedSolution_mem _ hε hS

lemma graphSolution_posDef {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : 0 < ε) (hS : ∀ i, (S i).PosDef) :
    (graphSolution G S ε).PosDef :=
  weightedSolution_posDef _ hε hS

lemma graphSolution_blockDiag {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : 0 < ε) (hS : ∀ i, (S i).PosDef) :
    blockDiag (graphSolution G S ε) = S :=
  weightedSolution_blockDiag _ hε hS

lemma graphSolution_isMin {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : 0 < ε) (hS : ∀ i, (S i).PosDef)
    {C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ} (hC_mem : C ∈ CovConstraintSet S)
    (hC_pd : C.PosDef) :
    entropicCovObj G S ε (graphSolution G S ε) ≤ entropicCovObj G S ε C := by
  rw [entropicCovObj_eq_weightedCovObj_add G hS ε (graphSolution_posDef G hε hS),
    entropicCovObj_eq_weightedCovObj_add G hS ε hC_pd, graphSolution_def]
  exact add_le_add (weightedSolution_isMin (defaultGraphWeights G d) hε hS hC_mem hC_pd) le_rfl

lemma eq_graphSolution_of_isMin {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : 0 < ε) (hS : ∀ i, (S i).PosDef)
    {C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ} (hC_mem : C ∈ CovConstraintSet S)
    (hC_pd : C.PosDef)
    (hmin : ∀ B ∈ CovConstraintSet S, B.PosDef →
      entropicCovObj G S ε C ≤ entropicCovObj G S ε B) :
    C = graphSolution G S ε := by
  rw [graphSolution_def]
  refine eq_weightedSolution_of_isMin (defaultGraphWeights G d) hε hS hC_mem hC_pd ?_
  intro B hB_mem hB_pd
  have hle := hmin B hB_mem hB_pd
  rw [entropicCovObj_eq_weightedCovObj_add G hS ε hC_pd,
    entropicCovObj_eq_weightedCovObj_add G hS ε hB_pd] at hle
  linarith

end WeightedSolutionAPI

/-! ### Entropic Reduction, Dependence Budget, and Weighted Reduction -/

section EntropicAndWeighted

private lemma ereal_coe_add_left_cancel {x : ℝ} {y z : EReal}
    (h : (x : EReal) + y = (x : EReal) + z) : y = z := by
  cases y <;> cases z <;> simp_all [← EReal.coe_add]

private lemma generic_entropic_reduction {p d : ℕ} (w : WeightTuple p d)
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ i, (S i).PosDef)
    {μ : Fin p → Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : ∀ i, μ i = multivariateGaussian 0 (S i)) {ε : ℝ} (hε : 0 < ε)
    (costInt : Measure (EuclideanSpace ℝ (Fin p × Fin d)) → ℝ) (c₀ : ℝ)
    (hcost : ∀ π ∈ CouplingSet μ,
      costInt π = c₀ + frobInner (weightedLaplacian w) (TauCeti.covMatrix π)) :
    let obj : Measure (EuclideanSpace ℝ (Fin p × Fin d)) → EReal := fun π ↦
      ((costInt π : ℝ) : EReal) +
        (ENNReal.ofReal (2 * ε) * klDiv π (multivariateGaussian 0 (blockDiagAdj S))).toEReal
    let Copt := weightedSolution w S ε
    let πopt := multivariateGaussian 0 Copt
    sInf { v : EReal | ∃ π ∈ CouplingSet μ, v = obj π } =
        ((c₀ : ℝ) : EReal) + weightedCovObjEReal w S ε Copt ∧
      sInf { v : EReal | ∃ π ∈ CouplingSet μ, v = obj π } =
        sInf { v : EReal | ∃ C ∈ CovConstraintSet S,
          v = ((c₀ : ℝ) : EReal) + weightedCovObjEReal w S ε C } ∧
      πopt ∈ CouplingSet μ ∧ obj πopt = sInf { v : EReal | ∃ π ∈ CouplingSet μ, v = obj π } ∧
      ∀ π ∈ CouplingSet μ,
        obj π = sInf { v : EReal | ∃ π ∈ CouplingSet μ, v = obj π } → π = πopt := by
  intro obj Copt πopt
  have hS_psd : ∀ i, (S i).PosSemidef := fun i ↦ (hS i).posSemidef
  have hCopt_mem : Copt ∈ CovConstraintSet S := weightedSolution_mem w hε hS
  have hCopt_pd : Copt.PosDef := weightedSolution_posDef w hε hS
  have hπopt_mem : πopt ∈ CouplingSet μ := by
    simpa only [← funext hμ] using multivariateGaussian_mem_couplingSet hCopt_mem
  have hS_block : (blockDiagAdj S).PosDef := blockDiagAdj_posDef hS
  have hSinv_det : (blockDiagAdj (fun i ↦ (S i)⁻¹)).det = (blockDiagAdj S).det⁻¹ := by
    simp [det_blockDiagAdj, Matrix.det_nonsing_inv, Finset.prod_inv_distrib]
  have hgauss_eq : ∀ C ∈ CovConstraintSet S,
      obj (multivariateGaussian 0 C) = ((c₀ : ℝ) : EReal) + weightedCovObjEReal w S ε C := by
    intro C hC
    have hπC : multivariateGaussian 0 C ∈ CouplingSet μ := by
      simpa only [← funext hμ] using multivariateGaussian_mem_couplingSet hC
    have hc := hcost (multivariateGaussian 0 C) hπC
    rw [TauCeti.Probability.covMatrix_multivariateGaussian 0
      (mem_covConstraintSet_iff.mp hC).1] at hc
    by_cases hC_pd : C.PosDef
    · have htc := totalCorrelation_eq_neg_log_det hS hC hC_pd hε
      have hmul_ne : ENNReal.ofReal (2 * ε) * totalCorrelation S C ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top htc.1
      have htc_er : (ENNReal.ofReal (2 * ε) * totalCorrelation S C).toEReal =
          ((2 * ε * (totalCorrelation S C).toReal : ℝ) : EReal) := by
        rw [← EReal.coe_ennreal_toReal hmul_ne, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by linarith)]
      rw [show obj (multivariateGaussian 0 C) =
          ((costInt (multivariateGaussian 0 C) : ℝ) : EReal) +
            (ENNReal.ofReal (2 * ε) * totalCorrelation S C).toEReal by
          rw [totalCorrelation_def],
        hc, htc_er, htc.2, Matrix.det_mul, hSinv_det,
        Real.log_mul (inv_ne_zero hS_block.det_pos.ne') hC_pd.det_pos.ne', Real.log_inv,
        weightedCovObjEReal_eq_of_posDef w S ε hC_pd, weightedCovObj_def]
      norm_cast; ring
    · have hkl : klDiv (multivariateGaussian 0 C) (multivariateGaussian 0 (blockDiagAdj S)) =
          ⊤ := by
        have hcov : TauCeti.covMatrix (multivariateGaussian 0 C) = C :=
          TauCeti.Probability.covMatrix_multivariateGaussian 0 (mem_covConstraintSet_iff.mp hC).1
        exact (klDiv_coupling_ge_and_not_posDef_top hS hμ hπC).1 (by rwa [hcov])
      have hof0 : ENNReal.ofReal (2 * ε) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by linarith)
      simp only [obj, hkl, ENNReal.mul_top hof0, EReal.coe_ennreal_top, EReal.coe_add_top,
        weightedCovObjEReal_eq_top_of_not_posDef w S hε hC_pd]
  have hlb : ∀ π ∈ CouplingSet μ,
      ((c₀ : ℝ) : EReal) + weightedCovObjEReal w S ε (TauCeti.covMatrix π) ≤ obj π := by
    intro π hπ
    have hC_mem := covMatrix_mem_covConstraintSet hS_psd hμ hπ
    have hkl := klDiv_coupling_ge_and_not_posDef_top hS hμ hπ
    by_cases hpd : (TauCeti.covMatrix π).PosDef
    · have hπC : multivariateGaussian 0 (TauCeti.covMatrix π) ∈ CouplingSet μ := by
        simpa only [← funext hμ] using multivariateGaussian_mem_couplingSet hC_mem
      have hc1 := hcost π hπ
      have hc2 := hcost (multivariateGaussian 0 (TauCeti.covMatrix π)) hπC
      rw [TauCeti.Probability.covMatrix_multivariateGaussian 0
        (mem_covConstraintSet_iff.mp hC_mem).1] at hc2
      rw [← hgauss_eq (TauCeti.covMatrix π) hC_mem]
      simp only [obj, hc1, hc2]
      exact add_le_add le_rfl (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
        (mul_le_mul_of_nonneg_left
          (by simpa [totalCorrelation_def] using (hkl.2 hpd).1) zero_le))
    · have hof0 : ENNReal.ofReal (2 * ε) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by linarith)
      simp only [obj, hkl.1 hpd, ENNReal.mul_top hof0, EReal.coe_ennreal_top, EReal.coe_add_top]
      exact le_top
  have hinf1 : sInf { v : EReal | ∃ π ∈ CouplingSet μ, v = obj π } =
      ((c₀ : ℝ) : EReal) + weightedCovObjEReal w S ε Copt := by
    refine le_antisymm ?_ (le_sInf fun v ⟨π, hπ, hv⟩ ↦ ?_)
    · rw [← hgauss_eq Copt hCopt_mem]
      exact sInf_le ⟨πopt, hπopt_mem, rfl⟩
    · rw [hv]
      have hC_mem := covMatrix_mem_covConstraintSet hS_psd hμ hπ
      exact (add_le_add le_rfl (weightedSolution_isMin_ereal w hε hS hC_mem)).trans (hlb π hπ)
  have hinf2 : sInf { v : EReal | ∃ π ∈ CouplingSet μ, v = obj π } =
      sInf { v : EReal | ∃ C ∈ CovConstraintSet S,
        v = ((c₀ : ℝ) : EReal) + weightedCovObjEReal w S ε C } := by
    rw [hinf1]
    refine le_antisymm (le_sInf fun v ⟨C, hC, hv⟩ ↦ hv ▸
      add_le_add le_rfl (weightedSolution_isMin_ereal w hε hS hC))
      (sInf_le ⟨Copt, hCopt_mem, rfl⟩)
  refine ⟨hinf1, hinf2, hπopt_mem, (hgauss_eq Copt hCopt_mem).trans hinf1.symm, fun π hπ hv ↦ ?_⟩
  have hC_mem := covMatrix_mem_covConstraintSet hS_psd hμ hπ
  have hkl := klDiv_coupling_ge_and_not_posDef_top hS hμ hπ
  have hval_ne_top : sInf { v : EReal | ∃ π ∈ CouplingSet μ, v = obj π } ≠ ⊤ := by
    rw [hinf1, weightedCovObjEReal_eq_of_posDef w S ε hCopt_pd, ← EReal.coe_add]
    exact EReal.coe_ne_top _
  have hC_pd : (TauCeti.covMatrix π).PosDef := by
    by_contra hnpd
    have hof0 : ENNReal.ofReal (2 * ε) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by linarith)
    have htop : obj π = ⊤ := by
      simp only [obj, hkl.1 hnpd, ENNReal.mul_top hof0, EReal.coe_ennreal_top, EReal.coe_add_top]
    exact hval_ne_top (hv.symm.trans htop)
  have hobj_eq : weightedCovObjEReal w S ε (TauCeti.covMatrix π) =
      weightedCovObjEReal w S ε Copt := by
    have h1 := (hlb π hπ).trans (hv.trans hinf1).le
    have h2 := add_le_add (le_rfl : ((c₀ : ℝ) : EReal) ≤ c₀)
      (weightedSolution_isMin_ereal w hε hS hC_mem)
    exact ereal_coe_add_left_cancel (le_antisymm h1 h2)
  rw [weightedCovObjEReal_eq_of_posDef w S ε hC_pd,
    weightedCovObjEReal_eq_of_posDef w S ε hCopt_pd, EReal.coe_eq_coe_iff] at hobj_eq
  have hC_eq : TauCeti.covMatrix π = Copt :=
    eq_weightedSolution_of_isMin w hε hS hC_mem hC_pd fun B hB_mem hB_pd ↦ by
      linarith [weightedSolution_isMin w hε hS hB_mem hB_pd]
  have hcost_eq : obj π = obj πopt := hv.trans (hinf1.trans (hgauss_eq Copt hCopt_mem).symm)
  have hgr_eq : costInt π = costInt πopt := by
    rw [hcost π hπ, hcost πopt hπopt_mem, hC_eq,
      TauCeti.Probability.covMatrix_multivariateGaussian 0
        (mem_covConstraintSet_iff.mp hCopt_mem).1]
  simp only [obj, hgr_eq] at hcost_eq
  have hreal := ereal_coe_add_left_cancel hcost_eq
  have henn : ENNReal.ofReal (2 * ε) * klDiv π (multivariateGaussian 0 (blockDiagAdj S)) =
      ENNReal.ofReal (2 * ε) * klDiv πopt (multivariateGaussian 0 (blockDiagAdj S)) :=
    le_antisymm
      (EReal.coe_ennreal_le_coe_ennreal_iff.mp hreal.le)
      (EReal.coe_ennreal_le_coe_ennreal_iff.mp hreal.symm.le)
  rw [show πopt = multivariateGaussian 0 Copt from rfl, ← hC_eq] at henn
  have hof0 : ENNReal.ofReal (2 * ε) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by linarith)
  have hkl_eq := (ENNReal.mul_right_inj hof0 ENNReal.ofReal_ne_top).mp henn
  rw [← totalCorrelation_def] at hkl_eq
  rw [(hkl.2 hC_pd).2.mp hkl_eq, hC_eq]

/-- Reduction of the entropic multi-marginal graphical optimal transport problem with centered
Gaussian marginals to covariance minimization (`prop:entropic-ot-gaussian`). -/
theorem entropicOT_reduction {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ i, (S i).PosDef)
    {μ : Fin p → Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : ∀ i, μ i = multivariateGaussian 0 (S i)) {ε : ℝ} (hε : 0 < ε) :
    sInf { v : EReal | ∃ π ∈ CouplingSet μ, v = entropicCost G S ε π } =
      sInf { v : EReal | ∃ C ∈ CovConstraintSet S,
        v = weightedCovObjEReal (defaultGraphWeights G d) S ε C } ∧
    sInf { v : EReal | ∃ π ∈ CouplingSet μ, v = entropicCost G S ε π } =
      ((sInf { v : ℝ | ∃ C ∈ CovConstraintSet S, C.PosDef ∧ v = entropicCovObj G S ε C } : ℝ) :
        EReal) := by
  have hgen := generic_entropic_reduction (defaultGraphWeights G d) hS hμ hε
    (fun π ↦ ∫ x, graphGroundCost G x ∂π) 0 fun π hπ ↦ by
      have heq := (coupling_memLp_two_and_covMatrix G (fun i ↦ (hS i).posSemidef) hμ hπ).2.2.2.2.1
      rw [heq, weightedLaplacian_defaultGraphWeights, zero_add]
  rcases hgen with ⟨h1, h2, _⟩
  have h0 : ∀ x : EReal, ((0 : ℝ) : EReal) + x = x := fun x ↦ zero_add x
  have hset_eq : { v : EReal | ∃ C ∈ CovConstraintSet S,
      v = ((0 : ℝ) : EReal) + weightedCovObjEReal (defaultGraphWeights G d) S ε C } =
      { v : EReal | ∃ C ∈ CovConstraintSet S,
        v = weightedCovObjEReal (defaultGraphWeights G d) S ε C } := by
    ext v; simp [zero_add]
  rw [hset_eq] at h2
  let Copt := graphSolution G S ε
  have hCopt_mem : Copt ∈ CovConstraintSet S := graphSolution_mem G hε hS
  have hCopt_pd : Copt.PosDef := graphSolution_posDef G hε hS
  have hreal_inf :
      sInf { v : ℝ | ∃ C ∈ CovConstraintSet S, C.PosDef ∧ v = entropicCovObj G S ε C } =
        entropicCovObj G S ε Copt :=
    IsLeast.csInf_eq ⟨⟨Copt, hCopt_mem, hCopt_pd, rfl⟩,
      fun _ ⟨_, hC_mem, hC_pd, hv⟩ ↦ hv ▸ graphSolution_isMin G hε hS hC_mem hC_pd⟩
  refine ⟨h2, ?_⟩
  have hent_eq : (fun π ↦ ((∫ x, graphGroundCost G x ∂π : ℝ) : EReal) +
      (ENNReal.ofReal (2 * ε) * klDiv π (multivariateGaussian 0 (blockDiagAdj S))).toEReal) =
      entropicCost G S ε := by
    ext π; exact (entropicCost_def G S ε π).symm
  rw [hent_eq] at h1
  rw [h1, h0, ← graphSolution_def G S ε, weightedCovObjEReal_eq_of_posDef _ S ε hCopt_pd,
    ← entropicCovObj_eq_weightedCovObj_add G hS ε hCopt_pd, hreal_inf]

/-- Measure-level unique attainment of the entropic graphical OT problem (`lem:uniqueness_entropic`
at measure level): `multivariateGaussian 0 (graphSolution G S ε)` is the unique coupling in
`CouplingSet μ` attaining the infimum of `entropicCost G S ε`. -/
theorem entropicOT_unique_coupling {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ i, (S i).PosDef)
    {μ : Fin p → Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : ∀ i, μ i = multivariateGaussian 0 (S i)) {ε : ℝ} (hε : 0 < ε) :
    let πopt := multivariateGaussian 0 (graphSolution G S ε)
    let vopt := sInf { v : EReal | ∃ π ∈ CouplingSet μ, v = entropicCost G S ε π }
    πopt ∈ CouplingSet μ ∧ entropicCost G S ε πopt = vopt ∧
      ∀ π ∈ CouplingSet μ, entropicCost G S ε π = vopt → π = πopt := by
  have hgen := generic_entropic_reduction (defaultGraphWeights G d) hS hμ hε
    (fun π ↦ ∫ x, graphGroundCost G x ∂π) 0 fun π hπ ↦ by
      have heq := (coupling_memLp_two_and_covMatrix G (fun i ↦ (hS i).posSemidef) hμ hπ).2.2.2.2.1
      rw [heq, weightedLaplacian_defaultGraphWeights, zero_add]
  exact hgen.2.2

/-- Dependence-budget reformulation (`eq:dependence-budget`): `Copt := graphSolution G S ε` is
the unique minimizer of `frobInner (tensorLaplacian G d) C` over `C ∈ CovConstraintSet S` satisfying
`totalCorrelation S C ≤ totalCorrelation S Copt`, and the entropic OT value equals
`frobInner (tensorLaplacian G d) Copt + 2 * ε * (totalCorrelation S Copt).toReal`. -/
theorem dependenceBudget_reduction {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ i, (S i).PosDef)
    {μ : Fin p → Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : ∀ i, μ i = multivariateGaussian 0 (S i)) {ε : ℝ} (hε : 0 < ε) :
    let Copt := graphSolution G S ε
    Copt ∈ CovConstraintSet S ∧
      (∀ C ∈ CovConstraintSet S, C ≠ Copt →
        totalCorrelation S C ≤ totalCorrelation S Copt →
          frobInner (tensorLaplacian G d) Copt < frobInner (tensorLaplacian G d) C) ∧
      IsLeast { v : ℝ | ∃ C ∈ CovConstraintSet S,
          totalCorrelation S C ≤ totalCorrelation S Copt ∧ v = frobInner (tensorLaplacian G d) C }
        (frobInner (tensorLaplacian G d) Copt) ∧
      sInf { v : EReal | ∃ π ∈ CouplingSet μ, v = entropicCost G S ε π } =
        ((sInf { v : ℝ | ∃ C ∈ CovConstraintSet S,
            totalCorrelation S C ≤ totalCorrelation S Copt ∧
              v = frobInner (tensorLaplacian G d) C } +
          2 * ε * (totalCorrelation S Copt).toReal : ℝ) : EReal) := by
  intro Copt
  have hCopt_mem : Copt ∈ CovConstraintSet S := graphSolution_mem G hε hS
  have hCopt_pd : Copt.PosDef := graphSolution_posDef G hε hS
  have htcopt := totalCorrelation_eq_neg_log_det hS hCopt_mem hCopt_pd hε
  have hstrict : ∀ C ∈ CovConstraintSet S, C ≠ Copt →
      totalCorrelation S C ≤ totalCorrelation S Copt →
        frobInner (tensorLaplacian G d) Copt < frobInner (tensorLaplacian G d) C := by
    intro C hC_mem hne htc_le
    have hC_pd : C.PosDef := by
      by_contra hnpd
      have hπ : multivariateGaussian 0 C ∈ CouplingSet μ := by
        simpa only [← funext hμ] using multivariateGaussian_mem_couplingSet hC_mem
      have htop : totalCorrelation S C = ⊤ := by
        have hcov : TauCeti.covMatrix (multivariateGaussian 0 C) = C :=
          TauCeti.Probability.covMatrix_multivariateGaussian 0
            (mem_covConstraintSet_iff.mp hC_mem).1
        rw [totalCorrelation_def]
        exact (klDiv_coupling_ge_and_not_posDef_top hS hμ hπ).1 (by rwa [hcov])
      rw [htop, top_le_iff] at htc_le
      exact htcopt.1 htc_le
    have hobj_lt : weightedCovObj (defaultGraphWeights G d) ε Copt <
        weightedCovObj (defaultGraphWeights G d) ε C := by
      refine lt_of_le_of_ne
        (weightedSolution_isMin (defaultGraphWeights G d) hε hS hC_mem hC_pd) ?_
      intro heq
      apply hne
      refine eq_weightedSolution_of_isMin (defaultGraphWeights G d) hε hS hC_mem hC_pd
        fun B hB_mem hB_pd ↦ ?_
      rw [← heq]
      exact weightedSolution_isMin (defaultGraphWeights G d) hε hS hB_mem hB_pd
    have htc := totalCorrelation_eq_neg_log_det hS hC_mem hC_pd hε
    have hmul_le : 2 * ε * (totalCorrelation S C).toReal ≤
        2 * ε * (totalCorrelation S Copt).toReal :=
      mul_le_mul_of_nonneg_left (ENNReal.toReal_mono htcopt.1 htc_le) (by linarith)
    have hobj_eqopt : entropicCovObj G S ε Copt =
        frobInner (tensorLaplacian G d) Copt + 2 * ε * (totalCorrelation S Copt).toReal := by
      rw [htcopt.2, entropicCovObj_def]; ring
    have hobj_eqC : entropicCovObj G S ε C =
        frobInner (tensorLaplacian G d) C + 2 * ε * (totalCorrelation S C).toReal := by
      rw [htc.2, entropicCovObj_def]; ring
    rw [entropicCovObj_eq_weightedCovObj_add G hS ε hCopt_pd] at hobj_eqopt
    rw [entropicCovObj_eq_weightedCovObj_add G hS ε hC_pd] at hobj_eqC
    linarith
  have hleast : IsLeast { v : ℝ | ∃ C ∈ CovConstraintSet S,
        totalCorrelation S C ≤ totalCorrelation S Copt ∧ v = frobInner (tensorLaplacian G d) C }
      (frobInner (tensorLaplacian G d) Copt) :=
    ⟨⟨Copt, hCopt_mem, le_rfl, rfl⟩, fun _ ⟨C, hC_mem, htc_le, hv⟩ ↦ by
      by_cases hne : C = Copt
      · rw [hv, hne]
      · exact hv ▸ (hstrict C hC_mem hne htc_le).le⟩
  refine ⟨hCopt_mem, hstrict, hleast, ?_⟩
  rw [hleast.csInf_eq, (entropicOT_reduction G hS hμ hε).2]
  have hleast_ent :
      IsLeast { v : ℝ | ∃ C ∈ CovConstraintSet S, C.PosDef ∧ v = entropicCovObj G S ε C }
        (entropicCovObj G S ε Copt) :=
    ⟨⟨Copt, hCopt_mem, hCopt_pd, rfl⟩,
      fun _ ⟨_, hC_mem, hC_pd, hv⟩ ↦ hv ▸ graphSolution_isMin G hε hS hC_mem hC_pd⟩
  rw [hleast_ent.csInf_eq, entropicCovObj_def, sub_eq_add_neg, ← neg_mul, ← htcopt.2]

/-- Pairwise factored ground cost `\sum_{i < j} \|A_{ij} x_i - B_{ij} x_j\|^2`. -/
noncomputable def weightedGroundCost {p d : ℕ}
    (A B : Fin p → Fin p → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin p × Fin d)) : ℝ :=
  ∑ i : Fin p, ∑ j : Fin p, if i < j then
    ‖(A i j).toEuclideanLin (coordProj i x) - (B i j).toEuclideanLin (coordProj j x)‖ ^ 2
  else 0

lemma weightedGroundCost_def {p d : ℕ}
    (A B : Fin p → Fin p → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin p × Fin d)) :
    weightedGroundCost A B x = ∑ i : Fin p, ∑ j : Fin p, if i < j then
      ‖(A i j).toEuclideanLin (coordProj i x) - (B i j).toEuclideanLin (coordProj j x)‖ ^ 2
    else 0 := by rfl

/-- Constant marginal-trace offset between `weightedGroundCost A B` and `weightedLaplacian w`. -/
noncomputable def weightedFactorConst {p d : ℕ}
    (A B : Fin p → Fin p → Matrix (Fin d) (Fin d) ℝ)
    (S : Fin p → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin p, ∑ j : Fin p, if i < j then
    frobInner ((A i j)ᵀ * (A i j - B i j)) (S i) +
      frobInner ((B i j)ᵀ * (B i j - A i j)) (S j)
  else 0

lemma weightedFactorConst_def {p d : ℕ}
    (A B : Fin p → Fin p → Matrix (Fin d) (Fin d) ℝ)
    (S : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    weightedFactorConst A B S = ∑ i : Fin p, ∑ j : Fin p, if i < j then
      frobInner ((A i j)ᵀ * (A i j - B i j)) (S i) +
        frobInner ((B i j)ᵀ * (B i j - A i j)) (S j)
    else 0 := by rfl

/-- Extended-real entropic objective for a pairwise factored weighted cost. -/
noncomputable def weightedEntropicCost {p d : ℕ}
    (A B : Fin p → Fin p → Matrix (Fin d) (Fin d) ℝ)
    (S : Fin p → Matrix (Fin d) (Fin d) ℝ) (ε : ℝ)
    (π : Measure (EuclideanSpace ℝ (Fin p × Fin d))) : EReal :=
  ((∫ x, weightedGroundCost A B x ∂π : ℝ) : EReal) +
    ((ENNReal.ofReal (2 * ε) * klDiv π (multivariateGaussian 0 (blockDiagAdj S))).toEReal)

lemma weightedEntropicCost_def {p d : ℕ}
    (A B : Fin p → Fin p → Matrix (Fin d) (Fin d) ℝ)
    (S : Fin p → Matrix (Fin d) (Fin d) ℝ) (ε : ℝ)
    (π : Measure (EuclideanSpace ℝ (Fin p × Fin d))) :
    weightedEntropicCost A B S ε π = ((∫ x, weightedGroundCost A B x ∂π : ℝ) : EReal) +
      ((ENNReal.ofReal (2 * ε) * klDiv π (multivariateGaussian 0 (blockDiagAdj S))).toEReal) := by
  rfl

private lemma sum_offDiag_split_weighted {p : ℕ} (f : Fin p → Fin p → ℝ) (hdiag : ∀ i, f i i = 0) :
    (∑ i : Fin p, ∑ j : Fin p, f i j) =
      (∑ i : Fin p, ∑ j : Fin p, if i < j then f i j else 0) +
        (∑ i : Fin p, ∑ j : Fin p, if j < i then f i j else 0) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp [hij, hij.not_gt]
  · simp [hdiag i]
  · simp [hij, hij.not_gt]

private lemma integral_weightedGroundCost_eq {p d : ℕ} (w : WeightTuple p d)
    (A B : Fin p → Fin p → Matrix (Fin d) (Fin d) ℝ)
    (hw : ∀ i j : Fin p, i < j → w.val i j = (A i j)ᵀ * B i j)
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ i, (S i).PosSemidef)
    {μ : Fin p → Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : ∀ i, μ i = multivariateGaussian 0 (S i))
    {π : Measure (EuclideanSpace ℝ (Fin p × Fin d))} (hπ : π ∈ CouplingSet μ) :
    Integrable (weightedGroundCost A B) π ∧
      ∫ x, weightedGroundCost A B x ∂π =
        weightedFactorConst A B S + frobInner (weightedLaplacian w) (TauCeti.covMatrix π) := by
  have : IsProbabilityMeasure π := (mem_couplingSet_iff.mp hπ).1
  have hmem := memLp_two_of_mem_couplingSet hμ hπ
  have hm0 := integral_of_mem_couplingSet hμ hπ
  have hcov := covMatrix_mem_covConstraintSet hS hμ hπ
  have hcov_diag : blockDiag (TauCeti.covMatrix π) = S := (mem_covConstraintSet_iff.mp hcov).2
  set C := TauCeti.covMatrix π
  have hcoord : ∀ i : Fin p, MemLp (coordProj i) 2 π := fun i ↦
    (coordProj i).toContinuousLinearMap.comp_memLp' hmem
  have hterm_mem : ∀ i j : Fin p,
      MemLp (fun x ↦ (A i j).toEuclideanLin (coordProj i x) -
        (B i j).toEuclideanLin (coordProj j x)) 2 π := fun i j ↦
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (A i j)).comp_memLp' (hcoord i)).sub
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (B i j)).comp_memLp' (hcoord j))
  have hterm_int : ∀ i j : Fin p, Integrable (fun x ↦
      if i < j then ‖(A i j).toEuclideanLin (coordProj i x) -
        (B i j).toEuclideanLin (coordProj j x)‖ ^ 2 else 0) π := fun i j ↦ by
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
      exact (memLp_two_iff_integrable_sq_norm (hterm_mem i j).aestronglyMeasurable).mp
        (hterm_mem i j)
    · simp [hij]
  have hint : Integrable (weightedGroundCost A B) π := by
    have hfun : weightedGroundCost A B = fun x ↦ ∑ i : Fin p, ∑ j : Fin p, if i < j then
        ‖(A i j).toEuclideanLin (coordProj i x) -
          (B i j).toEuclideanLin (coordProj j x)‖ ^ 2 else 0 := by
      ext x; exact weightedGroundCost_def A B x
    rw [hfun]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hterm_int i j
  have hc_eval : ∀ k : Fin p, ∀ a : Fin d,
      MemLp (fun x : EuclideanSpace ℝ (Fin p × Fin d) ↦ (coordProj k x).ofLp a) 2 π :=
    fun k a ↦ (EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp' (hcoord k)
  have hcov_pair : ∀ (i j : Fin p) (M : Matrix (Fin d) (Fin d) ℝ),
      Integrable (fun x : EuclideanSpace ℝ (Fin p × Fin d) ↦
        ⟪coordProj i x, M.toEuclideanLin (coordProj j x)⟫) π ∧
      ∫ x : EuclideanSpace ℝ (Fin p × Fin d),
        ⟪coordProj i x, M.toEuclideanLin (coordProj j x)⟫ ∂π =
        frobInner M (blockOffDiag C i j) := by
    intro i j M
    have hm_eval : ∀ k : Fin p, ∀ a : Fin d,
        ∫ x : EuclideanSpace ℝ (Fin p × Fin d), (coordProj k x).ofLp a ∂π = 0 := fun k a ↦ by
      have hm_c := (EuclideanSpace.proj (𝕜 := ℝ) (k, a)).integral_comp_comm
        (hmem.integrable one_le_two)
      simpa [hm0] using hm_c
    have hpt : (fun x : EuclideanSpace ℝ (Fin p × Fin d) ↦
          ⟪coordProj i x, M.toEuclideanLin (coordProj j x)⟫) =
        fun x ↦ ∑ a : Fin d, ∑ b : Fin d,
          M a b * ((coordProj i x).ofLp a * (coordProj j x).ofLp b) := by
      ext x
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    have hint_ab : ∀ a b : Fin d, Integrable (fun x : EuclideanSpace ℝ (Fin p × Fin d) ↦
        M a b * ((coordProj i x).ofLp a * (coordProj j x).ofLp b)) π := fun a b ↦
      ((hc_eval i a).integrable_mul (hc_eval j b)).const_mul _
    refine ⟨?_, ?_⟩
    · rw [hpt]
      exact integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint_ab a b
    · simp_rw [hpt]
      rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint_ab a b]
      simp only [frobInner_apply, blockOffDiag_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [integral_finsetSum _ fun b _ ↦ hint_ab a b]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [integral_const_mul]
      congr 1
      have hcov_ab : C (i, a) (j, b) =
          cov[fun z : EuclideanSpace ℝ (Fin p × Fin d) ↦ (coordProj i z).ofLp a,
            fun z : EuclideanSpace ℝ (Fin p × Fin d) ↦ (coordProj j z).ofLp b; π] := by
        simp [C, TauCeti.covMatrix_apply]
      rw [hcov_ab, covariance_eq_sub (hc_eval i a) (hc_eval j b),
        hm_eval i a, hm_eval j b, mul_zero, sub_zero]
      rfl
  have hmul_adj : ∀ (M N : Matrix (Fin d) (Fin d) ℝ) (x y : EuclideanSpace ℝ (Fin d)),
      ⟪M.toEuclideanLin x, N.toEuclideanLin y⟫ = ⟪x, (Mᵀ * N).toEuclideanLin y⟫ := fun M N x y ↦ by
    rw [← (LinearMap.adjoint_inner_right M.toEuclideanLin x (N.toEuclideanLin y)),
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    change ⟪x, (Mᵀ.toLpLin 2 2 ∘ₗ N.toLpLin 2 2) y⟫ = ⟪x, ((Mᵀ * N).toLpLin 2 2) y⟫
    rw [Matrix.toLpLin_mul 2 2 2]
  have hterm_val : ∀ i j : Fin p, i < j →
      ∫ x, ‖(A i j).toEuclideanLin (coordProj i x) -
          (B i j).toEuclideanLin (coordProj j x)‖ ^ 2 ∂π =
        frobInner ((A i j)ᵀ * A i j) (S i) + frobInner ((B i j)ᵀ * B i j) (S j) -
          2 * frobInner (w.val i j) (blockOffDiag C i j) := by
    intro i j hij
    have hpt : ∀ x : EuclideanSpace ℝ (Fin p × Fin d),
        ‖(A i j).toEuclideanLin (coordProj i x) -
            (B i j).toEuclideanLin (coordProj j x)‖ ^ 2 =
          (⟪coordProj i x, ((A i j)ᵀ * A i j).toEuclideanLin (coordProj i x)⟫ +
            ⟪coordProj j x, ((B i j)ᵀ * B i j).toEuclideanLin (coordProj j x)⟫) -
            2 * ⟪coordProj i x, (w.val i j).toEuclideanLin (coordProj j x)⟫ := fun x ↦ by
      rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        hmul_adj, hmul_adj, hmul_adj, ← hw i j hij]
      ring
    have hint1 := (hcov_pair i i ((A i j)ᵀ * A i j)).1
    have hint2 := (hcov_pair j j ((B i j)ᵀ * B i j)).1
    have hint3 := (hcov_pair i j (w.val i j)).1
    have hint12 : Integrable (fun x ↦
        ⟪coordProj i x, ((A i j)ᵀ * A i j).toEuclideanLin (coordProj i x)⟫ +
          ⟪coordProj j x, ((B i j)ᵀ * B i j).toEuclideanLin (coordProj j x)⟫) π :=
      hint1.add hint2
    have hint3' : Integrable (fun x ↦
        2 * ⟪coordProj i x, (w.val i j).toEuclideanLin (coordProj j x)⟫) π :=
      hint3.const_mul 2
    simp_rw [hpt]
    rw [integral_sub hint12 hint3', integral_add hint1 hint2, integral_const_mul,
      (hcov_pair i i ((A i j)ᵀ * A i j)).2, (hcov_pair j j ((B i j)ᵀ * B i j)).2,
      (hcov_pair i j (w.val i j)).2, blockOffDiag_self, blockOffDiag_self, hcov_diag]
  have hsum_eq : ∫ x, weightedGroundCost A B x ∂π =
      ∑ i : Fin p, ∑ j : Fin p, if i < j then
        frobInner ((A i j)ᵀ * A i j) (S i) + frobInner ((B i j)ᵀ * B i j) (S j) -
          2 * frobInner (w.val i j) (blockOffDiag C i j) else 0 := by
    have hfun : weightedGroundCost A B = fun x ↦ ∑ i : Fin p, ∑ j : Fin p, if i < j then
        ‖(A i j).toEuclideanLin (coordProj i x) -
          (B i j).toEuclideanLin (coordProj j x)‖ ^ 2 else 0 := by
      ext x; exact weightedGroundCost_def A B x
    rw [hfun, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hterm_int i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hterm_int i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i < j
    · simp [hij, hterm_val i j hij]
    · simp [hij]
  have hdiag_const : ∑ i : Fin p, ∑ k : Fin p, frobInner (w.val i k) (S i) =
      ∑ i : Fin p, ∑ j : Fin p, if i < j then
        frobInner ((A i j)ᵀ * B i j) (S i) + frobInner ((B i j)ᵀ * A i j) (S j) else 0 := by
    rw [sum_offDiag_split_weighted _ (fun i ↦ by simp [w.diag_zero])]
    have hlt_side : (∑ i : Fin p, ∑ k : Fin p, if i < k then frobInner (w.val i k) (S i) else 0) =
        ∑ i : Fin p, ∑ j : Fin p,
          if i < j then frobInner ((A i j)ᵀ * B i j) (S i) else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i < j <;> simp [hij, hw]
    have hgt_side : (∑ i : Fin p, ∑ k : Fin p, if k < i then frobInner (w.val i k) (S i) else 0) =
        ∑ i : Fin p, ∑ j : Fin p,
          if i < j then frobInner ((B i j)ᵀ * A i j) (S j) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hki : k < i
      · have hwi : w.val i k = (B k i)ᵀ * A k i := by
          rw [w.symm k i, hw k i hki, Matrix.transpose_mul, Matrix.transpose_transpose]
        simp [hki, hwi]
      · simp [hki]
    rw [hlt_side, hgt_side, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by by_cases hij : i < j <;> simp [hij]
  have hlap := frobInner_weightedLaplacian_eq w (TauCeti.isHermitian_covMatrix π).isSymm
  rw [hcov_diag] at hlap
  have hconst_eq : weightedFactorConst A B S =
      (∑ i : Fin p, ∑ j : Fin p, if i < j then
          frobInner ((A i j)ᵀ * A i j) (S i) + frobInner ((B i j)ᵀ * B i j) (S j) else 0) -
        ∑ i : Fin p, ∑ k : Fin p, frobInner (w.val i k) (S i) := by
    rw [hdiag_const, weightedFactorConst_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte, mul_sub, frobInner_sub_left]; ring
    · simp [hij]
  refine ⟨hint, ?_⟩
  rw [hsum_eq, hconst_eq, hlap]
  have hsplit : (∑ i : Fin p, ∑ j : Fin p, if i < j then
        frobInner ((A i j)ᵀ * A i j) (S i) + frobInner ((B i j)ᵀ * B i j) (S j) -
          2 * frobInner (w.val i j) (blockOffDiag C i j) else 0) =
      (∑ i : Fin p, ∑ j : Fin p, if i < j then
        frobInner ((A i j)ᵀ * A i j) (S i) + frobInner ((B i j)ᵀ * B i j) (S j) else 0) -
        2 * ∑ i : Fin p, ∑ j : Fin p,
          if i < j then frobInner (w.val i j) (blockOffDiag C i j) else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i < j <;> simp [hij]
  rw [hsplit]
  ring

/-- Weighted interaction reduction (`subsec:weighted`, `eq:entropic-ot-weighted`): for any
factorization `w.val i j = (A i j)ᵀ * B i j` (`i < j`), every coupling integrates
`weightedGroundCost A B` to `weightedFactorConst A B S + frobInner (weightedLaplacian w) C_π`,
reducing the weighted entropic OT problem to `weightedCovObj w ε` and uniquely attained by
`multivariateGaussian 0 (weightedSolution w S ε)`. -/
theorem weightedCost_reduction {p d : ℕ} (w : WeightTuple p d)
    (A B : Fin p → Fin p → Matrix (Fin d) (Fin d) ℝ)
    (hw : ∀ i j : Fin p, i < j → w.val i j = (A i j)ᵀ * B i j)
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ i, (S i).PosDef)
    {μ : Fin p → Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : ∀ i, μ i = multivariateGaussian 0 (S i)) {ε : ℝ} (hε : 0 < ε) :
    (∀ π ∈ CouplingSet μ,
        ∫ x, weightedGroundCost A B x ∂π =
          weightedFactorConst A B S + frobInner (weightedLaplacian w) (TauCeti.covMatrix π)) ∧
      sInf { v : EReal | ∃ π ∈ CouplingSet μ, v = weightedEntropicCost A B S ε π } =
        ((weightedFactorConst A B S +
            weightedCovObj w ε (weightedSolution w S ε) +
            ε * Real.log (blockDiagAdj S).det : ℝ) : EReal) ∧
      let πopt := multivariateGaussian 0 (weightedSolution w S ε)
      let vopt := sInf { v : EReal | ∃ π ∈ CouplingSet μ, v = weightedEntropicCost A B S ε π }
      πopt ∈ CouplingSet μ ∧ weightedEntropicCost A B S ε πopt = vopt ∧
        ∀ π ∈ CouplingSet μ, weightedEntropicCost A B S ε π = vopt → π = πopt := by
  have hint_eq : ∀ π ∈ CouplingSet μ,
      ∫ x, weightedGroundCost A B x ∂π =
        weightedFactorConst A B S + frobInner (weightedLaplacian w) (TauCeti.covMatrix π) :=
    fun π hπ ↦ (integral_weightedGroundCost_eq w A B hw (fun i ↦ (hS i).posSemidef) hμ hπ).2
  have hgen := generic_entropic_reduction w hS hμ hε
    (fun π ↦ ∫ x, weightedGroundCost A B x ∂π) (weightedFactorConst A B S) hint_eq
  rcases hgen with ⟨hinf, _, hπopt_mem, hπopt_eq, huniq⟩
  have hcost_eq : weightedEntropicCost A B S ε = fun π ↦
      ((∫ x, weightedGroundCost A B x ∂π : ℝ) : EReal) +
        (ENNReal.ofReal (2 * ε) * klDiv π (multivariateGaussian 0 (blockDiagAdj S))).toEReal := by
    ext π; exact weightedEntropicCost_def A B S ε π
  have hinf_real : sInf { v : EReal | ∃ π ∈ CouplingSet μ, v = weightedEntropicCost A B S ε π } =
      ((weightedFactorConst A B S +
        weightedCovObj w ε (weightedSolution w S ε) +
        ε * Real.log (blockDiagAdj S).det : ℝ) : EReal) := by
    rw [hcost_eq, hinf, weightedCovObjEReal_eq_of_posDef w S ε (weightedSolution_posDef w hε hS)]
    norm_cast; ring
  rw [hcost_eq]
  exact ⟨hint_eq, hinf_real, hπopt_mem, hπopt_eq, huniq⟩

end EntropicAndWeighted

end

end Papers.arxiv_2610_40070
