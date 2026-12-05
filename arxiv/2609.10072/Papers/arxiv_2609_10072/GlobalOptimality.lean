module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahito Hayashi, Ayanava Dasgupta, Naqueeb
   Ahmad Warsi, "Haar-Bayesian Pure-State Prediction under Relative-Entropy Loss:
   Arbitrary-Effect Reduction and Global Optimality", arXiv:2609.10072 (v1),
   https://arxiv.org/abs/2609.10072v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_10072.HighestWeight

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Global Posterior-Overlap, Bayes, Minimax Optimality, and Equality Characterization

Formalizes global optimality of the highest-weight covariant POVM `Π_n` and posterior rule
`μ_n^{glob}(ψ̂) = (n + d)⁻¹ (I + n ρ_{ψ̂})` across all POVMs on arbitrary measurable outcome spaces:
- Global upper bound and attainment for the posterior-overlap functional `𝒫(M)`
  (`prop:global_posterior_overlap_optimality`, `rem:global_overlap_fidelity_and_coarse_graining`).
- Global lower bound and attainment for Haar-Bayesian relative-entropy risk
  (`thm:highest_weight_global_optimality`) and minimax optimality (`cor:global_minimax_optimality`).
- Outcome-wise equality characterization for `1 ≤ n`: any globally optimal POVM has rank-one
  coherent Radon–Nikodym effects `E_x = ρ_{ψ_x}^{⊗ n}` almost everywhere.
- Concrete intended-domain witness for a single-copy qubit (`ι = Fin 2`, `n = 1`).

All results are proved under standard Lean axioms.

## Source correspondence

- `main.tex`: Subsections
  `subsec:global_posterior_overlap_optimality` and `subsec:global_bayes_minimax_optimality`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Function Matrix MeasureTheory ProbabilityTheory Topology Filter
open scoped ENNReal Kronecker ComplexOrder InnerProductSpace LinearAlgebra.Projectivization

namespace Papers.arxiv_2609_10072

/-! ### 1. Global optimality for posterior overlap (`prop:global_posterior_overlap_optimality`) -/

section GlobalPosteriorOverlap

private lemma ae_povmDensity_isDensityMatrix_prior (n : ℕ) {ι 𝓧 : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] [MeasurableSpace 𝓧] (M : POVM 𝓧 (Fin n → ι)) :
    ∀ᵐ x ∂priorOutcomeMeasure n M, (povmDensity n M x).IsDensityMatrix := by
  rw [priorOutcomeMeasure_eq_inv_dim_smul_povmTraceMeasure, ae_iff, smul_apply, smul_eq_mul,
    ae_iff.mp (povmDensity_isDensityMatrix_ae n M), mul_zero]

private lemma ae_povmDensity_symSupport_prior (n : ℕ) {ι 𝓧 : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] [MeasurableSpace 𝓧] (M : POVM 𝓧 (Fin n → ι)) :
    ∀ᵐ x ∂priorOutcomeMeasure n M,
      symProjector n ι * povmDensity n M x = povmDensity n M x ∧
        povmDensity n M x * symProjector n ι = povmDensity n M x := by
  rw [priorOutcomeMeasure_eq_inv_dim_smul_povmTraceMeasure, ae_iff, smul_apply, smul_eq_mul,
    ae_iff.mp (povmDensity_symSupport_ae n M), mul_zero]

private lemma ae_posteriorPredictiveMatrix_eq_and_density_prior (n : ℕ) {ι 𝓧 : Type*} [Fintype ι]
    [Nonempty ι] [DecidableEq ι] [MeasurableSpace 𝓧] (M : POVM 𝓧 (Fin n → ι)) :
    ∀ᵐ x ∂priorOutcomeMeasure n M,
      posteriorPredictiveMatrix n M x = effectPosteriorMean n (povmDensity n M x) ∧
        (povmDensity n M x).IsDensityMatrix ∧ povmDensity n M x ≠ 0 := by
  filter_upwards [posteriorPredictiveMatrix_ae_eq_effectPosteriorMean n M,
    ae_povmDensity_isDensityMatrix_prior n M] with x hx1 hx2
  refine ⟨hx1, hx2, fun h0 ↦ ?_⟩
  have htr := hx2.trace
  simp [h0] at htr

private lemma measurable_posteriorPredictiveMatrix (n : ℕ) {ι 𝓧 : Type*} [Fintype ι]
    [Nonempty ι] [DecidableEq ι] [MeasurableSpace 𝓧] (M : POVM 𝓧 (Fin n → ι)) :
    Measurable (posteriorPredictiveMatrix n M) :=
  (funext fun x ↦ (coe_posteriorPredictiveState n M x).symm) ▸
    measurable_subtype_coe.comp (measurable_posteriorPredictiveState n M)

private lemma integrable_purity_posteriorPredictiveMatrix (n : ℕ) {ι 𝓧 : Type*} [Fintype ι]
    [Nonempty ι] [DecidableEq ι] [MeasurableSpace 𝓧] (M : POVM 𝓧 (Fin n → ι)) :
    Integrable (fun x ↦ (posteriorPredictiveMatrix n M x).purity) (priorOutcomeMeasure n M) := by
  have hm : Measurable (fun A : Matrix ι ι ℂ ↦ A.purity) := by
    have heq : (fun A : Matrix ι ι ℂ ↦ A.purity) = fun A ↦ RCLike.re (A * A).trace :=
      funext Matrix.purity_def
    rw [heq]
    exact (Complex.continuous_re.comp (Continuous.matrix_trace
      (continuous_id.mul continuous_id))).measurable
  refine Integrable.of_mem_Icc 0 1
    (hm.comp (measurable_posteriorPredictiveMatrix n M)).aemeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hdm := posteriorPredictiveMatrix_isDensityMatrix n M x
  exact ⟨hdm.posSemidef.purity_nonneg, hdm.purity_le_one⟩

/-- Exact purity formula for an affine posterior state `(n + d)⁻¹ (I + n ρ)`. -/
theorem purity_posteriorAffine_eq (n : ℕ) {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsDensityMatrix) :
    (((n + (Fintype.card ι : ℝ))⁻¹ : ℝ) • ((1 : Matrix ι ι ℂ) + (n : ℝ) • ρ)).purity =
      ((Fintype.card ι : ℝ) + 2 * n + (n : ℝ) ^ 2 * ρ.purity) /
        ((n : ℝ) + Fintype.card ι) ^ 2 := by
  have hnd : (n : ℝ) + Fintype.card ι ≠ 0 := by positivity
  let a : ℝ := (n + (Fintype.card ι : ℝ))⁻¹
  let A : Matrix ι ι ℂ := (1 : Matrix ι ι ℂ) + (n : ℝ) • ρ
  have hAA : A * A =
      (1 : Matrix ι ι ℂ) + (2 * (n : ℝ)) • ρ + ((n : ℝ) ^ 2) • (ρ * ρ) := by
    simp only [A, add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast
    ring
  have hsq : (a • A) * (a • A) = (a ^ 2) • (A * A) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
  rw [Matrix.purity_def, hsq, hAA, trace_smul, trace_add, trace_add, trace_one, trace_smul,
    trace_smul, hρ.trace]
  simp only [RCLike.real_smul_eq_coe_mul, map_add, RCLike.re_ofReal_mul, RCLike.natCast_re,
    RCLike.ofReal_re, mul_one, ← Matrix.purity_def]
  dsimp only [a]
  field_simp [hnd]

/-- Purity upper bound `Tr[μ_ρ²] ≤ 𝒫_n^{glob}` for any affine posterior state. -/
theorem purity_posteriorAffine_le (n : ℕ) {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsDensityMatrix) :
    (((n + (Fintype.card ι : ℝ))⁻¹ : ℝ) • ((1 : Matrix ι ι ℂ) + (n : ℝ) • ρ)).purity ≤
      globalOptimalPurity n (Fintype.card ι) := by
  rw [purity_posteriorAffine_eq n hρ, globalOptimalPurity_def]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  nlinarith [sq_nonneg (n : ℝ), hρ.purity_le_one]

/-- Pointwise effect purity upper bound `Tr[μ_E²] ≤ 𝒫_n^{glob}` for any nonzero PSD effect `E`. -/
theorem purity_effectPosteriorMean_le {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {E : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hEp : E.PosSemidef) (hE0 : E ≠ 0) :
    (effectPosteriorMean n E).purity ≤ globalOptimalPurity n (Fintype.card ι) := by
  cases n with
  | zero =>
    have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    rw [effectPosteriorMean_zero, Matrix.purity_inv_card_smul_one, globalOptimalPurity_def]
    exact le_of_eq (by field_simp [hd]; ring)
  | succ m =>
    rw [effectPosteriorMean_def]
    exact purity_posteriorAffine_le (m + 1)
      (effectMarginal_isDensityMatrix (Nat.succ_pos m) hEp hE0)

/-- Global upper bound `𝒫(M) ≤ 𝒫_n^{glob}` on posterior overlap for any POVM `M`
(`prop:global_posterior_overlap_optimality`). -/
theorem posteriorOverlap_le_globalOptimalPurity (n : ℕ) {ι 𝓧 : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] [MeasurableSpace 𝓧] (M : POVM 𝓧 (Fin n → ι)) :
    posteriorOverlap n M ≤ globalOptimalPurity n (Fintype.card ι) := by
  rw [posteriorOverlap_eq_mean_purity]
  have hae : (fun x ↦ (posteriorPredictiveMatrix n M x).purity) ≤ᵐ[priorOutcomeMeasure n M]
      fun _ ↦ globalOptimalPurity n (Fintype.card ι) := by
    filter_upwards [ae_posteriorPredictiveMatrix_eq_and_density_prior n M] with x ⟨hx1, hx2, hE0⟩
    rw [hx1]
    exact purity_effectPosteriorMean_le hx2.posSemidef hE0
  simpa using integral_mono_ae (integrable_purity_posteriorPredictiveMatrix n M)
    (integrable_const _) hae

/-- Attainment of the global posterior-overlap maximum by `highestWeightDecisionPOVM n ι`. -/
theorem posteriorOverlap_highestWeightDecisionPOVM (n : ℕ) {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] :
    posteriorOverlap n (highestWeightDecisionPOVM n ι) =
      globalOptimalPurity n (Fintype.card ι) := by
  cases n with
  | zero =>
    refine le_antisymm (posteriorOverlap_le_globalOptimalPurity 0 _) ?_
    have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    have hlo : (Fintype.card ι : ℝ)⁻¹ ≤ posteriorOverlap 0 (highestWeightDecisionPOVM 0 ι) := by
      rw [posteriorOverlap_eq_mean_purity]
      simpa using integral_mono (integrable_const ((Fintype.card ι : ℝ)⁻¹))
        (integrable_purity_posteriorPredictiveMatrix 0 (highestWeightDecisionPOVM 0 ι))
        fun x ↦ (posteriorPredictiveMatrix_isDensityMatrix 0
          (highestWeightDecisionPOVM 0 ι) x).inv_card_le_purity
    refine le_trans (le_of_eq ?_) hlo
    rw [globalOptimalPurity_def]
    field_simp [hd]
    ring
  | succ m =>
    let M := highestWeightPOVM (m + 1) ι
    let T : ℙ ℂ (ι → ℂ) → DensityState ι := muHWState (m + 1)
    have hT_cont : Continuous T := continuous_muHWState (m + 1)
    have hT_meas : Measurable T := hT_cont.measurable
    let M_T := pushforwardPOVM M T hT_meas
    have hT_inj : Function.Injective T := by
      intro ψ₁ ψ₂ hψ
      have hmat : muHW (m + 1) ψ₁ = muHW (m + 1) ψ₂ := by
        simpa [T, coe_muHWState] using congrArg Subtype.val hψ
      simp only [muHW_def] at hmat
      have h1 : (((m + 1 : ℕ) : ℝ) + Fintype.card ι)⁻¹ ≠ 0 := by positivity
      have h2 : (((m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      have hmat' := smul_right_injective (Matrix ι ι ℂ) h1 hmat
      have hmat'' := add_right_injective (1 : Matrix ι ι ℂ) hmat'
      exact pureState_injective (smul_right_injective (Matrix ι ι ℂ) h2 hmat'')
    have hT_emb : MeasurableEmbedding T := (hT_cont.isClosedEmbedding hT_inj).measurableEmbedding
    have hint1 (i j : ι) :
        Integrable (fun x ↦ posteriorPredictiveMatrix (m + 1) M x i j)
          (priorOutcomeMeasure (m + 1) M) :=
      integrable_densityMatrix_entry (measurable_posteriorPredictiveMatrix (m + 1) M)
        (posteriorPredictiveMatrix_isDensityMatrix (m + 1) M) i j
    have hint2 (i j : ι) :
        Integrable (fun x ↦ posteriorPredictiveMatrix (m + 1) M_T (T x) i j)
          (priorOutcomeMeasure (m + 1) M) :=
      integrable_densityMatrix_entry
        ((measurable_posteriorPredictiveMatrix (m + 1) M_T).comp hT_meas)
        (fun x ↦ posteriorPredictiveMatrix_isDensityMatrix (m + 1) M_T (T x)) i j
    have hentry (i j : ι) :
        (fun x ↦ posteriorPredictiveMatrix (m + 1) M x i j) =ᵐ[priorOutcomeMeasure (m + 1) M]
          fun x ↦ posteriorPredictiveMatrix (m + 1) M_T (T x) i j := by
      refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (hint1 i j) (hint2 i j) fun A hA _ ↦ ?_
      have hB : MeasurableSet (T '' A) := hT_emb.measurableSet_image.mpr hA
      have hpre : T ⁻¹' (T '' A) = A := hT_inj.preimage_image A
      simpa only [hpre] using
        setIntegral_posteriorPredictiveMatrix_preimage (m + 1) M T hT_meas hB i j
    have hae_pm :
        (fun x ↦ (posteriorPredictiveMatrix (m + 1) M_T (T x)).purity)
          =ᵐ[priorOutcomeMeasure (m + 1) M]
          fun x ↦ (posteriorPredictiveMatrix (m + 1) M x).purity := by
      filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hentry i j] with x hx
      have hmat : posteriorPredictiveMatrix (m + 1) M x =
          posteriorPredictiveMatrix (m + 1) M_T (T x) := by
        ext i j
        exact hx i j
      rw [hmat]
    have hm_pur : Measurable (fun y ↦ (posteriorPredictiveMatrix (m + 1) M_T y).purity) := by
      have heq : (fun A : Matrix ι ι ℂ ↦ A.purity) = fun A ↦ RCLike.re (A * A).trace :=
        funext Matrix.purity_def
      exact ((Complex.continuous_re.comp
        (Continuous.matrix_trace (continuous_id.mul continuous_id))).measurable).comp
        (measurable_posteriorPredictiveMatrix (m + 1) M_T)
    rw [highestWeightDecisionPOVM_def, pushforwardDecisionPOVM_def]
    change posteriorOverlap (m + 1) M_T = _
    rw [posteriorOverlap_eq_mean_purity, priorOutcomeMeasure_pushforwardPOVM,
      integral_map hT_meas.aemeasurable hm_pur.aestronglyMeasurable, integral_congr_ae hae_pm,
      ← posteriorOverlap_eq_mean_purity, posteriorOverlap_highestWeightPOVM]

/-- Exact supremum `(⨆ M : DecisionPOVM n ι, 𝒫(M)) = 𝒫_n^{glob}`. -/
theorem iSup_decisionPOVM_posteriorOverlap_eq (n : ℕ) (ι : Type*) [Fintype ι] [Nonempty ι]
    [DecidableEq ι] :
    (⨆ M : DecisionPOVM n ι, posteriorOverlap n M) = globalOptimalPurity n (Fintype.card ι) := by
  have : Nonempty (DecisionPOVM n ι) := ⟨highestWeightDecisionPOVM n ι⟩
  have hbdd : BddAbove (Set.range fun M : DecisionPOVM n ι ↦ posteriorOverlap n M) :=
    ⟨globalOptimalPurity n (Fintype.card ι),
      Set.forall_mem_range.mpr fun M ↦ posteriorOverlap_le_globalOptimalPurity n M⟩
  exact le_antisymm (ciSup_le fun M ↦ posteriorOverlap_le_globalOptimalPurity n M)
    ((posteriorOverlap_highestWeightDecisionPOVM n).symm.trans_le
      (le_ciSup hbdd (highestWeightDecisionPOVM n ι)))

/-- **Proposition (Global optimality for posterior overlap)**
(`prop:global_posterior_overlap_optimality`): `𝒫(M) ≤ 𝒫_n^{glob}` for all POVMs on arbitrary
measurable spaces, attained by `highestWeightPOVM n ι` and equal to the supremum over
`DecisionPOVM n ι`. -/
theorem prop_global_posterior_overlap_optimality.{u, v} (n : ℕ) (ι : Type u) [Fintype ι]
    [Nonempty ι] [DecidableEq ι] :
    (∀ {𝓧 : Type v} [MeasurableSpace 𝓧] (M : POVM 𝓧 (Fin n → ι)),
        posteriorOverlap n M ≤ globalOptimalPurity n (Fintype.card ι)) ∧
      posteriorOverlap n (highestWeightPOVM n ι) = globalOptimalPurity n (Fintype.card ι) ∧
      (⨆ M : DecisionPOVM n ι, posteriorOverlap n M) = globalOptimalPurity n (Fintype.card ι) :=
  ⟨fun M ↦ posteriorOverlap_le_globalOptimalPurity n M,
    posteriorOverlap_highestWeightPOVM n ι,
    iSup_decisionPOVM_posteriorOverlap_eq n ι⟩

/-- **Remark (`rem:global_overlap_fidelity_and_coarse_graining`)**: at the global optimum,
posterior overlap equals `p_d(r_{n,d}^{glob})` and the reported-ray posterior expected fidelity
equals `r_{n,d}^{glob}` almost everywhere. -/
theorem rem_global_overlap_fidelity_and_coarse_graining {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (hd : 2 ≤ Fintype.card ι) (n : ℕ) :
    posteriorOverlap n (highestWeightPOVM n ι) =
        rayDepolarizingPurity (Fintype.card ι) (globalReportedFidelity n (Fintype.card ι)) ∧
      (∀ᵐ ψ ∂haarPureStateMeasure (ι := ι),
        ∫ φ, pureFidelity φ ψ ∂posteriorKernel n (highestWeightPOVM n ι) ψ =
          globalReportedFidelity n (Fintype.card ι)) :=
  ⟨(posteriorOverlap_highestWeightPOVM n ι).trans
      (globalOptimalPurity_eq_rayDepolarizingPurity hd n),
    posterior_expected_fidelity_highestWeight_ae n ι⟩

end GlobalPosteriorOverlap

/-! ### 2. Global Bayes and minimax optimality (`thm:highest_weight_global_optimality`,
`cor:global_minimax_optimality`) -/

section GlobalBayesMinimax

private lemma ae_globalOptimalRisk_le_vonNeumannEntropy (n : ℕ) {ι 𝓧 : Type*} [Fintype ι]
    [Nonempty ι] [DecidableEq ι] [MeasurableSpace 𝓧] (M : POVM 𝓧 (Fin n → ι)) :
    (fun _ : 𝓧 ↦ globalOptimalRisk n (Fintype.card ι)) ≤ᵐ[priorOutcomeMeasure n M]
      fun x ↦ (posteriorPredictiveState n M x : Matrix ι ι ℂ).vonNeumannEntropy := by
  let ψ₀ : ℙ ℂ (ι → ℂ) := Classical.arbitrary _
  filter_upwards [ae_posteriorPredictiveMatrix_eq_and_density_prior n M] with x ⟨hx1, hx2, hE0⟩
  rw [← vonNeumannEntropy_muHW_eq_globalOptimalRisk n ψ₀, coe_posteriorPredictiveState, hx1]
  exact vonNeumannEntropy_muHW_le_effectPosteriorMean hx2.posSemidef hE0 ψ₀

/-- Global posterior-entropy lower bound `R_n^{glob} ≤ R(M)` for every POVM `M`. -/
theorem globalOptimalRisk_le_optimizedEntropyRisk (n : ℕ) {ι 𝓧 : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] [MeasurableSpace 𝓧] (M : POVM 𝓧 (Fin n → ι)) :
    globalOptimalRisk n (Fintype.card ι) ≤ optimizedEntropyRisk n M := by
  simpa [optimizedEntropyRisk_def] using integral_mono_ae (integrable_const _)
    (integrable_vonNeumannEntropy_posteriorPredictiveState n M)
    (ae_globalOptimalRisk_le_vonNeumannEntropy n M)

/-- Global Haar-Bayes risk lower bound `R_n^{glob} ≤ R(M, σ)` for any POVM `M` and measurable
predictive rule `σ`. -/
theorem ofReal_globalOptimalRisk_le_bayesRisk (n : ℕ) {ι 𝓧 : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] [MeasurableSpace 𝓧] (M : POVM 𝓧 (Fin n → ι))
    {σ : 𝓧 → DensityState ι} (hσ : Measurable σ) :
    ENNReal.ofReal (globalOptimalRisk n (Fintype.card ι)) ≤ bayesRisk n M σ :=
  (ENNReal.ofReal_le_ofReal (globalOptimalRisk_le_optimizedEntropyRisk n M)).trans
    ((bayesRisk_posteriorPredictiveState n M).symm.trans_le
      (bayesRisk_posteriorPredictiveState_le n M hσ))

/-- Exact global Bayes infimum `(⨅ N : DecisionPOVM n ι, decisionBayesRisk n N) = R_n^{glob}`. -/
theorem iInf_decisionBayesRisk_eq_globalOptimalRisk (n : ℕ) (ι : Type*) [Fintype ι] [Nonempty ι]
    [DecidableEq ι] :
    (⨅ N : DecisionPOVM n ι, decisionBayesRisk n N) =
      ENNReal.ofReal (globalOptimalRisk n (Fintype.card ι)) := by
  refine le_antisymm ?_ (le_iInf fun N ↦ by
    rw [decisionBayesRisk_def]
    exact ofReal_globalOptimalRisk_le_bayesRisk n N measurable_id)
  calc (⨅ N : DecisionPOVM n ι, decisionBayesRisk n N)
      ≤ decisionBayesRisk n (highestWeightDecisionPOVM n ι) := iInf_le _ _
    _ = bayesRisk n (highestWeightPOVM n ι) (muHWState n) := by
          rw [highestWeightDecisionPOVM_def, decisionBayesRisk_pushforwardDecisionPOVM]
    _ = ENNReal.ofReal (globalOptimalRisk n (Fintype.card ι)) :=
          bayesRisk_highestWeightPOVM_muHWState n ι

/-- **Theorem (Global optimality of the highest-weight covariant POVM)**
(`thm:highest_weight_global_optimality`): `(Π_n, μ_n^{glob})` attains the global infimum of
Haar-Bayesian relative-entropy prediction risk over all collective POVMs and measurable prediction
rules. -/
theorem thm_highest_weight_global_optimality.{u, v} (n : ℕ) (ι : Type u) [Fintype ι] [Nonempty ι]
    [DecidableEq ι] :
    (∀ {𝓧 : Type v} [MeasurableSpace 𝓧] (M : POVM 𝓧 (Fin n → ι))
        (σ : 𝓧 → DensityState ι), Measurable σ →
          ENNReal.ofReal (globalOptimalRisk n (Fintype.card ι)) ≤ bayesRisk n M σ) ∧
      bayesRisk n (highestWeightPOVM n ι) (muHWState n) =
        ENNReal.ofReal (globalOptimalRisk n (Fintype.card ι)) ∧
      optimizedEntropyRisk n (highestWeightPOVM n ι) = globalOptimalRisk n (Fintype.card ι) ∧
      (⨅ N : DecisionPOVM n ι, decisionBayesRisk n N) =
        ENNReal.ofReal (globalOptimalRisk n (Fintype.card ι)) :=
  ⟨fun M _ hσ ↦ ofReal_globalOptimalRisk_le_bayesRisk n M hσ,
    bayesRisk_highestWeightPOVM_muHWState n ι,
    optimizedEntropyRisk_highestWeightPOVM n ι,
    iInf_decisionBayesRisk_eq_globalOptimalRisk n ι⟩

/-- Global worst-case frequentist risk lower bound `R_n^{glob} ≤ sup_φ R_φ(M, σ)`. -/
theorem ofReal_globalOptimalRisk_le_iSup_frequentistRisk (n : ℕ) {ι 𝓧 : Type*} [Fintype ι]
    [Nonempty ι] [DecidableEq ι] [MeasurableSpace 𝓧] (M : POVM 𝓧 (Fin n → ι))
    {σ : 𝓧 → DensityState ι} (hσ : Measurable σ) :
    ENNReal.ofReal (globalOptimalRisk n (Fintype.card ι)) ≤
      ⨆ φ : ℙ ℂ (ι → ℂ), frequentistRisk n M σ φ := by
  refine (ofReal_globalOptimalRisk_le_bayesRisk n M hσ).trans ?_
  rw [bayesRisk_def]
  calc ∫⁻ φ, frequentistRisk n M σ φ ∂haarPureStateMeasure (ι := ι)
      ≤ ∫⁻ _, ⨆ ψ, frequentistRisk n M σ ψ ∂haarPureStateMeasure (ι := ι) :=
          lintegral_mono fun φ ↦ le_iSup (frequentistRisk n M σ) φ
    _ = ⨆ φ : ℙ ℂ (ι → ℂ), frequentistRisk n M σ φ := by simp [measure_univ]

/-- Exact worst-case frequentist risk of `(highestWeightPOVM n ι, muHWState n)`. -/
theorem iSup_frequentistRisk_highestWeightPOVM_muHWState (n : ℕ) (ι : Type*) [Fintype ι]
    [Nonempty ι] [DecidableEq ι] :
    (⨆ φ : ℙ ℂ (ι → ℂ), frequentistRisk n (highestWeightPOVM n ι) (muHWState n) φ) =
      ENNReal.ofReal (globalOptimalRisk n (Fintype.card ι)) := by
  simp_rw [frequentistRisk_highestWeightPOVM_muHWState]
  exact iSup_const

/-- Exact global minimax value `(⨅ N : DecisionPOVM n ι, decisionWorstCaseRisk n N) = R_n^{glob}`.
-/
theorem iInf_decisionWorstCaseRisk_eq_globalOptimalRisk (n : ℕ) (ι : Type*) [Fintype ι]
    [Nonempty ι] [DecidableEq ι] :
    (⨅ N : DecisionPOVM n ι, decisionWorstCaseRisk n N) =
      ENNReal.ofReal (globalOptimalRisk n (Fintype.card ι)) := by
  refine le_antisymm ?_ (le_iInf fun N ↦ ?_)
  · calc (⨅ N : DecisionPOVM n ι, decisionWorstCaseRisk n N)
        ≤ decisionWorstCaseRisk n (highestWeightDecisionPOVM n ι) := iInf_le _ _
      _ = ⨆ φ : ℙ ℂ (ι → ℂ), frequentistRisk n (highestWeightPOVM n ι) (muHWState n) φ := by
            simp only [decisionWorstCaseRisk_def, highestWeightDecisionPOVM_def,
              decisionFrequentistRisk_pushforwardDecisionPOVM]
      _ = ENNReal.ofReal (globalOptimalRisk n (Fintype.card ι)) :=
            iSup_frequentistRisk_highestWeightPOVM_muHWState n ι
  · rw [decisionWorstCaseRisk_def]
    simpa only [decisionFrequentistRisk_def] using
      ofReal_globalOptimalRisk_le_iSup_frequentistRisk n N measurable_id

/-- **Corollary (Global minimax optimality)** (`cor:global_minimax_optimality`): `(Π_n, μ_n^{glob})`
is an equalizer strategy achieving the global minimax prediction risk `R_n^{glob}` across all
collective POVMs and measurable predictive rules. -/
theorem cor_global_minimax_optimality.{u, v} (n : ℕ) (ι : Type u) [Fintype ι] [Nonempty ι]
    [DecidableEq ι] :
    (∀ {𝓧 : Type v} [MeasurableSpace 𝓧] (M : POVM 𝓧 (Fin n → ι))
        (σ : 𝓧 → DensityState ι), Measurable σ →
          ENNReal.ofReal (globalOptimalRisk n (Fintype.card ι)) ≤
            ⨆ φ : ℙ ℂ (ι → ℂ), frequentistRisk n M σ φ) ∧
      (∀ φ : ℙ ℂ (ι → ℂ),
        frequentistRisk n (highestWeightPOVM n ι) (muHWState n) φ =
          ENNReal.ofReal (globalOptimalRisk n (Fintype.card ι))) ∧
      (⨆ φ : ℙ ℂ (ι → ℂ), frequentistRisk n (highestWeightPOVM n ι) (muHWState n) φ) =
        ENNReal.ofReal (globalOptimalRisk n (Fintype.card ι)) ∧
      (⨅ N : DecisionPOVM n ι, decisionWorstCaseRisk n N) =
        ENNReal.ofReal (globalOptimalRisk n (Fintype.card ι)) :=
  ⟨fun M _ hσ ↦ ofReal_globalOptimalRisk_le_iSup_frequentistRisk n M hσ,
    fun φ ↦ frequentistRisk_highestWeightPOVM_muHWState n φ,
    iSup_frequentistRisk_highestWeightPOVM_muHWState n ι,
    iInf_decisionWorstCaseRisk_eq_globalOptimalRisk n ι⟩

end GlobalBayesMinimax

/-! ### 3. Outcome-wise equality characterization for `1 ≤ n` -/

section EqualityCharacterization

private lemma sum_eigenvalues₀_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsDensityMatrix) :
    ∑ k : Fin (Fintype.card ι), hρ.isHermitian.eigenvalues₀ k = 1 := by
  have htr := congrArg RCLike.re hρ.isHermitian.trace_eq_sum_eigenvalues
  rw [hρ.re_trace, map_sum] at htr
  simp only [RCLike.ofReal_re] at htr
  rw [← Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)))] at htr
  simp_rw [hρ.isHermitian.eigenvalues_apply_equivOfCardEq] at htr
  exact htr.symm

private lemma eigenvalues₀_congr_eq' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by
  subst h
  rfl

/-- Strict concavity forces any density matrix `ρ` attaining `S((n+d)⁻¹(I + nρ)) = R_n^{glob}`
when `1 ≤ n` to be a pure state. -/
theorem isPureState_of_vonNeumannEntropy_posteriorAffine_eq {n : ℕ} (hn : 1 ≤ n) {ι : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι] {ρ : Matrix ι ι ℂ} (hρ : ρ.IsDensityMatrix)
    (heq : (((n + (Fintype.card ι : ℝ))⁻¹ : ℝ) •
      ((1 : Matrix ι ι ℂ) + (n : ℝ) • ρ)).vonNeumannEntropy =
        globalOptimalRisk n (Fintype.card ι)) : IsPureState ρ := by
  let d : ℕ := Fintype.card ι
  have hd_pos : 0 < d := Fintype.card_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnd : (n : ℝ) + d ≠ 0 := by positivity
  let a : ℝ := (n + (d : ℝ))⁻¹
  let b : ℝ := n * (n + (d : ℝ))⁻¹
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have hab_lt : a < a + b := lt_add_of_pos_right a hb_pos
  have ha_eq : a = 1 / ((n : ℝ) + d) := one_div _ |>.symm
  have hab_eq : a + b = ((n : ℝ) + 1) / ((n : ℝ) + d) := by
    dsimp only [a, b]
    field_simp [hnd]
    ring
  let M : Matrix ι ι ℂ := a • ((1 : Matrix ι ι ℂ) + (n : ℝ) • ρ)
  have hM_dm := isDensityMatrix_posteriorAffine n hρ
  have hM_eq : M = a • (1 : Matrix ι ι ℂ) + b • ρ := by
    dsimp only [M, a, b]
    rw [smul_add, smul_smul, mul_comm]
  have hB : (a • (1 : Matrix ι ι ℂ) + b • ρ).IsHermitian := hM_eq ▸ hM_dm.isHermitian
  let r : Fin d → ℝ := hρ.isHermitian.eigenvalues₀
  have hr_nn (k : Fin d) : 0 ≤ r k := hρ.posSemidef.eigenvalues₀_nonneg k
  have hr_sum : ∑ k : Fin d, r k = 1 := sum_eigenvalues₀_eq_one hρ
  have hr_le (k : Fin d) : r k ≤ 1 :=
    hr_sum ▸ Finset.single_le_sum (fun j _ ↦ hr_nn j) (Finset.mem_univ k)
  have hM_eig : hM_dm.isHermitian.eigenvalues₀ = fun k ↦ a + b * r k := by
    rw [eigenvalues₀_congr_eq' hM_eq hM_dm.isHermitian hB]
    exact eigenvalues₀_smul_one_add_smul hρ.isHermitian hb_pos.le hB
  have hM_ent : M.vonNeumannEntropy = ∑ k : Fin d, Real.negMulLog (a + b * r k) := by
    rw [hM_dm.isHermitian.vonNeumannEntropy_eq_sum_negMulLog,
      ← Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin d))]
    simp_rw [hM_dm.isHermitian.eigenvalues_apply_equivOfCardEq, hM_eig]
  have hconc (k : Fin d) :
      (1 - r k) * Real.negMulLog a + r k * Real.negMulLog (a + b) ≤
        Real.negMulLog (a + b * r k) := by
    have hcomb : (1 - r k) * a + r k * (a + b) = a + b * r k := by ring
    rw [← hcomb]
    exact Real.concaveOn_negMulLog.2 (Set.mem_Ici.mpr ha_pos.le)
      (Set.mem_Ici.mpr (lt_trans ha_pos hab_lt).le) (sub_nonneg.mpr (hr_le k)) (hr_nn k)
      (sub_add_cancel 1 (r k))
  let gap : Fin d → ℝ := fun k ↦
    Real.negMulLog (a + b * r k) - ((1 - r k) * Real.negMulLog a + r k * Real.negMulLog (a + b))
  have hsum_lin :
      ∑ k : Fin d, ((1 - r k) * Real.negMulLog a + r k * Real.negMulLog (a + b)) =
        globalOptimalRisk n d := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hr_sum,
      one_mul, globalOptimalRisk_def, ← ha_eq, ← hab_eq]
    ring
  have hsum_gap : ∑ k : Fin d, gap k = 0 := by
    dsimp only [gap]
    rw [Finset.sum_sub_distrib, hsum_lin, ← hM_ent, heq, sub_self]
  have hgap_zero (k : Fin d) : gap k = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (hconc j)).mp hsum_gap k
      (Finset.mem_univ k)
  have hr_dich (k : Fin d) : r k = 0 ∨ r k = 1 := by
    by_contra hnot
    rw [not_or] at hnot
    have hk0 : 0 < r k := lt_of_le_of_ne (hr_nn k) (Ne.symm hnot.1)
    have hk1 : 0 < 1 - r k := sub_pos.mpr (lt_of_le_of_ne (hr_le k) hnot.2)
    have hstrict := Real.strictConcaveOn_negMulLog.2 (Set.mem_Ici.mpr ha_pos.le)
      (Set.mem_Ici.mpr (lt_trans ha_pos hab_lt).le) hab_lt.ne hk1 hk0 (sub_add_cancel 1 (r k))
    have hcomb : (1 - r k) * a + r k * (a + b) = a + b * r k := by ring
    simp only [smul_eq_mul] at hstrict
    rw [hcomb] at hstrict
    have hgk := hgap_zero k
    dsimp only [gap] at hgk
    linarith
  have heig_dich (i : ι) : hρ.isHermitian.eigenvalues i = 0 ∨ hρ.isHermitian.eigenvalues i = 1 := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin d)
    have h := hr_dich (e.symm i)
    dsimp only [r] at h
    rwa [← hρ.isHermitian.eigenvalues_apply_equivOfCardEq (e.symm i), Equiv.apply_symm_apply] at h
  let D : Matrix ι ι ℂ := diagonal (RCLike.ofReal ∘ hρ.isHermitian.eigenvalues)
  have hD_sq : D * D = D := by
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [D, diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
      rcases heig_dich i with hi | hi <;> simp [hi]
    · simp [D, hij]
  have hspec := hρ.isHermitian.spectral_theorem
  have hρ_sq : ρ * ρ = ρ := by
    conv_lhs => rw [hspec]
    rw [← map_mul, hD_sq, ← hspec]
  exact isPureState_iff.mpr ⟨⟨hρ_sq, hρ.isHermitian.isSelfAdjoint⟩, hρ.trace⟩

/-- When `1 ≤ n`, every POVM `M` attaining `R(M) = R_n^{glob}` has coherent rank-one Radon–Nikodym
effects `E_x = ρ_{ψ_x}^{⊗ n}` almost everywhere wrt `p_M`. -/
theorem global_optimal_povmDensity_coherent_ae {n : ℕ} (hn : 1 ≤ n) {ι 𝓧 : Type*} [Fintype ι]
    [Nonempty ι] [DecidableEq ι] [MeasurableSpace 𝓧] (M : POVM 𝓧 (Fin n → ι))
    (hopt : optimizedEntropyRisk n M = globalOptimalRisk n (Fintype.card ι)) :
    ∀ᵐ x ∂priorOutcomeMeasure n M,
      ∃ ψ : ℙ ℂ (ι → ℂ), povmDensity n M x = nCopyPureState n ψ := by
  let p := priorOutcomeMeasure n M
  let diff : 𝓧 → ℝ := fun x ↦
    (posteriorPredictiveState n M x : Matrix ι ι ℂ).vonNeumannEntropy -
      globalOptimalRisk n (Fintype.card ι)
  have hdiff_nn : 0 ≤ᵐ[p] diff :=
    (ae_globalOptimalRisk_le_vonNeumannEntropy n M).mono fun _ h ↦ sub_nonneg.mpr h
  have hdiff_int : Integrable diff p :=
    (integrable_vonNeumannEntropy_posteriorPredictiveState n M).sub (integrable_const _)
  have hdiff_zero : ∫ x, diff x ∂p = 0 := by
    dsimp only [diff]
    rw [integral_sub (integrable_vonNeumannEntropy_posteriorPredictiveState n M)
        (integrable_const _), ← optimizedEntropyRisk_def, hopt, integral_const, probReal_univ,
      one_smul, sub_self]
  have hae_ent : ∀ᵐ x ∂p,
      (posteriorPredictiveState n M x : Matrix ι ι ℂ).vonNeumannEntropy =
        globalOptimalRisk n (Fintype.card ι) := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hdiff_nn hdiff_int).mp hdiff_zero] with x hx
    exact sub_eq_zero.mp hx
  filter_upwards [hae_ent, ae_posteriorPredictiveMatrix_eq_and_density_prior n M,
      ae_povmDensity_symSupport_prior n M]
    with x hx_ent ⟨hx_pm, hx_dm, hE0⟩ hx_sym
  have hm_dm := effectMarginal_isDensityMatrix hn hx_dm.posSemidef hE0
  have heq_aff : (((n + (Fintype.card ι : ℝ))⁻¹ : ℝ) •
      ((1 : Matrix ι ι ℂ) + (n : ℝ) • effectMarginal (povmDensity n M x))).vonNeumannEntropy =
      globalOptimalRisk n (Fintype.card ι) := by
    rwa [← effectPosteriorMean_def, ← hx_pm, ← coe_posteriorPredictiveState]
  have hpure : IsPureState (effectMarginal (povmDensity n M x)) :=
    isPureState_of_vonNeumannEntropy_posteriorAffine_eq hn hm_dm heq_aff
  obtain ⟨ψ, c, _, hEc⟩ := (lem_global_pure_marginal_coherent_effect hn hx_dm.posSemidef hE0
    (isSupportedOnSym_iff.mpr hx_sym)).mp hpure
  have hc_one : c = 1 := by
    have htr := congrArg Matrix.trace hEc
    rw [hx_dm.trace, Matrix.trace_smul, nCopyPureState_trace, Complex.real_smul, mul_one] at htr
    exact Complex.ofReal_injective htr.symm
  refine ⟨ψ, ?_⟩
  rw [hEc, hc_one, one_smul]

end EqualityCharacterization

/-! ### 4. Intended-domain witness on a single-copy qubit (`ι = Fin 2`, `n = 1`) -/

section ConcreteWitness

/-- Concrete single-copy qubit (`ι = Fin 2`, `n = 1`) witness exhibiting all explicit global values
and covariance/optimality identities simultaneously. -/
theorem qubit_oneCopy_global_witness :
    globalReportedFidelity 1 2 = 2 / 3 ∧
      globalOptimalPurity 1 2 = 5 / 9 ∧
      globalOptimalRisk 1 2 = Real.negMulLog (2 / 3) + Real.negMulLog (1 / 3) ∧
      optimizedEntropyRisk 1 (highestWeightPOVM 1 (Fin 2)) =
        Real.negMulLog (2 / 3) + Real.negMulLog (1 / 3) ∧
      bayesRisk 1 (highestWeightPOVM 1 (Fin 2)) (muHWState 1) =
        ENNReal.ofReal (Real.negMulLog (2 / 3) + Real.negMulLog (1 / 3)) ∧
      posteriorOverlap 1 (highestWeightPOVM 1 (Fin 2)) = 5 / 9 ∧
      IsCovariantDecisionPOVM 1 (highestWeightDecisionPOVM 1 (Fin 2)) ∧
      ∀ φ : ℙ ℂ (Fin 2 → ℂ),
        frequentistRisk 1 (highestWeightPOVM 1 (Fin 2)) (muHWState 1) φ =
          ENNReal.ofReal (Real.negMulLog (2 / 3) + Real.negMulLog (1 / 3)) := by
  have hr : globalReportedFidelity 1 2 = 2 / 3 := by
    rw [globalReportedFidelity_def]
    norm_num
  have hp : globalOptimalPurity 1 2 = 5 / 9 := by
    rw [globalOptimalPurity_def]
    norm_num
  have hR : globalOptimalRisk 1 2 = Real.negMulLog (2 / 3) + Real.negMulLog (1 / 3) := by
    rw [globalOptimalRisk_def]
    norm_num
  refine ⟨hr, hp, hR, ?_, ?_, ?_, isCovariantDecisionPOVM_highestWeightDecisionPOVM 1 (Fin 2), ?_⟩
  · simpa [Fintype.card_fin, hR] using optimizedEntropyRisk_highestWeightPOVM 1 (Fin 2)
  · simpa [Fintype.card_fin, hR] using bayesRisk_highestWeightPOVM_muHWState 1 (Fin 2)
  · simpa [Fintype.card_fin, hp] using posteriorOverlap_highestWeightPOVM 1 (Fin 2)
  · intro φ
    simpa [Fintype.card_fin, hR] using frequentistRisk_highestWeightPOVM_muHWState 1 (ι := Fin 2) φ

end ConcreteWitness

end Papers.arxiv_2609_10072
