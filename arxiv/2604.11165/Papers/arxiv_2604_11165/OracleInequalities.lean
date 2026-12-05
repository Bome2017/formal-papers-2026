module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doudou Zhou, Yiran Zhang, Dian Jin, Yingye
   Zheng, Lu Tian, Tianxi Cai, "Cost-optimal Sequential Testing via Doubly Robust Q-learning",
   arXiv:2604.11165 (v1), https://arxiv.org/abs/2604.11165. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11165.ContinuationApprox
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Stage-Wise Doubly Robust Oracle Inequalities and Cross-Fitted Policy Value

Formalizes the stable operator-level regression learner (Supplementary S.2, Definitions 1–2 and
Assumptions 3–5; Kennedy 2023), the second-stage and first-stage doubly robust oracle
inequalities (Theorem 1 `thm:oracle-stage2` and Theorem 2 `thm:oracle-stage1`), and the
cross-fitted policy value estimator $\widehat{\mathcal{V}}(\widehat{\mathbf{d}})$ (Remark 4) from
Section 3 of Doudou Zhou, Yiran Zhang, Dian Jin, Yingye Zheng, Lu Tian, and Tianxi Cai,
*Cost-optimal Sequential Testing via Doubly Robust Q-learning*, `arXiv:2604.11165v1`.

## Main declarations

- `Papers.«arxiv-2604.11165».StableStageLearner`: operator-level regression learner with oracle
  benchmark $\tilde{\Delta}_n$, oracle risk $R_n^*$, stability, and operator boundedness
  constant $C_{\mathcal{L}}$.
- `Papers.«arxiv-2604.11165».StableStageLearner.condExpProjection`: non-vacuity instantiation of
  `StableStageLearner` via conditional-expectation projection.
- `Papers.«arxiv-2604.11165».SequentialTestingModel.oracle_inequality_stage2`: Theorem 1
  (`thm:oracle-stage2`), second-stage doubly robust oracle inequality.
- `Papers.«arxiv-2604.11165».SequentialTestingModel.oracle_inequality_stage1`: Theorem 2
  (`thm:oracle-stage1`), first-stage doubly robust oracle inequality incorporating Proposition 3.
- `Papers.«arxiv-2604.11165».SequentialTestingModel.foldSamplePolicyValue` and
  `Papers.«arxiv-2604.11165».SequentialTestingModel.crossFittedPolicyValue`: cross-fitted policy
  value estimator $\widehat{\mathcal{V}}(\widehat{\mathbf{d}})$ (Remark 4).

## Source correspondence

- Supplementary S.2 (Definitions 1–2, Assumptions 3–5): `StableStageLearner`,
  `StableStageLearner.l2_oracle_bound`, `StableStageLearner.condExpProjection`.
- Theorem 1 (`thm:oracle-stage2`, lines 606–619):
  `SequentialTestingModel.oracle_inequality_stage2`.
- Theorem 2 (`thm:oracle-stage1`, lines 631–648):
  `SequentialTestingModel.oracle_inequality_stage1`.
- Remark 4 (lines 711–734): `SequentialTestingModel.foldSamplePolicyValue`,
  `SequentialTestingModel.crossFittedPolicyValue`,
  `SequentialTestingModel.crossFittedPolicyValue_eq_fold_sum`,
  `SequentialTestingModel.integral_foldPolicyValue_eq_policyValue`.
-/

namespace Papers.arxiv_2604_11165

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

@[expose] public section

/-! ### 1. Stable Regression Learner (Definitions 1–2 and Assumptions 3–5) -/

/-- Operator-level regression learner $\mathcal{L}_n$ with oracle benchmark $\tilde{\Delta}_n$,
oracle risk $R_n^* > 0$, stability under zero-mean pseudo-outcome perturbations, and operator
boundedness constant $C_{\mathcal{L}} \ge 0$ on conditional bias shifts (Kennedy 2023,
Definition 1 & Theorem 1; Supplementary S.2, Definitions 1–2 and Assumptions 3–5). -/
structure StableStageLearner {Ω Ω_data : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_data]
    (P : Measure Ω) (P_data : Measure Ω_data) (mG : MeasurableSpace Ω)
    (Δstar : Ω → ℝ) where
  /-- Infeasible oracle estimator
  $\tilde{\Delta}_n = \mathcal{L}_n(\{(\Phi_i^*, Z_i)\}_{i=1}^n)$. -/
  oracleEst : ℕ → Ω_data → Ω → ℝ
  /-- Feasible DR estimator
  $\widehat{\Delta}_n = \mathcal{L}_n(\{(\widehat{\Phi}_i, Z_i)\}_{i=1}^n)$. -/
  feasibleEst : ℕ → Ω_data → Ω → ℝ
  /-- Conditional bias $\widehat{b}_n(Z) = \mathbb{E}[\widehat{\Phi}_n - \Phi^* \mid Z]$ of the
  estimated pseudo-outcome given $Z$ and the out-of-fold training data. -/
  condBias : ℕ → Ω_data → Ω → ℝ
  /-- Oracle risk rate $R_n^* > 0$ (Definition 1). -/
  oracleRisk : ℕ → ℝ
  /-- Positivity of the oracle risk $R_n^* > 0$. -/
  oracleRisk_pos : ∀ n, 0 < oracleRisk n
  /-- Operator boundedness constant $C_{\mathcal{L}} \ge 0$ (Assumption 5). -/
  boundConst : ℝ
  /-- Nonnegativity of $C_{\mathcal{L}}$. -/
  boundConst_nonneg : 0 ≤ boundConst
  /-- Measurability of $\widehat{\Delta}_n$ with respect to $\mathcal{G} = \sigma(Z)$. -/
  measurable_feasibleEst : ∀ n ω, Measurable[mG] (feasibleEst n ω)
  /-- $L_2(P)$ integrability of $\widehat{\Delta}_n - \Delta^*$. -/
  memLp_feasibleEst_sub : ∀ n ω, MemLp (fun ω' ↦ feasibleEst n ω ω' - Δstar ω') 2 P
  /-- $L_2(P)$ integrability of $\tilde{\Delta}_n - \Delta^*$. -/
  memLp_oracleEst_sub : ∀ n ω, MemLp (fun ω' ↦ oracleEst n ω ω' - Δstar ω') 2 P
  /-- $L_2(P)$ integrability of the conditional bias $\widehat{b}_n$. -/
  memLp_condBias : ∀ n ω, MemLp (condBias n ω) 2 P
  /-- **Stability and operator boundedness (Assumptions 3 & 5)**: comparing the feasible learner
  output $\widehat{\Delta}_n$ against the oracle estimator $\tilde{\Delta}_n$ incurs at most
  $C_{\mathcal{L}} \|\widehat{b}_n\|_{L_2(P)}$ plus a negligible $o_{\mathbb{P}}(R_n^*)$
  perturbation term. -/
  stability_and_boundedness :
    ∃ rem : ℕ → Ω_data → ℝ,
      IsLittleOProb P_data rem (fun n _ ↦ oracleRisk n) ∧
      ∀ n ω,
        (eLpNorm (fun ω' ↦ feasibleEst n ω ω' - oracleEst n ω ω') 2 P).toReal ≤
          boundConst * (eLpNorm (condBias n ω) 2 P).toReal + rem n ω
  /-- **Oracle benchmark fluctuation**: excess of $\|\tilde{\Delta}_n - \Delta^*\|_{L_2(P)}$
  over $R_n^*$ is $o_{\mathbb{P}}(R_n^*)$. -/
  oracle_excess_isLittleOProb :
    IsLittleOProb P_data
      (fun n ω ↦ max 0 ((eLpNorm (fun ω' ↦ oracleEst n ω ω' - Δstar ω') 2 P).toReal -
        oracleRisk n))
      (fun n _ ↦ oracleRisk n)

namespace StableStageLearner

/-- Generic $L_2(P)$ oracle inequality comparing $\widehat{\Delta}_n$ to $\Delta^*$ via
conditional bias $\|\widehat{b}_n\|_{L_2(P)}$ and oracle risk $R_n^*$. -/
theorem l2_oracle_bound {Ω Ω_data : Type*} {mG : MeasurableSpace Ω}
    [MeasurableSpace Ω] [MeasurableSpace Ω_data]
    {P : Measure Ω} {P_data : Measure Ω_data} {Δstar : Ω → ℝ}
    (L : StableStageLearner P P_data mG Δstar) :
    ∃ rem : ℕ → Ω_data → ℝ,
      IsLittleOProb P_data rem (fun n _ ↦ L.oracleRisk n) ∧
      ∀ n ω,
        (eLpNorm (fun ω' ↦ L.feasibleEst n ω ω' - Δstar ω') 2 P).toReal ≤
          L.boundConst * (eLpNorm (L.condBias n ω) 2 P).toReal + L.oracleRisk n + rem n ω := by
  obtain ⟨rem₁, hrem₁, hstab⟩ := L.stability_and_boundedness
  let rem₂ : ℕ → Ω_data → ℝ := fun n ω ↦
    max 0 ((eLpNorm (fun ω' ↦ L.oracleEst n ω ω' - Δstar ω') 2 P).toReal - L.oracleRisk n)
  refine ⟨fun n ω ↦ rem₁ n ω + rem₂ n ω,
    IsLittleOProb.add (fun n _ ↦ (L.oracleRisk_pos n).le) hrem₁ L.oracle_excess_isLittleOProb,
    fun n ω ↦ ?_⟩
  have hmem_diff : MemLp (fun ω' ↦ L.feasibleEst n ω ω' - L.oracleEst n ω ω') 2 P := by
    have heq : (fun ω' ↦ L.feasibleEst n ω ω' - L.oracleEst n ω ω') =
        (fun ω' ↦ (L.feasibleEst n ω ω' - Δstar ω') + (-(L.oracleEst n ω ω' - Δstar ω'))) := by
      ext ω'; ring
    rw [heq]
    exact (L.memLp_feasibleEst_sub n ω).add (L.memLp_oracleEst_sub n ω).neg
  have htri : (eLpNorm (fun ω' ↦ L.feasibleEst n ω ω' - Δstar ω') 2 P).toReal ≤
      (eLpNorm (fun ω' ↦ L.feasibleEst n ω ω' - L.oracleEst n ω ω') 2 P).toReal +
        (eLpNorm (fun ω' ↦ L.oracleEst n ω ω' - Δstar ω') 2 P).toReal := by
    have heq : (fun ω' ↦ L.feasibleEst n ω ω' - Δstar ω') =
        (fun ω' ↦ L.feasibleEst n ω ω' - L.oracleEst n ω ω') +
          (fun ω' ↦ L.oracleEst n ω ω' - Δstar ω') := by
      ext ω'; simp only [Pi.add_apply]; ring
    have hle : eLpNorm (fun ω' ↦ L.feasibleEst n ω ω' - Δstar ω') 2 P ≤
        eLpNorm (fun ω' ↦ L.feasibleEst n ω ω' - L.oracleEst n ω ω') 2 P +
          eLpNorm (fun ω' ↦ L.oracleEst n ω ω' - Δstar ω') 2 P := by
      rw [heq]; exact eLpNorm_add_le (by norm_num)
    have htop : eLpNorm (fun ω' ↦ L.feasibleEst n ω ω' - L.oracleEst n ω ω') 2 P +
        eLpNorm (fun ω' ↦ L.oracleEst n ω ω' - Δstar ω') 2 P ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hmem_diff.eLpNorm_ne_top, (L.memLp_oracleEst_sub n ω).eLpNorm_ne_top⟩
    exact (ENNReal.toReal_mono htop hle).trans_eq
      (ENNReal.toReal_add hmem_diff.eLpNorm_ne_top (L.memLp_oracleEst_sub n ω).eLpNorm_ne_top)
  have horacle_le : (eLpNorm (fun ω' ↦ L.oracleEst n ω ω' - Δstar ω') 2 P).toReal ≤
      L.oracleRisk n + rem₂ n ω := by
    have hmax : (eLpNorm (fun ω' ↦ L.oracleEst n ω ω' - Δstar ω') 2 P).toReal - L.oracleRisk n ≤
        rem₂ n ω := le_max_right _ _
    linarith
  linarith [hstab n ω]

/-- Non-vacuity instantiation: for any $\mathcal{G}$-measurable target $\Delta^* \in L_2(P)$,
the conditional-expectation projection learner $\mathcal{L}_n(\Phi) = \mathbb{E}[\Phi \mid
\mathcal{G}]$ satisfies `StableStageLearner` with $C_{\mathcal{L}} = 1$. -/
noncomputable def condExpProjection {Ω Ω_data : Type*} {mG : MeasurableSpace Ω}
    [MeasurableSpace Ω] [MeasurableSpace Ω_data]
    (P : Measure Ω) [IsProbabilityMeasure P] (P_data : Measure Ω_data)
    (hm : mG ≤ ‹MeasurableSpace Ω›)
    (Δstar : Ω → ℝ) (hΔstar_sm : StronglyMeasurable[mG] Δstar) (hΔstar : MemLp Δstar 2 P)
    (PhiHat : ℕ → Ω_data → Ω → ℝ) (hPhiHat : ∀ n ω, MemLp (PhiHat n ω) 2 P)
    (R_star : ℕ → ℝ) (hR : ∀ n, 0 < R_star n) :
    StableStageLearner P P_data mG Δstar where
  oracleEst := fun _ _ ↦ P[Δstar | mG]
  feasibleEst := fun n ω ↦ P[PhiHat n ω | mG]
  condBias := fun n ω ↦ P[PhiHat n ω | mG] - P[Δstar | mG]
  oracleRisk := R_star
  oracleRisk_pos := hR
  boundConst := 1
  boundConst_nonneg := zero_le_one
  measurable_feasibleEst := fun _ _ ↦ stronglyMeasurable_condExp.measurable
  memLp_feasibleEst_sub := fun n ω ↦ ((hPhiHat n ω).condExp (by norm_num)).sub hΔstar
  memLp_oracleEst_sub := fun _ _ ↦ (hΔstar.condExp (by norm_num)).sub hΔstar
  memLp_condBias := fun n ω ↦
    ((hPhiHat n ω).condExp (by norm_num)).sub (hΔstar.condExp (by norm_num))
  stability_and_boundedness := ⟨fun _ _ ↦ 0,
    IsLittleOProb.zero P_data (fun n _ ↦ (hR n).le),
    fun n ω ↦ by
      simp only [one_mul, add_zero]
      exact le_rfl⟩
  oracle_excess_isLittleOProb := by
    have horacle_eq : P[Δstar | mG] = Δstar :=
      condExp_of_stronglyMeasurable hm hΔstar_sm (hΔstar.integrable (by norm_num))
    have hz_fn : (fun _ : Ω ↦ (0 : ℝ)) = 0 := rfl
    have hzero : ∀ n (ω : Ω_data),
        max 0 ((eLpNorm (fun ω' ↦ P[Δstar | mG] ω' - Δstar ω') 2 P).toReal - R_star n) = 0 := by
      intro n _
      rw [horacle_eq]
      simp only [sub_self, hz_fn, eLpNorm_zero, ENNReal.toReal_zero, zero_sub]
      exact max_eq_left (neg_nonpos.mpr (hR n).le)
    have hzero_fn :
        (fun n (ω : Ω_data) ↦
          max 0 ((eLpNorm (fun ω' ↦ P[Δstar | mG] ω' - Δstar ω') 2 P).toReal - R_star n)) =
        fun _ _ ↦ 0 :=
      funext fun n ↦ funext fun ω ↦ hzero n ω
    rw [hzero_fn]
    exact IsLittleOProb.zero P_data (fun n _ ↦ (hR n).le)

end StableStageLearner

/-! ### 2. Stage-Wise Doubly Robust Oracle Inequalities (Theorems 1 & 2) -/

namespace SequentialTestingModel

variable {Ω E₀ E₁ E₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace E₀]
  [MeasurableSpace E₁] [MeasurableSpace E₂] (M : SequentialTestingModel Ω E₀ E₁ E₂)

/-- **Theorem 1 (Oracle inequality for second-stage doubly robust estimators,
`thm:oracle-stage2`, lines 606–619)**: under Sequential MAR (`assump:id`), Positivity
(`assump:positivity`), and learner stability/boundedness (`StableStageLearner`),
$$\|\widehat{\Delta}_{\mathrm{DR}, j^c \mid j} - \Delta^*_{j^c \mid j}\|_{L_2(P)} \le
C_{\mathcal{L}} r_\pi r_\Delta + R_{n, j^c \mid j}^* + o_{\mathbb{P}}(R_{n, j^c \mid j}^*).$$ -/
theorem oracle_inequality_stage2 [StandardBorelSpace Ω]
    {Ω_data : Type*} [MeasurableSpace Ω_data] (P_data : Measure Ω_data)
    (hMAR : SequentialMAR M) (hPos : Positivity M)
    (hloss : Measurable (Function.uncurry M.loss)) (hm₁ : Measurable M.m₁)
    (hm₂ : Measurable M.m₂) (hm₁₂ : Measurable M.m₁₂)
    (j : TestId)
    (L : StableStageLearner M.prob P_data (M.sigmaStage j) (M.contrastStarStage2 j))
    (Δ_nuis π_nuis : ℕ → Ω_data → Ω → ℝ) {c' : ℝ}
    (hΔ_sm : ∀ n ω, StronglyMeasurable[M.sigmaStage j] (Δ_nuis n ω))
    (hΔ_int : ∀ n ω, Integrable (Δ_nuis n ω) M.prob)
    (hπ_sm : ∀ n ω, StronglyMeasurable[M.sigmaStage j] (π_nuis n ω))
    (hc' : 0 < c')
    (hπ_lb : ∀ n ω, ∀ᵐ ω' ∂M.prob, c' ≤ π_nuis n ω ω')
    (hbias_eq : ∀ n ω, L.condBias n ω =ᵐ[M.prob] fun ω' ↦
      (M.condMeasureStage1 j)[M.pseudoOutcomeStage2 j (Δ_nuis n ω) (π_nuis n ω) |
        M.sigmaStage j] ω' - M.contrastStarStage2 j ω')
    (r_π r_Δ : ℕ → Ω_data → ℝ)
    (hmem_prod : ∀ n ω, MemLp (fun ω' ↦ |π_nuis n ω ω' - M.propensityStage2 j ω'| *
      |Δ_nuis n ω ω' - M.contrastStarStage2 j ω'|) 2 M.prob)
    (hprod_l2 : ∀ n ω, (eLpNorm (fun ω' ↦ |π_nuis n ω ω' - M.propensityStage2 j ω'| *
      |Δ_nuis n ω ω' - M.contrastStarStage2 j ω'|) 2 M.prob).toReal ≤ r_π n ω * r_Δ n ω) :
    ∃ rem : ℕ → Ω_data → ℝ,
      IsLittleOProb P_data rem (fun n _ ↦ L.oracleRisk n) ∧
      ∀ n ω,
        M.stage2L2Err j (L.feasibleEst n ω) ≤
          (L.boundConst / c') * (r_π n ω * r_Δ n ω) + L.oracleRisk n + rem n ω := by
  obtain ⟨rem, hrem, horacle⟩ := StableStageLearner.l2_oracle_bound L
  refine ⟨rem, hrem, fun n ω ↦ ?_⟩
  have hbias_norm :
      (eLpNorm (L.condBias n ω) 2 M.prob).toReal ≤ (1 / c') * (r_π n ω * r_Δ n ω) := by
    have hcongr : eLpNorm (L.condBias n ω) 2 M.prob =
        eLpNorm (fun ω' ↦ (M.condMeasureStage1 j)[
          M.pseudoOutcomeStage2 j (Δ_nuis n ω) (π_nuis n ω) | M.sigmaStage j] ω' -
          M.contrastStarStage2 j ω') 2 M.prob :=
      eLpNorm_congr_ae (hbias_eq n ω)
    rw [hcongr]
    exact M.l2Norm_condBias_stage2_le hMAR hPos hloss hm₁ hm₂ hm₁₂ j
      (hΔ_sm n ω) (hΔ_int n ω) (hπ_sm n ω) hc' (hπ_lb n ω) (hmem_prod n ω)
      (hprod_l2 n ω)
  have hscaled : L.boundConst * (eLpNorm (L.condBias n ω) 2 M.prob).toReal ≤
      (L.boundConst / c') * (r_π n ω * r_Δ n ω) := by
    calc L.boundConst * (eLpNorm (L.condBias n ω) 2 M.prob).toReal
        ≤ L.boundConst * ((1 / c') * (r_π n ω * r_Δ n ω)) :=
          mul_le_mul_of_nonneg_left hbias_norm L.boundConst_nonneg
      _ = (L.boundConst / c') * (r_π n ω * r_Δ n ω) := by ring
  rw [stage2L2Err_def]
  linarith [horacle n ω]

/-- **Theorem 2 (Oracle inequality for first-stage doubly robust estimators,
`thm:oracle-stage1`, lines 631–648)**: combining the first-stage product bias identity with
Proposition 3 (`approx_error_continuation_value`),
$$\|\widehat{\Delta}_{\mathrm{DR}, j \mid 0} - \Delta^*_{j \mid 0}\|_{L_2(P)} \le
C_{\mathcal{L}} \bigl(r_\pi r_\Delta + C_w \|\widehat{\Delta}_{\mathrm{DR}, j^c \mid j} -
\Delta^*_{j^c \mid j}\|_{L_2(P)}\bigr) + R_{n, j \mid 0}^* + o_{\mathbb{P}}(R_{n, j \mid 0}^*).$$ -/
theorem oracle_inequality_stage1 [StandardBorelSpace Ω]
    {Ω_data : Type*} [MeasurableSpace Ω_data] (P_data : Measure Ω_data)
    (hMAR : SequentialMAR M)
    (hloss : Measurable (Function.uncurry M.loss)) (hm₀ : Measurable M.m₀)
    (hm₁ : Measurable M.m₁) (hm₂ : Measurable M.m₂)
    (j : TestId)
    (L : StableStageLearner M.prob P_data M.sigma0 (M.contrastStarStage1 j))
    (Δ_nuis π_nuis Δhat2 : ℕ → Ω_data → Ω → ℝ) {c' : ℝ}
    (hΔ_sm : ∀ n ω, StronglyMeasurable[M.sigma0] (Δ_nuis n ω))
    (hΔ_int : ∀ n ω, Integrable (Δ_nuis n ω) M.prob)
    (hπ_sm : ∀ n ω, StronglyMeasurable[M.sigma0] (π_nuis n ω))
    (hc' : 0 < c')
    (hπ_lb : ∀ n ω, ∀ᵐ ω' ∂M.prob, c' ≤ π_nuis n ω ω')
    (hΔhat2_meas : ∀ n ω, Measurable[M.sigmaStage j] (Δhat2 n ω))
    (hΔhat2_mem : ∀ n ω, MemLp (fun ω' ↦ Δhat2 n ω ω' - M.contrastStarStage2 j ω') 2 M.prob)
    (hbias_eq : ∀ n ω, L.condBias n ω =ᵐ[M.prob]
      fun ω' ↦ M.prob[M.feasiblePseudoOutcomeStage1 j (Δ_nuis n ω) (π_nuis n ω)
        (M.estimatedContinuation j (Δhat2 n ω)) | M.sigma0] ω' -
        M.contrastStarStage1 j ω')
    (r_π r_Δ : ℕ → Ω_data → ℝ)
    (hmem_prod : ∀ n ω, MemLp (fun ω' ↦ |π_nuis n ω ω' - M.propensityStage0 (.acquire j) ω'| *
      |Δ_nuis n ω ω' - M.contrastStarStage1 j ω'|) 2 M.prob)
    (hprod_l2 : ∀ n ω, (eLpNorm (fun ω' ↦ |π_nuis n ω ω' - M.propensityStage0 (.acquire j) ω'| *
      |Δ_nuis n ω ω' - M.contrastStarStage1 j ω'|) 2 M.prob).toReal ≤ r_π n ω * r_Δ n ω) :
    ∃ rem : ℕ → Ω_data → ℝ,
      IsLittleOProb P_data rem (fun n _ ↦ L.oracleRisk n) ∧
      ∀ n ω,
        M.stage1L2Err j (L.feasibleEst n ω) ≤
          (L.boundConst / c') * (r_π n ω * r_Δ n ω + M.stage2L2Err j (Δhat2 n ω)) +
            L.oracleRisk n + rem n ω := by
  obtain ⟨rem, hrem, horacle⟩ := StableStageLearner.l2_oracle_bound L
  refine ⟨rem, hrem, fun n ω ↦ ?_⟩
  have hbias_norm : (eLpNorm (L.condBias n ω) 2 M.prob).toReal ≤
      (1 / c') * (r_π n ω * r_Δ n ω + M.stage2L2Err j (Δhat2 n ω)) := by
    have hcongr : eLpNorm (L.condBias n ω) 2 M.prob =
        eLpNorm (fun ω' ↦ M.prob[M.feasiblePseudoOutcomeStage1 j (Δ_nuis n ω) (π_nuis n ω)
          (M.estimatedContinuation j (Δhat2 n ω)) | M.sigma0] ω' -
          M.contrastStarStage1 j ω') 2 M.prob :=
      eLpNorm_congr_ae (hbias_eq n ω)
    rw [hcongr]
    exact M.l2Norm_condBias_stage1_le hMAR hloss hm₀ hm₁ hm₂ j
      (hΔ_sm n ω) (hΔ_int n ω) (hπ_sm n ω) hc' (hπ_lb n ω)
      (hΔhat2_meas n ω) (hΔhat2_mem n ω) (hmem_prod n ω) (hprod_l2 n ω)
  have hscaled : L.boundConst * (eLpNorm (L.condBias n ω) 2 M.prob).toReal ≤
      (L.boundConst / c') * (r_π n ω * r_Δ n ω + M.stage2L2Err j (Δhat2 n ω)) := by
    calc L.boundConst * (eLpNorm (L.condBias n ω) 2 M.prob).toReal
        ≤ L.boundConst * ((1 / c') * (r_π n ω * r_Δ n ω + M.stage2L2Err j (Δhat2 n ω))) :=
          mul_le_mul_of_nonneg_left hbias_norm L.boundConst_nonneg
      _ = (L.boundConst / c') * (r_π n ω * r_Δ n ω + M.stage2L2Err j (Δhat2 n ω)) := by ring
  rw [stage1L2Err_def]
  linarith [horacle n ω]

/-! ### 3. Cross-Fitted Estimated Value of the Learned Policy (Remark 4) -/

/-- Subject-level cross-fitted value contribution
$\widehat{Q}_0^{i, (-k)}(\widehat{\mathbf{d}}) = \mathcal{E}_0^i +
\widehat{\Phi}_{1 \mid 0}^i \mathbb{I}\{\widehat{d}_0^{(-k)}(\mathbf{X}_0^i) = 1\} +
\widehat{\Phi}_{2 \mid 0}^i \mathbb{I}\{\widehat{d}_0^{(-k)}(\mathbf{X}_0^i) = 2\}$
(Remark 4, lines 717–724). -/
noncomputable def foldSamplePolicyValue (err0_i phi01_i phi02_i : ℝ) (a₀ : Action) : ℝ := by
  classical
  exact err0_i + phi01_i * indReal (a₀ = .acquire .test1) +
    phi02_i * indReal (a₀ = .acquire .test2)

@[simp] theorem foldSamplePolicyValue_stop (err0_i phi01_i phi02_i : ℝ) :
    foldSamplePolicyValue err0_i phi01_i phi02_i .stop = err0_i := by
  classical
  simp [foldSamplePolicyValue]

@[simp] theorem foldSamplePolicyValue_test1 (err0_i phi01_i phi02_i : ℝ) :
    foldSamplePolicyValue err0_i phi01_i phi02_i (.acquire .test1) = err0_i + phi01_i := by
  classical
  simp [foldSamplePolicyValue]

@[simp] theorem foldSamplePolicyValue_test2 (err0_i phi01_i phi02_i : ℝ) :
    foldSamplePolicyValue err0_i phi01_i phi02_i (.acquire .test2) = err0_i + phi02_i := by
  classical
  simp [foldSamplePolicyValue]

/-- Cross-fitted empirical policy value estimator
$\widehat{\mathcal{V}}(\widehat{\mathbf{d}}) = \frac{1}{n} \sum_{i=1}^n
\widehat{Q}_0^{i, (-k(i))}(\widehat{\mathbf{d}})$ (Remark 4, lines 727–731). -/
noncomputable def crossFittedPolicyValue {n K : ℕ} (fold : Fin n → Fin K)
    (err0_samp phi01_samp phi02_samp : Fin n → ℝ)
    (d0_fold : Fin K → Fin n → Action) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n,
    foldSamplePolicyValue (err0_samp i) (phi01_samp i) (phi02_samp i) (d0_fold (fold i) i)

/-- Equivalence between the subject-indexed sum and the $K$-fold grouped double sum
$\frac{1}{n} \sum_{k=1}^K \sum_{i \in \mathcal{D}_k} \widehat{Q}_0^{i, (-k)}(\widehat{\mathbf{d}})$
(Remark 4, lines 727–731). -/
theorem crossFittedPolicyValue_eq_fold_sum {n K : ℕ} (fold : Fin n → Fin K)
    (err0_samp phi01_samp phi02_samp : Fin n → ℝ)
    (d0_fold : Fin K → Fin n → Action) :
    crossFittedPolicyValue fold err0_samp phi01_samp phi02_samp d0_fold =
      (1 / (n : ℝ)) * ∑ k : Fin K, ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ fold i = k),
        foldSamplePolicyValue (err0_samp i) (phi01_samp i) (phi02_samp i) (d0_fold k i) := by
  unfold crossFittedPolicyValue
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (g := fold) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [(Finset.mem_filter.mp hi).2]

/-- **Population unbiasedness of the fold policy value estimator (Remark 4)**: when the
first-stage pseudo-outcomes $\widehat{\Phi}_{j \mid 0}^{(-k)}$ are doubly robust (conditionally
unbiased given $\mathbf{X}_0$) and the fold rule $\widehat{d}_0^{(-k)}$ is
$\sigma(\mathbf{X}_0)$-measurable,
$\mathbb{E}[\widehat{Q}_0^{(-k)}(\widehat{\mathbf{d}})] =
\mathcal{V}\bigl((\widehat{d}_0^{(-k)}, d_1^*, d_2^*)\bigr)$. -/
theorem integral_foldPolicyValue_eq_policyValue
    (d0_hat : Ω → Action) (hd0 : Measurable[M.sigma0] d0_hat)
    (phi01 phi02 : Ω → ℝ)
    (hphi01_int : Integrable phi01 M.prob) (hphi02_int : Integrable phi02 M.prob)
    (hphi01_dr : M.prob[phi01 | M.sigma0] =ᵐ[M.prob] M.contrastStarStage1 .test1)
    (hphi02_dr : M.prob[phi02 | M.sigma0] =ᵐ[M.prob] M.contrastStarStage1 .test2) :
    let d_eval : AdmissiblePolicy M := {
      d₀ := d0_hat
      d₁ := M.optRuleStage2 .test1
      d₂ := M.optRuleStage2 .test2
      measurable_d₀ := hd0
      measurable_d₁ := M.measurable_optRuleStage2 .test1
      measurable_d₂ := M.measurable_optRuleStage2 .test2
      admissible_d₁ := thresholdRuleStage2_admissible .test1 _
      admissible_d₂ := thresholdRuleStage2_admissible .test2 _
    }
    ∫ ω, foldSamplePolicyValue (M.err0 ω) (phi01 ω) (phi02 ω) (d0_hat ω) ∂M.prob =
      M.policyValue d_eval := by
  classical
  intro d_eval
  have hind_sm (a : Action) :
      StronglyMeasurable[M.sigma0] (fun ω ↦ indReal (d0_hat ω = a)) := by
    have hset : MeasurableSet[M.sigma0] {ω | d0_hat ω = a} := hd0 (measurableSet_singleton a)
    exact (Measurable.ite (hp := hset) measurable_const measurable_const).stronglyMeasurable
  have hind_bd (a : Action) : ∀ᵐ ω ∂M.prob, ‖indReal (d0_hat ω = a)‖ ≤ 1 :=
    Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (indReal_nonneg _)]; exact indReal_le_one _
  have hp1_int : Integrable (fun ω ↦ phi01 ω * indReal (d0_hat ω = .acquire .test1)) M.prob := by
    have hrew : (fun ω ↦ phi01 ω * indReal (d0_hat ω = .acquire .test1)) =
        (fun ω ↦ indReal (d0_hat ω = .acquire .test1) * phi01 ω) := by
      ext ω; ring
    rw [hrew]
    exact hphi01_int.bdd_mul ((hind_sm _).mono M.sigma0_le).aestronglyMeasurable (hind_bd _)
  have hp2_int : Integrable (fun ω ↦ phi02 ω * indReal (d0_hat ω = .acquire .test2)) M.prob := by
    have hrew : (fun ω ↦ phi02 ω * indReal (d0_hat ω = .acquire .test2)) =
        (fun ω ↦ indReal (d0_hat ω = .acquire .test2) * phi02 ω) := by
      ext ω; ring
    rw [hrew]
    exact hphi02_int.bdd_mul ((hind_sm _).mono M.sigma0_le).aestronglyMeasurable (hind_bd _)
  have hce_p1 : M.prob[fun ω ↦ phi01 ω * indReal (d0_hat ω = .acquire .test1) | M.sigma0]
      =ᵐ[M.prob] fun ω ↦
        indReal (d0_hat ω = .acquire .test1) * M.contrastStarStage1 .test1 ω := by
    have hrew : (fun ω ↦ phi01 ω * indReal (d0_hat ω = .acquire .test1)) =
        (fun ω ↦ indReal (d0_hat ω = .acquire .test1)) * phi01 := by
      ext ω; simp only [Pi.mul_apply]; ring
    have hp1_int' : Integrable
        ((fun ω ↦ indReal (d0_hat ω = .acquire .test1)) * phi01) M.prob := by
      rwa [← hrew]
    rw [hrew]
    refine (condExp_mul_of_stronglyMeasurable_left (hind_sm (.acquire .test1))
      hp1_int' hphi01_int).trans ?_
    exact EventuallyEq.mul EventuallyEq.rfl hphi01_dr
  have hce_p2 : M.prob[fun ω ↦ phi02 ω * indReal (d0_hat ω = .acquire .test2) | M.sigma0]
      =ᵐ[M.prob] fun ω ↦
        indReal (d0_hat ω = .acquire .test2) * M.contrastStarStage1 .test2 ω := by
    have hrew : (fun ω ↦ phi02 ω * indReal (d0_hat ω = .acquire .test2)) =
        (fun ω ↦ indReal (d0_hat ω = .acquire .test2)) * phi02 := by
      ext ω; simp only [Pi.mul_apply]; ring
    have hp2_int' : Integrable
        ((fun ω ↦ indReal (d0_hat ω = .acquire .test2)) * phi02) M.prob := by
      rwa [← hrew]
    rw [hrew]
    refine (condExp_mul_of_stronglyMeasurable_left (hind_sm (.acquire .test2))
      hp2_int' hphi02_int).trans ?_
    exact EventuallyEq.mul EventuallyEq.rfl hphi02_dr
  have hzero (j : TestId) :
      M.prob[fun ω' ↦ M.valueStage2 d_eval j ω' - M.optValueStage2 j ω' | M.sigma0] =ᵐ[M.prob]
        0 := by
    have hae : (fun ω' ↦ M.valueStage2 d_eval j ω' - M.optValueStage2 j ω') =ᵐ[M.prob] 0 := by
      filter_upwards [M.valueStage2_sub_optValue_ae_eq d_eval j] with ω hω
      rw [hω]
      cases j <;> simp [d_eval]
    exact (condExp_congr_ae hae).trans (Filter.EventuallyEq.of_eq condExp_zero)
  have hlhs_eq :
      ∫ ω, foldSamplePolicyValue (M.err0 ω) (phi01 ω) (phi02 ω) (d0_hat ω) ∂M.prob =
        ∫ ω, M.prob[fun ω' ↦
          foldSamplePolicyValue (M.err0 ω') (phi01 ω') (phi02 ω') (d0_hat ω') | M.sigma0] ω
          ∂M.prob :=
    (integral_condExp M.sigma0_le).symm
  rw [hlhs_eq, policyValue_def]
  refine integral_congr_ae ?_
  have hadd1 := condExp_add (M.integrable_err0.add hp1_int) hp2_int M.sigma0
  have hadd2 := condExp_add M.integrable_err0 hp1_int M.sigma0
  filter_upwards [hadd1, hadd2, hce_p1, hce_p2, M.valueStage0_ae_eq d_eval,
    hzero .test1, hzero .test2] with ω ha1 ha2 hc1 hc2 hv hz1 hz2
  dsimp only [foldSamplePolicyValue, Pi.add_apply] at ha1 ha2 ⊢
  erw [ha1, ha2, hc1, hc2, hv, hz1, hz2]
  simp only [Pi.zero_apply, mul_zero, add_zero]
  have hact : indReal (d0_hat ω = .acquire .test1) * M.contrastStarStage1 .test1 ω +
      indReal (d0_hat ω = .acquire .test2) * M.contrastStarStage1 .test2 ω =
      stage0ActionValue (M.contrastStarStage1 .test1 ω) (M.contrastStarStage1 .test2 ω)
        (d_eval.d₀ ω) := by
    cases h : d0_hat ω with
    | stop => simp [d_eval, h]
    | acquire j => cases j <;> simp [d_eval, h]
  linarith

end SequentialTestingModel

end

end Papers.arxiv_2604_11165
