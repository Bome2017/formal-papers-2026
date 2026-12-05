module

public import Papers.arxiv_2601_02870.Realizability
public import Papers.arxiv_2601_02870.RegretBound

import PaperLib.LinearAlgebra.QuantumInformation.CyclicNNCircuit
import PaperLib.Probability.SelfNormalized.ConfidenceEllipsoid
import PaperLib.Probability.SelfNormalized.PredictableDesign
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Probability.Distributions.Uniform.Basic

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqi Huang, Vincent Y. F Tan, Sharu Theresa
   Jose, "Quantum-Enhanced Neural Contextual Bandit Algorithms", arXiv:2601.02870 (v1),
   https://arxiv.org/abs/2601.02870v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Expected Cumulative Regret Corollary and Joint Non-Vacuity Witness

Formalizes the expected cumulative regret corollary (`sn-article.tex`, Corollary 1, lines 629–637)
and constructs a nontrivial joint non-vacuity witness satisfying every architectural, bandit,
policy, normalization, positive-definiteness, realizability, and regret hypothesis simultaneously.

## Main declarations

- `Papers.arxiv_2601_02870.corollary_expected_regret`
- `Papers.arxiv_2601_02870.corollary_expected_regret_cyclicNN`
- `Papers.arxiv_2601_02870.exists_joint_qntk_ucb_bandit_witness`

## Source correspondence

- `sn-article.tex`: Corollary 1 (lines 629–637).

## Proof repairs

- Corollary 1 (`sn-article.tex:629-637`): setting `δ = 1 / T` in the paper proof violates
  `δ ∈ (0, 1)` at `T = 1`; the formalization resolves `T = 0` and `T = 1` directly from the
  pointwise bound `cumulativeRegret ≤ T` (`cumulativeRegret_mem_Icc`) and applies `thm_regret`
  with `δ = 1 / T` for `2 ≤ T`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_02870

open Filter MeasureTheory ProbabilityTheory QuantumInformation Set Topology
open scoped BigOperators InnerProductSpace Matrix MatrixOrder Matrix.Norms.Frobenius

section ExpectedRegret

private lemma expectedCumulativeRegret_le_of_le_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {d T K : ℕ} (hT1 : T ≤ 1) (hK : 0 < K) {lam nu S : ℝ} (hlam : 0 < lam)
    (hnu : 0 ≤ nu) (hS : 0 ≤ S)
    {kLim : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)}
    (hKpsd : (kernelGramMatrix kLim contexts).PosSemidef)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1)
    {optArm : Fin T → Fin K} (hopt : IsOptimalArm h contexts optArm)
    {actions : Ω → Fin T → Fin K}
    (hact : ∀ t : Fin T, Measurable[ℱ t.val] (fun ω ↦ actions ω t)) :
    expectedCumulativeRegret P h contexts optArm actions ≤
      3 * Real.sqrt (T : ℝ) *
        Real.sqrt (quantumEffectiveDim kLim contexts lam *
          Real.log (1 + ((T * K : ℕ) : ℝ) / lam) + 1) *
        (nu * Real.sqrt (quantumEffectiveDim kLim contexts lam *
            Real.log (1 + ((T * K : ℕ) : ℝ) / lam) + 1 + 2 * Real.log (T : ℝ)) +
          Real.sqrt lam * S) + 1 := by
  have hint : Integrable (cumulativeRegret h contexts optArm actions) P :=
    integrable_cumulativeRegret hh hopt hact
  have hle_T : expectedCumulativeRegret P h contexts optArm actions ≤ (T : ℝ) := by
    rw [expectedCumulativeRegret_def]
    calc ∫ ω, cumulativeRegret h contexts optArm actions ω ∂P
        ≤ ∫ _ : Ω, (T : ℝ) ∂P :=
          integral_mono hint (integrable_const (T : ℝ)) fun ω ↦
            (cumulativeRegret_mem_Icc hh hopt actions ω).2
      _ = (T : ℝ) := by simp
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hT1 with rfl | rfl
  · simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, zero_mul, zero_add] at hle_T ⊢
    linarith
  · have hq_nn : 0 ≤ quantumEffectiveDim kLim contexts lam :=
      quantumEffectiveDim_nonneg Nat.zero_lt_one hK hlam kLim contexts hKpsd
    have hlog_nn : 0 ≤ Real.log (1 + ((1 * K : ℕ) : ℝ) / lam) :=
      Real.log_nonneg (by
        have : (0 : ℝ) < ((1 * K : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        linarith [div_pos this hlam])
    have hterm_nn : 0 ≤ 3 * Real.sqrt ((1 : ℕ) : ℝ) *
        Real.sqrt (quantumEffectiveDim kLim contexts lam *
          Real.log (1 + ((1 * K : ℕ) : ℝ) / lam) + 1) *
        (nu * Real.sqrt (quantumEffectiveDim kLim contexts lam *
            Real.log (1 + ((1 * K : ℕ) : ℝ) / lam) + 1 + 2 * Real.log ((1 : ℕ) : ℝ)) +
          Real.sqrt lam * S) := by
      positivity
    simp only [Nat.cast_one] at hle_T ⊢
    linarith

private lemma expectedCumulativeRegret_le_of_prob_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {d T K : ℕ} (hT : 2 ≤ T) (hK : 0 < K) {lam nu S : ℝ} (hlam : 0 < lam)
    (hnu : 0 ≤ nu) (hS : 0 ≤ S)
    {kLim : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)}
    (hKpsd : (kernelGramMatrix kLim contexts).PosSemidef)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1)
    {optArm : Fin T → Fin K} (hopt : IsOptimalArm h contexts optArm)
    {actions : Ω → Fin T → Fin K}
    (hact : ∀ t : Fin T, Measurable[ℱ t.val] (fun ω ↦ actions ω t))
    (hprob : 1 - 1 / (T : ℝ) ≤ P.real {ω | cumulativeRegret h contexts optArm actions ω ≤
      3 * Real.sqrt (T : ℝ) *
        Real.sqrt (quantumEffectiveDim kLim contexts lam *
          Real.log (1 + ((T * K : ℕ) : ℝ) / lam) + 1) *
        (nu * Real.sqrt (quantumEffectiveDim kLim contexts lam *
            Real.log (1 + ((T * K : ℕ) : ℝ) / lam) + 1 + 2 * Real.log (1 / (1 / (T : ℝ)))) +
          Real.sqrt lam * S)}) :
    expectedCumulativeRegret P h contexts optArm actions ≤
      3 * Real.sqrt (T : ℝ) *
        Real.sqrt (quantumEffectiveDim kLim contexts lam *
          Real.log (1 + ((T * K : ℕ) : ℝ) / lam) + 1) *
        (nu * Real.sqrt (quantumEffectiveDim kLim contexts lam *
            Real.log (1 + ((T * K : ℕ) : ℝ) / lam) + 1 + 2 * Real.log (T : ℝ)) +
          Real.sqrt lam * S) + 1 := by
  let B := 3 * Real.sqrt (T : ℝ) *
    Real.sqrt (quantumEffectiveDim kLim contexts lam *
      Real.log (1 + ((T * K : ℕ) : ℝ) / lam) + 1) *
    (nu * Real.sqrt (quantumEffectiveDim kLim contexts lam *
        Real.log (1 + ((T * K : ℕ) : ℝ) / lam) + 1 + 2 * Real.log (T : ℝ)) +
      Real.sqrt lam * S)
  let E : Set Ω := {ω | cumulativeRegret h contexts optArm actions ω ≤ B}
  have hT_pos : 0 < T := by omega
  have hT_real_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos
  have hTK_pos : (0 : ℝ) < ((T * K : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hT_pos hK)
  have hq_nn : 0 ≤ quantumEffectiveDim kLim contexts lam :=
    quantumEffectiveDim_nonneg hT_pos hK hlam kLim contexts hKpsd
  have hlog_nn : 0 ≤ Real.log (1 + ((T * K : ℕ) : ℝ) / lam) :=
    Real.log_nonneg (by linarith [div_pos hTK_pos hlam])
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hprob' : 1 - 1 / (T : ℝ) ≤ P.real E := by
    simpa only [E, B, one_div_one_div] using hprob
  have hmeas_reg : Measurable (cumulativeRegret h contexts optArm actions) := by
    rw [show cumulativeRegret h contexts optArm actions =
        fun ω ↦ ∑ t : Fin T, (h (contexts t (optArm t)) - h (contexts t (actions ω t))) from
      funext (cumulativeRegret_def h contexts optArm actions)]
    exact Finset.measurable_sum (Finset.univ : Finset (Fin T)) fun t _ ↦
      Measurable.sub measurable_const
        ((measurable_of_countable (fun a : Fin K ↦ h (contexts t a))).comp
          ((hact t).mono (ℱ.le t.val) le_rfl))
  have hE_meas : MeasurableSet E := hmeas_reg measurableSet_Iic
  have hEc_le : P.real Eᶜ ≤ 1 / (T : ℝ) := by
    rw [probReal_compl_eq_one_sub hE_meas]
    linarith
  have hint_reg : Integrable (cumulativeRegret h contexts optArm actions) P :=
    integrable_cumulativeRegret hh hopt hact
  have hint_ind : Integrable (Eᶜ.indicator fun _ : Ω ↦ (T : ℝ)) P :=
    (integrable_const (T : ℝ)).indicator hE_meas.compl
  have hpt : ∀ ω : Ω, cumulativeRegret h contexts optArm actions ω ≤
      B + Eᶜ.indicator (fun _ : Ω ↦ (T : ℝ)) ω := fun ω ↦ by
    by_cases hω : ω ∈ E
    · have hnotin : ω ∉ Eᶜ := fun hc ↦ hc hω
      rw [Set.indicator_of_notMem hnotin, add_zero]
      exact hω
    · have hin : ω ∈ Eᶜ := hω
      rw [Set.indicator_of_mem hin]
      have hT_bd := (cumulativeRegret_mem_Icc hh hopt actions ω).2
      linarith
  rw [expectedCumulativeRegret_def]
  calc ∫ ω, cumulativeRegret h contexts optArm actions ω ∂P
      ≤ ∫ ω, (B + Eᶜ.indicator (fun _ : Ω ↦ (T : ℝ)) ω) ∂P :=
        integral_mono hint_reg ((integrable_const B).add hint_ind) hpt
    _ = (∫ _ : Ω, B ∂P) + ∫ ω, Eᶜ.indicator (fun _ : Ω ↦ (T : ℝ)) ω ∂P :=
        integral_add (integrable_const B) hint_ind
    _ = B + P.real Eᶜ * (T : ℝ) := by
        rw [integral_const, probReal_univ, one_smul, integral_indicator hE_meas.compl,
          setIntegral_const, smul_eq_mul, Measure.real_def]
    _ ≤ B + (1 / (T : ℝ)) * (T : ℝ) := by gcongr
    _ = B + 1 := by rw [one_div_mul_cancel hT_real_pos.ne']

/-- **Expected cumulative regret bound** (`sn-article.tex`, Corollary 1, lines 629–637):
holds for all `T : ℕ` with `0 < K`, using `cumulativeRegret_mem_Icc` when `T ≤ 1` and `thm_regret`
at `δ = 1 / T` when `2 ≤ T`. -/
theorem corollary_expected_regret {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {d T K : ℕ} {arch : QNNArchitecture d} (harch : IsValidQNNArchitecture arch)
    {m : ℕ} (hm : 0 < m) (hK : 0 < K) {lam : ℝ} (hlam : 0 < lam)
    {contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {actions : Ω → Fin T → Fin K}
    {θ₀ : Ω → Fin (arch.numParams m) → ℝ} {noise rewards : ℕ → Ω → ℝ} {nu : ℝ}
    (hmodel : IsBanditRewardModel ℱ P arch m contexts h actions θ₀ noise rewards nu)
    (hlaw : Measure.map θ₀ P = qnnInitMeasure (arch.numParams m))
    {C_use : ℕ} {M_cone N_cone : ℕ → ℕ}
    (hcone : HasCircuitLightConeBounds arch C_use M_cone N_cone)
    {kLim : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {lam0 : ℝ}
    (hk : IsLimitingQNTKPosDef kLim contexts lam0)
    {S : ℝ} (hS : 0 < S)
    (hS_ge : 2 * selfNormDesignNormSq (kernelGramMatrix kLim contexts)
        (WithLp.toLp 2 fun i : Fin T × Fin K ↦ h (contexts i.1 i.2)) ≤ S ^ 2)
    (hlam_ge : max 1 (S⁻¹ ^ 2) ≤ lam)
    (hpolicy : IsQNTKUCBPolicy ℱ arch m contexts actions θ₀ rewards lam nu
      (Real.exp (-1 / 16) * (1 / (T : ℝ))) S)
    (optArm : Fin T → Fin K) (hopt : IsOptimalArm h contexts optArm)
    (hscale : 512 * (arch.depth m : ℝ) * (m : ℝ) * (C_use : ℝ) ^ 4 * (M_cone m : ℝ) ^ 4 *
        (N_cone m : ℝ) ^ 2 *
        max (Real.log (2 * ((T * K : ℕ) : ℝ) ^ 2 /
          ((1 - Real.exp (-1 / 16)) * (1 / (T : ℝ))))) 0 ≤
      (min (lam0 / (2 * ((T * K : ℕ) : ℝ)))
        ((7 / 8 : ℝ) * lam / (((T * K : ℕ) : ℝ) * Real.sqrt ((T * K : ℕ) : ℝ)))) ^ 2 *
        (arch.kernelNorm m) ^ 2 * (arch.outputNorm m) ^ 4)
    (hdet : ∀ i j : Fin T × Fin K,
      |qnnAnalyticKernel arch m (contexts i.1 i.2) (contexts j.1 j.2) -
        kLim (contexts i.1 i.2) (contexts j.1 j.2)| ≤
        min (lam0 / (2 * ((T * K : ℕ) : ℝ)))
          ((7 / 8 : ℝ) * lam / (((T * K : ℕ) : ℝ) * Real.sqrt ((T * K : ℕ) : ℝ))) / 2) :
    expectedCumulativeRegret P h contexts optArm actions ≤
      3 * Real.sqrt (T : ℝ) *
        Real.sqrt (quantumEffectiveDim kLim contexts lam *
          Real.log (1 + ((T * K : ℕ) : ℝ) / lam) + 1) *
        (nu * Real.sqrt (quantumEffectiveDim kLim contexts lam *
            Real.log (1 + ((T * K : ℕ) : ℝ) / lam) + 1 + 2 * Real.log (T : ℝ)) +
          Real.sqrt lam * S) + 1 := by
  by_cases hT2 : 2 ≤ T
  · have hT_pos : 0 < T := by omega
    have hdelta_pos : 0 < 1 / (T : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hT_pos)
    have hprob := thm_regret harch hm hT_pos hK hlam hmodel hlaw hcone hk hS hS_ge hlam_ge
      hdelta_pos hpolicy optArm hscale hdet
    exact expectedCumulativeRegret_le_of_prob_le hT2 hK hlam hmodel.noise_nonneg hS.le
      hk.posDef.posSemidef hmodel.reward_range hopt hpolicy.actions_adapted hprob
  · have hT1 : T ≤ 1 := by omega
    exact expectedCumulativeRegret_le_of_le_one hT1 hK hlam hmodel.noise_nonneg hS.le
      hk.posDef.posSemidef hmodel.reward_range hopt hpolicy.actions_adapted

/-- **Expected cumulative regret bound on `cyclicNNArchitecture`** (`sn-article.tex`, Corollary 1,
lines 629–637): valid for all horizons `T : ℕ` with `0 < K`, yielding a width threshold `M₀ > 0`
independent of `(Ω, P)`, `θ₀`, and `actions`. -/
theorem corollary_expected_regret_cyclicNN {d T K : ℕ} (hd : 0 < d) (hK : 0 < K)
    {lam : ℝ} (hlam : 0 < lam)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) {lam0 : ℝ}
    (hk : IsLimitingQNTKPosDef cyclicNNLimitingQNTK contexts lam0)
    {S : ℝ} (hS : 0 < S)
    (hS_ge : 2 * selfNormDesignNormSq (kernelGramMatrix cyclicNNLimitingQNTK contexts)
        (WithLp.toLp 2 fun i : Fin T × Fin K ↦ h (contexts i.1 i.2)) ≤ S ^ 2)
    (hlam_ge : max 1 (S⁻¹ ^ 2) ≤ lam) (optArm : Fin T → Fin K)
    (hopt : IsOptimalArm h contexts optArm) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ m : ℕ, M₀ ≤ m →
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
        [IsProbabilityMeasure P] {actions : Ω → Fin T → Fin K}
        {θ₀ : Ω → Fin ((cyclicNNArchitecture hd).numParams m) → ℝ}
        {noise rewards : ℕ → Ω → ℝ} {nu : ℝ},
        IsBanditRewardModel ℱ P (cyclicNNArchitecture hd) m contexts h actions θ₀ noise rewards nu →
        Measure.map θ₀ P = qnnInitMeasure ((cyclicNNArchitecture hd).numParams m) →
        IsQNTKUCBPolicy ℱ (cyclicNNArchitecture hd) m contexts actions θ₀ rewards lam nu
          (Real.exp (-1 / 16) * (1 / (T : ℝ))) S →
        expectedCumulativeRegret P h contexts optArm actions ≤
          3 * Real.sqrt (T : ℝ) *
            Real.sqrt (quantumEffectiveDim cyclicNNLimitingQNTK contexts lam *
              Real.log (1 + ((T * K : ℕ) : ℝ) / lam) + 1) *
            (nu * Real.sqrt (quantumEffectiveDim cyclicNNLimitingQNTK contexts lam *
                Real.log (1 + ((T * K : ℕ) : ℝ) / lam) + 1 + 2 * Real.log (T : ℝ)) +
              Real.sqrt lam * S) + 1 := by
  by_cases hT2 : 2 ≤ T
  · have hT_pos : 0 < T := by omega
    have hdelta_pos : 0 < 1 / (T : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hT_pos)
    obtain ⟨M₀, hM₀_pos, hM₀⟩ := thm_regret_cyclicNN hd hT_pos hK hlam contexts h hk hS hS_ge
      hlam_ge hdelta_pos
    refine ⟨M₀, hM₀_pos, fun m hm {Ω} {mΩ} {ℱ} {P} _ {actions} {θ₀} {noise} {rewards} {nu}
        hmodel hlaw hpolicy ↦ ?_⟩
    have hprob := hM₀ m hm hmodel hlaw hpolicy optArm
    exact expectedCumulativeRegret_le_of_prob_le hT2 hK hlam hmodel.noise_nonneg hS.le
      hk.posDef.posSemidef hmodel.reward_range hopt hpolicy.actions_adapted hprob
  · have hT1 : T ≤ 1 := by omega
    refine ⟨1, zero_lt_one, fun m _ {Ω} {mΩ} {ℱ} {P} _ {actions} {θ₀} {noise} {rewards} {nu}
        hmodel _ hpolicy ↦ ?_⟩
    exact expectedCumulativeRegret_le_of_le_one hT1 hK hlam hmodel.noise_nonneg hS.le
      hk.posDef.posSemidef hmodel.reward_range hopt hpolicy.actions_adapted

end ExpectedRegret

section Witness

private noncomputable def witnessContexts : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 4)
  | 0, 0 => !₂[1, 0, 0, 0]
  | 0, 1 => !₂[0, 1, 0, 0]
  | 1, 0 => !₂[3 / 5, 0, 4 / 5, 0]
  | 1, 1 => !₂[-3 / 5, 0, 4 / 5, 0]

private noncomputable def witnessReward (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  1 / 2 + (1 / 4) * Real.sin (x 0) + (1 / 8) * Real.sin (x 2)

private noncomputable def fairCoinBool : Measure Bool :=
  ((1 / 2 : ENNReal) • Measure.dirac true) + ((1 / 2 : ENNReal) • Measure.dirac false)

private lemma isProbabilityMeasure_fairCoinBool : IsProbabilityMeasure fairCoinBool := by
  refine ⟨?_⟩
  simp only [fairCoinBool, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  exact ENNReal.add_halves 1

private lemma integral_fairCoinBool_sign :
    (∫ b : Bool, (if b then (1 : ℝ) else -1) ∂fairCoinBool) = 0 := by
  have : IsFiniteMeasure ((1 / 2 : ENNReal) • Measure.dirac true) :=
    ⟨by simp [Measure.dirac_apply']⟩
  have : IsFiniteMeasure ((1 / 2 : ENNReal) • Measure.dirac false) :=
    ⟨by simp [Measure.dirac_apply']⟩
  have hint1 : Integrable (fun b : Bool ↦ if b then (1 : ℝ) else -1)
      ((1 / 2 : ENNReal) • Measure.dirac true) := by
    refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1 ?_
    exact ae_of_all _ fun b ↦ by cases b <;> simp
  have hint2 : Integrable (fun b : Bool ↦ if b then (1 : ℝ) else -1)
      ((1 / 2 : ENNReal) • Measure.dirac false) := by
    refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1 ?_
    exact ae_of_all _ fun b ↦ by cases b <;> simp
  rw [fairCoinBool, integral_add_measure hint1 hint2, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  norm_num

private def witnessFiltration (m : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace ((Fin m → ℝ) × Bool)) where
  seq n := if n = 0 then
    MeasurableSpace.comap (Prod.fst : (Fin m → ℝ) × Bool → Fin m → ℝ) inferInstance
    else inferInstance
  mono' i j hij := by
    by_cases hi : i = 0
    · subst hi
      by_cases hj : j = 0
      · simp [hj]
      · simp only [↓reduceIte, hj]
        exact measurable_fst.comap_le
    · have hj : j ≠ 0 := by omega
      simp [hi, hj]
  le' n := by
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte]
      exact measurable_fst.comap_le
    · simp [hn]

private lemma witnessFiltration_zero_lt_one (m : ℕ) :
    witnessFiltration m 0 < witnessFiltration m 1 ∧
      ¬ Measurable[witnessFiltration m 0]
        (fun ω : (Fin m → ℝ) × Bool ↦ if ω.2 then (1 : ℝ) else -1) := by
  have hnot : ¬ Measurable[witnessFiltration m 0]
      (fun ω : (Fin m → ℝ) × Bool ↦ if ω.2 then (1 : ℝ) else -1) := by
    intro hm
    have hset : MeasurableSet[witnessFiltration m 0]
        ((fun ω : (Fin m → ℝ) × Bool ↦ if ω.2 then (1 : ℝ) else -1) ⁻¹' {1}) :=
      hm (measurableSet_singleton (1 : ℝ))
    change MeasurableSet[MeasurableSpace.comap
        (Prod.fst : (Fin m → ℝ) × Bool → Fin m → ℝ) inferInstance] _ at hset
    obtain ⟨U, _, hU⟩ := MeasurableSpace.measurableSet_comap.mp hset
    have htrue : (0, true) ∈
        (fun ω : (Fin m → ℝ) × Bool ↦ if ω.2 then (1 : ℝ) else -1) ⁻¹' {1} := by
      simp
    rw [← hU] at htrue
    have hfalse : (0, false) ∈
        (Prod.fst : (Fin m → ℝ) × Bool → Fin m → ℝ) ⁻¹' U := htrue
    rw [hU] at hfalse
    simp at hfalse
    norm_num at hfalse
  have hmeas1 : Measurable[witnessFiltration m 1]
      (fun ω : (Fin m → ℝ) × Bool ↦ if ω.2 then (1 : ℝ) else -1) := by
    change Measurable ((fun b : Bool ↦ if b then (1 : ℝ) else -1) ∘ Prod.snd)
    exact (measurable_of_countable _).comp measurable_snd
  have hne : witnessFiltration m 0 ≠ witnessFiltration m 1 := by
    intro heq
    rw [heq] at hnot
    exact hnot hmeas1
  exact ⟨lt_of_le_of_ne ((witnessFiltration m).mono (Nat.zero_le 1)) hne, hnot⟩

private lemma isCondSubgaussian_witnessNoise (m : ℕ) :
    let P : Measure ((Fin m → ℝ) × Bool) := (qnnInitMeasure m).prod fairCoinBool
    let noise : ℕ → ((Fin m → ℝ) × Bool) → ℝ :=
      fun t ω ↦ if t = 0 then (if ω.2 then 1 else -1) else 0
    IsCondSubgaussian (witnessFiltration m) P noise 1 := by
  intro P noise
  have : IsProbabilityMeasure fairCoinBool := isProbabilityMeasure_fairCoinBool
  have hmeas : ∀ i : ℕ, Measurable[witnessFiltration m (i + 1)] (noise i) := by
    intro i
    change Measurable (noise i)
    by_cases hi : i = 0
    · subst hi
      have heq : noise 0 = fun ω : (Fin m → ℝ) × Bool ↦ if ω.2 then (1 : ℝ) else -1 := rfl
      rw [heq]
      exact (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp measurable_snd
    · have heq : noise i = fun _ ↦ (0 : ℝ) := funext fun ω ↦ by simp [noise, hi]
      rw [heq]
      exact measurable_const
  have hbd : ∀ i : ℕ, ∀ᵐ ω ∂P, |noise i ω| ≤ 1 := fun i ↦ ae_of_all _ fun ω ↦ by
    dsimp only [noise]
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]; cases ω.2 <;> norm_num
    · simp [hi]
  have hmean : ∀ i : ℕ, P[noise i | witnessFiltration m i] =ᵐ[P] 0 := by
    intro i
    by_cases hi : i = 0
    · subst hi
      have hint : Integrable (noise 0) P := by
        refine Integrable.of_bound ?_ 1 (hbd 0)
        exact ((hmeas 0).mono ((witnessFiltration m).le 1) le_rfl).aestronglyMeasurable
      refine (ae_eq_condExp_of_forall_setIntegral_eq ((witnessFiltration m).le 0) hint
        (fun _ _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_) aestronglyMeasurable_zero).symm
      change MeasurableSet[MeasurableSpace.comap
        (Prod.fst : (Fin m → ℝ) × Bool → Fin m → ℝ) inferInstance] s at hs
      obtain ⟨U, _, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
      have hpre : (Prod.fst : (Fin m → ℝ) × Bool → Fin m → ℝ) ⁻¹' U = U ×ˢ Set.univ := by
        ext ⟨θ, b⟩; simp
      rw [hpre, setIntegral_const, smul_eq_mul, mul_zero]
      have hprod := MeasureTheory.setIntegral_prod_mul (μ := qnnInitMeasure m) (ν := fairCoinBool)
        (fun _ : Fin m → ℝ ↦ (1 : ℝ)) (fun b : Bool ↦ if b then (1 : ℝ) else -1) U Set.univ
      have hfn : (fun z : (Fin m → ℝ) × Bool ↦ (1 : ℝ) * (if z.2 then (1 : ℝ) else -1)) =
          noise 0 := by
        ext ⟨θ, b⟩; simp [noise]
      rw [hfn, MeasureTheory.setIntegral_univ, integral_fairCoinBool_sign, mul_zero] at hprod
      exact hprod.symm
    · have h0 : noise i = 0 := funext fun ω ↦ by simp [noise, hi]
      rw [h0, condExp_zero]
  exact IsCondSubgaussian.of_condExp_eq_zero_of_abs_le hmeas hbd hmean

private lemma sin_two_pos : 0 < Real.sin 2 := by
  have h3_pi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)

private lemma cos_eight_fifths_nonpos : Real.cos (8 / 5) ≤ 0 := by
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have h3_pi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)

private lemma half_lt_sin_six_fifths : (1 / 2 : ℝ) < Real.sin (6 / 5) := by
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have h3_pi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hmono := Real.strictMonoOn_sin
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (by linarith : Real.pi / 6 < 6 / 5)
  rwa [Real.sin_pi_div_six] at hmono

private lemma witnessQuad_core_ineq (v0 v1 v2 v3 c2 c85 s2 s65 C1 C2 C3 S0 : ℝ)
    (hC1 : C1 = v0 + c2 * v1 + v2 + v3)
    (hC2 : C2 = v0 + v1 + c85 * (v2 + v3))
    (hC3 : C3 = v0 + v1 + v2 + v3)
    (hS0 : S0 = s2 * v0 + s65 * (v2 - v3))
    (hc2 : c2 ≤ 0) (hc85 : c85 ≤ 0) (hs2 : |s2| ≤ 1) (hs65 : 1 / 2 ≤ s65) :
    (1 / 100 : ℝ) * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2) ≤
      C1 ^ 2 + C2 ^ 2 + C3 ^ 2 + S0 ^ 2 := by
  have hdiff_id : ∀ x y : ℝ, y ^ 2 / 4 ≤ x ^ 2 / 3 + (x - y) ^ 2 := fun x y ↦ by
    nlinarith only [sq_nonneg (4 * x - 3 * y)]
  have hc1_ge : 1 ≤ 1 - c2 := by linarith only [hc2]
  have hc1_sq : 1 ≤ (1 - c2) ^ 2 := by nlinarith only [hc1_ge]
  have hv1_sq : v1 ^ 2 ≤ ((1 - c2) * v1) ^ 2 := by
    rw [mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg v1) hc1_sq
  have hbound_v1 : v1 ^ 2 / 4 ≤ C3 ^ 2 / 3 + C1 ^ 2 := by
    have h1 := hdiff_id C3 ((1 - c2) * v1)
    have hC1_diff : C3 - (1 - c2) * v1 = C1 := by rw [hC1, hC3]; ring
    rw [hC1_diff] at h1
    linarith only [h1, hv1_sq]
  have hc2_ge : 1 ≤ 1 - c85 := by linarith only [hc85]
  have hc2_sq : 1 ≤ (1 - c85) ^ 2 := by nlinarith only [hc2_ge]
  have hv23_sq : (v2 + v3) ^ 2 ≤ ((1 - c85) * (v2 + v3)) ^ 2 := by
    rw [mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg (v2 + v3)) hc2_sq
  have hbound_v23 : (v2 + v3) ^ 2 / 4 ≤ C3 ^ 2 / 3 + C2 ^ 2 := by
    have h1 := hdiff_id C3 ((1 - c85) * (v2 + v3))
    have hC2_diff : C3 - (1 - c85) * (v2 + v3) = C2 := by rw [hC2, hC3]; ring
    rw [hC2_diff] at h1
    linarith only [h1, hv23_sq]
  have hv0_bound : v0 ^ 2 / 19 ≤ C3 ^ 2 / 3 + (v1 + (v2 + v3)) ^ 2 / 16 := by
    have hsq : 0 ≤ (16 * v0 + 19 * (v1 + (v2 + v3))) ^ 2 := sq_nonneg _
    rw [hC3]
    nlinarith only [hsq]
  have hw_bound : (v1 + (v2 + v3)) ^ 2 / 16 ≤ v1 ^ 2 / 8 + (v2 + v3) ^ 2 / 8 := by
    nlinarith only [sq_nonneg (v1 - (v2 + v3))]
  have hC123 : v0 ^ 2 / 19 + v1 ^ 2 / 8 + (v2 + v3) ^ 2 / 8 ≤ C1 ^ 2 + C2 ^ 2 + C3 ^ 2 := by
    linarith only [hbound_v1, hbound_v23, hv0_bound, hw_bound]
  have hs2_sq : s2 ^ 2 ≤ 1 := by
    obtain ⟨h1, h2⟩ := abs_le.mp hs2
    nlinarith only [h1, h2]
  have hsin_le : (s2 * v0) ^ 2 ≤ v0 ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg v0) hs2_sq
  have hs65_sq : (1 / 4 : ℝ) ≤ s65 ^ 2 := by nlinarith only [hs65]
  have hS0_bound : (v2 - v3) ^ 2 / 8 - v0 ^ 2 ≤ S0 ^ 2 := by
    have heq : s65 * (v2 - v3) = S0 - s2 * v0 := by rw [hS0]; ring
    have h1 : (s65 * (v2 - v3)) ^ 2 ≤ 2 * S0 ^ 2 + 2 * (s2 * v0) ^ 2 := by
      rw [heq]
      nlinarith only [sq_nonneg (S0 + s2 * v0)]
    have h2 : (v2 - v3) ^ 2 / 4 ≤ s65 ^ 2 * (v2 - v3) ^ 2 := by
      linarith only [mul_le_mul_of_nonneg_right hs65_sq (sq_nonneg (v2 - v3))]
    rw [mul_pow] at h1
    linarith only [h1, h2, hsin_le]
  have hv23_id : (v2 + v3) ^ 2 + (v2 - v3) ^ 2 = 2 * (v2 ^ 2 + v3 ^ 2) := by ring
  linarith only [hC123, hS0_bound, hv23_id, sq_nonneg v0, sq_nonneg v1, sq_nonneg v2,
    sq_nonneg v3, sq_nonneg (v2 + v3), sq_nonneg S0]

private lemma witnessKbar_posDef :
    IsLimitingQNTKPosDef cyclicNNLimitingQNTK witnessContexts (1 / 200) := by
  refine ⟨by norm_num, ?_⟩
  rw [Matrix.le_iff]
  have hK_herm : (kernelGramMatrix cyclicNNLimitingQNTK witnessContexts).IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply, kernelGramMatrix_apply, cyclicNNLimitingQNTK_symm]
  have h1_herm : ((1 / 200 : ℝ) •
      (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)).IsHermitian :=
    (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 200)).isHermitian
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hK_herm.sub h1_herm) fun v ↦ ?_
  set v0 : ℝ := v (0, 0)
  set v1 : ℝ := v (0, 1)
  set v2 : ℝ := v (1, 0)
  set v3 : ℝ := v (1, 1)
  set C0 : ℝ := Real.cos 2 * v0 + v1 + Real.cos (6 / 5) * (v2 + v3)
  set S0 : ℝ := Real.sin 2 * v0 + Real.sin (6 / 5) * (v2 - v3)
  set C1 : ℝ := v0 + Real.cos 2 * v1 + v2 + v3
  set S1 : ℝ := Real.sin 2 * v1
  set C2 : ℝ := v0 + v1 + Real.cos (8 / 5) * (v2 + v3)
  set S2 : ℝ := Real.sin (8 / 5) * (v2 + v3)
  set C3 : ℝ := v0 + v1 + v2 + v3
  have hker_decomp : ∀ x y : EuclideanSpace ℝ (Fin 4),
      cyclicNNLimitingQNTK x y = (1 / 2 : ℝ) * ∑ r : Fin 4,
        (Real.cos (2 * x.ofLp r) * Real.cos (2 * y.ofLp r) +
          Real.sin (2 * x.ofLp r) * Real.sin (2 * y.ofLp r)) := fun x y ↦ by
    rw [cyclicNNLimitingQNTK_def]
    have heq : (2 / ((4 : ℕ) : ℝ)) = 1 / 2 := by norm_num
    rw [heq]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [show 2 * (x.ofLp r - y.ofLp r) = 2 * x.ofLp r - 2 * y.ofLp r by ring, Real.cos_sub]
  have hquad_eq : v ⬝ᵥ kernelGramMatrix cyclicNNLimitingQNTK witnessContexts *ᵥ v =
      (1 / 2 : ℝ) * (C0 ^ 2 + S0 ^ 2 + C1 ^ 2 + S1 ^ 2 + C2 ^ 2 + S2 ^ 2 + C3 ^ 2) := by
    have hsum_cos : ∀ r : Fin 4,
        (∑ i : Fin 2 × Fin 2, v i * Real.cos (2 * (witnessContexts i.1 i.2).ofLp r)) ^ 2 +
          (∑ i : Fin 2 × Fin 2, v i * Real.sin (2 * (witnessContexts i.1 i.2).ofLp r)) ^ 2 =
        ∑ i : Fin 2 × Fin 2, ∑ j : Fin 2 × Fin 2, v i * v j *
          (Real.cos (2 * (witnessContexts i.1 i.2).ofLp r) *
              Real.cos (2 * (witnessContexts j.1 j.2).ofLp r) +
            Real.sin (2 * (witnessContexts i.1 i.2).ofLp r) *
              Real.sin (2 * (witnessContexts j.1 j.2).ofLp r)) := fun r ↦ by
      simp_rw [sq, Finset.sum_mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hvv_ker : v ⬝ᵥ kernelGramMatrix cyclicNNLimitingQNTK witnessContexts *ᵥ v =
        (1 / 2 : ℝ) * ∑ r : Fin 4,
          ((∑ i : Fin 2 × Fin 2, v i * Real.cos (2 * (witnessContexts i.1 i.2).ofLp r)) ^ 2 +
            (∑ i : Fin 2 × Fin 2, v i * Real.sin (2 * (witnessContexts i.1 i.2).ofLp r)) ^ 2) := by
      simp_rw [hsum_cos, Finset.mul_sum]
      rw [Finset.sum_comm, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.mulVec, dotProduct, kernelGramMatrix_apply, hker_decomp]
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    rw [hvv_ker, Fin.sum_univ_four]
    have hterm0 : (∑ i : Fin 2 × Fin 2, v i * Real.cos (2 * (witnessContexts i.1 i.2).ofLp 0)) =
        C0 := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [witnessContexts, Fin.isValue, Matrix.cons_val_zero, mul_one, mul_zero,
        Real.cos_zero]
      rw [show (2 * (-3 / 5 : ℝ)) = -(2 * (3 / 5 : ℝ)) by ring, Real.cos_neg]
      dsimp only [C0, v0, v1, v2, v3]
      ring_nf
    have htermS0 : (∑ i : Fin 2 × Fin 2, v i * Real.sin (2 * (witnessContexts i.1 i.2).ofLp 0)) =
        S0 := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [witnessContexts, Fin.isValue, Matrix.cons_val_zero, mul_one, mul_zero,
        Real.sin_zero]
      rw [show (2 * (-3 / 5 : ℝ)) = -(2 * (3 / 5 : ℝ)) by ring, Real.sin_neg]
      dsimp only [S0, v0, v1, v2, v3]
      ring_nf
    have hterm1 : (∑ i : Fin 2 × Fin 2, v i * Real.cos (2 * (witnessContexts i.1 i.2).ofLp 1)) =
        C1 := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [witnessContexts, C1, v0, v1, v2, v3]
      ring
    have htermS1 : (∑ i : Fin 2 × Fin 2, v i * Real.sin (2 * (witnessContexts i.1 i.2).ofLp 1)) =
        S1 := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [witnessContexts, S1, v1]
      ring
    have hterm2 : (∑ i : Fin 2 × Fin 2, v i * Real.cos (2 * (witnessContexts i.1 i.2).ofLp 2)) =
        C2 := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [witnessContexts, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, mul_one, mul_zero, Real.cos_zero]
      dsimp only [C2, v0, v1, v2, v3]
      ring_nf
    have htermS2 : (∑ i : Fin 2 × Fin 2, v i * Real.sin (2 * (witnessContexts i.1 i.2).ofLp 2)) =
        S2 := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [witnessContexts, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, mul_zero, Real.sin_zero]
      dsimp only [S2, v0, v1, v2, v3]
      ring_nf
    have hterm3 : (∑ i : Fin 2 × Fin 2, v i * Real.cos (2 * (witnessContexts i.1 i.2).ofLp 3)) =
        C3 := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [witnessContexts, C3, v0, v1, v2, v3]
      ring
    have htermS3 : (∑ i : Fin 2 × Fin 2, v i * Real.sin (2 * (witnessContexts i.1 i.2).ofLp 3)) =
        0 := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [witnessContexts]
    rw [hterm0, htermS0, hterm1, htermS1, hterm2, htermS2, hterm3, htermS3]
    ring
  have hv_core := witnessQuad_core_ineq v0 v1 v2 v3 (Real.cos 2) (Real.cos (8 / 5))
    (Real.sin 2) (Real.sin (6 / 5)) C1 C2 C3 S0 rfl rfl rfl rfl
    Real.cos_two_neg.le cos_eight_fifths_nonpos (Real.abs_sin_le_one 2)
    half_lt_sin_six_fifths.le
  have hv_all : (1 / 100 : ℝ) * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2) ≤
      C0 ^ 2 + S0 ^ 2 + C1 ^ 2 + S1 ^ 2 + C2 ^ 2 + S2 ^ 2 + C3 ^ 2 := by
    linarith [sq_nonneg C0, sq_nonneg S1, sq_nonneg S2]
  have hv_dot : v ⬝ᵥ v = v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2 := by
    rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp only [v0, v1, v2, v3]
    ring
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, hquad_eq, hv_dot]
  linarith

private lemma continuous_qnnInitFeatureMap {d : ℕ} {arch : QNNArchitecture d}
    (harch : IsValidQNNArchitecture arch) (m : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    Continuous fun θ : Fin (arch.numParams m) → ℝ ↦ qnnInitFeatureMap arch m x θ := by
  have hfe : (fun θ : Fin (arch.numParams m) → ℝ ↦ qnnInitFeatureMap arch m x θ) =
      fun θ ↦ (1 / Real.sqrt (arch.kernelNorm m)) •
        qnnGrad (arch.outputNorm m) (arch.initState m) (arch.circuit m x) (arch.obs m) θ :=
    funext fun _ ↦ by rw [qnnInitFeatureMap_def, qnnFeatureMap_def]
  rw [hfe]
  exact (continuous_const (y := (1 / Real.sqrt (arch.kernelNorm m) : ℝ))).smul
    (continuous_qnnGrad (arch.outputNorm m) (arch.initState m) (arch.circuit m x)
      (harch.obs_symmetric m))

private lemma continuous_norm_qnnInitFeatureMap {d : ℕ} {arch : QNNArchitecture d}
    (harch : IsValidQNNArchitecture arch) (m : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    Continuous fun θ : Fin (arch.numParams m) → ℝ ↦ ‖qnnInitFeatureMap arch m x θ‖ :=
  (continuous_qnnInitFeatureMap harch m x).norm

private lemma measurable_qntkUCBScore {Ω : Type*} [MeasurableSpace Ω] {d T K : ℕ}
    {arch : QNNArchitecture d} (harch : IsValidQNNArchitecture arch) (m : ℕ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)) (actions : Ω → Fin T → Fin K)
    {θ₀ : Ω → Fin (arch.numParams m) → ℝ} (hθ₀ : Measurable θ₀)
    (hact : ∀ s : Fin T, Measurable fun ω ↦ actions ω s)
    (rewards : ℕ → Ω → ℝ) (t : ℕ) (hrew : ∀ i < t, Measurable (rewards i))
    {lam : ℝ} (_hlam : 0 < lam) (nu delta S : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable fun ω ↦ qntkUCBScore arch m contexts actions θ₀ rewards lam nu delta S t x ω := by
  let ℱtop : Filtration ℕ (inferInstance : MeasurableSpace Ω) := ⊤
  have hθ₀' : Measurable[ℱtop 0] θ₀ := hθ₀
  have hact' : ∀ s : Fin T, Measurable[ℱtop s.val] fun ω ↦ actions ω s := hact
  have hX := stronglyAdapted_banditFeatureSeq harch m contexts hθ₀' hact'
  have hX_meas : ∀ i : ℕ, Measurable (banditFeatureSeq arch m contexts actions θ₀ i) :=
    fun i ↦ (hX i).measurable
  have hZ : Measurable fun ω ↦ qntkUCBDesignMatrix arch m contexts actions θ₀ lam t ω := by
    simp_rw [qntkUCBDesignMatrix_def]
    exact measurable_selfNormDesignMatrix _ _ t fun i _ ↦ hX_meas i
  have hb : Measurable fun ω ↦ qntkUCBRewardTarget arch m contexts actions θ₀ rewards t ω := by
    have hfe : (fun ω ↦ qntkUCBRewardTarget arch m contexts actions θ₀ rewards t ω) =
        selfNormWeightedSum (banditFeatureSeq arch m contexts actions θ₀) rewards t :=
      funext fun ω ↦ by
        rw [qntkUCBRewardTarget_def, selfNormRidgeTarget_def, selfNormWeightedSum_def]
    rw [hfe]
    exact measurable_selfNormWeightedSum _ _ t (fun i _ ↦ hX_meas i) hrew
  have hZinv : Measurable fun ω ↦
      (qntkUCBDesignMatrix arch m contexts actions θ₀ lam t ω)⁻¹ :=
    TauCeti.measurable_matrix_inv.comp hZ
  have hoff : Measurable fun ω ↦
      qntkUCBEstimateOffset arch m contexts actions θ₀ rewards lam t ω := by
    have heq : (fun ω ↦ qntkUCBEstimateOffset arch m contexts actions θ₀ rewards lam t ω) =
        fun ω ↦ WithLp.toLp 2 fun r : Fin (arch.numParams m) ↦
          ∑ j : Fin (arch.numParams m),
            (qntkUCBDesignMatrix arch m contexts actions θ₀ lam t ω)⁻¹ r j *
              (qntkUCBRewardTarget arch m contexts actions θ₀ rewards t ω).ofLp j := by
      ext ω r
      rw [qntkUCBEstimateOffset_def, selfNormRidgeEstimate_def, qntkUCBDesignMatrix_def,
        qntkUCBRewardTarget_def]
      dsimp only [Matrix.toEuclideanLin]
      rw [Matrix.toLpLin_apply]
      rfl
    rw [heq]
    refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun r ↦ ?_)
    refine Finset.measurable_sum _ fun j _ ↦ ?_
    exact ((Matrix.measurable_apply.comp hZinv).mul
      ((continuous_apply j).measurable.comp ((WithLp.measurable_ofLp 2 _).comp hb)))
  have hφ : Measurable fun ω ↦ qnnInitFeatureMap arch m x (θ₀ ω) :=
    (continuous_qnnInitFeatureMap harch m x).measurable.comp hθ₀
  have hpred : Measurable fun ω ↦
      qntkUCBPredReward arch m contexts actions θ₀ rewards lam t x ω := by
    simp_rw [qntkUCBPredReward_def]
    exact continuous_inner.measurable.comp (hφ.prodMk hoff)
  have hrad : Measurable fun ω ↦ qntkUCBRadius arch m contexts actions θ₀ lam nu delta S t ω := by
    simp_rw [qntkUCBRadius_def, selfNormConfidenceRadius_apply]
    have hdet : Measurable fun ω ↦
        (qntkUCBDesignMatrix arch m contexts actions θ₀ lam t ω).det :=
      (Continuous.matrix_det continuous_id).measurable.comp hZ
    exact (((((hdet.div_const _).log).add measurable_const).sqrt).const_mul |nu|).add
      measurable_const
  have hwidth : Measurable fun ω ↦
      qntkUCBWidth arch m contexts actions θ₀ lam nu delta S t x ω := by
    simp_rw [qntkUCBWidth_def]
    exact hrad.mul ((measurable_selfNormDesignNormSq.comp (hZ.prodMk hφ)).sqrt)
  simp_rw [qntkUCBScore_def]
  exact hpred.add hwidth

private lemma qntkUCBScore_zero_one_eq {Ω : Type*} {d T K : ℕ} (arch : QNNArchitecture d)
    (m : ℕ) (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)) (actions : Ω → Fin T → Fin K)
    (θ₀ : Ω → Fin (arch.numParams m) → ℝ) (rewards : ℕ → Ω → ℝ)
    (nu delta S : ℝ) (x : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    qntkUCBScore arch m contexts actions θ₀ rewards 1 nu delta S 0 x ω =
      selfNormConfidenceRadius nu delta (Real.sqrt 1 * S)
          ((1 : ℝ) • (1 : Matrix (Fin (arch.numParams m)) (Fin (arch.numParams m)) ℝ))
          ((1 : ℝ) • (1 : Matrix (Fin (arch.numParams m)) (Fin (arch.numParams m)) ℝ)) *
        ‖qnnInitFeatureMap arch m x (θ₀ ω)‖ := by
  rw [qntkUCBScore_def, qntkUCBPredReward_def, qntkUCBEstimateOffset_def,
    selfNormRidgeEstimate_zero, inner_zero_right, zero_add, qntkUCBWidth_def,
    qntkUCBRadius_def, qntkUCBDesignMatrix_def, selfNormDesignMatrix_zero]
  congr 1
  have hsn : selfNormDesignNormSq
      ((1 : ℝ) • (1 : Matrix (Fin (arch.numParams m)) (Fin (arch.numParams m)) ℝ))
      (qnnInitFeatureMap arch m x (θ₀ ω)) =
      ‖qnnInitFeatureMap arch m x (θ₀ ω)‖ ^ 2 := by
    rw [one_smul, ← selfNormPrimalNormSq_inv_eq_selfNormDesignNormSq,
      Matrix.inv_eq_right_inv (Matrix.one_mul 1)]
    simpa only [one_smul, one_mul] using
      selfNormPrimalNormSq_smul_one 1 (qnnInitFeatureMap arch m x (θ₀ ω))
  rw [hsn, Real.sqrt_sq (norm_nonneg _)]

private lemma card_filter_mod_four_one_le_zero (m : ℕ) :
    (Finset.univ.filter fun k : Fin m ↦ k.val % 4 = 1).card ≤
      (Finset.univ.filter fun k : Fin m ↦ k.val % 4 = 0).card := by
  refine Finset.card_le_card_of_injOn (fun k : Fin m ↦ (⟨k.val - 1, by omega⟩ : Fin m))
    (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    omega
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
    have hval := congrArg Fin.val heq
    dsimp only at hval
    ext
    omega

private lemma qnnInitFeatureMap_cyclicNN_zero_apply {d m : ℕ} (hd : 0 < d)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin ((cyclicNNArchitecture hd).numParams m)) :
    (qnnInitFeatureMap (cyclicNNArchitecture hd) m x 0).ofLp k =
      -(2 / Real.sqrt m) * Real.sin (2 * x.ofLp ⟨k.val % d, Nat.mod_lt k.val hd⟩) := by
  rw [qnnInitFeatureMap_apply, qnnModelGrad_apply]
  have h1 : (cyclicNNArchitecture hd).kernelNorm m = 1 := rfl
  have h2 : qnnPartialDeriv ((cyclicNNArchitecture hd).outputNorm m)
        ((cyclicNNArchitecture hd).initState m) ((cyclicNNArchitecture hd).circuit m x)
        ((cyclicNNArchitecture hd).obs m) 0 k =
      qnnPartialDeriv (Real.sqrt m) (ket fun _ : Fin m ↦ false) (cyclicNNCircuit hd x)
        pauliZOp (0 : Fin m → ℝ) ⟨k.val, k.isLt⟩ := rfl
  rw [h1, Real.sqrt_one, div_one, one_mul, h2, qnnPartialDeriv_cyclicNNCircuit]
  simp [cyclicCoordEncode_apply]

private lemma dotProduct_ofLp {ι : Type*} [Fintype ι] (u v : EuclideanSpace ℝ ι) :
    u.ofLp ⬝ᵥ v.ofLp = ⟪u, v⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma selfNormDesignNormSq_one_add_vecMulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a x : EuclideanSpace ℝ ι) :
    let Z : Matrix ι ι ℝ := 1 + Matrix.vecMulVec a.ofLp a.ofLp
    selfNormDesignNormSq Z x = ‖x‖ ^ 2 - ⟪a, x⟫_ℝ ^ 2 / (1 + ‖a‖ ^ 2) := by
  intro Z
  have hZ_pd : Z.PosDef := (Matrix.PosDef.one (R := ℝ)).add_posSemidef
    (by simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star a.ofLp)
  let c : ℝ := ⟪a, x⟫_ℝ / (1 + ‖a‖ ^ 2)
  let w : EuclideanSpace ℝ ι := x - c • a
  have hden : (1 + ‖a‖ ^ 2) ≠ 0 := by positivity
  have haw : a.ofLp ⬝ᵥ w.ofLp = c := by
    rw [dotProduct_ofLp]
    dsimp only [w, c]
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hden]
    ring
  have hZw : Z *ᵥ w.ofLp = x.ofLp := by
    ext i
    dsimp only [Z]
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
    have hmul : (∑ j : ι, a.ofLp i * a.ofLp j * w.ofLp j) = a.ofLp i * (a.ofLp ⬝ᵥ w.ofLp) := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul, haw]
    dsimp only [w, c]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hinv_x : Z⁻¹ *ᵥ x.ofLp = w.ofLp := by
    calc Z⁻¹ *ᵥ x.ofLp = Z⁻¹ *ᵥ (Z *ᵥ w.ofLp) := by rw [hZw]
      _ = (Z⁻¹ * Z) *ᵥ w.ofLp := Matrix.mulVec_mulVec _ _ _
      _ = 1 *ᵥ w.ofLp := by
          rw [Matrix.nonsing_inv_mul Z (isUnit_iff_ne_zero.mpr hZ_pd.det_pos.ne')]
      _ = w.ofLp := Matrix.one_mulVec w.ofLp
  rw [selfNormDesignNormSq_eq_dotProduct, hinv_x, dotProduct_ofLp]
  dsimp only [w, c]
  rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_smul_right, real_inner_comm x a]
  ring

private lemma inv_one_add_vecMulVec_toEuclideanLin_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : EuclideanSpace ℝ ι) (r₀ : ℝ) :
    let Z : Matrix ι ι ℝ := 1 + Matrix.vecMulVec a.ofLp a.ofLp
    Z⁻¹.toEuclideanLin (r₀ • a) = (r₀ / (1 + ‖a‖ ^ 2)) • a := by
  intro Z
  have hZ_pd : Z.PosDef := (Matrix.PosDef.one (R := ℝ)).add_posSemidef
    (by simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star a.ofLp)
  let u : EuclideanSpace ℝ ι := (r₀ / (1 + ‖a‖ ^ 2)) • a
  have hden : (1 + ‖a‖ ^ 2) ≠ 0 := by positivity
  have haa : a.ofLp ⬝ᵥ a.ofLp = ‖a‖ ^ 2 := by
    rw [dotProduct_ofLp, real_inner_self_eq_norm_sq]
  have hZu : Z *ᵥ u.ofLp = (r₀ • a).ofLp := by
    ext i
    dsimp only [Z]
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
    have hmul : (∑ j : ι, a.ofLp i * a.ofLp j * u.ofLp j) =
        a.ofLp i * ((r₀ / (1 + ‖a‖ ^ 2)) * (a.ofLp ⬝ᵥ a.ofLp)) := by
      rw [dotProduct, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [u]
      simp only [PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hmul, haa]
    dsimp only [u]
    simp only [PiLp.smul_apply, smul_eq_mul]
    field_simp [hden]
  have hinv : Z⁻¹ *ᵥ (r₀ • a).ofLp = u.ofLp := by
    calc Z⁻¹ *ᵥ (r₀ • a).ofLp = Z⁻¹ *ᵥ (Z *ᵥ u.ofLp) := by rw [hZu]
      _ = (Z⁻¹ * Z) *ᵥ u.ofLp := Matrix.mulVec_mulVec _ _ _
      _ = 1 *ᵥ u.ofLp := by
          rw [Matrix.nonsing_inv_mul Z (isUnit_iff_ne_zero.mpr hZ_pd.det_pos.ne')]
      _ = u.ofLp := Matrix.one_mulVec u.ofLp
  ext i
  dsimp only [Matrix.toEuclideanLin]
  rw [Matrix.toLpLin_apply, hinv]

/-- **Joint non-vacuity witness** instantiating every architectural, bandit, policy, normalization,
positive-definiteness, realizability, high-probability regret, and expected regret hypothesis
simultaneously on `d = 4`, `T = 2`, `K = 2` using `cyclicNNArchitecture`, unit contexts
`!₂[1, 0, 0, 0]`, `!₂[0, 1, 0, 0]`, `!₂[3/5, 0, 4/5, 0]`, `!₂[-3/5, 0, 4/5, 0]`,
`h x = 1 / 2 + (1 / 4) * sin (x 0) + (1 / 8) * sin (x 2)`, `S = 40`, `λ = 1`, `ν = 1`, and
`δ = 1 / 2 = 1 / T`, over the product probability space `((Fin m → ℝ) × Bool, qnnInitMeasure m ×
fairCoinBool)` with strictly increasing filtration `ℱ 0 < ℱ 1`, nonzero conditionally sub-Gaussian
noise `noise 0 (θ, b) = ±1`, nonzero ridge target `b_1`, and round-1 action strictly responding
to round-0 reward feedback. -/
theorem exists_joint_qntk_ucb_bandit_witness :
    ∃ (contexts : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 4))
      (h : EuclideanSpace ℝ (Fin 4) → ℝ) (optArm : Fin 2 → Fin 2) (M₀ : ℕ),
      let arch := cyclicNNArchitecture (by decide : 0 < 4)
      0 < M₀ ∧
      IsValidQNNArchitecture arch ∧
      HasCircuitLightConeBounds arch 1 (fun _ ↦ 3) (fun _ ↦ 3) ∧
      HasLightConeScaling arch (fun _ ↦ 3) (fun _ ↦ 3) ∧
      HasUniformKernelNormLowerBound arch ∧
      HasLimitingQNTK arch Set.univ cyclicNNLimitingQNTK ∧
      HasGaussianProcessLimit arch Set.univ
        (fun x x' ↦ (1 / 4 : ℝ) * cyclicNNLimitingQNTK x x') ∧
      AreNormalizedContexts contexts ∧
      IsLimitingQNTKPosDef cyclicNNLimitingQNTK contexts (1 / 200) ∧
      IsOptimalArm h contexts optArm ∧
      (∀ t : Fin 2, h (contexts t 1) < h (contexts t (optArm t))) ∧
      2 * selfNormDesignNormSq (kernelGramMatrix cyclicNNLimitingQNTK contexts)
        (WithLp.toLp 2 fun i : Fin 2 × Fin 2 ↦ h (contexts i.1 i.2)) ≤ (40 : ℝ) ^ 2 ∧
      max (1 : ℝ) ((40 : ℝ)⁻¹ ^ 2) ≤ 1 ∧
      ∀ m : ℕ, M₀ ≤ m →
        ∃ (ℱ : Filtration ℕ
              (inferInstance : MeasurableSpace ((Fin (arch.numParams m) → ℝ) × Bool)))
          (P : Measure ((Fin (arch.numParams m) → ℝ) × Bool)) (_ : IsProbabilityMeasure P)
          (actions : ((Fin (arch.numParams m) → ℝ) × Bool) → Fin 2 → Fin 2)
          (noise rewards : ℕ → ((Fin (arch.numParams m) → ℝ) × Bool) → ℝ),
          ℱ 0 < ℱ 1 ∧
          ¬ Measurable[ℱ 0] (noise 0) ∧
          IsBanditRewardModel ℱ P arch m contexts h actions Prod.fst noise rewards 1 ∧
          Measure.map (Prod.fst :
              ((Fin (arch.numParams m) → ℝ) × Bool) → Fin (arch.numParams m) → ℝ) P =
            qnnInitMeasure (arch.numParams m) ∧
          IsQNTKUCBPolicy ℱ arch m contexts actions Prod.fst rewards
            1 1 (Real.exp (-1 / 16) * (1 / 2)) 40 ∧
          qntkUCBRewardTarget arch m contexts actions Prod.fst rewards 1 (0, true) ≠ 0 ∧
          actions (0, true) 1 ≠ actions (0, false) 1 ∧
          1 - (1 / 2 : ℝ) ≤ P.real
            {ω : (Fin (arch.numParams m) → ℝ) × Bool | ∃ θStar : Fin (arch.numParams m) → ℝ,
              (∀ t a, ⟪qnnModelGrad arch m (contexts t a) ω.1,
                  WithLp.toLp 2 (θStar - ω.1)⟫_ℝ = h (contexts t a)) ∧
              (∀ t a, ⟪qnnInitFeatureMap arch m (contexts t a) ω.1,
                  Real.sqrt (arch.kernelNorm m) • WithLp.toLp 2 (θStar - ω.1)⟫_ℝ =
                h (contexts t a)) ∧
              arch.kernelNorm m * ‖WithLp.toLp 2 (θStar - ω.1)‖ ^ 2 ≤
                2 * selfNormDesignNormSq (kernelGramMatrix cyclicNNLimitingQNTK contexts)
                  (WithLp.toLp 2 fun i : Fin 2 × Fin 2 ↦ h (contexts i.1 i.2))} ∧
          1 - (1 / 2 : ℝ) ≤ P.real {ω |
            cumulativeRegret h contexts optArm actions ω ≤
              3 * Real.sqrt (2 : ℝ) *
                Real.sqrt (quantumEffectiveDim cyclicNNLimitingQNTK contexts 1 *
                  Real.log (1 + ((2 * 2 : ℕ) : ℝ) / 1) + 1) *
                (1 * Real.sqrt (quantumEffectiveDim cyclicNNLimitingQNTK contexts 1 *
                    Real.log (1 + ((2 * 2 : ℕ) : ℝ) / 1) + 1 + 2 * Real.log (1 / (1 / 2 : ℝ))) +
                  Real.sqrt 1 * 40)} ∧
          expectedCumulativeRegret P h contexts optArm actions ≤
            3 * Real.sqrt (2 : ℝ) *
              Real.sqrt (quantumEffectiveDim cyclicNNLimitingQNTK contexts 1 *
                Real.log (1 + ((2 * 2 : ℕ) : ℝ) / 1) + 1) *
              (1 * Real.sqrt (quantumEffectiveDim cyclicNNLimitingQNTK contexts 1 *
                  Real.log (1 + ((2 * 2 : ℕ) : ℝ) / 1) + 1 + 2 * Real.log (2 : ℝ)) +
                Real.sqrt 1 * 40) + 1 := by
  have hd4 : 0 < (4 : ℕ) := by decide
  let arch := cyclicNNArchitecture hd4
  let contexts := witnessContexts
  let h := witnessReward
  let optArm : Fin 2 → Fin 2 := fun _ ↦ 0
  have hnorm_ctx : AreNormalizedContexts contexts := by
    intro t a
    have hsq : ‖contexts t a‖ ^ 2 = 1 := by
      fin_cases t <;> fin_cases a <;>
        · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
          simp only [contexts, witnessContexts, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
            Matrix.cons_val_three]
          norm_num
    have hsqrt := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] at hsqrt
  have hk : IsLimitingQNTKPosDef cyclicNNLimitingQNTK contexts (1 / 200) := witnessKbar_posDef
  have hh_mem : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
    have hs0 := Real.sin_mem_Icc (x 0)
    have hs2 := Real.sin_mem_Icc (x 2)
    dsimp only [h, witnessReward]
    constructor <;> linarith [hs0.1, hs0.2, hs2.1, hs2.2]
  have hsin1_pos : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
  have hsin35_pos : 0 < Real.sin (3 / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
  have hopt_gap : ∀ t : Fin 2, h (contexts t 1) < h (contexts t (optArm t)) := fun t ↦ by
    fin_cases t
    · simp only [h, witnessReward, optArm, contexts, witnessContexts, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Real.sin_zero]
      linarith
    · simp only [h, witnessReward, optArm, contexts, witnessContexts, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [show (-3 / 5 : ℝ) = -(3 / 5 : ℝ) by ring, Real.sin_neg]
      linarith
  have hopt : IsOptimalArm h contexts optArm := fun t a ↦ by
    fin_cases a
    · exact le_rfl
    · exact (hopt_gap t).le
  have hS_ge : 2 * selfNormDesignNormSq (kernelGramMatrix cyclicNNLimitingQNTK contexts)
      (WithLp.toLp 2 fun i : Fin 2 × Fin 2 ↦ h (contexts i.1 i.2)) ≤ (40 : ℝ) ^ 2 := by
    let hVec : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
      WithLp.toLp 2 fun i : Fin 2 × Fin 2 ↦ h (contexts i.1 i.2)
    have hle := selfNormDesignNormSq_le_of_smul_one_le (by norm_num : (0 : ℝ) < 1 / 200)
      hk.lam0_smul_le hVec
    have hnorm_sq : ‖hVec‖ ^ 2 ≤ 4 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
        Fin.sum_univ_two]
      have hbd : ∀ i : Fin 2 × Fin 2, h (contexts i.1 i.2) ^ 2 ≤ 1 := fun i ↦ by
        have hm := hh_mem (contexts i.1 i.2)
        nlinarith [hm.1, hm.2]
      dsimp only [hVec]
      linarith [hbd (0, 0), hbd (0, 1), hbd (1, 0), hbd (1, 1)]
    have hmul : selfNormDesignNormSq (kernelGramMatrix cyclicNNLimitingQNTK contexts) hVec ≤
        4 / (1 / 200) := hle.trans (div_le_div_of_nonneg_right hnorm_sq (by norm_num))
    linarith
  have hlam_ge : max (1 : ℝ) ((40 : ℝ)⁻¹ ^ 2) ≤ 1 := by norm_num
  have hT2 : (0 : ℕ) < 2 := by decide
  have hK2 : (0 : ℕ) < 2 := by decide
  have hdelta_pos : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨Mreg, hMreg_pos, hMreg⟩ := thm_regret_cyclicNN hd4 hT2 hK2 zero_lt_one
    contexts h hk (by norm_num : (0 : ℝ) < 40) hS_ge hlam_ge hdelta_pos
  obtain ⟨Mcor, hMcor_pos, hMcor⟩ := corollary_expected_regret_cyclicNN hd4 hK2 zero_lt_one
    contexts h hk (by norm_num : (0 : ℝ) < 40) hS_ge hlam_ge optArm hopt
  let ε_real : ℝ := (1 / 200 : ℝ) / (2 * ((2 * 2 : ℕ) : ℝ))
  have hε_real_pos : 0 < ε_real := by norm_num [ε_real]
  obtain ⟨Mreal, hMreal_pos, hMreal⟩ :=
    lemma_qnn_structure hd4 contexts hε_real_pos hdelta_pos
  refine ⟨contexts, h, optArm, max Mreg (max Mreal Mcor),
    lt_of_lt_of_le hMreg_pos (le_max_left _ _),
    isValidQNNArchitecture_cyclicNNArchitecture hd4,
    hasCircuitLightConeBounds_cyclicNNArchitecture hd4,
    hasLightConeScaling_cyclicNNArchitecture hd4,
    hasUniformKernelNormLowerBound_cyclicNNArchitecture hd4,
    hasLimitingQNTK_cyclicNNArchitecture hd4,
    hasGaussianProcessLimit_cyclicNNArchitecture hd4,
    hnorm_ctx, hk, hopt, hopt_gap, hS_ge, hlam_ge, fun m hm ↦ ?_⟩
  have hm_reg : Mreg ≤ m := le_trans (le_max_left _ _) hm
  have hm_real : Mreal ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hm_cor : Mcor ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
  have hm_pos : 0 < m := lt_of_lt_of_le hMreg_pos hm_reg
  have hm_p_pos : 0 < arch.numParams m := hm_pos
  let ℱ := witnessFiltration (arch.numParams m)
  let P : Measure ((Fin (arch.numParams m) → ℝ) × Bool) :=
    (qnnInitMeasure (arch.numParams m)).prod fairCoinBool
  have : IsProbabilityMeasure fairCoinBool := isProbabilityMeasure_fairCoinBool
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let noise : ℕ → ((Fin (arch.numParams m) → ℝ) × Bool) → ℝ :=
    fun t ω ↦ if t = 0 then (if ω.2 then 1 else -1) else 0
  let delta_ucb : ℝ := Real.exp (-1 / 16) * (1 / 2)
  let act0 : (Fin (arch.numParams m) → ℝ) → Fin 2 := fun θ ↦
    if ‖qnnInitFeatureMap arch m (contexts 0 0) θ‖ <
        ‖qnnInitFeatureMap arch m (contexts 0 1) θ‖ then 1 else 0
  let actions0 : ((Fin (arch.numParams m) → ℝ) × Bool) → Fin 2 → Fin 2 := fun ω _ ↦ act0 ω.1
  let rewards0 : ℕ → ((Fin (arch.numParams m) → ℝ) × Bool) → ℝ :=
    fun t ω ↦ if t = 0 then h (contexts 0 (act0 ω.1)) + noise 0 ω else 0
  let act1 : ((Fin (arch.numParams m) → ℝ) × Bool) → Fin 2 := fun ω ↦
    if qntkUCBScore arch m contexts actions0 Prod.fst rewards0 1 1 delta_ucb 40 1
          (contexts 1 0) ω <
        qntkUCBScore arch m contexts actions0 Prod.fst rewards0 1 1 delta_ucb 40 1
          (contexts 1 1) ω then 1 else 0
  let actions : ((Fin (arch.numParams m) → ℝ) × Bool) → Fin 2 → Fin 2 := fun ω t ↦
    if t = 0 then act0 ω.1 else act1 ω
  let rewards : ℕ → ((Fin (arch.numParams m) → ℝ) × Bool) → ℝ := fun t ω ↦
    if ht : t < 2 then h (contexts ⟨t, ht⟩ (actions ω ⟨t, ht⟩)) + noise t ω else 0
  have hfilt_strict := witnessFiltration_zero_lt_one (arch.numParams m)
  have hnoise_not_meas : ¬ Measurable[ℱ 0] (noise 0) := by
    simpa only [noise, ↓reduceIte] using hfilt_strict.2
  have hact0_meas : Measurable act0 := by
    have hcont : ∀ a : Fin 2, Continuous fun θ : Fin (arch.numParams m) → ℝ ↦
        ‖qnnInitFeatureMap arch m (contexts 0 a) θ‖ :=
      fun a ↦ continuous_norm_qnnInitFeatureMap
        (isValidQNNArchitecture_cyclicNNArchitecture hd4) m (contexts 0 a)
    exact Measurable.ite (isOpen_lt (hcont 0) (hcont 1)).measurableSet
      measurable_const measurable_const
  have hact0_meas0 :
      Measurable[ℱ 0] (fun ω : (Fin (arch.numParams m) → ℝ) × Bool ↦ act0 ω.1) :=
    hact0_meas.comp (measurable_iff_comap_le.mpr le_rfl)
  have hact_meas : ∀ t : Fin 2, Measurable[ℱ t.val] (fun ω ↦ actions ω t) := fun t ↦ by
    rcases eq_or_ne t 0 with rfl | ht0
    · have hact0_fn : (fun ω ↦ actions ω 0) = fun ω ↦ act0 ω.1 :=
        funext fun ω ↦ by simp [actions]
      rw [hact0_fn]
      exact hact0_meas0
    · obtain rfl : t = 1 := by omega
      have hact0_full : ∀ s : Fin 2,
          Measurable fun ω : (Fin (arch.numParams m) → ℝ) × Bool ↦ actions0 ω s :=
        fun _ ↦ hact0_meas.comp measurable_fst
      have hrew0 : ∀ i < 1, Measurable (rewards0 i) := fun i hi ↦ by
        obtain rfl : i = 0 := by omega
        refine Measurable.add ?_ ?_
        · exact (measurable_of_countable (fun a : Fin 2 ↦ h (contexts 0 a))).comp
            (hact0_meas.comp measurable_fst)
        · exact (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
            measurable_snd
      have hsc : ∀ a : Fin 2, Measurable fun ω ↦
          qntkUCBScore arch m contexts actions0 Prod.fst rewards0 1 1 delta_ucb 40 1
            (contexts 1 a) ω := fun a ↦
        measurable_qntkUCBScore (isValidQNNArchitecture_cyclicNNArchitecture hd4) m contexts
          actions0 measurable_fst hact0_full rewards0 1 hrew0 zero_lt_one 1 delta_ucb 40
          (contexts 1 a)
      have hact1_meas : Measurable act1 :=
        Measurable.ite (measurableSet_lt (hsc 0) (hsc 1)) measurable_const measurable_const
      have hF1 : ℱ (1 : Fin 2).val = Prod.instMeasurableSpace := by
        simp [ℱ, witnessFiltration]
      have hact1_fn : (fun ω ↦ actions ω 1) = act1 := funext fun ω ↦ by
        have hne : (1 : Fin 2) ≠ 0 := by decide
        simp [actions, hne]
      rw [hF1, hact1_fn]
      exact hact1_meas
  have hmodel : IsBanditRewardModel ℱ P arch m contexts h actions Prod.fst noise rewards 1 :=
    { reward_range := hh_mem
      noise_nonneg := zero_le_one
      noise_subgaussian := isCondSubgaussian_witnessNoise (arch.numParams m)
      reward_eq := fun t ω ↦ by
        dsimp only [rewards]
        split_ifs with hlt
        · rfl
        · exact absurd t.isLt hlt
      theta0_measurable := measurable_iff_comap_le.mpr le_rfl }
  have hlaw : Measure.map (Prod.fst :
      ((Fin (arch.numParams m) → ℝ) × Bool) → Fin (arch.numParams m) → ℝ) P =
      qnnInitMeasure (arch.numParams m) := by
    dsimp only [P]
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hscore1_congr : ∀ x ω,
      qntkUCBScore arch m contexts actions Prod.fst rewards 1 1 delta_ucb 40 1 x ω =
        qntkUCBScore arch m contexts actions0 Prod.fst rewards0 1 1 delta_ucb 40 1 x ω := by
    intro x ω
    have hZ_eq : qntkUCBDesignMatrix arch m contexts actions Prod.fst 1 1 ω =
        qntkUCBDesignMatrix arch m contexts actions0 Prod.fst 1 1 ω := by
      simp only [qntkUCBDesignMatrix_def, selfNormDesignMatrix_def, Finset.range_one,
        Finset.sum_singleton]
      rw [banditFeatureSeq_of_lt _ _ _ _ _ zero_lt_two,
        banditFeatureSeq_of_lt _ _ _ _ _ zero_lt_two]
      simp [actions, actions0]
    have hb_eq : qntkUCBRewardTarget arch m contexts actions Prod.fst rewards 1 ω =
        qntkUCBRewardTarget arch m contexts actions0 Prod.fst rewards0 1 ω := by
      simp only [qntkUCBRewardTarget_def, selfNormRidgeTarget_def, Finset.range_one,
        Finset.sum_singleton]
      rw [banditFeatureSeq_of_lt _ _ _ _ _ zero_lt_two,
        banditFeatureSeq_of_lt _ _ _ _ _ zero_lt_two]
      simp [actions, actions0, rewards, rewards0, noise]
    have hoff_eq : qntkUCBEstimateOffset arch m contexts actions Prod.fst rewards 1 1 ω =
        qntkUCBEstimateOffset arch m contexts actions0 Prod.fst rewards0 1 1 ω := by
      simp only [qntkUCBEstimateOffset_def, selfNormRidgeEstimate_def,
        ← qntkUCBDesignMatrix_def, ← qntkUCBRewardTarget_def, hZ_eq, hb_eq]
    have hrad_eq : qntkUCBRadius arch m contexts actions Prod.fst 1 1 delta_ucb 40 1 ω =
        qntkUCBRadius arch m contexts actions0 Prod.fst 1 1 delta_ucb 40 1 ω := by
      simp only [qntkUCBRadius_def, hZ_eq]
    rw [qntkUCBScore_def, qntkUCBScore_def, qntkUCBPredReward_def, qntkUCBPredReward_def,
      qntkUCBWidth_def, qntkUCBWidth_def, hoff_eq, hrad_eq, hZ_eq]
  have hpolicy : IsQNTKUCBPolicy ℱ arch m contexts actions Prod.fst rewards 1 1 delta_ucb 40 :=
    { actions_adapted := hact_meas
      arm_argmax := fun ω t a ↦ by
        rcases eq_or_ne t 0 with rfl | ht0
        · have hc_nn : 0 ≤ selfNormConfidenceRadius 1 delta_ucb (Real.sqrt 1 * 40)
              ((1 : ℝ) • (1 : Matrix (Fin (arch.numParams m)) (Fin (arch.numParams m)) ℝ))
              ((1 : ℝ) • (1 : Matrix (Fin (arch.numParams m)) (Fin (arch.numParams m)) ℝ)) :=
            selfNormConfidenceRadius_nonneg _ _ (by positivity) _ _
          have hscore_le : ∀ a₁ a₂ : Fin 2,
              ‖qnnInitFeatureMap arch m (contexts 0 a₁) ω.1‖ ≤
                ‖qnnInitFeatureMap arch m (contexts 0 a₂) ω.1‖ →
              qntkUCBScore arch m contexts actions Prod.fst rewards 1 1 delta_ucb 40 0
                  (contexts 0 a₁) ω ≤
                qntkUCBScore arch m contexts actions Prod.fst rewards 1 1 delta_ucb 40 0
                  (contexts 0 a₂) ω := by
            intro a₁ a₂ hle
            rw [qntkUCBScore_zero_one_eq, qntkUCBScore_zero_one_eq]
            exact mul_le_mul_of_nonneg_left hle hc_nn
          by_cases hlt : ‖qnnInitFeatureMap arch m (contexts 0 0) ω.1‖ <
              ‖qnnInitFeatureMap arch m (contexts 0 1) ω.1‖
          · have hact_eq : actions ω 0 = 1 := by simp [actions, act0, hlt]
            rw [hact_eq]
            fin_cases a
            · exact hscore_le 0 1 hlt.le
            · exact le_rfl
          · have hact_eq : actions ω 0 = 0 := by simp [actions, act0, hlt]
            rw [hact_eq]
            fin_cases a
            · exact le_rfl
            · exact hscore_le 1 0 (not_lt.mp hlt)
        · obtain rfl : t = 1 := by omega
          rw [Fin.val_one, hscore1_congr, hscore1_congr]
          by_cases hlt :
              qntkUCBScore arch m contexts actions0 Prod.fst rewards0 1 1 delta_ucb 40 1
                  (contexts 1 0) ω <
                qntkUCBScore arch m contexts actions0 Prod.fst rewards0 1 1 delta_ucb 40 1
                  (contexts 1 1) ω
          · have hact_eq : actions ω 1 = 1 := by
              change (if (1 : Fin 2) = 0 then act0 ω.1 else act1 ω) = 1
              simp [act1, hlt]
            rw [hact_eq]
            fin_cases a
            · exact hlt.le
            · exact le_rfl
          · have hact_eq : actions ω 1 = 0 := by
              change (if (1 : Fin 2) = 0 then act0 ω.1 else act1 ω) = 0
              simp [act1, hlt]
            rw [hact_eq]
            fin_cases a
            · exact le_rfl
            · exact not_lt.mp hlt }
  have hact0_zero : act0 0 = 0 := by
    have hnorm_le : ‖qnnInitFeatureMap arch m (contexts 0 1) 0‖ ≤
        ‖qnnInitFeatureMap arch m (contexts 0 0) 0‖ := by
      have hsq_le : ‖qnnInitFeatureMap arch m (contexts 0 1) 0‖ ^ 2 ≤
          ‖qnnInitFeatureMap arch m (contexts 0 0) 0‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        have hsum_eq : ∀ (r0 : ℕ) (x : EuclideanSpace ℝ (Fin 4)),
            (∀ r : Fin 4, x.ofLp r = if r.val = r0 then 1 else 0) →
            (∑ k : Fin (arch.numParams m), ((qnnInitFeatureMap arch m x 0).ofLp k) ^ 2) =
              ((Finset.univ.filter fun k : Fin (arch.numParams m) ↦ k.val % 4 = r0).card : ℝ) *
                (-(2 / Real.sqrt m) * Real.sin 2) ^ 2 := by
          intro r0 x hx
          have hterm : ∀ k : Fin (arch.numParams m),
              ((qnnInitFeatureMap arch m x 0).ofLp k) ^ 2 =
                if k.val % 4 = r0 then (-(2 / Real.sqrt m) * Real.sin 2) ^ 2 else 0 := fun k ↦ by
            dsimp only [arch]
            rw [qnnInitFeatureMap_cyclicNN_zero_apply hd4, hx]
            dsimp only
            split_ifs with hmod
            · ring_nf
            · simp
          simp only [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have he0 : ∀ r : Fin 4, (contexts 0 0).ofLp r = if r.val = 0 then 1 else 0 := fun r ↦ by
          fin_cases r <;> simp [contexts, witnessContexts]
        have he1 : ∀ r : Fin 4, (contexts 0 1).ofLp r = if r.val = 1 then 1 else 0 := fun r ↦ by
          fin_cases r <;> simp [contexts, witnessContexts]
        rw [hsum_eq 0 (contexts 0 0) he0, hsum_eq 1 (contexts 0 1) he1]
        exact mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (card_filter_mod_four_one_le_zero (arch.numParams m))) (sq_nonneg _)
      have hsqrt := Real.sqrt_le_sqrt hsq_le
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt
    dsimp only [act0]
    exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hnorm_le)
  let aVec : EuclideanSpace ℝ (Fin (arch.numParams m)) := qnnInitFeatureMap arch m (contexts 0 0) 0
  have ha_apply : ∀ k : Fin (arch.numParams m), aVec.ofLp k =
      if k.val % 4 = 0 then -(2 / Real.sqrt m) * Real.sin 2 else 0 := fun k ↦ by
    dsimp only [aVec, arch]
    rw [qnnInitFeatureMap_cyclicNN_zero_apply hd4]
    have h4 : k.val % 4 = 0 ∨ k.val % 4 = 1 ∨ k.val % 4 = 2 ∨ k.val % 4 = 3 := by omega
    rcases h4 with h4 | h4 | h4 | h4 <;>
      simp [contexts, witnessContexts, h4]
  have hphi_u_apply : ∀ k : Fin (arch.numParams m),
      (qnnInitFeatureMap arch m (contexts 1 0) 0).ofLp k =
        if k.val % 4 = 0 then -(2 / Real.sqrt m) * Real.sin (6 / 5)
        else if k.val % 4 = 2 then -(2 / Real.sqrt m) * Real.sin (8 / 5) else 0 := fun k ↦ by
    dsimp only [arch]
    rw [qnnInitFeatureMap_cyclicNN_zero_apply hd4]
    have h4 : k.val % 4 = 0 ∨ k.val % 4 = 1 ∨ k.val % 4 = 2 ∨ k.val % 4 = 3 := by omega
    rcases h4 with h4 | h4 | h4 | h4 <;>
      simp [contexts, witnessContexts, h4] <;> norm_num
  have hphi_v_apply : ∀ k : Fin (arch.numParams m),
      (qnnInitFeatureMap arch m (contexts 1 1) 0).ofLp k =
        if k.val % 4 = 0 then (2 / Real.sqrt m) * Real.sin (6 / 5)
        else if k.val % 4 = 2 then -(2 / Real.sqrt m) * Real.sin (8 / 5) else 0 := fun k ↦ by
    dsimp only [arch]
    rw [qnnInitFeatureMap_cyclicNN_zero_apply hd4]
    have h4 : k.val % 4 = 0 ∨ k.val % 4 = 1 ∨ k.val % 4 = 2 ∨ k.val % 4 = 3 := by omega
    rcases h4 with h4 | h4 | h4 | h4
    · have h0 : -(2 / Real.sqrt m) * Real.sin (2 * (-3 / 5 : ℝ)) =
          (2 / Real.sqrt m) * Real.sin (6 / 5) := by
        rw [show (2 * (-3 / 5 : ℝ)) = -(6 / 5 : ℝ) by ring, Real.sin_neg]
        ring
      simpa [contexts, witnessContexts, h4] using h0
    · simp [contexts, witnessContexts, h4]
    · simp [contexts, witnessContexts, h4]
      norm_num
    · simp [contexts, witnessContexts, h4]
  have hnorm_uv : ‖qnnInitFeatureMap arch m (contexts 1 1) 0‖ =
      ‖qnnInitFeatureMap arch m (contexts 1 0) 0‖ := by
    have hsq : ‖qnnInitFeatureMap arch m (contexts 1 1) 0‖ ^ 2 =
        ‖qnnInitFeatureMap arch m (contexts 1 0) 0‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hphi_u_apply k, hphi_v_apply k]
      have h4 : k.val % 4 = 0 ∨ k.val % 4 = 1 ∨ k.val % 4 = 2 ∨ k.val % 4 = 3 := by omega
      rcases h4 with h4 | h4 | h4 | h4 <;> simp [h4]
    have hsqrt := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have hinner_av : ⟪aVec, qnnInitFeatureMap arch m (contexts 1 1) 0⟫_ℝ =
      -⟪aVec, qnnInitFeatureMap arch m (contexts 1 0) 0⟫_ℝ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ha_apply k, hphi_u_apply k, hphi_v_apply k]
    have h4 : k.val % 4 = 0 ∨ k.val % 4 = 1 ∨ k.val % 4 = 2 ∨ k.val % 4 = 3 := by omega
    rcases h4 with h4 | h4 | h4 | h4 <;> simp [h4]
  have hinner_ua_pos : 0 < ⟪qnnInitFeatureMap arch m (contexts 1 0) 0, aVec⟫_ℝ := by
    rw [← dotProduct_ofLp, dotProduct]
    have hterm_nn : ∀ k : Fin (arch.numParams m), 0 ≤
        (qnnInitFeatureMap arch m (contexts 1 0) 0).ofLp k * aVec.ofLp k := fun k ↦ by
      rw [hphi_u_apply k, ha_apply k]
      by_cases h0 : k.val % 4 = 0
      · simp only [h0, ↓reduceIte]
        have : 0 < Real.sin (6 / 5) := by linarith [half_lt_sin_six_fifths]
        have : 0 < Real.sin 2 := sin_two_pos
        have hprod : (-(2 / Real.sqrt m) * Real.sin (6 / 5)) * (-(2 / Real.sqrt m) * Real.sin 2) =
            (4 / (Real.sqrt m) ^ 2) * Real.sin (6 / 5) * Real.sin 2 := by ring
        rw [hprod]
        positivity
      · simp [h0]
    have h0_mem : (⟨0, hm_p_pos⟩ : Fin (arch.numParams m)) ∈ Finset.univ := Finset.mem_univ _
    have h0_pos : 0 < (qnnInitFeatureMap arch m (contexts 1 0) 0).ofLp ⟨0, hm_p_pos⟩ *
        aVec.ofLp ⟨0, hm_p_pos⟩ := by
      rw [hphi_u_apply ⟨0, hm_p_pos⟩, ha_apply ⟨0, hm_p_pos⟩]
      simp only [Nat.zero_mod, ↓reduceIte]
      have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm_pos)
      have hs1 : 0 < Real.sin (6 / 5) := by linarith [half_lt_sin_six_fifths]
      have hs2 : 0 < Real.sin 2 := sin_two_pos
      have hprod : (-(2 / Real.sqrt m) * Real.sin (6 / 5)) * (-(2 / Real.sqrt m) * Real.sin 2) =
          (4 / (Real.sqrt m) ^ 2) * Real.sin (6 / 5) * Real.sin 2 := by ring
      rw [hprod]
      positivity
    exact Finset.sum_pos' (fun k _ ↦ hterm_nn k) ⟨⟨0, hm_p_pos⟩, h0_mem, h0_pos⟩
  have hZ1_at_zero : ∀ b : Bool,
      qntkUCBDesignMatrix arch m contexts actions Prod.fst 1 1 (0, b) =
        1 + Matrix.vecMulVec aVec.ofLp aVec.ofLp := fun b ↦ by
    simp only [qntkUCBDesignMatrix_def, selfNormDesignMatrix_def, Finset.range_one,
      Finset.sum_singleton, one_smul]
    rw [banditFeatureSeq_of_lt _ _ _ _ _ zero_lt_two]
    have hact_z : actions (0, b) 0 = 0 := by simp [actions, hact0_zero]
    rw [show (⟨0, zero_lt_two⟩ : Fin 2) = 0 from rfl, hact_z]
  have hb1_at_zero : ∀ b : Bool,
      qntkUCBRewardTarget arch m contexts actions Prod.fst rewards 1 (0, b) =
        rewards 0 (0, b) • aVec := fun b ↦ by
    simp only [qntkUCBRewardTarget_def, selfNormRidgeTarget_def, Finset.range_one,
      Finset.sum_singleton]
    rw [banditFeatureSeq_of_lt _ _ _ _ _ zero_lt_two]
    have hact_z : actions (0, b) 0 = 0 := by simp [actions, hact0_zero]
    rw [show (⟨0, zero_lt_two⟩ : Fin 2) = 0 from rfl, hact_z]
  have hr0_true_pos : 0 < rewards 0 (0, true) := by
    have heq : rewards 0 (0, true) = h (contexts 0 0) + 1 := by
      simp [rewards, actions, hact0_zero, noise]
    rw [heq]
    have hm := hh_mem (contexts 0 0)
    linarith [hm.1]
  have hr0_false_neg : rewards 0 (0, false) < 0 := by
    have heq : rewards 0 (0, false) = h (contexts 0 0) - 1 := by
      simp [rewards, actions, hact0_zero, noise]; ring
    have hle : h (contexts 0 0) ≤ 3 / 4 := by
      simp only [h, witnessReward, contexts, witnessContexts, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Real.sin_zero]
      linarith [Real.sin_le_one 1]
    linarith
  have hb1_ne_zero :
      qntkUCBRewardTarget arch m contexts actions Prod.fst rewards 1 (0, true) ≠ 0 := by
    rw [hb1_at_zero true]
    intro hzero
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (arch.numParams m)) ↦
        v.ofLp ⟨0, hm_p_pos⟩) hzero
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h0
    have ha0_ne : aVec.ofLp ⟨0, hm_p_pos⟩ ≠ 0 := by
      rw [ha_apply ⟨0, hm_p_pos⟩]
      simp only [Nat.zero_mod, ↓reduceIte]
      have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm_pos)
      have hs2_ne : Real.sin 2 ≠ 0 := sin_two_pos.ne'
      exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero two_ne_zero hsqrt_pos.ne')) hs2_ne
    rcases mul_eq_zero.mp h0 with hr0 | ha0
    · linarith
    · exact ha0_ne ha0
  have hwidth_eq : ∀ b : Bool,
      qntkUCBWidth arch m contexts actions Prod.fst 1 1 delta_ucb 40 1 (contexts 1 0) (0, b) =
        qntkUCBWidth arch m contexts actions Prod.fst 1 1 delta_ucb 40 1
          (contexts 1 1) (0, b) := fun b ↦ by
    simp only [qntkUCBWidth_def, hZ1_at_zero b]
    congr 2
    rw [selfNormDesignNormSq_one_add_vecMulVec, selfNormDesignNormSq_one_add_vecMulVec,
      hnorm_uv, hinner_av, neg_sq]
  have hpred_u : ∀ b : Bool,
      qntkUCBPredReward arch m contexts actions Prod.fst rewards 1 1 (contexts 1 0) (0, b) =
        (rewards 0 (0, b) / (1 + ‖aVec‖ ^ 2)) *
          ⟪qnnInitFeatureMap arch m (contexts 1 0) 0, aVec⟫_ℝ := fun b ↦ by
    rw [qntkUCBPredReward_def, qntkUCBEstimateOffset_def, selfNormRidgeEstimate_def,
      ← qntkUCBDesignMatrix_def, ← qntkUCBRewardTarget_def, hZ1_at_zero b, hb1_at_zero b,
      inv_one_add_vecMulVec_toEuclideanLin_smul, real_inner_smul_right]
  have hpred_v : ∀ b : Bool,
      qntkUCBPredReward arch m contexts actions Prod.fst rewards 1 1 (contexts 1 1) (0, b) =
        -(rewards 0 (0, b) / (1 + ‖aVec‖ ^ 2)) *
          ⟪qnnInitFeatureMap arch m (contexts 1 0) 0, aVec⟫_ℝ := fun b ↦ by
    have h_neg : ⟪qnnInitFeatureMap arch m (contexts 1 1) 0, aVec⟫_ℝ =
        -⟪qnnInitFeatureMap arch m (contexts 1 0) 0, aVec⟫_ℝ := by
      rw [real_inner_comm, hinner_av, real_inner_comm aVec _]
    rw [qntkUCBPredReward_def, qntkUCBEstimateOffset_def, selfNormRidgeEstimate_def,
      ← qntkUCBDesignMatrix_def, ← qntkUCBRewardTarget_def, hZ1_at_zero b, hb1_at_zero b,
      inv_one_add_vecMulVec_toEuclideanLin_smul, real_inner_smul_right,
      show ((0, b).1 : Fin (arch.numParams m) → ℝ) = 0 from rfl, h_neg]
    ring
  have hact1_true : actions (0, true) 1 = 0 := by
    have hlt : qntkUCBScore arch m contexts actions0 Prod.fst rewards0 1 1 delta_ucb 40 1
          (contexts 1 1) (0, true) <
        qntkUCBScore arch m contexts actions0 Prod.fst rewards0 1 1 delta_ucb 40 1
          (contexts 1 0) (0, true) := by
      rw [← hscore1_congr, ← hscore1_congr, qntkUCBScore_def, qntkUCBScore_def, hwidth_eq true,
        hpred_u true, hpred_v true]
      have hp : 0 < (rewards 0 (0, true) / (1 + ‖aVec‖ ^ 2)) *
          ⟪qnnInitFeatureMap arch m (contexts 1 0) 0, aVec⟫_ℝ := by positivity
      linarith
    have hnot : ¬ (qntkUCBScore arch m contexts actions0 Prod.fst rewards0 1 1 delta_ucb 40 1
          (contexts 1 0) (0, true) <
        qntkUCBScore arch m contexts actions0 Prod.fst rewards0 1 1 delta_ucb 40 1
          (contexts 1 1) (0, true)) := not_lt.mpr hlt.le
    change (if (1 : Fin 2) = 0 then act0 0 else act1 (0, true)) = 0
    simp [act1, hnot]
  have hact1_false : actions (0, false) 1 = 1 := by
    have hlt : qntkUCBScore arch m contexts actions0 Prod.fst rewards0 1 1 delta_ucb 40 1
          (contexts 1 0) (0, false) <
        qntkUCBScore arch m contexts actions0 Prod.fst rewards0 1 1 delta_ucb 40 1
          (contexts 1 1) (0, false) := by
      rw [← hscore1_congr, ← hscore1_congr, qntkUCBScore_def, qntkUCBScore_def, hwidth_eq false,
        hpred_u false, hpred_v false]
      have hn : (rewards 0 (0, false) / (1 + ‖aVec‖ ^ 2)) *
          ⟪qnnInitFeatureMap arch m (contexts 1 0) 0, aVec⟫_ℝ < 0 :=
        mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hr0_false_neg (by positivity)) hinner_ua_pos
      linarith
    change (if (1 : Fin 2) = 0 then act0 0 else act1 (0, false)) = 1
    simp [act1, hlt]
  have hact1_ne : actions (0, true) 1 ≠ actions (0, false) 1 := by
    rw [hact1_true, hact1_false]
    decide
  obtain ⟨hscale_real, hdet_real, _⟩ := hMreal m hm_real
  have hscale_real' : 512 * (arch.depth m : ℝ) * (m : ℝ) * ((1 : ℕ) : ℝ) ^ 4 *
      ((3 : ℕ) : ℝ) ^ 4 * ((3 : ℕ) : ℝ) ^ 2 *
      max (Real.log (2 * ((2 * 2 : ℕ) : ℝ) ^ 2 / (1 / 2 : ℝ))) 0 ≤
      ((1 / 200 : ℝ) / (2 * ((2 * 2 : ℕ) : ℝ))) ^ 2 * (arch.kernelNorm m) ^ 2 *
        (arch.outputNorm m) ^ 4 := by
    simpa only [arch, Nat.cast_one, Nat.cast_ofNat] using hscale_real
  have hreal_prob := lemma_realizable
    (isValidQNNArchitecture_cyclicNNArchitecture hd4) hm_pos hT2 hK2
    (hasCircuitLightConeBounds_cyclicNNArchitecture hd4) hk h measurable_fst hlaw hdelta_pos
    hscale_real' fun i j ↦ hdet_real (contexts i.1 i.2) (contexts j.1 j.2)
  have hreg_prob : 1 - (1 / 2 : ℝ) ≤ P.real {ω |
      cumulativeRegret h contexts optArm actions ω ≤
        3 * Real.sqrt (2 : ℝ) *
          Real.sqrt (quantumEffectiveDim cyclicNNLimitingQNTK contexts 1 *
            Real.log (1 + ((2 * 2 : ℕ) : ℝ) / 1) + 1) *
          (1 * Real.sqrt (quantumEffectiveDim cyclicNNLimitingQNTK contexts 1 *
              Real.log (1 + ((2 * 2 : ℕ) : ℝ) / 1) + 1 + 2 * Real.log (1 / (1 / 2 : ℝ))) +
            Real.sqrt 1 * 40)} := by
    simpa only [Nat.cast_ofNat] using hMreg m hm_reg hmodel hlaw hpolicy optArm
  have hexp_reg : expectedCumulativeRegret P h contexts optArm actions ≤
      3 * Real.sqrt (2 : ℝ) *
        Real.sqrt (quantumEffectiveDim cyclicNNLimitingQNTK contexts 1 *
          Real.log (1 + ((2 * 2 : ℕ) : ℝ) / 1) + 1) *
        (1 * Real.sqrt (quantumEffectiveDim cyclicNNLimitingQNTK contexts 1 *
            Real.log (1 + ((2 * 2 : ℕ) : ℝ) / 1) + 1 + 2 * Real.log (2 : ℝ)) +
          Real.sqrt 1 * 40) + 1 := by
    have hpolicy' : IsQNTKUCBPolicy ℱ (cyclicNNArchitecture hd4) m contexts actions Prod.fst
        rewards 1 1 (Real.exp (-1 / 16) * (1 / ((2 : ℕ) : ℝ))) 40 := by
      simpa only [Nat.cast_ofNat] using hpolicy
    simpa only [Nat.cast_ofNat] using hMcor m hm_cor hmodel hlaw hpolicy'
  exact ⟨ℱ, P, hP_prob, actions, noise, rewards, hfilt_strict.1, hnoise_not_meas,
    hmodel, hlaw, hpolicy, hb1_ne_zero, hact1_ne, hreal_prob, hreg_prob, hexp_reg⟩

end Witness

end Papers.arxiv_2601_02870

end
