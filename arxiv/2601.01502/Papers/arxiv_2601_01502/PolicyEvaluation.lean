module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milind Nakul, Tianjiao Li, Ashwin
   Pananjady, "Multiscale replay: A robust algorithm for stochastic variational inequalities
   with a Markovian buffer", arXiv:2601.01502, https://arxiv.org/abs/2601.01502. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01502.EmulationIID
public import Papers.arxiv_2601_01502.MainConvergence
public import Papers.arxiv_2601_01502.PolicyEvaluationOperator
public import Papers.arxiv_2601_01502.ProbTools

import Mathlib.Probability.Kernel.CondDistrib

/-!
# Policy Evaluation in Reinforcement Learning: MER Convergence and i.i.d. Emulation

This module formalizes total-variation mixing bias decay, the finite-time Multiscale Experience
Replay (MER) convergence guarantee (`corollary_RL_1`), unconstrained temporal-difference iterate
boundedness (`lemma_theta_bound`), sample-argument Lipschitz continuity (`lemma_RL_lipschitz2`),
the counterexample to the unguarded sample-Lipschitz constants
(`erratum_rl_lipschitz2_counterexample`), and the i.i.d. emulation theorems (`thm_RL_emulate_iid`,
`corollary_RL_2`) for policy evaluation in reinforcement learning from Nakul, Li, and Pananjady,
*"Multiscale replay: A robust algorithm for stochastic variational inequalities with a Markovian
buffer"* (`arXiv:2601.01502`), building on `Papers.arxiv_2601_01502.PolicyEvaluationOperator`.

## Main declarations

- **TV mixing and MER finite-time guarantee**: `HasRLSampleTVMixing`, `hasRLSampleTVMixing_def`,
  `rl_hasOptimalBiasDecay_of_tvMixing`, `rl_hasDiffBiasDecay_of_tvMixing`, `corollary_RL_1`.
- **Unconstrained TD iterate bound**: `rlThetaBound`, `rlThetaBound_def`, `rlThetaBound_nonneg`,
  `lemma_theta_bound`.
- **Sample-argument Lipschitz continuity and counterexample**: `rlSampleLipschitzConst`,
  `rlSampleLipschitzConst_def`, `rlSampleLipschitzConst_nonneg`, `lemma_RL_lipschitz2`,
  `erratum_rl_lipschitz2_counterexample`.
- **i.i.d. emulation for RL policy evaluation**: `thm_RL_emulate_iid`, `corollary_RL_2`.

## Source correspondence

- `\label{corollary:RL_1}`, `\label{sec:pf_corollary_RL_1}`: `HasRLSampleTVMixing`,
  `rl_hasOptimalBiasDecay_of_tvMixing`, `rl_hasDiffBiasDecay_of_tvMixing`, `corollary_RL_1`.
- `\label{corollary:RL_2}`,
  `\label{sec:pf_lemma_RL_lipschitz2}`: `rlThetaBound`, `lemma_theta_bound`,
  `rlSampleLipschitzConst`, `lemma_RL_lipschitz2`, `thm_RL_emulate_iid`, `corollary_RL_2`.

## Formalization Notes

- **Stationary weighting of the feature Gram matrix (`arXiv:2601.01502`)**: `corollary_RL_1` is
  stated on the stationary-weighted feature Gram
  matrix `Q_π = rlWeightedGram π ψ` (with counterexample `erratum_rl_cov_matrix_counterexample` in
  `PolicyEvaluationOperator.lean`) and incorporates the repaired deterministic-rate denominator
  `16 * (α_k + 1)` and stochastic-error ceiling factor `((Nat.ceil α_k : ℝ) + 1)` from Theorem 1.
- **Sample-argument Lipschitz constant in `\label{lemma:RL_lipschitz2}` and `\label{corollary:RL_2}`
  (`arXiv:2601.01502`)**: Equation `1437–1438` bounds the sample perturbation by
  `((2 + γ) D_ψ D_θ + Rbar) ‖ψ₁ - ψ₁'‖ + γ D_ψ D_θ ‖ψ₂ - ψ₂'‖ + D_ψ |r - r'|`, whose third
  coefficient `D_ψ` can exceed `(2 + γ) D_ψ D_θ + Rbar` when `‖θ₀‖` and `Rbar` are small relative
  to `D_ψ`. The sharp Euclidean constant is `√3 * max ((2 + γ) * D_ψ * D_θ + Rbar) D_ψ`
  (`lemma_RL_lipschitz2`), while `\label{corollary:RL_2}` also omits `√3`, `Δ_π`, and
  `(1 - T^(-3/2))⁻¹` (`erratum_rl_lipschitz2_counterexample`). Moreover, `lemma_theta_bound` is
  proved directly in the Euclidean norm under two-sided reward boundedness `|R(s, s')| ≤ Rbar`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Finset Matrix
open scoped InnerProductSpace MeasureTheory Topology ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2601_01502

local instance instCompleteSpaceRLSample_main (d : ℕ) (D_ψ Rbar : ℝ) :
    CompleteSpace (RLSample d D_ψ Rbar) :=
  completeSpace_rlSample d D_ψ Rbar

local instance instStandardBorelSpaceRLSample_main (d : ℕ) (D_ψ Rbar : ℝ) :
    StandardBorelSpace (RLSample d D_ψ Rbar) :=
  standardBorelSpace_rlSample d D_ψ Rbar

/-! ### TV Mixing Bias Decay and Finite-Time MER Guarantee (`corollary_RL_1`) -/

section TVMixingAndCorollary1

/-- Geometric total-variation mixing of a sample process `ξ : ℕ → Ω → Ξ` with respect to
filtration `ℱ` and stationary distribution `ν_stat`, formulated via the regular conditional
distribution `condDistrib` of `ξ t'` given `ℱ (t - 1)` and
`TV(μ, μ') = (1 / 2) * MeasureTheory.tvDist μ μ'`. -/
def HasRLSampleTVMixing {Ω Ξ : Type*} {m₀ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    (P_meas : Measure Ω) [IsProbabilityMeasure P_meas] (ℱ : Filtration ℕ m₀)
    (ξ : ℕ → Ω → Ξ) (ν_stat : Measure Ξ) (C_TV ρ_TV : ℝ) : Prop :=
  ∀ t t' : ℕ, 1 ≤ t → t ≤ t' →
    ∀ᵐ ω ∂P_meas,
      (1 / 2 : ℝ) * MeasureTheory.tvDist ν_stat
        (@ProbabilityTheory.condDistrib Ω Ω Ξ _ _ _ m₀ (ℱ (t - 1)) (ξ t') id P_meas _ ω) ≤
      C_TV * ρ_TV ^ (t' - t)

/-- Definitional expansion of `HasRLSampleTVMixing`. -/
theorem hasRLSampleTVMixing_def {Ω Ξ : Type*} {m₀ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    (P_meas : Measure Ω) [IsProbabilityMeasure P_meas] (ℱ : Filtration ℕ m₀)
    (ξ : ℕ → Ω → Ξ) (ν_stat : Measure Ξ) (C_TV ρ_TV : ℝ) :
    HasRLSampleTVMixing P_meas ℱ ξ ν_stat C_TV ρ_TV ↔
      ∀ t t' : ℕ, 1 ≤ t → t ≤ t' →
        ∀ᵐ ω ∂P_meas,
          (1 / 2 : ℝ) * MeasureTheory.tvDist ν_stat
            (@ProbabilityTheory.condDistrib Ω Ω Ξ _ _ _ m₀ (ℱ (t - 1)) (ξ t') id P_meas _ ω) ≤
          C_TV * ρ_TV ^ (t' - t) := by rfl

private lemma rl_condExp_ae_eq_integral_condDistrib {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (P_meas : Measure Ω) [IsProbabilityMeasure P_meas] (ℱ : Filtration ℕ m₀)
    {d : ℕ} {D_ψ Rbar : ℝ} (hDψ : 0 ≤ D_ψ) (hRbar : 0 ≤ Rbar)
    (ξ : ℕ → Ω → RLSample d D_ψ Rbar) (hξ_meas : ∀ n, Measurable (ξ n))
    {t t' : ℕ} {g : RLSample d D_ψ Rbar → EuclideanSpace ℝ (Fin d)}
    (hg_sm : StronglyMeasurable g) {K : ℝ} (hg_bd : ∀ z, ‖g z‖ ≤ K) :
    let : Nonempty (RLSample d D_ψ Rbar) :=
      ⟨mkRLSample 0 0 0 (by simp [hDψ]) (by simp [hDψ]) (by simp [hRbar])⟩
    P_meas[fun ω ↦ g (ξ t' ω) | ℱ (t - 1)] =ᵐ[P_meas]
      fun ω ↦ ∫ z, g z ∂(@ProbabilityTheory.condDistrib Ω Ω (RLSample d D_ψ Rbar)
        _ _ _ m₀ (ℱ (t - 1)) (ξ t') id P_meas _ ω) := by
  let : Nonempty (RLSample d D_ψ Rbar) :=
    ⟨mkRLSample 0 0 0 (by simp [hDψ]) (by simp [hDψ]) (by simp [hRbar])⟩
  have hint : Integrable (fun ω ↦ g (ξ t' ω)) P_meas :=
    Integrable.of_bound (hg_sm.comp_measurable (hξ_meas t')).aestronglyMeasurable K
      (.of_forall fun ω ↦ hg_bd (ξ t' ω))
  have hid : @Measurable Ω Ω m₀ (ℱ (t - 1)) id := measurable_id'' (ℱ.le (t - 1))
  simpa only [MeasurableSpace.comap_id, id_eq] using
    @ProbabilityTheory.condExp_ae_eq_integral_condDistrib Ω Ω (RLSample d D_ψ Rbar)
      (EuclideanSpace ℝ (Fin d)) _ _ _ _ m₀ P_meas _ id (ξ t') (ℱ (t - 1)) _ _ hid
      (hξ_meas t').aemeasurable g hg_sm hint

/-- TV mixing implies `HasOptimalBiasDecay` for policy evaluation with constant
`CM = 2 * ((1 + γ) * D_ψ ^ 2 * D + D_ψ * Rbar) * C_TV`. -/
theorem rl_hasOptimalBiasDecay_of_tvMixing {Ω S : Type*} {m₀ : MeasurableSpace Ω}
    [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P_meas : Measure Ω) [IsProbabilityMeasure P_meas] (ℱ : Filtration ℕ m₀)
    {d : ℕ} {D_ψ Rbar γ D C_TV ρ_TV : ℝ}
    (hγ0 : 0 ≤ γ) (hDψ : 0 ≤ D_ψ) (hRbar : 0 ≤ Rbar)
    {π : S → ℝ} {P : Matrix S S ℝ} (hπ_nn : ∀ s, 0 ≤ π s) (hπ_sum : ∑ s, π s = 1)
    (hP_nn : ∀ s s', 0 ≤ P s s') (hP_sum : ∀ s, ∑ s', P s s' = 1)
    (R : S → S → ℝ) (ψ : S → EuclideanSpace ℝ (Fin d))
    (hψ : ∀ s, ‖ψ s‖ ≤ D_ψ) (hR : ∀ s s', |R s s'| ≤ Rbar)
    (ξ : ℕ → Ω → RLSample d D_ψ Rbar) (hξ_meas : ∀ n, Measurable (ξ n))
    (hTV :
      let : Nonempty (RLSample d D_ψ Rbar) :=
        ⟨mkRLSample 0 0 0 (by simp [hDψ]) (by simp [hDψ]) (by simp [hRbar])⟩
      HasRLSampleTVMixing P_meas ℱ ξ (rlStationarySampleMeasure π P R ψ hψ hR) C_TV ρ_TV)
    {θBar : EuclideanSpace ℝ (Fin d)} (hθBar : ‖θBar‖ ≤ D) :
    HasOptimalBiasDecay P_meas ℱ (rlOperator π P R γ ψ) (rlStochOperator γ) ξ θBar
      (2 * ((1 + γ) * D_ψ ^ 2 * D + D_ψ * Rbar) * C_TV) ρ_TV := by
  let : Nonempty (RLSample d D_ψ Rbar) :=
    ⟨mkRLSample 0 0 0 (by simp [hDψ]) (by simp [hDψ]) (by simp [hRbar])⟩
  have : IsProbabilityMeasure (rlStationarySampleMeasure π P R ψ hψ hR) :=
    isProbabilityMeasure_rlStationarySampleMeasure hπ_nn hπ_sum hP_nn hP_sum R ψ hψ hR
  rw [hasOptimalBiasDecay_iff]; intro t t' ht htt'
  set g : RLSample d D_ψ Rbar → EuclideanSpace ℝ (Fin d) := rlStochOperator γ θBar
  have hg_sm : StronglyMeasurable g :=
    ((continuous_uncurry_rlStochOperator γ).comp
      (continuous_const.prodMk continuous_id)).stronglyMeasurable
  set K : ℝ := (1 + γ) * D_ψ ^ 2 * D + D_ψ * Rbar
  have hK_nn : 0 ≤ K := by
    have hD_nn : 0 ≤ D := (norm_nonneg θBar).trans hθBar
    dsimp [K]; positivity
  have hg_bd : ∀ z, ‖g z‖ ≤ K := fun z ↦ by
    have h1 := norm_rlStochOperator_le hγ0 hDψ hRbar θBar z
    have h2 : (1 + γ) * D_ψ ^ 2 * ‖θBar‖ ≤ (1 + γ) * D_ψ ^ 2 * D :=
      mul_le_mul_of_nonneg_left hθBar (by positivity)
    linarith
  have hstat_eq : rlOperator π P R γ ψ θBar =
      ∫ z, g z ∂(rlStationarySampleMeasure π P R ψ hψ hR) :=
    (integral_rlStochOperator_stationary hπ_nn hP_nn hP_sum R γ ψ hψ hR θBar).symm
  filter_upwards [rl_condExp_ae_eq_integral_condDistrib P_meas ℱ hDψ hRbar ξ hξ_meas hg_sm hg_bd,
    hTV t t' ht htt'] with ω hce htv
  rw [hce, hstat_eq]
  have htv_bound := norm_integral_sub_integral_le_mul_tvDist
    (rlStationarySampleMeasure π P R ψ hψ hR)
    (@ProbabilityTheory.condDistrib Ω Ω (RLSample d D_ψ Rbar)
      _ _ _ m₀ (ℱ (t - 1)) (ξ t') id P_meas _ ω) hg_sm hg_bd
  have htv2 : MeasureTheory.tvDist (rlStationarySampleMeasure π P R ψ hψ hR)
      (@ProbabilityTheory.condDistrib Ω Ω (RLSample d D_ψ Rbar)
        _ _ _ m₀ (ℱ (t - 1)) (ξ t') id P_meas _ ω) ≤ 2 * (C_TV * ρ_TV ^ (t' - t)) := by linarith
  calc ‖∫ z, g z ∂(rlStationarySampleMeasure π P R ψ hψ hR) -
          ∫ z, g z ∂(@ProbabilityTheory.condDistrib Ω Ω (RLSample d D_ψ Rbar)
            _ _ _ m₀ (ℱ (t - 1)) (ξ t') id P_meas _ ω)‖
      ≤ K * MeasureTheory.tvDist (rlStationarySampleMeasure π P R ψ hψ hR)
          (@ProbabilityTheory.condDistrib Ω Ω (RLSample d D_ψ Rbar)
            _ _ _ m₀ (ℱ (t - 1)) (ξ t') id P_meas _ ω) := htv_bound
    _ ≤ K * (2 * (C_TV * ρ_TV ^ (t' - t))) := mul_le_mul_of_nonneg_left htv2 hK_nn
    _ = 2 * K * C_TV * ρ_TV ^ (t' - t) := by ring

/-- TV mixing implies `HasDiffBiasDecay` for policy evaluation with constant
`CB = 2 * (1 + γ) * D_ψ ^ 2 * C_TV`. -/
theorem rl_hasDiffBiasDecay_of_tvMixing {Ω S : Type*} {m₀ : MeasurableSpace Ω}
    [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P_meas : Measure Ω) [IsProbabilityMeasure P_meas] (ℱ : Filtration ℕ m₀)
    {d : ℕ} {D_ψ Rbar γ C_TV ρ_TV : ℝ}
    (hγ0 : 0 ≤ γ) (hDψ : 0 ≤ D_ψ) (hRbar : 0 ≤ Rbar)
    {π : S → ℝ} {P : Matrix S S ℝ} (hπ_nn : ∀ s, 0 ≤ π s) (hπ_sum : ∑ s, π s = 1)
    (hP_nn : ∀ s s', 0 ≤ P s s') (hP_sum : ∀ s, ∑ s', P s s' = 1)
    (R : S → S → ℝ) (ψ : S → EuclideanSpace ℝ (Fin d))
    (hψ : ∀ s, ‖ψ s‖ ≤ D_ψ) (hR : ∀ s s', |R s s'| ≤ Rbar)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (ξ : ℕ → Ω → RLSample d D_ψ Rbar) (hξ_meas : ∀ n, Measurable (ξ n))
    (hTV :
      let : Nonempty (RLSample d D_ψ Rbar) :=
        ⟨mkRLSample 0 0 0 (by simp [hDψ]) (by simp [hDψ]) (by simp [hRbar])⟩
      HasRLSampleTVMixing P_meas ℱ ξ (rlStationarySampleMeasure π P R ψ hψ hR) C_TV ρ_TV) :
    HasDiffBiasDecay P_meas ℱ X (rlOperator π P R γ ψ) (rlStochOperator γ) ξ
      (2 * (1 + γ) * D_ψ ^ 2 * C_TV) ρ_TV := by
  let : Nonempty (RLSample d D_ψ Rbar) :=
    ⟨mkRLSample 0 0 0 (by simp [hDψ]) (by simp [hDψ]) (by simp [hRbar])⟩
  have : IsProbabilityMeasure (rlStationarySampleMeasure π P R ψ hψ hR) :=
    isProbabilityMeasure_rlStationarySampleMeasure hπ_nn hπ_sum hP_nn hP_sum R ψ hψ hR
  rw [hasDiffBiasDecay_iff]; intro θ₁ _ θ₂ _ t t' ht htt'
  set g₁ : RLSample d D_ψ Rbar → EuclideanSpace ℝ (Fin d) := rlStochOperator γ θ₁
  set g₂ : RLSample d D_ψ Rbar → EuclideanSpace ℝ (Fin d) := rlStochOperator γ θ₂
  set g : RLSample d D_ψ Rbar → EuclideanSpace ℝ (Fin d) := fun z ↦ g₁ z - g₂ z
  have hg₁_sm : StronglyMeasurable g₁ :=
    ((continuous_uncurry_rlStochOperator γ).comp
      (continuous_const.prodMk continuous_id)).stronglyMeasurable
  have hg₂_sm : StronglyMeasurable g₂ :=
    ((continuous_uncurry_rlStochOperator γ).comp
      (continuous_const.prodMk continuous_id)).stronglyMeasurable
  have hg_sm : StronglyMeasurable g := hg₁_sm.sub hg₂_sm
  set K : ℝ := (1 + γ) * D_ψ ^ 2 * ‖θ₁ - θ₂‖
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have hg_bd : ∀ z, ‖g z‖ ≤ K := fun z ↦
    rlStochOperator_lipschitz1 hγ0 hDψ θ₁ θ₂ z
  have hg₁_int : Integrable (fun ω ↦ g₁ (ξ t' ω)) P_meas :=
    Integrable.of_bound (hg₁_sm.comp_measurable (hξ_meas t')).aestronglyMeasurable
      ((1 + γ) * D_ψ ^ 2 * ‖θ₁‖ + D_ψ * Rbar)
      (.of_forall fun ω ↦ norm_rlStochOperator_le hγ0 hDψ hRbar θ₁ (ξ t' ω))
  have hg₂_int : Integrable (fun ω ↦ g₂ (ξ t' ω)) P_meas :=
    Integrable.of_bound (hg₂_sm.comp_measurable (hξ_meas t')).aestronglyMeasurable
      ((1 + γ) * D_ψ ^ 2 * ‖θ₂‖ + D_ψ * Rbar)
      (.of_forall fun ω ↦ norm_rlStochOperator_le hγ0 hDψ hRbar θ₂ (ξ t' ω))
  have hstat_sub : rlOperator π P R γ ψ θ₁ - rlOperator π P R γ ψ θ₂ =
      ∫ z, g z ∂(rlStationarySampleMeasure π P R ψ hψ hR) := by
    rw [← integral_rlStochOperator_stationary hπ_nn hP_nn hP_sum R γ ψ hψ hR θ₁,
      ← integral_rlStochOperator_stationary hπ_nn hP_nn hP_sum R γ ψ hψ hR θ₂]
    exact (integral_sub
      (Integrable.of_bound hg₁_sm.aestronglyMeasurable ((1 + γ) * D_ψ ^ 2 * ‖θ₁‖ + D_ψ * Rbar)
        (.of_forall fun z ↦ norm_rlStochOperator_le hγ0 hDψ hRbar θ₁ z))
      (Integrable.of_bound hg₂_sm.aestronglyMeasurable ((1 + γ) * D_ψ ^ 2 * ‖θ₂‖ + D_ψ * Rbar)
        (.of_forall fun z ↦ norm_rlStochOperator_le hγ0 hDψ hRbar θ₂ z))).symm
  filter_upwards [condExp_sub hg₁_int hg₂_int (ℱ (t - 1)),
    rl_condExp_ae_eq_integral_condDistrib P_meas ℱ hDψ hRbar ξ hξ_meas hg_sm hg_bd,
    hTV t t' ht htt'] with ω hcs hcg htv
  have hrew : rlOperator π P R γ ψ θ₁ - (P_meas[fun ω' ↦ g₁ (ξ t' ω') | ℱ (t - 1)]) ω -
      rlOperator π P R γ ψ θ₂ + (P_meas[fun ω' ↦ g₂ (ξ t' ω') | ℱ (t - 1)]) ω =
      (rlOperator π P R γ ψ θ₁ - rlOperator π P R γ ψ θ₂) -
      ((P_meas[fun ω' ↦ g₁ (ξ t' ω') | ℱ (t - 1)]) ω -
        (P_meas[fun ω' ↦ g₂ (ξ t' ω') | ℱ (t - 1)]) ω) := by
    abel
  have hcs' : (P_meas[fun ω' ↦ g₁ (ξ t' ω') | ℱ (t - 1)]) ω -
      (P_meas[fun ω' ↦ g₂ (ξ t' ω') | ℱ (t - 1)]) ω =
      (P_meas[fun ω' ↦ g (ξ t' ω') | ℱ (t - 1)]) ω := hcs.symm
  rw [hrew, hcs', hcg, hstat_sub]
  have htv_bound := norm_integral_sub_integral_le_mul_tvDist
    (rlStationarySampleMeasure π P R ψ hψ hR)
    (@ProbabilityTheory.condDistrib Ω Ω (RLSample d D_ψ Rbar)
      _ _ _ m₀ (ℱ (t - 1)) (ξ t') id P_meas _ ω) hg_sm hg_bd
  have htv2 : MeasureTheory.tvDist (rlStationarySampleMeasure π P R ψ hψ hR)
      (@ProbabilityTheory.condDistrib Ω Ω (RLSample d D_ψ Rbar)
        _ _ _ m₀ (ℱ (t - 1)) (ξ t') id P_meas _ ω) ≤ 2 * (C_TV * ρ_TV ^ (t' - t)) := by linarith
  calc ‖∫ z, g z ∂(rlStationarySampleMeasure π P R ψ hψ hR) -
          ∫ z, g z ∂(@ProbabilityTheory.condDistrib Ω Ω (RLSample d D_ψ Rbar)
            _ _ _ m₀ (ℱ (t - 1)) (ξ t') id P_meas _ ω)‖
      ≤ K * MeasureTheory.tvDist (rlStationarySampleMeasure π P R ψ hψ hR)
          (@ProbabilityTheory.condDistrib Ω Ω (RLSample d D_ψ Rbar)
            _ _ _ m₀ (ℱ (t - 1)) (ξ t') id P_meas _ ω) := htv_bound
    _ ≤ K * (2 * (C_TV * ρ_TV ^ (t' - t))) := mul_le_mul_of_nonneg_left htv2 hK_nn
    _ = 2 * (1 + γ) * D_ψ ^ 2 * C_TV * ρ_TV ^ (t' - t) * ‖θ₁ - θ₂‖ := by dsimp [K]; ring

/-- Finite-time expected squared error bound for Multiscale Experience Replay (MER) applied to
policy evaluation in reinforcement learning, stated on the stationary-weighted feature Gram matrix
`Q_π = rlWeightedGram π ψ` with deterministic-rate denominator `16 * (α_k + 1)` and
stochastic-error ceiling factor `((Nat.ceil α_k : ℝ) + 1)`. -/
theorem corollary_RL_1 {Ω S : Type*} {m₀ : MeasurableSpace Ω}
    [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P_meas : Measure Ω) [IsProbabilityMeasure P_meas] (ℱ : Filtration ℕ m₀)
    {d : ℕ} [Nonempty (Fin d)] {D_ψ Rbar γ D C_TV ρ_TV : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hDψ : 0 ≤ D_ψ) (hRbar : 0 ≤ Rbar)
    (hCTV : 0 ≤ C_TV) (hρ0 : 0 < ρ_TV) (hρ1 : ρ_TV < 1)
    {π : S → ℝ} {P : Matrix S S ℝ} (hπ_nn : ∀ s, 0 ≤ π s) (hπ_sum : ∑ s, π s = 1)
    (hπ_stat : Matrix.vecMul π P = π)
    (hP_nn : ∀ s s', 0 ≤ P s s') (hP_sum : ∀ s, ∑ s', P s s' = 1)
    (R : S → S → ℝ) (ψ : S → EuclideanSpace ℝ (Fin d))
    (hψ : ∀ s, ‖ψ s‖ ≤ D_ψ) (hR : ∀ s s', |R s s'| ≤ Rbar)
    (hQπ : (rlWeightedGram π ψ).PosDef)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (θBar : EuclideanSpace ℝ (Fin d)) (hθBar_sol : IsVISolution X (rlOperator π P R γ ψ) θBar)
    (ξ : ℕ → Ω → RLSample d D_ψ Rbar) (hξ_adapt : ∀ n, Measurable[ℱ n] (ξ n))
    (hTV :
      let : Nonempty (RLSample d D_ψ Rbar) :=
        ⟨mkRLSample 0 0 0 (by simp [hDψ]) (by simp [hDψ]) (by simp [hRbar])⟩
      HasRLSampleTVMixing P_meas ℱ ξ (rlStationarySampleMeasure π P R ψ hψ hR) C_TV ρ_TV)
    {B k : ℕ} (hk : 1 ≤ k) (hBk : 2 ^ k ≤ B) (hdvd : 2 ^ k ∣ B)
    (θInit : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hbound : HasBoundedDomainAndInit X θBar (θInit k) D)
    (hθInit_meas : StronglyMeasurable[ℱ 0] (θInit k))
    (hC_mu :
      let μ := (1 - γ) * (rlWeightedGram_isHermitian π ψ).minEigenvalue
      let CM := 2 * ((1 + γ) * D_ψ ^ 2 * D + D_ψ * Rbar) * C_TV
      let CB := 2 * (1 + γ) * D_ψ ^ 2 * C_TV
      combinedMixingConst CM CB = 0 ∨ μ ≤ 18 * combinedMixingConst CM CB)
    (hQ₀ :
      let μ := (1 - γ) * (rlWeightedGram_isHermitian π ψ).minEigenvalue
      let CM := 2 * ((1 + γ) * D_ψ ^ 2 * D + D_ψ * Rbar) * C_TV
      let CB := 2 * (1 + γ) * D_ψ ^ 2 * C_TV
      let M := detPrefactor (combinedMixingConst CM CB) CM μ
      let σ := rlNoiseSigma γ D_ψ Rbar D
      1 ≤ μ ^ 2 * M * max 1 (D ^ 2) /
        (3 * (6 * σ ^ 2 + 4 * ‖rlOperator π P R γ ψ θBar‖ ^ 2)))
    (hB_thresh :
      let μ := (1 - γ) * (rlWeightedGram_isHermitian π ψ).minEigenvalue
      let Lbar := (1 + γ) * ((rlWeightedGram_isHermitian π ψ).maxEigenvalue + D_ψ ^ 2)
      let CM := 2 * ((1 + γ) * D_ψ ^ 2 * D + D_ψ * Rbar) * C_TV
      let CB := 2 * (1 + γ) * D_ψ ^ 2 * C_TV
      let M := detPrefactor (combinedMixingConst CM CB) CM μ
      let σ := rlNoiseSigma γ D_ψ Rbar D
      let ζ := rlNoiseZeta γ D_ψ
      let p1 := logExponent μ M D σ ‖rlOperator π P R γ ψ θBar‖ 1
      let A := 32 * p1 * effectiveMixingTime (combinedMixingConst CM CB) μ ρ_TV *
        (ζ ^ 2 + 16 * Lbar ^ 2) / (3 * μ ^ 2)
      A * Real.log A ≤ (B : ℝ)) :
    let hQπ_herm := rlWeightedGram_isHermitian π ψ
    let μ := (1 - γ) * hQπ_herm.minEigenvalue
    let Lbar := (1 + γ) * (hQπ_herm.maxEigenvalue + D_ψ ^ 2)
    let CM := 2 * ((1 + γ) * D_ψ ^ 2 * D + D_ψ * Rbar) * C_TV
    let CB := 2 * (1 + γ) * D_ψ ^ 2 * C_TV
    let C := combinedMixingConst CM CB
    let T_k := epochSteps k
    let τk := replayGap B k
    let τM := effectiveMixingTime C μ ρ_TV
    let αk := alphaParam τM (τk : ℝ)
    let M := detPrefactor C CM μ
    let σ := rlNoiseSigma γ D_ψ Rbar D
    let ζ := rlNoiseZeta γ D_ψ
    let pk := logExponent μ M D σ ‖rlOperator π P R γ ψ θBar‖ k
    let η : ℕ → ℝ := fun j ↦
      merStepSize μ ζ Lbar
        (logExponent μ M D σ ‖rlOperator π P R γ ψ θBar‖ j) (epochSteps j : ℝ)
    ∫ ω, ‖merIterate X (rlStochOperator γ) B η (fun j ↦ θInit j ω) (fun n ↦ ξ n ω)
        k (T_k + 1) - θBar‖ ^ 2 ∂P_meas ≤
      M * (1 + 3 * μ ^ 2 / (16 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2))) ^ (-(T_k : ℝ)) *
          (D ^ 2 + 1) +
        20 * (CM * ρ_TV ^ (τM + (τk : ℝ) - 1) / μ) * (1 + 3 / (128 * (αk + 1))) +
        (3 * (2 + pk * Real.log (T_k : ℝ)) / (μ ^ 2 * (T_k : ℝ))) * ((Nat.ceil αk : ℝ) + 1) *
          (6 * σ ^ 2 + 25 * CM ^ 2 * ρ_TV ^ (2 * (τk - 1)) +
            4 * ‖rlOperator π P R γ ψ θBar‖ ^ 2) := by
  intro hQπ_herm μ Lbar CM CB C T_k τk τM αk M σ ζ pk η
  let : Nonempty (RLSample d D_ψ Rbar) :=
    ⟨mkRLSample 0 0 0 (by simp [hDψ]) (by simp [hDψ]) (by simp [hRbar])⟩
  have hξ_meas : ∀ n, Measurable (ξ n) := fun n ↦ (hξ_adapt n).mono (ℱ.le n) le_rfl
  have hθBar_norm : ‖θBar‖ ≤ D := by
    have h1 := hbound.2.1; have hD_nn : 0 ≤ D := by linarith [norm_nonneg θBar]
    linarith
  have hL_nn : 0 ≤ (1 + γ) * hQπ_herm.maxEigenvalue := by
    have hmin_nn : 0 ≤ hQπ_herm.minEigenvalue := by
      have hc : hQπ_herm.minEigenvalue = hQπ.isHermitian.minEigenvalue := rfl
      rw [hc]; exact hQπ.minEigenvalue_pos.le
    have hmax_nn : 0 ≤ hQπ_herm.maxEigenvalue :=
      hmin_nn.trans hQπ_herm.minEigenvalue_le_maxEigenvalue
    positivity
  have hLbar_eq : combinedLipschitz ((1 + γ) * hQπ_herm.maxEigenvalue) ((1 + γ) * D_ψ ^ 2) =
      Lbar := by
    rw [combinedLipschitz_def]; dsimp [Lbar]; ring
  have hμ_pos : 0 < μ := by
    have hmin_eq : hQπ_herm.minEigenvalue = hQπ.isHermitian.minEigenvalue := rfl
    dsimp [μ]; rw [hmin_eq]; exact mul_pos (sub_pos.mpr hγ1) hQπ.minEigenvalue_pos
  have hμL : μ ≤ combinedLipschitz ((1 + γ) * hQπ_herm.maxEigenvalue) ((1 + γ) * D_ψ ^ 2) := by
    rw [hLbar_eq]
    have hmin_le := hQπ_herm.minEigenvalue_le_maxEigenvalue
    have hmin_nn : 0 ≤ hQπ_herm.minEigenvalue := by
      have hmin_eq : hQπ_herm.minEigenvalue = hQπ.isHermitian.minEigenvalue := rfl
      rw [hmin_eq]; exact hQπ.minEigenvalue_pos.le
    dsimp [μ, Lbar]; nlinarith [sq_nonneg D_ψ]
  have hCM_nn : 0 ≤ CM := by
    have hD_nn : 0 ≤ D := (norm_nonneg θBar).trans hθBar_norm
    dsimp [CM]; positivity
  have hIntStarSq : ∀ n, Integrable (fun ω ↦ ‖rlStochOperator γ θBar (ξ n ω)‖ ^ 2) P_meas :=
    fun n ↦ Integrable.of_bound
      (((measurable_uncurry_rlStochOperator γ).comp
        (measurable_const.prodMk (hξ_meas n))).norm.pow_const 2).aestronglyMeasurable
      (2 * (1 + γ) ^ 2 * D_ψ ^ 4 * ‖θBar‖ ^ 2 + 2 * D_ψ ^ 2 * Rbar ^ 2)
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact norm_sq_rlStochOperator_le hγ0 hDψ hRbar θBar (ξ n ω))
  have hmain := thm_main_error P_meas ℱ hX_closed hX_conv hL_nn (by positivity)
    (rlOperator_lipschitz hP_nn hP_sum hπ_nn hπ_stat R hγ0 ψ X) θBar hθBar_sol.1
    (strongMonotoneOn_imp_genStronglyMonotone hθBar_sol
      (rlOperator_stronglyMonotone hP_nn hP_sum hπ_nn hπ_stat R hγ0 hγ1.le ψ X))
    hμ_pos hμL (measurable_uncurry_rlStochOperator γ)
    (rlStochOperator_lipschitz1 hγ0 hDψ) ξ hξ_adapt
    (rl_hasStateDependentNoise P_meas ℱ hγ0 hDψ hRbar X ξ hξ_meas hθBar_norm)
    (rl_hasOptimalBiasDecay_of_tvMixing P_meas ℱ hγ0 hDψ hRbar hπ_nn hπ_sum hP_nn hP_sum
      R ψ hψ hR ξ hξ_meas hTV hθBar_norm)
    hCM_nn hρ0 hρ1
    (rl_hasDiffBiasDecay_of_tvMixing P_meas ℱ hγ0 hDψ hRbar hπ_nn hπ_sum hP_nn hP_sum
      R ψ hψ hR X ξ hξ_meas hTV)
    (by positivity) hρ0 hρ1 hIntStarSq hk hBk hdvd θInit hbound hθInit_meas
    hC_mu hQ₀ (by simpa only [max_self, hLbar_eq] using hB_thresh)
  simpa only [max_self, hLbar_eq] using hmain

end TVMixingAndCorollary1

/-! ### Unconstrained TD Iterate Bound, Sample Lipschitzness, and Emulation -/

section EmulationAndCorollary2

/-- Iterate-norm bound `D_θ = (1 + √d) * (‖θ₀‖ + Rbar / ((1 + γ) * D_ψ))` for unconstrained
temporal-difference iterates. -/
def rlThetaBound {d : ℕ} (θ₀ : EuclideanSpace ℝ (Fin d)) (γ D_ψ Rbar : ℝ) : ℝ :=
  (1 + Real.sqrt d) * (‖θ₀‖ + Rbar / ((1 + γ) * D_ψ))

/-- Definitional expansion of `rlThetaBound`. -/
theorem rlThetaBound_def {d : ℕ} (θ₀ : EuclideanSpace ℝ (Fin d)) (γ D_ψ Rbar : ℝ) :
    rlThetaBound θ₀ γ D_ψ Rbar = (1 + Real.sqrt d) * (‖θ₀‖ + Rbar / ((1 + γ) * D_ψ)) := by rfl

/-- Nonnegativity of `rlThetaBound`. -/
theorem rlThetaBound_nonneg {d : ℕ} (θ₀ : EuclideanSpace ℝ (Fin d)) {γ D_ψ Rbar : ℝ}
    (hγ0 : 0 ≤ γ) (hDψ : 0 < D_ψ) (hRbar : 0 ≤ Rbar) :
    0 ≤ rlThetaBound θ₀ γ D_ψ Rbar := by
  rw [rlThetaBound_def]; positivity

private lemma rankOne_contraction_norm_le {d : ℕ} {η D_ψ : ℝ} (hη0 : 0 ≤ η)
    (hη_le : η * D_ψ ^ 2 ≤ 2) {ψ θ : EuclideanSpace ℝ (Fin d)} (hψ : ‖ψ‖ ≤ D_ψ) :
    ‖θ - η • (⟪ψ, θ⟫_ℝ • ψ)‖ ≤ ‖θ‖ := by
  have hsq_ψ := (sq_le_sq₀ (norm_nonneg ψ) ((norm_nonneg ψ).trans hψ)).mpr hψ
  have hcoeff : 0 ≤ η * (2 - η * ‖ψ‖ ^ 2) :=
    mul_nonneg hη0 (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hsq_ψ hη0).trans hη_le))
  have hsq : ‖θ - η • (⟪ψ, θ⟫_ℝ • ψ)‖ ^ 2 ≤ ‖θ‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_smul_right, real_inner_comm θ ψ,
      norm_smul, norm_smul, Real.norm_of_nonneg hη0, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
    nlinarith [sq_nonneg ⟪ψ, θ⟫_ℝ]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- For every step `t ≤ T` of unconstrained temporal-difference learning
`unconstrainedSA (rlStochOperator γ) η θ₀ samples t` on `RLSample d D_ψ Rbar` with
`0 ≤ γ ≤ 1`, `0 < D_ψ`, `0 ≤ Rbar`, `1 ≤ T`, `1 ≤ d`, and
`0 ≤ η ≤ 1 / (T * (1 + γ) * D_ψ ^ 2)`, the iterates satisfy the sharper Euclidean bound
`‖θ_t‖ ≤ 2 * (‖θ₀‖ + Rbar / ((1 + γ) * D_ψ)) ≤ rlThetaBound θ₀ γ D_ψ Rbar`. -/
theorem lemma_theta_bound {d T : ℕ} (hd : 1 ≤ d) (hT : 1 ≤ T)
    {γ D_ψ Rbar η : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hDψ : 0 < D_ψ) (hRbar : 0 ≤ Rbar)
    (hη0 : 0 ≤ η) (hη_le : η ≤ 1 / ((T : ℝ) * (1 + γ) * D_ψ ^ 2))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (samples : ℕ → RLSample d D_ψ Rbar) :
    ∀ t ≤ T,
      ‖unconstrainedSA (rlStochOperator γ) η θ₀ samples t‖ ≤
        2 * (‖θ₀‖ + Rbar / ((1 + γ) * D_ψ)) ∧
      ‖unconstrainedSA (rlStochOperator γ) η θ₀ samples t‖ ≤ rlThetaBound θ₀ γ D_ψ Rbar := by
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have h1γ_pos : 0 < 1 + γ := by linarith
  set r : ℝ := 1 + (1 / 2 : ℝ) / T
  have hr_ge : 1 ≤ r := le_add_of_nonneg_right (by positivity)
  have hη_Dψ2 : η * D_ψ ^ 2 ≤ 2 := by
    calc η * D_ψ ^ 2 ≤ (1 / ((T : ℝ) * (1 + γ) * D_ψ ^ 2)) * D_ψ ^ 2 :=
          mul_le_mul_of_nonneg_right hη_le (sq_nonneg D_ψ)
      _ = 1 / ((T : ℝ) * (1 + γ)) := by field_simp [hT_pos.ne', h1γ_pos.ne', hDψ.ne']
      _ ≤ 1 := by
          rw [div_le_one (by positivity)]; have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
          nlinarith
      _ ≤ 2 := by norm_num
  have hη_γDψ2 : η * γ * D_ψ ^ 2 ≤ (1 / 2 : ℝ) / T := by
    calc η * γ * D_ψ ^ 2 = η * (γ * D_ψ ^ 2) := by ring
      _ ≤ (1 / ((T : ℝ) * (1 + γ) * D_ψ ^ 2)) * (γ * D_ψ ^ 2) :=
          mul_le_mul_of_nonneg_right hη_le (by positivity)
      _ = (γ / (1 + γ)) / T := by field_simp [hT_pos.ne', h1γ_pos.ne', hDψ.ne']
      _ ≤ (1 / 2 : ℝ) / T := by
          refine div_le_div_of_nonneg_right ?_ hT_pos.le
          rw [div_le_div_iff₀ h1γ_pos (by norm_num)]; linarith
  have hstep : ∀ t, ‖unconstrainedSA (rlStochOperator γ) η θ₀ samples (t + 1)‖ ≤
      r * ‖unconstrainedSA (rlStochOperator γ) η θ₀ samples t‖ + η * D_ψ * Rbar := fun t ↦ by
    set θ := unconstrainedSA (rlStochOperator γ) η θ₀ samples t; set z := samples t
    set u₁ := θ - η • (⟪z.1.fst, θ⟫_ℝ • z.1.fst)
    set u₂ := η • ((γ * ⟪z.1.snd.fst, θ⟫_ℝ) • z.1.fst)
    set u₃ := η • (z.1.snd.snd • z.1.fst)
    rw [unconstrainedSA_succ, rlStochOperator_def,
      show θ - η • ((⟪z.1.fst, θ⟫_ℝ - z.1.snd.snd - γ * ⟪z.1.snd.fst, θ⟫_ℝ) • z.1.fst) =
        u₁ + u₂ + u₃ by dsimp only [u₁, u₂, u₃]; simp only [sub_smul, smul_sub]; abel]
    have h1 : ‖u₁‖ ≤ ‖θ‖ := rankOne_contraction_norm_le hη0 hη_Dψ2 z.2.1
    have h2 : ‖u₂‖ ≤ (η * γ * D_ψ ^ 2) * ‖θ‖ := by
      dsimp only [u₂]
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hη0, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg hγ0]
      have hcs : |⟪z.1.snd.fst, θ⟫_ℝ| ≤ D_ψ * ‖θ‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right z.2.2.1 (norm_nonneg θ))
      calc η * (γ * |⟪z.1.snd.fst, θ⟫_ℝ| * ‖z.1.fst‖)
          ≤ η * (γ * (D_ψ * ‖θ‖) * D_ψ) := mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul_of_nonneg_left hcs hγ0) z.2.1 (norm_nonneg _) (by positivity))
            hη0
        _ = (η * γ * D_ψ ^ 2) * ‖θ‖ := by ring
    have h3 : ‖u₃‖ ≤ η * D_ψ * Rbar := by
      dsimp only [u₃]
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hη0, Real.norm_eq_abs]
      calc η * (|z.1.snd.snd| * ‖z.1.fst‖) ≤ η * (Rbar * D_ψ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul z.2.2.2 z.2.1 (norm_nonneg _) hRbar) hη0
        _ = η * D_ψ * Rbar := by ring
    have htri : ‖u₁ + u₂ + u₃‖ ≤ ‖u₁‖ + ‖u₂‖ + ‖u₃‖ :=
      (norm_add_le (u₁ + u₂) u₃).trans (add_le_add (norm_add_le u₁ u₂) le_rfl)
    have h4 := mul_le_mul_of_nonneg_right hη_γDψ2 (norm_nonneg θ)
    have hr_mul : r * ‖θ‖ = ‖θ‖ + ((1 / 2 : ℝ) / T) * ‖θ‖ := by dsimp [r]; ring
    linarith
  have hind : ∀ t, ‖unconstrainedSA (rlStochOperator γ) η θ₀ samples t‖ ≤
      r ^ t * (‖θ₀‖ + (t : ℝ) * (η * D_ψ * Rbar)) := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 : 1 ≤ r ^ (t + 1) := one_le_pow₀ hr_ge
      have hb_nn : 0 ≤ η * D_ψ * Rbar := by positivity
      calc ‖unconstrainedSA (rlStochOperator γ) η θ₀ samples (t + 1)‖
          ≤ r * (r ^ t * (‖θ₀‖ + (t : ℝ) * (η * D_ψ * Rbar))) + η * D_ψ * Rbar :=
            (hstep t).trans (add_le_add (mul_le_mul_of_nonneg_left ih (by linarith)) le_rfl)
        _ = r ^ (t + 1) * (‖θ₀‖ + (t : ℝ) * (η * D_ψ * Rbar)) + 1 * (η * D_ψ * Rbar) := by
            rw [pow_succ']; ring
        _ ≤ r ^ (t + 1) * (‖θ₀‖ + (t : ℝ) * (η * D_ψ * Rbar)) + r ^ (t + 1) * (η * D_ψ * Rbar) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right h1 hb_nn)
        _ = r ^ (t + 1) * (‖θ₀‖ + ((t + 1 : ℕ) : ℝ) * (η * D_ψ * Rbar)) := by push_cast; ring
  have hrT_le : r ^ T ≤ 2 := by
    have h1 : r ^ T ≤ Real.exp (1 / 2 : ℝ) := one_add_div_pow_le_exp (by norm_num) hT
    have h2 : Real.exp (1 / 2 : ℝ) ≤ Real.exp (5 / 8 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
    linarith [exp_five_eighths_lt_two]
  intro t ht
  have ht_mul : (t : ℝ) * (η * D_ψ * Rbar) ≤ Rbar / ((1 + γ) * D_ψ) := by
    have ht_le : (t : ℝ) ≤ T := by exact_mod_cast ht
    calc (t : ℝ) * (η * D_ψ * Rbar) ≤ (T : ℝ) * (η * D_ψ * Rbar) :=
          mul_le_mul_of_nonneg_right ht_le (by positivity)
      _ ≤ (T : ℝ) * ((1 / ((T : ℝ) * (1 + γ) * D_ψ ^ 2)) * D_ψ * Rbar) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hη_le hDψ.le) hRbar)
            hT_pos.le
      _ = Rbar / ((1 + γ) * D_ψ) := by field_simp [hT_pos.ne', h1γ_pos.ne', hDψ.ne']
  have htwo : ‖unconstrainedSA (rlStochOperator γ) η θ₀ samples t‖ ≤
      2 * (‖θ₀‖ + Rbar / ((1 + γ) * D_ψ)) :=
    (hind t).trans (mul_le_mul ((pow_le_pow_right₀ hr_ge ht).trans hrT_le)
      (add_le_add le_rfl ht_mul) (by positivity) (by norm_num))
  refine ⟨htwo, htwo.trans ?_⟩
  rw [rlThetaBound_def]
  have hsqrt : (1 : ℝ) ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast hd)
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Sample-argument Lipschitz constant `√3 * max ((2 + γ) * D_ψ * D_θ + Rbar) D_ψ` for
`rlStochOperator γ` on `RLSample d D_ψ Rbar` over `‖θ‖ ≤ D_θ`. -/
def rlSampleLipschitzConst (γ D_ψ Rbar D_θ : ℝ) : ℝ :=
  Real.sqrt 3 * max ((2 + γ) * D_ψ * D_θ + Rbar) D_ψ

/-- Definitional expansion of `rlSampleLipschitzConst`. -/
theorem rlSampleLipschitzConst_def (γ D_ψ Rbar D_θ : ℝ) :
    rlSampleLipschitzConst γ D_ψ Rbar D_θ =
      Real.sqrt 3 * max ((2 + γ) * D_ψ * D_θ + Rbar) D_ψ := by rfl

/-- Nonnegativity of `rlSampleLipschitzConst`. -/
theorem rlSampleLipschitzConst_nonneg {γ D_ψ Rbar D_θ : ℝ} (hDψ : 0 ≤ D_ψ) :
    0 ≤ rlSampleLipschitzConst γ D_ψ Rbar D_θ := by
  rw [rlSampleLipschitzConst_def]
  exact mul_nonneg (Real.sqrt_nonneg _) (hDψ.trans (le_max_right _ _))

private lemma rankOne_sample_diff_le {d : ℕ} {D_ψ D_θ : ℝ} (hDψ : 0 ≤ D_ψ)
    {θ a a' b b' : EuclideanSpace ℝ (Fin d)} (hθ : ‖θ‖ ≤ D_θ)
    (hb : ‖b‖ ≤ D_ψ) (ha' : ‖a'‖ ≤ D_ψ) :
    ‖⟪a, θ⟫_ℝ • b - ⟪a', θ⟫_ℝ • b'‖ ≤ D_ψ * D_θ * ‖a - a'‖ + D_ψ * D_θ * ‖b - b'‖ := by
  have hDθ : 0 ≤ D_θ := (norm_nonneg θ).trans hθ
  have hs : ⟪a, θ⟫_ℝ • b - ⟪a', θ⟫_ℝ • b' = ⟪a - a', θ⟫_ℝ • b + ⟪a', θ⟫_ℝ • (b - b') := by
    rw [inner_sub_left, sub_smul, smul_sub]; abel
  have ha1 : ‖⟪a - a', θ⟫_ℝ • b‖ ≤ D_ψ * D_θ * ‖a - a'‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |⟪a - a', θ⟫_ℝ| * ‖b‖
        ≤ (‖a - a'‖ * D_θ) * D_ψ := mul_le_mul ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left hθ (norm_nonneg _))) hb (norm_nonneg _) (by positivity)
      _ = D_ψ * D_θ * ‖a - a'‖ := by ring
  have hb1 : ‖⟪a', θ⟫_ℝ • (b - b')‖ ≤ D_ψ * D_θ * ‖b - b'‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul ha' hθ (norm_nonneg θ) hDψ)) (norm_nonneg _)
  rw [hs]; exact (norm_add_le _ _).trans (add_le_add ha1 hb1)

/-- Sample-argument Lipschitz bound for policy evaluation: for `‖θ‖ ≤ D_θ` and bounded transition
samples `z₁, z₂ : RLSample d D_ψ Rbar`,
`‖rlStochOperator γ θ z₁ - rlStochOperator γ θ z₂‖ ≤
rlSampleLipschitzConst γ D_ψ Rbar D_θ * dist z₁ z₂`. -/
theorem lemma_RL_lipschitz2 {d : ℕ} {γ D_ψ Rbar D_θ : ℝ}
    (hγ0 : 0 ≤ γ) (hDψ : 0 ≤ D_ψ) (hRbar : 0 ≤ Rbar) (hDθ : 0 ≤ D_θ)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : ‖θ‖ ≤ D_θ) (z₁ z₂ : RLSample d D_ψ Rbar) :
    ‖rlStochOperator γ θ z₁ - rlStochOperator γ θ z₂‖ ≤
      rlSampleLipschitzConst γ D_ψ Rbar D_θ * dist z₁ z₂ := by
  set ψ₁ := z₁.1.fst; set ψ₂ := z₁.1.snd.fst; set r₁ := z₁.1.snd.snd
  set ψ₁' := z₂.1.fst; set ψ₂' := z₂.1.snd.fst; set r₂ := z₂.1.snd.snd
  have hsplit : rlStochOperator γ θ z₁ - rlStochOperator γ θ z₂ =
      (⟪ψ₁, θ⟫_ℝ • ψ₁ - ⟪ψ₁', θ⟫_ℝ • ψ₁') - (r₁ • ψ₁ - r₂ • ψ₁') -
        γ • (⟪ψ₂, θ⟫_ℝ • ψ₁ - ⟪ψ₂', θ⟫_ℝ • ψ₁') := by
    rw [rlStochOperator_def, rlStochOperator_def]; simp only [sub_smul, smul_sub, mul_smul]; abel
  have hE1 := rankOne_sample_diff_le hDψ hθ z₁.2.1 z₂.2.1 (a := ψ₁) (a' := ψ₁') (b := ψ₁)
    (b' := ψ₁')
  have hE3_base := rankOne_sample_diff_le hDψ hθ z₁.2.1 z₂.2.2.1 (a := ψ₂) (a' := ψ₂')
    (b := ψ₁) (b' := ψ₁')
  have hE3 : ‖γ • (⟪ψ₂, θ⟫_ℝ • ψ₁ - ⟪ψ₂', θ⟫_ℝ • ψ₁')‖ ≤
      γ * D_ψ * D_θ * ‖ψ₂ - ψ₂'‖ + γ * D_ψ * D_θ * ‖ψ₁ - ψ₁'‖ := by
    rw [norm_smul, Real.norm_of_nonneg hγ0]
    linarith [mul_le_mul_of_nonneg_left hE3_base hγ0]
  have hE2 : ‖r₁ • ψ₁ - r₂ • ψ₁'‖ ≤ Rbar * ‖ψ₁ - ψ₁'‖ + D_ψ * |r₁ - r₂| := by
    rw [show r₁ • ψ₁ - r₂ • ψ₁' = r₁ • (ψ₁ - ψ₁') + (r₁ - r₂) • ψ₁' by
      rw [smul_sub, sub_smul]; abel]
    have ha : ‖r₁ • (ψ₁ - ψ₁')‖ ≤ Rbar * ‖ψ₁ - ψ₁'‖ := by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right z₁.2.2.2 (norm_nonneg _)
    have hb : ‖(r₁ - r₂) • ψ₁'‖ ≤ D_ψ * |r₁ - r₂| := by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right z₂.2.1 (abs_nonneg _)
    exact (norm_add_le _ _).trans (add_le_add ha hb)
  have hlin : ‖rlStochOperator γ θ z₁ - rlStochOperator γ θ z₂‖ ≤
      ((2 + γ) * D_ψ * D_θ + Rbar) * ‖ψ₁ - ψ₁'‖ +
        (γ * D_ψ * D_θ) * ‖ψ₂ - ψ₂'‖ + D_ψ * |r₁ - r₂| := by
    rw [hsplit]
    set t₁ := ⟪ψ₁, θ⟫_ℝ • ψ₁ - ⟪ψ₁', θ⟫_ℝ • ψ₁'
    set t₂ := r₁ • ψ₁ - r₂ • ψ₁'
    set t₃ := γ • (⟪ψ₂, θ⟫_ℝ • ψ₁ - ⟪ψ₂', θ⟫_ℝ • ψ₁')
    have htri : ‖t₁ - t₂ - t₃‖ ≤ ‖t₁‖ + ‖t₂‖ + ‖t₃‖ :=
      (norm_sub_le (t₁ - t₂) t₃).trans (add_le_add (norm_sub_le t₁ t₂) le_rfl)
    linarith
  set M := max ((2 + γ) * D_ψ * D_θ + Rbar) D_ψ
  have hM_nn : 0 ≤ M := hDψ.trans (le_max_right _ _)
  have hc1 : (2 + γ) * D_ψ * D_θ + Rbar ≤ M := le_max_left _ _
  have hc2 : γ * D_ψ * D_θ ≤ M :=
    (show γ * D_ψ * D_θ ≤ (2 + γ) * D_ψ * D_θ + Rbar by nlinarith [mul_nonneg hDψ hDθ]).trans hc1
  have hsum_le : ‖rlStochOperator γ θ z₁ - rlStochOperator γ θ z₂‖ ≤
      M * (‖ψ₁ - ψ₁'‖ + ‖ψ₂ - ψ₂'‖ + |r₁ - r₂|) := by
    have h1 := mul_le_mul_of_nonneg_right hc1 (norm_nonneg (ψ₁ - ψ₁'))
    have h2 := mul_le_mul_of_nonneg_right hc2 (norm_nonneg (ψ₂ - ψ₂'))
    have h3 := mul_le_mul_of_nonneg_right (le_max_right ((2 + γ) * D_ψ * D_θ + Rbar) D_ψ)
      (abs_nonneg (r₁ - r₂))
    linarith
  have hcs3 : ‖ψ₁ - ψ₁'‖ + ‖ψ₂ - ψ₂'‖ + |r₁ - r₂| ≤ Real.sqrt 3 * dist z₁ z₂ := by
    have hdist : dist z₁ z₂ = Real.sqrt (‖ψ₁ - ψ₁'‖ ^ 2 + ‖ψ₂ - ψ₂'‖ ^ 2 + |r₁ - r₂| ^ 2) :=
      dist_rlRawSample_eq z₁.1 z₂.1
    rw [hdist, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    refine (Real.le_sqrt (by positivity) (by positivity)).mpr ?_
    nlinarith [sq_nonneg (‖ψ₁ - ψ₁'‖ - ‖ψ₂ - ψ₂'‖), sq_nonneg (‖ψ₂ - ψ₂'‖ - |r₁ - r₂|),
      sq_nonneg (|r₁ - r₂| - ‖ψ₁ - ψ₁'‖)]
  calc ‖rlStochOperator γ θ z₁ - rlStochOperator γ θ z₂‖
      ≤ M * (‖ψ₁ - ψ₁'‖ + ‖ψ₂ - ψ₂'‖ + |r₁ - r₂|) := hsum_le
    _ ≤ M * (Real.sqrt 3 * dist z₁ z₂) := mul_le_mul_of_nonneg_left hcs3 hM_nn
    _ = rlSampleLipschitzConst γ D_ψ Rbar D_θ * dist z₁ z₂ := by
        rw [rlSampleLipschitzConst_def]; ring

/-- Explicit counterexample to omitting the reward coefficient `D_ψ` inside `max` and the `√3`
factor from the sample-Lipschitz constant of `rlStochOperator γ`: with `d = 1`, `γ = 1 / 2`,
`D_ψ = 10`, `Rbar = 1`, `θ₀ = 0`, `θ = 0`, and samples `z₁ = (10, 10, 1)`, `z₂ = (10, 10, -1)`
in `RLSample 1 10 1`, `dist z₁ z₂ = 2` and `‖Ftilde 0 z₁ - Ftilde 0 z₂‖ = 20`, strictly exceeding
`√3 * ((2 + γ) * D_ψ * D_θ + Rbar) * dist z₁ z₂ = √3 * (26 / 3)`, while respecting
`rlSampleLipschitzConst γ D_ψ Rbar D_θ * dist z₁ z₂ = 20 * √3`. -/
theorem erratum_rl_lipschitz2_counterexample :
    let γ : ℝ := 1 / 2
    let D_ψ : ℝ := 10
    let Rbar : ℝ := 1
    let θ₀ : EuclideanSpace ℝ (Fin 1) := 0
    let D_θ : ℝ := rlThetaBound θ₀ γ D_ψ Rbar
    let v10 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (10 : ℝ))
    have hv10 : ‖v10‖ = 10 := by
      have hsq : ‖v10‖ ^ 2 = 100 := by simp [v10, EuclideanSpace.norm_sq_eq]; norm_num
      nlinarith [norm_nonneg v10]
    let z₁ : RLSample 1 D_ψ Rbar := mkRLSample v10 v10 1 hv10.le hv10.le (by norm_num [Rbar])
    let z₂ : RLSample 1 D_ψ Rbar := mkRLSample v10 v10 (-1) hv10.le hv10.le (by norm_num [Rbar])
    0 < γ ∧ γ < 1 ∧ 0 < D_ψ ∧ 0 ≤ Rbar ∧
    ‖(0 : EuclideanSpace ℝ (Fin 1))‖ ≤ D_θ ∧
    Real.sqrt 3 * ((2 + γ) * D_ψ * D_θ + Rbar) * dist z₁ z₂ <
      ‖rlStochOperator γ (0 : EuclideanSpace ℝ (Fin 1)) z₁ -
        rlStochOperator γ (0 : EuclideanSpace ℝ (Fin 1)) z₂‖ ∧
    ((2 + γ) * D_ψ * D_θ + Rbar) * dist z₁ z₂ <
      ‖rlStochOperator γ (0 : EuclideanSpace ℝ (Fin 1)) z₁ -
        rlStochOperator γ (0 : EuclideanSpace ℝ (Fin 1)) z₂‖ ∧
    ‖rlStochOperator γ (0 : EuclideanSpace ℝ (Fin 1)) z₁ -
        rlStochOperator γ (0 : EuclideanSpace ℝ (Fin 1)) z₂‖ ≤
      rlSampleLipschitzConst γ D_ψ Rbar D_θ * dist z₁ z₂ := by
  intro γ D_ψ Rbar θ₀ D_θ v10 hv10 z₁ z₂
  have hDθ_val : D_θ = 2 / 15 := by
    dsimp [D_θ, θ₀, γ, D_ψ, Rbar]
    rw [rlThetaBound_def, norm_zero, Nat.cast_one, Real.sqrt_one]; norm_num
  have hdist : dist z₁ z₂ = 2 := by
    change dist z₁.1 z₂.1 = 2; rw [dist_rlRawSample_eq]
    simp only [z₁, z₂, mkRLSample_fst, mkRLSample_snd_fst, mkRLSample_snd_snd,
      sub_self, norm_zero]
    rw [show (0 : ℝ) ^ 2 + 0 ^ 2 + |(1 : ℝ) - -1| ^ 2 = (2 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hdiff_norm : ‖rlStochOperator γ (0 : EuclideanSpace ℝ (Fin 1)) z₁ -
      rlStochOperator γ (0 : EuclideanSpace ℝ (Fin 1)) z₂‖ = 20 := by
    rw [rlStochOperator_def, rlStochOperator_def]
    simp only [z₁, z₂, mkRLSample_fst, mkRLSample_snd_fst, mkRLSample_snd_snd,
      inner_zero_right, mul_zero, sub_zero, zero_sub, zero_add, neg_smul, sub_neg_eq_add, one_smul]
    rw [show -v10 - v10 = (-2 : ℝ) • v10 by module, norm_smul, Real.norm_eq_abs, hv10]
    norm_num
  have hstrict : Real.sqrt 3 * ((2 + γ) * D_ψ * D_θ + Rbar) * dist z₁ z₂ < 20 := by
    rw [hDθ_val, hdist]
    have hrew : Real.sqrt 3 * ((2 + γ) * D_ψ * (2 / 15) + Rbar) * 2 = Real.sqrt 3 * (26 / 3) := by
      dsimp [γ, D_ψ, Rbar]; ring
    have hsq : (Real.sqrt 3 * (26 / 3 : ℝ)) ^ 2 < 20 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    rw [hrew]; nlinarith [Real.sqrt_nonneg 3]
  refine ⟨by norm_num [γ], by norm_num [γ], by norm_num [D_ψ], by norm_num [Rbar],
    by rw [norm_zero, hDθ_val]; norm_num,
    by rw [hdiff_norm]; exact hstrict,
    by rw [hdiff_norm, hDθ_val, hdist]; norm_num [γ, D_ψ, Rbar],
    lemma_RL_lipschitz2 (by norm_num [γ]) (by norm_num [D_ψ]) (by norm_num [Rbar])
      (by rw [hDθ_val]; norm_num) (by rw [norm_zero, hDθ_val]; norm_num) z₁ z₂⟩

private lemma sserIterate_univ_eq_retracted_closedBall {d T : ℕ} (hd : 1 ≤ d) (hT : 1 ≤ T)
    {γ D_ψ Rbar η : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hDψ : 0 < D_ψ) (hRbar : 0 ≤ Rbar)
    (hη0 : 0 ≤ η) (hη_le : η ≤ 1 / ((T : ℝ) * (1 + γ) * D_ψ ^ 2))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (ξ : ℕ → RLSample d D_ψ Rbar) (k : ℕ) :
    let D_θ := rlThetaBound θ₀ γ D_ψ Rbar
    let B_θ : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 D_θ
    let Ftilde_ball : EuclideanSpace ℝ (Fin d) → RLSample d D_ψ Rbar → EuclideanSpace ℝ (Fin d) :=
      fun θ z ↦ rlStochOperator γ (Metric.nearestPointProj B_θ θ) z
    sserIterate Set.univ (rlStochOperator γ) η θ₀ ξ k (T + 1) =
      sserIterate B_θ Ftilde_ball η θ₀ ξ k (T + 1) := by
  intro D_θ B_θ Ftilde_ball
  rw [sserIterate_add_one, sserIterate_add_one]
  set samples := epochSampleSchedule ξ k
  have hprefix : ∀ t ≤ T,
      saEpochIterates Set.univ (rlStochOperator γ) η θ₀ samples t =
        saEpochIterates B_θ Ftilde_ball η θ₀ samples t := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      have ht_le : t ≤ T := Nat.le_of_lt ht
      have hmem_t : unconstrainedSA (rlStochOperator γ) η θ₀ samples t ∈ B_θ := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (lemma_theta_bound hd hT hγ0 hγ1 hDψ hRbar hη0 hη_le θ₀ samples t ht_le).2
      have hmem_s : unconstrainedSA (rlStochOperator γ) η θ₀ samples (t + 1) ∈ B_θ := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (lemma_theta_bound hd hT hγ0 hγ1 hDψ hRbar hη0 hη_le θ₀ samples (t + 1) ht).2
      rw [saEpochIterates_succ, saEpochIterates_succ, ← ih ht_le,
        saEpochIterates_univ_eq_unconstrainedSA, viProjStep_def, viProjStep_def,
        Metric.nearestPointProj_of_mem (Set.mem_univ _)]
      dsimp only [Ftilde_ball]; rw [Metric.nearestPointProj_of_mem hmem_t]
      have hnext : unconstrainedSA (rlStochOperator γ) η θ₀ samples t -
          η • rlStochOperator γ (unconstrainedSA (rlStochOperator γ) η θ₀ samples t) (samples t) =
          unconstrainedSA (rlStochOperator γ) η θ₀ samples (t + 1) := rfl
      rw [hnext, Metric.nearestPointProj_of_mem hmem_s]
  exact hprefix T le_rfl

private lemma rl_retracted_lipschitz1 {d : ℕ} {γ D_ψ Rbar : ℝ} (hγ0 : 0 ≤ γ) (hDψ : 0 < D_ψ)
    {B_θ : Set (EuclideanSpace ℝ (Fin d))} (hB_ne : B_θ.Nonempty) (hB_closed : IsClosed B_θ)
    (hB_conv : Convex ℝ B_θ) :
    IsStochasticLipschitz1 (fun θ (z : RLSample d D_ψ Rbar) ↦
      rlStochOperator γ (Metric.nearestPointProj B_θ θ) z) ((1 + γ) * D_ψ ^ 2) := by
  rw [isStochasticLipschitz1_iff]; intro θ₁ θ₂ z
  have h1 := (isStochasticLipschitz1_iff.mp
    (rlStochOperator_lipschitz1 (d := d) (D_ψ := D_ψ) (Rbar := Rbar) hγ0 hDψ.le))
    (Metric.nearestPointProj B_θ θ₁) (Metric.nearestPointProj B_θ θ₂) z
  exact h1.trans (mul_le_mul_of_nonneg_left
    (viProjStep_nonexpansive hB_ne hB_closed hB_conv θ₁ θ₂) (by positivity))

private lemma rl_retracted_lipschitz2 {d : ℕ} {γ D_ψ Rbar D_θ : ℝ}
    (hγ0 : 0 ≤ γ) (hDψ : 0 ≤ D_ψ) (hRbar : 0 ≤ Rbar) (hDθ : 0 ≤ D_θ)
    (hB_ne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) D_θ).Nonempty) :
    IsStochasticLipschitz2 (fun θ (z : RLSample d D_ψ Rbar) ↦
      rlStochOperator γ (Metric.nearestPointProj (Metric.closedBall 0 D_θ) θ) z)
      (rlSampleLipschitzConst γ D_ψ Rbar D_θ) := by
  rw [isStochasticLipschitz2_iff]; intro θ z₁ z₂
  set B_θ : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 D_θ
  have hproj_mem : Metric.nearestPointProj B_θ θ ∈ B_θ := by
    have hunp : θ ∈ Metric.unpSet B_θ := by
      rw [Metric.unpSet_eq_univ_of_isClosed_convex hB_ne Metric.isClosed_closedBall
        (convex_closedBall 0 D_θ)]
      exact Set.mem_univ θ
    exact Metric.nearestPointProj_mem_of_mem_unpSet hunp
  have hproj_norm : ‖Metric.nearestPointProj B_θ θ‖ ≤ D_θ := by
    simpa only [B_θ, Metric.mem_closedBall, dist_zero_right] using hproj_mem
  exact lemma_RL_lipschitz2 hγ0 hDψ hRbar hDθ hproj_norm z₁ z₂

/-- General i.i.d. emulation theorem specialized to unconstrained policy evaluation in RL: compares
`T` steps of unconstrained Markovian SSER with skipping gap `k` against `T` steps of unconstrained
i.i.d. TD learning on `RLSample d D_ψ Rbar`. -/
theorem thm_RL_emulate_iid {d T : ℕ} (hd : 1 ≤ d) (hT : 1 ≤ T)
    {γ D_ψ Rbar η c₀ β : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hDψ : 0 < D_ψ) (hRbar : 0 ≤ Rbar)
    (hη0 : 0 ≤ η) (hη_le : η ≤ 1 / ((T : ℝ) * (1 + γ) * D_ψ ^ 2))
    (hc₀_nn : 0 ≤ c₀) (hc₀_lt : c₀ < 1) (hβ_pos : 0 < β)
    (P : Kernel (RLSample d D_ψ Rbar) (RLSample d D_ψ Rbar)) [IsMarkovKernel P]
    (π_samp : Measure (RLSample d D_ψ Rbar)) [IsProbabilityMeasure π_samp]
    (hπ_stat : P ∘ₘ π_samp = π_samp)
    (hΔ : Integrable (fun z : RLSample d D_ψ Rbar × RLSample d D_ψ Rbar ↦ dist z.1 z.2)
      (π_samp.prod π_samp))
    (k : ℕ) (hP : IsWassersteinMixing P k (c₀ ^ β))
    (θ₀ θBar : EuclideanSpace ℝ (Fin d))
    {Ω : Type*} [MeasurableSpace Ω] (μΩ : Measure Ω) (ξ : ℕ → Ω → RLSample d D_ψ Rbar)
    (hξ_meas : ∀ n, Measurable (ξ n))
    (hξ_law : μΩ.map (fun ω n ↦ ξ n ω) = TauCeti.Probability.markovChainLaw π_samp P)
    {Ωtilde : Type*} [MeasurableSpace Ωtilde] (μΩtilde : Measure Ωtilde)
    (ξtilde : ℕ → Ωtilde → RLSample d D_ψ Rbar) (hξtilde_meas : ∀ n, Measurable (ξtilde n))
    (hξtilde_law :
      μΩtilde.map (fun ω (i : Fin T) ↦ ξtilde ((i.1 + 1) * k) ω) =
        Measure.pi (fun _ : Fin T ↦ π_samp)) :
    let D_θ := rlThetaBound θ₀ γ D_ψ Rbar
    let L1 := (1 + γ) * D_ψ ^ 2
    let L2 := rlSampleLipschitzConst γ D_ψ Rbar D_θ
    let Δ := fun ω ↦ sserIterate Set.univ (rlStochOperator γ) η θ₀ (fun n ↦ ξ n ω) k (T + 1) - θBar
    let Δtilde := fun ω ↦
      sserIterate Set.univ (rlStochOperator γ) η θ₀ (fun n ↦ ξtilde n ω) k (T + 1) - θBar
    let Δπ := ∫ z : RLSample d D_ψ Rbar × RLSample d D_ψ Rbar, dist z.1 z.2 ∂(π_samp.prod π_samp)
    |∫ ω, ‖Δ ω‖ ∂μΩ - ∫ ω, ‖Δtilde ω‖ ∂μΩtilde| ≤
        3 * Δπ * (L2 / L1) * (c₀ ^ β / (1 - c₀ ^ β)) ∧
      3 * Δπ * (L2 / L1) * (c₀ ^ β / (1 - c₀ ^ β)) ≤
        3 * Δπ * (L2 / L1) * Real.sqrt T * (c₀ ^ β / (1 - c₀ ^ β)) := by
  intro D_θ L1 L2 Δ Δtilde Δπ
  have hDθ_nn : 0 ≤ D_θ := rlThetaBound_nonneg θ₀ hγ0 hDψ hRbar
  set B_θ : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 D_θ
  have hB_ne : B_θ.Nonempty := ⟨0, Metric.mem_closedBall_self hDθ_nn⟩
  let Ftilde_ball : EuclideanSpace ℝ (Fin d) → RLSample d D_ψ Rbar → EuclideanSpace ℝ (Fin d) :=
    fun θ z ↦ rlStochOperator γ (Metric.nearestPointProj B_θ θ) z
  have hthm := thm_emulate_iid hB_ne Metric.isClosed_closedBall (convex_closedBall 0 D_θ)
    (rl_retracted_lipschitz1 hγ0 hDψ hB_ne Metric.isClosed_closedBall (convex_closedBall 0 D_θ))
    (by positivity)
    (rl_retracted_lipschitz2 hγ0 hDψ.le hRbar hDθ_nn hB_ne)
    (rlSampleLipschitzConst_nonneg hDψ.le) P π_samp hπ_stat hΔ k hc₀_nn hc₀_lt hβ_pos hP
    hT hη0 (hη_le.trans_eq (by ring)) θ₀ θBar μΩ ξ hξ_meas hξ_law μΩtilde ξtilde
    hξtilde_meas hξtilde_law
  have hΔ_eq : ∀ ω, Δ ω =
      sserIterate B_θ Ftilde_ball η θ₀ (fun n ↦ ξ n ω) k (T + 1) - θBar := fun ω ↦ by
    dsimp only [Δ]
    rw [sserIterate_univ_eq_retracted_closedBall hd hT hγ0 hγ1 hDψ hRbar hη0 hη_le θ₀ _ k]
  have hΔtilde_eq : ∀ ω, Δtilde ω =
      sserIterate B_θ Ftilde_ball η θ₀ (fun n ↦ ξtilde n ω) k (T + 1) - θBar := fun ω ↦ by
    dsimp only [Δtilde]
    rw [sserIterate_univ_eq_retracted_closedBall hd hT hγ0 hγ1 hDψ hRbar hη0 hη_le θ₀ _ k]
  simpa only [hΔ_eq, hΔtilde_eq] using hthm

/-- i.i.d. emulation guarantee for unconstrained policy evaluation in reinforcement learning at
`β = Real.log ((T : ℝ) ^ (3 / 2 : ℝ))` when `c₀ ≤ Real.exp (-1)` and `2 ≤ T`, with
sample-Lipschitz constant
`rlSampleLipschitzConst γ D_ψ Rbar D_θ = √3 * max ((2 + γ) * D_ψ * D_θ + Rbar) D_ψ`,
stationary spread `Δ_π`, and future-tail factor `(1 - (T : ℝ) ^ (-(3 / 2 : ℝ)))⁻¹`. -/
theorem corollary_RL_2 {d T : ℕ} (hd : 1 ≤ d) (hT2 : 2 ≤ T)
    {γ D_ψ Rbar η c₀ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hDψ : 0 < D_ψ) (hRbar : 0 ≤ Rbar)
    (hη0 : 0 ≤ η) (hη_le : η ≤ 1 / ((T : ℝ) * (1 + γ) * D_ψ ^ 2))
    (hc₀_nn : 0 ≤ c₀) (hc₀_exp : c₀ ≤ Real.exp (-1))
    (P : Kernel (RLSample d D_ψ Rbar) (RLSample d D_ψ Rbar)) [IsMarkovKernel P]
    (π_samp : Measure (RLSample d D_ψ Rbar)) [IsProbabilityMeasure π_samp]
    (hπ_stat : P ∘ₘ π_samp = π_samp)
    (hΔ : Integrable (fun z : RLSample d D_ψ Rbar × RLSample d D_ψ Rbar ↦ dist z.1 z.2)
      (π_samp.prod π_samp))
    (k : ℕ) (hP : IsWassersteinMixing P k (c₀ ^ Real.log ((T : ℝ) ^ (3 / 2 : ℝ))))
    (θ₀ θBar : EuclideanSpace ℝ (Fin d))
    {Ω : Type*} [MeasurableSpace Ω] (μΩ : Measure Ω) (ξ : ℕ → Ω → RLSample d D_ψ Rbar)
    (hξ_meas : ∀ n, Measurable (ξ n))
    (hξ_law : μΩ.map (fun ω n ↦ ξ n ω) = TauCeti.Probability.markovChainLaw π_samp P)
    {Ωtilde : Type*} [MeasurableSpace Ωtilde] (μΩtilde : Measure Ωtilde)
    (ξtilde : ℕ → Ωtilde → RLSample d D_ψ Rbar) (hξtilde_meas : ∀ n, Measurable (ξtilde n))
    (hξtilde_law :
      μΩtilde.map (fun ω (i : Fin T) ↦ ξtilde ((i.1 + 1) * k) ω) =
        Measure.pi (fun _ : Fin T ↦ π_samp)) :
    let D_θ := rlThetaBound θ₀ γ D_ψ Rbar
    let L1 := (1 + γ) * D_ψ ^ 2
    let L2 := rlSampleLipschitzConst γ D_ψ Rbar D_θ
    let Δ := fun ω ↦ sserIterate Set.univ (rlStochOperator γ) η θ₀ (fun n ↦ ξ n ω) k (T + 1) - θBar
    let Δtilde := fun ω ↦
      sserIterate Set.univ (rlStochOperator γ) η θ₀ (fun n ↦ ξtilde n ω) k (T + 1) - θBar
    let Δπ := ∫ z : RLSample d D_ψ Rbar × RLSample d D_ψ Rbar, dist z.1 z.2 ∂(π_samp.prod π_samp)
    |∫ ω, ‖Δ ω‖ ∂μΩ - ∫ ω, ‖Δtilde ω‖ ∂μΩtilde| ≤
        3 * Δπ * (L2 / L1) / ((1 - (T : ℝ) ^ (-(3 / 2 : ℝ))) * T) ∧
      3 * Δπ * (L2 / L1) / ((1 - (T : ℝ) ^ (-(3 / 2 : ℝ))) * T) ≤
        6 * Δπ * (L2 / L1) / T := by
  intro D_θ L1 L2 Δ Δtilde Δπ
  have hT1 : 1 ≤ T := by omega
  have hDθ_nn : 0 ≤ D_θ := rlThetaBound_nonneg θ₀ hγ0 hDψ hRbar
  set B_θ : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 D_θ
  have hB_ne : B_θ.Nonempty := ⟨0, Metric.mem_closedBall_self hDθ_nn⟩
  let Ftilde_ball : EuclideanSpace ℝ (Fin d) → RLSample d D_ψ Rbar → EuclideanSpace ℝ (Fin d) :=
    fun θ z ↦ rlStochOperator γ (Metric.nearestPointProj B_θ θ) z
  have hcor := corollary_emulate_iid hB_ne Metric.isClosed_closedBall (convex_closedBall 0 D_θ)
    (rl_retracted_lipschitz1 hγ0 hDψ hB_ne Metric.isClosed_closedBall (convex_closedBall 0 D_θ))
    (by positivity)
    (rl_retracted_lipschitz2 hγ0 hDψ.le hRbar hDθ_nn hB_ne)
    (rlSampleLipschitzConst_nonneg hDψ.le) P π_samp hπ_stat hΔ k hc₀_nn hc₀_exp hT2 hP
    hη0 (hη_le.trans_eq (by ring)) θ₀ θBar μΩ ξ hξ_meas hξ_law μΩtilde ξtilde
    hξtilde_meas hξtilde_law
  have hΔ_eq : ∀ ω, Δ ω =
      sserIterate B_θ Ftilde_ball η θ₀ (fun n ↦ ξ n ω) k (T + 1) - θBar := fun ω ↦ by
    dsimp only [Δ]
    rw [sserIterate_univ_eq_retracted_closedBall hd hT1 hγ0 hγ1 hDψ hRbar hη0 hη_le θ₀ _ k]
  have hΔtilde_eq : ∀ ω, Δtilde ω =
      sserIterate B_θ Ftilde_ball η θ₀ (fun n ↦ ξtilde n ω) k (T + 1) - θBar := fun ω ↦ by
    dsimp only [Δtilde]
    rw [sserIterate_univ_eq_retracted_closedBall hd hT1 hγ0 hγ1 hDψ hRbar hη0 hη_le θ₀ _ k]
  simpa only [hΔ_eq, hΔtilde_eq] using hcor

end EmulationAndCorollary2

end Papers.arxiv_2601_01502
