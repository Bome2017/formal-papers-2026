module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shinji Kataoka, Kaoru Teranishi, Yasumasa
   Fujisaki, "Equivalence Between Continuous-Time Risk-Sensitive Control and Rényi Divergence
   Minimization", arXiv:2609.07045, https://arxiv.org/abs/2609.07045. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07045.GirsanovControl

import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.Probability.FunctionalLimit.BrownianGluing
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Equivalence Between Continuous-Time Risk-Sensitive Control and Rényi Divergence Minimization

This module formalizes Section III (Theorem 1 and its corollaries) of Kataoka, Teranishi, and
Fujisaki (`arXiv:2609.07045`), establishing the exact equivalence between continuous-time nonlinear
risk-sensitive stochastic optimal control and Rényi divergence minimization over trajectory path
measures, together with a non-degenerate continuous-time `(n = 2, m = 2, r = 3)` witness.

## Main declarations

* `Papers.arxiv_2609_07045.rnDeriv_rpow_sub_one_mul_exp_cost_ae`: `P`-almost sure Radon–Nikodym
  and completion-of-the-square identity relating $(dP/dQ)^{\alpha - 1} \exp(\theta C)$ to
  $\tilde{M}_T \exp(\theta \int_0^T c(t, X_t, \alpha u_t)\,dt)$.
* `Papers.arxiv_2609_07045.toReal_renyiDiv_eq_log_Z_add_inv_lam_mul_entropicRiskReal`,
  `Papers.arxiv_2609_07045.toReal_renyiDiv_pathLaw_eq_log_Z_add_inv_lam_mul_entropicRiskReal`:
  Main Theorem 1 on filtered probability spaces and canonical trajectory path spaces
  `C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin n))`:
  $$D_\alpha(P \parallel Q^\ast) = \log Z + \frac{1}{\lambda} J_\theta(\tilde{P}).$$
* `Papers.arxiv_2609_07045.renyiDiv_le_iff_entropicRiskReal_le`,
  `Papers.arxiv_2609_07045.isMinOn_renyiDiv_iff_isMinOn_entropicRiskReal`: bidirectional
  objective ordering and global `IsMinOn` optimality equivalence across both risk-averse
  ($\alpha > 1$, $\theta > 0$) and risk-seeking ($0 < \alpha < 1$, $\theta < 0$) regimes.
* `Papers.arxiv_2609_07045.equivalence_of_inverse_matching`: inverse covariance-matching
  construction recovering $\alpha = 1 + \lambda\theta$, $R_t$, and $\tilde{u}^\ast = \alpha u^\ast$.
* `Papers.arxiv_2609_07045.klDiv_gibbsReferenceMeasure_eq_riskNeutral`: KL control /
  risk-neutral specialization at $\alpha = 1$, $\theta = 0$.
* `Papers.arxiv_2609_07045.exists_continuousTime_riskSensitive_renyi_witness`: concrete
  non-degenerate `(n = 2, m = 2, r = 3)` continuous-time witness on glued Wiener space.

## Source correspondence

* `manuscript.tex`:
  - Section `\label{sec:main_result}` (lines 340–480):
    - Theorem 1 (lines 340–347) ->
      `toReal_renyiDiv_eq_log_Z_add_inv_lam_mul_entropicRiskReal`,
      `toReal_renyiDiv_pathLaw_eq_log_Z_add_inv_lam_mul_entropicRiskReal`,
      `renyiDiv_le_iff_entropicRiskReal_le`,
      `isMinOn_renyiDiv_iff_isMinOn_entropicRiskReal`
    - `\label{eq:Expectation_P_tildeP}` -> `rnDeriv_rpow_sub_one_mul_exp_cost_ae`
    - Inverse matching construction (lines 458–467) -> `equivalence_of_inverse_matching`
    - KL control / risk-neutral specialization (lines 469–480) ->
      `klDiv_gibbsReferenceMeasure_eq_riskNeutral`

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set Topology TauCeti
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2609_07045

private lemma integrableOn_finset_sum_eq {α ι : Type*} {m : MeasurableSpace α}
    {μ : Measure α} {s : Set α} (I : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ I, IntegrableOn (f i) s μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ I, f i x) s μ := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    have h1 : IntegrableOn (fun x ↦ f a x + ∑ i ∈ I, f i x) s μ :=
      (hf a (Finset.mem_insert_self a I)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact h1.congr (.of_forall fun x ↦ (Finset.sum_insert (f := fun i ↦ f i x) ha).symm)

private lemma integral_finset_sum_eq {α ι : Type*} {m : MeasurableSpace α}
    {μ : Measure α} (I : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ I, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ I, f i x) ∂μ = ∑ i ∈ I, ∫ x, f i x ∂μ := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    have h_ins : ∀ x, (∑ i ∈ insert a I, f i x) = f a x + ∑ i ∈ I, f i x :=
      fun x ↦ Finset.sum_insert (f := fun i ↦ f i x) ha
    have h_int : Integrable (fun x ↦ ∑ i ∈ I, f i x) μ := by
      simpa only [integrableOn_univ] using
        integrableOn_finset_sum_eq (s := Set.univ) I fun i hi ↦
          (hf i (Finset.mem_insert_of_mem hi)).integrableOn
    rw [funext h_ins, integral_add (hf a (Finset.mem_insert_self a I)) h_int,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma quad_channelDrift_eq_norm_sq {n m r : ℕ}
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    (u.ofLp ⬝ᵥ (((g t x)ᵀ * (h t x * (h t x)ᵀ).pinv * g t x) *ᵥ u.ofLp)) =
      ‖channelDrift g h t x u‖ ^ 2 := by
  have hns := (norm_channelDrift_sq g h t x u).symm
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hns
  exact hns

private lemma norm_channelDrift_sq_dotProduct {n m r : ℕ} {lam α : ℝ}
    (hα : α ≠ 0) (hlam : lam ≠ 0)
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    ‖channelDrift g h t x u‖ ^ 2 =
      (1 / (α * lam)) *
        ((α • u).ofLp ⬝ᵥ (noiseControlWeight lam α g h t x *ᵥ (α • u).ofLp)) := by
  have hns := norm_channelDrift_sq_eq_quad_scaled hα hlam g h t x u
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hns
  exact hns

/-! ### Section 5: Main equivalence theorem between risk-sensitive control and Rényi divergence -/

section MainEquivalence

variable {n m r : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {wQ : Fin r → ℝ≥0 → Ω → ℝ} {Q : Measure Ω}

/-- **Key Radon–Nikodym expectation identity (`eq:Expectation_P_tildeP`)**:
under `IsNovikovControl ℱ Q T g h u X`, with
$R_t = \frac{\lambda}{\alpha} g_t^\top (h_t h_t^\top)^+ g_t$ and
$\theta = \frac{\alpha - 1}{\lambda}$, we have `P`-almost surely:
$(dP/dQ)^{\alpha - 1} \exp(\theta C) =
  \tilde{M}_T \exp(\theta \int_0^T c(t, X_t, \alpha u_t)\,dt)$. -/
theorem rnDeriv_rpow_sub_one_mul_exp_cost_ae (hwQ : IsFilteredIndepPreBrownian ℱ wQ Q)
    (hwQ_cont : ∀ j : Fin r, ∀ᵐ ω ∂Q, Continuous (fun t ↦ wQ j t ω)) {T : ℝ≥0}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hu : IsNovikovControl ℱ Q T g h u X)
    (ℓ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → ℝ)
    (hℓ_int : ∀ᵐ ω ∂(controlledMeasure hwQ T g h u X),
      IntegrableOn (fun s ↦ ℓ s (X s ω)) (Set.Ioc 0 T) nnvolume)
    {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) :
    (fun ω ↦ ((controlledMeasure hwQ T g h u X).rnDeriv Q ω).toReal ^ (α - 1) *
        Real.exp (riskSensitivity lam α * processStateCost T ℓ X ω)) =ᵐ[
      controlledMeasure hwQ T g h u X]
      fun ω ↦
        indepStochasticExp (isFilteredIndepPreBrownian_controlledBrownian hwQ hwQ_cont hu).1
          (fun j s ω' ↦ (α - 1) * controlChannelDrift g h u X j s ω') T ω *
        Real.exp (riskSensitivity lam α *
          totalControlCost T ℓ (noiseControlWeight lam α g h) X (fun s ω' ↦ α • u s ω') ω) := by
  have hu1 := ((isNovikovControl_def _ _ _ _ _ _ _).mp hu).1
  have hPQ : controlledMeasure hwQ T g h u X ≪ Q :=
    controlledMeasure_absolutelyContinuous hwQ T g h u X
  have hrnP := hPQ.ae_le (rnDeriv_controlledMeasure_toReal_ae hwQ hwQ_cont hu)
  have hsq := indepStochasticExp_rpow_sub_one_eq_mul_tilted hwQ hwQ_cont hu α
  have hqv := hPQ.ae_le (multiItoQuadVar_controlChannelDrift_ae_eq (T := T) hu1)
  have hae_γ2 : ∀ᵐ ω ∂(controlledMeasure hwQ T g h u X), ∀ j : Fin r,
      IntegrableOn (fun s ↦ controlChannelDrift g h u X j s ω ^ 2) (Set.Ioc 0 T) nnvolume := by
    refine hPQ.ae_le ?_
    change ∀ᵐ ω ∂Q, ∀ j : Fin r,
      IntegrableOn (fun s ↦ controlChannelDrift g h u X j s ω ^ 2) (Set.Ioc 0 T) nnvolume
    rw [ae_all_iff]
    intro j
    filter_upwards [(hu1 j).ae_integrableOn_sq] with ω hsqj
    exact hsqj T
  filter_upwards [hrnP, hsq, hqv, hae_γ2, hℓ_int] with ω hrnω hsqω hqvω hγ2ω hℓω
  have hquad_int :
      ((α * (α - 1)) / 2) * multiItoQuadVar (controlChannelDrift g h u X) T ω =
        riskSensitivity lam α *
          (∫ s in Set.Ioc 0 T, (1 / 2 : ℝ) *
            ((α • u s ω).ofLp ⬝ᵥ (noiseControlWeight lam α g h s (X s ω) *ᵥ (α • u s ω).ofLp))
            ∂nnvolume) := by
    rw [hqvω, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    rw [quad_channelDrift_eq_norm_sq, norm_channelDrift_sq_dotProduct hα.ne' hlam.ne',
      riskSensitivity_def]
    field_simp [hlam.ne', hα.ne']
  have hcost_int :
      processStateCost T ℓ X ω +
        (∫ s in Set.Ioc 0 T, (1 / 2 : ℝ) *
          ((α • u s ω).ofLp ⬝ᵥ (noiseControlWeight lam α g h s (X s ω) *ᵥ (α • u s ω).ofLp))
          ∂nnvolume) =
        totalControlCost T ℓ (noiseControlWeight lam α g h) X (fun s ω' ↦ α • u s ω') ω := by
    have hint_γ_sum : IntegrableOn
        (fun s ↦ ‖channelDrift g h s (X s ω) (u s ω)‖ ^ 2) (Set.Ioc 0 T) nnvolume := by
      have hs : IntegrableOn
          (fun s ↦ ∑ j : Fin r, controlChannelDrift g h u X j s ω ^ 2)
          (Set.Ioc 0 T) nnvolume :=
        integrableOn_finset_sum_eq Finset.univ fun j _ ↦ hγ2ω j
      exact hs.congr_fun (fun s _ ↦ by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [Real.norm_eq_abs, sq_abs, controlChannelDrift_apply]) measurableSet_Ioc
    have hmul_on : IntegrableOn
        (fun s ↦ ((α * lam) / 2) * ‖channelDrift g h s (X s ω) (u s ω)‖ ^ 2)
        (Set.Ioc 0 T) nnvolume :=
      hint_γ_sum.const_mul ((α * lam) / 2)
    have hint_quad : IntegrableOn
        (fun s ↦ (1 / 2 : ℝ) *
          ((α • u s ω).ofLp ⬝ᵥ (noiseControlWeight lam α g h s (X s ω) *ᵥ (α • u s ω).ofLp)))
        (Set.Ioc 0 T) nnvolume :=
      hmul_on.congr_fun
        (fun s _ ↦ by
          dsimp only
          rw [norm_channelDrift_sq_dotProduct hα.ne' hlam.ne']
          field_simp [hα.ne', hlam.ne'])
        measurableSet_Ioc
    rw [processStateCost_def, totalControlCost_def, ← integral_add hℓω hint_quad]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    rw [quadraticRunningCost_eq_dotProduct]
  rw [hrnω, hsqω, mul_assoc, ← Real.exp_add, add_comm (((α * (α - 1)) / 2) * _),
    hquad_int, ← mul_add, hcost_int]

/-- **Main Theorem 1 (Filtered-Space Objective Identity)**:
For any `0 < lam`, `0 < α` with `α ≠ 1`, nonnegative measurable a.s.-path-integrable state cost
`ℓ`, and Novikov control `u`, setting $R_t = \frac{\lambda}{\alpha} g_t^\top (h_t h_t^\top)^+ g_t$
and $\theta = \frac{\alpha - 1}{\lambda}$, whenever $D_\alpha(P \parallel Q^\ast) < \infty$ we
have
$$D_\alpha(P \parallel Q^\ast) = \log Z + \frac{1}{\lambda} \cdot \frac{1}{\theta}
  \log \mathbb{E}^{\tilde{P}}\!\left[\exp\!\left(\theta
    \int_0^T c(t, X_t, \alpha u_t)\,dt\right)\right].$$ -/
theorem toReal_renyiDiv_eq_log_Z_add_inv_lam_mul_entropicRiskReal
    (hwQ : IsFilteredIndepPreBrownian ℱ wQ Q)
    (hwQ_cont : ∀ j : Fin r, ∀ᵐ ω ∂Q, Continuous (fun t ↦ wQ j t ω)) {T : ℝ≥0}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hu : IsNovikovControl ℱ Q T g h u X)
    {ℓ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : ∀ t x, 0 ≤ ℓ t x)
    (hCm : AEMeasurable (processStateCost T ℓ X) Q)
    (hℓ_int : ∀ᵐ ω ∂(controlledMeasure hwQ T g h u X),
      IntegrableOn (fun s ↦ ℓ s (X s ω)) (Set.Ioc 0 T) nnvolume)
    {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) (hα1 : α ≠ 1)
    (hfin : renyiDiv (ENNReal.ofReal α) (controlledMeasure hwQ T g h u X)
      (gibbsReferenceMeasure lam Q (processStateCost T ℓ X)) ≠ ∞) :
    (renyiDiv (ENNReal.ofReal α) (controlledMeasure hwQ T g h u X)
      (gibbsReferenceMeasure lam Q (processStateCost T ℓ X))).toReal =
      Real.log (partitionFunction lam Q (processStateCost T ℓ X)) +
        (1 / lam) *
          entropicRiskReal (riskSensitivity lam α)
            (tiltedControlledMeasure hwQ hwQ_cont hu α)
            (totalControlCost T ℓ (noiseControlWeight lam α g h) X (fun s ω ↦ α • u s ω)) := by
  have := hwQ.isProbabilityMeasure
  have : IsProbabilityMeasure (controlledMeasure hwQ T g h u X) :=
    isProbabilityMeasure_controlledMeasure hwQ hwQ_cont hu
  have hPQ : controlledMeasure hwQ T g h u X ≪ Q :=
    controlledMeasure_absolutelyContinuous hwQ T g h u X
  have hC0 : 0 ≤ᵐ[Q] processStateCost T ℓ X :=
    .of_forall fun ω ↦ processStateCost_nonneg T ℓ hℓ X ω
  rw [toReal_renyiDiv_gibbsReferenceMeasure_eq hPQ hlam hCm hC0 hα hα1 hfin]
  have hθ : riskSensitivity lam α ≠ 0 := by
    rw [riskSensitivity_def]
    exact div_ne_zero (sub_ne_zero.2 hα1) hlam.ne'
  rw [entropicRiskReal_of_ne_zero hθ]
  have hpref : (1 / lam) * (1 / riskSensitivity lam α) = 1 / (α - 1) := by
    rw [riskSensitivity_def]
    field_simp [hlam.ne', sub_ne_zero.2 hα1]
  rw [← mul_assoc, hpref]
  congr 3
  have hae := rnDeriv_rpow_sub_one_mul_exp_cost_ae hwQ hwQ_cont hu ℓ hℓ_int hlam hα
  have hae' : (fun ω ↦ ((controlledMeasure hwQ T g h u X).rnDeriv Q ω).toReal ^ (α - 1) *
      Real.exp (((α - 1) / lam) * processStateCost T ℓ X ω)) =ᵐ[
      controlledMeasure hwQ T g h u X]
      fun ω ↦
        indepStochasticExp (isFilteredIndepPreBrownian_controlledBrownian hwQ hwQ_cont hu).1
          (fun j s ω' ↦ (α - 1) * controlChannelDrift g h u X j s ω') T ω *
        Real.exp (riskSensitivity lam α *
          totalControlCost T ℓ (noiseControlWeight lam α g h) X (fun s ω' ↦ α • u s ω') ω) := by
    simpa only [riskSensitivity_def] using hae
  rw [integral_congr_ae hae', tiltedControlledMeasure_def]
  obtain ⟨hwP, hwP_cont⟩ := isFilteredIndepPreBrownian_controlledBrownian hwQ hwQ_cont hu
  have hu1 := ((isNovikovControl_def _ _ _ _ _ _ _).mp hu).1
  have hlocP : ∀ j : Fin r, LocallyBrownianIntegrable ℱ (controlledMeasure hwQ T g h u X)
      (fun s ω ↦ (α - 1) * controlChannelDrift g h u X j s ω) :=
    fun j ↦ ((hu1 j).const_mul (α - 1)).mono_ac hPQ
  have hNovP := novikov_tilted_under_controlledMeasure hwQ hwQ_cont hu α
  have hmartP := hwP.martingale_indepStochasticExp_min_of_novikov hwP_cont hlocP hNovP
  have hMtilde_aem : AEMeasurable (indepStochasticExp hwP
      (fun j s ω' ↦ (α - 1) * controlChannelDrift g h u X j s ω') T)
      (controlledMeasure hwQ T g h u X) := by
    simpa only [min_self] using (hmartP.integrable T).aemeasurable
  have hset := setIntegral_girsanovMeasure_eq
    (E := ℝ) (P := controlledMeasure hwQ T g h u X)
    (Z := indepStochasticExp hwP (fun j s ω' ↦ (α - 1) * controlChannelDrift g h u X j s ω'))
    (T := T) hMtilde_aem (.of_forall fun ω ↦ indepStochasticExp_nonneg hwP _ T ω)
    MeasurableSet.univ (fun ω ↦ Real.exp (riskSensitivity lam α *
      totalControlCost T ℓ (noiseControlWeight lam α g h) X (fun s ω' ↦ α • u s ω') ω))
  simpa only [Measure.restrict_univ, smul_eq_mul] using hset.symm

/-- **Main Theorem 1 on Canonical Trajectory Path Space `C([0, T], ℝⁿ)`**:
for any measurable embedding `samplePath T x₀ X : Ω → C([0, T], ℝⁿ)` (such as the identity on
canonical path space), pushing `P` and `Q` forward to trajectory path laws
`P_path = pathLaw T x₀ X P` and
`Q*_path = gibbsReferenceMeasure lam (pathLaw T x₀ X Q) (pathStateCost T ℓ)` yields the exact
trajectory-space Rényi–risk-sensitive identity
$$D_\alpha(P_{\mathrm{path}} \parallel Q^\ast_{\mathrm{path}}) =
  \log Z_{\mathrm{path}} + \frac{1}{\lambda} J_\theta(\tilde{P}).$$ -/
theorem toReal_renyiDiv_pathLaw_eq_log_Z_add_inv_lam_mul_entropicRiskReal
    (hwQ : IsFilteredIndepPreBrownian ℱ wQ Q)
    (hwQ_cont : ∀ j : Fin r, ∀ᵐ ω ∂Q, Continuous (fun t ↦ wQ j t ω)) {T : ℝ≥0}
    (x₀ : EuclideanSpace ℝ (Fin n))
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hu : IsNovikovControl ℱ Q T g h u X)
    (hX_cont : ∀ ω, Continuous (fun t : Set.Icc (0 : ℝ≥0) T ↦ X t.1 ω))
    (hemb : MeasurableEmbedding (samplePath T x₀ X))
    {ℓ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : ∀ t x, 0 ≤ ℓ t x)
    (hℓ_cont : Continuous (Function.uncurry ℓ))
    {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) (hα1 : α ≠ 1)
    (hfin : renyiDiv (ENNReal.ofReal α) (controlledMeasure hwQ T g h u X)
      (gibbsReferenceMeasure lam Q (processStateCost T ℓ X)) ≠ ∞) :
    (renyiDiv (ENNReal.ofReal α) (pathLaw T x₀ X (controlledMeasure hwQ T g h u X))
      (gibbsReferenceMeasure lam (pathLaw T x₀ X Q) (pathStateCost T ℓ))).toReal =
      Real.log (partitionFunction lam (pathLaw T x₀ X Q) (pathStateCost T ℓ)) +
        (1 / lam) *
          entropicRiskReal (riskSensitivity lam α)
            (tiltedControlledMeasure hwQ hwQ_cont hu α)
            (totalControlCost T ℓ (noiseControlWeight lam α g h) X (fun s ω ↦ α • u s ω)) := by
  have := hwQ.isProbabilityMeasure
  let P := controlledMeasure hwQ T g h u X
  have : IsProbabilityMeasure P := isProbabilityMeasure_controlledMeasure hwQ hwQ_cont hu
  have hφ : Measurable (samplePath T x₀ X) := hemb.measurable
  have hℓ_meas : Measurable (Function.uncurry ℓ) := hℓ_cont.measurable
  have hC_comp : pathStateCost T ℓ ∘ samplePath T x₀ X = processStateCost T ℓ X := by
    ext ω
    exact pathStateCost_eq_processStateCost T ℓ X ω (samplePath T x₀ X ω)
      fun t ht ↦ samplePath_apply_of_continuous (hX_cont ω) ⟨t, ht⟩
  have hCm_path : AEMeasurable (pathStateCost T ℓ) (pathLaw T x₀ X Q) :=
    (measurable_pathStateCost T hℓ_meas).aemeasurable
  have hCm_map : AEMeasurable (pathStateCost T ℓ) (Q.map (samplePath T x₀ X)) := by
    rw [pathLaw_def] at hCm_path
    exact hCm_path
  have hCm : AEMeasurable (processStateCost T ℓ X) Q := by
    rw [← hC_comp]
    exact (measurable_pathStateCost T hℓ_meas).comp_aemeasurable hφ.aemeasurable
  have hℓ_int : ∀ᵐ ω ∂(controlledMeasure hwQ T g h u X),
      IntegrableOn (fun s ↦ ℓ s (X s ω)) (Set.Ioc 0 T) nnvolume := by
    refine .of_forall fun ω ↦ ?_
    have hcont_on : ContinuousOn (fun s : ℝ≥0 ↦ ℓ s (X s ω)) (Set.Icc 0 T) := by
      have hcomp : Continuous (fun t : Set.Icc (0 : ℝ≥0) T ↦ ℓ t.1 (X t.1 ω)) :=
        hℓ_cont.comp (continuous_subtype_val.prodMk (hX_cont ω))
      rwa [continuousOn_iff_continuous_domRestrict]
    exact hcont_on.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  let Qstar := gibbsReferenceMeasure lam Q (processStateCost T ℓ X)
  have : IsProbabilityMeasure Qstar :=
    isProbabilityMeasure_gibbsReferenceMeasure hlam hCm
      (.of_forall fun ω ↦ processStateCost_nonneg T ℓ hℓ X ω)
  have hZ_eq : partitionFunction lam (pathLaw T x₀ X Q) (pathStateCost T ℓ) =
      partitionFunction lam Q (processStateCost T ℓ X) := by
    rw [pathLaw_def, partitionFunction_map lam Q hφ hCm_map, hC_comp]
  have hQstar_eq : gibbsReferenceMeasure lam (pathLaw T x₀ X Q) (pathStateCost T ℓ) =
      Qstar.map (samplePath T x₀ X) := by
    rw [pathLaw_def, ← gibbsReferenceMeasure_map lam Q hφ hCm_map, hC_comp]
  have hH_eq : hellingerIntegral α (P.map (samplePath T x₀ X)) (Qstar.map (samplePath T x₀ X)) =
      hellingerIntegral α P Qstar := by
    have : IsProbabilityMeasure (P.map (samplePath T x₀ X)) :=
      ⟨by rw [Measure.map_apply_of_aemeasurable hφ.aemeasurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    have : IsProbabilityMeasure (Qstar.map (samplePath T x₀ X)) :=
      ⟨by rw [Measure.map_apply_of_aemeasurable hφ.aemeasurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    have hPQstar : P ≪ Qstar :=
      (controlledMeasure_absolutelyContinuous hwQ T g h u X).trans
        (absolutelyContinuous_gibbsReferenceMeasure hlam hCm
          (.of_forall fun ω ↦ processStateCost_nonneg T ℓ hℓ X ω))
    have hmap_ac : P.map (samplePath T x₀ X) ≪ Qstar.map (samplePath T x₀ X) :=
      hPQstar.map hφ
    rw [hellingerIntegral_eq_lintegral_rpow_sub_one hmap_ac hα,
      hellingerIntegral_eq_lintegral_rpow_sub_one hPQstar hα,
      lintegral_map' (((Measure.measurable_rnDeriv _ _).pow_const _).aemeasurable) hφ.aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [hPQstar.ae_le (hemb.rnDeriv_map P Qstar)] with ω hω
    rw [hω]
  have hrenyi_eq : renyiDiv (ENNReal.ofReal α) (P.map (samplePath T x₀ X))
      (Qstar.map (samplePath T x₀ X)) = renyiDiv (ENNReal.ofReal α) P Qstar := by
    rw [renyiDiv_ofReal hα hα1, renyiDiv_ofReal hα hα1, hH_eq]
  rw [pathLaw_def, hQstar_eq, hZ_eq, hrenyi_eq]
  exact toReal_renyiDiv_eq_log_Z_add_inv_lam_mul_entropicRiskReal hwQ hwQ_cont hu hℓ hCm hℓ_int
    hlam hα hα1 hfin

/-- **Bidirectional Monotone Objective Equivalence (Risk-Averse and Risk-Seeking Regimes)**:
For any `0 < lam` and `0 < α` (`α ≠ 1`) — covering both the risk-averse regime ($\alpha > 1$,
$\theta = (\alpha - 1)/\lambda > 0$) and the risk-seeking regime ($0 < \alpha < 1$,
$\theta = (\alpha - 1)/\lambda < 0$) — and any two admissible Novikov controls `u₁, u₂` with
finite Rényi objectives,
$$D_\alpha(P_{u_1} \parallel Q^\ast) \le D_\alpha(P_{u_2} \parallel Q^\ast) \iff
  J_\theta(\tilde{P}_{\alpha u_1}) \le J_\theta(\tilde{P}_{\alpha u_2}).$$ -/
theorem renyiDiv_le_iff_entropicRiskReal_le
    (hwQ : IsFilteredIndepPreBrownian ℱ wQ Q)
    (hwQ_cont : ∀ j : Fin r, ∀ᵐ ω ∂Q, Continuous (fun t ↦ wQ j t ω)) {T : ℝ≥0}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    {u₁ u₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hu₁ : IsNovikovControl ℱ Q T g h u₁ X) (hu₂ : IsNovikovControl ℱ Q T g h u₂ X)
    {ℓ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : ∀ t x, 0 ≤ ℓ t x)
    (hCm : AEMeasurable (processStateCost T ℓ X) Q)
    (hℓ_int₁ : ∀ᵐ ω ∂(controlledMeasure hwQ T g h u₁ X),
      IntegrableOn (fun s ↦ ℓ s (X s ω)) (Set.Ioc 0 T) nnvolume)
    (hℓ_int₂ : ∀ᵐ ω ∂(controlledMeasure hwQ T g h u₂ X),
      IntegrableOn (fun s ↦ ℓ s (X s ω)) (Set.Ioc 0 T) nnvolume)
    {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) (hα1 : α ≠ 1)
    (hfin₁ : renyiDiv (ENNReal.ofReal α) (controlledMeasure hwQ T g h u₁ X)
      (gibbsReferenceMeasure lam Q (processStateCost T ℓ X)) ≠ ∞)
    (hfin₂ : renyiDiv (ENNReal.ofReal α) (controlledMeasure hwQ T g h u₂ X)
      (gibbsReferenceMeasure lam Q (processStateCost T ℓ X)) ≠ ∞) :
    renyiDiv (ENNReal.ofReal α) (controlledMeasure hwQ T g h u₁ X)
        (gibbsReferenceMeasure lam Q (processStateCost T ℓ X)) ≤
      renyiDiv (ENNReal.ofReal α) (controlledMeasure hwQ T g h u₂ X)
        (gibbsReferenceMeasure lam Q (processStateCost T ℓ X)) ↔
      entropicRiskReal (riskSensitivity lam α)
        (tiltedControlledMeasure hwQ hwQ_cont hu₁ α)
        (totalControlCost T ℓ (noiseControlWeight lam α g h) X (fun s ω ↦ α • u₁ s ω)) ≤
      entropicRiskReal (riskSensitivity lam α)
        (tiltedControlledMeasure hwQ hwQ_cont hu₂ α)
        (totalControlCost T ℓ (noiseControlWeight lam α g h) X (fun s ω ↦ α • u₂ s ω)) := by
  rw [← ENNReal.toReal_le_toReal hfin₁ hfin₂,
    toReal_renyiDiv_eq_log_Z_add_inv_lam_mul_entropicRiskReal hwQ hwQ_cont hu₁ hℓ hCm hℓ_int₁
      hlam hα hα1 hfin₁,
    toReal_renyiDiv_eq_log_Z_add_inv_lam_mul_entropicRiskReal hwQ hwQ_cont hu₂ hℓ hCm hℓ_int₂
      hlam hα hα1 hfin₂,
    add_le_add_iff_left]
  exact mul_le_mul_iff_of_pos_left (one_div_pos.2 hlam)

/-- **Global Optimality Equivalence (`IsMinOn`) Across Both Risk Regimes**:
Let $U$ be any set of admissible Novikov controls with finite Rényi divergence objectives.
For any $\lambda > 0$ and $\alpha > 0$ with $\alpha \ne 1$ (covering both risk-averse
$\alpha > 1, \theta > 0$ and risk-seeking $0 < \alpha < 1, \theta < 0$),
a control $u^\ast \in U$ minimizes $u \mapsto D_\alpha(P_u \parallel Q^\ast)$ over $U$ if and
only if the scaled control $\tilde{u}^\ast = \alpha u^\ast$ minimizes
$\tilde{u} \mapsto J_\theta(\tilde{P}_{\tilde{u}})$ over the scaled admissible set
$\tilde{U} = \{\alpha u : u \in U\}$. -/
theorem isMinOn_renyiDiv_iff_isMinOn_entropicRiskReal
    (hwQ : IsFilteredIndepPreBrownian ℱ wQ Q)
    (hwQ_cont : ∀ j : Fin r, ∀ᵐ ω ∂Q, Continuous (fun t ↦ wQ j t ω)) {T : ℝ≥0}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {U : Set (ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))}
    (hU : ∀ u ∈ U, IsNovikovControl ℱ Q T g h u X)
    {ℓ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : ∀ t x, 0 ≤ ℓ t x)
    (hCm : AEMeasurable (processStateCost T ℓ X) Q)
    (hℓ_int : ∀ u ∈ U, ∀ᵐ ω ∂(controlledMeasure hwQ T g h u X),
      IntegrableOn (fun s ↦ ℓ s (X s ω)) (Set.Ioc 0 T) nnvolume)
    {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) (hα1 : α ≠ 1)
    (hfin : ∀ u ∈ U, renyiDiv (ENNReal.ofReal α) (controlledMeasure hwQ T g h u X)
      (gibbsReferenceMeasure lam Q (processStateCost T ℓ X)) ≠ ∞)
    {uStar : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} (huStar : uStar ∈ U) :
    IsMinOn (fun u ↦ renyiDiv (ENNReal.ofReal α) (controlledMeasure hwQ T g h u X)
        (gibbsReferenceMeasure lam Q (processStateCost T ℓ X))) U uStar ↔
      ∀ (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (hu : u ∈ U),
        entropicRiskReal (riskSensitivity lam α)
          (tiltedControlledMeasure hwQ hwQ_cont (hU uStar huStar) α)
          (totalControlCost T ℓ (noiseControlWeight lam α g h) X
            (fun s ω ↦ α • uStar s ω)) ≤
        entropicRiskReal (riskSensitivity lam α)
          (tiltedControlledMeasure hwQ hwQ_cont (hU u hu) α)
          (totalControlCost T ℓ (noiseControlWeight lam α g h) X
            (fun s ω ↦ α • u s ω)) := by
  constructor
  · intro hmin u hu
    exact (renyiDiv_le_iff_entropicRiskReal_le hwQ hwQ_cont (hU uStar huStar) (hU u hu)
      hℓ hCm (hℓ_int uStar huStar) (hℓ_int u hu)
      hlam hα hα1 (hfin uStar huStar) (hfin u hu)).1 (hmin hu)
  · intro hmin u hu
    exact (renyiDiv_le_iff_entropicRiskReal_le hwQ hwQ_cont (hU uStar huStar) (hU u hu)
      hℓ hCm (hℓ_int uStar huStar) (hℓ_int u hu)
      hlam hα hα1 (hfin uStar huStar) (hfin u hu)).2 (hmin u hu)

/-- **Inverse Matching Construction (`sec:main_result`, lines 458–467)**:
Given a risk-sensitive control problem with parameters $(\lambda, \theta)$ satisfying $\lambda > 0$,
$1 + \lambda \theta > 0$, $\theta \ne 0$, full-column-rank $g(t, x)$, positive-definite weight
$R(t, x)$, and the covariance-matching relation
$h(t, x) h(t, x)^\top = \frac{\lambda}{1 + \lambda \theta} g(t, x) R(t, x)^{-1} g(t, x)^\top$,
setting $\alpha = 1 + \lambda \theta$ yields $R = \text{noiseControlWeight}\,\lambda\,\alpha\,g\,h$,
$\theta = \text{riskSensitivity}\,\lambda\,\alpha$, and full equivalence with Rényi divergence
minimization of order $\alpha$, recovering the optimal risk-sensitive control via
$\tilde{u}^\ast = \alpha u^\ast$. -/
theorem equivalence_of_inverse_matching
    (hwQ : IsFilteredIndepPreBrownian ℱ wQ Q)
    (hwQ_cont : ∀ j : Fin r, ∀ᵐ ω ∂Q, Continuous (fun t ↦ wQ j t ω)) {T : ℝ≥0}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    {R : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ}
    {lam θ : ℝ} (hlam : 0 < lam) (hθ_ne : θ ≠ 0) (hα_pos : 0 < 1 + lam * θ)
    (hg_inj : ∀ t ∈ Set.Icc (0 : ℝ≥0) T, ∀ x, Function.Injective (g t x).mulVecLin)
    (hR_posDef : ∀ t ∈ Set.Icc (0 : ℝ≥0) T, ∀ x, (R t x).PosDef)
    (hmatch_inv : ∀ t ∈ Set.Icc (0 : ℝ≥0) T, ∀ x,
      h t x * (h t x)ᵀ = (lam / (1 + lam * θ)) • (g t x * (R t x)⁻¹ * (g t x)ᵀ))
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hu : IsNovikovControl ℱ Q T g h u X)
    {ℓ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : ∀ t x, 0 ≤ ℓ t x)
    (hCm : AEMeasurable (processStateCost T ℓ X) Q)
    (hℓ_int : ∀ᵐ ω ∂(controlledMeasure hwQ T g h u X),
      IntegrableOn (fun s ↦ ℓ s (X s ω)) (Set.Ioc 0 T) nnvolume)
    (hfin : renyiDiv (ENNReal.ofReal (riskOrder lam θ)) (controlledMeasure hwQ T g h u X)
      (gibbsReferenceMeasure lam Q (processStateCost T ℓ X)) ≠ ∞) :
    let α := riskOrder lam θ
    α > 0 ∧ α ≠ 1 ∧ riskSensitivity lam α = θ ∧
      (∀ t ∈ Set.Icc (0 : ℝ≥0) T, ∀ x, R t x = noiseControlWeight lam α g h t x) ∧
      IsMatchedFullRankChannel T g h ∧
      (renyiDiv (ENNReal.ofReal α) (controlledMeasure hwQ T g h u X)
        (gibbsReferenceMeasure lam Q (processStateCost T ℓ X))).toReal =
        Real.log (partitionFunction lam Q (processStateCost T ℓ X)) +
          (1 / lam) * entropicRiskReal θ
            (tiltedControlledMeasure hwQ hwQ_cont hu α)
            (totalControlCost T ℓ R X (fun s ω ↦ α • u s ω)) := by
  intro α
  have hα : 0 < α := hα_pos
  have hα1 : α ≠ 1 := by
    simp only [α]
    rw [riskOrder_def]
    intro heq
    have hmul : lam * θ = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | h0
    · exact hlam.ne' h0
    · exact hθ_ne h0
  have hθ_eq : riskSensitivity lam α = θ := by
    simp only [α]
    rw [riskSensitivity_def, riskOrder_def]
    field_simp [hlam.ne']
    ring
  have hR_and_match :
      (∀ t ∈ Set.Icc (0 : ℝ≥0) T, ∀ x, R t x = noiseControlWeight lam α g h t x) ∧
        IsMatchedFullRankChannel T g h := by
    refine ⟨fun t ht x ↦ ?_, fun t ht x ↦ ?_⟩
    · exact (eq_noiseControlWeight_and_matched_of_matching_eq (hg_inj t ht x)
        (hR_posDef t ht x) hlam hα_pos (hmatch_inv t ht x)).2
    · exact ⟨(eq_noiseControlWeight_and_matched_of_matching_eq (hg_inj t ht x)
        (hR_posDef t ht x) hlam hα_pos (hmatch_inv t ht x)).1, hg_inj t ht x⟩
  have hcost_eq :
      totalControlCost T ℓ R X (fun s ω ↦ α • u s ω) =
        totalControlCost T ℓ (noiseControlWeight lam α g h) X (fun s ω ↦ α • u s ω) := by
    ext ω
    rw [totalControlCost_def, totalControlCost_def]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [quadraticRunningCost_def, quadraticRunningCost_def,
      hR_and_match.1 s ⟨bot_le, hs.2⟩ (X s ω)]
  refine ⟨hα, hα1, hθ_eq, hR_and_match.1, hR_and_match.2, ?_⟩
  rw [hcost_eq, ← hθ_eq]
  exact toReal_renyiDiv_eq_log_Z_add_inv_lam_mul_entropicRiskReal hwQ hwQ_cont hu hℓ hCm hℓ_int
    hlam hα hα1 hfin

/-- **KL Control / Risk-Neutral Limit Specialization (`sec:main_result`, lines 469–480)**:
In the limit $\alpha \to 1$ ($\theta \to 0$), Rényi divergence $D_\alpha(P \parallel Q^\ast)$
converges to the Kullback–Leibler divergence $D_{\mathrm{KL}}(P \parallel Q^\ast)$, and with
$R_t = \lambda g_t^\top (h_t h_t^\top)^+ g_t$,
$$D_{\mathrm{KL}}(P \parallel Q^\ast) + (-\log Z) =
  \frac{1}{\lambda} \mathbb{E}^P\!\left[
    \int_0^T \Bigl(\ell(t, X_t) + \frac{1}{2} u_t^\top R_t u_t\Bigr)\,dt\right].$$ -/
theorem klDiv_gibbsReferenceMeasure_eq_riskNeutral
    (hwQ : IsFilteredIndepPreBrownian ℱ wQ Q)
    (hwQ_cont : ∀ j : Fin r, ∀ᵐ ω ∂Q, Continuous (fun t ↦ wQ j t ω)) {T : ℝ≥0}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hu : IsNovikovControl ℱ Q T g h u X)
    {ℓ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : ∀ t x, 0 ≤ ℓ t x)
    (hCm : AEMeasurable (processStateCost T ℓ X) Q)
    (hℓ_int : ∀ᵐ ω ∂(controlledMeasure hwQ T g h u X),
      IntegrableOn (fun s ↦ ℓ s (X s ω)) (Set.Ioc 0 T) nnvolume)
    {lam : ℝ} (hlam : 0 < lam)
    (hCP : Integrable (processStateCost T ℓ X) (controlledMeasure hwQ T g h u X))
    (hBM : ∀ j : Fin r, BrownianIntegrable ℱ (controlledMeasure hwQ T g h u X)
      (controlChannelDrift g h u X j))
    (hQV_int : Integrable (multiItoQuadVar (controlChannelDrift g h u X) T)
      (controlledMeasure hwQ T g h u X)) :
    klDiv (controlledMeasure hwQ T g h u X)
        (gibbsReferenceMeasure lam Q (processStateCost T ℓ X)) +
      ENNReal.ofReal (-Real.log (partitionFunction lam Q (processStateCost T ℓ X))) =
      ENNReal.ofReal ((1 / lam) *
        ∫ ω, totalControlCost T ℓ (noiseControlWeight lam 1 g h) X u ω ∂
          (controlledMeasure hwQ T g h u X)) := by
  have := hwQ.isProbabilityMeasure
  have hu1 := ((isNovikovControl_def _ _ _ _ _ _ _).mp hu).1
  let P := controlledMeasure hwQ T g h u X
  have : IsProbabilityMeasure P := isProbabilityMeasure_controlledMeasure hwQ hwQ_cont hu
  have hPQ : P ≪ Q := controlledMeasure_absolutelyContinuous hwQ T g h u X
  have hC0 : 0 ≤ᵐ[Q] processStateCost T ℓ X :=
    .of_forall fun ω ↦ processStateCost_nonneg T ℓ hℓ X ω
  rw [klDiv_gibbsReferenceMeasure_add_ofReal_neg_log hlam hCm hC0 hCP]
  let γ := controlChannelDrift g h u X
  have hrn_ae : P.rnDeriv Q =ᵐ[Q] fun ω ↦ ENNReal.ofReal (indepStochasticExp hwQ γ T ω) := by
    dsimp [P, γ]
    rw [controlledMeasure_def, girsanovMeasure_def]
    have hmart :=
      hwQ.martingale_indepStochasticExp_min_of_novikov hwQ_cont hu1 hu.novikov_integrable
    have haem : AEMeasurable (indepStochasticExp hwQ (controlChannelDrift g h u X) T) Q := by
      simpa only [min_self] using (hmart.integrable T).aemeasurable
    exact Measure.rnDeriv_withDensity₀ Q haem.ennreal_ofReal
  have hllr_P : llr P Q =ᵐ[P] fun ω ↦
      multiLocalItoIntegral hwQ γ T ω - (1 / 2) * multiItoQuadVar γ T ω := by
    filter_upwards [hPQ.ae_le hrn_ae] with ω hω
    change Real.log ((P.rnDeriv Q ω).toReal) = _
    rw [hω, ENNReal.toReal_ofReal (indepStochasticExp_nonneg hwQ _ T ω),
      indepStochasticExp_eq_exp_multiLocalItoIntegral, Real.log_exp]
  obtain ⟨hwP, hwP_cont⟩ := isFilteredIndepPreBrownian_controlledBrownian hwQ hwQ_cont hu
  have hwP' : IsFilteredIndepPreBrownian ℱ
      (fun j ↦ girsanovDrift (wQ j) (controlChannelDrift g h u X j) T) P := by
    simpa only [controlledBrownian_def] using hwP
  have hdrift := multiLocalItoIntegral_girsanovDrift_ae_eq hwQ hwQ_cont hu1 hPQ hwP' hu1 T
  have hae_γ2 : ∀ᵐ ω ∂P, ∀ j : Fin r,
      IntegrableOn (fun s ↦ γ j s ω ^ 2) (Set.Ioc 0 T) nnvolume := by
    refine hPQ.ae_le ?_
    change ∀ᵐ ω ∂Q, ∀ j : Fin r, IntegrableOn (fun s ↦ γ j s ω ^ 2) (Set.Ioc 0 T) nnvolume
    rw [ae_all_iff]
    intro j
    filter_upwards [(hu1 j).ae_integrableOn_sq] with ω hsqj
    exact hsqj T
  have hllr_P' : llr P Q =ᵐ[P] fun ω ↦
      multiLocalItoIntegral hwP γ T ω + (1 / 2) * multiItoQuadVar γ T ω := by
    filter_upwards [hllr_P, hdrift, hae_γ2] with ω h1 hd h2
    have hP_eq : multiLocalItoIntegral hwP γ T ω =
        multiLocalItoIntegral hwP' (controlChannelDrift g h u X) T ω := by
      dsimp [γ]
      simp only [controlledBrownian_def]
    have hd' : multiLocalItoIntegral hwP γ T ω =
        multiLocalItoIntegral hwQ γ T ω -
          ∑ j, ∫ s in Set.Ioc 0 (min T T), γ j s ω * γ j s ω ∂nnvolume := by
      rw [hP_eq]
      exact hd
    have hsum : (∑ j : Fin r, ∫ s in Set.Ioc 0 (min T T), γ j s ω * γ j s ω ∂nnvolume) =
        multiItoQuadVar γ T ω := by
      rw [min_self, multiItoQuadVar_apply]
      simp_rw [itoQuadVar_apply, sq]
    rw [h1, hd', hsum]
    ring
  have hIto_indist := hwP.multiLocalItoIntegral_eq_indepMultiIto_indist hwP_cont hBM
  have hIto_int : Integrable (multiLocalItoIntegral hwP γ T) P := by
    refine (MemLp.integrable one_le_two (hwP.memLp_indepMultiIto hwP_cont hBM T)).congr ?_
    filter_upwards [hIto_indist] with ω hω
    exact (hω T).symm
  have hIto_mean : ∫ ω, multiLocalItoIntegral hwP γ T ω ∂P = 0 := by
    rw [integral_congr_ae (by filter_upwards [hIto_indist] with ω hω; exact hω T)]
    exact hwP.integral_indepMultiIto_eq_zero hwP_cont hBM T
  have hllr_int : Integrable (llr P Q) P :=
    (hIto_int.add (hQV_int.const_mul (1 / 2))).congr (hllr_P'.mono fun _ h ↦ h.symm)
  have hkl_eq : klDiv P Q = ENNReal.ofReal ((1 / 2) * ∫ ω, multiItoQuadVar γ T ω ∂P) := by
    rw [klDiv_of_ac_of_integrable hPQ hllr_int, integral_congr_ae hllr_P',
      integral_add hIto_int (hQV_int.const_mul (1 / 2)), hIto_mean, zero_add,
      integral_const_mul]
    simp only [one_div, multiItoQuadVar_apply, itoQuadVar_apply, sq, Measure.real_def,
      measure_univ, ENNReal.toReal_one]
    dsimp [γ]
    ring_nf
  have hqv_quad_ae : multiItoQuadVar γ T =ᵐ[P] fun ω ↦
      ∫ s in Set.Ioc 0 T,
        ((u s ω).ofLp ⬝ᵥ (noiseControlWeight lam 1 g h s (X s ω) *ᵥ (u s ω).ofLp)) * (1 / lam)
        ∂nnvolume := by
    filter_upwards [hPQ.ae_le (multiItoQuadVar_controlChannelDrift_ae_eq (T := T) hu1)] with ω hω
    rw [hω]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    rw [quad_channelDrift_eq_norm_sq, norm_channelDrift_sq_dotProduct one_ne_zero hlam.ne']
    simp only [one_smul]
    field_simp [hlam.ne']
  have hquad_int_P : Integrable (fun ω ↦
      ∫ s in Set.Ioc 0 T, (1 / 2 : ℝ) *
        ((u s ω).ofLp ⬝ᵥ (noiseControlWeight lam 1 g h s (X s ω) *ᵥ (u s ω).ofLp))
        ∂nnvolume) P := by
    refine ((hQV_int.const_mul (lam / 2)).congr ?_)
    filter_upwards [hqv_quad_ae] with ω hω
    rw [hω, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    field_simp [hlam.ne']
  have htot_eq :
      (1 / 2 : ℝ) * ∫ ω, multiItoQuadVar γ T ω ∂P + (1 / lam) * ∫ ω, processStateCost T ℓ X ω ∂P =
        (1 / lam) * ∫ ω, totalControlCost T ℓ (noiseControlWeight lam 1 g h) X u ω ∂P := by
    have h1 : (1 / 2 : ℝ) * ∫ ω, multiItoQuadVar γ T ω ∂P =
        (1 / lam) * ∫ ω, (∫ s in Set.Ioc 0 T, (1 / 2 : ℝ) *
          ((u s ω).ofLp ⬝ᵥ (noiseControlWeight lam 1 g h s (X s ω) *ᵥ (u s ω).ofLp))
          ∂nnvolume) ∂P := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hqv_quad_ae] with ω hω
      rw [hω, ← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      field_simp [hlam.ne']
    have hcost_pw : ∀ᵐ ω ∂P,
        (∫ s in Set.Ioc 0 T, (1 / 2 : ℝ) *
          ((u s ω).ofLp ⬝ᵥ (noiseControlWeight lam 1 g h s (X s ω) *ᵥ (u s ω).ofLp)) ∂nnvolume) +
        processStateCost T ℓ X ω =
        totalControlCost T ℓ (noiseControlWeight lam 1 g h) X u ω := by
      filter_upwards [hae_γ2, hℓ_int] with ω hγ2ω hℓω
      have hint_γ_sum : IntegrableOn
          (fun s ↦ ‖channelDrift g h s (X s ω) (u s ω)‖ ^ 2) (Set.Ioc 0 T) nnvolume := by
        have hs : IntegrableOn
            (fun s ↦ ∑ j : Fin r, γ j s ω ^ 2) (Set.Ioc 0 T) nnvolume :=
          integrableOn_finset_sum_eq Finset.univ fun j _ ↦ hγ2ω j
        exact hs.congr_fun (fun s _ ↦ by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [Real.norm_eq_abs, sq_abs, γ, controlChannelDrift_apply]) measurableSet_Ioc
      have hmul_on : IntegrableOn
          (fun s ↦ (lam / 2) * ‖channelDrift g h s (X s ω) (u s ω)‖ ^ 2)
          (Set.Ioc 0 T) nnvolume :=
        hint_γ_sum.const_mul (lam / 2)
      have hint_quad : IntegrableOn
          (fun s ↦ (1 / 2 : ℝ) *
            ((u s ω).ofLp ⬝ᵥ (noiseControlWeight lam 1 g h s (X s ω) *ᵥ (u s ω).ofLp)))
          (Set.Ioc 0 T) nnvolume :=
        hmul_on.congr_fun
          (fun s _ ↦ by
            dsimp only
            rw [norm_channelDrift_sq_dotProduct one_ne_zero hlam.ne']
            simp only [one_smul]
            field_simp [hlam.ne'])
          measurableSet_Ioc
      rw [processStateCost_def, totalControlCost_def, ← integral_add hint_quad hℓω]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      rw [quadraticRunningCost_eq_dotProduct]
      ring
    rw [h1, ← mul_add, ← integral_add hquad_int_P hCP, integral_congr_ae hcost_pw]
  have hnn1 : 0 ≤ (1 / 2 : ℝ) * ∫ ω, multiItoQuadVar γ T ω ∂P :=
    mul_nonneg (by positivity) (integral_nonneg fun ω ↦ multiItoQuadVar_nonneg γ T ω)
  have hnn2 : 0 ≤ (1 / lam) * ∫ ω, processStateCost T ℓ X ω ∂P :=
    mul_nonneg (by positivity) (integral_nonneg fun ω ↦ processStateCost_nonneg T ℓ hℓ X ω)
  rw [hkl_eq, ← ENNReal.ofReal_add hnn1 hnn2, htot_eq]

end MainEquivalence

/-! ### Section 6: Non-degenerate continuous-time `(n = 2, m = 2, r = 3)` joint witness -/

section ContinuousTimeWitness

private lemma aemeasurable_processStateCost_unit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Q : Measure Ω} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)}
    (hX_meas : ∀ t : ℝ≥0, Measurable (X t))
    (hX_cont : ∀ᵐ ω ∂Q, Continuous (fun t : ℝ≥0 ↦ X t ω)) :
    AEMeasurable (processStateCost 1 (fun _ x ↦ min (‖x‖ ^ 2) 1) X) Q := by
  have hceil_meas : Measurable (fun r : ℝ ↦ Nat.ceil r) :=
    Monotone.measurable fun _ _ hab ↦ Nat.ceil_mono hab
  have hval_meas : Measurable (Subtype.val : ℝ≥0 → ℝ) := continuous_subtype_val.measurable
  let stepApprox : ℕ → Ω → ℝ := fun N ω ↦
    ∫ s in Set.Ioc (0 : ℝ≥0) 1,
      min (‖X (Real.toNNReal ((Nat.ceil ((s : ℝ) * (N + 1)) : ℝ) / (N + 1))) ω‖ ^ 2) 1 ∂nnvolume
  have hstep_meas : ∀ N : ℕ, Measurable (stepApprox N) := by
    intro N
    let grid : Fin (N + 2) → ℝ≥0 := fun k ↦ Real.toNNReal ((k : ℝ) / (N + 1))
    have hsum_eq : stepApprox N = fun ω ↦
        ∑ k : Fin (N + 2),
          (nnvolume {s ∈ Set.Ioc (0 : ℝ≥0) 1 | Nat.ceil ((s : ℝ) * (N + 1)) = k}).toReal *
            min (‖X (grid k) ω‖ ^ 2) 1 := by
      ext ω
      change ∫ s in Set.Ioc (0 : ℝ≥0) 1,
          min (‖X (Real.toNNReal ((Nat.ceil ((s : ℝ) * (N + 1)) : ℝ) / (N + 1))) ω‖ ^ 2) 1
          ∂nnvolume =
        ∑ k : Fin (N + 2),
          (nnvolume {s ∈ Set.Ioc (0 : ℝ≥0) 1 | Nat.ceil ((s : ℝ) * (N + 1)) = k}).toReal *
            min (‖X (grid k) ω‖ ^ 2) 1
      have hpart : ∀ s ∈ Set.Ioc (0 : ℝ≥0) 1,
          min (‖X (Real.toNNReal ((Nat.ceil ((s : ℝ) * (N + 1)) : ℝ) / (N + 1))) ω‖ ^ 2) 1 =
          ∑ k : Fin (N + 2),
            ({s' ∈ Set.Ioc (0 : ℝ≥0) 1 | Nat.ceil ((s' : ℝ) * (N + 1)) = k}).indicator
              (fun _ ↦ min (‖X (grid k) ω‖ ^ 2) 1) s := by
        intro s hs
        have hle : Nat.ceil ((s : ℝ) * (N + 1)) < N + 2 := by
          have h1 : (s : ℝ) * (N + 1) ≤ (N + 1 : ℕ) := by
            have hs1 : (s : ℝ) ≤ 1 := hs.2
            push_cast
            nlinarith
          exact Nat.lt_succ_of_le (Nat.ceil_le.2 h1)
        rw [Finset.sum_eq_single ⟨Nat.ceil ((s : ℝ) * (N + 1)), hle⟩]
        · simp [grid, hs.1, hs.2]
        · intro k _ hk
          have hne : Nat.ceil ((s : ℝ) * (N + 1)) ≠ (k : ℕ) :=
            fun h ↦ hk (Fin.ext h.symm)
          simp [hne]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      have hint_k : ∀ k ∈ (Finset.univ : Finset (Fin (N + 2))),
          IntegrableOn ({s' ∈ Set.Ioc (0 : ℝ≥0) 1 | Nat.ceil ((s' : ℝ) * (N + 1)) = k}.indicator
            (fun _ ↦ min (‖X (grid k) ω‖ ^ 2) 1))
            (Set.Ioc 0 1) nnvolume := by
        intro k _
        have hms : MeasurableSet {s' ∈ Set.Ioc (0 : ℝ≥0) 1 | Nat.ceil ((s' : ℝ) * (N + 1)) = k} :=
          measurableSet_Ioc.inter
            ((measurableSet_singleton _).preimage (hceil_meas.comp (hval_meas.mul_const _)))
        have hconst_int : IntegrableOn (fun _ : ℝ≥0 ↦ min (‖X (grid k) ω‖ ^ 2) 1)
            (Set.Ioc 0 1) nnvolume :=
          integrableOn_const (hs := by simp [nnvolume_Ioc])
        exact hconst_int.indicator hms
      rw [setIntegral_congr_fun measurableSet_Ioc hpart]
      rw [integral_finset_sum_eq Finset.univ hint_k]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hms : MeasurableSet {s' ∈ Set.Ioc (0 : ℝ≥0) 1 | Nat.ceil ((s' : ℝ) * (N + 1)) = k} :=
        measurableSet_Ioc.inter
          ((measurableSet_singleton _).preimage (hceil_meas.comp (hval_meas.mul_const _)))
      rw [integral_indicator hms, setIntegral_const, Measure.real_def, Measure.restrict_apply hms,
        Set.inter_eq_left.2 (Set.sep_subset (Set.Ioc (0 : ℝ≥0) 1) _), smul_eq_mul]
    rw [hsum_eq]
    refine Finset.measurable_sum Finset.univ fun k _ ↦ Measurable.const_mul ?_ _
    exact ((continuous_norm.pow 2).min continuous_const).measurable.comp (hX_meas (grid k))
  refine aemeasurable_of_tendsto_metrizable_ae atTop (fun N ↦ (hstep_meas N).aemeasurable) ?_
  filter_upwards [hX_cont] with ω hω
  have hfin : IsFiniteMeasure (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) 1)) :=
    ⟨by simp [nnvolume_Ioc]⟩
  rw [processStateCost_def]
  change Tendsto
    (fun N : ℕ ↦ ∫ s in Set.Ioc (0 : ℝ≥0) 1,
      min (‖X (Real.toNNReal ((Nat.ceil ((s : ℝ) * (N + 1)) : ℝ) / (N + 1))) ω‖ ^ 2) 1 ∂nnvolume)
    atTop (𝓝 (∫ s in Set.Ioc (0 : ℝ≥0) 1, min (‖X s ω‖ ^ 2) 1 ∂nnvolume))
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun N ↦ ?_) (integrable_const (1 : ℝ))
    (fun N ↦ Eventually.of_forall fun s ↦ ?_) (Eventually.of_forall fun s ↦ ?_)
  · have hstep_t : Measurable (fun s : ℝ≥0 ↦
        Real.toNNReal ((Nat.ceil ((s : ℝ) * (N + 1)) : ℝ) / (N + 1))) := by
      have h1 : Measurable (fun s : ℝ≥0 ↦ Nat.ceil ((s : ℝ) * (N + 1))) :=
        hceil_meas.comp (hval_meas.mul_const _)
      have h2 : Measurable (fun s : ℝ≥0 ↦ (Nat.ceil ((s : ℝ) * (N + 1)) : ℝ) / (N + 1)) :=
        (measurable_from_top.comp h1).div_const _
      exact continuous_real_toNNReal.measurable.comp h2
    exact (((continuous_norm.pow 2).comp continuous_snd).min continuous_const).measurable.comp
      (measurable_id.prodMk (hω.measurable.comp hstep_t)) |>.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) zero_le_one)]
    exact min_le_right _ _
  · have ht_tend : Tendsto
        (fun N : ℕ ↦ Real.toNNReal ((Nat.ceil ((s : ℝ) * (N + 1)) : ℝ) / (N + 1)))
        atTop (𝓝 s) := by
      have hreal : Tendsto (fun N : ℕ ↦ (Nat.ceil ((s : ℝ) * (N + 1)) : ℝ) / (N + 1))
          atTop (𝓝 (s : ℝ)) := by
        have h1 : ∀ N : ℕ, (s : ℝ) ≤ (Nat.ceil ((s : ℝ) * (N + 1)) : ℝ) / (N + 1) := by
          intro N
          have hN : (0 : ℝ) < N + 1 := by positivity
          rw [le_div_iff₀ hN]
          exact Nat.le_ceil _
        have h2 : ∀ N : ℕ,
            (Nat.ceil ((s : ℝ) * (N + 1)) : ℝ) / (N + 1) ≤ (s : ℝ) + 1 / (N + 1) := by
          intro N
          have hN : (0 : ℝ) < N + 1 := by positivity
          rw [div_le_iff₀ hN, add_mul, one_div_mul_cancel hN.ne']
          exact (Nat.ceil_lt_add_one (by positivity)).le
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa only [add_zero] using
            (tendsto_const_nhds (x := (s : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat) h1 h2
      have hcomp := (continuous_real_toNNReal.tendsto (s : ℝ)).comp hreal
      rw [Real.toNNReal_coe] at hcomp
      exact hcomp
    exact Tendsto.min (Tendsto.pow ((hω.tendsto s).comp ht_tend).norm 2) tendsto_const_nhds

/-- **Concrete Non-Degenerate Continuous-Time Joint Witness (`n = 2, m = 2, r = 3`)**:
On `3`-dimensional glued Wiener space `Ω := Fin 3 → ℕ → C(unitInterval, ℝ)` equipped with
`Q := piGluedWienerMeasure (Fin 3)` and canonical independent filtered Brownian motion
`wQ := piGluedWienerProcess (Fin 3)`, with coupled `2 × 2` input matrix `G₀ := benchmarkG 0 0`,
coupled `2 × 3` noise matrix `H₀ := benchmarkH 0 0`, state cost `ℓ(t, x) = min ‖x‖² 1`,
horizon `T = 1`, and non-zero control `u₀ = WithLp.toLp 2 ![1, -1]`, all standing assumptions
(`IsMatchedFullRankChannel`, `IsUncontrolledDiffusionSol`, `IsNovikovControl`) and the main
Theorem 1 equivalence hold jointly for both risk-averse (`α = 2`, `θ = 1`) and risk-seeking
(`α = 1 / 2`, `θ = -1 / 2`) regimes. -/
theorem exists_continuousTime_riskSensitive_renyi_witness :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω) (Q : Measure Ω)
      (ℱ : Filtration ℝ≥0 mΩ) (wQ : Fin 3 → ℝ≥0 → Ω → ℝ)
      (hwQ : IsFilteredIndepPreBrownian ℱ wQ Q)
      (hwQ_cont : ∀ j : Fin 3, ∀ᵐ ω ∂Q, Continuous (fun t ↦ wQ j t ω))
      (g : ℝ≥0 → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (h : ℝ≥0 → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 3) ℝ)
      (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2))
      (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2))
      (hu : IsNovikovControl ℱ Q 1 g h u X),
      IsMatchedFullRankChannel 1 g h ∧
      IsUncontrolledDiffusionSol ℱ wQ Q 1 0 0 h X ∧
      (∀ α : ℝ, 0 < α → α ≠ 1 →
        (renyiDiv (ENNReal.ofReal α) (controlledMeasure hwQ 1 g h u X)
          (gibbsReferenceMeasure 1 Q
            (processStateCost 1 (fun _ x ↦ min (‖x‖ ^ 2) 1) X))).toReal =
          Real.log (partitionFunction 1 Q
            (processStateCost 1 (fun _ x ↦ min (‖x‖ ^ 2) 1) X)) +
            (1 / (1 : ℝ)) *
              entropicRiskReal (riskSensitivity 1 α)
                (tiltedControlledMeasure hwQ hwQ_cont hu α)
                (totalControlCost 1 (fun _ x ↦ min (‖x‖ ^ 2) 1)
                  (noiseControlWeight 1 α g h) X (fun s ω ↦ α • u s ω))) := by
  let Ω := Fin 3 → ℕ → C(unitInterval, ℝ)
  have hnt : Nontrivial Ω := inferInstance
  let Q : Measure Ω := piGluedWienerMeasure (Fin 3)
  let wQ : Fin 3 → ℝ≥0 → Ω → ℝ := piGluedWienerProcess (Fin 3)
  let ℱ := Filtration.natural (fun t ω (j : Fin 3) ↦ wQ j t ω) fun t ↦
    (Measurable.of_eval fun j ↦
      (measurable_gluedWienerProcess t).comp (measurable_pi_apply j)).stronglyMeasurable
  have hwQ : IsFilteredIndepPreBrownian ℱ wQ Q :=
    isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 3)
  have hwQ_cont : ∀ j : Fin 3, ∀ᵐ ω ∂Q, Continuous (fun t ↦ wQ j t ω) :=
    (isIndepBrownian_piGluedWienerProcess (Fin 3)).ae_continuous
  have : IsProbabilityMeasure Q := hwQ.isProbabilityMeasure
  let g : ℝ≥0 → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ _ ↦ benchmarkG 0 0
  let h : ℝ≥0 → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 3) ℝ :=
    fun _ _ ↦ benchmarkH 0 0
  let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  let u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ u₀
  let X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) := fun t ω ↦
    WithLp.toLp 2 fun i : Fin 2 ↦
      multiLocalItoIntegral hwQ (fun j _ _ ↦ benchmarkH 0 0 i j) t ω
  have hmatch : IsMatchedFullRankChannel 1 g h := by
    intro t _ x
    exact isMatchedFullRankChannel_benchmark 1 0 ⟨le_rfl, zero_le_one⟩ 0
  have hh_loc : ∀ (i : Fin 2) (j : Fin 3),
      LocallyBrownianIntegrable ℱ Q (fun s ω ↦ h s (X s ω) i j) :=
    fun i j ↦ (locallyBrownianIntegrable_const_iff (ℱ := ℱ) (P := Q)).mpr stronglyMeasurable_const
  have hsol : IsUncontrolledDiffusionSol ℱ wQ Q 1 0 0 h X := by
    rw [isUncontrolledDiffusionSol_iff]
    refine ⟨hwQ, hwQ_cont, fun i ↦ .of_forall fun _ ↦ ?_, hh_loc, fun i t _ ↦ .of_forall fun ω ↦ ?_⟩
    · simp
    · simp [X, h]
  have hu : IsNovikovControl ℱ Q 1 g h u X := by
    rw [isNovikovControl_def]
    refine ⟨fun j ↦ ?_, fun k _ ↦ ?_⟩
    · rw [controlChannelDrift_def]
      dsimp only
      have hconst : (fun s ω ↦ (channelDrift g h s (X s ω) (u s ω)).ofLp j) =
          fun _ (_ : Ω) ↦ ((channelDrift g h 0 0 u₀).ofLp j) := by
        ext s ω
        simp [g, h, u]
      rw [hconst]
      exact locallyBrownianIntegrable_const_iff.mpr stronglyMeasurable_const
    · exact integrable_const (Real.exp ((k / 2) * ∫ s in Set.Ioc (0 : ℝ≥0) 1,
        ((u₀.ofLp ⬝ᵥ (((g 0 0)ᵀ * (h 0 0 * (h 0 0)ᵀ).pinv * g 0 0) *ᵥ u₀.ofLp))) ∂nnvolume))
  have hu1 := ((isNovikovControl_def _ _ _ _ _ _ _).mp hu).1
  refine ⟨Ω, hnt, inferInstance, Q, ℱ, wQ, hwQ, hwQ_cont, g, h, u, X, hu, hmatch, hsol, ?_⟩
  intro α hα hα1
  let ℓ : ℝ≥0 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ min (‖x‖ ^ 2) 1
  have hℓ : ∀ t x, 0 ≤ ℓ t x := fun t x ↦ le_min (sq_nonneg _) zero_le_one
  have hX_meas : ∀ t : ℝ≥0, Measurable (X t) := by
    intro t
    refine (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp (Measurable.of_eval fun i : Fin 2 ↦ ?_)
    exact ((hwQ.isStronglyPredictable_multiLocalItoIntegral _).stronglyAdapted t).measurable.mono
      (ℱ.le t) le_rfl
  have hX_cont : ∀ᵐ ω ∂Q, Continuous (fun t : ℝ≥0 ↦ X t ω) := by
    have hae : ∀ᵐ ω ∂Q, ∀ i : Fin 2, Continuous (fun t : ℝ≥0 ↦
        multiLocalItoIntegral hwQ (fun j _ _ ↦ benchmarkH 0 0 i j) t ω) := by
      rw [ae_all_iff]
      intro i
      exact hwQ.ae_continuous_multiLocalItoIntegral hwQ_cont fun j ↦
        (locallyBrownianIntegrable_const_iff (ℱ := ℱ) (P := Q)).mpr stronglyMeasurable_const
    filter_upwards [hae] with ω hω
    exact (PiLp.continuous_toLp 2 fun _ : Fin 2 ↦ ℝ).comp (continuous_pi fun i ↦ hω i)
  have hCm : AEMeasurable (processStateCost 1 ℓ X) Q :=
    aemeasurable_processStateCost_unit hX_meas hX_cont
  have hC0 : 0 ≤ᵐ[Q] processStateCost 1 ℓ X :=
    .of_forall fun ω ↦ processStateCost_nonneg 1 ℓ hℓ X ω
  have hC_le_one : ∀ ω : Ω, processStateCost 1 ℓ X ω ≤ 1 := by
    intro ω
    rw [processStateCost_def]
    by_cases hint : IntegrableOn (fun s ↦ ℓ s (X s ω)) (Set.Ioc (0 : ℝ≥0) 1) nnvolume
    · calc ∫ s in Set.Ioc (0 : ℝ≥0) 1, ℓ s (X s ω) ∂nnvolume
          ≤ ∫ _ in Set.Ioc (0 : ℝ≥0) 1, (1 : ℝ) ∂nnvolume :=
            setIntegral_mono_on hint (integrableOn_const (hs := by simp [nnvolume_Ioc]))
              measurableSet_Ioc fun s _ ↦ min_le_right _ _
        _ = 1 := by rw [setIntegral_const]; simp [Measure.real, nnvolume_Ioc]
    · rw [integral_undef hint]
      exact zero_le_one
  let P := controlledMeasure hwQ 1 g h u X
  have : IsProbabilityMeasure P := isProbabilityMeasure_controlledMeasure hwQ hwQ_cont hu
  have hPQ : P ≪ Q := controlledMeasure_absolutelyContinuous hwQ 1 g h u X
  let Qstar := gibbsReferenceMeasure 1 Q (processStateCost 1 ℓ X)
  have : IsProbabilityMeasure Qstar :=
    isProbabilityMeasure_gibbsReferenceMeasure zero_lt_one hCm hC0
  have hPQstar : P ≪ Qstar :=
    hPQ.trans (absolutelyContinuous_gibbsReferenceMeasure zero_lt_one hCm hC0)
  have hfin : renyiDiv (ENNReal.ofReal α) P Qstar ≠ ∞ := by
    rw [renyiDiv_gibbsReferenceMeasure_eq hPQ zero_lt_one hCm hC0 hα hα1]
    have hZ := partitionFunction_pos_and_le_one zero_lt_one hCm hC0
    have hZpow_pos : 0 < partitionFunction 1 Q (processStateCost 1 ℓ X) ^ (α - 1) :=
      Real.rpow_pos_of_pos hZ.1 _
    have hZpow_ne0 :
        ENNReal.ofReal (partitionFunction 1 Q (processStateCost 1 ℓ X) ^ (α - 1)) ≠ 0 :=
      (ENNReal.ofReal_pos.2 hZpow_pos).ne'
    have hH_pos : 0 < hellingerIntegral α P Qstar := by
      rw [hellingerIntegral_eq_lintegral_rpow_sub_one hPQstar hα, pos_iff_ne_zero]
      intro h0
      rw [lintegral_eq_zero_iff' (((Measure.measurable_rnDeriv P Qstar).pow_const _).aemeasurable)]
        at h0
      have hld : P.HaveLebesgueDecomposition Qstar :=
        Measure.haveLebesgueDecomposition_of_sigmaFinite P Qstar
      have h0' : (fun _ : Ω ↦ (1 : ℝ≥0∞)) =ᵐ[P] 0 := by
        filter_upwards [h0, hPQstar.ae_le (Measure.rnDeriv_lt_top P Qstar),
          Measure.rnDeriv_pos hPQstar] with ω hω htop hpos
        have hrp : P.rnDeriv Qstar ω ^ (α - 1) ≠ 0 :=
          (ENNReal.rpow_pos hpos htop.ne).ne'
        exact absurd hω hrp
      have h1 : P Set.univ = 0 := by
        have := lintegral_congr_ae h0'
        simp at this
      exact absurd h1 (by simp)
    rw [hellingerIntegral_gibbsReferenceMeasure_eq hPQ zero_lt_one hCm hC0 hα] at hH_pos
    have hI_ne0 : ∫⁻ ω, P.rnDeriv Q ω ^ (α - 1) *
        ENNReal.ofReal (Real.exp (((α - 1) / 1) * processStateCost 1 ℓ X ω)) ∂P ≠ 0 :=
      fun h0 ↦ hH_pos.ne' (by rw [h0, mul_zero])
    have huα : IsNovikovControl ℱ Q 1 g h (fun s ω ↦ α • u s ω) X := hu.smul α
    have huα1 := ((isNovikovControl_def _ _ _ _ _ _ _).mp huα).1
    have hmartα := hwQ.martingale_indepStochasticExp_min_of_novikov hwQ_cont huα1
      huα.novikov_integrable
    have hMα_int : Integrable (indepStochasticExp hwQ
        (controlChannelDrift g h (fun s ω ↦ α • u s ω) X) 1) Q := by
      simpa only [min_self] using hmartα.integrable 1
    have hrpow := indepStochasticExp_rpow_indist hwQ hwQ_cont hu1 α
    have hrnQ := rnDeriv_controlledMeasure_toReal_ae hwQ hwQ_cont hu
    have hqv_const : ∃ C₀ : ℝ, ∀ ω : Ω,
        multiItoQuadVar (controlChannelDrift g h u X) 1 ω = C₀ := by
      refine ⟨∑ j : Fin 3, ((channelDrift g h 0 0 u₀).ofLp j) ^ 2, fun ω ↦ ?_⟩
      rw [multiItoQuadVar_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [itoQuadVar_apply]
      have hconst : (fun s : ℝ≥0 ↦ controlChannelDrift g h u X j s ω ^ 2) =
          fun _ ↦ ((channelDrift g h 0 0 u₀).ofLp j) ^ 2 := by
        ext s
        simp [controlChannelDrift_apply, g, h, u]
      rw [hconst, setIntegral_const]
      simp [Measure.real, nnvolume_Ioc]
    obtain ⟨C₀, hC₀⟩ := hqv_const
    have hdom_int : Integrable (fun ω ↦
        indepStochasticExp hwQ (controlChannelDrift g h (fun s ω' ↦ α • u s ω') X) 1 ω *
          Real.exp (((α * (α - 1)) / 2) *
            multiItoQuadVar (controlChannelDrift g h u X) 1 ω + |α - 1|)) Q := by
      refine (hMα_int.mul_const (Real.exp (((α * (α - 1)) / 2) * C₀ + |α - 1|))).congr
        (.of_forall fun ω ↦ ?_)
      dsimp only
      rw [hC₀ ω]
    have hbound_int : Integrable (fun ω ↦
        indepStochasticExp hwQ (controlChannelDrift g h u X) 1 ω ^ α *
          Real.exp (((α - 1) / 1) * processStateCost 1 ℓ X ω)) Q := by
      refine hdom_int.mono' (((hMα_int.aemeasurable.const_mul
          (Real.exp (((α * (α - 1)) / 2) * C₀))).congr ?_).mul
        (Real.measurable_exp.comp_aemeasurable (hCm.const_mul _))).aestronglyMeasurable ?_
      · filter_upwards [hrpow] with ω hω
        have hω1 := hω 1
        have hsm : (fun i s ω' ↦ α * controlChannelDrift g h u X i s ω') =
            controlChannelDrift g h (fun s ω' ↦ α • u s ω') X :=
          (controlChannelDrift_smul g h α u X).symm
        rw [hsm] at hω1
        rw [hω1, hC₀ ω]
        ring
      · filter_upwards [hrpow] with ω hω
        have hω1 := hω 1
        have hsm : (fun i s ω' ↦ α * controlChannelDrift g h u X i s ω') =
            controlChannelDrift g h (fun s ω' ↦ α • u s ω') X :=
          (controlChannelDrift_smul g h α u X).symm
        rw [hsm] at hω1
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
          (Real.rpow_nonneg (indepStochasticExp_nonneg hwQ _ 1 ω) _) (Real.exp_pos _).le), hω1,
          mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
          (indepStochasticExp_nonneg hwQ _ 1 ω)
        have h1 : ((α - 1) / 1) * processStateCost 1 ℓ X ω ≤ |α - 1| := by
          rw [div_one]
          calc (α - 1) * processStateCost 1 ℓ X ω
              ≤ |α - 1| * processStateCost 1 ℓ X ω :=
                mul_le_mul_of_nonneg_right (le_abs_self _) (processStateCost_nonneg 1 ℓ hℓ X ω)
            _ ≤ |α - 1| * 1 := mul_le_mul_of_nonneg_left (hC_le_one ω) (abs_nonneg _)
            _ = |α - 1| := mul_one _
        linarith
    have hI_lt_top : ∫⁻ ω, P.rnDeriv Q ω ^ (α - 1) *
        ENNReal.ofReal (Real.exp (((α - 1) / 1) * processStateCost 1 ℓ X ω)) ∂P < ∞ := by
      have haeP : (fun ω ↦ P.rnDeriv Q ω ^ (α - 1) *
          ENNReal.ofReal (Real.exp (((α - 1) / 1) * processStateCost 1 ℓ X ω))) =ᵐ[P]
          fun ω ↦
            ENNReal.ofReal (indepStochasticExp hwQ (controlChannelDrift g h u X) 1 ω ^ (α - 1) *
              Real.exp (((α - 1) / 1) * processStateCost 1 ℓ X ω)) := by
        filter_upwards [hPQ.ae_le (Measure.rnDeriv_lt_top P Q), hPQ.ae_le hrnQ] with ω htop h2
        have hpos : 0 < P.rnDeriv Q ω := by
          by_contra h0
          rw [not_lt, nonpos_iff_eq_zero] at h0
          have hM0 : indepStochasticExp hwQ (controlChannelDrift g h u X) 1 ω = 0 := by
            rw [← h2, h0, ENNReal.toReal_zero]
          exact (indepStochasticExp_pos hwQ _ 1 ω).ne' hM0
        rw [← ENNReal.ofReal_toReal htop.ne,
          ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos hpos.ne' htop.ne),
          h2, ← ENNReal.ofReal_mul (Real.rpow_nonneg (indepStochasticExp_nonneg hwQ _ 1 ω) _)]
      rw [lintegral_congr_ae haeP]
      have hP_def : P = Q.withDensity (fun ω ↦
          ENNReal.ofReal (indepStochasticExp hwQ (controlChannelDrift g h u X) 1 ω)) := by
        change controlledMeasure hwQ 1 g h u X = _
        rw [controlledMeasure_def, girsanovMeasure_def]
      rw [hP_def, lintegral_withDensity_eq_lintegral_mul₀
        (by
          have hmart1 := hwQ.martingale_indepStochasticExp_min_of_novikov hwQ_cont hu1
            hu.novikov_integrable
          have haem1 : AEMeasurable (indepStochasticExp hwQ (controlChannelDrift g h u X) 1) Q := by
            simpa only [min_self] using (hmart1.integrable 1).aemeasurable
          exact haem1.ennreal_ofReal)
        (by
          have hmart1 := hwQ.martingale_indepStochasticExp_min_of_novikov hwQ_cont hu1
            hu.novikov_integrable
          have haem1 : AEMeasurable (indepStochasticExp hwQ (controlChannelDrift g h u X) 1) Q := by
            simpa only [min_self] using (hmart1.integrable 1).aemeasurable
          exact (((haem1.pow_const _).mul
            (Real.measurable_exp.comp_aemeasurable (hCm.const_mul _))).ennreal_ofReal))]
      simp only [Pi.mul_apply]
      have haeQ : (fun ω ↦
          ENNReal.ofReal (indepStochasticExp hwQ (controlChannelDrift g h u X) 1 ω) *
            ENNReal.ofReal (indepStochasticExp hwQ (controlChannelDrift g h u X) 1 ω ^ (α - 1) *
              Real.exp (((α - 1) / 1) * processStateCost 1 ℓ X ω))) =ᵐ[Q]
          fun ω ↦ ENNReal.ofReal (indepStochasticExp hwQ (controlChannelDrift g h u X) 1 ω ^ α *
            Real.exp (((α - 1) / 1) * processStateCost 1 ℓ X ω)) := by
        filter_upwards with ω
        have hpos := indepStochasticExp_pos hwQ (controlChannelDrift g h u X) 1 ω
        rw [← ENNReal.ofReal_mul hpos.le]
        congr 1
        have hrpow_add : indepStochasticExp hwQ (controlChannelDrift g h u X) 1 ω *
            indepStochasticExp hwQ (controlChannelDrift g h u X) 1 ω ^ (α - 1) =
            indepStochasticExp hwQ (controlChannelDrift g h u X) 1 ω ^ α := by
          conv_lhs =>
            arg 1
            rw [← Real.rpow_one (indepStochasticExp hwQ (controlChannelDrift g h u X) 1 ω)]
          rw [← Real.rpow_add hpos]
          ring_nf
        calc indepStochasticExp hwQ (controlChannelDrift g h u X) 1 ω *
              (indepStochasticExp hwQ (controlChannelDrift g h u X) 1 ω ^ (α - 1) *
                Real.exp (((α - 1) / 1) * processStateCost 1 ℓ X ω))
            = (indepStochasticExp hwQ (controlChannelDrift g h u X) 1 ω *
                indepStochasticExp hwQ (controlChannelDrift g h u X) 1 ω ^ (α - 1)) *
                Real.exp (((α - 1) / 1) * processStateCost 1 ℓ X ω) := by ring
          _ = indepStochasticExp hwQ (controlChannelDrift g h u X) 1 ω ^ α *
                Real.exp (((α - 1) / 1) * processStateCost 1 ℓ X ω) := by rw [hrpow_add]
      rw [lintegral_congr_ae haeQ]
      exact hbound_int.lintegral_lt_top
    have hI_real : ∫⁻ ω, P.rnDeriv Q ω ^ (α - 1) *
        ENNReal.ofReal (Real.exp (((α - 1) / 1) * processStateCost 1 ℓ X ω)) ∂P ≠ ∞ :=
      hI_lt_top.ne
    have hprod_ne0 : ENNReal.ofReal (partitionFunction 1 Q (processStateCost 1 ℓ X) ^ (α - 1)) *
        ∫⁻ ω, P.rnDeriv Q ω ^ (α - 1) *
          ENNReal.ofReal (Real.exp (((α - 1) / 1) * processStateCost 1 ℓ X ω)) ∂P ≠ 0 :=
      mul_ne_zero hZpow_ne0 hI_ne0
    have hprod_ne_top : ENNReal.ofReal (partitionFunction 1 Q (processStateCost 1 ℓ X) ^ (α - 1)) *
        ∫⁻ ω, P.rnDeriv Q ω ^ (α - 1) *
          ENNReal.ofReal (Real.exp (((α - 1) / 1) * processStateCost 1 ℓ X ω)) ∂P ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI_real
    have hlog_eq : ENNReal.log (ENNReal.ofReal
        (partitionFunction 1 Q (processStateCost 1 ℓ X) ^ (α - 1)) *
        ∫⁻ ω, P.rnDeriv Q ω ^ (α - 1) *
          ENNReal.ofReal (Real.exp (((α - 1) / 1) * processStateCost 1 ℓ X ω)) ∂P) =
        ((Real.log ((ENNReal.ofReal
          (partitionFunction 1 Q (processStateCost 1 ℓ X) ^ (α - 1)) *
          ∫⁻ ω, P.rnDeriv Q ω ^ (α - 1) *
            ENNReal.ofReal (Real.exp (((α - 1) / 1) * processStateCost 1 ℓ X ω)) ∂P).toReal) : ℝ) :
          EReal) := by
      have hpos_prod : 0 < (ENNReal.ofReal
          (partitionFunction 1 Q (processStateCost 1 ℓ X) ^ (α - 1)) *
          ∫⁻ ω, P.rnDeriv Q ω ^ (α - 1) *
            ENNReal.ofReal (Real.exp (((α - 1) / 1) * processStateCost 1 ℓ X ω)) ∂P).toReal :=
        ENNReal.toReal_pos hprod_ne0 hprod_ne_top
      rw [← ENNReal.log_ofReal_of_pos hpos_prod, ENNReal.ofReal_toReal hprod_ne_top]
    rw [hlog_eq, ← EReal.coe_mul, EReal.real_coe_toENNReal]
    exact ENNReal.ofReal_ne_top
  have hℓ_int : ∀ᵐ ω ∂(controlledMeasure hwQ 1 g h u X),
      IntegrableOn (fun s ↦ ℓ s (X s ω)) (Set.Ioc 0 1) nnvolume := by
    filter_upwards [hPQ.ae_le hX_cont] with ω hω
    have hcont : Continuous (fun s : ℝ≥0 ↦ ℓ s (X s ω)) :=
      ((continuous_norm.pow 2).min continuous_const).comp hω
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  exact toReal_renyiDiv_eq_log_Z_add_inv_lam_mul_entropicRiskReal hwQ hwQ_cont hu hℓ hCm hℓ_int
    zero_lt_one hα hα1 hfin

end ContinuousTimeWitness

end Papers.arxiv_2609_07045
