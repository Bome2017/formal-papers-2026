module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Selim Gatti, "Assessing model calibration
   with boosting trees", arXiv:2606.08084v2, https://arxiv.org/abs/2606.08084. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08084.ConditionalTests
public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Mathlib.Probability.Distributions.Poisson.Basic
public import PaperLib.Statistics.IsotonicRegression.Basic
public import PaperLib.Statistics.IsotonicRegression.Pava

import Papers.arxiv_2606_08084.Calibration
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Sections 3.4 & 4.1–4.5 Theory: Poisson Frequency, Deviance, Interpolation, and Recalibration

Formalization of Section 3.4 (mean-space piecewise-linear interpolation) and Sections 4.1–4.5
theoretical constructions of Selim Gatti, *Assessing model calibration with boosting trees*
(`arXiv:2606.08084v2`, 2026), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`): dataset splits (`§4.1–4.2`), Poisson claim model, exposure-weighted calibration
equivalence, non-degenerate Poisson-exposure witness, exposure-weighted Studentized CLTs, and
Poisson deviance loss (`§4.2`), homogeneous mean (`§4.2`), empirical averages and mean-space
piecewise linear interpolation (`§3.4`, `§4.4`), isotonic recalibration and step extension
(`§4.4`), and convex blends (`§4.5`, `Eq. (eq delta)`).

## Formalization notes

See `Papers.arxiv_2606_08084.ErrataCounterexamples` and `Papers/arxiv_2606_08084/README.md`
(`## Formalization Notes`) for the standard-Lean-axioms counterexamples and sharp repairs
concerning `rem theory cal` (`Manuscript.tex:650-653`, constant test-function sign dependence) and
`sec considered models` (`Manuscript.tex:885`, insufficiency of `IndepFun v X P` for unweighted
calibration, repaired here in `isExposureCalibrated_iff_isCalibrated_of_poisson_condDistrib` and in
`ErrataCounterexamples.lean`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2606_08084

/-! ### Poisson claim frequency model and exposure-weighted calibration -/

section PoissonClaimModel

/-- For rate `r ≥ 0` and exposure `v > 0`, `𝔼[N / v] = r` under `N ~ Poi(r * v)` (`§4.2`). -/
theorem poisson_claim_expectation {r v : ℝ} (hr : 0 ≤ r) (hv : 0 < v) :
    ∫ n : ℕ, ((n : ℝ) / v) ∂(poissonMeasure (r * v).toNNReal) = r := by
  rw [integral_div, TauCeti.Probability.integral_natCast_poissonMeasure,
    Real.coe_toNNReal _ (mul_nonneg hr hv.le)]
  exact mul_div_cancel_right₀ r hv.ne'

/-- Conditional expectation bridge: if `condDistrib N (X, v) P (X ω, v ω)` equals
`poissonMeasure (μstar (X ω) * v ω).toNNReal` `P`-a.s., then `𝔼[N | X, v] = μstar(X) * v` a.s. -/
theorem condExp_natCast_of_condDistrib_eq_poisson
    {Ω 𝓧 : Type*} [mΩ : MeasurableSpace Ω] [m𝓧 : MeasurableSpace 𝓧]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝓧} {v : Ω → ℝ} {N : Ω → ℕ}
    {μstar : 𝓧 → ℝ} (hX : Measurable X) (hv : Measurable v) (hv_pos : ∀ ω, 0 < v ω)
    (hN : Measurable N) (hN_int : Integrable (fun ω ↦ (N ω : ℝ)) P)
    (hμ_nonneg : ∀ x, 0 ≤ μstar x)
    (hdist : ∀ᵐ ω ∂P,
      condDistrib N (fun ω ↦ (X ω, v ω)) P (X ω, v ω) =
        poissonMeasure (μstar (X ω) * v ω).toNNReal) :
    P[fun ω ↦ (N ω : ℝ) | MeasurableSpace.comap (fun ω ↦ (X ω, v ω)) inferInstance] =ᵐ[P]
      fun ω ↦ μstar (X ω) * v ω := by
  have hce := condExp_ae_eq_integral_condDistrib (μ := P) (hX.prodMk hv) hN.aemeasurable
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).stronglyMeasurable hN_int
  filter_upwards [hce, hdist] with ω hω hω_dist
  rw [hω, hω_dist, TauCeti.Probability.integral_natCast_poissonMeasure,
    Real.coe_toNNReal _ (mul_nonneg (hμ_nonneg (X ω)) (hv_pos ω).le)]

private lemma condExp_div_of_mul_ae_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (m : MeasurableSpace Ω) {N : Ω → ℕ} {v g : Ω → ℝ}
    (hv_sm : StronglyMeasurable[m] (fun ω ↦ (v ω)⁻¹)) (hv_pos : ∀ ω, 0 < v ω)
    (hN_int : Integrable (fun ω ↦ (N ω : ℝ)) P)
    (hY_int : Integrable (fun ω ↦ (N ω : ℝ) / v ω) P)
    (hcond : P[fun ω ↦ (N ω : ℝ) | m] =ᵐ[P] fun ω ↦ g ω * v ω) :
    P[fun ω ↦ (N ω : ℝ) / v ω | m] =ᵐ[P] g := by
  have hY_int' : Integrable (fun ω ↦ (v ω)⁻¹ * (N ω : ℝ)) P :=
    hY_int.congr (Eventually.of_forall fun ω ↦ by ring)
  have hpull := condExp_mul_of_stronglyMeasurable_left (μ := P) hv_sm hY_int' hN_int
  rw [show P[fun ω ↦ (N ω : ℝ) / v ω | m] = P[fun ω ↦ (v ω)⁻¹ * (N ω : ℝ) | m] from by
    congr 1; ext ω; ring]
  filter_upwards [hpull, hcond] with ω h1 h2
  rw [show P[fun ω ↦ (v ω)⁻¹ * (N ω : ℝ) | m] ω = (v ω)⁻¹ * P[fun ω ↦ (N ω : ℝ) | m] ω
    from h1, h2, mul_left_comm, inv_mul_cancel₀ (hv_pos ω).ne', mul_one]

/-- Under `𝔼[N | X, v] = μ*(X) * v`, `Y = N / v` satisfies `𝔼[Y | X] = μ*(X)` and `μ*` is
both calibrated and exposure-calibrated for `(Y, X, v)` (`§4.2`). -/
theorem poisson_claim_condExp_and_calibration
    {Ω 𝓧 : Type*} [mΩ : MeasurableSpace Ω] [m𝓧 : MeasurableSpace 𝓧]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝓧} {v : Ω → ℝ} {N : Ω → ℕ}
    {μstar : 𝓧 → ℝ} (hX : Measurable X) (hv : Measurable v) (hv_pos : ∀ ω, 0 < v ω)
    (hμ : Measurable μstar) (hN_int : Integrable (fun ω ↦ (N ω : ℝ)) P)
    (hY_int : Integrable (fun ω ↦ (N ω : ℝ) / v ω) P)
    (hcond : P[fun ω ↦ (N ω : ℝ) |
        MeasurableSpace.comap (fun ω ↦ (X ω, v ω)) inferInstance] =ᵐ[P]
      fun ω ↦ μstar (X ω) * v ω) :
    P[fun ω ↦ (N ω : ℝ) / v ω | m𝓧.comap X] =ᵐ[P] (fun ω ↦ μstar (X ω)) ∧
      IsCalibrated P X (fun ω ↦ (N ω : ℝ) / v ω) μstar ∧
      IsExposureCalibrated P X (fun ω ↦ (N ω : ℝ) / v ω) v μstar := by
  have hmXv : MeasurableSpace.comap (fun ω ↦ (X ω, v ω)) inferInstance ≤ mΩ :=
    (hX.prodMk hv).comap_le
  have hmXXv : m𝓧.comap X ≤ MeasurableSpace.comap (fun ω ↦ (X ω, v ω)) inferInstance :=
    fun _ ⟨t, ht, h⟩ ↦ ⟨t ×ˢ Set.univ, ht.prod MeasurableSet.univ, by rw [← h]; ext ω; simp⟩
  have hv_inv_sm :
      StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (X ω, v ω)) inferInstance]
        (fun ω ↦ (v ω)⁻¹) :=
    ((measurable_snd.comp (Measurable.of_comap_le le_rfl)).inv).stronglyMeasurable
  have hce_Xv := condExp_div_of_mul_ae_eq (P := P) (g := fun ω ↦ μstar (X ω))
    (MeasurableSpace.comap (fun ω ↦ (X ω, v ω)) inferInstance)
    hv_inv_sm hv_pos hN_int hY_int hcond
  have hμX_sm : StronglyMeasurable[m𝓧.comap X] (fun ω ↦ μstar (X ω)) :=
    (hμ.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hce_X : P[fun ω ↦ (N ω : ℝ) / v ω | m𝓧.comap X] =ᵐ[P] fun ω ↦ μstar (X ω) :=
    (condExp_condExp_of_le (μ := P) (f := fun ω ↦ (N ω : ℝ) / v ω) hmXXv hmXv).symm.trans
      ((condExp_congr_ae hce_Xv).trans (by
        rw [condExp_of_stronglyMeasurable hX.comap_le hμX_sm (integrable_condExp.congr hce_Xv)]))
  have hvY_eq : (fun ω ↦ v ω * ((N ω : ℝ) / v ω)) = fun ω ↦ (N ω : ℝ) :=
    funext fun ω ↦ mul_div_cancel₀ _ (hv_pos ω).ne'
  have hvY_int : Integrable (fun ω ↦ v ω * ((N ω : ℝ) / v ω)) P := by
    rw [hvY_eq]; exact hN_int
  have hvμ_int : Integrable (fun ω ↦ v ω * μstar (X ω)) P :=
    (integrable_condExp.congr hcond).congr (Eventually.of_forall fun ω ↦ mul_comm _ _)
  refine ⟨hce_X, isCalibrated_iff.mpr ⟨inferInstance, hX, hY_int, hμ, hce_X.symm⟩,
    isExposureCalibrated_iff.mpr ⟨inferInstance, hX, hvY_int, hvμ_int, hμ, ?_⟩⟩
  rw [hvY_eq,
    show (fun ω ↦ v ω * μstar (X ω)) = fun ω ↦ μstar (X ω) * v ω from funext fun ω ↦ by ring]
  exact (condExp_congr_ae hcond.symm).trans
    (condExp_condExp_of_le (μ := P) (f := fun ω ↦ (N ω : ℝ)) hmXXv hmXv)

private noncomputable def truncClaimFun {Ω : Type*} (φ : Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  if |φ ω| ≤ (n : ℝ) then φ ω else 0

private lemma measurable_truncClaimFun {Ω : Type*} {m : MeasurableSpace Ω} {φ : Ω → ℝ}
    (hφ : Measurable[m] φ) (n : ℕ) : Measurable[m] (truncClaimFun φ n) := by
  classical
  exact Measurable.ite
    (measurableSet_le (continuous_abs.measurable.comp hφ) measurable_const) hφ measurable_const

private lemma integral_sub_mul_eq_zero_of_condExp_ae_eq
    {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ)
    {f₁ f₂ φ : Ω → ℝ} (hf₁ : Integrable f₁ P) (hf₂ : Integrable f₂ P)
    (hce : P[f₁ | m] =ᵐ[P] P[f₂ | m]) (hφ : Measurable[m] φ)
    (hint : Integrable (fun ω ↦ (f₂ ω - f₁ ω) * φ ω) P) :
    ∫ ω, (f₂ ω - f₁ ω) * φ ω ∂P = 0 := by
  have hres_int : Integrable (fun ω ↦ f₂ ω - f₁ ω) P := hf₂.sub hf₁
  have hres_ce : P[fun ω ↦ f₂ ω - f₁ ω | m] =ᵐ[P] 0 := by
    filter_upwards [condExp_sub hf₂ hf₁ m, hce] with ω hω₁ hω₂
    rw [Pi.zero_apply, show P[fun ω ↦ f₂ ω - f₁ ω | m] ω = P[f₂ | m] ω - P[f₁ | m] ω from hω₁,
      hω₂, sub_self]
  let F : ℕ → Ω → ℝ := fun n ω ↦ (f₂ ω - f₁ ω) * truncClaimFun φ n ω
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) P := fun n ↦
    hres_int.aestronglyMeasurable.mul
      ((measurable_truncClaimFun hφ n).mono hm le_rfl).aestronglyMeasurable
  have hF_zero : ∀ n, ∫ ω, F n ω ∂P = 0 := fun n ↦ by
    have hbound : ∀ᵐ ω ∂P, ‖truncClaimFun φ n ω‖ ≤ (n : ℝ) := Eventually.of_forall fun ω ↦ by
      dsimp only [truncClaimFun]; split_ifs with h <;> simp [Real.norm_eq_abs, *]
    have hce_zero : P[fun ω ↦ truncClaimFun φ n ω * (f₂ ω - f₁ ω) | m] =ᵐ[P] 0 := by
      filter_upwards [condExp_stronglyMeasurable_mul_of_bound hm
        (measurable_truncClaimFun hφ n).stronglyMeasurable hres_int (n : ℝ) hbound,
        hres_ce] with ω hω₁ hω₂
      rw [show P[fun ω ↦ truncClaimFun φ n ω * (f₂ ω - f₁ ω) | m] ω =
        truncClaimFun φ n ω * P[fun ω ↦ f₂ ω - f₁ ω | m] ω from hω₁,
        hω₂, Pi.zero_apply, mul_zero]
    rw [integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm _ _),
      ← integral_condExp hm, integral_congr_ae hce_zero]
    simp
  have hF_bound : ∀ n, ∀ᵐ ω ∂P, ‖F n ω‖ ≤ ‖(f₂ ω - f₁ ω) * φ ω‖ := fun n ↦
    Eventually.of_forall fun ω ↦ by
      simp only [F, truncClaimFun, norm_mul]
      exact mul_le_mul_of_nonneg_left (by split_ifs <;> simp) (norm_nonneg _)
  have hF_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ F n ω) atTop (𝓝 ((f₂ ω - f₁ ω) * φ ω)) := by
    filter_upwards with ω; obtain ⟨N, hN⟩ := exists_nat_ge |φ ω|
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    simp [F, truncClaimFun, hN.trans (Nat.cast_le.mpr hn)]
  exact tendsto_nhds_unique ((tendsto_integral_of_dominated_convergence
    (fun ω ↦ ‖(f₂ ω - f₁ ω) * φ ω‖) hF_meas hint.norm hF_bound hF_lim).congr'
    (Eventually.of_forall hF_zero)) tendsto_const_nhds

/-- Orthogonality of exposure-calibrated claim residuals against `g(X)` (`§4.2`). -/
theorem IsExposureCalibrated.integral_claim_residual_mul_eq_zero
    {Ω 𝓧 : Type*} [mΩ : MeasurableSpace Ω] [m𝓧 : MeasurableSpace 𝓧]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝓧} {Y v : Ω → ℝ} {μhat : 𝓧 → ℝ}
    (hX : Measurable X) (hvY : Integrable (fun ω ↦ v ω * Y ω) P)
    (hvμ : Integrable (fun ω ↦ v ω * μhat (X ω)) P)
    (hcal : IsExposureCalibrated P X Y v μhat) {g : 𝓧 → ℝ} (hg : Measurable g)
    (hint : Integrable (fun ω ↦ (v ω * Y ω - v ω * μhat (X ω)) * g (X ω)) P) :
    ∫ ω, (v ω * Y ω - v ω * μhat (X ω)) * g (X ω) ∂P = 0 :=
  integral_sub_mul_eq_zero_of_condExp_ae_eq hX.comap_le hvμ hvY
    hcal.ae_eq_condExp (hg.comp (Measurable.of_comap_le le_rfl)) hint

/-- Orthogonality of exposure-auto-calibrated claim residuals against `h(μhat(X))` (`§4.2`). -/
theorem IsExposureAutoCalibrated.integral_claim_residual_mul_eq_zero
    {Ω 𝓧 : Type*} [mΩ : MeasurableSpace Ω] [m𝓧 : MeasurableSpace 𝓧]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝓧} {Y v : Ω → ℝ} {μhat : 𝓧 → ℝ}
    (hX : Measurable X) (hvY : Integrable (fun ω ↦ v ω * Y ω) P)
    (hvμ : Integrable (fun ω ↦ v ω * μhat (X ω)) P)
    (hcal : IsExposureAutoCalibrated P X Y v μhat) {h : ℝ → ℝ} (hh : Measurable h)
    (hint : Integrable (fun ω ↦ (v ω * Y ω - v ω * μhat (X ω)) * h (μhat (X ω))) P) :
    ∫ ω, (v ω * Y ω - v ω * μhat (X ω)) * h (μhat (X ω)) ∂P = 0 :=
  integral_sub_mul_eq_zero_of_condExp_ae_eq
    (hcal.measurable.comp hX).comap_le hvμ hvY
    hcal.ae_eq_condExp (hh.comp (Measurable.of_comap_le le_rfl)) hint

/-- Under the Poisson claim model `N | (X, v) ~ Poi(μ*(X) * v)` `P`-a.s. with `v > 0` and
`𝔼[v | X] ≠ 0` a.s., exposure-weighted strong calibration of `μhat` is equivalent to ordinary
strong calibration of `μhat` for `Y = N / v` (`§4.2`). -/
theorem isExposureCalibrated_iff_isCalibrated_of_poisson_condDistrib
    {Ω 𝓧 : Type*} [mΩ : MeasurableSpace Ω] [m𝓧 : MeasurableSpace 𝓧]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝓧} {v : Ω → ℝ} {N : Ω → ℕ}
    {μstar μhat : 𝓧 → ℝ} (hX : Measurable X) (hv : Measurable v) (hv_pos : ∀ ω, 0 < v ω)
    (hN : Measurable N) (hμstar : Measurable μstar) (hμstar_nonneg : ∀ x, 0 ≤ μstar x)
    (hN_int : Integrable (fun ω ↦ (N ω : ℝ)) P)
    (hY_int : Integrable (fun ω ↦ (N ω : ℝ) / v ω) P)
    (hv_int : Integrable v P) (hvμ_int : Integrable (fun ω ↦ v ω * μhat (X ω)) P)
    (hv_ne : ∀ᵐ ω ∂P, P[v | m𝓧.comap X] ω ≠ 0)
    (hdist : ∀ᵐ ω ∂P,
      condDistrib N (fun ω ↦ (X ω, v ω)) P (X ω, v ω) =
        poissonMeasure (μstar (X ω) * v ω).toNNReal) :
    IsExposureCalibrated P X (fun ω ↦ (N ω : ℝ) / v ω) v μhat ↔
      IsCalibrated P X (fun ω ↦ (N ω : ℝ) / v ω) μhat := by
  have hcond := condExp_natCast_of_condDistrib_eq_poisson hX hv hv_pos hN hN_int hμstar_nonneg hdist
  obtain ⟨hce_Y, _, hcal_star⟩ :=
    poisson_claim_condExp_and_calibration hX hv hv_pos hμstar hN_int hY_int hcond
  have hvμstar_int : Integrable (fun ω ↦ v ω * μstar (X ω)) P :=
    (integrable_condExp.congr hcond).congr (Eventually.of_forall fun ω ↦ mul_comm _ _)
  have hμstar_sm : StronglyMeasurable[m𝓧.comap X] (fun ω ↦ μstar (X ω)) :=
    (hμstar.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hpull_star :
      P[fun ω ↦ v ω * μstar (X ω) | m𝓧.comap X] =ᵐ[P]
        fun ω ↦ P[v | m𝓧.comap X] ω * μstar (X ω) :=
    condExp_mul_of_stronglyMeasurable_right hμstar_sm hvμstar_int hv_int
  have hce_vY :
      P[fun ω ↦ v ω * ((N ω : ℝ) / v ω) | m𝓧.comap X] =ᵐ[P]
        fun ω ↦ P[v | m𝓧.comap X] ω * μstar (X ω) :=
    hcal_star.ae_eq_condExp.symm.trans hpull_star
  have hvY_eq : (fun ω ↦ v ω * ((N ω : ℝ) / v ω)) = fun ω ↦ (N ω : ℝ) :=
    funext fun ω ↦ mul_div_cancel₀ _ (hv_pos ω).ne'
  have hvY_int : Integrable (fun ω ↦ v ω * ((N ω : ℝ) / v ω)) P := by
    rw [hvY_eq]; exact hN_int
  have hfin : IsFiniteMeasure P := inferInstance
  simp only [isExposureCalibrated_iff, isCalibrated_iff, hfin, hX, hvY_int, hvμ_int, hY_int,
    true_and]
  refine and_congr_right fun hμhat ↦ ?_
  have hμhat_sm : StronglyMeasurable[m𝓧.comap X] (fun ω ↦ μhat (X ω)) :=
    (hμhat.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hpull_hat :
      P[fun ω ↦ v ω * μhat (X ω) | m𝓧.comap X] =ᵐ[P]
        fun ω ↦ P[v | m𝓧.comap X] ω * μhat (X ω) :=
    condExp_mul_of_stronglyMeasurable_right hμhat_sm hvμ_int hv_int
  constructor
  · intro h
    filter_upwards [hpull_hat, h, hce_vY, hce_Y, hv_ne] with ω h1 h2 h3 h4 hne
    have hmul : P[v | m𝓧.comap X] ω * μhat (X ω) = P[v | m𝓧.comap X] ω * μstar (X ω) := by
      calc P[v | m𝓧.comap X] ω * μhat (X ω)
          = P[fun ω ↦ v ω * μhat (X ω) | m𝓧.comap X] ω := h1.symm
        _ = P[fun ω ↦ v ω * ((N ω : ℝ) / v ω) | m𝓧.comap X] ω := h2
        _ = P[v | m𝓧.comap X] ω * μstar (X ω) := h3
    exact (mul_left_cancel₀ hne hmul).trans h4.symm
  · intro h
    filter_upwards [hpull_hat, h, hce_vY, hce_Y] with ω h1 h2 h3 h4
    have hμeq : μhat (X ω) = μstar (X ω) := h2.trans h4
    calc P[fun ω ↦ v ω * μhat (X ω) | m𝓧.comap X] ω
        = P[v | m𝓧.comap X] ω * μhat (X ω) := h1
      _ = P[v | m𝓧.comap X] ω * μstar (X ω) := by rw [hμeq]
      _ = P[fun ω ↦ v ω * ((N ω : ℝ) / v ω) | m𝓧.comap X] ω := h3.symm

/-- Exposure-weighted fixed-test-function Studentized CLT under exposure-weighted strong
calibration (`§4.2`): for i.i.d. triplets `(Y i, X i, v i)` and
`Z i = (v i * Y i - v i * μhat(X i)) * g(X i)` with positive finite variance, `testStat Z n`
converges in distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_exposure_testStat_of_isExposureCalibrated
    {Ω Ω' 𝓧 : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace 𝓧]
    {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {Y v : ℕ → Ω → ℝ} {X : ℕ → Ω → 𝓧} {μhat : 𝓧 → ℝ} {W : Ω' → ℝ}
    (hW : HasLaw W (gaussianReal 0 1) μ')
    (hY : ∀ i, Measurable (Y i)) (hX : ∀ i, Measurable (X i)) (hv : ∀ i, Measurable (v i))
    (hvY_int : Integrable (fun ω ↦ v 0 ω * Y 0 ω) μ₀)
    (hvμ_int : Integrable (fun ω ↦ v 0 ω * μhat (X 0 ω)) μ₀)
    (hcal : IsExposureCalibrated μ₀ (X 0) (Y 0) (v 0) μhat)
    {g : 𝓧 → ℝ} (hg : Measurable g)
    (hindep : iIndepFun (fun i ω ↦ (Y i ω, X i ω, v i ω)) μ₀)
    (hident : ∀ i,
      IdentDistrib (fun ω ↦ (Y i ω, X i ω, v i ω)) (fun ω ↦ (Y 0 ω, X 0 ω, v 0 ω)) μ₀ μ₀)
    (hvar_pos : 0 < Var[fun ω ↦ (v 0 ω * Y 0 ω - v 0 ω * μhat (X 0 ω)) * g (X 0 ω); μ₀])
    (hevar_lt : eVar[fun ω ↦ (v 0 ω * Y 0 ω - v 0 ω * μhat (X 0 ω)) * g (X 0 ω); μ₀] < ⊤) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        testStat (fun i ↦ (v i ω * Y i ω - v i ω * μhat (X i ω)) * g (X i ω)) n)
      atTop W (fun _ ↦ μ₀) μ' := by
  let φ : ℝ × 𝓧 × ℝ → ℝ := fun p ↦ (p.2.2 * p.1 - p.2.2 * μhat p.2.1) * g p.2.1
  have hμhat : Measurable μhat := hcal.measurable
  have hφ : Measurable φ :=
    ((measurable_snd.comp measurable_snd).mul measurable_fst |>.sub
      ((measurable_snd.comp measurable_snd).mul
        (hμhat.comp (measurable_fst.comp measurable_snd)))).mul
      (hg.comp (measurable_fst.comp measurable_snd))
  let Z : ℕ → Ω → ℝ := fun i ω ↦ (v i ω * Y i ω - v i ω * μhat (X i ω)) * g (X i ω)
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦ hφ.comp ((hY i).prodMk ((hX i).prodMk (hv i)))
  have hZ_mem : MemLp (Z 0) 2 μ₀ :=
    (evariance_lt_top_iff_memLp (hZ_meas 0).aestronglyMeasurable).mp hevar_lt
  have hZ_mean : μ₀[Z 0] = 0 :=
    hcal.integral_claim_residual_mul_eq_zero (hX 0) hvY_int hvμ_int hg
      (hZ_mem.integrable one_le_two)
  have hZ_indep : iIndepFun Z μ₀ := hindep.comp (fun _ ↦ φ) (fun _ ↦ hφ)
  have hZ_ident : ∀ i, IdentDistrib (Z i) (Z 0) μ₀ μ₀ := fun i ↦ (hident i).comp hφ
  exact tendstoInDistribution_testStat_of_iid hW hZ_mem hvar_pos hZ_mean hZ_indep hZ_ident

/-- Exposure-weighted fixed-test-function Studentized CLT under exposure-weighted auto-calibration
(`§4.2`): for i.i.d. triplets `(Y i, X i, v i)` and
`Z i = (v i * Y i - v i * μhat(X i)) * h(μhat(X i))` with positive finite variance, `testStat Z n`
converges in distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_exposure_testStat_of_isExposureAutoCalibrated
    {Ω Ω' 𝓧 : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace 𝓧]
    {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {Y v : ℕ → Ω → ℝ} {X : ℕ → Ω → 𝓧} {μhat : 𝓧 → ℝ} {W : Ω' → ℝ}
    (hW : HasLaw W (gaussianReal 0 1) μ')
    (hY : ∀ i, Measurable (Y i)) (hX : ∀ i, Measurable (X i)) (hv : ∀ i, Measurable (v i))
    (hvY_int : Integrable (fun ω ↦ v 0 ω * Y 0 ω) μ₀)
    (hvμ_int : Integrable (fun ω ↦ v 0 ω * μhat (X 0 ω)) μ₀)
    (hauto : IsExposureAutoCalibrated μ₀ (X 0) (Y 0) (v 0) μhat)
    {h : ℝ → ℝ} (hh : Measurable h)
    (hindep : iIndepFun (fun i ω ↦ (Y i ω, X i ω, v i ω)) μ₀)
    (hident : ∀ i,
      IdentDistrib (fun ω ↦ (Y i ω, X i ω, v i ω)) (fun ω ↦ (Y 0 ω, X 0 ω, v 0 ω)) μ₀ μ₀)
    (hvar_pos :
      0 < Var[fun ω ↦ (v 0 ω * Y 0 ω - v 0 ω * μhat (X 0 ω)) * h (μhat (X 0 ω)); μ₀])
    (hevar_lt :
      eVar[fun ω ↦ (v 0 ω * Y 0 ω - v 0 ω * μhat (X 0 ω)) * h (μhat (X 0 ω)); μ₀] < ⊤) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        testStat (fun i ↦ (v i ω * Y i ω - v i ω * μhat (X i ω)) * h (μhat (X i ω))) n)
      atTop W (fun _ ↦ μ₀) μ' := by
  let φ : ℝ × 𝓧 × ℝ → ℝ := fun p ↦ (p.2.2 * p.1 - p.2.2 * μhat p.2.1) * h (μhat p.2.1)
  have hμhat : Measurable μhat := hauto.measurable
  have hφ : Measurable φ :=
    ((measurable_snd.comp measurable_snd).mul measurable_fst |>.sub
      ((measurable_snd.comp measurable_snd).mul
        (hμhat.comp (measurable_fst.comp measurable_snd)))).mul
      ((hh.comp hμhat).comp (measurable_fst.comp measurable_snd))
  let Z : ℕ → Ω → ℝ := fun i ω ↦ (v i ω * Y i ω - v i ω * μhat (X i ω)) * h (μhat (X i ω))
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦ hφ.comp ((hY i).prodMk ((hX i).prodMk (hv i)))
  have hZ_mem : MemLp (Z 0) 2 μ₀ :=
    (evariance_lt_top_iff_memLp (hZ_meas 0).aestronglyMeasurable).mp hevar_lt
  have hZ_mean : μ₀[Z 0] = 0 :=
    hauto.integral_claim_residual_mul_eq_zero (hX 0) hvY_int hvμ_int hh
      (hZ_mem.integrable one_le_two)
  have hZ_indep : iIndepFun Z μ₀ := hindep.comp (fun _ ↦ φ) (fun _ ↦ hφ)
  have hZ_ident : ∀ i, IdentDistrib (Z i) (Z 0) μ₀ μ₀ := fun i ↦ (hident i).comp hφ
  exact tendstoInDistribution_testStat_of_iid hW hZ_mem hvar_pos hZ_mean hZ_indep hZ_ident

private noncomputable def poissonWitnessHalf : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

private instance : IsProbabilityMeasure poissonWitnessHalf := by
  dsimp [poissonWitnessHalf]
  infer_instance

private noncomputable def poissonWitnessBase : Measure (Bool × Bool) :=
  poissonWitnessHalf.prod poissonWitnessHalf

private instance : IsProbabilityMeasure poissonWitnessBase := by
  dsimp [poissonWitnessBase]
  infer_instance

private noncomputable def poissonWitnessVFun (b : Bool) : ℝ := if b then 1 else 1 / 2

private noncomputable def poissonWitnessMuStar (x : Bool) : ℝ := if x then 2 else 1

private noncomputable def poissonWitnessFXv (p : Bool × Bool) : Bool × ℝ :=
  (p.1, poissonWitnessVFun p.2)

private lemma measurable_poissonWitnessFXv : Measurable poissonWitnessFXv :=
  measurable_fst.prodMk
    ((Measurable.of_discrete (f := poissonWitnessVFun)).comp measurable_snd)

private noncomputable def poissonWitnessToBool (q : Bool × ℝ) : Bool × Bool :=
  (q.1, if q.2 = 1 then true else false)

private lemma measurable_poissonWitnessToBool : Measurable poissonWitnessToBool := by
  classical
  exact measurable_fst.prodMk
    (Measurable.ite (measurable_snd (measurableSet_singleton (1 : ℝ)))
      measurable_const measurable_const)

private lemma poissonWitnessToBool_fXv (p : Bool × Bool) :
    poissonWitnessToBool (poissonWitnessFXv p) = p := by
  rcases p with ⟨a, _ | _⟩ <;> simp [poissonWitnessToBool, poissonWitnessFXv, poissonWitnessVFun]

private noncomputable def poissonWitnessKernelBool : Kernel (Bool × Bool) ℕ :=
  Kernel.ofFunOfCountable fun p : Bool × Bool ↦
    poissonMeasure (poissonWitnessMuStar p.1 * poissonWitnessVFun p.2).toNNReal

private instance : IsMarkovKernel poissonWitnessKernelBool :=
  ⟨fun _ ↦ by change IsProbabilityMeasure (poissonMeasure _); infer_instance⟩

private noncomputable def poissonWitnessKernelReal : Kernel (Bool × ℝ) ℕ :=
  poissonWitnessKernelBool.comap poissonWitnessToBool measurable_poissonWitnessToBool

private instance : IsMarkovKernel poissonWitnessKernelReal := by
  dsimp [poissonWitnessKernelReal]
  infer_instance

private noncomputable def poissonWitnessKernel : Kernel (Bool × Bool) ℕ :=
  poissonWitnessKernelReal.comap poissonWitnessFXv measurable_poissonWitnessFXv

private instance : IsMarkovKernel poissonWitnessKernel := by
  dsimp [poissonWitnessKernel]
  infer_instance

private noncomputable def poissonWitnessMeasure : Measure ((Bool × Bool) × ℕ) :=
  poissonWitnessBase ⊗ₘ poissonWitnessKernel

private instance : IsProbabilityMeasure poissonWitnessMeasure := by
  dsimp [poissonWitnessMeasure]
  infer_instance

/-- Non-degenerate probabilistic witness for the Poisson claim frequency and exposure-weighted
calibration model (`§4.2`): on `Ω = (Bool × Bool) × ℕ`, `(X, v)` is uniformly distributed on
`Bool × {1 / 2, 1}` and `N | (X, v) ~ Poi(μ*(X) * v)` with `μ*(true) = 2`, `μ*(false) = 1`. -/
theorem exists_poisson_exposure_calibrated_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → Bool) (v : Ω → ℝ) (N : Ω → ℕ) (μstar : Bool → ℝ),
      Measurable X ∧ Measurable v ∧ Measurable N ∧ Measurable μstar ∧
      (∀ x, 0 ≤ μstar x) ∧
      (∀ ω, 0 < v ω ∧ v ω ≤ 1) ∧
      Integrable (fun ω ↦ (N ω : ℝ)) P ∧
      Integrable (fun ω ↦ (N ω : ℝ) / v ω) P ∧
      Integrable v P ∧
      (∀ᵐ ω ∂P, P[v | MeasurableSpace.comap X inferInstance] ω ≠ 0) ∧
      (∀ᵐ ω ∂P,
        condDistrib N (fun ω ↦ (X ω, v ω)) P (X ω, v ω) =
          poissonMeasure (μstar (X ω) * v ω).toNNReal) ∧
      IsCalibrated P X (fun ω ↦ (N ω : ℝ) / v ω) μstar ∧
      IsExposureCalibrated P X (fun ω ↦ (N ω : ℝ) / v ω) v μstar := by
  let P := poissonWitnessMeasure
  let X : (Bool × Bool) × ℕ → Bool := fun ω ↦ ω.1.1
  let v : (Bool × Bool) × ℕ → ℝ := fun ω ↦ poissonWitnessVFun ω.1.2
  let N : (Bool × Bool) × ℕ → ℕ := fun ω ↦ ω.2
  let μstar : Bool → ℝ := poissonWitnessMuStar
  have hX : Measurable X := measurable_fst.comp measurable_fst
  have hv : Measurable v :=
    (Measurable.of_discrete (f := poissonWitnessVFun)).comp (measurable_snd.comp measurable_fst)
  have hN : Measurable N := measurable_snd
  have hμstar : Measurable μstar := Measurable.of_discrete
  have hμstar_nonneg : ∀ x, 0 ≤ μstar x :=
    fun x ↦ by cases x <;> norm_num [μstar, poissonWitnessMuStar]
  have hv_bounds : ∀ ω, 0 < v ω ∧ v ω ≤ 1 := fun ω ↦ by
    rcases ω with ⟨⟨_, _ | _⟩, _⟩ <;> norm_num [v, poissonWitnessVFun]
  have hκ_eq (p : Bool × Bool) :
      poissonWitnessKernel p =
        poissonMeasure (poissonWitnessMuStar p.1 * poissonWitnessVFun p.2).toNNReal := by
    simp only [poissonWitnessKernel, poissonWitnessKernelReal, Kernel.comap_apply,
      poissonWitnessToBool_fXv]
    rfl
  have hN_int : Integrable (fun ω ↦ (N ω : ℝ)) P := by
    change Integrable (fun ω : (Bool × Bool) × ℕ ↦ (ω.2 : ℝ))
      (poissonWitnessBase ⊗ₘ poissonWitnessKernel)
    rw [Measure.integrable_compProd_iff Measurable.of_discrete.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun p ↦ ?_, Integrable.of_finite⟩
    rw [hκ_eq p]
    simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure
      (poissonWitnessMuStar p.1 * poissonWitnessVFun p.2).toNNReal (p := 1) zero_le_one
  have hY_int : Integrable (fun ω ↦ (N ω : ℝ) / v ω) P := by
    refine (hN_int.const_mul 2).mono' Measurable.of_discrete.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    have hv_half : 1 / 2 ≤ v ω := by
      rcases ω with ⟨⟨_, _ | _⟩, _⟩ <;> norm_num [v, poissonWitnessVFun]
    have hv_pos := (hv_bounds ω).1
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hv_pos.le)]
    calc (N ω : ℝ) / v ω ≤ (N ω : ℝ) / (1 / 2) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hv_half
      _ = 2 * (N ω : ℝ) := by ring
  have hv_int : Integrable v P :=
    Integrable.of_bound hv.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (hv_bounds ω).1]
      exact (hv_bounds ω).2)
  have hv_ne : ∀ᵐ ω ∂P, P[v | MeasurableSpace.comap X inferInstance] ω ≠ 0 := by
    have hconst_int : Integrable (fun _ : (Bool × Bool) × ℕ ↦ (1 / 2 : ℝ)) P := integrable_const _
    have hle : (fun _ : (Bool × Bool) × ℕ ↦ (1 / 2 : ℝ)) ≤ᵐ[P] v :=
      Eventually.of_forall fun ω ↦ by
        rcases ω with ⟨⟨_, _ | _⟩, _⟩ <;> norm_num [v, poissonWitnessVFun]
    have hmono := condExp_mono hconst_int hv_int hle (m := MeasurableSpace.comap X inferInstance)
    rw [condExp_const hX.comap_le (1 / 2 : ℝ)] at hmono
    filter_upwards [hmono] with ω hω
    linarith
  have hdist : ∀ᵐ ω ∂P,
      condDistrib N (fun ω ↦ (X ω, v ω)) P (X ω, v ω) =
        poissonMeasure (μstar (X ω) * v ω).toNNReal := by
    let T : (Bool × Bool) × ℕ → Bool × ℝ := fun ω ↦ (X ω, v ω)
    have hT : Measurable T := hX.prodMk hv
    have hfst : P.map Prod.fst = poissonWitnessBase := by
      change (poissonWitnessBase ⊗ₘ poissonWitnessKernel).map Prod.fst = poissonWitnessBase
      rw [← Measure.fst, Measure.fst_compProd]
    have hmap_T : P.map T = poissonWitnessBase.map poissonWitnessFXv := by
      change P.map (poissonWitnessFXv ∘ Prod.fst) = poissonWitnessBase.map poissonWitnessFXv
      rw [← Measure.map_map measurable_poissonWitnessFXv measurable_fst, hfst]
    have hmap_pair : P.map (fun ω ↦ (T ω, N ω)) = P.map T ⊗ₘ poissonWitnessKernelReal := by
      change (poissonWitnessBase ⊗ₘ poissonWitnessKernel).map (Prod.map poissonWitnessFXv id) =
        P.map T ⊗ₘ poissonWitnessKernelReal
      rw [hmap_T]
      exact Measure.map_prodMap_compProd_comap poissonWitnessBase poissonWitnessKernelReal
        measurable_poissonWitnessFXv
    have hcd : condDistrib N T P =ᵐ[P.map T] poissonWitnessKernelReal :=
      condDistrib_ae_eq_of_measure_eq_compProd hT.aemeasurable hN.aemeasurable hmap_pair
    filter_upwards [ae_of_ae_map hT.aemeasurable hcd] with ω hω
    rw [hω]
    change poissonWitnessKernelReal (poissonWitnessFXv ω.1) =
      poissonMeasure (μstar (X ω) * v ω).toNNReal
    simp only [poissonWitnessKernelReal, Kernel.comap_apply, poissonWitnessToBool_fXv]
    rfl
  have hcond := condExp_natCast_of_condDistrib_eq_poisson hX hv (fun ω ↦ (hv_bounds ω).1) hN
    hN_int hμstar_nonneg hdist
  obtain ⟨_, hcal, hexp⟩ := poisson_claim_condExp_and_calibration hX hv (fun ω ↦ (hv_bounds ω).1)
    hμstar hN_int hY_int hcond
  exact ⟨(Bool × Bool) × ℕ, inferInstance, P, inferInstance, X, v, N, μstar,
    hX, hv, hN, hμstar, hμstar_nonneg, hv_bounds, hN_int, hY_int, hv_int, hv_ne, hdist,
    hcal, hexp⟩

end PoissonClaimModel

/-! ### Section 4.1 / 4.2 synthetic dataset split instantiations -/

section SyntheticDatasetSplits

/-- Section 4.1 / 4.2 Case 1 (`60%/20%/20%` split, `Manuscript.tex:861`):
`DatasetSplit.ofFinCounts (3 * k) k k` partitions `5 * k` observations into `3 * k` learning, `k`
boosting, and `k` test indices. -/
theorem synthetic_case1_split_cards (k : ℕ) :
    let S := DatasetSplit.ofFinCounts (3 * k) k k
    S.learning.card = 3 * k ∧
      S.boosting.card = k ∧
      S.test.card = k ∧
      S.total = Finset.univ ∧
      S.total.card = 5 * k ∧
      5 * S.learning.card = 3 * S.total.card ∧
      5 * S.boosting.card = S.total.card ∧
      5 * S.test.card = S.total.card := by
  dsimp only
  rw [DatasetSplit.card_total, DatasetSplit.ofFinCounts_learning_card,
    DatasetSplit.ofFinCounts_boosting_card, DatasetSplit.ofFinCounts_test_card,
    DatasetSplit.ofFinCounts_total]
  exact ⟨rfl, rfl, rfl, rfl, by omega, by omega, by omega, by omega⟩

/-- Section 4.1 / 4.2 Case 2 (`80%/10%/10%` split, `Manuscript.tex:862`):
`DatasetSplit.ofFinCounts (8 * k) k k` partitions `10 * k` observations into `8 * k` learning, `k`
boosting, and `k` test indices. -/
theorem synthetic_case2_split_cards (k : ℕ) :
    let S := DatasetSplit.ofFinCounts (8 * k) k k
    S.learning.card = 8 * k ∧
      S.boosting.card = k ∧
      S.test.card = k ∧
      S.total = Finset.univ ∧
      S.total.card = 10 * k ∧
      10 * S.learning.card = 8 * S.total.card ∧
      10 * S.boosting.card = S.total.card ∧
      10 * S.test.card = S.total.card := by
  dsimp only
  rw [DatasetSplit.card_total, DatasetSplit.ofFinCounts_learning_card,
    DatasetSplit.ofFinCounts_boosting_card, DatasetSplit.ofFinCounts_test_card,
    DatasetSplit.ofFinCounts_total]
  exact ⟨rfl, rfl, rfl, rfl, by omega, by omega, by omega, by omega⟩

end SyntheticDatasetSplits

/-! ### Poisson deviance loss and empirical KL divergence -/

section PoissonDeviance

/-- Unit Poisson deviance `2 * μ * klFun (y / μ)` (`§4.2`). -/
noncomputable def poissonUnitDeviance (y μ : ℝ) : ℝ := 2 * μ * InformationTheory.klFun (y / μ)

/-- Function-level unfolding of `poissonUnitDeviance`. -/
theorem poissonUnitDeviance_def :
    poissonUnitDeviance = fun y μ ↦ 2 * μ * InformationTheory.klFun (y / μ) := by rfl

/-- Pointwise evaluation of `poissonUnitDeviance`. -/
@[simp, grind =] theorem poissonUnitDeviance_apply (y μ : ℝ) :
    poissonUnitDeviance y μ = 2 * μ * InformationTheory.klFun (y / μ) := by rfl

/-- Explicit logarithmic formula `2 * (y * log (y / μ) + μ - y)` for `μ ≠ 0`. -/
theorem poissonUnitDeviance_eq {y μ : ℝ} (hμ : μ ≠ 0) :
    poissonUnitDeviance y μ = 2 * (y * Real.log (y / μ) + μ - y) := by
  rw [poissonUnitDeviance_apply, InformationTheory.klFun_apply]; field_simp [hμ]

/-- Paper formula `2 * (μ - y - y * log (μ / y))` for `0 ≤ y` and `0 < μ`, verifying both the
`y = 0` convention (`0 * log _ = 0`) and the `0 < y` case (`§4.2`). -/
theorem poissonUnitDeviance_eq_paper {y μ : ℝ} (hy : 0 ≤ y) (hμ : 0 < μ) :
    poissonUnitDeviance y μ = 2 * (μ - y - y * Real.log (μ / y)) := by
  rw [poissonUnitDeviance_eq hμ.ne']
  rcases eq_or_lt_of_le hy with rfl | _
  · simp
  · rw [← inv_div y μ, Real.log_inv]; ring

/-- Nonnegativity of `poissonUnitDeviance y μ` for `0 ≤ y` and `0 < μ`. -/
theorem poissonUnitDeviance_nonneg {y μ : ℝ} (hy : 0 ≤ y) (hμ : 0 < μ) :
    0 ≤ poissonUnitDeviance y μ :=
  mul_nonneg (by positivity) (InformationTheory.klFun_nonneg (div_nonneg hy hμ.le))

/-- Zero characterization: `poissonUnitDeviance y μ = 0 ↔ y = μ` for `0 ≤ y` and `0 < μ`. -/
theorem poissonUnitDeviance_eq_zero_iff {y μ : ℝ} (hy : 0 ≤ y) (hμ : 0 < μ) :
    poissonUnitDeviance y μ = 0 ↔ y = μ := by
  rw [poissonUnitDeviance_apply, mul_eq_zero, or_iff_right (mul_ne_zero two_ne_zero hμ.ne'),
    InformationTheory.klFun_eq_zero_iff (div_nonneg hy hμ.le), div_eq_one_iff_eq hμ.ne']

/-- Total exposure-weighted Poisson deviance `∑ i ∈ S, v i * poissonUnitDeviance (y i) (μ i)`. -/
noncomputable def poissonDeviance {ι : Type*} (y v μ : ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ i ∈ S, v i * poissonUnitDeviance (y i) (μ i)

/-- Definitional unfolding of `poissonDeviance`. -/
theorem poissonDeviance_def {ι : Type*} (y v μ : ι → ℝ) (S : Finset ι) :
    poissonDeviance y v μ S = ∑ i ∈ S, v i * poissonUnitDeviance (y i) (μ i) := by rfl

/-- Pointwise evaluation of `poissonDeviance`. -/
@[simp, grind =] theorem poissonDeviance_apply {ι : Type*} (y v μ : ι → ℝ) (S : Finset ι) :
    poissonDeviance y v μ S = ∑ i ∈ S, v i * poissonUnitDeviance (y i) (μ i) := by rfl

/-- Nonnegativity of `poissonDeviance` for nonnegative exposures/responses and `μ > 0`. -/
theorem poissonDeviance_nonneg {ι : Type*} {y v μ : ι → ℝ} {S : Finset ι}
    (hv : ∀ i ∈ S, 0 ≤ v i) (hy : ∀ i ∈ S, 0 ≤ y i) (hμ : ∀ i ∈ S, 0 < μ i) :
    0 ≤ poissonDeviance y v μ S :=
  Finset.sum_nonneg fun i hi ↦
    mul_nonneg (hv i hi) (poissonUnitDeviance_nonneg (hy i hi) (hμ i hi))

/-- Zero characterization for `poissonDeviance` under `v > 0`, `y ≥ 0`, and `μ > 0` on `S`. -/
theorem poissonDeviance_eq_zero_iff {ι : Type*} {y v μ : ι → ℝ} {S : Finset ι}
    (hv : ∀ i ∈ S, 0 < v i) (hy : ∀ i ∈ S, 0 ≤ y i) (hμ : ∀ i ∈ S, 0 < μ i) :
    poissonDeviance y v μ S = 0 ↔ ∀ i ∈ S, y i = μ i := by
  rw [poissonDeviance_apply, Finset.sum_eq_zero_iff_of_nonneg
    fun i hi ↦ mul_nonneg (hv i hi).le (poissonUnitDeviance_nonneg (hy i hi) (hμ i hi))]
  exact forall₂_congr fun i hi ↦ by
    rw [mul_eq_zero, or_iff_right (hv i hi).ne',
      poissonUnitDeviance_eq_zero_iff (hy i hi) (hμ i hi)]

/-- Normalized Poisson deviance loss `(1 / n) * poissonDeviance y v μ S` (`§4.2`). -/
noncomputable def poissonDevianceLoss {ι : Type*} (y v μ : ι → ℝ) (S : Finset ι) (n : ℕ) : ℝ :=
  poissonDeviance y v μ S / (n : ℝ)

/-- Function-level unfolding of `poissonDevianceLoss`. -/
theorem poissonDevianceLoss_def {ι : Type*} (y v μ : ι → ℝ) (S : Finset ι) :
    poissonDevianceLoss y v μ S = fun n : ℕ ↦ poissonDeviance y v μ S / (n : ℝ) := by rfl

/-- Pointwise evaluation of `poissonDevianceLoss`. -/
@[simp, grind =] theorem poissonDevianceLoss_apply {ι : Type*} (y v μ : ι → ℝ) (S : Finset ι)
    (n : ℕ) :
    poissonDevianceLoss y v μ S n = poissonDeviance y v μ S / (n : ℝ) := by rfl

/-- Paper formula for `poissonDevianceLoss` on nonnegative responses and positive means (`§4.2`). -/
theorem poissonDevianceLoss_eq {ι : Type*} {y v μ : ι → ℝ} {S : Finset ι} {n : ℕ}
    (hy : ∀ i ∈ S, 0 ≤ y i) (hμ : ∀ i ∈ S, 0 < μ i) :
    poissonDevianceLoss y v μ S n =
      (2 / (n : ℝ)) * ∑ i ∈ S, v i * (μ i - y i - y i * Real.log (μ i / y i)) := by
  rw [poissonDevianceLoss_apply, poissonDeviance_apply]
  have hsum : ∑ i ∈ S, v i * poissonUnitDeviance (y i) (μ i) =
      2 * ∑ i ∈ S, v i * (μ i - y i - y i * Real.log (μ i / y i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [poissonUnitDeviance_eq_paper (hy i hi) (hμ i hi)]
    ring
  rw [hsum, div_mul_eq_mul_div]

/-- Nonnegativity of `poissonDevianceLoss` for nonnegative exposures/responses and `μ > 0`. -/
theorem poissonDevianceLoss_nonneg {ι : Type*} {y v μ : ι → ℝ} {S : Finset ι} (n : ℕ)
    (hv : ∀ i ∈ S, 0 ≤ v i) (hy : ∀ i ∈ S, 0 ≤ y i) (hμ : ∀ i ∈ S, 0 < μ i) :
    0 ≤ poissonDevianceLoss y v μ S n :=
  div_nonneg (poissonDeviance_nonneg hv hy hμ) (Nat.cast_nonneg n)

/-- Zero characterization for `poissonDevianceLoss` under `1 ≤ n`, `v > 0`, `y ≥ 0`, and `μ > 0`. -/
theorem poissonDevianceLoss_eq_zero_iff {ι : Type*} {y v μ : ι → ℝ} {S : Finset ι} {n : ℕ}
    (hn : 1 ≤ n) (hv : ∀ i ∈ S, 0 < v i) (hy : ∀ i ∈ S, 0 ≤ y i) (hμ : ∀ i ∈ S, 0 < μ i) :
    poissonDevianceLoss y v μ S n = 0 ↔ ∀ i ∈ S, y i = μ i := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [poissonDevianceLoss_apply, div_eq_zero_iff, or_iff_left hn0,
    poissonDeviance_eq_zero_iff hv hy hμ]

end PoissonDeviance

/-! ### Homogeneous weighted mean -/

section HomogeneousMean

/-- Constant homogeneous weighted mean `(∑ i ∈ L, v i * y i) / (∑ i ∈ L, v i)`. -/
noncomputable def homMean {ι 𝓧 : Type*} (y v : ι → ℝ) (L : Finset ι) (_x : 𝓧) : ℝ :=
  (∑ i ∈ L, v i * y i) / (∑ i ∈ L, v i)

/-- Function-level unfolding of `homMean`. -/
theorem homMean_def {ι 𝓧 : Type*} (y v : ι → ℝ) (L : Finset ι) :
    homMean y v L = fun _x : 𝓧 ↦ (∑ i ∈ L, v i * y i) / (∑ i ∈ L, v i) := by rfl

/-- Pointwise evaluation of `homMean`. -/
@[simp, grind =] theorem homMean_apply {ι 𝓧 : Type*} (y v : ι → ℝ) (L : Finset ι) (x₀ : 𝓧) :
    homMean y v L x₀ = (∑ i ∈ L, v i * y i) / (∑ i ∈ L, v i) := by rfl

/-- Measurability of the constant regression function `homMean y v L`. -/
@[fun_prop] theorem measurable_homMean {ι 𝓧 : Type*} [MeasurableSpace 𝓧]
    (y v : ι → ℝ) (L : Finset ι) : Measurable (homMean y v L : 𝓧 → ℝ) := by
  rw [homMean_def]; exact measurable_const

/-- `homMean y v L` is empirically auto-calibrated on `L` whenever `∑ i ∈ L, v i ≠ 0`. -/
theorem isEmpiricallyAutoCalibrated_homMean {ι 𝓧 : Type*} (y v : ι → ℝ) (x : ι → 𝓧)
    (L : Finset ι) (hv : ∑ i ∈ L, v i ≠ 0) :
    IsEmpiricallyAutoCalibrated y v (fun i ↦ homMean y v L (x i)) L := by
  rw [isEmpiricallyAutoCalibrated_iff]; intro ξ
  let c : ℝ := (∑ i ∈ L, v i * y i) / (∑ i ∈ L, v i)
  by_cases hξ : c = ξ
  · rw [show @Finset.filter ι (fun i ↦ homMean y v L (x i) = ξ) (Classical.decPred _) L = L from
      Finset.filter_true_of_mem fun _ _ ↦ hξ]
    calc ∑ i ∈ L, v i * y i = (∑ i ∈ L, v i) * c := (mul_div_cancel₀ _ hv).symm
      _ = ∑ i ∈ L, v i * c := Finset.sum_mul L v c
      _ = ∑ i ∈ L, v i * homMean y v L (x i) := by rfl
  · rw [show @Finset.filter ι (fun i ↦ homMean y v L (x i) = ξ) (Classical.decPred _) L = ∅ from
      Finset.filter_eq_empty_iff.mpr fun _ _ ↦ hξ, Finset.sum_empty, Finset.sum_empty]

/-- Positivity of `homMean y v L x₀` on nonempty `L` with `v > 0`, `y ≥ 0`, and some `y i > 0`. -/
theorem homMean_pos {ι 𝓧 : Type*} {y v : ι → ℝ} {L : Finset ι} (hL : L.Nonempty)
    (hv : ∀ i ∈ L, 0 < v i) (hy : ∀ i ∈ L, 0 ≤ y i) (hy_pos : ∃ i ∈ L, 0 < y i) (x₀ : 𝓧) :
    0 < homMean y v L x₀ := by
  obtain ⟨i₀, hi₀, hy₀⟩ := hy_pos
  exact div_pos (Finset.sum_pos' (fun i hi ↦ mul_nonneg (hv i hi).le (hy i hi))
    ⟨i₀, hi₀, mul_pos (hv i₀ hi₀) hy₀⟩) (Finset.sum_pos (fun i hi ↦ hv i hi) hL)

end HomogeneousMean

/-! ### Empirical weighted average and piecewise linear interpolation -/

section PiecewiseLinearInterpolation

/-- Empirical exposure-weighted average of `μboost(xᵢ)` over `i ∈ S` with `μhat(xᵢ) = m`. -/
noncomputable def empWeightedAvg {ι 𝓧 : Type*} (S : Finset ι) (x : ι → 𝓧) (v : ι → ℝ)
    (μhat μboost : 𝓧 → ℝ) (m : ℝ) : ℝ :=
  (∑ i ∈ S.filter (fun i ↦ μhat (x i) = m), v i * μboost (x i)) /
    (∑ i ∈ S.filter (fun i ↦ μhat (x i) = m), v i)

/-- Function-level unfolding of `empWeightedAvg`. -/
theorem empWeightedAvg_def {ι 𝓧 : Type*} (S : Finset ι) (x : ι → 𝓧) (v : ι → ℝ)
    (μhat μboost : 𝓧 → ℝ) :
    empWeightedAvg S x v μhat μboost = fun m ↦
      (∑ i ∈ S.filter (fun i ↦ μhat (x i) = m), v i * μboost (x i)) /
        (∑ i ∈ S.filter (fun i ↦ μhat (x i) = m), v i) := by rfl

/-- Pointwise evaluation of `empWeightedAvg`. -/
@[simp, grind =] theorem empWeightedAvg_apply {ι 𝓧 : Type*} (S : Finset ι) (x : ι → 𝓧)
    (v : ι → ℝ) (μhat μboost : 𝓧 → ℝ) (m : ℝ) :
    empWeightedAvg S x v μhat μboost m =
      (∑ i ∈ S.filter (fun i ↦ μhat (x i) = m), v i * μboost (x i)) /
        (∑ i ∈ S.filter (fun i ↦ μhat (x i) = m), v i) := by rfl

/-- Strict positivity of `empWeightedAvg` at realized levels `m` under positive `v`, `μboost`. -/
theorem empWeightedAvg_pos {ι 𝓧 : Type*} {S : Finset ι} {x : ι → 𝓧} {v : ι → ℝ}
    {μhat μboost : 𝓧 → ℝ} {m : ℝ} (hm : ∃ i ∈ S, μhat (x i) = m)
    (hv : ∀ i ∈ S, 0 < v i) (hb : ∀ i ∈ S, 0 < μboost (x i)) :
    0 < empWeightedAvg S x v μhat μboost m := by
  obtain ⟨i₀, hi₀, hm₀⟩ := hm
  have hFne : (S.filter fun i ↦ μhat (x i) = m).Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, hm₀⟩⟩
  exact div_pos (Finset.sum_pos (fun i hi ↦
      mul_pos (hv i (Finset.mem_filter.mp hi).1) (hb i (Finset.mem_filter.mp hi).1)) hFne)
    (Finset.sum_pos (fun i hi ↦ hv i (Finset.mem_filter.mp hi).1) hFne)

/-- Clamped piecewise linear interpolation of `val` along knots `xs` (`§4.3`). -/
noncomputable def piecewiseLinearInterp : List ℝ → (ℝ → ℝ) → ℝ → ℝ
  | [], _, _ => 0
  | [a], val, _ => val a
  | a :: b :: rest, val, t =>
    if t ≤ a then val a
    else if t ≤ b then ((b - t) / (b - a)) * val a + ((t - a) / (b - a)) * val b
    else piecewiseLinearInterp (b :: rest) val t

/-- Evaluation of `piecewiseLinearInterp` on the empty list. -/
@[simp, grind =] theorem piecewiseLinearInterp_nil (val : ℝ → ℝ) (t : ℝ) :
    piecewiseLinearInterp [] val t = 0 := by rfl

/-- Evaluation of `piecewiseLinearInterp` on a singleton list. -/
@[simp, grind =] theorem piecewiseLinearInterp_singleton (a : ℝ) (val : ℝ → ℝ) (t : ℝ) :
    piecewiseLinearInterp [a] val t = val a := by rfl

/-- Evaluation of `piecewiseLinearInterp` on a list of length at least two. -/
theorem piecewiseLinearInterp_cons_cons (a b : ℝ) (rest : List ℝ) (val : ℝ → ℝ) (t : ℝ) :
    piecewiseLinearInterp (a :: b :: rest) val t =
      if t ≤ a then val a
      else if t ≤ b then ((b - t) / (b - a)) * val a + ((t - a) / (b - a)) * val b
      else piecewiseLinearInterp (b :: rest) val t := by rfl

private lemma piecewiseLinearInterp_head_of_le (a : ℝ) (rest : List ℝ) (val : ℝ → ℝ) {t : ℝ}
    (ht : t ≤ a) : piecewiseLinearInterp (a :: rest) val t = val a := by
  cases rest with | nil => rfl | cons _ _ => exact ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- `piecewiseLinearInterp xs val` agrees with `val` at every knot `p ∈ xs` when `xs.SortedLT`. -/
theorem piecewiseLinearInterp_eq_of_mem {xs : List ℝ} (hsort : xs.SortedLT) (val : ℝ → ℝ)
    {p : ℝ} (hp : p ∈ xs) : piecewiseLinearInterp xs val p = val p := by
  induction xs with
  | nil => cases hp
  | cons a tl ih => cases tl with
    | nil => rw [List.mem_singleton] at hp; subst hp; rfl
    | cons b rest =>
      have hpw := List.pairwise_cons.mp hsort.pairwise
      rw [piecewiseLinearInterp_cons_cons]
      rcases List.mem_cons.mp hp with rfl | hp_tl
      · exact ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt (hpw.1 p hp_tl))]
        rcases List.mem_cons.mp hp_tl with rfl | hp_rest
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
          simp [sub_self, div_self (sub_ne_zero.mpr (hpw.1 p (by simp)).ne')]
        · rw [ite_eq_right_iff.mpr fun h ↦
            absurd h (not_le_of_gt ((List.pairwise_cons.mp hpw.2).1 p hp_rest))]
          exact ih (List.sortedLT_iff_pairwise.mpr hpw.2) hp_tl

/-- `piecewiseLinearInterp xs val` is everywhere positive when `xs ≠ []` and `val > 0` on `xs`. -/
theorem piecewiseLinearInterp_pos {xs : List ℝ} (hne : xs ≠ []) (val : ℝ → ℝ)
    (hpos : ∀ p ∈ xs, 0 < val p) (t : ℝ) : 0 < piecewiseLinearInterp xs val t := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons a tl ih => cases tl with
    | nil => exact hpos a (by simp)
    | cons b rest =>
      rw [piecewiseLinearInterp_cons_cons]; split_ifs with hta htb
      · exact hpos a (by simp)
      · have hlt_a := lt_of_not_ge hta
        have hba : 0 < b - a := sub_pos.mpr (lt_of_lt_of_le hlt_a htb)
        linarith [mul_nonneg (div_nonneg (sub_nonneg.mpr htb) hba.le) (hpos a (by simp)).le,
          mul_pos (div_pos (sub_pos.mpr hlt_a) hba) (hpos b (by simp))]
      · exact ih (List.cons_ne_nil b rest) (fun p hp ↦ hpos p (by simp [hp]))

/-- Continuity of `piecewiseLinearInterp xs val` whenever `xs.SortedLE`. -/
theorem continuous_piecewiseLinearInterp {xs : List ℝ} (hsort : xs.SortedLE) (val : ℝ → ℝ) :
    Continuous (piecewiseLinearInterp xs val) := by
  induction xs with
  | nil => change Continuous (fun _ : ℝ ↦ (0 : ℝ)); exact continuous_const
  | cons a tl ih => cases tl with
    | nil => change Continuous (fun _ : ℝ ↦ val a); exact continuous_const
    | cons b rest =>
      have hab : a ≤ b := (List.pairwise_cons.mp hsort.pairwise).1 b (by simp)
      have hcont_tail := ih (List.sortedLE_iff_pairwise.mpr hsort.pairwise.of_cons)
      rw [funext (piecewiseLinearInterp_cons_cons a b rest val)]
      by_cases hab_eq : a = b
      · subst hab_eq
        rw [show (fun t : ℝ ↦ if t ≤ a then val a else if t ≤ a then ((a - t) / (a - a)) * val a +
            ((t - a) / (a - a)) * val a else piecewiseLinearInterp (a :: rest) val t) =
            fun t : ℝ ↦ if t ≤ a then val a else piecewiseLinearInterp (a :: rest) val t from
          funext fun t ↦ by by_cases h : t ≤ a <;> simp [h]]
        exact continuous_if_le continuous_id continuous_const continuousOn_const
          hcont_tail.continuousOn fun t ht ↦ by
            rw [piecewiseLinearInterp_head_of_le a rest val ht.le]
      · let f₂ : ℝ → ℝ := fun t ↦ ((b - t) / (b - a)) * val a + ((t - a) / (b - a)) * val b
        have hf₂ : Continuous f₂ :=
          (((continuous_const.sub continuous_id).div_const _).mul continuous_const).add
            (((continuous_id.sub continuous_const).div_const _).mul continuous_const)
        have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab_eq)
        have hcont_inner : Continuous
            (fun t ↦ if t ≤ b then f₂ t else piecewiseLinearInterp (b :: rest) val t) :=
          continuous_if_le continuous_id continuous_const hf₂.continuousOn hcont_tail.continuousOn
            fun t ht ↦ by
              rw [piecewiseLinearInterp_head_of_le b rest val ht.le]
              simp only [f₂, ht, sub_self, zero_div, zero_mul, zero_add, div_self hba, one_mul]
        refine continuous_if_le continuous_id continuous_const continuousOn_const
          hcont_inner.continuousOn fun t ht ↦ ?_
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (ht.le.trans hab) h]
        simp only [ht, sub_self, zero_div, zero_mul, add_zero, div_self hba, one_mul]

/-- Left-endpoint clamping: when `t ≤ p` for all knots `p ∈ xs`, `piecewiseLinearInterp xs val t`
equals `val (xs.head hne)` (`§3.4`). -/
theorem piecewiseLinearInterp_of_le_head {xs : List ℝ} (hne : xs ≠ []) (val : ℝ → ℝ) {t : ℝ}
    (ht : ∀ p ∈ xs, t ≤ p) :
    piecewiseLinearInterp xs val t = val (xs.head hne) := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons a rest => exact piecewiseLinearInterp_head_of_le a rest val (ht a (by simp))

/-- Right-endpoint clamping: when `xs.SortedLT` and `p ≤ t` for all knots `p ∈ xs`,
`piecewiseLinearInterp xs val t` equals `val (xs.getLast hne)` (`§3.4`). -/
theorem piecewiseLinearInterp_of_last_le {xs : List ℝ} (hne : xs ≠ []) (hsort : xs.SortedLT)
    (val : ℝ → ℝ) {t : ℝ} (ht : ∀ p ∈ xs, p ≤ t) :
    piecewiseLinearInterp xs val t = val (xs.getLast hne) := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons a tl ih => cases tl with
    | nil => rfl
    | cons b rest =>
      have hpw := List.pairwise_cons.mp hsort.pairwise
      have hab : a < b := hpw.1 b (by simp)
      have hbt : b ≤ t := ht b (by simp)
      have hta : ¬ t ≤ a := not_le_of_gt (lt_of_lt_of_le hab hbt)
      rw [piecewiseLinearInterp_cons_cons, ite_eq_right_iff.mpr (fun h ↦ absurd h hta)]
      by_cases htb : t ≤ b
      · have htb_eq : t = b := le_antisymm htb hbt
        have hrest_nil : rest = [] := by
          cases rest with
          | nil => rfl
          | cons c rest' =>
            have hbc : b < c := (List.pairwise_cons.mp hpw.2).1 c (by simp)
            have hct : c ≤ t := ht c (by simp)
            linarith
        subst hrest_nil
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd htb h), htb_eq]
        simp [sub_self, div_self (sub_ne_zero.mpr hab.ne')]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h htb)]
        exact ih (List.cons_ne_nil b rest) (List.sortedLT_iff_pairwise.mpr hpw.2)
          (fun p hp ↦ ht p (by simp [hp]))

/-- Piecewise-linear recalibration of `μboost` with respect to `μhat` on `S` (`§4.4`). -/
noncomputable def piecewiseLinearRecal {ι 𝓧 : Type*} (S : Finset ι) (x : ι → 𝓧)
    (v : ι → ℝ) (μhat μboost : 𝓧 → ℝ) (x₀ : 𝓧) : ℝ :=
  piecewiseLinearInterp ((S.image fun i ↦ μhat (x i)).sort (· ≤ ·))
    (empWeightedAvg S x v μhat μboost) (μhat x₀)

/-- Function-level unfolding of `piecewiseLinearRecal`. -/
theorem piecewiseLinearRecal_def {ι 𝓧 : Type*} (S : Finset ι) (x : ι → 𝓧)
    (v : ι → ℝ) (μhat μboost : 𝓧 → ℝ) :
    piecewiseLinearRecal S x v μhat μboost = fun x₀ ↦
      piecewiseLinearInterp ((S.image fun i ↦ μhat (x i)).sort (· ≤ ·))
        (empWeightedAvg S x v μhat μboost) (μhat x₀) := by rfl

/-- Pointwise evaluation of `piecewiseLinearRecal`. -/
@[simp, grind =] theorem piecewiseLinearRecal_apply {ι 𝓧 : Type*} (S : Finset ι) (x : ι → 𝓧)
    (v : ι → ℝ) (μhat μboost : 𝓧 → ℝ) (x₀ : 𝓧) :
    piecewiseLinearRecal S x v μhat μboost x₀ =
      piecewiseLinearInterp ((S.image fun i ↦ μhat (x i)).sort (· ≤ ·))
        (empWeightedAvg S x v μhat μboost) (μhat x₀) := by rfl

/-- Factorization, knot agreement, positivity, measurability, and sign-test factorization
`g̃ = h_ac ∘ μhat` for `piecewiseLinearRecal` (`§4.4`). -/
theorem autoCal_factor_of_piecewiseLinear {ι 𝓧 : Type*} [MeasurableSpace 𝓧]
    (S : Finset ι) (x : ι → 𝓧) (v : ι → ℝ) (μhat μboost : 𝓧 → ℝ) (c : ℝ) :
    (∀ x₁ x₂, μhat x₁ = μhat x₂ →
      piecewiseLinearRecal S x v μhat μboost x₁ =
        piecewiseLinearRecal S x v μhat μboost x₂) ∧
    (∀ i ∈ S, piecewiseLinearRecal S x v μhat μboost (x i) =
      empWeightedAvg S x v μhat μboost (μhat (x i))) ∧
    (S.Nonempty → (∀ i ∈ S, 0 < v i) → (∀ i ∈ S, 0 < μboost (x i)) →
      ∀ x₀, 0 < piecewiseLinearRecal S x v μhat μboost x₀) ∧
    (Measurable μhat → Measurable (piecewiseLinearRecal S x v μhat μboost)) ∧
    ∃ h_ac : ℝ → ℝ, Measurable h_ac ∧
      signTestWeight c (piecewiseLinearRecal S x v μhat μboost) μhat = h_ac ∘ μhat := by
  let Simg : Finset ℝ := S.image fun i ↦ μhat (x i)
  let xs : List ℝ := Simg.sort (· ≤ ·)
  let interp : ℝ → ℝ := piecewiseLinearInterp xs (empWeightedAvg S x v μhat μboost)
  have hxs_lt : xs.SortedLT := Finset.sortedLT_sort Simg
  have hcont : Continuous interp := continuous_piecewiseLinearInterp hxs_lt.sortedLE _
  rw [piecewiseLinearRecal_def]
  refine ⟨fun _ _ h ↦ congrArg interp h, fun i hi ↦ piecewiseLinearInterp_eq_of_mem hxs_lt _
      ((Finset.mem_sort _).mpr (Finset.mem_image_of_mem (fun j ↦ μhat (x j)) hi)),
    ?_, fun hμ ↦ hcont.measurable.comp hμ, ?_⟩
  · rintro ⟨i₀, hi₀⟩ hv hb x₀
    refine piecewiseLinearInterp_pos (fun hnil ↦ ?_) _ (fun p hp ↦ ?_) (μhat x₀)
    · have hmem : μhat (x i₀) ∈ xs := (Finset.mem_sort _).mpr (Finset.mem_image_of_mem _ hi₀)
      dsimp only [xs, Simg] at hmem; rw [hnil] at hmem; cases hmem
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort _).mp hp)
      exact empWeightedAvg_pos ⟨j, hj, rfl⟩ hv hb
  · refine ⟨signTestWeight c interp id, measurable_signTestWeight c hcont.measurable measurable_id,
      ?_⟩
    ext x₀; simp only [Function.comp_apply, signTestWeight_apply, id_eq]; rfl

/-- Direct mean-estimate-space exposure-weighted piecewise-linear interpolation
`μ̃^{boost}_{ℓ, B} : ℝ → ℝ` (`§4.4`). -/
noncomputable def meanWeightedInterp {ι 𝓧 : Type*} (S : Finset ι) (x : ι → 𝓧) (v : ι → ℝ)
    (μhat μboost : 𝓧 → ℝ) (m : ℝ) : ℝ :=
  piecewiseLinearInterp ((S.image fun i ↦ μhat (x i)).sort (· ≤ ·))
    (empWeightedAvg S x v μhat μboost) m

/-- Function-level unfolding of `meanWeightedInterp`. -/
theorem meanWeightedInterp_def {ι 𝓧 : Type*} (S : Finset ι) (x : ι → 𝓧) (v : ι → ℝ)
    (μhat μboost : 𝓧 → ℝ) :
    meanWeightedInterp S x v μhat μboost = fun m ↦
      piecewiseLinearInterp ((S.image fun i ↦ μhat (x i)).sort (· ≤ ·))
        (empWeightedAvg S x v μhat μboost) m := by rfl

/-- Pointwise evaluation of `meanWeightedInterp`. -/
@[simp, grind =] theorem meanWeightedInterp_apply {ι 𝓧 : Type*} (S : Finset ι) (x : ι → 𝓧)
    (v : ι → ℝ) (μhat μboost : 𝓧 → ℝ) (m : ℝ) :
    meanWeightedInterp S x v μhat μboost m =
      piecewiseLinearInterp ((S.image fun i ↦ μhat (x i)).sort (· ≤ ·))
        (empWeightedAvg S x v μhat μboost) m := by rfl

/-- Composition of `meanWeightedInterp` with `μhat` recovers `piecewiseLinearRecal`. -/
theorem meanWeightedInterp_comp_eq_piecewiseLinearRecal {ι 𝓧 : Type*} (S : Finset ι)
    (x : ι → 𝓧) (v : ι → ℝ) (μhat μboost : 𝓧 → ℝ) :
    meanWeightedInterp S x v μhat μboost ∘ μhat = piecewiseLinearRecal S x v μhat μboost := by
  rfl

/-- `meanWeightedInterp` agrees with `empWeightedAvg` at every realized knot `μhat (x i)` for
`i ∈ S` (`§4.4`). -/
theorem meanWeightedInterp_eq_of_mem {ι 𝓧 : Type*} (S : Finset ι) (x : ι → 𝓧) (v : ι → ℝ)
    (μhat μboost : 𝓧 → ℝ) {i : ι} (hi : i ∈ S) :
    meanWeightedInterp S x v μhat μboost (μhat (x i)) =
      empWeightedAvg S x v μhat μboost (μhat (x i)) :=
  piecewiseLinearInterp_eq_of_mem (Finset.sortedLT_sort (S.image fun j ↦ μhat (x j))) _
    ((Finset.mem_sort _).mpr (Finset.mem_image_of_mem (fun j ↦ μhat (x j)) hi))

/-- Strict positivity of `meanWeightedInterp` on all of `ℝ` under nonempty `S` and positive `v`,
`μboost` on `S`. -/
theorem meanWeightedInterp_pos {ι 𝓧 : Type*} {S : Finset ι} (hS : S.Nonempty) (x : ι → 𝓧)
    {v : ι → ℝ} (μhat μboost : 𝓧 → ℝ) (hv : ∀ i ∈ S, 0 < v i)
    (hb : ∀ i ∈ S, 0 < μboost (x i)) (m : ℝ) :
    0 < meanWeightedInterp S x v μhat μboost m := by
  obtain ⟨i₀, hi₀⟩ := hS
  refine piecewiseLinearInterp_pos (fun hnil ↦ ?_) _ (fun p hp ↦ ?_) m
  · have hmem : μhat (x i₀) ∈ (S.image fun i ↦ μhat (x i)).sort (· ≤ ·) :=
      (Finset.mem_sort _).mpr (Finset.mem_image_of_mem _ hi₀)
    rw [hnil] at hmem; cases hmem
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort _).mp hp)
    exact empWeightedAvg_pos ⟨j, hj, rfl⟩ hv hb

/-- Continuity of `meanWeightedInterp S x v μhat μboost` on `ℝ`. -/
@[fun_prop] theorem continuous_meanWeightedInterp {ι 𝓧 : Type*} (S : Finset ι) (x : ι → 𝓧)
    (v : ι → ℝ) (μhat μboost : 𝓧 → ℝ) :
    Continuous (meanWeightedInterp S x v μhat μboost) := by
  rw [meanWeightedInterp_def]
  exact continuous_piecewiseLinearInterp
    (Finset.sortedLT_sort (S.image fun i ↦ μhat (x i))).sortedLE _

/-- Borel measurability of `meanWeightedInterp S x v μhat μboost` on `ℝ`. -/
@[fun_prop] theorem measurable_meanWeightedInterp {ι 𝓧 : Type*} (S : Finset ι) (x : ι → 𝓧)
    (v : ι → ℝ) (μhat μboost : 𝓧 → ℝ) :
    Measurable (meanWeightedInterp S x v μhat μboost) :=
  (continuous_meanWeightedInterp S x v μhat μboost).measurable

/-- Left-endpoint clamping of `meanWeightedInterp`: for `m ≤ min_{i ∈ S} μhat(x i)`,
`meanWeightedInterp` takes the empirical weighted average at the minimum knot (`§3.4`, `§4.4`). -/
theorem meanWeightedInterp_of_le_min {ι 𝓧 : Type*} {S : Finset ι} (hS : S.Nonempty)
    (x : ι → 𝓧) (v : ι → ℝ) (μhat μboost : 𝓧 → ℝ) {m : ℝ}
    (hm : ∀ i ∈ S, m ≤ μhat (x i)) :
    meanWeightedInterp S x v μhat μboost m =
      empWeightedAvg S x v μhat μboost (S.inf' hS fun i ↦ μhat (x i)) := by
  let Simg : Finset ℝ := S.image fun i ↦ μhat (x i)
  let xs : List ℝ := Simg.sort (· ≤ ·)
  obtain ⟨i₀, hi₀⟩ := hS
  have hne : xs ≠ [] := by
    intro hnil
    have hmem : μhat (x i₀) ∈ xs := (Finset.mem_sort _).mpr (Finset.mem_image_of_mem _ hi₀)
    rw [hnil] at hmem; cases hmem
  have hm_xs : ∀ p ∈ xs, m ≤ p := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort _).mp hp)
    exact hm j hj
  have hhead_eq : xs.head hne = S.inf' ⟨i₀, hi₀⟩ fun i ↦ μhat (x i) := by
    have hhead_mem : xs.head hne ∈ xs := List.head_mem hne
    obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp ((Finset.mem_sort _).mp hhead_mem)
    obtain ⟨k, hk, hk_eq⟩ := Finset.exists_mem_eq_inf' ⟨i₀, hi₀⟩ (fun i ↦ μhat (x i))
    have hinf_mem : S.inf' ⟨i₀, hi₀⟩ (fun i ↦ μhat (x i)) ∈ xs :=
      hk_eq ▸ (Finset.mem_sort _).mpr (Finset.mem_image_of_mem _ hk)
    have hhead_le : xs.head hne ≤ S.inf' ⟨i₀, hi₀⟩ (fun i ↦ μhat (x i)) := by
      have haux : ∀ {l : List ℝ} (hl : l ≠ []) {p : ℝ}, l.Pairwise (· ≤ ·) → p ∈ l →
          l.head hl ≤ p := by
        intro l hl p hpw hp
        cases l with
        | nil => exact absurd rfl hl
        | cons a tl =>
          rcases List.mem_cons.mp hp with rfl | hmem
          · exact le_rfl
          · exact (List.pairwise_cons.mp hpw).1 p hmem
      exact haux hne (Finset.sortedLT_sort Simg).sortedLE.pairwise hinf_mem
    exact le_antisymm hhead_le (hj_eq ▸ Finset.inf'_le (fun i ↦ μhat (x i)) hj)
  rw [meanWeightedInterp_apply, piecewiseLinearInterp_of_le_head hne _ hm_xs, hhead_eq]

/-- Right-endpoint clamping of `meanWeightedInterp`: for `max_{i ∈ S} μhat(x i) ≤ m`,
`meanWeightedInterp` takes the empirical weighted average at the maximum knot (`§3.4`, `§4.4`). -/
theorem meanWeightedInterp_of_max_le {ι 𝓧 : Type*} {S : Finset ι} (hS : S.Nonempty)
    (x : ι → 𝓧) (v : ι → ℝ) (μhat μboost : 𝓧 → ℝ) {m : ℝ}
    (hm : ∀ i ∈ S, μhat (x i) ≤ m) :
    meanWeightedInterp S x v μhat μboost m =
      empWeightedAvg S x v μhat μboost (S.sup' hS fun i ↦ μhat (x i)) := by
  let Simg : Finset ℝ := S.image fun i ↦ μhat (x i)
  let xs : List ℝ := Simg.sort (· ≤ ·)
  obtain ⟨i₀, hi₀⟩ := hS
  have hne : xs ≠ [] := by
    intro hnil
    have hmem : μhat (x i₀) ∈ xs := (Finset.mem_sort _).mpr (Finset.mem_image_of_mem _ hi₀)
    rw [hnil] at hmem; cases hmem
  have hm_xs : ∀ p ∈ xs, p ≤ m := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort _).mp hp)
    exact hm j hj
  have hsort_lt : xs.SortedLT := Finset.sortedLT_sort Simg
  have hlast_eq : xs.getLast hne = S.sup' ⟨i₀, hi₀⟩ fun i ↦ μhat (x i) := by
    have hlast_mem : xs.getLast hne ∈ xs := List.getLast_mem hne
    obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp ((Finset.mem_sort _).mp hlast_mem)
    obtain ⟨k, hk, hk_eq⟩ := Finset.exists_mem_eq_sup' ⟨i₀, hi₀⟩ (fun i ↦ μhat (x i))
    have hsup_mem : S.sup' ⟨i₀, hi₀⟩ (fun i ↦ μhat (x i)) ∈ xs :=
      hk_eq ▸ (Finset.mem_sort _).mpr (Finset.mem_image_of_mem _ hk)
    exact le_antisymm (hj_eq ▸ Finset.le_sup' (fun i ↦ μhat (x i)) hj)
      (hsort_lt.sortedLE.pairwise.rel_getLast hsup_mem)
  rw [meanWeightedInterp_apply, piecewiseLinearInterp_of_last_le hne hsort_lt _ hm_xs, hlast_eq]

/-- With unit exposures `v = 1`, `empWeightedAvg` reduces to the unweighted cohort average
(`§3.4`). -/
theorem empWeightedAvg_one_eq_avg {ι 𝓧 : Type*} (S : Finset ι) (x : ι → 𝓧)
    (μhat μboost : 𝓧 → ℝ) (m : ℝ) :
    empWeightedAvg S x (fun _ ↦ 1) μhat μboost m =
      (∑ i ∈ S.filter (fun i ↦ μhat (x i) = m), μboost (x i)) /
        ((S.filter (fun i ↦ μhat (x i) = m)).card : ℝ) := by
  simp only [empWeightedAvg_apply, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Unweighted mean-estimate-space piecewise-linear interpolation `μ̃^{boost}_{ℓ, B} : ℝ → ℝ`
(`§3.4`). -/
noncomputable def meanUnweightedInterp {ι 𝓧 : Type*} (S : Finset ι) (x : ι → 𝓧)
    (μhat μboost : 𝓧 → ℝ) (m : ℝ) : ℝ :=
  meanWeightedInterp S x (fun _ ↦ 1) μhat μboost m

/-- Function-level unfolding of `meanUnweightedInterp`. -/
theorem meanUnweightedInterp_def {ι 𝓧 : Type*} (S : Finset ι) (x : ι → 𝓧)
    (μhat μboost : 𝓧 → ℝ) :
    meanUnweightedInterp S x μhat μboost = fun m ↦
      meanWeightedInterp S x (fun _ ↦ 1) μhat μboost m := by rfl

/-- Pointwise evaluation of `meanUnweightedInterp`. -/
@[simp, grind =] theorem meanUnweightedInterp_apply {ι 𝓧 : Type*} (S : Finset ι) (x : ι → 𝓧)
    (μhat μboost : 𝓧 → ℝ) (m : ℝ) :
    meanUnweightedInterp S x μhat μboost m =
      meanWeightedInterp S x (fun _ ↦ 1) μhat μboost m := by rfl

/-- `meanUnweightedInterp` agrees with the unweighted cohort average at every realized knot
`μhat (x i)` for `i ∈ S` (`§3.4`). -/
theorem meanUnweightedInterp_eq_of_mem {ι 𝓧 : Type*} (S : Finset ι) (x : ι → 𝓧)
    (μhat μboost : 𝓧 → ℝ) {i : ι} (hi : i ∈ S) :
    meanUnweightedInterp S x μhat μboost (μhat (x i)) =
      (∑ j ∈ S.filter (fun j ↦ μhat (x j) = μhat (x i)), μboost (x j)) /
        ((S.filter (fun j ↦ μhat (x j) = μhat (x i))).card : ℝ) := by
  rw [meanUnweightedInterp_apply, meanWeightedInterp_eq_of_mem S x _ μhat μboost hi,
    empWeightedAvg_one_eq_avg]

/-- Strict positivity of `meanUnweightedInterp` on all of `ℝ` under nonempty `S` and positive
`μboost` on `S`. -/
theorem meanUnweightedInterp_pos {ι 𝓧 : Type*} {S : Finset ι} (hS : S.Nonempty) (x : ι → 𝓧)
    (μhat μboost : 𝓧 → ℝ) (hb : ∀ i ∈ S, 0 < μboost (x i)) (m : ℝ) :
    0 < meanUnweightedInterp S x μhat μboost m :=
  meanWeightedInterp_pos hS x μhat μboost (fun _ _ ↦ one_pos) hb m

/-- Continuity of `meanUnweightedInterp S x μhat μboost` on `ℝ`. -/
@[fun_prop] theorem continuous_meanUnweightedInterp {ι 𝓧 : Type*} (S : Finset ι) (x : ι → 𝓧)
    (μhat μboost : 𝓧 → ℝ) :
    Continuous (meanUnweightedInterp S x μhat μboost) :=
  continuous_meanWeightedInterp S x (fun _ ↦ 1) μhat μboost

/-- Borel measurability of `meanUnweightedInterp S x μhat μboost` on `ℝ`. -/
@[fun_prop] theorem measurable_meanUnweightedInterp {ι 𝓧 : Type*} (S : Finset ι) (x : ι → 𝓧)
    (μhat μboost : 𝓧 → ℝ) :
    Measurable (meanUnweightedInterp S x μhat μboost) :=
  measurable_meanWeightedInterp S x (fun _ ↦ 1) μhat μboost

end PiecewiseLinearInterpolation

/-! ### Isotonic recalibration and monotone step extension -/

section IsotonicRecalibration

private lemma isotoneCone_shift_level {ι 𝓧 : Type*} [LE 𝓧] {x : ι → 𝓧} {f : ι → ℝ}
    (hf : f ∈ isotoneCone x) {ξ ε s : ℝ} (hs : |s| ≤ ε) (hsep : ∀ j, f j ≠ ξ → ε ≤ |f j - ξ|) :
    (fun j ↦ f j + if f j = ξ then s else 0) ∈ isotoneCone x := by
  intro a b hab; have hfab := hf hab
  by_cases ha : f a = ξ <;> by_cases hb : f b = ξ <;>
    simp only [ha, hb, ite_true, ite_false, add_zero]
  · exact le_rfl
  · linarith [hsep b hb, abs_of_pos (sub_pos.mpr (lt_of_le_of_ne (ha ▸ hfab) (Ne.symm hb))),
      (abs_le.mp hs).2]
  · linarith [hsep a ha, abs_of_neg (sub_neg.mpr (lt_of_le_of_ne (hb ▸ hfab) ha)),
      (abs_le.mp hs).1]
  · exact hfab

/-- On a finite type `ι` with `v > 0`, `isotoneLSE x v y` is empirically auto-calibrated. -/
theorem isEmpiricallyAutoCalibrated_isotoneLSE_univ {ι 𝓧 : Type*} [Fintype ι] [LE 𝓧]
    (x : ι → 𝓧) {v y : ι → ℝ} (hv : ∀ i, 0 < v i) :
    IsEmpiricallyAutoCalibrated y v (isotoneLSE x v y) Finset.univ := by
  classical
  rw [isEmpiricallyAutoCalibrated_iff]; intro ξ
  set f : ι → ℝ := isotoneLSE x v y
  have hf_cone : f ∈ isotoneCone x := isotoneLSE_mem_isotoneCone x v y
  have hf_var := (eq_isotoneLSE_iff_variational hv (x := x) (z := y) (f := f)).mp rfl
  let others : Finset ℝ := Finset.univ.image f \ {ξ}
  let ε : ℝ := if h : others.Nonempty then (others.inf' h fun η ↦ |η - ξ|) / 2 else 1
  have hε_pos : 0 < ε := by
    dsimp only [ε]; split_ifs with h
    · exact half_pos ((Finset.lt_inf'_iff h).mpr fun η hη ↦
        abs_pos.mpr (sub_ne_zero.mpr (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hη).2)))
    · exact one_pos
  have hε_sep : ∀ j : ι, f j ≠ ξ → ε ≤ |f j - ξ| := fun j hj ↦ by
    dsimp only [ε]
    have hj_mem : f j ∈ others := Finset.mem_sdiff.mpr
      ⟨Finset.mem_image_of_mem f (Finset.mem_univ j), Finset.notMem_singleton.mpr hj⟩
    split_ifs with h
    · linarith [Finset.inf'_le (fun η ↦ |η - ξ|) hj_mem, abs_nonneg (f j - ξ)]
    · exact absurd ⟨f j, hj_mem⟩ h
  let F : Finset ι := @Finset.filter ι (fun i ↦ f i = ξ) (Classical.decPred _) Finset.univ
  have hvar_shift : ∀ s : ℝ, |s| ≤ ε → s * ∑ j ∈ F, v j * (y j - f j) ≤ 0 := fun s hs ↦ by
    have hsum : ∑ j, v j * (y j - f j) * ((f j + if f j = ξ then s else 0) - f j) =
        s * ∑ j ∈ F, v j * (y j - f j) := by
      have heq : (fun j ↦ v j * (y j - f j) * ((f j + if f j = ξ then s else 0) - f j)) =
          fun j ↦ if f j = ξ then s * (v j * (y j - f j)) else 0 := by ext j; split_ifs <;> ring
      rw [heq, ← Finset.sum_filter, Finset.mul_sum]
    exact hsum ▸ hf_var.2 _ (isotoneCone_shift_level hf_cone hs hε_sep)
  have hp := hvar_shift ε (abs_of_pos hε_pos).le
  have hm := hvar_shift (-ε) (by rw [abs_neg, abs_of_pos hε_pos])
  have hres0 : ∑ j ∈ F, v j * (y j - f j) = 0 := by nlinarith
  rw [show ∑ j ∈ F, v j * (y j - f j) = (∑ j ∈ F, v j * y j) - ∑ j ∈ F, v j * f j from by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring, sub_eq_zero]
    at hres0
  exact hres0

/-- Empirical auto-calibration of `isotoneLSE` on the learning subtype `↥S` (`§4.3`). -/
theorem isEmpiricallyAutoCalibrated_isotoneLSE {ι 𝓧 : Type*} [Preorder 𝓧]
    (x : ι → 𝓧) {v y : ι → ℝ} (S : Finset ι) (hv : ∀ i ∈ S, 0 < v i) :
    IsEmpiricallyAutoCalibrated (fun j : ↥S ↦ y j.1) (fun j : ↥S ↦ v j.1)
      (isotoneLSE (fun j : ↥S ↦ x j.1) (fun j : ↥S ↦ v j.1) (fun j : ↥S ↦ y j.1))
      Finset.univ :=
  isEmpiricallyAutoCalibrated_isotoneLSE_univ (fun j : ↥S ↦ x j.1) (fun j : ↥S ↦ hv j.1 j.2)

/-- Empirical auto-calibration of the standard PAVA estimator `isotoneStandardPava` on `Fin m`. -/
theorem isEmpiricallyAutoCalibrated_isotoneStandardPava {m : ℕ} {w z : Fin m → ℝ}
    (hw : ∀ j, 0 < w j) :
    IsEmpiricallyAutoCalibrated z w (isotoneStandardPava w z) Finset.univ := by
  rw [isotoneStandardPava_eq_isotoneLSE hw]
  exact isEmpiricallyAutoCalibrated_isotoneLSE_univ (id : Fin m → Fin m) hw

/-- Scalar step-function extension of `f_iso : ↥L → ℝ` to all threshold values `t : ℝ` (`§4.3`). -/
noncomputable def isotoneStepFun {ι 𝓧 : Type*} (L : Finset ι) (x : ι → 𝓧)
    (μhat : 𝓧 → ℝ) (f_iso : ↥L → ℝ) (t : ℝ) : ℝ :=
  if hne : (Finset.univ.filter fun j : ↥L ↦ μhat (x j.1) ≤ t).Nonempty then
    (Finset.univ.filter fun j : ↥L ↦ μhat (x j.1) ≤ t).sup' hne f_iso
  else if hL : (Finset.univ : Finset ↥L).Nonempty then
    (Finset.univ : Finset ↥L).inf' hL f_iso else 0

/-- Function-level unfolding of `isotoneStepFun`. -/
theorem isotoneStepFun_def {ι 𝓧 : Type*} (L : Finset ι) (x : ι → 𝓧)
    (μhat : 𝓧 → ℝ) (f_iso : ↥L → ℝ) :
    isotoneStepFun L x μhat f_iso = fun t ↦
      if hne : (Finset.univ.filter fun j : ↥L ↦ μhat (x j.1) ≤ t).Nonempty then
        (Finset.univ.filter fun j : ↥L ↦ μhat (x j.1) ≤ t).sup' hne f_iso
      else if hL : (Finset.univ : Finset ↥L).Nonempty then
        (Finset.univ : Finset ↥L).inf' hL f_iso else 0 := by rfl

/-- Pointwise evaluation of `isotoneStepFun`. -/
@[simp, grind =] theorem isotoneStepFun_apply {ι 𝓧 : Type*} (L : Finset ι) (x : ι → 𝓧)
    (μhat : 𝓧 → ℝ) (f_iso : ↥L → ℝ) (t : ℝ) :
    isotoneStepFun L x μhat f_iso t =
      if hne : (Finset.univ.filter fun j : ↥L ↦ μhat (x j.1) ≤ t).Nonempty then
        (Finset.univ.filter fun j : ↥L ↦ μhat (x j.1) ≤ t).sup' hne f_iso
      else if hL : (Finset.univ : Finset ↥L).Nonempty then
        (Finset.univ : Finset ↥L).inf' hL f_iso else 0 := by rfl

private lemma isotoneStepFun_of_nonempty {ι 𝓧 : Type*} (L : Finset ι) (x : ι → 𝓧)
    (μhat : 𝓧 → ℝ) (f_iso : ↥L → ℝ) {t : ℝ}
    (h : (Finset.univ.filter fun j : ↥L ↦ μhat (x j.1) ≤ t).Nonempty) :
    isotoneStepFun L x μhat f_iso t =
      (Finset.univ.filter fun j : ↥L ↦ μhat (x j.1) ≤ t).sup' h f_iso := by
  rw [isotoneStepFun_apply]; split_ifs; rfl

private lemma isotoneStepFun_of_empty {ι 𝓧 : Type*} (L : Finset ι) (x : ι → 𝓧)
    (μhat : 𝓧 → ℝ) (f_iso : ↥L → ℝ) {t : ℝ}
    (h : ¬ (Finset.univ.filter fun j : ↥L ↦ μhat (x j.1) ≤ t).Nonempty) :
    isotoneStepFun L x μhat f_iso t =
      if hL : (Finset.univ : Finset ↥L).Nonempty then
        (Finset.univ : Finset ↥L).inf' hL f_iso else 0 := by
  rw [isotoneStepFun_apply]; split_ifs <;> rfl

/-- Step-function extension of isotonic values `f_iso : ↥L → ℝ` to `𝓧` via `μhat` (`§4.3`). -/
noncomputable def isotoneStepExt {ι 𝓧 : Type*} (L : Finset ι) (x : ι → 𝓧)
    (μhat : 𝓧 → ℝ) (f_iso : ↥L → ℝ) (x₀ : 𝓧) : ℝ :=
  isotoneStepFun L x μhat f_iso (μhat x₀)

/-- Function-level unfolding of `isotoneStepExt`. -/
theorem isotoneStepExt_def {ι 𝓧 : Type*} (L : Finset ι) (x : ι → 𝓧)
    (μhat : 𝓧 → ℝ) (f_iso : ↥L → ℝ) :
    isotoneStepExt L x μhat f_iso = fun x₀ ↦ isotoneStepFun L x μhat f_iso (μhat x₀) := by rfl

/-- Pointwise evaluation of `isotoneStepExt`. -/
@[simp, grind =] theorem isotoneStepExt_apply {ι 𝓧 : Type*} (L : Finset ι) (x : ι → 𝓧)
    (μhat : 𝓧 → ℝ) (f_iso : ↥L → ℝ) (x₀ : 𝓧) :
    isotoneStepExt L x μhat f_iso x₀ = isotoneStepFun L x μhat f_iso (μhat x₀) := by rfl

/-- `isotoneStepFun` is monotone on `ℝ` unconditionally. -/
theorem monotone_isotoneStepFun {ι 𝓧 : Type*} (L : Finset ι) (x : ι → 𝓧)
    (μhat : 𝓧 → ℝ) (f_iso : ↥L → ℝ) : Monotone (isotoneStepFun L x μhat f_iso) := by
  intro t₁ t₂ ht
  have hsub : (Finset.univ.filter fun j : ↥L ↦ μhat (x j.1) ≤ t₁) ⊆
      Finset.univ.filter fun j : ↥L ↦ μhat (x j.1) ≤ t₂ :=
    fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.trans ht⟩
  by_cases h₁ : (Finset.univ.filter fun j : ↥L ↦ μhat (x j.1) ≤ t₁).Nonempty
  · rw [isotoneStepFun_of_nonempty L x μhat f_iso h₁,
      isotoneStepFun_of_nonempty L x μhat f_iso (h₁.mono hsub)]
    exact Finset.sup'_mono f_iso hsub h₁
  · by_cases h₂ : (Finset.univ.filter fun j : ↥L ↦ μhat (x j.1) ≤ t₂).Nonempty
    · rw [isotoneStepFun_of_empty L x μhat f_iso h₁, isotoneStepFun_of_nonempty L x μhat f_iso h₂]
      obtain ⟨j₀, hj₀⟩ := h₂; split_ifs with hL
      · exact (Finset.inf'_le f_iso (Finset.mem_univ j₀)).trans (Finset.le_sup' f_iso hj₀)
      · exact absurd ⟨j₀, Finset.mem_univ j₀⟩ hL
    · rw [isotoneStepFun_of_empty L x μhat f_iso h₁, isotoneStepFun_of_empty L x μhat f_iso h₂]

/-- Monotonicity of `isotoneStepExt` in `μhat`. -/
theorem isotoneStepExt_mono {ι 𝓧 : Type*} (L : Finset ι) (x : ι → 𝓧)
    (μhat : 𝓧 → ℝ) (f_iso : ↥L → ℝ) {x₁ x₂ : 𝓧} (h : μhat x₁ ≤ μhat x₂) :
    isotoneStepExt L x μhat f_iso x₁ ≤ isotoneStepExt L x μhat f_iso x₂ :=
  monotone_isotoneStepFun L x μhat f_iso h

/-- Factorization property of `isotoneStepExt`: equal `μhat` values yield equal predictions. -/
theorem isotoneStepExt_eq_of_eq {ι 𝓧 : Type*} (L : Finset ι) (x : ι → 𝓧)
    (μhat : 𝓧 → ℝ) (f_iso : ↥L → ℝ) {x₁ x₂ : 𝓧} (h : μhat x₁ = μhat x₂) :
    isotoneStepExt L x μhat f_iso x₁ = isotoneStepExt L x μhat f_iso x₂ :=
  congrArg (isotoneStepFun L x μhat f_iso) h

/-- Agreement of `isotoneStepExt` with `f_iso` on every learning sample `j : ↥L` when
`f_iso ∈ isotoneCone (fun k : ↥L ↦ μhat (x k.1))`. -/
theorem isotoneStepExt_eq_of_mem {ι 𝓧 : Type*} (L : Finset ι) (x : ι → 𝓧)
    (μhat : 𝓧 → ℝ) {f_iso : ↥L → ℝ}
    (hf : f_iso ∈ isotoneCone (fun k : ↥L ↦ μhat (x k.1))) (j : ↥L) :
    isotoneStepExt L x μhat f_iso (x j.1) = f_iso j := by
  have hj_mem : j ∈ Finset.univ.filter fun k : ↥L ↦ μhat (x k.1) ≤ μhat (x j.1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_rfl⟩
  rw [isotoneStepExt_apply, isotoneStepFun_of_nonempty L x μhat f_iso ⟨j, hj_mem⟩]
  exact le_antisymm
    (Finset.sup'_le ⟨j, hj_mem⟩ f_iso fun k hk ↦ hf (Finset.mem_filter.mp hk).2)
    (Finset.le_sup' f_iso hj_mem)

/-- Measurability of `isotoneStepExt L x μhat f_iso` whenever `μhat` is measurable. -/
@[fun_prop] theorem measurable_isotoneStepExt {ι 𝓧 : Type*} [MeasurableSpace 𝓧]
    (L : Finset ι) (x : ι → 𝓧) {μhat : 𝓧 → ℝ} (f_iso : ↥L → ℝ) (hμ : Measurable μhat) :
    Measurable (isotoneStepExt L x μhat f_iso) := by
  rw [isotoneStepExt_def]; exact (monotone_isotoneStepFun L x μhat f_iso).measurable.comp hμ

/-- Positivity of `isotoneStepExt` when `L` is nonempty and `f_iso` is positive on `↥L`. -/
theorem isotoneStepExt_pos {ι 𝓧 : Type*} {L : Finset ι} (hL : L.Nonempty) (x : ι → 𝓧)
    (μhat : 𝓧 → ℝ) {f_iso : ↥L → ℝ} (hf : ∀ j : ↥L, 0 < f_iso j) (x₀ : 𝓧) :
    0 < isotoneStepExt L x μhat f_iso x₀ := by
  rw [isotoneStepExt_apply]
  by_cases hne : (Finset.univ.filter fun j : ↥L ↦ μhat (x j.1) ≤ μhat x₀).Nonempty
  · rw [isotoneStepFun_of_nonempty L x μhat f_iso hne]
    obtain ⟨j₀, hj₀⟩ := hne; exact lt_of_lt_of_le (hf j₀) (Finset.le_sup' f_iso hj₀)
  · rw [isotoneStepFun_of_empty L x μhat f_iso hne]; obtain ⟨i₀, hi₀⟩ := hL
    have hL' : (Finset.univ : Finset ↥L).Nonempty := ⟨⟨i₀, hi₀⟩, Finset.mem_univ _⟩
    split_ifs; exact (Finset.lt_inf'_iff hL').mpr fun j _ ↦ hf j

/-- The isotonic recalibration step extension `isotoneStepExt` evaluated at `isotoneLSE` on `L`
is empirically auto-calibrated on `L` (`§4.3`). -/
theorem isEmpiricallyAutoCalibrated_isotoneStepExt {ι 𝓧 : Type*}
    (x : ι → 𝓧) {v y : ι → ℝ} (L : Finset ι) (μhat : 𝓧 → ℝ) (hv : ∀ i ∈ L, 0 < v i) :
    IsEmpiricallyAutoCalibrated y v
      (fun i ↦ isotoneStepExt L x μhat
        (isotoneLSE (fun j : ↥L ↦ μhat (x j.1)) (fun j : ↥L ↦ v j.1) (fun j : ↥L ↦ y j.1))
        (x i)) L := by
  classical
  set f_iso :=
    isotoneLSE (fun j : ↥L ↦ μhat (x j.1)) (fun j : ↥L ↦ v j.1) (fun j : ↥L ↦ y j.1)
  have hf_cone : f_iso ∈ isotoneCone (fun j : ↥L ↦ μhat (x j.1)) :=
    isotoneLSE_mem_isotoneCone _ _ _
  have hac := isEmpiricallyAutoCalibrated_isotoneLSE_univ
    (fun j : ↥L ↦ μhat (x j.1)) (y := fun j : ↥L ↦ y j.1) (fun j : ↥L ↦ hv j.1 j.2)
  rw [isEmpiricallyAutoCalibrated_iff] at hac ⊢; intro ξ
  have hL_eq : ∀ (φ : ι → ℝ) (ψ : ↥L → ℝ), (∀ j : ↥L, φ j.1 = ψ j) →
      ∑ i ∈ (@Finset.filter ι (fun i ↦ isotoneStepExt L x μhat f_iso (x i) = ξ)
        (Classical.decPred _) L), φ i =
      ∑ j ∈ (@Finset.filter ↥L (fun j ↦ f_iso j = ξ)
        (Classical.decPred _) Finset.univ), ψ j := by
    intro φ ψ hφψ
    refine Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).1⟩) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun ⟨j, hjL⟩ hj ↦ ?_)
      (fun i hi ↦ hφψ ⟨i, (Finset.mem_filter.mp hi).1⟩)
    · rw [Finset.mem_filter] at hi ⊢
      rw [isotoneStepExt_eq_of_mem L x μhat hf_cone ⟨i, hi.1⟩] at hi
      exact ⟨Finset.mem_univ _, hi.2⟩
    · refine ⟨j, Finset.mem_filter.mpr ⟨hjL, ?_⟩, rfl⟩
      rw [isotoneStepExt_eq_of_mem L x μhat hf_cone ⟨j, hjL⟩]; exact (Finset.mem_filter.mp hj).2
  rw [hL_eq (fun i ↦ v i * y i) (fun j ↦ v j.1 * y j.1) fun _ ↦ rfl,
    hL_eq (fun i ↦ v i * isotoneStepExt L x μhat f_iso (x i)) (fun j ↦ v j.1 * f_iso j)
      fun j ↦ congrArg (v j.1 * ·) (isotoneStepExt_eq_of_mem L x μhat hf_cone j)]
  simpa only [f_iso] using hac ξ

end IsotonicRecalibration

/-! ### Convex blend model `widehat{μ}^δ` -/

section ConvexBlend

/-- Convex blend `widehat{μ}^δ(x) = δ * μ₁(x) + (1 - δ) * μ₀(x)` (`Eq. (eq delta)`). -/
noncomputable def convexBlendModel {𝓧 : Type*} (δ : ℝ) (μ₁ μ₀ : 𝓧 → ℝ) (x : 𝓧) : ℝ :=
  δ * μ₁ x + (1 - δ) * μ₀ x

/-- Function-level unfolding of `convexBlendModel`. -/
theorem convexBlendModel_def {𝓧 : Type*} (δ : ℝ) (μ₁ μ₀ : 𝓧 → ℝ) :
    convexBlendModel δ μ₁ μ₀ = fun x ↦ δ * μ₁ x + (1 - δ) * μ₀ x := by rfl

/-- Pointwise evaluation of `convexBlendModel`. -/
@[simp, grind =] theorem convexBlendModel_apply {𝓧 : Type*} (δ : ℝ) (μ₁ μ₀ : 𝓧 → ℝ) (x : 𝓧) :
    convexBlendModel δ μ₁ μ₀ x = δ * μ₁ x + (1 - δ) * μ₀ x := by rfl

/-- Endpoint `δ = 0`: `convexBlendModel 0 μ₁ μ₀ = μ₀`. -/
@[simp, grind =] theorem convexBlendModel_zero {𝓧 : Type*} (μ₁ μ₀ : 𝓧 → ℝ) :
    convexBlendModel 0 μ₁ μ₀ = μ₀ := by ext x; simp [convexBlendModel_apply]

/-- Endpoint `δ = 1`: `convexBlendModel 1 μ₁ μ₀ = μ₁`. -/
@[simp, grind =] theorem convexBlendModel_one {𝓧 : Type*} (μ₁ μ₀ : 𝓧 → ℝ) :
    convexBlendModel 1 μ₁ μ₀ = μ₁ := by ext x; simp [convexBlendModel_apply]

/-- Measurability of `convexBlendModel δ μ₁ μ₀` when `μ₁` and `μ₀` are measurable. -/
@[fun_prop] theorem measurable_convexBlendModel {𝓧 : Type*} [MeasurableSpace 𝓧] (δ : ℝ)
    {μ₁ μ₀ : 𝓧 → ℝ} (h₁ : Measurable μ₁) (h₀ : Measurable μ₀) :
    Measurable (convexBlendModel δ μ₁ μ₀) := by
  rw [convexBlendModel_def]; exact (measurable_const.mul h₁).add (measurable_const.mul h₀)

/-- Positivity of `convexBlendModel δ μ₁ μ₀` for `δ ∈ [0, 1]` and strictly positive models. -/
theorem convexBlendModel_pos {𝓧 : Type*} {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    {μ₁ μ₀ : 𝓧 → ℝ} (h₁ : ∀ x, 0 < μ₁ x) (h₀ : ∀ x, 0 < μ₀ x) (x : 𝓧) :
    0 < convexBlendModel δ μ₁ μ₀ x := by
  rw [convexBlendModel_apply]
  rcases eq_or_lt_of_le hδ₀ with rfl | hpos
  · simpa using h₀ x
  · linarith [mul_pos hpos (h₁ x), mul_nonneg (sub_nonneg.mpr hδ₁) (h₀ x).le]

/-- Quadratic scaling of `𝔼[(widehat{μ}^δ(X) - μ₀(X))^2]` (`Eq. (eq delta)`). -/
theorem sq_integral_sub_convexBlendModel
    {Ω 𝓧 : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → 𝓧) (δ : ℝ) (μ₁ μ₀ : 𝓧 → ℝ) :
    ∫ ω, (convexBlendModel δ μ₁ μ₀ (X ω) - μ₀ (X ω)) ^ 2 ∂P =
      δ ^ 2 * ∫ ω, (μ₁ (X ω) - μ₀ (X ω)) ^ 2 ∂P := by
  rw [show (fun ω ↦ (convexBlendModel δ μ₁ μ₀ (X ω) - μ₀ (X ω)) ^ 2) =
      fun ω ↦ δ ^ 2 * (μ₁ (X ω) - μ₀ (X ω)) ^ 2 from
    funext fun ω ↦ by rw [convexBlendModel_apply]; ring, integral_const_mul]

/-- Monotonicity of `𝔼[(widehat{μ}^δ(X) - μ₀(X))^2]` in `δ ≥ 0` (`§4.5`). -/
theorem sq_integral_sub_convexBlendModel_mono
    {Ω 𝓧 : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → 𝓧)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ : δ₁ ≤ δ₂) (μ₁ μ₀ : 𝓧 → ℝ) :
    ∫ ω, (convexBlendModel δ₁ μ₁ μ₀ (X ω) - μ₀ (X ω)) ^ 2 ∂P ≤
      ∫ ω, (convexBlendModel δ₂ μ₁ μ₀ (X ω) - μ₀ (X ω)) ^ 2 ∂P := by
  rw [sq_integral_sub_convexBlendModel, sq_integral_sub_convexBlendModel]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ₁ hδ 2) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Orthogonal `L²` risk splitting of `convexBlendModel δ μ₁ μ₀` when `μ₀` is calibrated. -/
theorem sq_integral_sub_convexBlendModel_eq_add_of_isCalibrated
    {Ω 𝓧 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝓧} {Y : Ω → ℝ}
    {μ₁ μ₀ : 𝓧 → ℝ} (hX : Measurable X) (hY : MemLp Y 2 P)
    (hcal₀ : IsCalibrated P X Y μ₀) (h₁ : Measurable μ₁)
    (hμ₁ : MemLp (μ₁ ∘ X) 2 P) (δ : ℝ) :
    ∫ ω, (Y ω - convexBlendModel δ μ₁ μ₀ (X ω)) ^ 2 ∂P =
      ∫ ω, (Y ω - μ₀ (X ω)) ^ 2 ∂P + δ ^ 2 * ∫ ω, (μ₁ (X ω) - μ₀ (X ω)) ^ 2 ∂P := by
  have hblend_mem : MemLp (convexBlendModel δ μ₁ μ₀ ∘ X) 2 P := by
    rw [show convexBlendModel δ μ₁ μ₀ ∘ X = δ • (μ₁ ∘ X) + (1 - δ) • (μ₀ ∘ X) from
      funext fun ω ↦ by simp [convexBlendModel_apply]]
    exact (hμ₁.const_smul δ).add ((hcal₀.memLp_comp hY).const_smul (1 - δ))
  rw [sq_integral_sub_eq_add_of_isCalibrated hX hY hcal₀
      (measurable_convexBlendModel δ h₁ hcal₀.measurable) hblend_mem,
    show (fun ω ↦ (μ₀ (X ω) - convexBlendModel δ μ₁ μ₀ (X ω)) ^ 2) =
      fun ω ↦ (convexBlendModel δ μ₁ μ₀ (X ω) - μ₀ (X ω)) ^ 2 from funext fun ω ↦ by ring,
    sq_integral_sub_convexBlendModel]

end ConvexBlend

end Papers.arxiv_2606_08084
