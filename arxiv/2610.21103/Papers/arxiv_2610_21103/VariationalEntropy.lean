module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanuka Eshima, Amedeo Roberto Esposito,
   Andrea Paudice, "A One-Sided McDiarmid-Type Inequality for Heavy Tails via Reverse KL
   Tensorization", arXiv:2610.21103, https://arxiv.org/abs/2610.21103. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LogSobolev.Entropy
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.Measure.Count
public import TauCeti.InformationTheory.KullbackLeibler.Variational

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Conditional Projection Pythagorean Identity and Donsker–Varadhan Formula

This module formalizes the entropy and Kullback–Leibler variational results from the Mathematical
Results appendix of `arXiv:2610.21103`, formalized in Lean under standard Lean axioms:

1. **Pythagorean identity for conditional projections**: for a probability density `f ≥ 0` on
   `(Ω, mΩ, μ)` with `f * log f ∈ L¹(μ)` and a sub-σ-algebra `mG ≤ mΩ`, we establish absolute
   continuity `f μ ≪ μ[f | mG] μ`, integrability `μ[f | mG] * log μ[f | mG] ∈ L¹(μ)`, and the
   exact identity `klDiv (f μ) (μ[f | mG] μ) = ENNReal.ofReal (μ.entropy f - μ.entropy μ[f | mG])`.
2. **Donsker–Varadhan variational formula**: density and measure upper bounds
   `∫ ρ f dμ - ∫ ρ log ρ dμ ≤ log ∫ exp f dμ` and `∫ f dν - (klDiv ν μ).toReal ≤ log ∫ exp f dμ`,
   the exact supremum identity `sSup {∫ f dν - (klDiv ν μ).toReal | ...} = log ∫ exp f dμ` under
   the sole moment condition `exp ∘ f ∈ L¹(μ)`, attainment at the exponentially tilted measure
   `μ.tilted f` under `f ∈ L¹(μ.tilted f)` (or almost-sure upper boundedness), and an explicit
   counterexample on `ℕ` showing why those integrability/finiteness hypotheses cannot be omitted.
3. **Reverse tilted KL identity**: exact log-moment generating function representation of
   `klDiv Q (Q.tilted f)` when `f ≤ 0` almost surely and `f ∈ L¹(Q)`.

## Main declarations

* `Papers.arxiv_2610_21103.withDensity_absolutelyContinuous_withDensity_condExp`,
  `Papers.arxiv_2610_21103.integrable_condExp_mul_log`,
  `Papers.arxiv_2610_21103.klDiv_withDensity_condExp_eq_entropy_sub`,
  `Papers.arxiv_2610_21103.toReal_klDiv_withDensity_condExp_eq_entropy_sub`.
* `Papers.arxiv_2610_21103.donskerVaradhan_density_le`,
  `Papers.arxiv_2610_21103.donskerVaradhan_measure_le`,
  `Papers.arxiv_2610_21103.donskerVaradhan_sSup_eq`,
  `Papers.arxiv_2610_21103.donskerVaradhan_tilted_attainment`,
  `Papers.arxiv_2610_21103.donskerVaradhan_tilted_attainment_of_ae_le`.
* `Papers.arxiv_2610_21103.dvCounterexampleMeasure`,
  `Papers.arxiv_2610_21103.dvCounterexampleFun`,
  `Papers.arxiv_2610_21103.dvCounterexample_refutes_unconditional_DV`.
* `Papers.arxiv_2610_21103.klDiv_withDensity_div_eq_ofReal`,
  `Papers.arxiv_2610_21103.klDiv_self_tilted_eq_ofReal`.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2610.21103`): `\label{lem:pythagoras}`, and the reverse tilted
  divergence formula in `\label{sec:reverse_kl}` /
  `\label{app:rKL_rigorous}`.

## Formalization Notes

* Lemma C.2 (`\label{lem:DV}`, `main_arxiv.tex:2337–2351`): the source statement omits the
  integrability and finite-KL hypotheses required to exclude the indeterminate form `+∞ - (+∞)`
  (witnessed on `ℕ` by `dvCounterexampleMeasure` and `dvCounterexampleFun`, where
  `exp ∘ f ∈ L¹(μ)` yet `f ∉ L¹(μ.tilted f)`, `klDiv (μ.tilted f) μ = ⊤`, and both `ρ * f` and
  `ρ * log ρ` fail integrability under `μ`). See `README.md#formalization-notes`.
-/

public section

open MeasureTheory ProbabilityTheory Real InformationTheory Set Filter Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_21103

/-! ### Pythagorean identity for conditional projections -/

section Pythagoras

private lemma measurable_of_le {α : Type*} (β : Type*) (m₁ m₂ : MeasurableSpace α)
    [MeasurableSpace β] (hm : m₁ ≤ m₂) {f : α → β} (hf : @Measurable α β m₁ _ f) :
    @Measurable α β m₂ _ f := hf.mono hm le_rfl

/-- Lower bound `-e⁻¹ ≤ x * log x` for all `x ≥ 0` (with `0 * log 0 = 0`). -/
theorem neg_inv_exp_one_le_mul_log {x : ℝ} (hx : 0 ≤ x) :
    -(Real.exp 1)⁻¹ ≤ x * Real.log x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp only [zero_mul]; exact neg_nonpos.2 (inv_nonneg.2 (Real.exp_pos 1).le)
  · have hlog := Real.one_sub_inv_le_log_of_pos (mul_pos hx_pos (Real.exp_pos 1))
    rw [Real.log_mul hx_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hlog
    have h2 := mul_le_mul_of_nonneg_left
      (show -(x * Real.exp 1)⁻¹ ≤ Real.log x by linarith) hx_pos.le
    have h3 : x * -(x * Real.exp 1)⁻¹ = -(Real.exp 1)⁻¹ := by
      have hxne : x ≠ 0 := hx_pos.ne'; field_simp
    rwa [h3] at h2

private lemma convexOn_max_mul_log_zero :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x ↦ max (x * Real.log x) 0) :=
  ⟨convex_Ici 0, fun _ hx _ hy _ _ ha hb hab ↦ max_le ((convexOn_mul_log.2 hx hy ha hb hab).trans
    (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)))
    (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))⟩

private lemma mul_max_log_zero_eq {x : ℝ} (hx : 0 ≤ x) :
    x * max (Real.log x) 0 = max (x * Real.log x) 0 := by
  rcases le_total (Real.log x) 0 with hlog | hlog
  · rw [max_eq_right hlog, mul_zero, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hx hlog)]
  · rw [max_eq_left hlog, max_eq_left (mul_nonneg hx hlog)]

private lemma mul_max_neg_log_zero_le {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ x * max (-Real.log x) 0 ∧ x * max (-Real.log x) 0 ≤ (Real.exp 1)⁻¹ := by
  refine ⟨mul_nonneg hx (le_max_right _ _), ?_⟩
  rcases le_total (Real.log x) 0 with hlog | hlog
  · rw [max_eq_left (neg_nonneg.2 hlog), mul_neg]; linarith [neg_inv_exp_one_le_mul_log hx]
  · rw [max_eq_right (neg_nonpos.2 hlog), mul_zero]; positivity

private lemma lintegral_mul_condLExp {Ω : Type*} {mG mΩ : MeasurableSpace Ω}
    (hmG : mG ≤ mΩ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {w : Ω → ℝ≥0∞} (hw : Measurable[mG] w) {X : Ω → ℝ≥0∞} (hX : Measurable X) :
    ∫⁻ x, w x * μ⁻[X | mG] x ∂μ = ∫⁻ x, w x * X x ∂μ := by
  revert w; apply @Measurable.ennreal_induction Ω mG
  · intro c s hs
    have h1 : (fun x ↦ s.indicator (fun _ ↦ c) x * μ⁻[X | mG] x) =
        s.indicator (fun x ↦ c * μ⁻[X | mG] x) := by ext x; by_cases hx : x ∈ s <;> simp [hx]
    have h2 : (fun x ↦ s.indicator (fun _ ↦ c) x * X x) =
        s.indicator (fun x ↦ c * X x) := by ext x; by_cases hx : x ∈ s <;> simp [hx]
    rw [h1, h2, lintegral_indicator (hmG s hs), lintegral_indicator (hmG s hs),
      lintegral_const_mul _ (measurable_condLExp' mG μ X), lintegral_const_mul _ hX,
      setLIntegral_condLExp hmG μ X hs]
  · intro f g _ hmf _ hf hg; have hfm := measurable_of_le ℝ≥0∞ mG mΩ hmG hmf
    simp only [Pi.add_apply, add_mul]
    rw [lintegral_add_left (f := fun x ↦ f x * μ⁻[X | mG] x)
        (hfm.mul (measurable_condLExp' mG μ X)),
      lintegral_add_left (f := fun x ↦ f x * X x) (hfm.mul hX), hf, hg]
  · intro f hmf hmono ih
    have hfm : ∀ n, Measurable fun x ↦ f n x * μ⁻[X | mG] x :=
      fun n ↦ (measurable_of_le ℝ≥0∞ mG mΩ hmG (hmf n)).mul (measurable_condLExp' mG μ X)
    have hfmX : ∀ n, Measurable fun x ↦ f n x * X x :=
      fun n ↦ (measurable_of_le ℝ≥0∞ mG mΩ hmG (hmf n)).mul hX
    simp only [ENNReal.iSup_mul]
    rw [lintegral_iSup hfm (fun m n hmn x ↦ mul_le_mul_of_nonneg_right (hmono hmn x) zero_le),
      lintegral_iSup hfmX (fun m n hmn x ↦ mul_le_mul_of_nonneg_right (hmono hmn x) zero_le)]
    simp_rw [ih]

private lemma integrable_of_integral_eq_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {f : Ω → ℝ} (hf_int1 : ∫ x, f x ∂μ = 1) : Integrable f μ := by
  by_contra h; rw [integral_undef h] at hf_int1; norm_num at hf_int1

private lemma ae_eq_zero_of_condExp_nonpos {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf_nonneg : 0 ≤ᵐ[μ] f)
    (hf_int : Integrable f μ) {mG : MeasurableSpace Ω} (hmG : mG ≤ mΩ) :
    ∀ᵐ x ∂μ, (μ[f | mG]) x ≤ 0 → f x = 0 := by
  set fG := μ[f | mG]; set N : Set Ω := {x | fG x ≤ 0}
  have hN : MeasurableSet[mG] N :=
    measurableSet_le stronglyMeasurable_condExp.measurable measurable_const
  have hfG_N0 : ∀ᵐ x ∂μ.restrict N, fG x = 0 := by
    rw [ae_restrict_iff' (hmG N hN)]
    exact (condExp_nonneg hf_nonneg).mono fun x hx hxN ↦ le_antisymm hxN hx
  have hint_fN : ∫ x in N, f x ∂μ = 0 := by
    rw [← setIntegral_condExp hmG hf_int hN, integral_congr_ae hfG_N0, integral_zero]
  exact (ae_restrict_iff' (hmG N hN)).1 ((integral_eq_zero_iff_of_nonneg_ae
    (ae_restrict_of_ae hf_nonneg) hf_int.integrableOn).1 hint_fN)

/-- **Absolute continuity under conditional expectation projection**: if `f ≥ 0` is a measurable
probability density on `(Ω, mΩ, μ)` and `mG ≤ mΩ`, then `f μ ≪ μ[f | mG] μ`. -/
theorem withDensity_absolutelyContinuous_withDensity_condExp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : 0 ≤ᵐ[μ] f) (hf_int1 : ∫ x, f x ∂μ = 1)
    {mG : MeasurableSpace Ω} (hmG : mG ≤ mΩ) :
    (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) ≪
      (μ.withDensity fun x ↦ ENNReal.ofReal ((μ[f | mG]) x)) := by
  have h_imp := ae_eq_zero_of_condExp_nonpos hf_nonneg (integrable_of_integral_eq_one hf_int1) hmG
  have hfG_measG : Measurable[mG] (μ[f | mG]) := stronglyMeasurable_condExp.measurable
  have hfG_meas := measurable_of_le ℝ mG mΩ hmG hfG_measG
  refine Measure.AbsolutelyContinuous.mk fun s hs hs_zero ↦ ?_
  rw [withDensity_apply _ hs, setLIntegral_eq_zero_iff' hs hfG_meas.ennreal_ofReal.aemeasurable]
    at hs_zero
  rw [withDensity_apply _ hs, setLIntegral_eq_zero_iff' hs hf_meas.ennreal_ofReal.aemeasurable]
  filter_upwards [hs_zero, h_imp] with x hx0 himp hxs
  rw [ENNReal.ofReal_eq_zero] at hx0 ⊢; rw [himp (hx0 hxs)]

/-- **Integrability of conditional density entropy**: if `f ≥ 0` and `f * log f` are `μ`-integrable
on a probability space `(Ω, mΩ, μ)`, then `μ[f | mG] * log μ[f | mG]` is also `μ`-integrable for any
sub-σ-algebra `mG ≤ mΩ`. -/
theorem integrable_condExp_mul_log {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf_nonneg : 0 ≤ᵐ[μ] f)
    (hf_int : Integrable f μ) (hf_log : Integrable (fun x ↦ f x * Real.log (f x)) μ)
    {mG : MeasurableSpace Ω} (hmG : mG ≤ mΩ) :
    Integrable (fun x ↦ (μ[f | mG]) x * Real.log ((μ[f | mG]) x)) μ := by
  set fG := μ[f | mG]
  have hfG_measG : Measurable[mG] fG := stronglyMeasurable_condExp.measurable
  have hfG_meas := measurable_of_le ℝ mG mΩ hmG hfG_measG
  let psi : ℝ → ℝ := fun x ↦ max (x * Real.log x) 0
  have hpsi_cont : Continuous psi := continuous_mul_log.max continuous_const
  have hpsi_int : Integrable (psi ∘ f) μ := integrable_of_le_of_le
    (hpsi_cont.comp_aestronglyMeasurable hf_int.aestronglyMeasurable)
    (ae_of_all _ fun _ ↦ le_max_right _ _)
    (ae_of_all _ fun _ ↦ max_le (le_abs_self _) (abs_nonneg _)) (integrable_const 0) hf_log.norm
  have hjensen : psi ∘ fG ≤ᵐ[μ] μ[psi ∘ f | mG] :=
    convexOn_max_mul_log_zero.map_condExp_le hmG hpsi_cont.continuousOn.lowerSemicontinuousOn
      (hf_nonneg.mono fun _ hx ↦ hx) isClosed_Ici hf_int hpsi_int
  refine integrable_of_le_of_le (hfG_meas.mul hfG_meas.log).aestronglyMeasurable
    ((condExp_nonneg hf_nonneg).mono fun _ hx ↦ neg_inv_exp_one_le_mul_log hx)
    (hjensen.mono fun _ hx ↦ (le_max_left _ _).trans hx)
    (integrable_const (-(Real.exp 1)⁻¹)) integrable_condExp

private lemma integral_mul_max_condExp_eq {Ω : Type*} {mG mΩ : MeasurableSpace Ω}
    (hmG : mG ≤ mΩ) (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : 0 ≤ᵐ[μ] f) (hf_int : Integrable f μ)
    {g : Ω → ℝ} (hg : Measurable[mG] g)
    (hfG_int : Integrable (fun x ↦ (μ[f | mG]) x * max (g x) 0) μ) :
    Integrable (fun x ↦ f x * max (g x) 0) μ ∧
      ∫ x, f x * max (g x) 0 ∂μ = ∫ x, (μ[f | mG]) x * max (g x) 0 ∂μ := by
  have hg_meas := measurable_of_le ℝ mG mΩ hmG hg
  let w : Ω → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (max (g x) 0)
  have hw : Measurable[mG] w := (hg.max measurable_const).ennreal_ofReal
  have h_pull : ∫⁻ x, ENNReal.ofReal (f x * max (g x) 0) ∂μ =
      ∫⁻ x, ENNReal.ofReal ((μ[f | mG]) x * max (g x) 0) ∂μ := calc
    ∫⁻ x, ENNReal.ofReal (f x * max (g x) 0) ∂μ = ∫⁻ x, w x * ENNReal.ofReal (f x) ∂μ :=
      lintegral_congr_ae (hf_nonneg.mono fun x (hx : 0 ≤ f x) ↦ by
        dsimp only [w]; rw [ENNReal.ofReal_mul hx, mul_comm])
    _ = ∫⁻ x, w x * μ⁻[fun y ↦ ENNReal.ofReal (f y) | mG] x ∂μ :=
      (lintegral_mul_condLExp hmG μ hw hf_meas.ennreal_ofReal).symm
    _ = ∫⁻ x, ENNReal.ofReal ((μ[f | mG]) x * max (g x) 0) ∂μ :=
      lintegral_congr_ae ((condLExp_ofReal mG hf_int hf_nonneg).mono fun x hx ↦ by
        dsimp only [w] at hx ⊢; rw [hx, ← ENNReal.ofReal_mul (le_max_right (g x) 0), mul_comm])
  have hp1 : 0 ≤ᵐ[μ] fun x ↦ f x * max (g x) 0 :=
    hf_nonneg.mono fun _ hx ↦ mul_nonneg hx (le_max_right _ _)
  have hp2 : 0 ≤ᵐ[μ] fun x ↦ (μ[f | mG]) x * max (g x) 0 :=
    (condExp_nonneg hf_nonneg).mono fun _ hx ↦ mul_nonneg hx (le_max_right _ _)
  have hf_max_int : Integrable (fun x ↦ f x * max (g x) 0) μ := by
    refine (lintegral_ofReal_ne_top_iff_integrable
      (hf_meas.mul (hg_meas.max measurable_const)).aestronglyMeasurable hp1).1 ?_
    have h_pull' : ∫⁻ a, ENNReal.ofReal ((f * fun a ↦ max (g a) 0) a) ∂μ =
        ∫⁻ x, ENNReal.ofReal ((μ[f | mG]) x * max (g x) 0) ∂μ := h_pull
    rw [h_pull', ← ofReal_integral_eq_lintegral_ofReal hfG_int hp2]; exact ENNReal.ofReal_ne_top
  refine ⟨hf_max_int, ?_⟩
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hp1) (integral_nonneg_of_ae hp2),
    ofReal_integral_eq_lintegral_ofReal hf_max_int hp1,
    ofReal_integral_eq_lintegral_ofReal hfG_int hp2, h_pull]

private lemma toReal_klDiv_nonneg_of_ac {Ω : Type*} [MeasurableSpace Ω]
    {ν₁ ν₂ : Measure Ω} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hν₁ν₂ : ν₁ ≪ ν₂) (hllr_int : Integrable (llr ν₁ ν₂) ν₁) :
    (InformationTheory.klDiv ν₁ ν₂).toReal = ∫ x, llr ν₁ ν₂ x ∂ν₁ ∧ 0 ≤ ∫ x, llr ν₁ ν₂ x ∂ν₁ := by
  let ρ : Ω → ℝ := fun x ↦ (ν₁.rnDeriv ν₂ x).toReal
  have hρ_int1 : ∫ x, ρ x ∂ν₂ = 1 := by rw [Measure.integral_toReal_rnDeriv hν₁ν₂, probReal_univ]
  have hρ_log_eq : (fun x ↦ ρ x * Real.log (ρ x)) =ᵐ[ν₂]
      fun x ↦ (ν₁.rnDeriv ν₂ x).toReal • llr ν₁ ν₂ x :=
    ae_of_all _ fun x ↦ by dsimp only [ρ]; rw [smul_eq_mul]; rfl
  have hρ_log : Integrable (fun x ↦ ρ x * Real.log (ρ x)) ν₂ :=
    ((integrable_rnDeriv_smul_iff hν₁ν₂).2 hllr_int).congr hρ_log_eq.symm
  have h_ent_nn := Measure.integral_mul_sub_mul_log_integral_exp_le_entropy
    (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg) (integrable_of_integral_eq_one hρ_int1) hρ_log
    (by simp : Integrable (fun x : Ω ↦ ρ x * 0) ν₂) (integrable_const (Real.exp 0))
  simp only [mul_zero, integral_zero, Real.exp_zero, integral_const, probReal_univ,
    smul_eq_mul, one_mul, Real.log_one, sub_zero, Measure.entropy_def] at h_ent_nn
  dsimp only [ρ] at hρ_int1
  rw [hρ_int1, Real.log_one, mul_zero, sub_zero, integral_congr_ae hρ_log_eq,
    integral_rnDeriv_smul hν₁ν₂] at h_ent_nn
  exact ⟨by rw [toReal_klDiv hν₁ν₂ hllr_int, probReal_univ, probReal_univ, add_sub_cancel_right],
    h_ent_nn⟩

/-- Kullback–Leibler divergence between probability measures defined by densities `b` and `ℓ`
with respect to a common probability measure `μ`. -/
theorem klDiv_withDensity_div_eq_ofReal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {b ℓ : Ω → ℝ} (hb_meas : Measurable b) (hℓ_meas : Measurable ℓ)
    (hb_nn : 0 ≤ᵐ[μ] b) (hℓ_nn : 0 ≤ᵐ[μ] ℓ) (hb_int1 : ∫ x, b x ∂μ = 1)
    (hℓ_int1 : ∫ x, ℓ x ∂μ = 1) (h_imp : ∀ᵐ x ∂μ, ℓ x ≤ 0 → b x = 0)
    (h_int : Integrable (fun x ↦ b x * Real.log (b x / ℓ x)) μ) :
    InformationTheory.klDiv (μ.withDensity fun x ↦ ENNReal.ofReal (b x))
        (μ.withDensity fun x ↦ ENNReal.ofReal (ℓ x)) =
      ENNReal.ofReal (∫ x, b x * Real.log (b x / ℓ x) ∂μ) ∧
      0 ≤ ∫ x, b x * Real.log (b x / ℓ x) ∂μ := by
  let νb := μ.withDensity fun x ↦ ENNReal.ofReal (b x)
  let νℓ := μ.withDensity fun x ↦ ENNReal.ofReal (ℓ x)
  have hνb_prob : IsProbabilityMeasure νb := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hb_int1) hb_nn,
      hb_int1, ENNReal.ofReal_one]⟩
  have hνℓ_prob : IsProbabilityMeasure νℓ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hℓ_int1) hℓ_nn,
      hℓ_int1, ENNReal.ofReal_one]⟩
  have hνb_ac : νb ≪ νℓ := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hs_zero ↦ ?_
    rw [withDensity_apply _ hs, setLIntegral_eq_zero_iff' hs hℓ_meas.ennreal_ofReal.aemeasurable]
      at hs_zero
    rw [withDensity_apply _ hs, setLIntegral_eq_zero_iff' hs hb_meas.ennreal_ofReal.aemeasurable]
    filter_upwards [hs_zero, h_imp] with x hx0 himp hxs
    rw [ENNReal.ofReal_eq_zero] at hx0 ⊢; rw [himp (hx0 hxs)]
  let r : Ω → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (b x / ℓ x)
  have hr_meas : Measurable r := (hb_meas.div hℓ_meas).ennreal_ofReal
  have hνℓ_r : νℓ.withDensity r = νb := by
    rw [← withDensity_mul μ hℓ_meas.ennreal_ofReal hr_meas]
    refine withDensity_congr_ae (by
      filter_upwards [hb_nn, hℓ_nn, h_imp] with x hbx hℓx hzero
      rcases hℓx.eq_or_lt with hℓ0 | hℓ_pos
      · have hℓ0' : ℓ x = 0 := hℓ0.symm; simp [r, hℓ0', hzero hℓ0'.le]
      · simp only [Pi.mul_apply, r]
        rw [← ENNReal.ofReal_mul hℓ_pos.le, mul_div_cancel₀ _ hℓ_pos.ne'])
  have h_llr_ae : (fun x ↦ b x * llr νb νℓ x) =ᵐ[μ] fun x ↦ b x * Real.log (b x / ℓ x) := by
    have hrn := hνb_ac.ae_eq (hνℓ_r ▸ Measure.rnDeriv_withDensity νℓ hr_meas)
    filter_upwards [hb_nn, hℓ_nn, h_imp, (ae_withDensity_iff hb_meas.ennreal_ofReal).1 hrn]
      with x hbx hℓx hzero h_rn
    rcases hbx.eq_or_lt with hbx0 | hbx_pos
    · rw [← hbx0]; simp
    · have hℓ_pos : 0 < ℓ x := lt_of_not_ge fun hle ↦ hbx_pos.ne' (hzero hle)
      rw [llr, h_rn (ENNReal.ofReal_pos.2 hbx_pos).ne',
        ENNReal.toReal_ofReal (div_nonneg hbx_pos.le hℓ_pos.le)]
  have hllr_int : Integrable (llr νb νℓ) νb := by
    rw [integrable_withDensity_iff_integrable_smul₀' hb_meas.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine h_int.congr ?_
    filter_upwards [hb_nn, h_llr_ae] with x hbx hllr
    have hbx' : 0 ≤ b x := hbx
    simp only [smul_eq_mul, ENNReal.toReal_ofReal hbx']
    exact hllr.symm
  have h_int_llr_eq : ∫ x, llr νb νℓ x ∂νb = ∫ x, b x * Real.log (b x / ℓ x) ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hb_meas.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [hb_nn, h_llr_ae] with x hbx hllr
    have hbx' : 0 ≤ b x := hbx
    simp only [smul_eq_mul, ENNReal.toReal_ofReal hbx']
    exact hllr
  obtain ⟨_, h_int_nn⟩ := toReal_klDiv_nonneg_of_ac hνb_ac hllr_int
  refine ⟨?_, h_int_llr_eq ▸ h_int_nn⟩
  rw [klDiv_of_ac_of_integrable hνb_ac hllr_int, probReal_univ, probReal_univ,
    add_sub_cancel_right, h_int_llr_eq]

private lemma klDiv_withDensity_condExp_aux {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : 0 ≤ᵐ[μ] f) (hf_int1 : ∫ x, f x ∂μ = 1)
    (hf_log : Integrable (fun x ↦ f x * Real.log (f x)) μ)
    {mG : MeasurableSpace Ω} (hmG : mG ≤ mΩ) :
    InformationTheory.klDiv (μ.withDensity fun x ↦ ENNReal.ofReal (f x))
        (μ.withDensity fun x ↦ ENNReal.ofReal ((μ[f | mG]) x)) =
      ENNReal.ofReal (μ.entropy f - μ.entropy (μ[f | mG])) ∧
    0 ≤ μ.entropy f - μ.entropy (μ[f | mG]) := by
  set fG := μ[f | mG]; have hf_int := integrable_of_integral_eq_one hf_int1
  have hfG_measG : Measurable[mG] fG := stronglyMeasurable_condExp.measurable
  have hfG_meas := measurable_of_le ℝ mG mΩ hmG hfG_measG
  have hfG_nn : 0 ≤ᵐ[μ] fG := condExp_nonneg hf_nonneg
  have hfG_int1 : ∫ x, fG x ∂μ = 1 := (integral_condExp hmG).trans hf_int1
  have hfG_log := integrable_condExp_mul_log hf_nonneg hf_int hf_log hmG
  have hfG_pos_int : Integrable (fun x ↦ fG x * max (Real.log (fG x)) 0) μ :=
    (integrable_of_le_of_le ((continuous_mul_log.max
      continuous_const).comp_aestronglyMeasurable hfG_meas.aestronglyMeasurable)
      (ae_of_all _ fun _ ↦ le_max_right _ _) (ae_of_all _ fun _ ↦ max_le (le_abs_self _)
      (abs_nonneg _)) (integrable_const 0) hfG_log.norm).congr
      (hfG_nn.mono fun _ hx ↦ (mul_max_log_zero_eq hx).symm)
  have hfG_neg_int : Integrable (fun x ↦ fG x * max (-Real.log (fG x)) 0) μ :=
    integrable_of_le_of_le
      (hfG_meas.aestronglyMeasurable.mul
        (hfG_meas.log.neg.max measurable_const).aestronglyMeasurable)
      (hfG_nn.mono fun _ hx ↦ (mul_max_neg_log_zero_le hx).1)
      (hfG_nn.mono fun _ hx ↦ (mul_max_neg_log_zero_le hx).2)
      (integrable_const 0) (integrable_const (Real.exp 1)⁻¹)
  obtain ⟨hf_pos_int, hint_pos⟩ :=
    integral_mul_max_condExp_eq hmG μ hf_meas hf_nonneg hf_int hfG_measG.log hfG_pos_int
  have hneg_measG : Measurable[mG] (fun x ↦ -Real.log (fG x)) := hfG_measG.log.neg
  obtain ⟨hf_neg_int, hint_neg⟩ :=
    integral_mul_max_condExp_eq hmG μ hf_meas hf_nonneg hf_int hneg_measG hfG_neg_int
  have hf_log_fG_eq : (fun x ↦ f x * Real.log (fG x)) =
      fun x ↦ f x * max (Real.log (fG x)) 0 - f x * max (-Real.log (fG x)) 0 := by
    ext x; rw [← mul_sub, max_zero_sub_max_neg_zero_eq_self]
  have hfG_log_fG_eq : (fun x ↦ fG x * Real.log (fG x)) =
      fun x ↦ fG x * max (Real.log (fG x)) 0 - fG x * max (-Real.log (fG x)) 0 := by
    ext x; rw [← mul_sub, max_zero_sub_max_neg_zero_eq_self]
  have hf_log_fG_int : Integrable (fun x ↦ f x * Real.log (fG x)) μ :=
    hf_log_fG_eq ▸ hf_pos_int.sub hf_neg_int
  have hint_eq : ∫ x, f x * Real.log (fG x) ∂μ = ∫ x, fG x * Real.log (fG x) ∂μ := by
    rw [hf_log_fG_eq, hfG_log_fG_eq, integral_sub hf_pos_int hf_neg_int,
      integral_sub hfG_pos_int hfG_neg_int]
    exact congrArg₂ (· - ·) hint_pos hint_neg
  have h_imp := ae_eq_zero_of_condExp_nonpos hf_nonneg hf_int hmG
  have h_div_ae : (fun x ↦ f x * Real.log (f x / fG x)) =ᵐ[μ]
      fun x ↦ f x * Real.log (f x) - f x * Real.log (fG x) := by
    filter_upwards [hf_nonneg, hfG_nn, h_imp] with x hfx hfgx hzero
    rcases hfx.eq_or_lt with hfx0 | hfx_pos
    · rw [← hfx0]; simp
    · rw [Real.log_div hfx_pos.ne' (lt_of_not_ge fun hle ↦ hfx_pos.ne' (hzero hle)).ne']; ring
  have h_div_int := (hf_log.sub hf_log_fG_int).congr h_div_ae.symm
  have h_int_eq : ∫ x, f x * Real.log (f x / fG x) ∂μ = μ.entropy f - μ.entropy fG := by
    rw [integral_congr_ae h_div_ae, integral_sub hf_log hf_log_fG_int, hint_eq,
      Measure.entropy_def, Measure.entropy_def, hf_int1, hfG_int1, Real.log_one]
    simp only [mul_zero, sub_zero]
  obtain ⟨hkl, hnn⟩ := @klDiv_withDensity_div_eq_ofReal Ω mΩ μ _ f fG hf_meas hfG_meas
    hf_nonneg hfG_nn hf_int1 hfG_int1 h_imp h_div_int
  exact ⟨h_int_eq ▸ hkl, h_int_eq ▸ hnn⟩

/-- **Pythagorean identity for conditional projections**: for a measurable probability density
`f ≥ 0` on `(Ω, mΩ, μ)` with `f * log f ∈ L¹(μ)` and a sub-σ-algebra `mG ≤ mΩ`, the Kullback–Leibler
divergence from `f μ` to `μ[f | mG] μ` equals
`ENNReal.ofReal (μ.entropy f - μ.entropy μ[f | mG])`. -/
theorem klDiv_withDensity_condExp_eq_entropy_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : 0 ≤ᵐ[μ] f) (hf_int1 : ∫ x, f x ∂μ = 1)
    (hf_log : Integrable (fun x ↦ f x * Real.log (f x)) μ)
    {mG : MeasurableSpace Ω} (hmG : mG ≤ mΩ) :
    InformationTheory.klDiv (μ.withDensity fun x ↦ ENNReal.ofReal (f x))
        (μ.withDensity fun x ↦ ENNReal.ofReal ((μ[f | mG]) x)) =
      ENNReal.ofReal (μ.entropy f - μ.entropy (μ[f | mG])) :=
  (klDiv_withDensity_condExp_aux hf_meas hf_nonneg hf_int1 hf_log hmG).1

/-- Real-valued form of the Pythagorean identity for conditional projections. -/
theorem toReal_klDiv_withDensity_condExp_eq_entropy_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : 0 ≤ᵐ[μ] f) (hf_int1 : ∫ x, f x ∂μ = 1)
    (hf_log : Integrable (fun x ↦ f x * Real.log (f x)) μ)
    {mG : MeasurableSpace Ω} (hmG : mG ≤ mΩ) :
    (InformationTheory.klDiv (μ.withDensity fun x ↦ ENNReal.ofReal (f x))
        (μ.withDensity fun x ↦ ENNReal.ofReal ((μ[f | mG]) x))).toReal =
      μ.entropy f - μ.entropy (μ[f | mG]) := by
  obtain ⟨h1, h2⟩ := klDiv_withDensity_condExp_aux hf_meas hf_nonneg hf_int1 hf_log hmG
  rw [h1, ENNReal.toReal_ofReal h2]

end Pythagoras

/-! ### Donsker–Varadhan variational formula and reverse tilted KL identity -/

section DonskerVaradhan

/-- **Donsker–Varadhan variational inequality (density form)**: on a probability space
`(Ω, mΩ, μ)`, for any `f` with `exp ∘ f ∈ L¹(μ)` and any nonnegative density `ρ` with
`∫ ρ dμ = 1`, `ρ * f ∈ L¹(μ)`, and `ρ * log ρ ∈ L¹(μ)`, we have
`∫ ρ f dμ - ∫ ρ log ρ dμ ≤ log ∫ exp f dμ`. -/
theorem donskerVaradhan_density_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f ρ : Ω → ℝ}
    (hef : Integrable (fun x ↦ Real.exp (f x)) μ)
    (hρ_nonneg : ∀ x, 0 ≤ ρ x) (hρ_int1 : ∫ x, ρ x ∂μ = 1)
    (hρf : Integrable (fun x ↦ ρ x * f x) μ)
    (hρlog : Integrable (fun x ↦ ρ x * Real.log (ρ x)) μ) :
    ∫ x, ρ x * f x ∂μ - ∫ x, ρ x * Real.log (ρ x) ∂μ ≤ Real.log (∫ x, Real.exp (f x) ∂μ) := by
  have h_dv := Measure.integral_mul_sub_mul_log_integral_exp_le_entropy
    (ae_of_all _ hρ_nonneg) (integrable_of_integral_eq_one hρ_int1) hρlog hρf hef
  rw [hρ_int1, one_mul, Measure.entropy_def, hρ_int1, Real.log_one, mul_zero, sub_zero] at h_dv
  linarith

/-- **Donsker–Varadhan variational inequality (measure form)**: for probability measures `ν, μ`
with `klDiv ν μ ≠ ⊤` and integrable `f ∈ L¹(ν)`, `exp ∘ f ∈ L¹(μ)`, we have
`∫ f dν - (klDiv ν μ).toReal ≤ log ∫ exp f dμ`. -/
theorem donskerVaradhan_measure_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : Ω → ℝ}
    (hfν : Integrable f ν) (hef : Integrable (fun x ↦ Real.exp (f x)) μ)
    (hkl : InformationTheory.klDiv ν μ ≠ ⊤) :
    ∫ x, f x ∂ν - (InformationTheory.klDiv ν μ).toReal ≤ Real.log (∫ x, Real.exp (f x) ∂μ) := by
  have h_le : ∫ x, f x ∂ν - Real.log (∫ x, Real.exp (f x) ∂μ) ≤
      (InformationTheory.klDiv ν μ).toReal := (ENNReal.ofReal_le_iff_le_toReal hkl).1
    (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (μ := ν) (ν := μ) hfν hef)
  linarith

/-- **Donsker–Varadhan variational formula (supremum form)**: for a probability measure `μ` and any
measurable function `f` with `exp ∘ f ∈ L¹(μ)`, `log ∫ exp f dμ` equals the supremum of
`∫ f dν - (klDiv ν μ).toReal` over all probability measures `ν ≪ μ` with `f ∈ L¹(ν)` and
`klDiv ν μ ≠ ⊤`. -/
theorem donskerVaradhan_sSup_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Measurable f) (hef : Integrable (fun x ↦ Real.exp (f x)) μ) :
    sSup {r : ℝ | ∃ ν : Measure Ω, IsProbabilityMeasure ν ∧ ν ≪ μ ∧ Integrable f ν ∧
        InformationTheory.klDiv ν μ ≠ ⊤ ∧
        r = ∫ x, f x ∂ν - (InformationTheory.klDiv ν μ).toReal} =
      Real.log (∫ x, Real.exp (f x) ∂μ) := by
  let S : Set ℝ := {r : ℝ | ∃ ν : Measure Ω, IsProbabilityMeasure ν ∧ ν ≪ μ ∧ Integrable f ν ∧
    InformationTheory.klDiv ν μ ≠ ⊤ ∧ r = ∫ x, f x ∂ν - (InformationTheory.klDiv ν μ).toReal}
  change sSup S = Real.log (∫ x, Real.exp (f x) ∂μ)
  have hub : ∀ r ∈ S, r ≤ Real.log (∫ x, Real.exp (f x) ∂μ) := by
    rintro r ⟨ν, hprob, _, hfν, hkl, rfl⟩
    exact donskerVaradhan_measure_le hfν hef hkl
  have hbdd : BddAbove S := ⟨Real.log (∫ x, Real.exp (f x) ∂μ), hub⟩
  let A : ℕ → Set Ω := fun M ↦ {x | |f x| ≤ (M : ℝ)}
  have hA_meas : ∀ M, MeasurableSet (A M) :=
    fun M ↦ measurableSet_le hf.norm measurable_const
  have hA_mono : Monotone A := by
    intro M N hMN x hx
    have hx' : |f x| ≤ (M : ℝ) := hx
    exact le_trans hx' (Nat.cast_le.2 hMN)
  have hA_union : (⋃ M : ℕ, A M) = Set.univ := by
    ext x
    simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true, A]
    exact exists_nat_ge |f x|
  have hex_M₀ : ∃ M₀ : ℕ, 0 < μ (A M₀) := by
    by_contra! hzero
    have hnull : μ Set.univ = 0 := by
      rw [← hA_union]; exact measure_iUnion_null fun M ↦ nonpos_iff_eq_zero.1 (hzero M)
    simp at hnull
  obtain ⟨M₀, hM₀_pos⟩ := hex_M₀
  let Z : ℕ → ℝ := fun M ↦ ∫ x in A M, Real.exp (f x) ∂μ
  have hZ_mem : ∀ M ≥ M₀, 0 < Z M ∧ Real.log (Z M) ∈ S := by
    intro M hM
    have hμAM_pos : 0 < μ (A M) := lt_of_lt_of_le hM₀_pos (measure_mono (hA_mono hM))
    have hZM_pos : 0 < Z M := by
      refine (integral_pos_iff_support_of_nonneg_ae
        (ae_of_all _ fun x ↦ (Real.exp_pos (f x)).le) hef.integrableOn).2 ?_
      rw [Function.support_eq_univ (fun x ↦ (Real.exp_pos (f x)).ne'),
        Measure.restrict_apply MeasurableSet.univ, univ_inter]
      exact hμAM_pos
    let ρ : Ω → ℝ := (A M).indicator fun x ↦ Real.exp (f x) / Z M
    have hρ_meas : Measurable ρ := (hf.exp.div_const (Z M)).indicator (hA_meas M)
    have hρ_nn : ∀ x, 0 ≤ ρ x := fun x ↦ Set.indicator_nonneg
      (fun _ _ ↦ div_nonneg (Real.exp_pos _).le hZM_pos.le) x
    have hρ_le : ∀ x, ρ x ≤ Real.exp (M : ℝ) / Z M := fun x ↦ by
      by_cases hx : x ∈ A M
      · have hx' : |f x| ≤ (M : ℝ) := hx
        simp only [ρ, hx, indicator_of_mem]
        exact div_le_div_of_nonneg_right (Real.exp_le_exp.2 ((le_abs_self _).trans hx')) hZM_pos.le
      · simp only [ρ, hx, not_false_eq_true, indicator_of_notMem]
        exact div_nonneg (Real.exp_pos _).le hZM_pos.le
    have hρ_int1 : ∫ x, ρ x ∂μ = 1 := by
      dsimp only [ρ]; rw [integral_indicator (hA_meas M), integral_div]
      exact div_self hZM_pos.ne'
    let ν : Measure Ω := μ.withDensity fun x ↦ ENNReal.ofReal (ρ x)
    have hν_prob : IsProbabilityMeasure ν := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hρ_int1)
          (ae_of_all _ hρ_nn), hρ_int1, ENNReal.ofReal_one]⟩
    have hνμ : ν ≪ μ := withDensity_absolutelyContinuous μ _
    have hρf_int : Integrable (fun x ↦ ρ x * f x) μ := by
      refine Integrable.of_bound (hρ_meas.mul hf).aestronglyMeasurable
        ((Real.exp (M : ℝ) / Z M) * (M : ℝ)) (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ A M
      · have hx' : |f x| ≤ (M : ℝ) := hx
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn x)]
        exact mul_le_mul (hρ_le x) hx' (abs_nonneg _) (div_nonneg (Real.exp_pos _).le hZM_pos.le)
      · simp only [ρ, hx, not_false_eq_true, indicator_of_notMem, zero_mul, norm_zero]
        positivity
    have hfν : Integrable f ν := by
      rw [integrable_withDensity_iff_integrable_smul₀' hρ_meas.ennreal_ofReal.aemeasurable
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      exact hρf_int.congr (ae_of_all _ fun x ↦ by
        simp [ENNReal.toReal_ofReal (hρ_nn x), smul_eq_mul])
    have h_int_fν : ∫ x, f x ∂ν = ∫ x, ρ x * f x ∂μ := by
      rw [integral_withDensity_eq_integral_toReal_smul₀ hρ_meas.ennreal_ofReal.aemeasurable
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        simp [ENNReal.toReal_ofReal (hρ_nn x), smul_eq_mul])
    have hρlog_eq : (fun x ↦ ρ x * Real.log (ρ x / (1 : ℝ))) =
        fun x ↦ ρ x * f x - Real.log (Z M) * ρ x := by
      ext x; by_cases hx : x ∈ A M
      · simp only [ρ, hx, indicator_of_mem, div_one,
          Real.log_div (Real.exp_pos _).ne' hZM_pos.ne', Real.log_exp]; ring
      · simp [ρ, hx]
    have hρlog_int : Integrable (fun x ↦ ρ x * Real.log (ρ x / (1 : ℝ))) μ := by
      rw [hρlog_eq]
      exact hρf_int.sub ((integrable_of_integral_eq_one hρ_int1).const_mul _)
    obtain ⟨hkl_eq, hkl_nn⟩ := klDiv_withDensity_div_eq_ofReal μ hρ_meas measurable_const
      (ae_of_all _ hρ_nn) (ae_of_all _ fun _ ↦ zero_le_one) hρ_int1 (by simp)
      (ae_of_all _ fun _ hle ↦ absurd hle (by norm_num)) hρlog_int
    have hμ_one : (μ.withDensity fun _ : Ω ↦ ENNReal.ofReal (1 : ℝ)) = μ := by simp
    rw [hμ_one] at hkl_eq
    refine ⟨hZM_pos, ν, hν_prob, hνμ, hfν, hkl_eq ▸ ENNReal.ofReal_ne_top, ?_⟩
    rw [hkl_eq, ENNReal.toReal_ofReal hkl_nn, h_int_fν, hρlog_eq,
      integral_sub hρf_int ((integrable_of_integral_eq_one hρ_int1).const_mul _),
      integral_const_mul, hρ_int1, mul_one]
    ring
  have hS_ne : S.Nonempty := ⟨Real.log (Z M₀), (hZ_mem M₀ le_rfl).2⟩
  refine le_antisymm (csSup_le hS_ne hub) ?_
  have hZ_tend : Tendsto Z atTop (𝓝 (∫ x, Real.exp (f x) ∂μ)) := by
    refine (tendsto_integral_of_dominated_convergence (fun x ↦ Real.exp (f x))
      (fun M ↦ (hf.exp.indicator (hA_meas M)).aestronglyMeasurable) hef
      (fun M ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)).congr
      fun M ↦ integral_indicator (hA_meas M)
    · by_cases hx : x ∈ A M
      · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_of_pos (Real.exp_pos (f x))]
      · rw [indicator_of_notMem hx, norm_zero]; exact (Real.exp_pos (f x)).le
    · obtain ⟨N, hN⟩ := exists_nat_ge |f x|
      have hxN : x ∈ A N := hN
      exact tendsto_atTop_of_eventually_const (i₀ := N) fun M hMN ↦
        indicator_of_mem (hA_mono hMN hxN) _
  have hlog_tend : Tendsto (fun M ↦ Real.log (Z M)) atTop
      (𝓝 (Real.log (∫ x, Real.exp (f x) ∂μ))) :=
    (Real.continuousAt_log (integral_exp_pos hef).ne').tendsto.comp hZ_tend
  exact le_of_tendsto hlog_tend
    (eventually_atTop.2 ⟨M₀, fun M hM ↦ le_csSup hbdd (hZ_mem M hM).2⟩)

/-- **Attainment of the Donsker–Varadhan bound at the exponentially tilted measure**: when
`exp ∘ f ∈ L¹(μ)` and `f ∈ L¹(μ.tilted f)`, the tilted probability measure `μ.tilted f`
attains equality `∫ f d(μ.tilted f) - (klDiv (μ.tilted f) μ).toReal = log ∫ exp f dμ`. -/
theorem donskerVaradhan_tilted_attainment {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hef : Integrable (fun x ↦ Real.exp (f x)) μ)
    (hf_tilt : Integrable f (μ.tilted f)) :
    ∫ x, f x ∂(μ.tilted f) - (InformationTheory.klDiv (μ.tilted f) μ).toReal =
      Real.log (∫ x, Real.exp (f x) ∂μ) := by
  let ν := μ.tilted f
  change ∫ x, f x ∂ν - (InformationTheory.klDiv ν μ).toReal = Real.log (∫ x, Real.exp (f x) ∂μ)
  have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_tilted hef
  have hνμ : ν ≪ μ := tilted_absolutelyContinuous μ f
  have h_llr_ae : llr ν μ =ᵐ[ν] fun x ↦ f x - Real.log (∫ y, Real.exp (f y) ∂μ) :=
    hνμ.ae_eq (log_rnDeriv_tilted_left_self hef)
  have h_llr_int : Integrable (llr ν μ) ν := (hf_tilt.sub (integrable_const _)).congr h_llr_ae.symm
  rw [toReal_klDiv hνμ h_llr_int, probReal_univ, Measure.real_def, measure_univ,
    ENNReal.toReal_one, add_sub_cancel_right, integral_congr_ae h_llr_ae,
    integral_sub hf_tilt (integrable_const _), integral_const, Measure.real_def,
    measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  ring

/-- When `f` is `μ`-almost surely bounded above, both `exp ∘ f` under `μ` and `f` under
`μ.tilted f` are integrable, and `μ.tilted f` attains the Donsker–Varadhan equality. -/
theorem donskerVaradhan_tilted_attainment_of_ae_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Measurable f) {C : ℝ} (hf_le : ∀ᵐ x ∂μ, f x ≤ C) :
    ∫ x, f x ∂(μ.tilted f) - (InformationTheory.klDiv (μ.tilted f) μ).toReal =
      Real.log (∫ x, Real.exp (f x) ∂μ) := by
  have hef : Integrable (fun x ↦ Real.exp (f x)) μ :=
    Integrable.of_bound hf.exp.aestronglyMeasurable (Real.exp C) (hf_le.mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.2 hx)
  have hf_tilt : Integrable f (μ.tilted f) := by
    rw [integrable_tilted_iff hef f]
    refine Integrable.of_bound (hf.exp.smul hf).aestronglyMeasurable
      (Real.exp C * ((Real.exp 1)⁻¹ + |C|)) (hf_le.mono fun x hx ↦ ?_)
    have hu : f x - C ≤ 0 := sub_nonpos.2 hx
    have hexp_mul_le : Real.exp (f x - C) * |f x - C| ≤ (Real.exp 1)⁻¹ := by
      rw [abs_of_nonpos hu, mul_neg]
      have hlog := neg_inv_exp_one_le_mul_log (Real.exp_pos (f x - C)).le
      rw [Real.log_exp] at hlog; linarith
    have hfx_eq : f x = C + (f x - C) := by ring
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    conv_lhs => rw [hfx_eq, Real.exp_add, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos C).le
    calc Real.exp (f x - C) * |C + (f x - C)|
        ≤ Real.exp (f x - C) * (|C| + |f x - C|) :=
          mul_le_mul_of_nonneg_left (abs_add_le C (f x - C)) (Real.exp_pos _).le
      _ = Real.exp (f x - C) * |f x - C| + Real.exp (f x - C) * |C| := by ring
      _ ≤ (Real.exp 1)⁻¹ + 1 * |C| := add_le_add hexp_mul_le
          (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.2 hu) (abs_nonneg C))
      _ = (Real.exp 1)⁻¹ + |C| := by ring
  exact donskerVaradhan_tilted_attainment hef hf_tilt

/-- Geometric probability measure `μ({k}) = 2 ^ (-(k + 1))` on `ℕ` witnessing the `+∞ - (+∞)`
integrability gap when no extra integrability or finite-KL conditions are assumed in the
Donsker–Varadhan variational statement. -/
noncomputable def dvCounterexampleMeasure : Measure ℕ :=
  Measure.count.withDensity fun k : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (k + 1)

/-- Definitional unfolding of `dvCounterexampleMeasure`. -/
theorem dvCounterexampleMeasure_def :
    dvCounterexampleMeasure = Measure.count.withDensity fun k : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
  rfl

/-- `dvCounterexampleMeasure` is a probability measure on `ℕ`. -/
instance instIsProbabilityMeasureDVCounterexample :
    IsProbabilityMeasure dvCounterexampleMeasure := ⟨by
  rw [dvCounterexampleMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_count]
  have hpow : (fun k : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (k + 1)) = fun k : ℕ ↦ (2⁻¹ : ℝ≥0∞) * (2⁻¹) ^ k :=
    funext fun k ↦ pow_succ' _ k
  have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ :=
    ENNReal.sub_eq_of_eq_add (by norm_num) ENNReal.inv_two_add_inv_two.symm
  rw [hpow, ENNReal.tsum_mul_left, ENNReal.tsum_geometric (2⁻¹ : ℝ≥0∞), hsub,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩

/-- Observable `f(k) = (k + 1) * log 2 - 2 * log (k + 1) + 1` on `ℕ`, for which `exp ∘ f` is
integrable under `dvCounterexampleMeasure` while both `𝔼_{μ.tilted f}[f]` and
`klDiv (μ.tilted f) μ` diverge to `+∞`. -/
noncomputable def dvCounterexampleFun (k : ℕ) : ℝ :=
  (k + 1 : ℝ) * Real.log 2 - 2 * Real.log (k + 1 : ℝ) + 1

/-- Definitional unfolding of `dvCounterexampleFun`. -/
theorem dvCounterexampleFun_def (k : ℕ) :
    dvCounterexampleFun k = (k + 1 : ℝ) * Real.log 2 - 2 * Real.log (k + 1 : ℝ) + 1 := by
  rfl

private lemma sq_add_one_lt_two_pow (k : ℕ) : (k + 1) ^ 2 < 2 ^ (k + 2) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rcases k with _ | _ | m
    · norm_num
    · norm_num
    · have hstep : (m + 4) ^ 2 ≤ 2 * (m + 3) ^ 2 := by rw [sq, sq]; nlinarith
      calc (m + 2 + 1 + 1) ^ 2 = (m + 4) ^ 2 := by ring
        _ ≤ 2 * (m + 3) ^ 2 := hstep
        _ < 2 * 2 ^ (m + 2 + 2) := Nat.mul_lt_mul_of_pos_left ih (by positivity)
        _ = 2 ^ (m + 2 + 1 + 2) := by ring

private lemma exp_dvCounterexampleFun (k : ℕ) :
    Real.exp (dvCounterexampleFun k) = Real.exp 1 * (2 : ℝ) ^ (k + 1) / (k + 1 : ℝ) ^ 2 := by
  have hk_pos : (0 : ℝ) < k + 1 := by positivity
  rw [dvCounterexampleFun_def, Real.exp_add, Real.exp_sub,
    mul_comm (k + 1 : ℝ) (Real.log 2), Real.exp_mul, Real.exp_log zero_lt_two,
    mul_comm (2 : ℝ) (Real.log (k + 1 : ℝ)), Real.exp_mul, Real.exp_log hk_pos,
    show (k + 1 : ℝ) = ((k + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  ring

private lemma dvCounterexampleFun_pos (k : ℕ) : 0 < dvCounterexampleFun k := by
  rw [← Real.one_lt_exp_iff, exp_dvCounterexampleFun]
  have hk2_pos : (0 : ℝ) < (k + 1 : ℝ) ^ 2 := by positivity
  rw [one_lt_div hk2_pos]
  have hsq : (k + 1 : ℝ) ^ 2 < (2 : ℝ) ^ (k + 2) := by exact_mod_cast sq_add_one_lt_two_pow k
  have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc (k + 1 : ℝ) ^ 2 < (2 : ℝ) ^ (k + 2) := hsq
    _ = 2 * (2 : ℝ) ^ (k + 1) := by ring
    _ < Real.exp 1 * (2 : ℝ) ^ (k + 1) := by gcongr

private lemma dvCounterexample_integrable_iff (g : ℕ → ℝ) :
    Integrable g dvCounterexampleMeasure ↔
      Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1) * g k) := by
  rw [dvCounterexampleMeasure_def,
    integrable_withDensity_iff_integrable_smul₀' (measurable_of_countable _).aemeasurable
      (ae_of_all _ fun k ↦ ENNReal.pow_lt_top (by simp)),
    integrable_count_iff, summable_norm_iff]
  refine summable_congr fun k ↦ ?_
  have hw : ((2⁻¹ : ℝ≥0∞) ^ (k + 1)).toReal = (2 : ℝ)⁻¹ ^ (k + 1) := by simp
  rw [smul_eq_mul, hw]

private lemma dvCounterexample_ofReal_lintegral_eq_top_of_ge {w : ℕ → ℝ≥0∞}
    {g : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (K₀ : ℕ)
    (hge : ∀ k ≥ K₀, c / (k + 1 : ℝ) ≤ (w k).toReal * g k) :
    ∫⁻ k, ENNReal.ofReal (g k) ∂(Measure.count.withDensity w) = ⊤ := by
  rw [lintegral_withDensity_eq_lintegral_mul₀ (measurable_of_countable w).aemeasurable
    (Measurable.ennreal_ofReal (measurable_of_countable g)).aemeasurable, lintegral_count]
  by_contra hne
  have hsum_enn : Summable fun k : ℕ ↦ ((w k * ENNReal.ofReal (g k)).toReal) :=
    ENNReal.summable_toReal hne
  have hsum_shifted : Summable fun k : ℕ ↦ c / (k + K₀ + 1 : ℝ) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (hsum_enn.comp_injective (add_left_injective K₀))
    have hle := hge (k + K₀) (Nat.le_add_left K₀ k)
    have hcast : ((k + K₀ : ℕ) : ℝ) + 1 = (k : ℝ) + (K₀ : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hle
    have htoReal : (w (k + K₀) * ENNReal.ofReal (g (k + K₀))).toReal =
        (w (k + K₀)).toReal * max (g (k + K₀)) 0 := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal']
    have hnn : 0 ≤ (w (k + K₀)).toReal * g (k + K₀) := le_trans (by positivity) hle
    have hg_nn : 0 ≤ g (k + K₀) := by
      by_cases hw0 : (w (k + K₀)).toReal = 0
      · rw [hw0, zero_mul] at hle; linarith [show (0 : ℝ) < c / (k + K₀ + 1 : ℝ) by positivity]
      · exact nonneg_of_mul_nonneg_right hnn
          (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hw0))
    rw [Function.comp_apply, htoReal, max_eq_left hg_nn]
    exact hle
  have hdiv : Summable fun k : ℕ ↦ (((k + (K₀ + 1) : ℕ) : ℝ)⁻¹) := by
    have h1 := hsum_shifted.mul_left c⁻¹
    refine h1.congr fun k ↦ ?_
    have hc_ne : c ≠ 0 := hc.ne'
    push_cast; field_simp; ring
  exact absurd
    ((summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ)⁻¹) (K₀ + 1)).mp hdiv)
    Real.not_summable_natCast_inv

private lemma dvCounterexampleFun_linear_lower :
    ∃ K₀ : ℕ, ∀ k ≥ K₀, (4 : ℝ)⁻¹ * (k + 1 : ℝ) ≤ dvCounterexampleFun k := by
  refine ⟨40, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k + 1 := by positivity
  have hk_ge : (41 : ℝ) ≤ k + 1 := by exact_mod_cast Nat.succ_le_succ hk
  have hlog_div : Real.log ((k + 1 : ℝ) / 16) ≤ (k + 1 : ℝ) / 16 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hlog_k : Real.log (k + 1 : ℝ) ≤ (k + 1 : ℝ) / 16 - 1 + Real.log 16 := by
    have heq : Real.log (k + 1 : ℝ) = Real.log ((k + 1 : ℝ) / 16) + Real.log 16 := by
      rw [← Real.log_mul (by positivity) (by norm_num)]; congr 1; ring
    linarith
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < 1 := by
    have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    simpa [Real.log_exp] using Real.log_lt_log zero_lt_two h2e
  have hlog16_lt : Real.log 16 < 4 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num; linarith
  rw [dvCounterexampleFun_def]
  have hmul_log2 : (69 / 100 : ℝ) * (k + 1 : ℝ) < (k + 1 : ℝ) * Real.log 2 := by nlinarith
  linarith

/-- **Explicit `ℕ` counterexample to unguarded Lemma C.2**: on
`μ = dvCounterexampleMeasure` and `f = dvCounterexampleFun`, `μ` is a probability measure, `f > 0`
is measurable, and `exp ∘ f ∈ L¹(μ)`, yet `f ∉ L¹(μ.tilted f)`,
`∫⁻ k, ENNReal.ofReal (f k) ∂(μ.tilted f) = ⊤`, `klDiv (μ.tilted f) μ = ⊤`, and the tilted
density `ρ = exp f / ∫ exp f dμ` fails both `ρ * f ∈ L¹(μ)` and `ρ * log ρ ∈ L¹(μ)` (with both
positive Lebesgue integrals equal to `⊤`), demonstrating the genuine `+∞ - (+∞)` indeterminacy
when integrability/finite-KL hypotheses are omitted. -/
theorem dvCounterexample_refutes_unconditional_DV :
    IsProbabilityMeasure dvCounterexampleMeasure ∧
      Measurable dvCounterexampleFun ∧
      Integrable (fun k ↦ Real.exp (dvCounterexampleFun k)) dvCounterexampleMeasure ∧
      (∀ k : ℕ, 0 < dvCounterexampleFun k) ∧
      ∫⁻ k, ENNReal.ofReal (dvCounterexampleFun k)
        ∂(dvCounterexampleMeasure.tilted dvCounterexampleFun) = ⊤ ∧
      ¬ Integrable dvCounterexampleFun (dvCounterexampleMeasure.tilted dvCounterexampleFun) ∧
      InformationTheory.klDiv (dvCounterexampleMeasure.tilted dvCounterexampleFun)
        dvCounterexampleMeasure = ⊤ ∧
      let ρ : ℕ → ℝ := fun k ↦ Real.exp (dvCounterexampleFun k) /
        ∫ j, Real.exp (dvCounterexampleFun j) ∂dvCounterexampleMeasure
      (∀ k, 0 ≤ ρ k) ∧
        (∫ k, ρ k ∂dvCounterexampleMeasure = 1) ∧
        ¬ Integrable (fun k ↦ ρ k * dvCounterexampleFun k) dvCounterexampleMeasure ∧
        ¬ Integrable (fun k ↦ ρ k * Real.log (ρ k)) dvCounterexampleMeasure ∧
        ∫⁻ k, ENNReal.ofReal (ρ k * dvCounterexampleFun k) ∂dvCounterexampleMeasure = ⊤ ∧
        ∫⁻ k, ENNReal.ofReal (ρ k * Real.log (ρ k)) ∂dvCounterexampleMeasure = ⊤ := by
  let μ := dvCounterexampleMeasure
  let f := dvCounterexampleFun
  let ν := μ.tilted f
  have hf_meas : Measurable f := measurable_of_countable f
  have hf_pos : ∀ k : ℕ, 0 < f k := dvCounterexampleFun_pos
  have hterm_exp : ∀ k : ℕ,
      (2 : ℝ)⁻¹ ^ (k + 1) * Real.exp (f k) = Real.exp 1 / (k + 1 : ℝ) ^ 2 := fun k ↦ by
    rw [exp_dvCounterexampleFun]
    have hpow2 : (2 : ℝ)⁻¹ ^ (k + 1) * (2 : ℝ) ^ (k + 1) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
    calc (2 : ℝ)⁻¹ ^ (k + 1) * (Real.exp 1 * (2 : ℝ) ^ (k + 1) / (k + 1 : ℝ) ^ 2)
        = Real.exp 1 * ((2 : ℝ)⁻¹ ^ (k + 1) * (2 : ℝ) ^ (k + 1)) / (k + 1 : ℝ) ^ 2 := by ring
      _ = Real.exp 1 / (k + 1 : ℝ) ^ 2 := by rw [hpow2, mul_one]
  have hsum_sq : Summable (fun k : ℕ ↦ Real.exp 1 / (k + 1 : ℝ) ^ 2) := by
    have hs : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2)
    simpa [div_eq_mul_inv] using (hs.comp_injective Nat.succ_injective).mul_left (Real.exp 1)
  have hef : Integrable (fun k ↦ Real.exp (f k)) μ := by
    rw [dvCounterexample_integrable_iff]
    exact (summable_congr fun k ↦ (hterm_exp k).symm).mp hsum_sq
  let Z : ℝ := ∫ j, Real.exp (f j) ∂μ
  let ρ : ℕ → ℝ := fun k ↦ Real.exp (f k) / Z
  have hZ_pos : 0 < Z := integral_exp_pos hef
  have hρ_nn : ∀ k, 0 ≤ ρ k := fun k ↦ div_nonneg (Real.exp_pos _).le hZ_pos.le
  have hρ_int1 : ∫ k, ρ k ∂μ = 1 := by
    dsimp only [ρ]; rw [integral_div]; exact div_self hZ_pos.ne'
  obtain ⟨K₀, hf_lin⟩ := dvCounterexampleFun_linear_lower
  have hwρ : ∀ k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * ρ k = Real.exp 1 / Z / (k + 1 : ℝ) ^ 2 := fun k ↦ by
    dsimp only [ρ]; rw [mul_div_assoc', hterm_exp k]; ring
  have hlin_ρf : ∀ k ≥ K₀,
      (Real.exp 1 / (4 * Z)) / (k + 1 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (k + 1) * (ρ k * f k) := by
    intro k hk
    have hk_pos : (0 : ℝ) < k + 1 := by positivity
    have hc_pos : 0 < Real.exp 1 / Z / (k + 1 : ℝ) ^ 2 := by positivity
    calc (Real.exp 1 / (4 * Z)) / (k + 1 : ℝ)
        = (Real.exp 1 / Z / (k + 1 : ℝ) ^ 2) * (4⁻¹ * (k + 1 : ℝ)) := by field_simp
      _ ≤ (Real.exp 1 / Z / (k + 1 : ℝ) ^ 2) * f k :=
          mul_le_mul_of_nonneg_left (hf_lin k hk) hc_pos.le
      _ = (2 : ℝ)⁻¹ ^ (k + 1) * (ρ k * f k) := by rw [← mul_assoc, hwρ k]
  have hρf_lint : ∫⁻ k, ENNReal.ofReal (ρ k * f k) ∂μ = ⊤ := by
    dsimp only [μ]
    rw [dvCounterexampleMeasure_def]
    refine dvCounterexample_ofReal_lintegral_eq_top_of_ge (w := fun k ↦ (2⁻¹ : ℝ≥0∞) ^ (k + 1))
      (c := Real.exp 1 / (4 * Z)) (by positivity) K₀ fun k hk ↦ ?_
    simpa using hlin_ρf k hk
  have hρf_not_int : ¬ Integrable (fun k ↦ ρ k * f k) μ := by
    intro hint
    have hl := lintegral_ofReal_le_lintegral_eNorm (μ := μ) (f := fun k ↦ ρ k * f k)
    have hl' : ∫⁻ k, ENNReal.ofReal (ρ k * f k) ∂μ < ⊤ := lt_of_le_of_lt hl hint.2
    rw [hρf_lint] at hl'
    exact lt_irrefl ⊤ hl'
  obtain ⟨K₁, hK₁⟩ := exists_nat_ge (8 * max (Real.log Z) 0)
  let K₂ := max K₀ K₁
  have hlin_ρlog : ∀ k ≥ K₂,
      (Real.exp 1 / (8 * Z)) / (k + 1 : ℝ) ≤
        (2 : ℝ)⁻¹ ^ (k + 1) * (ρ k * Real.log (ρ k)) := by
    intro k hk
    have hk0 : K₀ ≤ k := le_trans (le_max_left _ _) hk
    have hk1 : K₁ ≤ k := le_trans (le_max_right _ _) hk
    have hk1r : 8 * max (Real.log Z) 0 ≤ (k : ℝ) + 1 := by
      have hk1' : (K₁ : ℝ) ≤ k := by exact_mod_cast hk1
      linarith
    have hflog : 8⁻¹ * (k + 1 : ℝ) ≤ f k - Real.log Z := by
      have hf_ge := hf_lin k hk0
      have hlogZ_le : Real.log Z ≤ max (Real.log Z) 0 := le_max_left _ _
      linarith
    have hlog_eq : Real.log (ρ k) = f k - Real.log Z := by
      dsimp only [ρ]; rw [Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]
    have hc_pos : 0 < Real.exp 1 / Z / (k + 1 : ℝ) ^ 2 := by positivity
    calc (Real.exp 1 / (8 * Z)) / (k + 1 : ℝ)
        = (Real.exp 1 / Z / (k + 1 : ℝ) ^ 2) * (8⁻¹ * (k + 1 : ℝ)) := by field_simp
      _ ≤ (Real.exp 1 / Z / (k + 1 : ℝ) ^ 2) * (f k - Real.log Z) :=
          mul_le_mul_of_nonneg_left hflog hc_pos.le
      _ = (2 : ℝ)⁻¹ ^ (k + 1) * (ρ k * Real.log (ρ k)) := by
          rw [← hlog_eq, ← mul_assoc, hwρ k]
  have hρlog_lint : ∫⁻ k, ENNReal.ofReal (ρ k * Real.log (ρ k)) ∂μ = ⊤ := by
    dsimp only [μ]
    rw [dvCounterexampleMeasure_def]
    refine dvCounterexample_ofReal_lintegral_eq_top_of_ge (w := fun k ↦ (2⁻¹ : ℝ≥0∞) ^ (k + 1))
      (c := Real.exp 1 / (8 * Z)) (by positivity) K₂ fun k hk ↦ ?_
    simpa using hlin_ρlog k hk
  have hρlog_not_int : ¬ Integrable (fun k ↦ ρ k * Real.log (ρ k)) μ := by
    intro hint
    have hl := lintegral_ofReal_le_lintegral_eNorm (μ := μ) (f := fun k ↦ ρ k * Real.log (ρ k))
    have hl' : ∫⁻ k, ENNReal.ofReal (ρ k * Real.log (ρ k)) ∂μ < ⊤ := lt_of_le_of_lt hl hint.2
    rw [hρlog_lint] at hl'
    exact lt_irrefl ⊤ hl'
  have hν_eq : ν = μ.withDensity fun k ↦ ENNReal.ofReal (ρ k) := by
    ext s hs
    rw [tilted_apply, withDensity_apply _ hs]
  have hf_tilt_lint : ∫⁻ k, ENNReal.ofReal (f k) ∂ν = ⊤ := by
    have hν_dens : ν = Measure.count.withDensity fun k : ℕ ↦
        (2⁻¹ : ℝ≥0∞) ^ (k + 1) * ENNReal.ofReal (ρ k) := by
      ext s _
      rw [hν_eq]
      dsimp only [μ]
      rw [dvCounterexampleMeasure_def,
        ← withDensity_mul Measure.count (measurable_of_countable _) (measurable_of_countable _)]
      rfl
    rw [hν_dens]
    refine dvCounterexample_ofReal_lintegral_eq_top_of_ge
      (w := fun k ↦ (2⁻¹ : ℝ≥0∞) ^ (k + 1) * ENNReal.ofReal (ρ k))
      (c := Real.exp 1 / (4 * Z)) (by positivity) K₀ fun k hk ↦ ?_
    have htoReal : ((2⁻¹ : ℝ≥0∞) ^ (k + 1) * ENNReal.ofReal (ρ k)).toReal * f k =
        (2 : ℝ)⁻¹ ^ (k + 1) * (ρ k * f k) := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hρ_nn k)]
      simp [mul_assoc]
    rw [htoReal]
    exact hlin_ρf k hk
  have hf_tilt_not_int : ¬ Integrable f ν := by
    intro hint
    have hl := lintegral_ofReal_le_lintegral_eNorm (μ := ν) (f := f)
    have hl' : ∫⁻ k, ENNReal.ofReal (f k) ∂ν < ⊤ := lt_of_le_of_lt hl hint.2
    rw [hf_tilt_lint] at hl'
    exact lt_irrefl ⊤ hl'
  have hkl_top : InformationTheory.klDiv ν μ = ⊤ := by
    rw [InformationTheory.klDiv_eq_top_iff]
    intro _ hint_llr
    have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_tilted hef
    have hνμ : ν ≪ μ := tilted_absolutelyContinuous μ f
    have h_llr_ae : llr ν μ =ᵐ[ν] fun k ↦ f k - Real.log Z :=
      hνμ.ae_eq (log_rnDeriv_tilted_left_self hef)
    have hf_int : Integrable f ν :=
      ((hint_llr.congr h_llr_ae).add (integrable_const (Real.log Z))).congr
        (ae_of_all _ fun k ↦ by dsimp; ring)
    exact hf_tilt_not_int hf_int
  exact ⟨instIsProbabilityMeasureDVCounterexample, hf_meas, hef, hf_pos, hf_tilt_lint,
    hf_tilt_not_int, hkl_top, hρ_nn, hρ_int1, hρf_not_int, hρlog_not_int, hρf_lint, hρlog_lint⟩

/-- Exact formula for `klDiv Q (Q.tilted f)` when `Q` is a probability measure and `f ≤ 0` `Q`-a.e.
is `Q`-integrable: `klDiv Q (Q.tilted f) = ENNReal.ofReal (log ∫ exp f dQ - ∫ f dQ)`. -/
theorem klDiv_self_tilted_eq_ofReal {𝒳 : Type*} [MeasurableSpace 𝒳] (Q : Measure 𝒳)
    [IsProbabilityMeasure Q] {f : 𝒳 → ℝ} (hf_meas : Measurable f)
    (hf_nonpos : ∀ᵐ z ∂Q, f z ≤ 0) (hf_int : Integrable f Q) :
    InformationTheory.klDiv Q (Q.tilted f) =
      ENNReal.ofReal (Real.log (∫ z, Real.exp (f z) ∂Q) - ∫ z, f z ∂Q) := by
  have hef : Integrable (fun z ↦ Real.exp (f z)) Q :=
    Integrable.of_bound hf_meas.exp.aestronglyMeasurable 1 (hf_nonpos.mono fun z hz ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.2 hz)
  have hQt_prob : IsProbabilityMeasure (Q.tilted f) := isProbabilityMeasure_tilted hef
  have h_ac : Q ≪ Q.tilted f := absolutelyContinuous_tilted hef
  have h_llr : llr Q (Q.tilted f) =ᵐ[Q] fun z ↦ Real.log (∫ w, Real.exp (f w) ∂Q) - f z := by
    filter_upwards [llr_tilted_right Measure.AbsolutelyContinuous.rfl hef, llr_self Q]
      with z hz1 hz2
    rw [hz1, hz2, Pi.zero_apply, add_zero]; ring
  have h_llr_int : Integrable (llr Q (Q.tilted f)) Q :=
    ((integrable_const _).sub hf_int).congr h_llr.symm
  rw [klDiv_of_ac_of_integrable h_ac h_llr_int, probReal_univ, probReal_univ,
    add_sub_cancel_right, integral_congr_ae h_llr,
    integral_sub (integrable_const _) hf_int, integral_const, probReal_univ, smul_eq_mul, one_mul]

end DonskerVaradhan

end Papers.arxiv_2610_21103
