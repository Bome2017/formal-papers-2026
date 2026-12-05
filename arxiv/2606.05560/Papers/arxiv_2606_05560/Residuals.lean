module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuo Matsubara, Peiwen Jiang, Minh-Ngoc
   Tran, Wilson Ye Chen, "Wasserstein Exponential Smoothing for Distributional Time Series
   Forecasting", arXiv:2606.05560 (v2), https://arxiv.org/abs/2606.05560. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Kernel.LawSlice
public import Papers.arxiv_2606_05560.Process
import PaperLib.Probability.Moments.FourthMomentDeviation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Borel

/-!
# Moment and Martingale-Difference Properties of WES Quantile Residuals

This module formalizes `\label{lem:residual_property}` from Appendix A (`\label{apx:residual}`,
`appendix.tex:95-105`, proof in `\label{apx:proof_residual_property}`, `appendix.tex:189-227`) of
Matsubara, Jiang, Tran, and Chen (`arXiv:2606.05560v2`):

For every $t \ge 1$, conditioned on $\mathcal{F}_{t-1} = \sigma(\mathcal{E}_1, \dots,
\mathcal{E}_{t-1})$ (`wesHistorySigma E (t - 1)`), the quantile residual
$F_t = V_t - U_{t-1}$ satisfies (without any continuity assumption on $\mathcal{E}_t$):
1. $\mathbb{E}[F_t(q) \mid \mathcal{F}_{t-1}] = 0$ at every $q \in (0, 1)$, and in fact
   $V_t(q) = \mathcal{E}_t(U_{t-1}(q))$ holds $P$-almost surely at each fixed $q \in (0, 1)$;
2. $\mathbb{E}[\langle F_t, Z \rangle_2 \mid \mathcal{F}_{t-1}] = 0$ for any
   $\mathcal{F}_{t-1}$-strongly measurable $Z \in L^2(\Omega; L^2(0, 1))$ (in particular $Z = F_s$
   for $1 \le s < t$);
3. $\mathbb{E}[\|F_t\|_2^2 \mid \mathcal{F}_{t-1}] = \sigma_t^2$;
4. $\mathbb{E}[\|F_t\|_2^4 \mid \mathcal{F}_{t-1}] \le \kappa_t \le \bar{\kappa}$;
and taking expectations yields the corresponding unconditional identities and bounds.
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2606_05560

/-! ### 1. Deterministic Pushforward Residual Kernels and Integrability -/

/-- Totalized $L^2((0, 1))$ residual kernel `quantileLp (safeWassersteinPushforward ρ g) -
quantileLp ρ`. -/
def safeResidualLp (ρ : TauCeti.WassersteinSpace 2 ℝ) (g : ℝ → ℝ) : QuantileL2 :=
  TauCeti.WassersteinSpace.quantileLp (safeWassersteinPushforward ρ g) -
    TauCeti.WassersteinSpace.quantileLp ρ

/-- Strong measurability of `(ρ, s) ↦ safeResidualLp ρ (g s)` for any jointly measurable family
`g : S → ℝ → ℝ`. -/
theorem stronglyMeasurable_safeResidualLp_comp {S : Type*} [MeasurableSpace S]
    (g : S → ℝ → ℝ) (hg : Measurable (Function.uncurry g)) :
    StronglyMeasurable (fun p : TauCeti.WassersteinSpace 2 ℝ × S ↦
      safeResidualLp p.1 (g p.2)) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have : BorelSpace (TauCeti.WassersteinSpace 2 ℝ) := TauCeti.WassersteinSpace.instBorelSpace
  have hcont : Continuous (TauCeti.WassersteinSpace.quantileLp :
      TauCeti.WassersteinSpace 2 ℝ → QuantileL2) :=
    TauCeti.WassersteinSpace.isometry_quantileLp.continuous
  have h1 : StronglyMeasurable (fun p : TauCeti.WassersteinSpace 2 ℝ × S ↦
      TauCeti.WassersteinSpace.quantileLp (safeWassersteinPushforward p.1 (g p.2))) :=
    hcont.comp_stronglyMeasurable
      (measurable_safeWassersteinPushforward_comp g hg).stronglyMeasurable
  have h2 : StronglyMeasurable (fun p : TauCeti.WassersteinSpace 2 ℝ × S ↦
      TauCeti.WassersteinSpace.quantileLp p.1) :=
    hcont.comp_stronglyMeasurable measurable_fst.stronglyMeasurable
  exact h1.sub h2

/-- Decomposition `F_t(ω) = safeResidualLp (U_{t-1}(ω)) (E_t(ω))` for all `t ≥ 1`. -/
theorem quantileResidualLp_wesProcess_eq_safeResidualLp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (E : ℕ → RandomPushforwardMap P) (θ_star : ℝ)
    (μ₀ : TauCeti.WassersteinSpace 2 ℝ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    quantileResidualLp (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) t ω =
      safeResidualLp (wesPredictor E θ_star μ₀ (t - 1) ω) (E t ω) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  simp only [quantileResidualLp_def, wesObservable_succ, safeResidualLp]
  rfl

private def safeResidualAt (q : ℝ)
    (ρ : TauCeti.WassersteinSpace 2 ℝ) (g : ℝ → ℝ) : ℝ :=
  ((safeWassersteinPushforward ρ g : ProbabilityMeasure ℝ) : Measure ℝ).quantile q -
    ((ρ : ProbabilityMeasure ℝ) : Measure ℝ).quantile q

private lemma measurable_safeResidualAt_comp {S : Type*} [MeasurableSpace S]
    (g : S → ℝ → ℝ) (hg : Measurable (Function.uncurry g))
    {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    Measurable (fun p : TauCeti.WassersteinSpace 2 ℝ × S ↦
      safeResidualAt q p.1 (g p.2)) := by
  have hq_sub : Measurable (fun m : ProbabilityMeasure ℝ ↦ (m : Measure ℝ).quantile q) :=
    Measure.measurable_quantile_probabilityMeasure.comp
      (measurable_id.prodMk (measurable_const : Measurable fun _ : ProbabilityMeasure ℝ ↦
        (⟨q, hq⟩ : Ioo (0 : ℝ) 1)))
  have h1 : Measurable (fun p : TauCeti.WassersteinSpace 2 ℝ × S ↦
      ((safeWassersteinPushforward p.1 (g p.2) : ProbabilityMeasure ℝ) : Measure ℝ).quantile q) :=
    hq_sub.comp (TauCeti.WassersteinSpace.measurable_toProbabilityMeasure.comp
      (measurable_safeWassersteinPushforward_comp g hg))
  have h2 : Measurable (fun p : TauCeti.WassersteinSpace 2 ℝ × S ↦
      ((p.1 : ProbabilityMeasure ℝ) : Measure ℝ).quantile q) :=
    hq_sub.comp (TauCeti.WassersteinSpace.measurable_toProbabilityMeasure.comp measurable_fst)
  exact h1.sub h2

private lemma quantileResidual_wesProcess_eq_safeResidualAt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (E : ℕ → RandomPushforwardMap P) (θ_star : ℝ)
    (μ₀ : TauCeti.WassersteinSpace 2 ℝ) {t : ℕ} (ht : 1 ≤ t) (q : ℝ) (ω : Ω) :
    quantileResidual (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) t ω q =
      safeResidualAt q (wesPredictor E θ_star μ₀ (t - 1) ω) (E t ω) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  simp only [quantileResidual_apply, wesObservable_succ, safeResidualAt]
  rfl

/-- Almost-everywhere representation of `safeResidualLp ρ g` on `(0, 1)` when `g` is monotone
and `g - id ∈ L^2(ρ)`. -/
theorem safeResidualLp_ae_eq (ρ : TauCeti.WassersteinSpace 2 ℝ) {g : ℝ → ℝ}
    (hg_mono : Monotone g)
    (hg : MemLp (fun x ↦ g x - x) 2 ((ρ : ProbabilityMeasure ℝ) : Measure ℝ)) :
    (safeResidualLp ρ g : ℝ → ℝ) =ᵐ[unitIntervalMeasure]
      fun q ↦ g (((ρ : ProbabilityMeasure ℝ) : Measure ℝ).quantile q) -
        ((ρ : ProbabilityMeasure ℝ) : Measure ℝ).quantile q := by
  have hpush : safeWassersteinPushforward ρ g = MeasureTheory.wassersteinPushforward ρ g hg :=
    safeWassersteinPushforward_of_memLp ρ hg
  filter_upwards [Lp.coeFn_sub
      (TauCeti.WassersteinSpace.quantileLp (safeWassersteinPushforward ρ g))
      (TauCeti.WassersteinSpace.quantileLp ρ),
    MeasureTheory.quantileLp_wassersteinPushforward_ae ρ hg_mono hg,
    TauCeti.WassersteinSpace.coeFn_quantileLp ρ] with q hsub hV hU
  simp only [safeResidualLp, Pi.sub_apply, hpush] at hsub ⊢
  rw [hsub, hV, hU]

/-- Change-of-variables identity `‖safeResidualLp ρ g‖^2 = ∫ (g(x) - x)^2 dρ(x)`. -/
theorem norm_sq_safeResidualLp_eq_integral (ρ : TauCeti.WassersteinSpace 2 ℝ) {g : ℝ → ℝ}
    (hg_mono : Monotone g)
    (hg : MemLp (fun x ↦ g x - x) 2 ((ρ : ProbabilityMeasure ℝ) : Measure ℝ)) :
    ‖safeResidualLp ρ g‖ ^ 2 =
      ∫ x, (g x - x) ^ 2 ∂((ρ : ProbabilityMeasure ℝ) : Measure ℝ) := by
  let μ : Measure ℝ := ((ρ : ProbabilityMeasure ℝ) : Measure ℝ)
  have h_norm_sq : ‖safeResidualLp ρ g‖ ^ 2 =
      ∫ q, (safeResidualLp ρ g : ℝ → ℝ) q ^ 2 ∂unitIntervalMeasure := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    simp [sq]
  have hae : (fun q ↦ (safeResidualLp ρ g : ℝ → ℝ) q ^ 2) =ᵐ[unitIntervalMeasure]
      fun q ↦ (g (μ.quantile q) - μ.quantile q) ^ 2 := by
    filter_upwards [safeResidualLp_ae_eq ρ hg_mono hg] with q hq
    rw [hq]
  have hmap : ∫ q, (g (μ.quantile q) - μ.quantile q) ^ 2 ∂unitIntervalMeasure =
      ∫ x, (g x - x) ^ 2 ∂(unitIntervalMeasure.map μ.quantile) :=
    (integral_map μ.measurable_quantile.aemeasurable
      ((hg_mono.measurable.sub measurable_id).pow_const 2).aestronglyMeasurable).symm
  rw [h_norm_sq, integral_congr_ae hae, hmap, μ.map_quantile_volume_Ioo]

private lemma sq_integral_le_integral_sq_unitInterval {f : ℝ → ℝ}
    (hf : Integrable f unitIntervalMeasure)
    (hf2 : Integrable (fun q ↦ f q ^ 2) unitIntervalMeasure) :
    (∫ q, f q ∂unitIntervalMeasure) ^ 2 ≤ ∫ q, f q ^ 2 ∂unitIntervalMeasure := by
  let c := ∫ q, f q ∂unitIntervalMeasure
  have h0 : 0 ≤ ∫ q, (f q - c) ^ 2 ∂unitIntervalMeasure := integral_nonneg fun _ ↦ sq_nonneg _
  have h_int1 : Integrable (fun q ↦ f q ^ 2 - (2 * c) * f q) unitIntervalMeasure :=
    hf2.sub (hf.const_mul (2 * c))
  have h_eq : (fun q ↦ (f q - c) ^ 2) = fun q ↦ (f q ^ 2 - (2 * c) * f q) + c ^ 2 := by
    ext q
    ring
  rw [h_eq, integral_add h_int1 (integrable_const (c ^ 2)),
    integral_sub hf2 (hf.const_mul (2 * c)), integral_const_mul, integral_const,
    probReal_univ, one_smul] at h0
  nlinarith

/-- Jensen / Cauchy-Schwarz bound `‖safeResidualLp ρ g‖^4 ≤ ∫ (g(x) - x)^4 dρ(x)`. -/
theorem norm_pow_four_safeResidualLp_le_integral (ρ : TauCeti.WassersteinSpace 2 ℝ)
    {g : ℝ → ℝ} (hg_mono : Monotone g)
    (hg : MemLp (fun x ↦ g x - x) 2 ((ρ : ProbabilityMeasure ℝ) : Measure ℝ))
    (hg4 : Integrable (fun x ↦ (g x - x) ^ 4) ((ρ : ProbabilityMeasure ℝ) : Measure ℝ)) :
    ‖safeResidualLp ρ g‖ ^ 4 ≤
      ∫ x, (g x - x) ^ 4 ∂((ρ : ProbabilityMeasure ℝ) : Measure ℝ) := by
  let μ : Measure ℝ := ((ρ : ProbabilityMeasure ℝ) : Measure ℝ)
  have h2m : Integrable (fun x ↦ (g x - x) ^ 2) μ :=
    (memLp_two_iff_integrable_sq
      (hg_mono.measurable.sub measurable_id).aestronglyMeasurable).1 hg
  have h4m : Integrable (fun x ↦ (g x - x) ^ 4) μ := hg4
  have hint2 : Integrable (fun q ↦ (g (μ.quantile q) - μ.quantile q) ^ 2) unitIntervalMeasure := by
    rw [← μ.map_quantile_volume_Ioo] at h2m
    exact (integrable_map_measure
      ((hg_mono.measurable.sub measurable_id).pow_const 2).aestronglyMeasurable
      μ.measurable_quantile.aemeasurable).1 h2m
  have hint4 : Integrable (fun q ↦ (g (μ.quantile q) - μ.quantile q) ^ 4) unitIntervalMeasure := by
    rw [← μ.map_quantile_volume_Ioo] at h4m
    exact (integrable_map_measure
      ((hg_mono.measurable.sub measurable_id).pow_const 4).aestronglyMeasurable
      μ.measurable_quantile.aemeasurable).1 h4m
  have h_sq_eq : ‖safeResidualLp ρ g‖ ^ 2 =
      ∫ q, (g (μ.quantile q) - μ.quantile q) ^ 2 ∂unitIntervalMeasure := by
    have hmap : ∫ q, (g (μ.quantile q) - μ.quantile q) ^ 2 ∂unitIntervalMeasure =
        ∫ x, (g x - x) ^ 2 ∂(unitIntervalMeasure.map μ.quantile) :=
      (integral_map μ.measurable_quantile.aemeasurable
        ((hg_mono.measurable.sub measurable_id).pow_const 2).aestronglyMeasurable).symm
    rw [norm_sq_safeResidualLp_eq_integral ρ hg_mono hg, hmap, μ.map_quantile_volume_Ioo]
  have h_cs := sq_integral_le_integral_sq_unitInterval hint2
    (hint4.congr (Eventually.of_forall fun q ↦ by ring))
  have hmap4 : ∫ q, (g (μ.quantile q) - μ.quantile q) ^ 4 ∂unitIntervalMeasure =
      ∫ x, (g x - x) ^ 4 ∂(unitIntervalMeasure.map μ.quantile) :=
    (integral_map μ.measurable_quantile.aemeasurable
      ((hg_mono.measurable.sub measurable_id).pow_const 4).aestronglyMeasurable).symm
  calc ‖safeResidualLp ρ g‖ ^ 4
      = (‖safeResidualLp ρ g‖ ^ 2) ^ 2 := by ring
    _ = (∫ q, (g (μ.quantile q) - μ.quantile q) ^ 2 ∂unitIntervalMeasure) ^ 2 := by rw [h_sq_eq]
    _ ≤ ∫ q, ((g (μ.quantile q) - μ.quantile q) ^ 2) ^ 2 ∂unitIntervalMeasure := h_cs
    _ = ∫ q, (g (μ.quantile q) - μ.quantile q) ^ 4 ∂unitIntervalMeasure := by
          refine integral_congr_ae (Eventually.of_forall fun q ↦ by ring)
    _ = ∫ x, (g x - x) ^ 4 ∂μ := by rw [hmap4, μ.map_quantile_volume_Ioo]

private lemma integrable_kernel_fourth_slice {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : ℕ → RandomPushforwardMap P} (hE : WesStandingAssumption P E) {t : ℕ} (ht : 1 ≤ t)
    (ρ : TauCeti.WassersteinSpace 2 ℝ) :
    Integrable (fun p : Ω × ℝ ↦ (E t p.1 p.2 - p.2) ^ 4)
      (P.prod ((ρ : ProbabilityMeasure ℝ) : Measure ℝ)) := by
  have := hE.isProbabilityMeasure
  let μ : Measure ℝ := ((ρ : ProbabilityMeasure ℝ) : Measure ℝ)
  have hmeas : AEStronglyMeasurable (fun p : Ω × ℝ ↦ (E t p.1 p.2 - p.2) ^ 4) (P.prod μ) :=
    (((E t).measurable_eval₂.sub measurable_snd).pow_const 4).aestronglyMeasurable
  have h_eq : ∫⁻ p : Ω × ℝ, ‖(E t p.1 p.2 - p.2) ^ 4‖ₑ ∂(P.prod μ) =
      ∫⁻ x, ∫⁻ ω, ENNReal.ofReal ((E t ω x - x) ^ 4) ∂P ∂μ := by
    rw [lintegral_prod_symm]
    · refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      refine lintegral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
    · exact hmeas.eNorm
  have h_inner : ∀ x : ℝ, ∫⁻ ω, ENNReal.ofReal ((E t ω x - x) ^ 4) ∂P ≤
      ENNReal.ofReal (hE.κBound) := by
    intro x
    have h4 := hE.integrable_pow_four t ht x
    rw [← ofReal_integral_eq_lintegral_ofReal h4 (Eventually.of_forall fun _ ↦ by positivity)]
    exact ENNReal.ofReal_le_ofReal ((hE.pow_four_le t ht x).trans (hE.κ_le_κBound t))
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral, h_eq]
  calc ∫⁻ x, ∫⁻ ω, ENNReal.ofReal ((E t ω x - x) ^ 4) ∂P ∂μ
      ≤ ∫⁻ _, ENNReal.ofReal (hE.κBound) ∂μ := lintegral_mono h_inner
    _ = ENNReal.ofReal (hE.κBound) := by simp
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- Joint integrability of `(ω, x) ↦ (E_t(ω)(x) - x)^2` on `(Ω × ℝ, P ⊗ ρ)` under
`WesStandingAssumption`. -/
theorem integrable_kernel_sq_slice {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : ℕ → RandomPushforwardMap P} (hE : WesStandingAssumption P E) {t : ℕ} (ht : 1 ≤ t)
    (ρ : TauCeti.WassersteinSpace 2 ℝ) :
    Integrable (fun p : Ω × ℝ ↦ (E t p.1 p.2 - p.2) ^ 2)
      (P.prod ((ρ : ProbabilityMeasure ℝ) : Measure ℝ)) := by
  have := hE.isProbabilityMeasure
  let μ : Measure ℝ := ((ρ : ProbabilityMeasure ℝ) : Measure ℝ)
  have hmeas : AEStronglyMeasurable (fun p : Ω × ℝ ↦ (E t p.1 p.2 - p.2) ^ 2) (P.prod μ) :=
    (((E t).measurable_eval₂.sub measurable_snd).pow_const 2).aestronglyMeasurable
  have h_eq : ∫⁻ p : Ω × ℝ, ‖(E t p.1 p.2 - p.2) ^ 2‖ₑ ∂(P.prod μ) =
      ∫⁻ x, ∫⁻ ω, ENNReal.ofReal ((E t ω x - x) ^ 2) ∂P ∂μ := by
    rw [lintegral_prod_symm]
    · refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      refine lintegral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    · exact hmeas.eNorm
  have h_inner : ∀ x : ℝ, ∫⁻ ω, ENNReal.ofReal ((E t ω x - x) ^ 2) ∂P ≤
      ENNReal.ofReal (hE.σ t ^ 2) := by
    intro x
    have h2 := hE.integrable_sq_sub ht x
    rw [← ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall fun _ ↦ sq_nonneg _),
      hE.sq_sub_eq t ht x]
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral, h_eq]
  calc ∫⁻ x, ∫⁻ ω, ENNReal.ofReal ((E t ω x - x) ^ 2) ∂P ∂μ
      ≤ ∫⁻ _, ENNReal.ofReal (hE.σ t ^ 2) ∂μ := lintegral_mono h_inner
    _ = ENNReal.ofReal (hE.σ t ^ 2) := by simp
    _ < ⊤ := ENNReal.ofReal_lt_top

private structure SigmaCarrier {Ω : Type*} (m : MeasurableSpace Ω) where
  val : Ω

private instance instMeasurableSpaceSigmaCarrier {Ω : Type*} (m : MeasurableSpace Ω) :
    MeasurableSpace (SigmaCarrier m) :=
  m.comap SigmaCarrier.val

private lemma measurable_sigmaCarrier_mk_sub {Ω : Type*} (m : MeasurableSpace Ω) :
    @Measurable Ω (SigmaCarrier m) m (instMeasurableSpaceSigmaCarrier m) SigmaCarrier.mk := by
  rintro s ⟨t, ht, rfl⟩
  exact ht

private lemma measurable_sigmaCarrier_val {Ω : Type*} (m : MeasurableSpace Ω) :
    @Measurable (SigmaCarrier m) Ω (instMeasurableSpaceSigmaCarrier m) m SigmaCarrier.val :=
  fun _ hs ↦ ⟨_, hs, rfl⟩

private def sigmaCarrierEval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (E : RandomPushforwardMap P) : SigmaCarrier E.σAlg → ℝ → ℝ :=
  fun s x ↦ E.map s.val x

@[simp]
private lemma sigmaCarrierEval_mk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (E : RandomPushforwardMap P) (ω : Ω) :
    sigmaCarrierEval E ⟨ω⟩ = E ω := rfl

private lemma measurable_sigmaCarrierEval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (E : RandomPushforwardMap P) : Measurable (Function.uncurry (sigmaCarrierEval E)) := by
  have hcoord : @Measurable (SigmaCarrier E.σAlg × ℝ) (Ω × ℝ)
      inferInstance (E.σAlg.prod inferInstance) (fun p ↦ (p.1.val, p.2)) :=
    ((measurable_sigmaCarrier_val E.σAlg).comp measurable_fst).prodMk measurable_snd
  exact E.measurable_map.comp hcoord

/-- Strong measurability of `ω ↦ safeResidualLp (X ω) (E ω)` with respect to the ambient
σ-algebra when `X` is measurable. -/
theorem stronglyMeasurable_safeResidualLp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (E : RandomPushforwardMap P)
    {X : Ω → TauCeti.WassersteinSpace 2 ℝ} (hX : Measurable X) :
    StronglyMeasurable (fun ω ↦ safeResidualLp (X ω) (E ω)) := by
  let S := SigmaCarrier E.σAlg
  let Y : Ω → S := SigmaCarrier.mk
  have hY : Measurable Y := (measurable_sigmaCarrier_mk_sub E.σAlg).mono E.σAlg_le le_rfl
  exact (stronglyMeasurable_safeResidualLp_comp (sigmaCarrierEval E)
    (measurable_sigmaCarrierEval E)).comp_measurable (hX.prodMk hY)

/-- Strong measurability of `ω ↦ safeResidualLp (X ω) (E i ω)` with respect to
`wesHistorySigma E t` for `1 ≤ i ≤ t` when `X` is `wesHistorySigma E t`-measurable. -/
theorem stronglyMeasurable_safeResidualLp_history {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (E : ℕ → RandomPushforwardMap P) {i t : ℕ} (hi : 1 ≤ i) (hit : i ≤ t)
    {X : Ω → TauCeti.WassersteinSpace 2 ℝ} (hX : Measurable[wesHistorySigma E t] X) :
    StronglyMeasurable[wesHistorySigma E t] (fun ω ↦ safeResidualLp (X ω) (E i ω)) := by
  let S := SigmaCarrier (E i).σAlg
  let Y : Ω → S := SigmaCarrier.mk
  have hY : @Measurable Ω S (wesHistorySigma E t) (instMeasurableSpaceSigmaCarrier (E i).σAlg) Y :=
    @Measurable.mono Ω S (E i).σAlg (wesHistorySigma E t)
      (instMeasurableSpaceSigmaCarrier (E i).σAlg)
      (instMeasurableSpaceSigmaCarrier (E i).σAlg) Y
      (measurable_sigmaCarrier_mk_sub (E i).σAlg) (le_wesHistorySigma E hi hit) le_rfl
  exact (stronglyMeasurable_safeResidualLp_comp (sigmaCarrierEval (E i))
    (measurable_sigmaCarrierEval (E i))).comp_measurable
    (Measurable.prodMk (m := wesHistorySigma E t) hX hY)


/-- Conditional expectation disintegration against `wesHistorySigma E (t - 1)` for a history-
measurable variable `X` and an `(E t).σAlg`-measurable variable `Y`. -/
theorem WesStandingAssumption.condExp_history_slice {Ω S₁ S₂ F : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S₁] [MeasurableSpace S₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {P : Measure Ω} {E : ℕ → RandomPushforwardMap P} (hE : WesStandingAssumption P E)
    {t : ℕ} (ht : 1 ≤ t) {X : Ω → S₁} {Y : Ω → S₂}
    (hX : Measurable[wesHistorySigma E (t - 1)] X) (hY : Measurable[(E t).σAlg] Y)
    {φ : S₁ × S₂ → F} (hφ : StronglyMeasurable φ)
    (hφ_int : Integrable (fun ω ↦ φ (X ω, Y ω)) P) :
    P[fun ω ↦ φ (X ω, Y ω) | wesHistorySigma E (t - 1)] =ᵐ[P]
      fun ω ↦ lawSliceExpectation φ Y P (X ω) := by
  have := hE.isProbabilityMeasure
  have hY_amb : Measurable Y := hY.mono (E t).σAlg_le le_rfl
  have hind : Indep (wesHistorySigma E (t - 1)) (MeasurableSpace.comap Y ‹_›) P :=
    indep_of_indep_of_le_right (hE.indep_wesHistorySigma_sub_one ht) (Measurable.comap_le hY)
  exact condExp_comp_prod_ae_eq_lawSliceExpectation (wesHistorySigma_le E (t - 1))
    hX hY_amb hind hφ hφ_int

/-- Conditional expectation disintegration against `wesHistorySigma E (t - 1)` for continuous
functions of a history-measurable `X₁` and the residual kernel `safeResidualLp (X₀ ω) (E t ω)`. -/
theorem WesStandingAssumption.condExp_history_safeResidual_slice {Ω S₁ F : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S₁] [TopologicalSpace S₁]
    [TopologicalSpace.PseudoMetrizableSpace S₁] [SecondCountableTopology S₁]
    [OpensMeasurableSpace S₁] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {P : Measure Ω} {E : ℕ → RandomPushforwardMap P} (hE : WesStandingAssumption P E)
    {t : ℕ} (ht : 1 ≤ t) {X₀ : Ω → TauCeti.WassersteinSpace 2 ℝ} {X₁ : Ω → S₁}
    (hX₀ : Measurable[wesHistorySigma E (t - 1)] X₀)
    (hX₁ : Measurable[wesHistorySigma E (t - 1)] X₁)
    {ψ : S₁ × QuantileL2 → F} (hψ : Continuous ψ)
    (hψ_int : Integrable (fun ω ↦ ψ (X₁ ω, safeResidualLp (X₀ ω) (E t ω))) P) :
    P[fun ω ↦ ψ (X₁ ω, safeResidualLp (X₀ ω) (E t ω)) |
        wesHistorySigma E (t - 1)] =ᵐ[P]
      fun ω ↦ ∫ ω', ψ (X₁ ω, safeResidualLp (X₀ ω) (E t ω')) ∂P := by
  let S := SigmaCarrier (E t).σAlg
  let Y : Ω → S := SigmaCarrier.mk
  let g : S → ℝ → ℝ := sigmaCarrierEval (E t)
  have hsm_res : StronglyMeasurable (fun q : (TauCeti.WassersteinSpace 2 ℝ × S₁) × S ↦
      safeResidualLp q.1.1 (g q.2)) :=
    (stronglyMeasurable_safeResidualLp_comp g (measurable_sigmaCarrierEval (E t))).comp_measurable
      (measurable_fst.fst.prodMk measurable_snd)
  have hsm_X₁ : StronglyMeasurable (fun q : (TauCeti.WassersteinSpace 2 ℝ × S₁) × S ↦ q.1.2) :=
    (measurable_snd.comp measurable_fst).stronglyMeasurable
  let φ : (TauCeti.WassersteinSpace 2 ℝ × S₁) × S → F :=
    fun q ↦ ψ (q.1.2, safeResidualLp q.1.1 (g q.2))
  have hφ : StronglyMeasurable φ := hψ.comp_stronglyMeasurable (hsm_X₁.prodMk hsm_res)
  have hX : Measurable[wesHistorySigma E (t - 1)] (fun ω ↦ (X₀ ω, X₁ ω)) :=
    hX₀.prodMk hX₁
  have hY_sub : Measurable[(E t).σAlg] Y := measurable_sigmaCarrier_mk_sub (E t).σAlg
  have hcond := hE.condExp_history_slice ht hX hY_sub hφ hψ_int
  filter_upwards [hcond] with ω hω
  have hω' : P[fun ω ↦ ψ (X₁ ω, safeResidualLp (X₀ ω) (E t ω)) |
      wesHistorySigma E (t - 1)] ω = lawSliceExpectation φ Y P (X₀ ω, X₁ ω) := hω
  rw [hω', lawSliceExpectation_apply]
  rfl

private lemma condExp_safeResidualAt_slice {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : ℕ → RandomPushforwardMap P} (hE : WesStandingAssumption P E)
    {t : ℕ} (ht : 1 ≤ t) {X : Ω → TauCeti.WassersteinSpace 2 ℝ}
    (hX : Measurable[wesHistorySigma E (t - 1)] X)
    {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (hint : Integrable (fun ω ↦ safeResidualAt q (X ω) (E t ω)) P) :
    P[fun ω ↦ safeResidualAt q (X ω) (E t ω) | wesHistorySigma E (t - 1)] =ᵐ[P]
      fun ω ↦ ∫ ω', safeResidualAt q (X ω) (E t ω') ∂P := by
  let S := SigmaCarrier (E t).σAlg
  let Y : Ω → S := SigmaCarrier.mk
  let g : S → ℝ → ℝ := sigmaCarrierEval (E t)
  let φ : TauCeti.WassersteinSpace 2 ℝ × S → ℝ := fun p ↦ safeResidualAt q p.1 (g p.2)
  have hY_sub : Measurable[(E t).σAlg] Y := measurable_sigmaCarrier_mk_sub (E t).σAlg
  have hφ_meas : Measurable φ :=
    measurable_safeResidualAt_comp g (measurable_sigmaCarrierEval (E t)) hq
  have hcond := hE.condExp_history_slice ht hX hY_sub hφ_meas.stronglyMeasurable hint
  filter_upwards [hcond] with ω hω
  have hω' : P[fun ω ↦ safeResidualAt q (X ω) (E t ω) | wesHistorySigma E (t - 1)] ω =
      lawSliceExpectation φ Y P (X ω) := hω
  rw [hω', lawSliceExpectation_apply]
  rfl


/-- Under `WesStandingAssumption`, the quantile residual `F_t` lies in `L^4(P; L^2(0, 1))` for all
`t ≥ 1`. -/
theorem WesStandingAssumption.memLp_four_quantileResidualLp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : ℕ → RandomPushforwardMap P} (hE : WesStandingAssumption P E)
    {θ_star : ℝ} (hθ : θ_star ∈ Icc (0 : ℝ) 1)
    (μ₀ : TauCeti.WassersteinSpace 2 ℝ) {t : ℕ} (ht : 1 ≤ t) :
    MemLp (quantileResidualLp (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) t) 4 P := by
  have := hE.isProbabilityMeasure
  let S := SigmaCarrier (E t).σAlg
  let X : Ω → TauCeti.WassersteinSpace 2 ℝ := wesPredictor E θ_star μ₀ (t - 1)
  let Y : Ω → S := SigmaCarrier.mk
  let g : S → ℝ → ℝ := sigmaCarrierEval (E t)
  have hX_hist : Measurable[wesHistorySigma E (t - 1)] X :=
    measurable_wesPredictor_history E hθ μ₀ (t - 1)
  have hX : Measurable X := hX_hist.mono (wesHistorySigma_le E (t - 1)) le_rfl
  have hY_sub : Measurable[(E t).σAlg] Y := measurable_sigmaCarrier_mk_sub (E t).σAlg
  have hY : Measurable Y := hY_sub.mono (E t).σAlg_le le_rfl
  have hsm_res : StronglyMeasurable (fun p : TauCeti.WassersteinSpace 2 ℝ × S ↦
      safeResidualLp p.1 (g p.2)) :=
    stronglyMeasurable_safeResidualLp_comp g (measurable_sigmaCarrierEval (E t))
  have hmeas_F : AEStronglyMeasurable
      (quantileResidualLp (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) t) P := by
    have heq : quantileResidualLp (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) t =
        fun ω ↦ safeResidualLp (X ω) (g (Y ω)) :=
      funext (quantileResidualLp_wesProcess_eq_safeResidualLp E θ_star μ₀ ht)
    rw [heq]
    exact (hsm_res.comp_measurable (hX.prodMk hY)).aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hmeas_F (by norm_num) ENNReal.ofNat_ne_top]
  have h_eq_fn : (fun ω ↦ ‖quantileResidualLp (wesPredictor E θ_star μ₀)
      (wesObservable E θ_star μ₀) t ω‖ ^ (4 : ℝ)) =
      fun ω ↦ ‖safeResidualLp (X ω) (g (Y ω))‖ ^ (4 : ℕ) := by
    ext ω
    rw [quantileResidualLp_wesProcess_eq_safeResidualLp E θ_star μ₀ ht ω]
    norm_cast
  simp only [ENNReal.toReal_ofNat]
  rw [show (fun x ↦ ‖quantileResidualLp (wesPredictor E θ_star μ₀)
      (wesObservable E θ_star μ₀) t x‖ ^ (4 : ℝ)) =
      fun ω ↦ ‖safeResidualLp (X ω) (g (Y ω))‖ ^ (4 : ℕ) from h_eq_fn]
  have hφ_meas : Measurable (fun p : TauCeti.WassersteinSpace 2 ℝ × S ↦
      ‖safeResidualLp p.1 (g p.2)‖ ^ (4 : ℕ)) :=
    ((continuous_norm.pow 4).comp_stronglyMeasurable hsm_res).measurable
  have h_lint : ∫⁻ ω, ‖‖safeResidualLp (X ω) (g (Y ω))‖ ^ (4 : ℕ)‖ₑ ∂P =
      ∫⁻ ρ, ∫⁻ ω', ENNReal.ofReal (‖safeResidualLp ρ (g (Y ω'))‖ ^ (4 : ℕ)) ∂P ∂(P.map X) := by
    have h_enorm : (fun ω ↦ ‖‖safeResidualLp (X ω) (g (Y ω))‖ ^ (4 : ℕ)‖ₑ) =
        fun ω ↦ ENNReal.ofReal (‖safeResidualLp (X ω) (g (Y ω))‖ ^ (4 : ℕ)) := by
      ext ω
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
    rw [h_enorm]
    exact hE.lintegral_comp_history ht hX_hist hY_sub (ENNReal.measurable_ofReal.comp hφ_meas)
  have h_slice : ∀ ρ : TauCeti.WassersteinSpace 2 ℝ,
      ∫⁻ ω', ENNReal.ofReal (‖safeResidualLp ρ (g (Y ω'))‖ ^ (4 : ℕ)) ∂P ≤
        ENNReal.ofReal (hE.κBound) := by
    intro ρ
    have h_k4_aemeas : AEMeasurable (fun p : Ω × ℝ ↦ ENNReal.ofReal ((E t p.1 p.2 - p.2) ^ 4))
        (P.prod ((ρ : ProbabilityMeasure ℝ) : Measure ℝ)) :=
      (ENNReal.measurable_ofReal.comp
        (((E t).measurable_eval₂.sub measurable_snd).pow_const 4)).aemeasurable
    have hae : (fun ω' ↦ ENNReal.ofReal (‖safeResidualLp ρ (g (Y ω'))‖ ^ (4 : ℕ))) ≤ᵐ[P]
        fun ω' ↦ ENNReal.ofReal
          (∫ x, (E t ω' x - x) ^ 4 ∂((ρ : ProbabilityMeasure ℝ) : Measure ℝ)) := by
      filter_upwards [(E t).ae_monotone, hE.ae_memLp_sub ht ρ,
        (integrable_kernel_fourth_slice hE ht ρ).prod_right_ae] with ω' hmono hlp h4
      exact ENNReal.ofReal_le_ofReal (norm_pow_four_safeResidualLp_le_integral ρ hmono hlp h4)
    calc ∫⁻ ω', ENNReal.ofReal (‖safeResidualLp ρ (g (Y ω'))‖ ^ (4 : ℕ)) ∂P
        ≤ ∫⁻ ω', ENNReal.ofReal
            (∫ x, (E t ω' x - x) ^ 4 ∂((ρ : ProbabilityMeasure ℝ) : Measure ℝ)) ∂P :=
          lintegral_mono_ae hae
      _ = ∫⁻ ω', ∫⁻ x, ENNReal.ofReal ((E t ω' x - x) ^ 4)
            ∂((ρ : ProbabilityMeasure ℝ) : Measure ℝ) ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [(integrable_kernel_fourth_slice hE ht ρ).prod_right_ae] with ω' h4
          exact ofReal_integral_eq_lintegral_ofReal h4 (Eventually.of_forall fun _ ↦ by positivity)
      _ = ∫⁻ p : Ω × ℝ, ENNReal.ofReal ((E t p.1 p.2 - p.2) ^ 4)
            ∂(P.prod ((ρ : ProbabilityMeasure ℝ) : Measure ℝ)) :=
          (lintegral_prod (fun p : Ω × ℝ ↦ ENNReal.ofReal ((E t p.1 p.2 - p.2) ^ 4))
            h_k4_aemeas).symm
      _ = ∫⁻ x, ∫⁻ ω', ENNReal.ofReal ((E t ω' x - x) ^ 4) ∂P
            ∂((ρ : ProbabilityMeasure ℝ) : Measure ℝ) :=
          lintegral_prod_symm (fun p : Ω × ℝ ↦ ENNReal.ofReal ((E t p.1 p.2 - p.2) ^ 4))
            h_k4_aemeas
      _ ≤ ∫⁻ _, ENNReal.ofReal (hE.κBound) ∂((ρ : ProbabilityMeasure ℝ) : Measure ℝ) := by
          refine lintegral_mono fun x ↦ ?_
          rw [← ofReal_integral_eq_lintegral_ofReal (hE.integrable_pow_four t ht x)
            (Eventually.of_forall fun _ ↦ by positivity)]
          exact ENNReal.ofReal_le_ofReal ((hE.pow_four_le t ht x).trans (hE.κ_le_κBound t))
      _ = ENNReal.ofReal (hE.κBound) := by simp
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 ‹IsProbabilityMeasure P›
  refine ⟨(hφ_meas.comp (hX.prodMk hY)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, h_lint]
  calc ∫⁻ ρ, ∫⁻ ω', ENNReal.ofReal (‖safeResidualLp ρ (g (Y ω'))‖ ^ (4 : ℕ)) ∂P ∂(P.map X)
      ≤ ∫⁻ _, ENNReal.ofReal (hE.κBound) ∂(P.map X) := lintegral_mono h_slice
    _ = ENNReal.ofReal (hE.κBound) := by simp
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- Under `WesStandingAssumption`, `F_t`, `‖F_t‖^2`, and `‖F_t‖^4` are Bochner integrable for all
`t ≥ 1`. -/
theorem WesStandingAssumption.integrable_quantileResidualLp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : ℕ → RandomPushforwardMap P} (hE : WesStandingAssumption P E)
    {θ_star : ℝ} (hθ : θ_star ∈ Icc (0 : ℝ) 1)
    (μ₀ : TauCeti.WassersteinSpace 2 ℝ) {t : ℕ} (ht : 1 ≤ t) :
    Integrable (quantileResidualLp (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) t) P ∧
      Integrable (fun ω ↦
        ‖quantileResidualLp (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) t ω‖ ^ 2) P ∧
      Integrable (fun ω ↦
        ‖quantileResidualLp (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) t ω‖ ^ 4) P := by
  have := hE.isProbabilityMeasure
  have h4 := hE.memLp_four_quantileResidualLp hθ μ₀ ht
  exact ⟨h4.integrable (by norm_num), integrable_sq_of_memLp_four h4.norm,
    integrable_pow_four_of_memLp_four h4.norm⟩

/-! ### 2. Conditional and Unconditional Moment Properties of `F_t`
(`\label{lem:residual_property}`) -/

private lemma slice_integrable_safeResidualAt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : ℕ → RandomPushforwardMap P} (hE : WesStandingAssumption P E) {t : ℕ} (ht : 1 ≤ t)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ρ : TauCeti.WassersteinSpace 2 ℝ) :
    Integrable (fun ω' ↦ safeResidualAt q ρ (E t ω')) P ∧
      ∫⁻ ω', ENNReal.ofReal ((safeResidualAt q ρ (E t ω')) ^ 2) ∂P ≤
        ENNReal.ofReal (3 * hE.σ t ^ 2 + 2) := by
  have := hE.isProbabilityMeasure
  let S := SigmaCarrier (E t).σAlg
  let Y : Ω → S := SigmaCarrier.mk
  let g : S → ℝ → ℝ := sigmaCarrierEval (E t)
  have hY : Measurable Y := (measurable_sigmaCarrier_mk_sub (E t).σAlg).mono (E t).σAlg_le le_rfl
  have hmeas_slice : Measurable (fun ω' ↦ safeResidualAt q ρ (E t ω')) :=
    (measurable_safeResidualAt_comp g (measurable_sigmaCarrierEval (E t)) ⟨hq0, hq1⟩).comp
      (measurable_const.prodMk hY)
  let x₀ := ((ρ : ProbabilityMeasure ℝ) : Measure ℝ).quantile q
  let dom : Ω → ℝ := fun ω' ↦
    2 * (E t ω' (x₀ - 1) - (x₀ - 1)) ^ 2 + 2 + (E t ω' x₀ - x₀) ^ 2
  have hae_le : (fun ω' ↦ safeResidualAt q ρ (E t ω') ^ 2) ≤ᵐ[P] dom := by
    filter_upwards [(E t).ae_monotone, hE.ae_memLp_sub ht ρ] with ω' hmono hlp
    have hpush : safeWassersteinPushforward ρ (E t ω') =
        MeasureTheory.wassersteinPushforward ρ (E t ω') hlp :=
      safeWassersteinPushforward_of_memLp ρ hlp
    have h_hi : safeResidualAt q ρ (E t ω') ≤ E t ω' x₀ - x₀ := by
      dsimp only [safeResidualAt, x₀]
      rw [hpush]
      linarith [quantile_wassersteinPushforward_le ρ hmono hlp hq0 hq1]
    have h_lo : E t ω' (x₀ - 1) - x₀ ≤ safeResidualAt q ρ (E t ω') := by
      dsimp only [safeResidualAt, x₀]
      rw [hpush]
      linarith [le_quantile_wassersteinPushforward_of_lt ρ hmono hlp hq0 hq1 (sub_one_lt x₀)]
    dsimp only [dom]
    by_cases hy : 0 ≤ safeResidualAt q ρ (E t ω')
    · have h1 : safeResidualAt q ρ (E t ω') ^ 2 ≤ (E t ω' x₀ - x₀) ^ 2 := by nlinarith
      have h2 : 0 ≤ 2 * (E t ω' (x₀ - 1) - (x₀ - 1)) ^ 2 + 2 := by positivity
      linarith
    · have h1 : safeResidualAt q ρ (E t ω') ^ 2 ≤
          ((E t ω' (x₀ - 1) - (x₀ - 1)) - 1) ^ 2 := by nlinarith
      have h2 : ((E t ω' (x₀ - 1) - (x₀ - 1)) - 1) ^ 2 ≤
          2 * (E t ω' (x₀ - 1) - (x₀ - 1)) ^ 2 + 2 :=
        by nlinarith [sq_nonneg ((E t ω' (x₀ - 1) - (x₀ - 1)) + 1)]
      have h3 : 0 ≤ (E t ω' x₀ - x₀) ^ 2 := sq_nonneg _
      linarith
  have hdom_int : Integrable dom P :=
    (((hE.integrable_sq_sub ht (x₀ - 1)).const_mul 2).fun_add (integrable_const 2)).fun_add
      (hE.integrable_sq_sub ht x₀)
  have hint_sq : Integrable (fun ω' ↦ safeResidualAt q ρ (E t ω') ^ 2) P := by
    refine Integrable.mono' hdom_int (hmeas_slice.pow_const 2).aestronglyMeasurable ?_
    refine hae_le.mono fun ω' hle ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hle
  have hint_fn : Integrable (fun ω' ↦ safeResidualAt q ρ (E t ω')) P :=
    ((memLp_two_iff_integrable_sq hmeas_slice.aestronglyMeasurable).2 hint_sq).integrable
      one_le_two
  have hdom_integral : ∫ ω', dom ω' ∂P = 3 * hE.σ t ^ 2 + 2 := by
    dsimp only [dom]
    rw [MeasureTheory.integral_add
        (f := fun ω' ↦ 2 * (E t ω' (x₀ - 1) - (x₀ - 1)) ^ 2 + 2)
        (g := fun ω' ↦ (E t ω' x₀ - x₀) ^ 2)
        (((hE.integrable_sq_sub ht (x₀ - 1)).const_mul 2).fun_add (integrable_const 2))
        (hE.integrable_sq_sub ht x₀),
      MeasureTheory.integral_add
        (f := fun ω' ↦ 2 * (E t ω' (x₀ - 1) - (x₀ - 1)) ^ 2)
        (g := fun _ ↦ (2 : ℝ))
        ((hE.integrable_sq_sub ht (x₀ - 1)).const_mul 2) (integrable_const 2),
      integral_const_mul, integral_const, probReal_univ, one_smul,
      hE.sq_sub_eq t ht (x₀ - 1), hE.sq_sub_eq t ht x₀]
    ring
  have hlint_le : ∫⁻ ω', ENNReal.ofReal ((safeResidualAt q ρ (E t ω')) ^ 2) ∂P ≤
      ENNReal.ofReal (3 * hE.σ t ^ 2 + 2) := by
    calc ∫⁻ ω', ENNReal.ofReal ((safeResidualAt q ρ (E t ω')) ^ 2) ∂P
        ≤ ∫⁻ ω', ENNReal.ofReal (dom ω') ∂P :=
          lintegral_mono_ae (hae_le.mono fun _ h ↦ ENNReal.ofReal_le_ofReal h)
      _ = ENNReal.ofReal (∫ ω', dom ω' ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal hdom_int
            (Eventually.of_forall fun _ ↦ by positivity)).symm
      _ = ENNReal.ofReal (3 * hE.σ t ^ 2 + 2) := by rw [hdom_integral]
  exact ⟨hint_fn, hlint_le⟩

private lemma slice_integral_safeResidualAt_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : ℕ → RandomPushforwardMap P} (hE : WesStandingAssumption P E) {t : ℕ} (ht : 1 ≤ t)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ρ : TauCeti.WassersteinSpace 2 ℝ) :
    ∫ ω', safeResidualAt q ρ (E t ω') ∂P = 0 := by
  have := hE.isProbabilityMeasure
  have hint_slice := (slice_integrable_safeResidualAt hE ht hq0 hq1 ρ).1
  let x₀ := ((ρ : ProbabilityMeasure ℝ) : Measure ℝ).quantile q
  have hae_upper : (fun ω' ↦ safeResidualAt q ρ (E t ω')) ≤ᵐ[P] fun ω' ↦ E t ω' x₀ - x₀ := by
    filter_upwards [(E t).ae_monotone, hE.ae_memLp_sub ht ρ] with ω' hmono hlp
    dsimp only [safeResidualAt, x₀]
    rw [safeWassersteinPushforward_of_memLp ρ hlp]
    linarith [quantile_wassersteinPushforward_le ρ hmono hlp hq0 hq1]
  have h_upper : ∫ ω', safeResidualAt q ρ (E t ω') ∂P ≤ 0 := by
    calc ∫ ω', safeResidualAt q ρ (E t ω') ∂P
        ≤ ∫ ω', (E t ω' x₀ - x₀) ∂P :=
          integral_mono_ae hint_slice (hE.integrable_sub ht x₀) hae_upper
      _ = 0 := hE.mean_sub_eq_zero t ht x₀
  have h_lower_n : ∀ n : ℕ, -(1 / ((n : ℝ) + 1)) ≤ ∫ ω', safeResidualAt q ρ (E t ω') ∂P := by
    intro n
    let δ : ℝ := 1 / ((n : ℝ) + 1)
    have hδ_pos : 0 < δ := one_div_pos.2 (Nat.cast_add_one_pos n)
    have hae_lower : (fun ω' ↦ (E t ω' (x₀ - δ) - (x₀ - δ)) - δ) ≤ᵐ[P]
        fun ω' ↦ safeResidualAt q ρ (E t ω') := by
      filter_upwards [(E t).ae_monotone, hE.ae_memLp_sub ht ρ] with ω' hmono hlp
      dsimp only [safeResidualAt, x₀]
      rw [safeWassersteinPushforward_of_memLp ρ hlp]
      linarith [le_quantile_wassersteinPushforward_of_lt ρ hmono hlp hq0 hq1
        (sub_lt_self x₀ hδ_pos)]
    have hint_lo : Integrable (fun ω' ↦ (E t ω' (x₀ - δ) - (x₀ - δ)) - δ) P :=
      (hE.integrable_sub ht (x₀ - δ)).sub (integrable_const δ)
    have h_int_lo : ∫ ω', ((E t ω' (x₀ - δ) - (x₀ - δ)) - δ) ∂P = -δ := by
      rw [integral_sub (hE.integrable_sub ht (x₀ - δ)) (integrable_const δ),
        hE.mean_sub_eq_zero t ht (x₀ - δ), integral_const, probReal_univ, one_smul, zero_sub]
    calc -δ = ∫ ω', ((E t ω' (x₀ - δ) - (x₀ - δ)) - δ) ∂P := h_int_lo.symm
      _ ≤ ∫ ω', safeResidualAt q ρ (E t ω') ∂P :=
          integral_mono_ae hint_lo hint_slice hae_lower
  have htend : Tendsto (fun n : ℕ ↦ -(1 / ((n : ℝ) + 1))) atTop (nhds 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  have h_lower : 0 ≤ ∫ ω', safeResidualAt q ρ (E t ω') ∂P :=
    le_of_tendsto htend (Eventually.of_forall h_lower_n)
  exact le_antisymm h_upper h_lower

/-- Under `WesStandingAssumption`, `ω ↦ F_t(ω)(q)` is Bochner integrable for every `t ≥ 1` and
`q ∈ (0, 1)`. -/
theorem WesStandingAssumption.integrable_quantileResidual_pointwise {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : ℕ → RandomPushforwardMap P} (hE : WesStandingAssumption P E)
    {θ_star : ℝ} (hθ : θ_star ∈ Icc (0 : ℝ) 1)
    (μ₀ : TauCeti.WassersteinSpace 2 ℝ) {t : ℕ} (ht : 1 ≤ t) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Integrable (fun ω ↦
      quantileResidual (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) t ω q) P := by
  have := hE.isProbabilityMeasure
  have hq : q ∈ Ioo (0 : ℝ) 1 := ⟨hq0, hq1⟩
  let S := SigmaCarrier (E t).σAlg
  let X : Ω → TauCeti.WassersteinSpace 2 ℝ := wesPredictor E θ_star μ₀ (t - 1)
  let Y : Ω → S := SigmaCarrier.mk
  let g : S → ℝ → ℝ := sigmaCarrierEval (E t)
  have hX_hist : Measurable[wesHistorySigma E (t - 1)] X :=
    measurable_wesPredictor_history E hθ μ₀ (t - 1)
  have hX : Measurable X := hX_hist.mono (wesHistorySigma_le E (t - 1)) le_rfl
  have hY_sub : Measurable[(E t).σAlg] Y := measurable_sigmaCarrier_mk_sub (E t).σAlg
  have hY : Measurable Y := hY_sub.mono (E t).σAlg_le le_rfl
  have hφ_meas : Measurable (fun p : TauCeti.WassersteinSpace 2 ℝ × S ↦
      safeResidualAt q p.1 (g p.2)) :=
    measurable_safeResidualAt_comp g (measurable_sigmaCarrierEval (E t)) hq
  have hint_sq : Integrable (fun ω ↦ (safeResidualAt q (X ω) (g (Y ω))) ^ 2) P := by
    have h_lint : ∫⁻ ω, ‖(safeResidualAt q (X ω) (g (Y ω))) ^ 2‖ₑ ∂P =
        ∫⁻ ρ, ∫⁻ ω', ENNReal.ofReal ((safeResidualAt q ρ (g (Y ω'))) ^ 2) ∂P ∂(P.map X) := by
      have h_enorm : (fun ω ↦ ‖(safeResidualAt q (X ω) (g (Y ω))) ^ 2‖ₑ) =
          fun ω ↦ ENNReal.ofReal ((safeResidualAt q (X ω) (g (Y ω))) ^ 2) := by
        ext ω
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
      rw [h_enorm]
      exact hE.lintegral_comp_history ht hX_hist hY_sub
        (ENNReal.measurable_ofReal.comp (hφ_meas.pow_const 2))
    have : IsProbabilityMeasure (P.map X) :=
      (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 ‹IsProbabilityMeasure P›
    refine ⟨((hφ_meas.pow_const 2).comp (hX.prodMk hY)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, h_lint]
    calc ∫⁻ ρ, ∫⁻ ω', ENNReal.ofReal ((safeResidualAt q ρ (g (Y ω'))) ^ 2) ∂P ∂(P.map X)
        ≤ ∫⁻ _, ENNReal.ofReal (3 * hE.σ t ^ 2 + 2) ∂(P.map X) :=
          lintegral_mono fun ρ ↦ (slice_integrable_safeResidualAt hE ht hq0 hq1 ρ).2
      _ = ENNReal.ofReal (3 * hE.σ t ^ 2 + 2) := by simp
      _ < ⊤ := ENNReal.ofReal_lt_top
  have heq : (fun ω ↦ quantileResidual (wesPredictor E θ_star μ₀)
      (wesObservable E θ_star μ₀) t ω q) = fun ω ↦ safeResidualAt q (X ω) (g (Y ω)) :=
    funext (quantileResidual_wesProcess_eq_safeResidualAt E θ_star μ₀ ht q)
  rw [heq]
  exact ((memLp_two_iff_integrable_sq
    (hφ_meas.comp (hX.prodMk hY)).aestronglyMeasurable).2 hint_sq).integrable one_le_two

/-- **Conditional and Unconditional Pointwise Mean of `F_t` (`\label{lem:residual_property}`
item 1)**: for every `t ≥ 1` and `q ∈ (0, 1)`, `E[F_t(q) | ℱ_{t-1}] = 0` a.s. and `E[F_t(q)] = 0`.
-/
theorem WesStandingAssumption.condExp_quantileResidual_pointwise {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : ℕ → RandomPushforwardMap P} (hE : WesStandingAssumption P E)
    {θ_star : ℝ} (hθ : θ_star ∈ Icc (0 : ℝ) 1)
    (μ₀ : TauCeti.WassersteinSpace 2 ℝ) {t : ℕ} (ht : 1 ≤ t) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    P[fun ω ↦ quantileResidual (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) t ω q |
        wesHistorySigma E (t - 1)] =ᵐ[P] 0 ∧
      ∫ ω, quantileResidual (wesPredictor E θ_star μ₀)
        (wesObservable E θ_star μ₀) t ω q ∂P = 0 := by
  have := hE.isProbabilityMeasure
  let X : Ω → TauCeti.WassersteinSpace 2 ℝ := wesPredictor E θ_star μ₀ (t - 1)
  have hX_hist : Measurable[wesHistorySigma E (t - 1)] X :=
    measurable_wesPredictor_history E hθ μ₀ (t - 1)
  have heq : (fun ω ↦ quantileResidual (wesPredictor E θ_star μ₀)
      (wesObservable E θ_star μ₀) t ω q) = fun ω ↦ safeResidualAt q (X ω) (E t ω) :=
    funext (quantileResidual_wesProcess_eq_safeResidualAt E θ_star μ₀ ht q)
  have hint : Integrable (fun ω ↦ safeResidualAt q (X ω) (E t ω)) P := by
    rw [← heq]
    exact hE.integrable_quantileResidual_pointwise hθ μ₀ ht hq0 hq1
  have hcond : P[fun ω ↦ quantileResidual (wesPredictor E θ_star μ₀)
      (wesObservable E θ_star μ₀) t ω q | wesHistorySigma E (t - 1)] =ᵐ[P] 0 := by
    rw [heq]
    filter_upwards [condExp_safeResidualAt_slice hE ht hX_hist ⟨hq0, hq1⟩ hint] with ω hω
    rw [hω]
    exact slice_integral_safeResidualAt_eq_zero hE ht hq0 hq1 (X ω)
  refine ⟨hcond, ?_⟩
  rw [← integral_condExp (wesHistorySigma_le E (t - 1)), integral_congr_ae hcond]
  simp

/-- Fixed-`q` almost-sure pushforward quantile formula under `WesStandingAssumption` (without
continuity assumptions): for every fixed `t ≥ 1` and `q ∈ (0, 1)`,
`V_t(ω)(q) = E_t(ω)(U_{t-1}(ω)(q))` for `P`-almost every `ω`. -/
theorem WesStandingAssumption.ae_quantile_wesObservable_eq_at {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : ℕ → RandomPushforwardMap P} (hE : WesStandingAssumption P E)
    {θ_star : ℝ} (hθ : θ_star ∈ Icc (0 : ℝ) 1) (μ₀ : TauCeti.WassersteinSpace 2 ℝ)
    {t : ℕ} (ht : 1 ≤ t) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ᵐ ω ∂P,
      ((wesObservable E θ_star μ₀ t ω : ProbabilityMeasure ℝ) : Measure ℝ).quantile q =
        E t ω (((wesPredictor E θ_star μ₀ (t - 1) ω : ProbabilityMeasure ℝ) :
          Measure ℝ).quantile q) := by
  have := hE.isProbabilityMeasure
  have hq : q ∈ Ioo (0 : ℝ) 1 := ⟨hq0, hq1⟩
  let S := SigmaCarrier (E t).σAlg
  let X : Ω → TauCeti.WassersteinSpace 2 ℝ := wesPredictor E θ_star μ₀ (t - 1)
  let Y : Ω → S := SigmaCarrier.mk
  let g : S → ℝ → ℝ := sigmaCarrierEval (E t)
  have hg_unc : Measurable (Function.uncurry g) := measurable_sigmaCarrierEval (E t)
  have hX_hist : Measurable[wesHistorySigma E (t - 1)] X :=
    measurable_wesPredictor_history E hθ μ₀ (t - 1)
  have hX_amb : Measurable X := hX_hist.mono (wesHistorySigma_le E (t - 1)) le_rfl
  have hY_sub : Measurable[(E t).σAlg] Y := measurable_sigmaCarrier_mk_sub (E t).σAlg
  have hY_amb : Measurable Y := hY_sub.mono (E t).σAlg_le le_rfl
  have hq_prob : Measurable (fun m : ProbabilityMeasure ℝ ↦ (m : Measure ℝ).quantile q) :=
    Measure.measurable_quantile_probabilityMeasure.comp
      (measurable_id.prodMk (measurable_const : Measurable fun _ : ProbabilityMeasure ℝ ↦
        (⟨q, hq⟩ : Ioo (0 : ℝ) 1)))
  let f₁ : TauCeti.WassersteinSpace 2 ℝ × S → ℝ := fun p ↦
    ((safeWassersteinPushforward p.1 (g p.2) : ProbabilityMeasure ℝ) : Measure ℝ).quantile q
  let f₂ : TauCeti.WassersteinSpace 2 ℝ × S → ℝ := fun p ↦
    g p.2 (((p.1 : ProbabilityMeasure ℝ) : Measure ℝ).quantile q)
  have hf₁ : Measurable f₁ :=
    hq_prob.comp (TauCeti.WassersteinSpace.measurable_toProbabilityMeasure.comp
      (measurable_safeWassersteinPushforward_comp g hg_unc))
  have hf₂ : Measurable f₂ :=
    hg_unc.comp (measurable_snd.prodMk
      (hq_prob.comp (TauCeti.WassersteinSpace.measurable_toProbabilityMeasure.comp measurable_fst)))
  let bad : TauCeti.WassersteinSpace 2 ℝ × S → ℝ≥0∞ := fun p ↦ if f₁ p = f₂ p then 0 else 1
  have hbad_meas : Measurable bad :=
    Measurable.ite (measurableSet_eq_fun hf₁ hf₂) measurable_const measurable_const
  have hslice_ae : ∀ ρ : TauCeti.WassersteinSpace 2 ℝ, ∀ᵐ ω' ∂P, f₁ (ρ, Y ω') = f₂ (ρ, Y ω') := by
    intro ρ
    let x₀ := ((ρ : ProbabilityMeasure ℝ) : Measure ℝ).quantile q
    have hint_slice := (slice_integrable_safeResidualAt hE ht hq0 hq1 ρ).1
    have hzero_slice := slice_integral_safeResidualAt_eq_zero hE ht hq0 hq1 ρ
    have hd_nonneg : ∀ᵐ ω' ∂P, 0 ≤ (E t ω' x₀ - x₀) - safeResidualAt q ρ (E t ω') := by
      filter_upwards [(E t).ae_monotone, hE.ae_memLp_sub ht ρ] with ω' hmono hlp
      dsimp only [safeResidualAt, x₀]
      rw [safeWassersteinPushforward_of_memLp ρ hlp]
      linarith [quantile_wassersteinPushforward_le ρ hmono hlp hq0 hq1]
    have hd_int : Integrable (fun ω' ↦ (E t ω' x₀ - x₀) - safeResidualAt q ρ (E t ω')) P :=
      (hE.integrable_sub ht x₀).sub hint_slice
    have hd_zero : ∫ ω', ((E t ω' x₀ - x₀) - safeResidualAt q ρ (E t ω')) ∂P = 0 := by
      rw [integral_sub (hE.integrable_sub ht x₀) hint_slice, hE.mean_sub_eq_zero t ht x₀,
        hzero_slice, sub_zero]
    have hd_ae : (fun ω' ↦ (E t ω' x₀ - x₀) - safeResidualAt q ρ (E t ω')) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hd_nonneg hd_int).1 hd_zero
    filter_upwards [hd_ae] with ω' hω'
    dsimp only [Pi.zero_apply, safeResidualAt, x₀] at hω'
    change ((safeWassersteinPushforward ρ (E t ω') : ProbabilityMeasure ℝ) : Measure ℝ).quantile q =
      E t ω' x₀
    linarith
  have htotal : ∫⁻ ω, bad (X ω, Y ω) ∂P = 0 := by
    rw [hE.lintegral_comp_history ht hX_hist hY_sub hbad_meas]
    have hinner : ∀ ρ : TauCeti.WassersteinSpace 2 ℝ, ∫⁻ ω', bad (ρ, Y ω') ∂P = 0 := by
      intro ρ
      have hae0 : (fun ω' ↦ bad (ρ, Y ω')) =ᵐ[P] fun _ ↦ (0 : ℝ≥0∞) :=
        (hslice_ae ρ).mono fun ω' hω' ↦ by simp [bad, hω']
      rw [lintegral_congr_ae hae0]
      simp
    simp_rw [hinner]
    simp
  have hae0 : (fun ω ↦ bad (X ω, Y ω)) =ᵐ[P] 0 :=
    (lintegral_eq_zero_iff (hbad_meas.comp (hX_amb.prodMk hY_amb))).1 htotal
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  filter_upwards [hae0] with ω hω
  simp only [Pi.zero_apply] at hω
  have h_eq : f₁ (X ω, Y ω) = f₂ (X ω, Y ω) := by
    by_contra hne
    simp [bad, hne] at hω
  dsimp only [f₁, f₂, X, Y, g] at h_eq
  simpa [wesObservable_succ, sigmaCarrierEval_mk] using h_eq

/-- Fixed-`q` almost-sure quantile-residual representation under `WesStandingAssumption` (without
continuity assumptions): for every fixed `t ≥ 1` and `q ∈ (0, 1)`,
`F_t(ω)(q) = E_t(ω)(U_{t-1}(ω)(q)) - U_{t-1}(ω)(q)` for `P`-almost every `ω`. -/
theorem WesStandingAssumption.ae_quantileResidual_wesProcess_eq_at {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : ℕ → RandomPushforwardMap P} (hE : WesStandingAssumption P E)
    {θ_star : ℝ} (hθ : θ_star ∈ Icc (0 : ℝ) 1) (μ₀ : TauCeti.WassersteinSpace 2 ℝ)
    {t : ℕ} (ht : 1 ≤ t) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ᵐ ω ∂P,
      quantileResidual (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) t ω q =
        E t ω (((wesPredictor E θ_star μ₀ (t - 1) ω : ProbabilityMeasure ℝ) :
          Measure ℝ).quantile q) -
          ((wesPredictor E θ_star μ₀ (t - 1) ω : ProbabilityMeasure ℝ) :
            Measure ℝ).quantile q := by
  filter_upwards [hE.ae_quantile_wesObservable_eq_at hθ μ₀ ht hq0 hq1] with ω hω
  simp [hω]

private lemma condExp_inner_const_quantileResidualLp_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : ℕ → RandomPushforwardMap P} (hE : WesStandingAssumption P E)
    {θ_star : ℝ} (hθ : θ_star ∈ Icc (0 : ℝ) 1) (μ₀ : TauCeti.WassersteinSpace 2 ℝ)
    {t : ℕ} (ht : 1 ≤ t) (z : QuantileL2) :
    P[fun ω ↦ @inner ℝ QuantileL2 _
        (quantileResidualLp (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) t ω) z |
        wesHistorySigma E (t - 1)] =ᵐ[P] 0 := by
  have := hE.isProbabilityMeasure
  let X₀ : Ω → TauCeti.WassersteinSpace 2 ℝ := wesPredictor E θ_star μ₀ (t - 1)
  let X₁ : Ω → ℝ := fun _ ↦ 0
  let ψ : ℝ × QuantileL2 → ℝ := fun p ↦ @inner ℝ QuantileL2 _ p.2 z
  have hX₀ : Measurable[wesHistorySigma E (t - 1)] X₀ :=
    measurable_wesPredictor_history E hθ μ₀ (t - 1)
  have hX₁ : Measurable[wesHistorySigma E (t - 1)] X₁ := measurable_const
  have hψ : Continuous ψ := continuous_snd.inner continuous_const
  have heq : (fun ω ↦ @inner ℝ QuantileL2 _
      (quantileResidualLp (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) t ω) z) =
      fun ω ↦ ψ (X₁ ω, safeResidualLp (X₀ ω) (E t ω)) := by
    ext ω
    exact congrArg (fun u ↦ @inner ℝ QuantileL2 _ u z)
      (quantileResidualLp_wesProcess_eq_safeResidualLp E θ_star μ₀ ht ω)
  have hint : Integrable (fun ω ↦ ψ (X₁ ω, safeResidualLp (X₀ ω) (E t ω))) P := by
    rw [← heq]
    refine Integrable.mono' ((hE.integrable_quantileResidualLp hθ μ₀ ht).1.norm.mul_const ‖z‖)
      ((continuous_id.inner continuous_const).comp_aestronglyMeasurable
        (hE.memLp_four_quantileResidualLp hθ μ₀ ht).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_real_inner_le_norm _ _
  have hslice_zero : ∀ ρ : TauCeti.WassersteinSpace 2 ℝ,
      ∫ ω', @inner ℝ QuantileL2 _ (safeResidualLp ρ (E t ω')) z ∂P = 0 := by
    intro ρ
    have hae_inner : (fun ω' ↦ @inner ℝ QuantileL2 _ (safeResidualLp ρ (E t ω')) z) =ᵐ[P]
        fun ω' ↦ ∫ q, (E t ω' (((ρ : ProbabilityMeasure ℝ) : Measure ℝ).quantile q) -
          ((ρ : ProbabilityMeasure ℝ) : Measure ℝ).quantile q) * (z : ℝ → ℝ) q
          ∂unitIntervalMeasure := by
      filter_upwards [(E t).ae_monotone, hE.ae_memLp_sub ht ρ] with ω' hmono hlp
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [safeResidualLp_ae_eq ρ hmono hlp] with q hq
      rw [hq, RCLike.inner_apply, conj_trivial]
      ring
    rw [integral_congr_ae hae_inner]
    let k : Ω × ℝ → ℝ := fun p ↦
      (E t p.1 (((ρ : ProbabilityMeasure ℝ) : Measure ℝ).quantile p.2) -
        ((ρ : ProbabilityMeasure ℝ) : Measure ℝ).quantile p.2) * (z : ℝ → ℝ) p.2
    have hk_meas : AEStronglyMeasurable k (P.prod unitIntervalMeasure) := by
      have h1 : Measurable (fun p : Ω × ℝ ↦
          E t p.1 (((ρ : ProbabilityMeasure ℝ) : Measure ℝ).quantile p.2) -
            ((ρ : ProbabilityMeasure ℝ) : Measure ℝ).quantile p.2) :=
        ((E t).measurable_eval₂.comp
          (measurable_fst.prodMk
            (((ρ : ProbabilityMeasure ℝ) : Measure ℝ).measurable_quantile.comp
              measurable_snd))).sub
          (((ρ : ProbabilityMeasure ℝ) : Measure ℝ).measurable_quantile.comp measurable_snd)
      exact (h1.mul ((Lp.stronglyMeasurable z).measurable.comp measurable_snd)).aestronglyMeasurable
    have hk_int : Integrable k (P.prod unitIntervalMeasure) := by
      let g_sq : Ω × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal
        (((E t p.1 (((ρ : ProbabilityMeasure ℝ) : Measure ℝ).quantile p.2) -
          ((ρ : ProbabilityMeasure ℝ) : Measure ℝ).quantile p.2) ^ 2 + (z : ℝ → ℝ) p.2 ^ 2) / 2)
      have h_dom : ∀ p : Ω × ℝ, ‖k p‖ₑ ≤ g_sq p := by
        intro p
        rw [Real.eNorm_eq_ofReal_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [k]
        rw [abs_mul]
        nlinarith [sq_nonneg (|E t p.1 (((ρ : ProbabilityMeasure ℝ) : Measure ℝ).quantile p.2) -
          ((ρ : ProbabilityMeasure ℝ) : Measure ℝ).quantile p.2| - |(z : ℝ → ℝ) p.2|),
          sq_abs (E t p.1 (((ρ : ProbabilityMeasure ℝ) : Measure ℝ).quantile p.2) -
          ((ρ : ProbabilityMeasure ℝ) : Measure ℝ).quantile p.2),
          sq_abs ((z : ℝ → ℝ) p.2)]
      have h_k2_aemeas : AEMeasurable (fun p : Ω × ℝ ↦
          ENNReal.ofReal ((E t p.1 (((ρ : ProbabilityMeasure ℝ) : Measure ℝ).quantile p.2) -
            ((ρ : ProbabilityMeasure ℝ) : Measure ℝ).quantile p.2) ^ 2))
          (P.prod unitIntervalMeasure) :=
        (ENNReal.measurable_ofReal.comp
          ((((E t).measurable_eval₂.comp
            (measurable_fst.prodMk
              (((ρ : ProbabilityMeasure ℝ) : Measure ℝ).measurable_quantile.comp
                measurable_snd))).sub
            (((ρ : ProbabilityMeasure ℝ) : Measure ℝ).measurable_quantile.comp
              measurable_snd)).pow_const 2)).aemeasurable
      have h_z2_aemeas : AEMeasurable (fun p : Ω × ℝ ↦ ENNReal.ofReal ((z : ℝ → ℝ) p.2 ^ 2))
          (P.prod unitIntervalMeasure) :=
        (ENNReal.measurable_ofReal.comp
          (((Lp.stronglyMeasurable z).measurable.comp measurable_snd).pow_const 2)).aemeasurable
      have h_term1 : ∫⁻ p : Ω × ℝ, ENNReal.ofReal
          ((E t p.1 (((ρ : ProbabilityMeasure ℝ) : Measure ℝ).quantile p.2) -
            ((ρ : ProbabilityMeasure ℝ) : Measure ℝ).quantile p.2) ^ 2)
          ∂(P.prod unitIntervalMeasure) ≤ ENNReal.ofReal (hE.σ t ^ 2) := by
        rw [lintegral_prod_symm _ h_k2_aemeas]
        calc ∫⁻ q, ∫⁻ ω', ENNReal.ofReal
              ((E t ω' (((ρ : ProbabilityMeasure ℝ) : Measure ℝ).quantile q) -
                ((ρ : ProbabilityMeasure ℝ) : Measure ℝ).quantile q) ^ 2) ∂P
              ∂unitIntervalMeasure
            ≤ ∫⁻ _, ENNReal.ofReal (hE.σ t ^ 2) ∂unitIntervalMeasure := by
              refine lintegral_mono fun q ↦ ?_
              let x₀ := ((ρ : ProbabilityMeasure ℝ) : Measure ℝ).quantile q
              rw [← ofReal_integral_eq_lintegral_ofReal (hE.integrable_sq_sub ht x₀)
                (Eventually.of_forall fun _ ↦ sq_nonneg _), hE.sq_sub_eq t ht x₀]
          _ = ENNReal.ofReal (hE.σ t ^ 2) := by simp
      have h_term2 : ∫⁻ p : Ω × ℝ, ENNReal.ofReal ((z : ℝ → ℝ) p.2 ^ 2)
          ∂(P.prod unitIntervalMeasure) < ⊤ := by
        rw [lintegral_prod_symm _ h_z2_aemeas]
        simp only [lintegral_const, measure_univ, mul_one]
        have hz2 : Integrable (fun q ↦ (z : ℝ → ℝ) q ^ 2) unitIntervalMeasure :=
          (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable z)).1 (Lp.memLp z)
        rw [← ofReal_integral_eq_lintegral_ofReal hz2 (Eventually.of_forall fun _ ↦ sq_nonneg _)]
        exact ENNReal.ofReal_lt_top
      refine ⟨hk_meas, ?_⟩
      rw [HasFiniteIntegral]
      calc ∫⁻ p, ‖k p‖ₑ ∂(P.prod unitIntervalMeasure)
          ≤ ∫⁻ p, g_sq p ∂(P.prod unitIntervalMeasure) := lintegral_mono h_dom
        _ ≤ ∫⁻ p, (ENNReal.ofReal
              ((E t p.1 (((ρ : ProbabilityMeasure ℝ) : Measure ℝ).quantile p.2) -
                ((ρ : ProbabilityMeasure ℝ) : Measure ℝ).quantile p.2) ^ 2) +
              ENNReal.ofReal ((z : ℝ → ℝ) p.2 ^ 2)) ∂(P.prod unitIntervalMeasure) := by
            refine lintegral_mono fun p ↦ ?_
            dsimp only [g_sq]
            rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            have ha : 0 ≤ (E t p.1 (((ρ : ProbabilityMeasure ℝ) : Measure ℝ).quantile p.2) -
              ((ρ : ProbabilityMeasure ℝ) : Measure ℝ).quantile p.2) ^ 2 := sq_nonneg _
            have hb : 0 ≤ (z : ℝ → ℝ) p.2 ^ 2 := sq_nonneg _
            linarith
        _ = (∫⁻ p, ENNReal.ofReal
              ((E t p.1 (((ρ : ProbabilityMeasure ℝ) : Measure ℝ).quantile p.2) -
                ((ρ : ProbabilityMeasure ℝ) : Measure ℝ).quantile p.2) ^ 2)
              ∂(P.prod unitIntervalMeasure)) +
            (∫⁻ p, ENNReal.ofReal ((z : ℝ → ℝ) p.2 ^ 2) ∂(P.prod unitIntervalMeasure)) :=
            lintegral_add_left' h_k2_aemeas _
        _ < ⊤ := ENNReal.add_lt_top.2 ⟨lt_of_le_of_lt h_term1 ENNReal.ofReal_lt_top, h_term2⟩
    rw [integral_integral_swap hk_int]
    have h_inner_zero : ∀ q : ℝ, ∫ ω', k (ω', q) ∂P = 0 := by
      intro q
      dsimp only [k]
      rw [integral_mul_const,
        hE.mean_sub_eq_zero t ht (((ρ : ProbabilityMeasure ℝ) : Measure ℝ).quantile q), zero_mul]
    rw [integral_congr_ae (Eventually.of_forall h_inner_zero), integral_zero]
  rw [heq]
  filter_upwards [hE.condExp_history_safeResidual_slice ht hX₀ hX₁ hψ hint] with ω hω
  rw [hω]
  exact hslice_zero (X₀ ω)

/-- **Orthogonality of `F_t` to `ℱ_{t-1}`-strongly measurable `L^2` processes
(`\label{lem:residual_property}` item 2)**: for any `t ≥ 1` and any `ℱ_{t-1}`-strongly
measurable `Z ∈ L^2(P; L^2(0, 1))`, `E[⟪F_t, Z⟫ | ℱ_{t-1}] = 0` a.s. and `E[⟪F_t, Z⟫] = 0`. -/
theorem WesStandingAssumption.condExp_inner_quantileResidualLp_eq_zero {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {E : ℕ → RandomPushforwardMap P}
    (hE : WesStandingAssumption P E) {θ_star : ℝ} (hθ : θ_star ∈ Icc (0 : ℝ) 1)
    (μ₀ : TauCeti.WassersteinSpace 2 ℝ) {t : ℕ} (ht : 1 ≤ t)
    {Z : Ω → QuantileL2}
    (hZ_sm : StronglyMeasurable[wesHistorySigma E (t - 1)] Z)
    (hZ_lp : MemLp Z 2 P) :
    P[fun ω ↦ @inner ℝ QuantileL2 _
        (quantileResidualLp (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) t ω) (Z ω) |
        wesHistorySigma E (t - 1)] =ᵐ[P] 0 ∧
      ∫ ω, @inner ℝ QuantileL2 _
        (quantileResidualLp (wesPredictor E θ_star μ₀)
          (wesObservable E θ_star μ₀) t ω) (Z ω) ∂P = 0 := by
  have := hE.isProbabilityMeasure
  let F_t := quantileResidualLp (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) t
  have hF_lp := hE.memLp_four_quantileResidualLp hθ μ₀ ht
  have hint_F2 := (hE.integrable_quantileResidualLp hθ μ₀ ht).2.1
  have hint_Z2 : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq hZ_lp.aestronglyMeasurable.norm).1 hZ_lp.norm
  have hZ_sm_amb : StronglyMeasurable Z := hZ_sm.mono (wesHistorySigma_le E (t - 1))
  have h_inner_aesm :
      AEStronglyMeasurable (fun ω ↦ @inner ℝ QuantileL2 _ (F_t ω) (Z ω)) P := by
    have hpol : (fun ω ↦ @inner ℝ QuantileL2 _ (F_t ω) (Z ω)) =
        fun ω ↦ (‖F_t ω + Z ω‖ ^ 2 - ‖F_t ω - Z ω‖ ^ 2) * 4⁻¹ := by
      ext ω
      rw [norm_add_sq_real, norm_sub_sq_real]
      ring
    rw [hpol]
    exact (((continuous_norm.pow 2).comp_aestronglyMeasurable
      (hF_lp.aestronglyMeasurable.add hZ_sm_amb.aestronglyMeasurable)).sub
      ((continuous_norm.pow 2).comp_aestronglyMeasurable
        (hF_lp.aestronglyMeasurable.sub hZ_sm_amb.aestronglyMeasurable))).mul_const 4⁻¹
  have hint_FZ : Integrable (fun ω ↦ @inner ℝ QuantileL2 _ (F_t ω) (Z ω)) P := by
    refine Integrable.mono' ((hint_F2.add hint_Z2).div_const 2) h_inner_aesm
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    dsimp only [Pi.add_apply, Pi.div_apply]
    have hcs := abs_real_inner_le_norm (F_t ω) (Z ω)
    nlinarith [sq_nonneg (‖F_t ω‖ - ‖Z ω‖)]
  -- Step 1: Orthogonality holds for every bounded `ℱ_{t-1}`-strongly measurable process `W`
  have h_bdd_zero : ∀ {W : Ω → QuantileL2} {R : ℝ}, 0 ≤ R →
      StronglyMeasurable[wesHistorySigma E (t - 1)] W →
      (∀ ω, ‖W ω‖ ≤ R) →
      ∀ {S : Set Ω}, MeasurableSet[wesHistorySigma E (t - 1)] S →
      ∫ ω in S, @inner ℝ QuantileL2 _ (F_t ω) (W ω) ∂P = 0 := by
    intro W R hR hW_sm hW_bdd S hS
    have h_approx_zero : ∀ n : ℕ,
        ∫ ω in S, @inner ℝ QuantileL2 _ (F_t ω)
          (StronglyMeasurable.approxBounded hW_sm R n ω) ∂P = 0 := by
      intro n
      let s := StronglyMeasurable.approxBounded hW_sm R n
      let sRange : Finset QuantileL2 :=
        @SimpleFunc.range _ _ (wesHistorySigma E (t - 1)) s
      have h_decomp : (fun ω ↦ @inner ℝ QuantileL2 _ (F_t ω) (s ω)) =
          fun ω ↦ ∑ z ∈ sRange,
            (s ⁻¹' {z}).indicator (fun ω' ↦ @inner ℝ QuantileL2 _ (F_t ω') z) ω := by
        ext ω
        rw [Finset.sum_eq_single (s ω)]
        · simp
        · intro z _ hne
          simp [Set.indicator, Ne.symm hne]
        · intro hnot
          exact False.elim (hnot (@SimpleFunc.mem_range_self _ _
            (wesHistorySigma E (t - 1)) s ω))
      have hint_term : ∀ z ∈ sRange, IntegrableOn
          (fun ω ↦ (s ⁻¹' {z}).indicator (fun ω' ↦ @inner ℝ QuantileL2 _ (F_t ω') z) ω) S P := by
        intro z _
        have hz_set : MeasurableSet (s ⁻¹' {z}) :=
          wesHistorySigma_le E (t - 1) _ (@SimpleFunc.measurableSet_fiber _ _
            (wesHistorySigma E (t - 1)) s z)
        exact (((hE.integrable_quantileResidualLp hθ μ₀ ht).1.norm.mul_const ‖z‖).mono'
          (((continuous_id.inner continuous_const).comp_aestronglyMeasurable
            hF_lp.aestronglyMeasurable).indicator hz_set)
          (Eventually.of_forall fun ω ↦ by
            by_cases hω : ω ∈ s ⁻¹' {z}
            · simp only [Set.indicator_of_mem hω, Real.norm_eq_abs]
              exact abs_real_inner_le_norm (F_t ω) z
            · simp only [Set.indicator_of_notMem hω, norm_zero]
              positivity)).integrableOn
      rw [h_decomp, integral_finsetSum _ hint_term]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      have hz_hist : MeasurableSet[wesHistorySigma E (t - 1)] (s ⁻¹' {z}) :=
        @SimpleFunc.measurableSet_fiber _ _ (wesHistorySigma E (t - 1)) s z
      have hS_amb : MeasurableSet S := wesHistorySigma_le E (t - 1) _ hS
      have hz_amb : MeasurableSet (s ⁻¹' {z}) := wesHistorySigma_le E (t - 1) _ hz_hist
      rw [← integral_indicator hS_amb, Set.indicator_indicator, Set.inter_comm,
        integral_indicator (hz_amb.inter hS_amb),
        ← setIntegral_condExp (wesHistorySigma_le E (t - 1))
          (((hE.integrable_quantileResidualLp hθ μ₀ ht).1.norm.mul_const ‖z‖).mono'
            ((continuous_id.inner continuous_const).comp_aestronglyMeasurable
              hF_lp.aestronglyMeasurable)
            (Eventually.of_forall fun ω ↦ by
              rw [Real.norm_eq_abs]
              exact abs_real_inner_le_norm _ _))
          (hz_hist.inter hS)]
      refine setIntegral_eq_zero_of_ae_eq_zero ?_
      exact (condExp_inner_const_quantileResidualLp_eq_zero hE hθ μ₀ ht z).mono fun _ h _ ↦ h
    have hdom_bdd : IntegrableOn (fun ω ↦ ‖F_t ω‖ * R) S P :=
      ((hE.integrable_quantileResidualLp hθ μ₀ ht).1.norm.mul_const R).integrableOn
    have htend : Tendsto
        (fun n ↦ ∫ ω in S, @inner ℝ QuantileL2 _ (F_t ω)
          (StronglyMeasurable.approxBounded hW_sm R n ω) ∂P)
        atTop (nhds (∫ ω in S, @inner ℝ QuantileL2 _ (F_t ω) (W ω) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖F_t ω‖ * R) ?_ hdom_bdd ?_ ?_
      · intro n
        have hsn_amb : StronglyMeasurable
            (StronglyMeasurable.approxBounded hW_sm R n) :=
          (StronglyMeasurable.approxBounded hW_sm R n).stronglyMeasurable.mono
            (wesHistorySigma_le E (t - 1))
        have hpol : (fun ω ↦ @inner ℝ QuantileL2 _ (F_t ω)
              (StronglyMeasurable.approxBounded hW_sm R n ω)) =
            fun ω ↦ (‖F_t ω + StronglyMeasurable.approxBounded hW_sm R n ω‖ ^ 2 -
              ‖F_t ω - StronglyMeasurable.approxBounded hW_sm R n ω‖ ^ 2) * 4⁻¹ := by
          ext ω
          rw [norm_add_sq_real, norm_sub_sq_real]
          ring
        rw [hpol]
        exact ((((continuous_norm.pow 2).comp_aestronglyMeasurable
          (hF_lp.aestronglyMeasurable.add hsn_amb.aestronglyMeasurable)).sub
          ((continuous_norm.pow 2).comp_aestronglyMeasurable
            (hF_lp.aestronglyMeasurable.sub hsn_amb.aestronglyMeasurable))).mul_const
              4⁻¹).restrict
      · intro n
        refine Eventually.of_forall fun ω ↦ ?_
        rw [Real.norm_eq_abs]
        refine (abs_real_inner_le_norm _ _).trans ?_
        gcongr
        exact StronglyMeasurable.norm_approxBounded_le hW_sm hR n ω
      · refine Eventually.of_forall fun ω ↦ ?_
        exact (continuous_const.inner continuous_id).continuousAt.tendsto.comp
          (StronglyMeasurable.tendsto_approxBounded_of_norm_le hW_sm (hW_bdd ω))
    have hconst : (fun n ↦ ∫ ω in S, @inner ℝ QuantileL2 _ (F_t ω)
          (StronglyMeasurable.approxBounded hW_sm R n ω) ∂P) =
        fun _ ↦ 0 := funext h_approx_zero
    rw [hconst] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  -- Step 2: Truncate `Z` by `R : ℕ` and pass to the limit `R → ∞`
  have hset_zero : ∀ {S : Set Ω},
      MeasurableSet[wesHistorySigma E (t - 1)] S →
      ∫ ω in S, @inner ℝ QuantileL2 _ (F_t ω) (Z ω) ∂P = 0 := by
    intro S hS
    classical
    let Z_trunc : ℕ → Ω → QuantileL2 := fun R ω ↦ if ‖Z ω‖ ≤ (R : ℝ) then Z ω else 0
    have hZ_trunc_zero : ∀ R : ℕ, ∫ ω in S, @inner ℝ QuantileL2 _ (F_t ω) (Z_trunc R ω) ∂P = 0 := by
      intro R
      have hsetR : MeasurableSet[wesHistorySigma E (t - 1)] {ω | ‖Z ω‖ ≤ (R : ℝ)} :=
        measurableSet_le (continuous_norm.comp_stronglyMeasurable hZ_sm).measurable measurable_const
      refine h_bdd_zero (Nat.cast_nonneg R)
        (hZ_sm.ite hsetR stronglyMeasurable_const) (fun ω ↦ ?_) hS
      split_ifs with hle
      · exact hle
      · simp
    have hdom : IntegrableOn (fun ω ↦ (‖F_t ω‖ ^ 2 + ‖Z ω‖ ^ 2) / 2) S P :=
      ((hint_F2.add hint_Z2).div_const 2).integrableOn
    have htend : Tendsto (fun R : ℕ ↦ ∫ ω in S, @inner ℝ QuantileL2 _ (F_t ω) (Z_trunc R ω) ∂P)
        atTop (nhds (∫ ω in S, @inner ℝ QuantileL2 _ (F_t ω) (Z ω) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun ω ↦ (‖F_t ω‖ ^ 2 + ‖Z ω‖ ^ 2) / 2) ?_ hdom ?_ ?_
      · intro R
        have hZR_sm : StronglyMeasurable (Z_trunc R) :=
          (hZ_sm.ite (measurableSet_le
            (continuous_norm.comp_stronglyMeasurable hZ_sm).measurable measurable_const)
            stronglyMeasurable_const).mono (wesHistorySigma_le E (t - 1))
        have hpol : (fun ω ↦ @inner ℝ QuantileL2 _ (F_t ω) (Z_trunc R ω)) =
            fun ω ↦ (‖F_t ω + Z_trunc R ω‖ ^ 2 - ‖F_t ω - Z_trunc R ω‖ ^ 2) * 4⁻¹ := by
          ext ω
          rw [norm_add_sq_real, norm_sub_sq_real]
          ring
        rw [hpol]
        exact ((((continuous_norm.pow 2).comp_aestronglyMeasurable
          (hF_lp.aestronglyMeasurable.add hZR_sm.aestronglyMeasurable)).sub
          ((continuous_norm.pow 2).comp_aestronglyMeasurable
            (hF_lp.aestronglyMeasurable.sub hZR_sm.aestronglyMeasurable))).mul_const 4⁻¹).restrict
      · intro R
        refine Eventually.of_forall fun ω ↦ ?_
        rw [Real.norm_eq_abs]
        have hcs := abs_real_inner_le_norm (F_t ω) (Z_trunc R ω)
        have hnorm_le : ‖Z_trunc R ω‖ ≤ ‖Z ω‖ := by
          dsimp only [Z_trunc]
          split_ifs
          · exact le_rfl
          · simp
        have hmul_le : ‖F_t ω‖ * ‖Z_trunc R ω‖ ≤ ‖F_t ω‖ * ‖Z ω‖ := by
          gcongr
        nlinarith [sq_nonneg (‖F_t ω‖ - ‖Z ω‖)]
      · refine Eventually.of_forall fun ω ↦ ?_
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨R₀, hR₀⟩ := exists_nat_ge ‖Z ω‖
        filter_upwards [eventually_ge_atTop R₀] with R hR
        dsimp only [Z_trunc]
        rw [ite_eq_left (hR₀.trans (Nat.cast_le.2 hR))]
    have hconst : (fun R : ℕ ↦ ∫ ω in S, @inner ℝ QuantileL2 _ (F_t ω) (Z_trunc R ω) ∂P) =
        fun _ ↦ 0 := funext hZ_trunc_zero
    rw [hconst] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  have hcond : P[fun ω ↦ @inner ℝ QuantileL2 _ (F_t ω) (Z ω) |
      wesHistorySigma E (t - 1)] =ᵐ[P] 0 := by
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq (wesHistorySigma_le E (t - 1)) hint_FZ
      (fun _ _ _ ↦ integrableOn_zero) (fun S hS _ ↦ ?_) aestronglyMeasurable_const
    simp [hset_zero hS]
  refine ⟨hcond, ?_⟩
  rw [← integral_condExp (wesHistorySigma_le E (t - 1)), integral_congr_ae hcond]
  simp

/-- **Conditional and unconditional second and fourth moments of `F_t`
(`\label{lem:residual_property}` items 3 and 4)**: for every `t ≥ 1`,
`E[‖F_t‖^2 | ℱ_{t-1}] = σ_t^2`, `E[‖F_t‖^2] = σ_t^2`,
`E[‖F_t‖^4 | ℱ_{t-1}] ≤ κ_t ≤ κBound`, and `E[‖F_t‖^4] ≤ κ_t ≤ κBound`. -/
theorem WesStandingAssumption.condExp_norm_sq_and_fourth_quantileResidualLp {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {E : ℕ → RandomPushforwardMap P}
    (hE : WesStandingAssumption P E) {θ_star : ℝ} (hθ : θ_star ∈ Icc (0 : ℝ) 1)
    (μ₀ : TauCeti.WassersteinSpace 2 ℝ) {t : ℕ} (ht : 1 ≤ t) :
    (P[fun ω ↦ ‖quantileResidualLp (wesPredictor E θ_star μ₀)
        (wesObservable E θ_star μ₀) t ω‖ ^ 2 |
        wesHistorySigma E (t - 1)] =ᵐ[P] fun _ ↦ hE.σ t ^ 2) ∧
      (∫ ω, ‖quantileResidualLp (wesPredictor E θ_star μ₀)
        (wesObservable E θ_star μ₀) t ω‖ ^ 2 ∂P = hE.σ t ^ 2) ∧
      (∀ᵐ ω ∂P, P[fun ω' ↦ ‖quantileResidualLp (wesPredictor E θ_star μ₀)
        (wesObservable E θ_star μ₀) t ω'‖ ^ 4 |
        wesHistorySigma E (t - 1)] ω ≤ hE.κ t) ∧
      (∫ ω, ‖quantileResidualLp (wesPredictor E θ_star μ₀)
        (wesObservable E θ_star μ₀) t ω‖ ^ 4 ∂P ≤ hE.κ t) := by
  have := hE.isProbabilityMeasure
  let X₀ : Ω → TauCeti.WassersteinSpace 2 ℝ := wesPredictor E θ_star μ₀ (t - 1)
  let X₁ : Ω → ℝ := fun _ ↦ 0
  let ψ₂ : ℝ × QuantileL2 → ℝ := fun p ↦ ‖p.2‖ ^ 2
  let ψ₄ : ℝ × QuantileL2 → ℝ := fun p ↦ ‖p.2‖ ^ 4
  have hX₀ : Measurable[wesHistorySigma E (t - 1)] X₀ :=
    measurable_wesPredictor_history E hθ μ₀ (t - 1)
  have hX₁ : Measurable[wesHistorySigma E (t - 1)] X₁ := measurable_const
  have hψ₂ : Continuous ψ₂ := (continuous_norm.pow 2).comp continuous_snd
  have hψ₄ : Continuous ψ₄ := (continuous_norm.pow 4).comp continuous_snd
  have heq₂ : (fun ω ↦ ‖quantileResidualLp (wesPredictor E θ_star μ₀)
      (wesObservable E θ_star μ₀) t ω‖ ^ 2) =
      fun ω ↦ ψ₂ (X₁ ω, safeResidualLp (X₀ ω) (E t ω)) := by
    ext ω
    exact congrArg (fun u : QuantileL2 ↦ ‖u‖ ^ 2)
      (quantileResidualLp_wesProcess_eq_safeResidualLp E θ_star μ₀ ht ω)
  have heq₄ : (fun ω ↦ ‖quantileResidualLp (wesPredictor E θ_star μ₀)
      (wesObservable E θ_star μ₀) t ω‖ ^ 4) =
      fun ω ↦ ψ₄ (X₁ ω, safeResidualLp (X₀ ω) (E t ω)) := by
    ext ω
    exact congrArg (fun u : QuantileL2 ↦ ‖u‖ ^ 4)
      (quantileResidualLp_wesProcess_eq_safeResidualLp E θ_star μ₀ ht ω)
  have hint₂ : Integrable (fun ω ↦ ψ₂ (X₁ ω, safeResidualLp (X₀ ω) (E t ω))) P := by
    rw [← heq₂]
    exact (hE.integrable_quantileResidualLp hθ μ₀ ht).2.1
  have hint₄ : Integrable (fun ω ↦ ψ₄ (X₁ ω, safeResidualLp (X₀ ω) (E t ω))) P := by
    rw [← heq₄]
    exact (hE.integrable_quantileResidualLp hθ μ₀ ht).2.2
  have hslice₂ : ∀ ρ : TauCeti.WassersteinSpace 2 ℝ,
      ∫ ω', ‖safeResidualLp ρ (E t ω')‖ ^ 2 ∂P = hE.σ t ^ 2 := by
    intro ρ
    have hae : (fun ω' ↦ ‖safeResidualLp ρ (E t ω')‖ ^ 2) =ᵐ[P]
        fun ω' ↦ ∫ x, (E t ω' x - x) ^ 2 ∂((ρ : ProbabilityMeasure ℝ) : Measure ℝ) := by
      filter_upwards [(E t).ae_monotone, hE.ae_memLp_sub ht ρ] with ω' hmono hlp
      exact norm_sq_safeResidualLp_eq_integral ρ hmono hlp
    rw [integral_congr_ae hae, integral_integral_swap (integrable_kernel_sq_slice hE ht ρ)]
    simp [hE.sq_sub_eq t ht]
  have hslice₄ : ∀ ρ : TauCeti.WassersteinSpace 2 ℝ,
      ∫ ω', ‖safeResidualLp ρ (E t ω')‖ ^ 4 ∂P ≤ hE.κ t := by
    intro ρ
    have hae_le : (fun ω' ↦ ‖safeResidualLp ρ (E t ω')‖ ^ 4) ≤ᵐ[P]
        fun ω' ↦ ∫ x, (E t ω' x - x) ^ 4 ∂((ρ : ProbabilityMeasure ℝ) : Measure ℝ) := by
      filter_upwards [(E t).ae_monotone, hE.ae_memLp_sub ht ρ,
        (integrable_kernel_fourth_slice hE ht ρ).prod_right_ae] with ω' hmono hlp h4
      exact norm_pow_four_safeResidualLp_le_integral ρ hmono hlp h4
    have hint_rhs : Integrable (fun ω' ↦
        ∫ x, (E t ω' x - x) ^ 4 ∂((ρ : ProbabilityMeasure ℝ) : Measure ℝ)) P :=
      (integrable_kernel_fourth_slice hE ht ρ).integral_prod_left
    have hint_lhs : Integrable (fun ω' ↦ ‖safeResidualLp ρ (E t ω')‖ ^ 4) P := by
      have hsm4 : StronglyMeasurable (fun ω' ↦ ‖safeResidualLp ρ (E t ω')‖ ^ 4) :=
        (continuous_norm.pow 4).comp_stronglyMeasurable
          (stronglyMeasurable_safeResidualLp (E t) measurable_const)
      refine Integrable.mono' hint_rhs hsm4.aestronglyMeasurable (hae_le.mono fun ω' hle ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
      exact hle
    calc ∫ ω', ‖safeResidualLp ρ (E t ω')‖ ^ 4 ∂P
        ≤ ∫ ω', ∫ x, (E t ω' x - x) ^ 4 ∂((ρ : ProbabilityMeasure ℝ) : Measure ℝ) ∂P :=
          integral_mono_ae hint_lhs hint_rhs hae_le
      _ = ∫ x, ∫ ω', (E t ω' x - x) ^ 4 ∂P ∂((ρ : ProbabilityMeasure ℝ) : Measure ℝ) :=
          integral_integral_swap (integrable_kernel_fourth_slice hE ht ρ)
      _ ≤ ∫ _, hE.κ t ∂((ρ : ProbabilityMeasure ℝ) : Measure ℝ) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun x ↦
            integral_nonneg fun _ ↦ by positivity) (integrable_const _)
            (Eventually.of_forall fun x ↦ hE.pow_four_le t ht x)
      _ = hE.κ t := by simp
  have hcond₂ : P[fun ω ↦ ‖quantileResidualLp (wesPredictor E θ_star μ₀)
      (wesObservable E θ_star μ₀) t ω‖ ^ 2 | wesHistorySigma E (t - 1)] =ᵐ[P]
      fun _ ↦ hE.σ t ^ 2 := by
    rw [heq₂]
    filter_upwards [hE.condExp_history_safeResidual_slice ht hX₀ hX₁ hψ₂ hint₂] with ω hω
    rw [hω]
    exact hslice₂ (X₀ ω)
  have hint₂_eq : ∫ ω, ‖quantileResidualLp (wesPredictor E θ_star μ₀)
      (wesObservable E θ_star μ₀) t ω‖ ^ 2 ∂P = hE.σ t ^ 2 := by
    rw [← integral_condExp (wesHistorySigma_le E (t - 1)), integral_congr_ae hcond₂]
    simp
  have hcond₄ : ∀ᵐ ω ∂P, P[fun ω' ↦ ‖quantileResidualLp (wesPredictor E θ_star μ₀)
      (wesObservable E θ_star μ₀) t ω'‖ ^ 4 | wesHistorySigma E (t - 1)] ω ≤ hE.κ t := by
    rw [heq₄]
    filter_upwards [hE.condExp_history_safeResidual_slice ht hX₀ hX₁ hψ₄ hint₄] with ω hω
    rw [hω]
    exact hslice₄ (X₀ ω)
  have hint₄_le : ∫ ω, ‖quantileResidualLp (wesPredictor E θ_star μ₀)
      (wesObservable E θ_star μ₀) t ω‖ ^ 4 ∂P ≤ hE.κ t := by
    rw [← integral_condExp (wesHistorySigma_le E (t - 1))]
    calc ∫ ω, P[fun ω' ↦ ‖quantileResidualLp (wesPredictor E θ_star μ₀)
          (wesObservable E θ_star μ₀) t ω'‖ ^ 4 | wesHistorySigma E (t - 1)] ω ∂P
        ≤ ∫ _, hE.κ t ∂P := integral_mono_ae integrable_condExp (integrable_const _) hcond₄
      _ = hE.κ t := by simp
  exact ⟨hcond₂, hint₂_eq, hcond₄, hint₄_le⟩

end Papers.arxiv_2606_05560
