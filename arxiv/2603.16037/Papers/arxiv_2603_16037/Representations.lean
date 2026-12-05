module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stathis Chadjiconstantinidis, Apostolos
   Bozikas, "On the cumulative residual interval entropy of doubly truncated random variables",
   arXiv:2603.16037, https://arxiv.org/abs/2603.16037. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2603_16037.GeneralizedHazard
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.Pareto.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Cdf
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Moments.Covariance

/-!
# Representations of Cumulative Residual Interval Entropy (Sections 3.1–3.2)

Formalization of Sections 3.1–3.2 (eqs (16)–(22), eq (30), Examples 1–2, Theorems 1–2, and
Corollary 1) of Chadjiconstantinidis and Bozikas (`arXiv:2603.16037`):

- `crie_eq_dtMrl_mul_log_sub`: eq (16) logarithmic expansion of $H(X; \tau_1, \tau_2)$.
- `powerMeasure`, `survivalFun_powerMeasure`, `survivalFun_betaMeasure_one`, `lomaxMeasure`,
  `survivalFun_lomaxMeasure`: Example 1 parametric survival models (Power, Beta, Exponential,
  Lomax / Pareto II).
- `crie_eq_integral_dtMrl`: Theorem 1, eq (17), $H(X; \tau_1, \tau_2) =
  \mathbb{E}[m_{X,1}(X, \tau_2) \mid \tau_1 \le X \le \tau_2]$.
- `truncIntervalMeasure_uniformMeasure`, `dtMrl_uniformMeasure`, `crie_uniformMeasure`,
  `antitoneOn_crie_uniformMeasure_left`, `monotoneOn_crie_uniformMeasure_right`: Example 2
  closed-form uniform formulas $m_{X,1}(\tau_1, \tau_2) = (\tau_2 - \tau_1) / 2$ and
  $H(X; \tau_1, \tau_2) = (\tau_2 - \tau_1) / 4$.
- `hasLaw_trunc_survival_ratio_uniform`, `map_neg_log_uniformMeasure`,
  `hasLaw_neg_log_trunc_survival_ratio_exp`, `integral_log_survivalFun_sub_truncIntervalMeasure`,
  `variance_neg_log_survivalFun_sub_truncIntervalMeasure`, `crie_eq_covariance`,
  `dcre_eq_covariance`: probability integral transform, eqs (19)–(22), eq (30), Theorem 2
  (eq (18)), and Corollary 1.

## Source correspondence

- Sections 3.1–3.2 (`arXiv:2603.16037`, eqs (16)–(22), Examples 1–2, Theorems 1–2, Corollary 1).

## Formalization notes

None in this module (Theorem 4 and Definition 4 typos are recorded in `Transformations.lean` and
`README.md` `## Formalization Notes`).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2603_16037

/-! ### Logarithmic expansion (eq (16)) and Example 1 models -/

section Eq16AndExample1

/-- Eq (16): $H(X; \tau_1, \tau_2) = m_{X,1}(\tau_1, \tau_2)\ln[\overline{F}_X(\tau_1) -
\overline{F}_X(\tau_2)] - \int_{\tau_1}^{\tau_2}
\frac{\overline{F}_X(x)-\overline{F}_X(\tau_2)}{\overline{F}_X(\tau_1)-\overline{F}_X(\tau_2)}
\ln[\overline{F}_X(x)-\overline{F}_X(\tau_2)]\,dx$. -/
theorem crie_eq_dtMrl_mul_log_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {τ₁ τ₂ : ℝ} (h : (τ₁, τ₂) ∈ intervalDomain μ) :
    crie μ τ₁ τ₂ =
      dtMrl μ τ₁ τ₂ * Real.log (survivalFun μ τ₁ - survivalFun μ τ₂) -
        ∫ x in Set.Ioc τ₁ τ₂,
          ((survivalFun μ x - survivalFun μ τ₂) /
            (survivalFun μ τ₁ - survivalFun μ τ₂)) *
            Real.log (survivalFun μ x - survivalFun μ τ₂) := by
  set D := survivalFun μ τ₁ - survivalFun μ τ₂
  have hD : 0 < D := survivalFun_sub_pos_of_mem_intervalDomain h
  let g₁ : ℝ → ℝ := fun x ↦ ((survivalFun μ x - survivalFun μ τ₂) / D) * Real.log D
  let g₂ : ℝ → ℝ := fun x ↦
    ((survivalFun μ x - survivalFun μ τ₂) / D) * Real.log (survivalFun μ x - survivalFun μ τ₂)
  have hint_ratio : IntegrableOn (fun x ↦ (survivalFun μ x - survivalFun μ τ₂) / D)
      (Set.Ioc τ₁ τ₂) :=
    ((integrableOn_survivalFun_Ioc μ τ₁ τ₂).sub
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))).div_const D
  have hg₁_int : IntegrableOn g₁ (Set.Ioc τ₁ τ₂) := hint_ratio.mul_const (Real.log D)
  have hg₂_eq : ∀ x ∈ Set.Ioc τ₁ τ₂,
      g₂ x = -Real.negMulLog (survivalFun μ x - survivalFun μ τ₂) / D := fun x _ ↦ by
    dsimp only [g₂]
    rw [Real.negMulLog_def]
    ring
  have hg₂_int : IntegrableOn g₂ (Set.Ioc τ₁ τ₂) := by
    have hmeas : Measurable fun x ↦
        -Real.negMulLog (survivalFun μ x - survivalFun μ τ₂) / D :=
      (Real.continuous_negMulLog.measurable.comp
        ((measurable_survivalFun μ).sub_const _)).neg.div_const D
    have hneg_int : IntegrableOn (fun x ↦
        -Real.negMulLog (survivalFun μ x - survivalFun μ τ₂) / D) (Set.Ioc τ₁ τ₂) := by
      refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 / D))).mono'
        hmeas.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_)
      have hu0 : 0 ≤ survivalFun μ x - survivalFun μ τ₂ :=
        sub_nonneg.mpr (antitone_survivalFun μ hx.2)
      have hu1 : survivalFun μ x - survivalFun μ τ₂ ≤ 1 := by
        linarith [survivalFun_le_one μ x, survivalFun_nonneg μ τ₂]
      rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hD,
        abs_of_nonneg (Real.negMulLog_nonneg hu0 hu1)]
      exact div_le_div_of_nonneg_right
        ((Real.negMulLog_le_one_sub_self hu0).trans (by linarith)) hD.le
    exact hneg_int.congr_fun (fun x hx ↦ (hg₂_eq x hx).symm) measurableSet_Ioc
  have hpt : ∀ x ∈ Set.Ioc τ₁ τ₂,
      Real.negMulLog ((survivalFun μ x - survivalFun μ τ₂) / D) = g₁ x - g₂ x := by
    intro x hx
    dsimp only [g₁, g₂]
    set u := survivalFun μ x - survivalFun μ τ₂
    have hu0 : 0 ≤ u := sub_nonneg.mpr (antitone_survivalFun μ hx.2)
    rcases hu0.eq_or_lt with hu_eq | hu_pos
    · simp [← hu_eq]
    · rw [Real.negMulLog_def]
      dsimp only
      rw [Real.log_div hu_pos.ne' hD.ne']
      ring
  rw [crie_def, setIntegral_congr_fun measurableSet_Ioc hpt,
    integral_sub hg₁_int hg₂_int]
  congr 1
  dsimp only [g₁]
  rw [integral_mul_const, ← dtMrl_eq_integral_ratio h]

/-- Survival function of `betaMeasure c 1` on `[0, 1]` from Example 1:
$\overline{F}_X(x) = 1 - x^c$. -/
theorem survivalFun_betaMeasure_one {c x : ℝ} (hc : 0 < c) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    survivalFun (betaMeasure c 1) x = 1 - x ^ c := by
  rw [survivalFun_def, TauCeti.Probability.cdf_betaMeasure_one_right hc ⟨hx0, hx1⟩]

/-- Power distribution `PD(a, b)` on `(0, b)` with survival function $\overline{F}(x) = 1 - (x/b)^a$
from Example 1. -/
noncomputable def powerMeasure (a b : ℝ) : Measure ℝ :=
  (betaMeasure a 1).map (fun x ↦ b * x)

/-- Definitional expansion of `powerMeasure`. -/
theorem powerMeasure_def (a b : ℝ) :
    powerMeasure a b = (betaMeasure a 1).map (fun x ↦ b * x) := by rfl

/-- Survival function of `powerMeasure a b` on `[0, b]` from Example 1:
$\overline{F}_X(x) = 1 - (x/b)^a$. -/
theorem survivalFun_powerMeasure {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx0 : 0 ≤ x) (hxb : x ≤ b) :
    survivalFun (powerMeasure a b) x = 1 - (x / b) ^ a := by
  have : IsProbabilityMeasure (betaMeasure a 1) :=
    ProbabilityTheory.isProbabilityMeasureBeta ha zero_lt_one
  have : IsProbabilityMeasure (powerMeasure a b) := by
    rw [powerMeasure]
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  rw [survivalFun_eq_measureReal_Ioi, powerMeasure, measureReal_def,
    Measure.map_apply (measurable_const_mul b) measurableSet_Ioi]
  have hpre : (fun t ↦ b * t) ⁻¹' Set.Ioi x = Set.Ioi (x / b) := by
    ext t; simp [div_lt_iff₀' hb]
  rw [hpre, ← measureReal_def, ← survivalFun_eq_measureReal_Ioi,
    survivalFun_betaMeasure_one ha (div_nonneg hx0 hb.le) ((div_le_one hb).mpr hxb)]

/-- Lomax (Pareto type II) distribution with shape `α > 0` and scale `λ > 0`, having survival
function $\overline{F}(x) = [\lambda / (\lambda + x)]^\alpha$ for $x \ge 0$ (Example 1). -/
noncomputable def lomaxMeasure (lam α : ℝ) : Measure ℝ :=
  (paretoMeasure lam α).map (fun x ↦ x - lam)

/-- Definitional expansion of `lomaxMeasure`. -/
theorem lomaxMeasure_def (lam α : ℝ) :
    lomaxMeasure lam α = (paretoMeasure lam α).map (fun x ↦ x - lam) := by rfl

/-- Survival function of `lomaxMeasure lam α` on `[0, ∞)` from Example 1:
$\overline{F}_X(x) = [\lambda / (\lambda + x)]^\alpha$. -/
theorem survivalFun_lomaxMeasure {lam α x : ℝ} (hlam : 0 < lam) (hα : 0 < α) (hx : 0 ≤ x) :
    survivalFun (lomaxMeasure lam α) x = (lam / (lam + x)) ^ α := by
  have : IsProbabilityMeasure (paretoMeasure lam α) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure hlam hα
  have : IsProbabilityMeasure (lomaxMeasure lam α) := by
    rw [lomaxMeasure]
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  rw [survivalFun_eq_measureReal_Ioi, lomaxMeasure, measureReal_def,
    Measure.map_apply (measurable_id'.sub_const lam) measurableSet_Ioi]
  have hpre : (fun t ↦ t - lam) ⁻¹' Set.Ioi x = Set.Ioi (x + lam) := by
    ext t; simp
  rw [hpre, ← measureReal_def, ← survivalFun_eq_measureReal_Ioi, survivalFun_def,
    TauCeti.Probability.cdf_paretoMeasure_eq hlam hα (x + lam),
    ite_eq_right (not_lt.mpr (by linarith))]
  ring_nf

end Eq16AndExample1

/-! ### Conditional MRL expectation representation (Theorem 1) and Example 2 -/

section Theorem1AndExample2

/-- Theorem 1, eq (17): for an absolutely continuous random variable $X$ and any
$(\tau_1, \tau_2) \in D_X$,
$$H(X; \tau_1, \tau_2) = \mathbb{E}[m_{X,1}(X, \tau_2) \mid \tau_1 \le X \le \tau_2].$$ -/
theorem crie_eq_integral_dtMrl {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hfnn : 0 ≤ᵐ[volume] f)
    {τ₁ τ₂ : ℝ} (h : (τ₁, τ₂) ∈ intervalDomain μ) :
    crie μ τ₁ τ₂ = ∫ t, dtMrl μ t τ₂ ∂(truncIntervalMeasure μ τ₁ τ₂) := by
  have hlt : τ₁ < τ₂ := lt_of_mem_intervalDomain h
  set D := survivalFun μ τ₁ - survivalFun μ τ₂
  have hD : 0 < D := survivalFun_sub_pos_of_mem_intervalDomain h
  have hif : Integrable f volume := TauCeti.Probability.integrable_of_eq_withDensity hμ hfm hfnn
  let K : ℝ → ℝ → ℝ := fun t x ↦
    if t < x then genFailureRate μ f t τ₂ * (survivalFun μ x - survivalFun μ τ₂) else 0
  let ν := volume.restrict (Set.Ioc τ₁ τ₂)
  have : IsFiniteMeasure ν := inferInstance
  have hK_aemeas : AEStronglyMeasurable (uncurry K) (ν.prod ν) := by
    have hlt_m : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
      measurableSet_lt measurable_fst measurable_snd
    have hf1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ f p.1) (ν.prod ν) :=
      hif.integrableOn.aestronglyMeasurable.comp_fst
    have hden1 : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ survivalFun μ p.1 - survivalFun μ τ₂) (ν.prod ν) :=
      (((measurable_survivalFun μ).comp measurable_fst).sub_const _).aestronglyMeasurable
    have hnum2 : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ survivalFun μ p.2 - survivalFun μ τ₂) (ν.prod ν) :=
      (((measurable_survivalFun μ).comp measurable_snd).sub_const _).aestronglyMeasurable
    have hmul : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ genFailureRate μ f p.1 τ₂ * (survivalFun μ p.2 - survivalFun μ τ₂))
        (ν.prod ν) := by
      simp_rw [genFailureRate_def]
      exact (hf1.div₀ hden1).mul hnum2
    exact hmul.indicator hlt_m |>.congr (ae_of_all _ fun p ↦ by
      simp [uncurry, K, Set.indicator_apply])
  have hf_prod_int : Integrable (fun p : ℝ × ℝ ↦ f p.1) (ν.prod ν) :=
    hif.integrableOn.comp_fst (μ := ν) (ν := ν)
  have hK_int : Integrable (uncurry K) (ν.prod ν) := by
    refine hf_prod_int.mono' hK_aemeas ?_
    have hm_set : ∀ᵐ p : ℝ × ℝ ∂(ν.prod ν),
        (0 ≤ f p.1) ∧ p.1 ∈ Set.Ioc τ₁ τ₂ ∧ p.2 ∈ Set.Ioc τ₁ τ₂ := by
      have hae1 : ∀ᵐ x ∂ν, 0 ≤ f x ∧ x ∈ Set.Ioc τ₁ τ₂ := by
        filter_upwards [ae_restrict_of_ae hfnn, ae_restrict_mem measurableSet_Ioc] with x hx1 hx2
        exact ⟨hx1, hx2⟩
      have hae2 : ∀ᵐ y ∂ν, y ∈ Set.Ioc τ₁ τ₂ := ae_restrict_mem measurableSet_Ioc
      have h1 : ∀ᵐ p : ℝ × ℝ ∂(ν.prod ν), 0 ≤ f p.1 ∧ p.1 ∈ Set.Ioc τ₁ τ₂ :=
        Measure.quasiMeasurePreserving_fst.ae hae1
      have h2 : ∀ᵐ p : ℝ × ℝ ∂(ν.prod ν), p.2 ∈ Set.Ioc τ₁ τ₂ :=
        Measure.quasiMeasurePreserving_snd.ae hae2
      filter_upwards [h1, h2] with p hp1 hp2
      exact ⟨hp1.1, hp1.2, hp2⟩
    filter_upwards [hm_set] with p ⟨hfp, hp1, hp2⟩
    dsimp only [uncurry, K]
    split_ifs with htx
    · have hS2 : 0 ≤ survivalFun μ p.2 - survivalFun μ τ₂ :=
        sub_nonneg.mpr (antitone_survivalFun μ hp2.2)
      have hS1 : 0 ≤ survivalFun μ p.1 - survivalFun μ τ₂ :=
        sub_nonneg.mpr (antitone_survivalFun μ hp1.2)
      rw [genFailureRate_def, Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg hfp,
        abs_of_nonneg hS1, abs_of_nonneg hS2]
      rcases hS1.eq_or_lt with h0 | hpos
      · rw [← h0, div_zero, zero_mul]; exact hfp
      · have hle : survivalFun μ p.2 - survivalFun μ τ₂ ≤ survivalFun μ p.1 - survivalFun μ τ₂ :=
          sub_le_sub_right (antitone_survivalFun μ htx.le) _
        calc f p.1 / (survivalFun μ p.1 - survivalFun μ τ₂) *
              (survivalFun μ p.2 - survivalFun μ τ₂)
            = f p.1 * ((survivalFun μ p.2 - survivalFun μ τ₂) /
              (survivalFun μ p.1 - survivalFun μ τ₂)) := by ring
          _ ≤ f p.1 * 1 := mul_le_mul_of_nonneg_left ((div_le_one hpos).mpr hle) hfp
          _ = f p.1 := mul_one _
    · simp [hfp]
  have hswap := MeasureTheory.integral_integral_swap hK_int
  have hlhs : ∫ t in Set.Ioc τ₁ τ₂, ∫ x in Set.Ioc τ₁ τ₂, K t x =
      ∫ t in Set.Ioc τ₁ τ₂, dtMrl μ t τ₂ * f t := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have hsplit : Set.Ioc τ₁ τ₂ = Set.Ioc τ₁ t ∪ Set.Ioc t τ₂ :=
      (Set.Ioc_union_Ioc_eq_Ioc ht.1.le ht.2).symm
    have hdisj : Disjoint (Set.Ioc τ₁ t) (Set.Ioc t τ₂) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1.2
    have hint_t : IntegrableOn (K t) (Set.Ioc τ₁ τ₂) := by
      have hdom : IntegrableOn (fun _ : ℝ ↦ |f t|) (Set.Ioc τ₁ τ₂) :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      have hmeas_t : AEStronglyMeasurable (K t) (volume.restrict (Set.Ioc τ₁ τ₂)) := by
        have hm : AEStronglyMeasurable (Set.indicator (Set.Ioi t) fun x ↦
            genFailureRate μ f t τ₂ * (survivalFun μ x - survivalFun μ τ₂))
            (volume.restrict (Set.Ioc τ₁ τ₂)) :=
          (aestronglyMeasurable_const.mul
            (((measurable_survivalFun μ).sub_const _).aestronglyMeasurable)).indicator
            (measurableSet_Ioi (a := t))
        exact hm.congr (ae_of_all _ fun x ↦ by
          dsimp only [K]
          by_cases hx : t < x
          · rw [Set.indicator_of_mem hx, ite_eq_left hx]
          · rw [Set.indicator_of_notMem hx, ite_eq_right hx])
      refine hdom.mono' hmeas_t (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_)
      dsimp only [K]
      split_ifs with htx
      · have hS2 : 0 ≤ survivalFun μ x - survivalFun μ τ₂ :=
          sub_nonneg.mpr (antitone_survivalFun μ hx.2)
        have hS1 : 0 ≤ survivalFun μ t - survivalFun μ τ₂ :=
          sub_nonneg.mpr (antitone_survivalFun μ ht.2)
        rw [genFailureRate_def, Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg hS1,
          abs_of_nonneg hS2]
        rcases hS1.eq_or_lt with h0 | hpos
        · simp [← h0]
        · have hle : survivalFun μ x - survivalFun μ τ₂ ≤ survivalFun μ t - survivalFun μ τ₂ :=
            sub_le_sub_right (antitone_survivalFun μ htx.le) _
          calc |f t| / (survivalFun μ t - survivalFun μ τ₂) *
                (survivalFun μ x - survivalFun μ τ₂)
              = |f t| * ((survivalFun μ x - survivalFun μ τ₂) /
                (survivalFun μ t - survivalFun μ τ₂)) := by ring
            _ ≤ |f t| * 1 := mul_le_mul_of_nonneg_left ((div_le_one hpos).mpr hle) (abs_nonneg _)
            _ = |f t| := mul_one _
      · simp [abs_nonneg]
    have hzero1 : ∫ x in Set.Ioc τ₁ t, K t x = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ite_eq_right (not_lt.mpr hx.2)
    have hcongr2 : ∫ x in Set.Ioc t τ₂, K t x =
        ∫ x in Set.Ioc t τ₂, genFailureRate μ f t τ₂ * (survivalFun μ x - survivalFun μ τ₂) :=
      setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ite_eq_left hx.1
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioc
        (hint_t.mono_set (Set.Ioc_subset_Ioc_right ht.2))
        (hint_t.mono_set (Set.Ioc_subset_Ioc_left ht.1.le)),
      hzero1, zero_add, hcongr2, integral_const_mul]
    have hS1 : 0 ≤ survivalFun μ t - survivalFun μ τ₂ :=
      sub_nonneg.mpr (antitone_survivalFun μ ht.2)
    rcases hS1.eq_or_lt with h0 | hpos
    · have h0' : survivalFun μ t = survivalFun μ τ₂ := by linarith
      rw [genFailureRate_def, ← h0, div_zero, zero_mul, dtMrl_def, residualIntervalMeasure_def,
        truncIntervalMeasure_def]
      have hμ_null : μ (Set.Ioc t τ₂) = 0 := by
        rw [← measureReal_eq_zero_iff (measure_ne_top μ _),
          Measure.measureReal_Ioc_eq_cdf_sub μ ht.2]
        rw [survivalFun_def, survivalFun_def] at h0'
        linarith
      have hres_zero : μ.restrict (Set.Ioc t τ₂) = 0 := Measure.restrict_eq_zero.mpr hμ_null
      rw [ProbabilityTheory.cond, hres_zero, smul_zero, Measure.map_zero, integral_zero_measure,
        zero_mul]
    · have hdom_t : (t, τ₂) ∈ intervalDomain μ := mem_intervalDomain_iff.mpr
        (by rw [survivalFun_def, survivalFun_def] at hpos; linarith)
      rw [dtMrl_eq_integral_ratio hdom_t, integral_div, genFailureRate_def]
      ring
  have hrhs : ∫ x in Set.Ioc τ₁ τ₂, ∫ t in Set.Ioc τ₁ τ₂, K t x =
      D * crie μ τ₁ τ₂ := by
    rw [crie_def, ← integral_const_mul]
    have h1 : ∫ x in Set.Ioc τ₁ τ₂, (∫ t in Set.Ioc τ₁ τ₂, K t x) =
        ∫ x in Set.Ioo τ₁ τ₂, (∫ t in Set.Ioc τ₁ τ₂, K t x) :=
      (setIntegral_congr_set Ioo_ae_eq_Ioc).symm
    have h2 : ∫ x in Set.Ioc τ₁ τ₂, D * Real.negMulLog ((survivalFun μ x - survivalFun μ τ₂) / D) =
        ∫ x in Set.Ioo τ₁ τ₂, D * Real.negMulLog ((survivalFun μ x - survivalFun μ τ₂) / D) :=
      (setIntegral_congr_set Ioo_ae_eq_Ioc).symm
    rw [h1, h2]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hsplit : Set.Ioc τ₁ τ₂ = Set.Ioc τ₁ x ∪ Set.Ioc x τ₂ :=
      (Set.Ioc_union_Ioc_eq_Ioc hx.1.le hx.2.le).symm
    have hdisj : Disjoint (Set.Ioc τ₁ x) (Set.Ioc x τ₂) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1.2
    have hS_x : 0 ≤ survivalFun μ x - survivalFun μ τ₂ :=
      sub_nonneg.mpr (antitone_survivalFun μ hx.2.le)
    rcases hS_x.eq_or_lt with h0 | hpos
    · have h0_on : ∀ t ∈ Set.Ioc τ₁ τ₂, K t x = 0 := fun t _ ↦ by
        dsimp only [K]; split_ifs <;> simp [← h0]
      rw [setIntegral_eq_zero_of_forall_eq_zero h0_on, ← h0, zero_div, Real.negMulLog_zero,
        mul_zero]
    · have hx_dom : (x, τ₂) ∈ intervalDomain μ := mem_intervalDomain_iff.mpr
        (by rw [survivalFun_def, survivalFun_def] at hpos; linarith)
      obtain ⟨hint_g, hexp⟩ := genFailureRate_inversion_ratio hμ hfm hfnn hx.1.le hx_dom
      have hint_x : IntegrableOn (fun t ↦ K t x) (Set.Ioc τ₁ τ₂) := by
        have h1_int : IntegrableOn (fun t ↦ genFailureRate μ f t τ₂ *
            (survivalFun μ x - survivalFun μ τ₂)) (Set.Ioc τ₁ x) :=
          hint_g.1.mul_const _
        have h1 : IntegrableOn (fun t ↦ K t x) (Set.Ioc τ₁ x) :=
          ((h1_int.mono_set Set.Ioo_subset_Ioc_self).congr_fun
            (fun t ht ↦ by dsimp only [K]; exact (ite_eq_left ht.2).symm)
            measurableSet_Ioo).congr_set_ae Ioo_ae_eq_Ioc.symm
        have h2 : IntegrableOn (fun t ↦ K t x) (Set.Ioc x τ₂) :=
          (integrableOn_zero (μ := volume) (s := Set.Ioc x τ₂)).congr_fun
            (fun t ht ↦ by dsimp only [K]; exact (ite_eq_right (not_lt.mpr ht.1.le)).symm)
            measurableSet_Ioc
        rw [hsplit]
        exact h1.union h2
      have hzero2 : ∫ t in Set.Ioc x τ₂, K t x = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
          dsimp only [K]; exact ite_eq_right (not_lt.mpr ht.1.le)
      have hcongr1 : ∫ t in Set.Ioc τ₁ x, K t x =
          (∫ t in τ₁..x, genFailureRate μ f t τ₂) * (survivalFun μ x - survivalFun μ τ₂) := by
        rw [intervalIntegral.integral_of_le hx.1.le, ← integral_mul_const,
          ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
        exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
          dsimp only [K]; exact ite_eq_left ht.2
      rw [hsplit, setIntegral_union hdisj measurableSet_Ioc
          (hint_x.mono_set (Set.Ioc_subset_Ioc_right hx.2.le))
          (hint_x.mono_set (Set.Ioc_subset_Ioc_left hx.1.le)),
        hzero2, add_zero, hcongr1]
      have hlog : ∫ t in τ₁..x, genFailureRate μ f t τ₂ =
          -Real.log ((survivalFun μ x - survivalFun μ τ₂) / D) := by
        rw [hexp, Real.log_exp, neg_neg]
      rw [hlog, Real.negMulLog_def]
      field_simp [hD.ne']
  rw [integral_truncIntervalMeasure_eq_density hμ hfm hfnn h, ← hlhs, hswap, hrhs,
    mul_div_cancel_left₀ _ hD.ne']

private lemma mem_intervalDomain_uniformMeasure {a b τ₁ τ₂ : ℝ} (ha : a ≤ τ₁) (hτ : τ₁ < τ₂)
    (hb : τ₂ ≤ b) : (τ₁, τ₂) ∈ intervalDomain (uniformMeasure a b) := by
  have hab : a < b := ha.trans_lt (hτ.trans_le hb)
  rw [mem_intervalDomain_iff, TauCeti.Probability.cdf_uniformMeasure hab τ₁,
    TauCeti.Probability.cdf_uniformMeasure hab τ₂]
  have h1 : ¬b ≤ τ₁ := not_le.mpr (hτ.trans_le hb)
  have h2 : ¬τ₂ ≤ a := not_le.mpr (ha.trans_lt hτ)
  rw [ite_eq_right h1, ite_eq_right h2]
  split_ifs with h1a h2b
  · exact one_pos
  · exact div_pos (by linarith) (sub_pos.mpr hab)
  · exact (div_lt_one (sub_pos.mpr hab)).mpr (by linarith)
  · exact div_lt_div_of_pos_right (by linarith) (sub_pos.mpr hab)

/-- Conditioning `uniformMeasure a b` on `(τ₁, τ₂]` for `a ≤ τ₁ < τ₂ ≤ b` yields
`uniformMeasure τ₁ τ₂`. -/
theorem truncIntervalMeasure_uniformMeasure {a b τ₁ τ₂ : ℝ}
    (ha : a ≤ τ₁) (hτ : τ₁ < τ₂) (hb : τ₂ ≤ b) :
    truncIntervalMeasure (uniformMeasure a b) τ₁ τ₂ = uniformMeasure τ₁ τ₂ := by
  have hab : a < b := ha.trans_lt (hτ.trans_le hb)
  have hdom := mem_intervalDomain_uniformMeasure ha hτ hb
  have : IsProbabilityMeasure (uniformMeasure a b) :=
    isProbabilityMeasure_uniformMeasure hab
  have : IsProbabilityMeasure (uniformMeasure τ₁ τ₂) :=
    isProbabilityMeasure_uniformMeasure hτ
  have : IsProbabilityMeasure (truncIntervalMeasure (uniformMeasure a b) τ₁ τ₂) :=
    isProbabilityMeasure_truncIntervalMeasure hdom
  rw [← survivalFun_eq_iff]
  intro x
  rw [survivalFun_truncIntervalMeasure hdom x, survivalFun_def (uniformMeasure τ₁ τ₂),
    TauCeti.Probability.cdf_uniformMeasure hτ x,
    survivalFun_def, survivalFun_def, survivalFun_def,
    TauCeti.Probability.cdf_uniformMeasure hab x,
    TauCeti.Probability.cdf_uniformMeasure hab τ₁,
    TauCeti.Probability.cdf_uniformMeasure hab τ₂]
  by_cases hx1 : x ≤ τ₁
  · simp [hx1]
  · simp only [hx1, ↓reduceIte]
    by_cases hx2 : τ₂ ≤ x
    · simp [hx2]
    · simp only [hx2, ↓reduceIte]
      have hxa : ¬x ≤ a := not_le.mpr (ha.trans_lt (not_le.mp hx1))
      have hxb : ¬b ≤ x := not_le.mpr ((not_le.mp hx2).trans_le hb)
      have hτ₁b : ¬b ≤ τ₁ := not_le.mpr (hτ.trans_le hb)
      simp only [hxa, hxb, hτ₁b, ↓reduceIte]
      by_cases hτ₁a : τ₁ ≤ a <;> by_cases hτ₂a : τ₂ ≤ a <;> by_cases hτ₂b : b ≤ τ₂ <;>
        simp only [hτ₁a, hτ₂a, hτ₂b, ↓reduceIte] <;> try linarith
      · have h1 : τ₁ = a := le_antisymm hτ₁a ha
        have h2 : τ₂ = b := le_antisymm hb hτ₂b
        subst h1; subst h2
        field_simp [(sub_pos.mpr hτ).ne']; ring
      · have h1 : τ₁ = a := le_antisymm hτ₁a ha
        subst h1
        field_simp [(sub_pos.mpr hab).ne', (sub_pos.mpr hτ).ne']; ring
      · have h2 : τ₂ = b := le_antisymm hb hτ₂b
        subst h2
        field_simp [(sub_pos.mpr hab).ne', (sub_pos.mpr hτ).ne']; ring
      · field_simp [(sub_pos.mpr hab).ne', (sub_pos.mpr hτ).ne']; ring

/-- Example 2 (first formula): for $X \sim \mathrm{Unif}(a, b)$ and $a \le \tau_1 < \tau_2 \le b$,
$m_{X,1}(\tau_1, \tau_2) = (\tau_2 - \tau_1) / 2$. -/
theorem dtMrl_uniformMeasure {a b τ₁ τ₂ : ℝ} (ha : a ≤ τ₁) (hτ : τ₁ < τ₂) (hb : τ₂ ≤ b) :
    dtMrl (uniformMeasure a b) τ₁ τ₂ = (τ₂ - τ₁) / 2 := by
  have hab : a < b := ha.trans_lt (hτ.trans_le hb)
  have hdom := mem_intervalDomain_uniformMeasure ha hτ hb
  have : IsProbabilityMeasure (uniformMeasure a b) :=
    isProbabilityMeasure_uniformMeasure hab
  have : IsProbabilityMeasure (uniformMeasure τ₁ τ₂) :=
    isProbabilityMeasure_uniformMeasure hτ
  have hmean : dtMean (uniformMeasure a b) τ₁ τ₂ = (τ₁ + τ₂) / 2 := by
    rw [dtMean_def, truncIntervalMeasure_uniformMeasure ha hτ hb]
    exact TauCeti.Probability.integral_id_uniformMeasure hτ
  linarith [dtMean_eq_add_dtMrl hdom]

/-- Example 2 (second formula): for $X \sim \mathrm{Unif}(a, b)$ and $a \le \tau_1 < \tau_2 \le b$,
$H(X; \tau_1, \tau_2) = (\tau_2 - \tau_1) / 4$. -/
theorem crie_uniformMeasure {a b τ₁ τ₂ : ℝ} (ha : a ≤ τ₁) (hτ : τ₁ < τ₂) (hb : τ₂ ≤ b) :
    crie (uniformMeasure a b) τ₁ τ₂ = (τ₂ - τ₁) / 4 := by
  have hab : a < b := ha.trans_lt (hτ.trans_le hb)
  have : IsProbabilityMeasure (uniformMeasure a b) :=
    isProbabilityMeasure_uniformMeasure hab
  have : IsProbabilityMeasure (uniformMeasure τ₁ τ₂) :=
    isProbabilityMeasure_uniformMeasure hτ
  have hwd : uniformMeasure a b =
      volume.withDensity fun x ↦ ENNReal.ofReal (TauCeti.Probability.uniformPDFReal a b x) := by
    rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
    refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
    exact TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal x
  have hmeas : AEMeasurable (TauCeti.Probability.uniformPDFReal a b) :=
    TauCeti.Probability.measurable_uniformPDFReal.aemeasurable
  have hnn : 0 ≤ᵐ[volume] TauCeti.Probability.uniformPDFReal a b :=
    ae_of_all _ fun x ↦ by
      by_cases hx : x ∈ Set.Ioc a b
      · rw [TauCeti.Probability.uniformPDFReal_of_mem hx]
        exact inv_nonneg.mpr (sub_nonneg.mpr hab.le)
      · rw [TauCeti.Probability.uniformPDFReal_of_notMem hx]
        exact (le_rfl : (0 : ℝ) ≤ 0)
  have hdom := mem_intervalDomain_uniformMeasure ha hτ hb
  rw [crie_eq_integral_dtMrl hwd hmeas hnn hdom, truncIntervalMeasure_uniformMeasure ha hτ hb]
  have hcongr : ∫ t, dtMrl (uniformMeasure a b) t τ₂ ∂(uniformMeasure τ₁ τ₂) =
      ∫ t, (τ₂ - t) / 2 ∂(uniformMeasure τ₁ τ₂) := by
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := τ₁) (b := τ₂)] with t ht
    rcases ht.2.eq_or_lt with hteq | htlt
    · rw [hteq]
      have hc : dtMrl (uniformMeasure a b) τ₂ τ₂ = 0 := by
        rw [dtMrl_def, residualIntervalMeasure_def, truncIntervalMeasure_def]
        simp [ProbabilityTheory.cond]
      rw [hc]; ring
    · exact dtMrl_uniformMeasure (ha.trans ht.1.le) htlt hb
  rw [hcongr]
  have hid : (fun t : ℝ ↦ (τ₂ - t) / 2) = fun t ↦ τ₂ / 2 - (1 / 2) * id t := by
    ext t; simp [sub_eq_add_neg]; ring
  have hint_id : Integrable (id : ℝ → ℝ) (uniformMeasure τ₁ τ₂) :=
    TauCeti.Probability.integrable_uniformMeasure continuous_id.integrableOn_Ioc
  rw [hid, integral_sub (integrable_const _) (hint_id.const_mul (1 / 2)),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    show (∫ t, id t ∂uniformMeasure τ₁ τ₂) = ∫ t, t ∂uniformMeasure τ₁ τ₂ by rfl,
    TauCeti.Probability.integral_id_uniformMeasure hτ]
  ring

/-- Example 2 monotonicity in $\tau_1$: for fixed $\tau_2 \in (a, b]$, $\tau_1 \mapsto
H(\mathrm{Unif}(a, b); \tau_1, \tau_2)$ is antitone on $[a, \tau_2)$. -/
theorem antitoneOn_crie_uniformMeasure_left {a b τ₂ : ℝ} (hb : τ₂ ≤ b) :
    AntitoneOn (fun τ₁ ↦ crie (uniformMeasure a b) τ₁ τ₂) (Set.Ico a τ₂) := by
  intro x₁ hx₁ x₂ hx₂ hle
  dsimp only
  rw [crie_uniformMeasure hx₁.1 hx₁.2 hb, crie_uniformMeasure hx₂.1 hx₂.2 hb]
  linarith

/-- Example 2 monotonicity in $\tau_2$: for fixed $\tau_1 \in [a, b)$, $\tau_2 \mapsto
H(\mathrm{Unif}(a, b); \tau_1, \tau_2)$ is monotone on $(\tau_1, b]$. -/
theorem monotoneOn_crie_uniformMeasure_right {a b τ₁ : ℝ} (ha : a ≤ τ₁) :
    MonotoneOn (fun τ₂ ↦ crie (uniformMeasure a b) τ₁ τ₂) (Set.Ioc τ₁ b) := by
  intro y₁ hy₁ y₂ hy₂ hle
  dsimp only
  rw [crie_uniformMeasure ha hy₁.1 hy₁.2, crie_uniformMeasure ha hy₂.1 hy₂.2]
  linarith

end Theorem1AndExample2

/-! ### Probability integral transform, covariance representation (Theorem 2), and Corollary 1 -/

section Theorem2AndCorollary1

private lemma measureReal_truncIntervalMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {τ₁ τ₂ : ℝ} (h : (τ₁, τ₂) ∈ intervalDomain μ) (s : Set ℝ) :
    (truncIntervalMeasure μ τ₁ τ₂).real s =
      μ.real (Set.Ioc τ₁ τ₂ ∩ s) / (survivalFun μ τ₁ - survivalFun μ τ₂) := by
  have hden : μ.real (Set.Ioc τ₁ τ₂) = survivalFun μ τ₁ - survivalFun μ τ₂ := by
    rw [Measure.measureReal_Ioc_eq_cdf_sub μ (lt_of_mem_intervalDomain h).le,
      survivalFun_def, survivalFun_def]
    ring
  rw [truncIntervalMeasure_def, measureReal_def, ProbabilityTheory.cond_apply measurableSet_Ioc,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, hden,
    inv_mul_eq_div]

private lemma survivalFun_hit_Ioo {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {a target : ℝ} (ha : target < survivalFun μ a)
    (hlim : ∃ M ≥ a, survivalFun μ M ≤ target) :
    ∃ x₀ > a, survivalFun μ x₀ = target ∧
      (∀ x, a < x → x < x₀ → target < survivalFun μ x) ∧
      (∀ x, x₀ ≤ x → survivalFun μ x ≤ target) := by
  obtain ⟨M, hMa, hMt⟩ := hlim
  let S : Set ℝ := {x ∈ Set.Icc a M | survivalFun μ x ≤ target}
  have hS_ne : S.Nonempty := ⟨M, ⟨hMa, le_rfl⟩, hMt⟩
  have hS_bdd : BddBelow S := ⟨a, fun _ hx ↦ hx.1.1⟩
  have hS_closed : IsClosed S := isClosed_Icc.inter
    (isClosed_le (continuous_survivalFun_of_noAtoms μ) continuous_const)
  set x₀ := sInf S
  have hx₀_mem : x₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hx₀_eq : survivalFun μ x₀ = target := by
    refine le_antisymm hx₀_mem.2 ?_
    by_contra hlt_t
    have hlt_t' : survivalFun μ x₀ < target := not_le.mp hlt_t
    have hx₀_ne : x₀ ≠ a := fun heq ↦ by rw [heq] at hlt_t'; linarith
    have ha_lt : a < x₀ := lt_of_le_of_ne hx₀_mem.1.1 hx₀_ne.symm
    obtain ⟨δ, _, hball⟩ := Metric.continuousAt_iff.mp
      (continuous_survivalFun_of_noAtoms μ).continuousAt (target - survivalFun μ x₀)
      (sub_pos.mpr hlt_t')
    set x₁ := max a (x₀ - δ / 2)
    have hx₁_lt : x₁ < x₀ := max_lt ha_lt (by linarith)
    have hdist : dist x₁ x₀ < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx₁_lt)]
      linarith [le_max_right a (x₀ - δ / 2)]
    have hval := hball hdist
    rw [Real.dist_eq] at hval
    exact (csInf_le hS_bdd
      ⟨⟨le_max_left _ _, hx₁_lt.le.trans hx₀_mem.1.2⟩, by linarith [(abs_lt.mp hval).2]⟩).not_gt
      hx₁_lt
  refine ⟨x₀, lt_of_le_of_ne hx₀_mem.1.1 (fun heq ↦ by rw [← heq] at hx₀_eq; linarith), hx₀_eq,
    fun x hax hxx₀ ↦ ?_, fun x hx ↦ hx₀_eq ▸ antitone_survivalFun μ hx⟩
  by_contra hle
  exact (csInf_le hS_bdd ⟨⟨hax.le, hxx₀.le.trans hx₀_mem.1.2⟩, not_lt.mp hle⟩).not_gt hxx₀

private lemma eq_of_rightContinuous_eq_ne {f g : ℝ → ℝ}
    (hf : ∀ x, ContinuousWithinAt f (Set.Ici x) x)
    (hg : ∀ x, ContinuousWithinAt g (Set.Ici x) x)
    (heq : ∀ x ≠ 0, f x = g x) (x : ℝ) : f x = g x := by
  by_cases hx : x = 0
  · subst hx
    have h1 : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
      (hf 0).tendsto.mono_left (nhdsWithin_mono 0 fun _ h ↦ (mem_Ioi.mp h).le)
    have h2 : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g 0)) :=
      (hg 0).tendsto.mono_left (nhdsWithin_mono 0 fun _ h ↦ (mem_Ioi.mp h).le)
    exact tendsto_nhds_unique h1
      (h2.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦
        (heq y (mem_Ioi.mp hy).ne').symm))
  · exact heq x hx

/-- Probability integral transform for doubly truncated continuous distributions:
under `truncIntervalMeasure μ τ₁ τ₂`, the truncated survival ratio
$U(X) = (\overline{F}_X(X) - \overline{F}_X(\tau_2)) / (\overline{F}_X(\tau_1) -
\overline{F}_X(\tau_2))$ has the standard uniform distribution on `(0, 1)`. -/
theorem hasLaw_trunc_survival_ratio_uniform {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {τ₁ τ₂ : ℝ} (h : (τ₁, τ₂) ∈ intervalDomain μ) :
    HasLaw (fun x ↦ (survivalFun μ x - survivalFun μ τ₂) /
        (survivalFun μ τ₁ - survivalFun μ τ₂))
      (uniformMeasure 0 1) (truncIntervalMeasure μ τ₁ τ₂) := by
  have hlt : τ₁ < τ₂ := lt_of_mem_intervalDomain h
  set D := survivalFun μ τ₁ - survivalFun μ τ₂
  have hD : 0 < D := survivalFun_sub_pos_of_mem_intervalDomain h
  let U : ℝ → ℝ := fun x ↦ (survivalFun μ x - survivalFun μ τ₂) / D
  have hU_cont : Continuous U :=
    ((continuous_survivalFun_of_noAtoms μ).sub continuous_const).div_const D
  let μ' := truncIntervalMeasure μ τ₁ τ₂
  have : IsProbabilityMeasure μ' := isProbabilityMeasure_truncIntervalMeasure h
  have : IsProbabilityMeasure (uniformMeasure 0 1) :=
    isProbabilityMeasure_uniformMeasure zero_lt_one
  have : IsProbabilityMeasure (μ'.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU_cont.aemeasurable).mpr inferInstance
  refine ⟨hU_cont.aemeasurable, (survivalFun_eq_iff (μ'.map U) (uniformMeasure 0 1)).mp ?_⟩
  refine eq_of_rightContinuous_eq_ne (rightContinuous_survivalFun _)
    (rightContinuous_survivalFun _) fun u hu0 ↦ ?_
  rw [survivalFun_eq_measureReal_Ioi, measureReal_def,
    Measure.map_apply hU_cont.measurable measurableSet_Ioi, ← measureReal_def,
    measureReal_truncIntervalMeasure h, survivalFun_def (uniformMeasure 0 1),
    TauCeti.Probability.cdf_uniformMeasure zero_lt_one u]
  rcases lt_trichotomy u 0 with hu_neg | rfl | hu_pos
  · have hinter : Set.Ioc τ₁ τ₂ ∩ U ⁻¹' Set.Ioi u = Set.Ioc τ₁ τ₂ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_preimage, Set.mem_Ioi,
        and_iff_left_iff_imp]
      intro hx
      linarith [div_nonneg (sub_nonneg.mpr (antitone_survivalFun μ hx.2)) hD.le]
    have hden : μ.real (Set.Ioc τ₁ τ₂) = D := by
      dsimp only [D]
      rw [Measure.measureReal_Ioc_eq_cdf_sub μ hlt.le, survivalFun_def μ τ₂, survivalFun_def μ τ₁]
      ring
    rw [hinter, hden, div_self hD.ne', ite_eq_left hu_neg.le, sub_zero]
  · exact absurd rfl hu0
  · by_cases hu1 : 1 ≤ u
    · have hinter : Set.Ioc τ₁ τ₂ ∩ U ⁻¹' Set.Ioi u = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_preimage, Set.mem_Ioi,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hx hgt
        have hle1 : U x ≤ 1 := (div_le_one hD).mpr
          (sub_le_sub_right (antitone_survivalFun μ hx.1.le) _)
        linarith
      rw [hinter, measureReal_empty, zero_div, ite_eq_right (not_le.mpr hu_pos),
        ite_eq_left hu1, sub_self]
    · have hu_lt1 : u < 1 := not_le.mp hu1
      set target := survivalFun μ τ₂ + u * D
      have htarget_gt : survivalFun μ τ₂ < target := by linarith [mul_pos hu_pos hD]
      have htarget_lt : target < survivalFun μ τ₁ := by
        have : u * D < 1 * D := mul_lt_mul_of_pos_right hu_lt1 hD
        linarith
      obtain ⟨x₀, hx₀_gt, hx₀_eq, hgt_left, hle_right⟩ :=
        survivalFun_hit_Ioo htarget_lt ⟨τ₂, hlt.le, htarget_gt.le⟩
      have hx₀_le : x₀ ≤ τ₂ := by
        by_contra hlt_x₀
        have : survivalFun μ τ₂ ≤ target := htarget_gt.le
        have := (antitone_survivalFun μ (not_le.mp hlt_x₀).le)
        exact absurd hx₀_eq (ne_of_lt (this.trans_lt htarget_gt))
      have hinter : Set.Ioc τ₁ τ₂ ∩ U ⁻¹' Set.Ioi u = Set.Ioo τ₁ x₀ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_preimage, Set.mem_Ioi,
          Set.mem_Ioo]
        constructor
        · rintro ⟨hx, hUx⟩
          refine ⟨hx.1, ?_⟩
          by_contra hge
          have hle : survivalFun μ x ≤ target := hle_right x (not_lt.mp hge)
          have : U x ≤ u := by
            dsimp only [U]
            rw [div_le_iff₀ hD]
            linarith [show target = survivalFun μ τ₂ + u * D by rfl]
          linarith
        · rintro ⟨hx1, hx2⟩
          refine ⟨⟨hx1, hx2.le.trans hx₀_le⟩, ?_⟩
          dsimp only [U]
          rw [lt_div_iff₀ hD]
          linarith [hgt_left x hx1 hx2, show target = survivalFun μ τ₂ + u * D by rfl]
      have hμ_oo : μ.real (Set.Ioo τ₁ x₀) = (1 - u) * D := by
        have hIoc : Set.Ioo τ₁ x₀ ∪ {x₀} = Set.Ioc τ₁ x₀ := Set.Ioo_union_right hx₀_gt
        have hmeas_oo : μ (Set.Ioo τ₁ x₀) = μ (Set.Ioc τ₁ x₀) := by
          have hdisj : Disjoint (Set.Ioo τ₁ x₀) {x₀} :=
            Set.disjoint_singleton_right.mpr (fun hm ↦ lt_irrefl _ hm.2)
          rw [← hIoc, measure_union hdisj (measurableSet_singleton x₀), measure_singleton, add_zero]
        rw [measureReal_def, hmeas_oo, ← measureReal_def,
          Measure.measureReal_Ioc_eq_cdf_sub μ hx₀_gt.le]
        have hx₀_cdf : 1 - cdf μ x₀ = target := by simpa only [survivalFun_def] using hx₀_eq
        have hD_cdf : D = (1 - cdf μ τ₁) - (1 - cdf μ τ₂) := by simp only [D, survivalFun_def]
        have htarget_cdf : target = (1 - cdf μ τ₂) + u * D := by
          simp only [target, survivalFun_def]
        linarith
      rw [hinter, hμ_oo, mul_div_cancel_right₀ _ hD.ne', ite_eq_right (not_le.mpr hu_pos),
        ite_eq_right hu1, sub_zero]
      ring

private lemma nullSingletonClass_uniform01 : NullSingletonClass (uniformMeasure 0 1) := by
  rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
  exact ⟨fun x ↦ by
    rw [withDensity_apply _ (measurableSet_singleton x)]
    exact setLIntegral_measure_zero _ _ (measure_singleton x)⟩

/-- Pushing `uniformMeasure 0 1` forward by `fun u ↦ -Real.log u` yields `expMeasure 1`. -/
theorem map_neg_log_uniformMeasure :
    (uniformMeasure 0 1).map (fun u ↦ -Real.log u) = expMeasure 1 := by
  have : IsProbabilityMeasure (uniformMeasure 0 1) :=
    isProbabilityMeasure_uniformMeasure zero_lt_one
  have : IsProbabilityMeasure (expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have hmeas : Measurable (fun u : ℝ ↦ -Real.log u) := Real.measurable_log.neg
  have : IsProbabilityMeasure ((uniformMeasure 0 1).map (fun u ↦ -Real.log u)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  have : NullSingletonClass (uniformMeasure 0 1) := nullSingletonClass_uniform01
  rw [← survivalFun_eq_iff]
  intro t
  rw [survivalFun_eq_measureReal_Ioi, measureReal_def,
    Measure.map_apply hmeas measurableSet_Ioi, ← measureReal_def]
  have hden : (uniformMeasure 0 1).real (Set.Ioc 0 1) = 1 := by
    rw [Measure.measureReal_Ioc_eq_cdf_sub _ zero_le_one,
      TauCeti.Probability.cdf_uniformMeasure zero_lt_one 1,
      TauCeti.Probability.cdf_uniformMeasure zero_lt_one 0]
    simp
  have hcond : ∀ s : Set ℝ, (uniformMeasure 0 1).real s =
      (uniformMeasure 0 1).real (Set.Ioc 0 1 ∩ s) := fun s ↦ by
    have hcompl : (uniformMeasure 0 1) (Set.Ioc 0 1)ᶜ = 0 := by
      rw [← measureReal_eq_zero_iff (measure_ne_top _ _),
        probReal_compl_eq_one_sub measurableSet_Ioc, hden, sub_self]
    have hres : (uniformMeasure 0 1).restrict (Set.Ioc 0 1) = uniformMeasure 0 1 :=
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (by
        have heq : {a : ℝ | a ∉ Set.Ioc (0 : ℝ) 1} = (Set.Ioc (0 : ℝ) 1)ᶜ := rfl
        simpa only [heq] using hcompl))
    rw [measureReal_def, measureReal_def]
    conv_lhs => rw [← hres, Measure.restrict_apply' measurableSet_Ioc, Set.inter_comm]
  rw [hcond]
  by_cases ht : t < 0
  · have hinter : Set.Ioc 0 1 ∩ (fun u ↦ -Real.log u) ⁻¹' Set.Ioi t = Set.Ioc 0 1 := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_preimage, Set.mem_Ioi,
        and_iff_left_iff_imp]
      intro hu
      have hlog : Real.log u ≤ 0 := Real.log_nonpos hu.1.le hu.2
      linarith
    rw [hinter, hden, survivalFun_expMeasure_of_neg zero_lt_one ht]
  · have ht0 : 0 ≤ t := not_lt.mp ht
    have hinter : Set.Ioc 0 1 ∩ (fun u ↦ -Real.log u) ⁻¹' Set.Ioi t =
        Set.Ioo 0 (Real.exp (-t)) := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_preimage, Set.mem_Ioi,
        Set.mem_Ioo]
      constructor
      · rintro ⟨hu, hlt_log⟩
        refine ⟨hu.1, (Real.log_lt_iff_lt_exp hu.1).mp (by linarith)⟩
      · rintro ⟨hu0, hlt_exp⟩
        have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        refine ⟨⟨hu0, hlt_exp.le.trans hexp_le⟩, ?_⟩
        have := (Real.log_lt_iff_lt_exp hu0).mpr hlt_exp
        linarith
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hIoo : (uniformMeasure 0 1).real (Set.Ioo 0 (Real.exp (-t))) = Real.exp (-t) := by
      have hunion : Set.Ioo 0 (Real.exp (-t)) ∪ {Real.exp (-t)} = Set.Ioc 0 (Real.exp (-t)) :=
        Set.Ioo_union_right hexp_pos
      have heq : (uniformMeasure 0 1) (Set.Ioo 0 (Real.exp (-t))) =
          (uniformMeasure 0 1) (Set.Ioc 0 (Real.exp (-t))) := by
        have hdisj : Disjoint (Set.Ioo 0 (Real.exp (-t))) {Real.exp (-t)} :=
          Set.disjoint_singleton_right.mpr (fun hm ↦ lt_irrefl _ hm.2)
        rw [← hunion, measure_union hdisj (measurableSet_singleton _), measure_singleton, add_zero]
      rw [measureReal_def, heq, ← measureReal_def,
        Measure.measureReal_Ioc_eq_cdf_sub _ hexp_pos.le,
        TauCeti.Probability.cdf_uniformMeasure zero_lt_one (Real.exp (-t)),
        TauCeti.Probability.cdf_uniformMeasure zero_lt_one 0,
        ite_eq_right (not_le.mpr hexp_pos), ite_eq_left le_rfl, sub_zero]
      split_ifs with h1
      · linarith
      · ring
    rw [hinter, hIoo, survivalFun_expMeasure_of_nonneg zero_lt_one ht0, neg_one_mul]

/-- Pushing `truncIntervalMeasure μ τ₁ τ₂` forward by `-log U` gives `expMeasure 1`. -/
theorem hasLaw_neg_log_trunc_survival_ratio_exp {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {τ₁ τ₂ : ℝ} (h : (τ₁, τ₂) ∈ intervalDomain μ) :
    HasLaw (fun x ↦ -Real.log ((survivalFun μ x - survivalFun μ τ₂) /
        (survivalFun μ τ₁ - survivalFun μ τ₂)))
      (expMeasure 1) (truncIntervalMeasure μ τ₁ τ₂) := by
  have hunif := hasLaw_trunc_survival_ratio_uniform h
  have hmeas : Measurable (fun u : ℝ ↦ -Real.log u) := Real.measurable_log.neg
  have hU_meas : Measurable (fun x ↦ (survivalFun μ x - survivalFun μ τ₂) /
      (survivalFun μ τ₁ - survivalFun μ τ₂)) :=
    (((continuous_survivalFun_of_noAtoms μ).sub continuous_const).div_const _).measurable
  refine ⟨(hmeas.comp hU_meas).aemeasurable, ?_⟩
  have hcomp : (truncIntervalMeasure μ τ₁ τ₂).map
      ((fun u ↦ -Real.log u) ∘
        fun x ↦ (survivalFun μ x - survivalFun μ τ₂) /
          (survivalFun μ τ₁ - survivalFun μ τ₂)) =
      ((truncIntervalMeasure μ τ₁ τ₂).map
        (fun x ↦ (survivalFun μ x - survivalFun μ τ₂) /
          (survivalFun μ τ₁ - survivalFun μ τ₂))).map (fun u ↦ -Real.log u) :=
    (Measure.map_map hmeas hU_meas).symm
  rw [show (fun x ↦ -Real.log ((survivalFun μ x - survivalFun μ τ₂) /
      (survivalFun μ τ₁ - survivalFun μ τ₂))) =
      (fun u ↦ -Real.log u) ∘
        fun x ↦ (survivalFun μ x - survivalFun μ τ₂) /
          (survivalFun μ τ₁ - survivalFun μ τ₂) by rfl,
    hcomp, hunif.map_eq, map_neg_log_uniformMeasure]

private lemma uniformMeasure01_nonpos_zero :
    (uniformMeasure 0 1) {u : ℝ | ¬(0 < u)} = 0 := by
  have hm : (uniformMeasure 0 1) {u : ℝ | ¬(0 < u)} ≤ (uniformMeasure 0 1) (Set.Iic 0) :=
    measure_mono fun u hu ↦ not_lt.mp hu
  have hle0 : (uniformMeasure 0 1) (Set.Iic 0) = 0 := by
    rw [← measureReal_eq_zero_iff (measure_ne_top _ _), ← cdf_eq_real,
      TauCeti.Probability.cdf_uniformMeasure zero_lt_one 0, ite_eq_left le_rfl]
  exact le_antisymm (hm.trans hle0.le) bot_le

private lemma integral_uniform01_neg_log_lt {u₀ : ℝ} (hu0 : 0 ≤ u₀) (hu1 : u₀ ≤ 1) :
    ∫ u, (if u < u₀ then -Real.log u else 0) ∂(uniformMeasure 0 1) =
      u₀ + Real.negMulLog u₀ := by
  rw [TauCeti.Probability.integral_uniformMeasure zero_le_one, sub_zero, inv_one, one_smul,
    intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  have hcongr : ∫ u in Set.Ioo 0 1, (if u < u₀ then -Real.log u else 0) =
      ∫ u in Set.Ioo 0 u₀, -Real.log u := by
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
    congr 1; ext u
    by_cases hu : u ∈ Set.Ioo 0 1
    · by_cases hut : u < u₀
      · have hm : u ∈ Set.Ioo 0 u₀ := ⟨hu.1, hut⟩
        rw [Set.indicator_of_mem hu, Set.indicator_of_mem hm, ite_eq_left hut]
      · have hnm : u ∉ Set.Ioo 0 u₀ := fun hm ↦ hut hm.2
        rw [Set.indicator_of_mem hu, Set.indicator_of_notMem hnm, ite_eq_right hut]
    · have hnm : u ∉ Set.Ioo 0 u₀ := fun hm ↦ hu ⟨hm.1, hm.2.trans_le hu1⟩
      rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hnm]
  rw [hcongr, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hu0,
    intervalIntegral.integral_neg]
  rcases hu0.eq_or_lt with h0 | hpos
  · simp [← h0]
  · have ha : Tendsto (fun u : ℝ ↦ u * Real.log u - u) (𝓝[>] 0) (𝓝 ((0 : ℝ) * Real.log 0 - 0)) := by
      have h00 : Tendsto (fun u : ℝ ↦ u * Real.log u) (𝓝[>] 0) (𝓝 0) := by
        have hsub : (𝓝[>] (0 : ℝ)) ≤ 𝓝 (0 : ℝ) := nhdsWithin_le_nhds
        exact (Real.continuous_mul_log.continuousAt.tendsto.mono_left hsub).trans (by simp)
      simpa using h00.sub (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds)
    have hb : Tendsto (fun u : ℝ ↦ u * Real.log u - u) (𝓝[<] u₀) (𝓝 (u₀ * Real.log u₀ - u₀)) :=
      (Real.continuous_mul_log.continuousAt.sub continuousAt_id).tendsto.mono_left
        nhdsWithin_le_nhds
    have hderiv_u : ∀ u ∈ Set.Ioo 0 u₀,
        HasDerivAt (fun x ↦ x * Real.log x - x) (Real.log u) u := fun u hu ↦
      ((Real.hasDerivAt_mul_log hu.1.ne').sub (hasDerivAt_id u)).congr_deriv (by ring)
    have hint_log : IntervalIntegrable (fun u ↦ Real.log u) volume 0 u₀ :=
      intervalIntegral.intervalIntegrable_log'.mono_fun (by fun_prop)
        (ae_of_all _ fun _ ↦ le_rfl)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hpos hderiv_u hint_log ha hb]
    simp only [zero_mul, sub_zero, Real.negMulLog_def]
    ring

private lemma ae_survivalFun_gt_under_truncIntervalMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {τ₁ τ₂ : ℝ} (h : (τ₁, τ₂) ∈ intervalDomain μ) :
    ∀ᵐ x ∂(truncIntervalMeasure μ τ₁ τ₂),
      x ∈ Set.Ioc τ₁ τ₂ ∧ survivalFun μ τ₂ < survivalFun μ x := by
  have hunif := hasLaw_trunc_survival_ratio_uniform h
  set D := survivalFun μ τ₁ - survivalFun μ τ₂
  have hD : 0 < D := survivalFun_sub_pos_of_mem_intervalDomain h
  let U : ℝ → ℝ := fun x ↦ (survivalFun μ x - survivalFun μ τ₂) / D
  have hU_meas : Measurable U :=
    (((continuous_survivalFun_of_noAtoms μ).sub continuous_const).div_const D).measurable
  have hcompl : {a : ℝ | a ∉ Set.Ioc τ₁ τ₂} = (Set.Ioc τ₁ τ₂)ᶜ := rfl
  have hae_Ioc : ∀ᵐ x ∂(truncIntervalMeasure μ τ₁ τ₂), x ∈ Set.Ioc τ₁ τ₂ := by
    rw [ae_iff, hcompl, truncIntervalMeasure_def, ProbabilityTheory.cond_apply measurableSet_Ioc,
      Set.inter_compl_self, measure_empty, mul_zero]
  have hae_pos : ∀ᵐ x ∂(truncIntervalMeasure μ τ₁ τ₂), 0 < U x := by
    rw [ae_iff]
    have hpre : {a : ℝ | ¬(0 < U a)} = U ⁻¹' {u : ℝ | ¬(0 < u)} := rfl
    have hm_set : MeasurableSet ({u : ℝ | ¬(0 < u)}) :=
      (measurableSet_lt measurable_const measurable_id).compl
    rw [hpre, ← Measure.map_apply hU_meas hm_set, hunif.map_eq, uniformMeasure01_nonpos_zero]
  filter_upwards [hae_Ioc, hae_pos] with x hx hUx
  refine ⟨hx, ?_⟩
  have := (div_pos_iff_of_pos_right hD).mp hUx
  linarith

private lemma memLp_id_truncIntervalMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {τ₁ τ₂ : ℝ} (h : (τ₁, τ₂) ∈ intervalDomain μ) :
    MemLp (id : ℝ → ℝ) 2 (truncIntervalMeasure μ τ₁ τ₂) := by
  have : IsProbabilityMeasure (truncIntervalMeasure μ τ₁ τ₂) :=
    isProbabilityMeasure_truncIntervalMeasure h
  have hcompl : {a : ℝ | a ∉ Set.Ioc τ₁ τ₂} = (Set.Ioc τ₁ τ₂)ᶜ := rfl
  have hae : ∀ᵐ x ∂(truncIntervalMeasure μ τ₁ τ₂), x ∈ Set.Ioc τ₁ τ₂ := by
    rw [ae_iff, hcompl, truncIntervalMeasure_def, ProbabilityTheory.cond_apply measurableSet_Ioc,
      Set.inter_compl_self, measure_empty, mul_zero]
  refine MemLp.mono' (memLp_const (max |τ₁| |τ₂|)) measurable_id.aestronglyMeasurable ?_
  filter_upwards [hae] with x hx
  rw [id_eq, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [neg_abs_le τ₁, le_max_left |τ₁| |τ₂|, hx.1],
    by linarith [le_abs_self τ₂, le_max_right |τ₁| |τ₂|, hx.2]⟩

private lemma memLp_neg_log_trunc_survival_ratio {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {τ₁ τ₂ : ℝ} (h : (τ₁, τ₂) ∈ intervalDomain μ) :
    MemLp (fun x ↦ -Real.log ((survivalFun μ x - survivalFun μ τ₂) /
        (survivalFun μ τ₁ - survivalFun μ τ₂)))
      2 (truncIntervalMeasure μ τ₁ τ₂) := by
  have hexp := hasLaw_neg_log_trunc_survival_ratio_exp h
  have hZ_meas : Measurable (fun x ↦ -Real.log ((survivalFun μ x - survivalFun μ τ₂) /
      (survivalFun μ τ₁ - survivalFun μ τ₂))) :=
    (Real.measurable_log.comp
      (((continuous_survivalFun_of_noAtoms μ).sub continuous_const).div_const _).measurable).neg
  have hid := (memLp_map_measure_iff aestronglyMeasurable_id hZ_meas.aemeasurable).mp
    (hexp.map_eq.symm ▸ TauCeti.Probability.memLp_id_expMeasure zero_lt_one)
  simpa using hid

/-- Eq (20): for a continuous probability law `μ` and `(τ₁, τ₂) ∈ intervalDomain μ`,
$\mathbb{E}[\ln(\overline{F}_X(X) - \overline{F}_X(\tau_2)) \mid \tau_1 \le X \le \tau_2] =
\ln[\overline{F}_X(\tau_1) - \overline{F}_X(\tau_2)] - 1$. -/
theorem integral_log_survivalFun_sub_truncIntervalMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {τ₁ τ₂ : ℝ} (h : (τ₁, τ₂) ∈ intervalDomain μ) :
    ∫ x, Real.log (survivalFun μ x - survivalFun μ τ₂) ∂(truncIntervalMeasure μ τ₁ τ₂) =
      Real.log (survivalFun μ τ₁ - survivalFun μ τ₂) - 1 := by
  let μ' := truncIntervalMeasure μ τ₁ τ₂
  have : IsProbabilityMeasure μ' := isProbabilityMeasure_truncIntervalMeasure h
  set D := survivalFun μ τ₁ - survivalFun μ τ₂
  have hD : 0 < D := survivalFun_sub_pos_of_mem_intervalDomain h
  have hexp := hasLaw_neg_log_trunc_survival_ratio_exp h
  let Z : ℝ → ℝ := fun x ↦ -Real.log ((survivalFun μ x - survivalFun μ τ₂) / D)
  have hZ_meas : Measurable Z :=
    (Real.measurable_log.comp
      (((continuous_survivalFun_of_noAtoms μ).sub continuous_const).div_const D).measurable).neg
  have hZ_int : Integrable Z μ' :=
    (memLp_neg_log_trunc_survival_ratio h).integrable one_le_two
  have hZ_val : ∫ x, Z x ∂μ' = 1 := by
    have hmap : ∫ u, u ∂(μ'.map Z) = ∫ x, Z x ∂μ' :=
      integral_map hZ_meas.aemeasurable aestronglyMeasurable_id
    rw [← hmap, hexp.map_eq, TauCeti.Probability.integral_id_expMeasure zero_lt_one, inv_one]
  have hae := ae_survivalFun_gt_under_truncIntervalMeasure h
  have hcongr : (fun x ↦ Real.log (survivalFun μ x - survivalFun μ τ₂)) =ᵐ[μ']
      fun x ↦ Real.log D - Z x := by
    filter_upwards [hae] with x ⟨_, hgt⟩
    dsimp only [Z]
    rw [Real.log_div (sub_pos.mpr hgt).ne' hD.ne']
    ring
  rw [integral_congr_ae hcongr, integral_sub (integrable_const _) hZ_int,
    integral_const, probReal_univ, one_smul, hZ_val]

/-- Eq (30) (Section 4 prerequisite): under `truncIntervalMeasure μ τ₁ τ₂` for a continuous law `μ`,
$\mathrm{Var}(-\ln[\overline{F}_X(X) - \overline{F}_X(\tau_2)] \mid \tau_1 \le X \le \tau_2) = 1$.
-/
theorem variance_neg_log_survivalFun_sub_truncIntervalMeasure {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] {τ₁ τ₂ : ℝ}
    (h : (τ₁, τ₂) ∈ intervalDomain μ) :
    variance (fun x ↦ -Real.log (survivalFun μ x - survivalFun μ τ₂))
      (truncIntervalMeasure μ τ₁ τ₂) = 1 := by
  let μ' := truncIntervalMeasure μ τ₁ τ₂
  have : IsProbabilityMeasure μ' := isProbabilityMeasure_truncIntervalMeasure h
  set D := survivalFun μ τ₁ - survivalFun μ τ₂
  have hD : 0 < D := survivalFun_sub_pos_of_mem_intervalDomain h
  have hexp := hasLaw_neg_log_trunc_survival_ratio_exp h
  let Z : ℝ → ℝ := fun x ↦ -Real.log ((survivalFun μ x - survivalFun μ τ₂) / D)
  have hZ_meas : Measurable Z :=
    (Real.measurable_log.comp
      (((continuous_survivalFun_of_noAtoms μ).sub continuous_const).div_const D).measurable).neg
  have hZ_var : variance Z μ' = 1 := by
    rw [← variance_id_map hZ_meas.aemeasurable, hexp.map_eq,
      TauCeti.Probability.variance_id_expMeasure zero_lt_one, one_pow, inv_one]
  have hae := ae_survivalFun_gt_under_truncIntervalMeasure h
  have hcongr : (fun x ↦ -Real.log (survivalFun μ x - survivalFun μ τ₂)) =ᵐ[μ']
      fun x ↦ Z x + (-Real.log D) := by
    filter_upwards [hae] with x ⟨_, hgt⟩
    dsimp only [Z]
    rw [Real.log_div (sub_pos.mpr hgt).ne' hD.ne']
    ring
  rw [variance_congr hcongr, variance_add_const hZ_meas.aestronglyMeasurable, hZ_var]

/-- Theorem 2, eq (18): for any continuous probability law `μ` and $(\tau_1, \tau_2) \in D_X$,
$$H(X; \tau_1, \tau_2) =
\mathrm{Cov}\left(X, -\ln[\overline{F}_X(X) - \overline{F}_X(\tau_2)] \,\middle|\,
\tau_1 \le X \le \tau_2\right).$$ -/
theorem crie_eq_covariance {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {τ₁ τ₂ : ℝ} (h : (τ₁, τ₂) ∈ intervalDomain μ) :
    crie μ τ₁ τ₂ =
      covariance id (fun x ↦ -Real.log (survivalFun μ x - survivalFun μ τ₂))
        (truncIntervalMeasure μ τ₁ τ₂) := by
  let μ' := truncIntervalMeasure μ τ₁ τ₂
  have : IsProbabilityMeasure μ' := isProbabilityMeasure_truncIntervalMeasure h
  set D := survivalFun μ τ₁ - survivalFun μ τ₂
  have hD : 0 < D := survivalFun_sub_pos_of_mem_intervalDomain h
  let U : ℝ → ℝ := fun x ↦ (survivalFun μ x - survivalFun μ τ₂) / D
  let Z : ℝ → ℝ := fun x ↦ -Real.log (U x)
  have hU_cont : Continuous U :=
    ((continuous_survivalFun_of_noAtoms μ).sub continuous_const).div_const D
  have hZ_meas : Measurable Z := (Real.measurable_log.comp hU_cont.measurable).neg
  have hexp := hasLaw_neg_log_trunc_survival_ratio_exp h
  have hunif := hasLaw_trunc_survival_ratio_uniform h
  have hZ_memLp : MemLp Z 2 μ' := memLp_neg_log_trunc_survival_ratio h
  have hZ_int : Integrable Z μ' := hZ_memLp.integrable one_le_two
  have hZ_val : ∫ x, Z x ∂μ' = 1 := by
    have hmap : ∫ u, u ∂(μ'.map Z) = ∫ x, Z x ∂μ' :=
      integral_map hZ_meas.aemeasurable aestronglyMeasurable_id
    rw [← hmap, hexp.map_eq, TauCeti.Probability.integral_id_expMeasure zero_lt_one, inv_one]
  let ν := volume.restrict (Set.Ioc τ₁ τ₂)
  have : IsFiniteMeasure ν := inferInstance
  let K : ℝ → ℝ → ℝ := fun t x ↦ if t < x then Z x else 0
  have hK_meas : Measurable (uncurry K) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      (hZ_meas.comp measurable_snd) measurable_const
  have hK_aemeas : AEStronglyMeasurable (uncurry K) (ν.prod μ') := hK_meas.aestronglyMeasurable
  have hK_int : Integrable (uncurry K) (ν.prod μ') := by
    have hZ_prod : Integrable (fun p : ℝ × ℝ ↦ Z p.2) (ν.prod μ') :=
      hZ_int.comp_snd (μ := ν) (ν := μ')
    refine hZ_prod.mono' hK_aemeas ?_
    have hae_Z0 : ∀ᵐ x ∂μ', 0 ≤ Z x := by
      filter_upwards [ae_survivalFun_gt_under_truncIntervalMeasure h] with x ⟨hx, hgt⟩
      dsimp only [Z, U]
      have hpos : 0 < (survivalFun μ x - survivalFun μ τ₂) / D :=
        div_pos (sub_pos.mpr hgt) hD
      have hle1 : (survivalFun μ x - survivalFun μ τ₂) / D ≤ 1 :=
        (div_le_one hD).mpr (sub_le_sub_right (antitone_survivalFun μ hx.1.le) _)
      exact neg_nonneg.mpr (Real.log_nonpos hpos.le hle1)
    have hae_Z : ∀ᵐ p : ℝ × ℝ ∂(ν.prod μ'), 0 ≤ Z p.2 := by
      have hm_set : MeasurableSet {p : ℝ × ℝ | 0 ≤ Z p.2} :=
        measurableSet_le measurable_const (hZ_meas.comp measurable_snd)
      exact (Measure.ae_prod_iff_ae_ae hm_set).mpr (Eventually.of_forall fun _ ↦ hae_Z0)
    filter_upwards [hae_Z] with p hp
    dsimp only [uncurry, K]
    split_ifs <;> simp [Real.norm_eq_abs, abs_of_nonneg, hp]
  have hswap := MeasureTheory.integral_integral_swap hK_int
  have hrhs : ∫ x, (∫ t in Set.Ioc τ₁ τ₂, K t x) ∂μ' =
      ∫ x, (x - τ₁) * Z x ∂μ' := by
    refine integral_congr_ae ?_
    filter_upwards [ae_survivalFun_gt_under_truncIntervalMeasure h] with x ⟨hx, _⟩
    have hsplit : Set.Ioc τ₁ τ₂ = Set.Ioc τ₁ x ∪ Set.Ioc x τ₂ :=
      (Set.Ioc_union_Ioc_eq_Ioc hx.1.le hx.2).symm
    have hdisj : Disjoint (Set.Ioc τ₁ x) (Set.Ioc x τ₂) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1.2
    have hint_x : IntegrableOn (fun t ↦ K t x) (Set.Ioc τ₁ τ₂) := by
      have hmeas_t : Measurable (fun t ↦ K t x) :=
        Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
          measurable_const
      refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := |Z x|)).mono'
        hmeas_t.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioc fun t _ ↦ ?_)
      dsimp only [K]; split_ifs <;> simp [abs_nonneg]
    have h1 : ∫ t in Set.Ioc τ₁ x, K t x = (x - τ₁) * Z x := by
      rw [← setIntegral_congr_set Ioo_ae_eq_Ioc]
      have hc : ∫ t in Set.Ioo τ₁ x, K t x = ∫ _ in Set.Ioo τ₁ x, Z x :=
        setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
          dsimp only [K]
          exact ite_eq_left ht.2
      rw [hc, setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hx.1.le]
    have h2 : ∫ t in Set.Ioc x τ₂, K t x = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
        dsimp only [K]
        exact ite_eq_right (not_lt.mpr ht.1.le)
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioc
        (hint_x.mono_set (Set.Ioc_subset_Ioc_right hx.2))
        (hint_x.mono_set (Set.Ioc_subset_Ioc_left hx.1.le)),
      h1, h2, add_zero]
  have : NullSingletonClass (uniformMeasure 0 1) := nullSingletonClass_uniform01
  have hlhs_pt : ∀ t ∈ Set.Ioc τ₁ τ₂,
      ∫ x, K t x ∂μ' = U t + Real.negMulLog (U t) := by
    intro t ht
    have hUt0 : 0 ≤ U t := div_nonneg (sub_nonneg.mpr (antitone_survivalFun μ ht.2)) hD.le
    have hUt1 : U t ≤ 1 := (div_le_one hD).mpr (sub_le_sub_right (antitone_survivalFun μ ht.1.le) _)
    have hnull_eq : ∀ᵐ x ∂μ', U x ≠ U t := by
      have h0 : μ' (U ⁻¹' {U t}) = 0 := by
        rw [← Measure.map_apply hU_cont.measurable (measurableSet_singleton _), hunif.map_eq,
          measure_singleton]
      exact ae_iff.mpr (by convert h0 using 2; ext x; simp)
    have hK_eq_u : K t =ᵐ[μ'] fun x ↦ if U x < U t then -Real.log (U x) else 0 := by
      filter_upwards [hnull_eq] with x hxne
      dsimp only [K, Z]
      by_cases htx : t < x
      · have hle : U x ≤ U t :=
          div_le_div_of_nonneg_right (sub_le_sub_right (antitone_survivalFun μ htx.le) _) hD.le
        have hlt_u : U x < U t := lt_of_le_of_ne hle hxne
        rw [ite_eq_left htx, ite_eq_left hlt_u]
      · have hle_x : x ≤ t := not_lt.mp htx
        have hle : U t ≤ U x :=
          div_le_div_of_nonneg_right (sub_le_sub_right (antitone_survivalFun μ hle_x) _) hD.le
        rw [ite_eq_right htx, ite_eq_right (not_lt.mpr hle)]
    have hmap : ∫ x, (if U x < U t then -Real.log (U x) else 0) ∂μ' =
        ∫ u, (if u < U t then -Real.log u else 0) ∂(uniformMeasure 0 1) := by
      rw [← hunif.map_eq, integral_map hU_cont.aemeasurable]
      exact (Measurable.ite measurableSet_Iio Real.measurable_log.neg
        measurable_const).aestronglyMeasurable
    rw [integral_congr_ae hK_eq_u, hmap, integral_uniform01_neg_log_lt hUt0 hUt1]
  have hlhs : ∫ t in Set.Ioc τ₁ τ₂, ∫ x, K t x ∂μ' =
      dtMrl μ τ₁ τ₂ + crie μ τ₁ τ₂ := by
    rw [setIntegral_congr_fun measurableSet_Ioc hlhs_pt]
    have hU_int : IntegrableOn U (Set.Ioc τ₁ τ₂) :=
      ((integrableOn_survivalFun_Ioc μ τ₁ τ₂).sub
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))).div_const D
    have hneg_int : IntegrableOn (fun t ↦ Real.negMulLog (U t)) (Set.Ioc τ₁ τ₂) :=
      integrableOn_crie_integrand h
    rw [integral_add hU_int hneg_int, dtMrl_eq_integral_ratio h, crie_def]
  have hid_memLp : MemLp id 2 μ' := memLp_id_truncIntervalMeasure h
  have hid_int : Integrable id μ' := hid_memLp.integrable one_le_two
  have hexp_shift : covariance id (fun x ↦ -Real.log (survivalFun μ x - survivalFun μ τ₂)) μ' =
      covariance id Z μ' := by
    have hae := ae_survivalFun_gt_under_truncIntervalMeasure h
    have hcongr : (fun x ↦ -Real.log (survivalFun μ x - survivalFun μ τ₂)) =ᵐ[μ']
        fun x ↦ Z x + (-Real.log D) := by
      filter_upwards [hae] with x ⟨_, hgt⟩
      dsimp only [Z, U]
      rw [Real.log_div (sub_pos.mpr hgt).ne' hD.ne']
      ring
    rw [TauCeti.covariance_congr_ae EventuallyEq.rfl hcongr,
      covariance_add_const_right hZ_int (-Real.log D)]
  have hcov_id_Z : covariance id Z μ' =
      ∫ x, (x - τ₁) * Z x ∂μ' - dtMrl μ τ₁ τ₂ * ∫ x, Z x ∂μ' := by
    have hsub_cov : covariance (fun x ↦ id x - τ₁) Z μ' = covariance id Z μ' :=
      covariance_sub_const_left hid_int τ₁
    rw [← hsub_cov]
    have hcov_eq := covariance_eq_sub (hid_memLp.sub (memLp_const τ₁)) hZ_memLp
    dsimp only [Pi.sub_apply] at hcov_eq
    change cov[fun x ↦ id x - τ₁, Z; μ'] =
        ∫ x, ((id x - τ₁) * Z x) ∂μ' - (∫ x, (id x - τ₁) ∂μ') * ∫ x, Z x ∂μ' at hcov_eq
    rw [hcov_eq]
    congr 1
    rw [integral_sub hid_int (integrable_const τ₁), integral_const, probReal_univ, one_smul]
    have hmean := dtMean_eq_add_dtMrl h
    rw [dtMean_def] at hmean
    congr 1
    change (∫ x, x ∂μ') - τ₁ = dtMrl μ τ₁ τ₂
    linarith
  rw [hexp_shift, hcov_id_Z, hZ_val, mul_one, ← hrhs, ← hswap, hlhs]
  ring

private lemma hasLaw_right_trunc_survival_ratio_uniform {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {t : ℝ} (hSt : 0 < survivalFun μ t) :
    HasLaw (fun x ↦ survivalFun μ x / survivalFun μ t) (uniformMeasure 0 1)
      (ProbabilityTheory.cond μ (Set.Ioi t)) := by
  let μt := ProbabilityTheory.cond μ (Set.Ioi t)
  have hpos : μ (Set.Ioi t) ≠ 0 := by
    rw [← measureReal_ne_zero_iff, ← survivalFun_eq_measureReal_Ioi]; exact hSt.ne'
  have : IsProbabilityMeasure μt := cond_isProbabilityMeasure hpos
  have hU_cont : Continuous (fun x ↦ survivalFun μ x / survivalFun μ t) :=
    (continuous_survivalFun_of_noAtoms μ).div_const _
  have : IsProbabilityMeasure (uniformMeasure 0 1) :=
    isProbabilityMeasure_uniformMeasure zero_lt_one
  have : IsProbabilityMeasure (μt.map fun x ↦ survivalFun μ x / survivalFun μ t) :=
    (Measure.isProbabilityMeasure_map_iff hU_cont.aemeasurable).mpr inferInstance
  refine ⟨hU_cont.aemeasurable,
    (survivalFun_eq_iff (μt.map fun x ↦ survivalFun μ x / survivalFun μ t)
      (uniformMeasure 0 1)).mp ?_⟩
  refine eq_of_rightContinuous_eq_ne (rightContinuous_survivalFun _)
    (rightContinuous_survivalFun _) fun u hu0 ↦ ?_
  rw [survivalFun_eq_measureReal_Ioi, measureReal_def,
    Measure.map_apply hU_cont.measurable measurableSet_Ioi, ← measureReal_def,
    measureReal_def, ProbabilityTheory.cond_apply measurableSet_Ioi, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, ← survivalFun_eq_measureReal_Ioi,
    inv_mul_eq_div, survivalFun_def (uniformMeasure 0 1),
    TauCeti.Probability.cdf_uniformMeasure zero_lt_one u]
  rcases lt_trichotomy u 0 with hu_neg | rfl | hu_pos
  · have hinter : Set.Ioi t ∩ (fun x ↦ survivalFun μ x / survivalFun μ t) ⁻¹' Set.Ioi u =
        Set.Ioi t := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_preimage, and_iff_left_iff_imp]
      intro _; linarith [div_nonneg (survivalFun_nonneg μ x) hSt.le]
    rw [hinter, ← survivalFun_eq_measureReal_Ioi, div_self hSt.ne', ite_eq_left hu_neg.le,
      sub_zero]
  · exact absurd rfl hu0
  · by_cases hu1 : 1 ≤ u
    · have hinter : Set.Ioi t ∩ (fun x ↦ survivalFun μ x / survivalFun μ t) ⁻¹' Set.Ioi u = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_preimage,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hx hgt
        have : survivalFun μ x / survivalFun μ t ≤ 1 :=
          (div_le_one hSt).mpr (antitone_survivalFun μ hx.le)
        linarith
      rw [hinter, measureReal_empty, zero_div, ite_eq_right (not_le.mpr hu_pos), ite_eq_left hu1,
        sub_self]
    · have hu_lt1 : u < 1 := not_le.mp hu1
      set target := u * survivalFun μ t
      have htarget_pos : 0 < target := mul_pos hu_pos hSt
      have htarget_lt : target < survivalFun μ t := by
        have : u * survivalFun μ t < 1 * survivalFun μ t := mul_lt_mul_of_pos_right hu_lt1 hSt
        linarith
      have hlim : ∃ M ≥ t, survivalFun μ M ≤ target := by
        obtain ⟨M, hM⟩ :=
          Filter.eventually_atTop.mp (tendsto_survivalFun_atTop μ (Iio_mem_nhds htarget_pos))
        exact ⟨max t M, le_max_left _ _, (hM (max t M) (le_max_right _ _)).le⟩
      obtain ⟨x₀, hx₀_gt, hx₀_eq, hgt_left, hle_right⟩ :=
        survivalFun_hit_Ioo htarget_lt hlim
      have hinter : Set.Ioi t ∩ (fun x ↦ survivalFun μ x / survivalFun μ t) ⁻¹' Set.Ioi u =
          Set.Ioo t x₀ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_preimage, Set.mem_Ioo]
        constructor
        · rintro ⟨hx, hUx⟩
          refine ⟨hx, ?_⟩
          by_contra hge
          have hle : survivalFun μ x ≤ target := hle_right x (not_lt.mp hge)
          have : survivalFun μ x / survivalFun μ t ≤ u := (div_le_iff₀ hSt).mpr hle
          linarith
        · rintro ⟨hx1, hx2⟩
          exact ⟨hx1, (lt_div_iff₀ hSt).mpr (hgt_left x hx1 hx2)⟩
      have hμ_oo : μ.real (Set.Ioo t x₀) = (1 - u) * survivalFun μ t := by
        have hIoc : Set.Ioo t x₀ ∪ {x₀} = Set.Ioc t x₀ := Set.Ioo_union_right hx₀_gt
        have hmeas_oo : μ (Set.Ioo t x₀) = μ (Set.Ioc t x₀) := by
          have hdisj : Disjoint (Set.Ioo t x₀) {x₀} :=
            Set.disjoint_singleton_right.mpr fun hm ↦ lt_irrefl _ hm.2
          rw [← hIoc, measure_union hdisj (measurableSet_singleton x₀), measure_singleton, add_zero]
        rw [measureReal_def, hmeas_oo, ← measureReal_def,
          Measure.measureReal_Ioc_eq_cdf_sub μ hx₀_gt.le]
        have hx₀_cdf : 1 - cdf μ x₀ = target := by simpa only [survivalFun_def] using hx₀_eq
        have hS_cdf : survivalFun μ t = 1 - cdf μ t := survivalFun_def μ t
        have htarget_cdf : target = u * (1 - cdf μ t) := by simp only [target, survivalFun_def]
        linarith
      rw [hinter, hμ_oo, mul_div_cancel_right₀ _ hSt.ne', ite_eq_right (not_le.mpr hu_pos),
        ite_eq_right hu1, sub_zero]
      ring

private lemma cond_Ioi_nullSingletonClass {μ : Measure ℝ} [NullSingletonClass μ] (t : ℝ) :
    NullSingletonClass (ProbabilityTheory.cond μ (Set.Ioi t)) := ⟨fun x ↦ by
  rw [ProbabilityTheory.cond_apply measurableSet_Ioi]
  by_cases hx : t < x
  · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hx), measure_singleton, mul_zero]
  · rw [Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton_right.mpr hx),
      measure_empty, mul_zero]⟩

private lemma dcre_mrl_eq_integral_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {t : ℝ} (hSt : 0 < survivalFun μ t)
    (hX_int : Integrable (id : ℝ → ℝ) (ProbabilityTheory.cond μ (Set.Ioi t))) :
    (∫ x, x ∂(ProbabilityTheory.cond μ (Set.Ioi t))) - t = meanResidualLife μ t := by
  let μt := ProbabilityTheory.cond μ (Set.Ioi t)
  let ν := volume.restrict (Set.Ioi t)
  have hpos : μ (Set.Ioi t) ≠ 0 := by
    rw [← measureReal_ne_zero_iff, ← survivalFun_eq_measureReal_Ioi]; exact hSt.ne'
  have : IsProbabilityMeasure μt := cond_isProbabilityMeasure hpos
  have hIoi_eq : ∫ x in Set.Ioi t, (x - t) ∂μ = survivalFun μ t * ∫ x, (x - t) ∂μt := by
    dsimp only [μt]
    rw [ProbabilityTheory.cond, integral_smul_measure,
      show ((μ (Set.Ioi t))⁻¹).toReal = (μ.real (Set.Ioi t))⁻¹ by simp [measureReal_def],
      smul_eq_mul, ← survivalFun_eq_measureReal_Ioi, mul_inv_cancel_left₀ hSt.ne']
  have hpos_int : IntegrableOn (fun x ↦ x - t) (Set.Ioi t) μ := by
    have hres : μ.restrict (Set.Ioi t) = (μ (Set.Ioi t)) • μt := by
      dsimp only [μt]
      rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel hpos (measure_ne_top μ _),
        one_smul]
    rw [IntegrableOn, hres]
    exact (hX_int.sub (integrable_const t)).smul_measure (measure_ne_top μ _)
  have hsf_ton : ∫ s in Set.Ioi t, survivalFun μ s = ∫ x in Set.Ioi t, (x - t) ∂μ := by
    have hae_nn : ∀ᵐ x ∂(μ.restrict (Set.Ioi t)), 0 ≤ x - t :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ sub_nonneg.mpr hx.le
    have hmeas_lt : Measurable (uncurry (fun s x : ℝ ↦ if s < x then (1 : ℝ≥0∞) else 0)) :=
      Measurable.ite (measurableSet_lt measurable_fst measurable_snd) measurable_const
        measurable_const
    let μI := μ.restrict (Set.Ioi t)
    have heq_lint : ∫⁻ s in Set.Ioi t, ENNReal.ofReal (survivalFun μ s) =
        ∫⁻ x in Set.Ioi t, ENNReal.ofReal (x - t) ∂μ := by
      calc ∫⁻ s in Set.Ioi t, ENNReal.ofReal (survivalFun μ s)
          = ∫⁻ s, μ (Set.Ioi s) ∂ν := setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
            rw [survivalFun_eq_measureReal_Ioi, measureReal_def,
              ENNReal.ofReal_toReal (measure_ne_top μ _)]
        _ = ∫⁻ s, ∫⁻ x, uncurry (fun s x : ℝ ↦ if s < x then (1 : ℝ≥0∞) else 0) (s, x) ∂μI ∂ν :=
            setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
              have hcongr_x :
                  (fun x ↦ uncurry (fun s x : ℝ ↦ if s < x then (1 : ℝ≥0∞) else 0) (s, x)) =
                    Set.indicator (Set.Ioi s) (fun _ ↦ (1 : ℝ≥0∞)) := by
                ext x; simp [Set.indicator_apply]
              rw [hcongr_x, lintegral_indicator measurableSet_Ioi,
                Measure.restrict_restrict measurableSet_Ioi,
                Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hs.le), setLIntegral_const]
              simp
        _ = ∫⁻ x, ∫⁻ s, uncurry (fun s x : ℝ ↦ if s < x then (1 : ℝ≥0∞) else 0) (s, x) ∂ν ∂μI :=
            (lintegral_prod _ hmeas_lt.aemeasurable).symm.trans
              (lintegral_prod_symm _ hmeas_lt.aemeasurable)
        _ = ∫⁻ x in Set.Ioi t, ENNReal.ofReal (x - t) ∂μ :=
            setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
              have hcongr_s :
                  (fun s ↦ uncurry (fun s x : ℝ ↦ if s < x then (1 : ℝ≥0∞) else 0) (s, x)) =ᵐ[ν]
                    Set.indicator (Set.Ioo t x) (fun _ ↦ (1 : ℝ≥0∞)) :=
                ae_restrict_of_forall_mem measurableSet_Ioi fun s (hs : t < s) ↦ by
                  dsimp only [uncurry]
                  by_cases hsx : s < x
                  · rw [ite_eq_left hsx, Set.indicator_of_mem (s := Set.Ioo t x) ⟨hs, hsx⟩]
                  · rw [ite_eq_right hsx,
                      Set.indicator_of_notMem (s := Set.Ioo t x) fun hm ↦ hsx hm.2]
              rw [lintegral_congr_ae hcongr_s, lintegral_indicator measurableSet_Ioo,
                Measure.restrict_restrict measurableSet_Ioo,
                Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self, setLIntegral_const]
              simp [Real.volume_Ioo]
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun s ↦ survivalFun_nonneg μ s)
        (measurable_survivalFun μ).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae hae_nn hpos_int.aestronglyMeasurable, heq_lint]
  rw [meanResidualLife_def, hsf_ton, hIoi_eq, mul_div_cancel_left₀ _ hSt.ne',
    show (fun x ↦ x - t) = fun x ↦ id x - t by rfl,
    integral_sub hX_int (integrable_const t), integral_const, probReal_univ, one_smul]
  rfl

/-- Corollary 1: for any continuous probability law `μ` and `t` with `0 < survivalFun μ t`,
$\mathcal{E}(X; t) = \mathrm{Cov}(X, -\ln \overline{F}_X(X) \mid X > t)$, provided `X` has
finite variance under `cond μ (Set.Ioi t)`. -/
theorem dcre_eq_covariance {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {t : ℝ} (hSt : 0 < survivalFun μ t)
    (hX_memLp : MemLp (id : ℝ → ℝ) 2 (ProbabilityTheory.cond μ (Set.Ioi t))) :
    dcre μ t =
      covariance id (fun x ↦ -Real.log (survivalFun μ x))
        (ProbabilityTheory.cond μ (Set.Ioi t)) := by
  let μt := ProbabilityTheory.cond μ (Set.Ioi t)
  have hpos : μ (Set.Ioi t) ≠ 0 := by
    rw [← measureReal_ne_zero_iff, ← survivalFun_eq_measureReal_Ioi]; exact hSt.ne'
  have : IsProbabilityMeasure μt := cond_isProbabilityMeasure hpos
  have : NullSingletonClass μt := cond_Ioi_nullSingletonClass t
  have hae_Ioi : ∀ᵐ x ∂μt, t < x := by
    rw [ae_iff]; dsimp only [μt]
    rw [ProbabilityTheory.cond_apply measurableSet_Ioi]
    have hemp : Set.Ioi t ∩ {a : ℝ | ¬t < a} = ∅ := by ext a; simp
    rw [hemp, measure_empty, mul_zero]
  have hunif := hasLaw_right_trunc_survival_ratio_uniform hSt
  let Z : ℝ → ℝ := fun x ↦ -Real.log (survivalFun μ x / survivalFun μ t)
  have hU_cont : Continuous (fun x ↦ survivalFun μ x / survivalFun μ t) :=
    (continuous_survivalFun_of_noAtoms μ).div_const _
  have hZ_meas : Measurable Z := (Real.measurable_log.comp hU_cont.measurable).neg
  have hexp : HasLaw Z (expMeasure 1) μt := by
    have hmeas : Measurable (fun u : ℝ ↦ -Real.log u) := Real.measurable_log.neg
    refine ⟨(hmeas.comp hU_cont.measurable).aemeasurable, ?_⟩
    have hcomp : μt.map ((fun u ↦ -Real.log u) ∘ fun x ↦ survivalFun μ x / survivalFun μ t) =
        (μt.map fun x ↦ survivalFun μ x / survivalFun μ t).map (fun u ↦ -Real.log u) :=
      (Measure.map_map hmeas hU_cont.measurable).symm
    change μt.map ((fun u ↦ -Real.log u) ∘ fun x ↦ survivalFun μ x / survivalFun μ t) =
      expMeasure 1
    rw [hcomp, hunif.map_eq, map_neg_log_uniformMeasure]
  have hZ_memLp : MemLp Z 2 μt := by
    have hid := (memLp_map_measure_iff aestronglyMeasurable_id hZ_meas.aemeasurable).mp
      (hexp.map_eq.symm ▸ TauCeti.Probability.memLp_id_expMeasure zero_lt_one)
    simpa using hid
  have hZ_int : Integrable Z μt := hZ_memLp.integrable one_le_two
  have hZ_val : ∫ x, Z x ∂μt = 1 := by
    have hmap : ∫ u, u ∂(μt.map Z) = ∫ x, Z x ∂μt :=
      integral_map hZ_meas.aemeasurable aestronglyMeasurable_id
    rw [← hmap, hexp.map_eq, TauCeti.Probability.integral_id_expMeasure zero_lt_one, inv_one]
  have hae_pos : ∀ᵐ x ∂μt, 0 < survivalFun μ x := by
    have hae_u : ∀ᵐ x ∂μt, 0 < survivalFun μ x / survivalFun μ t := by
      rw [ae_iff]
      have hpre : {a : ℝ | ¬(0 < survivalFun μ a / survivalFun μ t)} =
          (fun x ↦ survivalFun μ x / survivalFun μ t) ⁻¹' {u : ℝ | ¬(0 < u)} := rfl
      have hm_set : MeasurableSet ({u : ℝ | ¬(0 < u)}) :=
        (measurableSet_lt measurable_const measurable_id).compl
      rw [hpre, ← Measure.map_apply hU_cont.measurable hm_set, hunif.map_eq,
        uniformMeasure01_nonpos_zero]
    exact hae_u.mono fun x hx ↦ (div_pos_iff_of_pos_right hSt).mp hx
  have hexp_shift :
      covariance id (fun x ↦ -Real.log (survivalFun μ x)) μt = covariance id Z μt := by
    have hcongr : (fun x ↦ -Real.log (survivalFun μ x)) =ᵐ[μt]
        fun x ↦ Z x + (-Real.log (survivalFun μ t)) := by
      filter_upwards [hae_pos] with x hx
      dsimp only [Z]
      rw [Real.log_div hx.ne' hSt.ne']
      ring
    rw [TauCeti.covariance_congr_ae EventuallyEq.rfl hcongr,
      covariance_add_const_right hZ_int (-Real.log (survivalFun μ t))]
  have hae_Znn : ∀ᵐ x ∂μt, 0 ≤ Z x := by
    filter_upwards [hae_Ioi, hae_pos] with x htx hxpos
    exact neg_nonneg.mpr (Real.log_nonpos (div_pos hxpos hSt).le
      ((div_le_one hSt).mpr (antitone_survivalFun μ htx.le)))
  let ν := volume.restrict (Set.Ioi t)
  let K : ℝ → ℝ → ℝ := fun s x ↦ if s < x then Z x else 0
  have hK_meas : Measurable (uncurry K) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      (hZ_meas.comp measurable_snd) measurable_const
  have hX_int : Integrable id μt := hX_memLp.integrable one_le_two
  have hX_sub_int : Integrable (fun x ↦ (x - t) * Z x) μt :=
    (hX_memLp.sub (memLp_const t)).integrable_mul hZ_memLp
  have hae_Knn : 0 ≤ᵐ[ν.prod μt] uncurry K := by
    have hae_snd : ∀ᵐ p : ℝ × ℝ ∂(ν.prod μt), 0 ≤ Z p.2 :=
      (Measure.ae_prod_iff_ae_ae
        (measurableSet_le measurable_const (hZ_meas.comp measurable_snd))).mpr
        (Eventually.of_forall fun _ ↦ hae_Znn)
    filter_upwards [hae_snd] with p hp
    dsimp only [uncurry, K]
    split_ifs <;> simp [hp]
  have hK_int : Integrable (uncurry K) (ν.prod μt) := by
    refine ⟨hK_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hae_Knn,
      lintegral_prod_symm _ hK_meas.ennreal_ofReal.aemeasurable]
    have hslice_lint : ∀ᵐ x ∂μt,
        ∫⁻ s, ENNReal.ofReal (uncurry K (s, x)) ∂ν = ENNReal.ofReal ((x - t) * Z x) := by
      filter_upwards [hae_Ioi, hae_Znn] with x htx hZx
      have hcongr : (fun s ↦ ENNReal.ofReal (uncurry K (s, x))) =ᵐ[ν]
          Set.indicator (Set.Ioo t x) (fun _ ↦ ENNReal.ofReal (Z x)) :=
        ae_restrict_of_forall_mem measurableSet_Ioi fun s (hs : t < s) ↦ by
          dsimp only [uncurry, K]
          by_cases hsx : s < x
          · rw [ite_eq_left hsx, Set.indicator_of_mem (s := Set.Ioo t x) ⟨hs, hsx⟩]
          · rw [ite_eq_right hsx,
              Set.indicator_of_notMem (s := Set.Ioo t x) fun hm ↦ hsx hm.2, ENNReal.ofReal_zero]
      rw [lintegral_congr_ae hcongr, lintegral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self,
        setLIntegral_const]
      change ENNReal.ofReal (Z x) * volume (Set.Ioo t x) = ENNReal.ofReal ((x - t) * Z x)
      rw [Real.volume_Ioo, mul_comm, ← ENNReal.ofReal_mul (sub_nonneg.mpr htx.le)]
    rw [lintegral_congr_ae hslice_lint]
    exact ((lintegral_ofReal_ne_top_iff_integrable hX_sub_int.aestronglyMeasurable
      (by filter_upwards [hae_Ioi, hae_Znn] with x htx hZx
          exact mul_nonneg (sub_nonneg.mpr htx.le) hZx)).mpr hX_sub_int).lt_top
  have hswap := MeasureTheory.integral_integral_swap hK_int
  have hrhs : ∫ x, (∫ s in Set.Ioi t, K s x) ∂μt = ∫ x, (x - t) * Z x ∂μt := by
    refine integral_congr_ae ?_
    filter_upwards [hae_Ioi] with x htx
    have hsub : Set.Ioi t = Set.Ioo t x ∪ Set.Ici x := by
      ext s; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
      exact ⟨fun hs ↦ (lt_or_ge s x).imp (fun hlt ↦ ⟨hs, hlt⟩) id,
        fun h ↦ h.elim And.left htx.trans_le⟩
    have hdisj : Disjoint (Set.Ioo t x) (Set.Ici x) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_ge h2
    have hmeas_s : Measurable (fun s ↦ K s x) :=
      Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
        measurable_const
    have hint1 : IntegrableOn (fun s ↦ K s x) (Set.Ioo t x) :=
      (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := |Z x|)).mono'
        hmeas_s.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
          dsimp only [K]; rw [ite_eq_left hs.2, Real.norm_eq_abs])
    have hint2 : IntegrableOn (fun s ↦ K s x) (Set.Ici x) :=
      (integrableOn_zero (μ := volume) (s := Set.Ici x)).congr_fun
        (fun s hs ↦ (ite_eq_right (not_lt.mpr hs)).symm) measurableSet_Ici
    have h1 : ∫ s in Set.Ioo t x, K s x = (x - t) * Z x := by
      have hc : ∫ s in Set.Ioo t x, K s x = ∫ _ in Set.Ioo t x, Z x :=
        setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ite_eq_left hs.2
      rw [hc, setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le htx.le]
    have h2 : ∫ s in Set.Ici x, K s x = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ite_eq_right (not_lt.mpr hs)
    rw [hsub, setIntegral_union hdisj measurableSet_Ici hint1 hint2, h1, h2, add_zero]
  have hcov_id_Z : covariance id Z μt =
      ∫ x, (x - t) * Z x ∂μt - ((∫ x, x ∂μt) - t) * ∫ x, Z x ∂μt := by
    rw [← covariance_sub_const_left hX_int t]
    have hcov_eq := covariance_eq_sub (hX_memLp.sub (memLp_const t)) hZ_memLp
    dsimp only [Pi.sub_apply] at hcov_eq
    change cov[fun x ↦ id x - t, Z; μt] =
        ∫ x, ((id x - t) * Z x) ∂μt - (∫ x, (id x - t) ∂μt) * ∫ x, Z x ∂μt at hcov_eq
    rw [hcov_eq]
    congr 1
    rw [integral_sub hX_int (integrable_const t), integral_const, probReal_univ, one_smul]
    rfl
  have : NullSingletonClass (uniformMeasure 0 1) := nullSingletonClass_uniform01
  have hlhs_pt : ∀ s ∈ Set.Ioi t,
      ∫ x, K s x ∂μt = (survivalFun μ s / survivalFun μ t) +
        Real.negMulLog (survivalFun μ s / survivalFun μ t) := by
    intro s hs
    set u₀ := survivalFun μ s / survivalFun μ t
    have hu0 : 0 ≤ u₀ := div_nonneg (survivalFun_nonneg μ s) hSt.le
    have hu1 : u₀ ≤ 1 := (div_le_one hSt).mpr (antitone_survivalFun μ (mem_Ioi.mp hs).le)
    have hnull_eq : ∀ᵐ x ∂μt, survivalFun μ x / survivalFun μ t ≠ u₀ := by
      have h0 : μt ((fun x ↦ survivalFun μ x / survivalFun μ t) ⁻¹' {u₀}) = 0 := by
        rw [← Measure.map_apply hU_cont.measurable (measurableSet_singleton _), hunif.map_eq,
          measure_singleton]
      exact ae_iff.mpr (by convert h0 using 2; ext x; simp)
    have hK_eq_u : K s =ᵐ[μt] fun x ↦
        if survivalFun μ x / survivalFun μ t < u₀ then
          -Real.log (survivalFun μ x / survivalFun μ t) else 0 := by
      filter_upwards [hnull_eq] with x hxne
      dsimp only [K, Z]
      by_cases hsx : s < x
      · have hle : survivalFun μ x / survivalFun μ t ≤ u₀ :=
          div_le_div_of_nonneg_right (antitone_survivalFun μ hsx.le) hSt.le
        rw [ite_eq_left hsx, ite_eq_left (lt_of_le_of_ne hle hxne)]
      · have hle : u₀ ≤ survivalFun μ x / survivalFun μ t :=
          div_le_div_of_nonneg_right (antitone_survivalFun μ (not_lt.mp hsx)) hSt.le
        rw [ite_eq_right hsx, ite_eq_right (not_lt.mpr hle)]
    have hmap : ∫ x, (if survivalFun μ x / survivalFun μ t < u₀ then
        -Real.log (survivalFun μ x / survivalFun μ t) else 0) ∂μt =
        ∫ u, (if u < u₀ then -Real.log u else 0) ∂(uniformMeasure 0 1) := by
      rw [← hunif.map_eq, integral_map hU_cont.aemeasurable]
      exact (Measurable.ite measurableSet_Iio Real.measurable_log.neg
        measurable_const).aestronglyMeasurable
    rw [integral_congr_ae hK_eq_u, hmap, integral_uniform01_neg_log_lt hu0 hu1]
  have hlhs_int : IntegrableOn (fun s ↦ ∫ x, K s x ∂μt) (Set.Ioi t) := hK_int.integral_prod_left
  have hmrl_eq : (∫ x, x ∂μt) - t = meanResidualLife μ t := dcre_mrl_eq_integral_sub hSt hX_int
  have hS_int : IntegrableOn (fun s ↦ survivalFun μ s / survivalFun μ t) (Set.Ioi t) := by
    refine hlhs_int.mono' (((measurable_survivalFun μ).div_const _).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_)
    have h0 : 0 ≤ survivalFun μ s / survivalFun μ t := div_nonneg (survivalFun_nonneg μ s) hSt.le
    have h1 : survivalFun μ s / survivalFun μ t ≤ 1 :=
      (div_le_one hSt).mpr (antitone_survivalFun μ (mem_Ioi.mp hs).le)
    rw [Real.norm_of_nonneg h0, hlhs_pt s hs]
    exact le_add_of_nonneg_right (Real.negMulLog_nonneg h0 h1)
  have hdcre_int : IntegrableOn
      (fun s ↦ Real.negMulLog (survivalFun μ s / survivalFun μ t)) (Set.Ioi t) :=
    (hlhs_int.sub hS_int).congr_fun
      (fun s hs ↦ by dsimp only [Pi.sub_apply]; rw [hlhs_pt s hs]; ring) measurableSet_Ioi
  have hlhs : ∫ s in Set.Ioi t, ∫ x, K s x ∂μt = meanResidualLife μ t + dcre μ t := by
    rw [setIntegral_congr_fun measurableSet_Ioi hlhs_pt, integral_add hS_int hdcre_int,
      integral_div, meanResidualLife_def, dcre_def]
  rw [hexp_shift, hcov_id_Z, hZ_val, mul_one, hmrl_eq, ← hrhs, ← hswap, hlhs]
  ring

end Theorem2AndCorollary1

end Papers.arxiv_2603_16037
