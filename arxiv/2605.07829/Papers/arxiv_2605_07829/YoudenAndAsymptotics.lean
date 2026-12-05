module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato de Paula, Helena Mouriño, Tiago Dias
   Domingues, "Parametric ROC Analysis and Optimal Cutoff Selection under Scale Mixtures of
   Skew-Normal Distributions: A Decision-Theoretic Framework with Asymptotic Inference",
   arXiv:2605.07829 (v1), https://arxiv.org/abs/2605.07829v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2605_07829.Defs
public import Papers.arxiv_2605_07829.LocalRegularity
public import Papers.arxiv_2605_07829.RocAndCutoff

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Youden Cutoff Expansion, Plug-in Cutoff Asymptotics, and Wald Confidence Coverage

Proofs for Sections 5.5, 5.7, and 5.8 of de Paula, Mouriño, and Domingues (`arXiv:2605.07829v1`)
under standard Lean axioms.

## Main declarations

* `optimalCutoff_eq_youdenCutoff_of_symm`, `optimalCutoff_sub_youdenCutoff_isLittleO`,
  `deriv_logLikelihoodRatio_at_youden`: Proposition 5.10 Youden relationship and steepness.
* `exists_consistent_asymptoticallyNormal_cutoff_estimator`,
  `tendstoInDistribution_local_root_cutoff_estimator`: Theorem 5.12 cutoff asymptotics.
* `plugInCutoffVariance`, `tendstoInDistribution_studentized_cutoff`,
  `tendsto_waldConfidenceInterval_coverage`: Section 5.8 plug-in variance and Wald coverage.

## Source correspondence

Anchored to `main.tex` (`arXiv:2605.07829v1`):
* `\label{prop:youden-relationship}`, `\label{eq:dcg-formula}`:
  `hasDerivAt_logLikelihoodRatio`, `deriv_logLikelihoodRatio`, `deriv_logLikelihoodRatio_at_youden`,
  `optimalCutoff_eq_youdenCutoff_of_symm`, `optimalCutoff_sub_youdenCutoff_isLittleO`,
  `optimalCutoff_sub_youdenCutoff_isLittleO_weights`.
* `\label{thm:asymptotics}`,
  `\label{eq:variance}`: `dotProduct_neg_inv_smul_eq_asymptoticCutoffVariance`,
  `tendsto_measureReal_cutoff_sub_ge`, `isLittleOP_cutoff_sub`,
  `isLittleOP_cutoff_taylor_remainder`, `tendstoInDistribution_cutoff_branch`,
  `exists_consistent_asymptoticallyNormal_cutoff_estimator`,
  `tendstoInDistribution_local_root_cutoff_estimator`.
* `\label{eq:V-hat}`, `\label{eq:ci}`: `plugInCutoffVariance`, `plugInCutoffVariance_def`,
  `plugInCutoffVariance_apply`, `tendsto_measureReal_plugInCutoffVariance_sub_ge`,
  `tendstoInDistribution_studentized_cutoff`, `tendstoInDistribution_studentized_plugInCutoff`,
  `tendsto_waldConfidenceInterval_coverage`, `tendsto_plugIn_waldConfidenceInterval_coverage`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2605_07829
open Asymptotics Filter MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

/-! ### 1. Relationship with the Youden Cutoff (Section 5.5, Proposition 5.10) -/
/-- Threshold derivative of `logLikelihoodRatio f₀ f₁` where both densities are positive. -/
theorem hasDerivAt_logLikelihoodRatio {f₀ f₁ : ℝ → ℝ} {c : ℝ} (hf₀ : DifferentiableAt ℝ f₀ c)
    (hf₁ : DifferentiableAt ℝ f₁ c) (hf₀_pos : 0 < f₀ c) (hf₁_pos : 0 < f₁ c) :
    HasDerivAt (logLikelihoodRatio f₀ f₁) (deriv f₁ c / f₁ c - deriv f₀ c / f₀ c) c := by
  have hdiv : HasDerivAt (likelihoodRatio f₀ f₁)
      ((deriv f₁ c * f₀ c - f₁ c * deriv f₀ c) / f₀ c ^ 2) c := by
    rw [likelihoodRatio_def]; exact hf₁.hasDerivAt.div hf₀.hasDerivAt hf₀_pos.ne'
  have hLR_pos : 0 < likelihoodRatio f₀ f₁ c := by
    rw [likelihoodRatio_apply]; exact div_pos hf₁_pos hf₀_pos
  rw [logLikelihoodRatio_def]; refine (hdiv.log hLR_pos.ne').congr_deriv ?_
  rw [likelihoodRatio_apply]
  have h0 : f₀ c ≠ 0 := hf₀_pos.ne'; have h1 : f₁ c ≠ 0 := hf₁_pos.ne'; field_simp
/-- Value of `deriv (logLikelihoodRatio f₀ f₁) c` when `f₀, f₁` are differentiable and positive. -/
theorem deriv_logLikelihoodRatio {f₀ f₁ : ℝ → ℝ} {c : ℝ} (hf₀ : DifferentiableAt ℝ f₀ c)
    (hf₁ : DifferentiableAt ℝ f₁ c) (hf₀_pos : 0 < f₀ c) (hf₁_pos : 0 < f₁ c) :
    deriv (logLikelihoodRatio f₀ f₁) c = deriv f₁ c / f₁ c - deriv f₀ c / f₀ c :=
  (hasDerivAt_logLikelihoodRatio hf₀ hf₁ hf₀_pos hf₁_pos).deriv
/-- **Proposition 5.10 (`\eqref{eq:dcg-formula}`)**: steepness of `logLikelihoodRatio` at `cY`. -/
theorem deriv_logLikelihoodRatio_at_youden {f₀ f₁ : ℝ → ℝ} {cY : ℝ} (hf₀ : DifferentiableAt ℝ f₀ cY)
    (hf₁ : DifferentiableAt ℝ f₁ cY) (hf₀_pos : 0 < f₀ cY) (hf₁_pos : 0 < f₁ cY)
    (hLR : likelihoodRatio f₀ f₁ cY = 1) :
    deriv (logLikelihoodRatio f₀ f₁) cY = (deriv f₁ cY - deriv f₀ cY) / f₁ cY ∧
      deriv (logLikelihoodRatio f₀ f₁) cY = (deriv f₁ cY - deriv f₀ cY) / f₀ cY := by
  have heq : f₁ cY = f₀ cY := by rwa [likelihoodRatio_apply, div_eq_one_iff_eq hf₀_pos.ne'] at hLR
  rw [deriv_logLikelihoodRatio hf₀ hf₁ hf₀_pos hf₁_pos]
  exact ⟨by rw [← heq, sub_div], by rw [heq, sub_div]⟩
section YoudenExpansion
variable {a b cY : ℝ} {P₀ P₁ : Measure ℝ} {f₀ f₁ : ℝ → ℝ} (hab : a < b)
  (hF₀_cont : ContinuousOn (cdf P₀) (Icc a b)) (hF₁_cont : ContinuousOn (cdf P₁) (Icc a b))
  (hF₀_deriv : ∀ c ∈ Ioo a b, HasDerivAt (cdf P₀) (f₀ c) c)
  (hF₁_deriv : ∀ c ∈ Ioo a b, HasDerivAt (cdf P₁) (f₁ c) c)
  (hf₀_cont : ContinuousOn f₀ (Ioo a b)) (hf₁_cont : ContinuousOn f₁ (Ioo a b))
  (hf₀_pos : ∀ c ∈ Ioo a b, 0 < f₀ c) (hmlr : StrictMonoOn (likelihoodRatio f₀ f₁) (Ioo a b))
  (hLa : ∃ La : EReal, Tendsto (fun c ↦ (likelihoodRatio f₀ f₁ c : EReal)) (𝓝[>] a) (𝓝 La) ∧ La < 1)
  (hLb : ∃ Lb : EReal, Tendsto (fun c ↦ (likelihoodRatio f₀ f₁ c : EReal)) (𝓝[<] b) (𝓝 Lb) ∧ 1 < Lb)
include hab hF₀_cont hF₁_cont hF₀_deriv hF₁_deriv hf₀_cont hf₁_cont hf₀_pos hmlr hLa hLb
/-- **Proposition 5.10, Part 1**: symmetric weights case. -/
theorem optimalCutoff_eq_youdenCutoff_of_symm {lam₀ lam₁ π₀ π₁ : ℝ} (hlam₀ : 0 < lam₀)
    (hlam₁ : 0 < lam₁) (hπ₀ : 0 < π₀) (hπ₁ : 0 < π₁) (hsym : lam₀ * π₀ = lam₁ * π₁) :
    optimalCutoffSet a b lam₀ lam₁ π₀ π₁ (cdf P₀) (cdf P₁) = youdenMaximizerSet a b P₀ P₁ ∧
      ∃! cY, cY ∈ Ioo a b ∧ likelihoodRatio f₀ f₁ cY = 1 ∧
        optimalCutoffSet a b lam₀ lam₁ π₀ π₁ (cdf P₀) (cdf P₁) = {cY} ∧
        youdenMaximizerSet a b P₀ P₁ = {cY} := by
  have hcpr : costPrevRatio lam₀ lam₁ π₀ π₁ = 1 := (costPrevRatio_eq_one_iff hlam₁ hπ₁).mpr hsym
  have hset_eq := optimalCutoffSet_eq_youdenMaximizerSet (a := a) (b := b) hlam₀ hπ₀ hsym P₀ P₁
  obtain ⟨⟨cY, ⟨hcY_mem, hcY_LR⟩, hcY_uniq⟩, hopt⟩ := existsUnique_optimalCutoff_of_mlr hab hlam₀
    hlam₁ hπ₀ hπ₁ hF₀_cont hF₁_cont hF₀_deriv hF₁_deriv hf₀_cont hf₁_cont hf₀_pos hmlr
    (by simpa only [hcpr, EReal.coe_one] using hLa) (by simpa only [hcpr, EReal.coe_one] using hLb)
  have hopt_set := (hopt cY hcY_mem hcY_LR).1
  exact ⟨hset_eq, cY, ⟨hcY_mem, hcpr ▸ hcY_LR, hopt_set, hset_eq ▸ hopt_set⟩,
    fun c' hc' ↦ hcY_uniq c' ⟨hc'.1, hcpr.symm ▸ hc'.2.1⟩⟩
/-- **Proposition 5.10, Part 2 (`\label{prop:youden-relationship}`, `\eqref{eq:youden-expansion}`)**
around `cY` in `δ = log τ` and `Filter.comap` weight form. -/
theorem optimalCutoff_sub_youdenCutoff_isLittleO (hcY : cY ∈ youdenMaximizerSet a b P₀ P₁)
    (hg_reg : ContDiffAt ℝ 1 (logLikelihoodRatio f₀ f₁) cY)
    (hg_slope : deriv (logLikelihoodRatio f₀ f₁) cY ≠ 0) :
    let logRatio := fun w : ℝ × ℝ × ℝ × ℝ ↦ Real.log (costPrevRatio w.1 w.2.1 w.2.2.1 w.2.2.2)
    ∃ cStar : ℝ → ℝ, cStar 0 = cY ∧
      (∀ᶠ δ in 𝓝 0, cStar δ ∈ Ioo a b ∧ likelihoodRatio f₀ f₁ (cStar δ) = Real.exp δ ∧
        ∀ lam₀ > 0, ∀ lam₁ > 0, ∀ π₀ > 0, ∀ π₁ > 0,
          Real.log (costPrevRatio lam₀ lam₁ π₀ π₁) = δ →
            optimalCutoffSet a b lam₀ lam₁ π₀ π₁ (cdf P₀) (cdf P₁) = {cStar δ}) ∧
      ((fun δ : ℝ ↦ cStar δ - cY - δ / deriv (logLikelihoodRatio f₀ f₁) cY) =o[𝓝 0] fun δ : ℝ ↦ δ) ∧
      ((fun w ↦ cStar (logRatio w) - cY - logRatio w / deriv (logLikelihoodRatio f₀ f₁) cY)
        =o[Filter.comap logRatio (𝓝 0)] logRatio) := by
  intro logRatio
  obtain ⟨⟨cY₀, ⟨hcY₀_mem, hcY₀_LR⟩, _⟩, hyouden⟩ := existsUnique_youdenCutoff_of_mlr hab
    hF₀_cont hF₁_cont hF₀_deriv hF₁_deriv hf₀_cont hf₁_cont hf₀_pos hmlr hLa hLb
  have hcY_eq : cY₀ = cY := (mem_singleton_iff.mp ((hyouden cY₀ hcY₀_mem hcY₀_LR).1 ▸ hcY)).symm
  have hcY_mem : cY ∈ Ioo a b := hcY_eq ▸ hcY₀_mem
  have hcY_LR : likelihoodRatio f₀ f₁ cY = 1 := hcY_eq ▸ hcY₀_LR
  obtain ⟨La, hLa_tend, hLa_lt⟩ := hLa; obtain ⟨Lb, hLb_tend, hLb_gt⟩ := hLb
  have hexp_tend : Tendsto (fun δ : ℝ ↦ (Real.exp δ : EReal)) (𝓝 0) (𝓝 (1 : EReal)) := by
    simpa only [Real.exp_zero, EReal.coe_one] using
      EReal.tendsto_coe.mpr (Real.continuous_exp.tendsto 0)
  let POpt (δ c : ℝ) : Prop := c ∈ Ioo a b ∧ likelihoodRatio f₀ f₁ c = Real.exp δ ∧
    ∀ lam₀ > 0, ∀ lam₁ > 0, ∀ π₀ > 0, ∀ π₁ > 0, Real.log (costPrevRatio lam₀ lam₁ π₀ π₁) = δ →
      optimalCutoffSet a b lam₀ lam₁ π₀ π₁ (cdf P₀) (cdf P₁) = {c}
  have hex_ev : ∀ᶠ δ : ℝ in 𝓝 0, ∃ c, POpt δ c := by
    filter_upwards [(hexp_tend.eventually (Ioi_mem_nhds hLa_lt)).and
      (hexp_tend.eventually (Iio_mem_nhds hLb_gt))] with δ ⟨hδ_lo, hδ_hi⟩
    have hcpr_exp : costPrevRatio (Real.exp δ) 1 1 1 = Real.exp δ := by simp [costPrevRatio_apply]
    obtain ⟨⟨c, ⟨hc_mem, hc_LR⟩, _⟩, _⟩ := existsUnique_optimalCutoff_of_mlr hab (Real.exp_pos δ)
      zero_lt_one zero_lt_one zero_lt_one hF₀_cont hF₁_cont hF₀_deriv hF₁_deriv hf₀_cont hf₁_cont
      hf₀_pos hmlr ⟨La, hLa_tend, hcpr_exp.symm ▸ hδ_lo⟩ ⟨Lb, hLb_tend, hcpr_exp.symm ▸ hδ_hi⟩
    rw [hcpr_exp] at hc_LR
    refine ⟨c, hc_mem, hc_LR, fun lam₀ hlam₀ lam₁ hlam₁ π₀ hπ₀ π₁ hπ₁ hlog ↦ ?_⟩
    have hcpr_w : costPrevRatio lam₀ lam₁ π₀ π₁ = Real.exp δ := by
      rw [← hlog, Real.exp_log (costPrevRatio_pos hlam₀ hlam₁ hπ₀ hπ₁)]
    exact ((existsUnique_optimalCutoff_of_mlr hab hlam₀ hlam₁ hπ₀ hπ₁ hF₀_cont hF₁_cont hF₀_deriv
      hF₁_deriv hf₀_cont hf₁_cont hf₀_pos hmlr ⟨La, hLa_tend, hcpr_w.symm ▸ hδ_lo⟩
      ⟨Lb, hLb_tend, hcpr_w.symm ▸ hδ_hi⟩).2 c hc_mem (hcpr_w.symm ▸ hc_LR)).1
  classical
  let cStar : ℝ → ℝ := fun δ ↦ if h : ∃ c, POpt δ c then h.choose else cY
  have hcStar_ev : ∀ᶠ δ in 𝓝 0, POpt δ (cStar δ) := hex_ev.mono fun δ hδ ↦ by
    dsimp only [cStar]; split_ifs; exact hδ.choose_spec
  have hcStar_zero : cStar 0 = cY := by
    obtain ⟨hc0_mem, hc0_LR, _⟩ := hcStar_ev.self_of_nhds; rw [Real.exp_zero] at hc0_LR
    exact hmlr.injOn hc0_mem hcY_mem (hc0_LR.trans hcY_LR.symm)
  have hcStar_cont : ContinuousAt cStar 0 := by
    rw [ContinuousAt, hcStar_zero, Metric.tendsto_nhds]; intro ε hε
    let r := min (ε / 2) (min ((cY - a) / 2) ((b - cY) / 2))
    have hr0 : 0 < r := lt_min (half_pos hε)
      (lt_min (half_pos (sub_pos.mpr hcY_mem.1)) (half_pos (sub_pos.mpr hcY_mem.2)))
    have hr_lt : r < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have hr_lo : r ≤ (cY - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hr_hi : r ≤ (b - cY) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hlo : cY - r ∈ Ioo a b := ⟨by linarith [hcY_mem.1], by linarith [hcY_mem.2]⟩
    have hhi : cY + r ∈ Ioo a b := ⟨by linarith [hcY_mem.1], by linarith [hcY_mem.2]⟩
    filter_upwards [hcStar_ev, (Real.continuous_exp.tendsto 0).eventually (Ioo_mem_nhds
      (by simpa only [Real.exp_zero] using hcY_LR ▸ hmlr hlo hcY_mem (by linarith))
      (by simpa only [Real.exp_zero] using hcY_LR ▸ hmlr hcY_mem hhi (by linarith)))]
      with δ ⟨hmem, hLR_δ, _⟩ ⟨hgt, hlt⟩
    rw [← hLR_δ] at hgt hlt; rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [(hmlr.lt_iff_lt hlo hmem).mp hgt],
      by linarith [(hmlr.lt_iff_lt hmem hhi).mp hlt]⟩
  have hfg : ∀ᶠ δ in 𝓝 (0 : ℝ), logLikelihoodRatio f₀ f₁ (cStar δ) = δ :=
    hcStar_ev.mono fun δ ⟨_, hLR_δ, _⟩ ↦ by
      rw [logLikelihoodRatio_apply, ← likelihoodRatio_apply, hLR_δ, Real.log_exp]
  have hcStar_deriv : HasDerivAt cStar (deriv (logLikelihoodRatio f₀ f₁) cY)⁻¹ 0 :=
    HasDerivAt.of_local_left_inverse hcStar_cont
      (hcStar_zero.symm ▸ (hg_reg.differentiableAt one_ne_zero).hasDerivAt) hg_slope hfg
  have ho : (fun δ : ℝ ↦ cStar δ - cY - δ / deriv (logLikelihoodRatio f₀ f₁) cY) =o[𝓝 0]
      fun δ : ℝ ↦ δ := by
    simpa only [hcStar_zero, sub_zero, smul_eq_mul, div_eq_mul_inv] using
      hasDerivAt_iff_isLittleO.mp hcStar_deriv
  exact ⟨cStar, hcStar_zero, hcStar_ev, ho, ho.comp_tendsto Filter.tendsto_comap⟩
/-- **Proposition 5.10, Part 2 (Arbitrary Selector Form, `\eqref{eq:youden-expansion}`)**. -/
theorem optimalCutoff_sub_youdenCutoff_isLittleO_weights (hcY : cY ∈ youdenMaximizerSet a b P₀ P₁)
    (hg_reg : ContDiffAt ℝ 1 (logLikelihoodRatio f₀ f₁) cY)
    (hg_slope : deriv (logLikelihoodRatio f₀ f₁) cY ≠ 0) :
    let logRatio := fun w : ℝ × ℝ × ℝ × ℝ ↦ Real.log (costPrevRatio w.1 w.2.1 w.2.2.1 w.2.2.2)
    let posWeights : Set (ℝ × ℝ × ℝ × ℝ) := {w | 0 < w.1 ∧ 0 < w.2.1 ∧ 0 < w.2.2.1 ∧ 0 < w.2.2.2}
    let l := Filter.comap logRatio (𝓝 0) ⊓ 𝓟 posWeights
    (Filter.comap logRatio (𝓝[≠] 0) ⊓ 𝓟 posWeights).NeBot ∧
      (∀ᶠ w in l, (optimalCutoffSet a b w.1 w.2.1 w.2.2.1 w.2.2.2 (cdf P₀) (cdf P₁)).Nonempty) ∧
      ∀ cOpt : ℝ → ℝ → ℝ → ℝ → ℝ,
        (∀ᶠ w in l, cOpt w.1 w.2.1 w.2.2.1 w.2.2.2 ∈
          optimalCutoffSet a b w.1 w.2.1 w.2.2.1 w.2.2.2 (cdf P₀) (cdf P₁)) →
        (fun w : ℝ × ℝ × ℝ × ℝ ↦ cOpt w.1 w.2.1 w.2.2.1 w.2.2.2 - cY -
          logRatio w / deriv (logLikelihoodRatio f₀ f₁) cY) =o[l] logRatio := by
  intro logRatio posWeights l
  have hneBot : (Filter.comap logRatio (𝓝[≠] 0) ⊓ 𝓟 posWeights).NeBot := by
    let emb : ℝ → ℝ × ℝ × ℝ × ℝ := fun δ ↦ (Real.exp δ, 1, 1, 1)
    refine Filter.NeBot.mono (f := Filter.map emb (𝓝[≠] 0)) Filter.map_neBot (le_inf ?_ ?_)
    · have hid : logRatio ∘ emb = id := by ext δ; simp [logRatio, emb, costPrevRatio_apply]
      rw [Filter.map_le_iff_le_comap, Filter.comap_comap, hid, Filter.comap_id]
    · rw [Filter.le_principal_iff, Filter.mem_map]
      exact Filter.mem_of_superset Filter.univ_mem fun δ _ ↦
        ⟨Real.exp_pos δ, zero_lt_one, zero_lt_one, zero_lt_one⟩
  obtain ⟨cStar, _, hcStar_ev, _, ho_comap⟩ := optimalCutoff_sub_youdenCutoff_isLittleO hab
    hF₀_cont hF₁_cont hF₀_deriv hF₁_deriv hf₀_cont hf₁_cont hf₀_pos hmlr hLa hLb hcY hg_reg hg_slope
  have hev_l : ∀ᶠ w in l,
      optimalCutoffSet a b w.1 w.2.1 w.2.2.1 w.2.2.2 (cdf P₀) (cdf P₁) = {cStar (logRatio w)} :=
    Filter.eventually_inf_principal.mpr
      (((hcStar_ev.mono fun _ h ↦ h.2.2).comap logRatio).mono fun w hw hpos ↦
        hw w.1 hpos.1 w.2.1 hpos.2.1 w.2.2.1 hpos.2.2.1 w.2.2.2 hpos.2.2.2 rfl)
  refine ⟨hneBot, hev_l.mono fun w hw ↦ hw ▸ singleton_nonempty _, fun cOpt hcOpt ↦ ?_⟩
  refine (ho_comap.mono inf_le_left).congr' ?_ EventuallyEq.rfl
  filter_upwards [hev_l, hcOpt] with w hw hmem
  rw [show cOpt w.1 w.2.1 w.2.2.1 w.2.2.2 = cStar (logRatio w) by
    simpa only [hw, mem_singleton_iff] using hmem]
end YoudenExpansion

/-! ### 2. Consistency and Asymptotic Normality of the Cutoff Estimator (Section 5.7) -/
private lemma tendsto_sqrt_natCast_atTop : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
/-- Equivalence of `\eqref{eq:V-general}`/`\eqref{eq:gradient-cstar}` and `\eqref{eq:variance}`. -/
theorem dotProduct_neg_inv_smul_eq_asymptoticCutoffVariance {ι : Type*} [Fintype ι]
    (gradPhi : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) (slopePhi : ℝ) :
    ((-slopePhi⁻¹ • gradPhi).ofLp ⬝ᵥ Sigma.mulVec (-slopePhi⁻¹ • gradPhi).ofLp) =
      asymptoticCutoffVariance gradPhi Sigma slopePhi := by
  rw [asymptoticCutoffVariance_apply]
  simp only [ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    div_eq_mul_inv]; ring
section CutoffAsymptotics
variable {ι : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {θHat : (n : ℕ) → Ω n → EuclideanSpace ℝ ι} {θStar gradCStar : EuclideanSpace ℝ ι}
  {Z : Ω' → EuclideanSpace ℝ ι} {cBranch : EuclideanSpace ℝ ι → ℝ} {cStar₀ : ℝ}
private lemma aemeasurable_of_tendstoInDistribution_sqrt_smul [Finite ι]
    (hθHat : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θHat n ω - θStar)) atTop Z P P')
    {n : ℕ} (hn : 1 ≤ n) : AEMeasurable (θHat n) (P n) := by
  cases nonempty_fintype ι
  have hrn_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
  have hrec : θHat n = fun ω ↦ (√(n : ℝ))⁻¹ • (√(n : ℝ) • (θHat n ω - θStar)) + θStar := by
    ext ω i; simp [smul_smul, inv_mul_cancel₀ hrn_ne]
  rw [hrec]; exact ((measurable_const_smul (√(n : ℝ))⁻¹).comp_aemeasurable
    (hθHat.forall_aemeasurable n)).add_const θStar
/-- Consistency in probability of `cBranch (θHat n ω)` under $\sqrt{n}$-convergence of `θHat`. -/
theorem tendsto_measureReal_cutoff_sub_ge [Finite ι] (hc_cont : ContinuousAt cBranch θStar)
    (hc_self : cBranch θStar = cStar₀)
    (hθHat : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θHat n ω - θStar)) atTop Z P P')
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | ε ≤ |cBranch (θHat n ω) - cStar₀|}) atTop (𝓝 0) := by
  cases nonempty_fintype ι; obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hc_cont ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
    (tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul tendsto_sqrt_natCast_atTop
      hθHat hδ_pos)
  simp only [mem_ofPred_eq] at hω ⊢; by_contra! hlt
  have hlt_c := hδ (by rwa [dist_eq_norm]); rw [Real.dist_eq, hc_self] at hlt_c
  exact not_lt_of_ge hω hlt_c
/-- `IsLittleOP` form of plug-in cutoff consistency: `cBranch (θHat n ω) - cStar₀ = o_p(1)`. -/
theorem isLittleOP_cutoff_sub [Finite ι] (hc_cont : ContinuousAt cBranch θStar)
    (hc_self : cBranch θStar = cStar₀)
    (hθHat : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θHat n ω - θStar)) atTop Z P P') :
    IsLittleOP P (fun n ω ↦ cBranch (θHat n ω) - cStar₀) (fun _ ↦ 1) :=
  isLittleOP_iff.mpr fun _ hδ ↦ by
    simpa only [Real.norm_eq_abs, div_one] using
      tendsto_measureReal_cutoff_sub_ge hc_cont hc_self hθHat hδ
/-- **Theorem 5.12 Stochastic-Order Taylor Remainder Step** (`main.tex` lines 1591–1630). -/
theorem isLittleOP_cutoff_taylor_remainder [Fintype ι] (hc_self : cBranch θStar = cStar₀)
    (hc_fderiv : HasFDerivAt cBranch (innerSL ℝ gradCStar) θStar)
    (hθHat : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θHat n ω - θStar)) atTop Z P P') :
    IsLittleOP P (fun n ω ↦ cBranch (θHat n ω) - cStar₀ - ⟪gradCStar, θHat n ω - θStar⟫)
      (fun n ↦ (√(n : ℝ))⁻¹) := by
  let ell : EuclideanSpace ℝ ι → ℝ := fun θ ↦ cBranch θ - cStar₀ - ⟪gradCStar, θ - θStar⟫
  have hr_pos : ∀ᶠ n : ℕ in atTop, 0 < √(n : ℝ) :=
    (eventually_ge_atTop 1).mono fun n hn ↦ Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hbig : IsBigOP P (fun n ω ↦ ‖θHat n ω - θStar‖) (fun n ↦ (√(n : ℝ))⁻¹) :=
    isBigOP_norm_iff.mpr (isBigOP_of_tendstoInDistribution_smul hr_pos hθHat)
  have hnorm_rem : IsLittleOP P (fun n ω ↦ ell (θHat n ω) / ‖θHat n ω - θStar‖) (fun _ ↦ 1) := by
    rw [isLittleOP_iff]; intro η hη
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.eventually_nhds_iff.mp (hc_fderiv.isLittleO.bound (half_pos hη))
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
      (tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul tendsto_sqrt_natCast_atTop
        hθHat hδ_pos)
    simp only [mem_ofPred_eq, div_one, Real.norm_eq_abs] at hω ⊢; by_contra! hlt
    by_cases hzero : ‖θHat n ω - θStar‖ = 0
    · rw [hzero, div_zero, abs_zero] at hω; exact not_lt_of_ge hω hη
    · have hpos : 0 < ‖θHat n ω - θStar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
      have hbnd := hδ (by rwa [dist_eq_norm] : dist (θHat n ω) θStar < δ)
      simp only [hc_self, innerSL_apply_apply, Real.norm_eq_abs] at hbnd
      have hdiv_le : |ell (θHat n ω) / ‖θHat n ω - θStar‖| ≤ η / 2 := by
        rwa [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      linarith [half_lt_self hη]
  have hprod := hbig.mul_isLittleOP_one hnorm_rem
  refine isLittleOP_iff.mpr fun δ hδ ↦ (isLittleOP_iff.mp hprod δ hδ).congr fun n ↦ ?_
  congr 1; ext ω; simp only [mem_ofPred_eq]
  have hfact : ell (θHat n ω) = ‖θHat n ω - θStar‖ * (ell (θHat n ω) / ‖θHat n ω - θStar‖) := by
    by_cases hzero : ‖θHat n ω - θStar‖ = 0
    · simp [ell, sub_eq_zero.mp (norm_eq_zero.mp hzero), hc_self]
    · exact (mul_div_cancel₀ _ hzero).symm
  dsimp only [ell] at hfact; rw [← hfact]
/-- Asymptotic normality of a measurable cutoff branch `cBranch` differentiable at `θStar`. -/
theorem tendstoInDistribution_cutoff_branch [Fintype ι] [DecidableEq ι]
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {Sigma : Matrix ι ι ℝ} {W : Ω'' → ℝ} (hSigma : Sigma.PosSemidef) (hc_meas : Measurable cBranch)
    (hc_self : cBranch θStar = cStar₀) (hc_fderiv : HasFDerivAt cBranch (innerSL ℝ gradCStar) θStar)
    (hθHat : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θHat n ω - θStar)) atTop Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 Sigma) P')
    (hW : HasLaw W (gaussianReal 0 ⟨gradCStar.ofLp ⬝ᵥ Sigma.mulVec gradCStar.ofLp,
      hSigma.dotProduct_mulVec_nonneg gradCStar.ofLp⟩) P'') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (cBranch (θHat n ω) - cStar₀))
      atTop W P P'' := by
  let θHat' : (n : ℕ) → Ω n → EuclideanSpace ℝ ι := fun n ω ↦ if n = 0 then θStar else θHat n ω
  have hθHat'_eq : (fun (n : ℕ) ω ↦ √(n : ℝ) • (θHat' n ω - θStar)) =
      fun (n : ℕ) ω ↦ √(n : ℝ) • (θHat n ω - θStar) := by
    ext n ω i; by_cases hn : n = 0 <;> simp [θHat', hn]
  have hθHat'_meas : ∀ n, AEMeasurable (fun ω ↦ cBranch (θHat' n ω)) (P n) := fun n ↦ by
    by_cases hn : n = 0
    · simp only [θHat', hn, ↓reduceIte]; exact measurable_const.aemeasurable
    · simp only [θHat', hn, ↓reduceIte]; exact hc_meas.comp_aemeasurable
        (aemeasurable_of_tendstoInDistribution_sqrt_smul hθHat (Nat.one_le_iff_ne_zero.mpr hn))
  have hdelta := tendstoInDistribution_smul_sub_gaussianReal_of_hasFDerivAt hSigma
    tendsto_sqrt_natCast_atTop (hθHat'_eq.symm ▸ hθHat) hZ hθHat'_meas hc_fderiv hW
  have hout_eq : (fun (n : ℕ) ω ↦ √(n : ℝ) * (cBranch (θHat' n ω) - cBranch θStar)) =
      fun (n : ℕ) ω ↦ √(n : ℝ) * (cBranch (θHat n ω) - cStar₀) := by
    ext n ω; by_cases hn : n = 0 <;> simp [θHat', hn, hc_self]
  exact hout_eq ▸ hdelta
/-- **Theorem 5.12 (`\label{thm:asymptotics}`, `\eqref{eq:V-general}`, `\eqref{eq:gradient-cstar}`,
`\eqref{eq:variance}`)**: consistency, $o_p(n^{-1/2})$ expansion, and asymptotic normality. -/
theorem exists_consistent_asymptoticallyNormal_cutoff_estimator [Fintype ι] [DecidableEq ι]
    {a b lam₀ lam₁ π₀ π₁ : ℝ} {F₀ F₁ f₀ f₁ : ℝ → ℝ} {Θ : Set (EuclideanSpace ℝ ι)}
    {V : Set (ℝ × EuclideanSpace ℝ ι)} {φ : ℝ → EuclideanSpace ℝ ι → ℝ} {Sigma : Matrix ι ι ℝ}
    (hab : a < b) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hπ₀ : 0 < π₀) (hπ₁ : 0 < π₁)
    (hF₀_cont : ContinuousOn F₀ (Icc a b)) (hF₁_cont : ContinuousOn F₁ (Icc a b))
    (hF₀_deriv : ∀ c ∈ Ioo a b, HasDerivAt F₀ (f₀ c) c)
    (hF₁_deriv : ∀ c ∈ Ioo a b, HasDerivAt F₁ (f₁ c) c)
    (hf₀_cont : ContinuousOn f₀ (Ioo a b)) (hf₁_cont : ContinuousOn f₁ (Ioo a b))
    (hf₀_pos : ∀ c ∈ Ioo a b, 0 < f₀ c) (hmlr : StrictMonoOn (likelihoodRatio f₀ f₁) (Ioo a b))
    (hLa : ∃ La : EReal, Tendsto (fun c ↦ (likelihoodRatio f₀ f₁ c : EReal)) (𝓝[>] a) (𝓝 La) ∧
      La < (costPrevRatio lam₀ lam₁ π₀ π₁ : EReal))
    (hLb : ∃ Lb : EReal, Tendsto (fun c ↦ (likelihoodRatio f₀ f₁ c : EReal)) (𝓝[<] b) (𝓝 Lb) ∧
      (costPrevRatio lam₀ lam₁ π₀ π₁ : EReal) < Lb)
    (hcStar₀_opt : cStar₀ ∈ optimalCutoffSet a b lam₀ lam₁ π₀ π₁ F₀ F₁) (hΘ : IsOpen Θ)
    (hθStar : θStar ∈ Θ)
    (hφ_est : ∀ c ∈ Ioo a b, φ c θStar = estimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁ c)
    (hV : IsOpen V) (hmemV : (cStar₀, θStar) ∈ V)
    (hφ_smooth : ContDiffOn ℝ 1 (Function.uncurry φ) V)
    (hφ_slope : deriv (fun c ↦ φ c θStar) cStar₀ ≠ 0) (hSigma : Sigma.PosSemidef)
    (hθHat : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θHat n ω - θStar)) atTop Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 Sigma) P') :
    let gradCStar := -(deriv (fun c ↦ φ c θStar) cStar₀)⁻¹ • gradTheta φ cStar₀ θStar
    let V_var := asymptoticCutoffVariance (gradTheta φ cStar₀ θStar) Sigma
      (deriv (fun c ↦ φ c θStar) cStar₀)
    ∃ (U : Set (EuclideanSpace ℝ ι)) (W₀ : Set ℝ) (cBranch : EuclideanSpace ℝ ι → ℝ),
      IsOpen U ∧ U ⊆ Θ ∧ θStar ∈ U ∧ IsOpen W₀ ∧ W₀ ⊆ Ioo a b ∧ cStar₀ ∈ W₀ ∧
      Measurable cBranch ∧ ContDiffOn ℝ 1 cBranch U ∧ cBranch θStar = cStar₀ ∧
      (∀ θ ∈ U, ∀ c ∈ W₀, φ c θ = 0 ↔ c = cBranch θ) ∧
      (∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ |cBranch (θHat n ω) - cStar₀|}) atTop (𝓝 0)) ∧
      IsLittleOP P (fun n ω ↦ cBranch (θHat n ω) - cStar₀) (fun _ ↦ 1) ∧
      IsLittleOP P (fun n ω ↦ cBranch (θHat n ω) - cStar₀ - ⟪gradCStar, θHat n ω - θStar⟫)
        (fun n ↦ (√(n : ℝ))⁻¹) ∧
      (gradTheta (fun _ t ↦ cBranch t) 0 θStar = gradCStar ∧
        V_var = gradCStar.ofLp ⬝ᵥ Sigma.mulVec gradCStar.ofLp) ∧
      ∀ {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
        {W : Ω'' → ℝ},
        HasLaw W (gaussianReal 0 ⟨V_var, asymptoticCutoffVariance_nonneg _ hSigma _⟩) P'' →
        TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (cBranch (θHat n ω) - cStar₀))
          atTop W P P'' := by
  intro gradCStar V_var
  obtain ⟨⟨c₀, ⟨hc₀_mem, hc₀_LR⟩, _⟩, hopt⟩ := existsUnique_optimalCutoff_of_mlr hab hlam₀ hlam₁
    hπ₀ hπ₁ hF₀_cont hF₁_cont hF₀_deriv hF₁_deriv hf₀_cont hf₁_cont hf₀_pos hmlr hLa hLb
  have hc₀_eq : c₀ = cStar₀ :=
    (mem_singleton_iff.mp ((hopt c₀ hc₀_mem hc₀_LR).1 ▸ hcStar₀_opt)).symm
  have hcStar₀_mem : cStar₀ ∈ Ioo a b := hc₀_eq ▸ hc₀_mem
  have hφ_zero : φ cStar₀ θStar = 0 := (hφ_est cStar₀ hcStar₀_mem).trans
    ((estimatingFunction_eq_zero_iff_likelihoodRatio hlam₁ hπ₁
      (hf₀_pos cStar₀ hcStar₀_mem).ne').mpr (hc₀_eq ▸ hc₀_LR))
  obtain ⟨U, W₀, cBranch, hU_open, hU_sub, hθU, hW₀_open, hW₀_sub, hc₀W₀, hc_meas, hc_smooth,
    _, _, _, hc_self, _, hroot_iff, _, hc_fderiv, hc_grad⟩ :=
    exists_local_regular_cutoff_branch hcStar₀_mem hΘ hθStar hV hmemV hφ_zero hφ_smooth hφ_slope
  have hc_contAt := (hc_smooth.contDiffAt (hU_open.mem_nhds hθU)).continuousAt
  have hc_fderiv_star : HasFDerivAt cBranch (innerSL ℝ gradCStar) θStar := by
    simpa only [hc_self] using hc_fderiv θStar hθU
  have hV_eq : V_var = gradCStar.ofLp ⬝ᵥ Sigma.mulVec gradCStar.ofLp :=
    (dotProduct_neg_inv_smul_eq_asymptoticCutoffVariance _ _ _).symm
  exact ⟨U, W₀, cBranch, hU_open, hU_sub, hθU, hW₀_open, hW₀_sub, hc₀W₀, hc_meas, hc_smooth,
    hc_self, hroot_iff, fun ε hε ↦ tendsto_measureReal_cutoff_sub_ge hc_contAt hc_self hθHat hε,
    isLittleOP_cutoff_sub hc_contAt hc_self hθHat,
    isLittleOP_cutoff_taylor_remainder hc_self hc_fderiv_star hθHat,
    ⟨by simpa only [hc_self] using hc_grad θStar hθU, hV_eq⟩, fun hW ↦
    tendstoInDistribution_cutoff_branch hSigma hc_meas hc_self hc_fderiv_star hθHat hZ
      ((Subtype.ext hV_eq : (⟨V_var, _⟩ : ℝ≥0) = ⟨_, _⟩) ▸ hW)⟩
/-- **General Local-Root Corollary of Theorem 5.12**. -/
theorem tendstoInDistribution_local_root_cutoff_estimator [Fintype ι] [DecidableEq ι]
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {U : Set (EuclideanSpace ℝ ι)} {W₀ : Set ℝ} {φ : ℝ → EuclideanSpace ℝ ι → ℝ}
    {cTilde : (n : ℕ) → Ω n → ℝ} {Sigma : Matrix ι ι ℝ} {W : Ω'' → ℝ}
    (hU_open : IsOpen U) (hθU : θStar ∈ U) (hc_meas : Measurable cBranch)
    (hc_smooth : ContDiffOn ℝ 1 cBranch U) (hc_self : cBranch θStar = cStar₀)
    (hroot_iff : ∀ θ ∈ U, ∀ c ∈ W₀, φ c θ = 0 ↔ c = cBranch θ)
    (hc_fderiv : HasFDerivAt cBranch
      (innerSL ℝ (-(deriv (fun c ↦ φ c θStar) cStar₀)⁻¹ • gradTheta φ cStar₀ θStar)) θStar)
    (hSigma : Sigma.PosSemidef)
    (hθHat : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θHat n ω - θStar)) atTop Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 Sigma) P')
    (hcTilde_meas : ∀ n, AEMeasurable (cTilde n) (P n))
    (hcTilde_root : ∀ n ω, θHat n ω ∈ U → cTilde n ω ∈ W₀ ∧ φ (cTilde n ω) (θHat n ω) = 0)
    (hW : HasLaw W (gaussianReal 0 ⟨asymptoticCutoffVariance (gradTheta φ cStar₀ θStar) Sigma
      (deriv (fun c ↦ φ c θStar) cStar₀), asymptoticCutoffVariance_nonneg _ hSigma _⟩) P'') :
    let gradCStar := -(deriv (fun c ↦ φ c θStar) cStar₀)⁻¹ • gradTheta φ cStar₀ θStar
    (∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ |cTilde n ω - cStar₀|}) atTop (𝓝 0)) ∧
      IsLittleOP P (fun n ω ↦ cTilde n ω - cStar₀) (fun _ ↦ 1) ∧
      IsLittleOP P (fun n ω ↦ cTilde n ω - cStar₀ - ⟪gradCStar, θHat n ω - θStar⟫)
        (fun n ↦ (√(n : ℝ))⁻¹) ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (cTilde n ω - cStar₀)) atTop W P P'' := by
  intro gradCStar; obtain ⟨δU, hδU_pos, hδU_sub⟩ := Metric.isOpen_iff.mp hU_open θStar hθU
  have heq_on_U : ∀ n ω, ‖θHat n ω - θStar‖ < δU → cTilde n ω = cBranch (θHat n ω) := fun n ω hlt ↦
    have hmemU : θHat n ω ∈ U := hδU_sub (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))
    (hroot_iff (θHat n ω) hmemU (cTilde n ω) (hcTilde_root n ω hmemU).1).mp
      (hcTilde_root n ω hmemU).2
  have hθ_ball := tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul
    tendsto_sqrt_natCast_atTop hθHat hδU_pos
  have htrans : ∀ {A B : (n : ℕ) → Set (Ω n)},
      (∀ n ω, ‖θHat n ω - θStar‖ < δU → (ω ∈ A n ↔ ω ∈ B n)) →
      Tendsto (fun n ↦ (P n).real (B n)) atTop (𝓝 0) →
      Tendsto (fun n ↦ (P n).real (A n)) atTop (𝓝 0) := by
    intro A B hiff hB
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (by simpa using hB.add hθ_ball)
    refine (measureReal_mono (μ := P n) fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
    by_cases hge : δU ≤ ‖θHat n ω - θStar‖
    · exact Or.inr hge
    · exact Or.inl ((hiff n ω (not_le.mp hge)).mp hω)
  have hc_contAt := (hc_smooth.contDiffAt (hU_open.mem_nhds hθU)).continuousAt
  have hcons : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ |cTilde n ω - cStar₀|}) atTop (𝓝 0) :=
    fun ε hε ↦ htrans (fun n ω hlt ↦ by simp only [mem_ofPred_eq, heq_on_U n ω hlt])
      (tendsto_measureReal_cutoff_sub_ge (P := P) hc_contAt hc_self hθHat hε)
  have hrem : IsLittleOP P (fun n ω ↦ cTilde n ω - cStar₀ - ⟪gradCStar, θHat n ω - θStar⟫)
      (fun n ↦ (√(n : ℝ))⁻¹) := isLittleOP_iff.mpr fun η hη ↦ htrans
    (fun n ω hlt ↦ by simp only [mem_ofPred_eq, heq_on_U n ω hlt])
    (isLittleOP_iff.mp
      (isLittleOP_cutoff_taylor_remainder (gradCStar := gradCStar) hc_self hc_fderiv hθHat) η hη)
  have hnn_eq : (⟨asymptoticCutoffVariance (gradTheta φ cStar₀ θStar) Sigma
      (deriv (fun c ↦ φ c θStar) cStar₀), asymptoticCutoffVariance_nonneg _ hSigma _⟩ : ℝ≥0) =
      ⟨gradCStar.ofLp ⬝ᵥ Sigma.mulVec gradCStar.ofLp,
        hSigma.dotProduct_mulVec_nonneg gradCStar.ofLp⟩ :=
    Subtype.ext (dotProduct_neg_inv_smul_eq_asymptoticCutoffVariance _ _ _).symm
  refine ⟨hcons, isLittleOP_iff.mpr fun δ hδ ↦ by
      simpa only [Real.norm_eq_abs, div_one] using hcons δ hδ, hrem,
    tendstoInDistribution_of_tendsto_measure_dist_ge
      (tendstoInDistribution_cutoff_branch hSigma hc_meas hc_self hc_fderiv hθHat hZ (hnn_eq ▸ hW))
      (fun (n : ℕ) ↦ (measurable_const_mul (√(n : ℝ))).comp_aemeasurable
        ((hcTilde_meas n).sub_const cStar₀)) fun ε hε ↦
        squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_) hθ_ball⟩
  simp only [mem_ofPred_eq] at hω ⊢; by_contra! hlt
  rw [heq_on_U n ω hlt, dist_self] at hω; exact not_lt_of_ge hω hε
end CutoffAsymptotics

/-! ### 3. Plug-in Variance Estimator and Wald Confidence Interval (Section 5.8) -/
/-- Plug-in asymptotic cutoff variance estimator (`\eqref{eq:V-hat}`). -/
def plugInCutoffVariance {ι : Type*} [Fintype ι] (φ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (c : ℝ) (θ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) : ℝ :=
  asymptoticCutoffVariance (gradTheta φ c θ) Sigma (deriv (fun x ↦ φ x θ) c)
/-- Unfolding formula for `plugInCutoffVariance`. -/
theorem plugInCutoffVariance_def {ι : Type*} [Fintype ι]
    (φ : ℝ → EuclideanSpace ℝ ι → ℝ) (c : ℝ) (θ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) :
    plugInCutoffVariance φ c θ Sigma =
      asymptoticCutoffVariance (gradTheta φ c θ) Sigma (deriv (fun x ↦ φ x θ) c) := by rfl
@[simp, grind =]
theorem plugInCutoffVariance_apply {ι : Type*} [Fintype ι]
    (φ : ℝ → EuclideanSpace ℝ ι → ℝ) (c : ℝ) (θ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) :
    plugInCutoffVariance φ c θ Sigma =
      ((gradTheta φ c θ).ofLp ⬝ᵥ Sigma.mulVec (gradTheta φ c θ).ofLp) /
        (deriv (fun x ↦ φ x θ) c) ^ 2 := by
  rw [plugInCutoffVariance_def, asymptoticCutoffVariance_apply]
section ScalarWaldInference
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
private lemma tendsto_measureReal_sqrt_sub_ge {vHat : (n : ℕ) → Ω n → ℝ} {V : ℝ}
    (hvHat_cons : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ |vHat n ω - V|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | ε ≤ |√(vHat n ω) - √V|}) atTop (𝓝 0) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp Real.continuous_sqrt.continuousAt ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
    (hvHat_cons δ hδ_pos)
  simp only [mem_ofPred_eq] at hω ⊢; by_contra! hlt
  have hlt_s := hδ (by rwa [Real.dist_eq]); rw [Real.dist_eq] at hlt_s; exact not_lt_of_ge hω hlt_s
/-- **Studentized Cutoff Asymptotic Normality (Section 5.8)**. -/
theorem tendstoInDistribution_studentized_cutoff
    {Ω' Ω'' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {cHat vHat : (n : ℕ) → Ω n → ℝ} {cStar₀ V : ℝ} {Z : Ω' → ℝ} {W : Ω'' → ℝ} (hV : 0 < V)
    (hcHat : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (cHat n ω - cStar₀)) atTop Z P P')
    (hZ : HasLaw Z (gaussianReal 0 ⟨V, hV.le⟩) P') (hW : HasLaw W (gaussianReal 0 1) P'')
    (hvHat_meas : ∀ n, AEMeasurable (vHat n) (P n))
    (hvHat_cons : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ |vHat n ω - V|}) atTop (𝓝 0)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (cHat n ω - cStar₀) / √(vHat n ω))
      atTop W P P'' := by
  have hv_sq : (⟨V, hV.le⟩ : ℝ≥0) = ⟨(√V) ^ 2, sq_nonneg (√V)⟩ :=
    Subtype.ext (Real.sq_sqrt hV.le).symm
  exact tendstoInDistribution_div_gaussianReal_std (Real.sqrt_pos.mpr hV) hcHat (hv_sq ▸ hZ) hW
    (fun n ↦ Real.continuous_sqrt.measurable.comp_aemeasurable (hvHat_meas n))
    (fun _ hε ↦ tendsto_measureReal_sqrt_sub_ge hvHat_cons hε)
/-- **Asymptotic $(1 - \alpha)$ Coverage of the Wald Confidence Interval (`\eqref{eq:ci}`)**. -/
theorem tendsto_waldConfidenceInterval_coverage
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {cHat vHat : (n : ℕ) → Ω n → ℝ} {cStar₀ V α : ℝ} {Z : Ω' → ℝ} (hV : 0 < V)
    (hcHat : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (cHat n ω - cStar₀)) atTop Z P P')
    (hZ : HasLaw Z (gaussianReal 0 ⟨V, hV.le⟩) P')
    (hvHat_cons : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ |vHat n ω - V|}) atTop (𝓝 0))
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ (P n).real {ω | cStar₀ ∈ waldConfidenceInterval (cHat n ω) (vHat n ω)
      ((gaussianReal 0 1).quantile (1 - α / 2)) n}) atTop (𝓝 (1 - α)) := by
  let zCrit := (gaussianReal 0 1).quantile (1 - α / 2); let v : ℝ≥0 := ⟨V, hV.le⟩
  have h1_ne : (1 : ℝ≥0) ≠ 0 := one_ne_zero; have hv_ne : v ≠ 0 := NNReal.coe_ne_zero.mp hV.ne'
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal h1_ne
  have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv_ne
  have hcdf_zCrit : cdf (gaussianReal 0 1) zCrit = 1 - α / 2 :=
    Measure.cdf_quantile_of_noAtoms (gaussianReal 0 1) (by linarith [hα.2]) (by linarith [hα.1])
  have hzCrit_pos : 0 < zCrit := by
    apply (TauCeti.Probability.strictMono_cdf_gaussianReal 0 h1_ne).lt_iff_lt.mp
    rw [TauCeti.Probability.cdf_gaussianReal_self 0 h1_ne, hcdf_zCrit]; linarith [hα.2]
  have hsqrtV_pos : 0 < √V := Real.sqrt_pos.mpr hV
  have hbox_tend : ∀ {b : ℝ}, 0 ≤ b →
      Tendsto (fun n ↦ (P n).real {ω | |√(n : ℝ) * (cHat n ω - cStar₀)| ≤ b}) atTop
        (𝓝 (2 * cdf (gaussianReal 0 1) (b / √V) - 1)) := fun {b} hb ↦ by
    have hfront : (P'.map Z) (frontier (Icc (-b) b)) = 0 := by
      rw [hZ.map_eq]
      have hsub : frontier (Icc (-b) b) ⊆ ({-b} : Set ℝ) ∪ {b} := fun x hx ↦ by
        rw [frontier, isClosed_Icc.closure_eq, interior_Icc, Set.mem_sdiff, mem_Icc, mem_Ioo] at hx
        simp only [mem_union, mem_singleton_iff]; by_contra! hne
        exact hx.2 ⟨lt_of_le_of_ne hx.1.1 hne.1.symm, lt_of_le_of_ne hx.1.2 hne.2⟩
      exact measure_mono_null hsub (measure_union_null (measure_singleton _) (measure_singleton _))
    have hpm := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hcHat.tendsto
      (by simpa only [ProbabilityMeasure.coeFn_mk, ENNReal.toNNReal_eq_zero_iff,
        or_iff_left (measure_ne_top (P'.map Z) _)] using hfront)
    have hreal : Tendsto
        (fun n ↦ ((P n).map (fun ω ↦ √(n : ℝ) * (cHat n ω - cStar₀))).real (Icc (-b) b))
        atTop (𝓝 ((P'.map Z).real (Icc (-b) b))) := NNReal.tendsto_coe.mpr hpm
    have hlim_eq : (P'.map Z).real (Icc (-b) b) = 2 * cdf (gaussianReal 0 1) (b / √V) - 1 := by
      rw [hZ.map_eq, TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 hv_ne
        (by linarith : -b ≤ b) Ioo_subset_Icc_self Subset.rfl]
      change cdf (gaussianReal 0 1) ((b - 0) / √V) - cdf (gaussianReal 0 1) ((-b - 0) / √V) = _
      rw [sub_zero, sub_zero, neg_div, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]; ring
    rw [← hlim_eq]; refine hreal.congr fun n ↦ ?_
    simp only [Measure.real,
      Measure.map_apply_of_aemeasurable (hcHat.forall_aemeasurable n) isClosed_Icc.measurableSet]
    congr 2; ext ω; exact abs_le.symm
  rw [Metric.tendsto_nhds]; intro ε hε
  have hcdf_cont : Continuous fun u : ℝ ↦ 2 * cdf (gaussianReal 0 1) u - 1 :=
    ((Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)).const_mul 2).sub continuous_const
  obtain ⟨δz, hδz_pos, hδz⟩ :=
    Metric.continuousAt_iff.mp (hcdf_cont.continuousAt (x := zCrit)) (ε / 2) (half_pos hε)
  let η := min (√V / 2) (δz * √V / (2 * zCrit))
  have hη_pos : 0 < η := lt_min (half_pos hsqrtV_pos) (by positivity)
  have hη_lt_V : η < √V := (min_le_left _ _).trans_lt (half_lt_self hsqrtV_pos)
  let bLo := zCrit * (√V - η); let bHi := zCrit * (√V + η)
  have hshift_lt : zCrit * η / √V < δz := ((div_le_iff₀ hsqrtV_pos).mpr
    ((mul_le_mul_of_nonneg_left (min_le_right _ _) hzCrit_pos.le).trans_eq
      (by field_simp [hzCrit_pos.ne']))).trans_lt (half_lt_self hδz_pos)
  have hLo_val : 1 - α - ε / 2 < 2 * cdf (gaussianReal 0 1) (bLo / √V) - 1 := by
    have hb := hδz (x := bLo / √V) ((Real.dist_eq _ _).trans_lt (by
      rw [show bLo / √V - zCrit = -(zCrit * η / √V) by dsimp [bLo]; field_simp; ring,
        abs_neg, abs_of_pos (by positivity)]; exact hshift_lt))
    rw [Real.dist_eq, hcdf_zCrit] at hb; linarith [(abs_lt.mp hb).1]
  have hHi_val : 2 * cdf (gaussianReal 0 1) (bHi / √V) - 1 < 1 - α + ε / 2 := by
    have hb := hδz (x := bHi / √V) ((Real.dist_eq _ _).trans_lt (by
      rw [show bHi / √V - zCrit = zCrit * η / √V by dsimp [bHi]; field_simp; ring,
        abs_of_pos (by positivity)]; exact hshift_lt))
    rw [Real.dist_eq, hcdf_zCrit] at hb; linarith [(abs_lt.mp hb).2]
  filter_upwards [eventually_ge_atTop 1,
    (hbox_tend (mul_nonneg hzCrit_pos.le (sub_pos.mpr hη_lt_V).le)).eventually
      (Ioi_mem_nhds (by linarith : 1 - α - 3 * ε / 4 < 2 * cdf (gaussianReal 0 1) (bLo / √V) - 1)),
    (hbox_tend (mul_nonneg hzCrit_pos.le (by linarith))).eventually
      (Iio_mem_nhds (by linarith : 2 * cdf (gaussianReal 0 1) (bHi / √V) - 1 < 1 - α + 3 * ε / 4)),
    (tendsto_measureReal_sqrt_sub_ge hvHat_cons hη_pos).eventually
      (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 4))] with n hn hlo hhi hs
  have hrn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  let En : Set (Ω n) := {ω | cStar₀ ∈ waldConfidenceInterval (cHat n ω) (vHat n ω) zCrit n}
  let Bn : Set (Ω n) := {ω | η ≤ |√(vHat n ω) - √V|}
  have hEn_iff : ∀ ω, ω ∈ En ↔ |cHat n ω - cStar₀| ≤ zCrit * √(vHat n ω / (n : ℝ)) := fun ω ↦ by
    simp only [En, mem_ofPred_eq, mem_waldConfidenceInterval_iff, abs_le]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hsub_hi : En ⊆ {ω | |√(n : ℝ) * (cHat n ω - cStar₀)| ≤ bHi} ∪ Bn := fun ω hω ↦ by
    by_cases hB : η ≤ |√(vHat n ω) - √V|
    · exact Or.inr hB
    · left; have h_le_hi : √(vHat n ω) ≤ √V + η := by linarith [(abs_lt.mp (not_le.mp hB)).2]
      have hw := (hEn_iff ω).mp hω; rw [Real.sqrt_div' _ (Nat.cast_nonneg n)] at hw
      simp only [mem_ofPred_eq, abs_mul, abs_of_pos hrn_pos, bHi]
      exact ((mul_le_mul_of_nonneg_left hw hrn_pos.le).trans_eq
        (by field_simp [hrn_pos.ne'])).trans (mul_le_mul_of_nonneg_left h_le_hi hzCrit_pos.le)
  have hsub_lo : {ω | |√(n : ℝ) * (cHat n ω - cStar₀)| ≤ bLo} ⊆ En ∪ Bn := fun ω hω ↦ by
    by_cases hB : η ≤ |√(vHat n ω) - √V|
    · exact Or.inr hB
    · left; have h_ge_lo : √V - η ≤ √(vHat n ω) := by linarith [(abs_lt.mp (not_le.mp hB)).1]
      rw [hEn_iff, Real.sqrt_div' _ (Nat.cast_nonneg n)]
      simp only [mem_ofPred_eq, abs_mul, abs_of_pos hrn_pos, bLo] at hω
      exact ((le_div_iff₀' hrn_pos).mpr
        (hω.trans (mul_le_mul_of_nonneg_left h_ge_lo hzCrit_pos.le))).trans_eq (mul_div_assoc _ _ _)
  have h1 := (measureReal_mono (μ := P n) hsub_hi).trans (measureReal_union_le _ _)
  have h2 := (measureReal_mono (μ := P n) hsub_lo).trans (measureReal_union_le _ _)
  have hlo' : 1 - α - 3 * ε / 4 < (P n).real {ω | |√(n : ℝ) * (cHat n ω - cStar₀)| ≤ bLo} := hlo
  have hhi' : (P n).real {ω | |√(n : ℝ) * (cHat n ω - cStar₀)| ≤ bHi} < 1 - α + 3 * ε / 4 := hhi
  have hs' : (P n).real Bn < ε / 4 := hs
  change dist ((P n).real En) (1 - α) < ε; rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩
end ScalarWaldInference
section PlugInWaldInference
variable {ι : Type*} [Fintype ι] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
private lemma continuous_quad_numerator :
    Continuous fun q : EuclideanSpace ℝ ι × (ι → ι → ℝ) × ℝ ↦
      q.1.ofLp ⬝ᵥ (Matrix.of q.2.1).mulVec q.1.ofLp := by
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
  refine continuous_finsetSum Finset.univ fun i _ ↦
    ((PiLp.continuous_apply 2 _ i).comp continuous_fst).mul
      (continuous_finsetSum Finset.univ fun j _ ↦
        (((continuous_apply j).comp ((continuous_apply i).comp
          (continuous_fst.comp continuous_snd))).mul
          ((PiLp.continuous_apply 2 _ j).comp continuous_fst)))
private lemma asymptoticCutoffVariance_tuple_eq :
    (fun q : EuclideanSpace ℝ ι × (ι → ι → ℝ) × ℝ ↦
      asymptoticCutoffVariance q.1 (Matrix.of q.2.1) q.2.2) =
      fun q ↦ (q.1.ofLp ⬝ᵥ (Matrix.of q.2.1).mulVec q.1.ofLp) / q.2.2 ^ 2 := by
  ext q; exact asymptoticCutoffVariance_apply q.1 (Matrix.of q.2.1) q.2.2
private lemma continuousAt_asymptoticCutoffVariance
    {g₀ : EuclideanSpace ℝ ι} {S₀ : ι → ι → ℝ} {s₀ : ℝ} (hs₀ : s₀ ≠ 0) :
    ContinuousAt (fun q : EuclideanSpace ℝ ι × (ι → ι → ℝ) × ℝ ↦
      asymptoticCutoffVariance q.1 (Matrix.of q.2.1) q.2.2) (g₀, S₀, s₀) := by
  rw [asymptoticCutoffVariance_tuple_eq]
  exact continuous_quad_numerator.continuousAt.div
    (((continuous_snd.comp continuous_snd).pow 2).continuousAt) (pow_ne_zero 2 hs₀)
variable {V_dom : Set (ℝ × EuclideanSpace ℝ ι)} {φ : ℝ → EuclideanSpace ℝ ι → ℝ}
  {cStar₀ : ℝ} {θStar : EuclideanSpace ℝ ι} {Sigma : Matrix ι ι ℝ}
  {cHat : (n : ℕ) → Ω n → ℝ} {θHat : (n : ℕ) → Ω n → EuclideanSpace ℝ ι}
  {SigmaHat : (n : ℕ) → Ω n → Matrix ι ι ℝ}
  (hV_dom : IsOpen V_dom) (hmemV : (cStar₀, θStar) ∈ V_dom)
  (hφ_smooth : ContDiffOn ℝ 1 (Function.uncurry φ) V_dom)
  (hφ_slope : deriv (fun c ↦ φ c θStar) cStar₀ ≠ 0)
  (hcHat_cons : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ |cHat n ω - cStar₀|}) atTop (𝓝 0))
  (hθHat_cons : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖θHat n ω - θStar‖}) atTop (𝓝 0))
  (hSigmaHat_cons : ∀ i j, ∀ ε > 0,
    Tendsto (fun n ↦ (P n).real {ω | ε ≤ |SigmaHat n ω i j - Sigma i j|}) atTop (𝓝 0))
include hV_dom hmemV hφ_smooth hφ_slope hcHat_cons hθHat_cons hSigmaHat_cons
/-- **Consistency in Probability of the Plug-in Variance Estimator (`\eqref{eq:V-hat}`)**. -/
theorem tendsto_measureReal_plugInCutoffVariance_sub_ge {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | ε ≤ |plugInCutoffVariance φ (cHat n ω) (θHat n ω)
      (SigmaHat n ω) - plugInCutoffVariance φ cStar₀ θStar Sigma|}) atTop (𝓝 0) := by
  have hg_cont :=
    (continuousOn_gradTheta_of_contDiffOn hV_dom hφ_smooth).continuousAt (hV_dom.mem_nhds hmemV)
  have hs_cont :=
    (continuousOn_deriv_c_of_contDiffOn hV_dom hφ_smooth).continuousAt (hV_dom.mem_nhds hmemV)
  let Ψ := fun r : (ℝ × EuclideanSpace ℝ ι) × (ι → ι → ℝ) ↦
    plugInCutoffVariance φ r.1.1 r.1.2 (Matrix.of r.2)
  have hΨ_cont : ContinuousAt Ψ ((cStar₀, θStar), fun i j ↦ Sigma i j) := by
    let p₀ : (ℝ × EuclideanSpace ℝ ι) × (ι → ι → ℝ) := ((cStar₀, θStar), fun i j ↦ Sigma i j)
    have hfst : ContinuousAt Prod.fst p₀ := continuous_fst.continuousAt
    have hsnd : ContinuousAt Prod.snd p₀ := continuous_snd.continuousAt
    exact (continuousAt_asymptoticCutoffVariance hφ_slope).tendsto.comp
      ((hg_cont.tendsto.comp hfst.tendsto).prodMk_nhds
        (hsnd.tendsto.prodMk_nhds (hs_cont.tendsto.comp hfst.tendsto)))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hΨ_cont ε hε
  have hmat : Tendsto (fun n ↦ ∑ p ∈ (Finset.univ : Finset (ι × ι)),
      (P n).real {ω | δ ≤ |SigmaHat n ω p.1 p.2 - Sigma p.1 p.2|}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset (ι × ι))
      fun p _ ↦ hSigmaHat_cons p.1 p.2 δ hδ_pos
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (by simpa using ((hcHat_cons δ hδ_pos).add (hθHat_cons δ hδ_pos)).add hmat)
  have hsub : {ω : Ω n | ε ≤ |plugInCutoffVariance φ (cHat n ω) (θHat n ω) (SigmaHat n ω) -
      plugInCutoffVariance φ cStar₀ θStar Sigma|} ⊆
      ({ω | δ ≤ |cHat n ω - cStar₀|} ∪ {ω | δ ≤ ‖θHat n ω - θStar‖}) ∪
        ⋃ p ∈ (Finset.univ : Finset (ι × ι)),
          {ω | δ ≤ |SigmaHat n ω p.1 p.2 - Sigma p.1 p.2|} := fun ω hω ↦ by
    simp only [mem_ofPred_eq, mem_union, mem_iUnion, Finset.mem_univ, exists_true_left] at hω ⊢
    by_contra! hlt; obtain ⟨⟨hc_lt, hθ_lt⟩, hS_lt⟩ := hlt
    have hlt_Ψ := hδ (x := ((cHat n ω, θHat n ω), fun i j ↦ SigmaHat n ω i j)) (by
      rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
      refine ⟨⟨by rwa [Real.dist_eq], by rwa [dist_eq_norm]⟩, ?_⟩
      rw [dist_pi_lt_iff hδ_pos]; intro i; rw [dist_pi_lt_iff hδ_pos]; intro j
      simpa only [Real.dist_eq] using hS_lt (i, j))
    rw [Real.dist_eq] at hlt_Ψ; exact not_lt_of_ge hω hlt_Ψ
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) (measureReal_biUnion_finset_le _ _)))
section PlugInGaussian
variable {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
  (hV_pos : 0 < plugInCutoffVariance φ cStar₀ θStar Sigma)
  (hcHat_an : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (cHat n ω - cStar₀)) atTop Z P P')
  (hZ : HasLaw Z (gaussianReal 0 ⟨plugInCutoffVariance φ cStar₀ θStar Sigma, hV_pos.le⟩) P')
include hV_pos hcHat_an hZ
/-- Plug-in specialization of `tendstoInDistribution_studentized_cutoff` on `V_dom`. -/
theorem tendstoInDistribution_studentized_plugInCutoff
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P''] {W : Ω'' → ℝ}
    (hW : HasLaw W (gaussianReal 0 1) P'') (hcHat_meas : ∀ n, AEMeasurable (cHat n) (P n))
    (hθHat_meas : ∀ n, AEMeasurable (θHat n) (P n))
    (hSigmaHat_meas : ∀ n, AEMeasurable (SigmaHat n) (P n))
    (hmem_ae : ∀ n, ∀ᵐ ω ∂(P n), (cHat n ω, θHat n ω) ∈ V_dom) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (cHat n ω - cStar₀) /
        √(plugInCutoffVariance φ (cHat n ω) (θHat n ω) (SigmaHat n ω))) atTop W P P'' := by
  classical
  let gClamped := V_dom.piecewise (fun p ↦ gradTheta φ p.1 p.2) (fun _ ↦ (0 : EuclideanSpace ℝ ι))
  let sClamped := V_dom.piecewise
    (fun p : ℝ × EuclideanSpace ℝ ι ↦ deriv (fun x ↦ φ x p.2) p.1) (fun _ ↦ (1 : ℝ))
  have hg_meas : Measurable gClamped := (continuousOn_gradTheta_of_contDiffOn hV_dom
    hφ_smooth).measurable_piecewise continuousOn_const hV_dom.measurableSet
  have hs_meas : Measurable sClamped := (continuousOn_deriv_c_of_contDiffOn hV_dom
    hφ_smooth).measurable_piecewise continuousOn_const hV_dom.measurableSet
  have hvar_meas : Measurable fun q : EuclideanSpace ℝ ι × (ι → ι → ℝ) × ℝ ↦
      asymptoticCutoffVariance q.1 (Matrix.of q.2.1) q.2.2 := by
    rw [asymptoticCutoffVariance_tuple_eq]
    exact continuous_quad_numerator.measurable.div
      (((continuous_snd.comp continuous_snd).pow 2).measurable)
  have hvHat_meas : ∀ n, AEMeasurable
      (fun ω ↦ plugInCutoffVariance φ (cHat n ω) (θHat n ω) (SigmaHat n ω)) (P n) := fun n ↦ by
    have hpair := (hcHat_meas n).prodMk (hθHat_meas n)
    have hmat_aem : AEMeasurable (fun ω i j ↦ SigmaHat n ω i j) (P n) := hSigmaHat_meas n
    refine (hvar_meas.comp_aemeasurable ((hg_meas.comp_aemeasurable hpair).prodMk
      (hmat_aem.prodMk (hs_meas.comp_aemeasurable hpair)))).congr ((hmem_ae n).mono fun ω hω ↦ ?_)
    simp only [Function.comp_def, gClamped, sClamped, Set.piecewise_eq_of_mem _ _ _ hω]; rfl
  exact tendstoInDistribution_studentized_cutoff hV_pos hcHat_an hZ hW hvHat_meas fun _ hε ↦
    tendsto_measureReal_plugInCutoffVariance_sub_ge hV_dom hmemV hφ_smooth hφ_slope
      hcHat_cons hθHat_cons hSigmaHat_cons hε
/-- **End-to-End Plug-in Wald Coverage (`\eqref{eq:V-hat}`, `\eqref{eq:ci}`)**. -/
theorem tendsto_plugIn_waldConfidenceInterval_coverage {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ (P n).real {ω | cStar₀ ∈ waldConfidenceInterval (cHat n ω)
      (plugInCutoffVariance φ (cHat n ω) (θHat n ω) (SigmaHat n ω))
      ((gaussianReal 0 1).quantile (1 - α / 2)) n}) atTop (𝓝 (1 - α)) :=
  tendsto_waldConfidenceInterval_coverage hV_pos hcHat_an hZ
    (fun _ hε ↦ tendsto_measureReal_plugInCutoffVariance_sub_ge hV_dom hmemV hφ_smooth hφ_slope
      hcHat_cons hθHat_cons hSigmaHat_cons hε) hα
end PlugInGaussian
end PlugInWaldInference
end Papers.arxiv_2605_07829
