module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan T. R. Rosenman, Kristen B. Hunter,
   "Adaptive Experimental Design Using Shrinkage Estimators", arXiv:2602.07404 (v2),
   https://arxiv.org/abs/2602.07404. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07404.Defs
public import TauCeti.Probability.Distributions.Gaussian.Quantile

import PaperLib.Statistics.Estimation.JamesStein.QuadraticRatioMoments
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Implied Empirical Bayes Model and FAB Confidence Intervals

Formalizes Section 6 and Appendix `appendix:fab` (`revision_v2.tex:1106–1166, 1744–1777`) of
Rosenman & Hunter (2026), `arXiv:2602.07404v2`, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2602.07404».ebImpliedPrior_eq_iff`,
  `Papers.«arxiv-2602.07404».ebImpliedPrior_forward`,
  `Papers.«arxiv-2602.07404».ebPosteriorCov_eq`,
  `Papers.«arxiv-2602.07404».ebMarginal_law`,
  `Papers.«arxiv-2602.07404».ebPriorScale_moment_eq`,
  `Papers.«arxiv-2602.07404».ebPriorScaleEst`: implied Empirical Bayes prior model (`ψ = a • S`),
  posterior covariance, Gaussian marginal convolution law, quadratic moment identity, and
  nonnegative truncated estimator `ebPriorScaleEst`.
* `Papers.«arxiv-2602.07404».fabSpendFun`, `Papers.«arxiv-2602.07404».fabSpendInv`,
  `Papers.«arxiv-2602.07404».fabSpendingTrial`: Pratt / Yu–Hoff FAB spending function, global
  strict monotonicity and continuity on `(0, 1)`, boundary limits, unique inverse `fabSpendInv`,
  and trial-adapted spending weight `fabSpendingTrial`.
* `Papers.«arxiv-2602.07404».fabConfidenceSet`,
  `Papers.«arxiv-2602.07404».fabConfidenceSet_coverage`,
  `Papers.«arxiv-2602.07404».fabConfidenceSet_eq_Ioo`,
  `Papers.«arxiv-2602.07404».fab_literal_sign_typo_empty`,
  `Papers.«arxiv-2602.07404».fabConfidenceSet_nonvacuity_trial`: FAB confidence set, exact
  `1 - α` frequentist coverage, open-interval representation, Case-1 sign-typo note, and
  concrete `K = 6, α = 1 / 20` trial witness.

## Source correspondence

Corresponds to `arXiv:2602.07404v2` (`revision_v2.tex`):
* Section 6 (`sec:cis`, `revision_v2.tex:1106–1166`): FAB uncertainty intervals for adaptive
  designs (`K = 6`, `95%` nominal coverage).
* Appendix `appendix:fab` (`eq:impliedModel`, `revision_v2.tex:1744–1777`): implied EB prior,
  moment estimator `â`, spending function `g(w)`, inverse `w(θ)`, and FAB confidence set.

## Formalization notes

Records the minor Case-1 sign typo in `revision_v2.tex:1769` (`+` instead of `-` in the upper
endpoint of the Yu–Hoff interval, which collapses to `∅` at `w ≡ 1 / 2`); see
`Papers.«arxiv-2602.07404».fab_literal_sign_typo_empty` and `Papers/arxiv-2602.07404/README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_07404

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators Matrix NNReal RealInnerProductSpace Topology

/-! ### 1. Implied Empirical Bayes Model -/

section ImpliedEB

/-- Characterization of multiplicative posterior mean shrinkage `ψ (ψ + S)⁻¹ = c I` as the
implied prior `ψ = (c / (1 - c)) S`. -/
theorem ebImpliedPrior_eq_iff {K : ℕ} {ψ S : Matrix (Fin K) (Fin K) ℝ} {c : ℝ}
    (hdet : (ψ + S).det ≠ 0) (hc : c ≠ 1) :
    ψ * (ψ + S)⁻¹ = c • (1 : Matrix (Fin K) (Fin K) ℝ) ↔ ψ = (c / (1 - c)) • S := by
  have hu : IsUnit (ψ + S).det := hdet.isUnit
  have h1c : 1 - c ≠ 0 := sub_ne_zero.mpr hc.symm
  constructor
  · intro h
    have hmul := congrArg (· * (ψ + S)) h
    rw [Matrix.nonsing_inv_mul_cancel_right (ψ + S) ψ hu, Matrix.smul_mul, Matrix.one_mul,
      smul_add] at hmul
    have hsub : (1 - c) • ψ = c • S := by
      rw [sub_smul, one_smul]
      exact sub_eq_of_eq_add' hmul
    have hinv := congrArg ((1 - c)⁻¹ • ·) hsub
    rw [smul_smul, inv_mul_cancel₀ h1c, one_smul, smul_smul, inv_mul_eq_div] at hinv
    exact hinv
  · intro h
    have hpsi : ψ = (c • (1 : Matrix (Fin K) (Fin K) ℝ)) * (ψ + S) := by
      rw [Matrix.smul_mul, Matrix.one_mul, h, smul_add, smul_smul, ← add_smul]
      congr 1
      field_simp [h1c]
      ring
    calc ψ * (ψ + S)⁻¹
        = ((c • (1 : Matrix (Fin K) (Fin K) ℝ)) * (ψ + S)) * (ψ + S)⁻¹ := by rw [← hpsi]
      _ = c • (1 : Matrix (Fin K) (Fin K) ℝ) :=
          Matrix.mul_nonsing_inv_cancel_right (ψ + S) (c • 1) hu

/-- Forward Empirical Bayes prior `ψ = a • S` (`a > 0`, `S.PosDef`): `a • S + S` is positive
definite and the posterior shrinkage matrix equals `(a / (a + 1)) • 1`. -/
theorem ebImpliedPrior_forward {K : ℕ} {S : Matrix (Fin K) (Fin K) ℝ} {a : ℝ}
    (hS : S.PosDef) (ha : 0 < a) :
    (a • S + S).PosDef ∧
      (a • S) * (a • S + S)⁻¹ = (a / (a + 1)) • (1 : Matrix (Fin K) (Fin K) ℝ) := by
  have hsum : a • S + S = (a + 1) • S := by rw [add_smul, one_smul]
  have hpos : (a • S + S).PosDef := by
    rw [hsum]
    exact hS.smul (by positivity)
  refine ⟨hpos, ?_⟩
  have hdet : (a • S + S).det ≠ 0 := hpos.det_pos.ne'
  have hc : a / (a + 1) ≠ 1 := by
    intro h
    have h' : a = a + 1 := (div_eq_one_iff_eq (by positivity)).mp h
    linarith
  refine (ebImpliedPrior_eq_iff hdet hc).mpr ?_
  congr 1
  field_simp
  ring

/-- Posterior covariance under the implied prior `ψ = a • S`:
`((a • S)⁻¹ + S⁻¹)⁻¹ = (a / (a + 1)) • S`. -/
theorem ebPosteriorCov_eq {K : ℕ} {S : Matrix (Fin K) (Fin K) ℝ} {a : ℝ}
    (hS : S.PosDef) (ha : 0 < a) :
    ((a • S)⁻¹ + S⁻¹)⁻¹ = (a / (a + 1)) • S := by
  have haS : (a • S).PosDef := hS.smul ha
  have huS : IsUnit S.det := hS.det_pos.ne'.isUnit
  have huaS : IsUnit (a • S).det := haS.det_pos.ne'.isUnit
  have hmul1 : (a • S)⁻¹ * S = a⁻¹ • (1 : Matrix (Fin K) (Fin K) ℝ) := by
    calc (a • S)⁻¹ * S
        = (a • S)⁻¹ * ((a⁻¹ * a) • S) := by rw [inv_mul_cancel₀ ha.ne', one_smul]
      _ = a⁻¹ • ((a • S)⁻¹ * (a • S)) := by rw [← smul_smul, Matrix.mul_smul]
      _ = a⁻¹ • (1 : Matrix (Fin K) (Fin K) ℝ) := by rw [Matrix.nonsing_inv_mul _ huaS]
  have hmul : ((a • S)⁻¹ + S⁻¹) * ((a / (a + 1)) • S) = 1 := by
    rw [Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, hmul1, Matrix.nonsing_inv_mul _ huS,
      smul_smul, ← add_smul]
    have hcoeff : a / (a + 1) * a⁻¹ + a / (a + 1) = 1 := by
      field_simp [ha.ne']
      ring
    rw [hcoeff, one_smul]
  exact Matrix.inv_eq_right_inv hmul

/-- Marginal convolution law of `τ̂ = τ + ε` under `τ ~ N(0, a S)` and `ε ~ N(0, S)`:
`N(0, a S) ∗ N(0, S) = N(0, (a + 1) S)`. -/
theorem ebMarginal_law {K : ℕ} {S : Matrix (Fin K) (Fin K) ℝ} {a : ℝ}
    (hS : S.PosSemidef) (ha : 0 ≤ a) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin K)) (a • S)) ∗
        (multivariateGaussian 0 S) =
      multivariateGaussian 0 ((a + 1) • S) := by
  have h := TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin K)) 0 (hS.smul ha) hS
  simpa [add_smul] using h

/-- Moment identity `(K⁻¹) E[τ̂ᵀ S⁻¹ τ̂] - 1 = a` under `τ̂ ~ N(0, (a + 1) S)`. -/
theorem ebPriorScale_moment_eq {K : ℕ} (hK : 0 < K) {S : Matrix (Fin K) (Fin K) ℝ}
    (hS : S.PosDef) {a : ℝ} (ha : 0 ≤ a) :
    (K : ℝ)⁻¹ * ∫ x, ⟪x, S⁻¹.toEuclideanLin x⟫ ∂(multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin K)) ((a + 1) • S)) - 1 = a := by
  have hpsd : ((a + 1) • S).PosSemidef := hS.posSemidef.smul (by positivity)
  rw [PaperLib.ProbabilityTheory.integral_inner_toEuclideanLin_multivariateGaussian
    0 hpsd S⁻¹]
  have hinv : S⁻¹ * ((a + 1) • S) = (a + 1) • (1 : Matrix (Fin K) (Fin K) ℝ) := by
    rw [Matrix.mul_smul, Matrix.nonsing_inv_mul _ hS.det_pos.ne'.isUnit]
  simp only [hinv, inner_zero_left, add_zero, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul]
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  field_simp [hK0]
  ring

/-- Nonnegative truncated moment estimator `â = max (K⁻¹ (τ̂ᵀ S⁻¹ τ̂) - 1, 0)` of the implied
Empirical Bayes prior scale `a`. -/
def ebPriorScaleEst (K : ℕ) (S : Matrix (Fin K) (Fin K) ℝ)
    (tauHat : EuclideanSpace ℝ (Fin K)) : ℝ :=
  max ((K : ℝ)⁻¹ * snr S tauHat - 1) 0

theorem ebPriorScaleEst_def (K : ℕ) (S : Matrix (Fin K) (Fin K) ℝ)
    (tauHat : EuclideanSpace ℝ (Fin K)) :
    ebPriorScaleEst K S tauHat = max ((K : ℝ)⁻¹ * snr S tauHat - 1) 0 := by rfl

theorem ebPriorScaleEst_nonneg (K : ℕ) (S : Matrix (Fin K) (Fin K) ℝ)
    (tauHat : EuclideanSpace ℝ (Fin K)) :
    0 ≤ ebPriorScaleEst K S tauHat :=
  le_max_right _ _

end ImpliedEB

/-! ### 2. Pratt / Yu–Hoff FAB Spending Function and Confidence Intervals -/

section FABSpending

private lemma nullSingleton_stdNormal : NullSingletonClass (gaussianReal 0 1) :=
  ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero

private lemma strictMonoOn_stdNormalQuantile :
    StrictMonoOn (gaussianReal 0 1).quantile (Set.Ioo 0 1) := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingleton_stdNormal
  exact MeasureTheory.Measure.strictMonoOn_quantile_of_noAtoms (gaussianReal 0 1)

private lemma continuousOn_stdNormalQuantile :
    ContinuousOn (gaussianReal 0 1).quantile (Set.Ioo 0 1) :=
  MeasureTheory.Measure.continuousOn_quantile (gaussianReal 0 1)
    ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _)

private lemma continuousAt_stdNormalQuantile {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ContinuousAt (gaussianReal 0 1).quantile p :=
  continuousOn_stdNormalQuantile.continuousAt (Ioo_mem_nhds hp0 hp1)

private lemma stdNormalCDF_stdNormalQuantile {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile p) = p := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingleton_stdNormal
  exact MeasureTheory.Measure.cdf_quantile_of_noAtoms (gaussianReal 0 1) hp0 hp1

private lemma stdNormalQuantile_one_sub {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (gaussianReal 0 1).quantile (1 - p) = -(gaussianReal 0 1).quantile p := by
  have hcdf : cdf (gaussianReal 0 1) (-(gaussianReal 0 1).quantile p) = 1 - p := by
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg, stdNormalCDF_stdNormalQuantile hp0 hp1]
  exact MeasureTheory.Measure.quantile_eq_of_cdf_eq (gaussianReal 0 1)
    ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _)
    hcdf ⟨sub_pos.mpr hp1, sub_lt_self 1 hp0⟩

private lemma stdNormalQuantile_one_half : (gaussianReal 0 1).quantile (1 / 2) = 0 :=
  MeasureTheory.Measure.quantile_eq_of_cdf_eq (gaussianReal 0 1)
    ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _)
    (TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero) ⟨by norm_num, by norm_num⟩

private lemma tendsto_stdNormalQuantile_nhdsGT_zero :
    Tendsto (gaussianReal 0 1).quantile (𝓝[>] 0) atBot := by
  have h := TauCeti.Probability.tendsto_quantile_gaussianReal_nhdsGT_zero 0 1
  simp only [one_ne_zero, ↓reduceIte] at h
  rwa [EReal.tendsto_coe_nhds_bot_iff] at h

private lemma tendsto_stdNormalQuantile_nhdsLT_one :
    Tendsto (gaussianReal 0 1).quantile (𝓝[<] 1) atTop := by
  have h := TauCeti.Probability.tendsto_quantile_gaussianReal_nhdsLT_one 0 1
  simp only [one_ne_zero, ↓reduceIte] at h
  rwa [EReal.tendsto_coe_nhds_top_iff] at h

/-- Yu–Hoff FAB spending equation function `g(w) = Φ⁻¹(α w) - Φ⁻¹(α (1 - w))`. -/
def fabSpendFun (α w : ℝ) : ℝ :=
  (gaussianReal 0 1).quantile (α * w) - (gaussianReal 0 1).quantile (α * (1 - w))

theorem fabSpendFun_def (α w : ℝ) :
    fabSpendFun α w =
      (gaussianReal 0 1).quantile (α * w) - (gaussianReal 0 1).quantile (α * (1 - w)) := by
  rfl

theorem fabSpendFun_symm (α w : ℝ) : fabSpendFun α (1 - w) = -fabSpendFun α w := by
  simp only [fabSpendFun_def, sub_sub_cancel]; ring

theorem fabSpendFun_half (α : ℝ) : fabSpendFun α (1 / 2) = 0 := by
  simp only [fabSpendFun_def]
  have h : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
  rw [h, sub_self]

theorem fabSpendFun_strictMonoOn {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    StrictMonoOn (fabSpendFun α) (Set.Ioo 0 1) := by
  intro w₁ hw₁ w₂ hw₂ hlt
  have ha1 : α * w₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨mul_pos hα0 hw₁.1, by nlinarith [hw₁.2]⟩
  have ha2 : α * w₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨mul_pos hα0 hw₂.1, by nlinarith [hw₂.2]⟩
  have hb1 : α * (1 - w₁) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨mul_pos hα0 (sub_pos.mpr hw₁.2), by nlinarith [hw₁.1]⟩
  have hb2 : α * (1 - w₂) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨mul_pos hα0 (sub_pos.mpr hw₂.2), by nlinarith [hw₂.1]⟩
  have hq1 := strictMonoOn_stdNormalQuantile ha1 ha2 (mul_lt_mul_of_pos_left hlt hα0)
  have hq2 := strictMonoOn_stdNormalQuantile hb2 hb1
    (mul_lt_mul_of_pos_left (sub_lt_sub_left hlt 1) hα0)
  simp only [fabSpendFun_def]
  linarith

theorem continuousOn_fabSpendFun {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ContinuousOn (fabSpendFun α) (Set.Ioo 0 1) := by
  have h1 : ContinuousOn (fun w ↦ (gaussianReal 0 1).quantile (α * w)) (Set.Ioo 0 1) :=
    continuousOn_stdNormalQuantile.comp (continuous_const.mul continuous_id).continuousOn
      fun w hw ↦ ⟨mul_pos hα0 hw.1, by nlinarith [hw.2]⟩
  have h2 : ContinuousOn (fun w ↦ (gaussianReal 0 1).quantile (α * (1 - w))) (Set.Ioo 0 1) :=
    continuousOn_stdNormalQuantile.comp
      (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn
      fun w hw ↦ ⟨mul_pos hα0 (sub_pos.mpr hw.2), by nlinarith [hw.1]⟩
  exact h1.sub h2

theorem tendsto_fabSpendFun_nhdsGT_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Tendsto (fabSpendFun α) (𝓝[>] 0) atBot := by
  have hid : Tendsto (fun w : ℝ ↦ w) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hmul : Tendsto (fun w : ℝ ↦ α * w) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (tendsto_const_nhds (x := α)).mul hid
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact mul_pos hα0 (Set.mem_Ioi.mp hw)
  have ht1 : Tendsto (fun w ↦ (gaussianReal 0 1).quantile (α * w)) (𝓝[>] 0) atBot :=
    tendsto_stdNormalQuantile_nhdsGT_zero.comp hmul
  rcases eq_or_lt_of_le hα1 with rfl | hlt
  · have hsub : Tendsto (fun w : ℝ ↦ 1 * (1 - w)) (𝓝[>] 0) (𝓝[<] 1) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hid
      · filter_upwards [self_mem_nhdsWithin] with w hw
        have hw0 : 0 < w := hw
        change 1 * (1 - w) < 1
        linarith
    have ht2 :
        Tendsto (fun w ↦ -(gaussianReal 0 1).quantile (1 * (1 - w))) (𝓝[>] 0) atBot :=
      Filter.tendsto_neg_atTop_atBot.comp (tendsto_stdNormalQuantile_nhdsLT_one.comp hsub)
    exact (ht1.atBot_add_atBot ht2).congr fun w ↦ by rw [fabSpendFun_def]; ring
  · have hg : Continuous (fun w : ℝ ↦ α * (1 - w)) := by fun_prop
    have ha : α * (1 - (0 : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 := by simpa using ⟨hα0, hlt⟩
    have hcont : ContinuousAt (fun w : ℝ ↦ -(gaussianReal 0 1).quantile (α * (1 - w))) 0 :=
      (ContinuousAt.comp (g := (gaussianReal 0 1).quantile) (f := fun w : ℝ ↦ α * (1 - w))
        (continuousAt_stdNormalQuantile ha.1 ha.2) hg.continuousAt).neg
    have ht2 : Tendsto (fun w : ℝ ↦ -(gaussianReal 0 1).quantile (α * (1 - w))) (𝓝[>] 0)
        (𝓝 (-(gaussianReal 0 1).quantile α)) := by
      simpa using hcont.continuousWithinAt.tendsto
    exact (ht1.atBot_add ht2).congr fun w ↦ by rw [fabSpendFun_def]; ring

theorem tendsto_fabSpendFun_nhdsLT_one {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Tendsto (fabSpendFun α) (𝓝[<] 1) atTop := by
  have hid : Tendsto (fun w : ℝ ↦ w) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hsub : Tendsto (fun w : ℝ ↦ 1 - w) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hid
    · filter_upwards [self_mem_nhdsWithin] with w hw
      have hw1 : w < 1 := hw
      change 0 < 1 - w
      linarith
  have hcomp : Tendsto (fun w ↦ -fabSpendFun α (1 - w)) (𝓝[<] 1) atTop :=
    Filter.tendsto_neg_atBot_atTop.comp ((tendsto_fabSpendFun_nhdsGT_zero hα0 hα1).comp hsub)
  refine hcomp.congr fun w ↦ ?_
  rw [fabSpendFun_symm, neg_neg]

theorem existsUnique_fabSpendFun {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (y : ℝ) :
    ∃! w ∈ Set.Ioo (0 : ℝ) 1, fabSpendFun α w = y := by
  have hbot : ∃ a ∈ Set.Ioo (0 : ℝ) (1 / 2), fabSpendFun α a ≤ y := by
    have h1 : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
      Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)
    have h2 : ∀ᶠ a in 𝓝[>] (0 : ℝ), fabSpendFun α a ≤ y :=
      tendsto_atBot.mp (tendsto_fabSpendFun_nhdsGT_zero hα0 hα1) y
    exact (h1.and h2).exists
  have htop : ∃ b ∈ Set.Ioo (1 / 2 : ℝ) 1, y ≤ fabSpendFun α b := by
    have h1 : ∀ᶠ b in 𝓝[<] (1 : ℝ), b ∈ Set.Ioo (1 / 2 : ℝ) 1 :=
      Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)
    have h2 : ∀ᶠ b in 𝓝[<] (1 : ℝ), y ≤ fabSpendFun α b :=
      tendsto_atTop.mp (tendsto_fabSpendFun_nhdsLT_one hα0 hα1) y
    exact (h1.and h2).exists
  obtain ⟨a, ha, hay⟩ := hbot
  obtain ⟨b, hb, hby⟩ := htop
  have hab : a ≤ b := by linarith [ha.2, hb.1]
  have hsub : Set.Icc a b ⊆ Set.Ioo 0 1 := fun x hx ↦ ⟨by linarith [ha.1, hx.1],
    by linarith [hb.2, hx.2]⟩
  have hivt := intermediate_value_Icc hab ((continuousOn_fabSpendFun hα0 hα1).mono hsub)
  obtain ⟨w, hw, hwy⟩ := hivt ⟨hay, hby⟩
  refine ⟨w, ⟨hsub hw, hwy⟩, fun w' ⟨hw', hw'y⟩ ↦ ?_⟩
  exact (fabSpendFun_strictMonoOn hα0 hα1).injOn hw' (hsub hw) (hw'y.trans hwy.symm)

/-- Inverse `g⁻¹(y)` of the FAB spending function `fabSpendFun α` on `(0, 1)`, defaulting to
`1 / 2` outside `0 < α ≤ 1`. -/
def fabSpendInv (α y : ℝ) : ℝ :=
  if h : 0 < α ∧ α ≤ 1 then
    Classical.choose (existsUnique_fabSpendFun h.1 h.2 y).exists
  else 1 / 2

theorem fabSpendInv_def (α y : ℝ) :
    fabSpendInv α y =
      if h : 0 < α ∧ α ≤ 1 then
        Classical.choose (existsUnique_fabSpendFun h.1 h.2 y).exists
      else 1 / 2 := by rfl

theorem fabSpendInv_mem_Ioo (α y : ℝ) : fabSpendInv α y ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [fabSpendInv_def]
  split_ifs with h
  · exact (Classical.choose_spec (existsUnique_fabSpendFun h.1 h.2 y).exists).1
  · constructor <;> norm_num

theorem fabSpendFun_fabSpendInv {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (y : ℝ) :
    fabSpendFun α (fabSpendInv α y) = y := by
  rw [fabSpendInv_def, dite_eq_left ⟨hα0, hα1⟩]
  exact (Classical.choose_spec (existsUnique_fabSpendFun hα0 hα1 y).exists).2

theorem fabSpendInv_fabSpendFun {α w : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hw : w ∈ Set.Ioo (0 : ℝ) 1) : fabSpendInv α (fabSpendFun α w) = w := by
  exact (existsUnique_fabSpendFun hα0 hα1 (fabSpendFun α w)).unique
    ⟨fabSpendInv_mem_Ioo α _, fabSpendFun_fabSpendInv hα0 hα1 _⟩ ⟨hw, rfl⟩

theorem strictMono_fabSpendInv {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    StrictMono (fabSpendInv α) := by
  intro y₁ y₂ hlt
  by_contra hle
  push Not at hle
  have hmono := (fabSpendFun_strictMonoOn hα0 hα1).monotoneOn
  have hcmp := hmono (fabSpendInv_mem_Ioo α y₂) (fabSpendInv_mem_Ioo α y₁) hle
  rw [fabSpendFun_fabSpendInv hα0 hα1 y₂, fabSpendFun_fabSpendInv hα0 hα1 y₁] at hcmp
  linarith

theorem continuous_fabSpendInv {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Continuous (fabSpendInv α) := by
  rw [continuous_iff_continuousAt]
  intro y₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let w₀ := fabSpendInv α y₀
  have hw₀ : w₀ ∈ Set.Ioo (0 : ℝ) 1 := fabSpendInv_mem_Ioo α y₀
  let a := max (w₀ / 2) (w₀ - ε / 2)
  let b := min ((w₀ + 1) / 2) (w₀ + ε / 2)
  have ha0 : 0 < a := lt_max_of_lt_left (by linarith [hw₀.1])
  have haw₀ : a < w₀ := max_lt (by linarith [hw₀.1]) (by linarith)
  have hw₀b : w₀ < b := lt_min (by linarith [hw₀.2]) (by linarith)
  have hb1 : b < 1 := min_lt_iff.mpr (Or.inl (by linarith [hw₀.2]))
  have haIoo : a ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha0, haw₀.trans hw₀.2⟩
  have hbIoo : b ∈ Set.Ioo (0 : ℝ) 1 := ⟨hw₀.1.trans hw₀b, hb1⟩
  have hfa : fabSpendFun α a < y₀ := by
    rw [← fabSpendFun_fabSpendInv hα0 hα1 y₀]
    exact fabSpendFun_strictMonoOn hα0 hα1 haIoo hw₀ haw₀
  have hfb : y₀ < fabSpendFun α b := by
    rw [← fabSpendFun_fabSpendInv hα0 hα1 y₀]
    exact fabSpendFun_strictMonoOn hα0 hα1 hw₀ hbIoo hw₀b
  refine ⟨min (y₀ - fabSpendFun α a) (fabSpendFun α b - y₀),
    lt_min (sub_pos.mpr hfa) (sub_pos.mpr hfb), fun {y} hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have hy_lo : fabSpendFun α a < y := by
    linarith [(abs_lt.mp hy).1, min_le_left (y₀ - fabSpendFun α a) (fabSpendFun α b - y₀)]
  have hy_hi : y < fabSpendFun α b := by
    linarith [(abs_lt.mp hy).2, min_le_right (y₀ - fabSpendFun α a) (fabSpendFun α b - y₀)]
  have hmono := strictMono_fabSpendInv hα0 hα1
  have hlo : a < fabSpendInv α y := by
    simpa only [fabSpendInv_fabSpendFun hα0 hα1 haIoo] using hmono hy_lo
  have hhi : fabSpendInv α y < b := by
    simpa only [fabSpendInv_fabSpendFun hα0 hα1 hbIoo] using hmono hy_hi
  have ha_ge : w₀ - ε / 2 ≤ a := le_max_right _ _
  have hb_le : b ≤ w₀ + ε / 2 := min_le_right _ _
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

@[simp]
theorem fabSpendInv_zero (α : ℝ) : fabSpendInv α 0 = 1 / 2 := by
  rw [fabSpendInv_def]
  split_ifs with h
  · exact (existsUnique_fabSpendFun h.1 h.2 0).unique
      ⟨(Classical.choose_spec (existsUnique_fabSpendFun h.1 h.2 0).exists).1,
       (Classical.choose_spec (existsUnique_fabSpendFun h.1 h.2 0).exists).2⟩
      ⟨⟨by norm_num, by norm_num⟩, fabSpendFun_half α⟩
  · rfl

/-- Trial-adapted FAB spending function `w_j(θ) = g⁻¹(2 θ / (a √(V₀ / n₀ + V_j / n_j)))` from
`revision_v2.tex:1775`. -/
def fabSpendingTrial {K : ℕ} (α a : ℝ) (V n : Fin (K + 1) → ℝ) (j : Fin K) (θ : ℝ) : ℝ :=
  fabSpendInv α (2 * θ / (a * √(V 0 / n 0 + V j.succ / n j.succ)))

theorem fabSpendingTrial_def {K : ℕ} (α a : ℝ) (V n : Fin (K + 1) → ℝ) (j : Fin K) (θ : ℝ) :
    fabSpendingTrial α a V n j θ =
      fabSpendInv α (2 * θ / (a * √(V 0 / n 0 + V j.succ / n j.succ))) := by rfl

theorem fabSpendingTrial_mem_Ioo {K : ℕ} (α a : ℝ) (V n : Fin (K + 1) → ℝ) (j : Fin K) (θ : ℝ) :
    fabSpendingTrial α a V n j θ ∈ Set.Ioo (0 : ℝ) 1 :=
  fabSpendInv_mem_Ioo α _

theorem strictMono_fabSpendingTrial {K : ℕ} {α a : ℝ} {V n : Fin (K + 1) → ℝ} {j : Fin K}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ha : 0 < a) (hV0 : 0 ≤ V 0) (hVj : 0 < V j.succ)
    (hn : ∀ k, 0 < n k) : StrictMono (fabSpendingTrial α a V n j) := by
  have hvar : 0 < V 0 / n 0 + V j.succ / n j.succ :=
    add_pos_of_nonneg_of_pos (div_nonneg hV0 (hn 0).le) (div_pos hVj (hn j.succ))
  have hden : 0 < a * √(V 0 / n 0 + V j.succ / n j.succ) :=
    mul_pos ha (Real.sqrt_pos.mpr hvar)
  intro θ₁ θ₂ hlt
  apply strictMono_fabSpendInv hα0 hα1
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt two_pos) hden

theorem continuous_fabSpendingTrial {K : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (a : ℝ)
    (V n : Fin (K + 1) → ℝ) (j : Fin K) : Continuous (fabSpendingTrial α a V n j) :=
  (continuous_fabSpendInv hα0 hα1).comp
    (((continuous_const.mul continuous_id).div_const _))

/-- Repaired Yu–Hoff FAB confidence set `{θ | y + σ Φ⁻¹(α(1 - w θ)) < θ < y - σ Φ⁻¹(α w θ)}`. -/
def fabConfidenceSet (σ α : ℝ) (w : ℝ → ℝ) (y : ℝ) : Set ℝ :=
  {θ | y + σ * (gaussianReal 0 1).quantile (α * (1 - w θ)) < θ ∧
    θ < y - σ * (gaussianReal 0 1).quantile (α * w θ)}

theorem fabConfidenceSet_def (σ α : ℝ) (w : ℝ → ℝ) (y : ℝ) :
    fabConfidenceSet σ α w y =
      {θ | y + σ * (gaussianReal 0 1).quantile (α * (1 - w θ)) < θ ∧
        θ < y - σ * (gaussianReal 0 1).quantile (α * w θ)} := by rfl

@[simp]
theorem mem_fabConfidenceSet_iff (σ α : ℝ) (w : ℝ → ℝ) (y θ : ℝ) :
    θ ∈ fabConfidenceSet σ α w y ↔
      y + σ * (gaussianReal 0 1).quantile (α * (1 - w θ)) < θ ∧
        θ < y - σ * (gaussianReal 0 1).quantile (α * w θ) := by rfl

private lemma stdNormalQuantile_alpha_mul_add_lt_zero {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (gaussianReal 0 1).quantile (α * p) + (gaussianReal 0 1).quantile (α * (1 - p)) < 0 := by
  have hap : α * p ∈ Set.Ioo (0 : ℝ) 1 := ⟨mul_pos hα0 hp.1, by nlinarith [hp.2]⟩
  have ha1p : α * (1 - p) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨mul_pos hα0 (sub_pos.mpr hp.2), by nlinarith [hp.1]⟩
  have h1m : 1 - α * (1 - p) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr ha1p.2, sub_lt_self 1 ha1p.1⟩
  have hlt : α * p < 1 - α * (1 - p) := by linarith
  have hq := strictMonoOn_stdNormalQuantile hap h1m hlt
  rw [stdNormalQuantile_one_sub ha1p.1 ha1p.2] at hq
  linarith

/-- Exact `1 - α` frequentist coverage of `fabConfidenceSet` under `Y ~ N(θ, σ²)`. -/
theorem fabConfidenceSet_coverage {σ α : ℝ} (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α < 1)
    (θ : ℝ) {w : ℝ → ℝ} (hw : w θ ∈ Set.Ioo (0 : ℝ) 1) :
    (gaussianReal θ ⟨σ ^ 2, sq_nonneg σ⟩).real {y | θ ∈ fabConfidenceSet σ α w y} = 1 - α := by
  let l := θ + σ * (gaussianReal 0 1).quantile (α * w θ)
  let r := θ - σ * (gaussianReal 0 1).quantile (α * (1 - w θ))
  have hlr : l < r := by
    have hsum := stdNormalQuantile_alpha_mul_add_lt_zero hα0 hα1 hw
    dsimp only [l, r]
    nlinarith
  have hset : {y | θ ∈ fabConfidenceSet σ α w y} = Set.Ioo l r := by
    ext y
    simp only [Set.mem_ofPred_eq, mem_fabConfidenceSet_iff, Set.mem_Ioo, l, r]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  change (gaussianReal θ v).real {y | θ ∈ fabConfidenceSet σ α w y} = 1 - α
  have hv : v ≠ 0 := by
    intro h
    have h0 : σ ^ 2 = 0 := congrArg NNReal.toReal h
    exact (pow_ne_zero 2 hσ.ne') h0
  rw [hset, TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one θ hv hlr.le Set.Subset.rfl
    Set.Ioo_subset_Icc_self]
  have hsqrt : √(v : ℝ) = σ := Real.sqrt_sq hσ.le
  have hr : (r - θ) / σ = -(gaussianReal 0 1).quantile (α * (1 - w θ)) := by
    dsimp only [r]; field_simp [hσ.ne']; ring
  have hl : (l - θ) / σ = (gaussianReal 0 1).quantile (α * w θ) := by
    dsimp only [l]; field_simp [hσ.ne']; ring
  rw [hsqrt, hr, hl, TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
    stdNormalCDF_stdNormalQuantile (mul_pos hα0 (sub_pos.mpr hw.2)) (by nlinarith [hw.1]),
    stdNormalCDF_stdNormalQuantile (mul_pos hα0 hw.1) (by nlinarith [hw.2])]
  ring

private lemma strictMono_root_of_tendsto {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_mono : StrictMono f) (hf_bot : Tendsto f atBot atBot)
    (hf_top : Tendsto f atTop atTop) : ∃ r : ℝ, f r = 0 := by
  obtain ⟨a, ha⟩ := (tendsto_atBot.mp hf_bot 0).exists
  obtain ⟨b, hb⟩ := (tendsto_atTop.mp hf_top 0).exists
  have hab : a ≤ b := by
    by_contra hlt
    push Not at hlt
    linarith [hf_mono hlt]
  obtain ⟨r, _, hr⟩ := intermediate_value_Icc hab hf_cont.continuousOn ⟨ha, hb⟩
  exact ⟨r, hr⟩

/-- When `w : ℝ → (0, 1)` is continuous and monotone, `fabConfidenceSet σ α w y` is a nonempty
open interval `(L, U)`. -/
theorem fabConfidenceSet_eq_Ioo {σ α : ℝ} (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α < 1)
    {w : ℝ → ℝ} (hwc : Continuous w) (hwm : Monotone w)
    (hwIoo : ∀ θ, w θ ∈ Set.Ioo (0 : ℝ) 1) (y : ℝ) :
    ∃ L U : ℝ, L < U ∧ fabConfidenceSet σ α w y = Set.Ioo L U := by
  let f₁ : ℝ → ℝ := fun θ ↦ θ - y - σ * (gaussianReal 0 1).quantile (α * (1 - w θ))
  let f₂ : ℝ → ℝ := fun θ ↦ θ - y + σ * (gaussianReal 0 1).quantile (α * w θ)
  have ha1 (θ : ℝ) : α * (1 - w θ) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨mul_pos hα0 (sub_pos.mpr (hwIoo θ).2), by nlinarith [(hwIoo θ).1]⟩
  have ha2 (θ : ℝ) : α * w θ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨mul_pos hα0 (hwIoo θ).1, by nlinarith [(hwIoo θ).2]⟩
  have hf₁_cont : Continuous f₁ := by
    refine (continuous_id.sub continuous_const).sub (continuous_const.mul ?_)
    rw [continuous_iff_continuousAt]
    intro θ
    have hg : Continuous (fun t ↦ α * (1 - w t)) := by fun_prop
    exact ContinuousAt.comp (g := (gaussianReal 0 1).quantile) (f := fun t ↦ α * (1 - w t))
      (continuousAt_stdNormalQuantile (ha1 θ).1 (ha1 θ).2) hg.continuousAt
  have hf₂_cont : Continuous f₂ := by
    refine (continuous_id.sub continuous_const).add (continuous_const.mul ?_)
    rw [continuous_iff_continuousAt]
    intro θ
    have hg : Continuous (fun t ↦ α * w t) := by fun_prop
    exact ContinuousAt.comp (g := (gaussianReal 0 1).quantile) (f := fun t ↦ α * w t)
      (continuousAt_stdNormalQuantile (ha2 θ).1 (ha2 θ).2) hg.continuousAt
  have hf₁_mono : StrictMono f₁ := by
    intro θ₁ θ₂ hlt
    have hq := (strictMonoOn_stdNormalQuantile.monotoneOn) (ha1 θ₂) (ha1 θ₁)
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (hwm hlt.le) 1) hα0.le)
    dsimp only [f₁]
    nlinarith
  have hf₂_mono : StrictMono f₂ := by
    intro θ₁ θ₂ hlt
    have hq := (strictMonoOn_stdNormalQuantile.monotoneOn) (ha2 θ₁) (ha2 θ₂)
      (mul_le_mul_of_nonneg_left (hwm hlt.le) hα0.le)
    dsimp only [f₂]
    nlinarith
  have hf₁_bot : Tendsto f₁ atBot atBot := by
    refine tendsto_atBot.mpr fun B ↦ ?_
    filter_upwards [eventually_le_atBot (min 0 (B + y +
      σ * (gaussianReal 0 1).quantile (α * (1 - w 0))))]
      with θ hθ
    have h0 : θ ≤ 0 := hθ.trans (min_le_left _ _)
    have hleB : θ ≤ B + y + σ * (gaussianReal 0 1).quantile (α * (1 - w 0)) :=
      hθ.trans (min_le_right _ _)
    have hq := (strictMonoOn_stdNormalQuantile.monotoneOn) (ha1 0) (ha1 θ)
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (hwm h0) 1) hα0.le)
    dsimp only [f₁]
    nlinarith
  have hf₁_top : Tendsto f₁ atTop atTop := by
    refine tendsto_atTop.mpr fun B ↦ ?_
    filter_upwards [eventually_ge_atTop (max 0 (B + y +
      σ * (gaussianReal 0 1).quantile (α * (1 - w 0))))]
      with θ hθ
    have h0 : 0 ≤ θ := (le_max_left _ _).trans hθ
    have hgeB : B + y + σ * (gaussianReal 0 1).quantile (α * (1 - w 0)) ≤ θ :=
      (le_max_right _ _).trans hθ
    have hq := (strictMonoOn_stdNormalQuantile.monotoneOn) (ha1 θ) (ha1 0)
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (hwm h0) 1) hα0.le)
    dsimp only [f₁]
    nlinarith
  have hf₂_bot : Tendsto f₂ atBot atBot := by
    refine tendsto_atBot.mpr fun B ↦ ?_
    filter_upwards [eventually_le_atBot (min 0 (B + y - σ * (gaussianReal 0 1).quantile (α * w 0)))]
      with θ hθ
    have h0 : θ ≤ 0 := hθ.trans (min_le_left _ _)
    have hleB : θ ≤ B + y - σ * (gaussianReal 0 1).quantile (α * w 0) := hθ.trans (min_le_right _ _)
    have hq := (strictMonoOn_stdNormalQuantile.monotoneOn) (ha2 θ) (ha2 0)
      (mul_le_mul_of_nonneg_left (hwm h0) hα0.le)
    dsimp only [f₂]
    nlinarith
  have hf₂_top : Tendsto f₂ atTop atTop := by
    refine tendsto_atTop.mpr fun B ↦ ?_
    filter_upwards [eventually_ge_atTop (max 0 (B + y - σ * (gaussianReal 0 1).quantile (α * w 0)))]
      with θ hθ
    have h0 : 0 ≤ θ := (le_max_left _ _).trans hθ
    have hgeB : B + y - σ * (gaussianReal 0 1).quantile (α * w 0) ≤ θ :=
      (le_max_right _ _).trans hθ
    have hq := (strictMonoOn_stdNormalQuantile.monotoneOn) (ha2 0) (ha2 θ)
      (mul_le_mul_of_nonneg_left (hwm h0) hα0.le)
    dsimp only [f₂]
    nlinarith
  obtain ⟨L, hL⟩ := strictMono_root_of_tendsto hf₁_cont hf₁_mono hf₁_bot hf₁_top
  obtain ⟨U, hU⟩ := strictMono_root_of_tendsto hf₂_cont hf₂_mono hf₂_bot hf₂_top
  have hLU : L < U := by
    have hgap := stdNormalQuantile_alpha_mul_add_lt_zero hα0 hα1 (hwIoo L)
    have hf2L : f₂ L < f₂ U := by
      rw [hU]
      have hf1L : f₁ L = 0 := hL
      dsimp only [f₁, f₂] at hf1L ⊢
      nlinarith
    exact hf₂_mono.lt_iff_lt.mp hf2L
  refine ⟨L, U, hLU, ?_⟩
  ext θ
  simp only [mem_fabConfidenceSet_iff, Set.mem_Ioo]
  have h1 : y + σ * (gaussianReal 0 1).quantile (α * (1 - w θ)) < θ ↔ L < θ := by
    conv_rhs => rw [← hf₁_mono.lt_iff_lt, hL]
    dsimp only [f₁]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have h2 : θ < y - σ * (gaussianReal 0 1).quantile (α * w θ) ↔ θ < U := by
    conv_rhs => rw [← hf₂_mono.lt_iff_lt, hU]
    dsimp only [f₂]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  exact and_congr h1 h2

/-- Case-1 sign-typo note (`revision_v2.tex:1769`): with the literal `+` in the upper endpoint
`(Y + σ z_{α (1 - w θ)}, Y + σ z_{α w θ})` at `w ≡ 1 / 2`, the interval collapses to `∅`, whereas
the repaired interval `fabConfidenceSet σ α w y` contains `y`. -/
theorem fab_literal_sign_typo_empty {α σ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hσ : 0 < σ)
    (y θ : ℝ) :
    let w : ℝ → ℝ := fun _ ↦ (1 / 2 : ℝ)
    Set.Ioo (y + σ * (gaussianReal 0 1).quantile (α * (1 - w θ)))
      (y + σ * (gaussianReal 0 1).quantile (α * w θ)) = ∅ ∧
    y ∈ fabConfidenceSet σ α w y := by
  intro w
  have heq : α * (1 - w θ) = α * w θ := by dsimp [w]; ring
  refine ⟨by rw [heq, Set.Ioo_self], ?_⟩
  have hmem : α * (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hlt : (gaussianReal 0 1).quantile (α * (1 / 2 : ℝ)) < 0 := by
    have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    exact (strictMonoOn_stdNormalQuantile hmem hhalf (by linarith)).trans_eq
      stdNormalQuantile_one_half
  simp only [mem_fabConfidenceSet_iff, w]
  have heq1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
  rw [heq1]
  constructor <;> nlinarith

/-- Concrete `K = 6, α = 1 / 20, a = 1, σ = 1` joint non-vacuity witness verifying the implied EB
prior model, `fabSpendingTrial`, interval representation, and exact `19 / 20` coverage. -/
theorem fabConfidenceSet_nonvacuity_trial :
    let K : ℕ := 6
    let α : ℝ := 1 / 20
    let a : ℝ := 1
    let σ : ℝ := 1
    let V : Fin 7 → ℝ := fun k ↦ if k = 0 then 1400 else 350
    let n : Fin 7 → ℝ := fun k ↦ if k = 0 then 2800 else 700
    let S : Matrix (Fin 6) (Fin 6) ℝ := trialCovMatrix V n
    let w : ℝ → ℝ := fabSpendingTrial α a V n 0
    S.PosDef ∧
    (a • S + S).PosDef ∧
    (a • S) * (a • S + S)⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) ∧
    ((a • S)⁻¹ + S⁻¹)⁻¹ = (1 / 2 : ℝ) • S ∧
    (K : ℝ)⁻¹ * ∫ x, ⟪x, S⁻¹.toEuclideanLin x⟫ ∂(multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 6)) ((a + 1) • S)) - 1 = a ∧
    0 ≤ ebPriorScaleEst K S (WithLp.toLp 2 fun _ : Fin 6 ↦ 1) ∧
    StrictMono w ∧
    Continuous w ∧
    (∀ θ, w θ ∈ Set.Ioo (0 : ℝ) 1) ∧
    (∀ y : ℝ, ∃ L U : ℝ, L < U ∧ fabConfidenceSet σ α w y = Set.Ioo L U) ∧
    (∀ θ : ℝ, (gaussianReal θ ⟨σ ^ 2, sq_nonneg σ⟩).real
      {y | θ ∈ fabConfidenceSet σ α w y} = 19 / 20) := by
  intro K α a σ V n S w
  have hα0 : 0 < α := by norm_num [α]
  have hα1 : α < 1 := by norm_num [α]
  have ha : 0 < a := by norm_num [a]
  have hσ : 0 < σ := by norm_num [σ]
  have hV0 : 0 ≤ V 0 := by simp [V]
  have hVk : ∀ k : Fin 6, 0 < V k.succ := fun k ↦ by simp [V, Fin.succ_ne_zero k]
  have hn : ∀ k : Fin 7, 0 < n k := fun k ↦ by by_cases h : k = 0 <;> simp [n, h]
  have hS : S.PosDef := posDef_trialCovMatrix hV0 hVk hn
  have hfwd := ebImpliedPrior_forward hS ha
  have hpost := ebPosteriorCov_eq hS ha
  have hmom := ebPriorScale_moment_eq (by omega : 0 < K) hS ha.le
  have hmono : StrictMono w :=
    strictMono_fabSpendingTrial hα0 hα1.le ha hV0 (hVk 0) hn
  have hcont : Continuous w := continuous_fabSpendingTrial hα0 hα1.le a V n 0
  have hIoo : ∀ θ, w θ ∈ Set.Ioo (0 : ℝ) 1 := fun θ ↦ fabSpendingTrial_mem_Ioo α a V n 0 θ
  have hhalf : a / (a + 1) = (1 / 2 : ℝ) := by norm_num [a]
  have hcov : 1 - α = (19 / 20 : ℝ) := by norm_num [α]
  refine ⟨hS, hfwd.1, ?_, ?_, hmom, ebPriorScaleEst_nonneg K S _, hmono, hcont, hIoo,
    fun y ↦ fabConfidenceSet_eq_Ioo hσ hα0 hα1 hcont hmono.monotone hIoo y,
    fun θ ↦ by simpa [hcov] using fabConfidenceSet_coverage hσ hα0 hα1 θ (hIoo θ)⟩
  · simpa [hhalf] using hfwd.2
  · simpa [hhalf] using hpost

end FABSpending

end Papers.arxiv_2602_07404

end
