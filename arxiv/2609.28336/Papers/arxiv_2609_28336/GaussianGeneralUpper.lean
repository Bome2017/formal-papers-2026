module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyi Ma, Kabir A. Verchand, Chao Gao,
   Richard J. Samworth, "Adaptive confidence intervals with missing data", arXiv:2609.28336v1,
   https://arxiv.org/abs/2609.28336. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2609_28336.Basic
public import Papers.arxiv_2609_28336.ConfidenceIntervals
public import Papers.arxiv_2609_28336.GaussianGeneralUpperKnown
public import Papers.arxiv_2609_28336.SampleStats

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Papers.arxiv_2609_28336.Auxiliary
import Papers.arxiv_2609_28336.ExtremeValues
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Adaptive Generalised Gaussian Scheffé–Tukey Bounds for Unknown Scale

This module formalizes the unknown-$\sigma$, known-$(\epsilon_1, \epsilon_2)$ scale estimators,
adaptive confidence interval, and minimax upper bounds from Section 2.2.2 and Appendix C.2.1 of Ma,
Verchand, Gao, and Samworth (`arXiv:2609.28336v1`), building on `GaussianGeneralUpperKnown`:

- `tPrimeGeneral`, `sigma_ub_2_explicit`, `sigma_ub_2`: threshold $t'_{n,\epsilon_1,\epsilon_2,
  \alpha}$ and high-probability quantile-spread upper bound (`lemma:sigma-ub-2`).
- `rGeneral`, `sigmaHatL`, `sigmaHatR`, `cor_sigma_CI_2_explicit`, `cor_sigma_CI_2`: relative-error
  bound and upper/lower scale estimators $\widehat{\sigma}_{\mathrm{L}},
  \widehat{\sigma}_{\mathrm{R}}$ (`cor:sigma-CI-2`).
- `ciGeneral4`, `cUnknownSigma`, `prop_unknown_sigma_2_a`, `ciGeneral4_mem_ciClassGaussian`,
  `prop_unknown_sigma_2_b_explicit`, `prop_unknown_sigma_2`: adaptive confidence interval
  $\widehat{\mathrm{CI}}_{n,\epsilon_1,\epsilon_2,\alpha}^{(4)}$ (`eq:gaussian-general-CI-b`) with
  uniform $1 - \alpha$ coverage across all $\sigma > 0$ and minimax length bound
  (`prop:unknown-sigma-2`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2609_28336

/-! ### Unknown `σ`, Known `ε₁, ε₂` Upper Bound (`lemma:sigma-ub-2`, `cor:sigma-CI-2`,
`prop:unknown-sigma-2`, Appendix C.2.1) -/

section UnknownSigmaKnownEps

/-- Threshold choice $t'_{n,\epsilon_1,\epsilon_2,\alpha} \ge 1$ for unknown $\sigma$ and known
$\epsilon_1, \epsilon_2$ (`eq:t'-defn-2`). -/
def tPrimeGeneral (n : ℕ) (ε₁ ε₂ α : ℝ) : ℝ :=
  Real.sqrt (max 1 ((Real.log (n * ε₂ ^ 2 / (1 - ε₁)) - Real.log (Real.log (48 / α))) / 2))

lemma tPrimeGeneral_def (n : ℕ) (ε₁ ε₂ α : ℝ) :
    tPrimeGeneral n ε₁ ε₂ α =
      Real.sqrt
        (max 1 ((Real.log (n * ε₂ ^ 2 / (1 - ε₁)) - Real.log (Real.log (48 / α))) / 2)) := by
  unfold tPrimeGeneral; rfl

lemma one_le_tPrimeGeneral (n : ℕ) (ε₁ ε₂ α : ℝ) : 1 ≤ tPrimeGeneral n ε₁ ε₂ α := by
  rw [tPrimeGeneral_def]; exact Real.one_le_sqrt.mpr (le_max_left 1 _)

private lemma tPrimeGeneral_eq_tStar (n : ℕ) (ε₁ ε₂ α : ℝ) :
    tPrimeGeneral n ε₁ ε₂ α = tStarGeneral n (α / 3) ε₁ ε₂ 1 := by
  rw [tPrimeGeneral_def, tStarGeneral_def, show (48 : ℝ) / α = 16 / (α / 3) by ring]

private lemma alpha_third_setup {n : ℕ} (_hn : 1 ≤ n) {α ε₁ ε₂ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (_hε₂ : 0 ≤ ε₂)
    (h12 : ε₁ + ε₂ ≤ 1 - 4 * Real.logb 2 (24 / α) / n) :
    0 < α / 3 ∧ α / 3 ≤ 1 ∧ ε₁ + ε₂ ≤ 1 - 4 * Real.logb 2 (8 / (α / 3)) / n ∧
      ε₁ + ε₂ ≤ 1 - Real.log (16 / (α / 3)) / n ∧ 1 < Real.log (16 / (α / 3)) ∧
      1 < Real.log (Real.log (16 / (α / 3))) ∧ ε₁ + ε₂ < 1 ∧ ε₁ < 1 := by
  have hβ0 : 0 < α / 3 := by positivity
  have hβ1 : α / 3 ≤ 1 := by linarith
  obtain ⟨hlog16, hll⟩ := log_sixteen_div_le_four_logb hβ0 hβ1
  have hn_pos : (0 : ℝ) < n := by positivity
  have hL_pos : 0 < Real.log (16 / (α / 3)) := Real.log_pos (by rw [one_lt_div hβ0]; linarith)
  have h1L : 1 < Real.log (16 / (α / 3)) := by
    by_contra hle; push Not at hle; linarith [Real.log_nonpos hL_pos.le hle]
  have h12_8 : ε₁ + ε₂ ≤ 1 - 4 * Real.logb 2 (8 / (α / 3)) / n := by
    rwa [show (8 : ℝ) / (α / 3) = 24 / α by ring]
  have h12_β : ε₁ + ε₂ ≤ 1 - Real.log (16 / (α / 3)) / n :=
    h12_8.trans (sub_le_sub_left (div_le_div_of_nonneg_right hlog16 hn_pos.le) 1)
  have h12_lt1 : ε₁ + ε₂ < 1 := by linarith [div_pos hL_pos hn_pos]
  exact ⟨hβ0, hβ1, h12_8, h12_β, h1L, hll, h12_lt1, by linarith⟩

/-- Explicit-constant form of Lemma `lemma:sigma-ub-2` using `cUnivGeneral`. -/
theorem sigma_ub_2_explicit {n : ℕ} (hn : 1 ≤ n) {σ α ε₁ ε₂ : ℝ}
    (hσ : 0 < σ) (hα0 : 0 < α) (hα_lo : cUnivGeneral / (n * (1 - ε₁)) ≤ α) (hα1 : α ≤ 1)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (h12 : ε₁ + ε₂ ≤ 1 - 4 * Real.logb 2 (24 / α) / n) (θ : ℝ)
    {M : Measure RStar} (hM : M ∈ realisableModel (normalDist θ σ) ε₁ ε₂) :
    ENNReal.ofReal (1 - α / 6) ≤ (Measure.pi fun _ : Fin n ↦ M)
      {z | QnMinus z (qGeneral3 n ε₁ (α / 3) (tPrimeGeneral n ε₁ ε₂ α)) -
          QnPlus z (qGeneral3 n ε₁ (α / 3) (tPrimeGeneral n ε₁ ε₂ α)) +
          ((2 * σ * tPrimeGeneral n ε₁ ε₂ α : ℝ) : EReal) ≤
        ((2 * cGeneral (α / 3) * σ *
          (1 / Real.sqrt (n * (1 - ε₁)) +
            Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) /
              Real.sqrt (max 1 (Real.log (n * ε₂ ^ 2 / (1 - ε₁))))) : ℝ) : EReal)} := by
  have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
  obtain ⟨hβ0, hβ1, _, h12_β, _, _, h12_lt1, hε₁_lt1⟩ := alpha_third_setup hn hα0 hα1 hε₂ h12
  have hN_pos : 0 < (n : ℝ) * (1 - ε₁) := mul_pos (by positivity) (sub_pos.mpr hε₁_lt1)
  have h50 : 50000000 / ((n : ℝ) * (1 - ε₁)) ≤ α / 3 := by
    rw [cUnivGeneral_def] at hα_lo; rw [div_le_iff₀ hN_pos] at hα_lo ⊢; linarith
  have hbad := qDiff_master_bad hn hσ hβ0 hβ1 h50 hε₁ hε₂ h12_β (Or.inr rfl) θ hM
  rw [show (α / 3) / 2 = α / 6 by ring] at hbad
  refine (ofReal_one_sub_le_measure_of_compl_le _ (by positivity) hbad).trans (measure_mono ?_)
  intro z hz; change qDiffGood n σ (α / 3) ε₁ ε₂ 1 z at hz
  have hnn : 0 ≤ cGeneral (α / 3) * σ * generalRate n ε₁ ε₂ :=
    mul_nonneg (mul_nonneg (zero_le_one.trans one_le_cGeneral) hσ.le)
      (generalRate_nonneg hε₂ h12_lt1)
  rw [qDiffGood_def, ← tPrimeGeneral_eq_tStar] at hz
  refine hz.trans (EReal.coe_le_coe_iff.mpr ?_)
  rw [← generalRate_def]; linarith

/-- Lemma `lemma:sigma-ub-2` (Appendix C.2.1): high-probability upper bound on
$Q_n^- - Q_n^+ + 2\sigma t'_{n,\epsilon_1,\epsilon_2,\alpha}$. -/
theorem sigma_ub_2 :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {σ α ε₁ ε₂ : ℝ}, 0 < σ → 0 < α →
      C / (n * (1 - ε₁)) ≤ α → α ≤ 1 → 0 ≤ ε₁ → 0 ≤ ε₂ →
      ε₁ + ε₂ ≤ 1 - 4 * Real.logb 2 (24 / α) / n → ∀ (θ : ℝ) {M : Measure RStar},
      M ∈ realisableModel (normalDist θ σ) ε₁ ε₂ →
      ENNReal.ofReal (1 - α / 6) ≤ (Measure.pi fun _ : Fin n ↦ M)
        {z | QnMinus z (qGeneral3 n ε₁ (α / 3) (tPrimeGeneral n ε₁ ε₂ α)) -
            QnPlus z (qGeneral3 n ε₁ (α / 3) (tPrimeGeneral n ε₁ ε₂ α)) +
            ((2 * σ * tPrimeGeneral n ε₁ ε₂ α : ℝ) : EReal) ≤
          ((2 * cGeneral (α / 3) * σ *
            (1 / Real.sqrt (n * (1 - ε₁)) +
              Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) /
                Real.sqrt (max 1 (Real.log (n * ε₂ ^ 2 / (1 - ε₁))))) : ℝ) : EReal)} :=
  ⟨cUnivGeneral, cUnivGeneral_pos, fun hn _ _ _ _ hσ hα0 hα_lo hα1 hε₁ hε₂ h12 θ _ hM ↦
    sigma_ub_2_explicit hn hσ hα0 hα_lo hα1 hε₁ hε₂ h12 θ hM⟩

/-- Relative-error rate $r_{n,\epsilon_1,\epsilon_2,\alpha}$ for scale estimation
(`eq:r-n-eps12-alpha`). -/
def rGeneral (n : ℕ) (ε₁ ε₂ α : ℝ) : ℝ :=
  (cGeneral (α / 3) / tPrimeGeneral n ε₁ ε₂ α) *
    (1 / Real.sqrt (n * (1 - ε₁)) +
      Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) /
        Real.sqrt (max 1 (Real.log (n * ε₂ ^ 2 / (1 - ε₁)))))

lemma rGeneral_def (n : ℕ) (ε₁ ε₂ α : ℝ) :
    rGeneral n ε₁ ε₂ α = (cGeneral (α / 3) / tPrimeGeneral n ε₁ ε₂ α) *
      (1 / Real.sqrt (n * (1 - ε₁)) + Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) /
        Real.sqrt (max 1 (Real.log (n * ε₂ ^ 2 / (1 - ε₁))))) := by
  unfold rGeneral; rfl

/-- Lower scale estimator $\widehat{\sigma}_{\mathrm{L}}$ (`eq:sigma-hat-2`). -/
def sigmaHatL (n : ℕ) (ε₁ ε₂ α : ℝ) (z : Fin n → RStar) : EReal :=
  (QnPlus z (qGeneral3 n ε₁ (α / 3) (tPrimeGeneral n ε₁ ε₂ α)) -
    QnMinus z (qGeneral3 n ε₁ (α / 3) (tPrimeGeneral n ε₁ ε₂ α))) /
    ((2 * tPrimeGeneral n ε₁ ε₂ α : ℝ) : EReal)

lemma sigmaHatL_def (n : ℕ) (ε₁ ε₂ α : ℝ) (z : Fin n → RStar) :
    sigmaHatL n ε₁ ε₂ α z =
      (QnPlus z (qGeneral3 n ε₁ (α / 3) (tPrimeGeneral n ε₁ ε₂ α)) -
        QnMinus z (qGeneral3 n ε₁ (α / 3) (tPrimeGeneral n ε₁ ε₂ α))) /
        ((2 * tPrimeGeneral n ε₁ ε₂ α : ℝ) : EReal) := by
  unfold sigmaHatL; rfl

/-- Upper scale estimator $\widehat{\sigma}_{\mathrm{R}} =
\widehat{\sigma}_{\mathrm{L}} / (1 - r_{n,\epsilon_1,\epsilon_2,\alpha})_+$
(`eq:hat-sigma-R`). -/
def sigmaHatR (n : ℕ) (ε₁ ε₂ α : ℝ) (z : Fin n → RStar) : EReal :=
  if 1 - rGeneral n ε₁ ε₂ α ≤ 0 then ⊤
  else sigmaHatL n ε₁ ε₂ α z / ((1 - rGeneral n ε₁ ε₂ α : ℝ) : EReal)

lemma sigmaHatR_def (n : ℕ) (ε₁ ε₂ α : ℝ) (z : Fin n → RStar) :
    sigmaHatR n ε₁ ε₂ α z = if 1 - rGeneral n ε₁ ε₂ α ≤ 0 then ⊤
      else sigmaHatL n ε₁ ε₂ α z / ((1 - rGeneral n ε₁ ε₂ α : ℝ) : EReal) := by
  unfold sigmaHatR; rfl

private lemma rGeneral_le_nine_tenths_imp {n : ℕ} (hn : 1 ≤ n) {α ε₁ ε₂ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (_hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (h12 : ε₁ + ε₂ ≤ 1 - 4 * Real.logb 2 (24 / α) / n) (hr : rGeneral n ε₁ ε₂ α ≤ 9 / 10) :
    6400 * Real.exp 2 * Real.log (16 / (α / 3)) ≤ n * (1 - ε₁) ∧ ¬ condCase4 n (α / 3) ε₁ ε₂ := by
  obtain ⟨_, _, _, _, h1L, hll, h12_lt1, hε₁_lt1⟩ := alpha_third_setup hn hα0 hα1 hε₂ h12
  let β := α / 3; let L := Real.log (16 / β); let N := (n : ℝ) * (1 - ε₁)
  let X := (n : ℝ) * ε₂ ^ 2 / (1 - ε₁); let t' := tPrimeGeneral n ε₁ ε₂ α
  have hlogL_pos : 0 < Real.log L := zero_lt_one.trans hll
  have hL_pos : 0 < L := zero_lt_one.trans h1L
  have h1e_pos : 0 < 1 - ε₁ := sub_pos.mpr hε₁_lt1
  have hN_pos : 0 < N := mul_pos (by positivity) h1e_pos
  have ht'_pos : 0 < t' := zero_lt_one.trans_le (one_le_tPrimeGeneral n ε₁ ε₂ α)
  have ht'_eq : t' = Real.sqrt (max 1 ((Real.log X - Real.log L) / 2)) := by
    rw [show t' = tPrimeGeneral n ε₁ ε₂ α from rfl, tPrimeGeneral_eq_tStar, tStarGeneral_def]
  have hcG_nn : 0 ≤ cGeneral β := zero_le_one.trans one_le_cGeneral
  have hcG_ge : 60000 * Real.sqrt L ≤ cGeneral β := by
    rw [cGeneral_def]; exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt
      (Real.log_le_log (by positivity) (by gcongr; norm_num))).trans (le_max_right 1 _))
      (by norm_num)
  have hr_eq : rGeneral n ε₁ ε₂ α = (cGeneral β / t') * generalRate n ε₁ ε₂ := by
    rw [rGeneral_def, generalRate_def]
  refine ⟨?_, ?_⟩
  · by_contra hN_lt; push Not at hN_lt; change N < 6400 * Real.exp 2 * L at hN_lt
    have he2 : Real.exp 2 < 9 := by
      rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    have hN_57600 : N < 57600 * L := by nlinarith
    have he16 : (57600 : ℝ) < Real.exp 16 :=
      lt_of_lt_of_le (by norm_num : (57600 : ℝ) < 2 ^ 16) ((pow_le_pow_left₀ zero_le_two
        (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1) 16).trans_eq
        (by rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one]))
    have ht'_le3 : t' ≤ 3 := by
      have hmax9 : max 1 ((Real.log X - Real.log L) / 2) ≤ 9 := by
        refine max_le (by norm_num) ?_
        by_cases hε₂0 : ε₂ = 0
        · rw [show X = 0 by simp [X, hε₂0], Real.log_zero]; linarith
        · have hε₂_pos : 0 < ε₂ := lt_of_le_of_ne hε₂ (Ne.symm hε₂0)
          have hX_pos : 0 < X := by dsimp [X]; positivity
          have hx1 : ε₂ / (1 - ε₁) < 1 := (div_lt_one h1e_pos).mpr (by linarith)
          have hX_le_N : X ≤ N := by
            rw [show X = N * (ε₂ / (1 - ε₁)) ^ 2 by dsimp [X, N]; field_simp [h1e_pos.ne']]
            exact mul_le_of_le_one_right hN_pos.le (by nlinarith [div_nonneg hε₂ h1e_pos.le])
          have hlogX : Real.log X < 16 + Real.log L := (Real.log_lt_log hX_pos (hX_le_N.trans_lt
            (hN_57600.trans (mul_lt_mul_of_pos_right he16 hL_pos)))).trans_eq
            (by rw [Real.log_mul (Real.exp_pos _).ne' hL_pos.ne', Real.log_exp])
          linarith
      exact (ht'_eq ▸ Real.sqrt_le_sqrt hmax9).trans_eq
        (by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    have hsqN : Real.sqrt N ≤ 240 * Real.sqrt L := by
      rw [show (240 : ℝ) = Real.sqrt (240 ^ 2) by rw [Real.sqrt_sq (by norm_num)],
        ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    have h1 : 60000 * Real.sqrt L / (3 * Real.sqrt N) ≤ rGeneral n ε₁ ε₂ α := by
      rw [hr_eq, show 60000 * Real.sqrt L / (3 * Real.sqrt N) =
        (60000 * Real.sqrt L / 3) * (1 / Real.sqrt N) by ring]
      exact mul_le_mul (div_le_div₀ hcG_nn hcG_ge ht'_pos ht'_le3)
        (generalRate_ge_left hε₂ h12_lt1) (by positivity) (div_nonneg hcG_nn ht'_pos.le)
    have h2 : (1 : ℝ) < 60000 * Real.sqrt L / (3 * Real.sqrt N) := by
      rw [one_lt_div (by positivity)]; nlinarith [Real.sqrt_pos.mpr hL_pos]
    linarith
  · intro h4; obtain ⟨hx80, hlog200⟩ := (condCase4_def n β ε₁ ε₂).mp h4
    let B := Real.log ((1 - ε₁) / (1 - ε₁ - ε₂))
    change (Real.log X - Real.log L) / 200 < B at hlog200
    have hx1 : ε₂ / (1 - ε₁) < 1 := (div_lt_one h1e_pos).mpr (by linarith)
    have hx_le_B : ε₂ / (1 - ε₁) ≤ B := by
      dsimp [B]; rw [show (1 - ε₁) / (1 - ε₁ - ε₂) = (1 - ε₂ / (1 - ε₁))⁻¹ by
        rw [← inv_div]; field_simp [h1e_pos.ne'], Real.log_inv]
      linarith [Real.log_le_sub_one_of_pos (sub_pos.mpr hx1)]
    have hB_pos : 0 < B := lt_trans (by norm_num) (hx80.trans_le hx_le_B)
    have hll' : 1 < Real.log L := by simpa [L, β] using hll
    have h1L' : 1 < L := by simpa [L, β] using h1L
    have hprod_lt : t' * Real.sqrt (max 1 (Real.log X)) < 60000 * Real.sqrt L * B := by
      by_cases hX : Real.log X ≤ 2 * Real.log L
      · have ht'_le : t' ≤ Real.sqrt (Real.log L) :=
          ht'_eq ▸ Real.sqrt_le_sqrt (max_le hll'.le (by linarith [hlogL_pos]))
        have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
        have hsqX_le : Real.sqrt (max 1 (Real.log X)) ≤ 2 * Real.sqrt (Real.log L) :=
          (Real.sqrt_le_sqrt (max_le (by linarith) hX)).trans
            ((Real.sqrt_mul zero_le_two _).trans_le
              (mul_le_mul_of_nonneg_right hsq2 (Real.sqrt_nonneg _)))
        have hlogL_le : Real.log L ≤ 2 * Real.sqrt L :=
          le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
            ((log_sq_le_four_mul h1L'.le).trans_eq
              (by rw [mul_pow, Real.sq_sqrt hL_pos.le]; norm_num))
        have hmul : t' * Real.sqrt (max 1 (Real.log X)) ≤ 2 * Real.log L :=
          (mul_le_mul ht'_le hsqX_le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq
            (by rw [mul_left_comm, ← Real.sqrt_mul hlogL_pos.le, Real.sqrt_mul_self hlogL_pos.le])
        have h4 : 4 * Real.sqrt L < 60000 * Real.sqrt L * (1 / 80) := by
          nlinarith [Real.sqrt_pos.mpr hL_pos]
        exact hmul.trans_lt ((by linarith : 2 * Real.log L ≤ 4 * Real.sqrt L).trans_lt
          (h4.trans_le (by gcongr; exact (hx80.trans_le hx_le_B).le)))
      · push Not at hX; have h1X : 1 ≤ Real.log X := by linarith
        have ht'_le : t' ≤ Real.sqrt (Real.log X) :=
          ht'_eq ▸ Real.sqrt_le_sqrt (max_le h1X (by linarith [hlogL_pos]))
        have hmul : t' * Real.sqrt (max 1 (Real.log X)) ≤ Real.log X := by
          rw [max_eq_right h1X]; exact (mul_le_mul_of_nonneg_right ht'_le
            (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (zero_le_one.trans h1X))
        have hsqL_ge1 : 1 ≤ Real.sqrt L := Real.one_le_sqrt.mpr h1L'.le
        calc t' * Real.sqrt (max 1 (Real.log X)) < 400 * (1 * B) := by linarith [hlogL_pos]
          _ ≤ 400 * (Real.sqrt L * B) := by gcongr
          _ < 60000 * Real.sqrt L * B := by linarith [mul_pos (Real.sqrt_pos.mpr hL_pos) hB_pos]
    have hden_pos : 0 < t' * Real.sqrt (max 1 (Real.log X)) :=
      mul_pos ht'_pos (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)))
    have h1 : 60000 * Real.sqrt L * B / (t' * Real.sqrt (max 1 (Real.log X))) ≤
        rGeneral n ε₁ ε₂ α := by
      rw [hr_eq, show 60000 * Real.sqrt L * B / (t' * Real.sqrt (max 1 (Real.log X))) =
        (60000 * Real.sqrt L / t') * (B / Real.sqrt (max 1 (Real.log X))) by ring]
      exact mul_le_mul (div_le_div_of_nonneg_right hcG_ge ht'_pos.le)
        (generalRate_ge_right n ε₁ ε₂) (by positivity) (div_nonneg hcG_nn ht'_pos.le)
    linarith [((one_lt_div hden_pos).mpr hprod_lt).trans_le h1]

private def sigmaGoodEvent (n : ℕ) (σ ε₁ ε₂ α : ℝ) (z : Fin n → RStar) : Prop :=
  let t' := tPrimeGeneral n ε₁ ε₂ α; let p := qGeneral3 n ε₁ (α / 3) t'
  (obsSet z).Nonempty ∧
    0 ≤ QnMinus z p - QnPlus z p + ((2 * σ * t' : ℝ) : EReal) ∧
    QnMinus z p - QnPlus z p + ((2 * σ * t' : ℝ) : EReal) ≤
      ((cGeneral (α / 3) * σ * generalRate n ε₁ ε₂ : ℝ) : EReal) ∧
    0 ≤ (σ - (sigmaHatL n ε₁ ε₂ α z).toReal) / σ ∧
    (σ - (sigmaHatL n ε₁ ε₂ α z).toReal) / σ ≤ rGeneral n ε₁ ε₂ α ∧
    sigmaHatL n ε₁ ε₂ α z ≤ (σ : EReal) ∧ (σ : EReal) ≤ sigmaHatR n ε₁ ε₂ α z

private lemma sigmaGoodEvent_real_bounds {n : ℕ} {σ ε₁ ε₂ α : ℝ}
    (hσ : 0 < σ) (hε₂ : 0 ≤ ε₂) (h12_lt1 : ε₁ + ε₂ < 1)
    (hr : rGeneral n ε₁ ε₂ α ≤ 9 / 10) {z : Fin n → RStar}
    (hz : sigmaGoodEvent n σ ε₁ ε₂ α z) :
    let t' := tPrimeGeneral n ε₁ ε₂ α; let p := qGeneral3 n ε₁ (α / 3) t'
    ∃ qM qP sR : ℝ, QnMinus z p = (qM : EReal) ∧ QnPlus z p = (qP : EReal) ∧
      sigmaHatR n ε₁ ε₂ α z = (sR : EReal) ∧
      qM - qP + 2 * σ * t' ≤ cGeneral (α / 3) * σ * generalRate n ε₁ ε₂ ∧
      σ ≤ sR ∧ sR - σ ≤ 10 * σ * rGeneral n ε₁ ε₂ α := by
  rcases hz with ⟨hobs, _, hqd, _, _, hsL_le, hsR_ge⟩
  let t' := tPrimeGeneral n ε₁ ε₂ α; let p := qGeneral3 n ε₁ (α / 3) t'
  have ht'_pos : 0 < t' := zero_lt_one.trans_le (one_le_tPrimeGeneral n ε₁ ε₂ α)
  obtain ⟨qM, qP, hqM, hqP⟩ := exists_coe_QnMinus_QnPlus hobs p
  have h1r_not : ¬ (1 - rGeneral n ε₁ ε₂ α ≤ 0) := by linarith
  let sL := (qP - qM) / (2 * t'); let sR := sL / (1 - rGeneral n ε₁ ε₂ α)
  have hsL_coe : sigmaHatL n ε₁ ε₂ α z = (sL : EReal) := by
    rw [sigmaHatL_def]; change (QnPlus z p - QnMinus z p) / ((2 * t' : ℝ) : EReal) = (sL : EReal)
    rw [hqP, hqM, ← EReal.coe_sub, ← EReal.coe_div]
  have hsR_coe : sigmaHatR n ε₁ ε₂ α z = (sR : EReal) := by
    rw [sigmaHatR_def]; simp only [h1r_not, ↓reduceIte, hsL_coe, ← EReal.coe_div]; rfl
  rw [hsL_coe, EReal.coe_le_coe_iff] at hsL_le; rw [hsR_coe, EReal.coe_le_coe_iff] at hsR_ge
  change QnMinus z p - QnPlus z p + ((2 * σ * t' : ℝ) : EReal) ≤ _ at hqd
  rw [hqM, hqP, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff] at hqd
  have hr_nn : 0 ≤ rGeneral n ε₁ ε₂ α := by
    rw [rGeneral_def, ← generalRate_def]
    exact mul_nonneg (div_nonneg (zero_le_one.trans one_le_cGeneral) ht'_pos.le)
      (generalRate_nonneg hε₂ h12_lt1)
  have hsR_sub : sR - σ ≤ 10 * σ * rGeneral n ε₁ ε₂ α := by
    dsimp [sR]; rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
    have h2 : (10 * σ * rGeneral n ε₁ ε₂ α + σ) * (1 - rGeneral n ε₁ ε₂ α) =
        σ + σ * rGeneral n ε₁ ε₂ α * (9 - 10 * rGeneral n ε₁ ε₂ α) := by ring
    have : 0 ≤ σ * rGeneral n ε₁ ε₂ α * (9 - 10 * rGeneral n ε₁ ε₂ α) :=
      mul_nonneg (mul_nonneg hσ.le hr_nn) (by linarith)
    linarith
  exact ⟨qM, qP, sR, hqM, hqP, hsR_coe, hqd, hsR_ge, hsR_sub⟩

private lemma sigma_CI_2_bad {n : ℕ} (hn : 1 ≤ n) {σ α ε₁ ε₂ : ℝ}
    (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hcond : cUnivGeneral / (n * (1 - ε₁)) ≤ α ∨ rGeneral n ε₁ ε₂ α ≤ 9 / 10)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (h12 : ε₁ + ε₂ ≤ 1 - 4 * Real.logb 2 (24 / α) / n) (θ : ℝ)
    {M : Measure RStar} (hM : M ∈ realisableModel (normalDist θ σ) ε₁ ε₂) :
    (Measure.pi fun _ : Fin n ↦ M) {z | sigmaGoodEvent n σ ε₁ ε₂ α z}ᶜ ≤
      ENNReal.ofReal (α / 2) := by
  have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
  obtain ⟨hβ0, hβ1, h12_8, h12_β, _, _, h12_lt1, hε₁_lt1⟩ := alpha_third_setup hn hα0 hα1 hε₂ h12
  let t' := tPrimeGeneral n ε₁ ε₂ α; let p := qGeneral3 n ε₁ (α / 3) t'
  have hp_pos : 0 < p := qGeneral3_pos n hε₁_lt1 _ _
  have ht'_pos : 0 < t' := zero_lt_one.trans_le (one_le_tPrimeGeneral n ε₁ ε₂ α)
  have hcov_bad := prop_all_param_known_2_a_bad hn hσ hβ0 hβ1 hε₁ hε₂ h12_8 θ hM
  have hqdiff_bad : (Measure.pi fun _ : Fin n ↦ M) {z | qDiffGood n σ (α / 3) ε₁ ε₂ 1 z}ᶜ ≤
      ENNReal.ofReal (α / 6) := by
    rw [show α / 6 = (α / 3) / 2 by ring]
    rcases hcond with hα_lo | hr
    · have hN_pos : 0 < (n : ℝ) * (1 - ε₁) := mul_pos (by positivity) (sub_pos.mpr hε₁_lt1)
      have h50 : 50000000 / ((n : ℝ) * (1 - ε₁)) ≤ α / 3 := by
        rw [cUnivGeneral_def] at hα_lo; rw [div_le_iff₀ hN_pos] at hα_lo ⊢; linarith
      exact qDiff_master_bad hn hσ hβ0 hβ1 h50 hε₁ hε₂ h12_β (Or.inr rfl) θ hM
    · obtain ⟨hN, hnot4⟩ := rGeneral_le_nine_tenths_imp hn hα0 hα1 hε₁ hε₂ h12 hr
      exact qDiff_cases123_bad hn hσ hβ0 hβ1 hε₁ hε₂ h12_β hN (Or.inr rfl) hnot4 θ hM
  have hsub : {z : Fin n → RStar | sigmaGoodEvent n σ ε₁ ε₂ α z}ᶜ ⊆
      {z | ∀ t : ℝ, 0 ≤ t → θ ∈ (ciGeneral3 n σ ε₁ (α / 3) t).set z}ᶜ ∪
        {z | qDiffGood n σ (α / 3) ε₁ ε₂ 1 z}ᶜ := by
    intro z hz; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hz
    by_contra hgood; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or,
      Classical.not_not] at hgood
    rcases hgood with ⟨hcov, hqd⟩
    change qDiffGood n σ (α / 3) ε₁ ε₂ 1 z at hqd
    rw [qDiffGood_def, ← tPrimeGeneral_eq_tStar] at hqd
    have hobs := obsSet_nonempty_of_qDiff_le hp_pos hqd
    obtain ⟨qM, qP, hqM, hqP⟩ := exists_coe_QnMinus_QnPlus hobs p
    have hmem := hcov t' ht'_pos.le
    rw [ConfidenceInterval.mem_set_iff, ciGeneral3_lower_of_lt_one n σ hε₁_lt1,
      ciGeneral3_upper_of_lt_one n σ hε₁_lt1] at hmem
    change QnPlus z p - ((σ * t' : ℝ) : EReal) ≤ (θ : EReal) ∧
      (θ : EReal) ≤ QnMinus z p + ((σ * t' : ℝ) : EReal) at hmem
    rw [hqP, ← EReal.coe_sub, EReal.coe_le_coe_iff, hqM, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hmem
    have hqd' := hqd; rw [hqM, hqP, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff] at hqd'
    let sL := (qP - qM) / (2 * t')
    have hsL_coe : sigmaHatL n ε₁ ε₂ α z = (sL : EReal) := by
      rw [sigmaHatL_def]; change (QnPlus z p - QnMinus z p) / ((2 * t' : ℝ) : EReal) = (sL : EReal)
      rw [hqP, hqM, ← EReal.coe_sub, ← EReal.coe_div]
    have hdiff_sL : σ - sL = (qM - qP + 2 * σ * t') / (2 * t') := by
      dsimp [sL]; field_simp [ht'_pos.ne']; ring
    have hrel0 : 0 ≤ (σ - sL) / σ := by
      have : 0 ≤ qM - qP + 2 * σ * t' := by linarith
      rw [hdiff_sL]; positivity
    have hrel_ub : (σ - sL) / σ ≤ rGeneral n ε₁ ε₂ α := by
      rw [hdiff_sL, rGeneral_def, ← generalRate_def]
      change ((qM - qP + 2 * σ * t') / (2 * t')) / σ ≤
        (cGeneral (α / 3) / t') * generalRate n ε₁ ε₂
      rw [div_div, div_le_iff₀ (by positivity)]
      have hprod_nn : 0 ≤ (cGeneral (α / 3) / t') * generalRate n ε₁ ε₂ * (2 * t' * σ) :=
        mul_nonneg (mul_nonneg (div_nonneg (zero_le_one.trans one_le_cGeneral) ht'_pos.le)
          (generalRate_nonneg (n := n) hε₂ h12_lt1)) (by positivity)
      calc qM - qP + 2 * σ * t' ≤ cGeneral (α / 3) * σ * generalRate n ε₁ ε₂ := hqd'
        _ = (cGeneral (α / 3) / t') * generalRate n ε₁ ε₂ * (2 * t' * σ) / 2 := by
            field_simp [ht'_pos.ne']
        _ ≤ (cGeneral (α / 3) / t') * generalRate n ε₁ ε₂ * (2 * t' * σ) := by linarith
    have hsL_le : sigmaHatL n ε₁ ε₂ α z ≤ (σ : EReal) := by
      rw [hsL_coe, EReal.coe_le_coe_iff]
      have := mul_nonneg hrel0 hσ.le; rw [div_mul_cancel₀ _ hσ.ne'] at this; linarith
    have hsR_ge : (σ : EReal) ≤ sigmaHatR n ε₁ ε₂ α z := by
      rw [sigmaHatR_def]; split_ifs with h1r
      · exact le_top
      · push Not at h1r; rw [hsL_coe, ← EReal.coe_div, EReal.coe_le_coe_iff, le_div_iff₀ h1r]
        have := (div_le_iff₀ hσ).mp hrel_ub; linarith
    apply hz; refine ⟨hobs, ?_, hqd, ?_, ?_, hsL_le, hsR_ge⟩
    · rw [hqM, hqP, ← EReal.coe_sub, ← EReal.coe_add]; exact EReal.coe_nonneg.mpr (by linarith)
    · rwa [hsL_coe, EReal.toReal_coe]
    · rwa [hsL_coe, EReal.toReal_coe]
  exact compl_union_ofReal_le _ hsub hcov_bad hqdiff_bad (by positivity) (by positivity)
    (by linarith)

/-- Explicit-constant form of Corollary `cor:sigma-CI-2` using `cUnivGeneral`. -/
theorem cor_sigma_CI_2_explicit {n : ℕ} (hn : 1 ≤ n) {σ α ε₁ ε₂ : ℝ}
    (hσ : 0 < σ) (hα0 : 0 < α) (hα_lo : cUnivGeneral / (n * (1 - ε₁)) ≤ α) (hα1 : α ≤ 1)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (h12 : ε₁ + ε₂ ≤ 1 - 4 * Real.logb 2 (24 / α) / n) (θ : ℝ)
    {M : Measure RStar} (hM : M ∈ realisableModel (normalDist θ σ) ε₁ ε₂) :
    ENNReal.ofReal (1 - α / 2) ≤ (Measure.pi fun _ : Fin n ↦ M)
      {z | (obsSet z).Nonempty ∧
        0 ≤ (σ - (sigmaHatL n ε₁ ε₂ α z).toReal) / σ ∧
        (σ - (sigmaHatL n ε₁ ε₂ α z).toReal) / σ ≤ rGeneral n ε₁ ε₂ α ∧
        sigmaHatL n ε₁ ε₂ α z ≤ (σ : EReal) ∧ (σ : EReal) ≤ sigmaHatR n ε₁ ε₂ α z} :=
  let _ := realisableModel.isProbabilityMeasure hM
  (ofReal_one_sub_le_measure_of_compl_le _ (by positivity)
    (sigma_CI_2_bad hn hσ hα0 hα1 (Or.inl hα_lo) hε₁ hε₂ h12 θ hM)).trans
    (measure_mono fun _ ⟨hobs, _, _, hr0, hr1, hsL, hsR⟩ ↦ ⟨hobs, hr0, hr1, hsL, hsR⟩)

/-- Corollary `cor:sigma-CI-2` (Appendix C.2.1): relative accuracy of
$\widehat{\sigma}_{\mathrm{L}}$ and bracketing
$\widehat{\sigma}_{\mathrm{L}} \le \sigma \le \widehat{\sigma}_{\mathrm{R}}$ with probability at
least $1 - \alpha / 2$. -/
theorem cor_sigma_CI_2 :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {σ α ε₁ ε₂ : ℝ}, 0 < σ → 0 < α →
      C / (n * (1 - ε₁)) ≤ α → α ≤ 1 → 0 ≤ ε₁ → 0 ≤ ε₂ →
      ε₁ + ε₂ ≤ 1 - 4 * Real.logb 2 (24 / α) / n → ∀ (θ : ℝ) {M : Measure RStar},
      M ∈ realisableModel (normalDist θ σ) ε₁ ε₂ →
      ENNReal.ofReal (1 - α / 2) ≤ (Measure.pi fun _ : Fin n ↦ M)
        {z | (obsSet z).Nonempty ∧
          0 ≤ (σ - (sigmaHatL n ε₁ ε₂ α z).toReal) / σ ∧
          (σ - (sigmaHatL n ε₁ ε₂ α z).toReal) / σ ≤ rGeneral n ε₁ ε₂ α} ∧
      ENNReal.ofReal (1 - α / 2) ≤ (Measure.pi fun _ : Fin n ↦ M)
        {z | sigmaHatL n ε₁ ε₂ α z ≤ (σ : EReal) ∧ (σ : EReal) ≤ sigmaHatR n ε₁ ε₂ α z} :=
  ⟨cUnivGeneral, cUnivGeneral_pos, fun hn _ _ _ _ hσ hα0 hα_lo hα1 hε₁ hε₂ h12 θ _ hM ↦
    let h := cor_sigma_CI_2_explicit hn hσ hα0 hα_lo hα1 hε₁ hε₂ h12 θ hM
    ⟨h.trans (measure_mono fun _ hz ↦ ⟨hz.1, hz.2.1, hz.2.2.1⟩),
      h.trans (measure_mono fun _ hz ↦ hz.2.2.2)⟩⟩

private lemma measurable_sigmaHatR_of_pos {n : ℕ} {ε₁ ε₂ α : ℝ}
    (hq : 0 < qGeneral3 n ε₁ (α / 3) (tPrimeGeneral n ε₁ ε₂ α)) :
    Measurable (sigmaHatR n ε₁ ε₂ α) := by
  have hL : Measurable (sigmaHatL n ε₁ ε₂ α) := by
    rw [show sigmaHatL n ε₁ ε₂ α = fun z ↦ (((2 * tPrimeGeneral n ε₁ ε₂ α : ℝ) : EReal))⁻¹ *
        (QnPlus z (qGeneral3 n ε₁ (α / 3) (tPrimeGeneral n ε₁ ε₂ α)) -
          QnMinus z (qGeneral3 n ε₁ (α / 3) (tPrimeGeneral n ε₁ ε₂ α))) by
      ext z; rw [sigmaHatL_def, EReal.div_eq_inv_mul]]
    exact measurable_const.mul ((measurable_QnPlus hq.le).sub (measurable_QnMinus hq))
  by_cases h1r : 1 - rGeneral n ε₁ ε₂ α ≤ 0
  · rw [show sigmaHatR n ε₁ ε₂ α = fun _ ↦ ⊤ by ext z; simp [sigmaHatR_def, h1r]]
    exact measurable_const
  · rw [show sigmaHatR n ε₁ ε₂ α = fun z ↦
        (((1 - rGeneral n ε₁ ε₂ α : ℝ) : EReal))⁻¹ * sigmaHatL n ε₁ ε₂ α z by
      ext z; simp [sigmaHatR_def, h1r, EReal.div_eq_inv_mul]]
    exact measurable_const.mul hL

/-- Confidence interval $\widehat{\mathrm{CI}}_{n,\epsilon_1,\epsilon_2,\alpha}^{(4)}$ for unknown
$\sigma > 0$ and known $\epsilon_1, \epsilon_2$ (`eq:gaussian-general-CI-b`). -/
def ciGeneral4 (n : ℕ) (ε₁ ε₂ α : ℝ) : ConfidenceInterval n where
  lower z := if rGeneral n ε₁ ε₂ α ≤ 9 / 10 then
      if 0 < qGeneral3 n ε₁ (α / 3) (tPrimeGeneral n ε₁ ε₂ α) then
        if (obsSet z).Nonempty then
          QnPlus z (qGeneral3 n ε₁ (α / 3) (tPrimeGeneral n ε₁ ε₂ α)) -
            sigmaHatR n ε₁ ε₂ α z * ((tPrimeGeneral n ε₁ ε₂ α : ℝ) : EReal)
        else ⊥ else ⊥ else Zmin z
  upper z := if rGeneral n ε₁ ε₂ α ≤ 9 / 10 then
      if 0 < qGeneral3 n ε₁ (α / 3) (tPrimeGeneral n ε₁ ε₂ α) then
        if (obsSet z).Nonempty then
          QnMinus z (qGeneral3 n ε₁ (α / 3) (tPrimeGeneral n ε₁ ε₂ α)) +
            sigmaHatR n ε₁ ε₂ α z * ((tPrimeGeneral n ε₁ ε₂ α : ℝ) : EReal)
        else ⊤ else ⊤ else Zmax z
  measurable_lower := by
    split_ifs with hr hq
    · exact Measurable.ite (measurableSet_obsSet_nonempty n)
        ((measurable_QnPlus hq.le).sub ((measurable_sigmaHatR_of_pos hq).mul measurable_const))
        measurable_const
    · exact measurable_const
    · exact measurable_Zmin
  measurable_upper := by
    split_ifs with hr hq
    · exact Measurable.ite (measurableSet_obsSet_nonempty n)
        ((measurable_QnMinus hq).add ((measurable_sigmaHatR_of_pos hq).mul measurable_const))
        measurable_const
    · exact measurable_const
    · exact measurable_Zmax

lemma ciGeneral4_def (n : ℕ) (ε₁ ε₂ α : ℝ) :
    (ciGeneral4 n ε₁ ε₂ α).lower = (fun z ↦ if rGeneral n ε₁ ε₂ α ≤ 9 / 10 then
          if 0 < qGeneral3 n ε₁ (α / 3) (tPrimeGeneral n ε₁ ε₂ α) then if (obsSet z).Nonempty then
            QnPlus z (qGeneral3 n ε₁ (α / 3) (tPrimeGeneral n ε₁ ε₂ α)) -
              sigmaHatR n ε₁ ε₂ α z * ((tPrimeGeneral n ε₁ ε₂ α : ℝ) : EReal)
          else ⊥ else ⊥ else Zmin z) ∧
      (ciGeneral4 n ε₁ ε₂ α).upper = fun z ↦ if rGeneral n ε₁ ε₂ α ≤ 9 / 10 then
          if 0 < qGeneral3 n ε₁ (α / 3) (tPrimeGeneral n ε₁ ε₂ α) then if (obsSet z).Nonempty then
            QnMinus z (qGeneral3 n ε₁ (α / 3) (tPrimeGeneral n ε₁ ε₂ α)) +
              sigmaHatR n ε₁ ε₂ α z * ((tPrimeGeneral n ε₁ ε₂ α : ℝ) : EReal)
          else ⊤ else ⊤ else Zmax z := by
  unfold ciGeneral4; exact ⟨rfl, rfl⟩

@[simp] lemma ciGeneral4_lower (n : ℕ) (ε₁ ε₂ α : ℝ) (z : Fin n → RStar) :
    (ciGeneral4 n ε₁ ε₂ α).lower z = if rGeneral n ε₁ ε₂ α ≤ 9 / 10 then
        if 0 < qGeneral3 n ε₁ (α / 3) (tPrimeGeneral n ε₁ ε₂ α) then if (obsSet z).Nonempty then
          QnPlus z (qGeneral3 n ε₁ (α / 3) (tPrimeGeneral n ε₁ ε₂ α)) -
            sigmaHatR n ε₁ ε₂ α z * ((tPrimeGeneral n ε₁ ε₂ α : ℝ) : EReal)
        else ⊥ else ⊥ else Zmin z := by
  unfold ciGeneral4; rfl

@[simp] lemma ciGeneral4_upper (n : ℕ) (ε₁ ε₂ α : ℝ) (z : Fin n → RStar) :
    (ciGeneral4 n ε₁ ε₂ α).upper z = if rGeneral n ε₁ ε₂ α ≤ 9 / 10 then
        if 0 < qGeneral3 n ε₁ (α / 3) (tPrimeGeneral n ε₁ ε₂ α) then if (obsSet z).Nonempty then
          QnMinus z (qGeneral3 n ε₁ (α / 3) (tPrimeGeneral n ε₁ ε₂ α)) +
            sigmaHatR n ε₁ ε₂ α z * ((tPrimeGeneral n ε₁ ε₂ α : ℝ) : EReal)
        else ⊤ else ⊤ else Zmax z := by
  unfold ciGeneral4; rfl

/-- Coverage part of Proposition `prop:unknown-sigma-2` (Appendix C.2.1): coverage at least
$1 - \alpha$ across all $\sigma > 0$. -/
theorem prop_unknown_sigma_2_a {n : ℕ} (hn : 1 ≤ n) {σ α ε₁ ε₂ : ℝ}
    (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (h12 : ε₁ + ε₂ ≤ 1 - 4 * Real.logb 2 (24 / α) / n) (θ : ℝ)
    {M : Measure RStar} (hM : M ∈ realisableModel (normalDist θ σ) ε₁ ε₂) :
    ENNReal.ofReal (1 - α) ≤
      (Measure.pi fun _ : Fin n ↦ M) {z | θ ∈ (ciGeneral4 n ε₁ ε₂ α).set z} := by
  have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
  refine ofReal_one_sub_le_measure_of_compl_le _ hα0.le ?_
  by_cases hr : rGeneral n ε₁ ε₂ α ≤ 9 / 10
  · obtain ⟨hβ0, hβ1, h12_8, _, _, _, h12_lt1, hε₁_lt1⟩ := alpha_third_setup hn hα0 hα1 hε₂ h12
    let t' := tPrimeGeneral n ε₁ ε₂ α; let p := qGeneral3 n ε₁ (α / 3) t'
    have hqp : 0 < qGeneral3 n ε₁ (α / 3) (tPrimeGeneral n ε₁ ε₂ α) := qGeneral3_pos n hε₁_lt1 _ _
    have ht'_nn : 0 ≤ t' := zero_le_one.trans (one_le_tPrimeGeneral n ε₁ ε₂ α)
    have hbad1 := sigma_CI_2_bad hn hσ hα0 hα1 (Or.inr hr) hε₁ hε₂ h12 θ hM
    have hbad2 := prop_all_param_known_2_a_bad hn hσ hβ0 hβ1 hε₁ hε₂ h12_8 θ hM
    have hsub : {z : Fin n → RStar | θ ∈ (ciGeneral4 n ε₁ ε₂ α).set z}ᶜ ⊆
        {z | sigmaGoodEvent n σ ε₁ ε₂ α z}ᶜ ∪
          {z | ∀ t : ℝ, 0 ≤ t → θ ∈ (ciGeneral3 n σ ε₁ (α / 3) t).set z}ᶜ := by
      intro z hz; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hz
      by_contra hgood; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or,
        Classical.not_not] at hgood
      rcases hgood with ⟨hzg, hcov⟩; have hobs := hzg.1
      obtain ⟨qM, qP, sR, hqM, hqP, hsR_coe, _, hsR_ge, _⟩ :=
        sigmaGoodEvent_real_bounds hσ hε₂ h12_lt1 hr hzg
      have hmem := hcov t' ht'_nn
      rw [ConfidenceInterval.mem_set_iff, ciGeneral3_lower_of_lt_one n σ hε₁_lt1,
        ciGeneral3_upper_of_lt_one n σ hε₁_lt1] at hmem
      change QnPlus z p - ((σ * t' : ℝ) : EReal) ≤ (θ : EReal) ∧
        (θ : EReal) ≤ QnMinus z p + ((σ * t' : ℝ) : EReal) at hmem
      rw [hqP, ← EReal.coe_sub, EReal.coe_le_coe_iff, hqM, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hmem
      apply hz; rw [ConfidenceInterval.mem_set_iff, ciGeneral4_lower, ciGeneral4_upper]
      simp only [hr, hqp, hobs, ↓reduceIte]
      change QnPlus z p - sigmaHatR n ε₁ ε₂ α z * ((t' : ℝ) : EReal) ≤ (θ : EReal) ∧
        (θ : EReal) ≤ QnMinus z p + sigmaHatR n ε₁ ε₂ α z * ((t' : ℝ) : EReal)
      rw [hqP, hqM, hsR_coe, ← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_add,
        EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      exact ⟨by nlinarith, by nlinarith⟩
    exact compl_union_ofReal_le _ hsub hbad1 hbad2 (by positivity) (by positivity) (by linarith)
  · have h12_8 : ε₁ + ε₂ ≤ 1 - 4 * Real.logb 2 (8 / α) / n := by
      have hlogb : Real.logb 2 (8 / α) ≤ Real.logb 2 (24 / α) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) (by gcongr; norm_num)
      exact h12.trans (sub_le_sub_left (div_le_div_of_nonneg_right (by linarith)
        (Nat.cast_nonneg n)) 1)
    have hzmax := realisableModel_Zmax_le_theta hn (θ := θ) hα0 hα1 hM h12_8
      (by rw [← ofReal_measureReal, normalDist_Ioi_self θ hσ])
    have hzmin := realisableModel_Zmin_ge_theta hn (θ := θ) hα0 hα1 hM h12_8
      (by rw [← ofReal_measureReal, normalDist_Iio_self θ hσ])
    have hsub : {z : Fin n → RStar | θ ∈ (ciGeneral4 n ε₁ ε₂ α).set z}ᶜ ⊆
        {z | Zmax z ≤ (θ : EReal)} ∪ {z | (θ : EReal) ≤ Zmin z} := by
      intro z hz; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, ConfidenceInterval.mem_set_iff,
        ciGeneral4_lower, ciGeneral4_upper, hr, ↓reduceIte, not_and_or, not_le] at hz
      exact hz.symm.imp (fun h ↦ Set.mem_ofPred_eq.mpr h.le) (fun h ↦ Set.mem_ofPred_eq.mpr h.le)
    exact compl_union_ofReal_le _ hsub hzmax hzmin (by positivity) (by positivity) (by linarith)

/-- Membership of $\widehat{\mathrm{CI}}_{n,\epsilon_1,\epsilon_2,\alpha}^{(4)}$ in
$\widehat{\mathcal{CI}}_{n,\alpha}((0, \infty), \{(\epsilon_1, \epsilon_2)\})$. -/
lemma ciGeneral4_mem_ciClassGaussian {n : ℕ} (hn : 1 ≤ n) {α ε₁ ε₂ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (h12 : ε₁ + ε₂ ≤ 1 - 4 * Real.logb 2 (24 / α) / n) :
    ciGeneral4 n ε₁ ε₂ α ∈ ciClassGaussian n α (Set.Ioi 0) {(ε₁, ε₂)} := by
  rw [mem_ciClassGaussian_iff]
  rintro θ σ hσ ε₁' ε₂' hpair M hM; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
  exact prop_unknown_sigma_2_a hn hσ hα0 hα1 hε₁ hε₂ h12 θ hM

/-- Rate constant $C_\alpha' > 0$ depending only on $\alpha$ in Proposition
`prop:unknown-sigma-2`. -/
def cUnknownSigma (α : ℝ) : ℝ :=
  max (22 * cGeneral (α / 3))
    (2 * Real.sqrt ((48 / α) / (9 / (40 * cGeneral (α / 3))) ^ 4) *
      Real.sqrt (2 * Real.log (12 * ((48 / α) / (9 / (40 * cGeneral (α / 3))) ^ 4) / α)))

lemma cUnknownSigma_def (α : ℝ) :
    cUnknownSigma α = max (22 * cGeneral (α / 3))
      (2 * Real.sqrt ((48 / α) / (9 / (40 * cGeneral (α / 3))) ^ 4) *
        Real.sqrt (2 * Real.log (12 * ((48 / α) / (9 / (40 * cGeneral (α / 3))) ^ 4) / α))) := by
  unfold cUnknownSigma; rfl

lemma cUnknownSigma_pos (α : ℝ) : 0 < cUnknownSigma α := by
  rw [cUnknownSigma_def]; have hc : 1 ≤ cGeneral (α / 3) := one_le_cGeneral
  exact lt_of_lt_of_le (by linarith) (le_max_left _ _)

private lemma unknown_sigma_large_r_det {n : ℕ} (_hn : 1 ≤ n) {α ε₁ ε₂ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (_hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (h12_lt1 : ε₁ + ε₂ < 1)
    (hr : 9 / 10 < rGeneral n ε₁ ε₂ α) :
    2 * Real.sqrt (2 * Real.log (12 * n * (1 - ε₁) / α)) ≤
      cUnknownSigma α * generalRate n ε₁ ε₂ := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have h1e_pos : 0 < 1 - ε₁ := by linarith
  let N := (n : ℝ) * (1 - ε₁); let rad := Real.sqrt (2 * Real.log (12 * n * (1 - ε₁) / α))
  let C₃ := cGeneral (α / 3); let δ := 9 / (40 * C₃); let Mα := (48 / α) / δ ^ 4
  have hN_pos : 0 < N := mul_pos hn_pos h1e_pos
  have hC₃_ge1 : 1 ≤ C₃ := one_le_cGeneral
  have hδ_pos : 0 < δ := by positivity
  have hMα_pos : 0 < Mα := by positivity
  by_cases hNM : N ≤ Mα
  · have hrad_le : rad ≤ Real.sqrt (2 * Real.log (12 * Mα / α)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by
        rw [show 12 * (n : ℝ) * (1 - ε₁) = 12 * N by dsimp [N]; ring]; gcongr)) zero_le_two)
    have hinv_le : 1 / Real.sqrt Mα ≤ generalRate n ε₁ ε₂ :=
      (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hN_pos) (Real.sqrt_le_sqrt hNM)).trans
        (generalRate_ge_left hε₂ h12_lt1)
    have hK_le : 2 * Real.sqrt Mα * Real.sqrt (2 * Real.log (12 * Mα / α)) ≤ cUnknownSigma α := by
      rw [cUnknownSigma_def]; exact le_max_right _ _
    calc 2 * rad = (2 * Real.sqrt Mα * rad) * (1 / Real.sqrt Mα) := by
          field_simp [(Real.sqrt_pos.mpr hMα_pos).ne']
      _ ≤ (2 * Real.sqrt Mα * Real.sqrt (2 * Real.log (12 * Mα / α))) * generalRate n ε₁ ε₂ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrad_le (by positivity)) hinv_le
            (by positivity) (by positivity)
      _ ≤ cUnknownSigma α * generalRate n ε₁ ε₂ :=
          mul_le_mul_of_nonneg_right hK_le (generalRate_nonneg hε₂ h12_lt1)
  · push Not at hNM
    let t' := tPrimeGeneral n ε₁ ε₂ α; let X := (n : ℝ) * ε₂ ^ 2 / (1 - ε₁)
    let x := ε₂ / (1 - ε₁); let B := Real.log ((1 - ε₁) / (1 - ε₁ - ε₂))
    have ht'_ge1 : 1 ≤ t' := one_le_tPrimeGeneral n ε₁ ε₂ α
    have h48_le : (48 : ℝ) ≤ 48 / α := (le_div_iff₀ hα0).mpr (by linarith)
    have h9C₃ : 9 * C₃ ^ 2 < N := by
      have h1 : (40 * C₃ / 9) ^ 2 ≤ (40 * C₃ / 9) ^ 4 :=
        pow_le_pow_right₀ (by linarith) (by norm_num : 2 ≤ 4)
      have h2 : C₃ ^ 2 ≤ (40 * C₃ / 9) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h4 : 48 * (40 * C₃ / 9) ^ 4 ≤ Mα := by
        have hd_inv : 1 / δ ^ 4 = (40 * C₃ / 9) ^ 4 := by
          dsimp [δ]; field_simp [(zero_lt_one.trans_le hC₃_ge1).ne']
        calc 48 * (40 * C₃ / 9) ^ 4 ≤ (48 / α) * (1 / δ ^ 4) := by
              rw [hd_inv]; exact mul_le_mul_of_nonneg_right h48_le (by positivity)
          _ = Mα := by dsimp [Mα]; ring
      exact lt_of_le_of_lt (le_trans (by linarith) h4) hNM
    have hsqN_gt : 3 * C₃ < Real.sqrt N := by
      rw [show 3 * C₃ = Real.sqrt ((3 * C₃) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
    have hterm1 : (C₃ / t') * (1 / Real.sqrt N) < 1 / 3 := by
      have hle : (C₃ / t') * (1 / Real.sqrt N) ≤ C₃ / Real.sqrt N := by
        rw [mul_one_div]; gcongr; exact div_le_self (by positivity) ht'_ge1
      exact hle.trans_lt ((div_lt_iff₀ (Real.sqrt_pos.mpr hN_pos)).mpr (by linarith))
    have hr_split : rGeneral n ε₁ ε₂ α =
        (C₃ / t') * (1 / Real.sqrt N) + (C₃ / t') * (B / Real.sqrt (max 1 (Real.log X))) := by
      rw [rGeneral_def]; ring
    have hterm2 : 9 / 20 < (C₃ / t') * (B / Real.sqrt (max 1 (Real.log X))) := by linarith
    have hB_gt : 2 * δ < B := by
      have hB_pos : 0 < B := by
        by_contra hnp; push Not at hnp
        have : (C₃ / t') * (B / Real.sqrt (max 1 (Real.log X))) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity)
            (div_nonpos_of_nonpos_of_nonneg hnp (by positivity))
        linarith
      have hprod : (C₃ / t') * (B / Real.sqrt (max 1 (Real.log X))) ≤ C₃ * B :=
        mul_le_mul (div_le_self (by positivity) ht'_ge1)
          (div_le_self hB_pos.le (Real.one_le_sqrt.mpr (le_max_left 1 (Real.log X))))
          (by positivity) (by positivity)
      dsimp [δ]; rw [show 2 * (9 / (40 * C₃)) = 9 / (20 * C₃) by ring, div_lt_iff₀ (by positivity)]
      linarith
    have hx_ge : δ ≤ x := by
      by_cases hx2 : 1 / 2 ≤ x
      · exact (show δ ≤ 1 / 2 by dsimp [δ]; rw [div_le_iff₀ (by positivity)]; linarith).trans hx2
      · push Not at hx2
        have hinv : (1 - ε₁) / (1 - ε₁ - ε₂) = 1 / (1 - x) := by
          dsimp [x]; field_simp [h1e_pos.ne']
        have hdiv_le : 1 / (1 - x) ≤ 1 + 2 * x := by
          rw [div_le_iff₀ (by linarith)]; nlinarith [div_nonneg hε₂ h1e_pos.le]
        have hB_le : B ≤ 2 * x := by
          dsimp [B]; rw [hinv]
          exact (Real.log_le_sub_one_of_pos (div_pos zero_lt_one (by linarith))).trans (by linarith)
        linarith
    have hX_ge : N * δ ^ 2 ≤ X := by
      rw [show X = N * x ^ 2 by dsimp [X, N, x]; field_simp [h1e_pos.ne']]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ_pos.le hx_ge 2) hN_pos.le
    have hX_gt_M : (48 / α) / δ ^ 2 < X := by
      rw [show (48 / α) / δ ^ 2 = Mα * δ ^ 2 by dsimp [Mα]; field_simp [hδ_pos.ne']]
      exact (mul_lt_mul_of_pos_right hNM (pow_pos hδ_pos 2)).trans_le hX_ge
    have h4_48 : 4 * (48 / α) < X := by
      have hδ_lt : δ < 1 / 4 := by dsimp [δ]; rw [div_lt_iff₀ (by positivity)]; linarith
      have hd2 : δ ^ 2 < 1 / 4 := by nlinarith
      exact ((lt_div_iff₀ (pow_pos hδ_pos 2)).mpr
        (by nlinarith [div_pos (by norm_num : (0 : ℝ) < 48) hα0])).trans hX_gt_M
    have hL48_sq : (Real.log (48 / α)) ^ 2 ≤ X :=
      (log_sq_le_four_mul (by rw [one_le_div hα0]; linarith)).trans h4_48.le
    have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
    have h2ll : 2 * Real.log (Real.log (48 / α)) ≤ Real.log X := by
      have hL48_pos : 0 < Real.log (48 / α) := Real.log_pos (by rw [one_lt_div hα0]; linarith)
      exact (Real.log_le_log (pow_pos hL48_pos 2) hL48_sq).trans_eq'
        (by rw [Real.log_pow, Nat.cast_ofNat])
    have hlogX_le_4t : Real.log X ≤ 4 * t' ^ 2 := by
      have hmax_ge : (Real.log X - Real.log (Real.log (48 / α))) / 2 ≤ t' ^ 2 := by
        dsimp [t']; rw [tPrimeGeneral_def, Real.sq_sqrt (by positivity)]; exact le_max_right 1 _
      linarith
    have h12N_le_X2 : 12 * (n : ℝ) * (1 - ε₁) / α ≤ X ^ 2 := by
      have hNd4 : 48 / α < N * δ ^ 4 := by
        rw [show 48 / α = Mα * δ ^ 4 by dsimp [Mα]; field_simp [hδ_pos.ne']]
        exact mul_lt_mul_of_pos_right hNM (pow_pos hδ_pos 4)
      calc 12 * (n : ℝ) * (1 - ε₁) / α = N * (12 / α) := by dsimp [N]; ring
        _ ≤ N * (48 / α) := mul_le_mul_of_nonneg_left (by gcongr; norm_num) hN_pos.le
        _ ≤ N * (N * δ ^ 4) := mul_le_mul_of_nonneg_left hNd4.le hN_pos.le
        _ = (N * δ ^ 2) ^ 2 := by ring
        _ ≤ X ^ 2 := pow_le_pow_left₀ (by positivity) hX_ge 2
    have hlog12 : Real.log (12 * (n : ℝ) * (1 - ε₁) / α) ≤ 8 * t' ^ 2 := by
      have h1 := (Real.log_le_log (by positivity) h12N_le_X2).trans_eq
        (by rw [Real.log_pow, Nat.cast_ofNat])
      linarith
    have h2rad_le : 2 * rad ≤ 8 * t' := by
      have hrad4 : rad ≤ 4 * t' := by
        rw [show 4 * t' = Real.sqrt (16 * t' ^ 2) by
          rw [show 16 * t' ^ 2 = (4 * t') ^ 2 by ring, Real.sqrt_sq (by positivity)]]
        exact Real.sqrt_le_sqrt (by linarith)
      linarith
    have ht'_le_rate : t' ≤ (10 / 9) * C₃ * generalRate n ε₁ ε₂ := by
      have hr_eq : rGeneral n ε₁ ε₂ α = (C₃ / t') * generalRate n ε₁ ε₂ := by
        rw [rGeneral_def, generalRate_def]
      rw [hr_eq, div_mul_eq_mul_div, lt_div_iff₀ (zero_lt_one.trans_le ht'_ge1)] at hr; linarith
    have h22 : 22 * C₃ ≤ cUnknownSigma α := by rw [cUnknownSigma_def]; exact le_max_left _ _
    have hrate_nn := generalRate_nonneg (n := n) hε₂ h12_lt1
    calc 2 * rad ≤ 8 * ((10 / 9) * C₃ * generalRate n ε₁ ε₂) := by linarith
      _ ≤ 22 * C₃ * generalRate n ε₁ ε₂ := by
          nlinarith [mul_nonneg (zero_le_one.trans hC₃_ge1) hrate_nn]
      _ ≤ cUnknownSigma α * generalRate n ε₁ ε₂ := mul_le_mul_of_nonneg_right h22 hrate_nn

/-- Explicit-constant length bound of Proposition `prop:unknown-sigma-2` using `cUnivGeneral` and
`cUnknownSigma`. -/
theorem prop_unknown_sigma_2_b_explicit {n : ℕ} (hn : 1 ≤ n) {σ α ε₁ ε₂ : ℝ}
    (hσ : 0 < σ) (hα0 : 0 < α) (hα_lo : cUnivGeneral / (n * (1 - ε₁)) ≤ α) (hα1 : α ≤ 1)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (h12 : ε₁ + ε₂ ≤ 1 - 4 * Real.logb 2 (24 / α) / n) (θ : ℝ)
    {M : Measure RStar} (hM : M ∈ realisableModel (normalDist θ σ) ε₁ ε₂) :
    ENNReal.ofReal (1 - α) ≤ (Measure.pi fun _ : Fin n ↦ M)
      {z | (ciGeneral4 n ε₁ ε₂ α).length z ≤
        ENNReal.ofReal (cUnknownSigma α * σ *
          (1 / Real.sqrt (n * (1 - ε₁)) +
            Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) /
              Real.sqrt (max 1 (Real.log (n * ε₂ ^ 2 / (1 - ε₁))))))} := by
  have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
  have hn_pos : (0 : ℝ) < n := by positivity
  by_cases hr : rGeneral n ε₁ ε₂ α ≤ 9 / 10
  · obtain ⟨_, _, _, _, _, _, h12_lt1, hε₁_lt1⟩ := alpha_third_setup hn hα0 hα1 hε₂ h12
    let t' := tPrimeGeneral n ε₁ ε₂ α; let p := qGeneral3 n ε₁ (α / 3) t'
    have hqp : 0 < qGeneral3 n ε₁ (α / 3) (tPrimeGeneral n ε₁ ε₂ α) := qGeneral3_pos n hε₁_lt1 _ _
    have ht'_pos : 0 < t' := zero_lt_one.trans_le (one_le_tPrimeGeneral n ε₁ ε₂ α)
    have hbad : (Measure.pi fun _ : Fin n ↦ M) {z | sigmaGoodEvent n σ ε₁ ε₂ α z}ᶜ ≤
        ENNReal.ofReal α := (sigma_CI_2_bad hn hσ hα0 hα1 (Or.inl hα_lo) hε₁ hε₂ h12 θ hM).trans
          (ENNReal.ofReal_le_ofReal (by linarith))
    refine (ofReal_one_sub_le_measure_of_compl_le _ hα0.le hbad).trans (measure_mono ?_)
    intro z hzg; have hobs := hzg.1
    obtain ⟨qM, qP, sR, hqM, hqP, hsR_coe, hqd_real, _, hsR_sub⟩ :=
      sigmaGoodEvent_real_bounds hσ hε₂ h12_lt1 hr hzg
    change qM - qP + 2 * σ * t' ≤ cGeneral (α / 3) * σ * generalRate n ε₁ ε₂ at hqd_real
    have hrt_eq : rGeneral n ε₁ ε₂ α * t' = cGeneral (α / 3) * generalRate n ε₁ ε₂ := by
      rw [rGeneral_def, ← generalRate_def]
      change (cGeneral (α / 3) / t') * generalRate n ε₁ ε₂ * t' = _
      field_simp [ht'_pos.ne']
    have h22 : 22 * cGeneral (α / 3) ≤ cUnknownSigma α := by
      rw [cUnknownSigma_def]; exact le_max_left _ _
    have hstep2 : 2 * (sR - σ) * t' ≤ 20 * cGeneral (α / 3) * σ * generalRate n ε₁ ε₂ := by
      calc 2 * (sR - σ) * t' ≤ 2 * (10 * σ * rGeneral n ε₁ ε₂ α) * t' :=
            mul_le_mul_of_nonneg_right (by linarith) ht'_pos.le
        _ = 20 * σ * (rGeneral n ε₁ ε₂ α * t') := by ring
        _ = 20 * cGeneral (α / 3) * σ * generalRate n ε₁ ε₂ := by rw [hrt_eq]; ring
    have hrate_nn := generalRate_nonneg (n := n) hε₂ h12_lt1
    have hlen_le : (qM + sR * t') - (qP - sR * t') ≤ cUnknownSigma α * σ * generalRate n ε₁ ε₂ := by
      have hid : (qM + sR * t') - (qP - sR * t') =
          (qM - qP + 2 * σ * t') + 2 * (sR - σ) * t' := by ring
      have hpos : 0 ≤ cGeneral (α / 3) * σ * generalRate n ε₁ ε₂ :=
        mul_nonneg (mul_nonneg (zero_le_one.trans one_le_cGeneral) hσ.le) hrate_nn
      calc (qM + sR * t') - (qP - sR * t') = (qM - qP + 2 * σ * t') + 2 * (sR - σ) * t' := hid
        _ ≤ 22 * cGeneral (α / 3) * σ * generalRate n ε₁ ε₂ := by linarith
        _ ≤ cUnknownSigma α * σ * generalRate n ε₁ ε₂ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h22 hσ.le) hrate_nn
    rw [Set.mem_ofPred_eq, ← generalRate_def, ConfidenceInterval.length_def, ciGeneral4_lower,
      ciGeneral4_upper]
    simp only [hr, hqp, hobs, ↓reduceIte]
    change intervalLength (QnPlus z p - sigmaHatR n ε₁ ε₂ α z * ((t' : ℝ) : EReal))
      (QnMinus z p + sigmaHatR n ε₁ ε₂ α z * ((t' : ℝ) : EReal)) ≤ _
    rw [hqP, hqM, hsR_coe, ← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_add,
      intervalLength_coe_coe]
    exact ENNReal.ofReal_le_ofReal hlen_le
  · push Not at hr
    obtain ⟨hlog16_α, _⟩ := log_sixteen_div_le_four_logb hα0 hα1
    have hlogb_mono : Real.logb 2 (8 / α) ≤ Real.logb 2 (24 / α) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by gcongr; norm_num)
    have h12_16 : ε₁ + ε₂ ≤ 1 - Real.log (16 / α) / n :=
      h12.trans (sub_le_sub_left (div_le_div_of_nonneg_right (by linarith) hn_pos.le) 1)
    have hLα_pos : 0 < Real.log (16 / α) := Real.log_pos (by rw [one_lt_div hα0]; linarith)
    have h12_lt1 : ε₁ + ε₂ < 1 := by linarith [div_pos hLα_pos hn_pos]
    let rad := Real.sqrt (2 * Real.log (12 * n * (1 - ε₁) / α))
    have hdet : 2 * rad ≤ cUnknownSigma α * generalRate n ε₁ ε₂ :=
      unknown_sigma_large_r_det hn hα0 hα1 hε₁ hε₂ h12_lt1 hr
    obtain ⟨hzmax, hzmin⟩ := max_min_2_bounds hn hσ hα0 hα1 hM h12_16
    have hbad : (Measure.pi fun _ : Fin n ↦ M)
        ({z | ((θ + σ * rad : ℝ) : EReal) < Zmax z} ∪
          {z | Zmin z < ((θ - σ * rad : ℝ) : EReal)})ᶜᶜ ≤ ENNReal.ofReal α := by
      rw [compl_compl]; exact compl_union_ofReal_le _ Set.Subset.rfl hzmax hzmin (by positivity)
        (by positivity) (by linarith)
    have hnot_r : ¬ (rGeneral n ε₁ ε₂ α ≤ 9 / 10) := not_le.mpr hr
    refine (ofReal_one_sub_le_measure_of_compl_le _ hα0.le hbad).trans (measure_mono ?_)
    intro z hz
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hz
    rcases hz with ⟨hmax_le, hmin_ge⟩
    obtain ⟨hobs, _⟩ := (Zmax_le_coe_iff z (θ + σ * rad)).mp hmax_le
    obtain ⟨zM, hzM⟩ : ∃ zM : ℝ, Zmax z = (zM : EReal) := by rw [Zmax_def]; simp [hobs]
    obtain ⟨zm, hzm⟩ : ∃ zm : ℝ, Zmin z = (zm : EReal) := by rw [Zmin_def]; simp [hobs]
    rw [hzM, EReal.coe_le_coe_iff] at hmax_le; rw [hzm, EReal.coe_le_coe_iff] at hmin_ge
    rw [Set.mem_ofPred_eq, ← generalRate_def, ConfidenceInterval.length_def, ciGeneral4_lower,
      ciGeneral4_upper]
    simp only [hnot_r, ↓reduceIte, hzm, hzM, intervalLength_coe_coe]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)

/-- Proposition `prop:unknown-sigma-2` (Appendix C.2.1): coverage at least $1 - \alpha$ across all
$\sigma > 0$ and adaptive minimax length bound for
$\widehat{\mathrm{CI}}_{n,\epsilon_1,\epsilon_2,\alpha}^{(4)}$. -/
theorem prop_unknown_sigma_2 :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {σ α ε₁ ε₂ : ℝ}, 0 < σ → 0 < α →
      α ≤ 1 → 0 ≤ ε₁ → 0 ≤ ε₂ →
      ε₁ + ε₂ ≤ 1 - 4 * Real.logb 2 (24 / α) / n → ∀ (θ : ℝ) {M : Measure RStar},
      M ∈ realisableModel (normalDist θ σ) ε₁ ε₂ →
      ENNReal.ofReal (1 - α) ≤
        (Measure.pi fun _ : Fin n ↦ M) {z | θ ∈ (ciGeneral4 n ε₁ ε₂ α).set z} ∧
      (C / (n * (1 - ε₁)) ≤ α →
        ENNReal.ofReal (1 - α) ≤ (Measure.pi fun _ : Fin n ↦ M)
          {z | (ciGeneral4 n ε₁ ε₂ α).length z ≤
            ENNReal.ofReal (cUnknownSigma α * σ *
              (1 / Real.sqrt (n * (1 - ε₁)) +
                Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) /
                  Real.sqrt (max 1 (Real.log (n * ε₂ ^ 2 / (1 - ε₁))))))}) :=
  ⟨cUnivGeneral, cUnivGeneral_pos, fun hn _ _ _ _ hσ hα0 hα1 hε₁ hε₂ h12 θ _ hM ↦
    ⟨prop_unknown_sigma_2_a hn hσ hα0 hα1 hε₁ hε₂ h12 θ hM,
      fun hα_lo ↦ prop_unknown_sigma_2_b_explicit hn hσ hα0 hα_lo hα1 hε₁ hε₂ h12 θ hM⟩⟩

end UnknownSigmaKnownEps

end Papers.arxiv_2609_28336
