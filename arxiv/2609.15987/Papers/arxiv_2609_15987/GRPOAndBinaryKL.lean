module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuoqing Song, Haotian Xu, Xikun Zhang,
   Lidong Bing, "Bellman Policy Optimization", arXiv:2609.15987 (v1),
   https://arxiv.org/abs/2609.15987v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.Statistics.Sequential.InformationBound

/-!
# GRPO, BPO Loss, and the Binary KL Gradient Identity

This module formalizes group-relative policy optimization (GRPO) advantage normalization, clipped
per-token loss, surrogate log-loss and its complete five-regime Fréchet and scalar gradient
equivalence, Bellman Policy Optimization (BPO) mismatch-correction weights, clipping mask, and
per-token loss, and the binary KL gradient identity directly on canonical
`InformationTheory.binaryKLDiv` from *Bellman Policy Optimization* (`arXiv:2609.15987v1`), using
only standard Lean axioms.

## Main declarations

- GRPO group statistics: `groupMean`, `groupVariance`, `groupStd`, `grpoAdvantage`,
  `sum_sub_groupMean_eq_zero`, `sum_grpoAdvantage_eq_zero`, `mean_grpoAdvantage_sq_eq_one`.
- GRPO clipping and five-regime gradient equivalence: `importanceRatio`, `clipVal`,
  `grpoTokenLoss`, `grpoClipMask`, `grpoSurrogateLogLoss`,
  `hasFDerivAt_grpoTokenLoss_eq_surrogate`, `fderiv_grpoTokenLoss_eq_surrogate`,
  `hasDerivAt_grpoTokenLoss_eq_surrogate`, `deriv_grpoTokenLoss_eq_surrogate`.
- BPO weight, mask, and token loss: `bpoMismatchWeight`, `bpoMismatchWeight_pos`,
  `bpoMismatchWeight_ge`, `bpoMismatchWeight_le`, `bpoClipMask`, `bpoTokenLoss`.
- Binary KL and BPO gradients on `InformationTheory.binaryKLDiv`: `binary_kl_gradient_coeff_eq`,
  `hasDerivAt_log_prob`, `hasFDerivAt_log_prob`, `deriv_eq_prob_mul_deriv_log`,
  `fderiv_eq_prob_mul_fderiv_log`, `hasFDerivAt_reverse_binaryKLDiv`,
  `hasFDerivAt_reverse_binaryKLDiv_expanded`, `hasDerivAt_reverse_binaryKLDiv`,
  `hasFDerivAt_log_add_reverse_binaryKLDiv`, `fderiv_log_add_reverse_binaryKLDiv`,
  `hasDerivAt_log_add_reverse_binaryKLDiv`, `deriv_log_add_reverse_binaryKLDiv`,
  `hasFDerivAt_bpoTokenLoss`, `fderiv_bpoTokenLoss`, `hasDerivAt_bpoTokenLoss`.

## Source correspondence

- `main.tex` (`arXiv:2609.15987v1`):
  - Section 2.3
  - Section 3.0
  - Section 3.2 and Appendix A.2

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_15987

/-! ### Group-Relative Policy Optimization (GRPO) Group Statistics -/

/-- Empirical mean reward across a group of $G$ sampled responses. -/
noncomputable def groupMean {G : ℕ} (R : Fin G → ℝ) : ℝ := (∑ j : Fin G, R j) / (G : ℝ)

theorem groupMean_def {G : ℕ} (R : Fin G → ℝ) :
    groupMean R = (∑ j : Fin G, R j) / (G : ℝ) := by rfl

/-- The group mean of a constant reward vector over a non-empty group equals that constant. -/
@[simp]
theorem groupMean_const {G : ℕ} (hG : 0 < G) (c : ℝ) : groupMean (fun _ : Fin G ↦ c) = c := by
  have hG_ne : (G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hG)
  simp [groupMean_def, hG_ne]

/-- Empirical reward variance across a group of $G$ sampled responses. -/
noncomputable def groupVariance {G : ℕ} (R : Fin G → ℝ) : ℝ :=
  (∑ j : Fin G, (R j - groupMean R) ^ 2) / (G : ℝ)

theorem groupVariance_def {G : ℕ} (R : Fin G → ℝ) :
    groupVariance R = (∑ j : Fin G, (R j - groupMean R) ^ 2) / (G : ℝ) := by rfl

/-- The empirical group reward variance is non-negative. -/
theorem groupVariance_nonneg {G : ℕ} (R : Fin G → ℝ) : 0 ≤ groupVariance R := by
  rw [groupVariance_def]
  exact div_nonneg (Finset.sum_nonneg (fun j _ ↦ sq_nonneg _)) (Nat.cast_nonneg G)

/-- Empirical reward standard deviation across a group of $G$ sampled responses. -/
noncomputable def groupStd {G : ℕ} (R : Fin G → ℝ) : ℝ := Real.sqrt (groupVariance R)

theorem groupStd_def {G : ℕ} (R : Fin G → ℝ) : groupStd R = Real.sqrt (groupVariance R) := by rfl

/-- The empirical group reward standard deviation is non-negative. -/
theorem groupStd_nonneg {G : ℕ} (R : Fin G → ℝ) : 0 ≤ groupStd R :=
  Real.sqrt_nonneg (groupVariance R)

/-- Group-normalized advantage assigned by GRPO to response $i$ in a group of $G$ responses. -/
noncomputable def grpoAdvantage {G : ℕ} (R : Fin G → ℝ) (i : Fin G) : ℝ :=
  (R i - groupMean R) / groupStd R

theorem grpoAdvantage_def {G : ℕ} (R : Fin G → ℝ) (i : Fin G) :
    grpoAdvantage R i = (R i - groupMean R) / groupStd R := by rfl

/-- The centered rewards in a non-empty group sum to zero. -/
theorem sum_sub_groupMean_eq_zero {G : ℕ} (hG : 0 < G) (R : Fin G → ℝ) :
    ∑ i : Fin G, (R i - groupMean R) = 0 := by
  have hG_ne : (G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hG)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, groupMean_def, mul_div_cancel₀ _ hG_ne, sub_self]

/-- The group-normalized GRPO advantages in a non-empty group sum to zero. -/
theorem sum_grpoAdvantage_eq_zero {G : ℕ} (hG : 0 < G) (R : Fin G → ℝ) :
    ∑ i : Fin G, grpoAdvantage R i = 0 := by
  simp only [grpoAdvantage_def, ← Finset.sum_div, sum_sub_groupMean_eq_zero hG R, zero_div]

/-- When the group reward standard deviation is positive, the mean squared GRPO advantage is $1$. -/
theorem mean_grpoAdvantage_sq_eq_one {G : ℕ} (R : Fin G → ℝ) (hstd : 0 < groupStd R) :
    (∑ i : Fin G, (grpoAdvantage R i) ^ 2) / (G : ℝ) = 1 := by
  have hvar_pos : 0 < groupVariance R := by
    by_contra hle; push Not at hle
    exact (ne_of_gt hstd) (Real.sqrt_eq_zero_of_nonpos hle)
  have hsq : groupStd R ^ 2 = groupVariance R := Real.sq_sqrt (le_of_lt hvar_pos)
  have hsum :
      ∑ i : Fin G, (grpoAdvantage R i) ^ 2 =
        (∑ i : Fin G, (R i - groupMean R) ^ 2) / groupVariance R := by
    simp only [grpoAdvantage_def, div_pow, ← Finset.sum_div, hsq]
  rw [hsum, div_right_comm, ← groupVariance_def, div_self (ne_of_gt hvar_pos)]

/-! ### Token-Level Importance Ratio, Clipping, and GRPO Losses -/

/-- Token-level importance sampling ratio
$r_t^i = \pi(y_t^i \mid s_t^i) / \mu(y_t^i \mid s_t^i)$. -/
noncomputable def importanceRatio (πVal μVal : ℝ) : ℝ := πVal / μVal

theorem importanceRatio_def (πVal μVal : ℝ) : importanceRatio πVal μVal = πVal / μVal := by rfl

/-- When the current and rollout probabilities coincide and are positive, the ratio is $1$. -/
@[simp]
theorem importanceRatio_self {p : ℝ} (h : 0 < p) : importanceRatio p p = 1 := div_self (ne_of_gt h)

/-- Interval clipping $\mathrm{clip}(r, \mathrm{low}, \mathrm{high}) =
\min(\max(r, \mathrm{low}), \mathrm{high})$. -/
def clipVal (r low high : ℝ) : ℝ := min (max r low) high

theorem clipVal_def (r low high : ℝ) : clipVal r low high = min (max r low) high := by rfl

/-- On $[\mathrm{low}, \mathrm{high}]$, `clipVal` is the identity. -/
theorem clipVal_eq_self {r low high : ℝ} (hlow : low ≤ r) (hhigh : r ≤ high) :
    clipVal r low high = r := by rw [clipVal_def, max_eq_left hlow, min_eq_left hhigh]

/-- Below $\mathrm{low} \le \mathrm{high}$, `clipVal` returns $\mathrm{low}$. -/
theorem clipVal_eq_low {r low high : ℝ} (hr : r ≤ low) (h : low ≤ high) :
    clipVal r low high = low := by rw [clipVal_def, max_eq_right hr, min_eq_left h]

/-- Above $\mathrm{high} \ge \mathrm{low}$, `clipVal` returns $\mathrm{high}$. -/
theorem clipVal_eq_high {r low high : ℝ} (hr : high ≤ r) (h : low ≤ high) :
    clipVal r low high = high := by
  rw [clipVal_def, max_eq_left (le_trans h hr), min_eq_right hr]

/-- When $\mathrm{low} \le \mathrm{high}$, `clipVal r low high` is at least $\mathrm{low}$. -/
theorem low_le_clipVal {r low high : ℝ} (h : low ≤ high) : low ≤ clipVal r low high := by
  rw [clipVal_def]; exact le_min (le_max_right r low) h

/-- `clipVal r low high` is at most $\mathrm{high}$. -/
theorem clipVal_le_high (r low high : ℝ) : clipVal r low high ≤ high :=
  min_le_right (max r low) high

/-- Per-token clipped GRPO loss
$-\min(r_t^i \hat{A}^i, \mathrm{clip}(r_t^i, 1 - \varepsilon_{\mathrm{low}},
1 + \varepsilon_{\mathrm{high}}) \hat{A}^i)$. -/
def grpoTokenLoss (adv r epsLow epsHigh : ℝ) : ℝ :=
  -min (r * adv) (clipVal r (1 - epsLow) (1 + epsHigh) * adv)

theorem grpoTokenLoss_def (adv r epsLow epsHigh : ℝ) :
    grpoTokenLoss adv r epsLow epsHigh =
      -min (r * adv) (clipVal r (1 - epsLow) (1 + epsHigh) * adv) := by rfl

/-- GRPO per-token clipping mask $M_t^i$, equal to $0$ when $(\hat{A}^i > 0 \land
r_t^i > 1 + \varepsilon_{\mathrm{high}})$ or $(\hat{A}^i < 0 \land
r_t^i < 1 - \varepsilon_{\mathrm{low}})$, and $1$ otherwise. -/
noncomputable def grpoClipMask (adv r epsLow epsHigh : ℝ) : ℝ :=
  if (0 < adv ∧ 1 + epsHigh < r) ∨ (adv < 0 ∧ r < 1 - epsLow) then 0 else 1

theorem grpoClipMask_def (adv r epsLow epsHigh : ℝ) :
    grpoClipMask adv r epsLow epsHigh =
      if (0 < adv ∧ 1 + epsHigh < r) ∨ (adv < 0 ∧ r < 1 - epsLow) then 0 else 1 := by rfl

/-- The GRPO clipping mask vanishes for $\hat{A} > 0$ and $r > 1 + \varepsilon_{\mathrm{high}}$. -/
@[simp]
theorem grpoClipMask_eq_zero_of_pos_gt {adv r epsLow epsHigh : ℝ}
    (hadv : 0 < adv) (hr : 1 + epsHigh < r) : grpoClipMask adv r epsLow epsHigh = 0 := by
  rw [grpoClipMask_def]; exact ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Or.inl ⟨hadv, hr⟩)))

/-- The GRPO clipping mask vanishes for $\hat{A} < 0$ and $r < 1 - \varepsilon_{\mathrm{low}}$. -/
@[simp]
theorem grpoClipMask_eq_zero_of_neg_lt {adv r epsLow epsHigh : ℝ}
    (hadv : adv < 0) (hr : r < 1 - epsLow) : grpoClipMask adv r epsLow epsHigh = 0 := by
  rw [grpoClipMask_def]; exact ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Or.inr ⟨hadv, hr⟩)))

/-- The GRPO clipping mask is $1$ for $\hat{A} > 0$ and $r \le 1 + \varepsilon_{\mathrm{high}}$. -/
@[simp]
theorem grpoClipMask_eq_one_of_pos_le {adv r epsLow epsHigh : ℝ}
    (hadv : 0 < adv) (hr : r ≤ 1 + epsHigh) : grpoClipMask adv r epsLow epsHigh = 1 := by
  rw [grpoClipMask_def]
  refine ite_eq_right_iff.mpr (fun h ↦ False.elim ?_)
  rcases h with ⟨_, hgt⟩ | ⟨hneg, _⟩
  · exact not_lt_of_ge hr hgt
  · exact not_lt_of_gt hadv hneg

/-- The GRPO clipping mask is $1$ for $\hat{A} < 0$ and $r \ge 1 - \varepsilon_{\mathrm{low}}$. -/
@[simp]
theorem grpoClipMask_eq_one_of_neg_ge {adv r epsLow epsHigh : ℝ}
    (hadv : adv < 0) (hr : 1 - epsLow ≤ r) : grpoClipMask adv r epsLow epsHigh = 1 := by
  rw [grpoClipMask_def]
  refine ite_eq_right_iff.mpr (fun h ↦ False.elim ?_)
  rcases h with ⟨hpos, _⟩ | ⟨_, hlt⟩
  · exact not_lt_of_gt hadv hpos
  · exact not_lt_of_ge hr hlt

/-- When the advantage vanishes, the GRPO clipping mask equals $1$. -/
theorem grpoClipMask_eq_one_of_zero {adv r epsLow epsHigh : ℝ} (hadv : adv = 0) :
    grpoClipMask adv r epsLow epsHigh = 1 := by
  subst hadv; rw [grpoClipMask_def]; simp

/-- Surrogate per-token GRPO log-loss
$-\hat{A}^i M_t^i \mathrm{sg}(r_t^i) \log \pi(y_t^i \mid s_t^i)$ with detached ratio `rDetached`. -/
noncomputable def grpoSurrogateLogLoss (adv mask rDetached πVal : ℝ) : ℝ :=
  -adv * mask * rDetached * Real.log πVal

theorem grpoSurrogateLogLoss_def (adv mask rDetached πVal : ℝ) :
    grpoSurrogateLogLoss adv mask rDetached πVal =
      -adv * mask * rDetached * Real.log πVal := by rfl

/-! ### Local Evaluation of Clipped GRPO Token Loss Across All Five Regimes -/

/-- For $\hat{A} > 0$ and any $r \le 1 + \varepsilon_{\mathrm{high}}$, `grpoTokenLoss` equals
$-(r \hat{A})$. -/
theorem grpoTokenLoss_eq_of_pos_le {adv r epsLow epsHigh : ℝ}
    (hadv : 0 < adv) (hr : r ≤ 1 + epsHigh) :
    grpoTokenLoss adv r epsLow epsHigh = -(r * adv) := by
  rw [grpoTokenLoss_def, clipVal_def]
  have hclip : r ≤ min (max r (1 - epsLow)) (1 + epsHigh) :=
    le_min (le_max_left r (1 - epsLow)) hr
  rw [min_eq_left (mul_le_mul_of_nonneg_right hclip (le_of_lt hadv))]

/-- For $\hat{A} < 0$ and any $r \ge 1 - \varepsilon_{\mathrm{low}}$, `grpoTokenLoss` equals
$-(r \hat{A})$. -/
theorem grpoTokenLoss_eq_of_neg_ge {adv r epsLow epsHigh : ℝ}
    (hadv : adv < 0) (hr : 1 - epsLow ≤ r) :
    grpoTokenLoss adv r epsLow epsHigh = -(r * adv) := by
  rw [grpoTokenLoss_def, clipVal_def, max_eq_left hr]
  rw [min_eq_left (mul_le_mul_of_nonpos_right (min_le_left r (1 + epsHigh)) (le_of_lt hadv))]

/-- For $\hat{A} > 0$ and $r \ge 1 + \varepsilon_{\mathrm{high}}$, `grpoTokenLoss` is constant
$-(1 + \varepsilon_{\mathrm{high}}) \hat{A}$. -/
theorem grpoTokenLoss_eq_of_pos_ge {adv r epsLow epsHigh : ℝ}
    (heps : 1 - epsLow ≤ 1 + epsHigh) (hadv : 0 < adv) (hr : 1 + epsHigh ≤ r) :
    grpoTokenLoss adv r epsLow epsHigh = -((1 + epsHigh) * adv) := by
  rw [grpoTokenLoss_def, clipVal_eq_high hr heps,
    min_eq_right (mul_le_mul_of_nonneg_right hr (le_of_lt hadv))]

/-- For $\hat{A} < 0$ and $r \le 1 - \varepsilon_{\mathrm{low}}$ (with
$1 - \varepsilon_{\mathrm{low}} \le 1 + \varepsilon_{\mathrm{high}}$), `grpoTokenLoss` is constant
$-(1 - \varepsilon_{\mathrm{low}}) \hat{A}$. -/
theorem grpoTokenLoss_eq_of_neg_le {adv r epsLow epsHigh : ℝ}
    (heps : 1 - epsLow ≤ 1 + epsHigh) (hadv : adv < 0) (hr : r ≤ 1 - epsLow) :
    grpoTokenLoss adv r epsLow epsHigh = -((1 - epsLow) * adv) := by
  rw [grpoTokenLoss_def, clipVal_eq_low hr heps,
    min_eq_right (mul_le_mul_of_nonpos_right hr (le_of_lt hadv))]

/-- When the advantage vanishes, the clipped GRPO token loss is zero. -/
theorem grpoTokenLoss_eq_of_zero {adv r epsLow epsHigh : ℝ} (hadv : adv = 0) :
    grpoTokenLoss adv r epsLow epsHigh = 0 := by
  subst hadv; rw [grpoTokenLoss_def]; simp

/-! ### Complete Five-Regime Fréchet and Scalar Gradient Equivalence for GRPO -/

section GRPOFDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fréchet derivative of the GRPO surrogate log-loss with stop-gradient `mask` and `rDetached`. -/
theorem hasFDerivAt_grpoSurrogateLogLoss (adv mask rDetached : ℝ)
    {p : E → ℝ} {p' : E →L[ℝ] ℝ} {θ₀ : E} (hp : HasFDerivAt p p' θ₀) (hp_pos : 0 < p θ₀) :
    HasFDerivAt (fun θ ↦ grpoSurrogateLogLoss adv mask rDetached (p θ))
      ((-adv * mask * rDetached / p θ₀) • p') θ₀ := by
  have h := (hp.log (ne_of_gt hp_pos)).const_mul (-adv * mask * rDetached)
  rwa [smul_smul, ← div_eq_mul_inv] at h

private theorem hasFDerivAt_neg_importanceRatio_mul (adv μVal : ℝ)
    {p : E → ℝ} {p' : E →L[ℝ] ℝ} {θ₀ : E} (hp : HasFDerivAt p p' θ₀) :
    HasFDerivAt (fun θ ↦ -(importanceRatio (p θ) μVal * adv)) ((-(adv / μVal)) • p') θ₀ := by
  have hr : HasFDerivAt (fun θ ↦ importanceRatio (p θ) μVal) (μVal⁻¹ • p') θ₀ := by
    simpa [importanceRatio_def, div_eq_inv_mul] using hp.const_mul μVal⁻¹
  have h := (hr.mul_const adv).neg
  rwa [smul_smul, ← neg_smul, ← div_eq_mul_inv] at h

/-- Regime 1 ($\hat{A} > 0$, $r_0 < 1 + \varepsilon_{\mathrm{high}}$): Fréchet derivative of
`grpoTokenLoss` is $-(\hat{A} / \mu) \nabla p(\theta_0)$. -/
theorem hasFDerivAt_grpoTokenLoss_of_pos_lt
    {adv μVal epsLow epsHigh : ℝ} {p : E → ℝ} {p' : E →L[ℝ] ℝ} {θ₀ : E}
    (hp : HasFDerivAt p p' θ₀) (hadv : 0 < adv)
    (hr : importanceRatio (p θ₀) μVal < 1 + epsHigh) :
    HasFDerivAt (fun θ ↦ grpoTokenLoss adv (importanceRatio (p θ) μVal) epsLow epsHigh)
      ((-(adv / μVal)) • p') θ₀ := by
  refine (hasFDerivAt_neg_importanceRatio_mul adv μVal hp).congr_of_eventuallyEq ?_
  filter_upwards [(hp.continuousAt.div_const μVal).eventually (isOpen_Iio.mem_nhds hr)] with θ hθ
  exact grpoTokenLoss_eq_of_pos_le hadv (le_of_lt hθ)

/-- Regime 2 ($\hat{A} < 0$, $1 - \varepsilon_{\mathrm{low}} < r_0$): Fréchet derivative of
`grpoTokenLoss` is $-(\hat{A} / \mu) \nabla p(\theta_0)$. -/
theorem hasFDerivAt_grpoTokenLoss_of_neg_gt
    {adv μVal epsLow epsHigh : ℝ} {p : E → ℝ} {p' : E →L[ℝ] ℝ} {θ₀ : E}
    (hp : HasFDerivAt p p' θ₀) (hadv : adv < 0)
    (hr : 1 - epsLow < importanceRatio (p θ₀) μVal) :
    HasFDerivAt (fun θ ↦ grpoTokenLoss adv (importanceRatio (p θ) μVal) epsLow epsHigh)
      ((-(adv / μVal)) • p') θ₀ := by
  refine (hasFDerivAt_neg_importanceRatio_mul adv μVal hp).congr_of_eventuallyEq ?_
  filter_upwards [(hp.continuousAt.div_const μVal).eventually (isOpen_Ioi.mem_nhds hr)] with θ hθ
  exact grpoTokenLoss_eq_of_neg_ge hadv (le_of_lt hθ)

/-- Regime 3 ($\hat{A} > 0$, $1 + \varepsilon_{\mathrm{high}} < r_0$): Fréchet derivative of
`grpoTokenLoss` vanishes. -/
theorem hasFDerivAt_grpoTokenLoss_of_pos_gt
    {adv μVal epsLow epsHigh : ℝ} {p : E → ℝ} {p' : E →L[ℝ] ℝ} {θ₀ : E}
    (hp : HasFDerivAt p p' θ₀) (heps : 1 - epsLow ≤ 1 + epsHigh)
    (hadv : 0 < adv) (hr : 1 + epsHigh < importanceRatio (p θ₀) μVal) :
    HasFDerivAt (fun θ ↦ grpoTokenLoss adv (importanceRatio (p θ) μVal) epsLow epsHigh)
      (0 : E →L[ℝ] ℝ) θ₀ := by
  refine (hasFDerivAt_const (-((1 + epsHigh) * adv)) θ₀).congr_of_eventuallyEq ?_
  filter_upwards [(hp.continuousAt.div_const μVal).eventually (isOpen_Ioi.mem_nhds hr)] with θ hθ
  exact grpoTokenLoss_eq_of_pos_ge heps hadv (le_of_lt hθ)

/-- Regime 4 ($\hat{A} < 0$, $r_0 < 1 - \varepsilon_{\mathrm{low}}$): Fréchet derivative of
`grpoTokenLoss` vanishes. -/
theorem hasFDerivAt_grpoTokenLoss_of_neg_lt
    {adv μVal epsLow epsHigh : ℝ} {p : E → ℝ} {p' : E →L[ℝ] ℝ} {θ₀ : E}
    (hp : HasFDerivAt p p' θ₀) (heps : 1 - epsLow ≤ 1 + epsHigh)
    (hadv : adv < 0) (hr : importanceRatio (p θ₀) μVal < 1 - epsLow) :
    HasFDerivAt (fun θ ↦ grpoTokenLoss adv (importanceRatio (p θ) μVal) epsLow epsHigh)
      (0 : E →L[ℝ] ℝ) θ₀ := by
  refine (hasFDerivAt_const (-((1 - epsLow) * adv)) θ₀).congr_of_eventuallyEq ?_
  filter_upwards [(hp.continuousAt.div_const μVal).eventually (isOpen_Iio.mem_nhds hr)] with θ hθ
  exact grpoTokenLoss_eq_of_neg_le heps hadv (le_of_lt hθ)

/-- Regime 5 ($\hat{A} = 0$): Fréchet derivative of `grpoTokenLoss` vanishes. -/
theorem hasFDerivAt_grpoTokenLoss_of_zero
    {adv μVal epsLow epsHigh : ℝ} {p : E → ℝ} {θ₀ : E} (hadv : adv = 0) :
    HasFDerivAt (fun θ ↦ grpoTokenLoss adv (importanceRatio (p θ) μVal) epsLow epsHigh)
      (0 : E →L[ℝ] ℝ) θ₀ := by
  rw [show (fun θ ↦ grpoTokenLoss adv (importanceRatio (p θ) μVal) epsLow epsHigh) = fun _ ↦ 0
    from funext fun _ ↦ grpoTokenLoss_eq_of_zero hadv]
  exact hasFDerivAt_const (0 : ℝ) θ₀

/-- Unified five-regime Fréchet gradient equivalence between clipped `grpoTokenLoss` and
stop-gradient `grpoSurrogateLogLoss` away from the active clipping kink. -/
theorem hasFDerivAt_grpoTokenLoss_eq_surrogate
    {adv μVal epsLow epsHigh : ℝ} {p : E → ℝ} {p' : E →L[ℝ] ℝ} {θ₀ : E}
    (hp : HasFDerivAt p p' θ₀) (hp_pos : 0 < p θ₀) (hμ_pos : 0 < μVal)
    (heps : 1 - epsLow ≤ 1 + epsHigh)
    (hdiff : (0 < adv ∧ importanceRatio (p θ₀) μVal ≠ 1 + epsHigh) ∨
      (adv < 0 ∧ importanceRatio (p θ₀) μVal ≠ 1 - epsLow) ∨ adv = 0) :
    HasFDerivAt (fun θ ↦ grpoTokenLoss adv (importanceRatio (p θ) μVal) epsLow epsHigh)
        ((-(adv * grpoClipMask adv (importanceRatio (p θ₀) μVal) epsLow epsHigh / μVal)) • p')
        θ₀ ∧
      HasFDerivAt
        (fun θ ↦ grpoSurrogateLogLoss adv
          (grpoClipMask adv (importanceRatio (p θ₀) μVal) epsLow epsHigh)
          (importanceRatio (p θ₀) μVal) (p θ))
        ((-(adv * grpoClipMask adv (importanceRatio (p θ₀) μVal) epsLow epsHigh / μVal)) • p')
        θ₀ := by
  set r₀ := importanceRatio (p θ₀) μVal
  set mask := grpoClipMask adv r₀ epsLow epsHigh
  have hsur : HasFDerivAt (fun θ ↦ grpoSurrogateLogLoss adv mask r₀ (p θ))
      ((-(adv * mask / μVal)) • p') θ₀ := by
    have h0 := hasFDerivAt_grpoSurrogateLogLoss adv mask r₀ hp hp_pos
    have hc : -adv * mask * r₀ / p θ₀ = -(adv * mask / μVal) := by
      change -adv * mask * importanceRatio (p θ₀) μVal / p θ₀ = -(adv * mask / μVal)
      rw [importanceRatio_def]; field_simp [ne_of_gt hp_pos, ne_of_gt hμ_pos]
    rwa [hc] at h0
  refine ⟨?_, hsur⟩
  rcases hdiff with ⟨hadv, hne⟩ | ⟨hadv, hne⟩ | hadv
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [show mask = 1 from grpoClipMask_eq_one_of_pos_le hadv (le_of_lt hlt), mul_one]
      exact hasFDerivAt_grpoTokenLoss_of_pos_lt hp hadv hlt
    · rw [show mask = 0 from grpoClipMask_eq_zero_of_pos_gt hadv hgt,
        mul_zero, zero_div, neg_zero, zero_smul]
      exact hasFDerivAt_grpoTokenLoss_of_pos_gt hp heps hadv hgt
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [show mask = 0 from grpoClipMask_eq_zero_of_neg_lt hadv hlt,
        mul_zero, zero_div, neg_zero, zero_smul]
      exact hasFDerivAt_grpoTokenLoss_of_neg_lt hp heps hadv hlt
    · rw [show mask = 1 from grpoClipMask_eq_one_of_neg_ge hadv (le_of_lt hgt), mul_one]
      exact hasFDerivAt_grpoTokenLoss_of_neg_gt hp hadv hgt
  · rw [show (-(adv * mask / μVal)) • p' = 0 by simp [hadv]]
    exact hasFDerivAt_grpoTokenLoss_of_zero hadv

/-- Unified five-regime `fderiv` equality between `grpoTokenLoss` and `grpoSurrogateLogLoss`. -/
theorem fderiv_grpoTokenLoss_eq_surrogate
    {adv μVal epsLow epsHigh : ℝ} {p : E → ℝ} {p' : E →L[ℝ] ℝ} {θ₀ : E}
    (hp : HasFDerivAt p p' θ₀) (hp_pos : 0 < p θ₀) (hμ_pos : 0 < μVal)
    (heps : 1 - epsLow ≤ 1 + epsHigh)
    (hdiff : (0 < adv ∧ importanceRatio (p θ₀) μVal ≠ 1 + epsHigh) ∨
      (adv < 0 ∧ importanceRatio (p θ₀) μVal ≠ 1 - epsLow) ∨ adv = 0) :
    fderiv ℝ (fun θ ↦ grpoTokenLoss adv (importanceRatio (p θ) μVal) epsLow epsHigh) θ₀ =
      fderiv ℝ (fun θ ↦ grpoSurrogateLogLoss adv
        (grpoClipMask adv (importanceRatio (p θ₀) μVal) epsLow epsHigh)
        (importanceRatio (p θ₀) μVal) (p θ)) θ₀ := by
  obtain ⟨h1, h2⟩ := hasFDerivAt_grpoTokenLoss_eq_surrogate hp hp_pos hμ_pos heps hdiff
  rw [h1.fderiv, h2.fderiv]

/-- Regime 1 ($\hat{A} > 0$, $r_0 < 1 + \varepsilon_{\mathrm{high}}$): `grpoTokenLoss` and
`grpoSurrogateLogLoss` share Fréchet derivative $-(\hat{A} / \mu) \nabla p(\theta_0)$. -/
theorem hasFDerivAt_grpoTokenLoss_eq_surrogate_of_pos_lt
    {adv μVal epsLow epsHigh : ℝ} {p : E → ℝ} {p' : E →L[ℝ] ℝ} {θ₀ : E}
    (hp : HasFDerivAt p p' θ₀) (hp_pos : 0 < p θ₀) (hμ_pos : 0 < μVal)
    (hadv : 0 < adv) (hr : importanceRatio (p θ₀) μVal < 1 + epsHigh) :
    HasFDerivAt (fun θ ↦ grpoTokenLoss adv (importanceRatio (p θ) μVal) epsLow epsHigh)
        ((-(adv / μVal)) • p') θ₀ ∧
      HasFDerivAt (fun θ ↦ grpoSurrogateLogLoss adv
          (grpoClipMask adv (importanceRatio (p θ₀) μVal) epsLow epsHigh)
          (importanceRatio (p θ₀) μVal) (p θ))
        ((-(adv / μVal)) • p') θ₀ := by
  refine ⟨hasFDerivAt_grpoTokenLoss_of_pos_lt hp hadv hr, ?_⟩
  have hsur := hasFDerivAt_grpoSurrogateLogLoss adv
    (grpoClipMask adv (importanceRatio (p θ₀) μVal) epsLow epsHigh)
    (importanceRatio (p θ₀) μVal) hp hp_pos
  have hc : -adv * grpoClipMask adv (importanceRatio (p θ₀) μVal) epsLow epsHigh *
      importanceRatio (p θ₀) μVal / p θ₀ = -(adv / μVal) := by
    rw [grpoClipMask_eq_one_of_pos_le hadv (le_of_lt hr), importanceRatio_def]
    field_simp [ne_of_gt hp_pos, ne_of_gt hμ_pos]
  rwa [hc] at hsur

/-- Regime 1 `fderiv` equality between `grpoTokenLoss` and `grpoSurrogateLogLoss`. -/
theorem fderiv_grpoTokenLoss_eq_surrogate_of_pos_lt
    {adv μVal epsLow epsHigh : ℝ} {p : E → ℝ} {p' : E →L[ℝ] ℝ} {θ₀ : E}
    (hp : HasFDerivAt p p' θ₀) (hp_pos : 0 < p θ₀) (hμ_pos : 0 < μVal)
    (hadv : 0 < adv) (hr : importanceRatio (p θ₀) μVal < 1 + epsHigh) :
    fderiv ℝ (fun θ ↦ grpoTokenLoss adv (importanceRatio (p θ) μVal) epsLow epsHigh) θ₀ =
      fderiv ℝ (fun θ ↦ grpoSurrogateLogLoss adv
        (grpoClipMask adv (importanceRatio (p θ₀) μVal) epsLow epsHigh)
        (importanceRatio (p θ₀) μVal) (p θ)) θ₀ := by
  obtain ⟨h1, h2⟩ := hasFDerivAt_grpoTokenLoss_eq_surrogate_of_pos_lt hp hp_pos hμ_pos hadv hr
  rw [h1.fderiv, h2.fderiv]

end GRPOFDeriv

/-- Scalar derivative of `grpoSurrogateLogLoss` with respect to a scalar parameter $\theta$. -/
theorem hasDerivAt_grpoSurrogateLogLoss (adv mask rDetached : ℝ)
    {p : ℝ → ℝ} {p' θ₀ : ℝ} (hp : HasDerivAt p p' θ₀) (hp_pos : 0 < p θ₀) :
    HasDerivAt (fun θ ↦ grpoSurrogateLogLoss adv mask rDetached (p θ))
      ((-adv * mask * rDetached / p θ₀) * p') θ₀ := by
  simpa using (hasFDerivAt_grpoSurrogateLogLoss adv mask rDetached hp.hasFDerivAt hp_pos).hasDerivAt

/-- Unified five-regime scalar `HasDerivAt` equivalence for `grpoTokenLoss` and
`grpoSurrogateLogLoss`. -/
theorem hasDerivAt_grpoTokenLoss_eq_surrogate
    {adv μVal epsLow epsHigh p' θ₀ : ℝ} {p : ℝ → ℝ}
    (hp : HasDerivAt p p' θ₀) (hp_pos : 0 < p θ₀) (hμ_pos : 0 < μVal)
    (heps : 1 - epsLow ≤ 1 + epsHigh)
    (hdiff : (0 < adv ∧ importanceRatio (p θ₀) μVal ≠ 1 + epsHigh) ∨
      (adv < 0 ∧ importanceRatio (p θ₀) μVal ≠ 1 - epsLow) ∨ adv = 0) :
    HasDerivAt (fun θ ↦ grpoTokenLoss adv (importanceRatio (p θ) μVal) epsLow epsHigh)
        (-(adv * grpoClipMask adv (importanceRatio (p θ₀) μVal) epsLow epsHigh / μVal) * p') θ₀ ∧
      HasDerivAt (fun θ ↦ grpoSurrogateLogLoss adv
          (grpoClipMask adv (importanceRatio (p θ₀) μVal) epsLow epsHigh)
          (importanceRatio (p θ₀) μVal) (p θ))
        (-(adv * grpoClipMask adv (importanceRatio (p θ₀) μVal) epsLow epsHigh / μVal) * p')
        θ₀ := by
  obtain ⟨h1, h2⟩ :=
    hasFDerivAt_grpoTokenLoss_eq_surrogate hp.hasFDerivAt hp_pos hμ_pos heps hdiff
  exact ⟨by simpa using h1.hasDerivAt, by simpa using h2.hasDerivAt⟩

/-- Unified five-regime scalar `deriv` equality for `grpoTokenLoss` and `grpoSurrogateLogLoss`. -/
theorem deriv_grpoTokenLoss_eq_surrogate
    {adv μVal epsLow epsHigh p' θ₀ : ℝ} {p : ℝ → ℝ}
    (hp : HasDerivAt p p' θ₀) (hp_pos : 0 < p θ₀) (hμ_pos : 0 < μVal)
    (heps : 1 - epsLow ≤ 1 + epsHigh)
    (hdiff : (0 < adv ∧ importanceRatio (p θ₀) μVal ≠ 1 + epsHigh) ∨
      (adv < 0 ∧ importanceRatio (p θ₀) μVal ≠ 1 - epsLow) ∨ adv = 0) :
    deriv (fun θ ↦ grpoTokenLoss adv (importanceRatio (p θ) μVal) epsLow epsHigh) θ₀ =
      deriv (fun θ ↦ grpoSurrogateLogLoss adv
        (grpoClipMask adv (importanceRatio (p θ₀) μVal) epsLow epsHigh)
        (importanceRatio (p θ₀) μVal) (p θ)) θ₀ := by
  obtain ⟨h1, h2⟩ := hasDerivAt_grpoTokenLoss_eq_surrogate hp hp_pos hμ_pos heps hdiff
  rw [h1.deriv, h2.deriv]

/-! ### Bellman Policy Optimization (BPO) Mismatch Weight, Mask, and Token Loss -/

/-- Additively smoothed BPO mismatch-correction weight
$\omega_t^i = \frac{1 + \varepsilon - \mu(y_t^i \mid x, y_{<t}^i)}
{1 + \varepsilon - \pi(y_t^i \mid x, y_{<t}^i)}$. -/
noncomputable def bpoMismatchWeight (πVal μVal eps : ℝ) : ℝ :=
  (1 + eps - μVal) / (1 + eps - πVal)

theorem bpoMismatchWeight_def (πVal μVal eps : ℝ) :
    bpoMismatchWeight πVal μVal eps = (1 + eps - μVal) / (1 + eps - πVal) := by rfl

/-- When current and rollout probabilities coincide with $p \le 1$ and $\varepsilon > 0$,
the BPO mismatch-correction weight equals $1$. -/
@[simp]
theorem bpoMismatchWeight_self {p eps : ℝ} (hp : p ≤ 1) (heps : 0 < eps) :
    bpoMismatchWeight p p eps = 1 := by
  rw [bpoMismatchWeight_def]; exact div_self (by linarith)

/-- With zero additive smoothing $\varepsilon = 0$, the BPO mismatch-correction weight equals
$(1 - \mu) / (1 - \pi)$. -/
@[simp]
theorem bpoMismatchWeight_zero_eps (πVal μVal : ℝ) :
    bpoMismatchWeight πVal μVal 0 = (1 - μVal) / (1 - πVal) := by
  rw [bpoMismatchWeight_def]; simp

/-- For $\varepsilon > 0$ and $\pi, \mu \le 1$, the BPO mismatch-correction weight is positive. -/
theorem bpoMismatchWeight_pos {πVal μVal eps : ℝ}
    (heps : 0 < eps) (hπ : πVal ≤ 1) (hμ : μVal ≤ 1) : 0 < bpoMismatchWeight πVal μVal eps := by
  rw [bpoMismatchWeight_def]; exact div_pos (by linarith) (by linarith)

/-- For $\varepsilon > 0$, $\pi \in [0, 1]$, and $\mu \le 1$, the BPO mismatch-correction weight
is at least $\varepsilon / (1 + \varepsilon)$. -/
theorem bpoMismatchWeight_ge {πVal μVal eps : ℝ}
    (heps : 0 < eps) (hπ₀ : 0 ≤ πVal) (hπ₁ : πVal ≤ 1) (hμ₁ : μVal ≤ 1) :
    eps / (1 + eps) ≤ bpoMismatchWeight πVal μVal eps := by
  rw [bpoMismatchWeight_def]
  have hden : 0 < 1 + eps - πVal := by linarith
  exact (div_le_div_of_nonneg_left (le_of_lt heps) hden (by linarith)).trans
    (div_le_div_of_nonneg_right (by linarith) (le_of_lt hden))

/-- For $\varepsilon > 0$, $\pi \le 1$, and $\mu \ge 0$, the BPO mismatch-correction weight is at
most $(1 + \varepsilon) / \varepsilon$. -/
theorem bpoMismatchWeight_le {πVal μVal eps : ℝ}
    (heps : 0 < eps) (hπ₁ : πVal ≤ 1) (hμ₀ : 0 ≤ μVal) :
    bpoMismatchWeight πVal μVal eps ≤ (1 + eps) / eps := by
  rw [bpoMismatchWeight_def]
  have hden : 0 < 1 + eps - πVal := by linarith
  exact (div_le_div_of_nonneg_right (by linarith) (le_of_lt hden)).trans
    (div_le_div_of_nonneg_left (by linarith) heps (by linarith))

/-- BPO per-token clipping mask $M_t^i$, defined by the GRPO clipping rule on the mismatch
weight. -/
noncomputable def bpoClipMask (adv w epsLow epsHigh : ℝ) : ℝ :=
  grpoClipMask adv w epsLow epsHigh

theorem bpoClipMask_def (adv w epsLow epsHigh : ℝ) :
    bpoClipMask adv w epsLow epsHigh = grpoClipMask adv w epsLow epsHigh := by rfl

/-- Per-token BPO loss
$-\hat{A}^i M_t^i \min(\mathrm{sg}(\omega_t^i), C) \log \pi(y_t^i \mid x, y_{<t}^i)$. -/
noncomputable def bpoTokenLoss (adv mask wDetached C πVal : ℝ) : ℝ :=
  -adv * mask * min wDetached C * Real.log πVal

theorem bpoTokenLoss_def (adv mask wDetached C πVal : ℝ) :
    bpoTokenLoss adv mask wDetached C πVal =
      -adv * mask * min wDetached C * Real.log πVal := by rfl

/-- The per-token BPO loss equals the GRPO surrogate log-loss with truncated mismatch weight. -/
theorem bpoTokenLoss_eq_grpoSurrogateLogLoss (adv mask wDetached C πVal : ℝ) :
    bpoTokenLoss adv mask wDetached C πVal =
      grpoSurrogateLogLoss adv mask (min wDetached C) πVal := by rfl

/-! ### Binary KL Gradient Identity on `InformationTheory.binaryKLDiv` -/

/-- Algebraic combination step: $(1 - q) + \frac{(1 - q) p}{1 - p} = \frac{1 - q}{1 - p}$ for
$p \ne 1$. -/
theorem binary_kl_gradient_coeff_eq {p q : ℝ} (hp1 : p ≠ 1) :
    (1 - q) + (1 - q) * p / (1 - p) = (1 - q) / (1 - p) := by
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp1)
  field_simp [h1p]; ring

/-- Scalar log-derivative of a differentiable probability parameterization $p(\theta) \ne 0$. -/
theorem hasDerivAt_log_prob {p : ℝ → ℝ} {p' θ₀ : ℝ}
    (hp : HasDerivAt p p' θ₀) (hpos : p θ₀ ≠ 0) :
    HasDerivAt (fun θ ↦ Real.log (p θ)) (p' / p θ₀) θ₀ := hp.log hpos

/-- Scalar score identity $\nabla p(\theta) = p(\theta) \nabla \log p(\theta)$ for
$p(\theta) \ne 0$. -/
theorem deriv_eq_prob_mul_deriv_log {p : ℝ → ℝ} {p' θ₀ : ℝ}
    (hp : HasDerivAt p p' θ₀) (hpos : p θ₀ ≠ 0) :
    p' = p θ₀ * deriv (fun θ ↦ Real.log (p θ)) θ₀ := by
  rw [(hasDerivAt_log_prob hp hpos).deriv, mul_div_cancel₀ p' hpos]

private theorem mul_log_div_eq (q : ℝ) {x : ℝ} (hx : x ≠ 0) :
    q * Real.log (q / x) = q * (Real.log q - Real.log x) := by
  by_cases hq : q = 0
  · simp [hq]
  · rw [Real.log_div hq hx]

section BinaryKLFDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fréchet log-derivative of a differentiable probability parameterization $p(\theta) \ne 0$. -/
theorem hasFDerivAt_log_prob {p : E → ℝ} {p' : E →L[ℝ] ℝ} {θ₀ : E}
    (hp : HasFDerivAt p p' θ₀) (hpos : p θ₀ ≠ 0) :
    HasFDerivAt (fun θ ↦ Real.log (p θ)) ((p θ₀)⁻¹ • p') θ₀ := hp.log hpos

/-- Fréchet score identity $\nabla p(\theta) = p(\theta) \nabla \log p(\theta)$ for
$p(\theta) \ne 0$. -/
theorem fderiv_eq_prob_mul_fderiv_log {p : E → ℝ} {p' : E →L[ℝ] ℝ} {θ₀ : E}
    (hp : HasFDerivAt p p' θ₀) (hpos : p θ₀ ≠ 0) :
    p' = p θ₀ • fderiv ℝ (fun θ ↦ Real.log (p θ)) θ₀ := by
  rw [(hasFDerivAt_log_prob hp hpos).fderiv, smul_smul, mul_inv_cancel₀ hpos, one_smul]

/-- Expanded Fréchet derivative of $\theta \mapsto D_{\mathrm{KL}}^{\mathrm{bin}}(q \,\Vert\,
p(\theta))$ in the intermediate form $-q \nabla \log p(\theta) + \frac{1 - q}{1 - p(\theta)}
\nabla p(\theta)$. -/
theorem hasFDerivAt_reverse_binaryKLDiv_expanded {p : E → ℝ} {p' : E →L[ℝ] ℝ} {θ₀ : E} (q : ℝ)
    (hp : HasFDerivAt p p' θ₀) (hp₀ : 0 < p θ₀) (hp₁ : p θ₀ < 1) :
    HasFDerivAt (fun θ ↦ InformationTheory.binaryKLDiv q (p θ))
      (-q • ((p θ₀)⁻¹ • p') + ((1 - q) / (1 - p θ₀)) • p') θ₀ := by
  have hp_ne : p θ₀ ≠ 0 := ne_of_gt hp₀
  have h1p_ne : 1 - p θ₀ ≠ 0 := ne_of_gt (sub_pos.mpr hp₁)
  have h_1p : HasFDerivAt (fun θ ↦ 1 - p θ) (-p') θ₀ := by
    have h0 := (hasFDerivAt_const (1 : ℝ) θ₀).sub hp
    rwa [zero_sub] at h0
  have h_ev :
      (fun θ ↦ InformationTheory.binaryKLDiv q (p θ)) =ᶠ[nhds θ₀]
        (fun θ ↦ q * (Real.log q - Real.log (p θ)) +
          (1 - q) * (Real.log (1 - q) - Real.log (1 - p θ))) := by
    filter_upwards [hp.continuousAt.eventually (isOpen_Ioi.mem_nhds hp₀),
      hp.continuousAt.eventually (isOpen_Iio.mem_nhds hp₁)] with θ hθ₀ hθ₁
    rw [InformationTheory.binaryKLDiv_def, mul_log_div_eq q (ne_of_gt hθ₀),
      mul_log_div_eq (1 - q) (ne_of_gt (sub_pos.mpr hθ₁))]
  have h_sum := (((hasFDerivAt_const (Real.log q) θ₀).sub (hp.log hp_ne)).const_mul q).add
    (((hasFDerivAt_const (Real.log (1 - q)) θ₀).sub (h_1p.log h1p_ne)).const_mul (1 - q))
  have h_alg :
      q • (0 - (p θ₀)⁻¹ • p') + (1 - q) • (0 - (1 - p θ₀)⁻¹ • (-p')) =
        -q • ((p θ₀)⁻¹ • p') + ((1 - q) / (1 - p θ₀)) • p' := by
    rw [zero_sub, zero_sub, smul_neg, ← neg_smul, smul_neg, smul_neg, smul_neg, neg_neg]
    congr 1; rw [smul_smul, div_eq_mul_inv]
  rw [h_alg] at h_sum
  exact h_sum.congr_of_eventuallyEq h_ev

/-- Fréchet derivative of $\theta \mapsto D_{\mathrm{KL}}^{\mathrm{bin}}(q \,\Vert\, p(\theta))$:
$\left(-\frac{q}{p(\theta)} + \frac{1 - q}{1 - p(\theta)}\right) \nabla p(\theta)$. -/
theorem hasFDerivAt_reverse_binaryKLDiv {p : E → ℝ} {p' : E →L[ℝ] ℝ} {θ₀ : E} (q : ℝ)
    (hp : HasFDerivAt p p' θ₀) (hp₀ : 0 < p θ₀) (hp₁ : p θ₀ < 1) :
    HasFDerivAt (fun θ ↦ InformationTheory.binaryKLDiv q (p θ))
      ((-(q / p θ₀) + (1 - q) / (1 - p θ₀)) • p') θ₀ := by
  have h := hasFDerivAt_reverse_binaryKLDiv_expanded q hp hp₀ hp₁
  have h_alg :
      -q • ((p θ₀)⁻¹ • p') + ((1 - q) / (1 - p θ₀)) • p' =
        (-(q / p θ₀) + (1 - q) / (1 - p θ₀)) • p' := by
    rw [smul_smul, ← add_smul, neg_mul, ← div_eq_mul_inv]
  rwa [h_alg] at h

/-- Fréchet derivative binary KL gradient identity:
$\nabla (\log p(\theta) + D_{\mathrm{KL}}^{\mathrm{bin}}(q \,\Vert\, p(\theta))) =
\frac{1 - q}{1 - p(\theta)} (p(\theta)^{-1} \nabla p(\theta))$. -/
theorem hasFDerivAt_log_add_reverse_binaryKLDiv {p : E → ℝ} {p' : E →L[ℝ] ℝ} {θ₀ : E} (q : ℝ)
    (hp : HasFDerivAt p p' θ₀) (hp₀ : 0 < p θ₀) (hp₁ : p θ₀ < 1) :
    HasFDerivAt (fun θ ↦ Real.log (p θ) + InformationTheory.binaryKLDiv q (p θ))
      (((1 - q) / (1 - p θ₀)) • ((p θ₀)⁻¹ • p')) θ₀ := by
  have hp_ne : p θ₀ ≠ 0 := ne_of_gt hp₀
  have h_sum := (hasFDerivAt_log_prob hp hp_ne).add
    (hasFDerivAt_reverse_binaryKLDiv_expanded q hp hp₀ hp₁)
  set g : E →L[ℝ] ℝ := (p θ₀)⁻¹ • p'
  have hp'_eq : p' = p θ₀ • g := by
    change p' = p θ₀ • ((p θ₀)⁻¹ • p')
    rw [smul_smul, mul_inv_cancel₀ hp_ne, one_smul]
  have h_alg :
      g + (-q • g + ((1 - q) / (1 - p θ₀)) • p') = ((1 - q) / (1 - p θ₀)) • g := by
    have h1 : ((1 - q) / (1 - p θ₀)) • p' = ((1 - q) * p θ₀ / (1 - p θ₀)) • g := by
      rw [hp'_eq, smul_smul, div_mul_eq_mul_div]
    have h2 : g + (-q • g + ((1 - q) * p θ₀ / (1 - p θ₀)) • g) =
        ((1 - q) + (1 - q) * p θ₀ / (1 - p θ₀)) • g := by
      rw [← add_smul]
      conv_lhs => arg 1; rw [← one_smul ℝ g]
      rw [← add_smul]; congr 1; ring
    rw [h1, h2, binary_kl_gradient_coeff_eq (ne_of_lt hp₁)]
  rwa [h_alg] at h_sum

/-- Fréchet `fderiv` binary KL gradient identity:
$\nabla (\log p(\theta) + D_{\mathrm{KL}}^{\mathrm{bin}}(q \,\Vert\, p(\theta))) =
\frac{1 - q}{1 - p(\theta)} \nabla \log p(\theta)$. -/
theorem fderiv_log_add_reverse_binaryKLDiv {p : E → ℝ} {p' : E →L[ℝ] ℝ} {θ₀ : E} (q : ℝ)
    (hp : HasFDerivAt p p' θ₀) (hp₀ : 0 < p θ₀) (hp₁ : p θ₀ < 1) :
    fderiv ℝ (fun θ ↦ Real.log (p θ) + InformationTheory.binaryKLDiv q (p θ)) θ₀ =
      ((1 - q) / (1 - p θ₀)) • fderiv ℝ (fun θ ↦ Real.log (p θ)) θ₀ := by
  rw [(hasFDerivAt_log_add_reverse_binaryKLDiv q hp hp₀ hp₁).fderiv,
    (hasFDerivAt_log_prob hp (ne_of_gt hp₀)).fderiv]

/-- Fréchet derivative of the per-token BPO loss with stop-gradient `mask` and `wDetached`. -/
theorem hasFDerivAt_bpoTokenLoss (adv mask wDetached C : ℝ)
    {p : E → ℝ} {p' : E →L[ℝ] ℝ} {θ₀ : E} (hp : HasFDerivAt p p' θ₀) (hp_pos : 0 < p θ₀) :
    HasFDerivAt (fun θ ↦ bpoTokenLoss adv mask wDetached C (p θ))
      ((-adv * mask * min wDetached C) • ((p θ₀)⁻¹ • p')) θ₀ := by
  exact (hasFDerivAt_log_prob hp (ne_of_gt hp_pos)).const_mul (-adv * mask * min wDetached C)

/-- Fréchet `fderiv` of the per-token BPO loss in terms of $\nabla \log p(\theta)$. -/
theorem fderiv_bpoTokenLoss (adv mask wDetached C : ℝ)
    {p : E → ℝ} {p' : E →L[ℝ] ℝ} {θ₀ : E} (hp : HasFDerivAt p p' θ₀) (hp_pos : 0 < p θ₀) :
    fderiv ℝ (fun θ ↦ bpoTokenLoss adv mask wDetached C (p θ)) θ₀ =
      (-adv * mask * min wDetached C) • fderiv ℝ (fun θ ↦ Real.log (p θ)) θ₀ := by
  rw [(hasFDerivAt_bpoTokenLoss adv mask wDetached C hp hp_pos).fderiv,
    (hasFDerivAt_log_prob hp (ne_of_gt hp_pos)).fderiv]

end BinaryKLFDeriv

/-- Scalar derivative of $\theta \mapsto D_{\mathrm{KL}}^{\mathrm{bin}}(q \,\Vert\, p(\theta))$. -/
theorem hasDerivAt_reverse_binaryKLDiv {p : ℝ → ℝ} {p' θ₀ : ℝ} (q : ℝ)
    (hp : HasDerivAt p p' θ₀) (hp₀ : 0 < p θ₀) (hp₁ : p θ₀ < 1) :
    HasDerivAt (fun θ ↦ InformationTheory.binaryKLDiv q (p θ))
      ((-(q / p θ₀) + (1 - q) / (1 - p θ₀)) * p') θ₀ := by
  simpa using (hasFDerivAt_reverse_binaryKLDiv q hp.hasFDerivAt hp₀ hp₁).hasDerivAt

/-- Scalar `HasDerivAt` formulation of the binary KL gradient identity. -/
theorem hasDerivAt_log_add_reverse_binaryKLDiv {p : ℝ → ℝ} {p' θ₀ : ℝ} (q : ℝ)
    (hp : HasDerivAt p p' θ₀) (hp₀ : 0 < p θ₀) (hp₁ : p θ₀ < 1) :
    HasDerivAt (fun θ ↦ Real.log (p θ) + InformationTheory.binaryKLDiv q (p θ))
      (((1 - q) / (1 - p θ₀)) * (p' / p θ₀)) θ₀ := by
  have h := (hasFDerivAt_log_add_reverse_binaryKLDiv q hp.hasFDerivAt hp₀ hp₁).hasDerivAt
  simpa [div_eq_inv_mul] using h

/-- Scalar `deriv` formulation of the binary KL gradient identity. -/
theorem deriv_log_add_reverse_binaryKLDiv {p : ℝ → ℝ} {p' θ₀ : ℝ} (q : ℝ)
    (hp : HasDerivAt p p' θ₀) (hp₀ : 0 < p θ₀) (hp₁ : p θ₀ < 1) :
    deriv (fun θ ↦ Real.log (p θ) + InformationTheory.binaryKLDiv q (p θ)) θ₀ =
      ((1 - q) / (1 - p θ₀)) * deriv (fun θ ↦ Real.log (p θ)) θ₀ := by
  rw [(hasDerivAt_log_add_reverse_binaryKLDiv q hp hp₀ hp₁).deriv,
    (hasDerivAt_log_prob hp (ne_of_gt hp₀)).deriv]

/-- Scalar derivative of the per-token BPO loss with stop-gradient `mask` and `wDetached`. -/
theorem hasDerivAt_bpoTokenLoss (adv mask wDetached C : ℝ)
    {p : ℝ → ℝ} {p' θ₀ : ℝ} (hp : HasDerivAt p p' θ₀) (hp_pos : 0 < p θ₀) :
    HasDerivAt (fun θ ↦ bpoTokenLoss adv mask wDetached C (p θ))
      (-adv * mask * min wDetached C * (p' / p θ₀)) θ₀ := by
  have h := (hasFDerivAt_bpoTokenLoss adv mask wDetached C hp.hasFDerivAt hp_pos).hasDerivAt
  simpa [div_eq_inv_mul] using h

end Papers.arxiv_2609_15987

end
