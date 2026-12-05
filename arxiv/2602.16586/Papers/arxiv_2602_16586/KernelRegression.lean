module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Logan, Ning Qi, Bolun Xu,
   "Nonparametric Kernel Regression for Coordinated Energy Storage Peak Shaving with Stacked
   Services", arXiv:2602.16586, https://arxiv.org/abs/2602.16586. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.Regression
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonparametric Kernel Regression for SoC Reserve and Peak Shaving Prediction

This module formalizes Section III-A of Emily Logan, Ning Qi, and Bolun Xu,
*Nonparametric Kernel Regression for Coordinated Energy Storage Peak Shaving with Stacked Services*
(`arXiv:2602.16586`, IEEE PES GM 2026), built directly on the metric-space Nadaraya–Watson kernel
regression framework (`ProbabilityTheory.nadarayaWatsonWeight` and
`ProbabilityTheory.nadarayaWatsonEstimator`).

## Main declarations

- `featureVec`: assembles the $(T + 2)$-dimensional Euclidean feature vector
  $\mathbf{X} = [\mathbf{D}, t_{\sin}, t_{\cos}]$ in `EuclideanSpace ℝ (Fin (T + 2))` combining a
  $T$-step look-back demand window with daily sinusoidal time-of-day encodings.
- `dist_featureVec_sq`: exact decomposition of the squared Euclidean distance
  $\|\mathbf{X}_1 - \mathbf{X}_2\|_2^2$ into demand-window and time-of-day squared differences.
- `gaussianKernel`, `knnKernelWeight`: normalized $K$-nearest-neighbor Gaussian kernel weights
  $w_{t,s}$ from equation (7) via `ProbabilityTheory.nadarayaWatsonWeight`.
- `knnKernelWeight_nonneg`, `sum_knnKernelWeight_eq_one`, `knnKernelWeight_eq`: non-negativity,
  partition-of-unity normalization, and exact exponential ratio representation of $w_{t,s}$.
- `predictedPeakTarget`, `le_predictedPeakTarget`, `predictedPeakTarget_le`: weighted-average
  peak shaving target prediction $p^{\mathrm{pred}}_{t+1}$ from equation (9) via
  `ProbabilityTheory.nadarayaWatsonEstimator` and its convex-hull bounds.
- `cumWeight`, `alphaBracketInterp`, `alphaConfidenceSoC`: $\alpha$-confidence quantile
  interpolation for the next-step state-of-charge reserve $\hat{e}^\alpha_{t+1}$ from equations
  (8a)–(8d), together with range bounds and monotonicity with respect to $\alpha \in (0, 1)$.

## Source correspondence

From `PS.tex` (`arXiv:2602.16586`):

- Section III-A (`PS.tex:340–351`): `featureVec`, `dist_featureVec_sq`.
- `\label{kernel_weights}` (`PS.tex:355–362`): `gaussianKernel`, `knnKernelWeight`,
  `knnKernelWeight_eq`, `knnKernelWeight_nonneg`, `sum_knnKernelWeight_eq_one`.
- Equations (8a)–(8d) (`PS.tex:365–376`): `cumWeight`, `alphaBracketInterp`,
  `alphaBracketInterp_eq_convexCombo`, `alphaConfidenceSoC`, `alphaConfidenceSoC_mem_Icc`,
  `alphaConfidenceSoC_mono`.
- Equation (9) (`PS.tex:383–385`): `predictedPeakTarget`, `predictedPeakTarget_eq_sum`,
  `le_predictedPeakTarget`, `predictedPeakTarget_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_16586

open Finset BigOperators

section FeatureAndKernel

/-- Assemble the $(T + 2)$-dimensional Euclidean feature vector
$\mathbf{X} = [\mathbf{D}, t_{\sin}, t_{\cos}]$ in `EuclideanSpace ℝ (Fin (T + 2))` from a
$T$-step look-back demand window `demandWin` and daily cyclic time-of-day features `tSin` and
`tCos`. -/
noncomputable def featureVec {T : ℕ} (demandWin : Fin T → ℝ) (tSin tCos : ℝ) :
    EuclideanSpace ℝ (Fin (T + 2)) :=
  WithLp.toLp 2 (fun i : Fin (T + 2) ↦
    if h : (i : ℕ) < T then demandWin ⟨i, h⟩
    else if (i : ℕ) = T then tSin else tCos)

/-- Evaluation of `featureVec` on demand-window coordinates $0 \le i < T$. -/
@[simp]
lemma featureVec_apply_of_lt {T : ℕ} (demandWin : Fin T → ℝ) (tSin tCos : ℝ)
    (i : Fin T) :
    featureVec demandWin tSin tCos ⟨i, Nat.lt_add_right 2 i.2⟩ = demandWin i := by
  simp [featureVec, i.2]

/-- Evaluation of `featureVec` on the $\sin$ time-of-day coordinate $T$. -/
@[simp]
lemma featureVec_apply_sin {T : ℕ} (demandWin : Fin T → ℝ) (tSin tCos : ℝ) :
    featureVec demandWin tSin tCos ⟨T, by omega⟩ = tSin := by
  simp [featureVec]

/-- Evaluation of `featureVec` on the $\cos$ time-of-day coordinate $T + 1$. -/
@[simp]
lemma featureVec_apply_cos {T : ℕ} (demandWin : Fin T → ℝ) (tSin tCos : ℝ) :
    featureVec demandWin tSin tCos ⟨T + 1, by omega⟩ = tCos := by
  simp [featureVec]

/-- Exact decomposition of the squared Euclidean distance between two feature vectors
$\mathbf{X}_1 = [\mathbf{D}_1, s_1, c_1]$ and $\mathbf{X}_2 = [\mathbf{D}_2, s_2, c_2]$. -/
theorem dist_featureVec_sq {T : ℕ} (D₁ D₂ : Fin T → ℝ) (s₁ c₁ s₂ c₂ : ℝ) :
    dist (featureVec D₁ s₁ c₁) (featureVec D₂ s₂ c₂) ^ 2 =
      (∑ i : Fin T, (D₁ i - D₂ i) ^ 2) + (s₁ - s₂) ^ 2 + (c₁ - c₂) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [Real.dist_eq, sq_abs]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hcos :
      ((featureVec D₁ s₁ c₁).ofLp (Fin.last (T + 1)) -
        (featureVec D₂ s₂ c₂).ofLp (Fin.last (T + 1))) ^ 2 = (c₁ - c₂) ^ 2 := by
    have hlast : Fin.last (T + 1) = (⟨T + 1, by omega⟩ : Fin (T + 2)) := rfl
    rw [hlast, featureVec_apply_cos, featureVec_apply_cos]
  have hsin :
      ((featureVec D₁ s₁ c₁).ofLp (Fin.last T).castSucc -
        (featureVec D₂ s₂ c₂).ofLp (Fin.last T).castSucc) ^ 2 = (s₁ - s₂) ^ 2 := by
    have hmid : (Fin.last T).castSucc = (⟨T, by omega⟩ : Fin (T + 2)) := rfl
    rw [hmid, featureVec_apply_sin, featureVec_apply_sin]
  have hwin :
      (∑ i : Fin T,
        ((featureVec D₁ s₁ c₁).ofLp i.castSucc.castSucc -
          (featureVec D₂ s₂ c₂).ofLp i.castSucc.castSucc) ^ 2) =
        ∑ i : Fin T, (D₁ i - D₂ i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : i.castSucc.castSucc = (⟨i, Nat.lt_add_right 2 i.2⟩ : Fin (T + 2)) := rfl
    rw [hi, featureVec_apply_of_lt, featureVec_apply_of_lt]
  rw [hcos, hsin, hwin]

/-- Scaled Gaussian kernel $u \mapsto \exp(-u^2 / (2T))$ used in equation (7). -/
noncomputable def gaussianKernel (T : ℕ) (u : ℝ) : ℝ :=
  Real.exp (-u ^ 2 / (2 * (T : ℝ)))

/-- Unfolding lemma for `gaussianKernel`. -/
lemma gaussianKernel_def (T : ℕ) :
    gaussianKernel T = fun u ↦ Real.exp (-u ^ 2 / (2 * (T : ℝ))) := by
  ext u
  simp [gaussianKernel]

/-- Pointwise evaluation of `gaussianKernel`. -/
@[simp]
lemma gaussianKernel_apply (T : ℕ) (u : ℝ) :
    gaussianKernel T u = Real.exp (-u ^ 2 / (2 * (T : ℝ))) := by
  simp [gaussianKernel]

/-- Strict positivity of `gaussianKernel`. -/
lemma gaussianKernel_pos (T : ℕ) (u : ℝ) : 0 < gaussianKernel T u := by
  rw [gaussianKernel_apply]
  exact Real.exp_pos _

/-- Normalized $K$-nearest-neighbor Gaussian kernel weight $w_{t,s}$ from equation (7),
defined via `ProbabilityTheory.nadarayaWatsonWeight`. -/
noncomputable def knnKernelWeight {α κ : Type*} [PseudoMetricSpace α] [Fintype κ]
    (T : ℕ) (σ : ℝ) (xHist : κ → α) (xCurr : α) (s : κ) : ℝ :=
  ProbabilityTheory.nadarayaWatsonWeight (gaussianKernel T) σ xHist xCurr s

/-- Positivity of the Nadaraya–Watson denominator for `gaussianKernel` on a nonempty neighbor
set. -/
theorem knnKernelDenom_pos {α κ : Type*} [PseudoMetricSpace α] [Fintype κ] [Nonempty κ]
    (T : ℕ) (σ : ℝ) (xHist : κ → α) (xCurr : α) :
    0 < ProbabilityTheory.nadarayaWatsonDenom (gaussianKernel T) σ xHist xCurr := by
  rw [ProbabilityTheory.nadarayaWatsonDenom_apply]
  exact Finset.sum_pos (fun i _ ↦ gaussianKernel_pos T _) Finset.univ_nonempty

/-- Non-negativity $0 \le w_{t,s}$ of the KNN Gaussian kernel weights. -/
theorem knnKernelWeight_nonneg {α κ : Type*} [PseudoMetricSpace α] [Fintype κ]
    (T : ℕ) (σ : ℝ) (xHist : κ → α) (xCurr : α) (s : κ) :
    0 ≤ knnKernelWeight T σ xHist xCurr s :=
  ProbabilityTheory.nadarayaWatsonWeight_nonneg
    (fun u ↦ (gaussianKernel_pos T u).le) σ xHist xCurr s

/-- Partition of unity $\sum_{s \in \mathrm{KNN}(t)} w_{t,s} = 1$ on any nonempty neighbor set. -/
theorem sum_knnKernelWeight_eq_one {α κ : Type*} [PseudoMetricSpace α] [Fintype κ] [Nonempty κ]
    (T : ℕ) (σ : ℝ) (xHist : κ → α) (xCurr : α) :
    ∑ s : κ, knnKernelWeight T σ xHist xCurr s = 1 :=
  ProbabilityTheory.sum_nadarayaWatsonWeight_eq_one (knnKernelDenom_pos T σ xHist xCurr).ne'

/-- Exact exponential quotient formula for `knnKernelWeight` matching equation (7) when `σ ≠ 0`:
$w_{t,s}$ equals $\exp(-\|\mathbf{X}_t - \mathbf{X}^{\mathrm{hist}}_s\|_2^2 / (2T\sigma^2))$
normalized over $j \in \mathrm{KNN}(t)$. -/
theorem knnKernelWeight_eq {α κ : Type*} [PseudoMetricSpace α] [Fintype κ] [Nonempty κ]
    (T : ℕ) {σ : ℝ} (hσ : σ ≠ 0) (xHist : κ → α) (xCurr : α) (s : κ) :
    knnKernelWeight T σ xHist xCurr s =
      Real.exp (-dist xCurr (xHist s) ^ 2 / (2 * (T : ℝ) * σ ^ 2)) /
        ∑ j : κ, Real.exp (-dist xCurr (xHist j) ^ 2 / (2 * (T : ℝ) * σ ^ 2)) := by
  unfold knnKernelWeight
  rw [ProbabilityTheory.nadarayaWatsonWeight_of_ne_zero (knnKernelDenom_pos T σ xHist xCurr).ne',
    ProbabilityTheory.nadarayaWatsonDenom_apply]
  have hterm : ∀ i : κ,
      gaussianKernel T (dist xCurr (xHist i) / σ) =
        Real.exp (-dist xCurr (xHist i) ^ 2 / (2 * (T : ℝ) * σ ^ 2)) := by
    intro i
    rw [gaussianKernel_apply]
    congr 1
    field_simp [hσ]
  rw [hterm s]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ hterm j

/-- Predicted peak shaving target $p^{\mathrm{pred}}_{t+1}$ from equation (9), defined via
`ProbabilityTheory.nadarayaWatsonEstimator`. -/
noncomputable def predictedPeakTarget {α κ : Type*} [PseudoMetricSpace α] [Fintype κ]
    (T : ℕ) (σ : ℝ) (xHist : κ → α) (pHist : κ → ℝ) (xCurr : α) : ℝ :=
  ProbabilityTheory.nadarayaWatsonEstimator (gaussianKernel T) σ xHist pHist xCurr

/-- Expansion of `predictedPeakTarget` as a weighted sum over `KNN(t)`. -/
theorem predictedPeakTarget_eq_sum {α κ : Type*} [PseudoMetricSpace α] [Fintype κ]
    (T : ℕ) (σ : ℝ) (xHist : κ → α) (pHist : κ → ℝ) (xCurr : α) :
    predictedPeakTarget T σ xHist pHist xCurr =
      ∑ s : κ, knnKernelWeight T σ xHist xCurr s * pHist s := by
  rw [predictedPeakTarget, ProbabilityTheory.nadarayaWatsonEstimator_apply,
    ProbabilityTheory.linearSmoother_apply]
  rfl

/-- Lower bound on `predictedPeakTarget` when all historical peak targets satisfy `a ≤ pHist s`. -/
theorem le_predictedPeakTarget {α κ : Type*} [PseudoMetricSpace α] [Fintype κ] [Nonempty κ]
    (T : ℕ) (σ : ℝ) (xHist : κ → α) (pHist : κ → ℝ) (xCurr : α) {a : ℝ}
    (ha : ∀ s : κ, a ≤ pHist s) :
    a ≤ predictedPeakTarget T σ xHist pHist xCurr :=
  ProbabilityTheory.le_nadarayaWatsonEstimator (knnKernelDenom_pos T σ xHist xCurr).ne'
    (fun u ↦ (gaussianKernel_pos T u).le) ha

/-- Upper bound on `predictedPeakTarget` when all historical peak targets satisfy `pHist s ≤ b`. -/
theorem predictedPeakTarget_le {α κ : Type*} [PseudoMetricSpace α] [Fintype κ] [Nonempty κ]
    (T : ℕ) (σ : ℝ) (xHist : κ → α) (pHist : κ → ℝ) (xCurr : α) {b : ℝ}
    (hb : ∀ s : κ, pHist s ≤ b) :
    predictedPeakTarget T σ xHist pHist xCurr ≤ b :=
  ProbabilityTheory.nadarayaWatsonEstimator_le (knnKernelDenom_pos T σ xHist xCurr).ne'
    (fun u ↦ (gaussianKernel_pos T u).le) hb

end FeatureAndKernel

section QuantileSoC

/-- Cumulative weight sequence $W_k = \sum_{i < k} w_i$ for $k \in \{0, \dots, K\}$, with
$W_0 = 0$ and $W_K = \sum_{i=0}^{K-1} w_i$. -/
def cumWeight {K : ℕ} (w : Fin K → ℝ) (k : Fin (K + 1)) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ (i : ℕ) < (k : ℕ)), w i

/-- $W_0 = 0$. -/
@[simp]
lemma cumWeight_zero {K : ℕ} (w : Fin K → ℝ) : cumWeight w 0 = 0 := by
  simp [cumWeight]

/-- One-step cumulative weight recurrence $W_{k+1} = W_k + w_k$. -/
lemma cumWeight_succ {K : ℕ} (w : Fin K → ℝ) (k : Fin K) :
    cumWeight w k.succ = cumWeight w k.castSucc + w k := by
  unfold cumWeight
  have hsplit :
      Finset.univ.filter (fun i : Fin K ↦ (i : ℕ) < (k.succ : ℕ)) =
        insert k (Finset.univ.filter (fun i : Fin K ↦ (i : ℕ) < (k.castSucc : ℕ))) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_succ,
      Fin.val_castSucc, Fin.ext_iff]
    omega
  have hnotmem :
      k ∉ Finset.univ.filter (fun i : Fin K ↦ (i : ℕ) < (k.castSucc : ℕ)) := by
    simp
  rw [hsplit, Finset.sum_insert hnotmem]
  ring

/-- $W_K = \sum_{i=0}^{K-1} w_i = 1$ when weights are normalized. -/
lemma cumWeight_last {K : ℕ} {w : Fin K → ℝ} (hw : ∑ i : Fin K, w i = 1) :
    cumWeight w (Fin.last K) = 1 := by
  unfold cumWeight
  have huniv :
      Finset.univ.filter (fun i : Fin K ↦ (i : ℕ) < (Fin.last K : ℕ)) = Finset.univ := by
    ext i
    simp
  rw [huniv, hw]

/-- Monotonicity of cumulative weights $W_0 \le W_1 \le \dots \le W_K$ for non-negative weights. -/
theorem cumWeight_mono {K : ℕ} {w : Fin K → ℝ} (hw : ∀ i : Fin K, 0 ≤ w i) :
    Monotone (cumWeight w) := by
  intro a b hab
  unfold cumWeight
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) (fun i _ _ ↦ hw i)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact lt_of_lt_of_le hi hab

/-- Left-endpoint SoC value $e^{\mathrm{hist}}_{k-1}$ for bracket $k \in \{0, \dots, K-1\}$,
clamping to $e^{\mathrm{hist}}_0$ at the boundary $k = 0$. -/
def prevSortedSoC {K : ℕ} (eSorted : Fin K → ℝ) (k : Fin K) : ℝ :=
  if hk : 0 < (k : ℕ) then eSorted ⟨(k : ℕ) - 1, by omega⟩ else eSorted k

lemma prevSortedSoC_le_self {K : ℕ} {eSorted : Fin K → ℝ} (hmono : Monotone eSorted) (k : Fin K) :
    prevSortedSoC eSorted k ≤ eSorted k := by
  unfold prevSortedSoC
  split_ifs with hk
  · exact hmono (by simp [Fin.le_def])
  · exact le_rfl

lemma first_le_prevSortedSoC {K : ℕ} (hK : 0 < K) {eSorted : Fin K → ℝ}
    (hmono : Monotone eSorted) (k : Fin K) :
    eSorted ⟨0, hK⟩ ≤ prevSortedSoC eSorted k := by
  unfold prevSortedSoC
  split_ifs with hk <;> exact hmono (by simp [Fin.le_def])

/-- Linear quantile interpolation formula from equation (8a) on the $k$-th cumulative-weight
bracket $[W_k, W_{k+1}]$. -/
noncomputable def alphaBracketInterp {K : ℕ} (eSorted w : Fin K → ℝ) (k : Fin K) (α : ℝ) : ℝ :=
  eSorted k +
    ((α - cumWeight w k.succ) / (cumWeight w k.succ - cumWeight w k.castSucc)) *
      (eSorted k - prevSortedSoC eSorted k)

/-- Convex-combination identity showing that equation (8a) equals the linear interpolation
between `prevSortedSoC eSorted k` and `eSorted k` whenever $W_k < W_{k+1}$. -/
theorem alphaBracketInterp_eq_convexCombo {K : ℕ} (eSorted w : Fin K → ℝ) (k : Fin K) (α : ℝ)
    (hpos : cumWeight w k.castSucc < cumWeight w k.succ) :
    alphaBracketInterp eSorted w k α =
      ((cumWeight w k.succ - α) / (cumWeight w k.succ - cumWeight w k.castSucc)) *
        prevSortedSoC eSorted k +
      ((α - cumWeight w k.castSucc) / (cumWeight w k.succ - cumWeight w k.castSucc)) *
        eSorted k := by
  have hne : cumWeight w k.succ - cumWeight w k.castSucc ≠ 0 := sub_ne_zero.mpr hpos.ne'
  unfold alphaBracketInterp
  field_simp [hne]
  ring

/-- Bracket enclosure $e^{\mathrm{hist}}_{k-1} \le \hat{e}^\alpha \le e^{\mathrm{hist}}_k$ when
$W_k \le \alpha \le W_{k+1}$ and $W_k < W_{k+1}$. -/
theorem alphaBracketInterp_mem_Icc {K : ℕ} {eSorted w : Fin K → ℝ}
    (hmono : Monotone eSorted) {k : Fin K} {α : ℝ}
    (hlo : cumWeight w k.castSucc ≤ α) (hhi : α ≤ cumWeight w k.succ)
    (hpos : cumWeight w k.castSucc < cumWeight w k.succ) :
    prevSortedSoC eSorted k ≤ alphaBracketInterp eSorted w k α ∧
      alphaBracketInterp eSorted w k α ≤ eSorted k := by
  rw [alphaBracketInterp_eq_convexCombo eSorted w k α hpos]
  have hden : 0 < cumWeight w k.succ - cumWeight w k.castSucc := sub_pos.mpr hpos
  set a := (cumWeight w k.succ - α) / (cumWeight w k.succ - cumWeight w k.castSucc)
  set b := (α - cumWeight w k.castSucc) / (cumWeight w k.succ - cumWeight w k.castSucc)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hhi) hden.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hlo) hden.le
  have hab : a + b = 1 := by
    dsimp only [a, b]
    rw [← add_div, sub_add_sub_cancel, div_self hden.ne']
  have he : prevSortedSoC eSorted k ≤ eSorted k := prevSortedSoC_le_self hmono k
  constructor
  · calc prevSortedSoC eSorted k = (a + b) * prevSortedSoC eSorted k := by rw [hab, one_mul]
      _ = a * prevSortedSoC eSorted k + b * prevSortedSoC eSorted k := by ring
      _ ≤ a * prevSortedSoC eSorted k + b * eSorted k :=
          add_le_add_right (mul_le_mul_of_nonneg_left he hb) _
  · calc a * prevSortedSoC eSorted k + b * eSorted k
        ≤ a * eSorted k + b * eSorted k :=
          add_le_add_left (mul_le_mul_of_nonneg_left he ha) _
      _ = (a + b) * eSorted k := by ring
      _ = eSorted k := by rw [hab, one_mul]

/-- Existence of a positive-weight bracket $W_k \le \alpha \le W_{k+1}$ with $W_k < W_{k+1}$
for every $\alpha \in (0, 1)$. -/
theorem exists_alpha_bracket {K : ℕ} {w : Fin K → ℝ}
    (hw_nonneg : ∀ i : Fin K, 0 ≤ w i) (hw_sum : ∑ i : Fin K, w i = 1)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ k : Fin K, cumWeight w k.castSucc ≤ α ∧ α ≤ cumWeight w k.succ ∧
      cumWeight w k.castSucc < cumWeight w k.succ := by
  by_contra hnone
  push Not at hnone
  have hle : ∀ m : ℕ, (hm : m ≤ K) → cumWeight w ⟨m, Nat.lt_succ_of_le hm⟩ < α := by
    intro m
    induction m with
    | zero =>
        intro _
        simpa using hα₀
    | succ m ih =>
        intro hm
        have hm' : m ≤ K := Nat.le_of_succ_le hm
        have hprev : cumWeight w ⟨m, Nat.lt_succ_of_le hm'⟩ < α := ih hm'
        let k : Fin K := ⟨m, hm⟩
        have hcast : cumWeight w k.castSucc = cumWeight w ⟨m, Nat.lt_succ_of_le hm'⟩ := rfl
        have hsucc : cumWeight w k.succ = cumWeight w ⟨m + 1, Nat.lt_succ_of_le hm⟩ := rfl
        by_cases heq : cumWeight w k.castSucc = cumWeight w k.succ
        · rw [← hsucc, ← heq, hcast]
          exact hprev
        · have hlt : cumWeight w k.castSucc < cumWeight w k.succ :=
            lt_of_le_of_ne (cumWeight_mono hw_nonneg (Fin.castSucc_le_succ k)) heq
          by_contra hnotlt
          push Not at hnotlt
          exact absurd (hnone k (hcast ▸ hprev.le) (hsucc ▸ hnotlt)) (not_le.mpr hlt)
  have hlast := hle K le_rfl
  have hlast_eq : cumWeight w ⟨K, Nat.lt_succ_self K⟩ = 1 := cumWeight_last hw_sum
  linarith

/-- Predicted $\alpha$-confidence state-of-charge reserve $\hat{e}^\alpha_{t+1}$ from equations
(8a)–(8d), obtained by linear interpolation of the sorted historical SoC values `eSorted` at a
positive-weight cumulative bracket $[W_k, W_{k+1}]$ containing $\alpha \in (0, 1)$
(defaulting to `0` outside valid normalized-weight / $\alpha \in (0, 1)$ inputs). -/
noncomputable def alphaConfidenceSoC {K : ℕ} (eSorted w : Fin K → ℝ) (α : ℝ) : ℝ :=
  if h : (∀ i : Fin K, 0 ≤ w i) ∧ (∑ i : Fin K, w i = 1) ∧ 0 < α ∧ α < 1 then
    let k := Classical.choose (exists_alpha_bracket h.1 h.2.1 h.2.2.1 h.2.2.2)
    alphaBracketInterp eSorted w k α
  else 0

/-- Specification of the selected bracket for `alphaConfidenceSoC` when `α ∈ (0, 1)` and `w` is a
normalized non-negative weight vector. -/
theorem exists_alphaConfidenceSoC_bracket {K : ℕ} (eSorted : Fin K → ℝ) {w : Fin K → ℝ}
    (hw_nonneg : ∀ i : Fin K, 0 ≤ w i) (hw_sum : ∑ i : Fin K, w i = 1)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ k : Fin K,
      cumWeight w k.castSucc ≤ α ∧ α ≤ cumWeight w k.succ ∧
      cumWeight w k.castSucc < cumWeight w k.succ ∧
      alphaConfidenceSoC eSorted w α = alphaBracketInterp eSorted w k α := by
  have h : (∀ i : Fin K, 0 ≤ w i) ∧ (∑ i : Fin K, w i = 1) ∧ 0 < α ∧ α < 1 :=
    ⟨hw_nonneg, hw_sum, hα₀, hα₁⟩
  let k := Classical.choose (exists_alpha_bracket h.1 h.2.1 h.2.2.1 h.2.2.2)
  have hk := Classical.choose_spec (exists_alpha_bracket h.1 h.2.1 h.2.2.1 h.2.2.2)
  refine ⟨k, hk.1, hk.2.1, hk.2.2, ?_⟩
  unfold alphaConfidenceSoC
  split_ifs
  rfl

/-- Global range bounds $e^{\mathrm{hist}}_0 \le \hat{e}^\alpha_{t+1} \le e^{\mathrm{hist}}_{K-1}$
for the $\alpha$-confidence SoC reserve prediction whenever `eSorted` is monotone and
`α ∈ (0, 1)`. -/
theorem alphaConfidenceSoC_mem_Icc {K : ℕ} (hK : 0 < K) {eSorted w : Fin K → ℝ}
    (hmono : Monotone eSorted) (hw_nonneg : ∀ i : Fin K, 0 ≤ w i)
    (hw_sum : ∑ i : Fin K, w i = 1) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    eSorted ⟨0, hK⟩ ≤ alphaConfidenceSoC eSorted w α ∧
      alphaConfidenceSoC eSorted w α ≤ eSorted ⟨K - 1, by omega⟩ := by
  rcases exists_alphaConfidenceSoC_bracket eSorted hw_nonneg hw_sum hα₀ hα₁ with
    ⟨k, hlo, hhi, hpos, heq⟩
  rw [heq]
  rcases alphaBracketInterp_mem_Icc hmono hlo hhi hpos with ⟨h1, h2⟩
  refine ⟨(first_le_prevSortedSoC hK hmono k).trans h1, h2.trans (hmono ?_)⟩
  simp only [Fin.le_def]
  omega

/-- Monotonicity of $\hat{e}^\alpha_{t+1}$ with respect to the confidence parameter $\alpha$:
for $0 < \alpha_1 \le \alpha_2 < 1$ and monotone sorted historical SoC values `eSorted`,
$\hat{e}^{\alpha_1}_{t+1} \le \hat{e}^{\alpha_2}_{t+1}$. -/
theorem alphaConfidenceSoC_mono {K : ℕ} {eSorted w : Fin K → ℝ}
    (hmono : Monotone eSorted) (hw_nonneg : ∀ i : Fin K, 0 ≤ w i)
    (hw_sum : ∑ i : Fin K, w i = 1) {α₁ α₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₁₂ : α₁ ≤ α₂) (hα₂ : α₂ < 1) :
    alphaConfidenceSoC eSorted w α₁ ≤ alphaConfidenceSoC eSorted w α₂ := by
  rcases eq_or_lt_of_le hα₁₂ with rfl | hα₁₂_lt
  · exact le_rfl
  · rcases exists_alphaConfidenceSoC_bracket eSorted hw_nonneg hw_sum hα₁ (hα₁₂_lt.trans hα₂)
      with ⟨k₁, hlo₁, hhi₁, hpos₁, heq₁⟩
    rcases exists_alphaConfidenceSoC_bracket eSorted hw_nonneg hw_sum (hα₁.trans hα₁₂_lt) hα₂
      with ⟨k₂, hlo₂, hhi₂, hpos₂, heq₂⟩
    rw [heq₁, heq₂]
    by_cases hk : k₁ = k₂
    · subst hk
      have hden : 0 < cumWeight w k₁.succ - cumWeight w k₁.castSucc := sub_pos.mpr hpos₁
      have he : 0 ≤ eSorted k₁ - prevSortedSoC eSorted k₁ :=
        sub_nonneg.mpr (prevSortedSoC_le_self hmono k₁)
      unfold alphaBracketInterp
      have hdiv :
          (α₁ - cumWeight w k₁.succ) / (cumWeight w k₁.succ - cumWeight w k₁.castSucc) ≤
            (α₂ - cumWeight w k₁.succ) / (cumWeight w k₁.succ - cumWeight w k₁.castSucc) :=
        div_le_div_of_nonneg_right (sub_le_sub_right hα₁₂ _) hden.le
      linarith [mul_le_mul_of_nonneg_right hdiv he]
    · have hlt : (k₁ : ℕ) < (k₂ : ℕ) := by
        rcases lt_trichotomy (k₁ : ℕ) (k₂ : ℕ) with hlt | heq | hgt
        · exact hlt
        · exact absurd (Fin.ext heq) hk
        · exfalso
          have hsucc_le : k₂.succ ≤ k₁.castSucc := by
            simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
            omega
          have hW : cumWeight w k₂.succ ≤ cumWeight w k₁.castSucc :=
            cumWeight_mono hw_nonneg hsucc_le
          linarith
      have h1 := (alphaBracketInterp_mem_Icc hmono hlo₁ hhi₁ hpos₁).2
      have h2 := (alphaBracketInterp_mem_Icc hmono hlo₂ hhi₂ hpos₂).1
      have hmid : eSorted k₁ ≤ prevSortedSoC eSorted k₂ := by
        unfold prevSortedSoC
        have hk₂_pos : 0 < (k₂ : ℕ) := by omega
        split_ifs
        exact hmono (by simp only [Fin.le_def]; omega)
      exact h1.trans (hmid.trans h2)

end QuantileSoC

end Papers.arxiv_2602_16586

end
