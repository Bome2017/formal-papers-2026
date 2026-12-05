module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chia-Yu Hsu, Shubhanshu Shekhar,
   "Classifier-Based Nonparametric Sequential Hypothesis Testing", arXiv:2603.20135 (v1),
   https://arxiv.org/abs/2603.20135v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sequential.WaldIdentity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2603_20135.Defs

/-!
# Testing-by-Betting Wealth Processes, Stopping Rules, and Online Filtrations

Online empirical label probabilities, plug-in modal class estimators, fixed-parameter and mixture
testing-by-betting wealth processes, discretized grid and two-classifier wealth mixtures, first
$1 / \alpha$-crossing stopping times, and online/classifier prefix filtrations from Sections 2,
3.1.1, and 5.4 of Chia-Yu Hsu and Shubhanshu Shekhar, *Classifier-Based Nonparametric Sequential
Hypothesis Testing* (`arXiv:2603.20135v1`).

## Main declarations

* Label-stream and classifier-stream wealth processes:
  `Papers.arxiv_2603_20135.empiricalFreq`, `Papers.arxiv_2603_20135.empiricalLabelArgmax`,
  `Papers.arxiv_2603_20135.labelBetPayoff`, `Papers.arxiv_2603_20135.fixedLabelWealth`,
  `Papers.arxiv_2603_20135.labelWealthProcess`, `Papers.arxiv_2603_20135.empiricalLabelProb`,
  `Papers.arxiv_2603_20135.empiricalArgmax`, `Papers.arxiv_2603_20135.predictedClassAtRound`,
  `Papers.arxiv_2603_20135.classifierBetPayoff`, `Papers.arxiv_2603_20135.fixedBetWealth`,
  `Papers.arxiv_2603_20135.classifierWealthProcess`,
  `Papers.arxiv_2603_20135.gridWealthComponent`, `Papers.arxiv_2603_20135.gridWealthProcess`,
  `Papers.arxiv_2603_20135.twoClassifierMixtureWealth`.
* First-crossing stopping times, filtrations, and i.i.d. test stream measure:
  `Papers.arxiv_2603_20135.wealthStoppingTime`,
  `Papers.arxiv_2603_20135.classifierStoppingTime`,
  `Papers.arxiv_2603_20135.gridStoppingTime`,
  `Papers.arxiv_2603_20135.onlineFiltration`,
  `Papers.arxiv_2603_20135.classifierFiltration`,
  `Papers.arxiv_2603_20135.onlineMeasure`.

## Source correspondence

* Section 3.1.1 (`\label{subsubsec:proposed-stopping-rule}`, Remark 3.1) and Section 5.4:
  `empiricalLabelProb`, `empiricalArgmax`, `predictedClassAtRound`, `classifierBetPayoff`,
  `fixedBetWealth`, `classifierWealthProcess`, `gridWealthComponent`, `gridWealthProcess`,
  `twoClassifierMixtureWealth`, `wealthStoppingTime`, `classifierStoppingTime`,
  `gridStoppingTime`.
* Section 2 and Section 3.1:
  `onlineFiltration`, `classifierFiltration`, `onlineMeasure`, and adaptation/stopping-time APIs.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_20135

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### Label-stream and classifier-stream betting wealth processes -/

section LabelStreamWealth
variable {L : ℕ}

/-- Empirical frequency $\hat{\mathbf{p}}_k[m]$ on a `0`-indexed label stream `Z`, initialized
uniformly at $1 / (L + 1)$ when $k = 0$. -/
noncomputable def empiricalFreq (Z : ℕ → Fin (L + 1)) (k : ℕ) (m : Fin (L + 1)) : ℝ :=
  if k = 0 then 1 / ((L : ℝ) + 1)
  else (k : ℝ)⁻¹ * ∑ s ∈ Finset.range k, if Z s = m then (1 : ℝ) else 0
theorem empiricalFreq_def (Z : ℕ → Fin (L + 1)) (k : ℕ) (m : Fin (L + 1)) :
    empiricalFreq Z k m = if k = 0 then 1 / ((L : ℝ) + 1)
      else (k : ℝ)⁻¹ * ∑ s ∈ Finset.range k, if Z s = m then (1 : ℝ) else 0 := rfl
@[simp, grind =] theorem empiricalFreq_zero (Z : ℕ → Fin (L + 1)) (m : Fin (L + 1)) :
    empiricalFreq Z 0 m = 1 / ((L : ℝ) + 1) := by simp [empiricalFreq_def]
theorem empiricalFreq_of_ne_zero (Z : ℕ → Fin (L + 1)) {k : ℕ} (hk : k ≠ 0) (m : Fin (L + 1)) :
    empiricalFreq Z k m = (k : ℝ)⁻¹ * ∑ s ∈ Finset.range k, if Z s = m then (1 : ℝ) else 0 := by
  simp [empiricalFreq_def, hk]

/-- Prefix congruence for `empiricalFreq`: depends only on `Z 0, …, Z (k - 1)`. -/
theorem empiricalFreq_congr {Z₁ Z₂ : ℕ → Fin (L + 1)} {k : ℕ} (h : ∀ i < k, Z₁ i = Z₂ i)
    (m : Fin (L + 1)) : empiricalFreq Z₁ k m = empiricalFreq Z₂ k m := by
  rcases eq_or_ne k 0 with rfl | hk; · simp
  rw [empiricalFreq_of_ne_zero Z₁ hk, empiricalFreq_of_ne_zero Z₂ hk]
  exact congrArg _ (Finset.sum_congr rfl fun s hs ↦ by rw [h s (Finset.mem_range.mp hs)])

/-- Tie-broken empirical modal label $\hat{j}_{k+1}$ from `empiricalFreq Z k`. -/
noncomputable def empiricalLabelArgmax (Z : ℕ → Fin (L + 1)) (k : ℕ) : Fin (L + 1) :=
  smallestArgmax (empiricalFreq Z k)
theorem empiricalLabelArgmax_def (Z : ℕ → Fin (L + 1)) (k : ℕ) :
    empiricalLabelArgmax Z k = smallestArgmax (empiricalFreq Z k) := rfl
@[simp, grind =] theorem empiricalLabelArgmax_zero (Z : ℕ → Fin (L + 1)) :
    empiricalLabelArgmax Z 0 = 0 := by
  rw [empiricalLabelArgmax_def, show empiricalFreq Z 0 = fun _ ↦ 1 / ((L : ℝ) + 1) from
    funext (empiricalFreq_zero Z), smallestArgmax_const]

/-- Prefix congruence for `empiricalLabelArgmax`: depends only on `Z 0, …, Z (k - 1)`. -/
theorem empiricalLabelArgmax_congr {Z₁ Z₂ : ℕ → Fin (L + 1)} {k : ℕ} (h : ∀ i < k, Z₁ i = Z₂ i) :
    empiricalLabelArgmax Z₁ k = empiricalLabelArgmax Z₂ k :=
  congrArg smallestArgmax (funext (empiricalFreq_congr h))

/-- Step-$s$ betting payoff $\mathbf{1}_{Z_s = 0} - \mathbf{1}_{Z_s = \hat{j}_{s+1}}$ on labels. -/
noncomputable def labelBetPayoff (Z : ℕ → Fin (L + 1)) (s : ℕ) : ℝ :=
  (if Z s = 0 then (1 : ℝ) else 0) - (if Z s = empiricalLabelArgmax Z s then (1 : ℝ) else 0)
theorem labelBetPayoff_def (Z : ℕ → Fin (L + 1)) (s : ℕ) :
    labelBetPayoff Z s = (if Z s = 0 then (1 : ℝ) else 0) -
      (if Z s = empiricalLabelArgmax Z s then (1 : ℝ) else 0) := rfl
@[simp, grind =] theorem labelBetPayoff_zero (Z : ℕ → Fin (L + 1)) : labelBetPayoff Z 0 = 0 := by
  simp [labelBetPayoff_def]

/-- Every betting payoff lies in `[-1, 1]`. -/
theorem labelBetPayoff_mem_Icc (Z : ℕ → Fin (L + 1)) (s : ℕ) :
    labelBetPayoff Z s ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [labelBetPayoff_def, Set.mem_Icc]; split_ifs <;> constructor <;> norm_num
theorem abs_labelBetPayoff_le_one (Z : ℕ → Fin (L + 1)) (s : ℕ) : |labelBetPayoff Z s| ≤ 1 :=
  abs_le.mpr (labelBetPayoff_mem_Icc Z s)
theorem labelBetPayoff_sq_le_one (Z : ℕ → Fin (L + 1)) (s : ℕ) : labelBetPayoff Z s ^ 2 ≤ 1 := by
  have h := labelBetPayoff_mem_Icc Z s; nlinarith [h.1, h.2]

/-- Prefix congruence for `labelBetPayoff`: depends only on `Z 0, …, Z s`. -/
theorem labelBetPayoff_congr {Z₁ Z₂ : ℕ → Fin (L + 1)} {s : ℕ} (h : ∀ i ≤ s, Z₁ i = Z₂ i) :
    labelBetPayoff Z₁ s = labelBetPayoff Z₂ s := by
  rw [labelBetPayoff_def, labelBetPayoff_def, h s le_rfl,
    empiricalLabelArgmax_congr fun i hi ↦ h i hi.le]

/-- Fixed-parameter betting wealth $\prod_{s=0}^{n-1} (1 + \lambda Y_s)$ on a label stream. -/
noncomputable def fixedLabelWealth (lam : ℝ) (n : ℕ) (Z : ℕ → Fin (L + 1)) : ℝ :=
  ∏ s ∈ Finset.range n, (1 + lam * labelBetPayoff Z s)
theorem fixedLabelWealth_def (lam : ℝ) (n : ℕ) (Z : ℕ → Fin (L + 1)) :
    fixedLabelWealth lam n Z = ∏ s ∈ Finset.range n, (1 + lam * labelBetPayoff Z s) := rfl
@[simp, grind =] theorem fixedLabelWealth_zero (lam : ℝ) (Z : ℕ → Fin (L + 1)) :
    fixedLabelWealth lam 0 Z = 1 := by simp [fixedLabelWealth_def]
@[simp, grind =] theorem fixedLabelWealth_succ (lam : ℝ) (n : ℕ) (Z : ℕ → Fin (L + 1)) :
    fixedLabelWealth lam (n + 1) Z = fixedLabelWealth lam n Z * (1 + lam * labelBetPayoff Z n) :=
  Finset.prod_range_succ _ n

/-- For $\lambda \in [-1, 0]$, `fixedLabelWealth lam n Z` is nonnegative. -/
theorem fixedLabelWealth_nonneg {lam : ℝ} (hlam : lam ∈ Set.Icc (-1 : ℝ) 0) (n : ℕ)
    (Z : ℕ → Fin (L + 1)) : 0 ≤ fixedLabelWealth lam n Z :=
  Finset.prod_nonneg fun s _ ↦ by
    obtain ⟨hy1, hy2⟩ := labelBetPayoff_mem_Icc Z s; nlinarith [hlam.1, hlam.2]

/-- As a polynomial in $\lambda$, `fixedLabelWealth · n Z` is continuous. -/
theorem continuous_fixedLabelWealth (n : ℕ) (Z : ℕ → Fin (L + 1)) :
    Continuous (fun lam ↦ fixedLabelWealth lam n Z) := by unfold fixedLabelWealth; fun_prop

/-- `fixedLabelWealth · n Z` is interval-integrable on any compact interval. -/
theorem intervalIntegrable_fixedLabelWealth (n : ℕ) (Z : ℕ → Fin (L + 1)) {a b : ℝ} :
    IntervalIntegrable (fun lam ↦ fixedLabelWealth lam n Z) volume a b :=
  (continuous_fixedLabelWealth n Z).intervalIntegrable a b

/-- Prefix congruence for `fixedLabelWealth`: depends only on `Z 0, …, Z (n - 1)`. -/
theorem fixedLabelWealth_congr (lam : ℝ) {n : ℕ} {Z₁ Z₂ : ℕ → Fin (L + 1)}
    (h : ∀ i < n, Z₁ i = Z₂ i) : fixedLabelWealth lam n Z₁ = fixedLabelWealth lam n Z₂ :=
  Finset.prod_congr rfl fun s hs ↦ by
    rw [labelBetPayoff_congr fun i hi ↦ h i (hi.trans_lt (Finset.mem_range.mp hs))]

/-- Mixture betting wealth $W_n = \int_{-1}^0 \prod_{s=0}^{n-1} (1 + \lambda Y_s)\, d\lambda$. -/
noncomputable def labelWealthProcess (n : ℕ) (Z : ℕ → Fin (L + 1)) : ℝ :=
  ∫ lam in (-1 : ℝ)..0, fixedLabelWealth lam n Z
theorem labelWealthProcess_def (n : ℕ) (Z : ℕ → Fin (L + 1)) :
    labelWealthProcess n Z = ∫ lam in (-1 : ℝ)..0, fixedLabelWealth lam n Z := rfl
@[simp, grind =] theorem labelWealthProcess_zero (Z : ℕ → Fin (L + 1)) :
    labelWealthProcess 0 Z = 1 := by simp [labelWealthProcess_def]
theorem labelWealthProcess_nonneg (n : ℕ) (Z : ℕ → Fin (L + 1)) : 0 ≤ labelWealthProcess n Z :=
  intervalIntegral.integral_nonneg (by norm_num) fun _ hlam ↦ fixedLabelWealth_nonneg hlam n Z

/-- Prefix congruence for `labelWealthProcess`: depends only on `Z 0, …, Z (n - 1)`. -/
theorem labelWealthProcess_congr {n : ℕ} {Z₁ Z₂ : ℕ → Fin (L + 1)} (h : ∀ i < n, Z₁ i = Z₂ i) :
    labelWealthProcess n Z₁ = labelWealthProcess n Z₂ := by
  simp_rw [labelWealthProcess_def, fixedLabelWealth_congr _ h]
end LabelStreamWealth

section ClassifierStreamWealth
variable {𝒳 : Type*} {L : ℕ} (g : 𝒳 → Fin (L + 1))

/-- Empirical label probability $\hat{\mathbf{p}}_k[m]$ induced by classifier $g$ on stream $X$. -/
noncomputable def empiricalLabelProb (X : ℕ → 𝒳) (k : ℕ) (m : Fin (L + 1)) : ℝ :=
  empiricalFreq (fun s ↦ g (X s)) k m
theorem empiricalLabelProb_def (X : ℕ → 𝒳) (k : ℕ) (m : Fin (L + 1)) :
    empiricalLabelProb g X k m = empiricalFreq (fun s ↦ g (X s)) k m := rfl
@[simp, grind =] theorem empiricalLabelProb_zero (X : ℕ → 𝒳) (m : Fin (L + 1)) :
    empiricalLabelProb g X 0 m = 1 / ((L : ℝ) + 1) := empiricalFreq_zero _ m
theorem empiricalLabelProb_of_ne_zero (X : ℕ → 𝒳) {k : ℕ} (hk : k ≠ 0) (m : Fin (L + 1)) :
    empiricalLabelProb g X k m =
      (k : ℝ)⁻¹ * ∑ s ∈ Finset.range k, if g (X s) = m then (1 : ℝ) else 0 :=
  empiricalFreq_of_ne_zero _ hk m

/-- Tie-broken empirical modal label $\hat{j}_{k+1}$ from `k` samples `X 0, …, X (k - 1)`. -/
noncomputable def empiricalArgmax (X : ℕ → 𝒳) (k : ℕ) : Fin (L + 1) :=
  empiricalLabelArgmax (fun s ↦ g (X s)) k
theorem empiricalArgmax_def (X : ℕ → 𝒳) (k : ℕ) :
    empiricalArgmax g X k = empiricalLabelArgmax (fun s ↦ g (X s)) k := rfl
@[simp, grind =] theorem empiricalArgmax_zero (X : ℕ → 𝒳) : empiricalArgmax g X 0 = 0 :=
  empiricalLabelArgmax_zero _

/-- Paper's `1`-indexed plug-in class estimate $\hat{j}_t = \arg\max_m \hat{\mathbf{p}}_{t-1}[m]$
at round $t \ge 1$ (`0` at $t = 0, 1$). -/
noncomputable def predictedClassAtRound (X : ℕ → 𝒳) (t : ℕ) : Fin (L + 1) :=
  empiricalArgmax g X (t - 1)
theorem predictedClassAtRound_def (X : ℕ → 𝒳) (t : ℕ) :
    predictedClassAtRound g X t = empiricalArgmax g X (t - 1) := rfl
@[simp, grind =] theorem predictedClassAtRound_succ (X : ℕ → 𝒳) (k : ℕ) :
    predictedClassAtRound g X (k + 1) = empiricalArgmax g X k := rfl
@[grind =] theorem predictedClassAtRound_one (X : ℕ → 𝒳) :
    predictedClassAtRound g X 1 = 0 := empiricalArgmax_zero g X

/-- Step-$s$ classifier payoff $\mathbf{1}_{g(X_s) = 0} - \mathbf{1}_{g(X_s) = \hat{j}_{s+1}}$. -/
noncomputable def classifierBetPayoff (X : ℕ → 𝒳) (s : ℕ) : ℝ :=
  labelBetPayoff (fun r ↦ g (X r)) s
theorem classifierBetPayoff_def (X : ℕ → 𝒳) (s : ℕ) :
    classifierBetPayoff g X s = labelBetPayoff (fun r ↦ g (X r)) s := rfl
@[simp, grind =] theorem classifierBetPayoff_zero (X : ℕ → 𝒳) : classifierBetPayoff g X 0 = 0 :=
  labelBetPayoff_zero _
theorem classifierBetPayoff_mem_Icc (X : ℕ → 𝒳) (s : ℕ) :
    classifierBetPayoff g X s ∈ Set.Icc (-1 : ℝ) 1 := labelBetPayoff_mem_Icc _ s
theorem abs_classifierBetPayoff_le_one (X : ℕ → 𝒳) (s : ℕ) : |classifierBetPayoff g X s| ≤ 1 :=
  abs_labelBetPayoff_le_one _ s
theorem classifierBetPayoff_sq_le_one (X : ℕ → 𝒳) (s : ℕ) : classifierBetPayoff g X s ^ 2 ≤ 1 :=
  labelBetPayoff_sq_le_one _ s

/-- Fixed-$\lambda$ classifier betting wealth $\prod_{s=0}^{n-1} (1 + \lambda Y_s)$. -/
noncomputable def fixedBetWealth (lam : ℝ) (n : ℕ) (X : ℕ → 𝒳) : ℝ :=
  fixedLabelWealth lam n (fun s ↦ g (X s))
theorem fixedBetWealth_def (lam : ℝ) (n : ℕ) (X : ℕ → 𝒳) :
    fixedBetWealth g lam n X = fixedLabelWealth lam n (fun s ↦ g (X s)) := rfl
@[simp, grind =] theorem fixedBetWealth_zero (lam : ℝ) (X : ℕ → 𝒳) : fixedBetWealth g lam 0 X = 1 :=
  fixedLabelWealth_zero lam _
@[simp, grind =] theorem fixedBetWealth_succ (lam : ℝ) (n : ℕ) (X : ℕ → 𝒳) :
    fixedBetWealth g lam (n + 1) X =
      fixedBetWealth g lam n X * (1 + lam * classifierBetPayoff g X n) :=
  fixedLabelWealth_succ lam n _
theorem fixedBetWealth_nonneg {lam : ℝ} (hlam : lam ∈ Set.Icc (-1 : ℝ) 0) (n : ℕ) (X : ℕ → 𝒳) :
    0 ≤ fixedBetWealth g lam n X := fixedLabelWealth_nonneg hlam n _
theorem continuous_fixedBetWealth (n : ℕ) (X : ℕ → 𝒳) :
    Continuous (fun lam ↦ fixedBetWealth g lam n X) := continuous_fixedLabelWealth n _
theorem intervalIntegrable_fixedBetWealth (n : ℕ) (X : ℕ → 𝒳) {a b : ℝ} :
    IntervalIntegrable (fun lam ↦ fixedBetWealth g lam n X) volume a b :=
  intervalIntegrable_fixedLabelWealth n _

/-- Proposed classifier-based mixture wealth process $W_n$ integrated over $\lambda \in [-1, 0]$. -/
noncomputable def classifierWealthProcess (n : ℕ) (X : ℕ → 𝒳) : ℝ :=
  labelWealthProcess n (fun s ↦ g (X s))
theorem classifierWealthProcess_def (n : ℕ) (X : ℕ → 𝒳) :
    classifierWealthProcess g n X = labelWealthProcess n (fun s ↦ g (X s)) := rfl
theorem classifierWealthProcess_eq_integral (n : ℕ) (X : ℕ → 𝒳) :
    classifierWealthProcess g n X = ∫ lam in (-1 : ℝ)..0, fixedBetWealth g lam n X := rfl
@[simp, grind =] theorem classifierWealthProcess_zero (X : ℕ → 𝒳) :
    classifierWealthProcess g 0 X = 1 := labelWealthProcess_zero _
theorem classifierWealthProcess_nonneg (n : ℕ) (X : ℕ → 𝒳) : 0 ≤ classifierWealthProcess g n X :=
  labelWealthProcess_nonneg n _

/-- Component wealth $M_{n, i}$ at grid point `grid i` in the discretized implementation. -/
noncomputable def gridWealthComponent {K : ℕ} (grid : Fin K → ℝ) (i : Fin K) (n : ℕ)
    (X : ℕ → 𝒳) : ℝ := fixedBetWealth g (grid i) n X
theorem gridWealthComponent_def {K : ℕ} (grid : Fin K → ℝ) (i : Fin K) (n : ℕ) (X : ℕ → 𝒳) :
    gridWealthComponent g grid i n X = fixedBetWealth g (grid i) n X := rfl
@[simp, grind =] theorem gridWealthComponent_zero {K : ℕ} (grid : Fin K → ℝ) (i : Fin K)
    (X : ℕ → 𝒳) : gridWealthComponent g grid i 0 X = 1 := fixedBetWealth_zero g (grid i) X
@[simp, grind =] theorem gridWealthComponent_succ {K : ℕ} (grid : Fin K → ℝ) (i : Fin K) (n : ℕ)
    (X : ℕ → 𝒳) : gridWealthComponent g grid i (n + 1) X =
      gridWealthComponent g grid i n X * (1 + grid i * classifierBetPayoff g X n) :=
  fixedBetWealth_succ g (grid i) n X

/-- Discretized average wealth $\bar{W}_n = \frac{1}{K} \sum_{i=1}^K M_{n, i}$ on `K` points. -/
noncomputable def gridWealthProcess {K : ℕ} (grid : Fin K → ℝ) (n : ℕ) (X : ℕ → 𝒳) : ℝ :=
  (K : ℝ)⁻¹ * ∑ i : Fin K, gridWealthComponent g grid i n X
theorem gridWealthProcess_def {K : ℕ} (grid : Fin K → ℝ) (n : ℕ) (X : ℕ → 𝒳) :
    gridWealthProcess g grid n X = (K : ℝ)⁻¹ * ∑ i : Fin K, gridWealthComponent g grid i n X := rfl
theorem gridWealthProcess_zero {K : ℕ} (hK : 0 < K) (grid : Fin K → ℝ) (X : ℕ → 𝒳) :
    gridWealthProcess g grid 0 X = 1 := by
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'; simp [gridWealthProcess_def, hK']
theorem gridWealthProcess_nonneg {K : ℕ} {grid : Fin K → ℝ}
    (hgrid : ∀ i, grid i ∈ Set.Icc (-1 : ℝ) 0) (n : ℕ) (X : ℕ → 𝒳) :
    0 ≤ gridWealthProcess g grid n X :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K))
    (Finset.sum_nonneg fun i _ ↦ fixedBetWealth_nonneg g (hgrid i) n X)
end ClassifierStreamWealth

/-- Weighted two-classifier mixture wealth $w_{n,1} W_{n,1} + w_{n,2} W_{n,2}$. -/
noncomputable def twoClassifierMixtureWealth {𝒳 : Type*} {L : ℕ} (g₁ g₂ : 𝒳 → Fin (L + 1))
    (w₁ w₂ : ℕ → (ℕ → 𝒳) → ℝ) (n : ℕ) (X : ℕ → 𝒳) : ℝ :=
  w₁ n X * classifierWealthProcess g₁ n X + w₂ n X * classifierWealthProcess g₂ n X
theorem twoClassifierMixtureWealth_def {𝒳 : Type*} {L : ℕ} (g₁ g₂ : 𝒳 → Fin (L + 1))
    (w₁ w₂ : ℕ → (ℕ → 𝒳) → ℝ) (n : ℕ) (X : ℕ → 𝒳) : twoClassifierMixtureWealth g₁ g₂ w₁ w₂ n X =
      w₁ n X * classifierWealthProcess g₁ n X + w₂ n X * classifierWealthProcess g₂ n X := rfl
@[simp, grind =] theorem twoClassifierMixtureWealth_zero {𝒳 : Type*} {L : ℕ}
    (g₁ g₂ : 𝒳 → Fin (L + 1)) (w₁ w₂ : ℕ → (ℕ → 𝒳) → ℝ) (X : ℕ → 𝒳) :
    twoClassifierMixtureWealth g₁ g₂ w₁ w₂ 0 X = w₁ 0 X + w₂ 0 X := by
  simp [twoClassifierMixtureWealth_def]
theorem twoClassifierMixtureWealth_nonneg {𝒳 : Type*} {L : ℕ} (g₁ g₂ : 𝒳 → Fin (L + 1))
    {w₁ w₂ : ℕ → (ℕ → 𝒳) → ℝ} {n : ℕ} {X : ℕ → 𝒳} (hw₁ : 0 ≤ w₁ n X) (hw₂ : 0 ≤ w₂ n X) :
    0 ≤ twoClassifierMixtureWealth g₁ g₂ w₁ w₂ n X :=
  add_nonneg (mul_nonneg hw₁ (classifierWealthProcess_nonneg g₁ n X))
    (mul_nonneg hw₂ (classifierWealthProcess_nonneg g₂ n X))

section StoppingTimes
/-- First $1 / \alpha$-crossing stopping time $\tau = \inf \{n \ge 1 : W_n \ge 1 / \alpha\}$
valued in `WithTop ℕ`. -/
noncomputable def wealthStoppingTime {Ω : Type*} (W : ℕ → Ω → ℝ) (α : ℝ) (ω : Ω) : WithTop ℕ :=
  sInf (((↑) : ℕ → WithTop ℕ) '' {n : ℕ | 1 ≤ n ∧ 1 / α ≤ W n ω})
theorem wealthStoppingTime_def {Ω : Type*} (W : ℕ → Ω → ℝ) (α : ℝ) (ω : Ω) :
    wealthStoppingTime W α ω =
      sInf (((↑) : ℕ → WithTop ℕ) '' {n : ℕ | 1 ≤ n ∧ 1 / α ≤ W n ω}) := rfl

/-- Stopping time $\tau$ of `classifierWealthProcess g`. -/
noncomputable def classifierStoppingTime {𝒳 : Type*} {L : ℕ} (g : 𝒳 → Fin (L + 1)) (α : ℝ)
    (X : ℕ → 𝒳) : WithTop ℕ := wealthStoppingTime (classifierWealthProcess g) α X
theorem classifierStoppingTime_def {𝒳 : Type*} {L : ℕ} (g : 𝒳 → Fin (L + 1)) (α : ℝ)
    (X : ℕ → 𝒳) :
    classifierStoppingTime g α X = wealthStoppingTime (classifierWealthProcess g) α X := rfl

/-- Stopping time $\bar{\tau}$ of `gridWealthProcess g grid`. -/
noncomputable def gridStoppingTime {𝒳 : Type*} {L : ℕ} (g : 𝒳 → Fin (L + 1)) {K : ℕ}
    (grid : Fin K → ℝ) (α : ℝ) (X : ℕ → 𝒳) : WithTop ℕ :=
  wealthStoppingTime (gridWealthProcess g grid) α X
theorem gridStoppingTime_def {𝒳 : Type*} {L : ℕ} (g : 𝒳 → Fin (L + 1)) {K : ℕ}
    (grid : Fin K → ℝ) (α : ℝ) (X : ℕ → 𝒳) :
    gridStoppingTime g grid α X = wealthStoppingTime (gridWealthProcess g grid) α X := rfl

/-- `wealthStoppingTime W α` coincides with `hittingAfter W (Set.Ici (1 / α)) 1`. -/
theorem wealthStoppingTime_eq_hittingAfter {Ω : Type*} (W : ℕ → Ω → ℝ) (α : ℝ) :
    wealthStoppingTime W α = hittingAfter W (Set.Ici (1 / α)) 1 := by
  ext ω; simp only [wealthStoppingTime_def, hittingAfter_def]; split_ifs with hex
  · obtain ⟨j, hj1, hj2⟩ := hex
    have hne : {n : ℕ | 1 ≤ n ∧ 1 / α ≤ W n ω}.Nonempty := ⟨j, ⟨hj1, hj2⟩⟩
    exact (WithTop.coe_sInf' hne (OrderBot.bddBelow _)).symm
  · have hemp : {n : ℕ | 1 ≤ n ∧ 1 / α ≤ W n ω} = ∅ := by
      ext i; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun ⟨hi1, hi2⟩ ↦ hex ⟨i, hi1, hi2⟩
    rw [hemp, Set.image_empty, sInf_empty]

/-- For any strongly adapted process `W`, `wealthStoppingTime W α` is a stopping time. -/
theorem isStoppingTime_wealthStoppingTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {W : ℕ → Ω → ℝ} (hW : StronglyAdapted ℱ W) (α : ℝ) :
    IsStoppingTime ℱ (wealthStoppingTime W α) := by
  rw [wealthStoppingTime_eq_hittingAfter]
  exact hW.adapted.isStoppingTime_hittingAfter measurableSet_Ici

/-- `wealthStoppingTime W α` is always at least `1`. -/
theorem one_le_wealthStoppingTime {Ω : Type*} (W : ℕ → Ω → ℝ) (α : ℝ) (ω : Ω) :
    (1 : WithTop ℕ) ≤ wealthStoppingTime W α ω := by
  refine le_sInf ?_; rintro _ ⟨n, ⟨hn, _⟩, rfl⟩; exact_mod_cast hn

/-- `wealthStoppingTime W α ω < ⊤` iff `W` crosses `1 / α` at some positive time `n ≥ 1`. -/
theorem wealthStoppingTime_lt_top_iff {Ω : Type*} (W : ℕ → Ω → ℝ) (α : ℝ) (ω : Ω) :
    wealthStoppingTime W α ω < ⊤ ↔ ∃ n ≥ 1, 1 / α ≤ W n ω := by
  rw [wealthStoppingTime_def, sInf_lt_iff]
  exact ⟨fun ⟨_, ⟨n, ⟨hn1, hn2⟩, rfl⟩, _⟩ ↦ ⟨n, hn1, hn2⟩,
    fun ⟨n, hn1, hn2⟩ ↦ ⟨n, ⟨n, ⟨hn1, hn2⟩, rfl⟩, WithTop.coe_lt_top n⟩⟩
theorem wealthStoppingTime_ne_top_iff {Ω : Type*} (W : ℕ → Ω → ℝ) (α : ℝ) (ω : Ω) :
    wealthStoppingTime W α ω ≠ ⊤ ↔ ∃ n ≥ 1, 1 / α ≤ W n ω := by
  rw [← lt_top_iff_ne_top, wealthStoppingTime_lt_top_iff]

/-- `(n : WithTop ℕ) ≤ wealthStoppingTime W α ω` iff `W k ω < 1 / α` for all `1 ≤ k < n`. -/
theorem le_wealthStoppingTime_iff {Ω : Type*} (W : ℕ → Ω → ℝ) (α : ℝ) (ω : Ω) (n : ℕ) :
    (n : WithTop ℕ) ≤ wealthStoppingTime W α ω ↔ ∀ k, 1 ≤ k → k < n → W k ω < 1 / α := by
  rw [wealthStoppingTime_def, le_sInf_iff]
  constructor
  · intro h k hk1 hkn
    by_contra hge
    exact not_le_of_gt hkn (WithTop.coe_le_coe.mp (h k ⟨k, ⟨hk1, not_lt.mp hge⟩, rfl⟩))
  · rintro h _ ⟨k, ⟨hk1, hk2⟩, rfl⟩
    refine WithTop.coe_le_coe.mpr ?_
    by_contra hlt; exact not_lt_of_ge hk2 (h k hk1 (not_le.mp hlt))

/-- `(n : WithTop ℕ) < wealthStoppingTime W α ω` iff `W k ω < 1 / α` for all `1 ≤ k ≤ n`. -/
theorem lt_wealthStoppingTime_iff {Ω : Type*} (W : ℕ → Ω → ℝ) (α : ℝ) (ω : Ω) (n : ℕ) :
    (n : WithTop ℕ) < wealthStoppingTime W α ω ↔ ∀ k, 1 ≤ k → k ≤ n → W k ω < 1 / α := by
  constructor
  · intro hlt k hk1 hkn
    by_contra hge
    have hle : wealthStoppingTime W α ω ≤ (k : WithTop ℕ) :=
      sInf_le ⟨k, ⟨hk1, not_lt.mp hge⟩, rfl⟩
    exact not_le_of_gt hlt (hle.trans (WithTop.coe_le_coe.mpr hkn))
  · intro h
    have hle : ((n + 1 : ℕ) : WithTop ℕ) ≤ wealthStoppingTime W α ω :=
      (le_wealthStoppingTime_iff W α ω (n + 1)).mpr fun k hk1 hkn ↦ h k hk1 (Nat.lt_succ_iff.mp hkn)
    exact (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n)).trans_le hle

/-- Whenever `wealthStoppingTime W α ω = n`, `1 ≤ n` and `1 / α ≤ W n ω`. -/
theorem wealth_ge_of_wealthStoppingTime_eq_coe {Ω : Type*} {W : ℕ → Ω → ℝ} {α : ℝ} {ω : Ω}
    {n : ℕ} (h : wealthStoppingTime W α ω = n) : 1 ≤ n ∧ 1 / α ≤ W n ω := by
  have hn1 : 1 ≤ n :=
    WithTop.coe_le_coe.mp ((one_le_wealthStoppingTime W α ω).trans_eq h)
  refine ⟨hn1, ?_⟩
  by_contra hlt
  have hprev := (le_wealthStoppingTime_iff W α ω n).mp h.ge
  have hlt_tau : (n : WithTop ℕ) < wealthStoppingTime W α ω :=
    (lt_wealthStoppingTime_iff W α ω n).mpr fun k hk1 hkn ↦
      if hk : k = n then hk ▸ not_le.mp hlt else hprev k hk1 (lt_of_le_of_ne hkn hk)
  exact lt_irrefl _ (hlt_tau.trans_eq h)

/-- Larger level $\alpha$ lowers the threshold $1 / \alpha$ and never delays stopping. -/
theorem wealthStoppingTime_antitone_alpha {Ω : Type*} (W : ℕ → Ω → ℝ) {α₁ α₂ : ℝ}
    (hα₁ : 0 < α₁) (hle : α₁ ≤ α₂) (ω : Ω) :
    wealthStoppingTime W α₂ ω ≤ wealthStoppingTime W α₁ ω :=
  sInf_le_sInf (Set.image_mono fun _ ⟨hn1, hn2⟩ ↦
    ⟨hn1, (one_div_le_one_div_of_le hα₁ hle).trans hn2⟩)
end StoppingTimes

/-! ### Online filtrations, classifier adaptation, and i.i.d. online stream measure -/

/-- Natural prefix filtration on `ℕ → 𝒳` generated at time `n` by `(X 0, …, X (n - 1))`. -/
def onlineFiltration (𝒳 : Type*) [MeasurableSpace 𝒳] :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → 𝒳)) :=
  prefixFiltration (fun k (ω : ℕ → 𝒳) ↦ ω k) (fun k ↦ measurable_pi_apply k)
theorem onlineFiltration_def (𝒳 : Type*) [MeasurableSpace 𝒳] : onlineFiltration 𝒳 =
    prefixFiltration (fun k (ω : ℕ → 𝒳) ↦ ω k) (fun k ↦ measurable_pi_apply k) := rfl
@[simp, grind =] theorem onlineFiltration_zero (𝒳 : Type*) [MeasurableSpace 𝒳] :
    onlineFiltration 𝒳 0 = ⊥ := prefixFiltration_zero _ _

section OnlineMeasurability
variable {𝒳 : Type*} [MeasurableSpace 𝒳] {L : ℕ}

/-- Label-only filtration on `ℕ → 𝒳` generated at time `n` by `(g (X 0), …, g (X (n - 1)))`. -/
def classifierFiltration (g : 𝒳 → Fin (L + 1)) (hg : Measurable g) :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → 𝒳)) :=
  prefixFiltration (fun k (ω : ℕ → 𝒳) ↦ g (ω k)) (fun k ↦ hg.comp (measurable_pi_apply k))
theorem classifierFiltration_def (g : 𝒳 → Fin (L + 1)) (hg : Measurable g) :
    classifierFiltration g hg = prefixFiltration (fun k (ω : ℕ → 𝒳) ↦ g (ω k))
      (fun k ↦ hg.comp (measurable_pi_apply k)) := rfl
@[simp, grind =] theorem classifierFiltration_zero (g : 𝒳 → Fin (L + 1)) (hg : Measurable g) :
    classifierFiltration g hg 0 = ⊥ := prefixFiltration_zero _ _

/-- `classifierFiltration g hg` is coarser than `onlineFiltration 𝒳`. -/
theorem classifierFiltration_le_onlineFiltration (g : 𝒳 → Fin (L + 1)) (hg : Measurable g) :
    classifierFiltration g hg ≤ onlineFiltration 𝒳 :=
  prefixFiltration_comp_le (fun k (ω : ℕ → 𝒳) ↦ ω k) (fun k ↦ measurable_pi_apply k)
    (fun _ ↦ g) (fun _ ↦ hg)

/-- Any functional of the label stream depending only on coordinates `< n` is strongly measurable
with respect to `classifierFiltration g hg n`. -/
theorem stronglyMeasurable_classifierFiltration_of_prefix {g : 𝒳 → Fin (L + 1)}
    (hg : Measurable g) {n : ℕ} {F : (ℕ → Fin (L + 1)) → ℝ}
    (hcongr : ∀ Z₁ Z₂ : ℕ → Fin (L + 1), (∀ i < n, Z₁ i = Z₂ i) → F Z₁ = F Z₂) :
    StronglyMeasurable[classifierFiltration g hg n] (fun ω : ℕ → 𝒳 ↦ F (fun s ↦ g (ω s))) := by
  let extFin : (Fin n → Fin (L + 1)) → (ℕ → Fin (L + 1)) :=
    fun v k ↦ if hk : k < n then v ⟨k, hk⟩ else 0
  let proj : (ℕ → 𝒳) → (Fin n → Fin (L + 1)) := fun ω i ↦ g (ω i)
  have heq : (fun ω : ℕ → 𝒳 ↦ F (fun s ↦ g (ω s))) = (fun v ↦ F (extFin v)) ∘ proj := by
    ext ω; exact hcongr _ _ fun i hi ↦ by simp only [extFin, proj, hi, ↓reduceDIte]
  have hproj : Measurable[classifierFiltration g hg n] proj :=
    (@measurable_pi_iff (ℕ → 𝒳) (Fin n) _ (classifierFiltration g hg n) _ proj).mpr fun i ↦
      measurable_prefixFiltration_of_lt (fun k (ω : ℕ → 𝒳) ↦ g (ω k))
        (fun k ↦ hg.comp (measurable_pi_apply k)) i.isLt
  have hF : StronglyMeasurable (fun v : Fin n → Fin (L + 1) ↦ F (extFin v)) :=
    (Measurable.of_discrete (f := fun v : Fin n → Fin (L + 1) ↦ F (extFin v))).stronglyMeasurable
  rw [heq]; exact hF.comp_measurable hproj

/-- `classifierWealthProcess g` is strongly adapted to `classifierFiltration g hg`. -/
theorem stronglyAdapted_classifierWealthProcess_classifierFiltration {g : 𝒳 → Fin (L + 1)}
    (hg : Measurable g) :
    StronglyAdapted (classifierFiltration g hg) (classifierWealthProcess g) :=
  fun _ ↦ stronglyMeasurable_classifierFiltration_of_prefix hg fun _ _ ↦ labelWealthProcess_congr

/-- `classifierWealthProcess g` is strongly adapted to `onlineFiltration 𝒳`. -/
theorem stronglyAdapted_classifierWealthProcess {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) :
    StronglyAdapted (onlineFiltration 𝒳) (classifierWealthProcess g) := fun n ↦
  (stronglyAdapted_classifierWealthProcess_classifierFiltration hg n).mono
    (classifierFiltration_le_onlineFiltration g hg n)

/-- `fixedBetWealth g lam` is strongly adapted to `classifierFiltration g hg`. -/
theorem stronglyAdapted_fixedBetWealth_classifierFiltration {g : 𝒳 → Fin (L + 1)}
    (hg : Measurable g) (lam : ℝ) :
    StronglyAdapted (classifierFiltration g hg) (fixedBetWealth g lam) :=
  fun _ ↦ stronglyMeasurable_classifierFiltration_of_prefix hg fun _ _ ↦ fixedLabelWealth_congr lam

/-- `fixedBetWealth g lam` is strongly adapted to `onlineFiltration 𝒳`. -/
theorem stronglyAdapted_fixedBetWealth {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) (lam : ℝ) :
    StronglyAdapted (onlineFiltration 𝒳) (fixedBetWealth g lam) := fun n ↦
  (stronglyAdapted_fixedBetWealth_classifierFiltration hg lam n).mono
    (classifierFiltration_le_onlineFiltration g hg n)

/-- `gridWealthProcess g grid` is strongly adapted to `classifierFiltration g hg`. -/
theorem stronglyAdapted_gridWealthProcess_classifierFiltration {g : 𝒳 → Fin (L + 1)}
    (hg : Measurable g) {K : ℕ} (grid : Fin K → ℝ) :
    StronglyAdapted (classifierFiltration g hg) (gridWealthProcess g grid) := fun n ↦
  StronglyMeasurable.const_mul (Finset.stronglyMeasurable_fun_sum (Finset.univ : Finset (Fin K))
    fun i _ ↦ stronglyAdapted_fixedBetWealth_classifierFiltration hg (grid i) n) _

/-- `gridWealthProcess g grid` is strongly adapted to `onlineFiltration 𝒳`. -/
theorem stronglyAdapted_gridWealthProcess {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) {K : ℕ}
    (grid : Fin K → ℝ) : StronglyAdapted (onlineFiltration 𝒳) (gridWealthProcess g grid) :=
  fun n ↦ (stronglyAdapted_gridWealthProcess_classifierFiltration hg grid n).mono
    (classifierFiltration_le_onlineFiltration g hg n)

/-- `classifierStoppingTime g α` is a stopping time for `classifierFiltration g hg`. -/
theorem isStoppingTime_classifierStoppingTime_classifierFiltration {g : 𝒳 → Fin (L + 1)}
    (hg : Measurable g) (α : ℝ) :
    IsStoppingTime (classifierFiltration g hg) (classifierStoppingTime g α) :=
  isStoppingTime_wealthStoppingTime
    (stronglyAdapted_classifierWealthProcess_classifierFiltration hg) α

/-- `classifierStoppingTime g α` is a stopping time for `onlineFiltration 𝒳`. -/
theorem isStoppingTime_classifierStoppingTime {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) (α : ℝ) :
    IsStoppingTime (onlineFiltration 𝒳) (classifierStoppingTime g α) :=
  isStoppingTime_wealthStoppingTime (stronglyAdapted_classifierWealthProcess hg) α

/-- `gridStoppingTime g grid α` is a stopping time for `classifierFiltration g hg`. -/
theorem isStoppingTime_gridStoppingTime_classifierFiltration {g : 𝒳 → Fin (L + 1)}
    (hg : Measurable g) {K : ℕ} (grid : Fin K → ℝ) (α : ℝ) :
    IsStoppingTime (classifierFiltration g hg) (gridStoppingTime g grid α) :=
  isStoppingTime_wealthStoppingTime
    (stronglyAdapted_gridWealthProcess_classifierFiltration hg grid) α

/-- `gridStoppingTime g grid α` is a stopping time for `onlineFiltration 𝒳`. -/
theorem isStoppingTime_gridStoppingTime {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) {K : ℕ}
    (grid : Fin K → ℝ) (α : ℝ) : IsStoppingTime (onlineFiltration 𝒳) (gridStoppingTime g grid α) :=
  isStoppingTime_wealthStoppingTime (stronglyAdapted_gridWealthProcess hg grid) α

/-- Infinite i.i.d. online test stream measure $P_\theta^{\otimes \mathbb{N}}$ on `ℕ → 𝒳`. -/
noncomputable def onlineMeasure (P : Fin (L + 1) → Measure 𝒳) (θ : Fin (L + 1)) :
    Measure (ℕ → 𝒳) := Measure.infinitePi fun _ : ℕ ↦ P θ
theorem onlineMeasure_def (P : Fin (L + 1) → Measure 𝒳) (θ : Fin (L + 1)) :
    onlineMeasure P θ = Measure.infinitePi fun _ : ℕ ↦ P θ := rfl
/-- `onlineMeasure P θ` is a probability measure whenever `P θ` is. -/
instance instIsProbabilityMeasureOnlineMeasure (P : Fin (L + 1) → Measure 𝒳) (θ : Fin (L + 1))
    [IsProbabilityMeasure (P θ)] : IsProbabilityMeasure (onlineMeasure P θ) := by
  rw [onlineMeasure_def]; infer_instance
end OnlineMeasurability

end Papers.arxiv_2603_20135
