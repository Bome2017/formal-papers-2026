module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Young, "Hierarchical Solomonoff
   Induction: An Unbounded Machine Learning Model", arXiv:2608.01005 (v1),
   https://arxiv.org/abs/2608.01005v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2608_01005.Hierarchical
public import Papers.arxiv_2608_01005.MonotoneTM
public import Papers.arxiv_2608_01005.Semimeasure
public import Papers.arxiv_2608_01005.Universality

/-!
# Expected Excess Log-Loss Convergence for Hierarchical Solomonoff Induction

This module formalizes Equation 9 in Section 3.3 of Nathan Young,
*"Hierarchical Solomonoff Induction: An Unbounded Machine Learning Model"* (`arXiv:2608.01005v1`),
together with the normalized dataset-conditioned hyperprior connecting Equations 4–6 and Equation 9:

- **Normalized dataset-conditioned hyperprior**: `normCondHyperpriorDataset` ($\Eta_{\mathrm{norm}}
  (U_j \mid X)$) and `normHsiCondPriorDataset` ($P_{\Eta(\cdot \mid X)}(x)$), proving exact
  equality with `hsiPredictiveProb` (`normHsiCondPriorDataset_eq_hsiPredictiveProb`) and
  sub-probability over any prefix-free set (`tsum_hsiPredictiveProb_le_one_of_isPrefixFree`).
- **General countable prefix-free convergence (Equation 9)**: for any prefix-free set
  `S : Set (List Bool)` (finite or countably infinite) on which a generator $U_{j_0}$ in the
  hyperprior domain defines a complete distribution $\sum_{x \in S} P_{U_{j_0}}(x) = 1$,
  - `expectedNextExcessLogLossOn` and its nonnegativity (`expectedNextExcessLogLossOn_nonneg`) via
    Gibbs' inequality,
  - `datasetExpectedNextExcessLogLossOn` (expected excess log-loss on a newly sampled sequence
    $x_\nu \sim P_{U_{j_0}}$ given an i.i.d. dataset $X$ of size $n$ drawn from $P_{U_{j_0}}$),
  - telescoping cumulative KL bound `sum_datasetExpectedNextExcessLogLossOn_le`
    ($\sum_{k=0}^{N-1} E_k \le -\log_2 \Eta(U_{j_0})$),
  - summability `summable_datasetExpectedNextExcessLogLossOn` and vanishing limit
    `tendsto_datasetExpectedNextExcessLogLossOn_zero`,
  - countably infinite non-vacuity witness
    `exists_identityTM_tendsto_datasetExpectedNextExcessLogLossOn_zero` on `enumMonotoneTM`,
    `geomWeight`, and `Set.range unaryPrefixCode`.
- **Finite prefix-free specialization**: `expectedNextExcessLogLoss`, `wordsOver`,
  `datasetExpectedNextExcessLogLoss`, `sum_datasetExpectedNextExcessLogLoss_le`,
  `tendsto_datasetExpectedNextExcessLogLoss_zero`, and the finite witness
  `exists_identityTM_tendsto_datasetExpectedNextExcessLogLoss_zero` on `bitSingletonFinset`,
  derived directly from the general countable theorem without requiring strict positivity on `S`.

## Main declarations

- `Papers.arxiv_2608_01005.normCondHyperpriorDataset`,
  `Papers.arxiv_2608_01005.normHsiCondPriorDataset`,
  `Papers.arxiv_2608_01005.normHsiCondPriorDataset_eq_hsiPredictiveProb`,
  `Papers.arxiv_2608_01005.tsum_hsiPredictiveProb_le_one_of_isPrefixFree`.
- `Papers.arxiv_2608_01005.expectedNextExcessLogLossOn`,
  `Papers.arxiv_2608_01005.expectedNextExcessLogLossOn_nonneg`,
  `Papers.arxiv_2608_01005.datasetExpectedNextExcessLogLossOn`,
  `Papers.arxiv_2608_01005.sum_datasetExpectedNextExcessLogLossOn_le`,
  `Papers.arxiv_2608_01005.tendsto_datasetExpectedNextExcessLogLossOn_zero`,
  `Papers.arxiv_2608_01005.exists_identityTM_tendsto_datasetExpectedNextExcessLogLossOn_zero`.
- `Papers.arxiv_2608_01005.expectedNextExcessLogLoss`,
  `Papers.arxiv_2608_01005.wordsOver`,
  `Papers.arxiv_2608_01005.datasetExpectedNextExcessLogLoss`,
  `Papers.arxiv_2608_01005.sum_datasetExpectedNextExcessLogLoss_le`,
  `Papers.arxiv_2608_01005.tendsto_datasetExpectedNextExcessLogLoss_zero`,
  `Papers.arxiv_2608_01005.bitSingletonFinset`,
  `Papers.arxiv_2608_01005.exists_identityTM_tendsto_datasetExpectedNextExcessLogLoss_zero`.

## Source correspondence

Corresponds to `arXiv_version_1.tex`, Section 3.3
(`\label{sec:optimality}`, lines 392–397, Equation 9 `\label{eq:hsi-convergence}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_01005

/-! ### Normalized Dataset-Conditioned Hyperprior and Sub-Probability Bounds -/

/-- Renormalized dataset-conditioned hyperprior
$\Eta_{\mathrm{norm}}(U_i \mid X) := \Eta(U_i \mid X) / P_\Eta(X)$. -/
noncomputable def normCondHyperpriorDataset (U : ℕ → MonotoneTM) (η : ℕ → ℝ)
    (X : List (List Bool)) (i : ℕ) : ℝ :=
  condHyperpriorDataset U η X i / hsiDatasetProb U η X

/-- Definitional unfolding of `normCondHyperpriorDataset`. -/
lemma normCondHyperpriorDataset_def (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (X : List (List Bool))
    (i : ℕ) :
    normCondHyperpriorDataset U η X i = condHyperpriorDataset U η X i / hsiDatasetProb U η X := rfl

/-- On a singleton dataset `[x]`, `normCondHyperpriorDataset U η [x]` agrees with
`normCondHyperpriorSeq U η x`. -/
@[simp, grind =] theorem normCondHyperpriorDataset_singleton (U : ℕ → MonotoneTM) (η : ℕ → ℝ)
    (x : List Bool) (i : ℕ) :
    normCondHyperpriorDataset U η [x] i = normCondHyperpriorSeq U η x i := by
  rw [normCondHyperpriorDataset_def, normCondHyperpriorSeq_def, condHyperpriorDataset_singleton,
    condHyperpriorSeq_def, hsiDatasetProb_singleton, mul_div_assoc']

/-- Whenever `0 < hsiDatasetProb U η X`, the renormalized dataset-conditioned hyperprior weights
sum to `1`. -/
theorem tsum_normCondHyperpriorDataset_eq_one (U : ℕ → MonotoneTM) (η : ℕ → ℝ)
    (X : List (List Bool)) (hpos : 0 < hsiDatasetProb U η X) :
    (∑' i : ℕ, normCondHyperpriorDataset U η X i) = 1 := by
  rw [show (fun i : ℕ ↦ normCondHyperpriorDataset U η X i) =
      fun i ↦ condHyperpriorDataset U η X i / hsiDatasetProb U η X from rfl,
    tsum_div_const, tsum_condHyperpriorDataset_eq_hsiDatasetProb, div_self hpos.ne']

/-- Predictive distribution induced by the renormalized dataset-conditioned hyperprior:
$P_{\Eta_{\mathrm{norm}}(\cdot \mid X)}(x) := \sum_j \Eta_{\mathrm{norm}}(U_j \mid X) P_{U_j}(x)$.
-/
noncomputable def normHsiCondPriorDataset (U : ℕ → MonotoneTM) (η : ℕ → ℝ)
    (X : List (List Bool)) (x : List Bool) : ℝ :=
  ∑' j : ℕ, normCondHyperpriorDataset U η X j * solomonoffSemimeasure (U j) x

/-- Definitional unfolding of `normHsiCondPriorDataset`. -/
lemma normHsiCondPriorDataset_def (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (X : List (List Bool))
    (x : List Bool) :
    normHsiCondPriorDataset U η X x =
      ∑' j : ℕ, normCondHyperpriorDataset U η X j * solomonoffSemimeasure (U j) x := rfl

/-- The predictive distribution `normHsiCondPriorDataset U η X` induced by the normalized
dataset-conditioned hyperprior coincides pointwise with `hsiPredictiveProb U η X`. -/
theorem normHsiCondPriorDataset_eq_hsiPredictiveProb (U : ℕ → MonotoneTM) (η : ℕ → ℝ)
    (X : List (List Bool)) (x : List Bool) :
    normHsiCondPriorDataset U η X x = hsiPredictiveProb U η X x := by
  rw [normHsiCondPriorDataset_def, hsiPredictiveProb_def, hsiCondPriorDataset_def]
  have hEq : (fun j : ℕ ↦ normCondHyperpriorDataset U η X j * solomonoffSemimeasure (U j) x) =
      fun j : ℕ ↦ (condHyperpriorDataset U η X j * solomonoffSemimeasure (U j) x) /
        hsiDatasetProb U η X := by
    funext j; rw [normCondHyperpriorDataset_def, div_mul_eq_mul_div]
  rw [hEq, tsum_div_const]

/-- For nonnegative hyperprior weights `η`, `hsiPredictiveProb U η X x` is nonnegative. -/
theorem hsiPredictiveProb_nonneg (U : ℕ → MonotoneTM) {η : ℕ → ℝ} (hη : ∀ i : ℕ, 0 ≤ η i)
    (X : List (List Bool)) (x : List Bool) : 0 ≤ hsiPredictiveProb U η X x :=
  div_nonneg (hsiCondPriorDataset_eq_hsiDatasetProb_append U η X x ▸
    hsiDatasetProb_nonneg U hη (X ++ [x])) (hsiDatasetProb_nonneg U hη X)

/-- For any mixture weight `η` and prefix-free set `S : Set (List Bool)`, `hsiPredictiveProb` is
summable over `S`. -/
theorem summable_hsiPredictiveProb_of_isPrefixFree (U : ℕ → MonotoneTM) {η : ℕ → ℝ}
    (hη : IsMixtureWeight η) (X : List (List Bool)) {S : Set (List Bool)}
    (hS : InformationTheory.IsPrefixFree S) :
    Summable (fun x : S ↦ hsiPredictiveProb U η X x.1) := by
  simpa [hsiPredictiveProb_def] using
    ((isSemimeasure_hsiCondPriorDataset U hη X).summable_of_isPrefixFree hS).div_const
      (hsiDatasetProb U η X)

/-- For any mixture weight `η` and prefix-free set `S : Set (List Bool)`, the sum of
`hsiPredictiveProb U η X` over `S` is at most `1`. -/
theorem tsum_hsiPredictiveProb_le_one_of_isPrefixFree (U : ℕ → MonotoneTM) {η : ℕ → ℝ}
    (hη : IsMixtureWeight η) (X : List (List Bool)) {S : Set (List Bool)}
    (hS : InformationTheory.IsPrefixFree S) :
    (∑' x : S, hsiPredictiveProb U η X x.1) ≤ 1 := by
  rw [show (fun x : S ↦ hsiPredictiveProb U η X x.1) =
      fun x : S ↦ hsiCondPriorDataset U η X x.1 / hsiDatasetProb U η X from rfl, tsum_div_const]
  have hle : (∑' x : S, hsiCondPriorDataset U η X x.1) ≤ hsiDatasetProb U η X := by
    simpa [hsiCondPriorDataset_nil_right] using
      (isSemimeasure_hsiCondPriorDataset U hη X).tsum_le_nil_of_isPrefixFree hS
  rcases (hsiDatasetProb_nonneg U hη.nonneg X).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one hpos).mpr hle

/-! ### General Countable Prefix-Free Convergence (Equation 9) -/

/-- Pointwise Gibbs inequality in base 2: for `p ≥ 0`, `q ≥ 0` with `p > 0 → q > 0`,
`(p - q) / Real.log 2 ≤ p * (-Real.logb 2 (q / p))`. -/
private lemma gibbs_term_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpos : 0 < p → 0 < q) :
    (p - q) / Real.log 2 ≤ p * (-Real.logb 2 (q / p)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases hp.eq_or_lt with rfl | hp_pos
  · simp only [zero_sub, zero_mul]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) hlog2.le
  · have hq_pos : 0 < q := hpos hp_pos
    have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
    have hneg : 1 - q / p ≤ -Real.log (q / p) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hneg (div_pos hp_pos hlog2).le
    have hlhs : p / Real.log 2 * (1 - q / p) = (p - q) / Real.log 2 := by
      field_simp [hp_pos.ne', hlog2.ne']
    have hrhs : p / Real.log 2 * (-Real.log (q / p)) = p * (-Real.logb 2 (q / p)) := by
      rw [Real.logb]; ring
    linarith

/-- Pointwise upper bound on the KL integrand: if `0 < c`, `0 ≤ p`, and `c * p ≤ q`, then
`p * (-Real.logb 2 (q / p)) ≤ p * (-Real.logb 2 c)`. -/
private lemma kl_term_le_of_mul_le {p q c : ℝ} (hc : 0 < c) (hp : 0 ≤ p) (hle : c * p ≤ q) :
    p * (-Real.logb 2 (q / p)) ≤ p * (-Real.logb 2 c) := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · simp
  · have hdiv : c ≤ q / p := (le_div_iff₀ hp_pos).mpr hle
    exact mul_le_mul_of_nonneg_left
      (neg_le_neg (Real.logb_le_logb_of_le one_lt_two hc hdiv)) hp_pos.le

/-- Summability by sandwiching between two summable real functions. -/
private lemma summable_of_le_of_le {ι : Type*} {f g h : ι → ℝ} (hf : Summable f) (hh : Summable h)
    (hfg : ∀ i, f i ≤ g i) (hgh : ∀ i, g i ≤ h i) : Summable g := by
  have hsub : Summable (fun i ↦ g i - f i) :=
    Summable.of_nonneg_of_le (fun i ↦ sub_nonneg.mpr (hfg i))
      (fun i ↦ sub_le_sub_right (hgh i) (f i)) (hh.sub hf)
  simpa using hsub.add hf

/-- Expected next-sequence excess log-loss of HSI relative to $U_{j_0}$ over an arbitrary
(finite or countably infinite) prefix-free support `S : Set (List Bool)` after dataset `X`:
$$\mathbb{E}_{x_\nu \sim P_{U_{j_0}}|_S}\!\left[-\log_2 \frac{P_{\Eta(\cdot \mid X)}(x_\nu)}
{P_{U_{j_0}}(x_\nu)}\right].$$ -/
noncomputable def expectedNextExcessLogLossOn (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (j₀ : ℕ)
    (S : Set (List Bool)) (X : List (List Bool)) : ℝ :=
  ∑' x : S, solomonoffSemimeasure (U j₀) x.1 *
    (-Real.logb 2 (hsiPredictiveProb U η X x.1 / solomonoffSemimeasure (U j₀) x.1))

/-- Definitional unfolding of `expectedNextExcessLogLossOn`. -/
lemma expectedNextExcessLogLossOn_def (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (j₀ : ℕ)
    (S : Set (List Bool)) (X : List (List Bool)) :
    expectedNextExcessLogLossOn U η j₀ S X =
      ∑' x : S, solomonoffSemimeasure (U j₀) x.1 *
        (-Real.logb 2 (hsiPredictiveProb U η X x.1 / solomonoffSemimeasure (U j₀) x.1)) := rfl

/-- For any mixture weight `η`, prefix-free support `S`, and dataset `X` with
`0 < tmDatasetProb (U j₀) X`, the KL series defining `expectedNextExcessLogLossOn` is summable. -/
theorem summable_expectedNextExcessLogLossOn {U : ℕ → MonotoneTM} {η : ℕ → ℝ}
    (hη : IsMixtureWeight η) {j₀ : ℕ} {S : Set (List Bool)}
    (hS : InformationTheory.IsPrefixFree S) {X : List (List Bool)}
    (hXpos : 0 < tmDatasetProb (U j₀) X) :
    Summable (fun x : S ↦ solomonoffSemimeasure (U j₀) x.1 *
      (-Real.logb 2 (hsiPredictiveProb U η X x.1 / solomonoffSemimeasure (U j₀) x.1))) := by
  have hp_sum := (isSemimeasure_solomonoffSemimeasure (U j₀)).summable_of_isPrefixFree hS
  have hq_sum := summable_hsiPredictiveProb_of_isPrefixFree U hη X hS
  have hXη_pos : 0 < hsiDatasetProb U η X :=
    (mul_pos (hη.pos j₀) hXpos).trans_le (hsiDatasetProb_ge_of_mem_domain U hη X j₀)
  have hc_pos : 0 < η j₀ * tmDatasetProb (U j₀) X / hsiDatasetProb U η X :=
    div_pos (mul_pos (hη.pos j₀) hXpos) hXη_pos
  have hlow_sum : Summable (fun x : S ↦
      (solomonoffSemimeasure (U j₀) x.1 - hsiPredictiveProb U η X x.1) / Real.log 2) :=
    (hp_sum.sub hq_sum).div_const (Real.log 2)
  have hhigh_sum : Summable (fun x : S ↦
      solomonoffSemimeasure (U j₀) x.1 *
        (-Real.logb 2 (η j₀ * tmDatasetProb (U j₀) X / hsiDatasetProb U η X))) :=
    hp_sum.mul_right _
  have hbound : ∀ x : S,
      (η j₀ * tmDatasetProb (U j₀) X / hsiDatasetProb U η X) * solomonoffSemimeasure (U j₀) x.1 ≤
        hsiPredictiveProb U η X x.1 := fun x ↦ by
    rw [div_mul_eq_mul_div, hsiPredictiveProb_eq_div_append]
    refine div_le_div_of_nonneg_right ?_ hXη_pos.le
    calc η j₀ * tmDatasetProb (U j₀) X * solomonoffSemimeasure (U j₀) x.1
        = η j₀ * tmDatasetProb (U j₀) (X ++ [x.1]) := by
            rw [tmDatasetProb_append, tmDatasetProb_singleton, mul_assoc]
      _ ≤ hsiDatasetProb U η (X ++ [x.1]) := hsiDatasetProb_ge_of_mem_domain U hη (X ++ [x.1]) j₀
  refine summable_of_le_of_le hlow_sum hhigh_sum (fun x ↦ ?_) (fun x ↦ ?_)
  · exact gibbs_term_le (solomonoffSemimeasure_nonneg (U j₀) x.1)
      (hsiPredictiveProb_nonneg U hη.nonneg X x.1)
      fun hpx ↦ (mul_pos hc_pos hpx).trans_le (hbound x)
  · exact kl_term_le_of_mul_le hc_pos (solomonoffSemimeasure_nonneg (U j₀) x.1) (hbound x)

/-- Gibbs' inequality on an arbitrary prefix-free support `S`: if `∑' x : S, P_{U_{j₀}}(x) = 1`
and `0 < tmDatasetProb (U j₀) X`, then `0 ≤ expectedNextExcessLogLossOn U η j₀ S X`. -/
theorem expectedNextExcessLogLossOn_nonneg {U : ℕ → MonotoneTM} {η : ℕ → ℝ}
    (hη : IsMixtureWeight η) {j₀ : ℕ} {S : Set (List Bool)}
    (hS : InformationTheory.IsPrefixFree S)
    (hsum : (∑' x : S, solomonoffSemimeasure (U j₀) x.1) = 1) {X : List (List Bool)}
    (hXpos : 0 < tmDatasetProb (U j₀) X) :
    0 ≤ expectedNextExcessLogLossOn U η j₀ S X := by
  have hp_sum := (isSemimeasure_solomonoffSemimeasure (U j₀)).summable_of_isPrefixFree hS
  have hq_sum := summable_hsiPredictiveProb_of_isPrefixFree U hη X hS
  have hXη_pos : 0 < hsiDatasetProb U η X :=
    (mul_pos (hη.pos j₀) hXpos).trans_le (hsiDatasetProb_ge_of_mem_domain U hη X j₀)
  have hlow_sum : Summable (fun x : S ↦
      (solomonoffSemimeasure (U j₀) x.1 - hsiPredictiveProb U η X x.1) / Real.log 2) :=
    (hp_sum.sub hq_sum).div_const (Real.log 2)
  have hle : (∑' x : S,
      (solomonoffSemimeasure (U j₀) x.1 - hsiPredictiveProb U η X x.1) / Real.log 2) ≤
      expectedNextExcessLogLossOn U η j₀ S X := by
    refine hlow_sum.tsum_le_tsum (fun x ↦ ?_)
      (summable_expectedNextExcessLogLossOn hη hS hXpos)
    refine gibbs_term_le (solomonoffSemimeasure_nonneg (U j₀) x.1)
      (hsiPredictiveProb_nonneg U hη.nonneg X x.1) fun hpx ↦ ?_
    rw [hsiPredictiveProb_eq_div_append]
    refine div_pos ((mul_pos (hη.pos j₀) ?_).trans_le
      (hsiDatasetProb_ge_of_mem_domain U hη (X ++ [x.1]) j₀)) hXη_pos
    rw [tmDatasetProb_append, tmDatasetProb_singleton]
    exact mul_pos hXpos hpx
  have hq_le : (∑' x : S, hsiPredictiveProb U η X x.1) ≤ 1 :=
    tsum_hsiPredictiveProb_le_one_of_isPrefixFree U hη X hS
  have hlow_nonneg : 0 ≤ ∑' x : S,
      (solomonoffSemimeasure (U j₀) x.1 - hsiPredictiveProb U η X x.1) / Real.log 2 := by
    rw [tsum_div_const, hp_sum.tsum_sub hq_sum, hsum]
    exact div_nonneg (sub_nonneg.mpr hq_le) (Real.log_pos one_lt_two).le
  exact hlow_nonneg.trans hle

/-- Expected next-sequence excess log-loss averaged over all length-`n` datasets drawn i.i.d. from
$P_{U_{j_0}}$ on a prefix-free support `S : Set (List Bool)` (finite or countably infinite). -/
noncomputable def datasetExpectedNextExcessLogLossOn (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (j₀ : ℕ)
    (S : Set (List Bool)) (n : ℕ) : ℝ :=
  ∑' X : Fin n → S, tmDatasetProb (U j₀) (List.ofFn fun k ↦ (X k).1) *
    expectedNextExcessLogLossOn U η j₀ S (List.ofFn fun k ↦ (X k).1)

/-- Definitional unfolding of `datasetExpectedNextExcessLogLossOn`. -/
lemma datasetExpectedNextExcessLogLossOn_def (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (j₀ : ℕ)
    (S : Set (List Bool)) (n : ℕ) :
    datasetExpectedNextExcessLogLossOn U η j₀ S n =
      ∑' X : Fin n → S, tmDatasetProb (U j₀) (List.ofFn fun k ↦ (X k).1) *
        expectedNextExcessLogLossOn U η j₀ S (List.ofFn fun k ↦ (X k).1) := rfl

/-- Nonnegativity of `datasetExpectedNextExcessLogLossOn` for every dataset size `n`. -/
theorem datasetExpectedNextExcessLogLossOn_nonneg {U : ℕ → MonotoneTM} {η : ℕ → ℝ}
    (hη : IsMixtureWeight η) {j₀ : ℕ} {S : Set (List Bool)}
    (hS : InformationTheory.IsPrefixFree S)
    (hsum : (∑' x : S, solomonoffSemimeasure (U j₀) x.1) = 1) (n : ℕ) :
    0 ≤ datasetExpectedNextExcessLogLossOn U η j₀ S n := by
  refine tsum_nonneg fun X ↦ ?_
  rcases (tmDatasetProb_nonneg (U j₀) (List.ofFn fun k ↦ (X k).1)).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
  · exact mul_nonneg hpos.le (expectedNextExcessLogLossOn_nonneg hη hS hsum hpos)

private def finSnocEquiv {α : Type*} (n : ℕ) : ((Fin n → α) × α) ≃ (Fin (n + 1) → α) where
  toFun p := Fin.snoc (α := fun _ ↦ α) p.1 p.2
  invFun f := (Fin.init f, f (Fin.last n))
  left_inv p := Prod.ext (by funext i; simp [Fin.init]) (by simp)
  right_inv f := by
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp
    · simp [Fin.init]

private lemma list_ofFn_finSnocEquiv {S : Set (List Bool)} {n : ℕ} (p : (Fin n → S) × S) :
    (List.ofFn fun k : Fin (n + 1) ↦ (finSnocEquiv n p k).1) =
      (List.ofFn fun k : Fin n ↦ (p.1 k).1) ++ [p.2.1] := by
  rw [List.ofFn_succ', List.concat_eq_append]
  simp [finSnocEquiv]

private lemma tsum_finZero {α : Type*} (f : (Fin 0 → α) → ℝ) :
    (∑' X : Fin 0 → α, f X) = f Fin.elim0 := by
  rw [tsum_fintype, Fintype.sum_unique, Subsingleton.elim default Fin.elim0]

private lemma summable_tmDatasetProb_ofFn {M : MonotoneTM} {S : Set (List Bool)}
    (hS : InformationTheory.IsPrefixFree S) (n : ℕ) :
    Summable (fun X : Fin n → S ↦ tmDatasetProb M (List.ofFn fun k ↦ (X k).1)) := by
  induction n with
  | zero => exact (hasSum_fintype _).summable
  | succ n ih =>
    rw [← (finSnocEquiv n).summable_iff]
    have hEq : (fun X : Fin (n + 1) → S ↦ tmDatasetProb M (List.ofFn fun k ↦ (X k).1)) ∘
        finSnocEquiv n = fun p : (Fin n → S) × S ↦
          tmDatasetProb M (List.ofFn fun k ↦ (p.1 k).1) * solomonoffSemimeasure M p.2.1 := by
      funext p
      simp only [Function.comp_apply, list_ofFn_finSnocEquiv, tmDatasetProb_append,
        tmDatasetProb_singleton]
    rw [hEq]
    exact ih.mul_of_nonneg ((isSemimeasure_solomonoffSemimeasure M).summable_of_isPrefixFree hS)
      (fun _ ↦ tmDatasetProb_nonneg M _) (fun _ ↦ solomonoffSemimeasure_nonneg M _)

private lemma tsum_tmDatasetProb_ofFn_eq_one {M : MonotoneTM} {S : Set (List Bool)}
    (hS : InformationTheory.IsPrefixFree S) (hsum : (∑' x : S, solomonoffSemimeasure M x.1) = 1)
    (n : ℕ) :
    (∑' X : Fin n → S, tmDatasetProb M (List.ofFn fun k ↦ (X k).1)) = 1 := by
  induction n with
  | zero =>
    rw [tsum_finZero]
    simp
  | succ n ih =>
    rw [← (finSnocEquiv n).tsum_eq]
    have hEq : (fun p : (Fin n → S) × S ↦
        tmDatasetProb M (List.ofFn fun k ↦ (finSnocEquiv n p k).1)) =
        fun p : (Fin n → S) × S ↦
          tmDatasetProb M (List.ofFn fun k ↦ (p.1 k).1) * solomonoffSemimeasure M p.2.1 := by
      funext p
      rw [list_ofFn_finSnocEquiv, tmDatasetProb_append, tmDatasetProb_singleton]
    rw [hEq]
    have hsum_p := (isSemimeasure_solomonoffSemimeasure M).summable_of_isPrefixFree hS
    have hsum_prod := (summable_tmDatasetProb_ofFn hS n).mul_of_nonneg hsum_p
      (fun _ ↦ tmDatasetProb_nonneg M _) (fun _ ↦ solomonoffSemimeasure_nonneg M _)
    rw [hsum_prod.tsum_prod'
      (fun X ↦ hsum_p.mul_left (tmDatasetProb M (List.ofFn fun k ↦ (X k).1)))]
    simp_rw [tsum_mul_left, hsum, mul_one, ih]

private lemma summable_and_tsum_le_one_hsiDatasetProb_div {U : ℕ → MonotoneTM} {η : ℕ → ℝ}
    (hη : IsMixtureWeight η) {S : Set (List Bool)} (hS : InformationTheory.IsPrefixFree S)
    (n : ℕ) :
    Summable (fun X : Fin n → S ↦
      hsiDatasetProb U η (List.ofFn fun k ↦ (X k).1) / hsiDatasetProb U η []) ∧
      (∑' X : Fin n → S,
        hsiDatasetProb U η (List.ofFn fun k ↦ (X k).1) / hsiDatasetProb U η []) ≤ 1 := by
  have hnil_pos : 0 < hsiDatasetProb U η [] := by
    rw [hsiDatasetProb_nil]
    exact (hη.pos 0).trans_le (hη.summable.le_tsum 0 fun j _ ↦ hη.nonneg j)
  induction n with
  | zero =>
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    rw [tsum_finZero, List.ofFn_zero, div_self hnil_pos.ne']
  | succ n ih =>
    let f : (Fin n → S) × S → ℝ := fun p ↦
      hsiDatasetProb U η (List.ofFn fun k ↦ (finSnocEquiv n p k).1) / hsiDatasetProb U η []
    have hf_eq : ∀ X x, f (X, x) =
        hsiCondPriorDataset U η (List.ofFn fun k ↦ (X k).1) x.1 / hsiDatasetProb U η [] := by
      intro X x
      dsimp only [f]
      rw [list_ofFn_finSnocEquiv, ← hsiCondPriorDataset_eq_hsiDatasetProb_append]
    have hf_nonneg : 0 ≤ f := fun ⟨X, x⟩ ↦
      div_nonneg (hsiDatasetProb_nonneg U hη.nonneg _) hnil_pos.le
    have hf_row_sum : ∀ X : Fin n → S, Summable (fun x : S ↦ f (X, x)) := fun X ↦ by
      simp_rw [hf_eq]
      exact ((isSemimeasure_hsiCondPriorDataset U hη _).summable_of_isPrefixFree hS).div_const _
    have hf_row_le : ∀ X : Fin n → S, (∑' x : S, f (X, x)) ≤
        hsiDatasetProb U η (List.ofFn fun k ↦ (X k).1) / hsiDatasetProb U η [] := fun X ↦ by
      simp_rw [hf_eq]
      rw [tsum_div_const]
      refine div_le_div_of_nonneg_right ?_ hnil_pos.le
      simpa [hsiCondPriorDataset_nil_right] using
        (isSemimeasure_hsiCondPriorDataset U hη _).tsum_le_nil_of_isPrefixFree hS
    have hf_outer_sum : Summable (fun X : Fin n → S ↦ ∑' x : S, f (X, x)) :=
      Summable.of_nonneg_of_le (fun X ↦ tsum_nonneg fun x ↦ hf_nonneg (X, x)) hf_row_le ih.1
    have hf_prod_sum : Summable f :=
      (summable_prod_of_nonneg hf_nonneg).mpr ⟨hf_row_sum, hf_outer_sum⟩
    refine ⟨(finSnocEquiv n).summable_iff.mp hf_prod_sum, ?_⟩
    rw [← (finSnocEquiv n).tsum_eq, hf_prod_sum.tsum_prod' hf_row_sum]
    exact (hf_outer_sum.tsum_le_tsum hf_row_le ih.1).trans ih.2

/-- **Cumulative expected excess log-loss bound (general countable prefix-free support)**: for any
mixture weight `η`, generator $U_{j_0}$ in the hyperprior domain, and prefix-free support
`S : Set (List Bool)` with $\sum_{x \in S} P_{U_{j_0}}(x) = 1$,
$$\sum_{n=0}^{N-1} \mathbb{E}_{X \sim P_{U_{j_0}}^{\otimes n}}
  \mathbb{E}_{x_\nu \sim P_{U_{j_0}}}\!\left[
    -\log_2 \frac{P_{\Eta(\cdot \mid X)}(x_\nu)}{P_{U_{j_0}}(x_\nu)}
  \right] \le -\log_2 \Eta(U_{j_0}).$$ -/
theorem sum_datasetExpectedNextExcessLogLossOn_le {U : ℕ → MonotoneTM} {η : ℕ → ℝ}
    (hη : IsMixtureWeight η) {j₀ : ℕ} {S : Set (List Bool)}
    (hS : InformationTheory.IsPrefixFree S)
    (hsum : (∑' x : S, solomonoffSemimeasure (U j₀) x.1) = 1) (N : ℕ) :
    (∑ n ∈ Finset.range N, datasetExpectedNextExcessLogLossOn U η j₀ S n) ≤
      -Real.logb 2 (η j₀) := by
  let P₀ : (n : ℕ) → (Fin n → S) → ℝ := fun n X ↦
    tmDatasetProb (U j₀) (List.ofFn fun k ↦ (X k).1)
  let Q : (n : ℕ) → (Fin n → S) → ℝ := fun n X ↦
    hsiDatasetProb U η (List.ofFn fun k ↦ (X k).1) / hsiDatasetProb U η []
  let d : (n : ℕ) → (Fin n → S) → ℝ := fun n X ↦
    P₀ n X * (-Real.logb 2 (Q n X / P₀ n X))
  let D : ℕ → ℝ := fun n ↦ ∑' X : Fin n → S, d n X
  have hnil_pos : 0 < hsiDatasetProb U η [] := by
    rw [hsiDatasetProb_nil]
    exact (hη.pos j₀).trans_le (hη.summable.le_tsum j₀ fun j _ ↦ hη.nonneg j)
  have hnil_le_one : hsiDatasetProb U η [] ≤ 1 := by
    rw [hsiDatasetProb_nil]; exact hη.tsum_le_one
  have hQ_ge : ∀ n (X : Fin n → S), η j₀ * P₀ n X ≤ Q n X := fun n X ↦ by
    dsimp only [P₀, Q]
    calc η j₀ * tmDatasetProb (U j₀) (List.ofFn fun k ↦ (X k).1)
        ≤ hsiDatasetProb U η (List.ofFn fun k ↦ (X k).1) :=
          hsiDatasetProb_ge_of_mem_domain U hη _ j₀
      _ ≤ hsiDatasetProb U η (List.ofFn fun k ↦ (X k).1) / hsiDatasetProb U η [] :=
          le_div_self (hsiDatasetProb_nonneg U hη.nonneg _) hnil_pos hnil_le_one
  have hd_sum : ∀ n, Summable (d n) := fun n ↦ by
    have hP_sum := summable_tmDatasetProb_ofFn (M := U j₀) hS n
    have hQ_sum := (summable_and_tsum_le_one_hsiDatasetProb_div (U := U) hη hS n).1
    refine summable_of_le_of_le ((hP_sum.sub hQ_sum).div_const (Real.log 2))
      (hP_sum.mul_right (-Real.logb 2 (η j₀))) (fun X ↦ ?_) (fun X ↦ ?_)
    · exact gibbs_term_le (tmDatasetProb_nonneg (U j₀) _)
        (div_nonneg (hsiDatasetProb_nonneg U hη.nonneg _) hnil_pos.le)
        fun hPpos ↦ (mul_pos (hη.pos j₀) hPpos).trans_le (hQ_ge n X)
    · exact kl_term_le_of_mul_le (hη.pos j₀) (tmDatasetProb_nonneg (U j₀) _) (hQ_ge n X)
  have hD_zero : D 0 = 0 := by
    dsimp only [D, d, P₀, Q]
    rw [tsum_finZero, List.ofFn_zero, tmDatasetProb_nil, div_self hnil_pos.ne', div_one,
      Real.logb_one, neg_zero, mul_zero]
  have hD_le : ∀ n, D n ≤ -Real.logb 2 (η j₀) := fun n ↦ by
    have hP_sum := summable_tmDatasetProb_ofFn (M := U j₀) hS n
    calc D n ≤ ∑' X : Fin n → S, P₀ n X * (-Real.logb 2 (η j₀)) :=
          (hd_sum n).tsum_le_tsum
            (fun X ↦ kl_term_le_of_mul_le (hη.pos j₀) (tmDatasetProb_nonneg (U j₀) _) (hQ_ge n X))
            (hP_sum.mul_right _)
      _ = (∑' X : Fin n → S, P₀ n X) * (-Real.logb 2 (η j₀)) := tsum_mul_right
      _ = -Real.logb 2 (η j₀) := by rw [tsum_tmDatasetProb_ofFn_eq_one hS hsum n, one_mul]
  have hD_step : ∀ n, D (n + 1) = D n + datasetExpectedNextExcessLogLossOn U η j₀ S n := fun n ↦ by
    let p : S → ℝ := fun x ↦ solomonoffSemimeasure (U j₀) x.1
    let g₁ : (Fin n → S) × S → ℝ := fun q ↦ d (n + 1) (finSnocEquiv n q)
    let g₂ : (Fin n → S) × S → ℝ := fun q ↦ d n q.1 * p q.2
    let g₃ : (Fin n → S) × S → ℝ := fun q ↦
      P₀ n q.1 * (p q.2 *
        (-Real.logb 2 (hsiPredictiveProb U η (List.ofFn fun k ↦ (q.1 k).1) q.2.1 / p q.2)))
    have hg_id : ∀ q : (Fin n → S) × S, g₁ q = g₂ q + g₃ q := fun ⟨X, x⟩ ↦ by
      dsimp only [g₁, g₂, g₃, d, P₀, Q, p]
      rw [list_ofFn_finSnocEquiv, tmDatasetProb_append, tmDatasetProb_singleton]
      set L := List.ofFn fun k : Fin n ↦ (X k).1
      rcases (tmDatasetProb_nonneg (U j₀) L).eq_or_lt with hL0 | hLpos
      · rw [← hL0]; simp
      · rcases (solomonoffSemimeasure_nonneg (U j₀) x.1).eq_or_lt with hx0 | hxpos
        · rw [← hx0]; simp
        · have hXη_pos : 0 < hsiDatasetProb U η L :=
            (mul_pos (hη.pos j₀) hLpos).trans_le (hsiDatasetProb_ge_of_mem_domain U hη L j₀)
          have hXxη_pos : 0 < hsiDatasetProb U η (L ++ [x.1]) := by
            have hprod : 0 < tmDatasetProb (U j₀) (L ++ [x.1]) := by
              rw [tmDatasetProb_append, tmDatasetProb_singleton]; exact mul_pos hLpos hxpos
            exact (mul_pos (hη.pos j₀) hprod).trans_le
              (hsiDatasetProb_ge_of_mem_domain U hη (L ++ [x.1]) j₀)
          have hr₁_pos : 0 < (hsiDatasetProb U η L / hsiDatasetProb U η []) /
              tmDatasetProb (U j₀) L := div_pos (div_pos hXη_pos hnil_pos) hLpos
          have hr₂_pos : 0 < hsiPredictiveProb U η L x.1 / solomonoffSemimeasure (U j₀) x.1 := by
            rw [hsiPredictiveProb_eq_div_append]
            exact div_pos (div_pos hXxη_pos hXη_pos) hxpos
          have hratio : (hsiDatasetProb U η (L ++ [x.1]) / hsiDatasetProb U η []) /
              (tmDatasetProb (U j₀) L * solomonoffSemimeasure (U j₀) x.1) =
              ((hsiDatasetProb U η L / hsiDatasetProb U η []) / tmDatasetProb (U j₀) L) *
              (hsiPredictiveProb U η L x.1 / solomonoffSemimeasure (U j₀) x.1) := by
            rw [hsiPredictiveProb_eq_div_append]
            field_simp [hnil_pos.ne', hLpos.ne', hxpos.ne', hXη_pos.ne']
          rw [hratio, Real.logb_mul hr₁_pos.ne' hr₂_pos.ne']
          ring
    have hg₁_sum : Summable g₁ := (finSnocEquiv n).summable_iff.mpr (hd_sum (n + 1))
    have hp_sum : Summable p :=
      (isSemimeasure_solomonoffSemimeasure (U j₀)).summable_of_isPrefixFree hS
    have hg₂_sum : Summable g₂ := by
      have habs : Summable (fun q : (Fin n → S) × S ↦ |d n q.1| * p q.2) :=
        (hd_sum n).abs.mul_of_nonneg hp_sum (fun _ ↦ abs_nonneg _)
          (fun _ ↦ solomonoffSemimeasure_nonneg (U j₀) _)
      refine Summable.of_abs (habs.congr fun ⟨X, x⟩ ↦ ?_)
      change |d n X| * p x = |d n X * p x|
      rw [abs_mul (d n X) (p x), abs_of_nonneg (solomonoffSemimeasure_nonneg (U j₀) x.1)]
    have hg₃_sum : Summable g₃ :=
      (hg₁_sum.sub hg₂_sum).congr fun q ↦ by linarith [hg_id q]
    have hg₂_tsum : (∑' q : (Fin n → S) × S, g₂ q) = D n := by
      rw [hg₂_sum.tsum_prod' (fun X ↦ hp_sum.mul_left (d n X))]
      dsimp only [g₂, D]
      simp_rw [tsum_mul_left, show (∑' x : S, p x) = 1 from hsum, mul_one]
    have hg₃_row_sum : ∀ X : Fin n → S, Summable (fun x : S ↦ g₃ (X, x)) := fun X ↦ by
      rcases (tmDatasetProb_nonneg (U j₀) (List.ofFn fun k ↦ (X k).1)).eq_or_lt with h0 | hpos
      · have hzero : (fun x : S ↦ g₃ (X, x)) = fun _ ↦ 0 := by
          funext x; dsimp only [g₃, P₀]; rw [← h0, zero_mul]
        rw [hzero]; exact summable_zero
      · exact (summable_expectedNextExcessLogLossOn hη hS hpos).mul_left (P₀ n X)
    have hg₃_tsum : (∑' q : (Fin n → S) × S, g₃ q) =
        datasetExpectedNextExcessLogLossOn U η j₀ S n := by
      rw [hg₃_sum.tsum_prod' hg₃_row_sum, datasetExpectedNextExcessLogLossOn_def]
      refine tsum_congr fun X ↦ ?_
      dsimp only [g₃, P₀, p]
      rw [tsum_mul_left, expectedNextExcessLogLossOn_def]
    calc D (n + 1) = ∑' q : (Fin n → S) × S, g₁ q := ((finSnocEquiv n).tsum_eq (d (n + 1))).symm
      _ = ∑' q : (Fin n → S) × S, (g₂ q + g₃ q) := tsum_congr hg_id
      _ = (∑' q, g₂ q) + (∑' q, g₃ q) := hg₂_sum.tsum_add hg₃_sum
      _ = D n + datasetExpectedNextExcessLogLossOn U η j₀ S n := by rw [hg₂_tsum, hg₃_tsum]
  have htel : ∀ k, (∑ n ∈ Finset.range k, datasetExpectedNextExcessLogLossOn U η j₀ S n) = D k := by
    intro k
    induction k with
    | zero => rw [Finset.sum_range_zero, hD_zero]
    | succ k ih => rw [Finset.sum_range_succ, ih, hD_step k]
  rw [htel N]
  exact hD_le N

/-- Summability of `n ↦ datasetExpectedNextExcessLogLossOn U η j₀ S n` over all dataset sizes. -/
theorem summable_datasetExpectedNextExcessLogLossOn {U : ℕ → MonotoneTM} {η : ℕ → ℝ}
    (hη : IsMixtureWeight η) {j₀ : ℕ} {S : Set (List Bool)}
    (hS : InformationTheory.IsPrefixFree S)
    (hsum : (∑' x : S, solomonoffSemimeasure (U j₀) x.1) = 1) :
    Summable (datasetExpectedNextExcessLogLossOn U η j₀ S) :=
  summable_of_sum_range_le
    (datasetExpectedNextExcessLogLossOn_nonneg hη hS hsum)
    (sum_datasetExpectedNextExcessLogLossOn_le hη hS hsum)

/-- **Equation 9 (`\label{eq:hsi-convergence}`, general countable prefix-free form)**: for any
hyperprior `(U, η)`, generator $U_{j_0}$ in `U`, and (finite or countably infinite) prefix-free
support `S : Set (List Bool)` on which $P_{U_{j_0}}$ sums to `1`, the expected excess log-loss on
a newly sampled sequence $x_\nu$ given a length-`n` i.i.d. dataset converges to `0` as `n → ∞`. -/
theorem tendsto_datasetExpectedNextExcessLogLossOn_zero {U : ℕ → MonotoneTM} {η : ℕ → ℝ}
    (hη : IsMixtureWeight η) {j₀ : ℕ} {S : Set (List Bool)}
    (hS : InformationTheory.IsPrefixFree S)
    (hsum : (∑' x : S, solomonoffSemimeasure (U j₀) x.1) = 1) :
    Filter.Tendsto (datasetExpectedNextExcessLogLossOn U η j₀ S) Filter.atTop (nhds 0) :=
  (summable_datasetExpectedNextExcessLogLossOn hη hS hsum).tendsto_atTop_zero

/-- Concrete **countably infinite** non-vacuity witness for Equation 9: on `enumMonotoneTM` with
hyperprior `geomWeight`, there is an index `j₀` coding `identityTM` whose Solomonoff semimeasure
sums to `1` over the countably infinite prefix-free code `Set.range unaryPrefixCode`, and the
expected next-sequence excess log-loss converges to `0`. -/
theorem exists_identityTM_tendsto_datasetExpectedNextExcessLogLossOn_zero :
    ∃ j₀ : ℕ, (enumMonotoneTM j₀).CodingEquiv identityTM ∧
      InformationTheory.IsPrefixFree (Set.range unaryPrefixCode) ∧
      (∑' x : Set.range unaryPrefixCode, solomonoffSemimeasure (enumMonotoneTM j₀) x.1) = 1 ∧
      Filter.Tendsto
        (datasetExpectedNextExcessLogLossOn enumMonotoneTM geomWeight j₀
          (Set.range unaryPrefixCode))
        Filter.atTop (nhds 0) := by
  obtain ⟨j₀, hj₀⟩ := exists_enumMonotoneTM_codingEquiv identityTM
  have hpf := isPrefixFreeEncoding_unaryPrefixCode.2
  have hsum : (∑' x : Set.range unaryPrefixCode,
      solomonoffSemimeasure (enumMonotoneTM j₀) x.1) = 1 := by
    let e := Equiv.ofInjective unaryPrefixCode isPrefixFreeEncoding_unaryPrefixCode.1
    rw [← e.tsum_eq]
    have hEq : (fun i : ℕ ↦ solomonoffSemimeasure (enumMonotoneTM j₀) (e i).1) = geomWeight := by
      funext i
      change solomonoffSemimeasure (enumMonotoneTM j₀) (unaryPrefixCode i) = geomWeight i
      rw [solomonoffSemimeasure_eq_of_codingEquiv hj₀, solomonoffSemimeasure_identityTM,
        length_unaryPrefixCode, geomWeight_def]
    rw [hEq, tsum_geomWeight]
  exact ⟨j₀, hj₀, hpf, hsum,
    tendsto_datasetExpectedNextExcessLogLossOn_zero isMixtureWeight_geomWeight hpf hsum⟩

/-! ### Finite Prefix-Free Support Specialization -/

private lemma tsum_coe_finset_eq_sum {α : Type*} (S : Finset α) (f : α → ℝ) :
    (∑' x : (S : Set α), f x.1) = ∑ x ∈ S, f x := by
  rw [tsum_fintype]
  exact Finset.sum_coe_sort S f

/-- For any semimeasure `μ` and finite prefix-free `Finset` `S`, `∑ x ∈ S, μ x ≤ μ []`. -/
theorem IsSemimeasure.sum_le_nil_of_isPrefixFree {μ : List Bool → ℝ} (hμ : IsSemimeasure μ)
    {S : Finset (List Bool)} (hS : InformationTheory.IsPrefixFree (S : Set (List Bool))) :
    (∑ x ∈ S, μ x) ≤ μ [] := by
  rw [← tsum_coe_finset_eq_sum]
  exact hμ.tsum_le_nil_of_isPrefixFree hS

/-- For any semimeasure `μ` and finite prefix-free `Finset` `S`, `∑ x ∈ S, μ x ≤ 1`. -/
theorem IsSemimeasure.sum_le_one_of_isPrefixFree {μ : List Bool → ℝ} (hμ : IsSemimeasure μ)
    {S : Finset (List Bool)} (hS : InformationTheory.IsPrefixFree (S : Set (List Bool))) :
    (∑ x ∈ S, μ x) ≤ 1 :=
  (hμ.sum_le_nil_of_isPrefixFree hS).trans hμ.nil_le_one

/-- For any monotone TM `M` and finite prefix-free `Finset` `S`,
`∑ x ∈ S, solomonoffSemimeasure M x ≤ 1`. -/
theorem sum_solomonoffSemimeasure_le_one_of_isPrefixFree (M : MonotoneTM)
    {S : Finset (List Bool)} (hS : InformationTheory.IsPrefixFree (S : Set (List Bool))) :
    (∑ x ∈ S, solomonoffSemimeasure M x) ≤ 1 :=
  (isSemimeasure_solomonoffSemimeasure M).sum_le_one_of_isPrefixFree hS

/-- For any mixture weight `η` and finite prefix-free `Finset` `S`,
`∑ x ∈ S, hsiPredictiveProb U η X x ≤ 1`. -/
theorem sum_hsiPredictiveProb_le_one_of_isPrefixFree (U : ℕ → MonotoneTM) {η : ℕ → ℝ}
    (hη : IsMixtureWeight η) (X : List (List Bool)) {S : Finset (List Bool)}
    (hS : InformationTheory.IsPrefixFree (S : Set (List Bool))) :
    (∑ x ∈ S, hsiPredictiveProb U η X x) ≤ 1 := by
  rw [← tsum_coe_finset_eq_sum]
  exact tsum_hsiPredictiveProb_le_one_of_isPrefixFree U hη X hS

/-- Finite-support expected next-sequence excess log-loss of HSI relative to $U_{j_0}$ on a
prefix-free `Finset` `S` after observing dataset `X`. -/
noncomputable def expectedNextExcessLogLoss (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (j₀ : ℕ)
    (S : Finset (List Bool)) (X : List (List Bool)) : ℝ :=
  ∑ x ∈ S, solomonoffSemimeasure (U j₀) x *
    (-Real.logb 2 (hsiPredictiveProb U η X x / solomonoffSemimeasure (U j₀) x))

/-- Definitional unfolding of `expectedNextExcessLogLoss`. -/
lemma expectedNextExcessLogLoss_def (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (j₀ : ℕ)
    (S : Finset (List Bool)) (X : List (List Bool)) :
    expectedNextExcessLogLoss U η j₀ S X =
      ∑ x ∈ S, solomonoffSemimeasure (U j₀) x *
        (-Real.logb 2 (hsiPredictiveProb U η X x / solomonoffSemimeasure (U j₀) x)) := rfl

/-- On a finite set `S : Finset (List Bool)`, `expectedNextExcessLogLoss` agrees with
`expectedNextExcessLogLossOn` on `(S : Set (List Bool))`. -/
theorem expectedNextExcessLogLoss_eq_on (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (j₀ : ℕ)
    (S : Finset (List Bool)) (X : List (List Bool)) :
    expectedNextExcessLogLoss U η j₀ S X =
      expectedNextExcessLogLossOn U η j₀ (S : Set (List Bool)) X := by
  rw [expectedNextExcessLogLoss_def, expectedNextExcessLogLossOn_def]
  exact (tsum_coe_finset_eq_sum S fun x ↦ solomonoffSemimeasure (U j₀) x *
    (-Real.logb 2 (hsiPredictiveProb U η X x / solomonoffSemimeasure (U j₀) x))).symm

/-- The `Finset` of all length-`n` datasets whose entries belong to `S : Finset (List Bool)`. -/
def wordsOver (S : Finset (List Bool)) : ℕ → Finset (List (List Bool))
  | 0 => {[]}
  | n + 1 => (wordsOver S n).biUnion fun X ↦ S.image fun x ↦ X ++ [x]

/-- Base case `wordsOver S 0 = {[]}`. -/
@[simp, grind =] lemma wordsOver_zero (S : Finset (List Bool)) : wordsOver S 0 = {[]} := rfl

/-- Recursive step for `wordsOver S (n + 1)`. -/
lemma wordsOver_succ (S : Finset (List Bool)) (n : ℕ) :
    wordsOver S (n + 1) = (wordsOver S n).biUnion fun X ↦ S.image fun x ↦ X ++ [x] := rfl

/-- Every sequence occurring in a dataset `X ∈ wordsOver S n` belongs to `S`. -/
lemma mem_of_mem_wordsOver {S : Finset (List Bool)} {n : ℕ} {X : List (List Bool)}
    (hX : X ∈ wordsOver S n) {x : List Bool} (hx : x ∈ X) : x ∈ S := by
  induction n generalizing X with
  | zero =>
    rw [wordsOver_zero, Finset.mem_singleton] at hX
    subst hX; exact absurd hx (by simp)
  | succ n ih =>
    rw [wordsOver_succ, Finset.mem_biUnion] at hX
    rcases hX with ⟨Y, hY, hXY⟩
    rw [Finset.mem_image] at hXY
    rcases hXY with ⟨y, hy, rfl⟩
    rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with hxY | rfl
    · exact ih hY hxY
    · exact hy

private lemma sum_wordsOver_eq_tsum_ofFn (S : Finset (List Bool)) (n : ℕ)
    (f : List (List Bool) → ℝ) :
    (∑ X ∈ wordsOver S n, f X) =
      ∑' X : Fin n → (S : Set (List Bool)), f (List.ofFn fun k ↦ (X k).1) := by
  induction n generalizing f with
  | zero =>
    rw [wordsOver_zero, Finset.sum_singleton, tsum_finZero]
    simp
  | succ n ih =>
    have hdisj : Set.PairwiseDisjoint (wordsOver S n : Set (List (List Bool)))
        (fun X ↦ S.image fun x ↦ X ++ [x]) := by
      intro X₁ _ X₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro Z hZ₁ hZ₂
      rw [Finset.mem_image] at hZ₁ hZ₂
      rcases hZ₁ with ⟨x₁, _, rfl⟩
      rcases hZ₂ with ⟨x₂, _, hEq⟩
      exact hne ((List.append_inj_left' hEq rfl).symm)
    rw [wordsOver_succ, Finset.sum_biUnion hdisj]
    have hinner : ∀ X ∈ wordsOver S n,
        (∑ Z ∈ S.image (fun x ↦ X ++ [x]), f Z) = ∑ x ∈ S, f (X ++ [x]) := fun X _ ↦
      Finset.sum_image fun _ _ _ _ hEq ↦ List.singleton_injective (List.append_cancel_left hEq)
    rw [Finset.sum_congr rfl hinner, ih (fun X ↦ ∑ x ∈ S, f (X ++ [x]))]
    rw [← (finSnocEquiv n).tsum_eq]
    have hprod_sum : Summable (fun p : (Fin n → (S : Set (List Bool))) × (S : Set (List Bool)) ↦
        f (List.ofFn fun k ↦ (finSnocEquiv n p k).1)) := (hasSum_fintype _).summable
    rw [hprod_sum.tsum_prod' (fun _ ↦ (hasSum_fintype _).summable)]
    refine tsum_congr fun X ↦ ?_
    rw [← tsum_coe_finset_eq_sum S (fun x ↦ f ((List.ofFn fun k ↦ (X k).1) ++ [x]))]
    refine tsum_congr fun x ↦ ?_
    rw [list_ofFn_finSnocEquiv]

/-- Finite-support expected next-sequence excess log-loss averaged over all datasets `X` of length
`n` drawn i.i.d. from $P_{U_{j_0}}$ on `S : Finset (List Bool)`. -/
noncomputable def datasetExpectedNextExcessLogLoss (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (j₀ : ℕ)
    (S : Finset (List Bool)) (n : ℕ) : ℝ :=
  ∑ X ∈ wordsOver S n, tmDatasetProb (U j₀) X * expectedNextExcessLogLoss U η j₀ S X

/-- Definitional unfolding of `datasetExpectedNextExcessLogLoss`. -/
lemma datasetExpectedNextExcessLogLoss_def (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (j₀ : ℕ)
    (S : Finset (List Bool)) (n : ℕ) :
    datasetExpectedNextExcessLogLoss U η j₀ S n =
      ∑ X ∈ wordsOver S n, tmDatasetProb (U j₀) X * expectedNextExcessLogLoss U η j₀ S X := rfl

/-- On a finite set `S : Finset (List Bool)`, `datasetExpectedNextExcessLogLoss` agrees with
`datasetExpectedNextExcessLogLossOn` on `(S : Set (List Bool))`. -/
theorem datasetExpectedNextExcessLogLoss_eq_on (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (j₀ : ℕ)
    (S : Finset (List Bool)) (n : ℕ) :
    datasetExpectedNextExcessLogLoss U η j₀ S n =
      datasetExpectedNextExcessLogLossOn U η j₀ (S : Set (List Bool)) n := by
  rw [datasetExpectedNextExcessLogLoss_def, sum_wordsOver_eq_tsum_ofFn,
    datasetExpectedNextExcessLogLossOn_def]
  refine tsum_congr fun X ↦ ?_
  rw [expectedNextExcessLogLoss_eq_on]

/-- Nonnegativity of `expectedNextExcessLogLoss` on any finite prefix-free support `S` with
`∑ x ∈ S, P_{U_{j₀}}(x) = 1` and `0 < tmDatasetProb (U j₀) X`. -/
theorem expectedNextExcessLogLoss_nonneg {U : ℕ → MonotoneTM} {η : ℕ → ℝ} (hη : IsMixtureWeight η)
    {j₀ : ℕ} {S : Finset (List Bool)} (hS : InformationTheory.IsPrefixFree (S : Set (List Bool)))
    (hsum : (∑ x ∈ S, solomonoffSemimeasure (U j₀) x) = 1) {X : List (List Bool)}
    (hXpos : 0 < tmDatasetProb (U j₀) X) :
    0 ≤ expectedNextExcessLogLoss U η j₀ S X := by
  rw [expectedNextExcessLogLoss_eq_on]
  exact expectedNextExcessLogLossOn_nonneg hη hS
    ((tsum_coe_finset_eq_sum S (solomonoffSemimeasure (U j₀))).trans hsum) hXpos

/-- Nonnegativity of `datasetExpectedNextExcessLogLoss` for every dataset size `n`. -/
theorem datasetExpectedNextExcessLogLoss_nonneg {U : ℕ → MonotoneTM} {η : ℕ → ℝ}
    (hη : IsMixtureWeight η) {j₀ : ℕ} {S : Finset (List Bool)}
    (hS : InformationTheory.IsPrefixFree (S : Set (List Bool)))
    (hsum : (∑ x ∈ S, solomonoffSemimeasure (U j₀) x) = 1) (n : ℕ) :
    0 ≤ datasetExpectedNextExcessLogLoss U η j₀ S n := by
  rw [datasetExpectedNextExcessLogLoss_eq_on]
  exact datasetExpectedNextExcessLogLossOn_nonneg hη hS
    ((tsum_coe_finset_eq_sum S (solomonoffSemimeasure (U j₀))).trans hsum) n

/-- Cumulative expected excess log-loss bound on a finite prefix-free support `S`. -/
theorem sum_datasetExpectedNextExcessLogLoss_le {U : ℕ → MonotoneTM} {η : ℕ → ℝ}
    (hη : IsMixtureWeight η) {j₀ : ℕ} {S : Finset (List Bool)}
    (hS : InformationTheory.IsPrefixFree (S : Set (List Bool)))
    (hsum : (∑ x ∈ S, solomonoffSemimeasure (U j₀) x) = 1) (N : ℕ) :
    (∑ n ∈ Finset.range N, datasetExpectedNextExcessLogLoss U η j₀ S n) ≤
      -Real.logb 2 (η j₀) := by
  simp_rw [datasetExpectedNextExcessLogLoss_eq_on]
  exact sum_datasetExpectedNextExcessLogLossOn_le hη hS
    ((tsum_coe_finset_eq_sum S (solomonoffSemimeasure (U j₀))).trans hsum) N

/-- **Equation 9 (`\label{eq:hsi-convergence}`, finite prefix-free support specialization)**:
expected next-sequence excess log-loss converges to `0` as the dataset size `n → ∞`. -/
theorem tendsto_datasetExpectedNextExcessLogLoss_zero {U : ℕ → MonotoneTM} {η : ℕ → ℝ}
    (hη : IsMixtureWeight η) {j₀ : ℕ} {S : Finset (List Bool)}
    (hS : InformationTheory.IsPrefixFree (S : Set (List Bool)))
    (hsum : (∑ x ∈ S, solomonoffSemimeasure (U j₀) x) = 1) :
    Filter.Tendsto (datasetExpectedNextExcessLogLoss U η j₀ S) Filter.atTop (nhds 0) := by
  have hEq : datasetExpectedNextExcessLogLoss U η j₀ S =
      datasetExpectedNextExcessLogLossOn U η j₀ (S : Set (List Bool)) :=
    funext (datasetExpectedNextExcessLogLoss_eq_on U η j₀ S)
  rw [hEq]
  exact tendsto_datasetExpectedNextExcessLogLossOn_zero hη hS
    ((tsum_coe_finset_eq_sum S (solomonoffSemimeasure (U j₀))).trans hsum)

/-- The two-element prefix-free alphabet `{[false], [true]}` of 1-bit binary strings. -/
def bitSingletonFinset : Finset (List Bool) :=
  {[false], [true]}

/-- Definitional unfolding of `bitSingletonFinset`. -/
lemma bitSingletonFinset_def : bitSingletonFinset = {[false], [true]} := rfl

/-- `bitSingletonFinset` is prefix-free. -/
theorem isPrefixFree_bitSingletonFinset :
    InformationTheory.IsPrefixFree (bitSingletonFinset : Set (List Bool)) := by
  intro x hx y hy hpre
  simp only [bitSingletonFinset_def, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    first | rfl | exact absurd hpre (by decide)

/-- Concrete finite-support non-vacuity witness for Equation 9: on `enumMonotoneTM` with
`geomWeight`, an index `j₀` coding `identityTM` satisfies all hypotheses of
`tendsto_datasetExpectedNextExcessLogLoss_zero` on `bitSingletonFinset`. -/
theorem exists_identityTM_tendsto_datasetExpectedNextExcessLogLoss_zero :
    ∃ j₀ : ℕ, (enumMonotoneTM j₀).CodingEquiv identityTM ∧
      (∑ x ∈ bitSingletonFinset, solomonoffSemimeasure (enumMonotoneTM j₀) x) = 1 ∧
      Filter.Tendsto
        (datasetExpectedNextExcessLogLoss enumMonotoneTM geomWeight j₀ bitSingletonFinset)
        Filter.atTop (nhds 0) := by
  obtain ⟨j₀, hj₀⟩ := exists_enumMonotoneTM_codingEquiv identityTM
  have hsum : (∑ x ∈ bitSingletonFinset, solomonoffSemimeasure (enumMonotoneTM j₀) x) = 1 := by
    rw [bitSingletonFinset_def, Finset.sum_pair (by decide),
      solomonoffSemimeasure_eq_of_codingEquiv hj₀, solomonoffSemimeasure_identityTM,
      solomonoffSemimeasure_identityTM]
    norm_num
  exact ⟨j₀, hj₀, hsum,
    tendsto_datasetExpectedNextExcessLogLoss_zero isMixtureWeight_geomWeight
      isPrefixFree_bitSingletonFinset hsum⟩

end Papers.arxiv_2608_01005
