module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikael Møller Høgsgaard,
   Patrick Rebeschini, and Tobias Wegel, "Aggregation with Exponential Weights
   is Optimal in Expectation", arXiv:2607.02247 (v1),
   https://arxiv.org/abs/2607.02247. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_02247/README.md. -/

public import Papers.arxiv_2607_02247.Tilting

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Minimax-Rate Optimality of Aggregation with Exponential Weights in Expectation

This module formalizes the average leave-one-out stability bounds, exchangeability expectation
identities, and minimax-rate optimal excess-risk guarantees in expectation for aggregation with
exponential weights (AEW) from `arXiv:2607.02247v1`
(`EW_main.tex`):

1. **Deterministic leave-one-out inequalities**:
   combining the leave-one-out exponential-tilting representation of the AEW estimator with the
   general and squared-loss tilting inequalities and the finite Gibbs variational inequality yields
   deterministic sample-wise bounds on the average leave-one-out loss
   (`Papers.arxiv_2607_02247.aew_leave_one_out_le`,
   `Papers.arxiv_2607_02247.aew_sqLoss_leave_one_out_le_of_nonneg`,
   `Papers.arxiv_2607_02247.aew_sqLoss_leave_one_out_le`).
2. **Exchangeability and leave-one-out expectation identities**:
   by i.i.d. product symmetry of `sampleLaw`, the expected population risk of
   the $n$-sample AEW estimator coincides with the $(n + 1)$-sample expectation of the $i$-th
   leave-one-out loss for every coordinate $i$, and hence with the $(n + 1)$-sample expectation of
   the empirical average leave-one-out loss
   (`Papers.arxiv_2607_02247.integral_expectedRisk_aewEstimator_eq_removeNth`,
   `Papers.arxiv_2607_02247.integral_expectedRisk_aewEstimator_eq_avg_removeNth`).
3. **Minimax-rate optimality of AEW in expectation**:
   integrating the deterministic leave-one-out inequality over `sampleLaw P (n + 1)` yields the
   distribution-free excess-risk bound $T \log M / (n + 1)$ without any Bernstein condition, under
   $(L^2 / T)\exp(B / T) \le \mu / 2$ for general bounded, Lipschitz, strongly convex losses
   (`aew_expected_risk_le`), under $T \ge 4 b^2$ for squared loss on $[0, b]$
   (`Papers.arxiv_2607_02247.aew_sqLoss_expected_risk_le_of_nonneg`,
   `Papers.arxiv_2607_02247.aew_sqLoss_expected_risk_le`), and with excess risk $4 \log M / (n + 1)$
   at $T = 4$ for squared loss on $[0, 1]$
   (`Papers.arxiv_2607_02247.aew_sqLoss_unit_expected_risk_le_four`).
4. **Intended-domain joint satisfiability benchmark**:
   `exists_nontrivial_aew_intended_domain` constructs a non-Dirac probability
   distribution on $\mathbb{R} \times [0, 1]$ and an injective dictionary of three non-constant
   measurable $[0, 1]$-valued predictors with distinct population risks satisfying both the general
   and squared-loss temperature regimes and the expected excess-risk bound simultaneously.

## Main declarations

- `Papers.arxiv_2607_02247.aew_leave_one_out_le`: deterministic leave-one-out bound for bounded,
  Lipschitz, strongly convex losses under $(L^2 / T)\exp(B / T) \le \mu / 2$.
- `Papers.arxiv_2607_02247.aew_sqLoss_leave_one_out_le_of_nonneg`,
  `aew_sqLoss_leave_one_out_le`: sharpened deterministic leave-one-out bounds
  for squared loss on $[0, b]$ under $T \ge 4 b^2$.
- `Papers.arxiv_2607_02247.integral_expectedRisk_aewEstimator_eq_removeNth`,
  `Papers.arxiv_2607_02247.integral_expectedRisk_aewEstimator_eq_avg_removeNth`: coordinatewise and
  averaged leave-one-out expectation identities under `sampleLaw`.
- `Papers.arxiv_2607_02247.aew_expected_risk_le`: expected excess-risk bound $T \log M / (n + 1)$
  for general admissible losses.
- `Papers.arxiv_2607_02247.aew_sqLoss_expected_risk_le_of_nonneg`,
  `Papers.arxiv_2607_02247.aew_sqLoss_expected_risk_le`,
  `Papers.arxiv_2607_02247.aew_sqLoss_unit_expected_risk_le_four`: expected excess-risk bounds for
  squared loss on $[0, b]$ and $[0, 1]$.
- `Papers.arxiv_2607_02247.exists_nontrivial_aew_intended_domain`: non-degenerate intended-domain
  joint satisfiability witness on $\mathbb{R} \times [0, 1]$.

## Source correspondence

- Section 1 & Section 2 (`EW_main.tex`, `\label{thm:EW-optimality-expectation}`, lines 79–95 and
  156–169):
  - General-loss and squared-loss optimality of AEW in expectation (lines 79–87, 163–169):
    `Papers.arxiv_2607_02247.aew_expected_risk_le`,
    `Papers.arxiv_2607_02247.aew_sqLoss_expected_risk_le`,
    `Papers.arxiv_2607_02247.aew_sqLoss_expected_risk_le_of_nonneg`.
  - Unit-interval squared-loss specialization at $T = 4$ (line 91):
    `Papers.arxiv_2607_02247.aew_sqLoss_unit_expected_risk_le_four`.
- Section 2 & Section 2.1 (`EW_main.tex`, `\label{prop:leave-one-out}`,
  `\label{eqn:leave-one-out}`, lines 142–162 and 206–230):
  - Deterministic leave-one-out stability inequality (`\label{prop:leave-one-out}`,
    `\label{eqn:leave-one-out}`, lines 147–155, 206–230):
    `Papers.arxiv_2607_02247.aew_leave_one_out_le`,
    `Papers.arxiv_2607_02247.aew_sqLoss_leave_one_out_le`,
    `Papers.arxiv_2607_02247.aew_sqLoss_leave_one_out_le_of_nonneg`.
  - Exchangeability and leave-one-out risk identities (lines 156–162):
    `Papers.arxiv_2607_02247.integral_expectedRisk_aewEstimator_eq_removeNth`,
    `Papers.arxiv_2607_02247.integral_expectedRisk_aewEstimator_eq_avg_removeNth`.
-/

public section

namespace Papers.arxiv_2607_02247

open MeasureTheory

/-! ### 1. Deterministic leave-one-out inequalities -/

private lemma aew_leave_one_out_le_of_pointwise {X : Type*} {Y : Set ℝ} {ℓ : ℝ → ℝ → ℝ}
    {M n : ℕ} (hM : 1 ≤ M) {T : ℝ} (hT : 0 < T) {f : Fin M → X → ℝ}
    (z : Fin (n + 1) → X × ↥Y)
    (hstep : ∀ i : Fin (n + 1),
      ℓ (aewEstimator ℓ T f (i.removeNth z) (z i).1) (z i).2 ≤
        ∑ j : Fin M, aewWeight ℓ T f z j * ℓ (f j (z i).1) (z i).2) :
    ((n + 1 : ℕ) : ℝ)⁻¹ *
        ∑ i : Fin (n + 1), ℓ (aewEstimator ℓ T f (i.removeNth z) (z i).1) (z i).2 ≤
      (Finset.univ : Finset (Fin M)).inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩
          (fun j ↦ empiricalRisk ℓ (f j) z) +
        T * Real.log M / ((n : ℝ) + 1) := by
  have hu : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  have hsum_le :
      ∑ i : Fin (n + 1), ℓ (aewEstimator ℓ T f (i.removeNth z) (z i).1) (z i).2 ≤
        (Finset.univ : Finset (Fin M)).inf' hu
            (fun j ↦ ∑ i : Fin (n + 1), ℓ (f j (z i).1) (z i).2) +
          T * Real.log M := by
    calc
      ∑ i : Fin (n + 1), ℓ (aewEstimator ℓ T f (i.removeNth z) (z i).1) (z i).2
        ≤ ∑ i : Fin (n + 1), ∑ j : Fin M, aewWeight ℓ T f z j * ℓ (f j (z i).1) (z i).2 :=
          Finset.sum_le_sum fun i _ ↦ hstep i
      _ = ∑ j : Fin M, ∑ i : Fin (n + 1), aewWeight ℓ T f z j * ℓ (f j (z i).1) (z i).2 :=
          Finset.sum_comm
      _ = ∑ j : Fin M, aewWeight ℓ T f z j * ∑ i : Fin (n + 1), ℓ (f j (z i).1) (z i).2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.mul_sum]
      _ ≤ (Finset.univ : Finset (Fin M)).inf' hu
              (fun j ↦ ∑ i : Fin (n + 1), ℓ (f j (z i).1) (z i).2) +
            T * Real.log M :=
          sum_aewWeight_mul_sum_loss_le hM ℓ hT f z
  have hinv_nonneg : 0 ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg (n + 1))
  have hinf_scale :
      ((n + 1 : ℕ) : ℝ)⁻¹ *
          (Finset.univ : Finset (Fin M)).inf' hu
            (fun j ↦ ∑ i : Fin (n + 1), ℓ (f j (z i).1) (z i).2) ≤
        (Finset.univ : Finset (Fin M)).inf' hu (fun j ↦ empiricalRisk ℓ (f j) z) := by
    refine Finset.le_inf' hu _ fun j hj ↦ ?_
    rw [empiricalRisk_apply]
    exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ hj) hinv_nonneg
  have hlog : ((n + 1 : ℕ) : ℝ)⁻¹ * (T * Real.log M) = T * Real.log M / ((n : ℝ) + 1) := by
    rw [Nat.cast_add_one, inv_mul_eq_div]
  calc
    ((n + 1 : ℕ) : ℝ)⁻¹ *
        ∑ i : Fin (n + 1), ℓ (aewEstimator ℓ T f (i.removeNth z) (z i).1) (z i).2
      ≤ ((n + 1 : ℕ) : ℝ)⁻¹ *
          ((Finset.univ : Finset (Fin M)).inf' hu
              (fun j ↦ ∑ i : Fin (n + 1), ℓ (f j (z i).1) (z i).2) +
            T * Real.log M) :=
        mul_le_mul_of_nonneg_left hsum_le hinv_nonneg
    _ = ((n + 1 : ℕ) : ℝ)⁻¹ *
          (Finset.univ : Finset (Fin M)).inf' hu
            (fun j ↦ ∑ i : Fin (n + 1), ℓ (f j (z i).1) (z i).2) +
        T * Real.log M / ((n : ℝ) + 1) := by
        rw [mul_add, hlog]
    _ ≤ (Finset.univ : Finset (Fin M)).inf' hu (fun j ↦ empiricalRisk ℓ (f j) z) +
          T * Real.log M / ((n : ℝ) + 1) := by
        linarith [hinf_scale]

/-- Deterministic leave-one-out inequality for aggregation with exponential weights: if `ℓ`
satisfies `IsBoundedLipStrongConvexLoss Y B L μ ℓ`, `1 ≤ M`, `T > 0` satisfies
`(L ^ 2 / T) * exp (B / T) ≤ μ / 2`, and every dictionary predictor `f k` takes values in `Y`,
then on any deterministic sample `z : Fin (n + 1) → X × ↥Y` the empirical average leave-one-out
loss of `aewEstimator ℓ T f` is at most the minimum empirical risk over `f` plus
`T * log M / (n + 1)`. -/
theorem aew_leave_one_out_le {X : Type*} {Y : Set ℝ} {B L μ : ℝ} {ℓ : ℝ → ℝ → ℝ}
    (hℓ : IsBoundedLipStrongConvexLoss Y B L μ ℓ) {M n : ℕ} (hM : 1 ≤ M)
    {T : ℝ} (hT : 0 < T) (hcond : L ^ 2 / T * Real.exp (B / T) ≤ μ / 2)
    {f : Fin M → X → ℝ} (hfY : ∀ k x, f k x ∈ Y) (z : Fin (n + 1) → X × ↥Y) :
    ((n + 1 : ℕ) : ℝ)⁻¹ *
        ∑ i : Fin (n + 1), ℓ (aewEstimator ℓ T f (i.removeNth z) (z i).1) (z i).2 ≤
      (Finset.univ : Finset (Fin M)).inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩
          (fun j ↦ empiricalRisk ℓ (f j) z) +
        T * Real.log M / ((n : ℝ) + 1) := by
  refine aew_leave_one_out_le_of_pointwise hM hT z fun i ↦ ?_
  rw [aewEstimator_removeNth_eq_sum_tiltedWeight]
  exact tiltedWeight_loss_le hℓ (isSimplexWeightOn_aewWeight hM ℓ T f z)
    (fun j ↦ hfY j (z i).1) (z i).2.2 hT hcond

/-- Deterministic leave-one-out inequality for squared loss on `[0, b]` with `b ≥ 0`: whenever
`0 ≤ b`, `1 ≤ M`, `0 < T`, `4 * b ^ 2 ≤ T`, and every `f k` maps `X` into `[0, b]`, the empirical
average leave-one-out squared loss on `z : Fin (n + 1) → X × ↥(Set.Icc 0 b)` is at most the
minimum empirical risk over `f` plus `T * log M / (n + 1)`. -/
theorem aew_sqLoss_leave_one_out_le_of_nonneg {X : Type*} {b : ℝ} (hb : 0 ≤ b) {M n : ℕ}
    (hM : 1 ≤ M) {T : ℝ} (hT_pos : 0 < T) (hT : 4 * b ^ 2 ≤ T) {f : Fin M → X → ℝ}
    (hfY : ∀ k x, f k x ∈ Set.Icc 0 b) (z : Fin (n + 1) → X × ↥(Set.Icc 0 b)) :
    ((n + 1 : ℕ) : ℝ)⁻¹ *
        ∑ i : Fin (n + 1),
          sqLoss (aewEstimator sqLoss T f (i.removeNth z) (z i).1) (z i).2 ≤
      (Finset.univ : Finset (Fin M)).inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩
          (fun j ↦ empiricalRisk sqLoss (f j) z) +
        T * Real.log M / ((n : ℝ) + 1) := by
  refine aew_leave_one_out_le_of_pointwise hM hT_pos z fun i ↦ ?_
  rw [aewEstimator_removeNth_eq_sum_tiltedWeight]
  exact tiltedWeight_sqLoss_le_of_nonneg hb (isSimplexWeightOn_aewWeight hM sqLoss T f z)
    (fun j ↦ hfY j (z i).1) (z i).2.2 hT_pos hT

/-- Deterministic leave-one-out inequality for squared loss on `[0, b]` with `b > 0`: whenever
`0 < b`, `1 ≤ M`, `4 * b ^ 2 ≤ T`, and every `f k` maps `X` into `[0, b]`, the empirical average
leave-one-out squared loss on `z : Fin (n + 1) → X × ↥(Set.Icc 0 b)` is at most the minimum
empirical risk over `f` plus `T * log M / (n + 1)`. -/
theorem aew_sqLoss_leave_one_out_le {X : Type*} {b : ℝ} (hb : 0 < b) {M n : ℕ} (hM : 1 ≤ M)
    {T : ℝ} (hT : 4 * b ^ 2 ≤ T) {f : Fin M → X → ℝ}
    (hfY : ∀ k x, f k x ∈ Set.Icc 0 b) (z : Fin (n + 1) → X × ↥(Set.Icc 0 b)) :
    ((n + 1 : ℕ) : ℝ)⁻¹ *
        ∑ i : Fin (n + 1),
          sqLoss (aewEstimator sqLoss T f (i.removeNth z) (z i).1) (z i).2 ≤
      (Finset.univ : Finset (Fin M)).inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩
          (fun j ↦ empiricalRisk sqLoss (f j) z) +
        T * Real.log M / ((n : ℝ) + 1) :=
  aew_sqLoss_leave_one_out_le_of_nonneg hb.le hM ((by positivity : 0 < 4 * b ^ 2).trans_le hT)
    hT hfY z

/-! ### 2. Exchangeability and leave-one-out expectation identities -/

private lemma measurable_loss_aewEstimator_prod {X : Type*} [MeasurableSpace X] {Y : Set ℝ}
    {M n : ℕ} {ℓ : ℝ → ℝ → ℝ} (hℓ_meas : Measurable fun p : ↥Y × ↥Y ↦ ℓ p.1 p.2)
    (hY : Convex ℝ Y) (hM : 1 ≤ M) (T : ℝ) {f : Fin M → X → ℝ}
    (hf : ∀ k, Measurable (f k)) (hfY : ∀ k x, f k x ∈ Y) :
    Measurable
      (fun q : (X × ↥Y) × (Fin n → X × ↥Y) ↦ ℓ (aewEstimator ℓ T f q.2 q.1.1) (q.1.2 : ℝ)) := by
  have harg : Measurable (fun q : (X × ↥Y) × (Fin n → X × ↥Y) ↦ (q.2, q.1.1)) :=
    measurable_snd.prodMk measurable_fst.fst
  have hm_est : Measurable (fun q : (X × ↥Y) × (Fin n → X × ↥Y) ↦
      (⟨aewEstimator ℓ T f q.2 q.1.1, aewEstimator_mem hY hM ℓ T hfY q.2 q.1.1⟩ : ↥Y)) :=
    ((measurable_aewEstimator_uncurry hℓ_meas T hf hfY).comp harg).subtype_mk
  exact hℓ_meas.comp (hm_est.prodMk measurable_fst.snd)

private lemma integrable_loss_aewEstimator_prod {X : Type*} [MeasurableSpace X] {Y : Set ℝ}
    (P : Measure (X × ↥Y)) [IsProbabilityMeasure P] {M n : ℕ} {B : ℝ}
    {ℓ : ℝ → ℝ → ℝ} (hℓ_meas : Measurable fun p : ↥Y × ↥Y ↦ ℓ p.1 p.2)
    (hnonneg : ∀ ⦃yhat y : ℝ⦄, yhat ∈ Y → y ∈ Y → 0 ≤ ℓ yhat y)
    (hle : ∀ ⦃yhat y : ℝ⦄, yhat ∈ Y → y ∈ Y → ℓ yhat y ≤ B)
    (hY : Convex ℝ Y) (hM : 1 ≤ M) (T : ℝ) {f : Fin M → X → ℝ}
    (hf : ∀ k, Measurable (f k)) (hfY : ∀ k x, f k x ∈ Y) :
    Integrable
      (fun q : (X × ↥Y) × (Fin n → X × ↥Y) ↦ ℓ (aewEstimator ℓ T f q.2 q.1.1) (q.1.2 : ℝ))
      (P.prod (sampleLaw P n)) := by
  have hm := measurable_loss_aewEstimator_prod (n := n) hℓ_meas hY hM T hf hfY
  refine Integrable.of_bound hm.aestronglyMeasurable B (Filter.Eventually.of_forall fun q ↦ ?_)
  have hmem : aewEstimator ℓ T f q.2 q.1.1 ∈ Y := aewEstimator_mem hY hM ℓ T hfY q.2 q.1.1
  rw [Real.norm_of_nonneg (hnonneg hmem q.1.2.2)]
  exact hle hmem q.1.2.2

private lemma integrable_loss_aewEstimator_removeNth {X : Type*} [MeasurableSpace X] {Y : Set ℝ}
    (P : Measure (X × ↥Y)) [IsProbabilityMeasure P] {M n : ℕ} {B : ℝ}
    {ℓ : ℝ → ℝ → ℝ} (hℓ_meas : Measurable fun p : ↥Y × ↥Y ↦ ℓ p.1 p.2)
    (hnonneg : ∀ ⦃yhat y : ℝ⦄, yhat ∈ Y → y ∈ Y → 0 ≤ ℓ yhat y)
    (hle : ∀ ⦃yhat y : ℝ⦄, yhat ∈ Y → y ∈ Y → ℓ yhat y ≤ B)
    (hY : Convex ℝ Y) (hM : 1 ≤ M) (T : ℝ) {f : Fin M → X → ℝ}
    (hf : ∀ k, Measurable (f k)) (hfY : ∀ k x, f k x ∈ Y) (i : Fin (n + 1)) :
    Integrable
      (fun S' : Fin (n + 1) → X × ↥Y ↦
        ℓ (aewEstimator ℓ T f (i.removeNth S') (S' i).1) (S' i).2)
      (sampleLaw P (n + 1)) := by
  have hm_rem : Measurable (fun S' : Fin (n + 1) → X × ↥Y ↦ i.removeNth S') :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i.succAbove j)
  have hm_est : Measurable (fun S' : Fin (n + 1) → X × ↥Y ↦
      (⟨aewEstimator ℓ T f (i.removeNth S') (S' i).1,
        aewEstimator_mem hY hM ℓ T hfY (i.removeNth S') (S' i).1⟩ : ↥Y)) :=
    ((measurable_aewEstimator_uncurry hℓ_meas T hf hfY).comp
      (hm_rem.prodMk (measurable_pi_apply i).fst)).subtype_mk
  have hm : Measurable (fun S' : Fin (n + 1) → X × ↥Y ↦
      ℓ (aewEstimator ℓ T f (i.removeNth S') (S' i).1) (S' i).2) :=
    hℓ_meas.comp (hm_est.prodMk (measurable_pi_apply i).snd)
  refine Integrable.of_bound hm.aestronglyMeasurable B (Filter.Eventually.of_forall fun S' ↦ ?_)
  have hmem : aewEstimator ℓ T f (i.removeNth S') (S' i).1 ∈ Y :=
    aewEstimator_mem hY hM ℓ T hfY (i.removeNth S') (S' i).1
  rw [Real.norm_of_nonneg (hnonneg hmem (S' i).2.2)]
  exact hle hmem (S' i).2.2

/-- Coordinatewise leave-one-out expectation identity: under an i.i.d. product law `sampleLaw P`,
for any bounded nonnegative measurable loss `ℓ` on a convex domain `Y`, nonempty dictionary of
measurable `Y`-valued predictors `f`, and coordinate `i : Fin (n + 1)`, the expected population
risk of `aewEstimator ℓ T f` on `n` samples equals the `(n + 1)`-sample expectation of the loss on
`S' i` of the estimator trained on `i.removeNth S'`. -/
theorem integral_expectedRisk_aewEstimator_eq_removeNth {X : Type*} [MeasurableSpace X]
    {Y : Set ℝ} (P : Measure (X × ↥Y)) [IsProbabilityMeasure P] {M n : ℕ} {B : ℝ}
    {ℓ : ℝ → ℝ → ℝ} (hℓ_meas : Measurable fun p : ↥Y × ↥Y ↦ ℓ p.1 p.2)
    (hnonneg : ∀ ⦃yhat y : ℝ⦄, yhat ∈ Y → y ∈ Y → 0 ≤ ℓ yhat y)
    (hle : ∀ ⦃yhat y : ℝ⦄, yhat ∈ Y → y ∈ Y → ℓ yhat y ≤ B)
    (hY : Convex ℝ Y) (hM : 1 ≤ M) (T : ℝ) {f : Fin M → X → ℝ}
    (hf : ∀ k, Measurable (f k)) (hfY : ∀ k x, f k x ∈ Y) (i : Fin (n + 1)) :
    ∫ S, expectedRisk P ℓ (aewEstimator ℓ T f S) ∂sampleLaw P n =
      ∫ S', ℓ (aewEstimator ℓ T f (i.removeNth S') (S' i).1) (S' i).2 ∂sampleLaw P (n + 1) := by
  let g : (X × ↥Y) × (Fin n → X × ↥Y) → ℝ :=
    fun q ↦ ℓ (aewEstimator ℓ T f q.2 q.1.1) (q.1.2 : ℝ)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ X × ↥Y) i
  have hmp : MeasurePreserving e (sampleLaw P (n + 1)) (P.prod (sampleLaw P n)) := by
    simpa only [sampleLaw_eq_pi] using
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ P) i
  have hint : Integrable g (P.prod (sampleLaw P n)) :=
    integrable_loss_aewEstimator_prod P hℓ_meas hnonneg hle hY hM T hf hfY
  have hcomp :
      ∫ S', g (e S') ∂sampleLaw P (n + 1) = ∫ q, g q ∂P.prod (sampleLaw P n) :=
    hmp.integral_comp' g
  have hfub :
      ∫ q, g q ∂P.prod (sampleLaw P n) =
        ∫ S, expectedRisk P ℓ (aewEstimator ℓ T f S) ∂sampleLaw P n := by
    simpa only [g, expectedRisk_apply] using integral_prod_symm g hint
  exact (hcomp.trans hfub).symm

/-- Averaged leave-one-out expectation identity: under an i.i.d. product law `sampleLaw P`, the
expected population risk of `aewEstimator ℓ T f` on `n` samples equals the `(n + 1)`-sample
expectation of the empirical average of the `n + 1` leave-one-out losses. -/
theorem integral_expectedRisk_aewEstimator_eq_avg_removeNth {X : Type*} [MeasurableSpace X]
    {Y : Set ℝ} (P : Measure (X × ↥Y)) [IsProbabilityMeasure P] {M : ℕ} (n : ℕ) {B : ℝ}
    {ℓ : ℝ → ℝ → ℝ} (hℓ_meas : Measurable fun p : ↥Y × ↥Y ↦ ℓ p.1 p.2)
    (hnonneg : ∀ ⦃yhat y : ℝ⦄, yhat ∈ Y → y ∈ Y → 0 ≤ ℓ yhat y)
    (hle : ∀ ⦃yhat y : ℝ⦄, yhat ∈ Y → y ∈ Y → ℓ yhat y ≤ B)
    (hY : Convex ℝ Y) (hM : 1 ≤ M) (T : ℝ) {f : Fin M → X → ℝ}
    (hf : ∀ k, Measurable (f k)) (hfY : ∀ k x, f k x ∈ Y) :
    ∫ S, expectedRisk P ℓ (aewEstimator ℓ T f S) ∂sampleLaw P n =
      ∫ S', ((n + 1 : ℕ) : ℝ)⁻¹ *
        ∑ i : Fin (n + 1), ℓ (aewEstimator ℓ T f (i.removeNth S') (S' i).1) (S' i).2
        ∂sampleLaw P (n + 1) := by
  have hint_i (i : Fin (n + 1)) :
      Integrable
        (fun S' : Fin (n + 1) → X × ↥Y ↦
          ℓ (aewEstimator ℓ T f (i.removeNth S') (S' i).1) (S' i).2)
        (sampleLaw P (n + 1)) :=
    integrable_loss_aewEstimator_removeNth P hℓ_meas hnonneg hle hY hM T hf hfY i
  have hN_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
  have hcongr :
      (∑ i : Fin (n + 1),
          ∫ S', ℓ (aewEstimator ℓ T f (i.removeNth S') (S' i).1) (S' i).2 ∂sampleLaw P (n + 1)) =
        ∑ _i : Fin (n + 1), ∫ S, expectedRisk P ℓ (aewEstimator ℓ T f S) ∂sampleLaw P n :=
    Finset.sum_congr rfl fun i _ ↦
      (integral_expectedRisk_aewEstimator_eq_removeNth P hℓ_meas hnonneg hle hY hM T hf hfY i).symm
  rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ hN_ne]

/-! ### 3. Minimax-rate optimality of AEW in expectation -/

private lemma integrable_empiricalRisk_of_mem {X : Type*} [MeasurableSpace X] {Y : Set ℝ}
    (P : Measure (X × ↥Y)) [IsProbabilityMeasure P] {n : ℕ} {B : ℝ} {ℓ : ℝ → ℝ → ℝ}
    (hℓ_meas : Measurable fun p : ↥Y × ↥Y ↦ ℓ p.1 p.2)
    (hnonneg : ∀ ⦃yhat y : ℝ⦄, yhat ∈ Y → y ∈ Y → 0 ≤ ℓ yhat y)
    (hle : ∀ ⦃yhat y : ℝ⦄, yhat ∈ Y → y ∈ Y → ℓ yhat y ≤ B)
    {g : X → ℝ} (hg : Measurable g) (hgY : ∀ x, g x ∈ Y) :
    Integrable (empiricalRisk ℓ g : (Fin (n + 1) → X × ↥Y) → ℝ) (sampleLaw P (n + 1)) := by
  have hm := measurable_empiricalRisk (n := n + 1) hℓ_meas hg hgY
  refine Integrable.of_bound hm.aestronglyMeasurable (max 0 B)
    (Filter.Eventually.of_forall fun S' ↦ ?_)
  have h0 : 0 ≤ empiricalRisk ℓ g S' :=
    empiricalRisk_nonneg (fun x y hy ↦ hnonneg (hgY x) hy) S'
  rw [Real.norm_of_nonneg h0, empiricalRisk_apply]
  have hsum_le :
      ∑ i : Fin (n + 1), ℓ (g (S' i).1) (S' i).2 ≤ ((n + 1 : ℕ) : ℝ) * max 0 B := by
    calc
      ∑ i : Fin (n + 1), ℓ (g (S' i).1) (S' i).2
        ≤ ∑ _i : Fin (n + 1), max 0 B :=
          Finset.sum_le_sum fun i _ ↦ (hle (hgY (S' i).1) (S' i).2.2).trans (le_max_right 0 B)
      _ = ((n + 1 : ℕ) : ℝ) * max 0 B := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hN_nonneg : 0 ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg (n + 1))
  calc
    ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), ℓ (g (S' i).1) (S' i).2
      ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * (((n + 1 : ℕ) : ℝ) * max 0 B) :=
        mul_le_mul_of_nonneg_left hsum_le hN_nonneg
    _ = max 0 B := inv_mul_cancel_left₀ hN_ne (max 0 B)

private lemma integral_empiricalRisk_eq_expectedRisk {X : Type*} [MeasurableSpace X] {Y : Set ℝ}
    (P : Measure (X × ↥Y)) [IsProbabilityMeasure P] {n : ℕ} {B : ℝ} {ℓ : ℝ → ℝ → ℝ}
    (hℓ_meas : Measurable fun p : ↥Y × ↥Y ↦ ℓ p.1 p.2)
    (hnonneg : ∀ ⦃yhat y : ℝ⦄, yhat ∈ Y → y ∈ Y → 0 ≤ ℓ yhat y)
    (hle : ∀ ⦃yhat y : ℝ⦄, yhat ∈ Y → y ∈ Y → ℓ yhat y ≤ B)
    {g : X → ℝ} (hg : Measurable g) (hgY : ∀ x, g x ∈ Y) :
    ∫ S', empiricalRisk ℓ g S' ∂sampleLaw P (n + 1) = expectedRisk P ℓ g := by
  let h : X × ↥Y → ℝ := fun z ↦ ℓ (g z.1) (z.2 : ℝ)
  have hh_int : Integrable h P := integrable_loss_of_mem P hℓ_meas hnonneg hle hg hgY
  have hmp (i : Fin (n + 1)) :
      MeasurePreserving (Function.eval i) (sampleLaw P (n + 1)) P := by
    simpa only [sampleLaw_eq_pi] using measurePreserving_eval (fun _ : Fin (n + 1) ↦ P) i
  have hint_coord (i : Fin (n + 1)) :
      Integrable (fun S' : Fin (n + 1) → X × ↥Y ↦ h (S' i)) (sampleLaw P (n + 1)) :=
    (hmp i).integrable_comp_of_integrable hh_int
  have hcoord_eq (i : Fin (n + 1)) :
      ∫ S', h (S' i) ∂sampleLaw P (n + 1) = expectedRisk P ℓ g := by
    calc
      ∫ S', h (S' i) ∂sampleLaw P (n + 1)
        = ∫ z, h z ∂Measure.map (Function.eval i) (sampleLaw P (n + 1)) :=
          (integral_map (hmp i).measurable.aemeasurable
            (by rw [(hmp i).map_eq]; exact hh_int.aestronglyMeasurable)).symm
      _ = ∫ z, h z ∂P := by rw [(hmp i).map_eq]
      _ = expectedRisk P ℓ g := (expectedRisk_apply P ℓ g).symm
  have hN_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  simp_rw [empiricalRisk_apply]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_coord i]
  simp_rw [hcoord_eq]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ hN_ne]

private lemma aew_expected_risk_le_of_leave_one_out {X : Type*} [MeasurableSpace X] {Y : Set ℝ}
    {B : ℝ} {ℓ : ℝ → ℝ → ℝ} (hℓ_meas : Measurable fun p : ↥Y × ↥Y ↦ ℓ p.1 p.2)
    (hnonneg : ∀ ⦃yhat y : ℝ⦄, yhat ∈ Y → y ∈ Y → 0 ≤ ℓ yhat y)
    (hle : ∀ ⦃yhat y : ℝ⦄, yhat ∈ Y → y ∈ Y → ℓ yhat y ≤ B)
    (hY : Convex ℝ Y) {M : ℕ} (hM : 1 ≤ M) (n : ℕ) (T : ℝ)
    {f : Fin M → X → ℝ} (hf : ∀ k, Measurable (f k)) (hfY : ∀ k x, f k x ∈ Y)
    (P : Measure (X × ↥Y)) [IsProbabilityMeasure P]
    (hloo : ∀ z : Fin (n + 1) → X × ↥Y,
      ((n + 1 : ℕ) : ℝ)⁻¹ *
          ∑ i : Fin (n + 1), ℓ (aewEstimator ℓ T f (i.removeNth z) (z i).1) (z i).2 ≤
        (Finset.univ : Finset (Fin M)).inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩
            (fun j ↦ empiricalRisk ℓ (f j) z) +
          T * Real.log M / ((n : ℝ) + 1)) :
    ∫ S, expectedRisk P ℓ (aewEstimator ℓ T f S) ∂sampleLaw P n ≤
      (Finset.univ : Finset (Fin M)).inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩
          (fun k ↦ expectedRisk P ℓ (f k)) +
        T * Real.log M / ((n : ℝ) + 1) := by
  set c : ℝ := T * Real.log M / ((n : ℝ) + 1)
  let avgLoo : (Fin (n + 1) → X × ↥Y) → ℝ := fun S' ↦
    ((n + 1 : ℕ) : ℝ)⁻¹ *
      ∑ i : Fin (n + 1), ℓ (aewEstimator ℓ T f (i.removeNth S') (S' i).1) (S' i).2
  have hint_avg : Integrable avgLoo (sampleLaw P (n + 1)) :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_loss_aewEstimator_removeNth P hℓ_meas hnonneg hle hY hM T hf hfY i).const_mul _
  have hbound_k (k : Fin M) :
      ∫ S, expectedRisk P ℓ (aewEstimator ℓ T f S) ∂sampleLaw P n - c ≤
        expectedRisk P ℓ (f k) := by
    have hint_emp : Integrable (empiricalRisk ℓ (f k)) (sampleLaw P (n + 1)) :=
      integrable_empiricalRisk_of_mem P hℓ_meas hnonneg hle (hf k) (hfY k)
    have hpt (S' : Fin (n + 1) → X × ↥Y) : avgLoo S' ≤ empiricalRisk ℓ (f k) S' + c := by
      have h1 := hloo S'
      have h2 :
          (Finset.univ : Finset (Fin M)).inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩
              (fun j ↦ empiricalRisk ℓ (f j) S') ≤
            empiricalRisk ℓ (f k) S' :=
        Finset.inf'_le _ (Finset.mem_univ k)
      linarith
    have hint_le :
        ∫ S', avgLoo S' ∂sampleLaw P (n + 1) ≤
          ∫ S', (empiricalRisk ℓ (f k) S' + c) ∂sampleLaw P (n + 1) :=
      integral_mono hint_avg (hint_emp.add (integrable_const c)) hpt
    rw [← integral_expectedRisk_aewEstimator_eq_avg_removeNth P n hℓ_meas hnonneg hle hY hM T hf
      hfY] at hint_le
    rw [integral_add hint_emp (integrable_const c), integral_const, probReal_univ, one_smul,
      integral_empiricalRisk_eq_expectedRisk P hℓ_meas hnonneg hle (hf k) (hfY k)] at hint_le
    linarith
  have hle_inf :
      ∫ S, expectedRisk P ℓ (aewEstimator ℓ T f S) ∂sampleLaw P n - c ≤
        (Finset.univ : Finset (Fin M)).inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩
          (fun k ↦ expectedRisk P ℓ (f k)) :=
    Finset.le_inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ _ fun k _ ↦ hbound_k k
  linarith

/-- Minimax-rate optimality of aggregation with exponential weights in expectation for general
losses: if `ℓ` satisfies `IsBoundedLipStrongConvexLoss Y B L μ ℓ` and is measurable on `↥Y × ↥Y`,
`1 ≤ M`, `T > 0` satisfies `(L ^ 2 / T) * exp (B / T) ≤ μ / 2`, every predictor `f k : X → ℝ` is
measurable with values in `Y`, and `P` is a probability distribution on `X × ↥Y`, then the expected
population risk of `aewEstimator ℓ T f` under `sampleLaw P n` exceeds the minimum population risk
across the dictionary by at most `T * log M / (n + 1)`. -/
theorem aew_expected_risk_le {X : Type*} [MeasurableSpace X] {Y : Set ℝ} {B L μ : ℝ}
    {ℓ : ℝ → ℝ → ℝ} (hℓ : IsBoundedLipStrongConvexLoss Y B L μ ℓ)
    (hℓ_meas : Measurable fun p : ↥Y × ↥Y ↦ ℓ p.1 p.2)
    {M : ℕ} (hM : 1 ≤ M) (n : ℕ) {T : ℝ} (hT : 0 < T)
    (hcond : L ^ 2 / T * Real.exp (B / T) ≤ μ / 2)
    {f : Fin M → X → ℝ} (hf : ∀ k, Measurable (f k)) (hfY : ∀ k x, f k x ∈ Y)
    (P : Measure (X × ↥Y)) [IsProbabilityMeasure P] :
    ∫ S, expectedRisk P ℓ (aewEstimator ℓ T f S) ∂sampleLaw P n ≤
      (Finset.univ : Finset (Fin M)).inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩
          (fun k ↦ expectedRisk P ℓ (f k)) +
        T * Real.log M / ((n : ℝ) + 1) :=
  aew_expected_risk_le_of_leave_one_out hℓ_meas hℓ.loss_nonneg hℓ.loss_le hℓ.convex_domain hM n T
    hf hfY P (aew_leave_one_out_le hℓ hM hT hcond hfY)

/-- Expected excess-risk bound for aggregation with exponential weights under squared loss on
`[0, b]` for `b ≥ 0`: whenever `0 ≤ b`, `1 ≤ M`, `0 < T`, `4 * b ^ 2 ≤ T`, every `f k : X → ℝ` is
measurable with values in `[0, b]`, and `P` is a probability distribution on
`X × ↥(Set.Icc 0 b)`, the expected squared-loss risk of `aewEstimator sqLoss T f` under
`sampleLaw P n` is at most `min_k expectedRisk P sqLoss (f k) + T * log M / (n + 1)`. -/
theorem aew_sqLoss_expected_risk_le_of_nonneg {X : Type*} [MeasurableSpace X] {b : ℝ}
    (hb : 0 ≤ b) {M : ℕ} (hM : 1 ≤ M) (n : ℕ) {T : ℝ} (hT_pos : 0 < T) (hT : 4 * b ^ 2 ≤ T)
    {f : Fin M → X → ℝ} (hf : ∀ k, Measurable (f k)) (hfY : ∀ k x, f k x ∈ Set.Icc 0 b)
    (P : Measure (X × ↥(Set.Icc 0 b))) [IsProbabilityMeasure P] :
    ∫ S, expectedRisk P sqLoss (aewEstimator sqLoss T f S) ∂sampleLaw P n ≤
      (Finset.univ : Finset (Fin M)).inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩
          (fun k ↦ expectedRisk P sqLoss (f k)) +
        T * Real.log M / ((n : ℝ) + 1) := by
  have hle_b2 : ∀ ⦃yhat y : ℝ⦄, yhat ∈ Set.Icc 0 b → y ∈ Set.Icc 0 b → sqLoss yhat y ≤ b ^ 2 := by
    intro yhat y hyhat hy
    rw [sqLoss_apply]
    nlinarith [hyhat.1, hyhat.2, hy.1, hy.2]
  exact aew_expected_risk_le_of_leave_one_out measurable_sqLoss_subtype
    (fun yhat y _ _ ↦ sqLoss_nonneg yhat y) hle_b2 (convex_Icc 0 b) hM n T hf hfY P
    (aew_sqLoss_leave_one_out_le_of_nonneg hb hM hT_pos hT hfY)

/-- Minimax-rate optimality of aggregation with exponential weights in expectation for squared loss
on `[0, b]` with `b > 0`: for any `1 ≤ M`, sample size `n`, temperature `T ≥ 4 * b ^ 2`, measurable
`[0, b]`-valued predictors `f : Fin M → X → ℝ`, and probability distribution `P` on
`X × ↥(Set.Icc 0 b)`, the expected squared-loss risk of `aewEstimator sqLoss T f` under
`sampleLaw P n` is at most `min_k expectedRisk P sqLoss (f k) + T * log M / (n + 1)`. -/
theorem aew_sqLoss_expected_risk_le {X : Type*} [MeasurableSpace X] {b : ℝ} (hb : 0 < b)
    {M : ℕ} (hM : 1 ≤ M) (n : ℕ) {T : ℝ} (hT : 4 * b ^ 2 ≤ T)
    {f : Fin M → X → ℝ} (hf : ∀ k, Measurable (f k)) (hfY : ∀ k x, f k x ∈ Set.Icc 0 b)
    (P : Measure (X × ↥(Set.Icc 0 b))) [IsProbabilityMeasure P] :
    ∫ S, expectedRisk P sqLoss (aewEstimator sqLoss T f S) ∂sampleLaw P n ≤
      (Finset.univ : Finset (Fin M)).inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩
          (fun k ↦ expectedRisk P sqLoss (f k)) +
        T * Real.log M / ((n : ℝ) + 1) :=
  aew_sqLoss_expected_risk_le_of_nonneg hb.le hM n ((by positivity : 0 < 4 * b ^ 2).trans_le hT)
    hT hf hfY P

/-- Specialization to squared loss on `[0, 1]` at temperature `T = 4`: for any `1 ≤ M`, sample
size `n`, measurable `[0, 1]`-valued dictionary `f : Fin M → X → ℝ`, and probability distribution
`P` on `X × ↥(Set.Icc 0 1)`, the expected squared-loss risk of `aewEstimator sqLoss 4 f` under
`sampleLaw P n` is at most `min_k expectedRisk P sqLoss (f k) + 4 * log M / (n + 1)`. -/
theorem aew_sqLoss_unit_expected_risk_le_four {X : Type*} [MeasurableSpace X]
    {M : ℕ} (hM : 1 ≤ M) (n : ℕ) {f : Fin M → X → ℝ} (hf : ∀ k, Measurable (f k))
    (hfY : ∀ k x, f k x ∈ Set.Icc 0 1)
    (P : Measure (X × ↥(Set.Icc (0 : ℝ) 1))) [IsProbabilityMeasure P] :
    ∫ S, expectedRisk P sqLoss (aewEstimator sqLoss 4 f S) ∂sampleLaw P n ≤
      (Finset.univ : Finset (Fin M)).inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩
          (fun k ↦ expectedRisk P sqLoss (f k)) +
        4 * Real.log M / ((n : ℝ) + 1) :=
  aew_sqLoss_expected_risk_le zero_lt_one hM n (by norm_num) hf hfY P

/-! ### 4. Non-degenerate intended-domain joint satisfiability benchmark -/

private lemma two_point_mixture_props (p₁ p₂ : ℝ × ↥(Set.Icc (0 : ℝ) 1))
    (hne : p₁.1 ≠ p₂.1) :
    let P := (1 / 2 : ENNReal) • Measure.dirac p₁ + (1 / 2 : ENNReal) • Measure.dirac p₂
    IsProbabilityMeasure P ∧
      (¬ ∃ z₀, P = Measure.dirac z₀) ∧
      ∀ g : ℝ → ℝ, Measurable g →
        expectedRisk P sqLoss g =
          1 / 2 * sqLoss (g p₁.1) p₁.2 + 1 / 2 * sqLoss (g p₂.1) p₂.2 := by
  intro P
  have hP_prob : IsProbabilityMeasure P := by
    rw [isProbabilityMeasure_iff]
    simp only [P, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1
  have hnot_dirac : ¬ ∃ z₀, P = Measure.dirac z₀ := by
    rintro ⟨z₀, hz₀⟩
    let A : Set (ℝ × ↥(Set.Icc (0 : ℝ) 1)) := {z | z.1 = p₁.1}
    have hA_meas : MeasurableSet A := measurableSet_eq_fun measurable_fst measurable_const
    have hp₁_mem : p₁ ∈ A := rfl
    have hp₂_nmem : p₂ ∉ A := hne.symm
    have hPA : P A = 1 / 2 := by
      simp only [P, add_apply, smul_apply, smul_eq_mul]
      rw [Measure.dirac_apply' p₁ hA_meas, Measure.dirac_apply' p₂ hA_meas,
        Set.indicator_of_mem hp₁_mem, Set.indicator_of_notMem hp₂_nmem, Pi.one_apply,
        mul_one, mul_zero, add_zero]
    rw [hz₀, Measure.dirac_apply' z₀ hA_meas] at hPA
    by_cases hz : z₀ ∈ A
    · rw [Set.indicator_of_mem hz, Pi.one_apply] at hPA
      have hreal := congr_arg ENNReal.toReal hPA
      norm_num [ENNReal.toReal_inv] at hreal
    · rw [Set.indicator_of_notMem hz] at hPA
      have hreal := congr_arg ENNReal.toReal hPA
      norm_num [ENNReal.toReal_inv] at hreal
  have hrisk_eval (g : ℝ → ℝ) (hg : Measurable g) :
      expectedRisk P sqLoss g =
        1 / 2 * sqLoss (g p₁.1) p₁.2 + 1 / 2 * sqLoss (g p₂.1) p₂.2 := by
    let hk : ℝ × ↥(Set.Icc (0 : ℝ) 1) → ℝ := fun z ↦ sqLoss (g z.1) (z.2 : ℝ)
    have hmk : Measurable hk := by
      simp only [hk, sqLoss_apply]
      exact ((hg.comp measurable_fst).sub
        (measurable_subtype_coe.comp measurable_snd)).pow_const 2
    have hint1 : Integrable hk ((1 / 2 : ENNReal) • Measure.dirac p₁) :=
      (integrable_dirac (a := p₁) (by simp)).smul_measure (by norm_num)
    have hint2 : Integrable hk ((1 / 2 : ENNReal) • Measure.dirac p₂) :=
      (integrable_dirac (a := p₂) (by simp)).smul_measure (by norm_num)
    rw [expectedRisk_apply]
    change ∫ z, hk z ∂P = _
    rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
      integral_dirac' hk p₁ hmk.stronglyMeasurable,
      integral_dirac' hk p₂ hmk.stronglyMeasurable]
    simp [hk]
  exact ⟨hP_prob, hnot_dirac, hrisk_eval⟩

/-- Non-degenerate intended-domain joint satisfiability benchmark on `X = ℝ`, `Y = [0, 1]`,
`M = 3`, `n = 2`, and `T = 5`: there exist an injective dictionary `f : Fin 3 → ℝ → ℝ` of
non-constant measurable `[0, 1]`-valued predictors and a non-Dirac probability distribution `P` on
`ℝ × ↥(Set.Icc 0 1)` separating the population risks of `f 0` and `f 1`, while `sqLoss` and `T = 5`
satisfy `IsBoundedLipStrongConvexLoss (Set.Icc 0 1) 1 2 2 sqLoss`, both temperature conditions
`(2 ^ 2 / 5) * exp (1 / 5) ≤ 2 / 2` and `4 * 1 ^ 2 ≤ 5`, and the expected excess-risk bound
`5 * log 3 / 3`. -/
theorem exists_nontrivial_aew_intended_domain :
    ∃ (f : Fin 3 → ℝ → ℝ) (P : Measure (ℝ × ↥(Set.Icc (0 : ℝ) 1))),
      IsProbabilityMeasure P ∧
      IsBoundedLipStrongConvexLoss (Set.Icc (0 : ℝ) 1) 1 2 2 sqLoss ∧
      (2 : ℝ) ^ 2 / 5 * Real.exp (1 / 5) ≤ 2 / 2 ∧
      4 * (1 : ℝ) ^ 2 ≤ 5 ∧
      Function.Injective f ∧
      (∀ k, ∃ x₁ x₂, f k x₁ ≠ f k x₂) ∧
      (∀ k, Measurable (f k)) ∧
      (∀ k x, f k x ∈ Set.Icc (0 : ℝ) 1) ∧
      (¬ ∃ z₀, P = Measure.dirac z₀) ∧
      expectedRisk P sqLoss (f 0) ≠ expectedRisk P sqLoss (f 1) ∧
      ∫ S, expectedRisk P sqLoss (aewEstimator sqLoss 5 f S) ∂sampleLaw P 2 ≤
        (Finset.univ : Finset (Fin 3)).inf' ⟨0, Finset.mem_univ _⟩
          (fun k ↦ expectedRisk P sqLoss (f k)) + 5 * Real.log 3 / 3 := by
  let f : Fin 3 → ℝ → ℝ :=
    ![fun x ↦ Real.sin x ^ 2, fun x ↦ Real.cos x ^ 2, fun x ↦ Real.sin x ^ 2 / 2]
  have hf0 : f 0 = fun x ↦ Real.sin x ^ 2 := rfl
  have hf1 : f 1 = fun x ↦ Real.cos x ^ 2 := rfl
  have hf2 : f 2 = fun x ↦ Real.sin x ^ 2 / 2 := rfl
  let y₀ : ↥(Set.Icc (0 : ℝ) 1) := ⟨0, le_rfl, zero_le_one⟩
  let y₁ : ↥(Set.Icc (0 : ℝ) 1) := ⟨1, zero_le_one, le_rfl⟩
  let p₁ : ℝ × ↥(Set.Icc (0 : ℝ) 1) := (0, y₀)
  let p₂ : ℝ × ↥(Set.Icc (0 : ℝ) 1) := (Real.pi / 2, y₁)
  let P : Measure (ℝ × ↥(Set.Icc (0 : ℝ) 1)) :=
    (1 / 2 : ENNReal) • Measure.dirac p₁ + (1 / 2 : ENNReal) • Measure.dirac p₂
  have hp_ne : p₁.1 ≠ p₂.1 := by
    change (0 : ℝ) ≠ Real.pi / 2
    exact (div_pos Real.pi_pos zero_lt_two).ne
  obtain ⟨hP_prob, hnot_dirac, hrisk_eval⟩ := two_point_mixture_props p₁ p₂ hp_ne
  have hsq_reg : IsBoundedLipStrongConvexLoss (Set.Icc (0 : ℝ) 1) 1 2 2 sqLoss := by
    simpa only [one_pow, mul_one] using
      isBoundedLipStrongConvexLoss_sqLoss (zero_lt_one : (0 : ℝ) < 1)
  have htemp_gen : (2 : ℝ) ^ 2 / 5 * Real.exp (1 / 5) ≤ 2 / 2 := by
    simpa only [mul_one, one_pow] using
      sqLoss_general_temp_cond_of_ge (b := 1) (T := 5) zero_lt_one (by norm_num)
  have htemp_sq : 4 * (1 : ℝ) ^ 2 ≤ 5 := by norm_num
  have hf_inj : Function.Injective f := by
    intro i j hij
    have h0 := congr_fun hij 0
    have hpi := congr_fun hij (Real.pi / 2)
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso; change f 0 0 = f 1 0 at h0; norm_num [hf0, hf1] at h0
    · exfalso; change f 0 (Real.pi / 2) = f 2 (Real.pi / 2) at hpi; norm_num [hf0, hf2] at hpi
    · exfalso; change f 1 0 = f 0 0 at h0; norm_num [hf0, hf1] at h0
    · rfl
    · exfalso; change f 1 0 = f 2 0 at h0; norm_num [hf1, hf2] at h0
    · exfalso; change f 2 (Real.pi / 2) = f 0 (Real.pi / 2) at hpi; norm_num [hf0, hf2] at hpi
    · exfalso; change f 2 0 = f 1 0 at h0; norm_num [hf1, hf2] at h0
    · rfl
  have hf_nonconst : ∀ k, ∃ x₁ x₂, f k x₁ ≠ f k x₂ := by
    intro k
    refine ⟨0, Real.pi / 2, ?_⟩
    fin_cases k
    · change f 0 0 ≠ f 0 (Real.pi / 2); norm_num [hf0]
    · change f 1 0 ≠ f 1 (Real.pi / 2); norm_num [hf1]
    · change f 2 0 ≠ f 2 (Real.pi / 2); norm_num [hf2]
  have hf_meas : ∀ k, Measurable (f k) := by
    intro k
    fin_cases k
    · change Measurable (f 0); rw [hf0]; exact (Real.continuous_sin.pow 2).measurable
    · change Measurable (f 1); rw [hf1]; exact (Real.continuous_cos.pow 2).measurable
    · change Measurable (f 2); rw [hf2]; exact ((Real.continuous_sin.pow 2).div_const 2).measurable
  have hf_mem : ∀ k x, f k x ∈ Set.Icc (0 : ℝ) 1 := by
    intro k x
    have hsum := Real.sin_sq_add_cos_sq x
    have hsin0 : 0 ≤ Real.sin x ^ 2 := sq_nonneg _
    have hcos0 : 0 ≤ Real.cos x ^ 2 := sq_nonneg _
    fin_cases k
    · change f 0 x ∈ Set.Icc (0 : ℝ) 1; rw [hf0]; exact ⟨hsin0, by linarith⟩
    · change f 1 x ∈ Set.Icc (0 : ℝ) 1; rw [hf1]; exact ⟨hcos0, by linarith⟩
    · change f 2 x ∈ Set.Icc (0 : ℝ) 1; rw [hf2]; exact ⟨by linarith, by linarith⟩
  have hrisk_ne : expectedRisk P sqLoss (f 0) ≠ expectedRisk P sqLoss (f 1) := by
    rw [hrisk_eval (f 0) (hf_meas 0), hrisk_eval (f 1) (hf_meas 1)]
    norm_num [p₁, p₂, y₀, y₁, hf0, hf1, sqLoss_apply]
  have haew_bound :
      ∫ S, expectedRisk P sqLoss (aewEstimator sqLoss 5 f S) ∂sampleLaw P 2 ≤
        (Finset.univ : Finset (Fin 3)).inf' ⟨0, Finset.mem_univ _⟩
          (fun k ↦ expectedRisk P sqLoss (f k)) + 5 * Real.log 3 / 3 := by
    have h := aew_expected_risk_le hsq_reg measurable_sqLoss_subtype (by decide : 1 ≤ 3) 2
      (by norm_num : (0 : ℝ) < 5) htemp_gen hf_meas hf_mem P
    have h21 : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
    rw [h21, Nat.cast_ofNat] at h
    exact h
  exact ⟨f, P, hP_prob, hsq_reg, htemp_gen, htemp_sq, hf_inj, hf_nonconst, hf_meas, hf_mem,
    hnot_dirac, hrisk_ne, haew_bound⟩

end Papers.arxiv_2607_02247
