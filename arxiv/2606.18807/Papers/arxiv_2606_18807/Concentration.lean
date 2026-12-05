module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatiana Belova, Yuriy Dementiev, Danil
   Sagunov, "Learning Augmented Exact Exponential Algorithms", arXiv:2606.18807,
   https://arxiv.org/abs/2606.18807. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18807.Defs
public import TauCeti.Probability.Distributions.Hypergeometric.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concentration Inequalities and Biased Hypergeometric Sampling

This module proves the probabilistic concentration bounds and the biased-sampling lemma of
Tatiana Belova, Yuriy Dementiev, and Danil Sagunov, *"Learning Augmented Exact Exponential
Algorithms"* (`arXiv:2606.18807`), Section 2, unconditionally under standard Lean axioms,
reusing Mathlib's variance/Chebyshev and sub-Gaussian/Hoeffding machinery and TauCeti's
`TauCeti.Probability.hypergeometricMeasure`.

## Main results

* `Papers.arxiv_2606_18807.prob_sum_le_of_pairwise_indep`:
  **Lemma 2, pairwise case** (`lemma:sum_near_expectation`, `main.tex:665-677`): for pairwise
  independent binary random variables $P_1, \dots, P_n \in \{0, 1\}$ with
  $\Pr[P_i = 0] \le 1/2 - \varepsilon$,
  $\Pr[\sum P_i \le (1/2 + \varepsilon/2) n] \le 1 / (\varepsilon^2 n)$.
* `Papers.arxiv_2606_18807.prob_sum_le_of_iIndepFun_general` and
  `Papers.arxiv_2606_18807.prob_sum_le_of_iIndepFun`:
  **Lemma 2, mutual independence case** (`main.tex:665-677`) and its generalized threshold
  version $\Pr[\sum P_i \le (1/2 + \delta) n] \le e^{-2(\varepsilon - \delta)^2 n}$ used in
  Section 3 (`main.tex:1144`).
* `Papers.arxiv_2606_18807.hypergeometric_hoeffding_serfling`:
  Hoeffding–Serfling right-tail inequality for `TauCeti.Probability.hypergeometricMeasure`,
  $\Pr[X \ge \mu_X + u] \le \exp(-2 u^2 / t)$ (`main.tex:910-913`), proved unconditionally via
  one-step urn induction on $t$.
* `Papers.arxiv_2606_18807.exists_biased_sampling_partition`:
  **Lemma 4** (`lemma:partition-of-t`, `main.tex:800-944`): biased hypergeometric sampling
  partition bound
  $\frac{\binom{n_1}{t_1}}{\binom{k_1}{t_1}} \cdot \frac{\binom{n_0}{t_0}}{\binom{k_0}{t_0}} \le
   \frac{\binom{n}{t}}{\binom{k}{t}} \cdot \frac{20}{3} \sqrt{t} \cdot
   \sqrt{e}^{-t \varepsilon^2 (1 - k/n)^2}$.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace Papers.arxiv_2606_18807

/-! ### 1. Lemma 2 (`lemma:sum_near_expectation`, `main.tex:665-677`) -/

section Lemma2

private lemma binary_mem_Icc {Ω : Type*} {Y : Ω → ℝ} (hbin : ∀ ω, Y ω = 0 ∨ Y ω = 1) (ω : Ω) :
    Y ω ∈ Set.Icc (0 : ℝ) 1 := by
  rcases hbin ω with h | h <;> simp [h]

private lemma binary_memLp_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hmeas : Measurable Y)
    (hbin : ∀ ω, Y ω = 0 ∨ Y ω = 1) :
    MemLp Y 2 μ :=
  memLp_of_bounded (Filter.Eventually.of_forall (binary_mem_Icc hbin)) hmeas.aestronglyMeasurable 2

private lemma binary_integral_eq_one_sub_prob_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hmeas : Measurable Y)
    (hbin : ∀ ω, Y ω = 0 ∨ Y ω = 1) :
    μ[Y] = 1 - μ.real {ω | Y ω = 0} := by
  have hs0 : MeasurableSet {ω | Y ω = 0} := hmeas (measurableSet_singleton 0)
  have hs1 : MeasurableSet {ω | Y ω = 1} := hmeas (measurableSet_singleton 1)
  have hcompl : {ω | Y ω = 1} = ({ω | Y ω = 0})ᶜ := by
    ext ω
    rcases hbin ω with h | h <;> simp [h]
  calc μ[Y] = ∫ ω, Set.indicator {ω | Y ω = 1} (1 : Ω → ℝ) ω ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
          rcases hbin ω with h | h <;> simp [h])
    _ = μ.real {ω | Y ω = 1} := integral_indicator_one hs1
    _ = 1 - μ.real {ω | Y ω = 0} := by rw [hcompl, probReal_compl_eq_one_sub hs0]

private lemma binary_variance_le_quarter {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hmeas : Measurable Y)
    (hbin : ∀ ω, Y ω = 0 ∨ Y ω = 1) :
    variance Y μ ≤ 1 / 4 := by
  have h := variance_le_sub_mul_sub (μ := μ) (a := 0) (b := 1)
    (Filter.Eventually.of_forall (binary_mem_Icc hbin)) hmeas.aemeasurable
  nlinarith [sq_nonneg (μ[Y] - 1 / 2)]

/-- **Lemma 2, pairwise independence case** (`lemma:sum_near_expectation`, `main.tex:665-677`):
Let `P : Fin n → Ω → ℝ` be pairwise independent `{0, 1}`-valued random variables with `n ≥ 1`
and `μ.real {ω | P i ω = 0} ≤ 1/2 - ε` for some `ε > 0`. Then
`μ.real {ω | ∑ i, P i ω ≤ (1/2 + ε/2) * n} ≤ 1 / (ε ^ 2 * n)`. -/
theorem prob_sum_le_of_pairwise_indep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε)
    {P : Fin n → Ω → ℝ} (hmeas : ∀ i, Measurable (P i))
    (hbin : ∀ i ω, P i ω = 0 ∨ P i ω = 1)
    (hprob : ∀ i, μ.real {ω | P i ω = 0} ≤ 1 / 2 - ε)
    (hpw : Pairwise fun i j ↦ IndepFun (P i) (P j) μ) :
    μ.real {ω | (∑ i : Fin n, P i ω) ≤ (1 / 2 + ε / 2) * n} ≤ 1 / (ε ^ 2 * n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmem : ∀ i ∈ (Finset.univ : Finset (Fin n)), MemLp (P i) 2 μ :=
    fun i _ ↦ binary_memLp_two (hmeas i) (hbin i)
  have hint_each : ∀ i : Fin n, 1 / 2 + ε ≤ μ[P i] := fun i ↦ by
    rw [binary_integral_eq_one_sub_prob_zero (hmeas i) (hbin i)]
    linarith [hprob i]
  have hint_sum_eq : μ[∑ i : Fin n, P i] = ∑ i : Fin n, μ[P i] := by
    have h1 : (∑ i : Fin n, P i) = fun ω ↦ ∑ i : Fin n, P i ω := by
      ext ω; simp
    rw [h1, MeasureTheory.integral_finsetSum _ (fun i _ ↦
      (hmem i (Finset.mem_univ i)).integrable one_le_two)]
  have hint_sum : (1 / 2 + ε) * n ≤ μ[∑ i : Fin n, P i] := by
    rw [hint_sum_eq]
    calc (1 / 2 + ε) * n
        = ∑ _i : Fin n, (1 / 2 + ε) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i : Fin n, μ[P i] := Finset.sum_le_sum fun i _ ↦ hint_each i
  have hvar : variance (∑ i : Fin n, P i) μ ≤ (n : ℝ) / 4 := by
    rw [IndepFun.variance_sum hmem (fun i _ j _ hij ↦ hpw hij)]
    calc ∑ i : Fin n, variance (P i) μ
        ≤ ∑ _i : Fin n, (1 / 4 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ binary_variance_le_quarter (hmeas i) (hbin i)
      _ = (n : ℝ) / 4 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hsub :
      {ω | (∑ i : Fin n, P i ω) ≤ (1 / 2 + ε / 2) * n} ⊆
        {ω | ε * n / 2 ≤ |(∑ i : Fin n, P i) ω - μ[∑ i : Fin n, P i]|} := by
    intro ω hω
    change (∑ i : Fin n, P i ω) ≤ (1 / 2 + ε / 2) * n at hω
    change ε * n / 2 ≤ |(∑ i : Fin n, P i) ω - μ[∑ i : Fin n, P i]|
    have hsum_app : (∑ i : Fin n, P i) ω = ∑ i : Fin n, P i ω := Finset.sum_apply ω _ _
    rw [hsum_app]
    have hdiff : ε * n / 2 ≤ μ[∑ i : Fin n, P i] - ∑ i : Fin n, P i ω := by linarith
    have habs : μ[∑ i : Fin n, P i] - ∑ i : Fin n, P i ω ≤
        |(∑ i : Fin n, P i ω) - μ[∑ i : Fin n, P i]| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    exact hdiff.trans habs
  have hcheb := meas_ge_le_variance_div_sq (memLp_finsetSum' _ hmem)
    (c := ε * n / 2) (by positivity)
  have hmeas_le : μ {ω | (∑ i : Fin n, P i ω) ≤ (1 / 2 + ε / 2) * n} ≤
      ENNReal.ofReal (variance (∑ i : Fin n, P i) μ / (ε * n / 2) ^ 2) :=
    (measure_mono hsub).trans hcheb
  have hreal : μ.real {ω | (∑ i : Fin n, P i ω) ≤ (1 / 2 + ε / 2) * n} ≤
      variance (∑ i : Fin n, P i) μ / (ε * n / 2) ^ 2 := by
    rw [Measure.real]
    exact ENNReal.toReal_le_of_le_ofReal
      (div_nonneg (variance_nonneg (∑ i : Fin n, P i) μ) (sq_nonneg _)) hmeas_le
  calc μ.real {ω | (∑ i : Fin n, P i ω) ≤ (1 / 2 + ε / 2) * n}
      ≤ variance (∑ i : Fin n, P i) μ / (ε * n / 2) ^ 2 := hreal
    _ ≤ ((n : ℝ) / 4) / (ε * n / 2) ^ 2 :=
        div_le_div_of_nonneg_right hvar (by positivity)
    _ = 1 / (ε ^ 2 * n) := by
        field_simp [hε.ne', hn_pos.ne']
        ring

/-- Generalized mutual-independence Hoeffding bound (`main.tex:674`, `1144`):
For mutually independent `{0, 1}`-valued random variables `P : Fin n → Ω → ℝ` with
`μ.real {ω | P i ω = 0} ≤ 1/2 - ε` and any `δ ≤ ε`,
`μ.real {ω | ∑ i, P i ω ≤ (1/2 + δ) * n} ≤ Real.exp (-2 * (ε - δ) ^ 2 * n)`. -/
theorem prob_sum_le_of_iIndepFun_general {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {ε δ : ℝ} (hδ : δ ≤ ε)
    {P : Fin n → Ω → ℝ} (hmeas : ∀ i, Measurable (P i))
    (hbin : ∀ i ω, P i ω = 0 ∨ P i ω = 1)
    (hprob : ∀ i, μ.real {ω | P i ω = 0} ≤ 1 / 2 - ε)
    (hind : iIndepFun P μ) :
    μ.real {ω | (∑ i : Fin n, P i ω) ≤ (1 / 2 + δ) * n} ≤
      Real.exp (-2 * (ε - δ) ^ 2 * n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, mul_zero, Real.exp_zero]
    rw [Measure.real]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let Y : Fin n → Ω → ℝ := fun i ↦ (fun x ↦ μ[P i] - x) ∘ P i
    have hY_ind : iIndepFun Y μ :=
      hind.comp (fun i x ↦ μ[P i] - x) (fun _ ↦ by fun_prop)
    have hY_subG : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        HasSubgaussianMGF (Y i) ((1 : NNReal) / 4) μ := by
      intro i _
      have hsub := hasSubgaussianMGF_of_mem_Icc (μ := μ) (a := 0) (b := 1) (hmeas i).aemeasurable
        (Filter.Eventually.of_forall (binary_mem_Icc (hbin i)))
      have hneg := hsub.neg
      have hc : (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 = ((1 : NNReal) / 4) := by
        ext
        norm_num
      rw [hc] at hneg
      have heq : (-fun ω ↦ P i ω - μ[P i]) = Y i := by
        ext ω
        simp [Y]
      rwa [heq] at hneg
    have hint_each : ∀ i : Fin n, 1 / 2 + ε ≤ μ[P i] := fun i ↦ by
      rw [binary_integral_eq_one_sub_prob_zero (hmeas i) (hbin i)]
      linarith [hprob i]
    have hsub_ev :
        {ω | (∑ i : Fin n, P i ω) ≤ (1 / 2 + δ) * n} ⊆
          {ω | (ε - δ) * n ≤ ∑ i : Fin n, Y i ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Y, Function.comp_apply] at hω ⊢
      rw [Finset.sum_sub_distrib]
      have hsum_int : (1 / 2 + ε) * n ≤ ∑ i : Fin n, μ[P i] := by
        calc (1 / 2 + ε) * n
            = ∑ _i : Fin n, (1 / 2 + ε) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ i : Fin n, μ[P i] := Finset.sum_le_sum fun i _ ↦ hint_each i
      linarith
    have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY_ind hY_subG
      (ε := (ε - δ) * n) (by nlinarith)
    have hsum_c : (∑ _i : Fin n, ((1 : NNReal) / 4) : NNReal) = (n : NNReal) / 4 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hexp_eq :
        -(((ε - δ) * n) ^ 2) / (2 * ↑(∑ _i ∈ (Finset.univ : Finset (Fin n)), ((1 : NNReal) / 4))) =
          -2 * (ε - δ) ^ 2 * n := by
      rw [hsum_c]
      push_cast
      field_simp [hn_pos.ne']
      ring
    calc μ.real {ω | (∑ i : Fin n, P i ω) ≤ (1 / 2 + δ) * n}
        ≤ μ.real {ω | (ε - δ) * n ≤ ∑ i : Fin n, Y i ω} := measureReal_mono hsub_ev
      _ ≤ Real.exp (-(((ε - δ) * n) ^ 2) /
            (2 * ↑(∑ _i ∈ (Finset.univ : Finset (Fin n)), ((1 : NNReal) / 4)))) := hhoeff
      _ = Real.exp (-2 * (ε - δ) ^ 2 * n) := by rw [hexp_eq]

/-- **Lemma 2, mutual independence case** (`lemma:sum_near_expectation`, `main.tex:665-677`):
For mutually independent `{0, 1}`-valued random variables `P : Fin n → Ω → ℝ` with
`μ.real {ω | P i ω = 0} ≤ 1/2 - ε` and `ε > 0`,
`μ.real {ω | ∑ i, P i ω ≤ (1/2 + ε/2) * n} ≤ Real.exp (-ε ^ 2 * n / 2)`. -/
theorem prob_sum_le_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {P : Fin n → Ω → ℝ} (hmeas : ∀ i, Measurable (P i))
    (hbin : ∀ i ω, P i ω = 0 ∨ P i ω = 1)
    (hprob : ∀ i, μ.real {ω | P i ω = 0} ≤ 1 / 2 - ε)
    (hind : iIndepFun P μ) :
    μ.real {ω | (∑ i : Fin n, P i ω) ≤ (1 / 2 + ε / 2) * n} ≤
      Real.exp (-(ε ^ 2) * n / 2) := by
  have h := prob_sum_le_of_iIndepFun_general (δ := ε / 2) (by linarith) hmeas hbin hprob hind
  convert h using 2
  ring

/-- Helper: applying Lemma 2 to a `NoisyPredictor`'s correctness indicators restricted to any
nonempty subset `A : Finset (Fin n)`. -/
theorem NoisyPredictor.prob_sum_correctInd_le_pairwise {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {target : Finset (Fin n)} {ε : ℝ}
    (P : NoisyPredictor μ n target ε) (hpw : P.IsPairwiseIndep)
    (A : Finset (Fin n)) (hA : 0 < A.card) :
    μ.real {ω | (∑ i ∈ A, P.correctInd i ω) ≤ (1 / 2 + ε / 2) * A.card} ≤
      1 / (ε ^ 2 * A.card) := by
  let e : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let Q : Fin A.card → Ω → ℝ := fun j ω ↦ P.correctInd (e j).1 ω
  have hmeasQ : ∀ j, Measurable (Q j) := fun j ↦ P.measurable_correctInd (e j).1
  have hbinQ : ∀ j ω, Q j ω = 0 ∨ Q j ω = 1 := fun j ω ↦ P.correctInd_zero_or_one (e j).1 ω
  have hprobQ : ∀ j, μ.real {ω | Q j ω = 0} ≤ 1 / 2 - ε :=
    fun j ↦ P.prob_correctInd_eq_zero_le (e j).1
  have hpwQ : Pairwise fun i j ↦ IndepFun (Q i) (Q j) μ := by
    intro i j hij
    have hne : (e i).1 ≠ (e j).1 := fun h ↦ hij (e.injective (Subtype.ext h))
    have hcomp := (hpw.indepFun hne).comp
      (φ := fun b : Bool ↦ if b = decide ((e i).1 ∈ target) then (1 : ℝ) else 0)
      (ψ := fun b : Bool ↦ if b = decide ((e j).1 ∈ target) then (1 : ℝ) else 0)
      (measurable_of_finite _) (measurable_of_finite _)
    have hQi : ((fun b : Bool ↦ if b = decide ((e i).1 ∈ target) then (1 : ℝ) else 0) ∘
        P.predict (e i).1) = Q i := by
      ext ω; exact (P.correctInd_eq_ite (e i).1 ω).symm
    have hQj : ((fun b : Bool ↦ if b = decide ((e j).1 ∈ target) then (1 : ℝ) else 0) ∘
        P.predict (e j).1) = Q j := by
      ext ω; exact (P.correctInd_eq_ite (e j).1 ω).symm
    rwa [hQi, hQj] at hcomp
  have hsum_eq : ∀ ω, (∑ i ∈ A, P.correctInd i ω) = ∑ j : Fin A.card, Q j ω := by
    intro ω
    rw [← Finset.sum_coe_sort A (fun i ↦ P.correctInd i ω)]
    exact (Equiv.sum_comp e (fun a : A ↦ P.correctInd a.1 ω)).symm
  have hev : {ω | (∑ i ∈ A, P.correctInd i ω) ≤ (1 / 2 + ε / 2) * A.card} =
      {ω | (∑ j : Fin A.card, Q j ω) ≤ (1 / 2 + ε / 2) * A.card} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hsum_eq]
  rw [hev]
  exact prob_sum_le_of_pairwise_indep hA P.eps_pos hmeasQ hbinQ hprobQ hpwQ

/-- Helper: applying generalized Lemma 2 (mutual independence) to a `NoisyPredictor`'s
correctness indicators restricted to any subset `A : Finset (Fin n)`. -/
theorem NoisyPredictor.prob_sum_correctInd_le_mutual {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {target : Finset (Fin n)} {ε : ℝ}
    (P : NoisyPredictor μ n target ε) (hind : P.IsMutuallyIndep)
    (A : Finset (Fin n)) {δ : ℝ} (hδ : δ ≤ ε) :
    μ.real {ω | (∑ i ∈ A, P.correctInd i ω) ≤ (1 / 2 + δ) * A.card} ≤
      Real.exp (-2 * (ε - δ) ^ 2 * A.card) := by
  let e : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let Q : Fin A.card → Ω → ℝ := fun j ω ↦ P.correctInd (e j).1 ω
  have hmeasQ : ∀ j, Measurable (Q j) := fun j ↦ P.measurable_correctInd (e j).1
  have hbinQ : ∀ j ω, Q j ω = 0 ∨ Q j ω = 1 := fun j ω ↦ P.correctInd_zero_or_one (e j).1 ω
  have hprobQ : ∀ j, μ.real {ω | Q j ω = 0} ≤ 1 / 2 - ε :=
    fun j ↦ P.prob_correctInd_eq_zero_le (e j).1
  have hindQ : iIndepFun Q μ := by
    have hinj : Function.Injective (fun j : Fin A.card ↦ (e j).1) :=
      fun _ _ h ↦ e.injective (Subtype.ext h)
    have hpre : iIndepFun (fun j : Fin A.card ↦ P.predict (e j).1) μ :=
      hind.iIndepFun.precomp hinj
    have hcomp := hpre.comp
      (fun j (b : Bool) ↦ if b = decide ((e j).1 ∈ target) then (1 : ℝ) else 0)
      (fun _ ↦ measurable_of_finite _)
    have hQeq : (fun i ↦ (fun b : Bool ↦ if b = decide ((e i).1 ∈ target) then (1 : ℝ) else 0) ∘
        P.predict (e i).1) = Q := by
      ext j ω
      exact (P.correctInd_eq_ite (e j).1 ω).symm
    rwa [hQeq] at hcomp
  have hsum_eq : ∀ ω, (∑ i ∈ A, P.correctInd i ω) = ∑ j : Fin A.card, Q j ω := by
    intro ω
    rw [← Finset.sum_coe_sort A (fun i ↦ P.correctInd i ω)]
    exact (Equiv.sum_comp e (fun a : A ↦ P.correctInd a.1 ω)).symm
  have hev : {ω | (∑ i ∈ A, P.correctInd i ω) ≤ (1 / 2 + δ) * A.card} =
      {ω | (∑ j : Fin A.card, Q j ω) ≤ (1 / 2 + δ) * A.card} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hsum_eq]
  rw [hev]
  exact prob_sum_le_of_iIndepFun_general hδ hmeasQ hbinQ hprobQ hindQ

end Lemma2

/-! ### 2. Hypergeometric Concentration & Hoeffding–Serfling -/

section HypergeometricConcentration

/-- Elementary Bernoulli Hoeffding's lemma: for `p ∈ [0, 1]` and `α : ℝ`,
`p * exp (α * (1 - p)) + (1 - p) * exp (-α * p) ≤ exp (α ^ 2 / 8)`. -/
private lemma bernoulli_mgf_le {p α : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * Real.exp (α * (1 - p)) + (1 - p) * Real.exp (-(α * p)) ≤ Real.exp (α ^ 2 / 8) := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simp only [zero_mul, sub_zero, one_mul, zero_add, mul_zero, neg_zero, Real.exp_zero,
      Real.one_le_exp_iff]
    positivity
  rcases eq_or_lt_of_le hp1 with rfl | hp_lt1
  · simp only [sub_self, mul_zero, Real.exp_zero, mul_one, zero_mul, add_zero, Real.one_le_exp_iff]
    positivity
  have h1mp : 0 < 1 - p := by linarith
  let M : ℝ → ℝ := fun s ↦ p * Real.exp (s * (1 - p)) + (1 - p) * Real.exp (-(s * p))
  have hM_pos : ∀ s, 0 < M s := fun s ↦ by
    simp only [M]
    positivity
  let φ : ℝ → ℝ := fun s ↦ s ^ 2 / 8 - Real.log (M s)
  let q : ℝ → ℝ := fun s ↦ p * Real.exp (s * (1 - p)) / M s
  let φ' : ℝ → ℝ := fun s ↦ s / 4 - (q s - p)
  have hM_deriv : ∀ s, HasDerivAt M
      (p * (1 - p) * Real.exp (s * (1 - p)) - (1 - p) * p * Real.exp (-(s * p))) s := by
    intro s
    have h1 : HasDerivAt (fun t ↦ p * Real.exp (t * (1 - p)))
        (p * (Real.exp (s * (1 - p)) * (1 - p))) s := by
      have ha : HasDerivAt (fun t ↦ t * (1 - p)) (1 - p) s := by
        simpa using (hasDerivAt_id' s).mul_const (1 - p)
      exact (ha.exp).const_mul p
    have h2 : HasDerivAt (fun t ↦ (1 - p) * Real.exp (-(t * p)))
        ((1 - p) * (Real.exp (-(s * p)) * (-p))) s := by
      have ha : HasDerivAt (fun t ↦ -(t * p)) (-p) s := by
        simpa using ((hasDerivAt_id' s).mul_const p).fun_neg
      exact (ha.exp).const_mul (1 - p)
    convert h1.add h2 using 1
    ring
  have hφ_deriv : ∀ s, HasDerivAt φ (φ' s) s := by
    intro s
    have h1 : HasDerivAt (fun t ↦ t ^ 2 / 8) (s / 4) s := by
      have := (hasDerivAt_pow 2 s).div_const 8
      convert this using 1
      ring
    have h2 := (hM_deriv s).log (hM_pos s).ne'
    convert h1.sub h2 using 1
    simp only [φ', q, M]
    have hpos := (hM_pos s).ne'
    simp only [M] at hpos
    field_simp [hpos]
    ring
  have hφ'_deriv : ∀ s, HasDerivAt φ' (1 / 4 - q s * (1 - q s)) s := by
    intro s
    have h1 : HasDerivAt (fun t ↦ t / 4) (1 / 4) s := by
      simpa using (hasDerivAt_id' s).div_const 4
    have hnum : HasDerivAt (fun t ↦ p * Real.exp (t * (1 - p)))
        (p * (1 - p) * Real.exp (s * (1 - p))) s := by
      have ha : HasDerivAt (fun t ↦ t * (1 - p)) (1 - p) s := by
        simpa using (hasDerivAt_id' s).mul_const (1 - p)
      convert (ha.exp).const_mul p using 1
      ring
    have hq := hnum.div (hM_deriv s) (hM_pos s).ne'
    have hsub := h1.sub (hq.sub_const p)
    convert hsub using 1
    have hpos := (hM_pos s).ne'
    simp only [q, M] at hpos ⊢
    field_simp [hpos]
    ring
  have hφ'_mono : Monotone φ' := by
    refine monotone_of_deriv_nonneg (fun s ↦ (hφ'_deriv s).differentiableAt) fun s ↦ ?_
    rw [(hφ'_deriv s).deriv]
    have hsq : 0 ≤ (q s - 1 / 2) ^ 2 := sq_nonneg _
    nlinarith
  have hφ'0 : φ' 0 = 0 := by
    simp [φ', q, M]
  have hφ0 : φ 0 = 0 := by
    simp [φ, M]
  have hφ_nonneg : 0 ≤ φ α := by
    rcases le_total 0 α with hα | hα
    · have hmono : MonotoneOn φ (Set.Icc 0 α) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 α)
          (fun s _ ↦ (hφ_deriv s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hφ_deriv s).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ by
            rw [(hφ_deriv s).deriv, ← hφ'0]
            exact hφ'_mono (interior_subset hs).1)
      simpa [hφ0] using hmono ⟨le_rfl, hα⟩ ⟨hα, le_rfl⟩ hα
    · have hanti : AntitoneOn φ (Set.Icc α 0) :=
        antitoneOn_of_deriv_nonpos (convex_Icc α 0)
          (fun s _ ↦ (hφ_deriv s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hφ_deriv s).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ by
            rw [(hφ_deriv s).deriv, ← hφ'0]
            exact hφ'_mono (interior_subset hs).2)
      simpa [hφ0] using hanti ⟨le_rfl, hα⟩ ⟨hα, le_rfl⟩ hα
  have hlog_le : Real.log (M α) ≤ α ^ 2 / 8 := by
    simp only [φ] at hφ_nonneg
    linarith
  calc M α = Real.exp (Real.log (M α)) := (Real.exp_log (hM_pos α)).symm
    _ ≤ Real.exp (α ^ 2 / 8) := Real.exp_le_exp.mpr hlog_le

/-- Real-valued hypergeometric point mass shortcut:
`(hypergeometricMeasure N K n).real {j} = C(K, j) * C(N - K, n - j) / C(N, n)` when `j ≤ n`
and `K ≤ N`. -/
private lemma hg_real_singleton {N K n j : ℕ} (hK : K ≤ N) (hj : j ≤ n) :
    (hypergeometricMeasure N K n).real {j} =
      (K.choose j : ℝ) * ((N - K).choose (n - j) : ℝ) / (N.choose n : ℝ) := by
  rw [hypergeometricMeasure_real_singleton hK]
  simp [hj]

/-- One-step urn decomposition (Pascal recurrence) for hypergeometric weights:
for `1 ≤ t ≤ n` and `m ≤ n`, the hypergeometric mass of `j` equals the mixture of drawing a
marked ball (prob `m / n`) and an unmarked ball (prob `(n - m) / n`). -/
private lemma hg_urn_recurrence {n t m j : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n) (hmn : m ≤ n) :
    (hypergeometricMeasure n m t).real {j} =
      ((m : ℝ) / n) * (if 1 ≤ j ∧ 1 ≤ m then
        (hypergeometricMeasure (n - 1) (m - 1) (t - 1)).real {j - 1} else 0) +
      (((n - m : ℕ) : ℝ) / n) * (if m ≤ n - 1 then
        (hypergeometricMeasure (n - 1) m (t - 1)).real {j} else 0) := by
  have hn1 : 1 ≤ n := ht1.trans htn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hch_pos : (0 : ℝ) < (n.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos htn)
  have hch1_pos : (0 : ℝ) < ((n - 1).choose (t - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hchoose_nt : (n : ℝ) * ((n - 1).choose (t - 1) : ℝ) = (t : ℝ) * (n.choose t : ℝ) := by
    have hnat : n * (n - 1).choose (t - 1) = t * n.choose t := by
      cases n with
      | zero => omega
      | succ n' =>
        cases t with
        | zero => omega
        | succ t' =>
          simpa [mul_comm] using Nat.add_one_mul_choose_eq n' t'
    exact_mod_cast hnat
  by_cases hjt : j ≤ t
  · rw [hg_real_singleton hmn hjt]
    have hterm1 : ((m : ℝ) / n) * (if 1 ≤ j ∧ 1 ≤ m then
        (hypergeometricMeasure (n - 1) (m - 1) (t - 1)).real {j - 1} else 0) =
        ((j : ℝ) / t) * ((m.choose j : ℝ) * ((n - m).choose (t - j) : ℝ) / (n.choose t : ℝ)) := by
      split_ifs with hjm
      · rcases hjm with ⟨hj1, hm1⟩
        rw [hg_real_singleton (by omega) (by omega)]
        have hsub1 : n - 1 - (m - 1) = n - m := by omega
        have hsub2 : t - 1 - (j - 1) = t - j := by omega
        rw [hsub1, hsub2]
        have hch_mj : (m : ℝ) * ((m - 1).choose (j - 1) : ℝ) = (j : ℝ) * (m.choose j : ℝ) := by
          have hnat : m * (m - 1).choose (j - 1) = j * m.choose j := by
            cases m with
            | zero => omega
            | succ m' =>
              cases j with
              | zero => omega
              | succ j' =>
                simpa [mul_comm] using Nat.add_one_mul_choose_eq m' j'
          exact_mod_cast hnat
        have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
        field_simp [hn_pos.ne', ht_pos.ne', hch_pos.ne', hch1_pos.ne']
        have h1 : ((m : ℝ) * ((m - 1).choose (j - 1) : ℝ)) * ((t : ℝ) * (n.choose t : ℝ)) =
            ((j : ℝ) * (m.choose j : ℝ)) * ((n : ℝ) * ((n - 1).choose (t - 1) : ℝ)) := by
          rw [hch_mj, hchoose_nt]
        linear_combination ((n - m).choose (t - j) : ℝ) * h1
      · push Not at hjm
        rcases Nat.eq_zero_or_pos j with rfl | hj1
        · simp
        · have hm0 : m = 0 := by
            have := hjm hj1
            omega
          subst hm0
          have hch0 : Nat.choose 0 j = 0 := Nat.choose_eq_zero_of_lt hj1
          simp [hch0]
    have hterm2 : (((n - m : ℕ) : ℝ) / n) * (if m ≤ n - 1 then
        (hypergeometricMeasure (n - 1) m (t - 1)).real {j} else 0) =
        (((t - j : ℕ) : ℝ) / t) *
          ((m.choose j : ℝ) * ((n - m).choose (t - j) : ℝ) / (n.choose t : ℝ)) := by
      split_ifs with hmn1
      · by_cases hjt1 : j ≤ t - 1
        · rw [hg_real_singleton hmn1 hjt1]
          have hsub1 : n - 1 - m = n - m - 1 := by omega
          have hsub2 : t - 1 - j = t - j - 1 := by omega
          rw [hsub1, hsub2]
          have hch_nm : ((n - m : ℕ) : ℝ) * ((n - m - 1).choose (t - j - 1) : ℝ) =
              ((t - j : ℕ) : ℝ) * ((n - m).choose (t - j) : ℝ) := by
            have hnm1 : 1 ≤ n - m := by omega
            have htj1 : 1 ≤ t - j := by omega
            have hnat : (n - m) * (n - m - 1).choose (t - j - 1) =
                (t - j) * (n - m).choose (t - j) := by
              obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' hnm1
              obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' htj1
              rw [ha, hb]
              simpa [mul_comm] using Nat.add_one_mul_choose_eq a b
            exact_mod_cast hnat
          have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
          field_simp [hn_pos.ne', ht_pos.ne', hch_pos.ne', hch1_pos.ne']
          have h1 : (((n - m : ℕ) : ℝ) * ((n - m - 1).choose (t - j - 1) : ℝ)) *
              ((t : ℝ) * (n.choose t : ℝ)) =
              (((t - j : ℕ) : ℝ) * ((n - m).choose (t - j) : ℝ)) *
              ((n : ℝ) * ((n - 1).choose (t - 1) : ℝ)) := by
            rw [hch_nm, hchoose_nt]
          linear_combination (m.choose j : ℝ) * h1
        · have hjeqt : j = t := by omega
          subst hjeqt
          rw [hypergeometricMeasure_real_singleton hmn1]
          simp [hjt1]
      · have hmeqn : m = n := by omega
        subst hmeqn
        by_cases hjeqt : j = t
        · subst hjeqt; simp
        · have htj : 0 < t - j := by omega
          have hch0 : Nat.choose 0 (t - j) = 0 := Nat.choose_eq_zero_of_lt htj
          simp [hch0]
    rw [hterm1, hterm2]
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
    have hsum_j : (j : ℝ) / t + ((t - j : ℕ) : ℝ) / t = 1 := by
      rw [← add_div, Nat.cast_sub hjt]
      field_simp [ht_pos.ne']
      ring
    calc (m.choose j : ℝ) * ((n - m).choose (t - j) : ℝ) / (n.choose t : ℝ)
        = 1 * ((m.choose j : ℝ) * ((n - m).choose (t - j) : ℝ) / (n.choose t : ℝ)) := by ring
      _ = ((j : ℝ) / t + ((t - j : ℕ) : ℝ) / t) *
            ((m.choose j : ℝ) * ((n - m).choose (t - j) : ℝ) / (n.choose t : ℝ)) := by rw [hsum_j]
      _ = _ := by ring
  · rw [hypergeometricMeasure_real_singleton hmn]
    simp only [hjt, ↓reduceIte]
    have h1 : (if 1 ≤ j ∧ 1 ≤ m then
        (hypergeometricMeasure (n - 1) (m - 1) (t - 1)).real {j - 1} else 0) = 0 := by
      split_ifs with h
      · rw [hypergeometricMeasure_real_singleton (by omega)]
        simp [show ¬ j - 1 ≤ t - 1 by omega]
      · rfl
    have h2 : (if m ≤ n - 1 then
        (hypergeometricMeasure (n - 1) m (t - 1)).real {j} else 0) = 0 := by
      split_ifs with h
      · rw [hypergeometricMeasure_real_singleton h]
        simp [show ¬ j ≤ t - 1 by omega]
      · rfl
    rw [h1, h2]
    ring

/-- Sub-Gaussian MGF bound for the hypergeometric distribution (`hypergeometricMeasure n m t`):
for all `t ≤ n`, `m ≤ n`, and `lam : ℝ`,
`∑ j ≤ t, P[X = j] * exp(lam * (j - t * m / n)) ≤ exp(t * lam ^ 2 / 8)`. -/
theorem hypergeometric_mgf_le (t : ℕ) :
    ∀ {n m : ℕ}, t ≤ n → m ≤ n → ∀ lam : ℝ,
      ∑ j ∈ Finset.range (t + 1),
        (hypergeometricMeasure n m t).real {j} *
          Real.exp (lam * ((j : ℝ) - (t : ℝ) * m / n)) ≤
        Real.exp ((t : ℝ) * lam ^ 2 / 8) := by
  induction t with
  | zero =>
    intro n m _ hmn lam
    simp [hypergeometricMeasure_zero_sample hmn]
  | succ t ih =>
    intro n m htn hmn lam
    have ht1 : 1 ≤ t + 1 := Nat.succ_pos t
    have hn1 : 1 ≤ n := ht1.trans htn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    -- Edge case `t + 1 = n`: full sample, Dirac at `m`!
    by_cases hfull : t + 1 = n
    · subst hfull
      rw [hypergeometricMeasure_full_sample hmn]
      have hsum : ∑ j ∈ Finset.range (t + 1 + 1),
          (Measure.dirac m).real {j} *
            Real.exp (lam * ((j : ℝ) - ((t + 1 : ℕ) : ℝ) * m / (t + 1 : ℕ))) =
          Real.exp (lam * ((m : ℝ) - ((t + 1 : ℕ) : ℝ) * m / (t + 1 : ℕ))) := by
        rw [Finset.sum_eq_single m]
        · simp [Measure.real]
        · intro j _ hjm
          simp [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton _),
            Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (Ne.symm hjm))]
        · intro hm_not
          exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hmn)) hm_not
      rw [hsum]
      have hzero : (m : ℝ) - ((t + 1 : ℕ) : ℝ) * m / (t + 1 : ℕ) = 0 := by
        field_simp [hn_pos.ne']
        ring
      rw [hzero, mul_zero, Real.exp_zero, Real.one_le_exp_iff]
      positivity
    · -- Main inductive step: `t + 1 < n`, so `n ≥ 2` and `n - 1 ≥ 1`.
      have hlt : t + 1 < n := lt_of_le_of_ne htn hfull
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      set p : ℝ := (m : ℝ) / n
      have hp0 : 0 ≤ p := by positivity
      have hp1 : p ≤ 1 := by
        simp only [p]
        rw [div_le_one hn_pos]
        exact_mod_cast hmn
      have h1mp_eq : ((n - m : ℕ) : ℝ) / n = 1 - p := by
        rw [Nat.cast_sub hmn, sub_div, div_self hn_pos.ne']
      set factor : ℝ := ((n - (t + 1) : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)
      have hfac0 : 0 ≤ factor := by positivity
      have hfac1 : factor ≤ 1 := by
        simp only [factor]
        rw [div_le_one hn1_pos]
        exact_mod_cast (show n - (t + 1) ≤ n - 1 by omega)
      -- Split the sum using `hg_urn_recurrence`.
      have hsplit :
          ∑ j ∈ Finset.range (t + 1 + 1),
            (hypergeometricMeasure n m (t + 1)).real {j} *
              Real.exp (lam * ((j : ℝ) - ((t + 1 : ℕ) : ℝ) * m / n)) =
          p * (∑ j ∈ Finset.range (t + 1 + 1),
            (if 1 ≤ j ∧ 1 ≤ m then
              (hypergeometricMeasure (n - 1) (m - 1) t).real {j - 1} else 0) *
              Real.exp (lam * ((j : ℝ) - ((t + 1 : ℕ) : ℝ) * m / n))) +
          (1 - p) * (∑ j ∈ Finset.range (t + 1 + 1),
            (if m ≤ n - 1 then
              (hypergeometricMeasure (n - 1) m t).real {j} else 0) *
              Real.exp (lam * ((j : ℝ) - ((t + 1 : ℕ) : ℝ) * m / n))) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hg_urn_recurrence ht1 htn hmn, h1mp_eq]
        simp only [Nat.add_sub_cancel, p]
        ring
      rw [hsplit]
      -- Bound the first sum (marked ball drawn first).
      have hsum1 :
          p * (∑ j ∈ Finset.range (t + 1 + 1),
            (if 1 ≤ j ∧ 1 ≤ m then
              (hypergeometricMeasure (n - 1) (m - 1) t).real {j - 1} else 0) *
              Real.exp (lam * ((j : ℝ) - ((t + 1 : ℕ) : ℝ) * m / n))) ≤
          p * Real.exp (lam * factor * (1 - p)) * Real.exp ((t : ℝ) * lam ^ 2 / 8) := by
        rcases Nat.eq_zero_or_pos m with rfl | hm1
        · simp [p]
        · have hshift : ∀ j' : ℕ,
              ((j' + 1 : ℕ) : ℝ) - ((t + 1 : ℕ) : ℝ) * m / n =
                ((j' : ℝ) - (t : ℝ) * ((m - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) +
                  factor * (1 - p) := by
            intro j'
            simp only [factor, p]
            rw [Nat.cast_sub hm1, Nat.cast_sub hn1, Nat.cast_sub htn]
            push_cast
            have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
              have : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
              linarith
            field_simp [hn_pos.ne', hn1_ne]
            ring
          have hreindex :
              ∑ j ∈ Finset.range (t + 1 + 1),
                (if 1 ≤ j ∧ 1 ≤ m then
                  (hypergeometricMeasure (n - 1) (m - 1) t).real {j - 1} else 0) *
                  Real.exp (lam * ((j : ℝ) - ((t + 1 : ℕ) : ℝ) * m / n)) =
              Real.exp (lam * factor * (1 - p)) *
                ∑ j' ∈ Finset.range (t + 1),
                  (hypergeometricMeasure (n - 1) (m - 1) t).real {j'} *
                    Real.exp (lam * ((j' : ℝ) - (t : ℝ) * ((m - 1 : ℕ) : ℝ) /
                      ((n - 1 : ℕ) : ℝ))) := by
            rw [Finset.sum_range_succ']
            have h0 : (if 1 ≤ (0 : ℕ) ∧ 1 ≤ m then
                (hypergeometricMeasure (n - 1) (m - 1) t).real {0 - 1} else 0) *
                Real.exp (lam * (((0 : ℕ) : ℝ) - ((t + 1 : ℕ) : ℝ) * m / n)) = 0 := by
              simp
            rw [h0, add_zero, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j' _ ↦ ?_
            have hcond : 1 ≤ j' + 1 ∧ 1 ≤ m := ⟨Nat.succ_pos j', hm1⟩
            simp only [hcond.1, hcond.2, and_self, ↓reduceIte, Nat.add_sub_cancel]
            rw [hshift j', mul_add, Real.exp_add, ← mul_assoc lam factor]
            ring
          rw [hreindex, ← mul_assoc]
          refine mul_le_mul_of_nonneg_left (ih (by omega) (by omega) lam) (by positivity)
      -- Bound the second sum (unmarked ball drawn first).
      have hsum2 :
          (1 - p) * (∑ j ∈ Finset.range (t + 1 + 1),
            (if m ≤ n - 1 then
              (hypergeometricMeasure (n - 1) m t).real {j} else 0) *
              Real.exp (lam * ((j : ℝ) - ((t + 1 : ℕ) : ℝ) * m / n))) ≤
          (1 - p) * Real.exp (-(lam * factor * p)) * Real.exp ((t : ℝ) * lam ^ 2 / 8) := by
        by_cases hmn1 : m ≤ n - 1
        · have hshift : ∀ j : ℕ,
              (j : ℝ) - ((t + 1 : ℕ) : ℝ) * m / n =
                ((j : ℝ) - (t : ℝ) * m / ((n - 1 : ℕ) : ℝ)) - factor * p := by
            intro j
            simp only [factor, p]
            rw [Nat.cast_sub hn1, Nat.cast_sub htn]
            push_cast
            have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
              have : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
              linarith
            field_simp [hn_pos.ne', hn1_ne]
            ring
          have hlast : (hypergeometricMeasure (n - 1) m t).real {t + 1} = 0 := by
            rw [hypergeometricMeasure_real_singleton hmn1]
            simp
          have hreindex :
              ∑ j ∈ Finset.range (t + 1 + 1),
                (if m ≤ n - 1 then
                  (hypergeometricMeasure (n - 1) m t).real {j} else 0) *
                  Real.exp (lam * ((j : ℝ) - ((t + 1 : ℕ) : ℝ) * m / n)) =
              Real.exp (-(lam * factor * p)) *
                ∑ j ∈ Finset.range (t + 1),
                  (hypergeometricMeasure (n - 1) m t).real {j} *
                    Real.exp (lam * ((j : ℝ) - (t : ℝ) * m / ((n - 1 : ℕ) : ℝ))) := by
            rw [Finset.sum_range_succ]
            simp only [hmn1, ↓reduceIte, hlast, zero_mul, add_zero, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hshift j, mul_sub, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg,
              ← mul_assoc lam factor]
            ring
          rw [hreindex, ← mul_assoc]
          refine mul_le_mul_of_nonneg_left (ih (by omega) hmn1 lam) (by positivity)
        · have hmeq : m = n := by omega
          have hp_one : 1 - p = 0 := by
            simp only [p, hmeq, div_self hn_pos.ne', sub_self]
          simp [hp_one]
      have hbern := bernoulli_mgf_le (α := lam * factor) hp0 hp1
      have hfac_sq : (lam * factor) ^ 2 / 8 ≤ lam ^ 2 / 8 := by
        have hfs : factor ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg lam]
      calc p * (∑ j ∈ Finset.range (t + 1 + 1), _) + (1 - p) * (∑ j ∈ Finset.range (t + 1 + 1), _)
          ≤ p * Real.exp (lam * factor * (1 - p)) * Real.exp ((t : ℝ) * lam ^ 2 / 8) +
              (1 - p) * Real.exp (-(lam * factor * p)) * Real.exp ((t : ℝ) * lam ^ 2 / 8) :=
            add_le_add hsum1 hsum2
        _ = (p * Real.exp (lam * factor * (1 - p)) + (1 - p) * Real.exp (-(lam * factor * p))) *
              Real.exp ((t : ℝ) * lam ^ 2 / 8) := by ring
        _ ≤ Real.exp ((lam * factor) ^ 2 / 8) * Real.exp ((t : ℝ) * lam ^ 2 / 8) :=
            mul_le_mul_of_nonneg_right hbern (Real.exp_pos _).le
        _ ≤ Real.exp (lam ^ 2 / 8) * Real.exp ((t : ℝ) * lam ^ 2 / 8) :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hfac_sq) (Real.exp_pos _).le
        _ = Real.exp (((t + 1 : ℕ) : ℝ) * lam ^ 2 / 8) := by
            rw [← Real.exp_add]
            congr 1
            push_cast
            ring

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (m : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, m i) A = ∑ i ∈ s, m i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, add_apply, ih, Finset.sum_insert hi]

/-- **Hoeffding–Serfling right-tail inequality** for the hypergeometric distribution
(`main.tex:910-913`): for `1 ≤ t ≤ n`, `m ≤ n`, and `u ≥ 0`,
`(hypergeometricMeasure n m t).real {j | t * m / n + u ≤ j} ≤ exp (-2 * u ^ 2 / t)`. -/
theorem hypergeometric_hoeffding_serfling {n t m : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n)
    (hmn : m ≤ n) {u : ℝ} (hu : 0 ≤ u) :
    (hypergeometricMeasure n m t).real {j : ℕ | (t : ℝ) * m / n + u ≤ j} ≤
      Real.exp (-2 * u ^ 2 / t) := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
  set lam : ℝ := 4 * u / t
  have hlam : 0 ≤ lam := by positivity
  -- Express measure of tail set as a finite sum over `Finset.range (t + 1)`.
  let Tset : Finset ℕ := (Finset.range (t + 1)).filter fun j : ℕ ↦ (t : ℝ) * m / n + u ≤ (j : ℝ)
  have htail_eq :
      (hypergeometricMeasure n m t).real {j : ℕ | (t : ℝ) * m / n + u ≤ j} =
        ∑ j ∈ Tset, (hypergeometricMeasure n m t).real {j} := by
    have hmeas_sum := hypergeometricMeasure_eq_sum_dirac (n := t) hmn
    have hset :
        (hypergeometricMeasure n m t) {j : ℕ | (t : ℝ) * m / n + u ≤ j} =
          ∑ j ∈ Tset, hypergeometricWeight n m t j := by
      rw [hmeas_sum, measure_finset_sum_apply, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete]
      by_cases hj : (t : ℝ) * m / n + u ≤ (j : ℝ)
      · simp [Set.indicator_of_mem, hj]
      · simp [Set.indicator_of_notMem, hj]
    rw [Measure.real, hset, ENNReal.toReal_sum (fun j _ ↦ hypergeometricWeight_ne_top n m t j htn)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Measure.real, hypergeometricMeasure_singleton hmn]
  have hmarkov :
      Real.exp (lam * u) *
        (hypergeometricMeasure n m t).real {j : ℕ | (t : ℝ) * m / n + u ≤ j} ≤
      ∑ j ∈ Finset.range (t + 1),
        (hypergeometricMeasure n m t).real {j} *
          Real.exp (lam * ((j : ℝ) - (t : ℝ) * m / n)) := by
    rw [htail_eq, Finset.mul_sum]
    calc ∑ j ∈ Tset, Real.exp (lam * u) * (hypergeometricMeasure n m t).real {j}
        ≤ ∑ j ∈ Tset,
            (hypergeometricMeasure n m t).real {j} *
              Real.exp (lam * ((j : ℝ) - (t : ℝ) * m / n)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hju : u ≤ (j : ℝ) - (t : ℝ) * m / n := by
            linarith [(Finset.mem_filter.mp hj).2]
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hju hlam)) measureReal_nonneg
      _ ≤ ∑ j ∈ Finset.range (t + 1),
            (hypergeometricMeasure n m t).real {j} *
              Real.exp (lam * ((j : ℝ) - (t : ℝ) * m / n)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
          intro j _ _
          positivity
  have hmgf := hypergeometric_mgf_le t htn hmn lam
  have hcomb := hmarkov.trans hmgf
  have hexp_pos : 0 < Real.exp (lam * u) := Real.exp_pos _
  have hdiv :
      (hypergeometricMeasure n m t).real {j : ℕ | (t : ℝ) * m / n + u ≤ j} ≤
        Real.exp ((t : ℝ) * lam ^ 2 / 8) / Real.exp (lam * u) := by
    rw [le_div_iff₀ hexp_pos, mul_comm]
    exact hcomb
  rw [← Real.exp_sub] at hdiv
  convert hdiv using 2
  simp only [lam]
  field_simp [ht_pos.ne']
  ring

/-- Upper bound `Var(Y) ≤ t / 4` for `Y ~ hypergeometricMeasure k k₁ t` with `1 ≤ t ≤ k` and
`k₁ ≤ k`. -/
private lemma hypergeometric_variance_le_div_four {k t k₁ : ℕ} (ht1 : 1 ≤ t) (htk : t ≤ k)
    (hk₁ : k₁ ≤ k) :
    variance id ((hypergeometricMeasure k k₁ t).map (Nat.cast : ℕ → ℝ)) ≤ (t : ℝ) / 4 := by
  rw [variance_id_map_cast_hypergeometricMeasure hk₁ htk]
  by_cases hk2 : 2 ≤ k
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      linarith
    have hquad : ((k₁ : ℝ) / k) * (1 - (k₁ : ℝ) / k) ≤ 1 / 4 := by
      nlinarith [sq_nonneg ((k₁ : ℝ) / k - 1 / 2)]
    have hfrac : ((k : ℝ) - t) / ((k : ℝ) - 1) ≤ 1 := by
      rw [div_le_one hk1_pos]
      have : (1 : ℝ) ≤ t := by exact_mod_cast ht1
      linarith
    have hfrac0 : 0 ≤ ((k : ℝ) - t) / ((k : ℝ) - 1) := by
      have : (t : ℝ) ≤ k := by exact_mod_cast htk
      exact div_nonneg (by linarith) hk1_pos.le
    have hprod_nonneg : 0 ≤ ((k₁ : ℝ) / k) * (1 - (k₁ : ℝ) / k) := by
      have h1 : 0 ≤ (k₁ : ℝ) / k := by positivity
      have h2 : (k₁ : ℝ) / k ≤ 1 := by
        rw [div_le_one hk_pos]
        exact_mod_cast hk₁
      nlinarith
    have h1 : ((k₁ : ℝ) / k) * (1 - (k₁ : ℝ) / k) * (((k : ℝ) - t) / ((k : ℝ) - 1)) ≤ 1 / 4 := by
      nlinarith
    have ht_nonneg : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    calc (t : ℝ) * ((k₁ : ℝ) / k) * (1 - (k₁ : ℝ) / k) * (((k : ℝ) - t) / ((k : ℝ) - 1))
        = (t : ℝ) * (((k₁ : ℝ) / k) * (1 - (k₁ : ℝ) / k) * (((k : ℝ) - t) / ((k : ℝ) - 1))) := by
            ring
      _ ≤ (t : ℝ) * (1 / 4) := mul_le_mul_of_nonneg_left h1 ht_nonneg
      _ = (t : ℝ) / 4 := by ring
  · have hkeq : k = 1 := by omega
    subst hkeq
    simp only [Nat.cast_one, sub_self, div_zero, mul_zero]
    positivity

/-- Lower bound on the mode mass of `hypergeometricMeasure k k₁ t`:
there exists `t₁ ≤ t` maximizing the point mass such that
`t₁ ≤ k₁`, `t - t₁ ≤ k - k₁`, `1 / (4 * √t) ≤ P[Y = t₁]`, and `t * k₁ / k - 1 ≤ t₁`. -/
private lemma exists_hypergeometric_mode {k t k₁ : ℕ} (ht1 : 1 ≤ t) (htk : t ≤ k)
    (hk₁ : k₁ ≤ k) :
    ∃ t₁ ≤ t, t₁ ≤ k₁ ∧ t - t₁ ≤ k - k₁ ∧
      1 / (4 * Real.sqrt t) ≤ (hypergeometricMeasure k k₁ t).real {t₁} ∧
      (t : ℝ) * k₁ / k - 1 ≤ t₁ := by
  have : IsProbabilityMeasure (hypergeometricMeasure k k₁ t) :=
    isProbabilityMeasure_hypergeometricMeasure hk₁ htk
  have hne : (Finset.range (t + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos t)⟩
  obtain ⟨t₁, ht₁_mem, ht₁_max⟩ := Finset.exists_max_image (Finset.range (t + 1))
    (fun y ↦ (hypergeometricMeasure k k₁ t).real {y}) hne
  have ht₁_le : t₁ ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₁_mem)
  -- Step 1: Chebyshev lower bound `1 / (4 * √t) ≤ P[Y = t₁]`.
  have hprob_ge : 1 / (4 * Real.sqrt t) ≤ (hypergeometricMeasure k k₁ t).real {t₁} := by
    have hnatMeas : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_top
    set μY : Measure ℝ := (hypergeometricMeasure k k₁ t).map (Nat.cast : ℕ → ℝ)
    have : IsProbabilityMeasure μY :=
      (Measure.isProbabilityMeasure_map_iff hnatMeas.aemeasurable).mpr inferInstance
    set mY : ℝ := ∫ x, x ∂μY
    have hmY_eq : mY = (t : ℝ) * k₁ / k := by
      simp only [mY, μY]
      exact integral_id_map_cast_hypergeometricMeasure hk₁ htk
    have hmemLp : MemLp (id : ℝ → ℝ) 2 μY := by
      have hbd : ∀ᵐ x ∂μY, x ∈ Set.Icc (0 : ℝ) t := by
        refine (ae_map_iff hnatMeas.aemeasurable measurableSet_Icc).mpr ?_
        have hsupp : ∀ᵐ y ∂hypergeometricMeasure k k₁ t, y ≤ t := by
          rw [ae_iff]
          have hsum := hypergeometricMeasure_eq_sum_dirac (n := t) hk₁
          rw [hsum, measure_finset_sum_apply]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete]
          simp [Set.indicator_of_notMem, hjt]
        filter_upwards [hsupp] with y hy
        exact ⟨Nat.cast_nonneg y, Nat.cast_le.mpr hy⟩
      exact memLp_of_bounded hbd measurable_id.aestronglyMeasurable 2
    have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht1)
    have hcheb := meas_ge_le_variance_div_sq hmemLp hsqrt_pos
    have hvar := hypergeometric_variance_le_div_four ht1 htk hk₁
    have htail : μY.real {x : ℝ | Real.sqrt t ≤ |x - mY|} ≤ 1 / 4 := by
      have h1 : μY.real {x : ℝ | Real.sqrt t ≤ |x - mY|} ≤
          variance id μY / (Real.sqrt t) ^ 2 := by
        rw [Measure.real]
        exact ENNReal.toReal_le_of_le_ofReal
          (div_nonneg (variance_nonneg id μY) (sq_nonneg _)) hcheb
      rw [Real.sq_sqrt (Nat.cast_nonneg t)] at h1
      calc μY.real {x : ℝ | Real.sqrt t ≤ |x - mY|}
          ≤ variance id μY / t := h1
        _ ≤ ((t : ℝ) / 4) / t := div_le_div_of_nonneg_right hvar (Nat.cast_nonneg t)
        _ = 1 / 4 := by
            have ht_ne : (t : ℝ) ≠ 0 := (Nat.cast_pos.mpr ht1).ne'
            field_simp [ht_ne]
    -- Complement probability on `{y : ℕ | |y - mY| < √t}` is `≥ 3/4`.
    let S : Finset ℕ := (Finset.range (t + 1)).filter fun y ↦ |(y : ℝ) - mY| < Real.sqrt t
    have hS_prob : (3 / 4 : ℝ) ≤ ∑ y ∈ S, (hypergeometricMeasure k k₁ t).real {y} := by
      have habsMeas : Measurable (fun x : ℝ ↦ |x - mY|) :=
        continuous_abs.measurable.comp (measurable_id.sub measurable_const)
      have hms : MeasurableSet {x : ℝ | Real.sqrt t ≤ |x - mY|} :=
        measurableSet_le measurable_const habsMeas
      have hcompl : (3 / 4 : ℝ) ≤ μY.real {x : ℝ | |x - mY| < Real.sqrt t} := by
        have heq : {x : ℝ | |x - mY| < Real.sqrt t} = ({x : ℝ | Real.sqrt t ≤ |x - mY|})ᶜ := by
          ext x
          simp
        rw [heq, probReal_compl_eq_one_sub hms]
        linarith
      have hmap_eq : μY.real {x : ℝ | |x - mY| < Real.sqrt t} =
          ∑ y ∈ S, (hypergeometricMeasure k k₁ t).real {y} := by
        have hms' : MeasurableSet {x : ℝ | |x - mY| < Real.sqrt t} :=
          measurableSet_lt habsMeas measurable_const
        rw [Measure.real, Measure.map_apply hnatMeas hms']
        have hsum := hypergeometricMeasure_eq_sum_dirac (n := t) hk₁
        have heq_m : (hypergeometricMeasure k k₁ t)
            ((Nat.cast : ℕ → ℝ) ⁻¹' {x : ℝ | |x - mY| < Real.sqrt t}) =
            ∑ y ∈ S, hypergeometricWeight k k₁ t y := by
          rw [hsum, measure_finset_sum_apply, Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete]
          by_cases hj : |(j : ℝ) - mY| < Real.sqrt t
          · simp [Set.indicator_of_mem, hj]
          · simp [Set.indicator_of_notMem, hj]
        rw [heq_m, ENNReal.toReal_sum (fun j _ ↦ hypergeometricWeight_ne_top k k₁ t j htk)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Measure.real, hypergeometricMeasure_singleton hk₁]
      linarith
    -- Upper bound `#S ≤ 3 * √t`.
    have hS_card : (S.card : ℝ) ≤ 3 * Real.sqrt t := by
      by_cases hSne : S.Nonempty
      · obtain ⟨yMin, hyMin_mem, hyMin_le⟩ := Finset.exists_min_image S id hSne
        obtain ⟨yMax, hyMax_mem, hyMax_ge⟩ := Finset.exists_max_image S id hSne
        have hsub : S ⊆ Finset.Icc yMin yMax := fun y hy ↦
          Finset.mem_Icc.mpr ⟨hyMin_le y hy, hyMax_ge y hy⟩
        have hy_le : yMin ≤ yMax := hyMin_le yMax hyMax_mem
        have hcard_le : S.card ≤ yMax - yMin + 1 := by
          have h1 : S.card ≤ yMax + 1 - yMin := by
            simpa [Nat.card_Icc] using Finset.card_le_card hsub
          omega
        have hyMin_in := (Finset.mem_filter.mp hyMin_mem).2
        have hyMax_in := (Finset.mem_filter.mp hyMax_mem).2
        have hdiff_lt : ((yMax - yMin : ℕ) : ℝ) < 2 * Real.sqrt t := by
          rw [Nat.cast_sub hy_le]
          have h1 := (abs_lt.mp hyMin_in).1
          have h2 := (abs_lt.mp hyMax_in).2
          linarith
        have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt t := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by exact_mod_cast ht1)
        have hcard_real : (S.card : ℝ) ≤ ((yMax - yMin : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]
        simp only [Finset.card_empty, Nat.cast_zero]
        positivity
    have hsum_le : ∑ y ∈ S, (hypergeometricMeasure k k₁ t).real {y} ≤
        (S.card : ℝ) * (hypergeometricMeasure k k₁ t).real {t₁} := by
      calc ∑ y ∈ S, (hypergeometricMeasure k k₁ t).real {y}
          ≤ ∑ _y ∈ S, (hypergeometricMeasure k k₁ t).real {t₁} :=
            Finset.sum_le_sum fun y hy ↦ ht₁_max y (Finset.mem_filter.mp hy).1
        _ = (S.card : ℝ) * (hypergeometricMeasure k k₁ t).real {t₁} := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have h34 : (3 / 4 : ℝ) ≤ (3 * Real.sqrt t) * (hypergeometricMeasure k k₁ t).real {t₁} := by
      calc (3 / 4 : ℝ)
          ≤ (S.card : ℝ) * (hypergeometricMeasure k k₁ t).real {t₁} := hS_prob.trans hsum_le
        _ ≤ (3 * Real.sqrt t) * (hypergeometricMeasure k k₁ t).real {t₁} :=
            mul_le_mul_of_nonneg_right hS_card measureReal_nonneg
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- Step 2: Since `P[Y = t₁] > 0`, `t₁` lies in the support (`t₁ ≤ k₁` and `t - t₁ ≤ k - k₁`).
  have ht₁_pos : 0 < (hypergeometricMeasure k k₁ t).real {t₁} :=
    lt_of_lt_of_le (by positivity) hprob_ge
  have ht₁_ne_zero : hypergeometricMeasure k k₁ t {t₁} ≠ 0 := by
    intro h0
    simp [Measure.real, h0] at ht₁_pos
  have hsupp := (hypergeometricMeasure_singleton_ne_zero_iff hk₁ t₁).mp ht₁_ne_zero
  -- Step 3: Exact consecutive-ratio bound gives `t₁ ≥ t * k₁ / k - 1`.
  have hmode_ge : (t : ℝ) * k₁ / k - 1 ≤ t₁ := by
    by_contra hlt
    push Not at hlt
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (ht1.trans htk)
    -- Show `(t₁ + 1) * (k + 2) < (t + 1) * (k₁ + 1)`!
    have hmean_lt : (t : ℝ) * k₁ / k < ((t : ℝ) + 1) * ((k₁ : ℝ) + 1) / ((k : ℝ) + 2) := by
      rw [div_lt_div_iff₀ hk_pos (by positivity)]
      have ht_le_k : (t : ℝ) ≤ k := by exact_mod_cast htk
      have hk1_le_k : (k₁ : ℝ) ≤ k := by exact_mod_cast hk₁
      nlinarith
    have hstep_lt : ((t₁ : ℝ) + 1) * ((k : ℝ) + 2) < ((t : ℝ) + 1) * ((k₁ : ℝ) + 1) := by
      have h1 : (t₁ : ℝ) + 1 < ((t : ℝ) + 1) * ((k₁ : ℝ) + 1) / ((k : ℝ) + 2) := by linarith
      rwa [lt_div_iff₀ (by positivity)] at h1
    have hstep_nat : (t₁ + 1) * (k + 2) < (t + 1) * (k₁ + 1) := by exact_mod_cast hstep_lt
    -- Deduce `t₁ + 1 ≤ t` and `t₁ + 1 ≤ k₁`, so `t₁ + 1 ∈ range (t + 1)`.
    have ht1_lt_t : t₁ < t := by nlinarith
    have ht1_lt_k1 : t₁ < k₁ := by nlinarith
    -- Now compare `P[Y = t₁ + 1]` and `P[Y = t₁]` via exact binomial identity!
    have hmax_step := ht₁_max (t₁ + 1) (Finset.mem_range.mpr (by omega))
    rw [hg_real_singleton hk₁ ht₁_le, hg_real_singleton hk₁ (by omega)] at hmax_step
    have hch_kt : (0 : ℝ) < (k.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos htk)
    have hnum_le :
        (k₁.choose (t₁ + 1) : ℝ) * ((k - k₁).choose (t - (t₁ + 1)) : ℝ) ≤
          (k₁.choose t₁ : ℝ) * ((k - k₁).choose (t - t₁) : ℝ) := by
      exact (div_le_div_iff_of_pos_right hch_kt).mp hmax_step
    -- Multiply by `(t₁ + 1) * (k - k₁ - (t - (t₁ + 1)))`? Wait: use natural-number identities!
    have hch1 : k₁.choose (t₁ + 1) * (t₁ + 1) = k₁.choose t₁ * (k₁ - t₁) :=
      Nat.choose_succ_right_eq k₁ t₁
    have hsub_eq : t - t₁ = (t - (t₁ + 1)) + 1 := by omega
    have hch2 : (k - k₁).choose (t - t₁) * (t - t₁) =
        (k - k₁).choose (t - (t₁ + 1)) * (k - k₁ - (t - (t₁ + 1))) := by
      rw [hsub_eq]
      exact Nat.choose_succ_right_eq (k - k₁) (t - (t₁ + 1))
    have hprod_le_nat :
        k₁.choose (t₁ + 1) * (k - k₁).choose (t - (t₁ + 1)) ≤
          k₁.choose t₁ * (k - k₁).choose (t - t₁) := by exact_mod_cast hnum_le
    -- Multiply both sides by `(t₁ + 1) * (t - t₁)`!
    have hmul_le :
        k₁.choose (t₁ + 1) * (k - k₁).choose (t - (t₁ + 1)) * ((t₁ + 1) * (t - t₁)) ≤
          k₁.choose t₁ * (k - k₁).choose (t - t₁) * ((t₁ + 1) * (t - t₁)) :=
      Nat.mul_le_mul_right _ hprod_le_nat
    have hlhs_eq :
        k₁.choose (t₁ + 1) * (k - k₁).choose (t - (t₁ + 1)) * ((t₁ + 1) * (t - t₁)) =
          k₁.choose t₁ * (k - k₁).choose (t - (t₁ + 1)) * ((k₁ - t₁) * (t - t₁)) := by
      calc k₁.choose (t₁ + 1) * (k - k₁).choose (t - (t₁ + 1)) * ((t₁ + 1) * (t - t₁))
          = (k₁.choose (t₁ + 1) * (t₁ + 1)) * (k - k₁).choose (t - (t₁ + 1)) * (t - t₁) := by ring
        _ = (k₁.choose t₁ * (k₁ - t₁)) * (k - k₁).choose (t - (t₁ + 1)) * (t - t₁) := by rw [hch1]
        _ = _ := by ring
    have hrhs_eq :
        k₁.choose t₁ * (k - k₁).choose (t - t₁) * ((t₁ + 1) * (t - t₁)) =
          k₁.choose t₁ * (k - k₁).choose (t - (t₁ + 1)) *
            ((t₁ + 1) * (k - k₁ - (t - (t₁ + 1)))) := by
      calc k₁.choose t₁ * (k - k₁).choose (t - t₁) * ((t₁ + 1) * (t - t₁))
          = k₁.choose t₁ * ((k - k₁).choose (t - t₁) * (t - t₁)) * (t₁ + 1) := by ring
        _ = k₁.choose t₁ * ((k - k₁).choose (t - (t₁ + 1)) * (k - k₁ - (t - (t₁ + 1)))) *
              (t₁ + 1) := by rw [hch2]
        _ = _ := by ring
    rw [hlhs_eq, hrhs_eq] at hmul_le
    have hpos_factor : 0 < k₁.choose t₁ * (k - k₁).choose (t - (t₁ + 1)) :=
      Nat.mul_pos (Nat.choose_pos hsupp.1) (Nat.choose_pos (by omega))
    have hfactor_le := Nat.le_of_mul_le_mul_left hmul_le hpos_factor
    -- Yet `(k₁ - t₁) * (t - t₁) > (t₁ + 1) * (k - k₁ - (t - (t₁ + 1)))` from `hstep_nat`!
    have hcontra : (t₁ + 1) * (k - k₁ - (t - (t₁ + 1))) < (k₁ - t₁) * (t - t₁) := by
      zify [ht1_lt_k1.le, ht1_lt_t.le, hsupp.2.2, show t - (t₁ + 1) ≤ k - k₁ by omega,
        hk₁, show t₁ + 1 ≤ t by omega]
      have hstep_z : ((t₁ : ℤ) + 1) * ((k : ℤ) + 2) < ((t : ℤ) + 1) * ((k₁ : ℤ) + 1) := by
        exact_mod_cast hstep_nat
      nlinarith
    omega
  exact ⟨t₁, ht₁_le, hsupp.1, by omega, hprob_ge, hmode_ge⟩

end HypergeometricConcentration

/-! ### 3. Lemma 4 (`lemma:partition-of-t`, `main.tex:800-944`) -/

section Lemma4

/-- **Lemma 4 (Biased sampling)** (`lemma:partition-of-t`, `main.tex:800-944`):
Given integers `n ≥ k ≥ t ≥ 1`, `ε ∈ (0, 1/2]`, `k₁ ≤ k`, `n₁ ≤ n` satisfying
`k₁ ≥ (1/2 + ε/2) * k` and `n₁ ≤ k₁ + (n - k) * (1/2 - ε/2)`, there exists `t₁ ≤ t` with
`t₁ ≤ k₁` and `t - t₁ ≤ k - k₁` such that
`(C(n₁, t₁) / C(k₁, t₁)) * (C(n - n₁, t - t₁) / C(k - k₁, t - t₁)) ≤
  (C(n, t) / C(k, t)) * (20 / 3) * √t * (√e) ^ (-t * ε^2 * (1 - k/n)^2)`. -/
theorem exists_biased_sampling_partition {n k t k₁ n₁ : ℕ} {ε : ℝ}
    (ht1 : 1 ≤ t) (htk : t ≤ k) (hkn : k ≤ n)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hk₁_le : k₁ ≤ k) (hn₁_le : n₁ ≤ n)
    (hk₁_cond : (1 / 2 + ε / 2) * k ≤ k₁)
    (hn₁_cond : (n₁ : ℝ) ≤ k₁ + ((n - k : ℕ) : ℝ) * (1 / 2 - ε / 2)) :
    ∃ t₁ ≤ t, t₁ ≤ k₁ ∧ t - t₁ ≤ k - k₁ ∧
      ((n₁.choose t₁ : ℝ) / (k₁.choose t₁ : ℝ)) *
          (((n - n₁).choose (t - t₁) : ℝ) / ((k - k₁).choose (t - t₁) : ℝ)) ≤
        ((n.choose t : ℝ) / (k.choose t : ℝ)) *
          (20 / 3 : ℝ) * Real.sqrt t *
          (Real.sqrt (Real.exp 1)) ^ (-(t : ℝ) * ε ^ 2 * (1 - (k : ℝ) / n) ^ 2) := by
  have hk1 : 1 ≤ k := ht1.trans htk
  have hn1 : 1 ≤ n := hk1.trans hkn
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
  have htn : t ≤ n := htk.trans hkn
  -- Obtain mode `t₁` of `Y ~ hypergeometricMeasure k k₁ t`.
  obtain ⟨t₁, ht₁_le, ht₁_k1, ht₀_k0, hPY_ge, hmode_ge⟩ :=
    exists_hypergeometric_mode ht1 htk hk₁_le
  refine ⟨t₁, ht₁_le, ht₁_k1, ht₀_k0, ?_⟩
  -- Rewrite `(√e)^(-t ε² (1 - k/n)²)` as `exp(-t ε² (1 - k/n)² / 2)`.
  have hsqrt_exp :
      (Real.sqrt (Real.exp 1)) ^ (-(t : ℝ) * ε ^ 2 * (1 - (k : ℝ) / n) ^ 2) =
        Real.exp (-((t : ℝ) * ε ^ 2 * (1 - (k : ℝ) / n) ^ 2 / 2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Real.exp_pos 1).le,
      Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp]
    congr 1
    ring
  rw [hsqrt_exp]
  -- Exact ratio identity linking the LHS to `P[X = t₁] / P[Y = t₁]`.
  have hch_k1 : (0 : ℝ) < (k₁.choose t₁ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos ht₁_k1)
  have hch_k0 : (0 : ℝ) < ((k - k₁).choose (t - t₁) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos ht₀_k0)
  have hch_kt : (0 : ℝ) < (k.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos htk)
  have hch_nt : (0 : ℝ) < (n.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos htn)
  have hPY_pos : 0 < (hypergeometricMeasure k k₁ t).real {t₁} :=
    lt_of_lt_of_le (by positivity) hPY_ge
  have hratio_eq :
      ((n₁.choose t₁ : ℝ) / (k₁.choose t₁ : ℝ)) *
          (((n - n₁).choose (t - t₁) : ℝ) / ((k - k₁).choose (t - t₁) : ℝ)) =
        ((n.choose t : ℝ) / (k.choose t : ℝ)) *
          ((hypergeometricMeasure n n₁ t).real {t₁} /
            (hypergeometricMeasure k k₁ t).real {t₁}) := by
    rw [hg_real_singleton hn₁_le ht₁_le, hg_real_singleton hk₁_le ht₁_le]
    field_simp [hch_k1.ne', hch_k0.ne', hch_kt.ne', hch_nt.ne']
  rw [hratio_eq]
  have hrhs_assoc :
      ((n.choose t : ℝ) / (k.choose t : ℝ)) * (20 / 3 : ℝ) * Real.sqrt t *
          Real.exp (-((t : ℝ) * ε ^ 2 * (1 - (k : ℝ) / n) ^ 2 / 2)) =
        ((n.choose t : ℝ) / (k.choose t : ℝ)) *
          ((20 / 3 : ℝ) * Real.sqrt t *
            Real.exp (-((t : ℝ) * ε ^ 2 * (1 - (k : ℝ) / n) ^ 2 / 2))) := by
    ring
  rw [hrhs_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- Now prove `P[X = t₁] / P[Y = t₁] ≤ (20 / 3) * √t * exp(-t ε² (1 - k/n)² / 2)`.
  set Δ : ℝ := (t : ℝ) * ε * (1 - (k : ℝ) / n)
  have h1mkn_nonneg : 0 ≤ 1 - (k : ℝ) / n := by
    have hkn' : (k : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hkn)
    linarith
  have hΔ_nonneg : 0 ≤ Δ := by positivity
  have hΔ_sq : Δ ^ 2 / (2 * t) = (t : ℝ) * ε ^ 2 * (1 - (k : ℝ) / n) ^ 2 / 2 := by
    simp only [Δ]
    field_simp [ht_pos.ne']
  -- Mean separation: `μ_Y - μ_X ≥ Δ`.
  have hmean_gap : Δ ≤ (t : ℝ) * k₁ / k - (t : ℝ) * n₁ / n := by
    have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := Nat.cast_sub hkn
    have hμX : (t : ℝ) * n₁ / n ≤
        (t : ℝ) * ((k₁ : ℝ) / n + (1 - (k : ℝ) / n) * (1 / 2 - ε / 2)) := by
      have h1 : (n₁ : ℝ) / n ≤ (k₁ : ℝ) / n + (1 - (k : ℝ) / n) * (1 / 2 - ε / 2) := by
        rw [div_le_iff₀ hn_pos]
        have heq : ((k₁ : ℝ) / n + (1 - (k : ℝ) / n) * (1 / 2 - ε / 2)) * n =
            k₁ + ((n : ℝ) - k) * (1 / 2 - ε / 2) := by
          field_simp [hn_pos.ne']
        rw [heq, ← hnk_cast]
        exact hn₁_cond
      calc (t : ℝ) * n₁ / n = (t : ℝ) * ((n₁ : ℝ) / n) := by ring
        _ ≤ (t : ℝ) * ((k₁ : ℝ) / n + (1 - (k : ℝ) / n) * (1 / 2 - ε / 2)) :=
            mul_le_mul_of_nonneg_left h1 ht_pos.le
    have hk1_div : 1 / 2 + ε / 2 ≤ (k₁ : ℝ) / k := by
      rw [le_div_iff₀ hk_pos]
      linarith
    have halg : (t : ℝ) * k₁ / k - (t : ℝ) * ((k₁ : ℝ) / n + (1 - (k : ℝ) / n) * (1 / 2 - ε / 2)) =
        (t : ℝ) * (1 - (k : ℝ) / n) * ((k₁ : ℝ) / k - (1 / 2 - ε / 2)) := by
      field_simp [hk_pos.ne', hn_pos.ne']
      ring
    calc Δ = (t : ℝ) * (1 - (k : ℝ) / n) * ε := by simp only [Δ]; ring
      _ ≤ (t : ℝ) * (1 - (k : ℝ) / n) * ((k₁ : ℝ) / k - (1 / 2 - ε / 2)) := by
          refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (t : ℝ) * k₁ / k - (t : ℝ) * ((k₁ : ℝ) / n + (1 - (k : ℝ) / n) * (1 / 2 - ε / 2)) :=
          halg.symm
      _ ≤ (t : ℝ) * k₁ / k - (t : ℝ) * n₁ / n := by linarith
  by_cases hΔ2 : 2 ≤ Δ
  · -- Case `Δ ≥ 2`: apply Hoeffding–Serfling with `u = Δ / 2`.
    have ht₁_ge_tail : (t : ℝ) * n₁ / n + Δ / 2 ≤ t₁ := by linarith
    have hPX_le : (hypergeometricMeasure n n₁ t).real {t₁} ≤
        Real.exp (-((t : ℝ) * ε ^ 2 * (1 - (k : ℝ) / n) ^ 2 / 2)) := by
      have : IsProbabilityMeasure (hypergeometricMeasure n n₁ t) :=
        isProbabilityMeasure_hypergeometricMeasure hn₁_le htn
      have hsub_sing : ({t₁} : Set ℕ) ⊆ {j : ℕ | (t : ℝ) * n₁ / n + Δ / 2 ≤ j} := by
        intro j hj
        rw [Set.mem_singleton_iff] at hj
        subst hj
        exact ht₁_ge_tail
      have h1 : (hypergeometricMeasure n n₁ t).real {t₁} ≤
          (hypergeometricMeasure n n₁ t).real {j : ℕ | (t : ℝ) * n₁ / n + Δ / 2 ≤ j} :=
        measureReal_mono hsub_sing
      have h2 := hypergeometric_hoeffding_serfling ht1 htn hn₁_le (u := Δ / 2) (by linarith)
      have hexp_eq : -2 * (Δ / 2) ^ 2 / t = -((t : ℝ) * ε ^ 2 * (1 - (k : ℝ) / n) ^ 2 / 2) := by
        rw [← hΔ_sq]
        ring
      rw [hexp_eq] at h2
      exact h1.trans h2
    have h4_le : (4 : ℝ) * Real.sqrt t ≤ (20 / 3 : ℝ) * Real.sqrt t := by
      have : 0 ≤ Real.sqrt t := Real.sqrt_nonneg _
      linarith
    calc (hypergeometricMeasure n n₁ t).real {t₁} / (hypergeometricMeasure k k₁ t).real {t₁}
        ≤ Real.exp (-((t : ℝ) * ε ^ 2 * (1 - (k : ℝ) / n) ^ 2 / 2)) /
            (1 / (4 * Real.sqrt t)) :=
          div_le_div₀ (Real.exp_pos _).le hPX_le (by positivity) hPY_ge
      _ = (4 * Real.sqrt t) * Real.exp (-((t : ℝ) * ε ^ 2 * (1 - (k : ℝ) / n) ^ 2 / 2)) := by
          field_simp
      _ ≤ ((20 / 3 : ℝ) * Real.sqrt t) *
            Real.exp (-((t : ℝ) * ε ^ 2 * (1 - (k : ℝ) / n) ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right h4_le (Real.exp_pos _).le
  · -- Case `Δ < 2`: since `Δ ≤ t / 2` (as `ε ≤ 1/2`), `Δ² / (2t) ≤ 1/2`, so
    -- `exp(-Δ² / (2t)) ≥ exp(-1/2) > 3/5`, giving
    -- `(20/3) * √t * exp(-Δ²/(2t)) ≥ 4 * √t ≥ 1 / P[Y = t₁]`.
    push Not at hΔ2
    have : IsProbabilityMeasure (hypergeometricMeasure n n₁ t) :=
      isProbabilityMeasure_hypergeometricMeasure hn₁_le htn
    have hPX_le_one : (hypergeometricMeasure n n₁ t).real {t₁} ≤ 1 := by
      rw [Measure.real]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by rw [ENNReal.ofReal_one]; exact prob_le_one)
    have hΔ_le_half_t : Δ ≤ (t : ℝ) / 2 := by
      have h1mkn_le1 : 1 - (k : ℝ) / n ≤ 1 := by
        have : 0 ≤ (k : ℝ) / n := by positivity
        linarith
      have h1 : ε * (1 - (k : ℝ) / n) ≤ 1 / 2 := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 ht_pos.le
      simp only [Δ]
      linarith
    have hexp_arg : (t : ℝ) * ε ^ 2 * (1 - (k : ℝ) / n) ^ 2 / 2 ≤ 1 / 2 := by
      rw [← hΔ_sq, div_le_iff₀ (by positivity)]
      nlinarith
    have hexp_half_gt : (3 / 5 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      have he_lt : Real.exp 1 < (5 / 3 : ℝ) ^ 2 := by
        have h1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
        linarith [show (2.72 : ℝ) < (5 / 3 : ℝ) ^ 2 by norm_num]
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have hsq_lt : (Real.exp (1 / 2 : ℝ)) ^ 2 < (5 / 3 : ℝ) ^ 2 := by
        rwa [hsq]
      have hhalf_lt : Real.exp (1 / 2 : ℝ) < 5 / 3 :=
        lt_of_pow_lt_pow_left₀ 2 (by norm_num : (0 : ℝ) ≤ 5 / 3) hsq_lt
      rw [Real.exp_neg]
      have h35 : (3 / 5 : ℝ) = (5 / 3 : ℝ)⁻¹ := by norm_num
      rw [h35]
      exact inv_anti₀ (Real.exp_pos (1 / 2 : ℝ)) hhalf_lt.le
    have hexp_ge : (3 / 5 : ℝ) ≤ Real.exp (-((t : ℝ) * ε ^ 2 * (1 - (k : ℝ) / n) ^ 2 / 2)) :=
      hexp_half_gt.trans (Real.exp_le_exp.mpr (neg_le_neg hexp_arg))
    calc (hypergeometricMeasure n n₁ t).real {t₁} / (hypergeometricMeasure k k₁ t).real {t₁}
        ≤ 1 / (1 / (4 * Real.sqrt t)) :=
          div_le_div₀ zero_le_one hPX_le_one (by positivity) hPY_ge
      _ = ((20 / 3 : ℝ) * Real.sqrt t) * (3 / 5 : ℝ) := by field_simp; ring
      _ ≤ ((20 / 3 : ℝ) * Real.sqrt t) *
            Real.exp (-((t : ℝ) * ε ^ 2 * (1 - (k : ℝ) / n) ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left hexp_ge (by positivity)

end Lemma4

end Papers.arxiv_2606_18807
