module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Kania, Abhinav Chakraborty, Edward
   Kennedy, Larry Wasserman, Sivaraman Balakrishnan, "Optimal Inference with Black-box
   Predictions", arXiv:2608.10155, https://arxiv.org/abs/2608.10155. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Papers.arxiv_2608_10155.TestDefs

import PaperLib.InformationTheory.KullbackLeibler.ChiSqMoments
import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# General Upper and Lower Minimax Testing Bounds (`arXiv:2608.10155`, Appendices A–B)

This module formalizes the general minimax testing upper and lower bound propositions from
Appendices A and B of `arXiv:2608.10155` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_10155.quantileTest_isValidTest`,
  `Papers.arxiv_2608_10155.thresholdTest_worstCaseTypeIIError_le`,
  `Papers.arxiv_2608_10155.statQuantile_le_mean_add_sqrt_variance`,
  `Papers.arxiv_2608_10155.quantileTest_isPowerfulTest_of_moment_cond`,
  `Papers.arxiv_2608_10155.criticalSeparation_le_of_powerful`: Proposition A.1.
* `Papers.arxiv_2608_10155.exists_chebyshev_bound_zero_variance_counterexample`: counterexample on
  Gaussian measures showing that non-strict inequality in Eqs. (A.1)/(A.2) fails when $V_P[T] = 0$.
* `Papers.arxiv_2608_10155.bonferroniTest_isValidTest`,
  `Papers.arxiv_2608_10155.bonferroniTest_worstCaseTypeIIError_le`,
  `Papers.arxiv_2608_10155.bonferroniTest_family_isPowerfulTest`: Proposition A.2.
* `Papers.arxiv_2608_10155.prop_two_fuzzy_hypotheses`,
  `Papers.arxiv_2608_10155.minimaxTestingRisk_gt_of_chiSqDiv_bind_le`: Proposition B.1.

## Source correspondence

* `guess.tex` (`arXiv:2608.10155`):
  - `\label{prop:chebyshev_bound}`,
    `\label{eq:moment_condition}`
  - `\label{prop:Bonferroni}`
  - `\label{prop:two_fuzzy_hypotheses}`

## Formalization Notes

Proposition A.1 (`\label{prop:chebyshev_bound}`, `guess.tex:849-866`) states non-strict inequality
in Eqs. (A.1) and (A.2) while defining $\psi(X) = I(T(X) > t)$ with strict `>`; at equality with
$V_P[T(X)] = 0$, $T(X) = t$ almost surely so $P(\psi(X) = 0) = 1 > \beta$. See
`exists_chebyshev_bound_zero_variance_counterexample` and `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_10155

open MeasureTheory ProbabilityTheory Metric Set Submodule InformationTheory
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Proposition A.1: Quantile Tests and Chebyshev Error Control -/

section ChebyshevBound

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Every threshold test $\psi(x) = I(T(x) > t)$ of a measurable statistic $T$ is a binary test. -/
theorem isBinaryTest_thresholdTest {T : 𝒳 → ℝ} (hT : Measurable T) (t : ℝ) :
    IsBinaryTest (thresholdTest T t) := by
  classical
  rw [isBinaryTest_iff]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [thresholdTest_def]
    exact Measurable.ite (measurableSet_lt measurable_const hT) measurable_const measurable_const
  · simp only [thresholdTest_apply]
    split_ifs <;> simp

/-- Every quantile test of a measurable statistic $T$ is a binary test. -/
theorem isBinaryTest_quantileTest (P₀ : Set (Measure 𝒳)) {T : 𝒳 → ℝ} (hT : Measurable T)
    (α : ℝ) : IsBinaryTest (quantileTest P₀ T α) := by
  rw [quantileTest_def]
  exact isBinaryTest_thresholdTest hT _

omit [MeasurableSpace 𝒳] in
private lemma thresholdTest_eq_one_iff {T : 𝒳 → ℝ} {t : ℝ} {x : 𝒳} :
    thresholdTest T t x = 1 ↔ t < T x := by
  classical
  simp only [thresholdTest_apply]
  split_ifs with h <;> simp [h]

omit [MeasurableSpace 𝒳] in
private lemma thresholdTest_eq_zero_iff {T : 𝒳 → ℝ} {t : ℝ} {x : 𝒳} :
    thresholdTest T t x = 0 ↔ T x ≤ t := by
  classical
  simp only [thresholdTest_apply]
  split_ifs with h
  · simp [not_le.mpr h]
  · simp [not_lt.mp h]

private lemma quantileSet_nonempty_and_bddBelow (P : Measure 𝒳) [IsProbabilityMeasure P]
    {T : 𝒳 → ℝ} (hT : Measurable T) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    {u : ℝ | P.real {x | u < T x} ≤ α}.Nonempty ∧
      BddBelow {u : ℝ | P.real {x | u < T x} ≤ α} := by
  constructor
  · have hInter : (⋂ k : ℕ, {x : 𝒳 | (k : ℝ) < T x}) = ∅ := by
      ext x
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
      obtain ⟨k, hk⟩ := exists_nat_ge (T x)
      refine ⟨k, ?_⟩
      change ¬ (k : ℝ) < T x
      exact not_lt.mpr hk
    have hAnti : Antitone (fun k : ℕ ↦ {x : 𝒳 | (k : ℝ) < T x}) := by
      intro i j hij x hx
      change (j : ℝ) < T x at hx
      change (i : ℝ) < T x
      exact lt_of_le_of_lt (Nat.cast_le.mpr hij) hx
    have hTend : Filter.Tendsto (fun k : ℕ ↦ P {x : 𝒳 | (k : ℝ) < T x})
        Filter.atTop (nhds (P (⋂ k : ℕ, {x : 𝒳 | (k : ℝ) < T x}))) :=
      tendsto_measure_iInter_atTop
        (fun k ↦ (measurableSet_lt measurable_const hT).nullMeasurableSet) hAnti
        ⟨0, measure_ne_top P _⟩
    rw [hInter, measure_empty] at hTend
    have hReal : Filter.Tendsto (fun k : ℕ ↦ P.real {x : 𝒳 | (k : ℝ) < T x})
        Filter.atTop (nhds 0) := by
      have hComp := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hTend
      simpa [Function.comp_def, Measure.real] using hComp
    obtain ⟨k, hk⟩ := (hReal.eventually (ge_mem_nhds hα0)).exists
    exact ⟨k, hk⟩
  · have hUnion : (⋃ k : ℕ, {x : 𝒳 | -(k : ℝ) < T x}) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨k, hk⟩ := exists_nat_gt (-T x)
      exact ⟨k, neg_lt.mp hk⟩
    have hMono : Monotone (fun k : ℕ ↦ {x : 𝒳 | -(k : ℝ) < T x}) := by
      intro i j hij x hx
      change -(i : ℝ) < T x at hx
      change -(j : ℝ) < T x
      exact lt_of_le_of_lt (neg_le_neg (Nat.cast_le.mpr hij)) hx
    have hTend : Filter.Tendsto (fun k : ℕ ↦ P {x : 𝒳 | -(k : ℝ) < T x})
        Filter.atTop (nhds (P (⋃ k : ℕ, {x : 𝒳 | -(k : ℝ) < T x}))) :=
      tendsto_measure_iUnion_atTop hMono
    rw [hUnion, measure_univ] at hTend
    have hReal : Filter.Tendsto (fun k : ℕ ↦ P.real {x : 𝒳 | -(k : ℝ) < T x})
        Filter.atTop (nhds 1) := by
      have hComp := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hTend
      simpa [Function.comp_def, Measure.real] using hComp
    obtain ⟨k, hk⟩ := (hReal.eventually (lt_mem_nhds hα1)).exists
    refine ⟨-(k : ℝ), fun u hu ↦ ?_⟩
    by_contra hlt
    have hlt' : u < -(k : ℝ) := lt_of_not_ge hlt
    have hsub : {x : 𝒳 | -(k : ℝ) < T x} ⊆ {x : 𝒳 | u < T x} := fun x hx ↦ lt_trans hlt' hx
    exact not_le_of_gt hk ((measureReal_mono hsub).trans hu)

/-- Upper tail bound at the $(1 - \alpha)$-quantile $q_{1-\alpha}(P, T)$:
$P(T(X) > q_{1-\alpha}(P, T)) \le \alpha$. -/
theorem statQuantile_tail_le (P : Measure 𝒳) [IsProbabilityMeasure P]
    {T : 𝒳 → ℝ} (hT : Measurable T) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    P.real {x | statQuantile P T α < T x} ≤ α := by
  obtain ⟨hNe, _⟩ := quantileSet_nonempty_and_bddBelow P hT hα0 hα1
  set q := statQuantile P T α
  have hq_def : q = sInf {u : ℝ | P.real {x | u < T x} ≤ α} := statQuantile_def P T α
  have hUnion : {x : 𝒳 | q < T x} = ⋃ k : ℕ, {x : 𝒳 | q + ((k : ℝ) + 1)⁻¹ < T x} := by
    ext x
    simp only [Set.mem_iUnion]
    change q < T x ↔ ∃ k : ℕ, q + ((k : ℝ) + 1)⁻¹ < T x
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := exists_nat_gt (T x - q)⁻¹
      refine ⟨k, ?_⟩
      have hpos : 0 < T x - q := sub_pos.mpr hx
      have hposk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hlt : (T x - q)⁻¹ < (k : ℝ) + 1 := lt_trans hk (by linarith)
      have hinv : ((k : ℝ) + 1)⁻¹ < T x - q := (inv_lt_comm₀ hpos hposk).mp hlt
      linarith
    · rintro ⟨k, hk⟩
      have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      linarith
  have hMono : Monotone (fun k : ℕ ↦ {x : 𝒳 | q + ((k : ℝ) + 1)⁻¹ < T x}) := by
    intro i j hij x hx
    change q + ((i : ℝ) + 1)⁻¹ < T x at hx
    change q + ((j : ℝ) + 1)⁻¹ < T x
    have hle : ((j : ℝ) + 1)⁻¹ ≤ ((i : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
    linarith
  have hStep : ∀ k : ℕ, P.real {x : 𝒳 | q + ((k : ℝ) + 1)⁻¹ < T x} ≤ α := by
    intro k
    have hgt : sInf {u : ℝ | P.real {x | u < T x} ≤ α} < q + ((k : ℝ) + 1)⁻¹ := by
      rw [← hq_def]
      exact lt_add_of_pos_right q (by positivity)
    obtain ⟨u, huS, huLt⟩ := exists_lt_of_csInf_lt hNe hgt
    have hsub : {x : 𝒳 | q + ((k : ℝ) + 1)⁻¹ < T x} ⊆ {x : 𝒳 | u < T x} :=
      fun x hx ↦ lt_trans huLt hx
    exact (measureReal_mono hsub).trans huS
  have hTend : Filter.Tendsto (fun k : ℕ ↦ P {x : 𝒳 | q + ((k : ℝ) + 1)⁻¹ < T x})
      Filter.atTop (nhds (P {x : 𝒳 | q < T x})) := by
    rw [hUnion]
    exact tendsto_measure_iUnion_atTop hMono
  have hReal : Filter.Tendsto (fun k : ℕ ↦ P.real {x : 𝒳 | q + ((k : ℝ) + 1)⁻¹ < T x})
      Filter.atTop (nhds (P.real {x : 𝒳 | q < T x})) := by
    have hComp := (ENNReal.tendsto_toReal (measure_ne_top P {x | q < T x})).comp hTend
    simpa [Function.comp_def, Measure.real] using hComp
  exact le_of_tendsto' hReal hStep

/-- **Proposition A.1 (`\label{prop:chebyshev_bound}`, type-I control)**: when the null quantiles
$q_{1-\alpha}(P, T)$ are bounded above across $P \in \mathcal{P}_0$, the supremum-quantile test
$\psi(X) = I(T(X) > \sup_{P \in \mathcal{P}_0} q_{1-\alpha}(P, T))$ controls type-I error at level
$\alpha$ uniformly over $\mathcal{P}_0$. -/
theorem quantileTest_isValidTest {P₀ : Set (Measure 𝒳)} {T : 𝒳 → ℝ} (hT : Measurable T)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hProb : ∀ P ∈ P₀, IsProbabilityMeasure P)
    (hBdd : BddAbove ((fun P : Measure 𝒳 ↦ statQuantile P T α) '' P₀)) :
    IsValidTest α P₀ (quantileTest P₀ T α) := by
  rw [isValidTest_iff]
  refine ⟨isBinaryTest_quantileTest P₀ hT α, fun P hP ↦ ?_⟩
  have : IsProbabilityMeasure P := hProb P hP
  have hle : statQuantile P T α ≤ quantileThreshold P₀ T α := by
    rw [quantileThreshold_def]
    exact le_csSup hBdd ⟨P, hP, rfl⟩
  have hsub : {x : 𝒳 | quantileTest P₀ T α x = 1} ⊆ {x : 𝒳 | statQuantile P T α < T x} := by
    intro x hx
    change quantileTest P₀ T α x = 1 at hx
    rw [quantileTest_apply, thresholdTest_eq_one_iff] at hx
    exact lt_of_le_of_lt hle hx
  exact (measureReal_mono hsub).trans (statQuantile_tail_le P hT hα0 hα1)

/-- Chebyshev upper bound on the $(1 - \alpha)$-quantile:
$q_{1-\alpha}(P, T) \le \mathbb{E}_P[T(X)] + \sqrt{\mathrm{Var}_P(T(X)) / \alpha}$. -/
theorem statQuantile_le_mean_add_sqrt_variance (P : Measure 𝒳) [IsProbabilityMeasure P]
    {T : 𝒳 → ℝ} (hT_meas : Measurable T) (hT : MemLp T 2 P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    statQuantile P T α ≤ ∫ x, T x ∂P + Real.sqrt (variance T P / α) := by
  obtain ⟨_, hBdd⟩ := quantileSet_nonempty_and_bddBelow P hT_meas hα0 hα1
  rw [statQuantile_def]
  set μ := ∫ x, T x ∂P
  set s := Real.sqrt (variance T P / α)
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  have hlt : μ + s + δ / 2 < μ + s + δ := by linarith
  refine lt_of_le_of_lt (csInf_le hBdd ?_) hlt
  set c := s + δ / 2 with hc_def
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hc_pos : 0 < c := by positivity
  have hsub : {x : 𝒳 | μ + s + δ / 2 < T x} ⊆ {x : 𝒳 | c ≤ |T x - μ|} := by
    intro x hx
    change μ + s + δ / 2 < T x at hx
    change c ≤ |T x - μ|
    exact le_trans (by linarith [hc_def]) (le_abs_self (T x - μ))
  have hCheb := ProbabilityTheory.meas_ge_le_variance_div_sq hT hc_pos
  have hReal : P.real {x : 𝒳 | c ≤ |T x - μ|} ≤ variance T P / c ^ 2 := by
    rw [Measure.real, ← ENNReal.toReal_ofReal (div_nonneg (variance_nonneg T P) (sq_nonneg c))]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hCheb
  have hDiv : variance T P / c ^ 2 ≤ α := by
    have hsc : s ^ 2 ≤ c ^ 2 := sq_le_sq' (by linarith [hc_def]) (by linarith [hc_def])
    have hs_sq : s ^ 2 = variance T P / α :=
      Real.sq_sqrt (div_nonneg (variance_nonneg T P) hα0.le)
    rw [div_le_iff₀ (sq_pos_of_pos hc_pos)]
    have hmul : variance T P ≤ α * s ^ 2 := by
      rw [hs_sq, mul_div_cancel₀ _ hα0.ne']
    exact hmul.trans (mul_le_mul_of_nonneg_left hsc hα0.le)
  exact (measureReal_mono hsub).trans (hReal.trans hDiv)

/-- **Proposition A.1 (`\label{prop:chebyshev_bound}`, repaired type-II control)**: for a threshold
test $\psi(x) = I(T(x) > t)$, if every $P \in \mathcal{P}_1$ satisfies
$t \le \mathbb{E}_P[T] - \sqrt{\mathrm{Var}_P(T) / \beta}$ and is strict ($t < \mathbb{E}_P[T]$)
whenever $\mathrm{Var}_P(T) = 0$, then $\sup_{P \in \mathcal{P}_1} P(\psi(X) = 0) \le \beta$. -/
theorem thresholdTest_worstCaseTypeIIError_le {P₁ : Set (Measure 𝒳)} {T : 𝒳 → ℝ}
    (t : ℝ) {β : ℝ} (hβ : 0 < β)
    (hCond : ∀ P ∈ P₁, IsProbabilityMeasure P ∧ MemLp T 2 P ∧
      t ≤ ∫ x, T x ∂P - Real.sqrt (variance T P / β) ∧
      (variance T P = 0 → t < ∫ x, T x ∂P)) :
    worstCaseTypeIIError P₁ (thresholdTest T t) ≤ β := by
  by_cases hNe : P₁.Nonempty
  · rw [worstCaseTypeIIError_def]
    refine csSup_le (hNe.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    obtain ⟨hProb, hL2, hLe, hZero⟩ := hCond P hP
    have : IsProbabilityMeasure P := hProb
    set μ := ∫ x, T x ∂P
    have hc_pos : 0 < μ - t := by
      by_cases hV : variance T P = 0
      · exact sub_pos.mpr (hZero hV)
      · have hVpos : 0 < variance T P :=
          lt_of_le_of_ne (variance_nonneg T P) (Ne.symm hV)
        have hSqrtPos : 0 < Real.sqrt (variance T P / β) :=
          Real.sqrt_pos.mpr (div_pos hVpos hβ)
        linarith
    have hsub : {x : 𝒳 | thresholdTest T t x = 0} ⊆ {x : 𝒳 | μ - t ≤ |T x - μ|} := by
      intro x hx
      change thresholdTest T t x = 0 at hx
      rw [thresholdTest_eq_zero_iff] at hx
      change μ - t ≤ |T x - μ|
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self (μ - T x))
    have hCheb := ProbabilityTheory.meas_ge_le_variance_div_sq hL2 hc_pos
    have hReal : P.real {x : 𝒳 | μ - t ≤ |T x - μ|} ≤ variance T P / (μ - t) ^ 2 := by
      rw [Measure.real,
        ← ENNReal.toReal_ofReal (div_nonneg (variance_nonneg T P) (sq_nonneg (μ - t)))]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hCheb
    have hDiv : variance T P / (μ - t) ^ 2 ≤ β := by
      rw [div_le_iff₀ (sq_pos_of_pos hc_pos)]
      have hSqrtLe : Real.sqrt (variance T P / β) ≤ μ - t := by linarith
      have hSq : variance T P / β ≤ (μ - t) ^ 2 := by
        calc
          variance T P / β = (Real.sqrt (variance T P / β)) ^ 2 :=
            (Real.sq_sqrt (div_nonneg (variance_nonneg T P) hβ.le)).symm
          _ ≤ (μ - t) ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (variance T P / β)]) hSqrtLe
      have hmul := mul_le_mul_of_nonneg_left hSq hβ.le
      rwa [mul_div_cancel₀ _ hβ.ne'] at hmul
    exact (measureReal_mono hsub).trans (hReal.trans hDiv)
  · rw [Set.not_nonempty_iff_eq_empty.mp hNe, worstCaseTypeIIError_empty]
    exact hβ.le

/-- **Proposition A.1 (`\label{prop:chebyshev_bound}`, moment condition
`\label{eq:moment_condition}`)**: if an upper bound $M$ on
$\mathbb{E}_P[T] + \sqrt{\mathrm{Var}_P(T) / \alpha}$ across $P \in \mathcal{P}_0$ also bounds
$\mathbb{E}_P[T] - \sqrt{\mathrm{Var}_P(T) / \beta}$ from below across $P \in \mathcal{P}_1$
(strictly when $\mathrm{Var}_P(T) = 0$), then `quantileTest P₀ T α` is valid at level $\alpha$ and
powerful at level $\beta$, so $R_*(\mathcal{P}_1) \le \beta$. -/
theorem quantileTest_isPowerfulTest_of_moment_cond {P₀ P₁ : Set (Measure 𝒳)}
    (hP₀_ne : P₀.Nonempty) {T : 𝒳 → ℝ} (hT_meas : Measurable T)
    {α β M : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hNull : ∀ P ∈ P₀, IsProbabilityMeasure P ∧ MemLp T 2 P ∧
      ∫ x, T x ∂P + Real.sqrt (variance T P / α) ≤ M)
    (hAlt : ∀ P ∈ P₁, IsProbabilityMeasure P ∧ MemLp T 2 P ∧
      M ≤ ∫ x, T x ∂P - Real.sqrt (variance T P / β) ∧
      (variance T P = 0 → M < ∫ x, T x ∂P)) :
    IsPowerfulTest α β P₀ P₁ (quantileTest P₀ T α) ∧
      minimaxTestingRisk α P₀ P₁ ≤ β := by
  have hBdd : BddAbove ((fun P : Measure 𝒳 ↦ statQuantile P T α) '' P₀) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    obtain ⟨hProb, hL2, hM⟩ := hNull P hP
    have : IsProbabilityMeasure P := hProb
    exact (statQuantile_le_mean_add_sqrt_variance P hT_meas hL2 hα0 hα1).trans hM
  have ht_le : quantileThreshold P₀ T α ≤ M := by
    rw [quantileThreshold_def]
    refine csSup_le (hP₀_ne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    obtain ⟨hProb, hL2, hM⟩ := hNull P hP
    have : IsProbabilityMeasure P := hProb
    exact (statQuantile_le_mean_add_sqrt_variance P hT_meas hL2 hα0 hα1).trans hM
  have hVal : IsValidTest α P₀ (quantileTest P₀ T α) :=
    quantileTest_isValidTest hT_meas hα0 hα1 (fun P hP ↦ (hNull P hP).1) hBdd
  have hErr : worstCaseTypeIIError P₁ (quantileTest P₀ T α) ≤ β := by
    rw [quantileTest_def]
    refine thresholdTest_worstCaseTypeIIError_le _ hβ fun P hP ↦ ?_
    obtain ⟨hProb, hL2, hLe, hZero⟩ := hAlt P hP
    exact ⟨hProb, hL2, ht_le.trans hLe, fun hV ↦ lt_of_le_of_lt ht_le (hZero hV)⟩
  refine ⟨isPowerfulTest_iff.mpr ⟨hVal, hErr⟩, ?_⟩
  rw [minimaxTestingRisk_def]
  have hRiskBdd : BddBelow (worstCaseTypeIIError P₁ '' validTests α P₀) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨ψ, _, rfl⟩
    by_cases hP₁ : P₁.Nonempty
    · obtain ⟨P, hP⟩ := hP₁
      rw [worstCaseTypeIIError_def]
      have hBddP₁ : BddAbove ((fun Q : Measure 𝒳 ↦ Q.real {x | ψ x = 0}) '' P₁) := by
        refine ⟨1, ?_⟩
        rintro _ ⟨Q, hQ, rfl⟩
        have : IsProbabilityMeasure Q := (hAlt Q hQ).1
        exact measureReal_le_one
      exact le_trans measureReal_nonneg (le_csSup hBddP₁ ⟨P, hP, rfl⟩)
    · rw [Set.not_nonempty_iff_eq_empty.mp hP₁, worstCaseTypeIIError_empty]
  exact (csInf_le hRiskBdd ⟨quantileTest P₀ T α, mem_validTests_iff.mpr hVal, rfl⟩).trans hErr

/-- **Proposition A.1 (`\label{prop:chebyshev_bound}`, critical separation upper bound)**: whenever
some level-$\alpha$ valid test achieves worst-case type-II error $\le \beta$ against
$\mathcal{P}_1(\epsilon)$ at $\epsilon \ge 0$, the critical separation
$\epsilon_* = \inf\{\epsilon' \ge 0 : R_*(\mathcal{P}_1(\epsilon')) \le \beta\}$ satisfies
$\epsilon_* \le \epsilon$. -/
theorem criticalSeparation_le_of_powerful {P₀ : Set (Measure 𝒳)}
    {P₁ : ℝ → Set (Measure 𝒳)} {α β ε : ℝ} (hε : 0 ≤ ε) {ψ : 𝒳 → ℝ}
    (hPow : IsPowerfulTest α β P₀ (P₁ ε) ψ)
    (hProb : ∀ P ∈ P₁ ε, IsProbabilityMeasure P) :
    sInf {ε' : ℝ | 0 ≤ ε' ∧ minimaxTestingRisk α P₀ (P₁ ε') ≤ β} ≤ ε := by
  rw [isPowerfulTest_iff] at hPow
  have hRiskBdd : BddBelow (worstCaseTypeIIError (P₁ ε) '' validTests α P₀) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨φ, _, rfl⟩
    by_cases hNe : (P₁ ε).Nonempty
    · obtain ⟨P, hP⟩ := hNe
      rw [worstCaseTypeIIError_def]
      have hBddAbove : BddAbove ((fun Q : Measure 𝒳 ↦ Q.real {x | φ x = 0}) '' P₁ ε) := by
        refine ⟨1, ?_⟩
        rintro _ ⟨Q, hQ, rfl⟩
        have : IsProbabilityMeasure Q := hProb Q hQ
        exact measureReal_le_one
      exact le_trans measureReal_nonneg (le_csSup hBddAbove ⟨P, hP, rfl⟩)
    · rw [Set.not_nonempty_iff_eq_empty.mp hNe, worstCaseTypeIIError_empty]
  have hRisk : minimaxTestingRisk α P₀ (P₁ ε) ≤ β := by
    rw [minimaxTestingRisk_def]
    exact (csInf_le hRiskBdd ⟨ψ, mem_validTests_iff.mpr hPow.1, rfl⟩).trans hPow.2
  exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hε, hRisk⟩

end ChebyshevBound

/-- Genuine-carrier counterexample to the un-guarded equality case of Proposition A.1
(`guess.tex:858-865`): on `EuclideanSpace ℝ (Fin 1)` with $P_0 = \{\mathcal{N}(0, 1)\}$,
$P_1 = \{\mathcal{N}(e_1, 1)\}$, $\alpha = \beta = 1/4$, and constant statistic $T \equiv 0$, both
un-repaired inequalities (A.1) and (A.2) hold with equality ($0 \le 0$), yet the quantile test never
rejects and has worst-case type-II error $1 > \beta$. -/
theorem exists_chebyshev_bound_zero_variance_counterexample :
    let P₀ : Set (Measure (EuclideanSpace ℝ (Fin 1))) := {nullSeqMeasure 1 1}
    let θ₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let P₁ : Set (Measure (EuclideanSpace ℝ (Fin 1))) := {gaussianSeqMeasure 1 1 θ₁}
    let T : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    let α : ℝ := 1 / 4
    let β : ℝ := 1 / 4
    (∀ P ∈ P₀, IsProbabilityMeasure P ∧ MemLp T 2 P) ∧
      (∀ P ∈ P₁, IsProbabilityMeasure P ∧ MemLp T 2 P) ∧
      (∀ P ∈ P₁, quantileThreshold P₀ T α ≤ ∫ x, T x ∂P - Real.sqrt (variance T P / β)) ∧
      (∀ P ∈ P₀, ∀ Q ∈ P₁,
        ∫ x, T x ∂P + Real.sqrt (variance T P / α) ≤
          ∫ x, T x ∂Q - Real.sqrt (variance T Q / β)) ∧
      worstCaseTypeIIError P₁ (quantileTest P₀ T α) = 1 ∧
      β < worstCaseTypeIIError P₁ (quantileTest P₀ T α) := by
  intro P₀ θ₁ P₁ T α β
  have hProb₀ : IsProbabilityMeasure (nullSeqMeasure 1 1) := by
    rw [nullSeqMeasure_def, gaussianSeqMeasure_def]
    infer_instance
  have hProb₁ : IsProbabilityMeasure (gaussianSeqMeasure 1 1 θ₁) := by
    rw [gaussianSeqMeasure_def]
    infer_instance
  have hQuant : statQuantile (nullSeqMeasure 1 1) T α = 0 := by
    rw [statQuantile_def]
    have hSet : {u : ℝ | (nullSeqMeasure 1 1).real {x | u < T x} ≤ α} = Set.Ici 0 := by
      ext u
      simp only [Set.mem_Ici]
      change (nullSeqMeasure 1 1).real {x | u < 0} ≤ α ↔ 0 ≤ u
      by_cases hu : 0 ≤ u
      · have hempty : {x : EuclideanSpace ℝ (Fin 1) | u < 0} = ∅ := by
          ext x; simp [not_lt.mpr hu]
        simp [hu, hempty, α]
      · have huniv : {x : EuclideanSpace ℝ (Fin 1) | u < 0} = Set.univ := by
          ext x; simp [not_le.mp hu]
        simp [hu, huniv, α]
        norm_num
    rw [hSet, csInf_Ici]
  have hVar₀ : variance T (nullSeqMeasure 1 1) = 0 := by
    rw [variance_eq_sub (memLp_const 0)]
    simp
  have hVar₁ : variance T (gaussianSeqMeasure 1 1 θ₁) = 0 := by
    rw [variance_eq_sub (memLp_const 0)]
    simp
  have hErr1 : worstCaseTypeIIError P₁ (quantileTest P₀ T α) = 1 := by
    have huniv : {x : EuclideanSpace ℝ (Fin 1) | quantileTest P₀ T α x = 0} = Set.univ := by
      ext x
      change quantileTest P₀ T α x = 0 ↔ x ∈ Set.univ
      simp [P₀, T, hQuant]
    have h1 : worstCaseTypeIIError P₁ (quantileTest P₀ T α) =
        (gaussianSeqMeasure 1 1 θ₁).real {x | quantileTest P₀ T α x = 0} := by
      simp only [P₁, worstCaseTypeIIError_def, Set.image_singleton, csSup_singleton]
    rw [h1, huniv, probReal_univ]
  refine ⟨?_, ?_, ?_, ?_, hErr1, ?_⟩
  · rintro P rfl
    exact ⟨hProb₀, memLp_const 0⟩
  · rintro P rfl
    exact ⟨hProb₁, memLp_const 0⟩
  · rintro P rfl
    rw [hVar₁]
    simp [P₀, T, hQuant]
  · rintro P rfl Q rfl
    rw [hVar₀, hVar₁]
    simp [T]
  · rw [hErr1]
    norm_num [β]

/-! ### 2. Proposition A.2: Bonferroni Aggregation -/

section Bonferroni

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Pointwise maximum of two binary tests is a binary test. -/
theorem isBinaryTest_bonferroniTest {ψ₁ ψ₂ : 𝒳 → ℝ}
    (h₁ : IsBinaryTest ψ₁) (h₂ : IsBinaryTest ψ₂) :
    IsBinaryTest (bonferroniTest ψ₁ ψ₂) := by
  rw [isBinaryTest_iff] at h₁ h₂ ⊢
  refine ⟨by rw [bonferroniTest_def]; exact h₁.1.max h₂.1, fun x ↦ ?_⟩
  rcases h₁.2 x with h1 | h1 <;> rcases h₂.2 x with h2 | h2 <;>
    simp [bonferroniTest_apply, h1, h2]

/-- **Proposition A.2 (`\label{prop:Bonferroni}`, type-I control)**: for $C \in (0, 1)$, if
$\psi_1$ has level $\alpha C$ and $\psi_2$ has level $\alpha (1 - C)$ over $\mathcal{P}_0$, then
$\psi_1 \lor \psi_2$ has level $\alpha$ over $\mathcal{P}_0$. -/
theorem bonferroniTest_isValidTest {P₀ : Set (Measure 𝒳)}
    (hProb : ∀ P ∈ P₀, IsProbabilityMeasure P) {ψ₁ ψ₂ : 𝒳 → ℝ}
    {α C : ℝ} (_hC0 : 0 < C) (_hC1 : C < 1)
    (h₁ : IsValidTest (α * C) P₀ ψ₁) (h₂ : IsValidTest (α * (1 - C)) P₀ ψ₂) :
    IsValidTest α P₀ (bonferroniTest ψ₁ ψ₂) := by
  rw [isValidTest_iff] at h₁ h₂ ⊢
  refine ⟨isBinaryTest_bonferroniTest h₁.1 h₂.1, fun P hP ↦ ?_⟩
  have : IsProbabilityMeasure P := hProb P hP
  have hBin₁ := isBinaryTest_iff.mp h₁.1
  have hBin₂ := isBinaryTest_iff.mp h₂.1
  have hSub : {x : 𝒳 | bonferroniTest ψ₁ ψ₂ x = 1} ⊆
      {x : 𝒳 | ψ₁ x = 1} ∪ {x : 𝒳 | ψ₂ x = 1} := by
    intro x hx
    change bonferroniTest ψ₁ ψ₂ x = 1 at hx
    change ψ₁ x = 1 ∨ ψ₂ x = 1
    rw [bonferroniTest_apply] at hx
    rcases hBin₁.2 x with h1 | h1 <;> rcases hBin₂.2 x with h2 | h2 <;> simp_all
  calc
    P.real {x : 𝒳 | bonferroniTest ψ₁ ψ₂ x = 1}
      ≤ P.real ({x : 𝒳 | ψ₁ x = 1} ∪ {x : 𝒳 | ψ₂ x = 1}) := measureReal_mono hSub
    _ ≤ P.real {x : 𝒳 | ψ₁ x = 1} + P.real {x : 𝒳 | ψ₂ x = 1} := measureReal_union_le _ _
    _ ≤ α * C + α * (1 - C) := add_le_add (h₁.2 P hP) (h₂.2 P hP)
    _ = α := by ring

/-- Worst-case type-II error of a Bonferroni test is bounded by $\beta \ge 0$ whenever either
constituent test has worst-case type-II error $\le \beta$. -/
theorem bonferroniTest_worstCaseTypeIIError_le {P₁ : Set (Measure 𝒳)} {ψ₁ ψ₂ : 𝒳 → ℝ}
    (h₁ : IsBinaryTest ψ₁) (h₂ : IsBinaryTest ψ₂) {β : ℝ} (hβ : 0 ≤ β)
    (hProb : ∀ P ∈ P₁, IsProbabilityMeasure P)
    (hPow : worstCaseTypeIIError P₁ ψ₁ ≤ β ∨ worstCaseTypeIIError P₁ ψ₂ ≤ β) :
    worstCaseTypeIIError P₁ (bonferroniTest ψ₁ ψ₂) ≤ β := by
  rw [isBinaryTest_iff] at h₁ h₂
  by_cases hNe : P₁.Nonempty
  · rw [worstCaseTypeIIError_def]
    refine csSup_le (hNe.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    have : IsProbabilityMeasure P := hProb P hP
    have hSub₁ : {x : 𝒳 | bonferroniTest ψ₁ ψ₂ x = 0} ⊆ {x : 𝒳 | ψ₁ x = 0} := by
      intro x hx
      change bonferroniTest ψ₁ ψ₂ x = 0 at hx
      change ψ₁ x = 0
      rw [bonferroniTest_apply] at hx
      rcases h₁.2 x with h1 | h1 <;> rcases h₂.2 x with h2 | h2 <;>
        simp_all
    have hSub₂ : {x : 𝒳 | bonferroniTest ψ₁ ψ₂ x = 0} ⊆ {x : 𝒳 | ψ₂ x = 0} := by
      intro x hx
      change bonferroniTest ψ₁ ψ₂ x = 0 at hx
      change ψ₂ x = 0
      rw [bonferroniTest_apply] at hx
      rcases h₁.2 x with h1 | h1 <;> rcases h₂.2 x with h2 | h2 <;>
        simp_all
    rcases hPow with hPow₁ | hPow₂
    · rw [worstCaseTypeIIError_def] at hPow₁
      have hBdd : BddAbove ((fun Q : Measure 𝒳 ↦ Q.real {x | ψ₁ x = 0}) '' P₁) := by
        refine ⟨1, ?_⟩
        rintro _ ⟨Q, hQ, rfl⟩
        have : IsProbabilityMeasure Q := hProb Q hQ
        exact measureReal_le_one
      exact (measureReal_mono hSub₁).trans ((le_csSup hBdd ⟨P, hP, rfl⟩).trans hPow₁)
    · rw [worstCaseTypeIIError_def] at hPow₂
      have hBdd : BddAbove ((fun Q : Measure 𝒳 ↦ Q.real {x | ψ₂ x = 0}) '' P₁) := by
        refine ⟨1, ?_⟩
        rintro _ ⟨Q, hQ, rfl⟩
        have : IsProbabilityMeasure Q := hProb Q hQ
        exact measureReal_le_one
      exact (measureReal_mono hSub₂).trans ((le_csSup hBdd ⟨P, hP, rfl⟩).trans hPow₂)
  · rw [Set.not_nonempty_iff_eq_empty.mp hNe, worstCaseTypeIIError_empty]
    exact hβ

/-- **Proposition A.2**: for an indexed alternative family
$\mathcal{P}_1(\epsilon)$ and weight $C \in (0, 1)$, if $\psi_1^{\alpha C}$ has level $\alpha C$ and
type-II error $\le \beta$ for $\epsilon \ge \epsilon_1$, and $\psi_2^{\alpha(1-C)}$ has level
$\alpha(1-C)$ and type-II error $\le \beta$ for $\epsilon \ge \epsilon_2$, then
$\psi_1^{\alpha C} \lor \psi_2^{\alpha(1-C)}$ has level $\alpha$ and controls type-II error by
$\beta$ whenever $\epsilon \ge \min(\epsilon_1, \epsilon_2)$. -/
theorem bonferroniTest_family_isPowerfulTest {P₀ : Set (Measure 𝒳)}
    (hProb₀ : ∀ P ∈ P₀, IsProbabilityMeasure P)
    {P₁ : ℝ → Set (Measure 𝒳)} {ψ₁ ψ₂ : 𝒳 → ℝ}
    {α β C ε₁ ε₂ ε : ℝ} (hC0 : 0 < C) (hC1 : C < 1) (hβ : 0 ≤ β)
    (hProb : ∀ P ∈ P₁ ε, IsProbabilityMeasure P)
    (hVal₁ : IsValidTest (α * C) P₀ ψ₁) (hVal₂ : IsValidTest (α * (1 - C)) P₀ ψ₂)
    (hPow₁ : ε₁ ≤ ε → worstCaseTypeIIError (P₁ ε) ψ₁ ≤ β)
    (hPow₂ : ε₂ ≤ ε → worstCaseTypeIIError (P₁ ε) ψ₂ ≤ β)
    (hε : min ε₁ ε₂ ≤ ε) :
    IsPowerfulTest α β P₀ (P₁ ε) (bonferroniTest ψ₁ ψ₂) := by
  rw [isPowerfulTest_iff]
  refine ⟨bonferroniTest_isValidTest hProb₀ hC0 hC1 hVal₁ hVal₂, ?_⟩
  have hBin₁ := (isValidTest_iff.mp hVal₁).1
  have hBin₂ := (isValidTest_iff.mp hVal₂).1
  rcases min_le_iff.mp hε with h1 | h2
  · exact bonferroniTest_worstCaseTypeIIError_le hBin₁ hBin₂ hβ hProb (Or.inl (hPow₁ h1))
  · exact bonferroniTest_worstCaseTypeIIError_le hBin₁ hBin₂ hβ hProb (Or.inr (hPow₂ h2))

end Bonferroni

/-! ### 3. Proposition B.1: Method of Two Fuzzy Hypotheses -/

/-- Explicit constant $C_{\alpha, \beta} = (1 - \alpha - \beta)^2 > 0$ in Proposition B.1. -/
def fuzzyHypothesesConst (α β : ℝ) : ℝ :=
  (1 - α - β) ^ 2

lemma fuzzyHypothesesConst_def (α β : ℝ) :
    fuzzyHypothesesConst α β = (1 - α - β) ^ 2 := by rfl

theorem fuzzyHypothesesConst_pos {α β : ℝ} (hαβ : α + β < 1) :
    0 < fuzzyHypothesesConst α β := by
  rw [fuzzyHypothesesConst_def]
  exact sq_pos_of_pos (by linarith)

section FuzzyHypotheses

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

private lemma minimaxTestingRisk_gt_of_mixture_chiSqDiv_le
    {P₀ P_π : Measure 𝒳} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P_π]
    {P₁ : Set (Measure 𝒳)}
    (hDom : ∀ A : Set 𝒳, MeasurableSet A →
      P_π.real A ≤ sSup ((fun P : Measure 𝒳 ↦ P.real A) '' P₁))
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α + β < 1)
    (hχ : chiSqDiv P_π P₀ ≤ ENNReal.ofReal (fuzzyHypothesesConst α β)) :
    β < minimaxTestingRisk α {P₀} P₁ := by
  have hFin : chiSqDiv P_π P₀ ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hχ
  have hToReal : (chiSqDiv P_π P₀).toReal ≤ (1 - α - β) ^ 2 := by
    rw [fuzzyHypothesesConst_def] at hχ
    rw [← ENNReal.toReal_ofReal (sq_nonneg (1 - α - β))]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hχ
  have hSqrt : Real.sqrt (chiSqDiv P_π P₀).toReal ≤ 1 - α - β := by
    calc
      Real.sqrt (chiSqDiv P_π P₀).toReal ≤ Real.sqrt ((1 - α - β) ^ 2) :=
        Real.sqrt_le_sqrt hToReal
      _ = 1 - α - β := Real.sqrt_sq (by linarith)
  have hZeroValid : (fun _ : 𝒳 ↦ (0 : ℝ)) ∈ validTests α {P₀} := by
    rw [mem_validTests_iff, isValidTest_iff, isBinaryTest_iff]
    refine ⟨⟨measurable_const, fun _ ↦ Or.inl rfl⟩, fun P _ ↦ ?_⟩
    simp [hα]
  have hLower : ∀ ψ ∈ validTests α {P₀},
      β + (1 - α - β) / 2 ≤ worstCaseTypeIIError P₁ ψ := by
    intro ψ hψ
    rw [mem_validTests_iff, isValidTest_iff, isBinaryTest_iff] at hψ
    have hMeas1 : MeasurableSet {x : 𝒳 | ψ x = 1} :=
      hψ.1.1 (measurableSet_singleton 1)
    have hMeas0 : MeasurableSet {x : 𝒳 | ψ x = 0} :=
      hψ.1.1 (measurableSet_singleton 0)
    have hCompl : {x : 𝒳 | ψ x = 0} = {x : 𝒳 | ψ x = 1}ᶜ := by
      ext x
      rcases hψ.1.2 x with h | h <;> simp [h]
    have hTV := abs_measureReal_sub_measureReal_le_half_sqrt_chiSqDiv
      (μ := P_π) (ν := P₀) hMeas1 hFin
    have hP₀1 : P₀.real {x : 𝒳 | ψ x = 1} ≤ α := hψ.2 P₀ (Set.mem_singleton P₀)
    have hPπ1 : P_π.real {x : 𝒳 | ψ x = 1} ≤ α + (1 - α - β) / 2 := by
      have h1 := (le_abs_self (P_π.real {x : 𝒳 | ψ x = 1} - P₀.real {x : 𝒳 | ψ x = 1})).trans hTV
      linarith
    have hPπ0 : β + (1 - α - β) / 2 ≤ P_π.real {x : 𝒳 | ψ x = 0} := by
      rw [hCompl, probReal_compl_eq_one_sub hMeas1]
      linarith
    rw [worstCaseTypeIIError_def]
    exact hPπ0.trans (hDom {x : 𝒳 | ψ x = 0} hMeas0)
  have hMargin : β < β + (1 - α - β) / 2 := by linarith
  refine lt_of_lt_of_le hMargin ?_
  rw [minimaxTestingRisk_def]
  refine le_csInf ⟨_, ⟨_, hZeroValid, rfl⟩⟩ ?_
  rintro _ ⟨ψ, hψ, rfl⟩
  exact hLower ψ hψ

/-- **Proposition B.1**: for any probability prior $\pi$ on
`Measure 𝒳` supported on $\mathcal{P}_1$ (where every $P \in \mathcal{P}_1$ is a probability
measure), if $\chi^2(\mathbb{E}_{P \sim \pi}[P], P_0) \le C_{\alpha, \beta}$, then
$R_*(\mathcal{P}_1) > \beta$. -/
theorem prop_two_fuzzy_hypotheses {P₀ : Measure 𝒳} [IsProbabilityMeasure P₀]
    {P₁ : Set (Measure 𝒳)} (hProb₁ : ∀ P ∈ P₁, IsProbabilityMeasure P)
    (π : Measure (Measure 𝒳)) [IsProbabilityMeasure π]
    (hSupp : ∀ᵐ P ∂π, P ∈ P₁)
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α + β < 1)
    (hχ : chiSqDiv π.join P₀ ≤ ENNReal.ofReal (fuzzyHypothesesConst α β)) :
    β < minimaxTestingRisk α {P₀} P₁ := by
  have hP₁_ne : P₁.Nonempty := hSupp.exists
  have hJoinUniv : π.join Set.univ = 1 := by
    rw [Measure.join_apply MeasurableSet.univ]
    have hae : ∀ᵐ P ∂π, P Set.univ = 1 := by
      filter_upwards [hSupp] with P hP
      have : IsProbabilityMeasure P := hProb₁ P hP
      exact measure_univ
    rw [lintegral_congr_ae hae, lintegral_const, one_mul, measure_univ]
  have : IsProbabilityMeasure π.join := ⟨hJoinUniv⟩
  refine minimaxTestingRisk_gt_of_mixture_chiSqDiv_le ?_ hα hαβ hχ
  intro A hA
  have hBdd : BddAbove ((fun P : Measure 𝒳 ↦ P.real A) '' P₁) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    have : IsProbabilityMeasure P := hProb₁ P hP
    exact measureReal_le_one
  set s := sSup ((fun P : Measure 𝒳 ↦ P.real A) '' P₁)
  have hs_nonneg : 0 ≤ s := by
    obtain ⟨P, hP⟩ := hP₁_ne
    exact le_trans measureReal_nonneg (le_csSup hBdd ⟨P, hP, rfl⟩)
  have hJoinLe : π.join A ≤ ENNReal.ofReal s := by
    rw [Measure.join_apply hA]
    have hae : ∀ᵐ P ∂π, P A ≤ ENNReal.ofReal s := by
      filter_upwards [hSupp] with P hP
      have : IsProbabilityMeasure P := hProb₁ P hP
      have hle : P.real A ≤ s := le_csSup hBdd ⟨P, hP, rfl⟩
      rw [← ENNReal.ofReal_toReal (measure_ne_top P A)]
      exact ENNReal.ofReal_le_ofReal hle
    calc
      ∫⁻ P, P A ∂π ≤ ∫⁻ _, ENNReal.ofReal s ∂π := lintegral_mono_ae hae
      _ = ENNReal.ofReal s := by simp
  rw [Measure.real, ← ENNReal.toReal_ofReal hs_nonneg]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hJoinLe

/-- Parametric form of Proposition B.1: if $\pi$ is a
probability prior on $\Theta$, $Q : \Theta \to \mathrm{Measure}\,\mathcal{X}$ is a measurable family
of probability measures with $Q(\theta) \in \mathcal{P}_1$ for $\pi$-a.e. $\theta$, and
$\chi^2(\pi.\mathrm{bind}\,Q, P_0) \le C_{\alpha, \beta}$, then $R_*(\mathcal{P}_1) > \beta$. -/
theorem minimaxTestingRisk_gt_of_chiSqDiv_bind_le {Θ : Type*} [MeasurableSpace Θ]
    {P₀ : Measure 𝒳} [IsProbabilityMeasure P₀]
    {P₁ : Set (Measure 𝒳)} (hProb₁ : ∀ P ∈ P₁, IsProbabilityMeasure P)
    {Q : Θ → Measure 𝒳} (hQ_meas : Measurable Q) (hQ_prob : ∀ θ, IsProbabilityMeasure (Q θ))
    (π : Measure Θ) [IsProbabilityMeasure π] (hSupp : ∀ᵐ θ ∂π, Q θ ∈ P₁)
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α + β < 1)
    (hχ : chiSqDiv (π.bind Q) P₀ ≤ ENNReal.ofReal (fuzzyHypothesesConst α β)) :
    β < minimaxTestingRisk α {P₀} P₁ := by
  obtain ⟨θ₀, hθ₀⟩ := hSupp.exists
  have hP₁_ne : P₁.Nonempty := ⟨Q θ₀, hθ₀⟩
  have hBindUniv : (π.bind Q) Set.univ = 1 := by
    rw [Measure.bind_apply MeasurableSet.univ hQ_meas.aemeasurable]
    have hae : ∀ θ, Q θ Set.univ = 1 := by
      intro θ
      have : IsProbabilityMeasure (Q θ) := hQ_prob θ
      exact measure_univ
    simp [hae]
  have : IsProbabilityMeasure (π.bind Q) := ⟨hBindUniv⟩
  refine minimaxTestingRisk_gt_of_mixture_chiSqDiv_le ?_ hα hαβ hχ
  intro A hA
  have hBdd : BddAbove ((fun P : Measure 𝒳 ↦ P.real A) '' P₁) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    have : IsProbabilityMeasure P := hProb₁ P hP
    exact measureReal_le_one
  set s := sSup ((fun P : Measure 𝒳 ↦ P.real A) '' P₁)
  have hs_nonneg : 0 ≤ s := by
    obtain ⟨P, hP⟩ := hP₁_ne
    exact le_trans measureReal_nonneg (le_csSup hBdd ⟨P, hP, rfl⟩)
  have hBindLe : (π.bind Q) A ≤ ENNReal.ofReal s := by
    rw [Measure.bind_apply hA hQ_meas.aemeasurable]
    have hae : ∀ᵐ θ ∂π, Q θ A ≤ ENNReal.ofReal s := by
      filter_upwards [hSupp] with θ hθ
      have : IsProbabilityMeasure (Q θ) := hQ_prob θ
      have hle : (Q θ).real A ≤ s := le_csSup hBdd ⟨Q θ, hθ, rfl⟩
      rw [← ENNReal.ofReal_toReal (measure_ne_top (Q θ) A)]
      exact ENNReal.ofReal_le_ofReal hle
    calc
      ∫⁻ θ, Q θ A ∂π ≤ ∫⁻ _, ENNReal.ofReal s ∂π := lintegral_mono_ae hae
      _ = ENNReal.ofReal s := by simp
  rw [Measure.real, ← ENNReal.toReal_ofReal hs_nonneg]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hBindLe

end FuzzyHypotheses

end Papers.arxiv_2608_10155
