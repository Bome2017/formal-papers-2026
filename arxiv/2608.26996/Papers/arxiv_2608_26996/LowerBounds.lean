module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Yehudayoff, "A note on shifting
   distributions via Poisson races", arXiv:2608.26996, https://arxiv.org/abs/2608.26996.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26996.Defs
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Lower Bounds on Simulator Cost

This module formalizes the information-theoretic and total-variation lower bounds on the
expected base-2 logarithmic cost $\mathbb{E}[\log_2 I]$ of any $P$-to-$Q$ simulator:
$$
\mathbb{E}[\log_2 I] \ge \frac{1}{2} \max\{ D(Q \| P), \|Q - P\|_1 \}.
$$

## Main results

- `support_subset_of_isSimulator`: any $P$-to-$Q$ simulator requires
  $\mathrm{supp}(Q) \subseteq \mathrm{supp}(P)$ (so $D(Q \| P) < \infty$).
- `tv_lower_bound_ennreal` and `tv_lower_bound`: total-variation lower bound
  $\mathbb{E}[\log_2 I] \ge \frac{1}{2}\|Q - P\|_1$.
- `extremal_distribution_log_bound`: greedy extremal bound minimizing
  $\sum_{n \ge 0} p_n \log_2(n+1)$ subject to $0 \le p_n \le 1/r$ and $\sum_{n \ge 0} p_n = 1$.
- `factorial_log2_lower_bound`: elementary bound $\log_2(n!) \ge \frac{n}{2} \log_2 n$.
- `kl_lower_bound_ennreal` and `kl_lower_bound`: Kullback–Leibler divergence lower bound
  $\mathbb{E}[\log_2 I] \ge \frac{1}{2} D(Q \| P)$.
- `cost_lower_bound_ennreal` and `cost_lower_bound`: combined main lower bound
  $\mathbb{E}[\log_2 I] \ge \frac{1}{2} \max\{ D(Q \| P), \|Q - P\|_1 \}$.

## Source correspondence

- `Correlation_Expo.tex`, Section 1 (`L194-L196`) and
  Section 4 (`L444-L509`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_26996

section SimulatorMeasures

private def simulatorCell {Ω X : Type*} (S : ℕ → Ω → X) (I : Ω → ℕ) (x : X) (n : ℕ) : Set Ω :=
  {ω | S (I ω - 1) ω = x ∧ I ω = n + 1}

private lemma simulatorCell_subset_sample {Ω X : Type*} (S : ℕ → Ω → X) (I : Ω → ℕ)
    (x : X) (n : ℕ) :
    simulatorCell S I x n ⊆ {ω | S n ω = x} := by
  intro ω ⟨hx, hn⟩
  simp only [hn, Nat.add_sub_cancel] at hx
  exact hx

private lemma simulatorCell_subset_selected {Ω X : Type*} (S : ℕ → Ω → X) (I : Ω → ℕ)
    (x : X) (n : ℕ) :
    simulatorCell S I x n ⊆ {ω | S (I ω - 1) ω = x} :=
  fun _ h => h.1

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

private lemma isProbabilityMeasure_of_isSimulator
    {P Q : PMF X} {μ : Measure Ω} {S : ℕ → Ω → X} {I : Ω → ℕ}
    (hsim : IsSimulator P Q μ S I) :
    IsProbabilityMeasure μ := by
  rcases (isSimulator_iff P Q μ S I).mp hsim with ⟨_, hS_law, _, _, _⟩
  exact (hS_law 0).isProbabilityMeasure

private lemma measure_sample_eq_pmf [DiscreteMeasurableSpace X]
    {P Q : PMF X} {μ : Measure Ω} {S : ℕ → Ω → X} {I : Ω → ℕ}
    (hsim : IsSimulator P Q μ S I) (n : ℕ) (x : X) :
    μ {ω | S n ω = x} = P x := by
  rcases (isSimulator_iff P Q μ S I).mp hsim with ⟨_, hS_law, _, _, _⟩
  rw [(hS_law n).measure_eq (MeasurableSet.singleton x)]
  simpa using P.toMeasure_apply_singleton x MeasurableSet.of_discrete

private lemma measure_selected_eq_pmf [DiscreteMeasurableSpace X]
    {P Q : PMF X} {μ : Measure Ω} {S : ℕ → Ω → X} {I : Ω → ℕ}
    (hsim : IsSimulator P Q μ S I) (x : X) :
    μ {ω | S (I ω - 1) ω = x} = Q x := by
  rcases (isSimulator_iff P Q μ S I).mp hsim with ⟨_, _, _, _, hSI_law⟩
  rw [hSI_law.measure_eq (MeasurableSet.singleton x)]
  simpa using Q.toMeasure_apply_singleton x MeasurableSet.of_discrete

private lemma nullMeasurableSet_simulatorCell [DiscreteMeasurableSpace X]
    {P Q : PMF X} {μ : Measure Ω} {S : ℕ → Ω → X} {I : Ω → ℕ}
    (hsim : IsSimulator P Q μ S I) (x : X) (n : ℕ) :
    NullMeasurableSet (simulatorCell S I x n) μ := by
  rcases (isSimulator_iff P Q μ S I).mp hsim with ⟨_, _, hI_meas, _, hSI_law⟩
  exact (hSI_law.aemeasurable.nullMeasurable (MeasurableSet.singleton x)).inter
    (hI_meas (MeasurableSet.singleton (n + 1))).nullMeasurableSet

private lemma measure_simulatorCell_le_pmf_left [DiscreteMeasurableSpace X]
    {P Q : PMF X} {μ : Measure Ω} {S : ℕ → Ω → X} {I : Ω → ℕ}
    (hsim : IsSimulator P Q μ S I) (x : X) (n : ℕ) :
    μ (simulatorCell S I x n) ≤ P x :=
  (measure_mono (simulatorCell_subset_sample S I x n)).trans_eq
    (measure_sample_eq_pmf hsim n x)

private lemma measure_simulatorCell_le_pmf_right [DiscreteMeasurableSpace X]
    {P Q : PMF X} {μ : Measure Ω} {S : ℕ → Ω → X} {I : Ω → ℕ}
    (hsim : IsSimulator P Q μ S I) (x : X) (n : ℕ) :
    μ (simulatorCell S I x n) ≤ Q x :=
  (measure_mono (simulatorCell_subset_selected S I x n)).trans_eq
    (measure_selected_eq_pmf hsim x)

/-- Any `P`-to-`Q` simulator requires `Q.support ⊆ P.support` (and hence finite
`klDivBase2ENNReal Q P`). -/
theorem support_subset_of_isSimulator [DiscreteMeasurableSpace X]
    {P Q : PMF X} {μ : Measure Ω} {S : ℕ → Ω → X} {I : Ω → ℕ}
    (hsim : IsSimulator P Q μ S I) :
    Q.support ⊆ P.support := by
  intro x hxQ
  rw [PMF.mem_support_iff] at hxQ ⊢
  intro hPx
  rcases (isSimulator_iff P Q μ S I).mp hsim with ⟨_, _, _, hI_pos, _⟩
  have hsub : {ω | S (I ω - 1) ω = x} ⊆ (⋃ n : ℕ, {ω | S n ω = x}) ∪ {ω | ¬ 1 ≤ I ω} := by
    intro ω hω
    by_cases h1 : 1 ≤ I ω
    · exact Or.inl (Set.mem_iUnion.mpr ⟨I ω - 1, hω⟩)
    · exact Or.inr h1
  have hnull_union : μ (⋃ n : ℕ, {ω | S n ω = x}) = 0 :=
    measure_iUnion_null_iff.mpr fun n => by rw [measure_sample_eq_pmf hsim n x, hPx]
  have hnull_lt : μ {ω | ¬ 1 ≤ I ω} = 0 := ae_iff.mp hI_pos
  have hnull_Q : μ {ω | S (I ω - 1) ω = x} = 0 :=
    measure_mono_null hsub (measure_union_null hnull_union hnull_lt)
  rw [measure_selected_eq_pmf hsim x] at hnull_Q
  exact hxQ hnull_Q

/-- If a `P`-to-`Q` simulator exists, then `klDivBase2ENNReal Q P ≠ ∞`. -/
theorem klDivBase2ENNReal_ne_top_of_isSimulator [Finite X] [DiscreteMeasurableSpace X]
    {P Q : PMF X} {μ : Measure Ω} {S : ℕ → Ω → X} {I : Ω → ℕ}
    (hsim : IsSimulator P Q μ S I) :
    klDivBase2ENNReal Q P ≠ ∞ :=
  (klDivBase2ENNReal_ne_top_iff Q P).mpr (support_subset_of_isSimulator hsim)

private lemma real_le_simulatorCost_of_ennreal_le
    {P Q : PMF X} {μ : Measure Ω} {S : ℕ → Ω → X} {I : Ω → ℕ}
    (hsim : IsSimulator P Q μ S I)
    (hint : Integrable (fun ω => Real.logb 2 (I ω)) μ)
    {c : ℝ} (henn : ENNReal.ofReal c ≤ simulatorCostENNReal μ I) :
    c ≤ simulatorCost μ I := by
  have hI_pos : ∀ᵐ ω ∂μ, 1 ≤ I ω := ((isSimulator_iff P Q μ S I).mp hsim).2.2.2.1
  rw [simulatorCostENNReal_eq_ofReal hI_pos hint] at henn
  have hcost_nonneg : 0 ≤ simulatorCost μ I := by
    rw [simulatorCost_def]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hI_pos] with ω hω
    exact Real.logb_nonneg (by norm_num) (Nat.one_le_cast.mpr hω)
  exact (ENNReal.ofReal_le_ofReal_iff hcost_nonneg).mp henn

private lemma ae_one_le_eq_univ
    {P Q : PMF X} {μ : Measure Ω} {S : ℕ → Ω → X} {I : Ω → ℕ}
    (hsim : IsSimulator P Q μ S I) :
    ({ω | 1 ≤ I ω} : Set Ω) =ᵐ[μ] Set.univ := by
  filter_upwards [((isSimulator_iff P Q μ S I).mp hsim).2.2.2.1] with ω hω
  simp [hω]

end SimulatorMeasures

section TotalVariationBound

variable {Ω X : Type*} [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X]
  [DiscreteMeasurableSpace X]

private lemma measure_real_eq_one_le_one_sub_half_l1Dist
    {P Q : PMF X} {μ : Measure Ω} {S : ℕ → Ω → X} {I : Ω → ℕ}
    (hsim : IsSimulator P Q μ S I) :
    μ.real {ω | I ω = 1} ≤ 1 - l1Dist Q P / 2 := by
  have : IsProbabilityMeasure μ := isProbabilityMeasure_of_isSimulator hsim
  have hunion : {ω | I ω = 1} = ⋃ x : X, simulatorCell S I x 0 := by
    ext ω
    simp [simulatorCell]
  have hdisj : Pairwise fun x y : X =>
      Disjoint (simulatorCell S I x 0) (simulatorCell S I y 0) := by
    intro x y hxy
    refine Set.disjoint_left.mpr fun ω hx hy => hxy ?_
    exact hx.1.symm.trans hy.1
  have hmeas_sum : μ {ω | I ω = 1} = ∑ x : X, μ (simulatorCell S I x 0) := by
    rw [hunion, measure_iUnion₀ (fun x y hxy => (hdisj hxy).aedisjoint)
      (fun x => nullMeasurableSet_simulatorCell hsim x 0), tsum_fintype]
  have hreal_sum : μ.real {ω | I ω = 1} = ∑ x : X, μ.real (simulatorCell S I x 0) := by
    rw [Measure.real, hmeas_sum, ENNReal.toReal_sum (fun x _ => measure_ne_top μ _)]
    rfl
  rw [hreal_sum, ← sum_min_eq_one_sub_half_l1Dist Q P]
  refine Finset.sum_le_sum fun x _ => le_min ?_ ?_
  · exact ENNReal.toReal_mono (P.apply_ne_top x) (measure_simulatorCell_le_pmf_left hsim x 0)
  · exact ENNReal.toReal_mono (Q.apply_ne_top x) (measure_simulatorCell_le_pmf_right hsim x 0)

/-- Total-variation lower bound on the expected base-2 logarithmic cost of any simulator,
stated in `ℝ≥0∞`. -/
theorem tv_lower_bound_ennreal
    {P Q : PMF X} {μ : Measure Ω} {S : ℕ → Ω → X} {I : Ω → ℕ}
    (hsim : IsSimulator P Q μ S I) :
    ENNReal.ofReal (l1Dist Q P / 2) ≤ simulatorCostENNReal μ I := by
  have : IsProbabilityMeasure μ := isProbabilityMeasure_of_isSimulator hsim
  rcases (isSimulator_iff P Q μ S I).mp hsim with ⟨_, _, hI_meas, hI_pos, _⟩
  have hgt_meas : MeasurableSet {ω | 1 < I ω} := hI_meas (measurableSet_Ioi (a := 1))
  have hsplit : {ω | 1 ≤ I ω} = {ω | I ω = 1} ∪ {ω | 1 < I ω} := by
    ext ω
    simp only [mem_ofPred_eq, mem_union]
    omega
  have hdisj : Disjoint {ω | I ω = 1} {ω | 1 < I ω} :=
    Set.disjoint_left.mpr fun ω h1 h2 => by simp at h1 h2; omega
  have hge1_meas : μ {ω | 1 ≤ I ω} = 1 := by
    rw [measure_congr (ae_one_le_eq_univ hsim), measure_univ]
  have hsum_real : μ.real {ω | I ω = 1} + μ.real {ω | 1 < I ω} = 1 := by
    have hadd := measure_union (μ := μ) hdisj hgt_meas
    rw [← hsplit, hge1_meas] at hadd
    have hreal := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), ENNReal.toReal_one] at hreal
    exact hreal.symm
  have htv_le : l1Dist Q P / 2 ≤ μ.real {ω | 1 < I ω} := by
    have h1 := measure_real_eq_one_le_one_sub_half_l1Dist hsim
    linarith
  have hpt : ∀ ω, {ω | 1 < I ω}.indicator (1 : Ω → ℝ≥0∞) ω ≤
      ENNReal.ofReal (Real.logb 2 (I ω)) := by
    intro ω
    by_cases hω : 1 < I ω
    · simp only [mem_ofPred_eq, hω, indicator_of_mem, Pi.one_apply]
      have h2 : (2 : ℝ) ≤ (I ω : ℝ) := by exact_mod_cast (show 2 ≤ I ω by omega)
      have hlog : 1 ≤ Real.logb 2 (I ω) := by
        rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
        exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2
      simpa using ENNReal.ofReal_le_ofReal hlog
    · simp [hω]
  calc ENNReal.ofReal (l1Dist Q P / 2)
    _ ≤ ENNReal.ofReal (μ.real {ω | 1 < I ω}) := ENNReal.ofReal_le_ofReal htv_le
    _ = μ {ω | 1 < I ω} := ENNReal.ofReal_toReal (measure_ne_top μ _)
    _ = ∫⁻ ω, {ω | 1 < I ω}.indicator (1 : Ω → ℝ≥0∞) ω ∂μ :=
      (lintegral_indicator_one hgt_meas).symm
    _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.logb 2 (I ω)) ∂μ := lintegral_mono hpt
    _ = simulatorCostENNReal μ I := (simulatorCostENNReal_def μ I).symm

/-- Total-variation lower bound on the expected base-2 logarithmic cost of any simulator:
`E[log_2 I] ≥ (1 / 2) * ‖Q - P‖_1`. -/
theorem tv_lower_bound
    {P Q : PMF X} {μ : Measure Ω} {S : ℕ → Ω → X} {I : Ω → ℕ}
    (hsim : IsSimulator P Q μ S I)
    (hint : Integrable (fun ω => Real.logb 2 (I ω)) μ) :
    l1Dist Q P / 2 ≤ simulatorCost μ I :=
  real_le_simulatorCost_of_ennreal_le hsim hint (tv_lower_bound_ennreal hsim)

end TotalVariationBound

section ExtremalAndFactorial

private lemma sum_range_logb_succ (M : ℕ) :
    ∑ n ∈ Finset.range M, Real.logb 2 ((n : ℝ) + 1) = Real.logb 2 (Nat.factorial M) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hfac : (Nat.factorial M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
    have hsucc : (M : ℝ) + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) M]
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one,
      Real.logb_mul hsucc hfac, add_comm]

/-- Among probability distributions on `ℕ` (representing `1`-indexed values `n + 1`) bounded
pointwise by `1 / r` (`r > 1`), the greedy distribution concentrating mass `1 / r` on
`0, ..., ⌊r⌋₊ - 1` and the remaining mass `1 - ⌊r⌋₊ / r` on `⌊r⌋₊` minimizes
`∑' n, p n * Real.logb 2 (n + 1)`. -/
theorem extremal_distribution_log_bound {r : ℝ} (hr : 1 < r) {p : ℕ → ℝ}
    (hp_nonneg : ∀ n, 0 ≤ p n) (hp_le : ∀ n, p n ≤ 1 / r)
    (hp_sum : Summable p) (hp_tsum : ∑' n, p n = 1)
    (hp_log : Summable (fun n => p n * Real.logb 2 (n + 1))) :
    (Real.logb 2 (Nat.factorial ⌊r⌋₊) + (r - ⌊r⌋₊) * Real.logb 2 (⌊r⌋₊ + 1)) / r ≤
      ∑' n, p n * Real.logb 2 (n + 1) := by
  set M : ℕ := ⌊r⌋₊
  have hr_pos : 0 < r := by linarith
  have hq_supp : ∀ n ∉ Finset.range (M + 1),
      (if n < M then 1 / r else if n = M then 1 - (M : ℝ) / r else 0) = 0 := by
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  let q : ℕ → ℝ := fun n => if n < M then 1 / r else if n = M then 1 - (M : ℝ) / r else 0
  have hq_sum : Summable q := summable_of_ne_finset_zero hq_supp
  have hq_log_supp : ∀ n ∉ Finset.range (M + 1), q n * Real.logb 2 (n + 1) = 0 := by
    intro n hn
    dsimp only [q]
    rw [hq_supp n hn, zero_mul]
  have hq_log_sum : Summable (fun n => q n * Real.logb 2 (n + 1)) :=
    summable_of_ne_finset_zero hq_log_supp
  have htail : q M = 1 - (M : ℝ) / r := by
    dsimp only [q]
    rw [ite_eq_right (by omega), ite_eq_left rfl]
  have hq_tsum : ∑' n, q n = 1 := by
    rw [tsum_eq_sum hq_supp, Finset.sum_range_succ]
    have hhead : ∑ n ∈ Finset.range M, q n = (M : ℝ) / r := by
      have hcongr : ∑ n ∈ Finset.range M, q n = ∑ _n ∈ Finset.range M, (1 / r) :=
        Finset.sum_congr rfl fun n hn => ite_eq_left (Finset.mem_range.mp hn)
      rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    change (∑ n ∈ Finset.range M, q n) + q M = 1
    rw [hhead, htail]
    ring
  have hq_log_tsum : ∑' n, q n * Real.logb 2 (n + 1) =
      (Real.logb 2 (Nat.factorial M) + (r - M) * Real.logb 2 (M + 1)) / r := by
    rw [tsum_eq_sum hq_log_supp, Finset.sum_range_succ]
    have hhead : ∑ n ∈ Finset.range M, q n * Real.logb 2 (n + 1) =
        (1 / r) * Real.logb 2 (Nat.factorial M) := by
      have hcongr : ∑ n ∈ Finset.range M, q n * Real.logb 2 (n + 1) =
          ∑ n ∈ Finset.range M, (1 / r) * Real.logb 2 (n + 1) :=
        Finset.sum_congr rfl fun n hn => by
          dsimp only [q]
          rw [ite_eq_left (Finset.mem_range.mp hn)]
      rw [hcongr, ← Finset.mul_sum, sum_range_logb_succ]
    change (∑ n ∈ Finset.range M, q n * Real.logb 2 (n + 1)) + q M * Real.logb 2 (M + 1) = _
    rw [hhead, htail]
    field_simp [hr_pos.ne']
  have hterm_nonneg : ∀ n : ℕ,
      0 ≤ (p n - q n) * (Real.logb 2 (n + 1) - Real.logb 2 (M + 1)) := by
    intro n
    rcases lt_trichotomy n M with hlt | rfl | hgt
    · have hqn : q n = 1 / r := by exact ite_eq_left hlt
      have hpq : p n - q n ≤ 0 := by linarith [hp_le n]
      have hlog : Real.logb 2 (n + 1) - Real.logb 2 (M + 1) ≤ 0 := by
        have hle : (n : ℝ) + 1 ≤ (M : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hlt.le
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        linarith [Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hle]
      exact mul_nonneg_of_nonpos_of_nonpos hpq hlog
    · simp
    · have hqn : q n = 0 := by
        dsimp only [q]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have hpq : 0 ≤ p n - q n := by linarith [hp_nonneg n]
      have hlog : 0 ≤ Real.logb 2 (n + 1) - Real.logb 2 (M + 1) := by
        have hle : (M : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hgt.le
        have hpos : (0 : ℝ) < (M : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M]
        linarith [Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hle]
      exact mul_nonneg hpq hlog
  have htsum_nonneg : 0 ≤ ∑' n,
      ((p n * Real.logb 2 (n + 1) - q n * Real.logb 2 (n + 1)) -
        (p n - q n) * Real.logb 2 (M + 1)) :=
    tsum_nonneg fun n => by
      have := hterm_nonneg n
      linarith
  rw [(hp_log.sub hq_log_sum).tsum_sub ((hp_sum.sub hq_sum).mul_right _),
    hp_log.tsum_sub hq_log_sum, ((hp_sum.sub hq_sum).tsum_mul_right _),
    hp_sum.tsum_sub hq_sum, hp_tsum, hq_tsum, hq_log_tsum] at htsum_nonneg
  linarith

private lemma prod_Icc_eq_factorial (n : ℕ) :
    ∏ k ∈ Finset.Icc 1 n, k = Nat.factorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hIcc, Finset.prod_insert hnotmem, ih, Nat.factorial_succ]

private lemma prod_Icc_rev_eq_factorial (n : ℕ) :
    ∏ k ∈ Finset.Icc 1 n, (n + 1 - k) = Nat.factorial n := by
  have hfac := prod_Icc_eq_factorial n
  rw [← hfac]
  refine Finset.prod_bij (fun k _ => n + 1 - k) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  · intro k₁ hk₁ k₂ hk₂ h
    simp only [Finset.mem_Icc] at hk₁ hk₂
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    refine ⟨n + 1 - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩

/-- For every positive integer `n ≥ 1`, `(n / 2) * log_2 n ≤ log_2 (n!)`. -/
theorem factorial_log2_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / 2 * Real.logb 2 n ≤ Real.logb 2 (Nat.factorial n) := by
  have hnat : n ^ n ≤ (Nat.factorial n) ^ 2 := by
    have hpow : n ^ n = ∏ _k ∈ Finset.Icc 1 n, n := by
      rw [Finset.prod_const, Nat.card_Icc]
      simp
    have hsq : (Nat.factorial n) ^ 2 = ∏ k ∈ Finset.Icc 1 n, k * (n + 1 - k) := by
      rw [sq, ← prod_Icc_eq_factorial n]
      conv_lhs => arg 2; rw [prod_Icc_eq_factorial n, ← prod_Icc_rev_eq_factorial n]
      rw [← Finset.prod_mul_distrib]
    rw [hpow, hsq]
    gcongr with k hk
    simp only [Finset.mem_Icc] at hk
    have hnonneg : 0 ≤ (k - 1) * (n - k) := Nat.zero_le _
    zify [hk.1, hk.2, (show k ≤ n + 1 by omega)] at hnonneg ⊢
    nlinarith
  have hreal : ((n : ℝ) ^ n) ≤ ((Nat.factorial n : ℝ) ^ 2) := by exact_mod_cast hnat
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ n := pow_pos (by exact_mod_cast hn) n
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hn_pos hreal
  rw [Real.logb_pow, Real.logb_pow] at hlog
  push_cast at hlog
  linarith

private lemma half_logb_le_extremal {r : ℝ} (hr : 1 < r) :
    (1 / 2 : ℝ) * Real.logb 2 r ≤
      (Real.logb 2 (Nat.factorial ⌊r⌋₊) + (r - ⌊r⌋₊) * Real.logb 2 (⌊r⌋₊ + 1)) / r := by
  set M : ℕ := ⌊r⌋₊
  set θ : ℝ := r - M
  have hr_pos : 0 < r := by linarith
  have hM_ge1 : 1 ≤ M := Nat.floor_pos.mpr hr.le
  have hθ_nonneg : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le hr_pos.le)
  have hθ_lt1 : θ < 1 := by
    have := Nat.lt_floor_add_one r
    linarith [show (M : ℝ) = (⌊r⌋₊ : ℝ) from rfl]
  have h1mθ_nonneg : 0 ≤ 1 - θ := by linarith
  have hconv_pt : (1 - θ) * (M : ℝ) + θ * ((M + 1 : ℕ) : ℝ) = r := by
    dsimp [θ]
    push_cast
    ring
  have hfac_step : Real.logb 2 (Nat.factorial M) + θ * Real.logb 2 (M + 1) =
      (1 - θ) * Real.logb 2 (Nat.factorial M) + θ * Real.logb 2 (Nat.factorial (M + 1)) := by
    have hfac : (Nat.factorial M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
    have hsucc : (M : ℝ) + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) M]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, Real.logb_mul hsucc hfac]
    ring
  have hfac_lb :
      (1 / 2 : ℝ) * ((1 - θ) * ((M : ℝ) * Real.logb 2 M) +
        θ * (((M : ℝ) + 1) * Real.logb 2 ((M : ℝ) + 1))) ≤
      Real.logb 2 (Nat.factorial M) + θ * Real.logb 2 (M + 1) := by
    rw [hfac_step]
    have h1 := factorial_log2_lower_bound hM_ge1
    have h2 := factorial_log2_lower_bound (by omega : 1 ≤ M + 1)
    push_cast at h2
    nlinarith
  have hconv := Real.convexOn_mul_log.2
    (Set.mem_Ici.mpr (Nat.cast_nonneg M))
    (Set.mem_Ici.mpr (Nat.cast_nonneg (M + 1)))
    h1mθ_nonneg hθ_nonneg (by ring)
  simp only [smul_eq_mul] at hconv
  rw [hconv_pt] at hconv
  push_cast at hconv
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hconv_logb : r * Real.logb 2 r ≤
      (1 - θ) * ((M : ℝ) * Real.logb 2 M) +
        θ * (((M : ℝ) + 1) * Real.logb 2 ((M : ℝ) + 1)) := by
    have hdiv := div_le_div_of_nonneg_right hconv hlog2_pos.le
    simp only [Real.logb, mul_div_assoc, add_div] at hdiv ⊢
    exact hdiv
  have hhalf : (1 / 2 : ℝ) * (r * Real.logb 2 r) ≤
      (1 / 2 : ℝ) * ((1 - θ) * ((M : ℝ) * Real.logb 2 M) +
        θ * (((M : ℝ) + 1) * Real.logb 2 ((M : ℝ) + 1))) :=
    mul_le_mul_of_nonneg_left hconv_logb (by norm_num)
  have hnum : (1 / 2 : ℝ) * (r * Real.logb 2 r) ≤
      Real.logb 2 (Nat.factorial M) + (r - M) * Real.logb 2 (M + 1) :=
    hhalf.trans hfac_lb
  have hfinal := div_le_div_of_nonneg_right hnum hr_pos.le
  calc (1 / 2 : ℝ) * Real.logb 2 r
    _ = ((1 / 2 : ℝ) * (r * Real.logb 2 r)) / r := by field_simp [hr_pos.ne']
    _ ≤ (Real.logb 2 (Nat.factorial M) + (r - M) * Real.logb 2 (M + 1)) / r := hfinal

end ExtremalAndFactorial

section DivergenceBound

private lemma ofReal_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ENNReal.ofReal (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ENNReal.ofReal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine ENNReal.ofReal_add_le.trans ?_
    gcongr

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [DiscreteMeasurableSpace X]

private lemma cell_weights_properties
    {P Q : PMF X} {μ : Measure Ω} {S : ℕ → Ω → X} {I : Ω → ℕ}
    (hsim : IsSimulator P Q μ S I) (hsub : Q.support ⊆ P.support)
    {x : X} (hx : x ∈ Q.support) :
    let p : ℕ → ℝ := fun n => μ.real (simulatorCell S I x n) / (Q x).toReal
    (∀ n, 0 ≤ p n) ∧
      (∀ n, p n ≤ 1 / likelihoodRatio Q P x) ∧
      Summable p ∧
      ∑' n, p n = 1 := by
  intro p
  have : IsProbabilityMeasure μ := isProbabilityMeasure_of_isSimulator hsim
  have hQ_pos : 0 < (Q x).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff Q x).mp hx) (Q.apply_ne_top x)
  have hP_pos : 0 < (P x).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff P x).mp (hsub hx)) (P.apply_ne_top x)
  have hp_nonneg : ∀ n, 0 ≤ p n := fun n => div_nonneg ENNReal.toReal_nonneg hQ_pos.le
  have hp_le : ∀ n, p n ≤ 1 / likelihoodRatio Q P x := by
    intro n
    have hcell_le : μ.real (simulatorCell S I x n) ≤ (P x).toReal :=
      ENNReal.toReal_mono (P.apply_ne_top x) (measure_simulatorCell_le_pmf_left hsim x n)
    calc p n
      _ = μ.real (simulatorCell S I x n) / (Q x).toReal := rfl
      _ ≤ (P x).toReal / (Q x).toReal := div_le_div_of_nonneg_right hcell_le hQ_pos.le
      _ = 1 / likelihoodRatio Q P x := by
        rw [likelihoodRatio_def]
        field_simp [hQ_pos.ne', hP_pos.ne']
  have hunion : (⋃ n : ℕ, simulatorCell S I x n) =
      {ω | S (I ω - 1) ω = x} ∩ {ω | 1 ≤ I ω} := by
    ext ω
    simp only [mem_iUnion, simulatorCell, mem_ofPred_eq, mem_inter_iff]
    exact ⟨fun ⟨n, hxω, hnω⟩ => ⟨hxω, by omega⟩, fun ⟨hxω, h1⟩ => ⟨I ω - 1, hxω, by omega⟩⟩
  have hdisj : Pairwise fun n m => Disjoint (simulatorCell S I x n) (simulatorCell S I x m) := by
    intro n m hnm
    refine Set.disjoint_left.mpr fun ω hn hm => hnm ?_
    have : n + 1 = m + 1 := hn.2.symm.trans hm.2
    omega
  have htsum_enn : ∑' n : ℕ, μ (simulatorCell S I x n) = Q x := by
    have hinter_ae : ({ω | S (I ω - 1) ω = x} ∩ {ω | 1 ≤ I ω} : Set Ω) =ᵐ[μ]
        {ω | S (I ω - 1) ω = x} := by
      filter_upwards [((isSimulator_iff P Q μ S I).mp hsim).2.2.2.1] with ω hω
      exact ⟨fun h => h.1, fun h => ⟨h, hω⟩⟩
    rw [← measure_iUnion₀ (fun n m hnm => (hdisj hnm).aedisjoint)
      (fun n => nullMeasurableSet_simulatorCell hsim x n), hunion,
      measure_congr hinter_ae, measure_selected_eq_pmf hsim x]
  have hsum_real : Summable (fun n => μ.real (simulatorCell S I x n)) :=
    ENNReal.summable_toReal (by rw [htsum_enn]; exact Q.apply_ne_top x)
  have htsum_real : ∑' n : ℕ, μ.real (simulatorCell S I x n) = (Q x).toReal := by
    simp only [Measure.real]
    rw [← ENNReal.tsum_toReal_eq (fun n => measure_ne_top μ _), htsum_enn]
  refine ⟨hp_nonneg, hp_le, hsum_real.div_const _, ?_⟩
  rw [tsum_div_const, htsum_real, div_self hQ_pos.ne']

private lemma per_symbol_kl_lower_bound
    {P Q : PMF X} {μ : Measure Ω} {S : ℕ → Ω → X} {I : Ω → ℕ}
    (hsim : IsSimulator P Q μ S I) (hsub : Q.support ⊆ P.support)
    (x : X) :
    ENNReal.ofReal ((Q x).toReal * ((1 / 2 : ℝ) * Real.logb 2 (likelihoodRatio Q P x))) ≤
      ∑' n : ℕ, ENNReal.ofReal (Real.logb 2 (n + 1)) * μ (simulatorCell S I x n) := by
  by_cases hx : x ∈ Q.support
  · have : IsProbabilityMeasure μ := isProbabilityMeasure_of_isSimulator hsim
    set r : ℝ := likelihoodRatio Q P x
    have hr_pos : 0 < r := likelihoodRatio_pos hsub hx
    have hQ_pos : 0 < (Q x).toReal :=
      ENNReal.toReal_pos ((PMF.mem_support_iff Q x).mp hx) (Q.apply_ne_top x)
    rcases le_or_gt r 1 with hr_le1 | hr_gt1
    · have hlog_nonpos : Real.logb 2 r ≤ 0 :=
        Real.logb_nonpos (by norm_num) hr_pos.le hr_le1
      have hmul_nonpos : (Q x).toReal * ((1 / 2 : ℝ) * Real.logb 2 r) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hQ_pos.le (by linarith)
      rw [ENNReal.ofReal_of_nonpos hmul_nonpos]
      exact bot_le
    · rcases cell_weights_properties hsim hsub hx with ⟨hp_nonneg, hp_le, hp_sum, hp_tsum⟩
      set p : ℕ → ℝ := fun n => μ.real (simulatorCell S I x n) / (Q x).toReal
      have hlog_nonneg : ∀ n : ℕ, 0 ≤ Real.logb 2 ((n : ℝ) + 1) := fun n =>
        Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hreal_nonneg : ∀ n : ℕ, 0 ≤ μ.real (simulatorCell S I x n) * Real.logb 2 (n + 1) :=
        fun n => mul_nonneg ENNReal.toReal_nonneg (hlog_nonneg n)
      have hterm_eq : ∀ n : ℕ,
          ENNReal.ofReal (Real.logb 2 (n + 1)) * μ (simulatorCell S I x n) =
            ENNReal.ofReal (μ.real (simulatorCell S I x n) * Real.logb 2 (n + 1)) := by
        intro n
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ (simulatorCell S I x n)),
          ← ENNReal.ofReal_mul (hlog_nonneg n), mul_comm]
        rfl
      simp_rw [hterm_eq]
      by_cases hp_log : Summable (fun n => p n * Real.logb 2 (n + 1))
      · have hreal_sum :
            Summable (fun n => μ.real (simulatorCell S I x n) * Real.logb 2 (n + 1)) := by
          refine (hp_log.mul_left (Q x).toReal).congr fun n => ?_
          dsimp [p]
          field_simp [hQ_pos.ne']
        have htsum_eq : ∑' n, μ.real (simulatorCell S I x n) * Real.logb 2 (n + 1) =
            (Q x).toReal * ∑' n, p n * Real.logb 2 (n + 1) := by
          rw [← hp_log.tsum_mul_left]
          refine tsum_congr fun n => ?_
          dsimp [p]
          field_simp [hQ_pos.ne']
        have hbound : (1 / 2 : ℝ) * Real.logb 2 r ≤ ∑' n, p n * Real.logb 2 (n + 1) :=
          (half_logb_le_extremal hr_gt1).trans
            (extremal_distribution_log_bound hr_gt1 hp_nonneg hp_le hp_sum hp_tsum hp_log)
        rw [← ENNReal.ofReal_tsum_of_nonneg hreal_nonneg hreal_sum, htsum_eq]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hbound hQ_pos.le)
      · have hreal_not_sum :
            ¬ Summable (fun n => μ.real (simulatorCell S I x n) * Real.logb 2 (n + 1)) := by
          intro hsum
          refine hp_log ((hsum.div_const (Q x).toReal).congr fun n => ?_)
          dsimp [p]
          ring
        have htop :
            ∑' n, ENNReal.ofReal (μ.real (simulatorCell S I x n) * Real.logb 2 (n + 1)) = ∞ := by
          by_contra hne_top
          exact hreal_not_sum ((ENNReal.summable_toReal hne_top).congr fun n =>
            ENNReal.toReal_ofReal (hreal_nonneg n))
        rw [htop]
        exact le_top
  · have hQx : Q x = 0 := by
      by_contra hne
      exact hx ((PMF.mem_support_iff Q x).mpr hne)
    simp [hQx]

private lemma simulatorCostENNReal_eq_sum_tsum_cells [Fintype X]
    {P Q : PMF X} {μ : Measure Ω} {S : ℕ → Ω → X} {I : Ω → ℕ}
    (hsim : IsSimulator P Q μ S I) :
    simulatorCostENNReal μ I =
      ∑ x : X, ∑' n : ℕ, ENNReal.ofReal (Real.logb 2 (n + 1)) * μ (simulatorCell S I x n) := by
  have hunion_eq : (⋃ p : X × ℕ, simulatorCell S I p.1 p.2) = {ω | 1 ≤ I ω} := by
    ext ω
    simp only [mem_iUnion, simulatorCell, mem_ofPred_eq, Prod.exists]
    exact ⟨fun ⟨_, n, _, hn⟩ => by omega, fun h1 => ⟨S (I ω - 1) ω, I ω - 1, rfl, by omega⟩⟩
  have hdisj : Pairwise fun p q : X × ℕ =>
      Disjoint (simulatorCell S I p.1 p.2) (simulatorCell S I q.1 q.2) := by
    intro p q hpq
    refine Set.disjoint_left.mpr fun ω hp hq => hpq ?_
    ext
    · exact hp.1.symm.trans hq.1
    · have : p.2 + 1 = q.2 + 1 := hp.2.symm.trans hq.2
      omega
  rw [simulatorCostENNReal_def, ← setLIntegral_univ,
    ← setLIntegral_congr (ae_one_le_eq_univ hsim), ← hunion_eq,
    lintegral_iUnion₀ (fun p => nullMeasurableSet_simulatorCell hsim p.1 p.2)
      (fun p q hpq => (hdisj hpq).aedisjoint)]
  have hcell_int : ∀ p : X × ℕ,
      ∫⁻ ω in simulatorCell S I p.1 p.2, ENNReal.ofReal (Real.logb 2 (I ω)) ∂μ =
        ENNReal.ofReal (Real.logb 2 (p.2 + 1)) * μ (simulatorCell S I p.1 p.2) := by
    intro p
    have hconst : EqOn (fun ω => ENNReal.ofReal (Real.logb 2 (I ω)))
        (fun _ => ENNReal.ofReal (Real.logb 2 (p.2 + 1))) (simulatorCell S I p.1 p.2) :=
      fun _ hω => by simp [hω.2]
    rw [setLIntegral_congr_fun₀ (nullMeasurableSet_simulatorCell hsim p.1 p.2)
      hconst.eventuallyEq, setLIntegral_const]
  simp_rw [hcell_int]
  rw [tsum_prod', tsum_fintype]

/-- Kullback–Leibler divergence lower bound on the expected base-2 logarithmic cost of any
simulator, stated in `ℝ≥0∞`. -/
theorem kl_lower_bound_ennreal [Fintype X]
    {P Q : PMF X} {μ : Measure Ω} {S : ℕ → Ω → X} {I : Ω → ℕ}
    (hsim : IsSimulator P Q μ S I) :
    ENNReal.ofReal (klDivBase2 Q P / 2) ≤ simulatorCostENNReal μ I := by
  have hsub : Q.support ⊆ P.support := support_subset_of_isSimulator hsim
  have hkl_sum : klDivBase2 Q P / 2 =
      ∑ x : X, (Q x).toReal * ((1 / 2 : ℝ) * Real.logb 2 (likelihoodRatio Q P x)) := by
    rw [klDivBase2_def, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [likelihoodRatio_def]
    ring
  calc ENNReal.ofReal (klDivBase2 Q P / 2)
    _ = ENNReal.ofReal (∑ x : X,
          (Q x).toReal * ((1 / 2 : ℝ) * Real.logb 2 (likelihoodRatio Q P x))) := by rw [hkl_sum]
    _ ≤ ∑ x : X, ENNReal.ofReal
          ((Q x).toReal * ((1 / 2 : ℝ) * Real.logb 2 (likelihoodRatio Q P x))) :=
      ofReal_sum_le Finset.univ _
    _ ≤ ∑ x : X,
          ∑' n : ℕ, ENNReal.ofReal (Real.logb 2 (n + 1)) * μ (simulatorCell S I x n) :=
      Finset.sum_le_sum fun x _ => per_symbol_kl_lower_bound hsim hsub x
    _ = simulatorCostENNReal μ I := (simulatorCostENNReal_eq_sum_tsum_cells hsim).symm

/-- Kullback–Leibler divergence lower bound on the expected base-2 logarithmic cost of any
simulator: `E[log_2 I] ≥ (1 / 2) * D(Q || P)`. -/
theorem kl_lower_bound [Fintype X]
    {P Q : PMF X} {μ : Measure Ω} {S : ℕ → Ω → X} {I : Ω → ℕ}
    (hsim : IsSimulator P Q μ S I)
    (hint : Integrable (fun ω => Real.logb 2 (I ω)) μ) :
    klDivBase2 Q P / 2 ≤ simulatorCost μ I :=
  real_le_simulatorCost_of_ennreal_le hsim hint (kl_lower_bound_ennreal hsim)

end DivergenceBound

section MainLowerBounds

variable {Ω X : Type*} [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X]
  [DiscreteMeasurableSpace X]

private lemma max_div_two (a b : ℝ) : max a b / 2 = max (a / 2) (b / 2) := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab, max_eq_right (by linarith)]
  · rw [max_eq_left hba, max_eq_left (by linarith)]

/-- Main lower bound on the expected base-2 logarithmic cost of any simulator, stated in
`ℝ≥0∞`. -/
theorem cost_lower_bound_ennreal
    {P Q : PMF X} {μ : Measure Ω} {S : ℕ → Ω → X} {I : Ω → ℕ}
    (hsim : IsSimulator P Q μ S I) :
    ENNReal.ofReal (max (klDivBase2 Q P) (l1Dist Q P) / 2) ≤ simulatorCostENNReal μ I := by
  rw [max_div_two, ENNReal.ofReal_max]
  exact max_le (kl_lower_bound_ennreal hsim) (tv_lower_bound_ennreal hsim)

/-- Main lower bound on the expected base-2 logarithmic cost of any simulator:
`E[log_2 I] ≥ (1 / 2) * max { D(Q || P), ‖Q - P‖_1 }`. -/
theorem cost_lower_bound
    {P Q : PMF X} {μ : Measure Ω} {S : ℕ → Ω → X} {I : Ω → ℕ}
    (hsim : IsSimulator P Q μ S I)
    (hint : Integrable (fun ω => Real.logb 2 (I ω)) μ) :
    max (klDivBase2 Q P) (l1Dist Q P) / 2 ≤ simulatorCost μ I := by
  rw [max_div_two]
  exact max_le (kl_lower_bound hsim hint) (tv_lower_bound hsim hint)

end MainLowerBounds

end Papers.arxiv_2608_26996
