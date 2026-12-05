module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rinaldo B. Schinazi, "Poisson approximation
   by coupling", arXiv:2605.01894, https://arxiv.org/abs/2605.01894. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Single-Trial Coupling of Bernoulli and Poisson Random Variables

Formalizes Section 2 of Rinaldo B. Schinazi, *Poisson approximation by coupling*
(`arXiv:2605.01894`), constructing a quantile coupling `(L, B)` of a `Poisson(p)` random
variable `L` and a `Bernoulli(p)` random variable `B` from a single uniform random variable
`U` on `(0, 1)` for `p ∈ (0, 1)`, and proving `𝔼 |L - B| = 2 (e^{-p} - (1 - p)) ≤ p ^ 2`.

## Main definitions

- `Papers.arxiv_2605_01894.poissonWeight`: Poisson probability weights `r_k = e^{-p} p^k / k!`.
- `Papers.arxiv_2605_01894.poissonPartialSum`: cumulative Poisson probabilities
  `s_k = ∑_{j ≤ k} r_j`.
- `Papers.arxiv_2605_01894.unitUniformMeasure`: uniform probability measure on `(0, 1)`.
- `Papers.arxiv_2605_01894.coupledBernoulli`: `Bernoulli(p)` variable coupled to `U`.
- `Papers.arxiv_2605_01894.coupledPoisson`: `Poisson(p)` variable coupled to `U`.

## Main results

- `Papers.arxiv_2605_01894.hasLaw_coupledBernoulli`: `coupledBernoulli p` has law
  `Ber(1, 0, p)` under `unitUniformMeasure`.
- `Papers.arxiv_2605_01894.hasLaw_coupledPoisson`: `coupledPoisson p` has law
  `Po(p)` under `unitUniformMeasure`.
- `Papers.arxiv_2605_01894.integral_abs_coupledPoisson_sub_coupledBernoulli`: exact
  expectation identity `𝔼 |L - B| = 2 (e^{-p} - (1 - p))`.
- `Papers.arxiv_2605_01894.integral_abs_coupledPoisson_sub_coupledBernoulli_le_sq`:
  Equation (1), `𝔼 |L - B| ≤ p ^ 2`.

## Source correspondence

- Section 2 (`arXiv:2605.01894`, `main.tex`, lines 70–108).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal Nat Topology unitInterval

namespace Papers.arxiv_2605_01894

/-! ### Poisson Weights and Cumulative Sums -/

/-- The `k`-th Poisson probability weight `r_k = e^{-p} p^k / k!`. -/
@[expose] noncomputable def poissonWeight (p : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-p) * p ^ k / (k.factorial : ℝ)

lemma poissonWeight_def (p : ℝ) (k : ℕ) :
    poissonWeight p k = Real.exp (-p) * p ^ k / (k.factorial : ℝ) := rfl

@[simp]
lemma poissonWeight_zero (p : ℝ) : poissonWeight p 0 = Real.exp (-p) := by
  simp [poissonWeight]

lemma poissonWeight_pos {p : ℝ} (hp : 0 < p) (k : ℕ) : 0 < poissonWeight p k := by
  rw [poissonWeight]
  positivity

lemma poissonWeight_nonneg {p : ℝ} (hp : 0 ≤ p) (k : ℕ) : 0 ≤ poissonWeight p k := by
  rw [poissonWeight]
  positivity

lemma hasSum_poissonWeight {p : ℝ} (hp : 0 ≤ p) : HasSum (poissonWeight p) 1 :=
  (hasSum_one_poissonMeasure ⟨p, hp⟩).congr fun _ ↦ rfl

/-- The `k`-th cumulative Poisson probability `s_k = r_0 + r_1 + ⋯ + r_k`. -/
@[expose] noncomputable def poissonPartialSum (p : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), poissonWeight p j

lemma poissonPartialSum_def (p : ℝ) (k : ℕ) :
    poissonPartialSum p k = ∑ j ∈ Finset.range (k + 1), poissonWeight p j := rfl

@[simp]
lemma poissonPartialSum_zero (p : ℝ) : poissonPartialSum p 0 = Real.exp (-p) := by
  simp [poissonPartialSum]

lemma poissonPartialSum_succ (p : ℝ) (k : ℕ) :
    poissonPartialSum p (k + 1) = poissonPartialSum p k + poissonWeight p (k + 1) := by
  simp [poissonPartialSum, Finset.sum_range_succ]

lemma strictMono_poissonPartialSum {p : ℝ} (hp : 0 < p) : StrictMono (poissonPartialSum p) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [poissonPartialSum_succ]
  linarith [poissonWeight_pos hp (k + 1)]

lemma poissonPartialSum_pos {p : ℝ} (hp : 0 < p) (k : ℕ) : 0 < poissonPartialSum p k := by
  have h0 : 0 < poissonPartialSum p 0 := by
    rw [poissonPartialSum_zero]
    positivity
  exact lt_of_lt_of_le h0 ((strictMono_poissonPartialSum hp).monotone (Nat.zero_le k))

lemma tendsto_poissonPartialSum {p : ℝ} (hp : 0 ≤ p) :
    Tendsto (poissonPartialSum p) atTop (𝓝 1) := by
  have h := (hasSum_poissonWeight hp).tendsto_sum_nat
  exact h.comp (tendsto_add_atTop_nat 1)

lemma poissonPartialSum_lt_one {p : ℝ} (hp : 0 < p) (k : ℕ) : poissonPartialSum p k < 1 := by
  have hmono : Monotone (poissonPartialSum p) := (strictMono_poissonPartialSum hp).monotone
  have hle : poissonPartialSum p (k + 1) ≤ 1 :=
    ge_of_tendsto (tendsto_poissonPartialSum hp.le)
      (Filter.eventually_atTop.mpr ⟨k + 1, fun m hm ↦ hmono hm⟩)
  rw [poissonPartialSum_succ] at hle
  linarith [poissonWeight_pos hp (k + 1)]

/-- For `p > 0`, `1 - p < e^{-p}`. -/
theorem one_sub_lt_exp_neg {p : ℝ} (hp : 0 < p) : 1 - p < Real.exp (-p) := by
  have h := Real.add_one_lt_exp (neg_ne_zero.mpr hp.ne')
  linarith

/-- For `p > 0` and `u < 1`, there exists `k : ℕ` with `u ≤ s_k`. -/
theorem exists_poissonPartialSum_ge {p u : ℝ} (hp : 0 < p) (hu : u < 1) :
    ∃ k : ℕ, u ≤ poissonPartialSum p k := by
  have htend := tendsto_poissonPartialSum hp.le
  have hev : ∀ᶠ k in atTop, u < poissonPartialSum p k :=
    (tendsto_order.mp htend).1 u hu
  obtain ⟨k, hk⟩ := hev.exists
  exact ⟨k, hk.le⟩

/-! ### Coupled Bernoulli and Poisson Construction -/

/-- The uniform probability measure on `(0, 1)`. -/
@[expose] noncomputable def unitUniformMeasure : Measure ℝ :=
  volume.restrict (Set.Ioo (0 : ℝ) 1)

lemma unitUniformMeasure_def : unitUniformMeasure = volume.restrict (Set.Ioo (0 : ℝ) 1) := rfl

instance isProbabilityMeasure_unitUniformMeasure : IsProbabilityMeasure unitUniformMeasure where
  measure_univ := by
    rw [unitUniformMeasure, Measure.restrict_apply_univ, Real.volume_Ioo]
    norm_num

/-- Bernoulli random variable with parameter `p` constructed from `u : ℝ` via `u > 1 - p`. -/
@[expose] noncomputable def coupledBernoulli (p : ℝ) (u : ℝ) : ℕ :=
  if u ≤ 1 - p then 0 else 1

lemma coupledBernoulli_def (p u : ℝ) :
    coupledBernoulli p u = if u ≤ 1 - p then 0 else 1 := rfl

lemma coupledBernoulli_of_le {p u : ℝ} (hu : u ≤ 1 - p) : coupledBernoulli p u = 0 :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h hu)

lemma coupledBernoulli_of_lt {p u : ℝ} (hu : u < 1 - p) : coupledBernoulli p u = 0 :=
  coupledBernoulli_of_le hu.le

lemma coupledBernoulli_of_gt {p u : ℝ} (hu : 1 - p < u) : coupledBernoulli p u = 1 :=
  ite_eq_right_iff.mpr fun h ↦ False.elim ((not_le.mpr hu) h)

lemma coupledBernoulli_eq_zero_or_one (p u : ℝ) :
    coupledBernoulli p u = 0 ∨ coupledBernoulli p u = 1 := by
  by_cases hu : u ≤ 1 - p <;> simp [coupledBernoulli, hu]

@[fun_prop]
theorem measurable_coupledBernoulli (p : ℝ) : Measurable (coupledBernoulli p) := by
  unfold coupledBernoulli
  exact Measurable.ite measurableSet_Iic measurable_const measurable_const

/-- Poisson random variable with parameter `p` constructed from `u : ℝ` via the cumulative
intervals `(s_{k-1}, s_k]`. -/
@[expose] noncomputable def coupledPoisson (p : ℝ) (u : ℝ) : ℕ :=
  if hu : 0 < p ∧ u < 1 then
    Nat.find (exists_poissonPartialSum_ge hu.1 hu.2)
  else 0

lemma coupledPoisson_def (p u : ℝ) :
    coupledPoisson p u =
      if hu : 0 < p ∧ u < 1 then Nat.find (exists_poissonPartialSum_ge hu.1 hu.2) else 0 := rfl

lemma coupledPoisson_le_iff_of_lt_one {p u : ℝ} (hp : 0 < p) (hu : u < 1) (m : ℕ) :
    coupledPoisson p u ≤ m ↔ u ≤ poissonPartialSum p m := by
  classical
  dsimp only [coupledPoisson]
  split_ifs with h
  · rw [Nat.find_le_iff]
    refine ⟨?_, fun hm ↦ ⟨m, le_rfl, hm⟩⟩
    rintro ⟨k, hkm, hk⟩
    exact hk.trans ((strictMono_poissonPartialSum hp).monotone hkm)
  · exact False.elim (h ⟨hp, hu⟩)

lemma coupledPoisson_eq_zero_iff_of_lt_one {p u : ℝ} (hp : 0 < p) (hu : u < 1) :
    coupledPoisson p u = 0 ↔ u ≤ poissonPartialSum p 0 := by
  rw [← Nat.le_zero, coupledPoisson_le_iff_of_lt_one hp hu 0]

lemma coupledPoisson_eq_zero_of_lt {p u : ℝ} (hp : 0 < p) (hu : u < poissonWeight p 0) :
    coupledPoisson p u = 0 := by
  have h0 : poissonWeight p 0 = poissonPartialSum p 0 := by simp
  have hu1 : u < 1 := hu.trans (h0 ▸ poissonPartialSum_lt_one hp 0)
  exact (coupledPoisson_eq_zero_iff_of_lt_one hp hu1).mpr (h0 ▸ hu.le)

lemma coupledPoisson_eq_succ_iff_of_lt_one {p u : ℝ} (hp : 0 < p) (hu : u < 1) (k : ℕ) :
    coupledPoisson p u = k + 1 ↔
      poissonPartialSum p k < u ∧ u ≤ poissonPartialSum p (k + 1) := by
  rw [Nat.le_antisymm_iff, and_comm,
    coupledPoisson_le_iff_of_lt_one hp hu (k + 1),
    Nat.succ_le_iff, ← not_le,
    coupledPoisson_le_iff_of_lt_one hp hu k, not_le]

lemma coupledPoisson_eq_of_Ioo {p u : ℝ} (hp : 0 < p) {k : ℕ} (hk : 1 ≤ k)
    (hlo : poissonPartialSum p (k - 1) < u) (hhi : u < poissonPartialSum p k) :
    coupledPoisson p u = k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  have hu1 : u < 1 := hhi.trans (poissonPartialSum_lt_one hp (m + 1))
  exact (coupledPoisson_eq_succ_iff_of_lt_one hp hu1 m).mpr ⟨hlo, hhi.le⟩

@[fun_prop]
theorem measurable_coupledPoisson (p : ℝ) : Measurable (coupledPoisson p) := by
  by_cases hp : 0 < p
  · refine measurable_of_Iic fun (m : ℕ) ↦ ?_
    have hset : coupledPoisson p ⁻¹' Set.Iic m =
        Set.Iic (poissonPartialSum p m) ∪ Set.Ici 1 := by
      ext u
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_Ici]
      by_cases hu : u < 1
      · rw [coupledPoisson_le_iff_of_lt_one hp hu m]
        exact ⟨Or.inl, fun h ↦ h.elim id (fun h1 ↦ by linarith)⟩
      · have h1 : 1 ≤ u := not_lt.mp hu
        have h0 : coupledPoisson p u = 0 :=
          dite_eq_right_iff.mpr fun h ↦ False.elim (hu h.2)
        simp [h0, h1]
    rw [hset]
    exact measurableSet_Iic.union measurableSet_Ici
  · have hzero : coupledPoisson p = fun _ ↦ 0 := by
      ext u
      exact dite_eq_right_iff.mpr fun h ↦ False.elim (hp h.1)
    rw [hzero]
    exact measurable_const

/-! ### Joint Coupling Characterization -/

/-- On `u < 1 - p`, the coupled pair `(L, B)` equals `(0, 0)`. -/
theorem coupled_pair_of_lt_one_sub {p u : ℝ} (hp : 0 < p) (hu : u < 1 - p) :
    coupledPoisson p u = 0 ∧ coupledBernoulli p u = 0 := by
  refine ⟨coupledPoisson_eq_zero_of_lt hp ?_, coupledBernoulli_of_lt hu⟩
  rw [poissonWeight_zero]
  exact hu.trans (one_sub_lt_exp_neg hp)

/-- On `1 - p < u < r_0`, the coupled pair `(L, B)` equals `(0, 1)`. -/
theorem coupled_pair_of_Ioo_one_sub_weight_zero {p u : ℝ} (hp : 0 < p)
    (hlo : 1 - p < u) (hhi : u < poissonWeight p 0) :
    coupledPoisson p u = 0 ∧ coupledBernoulli p u = 1 :=
  ⟨coupledPoisson_eq_zero_of_lt hp hhi, coupledBernoulli_of_gt hlo⟩

/-- On `s_{k-1} < u < s_k` (`k ≥ 1`), the coupled pair `(L, B)` equals `(k, 1)`. -/
theorem coupled_pair_of_Ioo_partialSum {p u : ℝ} (hp : 0 < p) {k : ℕ} (hk : 1 ≤ k)
    (hlo : poissonPartialSum p (k - 1) < u) (hhi : u < poissonPartialSum p k) :
    coupledPoisson p u = k ∧ coupledBernoulli p u = 1 := by
  refine ⟨coupledPoisson_eq_of_Ioo hp hk hlo hhi, coupledBernoulli_of_gt ?_⟩
  have h0le : poissonPartialSum p 0 ≤ poissonPartialSum p (k - 1) :=
    (strictMono_poissonPartialSum hp).monotone (Nat.zero_le _)
  rw [poissonPartialSum_zero] at h0le
  linarith [one_sub_lt_exp_neg hp]

/-- Whenever `1 ≤ L(u)` for `u < 1`, we have `B(u) = 1`. -/
theorem coupledBernoulli_eq_one_of_coupledPoisson_pos {p u : ℝ} (hp : 0 < p) (hu : u < 1)
    (hL : 1 ≤ coupledPoisson p u) : coupledBernoulli p u = 1 := by
  apply coupledBernoulli_of_gt
  have hnot0 : ¬ coupledPoisson p u ≤ 0 := Nat.not_le.mpr hL
  rw [coupledPoisson_le_iff_of_lt_one hp hu 0, not_le, poissonPartialSum_zero] at hnot0
  linarith [one_sub_lt_exp_neg hp]

/-! ### Marginal Laws Under the Uniform Measure on `(0, 1)` -/

/-- Under `unitUniformMeasure`, `coupledBernoulli p` follows `Ber(1, 0, p)`. -/
theorem hasLaw_coupledBernoulli {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    HasLaw (coupledBernoulli p) (ProbabilityTheory.bernoulliMeasure 1 0 p) unitUniformMeasure := by
  refine ⟨(measurable_coupledBernoulli (p : ℝ)).aemeasurable, ?_⟩
  refine eq_bernoulliMeasure ?_ ?_ ?_ ?_
  · intro s hs h1 h0
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆ coupledBernoulli p ⁻¹' s := by
      intro u _
      rcases coupledBernoulli_eq_zero_or_one p u with hB | hB <;> simp [hB, h0, h1]
    rw [Measure.map_apply (measurable_coupledBernoulli _) hs, unitUniformMeasure,
      Measure.restrict_apply (measurable_coupledBernoulli _ hs), Set.inter_eq_right.mpr hsub,
      Real.volume_Ioo]
    norm_num
  · intro s hs h1 h0
    have hinter : coupledBernoulli p ⁻¹' s ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (1 - (p : ℝ)) 1 := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo, coupledBernoulli]
      split_ifs with hu
      · simp only [h0, false_and, false_iff, not_and]
        intro hlt _
        linarith
      · exact ⟨fun h ↦ ⟨not_le.mp hu, h.2.2⟩, fun h ↦ ⟨h1, ⟨by linarith [h.1], h.2⟩⟩⟩
    rw [Measure.map_apply (measurable_coupledBernoulli _) hs, unitUniformMeasure,
      Measure.restrict_apply (measurable_coupledBernoulli _ hs), hinter, Real.volume_Ioo]
    have hnn : (1 : ℝ) - (1 - (p : ℝ)) = ((unitInterval.toNNReal p : ℝ≥0) : ℝ) := by
      simp [sub_sub_cancel]
    rw [hnn, ENNReal.ofReal_coe_nnreal]
  · intro s hs h1 h0
    have hinter : coupledBernoulli p ⁻¹' s ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioc (0 : ℝ) (1 - (p : ℝ)) := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo, Set.mem_Ioc, coupledBernoulli]
      split_ifs with hu
      · exact ⟨fun h ↦ ⟨h.2.1, hu⟩, fun h ↦ ⟨h0, ⟨h.1, by linarith⟩⟩⟩
      · simp [h1, hu]
    rw [Measure.map_apply (measurable_coupledBernoulli _) hs, unitUniformMeasure,
      Measure.restrict_apply (measurable_coupledBernoulli _ hs), hinter, Real.volume_Ioc,
      sub_zero]
    have hnn : (1 : ℝ) - (p : ℝ) = ((unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0) : ℝ) := by
      simp
    rw [hnn, ENNReal.ofReal_coe_nnreal]
  · intro s hs h1 h0
    have hempty : coupledBernoulli p ⁻¹' s = ∅ := by
      ext u
      rcases coupledBernoulli_eq_zero_or_one p u with hB | hB <;> simp [hB, h0, h1]
    rw [Measure.map_apply (measurable_coupledBernoulli _) hs, hempty, measure_empty]

/-- Under `unitUniformMeasure`, `coupledPoisson p` follows `Po(p)`. -/
theorem hasLaw_coupledPoisson {p : ℝ≥0} (hp0 : 0 < p) :
    HasLaw (coupledPoisson (p : ℝ)) (ProbabilityTheory.poissonMeasure p) unitUniformMeasure := by
  have hpR : (0 : ℝ) < (p : ℝ) := NNReal.coe_pos.mpr hp0
  refine ⟨(measurable_coupledPoisson (p : ℝ)).aemeasurable, ?_⟩
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [Measure.map_apply (measurable_coupledPoisson _) (measurableSet_singleton k),
    unitUniformMeasure,
    Measure.restrict_apply (measurable_coupledPoisson _ (measurableSet_singleton k)),
    poissonMeasure_singleton]
  cases k with
  | zero =>
    have hinter : coupledPoisson (p : ℝ) ⁻¹' {0} ∩ Set.Ioo (0 : ℝ) 1 =
        Set.Ioc (0 : ℝ) (poissonPartialSum (p : ℝ) 0) := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioo,
        Set.mem_Ioc]
      refine ⟨fun ⟨hL, hu0, hu1⟩ ↦ ⟨hu0, (coupledPoisson_eq_zero_iff_of_lt_one hpR hu1).mp hL⟩, ?_⟩
      rintro ⟨hu0, hus⟩
      have hu1 : u < 1 := hus.trans_lt (poissonPartialSum_lt_one hpR 0)
      exact ⟨(coupledPoisson_eq_zero_iff_of_lt_one hpR hu1).mpr hus, hu0, hu1⟩
    rw [hinter, Real.volume_Ioc, sub_zero, poissonPartialSum_zero]
    simp
  | succ m =>
    have hinter : coupledPoisson (p : ℝ) ⁻¹' {m + 1} ∩ Set.Ioo (0 : ℝ) 1 =
        Set.Ioc (poissonPartialSum (p : ℝ) m) (poissonPartialSum (p : ℝ) (m + 1)) := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioo,
        Set.mem_Ioc]
      refine ⟨fun ⟨hL, _, hu1⟩ ↦ (coupledPoisson_eq_succ_iff_of_lt_one hpR hu1 m).mp hL, ?_⟩
      rintro ⟨hlo, hhi⟩
      have hu0 : 0 < u := (poissonPartialSum_pos hpR m).trans hlo
      have hu1 : u < 1 := hhi.trans_lt (poissonPartialSum_lt_one hpR (m + 1))
      exact ⟨(coupledPoisson_eq_succ_iff_of_lt_one hpR hu1 m).mpr ⟨hlo, hhi⟩, hu0, hu1⟩
    rw [hinter, Real.volume_Ioc, poissonPartialSum_succ, add_sub_cancel_left, poissonWeight]

/-! ### Exact Expectation Identity and Equation (1) -/

/-- Pointwise identity on `(0, 1)`:
`|L(u) - B(u)| = L(u) - B(u) + 2 · 𝟏_{(1 - p, r_0]}(u)`. -/
theorem abs_coupledPoisson_sub_coupledBernoulli_eq {p u : ℝ} (hp0 : 0 < p)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    |(coupledPoisson p u : ℝ) - (coupledBernoulli p u : ℝ)| =
      (coupledPoisson p u : ℝ) - (coupledBernoulli p u : ℝ) +
        2 * Set.indicator (Set.Ioc (1 - p) (poissonWeight p 0)) (1 : ℝ → ℝ) u := by
  by_cases hu_le : u ≤ 1 - p
  · have hB : coupledBernoulli p u = 0 := coupledBernoulli_of_le hu_le
    have hL : coupledPoisson p u = 0 :=
      coupledPoisson_eq_zero_of_lt hp0 (hu_le.trans_lt (by simpa using one_sub_lt_exp_neg hp0))
    have hnot : u ∉ Set.Ioc (1 - p) (poissonWeight p 0) := fun h ↦ not_lt.mpr hu_le h.1
    simp only [hB, hL, Nat.cast_zero, sub_self, abs_zero, Set.indicator_of_notMem hnot,
      mul_zero, add_zero]
  · have hu_gt : 1 - p < u := not_le.mp hu_le
    have hB : coupledBernoulli p u = 1 := coupledBernoulli_of_gt hu_gt
    by_cases hL0 : coupledPoisson p u = 0
    · have hus : u ≤ poissonWeight p 0 := by
        simpa using (coupledPoisson_eq_zero_iff_of_lt_one hp0 hu.2).mp hL0
      have hmem : u ∈ Set.Ioc (1 - p) (poissonWeight p 0) := ⟨hu_gt, hus⟩
      simp only [hL0, hB, Nat.cast_zero, Nat.cast_one, zero_sub, abs_neg, abs_one,
        Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
      norm_num
    · have hL1 : 1 ≤ coupledPoisson p u := Nat.one_le_iff_ne_zero.mpr hL0
      have hnot : u ∉ Set.Ioc (1 - p) (poissonWeight p 0) := by
        rintro ⟨_, hus⟩
        apply hL0
        exact (coupledPoisson_eq_zero_iff_of_lt_one hp0 hu.2).mpr (by simpa using hus)
      have hnonneg : (0 : ℝ) ≤ (coupledPoisson p u : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (coupledPoisson p u : ℝ) := Nat.one_le_cast.mpr hL1
        linarith
      simp only [hB, Nat.cast_one, abs_of_nonneg hnonneg, Set.indicator_of_notMem hnot,
        mul_zero, add_zero]

lemma integrable_coe_coupledBernoulli (p : ℝ) :
    Integrable (fun u ↦ (coupledBernoulli p u : ℝ)) unitUniformMeasure := by
  refine (integrable_const (1 : ℝ)).mono'
    ((Measurable.of_discrete.comp (measurable_coupledBernoulli p)).aestronglyMeasurable)
    (ae_of_all _ fun u ↦ ?_)
  rcases coupledBernoulli_eq_zero_or_one p u with h | h <;> simp [h]

lemma integrable_coe_coupledPoisson {p : ℝ≥0} (hp0 : 0 < p) :
    Integrable (fun u ↦ (coupledPoisson (p : ℝ) u : ℝ)) unitUniformMeasure := by
  change Integrable ((fun k : ℕ ↦ (k : ℝ)) ∘ coupledPoisson (p : ℝ)) unitUniformMeasure
  rw [← integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
    (hasLaw_coupledPoisson hp0).aemeasurable, (hasLaw_coupledPoisson hp0).map_eq,
    integrable_poissonMeasure_iff]
  have h1 : HasSum (fun n : ℕ ↦ ((p : ℝ) ^ n / (n ! : ℝ)) * (n : ℝ))
      ((p : ℝ) * Real.exp (p : ℝ)) := by
    have h0 := (NormedSpace.expSeries_div_hasSum_exp (p : ℝ)).mul_left (p : ℝ)
    rw [← hasSum_nat_add_iff' 1]
    convert h0 using 1
    · ext n
      simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ']
      field_simp
    · simp [Real.exp_eq_exp_ℝ]
  refine (h1.mul_left (Real.exp (-(p : ℝ)))).summable.congr fun n ↦ ?_
  rw [Real.norm_natCast]
  ring

/-- Exact expectation formula (Section 2 of `arXiv:2605.01894`):
`𝔼 |L - B| = 2 (e^{-p} - (1 - p))`. -/
theorem integral_abs_coupledPoisson_sub_coupledBernoulli {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∫ u, |(coupledPoisson (p : ℝ) u : ℝ) - (coupledBernoulli (p : ℝ) u : ℝ)| ∂unitUniformMeasure =
      2 * (Real.exp (-(p : ℝ)) - (1 - (p : ℝ))) := by
  let pNN : ℝ≥0 := unitInterval.toNNReal p
  have hpNN : 0 < pNN := hp0
  have hL_int : Integrable (fun u ↦ (coupledPoisson (p : ℝ) u : ℝ)) unitUniformMeasure :=
    integrable_coe_coupledPoisson (p := pNN) hpNN
  have hB_int : Integrable (fun u ↦ (coupledBernoulli (p : ℝ) u : ℝ)) unitUniformMeasure :=
    integrable_coe_coupledBernoulli (p : ℝ)
  let s : Set ℝ := Set.Ioc (1 - (p : ℝ)) (poissonWeight (p : ℝ) 0)
  have hs_meas : MeasurableSet s := measurableSet_Ioc
  have hind_int : Integrable (fun u ↦ (2 : ℝ) * s.indicator (1 : ℝ → ℝ) u) unitUniformMeasure :=
    ((integrable_const (1 : ℝ)).indicator hs_meas).const_mul 2
  have hae :
      (fun u ↦ |(coupledPoisson (p : ℝ) u : ℝ) - (coupledBernoulli (p : ℝ) u : ℝ)|)
        =ᵐ[unitUniformMeasure]
        fun u ↦ (coupledPoisson (p : ℝ) u : ℝ) - (coupledBernoulli (p : ℝ) u : ℝ) +
          2 * s.indicator (1 : ℝ → ℝ) u := by
    rw [Filter.EventuallyEq, ae_iff, unitUniformMeasure, Measure.restrict_apply']
    · have hsub : {u | ¬ |(coupledPoisson (p : ℝ) u : ℝ) - (coupledBernoulli (p : ℝ) u : ℝ)| =
          (coupledPoisson (p : ℝ) u : ℝ) - (coupledBernoulli (p : ℝ) u : ℝ) +
            2 * s.indicator (1 : ℝ → ℝ) u} ∩ Set.Ioo (0 : ℝ) 1 = ∅ := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_and]
        intro hneq hu
        exact hneq (abs_coupledPoisson_sub_coupledBernoulli_eq hp0 hu)
      rw [hsub, measure_empty]
    · exact measurableSet_Ioo
  rw [integral_congr_ae hae]
  have hsplit :
      ∫ u, ((coupledPoisson (p : ℝ) u : ℝ) - (coupledBernoulli (p : ℝ) u : ℝ) +
        2 * s.indicator (1 : ℝ → ℝ) u) ∂unitUniformMeasure =
      (∫ u, (coupledPoisson (p : ℝ) u : ℝ) ∂unitUniformMeasure) -
        (∫ u, (coupledBernoulli (p : ℝ) u : ℝ) ∂unitUniformMeasure) +
        2 * unitUniformMeasure.real s := by
    rw [integral_add
        (f := fun u ↦ (coupledPoisson (p : ℝ) u : ℝ) - (coupledBernoulli (p : ℝ) u : ℝ))
        (g := fun u ↦ (2 : ℝ) * s.indicator (1 : ℝ → ℝ) u) (hL_int.sub hB_int) hind_int,
      integral_sub hL_int hB_int, integral_const_mul, integral_indicator_one hs_meas]
  rw [hsplit]
  have hEL : ∫ u, (coupledPoisson (p : ℝ) u : ℝ) ∂unitUniformMeasure = (p : ℝ) := by
    have hlawL : Measure.map (coupledPoisson (p : ℝ)) unitUniformMeasure =
        ProbabilityTheory.poissonMeasure pNN :=
      (hasLaw_coupledPoisson (p := pNN) hpNN).map_eq
    change ∫ u, ((fun k : ℕ ↦ (k : ℝ)) (coupledPoisson (p : ℝ) u)) ∂unitUniformMeasure = (p : ℝ)
    rw [← integral_map (measurable_coupledPoisson _).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable, hlawL, integral_poissonMeasure]
    have hsum : HasSum (fun n : ℕ ↦ (Real.exp (-(p : ℝ)) * (p : ℝ) ^ n / (n ! : ℝ)) • (n : ℝ))
        (p : ℝ) := by
      have h0 := (NormedSpace.expSeries_div_hasSum_exp (p : ℝ)).mul_left
        ((p : ℝ) * Real.exp (-(p : ℝ)))
      rw [← hasSum_nat_add_iff' 1]
      convert h0 using 1
      · ext n
        simp only [smul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
          pow_succ']
        field_simp
      · simp [← Real.exp_eq_exp_ℝ, mul_assoc, ← Real.exp_add]
    simpa [pNN] using hsum.tsum_eq
  have hEB : ∫ u, (coupledBernoulli (p : ℝ) u : ℝ) ∂unitUniformMeasure = (p : ℝ) := by
    have hlawB : Measure.map (coupledBernoulli (p : ℝ)) unitUniformMeasure =
        ProbabilityTheory.bernoulliMeasure 1 0 p :=
      (hasLaw_coupledBernoulli hp0 hp1).map_eq
    change ∫ u, ((fun k : ℕ ↦ (k : ℝ)) (coupledBernoulli (p : ℝ) u)) ∂unitUniformMeasure = (p : ℝ)
    rw [← integral_map (measurable_coupledBernoulli _).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable, hlawB, integral_bernoulliMeasure]
    simp
  have hsub_oo : s ∩ Set.Ioo (0 : ℝ) 1 = s := by
    refine Set.inter_eq_left.mpr fun u hu ↦ ?_
    refine ⟨?_, ?_⟩
    · linarith [hu.1]
    · have h0 : poissonWeight (p : ℝ) 0 = poissonPartialSum (p : ℝ) 0 := by simp
      exact hu.2.trans_lt (h0 ▸ poissonPartialSum_lt_one hp0 0)
  have hms : unitUniformMeasure.real s = Real.exp (-(p : ℝ)) - (1 - (p : ℝ)) := by
    rw [measureReal_def, unitUniformMeasure, Measure.restrict_apply hs_meas, hsub_oo,
      Real.volume_Ioc, poissonWeight_zero]
    have hnonneg : 0 ≤ Real.exp (-(p : ℝ)) - (1 - (p : ℝ)) :=
      sub_nonneg.mpr (one_sub_lt_exp_neg hp0).le
    rw [ENNReal.toReal_ofReal hnonneg]
  rw [hEL, hEB, hms]
  ring

/-- Elementary exponential bound: `2 (e^{-p} - (1 - p)) ≤ p ^ 2` for `p ≥ 0`. -/
theorem two_mul_exp_neg_sub_one_sub_le_sq {p : ℝ} (hp : 0 ≤ p) :
    2 * (Real.exp (-p) - (1 - p)) ≤ p ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) p, HasDerivAt f (-1 + t + Real.exp (-t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) - x) (-1 : ℝ) t := (hasDerivAt_id t).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / (2 : ℝ)) ((2 : ℝ) * t ^ (2 - 1) / (2 : ℝ)) t :=
      (hasDerivAt_pow 2 t).div_const (2 : ℝ)
    have h3 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-t) * (-1 : ℝ)) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
    convert (h1.add h2).sub h3 using 1
    ring
  have hmono : MonotoneOn f (Set.Icc (0 : ℝ) p) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 p) ?_ ?_ ?_
    · exact Continuous.continuousOn (by fun_prop)
    · intro x hx
      exact (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hderiv x (interior_subset hx)).deriv]
      have hexp := Real.add_one_le_exp (-x)
      linarith
  have hf0 : f 0 ≤ f p := hmono ⟨le_rfl, hp⟩ ⟨hp, le_rfl⟩ hp
  dsimp only [f] at hf0
  norm_num at hf0
  linarith

/-- Equation (1) of `arXiv:2605.01894`: `𝔼 |L - B| ≤ p ^ 2` for `p ∈ (0, 1)`. -/
theorem integral_abs_coupledPoisson_sub_coupledBernoulli_le_sq {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∫ u, |(coupledPoisson (p : ℝ) u : ℝ) - (coupledBernoulli (p : ℝ) u : ℝ)| ∂unitUniformMeasure ≤
      (p : ℝ) ^ 2 := by
  rw [integral_abs_coupledPoisson_sub_coupledBernoulli hp0 hp1]
  exact two_mul_exp_neg_sub_one_sub_le_sq hp0.le

end Papers.arxiv_2605_01894
