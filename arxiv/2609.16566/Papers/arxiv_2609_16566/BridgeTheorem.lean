module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sichen Wang, Zhipeng Lu, "On Completion
   Times under Memoryless Catastrophe", arXiv:2609.16566, https://arxiv.org/abs/2609.16566.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16566.LaplaceExpansion
public import PaperLib.Probability.Distributions.ExponentialPerturbation
public import PaperLib.Probability.Renewal.GeometricConvolution
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf

/-!
# Failed-Attempt Moment Control, the Bridge Theorem, and Variable-Rate Convergence

This module formalizes §4.3 (`Lemmas 4.8–4.11`, `Theorems 4.12–4.13`) and §4.2 `Remark 4.7` of
`arXiv:2609.16566` under standard Lean axioms:
1. **Failed-attempt tail and uniform moment-ratio control (`Lemma 4.8`, `Lemma 4.9`)**:
   proves `P(A ≥ t) ≤ (1 - q)^(t - 1)` for `t ≥ 1`, `E[A^k] ≤ M_k(q)`, `E[A] ≥ 1`, and
   `E[A^k] / E[A]^k ≤ M_k(q)`.
2. **Perturbation bounds and Brown's quantitative Rényi theorem (`Lemmas 4.10–4.11`,
   `Theorem 4.12`)**: establishes scaling perturbation, independent additive perturbation, and
   compound-geometric Kolmogorov–Smirnov bounds against `expMeasure 1`.
3. **The Bridge Theorem (`Theorem 4.13`) and variable-`q` convergence (`Remark 4.7`)**: proves both
   the distribution-dependent Bridge Theorem (`C₁ = failedSecondMomentRatio π q`, uniform across
   variable-`q` regimes) and the fixed-`q` uniform Bridge Theorem (`C₁ = failedMomentBound q 2`),
   and deduces Kolmogorov and weak convergence to `expMeasure 1` in variable-`q` regimes.

## Main declarations

* `Papers.arxiv_2609_16566.failedAttemptLaw_real_Ici_le`, `failedMomentBound`,
  `failedSecondMomentRatio`, `failedMomentRatio_le_failedMomentBound` — Lemmas 4.8 and 4.9.
* `kolmogorovSmirnovDist_normalizedCompletionLaw_le_failedSecondMomentRatio`,
  `kolmogorovSmirnovDist_normalizedCompletionLaw_le_failedMomentBound` — Theorem 4.13.
* `Papers.arxiv_2609_16566.tendsto_kolmogorovSmirnovDist_normalizedCompletionLaw_zero_of_bdd`,
  `tendsto_normalizedCompletionLaw_expMeasure_of_bdd`,
  `tendstoInDistribution_normalizedCompletionTime_expMeasure_of_bdd` — Remark 4.7.

## Source correspondence

* `arXiv:2609.16566`, §4.2 Remark 4.7, §4.3 Lemmas 4.8–4.11,
  Theorems 4.12–4.13.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16566

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Lemma 4.8 & Lemma 4.9: Failed-Attempt Tail and Uniform Moment-Ratio Control -/

/-- **Lemma 4.8 (Failed-Attempt Tail Bound)**. Under memoryless catastrophe
with rate `q ∈ (0, 1)`, for every positive-integer base probability law `π` (`π {0} = 0`) and every
`t ≥ 1`, `(failedAttemptLaw π q).real (Set.Ici t) ≤ (1 - q) ^ (t - 1)`. -/
theorem failedAttemptLaw_real_Ici_le {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {t : ℕ} (ht : 1 ≤ t) :
    (failedAttemptLaw π q).real (Set.Ici t) ≤ (1 - q) ^ (t - 1) := by
  let _ : IsProbabilityMeasure (failedAttemptLaw π q) :=
    isProbabilityMeasure_failedAttemptLaw hπ0 hq
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  simp only [Nat.add_sub_cancel]
  have hq_pos : 0 < q := hq.1
  have hs_pos : 0 < 1 - q := sub_pos.mpr hq.2
  have hp1 : 0 < 1 - memSuccessProb π q := sub_pos.mpr (memSuccessProb_lt_one hπ0 hq)
  have hcov_m : Set.Ici (m + 1) = ⋃ k : ℕ, ({m + k + 1} : Set ℕ) := by
    ext j; simp only [Set.mem_Ici, Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨fun hj ↦ ⟨j - (m + 1), by omega⟩, fun ⟨k, hk⟩ ↦ by omega⟩
  have hcov_1 : Set.Ici 1 = ⋃ k : ℕ, ({k + 1} : Set ℕ) := by
    ext j; simp only [Set.mem_Ici, Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨fun hj ↦ ⟨j - 1, by omega⟩, fun ⟨k, hk⟩ ↦ by omega⟩
  have hdisj_m : Pairwise fun i j : ℕ ↦ Disjoint ({m + i + 1} : Set ℕ) {m + j + 1} :=
    fun i j hij ↦ Set.disjoint_singleton.mpr (by omega)
  have hdisj_1 : Pairwise fun i j : ℕ ↦ Disjoint ({i + 1} : Set ℕ) {j + 1} :=
    fun i j hij ↦ Set.disjoint_singleton.mpr (by omega)
  have hterm : ∀ k : ℕ, failedAttemptLaw π q {m + k + 1} ≤
      ENNReal.ofReal ((1 - q) ^ m) * failedAttemptLaw π q {k + 1} := fun k ↦ by
    rw [failedAttemptLaw_singleton_succ, failedAttemptLaw_singleton_succ,
      ← ENNReal.ofReal_mul (pow_nonneg hs_pos.le m)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmono : π.real (Set.Ici (m + k + 1)) ≤ π.real (Set.Ici (k + 1)) :=
      measureReal_mono (Set.Ici_subset_Ici.mpr (by omega))
    calc
      q * (1 - q) ^ (m + k) * π.real (Set.Ici (m + k + 1)) / (1 - memSuccessProb π q)
          ≤ q * (1 - q) ^ (m + k) * π.real (Set.Ici (k + 1)) / (1 - memSuccessProb π q) := by
            gcongr
      _ = (1 - q) ^ m *
            (q * (1 - q) ^ k * π.real (Set.Ici (k + 1)) / (1 - memSuccessProb π q)) := by
            rw [pow_add]; ring
  have hmeas_le : failedAttemptLaw π q (Set.Ici (m + 1)) ≤ ENNReal.ofReal ((1 - q) ^ m) := by
    rw [hcov_m, measure_iUnion hdisj_m (fun _ ↦ measurableSet_singleton _)]
    calc
      (∑' k : ℕ, failedAttemptLaw π q {m + k + 1})
          ≤ ∑' k : ℕ, ENNReal.ofReal ((1 - q) ^ m) * failedAttemptLaw π q {k + 1} :=
            tsum_le_tsum hterm
      _ = ENNReal.ofReal ((1 - q) ^ m) * ∑' k : ℕ, failedAttemptLaw π q {k + 1} :=
            ENNReal.tsum_mul_left
      _ = ENNReal.ofReal ((1 - q) ^ m) * failedAttemptLaw π q (Set.Ici 1) := by
            rw [hcov_1, measure_iUnion hdisj_1 (fun _ ↦ measurableSet_singleton _)]
      _ ≤ ENNReal.ofReal ((1 - q) ^ m) * 1 := by gcongr; exact prob_le_one
      _ = ENNReal.ofReal ((1 - q) ^ m) := mul_one _
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (pow_nonneg hs_pos.le m) hmeas_le

/-- Uniform upper bound `M_k(q) = ∑_{t ≥ 0} k * (t + 1)^(k - 1) * (1 - q)^t` on the `k`-th moment
of a failed attempt (`Lemma 4.9`). -/
def failedMomentBound (q : ℝ) (k : ℕ) : ℝ :=
  ∑' t : ℕ, (k : ℝ) * ((t + 1 : ℕ) : ℝ) ^ (k - 1) * (1 - q) ^ t

/-- Unapplied defining equation for `failedMomentBound`. -/
theorem failedMomentBound_def :
    failedMomentBound = fun (q : ℝ) (k : ℕ) ↦
      ∑' t : ℕ, (k : ℝ) * ((t + 1 : ℕ) : ℝ) ^ (k - 1) * (1 - q) ^ t := by
  rfl

@[simp]
theorem failedMomentBound_apply (q : ℝ) (k : ℕ) :
    failedMomentBound q k =
      ∑' t : ℕ, (k : ℝ) * ((t + 1 : ℕ) : ℝ) ^ (k - 1) * (1 - q) ^ t := by
  rfl

/-- Summability of the series defining `failedMomentBound q k` for `q ∈ (0, 1)`. -/
theorem summable_failedMomentBound {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    Summable fun t : ℕ ↦ (k : ℝ) * ((t + 1 : ℕ) : ℝ) ^ (k - 1) * (1 - q) ^ t := by
  have hs_pos : 0 < 1 - q := sub_pos.mpr hq.2
  have hs_ne : 1 - q ≠ 0 := hs_pos.ne'
  have hnorm : ‖1 - q‖ < 1 := by rw [Real.norm_of_nonneg hs_pos.le]; linarith [hq.1]
  have h0 : Summable fun n : ℕ ↦ (n : ℝ) ^ (k - 1) * (1 - q) ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one (k - 1) hnorm
  have h1 : Summable fun t : ℕ ↦ ((t + 1 : ℕ) : ℝ) ^ (k - 1) * (1 - q) ^ (t + 1) :=
    (summable_nat_add_iff 1).mpr h0
  refine (h1.mul_left ((k : ℝ) / (1 - q))).congr fun t ↦ ?_
  rw [pow_succ]
  field_simp

/-- Strict positivity `0 < failedMomentBound q k` for `q ∈ (0, 1)` and `1 ≤ k`. -/
theorem failedMomentBound_pos {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 1 ≤ k) :
    0 < failedMomentBound q k := by
  have hs_pos : 0 < 1 - q := sub_pos.mpr hq.2
  rw [failedMomentBound_apply]
  refine (summable_failedMomentBound hq k).tsum_pos
    (fun t ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg (Nat.cast_nonneg _) _))
      (pow_nonneg hs_pos.le t)) 0 ?_
  simp only [zero_add, Nat.cast_one, one_pow, mul_one, pow_zero]
  exact Nat.cast_pos.mpr hk

private lemma natCast_pow_le_sum_range_pow {k : ℕ} (hk : 1 ≤ k) (a : ℕ) :
    (a : ℝ) ^ k ≤ ∑ j ∈ Finset.range a, (k : ℝ) * ((j + 1 : ℕ) : ℝ) ^ (k - 1) := by
  have hstep : ∀ (m : ℕ) (j : ℕ),
      ((j + 1 : ℕ) : ℝ) ^ (m + 1) - (j : ℝ) ^ (m + 1) ≤
        ((m + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) ^ m := by
    intro m
    induction m with
    | zero =>
      intro j
      push_cast
      linarith
    | succ m ih =>
      intro j
      set x : ℝ := ((j + 1 : ℕ) : ℝ)
      set y : ℝ := (j : ℝ)
      have hx_nn : 0 ≤ x := Nat.cast_nonneg _
      have hy_nn : 0 ≤ y := Nat.cast_nonneg _
      have hyx : y ≤ x := by dsimp [x, y]; push_cast; linarith
      have hxy1 : x - y = 1 := by dsimp [x, y]; push_cast; ring
      have hid : x ^ (m + 2) - y ^ (m + 2) = x * (x ^ (m + 1) - y ^ (m + 1)) + y ^ (m + 1) := by
        calc
          x ^ (m + 2) - y ^ (m + 2)
              = x * (x ^ (m + 1) - y ^ (m + 1)) + y ^ (m + 1) * (x - y) := by ring
          _ = x * (x ^ (m + 1) - y ^ (m + 1)) + y ^ (m + 1) := by rw [hxy1, mul_one]
      have h1 : x * (x ^ (m + 1) - y ^ (m + 1)) ≤ ((m + 1 : ℕ) : ℝ) * x ^ (m + 1) := by
        calc
          x * (x ^ (m + 1) - y ^ (m + 1))
              ≤ x * (((m + 1 : ℕ) : ℝ) * x ^ m) := mul_le_mul_of_nonneg_left (ih j) hx_nn
          _ = ((m + 1 : ℕ) : ℝ) * x ^ (m + 1) := by rw [pow_succ]; ring
      have h2 : y ^ (m + 1) ≤ x ^ (m + 1) := pow_le_pow_left₀ hy_nn hyx (m + 1)
      rw [hid]
      calc
        x * (x ^ (m + 1) - y ^ (m + 1)) + y ^ (m + 1)
            ≤ ((m + 1 : ℕ) : ℝ) * x ^ (m + 1) + x ^ (m + 1) := add_le_add h1 h2
        _ = ((m + 1 + 1 : ℕ) : ℝ) * x ^ (m + 1) := by push_cast; ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  have htel : (a : ℝ) ^ (m + 1) =
      ∑ j ∈ Finset.range a, (((j + 1 : ℕ) : ℝ) ^ (m + 1) - (j : ℝ) ^ (m + 1)) := by
    induction a with
    | zero => simp
    | succ n ihn =>
      rw [Finset.sum_range_succ, ← ihn]
      ring
  rw [htel]
  exact Finset.sum_le_sum fun j _ ↦ hstep m j

private lemma lintegral_pow_failedAttemptLaw_le {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 1 ≤ k) :
    (∫⁻ a : ℕ, ENNReal.ofReal ((a : ℝ) ^ k) ∂(failedAttemptLaw π q)) ≤
      ENNReal.ofReal (failedMomentBound q k) := by
  let _ : IsProbabilityMeasure (failedAttemptLaw π q) :=
    isProbabilityMeasure_failedAttemptLaw hπ0 hq
  have hs_pos : 0 < 1 - q := sub_pos.mpr hq.2
  let c : ℕ → ℝ := fun j ↦ (k : ℝ) * ((j + 1 : ℕ) : ℝ) ^ (k - 1)
  have hc_nn : ∀ j, 0 ≤ c j := fun j ↦ by dsimp [c]; positivity
  let g : ℕ → ℕ → ℝ≥0∞ := fun j a ↦
    (Set.Ici (j + 1)).indicator (fun _ ↦ ENNReal.ofReal (c j)) a
  have hpt : ∀ a : ℕ, ENNReal.ofReal ((a : ℝ) ^ k) ≤ ∑' j : ℕ, g j a := fun a ↦ by
    have hfin : (∑' j : ℕ, g j a) = ∑ j ∈ Finset.range a, ENNReal.ofReal (c j) := by
      rw [tsum_eq_sum (s := Finset.range a)]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hja : j + 1 ≤ a := Finset.mem_range.mp hj
        simp [g, Set.mem_Ici.mpr hja]
      · intro j hj
        have hja : ¬ j + 1 ≤ a := by simpa [Finset.mem_range] using hj
        simp [g, Set.mem_Ici, hja]
    rw [hfin, ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hc_nn j)]
    exact ENNReal.ofReal_le_ofReal (natCast_pow_le_sum_range_pow hk a)
  calc
    (∫⁻ a : ℕ, ENNReal.ofReal ((a : ℝ) ^ k) ∂(failedAttemptLaw π q))
        ≤ ∫⁻ a : ℕ, (∑' j : ℕ, g j a) ∂(failedAttemptLaw π q) := lintegral_mono hpt
    _ = ∑' j : ℕ, ∫⁻ a : ℕ, g j a ∂(failedAttemptLaw π q) := lintegral_tsum fun _ ↦ .of_discrete
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (c j * (1 - q) ^ j) := by
          refine tsum_le_tsum fun j ↦ ?_
          dsimp [g]
          rw [lintegral_indicator_const measurableSet_Ici, ENNReal.ofReal_mul (hc_nn j)]
          gcongr
          rw [← ENNReal.ofReal_toReal (measure_ne_top (failedAttemptLaw π q) _), ← measureReal_def]
          exact ENNReal.ofReal_le_ofReal (failedAttemptLaw_real_Ici_le hπ0 hq (Nat.le_add_left 1 j))
    _ = ENNReal.ofReal (failedMomentBound q k) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg
            (fun j ↦ mul_nonneg (hc_nn j) (pow_nonneg hs_pos.le j))
            (summable_failedMomentBound hq k), failedMomentBound_apply]

/-- Integrability of `a ↦ (a : ℝ) ^ k` under `failedAttemptLaw π q` (`Lemma 4.9`). -/
theorem integrable_pow_natCast_failedAttemptLaw {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    Integrable (fun a : ℕ ↦ (a : ℝ) ^ k) (failedAttemptLaw π q) := by
  let _ : IsProbabilityMeasure (failedAttemptLaw π q) :=
    isProbabilityMeasure_failedAttemptLaw hπ0 hq
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    rw [← lintegral_ofReal_ne_top_iff_integrable
      (measurable_from_top.pow_const k).aestronglyMeasurable
      (Filter.Eventually.of_forall fun a ↦ pow_nonneg (Nat.cast_nonneg a) k)]
    exact ne_of_lt ((lintegral_pow_failedAttemptLaw_le hπ0 hq hk1).trans_lt ENNReal.ofReal_lt_top)

/-- **Lemma 4.9 (Uniform Moment Upper Bound)**. For `q ∈ (0, 1)`, any
positive-integer probability law `π` (`π {0} = 0`), and `k ≥ 1`,
`∫ a : ℕ, (a : ℝ) ^ k ∂(failedAttemptLaw π q) ≤ failedMomentBound q k`. -/
theorem integral_pow_failedAttemptLaw_le {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 1 ≤ k) :
    ∫ a : ℕ, (a : ℝ) ^ k ∂(failedAttemptLaw π q) ≤ failedMomentBound q k := by
  have hint := integrable_pow_natCast_failedAttemptLaw hπ0 hq k
  have hlin := lintegral_pow_failedAttemptLaw_le hπ0 hq hk
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun a ↦ pow_nonneg (Nat.cast_nonneg a) k)] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff (failedMomentBound_pos hq hk).le).mp hlin

/-- Lower bound `1 ≤ E[A]` on the expected failed-attempt duration (`Lemma 4.9`). -/
theorem one_le_integral_failedAttemptLaw {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    1 ≤ ∫ a : ℕ, (a : ℝ) ∂(failedAttemptLaw π q) := by
  let _ : IsProbabilityMeasure (failedAttemptLaw π q) :=
    isProbabilityMeasure_failedAttemptLaw hπ0 hq
  have hint : Integrable (fun a : ℕ ↦ (a : ℝ)) (failedAttemptLaw π q) := by
    simpa using integrable_pow_natCast_failedAttemptLaw hπ0 hq 1
  have hae : ∀ᵐ a : ℕ ∂(failedAttemptLaw π q), (1 : ℝ) ≤ (a : ℝ) := by
    rw [ae_iff]
    have hset : {a : ℕ | ¬ (1 : ℝ) ≤ (a : ℝ)} = {0} := by
      ext a; cases a <;> simp
    rw [hset, failedAttemptLaw_singleton_zero]
  calc
    (1 : ℝ) = ∫ _ : ℕ, (1 : ℝ) ∂(failedAttemptLaw π q) := by simp
    _ ≤ ∫ a : ℕ, (a : ℝ) ∂(failedAttemptLaw π q) := integral_mono_ae (integrable_const 1) hint hae

/-- **Lemma 4.9 (Uniform Moment-Ratio Bound)**. For `q ∈ (0, 1)`, any
positive-integer probability law `π` (`π {0} = 0`), and `k ≥ 1`,
`(E[A^k]) / (E[A])^k ≤ failedMomentBound q k`. -/
theorem failedMomentRatio_le_failedMomentBound {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 1 ≤ k) :
    (∫ a : ℕ, (a : ℝ) ^ k ∂(failedAttemptLaw π q)) /
        (∫ a : ℕ, (a : ℝ) ∂(failedAttemptLaw π q)) ^ k ≤
      failedMomentBound q k := by
  have hm_nn : 0 ≤ ∫ a : ℕ, (a : ℝ) ^ k ∂(failedAttemptLaw π q) :=
    integral_nonneg fun a ↦ pow_nonneg (Nat.cast_nonneg a) k
  have h1 : 1 ≤ (∫ a : ℕ, (a : ℝ) ∂(failedAttemptLaw π q)) ^ k :=
    one_le_pow₀ (one_le_integral_failedAttemptLaw hπ0 hq)
  exact (div_le_self hm_nn h1).trans (integral_pow_failedAttemptLaw_le hπ0 hq hk)

/-- Second-moment ratio `ρ₂(A) = E[A^2] / E[A]^2` of `failedAttemptLaw π q`.
-/
def failedSecondMomentRatio (π : Measure ℕ) (q : ℝ) : ℝ :=
  (∫ a : ℕ, (a : ℝ) ^ 2 ∂(failedAttemptLaw π q)) /
    (∫ a : ℕ, (a : ℝ) ∂(failedAttemptLaw π q)) ^ 2

/-- Unapplied defining equation for `failedSecondMomentRatio`. -/
theorem failedSecondMomentRatio_def :
    failedSecondMomentRatio = fun (π : Measure ℕ) (q : ℝ) ↦
      (∫ a : ℕ, (a : ℝ) ^ 2 ∂(failedAttemptLaw π q)) /
        (∫ a : ℕ, (a : ℝ) ∂(failedAttemptLaw π q)) ^ 2 := by
  rfl

@[simp]
theorem failedSecondMomentRatio_apply (π : Measure ℕ) (q : ℝ) :
    failedSecondMomentRatio π q =
      (∫ a : ℕ, (a : ℝ) ^ 2 ∂(failedAttemptLaw π q)) /
        (∫ a : ℕ, (a : ℝ) ∂(failedAttemptLaw π q)) ^ 2 := by
  rfl

/-- `failedSecondMomentRatio π q` is nonnegative. -/
theorem failedSecondMomentRatio_nonneg (π : Measure ℕ) (q : ℝ) :
    0 ≤ failedSecondMomentRatio π q := by
  rw [failedSecondMomentRatio_apply]
  exact div_nonneg (integral_nonneg fun a ↦ sq_nonneg (a : ℝ)) (sq_nonneg _)

/-- Uniform bound `failedSecondMomentRatio π q ≤ failedMomentBound q 2` for fixed `q ∈ (0, 1)`. -/
theorem failedSecondMomentRatio_le_failedMomentBound {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    failedSecondMomentRatio π q ≤ failedMomentBound q 2 :=
  failedMomentRatio_le_failedMomentBound hπ0 hq (by norm_num)

/-! ### Lemmas 4.10–4.11, Theorems 4.12–4.13 & Remark 4.7: The Bridge Theorem -/

/-- **Lemma 4.10 (Scaling Perturbation)**. For any a.e.-nonnegative random
variable `X` and `r ∈ (0, 1)`, `d_K(r X, Exp(1)) ≤ d_K(X, Exp(1)) + (1 - r)`. -/
theorem kolmogorovSmirnovDist_scaling_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (hX_nn : 0 ≤ᵐ[P] X)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    kolmogorovSmirnovDist (P.map (fun ω ↦ r * X ω)) (expMeasure 1) ≤
      kolmogorovSmirnovDist (P.map X) (expMeasure 1) + (1 - r) :=
  ProbabilityTheory.kolmogorovSmirnovDist_map_const_mul_expMeasure_le hX hX_nn hr0 hr1

/-- **Lemma 4.11 (Additive Perturbation)**. For independent a.e.-nonnegative
random variables `X, Y` with `Y` integrable, `d_K(X + Y, Exp(1)) ≤ d_K(X, Exp(1)) + E[Y]`. -/
theorem kolmogorovSmirnovDist_add_indep_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hX_nn : 0 ≤ᵐ[P] X) (hY_nn : 0 ≤ᵐ[P] Y) (hind : IndepFun X Y P) (hY_int : Integrable Y P) :
    kolmogorovSmirnovDist (P.map (fun ω ↦ X ω + Y ω)) (expMeasure 1) ≤
      kolmogorovSmirnovDist (P.map X) (expMeasure 1) + ∫ ω, Y ω ∂P :=
  ProbabilityTheory.kolmogorovSmirnovDist_map_add_expMeasure_le hX hY hX_nn hY_nn hind hY_int

/-- **Theorem 4.12 (Brown 1990 Theorem 2.1(ii))**.
Quantitative Rényi bound for normalized compound geometric sums against `expMeasure 1`. -/
theorem kolmogorovSmirnovDist_geometricSum_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX0_nn : 0 ≤ᵐ[P] X 0) (hzero : P {ω | X 0 ω = 0} < 1)
    (hX2 : Integrable (fun ω ↦ (X 0 ω) ^ 2) P) {N : Ω → ℕ} {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hN : HasLaw N (geometricMeasure p) P)
    (hNX : IndepFun N (fun ω i ↦ X i ω) P) :
    kolmogorovSmirnovDist
        (P.map (fun ω ↦ (∑ i ∈ Finset.range (N ω), X i ω) /
          ((1 - (p : ℝ)) / (p : ℝ) * ∫ ω', X 0 ω' ∂P)))
        (expMeasure 1) ≤
      (p : ℝ) * max ((∫ ω, (X 0 ω) ^ 2 ∂P) / (∫ ω, X 0 ω ∂P) ^ 2)
        (((∫ ω, (X 0 ω) ^ 2 ∂P) / (∫ ω, X 0 ω ∂P) ^ 2) / (2 * (1 - (p : ℝ)))) :=
  ProbabilityTheory.kolmogorovSmirnovDist_sum_range_geometricMeasure_le hX hindep hid hX0_nn
    hzero hX2 hp0 hp1 hN hNX

private lemma one_le_integral_succAttemptLaw {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    1 ≤ ∫ n : ℕ, (n : ℝ) ∂(succAttemptLaw π q) := by
  have hs_pos : 0 < 1 - q := sub_pos.mpr hq.2
  have hp_pos : 0 < memSuccessProb π q := memSuccessProb_pos hπ0 hq
  have hint_s : Integrable (fun n : ℕ ↦ (1 - q) ^ n) π :=
    integrable_pow_of_abs_le_one aemeasurable_id
      (abs_le.mpr ⟨by linarith [hq.2], by linarith [hq.1]⟩)
  have hint_ns : Integrable (fun n : ℕ ↦ (n : ℝ) * (1 - q) ^ n) π := by
    let M := (1 : ℝ) / (Real.exp 1 * |Real.log (1 - q)|)
    refine (integrable_const M).mono'
      (measurable_from_top.mul (measurable_const.pow measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun n ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hs_pos.le n))]
    have hlog_neg : Real.log (1 - q) < 0 := Real.log_neg hs_pos (by linarith [hq.1])
    have ha_pos : 0 < |Real.log (1 - q)| := abs_pos.mpr hlog_neg.ne
    have ha_eq : |Real.log (1 - q)| = -Real.log (1 - q) := abs_of_neg hlog_neg
    let u := |Real.log (1 - q)| * (n : ℝ)
    have hu : u ≤ Real.exp (u - 1) := by linarith [Real.add_one_le_exp (u - 1)]
    have hexp_u : Real.exp (u - 1) = (Real.exp 1)⁻¹ * ((1 - q) ^ n)⁻¹ := by
      have hu_exp : Real.exp u = ((1 - q) ^ n)⁻¹ := by
        rw [← Real.rpow_natCast (1 - q) n, Real.rpow_def_of_pos hs_pos, ← Real.exp_neg]
        congr 1; dsimp [u]; rw [ha_eq]; ring
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, hu_exp, mul_comm]
    rw [hexp_u] at hu
    have hmul : u * (1 - q) ^ n ≤ (Real.exp 1)⁻¹ := by
      calc
        u * (1 - q) ^ n ≤ ((Real.exp 1)⁻¹ * ((1 - q) ^ n)⁻¹) * (1 - q) ^ n :=
              mul_le_mul_of_nonneg_right hu (pow_nonneg hs_pos.le n)
        _ = (Real.exp 1)⁻¹ := by
              rw [mul_assoc, inv_mul_cancel₀ (pow_pos hs_pos n).ne', mul_one]
    have ha_ne : |Real.log (1 - q)| ≠ 0 := ha_pos.ne'
    have hexp_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    dsimp [M, u] at hmul ⊢
    calc
      (n : ℝ) * (1 - q) ^ n
          = |Real.log (1 - q)|⁻¹ * (|Real.log (1 - q)| * (n : ℝ) * (1 - q) ^ n) := by field_simp
      _ ≤ |Real.log (1 - q)|⁻¹ * (Real.exp 1)⁻¹ :=
            mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr ha_pos.le)
      _ = 1 / (Real.exp 1 * |Real.log (1 - q)|) := by field_simp
  have hae : ∀ᵐ n : ℕ ∂π, (1 - q) ^ n ≤ (n : ℝ) * (1 - q) ^ n := by
    rw [ae_iff]
    refine measure_mono_null (s := _) (t := {0}) (fun n hn ↦ ?_) hπ0
    rcases eq_or_ne n 0 with rfl | hn0
    · exact Set.mem_singleton 0
    · exfalso; apply hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
      exact le_mul_of_one_le_left (pow_nonneg hs_pos.le n) hn1
  have hp_le : memSuccessProb π q ≤ (1 - q) * memJet π q 1 := by
    have hjet := pow_mul_memJet_eq_integral π hq 1
    simp only [pow_one, Nat.descFactorial_one] at hjet
    rw [hjet, memSuccessProb_apply, pgf_def]
    exact integral_mono_ae hint_s hint_ns hae
  rw [integral_succAttemptLaw hπ0 hq, one_le_div hp_pos]
  exact hp_le

/-- **Theorem 4.13 (Bridge Theorem, Distribution-Dependent Form)**. For any positive-integer
probability law `π` (`π {0} = 0`) and `q ∈ (0, 1)`
with `memSuccessProb π q ≤ 1 / 2`,
`d_K(W, Exp(1)) ≤ failedSecondMomentRatio π q * p + 2 * (E[B] / μ)`.
Because `failedSecondMomentRatio π q` depends only on the distribution of `A`, this bound holds
uniformly across variable-`q` regimes (`Remark 4.7`, §6 CCP). -/
theorem kolmogorovSmirnovDist_normalizedCompletionLaw_le_failedSecondMomentRatio
    {π : Measure ℕ} [IsProbabilityMeasure π] (hπ0 : π {0} = 0)
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hp_half : memSuccessProb π q ≤ 1 / 2) :
    kolmogorovSmirnovDist (normalizedCompletionLaw π q) (expMeasure 1) ≤
      failedSecondMomentRatio π q * memSuccessProb π q +
        2 * ((∫ b : ℕ, (b : ℝ) ∂(succAttemptLaw π q)) / memMean π q) := by
  let P := catastropheDecompMeasure π q
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_catastropheDecompMeasure hπ0 hq
  let _ : IsProbabilityMeasure (failedAttemptLaw π q) :=
    isProbabilityMeasure_failedAttemptLaw hπ0 hq
  let _ : IsProbabilityMeasure (succAttemptLaw π q) := isProbabilityMeasure_succAttemptLaw hπ0 hq
  let _ : IsProbabilityMeasure (memorylessCompletionLaw π q) :=
    isProbabilityMeasure_memorylessCompletionLaw hπ0 hq
  have hcan := isMemorylessDecompForLaw_canonical hπ0 hq
  set p := memSuccessProb π q
  set μ := memMean π q
  have hp_mem : p ∈ Set.Ioo (0 : ℝ) 1 := memSuccessProb_mem_Ioo hπ0 hq
  have hμ_pos : 0 < μ := memMean_pos hπ0 hq
  have hμ_ne : μ ≠ 0 := hμ_pos.ne'
  let p_ui : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one p
  have hp_coe : (p_ui : ℝ) = p := by
    dsimp [p_ui]; rw [Set.coe_projIcc, min_eq_right hp_mem.2.le, max_eq_right hp_mem.1.le]
  let X : ℕ → CatastropheDecompSpace → ℝ := fun i ω ↦ (ω.2.1 i : ℝ)
  let N_rv : CatastropheDecompSpace → ℕ := Prod.fst
  let B_rv : CatastropheDecompSpace → ℕ := fun ω ↦ ω.2.2
  let U_rv : CatastropheDecompSpace → ℝ := fun ω ↦ ∑ i ∈ Finset.range (N_rv ω), X i ω
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦
    measurable_from_top.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
  have hindep_X : iIndepFun X P :=
    hcan.iIndepFun_failed.comp (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ measurable_from_top)
  have hid_X : ∀ i, IdentDistrib (X i) (X 0) P P := fun i ↦ by
    refine ⟨(hX_meas i).aemeasurable, (hX_meas 0).aemeasurable, ?_⟩
    have hm : ∀ j, P.map (X j) = (failedAttemptLaw π q).map (Nat.cast : ℕ → ℝ) := fun j ↦ by
      have hA_meas : Measurable (fun ω : CatastropheDecompSpace ↦ ω.2.1 j) :=
        (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
      rw [show X j = (Nat.cast : ℕ → ℝ) ∘ (fun ω : CatastropheDecompSpace ↦ ω.2.1 j) from rfl,
        ← Measure.map_map measurable_from_top hA_meas, (hcan.hasLaw_failed j).map_eq]
    rw [hm i, hm 0]
  have hX0_nn : 0 ≤ᵐ[P] X 0 := Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _
  have hX0_zero : P {ω | X 0 ω = 0} < 1 := by
    have hA0_meas : Measurable (fun ω : CatastropheDecompSpace ↦ ω.2.1 0) :=
      (measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd)
    have hset : {ω : CatastropheDecompSpace | X 0 ω = 0} =
        (fun ω : CatastropheDecompSpace ↦ ω.2.1 0) ⁻¹' {0} := by ext ω; simp [X]
    rw [hset, ← Measure.map_apply hA0_meas (measurableSet_singleton 0),
      (hcan.hasLaw_failed 0).map_eq, failedAttemptLaw_singleton_zero]
    exact zero_lt_one
  have hA0_law := hcan.hasLaw_failed 0
  have hX0_int1 : Integrable (X 0) P := by
    have h1 : Integrable (fun a : ℕ ↦ (a : ℝ)) (P.map (fun ω ↦ ω.2.1 0)) := by
      rw [hA0_law.map_eq]; simpa using integrable_pow_natCast_failedAttemptLaw hπ0 hq 1
    exact (integrable_map_measure measurable_from_top.aestronglyMeasurable
      hA0_law.aemeasurable).mp h1
  have hX0_int2 : Integrable (fun ω ↦ (X 0 ω) ^ 2) P := by
    have h2 : Integrable (fun a : ℕ ↦ (a : ℝ) ^ 2) (P.map (fun ω ↦ ω.2.1 0)) := by
      rw [hA0_law.map_eq]; exact integrable_pow_natCast_failedAttemptLaw hπ0 hq 2
    exact (integrable_map_measure (measurable_from_top.pow_const 2).aestronglyMeasurable
      hA0_law.aemeasurable).mp h2
  have hX0_mean : ∫ ω, X 0 ω ∂P = ∫ a : ℕ, (a : ℝ) ∂(failedAttemptLaw π q) := by
    rw [← hA0_law.map_eq,
      integral_map hA0_law.aemeasurable measurable_from_top.aestronglyMeasurable]
  have hX0_m2 : ∫ ω, (X 0 ω) ^ 2 ∂P = ∫ a : ℕ, (a : ℝ) ^ 2 ∂(failedAttemptLaw π q) := by
    rw [← hA0_law.map_eq,
      integral_map hA0_law.aemeasurable (measurable_from_top.pow_const 2).aestronglyMeasurable]
  have hNX : IndepFun N_rv (fun ω i ↦ X i ω) P := by
    have hm_cast : Measurable (fun (f : ℕ → ℕ) (i : ℕ) ↦ (f i : ℝ)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_from_top.comp (measurable_pi_apply i)
    exact hcan.indepFun_count_attempts.comp measurable_id hm_cast
  have hp0_ui : 0 < (p_ui : ℝ) := by rw [hp_coe]; exact hp_mem.1
  have hp1_ui : (p_ui : ℝ) < 1 := by rw [hp_coe]; exact hp_mem.2
  have hphalf_ui : (p_ui : ℝ) ≤ 1 / 2 := by rw [hp_coe]; exact hp_half
  obtain ⟨hU_int, hU_mean, hμU_pos⟩ := ProbabilityTheory.integral_sum_range_geometricMeasure
    hX_meas hindep_X hid_X hX0_nn hX0_zero hX0_int1 hp0_ui hp1_ui hcan.hasLaw_count hNX
  set μU := (1 - (p_ui : ℝ)) / (p_ui : ℝ) * ∫ ω, X 0 ω ∂P
  have hμU_ne : μU ≠ 0 := hμU_pos.ne'
  let V_rv : CatastropheDecompSpace → ℝ := fun ω ↦ U_rv ω / μU
  have hstep1_raw :=
    ProbabilityTheory.kolmogorovSmirnovDist_sum_range_geometricMeasure_le_of_le_half
      hX_meas hindep_X hid_X hX0_nn hX0_zero hX0_int2 hp0_ui hphalf_ui hcan.hasLaw_count hNX
  have hstep1 : kolmogorovSmirnovDist (P.map V_rv) (expMeasure 1) ≤
      failedSecondMomentRatio π q * p := by
    have hV_eq : (fun ω ↦ (∑ i ∈ Finset.range (N_rv ω), X i ω) /
        ((1 - (p_ui : ℝ)) / (p_ui : ℝ) * ∫ ω', X 0 ω' ∂P)) = V_rv := rfl
    have hrhs_eq : ((∫ ω, (X 0 ω) ^ 2 ∂P) / (∫ ω, X 0 ω ∂P) ^ 2) * (p_ui : ℝ) =
        failedSecondMomentRatio π q * p := by
      rw [hX0_m2, hX0_mean, ← failedSecondMomentRatio_apply, hp_coe]
    rwa [hV_eq, hrhs_eq] at hstep1_raw
  set b := ∫ n : ℕ, (n : ℝ) ∂(succAttemptLaw π q)
  have hb_ge_one : 1 ≤ b := one_le_integral_succAttemptLaw hπ0 hq
  have hb_int_law : Integrable (fun n : ℕ ↦ (n : ℝ)) (succAttemptLaw π q) := by
    by_contra hnot
    have h0 : b = 0 := integral_undef hnot
    linarith
  have hB_meas : Measurable B_rv := measurable_snd.comp measurable_snd
  have hB_int : Integrable (fun ω ↦ (B_rv ω : ℝ)) P := by
    have h1 : Integrable (fun n : ℕ ↦ (n : ℝ)) (P.map B_rv) := by
      rw [hcan.hasLaw_succ.map_eq]; exact hb_int_law
    exact (integrable_map_measure measurable_from_top.aestronglyMeasurable hB_meas.aemeasurable).mp
      h1
  have hB_mean : ∫ ω, (B_rv ω : ℝ) ∂P = b := by
    dsimp [b]
    rw [← hcan.hasLaw_succ.map_eq,
      integral_map hB_meas.aemeasurable measurable_from_top.aestronglyMeasurable]
  have hT_eq_add : ∀ ω : CatastropheDecompSpace,
      (decompCompletionTime ω : ℝ) = U_rv ω + (B_rv ω : ℝ) := fun ω ↦ by
    simp [decompCompletionTime_apply, U_rv, N_rv, X, B_rv]
  have hμ_eq_sum : μ = μU + b := by
    have hT_mean : ∫ ω, (decompCompletionTime ω : ℝ) ∂P = μ := by
      dsimp [μ]
      rw [← integral_memorylessCompletionLaw_eq_memMean hπ0 hq,
        congrFun₂ memorylessCompletionLaw_def π q,
        integral_map measurable_decompCompletionTime.aemeasurable
          measurable_from_top.aestronglyMeasurable]
    rw [← hT_mean, ← hU_mean, ← hB_mean, ← integral_add hU_int hB_int]
    exact integral_congr_ae (Filter.Eventually.of_forall hT_eq_add)
  set r := μU / μ
  have hr0 : 0 < r := div_pos hμU_pos hμ_pos
  have hr1 : r < 1 := (div_lt_one hμ_pos).mpr (by linarith)
  have h1r : 1 - r = b / μ := by dsimp [r]; field_simp; linarith [hμ_eq_sum]
  have hU_meas : Measurable U_rv :=
    measurable_from_prod_countable_right fun n ↦
      Finset.measurable_sum (Finset.range n) fun i _ ↦
        measurable_from_top.comp ((measurable_pi_apply i).comp measurable_fst)
  let X_step : CatastropheDecompSpace → ℝ := fun ω ↦ U_rv ω / μ
  let Y_step : CatastropheDecompSpace → ℝ := fun ω ↦ (B_rv ω : ℝ) / μ
  have hstep2 := kolmogorovSmirnovDist_scaling_le (P := P) (X := V_rv)
    (hU_meas.div_const μU).aemeasurable
    (Filter.Eventually.of_forall fun ω ↦
      div_nonneg (Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _) hμU_pos.le) hr0 hr1
  have hrV_eq : (fun ω ↦ r * V_rv ω) = X_step := by
    ext ω; dsimp [r, V_rv, X_step]; field_simp
  rw [hrV_eq, h1r] at hstep2
  have hind_XY : IndepFun X_step Y_step P := by
    have hdiv_meas : Measurable (fun n : ℕ ↦ (n : ℝ) / μ) :=
      (measurable_from_top (f := (Nat.cast : ℕ → ℝ))).div_const μ
    have h0 := hcan.indepFun_failedSum_succ.comp hdiv_meas hdiv_meas
    refine h0.congr (Filter.Eventually.of_forall fun ω ↦ ?_) Filter.EventuallyEq.rfl
    simp [X_step, U_rv, N_rv, X]
  have hstep3 := kolmogorovSmirnovDist_add_indep_le (P := P) (X := X_step) (Y := Y_step)
    (hU_meas.div_const μ).aemeasurable ((measurable_from_top.comp hB_meas).div_const μ).aemeasurable
    (Filter.Eventually.of_forall fun ω ↦
      div_nonneg (Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _) hμ_pos.le)
    (Filter.Eventually.of_forall fun ω ↦ div_nonneg (Nat.cast_nonneg _) hμ_pos.le)
    hind_XY (hB_int.div_const μ)
  have hmap_W : P.map (fun ω ↦ X_step ω + Y_step ω) = normalizedCompletionLaw π q := by
    have hfun : (fun ω ↦ X_step ω + Y_step ω) =
        (fun n : ℕ ↦ (n : ℝ) / μ) ∘ decompCompletionTime := by
      ext ω; simp [X_step, Y_step, ← add_div, ← hT_eq_add ω]
    rw [hfun, ← Measure.map_map (measurable_from_top.div_const μ) measurable_decompCompletionTime,
      ← congrFun₂ memorylessCompletionLaw_def π q, ← normalizedCompletionLaw_apply]
  have hY_mean : ∫ ω, Y_step ω ∂P = b / μ := by
    dsimp [Y_step]; rw [integral_div, hB_mean]
  rw [hmap_W, hY_mean] at hstep3
  linarith [hstep1, hstep2, hstep3]

/-- **Theorem 4.13 (Bridge Theorem, Fixed-`q` Uniform Form)**: for fixed
`q ∈ (0, 1)`, `d_K(W, Exp(1)) ≤ failedMomentBound q 2 * p + 2 * (E[B] / μ)`. -/
theorem kolmogorovSmirnovDist_normalizedCompletionLaw_le_failedMomentBound
    {π : Measure ℕ} [IsProbabilityMeasure π] (hπ0 : π {0} = 0)
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hp_half : memSuccessProb π q ≤ 1 / 2) :
    kolmogorovSmirnovDist (normalizedCompletionLaw π q) (expMeasure 1) ≤
      failedMomentBound q 2 * memSuccessProb π q +
        2 * ((∫ b : ℕ, (b : ℝ) ∂(succAttemptLaw π q)) / memMean π q) := by
  have h1 := kolmogorovSmirnovDist_normalizedCompletionLaw_le_failedSecondMomentRatio hπ0 hq hp_half
  have h2 := mul_le_mul_of_nonneg_right (failedSecondMomentRatio_le_failedMomentBound hπ0 hq)
    (memSuccessProb_pos hπ0 hq).le
  linarith

/-- Random-variable distribution-dependent Bridge Theorem under `IsMemorylessCatastropheDecomp`. -/
theorem IsMemorylessCatastropheDecomp.kolmogorovSmirnovDist_le_failedSecondMomentRatio
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T₀ : Ω → ℕ} {q : ℝ} {N : Ω → ℕ} {A : ℕ → Ω → ℕ} {B T : Ω → ℕ}
    (h : IsMemorylessCatastropheDecomp P T₀ q N A B T)
    (hp_half : memSuccessProb (P.map T₀) q ≤ 1 / 2) :
    kolmogorovSmirnovDist (P.map (fun ω ↦ (T ω : ℝ) / memMean (P.map T₀) q)) (expMeasure 1) ≤
      failedSecondMomentRatio (P.map T₀) q * memSuccessProb (P.map T₀) q +
        2 * ((∫ b : ℕ, (b : ℝ) ∂(succAttemptLaw (P.map T₀) q)) / memMean (P.map T₀) q) := by
  let _ : IsProbabilityMeasure (P.map T₀) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable h.aemeasurable_base MeasurableSet.univ]; simp⟩
  rw [h.hasLaw_normalizedCompletionTime.map_eq]
  exact kolmogorovSmirnovDist_normalizedCompletionLaw_le_failedSecondMomentRatio
    h.decomp.base_zero h.decomp.rate_mem hp_half

/-- Random-variable fixed-`q` uniform Bridge Theorem under `IsMemorylessCatastropheDecomp`. -/
theorem IsMemorylessCatastropheDecomp.kolmogorovSmirnovDist_le_failedMomentBound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T₀ : Ω → ℕ} {q : ℝ} {N : Ω → ℕ} {A : ℕ → Ω → ℕ} {B T : Ω → ℕ}
    (h : IsMemorylessCatastropheDecomp P T₀ q N A B T)
    (hp_half : memSuccessProb (P.map T₀) q ≤ 1 / 2) :
    kolmogorovSmirnovDist (P.map (fun ω ↦ (T ω : ℝ) / memMean (P.map T₀) q)) (expMeasure 1) ≤
      failedMomentBound q 2 * memSuccessProb (P.map T₀) q +
        2 * ((∫ b : ℕ, (b : ℝ) ∂(succAttemptLaw (P.map T₀) q)) / memMean (P.map T₀) q) := by
  let _ : IsProbabilityMeasure (P.map T₀) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable h.aemeasurable_base MeasurableSet.univ]; simp⟩
  rw [h.hasLaw_normalizedCompletionTime.map_eq]
  exact kolmogorovSmirnovDist_normalizedCompletionLaw_le_failedMomentBound
    h.decomp.base_zero h.decomp.rate_mem hp_half

/-- **Remark 4.7 (Variable-`q` Kolmogorov Convergence)**. Along any filter
`l`, if `(π i)` are positive-integer probability laws, `q i ∈ (0, 1)`, `memSuccessProb (π i) (q i)`
tends to `0`, `failedSecondMomentRatio (π i) (q i)` is eventually bounded, and
`(∫ b, b ∂(succAttemptLaw (π i) (q i))) / memMean (π i) (q i) → 0`, then
`kolmogorovSmirnovDist (normalizedCompletionLaw (π i) (q i)) (expMeasure 1) → 0`. -/
theorem tendsto_kolmogorovSmirnovDist_normalizedCompletionLaw_zero_of_bdd
    {ι : Type*} {l : Filter ι} {π : ι → Measure ℕ} [∀ i, IsProbabilityMeasure (π i)]
    {q : ι → ℝ} (hπ0 : ∀ᶠ i in l, (π i) {0} = 0) (hq : ∀ᶠ i in l, q i ∈ Set.Ioo (0 : ℝ) 1)
    (hp : Tendsto (fun i ↦ memSuccessProb (π i) (q i)) l (𝓝 0))
    {C : ℝ} (hρ_bdd : ∀ᶠ i in l, failedSecondMomentRatio (π i) (q i) ≤ C)
    (hbμ : Tendsto (fun i ↦
      (∫ b : ℕ, (b : ℝ) ∂(succAttemptLaw (π i) (q i))) / memMean (π i) (q i)) l (𝓝 0)) :
    Tendsto (fun i ↦ kolmogorovSmirnovDist (normalizedCompletionLaw (π i) (q i)) (expMeasure 1))
      l (𝓝 0) := by
  have hp_half : ∀ᶠ i in l, memSuccessProb (π i) (q i) ≤ 1 / 2 :=
    hp.eventually (ge_mem_nhds (by norm_num))
  let C' := max C 0
  have hC'_nn : 0 ≤ C' := le_max_right C 0
  have hrhs : Tendsto (fun i ↦ C' * memSuccessProb (π i) (q i) +
      2 * ((∫ b : ℕ, (b : ℝ) ∂(succAttemptLaw (π i) (q i))) / memMean (π i) (q i))) l (𝓝 0) := by
    rw [show (0 : ℝ) = C' * 0 + 2 * 0 by ring]
    exact (hp.const_mul C').add (hbμ.const_mul 2)
  refine squeeze_zero'
    (Filter.Eventually.of_forall fun i ↦ kolmogorovSmirnovDist_nonneg _ _) ?_ hrhs
  filter_upwards [hπ0, hq, hp_half, hρ_bdd] with i hi0 hiq hip hiρ
  have hbridge := kolmogorovSmirnovDist_normalizedCompletionLaw_le_failedSecondMomentRatio
    hi0 hiq hip
  have hmul : failedSecondMomentRatio (π i) (q i) * memSuccessProb (π i) (q i) ≤
      C' * memSuccessProb (π i) (q i) :=
    mul_le_mul_of_nonneg_right (hiρ.trans (le_max_left C 0)) (memSuccessProb_pos hi0 hiq).le
  linarith

/-- **Remark 4.7 (Variable-`q` Weak Convergence in `ProbabilityMeasure ℝ`)**. -/
theorem tendsto_normalizedCompletionLaw_expMeasure_of_bdd {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {π : ι → Measure ℕ} [∀ i, IsProbabilityMeasure (π i)]
    {q : ι → ℝ} (hπ0 : ∀ i, (π i) {0} = 0) (hq : ∀ i, q i ∈ Set.Ioo (0 : ℝ) 1)
    (hp : Tendsto (fun i ↦ memSuccessProb (π i) (q i)) l (𝓝 0))
    {C : ℝ} (hρ_bdd : ∀ᶠ i in l, failedSecondMomentRatio (π i) (q i) ≤ C)
    (hbμ : Tendsto (fun i ↦
      (∫ b : ℕ, (b : ℝ) ∂(succAttemptLaw (π i) (q i))) / memMean (π i) (q i)) l (𝓝 0)) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun i ↦ ⟨normalizedCompletionLaw (π i) (q i),
        isProbabilityMeasure_normalizedCompletionLaw (hπ0 i) (hq i)⟩)
      l (𝓝 ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩) := by
  have hks := tendsto_kolmogorovSmirnovDist_normalizedCompletionLaw_zero_of_bdd
    (Filter.Eventually.of_forall hπ0) (Filter.Eventually.of_forall hq) hp hρ_bdd hbμ
  refine ProbabilityMeasure.tendsto_iff_forall_continuousAt_tendsto_cdf.mpr fun x _ ↦ ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.Eventually.of_forall fun i ↦ ?_) hks
  rw [Real.norm_eq_abs]
  exact abs_cdf_sub_le_kolmogorovSmirnovDist (normalizedCompletionLaw (π i) (q i)) (expMeasure 1) x

/-- **Remark 4.7 (Variable-`q` Convergence in Distribution for Random Variables)**. -/
theorem tendstoInDistribution_normalizedCompletionTime_expMeasure_of_bdd {ι : Type*}
    {Ω : ι → Type*} [m : ∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {T₀ N B T : (i : ι) → Ω i → ℕ}
    {A : (i : ι) → ℕ → Ω i → ℕ} {q : ι → ℝ} {l : Filter ι} [l.IsCountablyGenerated]
    (hdecomp : ∀ i, IsMemorylessCatastropheDecomp (P i) (T₀ i) (q i) (N i) (A i) (B i) (T i))
    (hp : Tendsto (fun i ↦ memSuccessProb ((P i).map (T₀ i)) (q i)) l (𝓝 0))
    {C : ℝ} (hρ_bdd : ∀ᶠ i in l, failedSecondMomentRatio ((P i).map (T₀ i)) (q i) ≤ C)
    (hbμ : Tendsto (fun i ↦
      (∫ b : ℕ, (b : ℝ) ∂(succAttemptLaw ((P i).map (T₀ i)) (q i))) /
        memMean ((P i).map (T₀ i)) (q i)) l (𝓝 0)) :
    @TendstoInDistribution ι ℝ ℝ Ω m _ _ _ _
      (fun i ω ↦ (T i ω : ℝ) / memMean ((P i).map (T₀ i)) (q i)) l id P _
      (expMeasure 1) (isProbabilityMeasure_expMeasure one_pos) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let hprob : ∀ i, IsProbabilityMeasure ((P i).map (T₀ i)) := fun i ↦
    ⟨by
      rw [Measure.map_apply_of_aemeasurable (hdecomp i).aemeasurable_base MeasurableSet.univ]
      simp⟩
  refine
    { forall_aemeasurable := fun i ↦ (hdecomp i).hasLaw_normalizedCompletionTime.aemeasurable
      aemeasurable_limit := measurable_id.aemeasurable
      tendsto := ?_ }
  have hpm := tendsto_normalizedCompletionLaw_expMeasure_of_bdd
    (π := fun i ↦ (P i).map (T₀ i)) (fun i ↦ (hdecomp i).decomp.base_zero)
    (fun i ↦ (hdecomp i).decomp.rate_mem) hp hρ_bdd hbμ
  have hlim : (⟨(expMeasure 1).map id, ⟨by simp⟩⟩ : ProbabilityMeasure ℝ) =
      ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩ := by
    ext s hs; simp
  rw [hlim]
  refine hpm.congr' (Filter.Eventually.of_forall fun i ↦ ?_)
  ext s hs
  simp only [ProbabilityMeasure.coe_mk]
  rw [((hdecomp i).hasLaw_normalizedCompletionTime).map_eq]

end Papers.arxiv_2609_16566
