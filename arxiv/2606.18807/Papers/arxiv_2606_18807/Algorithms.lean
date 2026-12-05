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

public import Papers.arxiv_2606_18807.AnalyticBounds
public import Papers.arxiv_2606_18807.Concentration
public import Papers.arxiv_2606_18807.Defs
public import Papers.arxiv_2606_18807.SetInclusionFamily

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prediction-Guided Exhaustive Search and Monotone Local Search

This module formalizes Section 2 of Tatiana Belova, Yuriy Dementiev, and Danil Sagunov,
*"Learning Augmented Exact Exponential Algorithms"* (`arXiv:2606.18807`), unconditionally under
standard Lean axioms:

* Section 2.1: prediction-guided exhaustive search (`main.tex:448-452`, `594-730`).
* Section 2.2: **Claim 2** (`claim:main-runtime`, `main.tex:1092-1112`), **Algorithm 1**
  (`alg:noisy-mls`, `main.tex:954-988`), and **Theorem 2** (`thm:noisy-mls`, `main.tex:778-780`).

## Main definitions

* `Papers.arxiv_2606_18807.exhaustiveSearchWithPrediction`: prediction-guided exhaustive search
  enumerating symmetric differences `pred ∆ D` of size `|D| ≤ ⌊(1/2 - ε/2) n⌋`.
* `Papers.arxiv_2606_18807.mlsGainConst`: explicit positive speedup constant
  `η(c) = (1 - 1/c) * γ(c)^2 / 4` depending solely on `c > 1`.
* `Papers.arxiv_2606_18807.algMlsOptimalT` and `Papers.arxiv_2606_18807.algMlsOptimalT1`:
  the exact `argmax` / `argmin` selections on lines 973–974 of Algorithm 1.
* `Papers.arxiv_2606_18807.noisyMlsFixedSize` and `Papers.arxiv_2606_18807.noisyMlsSubset`:
  Algorithm 1 (`alg:noisy-mls`) for fixed solution size `k` and iterated over `k ∈ {0, ..., n}`,
  with explicit worst-case cost functions `noisyMlsFixedSizeCost` and `noisyMlsSubsetCost`.

## Main results

* `Papers.arxiv_2606_18807.thm_exhaustive_search_with_predictions`: soundness, runtime
  `(2 - (11/12) ε^2)^n * polyCost`, and pairwise/mutual failure probability bounds for
  prediction-guided exhaustive search (`main.tex:448-452`, `728-729`).
* `Papers.arxiv_2606_18807.exists_mls_biased_runtime_bound`: **Claim 2** (`claim:main-runtime`,
  `main.tex:1092-1112`).
* `Papers.arxiv_2606_18807.thm_noisy_mls`: **Theorem 2** (`thm:noisy-mls`, `main.tex:778-780`),
  proving that Algorithm 1 is sound, succeeds with high probability under pairwise or mutual
  independence, and runs in time `C * (n+1)^4 * (2 - 1/c - (η(c)/2) ε^2)^n * (polyCost + 1)`.
-/

public section

open scoped symmDiff
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2606_18807

/-! ### 1. Section 2.1: Prediction-Guided Exhaustive Search (`main.tex:594-730`) -/

section ExhaustiveSearch

/-- Search radius `⌊(1/2 - ε/2) * n⌋` for symmetric-difference exhaustive search
(`main.tex:606`). -/
noncomputable def exhaustiveSearchRadius (n : ℕ) (ε : ℝ) : ℕ :=
  Nat.floor ((1 / 2 - ε / 2) * n)

/-- Candidate subsets `pred ∆ D` with `|D| ≤ exhaustiveSearchRadius n ε`. -/
noncomputable def exhaustiveSearchCandidates (n : ℕ) (pred : Finset (Fin n)) (ε : ℝ) :
    Finset (Finset (Fin n)) :=
  ((Finset.range (exhaustiveSearchRadius n ε + 1)).biUnion
    fun j ↦ (Finset.univ : Finset (Fin n)).powersetCard j).image (fun D ↦ pred ∆ D)

/-- Prediction-guided exhaustive search algorithm (`main.tex:606-607`): enumerates all
`S ∈ exhaustiveSearchCandidates n pred ε` and returns the first feasible subset. -/
noncomputable def exhaustiveSearchWithPrediction {n : ℕ} (Φ : SubsetProblem n)
    (pred : Finset (Fin n)) (ε : ℝ) : Option (Finset (Fin n)) :=
  (exhaustiveSearchCandidates n pred ε).toList.findSome?
    fun S ↦ if Φ.feasible S then some S else none

/-- Soundness: whenever `exhaustiveSearchWithPrediction` returns `some S`, `S` is feasible. -/
theorem exhaustiveSearchWithPrediction_sound {n : ℕ} {Φ : SubsetProblem n}
    {pred : Finset (Fin n)} {ε : ℝ} {S : Finset (Fin n)}
    (h : exhaustiveSearchWithPrediction Φ pred ε = some S) :
    Φ.feasible S := by
  simp only [exhaustiveSearchWithPrediction, List.findSome?_eq_some_iff] at h
  rcases h with ⟨_, S', _, _, hS', _⟩
  split_ifs at hS' with hfeas
  cases hS'
  exact hfeas

/-- Deterministic completeness under bounded symmetric difference: if `S` is feasible and
`|S ∆ pred| ≤ exhaustiveSearchRadius n ε`, then `exhaustiveSearchWithPrediction` finds a
feasible solution. -/
theorem exhaustiveSearchWithPrediction_succeeds_of_symmDiff_le {n : ℕ} {Φ : SubsetProblem n}
    {pred S : Finset (Fin n)} {ε : ℝ} (hS : Φ.feasible S)
    (hdist : (S ∆ pred).card ≤ exhaustiveSearchRadius n ε) :
    (exhaustiveSearchWithPrediction Φ pred ε).isSome := by
  refine list_findSome?_isSome_of_mem (x := S) (Finset.mem_toList.mpr ?_) (by simp [hS])
  refine Finset.mem_image.mpr ⟨S ∆ pred, ?_, ?_⟩
  · refine Finset.mem_biUnion.mpr
      ⟨(S ∆ pred).card, Finset.mem_range.mpr (Nat.lt_succ_of_le hdist), ?_⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩
  · rw [symmDiff_comm pred, symmDiff_symmDiff_cancel_right]

/-- Cardinality (oracle-query) bound for prediction-guided exhaustive search (`main.tex:611-660`):
for every `n : ℕ`, `pred : Finset (Fin n)`, and `ε ∈ [0, 1/2]`,
`|exhaustiveSearchCandidates n pred ε| ≤ (2 - (11 / 12) * ε ^ 2) ^ n`. -/
theorem card_exhaustiveSearchCandidates_le (n : ℕ) (pred : Finset (Fin n)) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    ((exhaustiveSearchCandidates n pred ε).card : ℝ) ≤ (2 - (11 / 12 : ℝ) * ε ^ 2) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hcard : (exhaustiveSearchCandidates 0 pred ε).card ≤ 1 := by
      have h1 : (exhaustiveSearchCandidates 0 pred ε).card ≤
          ((Finset.range (exhaustiveSearchRadius 0 ε + 1)).biUnion
            fun j ↦ (Finset.univ : Finset (Fin 0)).powersetCard j).card :=
        Finset.card_image_le
      have h2 : ((Finset.range (exhaustiveSearchRadius 0 ε + 1)).biUnion
          fun j ↦ (Finset.univ : Finset (Fin 0)).powersetCard j).card ≤
          (Finset.univ : Finset (Finset (Fin 0))).card :=
        Finset.card_le_card (Finset.subset_univ _)
      have h3 : (Finset.univ : Finset (Finset (Fin 0))).card = 1 := by decide
      omega
    simpa using (show ((exhaustiveSearchCandidates 0 pred ε).card : ℝ) ≤ 1 by exact_mod_cast hcard)
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    set r : ℕ := exhaustiveSearchRadius n ε
    have hcard_le : (exhaustiveSearchCandidates n pred ε).card ≤
        ∑ j ∈ Finset.range (r + 1), n.choose j := by
      calc (exhaustiveSearchCandidates n pred ε).card
          ≤ ((Finset.range (r + 1)).biUnion
              fun j ↦ (Finset.univ : Finset (Fin n)).powersetCard j).card :=
            Finset.card_image_le
        _ ≤ ∑ j ∈ Finset.range (r + 1),
              ((Finset.univ : Finset (Fin n)).powersetCard j).card :=
            Finset.card_biUnion_le
        _ = ∑ j ∈ Finset.range (r + 1), n.choose j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [Finset.card_powersetCard, Fintype.card_fin]
    have hr_le : (r : ℝ) ≤ (1 / 2 - ε / 2) * n := Nat.floor_le (by nlinarith)
    have hr_div_le : (r : ℝ) / n ≤ 1 / 2 - ε / 2 := (div_le_iff₀ hn_pos).mpr hr_le
    have hr_div_half : (r : ℝ) / n ≤ 1 / 2 := by linarith
    have hH_le : shannonBinEntropy ((r : ℝ) / n) ≤ shannonBinEntropy (1 / 2 - ε / 2) :=
      shannonBinEntropy_monoOn ⟨by positivity, hr_div_half⟩ ⟨by linarith, by linarith⟩ hr_div_le
    have hlem1 := rpow_two_shannonBinEntropy_half_sub_le (x := ε / 2) (by linarith) (by linarith)
    have hbase_le : (2 : ℝ) ^ shannonBinEntropy (1 / 2 - ε / 2) ≤ 2 - (11 / 12 : ℝ) * ε ^ 2 := by
      calc (2 : ℝ) ^ shannonBinEntropy (1 / 2 - ε / 2)
          ≤ 2 - (11 / 3 : ℝ) * (ε / 2) ^ 2 := hlem1
        _ = 2 - (11 / 12 : ℝ) * ε ^ 2 := by ring
    calc ((exhaustiveSearchCandidates n pred ε).card : ℝ)
        ≤ ∑ j ∈ Finset.range (r + 1), (n.choose j : ℝ) := by exact_mod_cast hcard_le
      _ ≤ (2 : ℝ) ^ ((n : ℝ) * shannonBinEntropy ((r : ℝ) / n)) :=
          sum_choose_le_two_rpow_shannonBinEntropy hn hr_div_half
      _ ≤ (2 : ℝ) ^ ((n : ℝ) * shannonBinEntropy (1 / 2 - ε / 2)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_le_mul_of_nonneg_left hH_le hn_pos.le)
      _ = ((2 : ℝ) ^ shannonBinEntropy (1 / 2 - ε / 2)) ^ n := by
          rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      _ ≤ (2 - (11 / 12 : ℝ) * ε ^ 2) ^ n :=
          pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hbase_le n

/-- Failure event inclusion for prediction-guided exhaustive search: if running with accuracy
parameter `ε'` fails while `target` is feasible, then at most `(1/2 + ε'/2) * n`
coordinate predictions were correct. -/
theorem exhaustiveSearchWithPrediction_none_subset {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {Φ : SubsetProblem n}
    {target : Finset (Fin n)} {ε ε' : ℝ} (P : NoisyPredictor μ n target ε)
    (hS : Φ.feasible target) :
    {ω | exhaustiveSearchWithPrediction Φ (P.predictedSet ω) ε' = none} ⊆
      {ω | (∑ i : Fin n, P.correctInd i ω) ≤ (1 / 2 + ε' / 2) * n} := by
  intro ω hω
  change exhaustiveSearchWithPrediction Φ (P.predictedSet ω) ε' = none at hω
  change (∑ i : Fin n, P.correctInd i ω) ≤ (1 / 2 + ε' / 2) * n
  have hgt : exhaustiveSearchRadius n ε' < (target ∆ P.predictedSet ω).card := by
    by_contra hle
    push Not at hle
    have hsome := exhaustiveSearchWithPrediction_succeeds_of_symmDiff_le hS hle
    rw [hω] at hsome
    simp at hsome
  have hreal_gt : (1 / 2 - ε' / 2) * n < ((target ∆ P.predictedSet ω).card : ℝ) := by
    have h1 : (exhaustiveSearchRadius n ε' : ℝ) + 1 ≤ ((target ∆ P.predictedSet ω).card : ℝ) := by
      exact_mod_cast hgt
    have h2 : (1 / 2 - ε' / 2) * n < (exhaustiveSearchRadius n ε' : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    linarith
  have hsum := P.sum_correctInd_add_card_symmDiff ω
  linarith

/-- Pairwise-independence failure probability bound for prediction-guided exhaustive search
(`main.tex:665-677`, `728-729`). -/
theorem exhaustiveSearchWithPrediction_failure_prob_pairwise {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {Φ : SubsetProblem n}
    {target : Finset (Fin n)} {ε : ℝ} (P : NoisyPredictor μ n target ε)
    (hS : Φ.feasible target) (hpw : P.IsPairwiseIndep) :
    μ.real {ω | exhaustiveSearchWithPrediction Φ (P.predictedSet ω) ε = none} ≤
      1 / (ε ^ 2 * n) := by
  have hsub := exhaustiveSearchWithPrediction_none_subset (ε' := ε) P hS
  have hbd := P.prob_sum_correctInd_le_pairwise hpw Finset.univ
    (by simpa [Fintype.card_fin] using hn)
  simp only [Finset.card_univ, Fintype.card_fin] at hbd
  exact (measureReal_mono hsub).trans hbd

/-- Mutual-independence failure probability bound for prediction-guided exhaustive search with
an arbitrary guessed parameter `ε'` satisfying `ε' / 2 ≤ ε` (`main.tex:674`, `1144`). -/
theorem exhaustiveSearchWithPrediction_failure_prob_mutual_general {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {Φ : SubsetProblem n}
    {target : Finset (Fin n)} {ε ε' : ℝ} (P : NoisyPredictor μ n target ε)
    (hS : Φ.feasible target) (hind : P.IsMutuallyIndep) (hε'2 : ε' / 2 ≤ ε) :
    μ.real {ω | exhaustiveSearchWithPrediction Φ (P.predictedSet ω) ε' = none} ≤
      Real.exp (-2 * (ε - ε' / 2) ^ 2 * n) := by
  have hsub := exhaustiveSearchWithPrediction_none_subset (ε' := ε') P hS
  have hbd := P.prob_sum_correctInd_le_mutual hind Finset.univ hε'2
  simp only [Finset.card_univ, Fintype.card_fin] at hbd
  exact (measureReal_mono hsub).trans hbd

/-- **Section 2.1 Main Theorem (Exhaustive Search with Predictions)** (`main.tex:448-452`,
`594-730`):
For any $\Phi$-`Subset` problem `Φ` on `Fin n` (`n ≥ 1`), feasible `target`, and noisy predictor
`P` with accuracy `1/2 + ε`:
1. `exhaustiveSearchWithPrediction` is sound (every returned subset is feasible);
2. it checks at most `(2 - (11/12) * ε^2)^n` candidate subsets (runtime
   `(2 - (11/12) * ε^2)^n * polyCost`);
3. under pairwise independence it fails with probability at most `1 / (ε^2 * n)`; and
4. under mutual independence it fails with probability at most `exp(-ε^2 * n / 2)`. -/
theorem thm_exhaustive_search_with_predictions {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {Φ : SubsetProblem n}
    {target : Finset (Fin n)} {ε polyCost : ℝ} (hpoly : 0 ≤ polyCost)
    (P : NoisyPredictor μ n target ε) (hS : Φ.feasible target) :
    (∀ ω S, exhaustiveSearchWithPrediction Φ (P.predictedSet ω) ε = some S → Φ.feasible S) ∧
    (∀ ω, ((exhaustiveSearchCandidates n (P.predictedSet ω) ε).card : ℝ) * polyCost ≤
      (2 - (11 / 12 : ℝ) * ε ^ 2) ^ n * polyCost) ∧
    (P.IsPairwiseIndep →
      μ.real {ω | exhaustiveSearchWithPrediction Φ (P.predictedSet ω) ε = none} ≤
        1 / (ε ^ 2 * n)) ∧
    (P.IsMutuallyIndep →
      μ.real {ω | exhaustiveSearchWithPrediction Φ (P.predictedSet ω) ε = none} ≤
        Real.exp (-(ε ^ 2) * n / 2)) := by
  refine ⟨fun _ _ h ↦ exhaustiveSearchWithPrediction_sound h, ?_, ?_, ?_⟩
  · intro ω
    exact mul_le_mul_of_nonneg_right
      (card_exhaustiveSearchCandidates_le n (P.predictedSet ω) P.eps_pos.le P.eps_le_half) hpoly
  · exact exhaustiveSearchWithPrediction_failure_prob_pairwise hn P hS
  · intro hind
    have h := exhaustiveSearchWithPrediction_failure_prob_mutual_general (ε' := ε) P hS hind
      (by linarith [P.eps_pos])
    convert h using 2
    ring

end ExhaustiveSearch

/-! ### 2. Claim 2 (`claim:main-runtime`, `main.tex:1092-1112`) and Algorithm 1 Choices -/

section Claim2

/-- Line 973 of Algorithm 1 (`main.tex:973`): choose `t ∈ {0, ..., k}` maximizing
`C(n - t, k - t) * (c * exp(γ^2 * ε^2 / 2)) ^ t`. -/
noncomputable def algMlsOptimalT (n k : ℕ) (c γ ε : ℝ) : ℕ :=
  Classical.choose (Finset.exists_max_image (Finset.range (k + 1))
    (fun t ↦ ((n - t).choose (k - t) : ℝ) * (c * Real.exp (γ ^ 2 * ε ^ 2 / 2)) ^ t)
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩)

/-- Admissible `t₁` values for fixed `(k₀, k₁, t)`: `{t₁ ≤ t | t₁ ≤ k₁ ∧ t - t₁ ≤ k₀}`. -/
def admissibleT1 (k₀ k₁ t : ℕ) : Finset ℕ :=
  (Finset.range (t + 1)).filter fun t₁ ↦ t₁ ≤ k₁ ∧ t - t₁ ≤ k₀

/-- Line 974 of Algorithm 1 (`main.tex:974`): choose admissible `t₁` minimizing
`(C(n₀, t - t₁) / C(k₀, t - t₁)) * (C(n₁, t₁) / C(k₁, t₁))`. -/
noncomputable def algMlsOptimalT1 (n₀ n₁ k₀ k₁ t : ℕ) : ℕ :=
  if h : (admissibleT1 k₀ k₁ t).Nonempty then
    Classical.choose (Finset.exists_min_image (admissibleT1 k₀ k₁ t)
      (fun t₁ ↦ (((n₀.choose (t - t₁) : ℝ) / (k₀.choose (t - t₁) : ℝ)) *
        ((n₁.choose t₁ : ℝ) / (k₁.choose t₁ : ℝ)))) h)
  else
    0

/-- `admissibleT1 k₀ k₁ t` is nonempty whenever `t ≤ k₀ + k₁`. -/
theorem admissibleT1_nonempty {k₀ k₁ t : ℕ} (ht : t ≤ k₀ + k₁) :
    (admissibleT1 k₀ k₁ t).Nonempty :=
  ⟨min t k₁, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_left t k₁)), min_le_right t k₁, by omega⟩⟩

/-- **Algorithm 1 choice optimality (strong form of Claim 2)**:
the exact `(t*, t₁*)` chosen by lines 973–974 of Algorithm 1 satisfies `t* ≤ k`,
`t₁* ≤ t*`, `t₁* ≤ k₁`, `t* - t₁* ≤ k - k₁`, and the Claim 2 runtime bound
`(C(n₀, t₀*) / C(k₀, t₀*)) * (C(n₁, t₁*) / C(k₁, t₁*)) * c^(k - t*) ≤
  (20 / 3) * (n + 1)^2 * (1 + (1 - 1/c) * (1 - γ^2 * ε^2 / 4))^n`. -/
theorem algMlsOptimalChoice_bound {n n₀ n₁ k k₁ : ℕ} {c γ ε : ℝ}
    (hc : 1 < c) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hnsum : n₀ + n₁ = n) (hkgamma : (k : ℝ) ≤ (1 - γ) * n)
    (hk₁_le : k₁ ≤ k) (hk₁_cond : (1 / 2 + ε / 2) * k ≤ k₁)
    (hn₁_cond : (n₁ : ℝ) ≤ k₁ + ((n - k : ℕ) : ℝ) * (1 / 2 - ε / 2)) :
    let k₀ := k - k₁
    let t := algMlsOptimalT n k c γ ε
    let t₁ := algMlsOptimalT1 n₀ n₁ k₀ k₁ t
    let t₀ := t - t₁
    t ≤ k ∧ t₁ ≤ t ∧ t₁ ≤ k₁ ∧ t₀ ≤ k₀ ∧
      (((n₀.choose t₀ : ℝ) / (k₀.choose t₀ : ℝ)) *
        ((n₁.choose t₁ : ℝ) / (k₁.choose t₁ : ℝ)) * c ^ (k - t) ≤
        (20 / 3 : ℝ) * ((n : ℝ) + 1) ^ 2 *
          (1 + (1 - 1 / c) * (1 - γ ^ 2 * ε ^ 2 / 4)) ^ n) := by
  have hkn : k ≤ n := by
    have : (k : ℝ) ≤ n := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact_mod_cast this
  have hn₁_le : n₁ ≤ n := by omega
  have hn₀_eq : n₀ = n - n₁ := by omega
  set k₀ := k - k₁
  set A : ℝ := Real.exp (γ ^ 2 * ε ^ 2 / 2)
  have hA_gt1 : 1 < A := by
    simp only [A]
    exact Real.one_lt_exp_iff.mpr (by positivity)
  have hA_pos : 0 < A := by linarith
  have hcA_gt : A < c * A := by nlinarith
  have htspec := Classical.choose_spec (Finset.exists_max_image (Finset.range (k + 1))
    (fun t ↦ ((n - t).choose (k - t) : ℝ) * (c * A) ^ t)
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩)
  change algMlsOptimalT n k c γ ε ∈ Finset.range (k + 1) ∧ _ at htspec
  set t := algMlsOptimalT n k c γ ε
  have ht_le_k : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp htspec.1)
  have hadm_ne : (admissibleT1 k₀ k₁ t).Nonempty := admissibleT1_nonempty (by omega)
  have ht₁_def : algMlsOptimalT1 n₀ n₁ k₀ k₁ t =
      Classical.choose (Finset.exists_min_image (admissibleT1 k₀ k₁ t)
        (fun s ↦ (((n₀.choose (t - s) : ℝ) / (k₀.choose (t - s) : ℝ)) *
          ((n₁.choose s : ℝ) / (k₁.choose s : ℝ)))) hadm_ne) := by
    simp [algMlsOptimalT1, hadm_ne]
  have ht₁_spec := Classical.choose_spec (Finset.exists_min_image (admissibleT1 k₀ k₁ t)
    (fun s ↦ (((n₀.choose (t - s) : ℝ) / (k₀.choose (t - s) : ℝ)) *
      ((n₁.choose s : ℝ) / (k₁.choose s : ℝ)))) hadm_ne)
  rw [← ht₁_def] at ht₁_spec
  set t₁ := algMlsOptimalT1 n₀ n₁ k₀ k₁ t
  have ht₁_mem := Finset.mem_filter.mp ht₁_spec.1
  have ht₁_le_t : t₁ ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₁_mem.1)
  refine ⟨ht_le_k, ht₁_le_t, ht₁_mem.2.1, ht₁_mem.2.2, ?_⟩
  -- Step 1: By optimality of `t` (line 973) + Lemma 7 + Lemma 6, bound the inner quotient.
  have hinner :
      ((n.choose k : ℝ) * (c * A) ^ (k - t)) / (((n - t).choose (k - t) : ℝ) * A ^ k) ≤
        ((n : ℝ) + 1) * (1 + (1 - 1 / c) * (1 - γ ^ 2 * ε ^ 2 / 4)) ^ n := by
    obtain ⟨t_lem, ht_lem_le, hlem7⟩ :=
      exists_modified_local_search_bound hA_gt1.le hcA_gt hkn
    have hmax_ge :
        ((n - t_lem).choose (k - t_lem) : ℝ) * (c * A) ^ t_lem ≤
          ((n - t).choose (k - t) : ℝ) * (c * A) ^ t :=
      htspec.2 t_lem (Finset.mem_range.mpr (Nat.lt_succ_of_le ht_lem_le))
    have hch_t : (0 : ℝ) < ((n - t).choose (k - t) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le_sub_right hkn t))
    have hch_tl : (0 : ℝ) < ((n - t_lem).choose (k - t_lem) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le_sub_right hkn t_lem))
    have hcA_pos : 0 < c * A := by positivity
    have hquot_le :
        ((n.choose k : ℝ) * (c * A) ^ (k - t)) / (((n - t).choose (k - t) : ℝ) * A ^ k) ≤
          ((n.choose k : ℝ) * (c * A) ^ (k - t_lem)) /
            (((n - t_lem).choose (k - t_lem) : ℝ) * A ^ k) := by
      have hpow1 : (c * A) ^ (k - t) * (c * A) ^ t = (c * A) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel ht_le_k]
      have hpow2 : (c * A) ^ (k - t_lem) * (c * A) ^ t_lem = (c * A) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel ht_lem_le]
      have hrewrite : ∀ s ≤ k,
          ((n.choose k : ℝ) * (c * A) ^ (k - s)) / (((n - s).choose (k - s) : ℝ) * A ^ k) =
            ((n.choose k : ℝ) * c ^ k) / (((n - s).choose (k - s) : ℝ) * (c * A) ^ s) := by
        intro s hs
        have hcs : (0 : ℝ) < ((n - s).choose (k - s) : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le_sub_right hkn s))
        have hps : (c * A) ^ (k - s) * (c * A) ^ s = (c * A) ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hs]
        rw [div_eq_div_iff (by positivity) (by positivity)]
        calc (n.choose k : ℝ) * (c * A) ^ (k - s) * (((n - s).choose (k - s) : ℝ) * (c * A) ^ s)
            = (n.choose k : ℝ) * ((c * A) ^ (k - s) * (c * A) ^ s) *
                ((n - s).choose (k - s) : ℝ) := by ring
          _ = (n.choose k : ℝ) * (c * A) ^ k * ((n - s).choose (k - s) : ℝ) := by rw [hps]
          _ = (n.choose k : ℝ) * c ^ k * (((n - s).choose (k - s) : ℝ) * A ^ k) := by
              rw [mul_pow]; ring
      rw [hrewrite t ht_le_k, hrewrite t_lem ht_lem_le]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hmax_ge
    -- Apply Lemma 6 to `A⁻¹ = exp(-(γ² ε² / 2)) ≤ 1 - γ² ε² / 4`.
    have hA_inv : 1 / A ≤ 1 - γ ^ 2 * ε ^ 2 / 4 := by
      have hu0 : 0 ≤ γ ^ 2 * ε ^ 2 / 2 := by positivity
      have hγ2 : γ ^ 2 ≤ 1 := by nlinarith
      have hε2 : ε ^ 2 ≤ 1 / 4 := by nlinarith
      have hu1 : γ ^ 2 * ε ^ 2 / 2 ≤ 1 := by nlinarith
      have hexp := exp_neg_le_one_sub_half hu0 hu1
      have heq : 1 / A = Real.exp (-(γ ^ 2 * ε ^ 2 / 2)) := by
        simp only [A, one_div, Real.exp_neg]
      rw [heq]
      linarith
    have hbase_le : 1 + 1 / A - 1 / (c * A) ≤ 1 + (1 - 1 / c) * (1 - γ ^ 2 * ε ^ 2 / 4) := by
      have h1mc : 0 < 1 - 1 / c := by
        rw [sub_pos, div_lt_one (by linarith)]
        exact hc
      have heq : 1 + 1 / A - 1 / (c * A) = 1 + (1 - 1 / c) * (1 / A) := by
        field_simp [hA_pos.ne', show c ≠ 0 by linarith]
        ring
      rw [heq]
      nlinarith
    have hbase0 : 0 ≤ 1 + 1 / A - 1 / (c * A) := by
      have : 1 / (c * A) < 1 / A := div_lt_div_of_pos_left one_pos hA_pos hcA_gt
      linarith
    calc ((n.choose k : ℝ) * (c * A) ^ (k - t)) / (((n - t).choose (k - t) : ℝ) * A ^ k)
        ≤ ((n.choose k : ℝ) * (c * A) ^ (k - t_lem)) /
            (((n - t_lem).choose (k - t_lem) : ℝ) * A ^ k) := hquot_le
      _ ≤ ((n : ℝ) + 1) * (1 + 1 / A - 1 / (c * A)) ^ n := hlem7
      _ ≤ ((n : ℝ) + 1) * (1 + (1 - 1 / c) * (1 - γ ^ 2 * ε ^ 2 / 4)) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase0 hbase_le n) (by positivity)
  -- Step 2: Relate the LHS at `(t, t₁)` to the inner quotient via Lemma 4 (for `t ≥ 1`) or
  -- directly (for `t = 0`).
  have hinner_eq :
      ((n.choose t : ℝ) / (k.choose t : ℝ)) * A ^ (-(t : ℤ)) * c ^ (k - t) =
        ((n.choose k : ℝ) * (c * A) ^ (k - t)) / (((n - t).choose (k - t) : ℝ) * A ^ k) := by
    rw [choose_div_choose_eq ht_le_k hkn, zpow_neg, zpow_natCast]
    have hAk : A ^ (k - t) * A ^ t = A ^ k := by rw [← pow_add, Nat.sub_add_cancel ht_le_k]
    have hnt : (0 : ℝ) < ((n - t).choose (k - t) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le_sub_right hkn t))
    rw [mul_pow, ← hAk]
    field_simp [hnt.ne', hA_pos.ne']
  rcases Nat.eq_zero_or_pos t with ht0 | ht1
  · have ht₁_zero : algMlsOptimalT1 n₀ n₁ k₀ k₁ t = 0 := by
      change t₁ = 0
      omega
    rw [ht₁_zero, ht0]
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, div_one, one_mul]
    have hinner0 : c ^ k = ((n.choose k : ℝ) * (c * A) ^ (k - t)) /
        (((n - t).choose (k - t) : ℝ) * A ^ k) := by
      rw [← hinner_eq, ht0]
      simp
    rw [hinner0]
    have hbase_pos : 0 ≤ 1 + (1 - 1 / c) * (1 - γ ^ 2 * ε ^ 2 / 4) := by
      have h1mc : 0 < 1 - 1 / c := by rw [sub_pos, div_lt_one (by linarith)]; exact hc
      have hγ2 : γ ^ 2 ≤ 1 := by
        calc γ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hγ0.le hγ1 2
          _ = 1 := one_pow 2
      have hε2 : ε ^ 2 ≤ 1 / 4 := by
        calc ε ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ hε0.le hε1 2
          _ = 1 / 4 := by norm_num
      have hprod : γ ^ 2 * ε ^ 2 ≤ 1 * (1 / 4) :=
        mul_le_mul hγ2 hε2 (sq_nonneg ε) zero_le_one
      have hmul_nn : 0 ≤ (1 - 1 / c) * (1 - γ ^ 2 * ε ^ 2 / 4) :=
        mul_nonneg h1mc.le (by linarith)
      linarith
    have hfactor : ((n : ℝ) + 1) ≤ (20 / 3 : ℝ) * ((n : ℝ) + 1) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hsq : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by
        calc (n : ℝ) + 1 = ((n : ℝ) + 1) * 1 := (mul_one _).symm
          _ ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = ((n : ℝ) + 1) ^ 2 := (sq _).symm
      linarith
    exact hinner.trans (mul_le_mul_of_nonneg_right hfactor (pow_nonneg hbase_pos n))
  · obtain ⟨t₁', ht₁'_le, ht₁'_k1, ht₀'_k0, hlem4⟩ :=
      exists_biased_sampling_partition ht1 ht_le_k hkn hε0 hε1 hk₁_le hn₁_le hk₁_cond hn₁_cond
    have ht₁'_adm : t₁' ∈ admissibleT1 k₀ k₁ t :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ht₁'_le), ht₁'_k1, ht₀'_k0⟩
    have hmin_le := ht₁_spec.2 t₁' ht₁'_adm
    have hsqrt_exp :
        (Real.sqrt (Real.exp 1)) ^ (-(t : ℝ) * ε ^ 2 * (1 - (k : ℝ) / n) ^ 2) ≤
          A ^ (-(t : ℤ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Real.exp_pos 1).le,
        Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp]
      simp only [A, zpow_neg, zpow_natCast, ← Real.exp_nat_mul, ← Real.exp_neg]
      refine Real.exp_le_exp.mpr ?_
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hgamma_le : γ ≤ 1 - (k : ℝ) / n := by
        have h1 : (k : ℝ) / n ≤ 1 - γ := (div_le_iff₀ hn_pos).mpr hkgamma
        linarith
      have hsq : γ ^ 2 ≤ (1 - (k : ℝ) / n) ^ 2 :=
        pow_le_pow_left₀ hγ0.le hgamma_le 2
      have ht_nonneg : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      have h1 : γ ^ 2 * ε ^ 2 ≤ (1 - (k : ℝ) / n) ^ 2 * ε ^ 2 :=
        mul_le_mul_of_nonneg_right hsq (sq_nonneg ε)
      have h2 : (t : ℝ) * (γ ^ 2 * ε ^ 2) ≤ (t : ℝ) * ((1 - (k : ℝ) / n) ^ 2 * ε ^ 2) :=
        mul_le_mul_of_nonneg_left h1 ht_nonneg
      have h3 : (1 / 2 : ℝ) * (-(t : ℝ) * ε ^ 2 * (1 - (k : ℝ) / n) ^ 2) =
          -((t : ℝ) * ((1 - (k : ℝ) / n) ^ 2 * ε ^ 2)) / 2 := by ring
      have h4 : -((t : ℝ) * (γ ^ 2 * ε ^ 2 / 2)) = -((t : ℝ) * (γ ^ 2 * ε ^ 2)) / 2 := by ring
      linarith
    have hsqrt_le : Real.sqrt t ≤ (n : ℝ) + 1 := by
      have htn : (t : ℝ) ≤ n := by exact_mod_cast (ht_le_k.trans hkn)
      have hle_sq : (t : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
        have h0 : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg (n : ℝ)
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hexp : ((n : ℝ) + 1) ^ 2 = (n : ℝ) ^ 2 + 2 * n + 1 := by ring
        linarith
      calc Real.sqrt t ≤ Real.sqrt ((n + 1 : ℝ) ^ 2) := Real.sqrt_le_sqrt hle_sq
        _ = (n : ℝ) + 1 := Real.sqrt_sq (by positivity)
    have hlem4' :
        ((n₀.choose (t - t₁) : ℝ) / (k₀.choose (t - t₁) : ℝ)) *
            ((n₁.choose t₁ : ℝ) / (k₁.choose t₁ : ℝ)) ≤
          ((n.choose t : ℝ) / (k.choose t : ℝ)) * (20 / 3 : ℝ) * ((n : ℝ) + 1) *
            A ^ (-(t : ℤ)) := by
      rw [hn₀_eq] at hmin_le ⊢
      have hcomm :
          ((n - n₁).choose (t - t₁') : ℝ) / ((k - k₁).choose (t - t₁') : ℝ) *
              ((n₁.choose t₁' : ℝ) / (k₁.choose t₁' : ℝ)) =
            ((n₁.choose t₁' : ℝ) / (k₁.choose t₁' : ℝ)) *
              (((n - n₁).choose (t - t₁') : ℝ) / ((k - k₁).choose (t - t₁') : ℝ)) := mul_comm _ _
      calc ((n - n₁).choose (t - t₁) : ℝ) / (k₀.choose (t - t₁) : ℝ) *
              ((n₁.choose t₁ : ℝ) / (k₁.choose t₁ : ℝ))
          ≤ ((n - n₁).choose (t - t₁') : ℝ) / (k₀.choose (t - t₁') : ℝ) *
              ((n₁.choose t₁' : ℝ) / (k₁.choose t₁' : ℝ)) := hmin_le
        _ = ((n₁.choose t₁' : ℝ) / (k₁.choose t₁' : ℝ)) *
              (((n - n₁).choose (t - t₁') : ℝ) / ((k - k₁).choose (t - t₁') : ℝ)) := hcomm
        _ ≤ ((n.choose t : ℝ) / (k.choose t : ℝ)) * (20 / 3 : ℝ) * Real.sqrt t *
              (Real.sqrt (Real.exp 1)) ^ (-(t : ℝ) * ε ^ 2 * (1 - (k : ℝ) / n) ^ 2) := hlem4
        _ ≤ ((n.choose t : ℝ) / (k.choose t : ℝ)) * (20 / 3 : ℝ) * ((n : ℝ) + 1) *
              A ^ (-(t : ℤ)) := by
            have h1 := mul_le_mul_of_nonneg_left hsqrt_le
              (by positivity : 0 ≤ ((n.choose t : ℝ) / (k.choose t : ℝ)) * (20 / 3 : ℝ))
            exact mul_le_mul h1 hsqrt_exp (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (by positivity)
    calc ((n₀.choose (t - t₁) : ℝ) / (k₀.choose (t - t₁) : ℝ)) *
            ((n₁.choose t₁ : ℝ) / (k₁.choose t₁ : ℝ)) * c ^ (k - t)
        ≤ (((n.choose t : ℝ) / (k.choose t : ℝ)) * (20 / 3 : ℝ) * ((n : ℝ) + 1) * A ^ (-(t : ℤ))) *
            c ^ (k - t) := mul_le_mul_of_nonneg_right hlem4' (by positivity)
      _ = (20 / 3 : ℝ) * ((n : ℝ) + 1) *
            (((n.choose t : ℝ) / (k.choose t : ℝ)) * A ^ (-(t : ℤ)) * c ^ (k - t)) := by ring
      _ = (20 / 3 : ℝ) * ((n : ℝ) + 1) *
            (((n.choose k : ℝ) * (c * A) ^ (k - t)) / (((n - t).choose (k - t) : ℝ) * A ^ k)) := by
          rw [hinner_eq]
      _ ≤ (20 / 3 : ℝ) * ((n : ℝ) + 1) *
            (((n : ℝ) + 1) * (1 + (1 - 1 / c) * (1 - γ ^ 2 * ε ^ 2 / 4)) ^ n) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = (20 / 3 : ℝ) * ((n : ℝ) + 1) ^ 2 *
            (1 + (1 - 1 / c) * (1 - γ ^ 2 * ε ^ 2 / 4)) ^ n := by ring

/-- **Claim 2** (`claim:main-runtime`, `main.tex:1092-1112`):
Let `n₀ + n₁ = n`, `k ≤ (1 - γ) * n`, `k₁ ≤ k` with `k₁ ≥ (1/2 + ε/2) * k` and
`n₁ ≤ k₁ + (n - k) * (1/2 - ε/2)`. Then there exist `t₀ ≤ k - k₁` and `t₁ ≤ k₁` (hence
`t₀ + t₁ ≤ k`) such that
`(C(n₀, t₀) / C(k₀, t₀)) * (C(n₁, t₁) / C(k₁, t₁)) * c^(k - (t₀ + t₁)) ≤
  (20/3) * (n+1)^2 * (1 + (1 - 1/c) * (1 - γ^2 * ε^2 / 4))^n`. -/
theorem exists_mls_biased_runtime_bound {n n₀ n₁ k k₁ : ℕ} {c γ ε : ℝ}
    (hc : 1 < c) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hnsum : n₀ + n₁ = n) (hkgamma : (k : ℝ) ≤ (1 - γ) * n)
    (hk₁_le : k₁ ≤ k) (hk₁_cond : (1 / 2 + ε / 2) * k ≤ k₁)
    (hn₁_cond : (n₁ : ℝ) ≤ k₁ + ((n - k : ℕ) : ℝ) * (1 / 2 - ε / 2)) :
    ∃ t₀ t₁ : ℕ, t₀ ≤ k - k₁ ∧ t₁ ≤ k₁ ∧ t₀ + t₁ ≤ k ∧
      ((n₀.choose t₀ : ℝ) / ((k - k₁).choose t₀ : ℝ)) *
          ((n₁.choose t₁ : ℝ) / (k₁.choose t₁ : ℝ)) * c ^ (k - (t₀ + t₁)) ≤
        (20 / 3 : ℝ) * ((n : ℝ) + 1) ^ 2 *
          (1 + (1 - 1 / c) * (1 - γ ^ 2 * ε ^ 2 / 4)) ^ n := by
  obtain ⟨ht_le, ht₁_le, ht₁_k1, ht₀_k0, hbd⟩ :=
    algMlsOptimalChoice_bound hc hγ0 hγ1 hε0 hε1 hnsum hkgamma hk₁_le hk₁_cond hn₁_cond
  refine ⟨algMlsOptimalT n k c γ ε - algMlsOptimalT1 n₀ n₁ (k - k₁) k₁ (algMlsOptimalT n k c γ ε),
    algMlsOptimalT1 n₀ n₁ (k - k₁) k₁ (algMlsOptimalT n k c γ ε), ht₀_k0, ht₁_k1, by omega, ?_⟩
  rwa [Nat.sub_add_cancel ht₁_le]

end Claim2

/-! ### 3. Algorithm 1 (`alg:noisy-mls`) and Theorem 2 (`thm:noisy-mls`, `main.tex:778-780`) -/

section NoisyMLS

/-- Explicit positive speedup constant `η(c) = (1 - 1/c) * γ(c)^2 / 4` of Algorithm 1
(`main.tex:779`, `1116-1120`). -/
noncomputable def mlsGainConst (c : ℝ) : ℝ :=
  (1 - 1 / c) * ((mlsGamma c) ^ 2 / 4)

/-- Positivity of `mlsGainConst c` for every `c > 1`. -/
theorem mlsGainConst_pos {c : ℝ} (hc : 1 < c) : 0 < mlsGainConst c := by
  have h1mc : 0 < 1 - 1 / c := by rw [sub_pos, div_lt_one (by linarith)]; exact hc
  have hγ := mlsGamma_pos hc
  simp only [mlsGainConst]
  positivity

/-- Explicit lower bound `(1/1600) * (1 - 1/c)^4 < mlsGainConst c` for `1 < c ≤ 4/3`
(`main.tex:1118-1120`). -/
theorem mlsGainConst_gt_of_le_four_thirds {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 4 / 3) :
    (1 / 1600 : ℝ) * (1 - 1 / c) ^ 4 < mlsGainConst c := by
  have h1mc : 0 < 1 - 1 / c := by rw [sub_pos, div_lt_one (by linarith)]; exact hc1
  have hsq := mlsGamma_sq_gt hc1 hc2
  simp only [mlsGainConst]
  nlinarith

/-- Exact value `mlsGainConst c = (1/1600) * (1 - 1/c)` for `c > 4/3` (`main.tex:1116`). -/
theorem mlsGainConst_eq_of_gt_four_thirds {c : ℝ} (hc : 4 / 3 < c) :
    mlsGainConst c = (1 / 1600 : ℝ) * (1 - 1 / c) := by
  simp only [mlsGainConst, mlsGamma_of_gt hc]
  ring

/-- Algebraic identity `1 + (1 - 1/c) * (1 - γ^2 * ε^2 / 4) = 2 - 1/c - mlsGainConst c * ε^2`. -/
theorem mls_base_eq (c ε : ℝ) :
    1 + (1 - 1 / c) * (1 - (mlsGamma c) ^ 2 * ε ^ 2 / 4) =
      2 - 1 / c - mlsGainConst c * ε ^ 2 := by
  simp only [mlsGainConst]
  ring

/-- Valid `k₁` indices explored by Algorithm 1's second part (`main.tex:970-971`, `1003-1004`). -/
noncomputable def algMlsValidK1 (n k n₁ : ℕ) (ε : ℝ) : Finset ℕ :=
  (Finset.range (k + 1)).filter fun k₁ ↦
    (1 / 2 + ε / 2) * k ≤ (k₁ : ℝ) ∧ k₁ ≤ n₁ ∧
      (n₁ : ℝ) ≤ (k₁ : ℝ) + ((n - k : ℕ) : ℝ) * (1 / 2 - ε / 2)

/-- **Algorithm 1 (`alg:noisy-mls`, `main.tex:954-988`) for fixed target size `k`**:
given `Φ`, `ExtensionSolver B`, size `k ≤ n`, prediction partition `(U₀, U₁)`, and accuracy `ε`:
* if `k < γ(c) n` or `k > (1 - γ(c)) n`, enumerates all `k`-subsets of `Fin n`;
* otherwise, iterates over `k₁ ∈ algMlsValidK1 n k U₁.card ε`, chooses `(t, t₁)` via
  `algMlsOptimalT` / `algMlsOptimalT1`, constructs block set-inclusion families `S₀, S₁` on
  `U₀, U₁`, and runs `B` on `(X₀ ∪ X₁, k - t)`. -/
noncomputable def noisyMlsFixedSize {n : ℕ} (Φ : SubsetProblem n) {c polyCost : ℝ}
    (B : ExtensionSolver Φ c polyCost) (k : ℕ) (U₀ U₁ : Finset (Fin n)) (ε : ℝ) :
    Option (Finset (Fin n)) :=
  if (k : ℝ) < mlsGamma c * n ∨ (1 - mlsGamma c) * n < (k : ℝ) then
    ((Finset.univ : Finset (Fin n)).powersetCard k).toList.findSome?
      fun X ↦ if Φ.feasible X then some X else none
  else
    (algMlsValidK1 n k U₁.card ε).toList.findSome? fun k₁ ↦
      let k₀ := k - k₁
      let t := algMlsOptimalT n k c (mlsGamma c) ε
      let t₁ := algMlsOptimalT1 U₀.card U₁.card k₀ k₁ t
      let t₀ := t - t₁
      let S₀ := subsetInclusionFamilyOn U₀ k₀ t₀
      let S₁ := subsetInclusionFamilyOn U₁ k₁ t₁
      S₀.toList.findSome? fun X₀ ↦
        S₁.toList.findSome? fun X₁ ↦
          (B.run (X₀ ∪ X₁) (k - t)).map fun Y ↦ (X₀ ∪ X₁) ∪ Y

/-- Worst-case runtime cost of `noisyMlsFixedSize` (counting every candidate check in the first
part, and every set-inclusion family construction step plus extension-solver call in the second
part). -/
noncomputable def noisyMlsFixedSizeCost {n : ℕ} (Φ : SubsetProblem n) {c polyCost : ℝ}
    (B : ExtensionSolver Φ c polyCost) (k : ℕ) (U₀ U₁ : Finset (Fin n)) (ε : ℝ) : ℝ :=
  if (k : ℝ) < mlsGamma c * n ∨ (1 - mlsGamma c) * n < (k : ℝ) then
    (n.choose k : ℝ) * (polyCost + 1)
  else
    ∑ k₁ ∈ algMlsValidK1 n k U₁.card ε,
      let k₀ := k - k₁
      let t := algMlsOptimalT n k c (mlsGamma c) ε
      let t₁ := algMlsOptimalT1 U₀.card U₁.card k₀ k₁ t
      let t₀ := t - t₁
      let S₀ := subsetInclusionFamilyOn U₀ k₀ t₀
      let S₁ := subsetInclusionFamilyOn U₁ k₁ t₁
      (blockSetInclusionFamilySteps U₀.card k₀ t₀ : ℝ) +
        (blockSetInclusionFamilySteps U₁.card k₁ t₁ : ℝ) +
        ∑ X₀ ∈ S₀, ∑ X₁ ∈ S₁, B.cost (X₀ ∪ X₁) (k - t)

/-- Full prediction-guided MLS algorithm iterating over all sizes `k ∈ {0, ..., n}`
(`main.tex:754`, `alg:noisy-mls`). -/
noncomputable def noisyMlsSubset {n : ℕ} (Φ : SubsetProblem n) {c polyCost : ℝ}
    (B : ExtensionSolver Φ c polyCost) (U₀ U₁ : Finset (Fin n)) (ε : ℝ) :
    Option (Finset (Fin n)) :=
  (List.range (n + 1)).findSome? fun k ↦ noisyMlsFixedSize Φ B k U₀ U₁ ε

/-- Worst-case runtime cost of `noisyMlsSubset` summed across `k ∈ {0, ..., n}`. -/
noncomputable def noisyMlsSubsetCost {n : ℕ} (Φ : SubsetProblem n) {c polyCost : ℝ}
    (B : ExtensionSolver Φ c polyCost) (U₀ U₁ : Finset (Fin n)) (ε : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), noisyMlsFixedSizeCost Φ B k U₀ U₁ ε

/-- Nonnegativity of `noisyMlsFixedSizeCost`. -/
theorem noisyMlsFixedSizeCost_nonneg {n : ℕ} (Φ : SubsetProblem n) {c polyCost : ℝ}
    (hpoly : 0 ≤ polyCost) (B : ExtensionSolver Φ c polyCost)
    (k : ℕ) (U₀ U₁ : Finset (Fin n)) (ε : ℝ) :
    0 ≤ noisyMlsFixedSizeCost Φ B k U₀ U₁ ε := by
  unfold noisyMlsFixedSizeCost
  split_ifs
  · positivity
  · refine Finset.sum_nonneg fun k₁ _ ↦ ?_
    have h1 : 0 ≤ ∑ X₀ ∈ subsetInclusionFamilyOn U₀ (k - k₁)
        (algMlsOptimalT n k c (mlsGamma c) ε -
          algMlsOptimalT1 U₀.card U₁.card (k - k₁) k₁ (algMlsOptimalT n k c (mlsGamma c) ε)),
        ∑ X₁ ∈ subsetInclusionFamilyOn U₁ k₁
          (algMlsOptimalT1 U₀.card U₁.card (k - k₁) k₁ (algMlsOptimalT n k c (mlsGamma c) ε)),
          B.cost (X₀ ∪ X₁) (k - algMlsOptimalT n k c (mlsGamma c) ε) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ B.cost_nonneg _ _
    positivity

/-- Nonnegativity of `noisyMlsSubsetCost`. -/
theorem noisyMlsSubsetCost_nonneg {n : ℕ} (Φ : SubsetProblem n) {c polyCost : ℝ}
    (hpoly : 0 ≤ polyCost) (B : ExtensionSolver Φ c polyCost)
    (U₀ U₁ : Finset (Fin n)) (ε : ℝ) :
    0 ≤ noisyMlsSubsetCost Φ B U₀ U₁ ε :=
  Finset.sum_nonneg fun k _ ↦ noisyMlsFixedSizeCost_nonneg Φ hpoly B k U₀ U₁ ε

/-- Soundness of `noisyMlsFixedSize`: every returned subset is feasible. -/
theorem noisyMlsFixedSize_sound {n : ℕ} {Φ : SubsetProblem n} {c polyCost : ℝ}
    {B : ExtensionSolver Φ c polyCost} {k : ℕ} {U₀ U₁ : Finset (Fin n)} {ε : ℝ}
    {S : Finset (Fin n)} (h : noisyMlsFixedSize Φ B k U₀ U₁ ε = some S) :
    Φ.feasible S := by
  unfold noisyMlsFixedSize at h
  split_ifs at h
  · rw [List.findSome?_eq_some_iff] at h
    rcases h with ⟨_, X, _, _, hX, _⟩
    split_ifs at hX with hfeas
    cases hX
    exact hfeas
  · rw [List.findSome?_eq_some_iff] at h
    rcases h with ⟨_, k₁, _, _, hk₁, _⟩
    rw [List.findSome?_eq_some_iff] at hk₁
    rcases hk₁ with ⟨_, X₀, _, _, hX₀, _⟩
    rw [List.findSome?_eq_some_iff] at hX₀
    rcases hX₀ with ⟨_, X₁, _, _, hX₁, _⟩
    simp only [Option.map_eq_some_iff] at hX₁
    rcases hX₁ with ⟨Y, hY, rfl⟩
    exact (B.sound (X₀ ∪ X₁) _ Y hY).2.2

/-- Soundness of `noisyMlsSubset`: every returned subset is feasible. -/
theorem noisyMlsSubset_sound {n : ℕ} {Φ : SubsetProblem n} {c polyCost : ℝ}
    {B : ExtensionSolver Φ c polyCost} {U₀ U₁ : Finset (Fin n)} {ε : ℝ}
    {S : Finset (Fin n)} (h : noisyMlsSubset Φ B U₀ U₁ ε = some S) :
    Φ.feasible S := by
  simp only [noisyMlsSubset, List.findSome?_eq_some_iff] at h
  rcases h with ⟨_, k, _, _, hk, _⟩
  exact noisyMlsFixedSize_sound hk

/-- Deterministic completeness of `noisyMlsFixedSize` under good partition conditions
(`main.tex:997-1016`). -/
theorem noisyMlsFixedSize_succeeds_of_good_partition {n : ℕ} {Φ : SubsetProblem n}
    {c polyCost : ℝ} {B : ExtensionSolver Φ c polyCost}
    {U₀ U₁ S : Finset (Fin n)} {ε : ℝ}
    (hdisj : Disjoint U₀ U₁) (hunion : U₀ ∪ U₁ = Finset.univ)
    (hS : Φ.feasible S)
    (hgood : ((S.card : ℝ) < mlsGamma c * n ∨ (1 - mlsGamma c) * n < (S.card : ℝ)) ∨
      ((1 / 2 + ε / 2) * (S.card : ℝ) ≤ ((U₁ ∩ S).card : ℝ) ∧
        (1 / 2 + ε / 2) * ((Sᶜ).card : ℝ) ≤ ((U₀ \ S).card : ℝ))) :
    (noisyMlsFixedSize Φ B S.card U₀ U₁ ε).isSome := by
  set k := S.card
  have hkn : k ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ S
  unfold noisyMlsFixedSize
  split_ifs with hfirst
  · exact list_findSome?_isSome_of_mem (x := S)
      (Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩))
      (by simp [hS])
  · have hgood2 : (1 / 2 + ε / 2) * (k : ℝ) ≤ ((U₁ ∩ S).card : ℝ) ∧
        (1 / 2 + ε / 2) * ((Sᶜ).card : ℝ) ≤ ((U₀ \ S).card : ℝ) := by
      rcases hgood with h1 | h2
      · exact absurd h1 hfirst
      · exact h2
    set k₁ := (U₁ ∩ S).card
    set k₀ := k - k₁
    have hk₁_le_k : k₁ ≤ k := Finset.card_le_card Finset.inter_subset_right
    have hk₁_le_U1 : k₁ ≤ U₁.card := Finset.card_le_card Finset.inter_subset_left
    have hU0_inter_card : (U₀ ∩ S).card = k₀ := by
      have hpart : (U₀ ∩ S) ∪ (U₁ ∩ S) = S := by
        rw [← Finset.union_inter_distrib_right, hunion, Finset.univ_inter]
      have hd : Disjoint (U₀ ∩ S) (U₁ ∩ S) :=
        hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
      have hsum : (U₀ ∩ S).card + k₁ = k := by
        rw [← Finset.card_union_of_disjoint hd, hpart]
      omega
    have hU0_ge_k0 : k₀ ≤ U₀.card := by
      rw [← hU0_inter_card]
      exact Finset.card_le_card Finset.inter_subset_left
    have hScompl_card : Sᶜ.card = n - k := by
      have := Finset.card_add_card_compl S
      rw [Fintype.card_fin] at this
      omega
    have hn₁_cond : (U₁.card : ℝ) ≤ (k₁ : ℝ) + ((n - k : ℕ) : ℝ) * (1 / 2 - ε / 2) := by
      have hU1_split : U₁.card = k₁ + (U₁ \ S).card := by
        have := Finset.card_sdiff_add_card_inter U₁ S
        omega
      have hcompl_split : (U₀ \ S).card + (U₁ \ S).card = n - k := by
        have hd : Disjoint (U₀ \ S) (U₁ \ S) :=
          hdisj.mono Finset.sdiff_subset Finset.sdiff_subset
        have hu : (U₀ \ S) ∪ (U₁ \ S) = Sᶜ := by
          ext x
          have hx : x ∈ U₀ ∨ x ∈ U₁ := by
            have : x ∈ U₀ ∪ U₁ := by rw [hunion]; exact Finset.mem_univ x
            exact Finset.mem_union.mp this
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl]
          tauto
        rw [← Finset.card_union_of_disjoint hd, hu, hScompl_card]
      have h1 : ((U₀ \ S).card : ℝ) + ((U₁ \ S).card : ℝ) = ((n - k : ℕ) : ℝ) := by
        exact_mod_cast hcompl_split
      have h2 : (U₁.card : ℝ) = (k₁ : ℝ) + ((U₁ \ S).card : ℝ) := by exact_mod_cast hU1_split
      rw [hScompl_card] at hgood2
      linarith
    have hk₁_valid : k₁ ∈ algMlsValidK1 n k U₁.card ε :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk₁_le_k), hgood2.1, hk₁_le_U1, hn₁_cond⟩
    -- Show `t`, `t₁`, `t₀` are valid and cover `U₀ ∩ S` and `U₁ ∩ S`.
    set γ := mlsGamma c
    set t := algMlsOptimalT n k c γ ε
    have ht_le_k : t ≤ k := by
      have hspec := Classical.choose_spec (Finset.exists_max_image (Finset.range (k + 1))
        (fun s ↦ ((n - s).choose (k - s) : ℝ) * (c * Real.exp (γ ^ 2 * ε ^ 2 / 2)) ^ s)
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩)
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hspec.1)
    have hadm_ne : (admissibleT1 k₀ k₁ t).Nonempty := admissibleT1_nonempty (by omega)
    set t₁ := algMlsOptimalT1 U₀.card U₁.card k₀ k₁ t
    set t₀ := t - t₁
    have ht₁_mem : t₁ ∈ admissibleT1 k₀ k₁ t := by
      have hdef : t₁ = Classical.choose (Finset.exists_min_image (admissibleT1 k₀ k₁ t)
          (fun s ↦ (((U₀.card.choose (t - s) : ℝ) / (k₀.choose (t - s) : ℝ)) *
            ((U₁.card.choose s : ℝ) / (k₁.choose s : ℝ)))) hadm_ne) := by
        simp [t₁, algMlsOptimalT1, hadm_ne]
      rw [hdef]
      exact (Classical.choose_spec (Finset.exists_min_image (admissibleT1 k₀ k₁ t) _ hadm_ne)).1
    have ht₁_le_t : t₁ ≤ t :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ht₁_mem).1)
    have ht₁_le_k1 : t₁ ≤ k₁ := (Finset.mem_filter.mp ht₁_mem).2.1
    have ht₀_le_k0 : t₀ ≤ k₀ := (Finset.mem_filter.mp ht₁_mem).2.2
    have hS0_spec := subsetInclusionFamilyOn_spec U₀ ht₀_le_k0 hU0_ge_k0
    have hS1_spec := subsetInclusionFamilyOn_spec U₁ ht₁_le_k1 hk₁_le_U1
    obtain ⟨X₀, hX₀_mem, hX₀_sub⟩ := hS0_spec.2.1 (U₀ ∩ S) Finset.inter_subset_left hU0_inter_card
    obtain ⟨X₁, hX₁_mem, hX₁_sub⟩ := hS1_spec.2.1 (U₁ ∩ S) Finset.inter_subset_left rfl
    have hX₀_info := hS0_spec.1 X₀ hX₀_mem
    have hX₁_info := hS1_spec.1 X₁ hX₁_mem
    have hX_disj : Disjoint X₀ X₁ := hdisj.mono hX₀_info.1 hX₁_info.1
    have hX_sub_S : X₀ ∪ X₁ ⊆ S :=
      Finset.union_subset (hX₀_sub.trans Finset.inter_subset_right)
        (hX₁_sub.trans Finset.inter_subset_right)
    have hX_card : (X₀ ∪ X₁).card = t := by
      rw [Finset.card_union_of_disjoint hX_disj, hX₀_info.2, hX₁_info.2]
      omega
    obtain ⟨Y, hY, _⟩ := B.succeeds_of_subset (k := k - t) hS hX_sub_S (by omega)
    refine list_findSome?_isSome_of_mem (Finset.mem_toList.mpr hk₁_valid) ?_
    refine list_findSome?_isSome_of_mem (Finset.mem_toList.mpr hX₀_mem) ?_
    exact list_findSome?_isSome_of_mem (Finset.mem_toList.mpr hX₁_mem) (by simp [hY])

/-- Failure probability of `noisyMlsSubset` under pairwise independence (`main.tex:997-1016`):
for `n ≥ 1`, `c > 1`, and a pairwise-independent `NoisyPredictor μ n target ε`,
`μ.real {ω | noisyMlsSubset Φ B (P.predictedZeroSet ω) (P.predictedSet ω) ε = none} ≤
  2 / (ε ^ 2 * mlsGamma c * n)`. -/
theorem noisyMlsSubset_failure_prob_pairwise {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {Φ : SubsetProblem n} {c polyCost : ℝ}
    (hc : 1 < c) (B : ExtensionSolver Φ c polyCost) {target : Finset (Fin n)} {ε : ℝ}
    (P : NoisyPredictor μ n target ε) (hS : Φ.feasible target) (hpw : P.IsPairwiseIndep) :
    μ.real {ω | noisyMlsSubset Φ B (P.predictedZeroSet ω) (P.predictedSet ω) ε = none} ≤
      2 / (ε ^ 2 * mlsGamma c * n) := by
  have hγ_pos := mlsGamma_pos hc
  have hε_pos := P.eps_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hkn : target.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ target
  by_cases hfirst : (target.card : ℝ) < mlsGamma c * n ∨ (1 - mlsGamma c) * n < (target.card : ℝ)
  · -- First part runs deterministically and always finds a solution!
    have hempty :
        {ω | noisyMlsSubset Φ B (P.predictedZeroSet ω) (P.predictedSet ω) ε = none} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hnone
      have hfixed := noisyMlsFixedSize_succeeds_of_good_partition (B := B) (ε := ε)
        (P.predictedZeroSet_disjoint_predictedSet ω) (P.predictedZeroSet_union_predictedSet ω)
        hS (Or.inl hfirst)
      have hsub : (noisyMlsSubset Φ B (P.predictedZeroSet ω) (P.predictedSet ω) ε).isSome :=
        list_findSome?_isSome_of_mem (List.mem_range.mpr (Nat.lt_succ_of_le hkn)) hfixed
      rw [hnone] at hsub
      simp at hsub
    rw [hempty, measureReal_empty]
    positivity
  · push Not at hfirst
    have hk_ge : mlsGamma c * n ≤ (target.card : ℝ) := hfirst.1
    have hnk_ge : mlsGamma c * n ≤ (targetᶜ.card : ℝ) := by
      have hsum : (target.card : ℝ) + (targetᶜ.card : ℝ) = n := by
        exact_mod_cast (by simp [Fintype.card_fin] : target.card + targetᶜ.card = n)
      linarith
    have hk_pos : 0 < target.card := by
      have : (0 : ℝ) < target.card := lt_of_lt_of_le (by positivity) hk_ge
      exact_mod_cast this
    have hnk_pos : 0 < targetᶜ.card := by
      have : (0 : ℝ) < targetᶜ.card := lt_of_lt_of_le (by positivity) hnk_ge
      exact_mod_cast this
    have hsub :
        {ω | noisyMlsSubset Φ B (P.predictedZeroSet ω) (P.predictedSet ω) ε = none} ⊆
          {ω | (∑ i ∈ target, P.correctInd i ω) ≤ (1 / 2 + ε / 2) * target.card} ∪
          {ω | (∑ i ∈ targetᶜ, P.correctInd i ω) ≤ (1 / 2 + ε / 2) * targetᶜ.card} := by
      intro ω hω
      change noisyMlsSubset Φ B (P.predictedZeroSet ω) (P.predictedSet ω) ε = none at hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
      rw [P.sum_correctInd_target ω, P.sum_correctInd_compl ω] at hnot
      have hfixed := noisyMlsFixedSize_succeeds_of_good_partition (B := B)
        (P.predictedZeroSet_disjoint_predictedSet ω) (P.predictedZeroSet_union_predictedSet ω)
        hS (Or.inr ⟨hnot.1.le, hnot.2.le⟩)
      have hsome : (noisyMlsSubset Φ B (P.predictedZeroSet ω) (P.predictedSet ω) ε).isSome :=
        list_findSome?_isSome_of_mem (List.mem_range.mpr (Nat.lt_succ_of_le hkn)) hfixed
      rw [hω] at hsome
      simp at hsome
    have hbd1 := P.prob_sum_correctInd_le_pairwise hpw target hk_pos
    have hbd2 := P.prob_sum_correctInd_le_pairwise hpw targetᶜ hnk_pos
    have h1 : 1 / (ε ^ 2 * target.card) ≤ 1 / (ε ^ 2 * mlsGamma c * n) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have := mul_le_mul_of_nonneg_left hk_ge (sq_nonneg ε)
      linarith
    have h2 : 1 / (ε ^ 2 * targetᶜ.card) ≤ 1 / (ε ^ 2 * mlsGamma c * n) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have := mul_le_mul_of_nonneg_left hnk_ge (sq_nonneg ε)
      linarith
    calc μ.real {ω | noisyMlsSubset Φ B (P.predictedZeroSet ω) (P.predictedSet ω) ε = none}
        ≤ μ.real ({ω | (∑ i ∈ target, P.correctInd i ω) ≤ (1 / 2 + ε / 2) * target.card} ∪
            {ω | (∑ i ∈ targetᶜ, P.correctInd i ω) ≤ (1 / 2 + ε / 2) * targetᶜ.card}) :=
          measureReal_mono hsub
      _ ≤ μ.real {ω | (∑ i ∈ target, P.correctInd i ω) ≤ (1 / 2 + ε / 2) * target.card} +
            μ.real {ω | (∑ i ∈ targetᶜ, P.correctInd i ω) ≤ (1 / 2 + ε / 2) * targetᶜ.card} :=
          measureReal_union_le _ _
      _ ≤ 1 / (ε ^ 2 * target.card) + 1 / (ε ^ 2 * targetᶜ.card) := add_le_add hbd1 hbd2
      _ ≤ 1 / (ε ^ 2 * mlsGamma c * n) + 1 / (ε ^ 2 * mlsGamma c * n) := add_le_add h1 h2
      _ = 2 / (ε ^ 2 * mlsGamma c * n) := by ring

/-- Generalized failure probability of `noisyMlsSubset` under mutual independence with guessed
accuracy `ε'` satisfying `ε' / 2 ≤ ε` (`main.tex:1015`, Section 3). -/
theorem noisyMlsSubset_failure_prob_mutual_general {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {Φ : SubsetProblem n} {c polyCost : ℝ}
    (B : ExtensionSolver Φ c polyCost) {target : Finset (Fin n)} {ε ε' : ℝ}
    (P : NoisyPredictor μ n target ε) (hS : Φ.feasible target) (hind : P.IsMutuallyIndep)
    (hε'2 : ε' / 2 ≤ ε) :
    μ.real {ω | noisyMlsSubset Φ B (P.predictedZeroSet ω) (P.predictedSet ω) ε' = none} ≤
      2 * Real.exp (-2 * (ε - ε' / 2) ^ 2 * mlsGamma c * n) := by
  have hkn : target.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ target
  by_cases hfirst : (target.card : ℝ) < mlsGamma c * n ∨ (1 - mlsGamma c) * n < (target.card : ℝ)
  · have hempty :
        {ω | noisyMlsSubset Φ B (P.predictedZeroSet ω) (P.predictedSet ω) ε' = none} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hnone
      have hfixed := noisyMlsFixedSize_succeeds_of_good_partition (B := B) (ε := ε')
        (P.predictedZeroSet_disjoint_predictedSet ω) (P.predictedZeroSet_union_predictedSet ω)
        hS (Or.inl hfirst)
      have hsub : (noisyMlsSubset Φ B (P.predictedZeroSet ω) (P.predictedSet ω) ε').isSome :=
        list_findSome?_isSome_of_mem (List.mem_range.mpr (Nat.lt_succ_of_le hkn)) hfixed
      rw [hnone] at hsub
      simp at hsub
    rw [hempty, measureReal_empty]
    positivity
  · push Not at hfirst
    have hk_ge : mlsGamma c * n ≤ (target.card : ℝ) := hfirst.1
    have hnk_ge : mlsGamma c * n ≤ (targetᶜ.card : ℝ) := by
      have hsum : (target.card : ℝ) + (targetᶜ.card : ℝ) = n := by
        exact_mod_cast (by simp [Fintype.card_fin] : target.card + targetᶜ.card = n)
      linarith
    have hsub :
        {ω | noisyMlsSubset Φ B (P.predictedZeroSet ω) (P.predictedSet ω) ε' = none} ⊆
          {ω | (∑ i ∈ target, P.correctInd i ω) ≤ (1 / 2 + ε' / 2) * target.card} ∪
          {ω | (∑ i ∈ targetᶜ, P.correctInd i ω) ≤ (1 / 2 + ε' / 2) * targetᶜ.card} := by
      intro ω hω
      change noisyMlsSubset Φ B (P.predictedZeroSet ω) (P.predictedSet ω) ε' = none at hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
      rw [P.sum_correctInd_target ω, P.sum_correctInd_compl ω] at hnot
      have hfixed := noisyMlsFixedSize_succeeds_of_good_partition (B := B)
        (P.predictedZeroSet_disjoint_predictedSet ω) (P.predictedZeroSet_union_predictedSet ω)
        hS (Or.inr ⟨hnot.1.le, hnot.2.le⟩)
      have hsome : (noisyMlsSubset Φ B (P.predictedZeroSet ω) (P.predictedSet ω) ε').isSome :=
        list_findSome?_isSome_of_mem (List.mem_range.mpr (Nat.lt_succ_of_le hkn)) hfixed
      rw [hω] at hsome
      simp at hsome
    have hbd1 := P.prob_sum_correctInd_le_mutual hind target hε'2
    have hbd2 := P.prob_sum_correctInd_le_mutual hind targetᶜ hε'2
    have h1 : Real.exp (-2 * (ε - ε' / 2) ^ 2 * target.card) ≤
        Real.exp (-2 * (ε - ε' / 2) ^ 2 * mlsGamma c * n) := by
      refine Real.exp_le_exp.mpr ?_
      have hnonneg : 0 ≤ 2 * (ε - ε' / 2) ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left hk_ge hnonneg
      linarith
    have h2 : Real.exp (-2 * (ε - ε' / 2) ^ 2 * targetᶜ.card) ≤
        Real.exp (-2 * (ε - ε' / 2) ^ 2 * mlsGamma c * n) := by
      refine Real.exp_le_exp.mpr ?_
      have hnonneg : 0 ≤ 2 * (ε - ε' / 2) ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left hnk_ge hnonneg
      linarith
    calc μ.real {ω | noisyMlsSubset Φ B (P.predictedZeroSet ω) (P.predictedSet ω) ε' = none}
        ≤ μ.real ({ω | (∑ i ∈ target, P.correctInd i ω) ≤ (1 / 2 + ε' / 2) * target.card} ∪
            {ω | (∑ i ∈ targetᶜ, P.correctInd i ω) ≤ (1 / 2 + ε' / 2) * targetᶜ.card}) :=
          measureReal_mono hsub
      _ ≤ μ.real {ω | (∑ i ∈ target, P.correctInd i ω) ≤ (1 / 2 + ε' / 2) * target.card} +
            μ.real {ω | (∑ i ∈ targetᶜ, P.correctInd i ω) ≤ (1 / 2 + ε' / 2) * targetᶜ.card} :=
          measureReal_union_le _ _
      _ ≤ Real.exp (-2 * (ε - ε' / 2) ^ 2 * target.card) +
            Real.exp (-2 * (ε - ε' / 2) ^ 2 * targetᶜ.card) := add_le_add hbd1 hbd2
      _ ≤ Real.exp (-2 * (ε - ε' / 2) ^ 2 * mlsGamma c * n) +
            Real.exp (-2 * (ε - ε' / 2) ^ 2 * mlsGamma c * n) := add_le_add h1 h2
      _ = 2 * Real.exp (-2 * (ε - ε' / 2) ^ 2 * mlsGamma c * n) := by ring

private lemma mls_cost_combine_bound {C0 C1 T Pbase poly : ℝ}
    (hC0 : 1 ≤ C0) (hC1 : 1 ≤ C1) (hT : 1 ≤ T) (hP : 1 ≤ Pbase) (hpoly : 0 ≤ poly) :
    C0 * T + C1 * T + C0 * C1 * (Pbase * poly) ≤
      C0 * C1 * Pbase * (4 * T) * (poly + 1) := by
  have h1 : C0 + C1 ≤ 2 * (C0 * C1) := by nlinarith
  have h2 : C0 * C1 ≤ C0 * C1 * Pbase := le_mul_of_one_le_right (by positivity) hP
  have h3 : (C0 + C1) * T ≤ 2 * (C0 * C1 * Pbase) * T :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h4 : C0 * C1 * (Pbase * poly) ≤ 2 * (C0 * C1 * Pbase) * T * poly := by
    have hT2 : (1 : ℝ) ≤ 2 * T := by linarith
    have hmul := mul_le_mul_of_nonneg_left hT2 (by positivity : 0 ≤ C0 * C1 * Pbase)
    have hmul2 := mul_le_mul_of_nonneg_right hmul hpoly
    linarith
  have hK : 0 ≤ 2 * (C0 * C1 * Pbase) * T := by positivity
  nlinarith

/-- Explicit subexponential cost bound for `noisyMlsFixedSizeCost` valid for ALL `n`, `k ≤ n`,
and any partition `(U₀, U₁)` of `Fin n`. -/
theorem noisyMlsFixedSizeCost_le_subexp {n k : ℕ} (hkn : k ≤ n) (Φ : SubsetProblem n)
    {c polyCost : ℝ} (hc : 1 < c) (hpoly : 0 ≤ polyCost) (B : ExtensionSolver Φ c polyCost)
    {U₀ U₁ : Finset (Fin n)} (hdisj : Disjoint U₀ U₁) (hunion : U₀ ∪ U₁ = Finset.univ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    noisyMlsFixedSizeCost Φ B k U₀ U₁ ε ≤
      (20 / 3 : ℝ) * ((n : ℝ) + 1) ^ 3 * (2 - 1 / c - mlsGainConst c * ε ^ 2) ^ n *
        (2 : ℝ) ^ (2 * subexpSizeExp n + subexpTimeExp n + 2) * (polyCost + 1) := by
  have hγ_pos := mlsGamma_pos hc
  have hγ_le := mlsGamma_le_one_div_twenty hc
  have hbase_gt : (2 : ℝ) ^ shannonBinEntropy (mlsGamma c) <
      2 - 1 / c - mlsGainConst c * ε ^ 2 := by
    have h1 := mls_first_part_bound_for_mls_rate hc hε0.le hε1
    have h2 : 2 - 1 / c - (1 - 1 / c) * ((mlsGamma c) ^ 2 * ε ^ 2 / 4) =
        2 - 1 / c - mlsGainConst c * ε ^ 2 := by
      simp only [mlsGainConst]
      ring
    rwa [h2] at h1
  have hbase_pos : 0 < 2 - 1 / c - mlsGainConst c * ε ^ 2 :=
    lt_trans (Real.rpow_pos_of_pos (by norm_num) _) hbase_gt
  have hsubexp_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * subexpSizeExp n + subexpTimeExp n + 2) :=
    Real.one_le_rpow (by norm_num) (by linarith [subexpSizeExp_nonneg n, subexpTimeExp_nonneg n])
  unfold noisyMlsFixedSizeCost
  split_ifs with hfirst
  · -- First part (exhaustive search over `k`-subsets when `k < γ n` or `k > (1 - γ) n`).
    have hch_le : (n.choose k : ℝ) ≤ (2 - 1 / c - mlsGainConst c * ε ^ 2) ^ n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [Nat.le_zero.mp hkn]
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hH_le : shannonBinEntropy ((k : ℝ) / n) ≤ shannonBinEntropy (mlsGamma c) := by
          rcases hfirst with hlt | hgt
          · have h1 : (k : ℝ) / n ≤ mlsGamma c := (div_le_iff₀ hn_pos).mpr hlt.le
            exact shannonBinEntropy_monoOn ⟨by positivity, by linarith⟩
              ⟨hγ_pos.le, by linarith⟩ h1
          · rw [← shannonBinEntropy_one_sub]
            have h1 : 1 - (k : ℝ) / n ≤ mlsGamma c := by
              have : 1 - mlsGamma c ≤ (k : ℝ) / n := (le_div_iff₀ hn_pos).mpr hgt.le
              linarith
            have h0 : 0 ≤ 1 - (k : ℝ) / n := by
              have : (k : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hkn)
              linarith
            exact shannonBinEntropy_monoOn ⟨h0, by linarith⟩ ⟨hγ_pos.le, by linarith⟩ h1
        calc (n.choose k : ℝ)
            ≤ (2 : ℝ) ^ ((n : ℝ) * shannonBinEntropy ((k : ℝ) / n)) :=
              choose_le_two_rpow_shannonBinEntropy hn hkn
          _ ≤ (2 : ℝ) ^ ((n : ℝ) * shannonBinEntropy (mlsGamma c)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (mul_le_mul_of_nonneg_left hH_le hn_pos.le)
          _ = ((2 : ℝ) ^ shannonBinEntropy (mlsGamma c)) ^ n := by
              rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
          _ ≤ (2 - 1 / c - mlsGainConst c * ε ^ 2) ^ n :=
              pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hbase_gt.le n
    have hfac_ge1 : (1 : ℝ) ≤ (20 / 3 : ℝ) * ((n : ℝ) + 1) ^ 3 := by
      have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 3 :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
    have h1 : (n.choose k : ℝ) ≤ (20 / 3 : ℝ) * ((n : ℝ) + 1) ^ 3 *
        (2 - 1 / c - mlsGainConst c * ε ^ 2) ^ n *
          (2 : ℝ) ^ (2 * subexpSizeExp n + subexpTimeExp n + 2) := by
      calc (n.choose k : ℝ)
          ≤ (2 - 1 / c - mlsGainConst c * ε ^ 2) ^ n := hch_le
        _ ≤ (20 / 3 : ℝ) * ((n : ℝ) + 1) ^ 3 * (2 - 1 / c - mlsGainConst c * ε ^ 2) ^ n :=
            le_mul_of_one_le_left (pow_nonneg hbase_pos.le n) hfac_ge1
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hsubexp_ge1
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · -- Second part (biased MLS using block set-inclusion families + Claim 2).
    push Not at hfirst
    have hnsum : U₀.card + U₁.card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hU0_le : U₀.card ≤ n := by omega
    have hU1_le : U₁.card ≤ n := by omega
    have hterm : ∀ k₁ ∈ algMlsValidK1 n k U₁.card ε,
        let k₀ := k - k₁
        let t := algMlsOptimalT n k c (mlsGamma c) ε
        let t₁ := algMlsOptimalT1 U₀.card U₁.card k₀ k₁ t
        let t₀ := t - t₁
        (blockSetInclusionFamilySteps U₀.card k₀ t₀ : ℝ) +
          (blockSetInclusionFamilySteps U₁.card k₁ t₁ : ℝ) +
          ∑ X₀ ∈ subsetInclusionFamilyOn U₀ k₀ t₀,
            ∑ X₁ ∈ subsetInclusionFamilyOn U₁ k₁ t₁, B.cost (X₀ ∪ X₁) (k - t) ≤
        (20 / 3 : ℝ) * ((n : ℝ) + 1) ^ 2 * (2 - 1 / c - mlsGainConst c * ε ^ 2) ^ n *
          (2 : ℝ) ^ (2 * subexpSizeExp n + subexpTimeExp n + 2) * (polyCost + 1) := by
      intro k₁ hk₁_mem
      have hk₁_info := Finset.mem_filter.mp hk₁_mem
      have hk₁_le_k : k₁ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁_info.1)
      have hk₁_cond := hk₁_info.2.1
      have hk₁_le_U1 := hk₁_info.2.2.1
      have hn₁_cond := hk₁_info.2.2.2
      have hk₀_le_U0 : k - k₁ ≤ U₀.card := by
        have h1 : (U₁.card : ℝ) ≤ (k₁ : ℝ) + ((n - k : ℕ) : ℝ) := by
          have : (1 / 2 - ε / 2 : ℝ) ≤ 1 := by linarith
          nlinarith [Nat.cast_nonneg (α := ℝ) (n - k)]
        have h2 : U₁.card ≤ k₁ + (n - k) := by exact_mod_cast h1
        omega
      obtain ⟨ht_le, ht₁_le, ht₁_k1, ht₀_k0, hclaim2⟩ :=
        algMlsOptimalChoice_bound hc hγ_pos (by linarith) hε0 hε1 hnsum hfirst.2 hk₁_le_k
          hk₁_cond hn₁_cond
      rw [mls_base_eq] at hclaim2
      set k₀ := k - k₁
      set t := algMlsOptimalT n k c (mlsGamma c) ε
      set t₁ := algMlsOptimalT1 U₀.card U₁.card k₀ k₁ t
      set t₀ := t - t₁
      have hS0 := subsetInclusionFamilyOn_spec U₀ ht₀_k0 hk₀_le_U0
      have hS1 := subsetInclusionFamilyOn_spec U₁ ht₁_k1 hk₁_le_U1
      have hblk0 := blockSetInclusionFamily_spec ht₀_k0 hk₀_le_U0
      have hblk1 := blockSetInclusionFamily_spec ht₁_k1 hk₁_le_U1
      have hcard0_ge1 : (1 : ℝ) ≤ ((blockSetInclusionFamily U₀.card k₀ t₀).card : ℝ) := by
        have hne : ((Finset.univ : Finset (Fin U₀.card)).powersetCard k₀).Nonempty := by
          rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
          exact Nat.choose_pos hk₀_le_U0
        obtain ⟨T, hT⟩ := hne
        obtain ⟨X, hX, _⟩ := hblk0.1.exists_subset T (Finset.mem_powersetCard.mp hT).2
        exact_mod_cast Finset.card_pos.mpr ⟨X, hX⟩
      have hcard1_ge1 : (1 : ℝ) ≤ ((blockSetInclusionFamily U₁.card k₁ t₁).card : ℝ) := by
        have hne : ((Finset.univ : Finset (Fin U₁.card)).powersetCard k₁).Nonempty := by
          rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
          exact Nat.choose_pos hk₁_le_U1
        obtain ⟨T, hT⟩ := hne
        obtain ⟨X, hX, _⟩ := hblk1.1.exists_subset T (Finset.mem_powersetCard.mp hT).2
        exact_mod_cast Finset.card_pos.mpr ⟨X, hX⟩
      have hcard0_le : ((blockSetInclusionFamily U₀.card k₀ t₀).card : ℝ) ≤
          ((U₀.card.choose t₀ : ℝ) / (k₀.choose t₀ : ℝ)) * (2 : ℝ) ^ subexpSizeExp n :=
        hblk0.2.1.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (subexpSizeExp_mono hU0_le))
          (by positivity))
      have hcard1_le : ((blockSetInclusionFamily U₁.card k₁ t₁).card : ℝ) ≤
          ((U₁.card.choose t₁ : ℝ) / (k₁.choose t₁ : ℝ)) * (2 : ℝ) ^ subexpSizeExp n :=
        hblk1.2.1.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (subexpSizeExp_mono hU1_le))
          (by positivity))
      have hsteps0 : (blockSetInclusionFamilySteps U₀.card k₀ t₀ : ℝ) ≤
          ((blockSetInclusionFamily U₀.card k₀ t₀).card : ℝ) * (2 : ℝ) ^ subexpTimeExp n :=
        hblk0.2.2.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (subexpTimeExp_mono hU0_le))
          (Nat.cast_nonneg _))
      have hsteps1 : (blockSetInclusionFamilySteps U₁.card k₁ t₁ : ℝ) ≤
          ((blockSetInclusionFamily U₁.card k₁ t₁).card : ℝ) * (2 : ℝ) ^ subexpTimeExp n :=
        hblk1.2.2.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (subexpTimeExp_mono hU1_le))
          (Nat.cast_nonneg _))
      have hprod_calls :
          ∑ X₀ ∈ subsetInclusionFamilyOn U₀ k₀ t₀,
            ∑ X₁ ∈ subsetInclusionFamilyOn U₁ k₁ t₁, B.cost (X₀ ∪ X₁) (k - t) ≤
          ((blockSetInclusionFamily U₀.card k₀ t₀).card : ℝ) *
            ((blockSetInclusionFamily U₁.card k₁ t₁).card : ℝ) * (c ^ (k - t) * polyCost) := by
        have h1 : ∑ X₀ ∈ subsetInclusionFamilyOn U₀ k₀ t₀,
            ∑ X₁ ∈ subsetInclusionFamilyOn U₁ k₁ t₁, B.cost (X₀ ∪ X₁) (k - t) ≤
            ((subsetInclusionFamilyOn U₀ k₀ t₀).card : ℝ) *
              ((subsetInclusionFamilyOn U₁ k₁ t₁).card : ℝ) * (c ^ (k - t) * polyCost) := by
          calc ∑ X₀ ∈ subsetInclusionFamilyOn U₀ k₀ t₀,
                  ∑ X₁ ∈ subsetInclusionFamilyOn U₁ k₁ t₁, B.cost (X₀ ∪ X₁) (k - t)
              ≤ ∑ _X₀ ∈ subsetInclusionFamilyOn U₀ k₀ t₀,
                  ∑ _X₁ ∈ subsetInclusionFamilyOn U₁ k₁ t₁, (c ^ (k - t) * polyCost) :=
                Finset.sum_le_sum fun X₀ _ ↦ Finset.sum_le_sum fun X₁ _ ↦ B.cost_le _ _
            _ = _ := by
                simp only [Finset.sum_const, nsmul_eq_mul]
                ring
        have hc0 : ((subsetInclusionFamilyOn U₀ k₀ t₀).card : ℝ) ≤
            ((blockSetInclusionFamily U₀.card k₀ t₀).card : ℝ) := by exact_mod_cast hS0.2.2
        have hc1 : ((subsetInclusionFamilyOn U₁ k₁ t₁).card : ℝ) ≤
            ((blockSetInclusionFamily U₁.card k₁ t₁).card : ℝ) := by exact_mod_cast hS1.2.2
        have hc_nonneg : 0 ≤ c ^ (k - t) * polyCost := by
          have : 0 < c := by linarith
          positivity
        exact h1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul hc0 hc1 (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hc_nonneg)
      have hc_ge1 : (1 : ℝ) ≤ c ^ (k - t) := one_le_pow₀ hc.le
      have h2t_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ subexpTimeExp n :=
        Real.one_le_rpow (by norm_num) (subexpTimeExp_nonneg n)
      set C0 : ℝ := ((blockSetInclusionFamily U₀.card k₀ t₀).card : ℝ)
      set C1 : ℝ := ((blockSetInclusionFamily U₁.card k₁ t₁).card : ℝ)
      have hsum_step :
          C0 * (2 : ℝ) ^ subexpTimeExp n + C1 * (2 : ℝ) ^ subexpTimeExp n +
            C0 * C1 * (c ^ (k - t) * polyCost) ≤
          C0 * C1 * c ^ (k - t) * (4 * (2 : ℝ) ^ subexpTimeExp n) * (polyCost + 1) :=
        mls_cost_combine_bound hcard0_ge1 hcard1_ge1 h2t_ge1 hc_ge1 hpoly
      have hpow_comb :
          (2 : ℝ) ^ subexpSizeExp n * (2 : ℝ) ^ subexpSizeExp n * (4 * (2 : ℝ) ^ subexpTimeExp n) =
            (2 : ℝ) ^ (2 * subexpSizeExp n + subexpTimeExp n + 2) := by
        have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        rw [h4]
        calc (2 : ℝ) ^ subexpSizeExp n * (2 : ℝ) ^ subexpSizeExp n *
              ((2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ subexpTimeExp n)
            = ((2 : ℝ) ^ subexpSizeExp n * (2 : ℝ) ^ subexpSizeExp n) *
                (2 : ℝ) ^ subexpTimeExp n * (2 : ℝ) ^ (2 : ℝ) := by ring
          _ = (2 : ℝ) ^ (subexpSizeExp n + subexpSizeExp n) *
                (2 : ℝ) ^ subexpTimeExp n * (2 : ℝ) ^ (2 : ℝ) := by
              rw [← Real.rpow_add (by norm_num)]
          _ = (2 : ℝ) ^ (2 * subexpSizeExp n + subexpTimeExp n + 2) := by
              rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
              congr 1
              ring
      have hC01_le : C0 * C1 ≤
          (((U₀.card.choose t₀ : ℝ) / (k₀.choose t₀ : ℝ)) *
            ((U₁.card.choose t₁ : ℝ) / (k₁.choose t₁ : ℝ))) *
            ((2 : ℝ) ^ subexpSizeExp n * (2 : ℝ) ^ subexpSizeExp n) := by
        calc C0 * C1
            ≤ (((U₀.card.choose t₀ : ℝ) / (k₀.choose t₀ : ℝ)) * (2 : ℝ) ^ subexpSizeExp n) *
                (((U₁.card.choose t₁ : ℝ) / (k₁.choose t₁ : ℝ)) * (2 : ℝ) ^ subexpSizeExp n) :=
              mul_le_mul hcard0_le hcard1_le (by positivity) (by positivity)
          _ = _ := by ring
      calc (blockSetInclusionFamilySteps U₀.card k₀ t₀ : ℝ) +
              (blockSetInclusionFamilySteps U₁.card k₁ t₁ : ℝ) +
              ∑ X₀ ∈ subsetInclusionFamilyOn U₀ k₀ t₀,
                ∑ X₁ ∈ subsetInclusionFamilyOn U₁ k₁ t₁, B.cost (X₀ ∪ X₁) (k - t)
          ≤ C0 * (2 : ℝ) ^ subexpTimeExp n + C1 * (2 : ℝ) ^ subexpTimeExp n +
              C0 * C1 * (c ^ (k - t) * polyCost) :=
            add_le_add (add_le_add hsteps0 hsteps1) hprod_calls
        _ ≤ C0 * C1 * c ^ (k - t) * (4 * (2 : ℝ) ^ subexpTimeExp n) * (polyCost + 1) := hsum_step
        _ ≤ (((U₀.card.choose t₀ : ℝ) / (k₀.choose t₀ : ℝ)) *
              ((U₁.card.choose t₁ : ℝ) / (k₁.choose t₁ : ℝ)) * c ^ (k - t)) *
              ((2 : ℝ) ^ subexpSizeExp n * (2 : ℝ) ^ subexpSizeExp n *
                (4 * (2 : ℝ) ^ subexpTimeExp n)) * (polyCost + 1) := by
            have h1 := mul_le_mul_of_nonneg_right hC01_le
              (by positivity : 0 ≤ c ^ (k - t) * (4 * (2 : ℝ) ^ subexpTimeExp n) * (polyCost + 1))
            calc C0 * C1 * c ^ (k - t) * (4 * (2 : ℝ) ^ subexpTimeExp n) * (polyCost + 1)
                = (C0 * C1) * (c ^ (k - t) * (4 * (2 : ℝ) ^ subexpTimeExp n) * (polyCost + 1)) := by
                  ring
              _ ≤ _ := h1
              _ = _ := by ring
        _ = (((U₀.card.choose t₀ : ℝ) / (k₀.choose t₀ : ℝ)) *
              ((U₁.card.choose t₁ : ℝ) / (k₁.choose t₁ : ℝ)) * c ^ (k - t)) *
              (2 : ℝ) ^ (2 * subexpSizeExp n + subexpTimeExp n + 2) * (polyCost + 1) := by
            rw [hpow_comb]
        _ ≤ ((20 / 3 : ℝ) * ((n : ℝ) + 1) ^ 2 * (2 - 1 / c - mlsGainConst c * ε ^ 2) ^ n) *
              (2 : ℝ) ^ (2 * subexpSizeExp n + subexpTimeExp n + 2) * (polyCost + 1) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hclaim2 (by positivity)) (by positivity)
    have hcard_k1 : ((algMlsValidK1 n k U₁.card ε).card : ℝ) ≤ (n : ℝ) + 1 := by
      have h1 : (algMlsValidK1 n k U₁.card ε).card ≤ k + 1 :=
        (Finset.card_filter_le _ _).trans (by simp)
      have h2 : k + 1 ≤ n + 1 := Nat.succ_le_succ hkn
      exact_mod_cast h1.trans h2
    calc ∑ k₁ ∈ algMlsValidK1 n k U₁.card ε, _
        ≤ ∑ _k₁ ∈ algMlsValidK1 n k U₁.card ε,
            (20 / 3 : ℝ) * ((n : ℝ) + 1) ^ 2 * (2 - 1 / c - mlsGainConst c * ε ^ 2) ^ n *
              (2 : ℝ) ^ (2 * subexpSizeExp n + subexpTimeExp n + 2) * (polyCost + 1) :=
          Finset.sum_le_sum hterm
      _ = ((algMlsValidK1 n k U₁.card ε).card : ℝ) *
            ((20 / 3 : ℝ) * ((n : ℝ) + 1) ^ 2 * (2 - 1 / c - mlsGainConst c * ε ^ 2) ^ n *
              (2 : ℝ) ^ (2 * subexpSizeExp n + subexpTimeExp n + 2) * (polyCost + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n : ℝ) + 1) *
            ((20 / 3 : ℝ) * ((n : ℝ) + 1) ^ 2 * (2 - 1 / c - mlsGainConst c * ε ^ 2) ^ n *
              (2 : ℝ) ^ (2 * subexpSizeExp n + subexpTimeExp n + 2) * (polyCost + 1)) :=
          mul_le_mul_of_nonneg_right hcard_k1 (by positivity)
      _ = (20 / 3 : ℝ) * ((n : ℝ) + 1) ^ 3 * (2 - 1 / c - mlsGainConst c * ε ^ 2) ^ n *
            (2 : ℝ) ^ (2 * subexpSizeExp n + subexpTimeExp n + 2) * (polyCost + 1) := by ring

/-- Explicit subexponential cost bound for `noisyMlsSubsetCost` summed over `k ∈ {0, ..., n}`. -/
theorem noisyMlsSubsetCost_le_subexp {n : ℕ} (Φ : SubsetProblem n) {c polyCost : ℝ}
    (hc : 1 < c) (hpoly : 0 ≤ polyCost) (B : ExtensionSolver Φ c polyCost)
    {U₀ U₁ : Finset (Fin n)} (hdisj : Disjoint U₀ U₁) (hunion : U₀ ∪ U₁ = Finset.univ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    noisyMlsSubsetCost Φ B U₀ U₁ ε ≤
      (20 / 3 : ℝ) * ((n : ℝ) + 1) ^ 4 * (2 - 1 / c - mlsGainConst c * ε ^ 2) ^ n *
        (2 : ℝ) ^ (2 * subexpSizeExp n + subexpTimeExp n + 2) * (polyCost + 1) := by
  calc noisyMlsSubsetCost Φ B U₀ U₁ ε
      ≤ ∑ _k ∈ Finset.range (n + 1),
          (20 / 3 : ℝ) * ((n : ℝ) + 1) ^ 3 * (2 - 1 / c - mlsGainConst c * ε ^ 2) ^ n *
            (2 : ℝ) ^ (2 * subexpSizeExp n + subexpTimeExp n + 2) * (polyCost + 1) :=
        Finset.sum_le_sum fun k hk ↦
          noisyMlsFixedSizeCost_le_subexp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
            Φ hc hpoly B hdisj hunion hε0 hε1
    _ = ((n : ℝ) + 1) *
          ((20 / 3 : ℝ) * ((n : ℝ) + 1) ^ 3 * (2 - 1 / c - mlsGainConst c * ε ^ 2) ^ n *
            (2 : ℝ) ^ (2 * subexpSizeExp n + subexpTimeExp n + 2) * (polyCost + 1)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        rfl
    _ = (20 / 3 : ℝ) * ((n : ℝ) + 1) ^ 4 * (2 - 1 / c - mlsGainConst c * ε ^ 2) ^ n *
          (2 : ℝ) ^ (2 * subexpSizeExp n + subexpTimeExp n + 2) * (polyCost + 1) := by ring

/-- Absorbing the `2^{o(n)}` factor into a constant prefactor `C(c, ε)` when shaving half the
gain `(mlsGainConst c / 2) * ε^2`: for every `c > 1` and `ε ∈ (0, 1/2]`, there exists `C > 0`
such that for all `n : ℕ`,
`(2 - 1/c - mlsGainConst c * ε^2)^n * 2^(2 * subexpSizeExp n + subexpTimeExp n + 2) ≤
  C * (2 - 1/c - (mlsGainConst c / 2) * ε^2)^n`. -/
theorem exists_subexp_absorption_const {c ε : ℝ} (hc : 1 < c) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ C > 0, ∀ n : ℕ,
      (2 - 1 / c - mlsGainConst c * ε ^ 2) ^ n *
          (2 : ℝ) ^ (2 * subexpSizeExp n + subexpTimeExp n + 2) ≤
        C * (2 - 1 / c - (mlsGainConst c / 2) * ε ^ 2) ^ n := by
  set α₁ : ℝ := 2 - 1 / c - mlsGainConst c * ε ^ 2
  set α₂ : ℝ := 2 - 1 / c - (mlsGainConst c / 2) * ε ^ 2
  have hgain : 0 < mlsGainConst c := mlsGainConst_pos hc
  have hα₁_pos : 0 < α₁ := by
    have hgt := mls_first_part_bound_for_mls_rate hc hε0.le hε1
    have : 0 < (2 : ℝ) ^ shannonBinEntropy (mlsGamma c) := Real.rpow_pos_of_pos (by norm_num) _
    have heq := mls_base_eq c ε
    simp only [α₁]
    linarith
  have hα₁_lt : α₁ < α₂ := by
    simp only [α₁, α₂]
    nlinarith [sq_pos_of_pos hε0]
  have hα₂_pos : 0 < α₂ := hα₁_pos.trans hα₁_lt
  have hratio_gt1 : 1 < α₂ / α₁ := (one_lt_div hα₁_pos).mpr hα₁_lt
  have hlog_pos : 0 < Real.logb 2 (α₂ / α₁) := Real.logb_pos (by norm_num) hratio_gt1
  -- `(2 * subexpSizeExp n + subexpTimeExp n + 2) / n → 0` as `n → ∞`.
  have htend : Filter.Tendsto
      (fun n : ℕ ↦ (2 * subexpSizeExp n + subexpTimeExp n + 2) / (n : ℝ))
      Filter.atTop (nhds 0) := by
    have h1 :
        Filter.Tendsto (fun n : ℕ ↦ 2 * (subexpSizeExp n / (n : ℝ))) Filter.atTop (nhds 0) := by
      simpa using subexpSizeExp_div_tendsto_zero.const_mul 2
    have h2 : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsum := (h1.add subexpTimeExp_div_tendsto_zero).add h2
    simp only [add_zero] at hsum
    refine hsum.congr fun n ↦ ?_
    ring
  have hev := htend.eventually (gt_mem_nhds hlog_pos)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  let f : ℕ → ℝ := fun n ↦
    (α₁ / α₂) ^ n * (2 : ℝ) ^ (2 * subexpSizeExp n + subexpTimeExp n + 2)
  have hne : (Finset.range (N₀ + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N₀)⟩
  obtain ⟨m, _, hm_max⟩ := Finset.exists_max_image (Finset.range (N₀ + 1)) f hne
  refine ⟨max 1 (f m), lt_of_lt_of_le one_pos (le_max_left _ _), fun n ↦ ?_⟩
  have hfn_le : f n ≤ max 1 (f m) := by
    by_cases hn : n ≤ N₀
    · exact (hm_max n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_max_right _ _)
    · push Not at hn
      have hn_ge : N₀ ≤ n := hn.le
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hdiv_lt : (2 * subexpSizeExp n + subexpTimeExp n + 2) / (n : ℝ) <
          Real.logb 2 (α₂ / α₁) := hN₀ n hn_ge
      have hexp_lt : 2 * subexpSizeExp n + subexpTimeExp n + 2 <
          (n : ℝ) * Real.logb 2 (α₂ / α₁) := by
        have := (div_lt_iff₀ hn_pos).mp hdiv_lt
        linarith
      have hpow_le : (2 : ℝ) ^ (2 * subexpSizeExp n + subexpTimeExp n + 2) ≤ (α₂ / α₁) ^ n := by
        calc (2 : ℝ) ^ (2 * subexpSizeExp n + subexpTimeExp n + 2)
            ≤ (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (α₂ / α₁)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_lt.le
          _ = ((2 : ℝ) ^ Real.logb 2 (α₂ / α₁)) ^ n := by
              rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
          _ = (α₂ / α₁) ^ n := by
              rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
      have hfn1 : f n ≤ 1 := by
        simp only [f]
        calc (α₁ / α₂) ^ n * (2 : ℝ) ^ (2 * subexpSizeExp n + subexpTimeExp n + 2)
            ≤ (α₁ / α₂) ^ n * (α₂ / α₁) ^ n :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ = ((α₁ / α₂) * (α₂ / α₁)) ^ n := (mul_pow _ _ n).symm
          _ = 1 := by
              have : (α₁ / α₂) * (α₂ / α₁) = 1 := by field_simp [hα₁_pos.ne', hα₂_pos.ne']
              rw [this, one_pow]
      exact hfn1.trans (le_max_left _ _)
  have hmul := mul_le_mul_of_nonneg_right hfn_le (pow_nonneg hα₂_pos.le n)
  have hlhs_eq : f n * α₂ ^ n =
      α₁ ^ n * (2 : ℝ) ^ (2 * subexpSizeExp n + subexpTimeExp n + 2) := by
    simp only [f, div_pow]
    field_simp [hα₂_pos.ne']
  linarith

/-- **Theorem 2 (Prediction-Guided Monotone Local Search)** (`thm:noisy-mls`, `main.tex:778-780`):
For every `c > 1` and `ε ∈ (0, 1/2]`, there exists a constant `C > 0` (independent of `n`, `Φ`,
and `B`) such that for every `n ≥ 1`, every $\Phi$-`Subset` problem `Φ` on `Fin n`, every
`c^k * polyCost`-time $\Phi$-`Extension` solver `B` (`polyCost ≥ 0`), and every noisy predictor
`P` for a feasible `target` with accuracy `1/2 + ε`:
1. `noisyMlsSubset` is sound (every returned subset is feasible);
2. its worst-case runtime cost is at most
   `C * (n + 1)^4 * (2 - 1/c - (mlsGainConst c / 2) * ε^2)^n * (polyCost + 1)`
   (with explicit `mlsGainConst c > 0` depending only on `c`, i.e.,
   `(2 - 1/c - Ω_c(ε^2))^n * poly(n)`);
3. under pairwise independence it fails with probability at most `2 / (ε^2 * mlsGamma c * n)`; and
4. under mutual independence it fails with probability at most
   `2 * exp(-ε^2 * mlsGamma c * n / 2)`. -/
theorem thm_noisy_mls {c ε : ℝ} (hc : 1 < c) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ C > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {n : ℕ} (_hn : 0 < n) (Φ : SubsetProblem n) {polyCost : ℝ} (_hpoly : 0 ≤ polyCost)
      (B : ExtensionSolver Φ c polyCost) {target : Finset (Fin n)}
      (P : NoisyPredictor μ n target ε) (_hS : Φ.feasible target),
      (∀ ω S, noisyMlsSubset Φ B (P.predictedZeroSet ω) (P.predictedSet ω) ε = some S →
        Φ.feasible S) ∧
      (∀ ω, noisyMlsSubsetCost Φ B (P.predictedZeroSet ω) (P.predictedSet ω) ε ≤
        C * ((n : ℝ) + 1) ^ 4 * (2 - 1 / c - (mlsGainConst c / 2) * ε ^ 2) ^ n *
          (polyCost + 1)) ∧
      (P.IsPairwiseIndep →
        μ.real {ω | noisyMlsSubset Φ B (P.predictedZeroSet ω) (P.predictedSet ω) ε = none} ≤
          2 / (ε ^ 2 * mlsGamma c * n)) ∧
      (P.IsMutuallyIndep →
        μ.real {ω | noisyMlsSubset Φ B (P.predictedZeroSet ω) (P.predictedSet ω) ε = none} ≤
          2 * Real.exp (-(ε ^ 2) * mlsGamma c * n / 2)) := by
  obtain ⟨C0, hC0_pos, hC0⟩ := exists_subexp_absorption_const hc hε0 hε1
  refine ⟨(20 / 3 : ℝ) * C0, by positivity, ?_⟩
  intro Ω _ μ _ n hn Φ polyCost hpoly B target P hS
  refine ⟨fun _ _ h ↦ noisyMlsSubset_sound h, ?_, ?_, ?_⟩
  · intro ω
    have hcost := noisyMlsSubsetCost_le_subexp Φ hc hpoly B
      (P.predictedZeroSet_disjoint_predictedSet ω)
      (P.predictedZeroSet_union_predictedSet ω) hε0 hε1
    have habs := hC0 n
    have hstep := mul_le_mul_of_nonneg_left habs
      (by positivity : 0 ≤ (20 / 3 : ℝ) * ((n : ℝ) + 1) ^ 4)
    have hstep2 := mul_le_mul_of_nonneg_right hstep (by positivity : 0 ≤ polyCost + 1)
    linarith
  · exact noisyMlsSubset_failure_prob_pairwise hn hc B P hS
  · intro hind
    have h := noisyMlsSubset_failure_prob_mutual_general (ε' := ε) B P hS hind (by linarith)
    convert h using 3
    ring

end NoisyMLS

end Papers.arxiv_2606_18807
