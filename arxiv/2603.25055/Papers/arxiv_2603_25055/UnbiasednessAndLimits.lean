module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Stepanov, "Kendall Correlation
   Coefficient for non-Identically Distributed Variables", arXiv:2603.25055,
   https://arxiv.org/abs/2603.25055v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25055.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.Sequences

/-!
# Unbiasedness and Asymptotic Limit Properties of Non-Identical Kendall Tau

This module formalizes Theorems 2.1 and 2.2 of Section 2 of Alexei Stepanov, *"Kendall Correlation
Coefficient for non-Identically Distributed Variables"* (`arXiv:2603.25055v1`), together with
formalized errata repairs and explicit counterexamples to the unconditioned range and full-sequence
convergence claims in Theorem 2.2.

## Main declarations

* `Papers.arxiv_2603_25055.orderStatConcordanceSet`,
  `Papers.arxiv_2603_25055.rawConcordanceSet`: the order-statistic concordance events
  `B^{(n)}_{j,i} = {X_{j,n} ≤ X_{i,n}, Y_{j,n} ≤ Y_{i,n}}` and raw pairwise concordance events
  `A^{(n)}_{k,m} = {X_m ≤ X_k, Y_m ≤ Y_k}`.
* `Papers.arxiv_2603_25055.union_orderStatConcordanceSet_eq`,
  `Papers.arxiv_2603_25055.union_orderStatConcordanceSet_two`,
  `Papers.arxiv_2603_25055.union_orderStatConcordanceSet_three`,
  `Papers.arxiv_2603_25055.sum_concomitantConcordanceInd_eq_of_injective`: exact set-union
  and indicator-sum identities on tie-free first coordinates (`Function.Injective x`), including
  the explicit `n = 2` and `n = 3` cases.
* `Papers.arxiv_2603_25055.integral_concomitantConcordanceInd_sum_eq`,
  `Papers.arxiv_2603_25055.integral_rankKendallTau_eq_nonIdenticalKendallTau`: **Theorem 2.1**,
  proving `E[\tilde{τ}_n] = τ_n` for independent observations with atom-free `X`-marginals.
* `Papers.arxiv_2603_25055.nonIdenticalKendallTau_mem_Icc`,
  `Papers.arxiv_2603_25055.nonIdenticalKendallTauOfLaws_mem_Icc`,
  `Papers.arxiv_2603_25055.nonIdenticalKendallTauOfLaws_succ_sub_eq`,
  `Papers.arxiv_2603_25055.abs_nonIdenticalKendallTauOfLaws_succ_sub_le`,
  `Papers.arxiv_2603_25055.tendsto_nonIdenticalKendallTauOfLaws_add_sub`,
  `Papers.arxiv_2603_25055.exists_subseq_tendsto_nonIdenticalKendallTauOfLaws`: **Theorem 2.2**
  bounds `τ_n ∈ [-1, 1]`, successive-difference decay `|τ_{n+1} - τ_n| ≤ 8 / (n + 1)`, fixed-lag
  decay `|τ_{n+k} - τ_n| → 0`, and subsequential convergence in `[-1, 1]`.
* `Papers.arxiv_2603_25055.exists_nonIdenticalKendallTau_eq_neg_one`,
  `Papers.arxiv_2603_25055.exists_nonIdenticalKendallTauOfLaws_not_tendsto`: explicit
  counterexamples showing `τ_n` can equal `-1 ∉ [0, 1]` and that `|τ_{n+k} - τ_n| → 0` for fixed
  `k` does not imply full-sequence convergence of `τ_n`.

## Source correspondence

* Section 2, Theorem 2.1 (`Kendall_non-Identically_Distributed.tex`, lines 150–223):
  `orderStatConcordanceSet`, `rawConcordanceSet`, `union_orderStatConcordanceSet_two`,
  `union_orderStatConcordanceSet_three`, `union_orderStatConcordanceSet_eq`,
  `sum_concomitantConcordanceInd_eq_of_injective`, `integral_concomitantConcordanceInd_sum_eq`,
  `integral_rankKendallTau_eq_nonIdenticalKendallTau`.
* Section 2, Theorem 2.2 (`Kendall_non-Identically_Distributed.tex`, lines 225–242):
  `nonIdenticalKendallTau_mem_Icc`, `nonIdenticalKendallTauOfLaws_mem_Icc`,
  `nonIdenticalKendallTauOfLaws_succ_sub_eq`, `abs_nonIdenticalKendallTauOfLaws_succ_sub_le`,
  `tendsto_nonIdenticalKendallTauOfLaws_add_sub`,
  `exists_subseq_tendsto_nonIdenticalKendallTauOfLaws`.

## Formalization Notes

* **Range `[-1, 1]` vs `[0, 1]` (lines 141 & 225–227)**: The paper asserts `τ_n → τ ∈ [0, 1]`,
  whereas Kendall's correlation coefficient ranges over `[-1, 1]`. Counterexample
  `exists_nonIdenticalKendallTau_eq_neg_one` constructs i.i.d. continuous pairs
  `(X_i, Y_i) = (U_i, 1 - U_i)` with `U_i ~ Uniform(0, 1)` for which `τ_n = -1 ∉ [0, 1]`.
* **Fixed-lag Cauchy property vs full convergence (lines 225–241)**: The proof of Theorem 2.2
  establishes `|τ_{n+k} - τ_n| → 0` as `n → ∞` for each fixed `k ≥ 1`, which is not the Cauchy
  criterion `sup_{k ≥ 1} |τ_{n+k} - τ_n| → 0`. Counterexample
  `exists_nonIdenticalKendallTauOfLaws_not_tendsto` constructs a sequence of absolutely continuous
  Farlie–Gumbel–Morgenstern laws whose parameters alternate between `+1` and `-1` on geometrically
  growing blocks `[4^m, 4^{m+1})`, so `τ_n` oscillates infinitely often between `≥ 1/9` and
  `≤ -1/9` while compactness yields convergent subsequences in `[-1, 1]`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology Interval

namespace Papers.arxiv_2603_25055

/-! ### 1. Concordance Partition Events and Theorem 2.1 -/

/-- The order-statistic concordance event `B^{(n)}_{j,i} = {X_{j,n} ≤ X_{i,n}, Y_{j,n} ≤ Y_{i,n}}`
from Section 2 of `arXiv:2603.25055v1`. -/
@[expose] def orderStatConcordanceSet {n : ℕ} (j i : Fin n) : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {p | TauCeti.orderStatistic j p.1 ≤ TauCeti.orderStatistic i p.1 ∧
    concomitant p.1 p.2 j ≤ concomitant p.1 p.2 i}

/-- Definitional unfolding of `orderStatConcordanceSet`. -/
theorem orderStatConcordanceSet_def {n : ℕ} (j i : Fin n) :
    orderStatConcordanceSet j i =
      {p | TauCeti.orderStatistic j p.1 ≤ TauCeti.orderStatistic i p.1 ∧
        concomitant p.1 p.2 j ≤ concomitant p.1 p.2 i} := rfl

/-- Membership characterization for `orderStatConcordanceSet`. -/
@[simp]
theorem mem_orderStatConcordanceSet {n : ℕ} (j i : Fin n) (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    p ∈ orderStatConcordanceSet j i ↔
      TauCeti.orderStatistic j p.1 ≤ TauCeti.orderStatistic i p.1 ∧
        concomitant p.1 p.2 j ≤ concomitant p.1 p.2 i := Iff.rfl

/-- Borel measurability of `orderStatConcordanceSet j i`. -/
theorem measurableSet_orderStatConcordanceSet {n : ℕ} (j i : Fin n) :
    MeasurableSet (orderStatConcordanceSet j i) :=
  (measurableSet_le ((TauCeti.measurable_orderStatistic j).comp measurable_fst)
    ((TauCeti.measurable_orderStatistic i).comp measurable_fst)).inter
    (measurableSet_le (measurable_concomitant j) (measurable_concomitant i))

/-- The raw pairwise concordance event `A^{(n)}_{k,m} = {X_m ≤ X_k, Y_m ≤ Y_k}` from Section 2
of `arXiv:2603.25055v1`. -/
@[expose] def rawConcordanceSet {n : ℕ} (k m : Fin n) : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {p | p.1 m ≤ p.1 k ∧ p.2 m ≤ p.2 k}

/-- Definitional unfolding of `rawConcordanceSet`. -/
theorem rawConcordanceSet_def {n : ℕ} (k m : Fin n) :
    rawConcordanceSet k m = {p | p.1 m ≤ p.1 k ∧ p.2 m ≤ p.2 k} := rfl

/-- Membership characterization for `rawConcordanceSet`. -/
@[simp]
theorem mem_rawConcordanceSet {n : ℕ} (k m : Fin n) (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    p ∈ rawConcordanceSet k m ↔ p.1 m ≤ p.1 k ∧ p.2 m ≤ p.2 k := Iff.rfl

/-- Borel measurability of `rawConcordanceSet k m`. -/
theorem measurableSet_rawConcordanceSet {n : ℕ} (k m : Fin n) :
    MeasurableSet (rawConcordanceSet k m) :=
  (measurableSet_le ((measurable_pi_apply m).comp measurable_fst)
    ((measurable_pi_apply k).comp measurable_fst)).inter
    (measurableSet_le ((measurable_pi_apply m).comp measurable_snd)
      ((measurable_pi_apply k).comp measurable_snd))

/-- Pointwise correspondence between order-statistic concordance `orderStatConcordanceSet j i` and
raw concordance `rawConcordanceSet (Tuple.sort x i) (Tuple.sort x j)` for `j < i`. -/
theorem mem_orderStatConcordanceSet_iff_mem_rawConcordanceSet {n : ℕ}
    {x y : Fin n → ℝ} {j i : Fin n} (hji : j < i) :
    (x, y) ∈ orderStatConcordanceSet j i ↔
      (x, y) ∈ rawConcordanceSet (Tuple.sort x i) (Tuple.sort x j) := by
  have hx : x (Tuple.sort x j) ≤ x (Tuple.sort x i) := Tuple.monotone_sort x hji.le
  simp only [mem_orderStatConcordanceSet, mem_rawConcordanceSet,
    TauCeti.orderStatistic_def, concomitant_def, hx, true_and]

/-- Fiberwise union identity between `⋃_{j < i} B^{(n)}_{j,i}` and `⋃_{m ≠ k} A^{(n)}_{k,m}`
whenever `p.1` has distinct entries (`Function.Injective p.1`). -/
theorem mem_iUnion_orderStatConcordanceSet_iff {n : ℕ} {p : (Fin n → ℝ) × (Fin n → ℝ)}
    (hx : Function.Injective p.1) :
    (p ∈ ⋃ (i : Fin n) (j ∈ Finset.Iio i), orderStatConcordanceSet j i) ↔
      (p ∈ ⋃ (k : Fin n) (m ∈ Finset.univ.erase k), rawConcordanceSet k m) := by
  simp only [mem_iUnion, Finset.mem_Iio, Finset.mem_erase, Finset.mem_univ, and_true, exists_prop]
  let σ := Tuple.sort p.1
  have hmono : StrictMono (p.1 ∘ σ) :=
    (Tuple.monotone_sort p.1).strictMono_of_injective (hx.comp σ.injective)
  constructor
  · rintro ⟨i, j, hji, hp⟩
    refine ⟨σ i, σ j, σ.injective.ne hji.ne, ?_⟩
    exact (mem_orderStatConcordanceSet_iff_mem_rawConcordanceSet hji).mp hp
  · rintro ⟨k, m, hmk, hp⟩
    have hp' : p.1 (σ (σ.symm m)) ≤ p.1 (σ (σ.symm k)) ∧
        p.2 (σ (σ.symm m)) ≤ p.2 (σ (σ.symm k)) := by
      simpa [σ] using hp
    have hne : σ.symm m ≠ σ.symm k := σ.symm.injective.ne hmk
    have hlt_val : (p.1 ∘ σ) (σ.symm m) < (p.1 ∘ σ) (σ.symm k) :=
      lt_of_le_of_ne hp'.1 ((hx.comp σ.injective).ne hne)
    have hji : σ.symm m < σ.symm k := hmono.lt_iff_lt.mp hlt_val
    refine ⟨σ.symm k, σ.symm m, hji, ?_⟩
    rw [mem_orderStatConcordanceSet_iff_mem_rawConcordanceSet hji]
    simpa [σ] using hp

/-- General set-union identity (line 217 of `arXiv:2603.25055v1`) restricted to tie-free first
coordinates `{p | Function.Injective p.1}`:
`⋃_{j < i} B^{(n)}_{j,i} = ⋃_{m ≠ k} A^{(n)}_{k,m}`. -/
theorem union_orderStatConcordanceSet_eq (n : ℕ) :
    {p : (Fin n → ℝ) × (Fin n → ℝ) | Function.Injective p.1} ∩
      (⋃ (i : Fin n) (j ∈ Finset.Iio i), orderStatConcordanceSet j i) =
    {p : (Fin n → ℝ) × (Fin n → ℝ) | Function.Injective p.1} ∩
      (⋃ (k : Fin n) (m ∈ Finset.univ.erase k), rawConcordanceSet k m) := by
  ext p
  simp only [mem_inter_iff, Set.mem_ofPred_eq]
  exact and_congr_right fun hx ↦ mem_iUnion_orderStatConcordanceSet_iff hx

/-- Explicit `n = 2` partition identity (line 162 of `arXiv:2603.25055v1`):
`B^{(2)}_{1,2} = A^{(2)}_{2,1} ∪ A^{(2)}_{1,2}` on tie-free first coordinates. -/
theorem union_orderStatConcordanceSet_two :
    {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) | Function.Injective p.1} ∩
      orderStatConcordanceSet (0 : Fin 2) 1 =
    {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) | Function.Injective p.1} ∩
      (rawConcordanceSet (1 : Fin 2) 0 ∪ rawConcordanceSet (0 : Fin 2) 1) := by
  have h := union_orderStatConcordanceSet_eq 2
  have hlhs : (⋃ (i : Fin 2) (j ∈ Finset.Iio i), orderStatConcordanceSet j i) =
      orderStatConcordanceSet (0 : Fin 2) 1 := by
    ext p
    simp only [mem_iUnion, Finset.mem_Iio, exists_prop]
    constructor
    · rintro ⟨i, j, hji, hp⟩
      fin_cases i
      · fin_cases j <;> simp at hji
      · fin_cases j
        · exact hp
        · simp at hji
    · intro hp
      exact ⟨1, 0, by decide, hp⟩
  have hrhs : (⋃ (k : Fin 2) (m ∈ Finset.univ.erase k), rawConcordanceSet k m) =
      rawConcordanceSet (1 : Fin 2) 0 ∪ rawConcordanceSet (0 : Fin 2) 1 := by
    ext p
    simp only [mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true, exists_prop, mem_union]
    constructor
    · rintro ⟨k, m, hmk, hp⟩
      fin_cases k
      · fin_cases m
        · simp at hmk
        · exact Or.inr hp
      · fin_cases m
        · exact Or.inl hp
        · simp at hmk
    · rintro (hp | hp)
      · exact ⟨1, 0, by decide, hp⟩
      · exact ⟨0, 1, by decide, hp⟩
  rw [hlhs, hrhs] at h
  exact h

/-- Explicit `n = 3` partition identity (line 204 of `arXiv:2603.25055v1`):
`B^{(3)}_{1,2} ∪ B^{(3)}_{1,3} ∪ B^{(3)}_{2,3} =
 A^{(3)}_{1,2} ∪ A^{(3)}_{1,3} ∪ A^{(3)}_{2,3} ∪ A^{(3)}_{2,1} ∪ A^{(3)}_{3,1} ∪ A^{(3)}_{3,2}`
on tie-free first coordinates. -/
theorem union_orderStatConcordanceSet_three :
    {p : (Fin 3 → ℝ) × (Fin 3 → ℝ) | Function.Injective p.1} ∩
      (orderStatConcordanceSet (0 : Fin 3) 1 ∪
        orderStatConcordanceSet (0 : Fin 3) 2 ∪
        orderStatConcordanceSet (1 : Fin 3) 2) =
    {p : (Fin 3 → ℝ) × (Fin 3 → ℝ) | Function.Injective p.1} ∩
      (rawConcordanceSet (0 : Fin 3) 1 ∪ rawConcordanceSet (0 : Fin 3) 2 ∪
        rawConcordanceSet (1 : Fin 3) 2 ∪ rawConcordanceSet (1 : Fin 3) 0 ∪
        rawConcordanceSet (2 : Fin 3) 0 ∪ rawConcordanceSet (2 : Fin 3) 1) := by
  have h := union_orderStatConcordanceSet_eq 3
  have hlhs : (⋃ (i : Fin 3) (j ∈ Finset.Iio i), orderStatConcordanceSet j i) =
      orderStatConcordanceSet (0 : Fin 3) 1 ∪
        orderStatConcordanceSet (0 : Fin 3) 2 ∪
        orderStatConcordanceSet (1 : Fin 3) 2 := by
    ext p
    simp only [mem_iUnion, Finset.mem_Iio, exists_prop, mem_union]
    constructor
    · rintro ⟨i, j, hji, hp⟩
      fin_cases i <;> fin_cases j <;> simp at hji <;> tauto
    · rintro ((hp | hp) | hp)
      · exact ⟨1, 0, by decide, hp⟩
      · exact ⟨2, 0, by decide, hp⟩
      · exact ⟨2, 1, by decide, hp⟩
  have hrhs : (⋃ (k : Fin 3) (m ∈ Finset.univ.erase k), rawConcordanceSet k m) =
      rawConcordanceSet (0 : Fin 3) 1 ∪ rawConcordanceSet (0 : Fin 3) 2 ∪
        rawConcordanceSet (1 : Fin 3) 2 ∪ rawConcordanceSet (1 : Fin 3) 0 ∪
        rawConcordanceSet (2 : Fin 3) 0 ∪ rawConcordanceSet (2 : Fin 3) 1 := by
    ext p
    simp only [mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true, exists_prop, mem_union]
    constructor
    · rintro ⟨k, m, hmk, hp⟩
      fin_cases k <;> fin_cases m <;> simp at hmk <;> tauto
    · rintro (((((hp | hp) | hp) | hp) | hp) | hp)
      · exact ⟨0, 1, by decide, hp⟩
      · exact ⟨0, 2, by decide, hp⟩
      · exact ⟨1, 2, by decide, hp⟩
      · exact ⟨1, 0, by decide, hp⟩
      · exact ⟨2, 0, by decide, hp⟩
      · exact ⟨2, 1, by decide, hp⟩
  rw [hlhs, hrhs] at h
  exact h

/-- Pointwise sum identity on tie-free first coordinates (`Function.Injective x`):
`∑_{j < i} I_{ji} = ∑_{k} ∑_{m ≠ k} 1_{x_m ≤ x_k, y_m ≤ y_k}`. -/
theorem sum_concomitantConcordanceInd_eq_of_injective {n : ℕ} {x y : Fin n → ℝ}
    (hx : Function.Injective x) :
    (∑ i : Fin n, ∑ j ∈ Finset.Iio i, concomitantConcordanceInd x y j i) =
      ∑ k : Fin n, ∑ m ∈ Finset.univ.erase k,
        if x m ≤ x k ∧ y m ≤ y k then (1 : ℝ) else 0 := by
  let σ := Tuple.sort x
  have hmono : StrictMono (x ∘ σ) :=
    (Tuple.monotone_sort x).strictMono_of_injective (hx.comp σ.injective)
  have hlhs :
      (∑ i : Fin n, ∑ j ∈ Finset.Iio i, concomitantConcordanceInd x y j i) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        if x (σ p.1) ≤ x (σ p.2) ∧ y (σ p.1) ≤ y (σ p.2) then (1 : ℝ) else 0 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun j : Fin n ↦ j < i) = Finset.Iio i := by
      ext j
      simp
    rw [hfilt]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j < i := Finset.mem_Iio.mp hj
    have hxle : x (σ j) ≤ x (σ i) := Tuple.monotone_sort x hji.le
    rw [concomitantConcordanceInd_def, concomitant_def, concomitant_def]
    simp [σ, hxle]
  have hrhs :
      (∑ k : Fin n, ∑ m ∈ Finset.univ.erase k,
        if x m ≤ x k ∧ y m ≤ y k then (1 : ℝ) else 0) =
      ∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin n ↦ q.2 ≠ q.1),
        if x q.2 ≤ x q.1 ∧ y q.2 ≤ y q.1 then (1 : ℝ) else 0 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ k)]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp [(Finset.mem_erase.mp hm).1]
  have hperm :
      (∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin n ↦ q.2 ≠ q.1),
        if x q.2 ≤ x q.1 ∧ y q.2 ≤ y q.1 then (1 : ℝ) else 0) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
        if x (σ p.1) ≤ x (σ p.2) ∧ y (σ p.1) ≤ y (σ p.2) then (1 : ℝ) else 0 := by
    refine (Finset.sum_bij (fun p _ ↦ (σ p.2, σ p.1)) ?_ ?_ ?_ ?_).symm
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact σ.injective.ne hp
    · intro p₁ _ p₂ _ h
      exact Prod.ext (σ.injective (Prod.mk.inj h).2) (σ.injective (Prod.mk.inj h).1)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨(σ.symm q.2, σ.symm q.1), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact σ.symm.injective.ne hq
    · intro p _
      rfl
  have hsplit :
      (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2)) =
      (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)) ∪
      (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint
      (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2))
      (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact lt_asymm hp1 hp2
  have hzero :
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1),
        if x (σ p.1) ≤ x (σ p.2) ∧ y (σ p.1) ≤ y (σ p.2) then (1 : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hxgt : x (σ p.2) < x (σ p.1) := hmono hp
    simp [not_le.mpr hxgt]
  rw [hlhs, hrhs, hperm, hsplit, Finset.sum_union hdisj, hzero, add_zero]

private theorem integrable_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, (∑ i ∈ s, f i ω) ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real μ s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Expectation of the concomitant concordance sum (line 221 of `arXiv:2603.25055v1`):
`E[∑_{i} ∑_{j < i} I_{ji}] = ∑_{k} ∑_{m ≠ k} P(X_m ≤ X_k, Y_m ≤ Y_k)`. -/
theorem integral_concomitantConcordanceInd_sum_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} {X Y : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun X μ) (hatom : ∀ i, NullSingletonClass (μ.map (X i))) :
    (∫ ω, (∑ i : Fin n, ∑ j ∈ Finset.Iio i,
      concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) j i) ∂μ) =
    ∑ k : Fin n, ∑ m ∈ Finset.univ.erase k, crossConcordanceProb μ X Y m k := by
  have hae : ∀ᵐ ω ∂μ, Function.Injective (fun r ↦ X r ω) :=
    ae_injective_of_iIndepFun_nullSingletonClass μ hX hindep hatom
  have hcongr :
      (∫ ω, (∑ i : Fin n, ∑ j ∈ Finset.Iio i,
        concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) j i) ∂μ) =
      ∫ ω, (∑ k : Fin n, ∑ m ∈ Finset.univ.erase k,
        ({ω' | X m ω' ≤ X k ω' ∧ Y m ω' ≤ Y k ω'}.indicator (1 : Ω → ℝ) ω)) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with ω hω
    rw [sum_concomitantConcordanceInd_eq_of_injective hω]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases h : X m ω ≤ X k ω ∧ Y m ω ≤ Y k ω <;> simp [h]
  have hint_term : ∀ k m : Fin n,
      Integrable ({ω' | X m ω' ≤ X k ω' ∧ Y m ω' ≤ Y k ω'}.indicator (1 : Ω → ℝ)) μ := by
    intro k m
    have hmeas : MeasurableSet {ω' | X m ω' ≤ X k ω' ∧ Y m ω' ≤ Y k ω'} :=
      (measurableSet_le (hX m) (hX k)).inter (measurableSet_le (hY m) (hY k))
    exact (integrable_const (1 : ℝ)).indicator hmeas
  rw [hcongr, integral_finset_sum_real μ Finset.univ _ fun k _ ↦
    integrable_finset_sum_real μ (Finset.univ.erase k) _ fun m _ ↦ hint_term k m]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finset_sum_real μ (Finset.univ.erase k) _ fun m _ ↦ hint_term k m]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hmeas : MeasurableSet {ω' | X m ω' ≤ X k ω' ∧ Y m ω' ≤ Y k ω'} :=
    (measurableSet_le (hX m) (hX k)).inter (measurableSet_le (hY m) (hY k))
  rw [integral_indicator_one hmeas, crossConcordanceProb_def]

/-- **Theorem 2.1 (`\label{theorem2.1}`, line 152 of `arXiv:2603.25055v1`)**:
For independent random vectors `(X_1, Y_1), ..., (X_n, Y_n)` where each `X_i` has an atom-free
marginal distribution, the rank Kendall correlation coefficient `\tilde{τ}_n` is an unbiased
estimator of the non-identical Kendall correlation coefficient `τ_n`:
`E[\tilde{τ}_n] = τ_n`. -/
theorem integral_rankKendallTau_eq_nonIdenticalKendallTau {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} {X Y : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun X μ) (hatom : ∀ i, NullSingletonClass (μ.map (X i))) :
    (∫ ω, rankKendallTauRV X Y ω ∂μ) = nonIdenticalKendallTau μ X Y := by
  have hint_ind : ∀ i j : Fin n,
      Integrable (fun ω ↦ concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) j i) μ := by
    intro i j
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun ω ↦ ?_)
    · exact ((measurable_concomitantConcordanceInd j i).comp
        ((Measurable.of_eval hX).prodMk (Measurable.of_eval hY))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (concomitantConcordanceInd_nonneg _ _ _ _)]
      exact concomitantConcordanceInd_le_one _ _ _ _
  have hint_sum :
      Integrable (fun ω ↦ ∑ i : Fin n, ∑ j ∈ Finset.Iio i,
        concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) j i) μ :=
    integrable_finset_sum_real μ Finset.univ _ fun i _ ↦
      integrable_finset_sum_real μ (Finset.Iio i) _ fun j _ ↦ hint_ind i j
  have hfun : rankKendallTauRV X Y = fun ω ↦
      4 * (∑ i : Fin n, ∑ j ∈ Finset.Iio i,
        concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) j i) /
        ((n : ℝ) * ((n : ℝ) - 1)) - 1 := by
    ext ω
    rw [rankKendallTauRV_def, rankKendallTau_def]
  rw [hfun, integral_sub ((hint_sum.const_mul 4).div_const _) (integrable_const 1),
    integral_div, integral_const_mul, integral_const,
    integral_concomitantConcordanceInd_sum_eq μ hX hY hindep hatom,
    nonIdenticalKendallTau_def]
  simp

/-! ### 2. Bounds, Increment Decay, and Subsequential Limits (Theorem 2.2) -/

/-- A bivariate probability measure with an atom-free first marginal has no point masses. -/
theorem nullSingletonClass_of_fst (π : Measure (ℝ × ℝ)) [NullSingletonClass π.fst] :
    NullSingletonClass π := by
  refine ⟨fun z ↦ ?_⟩
  have hsub : ({z} : Set (ℝ × ℝ)) ⊆ Prod.fst ⁻¹' {z.1} := by
    intro w hw
    simp only [mem_singleton_iff] at hw
    simp [hw]
  have hfst0 : π (Prod.fst ⁻¹' {z.1}) = 0 := by
    rw [← Measure.fst_apply (measurableSet_singleton z.1)]
    exact measure_singleton z.1
  exact measure_mono_null hsub hfst0

/-- For distinct atom-free bivariate probability laws `P j` and `P i`,
`lawCrossConcordance P j i + lawCrossConcordance P i j ≤ 1`. -/
theorem lawCrossConcordance_add_symm_le_one {n : ℕ} (P : Fin n → Measure (ℝ × ℝ))
    [∀ k, IsProbabilityMeasure (P k)] [∀ k, NullSingletonClass (P k)]
    (j i : Fin n) :
    lawCrossConcordance P j i + lawCrossConcordance P i j ≤ 1 := by
  let A : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {p | p.2.1 ≤ p.1.1 ∧ p.2.2 ≤ p.1.2}
  let B : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {p | p.1.1 ≤ p.2.1 ∧ p.1.2 ≤ p.2.2}
  have hA : MeasurableSet A :=
    (measurableSet_le (measurable_fst.comp measurable_snd)
      (measurable_fst.comp measurable_fst)).inter
      (measurableSet_le (measurable_snd.comp measurable_snd)
        (measurable_snd.comp measurable_fst))
  have hB : MeasurableSet B :=
    (measurableSet_le (measurable_fst.comp measurable_fst)
      (measurable_fst.comp measurable_snd)).inter
      (measurableSet_le (measurable_snd.comp measurable_fst)
        (measurable_snd.comp measurable_snd))
  have h1 : lawCrossConcordance P j i = ((P j).prod (P i)).real A := by
    have hprod_int := integral_prod (μ := P j) (ν := P i)
      (A.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ))
      ((integrable_const (1 : ℝ)).indicator hA)
    rw [lawCrossConcordance_def, ← integral_indicator_one hA, hprod_int]
    refine integral_congr_ae (ae_of_all _ fun z₁ ↦ ?_)
    dsimp only
    have hind : (fun z₂ : ℝ × ℝ ↦ A.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (z₁, z₂)) =
        (Set.Iic z₁).indicator (1 : ℝ × ℝ → ℝ) := by
      ext z₂
      by_cases h : z₂.1 ≤ z₁.1 ∧ z₂.2 ≤ z₁.2 <;> simp [A, Prod.le_def, h]
    rw [hind, integral_indicator_one measurableSet_Iic,
      ProbabilityTheory.jointCdf_def, Set.Iic_prod_Iic]
  have h2 : lawCrossConcordance P i j = ((P j).prod (P i)).real B := by
    have hprod_int := integral_prod_symm (μ := P j) (ν := P i)
      (B.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ))
      ((integrable_const (1 : ℝ)).indicator hB)
    rw [lawCrossConcordance_def, ← integral_indicator_one hB, hprod_int]
    refine integral_congr_ae (ae_of_all _ fun z₂ ↦ ?_)
    dsimp only
    have hind : (fun z₁ : ℝ × ℝ ↦ B.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (z₁, z₂)) =
        (Set.Iic z₂).indicator (1 : ℝ × ℝ → ℝ) := by
      ext z₁
      by_cases h : z₁.1 ≤ z₂.1 ∧ z₁.2 ≤ z₂.2 <;> simp [B, Prod.le_def, h]
    rw [hind, integral_indicator_one measurableSet_Iic,
      ProbabilityTheory.jointCdf_def, Set.Iic_prod_Iic]
  have hinter : A ∩ B = {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1 = p.2} := by
    ext p
    simp only [mem_inter_iff, Set.mem_ofPred_eq, A, B]
    constructor
    · rintro ⟨⟨h1x, h1y⟩, ⟨h2x, h2y⟩⟩
      exact Prod.ext (le_antisymm h2x h1x) (le_antisymm h2y h1y)
    · intro hp
      simp [hp]
  have hdiag_zero : ((P j).prod (P i)) {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1 = p.2} = 0 := by
    have hdiag_meas : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1 = p.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    rw [Measure.prod_apply_symm hdiag_meas]
    have hslice : ∀ y : ℝ × ℝ, (P j) {x : ℝ × ℝ | (x, y) ∈ {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1 = p.2}} =
        0 := fun y ↦ by
      have hs : {x : ℝ × ℝ | (x, y) ∈ {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1 = p.2}} = {y} := by
        ext x
        simp [Set.mem_ofPred_eq]
      rw [hs, measure_singleton]
    have hlint : (∫⁻ y : ℝ × ℝ,
        (P j) {x : ℝ × ℝ | (x, y) ∈ {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1 = p.2}} ∂(P i)) = 0 := by
      simp
    exact hlint
  have hunion : ((P j).prod (P i)).real (A ∪ B) + ((P j).prod (P i)).real (A ∩ B) =
      ((P j).prod (P i)).real A + ((P j).prod (P i)).real B :=
    measureReal_union_add_inter hB
  have hinter_real : ((P j).prod (P i)).real (A ∩ B) = 0 := by
    rw [hinter, measureReal_def, hdiag_zero, ENNReal.toReal_zero]
  have hle_one : ((P j).prod (P i)).real (A ∪ B) ≤ 1 := measureReal_le_one
  linarith

/-- Theoretical non-identical Kendall correlation coefficient lies in `[-1, 1]` for `2 ≤ n`
when observations are independent with atom-free `X`-marginals (repaired range of Theorem 2.2). -/
theorem nonIdenticalKendallTau_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n) {X Y : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun X μ) (hatom : ∀ i, NullSingletonClass (μ.map (X i))) :
    nonIdenticalKendallTau μ X Y ∈ Set.Icc (-1) 1 := by
  have hint : Integrable (rankKendallTauRV X Y) μ := by
    refine Integrable.of_bound (measurable_rankKendallTauRV hX hY).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_rankKendallTau_le_one hn _ _
  rw [← integral_rankKendallTau_eq_nonIdenticalKendallTau μ hX hY hindep hatom, Set.mem_Icc]
  constructor
  · have hlo : (∫ _ : Ω, (-1 : ℝ) ∂μ) ≤ ∫ ω, rankKendallTauRV X Y ω ∂μ :=
      integral_mono (integrable_const (-1)) hint fun ω ↦
        (rankKendallTau_mem_Icc hn _ _).1
    simpa using hlo
  · have hhi : (∫ ω, rankKendallTauRV X Y ω ∂μ) ≤ ∫ _ : Ω, (1 : ℝ) ∂μ :=
      integral_mono hint (integrable_const 1) fun ω ↦
        (rankKendallTau_mem_Icc hn _ _).2
    simpa using hhi

/-- Law-level theoretical non-identical Kendall correlation coefficient lies in `[-1, 1]` for
`2 ≤ n` and atom-free bivariate probability laws (repaired range of Theorem 2.2). -/
theorem nonIdenticalKendallTauOfLaws_mem_Icc {n : ℕ} (hn : 2 ≤ n)
    (P : Fin n → Measure (ℝ × ℝ))
    [∀ k, IsProbabilityMeasure (P k)] [∀ k, NullSingletonClass (P k)] :
    nonIdenticalKendallTauOfLaws P ∈ Set.Icc (-1) 1 := by
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, lawCrossConcordance P j i :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ lawCrossConcordance_nonneg P j i
  have hpair_split :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, lawCrossConcordance P j i) =
      ∑ i : Fin n, ∑ j ∈ Finset.Iio i,
        (lawCrossConcordance P j i + lawCrossConcordance P i j) := by
    have hfilt_ne :
        (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, lawCrossConcordance P j i) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
          lawCrossConcordance P p.2 p.1 := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun j _ ↦ rfl
      ext j
      simp [ne_comm]
    have hsplit :
        (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2)) =
        (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)) ∪
        (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact ne_iff_lt_or_gt
    have hdisj : Disjoint
        (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2))
        (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      exact lt_asymm hp1 hp2
    have hswap :
        (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1),
          lawCrossConcordance P p.2 p.1) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          lawCrossConcordance P p.1 p.2 := by
      refine Finset.sum_bij (fun p _ ↦ p.swap) ?_ ?_ ?_ ?_
      · intro p hp; simpa using hp
      · intro p₁ _ p₂ _ h; exact Prod.swap_injective h
      · intro q hq; exact ⟨q.swap, by simpa using hq, Prod.swap_swap q⟩
      · intro p _; rfl
    have hfilt_lt :
        (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          (lawCrossConcordance P p.2 p.1 + lawCrossConcordance P p.1 p.2)) =
        ∑ i : Fin n, ∑ j ∈ Finset.Iio i,
          (lawCrossConcordance P j i + lawCrossConcordance P i j) := by
      rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_filter]
      have hfilt_iio : Finset.univ.filter (fun j : Fin n ↦ (j, i).1 < (j, i).2) =
          Finset.Iio i := by
        ext j
        simp
      rw [hfilt_iio]
      simp only [add_comm]
    rw [hfilt_ne, hsplit, Finset.sum_union hdisj, hswap, ← Finset.sum_add_distrib, hfilt_lt]
  have hsum_le :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, lawCrossConcordance P j i) ≤
      ((n : ℝ) * ((n : ℝ) - 1)) / 2 := by
    rw [hpair_split]
    calc (∑ i : Fin n, ∑ j ∈ Finset.Iio i,
          (lawCrossConcordance P j i + lawCrossConcordance P i j))
        ≤ ∑ i : Fin n, ∑ _j ∈ Finset.Iio i, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            lawCrossConcordance_add_symm_le_one P j i
      _ = ∑ i : Fin n, (i : ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Fin.card_Iio]
      _ = ((n : ℝ) * ((n : ℝ) - 1)) / 2 := by
          have hnat : 2 * ∑ i : Fin n, (i : ℕ) = n * (n - 1) := by
            rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) n, mul_comm 2 _,
              Finset.sum_range_id_mul_two]
          have hcast : (2 : ℝ) * (∑ i : Fin n, (i : ℝ)) = ((n * (n - 1) : ℕ) : ℝ) := by
            exact_mod_cast hnat
          rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_of_lt hn), Nat.cast_one] at hcast
          linarith
  have hden : 0 < (n : ℝ) * ((n : ℝ) - 1) := by
    have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    nlinarith
  rw [nonIdenticalKendallTauOfLaws_def, Set.mem_Icc]
  constructor
  · have hq : 0 ≤ 4 * (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, lawCrossConcordance P j i) /
        ((n : ℝ) * ((n : ℝ) - 1)) := by positivity
    linarith
  · have hq : 4 * (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, lawCrossConcordance P j i) /
        ((n : ℝ) * ((n : ℝ) - 1)) ≤ 2 := by
      rw [div_le_iff₀ hden]
      linarith
    linarith

/-- Decomposition of the cross-concordance double sum from `n` to `n + 1`
(line 234 of `arXiv:2603.25055v1`). -/
theorem lawCrossConcordance_sum_succ (P : ℕ → Measure (ℝ × ℝ)) (n : ℕ) :
    (∑ k : Fin (n + 1), ∑ m ∈ Finset.univ.erase k,
      lawCrossConcordance (fun i : Fin (n + 1) ↦ P i) m k) =
    (∑ k : Fin n, ∑ m ∈ Finset.univ.erase k,
      lawCrossConcordance (fun i : Fin n ↦ P i) m k) +
      (∑ k : Fin n,
        lawCrossConcordance (fun i : Fin (n + 1) ↦ P i) (Fin.last n) (Fin.castSucc k)) +
      (∑ m : Fin n,
        lawCrossConcordance (fun i : Fin (n + 1) ↦ P i) (Fin.castSucc m) (Fin.last n)) := by
  rw [Fin.sum_univ_castSucc]
  have hlast :
      (∑ m ∈ Finset.univ.erase (Fin.last n),
        lawCrossConcordance (fun i : Fin (n + 1) ↦ P i) m (Fin.last n)) =
      ∑ m : Fin n,
        lawCrossConcordance (fun i : Fin (n + 1) ↦ P i) (Fin.castSucc m) (Fin.last n) := by
    have herase : Finset.univ.erase (Fin.last n) = Finset.univ.map Fin.castSuccEmb := by
      ext m
      refine Fin.lastCases ?_ ?_ m <;> simp
    rw [herase, Finset.sum_map]
    rfl
  have hcast :
      (∑ k : Fin n, ∑ m ∈ Finset.univ.erase (Fin.castSucc k),
        lawCrossConcordance (fun i : Fin (n + 1) ↦ P i) m (Fin.castSucc k)) =
      (∑ k : Fin n, ∑ m ∈ Finset.univ.erase k,
        lawCrossConcordance (fun i : Fin n ↦ P i) m k) +
      (∑ k : Fin n,
        lawCrossConcordance (fun i : Fin (n + 1) ↦ P i) (Fin.last n) (Fin.castSucc k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have herase : Finset.univ.erase (Fin.castSucc k) =
        insert (Fin.last n) ((Finset.univ.erase k).map Fin.castSuccEmb) := by
      ext m
      refine Fin.lastCases ?_ ?_ m
      · simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true,
          Finset.mem_insert, true_or, iff_true]
        exact (Fin.castSucc_ne_last k).symm
      · intro j
        simp [Fin.castSucc_inj]
    have hnotmem : Fin.last n ∉ (Finset.univ.erase k).map Fin.castSuccEmb := by
      simp
    rw [herase, Finset.sum_insert hnotmem, Finset.sum_map, add_comm]
    rfl
  rw [hlast, hcast]

/-- Exact algebraic difference formula `τ_{n+1} - τ_n` (lines 238–239 of `arXiv:2603.25055v1`)
for `2 ≤ n`. -/
theorem nonIdenticalKendallTauOfLaws_succ_sub_eq (P : ℕ → Measure (ℝ × ℝ))
    {n : ℕ} (hn : 2 ≤ n) :
    nonIdenticalKendallTauOfLaws (fun i : Fin (n + 1) ↦ P i) -
      nonIdenticalKendallTauOfLaws (fun i : Fin n ↦ P i) =
    4 * (((n : ℝ) - 1) * (∑ k : Fin n,
          lawCrossConcordance (fun i : Fin (n + 1) ↦ P i) (Fin.last n) (Fin.castSucc k)) +
        ((n : ℝ) - 1) * (∑ m : Fin n,
          lawCrossConcordance (fun i : Fin (n + 1) ↦ P i) (Fin.castSucc m) (Fin.last n)) -
        2 * (∑ k : Fin n, ∑ m ∈ Finset.univ.erase k,
          lawCrossConcordance (fun i : Fin n ↦ P i) m k)) /
      (((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1)) := by
  rw [nonIdenticalKendallTauOfLaws_def, nonIdenticalKendallTauOfLaws_def,
    lawCrossConcordance_sum_succ]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hn2 : (n : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp [hn0, hn1, hn2]
  ring

/-- Successive difference bound `|τ_{n+1} - τ_n| ≤ 8 / (n + 1)` for `2 ≤ n` and any sequence
of bivariate probability laws `P`. -/
theorem abs_nonIdenticalKendallTauOfLaws_succ_sub_le (P : ℕ → Measure (ℝ × ℝ))
    [∀ k, IsProbabilityMeasure (P k)] {n : ℕ} (hn : 2 ≤ n) :
    |nonIdenticalKendallTauOfLaws (fun i : Fin (n + 1) ↦ P i) -
      nonIdenticalKendallTauOfLaws (fun i : Fin n ↦ P i)| ≤
    8 / ((n : ℝ) + 1) := by
  rw [nonIdenticalKendallTauOfLaws_succ_sub_eq P hn]
  set R : ℝ := ∑ k : Fin n,
    lawCrossConcordance (fun i : Fin (n + 1) ↦ P i) (Fin.last n) (Fin.castSucc k)
  set C : ℝ := ∑ m : Fin n,
    lawCrossConcordance (fun i : Fin (n + 1) ↦ P i) (Fin.castSucc m) (Fin.last n)
  set S : ℝ := ∑ k : Fin n, ∑ m ∈ Finset.univ.erase k,
    lawCrossConcordance (fun i : Fin n ↦ P i) m k
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun k _ ↦ lawCrossConcordance_nonneg _ _ _
  have hR1 : R ≤ (n : ℝ) := by
    calc R ≤ ∑ _k : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ lawCrossConcordance_le_one _ _ _
      _ = (n : ℝ) := by simp
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun m _ ↦ lawCrossConcordance_nonneg _ _ _
  have hC1 : C ≤ (n : ℝ) := by
    calc C ≤ ∑ _m : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun m _ ↦ lawCrossConcordance_le_one _ _ _
      _ = (n : ℝ) := by simp
  have hS0 : 0 ≤ S :=
    Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun m _ ↦ lawCrossConcordance_nonneg _ _ _
  have hS1 : S ≤ (n : ℝ) * ((n : ℝ) - 1) := by
    have hcard : ∀ k : Fin n, (Finset.univ.erase k).card = n - 1 := fun k ↦ by
      simp [Finset.card_erase_of_mem]
    calc S ≤ ∑ k : Fin n, ∑ _m ∈ Finset.univ.erase k, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun m _ ↦ lawCrossConcordance_le_one _ _ _
      _ = ∑ k : Fin n, ((n - 1 : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_const, hcard k, nsmul_eq_mul, mul_one]
      _ = (n : ℝ) * ((n : ℝ) - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_sub (Nat.one_le_of_lt hn), Nat.cast_one]
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnp1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hden_pos : (0 : ℝ) < ((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1) := by positivity
  have hnum_abs : |((n : ℝ) - 1) * R + ((n : ℝ) - 1) * C - 2 * S| ≤
      2 * ((n : ℝ) - 1) * (n : ℝ) := by
    rw [abs_le]
    constructor <;> nlinarith
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hden_pos,
    div_le_div_iff₀ hden_pos hnp1_pos]
  calc 4 * |((n : ℝ) - 1) * R + ((n : ℝ) - 1) * C - 2 * S| * ((n : ℝ) + 1)
      ≤ 4 * (2 * ((n : ℝ) - 1) * (n : ℝ)) * ((n : ℝ) + 1) := by
        gcongr
    _ = 8 * (((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1)) := by ring

/-- Successive differences `|τ_{n+1} - τ_n|` converge to `0` as `n → ∞`. -/
theorem tendsto_abs_nonIdenticalKendallTauOfLaws_succ_sub (P : ℕ → Measure (ℝ × ℝ))
    [∀ k, IsProbabilityMeasure (P k)] :
    Tendsto (fun n ↦ |nonIdenticalKendallTauOfLaws (fun i : Fin (n + 1) ↦ P i) -
      nonIdenticalKendallTauOfLaws (fun i : Fin n ↦ P i)|) atTop (𝓝 0) := by
  have hzero : Tendsto (fun n : ℕ ↦ (8 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero ?_ ?_
  · exact Eventually.of_forall fun _ ↦ abs_nonneg _
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact abs_nonIdenticalKendallTauOfLaws_succ_sub_le P hn

/-- Fixed-lag asymptotic vanishing `|τ_{n+k} - τ_n| → 0` as `n → ∞` for every fixed `k : ℕ`
(line 241 of `arXiv:2603.25055v1`). -/
theorem tendsto_nonIdenticalKendallTauOfLaws_add_sub (P : ℕ → Measure (ℝ × ℝ))
    [∀ k, IsProbabilityMeasure (P k)] (k : ℕ) :
    Tendsto (fun n ↦ |nonIdenticalKendallTauOfLaws (fun i : Fin (n + k) ↦ P i) -
      nonIdenticalKendallTauOfLaws (fun i : Fin n ↦ P i)|) atTop (𝓝 0) := by
  have htau_eq : ∀ a b : ℕ, a = b →
      nonIdenticalKendallTauOfLaws (fun i : Fin a ↦ P i) =
      nonIdenticalKendallTauOfLaws (fun i : Fin b ↦ P i) := by
    rintro a _ rfl
    rfl
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hstep :
        Tendsto (fun n ↦
          |nonIdenticalKendallTauOfLaws (fun i : Fin (n + (k + 1)) ↦ P i) -
            nonIdenticalKendallTauOfLaws (fun i : Fin (n + k) ↦ P i)| +
          |nonIdenticalKendallTauOfLaws (fun i : Fin (n + k) ↦ P i) -
            nonIdenticalKendallTauOfLaws (fun i : Fin n ↦ P i)|) atTop (𝓝 0) := by
      have h1 :
          Tendsto (fun n ↦
            |nonIdenticalKendallTauOfLaws (fun i : Fin (n + k + 1) ↦ P i) -
              nonIdenticalKendallTauOfLaws (fun i : Fin (n + k) ↦ P i)|) atTop (𝓝 0) :=
        (tendsto_abs_nonIdenticalKendallTauOfLaws_succ_sub P).comp (tendsto_add_atTop_nat k)
      have hsum := h1.add ih
      rw [add_zero] at hsum
      have hfun :
          (fun n ↦
            |nonIdenticalKendallTauOfLaws (fun i : Fin (n + k + 1) ↦ P i) -
              nonIdenticalKendallTauOfLaws (fun i : Fin (n + k) ↦ P i)| +
            |nonIdenticalKendallTauOfLaws (fun i : Fin (n + k) ↦ P i) -
              nonIdenticalKendallTauOfLaws (fun i : Fin n ↦ P i)|) =
          fun n ↦
            |nonIdenticalKendallTauOfLaws (fun i : Fin (n + (k + 1)) ↦ P i) -
              nonIdenticalKendallTauOfLaws (fun i : Fin (n + k) ↦ P i)| +
            |nonIdenticalKendallTauOfLaws (fun i : Fin (n + k) ↦ P i) -
              nonIdenticalKendallTauOfLaws (fun i : Fin n ↦ P i)| := by
        ext n
        rw [htau_eq (n + k + 1) (n + (k + 1)) (Nat.add_assoc n k 1)]
      rwa [← hfun]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hstep ?_ ?_
    · exact Eventually.of_forall fun _ ↦ abs_nonneg _
    · refine Eventually.of_forall fun n ↦ ?_
      have htri := abs_sub_le
        (nonIdenticalKendallTauOfLaws (fun i : Fin (n + k + 1) ↦ P i))
        (nonIdenticalKendallTauOfLaws (fun i : Fin (n + k) ↦ P i))
        (nonIdenticalKendallTauOfLaws (fun i : Fin n ↦ P i))
      rw [htau_eq (n + k + 1) (n + (k + 1)) (Nat.add_assoc n k 1)] at htri
      exact htri

/-- **Subsequential limit existence (repaired Theorem 2.2, lines 225–241 of `arXiv:2603.25055v1`)**:
For any sequence `P : ℕ → Measure (ℝ × ℝ)` of atom-free bivariate probability laws, there exist
`τ ∈ [-1, 1]` and a strictly increasing subsequence `φ : ℕ → ℕ` such that
`τ_{φ(m)} → τ` as `m → ∞`. -/
theorem exists_subseq_tendsto_nonIdenticalKendallTauOfLaws (P : ℕ → Measure (ℝ × ℝ))
    [∀ k, IsProbabilityMeasure (P k)] [∀ k, NullSingletonClass (P k)] :
    ∃ τ ∈ Set.Icc (-1 : ℝ) 1, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun m ↦ nonIdenticalKendallTauOfLaws (fun i : Fin (φ m) ↦ P i)) atTop (𝓝 τ) := by
  let a : ℕ → ℝ := fun m ↦ nonIdenticalKendallTauOfLaws (fun i : Fin (m + 2) ↦ P i)
  have ha : ∀ m : ℕ, a m ∈ Set.Icc (-1 : ℝ) 1 := fun m ↦
    nonIdenticalKendallTauOfLaws_mem_Icc (by omega) (fun i : Fin (m + 2) ↦ P i)
  obtain ⟨τ, hτ, ψ, hψ_mono, hψ_lim⟩ := isCompact_Icc.tendsto_subseq ha
  refine ⟨τ, hτ, fun m ↦ ψ m + 2, ?_, hψ_lim⟩
  intro m₁ m₂ hm
  exact Nat.add_lt_add_right (hψ_mono hm) 2

/-! ### 3. Counterexamples to the Range `[0, 1]` and Full Convergence in Theorem 2.2 -/

/-- Uniform distribution on `(0, 1)` used in the counterexamples to Theorem 2.2. -/
private def uniformUnitMeasure : Measure ℝ :=
  volume.restrict (Set.Ioo (0 : ℝ) 1)

private theorem isProbabilityMeasure_uniformUnitMeasure :
    IsProbabilityMeasure uniformUnitMeasure := by
  refine ⟨?_⟩
  rw [uniformUnitMeasure, Measure.restrict_apply_univ, Real.volume_Ioo]
  norm_num

private theorem nullSingletonClass_uniformUnitMeasure :
    NullSingletonClass uniformUnitMeasure :=
  ⟨fun _ ↦ Measure.restrict_le_self.absolutelyContinuous Real.volume_singleton⟩

/-- **Errata Counterexample 1 (refuting `τ ∈ [0, 1]` in lines 141 & 225–227)**:
On the infinite product probability space `Ω = ℕ → ℝ` with i.i.d. `Uniform(0, 1)` coordinates
`U_i`, the independent continuous pairs `(X_i, Y_i) = (U_i, 1 - U_i)` satisfy
`nonIdenticalKendallTau μ X Y = -1` for every `n ≥ 2`,
hence `nonIdenticalKendallTau μ X Y ∉ [0, 1]`. -/
theorem exists_nonIdenticalKendallTau_eq_neg_one {n : ℕ} (hn : 2 ≤ n) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (X Y : Fin n → Ω → ℝ),
      (∀ i, Measurable (X i)) ∧ (∀ i, Measurable (Y i)) ∧
      iIndepFun X μ ∧
      (∀ i, NullSingletonClass (μ.map (X i))) ∧
      nonIdenticalKendallTau μ X Y = -1 ∧
      nonIdenticalKendallTau μ X Y ∉ Set.Icc (0 : ℝ) 1 := by
  have : IsProbabilityMeasure uniformUnitMeasure := isProbabilityMeasure_uniformUnitMeasure
  have : NullSingletonClass uniformUnitMeasure := nullSingletonClass_uniformUnitMeasure
  let μ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ uniformUnitMeasure)
  let X : Fin n → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i.val
  let Y : Fin n → (ℕ → ℝ) → ℝ := fun i ω ↦ 1 - ω i.val
  have hX : ∀ i, Measurable (X i) := fun i ↦ measurable_pi_apply i.val
  have hY : ∀ i, Measurable (Y i) := fun i ↦ measurable_const.sub (measurable_pi_apply i.val)
  have hmap_X : ∀ i : Fin n, μ.map (X i) = uniformUnitMeasure := fun i ↦
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ uniformUnitMeasure) i.val
  have hatom : ∀ i : Fin n, NullSingletonClass (μ.map (X i)) := fun i ↦ by
    rw [hmap_X i]
    exact nullSingletonClass_uniformUnitMeasure
  have hindep_nat : iIndepFun (fun k : ℕ ↦ fun ω : ℕ → ℝ ↦ ω k) μ :=
    ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ measurable_id
  have hindep_X : iIndepFun X μ :=
    hindep_nat.precomp Fin.val_injective
  let φ : ℝ → ℝ × ℝ := fun t ↦ (t, 1 - t)
  have hφ_meas : Measurable φ := measurable_id.prodMk (measurable_const.sub measurable_id)
  have hindep_pair : Pairwise fun i j : Fin n ↦
      IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) μ := by
    intro i j hij
    exact (hindep_X.indepFun hij).comp hφ_meas hφ_meas
  let π : Measure (ℝ × ℝ) := uniformUnitMeasure.map φ
  have hlaw : jointLaw μ X Y = fun _ : Fin n ↦ π := by
    ext i : 1
    have hcomp : (fun ω : ℕ → ℝ ↦ (X i ω, Y i ω)) = φ ∘ X i := rfl
    rw [jointLaw_def, hcomp, ← Measure.map_map hφ_meas (hX i), hmap_X i]
  have : IsProbabilityMeasure π :=
    (Measure.isProbabilityMeasure_map_iff hφ_meas.aemeasurable).mpr inferInstance
  have hπ_fst : π.fst = uniformUnitMeasure := by
    rw [Measure.fst, Measure.map_map measurable_fst hφ_meas]
    exact Measure.map_id
  have : NullSingletonClass π.fst := by
    rw [hπ_fst]
    exact nullSingletonClass_uniformUnitMeasure
  have : NullSingletonClass π.snd := by
    refine ⟨fun y ↦ ?_⟩
    have hcomp_snd : Prod.snd ∘ φ = fun t : ℝ ↦ 1 - t := rfl
    have hsub_meas : Measurable (fun t : ℝ ↦ 1 - t) := measurable_const.sub measurable_id
    rw [Measure.snd, Measure.map_map measurable_snd hφ_meas, hcomp_snd,
      Measure.map_apply hsub_meas (measurableSet_singleton y)]
    have hpre : ((fun t : ℝ ↦ 1 - t) ⁻¹' {y}) = {1 - y} := by
      ext t
      simp only [mem_preimage, mem_singleton_iff]
      constructor <;> intro h <;> linarith
    rw [hpre, measure_singleton]
  have htau_π : ProbabilityTheory.kendallTau π = -1 := by
    let π_diag : Measure (ℝ × ℝ) := uniformUnitMeasure.map fun t : ℝ ↦ (t, t)
    have hdiag_meas : Measurable (fun t : ℝ ↦ (t, t)) := measurable_id.prodMk measurable_id
    have hprodMap_meas : Measurable (Prod.map (id : ℝ → ℝ) (fun s : ℝ ↦ 1 - s)) :=
      measurable_id.prodMap (measurable_const.sub measurable_id)
    have hπ_eq : π = π_diag.map (Prod.map (id : ℝ → ℝ) (fun s : ℝ ↦ 1 - s)) := by
      dsimp [π, π_diag, φ]
      rw [Measure.map_map hprodMap_meas hdiag_meas]
      rfl
    have hanti : StrictAnti (fun s : ℝ ↦ 1 - s) := fun a b hab ↦ by linarith
    rw [hπ_eq,
      ProbabilityTheory.kendallTau_map_prodMap_of_strictMono_strictAnti π_diag strictMono_id hanti,
      ProbabilityTheory.kendallTau_map_diag uniformUnitMeasure]
  have htau : nonIdenticalKendallTau μ X Y = -1 := by
    rw [nonIdenticalKendallTau_eq_nonIdenticalKendallTauOfLaws μ hX hY hindep_pair, hlaw,
      nonIdenticalKendallTauOfLaws_const hn π, htau_π]
  refine ⟨ℕ → ℝ, inferInstance, μ, inferInstance, X, Y, hX, hY, hindep_X, hatom, htau, ?_⟩
  rw [htau, Set.mem_Icc]
  norm_num

/-- Density function of the Farlie–Gumbel–Morgenstern (FGM) copula with parameter `t ∈ [-1, 1]`
supported on `(0, 1) × (0, 1)`. -/
private def fgmDensity (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1 then
    1 + t * (1 - 2 * p.1) * (1 - 2 * p.2)
  else 0

private theorem measurable_fgmDensity (t : ℝ) : Measurable (fgmDensity t) := by
  unfold fgmDensity
  refine Measurable.ite
    ((measurableSet_Ioo.preimage measurable_fst).inter (measurableSet_Ioo.preimage measurable_snd))
    ?_ measurable_const
  fun_prop

private theorem fgmDensity_nonneg {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) (p : ℝ × ℝ) :
    0 ≤ fgmDensity t p := by
  unfold fgmDensity
  split_ifs with hp
  · rcases hp with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    rcases Set.mem_Icc.mp ht with ⟨ht0, ht1⟩
    have hx_abs : |1 - 2 * p.1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hy_abs : |1 - 2 * p.2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨ht0, ht1⟩
    have hprod : |t * (1 - 2 * p.1) * (1 - 2 * p.2)| ≤ 1 := by
      rw [abs_mul, abs_mul]
      calc |t| * |1 - 2 * p.1| * |1 - 2 * p.2|
          ≤ 1 * 1 * 1 := by gcongr
        _ = 1 := by norm_num
    linarith [(abs_le.mp hprod).1]
  · exact le_rfl

/-- Farlie–Gumbel–Morgenstern bivariate probability measure on `ℝ × ℝ` with parameter
`t ∈ [-1, 1]`. -/
private def fgmLaw (t : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity fun p : ℝ × ℝ ↦ ENNReal.ofReal (fgmDensity t p)

private theorem nullSingletonClass_fgmLaw (t : ℝ) : NullSingletonClass (fgmLaw t) := by
  refine ⟨fun z ↦ (MeasureTheory.withDensity_absolutelyContinuous _ _) ?_⟩
  have hsingleton : ({z} : Set (ℝ × ℝ)) = ({z.1} : Set ℝ) ×ˢ ({z.2} : Set ℝ) := by
    ext p
    simp [Prod.ext_iff]
  rw [hsingleton, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

/-- Elementary 1D integral of a cubic polynomial over `Set.Ioo 0 r` for `0 ≤ r`. -/
private theorem setIntegral_Ioo_cubic {r : ℝ} (hr : 0 ≤ r) (c₀ c₁ c₂ c₃ : ℝ) :
    (∫ x in Set.Ioo (0 : ℝ) r, (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3)) =
      c₀ * r + c₁ * (r ^ 2 / 2) + c₂ * (r ^ 3 / 3) + c₃ * (r ^ 4 / 4) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr]
  have hi0 : IntervalIntegrable (fun _ : ℝ ↦ c₀) volume 0 r := intervalIntegrable_const
  have hi1 : IntervalIntegrable (fun x : ℝ ↦ c₁ * x) volume 0 r :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 r
  have hi2 : IntervalIntegrable (fun x : ℝ ↦ c₂ * x ^ 2) volume 0 r :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 r
  have hi3 : IntervalIntegrable (fun x : ℝ ↦ c₃ * x ^ 3) volume 0 r :=
    (continuous_const.mul (continuous_pow 3)).intervalIntegrable 0 r
  rw [intervalIntegral.integral_add (hi0.add hi1 |>.add hi2) hi3,
    intervalIntegral.integral_add (hi0.add hi1) hi2,
    intervalIntegral.integral_add hi0 hi1,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow, integral_pow]
  norm_num
  ring

private theorem integrableOn_Ioo_prod_fgm (f : ℝ × ℝ → ℝ) (hf : Continuous f) (a b : ℝ) :
    IntegrableOn f (Set.Ioo (0 : ℝ) a ×ˢ Set.Ioo (0 : ℝ) b) volume :=
  (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)

private theorem integrableOn_Ioc_prod_fgm (f : ℝ × ℝ → ℝ) (hf : Continuous f) (a b : ℝ) :
    IntegrableOn f (Set.Ioc (0 : ℝ) a ×ˢ Set.Ioc (0 : ℝ) b) volume :=
  (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

private theorem fgmDensity_eq_indicator (t : ℝ) :
    fgmDensity t =
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1).indicator
        (fun p : ℝ × ℝ ↦ 1 + t * (1 - 2 * p.1) * (1 - 2 * p.2)) := by
  ext p
  simp only [fgmDensity, Set.indicator_apply, Set.mem_prod, Set.mem_Ioo]

private theorem isProbabilityMeasure_fgmLaw {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    IsProbabilityMeasure (fgmLaw t) := by
  refine ⟨?_⟩
  rw [fgmLaw, MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (fgmDensity t) volume := by
    rw [fgmDensity_eq_indicator]
    exact (integrableOn_Ioo_prod_fgm _ (by fun_prop) 1 1).integrable_indicator
      (measurableSet_Ioo.prod measurableSet_Ioo)
  have hofReal : (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (fgmDensity t p)) =
      ENNReal.ofReal (∫ p : ℝ × ℝ, fgmDensity t p) :=
    (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (fgmDensity_nonneg ht))).symm
  rw [hofReal]
  suffices hval : (∫ p : ℝ × ℝ, fgmDensity t p) = 1 by
    rw [hval, ENNReal.ofReal_one]
  have heq : (∫ p : ℝ × ℝ, fgmDensity t p) =
      ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
        (1 + t * (1 - 2 * p.1) * (1 - 2 * p.2)) := by
    rw [fgmDensity_eq_indicator,
      MeasureTheory.integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
  rw [heq, Measure.volume_eq_prod, MeasureTheory.setIntegral_prod]
  · have hinner : ∀ x : ℝ,
        (∫ y in Set.Ioo (0 : ℝ) 1, (1 + t * (1 - 2 * x) * (1 - 2 * y))) = 1 := fun x ↦ by
      have hpoly : (fun y : ℝ ↦ 1 + t * (1 - 2 * x) * (1 - 2 * y)) =
          fun y ↦ (1 + t * (1 - 2 * x)) + (-2 * t * (1 - 2 * x)) * y + 0 * y ^ 2 + 0 * y ^ 3 := by
        ext y; ring
      rw [hpoly, setIntegral_Ioo_cubic zero_le_one]
      ring
    simp_rw [hinner]
    rw [MeasureTheory.setIntegral_const, Measure.real, Real.volume_Ioo]
    norm_num
  · exact integrableOn_Ioo_prod_fgm _ (by fun_prop) 1 1

/-- Joint CDF of `fgmLaw t` on `(0, 1) × (0, 1)`. -/
private theorem jointCdf_fgmLaw {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1)
    {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    ProbabilityTheory.jointCdf (fgmLaw t) x y =
      x * y + t * (x - x ^ 2) * (y - y ^ 2) := by
  have : IsProbabilityMeasure (fgmLaw t) := isProbabilityMeasure_fgmLaw ht
  rw [ProbabilityTheory.jointCdf_def, fgmLaw, measureReal_def,
    MeasureTheory.withDensity_apply _ (measurableSet_Iic.prod measurableSet_Iic)]
  have hint_set : IntegrableOn (fgmDensity t) (Set.Iic x ×ˢ Set.Iic y) volume := by
    have hint_all : Integrable (fgmDensity t) volume := by
      rw [fgmDensity_eq_indicator]
      exact (integrableOn_Ioo_prod_fgm _ (by fun_prop) 1 1).integrable_indicator
        (measurableSet_Ioo.prod measurableSet_Ioo)
    exact hint_all.integrableOn
  rw [← ofReal_integral_eq_lintegral_ofReal hint_set (ae_of_all _ (fgmDensity_nonneg ht)),
    ENNReal.toReal_ofReal (MeasureTheory.setIntegral_nonneg
      (measurableSet_Iic.prod measurableSet_Iic) fun p _ ↦ fgmDensity_nonneg ht p)]
  have hinter : (Set.Iic x ×ˢ Set.Iic y) ∩ (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) =
      Set.Ioc (0 : ℝ) x ×ˢ Set.Ioc (0 : ℝ) y := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
    rcases hx with ⟨hx0, hx1⟩
    rcases hy with ⟨hy0, hy1⟩
    constructor
    · rintro ⟨⟨hpx, hpy⟩, ⟨h0x, _⟩, ⟨h0y, _⟩⟩
      exact ⟨⟨h0x, hpx⟩, ⟨h0y, hpy⟩⟩
    · rintro ⟨⟨h0x, hpx⟩, ⟨h0y, hpy⟩⟩
      exact ⟨⟨hpx, hpy⟩, ⟨h0x, hpx.trans_lt hx1⟩, ⟨h0y, hpy.trans_lt hy1⟩⟩
  have hbox : (∫ p in Set.Iic x ×ˢ Set.Iic y, fgmDensity t p) =
      ∫ p in Set.Ioc (0 : ℝ) x ×ˢ Set.Ioc (0 : ℝ) y,
        (1 + t * (1 - 2 * p.1) * (1 - 2 * p.2)) := by
    rw [fgmDensity_eq_indicator,
      MeasureTheory.setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo), hinter]
  rw [hbox, Measure.volume_eq_prod, MeasureTheory.setIntegral_prod]
  · simp_rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hinner : ∀ u : ℝ,
        (∫ v in Set.Ioo (0 : ℝ) y, (1 + t * (1 - 2 * u) * (1 - 2 * v))) =
          y + t * (1 - 2 * u) * (y - y ^ 2) := fun u ↦ by
      have hpoly : (fun v : ℝ ↦ 1 + t * (1 - 2 * u) * (1 - 2 * v)) =
          fun v ↦ (1 + t * (1 - 2 * u)) + (-2 * t * (1 - 2 * u)) * v + 0 * v ^ 2 + 0 * v ^ 3 := by
        ext v; ring
      rw [hpoly, setIntegral_Ioo_cubic hy.1.le]
      ring
    simp_rw [hinner]
    have houter : (fun u : ℝ ↦ y + t * (1 - 2 * u) * (y - y ^ 2)) =
        fun u ↦ (y + t * (y - y ^ 2)) + (-2 * t * (y - y ^ 2)) * u + 0 * u ^ 2 + 0 * u ^ 3 := by
      ext u; ring
    rw [houter, setIntegral_Ioo_cubic hx.1.le]
    ring
  · exact integrableOn_Ioc_prod_fgm _ (by fun_prop) x y

/-- Exact pairwise cross-concordance between two FGM laws:
`lawCrossConcordance (fgmLaw t₂) (fgmLaw t₁) = 1 / 4 + (t₁ + t₂) / 36`. -/
private theorem lawCrossConcordance_fgmLaw {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Icc (-1 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (-1 : ℝ) 1) :
    lawCrossConcordance (fun b : Fin 2 ↦ if b = 0 then fgmLaw t₁ else fgmLaw t₂) 1 0 =
      1 / 4 + (t₁ + t₂) / 36 := by
  have h1 : (fun b : Fin 2 ↦ if b = 0 then fgmLaw t₁ else fgmLaw t₂) 1 =
      volume.withDensity (fun p ↦ ENNReal.ofReal (fgmDensity t₂ p)) := by
    simp [fgmLaw]
  rw [lawCrossConcordance_eq_integral_density _ 1 0 (measurable_fgmDensity t₂)
    (fgmDensity_nonneg ht₂) h1]
  simp only [↓reduceIte]
  have heq :
      (∫ p : ℝ × ℝ, ProbabilityTheory.jointCdf (fgmLaw t₁) p.1 p.2 * fgmDensity t₂ p) =
      ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
        (p.1 * p.2 + t₁ * (p.1 - p.1 ^ 2) * (p.2 - p.2 ^ 2)) *
          (1 + t₂ * (1 - 2 * p.1) * (1 - 2 * p.2)) := by
    have hprod_ind :
        (fun p : ℝ × ℝ ↦ ProbabilityTheory.jointCdf (fgmLaw t₁) p.1 p.2 * fgmDensity t₂ p) =
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1).indicator
          (fun p : ℝ × ℝ ↦
            (p.1 * p.2 + t₁ * (p.1 - p.1 ^ 2) * (p.2 - p.2 ^ 2)) *
              (1 + t₂ * (1 - 2 * p.1) * (1 - 2 * p.2))) := by
      ext p
      simp only [Set.indicator_apply, Set.mem_prod, Set.mem_Ioo, fgmDensity]
      split_ifs with hp
      · rw [jointCdf_fgmLaw ht₁ hp.1 hp.2]
      · simp
    rw [hprod_ind, MeasureTheory.integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
  rw [heq, Measure.volume_eq_prod, MeasureTheory.setIntegral_prod]
  · have hinner : ∀ x : ℝ,
        (∫ y in Set.Ioo (0 : ℝ) 1,
          (x * y + t₁ * (x - x ^ 2) * (y - y ^ 2)) *
            (1 + t₂ * (1 - 2 * x) * (1 - 2 * y))) =
        (x / 2 + t₁ * (x - x ^ 2) / 6) - t₂ * (1 - 2 * x) * x / 6 := fun x ↦ by
      have hpoly :
          (fun y : ℝ ↦ (x * y + t₁ * (x - x ^ 2) * (y - y ^ 2)) *
            (1 + t₂ * (1 - 2 * x) * (1 - 2 * y))) =
          fun y ↦ 0 +
            ((x + t₁ * (x - x ^ 2)) * (1 + t₂ * (1 - 2 * x))) * y +
            (-2 * t₂ * (1 - 2 * x) * (x + t₁ * (x - x ^ 2)) -
              t₁ * (x - x ^ 2) * (1 + t₂ * (1 - 2 * x))) * y ^ 2 +
            (2 * t₁ * (x - x ^ 2) * t₂ * (1 - 2 * x)) * y ^ 3 := by
        ext y; ring
      rw [hpoly, setIntegral_Ioo_cubic zero_le_one]
      ring
    simp_rw [hinner]
    have houter :
        (fun x : ℝ ↦ (x / 2 + t₁ * (x - x ^ 2) / 6) - t₂ * (1 - 2 * x) * x / 6) =
        fun x ↦ 0 + (1 / 2 + t₁ / 6 - t₂ / 6) * x + (-t₁ / 6 + t₂ / 3) * x ^ 2 + 0 * x ^ 3 := by
      ext x; ring
    rw [houter, setIntegral_Ioo_cubic zero_le_one]
    ring
  · exact integrableOn_Ioo_prod_fgm _ (by fun_prop) 1 1

/-- Closed-form formula for `nonIdenticalKendallTauOfLaws` on any sequence of FGM laws:
`τ_n = (2 / 9) * ((1 / n) * ∑_{i < n} t_i)`. -/
private theorem nonIdenticalKendallTauOfLaws_fgmLaw {t : ℕ → ℝ}
    (ht : ∀ i, t i ∈ Set.Icc (-1 : ℝ) 1) {n : ℕ} (hn : 2 ≤ n) :
    nonIdenticalKendallTauOfLaws (fun i : Fin n ↦ fgmLaw (t i)) =
      (2 / 9 : ℝ) * ((∑ i ∈ Finset.range n, t i) / (n : ℝ)) := by
  rw [nonIdenticalKendallTauOfLaws_def]
  have hpair : ∀ k m : Fin n,
      lawCrossConcordance (fun i : Fin n ↦ fgmLaw (t i)) m k =
        1 / 4 + (t k + t m) / 36 := by
    intro k m
    have heq :
        lawCrossConcordance (fun i : Fin n ↦ fgmLaw (t i)) m k =
        lawCrossConcordance (fun b : Fin 2 ↦ if b = 0 then fgmLaw (t k) else fgmLaw (t m)) 1 0 := by
      simp [lawCrossConcordance_def]
    rw [heq, lawCrossConcordance_fgmLaw (ht k) (ht m)]
  have hsum :
      (∑ k : Fin n, ∑ m ∈ Finset.univ.erase k,
        lawCrossConcordance (fun i : Fin n ↦ fgmLaw (t i)) m k) =
      ((n : ℝ) * ((n : ℝ) - 1)) / 4 +
        ((n : ℝ) - 1) * (∑ i ∈ Finset.range n, t i) / 18 := by
    simp_rw [hpair]
    have hcard : ∀ k : Fin n, (Finset.univ.erase k).card = n - 1 := fun k ↦ by
      simp [Finset.card_erase_of_mem]
    have hfin_sum : (∑ k : Fin n, t k) = ∑ i ∈ Finset.range n, t i :=
      Fin.sum_univ_eq_sum_range t n
    calc (∑ k : Fin n, ∑ m ∈ Finset.univ.erase k, (1 / 4 + (t k + t m) / 36))
        = ∑ k : Fin n, (((n - 1 : ℕ) : ℝ) * (1 / 4 + t k / 36) +
            (∑ m ∈ Finset.univ.erase k, t m) / 36) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have h1 : (∑ m ∈ Finset.univ.erase k, (1 / 4 + (t k + t m) / 36)) =
              (∑ _m ∈ Finset.univ.erase k, (1 / 4 + t k / 36)) +
              (∑ m ∈ Finset.univ.erase k, t m / 36) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun m _ ↦ by ring
          rw [h1, Finset.sum_const, hcard k, nsmul_eq_mul, ← Finset.sum_div]
      _ = ((n : ℝ) - 1) * (n : ℝ) / 4 +
          ((n : ℝ) - 1) * (∑ k : Fin n, t k) / 36 +
          (∑ k : Fin n, ∑ m ∈ Finset.univ.erase k, t m) / 36 := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div]
          have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub (Nat.one_le_of_lt hn), Nat.cast_one]
          simp_rw [hsub]
          have hleft :
              (∑ k : Fin n, ((n : ℝ) - 1) * (1 / 4 + t k / 36)) =
              ((n : ℝ) - 1) * (n : ℝ) / 4 + ((n : ℝ) - 1) * (∑ k : Fin n, t k) / 36 := by
            calc (∑ k : Fin n, ((n : ℝ) - 1) * (1 / 4 + t k / 36))
                = ((n : ℝ) - 1) * ∑ k : Fin n, (1 / 4 + t k / 36) := by
                  rw [Finset.mul_sum]
              _ = ((n : ℝ) - 1) * ((n : ℝ) / 4 + (∑ k : Fin n, t k) / 36) := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                    nsmul_eq_mul, ← Finset.sum_div]
                  ring
              _ = ((n : ℝ) - 1) * (n : ℝ) / 4 + ((n : ℝ) - 1) * (∑ k : Fin n, t k) / 36 := by ring
          rw [hleft]
      _ = ((n : ℝ) * ((n : ℝ) - 1)) / 4 +
            ((n : ℝ) - 1) * (∑ i ∈ Finset.range n, t i) / 18 := by
          have herase_sum :
              (∑ k : Fin n, ∑ m ∈ Finset.univ.erase k, t m) =
              ((n : ℝ) - 1) * (∑ k : Fin n, t k) := by
            have hswap :
                (∑ k : Fin n, ∑ m ∈ Finset.univ.erase k, t m) =
                ∑ m : Fin n, ∑ _k ∈ Finset.univ.erase m, t m := by
              rw [Finset.sum_sigma', Finset.sum_sigma']
              refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
              · intro p hp
                simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and] at hp ⊢
                exact ⟨hp.1.symm, trivial⟩
              · intro p₁ _ p₂ _ h
                cases p₁; cases p₂
                simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
                obtain ⟨rfl, rfl⟩ := h
                rfl
              · intro q hq
                simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and] at hq
                refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
                simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and]
                exact ⟨hq.1.symm, trivial⟩
              · intro p _; rfl
            rw [hswap]
            have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
              rw [Nat.cast_sub (Nat.one_le_of_lt hn), Nat.cast_one]
            calc (∑ m : Fin n, ∑ _k ∈ Finset.univ.erase m, t m)
                = ∑ m : Fin n, ((n : ℝ) - 1) * t m := by
                  refine Finset.sum_congr rfl fun m _ ↦ ?_
                  rw [Finset.sum_const, hcard m, nsmul_eq_mul, hsub]
              _ = ((n : ℝ) - 1) * (∑ k : Fin n, t k) := by
                  rw [← Finset.mul_sum]
          rw [herase_sum, hfin_sum]
          ring
  rw [hsum]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  field_simp [hn0, hn1]
  ring

/-- Block-alternating sign sequence `t_i = (-1)^{⌊log_4 i⌋}` on geometrically growing blocks
`[4^m, 4^{m+1})`. -/
private def fgmBlockSign (i : ℕ) : ℝ :=
  if Even (Nat.log 4 i) then 1 else -1

private theorem fgmBlockSign_mem_Icc (i : ℕ) : fgmBlockSign i ∈ Set.Icc (-1 : ℝ) 1 := by
  unfold fgmBlockSign
  split_ifs <;> norm_num

private theorem sum_fgmBlockSign_odd_pow (m : ℕ) :
    (1 / 2 : ℝ) * ((4 ^ (2 * m + 1) : ℕ) : ℝ) ≤
      ∑ i ∈ Finset.range (4 ^ (2 * m + 1)), fgmBlockSign i := by
  have hle_pow : 4 ^ (2 * m) ≤ 4 ^ (2 * m + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  rw [← Finset.sum_range_add_sum_Ico _ hle_pow]
  have hfirst :
      -((4 ^ (2 * m) : ℕ) : ℝ) ≤ ∑ i ∈ Finset.range (4 ^ (2 * m)), fgmBlockSign i := by
    calc -((4 ^ (2 * m) : ℕ) : ℝ)
        = ∑ _i ∈ Finset.range (4 ^ (2 * m)), (-1 : ℝ) := by simp
      _ ≤ ∑ i ∈ Finset.range (4 ^ (2 * m)), fgmBlockSign i :=
          Finset.sum_le_sum fun i _ ↦ (fgmBlockSign_mem_Icc i).1
  have hsecond :
      (∑ i ∈ Finset.Ico (4 ^ (2 * m)) (4 ^ (2 * m + 1)), fgmBlockSign i) =
        ((4 ^ (2 * m + 1) - 4 ^ (2 * m) : ℕ) : ℝ) := by
    have hconst : ∀ i ∈ Finset.Ico (4 ^ (2 * m)) (4 ^ (2 * m + 1)), fgmBlockSign i = 1 := by
      intro i hi
      rcases Finset.mem_Ico.mp hi with ⟨hlo, hhi⟩
      have hge : 2 * m ≤ Nat.log 4 i := Nat.le_log_of_pow_le (by omega) hlo
      have hne : i ≠ 0 := by
        have : 0 < 4 ^ (2 * m) := by positivity
        omega
      have hlt : Nat.log 4 i < 2 * m + 1 := Nat.log_lt_of_lt_pow hne hhi
      have hlog : Nat.log 4 i = 2 * m := by omega
      simp [fgmBlockSign, hlog]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  have hcast_sub :
      ((4 ^ (2 * m + 1) - 4 ^ (2 * m) : ℕ) : ℝ) =
      ((4 ^ (2 * m + 1) : ℕ) : ℝ) - ((4 ^ (2 * m) : ℕ) : ℝ) :=
    Nat.cast_sub hle_pow
  have hpow_succ : ((4 ^ (2 * m + 1) : ℕ) : ℝ) = 4 * ((4 ^ (2 * m) : ℕ) : ℝ) := by
    rw [pow_succ]
    push_cast
    ring
  linarith

private theorem sum_fgmBlockSign_even_pow (m : ℕ) :
    (∑ i ∈ Finset.range (4 ^ (2 * m + 2)), fgmBlockSign i) ≤
      -(1 / 2 : ℝ) * ((4 ^ (2 * m + 2) : ℕ) : ℝ) := by
  have hle_pow : 4 ^ (2 * m + 1) ≤ 4 ^ (2 * m + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  rw [← Finset.sum_range_add_sum_Ico _ hle_pow]
  have hfirst :
      (∑ i ∈ Finset.range (4 ^ (2 * m + 1)), fgmBlockSign i) ≤
        ((4 ^ (2 * m + 1) : ℕ) : ℝ) := by
    calc (∑ i ∈ Finset.range (4 ^ (2 * m + 1)), fgmBlockSign i)
        ≤ ∑ _i ∈ Finset.range (4 ^ (2 * m + 1)), (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ (fgmBlockSign_mem_Icc i).2
      _ = ((4 ^ (2 * m + 1) : ℕ) : ℝ) := by simp
  have hsecond :
      (∑ i ∈ Finset.Ico (4 ^ (2 * m + 1)) (4 ^ (2 * m + 2)), fgmBlockSign i) =
        -((4 ^ (2 * m + 2) - 4 ^ (2 * m + 1) : ℕ) : ℝ) := by
    have hconst : ∀ i ∈ Finset.Ico (4 ^ (2 * m + 1)) (4 ^ (2 * m + 2)), fgmBlockSign i = -1 := by
      intro i hi
      rcases Finset.mem_Ico.mp hi with ⟨hlo, hhi⟩
      have hge : 2 * m + 1 ≤ Nat.log 4 i := Nat.le_log_of_pow_le (by omega) hlo
      have hne : i ≠ 0 := by
        have : 0 < 4 ^ (2 * m + 1) := by positivity
        omega
      have hlt : Nat.log 4 i < 2 * m + 2 := Nat.log_lt_of_lt_pow hne hhi
      have hlog : Nat.log 4 i = 2 * m + 1 := by omega
      have hnot_even : ¬ Even (2 * m + 1) := by simp
      simp [fgmBlockSign, hlog, hnot_even]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_neg_one]
  have hcast_sub :
      ((4 ^ (2 * m + 2) - 4 ^ (2 * m + 1) : ℕ) : ℝ) =
      ((4 ^ (2 * m + 2) : ℕ) : ℝ) - ((4 ^ (2 * m + 1) : ℕ) : ℝ) :=
    Nat.cast_sub hle_pow
  have hpow_succ : ((4 ^ (2 * m + 2) : ℕ) : ℝ) = 4 * ((4 ^ (2 * m + 1) : ℕ) : ℝ) := by
    rw [pow_succ]
    push_cast
    ring
  linarith

/-- **Errata Counterexample 2 (refuting unconditioned full-sequence convergence in Theorem 2.2,
lines 225–241 of `arXiv:2603.25055v1`)**:
There exists an explicit sequence `P : ℕ → Measure (ℝ × ℝ)` of atom-free bivariate probability
measures (Farlie–Gumbel–Morgenstern distributions with parameters alternating between `+1` and `-1`
on blocks `[4^m, 4^{m+1})`) for which `τ_n` takes values `≥ 1/9` and `≤ -1/9` infinitely often,
and therefore `τ_n` does not converge as `n → ∞`. -/
theorem exists_nonIdenticalKendallTauOfLaws_not_tendsto :
    ∃ (P : ℕ → Measure (ℝ × ℝ)) (_ : ∀ k, IsProbabilityMeasure (P k))
      (_ : ∀ k, NullSingletonClass (P k)),
      (∀ m : ℕ, 1 / 9 ≤ nonIdenticalKendallTauOfLaws (fun i : Fin (4 ^ (2 * m + 1)) ↦ P i)) ∧
      (∀ m : ℕ, nonIdenticalKendallTauOfLaws (fun i : Fin (4 ^ (2 * m + 2)) ↦ P i) ≤ -(1 / 9)) ∧
      ¬ ∃ τ : ℝ, Tendsto (fun n ↦ nonIdenticalKendallTauOfLaws (fun i : Fin n ↦ P i))
        atTop (𝓝 τ) := by
  let P : ℕ → Measure (ℝ × ℝ) := fun k ↦ fgmLaw (fgmBlockSign k)
  have hprob : ∀ k, IsProbabilityMeasure (P k) := fun k ↦
    isProbabilityMeasure_fgmLaw (fgmBlockSign_mem_Icc k)
  have hatom : ∀ k, NullSingletonClass (P k) := fun k ↦
    nullSingletonClass_fgmLaw (fgmBlockSign k)
  have hge :
      ∀ m : ℕ, 1 / 9 ≤ nonIdenticalKendallTauOfLaws (fun i : Fin (4 ^ (2 * m + 1)) ↦ P i) := by
    intro m
    have hn : 2 ≤ 4 ^ (2 * m + 1) := by
      calc 2 ≤ 4 ^ 1 := by norm_num
        _ ≤ 4 ^ (2 * m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [nonIdenticalKendallTauOfLaws_fgmLaw fgmBlockSign_mem_Icc hn]
    have hpos : (0 : ℝ) < ((4 ^ (2 * m + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
    have hsum := sum_fgmBlockSign_odd_pow m
    have hdiv : (1 / 2 : ℝ) ≤
        (∑ i ∈ Finset.range (4 ^ (2 * m + 1)), fgmBlockSign i) /
          ((4 ^ (2 * m + 1) : ℕ) : ℝ) := by
      rw [le_div_iff₀ hpos]
      exact hsum
    linarith
  have hle :
      ∀ m : ℕ, nonIdenticalKendallTauOfLaws (fun i : Fin (4 ^ (2 * m + 2)) ↦ P i) ≤ -(1 / 9) := by
    intro m
    have hn : 2 ≤ 4 ^ (2 * m + 2) := by
      calc 2 ≤ 4 ^ 2 := by norm_num
        _ ≤ 4 ^ (2 * m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [nonIdenticalKendallTauOfLaws_fgmLaw fgmBlockSign_mem_Icc hn]
    have hpos : (0 : ℝ) < ((4 ^ (2 * m + 2) : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
    have hsum := sum_fgmBlockSign_even_pow m
    have hdiv :
        (∑ i ∈ Finset.range (4 ^ (2 * m + 2)), fgmBlockSign i) /
          ((4 ^ (2 * m + 2) : ℕ) : ℝ) ≤ -(1 / 2 : ℝ) := by
      rw [div_le_iff₀ hpos]
      exact hsum
    linarith
  refine ⟨P, hprob, hatom, hge, hle, ?_⟩
  rintro ⟨τ, hlim⟩
  have hmono1 : StrictMono (fun m : ℕ ↦ 4 ^ (2 * m + 1)) := fun a b hab ↦
    Nat.pow_lt_pow_right (by omega) (by omega)
  have hmono2 : StrictMono (fun m : ℕ ↦ 4 ^ (2 * m + 2)) := fun a b hab ↦
    Nat.pow_lt_pow_right (by omega) (by omega)
  have hsub1 : Tendsto (fun m : ℕ ↦
      nonIdenticalKendallTauOfLaws (fun i : Fin (4 ^ (2 * m + 1)) ↦ P i)) atTop (𝓝 τ) :=
    hlim.comp hmono1.tendsto_atTop
  have hsub2 : Tendsto (fun m : ℕ ↦
      nonIdenticalKendallTauOfLaws (fun i : Fin (4 ^ (2 * m + 2)) ↦ P i)) atTop (𝓝 τ) :=
    hlim.comp hmono2.tendsto_atTop
  have hτ_ge : 1 / 9 ≤ τ := ge_of_tendsto hsub1 (Eventually.of_forall hge)
  have hτ_le : τ ≤ -(1 / 9) := le_of_tendsto hsub2 (Eventually.of_forall hle)
  linarith

end Papers.arxiv_2603_25055
