module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kupavskii, Fedor Noskov, Georgy
   Sokolov, Nikolai Terekhov, "Families that intersect in an arithmetic progression",
   arXiv:2610.26243 (v1), https://arxiv.org/abs/2610.26243. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2610_26243/README.md.
-/

public import Papers.arxiv_2610_26243.LocalIdentities
public import PaperLib.Combinatorics.SetFamily.ArithmeticProgression
public import Mathlib.Probability.Process.Filtration

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 (Part I): Filtration, Adaptive Deletion Rules, and Survival Recursion

Defines the joint sample space `APIntersecting.AdaptiveOutcome` of `(X, Z)` pairs with `Z ⊆ X`,
the coordinate filtration `APIntersecting.cubeFiltration`, the recursive adaptive deletion
probabilities `APIntersecting.coordDelProb` (`p_i`), branch survival expectations
`APIntersecting.branchSurvive` (`W_{i-1}^{(0)}, W_{i-1}^{(1)}`), relative gaps
`APIntersecting.relGap` (`r_i`), and survival probabilities `APIntersecting.surviveProb` (`W_i`),
and proves the recursion and strict positivity of `W_i` (Lemma ).

## Main declarations

- `APIntersecting.AdaptiveOutcome`, `APIntersecting.sampleSet`, `APIntersecting.deletionSet`,
  `APIntersecting.deletionSet_subset`, `APIntersecting.prefixFilter`,
  `APIntersecting.deletionPrefix`, `APIntersecting.cubeFiltration`.
- `APIntersecting.prefixWeight`, `APIntersecting.sum_prefixWeight_eq_one`,
  `APIntersecting.sum_prefixWeight_subset`, `APIntersecting.sum_prefixWeight_mul_prefixFilter`,
  `APIntersecting.surviveRaw`, `APIntersecting.branchSurviveRaw`, `APIntersecting.relGapStep`,
  `APIntersecting.stepProbs`.
- `APIntersecting.coordDelProb`, `APIntersecting.surviveProb`,
  `APIntersecting.branchSurvive`, `APIntersecting.relGap`.
- `APIntersecting.relGap_mem_Icc`, `APIntersecting.surviveProb_zero`,
  `APIntersecting.surviveProb_succ`, `APIntersecting.surviveProb_eq_self_of_le`,
  `APIntersecting.surviveProb_eq_sum_prefixWeight`,
  `APIntersecting.branchSurvive_eq_sum_prefixWeight`,
  `APIntersecting.surviveProb_pos`, `APIntersecting.coordDelProb_eq_ite`.

## Source correspondence

From `Families_that_intersect_in_an_arithmetic_progression.tex`
(`arXiv:2610.26243v1`, ):

- Filtration and deletion prefixes (lines 226–235): `APIntersecting.cubeFiltration`,
  `APIntersecting.deletionPrefix`.
- Branch probabilities and relative gap ,
  (lines 239–264): `APIntersecting.branchSurvive`, `APIntersecting.relGap`,
  `APIntersecting.branchSurvive_false_eq`, `APIntersecting.branchSurvive_true_eq`.
- Adaptive inclusion probability  (lines 280–290):
  `APIntersecting.coordDelProb`, `APIntersecting.coordDelProb_eq_ite`.
- Survival recursion and positivity ,
  (lines 300–329): `APIntersecting.surviveProb_zero`, `APIntersecting.surviveProb_succ`,
  `APIntersecting.surviveProb_pos`.

## Formalization Notes

None.
-/

@[expose] public section

namespace APIntersecting

open MeasureTheory

/-! ### 1. Sample space, prefix filters, and coordinate filtration -/

section SampleSpace

/-- Sample space of pairs `(X, Z)` of subsets of `Fin n` satisfying `Z ⊆ X`. -/
abbrev AdaptiveOutcome (n : ℕ) : Type :=
  {p : Finset (Fin n) × Finset (Fin n) // p.2 ⊆ p.1}

/-- The ambient random subset `X(ω)` on `AdaptiveOutcome n`. -/
def sampleSet {n : ℕ} (ω : AdaptiveOutcome n) : Finset (Fin n) := ω.1.1

/-- Definitional unfolding of `APIntersecting.sampleSet`. -/
theorem sampleSet_def {n : ℕ} (ω : AdaptiveOutcome n) : sampleSet ω = ω.1.1 := rfl

/-- The deletion random subset `Z(ω)` on `AdaptiveOutcome n`. -/
def deletionSet {n : ℕ} (ω : AdaptiveOutcome n) : Finset (Fin n) := ω.1.2

/-- Definitional unfolding of `APIntersecting.deletionSet`. -/
theorem deletionSet_def {n : ℕ} (ω : AdaptiveOutcome n) : deletionSet ω = ω.1.2 := rfl

/-- Deterministically, `Z(ω) ⊆ X(ω)` for every outcome `ω`. -/
theorem deletionSet_subset {n : ℕ} (ω : AdaptiveOutcome n) : deletionSet ω ⊆ sampleSet ω := ω.2

/-- Restricts `x : Finset (Fin n)` to coordinates strictly below `i`. -/
def prefixFilter {n : ℕ} (i : ℕ) (x : Finset (Fin n)) : Finset (Fin n) :=
  x.filter (fun j : Fin n ↦ j.1 < i)

/-- Definitional unfolding of `APIntersecting.prefixFilter`. -/
theorem prefixFilter_def {n : ℕ} (i : ℕ) (x : Finset (Fin n)) :
    prefixFilter i x = x.filter (fun j : Fin n ↦ j.1 < i) := rfl

/-- Membership characterization for `APIntersecting.prefixFilter`. -/
@[simp, grind =]
theorem mem_prefixFilter {n : ℕ} {i : ℕ} {x : Finset (Fin n)} {j : Fin n} :
    j ∈ prefixFilter i x ↔ j ∈ x ∧ j.1 < i := by
  simp [prefixFilter_def]

/-- `prefixFilter 0 x` is empty. -/
@[simp]
theorem prefixFilter_zero {n : ℕ} (x : Finset (Fin n)) : prefixFilter 0 x = ∅ := by
  ext j; simp

/-- When `n ≤ i`, `prefixFilter i x = x`. -/
theorem prefixFilter_of_le {n i : ℕ} (hi : n ≤ i) (x : Finset (Fin n)) :
    prefixFilter i x = x := by
  ext j; simp only [mem_prefixFilter, and_iff_left_iff_imp]; intro _; exact lt_of_lt_of_le j.isLt hi

/-- Nested `prefixFilter` idempotence for `i ≤ j`. -/
theorem prefixFilter_prefixFilter {n i j : ℕ} (hij : i ≤ j) (x : Finset (Fin n)) :
    prefixFilter i (prefixFilter j x) = prefixFilter i x := by
  ext k; simp only [mem_prefixFilter]; exact ⟨fun ⟨⟨hkx, _⟩, hki⟩ ↦ ⟨hkx, hki⟩,
    fun ⟨hkx, hki⟩ ↦ ⟨⟨hkx, lt_of_lt_of_le hki hij⟩, hki⟩⟩

/-- Equality of `prefixFilter i` holds iff membership on coordinates `< i` agrees. -/
theorem prefixFilter_eq_iff {n i : ℕ} {x' x : Finset (Fin n)} :
    prefixFilter i x' = prefixFilter i x ↔ ∀ j : Fin n, j.1 < i → (j ∈ x' ↔ j ∈ x) := by
  simp only [Finset.ext_iff, mem_prefixFilter]
  exact ⟨fun h j hj ↦ by simpa [hj] using h j,
    fun h j ↦ by by_cases hj : j.1 < i <;> simp [hj, h]⟩

/-- Erasing coordinate `k` with `i ≤ k.1` preserves `prefixFilter i`. -/
theorem prefixFilter_erase_of_le {n i : ℕ} {k : Fin n} (hk : i ≤ k.1) (x : Finset (Fin n)) :
    prefixFilter i (x.erase k) = prefixFilter i x := by
  rw [prefixFilter_eq_iff]; intro j hj
  have hne : j ≠ k := fun hEq ↦ by subst hEq; omega
  simp [Finset.mem_erase, hne]

/-- Inserting coordinate `k` with `i ≤ k.1` preserves `prefixFilter i`. -/
theorem prefixFilter_insert_of_le {n i : ℕ} {k : Fin n} (hk : i ≤ k.1) (x : Finset (Fin n)) :
    prefixFilter i (insert k x) = prefixFilter i x := by
  rw [prefixFilter_eq_iff]; intro j hj
  have hne : j ≠ k := fun hEq ↦ by subst hEq; omega
  simp [Finset.mem_insert, hne]

/-- Prefix equality at `i + 1` splits into prefix equality at `i` and bit `i`. -/
theorem prefixFilter_succ_eq_iff {n i : ℕ} (hi : i < n) {x' x : Finset (Fin n)} :
    prefixFilter (i + 1) x' = prefixFilter (i + 1) x ↔
      prefixFilter i x' = prefixFilter i x ∧ (⟨i, hi⟩ ∈ x' ↔ ⟨i, hi⟩ ∈ x) := by
  simp only [prefixFilter_eq_iff]
  constructor
  · intro h
    refine ⟨fun j hj ↦ h j (Nat.lt_succ_of_lt hj), h ⟨i, hi⟩ (Nat.lt_succ_self i)⟩
  · intro ⟨hpre, hbit⟩ j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | hjeq
    · exact hpre j hjlt
    · have hjk : j = ⟨i, hi⟩ := Fin.ext hjeq
      simpa [hjk] using hbit

/-- The `i`-th deletion prefix `Z^{(i)} := Z ∩ {j | j < i}`. -/
def deletionPrefix {n : ℕ} (i : ℕ) (ω : AdaptiveOutcome n) : Finset (Fin n) :=
  prefixFilter i (deletionSet ω)

/-- Definitional unfolding of `APIntersecting.deletionPrefix`. -/
theorem deletionPrefix_def {n : ℕ} (i : ℕ) (ω : AdaptiveOutcome n) :
    deletionPrefix i ω = prefixFilter i (deletionSet ω) := rfl

/-- Membership characterization for `APIntersecting.deletionPrefix`. -/
@[simp, grind =]
theorem mem_deletionPrefix {n : ℕ} {i : ℕ} {ω : AdaptiveOutcome n} {j : Fin n} :
    j ∈ deletionPrefix i ω ↔ j ∈ deletionSet ω ∧ j.1 < i := by
  simp [deletionPrefix_def]

/-- `deletionPrefix i ω` is contained in `sampleSet ω`. -/
theorem deletionPrefix_subset_sampleSet {n : ℕ} (i : ℕ) (ω : AdaptiveOutcome n) :
    deletionPrefix i ω ⊆ sampleSet ω :=
  (Finset.filter_subset _ _).trans (deletionSet_subset ω)

/-- At `i = 0`, `deletionPrefix 0 ω = ∅`. -/
@[simp]
theorem deletionPrefix_zero {n : ℕ} (ω : AdaptiveOutcome n) : deletionPrefix 0 ω = ∅ :=
  prefixFilter_zero _

/-- When `n ≤ i`, `deletionPrefix i ω = deletionSet ω`. -/
theorem deletionPrefix_of_le {n i : ℕ} (hi : n ≤ i) (ω : AdaptiveOutcome n) :
    deletionPrefix i ω = deletionSet ω :=
  prefixFilter_of_le hi _

/-- The coordinate filtration `ℱ_i = σ(X_0, ..., X_{i-1})` on `AdaptiveOutcome n`. -/
def cubeFiltration (n : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (AdaptiveOutcome n)) where
  seq i := MeasurableSpace.comap (fun ω : AdaptiveOutcome n ↦ prefixFilter i (sampleSet ω))
    inferInstance
  mono' i j hij := by
    have hcomp : (fun ω : AdaptiveOutcome n ↦ prefixFilter i (sampleSet ω)) =
        (fun s : Finset (Fin n) ↦ prefixFilter i s) ∘
          (fun ω : AdaptiveOutcome n ↦ prefixFilter j (sampleSet ω)) := by
      funext ω; exact (prefixFilter_prefixFilter hij (sampleSet ω)).symm
    change MeasurableSpace.comap (fun ω : AdaptiveOutcome n ↦ prefixFilter i (sampleSet ω))
      inferInstance ≤ _
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_of_countable _).comap_le
  le' _ := (measurable_of_countable _).comap_le

/-- Definitional characterization of `APIntersecting.cubeFiltration`. -/
theorem cubeFiltration_apply (n i : ℕ) :
    (cubeFiltration n i : MeasurableSpace (AdaptiveOutcome n)) = MeasurableSpace.comap
      (fun ω : AdaptiveOutcome n ↦ prefixFilter i (sampleSet ω)) inferInstance := rfl

/-- At `i = 0`, `cubeFiltration n 0 = ⊥`. -/
theorem cubeFiltration_zero_eq_bot (n : ℕ) : cubeFiltration n 0 = ⊥ := by
  rw [cubeFiltration_apply]
  have hconst : (fun ω : AdaptiveOutcome n ↦ prefixFilter 0 (sampleSet ω)) = fun _ ↦ ∅ := by
    funext ω; exact prefixFilter_zero _
  rw [hconst]
  exact MeasurableSpace.comap_const ∅

/-- When `n ≤ i`, `cubeFiltration n i = σ(sampleSet)`. -/
theorem cubeFiltration_eq_comap_sampleSet {n i : ℕ} (hi : n ≤ i) :
    (cubeFiltration n i : MeasurableSpace (AdaptiveOutcome n)) =
      MeasurableSpace.comap sampleSet inferInstance := by
  rw [cubeFiltration_apply]
  congr 1
  funext ω
  exact prefixFilter_of_le hi (sampleSet ω)

/-- Any real function factoring through `prefixFilter i (sampleSet ω)` is
`cubeFiltration n i`-strongly measurable. -/
theorem stronglyMeasurable_prefixFilter {n : ℕ} (i : ℕ) (f : Finset (Fin n) → ℝ) :
    StronglyMeasurable[cubeFiltration n i] (fun ω : AdaptiveOutcome n ↦
      f (prefixFilter i (sampleSet ω))) := by
  have hbase : @Measurable (AdaptiveOutcome n) (Finset (Fin n)) (cubeFiltration n i) inferInstance
      (fun ω : AdaptiveOutcome n ↦ prefixFilter i (sampleSet ω)) := by
    rw [cubeFiltration_apply]
    exact @Measurable.of_comap_le _ _ _ _ _ le_rfl
  exact ((measurable_of_countable f).comp hbase).stronglyMeasurable

end SampleSpace

/-! ### 2. Prefix weights, recursive survival probabilities, and Lemma `lem:W-recursion` -/

section RecursiveProcess

/-- Joint inclusion-exclusion product weight of `z` up to prefix `i` under inclusion schedule
`ps` at `x`. Coordinates `j ≥ i` force `j ∉ z`. -/
def prefixWeight {n : ℕ} (ps : ℕ → Finset (Fin n) → ℝ) (i : ℕ)
    (x z : Finset (Fin n)) : ℝ :=
  ∏ j : Fin n,
    if j.1 < i then
      if j ∈ z then ps j.1 x else 1 - ps j.1 x
    else
      if j ∈ z then 0 else 1

/-- Definitional unfolding of `APIntersecting.prefixWeight`. -/
theorem prefixWeight_def {n : ℕ} (ps : ℕ → Finset (Fin n) → ℝ) (i : ℕ)
    (x z : Finset (Fin n)) :
    prefixWeight ps i x z = ∏ j : Fin n,
      if j.1 < i then
        if j ∈ z then ps j.1 x else 1 - ps j.1 x
      else
        if j ∈ z then 0 else 1 := rfl

/-- If `z` contains a coordinate `j` with `i ≤ j.1`, then `prefixWeight ps i x z = 0`. -/
theorem prefixWeight_eq_zero_of_mem {n : ℕ} (ps : ℕ → Finset (Fin n) → ℝ) {i : ℕ}
    {x z : Finset (Fin n)} {j : Fin n} (hjz : j ∈ z) (hji : i ≤ j.1) :
    prefixWeight ps i x z = 0 := by
  rw [prefixWeight_def]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [not_lt.mpr hji, hjz])

/-- If `ps j x ∈ [0, 1]` for all `j < i`, then `0 ≤ prefixWeight ps i x z`. -/
theorem prefixWeight_nonneg {n : ℕ} {ps : ℕ → Finset (Fin n) → ℝ} {i : ℕ} {x : Finset (Fin n)}
    (hps : ∀ j < i, 0 ≤ ps j x ∧ ps j x ≤ 1) (z : Finset (Fin n)) :
    0 ≤ prefixWeight ps i x z := by
  rw [prefixWeight_def]
  refine Finset.prod_nonneg fun j _ ↦ ?_
  split_ifs with hji hjz
  · exact (hps j.1 hji).1
  · linarith [(hps j.1 hji).2]
  · exact le_rfl
  · norm_num

/-- `prefixWeight ps i x z` depends only on `ps j x` for `j < i`. -/
theorem prefixWeight_congr {n : ℕ} {ps₁ ps₂ : ℕ → Finset (Fin n) → ℝ} {i : ℕ}
    {x₁ x₂ : Finset (Fin n)} (hps : ∀ j < i, ps₁ j x₁ = ps₂ j x₂) (z : Finset (Fin n)) :
    prefixWeight ps₁ i x₁ z = prefixWeight ps₂ i x₂ z := by
  rw [prefixWeight_def, prefixWeight_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  split_ifs with hji _
  · exact hps j.1 hji
  · rw [hps j.1 hji]
  · rfl
  · rfl

/-- For every `i` and `x`, the weights `prefixWeight ps i x z` sum to `1` over all `z`. -/
theorem sum_prefixWeight_eq_one {n : ℕ} (ps : ℕ → Finset (Fin n) → ℝ) (i : ℕ)
    (x : Finset (Fin n)) : ∑ z : Finset (Fin n), prefixWeight ps i x z = 1 := by
  classical
  let f : Fin n → ℝ := fun j ↦ if j.1 < i then ps j.1 x else 0
  let g : Fin n → ℝ := fun j ↦ if j.1 < i then 1 - ps j.1 x else 1
  have hterm : ∀ z : Finset (Fin n),
      prefixWeight ps i x z = (∏ j ∈ z, f j) * (∏ j ∈ Finset.univ \ z, g j) := fun z ↦ by
    rw [prefixWeight_def, ← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ)
      (p := fun j ↦ j ∈ z)]
    have hf1 : Finset.univ.filter (fun j : Fin n ↦ j ∈ z) = z := by ext; simp
    have hf2 : Finset.univ.filter (fun j : Fin n ↦ j ∉ z) = Finset.univ \ z := by ext; simp
    rw [hf1, hf2]
    congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjz : j ∈ z := Finset.mem_coe.mp hj
      by_cases hji : j.1 < i <;> simp [f, hji, hjz]
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjz : j ∉ z := (Finset.mem_sdiff.mp hj).2
      by_cases hji : j.1 < i <;> simp [g, hji, hjz]
  simp_rw [hterm]
  rw [← Finset.powerset_univ, ← Finset.prod_add f g Finset.univ]
  exact Finset.prod_eq_one fun j _ ↦ by by_cases hji : j.1 < i <;> simp [f, g, hji]

/-- Marginalizing `prefixWeight ps n x` on coordinates `∉ S` yields `∏ j ∈ S, ps j.1 x`. -/
theorem sum_prefixWeight_subset {n : ℕ} (ps : ℕ → Finset (Fin n) → ℝ)
    (x S : Finset (Fin n)) :
    ∑ z : Finset (Fin n), prefixWeight ps n x z * (if S ⊆ z then (1 : ℝ) else 0) =
      ∏ j ∈ S, ps j.1 x := by
  classical
  let f : Fin n → ℝ := fun j ↦ ps j.1 x
  let g : Fin n → ℝ := fun j ↦ 1 - ps j.1 x
  have hterm : ∀ z : Finset (Fin n),
      prefixWeight ps n x z = (∏ j ∈ z, f j) * (∏ j ∈ Finset.univ \ z, g j) := fun z ↦ by
    rw [prefixWeight_def, ← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ)
      (p := fun j ↦ j ∈ z)]
    have hf1 : Finset.univ.filter (fun j : Fin n ↦ j ∈ z) = z := by ext; simp
    have hf2 : Finset.univ.filter (fun j : Fin n ↦ j ∉ z) = Finset.univ \ z := by ext; simp
    rw [hf1, hf2]
    congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjz : j ∈ z := Finset.mem_coe.mp hj
      simp [f, j.isLt, hjz]
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjz : j ∉ z := (Finset.mem_sdiff.mp hj).2
      simp [g, j.isLt, hjz]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : Finset (Fin n) ↦ S ⊆ z)]
  have hzero : ∑ z ∈ Finset.univ.filter (fun z : Finset (Fin n) ↦ ¬ S ⊆ z),
      prefixWeight ps n x z * (if S ⊆ z then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun z hz ↦ by
      rw [ite_eq_right (Finset.mem_filter.mp hz).2, mul_zero]
  rw [hzero, add_zero]
  have hsplit : (∑ z ∈ Finset.univ.filter (fun z : Finset (Fin n) ↦ S ⊆ z),
      prefixWeight ps n x z * (if S ⊆ z then (1 : ℝ) else 0)) =
      (∏ j ∈ S, f j) * ∑ t ∈ (Finset.univ \ S).powerset,
        (∏ j ∈ t, f j) * (∏ j ∈ (Finset.univ \ S) \ t, g j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun z ↦ z \ S) (fun t ↦ S ∪ t) ?_ ?_ ?_ ?_ ?_
    · intro z _
      exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr
        (Finset.sdiff_subset_sdiff (Finset.subset_univ z) Finset.Subset.rfl))
    · intro t _
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.subset_union_left⟩)
    · intro z hz
      exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp hz).2
    · intro t ht
      have hts : t ⊆ Finset.univ \ S := Finset.mem_powerset.mp ht
      exact Finset.union_sdiff_cancel_left (Finset.disjoint_left.mpr fun j hjS hjt ↦
        (Finset.mem_sdiff.mp (hts hjt)).2 hjS)
    · intro z hz
      have hSz : S ⊆ z := (Finset.mem_filter.mp hz).2
      rw [ite_eq_left hSz, mul_one, hterm z]
      have hdisj : Disjoint S (z \ S) := Finset.disjoint_left.mpr fun j hjS hjzS ↦
        (Finset.mem_sdiff.mp hjzS).2 hjS
      have hpart1 : z = S ∪ (z \ S) := (Finset.union_sdiff_of_subset hSz).symm
      have hpart2 : Finset.univ \ z = (Finset.univ \ S) \ (z \ S) := by
        ext j; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
      rw [show (∏ j ∈ z, f j) * ∏ j ∈ Finset.univ \ z, g j =
          ((∏ j ∈ S, f j) * ∏ j ∈ z \ S, f j) * ∏ j ∈ (Finset.univ \ S) \ (z \ S), g j by
        conv_lhs =>
          rw [hpart2]
          lhs
          rw [hpart1, Finset.prod_union hdisj]]
      ring
  have hprod1 : ∏ j ∈ Finset.univ \ S, (f j + g j) = 1 :=
    Finset.prod_eq_one fun j _ ↦ by dsimp [f, g]; ring
  rw [hsplit, ← Finset.prod_add f g (Finset.univ \ S), hprod1, mul_one]

/-- One-step peeling of `prefixWeight` at coordinate `k = ⟨i, hi⟩`: splits a sum over all `z`
into `k ∈ z` and `k ∉ z`. -/
theorem sum_prefixWeight_succ {n : ℕ} (ps : ℕ → Finset (Fin n) → ℝ) {i : ℕ} (hi : i < n)
    (x : Finset (Fin n)) (F : Finset (Fin n) → ℝ) :
    ∑ z : Finset (Fin n), prefixWeight ps (i + 1) x z * F z =
      ps i x * (∑ z : Finset (Fin n), prefixWeight ps i x z * F (insert ⟨i, hi⟩ z)) +
        (1 - ps i x) * (∑ z : Finset (Fin n), prefixWeight ps i x z * F z) := by
  classical
  let k : Fin n := ⟨i, hi⟩
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : Finset (Fin n) ↦ k ∈ z)]
  have h1 : (∑ z ∈ Finset.univ.filter (fun z : Finset (Fin n) ↦ k ∈ z),
      prefixWeight ps (i + 1) x z * F z) =
      ps i x * ∑ z : Finset (Fin n), prefixWeight ps i x z * F (insert k z) := by
    have hbij : (∑ z ∈ Finset.univ.filter (fun z : Finset (Fin n) ↦ k ∈ z),
        prefixWeight ps (i + 1) x z * F z) =
        ∑ z₀ ∈ Finset.univ.filter (fun z₀ : Finset (Fin n) ↦ k ∉ z₀),
          ps i x * (prefixWeight ps i x z₀ * F (insert k z₀)) := by
      refine Finset.sum_nbij' (fun z ↦ z.erase k) (fun z₀ ↦ insert k z₀) ?_ ?_ ?_ ?_ ?_
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact Finset.notMem_erase k z
      · intro z₀ hz₀
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₀ ⊢
        exact Finset.mem_insert_self k z₀
      · intro z hz
        exact Finset.insert_erase (Finset.mem_filter.mp hz).2
      · intro z₀ hz₀
        exact Finset.erase_insert (Finset.mem_filter.mp hz₀).2
      · intro z hz
        have hkz : k ∈ z := (Finset.mem_filter.mp hz).2
        have hk_not : k ∉ z.erase k := Finset.notMem_erase k z
        rw [Finset.insert_erase hkz, prefixWeight_def, prefixWeight_def,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
        have hk_fac1 : (if k.1 < i + 1 then (if k ∈ z then ps k.1 x else 1 - ps k.1 x)
            else (if k ∈ z then 0 else 1)) = ps i x := by
          have hklt : k.1 < i + 1 := Nat.lt_succ_self i
          simp [k, hklt, hkz]
        have hk_fac0 : (if k.1 < i then (if k ∈ z.erase k then ps k.1 x else 1 - ps k.1 x)
            else (if k ∈ z.erase k then 0 else 1)) = 1 := by
          have hknlt : ¬ k.1 < i := by simp [k]
          simp [hknlt, hk_not]
        have hrest : (∏ j ∈ Finset.univ.erase k,
            if j.1 < i + 1 then (if j ∈ z then ps j.1 x else 1 - ps j.1 x)
            else (if j ∈ z then 0 else 1)) =
            ∏ j ∈ Finset.univ.erase k,
            if j.1 < i then (if j ∈ z.erase k then ps j.1 x else 1 - ps j.1 x)
            else (if j ∈ z.erase k then 0 else 1) := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hne : j ≠ k := (Finset.mem_erase.mp hj).1
          have hlt_iff : j.1 < i + 1 ↔ j.1 < i := by
            have hval : j.1 ≠ i := fun h ↦ hne (Fin.ext h)
            omega
          simp [hlt_iff, Finset.mem_erase, hne]
        rw [hk_fac1, hk_fac0, one_mul, hrest]
        ring
    rw [hbij, ← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z₀ : Finset (Fin n) ↦ k ∈ z₀)]
    have hzero : ∑ z₀ ∈ Finset.univ.filter (fun z₀ : Finset (Fin n) ↦ k ∈ z₀),
        prefixWeight ps i x z₀ * F (insert k z₀) = 0 :=
      Finset.sum_eq_zero fun z₀ hz₀ ↦ by
        rw [prefixWeight_eq_zero_of_mem ps (Finset.mem_filter.mp hz₀).2 (by simp [k]), zero_mul]
    rw [hzero, zero_add]
  have h2 : (∑ z ∈ Finset.univ.filter (fun z : Finset (Fin n) ↦ k ∉ z),
      prefixWeight ps (i + 1) x z * F z) =
      (1 - ps i x) * ∑ z : Finset (Fin n), prefixWeight ps i x z * F z := by
    have hterm : ∀ z ∈ Finset.univ.filter (fun z : Finset (Fin n) ↦ k ∉ z),
        prefixWeight ps (i + 1) x z * F z =
          (1 - ps i x) * (prefixWeight ps i x z * F z) := fun z hz ↦ by
      have hkz : k ∉ z := (Finset.mem_filter.mp hz).2
      rw [prefixWeight_def, prefixWeight_def,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      have hk_fac1 : (if k.1 < i + 1 then (if k ∈ z then ps k.1 x else 1 - ps k.1 x)
          else (if k ∈ z then 0 else 1)) = 1 - ps i x := by
        have hklt : k.1 < i + 1 := Nat.lt_succ_self i
        simp [k, hklt, hkz]
      have hk_fac0 : (if k.1 < i then (if k ∈ z then ps k.1 x else 1 - ps k.1 x)
          else (if k ∈ z then 0 else 1)) = 1 := by
        have hknlt : ¬ k.1 < i := by simp [k]
        simp [hknlt, hkz]
      have hrest : (∏ j ∈ Finset.univ.erase k,
          if j.1 < i + 1 then (if j ∈ z then ps j.1 x else 1 - ps j.1 x)
          else (if j ∈ z then 0 else 1)) =
          ∏ j ∈ Finset.univ.erase k,
          if j.1 < i then (if j ∈ z then ps j.1 x else 1 - ps j.1 x)
          else (if j ∈ z then 0 else 1) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hne : j ≠ k := (Finset.mem_erase.mp hj).1
        have hlt_iff : j.1 < i + 1 ↔ j.1 < i := by
          have hval : j.1 ≠ i := fun h ↦ hne (Fin.ext h)
          omega
        simp [hlt_iff]
      rw [hk_fac1, hk_fac0, one_mul, hrest]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : Finset (Fin n) ↦ k ∈ z)]
    have hzero : ∑ z ∈ Finset.univ.filter (fun z : Finset (Fin n) ↦ k ∈ z),
        prefixWeight ps i x z * F z = 0 :=
      Finset.sum_eq_zero fun z hz ↦ by
        rw [prefixWeight_eq_zero_of_mem ps (Finset.mem_filter.mp hz).2 (by simp [k]), zero_mul]
    rw [hzero, zero_add]
  rw [h1, h2]

/-- Marginalizing `prefixWeight ps m x` onto coordinates `< i` for `i ≤ m ≤ n`. -/
theorem sum_prefixWeight_mul_prefixFilter {n : ℕ} (ps : ℕ → Finset (Fin n) → ℝ)
    {i m : ℕ} (him : i ≤ m) (hmn : m ≤ n) (x : Finset (Fin n)) (h : Finset (Fin n) → ℝ) :
    ∑ z : Finset (Fin n), prefixWeight ps m x z * h (prefixFilter i z) =
      ∑ z : Finset (Fin n), prefixWeight ps i x z * h z := by
  induction m with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hz : z = ∅
    · subst hz; simp
    · obtain ⟨j, hjz⟩ := Finset.nonempty_iff_ne_empty.mpr hz
      rw [prefixWeight_eq_zero_of_mem ps hjz (Nat.zero_le _), zero_mul, zero_mul]
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le him with rfl | him'
    · refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases hsub : ∀ j ∈ z, j.1 < m + 1
      · have hpf : prefixFilter (m + 1) z = z := by
          ext j; simp only [mem_prefixFilter, and_iff_left_iff_imp]; exact hsub j
        rw [hpf]
      · push Not at hsub
        rcases hsub with ⟨j, hjz, hjm⟩
        rw [prefixWeight_eq_zero_of_mem ps hjz hjm, zero_mul, zero_mul]
    · have hm_lt : m < n := hmn
      have hi_le : i ≤ m := Nat.lt_succ_iff.mp him'
      rw [sum_prefixWeight_succ ps hm_lt x (fun z ↦ h (prefixFilter i z))]
      have hins : ∀ z : Finset (Fin n),
          prefixFilter i (insert ⟨m, hm_lt⟩ z) = prefixFilter i z := fun z ↦
        prefixFilter_insert_of_le hi_le z
      simp_rw [hins]
      rw [← add_mul, add_sub_cancel, one_mul]
      exact ih hi_le hm_lt.le

/-- Conditional survival weight `W_i(x)` computed under inclusion probabilities `ps`. -/
noncomputable def surviveRaw {n : ℕ} (𝒞 : Finset (Finset (Fin n)))
    (ps : ℕ → Finset (Fin n) → ℝ) (i : ℕ) (x : Finset (Fin n)) : ℝ :=
  (2 : ℝ)⁻¹ ^ (n - min i n) *
    ∑ x' : Finset (Fin n) with prefixFilter i x' = prefixFilter i x,
      ∑ z : Finset (Fin n), prefixWeight ps i x' z * (if x' \ z ∈ 𝒞 then (1 : ℝ) else 0)

/-- Branch conditional survival weight `W_i^{(b)}(x)` under `X_i = b` (`b ∈ {false, true}`). -/
noncomputable def branchSurviveRaw {n : ℕ} (𝒞 : Finset (Finset (Fin n)))
    (ps : ℕ → Finset (Fin n) → ℝ) (i : ℕ) (hi : i < n) (b : Bool)
    (x : Finset (Fin n)) : ℝ :=
  (2 : ℝ)⁻¹ ^ (n - i - 1) *
    ∑ x' : Finset (Fin n) with
        prefixFilter i x' = prefixFilter i x ∧ decide (⟨i, hi⟩ ∈ x') = b,
      ∑ z : Finset (Fin n), prefixWeight ps i x' z * (if x' \ z ∈ 𝒞 then (1 : ℝ) else 0)

/-- Relative gap step `r_i(x) = (W_i^{(0)} - W_i^{(1)}) / (W_i^{(0)} + W_i^{(1)})`. -/
noncomputable def relGapStep {n : ℕ} (𝒞 : Finset (Finset (Fin n)))
    (ps : ℕ → Finset (Fin n) → ℝ) (i : ℕ) (hi : i < n) (x : Finset (Fin n)) : ℝ :=
  let w₀ := branchSurviveRaw 𝒞 ps i hi false x
  let w₁ := branchSurviveRaw 𝒞 ps i hi true x
  (w₀ - w₁) / (w₀ + w₁)

/-- Recursive inclusion probabilities `stepProbs n 𝒞 m j x`, constructed up to coordinate `m`. -/
noncomputable def stepProbs (n : ℕ) (𝒞 : Finset (Finset (Fin n))) :
    ℕ → ℕ → Finset (Fin n) → ℝ
  | 0 => fun _ _ ↦ 0
  | i + 1 => fun j x ↦
    if j = i then
      if hi : i < n then
        if ⟨i, hi⟩ ∈ x then delProb (relGapStep 𝒞 (stepProbs n 𝒞 i) i hi x) else 0
      else 0
    else stepProbs n 𝒞 i j x

private lemma stepProbs_succ (n : ℕ) (𝒞 : Finset (Finset (Fin n))) (i j : ℕ)
    (x : Finset (Fin n)) :
    stepProbs n 𝒞 (i + 1) j x =
      if j = i then
        if hi : i < n then
          if ⟨i, hi⟩ ∈ x then delProb (relGapStep 𝒞 (stepProbs n 𝒞 i) i hi x) else 0
        else 0
      else stepProbs n 𝒞 i j x := rfl

private lemma stepProbs_eq_of_lt {n : ℕ} (𝒞 : Finset (Finset (Fin n))) {i m j : ℕ}
    (hji : j < i) (him : i ≤ m) (x : Finset (Fin n)) :
    stepProbs n 𝒞 m j x = stepProbs n 𝒞 i j x := by
  induction m with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; rfl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le him with rfl | him'
    · rfl
    · have hne : j ≠ m := by omega
      rw [stepProbs_succ, ite_eq_right hne, ih (Nat.lt_succ_iff.mp him')]

private lemma stepProbs_eq_zero_of_le {n : ℕ} (𝒞 : Finset (Finset (Fin n))) {m j : ℕ}
    (hmj : m ≤ j) (x : Finset (Fin n)) : stepProbs n 𝒞 m j x = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hne : j ≠ m := by omega
    rw [stepProbs_succ, ite_eq_right hne]
    exact ih (Nat.le_of_succ_le hmj)

private lemma branch_factor_identities (w₀ w₁ : ℝ) (h : w₀ + w₁ ≠ 0) :
    w₀ = (1 + (w₀ - w₁) / (w₀ + w₁)) * ((w₀ + w₁) / 2) ∧
      w₁ = (1 - (w₀ - w₁) / (w₀ + w₁)) * ((w₀ + w₁) / 2) := by
  constructor <;> (field_simp [h]; ring)

private lemma surviveRaw_eq_avg_branchSurviveRaw {n : ℕ} (𝒞 : Finset (Finset (Fin n)))
    (ps : ℕ → Finset (Fin n) → ℝ) {i : ℕ} (hi : i < n) (x : Finset (Fin n)) :
    surviveRaw 𝒞 ps i x =
      (branchSurviveRaw 𝒞 ps i hi false x + branchSurviveRaw 𝒞 ps i hi true x) / 2 := by
  rw [surviveRaw, branchSurviveRaw, branchSurviveRaw]
  have hpow : (2 : ℝ)⁻¹ ^ (n - min i n) = (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (n - i - 1) := by
    rw [min_eq_left hi.le, show n - i = 1 + (n - i - 1) by omega, pow_add, pow_one]
    norm_num
  have hsplit : (∑ x' : Finset (Fin n) with prefixFilter i x' = prefixFilter i x,
        ∑ z : Finset (Fin n), prefixWeight ps i x' z * (if x' \ z ∈ 𝒞 then (1 : ℝ) else 0)) =
      (∑ x' : Finset (Fin n) with
          prefixFilter i x' = prefixFilter i x ∧ decide (⟨i, hi⟩ ∈ x') = false,
        ∑ z : Finset (Fin n), prefixWeight ps i x' z * (if x' \ z ∈ 𝒞 then (1 : ℝ) else 0)) +
      (∑ x' : Finset (Fin n) with
          prefixFilter i x' = prefixFilter i x ∧ decide (⟨i, hi⟩ ∈ x') = true,
        ∑ z : Finset (Fin n), prefixWeight ps i x' z * (if x' \ z ∈ 𝒞 then (1 : ℝ) else 0)) := by
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun x' : Finset (Fin n) ↦ prefixFilter i x' = prefixFilter i x))
      (fun x' : Finset (Fin n) ↦ ⟨i, hi⟩ ∈ x'), add_comm]
    congr 1
    · refine Finset.sum_congr (by
        ext x'; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          decide_eq_false_iff_not]) fun _ _ ↦ rfl
    · refine Finset.sum_congr (by
        ext x'; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          decide_eq_true_eq]) fun _ _ ↦ rfl
  rw [hpow, hsplit]
  ring

private lemma surviveRaw_congr_prefix {n : ℕ} (𝒞 : Finset (Finset (Fin n)))
    (ps : ℕ → Finset (Fin n) → ℝ) {i : ℕ} {x₁ x₂ : Finset (Fin n)}
    (hx : prefixFilter i x₁ = prefixFilter i x₂) :
    surviveRaw 𝒞 ps i x₁ = surviveRaw 𝒞 ps i x₂ := by
  simp only [surviveRaw, hx]

private lemma branchSurviveRaw_congr_prefix {n : ℕ} (𝒞 : Finset (Finset (Fin n)))
    (ps : ℕ → Finset (Fin n) → ℝ) {i : ℕ} (hi : i < n) (b : Bool)
    {x₁ x₂ : Finset (Fin n)} (hx : prefixFilter i x₁ = prefixFilter i x₂) :
    branchSurviveRaw 𝒞 ps i hi b x₁ = branchSurviveRaw 𝒞 ps i hi b x₂ := by
  simp only [branchSurviveRaw, hx]

private lemma relGapStep_congr_prefix {n : ℕ} (𝒞 : Finset (Finset (Fin n)))
    (ps : ℕ → Finset (Fin n) → ℝ) {i : ℕ} (hi : i < n)
    {x₁ x₂ : Finset (Fin n)} (hx : prefixFilter i x₁ = prefixFilter i x₂) :
    relGapStep 𝒞 ps i hi x₁ = relGapStep 𝒞 ps i hi x₂ := by
  simp only [relGapStep, branchSurviveRaw_congr_prefix 𝒞 ps hi false hx,
    branchSurviveRaw_congr_prefix 𝒞 ps hi true hx]

private lemma surviveRaw_zero_eq {n : ℕ} (𝒞 : Finset (Finset (Fin n)))
    (ps : ℕ → Finset (Fin n) → ℝ) (x : Finset (Fin n)) :
    surviveRaw 𝒞 ps 0 x = Finset.uniformCubeMeasure n 𝒞 := by
  rw [surviveRaw, Nat.zero_min, Nat.sub_zero, Finset.uniformCubeMeasure_def, inv_pow,
    div_eq_mul_inv, mul_comm (𝒞.card : ℝ)]
  congr 1
  have hfilt : Finset.univ.filter (fun x' : Finset (Fin n) ↦ prefixFilter 0 x' = prefixFilter 0 x) =
      Finset.univ := by
    ext x'; simp
  rw [hfilt]
  have hinner : ∀ x' : Finset (Fin n),
      (∑ z : Finset (Fin n), prefixWeight ps 0 x' z * (if x' \ z ∈ 𝒞 then (1 : ℝ) else 0)) =
        if x' ∈ 𝒞 then (1 : ℝ) else 0 := fun x' ↦ by
    rw [Finset.sum_eq_single ∅]
    · have h0 : prefixWeight ps 0 x' ∅ = 1 := by simp [prefixWeight_def]
      simp [h0]
    · intro z _ hz
      obtain ⟨j, hjz⟩ := Finset.nonempty_iff_ne_empty.mpr hz
      rw [prefixWeight_eq_zero_of_mem ps hjz (Nat.zero_le _), zero_mul]
    · intro hAbs; exact absurd (Finset.mem_univ ∅) hAbs
  simp_rw [hinner]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma sum_branch_true_eq_false {n : ℕ} (i : ℕ) (hi : i < n) (x : Finset (Fin n))
    (f : Finset (Fin n) → ℝ) :
    (∑ x' : Finset (Fin n) with
        prefixFilter i x' = prefixFilter i x ∧ decide (⟨i, hi⟩ ∈ x') = true, f x') =
      ∑ y : Finset (Fin n) with
        prefixFilter i y = prefixFilter i x ∧ decide (⟨i, hi⟩ ∈ y) = false,
        f (insert ⟨i, hi⟩ y) := by
  let k : Fin n := ⟨i, hi⟩
  refine Finset.sum_nbij' (fun x' ↦ x'.erase k) (fun y ↦ insert k y) ?_ ?_ ?_ ?_ ?_
  · intro x' hx'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx' ⊢
    exact ⟨(prefixFilter_erase_of_le (by simp [k]) x').trans hx'.1, by simp [k]⟩
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact ⟨(prefixFilter_insert_of_le (by simp [k]) y).trans hy.1, by simp [k]⟩
  · intro x' hx'
    exact Finset.insert_erase (of_decide_eq_true (Finset.mem_filter.mp hx').2.2)
  · intro y hy
    exact Finset.erase_insert (of_decide_eq_false (Finset.mem_filter.mp hy).2.2)
  · intro x' hx'
    rw [Finset.insert_erase (of_decide_eq_true (Finset.mem_filter.mp hx').2.2)]

private structure StepInvariant {n : ℕ} (𝒞 : Finset (Finset (Fin n))) (i : ℕ) : Prop where
  prob_bounds : ∀ j < i, ∀ x : Finset (Fin n),
    0 ≤ stepProbs n 𝒞 i j x ∧ stepProbs n 𝒞 i j x ≤ 1 / 2
  prob_notMem : ∀ j < i, ∀ hj : j < n, ∀ x : Finset (Fin n),
    ⟨j, hj⟩ ∉ x → stepProbs n 𝒞 i j x = 0
  prob_prefix : ∀ j < i, ∀ x₁ x₂ : Finset (Fin n),
    prefixFilter (j + 1) x₁ = prefixFilter (j + 1) x₂ →
    stepProbs n 𝒞 i j x₁ = stepProbs n 𝒞 i j x₂
  survive_pos : ∀ x : Finset (Fin n), 0 < surviveRaw 𝒞 (stepProbs n 𝒞 i) i x

private lemma branchSurviveRaw_mono_step {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n))))
    {i : ℕ} (hi : i < n) (hinv : StepInvariant 𝒞 i) (x : Finset (Fin n)) :
    0 ≤ branchSurviveRaw 𝒞 (stepProbs n 𝒞 i) i hi true x ∧
      branchSurviveRaw 𝒞 (stepProbs n 𝒞 i) i hi true x ≤
        branchSurviveRaw 𝒞 (stepProbs n 𝒞 i) i hi false x := by
  let ps := stepProbs n 𝒞 i
  let k : Fin n := ⟨i, hi⟩
  have hnonneg : ∀ x' : Finset (Fin n), 0 ≤ ∑ z : Finset (Fin n),
      prefixWeight ps i x' z * (if x' \ z ∈ 𝒞 then (1 : ℝ) else 0) := fun x' ↦
    Finset.sum_nonneg fun z _ ↦ mul_nonneg
      (prefixWeight_nonneg (fun j hj ↦ let hb := hinv.prob_bounds j hj x'; ⟨hb.1, by linarith⟩) z)
      (by split_ifs <;> norm_num)
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun x' _ ↦ hnonneg x'), ?_⟩
  rw [branchSurviveRaw, branchSurviveRaw]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [sum_branch_true_eq_false i hi x]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  refine Finset.sum_le_sum fun z _ ↦ ?_
  have hps_eq : ∀ j < i, ps j (insert k y) = ps j y := fun j hj ↦
    hinv.prob_prefix j hj (insert k y) y (prefixFilter_insert_of_le (by simp [k]; omega) y)
  rw [prefixWeight_congr hps_eq z]
  refine mul_le_mul_of_nonneg_left ?_ ?_
  · by_cases hmem : (insert ⟨i, hi⟩ y) \ z ∈ 𝒞
    · have hsub : y \ z ⊆ (insert ⟨i, hi⟩ y) \ z :=
        Finset.sdiff_subset_sdiff (Finset.subset_insert ⟨i, hi⟩ y) Finset.Subset.rfl
      have hmem' : y \ z ∈ 𝒞 := Finset.mem_coe.mp (h𝒞_low hsub (Finset.mem_coe.mpr hmem))
      rw [ite_eq_left hmem, ite_eq_left hmem']
    · rw [ite_eq_right hmem]
      split_ifs <;> norm_num
  · exact prefixWeight_nonneg (fun j hj ↦
      let hb := hinv.prob_bounds j hj y; ⟨hb.1, by linarith⟩) z

private lemma surviveRaw_succ_of_rules {n : ℕ} (𝒞 : Finset (Finset (Fin n)))
    {ps ps' : ℕ → Finset (Fin n) → ℝ} {i : ℕ} (hi : i < n) (x : Finset (Fin n))
    (hsurv_pos : 0 < surviveRaw 𝒞 ps i x)
    (hr_nn : 0 ≤ relGapStep 𝒞 ps i hi x)
    (hps_lt : ∀ j < i, ∀ y, ps' j y = ps j y)
    (hps_pre : ∀ j < i, ∀ y₁ y₂, prefixFilter (j + 1) y₁ = prefixFilter (j + 1) y₂ →
      ps j y₁ = ps j y₂)
    (hps_i : ∀ y, ps' i y = if ⟨i, hi⟩ ∈ y then delProb (relGapStep 𝒞 ps i hi y) else 0) :
    surviveRaw 𝒞 ps' (i + 1) x =
      if ⟨i, hi⟩ ∈ x then
        weightStep (relGapStep 𝒞 ps i hi x) * surviveRaw 𝒞 ps i x
      else
        (1 + relGapStep 𝒞 ps i hi x) * surviveRaw 𝒞 ps i x := by
  let k : Fin n := ⟨i, hi⟩
  let r := relGapStep 𝒞 ps i hi x
  let w₀ := branchSurviveRaw 𝒞 ps i hi false x
  let w₁ := branchSurviveRaw 𝒞 ps i hi true x
  have havg := surviveRaw_eq_avg_branchSurviveRaw 𝒞 ps hi x
  have hsum_pos : 0 < w₀ + w₁ := by dsimp [w₀, w₁]; linarith
  have hbf := branch_factor_identities w₀ w₁ hsum_pos.ne'
  have hw₀_eq : w₀ = (1 + r) * surviveRaw 𝒞 ps i x := by
    rw [havg]; exact hbf.1
  have hw₁_eq : w₁ = (1 - r) * surviveRaw 𝒞 ps i x := by
    rw [havg]; exact hbf.2
  rw [surviveRaw]
  have hpow : (2 : ℝ)⁻¹ ^ (n - min (i + 1) n) = (2 : ℝ)⁻¹ ^ (n - i - 1) := by
    rw [min_eq_left (Nat.succ_le_of_lt hi)]; rfl
  rw [hpow]
  have hsum_inner : ∀ x' : Finset (Fin n),
      (∑ z : Finset (Fin n), prefixWeight ps' (i + 1) x' z *
        (if x' \ z ∈ 𝒞 then (1 : ℝ) else 0)) =
      ps' i x' * (∑ z : Finset (Fin n), prefixWeight ps i x' z *
        (if x' \ insert k z ∈ 𝒞 then (1 : ℝ) else 0)) +
      (1 - ps' i x') * (∑ z : Finset (Fin n), prefixWeight ps i x' z *
        (if x' \ z ∈ 𝒞 then (1 : ℝ) else 0)) := fun x' ↦ by
    rw [sum_prefixWeight_succ ps' hi x' (fun z ↦ if x' \ z ∈ 𝒞 then (1 : ℝ) else 0)]
    simp_rw [prefixWeight_congr (fun j hj ↦ hps_lt j hj x') _]
    rfl
  by_cases hkx : ⟨i, hi⟩ ∈ x
  · rw [ite_eq_left hkx]
    have hkx' : k ∈ x := hkx
    have hfilt : (Finset.univ.filter fun x' : Finset (Fin n) ↦
        prefixFilter (i + 1) x' = prefixFilter (i + 1) x) =
        Finset.univ.filter fun x' : Finset (Fin n) ↦
        prefixFilter i x' = prefixFilter i x ∧ decide (k ∈ x') = true := by
      ext x'; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        prefixFilter_succ_eq_iff hi]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, decide_eq_true (h2.mpr hkx')⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, ⟨fun _ ↦ hkx', fun _ ↦ of_decide_eq_true h2⟩⟩⟩
    have hprob_val : ∀ x' : Finset (Fin n),
        prefixFilter i x' = prefixFilter i x ∧ decide (k ∈ x') = true →
        ps' i x' = delProb r := fun x' ⟨hpre, hmem⟩ ↦ by
      rw [hps_i x', ite_eq_left (of_decide_eq_true hmem), relGapStep_congr_prefix 𝒞 ps hi hpre]
    rw [hfilt]
    have hsum_step : (∑ x' : Finset (Fin n) with
        prefixFilter i x' = prefixFilter i x ∧ decide (k ∈ x') = true,
        ∑ z : Finset (Fin n), prefixWeight ps' (i + 1) x' z *
          (if x' \ z ∈ 𝒞 then (1 : ℝ) else 0)) =
        delProb r * (∑ x' : Finset (Fin n) with
          prefixFilter i x' = prefixFilter i x ∧ decide (k ∈ x') = true,
          ∑ z : Finset (Fin n), prefixWeight ps i x' z *
            (if x' \ insert k z ∈ 𝒞 then (1 : ℝ) else 0)) +
        (1 - delProb r) * (∑ x' : Finset (Fin n) with
          prefixFilter i x' = prefixFilter i x ∧ decide (k ∈ x') = true,
          ∑ z : Finset (Fin n), prefixWeight ps i x' z *
            (if x' \ z ∈ 𝒞 then (1 : ℝ) else 0)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x' hx' ↦ ?_
      rw [hsum_inner x', hprob_val x' (Finset.mem_filter.mp hx').2]
    have hdel_bij : (∑ x' : Finset (Fin n) with
        prefixFilter i x' = prefixFilter i x ∧ decide (k ∈ x') = true,
        ∑ z : Finset (Fin n), prefixWeight ps i x' z *
          (if x' \ insert k z ∈ 𝒞 then (1 : ℝ) else 0)) =
        ∑ y : Finset (Fin n) with
          prefixFilter i y = prefixFilter i x ∧ decide (k ∈ y) = false,
          ∑ z : Finset (Fin n), prefixWeight ps i y z *
            (if y \ z ∈ 𝒞 then (1 : ℝ) else 0) := by
      rw [sum_branch_true_eq_false i hi x]
      refine Finset.sum_congr rfl fun y hy ↦ Finset.sum_congr rfl fun z _ ↦ ?_
      have hky : k ∉ y := of_decide_eq_false (Finset.mem_filter.mp hy).2.2
      have hps_eq : ∀ j < i, ps j (insert k y) = ps j y := fun j hj ↦
        hps_pre j hj (insert k y) y (prefixFilter_insert_of_le (by simp [k]; omega) y)
      rw [prefixWeight_congr hps_eq z, show (insert k y) \ insert k z = y \ z by
        ext a; simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hay, hnot⟩
          · exact absurd (Or.inl rfl) hnot
          · exact ⟨hay, fun haz ↦ hnot (Or.inr haz)⟩
        · rintro ⟨hay, haz⟩
          exact ⟨Or.inr hay, fun h ↦ h.elim (fun hEq ↦ hky (hEq ▸ hay)) haz⟩]
    rw [hsum_step, hdel_bij, mul_add, ← mul_assoc,
      mul_comm ((2 : ℝ)⁻¹ ^ (n - i - 1)) (delProb r),
      mul_assoc (delProb r), ← mul_assoc ((2 : ℝ)⁻¹ ^ (n - i - 1)),
      mul_comm ((2 : ℝ)⁻¹ ^ (n - i - 1)) (1 - delProb r), mul_assoc (1 - delProb r)]
    change delProb r * w₀ + (1 - delProb r) * w₁ = weightStep r * surviveRaw 𝒞 ps i x
    rw [hw₀_eq, hw₁_eq, weightStep_eq_one_sub_add (by linarith)]
    ring
  · rw [ite_eq_right hkx]
    have hkx' : k ∉ x := hkx
    have hfilt : (Finset.univ.filter fun x' : Finset (Fin n) ↦
        prefixFilter (i + 1) x' = prefixFilter (i + 1) x) =
        Finset.univ.filter fun x' : Finset (Fin n) ↦
        prefixFilter i x' = prefixFilter i x ∧ decide (k ∈ x') = false := by
      ext x'; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        prefixFilter_succ_eq_iff hi]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, decide_eq_false (mt h2.mp hkx')⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, ⟨fun h ↦ absurd h (of_decide_eq_false h2), fun h ↦ absurd h hkx'⟩⟩⟩
    rw [hfilt]
    have hsum_step : (∑ x' : Finset (Fin n) with
        prefixFilter i x' = prefixFilter i x ∧ decide (k ∈ x') = false,
        ∑ z : Finset (Fin n), prefixWeight ps' (i + 1) x' z *
          (if x' \ z ∈ 𝒞 then (1 : ℝ) else 0)) =
        ∑ x' : Finset (Fin n) with
          prefixFilter i x' = prefixFilter i x ∧ decide (k ∈ x') = false,
          ∑ z : Finset (Fin n), prefixWeight ps i x' z *
            (if x' \ z ∈ 𝒞 then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun x' hx' ↦ ?_
      have hp0 : ps' i x' = 0 := by
        rw [hps_i x', ite_eq_right (of_decide_eq_false (Finset.mem_filter.mp hx').2.2)]
      rw [hsum_inner x', hp0, zero_mul, sub_zero, one_mul, zero_add]
    rw [hsum_step]
    exact hw₀_eq

private lemma stepInvariant_succ {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n))))
    {i : ℕ} (hinv : StepInvariant 𝒞 i) : StepInvariant 𝒞 (i + 1) := by
  let ps := stepProbs n 𝒞 i
  let ps' := stepProbs n 𝒞 (i + 1)
  have hgap_Icc : ∀ hi : i < n, ∀ x : Finset (Fin n),
      0 ≤ relGapStep 𝒞 ps i hi x ∧ relGapStep 𝒞 ps i hi x ≤ 1 := fun hi x ↦ by
    have ⟨hw1_nn, hw1_le⟩ := branchSurviveRaw_mono_step h𝒞_low hi hinv x
    have hsurv : 0 < surviveRaw 𝒞 ps i x := hinv.survive_pos x
    rw [surviveRaw_eq_avg_branchSurviveRaw 𝒞 ps hi x] at hsurv
    have hsum_pos : 0 < branchSurviveRaw 𝒞 ps i hi false x +
        branchSurviveRaw 𝒞 ps i hi true x := by linarith
    rw [relGapStep]
    exact ⟨div_nonneg (sub_nonneg.mpr hw1_le) hsum_pos.le,
      (div_le_one hsum_pos).mpr (by linarith)⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj x
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | rfl
    · rw [stepProbs_succ, ite_eq_right (Nat.ne_of_lt hjlt)]
      exact hinv.prob_bounds j hjlt x
    · rw [stepProbs_succ, ite_eq_left rfl]
      split_ifs with hi _
      · have hg := hgap_Icc hi x
        exact ⟨delProb_nonneg hg.1, delProb_le_half hg.1 hg.2⟩
      · norm_num
      · norm_num
  · intro j hj hjn x hx
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | rfl
    · rw [stepProbs_succ, ite_eq_right (Nat.ne_of_lt hjlt)]
      exact hinv.prob_notMem j hjlt hjn x hx
    · rw [stepProbs_succ, ite_eq_left rfl, dite_eq_left hjn, ite_eq_right hx]
  · intro j hj x₁ x₂ hx
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | rfl
    · rw [stepProbs_succ, ite_eq_right (Nat.ne_of_lt hjlt),
        stepProbs_succ, ite_eq_right (Nat.ne_of_lt hjlt)]
      exact hinv.prob_prefix j hjlt x₁ x₂ hx
    · rw [stepProbs_succ, ite_eq_left rfl, stepProbs_succ, ite_eq_left rfl]
      by_cases hi : j < n
      · rw [dite_eq_left hi, dite_eq_left hi]
        have hpre_j : prefixFilter j x₁ = prefixFilter j x₂ := by
          rw [← prefixFilter_prefixFilter (Nat.le_succ j) x₁, hx,
            prefixFilter_prefixFilter (Nat.le_succ j) x₂]
        have hmem_iff : (⟨j, hi⟩ ∈ x₁ ↔ ⟨j, hi⟩ ∈ x₂) :=
          ((prefixFilter_succ_eq_iff hi).mp hx).2
        by_cases h1 : ⟨j, hi⟩ ∈ x₁
        · have h2 : ⟨j, hi⟩ ∈ x₂ := hmem_iff.mp h1
          rw [ite_eq_left h1, ite_eq_left h2, relGapStep_congr_prefix 𝒞 ps hi hpre_j]
        · have h2 : ⟨j, hi⟩ ∉ x₂ := mt hmem_iff.mpr h1
          rw [ite_eq_right h1, ite_eq_right h2]
      · rw [dite_eq_right hi, dite_eq_right hi]
  · intro x
    by_cases hi : i < n
    · have hW_pos : 0 < surviveRaw 𝒞 ps i x := hinv.survive_pos x
      have hg := hgap_Icc hi x
      have hstep := surviveRaw_succ_of_rules 𝒞 (ps := stepProbs n 𝒞 i)
        (ps' := stepProbs n 𝒞 (i + 1)) hi x hW_pos hg.1
        (fun j hj y ↦ by rw [stepProbs_succ, ite_eq_right (Nat.ne_of_lt hj)])
        hinv.prob_prefix
        (fun y ↦ by rw [stepProbs_succ, ite_eq_left rfl, dite_eq_left hi])
      change 0 < surviveRaw 𝒞 (stepProbs n 𝒞 (i + 1)) (i + 1) x
      rw [hstep]
      split_ifs
      · exact mul_pos (weightStep_pos hg.1) hW_pos
      · exact mul_pos (by linarith [hg.1]) hW_pos
    · have hni : n ≤ i := not_lt.mp hi
      have hmin1 : min (i + 1) n = n := min_eq_right (by omega)
      have hmin0 : min i n = n := min_eq_right hni
      have hps_lt : ∀ j < n, ∀ y, ps' j y = ps j y := fun j hj y ↦ by
        dsimp [ps, ps']
        rw [stepProbs_succ, ite_eq_right (by omega)]
      have hsurv_eq : surviveRaw 𝒞 ps' (i + 1) x = surviveRaw 𝒞 ps i x := by
        rw [surviveRaw, surviveRaw, hmin1, hmin0, prefixFilter_of_le hni,
          prefixFilter_of_le (by omega)]
        congr 1
        refine Finset.sum_congr (by ext x'; simp [prefixFilter_of_le hni,
          prefixFilter_of_le (by omega : n ≤ i + 1)]) fun x' _ ↦ ?_
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [prefixWeight_def, prefixWeight_def]
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hjlt1 : j.1 < i + 1 := lt_of_lt_of_le j.isLt (by omega)
        have hjlt0 : j.1 < i := lt_of_lt_of_le j.isLt hni
        simp [hjlt1, hjlt0, hps_lt j.1 j.isLt x']
      rw [hsurv_eq]
      exact hinv.survive_pos x

private lemma stepInvariant_all {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty) (i : ℕ) :
    StepInvariant 𝒞 i := by
  induction i with
  | zero =>
    refine ⟨fun j hj ↦ absurd hj (Nat.not_lt_zero j),
      fun j hj ↦ absurd hj (Nat.not_lt_zero j),
      fun j hj ↦ absurd hj (Nat.not_lt_zero j), fun x ↦ ?_⟩
    rw [surviveRaw_zero_eq, Finset.uniformCubeMeasure_def]
    exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr h𝒞_ne)) (by positivity)
  | succ i ih => exact stepInvariant_succ h𝒞_low ih

/-- Final adaptive coordinate deletion probability `p_i(x)` (corresponding to `p_{i+1}` in
1-indexed notation; `0` for `i ≥ n`). -/
noncomputable def coordDelProb (n : ℕ) (𝒞 : Finset (Finset (Fin n))) (i : ℕ)
    (x : Finset (Fin n)) : ℝ :=
  stepProbs n 𝒞 n i x

/-- Definitional unfolding of `APIntersecting.coordDelProb`. -/
theorem coordDelProb_def (n : ℕ) (𝒞 : Finset (Finset (Fin n))) (i : ℕ)
    (x : Finset (Fin n)) : coordDelProb n 𝒞 i x = stepProbs n 𝒞 n i x := rfl

/-- Conditional survival probability `W_i(x)` at step `i`. -/
noncomputable def surviveProb (n : ℕ) (𝒞 : Finset (Finset (Fin n))) (i : ℕ)
    (x : Finset (Fin n)) : ℝ :=
  surviveRaw 𝒞 (coordDelProb n 𝒞) i x

/-- Definitional unfolding of `APIntersecting.surviveProb`. -/
theorem surviveProb_def (n : ℕ) (𝒞 : Finset (Finset (Fin n))) (i : ℕ)
    (x : Finset (Fin n)) : surviveProb n 𝒞 i x = surviveRaw 𝒞 (coordDelProb n 𝒞) i x := rfl

/-- Conditional branch survival probability `W_i^{(b)}(x)` (`b = false` for `X_i = 0`,
`b = true` for `X_i = 1`). -/
noncomputable def branchSurvive (n : ℕ) (𝒞 : Finset (Finset (Fin n))) (i : ℕ) (hi : i < n)
    (b : Bool) (x : Finset (Fin n)) : ℝ :=
  branchSurviveRaw 𝒞 (coordDelProb n 𝒞) i hi b x

/-- Definitional unfolding of `APIntersecting.branchSurvive`. -/
theorem branchSurvive_def (n : ℕ) (𝒞 : Finset (Finset (Fin n))) (i : ℕ) (hi : i < n)
    (b : Bool) (x : Finset (Fin n)) :
    branchSurvive n 𝒞 i hi b x = branchSurviveRaw 𝒞 (coordDelProb n 𝒞) i hi b x := rfl

/-- Relative gap `r_i(x) = (W_i^{(0)} - W_i^{(1)}) / (W_i^{(0)} + W_i^{(1)})`. -/
noncomputable def relGap (n : ℕ) (𝒞 : Finset (Finset (Fin n))) (i : ℕ) (hi : i < n)
    (x : Finset (Fin n)) : ℝ :=
  relGapStep 𝒞 (coordDelProb n 𝒞) i hi x

/-- Definitional unfolding of `APIntersecting.relGap`. -/
theorem relGap_def (n : ℕ) (𝒞 : Finset (Finset (Fin n))) (i : ℕ) (hi : i < n)
    (x : Finset (Fin n)) :
    relGap n 𝒞 i hi x = relGapStep 𝒞 (coordDelProb n 𝒞) i hi x := rfl

/-- `coordDelProb n 𝒞 i x = stepProbs n 𝒞 m i x` whenever `i < m`. -/
theorem coordDelProb_eq_stepProbs {n : ℕ} (𝒞 : Finset (Finset (Fin n))) {i m : ℕ}
    (him : i < m) (hmn : m ≤ n) (x : Finset (Fin n)) :
    coordDelProb n 𝒞 i x = stepProbs n 𝒞 m i x := by
  rw [coordDelProb, stepProbs_eq_of_lt 𝒞 him hmn x]

/-- For `i ≥ n`, `coordDelProb n 𝒞 i x = 0`. -/
theorem coordDelProb_eq_zero_of_le {n : ℕ} (𝒞 : Finset (Finset (Fin n))) {i : ℕ}
    (hi : n ≤ i) (x : Finset (Fin n)) : coordDelProb n 𝒞 i x = 0 :=
  stepProbs_eq_zero_of_le 𝒞 hi x

/-- `coordDelProb n 𝒞 i x` coincides with `stepProbs n 𝒞 i` on indices `< i`. -/
theorem surviveProb_eq_surviveRaw_step {n : ℕ} (𝒞 : Finset (Finset (Fin n))) {i : ℕ}
    (hi : i ≤ n) (x : Finset (Fin n)) :
    surviveProb n 𝒞 i x = surviveRaw 𝒞 (stepProbs n 𝒞 i) i x := by
  rw [surviveProb, surviveRaw, surviveRaw]
  congr 1
  refine Finset.sum_congr rfl fun x' _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  rw [prefixWeight_congr (fun j hj ↦ coordDelProb_eq_stepProbs 𝒞 hj hi x') z]

/-- For `hi : i < n`, `branchSurvive n 𝒞 i hi b x` equals
`branchSurviveRaw 𝒞 (stepProbs n 𝒞 i) i hi b x`. -/
theorem branchSurvive_eq_raw_step {n : ℕ} (𝒞 : Finset (Finset (Fin n))) {i : ℕ}
    (hi : i < n) (b : Bool) (x : Finset (Fin n)) :
    branchSurvive n 𝒞 i hi b x = branchSurviveRaw 𝒞 (stepProbs n 𝒞 i) i hi b x := by
  rw [branchSurvive, branchSurviveRaw, branchSurviveRaw]
  congr 1
  refine Finset.sum_congr rfl fun x' _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  rw [prefixWeight_congr (fun j hj ↦ coordDelProb_eq_stepProbs 𝒞 hj hi.le x') z]

/-- For `hi : i < n`, `relGap n 𝒞 i hi x = relGapStep 𝒞 (stepProbs n 𝒞 i) i hi x`. -/
theorem relGap_eq_step {n : ℕ} (𝒞 : Finset (Finset (Fin n))) {i : ℕ}
    (hi : i < n) (x : Finset (Fin n)) :
    relGap n 𝒞 i hi x = relGapStep 𝒞 (stepProbs n 𝒞 i) i hi x := by
  simp only [relGap, relGapStep, ← branchSurvive_eq_raw_step, branchSurvive]

/-- Nonnegativity of `coordDelProb`. -/
theorem coordDelProb_nonneg {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    (i : ℕ) (x : Finset (Fin n)) : 0 ≤ coordDelProb n 𝒞 i x := by
  by_cases hi : i < n
  · exact ((stepInvariant_all h𝒞_low h𝒞_ne n).prob_bounds i hi x).1
  · rw [coordDelProb_eq_zero_of_le 𝒞 (not_lt.mp hi) x]

/-- Upper bound `coordDelProb n 𝒞 i x ≤ 1 / 2`. -/
theorem coordDelProb_le_half {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    (i : ℕ) (x : Finset (Fin n)) : coordDelProb n 𝒞 i x ≤ 1 / 2 := by
  by_cases hi : i < n
  · exact ((stepInvariant_all h𝒞_low h𝒞_ne n).prob_bounds i hi x).2
  · rw [coordDelProb_eq_zero_of_le 𝒞 (not_lt.mp hi) x]; norm_num

/-- Upper bound `coordDelProb n 𝒞 i x ≤ 1`. -/
theorem coordDelProb_le_one {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    (i : ℕ) (x : Finset (Fin n)) : coordDelProb n 𝒞 i x ≤ 1 :=
  (coordDelProb_le_half h𝒞_low h𝒞_ne i x).trans (by norm_num)

/-- When `⟨i, hi⟩ ∉ x`, `coordDelProb n 𝒞 i x = 0`. -/
theorem coordDelProb_eq_zero_of_notMem {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    {i : ℕ} (hi : i < n) {x : Finset (Fin n)} (hx : ⟨i, hi⟩ ∉ x) :
    coordDelProb n 𝒞 i x = 0 :=
  (stepInvariant_all h𝒞_low h𝒞_ne n).prob_notMem i hi hi x hx

/-- Whenever `¬ z ⊆ x`, `prefixWeight (coordDelProb n 𝒞) i x z = 0`. -/
theorem prefixWeight_coordDelProb_eq_zero_of_not_subset {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    (i : ℕ) {x z : Finset (Fin n)} (hzx : ¬ z ⊆ x) :
    prefixWeight (coordDelProb n 𝒞) i x z = 0 := by
  rw [Finset.not_subset] at hzx
  rcases hzx with ⟨j, hjz, hjx⟩
  by_cases hji : j.1 < i
  · rw [prefixWeight_def]
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    have hp0 : coordDelProb n 𝒞 j.1 x = 0 :=
      coordDelProb_eq_zero_of_notMem h𝒞_low h𝒞_ne j.isLt (by simpa using hjx)
    simp [hji, hjz, hp0]
  · exact prefixWeight_eq_zero_of_mem (coordDelProb n 𝒞) hjz (not_lt.mp hji)

/-- Prefix invariance of `coordDelProb n 𝒞 i`: depends only on `prefixFilter (i + 1) x`. -/
theorem coordDelProb_congr_prefix {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    (i : ℕ) {x₁ x₂ : Finset (Fin n)} (hx : prefixFilter (i + 1) x₁ = prefixFilter (i + 1) x₂) :
    coordDelProb n 𝒞 i x₁ = coordDelProb n 𝒞 i x₂ := by
  by_cases hi : i < n
  · exact (stepInvariant_all h𝒞_low h𝒞_ne n).prob_prefix i hi x₁ x₂ hx
  · rw [coordDelProb_eq_zero_of_le 𝒞 (not_lt.mp hi),
      coordDelProb_eq_zero_of_le 𝒞 (not_lt.mp hi)]

/-- Explicit branch formula
`coordDelProb n 𝒞 i x = if ⟨i, hi⟩ ∈ x then delProb (relGap n 𝒞 i hi x) else 0`. -/
theorem coordDelProb_eq_ite {n : ℕ} (𝒞 : Finset (Finset (Fin n))) {i : ℕ} (hi : i < n)
    (x : Finset (Fin n)) :
    coordDelProb n 𝒞 i x = if ⟨i, hi⟩ ∈ x then delProb (relGap n 𝒞 i hi x) else 0 := by
  rw [coordDelProb_eq_stepProbs 𝒞 (Nat.lt_succ_self i) hi x, stepProbs_succ, ite_eq_left rfl,
    dite_eq_left hi, relGap_eq_step 𝒞 hi x]

/-- Prefix invariance of `relGap n 𝒞 i hi`: depends only on `prefixFilter i x`. -/
theorem relGap_congr_prefix {n : ℕ} (𝒞 : Finset (Finset (Fin n))) {i : ℕ} (hi : i < n)
    {x₁ x₂ : Finset (Fin n)} (hx : prefixFilter i x₁ = prefixFilter i x₂) :
    relGap n 𝒞 i hi x₁ = relGap n 𝒞 i hi x₂ :=
  relGapStep_congr_prefix 𝒞 (coordDelProb n 𝒞) hi hx

/-- Bounds `0 ≤ relGap n 𝒞 i hi x ≤ 1`. -/
theorem relGap_mem_Icc {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    {i : ℕ} (hi : i < n) (x : Finset (Fin n)) :
    0 ≤ relGap n 𝒞 i hi x ∧ relGap n 𝒞 i hi x ≤ 1 := by
  rw [relGap_eq_step 𝒞 hi x]
  have hinv := stepInvariant_all h𝒞_low h𝒞_ne i
  have ⟨hw1_nn, hw1_le⟩ := branchSurviveRaw_mono_step h𝒞_low hi hinv x
  have hsurv := hinv.survive_pos x
  rw [surviveRaw_eq_avg_branchSurviveRaw 𝒞 (stepProbs n 𝒞 i) hi x] at hsurv
  have hsum_pos : 0 < branchSurviveRaw 𝒞 (stepProbs n 𝒞 i) i hi false x +
      branchSurviveRaw 𝒞 (stepProbs n 𝒞 i) i hi true x := by linarith
  rw [relGapStep]
  exact ⟨div_nonneg (sub_nonneg.mpr hw1_le) hsum_pos.le,
    (div_le_one hsum_pos).mpr (by linarith)⟩

/-- Branch averaging identity `W_i = (W_i^{(0)} + W_i^{(1)}) / 2`. -/
theorem surviveProb_eq_avg_branchSurvive {n : ℕ} (𝒞 : Finset (Finset (Fin n))) {i : ℕ}
    (hi : i < n) (x : Finset (Fin n)) :
    surviveProb n 𝒞 i x = (branchSurvive n 𝒞 i hi false x + branchSurvive n 𝒞 i hi true x) / 2 :=
  surviveRaw_eq_avg_branchSurviveRaw 𝒞 (coordDelProb n 𝒞) hi x

/-- Expresses `W_i^{(0)} = (1 + r_i) W_i`. -/
theorem branchSurvive_false_eq {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    {i : ℕ} (hi : i < n) (x : Finset (Fin n)) :
    branchSurvive n 𝒞 i hi false x = (1 + relGap n 𝒞 i hi x) * surviveProb n 𝒞 i x := by
  have hsurv : 0 < surviveProb n 𝒞 i x := by
    rw [surviveProb_eq_surviveRaw_step 𝒞 hi.le x]
    exact (stepInvariant_all h𝒞_low h𝒞_ne i).survive_pos x
  rw [surviveProb_eq_avg_branchSurvive 𝒞 hi x] at hsurv ⊢
  have hsum_pos : 0 < branchSurvive n 𝒞 i hi false x + branchSurvive n 𝒞 i hi true x := by
    linarith
  exact (branch_factor_identities _ _ hsum_pos.ne').1

/-- Expresses `W_i^{(1)} = (1 - r_i) W_i`. -/
theorem branchSurvive_true_eq {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    {i : ℕ} (hi : i < n) (x : Finset (Fin n)) :
    branchSurvive n 𝒞 i hi true x = (1 - relGap n 𝒞 i hi x) * surviveProb n 𝒞 i x := by
  have hsurv : 0 < surviveProb n 𝒞 i x := by
    rw [surviveProb_eq_surviveRaw_step 𝒞 hi.le x]
    exact (stepInvariant_all h𝒞_low h𝒞_ne i).survive_pos x
  rw [surviveProb_eq_avg_branchSurvive 𝒞 hi x] at hsurv ⊢
  have hsum_pos : 0 < branchSurvive n 𝒞 i hi false x + branchSurvive n 𝒞 i hi true x := by
    linarith
  exact (branch_factor_identities _ _ hsum_pos.ne').2

/-- Base value `W_0(x) = μ_n(𝒞)`. -/
theorem surviveProb_zero {n : ℕ} (𝒞 : Finset (Finset (Fin n))) (x : Finset (Fin n)) :
    surviveProb n 𝒞 0 x = Finset.uniformCubeMeasure n 𝒞 :=
  surviveRaw_zero_eq 𝒞 (coordDelProb n 𝒞) x

/-- Prefix invariance of `surviveProb n 𝒞 i`. -/
theorem surviveProb_congr_prefix {n : ℕ} (𝒞 : Finset (Finset (Fin n))) (i : ℕ)
    {x₁ x₂ : Finset (Fin n)} (hx : prefixFilter i x₁ = prefixFilter i x₂) :
    surviveProb n 𝒞 i x₁ = surviveProb n 𝒞 i x₂ :=
  surviveRaw_congr_prefix 𝒞 (coordDelProb n 𝒞) hx

/-- For `n ≤ i`, `surviveProb n 𝒞 i x = surviveProb n 𝒞 n x`. -/
theorem surviveProb_eq_self_of_le {n : ℕ} (𝒞 : Finset (Finset (Fin n))) {i : ℕ}
    (hi : n ≤ i) (x : Finset (Fin n)) : surviveProb n 𝒞 i x = surviveProb n 𝒞 n x := by
  rw [surviveProb, surviveProb, surviveRaw, surviveRaw, min_eq_right hi, min_eq_right le_rfl]
  congr 1
  refine Finset.sum_congr (by ext x'; simp [prefixFilter_of_le hi, prefixFilter_of_le le_rfl])
    fun x' _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  rw [prefixWeight_def, prefixWeight_def]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hjlt : j.1 < i := lt_of_lt_of_le j.isLt hi
  simp [hjlt, j.isLt]

/-- Expresses `surviveProb n 𝒞 i x` as a normalized full-cube sum over `prefixWeight` at step `n`,
for every `i ≤ n`. -/
theorem surviveProb_eq_sum_prefixWeight {n : ℕ} (𝒞 : Finset (Finset (Fin n))) {i : ℕ}
    (hi : i ≤ n) (x : Finset (Fin n)) :
    surviveProb n 𝒞 i x = (2 : ℝ)⁻¹ ^ (n - i) *
      ∑ x' : Finset (Fin n) with prefixFilter i x' = prefixFilter i x,
        ∑ z : Finset (Fin n),
          prefixWeight (coordDelProb n 𝒞) n x' z *
            (if x' \ prefixFilter i z ∈ 𝒞 then (1 : ℝ) else 0) := by
  rw [surviveProb, surviveRaw, min_eq_left hi]
  congr 1
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  exact (sum_prefixWeight_mul_prefixFilter (coordDelProb n 𝒞) hi le_rfl x'
    (fun z ↦ if x' \ z ∈ 𝒞 then (1 : ℝ) else 0)).symm

/-- Expresses `branchSurvive n 𝒞 i hi b x` as a normalized full-cube sum over `prefixWeight` at
step `n`. -/
theorem branchSurvive_eq_sum_prefixWeight {n : ℕ} (𝒞 : Finset (Finset (Fin n))) {i : ℕ}
    (hi : i < n) (b : Bool) (x : Finset (Fin n)) :
    branchSurvive n 𝒞 i hi b x = (2 : ℝ)⁻¹ ^ (n - i - 1) *
      ∑ x' : Finset (Fin n) with
          prefixFilter i x' = prefixFilter i x ∧ decide (⟨i, hi⟩ ∈ x') = b,
        ∑ z : Finset (Fin n),
          prefixWeight (coordDelProb n 𝒞) n x' z *
            (if x' \ prefixFilter i z ∈ 𝒞 then (1 : ℝ) else 0) := by
  rw [branchSurvive, branchSurviveRaw]
  congr 1
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  exact (sum_prefixWeight_mul_prefixFilter (coordDelProb n 𝒞) hi.le le_rfl x'
    (fun z ↦ if x' \ z ∈ 𝒞 then (1 : ℝ) else 0)).symm

/-- Lemma `lem:W-recursion` (strict positivity): `0 < surviveProb n 𝒞 i x` for all `i` and `x`.
-/
theorem surviveProb_pos {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    (i : ℕ) (x : Finset (Fin n)) : 0 < surviveProb n 𝒞 i x := by
  by_cases hi : i ≤ n
  · rw [surviveProb_eq_surviveRaw_step 𝒞 hi x]
    exact (stepInvariant_all h𝒞_low h𝒞_ne i).survive_pos x
  · rw [surviveProb_eq_self_of_le 𝒞 (not_le.mp hi).le x, surviveProb_eq_surviveRaw_step 𝒞 le_rfl x]
    exact (stepInvariant_all h𝒞_low h𝒞_ne n).survive_pos x

/-- Lemma `lem:W-recursion` (recursion): at coordinate `i < n`, `W_{i+1}` equals
`D(r_{i+1}) W_i` if `i ∈ X` and `(1 + r_{i+1}) W_i` if `i ∉ X`. -/
theorem surviveProb_succ {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    {i : ℕ} (hi : i < n) (x : Finset (Fin n)) :
    surviveProb n 𝒞 (i + 1) x =
      if ⟨i, hi⟩ ∈ x then
        weightStep (relGap n 𝒞 i hi x) * surviveProb n 𝒞 i x
      else
        (1 + relGap n 𝒞 i hi x) * surviveProb n 𝒞 i x :=
  surviveRaw_succ_of_rules 𝒞 hi x (surviveProb_pos h𝒞_low h𝒞_ne i x)
    (relGap_mem_Icc h𝒞_low h𝒞_ne hi x).1
    (fun _ _ _ ↦ rfl)
    (fun j _ _ _ hy ↦ coordDelProb_congr_prefix h𝒞_low h𝒞_ne j hy)
    (fun y ↦ coordDelProb_eq_ite 𝒞 hi y)

end RecursiveProcess

end APIntersecting
