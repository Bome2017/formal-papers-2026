module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hirotaka Yoneda, Masataka Yoneda, "Fair
   Division with Soft Conflicts", arXiv:2602.20929, https://arxiv.org/abs/2602.20929. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2602_20929.Defs
import Cslib.Algorithms.Lean.MergeSort.MergeSort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Identical Additive Valuations and Two-Agent General Additive Valuations

This module formalizes Section 4 (`Identical Additive Valuations`, `main.tex:168-252`) of Hirotaka
Yoneda and Masataka Yoneda, *Fair Division with Soft Conflicts* (`arXiv:2602.20929`).

## Main definitions

* `Papers.arxiv_2602_20929.roundBlock`, `prefixBlock`, `IsRoundRobinAllocation`: round blocks
  `M_i` and round-robin allocations (`main.tex:178-180`).
* `Papers.arxiv_2602_20929.cyclicShiftStep`: one cyclic-shift extension `A^{(s)}`
  (`main.tex:199,232-233`).
* `Papers.arxiv_2602_20929.cyclicShiftRRTimed`, `cyclicShiftRR`: timed `TimeM ℕ` implementation
  of Algorithm 1 (`alg:cyclic_round_robin`, `main.tex:224-239`), using
  `Cslib.Algorithms.Lean.TimeM.mergeSort` for sorting goods by decreasing valuation.
* `Papers.arxiv_2602_20929.twoAgentsCutAndChooseTimed`, `twoAgentsCutAndChoose`: cut-and-choose
  extension to two agents with general additive valuations (`thm:two-agents`, `main.tex:245-252`).

## Main results

* `Papers.arxiv_2602_20929.isEF1_of_isRoundRobinAllocation` (`lem:round-robin`,
  `main.tex:182-191`): round-robin allocations are EF1 for sorted identical valuations.
* `Papers.arxiv_2602_20929.sum_cyclicShift_violation_increase` and
  `exists_cyclicShift_violation_increase_le` (`lem:cyclic1`, `main.tex:201-208`): averaging over
  the `n` cyclic shifts gives a shift with violation increase at most
  `|E(M_1 ∪ ... ∪ M_{i-1}, M_i)| / n`.
* `Papers.arxiv_2602_20929.cyclicShiftRR_spec` (Theorem, `main.tex:212-222`): `CyclicShiftRR`
  computes a complete balanced EF1 allocation with at most `|E| / n` violations in
  `≤ m * ⌈log₂ m⌉ + 6 * m + 2 * |E|` elementary operations (`O(m log m + |E|)`).
* `Papers.arxiv_2602_20929.twoAgentsCutAndChoose_spec` (`thm:two-agents`, `main.tex:245-252`):
  for two agents and general additive valuations, computes a complete balanced EF1 allocation with
  at most `|E| / 2` violations in `≤ m * ⌈log₂ m⌉ + 8 * m + 2 * |E|` operations.
-/

public section

namespace Papers.arxiv_2602_20929

open Cslib.GameTheory.FairDivision.Indivisible
open Cslib.Algorithms.Lean

/-! ### Round-Robin Allocations (`main.tex:172-191`) -/

/-- Embedding of the `j`-th good in round `t` (`0 ≤ t < r`, `0 ≤ j < n`) into `Fin (r * n)`. -/
def roundGoodEmb (n r : ℕ) (t : Fin r) : Fin n ↪ Fin (r * n) where
  toFun j := ⟨t.val * n + j.val, by
    have ht : t.val + 1 ≤ r := t.isLt
    calc t.val * n + j.val < t.val * n + n := Nat.add_lt_add_left j.isLt _
      _ = (t.val + 1) * n := (Nat.succ_mul t.val n).symm
      _ ≤ r * n := Nat.mul_le_mul_right n ht⟩
  inj' j₁ j₂ h := Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

/-- Value of `roundGoodEmb`. -/
theorem roundGoodEmb_val (n r : ℕ) (t : Fin r) (j : Fin n) :
    (roundGoodEmb n r t j).val = t.val * n + j.val := by
  rfl

/-- The `t`-th round block `M_t = {t * n, ..., t * n + n - 1} ⊆ Fin (r * n)` (`main.tex:179,197`).
-/
def roundBlock (n r : ℕ) (t : Fin r) : Finset (Fin (r * n)) :=
  Finset.univ.map (roundGoodEmb n r t)

/-- The prefix block `M_0 ∪ ... ∪ M_{t-1} = {g | g < t * n}` of goods from earlier rounds. -/
def prefixBlock (n r : ℕ) (t : ℕ) : Finset (Fin (r * n)) :=
  Finset.univ.filter fun g : Fin (r * n) ↦ g.val < t * n

/-- Membership characterization for `roundBlock`. -/
theorem mem_roundBlock_iff {n r : ℕ} {t : Fin r} {g : Fin (r * n)} :
    g ∈ roundBlock n r t ↔ t.val * n ≤ g.val ∧ g.val < (t.val + 1) * n := by
  simp only [roundBlock, Finset.mem_map, Finset.mem_univ, true_and, Fin.ext_iff, roundGoodEmb_val]
  constructor
  · rintro ⟨j, hEq⟩
    rw [← hEq]
    exact ⟨Nat.le_add_right _ _, by rw [Nat.succ_mul]; exact Nat.add_lt_add_left j.isLt _⟩
  · rintro ⟨hlo, hhi⟩
    have hlt : g.val - t.val * n < n := by rw [Nat.succ_mul] at hhi; omega
    exact ⟨⟨g.val - t.val * n, hlt⟩, by dsimp only; omega⟩

/-- Each round block contains `n` goods. -/
theorem card_roundBlock (n r : ℕ) (t : Fin r) : (roundBlock n r t).card = n := by
  rw [roundBlock, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Distinct round blocks are disjoint. -/
theorem pairwise_disjoint_roundBlock (n r : ℕ) :
    Pairwise fun t₁ t₂ : Fin r ↦ Disjoint (roundBlock n r t₁) (roundBlock n r t₂) := by
  intro t₁ t₂ hne
  refine Finset.disjoint_left.mpr fun g h₁ h₂ ↦ ?_
  rw [mem_roundBlock_iff] at h₁ h₂
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have : (t₁.val + 1) * n ≤ t₂.val * n := Nat.mul_le_mul_right n hlt
    omega
  · have : (t₂.val + 1) * n ≤ t₁.val * n := Nat.mul_le_mul_right n hgt
    omega

/-- The round blocks cover all `r * n` goods. -/
theorem biUnion_roundBlock (n r : ℕ) :
    Finset.univ.biUnion (roundBlock n r) = Finset.univ := by
  ext g
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, mem_roundBlock_iff]
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    have hlt : g.val < r * n := g.isLt
    have hrn : r * n = 0 := by rw [hn0, Nat.mul_zero]
    omega
  have hdiv : g.val / n < r := (Nat.div_lt_iff_lt_mul hn).mpr g.isLt
  refine ⟨⟨g.val / n, hdiv⟩, Nat.div_mul_le_self g.val n, ?_⟩
  rw [Nat.succ_mul]
  have hdm : n * (g.val / n) + g.val % n = g.val := Nat.div_add_mod g.val n
  have hmlt : g.val % n < n := Nat.mod_lt g.val hn
  have hcomm : g.val / n * n = n * (g.val / n) := Nat.mul_comm _ _
  dsimp only
  omega

/-- Definition (`main.tex:178-180`): an allocation `A` of `r * n` goods is a *round-robin
allocation* if in every round `t : Fin r`, every agent holds exactly one good from
`roundBlock n r t`. -/
def IsRoundRobinAllocation {n r : ℕ} (A : BundleAllocation n (r * n)) : Prop :=
  ∀ (t : Fin r) (i : Fin n), (A.bundle i ∩ roundBlock n r t).card = 1

/-- Every round-robin allocation is complete. -/
theorem isComplete_of_isRoundRobinAllocation {n r : ℕ} {A : BundleAllocation n (r * n)}
    (hRR : IsRoundRobinAllocation A) : A.IsComplete := by
  intro g
  have hmem : g ∈ Finset.univ.biUnion (roundBlock n r) := by
    rw [biUnion_roundBlock]; exact Finset.mem_univ g
  rcases Finset.mem_biUnion.mp hmem with ⟨t, _, hgt⟩
  have hEq : Finset.univ.biUnion (fun i : Fin n ↦ A.bundle i ∩ roundBlock n r t) =
      roundBlock n r t := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨_, _, hx⟩
      exact (Finset.mem_inter.mp hx).2
    · rw [Finset.card_biUnion (fun i _ j _ hij ↦
            (A.pairwiseDisjoint hij).mono Finset.inter_subset_left Finset.inter_subset_left),
          card_roundBlock]
      simp [hRR t]
  rw [← hEq, Finset.mem_biUnion] at hgt
  rcases hgt with ⟨i, _, hi⟩
  exact ⟨i, (Finset.mem_inter.mp hi).1⟩

/-- Every agent holds exactly `r` goods in a round-robin allocation of `r * n` goods. -/
theorem card_bundle_of_isRoundRobinAllocation {n r : ℕ} {A : BundleAllocation n (r * n)}
    (hRR : IsRoundRobinAllocation A) (i : Fin n) :
    (A.bundle i).card = r := by
  have hEq : A.bundle i = Finset.univ.biUnion fun t : Fin r ↦ A.bundle i ∩ roundBlock n r t := by
    ext g
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
    constructor
    · intro hg
      have : g ∈ Finset.univ.biUnion (roundBlock n r) := by
        rw [biUnion_roundBlock]; exact Finset.mem_univ g
      rcases Finset.mem_biUnion.mp this with ⟨t, _, hgt⟩
      exact ⟨t, hg, hgt⟩
    · rintro ⟨_, hg, _⟩; exact hg
  rw [hEq, Finset.card_biUnion (fun t₁ _ t₂ _ ht ↦
    (pairwise_disjoint_roundBlock n r ht).mono Finset.inter_subset_right
      Finset.inter_subset_right)]
  rw [Finset.sum_congr rfl fun t _ ↦ hRR t i]
  simp

/-- **Lemma (`lem:round-robin`, `main.tex:182-191`)**: under identical additive valuations sorted in
nonincreasing order (`Antitone w`), every round-robin allocation is EF1. -/
theorem isEF1_of_isRoundRobinAllocation {n r : ℕ} {R : Type*}
    [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    {W : AdditiveValuation n (r * n) R} (w : Fin (r * n) → R)
    (hId : ∀ i : Fin n, W.weight i = w) (hSort : Antitone w)
    {A : BundleAllocation n (r * n)} (hRR : IsRoundRobinAllocation A) :
    W.toMonotoneValuation.IsEF1 A := by
  classical
  have hPick : ∀ (i : Fin n) (t : Fin r), ∃ g : Fin (r * n), A.bundle i ∩ roundBlock n r t = {g} :=
    fun i t ↦ Finset.card_eq_one.mp (hRR t i)
  let pick (i : Fin n) (t : Fin r) : Fin (r * n) := (hPick i t).choose
  have hPickSpec : ∀ i t, A.bundle i ∩ roundBlock n r t = {pick i t} :=
    fun i t ↦ (hPick i t).choose_spec
  have hPickMem : ∀ i t, pick i t ∈ A.bundle i ∧ pick i t ∈ roundBlock n r t := by
    intro i t
    have hmem : pick i t ∈ A.bundle i ∩ roundBlock n r t := by rw [hPickSpec i t]; simp
    exact Finset.mem_inter.mp hmem
  have hPickInj : ∀ i : Fin n, Function.Injective (pick i) := by
    intro i t₁ t₂ hEq
    by_contra hne
    have h1 := (hPickMem i t₁).2
    have h2 := (hPickMem i t₂).2
    rw [hEq] at h1
    exact Finset.disjoint_left.mp (pairwise_disjoint_roundBlock n r hne) h1 h2
  have hBundleEq : ∀ i : Fin n, A.bundle i = Finset.univ.image (pick i) := by
    intro i
    ext g
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hg
      have : g ∈ Finset.univ.biUnion (roundBlock n r) := by
        rw [biUnion_roundBlock]; exact Finset.mem_univ g
      rcases Finset.mem_biUnion.mp this with ⟨t, _, hgt⟩
      have hmem : g ∈ A.bundle i ∩ roundBlock n r t := Finset.mem_inter.mpr ⟨hg, hgt⟩
      rw [hPickSpec i t, Finset.mem_singleton] at hmem
      exact ⟨t, hmem.symm⟩
    · rintro ⟨t, rfl⟩
      exact (hPickMem i t).1
  intro i j
  simp only [AdditiveValuation.toMonotoneValuation_val]
  cases r with
  | zero =>
    left
    have hEmpty : A.bundle j = ∅ := by rw [hBundleEq j]; simp
    rw [hEmpty, W.bundleVal_empty]
    exact W.bundleVal_nonneg i _
  | succ r' =>
    right
    let t0 : Fin (r' + 1) := ⟨0, Nat.zero_lt_succ r'⟩
    refine ⟨pick j t0, (hPickMem j t0).1, ?_⟩
    have hSdiff : A.bundle j \ {pick j t0} =
        (Finset.univ : Finset (Fin r')).image fun t ↦ pick j t.succ := by
      ext g
      rw [hBundleEq j]
      simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨t, rfl⟩, hne⟩
        cases t using Fin.cases with
        | zero => exact absurd rfl hne
        | succ t' => exact ⟨t', rfl⟩
      · rintro ⟨t', rfl⟩
        exact ⟨⟨t'.succ, rfl⟩, fun hEq ↦ Fin.succ_ne_zero t' (hPickInj j hEq)⟩
    have hInjSucc : Function.Injective fun t : Fin r' ↦ pick j t.succ :=
      (hPickInj j).comp (Fin.succ_injective r')
    unfold AdditiveValuation.bundleVal
    rw [hId i, hSdiff, Finset.sum_image (fun _ _ _ _ h ↦ hInjSucc h), hBundleEq i,
      Finset.sum_image (fun _ _ _ _ h ↦ hPickInj i h)]
    calc ∑ t : Fin r', w (pick j t.succ)
        ≤ ∑ t : Fin r', w (pick i t.castSucc) := by
          refine Finset.sum_le_sum fun t _ ↦ hSort ?_
          have h1 := (mem_roundBlock_iff.mp (hPickMem i t.castSucc).2).2
          have h2 := (mem_roundBlock_iff.mp (hPickMem j t.succ).2).1
          have hle : (pick i t.castSucc).val ≤ (pick j t.succ).val := by
            simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
            omega
          exact Fin.le_iff_val_le_val.mpr hle
      _ ≤ ∑ t : Fin (r' + 1), w (pick i t) := by
          rw [Fin.sum_univ_castSucc]
          have hnn : 0 ≤ w (pick i (Fin.last r')) := by
            simpa [hId i] using W.weight_nonneg i (pick i (Fin.last r'))
          exact le_add_of_nonneg_right hnn

/-! ### Cyclic Shift Step and Lemma (`lem:cyclic1`, `main.tex:199-208`) -/

/-- Embedding assigning agent `a : Fin n` to good `t * n + (a + s) % n` in round `t` under cyclic
shift `s : Fin n` (`main.tex:199,232`). -/
def cyclicGood (n r : ℕ) (hn : 0 < n) (t : Fin r) (s : Fin n) : Fin n ↪ Fin (r * n) where
  toFun a := roundGoodEmb n r t ⟨(a.val + s.val) % n, Nat.mod_lt _ hn⟩
  inj' a₁ a₂ h := by
    have hEq := congrArg Fin.val ((roundGoodEmb n r t).injective h)
    dsimp only at hEq
    have h₁ : a₁.val < n := a₁.isLt
    have h₂ : a₂.val < n := a₂.isLt
    have hs : s.val < n := s.isLt
    by_cases hc₁ : a₁.val + s.val < n <;> by_cases hc₂ : a₂.val + s.val < n
    · rw [Nat.mod_eq_of_lt hc₁, Nat.mod_eq_of_lt hc₂] at hEq
      exact Fin.ext (by omega)
    · have hge₂ : n ≤ a₂.val + s.val := Nat.not_lt.mp hc₂
      have hlt₂ : a₂.val + s.val - n < n := by omega
      rw [Nat.mod_eq_of_lt hc₁, Nat.mod_eq_sub_mod hge₂, Nat.mod_eq_of_lt hlt₂] at hEq
      exact Fin.ext (by omega)
    · have hge₁ : n ≤ a₁.val + s.val := Nat.not_lt.mp hc₁
      have hlt₁ : a₁.val + s.val - n < n := by omega
      rw [Nat.mod_eq_sub_mod hge₁, Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hc₂] at hEq
      exact Fin.ext (by omega)
    · have hge₁ : n ≤ a₁.val + s.val := Nat.not_lt.mp hc₁
      have hge₂ : n ≤ a₂.val + s.val := Nat.not_lt.mp hc₂
      have hlt₁ : a₁.val + s.val - n < n := by omega
      have hlt₂ : a₂.val + s.val - n < n := by omega
      rw [Nat.mod_eq_sub_mod hge₁, Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_sub_mod hge₂,
        Nat.mod_eq_of_lt hlt₂] at hEq
      exact Fin.ext (by omega)

theorem cyclicGood_apply (n r : ℕ) (hn : 0 < n) (t : Fin r) (s a : Fin n) :
    cyclicGood n r hn t s a = roundGoodEmb n r t ⟨(a.val + s.val) % n, Nat.mod_lt _ hn⟩ := by
  rfl

/-- Image of `cyclicGood` across all agents is `roundBlock n r t`. -/
theorem image_cyclicGood (n r : ℕ) (hn : 0 < n) (t : Fin r) (s : Fin n) :
    Finset.univ.image (cyclicGood n r hn t s) = roundBlock n r t := by
  ext g
  simp only [Finset.mem_image, Finset.mem_univ, true_and, roundBlock, Finset.mem_map,
    cyclicGood_apply]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨⟨(a.val + s.val) % n, Nat.mod_lt _ hn⟩, rfl⟩
  · rintro ⟨j, rfl⟩
    let aVal : ℕ := (j.val + n - s.val) % n
    refine ⟨⟨aVal, Nat.mod_lt _ hn⟩, ?_⟩
    congr 1
    apply Fin.ext
    dsimp only [aVal]
    have hj := j.isLt
    have hs := s.isLt
    by_cases hjs : s.val ≤ j.val
    · have h1 : j.val + n - s.val = (j.val - s.val) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.val - s.val < n)]
      have h2 : j.val - s.val + s.val = j.val := by omega
      rw [h2, Nat.mod_eq_of_lt hj]
    · have hlt : j.val + n - s.val < n := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have h2 : j.val + n - s.val + s.val = j.val + n := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

theorem cyclicGood_notMem_prefixBlock {n r : ℕ} (hn : 0 < n) (t : Fin r) (s a : Fin n) :
    cyclicGood n r hn t s a ∉ prefixBlock n r t.val := by
  simp only [prefixBlock, Finset.mem_filter, Finset.mem_univ, true_and, cyclicGood_apply,
    roundGoodEmb_val, not_lt]
  exact Nat.le_add_right _ _

/-- Candidate allocation `A^{(s)}` obtained from `A` (on `prefixBlock n r t`) by assigning
`roundBlock n r t` with cyclic shift `s` (`main.tex:199,232-233`). -/
def cyclicShiftStep {n r : ℕ} (hn : 0 < n) (A : BundleAllocation n (r * n)) (t : Fin r)
    (hP : A.allocatedGoods = prefixBlock n r t.val) (s : Fin n) : BundleAllocation n (r * n) :=
  assignRound A (cyclicGood n r hn t s) fun a ↦ hP ▸ cyclicGood_notMem_prefixBlock hn t s a

/-- Allocated goods after one cyclic-shift step. -/
theorem allocatedGoods_cyclicShiftStep {n r : ℕ} (hn : 0 < n) (A : BundleAllocation n (r * n))
    (t : Fin r) (hP : A.allocatedGoods = prefixBlock n r t.val) (s : Fin n) :
    (cyclicShiftStep hn A t hP s).allocatedGoods = prefixBlock n r (t.val + 1) := by
  rw [cyclicShiftStep, allocatedGoods_assignRound, hP, image_cyclicGood]
  ext g
  simp only [Finset.mem_union, prefixBlock, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_roundBlock_iff]
  constructor
  · rintro (h | ⟨_, hhi⟩)
    · exact lt_of_lt_of_le h (Nat.mul_le_mul_right n (Nat.le_succ t.val))
    · exact hhi
  · intro hlt
    by_cases h : g.val < t.val * n
    · exact Or.inl h
    · exact Or.inr ⟨Nat.not_lt.mp h, hlt⟩

/-- Violation count after one cyclic-shift step. -/
theorem violations_cyclicShiftStep {n r : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin (r * n)))
    (A : BundleAllocation n (r * n)) (t : Fin r)
    (hP : A.allocatedGoods = prefixBlock n r t.val) (s : Fin n) :
    violations G (cyclicShiftStep hn A t hP s) =
      violations G A + ∑ a : Fin n, degIn G (A.bundle a) (cyclicGood n r hn t s a) :=
  violations_assignRound G A (cyclicGood n r hn t s) _

/-- Exact sum identity in the proof of `lem:cyclic1` (`main.tex:207`): the sum of violation
increases over all `n` cyclic shifts `s : Fin n` equals `|E(M_0 ∪ ... ∪ M_{t-1}, M_t)|`. -/
theorem sum_cyclicShift_violation_increase {n r : ℕ} (hn : 0 < n)
    (G : SimpleGraph (Fin (r * n))) (A : BundleAllocation n (r * n)) (t : Fin r)
    (hP : A.allocatedGoods = prefixBlock n r t.val) :
    ∑ s : Fin n, (violations G (cyclicShiftStep hn A t hP s) - violations G A) =
      (edgesBetween G A.allocatedGoods (roundBlock n r t)).ncard := by
  have hStep : ∀ s : Fin n,
      violations G (cyclicShiftStep hn A t hP s) - violations G A =
        ∑ a : Fin n, degIn G (A.bundle a) (cyclicGood n r hn t s a) := fun s ↦ by
    rw [violations_cyclicShiftStep, Nat.add_sub_cancel_left]
  simp_rw [hStep]
  rw [Finset.sum_comm]
  have hInner : ∀ a : Fin n,
      ∑ s : Fin n, degIn G (A.bundle a) (cyclicGood n r hn t s a) =
        ∑ y ∈ roundBlock n r t, degIn G (A.bundle a) y := by
    intro a
    let f : Fin n → Fin (r * n) := fun s ↦ cyclicGood n r hn t s a
    have hf_eq : ∀ s : Fin n, f s = cyclicGood n r hn t a s := fun s ↦ by
      simp [f, cyclicGood_apply, Nat.add_comm]
    have hf_inj : Function.Injective f := fun s₁ s₂ hEq ↦
      (cyclicGood n r hn t a).injective (by simpa only [hf_eq] using hEq)
    have hf_img : Finset.univ.image f = roundBlock n r t := by
      have : Finset.univ.image f = Finset.univ.image (cyclicGood n r hn t a) := by
        ext x; simp [hf_eq]
      rw [this, image_cyclicGood]
    rw [← hf_img, Finset.sum_image (fun _ _ _ _ h ↦ hf_inj h)]
  simp_rw [hInner]
  rw [Finset.sum_comm]
  have hDisj : Disjoint A.allocatedGoods (roundBlock n r t) := by
    rw [hP]
    refine Finset.disjoint_left.mpr fun g h₁ h₂ ↦ ?_
    have hlt := (Finset.mem_filter.mp h₁).2
    have hge := (mem_roundBlock_iff.mp h₂).1
    omega
  rw [edgesBetween_ncard_eq_sum_degIn G hDisj]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  exact (degIn_biUnion G Finset.univ A.bundle (fun i _ j _ hij ↦ A.pairwiseDisjoint hij) y).symm

/-- **Lemma (`lem:cyclic1`, `main.tex:201-208`)**: there exists a cyclic shift `s : Fin n` whose
violation increase is at most `|E(M_0 ∪ ... ∪ M_{t-1}, M_t)| / n`. -/
theorem exists_cyclicShift_violation_increase_le {n r : ℕ} (hn : 0 < n)
    (G : SimpleGraph (Fin (r * n))) (A : BundleAllocation n (r * n)) (t : Fin r)
    (hP : A.allocatedGoods = prefixBlock n r t.val) :
    ∃ s : Fin n,
      ((violations G (cyclicShiftStep hn A t hP s) - violations G A : ℕ) : ℝ) ≤
        ((edgesBetween G A.allocatedGoods (roundBlock n r t)).ncard : ℝ) / n := by
  let inc (s : Fin n) : ℕ := violations G (cyclicShiftStep hn A t hP s) - violations G A
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨s, _, hsMin⟩ := Finset.exists_min_image Finset.univ inc hne
  refine ⟨s, ?_⟩
  have hMul : n * inc s ≤ (edgesBetween G A.allocatedGoods (roundBlock n r t)).ncard := by
    calc n * inc s = ∑ _u : Fin n, inc s := by simp
      _ ≤ ∑ u : Fin n, inc u := Finset.sum_le_sum fun u _ ↦ hsMin u (Finset.mem_univ u)
      _ = (edgesBetween G A.allocatedGoods (roundBlock n r t)).ncard :=
          sum_cyclicShift_violation_increase hn G A t hP
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [le_div_iff₀ hnPos, mul_comm]
  exact_mod_cast hMul

/-! ### Algorithm 1 (`alg:cyclic_round_robin`) and Time Analysis (`main.tex:212-239`) -/

/-- One round of `CyclicShiftRR` in `TimeM ℕ`: scans incident neighbors of goods in
`roundBlock n r t` (`∑_{y ∈ M_t} d(y)` ticks), scans `Fin n` to pick the shift `s*` minimizing the
violation increase (`n` ticks), and extends the allocation (`n` ticks). -/
noncomputable def cyclicShiftRoundTimed {n r : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin (r * n)))
    (A : BundleAllocation n (r * n)) (t : Fin r)
    (hP : A.allocatedGoods = prefixBlock n r t.val) :
    TimeM ℕ {A' : BundleAllocation n (r * n) // A'.allocatedGoods = prefixBlock n r (t.val + 1)} :=
  by
    classical
    let edgeScanTicks : ℕ := ∑ j : Fin n, deg G (roundGoodEmb n r t j)
    let delta (s : Fin n) : ℕ := ∑ a : Fin n, degIn G (A.bundle a) (cyclicGood n r hn t s a)
    let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let sMin : Fin n :=
      (Finset.univ.filter fun s : Fin n ↦ ∀ u : Fin n, delta s ≤ delta u).min' (by
        obtain ⟨s, _, hs⟩ := Finset.exists_min_image Finset.univ delta hne
        exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, fun u ↦ hs u (Finset.mem_univ u)⟩⟩)
    exact do
      TimeM.tick edgeScanTicks
      TimeM.tick n
      TimeM.tick n
      pure ⟨cyclicShiftStep hn A t hP sMin, allocatedGoods_cyclicShiftStep hn A t hP sMin⟩

/-- Multi-round core of `CyclicShiftRR` on `r * n` goods (already sorted in decreasing valuation
order), running rounds `0, 1, ..., k - 1` (`k ≤ r`). -/
noncomputable def cyclicShiftRRStepsTimed {n r : ℕ} (hn : 0 < n)
    (G : SimpleGraph (Fin (r * n))) :
    ∀ k : ℕ, k ≤ r →
      TimeM ℕ {A : BundleAllocation n (r * n) // A.allocatedGoods = prefixBlock n r k}
  | 0, _ =>
    pure ⟨BundleAllocation.empty, by
      ext g
      simp [prefixBlock]⟩
  | k + 1, hk => do
    let prev ← cyclicShiftRRStepsTimed hn G k (Nat.le_of_succ_le hk)
    cyclicShiftRoundTimed hn G prev.1 ⟨k, hk⟩ prev.2

private theorem cyclicShiftRoundTimed_spec {n r : ℕ} (hn : 0 < n)
    (G : SimpleGraph (Fin (r * n))) (A : BundleAllocation n (r * n)) (t : Fin r)
    (hP : A.allocatedGoods = prefixBlock n r t.val) :
    let res := cyclicShiftRoundTimed hn G A t hP
    (∀ t' : Fin r, t'.val < t.val → ∀ i : Fin n,
      res.ret.1.bundle i ∩ roundBlock n r t' = A.bundle i ∩ roundBlock n r t') ∧
    (∀ i : Fin n, (res.ret.1.bundle i ∩ roundBlock n r t).card = 1) ∧
    (∀ t' : Fin r, t.val < t'.val → ∀ i : Fin n, res.ret.1.bundle i ∩ roundBlock n r t' = ∅) ∧
    n * (violations G res.ret.1 - violations G A) ≤
      (edgesBetween G A.allocatedGoods (roundBlock n r t)).ncard ∧
    violations G A ≤ violations G res.ret.1 ∧
    res.time = 2 * n + ∑ j : Fin n, deg G (roundGoodEmb n r t j) := by
  classical
  dsimp only [cyclicShiftRoundTimed]
  let delta (s : Fin n) : ℕ := ∑ a : Fin n, degIn G (A.bundle a) (cyclicGood n r hn t s a)
  let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let hMinNe : (Finset.univ.filter fun s : Fin n ↦ ∀ u : Fin n, delta s ≤ delta u).Nonempty := by
    obtain ⟨s, _, hs⟩ := Finset.exists_min_image Finset.univ delta hne
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, fun u ↦ hs u (Finset.mem_univ u)⟩⟩
  let sMin : Fin n :=
    (Finset.univ.filter fun s : Fin n ↦ ∀ u : Fin n, delta s ≤ delta u).min' hMinNe
  have hsMin : ∀ u : Fin n, delta sMin ≤ delta u :=
    (Finset.mem_filter.mp (Finset.min'_mem _ hMinNe)).2
  have hRet : (do
      TimeM.tick (∑ j : Fin n, deg G (roundGoodEmb n r t j))
      TimeM.tick n
      TimeM.tick n
      pure (⟨cyclicShiftStep hn A t hP sMin,
        allocatedGoods_cyclicShiftStep hn A t hP sMin⟩ :
          {A' : BundleAllocation n (r * n) //
            A'.allocatedGoods = prefixBlock n r (t.val + 1)})).ret.1 =
      cyclicShiftStep hn A t hP sMin := by
    simp
  have hTime : (do
      TimeM.tick (∑ j : Fin n, deg G (roundGoodEmb n r t j))
      TimeM.tick n
      TimeM.tick n
      pure (⟨cyclicShiftStep hn A t hP sMin,
        allocatedGoods_cyclicShiftStep hn A t hP sMin⟩ :
          {A' : BundleAllocation n (r * n) //
            A'.allocatedGoods = prefixBlock n r (t.val + 1)})).time =
      2 * n + ∑ j : Fin n, deg G (roundGoodEmb n r t j) := by
    simp
    omega
  rw [hRet, hTime]
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl⟩
  · intro t' ht' i
    ext g
    simp only [cyclicShiftStep, assignRound_bundle, Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hg, hgt'⟩
      · exfalso
        have hgt : cyclicGood n r hn t sMin i ∈ roundBlock n r t := by
          rw [← image_cyclicGood n r hn t sMin]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
        exact Finset.disjoint_left.mp
          (pairwise_disjoint_roundBlock n r (Fin.ne_of_lt ht').symm) hgt hgt'
      · exact ⟨hg, hgt'⟩
    · rintro ⟨hg, hgt'⟩
      exact ⟨Or.inr hg, hgt'⟩
  · intro i
    have hEq : (cyclicShiftStep hn A t hP sMin).bundle i ∩ roundBlock n r t =
        {cyclicGood n r hn t sMin i} := by
      ext g
      simp only [cyclicShiftStep, assignRound_bundle, Finset.mem_inter, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hg, hgt⟩
        · rfl
        · exfalso
          have hmem : g ∈ prefixBlock n r t.val :=
            hP ▸ BundleAllocation.mem_allocatedGoods.mpr ⟨i, hg⟩
          have hlt := (Finset.mem_filter.mp hmem).2
          have hge := (mem_roundBlock_iff.mp hgt).1
          omega
      · rintro rfl
        refine ⟨Or.inl rfl, ?_⟩
        rw [← image_cyclicGood n r hn t sMin]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [hEq, Finset.card_singleton]
  · intro t' ht' i
    ext g
    simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
    intro hg hgt'
    have hmem : g ∈ (cyclicShiftStep hn A t hP sMin).allocatedGoods :=
      BundleAllocation.mem_allocatedGoods.mpr ⟨i, hg⟩
    rw [allocatedGoods_cyclicShiftStep] at hmem
    have hlt := (Finset.mem_filter.mp hmem).2
    have hge := (mem_roundBlock_iff.mp hgt').1
    have hle : (t.val + 1) * n ≤ t'.val * n := Nat.mul_le_mul_right n ht'
    omega
  · have hEqInc : violations G (cyclicShiftStep hn A t hP sMin) - violations G A = delta sMin := by
      rw [violations_cyclicShiftStep, Nat.add_sub_cancel_left]
    rw [hEqInc]
    calc n * delta sMin = ∑ _u : Fin n, delta sMin := by simp
      _ ≤ ∑ u : Fin n, delta u := Finset.sum_le_sum fun u _ ↦ hsMin u
      _ = ∑ u : Fin n, (violations G (cyclicShiftStep hn A t hP u) - violations G A) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [violations_cyclicShiftStep, Nat.add_sub_cancel_left]
      _ = (edgesBetween G A.allocatedGoods (roundBlock n r t)).ncard :=
          sum_cyclicShift_violation_increase hn G A t hP
  · rw [violations_cyclicShiftStep]
    exact Nat.le_add_right _ _

private theorem cyclicShiftRRStepsTimed_spec {n r : ℕ} (hn : 0 < n)
    (G : SimpleGraph (Fin (r * n))) :
    ∀ (k : ℕ) (hk : k ≤ r),
      let res := cyclicShiftRRStepsTimed hn G k hk
      let A := res.ret.1
      (∀ t : Fin r, t.val < k → ∀ i : Fin n, (A.bundle i ∩ roundBlock n r t).card = 1) ∧
      n * violations G A ≤ (edgesIn G (prefixBlock n r k)).ncard ∧
      res.time = 2 * k * n + ∑ t : Fin r, if t.val < k then
        ∑ j : Fin n, deg G (roundGoodEmb n r t j) else 0
  | 0, _ => by
    dsimp only [cyclicShiftRRStepsTimed]
    refine ⟨fun t ht _ ↦ by omega, ?_, ?_⟩
    · simp
    · simp
  | k + 1, hk => by
    have ih := cyclicShiftRRStepsTimed_spec hn G k (Nat.le_of_succ_le hk)
    set prevRes := cyclicShiftRRStepsTimed hn G k (Nat.le_of_succ_le hk)
    set A := prevRes.ret.1
    have hP : A.allocatedGoods = prefixBlock n r k := prevRes.ret.2
    let t : Fin r := ⟨k, hk⟩
    have hRound := cyclicShiftRoundTimed_spec hn G A t hP
    set stepRes := cyclicShiftRoundTimed hn G A t hP
    have hRetEq : (cyclicShiftRRStepsTimed hn G (k + 1) hk).ret.1 = stepRes.ret.1 := by
      simp [cyclicShiftRRStepsTimed, prevRes, A, t, stepRes]
    have hTimeEq : (cyclicShiftRRStepsTimed hn G (k + 1) hk).time =
        prevRes.time + stepRes.time := by
      simp [cyclicShiftRRStepsTimed, prevRes, A, t, stepRes]
    refine ⟨?_, ?_, ?_⟩
    · intro t' ht' i
      rw [hRetEq]
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with hlt | heq
      · rw [hRound.1 t' hlt i]
        exact ih.1 t' hlt i
      · have htEq : t' = t := Fin.ext heq
        subst htEq
        exact hRound.2.1 i
    · rw [hRetEq]
      have hDisj : Disjoint (prefixBlock n r k) (roundBlock n r t) := by
        refine Finset.disjoint_left.mpr fun g h₁ h₂ ↦ ?_
        have hlt := (Finset.mem_filter.mp h₁).2
        have hge := (mem_roundBlock_iff.mp h₂).1
        dsimp only [t] at hge
        omega
      have hUnion : prefixBlock n r k ∪ roundBlock n r t = prefixBlock n r (k + 1) := by
        ext g
        simp only [Finset.mem_union, prefixBlock, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_roundBlock_iff, t]
        constructor
        · rintro (h | ⟨_, hhi⟩)
          · exact lt_of_lt_of_le h (Nat.mul_le_mul_right n (Nat.le_succ k))
          · exact hhi
        · intro hlt
          by_cases h : g.val < k * n
          · exact Or.inl h
          · exact Or.inr ⟨Nat.not_lt.mp h, hlt⟩
      have hTele := edgesBetween_ncard_le_edgesIn_sdiff G hDisj
      rw [hUnion] at hTele
      have hInc := hRound.2.2.2.1
      rw [hP] at hInc
      have hMon := hRound.2.2.2.2.1
      calc n * violations G stepRes.ret.1
          = n * (violations G A + (violations G stepRes.ret.1 - violations G A)) := by
            rw [Nat.add_sub_of_le hMon]
        _ = n * violations G A + n * (violations G stepRes.ret.1 - violations G A) :=
            Nat.mul_add _ _ _
        _ ≤ (edgesIn G (prefixBlock n r k)).ncard +
              (edgesBetween G (prefixBlock n r k) (roundBlock n r t)).ncard :=
            Nat.add_le_add ih.2.1 hInc
        _ ≤ (edgesIn G (prefixBlock n r (k + 1))).ncard := by omega
    · rw [hTimeEq, ih.2.2, hRound.2.2.2.2.2]
      have hSumSplit :
          (∑ u : Fin r, if u.val < k + 1 then ∑ j : Fin n, deg G (roundGoodEmb n r u j) else 0) =
          (∑ u : Fin r, if u.val < k then ∑ j : Fin n, deg G (roundGoodEmb n r u j) else 0) +
            ∑ j : Fin n, deg G (roundGoodEmb n r t j) := by
        have hTerm : ∀ u : Fin r,
            (if u.val < k + 1 then ∑ j : Fin n, deg G (roundGoodEmb n r u j) else 0) =
            (if u.val < k then ∑ j : Fin n, deg G (roundGoodEmb n r u j) else 0) +
              if u = t then ∑ j : Fin n, deg G (roundGoodEmb n r u j) else 0 := by
          intro u
          by_cases hlt : u.val < k
          · have hne : u ≠ t := fun hEq ↦ by subst hEq; exact Nat.lt_irrefl k hlt
            rw [ite_eq_left (Nat.lt_succ_of_lt hlt), ite_eq_left hlt, ite_eq_right hne, add_zero]
          · by_cases heq : u = t
            · subst heq
              rw [ite_eq_left (Nat.lt_succ_self k), ite_eq_right hlt, ite_eq_left rfl, zero_add]
            · have hnot : ¬ u.val < k + 1 := by
                have hval : u.val ≠ k := fun hv ↦ heq (Fin.ext hv)
                omega
              rw [ite_eq_right hnot, ite_eq_right hlt, ite_eq_right heq, add_zero]
        simp_rw [hTerm]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp
      rw [hSumSplit]
      have hMul : 2 * (k + 1) * n = 2 * k * n + 2 * n := by
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_one]
      omega

/-- Relabel goods of an allocation via a permutation `π : Equiv.Perm (Fin m)`. -/
def mapGoods {n m : ℕ} (π : Equiv.Perm (Fin m)) (A : BundleAllocation n m) :
    BundleAllocation n m where
  bundle i := (A.bundle i).map π.toEmbedding
  pairwiseDisjoint i j hij :=
    Finset.disjoint_left.mpr fun g h₁ h₂ ↦ by
      rcases Finset.mem_map.mp h₁ with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_map.mp h₂ with ⟨x₂, hx₂, hEq⟩
      have hEq' : x₂ = x₁ := π.injective hEq
      exact Finset.disjoint_left.mp (A.pairwiseDisjoint hij) hx₁ (hEq' ▸ hx₂)

/-- Pull back a graph along a good permutation `π`. -/
def comapGraph {m : ℕ} (π : Equiv.Perm (Fin m)) (G : SimpleGraph (Fin m)) :
    SimpleGraph (Fin m) :=
  G.comap π

/-- Pull back an additive valuation along a good permutation `π`. -/
def comapValuation {n m : ℕ} {R : Type*} [AddCommMonoid R] [PartialOrder R]
    (π : Equiv.Perm (Fin m)) (W : AdditiveValuation n m R) : AdditiveValuation n m R where
  weight i g := W.weight i (π g)
  weight_nonneg i g := W.weight_nonneg i (π g)

private theorem isComplete_mapGoods {n m : ℕ} (π : Equiv.Perm (Fin m))
    {A : BundleAllocation n m} (hA : A.IsComplete) : (mapGoods π A).IsComplete := fun g ↦ by
  obtain ⟨i, hi⟩ := hA (π.symm g)
  exact ⟨i, Finset.mem_map.mpr ⟨π.symm g, hi, by simp⟩⟩

private theorem isBalanced_mapGoods {n m : ℕ} (π : Equiv.Perm (Fin m))
    {A : BundleAllocation n m} (hA : IsBalanced A) : IsBalanced (mapGoods π A) := by
  rw [isBalanced_iff] at hA ⊢
  intro i j
  simpa [mapGoods] using hA i j

private theorem isEF1_mapGoods {n m : ℕ} {R : Type*}
    [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    (π : Equiv.Perm (Fin m)) (W : AdditiveValuation n m R) {A : BundleAllocation n m}
    (hEF1 : (comapValuation π W).toMonotoneValuation.IsEF1 A) :
    W.toMonotoneValuation.IsEF1 (mapGoods π A) := by
  have hVal : ∀ i S, W.bundleVal i (S.map π.toEmbedding) = (comapValuation π W).bundleVal i S :=
    fun i S ↦ Finset.sum_map S π.toEmbedding (W.weight i)
  intro i j
  simp only [AdditiveValuation.toMonotoneValuation_val, mapGoods, hVal]
  rcases hEF1 i j with hle | ⟨g, hg, hle⟩
  · exact Or.inl hle
  · right
    refine ⟨π g, Finset.mem_map.mpr ⟨g, hg, rfl⟩, ?_⟩
    have hSdiff : (A.bundle j).map π.toEmbedding \ {π g} =
        (A.bundle j \ {g}).map π.toEmbedding := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_map, Finset.mem_singleton, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hne⟩
        exact ⟨y, ⟨hy, fun hEq ↦ hne (congrArg π hEq)⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hne⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, fun hEq ↦ hne (π.injective hEq)⟩
    rw [hSdiff, hVal]
    exact hle

private theorem edgeCount_comapGraph {m : ℕ} (π : Equiv.Perm (Fin m)) (G : SimpleGraph (Fin m)) :
    edgeCount (comapGraph π G) = edgeCount G := by
  let f : Sym2 (Fin m) → Sym2 (Fin m) := Sym2.map π
  have hf_inj : Function.Injective f := Sym2.map.injective π.injective
  have hImg : G.edgeSet = f '' (comapGraph π G).edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, comapGraph, Set.mem_image, f]
      constructor
      · intro hadj
        refine ⟨s(π.symm u, π.symm v), by simpa using hadj, ?_⟩
        change s(π (π.symm u), π (π.symm v)) = s(u, v)
        simp
      · rintro ⟨e', he', hEq⟩
        induction e' using Sym2.ind with
        | _ x y =>
          change s(π x, π y) = s(u, v) at hEq
          rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact he'
          · exact G.adj_symm he'
  rw [edgeCount_eq_ncard, edgeCount_eq_ncard, hImg, Set.ncard_image_of_injective _ hf_inj]

private theorem violations_mapGoods {n m : ℕ} (π : Equiv.Perm (Fin m)) (G : SimpleGraph (Fin m))
    (A : BundleAllocation n m) :
    violations G (mapGoods π A) = violations (comapGraph π G) A := by
  let f : Sym2 (Fin m) → Sym2 (Fin m) := Sym2.map π
  have hf_inj : Function.Injective f := Sym2.map.injective π.injective
  have hImg : violatedEdges G (mapGoods π A) = f '' violatedEdges (comapGraph π G) A := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_violatedEdges]
      simp only [SimpleGraph.mem_edgeSet, Set.mem_image, f]
      constructor
      · rintro ⟨hadj, i, hall⟩
        refine ⟨s(π.symm u, π.symm v), ?_, ?_⟩
        · rw [mem_violatedEdges]
          refine ⟨by simpa [comapGraph] using hadj, i, fun z hz ↦ ?_⟩
          rcases Sym2.mem_iff.mp hz with rfl | rfl
          · have hu := hall u (Sym2.mem_mk_left u v)
            rcases Finset.mem_map.mp hu with ⟨x, hx, hxEq⟩
            have : x = π.symm u := by simpa using congrArg π.symm hxEq
            exact this ▸ hx
          · have hv := hall v (Sym2.mem_mk_right u v)
            rcases Finset.mem_map.mp hv with ⟨x, hx, hxEq⟩
            have : x = π.symm v := by simpa using congrArg π.symm hxEq
            exact this ▸ hx
        · change s(π (π.symm u), π (π.symm v)) = s(u, v)
          simp
      · rintro ⟨e', he', hEq⟩
        rw [mem_violatedEdges] at he'
        induction e' using Sym2.ind with
        | _ x y =>
          change s(π x, π y) = s(u, v) at hEq
          have hx : x ∈ A.bundle he'.2.choose := he'.2.choose_spec x (Sym2.mem_mk_left x y)
          have hy : y ∈ A.bundle he'.2.choose := he'.2.choose_spec y (Sym2.mem_mk_right x y)
          rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨he'.1, he'.2.choose, fun z hz ↦ ?_⟩
            rcases Sym2.mem_iff.mp hz with rfl | rfl
            · exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
            · exact Finset.mem_map.mpr ⟨y, hy, rfl⟩
          · refine ⟨G.adj_symm he'.1, he'.2.choose, fun z hz ↦ ?_⟩
            rcases Sym2.mem_iff.mp hz with rfl | rfl
            · exact Finset.mem_map.mpr ⟨y, hy, rfl⟩
            · exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
  rw [violations_eq_ncard, violations_eq_ncard, hImg, Set.ncard_image_of_injective _ hf_inj]

/-- Key type for sorting goods in nonincreasing valuation order via `TimeM.mergeSort`. -/
private structure DescValKey (R : Type) (m : ℕ) where
  val : Rᵒᵈ
  idx : Fin m
  deriving DecidableEq

private instance instLinearOrderDescValKey {R : Type} [LinearOrder R] {m : ℕ} :
    LinearOrder (DescValKey R m) :=
  LinearOrder.lift' (fun k : DescValKey R m ↦ toLex (k.val, k.idx)) fun a b h ↦ by
    have hPair : (a.val, a.idx) = (b.val, b.idx) := ofLex.injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at hPair
    rcases hPair with ⟨rfl, rfl⟩
    rfl

/-- Sort `Fin m` in nonincreasing order of `w : Fin m → R` using `Cslib`'s `TimeM.mergeSort`,
returning a permutation `π : Equiv.Perm (Fin m)` with `Antitone (w ∘ π)` in at most
`m * ⌈log₂ m⌉` comparison ticks. -/
noncomputable def sortGoodsDescTimed {m : ℕ} {R : Type} [LinearOrder R] (w : Fin m → R) :
    TimeM ℕ (Equiv.Perm (Fin m)) := by
  classical
  let keys : List (DescValKey R m) :=
    (List.finRange m).map fun g ↦ ⟨OrderDual.toDual (w g), g⟩
  let sortedM := TimeM.mergeSort keys
  let sorted := sortedM.ret
  have hPerm : List.Perm sorted keys := TimeM.mergeSort_perm keys
  have hLen : sorted.length = m := by
    rw [hPerm.length_eq, List.length_map, List.length_finRange]
  let f : Fin m → Fin m := fun i ↦ (sorted.get ⟨i.val, hLen.symm ▸ i.isLt⟩).idx
  have hf_inj : Function.Injective f := by
    have hNodupIdx : (sorted.map DescValKey.idx).Nodup := by
      have hPermIdx : List.Perm (sorted.map DescValKey.idx) (List.finRange m) := by
        have h1 := hPerm.map DescValKey.idx
        have h2 : keys.map DescValKey.idx = List.finRange m := by
          simp [keys, List.map_map, Function.comp_def]
        exact h2 ▸ h1
      exact hPermIdx.nodup_iff.mpr (List.nodup_finRange m)
    intro i j hEq
    have hGet : (sorted.map DescValKey.idx).get ⟨i.val, by simp [hLen]⟩ =
        (sorted.map DescValKey.idx).get ⟨j.val, by simp [hLen]⟩ := by
      simpa [f] using hEq
    have hIdxEq := (List.nodup_iff_injective_get.mp hNodupIdx) hGet
    exact Fin.ext (by simpa using congrArg Fin.val hIdxEq)
  exact sortedM >>= fun _ ↦ pure (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj))

private theorem sortGoodsDescTimed_spec {m : ℕ} {R : Type} [LinearOrder R] (w : Fin m → R) :
    Antitone (w ∘ (sortGoodsDescTimed w).ret) ∧
      (sortGoodsDescTimed w).time ≤ m * Nat.clog 2 m := by
  classical
  dsimp only [sortGoodsDescTimed]
  let keys : List (DescValKey R m) :=
    (List.finRange m).map fun g ↦ ⟨OrderDual.toDual (w g), g⟩
  have hTime : (TimeM.mergeSort keys).time ≤ m * Nat.clog 2 m := by
    have h := TimeM.mergeSort_time keys
    simpa [keys] using h
  have hSorted : TimeM.IsSorted (TimeM.mergeSort keys).ret := TimeM.mergeSort_sorted keys
  have hPerm : List.Perm (TimeM.mergeSort keys).ret keys := TimeM.mergeSort_perm keys
  have hLen : (TimeM.mergeSort keys).ret.length = m := by
    rw [hPerm.length_eq, List.length_map, List.length_finRange]
  refine ⟨?_, ?_⟩
  · intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hPw := (List.pairwise_iff_get.mp hSorted) ⟨i.val, hLen.symm ▸ i.isLt⟩
        ⟨j.val, hLen.symm ▸ j.isLt⟩ (by simpa using hlt)
      have hKeyVal : ∀ k ∈ (TimeM.mergeSort keys).ret,
          OrderDual.ofDual k.val = w k.idx := by
        intro k hk
        have hk' := hPerm.subset hk
        rcases List.mem_map.mp hk' with ⟨g, _, rfl⟩
        rfl
      have hValI := hKeyVal _ (List.get_mem _ ⟨i.val, hLen.symm ▸ i.isLt⟩)
      have hValJ := hKeyVal _ (List.get_mem _ ⟨j.val, hLen.symm ▸ j.isLt⟩)
      have hLex : toLex ((TimeM.mergeSort keys).ret.get ⟨i.val, hLen.symm ▸ i.isLt⟩ |>.val,
          (TimeM.mergeSort keys).ret.get ⟨i.val, hLen.symm ▸ i.isLt⟩ |>.idx) ≤
          toLex ((TimeM.mergeSort keys).ret.get ⟨j.val, hLen.symm ▸ j.isLt⟩ |>.val,
          (TimeM.mergeSort keys).ret.get ⟨j.val, hLen.symm ▸ j.isLt⟩ |>.idx) := hPw
      have hFst : ((TimeM.mergeSort keys).ret.get ⟨i.val, hLen.symm ▸ i.isLt⟩).val ≤
          ((TimeM.mergeSort keys).ret.get ⟨j.val, hLen.symm ▸ j.isLt⟩).val :=
        (Prod.Lex.le_iff.mp hLex).elim (fun h ↦ le_of_lt h) (fun h ↦ le_of_eq h.1)
      have hFst' : OrderDual.ofDual
          ((TimeM.mergeSort keys).ret.get ⟨j.val, hLen.symm ▸ j.isLt⟩).val ≤
          OrderDual.ofDual ((TimeM.mergeSort keys).ret.get ⟨i.val, hLen.symm ▸ i.isLt⟩).val :=
        hFst
      simpa only [Function.comp_apply, Equiv.ofBijective_apply, TimeM.ret_bind, TimeM.ret_pure,
        hValI, hValJ] using hFst'
  · simpa only [TimeM.time_bind, TimeM.time_pure, add_zero] using hTime

/-- Trivial balanced zero-violation allocation when `m < n` (assign good `g` to agent `g.val`). -/
private def allocEachUnique (n m : ℕ) : BundleAllocation n m where
  bundle i := if h : i.val < m then {⟨i.val, h⟩} else ∅
  pairwiseDisjoint i j hij := by
    dsimp only
    split_ifs with hi hj
    · refine Finset.disjoint_singleton.mpr fun hEq ↦ hij (Fin.ext (by
        have := congrArg Fin.val hEq; simpa using this))
    · exact Finset.disjoint_empty_right _
    · exact Finset.disjoint_empty_left _
    · exact Finset.disjoint_empty_left _

private theorem dvd_add_pad {n : ℕ} (hn : 0 < n) (m : ℕ) : n ∣ m + (n - m % n) % n := by
  by_cases hrem : m % n = 0
  · simp [hrem, Nat.dvd_of_mod_eq_zero hrem]
  · have hmod : m % n < n := Nat.mod_lt m hn
    rw [Nat.mod_eq_of_lt (by omega : n - m % n < n)]
    have hdm : n * (m / n) + m % n = m := Nat.div_add_mod m n
    refine ⟨m / n + 1, ?_⟩
    rw [Nat.mul_add, Nat.mul_one]
    omega

private def congrAlloc {n a b : ℕ} (h : a = b) (A : BundleAllocation n a) :
    BundleAllocation n b where
  bundle i := (A.bundle i).map (finCongr h).toEmbedding
  pairwiseDisjoint i j hij :=
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      rcases Finset.mem_map.mp hx₁ with ⟨y₁, hy₁, rfl⟩
      rcases Finset.mem_map.mp hx₂ with ⟨y₂, hy₂, hEq⟩
      have hEq' : y₂ = y₁ := (finCongr h).injective hEq
      exact Finset.disjoint_left.mp (A.pairwiseDisjoint hij) hy₁ (hEq' ▸ hy₂)

/-- **Algorithm 1 (`alg:cyclic_round_robin`, `main.tex:224-239`)** in `TimeM ℕ`: computes a
complete, balanced EF1 allocation for identical additive valuations with at most `|E| / n` conflict
violations in `O(m log m + |E|)` elementary operations. -/
noncomputable def cyclicShiftRRTimed {n m : ℕ} {R : Type}
    [AddCommMonoid R] [LinearOrder R]
    (hn : 0 < n) (W : AdditiveValuation n m R) (G : SimpleGraph (Fin m)) :
    TimeM ℕ (BundleAllocation n m) := by
  by_cases hm0 : m = 0
  · subst hm0
    exact pure BundleAllocation.empty
  · by_cases hmn : m < n
    · exact do
        TimeM.tick m
        pure (allocEachUnique n m)
    · let d : ℕ := (n - m % n) % n
      let r : ℕ := (m + d) / n
      have hMul : r * n = m + d := Nat.div_mul_cancel (dvd_add_pad hn m)
      exact do
        let π ← sortGoodsDescTimed (W.weight ⟨0, hn⟩)
        let Gp : SimpleGraph (Fin (r * n)) :=
          (padGraph (comapGraph π G) d).comap (finCongr hMul)
        let res ← cyclicShiftRRStepsTimed hn Gp r le_rfl
        TimeM.tick m
        pure (mapGoods π (stripDummies (congrAlloc hMul res.1)))

/-- Pure allocation returned by `cyclicShiftRRTimed`. -/
noncomputable def cyclicShiftRR {n m : ℕ} {R : Type}
    [AddCommMonoid R] [LinearOrder R]
    (hn : 0 < n) (W : AdditiveValuation n m R) (G : SimpleGraph (Fin m)) :
    BundleAllocation n m :=
  (cyclicShiftRRTimed hn W G).ret

/-- `cyclicShiftRR` is the return value of `cyclicShiftRRTimed`. -/
theorem cyclicShiftRR_eq_ret {n m : ℕ} {R : Type}
    [AddCommMonoid R] [LinearOrder R]
    (hn : 0 < n) (W : AdditiveValuation n m R) (G : SimpleGraph (Fin m)) :
    cyclicShiftRR hn W G = (cyclicShiftRRTimed hn W G).ret := by rfl

/-- **Theorem (`main.tex:212-222`)**: for identical additive valuations, `CyclicShiftRR` computes
a complete, balanced EF1 allocation with at most `|E| / n` conflict violations in
`≤ m * ⌈log₂ m⌉ + 6 * m + 2 * |E|` elementary operations (`O(m log m + |E|)`). -/
theorem cyclicShiftRR_spec {n m : ℕ} {R : Type}
    [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    (hn : 0 < n) (W : AdditiveValuation n m R) (hId : IsIdentical W)
    (G : SimpleGraph (Fin m)) :
    let res := cyclicShiftRRTimed hn W G
    res.ret.IsComplete ∧
      IsBalanced res.ret ∧
      W.toMonotoneValuation.IsEF1 res.ret ∧
      (violations G res.ret : ℝ) ≤ (edgeCount G : ℝ) / n ∧
      res.time ≤ m * Nat.clog 2 m + 6 * m + 2 * edgeCount G := by
  by_cases hm0 : m = 0
  · subst hm0
    dsimp only [cyclicShiftRRTimed]
    rw [dite_eq_left rfl]
    refine ⟨fun g ↦ Fin.elim0 g, isBalanced_empty, W.toMonotoneValuation.isEF1_empty, ?_, ?_⟩
    · simp only [TimeM.ret_pure, violations_empty, Nat.cast_zero]
      positivity
    · simp
  · by_cases hmn : m < n
    · dsimp only [cyclicShiftRRTimed]
      rw [dite_eq_right hm0, dite_eq_left hmn]
      simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
        TimeM.time_pure, add_zero]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro g
        refine ⟨⟨g.val, lt_trans g.isLt hmn⟩, ?_⟩
        simp [allocEachUnique, g.isLt]
      · rw [isBalanced_iff]
        intro i j
        dsimp only [allocEachUnique]
        split_ifs <;> simp
      · intro i j
        simp only [AdditiveValuation.toMonotoneValuation_val]
        by_cases hj : j.val < m
        · right
          have hB : (allocEachUnique n m).bundle j = {⟨j.val, hj⟩} := by
            simp [allocEachUnique, hj]
          rw [hB]
          refine ⟨⟨j.val, hj⟩, Finset.mem_singleton_self _, ?_⟩
          rw [Finset.sdiff_self, W.bundleVal_empty]
          exact W.bundleVal_nonneg i _
        · left
          have hB : (allocEachUnique n m).bundle j = ∅ := by
            simp [allocEachUnique, hj]
          rw [hB, W.bundleVal_empty]
          exact W.bundleVal_nonneg i _
      · have hV0 : violations G (allocEachUnique n m) = 0 := by
          have hEmpty : violatedEdges G (allocEachUnique n m) = ∅ := by
            ext e
            induction e using Sym2.ind with
            | _ u v =>
              rw [mem_violatedEdges]
              simp only [SimpleGraph.mem_edgeSet, Set.mem_empty_iff_false, iff_false, not_and,
                not_exists]
              intro hadj i hall
              have hu := hall u (Sym2.mem_mk_left u v)
              have hv := hall v (Sym2.mem_mk_right u v)
              dsimp only [allocEachUnique] at hu hv
              split_ifs at hu hv with hi
              · rw [Finset.mem_singleton] at hu hv
                exact G.ne_of_adj hadj (hu.trans hv.symm)
              · exact Finset.notMem_empty u hu
          rw [violations_eq_ncard, hEmpty, Set.ncard_empty]
        rw [hV0, Nat.cast_zero]
        positivity
      · omega
    · dsimp only [cyclicShiftRRTimed]
      rw [dite_eq_right hm0, dite_eq_right hmn]
      set d : ℕ := (n - m % n) % n
      set r : ℕ := (m + d) / n
      have hd_lt : d < n := Nat.mod_lt _ hn
      have hge : n ≤ m := Nat.not_lt.mp hmn
      have hMul : r * n = m + d := Nat.div_mul_cancel (dvd_add_pad hn m)
      set πRes := sortGoodsDescTimed (W.weight ⟨0, hn⟩)
      set π := πRes.ret
      have hSortSpec := sortGoodsDescTimed_spec (W.weight ⟨0, hn⟩)
      let eCong : Fin (r * n) ≃ Fin (m + d) := finCongr hMul
      let Gpad : SimpleGraph (Fin (m + d)) := padGraph (comapGraph π G) d
      let Gp : SimpleGraph (Fin (r * n)) := Gpad.comap eCong
      set stepRes := cyclicShiftRRStepsTimed hn Gp r le_rfl
      have hStepSpec := cyclicShiftRRStepsTimed_spec hn Gp r le_rfl
      let A0 : BundleAllocation n (r * n) := stepRes.ret.1
      let Apad : BundleAllocation n (m + d) := congrAlloc hMul A0
      have hRR : IsRoundRobinAllocation A0 := fun t i ↦ hStepSpec.1 t t.isLt i
      have hComp0 : A0.IsComplete := isComplete_of_isRoundRobinAllocation hRR
      have hCompPad : Apad.IsComplete := fun x ↦ by
        obtain ⟨i, hi⟩ := hComp0 (eCong.symm x)
        exact ⟨i, Finset.mem_map.mpr ⟨eCong.symm x, hi, by simp [eCong]⟩⟩
      have hCardPad : ∀ i : Fin n, (Apad.bundle i).card = r := fun i ↦ by
        simp [Apad, congrAlloc, card_bundle_of_isRoundRobinAllocation hRR i]
      have hDummyPad : ∀ i : Fin n,
          ((Apad.bundle i).filter fun g : Fin (m + d) ↦ m ≤ g.val).card ≤ 1 := by
        intro i
        have hrPos : 0 < r := Nat.div_pos (by omega) hn
        let tLast : Fin r := ⟨r - 1, Nat.sub_lt hrPos Nat.zero_lt_one⟩
        have hSub : ((Apad.bundle i).filter fun g : Fin (m + d) ↦ m ≤ g.val) ⊆
            (A0.bundle i ∩ roundBlock n r tLast).map eCong.toEmbedding := by
          intro g hg
          rcases Finset.mem_filter.mp hg with ⟨hgA, hgm⟩
          simp only [Apad, congrAlloc] at hgA
          rcases Finset.mem_map.mp hgA with ⟨y, hy, rfl⟩
          refine Finset.mem_map.mpr ⟨y, Finset.mem_inter.mpr ⟨hy, ?_⟩, rfl⟩
          rw [mem_roundBlock_iff]
          have hyVal : ((finCongr hMul).toEmbedding y).val = y.val := rfl
          have hyLt : y.val < r * n := y.isLt
          have hLastEnd : (tLast.val + 1) * n = r * n := by
            change (r - 1 + 1) * n = r * n
            rw [Nat.sub_add_cancel hrPos]
          have hLastStart : tLast.val * n + n = m + d := by
            calc tLast.val * n + n = (tLast.val + 1) * n := (Nat.add_one_mul _ _).symm
              _ = r * n := hLastEnd
              _ = m + d := hMul
          exact ⟨by omega, by rw [hLastEnd]; exact hyLt⟩
        calc ((Apad.bundle i).filter fun g : Fin (m + d) ↦ m ≤ g.val).card
            ≤ ((A0.bundle i ∩ roundBlock n r tLast).map eCong.toEmbedding).card :=
              Finset.card_le_card hSub
          _ = (A0.bundle i ∩ roundBlock n r tLast).card := Finset.card_map _
          _ = 1 := hRR tLast i
      have hEF1Pad : (padValuation (comapValuation π W) d).toMonotoneValuation.IsEF1 Apad := by
        let Wp : AdditiveValuation n (r * n) R :=
          { weight i g := (padValuation (comapValuation π W) d).weight i (eCong g)
            weight_nonneg i g := (padValuation (comapValuation π W) d).weight_nonneg i (eCong g) }
        let wp : Fin (r * n) → R := Wp.weight ⟨0, hn⟩
        have hIdW := isIdentical_iff.mp hId
        have hIdWp : ∀ i : Fin n, Wp.weight i = wp := by
          intro i
          funext g
          dsimp only [Wp, wp]
          rw [padValuation_weight, padValuation_weight]
          split_ifs with h
          · exact congrFun (hIdW i ⟨0, hn⟩) (π ⟨(eCong g).val, h⟩)
          · rfl
        have hAntiWp : Antitone wp := by
          intro x y hxy
          dsimp only [wp, Wp]
          rw [padValuation_weight, padValuation_weight]
          have hval : (eCong x).val ≤ (eCong y).val := hxy
          by_cases hx : (eCong x).val < m <;> by_cases hy : (eCong y).val < m
          · rw [dite_eq_left hy, dite_eq_left hx]
            exact hSortSpec.1 (Fin.le_iff_val_le_val.mpr hval)
          · rw [dite_eq_right hy, dite_eq_left hx]
            exact W.weight_nonneg ⟨0, hn⟩ (π ⟨(eCong x).val, hx⟩)
          · exfalso; omega
          · rw [dite_eq_right hy, dite_eq_right hx]
        have hEF1_0 : Wp.toMonotoneValuation.IsEF1 A0 :=
          isEF1_of_isRoundRobinAllocation wp hIdWp hAntiWp hRR
        have hValEq : ∀ i S,
            (padValuation (comapValuation π W) d).bundleVal i (S.map (finCongr hMul).toEmbedding) =
              Wp.bundleVal i S := fun i S ↦
          Finset.sum_map S (finCongr hMul).toEmbedding _
        intro i j
        simp only [AdditiveValuation.toMonotoneValuation_val, Apad, congrAlloc, hValEq]
        rcases hEF1_0 i j with hle | ⟨g, hg, hle⟩
        · exact Or.inl hle
        · right
          refine ⟨eCong g, Finset.mem_map.mpr ⟨g, hg, rfl⟩, ?_⟩
          have hSdiff : (A0.bundle j).map (finCongr hMul).toEmbedding \ {eCong g} =
              (A0.bundle j \ {g}).map (finCongr hMul).toEmbedding := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_map, Finset.mem_singleton,
              Equiv.coe_toEmbedding, eCong]
            constructor
            · rintro ⟨⟨y, hy, rfl⟩, hne⟩
              exact ⟨y, ⟨hy, fun hEq ↦ hne (congrArg (finCongr hMul) hEq)⟩, rfl⟩
            · rintro ⟨y, ⟨hy, hne⟩, rfl⟩
              exact ⟨⟨y, hy, rfl⟩, fun hEq ↦ hne ((finCongr hMul).injective hEq)⟩
          rw [hSdiff, hValEq]
          exact hle
      have hViolCong : violations Gpad Apad = violations Gp A0 := by
        let f : Sym2 (Fin (r * n)) → Sym2 (Fin (m + d)) := Sym2.map eCong
        have hf_inj : Function.Injective f := Sym2.map.injective eCong.injective
        have hImg : violatedEdges Gpad Apad = f '' violatedEdges Gp A0 := by
          ext e
          induction e using Sym2.ind with
          | _ u v =>
            rw [mem_violatedEdges]
            simp only [SimpleGraph.mem_edgeSet, Set.mem_image, f]
            constructor
            · rintro ⟨hadj, i, hall⟩
              refine ⟨s(eCong.symm u, eCong.symm v), ?_, ?_⟩
              · rw [mem_violatedEdges]
                refine ⟨by simpa [Gp] using hadj, i, fun z hz ↦ ?_⟩
                rcases Sym2.mem_iff.mp hz with rfl | rfl
                · have hu := hall u (Sym2.mem_mk_left u v)
                  simp only [Apad, congrAlloc] at hu
                  rcases Finset.mem_map.mp hu with ⟨x, hx, hxEq⟩
                  have hxeq : x = eCong.symm u := eCong.eq_symm_apply.mpr hxEq
                  exact hxeq ▸ hx
                · have hv := hall v (Sym2.mem_mk_right u v)
                  simp only [Apad, congrAlloc] at hv
                  rcases Finset.mem_map.mp hv with ⟨x, hx, hxEq⟩
                  have hxeq : x = eCong.symm v := eCong.eq_symm_apply.mpr hxEq
                  exact hxeq ▸ hx
              · change s(eCong (eCong.symm u), eCong (eCong.symm v)) = s(u, v)
                simp
            · rintro ⟨e', he', hEq⟩
              rw [mem_violatedEdges] at he'
              induction e' using Sym2.ind with
              | _ x y =>
                change s(eCong x, eCong y) = s(u, v) at hEq
                have hx : x ∈ A0.bundle he'.2.choose :=
                  he'.2.choose_spec x (Sym2.mem_mk_left x y)
                have hy : y ∈ A0.bundle he'.2.choose :=
                  he'.2.choose_spec y (Sym2.mem_mk_right x y)
                rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · refine ⟨he'.1, he'.2.choose, fun z hz ↦ ?_⟩
                  simp only [Apad, congrAlloc]
                  rcases Sym2.mem_iff.mp hz with rfl | rfl
                  · exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
                  · exact Finset.mem_map.mpr ⟨y, hy, rfl⟩
                · refine ⟨Gpad.adj_symm he'.1, he'.2.choose, fun z hz ↦ ?_⟩
                  simp only [Apad, congrAlloc]
                  rcases Sym2.mem_iff.mp hz with rfl | rfl
                  · exact Finset.mem_map.mpr ⟨y, hy, rfl⟩
                  · exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
        rw [violations_eq_ncard, violations_eq_ncard, hImg, Set.ncard_image_of_injective _ hf_inj]
      have hEdgeCong : edgeCount Gp = edgeCount G := by
        let f : Sym2 (Fin (r * n)) → Sym2 (Fin (m + d)) := Sym2.map eCong
        have hf_inj : Function.Injective f := Sym2.map.injective eCong.injective
        have hImg : Gpad.edgeSet = f '' Gp.edgeSet := by
          ext e
          induction e using Sym2.ind with
          | _ u v =>
            simp only [SimpleGraph.mem_edgeSet, Gp, Set.mem_image, f]
            constructor
            · intro hadj
              refine ⟨s(eCong.symm u, eCong.symm v), by simpa using hadj, ?_⟩
              change s(eCong (eCong.symm u), eCong (eCong.symm v)) = s(u, v)
              simp
            · rintro ⟨e', he', hEq⟩
              induction e' using Sym2.ind with
              | _ x y =>
                change s(eCong x, eCong y) = s(u, v) at hEq
                rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact he'
                · exact Gpad.adj_symm he'
        rw [edgeCount_eq_ncard, ← Set.ncard_image_of_injective _ hf_inj, ← hImg,
          ← edgeCount_eq_ncard, edgeCount_padGraph, edgeCount_comapGraph]
      have hRetEq : (do
          let π ← sortGoodsDescTimed (W.weight ⟨0, hn⟩)
          let Gp' : SimpleGraph (Fin (r * n)) :=
            (padGraph (comapGraph π G) d).comap (finCongr hMul)
          let res ← cyclicShiftRRStepsTimed hn Gp' r le_rfl
          TimeM.tick m
          pure (mapGoods π (stripDummies (congrAlloc hMul res.1)))).ret =
          mapGoods π (stripDummies Apad) := rfl
      have hTimeEq : (do
          let π ← sortGoodsDescTimed (W.weight ⟨0, hn⟩)
          let Gp' : SimpleGraph (Fin (r * n)) :=
            (padGraph (comapGraph π G) d).comap (finCongr hMul)
          let res ← cyclicShiftRRStepsTimed hn Gp' r le_rfl
          TimeM.tick m
          pure (mapGoods π (stripDummies (congrAlloc hMul res.1)))).time =
          πRes.time + stepRes.time + m := by
        simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
        exact (Nat.add_assoc _ _ _).symm
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact isComplete_mapGoods π (isComplete_stripDummies hCompPad)
      · exact isBalanced_mapGoods π (isBalanced_stripDummies r hCardPad hDummyPad)
      · exact isEF1_mapGoods π W (isEF1_stripDummies (comapValuation π W) hEF1Pad)
      · rw [hRetEq, violations_mapGoods, violations_stripDummies, hViolCong]
        have hVLe : n * violations Gp A0 ≤ edgeCount G := by
          calc n * violations Gp A0
              ≤ (edgesIn Gp (prefixBlock n r r)).ncard := hStepSpec.2.1
            _ ≤ edgeCount Gp := edgesIn_ncard_le_edgeCount Gp _
            _ = edgeCount G := hEdgeCong
        have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        rw [le_div_iff₀ hnPos, mul_comm]
        exact_mod_cast hVLe
      · rw [hTimeEq]
        have hDegSum : ∑ t : Fin r, (if t.val < r then
            ∑ j : Fin n, deg Gp (roundGoodEmb n r t j) else 0) = 2 * edgeCount G := by
          have h1 : ∀ t : Fin r, (if t.val < r then
              ∑ j : Fin n, deg Gp (roundGoodEmb n r t j) else 0) =
              ∑ g ∈ roundBlock n r t, deg Gp g := fun t ↦ by
            rw [ite_eq_left t.isLt, roundBlock, Finset.sum_map]
          simp_rw [h1]
          rw [← Finset.sum_biUnion (fun t₁ _ t₂ _ ht ↦ pairwise_disjoint_roundBlock n r ht),
            biUnion_roundBlock, sum_deg_eq_two_mul_edgeCount, hEdgeCong]
        have hStepTime : stepRes.time = 2 * (m + d) + 2 * edgeCount G := by
          rw [hStepSpec.2.2, hDegSum, Nat.mul_assoc, hMul]
        have hSortTime : πRes.time ≤ m * Nat.clog 2 m := hSortSpec.2
        omega

/-! ### Section 4.3: Two Agents (`thm:two-agents`, `main.tex:245-252`) -/

/-- Cut-and-choose algorithm for two agents with general additive valuations (`thm:two-agents`,
`main.tex:245-252`): runs `CyclicShiftRR` under identical valuation `v_0`, then lets agent `1`
choose their preferred bundle. -/
noncomputable def twoAgentsCutAndChooseTimed {m : ℕ} {R : Type}
    [AddCommMonoid R] [LinearOrder R]
    (W : AdditiveValuation 2 m R) (G : SimpleGraph (Fin m)) :
    TimeM ℕ (BundleAllocation 2 m) := do
  let W0 : AdditiveValuation 2 m R := identicalValuation 2 (W.weight 0) (W.weight_nonneg 0)
  let A ← cyclicShiftRRTimed (by decide : 0 < 2) W0 G
  TimeM.tick m
  if W.bundleVal 1 (A.bundle 1) < W.bundleVal 1 (A.bundle 0) then
    TimeM.tick m
    pure (A.relabel (Equiv.swap 0 1))
  else
    pure A

/-- Pure allocation returned by `twoAgentsCutAndChooseTimed`. -/
noncomputable def twoAgentsCutAndChoose {m : ℕ} {R : Type}
    [AddCommMonoid R] [LinearOrder R]
    (W : AdditiveValuation 2 m R) (G : SimpleGraph (Fin m)) :
    BundleAllocation 2 m :=
  (twoAgentsCutAndChooseTimed W G).ret

/-- `twoAgentsCutAndChoose` is the return value of `twoAgentsCutAndChooseTimed`. -/
theorem twoAgentsCutAndChoose_eq_ret {m : ℕ} {R : Type}
    [AddCommMonoid R] [LinearOrder R]
    (W : AdditiveValuation 2 m R) (G : SimpleGraph (Fin m)) :
    twoAgentsCutAndChoose W G = (twoAgentsCutAndChooseTimed W G).ret := by rfl

/-- **Theorem (`thm:two-agents`, `main.tex:245-252`)**: for two agents and general additive
valuations, `twoAgentsCutAndChooseTimed` computes a complete, balanced EF1 allocation with at most
`|E| / 2` conflict violations in `≤ m * ⌈log₂ m⌉ + 8 * m + 2 * |E|` elementary operations
(`O(m log m + |E|)`). -/
theorem twoAgentsCutAndChoose_spec {m : ℕ} {R : Type}
    [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    (W : AdditiveValuation 2 m R) (G : SimpleGraph (Fin m)) :
    let res := twoAgentsCutAndChooseTimed W G
    res.ret.IsComplete ∧
      IsBalanced res.ret ∧
      W.toMonotoneValuation.IsEF1 res.ret ∧
      (violations G res.ret : ℝ) ≤ (edgeCount G : ℝ) / 2 ∧
      res.time ≤ m * Nat.clog 2 m + 8 * m + 2 * edgeCount G := by
  let W0 : AdditiveValuation 2 m R := identicalValuation 2 (W.weight 0) (W.weight_nonneg 0)
  have hSpec := cyclicShiftRR_spec (by decide : 0 < 2) W0
    (isIdentical_identicalValuation 2 _ _) G
  set ARes := cyclicShiftRRTimed (by decide : 0 < 2) W0 G
  set A := ARes.ret
  have hVal0 : ∀ S : Finset (Fin m), W0.bundleVal 0 S = W.bundleVal 0 S := fun S ↦ by
    simp [W0, AdditiveValuation.bundleVal]
  have hVal0' : ∀ S : Finset (Fin m), W0.bundleVal 1 S = W.bundleVal 0 S := fun S ↦ by
    simp [W0, AdditiveValuation.bundleVal]
  have hTime0 : ARes.time ≤ m * Nat.clog 2 m + 6 * m + 2 * edgeCount G := hSpec.2.2.2.2
  dsimp only [twoAgentsCutAndChooseTimed]
  simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
  split_ifs with hlt
  · simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
      add_zero]
    refine ⟨(BundleAllocation.isComplete_relabel _).mpr hSpec.1,
      (isBalanced_relabel _).mpr hSpec.2.1, ?_, ?_, ?_⟩
    · intro i j
      simp only [AdditiveValuation.toMonotoneValuation_val, BundleAllocation.relabel_bundle]
      fin_cases i <;> fin_cases j
      · exact Or.inl le_rfl
      · simpa [Equiv.swap_apply_left, Equiv.swap_apply_right, hVal0'] using hSpec.2.2.1 1 0
      · exact Or.inl (by simpa [Equiv.swap_apply_left, Equiv.swap_apply_right] using le_of_lt hlt)
      · exact Or.inl le_rfl
    · rw [violations_relabel]
      exact hSpec.2.2.2.1
    · change ARes.time + (m + m) ≤ _
      omega
  · simp only [TimeM.ret_pure, TimeM.time_pure, add_zero]
    refine ⟨hSpec.1, hSpec.2.1, ?_, hSpec.2.2.2.1, ?_⟩
    · intro i j
      simp only [AdditiveValuation.toMonotoneValuation_val]
      fin_cases i <;> fin_cases j
      · exact Or.inl le_rfl
      · simpa [hVal0] using hSpec.2.2.1 0 1
      · exact Or.inl (not_lt.mp hlt)
      · exact Or.inl le_rfl
    · change ARes.time + m ≤ _
      omega

end Papers.arxiv_2602_20929
