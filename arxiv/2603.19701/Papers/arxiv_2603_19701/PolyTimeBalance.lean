module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daisuke Shibatani, Yutaro Yamaguchi,
   "Envy-Free School Redistricting Between Two Groups", arXiv:2603.19701,
   https://arxiv.org/abs/2603.19701. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19701.PolyTimeCore
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListBinaryLookup
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Papers.arxiv_2603_19701.NetworkCirculation

/-!
# Polynomial-Time Balanced-Slot Matching (Lemma 3)

Formalizes the multi-tape Turing machine polynomial-time balancing subroutine for Lemma 3
(`lem:d`, `main.tex:233-368`): given an instance `I` and a perfectly-swapped allocation `B'`,
`computeBalancedList` computes a balanced amount-preserving allocation via 0/1 Hungarian matching
against balanced seat slots (`balanceSlots`).
-/

public section

namespace Papers.arxiv_2603_19701

open Turing.MultiTapeTM
open Cslib.Algorithms.WordRAM

/-! ### Step C: Lemma 3 (`lem:d`) in polynomial time via balanced-slot matching -/

/-- The `I.n` balanced seat slots `(school, tag)` where each school `k` contributes `c_k / 2`
group-0 slots (`tag = 0`), `c_k / 2` group-1 slots (`tag = 1`), and `c_k % 2` wildcard slots
(`tag = 2`). -/
def balanceSlots (I : ConcreteInstance) : List (ℕ × ℕ) :=
  (List.range I.m).flatMap fun k ↦
    let c := (ConcreteInstance.rawData I).2.2.count k
    ((List.range (c / 2)).map fun _ ↦ (k, 0)) ++
    ((List.range (c / 2)).map fun _ ↦ (k, 1)) ++
    ((List.range (c % 2)).map fun _ ↦ (k, 2))

private theorem count_initial_eq_capacity (I : ConcreteInstance) (k : Fin I.m) :
    (ConcreteInstance.rawData I).2.2.count k.1 = I.toInstance.capacity k := by
  have hinit_eq : (ConcreteInstance.rawData I).2.2 =
      (List.finRange I.n).map fun j ↦ (I.initial j).val := by
    apply List.ext_getElem
    · rw [I.rawData_initial_length, List.length_map, List.length_finRange]
    · intro i hi1 _
      have hi : i < I.n := I.rawData_initial_length ▸ hi1
      simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
      rw [← List.getD_eq_getElem _ 0 hi1, I.rawData_initial_getD ⟨i, hi⟩]
  rw [hinit_eq, List.count_eq_countP, List.countP_map]
  have hpred : (fun j : Fin I.n ↦ (((· == k.1) ∘ fun j ↦ (I.initial j).val) j)) =
      fun j : Fin I.n ↦ decide (I.initial j = k) := by
    funext j
    simp only [Function.comp_apply]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, Fin.ext_iff]
  change ((List.finRange I.n).countP fun j ↦ (((· == k.1) ∘ fun j ↦ (I.initial j).val) j)) = _
  rw [hpred, List.countP_eq_length_filter]
  have hnd : ((List.finRange I.n).filter fun j ↦ decide (I.initial j = k)).Nodup :=
    (List.nodup_finRange I.n).filter _
  rw [← List.toFinset_card_of_nodup hnd, ← Allocation.card_initial_schoolStudents]
  congr 1
  ext j
  simp [Allocation.mem_schoolStudents, SchoolRedistrictingInstance.initialAllocation_apply,
    ConcreteInstance.toInstance_initial]

private theorem map_finRange_val (m : ℕ) : (List.finRange m).map Fin.val = List.range m := by
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp

theorem balanceSlots_length (I : ConcreteInstance) : (balanceSlots I).length = I.n := by
  unfold balanceSlots
  rw [List.length_flatMap]
  have hsum : ((List.range I.m).map fun k ↦
      (((List.range (((ConcreteInstance.rawData I).2.2.count k) / 2)).map fun _ ↦ (k, 0)) ++
       ((List.range (((ConcreteInstance.rawData I).2.2.count k) / 2)).map fun _ ↦ (k, 1)) ++
       ((List.range (((ConcreteInstance.rawData I).2.2.count k) % 2)).map
         fun _ ↦ (k, 2))).length).sum =
      ∑ k : Fin I.m, I.toInstance.capacity k := by
    have hmap : ∀ k : ℕ,
        (((List.range (((ConcreteInstance.rawData I).2.2.count k) / 2)).map fun _ ↦ (k, 0)) ++
         ((List.range (((ConcreteInstance.rawData I).2.2.count k) / 2)).map fun _ ↦ (k, 1)) ++
         ((List.range (((ConcreteInstance.rawData I).2.2.count k) % 2)).map
           fun _ ↦ (k, 2))).length =
        (ConcreteInstance.rawData I).2.2.count k := fun k ↦ by
      simp only [List.length_append, List.length_map, List.length_range]
      omega
    simp_rw [hmap]
    rw [← map_finRange_val I.m, List.map_map]
    have hcomp : ((fun k ↦ (ConcreteInstance.rawData I).2.2.count k) ∘ Fin.val) =
        fun k : Fin I.m ↦ I.toInstance.capacity k := funext (count_initial_eq_capacity I)
    rw [hcomp, ← Fin.sum_univ_def]
  rw [hsum]
  simpa using I.toInstance.sum_capacity

private theorem count_balanceSlots (I : ConcreteInstance) (k : Fin I.m) :
    (balanceSlots I).count (k.1, 0) = I.toInstance.capacity k / 2 ∧
    (balanceSlots I).count (k.1, 1) = I.toInstance.capacity k / 2 ∧
    (balanceSlots I).count (k.1, 2) = I.toInstance.capacity k % 2 := by
  have haux : ∀ t : ℕ, t < 3 →
      (balanceSlots I).count (k.1, t) =
        if t = 2 then I.toInstance.capacity k % 2 else I.toInstance.capacity k / 2 := by
    intro t ht
    unfold balanceSlots
    have hcount_flat : ∀ (l : List ℕ) (f : ℕ → List (ℕ × ℕ)) (x : ℕ × ℕ),
        (l.flatMap f).count x = (l.map fun y ↦ (f y).count x).sum := by
      intro l f x
      induction l with
      | nil => simp
      | cons a l ih => simp [List.count_append, ih]
    rw [hcount_flat]
    have hterm : ∀ k' : ℕ,
        (((List.range (((ConcreteInstance.rawData I).2.2.count k') / 2)).map fun _ ↦ (k', 0)) ++
         ((List.range (((ConcreteInstance.rawData I).2.2.count k') / 2)).map fun _ ↦ (k', 1)) ++
         ((List.range (((ConcreteInstance.rawData I).2.2.count k') % 2)).map fun _ ↦ (k', 2))).count
          (k.1, t) =
        if k' = k.1 then
          (if t = 2 then (ConcreteInstance.rawData I).2.2.count k' % 2
           else (ConcreteInstance.rawData I).2.2.count k' / 2)
        else 0 := by
      intro k'
      have hc : ∀ (len tag : ℕ),
          ((List.range len).map fun _ ↦ (k', tag)).count (k.1, t) =
            if k' = k.1 ∧ tag = t then len else 0 := by
        intro len tag
        rw [List.count_eq_countP, List.countP_map]
        by_cases h : k' = k.1 ∧ tag = t
        · simp [Function.comp_def, h]
        · have hf : ((k', tag) == (k.1, t)) = false := by
            simp only [beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq]; exact h
          simp [Function.comp_def, h, hf]
      rw [List.count_append, List.count_append, hc _ 0, hc _ 1, hc _ 2]
      by_cases hkk : k' = k.1
      · subst hkk
        rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl <;> simp
      · simp [hkk]
    simp_rw [hterm]
    rw [← map_finRange_val I.m, List.map_map]
    have hsum_fin : ((List.finRange I.m).map
        ((fun k' ↦ if k' = k.1 then
          if t = 2 then (ConcreteInstance.rawData I).2.2.count k' % 2
          else (ConcreteInstance.rawData I).2.2.count k' / 2 else 0) ∘ Fin.val)).sum =
        ∑ k' : Fin I.m, if k' = k then
          (if t = 2 then I.toInstance.capacity k' % 2
           else I.toInstance.capacity k' / 2) else 0 := by
      rw [← Fin.sum_univ_def]
      congr 1; funext k'
      simp [Fin.ext_iff, count_initial_eq_capacity I k']
    rw [hsum_fin, Finset.sum_ite_eq' Finset.univ k]
    simp
  exact ⟨by simpa using haux 0 (by omega), by simpa using haux 1 (by omega),
    by simpa using haux 2 (by omega)⟩

/-- Hungarian instance of size `I.n × I.n` with 0/1 costs matching each student `j` to a balanced
slot `(school, tag)` with `school ∈ {B(j), B'(j)}` and compatible group tag (`tag ∈ {g(j), 2}`). -/
def balanceHungarian (I : ConcreteInstance) (B' : List ℕ) : Hungarian.Instance where
  n := I.n
  cost p :=
    let j := p.1.1
    let slot := (balanceSlots I).getD p.2.1 (0, 0)
    let b0 := (ConcreteInstance.rawData I).2.2.getD j 0
    let b1 := B'.getD j 0
    let gj := if (ConcreteInstance.rawData I).1.2.getD j false then 1 else 0
    if (slot.1 == b0 || slot.1 == b1) && (slot.2 == 2 || slot.2 == gj) then 0 else 1

/-- Polynomial-time balancing algorithm for Lemma 3 (`lem:d`, `main.tex:233-368`). -/
def computeBalancedList (p : ConcreteInstance × List ℕ) : List ℕ :=
  let slots := balanceSlots p.1
  (balanceHungarian p.1 p.2).assignment.map fun r ↦ (slots.getD r (0, 0)).1

private theorem exists_perm_of_card_fibers {n : ℕ} {β : Type*} [DecidableEq β]
    (f g : Fin n → β)
    (hcard : ∀ b : β, (Finset.univ.filter fun j ↦ f j = b).card =
      (Finset.univ.filter fun j ↦ g j = b).card) :
    ∃ σ : Equiv.Perm (Fin n), ∀ j : Fin n, f j = g (σ j) := by
  have heq : ∀ b : β, Nonempty ({j : Fin n // f j = b} ≃ {j : Fin n // g j = b}) := fun b ↦ by
    rw [← Fintype.card_eq]; simpa [Fintype.card_subtype] using hcard b
  let e : ∀ b : β, {j : Fin n // f j = b} ≃ {j : Fin n // g j = b} :=
    fun b ↦ Classical.choice (heq b)
  let σfun : Fin n → Fin n := fun j ↦ (e (f j) ⟨j, rfl⟩).1
  have hσ_eq : ∀ j : Fin n, g (σfun j) = f j := fun j ↦ (e (f j) ⟨j, rfl⟩).2
  have hσ_inj : Function.Injective σfun := by
    intro j₁ j₂ h
    have hfk : f j₁ = f j₂ := by rw [← hσ_eq j₁, h, hσ_eq j₂]
    have hsub : e (f j₁) ⟨j₁, rfl⟩ = e (f j₁) ⟨j₂, hfk.symm⟩ := by
      have hcast : ∀ (b : β) (hb : f j₂ = b), (e (f j₁) ⟨j₁, rfl⟩).1 = (e b ⟨j₂, hb⟩).1 →
          f j₁ = b → e (f j₁) ⟨j₁, rfl⟩ = e (f j₁) ⟨j₂, hfk.symm⟩ := by
        rintro b hb hval rfl; exact Subtype.ext hval
      exact hcast (f j₂) rfl h hfk
    exact congrArg Subtype.val ((e (f j₁)).injective hsub)
  exact ⟨Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp hσ_inj),
    fun j ↦ (hσ_eq j).symm⟩

theorem computeBalancedList_spec {I : ConcreteInstance} {B' : List ℕ}
    (hB' : I.IsValidAllocList B')
    (hswap : I.toInstance.initialAllocation.IsPerfectlySwapped (I.toAllocation B' hB')) :
    ∃ hA : I.IsValidAllocList (computeBalancedList (I, B')),
      (I.toAllocation (computeBalancedList (I, B')) hA).IsAmountPreserving ∧
      (I.toAllocation (computeBalancedList (I, B')) hA).IsBalanced := by
  let slots := balanceSlots I
  have hslots_len : slots.length = I.n := balanceSlots_length I
  obtain ⟨A_ex, hA_ex_AP, hA_ex_bal, hA_ex_choice⟩ :=
    exists_balanced_amountPreserving_of_perfectlySwapped hswap
  have htag_exists : ∀ k : Fin I.m, ∃ tag : Fin I.n → ℕ,
      (∀ j : Fin I.n, A_ex j = k → tag j = 2 ∨ tag j = (I.group j).val) ∧
      (Finset.univ.filter fun j : Fin I.n ↦ A_ex j = k ∧ tag j = 0).card =
        I.toInstance.capacity k / 2 ∧
      (Finset.univ.filter fun j : Fin I.n ↦ A_ex j = k ∧ tag j = 1).card =
        I.toInstance.capacity k / 2 ∧
      (Finset.univ.filter fun j : Fin I.n ↦ A_ex j = k ∧ tag j = 2).card =
        I.toInstance.capacity k % 2 := by
    intro k
    have htot : (A_ex.groupSchoolStudents 0 k).card + (A_ex.groupSchoolStudents 1 k).card =
        I.toInstance.capacity k := by
      rw [← A_ex.card_schoolStudents_two, (Allocation.isAmountPreserving_iff).mp hA_ex_AP k]
    have hbal := (Allocation.isBalanced_iff).mp hA_ex_bal k
    rw [Allocation.discrepancy_eq_sub] at hbal
    set c := I.toInstance.capacity k
    have hcases :
        ((A_ex.groupSchoolStudents 0 k).card = c / 2 ∧
          (A_ex.groupSchoolStudents 1 k).card = c / 2 ∧ c % 2 = 0) ∨
        ((A_ex.groupSchoolStudents 0 k).card = c / 2 + 1 ∧
          (A_ex.groupSchoolStudents 1 k).card = c / 2 ∧ c % 2 = 1) ∨
        ((A_ex.groupSchoolStudents 0 k).card = c / 2 ∧
          (A_ex.groupSchoolStudents 1 k).card = c / 2 + 1 ∧ c % 2 = 1) := by omega
    rcases hcases with ⟨hc0, hc1, hmod⟩ | ⟨hc0, hc1, hmod⟩ | ⟨hc0, hc1, hmod⟩
    · refine ⟨fun j ↦ (I.group j).val, fun _ _ ↦ Or.inr rfl, ?_, ?_, ?_⟩
      · convert hc0 using 2; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Allocation.mem_groupSchoolStudents,
          ConcreteInstance.toInstance_group, Fin.ext_iff, Fin.val_zero]
      · convert hc1 using 2; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Allocation.mem_groupSchoolStudents,
          ConcreteInstance.toInstance_group, Fin.ext_iff, Fin.val_one]
      · rw [show I.toInstance.capacity k % 2 = 0 from hmod, Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        intro j hj
        have h2 : (I.group j).val = 2 := (Finset.mem_filter.mp hj).2.2
        have hlt := (I.group j).2
        omega
    · obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (show 0 < (A_ex.groupSchoolStudents 0 k).card by omega)
      rcases Allocation.mem_groupSchoolStudents.mp hj₀ with ⟨hj₀A, hj₀g⟩
      rw [ConcreteInstance.toInstance_group] at hj₀g
      refine ⟨fun j ↦ if j = j₀ then 2 else (I.group j).val,
        fun j _ ↦ by dsimp only; split_ifs <;> simp, ?_, ?_, ?_⟩
      · have hset : (Finset.univ.filter fun j : Fin I.n ↦ A_ex j = k ∧
            (if j = j₀ then 2 else (I.group j).val) = 0) =
            (A_ex.groupSchoolStudents 0 k).erase j₀ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
            Allocation.mem_groupSchoolStudents, ConcreteInstance.toInstance_group]
          by_cases h : j = j₀
          · subst h; simp
          · simp only [h, ↓reduceIte, ne_eq, not_false_eq_true, true_and, Fin.ext_iff, Fin.val_zero]
        rw [hset, Finset.card_erase_of_mem hj₀, hc0]; omega
      · have hset : (Finset.univ.filter fun j : Fin I.n ↦ A_ex j = k ∧
            (if j = j₀ then 2 else (I.group j).val) = 1) =
            A_ex.groupSchoolStudents 1 k := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Allocation.mem_groupSchoolStudents, ConcreteInstance.toInstance_group]
          by_cases h : j = j₀
          · subst h; simp [hj₀g]
          · simp only [h, ↓reduceIte, Fin.ext_iff, Fin.val_one]
        rw [hset, hc1]
      · have hset : (Finset.univ.filter fun j : Fin I.n ↦ A_ex j = k ∧
            (if j = j₀ then 2 else (I.group j).val) = 2) = {j₀} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          by_cases h : j = j₀
          · subst h; simp [hj₀A]
          · have hlt := (I.group j).2; simp [h]; omega
        rw [hset, Finset.card_singleton, hmod]
    · obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (show 0 < (A_ex.groupSchoolStudents 1 k).card by omega)
      rcases Allocation.mem_groupSchoolStudents.mp hj₀ with ⟨hj₀A, hj₀g⟩
      rw [ConcreteInstance.toInstance_group] at hj₀g
      refine ⟨fun j ↦ if j = j₀ then 2 else (I.group j).val,
        fun j _ ↦ by dsimp only; split_ifs <;> simp, ?_, ?_, ?_⟩
      · have hset : (Finset.univ.filter fun j : Fin I.n ↦ A_ex j = k ∧
            (if j = j₀ then 2 else (I.group j).val) = 0) =
            A_ex.groupSchoolStudents 0 k := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Allocation.mem_groupSchoolStudents, ConcreteInstance.toInstance_group]
          by_cases h : j = j₀
          · subst h; simp [hj₀g]
          · simp only [h, ↓reduceIte, Fin.ext_iff, Fin.val_zero]
        rw [hset, hc0]
      · have hset : (Finset.univ.filter fun j : Fin I.n ↦ A_ex j = k ∧
            (if j = j₀ then 2 else (I.group j).val) = 1) =
            (A_ex.groupSchoolStudents 1 k).erase j₀ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
            Allocation.mem_groupSchoolStudents, ConcreteInstance.toInstance_group]
          by_cases h : j = j₀
          · subst h; simp
          · simp only [h, ↓reduceIte, ne_eq, not_false_eq_true, true_and, Fin.ext_iff, Fin.val_one]
        rw [hset, Finset.card_erase_of_mem hj₀, hc1]; omega
      · have hset : (Finset.univ.filter fun j : Fin I.n ↦ A_ex j = k ∧
            (if j = j₀ then 2 else (I.group j).val) = 2) = {j₀} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          by_cases h : j = j₀
          · subst h; simp [hj₀A]
          · have hlt := (I.group j).2; simp [h]; omega
        rw [hset, Finset.card_singleton, hmod]
  choose tagOf htag_ok htag0 htag1 htag2 using htag_exists
  let stuSlot : Fin I.n → Fin I.m × Fin 3 := fun j ↦
    (A_ex j, ⟨tagOf (A_ex j) j, by
      rcases htag_ok (A_ex j) j rfl with h | h
      · omega
      · have := (I.group j).2; omega⟩)
  have hslots_bounds : ∀ r : Fin I.n,
      (slots.getD r.1 (0, 0)).1 < I.m ∧ (slots.getD r.1 (0, 0)).2 < 3 := by
    intro r
    have hr : r.1 < slots.length := by rw [hslots_len]; exact r.2
    rw [List.getD_eq_getElem _ _ hr]
    have hmem : slots[r.1]'hr ∈ balanceSlots I := List.getElem_mem hr
    simp only [balanceSlots, List.mem_flatMap, List.mem_range, List.mem_append,
      List.mem_map] at hmem
    rcases hmem with ⟨k, hk, (⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩⟩ <;> rw [← h] <;> omega
  let idxSlot : Fin I.n → Fin I.m × Fin 3 := fun r ↦
    (⟨(slots.getD r.1 (0, 0)).1, (hslots_bounds r).1⟩,
     ⟨(slots.getD r.1 (0, 0)).2, (hslots_bounds r).2⟩)
  have hidx_cnt : ∀ (k : Fin I.m) (t : Fin 3),
      (Finset.univ.filter fun r : Fin I.n ↦ idxSlot r = (k, t)).card = slots.count (k.1, t.1) := by
    intro k t
    have hcount : slots.count (k.1, t.1) =
        ((List.finRange I.n).filter fun r : Fin I.n ↦
          decide (slots.getD r.1 (0, 0) = (k.1, t.1))).length := by
      rw [← List.countP_eq_length_filter, List.count_eq_countP]
      have hmap : slots = (List.finRange I.n).map fun r ↦ slots.getD r.1 (0, 0) := by
        apply List.ext_getElem
        · rw [hslots_len, List.length_map, List.length_finRange]
        · intro i hi1 _; simp only [List.getElem_map, List.getElem_finRange]
          exact (List.getD_eq_getElem _ _ hi1).symm
      conv_lhs => rw [hmap]
      rw [List.countP_map]
      rfl
    rw [hcount]
    have hnd := (List.nodup_finRange I.n).filter (fun r : Fin I.n ↦
      decide (slots.getD r.1 (0, 0) = (k.1, t.1)))
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext r; simp [idxSlot, Prod.ext_iff, Fin.ext_iff]
  have hslot_cards : ∀ p : Fin I.m × Fin 3,
      (Finset.univ.filter fun j : Fin I.n ↦ stuSlot j = p).card =
      (Finset.univ.filter fun r : Fin I.n ↦ idxSlot r = p).card := by
    rintro ⟨k, t⟩
    rw [hidx_cnt k t]
    have hcnt := count_balanceSlots I k
    have hlt_filter : (Finset.univ.filter fun j : Fin I.n ↦ stuSlot j = (k, t)).card =
        (Finset.univ.filter fun j : Fin I.n ↦ A_ex j = k ∧ tagOf k j = t.1).card := by
      congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, stuSlot, Prod.mk.injEq, Fin.ext_iff]
      constructor
      · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [← Fin.ext h1]; exact h2
      · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [Fin.ext h1]; exact h2
    rw [hlt_filter]
    fin_cases t
    · exact (htag0 k).trans hcnt.1.symm
    · exact (htag1 k).trans hcnt.2.1.symm
    · exact (htag2 k).trans hcnt.2.2.symm
  obtain ⟨τ, hτ⟩ := exists_perm_of_card_fibers stuSlot idxSlot hslot_cards
  have hperm : ∃ σ : Equiv.Perm (Fin I.n),
      (∀ u : Fin I.n, σ u = (balanceHungarian I B').assignedCol u) ∧
      ∀ τ' : Equiv.Perm (Fin I.n),
        ∑ u : Fin I.n, (balanceHungarian I B').cost (u, σ u) ≤
          ∑ u : Fin I.n, (balanceHungarian I B').cost (u, τ' u) :=
    perm_of_assignedCol (balanceHungarian I B')
  rcases hperm with ⟨σ, hσ_eq, hσ_min⟩
  have hτ_zero : ∑ j : Fin I.n, (balanceHungarian I B').cost (j, τ j) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hmatch := hτ j
    have hsch_eq : (slots.getD (τ j).1 (0, 0)).1 = (A_ex j).val :=
      (congrArg (fun p ↦ p.1.val) hmatch).symm
    have htag_eq : (slots.getD (τ j).1 (0, 0)).2 = tagOf (A_ex j) j :=
      (congrArg (fun p ↦ p.2.val) hmatch).symm
    have hch : (A_ex j).val = (ConcreteInstance.rawData I).2.2.getD j.1 0 ∨
        (A_ex j).val = B'.getD j.1 0 := by
      rw [I.rawData_initial_getD j, ← ConcreteInstance.toAllocation_val I B' hB' j]
      rcases hA_ex_choice j with h | h
      · rw [ConcreteInstance.toInstance_initial] at h; exact Or.inl (congrArg Fin.val h)
      · exact Or.inr (congrArg Fin.val h)
    have hgj : (if (ConcreteInstance.rawData I).1.2.getD j.1 false then 1 else 0) =
        (I.group j).val := by
      rw [I.rawData_groups_getD j]; generalize I.group j = g; fin_cases g <;> decide
    have hok1 : ((slots.getD (τ j).1 (0, 0)).1 == (ConcreteInstance.rawData I).2.2.getD j.1 0 ||
        (slots.getD (τ j).1 (0, 0)).1 == B'.getD j.1 0) = true := by
      rw [hsch_eq]; rcases hch with h | h <;> simp [h]
    have hok2 : ((slots.getD (τ j).1 (0, 0)).2 == 2 ||
        (slots.getD (τ j).1 (0, 0)).2 ==
          if (ConcreteInstance.rawData I).1.2.getD j.1 false then 1 else 0) = true := by
      rw [htag_eq, hgj]
      rcases htag_ok (A_ex j) j rfl with h | h <;> simp [h]
    dsimp only [balanceHungarian]
    change (if ((slots.getD (τ j).1 (0, 0)).1 == (ConcreteInstance.rawData I).2.2.getD j.1 0 ||
        (slots.getD (τ j).1 (0, 0)).1 == B'.getD j.1 0) &&
        ((slots.getD (τ j).1 (0, 0)).2 == 2 ||
        (slots.getD (τ j).1 (0, 0)).2 ==
          if (ConcreteInstance.rawData I).1.2.getD j.1 false then 1 else 0) then 0 else 1) = 0
    rw [hok1, hok2]
    rfl
  have hσ_nonneg : ∀ j : Fin I.n, 0 ≤ (balanceHungarian I B').cost (j, σ j) := fun j ↦ by
    simp only [balanceHungarian]; split_ifs <;> omega
  have hσ_le := hσ_min τ
  rw [hτ_zero] at hσ_le
  have hσ_zero : ∀ j : Fin I.n, (balanceHungarian I B').cost (j, σ j) = 0 := fun j ↦ by
    have hsum0 : ∑ x : Fin I.n, (balanceHungarian I B').cost (x, σ x) = 0 :=
      le_antisymm hσ_le (Finset.sum_nonneg fun x _ ↦ hσ_nonneg x)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hσ_nonneg x).mp hsum0 j (Finset.mem_univ j)
  have hlen : (computeBalancedList (I, B')).length = I.n := by
    simp [computeBalancedList, balanceHungarian]
  have hget : ∀ j : Fin I.n,
      (computeBalancedList (I, B')).getD j.1 0 = (slots.getD (σ j).1 (0, 0)).1 := by
    intro j
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact j.2)]
    simp only [computeBalancedList, List.getElem_map]
    have hass := (balanceHungarian I B').getElem_assignment j
    change (slots.getD ((balanceHungarian I B').assignment[j.1]'(by simp [balanceHungarian]))
      (0, 0)).1 = _
    rw [hass, ← hσ_eq j]
  have hσ_cond : ∀ j : Fin I.n,
      ((slots.getD (σ j).1 (0, 0)).1 = (I.initial j).val ∨
        (slots.getD (σ j).1 (0, 0)).1 = (I.toAllocation B' hB' j).val) ∧
      ((slots.getD (σ j).1 (0, 0)).2 = 2 ∨ (slots.getD (σ j).1 (0, 0)).2 = (I.group j).val) := by
    intro j
    have hc := hσ_zero j
    have hgj : (if (ConcreteInstance.rawData I).1.2.getD j.1 false then 1 else 0) =
        (I.group j).val := by
      rw [I.rawData_groups_getD j]; generalize I.group j = g; fin_cases g <;> decide
    dsimp only [balanceHungarian] at hc
    rw [hgj] at hc
    split_ifs at hc with h
    · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      rw [I.rawData_initial_getD j, ← ConcreteInstance.toAllocation_val I B' hB' j] at h
      exact h
    · omega
  have hA : I.IsValidAllocList (computeBalancedList (I, B')) := by
    rw [ConcreteInstance.isValidAllocList_iff]
    refine ⟨hlen, fun j ↦ ?_⟩
    rw [hget j]
    rcases (hσ_cond j).1 with h | h
    · rw [h]; exact ⟨(I.initial j).2, I.initial_accessible j⟩
    · rw [h]
      have hacc := (I.toAllocation B' hB').accessible j
      rw [ConcreteInstance.toInstance_accessible] at hacc
      exact ⟨(I.toAllocation B' hB' j).2, hacc⟩
  let A := I.toAllocation (computeBalancedList (I, B')) hA
  have hA_eq : ∀ j : Fin I.n, A j = (idxSlot (σ j)).1 := fun j ↦
    Fin.ext (by dsimp only [A, idxSlot]; rw [ConcreteInstance.toAllocation_val, hget j])
  have hAP : A.IsAmountPreserving := by
    rw [Allocation.isAmountPreserving_iff]
    intro k
    have hcard_sch : (A.schoolStudents k).card =
        (Finset.univ.filter fun r : Fin I.n ↦ (idxSlot r).1 = k).card := by
      refine Finset.card_bij (fun j _ ↦ σ j) ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hA_eq j).symm.trans (Allocation.mem_schoolStudents.mp hj)⟩
      · intro j₁ _ j₂ _ h; exact σ.injective h
      · intro r hr
        refine ⟨σ.symm r, Allocation.mem_schoolStudents.mpr ?_, by simp⟩
        rw [hA_eq (σ.symm r), Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp hr).2
    rw [hcard_sch]
    have hsplit : (Finset.univ.filter fun r : Fin I.n ↦ (idxSlot r).1 = k).card =
        ∑ t : Fin 3, (Finset.univ.filter fun r : Fin I.n ↦ idxSlot r = (k, t)).card := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (f := fun r : Fin I.n ↦ (idxSlot r).2)
        (s := Finset.univ.filter fun r : Fin I.n ↦ (idxSlot r).1 = k) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)
      rw [hfib]
      refine Finset.sum_congr rfl fun t _ ↦ congrArg Finset.card ?_
      ext r; simp [Prod.ext_iff]
    rw [hsplit]
    simp_rw [hidx_cnt k, Fin.sum_univ_three]
    have hcnt := count_balanceSlots I k
    change slots.count (k.1, 0) + slots.count (k.1, 1) + slots.count (k.1, 2) = _
    rw [hcnt.1, hcnt.2.1, hcnt.2.2]; omega
  refine ⟨hA, hAP, (Allocation.isBalanced_iff).mpr fun k ↦ ?_⟩
  have hge : ∀ (g : Fin 2) (t : Fin 3), t.1 = g.1 →
      slots.count (k.1, t.1) ≤ (A.groupSchoolStudents g k).card := by
    intro g t htg
    rw [← hidx_cnt k t]
    refine Finset.card_le_card_of_injOn (fun r ↦ σ.symm r) ?_ ?_
    · intro r hr
      have hrt : idxSlot r = (k, t) := (Finset.mem_filter.mp hr).2
      have hsch : A (σ.symm r) = k := by rw [hA_eq, Equiv.apply_symm_apply, hrt]
      have htag : (slots.getD r.1 (0, 0)).2 = t.1 := congrArg (fun p ↦ p.2.val) hrt
      have hgrp : I.group (σ.symm r) = g := by
        have hcond := (hσ_cond (σ.symm r)).2
        rw [Equiv.apply_symm_apply, htag] at hcond
        have hg2 : g.1 < 2 := g.2
        rcases hcond with h2 | hEq
        · omega
        · exact Fin.ext (by omega)
      exact Allocation.mem_groupSchoolStudents.mpr
        ⟨hsch, by rw [ConcreteInstance.toInstance_group]; exact hgrp⟩
    · intro r₁ _ r₂ _ h; exact σ.symm.injective h
  have hcnt := count_balanceSlots I k
  have h0 : slots.count (k.1, 0) ≤ (A.groupSchoolStudents 0 k).card := hge 0 0 rfl
  have h1 : slots.count (k.1, 1) ≤ (A.groupSchoolStudents 1 k).card := hge 1 1 rfl
  rw [hcnt.1] at h0
  rw [hcnt.2.1] at h1
  have htot : (A.groupSchoolStudents 0 k).card + (A.groupSchoolStudents 1 k).card =
      I.toInstance.capacity k := by
    rw [← A.card_schoolStudents_two, (Allocation.isAmountPreserving_iff).mp hAP k]
  change (A.discrepancy k).natAbs ≤ 1
  rw [Allocation.discrepancy_eq_sub]
  omega

private theorem polyTime_balanceSlots :
    ComputableInPolyTime balanceSlots ConcreteInstance.encInstance
      (encList (encPair encNat encUnary)) := by
  have hrangeM := ComputableInPolyTime.unary_range' ConcreteInstance.polyTime_m
  have hstep : ComputableInPolyTime
      (fun q : ConcreteInstance × ℕ ↦
        let c := (ConcreteInstance.rawData q.1).2.2.count q.2
        ((List.range (c / 2)).map fun _ ↦ (q.2, 0)) ++
        ((List.range (c / 2)).map fun _ ↦ (q.2, 1)) ++
        ((List.range (c % 2)).map fun _ ↦ (q.2, 2)))
      (encPair ConcreteInstance.encInstance encUnary)
      (encList (encPair encNat encUnary)) := by
    have hI := ComputableInPolyTime.fst ConcreteInstance.encInstance encUnary
    have hk := ComputableInPolyTime.snd ConcreteInstance.encInstance encUnary
    have hkBin := ComputableInPolyTime.unary_to_binary.comp hk
    have hc : ComputableInPolyTime
        (fun q : ConcreteInstance × ℕ ↦ (ConcreteInstance.rawData q.1).2.2.count q.2)
        (encPair ConcreteInstance.encInstance encUnary) encUnary :=
      ComputableInPolyTime.countWithInput (ConcreteInstance.polyTime_initial.comp hI) hkBin
    have hhalf : ComputableInPolyTime
        (fun q : ConcreteInstance × ℕ ↦ ((ConcreteInstance.rawData q.1).2.2.count q.2) / 2)
        (encPair ConcreteInstance.encInstance encUnary) encUnary :=
      ComputableInPolyTime.unary_div_const 2 |>.comp hc
    have hmod : ComputableInPolyTime
        (fun q : ConcreteInstance × ℕ ↦ ((ConcreteInstance.rawData q.1).2.2.count q.2) % 2)
        (encPair ConcreteInstance.encInstance encUnary) encUnary :=
      ComputableInPolyTime.unary_mod' hc (ComputableInPolyTime.const 2)
    have hmk : ∀ (cnt : ConcreteInstance × ℕ → ℕ) (tag : ℕ),
        ComputableInPolyTime cnt (encPair ConcreteInstance.encInstance encUnary) encUnary →
        ComputableInPolyTime
          (fun q : ConcreteInstance × ℕ ↦ (List.range (cnt q)).map fun _ ↦ (q.2, tag))
          (encPair ConcreteInstance.encInstance encUnary)
          (encList (encPair encNat encUnary)) := fun cnt tag hcnt ↦
      ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' hcnt)
        ((hkBin.comp (ComputableInPolyTime.fst (encPair ConcreteInstance.encInstance encUnary)
          encUnary)).prod (ComputableInPolyTime.const tag))
    have h0 := hmk _ 0 hhalf
    have h1 := hmk _ 1 hhalf
    have h2 := hmk _ 2 hmod
    have happ := ComputableInPolyTime.listAppend (encPair encNat encUnary)
    exact happ.comp ((happ.comp (h0.prod h1)).prod h2)
  exact ComputableInPolyTime.flatMapWithInput hrangeM hstep

/-- **Lemma 3 (`lem:d`, polynomial-time part, `main.tex:233-368`)**: computing a balanced
amount-preserving allocation from `(I, B')` runs in multi-tape Turing machine polynomial time. -/
theorem polyTime_computeBalancedList :
    ComputableInPolyTime computeBalancedList
      (encPair ConcreteInstance.encInstance (encList encNat)) (encList encNat) := by
  let encP := encPair ConcreteInstance.encInstance (encList encNat)
  have hI : ComputableInPolyTime (fun p : ConcreteInstance × List ℕ ↦ p.1)
      encP ConcreteInstance.encInstance :=
    ComputableInPolyTime.fst ConcreteInstance.encInstance (encList encNat)
  have hB' : ComputableInPolyTime (fun p : ConcreteInstance × List ℕ ↦ p.2)
      encP (encList encNat) :=
    ComputableInPolyTime.snd ConcreteInstance.encInstance (encList encNat)
  have hslots := polyTime_balanceSlots.comp hI
  have hcell : ComputableInPolyTime
      (fun q : ((ConcreteInstance × List ℕ) × ℕ) × ℕ ↦
        let p := q.1.1; let j := q.1.2; let r := q.2
        let slot := (balanceSlots p.1).getD r (0, 0)
        let b0 := (ConcreteInstance.rawData p.1).2.2.getD j 0
        let b1 := p.2.getD j 0
        let gj := if (ConcreteInstance.rawData p.1).1.2.getD j false then 1 else 0
        Cslib.WordRAM.Signed.encode
          (if (slot.1 == b0 || slot.1 == b1) && (slot.2 == 2 || slot.2 == gj) then 0 else 1))
      (encPair (encPair encP encUnary) encUnary) encNat := by
    have hp : ComputableInPolyTime (fun q : ((ConcreteInstance × List ℕ) × ℕ) × ℕ ↦ q.1.1)
        (encPair (encPair encP encUnary) encUnary) encP :=
      (ComputableInPolyTime.fst encP encUnary).comp
        (ComputableInPolyTime.fst (encPair encP encUnary) encUnary)
    have hj : ComputableInPolyTime (fun q : ((ConcreteInstance × List ℕ) × ℕ) × ℕ ↦ q.1.2)
        (encPair (encPair encP encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.snd encP encUnary).comp
        (ComputableInPolyTime.fst (encPair encP encUnary) encUnary)
    have hr := ComputableInPolyTime.snd (encPair encP encUnary) encUnary
    have hslot := ComputableInPolyTime.listGetDWithInput (hslots.comp hp) hr (0, 0)
    have hslot1 := (ComputableInPolyTime.fst encNat encUnary).comp hslot
    have hslot2 := (ComputableInPolyTime.snd encNat encUnary).comp hslot
    have hb0 := ComputableInPolyTime.listGetDWithInput
      ((ConcreteInstance.polyTime_initial.comp hI).comp hp) hj 0
    have hb1 := ComputableInPolyTime.listGetDWithInput (hB'.comp hp) hj 0
    have hgj : ComputableInPolyTime
        (fun q : ((ConcreteInstance × List ℕ) × ℕ) × ℕ ↦
          if (ConcreteInstance.rawData q.1.1.1).1.2.getD q.1.2 false then 1 else 0)
        (encPair (encPair encP encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.listGetDWithInput
        (ComputableInPolyTime.bitsToList.comp ((ConcreteInstance.polyTime_groups.comp hI).comp hp))
        hj false).ite
        (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0)
    have heq0 : ComputableInPolyTime
        (fun q : ((ConcreteInstance × List ℕ) × ℕ) × ℕ ↦
          ((balanceSlots q.1.1.1).getD q.2 (0, 0)).1 ==
            (ConcreteInstance.rawData q.1.1.1).2.2.getD q.1.2 0)
        (encPair (encPair encP encUnary) encUnary) encBool :=
      ComputableInPolyTime.beq hslot1 hb0
    have heq1 : ComputableInPolyTime
        (fun q : ((ConcreteInstance × List ℕ) × ℕ) × ℕ ↦
          ((balanceSlots q.1.1.1).getD q.2 (0, 0)).1 == q.1.1.2.getD q.1.2 0)
        (encPair (encPair encP encUnary) encUnary) encBool :=
      ComputableInPolyTime.beq hslot1 hb1
    have htag2 := ComputableInPolyTime.unary_beq hslot2 (ComputableInPolyTime.const 2)
    have htagg := ComputableInPolyTime.unary_beq hslot2 hgj
    have hor := ComputableInPolyTime.of_finite (encIn := encPair encBool encBool)
      (encOut := encBool) fun x : Bool × Bool ↦ x.1 || x.2
    have hand := ComputableInPolyTime.of_finite (encIn := encPair encBool encBool)
      (encOut := encBool) fun x : Bool × Bool ↦ x.1 && x.2
    have hcond := hand.comp ((hor.comp (heq0.prod heq1)).prod (hor.comp (htag2.prod htagg)))
    exact computableInPolyTime_signedEncode.comp
      (hcond.ite (ComputableInPolyTime.const (0 : ℤ)) (ComputableInPolyTime.const (1 : ℤ)))
  have henc : ComputableInPolyTime
      (fun p : ConcreteInstance × List ℕ ↦ (balanceHungarian p.1 p.2).encode)
      encP (encList encNat) := by
    have heq : (fun p : ConcreteInstance × List ℕ ↦ (balanceHungarian p.1 p.2).encode) =
        fun p ↦ p.1.n :: (List.range p.1.n).flatMap fun j ↦ (List.range p.1.n).map fun r ↦
          let slot := (balanceSlots p.1).getD r (0, 0)
          let b0 := (ConcreteInstance.rawData p.1).2.2.getD j 0
          let b1 := p.2.getD j 0
          let gj := if (ConcreteInstance.rawData p.1).1.2.getD j false then 1 else 0
          Cslib.WordRAM.Signed.encode
            (if (slot.1 == b0 || slot.1 == b1) && (slot.2 == 2 || slot.2 == gj) then 0 else 1) := by
      funext p
      unfold Hungarian.Instance.encode
      congr 1
      let cell : ℕ → ℕ → ℕ := fun j r ↦
        let slot := (balanceSlots p.1).getD r (0, 0)
        let b0 := (ConcreteInstance.rawData p.1).2.2.getD j 0
        let b1 := p.2.getD j 0
        let gj := if (ConcreteInstance.rawData p.1).1.2.getD j false then 1 else 0
        Cslib.WordRAM.Signed.encode
          (if (slot.1 == b0 || slot.1 == b1) && (slot.2 == 2 || slot.2 == gj) then 0 else 1)
      exact flatMap_finRange_eq_range p.1.n cell
    rw [heq]
    have hrange := ComputableInPolyTime.unary_range' (ConcreteInstance.polyTime_n.comp hI)
    have hinner : ComputableInPolyTime
        (fun r : (ConcreteInstance × List ℕ) × ℕ ↦
          (List.range r.1.1.n).map fun c ↦
            let slot := (balanceSlots r.1.1).getD c (0, 0)
            let b0 := (ConcreteInstance.rawData r.1.1).2.2.getD r.2 0
            let b1 := r.1.2.getD r.2 0
            let gj := if (ConcreteInstance.rawData r.1.1).1.2.getD r.2 false then 1 else 0
            Cslib.WordRAM.Signed.encode
              (if (slot.1 == b0 || slot.1 == b1) && (slot.2 == 2 || slot.2 == gj) then 0 else 1))
        (encPair encP encUnary) (encList encNat) :=
      ComputableInPolyTime.mapWithInput
        (hrange.comp (ComputableInPolyTime.fst encP encUnary)) hcell
    have hflat : ComputableInPolyTime
        (fun p : ConcreteInstance × List ℕ ↦
          (List.range p.1.n).flatMap fun j ↦ (List.range p.1.n).map fun r ↦
            let slot := (balanceSlots p.1).getD r (0, 0)
            let b0 := (ConcreteInstance.rawData p.1).2.2.getD j 0
            let b1 := p.2.getD j 0
            let gj := if (ConcreteInstance.rawData p.1).1.2.getD j false then 1 else 0
            Cslib.WordRAM.Signed.encode
              (if (slot.1 == b0 || slot.1 == b1) && (slot.2 == 2 || slot.2 == gj) then 0 else 1))
        encP (encList encNat) :=
      ComputableInPolyTime.flatMapWithInput
        (f := fun (p : ConcreteInstance × List ℕ) (j : ℕ) ↦
          (List.range p.1.n).map fun r ↦
            let slot := (balanceSlots p.1).getD r (0, 0)
            let b0 := (ConcreteInstance.rawData p.1).2.2.getD j 0
            let b1 := p.2.getD j 0
            let gj := if (ConcreteInstance.rawData p.1).1.2.getD j false then 1 else 0
            Cslib.WordRAM.Signed.encode
              (if (slot.1 == b0 || slot.1 == b1) && (slot.2 == 2 || slot.2 == gj) then 0 else 1))
        hrange hinner
    have hnBin : ComputableInPolyTime (fun p : ConcreteInstance × List ℕ ↦ p.1.n) encP encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ConcreteInstance.polyTime_n.comp hI)
    have hcons : ComputableInPolyTime
        (fun p : ConcreteInstance × List ℕ ↦
          p.1.n :: (List.range p.1.n).flatMap fun j ↦ (List.range p.1.n).map fun r ↦
            let slot := (balanceSlots p.1).getD r (0, 0)
            let b0 := (ConcreteInstance.rawData p.1).2.2.getD j 0
            let b1 := p.2.getD j 0
            let gj := if (ConcreteInstance.rawData p.1).1.2.getD j false then 1 else 0
            Cslib.WordRAM.Signed.encode
              (if (slot.1 == b0 || slot.1 == b1) && (slot.2 == 2 || slot.2 == gj) then 0 else 1))
        encP (encList encNat) :=
      (ComputableInPolyTime.cons encNat).comp (hnBin.prod hflat)
    exact hcons
  have hn_le : ∀ p : ConcreteInstance × List ℕ, p.1.n ≤ (encP p).length := fun p ↦
    p.1.n_le_length_encInstance.trans (length_le_encPair_left _ _ p)
  have hassign : ComputableInPolyTime
      (fun p : ConcreteInstance × List ℕ ↦ (balanceHungarian p.1 p.2).assignment)
      encP (encList encNat) := by
    refine computableInPolyTime_hungarian_assignment (encIn := encP)
      (fun p ↦ balanceHungarian p.1 p.2)
      henc (PolyBounded.of_forall_le 1 1 fun p ↦ by
        change p.1.n ≤ _
        have := hn_le p; simp only [one_mul, pow_one]; omega) ⟨2, 8, fun p ↦ ?_⟩
    set L := (encP p).length
    have hnL : p.1.n ≤ L := hn_le p
    have hmag : (balanceHungarian p.1 p.2).maxMag ≤ 1 := by
      unfold Hungarian.Instance.maxMag
      refine Finset.sup_le fun q _ ↦ ?_
      simp only [balanceHungarian]; split_ifs <;> decide
    have hL2 : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
    have h2pow : (2 ^ L) ^ 2 = 2 ^ (2 * L) := by rw [← pow_mul, Nat.mul_comm]
    have h1pow : 2 ^ L ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hbig : 2 ^ (2 * L + 8) = 256 * 2 ^ (2 * L) := by rw [pow_add, Nat.mul_comm]; norm_num
    unfold Hungarian.Instance.wordBound
    have hn_eq : (balanceHungarian p.1 p.2).n = p.1.n := rfl
    rw [hn_eq, hbig]
    have hsq : p.1.n * p.1.n ≤ 2 ^ (2 * L) := by
      rw [← h2pow, sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have hpos : 1 ≤ 2 ^ (2 * L) := Nat.one_le_two_pow
    nlinarith
  exact ComputableInPolyTime.mapWithInput hassign
    ((ComputableInPolyTime.fst encNat encUnary).comp
      (ComputableInPolyTime.listGetD_binary (encA := encPair encNat encUnary)
        (encL := encList (encPair encNat encUnary)) (0, 0)
        (hslots.comp (ComputableInPolyTime.fst encP encNat))
        (ComputableInPolyTime.snd encP encNat)))

end Papers.arxiv_2603_19701
