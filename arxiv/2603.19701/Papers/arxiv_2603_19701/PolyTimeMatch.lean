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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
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

/-!
# Polynomial-Time Perfectly-Swapped Search and Balancing Subroutines

Formalizes multi-tape Turing machine polynomial-time matching subroutines building on
`PolyTimeCore`:

* Perfectly-swapped allocation search (`main.tex:224-227`): `findPerfectlySwappedList`,
  deciding existence of and constructing a perfectly-swapped allocation via bipartite matching.
-/

public section

namespace Papers.arxiv_2603_19701

open Turing.MultiTapeTM
open Cslib.Algorithms.WordRAM

/-! ### Step B: Polynomial-time perfectly-swapped allocation search (`main.tex:224-227`) -/

/-- List of student indices belonging to group 0 (`false`) or group 1 (`true`). -/
def groupStudentIndices (I : ConcreteInstance) (isGroup1 : Bool) : List ℕ :=
  (List.range I.n).filter fun j ↦ (ConcreteInstance.rawData I).1.2.getD j false == isGroup1

private theorem length_groupStudentIndices (I : ConcreteInstance) :
    (groupStudentIndices I false).length = (I.toInstance.groupStudents 0).card ∧
    (groupStudentIndices I true).length = (I.toInstance.groupStudents 1).card := by
  have hlen : ∀ (b : Bool),
      (groupStudentIndices I b).length = (ConcreteInstance.rawData I).1.2.count b := by
    intro b
    unfold groupStudentIndices
    rw [← List.countP_eq_length_filter, List.count_eq_countP]
    have hl : (ConcreteInstance.rawData I).1.2.length = I.n := I.rawData_groups_length
    rw [← hl]
    have haux : ∀ (l : List Bool),
        ((List.range l.length).countP fun j ↦ l.getD j false == b) = l.countP (· == b) := by
      intro l
      induction l with
      | nil => simp
      | cons x l ih =>
        rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_map,
          List.countP_cons]
        have hhead : (x :: l).getD 0 false = x := rfl
        have htail : ((fun j' ↦ (x :: l).getD j' false == b) ∘ Nat.succ) =
            fun j ↦ l.getD j false == b := funext fun _ ↦ rfl
        rw [hhead, htail, ih]
    exact haux _
  rw [hlen false, hlen true]
  exact count_groups_eq_card_groupStudents I

private theorem groupStudentIndices_mem_lt (I : ConcreteInstance) (b : Bool) {j : ℕ}
    (hj : j ∈ groupStudentIndices I b) :
    j < I.n ∧ (ConcreteInstance.rawData I).1.2.getD j false = b := by
  simp only [groupStudentIndices, List.mem_filter, List.mem_range, beq_iff_eq] at hj
  exact hj

private theorem groupStudentIndices_nodup (I : ConcreteInstance) (b : Bool) :
    (groupStudentIndices I b).Nodup :=
  (List.nodup_range).filter _

private theorem groupStudentIndices_getElem_count_take (I : ConcreteInstance) (b : Bool)
    (j : ℕ) (hj : j < I.n) (hgb : (ConcreteInstance.rawData I).1.2.getD j false = b) :
    let pos := ((ConcreteInstance.rawData I).1.2.take j).count b
    ∃ hpos : pos < (groupStudentIndices I b).length,
      (groupStudentIndices I b)[pos]'hpos = j := by
  have haux : ∀ (l : List Bool) (j : ℕ) (hj : j < l.length),
      l.getD j false = b →
      let fl := (List.range l.length).filter fun i ↦ l.getD i false == b
      ∃ hpos : (l.take j).count b < fl.length, fl[(l.take j).count b]'hpos = j := by
    intro l
    induction l with
    | nil => intro j hj; simp at hj
    | cons x l ih =>
      intro j hj hgb
      cases j with
      | zero =>
        have hx : x = b := hgb
        subst hx
        simp [List.range_succ_eq_map]
      | succ j' =>
        have hj' : j' < l.length := by simpa using hj
        have hgb' : l.getD j' false = b := hgb
        obtain ⟨hpos, hget⟩ := ih j' hj' hgb'
        have hfl : ((List.range (x :: l).length).filter fun i ↦ (x :: l).getD i false == b) =
            (if x == b then [0] else []) ++
              ((List.range l.length).filter fun i ↦ l.getD i false == b).map Nat.succ := by
          rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
          have h0 : (x :: l).getD 0 false = x := rfl
          have hcomp : ((fun i ↦ (x :: l).getD i false == b) ∘ Nat.succ) =
              fun i ↦ l.getD i false == b := funext fun _ ↦ rfl
          rw [h0, hcomp]
          cases hxb : (x == b) <;> simp
        dsimp only
        rw [hfl, List.take_succ_cons, List.count_cons]
        cases hxb : (x == b)
        · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.length_map,
            Nat.add_zero]
          refine ⟨hpos, ?_⟩
          rw [List.getElem_map, hget]
        · simp only [↓reduceIte, List.cons_append, List.nil_append, List.length_cons,
            List.length_map]
          refine ⟨Nat.succ_lt_succ hpos, ?_⟩
          rw [List.getElem_cons_succ, List.getElem_map, hget]
  have hl : (ConcreteInstance.rawData I).1.2.length = I.n := I.rawData_groups_length
  have hj' : j < (ConcreteInstance.rawData I).1.2.length := hl ▸ hj
  simpa only [groupStudentIndices, hl] using haux (ConcreteInstance.rawData I).1.2 j hj' hgb

/-- One side of the 0/1 Hungarian reduction for checking/finding a perfectly-swapped allocation:
match students of group `srcGroup` to the seats held by group `!srcGroup` under `alloc`. -/
def swapSideHungarian (I : ConcreteInstance) (alloc : List ℕ) (srcGroup : Bool) :
    Hungarian.Instance where
  n := min (groupStudentIndices I srcGroup).length (groupStudentIndices I (!srcGroup)).length
  cost p :=
    let stu := (groupStudentIndices I srcGroup).getD p.1.1 0
    let targetStu := (groupStudentIndices I (!srcGroup)).getD p.2.1 0
    let school := alloc.getD targetStu 0
    if ConcreteInstance.accessibleAt I stu school then 0 else 1

/-- Check whether every edge matched by `swapSideHungarian` is accessible. -/
def swapSideOk (I : ConcreteInstance) (alloc : List ℕ) (srcGroup : Bool) : Bool :=
  let inst := swapSideHungarian I alloc srcGroup
  let ass := inst.assignment
  (List.range inst.n).all fun a ↦
    let stu := (groupStudentIndices I srcGroup).getD a 0
    let b := ass.getD a 0
    let targetStu := (groupStudentIndices I (!srcGroup)).getD b 0
    let school := alloc.getD targetStu 0
    ConcreteInstance.accessibleAt I stu school

/-- Polynomial-time perfectly-swapped allocation finder (`main.tex:224-227`): given `(I, alloc)`,
returns `some alloc'` when a perfectly-swapped allocation exists and `none` otherwise. -/
def findPerfectlySwappedList (p : ConcreteInstance × List ℕ) : Option (List ℕ) :=
  let I := p.1
  let alloc := p.2
  if (groupStudentIndices I false).length == (groupStudentIndices I true).length &&
      swapSideOk I alloc false && swapSideOk I alloc true then
    let ass0 := (swapSideHungarian I alloc false).assignment
    let ass1 := (swapSideHungarian I alloc true).assignment
    let stu0 := groupStudentIndices I false
    let stu1 := groupStudentIndices I true
    some ((List.range I.n).map fun j ↦
      if (ConcreteInstance.rawData I).1.2.getD j false then
        let pos := ((ConcreteInstance.rawData I).1.2.take j).count true
        alloc.getD (stu0.getD (ass1.getD pos 0) 0) 0
      else
        let pos := ((ConcreteInstance.rawData I).1.2.take j).count false
        alloc.getD (stu1.getD (ass0.getD pos 0) 0) 0)
  else none

theorem findPerfectlySwappedList_some_spec {I : ConcreteInstance} {alloc alloc' : List ℕ}
    (hA : I.IsValidAllocList alloc)
    (hres : findPerfectlySwappedList (I, alloc) = some alloc') :
    ∃ hA' : I.IsValidAllocList alloc',
      (I.toAllocation alloc hA).IsPerfectlySwapped (I.toAllocation alloc' hA') := by
  unfold findPerfectlySwappedList at hres
  dsimp only at hres
  split_ifs at hres with hcond
  have hcond' : (groupStudentIndices I false).length = (groupStudentIndices I true).length ∧
      swapSideOk I alloc false = true ∧ swapSideOk I alloc true = true := by
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    exact ⟨hcond.1.1, hcond.1.2, hcond.2⟩
  rcases hcond' with ⟨heqLen, hok0, hok1⟩
  injection hres with halloc'
  set h := (groupStudentIndices I false).length
  let inst0 := swapSideHungarian I alloc false
  let inst1 := swapSideHungarian I alloc true
  have hn0 : inst0.n = h := by simp [inst0, swapSideHungarian, h, heqLen]
  have hn1 : inst1.n = h := by simp [inst1, swapSideHungarian, h, heqLen]
  obtain ⟨σ0, hσ0_eq, _⟩ := perm_of_assignedCol inst0
  obtain ⟨σ1, hσ1_eq, _⟩ := perm_of_assignedCol inst1
  -- Extract pointwise accessibility from `hok0` and `hok1`.
  have hacc0 : ∀ a : Fin inst0.n,
      ConcreteInstance.accessibleAt I
        ((groupStudentIndices I false).getD a.1 0)
        (alloc.getD ((groupStudentIndices I true).getD (σ0 a).1 0) 0) = true := by
    intro a
    unfold swapSideOk at hok0
    rw [List.all_eq_true] at hok0
    have ha := hok0 a.1 (List.mem_range.mpr a.2)
    have hget : inst0.assignment.getD a.1 0 = (σ0 a).1 := by
      rw [List.getD_eq_getElem _ _ (by simp [inst0]), inst0.getElem_assignment a, ← hσ0_eq a]
    change ConcreteInstance.accessibleAt I
      ((groupStudentIndices I false).getD a.1 0)
      (alloc.getD ((groupStudentIndices I true).getD (inst0.assignment.getD a.1 0) 0) 0) = true
      at ha
    rwa [hget] at ha
  have hacc1 : ∀ a : Fin inst1.n,
      ConcreteInstance.accessibleAt I
        ((groupStudentIndices I true).getD a.1 0)
        (alloc.getD ((groupStudentIndices I false).getD (σ1 a).1 0) 0) = true := by
    intro a
    unfold swapSideOk at hok1
    rw [List.all_eq_true] at hok1
    have ha := hok1 a.1 (List.mem_range.mpr a.2)
    have hget : inst1.assignment.getD a.1 0 = (σ1 a).1 := by
      rw [List.getD_eq_getElem _ _ (by simp [inst1]), inst1.getElem_assignment a, ← hσ1_eq a]
    change ConcreteInstance.accessibleAt I
      ((groupStudentIndices I true).getD a.1 0)
      (alloc.getD ((groupStudentIndices I false).getD (inst1.assignment.getD a.1 0) 0) 0) = true
      at ha
    rwa [hget] at ha
  have hlen' : alloc'.length = I.n := by rw [← halloc']; simp
  -- Characterize `alloc'.getD j 0` for each student `j`.
  have hget0 : ∀ j : Fin I.n, I.group j = 0 →
      ∃ a : Fin inst0.n, (groupStudentIndices I false).getD a.1 0 = j.1 ∧
        alloc'.getD j.1 0 = alloc.getD ((groupStudentIndices I true).getD (σ0 a).1 0) 0 := by
    intro j hj
    have hgb : (ConcreteInstance.rawData I).1.2.getD j.1 false = false := by
      rw [I.rawData_groups_getD j, hj]; decide
    obtain ⟨hpos, hget_j⟩ := groupStudentIndices_getElem_count_take I false j.1 j.2 hgb
    let a : Fin inst0.n := ⟨((ConcreteInstance.rawData I).1.2.take j.1).count false,
      by rw [hn0]; exact hpos⟩
    refine ⟨a, ?_, ?_⟩
    · rw [List.getD_eq_getElem _ _ hpos]; exact hget_j
    · rw [← halloc', List.getD_eq_getElem _ _ (by simp [j.2])]
      simp only [List.getElem_map, List.getElem_range, hgb, Bool.false_eq_true, ↓reduceIte]
      have hass : inst0.assignment.getD a.1 0 = (σ0 a).1 := by
        rw [List.getD_eq_getElem _ _ (by simp [inst0]), inst0.getElem_assignment a, ← hσ0_eq a]
      exact congrArg (fun idx ↦ alloc.getD ((groupStudentIndices I true).getD idx 0) 0) hass
  have hget1 : ∀ j : Fin I.n, I.group j = 1 →
      ∃ a : Fin inst1.n, (groupStudentIndices I true).getD a.1 0 = j.1 ∧
        alloc'.getD j.1 0 = alloc.getD ((groupStudentIndices I false).getD (σ1 a).1 0) 0 := by
    intro j hj
    have hgb : (ConcreteInstance.rawData I).1.2.getD j.1 false = true := by
      rw [I.rawData_groups_getD j, hj]; decide
    obtain ⟨hpos, hget_j⟩ := groupStudentIndices_getElem_count_take I true j.1 j.2 hgb
    let a : Fin inst1.n := ⟨((ConcreteInstance.rawData I).1.2.take j.1).count true,
      by rw [hn1, heqLen]; exact hpos⟩
    refine ⟨a, ?_, ?_⟩
    · rw [List.getD_eq_getElem _ _ hpos]; exact hget_j
    · rw [← halloc', List.getD_eq_getElem _ _ (by simp [j.2])]
      simp only [List.getElem_map, List.getElem_range, hgb, ↓reduceIte]
      have hass : inst1.assignment.getD a.1 0 = (σ1 a).1 := by
        rw [List.getD_eq_getElem _ _ (by simp [inst1]), inst1.getElem_assignment a, ← hσ1_eq a]
      exact congrArg (fun idx ↦ alloc.getD ((groupStudentIndices I false).getD idx 0) 0) hass
  -- Prove validity `hA'`.
  have hA' : I.IsValidAllocList alloc' := by
    rw [ConcreteInstance.isValidAllocList_iff]
    refine ⟨hlen', fun j ↦ ?_⟩
    rcases (by generalize I.group j = g; fin_cases g <;> simp :
        I.group j = 0 ∨ I.group j = 1) with hj | hj
    · obtain ⟨a, ha_eq, hval_eq⟩ := hget0 j hj
      have hb_lt : (σ0 a).1 < (groupStudentIndices I true).length := by
        have := (σ0 a).2; omega
      have htarget_mem : (groupStudentIndices I true)[(σ0 a).1]'hb_lt ∈
          groupStudentIndices I true := List.getElem_mem hb_lt
      have htarget_lt : (groupStudentIndices I true).getD (σ0 a).1 0 < I.n := by
        rw [List.getD_eq_getElem _ _ hb_lt]
        exact (groupStudentIndices_mem_lt I true htarget_mem).1
      let tFin : Fin I.n := ⟨(groupStudentIndices I true).getD (σ0 a).1 0, htarget_lt⟩
      have hlt_m : alloc.getD tFin.1 0 < I.m :=
        (((I.isValidAllocList_iff alloc).mp hA).2 tFin).choose
      have hacc_j := hacc0 a
      rw [ha_eq] at hacc_j
      have hacc_fin : I.accessible j ⟨alloc.getD tFin.1 0, hlt_m⟩ = true := by
        rw [← I.accessibleAt_eq j ⟨alloc.getD tFin.1 0, hlt_m⟩]
        exact hacc_j
      rw [hval_eq]
      exact ⟨hlt_m, hacc_fin⟩
    · obtain ⟨a, ha_eq, hval_eq⟩ := hget1 j hj
      have hb_lt : (σ1 a).1 < (groupStudentIndices I false).length := by
        have := (σ1 a).2; omega
      have htarget_mem : (groupStudentIndices I false)[(σ1 a).1]'hb_lt ∈
          groupStudentIndices I false := List.getElem_mem hb_lt
      have htarget_lt : (groupStudentIndices I false).getD (σ1 a).1 0 < I.n := by
        rw [List.getD_eq_getElem _ _ hb_lt]
        exact (groupStudentIndices_mem_lt I false htarget_mem).1
      let tFin : Fin I.n := ⟨(groupStudentIndices I false).getD (σ1 a).1 0, htarget_lt⟩
      have hlt_m : alloc.getD tFin.1 0 < I.m :=
        (((I.isValidAllocList_iff alloc).mp hA).2 tFin).choose
      have hacc_j := hacc1 a
      rw [ha_eq] at hacc_j
      have hacc_fin : I.accessible j ⟨alloc.getD tFin.1 0, hlt_m⟩ = true := by
        rw [← I.accessibleAt_eq j ⟨alloc.getD tFin.1 0, hlt_m⟩]
        exact hacc_j
      rw [hval_eq]
      exact ⟨hlt_m, hacc_fin⟩
  -- Prove `IsPerfectlySwapped` via bijections induced by `σ0` and `σ1`.
  refine ⟨hA', (Allocation.isPerfectlySwapped_iff).mpr fun k ↦ ?_⟩
  have hbij : ∀ (srcG : Bool) (gSrc gDst : Fin 2),
      (∀ j : Fin I.n, I.group j = gSrc ↔ (ConcreteInstance.rawData I).1.2.getD j.1 false = srcG) →
      (∀ j : Fin I.n, I.group j = gDst ↔
        (ConcreteInstance.rawData I).1.2.getD j.1 false = !srcG) →
      ∀ (σ : Equiv.Perm (Fin (swapSideHungarian I alloc srcG).n)),
        (swapSideHungarian I alloc srcG).n = (groupStudentIndices I srcG).length →
        (swapSideHungarian I alloc srcG).n = (groupStudentIndices I (!srcG)).length →
        (∀ j : Fin I.n, I.group j = gSrc →
          ∃ a : Fin (swapSideHungarian I alloc srcG).n,
            (groupStudentIndices I srcG).getD a.1 0 = j.1 ∧
            alloc'.getD j.1 0 =
              alloc.getD ((groupStudentIndices I (!srcG)).getD (σ a).1 0) 0) →
        ((I.toAllocation alloc' hA').groupSchoolStudents gSrc k).card =
          ((I.toAllocation alloc hA).groupSchoolStudents gDst k).card := by
    intro srcG gSrc gDst hSrc hDst σ hnSrc hnDst hmap
    -- Use an explicit bijection between `Fin n_side` subsets instead to avoid empty-type fallback.
    let fSrc : Fin (swapSideHungarian I alloc srcG).n → Fin I.n := fun a ↦
      ⟨(groupStudentIndices I srcG).getD a.1 0, by
        have ha : a.1 < (groupStudentIndices I srcG).length := hnSrc ▸ a.2
        rw [List.getD_eq_getElem _ _ ha]
        exact (groupStudentIndices_mem_lt I srcG (List.getElem_mem ha)).1⟩
    let fDst : Fin (swapSideHungarian I alloc srcG).n → Fin I.n := fun b ↦
      ⟨(groupStudentIndices I (!srcG)).getD b.1 0, by
        have hb : b.1 < (groupStudentIndices I (!srcG)).length := hnDst ▸ b.2
        rw [List.getD_eq_getElem _ _ hb]
        exact (groupStudentIndices_mem_lt I (!srcG) (List.getElem_mem hb)).1⟩
    have hfSrc_inj : Function.Injective fSrc := by
      intro a₁ a₂ h
      have hval := congrArg Fin.val h
      have h1 : a₁.1 < (groupStudentIndices I srcG).length := hnSrc ▸ a₁.2
      have h2 : a₂.1 < (groupStudentIndices I srcG).length := hnSrc ▸ a₂.2
      simp only [fSrc, List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at hval
      have hinj := List.nodup_iff_injective_getElem.mp (groupStudentIndices_nodup I srcG)
      have hfin : (⟨a₁.1, h1⟩ : Fin (groupStudentIndices I srcG).length) = ⟨a₂.1, h2⟩ := hinj hval
      exact Fin.ext (Fin.mk.inj hfin)
    have hfDst_inj : Function.Injective fDst := by
      intro b₁ b₂ h
      have hval := congrArg Fin.val h
      have h1 : b₁.1 < (groupStudentIndices I (!srcG)).length := hnDst ▸ b₁.2
      have h2 : b₂.1 < (groupStudentIndices I (!srcG)).length := hnDst ▸ b₂.2
      simp only [fDst, List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at hval
      have hinj := List.nodup_iff_injective_getElem.mp (groupStudentIndices_nodup I (!srcG))
      have hfin : (⟨b₁.1, h1⟩ : Fin (groupStudentIndices I (!srcG)).length) = ⟨b₂.1, h2⟩ :=
        hinj hval
      exact Fin.ext (Fin.mk.inj hfin)
    have hfSrc_grp : ∀ a, I.group (fSrc a) = gSrc := fun a ↦ by
      rw [hSrc]
      have ha : a.1 < (groupStudentIndices I srcG).length := hnSrc ▸ a.2
      have hm := (groupStudentIndices_mem_lt I srcG (List.getElem_mem ha)).2
      dsimp only [fSrc]
      rw [List.getD_eq_getElem _ _ ha]
      exact hm
    have hfDst_grp : ∀ b, I.group (fDst b) = gDst := fun b ↦ by
      rw [hDst]
      have hb : b.1 < (groupStudentIndices I (!srcG)).length := hnDst ▸ b.2
      have hm := (groupStudentIndices_mem_lt I (!srcG) (List.getElem_mem hb)).2
      dsimp only [fDst]
      rw [List.getD_eq_getElem _ _ hb]
      exact hm
    have hfSrc_val : ∀ a, (I.toAllocation alloc' hA' (fSrc a)).val =
        (I.toAllocation alloc hA (fDst (σ a))).val := fun a ↦ by
      obtain ⟨a', ha'_eq, hval_eq⟩ := hmap (fSrc a) (hfSrc_grp a)
      have ha_eq : a' = a := hfSrc_inj (Fin.ext ha'_eq)
      subst ha_eq
      simp only [ConcreteInstance.toAllocation_val, hval_eq, fDst]
    have hcard1 : ((I.toAllocation alloc' hA').groupSchoolStudents gSrc k).card =
        (Finset.univ.filter fun a : Fin (swapSideHungarian I alloc srcG).n ↦
          I.toAllocation alloc' hA' (fSrc a) = k).card := by
      symm
      refine Finset.card_bij (fun a _ ↦ fSrc a) ?_ ?_ ?_
      · intro a ha
        exact Allocation.mem_groupSchoolStudents.mpr
          ⟨(Finset.mem_filter.mp ha).2,
            by rw [ConcreteInstance.toInstance_group]; exact hfSrc_grp a⟩
      · intro a₁ _ a₂ _ h; exact hfSrc_inj h
      · intro j hj
        rcases Allocation.mem_groupSchoolStudents.mp hj with ⟨hjk, hjg⟩
        rw [ConcreteInstance.toInstance_group] at hjg
        obtain ⟨a, ha_eq, _⟩ := hmap j hjg
        have hfa : fSrc a = j := Fin.ext ha_eq
        exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hfa.symm ▸ hjk⟩, hfa⟩
    have hcard2 : ((I.toAllocation alloc hA).groupSchoolStudents gDst k).card =
        (Finset.univ.filter fun b : Fin (swapSideHungarian I alloc srcG).n ↦
          I.toAllocation alloc hA (fDst b) = k).card := by
      symm
      refine Finset.card_bij (fun b _ ↦ fDst b) ?_ ?_ ?_
      · intro b hb
        exact Allocation.mem_groupSchoolStudents.mpr
          ⟨(Finset.mem_filter.mp hb).2,
            by rw [ConcreteInstance.toInstance_group]; exact hfDst_grp b⟩
      · intro b₁ _ b₂ _ h; exact hfDst_inj h
      · intro j hj
        rcases Allocation.mem_groupSchoolStudents.mp hj with ⟨hjk, hjg⟩
        rw [ConcreteInstance.toInstance_group] at hjg
        have hgb := (hDst j).mp hjg
        obtain ⟨hpos, hget⟩ := groupStudentIndices_getElem_count_take I (!srcG) j.1 j.2 hgb
        let b : Fin (swapSideHungarian I alloc srcG).n :=
          ⟨((ConcreteInstance.rawData I).1.2.take j.1).count (!srcG), hnDst.symm ▸ hpos⟩
        have hfb : fDst b = j := Fin.ext (by
          dsimp only [fDst]; rw [List.getD_eq_getElem _ _ hpos]; exact hget)
        exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hfb.symm ▸ hjk⟩, hfb⟩
    rw [hcard1, hcard2]
    refine Finset.card_bij (fun a _ ↦ σ a) ?_ ?_ ?_
    · intro a ha
      have h1 := (Finset.mem_filter.mp ha).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩
      rw [← hfSrc_val a, h1]
    · intro a₁ _ a₂ _ h; exact σ.injective h
    · intro b hb
      refine ⟨σ.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩, by simp⟩
      rw [hfSrc_val (σ.symm b), Equiv.apply_symm_apply]
      exact congrArg Fin.val (Finset.mem_filter.mp hb).2
  refine ⟨hbij false 0 1
      (fun j ↦ by rw [I.rawData_groups_getD j]; generalize I.group j = g; fin_cases g <;> decide)
      (fun j ↦ by rw [I.rawData_groups_getD j]; generalize I.group j = g; fin_cases g <;> decide)
      σ0 hn0 (by rw [hn0, heqLen]; rfl) hget0,
    hbij true 1 0
      (fun j ↦ by rw [I.rawData_groups_getD j]; generalize I.group j = g; fin_cases g <;> decide)
      (fun j ↦ by rw [I.rawData_groups_getD j]; generalize I.group j = g; fin_cases g <;> decide)
      σ1 (by rw [hn1, heqLen]) hn1 hget1⟩

theorem findPerfectlySwappedList_none_spec {I : ConcreteInstance} {alloc : List ℕ}
    (hA : I.IsValidAllocList alloc)
    (heq : (I.toInstance.groupStudents 0).card = (I.toInstance.groupStudents 1).card)
    (hres : findPerfectlySwappedList (I, alloc) = none) :
    ¬ ∃ A' : Allocation I.toInstance, (I.toAllocation alloc hA).IsPerfectlySwapped A' := by
  rintro ⟨A', hswap⟩
  have hlen_eq : (groupStudentIndices I false).length = (groupStudentIndices I true).length := by
    rw [(length_groupStudentIndices I).1, (length_groupStudentIndices I).2, heq]
  -- For each side `srcG`, `A'` induces a 0-cost permutation of `swapSideHungarian`, forcing
  -- `swapSideOk = true`.
  have hside_ok : ∀ (srcG : Bool) (gSrc gDst : Fin 2),
      (∀ j : Fin I.n, I.group j = gSrc ↔ (ConcreteInstance.rawData I).1.2.getD j.1 false = srcG) →
      (∀ j : Fin I.n, I.group j = gDst ↔
        (ConcreteInstance.rawData I).1.2.getD j.1 false = !srcG) →
      (∀ k : Fin I.m, (A'.groupSchoolStudents gSrc k).card =
        ((I.toAllocation alloc hA).groupSchoolStudents gDst k).card) →
      swapSideOk I alloc srcG = true := by
    intro srcG gSrc gDst hSrc hDst hcard
    let inst := swapSideHungarian I alloc srcG
    have hnSrc : inst.n = (groupStudentIndices I srcG).length := by
      cases srcG <;> simp [inst, swapSideHungarian, hlen_eq]
    have hnDst : inst.n = (groupStudentIndices I (!srcG)).length := by
      cases srcG <;> simp [inst, swapSideHungarian, hlen_eq]
    let fSrc : Fin inst.n → Fin I.n := fun a ↦
      ⟨(groupStudentIndices I srcG).getD a.1 0, by
        have ha : a.1 < (groupStudentIndices I srcG).length := hnSrc ▸ a.2
        rw [List.getD_eq_getElem _ _ ha]
        exact (groupStudentIndices_mem_lt I srcG (List.getElem_mem ha)).1⟩
    let fDst : Fin inst.n → Fin I.n := fun b ↦
      ⟨(groupStudentIndices I (!srcG)).getD b.1 0, by
        have hb : b.1 < (groupStudentIndices I (!srcG)).length := hnDst ▸ b.2
        rw [List.getD_eq_getElem _ _ hb]
        exact (groupStudentIndices_mem_lt I (!srcG) (List.getElem_mem hb)).1⟩
    have hfSrc_inj : Function.Injective fSrc := by
      intro a₁ a₂ h
      have h1 : a₁.1 < (groupStudentIndices I srcG).length := hnSrc ▸ a₁.2
      have h2 : a₂.1 < (groupStudentIndices I srcG).length := hnSrc ▸ a₂.2
      have hval := congrArg Fin.val h
      simp only [fSrc, List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at hval
      have hinj := List.nodup_iff_injective_getElem.mp (groupStudentIndices_nodup I srcG)
      have hfin : (⟨a₁.1, h1⟩ : Fin (groupStudentIndices I srcG).length) = ⟨a₂.1, h2⟩ := hinj hval
      exact Fin.ext (Fin.mk.inj hfin)
    have hfDst_inj : Function.Injective fDst := by
      intro b₁ b₂ h
      have h1 : b₁.1 < (groupStudentIndices I (!srcG)).length := hnDst ▸ b₁.2
      have h2 : b₂.1 < (groupStudentIndices I (!srcG)).length := hnDst ▸ b₂.2
      have hval := congrArg Fin.val h
      simp only [fDst, List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at hval
      have hinj := List.nodup_iff_injective_getElem.mp (groupStudentIndices_nodup I (!srcG))
      have hfin : (⟨b₁.1, h1⟩ : Fin (groupStudentIndices I (!srcG)).length) = ⟨b₂.1, h2⟩ :=
        hinj hval
      exact Fin.ext (Fin.mk.inj hfin)
    have hfSrc_grp : ∀ a, I.group (fSrc a) = gSrc := fun a ↦ by
      rw [hSrc]
      have ha : a.1 < (groupStudentIndices I srcG).length := hnSrc ▸ a.2
      have hm := (groupStudentIndices_mem_lt I srcG (List.getElem_mem ha)).2
      dsimp only [fSrc]
      rw [List.getD_eq_getElem _ _ ha]
      exact hm
    have hfDst_grp : ∀ b, I.group (fDst b) = gDst := fun b ↦ by
      rw [hDst]
      have hb : b.1 < (groupStudentIndices I (!srcG)).length := hnDst ▸ b.2
      have hm := (groupStudentIndices_mem_lt I (!srcG) (List.getElem_mem hb)).2
      dsimp only [fDst]
      rw [List.getD_eq_getElem _ _ hb]
      exact hm
    have hfib : ∀ k : Fin I.m,
        (Finset.univ.filter fun a : Fin inst.n ↦ A' (fSrc a) = k).card =
        (Finset.univ.filter fun b : Fin inst.n ↦ I.toAllocation alloc hA (fDst b) = k).card := by
      intro k
      have h1 : (Finset.univ.filter fun a : Fin inst.n ↦ A' (fSrc a) = k).card =
          (A'.groupSchoolStudents gSrc k).card := by
        refine Finset.card_bij (fun a _ ↦ fSrc a) ?_ ?_ ?_
        · intro a ha
          exact Allocation.mem_groupSchoolStudents.mpr
            ⟨(Finset.mem_filter.mp ha).2,
              by rw [ConcreteInstance.toInstance_group]; exact hfSrc_grp a⟩
        · intro a₁ _ a₂ _ h; exact hfSrc_inj h
        · intro j hj
          rcases Allocation.mem_groupSchoolStudents.mp hj with ⟨hjk, hjg⟩
          rw [ConcreteInstance.toInstance_group] at hjg
          obtain ⟨hpos, hget⟩ :=
            groupStudentIndices_getElem_count_take I srcG j.1 j.2 ((hSrc j).mp hjg)
          let a : Fin inst.n :=
            ⟨((ConcreteInstance.rawData I).1.2.take j.1).count srcG, hnSrc.symm ▸ hpos⟩
          have hfa : fSrc a = j := Fin.ext (by
            dsimp [fSrc]; rw [List.getD_eq_getElem _ _ hpos]; exact hget)
          exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hfa.symm ▸ hjk⟩, hfa⟩
      have h2 :
          (Finset.univ.filter fun b : Fin inst.n ↦ I.toAllocation alloc hA (fDst b) = k).card =
          ((I.toAllocation alloc hA).groupSchoolStudents gDst k).card := by
        refine Finset.card_bij (fun b _ ↦ fDst b) ?_ ?_ ?_
        · intro b hb
          exact Allocation.mem_groupSchoolStudents.mpr
            ⟨(Finset.mem_filter.mp hb).2,
              by rw [ConcreteInstance.toInstance_group]; exact hfDst_grp b⟩
        · intro b₁ _ b₂ _ h; exact hfDst_inj h
        · intro j hj
          rcases Allocation.mem_groupSchoolStudents.mp hj with ⟨hjk, hjg⟩
          rw [ConcreteInstance.toInstance_group] at hjg
          obtain ⟨hpos, hget⟩ :=
            groupStudentIndices_getElem_count_take I (!srcG) j.1 j.2 ((hDst j).mp hjg)
          let b : Fin inst.n :=
            ⟨((ConcreteInstance.rawData I).1.2.take j.1).count (!srcG), hnDst.symm ▸ hpos⟩
          have hfb : fDst b = j := Fin.ext (by
            dsimp [fDst]; rw [List.getD_eq_getElem _ _ hpos]; exact hget)
          exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hfb.symm ▸ hjk⟩, hfb⟩
      rw [h1, h2, hcard k]
    obtain ⟨τ, hτ⟩ := exists_perm_of_amountPreserving (fun a ↦ A' (fSrc a))
      (fun b ↦ I.toAllocation alloc hA (fDst b)) hfib
    obtain ⟨σ, hσ_eq, hσ_min⟩ := perm_of_assignedCol inst
    have hτ_zero : ∑ a : Fin inst.n, inst.cost (a, τ a) = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hacc :
          ConcreteInstance.accessibleAt I (fSrc a).1 (alloc.getD (fDst (τ a)).1 0) = true := by
        have hschool : I.toAllocation alloc hA (fDst (τ a)) = A' (fSrc a) := (hτ a).symm
        have hval_eq : alloc.getD (fDst (τ a)).1 0 = (A' (fSrc a)).val := by
          rw [← ConcreteInstance.toAllocation_val I alloc hA (fDst (τ a)), hschool]
        rw [hval_eq, I.accessibleAt_eq (fSrc a) (A' (fSrc a))]
        have ha_acc := A'.accessible (fSrc a)
        rwa [ConcreteInstance.toInstance_accessible] at ha_acc
      change (if ConcreteInstance.accessibleAt I (fSrc a).1 (alloc.getD (fDst (τ a)).1 0) then 0
        else 1) = 0
      rw [hacc]
      rfl
    have hσ_nonneg : ∀ a : Fin inst.n, 0 ≤ inst.cost (a, σ a) := fun a ↦ by
      simp only [inst, swapSideHungarian]; split_ifs <;> omega
    have hσ_le := hσ_min τ
    rw [hτ_zero] at hσ_le
    have hσ_zero : ∀ a : Fin inst.n, inst.cost (a, σ a) = 0 := fun a ↦ by
      have hsum0 : ∑ x : Fin inst.n, inst.cost (x, σ x) = 0 :=
        le_antisymm hσ_le (Finset.sum_nonneg fun x _ ↦ hσ_nonneg x)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hσ_nonneg x).mp hsum0 a (Finset.mem_univ a)
    unfold swapSideOk
    rw [List.all_eq_true]
    intro a ha
    rw [List.mem_range] at ha
    let aF : Fin inst.n := ⟨a, ha⟩
    have hget : inst.assignment.getD a 0 = (σ aF).1 := by
      rw [List.getD_eq_getElem _ _ (by rw [Hungarian.Instance.length_assignment]; exact ha),
        inst.getElem_assignment aF, ← hσ_eq aF]
    have hc := hσ_zero aF
    dsimp only [inst, swapSideHungarian] at hc
    change ConcreteInstance.accessibleAt I ((groupStudentIndices I srcG).getD a 0)
      (alloc.getD ((groupStudentIndices I (!srcG)).getD (inst.assignment.getD a 0) 0) 0) = true
    rw [hget]
    split_ifs at hc with h
    · exact h
    · omega
  have hok0 := hside_ok false 0 1
    (fun j ↦ by rw [I.rawData_groups_getD j]; generalize I.group j = g; fin_cases g <;> decide)
    (fun j ↦ by rw [I.rawData_groups_getD j]; generalize I.group j = g; fin_cases g <;> decide)
    (fun k ↦ ((Allocation.isPerfectlySwapped_iff).mp hswap k).1)
  have hok1 := hside_ok true 1 0
    (fun j ↦ by rw [I.rawData_groups_getD j]; generalize I.group j = g; fin_cases g <;> decide)
    (fun j ↦ by rw [I.rawData_groups_getD j]; generalize I.group j = g; fin_cases g <;> decide)
    (fun k ↦ ((Allocation.isPerfectlySwapped_iff).mp hswap k).2)
  unfold findPerfectlySwappedList at hres
  simp only [hlen_eq, beq_self_eq_true, hok0, hok1, Bool.and_self, ↓reduceIte] at hres
  cases hres

private theorem polyTime_groupStudentIndices (isGroup1 : Bool) :
    ComputableInPolyTime (fun I : ConcreteInstance ↦ groupStudentIndices I isGroup1)
      ConcreteInstance.encInstance (encList encUnary) := by
  have hrange : ComputableInPolyTime (fun I : ConcreteInstance ↦ List.range I.n)
      ConcreteInstance.encInstance (encList encUnary) :=
    ComputableInPolyTime.unary_range' ConcreteInstance.polyTime_n
  have htest : ComputableInPolyTime
      (fun p : ConcreteInstance × ℕ ↦
        (ConcreteInstance.rawData p.1).1.2.getD p.2 false == isGroup1)
      (encPair ConcreteInstance.encInstance encUnary) encBool := by
    have hbit := ComputableInPolyTime.listGetDWithInput
      (ComputableInPolyTime.bitsToList.comp
        (ConcreteInstance.polyTime_groups.comp
          (ComputableInPolyTime.fst ConcreteInstance.encInstance encUnary)))
      (ComputableInPolyTime.snd ConcreteInstance.encInstance encUnary) false
    exact (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBool)
      fun b ↦ b == isGroup1).comp hbit
  exact ComputableInPolyTime.filterWithInput hrange htest

private def swapSideCell (srcGroup : Bool) (p : ConcreteInstance × List ℕ) (a b : ℕ) : ℕ :=
  let stu := (groupStudentIndices p.1 srcGroup).getD a 0
  let targetStu := (groupStudentIndices p.1 (!srcGroup)).getD b 0
  let school := p.2.getD targetStu 0
  Cslib.WordRAM.Signed.encode (if ConcreteInstance.accessibleAt p.1 stu school then 0 else 1)

private theorem polyTime_swapSideN (srcGroup : Bool) :
    ComputableInPolyTime
      (fun p : ConcreteInstance × List ℕ ↦ (swapSideHungarian p.1 p.2 srcGroup).n)
      (encPair ConcreteInstance.encInstance (encList encNat)) encUnary := by
  let encP := encPair ConcreteInstance.encInstance (encList encNat)
  have hI : ComputableInPolyTime (fun p : ConcreteInstance × List ℕ ↦ p.1)
      encP ConcreteInstance.encInstance :=
    ComputableInPolyTime.fst ConcreteInstance.encInstance (encList encNat)
  have hstuSrc : ComputableInPolyTime
      (fun p : ConcreteInstance × List ℕ ↦ groupStudentIndices p.1 srcGroup)
      encP (encList encUnary) := (polyTime_groupStudentIndices srcGroup).comp hI
  have hstuDst : ComputableInPolyTime
      (fun p : ConcreteInstance × List ℕ ↦ groupStudentIndices p.1 (!srcGroup))
      encP (encList encUnary) := (polyTime_groupStudentIndices (!srcGroup)).comp hI
  have hlenSrc : ComputableInPolyTime
      (fun p : ConcreteInstance × List ℕ ↦ (groupStudentIndices p.1 srcGroup).length)
      encP encUnary := (ComputableInPolyTime.length_list encUnary).comp hstuSrc
  have hlenDst : ComputableInPolyTime
      (fun p : ConcreteInstance × List ℕ ↦ (groupStudentIndices p.1 (!srcGroup)).length)
      encP encUnary := (ComputableInPolyTime.length_list encUnary).comp hstuDst
  exact ComputableInPolyTime.unary_min.comp (hlenSrc.prod hlenDst)

private theorem polyTime_swapSideCell (srcGroup : Bool) :
    ComputableInPolyTime
      (fun q : ((ConcreteInstance × List ℕ) × ℕ) × ℕ ↦ swapSideCell srcGroup q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair ConcreteInstance.encInstance (encList encNat)) encUnary) encUnary)
      encNat := by
  let encP := encPair ConcreteInstance.encInstance (encList encNat)
  have hI : ComputableInPolyTime (fun p : ConcreteInstance × List ℕ ↦ p.1)
      encP ConcreteInstance.encInstance :=
    ComputableInPolyTime.fst ConcreteInstance.encInstance (encList encNat)
  have hA : ComputableInPolyTime (fun p : ConcreteInstance × List ℕ ↦ p.2)
      encP (encList encNat) :=
    ComputableInPolyTime.snd ConcreteInstance.encInstance (encList encNat)
  have hstuSrc : ComputableInPolyTime
      (fun p : ConcreteInstance × List ℕ ↦ groupStudentIndices p.1 srcGroup)
      encP (encList encUnary) := (polyTime_groupStudentIndices srcGroup).comp hI
  have hstuDst : ComputableInPolyTime
      (fun p : ConcreteInstance × List ℕ ↦ groupStudentIndices p.1 (!srcGroup))
      encP (encList encUnary) := (polyTime_groupStudentIndices (!srcGroup)).comp hI
  have hp : ComputableInPolyTime (fun q : ((ConcreteInstance × List ℕ) × ℕ) × ℕ ↦ q.1.1)
      (encPair (encPair encP encUnary) encUnary) encP :=
    (ComputableInPolyTime.fst encP encUnary).comp
      (ComputableInPolyTime.fst (encPair encP encUnary) encUnary)
  have ha : ComputableInPolyTime (fun q : ((ConcreteInstance × List ℕ) × ℕ) × ℕ ↦ q.1.2)
      (encPair (encPair encP encUnary) encUnary) encUnary :=
    (ComputableInPolyTime.snd encP encUnary).comp
      (ComputableInPolyTime.fst (encPair encP encUnary) encUnary)
  have hb : ComputableInPolyTime (fun q : ((ConcreteInstance × List ℕ) × ℕ) × ℕ ↦ q.2)
      (encPair (encPair encP encUnary) encUnary) encUnary :=
    ComputableInPolyTime.snd (encPair encP encUnary) encUnary
  have hstu : ComputableInPolyTime
      (fun q : ((ConcreteInstance × List ℕ) × ℕ) × ℕ ↦
        (groupStudentIndices q.1.1.1 srcGroup).getD q.1.2 0)
      (encPair (encPair encP encUnary) encUnary) encUnary :=
    ComputableInPolyTime.listGetDWithInput (hstuSrc.comp hp) ha 0
  have htarget : ComputableInPolyTime
      (fun q : ((ConcreteInstance × List ℕ) × ℕ) × ℕ ↦
        (groupStudentIndices q.1.1.1 (!srcGroup)).getD q.2 0)
      (encPair (encPair encP encUnary) encUnary) encUnary :=
    ComputableInPolyTime.listGetDWithInput (hstuDst.comp hp) hb 0
  have hsch : ComputableInPolyTime
      (fun q : ((ConcreteInstance × List ℕ) × ℕ) × ℕ ↦
        q.1.1.2.getD ((groupStudentIndices q.1.1.1 (!srcGroup)).getD q.2 0) 0)
      (encPair (encPair encP encUnary) encUnary) encNat :=
    ComputableInPolyTime.listGetDWithInput (hA.comp hp) htarget 0
  have hacc : ComputableInPolyTime
      (fun q : ((ConcreteInstance × List ℕ) × ℕ) × ℕ ↦
        ConcreteInstance.accessibleAt q.1.1.1
          ((groupStudentIndices q.1.1.1 srcGroup).getD q.1.2 0)
          (q.1.1.2.getD ((groupStudentIndices q.1.1.1 (!srcGroup)).getD q.2 0) 0))
      (encPair (encPair encP encUnary) encUnary) encBool :=
    ConcreteInstance.polyTime_accessibleAt.comp (((hI.comp hp).prod hstu).prod hsch)
  exact computableInPolyTime_signedEncode.comp
    (hacc.ite (ComputableInPolyTime.const (0 : ℤ)) (ComputableInPolyTime.const (1 : ℤ)))

private theorem swapSideHungarian_encode_eq (srcGroup : Bool) :
    (fun p : ConcreteInstance × List ℕ ↦ (swapSideHungarian p.1 p.2 srcGroup).encode) =
      fun p ↦ (swapSideHungarian p.1 p.2 srcGroup).n ::
        (List.range (swapSideHungarian p.1 p.2 srcGroup).n).flatMap fun a ↦
          (List.range (swapSideHungarian p.1 p.2 srcGroup).n).map fun b ↦
            swapSideCell srcGroup p a b := by
  funext p
  unfold Hungarian.Instance.encode
  congr 1
  have hcell_eq :
      ((List.finRange (swapSideHungarian p.1 p.2 srcGroup).n).flatMap fun a ↦
        (List.finRange (swapSideHungarian p.1 p.2 srcGroup).n).map fun b ↦
          Cslib.WordRAM.Signed.encode ((swapSideHungarian p.1 p.2 srcGroup).cost (a, b))) =
      (List.finRange (swapSideHungarian p.1 p.2 srcGroup).n).flatMap fun a ↦
        (List.finRange (swapSideHungarian p.1 p.2 srcGroup).n).map fun b ↦
          swapSideCell srcGroup p a.1 b.1 :=
    List.flatMap_congr fun _ _ ↦ List.map_congr_left fun _ _ ↦ rfl
  exact hcell_eq.trans
    (flatMap_finRange_eq_range (swapSideHungarian p.1 p.2 srcGroup).n (swapSideCell srcGroup p))

private theorem polyTime_squareEncode {α : Type} {encIn : α ↪ List Bool}
    (nFun : α → ℕ) (cell : α → ℕ → ℕ → ℕ)
    (hn : ComputableInPolyTime nFun encIn encUnary)
    (hcell : ComputableInPolyTime (fun q : (α × ℕ) × ℕ ↦ cell q.1.1 q.1.2 q.2)
      (encPair (encPair encIn encUnary) encUnary) encNat) :
    ComputableInPolyTime
      (fun a ↦ nFun a :: (List.range (nFun a)).flatMap fun i ↦
        (List.range (nFun a)).map fun j ↦ cell a i j)
      encIn (encList encNat) := by
  have hrange : ComputableInPolyTime (fun a ↦ List.range (nFun a)) encIn (encList encUnary) :=
    ComputableInPolyTime.unary_range' hn
  have hinner : ComputableInPolyTime
      (fun r : α × ℕ ↦ (List.range (nFun r.1)).map fun j ↦ cell r.1 r.2 j)
      (encPair encIn encUnary) (encList encNat) :=
    ComputableInPolyTime.mapWithInput (hrange.comp (ComputableInPolyTime.fst encIn encUnary)) hcell
  have hflat : ComputableInPolyTime
      (fun a ↦ (List.range (nFun a)).flatMap fun i ↦ (List.range (nFun a)).map fun j ↦ cell a i j)
      encIn (encList encNat) :=
    ComputableInPolyTime.flatMapWithInput
      (f := fun a i ↦ (List.range (nFun a)).map fun j ↦ cell a i j) hrange hinner
  have hnBin : ComputableInPolyTime nFun encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp hn
  exact (ComputableInPolyTime.cons encNat).comp' (hnBin.prod hflat)

private theorem polyTime_swapSideHungarian_encode (srcGroup : Bool) :
    ComputableInPolyTime
      (fun p : ConcreteInstance × List ℕ ↦ (swapSideHungarian p.1 p.2 srcGroup).encode)
      (encPair ConcreteInstance.encInstance (encList encNat)) (encList encNat) := by
  rw [swapSideHungarian_encode_eq srcGroup]
  exact polyTime_squareEncode
    (fun p : ConcreteInstance × List ℕ ↦ (swapSideHungarian p.1 p.2 srcGroup).n)
    (swapSideCell srcGroup)
    (polyTime_swapSideN srcGroup) (polyTime_swapSideCell srcGroup)

private theorem polyTime_swapSideHungarian_assignment (srcGroup : Bool) :
    ComputableInPolyTime
      (fun p : ConcreteInstance × List ℕ ↦ (swapSideHungarian p.1 p.2 srcGroup).assignment)
      (encPair ConcreteInstance.encInstance (encList encNat)) (encList encNat) := by
  let encP := encPair ConcreteInstance.encInstance (encList encNat)
  have henc := polyTime_swapSideHungarian_encode srcGroup
  have hside_le : ∀ p : ConcreteInstance × List ℕ,
      (swapSideHungarian p.1 p.2 srcGroup).n ≤ (encP p).length := fun p ↦ by
    have h1 : (swapSideHungarian p.1 p.2 srcGroup).n ≤ (groupStudentIndices p.1 srcGroup).length :=
      Nat.min_le_left _ _
    have h2 : (groupStudentIndices p.1 srcGroup).length ≤ p.1.n := by
      unfold groupStudentIndices
      exact (List.length_filter_le _ _).trans_eq (List.length_range)
    have h3 : p.1.n ≤ (ConcreteInstance.encInstance p.1).length := p.1.n_le_length_encInstance
    have h4 : (ConcreteInstance.encInstance p.1).length ≤ (encP p).length :=
      length_le_encPair_left _ _ p
    omega
  refine computableInPolyTime_hungarian_assignment (encIn := encP)
    (fun p ↦ swapSideHungarian p.1 p.2 srcGroup)
    henc (PolyBounded.of_forall_le 1 1 fun p ↦ by
      have := hside_le p; simp only [one_mul, pow_one]; omega) ⟨2, 8, fun p ↦ ?_⟩
  set L := (encP p).length
  have hnL : (swapSideHungarian p.1 p.2 srcGroup).n ≤ L := hside_le p
  have hmag : (swapSideHungarian p.1 p.2 srcGroup).maxMag ≤ 1 := by
    unfold Hungarian.Instance.maxMag
    refine Finset.sup_le fun q _ ↦ ?_
    simp only [swapSideHungarian]
    split_ifs <;> decide
  have hL2 : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
  have h2pow : (2 ^ L) ^ 2 = 2 ^ (2 * L) := by rw [← pow_mul, Nat.mul_comm]
  have h1pow : 2 ^ L ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hbig : 2 ^ (2 * L + 8) = 256 * 2 ^ (2 * L) := by rw [pow_add, Nat.mul_comm]; norm_num
  unfold Hungarian.Instance.wordBound
  rw [hbig]
  have hsq : (swapSideHungarian p.1 p.2 srcGroup).n * (swapSideHungarian p.1 p.2 srcGroup).n ≤
      2 ^ (2 * L) := by
    rw [← h2pow, sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have hpos : 1 ≤ 2 ^ (2 * L) := Nat.one_le_two_pow
  nlinarith

/-- Polynomial-time certificate for `findPerfectlySwappedList` (`main.tex:224-227`). -/
theorem polyTime_findPerfectlySwappedList :
    ComputableInPolyTime findPerfectlySwappedList
      (encPair ConcreteInstance.encInstance (encList encNat)) (encOption (encList encNat)) := by
  let encP := encPair ConcreteInstance.encInstance (encList encNat)
  have hI : ComputableInPolyTime (fun p : ConcreteInstance × List ℕ ↦ p.1)
      encP ConcreteInstance.encInstance :=
    ComputableInPolyTime.fst ConcreteInstance.encInstance (encList encNat)
  have hA : ComputableInPolyTime (fun p : ConcreteInstance × List ℕ ↦ p.2)
      encP (encList encNat) :=
    ComputableInPolyTime.snd ConcreteInstance.encInstance (encList encNat)
  have hstu0 := (polyTime_groupStudentIndices false).comp hI
  have hstu1 := (polyTime_groupStudentIndices true).comp hI
  have hass0 := polyTime_swapSideHungarian_assignment false
  have hass1 := polyTime_swapSideHungarian_assignment true
  have hok : ∀ srcGroup : Bool,
      ComputableInPolyTime (fun p : ConcreteInstance × List ℕ ↦ swapSideOk p.1 p.2 srcGroup)
        encP encBool := fun srcGroup ↦ by
    have hstuS := (polyTime_groupStudentIndices srcGroup).comp hI
    have hstuD := (polyTime_groupStudentIndices (!srcGroup)).comp hI
    have hassS := polyTime_swapSideHungarian_assignment srcGroup
    have hlenS := (ComputableInPolyTime.length_list encUnary).comp hstuS
    have hlenD := (ComputableInPolyTime.length_list encUnary).comp hstuD
    have hsideN := ComputableInPolyTime.unary_min.comp (hlenS.prod hlenD)
    have hrange := ComputableInPolyTime.unary_range' hsideN
    have htest : ComputableInPolyTime
        (fun q : (ConcreteInstance × List ℕ) × ℕ ↦
          let stu := (groupStudentIndices q.1.1 srcGroup).getD q.2 0
          let b := (swapSideHungarian q.1.1 q.1.2 srcGroup).assignment.getD q.2 0
          let targetStu := (groupStudentIndices q.1.1 (!srcGroup)).getD b 0
          let school := q.1.2.getD targetStu 0
          ConcreteInstance.accessibleAt q.1.1 stu school)
        (encPair encP encUnary) encBool := by
      have hp := ComputableInPolyTime.fst encP encUnary
      have ha := ComputableInPolyTime.snd encP encUnary
      have hstu := ComputableInPolyTime.listGetDWithInput (hstuS.comp hp) ha 0
      have hb := ComputableInPolyTime.listGetDWithInput (hassS.comp hp) ha 0
      have htarget := ComputableInPolyTime.listGetD_binary (encA := encUnary)
        (encL := encList encUnary) 0 (hstuD.comp hp) hb
      have hsch := ComputableInPolyTime.listGetDWithInput (hA.comp hp) htarget 0
      exact ConcreteInstance.polyTime_accessibleAt.comp (((hI.comp hp).prod hstu).prod hsch)
    exact ComputableInPolyTime.allWithInput hrange htest
  have hcond : ComputableInPolyTime
      (fun p : ConcreteInstance × List ℕ ↦
        (groupStudentIndices p.1 false).length == (groupStudentIndices p.1 true).length &&
          swapSideOk p.1 p.2 false && swapSideOk p.1 p.2 true)
      encP encBool := by
    have heqL := ComputableInPolyTime.unary_beq
      ((ComputableInPolyTime.length_list encUnary).comp hstu0)
      ((ComputableInPolyTime.length_list encUnary).comp hstu1)
    have hand := ComputableInPolyTime.of_finite (encIn := encPair encBool encBool)
      (encOut := encBool) fun q : Bool × Bool ↦ q.1 && q.2
    exact hand.comp ((hand.comp (heqL.prod (hok false))).prod (hok true))
  have hbuild : ComputableInPolyTime
      (fun p : ConcreteInstance × List ℕ ↦
        (List.range p.1.n).map fun j ↦
          if (ConcreteInstance.rawData p.1).1.2.getD j false then
            let pos := ((ConcreteInstance.rawData p.1).1.2.take j).count true
            p.2.getD ((groupStudentIndices p.1 false).getD
              ((swapSideHungarian p.1 p.2 true).assignment.getD pos 0) 0) 0
          else
            let pos := ((ConcreteInstance.rawData p.1).1.2.take j).count false
            p.2.getD ((groupStudentIndices p.1 true).getD
              ((swapSideHungarian p.1 p.2 false).assignment.getD pos 0) 0) 0)
      encP (encList encNat) := by
    have hrange := ComputableInPolyTime.unary_range' (ConcreteInstance.polyTime_n.comp hI)
    have hstep : ComputableInPolyTime
        (fun q : (ConcreteInstance × List ℕ) × ℕ ↦
          if (ConcreteInstance.rawData q.1.1).1.2.getD q.2 false then
            let pos := ((ConcreteInstance.rawData q.1.1).1.2.take q.2).count true
            q.1.2.getD ((groupStudentIndices q.1.1 false).getD
              ((swapSideHungarian q.1.1 q.1.2 true).assignment.getD pos 0) 0) 0
          else
            let pos := ((ConcreteInstance.rawData q.1.1).1.2.take q.2).count false
            q.1.2.getD ((groupStudentIndices q.1.1 true).getD
              ((swapSideHungarian q.1.1 q.1.2 false).assignment.getD pos 0) 0) 0)
        (encPair encP encUnary) encNat := by
      have hp := ComputableInPolyTime.fst encP encUnary
      have hj := ComputableInPolyTime.snd encP encUnary
      have hgrps := (ConcreteInstance.polyTime_groups.comp hI).comp hp
      have hbit := ComputableInPolyTime.listGetDWithInput
        (ComputableInPolyTime.bitsToList.comp hgrps) hj false
      have htake := ComputableInPolyTime.bitsTakeWithInput hgrps hj
      have hpos1 : ComputableInPolyTime
          (fun q : (ConcreteInstance × List ℕ) × ℕ ↦
            ((ConcreteInstance.rawData q.1.1).1.2.take q.2).count true)
          (encPair encP encUnary) encUnary :=
        ComputableInPolyTime.bitsCountWithInput htake (ComputableInPolyTime.const true)
      have hpos0 : ComputableInPolyTime
          (fun q : (ConcreteInstance × List ℕ) × ℕ ↦
            ((ConcreteInstance.rawData q.1.1).1.2.take q.2).count false)
          (encPair encP encUnary) encUnary :=
        ComputableInPolyTime.bitsCountWithInput htake (ComputableInPolyTime.const false)
      have hb1 := ComputableInPolyTime.listGetDWithInput (hass1.comp hp) hpos1 0
      have ht1 := ComputableInPolyTime.listGetD_binary (encA := encUnary)
        (encL := encList encUnary) 0 (hstu0.comp hp) hb1
      have hs1 := ComputableInPolyTime.listGetDWithInput (hA.comp hp) ht1 0
      have hb0 := ComputableInPolyTime.listGetDWithInput (hass0.comp hp) hpos0 0
      have ht0 := ComputableInPolyTime.listGetD_binary (encA := encUnary)
        (encL := encList encUnary) 0 (hstu1.comp hp) hb0
      have hs0 := ComputableInPolyTime.listGetDWithInput (hA.comp hp) ht0 0
      exact hbit.ite hs1 hs0
    exact ComputableInPolyTime.mapWithInput hrange hstep
  exact hcond.ite ((ComputableInPolyTime.optionSome (encList encNat)).comp hbuild)
    (ComputableInPolyTime.const none)

end Papers.arxiv_2603_19701
