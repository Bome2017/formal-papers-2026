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

public import Papers.arxiv_2603_19701.Defs
public import CslibFrontier.Algorithms.WordRAM.Hungarian.Instance
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial
import CslibFrontier.Algorithms.Lean.MaxFlow.Hungarian
import CslibFrontier.Algorithms.WordRAM.Hungarian.Programs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListBinaryLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.WordRAM.Native
import CslibFrontier.Computability.WordRAM.Turing.ListOutput
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Papers.arxiv_2603_19701.EasyAndSwapped

/-!
# Concrete Instances, Binary Encoding, and Polynomial-Time Matching Subroutines

Defines concrete finite integer-valued two-group school redistricting instances
(`ConcreteInstance`), their canonical binary bit-string encoding (`encInstance`), a reusable
Word-RAM-to-multi-tape-Turing-machine polynomial-time bridge for the Hungarian method
(`Cslib.Algorithms.WordRAM.Hungarian.assignmentProgram`), and polynomial-time implementations
with full correctness proofs for:

* Lemma 1 (`lem:a`, `main.tex:154-187`): `solveUnequalList`, computing a utility-maximizing
  amount-preserving allocation for the smaller group via the Hungarian method.
-/

public section

namespace Papers.arxiv_2603_19701

open Turing.MultiTapeTM
open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.WordRAM

/-! ### Concrete two-group instances and canonical binary encoding -/

/-- A concrete finite two-group school redistricting instance with integer school values
`value : Fin m → ℤ` and decidable bipartite accessibility `accessible : Fin n → Fin m → Bool`. -/
@[ext]
structure ConcreteInstance where
  /-- Number of students `n`. -/
  n : ℕ
  /-- Number of schools `m`. -/
  m : ℕ
  /-- Group membership `g(j) ∈ Fin 2` of each student `j`. -/
  group : Fin n → Fin 2
  /-- Common integer value `v_k` of each school `k`. -/
  value : Fin m → ℤ
  /-- Bipartite accessibility graph between students and schools. -/
  accessible : Fin n → Fin m → Bool
  /-- Initial allocation `B : Fin n → Fin m`. -/
  initial : Fin n → Fin m
  /-- Feasibility of the initial allocation. -/
  initial_accessible : ∀ j : Fin n, accessible j (initial j) = true

namespace ConcreteInstance

/-- Underlying `SchoolRedistrictingInstance` on `Fin I.n`, `Fin I.m`, `Fin 2`, `ℤ`. -/
def toInstance (I : ConcreteInstance) :
    SchoolRedistrictingInstance (Fin I.n) (Fin I.m) (Fin 2) ℤ where
  group := I.group
  value := I.value
  accessible j k := I.accessible j k = true
  initial := I.initial
  initial_accessible := I.initial_accessible

theorem toInstance_group (I : ConcreteInstance) (j : Fin I.n) :
    I.toInstance.group j = I.group j := by rfl

theorem toInstance_value (I : ConcreteInstance) (k : Fin I.m) :
    I.toInstance.value k = I.value k := by rfl

theorem toInstance_accessible (I : ConcreteInstance) (j : Fin I.n) (k : Fin I.m) :
    I.toInstance.accessible j k ↔ I.accessible j k = true := by rfl

theorem toInstance_initial (I : ConcreteInstance) (j : Fin I.n) :
    I.toInstance.initial j = I.initial j := by rfl

/-- Raw list representation `(values, groups, adjMatrix, initial)` used to define the canonical
binary encoding `encInstance`. -/
def rawData (I : ConcreteInstance) :
    (List ℤ × List Bool) × (List (List Bool) × List ℕ) :=
  (((List.finRange I.m).map I.value,
    (List.finRange I.n).map fun j ↦ decide (I.group j = 1)),
   ((List.finRange I.n).map fun j ↦ (List.finRange I.m).map fun k ↦ I.accessible j k,
    (List.finRange I.n).map fun j ↦ (I.initial j).val))

theorem rawData_injective : Function.Injective rawData := by
  intro I₁ I₂ h
  simp only [rawData, Prod.mk.injEq] at h
  rcases h with ⟨⟨hval, hgrp⟩, ⟨hadj, hinit⟩⟩
  have hm : I₁.m = I₂.m := by
    have := congrArg List.length hval
    simpa using this
  have hn : I₁.n = I₂.n := by
    have := congrArg List.length hgrp
    simpa using this
  cases I₁ with
  | mk n₁ m₁ g₁ v₁ a₁ b₁ hb₁ =>
    cases I₂ with
    | mk n₂ m₂ g₂ v₂ a₂ b₂ hb₂ =>
      dsimp only at hn hm hval hgrp hadj hinit
      subst hn; subst hm
      have hv : v₁ = v₂ := by
        funext k
        have := congrArg (fun l ↦ l.getD k.1 0) hval
        simpa using this
      have hg : g₁ = g₂ := by
        funext j
        have hdj := congrArg (fun l ↦ l.getD j.1 false) hgrp
        simp only [List.getD_eq_getElem _ _ (by simp : j.1 < ((List.finRange n₁).map _).length),
          List.getElem_map, List.getElem_finRange] at hdj
        have hlt1 := (g₁ j).2
        have hlt2 := (g₂ j).2
        have hiff : g₁ j = 1 ↔ g₂ j = 1 := by simpa [decide_eq_decide] using hdj
        apply Fin.ext
        by_cases h1 : g₁ j = 1
        · have h2 : g₂ j = 1 := hiff.mp h1
          rw [h1, h2]
        · have h2 : g₂ j ≠ 1 := fun h2 ↦ h1 (hiff.mpr h2)
          have hv1 : (g₁ j).val ≠ 1 := fun hv ↦ h1 (Fin.ext hv)
          have hv2 : (g₂ j).val ≠ 1 := fun hv ↦ h2 (Fin.ext hv)
          omega
      have ha : a₁ = a₂ := by
        funext j k
        have hrow := congrArg (fun l ↦ l.getD j.1 []) hadj
        simp only [List.getD_eq_getElem _ _ (by simp : j.1 < ((List.finRange n₁).map _).length),
          List.getElem_map, List.getElem_finRange] at hrow
        have hcell := congrArg (fun l ↦ l.getD k.1 false) hrow
        simpa using hcell
      have hb : b₁ = b₂ := by
        funext j
        have hdj := congrArg (fun l ↦ l.getD j.1 0) hinit
        simp only [List.getD_eq_getElem _ _ (by simp : j.1 < ((List.finRange n₁).map _).length),
          List.getElem_map, List.getElem_finRange] at hdj
        exact Fin.ext hdj
      subst hv; subst hg; subst ha; subst hb
      rfl

/-- Canonical binary encoding of a `ConcreteInstance` as a bit string:
binary signed integer school values (`encList encIntBin`), student group bits (`encBits`),
the `n × m` bipartite accessibility matrix (`encList encBits`), and the initial allocation in
binary (`encList encNat`). -/
def encInstance : ConcreteInstance ↪ List Bool :=
  (⟨rawData, rawData_injective⟩ : ConcreteInstance ↪ _).trans
    (encPair (encPair (encList encIntBin) encBits) (encPair (encList encBits) (encList encNat)))

theorem rawData_values_length (I : ConcreteInstance) : (rawData I).1.1.length = I.m := by
  simp [rawData]

theorem rawData_groups_length (I : ConcreteInstance) : (rawData I).1.2.length = I.n := by
  simp [rawData]

theorem rawData_adj_length (I : ConcreteInstance) : (rawData I).2.1.length = I.n := by
  simp [rawData]

theorem rawData_initial_length (I : ConcreteInstance) : (rawData I).2.2.length = I.n := by
  simp [rawData]

theorem rawData_values_getD (I : ConcreteInstance) (k : Fin I.m) :
    (rawData I).1.1.getD k.1 0 = I.value k := by
  simp [rawData]

theorem rawData_groups_getD (I : ConcreteInstance) (j : Fin I.n) :
    (rawData I).1.2.getD j.1 false = decide (I.group j = 1) := by
  simp [rawData]

theorem rawData_adj_getD (I : ConcreteInstance) (j : Fin I.n) (k : Fin I.m) :
    ((rawData I).2.1.getD j.1 []).getD k.1 false = I.accessible j k := by
  simp [rawData]

theorem rawData_initial_getD (I : ConcreteInstance) (j : Fin I.n) :
    (rawData I).2.2.getD j.1 0 = (I.initial j).val := by
  simp [rawData]

theorem n_le_length_encInstance (I : ConcreteInstance) : I.n ≤ (encInstance I).length := by
  have h1 : ((rawData I).1.2).length ≤
      (encPair (encList encIntBin) encBits (rawData I).1).length := by
    have h := length_le_encPair_right (encList encIntBin) encBits (rawData I).1
    simpa only [encBits_apply] using h
  have h2 : (encPair (encList encIntBin) encBits (rawData I).1).length ≤ (encInstance I).length :=
    length_le_encPair_left _ _ (rawData I)
  rw [rawData_groups_length] at h1
  exact h1.trans h2

theorem m_le_length_encInstance (I : ConcreteInstance) : I.m ≤ (encInstance I).length := by
  have h1 : ((rawData I).1.1).length ≤ (encList encIntBin (rawData I).1.1).length :=
    SizedListEncoding.length_le (encA := encIntBin) (encL := encList encIntBin) _
  have h2 : (encList encIntBin (rawData I).1.1).length ≤
      (encPair (encList encIntBin) encBits (rawData I).1).length :=
    length_le_encPair_left (encList encIntBin) encBits (rawData I).1
  have h3 : (encPair (encList encIntBin) encBits (rawData I).1).length ≤ (encInstance I).length :=
    length_le_encPair_left _ _ (rawData I)
  rw [rawData_values_length] at h1
  exact (h1.trans h2).trans h3

theorem size_value_le_length_encInstance (I : ConcreteInstance) (k : Fin I.m) :
    (I.value k).natAbs.size ≤ (encInstance I).length := by
  have hmem : I.value k ∈ (rawData I).1.1 := by
    simp only [rawData, List.mem_map]
    exact ⟨k, List.mem_finRange k, rfl⟩
  have h1 : (encIntBin (I.value k)).length ≤ (encList encIntBin (rawData I).1.1).length :=
    SizedListEncoding.length_elem_le (encA := encIntBin) (encL := encList encIntBin) _ _ hmem
  have h2 : (encList encIntBin (rawData I).1.1).length ≤
      (encPair (encList encIntBin) encBits (rawData I).1).length :=
    length_le_encPair_left (encList encIntBin) encBits (rawData I).1
  have h3 : (encPair (encList encIntBin) encBits (rawData I).1).length ≤ (encInstance I).length :=
    length_le_encPair_left _ _ (rawData I)
  rw [length_encIntBin] at h1
  omega

/-- Validity predicate for a `List ℕ` representing a feasible allocation `Fin I.n → Fin I.m`. -/
def IsValidAllocList (I : ConcreteInstance) (alloc : List ℕ) : Prop :=
  alloc.length = I.n ∧
    ∀ j : Fin I.n, ∃ hlt : alloc.getD j.1 0 < I.m, I.accessible j ⟨alloc.getD j.1 0, hlt⟩ = true

theorem isValidAllocList_iff (I : ConcreteInstance) (alloc : List ℕ) :
    I.IsValidAllocList alloc ↔
      alloc.length = I.n ∧
        ∀ j : Fin I.n,
          ∃ hlt : alloc.getD j.1 0 < I.m, I.accessible j ⟨alloc.getD j.1 0, hlt⟩ = true := by
  rfl

/-- Decode a valid allocation list `alloc : List ℕ` into an `Allocation I.toInstance`. -/
def toAllocation (I : ConcreteInstance) (alloc : List ℕ) (h : I.IsValidAllocList alloc) :
    Allocation I.toInstance where
  toFun j := ⟨alloc.getD j.1 0, (h.2 j).choose⟩
  accessible j := (h.2 j).choose_spec

theorem toAllocation_val (I : ConcreteInstance) (alloc : List ℕ) (h : I.IsValidAllocList alloc)
    (j : Fin I.n) : (I.toAllocation alloc h j).val = alloc.getD j.1 0 := by
  rfl

/-- Encode an `Allocation I.toInstance` as its `I.n`-element list of school indices. -/
def allocToList (I : ConcreteInstance) (A : Allocation I.toInstance) : List ℕ :=
  (List.finRange I.n).map fun j ↦ (A j).val

theorem allocToList_length (I : ConcreteInstance) (A : Allocation I.toInstance) :
    (I.allocToList A).length = I.n := by
  simp [allocToList]

theorem allocToList_getD (I : ConcreteInstance) (A : Allocation I.toInstance) (j : Fin I.n) :
    (I.allocToList A).getD j.1 0 = (A j).val := by
  simp [allocToList]

theorem isValidAllocList_allocToList (I : ConcreteInstance) (A : Allocation I.toInstance) :
    I.IsValidAllocList (I.allocToList A) := by
  refine ⟨I.allocToList_length A, fun j ↦ ?_⟩
  rw [I.allocToList_getD A j]
  exact ⟨(A j).2, A.accessible j⟩

theorem toAllocation_allocToList (I : ConcreteInstance) (A : Allocation I.toInstance) :
    I.toAllocation (I.allocToList A) (I.isValidAllocList_allocToList A) = A := by
  apply DFunLike.ext
  intro j
  apply Fin.ext
  rw [toAllocation_val, allocToList_getD]

theorem allocToList_toAllocation (I : ConcreteInstance) (alloc : List ℕ)
    (h : I.IsValidAllocList alloc) :
    I.allocToList (I.toAllocation alloc h) = alloc := by
  apply List.ext_getElem
  · rw [I.allocToList_length, h.1]
  · intro i hi1 hi2
    simp only [allocToList, List.getElem_map, List.getElem_finRange, toAllocation_val, Fin.val_cast]
    exact List.getD_eq_getElem _ _ hi2

theorem isValidAllocList_initial (I : ConcreteInstance) :
    I.IsValidAllocList (rawData I).2.2 := by
  refine ⟨I.rawData_initial_length, fun j ↦ ?_⟩
  rw [I.rawData_initial_getD j]
  exact ⟨(I.initial j).2, I.initial_accessible j⟩

theorem toAllocation_initial (I : ConcreteInstance) :
    I.toAllocation (rawData I).2.2 I.isValidAllocList_initial = I.toInstance.initialAllocation := by
  apply DFunLike.ext
  intro j
  apply Fin.ext
  rw [toAllocation_val, rawData_initial_getD, SchoolRedistrictingInstance.initialAllocation_apply,
    toInstance_initial]

/-! ### Polynomial-time projections on `encInstance` -/

/-- Product encoding of the raw 4-tuple representation of `ConcreteInstance`. -/
abbrev encRawData :
    ((List ℤ × List Bool) × (List (List Bool) × List ℕ)) ↪ List Bool :=
  encPair (encPair (encList encIntBin) encBits) (encPair (encList encBits) (encList encNat))

theorem polyTime_rawData :
    ComputableInPolyTime rawData encInstance encRawData :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

theorem polyTime_values :
    ComputableInPolyTime (fun I : ConcreteInstance ↦ (rawData I).1.1)
      encInstance (encList encIntBin) :=
  (ComputableInPolyTime.fst (encList encIntBin) encBits).comp
    ((ComputableInPolyTime.fst (encPair (encList encIntBin) encBits)
      (encPair (encList encBits) (encList encNat))).comp polyTime_rawData)

theorem polyTime_groups :
    ComputableInPolyTime (fun I : ConcreteInstance ↦ (rawData I).1.2)
      encInstance encBits :=
  (ComputableInPolyTime.snd (encList encIntBin) encBits).comp
    ((ComputableInPolyTime.fst (encPair (encList encIntBin) encBits)
      (encPair (encList encBits) (encList encNat))).comp polyTime_rawData)

theorem polyTime_adj :
    ComputableInPolyTime (fun I : ConcreteInstance ↦ (rawData I).2.1)
      encInstance (encList encBits) :=
  (ComputableInPolyTime.fst (encList encBits) (encList encNat)).comp
    ((ComputableInPolyTime.snd (encPair (encList encIntBin) encBits)
      (encPair (encList encBits) (encList encNat))).comp polyTime_rawData)

theorem polyTime_initial :
    ComputableInPolyTime (fun I : ConcreteInstance ↦ (rawData I).2.2)
      encInstance (encList encNat) :=
  (ComputableInPolyTime.snd (encList encBits) (encList encNat)).comp
    ((ComputableInPolyTime.snd (encPair (encList encIntBin) encBits)
      (encPair (encList encBits) (encList encNat))).comp polyTime_rawData)

theorem polyTime_n : ComputableInPolyTime ConcreteInstance.n encInstance encUnary := by
  have heq : ConcreteInstance.n = fun I ↦ (rawData I).1.2.length :=
    funext fun I ↦ (I.rawData_groups_length).symm
  rw [heq]
  exact ComputableInPolyTime.length_bits.comp polyTime_groups

theorem polyTime_m : ComputableInPolyTime ConcreteInstance.m encInstance encUnary := by
  have heq : ConcreteInstance.m = fun I ↦ (rawData I).1.1.length :=
    funext fun I ↦ (I.rawData_values_length).symm
  rw [heq]
  exact (ComputableInPolyTime.length_list encIntBin).comp polyTime_values

/-- Polynomial-time lookup of `accessible j k` for unary student `j` and binary school `k`. -/
def accessibleAt (I : ConcreteInstance) (j k : ℕ) : Bool :=
  ((rawData I).2.1.getD j []).getD k false

theorem accessibleAt_eq (I : ConcreteInstance) (j : Fin I.n) (k : Fin I.m) :
    accessibleAt I j.1 k.1 = I.accessible j k :=
  I.rawData_adj_getD j k

theorem polyTime_accessibleAt :
    ComputableInPolyTime (fun p : (ConcreteInstance × ℕ) × ℕ ↦ accessibleAt p.1.1 p.1.2 p.2)
      (encPair (encPair encInstance encUnary) encNat) encBool := by
  have hI : ComputableInPolyTime (fun p : (ConcreteInstance × ℕ) × ℕ ↦ p.1.1)
      (encPair (encPair encInstance encUnary) encNat) encInstance :=
    (ComputableInPolyTime.fst encInstance encUnary).comp
      (ComputableInPolyTime.fst (encPair encInstance encUnary) encNat)
  have hj : ComputableInPolyTime (fun p : (ConcreteInstance × ℕ) × ℕ ↦ p.1.2)
      (encPair (encPair encInstance encUnary) encNat) encUnary :=
    (ComputableInPolyTime.snd encInstance encUnary).comp
      (ComputableInPolyTime.fst (encPair encInstance encUnary) encNat)
  have hk : ComputableInPolyTime (fun p : (ConcreteInstance × ℕ) × ℕ ↦ p.2)
      (encPair (encPair encInstance encUnary) encNat) encNat :=
    ComputableInPolyTime.snd (encPair encInstance encUnary) encNat
  have hrow : ComputableInPolyTime (fun p : (ConcreteInstance × ℕ) × ℕ ↦
      (rawData p.1.1).2.1.getD p.1.2 [])
      (encPair (encPair encInstance encUnary) encNat) (encList encBool) :=
    ComputableInPolyTime.bitsToList.comp
      (ComputableInPolyTime.listGetDWithInput (polyTime_adj.comp hI) hj [])
  exact ComputableInPolyTime.listGetD_binary (encA := encBool) (encL := encList encBool)
    false hrow hk

end ConcreteInstance

/-! ### Reusable Word-RAM-to-Turing polynomial-time bridge for the Hungarian method -/

/-- `Cslib.WordRAM.Signed.encode` is computable in polynomial time from binary integers `encIntBin`
to binary naturals `encNat`. -/
theorem computableInPolyTime_signedEncode :
    ComputableInPolyTime Cslib.WordRAM.Signed.encode encIntBin encNat := by
  have h1 : ComputableInPolyTime
      (fun z : ℤ ↦ z.natAbs + z.natAbs + (if decide (z < 0) then 1 else 0))
      encIntBin encNat := by
    have hnat : ComputableInPolyTime Int.natAbs encIntBin encNat :=
      ComputableInPolyTime.intBin_natAbs
    have hneg : ComputableInPolyTime (fun z : ℤ ↦ decide (z < 0)) encIntBin encBool :=
      ComputableInPolyTime.intBin_isNeg
    have hbit : ComputableInPolyTime (fun z : ℤ ↦ if decide (z < 0) then (1 : ℕ) else 0)
        encIntBin encNat :=
      hneg.ite (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0)
    exact (hnat.binary_add' hnat).binary_add' hbit
  convert h1 using 1
  funext z
  have hdiv := Cslib.WordRAM.Signed.encode_div_two z
  have hmod := Cslib.WordRAM.Signed.encode_mod_two z
  by_cases hz : z < 0
  · simp only [hz, decide_true, ↓reduceIte] at hmod ⊢; omega
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hmod ⊢; omega

/-- General Word-RAM-to-multi-tape-Turing-machine polynomial-time bridge for
`Cslib.Algorithms.WordRAM.Hungarian.Instance.assignment`: any family of Hungarian instances
whose word encoding is polynomial-time computable, side length is polynomially bounded, and
word envelope is below `2 ^ (c * |encIn a| + d)` has polynomial-time optimal assignment. -/
theorem computableInPolyTime_hungarian_assignment {α : Type} {encIn : α ↪ List Bool}
    (toInst : α → Hungarian.Instance)
    (hencode : ComputableInPolyTime (fun a ↦ (toInst a).encode) encIn (encList encNat))
    (hn : PolyBounded (fun a ↦ (encIn a).length) (fun a ↦ (toInst a).n))
    (hwb : ∃ c d : ℕ, ∀ a, (toInst a).wordBound < 2 ^ (c * (encIn a).length + d)) :
    ComputableInPolyTime (fun a ↦ (toInst a).assignment) encIn (encList encNat) := by
  rcases hwb with ⟨c, d, hwb⟩
  let width : α → ℕ := fun a ↦ c * (encIn a).length + d
  have hwidth : ComputableInPolyTime width encIn encUnary := by
    have hlen : ComputableInPolyTime (fun a ↦ (encIn a).length) encIn encUnary :=
      ComputableInPolyTime.encoding_length encIn
    have hmul : ComputableInPolyTime (fun a ↦ c * (encIn a).length) encIn encUnary :=
      ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const c).prod hlen)
    exact ComputableInPolyTime.unary_add.comp (hmul.prod (ComputableInPolyTime.const d))
  have hcomp : Hungarian.assignmentProgram.ComputesListInTime
      (fun _ a ↦ (toInst a).encode) (fun a _ ↦ Hungarian.hungarianTime (toInst a).n)
      (fun a w ↦ Cslib.WordRAM.Fits w (toInst a).wordBound) (fun a ↦ (toInst a).assignment) :=
    fun a w hw hfit ↦ Hungarian.computesListInTime_assignment (toInst a) w hw hfit
  have htime : PolyBounded (fun a ↦ (encIn a).length)
      (fun a ↦ Hungarian.hungarianTime (toInst a).n) := by
    obtain ⟨C, D, hC⟩ := hn.exists_le
    refine PolyBounded.of_forall_le (300 * (C + 1) ^ 3) (3 * D) fun a ↦ ?_
    have hna : (toInst a).n ≤ C * ((encIn a).length + 1) ^ D := hC a
    have hbase : 1 ≤ ((encIn a).length + 1) ^ D := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h1 : (toInst a).n ≤ (C + 1) * ((encIn a).length + 1) ^ D := by nlinarith
    have h2 : (toInst a).n ^ 2 ≤ ((C + 1) * ((encIn a).length + 1) ^ D) ^ 2 :=
      Nat.pow_le_pow_left h1 2
    have h3 : (toInst a).n ^ 3 ≤ ((C + 1) * ((encIn a).length + 1) ^ D) ^ 3 :=
      Nat.pow_le_pow_left h1 3
    have hpow : ((C + 1) * ((encIn a).length + 1) ^ D) ^ 3 =
        (C + 1) ^ 3 * ((encIn a).length + 1) ^ (3 * D) := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm D 3]
    have hp1 : 1 ≤ (C + 1) ^ 3 * ((encIn a).length + 1) ^ (3 * D) :=
      Nat.mul_pos (Nat.pow_pos (Nat.succ_pos C)) (Nat.pow_pos (Nat.succ_pos _))
    have hle1 : (C + 1) * ((encIn a).length + 1) ^ D ≤
        (C + 1) ^ 3 * ((encIn a).length + 1) ^ (3 * D) := by
      have hge1 : 1 ≤ (C + 1) * ((encIn a).length + 1) ^ D :=
        Nat.mul_pos (Nat.succ_pos C) hbase
      rw [← hpow]
      nlinarith
    have hle2 : ((C + 1) * ((encIn a).length + 1) ^ D) ^ 2 ≤
        (C + 1) ^ 3 * ((encIn a).length + 1) ^ (3 * D) := by
      have hge1 : 1 ≤ (C + 1) * ((encIn a).length + 1) ^ D :=
        Nat.mul_pos (Nat.succ_pos C) hbase
      rw [← hpow]
      nlinarith
    unfold Hungarian.hungarianTime
    rw [hpow] at h3
    nlinarith
  have hlen : PolyBounded (fun a ↦ (encIn a).length)
      (fun a ↦ (toInst a).assignment.length) := by
    simpa only [Hungarian.Instance.length_assignment] using hn
  exact hcomp.turingComputableInPolyTime_of_width Cslib.WordRAM.checkedOp_polyTime
    hwidth (fun a ↦ hwb a) (fun a ↦ (toInst a).inputFits_encode (hwb a)) hencode htime hlen

/-- Convert a nested `List.finRange` flatMap into a nested `List.range` flatMap. -/
theorem flatMap_finRange_eq_range {α : Type*} (n : ℕ) (f : ℕ → ℕ → α) :
    ((List.finRange n).flatMap fun u ↦ (List.finRange n).map fun v ↦ f u.1 v.1) =
      (List.range n).flatMap fun u ↦ (List.range n).map fun v ↦ f u v := by
  have hmapVal : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp
  have h1 : ∀ u : Fin n,
      ((List.finRange n).map fun v ↦ f u.1 v.1) = (List.range n).map fun v ↦ f u.1 v := by
    intro u
    rw [← hmapVal, List.map_map]
    rfl
  simp_rw [h1]
  rw [← hmapVal, List.flatMap_map]

/-- Two maps with equal fiber sizes over `Fin m` differ by a permutation of `Fin n`. -/
theorem exists_perm_of_amountPreserving {n m : ℕ} (f g : Fin n → Fin m)
    (hcard : ∀ k : Fin m, (Finset.univ.filter fun j ↦ f j = k).card =
      (Finset.univ.filter fun j ↦ g j = k).card) :
    ∃ σ : Equiv.Perm (Fin n), ∀ j : Fin n, f j = g (σ j) := by
  have heq : ∀ k : Fin m,
      Nonempty ({j : Fin n // f j = k} ≃ {j : Fin n // g j = k}) := by
    intro k
    rw [← Fintype.card_eq]
    simpa [Fintype.card_subtype] using hcard k
  let e : ∀ k : Fin m, {j : Fin n // f j = k} ≃ {j : Fin n // g j = k} :=
    fun k ↦ Classical.choice (heq k)
  let σfun : Fin n → Fin n := fun j ↦ (e (f j) ⟨j, rfl⟩).1
  have hσ_eq : ∀ j : Fin n, g (σfun j) = f j := fun j ↦ (e (f j) ⟨j, rfl⟩).2
  have hσ_inj : Function.Injective σfun := by
    intro j₁ j₂ h
    have hfk : f j₁ = f j₂ := by rw [← hσ_eq j₁, h, hσ_eq j₂]
    have hsub : e (f j₁) ⟨j₁, rfl⟩ = e (f j₁) ⟨j₂, hfk.symm⟩ := by
      have hcast : ∀ (k : Fin m) (hk : f j₂ = k),
          (e (f j₁) ⟨j₁, rfl⟩).1 = (e k ⟨j₂, hk⟩).1 →
          f j₁ = k → e (f j₁) ⟨j₁, rfl⟩ = e (f j₁) ⟨j₂, hfk.symm⟩ := by
        rintro k hk hval rfl
        exact Subtype.ext hval
      exact hcast (f j₂) rfl h hfk
    have harg := (e (f j₁)).injective hsub
    exact congrArg Subtype.val harg
  exact ⟨Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp hσ_inj),
    fun j ↦ (hσ_eq j).symm⟩

/-- Extract the minimum-cost permutation from a Hungarian instance's assignment. -/
theorem perm_of_assignedCol (inst : Hungarian.Instance) :
    ∃ σ : Equiv.Perm (Fin inst.n),
      (∀ u : Fin inst.n, σ u = inst.assignedCol u) ∧
      ∀ τ : Equiv.Perm (Fin inst.n),
        ∑ u : Fin inst.n, inst.cost (u, σ u) ≤ ∑ u : Fin inst.n, inst.cost (u, τ u) := by
  have hmin := inst.isMinCostPerfectMatching_assignment
  have hinj : Function.Injective inst.assignedCol := by
    intro u₁ u₂ heq
    have h1 := inst.mem_matching_assignedCol u₁
    have h2 := inst.mem_matching_assignedCol u₂
    rw [← inst.image_assignedCol_eq_matching] at h1 h2
    rw [heq] at h1
    exact hmin.1.1.2.2 u₁ u₂ (inst.assignedCol u₂) h1 h2
  let σ : Equiv.Perm (Fin inst.n) := Equiv.ofBijective inst.assignedCol
    (Finite.injective_iff_bijective.mp hinj)
  refine ⟨σ, fun _ ↦ rfl, fun τ ↦ ?_⟩
  have hM : IsPerfectMatching (fun _ : Fin inst.n × Fin inst.n ↦ true)
      (Finset.univ.image fun u : Fin inst.n ↦ (u, τ u)) := by
    refine ⟨⟨fun _ _ ↦ rfl, ?_, ?_⟩, ?_, ?_⟩
    · intro u v₁ v₂ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨u₁, _, h1⟩
      rcases Finset.mem_image.mp h2 with ⟨u₂, _, h2⟩
      have hu1 : u₁ = u := (Prod.mk.inj h1).1
      have hu2 : u₂ = u := (Prod.mk.inj h2).1
      have hv1 : τ u₁ = v₁ := (Prod.mk.inj h1).2
      have hv2 : τ u₂ = v₂ := (Prod.mk.inj h2).2
      rw [← hv1, ← hv2, hu1, hu2]
    · intro u₁ u₂ v h1 h2
      rcases Finset.mem_image.mp h1 with ⟨u₁', _, h1⟩
      rcases Finset.mem_image.mp h2 with ⟨u₂', _, h2⟩
      have hu1 : u₁' = u₁ := (Prod.mk.inj h1).1
      have hu2 : u₂' = u₂ := (Prod.mk.inj h2).1
      have hv1 : τ u₁' = v := (Prod.mk.inj h1).2
      have hv2 : τ u₂' = v := (Prod.mk.inj h2).2
      exact τ.injective (by rw [← hu1, ← hu2, hv1, hv2])
    · ext u
      simp only [mem_matchedLeft, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq,
        iff_true]
      exact ⟨τ u, u, rfl, rfl⟩
    · ext v
      simp only [mem_matchedRight, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq,
        iff_true]
      exact ⟨τ.symm v, τ.symm v, rfl, by simp⟩
  have hle := hmin.2 _ hM
  rw [inst.image_assignedCol_eq_matching, ← inst.sum_cost_assignedCol, matchingCost,
    Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)] at hle
  exact hle

/-! ### Step A: Lemma 1 (`lem:a`) in polynomial time via the Hungarian method -/

/-- Maximum absolute school value `max_{k < m} |v_k|` computed by a fold over the value list. -/
def maxAbsValue (I : ConcreteInstance) : ℕ :=
  (ConcreteInstance.rawData I).1.1.foldl (fun acc z ↦ max acc z.natAbs) 0

theorem natAbs_value_le_maxAbsValue (I : ConcreteInstance) (k : Fin I.m) :
    (I.value k).natAbs ≤ maxAbsValue I := by
  have hfold : ∀ (l : List ℤ) (a : ℕ),
      a ≤ l.foldl (fun acc z ↦ max acc z.natAbs) a ∧
      ∀ z ∈ l, z.natAbs ≤ l.foldl (fun acc z ↦ max acc z.natAbs) a := by
    intro l
    induction l with
    | nil => intro a; exact ⟨le_rfl, fun _ h ↦ by simp at h⟩
    | cons x l ih =>
      intro a
      obtain ⟨h1, h2⟩ := ih (max a x.natAbs)
      refine ⟨(le_max_left a x.natAbs).trans h1, fun z hz ↦ ?_⟩
      rcases List.mem_cons.mp hz with rfl | hzl
      · exact (le_max_right a z.natAbs).trans h1
      · exact h2 z hzl
  have hmem : I.value k ∈ (ConcreteInstance.rawData I).1.1 := by
    simp only [ConcreteInstance.rawData, List.mem_map]
    exact ⟨k, List.mem_finRange k, rfl⟩
  exact (hfold _ 0).2 (I.value k) hmem

theorem maxAbsValue_lt_two_pow (I : ConcreteInstance) :
    maxAbsValue I < 2 ^ (ConcreteInstance.encInstance I).length := by
  have hfold : ∀ (l : List ℤ) (a : ℕ) (B : ℕ),
      a < B → (∀ z ∈ l, z.natAbs < B) → l.foldl (fun acc z ↦ max acc z.natAbs) a < B := by
    intro l
    induction l with
    | nil => intro a B ha _; exact ha
    | cons x l ih =>
      intro a B ha hl
      exact ih (max a x.natAbs) B (max_lt ha (hl x List.mem_cons_self))
        (fun z hz ↦ hl z (List.mem_cons_of_mem x hz))
  refine hfold _ 0 _ (Nat.two_pow_pos _) fun z hz ↦ ?_
  simp only [ConcreteInstance.rawData, List.mem_map] at hz
  rcases hz with ⟨k, _, rfl⟩
  have hs := I.size_value_le_length_encInstance k
  exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by norm_num) hs)

/-- Big-M infeasibility penalty `P = n * (2 * maxAbsValue I + 1) + 1` for the Lemma 1 Hungarian
reduction. -/
def unequalPenalty (I : ConcreteInstance) : ℤ :=
  (I.n : ℤ) * (2 * (maxAbsValue I : ℤ) + 1) + 1

/-- Group 0 is the smaller group (Boolean flag computable from `groups`). -/
def group0IsSmaller (I : ConcreteInstance) : Bool :=
  decide ((ConcreteInstance.rawData I).1.2.count false <
    (ConcreteInstance.rawData I).1.2.count true)

theorem count_groups_eq_card_groupStudents (I : ConcreteInstance) :
    (ConcreteInstance.rawData I).1.2.count false = (I.toInstance.groupStudents 0).card ∧
    (ConcreteInstance.rawData I).1.2.count true = (I.toInstance.groupStudents 1).card := by
  have hcount : ∀ (b : Bool) (g : Fin 2), (∀ x : Fin 2, decide (x = 1) = b ↔ x = g) →
      (ConcreteInstance.rawData I).1.2.count b = (I.toInstance.groupStudents g).card := by
    intro b g hbg
    rw [ConcreteInstance.rawData, List.count_eq_countP, List.countP_map]
    have hpred : (fun j : Fin I.n ↦ ((· == b) ∘ fun j ↦ decide (I.group j = 1)) j) =
        fun j : Fin I.n ↦ decide (I.group j = g) := by
      funext j
      simp only [Function.comp_apply]
      exact decide_eq_decide.mpr (hbg (I.group j))
    change ((List.finRange I.n).countP fun j ↦ ((· == b) ∘ fun j ↦ decide (I.group j = 1)) j) = _
    rw [hpred, List.countP_eq_length_filter]
    have hnd : ((List.finRange I.n).filter fun j ↦ decide (I.group j = g)).Nodup :=
      (List.nodup_finRange I.n).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext j
    simp [SchoolRedistrictingInstance.mem_groupStudents, ConcreteInstance.toInstance_group]
  refine ⟨hcount false 0 fun x ↦ by fin_cases x <;> decide,
    hcount true 1 fun x ↦ by fin_cases x <;> decide⟩

/-- Hungarian instance of size `I.n × I.n` encoding Lemma 1 (`lem:a`, `main.tex:154-187`):
rows are students `j`, columns are seats `r` at school `B(r)`. -/
def unequalHungarian (I : ConcreteInstance) : Hungarian.Instance where
  n := I.n
  cost p :=
    let j := p.1
    let r := p.2
    let k := I.initial r
    if !I.accessible j k then unequalPenalty I
    else if (I.group j == (if group0IsSmaller I then 0 else 1)) then -I.value k
    else 0

/-- Polynomial-time solver for the unequal-group case (Lemma 1, `lem:a`): runs the Hungarian
method on `unequalHungarian I` and maps each matched seat `r` to its school `B(r)`. -/
def solveUnequalList (I : ConcreteInstance) : List ℕ :=
  (unequalHungarian I).assignment.map fun r ↦ (ConcreteInstance.rawData I).2.2.getD r 0

theorem solveUnequalList_spec (I : ConcreteInstance) :
    ∃ hval : I.IsValidAllocList (solveUnequalList I),
      let A := I.toAllocation (solveUnequalList I) hval
      let sm : Fin 2 := if group0IsSmaller I then 0 else 1
      A.IsAmountPreserving ∧
        ∀ A' : Allocation I.toInstance, A'.IsAmountPreserving → A'.utility sm ≤ A.utility sm := by
  have hperm : ∃ σ : Equiv.Perm (Fin I.n),
      (∀ u : Fin I.n, σ u = (unequalHungarian I).assignedCol u) ∧
      ∀ τ : Equiv.Perm (Fin I.n),
        ∑ u : Fin I.n, (unequalHungarian I).cost (u, σ u) ≤
          ∑ u : Fin I.n, (unequalHungarian I).cost (u, τ u) :=
    perm_of_assignedCol (unequalHungarian I)
  rcases hperm with ⟨σ, hσ_eq, hσ_min⟩
  let sm : Fin 2 := if group0IsSmaller I then 0 else 1
  -- Evaluate the cost of any valid permutation `τ` as `-u(sm, B ∘ τ)`.
  have hvalid_cost : ∀ (τ : Equiv.Perm (Fin I.n)),
      (∀ j : Fin I.n, I.accessible j (I.initial (τ j)) = true) →
      ∑ j : Fin I.n, (unequalHungarian I).cost (j, τ j) =
        -∑ j ∈ I.toInstance.groupStudents sm, I.value (I.initial (τ j)) := by
    intro τ hτ
    have hterm : ∀ j : Fin I.n, (unequalHungarian I).cost (j, τ j) =
        if j ∈ I.toInstance.groupStudents sm then -I.value (I.initial (τ j)) else 0 := by
      intro j
      simp only [unequalHungarian, hτ j, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        SchoolRedistrictingInstance.mem_groupStudents, ConcreteInstance.toInstance_group, sm,
        beq_iff_eq]
    simp_rw [hterm]
    rw [← Finset.sum_filter, show Finset.univ.filter (fun j ↦ j ∈ I.toInstance.groupStudents sm) =
      I.toInstance.groupStudents sm by ext; simp, Finset.sum_neg_distrib]
  -- Bound the magnitude of any sum of at most `I.n` school values by `I.n * maxAbsValue I`.
  have hbound_val : ∀ (f : Fin I.n → Fin I.m),
      -(I.n : ℤ) * (maxAbsValue I : ℤ) ≤ ∑ j ∈ I.toInstance.groupStudents sm, I.value (f j) ∧
      ∑ j ∈ I.toInstance.groupStudents sm, I.value (f j) ≤ (I.n : ℤ) * (maxAbsValue I : ℤ) := by
    intro f
    have hle1 : ∑ j ∈ I.toInstance.groupStudents sm, I.value (f j) ≤
        ∑ _j ∈ I.toInstance.groupStudents sm, (maxAbsValue I : ℤ) :=
      Finset.sum_le_sum fun j _ ↦ by
        have h := natAbs_value_le_maxAbsValue I (f j)
        omega
    have hge1 : ∑ _j ∈ I.toInstance.groupStudents sm, -(maxAbsValue I : ℤ) ≤
        ∑ j ∈ I.toInstance.groupStudents sm, I.value (f j) :=
      Finset.sum_le_sum fun j _ ↦ by
        have h := natAbs_value_le_maxAbsValue I (f j)
        omega
    simp only [Finset.sum_const, nsmul_eq_mul] at hle1 hge1
    have hcard : ((I.toInstance.groupStudents sm).card : ℤ) ≤ (I.n : ℤ) := by
      have : (I.toInstance.groupStudents sm).card ≤ Fintype.card (Fin I.n) := Finset.card_le_univ _
      simpa using this
    have hM0 : (0 : ℤ) ≤ (maxAbsValue I : ℤ) := Nat.cast_nonneg _
    constructor <;> nlinarith
  -- Every edge chosen by `σ` must be accessible, else cost exceeds `cost(id)`.
  have hσ_acc : ∀ j : Fin I.n, I.accessible j (I.initial (σ j)) = true := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨j₀, hj₀⟩
    have hj₀_false : I.accessible j₀ (I.initial (σ j₀)) = false := by
      cases h : I.accessible j₀ (I.initial (σ j₀))
      · rfl
      · exact absurd h hj₀
    have hcost_j₀ : (unequalHungarian I).cost (j₀, σ j₀) = unequalPenalty I := by
      dsimp only [unequalHungarian]
      rw [hj₀_false]
      rfl
    have hcost_other : ∀ j : Fin I.n,
        -(maxAbsValue I : ℤ) ≤ (unequalHungarian I).cost (j, σ j) := by
      intro j
      dsimp only [unequalHungarian]
      split_ifs <;>
        first
        | (unfold unequalPenalty; nlinarith [Nat.cast_nonneg (α := ℤ) (maxAbsValue I)])
        | (have h := natAbs_value_le_maxAbsValue I (I.initial (σ j)); omega)
    have hsum_ge : unequalPenalty I - ((I.n : ℤ) - 1) * (maxAbsValue I : ℤ) ≤
        ∑ j : Fin I.n, (unequalHungarian I).cost (j, σ j) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hcost_j₀]
      have hrest : ∑ _j ∈ Finset.univ.erase j₀, -(maxAbsValue I : ℤ) ≤
          ∑ j ∈ Finset.univ.erase j₀, (unequalHungarian I).cost (j, σ j) :=
        Finset.sum_le_sum fun j _ ↦ hcost_other j
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hrest
      have hn1 : 1 ≤ I.n := Nat.pos_of_ne_zero fun h ↦ Fin.elim0 (h ▸ j₀)
      have hcast : ((I.n - 1 : ℕ) : ℤ) = (I.n : ℤ) - 1 := by omega
      rw [hcast] at hrest
      linarith
    have hid_le := hσ_min (Equiv.refl (Fin I.n))
    have hid_cost := hvalid_cost (Equiv.refl (Fin I.n)) I.initial_accessible
    have hid_bound := (hbound_val I.initial).1
    unfold unequalPenalty at hsum_ge
    have hn1 : (1 : ℤ) ≤ (I.n : ℤ) := by
      have : 1 ≤ I.n := Nat.pos_of_ne_zero fun h ↦ Fin.elim0 (h ▸ j₀)
      exact_mod_cast this
    have hM0 : (0 : ℤ) ≤ (maxAbsValue I : ℤ) := Nat.cast_nonneg _
    have hle_neg : ∑ j : Fin I.n, (unequalHungarian I).cost (j, σ j) ≤
        (I.n : ℤ) * (maxAbsValue I : ℤ) := by
      calc ∑ j : Fin I.n, (unequalHungarian I).cost (j, σ j)
          ≤ ∑ j : Fin I.n, (unequalHungarian I).cost (j, Equiv.refl (Fin I.n) j) := hid_le
        _ = -∑ j ∈ I.toInstance.groupStudents sm, I.value (I.initial j) := hid_cost
        _ ≤ (I.n : ℤ) * (maxAbsValue I : ℤ) := by linarith
    nlinarith
  -- Show `solveUnequalList I` agrees pointwise with `I.initial (σ j)`.
  have hlen : (solveUnequalList I).length = I.n := by
    simp [solveUnequalList, unequalHungarian]
  have hget : ∀ j : Fin I.n, (solveUnequalList I).getD j.1 0 = (I.initial (σ j)).val := by
    intro j
    have hj_lt : j.1 < (solveUnequalList I).length := by rw [hlen]; exact j.2
    rw [List.getD_eq_getElem _ _ hj_lt]
    simp only [solveUnequalList, List.getElem_map]
    have hass := (unequalHungarian I).getElem_assignment j
    change (ConcreteInstance.rawData I).2.2.getD
      ((unequalHungarian I).assignment[j.1]'(by simp [unequalHungarian])) 0 = _
    rw [hass, ← hσ_eq j, I.rawData_initial_getD (σ j)]
  have hval : I.IsValidAllocList (solveUnequalList I) := by
    refine ⟨hlen, fun j ↦ ?_⟩
    rw [hget j]
    exact ⟨(I.initial (σ j)).2, hσ_acc j⟩
  have hcap_eq : ∀ k : Fin I.m,
      I.toInstance.capacity k = (Finset.univ.filter fun j : Fin I.n ↦ I.initial j = k).card := by
    intro k
    rw [← Allocation.card_initial_schoolStudents]
    congr 1
    ext j
    simp [Allocation.mem_schoolStudents, SchoolRedistrictingInstance.initialAllocation_apply,
      ConcreteInstance.toInstance_initial]
  have hsch_eq : ∀ (A : Allocation I.toInstance) (k : Fin I.m),
      A.schoolStudents k = Finset.univ.filter fun j : Fin I.n ↦ A j = k := by
    intro A k
    ext j
    simp [Allocation.mem_schoolStudents]
  refine ⟨hval, ?_, ?_⟩
  · -- Amount-preserving: `A j = I.initial (σ j)` permutes students over the same capacities.
    rw [Allocation.isAmountPreserving_iff]
    intro k
    have hA_eq : ∀ j : Fin I.n, I.toAllocation (solveUnequalList I) hval j = I.initial (σ j) := by
      intro j
      apply Fin.ext
      rw [ConcreteInstance.toAllocation_val, hget j]
    rw [hsch_eq, hcap_eq]
    simp_rw [hA_eq]
    refine Finset.card_bij (fun j _ ↦ σ j) ?_ ?_ ?_
    · intro j hj; simpa using hj
    · intro j₁ _ j₂ _ h; exact σ.injective h
    · intro r hr
      refine ⟨σ.symm r, ?_, by simp⟩
      simpa using hr
  · -- Utility maximality over all amount-preserving allocations `A'`.
    intro A' hA'
    obtain ⟨τ, hτ⟩ := exists_perm_of_amountPreserving (fun j ↦ A' j) I.initial (fun k ↦ by
      have hk := (Allocation.isAmountPreserving_iff).mp hA' k
      rw [hsch_eq, hcap_eq] at hk
      exact hk)
    have hτ_acc : ∀ j : Fin I.n, I.accessible j (I.initial (τ j)) = true := fun j ↦ by
      rw [← hτ j]
      exact A'.accessible j
    have hmin_τ := hσ_min τ
    rw [hvalid_cost σ hσ_acc, hvalid_cost τ hτ_acc] at hmin_τ
    have hA_eq : ∀ j : Fin I.n, I.toAllocation (solveUnequalList I) hval j = I.initial (σ j) := by
      intro j; apply Fin.ext; rw [ConcreteInstance.toAllocation_val, hget j]
    have hutil_eq : ∀ (A : Allocation I.toInstance),
        A.utility sm = ∑ j ∈ I.toInstance.groupStudents sm, I.value (A j) := fun A ↦ by
      rw [A.utility_eq_sum_card_nsmul sm,
        ← Finset.sum_fiberwise_of_maps_to (g := fun j ↦ A j) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hfilt : (I.toInstance.groupStudents sm).filter (fun j ↦ A j = k) =
          A.groupSchoolStudents sm k := by
        ext j
        simp [SchoolRedistrictingInstance.mem_groupStudents, Allocation.mem_groupSchoolStudents,
          and_comm]
      rw [← hfilt, Finset.sum_congr rfl (fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]),
        Finset.sum_const, ConcreteInstance.toInstance_value]
    have huA : (I.toAllocation (solveUnequalList I) hval).utility sm =
        ∑ j ∈ I.toInstance.groupStudents sm, I.value (I.initial (σ j)) := by
      rw [hutil_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hA_eq j]
    have huA' : A'.utility sm =
        ∑ j ∈ I.toInstance.groupStudents sm, I.value (I.initial (τ j)) := by
      rw [hutil_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hτ j]
    rw [huA, huA']
    omega

theorem solveUnequalList_envyFree (I : ConcreteInstance)
    (hne : (I.toInstance.groupStudents 0).card ≠ (I.toInstance.groupStudents 1).card) :
    ∃ hval : I.IsValidAllocList (solveUnequalList I),
      (I.toAllocation (solveUnequalList I) hval).IsOneRelaxedEnvyFree := by
  obtain ⟨hval, hAP, hmax⟩ := solveUnequalList_spec I
  refine ⟨hval, ?_⟩
  have hcnt := count_groups_eq_card_groupStudents I
  by_cases hlt : (I.toInstance.groupStudents 0).card < (I.toInstance.groupStudents 1).card
  · have hflag : group0IsSmaller I = true := by
      simp [group0IsSmaller, hcnt.1, hcnt.2, hlt]
    simp only [hflag, ↓reduceIte] at hmax
    exact isOneRelaxedEnvyFree_of_maximizes_smaller_group hlt hAP hmax
  · have hgt : (I.toInstance.groupStudents 1).card < (I.toInstance.groupStudents 0).card := by omega
    have hflag : group0IsSmaller I = false := by
      simp [group0IsSmaller, hcnt.1, hcnt.2, hlt]
    simp only [hflag, Bool.false_eq_true, ↓reduceIte] at hmax
    exact isOneRelaxedEnvyFree_of_maximizes_smaller_group hgt hAP hmax

theorem polyTime_maxAbsValue :
    ComputableInPolyTime maxAbsValue ConcreteInstance.encInstance encNat := by
  have hstep : ComputableInPolyTime (fun p : ℕ × ℤ ↦ max p.1 p.2.natAbs)
      (encPair encNat encIntBin) encNat := by
    have h1 : ComputableInPolyTime (fun p : ℕ × ℤ ↦ p.1) (encPair encNat encIntBin) encNat :=
      ComputableInPolyTime.fst encNat encIntBin
    have h2 : ComputableInPolyTime (fun p : ℕ × ℤ ↦ p.2.natAbs)
        (encPair encNat encIntBin) encNat :=
      ComputableInPolyTime.intBin_natAbs.comp (ComputableInPolyTime.snd encNat encIntBin)
    have hle : ComputableInPolyTime (fun p : ℕ × ℤ ↦ decide (p.1 ≤ p.2.natAbs))
        (encPair encNat encIntBin) encBool :=
      ComputableInPolyTime.binary_le' h1 h2
    convert hle.ite h2 h1 using 1
    funext p
    by_cases h : p.1 ≤ p.2.natAbs
    · simp [h]
    · simp [h]; omega
  refine ComputableInPolyTime.foldl' ConcreteInstance.polyTime_values
    (ComputableInPolyTime.const 0) hstep
    (B := fun I ↦ (ConcreteInstance.encInstance I).length) PolyBounded.self fun I i _ ↦ ?_
  have hlt : (((ConcreteInstance.rawData I).1.1.take i).foldl (fun acc z ↦ max acc z.natAbs) 0) <
      2 ^ (ConcreteInstance.encInstance I).length := by
    have hfold : ∀ (l : List ℤ) (a : ℕ) (B : ℕ),
        a < B → (∀ z ∈ l, z.natAbs < B) → l.foldl (fun acc z ↦ max acc z.natAbs) a < B := by
      intro l
      induction l with
      | nil => intro a B ha _; exact ha
      | cons x l ih =>
        intro a B ha hl
        exact ih (max a x.natAbs) B (max_lt ha (hl x List.mem_cons_self))
          (fun z hz ↦ hl z (List.mem_cons_of_mem x hz))
    refine hfold _ 0 _ (Nat.two_pow_pos _) fun z hz ↦ ?_
    have hz' : z ∈ (ConcreteInstance.rawData I).1.1 := List.mem_of_mem_take hz
    simp only [ConcreteInstance.rawData, List.mem_map] at hz'
    rcases hz' with ⟨k, _, rfl⟩
    have hs := I.size_value_le_length_encInstance k
    exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by norm_num) hs)
  exact length_encNat_le_of_lt_two_pow hlt

theorem polyTime_group0IsSmaller :
    ComputableInPolyTime group0IsSmaller ConcreteInstance.encInstance encBool := by
  have hcnt0 : ComputableInPolyTime
      (fun I : ConcreteInstance ↦ (ConcreteInstance.rawData I).1.2.count false)
      ConcreteInstance.encInstance encUnary :=
    ComputableInPolyTime.bitsCountWithInput ConcreteInstance.polyTime_groups
      (ComputableInPolyTime.const false)
  have hcnt1 : ComputableInPolyTime
      (fun I : ConcreteInstance ↦ (ConcreteInstance.rawData I).1.2.count true)
      ConcreteInstance.encInstance encUnary :=
    ComputableInPolyTime.bitsCountWithInput ConcreteInstance.polyTime_groups
      (ComputableInPolyTime.const true)
  exact ComputableInPolyTime.unary_lt' hcnt0 hcnt1

/-- **Lemma 1 (`lem:a`, polynomial-time part, `main.tex:156`, `186`)**: computing a
utility-maximizing amount-preserving allocation for the smaller group via the Hungarian method
runs in multi-tape Turing machine polynomial time. -/
theorem polyTime_solveUnequalList :
    ComputableInPolyTime solveUnequalList ConcreteInstance.encInstance (encList encNat) := by
  have hpen : ComputableInPolyTime unequalPenalty ConcreteInstance.encInstance encIntBin := by
    have hnZ : ComputableInPolyTime (fun I : ConcreteInstance ↦ (I.n : ℤ))
        ConcreteInstance.encInstance encIntBin :=
      ComputableInPolyTime.intBin_natCast_unary.comp ConcreteInstance.polyTime_n
    have hmaxZ : ComputableInPolyTime (fun I : ConcreteInstance ↦ (maxAbsValue I : ℤ))
        ConcreteInstance.encInstance encIntBin :=
      ComputableInPolyTime.intBin_natCast.comp polyTime_maxAbsValue
    have h2m : ComputableInPolyTime (fun I : ConcreteInstance ↦ 2 * (maxAbsValue I : ℤ) + 1)
        ConcreteInstance.encInstance encIntBin :=
      ((ComputableInPolyTime.const (2 : ℤ)).intBin_mul' hmaxZ).intBin_add'
        (ComputableInPolyTime.const (1 : ℤ))
    exact (hnZ.intBin_mul' h2m).intBin_add' (ComputableInPolyTime.const (1 : ℤ))
  have hcost_cell : ComputableInPolyTime
      (fun p : (ConcreteInstance × ℕ) × ℕ ↦
        let I := p.1.1; let j := p.1.2; let r := p.2
        let k := (ConcreteInstance.rawData I).2.2.getD r 0
        Cslib.WordRAM.Signed.encode
          (if !ConcreteInstance.accessibleAt I j k then unequalPenalty I
           else if ((ConcreteInstance.rawData I).1.2.getD j false == !group0IsSmaller I) then
             -((ConcreteInstance.rawData I).1.1.getD k 0)
           else 0))
      (encPair (encPair ConcreteInstance.encInstance encUnary) encUnary) encNat := by
    have hI : ComputableInPolyTime (fun p : (ConcreteInstance × ℕ) × ℕ ↦ p.1.1)
        (encPair (encPair ConcreteInstance.encInstance encUnary) encUnary)
        ConcreteInstance.encInstance :=
      (ComputableInPolyTime.fst ConcreteInstance.encInstance encUnary).comp
        (ComputableInPolyTime.fst (encPair ConcreteInstance.encInstance encUnary) encUnary)
    have hj : ComputableInPolyTime (fun p : (ConcreteInstance × ℕ) × ℕ ↦ p.1.2)
        (encPair (encPair ConcreteInstance.encInstance encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.snd ConcreteInstance.encInstance encUnary).comp
        (ComputableInPolyTime.fst (encPair ConcreteInstance.encInstance encUnary) encUnary)
    have hr : ComputableInPolyTime (fun p : (ConcreteInstance × ℕ) × ℕ ↦ p.2)
        (encPair (encPair ConcreteInstance.encInstance encUnary) encUnary) encUnary :=
      ComputableInPolyTime.snd (encPair ConcreteInstance.encInstance encUnary) encUnary
    have hk : ComputableInPolyTime
        (fun p : (ConcreteInstance × ℕ) × ℕ ↦ (ConcreteInstance.rawData p.1.1).2.2.getD p.2 0)
        (encPair (encPair ConcreteInstance.encInstance encUnary) encUnary) encNat :=
      ComputableInPolyTime.listGetDWithInput (ConcreteInstance.polyTime_initial.comp hI) hr 0
    have hacc : ComputableInPolyTime
        (fun p : (ConcreteInstance × ℕ) × ℕ ↦
          !ConcreteInstance.accessibleAt p.1.1 p.1.2
            ((ConcreteInstance.rawData p.1.1).2.2.getD p.2 0))
        (encPair (encPair ConcreteInstance.encInstance encUnary) encUnary) encBool :=
      ComputableInPolyTime.bool_not.comp
        (ConcreteInstance.polyTime_accessibleAt.comp ((hI.prod hj).prod hk))
    have hgrp : ComputableInPolyTime
        (fun p : (ConcreteInstance × ℕ) × ℕ ↦
          (ConcreteInstance.rawData p.1.1).1.2.getD p.1.2 false)
        (encPair (encPair ConcreteInstance.encInstance encUnary) encUnary) encBool :=
      ComputableInPolyTime.listGetDWithInput
        (ComputableInPolyTime.bitsToList.comp (ConcreteInstance.polyTime_groups.comp hI)) hj false
    have hsm : ComputableInPolyTime
        (fun p : (ConcreteInstance × ℕ) × ℕ ↦ !group0IsSmaller p.1.1)
        (encPair (encPair ConcreteInstance.encInstance encUnary) encUnary) encBool :=
      ComputableInPolyTime.bool_not.comp (polyTime_group0IsSmaller.comp hI)
    have hmatch : ComputableInPolyTime
        (fun p : (ConcreteInstance × ℕ) × ℕ ↦
          ((ConcreteInstance.rawData p.1.1).1.2.getD p.1.2 false == !group0IsSmaller p.1.1))
        (encPair (encPair ConcreteInstance.encInstance encUnary) encUnary) encBool :=
      (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool) (encOut := encBool)
        fun q : Bool × Bool ↦ q.1 == q.2).comp (hgrp.prod hsm)
    have hvalk : ComputableInPolyTime
        (fun p : (ConcreteInstance × ℕ) × ℕ ↦
          -((ConcreteInstance.rawData p.1.1).1.1.getD
            ((ConcreteInstance.rawData p.1.1).2.2.getD p.2 0) 0))
        (encPair (encPair ConcreteInstance.encInstance encUnary) encUnary) encIntBin :=
      ComputableInPolyTime.intBin_neg.comp
        (ComputableInPolyTime.listGetD_binary (encA := encIntBin)
          (encL := encList encIntBin) (0 : ℤ) (ConcreteInstance.polyTime_values.comp hI) hk)
    exact computableInPolyTime_signedEncode.comp
      (hacc.ite (hpen.comp hI) (hmatch.ite hvalk (ComputableInPolyTime.const (0 : ℤ))))
  have henc : ComputableInPolyTime (fun I : ConcreteInstance ↦ (unequalHungarian I).encode)
      ConcreteInstance.encInstance (encList encNat) := by
    have heq : (fun I : ConcreteInstance ↦ (unequalHungarian I).encode) =
        fun I ↦ I.n :: (List.range I.n).flatMap fun j ↦ (List.range I.n).map fun r ↦
          let k := (ConcreteInstance.rawData I).2.2.getD r 0
          Cslib.WordRAM.Signed.encode
            (if !ConcreteInstance.accessibleAt I j k then unequalPenalty I
             else if ((ConcreteInstance.rawData I).1.2.getD j false == !group0IsSmaller I) then
               -((ConcreteInstance.rawData I).1.1.getD k 0)
             else 0) := by
      funext I
      unfold Hungarian.Instance.encode
      congr 1
      let cell : ℕ → ℕ → ℕ := fun j r ↦
        let k := (ConcreteInstance.rawData I).2.2.getD r 0
        Cslib.WordRAM.Signed.encode
          (if !ConcreteInstance.accessibleAt I j k then unequalPenalty I
           else if ((ConcreteInstance.rawData I).1.2.getD j false == !group0IsSmaller I) then
             -((ConcreteInstance.rawData I).1.1.getD k 0)
           else 0)
      change ((List.finRange I.n).flatMap fun j ↦ (List.finRange I.n).map fun r ↦
          Cslib.WordRAM.Signed.encode ((unequalHungarian I).cost (j, r))) =
        (List.range I.n).flatMap fun j ↦ (List.range I.n).map fun r ↦ cell j r
      have hcell_eq :
          ((List.finRange I.n).flatMap fun j ↦ (List.finRange I.n).map fun r ↦
            Cslib.WordRAM.Signed.encode ((unequalHungarian I).cost (j, r))) =
          (List.finRange I.n).flatMap fun j ↦ (List.finRange I.n).map fun r ↦ cell j.1 r.1 := by
        refine List.flatMap_congr fun j _ ↦ List.map_congr_left fun r _ ↦ ?_
        have hk_eq : (ConcreteInstance.rawData I).2.2.getD r.1 0 = (I.initial r).val :=
          I.rawData_initial_getD r
        have hacc_eq : ConcreteInstance.accessibleAt I j.1 (I.initial r).val =
            I.accessible j (I.initial r) := I.rawData_adj_getD j (I.initial r)
        have hval_eq : (ConcreteInstance.rawData I).1.1.getD (I.initial r).val 0 =
            I.value (I.initial r) := I.rawData_values_getD (I.initial r)
        have hgrp_eq : (ConcreteInstance.rawData I).1.2.getD j.1 false = decide (I.group j = 1) :=
          I.rawData_groups_getD j
        have hcmp : (decide (I.group j = 1) == !group0IsSmaller I) =
            (I.group j == if group0IsSmaller I then 0 else 1) := by
          generalize I.group j = g
          cases group0IsSmaller I <;> fin_cases g <;> decide
        simp only [cell, unequalHungarian, hk_eq, hacc_eq, hval_eq, hgrp_eq, hcmp]
      exact hcell_eq.trans (flatMap_finRange_eq_range I.n cell)
    rw [heq]
    have hrange : ComputableInPolyTime (fun I : ConcreteInstance ↦ List.range I.n)
        ConcreteInstance.encInstance (encList encUnary) :=
      ComputableInPolyTime.unary_range' ConcreteInstance.polyTime_n
    have hinner : ComputableInPolyTime
        (fun q : ConcreteInstance × ℕ ↦ (List.range q.1.n).map fun r ↦
          let k := (ConcreteInstance.rawData q.1).2.2.getD r 0
          Cslib.WordRAM.Signed.encode
            (if !ConcreteInstance.accessibleAt q.1 q.2 k then unequalPenalty q.1
             else if ((ConcreteInstance.rawData q.1).1.2.getD q.2 false ==
                 !group0IsSmaller q.1) then
               -((ConcreteInstance.rawData q.1).1.1.getD k 0)
             else 0))
        (encPair ConcreteInstance.encInstance encUnary) (encList encNat) :=
      ComputableInPolyTime.mapWithInput
        (hrange.comp (ComputableInPolyTime.fst ConcreteInstance.encInstance encUnary)) hcost_cell
    have hflat : ComputableInPolyTime
        (fun I : ConcreteInstance ↦ (List.range I.n).flatMap fun j ↦ (List.range I.n).map fun r ↦
          let k := (ConcreteInstance.rawData I).2.2.getD r 0
          Cslib.WordRAM.Signed.encode
            (if !ConcreteInstance.accessibleAt I j k then unequalPenalty I
             else if ((ConcreteInstance.rawData I).1.2.getD j false == !group0IsSmaller I) then
               -((ConcreteInstance.rawData I).1.1.getD k 0)
             else 0))
        ConcreteInstance.encInstance (encList encNat) :=
      ComputableInPolyTime.flatMapWithInput hrange hinner
    have hnBin : ComputableInPolyTime ConcreteInstance.n ConcreteInstance.encInstance encNat :=
      ComputableInPolyTime.unary_to_binary.comp ConcreteInstance.polyTime_n
    exact (ComputableInPolyTime.cons encNat).comp (hnBin.prod hflat)
  have hassign : ComputableInPolyTime (fun I : ConcreteInstance ↦ (unequalHungarian I).assignment)
      ConcreteInstance.encInstance (encList encNat) := by
    refine computableInPolyTime_hungarian_assignment unequalHungarian henc
      (PolyBounded.of_forall_le 1 1 fun I ↦ by
        change I.n ≤ _
        have := I.n_le_length_encInstance; simp only [one_mul, pow_one]; omega) ⟨4, 16, fun I ↦ ?_⟩
    set L := (ConcreteInstance.encInstance I).length
    have hnL : I.n ≤ L := I.n_le_length_encInstance
    have hML : maxAbsValue I < 2 ^ L := maxAbsValue_lt_two_pow I
    have hmaxMag : (unequalHungarian I).maxMag ≤ I.n * (2 * maxAbsValue I + 1) + 1 := by
      unfold Hungarian.Instance.maxMag
      refine Finset.sup_le fun p _ ↦ ?_
      dsimp only [unequalHungarian]
      split_ifs <;>
        first
        | (unfold unequalPenalty
           have : (I.n : ℤ) * (2 * (maxAbsValue I : ℤ) + 1) + 1 =
               ((I.n * (2 * maxAbsValue I + 1) + 1 : ℕ) : ℤ) := by push_cast; ring
           rw [this, Int.natAbs_natCast])
        | (rw [Int.natAbs_neg]
           have hv := natAbs_value_le_maxAbsValue I (I.initial p.2)
           have hn1 : 1 ≤ I.n := Nat.pos_of_ne_zero fun h ↦ Fin.elim0 (h ▸ p.1)
           nlinarith)
        | exact Nat.zero_le _
    have hL2 : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
    have hwb_le : (unequalHungarian I).wordBound ≤
        2 * (2 ^ L) ^ 2 + 8 * 2 ^ L + 4 * (2 ^ L) * (2 ^ L * (2 * 2 ^ L + 1) + 1) + 4 := by
      unfold Hungarian.Instance.wordBound
      have hn_eq : (unequalHungarian I).n = I.n := rfl
      rw [hn_eq]
      have h1 : I.n * I.n ≤ (2 ^ L) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      have h2 : I.n + 1 ≤ 2 ^ L := by omega
      have h3 : (unequalHungarian I).maxMag ≤ 2 ^ L * (2 * 2 ^ L + 1) + 1 :=
        hmaxMag.trans (Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 1)
      have h4 : (I.n + 1) * (unequalHungarian I).maxMag ≤
          2 ^ L * (2 ^ L * (2 * 2 ^ L + 1) + 1) := Nat.mul_le_mul h2 h3
      nlinarith
    have h2pos : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    have h3pow : (2 ^ L) ^ 3 ≤ 2 ^ (4 * L) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2pow : (2 ^ L) ^ 2 ≤ 2 ^ (4 * L) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1pow : 2 ^ L ≤ 2 ^ (4 * L) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hbig : 2 ^ (4 * L + 16) = 65536 * 2 ^ (4 * L) := by
      rw [pow_add, Nat.mul_comm]; norm_num
    rw [hbig]
    have hbound2 : 2 * (2 ^ L) ^ 2 + 8 * 2 ^ L +
        4 * (2 ^ L) * (2 ^ L * (2 * 2 ^ L + 1) + 1) + 4 ≤ 30 * 2 ^ (4 * L) := by
      have hexp : 4 * (2 ^ L) * (2 ^ L * (2 * 2 ^ L + 1) + 1) =
          8 * (2 ^ L) ^ 3 + 4 * (2 ^ L) ^ 2 + 4 * 2 ^ L := by ring
      rw [hexp]
      nlinarith
    have hpos4 : 1 ≤ 2 ^ (4 * L) := Nat.one_le_two_pow
    omega
  -- Map each matched seat index `r` to its school `B[r]`.
  exact ComputableInPolyTime.mapWithInput hassign
    (ComputableInPolyTime.listGetD_binary (encA := encNat) (encL := encList encNat) 0
      (ConcreteInstance.polyTime_initial.comp
        (ComputableInPolyTime.fst ConcreteInstance.encInstance encNat))
      (ComputableInPolyTime.snd ConcreteInstance.encInstance encNat))

end Papers.arxiv_2603_19701
