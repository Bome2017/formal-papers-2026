module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Grigorescu, Ziad Ismaili Alaoui,
   Tamio-Vesa Nakajima, Shayan Shirazi Mofrad, Sebastian Wild, "Space-Efficient Hierholzer for
   Undirected Graphs", arXiv:2608.19081, https://arxiv.org/abs/2608.19081. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19081.ForestMachine
public import Papers.arxiv_2608_19081.FirstVisitSplit

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Auxiliary Data-Movement StepMachines for the Setup Phase

This module defines the linear-time, `O(n)`-word auxiliary `StepMachine`s used by the Setup Phase
(`SetupPhase.lean`): `parentEdgesMachine`, `edgesToAdjMachine`, `weightOneAppendMachine`,
`extractSingleCircuitMachine`, `flatSegsToAdjMachine`, and the prefix-free encoding
`encodeSetupSplit`.
-/

public section

open Set
open scoped Graph Sym2 BigOperators

namespace Papers.arxiv_2608_19081

/-! ### 1. Linear-Time Auxiliary Data-Movement StepMachines -/

section SetupHelpers

/-- Prefix-free encoding of `SetupSplit n = (order, rank, W)`. -/
def encodeSetupSplit {n : ℕ} (sp : SetupSplit n) : List ℕ :=
  encodeFinFun (fun i ↦ (sp.1 i).val) ++
    encodeFinFun (fun v ↦ (sp.2.1 v).val) ++
    encodeFinEdgeLists sp.2.2

/-- `encodeSetupSplit` is prefix-free. -/
theorem encodeSetupSplit_append_inj {n : ℕ} {sp₁ sp₂ : SetupSplit n} {r₁ r₂ : List ℕ}
    (h : encodeSetupSplit sp₁ ++ r₁ = encodeSetupSplit sp₂ ++ r₂) :
    sp₁ = sp₂ ∧ r₁ = r₂ := by
  rcases sp₁ with ⟨o₁, rk₁, w₁⟩
  rcases sp₂ with ⟨o₂, rk₂, w₂⟩
  simp only [encodeSetupSplit, List.append_assoc] at h
  obtain ⟨ho, hrest⟩ := encodeFinFun_append_inj h
  obtain ⟨hr, hrest⟩ := encodeFinFun_append_inj hrest
  obtain ⟨hw, htail⟩ := encodeFinEdgeLists_append_inj hrest
  have ho' : o₁ = o₂ := funext fun i ↦ Fin.ext (congrFun ho i)
  have hr' : rk₁ = rk₂ := funext fun v ↦ Fin.ext (congrFun hr v)
  exact ⟨by rw [ho', hr', hw], htail⟩

/-- `encodeSetupSplit` is injective. -/
theorem encodeSetupSplit_injective {n : ℕ} : Function.Injective (@encodeSetupSplit n) := by
  intro ⟨o₁, r₁, w₁⟩ ⟨o₂, r₂, w₂⟩ h
  simp only [encodeSetupSplit, List.append_assoc] at h
  obtain ⟨ho, hrest⟩ := encodeFinFun_append_inj h
  obtain ⟨hr, hw⟩ := encodeFinFun_append_inj hrest
  have hw' : w₁ = w₂ := by
    have h' : encodeFinEdgeLists w₁ ++ [] = encodeFinEdgeLists w₂ ++ [] := by simpa using hw
    exact (encodeFinEdgeLists_append_inj h').1
  have ho' : o₁ = o₂ := funext fun i ↦ Fin.ext (congrFun ho i)
  have hr' : r₁ = r₂ := funext fun v ↦ Fin.ext (congrFun hr v)
  rw [ho', hr', hw']

/-- Word length of `encodeSetupSplit`. -/
theorem length_encodeSetupSplit {n : ℕ} (sp : SetupSplit n) :
    (encodeSetupSplit sp).length = 2 * (∑ i : Fin n, (sp.2.2 i).length) + 3 * n := by
  simp only [encodeSetupSplit, List.length_append, length_encodeFinFun, length_encodeFinEdgeLists]
  omega

/-- State of `parentEdgesMachine n`, collecting `parentEdges parent` in `n` steps. -/
structure ParentEdgesState (n : ℕ) where
  /-- Parent-pointer array. -/
  parent : Fin n → Option (Fin n)
  /-- Countdown cursor `rem` from `n` down to `0`. -/
  rem : ℕ
  /-- Accumulated edges for indices `≥ rem`. -/
  acc : List (Fin n × Fin n)

/-- Prefix-free injective word serialization of `ParentEdgesState n`. -/
def encodeParentEdgesState {n : ℕ} (st : ParentEdgesState n) : List ℕ :=
  st.rem :: encodeFinFun (fun v ↦ encodeOptFin (st.parent v)) ++ encodeList (encodeEdgeList st.acc)

/-- `encodeParentEdgesState` is injective. -/
theorem encodeParentEdgesState_injective {n : ℕ} :
    Function.Injective (@encodeParentEdgesState n) := by
  intro ⟨p₁, r₁, a₁⟩ ⟨p₂, r₂, a₂⟩ h
  simp only [encodeParentEdgesState, List.cons_append, List.cons.injEq] at h
  obtain ⟨hr, hrest⟩ := h
  obtain ⟨hp, ha⟩ := encodeFinFun_append_inj hrest
  have hp' : p₁ = p₂ := funext fun v ↦ encodeOptFin_injective (congrFun hp v)
  have ha' : a₁ = a₂ := by
    have h' : encodeList (encodeEdgeList a₁) ++ [] = encodeList (encodeEdgeList a₂) ++ [] := by
      simpa using ha
    exact encodeEdgeList_injective (encodeList_append_inj h').1
  rw [hp', hr, ha']

/-- Exact word length of `encodeParentEdgesState`. -/
theorem length_encodeParentEdgesState {n : ℕ} (st : ParentEdgesState n) :
    (encodeParentEdgesState st).length = n + 2 * st.acc.length + 2 := by
  simp only [encodeParentEdgesState, List.cons_append, List.length_cons, List.length_append,
    length_encodeFinFun, length_encodeList, length_encodeEdgeList]
  omega

/-- Explicit `n`-step, `(3n + 2)`-word `StepMachine` computing `parentEdges parent`. -/
@[expose]
def parentEdgesMachine (n : ℕ) :
    StepMachine n (Fin n → Option (Fin n)) (List (Fin n × Fin n)) where
  State := ParentEdgesState n
  encode := encodeParentEdgesState
  encode_injective := encodeParentEdgesState_injective
  init p := { parent := p, rem := n, acc := [] }
  isHalted st := decide (st.rem = 0)
  query _ := .none
  transition st _ :=
    match st.rem with
    | 0 => (st, none)
    | k + 1 =>
      if hk : k < n then
        let u : Fin n := ⟨k, hk⟩
        match st.parent u with
        | some p => ({ st with rem := k, acc := (u, p) :: st.acc }, none)
        | none => ({ st with rem := k }, none)
      else ({ st with rem := k }, none)
  result st := st.acc

/-- Execution theorem for `parentEdgesMachine n`. -/
theorem parentEdgesMachine_executesWithin {n : ℕ} (G : AdjArrayGraph n)
    (parent : Fin n → Option (Fin n)) :
    ∃ sf : ParentEdgesState n,
      (parentEdgesMachine n).ExecutesWithin G parent n (3 * n + 2) sf [] ∧
      (parentEdgesMachine n).result sf = parentEdges parent := by
  have hrun : ∀ k : ℕ, k ≤ n →
      ∀ acc : List (Fin n × Fin n),
        let s0 : ParentEdgesState n := { parent := parent, rem := k, acc := acc }
        let pref := ((List.finRange n).take k).filterMap fun u ↦ (parent u).map fun p ↦ (u, p)
        (parentEdgesMachine n).run G k s0 = ({ s0 with rem := 0, acc := pref ++ acc }, []) ∧
        ∀ t ≤ k, ((parentEdgesMachine n).run G t s0).1.acc.length ≤ k + acc.length := by
    intro k
    induction k with
    | zero =>
      intro _ acc
      refine ⟨by exact StepMachine.run_zero _ _ _, fun t ht ↦ ?_⟩
      rw [Nat.eq_zero_of_le_zero ht]; exact Nat.le_add_left _ _
    | succ k ih =>
      intro hk acc
      have hkn : k < n := Nat.lt_of_succ_le hk
      let u : Fin n := ⟨k, hkn⟩
      let s0 : ParentEdgesState n := { parent := parent, rem := k + 1, acc := acc }
      have hnot : (parentEdgesMachine n).isHalted s0 = false := by simp [parentEdgesMachine, s0]
      have htake : (List.finRange n).take (k + 1) = (List.finRange n).take k ++ [u] := by
        refine List.ext_getElem (by simp; omega) fun j hj _ ↦ ?_
        by_cases hlt : j < k
        · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_take]
        · have hjEq : j = k := by simp only [List.length_take, List.length_finRange] at hj; omega
          subst hjEq; rw [List.getElem_append_right (by simp)]; simp [u]
      cases hp : parent u with
      | none =>
        let s1 : ParentEdgesState n := { s0 with rem := k }
        have hstep : (parentEdgesMachine n).transition s0
            (G.answer ((parentEdgesMachine n).query s0)) = (s1, none) := by
          simp [parentEdgesMachine, s0, s1, hkn, u, hp]
        obtain ⟨h1, h2⟩ := ih (Nat.le_of_lt hkn) acc
        refine ⟨?_, fun t ht ↦ ?_⟩
        · rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
          dsimp only; rw [h1]
          simp [htake, List.filterMap_append, hp]
        · cases t with
          | zero => exact Nat.le_add_left _ _
          | succ t' =>
            rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
            dsimp only
            have := h2 t' (Nat.le_of_succ_le_succ ht)
            dsimp only [s1, s0] at this ⊢; omega
      | some p =>
        let s1 : ParentEdgesState n := { s0 with rem := k, acc := (u, p) :: acc }
        have hstep : (parentEdgesMachine n).transition s0
            (G.answer ((parentEdgesMachine n).query s0)) = (s1, none) := by
          simp [parentEdgesMachine, s0, s1, hkn, u, hp]
        obtain ⟨h1, h2⟩ := ih (Nat.le_of_lt hkn) ((u, p) :: acc)
        refine ⟨?_, fun t ht ↦ ?_⟩
        · rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
          dsimp only; rw [h1]
          simp [htake, List.filterMap_append, hp, List.append_assoc]
        · cases t with
          | zero => exact Nat.le_add_left _ _
          | succ t' =>
            rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
            dsimp only
            have := h2 t' (Nat.le_of_succ_le_succ ht)
            dsimp only [s1, s0] at this ⊢
            simp only [List.length_cons] at this; omega
  obtain ⟨hrunN, hspN⟩ := hrun n (le_refl n) []
  let sf : ParentEdgesState n := { parent := parent, rem := 0, acc := parentEdges parent }
  have htakeN : (List.finRange n).take n = List.finRange n := by simp
  have hrunF : (parentEdgesMachine n).run G n ((parentEdgesMachine n).init parent) = (sf, []) := by
    simpa [parentEdgesMachine, sf, parentEdges_eq, htakeN] using hrunN
  refine ⟨sf, StepMachine.ExecutesWithin.mk hrunF (by simp [parentEdgesMachine, sf]) fun t ht ↦ ?_,
    rfl⟩
  set st : ParentEdgesState n :=
    ((parentEdgesMachine n).run G t { parent := parent, rem := n, acc := [] }).1
  change (encodeParentEdgesState st).length ≤ 3 * n + 2
  rw [length_encodeParentEdgesState st]
  have := hspN t ht
  dsimp only [st]
  simp only [List.length_nil, add_zero] at this
  omega

/-- State of `edgesToAdjMachine n`, inserting an explicit edge list into vertex adjacency lists. -/
structure EdgesToAdjState (n : ℕ) where
  /-- Remaining edges to insert. -/
  rem : List (Fin n × Fin n)
  /-- Adjacency lists built so far. -/
  adj : Fin n → List (Fin n)

/-- Prefix-free injective serialization of `EdgesToAdjState n`. -/
def encodeEdgesToAdjState {n : ℕ} (st : EdgesToAdjState n) : List ℕ :=
  encodeList (encodeEdgeList st.rem) ++ encodeFinList st.adj

/-- `encodeEdgesToAdjState` is injective. -/
theorem encodeEdgesToAdjState_injective {n : ℕ} :
    Function.Injective (@encodeEdgesToAdjState n) := by
  intro ⟨r₁, a₁⟩ ⟨r₂, a₂⟩ h
  obtain ⟨hr, ha⟩ := encodeList_append_inj h
  have ha' : a₁ = a₂ := by
    have h' : encodeFinList a₁ ++ [] = encodeFinList a₂ ++ [] := by simpa using ha
    exact (encodeFinList_append_inj h').1
  exact congrArg₂ EdgesToAdjState.mk (encodeEdgeList_injective hr) ha'

/-- Exact word length of `encodeEdgesToAdjState`. -/
theorem length_encodeEdgesToAdjState {n : ℕ} (st : EdgesToAdjState n) :
    (encodeEdgesToAdjState st).length =
      2 * st.rem.length + (∑ v : Fin n, (st.adj v).length) + n + 1 := by
  simp only [encodeEdgesToAdjState, List.length_append, length_encodeList, length_encodeEdgeList,
    length_encodeFinList]
  omega

/-- Explicit `|E|`-step, `(2|E| + n + 1)`-word `StepMachine` converting an edge list `E` into
symmetric vertex adjacency lists with exact edge counts (`(adj u).count v = edgeCount E u v`). -/
@[expose]
def edgesToAdjMachine (n : ℕ) :
    StepMachine n (List (Fin n × Fin n)) (Fin n → List (Fin n)) where
  State := EdgesToAdjState n
  encode := encodeEdgesToAdjState
  encode_injective := encodeEdgesToAdjState_injective
  init edges := { rem := edges, adj := fun _ ↦ [] }
  isHalted st := st.rem.isEmpty
  query _ := .none
  transition st _ :=
    match st.rem with
    | [] => (st, none)
    | (a, b) :: rest =>
      if a = b then
        ({ rem := rest, adj := Function.update st.adj a (a :: st.adj a) }, none)
      else
        let a1 := Function.update st.adj a (b :: st.adj a)
        ({ rem := rest, adj := Function.update a1 b (a :: a1 b) }, none)
  result st := st.adj

private theorem insertAdj_step {n : ℕ} (adj : Fin n → List (Fin n)) (a b : Fin n) :
    let adj' : Fin n → List (Fin n) :=
      if a = b then Function.update adj a (a :: adj a)
      else Function.update (Function.update adj a (b :: adj a)) b
        (a :: (Function.update adj a (b :: adj a)) b)
    (∀ u v : Fin n, (adj' u).count v = (adj u).count v + if s(a, b) = s(u, v) then 1 else 0) ∧
    (∑ v : Fin n, (adj' v).length) ≤ (∑ v : Fin n, (adj v).length) + 2 := by
  have hsumUpd : ∀ (f : Fin n → List (Fin n)) (x y : Fin n),
      (∑ v : Fin n, (Function.update f x (y :: f x) v).length) =
        (∑ v : Fin n, (f v).length) + 1 := by
    intro f x y
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
      ← Finset.add_sum_erase _ (fun v ↦ (f v).length) (Finset.mem_univ x)]
    have hr : (∑ v ∈ Finset.univ.erase x, (Function.update f x (y :: f x) v).length) =
        ∑ v ∈ Finset.univ.erase x, (f v).length :=
      Finset.sum_congr rfl fun v hv ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
    rw [hr, Function.update_self, List.length_cons]; omega
  dsimp only
  split_ifs with hab
  · subst hab
    refine ⟨fun u v ↦ ?_, by rw [hsumUpd]; omega⟩
    by_cases hua : u = a
    · subst u
      simp only [Function.update_self, List.count_cons, beq_iff_eq]
      by_cases hva : a = v
      · subst hva; simp
      · rw [ite_eq_right hva, ite_eq_right (fun h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h2, _⟩ <;> exact hva h2)]
    · rw [Function.update_of_ne hua, ite_eq_right (fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h1⟩ <;> exact hua h1.symm)]
      omega
  · refine ⟨fun u v ↦ ?_, by rw [hsumUpd, hsumUpd]⟩
    by_cases hub : u = b
    · subst u
      simp only [Function.update_self, List.count_cons, beq_iff_eq,
        Function.update_of_ne (Ne.symm hab)]
      by_cases hva : a = v
      · subst hva; rw [ite_eq_left rfl, ite_eq_left Sym2.eq_swap]
      · rw [ite_eq_right hva, ite_eq_right (fun h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hab h1
          · exact hva h1)]
    · rw [Function.update_of_ne hub]
      by_cases hua : u = a
      · subst u
        simp only [Function.update_self, List.count_cons, beq_iff_eq]
        by_cases hvb : b = v
        · subst hvb; rw [ite_eq_left rfl, ite_eq_left rfl]
        · rw [ite_eq_right hvb, ite_eq_right (fun h ↦ by
            rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact hvb h2
            · exact hab h2.symm)]
      · rw [Function.update_of_ne hua, ite_eq_right (fun h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hua h1.symm
          · exact hub h2.symm)]
        omega

/-- Execution theorem for `edgesToAdjMachine n`. -/
theorem edgesToAdjMachine_executesWithin {n : ℕ} (G : AdjArrayGraph n)
    (edges : List (Fin n × Fin n)) (B : ℕ) (hB : edges.length ≤ B) :
    ∃ sf : EdgesToAdjState n,
      (edgesToAdjMachine n).ExecutesWithin G edges B (2 * B + n + 1) sf [] ∧
      (∀ u v : Fin n, ((edgesToAdjMachine n).result sf u).count v = edgeCount edges u v) ∧
      (∑ v : Fin n, ((edgesToAdjMachine n).result sf v).length) ≤ 2 * edges.length := by
  have hrun : ∀ (rem : List (Fin n × Fin n)) (adj : Fin n → List (Fin n)),
      ∃ sf : EdgesToAdjState n,
        (edgesToAdjMachine n).run G rem.length { rem := rem, adj := adj } = (sf, []) ∧
        sf.rem = [] ∧
        (∀ u v : Fin n, (sf.adj u).count v = (adj u).count v + edgeCount rem u v) ∧
        (∑ v : Fin n, (sf.adj v).length) ≤ (∑ v : Fin n, (adj v).length) + 2 * rem.length ∧
        ∀ t ≤ rem.length,
          let st := ((edgesToAdjMachine n).run G t { rem := rem, adj := adj }).1
          2 * st.rem.length + (∑ v : Fin n, (st.adj v).length) ≤
            2 * rem.length + (∑ v : Fin n, (adj v).length) := by
    intro rem
    induction rem with
    | nil =>
      intro adj
      refine ⟨{ rem := [], adj := adj }, rfl, rfl,
        fun u v ↦ by simp [edgeCount_nil], by simp, fun t ht ↦ ?_⟩
      rw [Nat.eq_zero_of_le_zero ht]; exact le_refl _
    | cons e rest ih =>
      intro adj
      rcases e with ⟨a, b⟩
      let s0 : EdgesToAdjState n := { rem := (a, b) :: rest, adj := adj }
      have hnot : (edgesToAdjMachine n).isHalted s0 = false := by simp [edgesToAdjMachine, s0]
      let adj' : Fin n → List (Fin n) :=
        if a = b then Function.update adj a (a :: adj a)
        else Function.update (Function.update adj a (b :: adj a)) b
          (a :: (Function.update adj a (b :: adj a)) b)
      have hstep : (edgesToAdjMachine n).transition s0
          (G.answer ((edgesToAdjMachine n).query s0)) = ({ rem := rest, adj := adj' }, none) := by
        simp only [edgesToAdjMachine, s0, adj']; split_ifs <;> rfl
      obtain ⟨hcnt, hsum⟩ := insertAdj_step adj a b
      have hsum' : (∑ v : Fin n, (adj' v).length) ≤ (∑ v : Fin n, (adj v).length) + 2 := hsum
      obtain ⟨sf, hr, hnil, hcf, hsf, hsp⟩ := ih adj'
      refine ⟨sf, ?_, hnil, fun u v ↦ ?_, by rw [List.length_cons]; omega, fun t ht ↦ ?_⟩
      · rw [List.length_cons, StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
        dsimp only; exact hr
      · rw [hcf u v, hcnt u v, edgeCount_cons]; dsimp only; omega
      · cases t with
        | zero => exact le_refl _
        | succ t' =>
          rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
          dsimp only
          have h1 := hsp t' (Nat.le_of_succ_le_succ ht)
          simp only [List.length_cons]; omega
  obtain ⟨sf, hr, hnil, hcf, hsf, hsp⟩ := hrun edges (fun _ ↦ [])
  refine ⟨sf, (StepMachine.ExecutesWithin.mk hr (by simp [edgesToAdjMachine, hnil])
    fun t ht ↦ ?_).mono hB (le_refl _),
    fun u v ↦ by simpa [edgesToAdjMachine] using hcf u v,
    by simpa [edgesToAdjMachine] using hsf⟩
  set st : EdgesToAdjState n :=
    ((edgesToAdjMachine n).run G t { rem := edges, adj := fun _ ↦ [] }).1
  change (encodeEdgesToAdjState st).length ≤ 2 * B + n + 1
  rw [length_encodeEdgesToAdjState st]
  have h1 := hsp t ht
  dsimp only [st]
  simp only [List.length_nil, Finset.sum_const_zero, add_zero] at h1
  omega

/-- State of `weightOneAppendMachine n`, converting two unweighted edge lists `(L₁, L₂)` into a
single unit-weight `List (WeightedEdge n)`. -/
structure WeightOneState (n : ℕ) where
  /-- Remaining edges of `L₁`. -/
  rem1 : List (Fin n × Fin n)
  /-- Remaining edges of `L₂`. -/
  rem2 : List (Fin n × Fin n)
  /-- Accumulated unit-weight edges. -/
  acc : List (WeightedEdge n)

/-- Prefix-free injective serialization of `WeightOneState n`. -/
def encodeWeightOneState {n : ℕ} (st : WeightOneState n) : List ℕ :=
  encodeList (encodeEdgeList st.rem1) ++
    encodeList (encodeEdgeList st.rem2) ++
    encodeList (encodeWeightedEdgeList st.acc)

/-- `encodeWeightOneState` is injective. -/
theorem encodeWeightOneState_injective {n : ℕ} : Function.Injective (@encodeWeightOneState n) := by
  intro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
  simp only [encodeWeightOneState, List.append_assoc] at h
  obtain ⟨ha, hrest⟩ := encodeList_append_inj h
  obtain ⟨hb, hc⟩ := encodeList_append_inj hrest
  have hc' : encodeWeightedEdgeList c₁ = encodeWeightedEdgeList c₂ := by
    have h' : encodeList (encodeWeightedEdgeList c₁) ++ [] =
        encodeList (encodeWeightedEdgeList c₂) ++ [] := by simpa using hc
    exact (encodeList_append_inj h').1
  rw [encodeEdgeList_injective ha, encodeEdgeList_injective hb,
    encodeWeightedEdgeList_injective hc']

/-- Exact word length of `encodeWeightOneState`. -/
theorem length_encodeWeightOneState {n : ℕ} (st : WeightOneState n) :
    (encodeWeightOneState st).length =
      2 * st.rem1.length + 2 * st.rem2.length + 3 * st.acc.length + 3 := by
  simp only [encodeWeightOneState, List.length_append, length_encodeList, length_encodeEdgeList,
    length_encodeWeightedEdgeList]
  omega

/-- Explicit `(|L₁| + |L₂|)`-step `StepMachine` merging two unweighted edge lists into unit-weight
`WeightedEdge`s for `hierholzerMachine n`. -/
@[expose]
def weightOneAppendMachine (n : ℕ) :
    StepMachine n (List (Fin n × Fin n) × List (Fin n × Fin n)) (List (WeightedEdge n)) where
  State := WeightOneState n
  encode := encodeWeightOneState
  encode_injective := encodeWeightOneState_injective
  init p := { rem1 := p.1, rem2 := p.2, acc := [] }
  isHalted st := st.rem1.isEmpty && st.rem2.isEmpty
  query _ := .none
  transition st _ :=
    match st.rem1 with
    | (a, b) :: rest => ({ st with rem1 := rest, acc := (a, b, 1) :: st.acc }, none)
    | [] =>
      match st.rem2 with
      | (a, b) :: rest => ({ st with rem2 := rest, acc := (a, b, 1) :: st.acc }, none)
      | [] => (st, none)
  result st := st.acc

/-- Execution theorem for `weightOneAppendMachine n`. -/
theorem weightOneAppendMachine_executesWithin {n : ℕ} (G : AdjArrayGraph n)
    (L₁ L₂ : List (Fin n × Fin n)) (B : ℕ) (hB : L₁.length + L₂.length ≤ B) :
    ∃ sf : WeightOneState n,
      (weightOneAppendMachine n).ExecutesWithin G (L₁, L₂) B (3 * B + 3) sf [] ∧
      ((weightOneAppendMachine n).result sf).length = L₁.length + L₂.length ∧
      (∀ x y : Fin n,
        edgeCount (stripWeights ((weightOneAppendMachine n).result sf)) x y =
          edgeCount L₁ x y + edgeCount L₂ x y) ∧
      (∀ v : Fin n,
        edgeListDegree (stripWeights ((weightOneAppendMachine n).result sf)) v =
          edgeListDegree L₁ v + edgeListDegree L₂ v) := by
  have hrun2 : ∀ (r₂ : List (Fin n × Fin n)) (acc : List (WeightedEdge n)),
      let s0 : WeightOneState n := { rem1 := [], rem2 := r₂, acc := acc }
      let out := r₂.reverse.map (fun e ↦ (e.1, e.2, 1)) ++ acc
      (weightOneAppendMachine n).run G r₂.length s0 = ({ rem1 := [], rem2 := [], acc := out }, []) ∧
      ∀ t ≤ r₂.length,
        let st := ((weightOneAppendMachine n).run G t s0).1
        st.rem1 = [] ∧ st.rem2.length + st.acc.length = r₂.length + acc.length := by
    intro r₂
    induction r₂ with
    | nil =>
      intro acc
      refine ⟨by exact StepMachine.run_zero _ _ _, fun t ht ↦ ?_⟩
      rw [Nat.eq_zero_of_le_zero ht]; exact ⟨rfl, rfl⟩
    | cons e rest ih =>
      intro acc
      rcases e with ⟨a, b⟩
      let s0 : WeightOneState n := { rem1 := [], rem2 := (a, b) :: rest, acc := acc }
      have hnot : (weightOneAppendMachine n).isHalted s0 = false := by
        simp [weightOneAppendMachine, s0]
      let s1 : WeightOneState n := { rem1 := [], rem2 := rest, acc := (a, b, 1) :: acc }
      have hstep : (weightOneAppendMachine n).transition s0
          (G.answer ((weightOneAppendMachine n).query s0)) = (s1, none) := by
        simp [weightOneAppendMachine, s0, s1]
      obtain ⟨hr, hsp⟩ := ih ((a, b, 1) :: acc)
      refine ⟨?_, fun t ht ↦ ?_⟩
      · rw [List.length_cons, StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
        dsimp only; rw [hr]
        simp [List.reverse_cons, List.map_append, List.append_assoc]
      · cases t with
        | zero => exact ⟨rfl, rfl⟩
        | succ t' =>
          rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
          dsimp only
          obtain ⟨h1, h2⟩ := hsp t' (Nat.le_of_succ_le_succ ht)
          dsimp only [s1, s0] at h1 h2 ⊢
          exact ⟨h1, by simp only [List.length_cons] at h2 ⊢; omega⟩
  have hrun1 : ∀ (r₁ : List (Fin n × Fin n)) (acc : List (WeightedEdge n)),
      let s0 : WeightOneState n := { rem1 := r₁, rem2 := L₂, acc := acc }
      let out := r₁.reverse.map (fun e ↦ (e.1, e.2, 1)) ++ acc
      (weightOneAppendMachine n).run G r₁.length s0 = ({ rem1 := [], rem2 := L₂, acc := out }, []) ∧
      ∀ t ≤ r₁.length,
        let st := ((weightOneAppendMachine n).run G t s0).1
        st.rem2 = L₂ ∧ st.rem1.length + st.acc.length = r₁.length + acc.length := by
    intro r₁
    induction r₁ with
    | nil =>
      intro acc
      refine ⟨by exact StepMachine.run_zero _ _ _, fun t ht ↦ ?_⟩
      rw [Nat.eq_zero_of_le_zero ht]; exact ⟨rfl, rfl⟩
    | cons e rest ih =>
      intro acc
      rcases e with ⟨a, b⟩
      let s0 : WeightOneState n := { rem1 := (a, b) :: rest, rem2 := L₂, acc := acc }
      have hnot : (weightOneAppendMachine n).isHalted s0 = false := by
        simp [weightOneAppendMachine, s0]
      let s1 : WeightOneState n := { rem1 := rest, rem2 := L₂, acc := (a, b, 1) :: acc }
      have hstep : (weightOneAppendMachine n).transition s0
          (G.answer ((weightOneAppendMachine n).query s0)) = (s1, none) := by
        simp [weightOneAppendMachine, s0, s1]
      obtain ⟨hr, hsp⟩ := ih ((a, b, 1) :: acc)
      refine ⟨?_, fun t ht ↦ ?_⟩
      · rw [List.length_cons, StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
        dsimp only; rw [hr]
        simp [List.reverse_cons, List.map_append, List.append_assoc]
      · cases t with
        | zero => exact ⟨rfl, rfl⟩
        | succ t' =>
          rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
          dsimp only
          obtain ⟨h1, h2⟩ := hsp t' (Nat.le_of_succ_le_succ ht)
          dsimp only [s1, s0] at h1 h2 ⊢
          exact ⟨h1, by simp only [List.length_cons] at h2 ⊢; omega⟩
  obtain ⟨hr1, hsp1⟩ := hrun1 L₁ []
  let midAcc := L₁.reverse.map (fun e ↦ (e.1, e.2, 1))
  have hr1' : (weightOneAppendMachine n).run G L₁.length
      ((weightOneAppendMachine n).init (L₁, L₂)) =
      ({ rem1 := [], rem2 := L₂, acc := midAcc }, []) := by
    simpa [weightOneAppendMachine, midAcc] using hr1
  obtain ⟨hr2, hsp2⟩ := hrun2 L₂ midAcc
  let outAcc := L₂.reverse.map (fun e ↦ (e.1, e.2, 1)) ++ midAcc
  let sf : WeightOneState n := { rem1 := [], rem2 := [], acc := outAcc }
  have hrunTot : (weightOneAppendMachine n).run G (L₁.length + L₂.length)
      ((weightOneAppendMachine n).init (L₁, L₂)) = (sf, []) := by
    rw [StepMachine.run_add (weightOneAppendMachine n) G L₁.length L₂.length _, hr1']
    dsimp only; rw [hr2]; rfl
  have hstripRev : ∀ l : List (Fin n × Fin n),
      stripWeights (l.reverse.map fun e ↦ (e.1, e.2, 1)) = l.reverse := by
    intro l
    induction l with
    | nil => simp [stripWeights_nil]
    | cons e t ih =>
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        stripWeights_append, stripWeights_cons, stripWeights_nil, ih]
  have hedgeCountRev : ∀ (l : List (Fin n × Fin n)) (x y : Fin n),
      edgeCount l.reverse x y = edgeCount l x y := by
    intro l x y
    induction l with
    | nil => simp [edgeCount_nil]
    | cons e t ih =>
      rw [List.reverse_cons, edgeCount_append, edgeCount_cons, edgeCount_cons, edgeCount_nil, ih]
      omega
  have hdegRev : ∀ (l : List (Fin n × Fin n)) (v : Fin n),
      edgeListDegree l.reverse v = edgeListDegree l v := by
    intro l v
    induction l with
    | nil => simp [edgeListDegree_nil]
    | cons e t ih =>
      rw [List.reverse_cons, edgeListDegree_append, edgeListDegree_cons, edgeListDegree_cons,
        edgeListDegree_nil, ih]
      omega
  have hspTot : ∀ t ≤ L₁.length + L₂.length,
      (weightOneAppendMachine n).wordSize
        ((weightOneAppendMachine n).run G t ((weightOneAppendMachine n).init (L₁, L₂))).1 ≤
      3 * B + 3 := by
    intro t ht
    by_cases hle : t ≤ L₁.length
    · set st : WeightOneState n :=
        ((weightOneAppendMachine n).run G t { rem1 := L₁, rem2 := L₂, acc := [] }).1
      change (encodeWeightOneState st).length ≤ 3 * B + 3
      rw [length_encodeWeightOneState st]
      obtain ⟨h1, h2⟩ := hsp1 t hle
      dsimp only [st]
      rw [h1]
      simp only [List.length_nil, add_zero] at h2 ⊢; omega
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show L₁.length ≤ t by omega)
      rw [StepMachine.run_add (weightOneAppendMachine n) G L₁.length d _, hr1']
      dsimp only
      set st : WeightOneState n :=
        ((weightOneAppendMachine n).run G d { rem1 := [], rem2 := L₂, acc := midAcc }).1
      change (encodeWeightOneState st).length ≤ 3 * B + 3
      rw [length_encodeWeightOneState st]
      obtain ⟨h1, h2⟩ := hsp2 d (by omega)
      dsimp only [st]
      rw [h1]
      have hmid : midAcc.length = L₁.length := by simp [midAcc]
      simp only [List.length_nil] at h2 ⊢; omega
  refine ⟨sf, (StepMachine.ExecutesWithin.mk hrunTot (by simp [weightOneAppendMachine, sf])
    hspTot).mono hB (le_refl _), ?_, fun x y ↦ ?_, fun v ↦ ?_⟩
  · change outAcc.length = L₁.length + L₂.length
    simp only [outAcc, midAcc, List.length_append, List.length_map, List.length_reverse]; omega
  · change edgeCount (stripWeights outAcc) x y = _
    simp only [outAcc, midAcc, stripWeights_append, hstripRev, edgeCount_append, hedgeCountRev]
    omega
  · change edgeListDegree (stripWeights outAcc) v = _
    simp only [outAcc, midAcc, stripWeights_append, hstripRev, edgeListDegree_append, hdegRev]
    omega

/-- State of `extractSingleCircuitMachine n`, stripping IDs and weights from the unique circuit
produced by `hierholzerMachine n` on a connected sparse graph. -/
structure ExtractCircuitState (n : ℕ) where
  /-- Phase `0` = strip & reverse `remId` into `revAcc`, `1` = reverse `revAcc` into `acc`,
  `2` = halted. -/
  phase : ℕ
  /-- Start vertex of the circuit. -/
  startV : Fin n
  /-- Remaining `IdEdge`s in Phase 0. -/
  remId : List (IdEdge n)
  /-- Reversed stripped edges. -/
  revAcc : List (Fin n × Fin n)
  /-- Forward stripped circuit. -/
  acc : List (Fin n × Fin n)

/-- Prefix-free injective serialization of `ExtractCircuitState n`. -/
def encodeExtractCircuitState {n : ℕ} (st : ExtractCircuitState n) : List ℕ :=
  [st.phase, st.startV.val] ++
    encodeList (encodeIdEdgeList st.remId) ++
    encodeList (encodeEdgeList st.revAcc) ++
    encodeList (encodeEdgeList st.acc)

/-- `encodeExtractCircuitState` is injective. -/
theorem encodeExtractCircuitState_injective {n : ℕ} :
    Function.Injective (@encodeExtractCircuitState n) := by
  intro ⟨p₁, v₁, r₁, ra₁, a₁⟩ ⟨p₂, v₂, r₂, ra₂, a₂⟩ h
  simp only [encodeExtractCircuitState, List.cons_append, List.nil_append, List.cons.injEq] at h
  obtain ⟨hp, hv, hrest⟩ := h
  simp only [List.append_assoc] at hrest
  obtain ⟨hr, hrest⟩ := encodeList_append_inj hrest
  obtain ⟨hra, ha⟩ := encodeList_append_inj hrest
  have ha' : encodeEdgeList a₁ = encodeEdgeList a₂ := by
    have h' : encodeList (encodeEdgeList a₁) ++ [] = encodeList (encodeEdgeList a₂) ++ [] := by
      simpa using ha
    exact (encodeList_append_inj h').1
  rw [hp, Fin.ext hv, encodeIdEdgeList_injective hr, encodeEdgeList_injective hra,
    encodeEdgeList_injective ha']

/-- Exact word length of `encodeExtractCircuitState`. -/
theorem length_encodeExtractCircuitState {n : ℕ} (st : ExtractCircuitState n) :
    (encodeExtractCircuitState st).length =
      4 * st.remId.length + 2 * st.revAcc.length + 2 * st.acc.length + 5 := by
  simp only [encodeExtractCircuitState, List.length_append, List.length_cons, List.length_nil,
    length_encodeList, length_encodeIdEdgeList, length_encodeEdgeList]
  omega

/-- Explicit `O(|C|)`-step `StepMachine` extracting `(c.1, stripIdWeights c.2)` from a singleton
circuit list `[c]` (requires `0 < n` via fallback vertex `v0 : Fin n`). -/
@[expose]
def extractSingleCircuitMachine {n : ℕ} (v0 : Fin n) :
    StepMachine n (List (Fin n × List (IdEdge n))) (Fin n × List (Fin n × Fin n)) where
  State := ExtractCircuitState n
  encode := encodeExtractCircuitState
  encode_injective := encodeExtractCircuitState_injective
  init cs :=
    match cs with
    | (r, l) :: _ => { phase := 0, startV := r, remId := l, revAcc := [], acc := [] }
    | [] => { phase := 2, startV := v0, remId := [], revAcc := [], acc := [] }
  isHalted st := decide (st.phase = 2)
  query _ := .none
  transition st _ :=
    if st.phase = 0 then
      match st.remId with
      | [] => ({ st with phase := 1 }, none)
      | (a, b, _, _) :: rest => ({ st with remId := rest, revAcc := (a, b) :: st.revAcc }, none)
    else if st.phase = 1 then
      match st.revAcc with
      | [] => ({ st with phase := 2 }, none)
      | e :: rest => ({ st with revAcc := rest, acc := e :: st.acc }, none)
    else (st, none)
  result st := (st.startV, st.acc)

/-- Execution theorem for `extractSingleCircuitMachine`. -/
theorem extractSingleCircuitMachine_executesWithin {n : ℕ} (v0 : Fin n) (G : AdjArrayGraph n)
    (r : Fin n) (l : List (IdEdge n)) (B : ℕ) (hB : l.length ≤ B) :
    ∃ sf : ExtractCircuitState n,
      (extractSingleCircuitMachine v0).ExecutesWithin G [(r, l)] (2 * B + 2) (4 * B + 5) sf [] ∧
      (extractSingleCircuitMachine v0).result sf = (r, stripIdWeights l) := by
  have hph0 : ∀ (rm : List (IdEdge n)) (ra : List (Fin n × Fin n)),
      let s0 : ExtractCircuitState n :=
        { phase := 0, startV := r, remId := rm, revAcc := ra, acc := [] }
      (extractSingleCircuitMachine v0).run G (rm.length + 1) s0 =
        ({ s0 with phase := 1, remId := [], revAcc := (stripIdWeights rm).reverse ++ ra }, []) ∧
      ∀ t ≤ rm.length + 1,
        let st := ((extractSingleCircuitMachine v0).run G t s0).1
        st.acc = [] ∧ st.remId.length + st.revAcc.length = rm.length + ra.length := by
    intro rm
    induction rm with
    | nil =>
      intro ra
      let s0 : ExtractCircuitState n :=
        { phase := 0, startV := r, remId := [], revAcc := ra, acc := [] }
      have hnot : (extractSingleCircuitMachine v0).isHalted s0 = false := by
        simp [extractSingleCircuitMachine, s0]
      have hstep : (extractSingleCircuitMachine v0).transition s0
          (G.answer ((extractSingleCircuitMachine v0).query s0)) =
          ({ s0 with phase := 1 }, none) := by
        simp [extractSingleCircuitMachine, s0]
      refine ⟨?_, fun t ht ↦ ?_⟩
      · rw [List.length_nil, Nat.zero_add, StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
        change ({ s0 with phase := 1 }, []) = _
        simp only [s0, stripIdWeights_nil, List.reverse_nil, List.nil_append]; rfl
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using ht) with rfl | rfl
        · exact ⟨rfl, rfl⟩
        · rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
          exact ⟨rfl, rfl⟩
    | cons e rest ih =>
      intro ra
      rcases e with ⟨a, b, eid, wt⟩
      let s0 : ExtractCircuitState n :=
        { phase := 0, startV := r, remId := (a, b, eid, wt) :: rest, revAcc := ra, acc := [] }
      have hnot : (extractSingleCircuitMachine v0).isHalted s0 = false := by
        simp [extractSingleCircuitMachine, s0]
      let s1 : ExtractCircuitState n := { s0 with remId := rest, revAcc := (a, b) :: ra }
      have hstep : (extractSingleCircuitMachine v0).transition s0
          (G.answer ((extractSingleCircuitMachine v0).query s0)) = (s1, none) := by
        simp [extractSingleCircuitMachine, s0, s1]
      obtain ⟨hr, hsp⟩ := ih ((a, b) :: ra)
      refine ⟨?_, fun t ht ↦ ?_⟩
      · rw [List.length_cons, Nat.add_right_comm, StepMachine.run_succ_of_not_halted _ _ _ hnot,
          hstep]
        dsimp only; rw [hr]
        simp [stripIdWeights_cons, List.reverse_cons, List.append_assoc]
      · cases t with
        | zero => exact ⟨rfl, rfl⟩
        | succ t' =>
          rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
          dsimp only
          obtain ⟨h1, h2⟩ := hsp t' (by simp only [List.length_cons] at ht; omega)
          dsimp only [s1, s0] at h1 h2 ⊢
          exact ⟨h1, by simp only [List.length_cons] at h2 ⊢; omega⟩
  have hph1 : ∀ (ra ac : List (Fin n × Fin n)),
      let s0 : ExtractCircuitState n :=
        { phase := 1, startV := r, remId := [], revAcc := ra, acc := ac }
      (extractSingleCircuitMachine v0).run G (ra.length + 1) s0 =
        ({ s0 with phase := 2, revAcc := [], acc := ra.reverse ++ ac }, []) ∧
      ∀ t ≤ ra.length + 1,
        let st := ((extractSingleCircuitMachine v0).run G t s0).1
        st.remId = [] ∧ st.revAcc.length + st.acc.length = ra.length + ac.length := by
    intro ra
    induction ra with
    | nil =>
      intro ac
      let s0 : ExtractCircuitState n :=
        { phase := 1, startV := r, remId := [], revAcc := [], acc := ac }
      have hnot : (extractSingleCircuitMachine v0).isHalted s0 = false := by
        simp [extractSingleCircuitMachine, s0]
      have hstep : (extractSingleCircuitMachine v0).transition s0
          (G.answer ((extractSingleCircuitMachine v0).query s0)) =
          ({ s0 with phase := 2 }, none) := by
        simp [extractSingleCircuitMachine, s0]
      refine ⟨?_, fun t ht ↦ ?_⟩
      · rw [List.length_nil, Nat.zero_add, StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
        change ({ s0 with phase := 2 }, []) = _
        simp only [s0, List.reverse_nil, List.nil_append]; rfl
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using ht) with rfl | rfl
        · exact ⟨rfl, rfl⟩
        · rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
          exact ⟨rfl, rfl⟩
    | cons e rest ih =>
      intro ac
      let s0 : ExtractCircuitState n :=
        { phase := 1, startV := r, remId := [], revAcc := e :: rest, acc := ac }
      have hnot : (extractSingleCircuitMachine v0).isHalted s0 = false := by
        simp [extractSingleCircuitMachine, s0]
      let s1 : ExtractCircuitState n := { s0 with revAcc := rest, acc := e :: ac }
      have hstep : (extractSingleCircuitMachine v0).transition s0
          (G.answer ((extractSingleCircuitMachine v0).query s0)) = (s1, none) := by
        simp [extractSingleCircuitMachine, s0, s1]
      obtain ⟨hr, hsp⟩ := ih (e :: ac)
      refine ⟨?_, fun t ht ↦ ?_⟩
      · rw [List.length_cons, Nat.add_right_comm, StepMachine.run_succ_of_not_halted _ _ _ hnot,
          hstep]
        dsimp only; rw [hr]
        simp [List.reverse_cons, List.append_assoc]
      · cases t with
        | zero => exact ⟨rfl, rfl⟩
        | succ t' =>
          rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
          dsimp only
          obtain ⟨h1, h2⟩ := hsp t' (by simp only [List.length_cons] at ht; omega)
          dsimp only [s1, s0] at h1 h2 ⊢
          exact ⟨h1, by simp only [List.length_cons] at h2 ⊢; omega⟩
  obtain ⟨hr0, hsp0⟩ := hph0 l []
  obtain ⟨hr1, hsp1⟩ := hph1 (stripIdWeights l).reverse []
  let sMid : ExtractCircuitState n :=
    { phase := 1, startV := r, remId := [], revAcc := (stripIdWeights l).reverse, acc := [] }
  let sf : ExtractCircuitState n :=
    { phase := 2, startV := r, remId := [], revAcc := [], acc := stripIdWeights l }
  have hrun0 : (extractSingleCircuitMachine v0).run G (l.length + 1)
      ((extractSingleCircuitMachine v0).init [(r, l)]) = (sMid, []) := by
    simpa [extractSingleCircuitMachine, sMid] using hr0
  have hrun1 : (extractSingleCircuitMachine v0).run G (l.length + 1) sMid = (sf, []) := by
    rw [List.length_reverse, length_stripIdWeights, List.reverse_reverse, List.append_nil] at hr1
    exact hr1
  have hrunTot : (extractSingleCircuitMachine v0).run G ((l.length + 1) + (l.length + 1))
      ((extractSingleCircuitMachine v0).init [(r, l)]) = (sf, []) := by
    rw [StepMachine.run_add (extractSingleCircuitMachine v0) G (l.length + 1) (l.length + 1) _,
      hrun0]
    dsimp only; rw [hrun1]; rfl
  refine ⟨sf, (StepMachine.ExecutesWithin.mk hrunTot (by simp [extractSingleCircuitMachine, sf])
    fun t ht ↦ ?_).mono (by omega) (le_refl _), rfl⟩
  by_cases h1 : t ≤ l.length + 1
  · set st : ExtractCircuitState n :=
      ((extractSingleCircuitMachine v0).run G t
        { phase := 0, startV := r, remId := l, revAcc := [], acc := [] }).1
    change (encodeExtractCircuitState st).length ≤ 4 * B + 5
    rw [length_encodeExtractCircuitState st]
    obtain ⟨ha, hb⟩ := hsp0 t h1
    dsimp only [st]
    rw [ha]
    simp only [List.length_nil, add_zero] at hb ⊢; omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show l.length + 1 ≤ t by omega)
    rw [StepMachine.run_add (extractSingleCircuitMachine v0) G (l.length + 1) d _, hrun0]
    dsimp only
    set st : ExtractCircuitState n := ((extractSingleCircuitMachine v0).run G d sMid).1
    change (encodeExtractCircuitState st).length ≤ 4 * B + 5
    rw [length_encodeExtractCircuitState st]
    obtain ⟨ha, hb⟩ := hsp1 d (by simp only [List.length_reverse, length_stripIdWeights]; omega)
    dsimp only [st, sMid]
    rw [ha]
    simp only [List.length_nil, List.length_reverse, length_stripIdWeights, add_zero] at hb ⊢
    omega

/-- State of `flatSegsToAdjMachine n`, inserting all edges across `W : Fin n → List (Fin n × Fin n)`
into symmetric adjacency lists in `(∑ i, (W i).length) + n` steps. -/
structure FlatSegsState (n : ℕ) where
  /-- Current segment index `0 ≤ curIdx ≤ n`. -/
  curIdx : ℕ
  /-- Remaining edges in the active segment. -/
  segs : Fin n → List (Fin n × Fin n)
  /-- Symmetric adjacency lists being built. -/
  adj : Fin n → List (Fin n)

/-- Prefix-free injective serialization of `FlatSegsState n`. -/
def encodeFlatSegsState {n : ℕ} (st : FlatSegsState n) : List ℕ :=
  st.curIdx :: encodeFinEdgeLists st.segs ++ encodeFinList st.adj

/-- `encodeFlatSegsState` is injective. -/
theorem encodeFlatSegsState_injective {n : ℕ} : Function.Injective (@encodeFlatSegsState n) := by
  intro ⟨c₁, s₁, a₁⟩ ⟨c₂, s₂, a₂⟩ h
  simp only [encodeFlatSegsState, List.cons_append, List.cons.injEq] at h
  obtain ⟨hc, hrest⟩ := h
  obtain ⟨hs, ha⟩ := encodeFinEdgeLists_append_inj hrest
  have ha' : a₁ = a₂ := by
    have h' : encodeFinList a₁ ++ [] = encodeFinList a₂ ++ [] := by simpa using ha
    exact (encodeFinList_append_inj h').1
  rw [hc, hs, ha']

/-- Exact word length of `encodeFlatSegsState`. -/
theorem length_encodeFlatSegsState {n : ℕ} (st : FlatSegsState n) :
    (encodeFlatSegsState st).length =
      2 * (∑ i : Fin n, (st.segs i).length) + (∑ v : Fin n, (st.adj v).length) + 2 * n + 1 := by
  simp only [encodeFlatSegsState, List.cons_append, List.length_cons, List.length_append,
    length_encodeFinEdgeLists, length_encodeFinList]
  omega

/-- Explicit `StepMachine` converting `W : Fin n → List (Fin n × Fin n)` into symmetric adjacency
lists matching `edgeCount ((List.finRange n).flatMap W)` in `(∑ i, (W i).length) + n` steps. -/
@[expose]
def flatSegsToAdjMachine (n : ℕ) :
    StepMachine n (Fin n → List (Fin n × Fin n)) (Fin n → List (Fin n)) where
  State := FlatSegsState n
  encode := encodeFlatSegsState
  encode_injective := encodeFlatSegsState_injective
  init W := { curIdx := 0, segs := W, adj := fun _ ↦ [] }
  isHalted st := decide (n ≤ st.curIdx)
  query _ := .none
  transition st _ :=
    if h : st.curIdx < n then
      let i : Fin n := ⟨st.curIdx, h⟩
      match st.segs i with
      | [] => ({ st with curIdx := st.curIdx + 1 }, none)
      | (a, b) :: rest =>
        let segs' := Function.update st.segs i rest
        let adj' :=
          if a = b then Function.update st.adj a (a :: st.adj a)
          else Function.update (Function.update st.adj a (b :: st.adj a)) b
            (a :: (Function.update st.adj a (b :: st.adj a)) b)
        ({ st with segs := segs', adj := adj' }, none)
    else (st, none)
  result st := st.adj

private theorem flatSegs_row_run {n : ℕ} (G : AdjArrayGraph n) (i : Fin n) :
    ∀ (l : List (Fin n × Fin n)) (segs : Fin n → List (Fin n × Fin n))
      (adj : Fin n → List (Fin n)),
      segs i = l →
      ∃ adj' : Fin n → List (Fin n),
        (flatSegsToAdjMachine n).run G (l.length + 1)
          { curIdx := i.val, segs := segs, adj := adj } =
          ({ curIdx := i.val + 1, segs := Function.update segs i [], adj := adj' }, []) ∧
        (∀ u v : Fin n, (adj' u).count v = (adj u).count v + edgeCount l u v) ∧
        (∑ v : Fin n, (adj' v).length) ≤ (∑ v : Fin n, (adj v).length) + 2 * l.length ∧
        ∀ t ≤ l.length + 1,
          let st := ((flatSegsToAdjMachine n).run G t
            { curIdx := i.val, segs := segs, adj := adj }).1
          2 * (∑ j : Fin n, (st.segs j).length) + (∑ v : Fin n, (st.adj v).length) ≤
            2 * (∑ j : Fin n, (segs j).length) + (∑ v : Fin n, (adj v).length) := by
  intro l
  induction l with
  | nil =>
    intro segs adj hsi
    let s0 : FlatSegsState n := { curIdx := i.val, segs := segs, adj := adj }
    have hnot : (flatSegsToAdjMachine n).isHalted s0 = false := by
      simp [flatSegsToAdjMachine, s0, Nat.not_le.mpr i.isLt]
    have hstep : (flatSegsToAdjMachine n).transition s0
        (G.answer ((flatSegsToAdjMachine n).query s0)) =
        ({ s0 with curIdx := i.val + 1 }, none) := by
      simp [flatSegsToAdjMachine, s0, i.isLt, hsi]
    have hupd : Function.update segs i [] = segs := by
      funext j; by_cases hj : j = i
      · subst hj; rw [Function.update_self, hsi]
      · rw [Function.update_of_ne hj]
    refine ⟨adj, ?_, fun u v ↦ by simp [edgeCount_nil], by simp, fun t ht ↦ ?_⟩
    · rw [List.length_nil, Nat.zero_add, StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
      change ({ s0 with curIdx := i.val + 1 }, []) = _
      simp only [s0, hupd]; rfl
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using ht) with rfl | rfl
      · exact le_refl _
      · rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
        exact le_refl _
  | cons e rest ih =>
    intro segs adj hsi
    rcases e with ⟨a, b⟩
    let s0 : FlatSegsState n := { curIdx := i.val, segs := segs, adj := adj }
    have hnot : (flatSegsToAdjMachine n).isHalted s0 = false := by
      simp [flatSegsToAdjMachine, s0, Nat.not_le.mpr i.isLt]
    let segs1 := Function.update segs i rest
    let adj1 : Fin n → List (Fin n) :=
      if a = b then Function.update adj a (a :: adj a)
      else Function.update (Function.update adj a (b :: adj a)) b
        (a :: (Function.update adj a (b :: adj a)) b)
    have hstep : (flatSegsToAdjMachine n).transition s0
        (G.answer ((flatSegsToAdjMachine n).query s0)) =
        ({ curIdx := i.val, segs := segs1, adj := adj1 }, none) := by
      simp [flatSegsToAdjMachine, s0, i.isLt, hsi, segs1, adj1]
    have hsumSegs : (∑ j : Fin n, (segs1 j).length) + 1 = ∑ j : Fin n, (segs j).length := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ (fun j ↦ (segs j).length) (Finset.mem_univ i)]
      have hr : (∑ j ∈ Finset.univ.erase i, (segs1 j).length) =
          ∑ j ∈ Finset.univ.erase i, (segs j).length :=
        Finset.sum_congr rfl fun j hj ↦ by
          dsimp only [segs1]; rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hr]; dsimp only [segs1]; rw [Function.update_self, hsi, List.length_cons]; omega
    obtain ⟨hcnt1, hsumAdj1⟩ := insertAdj_step adj a b
    have hsumAdj1' : (∑ v : Fin n, (adj1 v).length) ≤ (∑ v : Fin n, (adj v).length) + 2 := hsumAdj1
    obtain ⟨adj', hr, hcf, hsf, hsp⟩ := ih segs1 adj1 (by simp [segs1])
    refine ⟨adj', ?_, fun u v ↦ ?_, by rw [List.length_cons]; omega, fun t ht ↦ ?_⟩
    · rw [List.length_cons, Nat.add_right_comm, StepMachine.run_succ_of_not_halted _ _ _ hnot,
        hstep]
      dsimp only; rw [hr]; simp [segs1]
    · rw [hcf u v, hcnt1 u v, edgeCount_cons]; dsimp only; omega
    · cases t with
      | zero => exact le_refl _
      | succ t' =>
        rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
        dsimp only
        have h1 := hsp t' (by simp only [List.length_cons] at ht; omega)
        omega

/-- Execution theorem for `flatSegsToAdjMachine n`. -/
theorem flatSegsToAdjMachine_executesWithin {n : ℕ} (G : AdjArrayGraph n)
    (W : Fin n → List (Fin n × Fin n)) (B : ℕ) (hB : ∑ i : Fin n, (W i).length ≤ B) :
    ∃ sf : FlatSegsState n,
      (flatSegsToAdjMachine n).ExecutesWithin G W (B + n) (2 * B + 2 * n + 1) sf [] ∧
      (∀ u v : Fin n,
        ((flatSegsToAdjMachine n).result sf u).count v =
          edgeCount ((List.finRange n).flatMap W) u v) ∧
      (∑ v : Fin n, ((flatSegsToAdjMachine n).result sf v).length) ≤
        2 * (∑ i : Fin n, (W i).length) := by
  have hprefix : ∀ k : ℕ, k ≤ n →
      let Tk := ∑ i : Fin n, if i.val < k then (W i).length + 1 else 0
      ∃ adjK : Fin n → List (Fin n),
        (flatSegsToAdjMachine n).run G Tk ((flatSegsToAdjMachine n).init W) =
          ({ curIdx := k, segs := fun i ↦ if i.val < k then [] else W i, adj := adjK }, []) ∧
        (∀ u v : Fin n, (adjK u).count v = edgeCount (((List.finRange n).take k).flatMap W) u v) ∧
        (∑ v : Fin n, (adjK v).length) ≤ 2 * (∑ i : Fin n, if i.val < k then (W i).length else 0) ∧
        ∀ t ≤ Tk,
          (flatSegsToAdjMachine n).wordSize
            ((flatSegsToAdjMachine n).run G t ((flatSegsToAdjMachine n).init W)).1 ≤
          2 * B + 2 * n + 1 := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ ↦ [], ?_, fun u v ↦ by simp [edgeCount_nil], by simp, fun t ht ↦ ?_⟩
      · have hT0 : (∑ i : Fin n, if i.val < 0 then (W i).length + 1 else 0) = 0 := by simp
        rw [hT0, StepMachine.run_zero]
        simp [flatSegsToAdjMachine]
      · have hT0 : (∑ i : Fin n, if i.val < 0 then (W i).length + 1 else 0) = 0 := by simp
        rw [hT0] at ht
        rw [Nat.eq_zero_of_le_zero ht, StepMachine.run_zero]
        set st : FlatSegsState n := (flatSegsToAdjMachine n).init W
        change (encodeFlatSegsState st).length ≤ _
        rw [length_encodeFlatSegsState st]
        simp only [st, flatSegsToAdjMachine, List.length_nil, Finset.sum_const_zero, add_zero]
        omega
    | succ k ih =>
      intro hk
      have hkn : k < n := Nat.lt_of_succ_le hk
      let idx : Fin n := ⟨k, hkn⟩
      obtain ⟨adjK, hrunK, hcntK, hsumK, hspK⟩ := ih (Nat.le_of_lt hkn)
      let Tk := ∑ i : Fin n, if i.val < k then (W i).length + 1 else 0
      let segsK : Fin n → List (Fin n × Fin n) := fun i ↦ if i.val < k then [] else W i
      obtain ⟨adjK1, hrow, hcntR, hsumR, hspR⟩ :=
        flatSegs_row_run G idx (W idx) segsK adjK (by simp [segsK, idx])
      have hsegsUpd : Function.update segsK idx [] =
          fun i : Fin n ↦ if i.val < k + 1 then [] else W i := by
        funext i
        by_cases hi : i = idx
        · subst hi; simp [Function.update_self, idx]
        · rw [Function.update_of_ne hi]
          have hne : i.val ≠ k := fun h ↦ hi (Fin.ext h)
          simp only [segsK]
          by_cases hlt : i.val < k
          · rw [ite_eq_left hlt, ite_eq_left (Nat.lt_succ_of_lt hlt)]
          · rw [ite_eq_right hlt, ite_eq_right (by omega)]
      have hTk1 : (∑ i : Fin n, if i.val < k + 1 then (W i).length + 1 else 0) =
          Tk + ((W idx).length + 1) := by
        have hpt : ∀ i : Fin n,
            (if i.val < k + 1 then (W i).length + 1 else 0) =
              (if i.val < k then (W i).length + 1 else 0) +
              (if i = idx then (W idx).length + 1 else 0) := by
          intro i
          by_cases hi : i = idx
          · subst hi; simp [idx]
          · have hne : i.val ≠ k := fun h ↦ hi (Fin.ext h)
            rw [ite_eq_right hi, add_zero]
            by_cases hlt : i.val < k
            · rw [ite_eq_left (Nat.lt_succ_of_lt hlt), ite_eq_left hlt]
            · rw [ite_eq_right (by omega), ite_eq_right hlt]
        rw [Finset.sum_congr rfl fun i _ ↦ hpt i, Finset.sum_add_distrib]; simp [Tk]
      have htake : (List.finRange n).take (k + 1) = (List.finRange n).take k ++ [idx] := by
        refine List.ext_getElem (by simp; omega) fun j hj _ ↦ ?_
        by_cases hlt : j < k
        · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_take]
        · have hjEq : j = k := by simp only [List.length_take, List.length_finRange] at hj; omega
          subst hjEq; rw [List.getElem_append_right (by simp)]; simp [idx]
      have hsumSplit : (∑ i : Fin n, if i.val < k + 1 then (W i).length else 0) =
          (∑ i : Fin n, if i.val < k then (W i).length else 0) + (W idx).length := by
        have hpt : ∀ i : Fin n,
            (if i.val < k + 1 then (W i).length else 0) =
              (if i.val < k then (W i).length else 0) +
                (if i = idx then (W idx).length else 0) := by
          intro i
          by_cases hi : i = idx
          · subst hi; simp [idx]
          · have hne : i.val ≠ k := fun h ↦ hi (Fin.ext h)
            rw [ite_eq_right hi, add_zero]
            by_cases hlt : i.val < k
            · rw [ite_eq_left (Nat.lt_succ_of_lt hlt), ite_eq_left hlt]
            · rw [ite_eq_right (by omega), ite_eq_right hlt]
        rw [Finset.sum_congr rfl fun i _ ↦ hpt i, Finset.sum_add_distrib]; simp
      have hsumSegsK : (∑ i : Fin n, (segsK i).length) +
          (∑ i : Fin n, if i.val < k then (W i).length else 0) = ∑ i : Fin n, (W i).length := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [segsK]; split_ifs <;> simp
      refine ⟨adjK1, ?_, fun u v ↦ ?_, by omega, fun t ht ↦ ?_⟩
      · rw [hTk1, StepMachine.run_add (flatSegsToAdjMachine n) G Tk ((W idx).length + 1) _, hrunK]
        dsimp only; rw [hrow]; simp [hsegsUpd, idx]
      · rw [htake, List.flatMap_append, List.flatMap_singleton, edgeCount_append, hcntR, hcntK]
      · by_cases hle : t ≤ Tk
        · exact hspK t hle
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show Tk ≤ t by omega)
          rw [StepMachine.run_add (flatSegsToAdjMachine n) G Tk d _, hrunK]
          dsimp only
          set st : FlatSegsState n :=
            ((flatSegsToAdjMachine n).run G d
              { curIdx := k, segs := segsK, adj := adjK }).1
          change (encodeFlatSegsState st).length ≤ _
          rw [length_encodeFlatSegsState st]
          have h1 := hspR d (by omega)
          dsimp only [st, idx] at h1 ⊢
          omega
  obtain ⟨adjN, hrunN, hcntN, hsumN, hspN⟩ := hprefix n (le_refl n)
  let Tn := ∑ i : Fin n, if i.val < n then (W i).length + 1 else 0
  have hcond1 : ∀ i : Fin n, (if i.val < n then (W i).length + 1 else 0) = (W i).length + 1 :=
    fun i ↦ ite_eq_left i.isLt
  have hTnEq : Tn = (∑ i : Fin n, (W i).length) + n := by
    dsimp only [Tn]
    rw [Finset.sum_congr rfl fun i _ ↦ hcond1 i, Finset.sum_add_distrib]
    simp
  let sf : FlatSegsState n :=
    { curIdx := n, segs := fun i ↦ if i.val < n then [] else W i, adj := adjN }
  have htakeN : (List.finRange n).take n = List.finRange n := by simp
  have hcondW : ∀ i : Fin n, (if i.val < n then (W i).length else 0) = (W i).length :=
    fun i ↦ ite_eq_left i.isLt
  rw [Finset.sum_congr rfl fun i _ ↦ hcondW i] at hsumN
  refine ⟨sf, (StepMachine.ExecutesWithin.mk hrunN (by simp [flatSegsToAdjMachine]) hspN).mono
    (by omega) (le_refl _),
    fun u v ↦ by simpa [flatSegsToAdjMachine, htakeN] using hcntN u v, hsumN⟩

end SetupHelpers

end Papers.arxiv_2608_19081
