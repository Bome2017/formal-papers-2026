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

public import Papers.arxiv_2603_19701.PolyTimeMatch
public import Papers.arxiv_2603_19701.PolyTimeBalance
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListBinaryLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Papers.arxiv_2603_19701.Adjustment
import Papers.arxiv_2603_19701.EasyAndSwapped

/-!
# Polynomial-Time Algorithm 1 (Lemma 6) and Main Theorem (Theorem 1)

Formalizes the executable list-based implementation of Algorithm 1 (`alg:adjustment`,
`main.tex:393-411`) with layered BFS simple-path search, proves its correctness and
multi-tape Turing machine polynomial-time computability (Lemma 6, `lem:g`, `main.tex:464-475`),
and combines all subroutines into the end-to-end polynomial-time solver `redistrictTwoGroups`
establishing the full algorithmic statement of Theorem 1 (`thm:a`, `main.tex:141-144`) of
Daisuke Shibatani and Yutaro Yamaguchi, *"Envy-Free School Redistricting Between Two Groups"*
(`arXiv:2603.19701`).

## Main definitions

* `Papers.arxiv_2603_19701.bfsStep` and `bfsPaths`: layered BFS simple-path finder in `G_X`.
* `Papers.arxiv_2603_19701.adjustStepList` and `adjustLoopList`: executable implementation
  of Algorithm 1 (`alg:adjustment`, `main.tex:393-411`).
* `Papers.arxiv_2603_19701.redistrictTwoGroups`: complete two-group redistricting algorithm
  combining Lemma 1, Lemma 2, Lemma 3, and Algorithm 1.

## Main results

* `Papers.arxiv_2603_19701.adjustLoopList_spec`: correctness of executable Algorithm 1
  (Lemmas 4–7).
* `Papers.arxiv_2603_19701.polyTime_adjustLoopList`: Lemma 6 (`lem:g`), showing Algorithm 1
  runs in multi-tape Turing machine polynomial time.
* `Papers.arxiv_2603_19701.redistrictTwoGroups_spec` and
  `Papers.arxiv_2603_19701.polyTime_redistrictTwoGroups`: Theorem 1 (`thm:a`), proving that
  for every concrete two-group instance, a 1-relaxed envy-free allocation can be constructed in
  multi-tape Turing machine polynomial time under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2603_19701

open Turing.MultiTapeTM

/-! ### Executable Algorithm 1 (`alg:adjustment`, `main.tex:393-411`) -/

/-- Count students of group 0 (`false`) or group 1 (`true`) assigned to school `k` under `alloc`. -/
def countGroupAtSchool (I : ConcreteInstance) (alloc : List ℕ) (isGroup1 : Bool) (k : ℕ) : ℕ :=
  (List.range I.n).countP fun j ↦
    ((ConcreteInstance.rawData I).1.2.getD j false == isGroup1) && (alloc.getD j 0 == k)

/-- Test whether school `k` is an excess school (`Δ_{X, k} = 1`). -/
def isExcessSchool (I : ConcreteInstance) (alloc : List ℕ) (k : ℕ) : Bool :=
  countGroupAtSchool I alloc false k == countGroupAtSchool I alloc true k + 1

/-- Test whether school `k` is a deficient school (`Δ_{X, k} = -1`). -/
def isDeficientSchool (I : ConcreteInstance) (alloc : List ℕ) (k : ℕ) : Bool :=
  countGroupAtSchool I alloc true k == countGroupAtSchool I alloc false k + 1

/-- Select the first excess school `s ∈ S_X` (Step 2(a) of Algorithm 1, `main.tex:403`). -/
def findExcessSchool (I : ConcreteInstance) (alloc : List ℕ) : Option ℕ :=
  (List.range I.m).find? (isExcessSchool I alloc)

/-- Initial BFS labeling table of length `m`: `some []` at start school `s`, `none` elsewhere. -/
def bfsInit (m s : ℕ) : List (Option (List ℕ)) :=
  (List.range m).map fun k ↦ if k == s then some [] else none

/-- One synchronous BFS expansion pass in `G_X` (`eq:E_X`, `main.tex:386`): every currently
unlabeled school `k` with an incoming edge `e_j = (X(j), A'(j))` (`j ∈ N_1`) from a labeled
school `X(j)` receives the extended reversed student-index path `j :: p`. -/
def bfsStep (I : ConcreteInstance) (X A' : List ℕ) (lab : List (Option (List ℕ))) :
    List (Option (List ℕ)) :=
  (List.range I.m).map fun k ↦
    match lab.getD k none with
    | some p => some p
    | none =>
      match (List.range I.n).find? (fun j ↦
          !((ConcreteInstance.rawData I).1.2.getD j false) &&
          (A'.getD j 0 == k) &&
          (lab.getD (X.getD j 0) none).isSome) with
      | none => none
      | some j =>
        match lab.getD (X.getD j 0) none with
        | some p => some (j :: p)
        | none => none

/-- Full `m`-round BFS simple-path search from `s` in `G_X` (Step 2(b), `main.tex:404`). -/
def bfsPaths (I : ConcreteInstance) (X A' : List ℕ) (s : ℕ) : List (Option (List ℕ)) :=
  (bfsStep I X A')^[I.m] (bfsInit I.m s)

/-- One iteration of Step 2 of Algorithm 1 (`main.tex:401-406`): pick `s ∈ S_X`, find a simple
directed path in `G_X` to a deficient school `t ∈ T_X`, and update `X(j) ← A'(j)` along it. -/
def adjustStepList (I : ConcreteInstance) (A' X : List ℕ) : List ℕ :=
  match findExcessSchool I X with
  | none => X
  | some s =>
    let lab := bfsPaths I X A' s
    match (List.range I.m).find? (fun k ↦ isDeficientSchool I X k && (lab.getD k none).isSome) with
    | none => X
    | some t =>
      match lab.getD t none with
      | none => X
      | some js =>
        (List.range I.n).map fun j ↦
          if js.any (fun j' ↦ j' == j) then A'.getD j 0 else X.getD j 0

/-- Complete executable Algorithm 1 (`alg:adjustment`, `main.tex:393-411`): runs `m / 2`
iterations of `adjustStepList` starting from `X = A`. -/
def adjustLoopList (q : (ConcreteInstance × List ℕ) × List ℕ) : List ℕ :=
  (adjustStepList q.1.1 q.2)^[q.1.1.m / 2] q.1.2

/-! ### Correctness of executable Algorithm 1 (`adjustLoopList_spec`) -/

private theorem countGroupAtSchool_eq (I : ConcreteInstance) {alloc : List ℕ}
    (hX : I.IsValidAllocList alloc) (isGroup1 : Bool) (g : Fin 2)
    (hg : ∀ x : Fin 2, decide (x = 1) = isGroup1 ↔ x = g) (k : Fin I.m) :
    countGroupAtSchool I alloc isGroup1 k.1 =
      ((I.toAllocation alloc hX).groupSchoolStudents g k).card := by
  unfold countGroupAtSchool
  have hrange : List.range I.n = (List.finRange I.n).map Fin.val := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2; simp
  rw [hrange, List.countP_map, List.countP_eq_length_filter]
  have hpred : ∀ j : Fin I.n,
      (((ConcreteInstance.rawData I).1.2.getD j.1 false == isGroup1) &&
        (alloc.getD j.1 0 == k.1)) =
      decide (I.toAllocation alloc hX j = k ∧ I.group j = g) := by
    intro j
    rw [I.rawData_groups_getD j, ← ConcreteInstance.toAllocation_val I alloc hX j]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_iff, hg (I.group j)]
    simp only [Fin.ext_iff]
    exact and_comm
  have hcomp : ((fun j ↦ ((ConcreteInstance.rawData I).1.2.getD j false == isGroup1) &&
      (alloc.getD j 0 == k.1)) ∘ Fin.val) =
      fun j : Fin I.n ↦ decide (I.toAllocation alloc hX j = k ∧ I.group j = g) :=
    funext hpred
  rw [hcomp]
  have hnd := (List.nodup_finRange I.n).filter
    (fun j : Fin I.n ↦ decide (I.toAllocation alloc hX j = k ∧ I.group j = g))
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext j
  simp [Allocation.mem_groupSchoolStudents, ConcreteInstance.toInstance_group]

private theorem isExcessSchool_iff (I : ConcreteInstance) {alloc : List ℕ}
    (hX : I.IsValidAllocList alloc) (k : Fin I.m) :
    isExcessSchool I alloc k.1 = true ↔ k ∈ (I.toAllocation alloc hX).excessSchools := by
  unfold isExcessSchool
  rw [countGroupAtSchool_eq I hX false 0 (fun x ↦ by fin_cases x <;> decide) k,
    countGroupAtSchool_eq I hX true 1 (fun x ↦ by fin_cases x <;> decide) k,
    beq_iff_eq, Allocation.mem_excessSchools, Allocation.discrepancy_eq_sub]
  omega

private theorem isDeficientSchool_iff (I : ConcreteInstance) {alloc : List ℕ}
    (hX : I.IsValidAllocList alloc) (k : Fin I.m) :
    isDeficientSchool I alloc k.1 = true ↔ k ∈ (I.toAllocation alloc hX).deficientSchools := by
  unfold isDeficientSchool
  rw [countGroupAtSchool_eq I hX false 0 (fun x ↦ by fin_cases x <;> decide) k,
    countGroupAtSchool_eq I hX true 1 (fun x ↦ by fin_cases x <;> decide) k,
    beq_iff_eq, Allocation.mem_deficientSchools, Allocation.discrepancy_eq_sub]
  omega

/-- Loop invariant for `bfsStep`: table length is `I.m`, every `some js` encodes a simple
directed path in `G_X` from `s` whose nodes are all already labeled, and every path length is
at most the round index `r`. -/
private structure BfsInv (I : ConcreteInstance) {Xlist A'list : List ℕ}
    (hX : I.IsValidAllocList Xlist) (hA' : I.IsValidAllocList A'list)
    (s : Fin I.m) (r : ℕ) (lab : List (Option (List ℕ))) : Prop where
  len_eq : lab.length = I.m
  sound : ∀ (k : Fin I.m) (js : List ℕ), lab.getD k.1 none = some js →
    js.length ≤ r ∧
    (∀ j ∈ js, j < I.n) ∧
    ∃ P : SimpleStudentPath (I.toAllocation Xlist hX) (I.toAllocation A'list hA') s k,
      P.students.map Fin.val = js.reverse ∧
      ∀ v ∈ P.nodes, (lab.getD v.1 none).isSome = true

private theorem bfsInit_inv (I : ConcreteInstance) {Xlist A'list : List ℕ}
    (hX : I.IsValidAllocList Xlist) (hA' : I.IsValidAllocList A'list) (s : Fin I.m) :
    BfsInv I hX hA' s 0 (bfsInit I.m s.1) ∧
    ((bfsInit I.m s.1).getD s.1 none).isSome = true := by
  have hlen : (bfsInit I.m s.1).length = I.m := by simp [bfsInit]
  have hget : ∀ k : Fin I.m,
      (bfsInit I.m s.1).getD k.1 none = if k.1 == s.1 then some [] else none := by
    intro k
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact k.2)]
    simp [bfsInit]
  refine ⟨⟨hlen, fun k js hjs ↦ ?_⟩, ?_⟩
  · rw [hget k] at hjs
    split_ifs at hjs with hks
    injection hjs with hnil
    subst hnil
    have hkeq : k = s := Fin.ext (beq_iff_eq.mp hks)
    subst hkeq
    refine ⟨le_rfl, by simp, ⟨[k], [], List.nodup_singleton k, rfl, rfl, rfl,
      fun r hr ↦ by simp at hr⟩, rfl, fun v hv ↦ ?_⟩
    simp only [List.mem_singleton] at hv
    subst hv
    rw [hget v]; simp
  · rw [hget s]; simp

private theorem bfsStep_inv (I : ConcreteInstance) {Xlist A'list : List ℕ}
    (hX : I.IsValidAllocList Xlist) (hA' : I.IsValidAllocList A'list)
    (s : Fin I.m) (r : ℕ) {lab : List (Option (List ℕ))}
    (hinv : BfsInv I hX hA' s r lab) :
    let lab' := bfsStep I Xlist A'list lab
    BfsInv I hX hA' s (r + 1) lab' ∧
    (∀ k : Fin I.m, (lab.getD k.1 none).isSome = true →
      (lab'.getD k.1 none).isSome = true) ∧
    (∀ u v : Fin I.m, (lab.getD u.1 none).isSome = true →
      Allocation.adjRel (I.toAllocation Xlist hX) (I.toAllocation A'list hA') u v →
      (lab'.getD v.1 none).isSome = true) := by
  let X := I.toAllocation Xlist hX
  let A' := I.toAllocation A'list hA'
  let lab' := bfsStep I Xlist A'list lab
  have hlen' : lab'.length = I.m := by simp [lab', bfsStep]
  have hget' : ∀ k : Fin I.m,
      lab'.getD k.1 none =
        match lab.getD k.1 none with
        | some p => some p
        | none =>
          match (List.range I.n).find? (fun j ↦
              !((ConcreteInstance.rawData I).1.2.getD j false) &&
              (A'list.getD j 0 == k.1) &&
              (lab.getD (Xlist.getD j 0) none).isSome) with
          | none => none
          | some j =>
            match lab.getD (Xlist.getD j 0) none with
            | some p => some (j :: p)
            | none => none := by
    intro k
    rw [List.getD_eq_getElem _ _ (by rw [hlen']; exact k.2)]
    simp [lab', bfsStep]
  have hmono : ∀ k : Fin I.m, (lab.getD k.1 none).isSome = true →
      (lab'.getD k.1 none).isSome = true := by
    intro k hk
    rw [hget' k]
    cases h : lab.getD k.1 none with
    | none => rw [h] at hk; simp at hk
    | some p => rfl
  refine ⟨⟨hlen', fun k js hjs ↦ ?_⟩, hmono, fun u v hu hadj ↦ ?_⟩
  · rw [hget' k] at hjs
    cases hk : lab.getD k.1 none with
    | some p =>
      simp only [hk, Option.some.injEq] at hjs
      subst hjs
      obtain ⟨hl, hlt, P, hPmap, hPnodes⟩ := hinv.sound k p hk
      exact ⟨hl.trans (Nat.le_succ r), hlt, P, hPmap, fun v hv ↦ hmono v (hPnodes v hv)⟩
    | none =>
      simp only [hk] at hjs
      cases hfind : (List.range I.n).find? (fun j ↦
          !((ConcreteInstance.rawData I).1.2.getD j false) &&
          (A'list.getD j 0 == k.1) &&
          (lab.getD (Xlist.getD j 0) none).isSome) with
      | none => rw [hfind] at hjs; simp at hjs
      | some j =>
        simp only [hfind] at hjs
        have hj_mem : j ∈ List.range I.n := List.mem_of_find?_eq_some hfind
        have hj_lt : j < I.n := List.mem_range.mp hj_mem
        have hj_pred := List.find?_some hfind
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hj_pred
        rcases hj_pred with ⟨⟨hj_grp_b, hj_A'⟩, hj_isSome⟩
        let jF : Fin I.n := ⟨j, hj_lt⟩
        have hj_grp : I.group jF = 0 := by
          rw [I.rawData_groups_getD jF] at hj_grp_b
          generalize I.group jF = g at hj_grp_b ⊢
          fin_cases g <;> simp_all
        have hj_A'_eq : A' jF = k := Fin.ext (by
          rw [ConcreteInstance.toAllocation_val]; exact hj_A')
        let u : Fin I.m := X jF
        have hu_val : Xlist.getD j 0 = u.1 := (ConcreteInstance.toAllocation_val I Xlist hX jF).symm
        cases hpu : lab.getD (Xlist.getD j 0) none with
        | none => rw [hpu] at hjs; simp at hjs
        | some p =>
          simp only [hpu, Option.some.injEq] at hjs
          subst hjs
          rw [hu_val] at hpu
          obtain ⟨hl, hlt, Pu, hPmap, hPnodes⟩ := hinv.sound u p hpu
          -- `k ∉ Pu.nodes` because every node of `Pu` is labeled in `lab`, while `lab[k] = none`.
          have hk_not_mem : k ∉ Pu.nodes := fun hkmem ↦ by
            have := hPnodes k hkmem
            rw [hk] at this; simp at this
          have hnodes_ne : Pu.nodes ≠ [] := by
            intro h; have h1 := Pu.head_eq; rw [h] at h1; simp at h1
          have hlast_u : Pu.nodes[Pu.students.length]'(by have := Pu.len_eq; omega) = u := by
            have h := Pu.last_eq
            rw [List.getLast?_eq_getElem?,
              List.getElem?_eq_getElem (by have := Pu.len_eq; omega)] at h
            simpa [Pu.len_eq] using h
          let Pk : SimpleStudentPath X A' s k := {
            nodes := Pu.nodes ++ [k]
            students := Pu.students ++ [jF]
            nodes_nodup := List.Nodup.append Pu.nodes_nodup (List.nodup_singleton k)
              fun a ha hb ↦ by
                simp only [List.mem_singleton] at hb
                subst hb
                exact hk_not_mem ha
            head_eq := by rw [List.head?_append_of_ne_nil _ hnodes_ne]; exact Pu.head_eq
            last_eq := by rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil k [])]; rfl
            len_eq := by simp [Pu.len_eq]
            edge_spec := fun idx hidx ↦ by
              simp only [List.length_append, List.length_singleton] at hidx
              by_cases hlt_idx : idx < Pu.students.length
              · have h1 : (Pu.students ++ [jF])[idx]'(by simp; omega) = Pu.students[idx]'hlt_idx :=
                  List.getElem_append_left hlt_idx
                have h2 : (Pu.nodes ++ [k])[idx]'(by have := Pu.len_eq; simp; omega) =
                    Pu.nodes[idx]'(by have := Pu.len_eq; omega) :=
                  List.getElem_append_left (by have := Pu.len_eq; omega)
                have h3 : (Pu.nodes ++ [k])[idx + 1]'(by have := Pu.len_eq; simp; omega) =
                    Pu.nodes[idx + 1]'(by have := Pu.len_eq; omega) :=
                  List.getElem_append_left (by have := Pu.len_eq; omega)
                rw [h1, h2, h3]
                exact Pu.edge_spec idx hlt_idx
              · have hidx_eq : idx = Pu.students.length := by omega
                have h1 : (Pu.students ++ [jF])[idx]'(by simp; omega) = jF := by
                  subst hidx_eq; simp
                have h2 : (Pu.nodes ++ [k])[idx]'(by have := Pu.len_eq; simp; omega) = u := by
                  subst hidx_eq
                  rw [List.getElem_append_left (by have := Pu.len_eq; omega)]
                  exact hlast_u
                have h3 : (Pu.nodes ++ [k])[idx + 1]'(by have := Pu.len_eq; simp; omega) = k := by
                  subst hidx_eq
                  rw [List.getElem_append_right (by have := Pu.len_eq; omega)]
                  simp [Pu.len_eq]
                rw [h1, h2, h3]
                exact ⟨by rw [ConcreteInstance.toInstance_group]; exact hj_grp, rfl, hj_A'_eq⟩
          }
          refine ⟨by simp; omega, fun x hx ↦ ?_, Pk, ?_, fun v hv ↦ ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hxp
            · exact hj_lt
            · exact hlt x hxp
          · simp [Pk, List.map_append, hPmap, jF]
          · simp only [Pk, List.mem_append, List.mem_singleton] at hv
            rcases hv with hvu | rfl
            · exact hmono v (hPnodes v hvu)
            · rw [hget' v, hk, hfind]; dsimp only; rw [hu_val, hpu]; rfl
  · -- Completeness step: if `lab[u]` is `some` and `adjRel X A' u v`, then `lab'[v]` is `some`.
    rcases (Allocation.adjRel_iff).mp hadj with ⟨j, hjg, hjX, hjA'⟩
    rw [hget' v]
    cases hv : lab.getD v.1 none with
    | some _ => rfl
    | none =>
      have hj_pred_true :
          (!((ConcreteInstance.rawData I).1.2.getD j.1 false) &&
            (A'list.getD j.1 0 == v.1) &&
            (lab.getD (Xlist.getD j.1 0) none).isSome) = true := by
        rw [ConcreteInstance.toInstance_group] at hjg
        have hgb : (ConcreteInstance.rawData I).1.2.getD j.1 false = false := by
          rw [I.rawData_groups_getD j, hjg]; decide
        have hA'j : A'list.getD j.1 0 = v.1 := by
          rw [← ConcreteInstance.toAllocation_val I A'list hA' j, hjA']
        have hXj : Xlist.getD j.1 0 = u.1 := by
          rw [← ConcreteInstance.toAllocation_val I Xlist hX j, hjX]
        rw [hgb, hA'j, hXj, hu]; simp
      cases hfind : (List.range I.n).find? (fun j' ↦
          !((ConcreteInstance.rawData I).1.2.getD j' false) &&
          (A'list.getD j' 0 == v.1) &&
          (lab.getD (Xlist.getD j' 0) none).isSome) with
      | none =>
        exact absurd hj_pred_true
          (by simpa using List.find?_eq_none.mp hfind j.1 (List.mem_range.mpr j.2))
      | some j' =>
        have hp' := List.find?_some hfind
        simp only [Bool.and_eq_true] at hp'
        cases hlj' : lab.getD (Xlist.getD j' 0) none with
        | none => rw [hlj'] at hp'; simp at hp'
        | some p => simp only [hlj']; rfl

private theorem bfsPaths_spec (I : ConcreteInstance) {Xlist A'list : List ℕ}
    (hX : I.IsValidAllocList Xlist) (hA' : I.IsValidAllocList A'list) (s : Fin I.m) :
    BfsInv I hX hA' s I.m (bfsPaths I Xlist A'list s.1) ∧
    ∀ t : Fin I.m, Allocation.Reachable (I.toAllocation Xlist hX) (I.toAllocation A'list hA') s t →
      ((bfsPaths I Xlist A'list s.1).getD t.1 none).isSome = true := by
  let X := I.toAllocation Xlist hX
  let A' := I.toAllocation A'list hA'
  have hiter : ∀ r : ℕ,
      let lab := (bfsStep I Xlist A'list)^[r] (bfsInit I.m s.1)
      BfsInv I hX hA' s r lab ∧
      ∀ (t : Fin I.m) (P : SimpleStudentPath X A' s t),
        P.students.length ≤ r → (lab.getD t.1 none).isSome = true := by
    intro r
    induction r with
    | zero =>
      obtain ⟨hinv0, hs0⟩ := bfsInit_inv I hX hA' s
      refine ⟨hinv0, fun t P hlen0 ↦ ?_⟩
      have hlen1 : P.nodes.length = 1 := by have := P.len_eq; omega
      have h0 : P.nodes[0]'(by omega) = s := by
        have h := P.head_eq; rw [List.head?_eq_some_iff] at h
        rcases h with ⟨tl, htl⟩; simp [htl]
      have hl : P.nodes[0]'(by omega) = t := by
        have h := P.last_eq
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
        simpa [hlen1] using h
      have hts : t = s := hl.symm.trans h0
      subst hts
      exact hs0
    | succ r ih =>
      obtain ⟨hinv_r, hcomp_r⟩ := ih
      rw [Function.iterate_succ_apply']
      obtain ⟨hinv', hmono, hstep⟩ := bfsStep_inv I hX hA' s r hinv_r
      refine ⟨hinv', fun t P hlen ↦ ?_⟩
      by_cases hle : P.students.length ≤ r
      · exact hmono t (hcomp_r t P hle)
      · have hpos : 0 < P.students.length := by omega
        -- Truncate the last edge of `P` to get a simple path of length `r` to `u`, then step.
        let len' := P.students.length - 1
        let u : Fin I.m := P.nodes[len']'(by have := P.len_eq; omega)
        have hnodes_ne : P.nodes.take (len' + 1) ≠ [] := by
          intro h; have := congrArg List.length h; simp [P.len_eq] at this
        have hlast_u : (P.nodes.take (len' + 1)).getLast? = some u := by
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp [P.len_eq])]
          have hmin : min len' P.students.length = len' := by omega
          simp [u, P.len_eq, hmin]
        let Pu : SimpleStudentPath X A' s u := {
          nodes := P.nodes.take (len' + 1)
          students := P.students.take len'
          nodes_nodup := P.nodes_nodup.sublist (List.take_sublist _ _)
          head_eq := by
            have := P.head_eq
            rw [List.head?_eq_some_iff] at this
            rcases this with ⟨tl, htl⟩
            simp [htl]
          last_eq := hlast_u
          len_eq := by simp [P.len_eq]
          edge_spec := fun idx hidx ↦ by
            have hidx' : idx < P.students.length := by
              simp only [List.length_take] at hidx; omega
            simpa [List.getElem_take] using P.edge_spec idx hidx'
        }
        have hu_lab := hcomp_r u Pu (by simp [Pu]; omega)
        have hlast_t : P.nodes[len' + 1]'(by have := P.len_eq; omega) = t := by
          have h := P.last_eq
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by have := P.len_eq; omega)] at h
          have hidx_eq : P.nodes.length - 1 = len' + 1 := by have := P.len_eq; omega
          simpa [hidx_eq] using h
        have hadj : Allocation.adjRel X A' u t := by
          obtain ⟨hg, hx, ha⟩ := P.edge_spec len' (by omega)
          exact (Allocation.adjRel_iff).mpr ⟨P.students[len']'(by omega), hg, hx, ha.trans hlast_t⟩
        exact hstep u t hu_lab hadj
  obtain ⟨hinvM, hcompM⟩ := hiter I.m
  refine ⟨hinvM, fun t hreach ↦ ?_⟩
  obtain ⟨P⟩ := exists_simpleStudentPath hreach
  have hnodup_len : P.nodes.length ≤ I.m := by
    have h := P.nodes_nodup.length_le_card
    simpa [Fintype.card_fin] using h
  exact hcompM t P (by have := P.len_eq; omega)

private theorem adjustStepList_spec (I : ConcreteInstance) {Alist A'list Xlist : List ℕ}
    (hA : I.IsValidAllocList Alist) (hA' : I.IsValidAllocList A'list)
    (hX : I.IsValidAllocList Xlist)
    (hbal : (I.toAllocation Alist hA).IsBalanced)
    (hswap : (I.toAllocation Alist hA).IsPerfectlySwapped (I.toAllocation A'list hA'))
    (hinv : AdjustInvariant (I.toAllocation Alist hA) (I.toAllocation Xlist hX)) :
    ∃ hX' : I.IsValidAllocList (adjustStepList I A'list Xlist),
      AdjustInvariant (I.toAllocation Alist hA)
        (I.toAllocation (adjustStepList I A'list Xlist) hX') ∧
      ((I.toAllocation Xlist hX).excessSchools = ∅ ∧
          adjustStepList I A'list Xlist = Xlist ∨
       (I.toAllocation (adjustStepList I A'list Xlist) hX').potential + 2 =
          (I.toAllocation Xlist hX).potential) := by
  let A := I.toAllocation Alist hA
  let A' := I.toAllocation A'list hA'
  let X := I.toAllocation Xlist hX
  unfold adjustStepList
  cases hfindS : findExcessSchool I Xlist with
  | none =>
    refine ⟨hX, hinv, Or.inl ⟨?_, rfl⟩⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro k hk
    have htrue := (isExcessSchool_iff I hX k).mpr hk
    have hfalse := List.find?_eq_none.mp hfindS k.1 (List.mem_range.mpr k.2)
    exact hfalse htrue
  | some s =>
    dsimp only
    have hs_lt : s < I.m := List.mem_range.mp (List.mem_of_find?_eq_some hfindS)
    let sF : Fin I.m := ⟨s, hs_lt⟩
    have hs_ex : sF ∈ X.excessSchools := (isExcessSchool_iff I hX sF).mp (List.find?_some hfindS)
    obtain ⟨hbfsInv, hbfsComp⟩ := bfsPaths_spec I hX hA' sF
    obtain ⟨t₀, hreach₀, ht₀_def⟩ := exists_deficient_reachable hbal hswap hinv hs_ex
    have ht₀_lab : ((bfsPaths I Xlist A'list s).getD t₀.1 none).isSome = true :=
      hbfsComp t₀ hreach₀
    have ht₀_pred : (isDeficientSchool I Xlist t₀.1 &&
        ((bfsPaths I Xlist A'list s).getD t₀.1 none).isSome) = true := by
      rw [(isDeficientSchool_iff I hX t₀).mpr ht₀_def, ht₀_lab]; rfl
    cases hfindT : (List.range I.m).find?
        (fun k ↦ isDeficientSchool I Xlist k &&
          ((bfsPaths I Xlist A'list s).getD k none).isSome) with
    | none =>
      exact absurd ht₀_pred
        (by simpa using List.find?_eq_none.mp hfindT t₀.1 (List.mem_range.mpr t₀.2))
    | some t =>
      dsimp only
      have ht_lt : t < I.m := List.mem_range.mp (List.mem_of_find?_eq_some hfindT)
      let tF : Fin I.m := ⟨t, ht_lt⟩
      have ht_pred := List.find?_some hfindT
      simp only [Bool.and_eq_true] at ht_pred
      have ht_def : tF ∈ X.deficientSchools := (isDeficientSchool_iff I hX tF).mp ht_pred.1
      cases hjs : (bfsPaths I Xlist A'list s).getD t none with
      | none => rw [hjs] at ht_pred; simp at ht_pred
      | some js =>
        dsimp only
        obtain ⟨_, _, P, hPmap, _⟩ := hbfsInv.sound tF js hjs
        let X' := updateAlongPath P
        let X'list := (List.range I.n).map fun j ↦
          if js.any (fun j' ↦ j' == j) then A'list.getD j 0 else Xlist.getD j 0
        have hmem_iff : ∀ j : Fin I.n, js.any (fun j' ↦ j' == j.1) = true ↔ j ∈ P.students := by
          intro j
          simp only [List.any_eq_true, beq_iff_eq]
          constructor
          · rintro ⟨j', hj'js, rfl⟩
            have hj'rev : j.1 ∈ js.reverse := List.mem_reverse.mpr hj'js
            rw [← hPmap, List.mem_map] at hj'rev
            rcases hj'rev with ⟨j'', hj''P, hval⟩
            exact (Fin.ext hval) ▸ hj''P
          · intro hjP
            refine ⟨j.1, ?_, rfl⟩
            have : j.1 ∈ P.students.map Fin.val := List.mem_map.mpr ⟨j, hjP, rfl⟩
            rw [hPmap, List.mem_reverse] at this
            exact this
        have hX'list_eq : X'list = I.allocToList X' := by
          apply List.ext_getElem (by rw [I.allocToList_length]; simp [X'list])
          intro j hj1 hj2
          have hj : j < I.n := by simpa [X'list] using hj1
          let jF : Fin I.n := ⟨j, hj⟩
          rw [← List.getD_eq_getElem (I.allocToList X') 0 hj2, I.allocToList_getD X' jF]
          simp only [X'list, List.getElem_map, List.getElem_range]
          change (if js.any (fun j' ↦ j' == jF.1) then A'list.getD jF.1 0 else Xlist.getD jF.1 0) =
            (updateAlongPath P jF).val
          rw [updateAlongPath_apply, ← ConcreteInstance.toAllocation_val I A'list hA' jF,
            ← ConcreteInstance.toAllocation_val I Xlist hX jF]
          by_cases hmem : jF ∈ P.students
          · simp [(hmem_iff jF).mpr hmem, hmem]
          · have hfalse : js.any (fun j' ↦ j' == jF.1) = false := by
              cases h : js.any (fun j' ↦ j' == jF.1)
              · rfl
              · exact absurd ((hmem_iff jF).mp h) hmem
            simp [hfalse, hmem]
        have hX'_val : I.IsValidAllocList X'list := by
          rw [hX'list_eq]; exact I.isValidAllocList_allocToList X'
        have hX'_toAlloc : I.toAllocation X'list hX'_val = X' := by
          apply DFunLike.ext; intro j; apply Fin.ext
          rw [ConcreteInstance.toAllocation_val, hX'list_eq, I.allocToList_getD X' j]
        obtain ⟨hinv', hpot'⟩ := updateAlongPath_spec hinv hs_ex ht_def P
        refine ⟨hX'_val, hX'_toAlloc.symm ▸ hinv', Or.inr (by rw [hX'_toAlloc]; exact hpot')⟩

/-- Correctness of executable Algorithm 1 (`adjustLoopList`): given valid amount-preserving
balanced `A` and perfectly-swapped `A'`, `adjustLoopList ((I, A), A')` outputs a valid
allocation `X` with `||X⁻¹(k)| - c_k| ≤ 1` and `|X⁻¹_1(k)| = |X⁻¹_2(k)|` for all `k ∈ M`,
which is 1-relaxed envy-free (`lem:e`, `lem:g`, `lem:h`, `main.tex:375-513`). -/
theorem adjustLoopList_spec {I : ConcreteInstance} {Alist A'list : List ℕ}
    (hA : I.IsValidAllocList Alist) (hA' : I.IsValidAllocList A'list)
    (hAP : (I.toAllocation Alist hA).IsAmountPreserving)
    (hbal : (I.toAllocation Alist hA).IsBalanced)
    (hswap : (I.toAllocation Alist hA).IsPerfectlySwapped (I.toAllocation A'list hA')) :
    ∃ hX : I.IsValidAllocList (adjustLoopList ((I, Alist), A'list)),
      let X := I.toAllocation (adjustLoopList ((I, Alist), A'list)) hX
      (∀ k : Fin I.m, X.capacityDevAt k ≤ 1) ∧
      (∀ k : Fin I.m, (X.groupSchoolStudents 0 k).card = (X.groupSchoolStudents 1 k).card) ∧
      X.IsOneRelaxedEnvyFree := by
  let A := I.toAllocation Alist hA
  have hgroup_eq : (I.toInstance.groupStudents 0).card = (I.toInstance.groupStudents 1).card :=
    hswap.card_groups_eq
  have hiter : ∀ r : ℕ,
      let Xr := (adjustStepList I A'list)^[r] Alist
      ∃ hXr : I.IsValidAllocList Xr,
        AdjustInvariant A (I.toAllocation Xr hXr) ∧
        ((I.toAllocation Xr hXr).excessSchools = ∅ ∨
          (I.toAllocation Xr hXr).potential + 2 * r ≤ A.potential) := by
    intro r
    induction r with
    | zero =>
      exact ⟨hA, adjustInvariant_refl A,
        Or.inr (by change A.potential + 2 * 0 ≤ A.potential; omega)⟩
    | succ r ih =>
      obtain ⟨hXr, hinv_r, hbound_r⟩ := ih
      rw [Function.iterate_succ_apply']
      obtain ⟨hXr', hinv', hstep⟩ := adjustStepList_spec I hA hA' hXr hbal hswap hinv_r
      refine ⟨hXr', hinv', ?_⟩
      rcases hstep with ⟨hS_empty, hsame⟩ | hdec
      · left
        have heq_alloc :
            I.toAllocation (adjustStepList I A'list ((adjustStepList I A'list)^[r] Alist)) hXr' =
            I.toAllocation ((adjustStepList I A'list)^[r] Alist) hXr := by
          apply DFunLike.ext; intro j; apply Fin.ext
          simp only [ConcreteInstance.toAllocation_val, hsame]
        rw [heq_alloc]; exact hS_empty
      · rcases hbound_r with hS_empty | hpot_r
        · exfalso
          -- If `S_X` was already empty, potential was `0`, contradicting `potential' + 2 = 0`.
          have hzero := Allocation.discrepancy_eq_zero_of_excessSchools_eq_empty hgroup_eq
            (hinv_r.isBalanced hbal) hS_empty
          have hp0 : (I.toAllocation ((adjustStepList I A'list)^[r] Alist) hXr).potential = 0 := by
            rw [Allocation.potential_eq_sum]
            exact Finset.sum_eq_zero fun k _ ↦ by simp [hzero k]
          omega
        · right; omega
  obtain ⟨hX, hinvX, hdone⟩ := hiter (I.m / 2)
  let X := I.toAllocation (adjustLoopList ((I, Alist), A'list)) hX
  have hSX : X.excessSchools = ∅ := by
    rcases hdone with hS | hpot
    · exact hS
    · change X.potential + 2 * (I.m / 2) ≤ A.potential at hpot
      have hpot_le : A.potential ≤ I.m := by
        simpa [Fintype.card_fin] using Allocation.potential_le_card hbal
      -- `X.potential` is even because `∑ Δ_{X, k} = |N_0| - |N_1| = 0` and `Δ_{X, k} ∈ {-1, 0, 1}`.
      have heven : X.potential % 2 = 0 := by
        have hsum0 : ∑ k : Fin I.m, X.discrepancy k = 0 := by
          rw [X.sum_discrepancy, hgroup_eq, sub_self]
        have hbalX : X.IsBalanced := hinvX.isBalanced hbal
        have hpos_eq : X.excessSchools.card = X.deficientSchools.card := by
          have hdecomp : ∑ k : Fin I.m, X.discrepancy k =
              (X.excessSchools.card : ℤ) - (X.deficientSchools.card : ℤ) := by
            have hpt : ∀ k : Fin I.m, X.discrepancy k =
                (if k ∈ X.excessSchools then (1 : ℤ) else 0) -
                (if k ∈ X.deficientSchools then (1 : ℤ) else 0) := by
              intro k
              simp only [Allocation.mem_excessSchools, Allocation.mem_deficientSchools]
              rcases hbalX.discrepancy_mem k with h | h | h <;> simp [h]
            simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_boole]
            simp
          omega
        have hpot_eq : X.potential = X.excessSchools.card + X.deficientSchools.card := by
          rw [Allocation.potential_eq_sum]
          have hpt : ∀ k : Fin I.m, (X.discrepancy k).natAbs =
              (if k ∈ X.excessSchools then 1 else 0) +
              (if k ∈ X.deficientSchools then 1 else 0) := by
            intro k
            simp only [Allocation.mem_excessSchools, Allocation.mem_deficientSchools]
            rcases hbalX.discrepancy_mem k with h | h | h <;> simp [h]
          simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_boole]
          simp
        omega
      have hp0 : X.potential = 0 := by omega
      rw [Finset.eq_empty_iff_forall_notMem]
      intro k hk
      have h1 : (X.discrepancy k).natAbs = 1 := by
        rw [Allocation.mem_excessSchools.mp hk]; rfl
      have hle : (X.discrepancy k).natAbs ≤ X.potential := by
        rw [Allocation.potential_eq_sum]
        exact Finset.single_le_sum (f := fun k ↦ (X.discrepancy k).natAbs)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
      omega
  have hzero : ∀ k : Fin I.m, X.discrepancy k = 0 :=
    Allocation.discrepancy_eq_zero_of_excessSchools_eq_empty hgroup_eq
      (hinvX.isBalanced hbal) hSX
  have heq_school : ∀ k : Fin I.m,
      (X.groupSchoolStudents 0 k).card = (X.groupSchoolStudents 1 k).card := by
    intro k
    have hk := hzero k
    rw [Allocation.discrepancy_eq_sub] at hk
    omega
  have hcap : ∀ k : Fin I.m, X.capacityDevAt k ≤ 1 := hinvX.capacityDevAt_le_one hAP hbal
  exact ⟨hX, hcap, heq_school, isOneRelaxedEnvyFree_of_equal_group_counts hcap heq_school⟩

/-! ### Multi-tape Turing machine polynomial-time proof for Algorithm 1 (`lem:g`) -/

private abbrev encAdjustInput :
    ((ConcreteInstance × List ℕ) × List ℕ) ↪ List Bool :=
  encPair (encPair ConcreteInstance.encInstance (encList encNat)) (encList encNat)

private abbrev encLab : List (Option (List ℕ)) ↪ List Bool :=
  encList (encOption (encList encNat))

private theorem polyTime_congr {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encA encB) (hfg : ∀ x, f x = g x) :
    ComputableInPolyTime g encA encB := by
  have : f = g := funext hfg
  exact this ▸ hf

private theorem polyTime_optionElim {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {value : α → Option β} {fallback : α → γ} {body : α × β → γ}
    (hv : ComputableInPolyTime value encA (encOption encB))
    (hf : ComputableInPolyTime fallback encA encC)
    (hb : ComputableInPolyTime body (encPair encA encB) encC) :
    ComputableInPolyTime
      (fun a ↦ match value a with | none => fallback a | some b => body (a, b))
      encA encC :=
  polyTime_congr
    (ComputableInPolyTime.optionElimWithInput (body := fun a b ↦ body (a, b)) hv hf hb)
    fun a ↦ by cases value a <;> rfl

private theorem polyTime_iterateWith {α β π : Type}
    {encIn : α ↪ List Bool} {encState : β ↪ List Bool} {encPar : π ↪ List Bool}
    {par : α → π} {count : α → ℕ} {init : α → β} {step : π × β → β}
    (hpar : ComputableInPolyTime par encIn encPar)
    (hcnt : ComputableInPolyTime count encIn encUnary)
    (hinit : ComputableInPolyTime init encIn encState)
    (hstep : ComputableInPolyTime step (encPair encPar encState) encState)
    (bound : α → ℕ)
    (hbound : PolyBounded (fun x ↦ (encIn x).length) bound)
    (hstates : ∀ x, ∀ i ≤ count x,
      (encState ((fun s ↦ step (par x, s))^[i] (init x))).length ≤ bound x) :
    ComputableInPolyTime (fun x ↦ (fun s ↦ step (par x, s))^[count x] (init x))
      encIn encState :=
  ComputableInPolyTime.iterateWith (step := fun p s ↦ step (p, s))
    hpar hcnt hinit hstep hbound hstates

private theorem polyTime_countGroupAtSchool (isGroup1 : Bool) :
    ComputableInPolyTime
      (fun p : (ConcreteInstance × List ℕ) × ℕ ↦ countGroupAtSchool p.1.1 p.1.2 isGroup1 p.2)
      (encPair (encPair ConcreteInstance.encInstance (encList encNat)) encUnary) encUnary := by
  let encP := encPair (encPair ConcreteInstance.encInstance (encList encNat)) encUnary
  have hI : ComputableInPolyTime (fun p : (ConcreteInstance × List ℕ) × ℕ ↦ p.1.1)
      encP ConcreteInstance.encInstance :=
    (ComputableInPolyTime.fst ConcreteInstance.encInstance (encList encNat)).comp
      (ComputableInPolyTime.fst _ _)
  have hX : ComputableInPolyTime (fun p : (ConcreteInstance × List ℕ) × ℕ ↦ p.1.2)
      encP (encList encNat) :=
    (ComputableInPolyTime.snd ConcreteInstance.encInstance (encList encNat)).comp
      (ComputableInPolyTime.fst _ _)
  have hk : ComputableInPolyTime (fun p : (ConcreteInstance × List ℕ) × ℕ ↦ p.2)
      encP encUnary := ComputableInPolyTime.snd _ _
  have hrange := ComputableInPolyTime.unary_range' (ConcreteInstance.polyTime_n.comp hI)
  have htest : ComputableInPolyTime
      (fun q : ((ConcreteInstance × List ℕ) × ℕ) × ℕ ↦
        ((ConcreteInstance.rawData q.1.1.1).1.2.getD q.2 false == isGroup1) &&
        (q.1.1.2.getD q.2 0 == q.1.2))
      (encPair encP encUnary) encBool := by
    have hp := ComputableInPolyTime.fst encP encUnary
    have hj := ComputableInPolyTime.snd encP encUnary
    have hbit := ComputableInPolyTime.listGetDWithInput
      (ComputableInPolyTime.bitsToList.comp ((ConcreteInstance.polyTime_groups.comp hI).comp hp))
      hj false
    have hgb := (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBool)
      fun b ↦ b == isGroup1).comp hbit
    have hxj := ComputableInPolyTime.listGetDWithInput (hX.comp hp) hj 0
    have hkBin := ComputableInPolyTime.unary_to_binary.comp (hk.comp hp)
    have hkeq := ComputableInPolyTime.beq hxj hkBin
    exact (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool) (encOut := encBool)
      fun x : Bool × Bool ↦ x.1 && x.2).comp (hgb.prod hkeq)
  exact ComputableInPolyTime.countPWithInput hrange htest

private theorem polyTime_isExcessSchool :
    ComputableInPolyTime
      (fun p : (ConcreteInstance × List ℕ) × ℕ ↦ isExcessSchool p.1.1 p.1.2 p.2)
      (encPair (encPair ConcreteInstance.encInstance (encList encNat)) encUnary) encBool := by
  have h0 := polyTime_countGroupAtSchool false
  have h1 := polyTime_countGroupAtSchool true
  have h1p := ComputableInPolyTime.unary_add.comp (h1.prod (ComputableInPolyTime.const 1))
  exact ComputableInPolyTime.unary_beq h0 h1p

private theorem polyTime_isDeficientSchool :
    ComputableInPolyTime
      (fun p : (ConcreteInstance × List ℕ) × ℕ ↦ isDeficientSchool p.1.1 p.1.2 p.2)
      (encPair (encPair ConcreteInstance.encInstance (encList encNat)) encUnary) encBool := by
  have h0 := polyTime_countGroupAtSchool false
  have h1 := polyTime_countGroupAtSchool true
  have h0p := ComputableInPolyTime.unary_add.comp (h0.prod (ComputableInPolyTime.const 1))
  exact ComputableInPolyTime.unary_beq h1 h0p

private theorem polyTime_findExcessSchool :
    ComputableInPolyTime (fun p : ConcreteInstance × List ℕ ↦ findExcessSchool p.1 p.2)
      (encPair ConcreteInstance.encInstance (encList encNat)) (encOption encUnary) := by
  have hI := ComputableInPolyTime.fst ConcreteInstance.encInstance (encList encNat)
  have hrange := ComputableInPolyTime.unary_range' (ConcreteInstance.polyTime_m.comp hI)
  exact ComputableInPolyTime.findWithInput hrange polyTime_isExcessSchool

private theorem polyTime_bfsStep :
    ComputableInPolyTime
      (fun q : ((ConcreteInstance × List ℕ) × List ℕ) × List (Option (List ℕ)) ↦
        bfsStep q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair encAdjustInput encLab) encLab := by
  let encQ := encPair encAdjustInput encLab
  have hI : ComputableInPolyTime
      (fun q : ((ConcreteInstance × List ℕ) × List ℕ) × List (Option (List ℕ)) ↦ q.1.1.1)
      encQ ConcreteInstance.encInstance :=
    (ComputableInPolyTime.fst ConcreteInstance.encInstance (encList encNat)).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hX : ComputableInPolyTime
      (fun q : ((ConcreteInstance × List ℕ) × List ℕ) × List (Option (List ℕ)) ↦ q.1.1.2)
      encQ (encList encNat) :=
    (ComputableInPolyTime.snd ConcreteInstance.encInstance (encList encNat)).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hA' : ComputableInPolyTime
      (fun q : ((ConcreteInstance × List ℕ) × List ℕ) × List (Option (List ℕ)) ↦ q.1.2)
      encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hlab : ComputableInPolyTime
      (fun q : ((ConcreteInstance × List ℕ) × List ℕ) × List (Option (List ℕ)) ↦ q.2)
      encQ encLab := ComputableInPolyTime.snd _ _
  have hrangeM := ComputableInPolyTime.unary_range' (ConcreteInstance.polyTime_m.comp hI)
  have hcell : ComputableInPolyTime
      (fun r : (((ConcreteInstance × List ℕ) × List ℕ) × List (Option (List ℕ))) × ℕ ↦
        let q := r.1; let k := r.2
        match q.2.getD k none with
        | some p => some p
        | none =>
          match (List.range q.1.1.1.n).find? (fun j ↦
              !((ConcreteInstance.rawData q.1.1.1).1.2.getD j false) &&
              (q.1.2.getD j 0 == k) &&
              (q.2.getD (q.1.1.2.getD j 0) none).isSome) with
          | none => none
          | some j =>
            match q.2.getD (q.1.1.2.getD j 0) none with
            | some p => some (j :: p)
            | none => none)
      (encPair encQ encUnary) (encOption (encList encNat)) := by
    have hq := ComputableInPolyTime.fst encQ encUnary
    have hk := ComputableInPolyTime.snd encQ encUnary
    have hcur := ComputableInPolyTime.listGetDWithInput (hlab.comp hq) hk none
    have hrangeN := ComputableInPolyTime.unary_range'
      ((ConcreteInstance.polyTime_n.comp hI).comp hq)
    have hpred : ComputableInPolyTime
        (fun s : ((((ConcreteInstance × List ℕ) × List ℕ) × List (Option (List ℕ))) × ℕ) × ℕ ↦
          !((ConcreteInstance.rawData s.1.1.1.1.1).1.2.getD s.2 false) &&
          (s.1.1.1.2.getD s.2 0 == s.1.2) &&
          (s.1.1.2.getD (s.1.1.1.1.2.getD s.2 0) none).isSome)
        (encPair (encPair encQ encUnary) encUnary) encBool := by
      have hr := ComputableInPolyTime.fst (encPair encQ encUnary) encUnary
      have hj := ComputableInPolyTime.snd (encPair encQ encUnary) encUnary
      have hgrp0 := ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.listGetDWithInput
          (ComputableInPolyTime.bitsToList.comp
            (((ConcreteInstance.polyTime_groups.comp hI).comp hq).comp hr)) hj false)
      have hA'j := ComputableInPolyTime.listGetDWithInput ((hA'.comp hq).comp hr) hj 0
      have hkBin := ComputableInPolyTime.unary_to_binary.comp (hk.comp hr)
      have hA'eq := ComputableInPolyTime.beq hA'j hkBin
      have hXj := ComputableInPolyTime.listGetDWithInput ((hX.comp hq).comp hr) hj 0
      have hlabXj := ComputableInPolyTime.listGetD_binary (encA := encOption (encList encNat))
        (encL := encLab) none ((hlab.comp hq).comp hr) hXj
      have hisS := ComputableInPolyTime.optionIsSome hlabXj
      have hand := ComputableInPolyTime.of_finite (encIn := encPair encBool encBool)
        (encOut := encBool) fun x : Bool × Bool ↦ x.1 && x.2
      exact hand.comp ((hand.comp (hgrp0.prod hA'eq)).prod hisS)
    have hfind := ComputableInPolyTime.findWithInput
      (test := fun (r : (((ConcreteInstance × List ℕ) × List ℕ) × List (Option (List ℕ))) × ℕ)
          (j : ℕ) ↦
        !((ConcreteInstance.rawData r.1.1.1.1).1.2.getD j false) &&
        (r.1.1.2.getD j 0 == r.2) &&
        (r.1.2.getD (r.1.1.1.2.getD j 0) none).isSome)
      hrangeN hpred
    have hextend : ComputableInPolyTime
        (fun s : ((((ConcreteInstance × List ℕ) × List ℕ) × List (Option (List ℕ))) × ℕ) × ℕ ↦
          match s.1.1.2.getD (s.1.1.1.1.2.getD s.2 0) none with
          | some p => some (s.2 :: p)
          | none => none)
        (encPair (encPair encQ encUnary) encUnary) (encOption (encList encNat)) := by
      have hr := ComputableInPolyTime.fst (encPair encQ encUnary) encUnary
      have hj := ComputableInPolyTime.snd (encPair encQ encUnary) encUnary
      have hXj := ComputableInPolyTime.listGetDWithInput ((hX.comp hq).comp hr) hj 0
      have hlabXj := ComputableInPolyTime.listGetD_binary (encA := encOption (encList encNat))
        (encL := encLab) none ((hlab.comp hq).comp hr) hXj
      have hjBin := ComputableInPolyTime.unary_to_binary.comp hj
      have hcons : ComputableInPolyTime
          (fun p : (((((ConcreteInstance × List ℕ) × List ℕ) × List (Option (List ℕ))) × ℕ) × ℕ) ×
              List ℕ ↦ some (p.1.2 :: p.2))
          (encPair (encPair (encPair encQ encUnary) encUnary) (encList encNat))
          (encOption (encList encNat)) :=
        polyTime_congr
          ((ComputableInPolyTime.optionSome (encList encNat)).comp
            ((ComputableInPolyTime.cons encNat).comp
              ((hjBin.comp (ComputableInPolyTime.fst _ _)).prod
                (ComputableInPolyTime.snd _ (encList encNat)))))
          fun _ ↦ rfl
      exact polyTime_congr
        (ComputableInPolyTime.optionElimWithInput (body := fun s p ↦ some (s.2 :: p))
          hlabXj (ComputableInPolyTime.const none) hcons)
        fun s ↦ by
          dsimp only [Function.comp_apply]
          cases s.1.1.2.getD (s.1.1.1.1.2.getD s.2 0) none <;> rfl
    have hwhenNone := ComputableInPolyTime.optionElimWithInput
      (body := fun (r : (((ConcreteInstance × List ℕ) × List ℕ) × List (Option (List ℕ))) × ℕ)
          (j : ℕ) ↦
        match r.1.2.getD (r.1.1.1.2.getD j 0) none with
        | some p => some (j :: p)
        | none => none)
      hfind (ComputableInPolyTime.const none) hextend
    exact polyTime_congr
      (ComputableInPolyTime.optionElimWithInput (body := fun _ p ↦ some p) hcur hwhenNone
        ((ComputableInPolyTime.optionSome (encList encNat)).comp
          (ComputableInPolyTime.snd _ (encList encNat))))
      fun r ↦ by
        dsimp only [Function.comp_apply]
        cases r.1.2.getD r.2 none with
        | some _ => rfl
        | none =>
          cases (List.range r.1.1.1.1.n).find? _ <;> rfl
  exact polyTime_congr
    (ComputableInPolyTime.mapWithInput
      (f := fun q k ↦
        match q.2.getD k none with
        | some p => some p
        | none =>
          match (List.range q.1.1.1.n).find? (fun j ↦
              !((ConcreteInstance.rawData q.1.1.1).1.2.getD j false) &&
              (q.1.2.getD j 0 == k) &&
              (q.2.getD (q.1.1.2.getD j 0) none).isSome) with
          | none => none
          | some j =>
            match q.2.getD (q.1.1.2.getD j 0) none with
            | some p => some (j :: p)
            | none => none)
      hrangeM hcell)
    fun _ ↦ rfl

private theorem length_encLab_le {m n r : ℕ} (lab : List (Option (List ℕ)))
    (hlen : lab.length ≤ m)
    (hent : ∀ p ∈ lab, ∀ js, p = some js → js.length ≤ r ∧ ∀ j ∈ js, j < n) :
    (encLab lab).length ≤ m * (2 * (r * (2 * n.size + 1) + 2) + 1) := by
  have helem : ∀ o ∈ lab, (encOption (encList encNat) o).length ≤ r * (2 * n.size + 1) + 2 := by
    intro o ho
    cases o with
    | none => simp [encOption]
    | some js =>
      obtain ⟨hjslen, hjslt⟩ := hent (some js) ho js rfl
      have hlist : (encList encNat js).length ≤ js.length * (2 * n.size + 1) :=
        length_encList_le encNat js fun j hj ↦ by
          have hjlt := hjslt j hj
          exact length_encNat_le_of_lt_two_pow (hjlt.trans (Nat.lt_size_self n))
      have hopt : (encOption (encList encNat) (some js)).length =
          (encList encNat js).length + 1 := by
        simp [encOption]
      rw [hopt]
      have hmul : js.length * (2 * n.size + 1) ≤ r * (2 * n.size + 1) :=
        Nat.mul_le_mul_right _ hjslen
      omega
  exact (length_encList_le _ lab helem).trans (Nat.mul_le_mul_right _ hlen)

private theorem bfsStep_size_inv (I : ConcreteInstance) (X A' : List ℕ) (s : ℕ) :
    ∀ r : ℕ,
      let lab := (bfsStep I X A')^[r] (bfsInit I.m s)
      lab.length = I.m ∧
      ∀ o ∈ lab, ∀ js, o = some js → js.length ≤ r ∧ ∀ j ∈ js, j < I.n := by
  intro r
  induction r with
  | zero =>
    refine ⟨by simp [bfsInit], fun o ho js hjs ↦ ?_⟩
    simp only [Function.iterate_zero_apply] at ho
    unfold bfsInit at ho
    rw [List.mem_map] at ho
    rcases ho with ⟨k, _, hk⟩
    split_ifs at hk
    · rw [← hk] at hjs; injection hjs with hnil; subst hnil; simp
    · rw [← hk] at hjs; cases hjs
  | succ r ih =>
    obtain ⟨hlen, hent⟩ := ih
    rw [Function.iterate_succ_apply']
    set lab := (bfsStep I X A')^[r] (bfsInit I.m s)
    refine ⟨by simp [bfsStep], fun o ho js hjs ↦ ?_⟩
    unfold bfsStep at ho
    rw [List.mem_map] at ho
    rcases ho with ⟨k, _, hk⟩
    rw [← hk] at hjs
    cases hcur : lab.getD k none with
    | some p =>
      rw [hcur] at hjs
      injection hjs with hpeq
      subst hpeq
      have hmem : some p ∈ lab := by
        by_cases hlt : k < lab.length
        · rw [List.getD_eq_getElem _ _ hlt] at hcur; exact hcur ▸ List.getElem_mem hlt
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)] at hcur; cases hcur
      obtain ⟨h1, h2⟩ := hent (some p) hmem p rfl
      exact ⟨h1.trans (Nat.le_succ r), h2⟩
    | none =>
      rw [hcur] at hjs
      dsimp only at hjs
      split at hjs
      · cases hjs
      · rename_i j hfind
        have hjlt : j < I.n := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
        cases hp : lab.getD (X.getD j 0) none with
        | none => rw [hp] at hjs; cases hjs
        | some p =>
          rw [hp] at hjs
          injection hjs with hpeq
          subst hpeq
          have hmem : some p ∈ lab := by
            by_cases hlt : X.getD j 0 < lab.length
            · rw [List.getD_eq_getElem _ _ hlt] at hp; exact hp ▸ List.getElem_mem hlt
            · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)] at hp; cases hp
          obtain ⟨h1, h2⟩ := hent (some p) hmem p rfl
          refine ⟨by simp; omega, fun x hx ↦ ?_⟩
          rcases List.mem_cons.mp hx with rfl | hxp
          · exact hjlt
          · exact h2 x hxp

private theorem polyTime_bfsPaths :
    ComputableInPolyTime
      (fun r : ((ConcreteInstance × List ℕ) × List ℕ) × ℕ ↦
        bfsPaths r.1.1.1 r.1.1.2 r.1.2 r.2)
      (encPair encAdjustInput encUnary) encLab := by
  let encR := encPair encAdjustInput encUnary
  have hpar := ComputableInPolyTime.fst encAdjustInput encUnary
  have hs := ComputableInPolyTime.snd encAdjustInput encUnary
  have hI : ComputableInPolyTime (fun r : ((ConcreteInstance × List ℕ) × List ℕ) × ℕ ↦ r.1.1.1)
      encR ConcreteInstance.encInstance :=
    (ComputableInPolyTime.fst ConcreteInstance.encInstance (encList encNat)).comp
      ((ComputableInPolyTime.fst _ _).comp hpar)
  have hcnt : ComputableInPolyTime (fun r : ((ConcreteInstance × List ℕ) × List ℕ) × ℕ ↦ r.1.1.1.m)
      encR encUnary :=
    polyTime_congr (ConcreteInstance.polyTime_m.comp hI) fun _ ↦ rfl
  have hinit : ComputableInPolyTime
      (fun r : ((ConcreteInstance × List ℕ) × List ℕ) × ℕ ↦ bfsInit r.1.1.1.m r.2)
      encR encLab := by
    have hrange := ComputableInPolyTime.unary_range' hcnt
    have hcell : ComputableInPolyTime
        (fun p : (((ConcreteInstance × List ℕ) × List ℕ) × ℕ) × ℕ ↦
          if p.2 == p.1.2 then some ([] : List ℕ) else none)
        (encPair encR encUnary) (encOption (encList encNat)) :=
      polyTime_congr
        ((ComputableInPolyTime.unary_beq
          (ComputableInPolyTime.snd encR encUnary)
          (hs.comp (ComputableInPolyTime.fst encR encUnary))).ite
          (ComputableInPolyTime.const (some ([] : List ℕ)))
          (ComputableInPolyTime.const none))
        fun _ ↦ rfl
    exact polyTime_congr
      (ComputableInPolyTime.mapWithInput
        (f := fun r k ↦ if k == r.2 then some ([] : List ℕ) else none) hrange hcell)
      fun _ ↦ rfl
  refine polyTime_congr (polyTime_iterateWith
    hpar hcnt hinit polyTime_bfsStep
    (fun r ↦ let L := (encR r).length; L * (2 * (L * (2 * L + 1) + 2) + 1))
    (PolyBounded.of_forall_le 10 3 fun r ↦ by
      set L := (encR r).length
      have h1 : L * (2 * (L * (2 * L + 1) + 2) + 1) = 4 * L ^ 3 + 2 * L ^ 2 + 5 * L := by ring
      rw [h1]
      have h2 : 10 * (L + 1) ^ 3 = 10 * L ^ 3 + 30 * L ^ 2 + 30 * L + 10 := by ring
      rw [h2]; omega) ?_) fun _ ↦ rfl
  intro r i hi
  obtain ⟨hlen, hent⟩ := bfsStep_size_inv r.1.1.1 r.1.1.2 r.1.2 r.2 i
  set L := (encR r).length
  have hI_le : (ConcreteInstance.encInstance r.1.1.1).length ≤ L := by
    have h1 : (ConcreteInstance.encInstance r.1.1.1).length ≤
        (encPair ConcreteInstance.encInstance (encList encNat) r.1.1).length :=
      length_le_encPair_left _ _ r.1.1
    have h2 : (encPair ConcreteInstance.encInstance (encList encNat) r.1.1).length ≤
        (encAdjustInput r.1).length := length_le_encPair_left _ _ r.1
    have h3 : (encAdjustInput r.1).length ≤ L := length_le_encPair_left _ _ r
    omega
  have hmL : r.1.1.1.m ≤ L := r.1.1.1.m_le_length_encInstance.trans hI_le
  have hnL : r.1.1.1.n ≤ L := r.1.1.1.n_le_length_encInstance.trans hI_le
  have hnsize : r.1.1.1.n.size ≤ L := (Nat.size_le_self r.1.1.1.n).trans hnL
  have hbound := length_encLab_le _ (le_of_eq hlen) hent
  have h1 : i * (2 * r.1.1.1.n.size + 1) ≤ L * (2 * L + 1) :=
    Nat.mul_le_mul (hi.trans hmL) (by omega)
  have h2 : 2 * (i * (2 * r.1.1.1.n.size + 1) + 2) + 1 ≤ 2 * (L * (2 * L + 1) + 2) + 1 := by omega
  exact hbound.trans (Nat.mul_le_mul hmL h2)

private theorem polyTime_adjustUpdateList :
    ComputableInPolyTime
      (fun v : ((ConcreteInstance × List ℕ) × List ℕ) × List ℕ ↦
        (List.range v.1.1.1.n).map fun j ↦
          if v.2.any (fun j' ↦ j' == j) then v.1.1.2.getD j 0 else v.1.2.getD j 0)
      (encPair encAdjustInput (encList encNat)) (encList encNat) := by
  let encV := encPair encAdjustInput (encList encNat)
  have hq := ComputableInPolyTime.fst encAdjustInput (encList encNat)
  have hjs := ComputableInPolyTime.snd encAdjustInput (encList encNat)
  have hI : ComputableInPolyTime (fun v : ((ConcreteInstance × List ℕ) × List ℕ) × List ℕ ↦ v.1.1.1)
      encV ConcreteInstance.encInstance :=
    (ComputableInPolyTime.fst ConcreteInstance.encInstance (encList encNat)).comp
      ((ComputableInPolyTime.fst _ _).comp hq)
  have hA' : ComputableInPolyTime
      (fun v : ((ConcreteInstance × List ℕ) × List ℕ) × List ℕ ↦ v.1.1.2)
      encV (encList encNat) :=
    (ComputableInPolyTime.snd ConcreteInstance.encInstance (encList encNat)).comp
      ((ComputableInPolyTime.fst _ _).comp hq)
  have hX : ComputableInPolyTime (fun v : ((ConcreteInstance × List ℕ) × List ℕ) × List ℕ ↦ v.1.2)
      encV (encList encNat) := (ComputableInPolyTime.snd _ _).comp hq
  have hrangeN := ComputableInPolyTime.unary_range' (ConcreteInstance.polyTime_n.comp hI)
  have hstepJ : ComputableInPolyTime
      (fun w : (((ConcreteInstance × List ℕ) × List ℕ) × List ℕ) × ℕ ↦
        if w.1.2.any (fun j' ↦ j' == w.2) then w.1.1.1.2.getD w.2 0 else w.1.1.2.getD w.2 0)
      (encPair encV encUnary) encNat := by
    have hv := ComputableInPolyTime.fst encV encUnary
    have hj := ComputableInPolyTime.snd encV encUnary
    have hjBin := ComputableInPolyTime.unary_to_binary.comp hj
    have hany := ComputableInPolyTime.anyWithInput
      (test := fun (w : (((ConcreteInstance × List ℕ) × List ℕ) × List ℕ) × ℕ) (j' : ℕ) ↦
        j' == w.2)
      (hjs.comp hv)
      (ComputableInPolyTime.beq
        (ComputableInPolyTime.snd (encPair encV encUnary) encNat)
        (hjBin.comp (ComputableInPolyTime.fst (encPair encV encUnary) encNat)))
    have hA'j := ComputableInPolyTime.listGetDWithInput (hA'.comp hv) hj 0
    have hXj := ComputableInPolyTime.listGetDWithInput (hX.comp hv) hj 0
    exact polyTime_congr (hany.ite hA'j hXj) fun _ ↦ rfl
  exact polyTime_congr
    (ComputableInPolyTime.mapWithInput
      (f := fun v j ↦ if v.2.any (fun j' ↦ j' == j) then v.1.1.2.getD j 0 else v.1.2.getD j 0)
      hrangeN hstepJ)
    fun _ ↦ rfl

private theorem polyTime_findDeficientLabeled :
    ComputableInPolyTime
      (fun p : (ConcreteInstance × List ℕ) × List (Option (List ℕ)) ↦
        (List.range p.1.1.m).find? fun k ↦
          isDeficientSchool p.1.1 p.1.2 k && (p.2.getD k none).isSome)
      (encPair (encPair ConcreteInstance.encInstance (encList encNat)) encLab)
      (encOption encUnary) := by
  let encP := encPair (encPair ConcreteInstance.encInstance (encList encNat)) encLab
  have hIX := ComputableInPolyTime.fst (encPair ConcreteInstance.encInstance (encList encNat))
    encLab
  have hlab := ComputableInPolyTime.snd (encPair ConcreteInstance.encInstance (encList encNat))
    encLab
  have hI : ComputableInPolyTime
      (fun p : (ConcreteInstance × List ℕ) × List (Option (List ℕ)) ↦ p.1.1)
      encP ConcreteInstance.encInstance :=
    polyTime_congr
      ((ComputableInPolyTime.fst ConcreteInstance.encInstance (encList encNat)).comp hIX)
      fun _ ↦ rfl
  have hm : ComputableInPolyTime
      (fun p : (ConcreteInstance × List ℕ) × List (Option (List ℕ)) ↦ p.1.1.m)
      encP encUnary :=
    polyTime_congr (ConcreteInstance.polyTime_m.comp hI) fun _ ↦ rfl
  have hrangeM := ComputableInPolyTime.unary_range' hm
  have htest : ComputableInPolyTime
      (fun q : ((ConcreteInstance × List ℕ) × List (Option (List ℕ))) × ℕ ↦
        isDeficientSchool q.1.1.1 q.1.1.2 q.2 && (q.1.2.getD q.2 none).isSome)
      (encPair encP encUnary) encBool := by
    have hp := ComputableInPolyTime.fst encP encUnary
    have hk := ComputableInPolyTime.snd encP encUnary
    have hdef := polyTime_isDeficientSchool.comp ((hIX.comp hp).prod hk)
    have hlk := ComputableInPolyTime.listGetDWithInput (hlab.comp hp) hk none
    have hisS := ComputableInPolyTime.optionIsSome hlk
    exact polyTime_congr
      ((ComputableInPolyTime.of_finite (encIn := encPair encBool encBool) (encOut := encBool)
        fun x : Bool × Bool ↦ x.1 && x.2).comp (hdef.prod hisS))
      fun _ ↦ rfl
  exact polyTime_congr
    (ComputableInPolyTime.findWithInput
      (test := fun p k ↦ isDeficientSchool p.1.1 p.1.2 k && (p.2.getD k none).isSome)
      hrangeM htest)
    fun _ ↦ rfl

private theorem polyTime_adjustStepList :
    ComputableInPolyTime
      (fun q : (ConcreteInstance × List ℕ) × List ℕ ↦ adjustStepList q.1.1 q.1.2 q.2)
      encAdjustInput (encList encNat) := by
  have hI : ComputableInPolyTime (fun q : (ConcreteInstance × List ℕ) × List ℕ ↦ q.1.1)
      encAdjustInput ConcreteInstance.encInstance :=
    (ComputableInPolyTime.fst ConcreteInstance.encInstance (encList encNat)).comp
      (ComputableInPolyTime.fst _ _)
  have hA' : ComputableInPolyTime (fun q : (ConcreteInstance × List ℕ) × List ℕ ↦ q.1.2)
      encAdjustInput (encList encNat) :=
    (ComputableInPolyTime.snd ConcreteInstance.encInstance (encList encNat)).comp
      (ComputableInPolyTime.fst _ _)
  have hX : ComputableInPolyTime (fun q : (ConcreteInstance × List ℕ) × List ℕ ↦ q.2)
      encAdjustInput (encList encNat) := ComputableInPolyTime.snd _ _
  have hfindS : ComputableInPolyTime
      (fun q : (ConcreteInstance × List ℕ) × List ℕ ↦ findExcessSchool q.1.1 q.2)
      encAdjustInput (encOption encUnary) :=
    polyTime_congr (polyTime_findExcessSchool.comp (hI.prod hX)) fun _ ↦ rfl
  have hwhenS : ComputableInPolyTime
      (fun r : ((ConcreteInstance × List ℕ) × List ℕ) × ℕ ↦
        let q := r.1; let s := r.2
        let lab := bfsPaths q.1.1 q.2 q.1.2 s
        match (List.range q.1.1.m).find?
            (fun k ↦ isDeficientSchool q.1.1 q.2 k && (lab.getD k none).isSome) with
        | none => q.2
        | some t =>
          match lab.getD t none with
          | none => q.2
          | some js =>
            (List.range q.1.1.n).map fun j ↦
              if js.any (fun j' ↦ j' == j) then q.1.2.getD j 0 else q.2.getD j 0)
      (encPair encAdjustInput encUnary) (encList encNat) := by
    let encR := encPair encAdjustInput encUnary
    have hq := ComputableInPolyTime.fst encAdjustInput encUnary
    have hs := ComputableInPolyTime.snd encAdjustInput encUnary
    have hreorder : ComputableInPolyTime
        (fun r : ((ConcreteInstance × List ℕ) × List ℕ) × ℕ ↦
          (((r.1.1.1, r.1.2), r.1.1.2), r.2))
        encR (encPair encAdjustInput encUnary) :=
      (((hI.comp hq).prod (hX.comp hq)).prod (hA'.comp hq)).prod hs
    have hlab : ComputableInPolyTime
        (fun r : ((ConcreteInstance × List ℕ) × List ℕ) × ℕ ↦
          bfsPaths r.1.1.1 r.1.2 r.1.1.2 r.2)
        encR encLab :=
      polyTime_congr (polyTime_bfsPaths.comp hreorder) fun _ ↦ rfl
    have hfindT : ComputableInPolyTime
        (fun r : ((ConcreteInstance × List ℕ) × List ℕ) × ℕ ↦
          (List.range r.1.1.1.m).find? fun k ↦
            isDeficientSchool r.1.1.1 r.1.2 k &&
              ((bfsPaths r.1.1.1 r.1.2 r.1.1.2 r.2).getD k none).isSome)
        encR (encOption encUnary) :=
      polyTime_congr
        (polyTime_findDeficientLabeled.comp (((hI.comp hq).prod (hX.comp hq)).prod hlab))
        fun _ ↦ rfl
    have hwhenT : ComputableInPolyTime
        (fun u : (((ConcreteInstance × List ℕ) × List ℕ) × ℕ) × ℕ ↦
          match (bfsPaths u.1.1.1.1 u.1.1.2 u.1.1.1.2 u.1.2).getD u.2 none with
          | none => u.1.1.2
          | some js =>
            (List.range u.1.1.1.1.n).map fun j ↦
              if js.any (fun j' ↦ j' == j) then u.1.1.1.2.getD j 0 else u.1.1.2.getD j 0)
        (encPair encR encUnary) (encList encNat) := by
      have hr := ComputableInPolyTime.fst encR encUnary
      have ht := ComputableInPolyTime.snd encR encUnary
      have hlt := ComputableInPolyTime.listGetDWithInput (hlab.comp hr) ht none
      have hwhenJs : ComputableInPolyTime
          (fun v : ((((ConcreteInstance × List ℕ) × List ℕ) × ℕ) × ℕ) × List ℕ ↦
            (List.range v.1.1.1.1.1.n).map fun j ↦
              if v.2.any (fun j' ↦ j' == j) then v.1.1.1.1.2.getD j 0 else v.1.1.1.2.getD j 0)
          (encPair (encPair encR encUnary) (encList encNat)) (encList encNat) :=
        polyTime_congr
          (polyTime_adjustUpdateList.comp
            ((hq.comp (hr.comp (ComputableInPolyTime.fst _ (encList encNat)))).prod
              (ComputableInPolyTime.snd (encPair encR encUnary) (encList encNat))))
          fun _ ↦ rfl
      exact polyTime_congr (polyTime_optionElim hlt ((hX.comp hq).comp hr) hwhenJs)
        fun u ↦ by
          dsimp only [Function.comp_apply]
          cases (bfsPaths u.1.1.1.1 u.1.1.2 u.1.1.1.2 u.1.2).getD u.2 none <;> rfl
    exact polyTime_congr (polyTime_optionElim hfindT (hX.comp hq) hwhenT)
      fun r ↦ by dsimp only [Function.comp_apply]; cases (List.range r.1.1.1.m).find? _ <;> rfl
  exact polyTime_congr (polyTime_optionElim hfindS hX hwhenS)
    fun q ↦ by unfold adjustStepList; dsimp only; cases findExcessSchool q.1.1 q.2 <;> rfl

/-- **Lemma 6 (`lem:g`, polynomial-time part, `main.tex:464-475`)**: Algorithm 1
(`adjustLoopList`) runs in multi-tape Turing machine polynomial time. -/
theorem polyTime_adjustLoopList :
    ComputableInPolyTime adjustLoopList
      (encPair (encPair ConcreteInstance.encInstance (encList encNat)) (encList encNat))
      (encList encNat) := by
  have hI : ComputableInPolyTime (fun q : (ConcreteInstance × List ℕ) × List ℕ ↦ q.1.1)
      encAdjustInput ConcreteInstance.encInstance :=
    (ComputableInPolyTime.fst ConcreteInstance.encInstance (encList encNat)).comp
      (ComputableInPolyTime.fst _ _)
  have hA : ComputableInPolyTime (fun q : (ConcreteInstance × List ℕ) × List ℕ ↦ q.1.2)
      encAdjustInput (encList encNat) :=
    (ComputableInPolyTime.snd ConcreteInstance.encInstance (encList encNat)).comp
      (ComputableInPolyTime.fst _ _)
  have hA' : ComputableInPolyTime (fun q : (ConcreteInstance × List ℕ) × List ℕ ↦ q.2)
      encAdjustInput (encList encNat) := ComputableInPolyTime.snd _ _
  have hpar := hI.prod hA'
  have hcnt : ComputableInPolyTime (fun q : (ConcreteInstance × List ℕ) × List ℕ ↦ q.1.1.m / 2)
      encAdjustInput encUnary :=
    polyTime_congr
      ((ComputableInPolyTime.unary_div_const 2).comp (ConcreteInstance.polyTime_m.comp hI))
      fun _ ↦ rfl
  refine polyTime_congr (polyTime_iterateWith
    hpar hcnt hA polyTime_adjustStepList
    (fun q ↦ let L := (encAdjustInput q).length; L * (2 * L + 1))
    (PolyBounded.of_forall_le 3 2 fun q ↦ by
      set L := (encAdjustInput q).length
      nlinarith) ?_) fun _ ↦ rfl
  intro q i _
  -- Every intermediate list `X_i` has length `≤ max q.1.2.length q.1.1.n ≤ L` and entries
  -- drawn from `q.1.2`, `q.2`, or `0`, so every encoded entry has length `≤ L`.
  set L := (encAdjustInput q).length
  have hlenA : (encList encNat q.1.2).length ≤ L :=
    (length_le_encPair_right _ _ q.1).trans (length_le_encPair_left _ _ q)
  have hlenA' : (encList encNat q.2).length ≤ L := length_le_encPair_right _ _ q
  have hnL : q.1.1.n ≤ L :=
    q.1.1.n_le_length_encInstance.trans
      ((length_le_encPair_left _ _ q.1).trans (length_le_encPair_left _ _ q))
  have hinv : ∀ r : ℕ,
      ((adjustStepList q.1.1 q.2)^[r] q.1.2).length ≤ L ∧
      ∀ x ∈ (adjustStepList q.1.1 q.2)^[r] q.1.2, (encNat x).length ≤ L := by
    intro r
    induction r with
    | zero =>
      refine ⟨(SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) q.1.2).trans
        hlenA, fun x hx ↦
          (SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
            q.1.2 x hx).trans hlenA⟩
    | succ r ih =>
      obtain ⟨hlr, her⟩ := ih
      rw [Function.iterate_succ_apply']
      set Xr := (adjustStepList q.1.1 q.2)^[r] q.1.2
      have hcases : adjustStepList q.1.1 q.2 Xr = Xr ∨
          ∃ js : List ℕ, adjustStepList q.1.1 q.2 Xr =
            (List.range q.1.1.n).map fun j ↦
              if js.any (fun j' ↦ j' == j) then q.2.getD j 0 else Xr.getD j 0 := by
        cases h1 : findExcessSchool q.1.1 Xr with
        | none => left; simp only [adjustStepList, h1]
        | some s =>
          cases h2 : (List.range q.1.1.m).find? (fun k ↦
              isDeficientSchool q.1.1 Xr k &&
                ((bfsPaths q.1.1 Xr q.2 s).getD k none).isSome) with
          | none => left; simp only [adjustStepList, h1, h2]
          | some t =>
            cases h3 : (bfsPaths q.1.1 Xr q.2 s).getD t none with
            | none => left; simp only [adjustStepList, h1, h2, h3]
            | some js => exact Or.inr ⟨js, by simp only [adjustStepList, h1, h2, h3]⟩
      rcases hcases with heq | ⟨js, heq⟩
      · rw [heq]; exact ⟨hlr, her⟩
      · rw [heq]
        refine ⟨by simp [hnL], fun x hx ↦ ?_⟩
        simp only [List.mem_map, List.mem_range] at hx
        rcases hx with ⟨j, _, rfl⟩
        split_ifs
        · by_cases hj : j < q.2.length
          · rw [List.getD_eq_getElem _ _ hj]
            exact (SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
              q.2 _ (List.getElem_mem hj)).trans hlenA'
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]
            change (Nat.bits 0).length ≤ L; simp
        · by_cases hj : j < Xr.length
          · rw [List.getD_eq_getElem _ _ hj]
            exact her _ (List.getElem_mem hj)
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]
            change (Nat.bits 0).length ≤ L; simp
  obtain ⟨hli, hei⟩ := hinv i
  exact (length_encList_le encNat _ hei).trans (Nat.mul_le_mul_right _ hli)

/-! ### End-to-end polynomial-time algorithm for Theorem 1 (`thm:a`, `main.tex:141-144`) -/

/-- Complete polynomial-time algorithm for Theorem 1 (`thm:a`, `main.tex:141-144`): given any
two-group school redistricting instance `I`, constructs a 1-relaxed envy-free allocation. -/
def redistrictTwoGroups (I : ConcreteInstance) : List ℕ :=
  if (ConcreteInstance.rawData I).1.2.count false ==
      (ConcreteInstance.rawData I).1.2.count true then
    let B := (ConcreteInstance.rawData I).2.2
    match findPerfectlySwappedList (I, B) with
    | none => B
    | some B' =>
      let A := computeBalancedList (I, B')
      match findPerfectlySwappedList (I, A) with
      | none => A
      | some A' => adjustLoopList ((I, A), A')
  else
    solveUnequalList I

/-- Correctness of `redistrictTwoGroups` (Theorem 1, `thm:a`, `main.tex:141-144`): for every
concrete two-group instance `I`, `redistrictTwoGroups I` decodes to a valid 1-relaxed envy-free
allocation of `I`. -/
theorem redistrictTwoGroups_spec (I : ConcreteInstance) :
    ∃ hval : I.IsValidAllocList (redistrictTwoGroups I),
      (I.toAllocation (redistrictTwoGroups I) hval).IsOneRelaxedEnvyFree := by
  have hofEq : ∀ L : List ℕ, redistrictTwoGroups I = L →
      (∃ h : I.IsValidAllocList L, (I.toAllocation L h).IsOneRelaxedEnvyFree) →
      ∃ hval : I.IsValidAllocList (redistrictTwoGroups I),
        (I.toAllocation (redistrictTwoGroups I) hval).IsOneRelaxedEnvyFree :=
    fun _ hL h ↦ hL ▸ h
  have hcnt := count_groups_eq_card_groupStudents I
  by_cases heq : (ConcreteInstance.rawData I).1.2.count false =
      (ConcreteInstance.rawData I).1.2.count true
  · have hgrp : (I.toInstance.groupStudents 0).card = (I.toInstance.groupStudents 1).card := by
      omega
    cases hB' : findPerfectlySwappedList (I, (ConcreteInstance.rawData I).2.2) with
    | none =>
      refine hofEq (ConcreteInstance.rawData I).2.2
        (by simp [redistrictTwoGroups, heq, hB']) ?_
      have hno := findPerfectlySwappedList_none_spec I.isValidAllocList_initial hgrp hB'
      rw [I.toAllocation_initial] at hno
      refine ⟨I.isValidAllocList_initial, ?_⟩
      rw [I.toAllocation_initial]
      exact isOneRelaxedEnvyFree_of_no_perfectlySwapped hgrp
        Allocation.isAmountPreserving_initial hno
    | some B' =>
      obtain ⟨hB'_val, hB'_swap⟩ :=
        findPerfectlySwappedList_some_spec I.isValidAllocList_initial hB'
      rw [I.toAllocation_initial] at hB'_swap
      obtain ⟨hA_val, hA_AP, hA_bal⟩ := computeBalancedList_spec hB'_val hB'_swap
      cases hA' : findPerfectlySwappedList (I, computeBalancedList (I, B')) with
      | none =>
        refine hofEq (computeBalancedList (I, B'))
          (by simp [redistrictTwoGroups, heq, hB', hA']) ?_
        have hno := findPerfectlySwappedList_none_spec hA_val hgrp hA'
        exact ⟨hA_val, isOneRelaxedEnvyFree_of_no_perfectlySwapped hgrp hA_AP hno⟩
      | some A' =>
        refine hofEq (adjustLoopList ((I, computeBalancedList (I, B')), A'))
          (by simp [redistrictTwoGroups, heq, hB', hA']) ?_
        obtain ⟨hA'_val, hA'_swap⟩ := findPerfectlySwappedList_some_spec hA_val hA'
        obtain ⟨hX_val, _, _, hX_ef⟩ :=
          adjustLoopList_spec hA_val hA'_val hA_AP hA_bal hA'_swap
        exact ⟨hX_val, hX_ef⟩
  · have hne : (I.toInstance.groupStudents 0).card ≠ (I.toInstance.groupStudents 1).card := by
      omega
    have hbeq : ((ConcreteInstance.rawData I).1.2.count false ==
        (ConcreteInstance.rawData I).1.2.count true) = false := beq_false_of_ne heq
    exact hofEq (solveUnequalList I) (by simp [redistrictTwoGroups, hbeq])
      (solveUnequalList_envyFree I hne)

/-- Multi-tape Turing machine polynomial-time certificate for `redistrictTwoGroups`
(Theorem 1, `thm:a`, `main.tex:141-144`). -/
theorem polyTime_redistrictTwoGroups :
    ComputableInPolyTime redistrictTwoGroups ConcreteInstance.encInstance (encList encNat) := by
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
  have heqCnt := ComputableInPolyTime.unary_beq hcnt0 hcnt1
  have hfindB' : ComputableInPolyTime
      (fun I : ConcreteInstance ↦ findPerfectlySwappedList (I, (ConcreteInstance.rawData I).2.2))
      ConcreteInstance.encInstance (encOption (encList encNat)) :=
    polyTime_congr
      (polyTime_findPerfectlySwappedList.comp
        (ComputableInPolyTime.id'.prod ConcreteInstance.polyTime_initial))
      fun _ ↦ rfl
  have hwhenB' : ComputableInPolyTime
      (fun p : ConcreteInstance × List ℕ ↦
        let A := computeBalancedList p
        match findPerfectlySwappedList (p.1, A) with
        | none => A
        | some A' => adjustLoopList ((p.1, A), A'))
      (encPair ConcreteInstance.encInstance (encList encNat)) (encList encNat) := by
    let encP := encPair ConcreteInstance.encInstance (encList encNat)
    have hI := ComputableInPolyTime.fst ConcreteInstance.encInstance (encList encNat)
    have hA := polyTime_computeBalancedList
    have hfindA' : ComputableInPolyTime
        (fun p : ConcreteInstance × List ℕ ↦
          findPerfectlySwappedList (p.1, computeBalancedList p))
        encP (encOption (encList encNat)) :=
      polyTime_congr (polyTime_findPerfectlySwappedList.comp (hI.prod hA)) fun _ ↦ rfl
    have hwhenA' : ComputableInPolyTime
        (fun q : (ConcreteInstance × List ℕ) × List ℕ ↦
          adjustLoopList ((q.1.1, computeBalancedList q.1), q.2))
        (encPair encP (encList encNat)) (encList encNat) :=
      polyTime_congr
        (polyTime_adjustLoopList.comp
          (((hI.prod hA).comp (ComputableInPolyTime.fst encP (encList encNat))).prod
            (ComputableInPolyTime.snd encP (encList encNat))))
        fun _ ↦ rfl
    exact polyTime_congr (polyTime_optionElim hfindA' hA hwhenA')
      fun p ↦ by dsimp only; cases findPerfectlySwappedList (p.1, computeBalancedList p) <;> rfl
  have hequalBranch : ComputableInPolyTime
      (fun I : ConcreteInstance ↦
        let B := (ConcreteInstance.rawData I).2.2
        match findPerfectlySwappedList (I, B) with
        | none => B
        | some B' =>
          let A := computeBalancedList (I, B')
          match findPerfectlySwappedList (I, A) with
          | none => A
          | some A' => adjustLoopList ((I, A), A'))
      ConcreteInstance.encInstance (encList encNat) :=
    polyTime_congr (polyTime_optionElim hfindB' ConcreteInstance.polyTime_initial hwhenB')
      fun I ↦ by
        dsimp only
        cases findPerfectlySwappedList (I, (ConcreteInstance.rawData I).2.2) <;> rfl
  exact polyTime_congr (heqCnt.ite hequalBranch polyTime_solveUnequalList)
    fun I ↦ by unfold redistrictTwoGroups; rfl

/-- **Theorem 1 (`thm:a`, full algorithmic statement, `main.tex:141-144`)**: there exists a
multi-tape Turing machine polynomial-time algorithm constructing, for every finite two-group
school redistricting instance `I`, a valid 1-relaxed envy-free allocation. -/
theorem exists_polyTime_oneRelaxedEnvyFree :
    ∃ solve : ConcreteInstance → List ℕ,
      ComputableInPolyTime solve ConcreteInstance.encInstance (encList encNat) ∧
      ∀ I : ConcreteInstance,
        ∃ hval : I.IsValidAllocList (solve I),
          (I.toAllocation (solve I) hval).IsOneRelaxedEnvyFree :=
  ⟨redistrictTwoGroups, polyTime_redistrictTwoGroups, redistrictTwoGroups_spec⟩

end Papers.arxiv_2603_19701
