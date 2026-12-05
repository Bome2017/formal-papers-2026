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

public import Papers.arxiv_2608_19081.ForestCore

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Read-Only and In-Memory Word-RAM Machines for the Forest Lemma

This module implements the algorithmic Forest Lemma (`main.tex` Section 2, Lemma) as strictly
first-order read-only `StepMachine`s with exact time and working-memory bounds:

- `encodeDfsData`: injective word serialization of `DfsData n` (`≤ 5 * n + 3` words under
  `DfsInv`).
- `readOnlyDfsMachine`: executes iterative DFS on `diffGraph G sub hsub hsym` (`G - H`) via
  read-only `InputQuery` and two-pointer skipping against `sub` in `≤ 4 * n + 2 * G.numEdges`
  steps and `≤ B_sub + 9 * n + 10` words.
- `readOnlyParityMachine`: computes degree parities of `G - H` in one read-only scan and executes
  the postorder parity pass in `≤ 3 * n + 2 * G.numEdges` steps and `≤ B_sub + 8 * n + 10` words.
- `forestLemmaMachine`: sequential composition of `readOnlyDfsMachine` and
  `readOnlyParityMachine`, establishing the `O(m)`-time, `O(n)`-word Forest Lemma on both plain
  read-only `G` and subtracted multigraphs `G - H`.
-/

public section

open Set
open scoped Graph Sym2 BigOperators

namespace Papers.arxiv_2608_19081

/-! ### 1. Serialization of `DfsData` and Two-Pointer Streaming Helpers -/

section Helpers

/-- Prefix-free word encoding of `DfsData n`. -/
def encodeDfsData {n : ℕ} (d : DfsData n) : List ℕ :=
  d.scanRoot ::
    (encodeFinFun (fun v ↦ encodeBool (d.visited v)) ++
     encodeFinFun (fun v ↦ encodeOptFin (d.parent v)) ++
     encodeFinFun d.nextIdx ++
     encodeList (d.stack.map Fin.val) ++
     encodeList (d.postRev.map Fin.val))

/-- Exact word length of `encodeDfsData d`. -/
theorem length_encodeDfsData {n : ℕ} (d : DfsData n) :
    (encodeDfsData d).length = 3 * n + d.stack.length + d.postRev.length + 3 := by
  simp only [encodeDfsData, List.length_cons, List.length_append, length_encodeFinFun,
    length_encodeList, List.length_map]
  omega

/-- `encodeDfsData` is prefix-free. -/
theorem encodeDfsData_append_inj {n : ℕ} {d₁ d₂ : DfsData n} {r₁ r₂ : List ℕ}
    (h : encodeDfsData d₁ ++ r₁ = encodeDfsData d₂ ++ r₂) :
    d₁ = d₂ ∧ r₁ = r₂ := by
  simp only [encodeDfsData, List.cons_append, List.cons.injEq, List.append_assoc] at h
  obtain ⟨hscan, hrest⟩ := h
  obtain ⟨hvisF, hrest⟩ := encodeFinFun_append_inj hrest
  obtain ⟨hparF, hrest⟩ := encodeFinFun_append_inj hrest
  obtain ⟨hnext, hrest⟩ := encodeFinFun_append_inj hrest
  obtain ⟨hstMap, hrest⟩ := encodeList_append_inj hrest
  obtain ⟨hpoMap, htail⟩ := encodeList_append_inj hrest
  have hvis : d₁.visited = d₂.visited :=
    funext fun v ↦ encodeBool_injective (congrFun hvisF v)
  have hpar : d₁.parent = d₂.parent :=
    funext fun v ↦ encodeOptFin_injective (congrFun hparF v)
  have hst : d₁.stack = d₂.stack := List.map_injective_iff.mpr Fin.val_injective hstMap
  have hpo : d₁.postRev = d₂.postRev := List.map_injective_iff.mpr Fin.val_injective hpoMap
  cases d₁; cases d₂
  simp only at hscan hvis hpar hnext hst hpo
  subst hscan; subst hvis; subst hpar; subst hnext; subst hst; subst hpo
  exact ⟨rfl, htail⟩

/-- Under `DfsInv adj d`, `encodeDfsData d` uses at most `5 * n + 3` words. -/
theorem length_encodeDfsData_le {n : ℕ} {adj : Fin n → List (Fin n)} {d : DfsData n}
    (inv : DfsInv adj d) : (encodeDfsData d).length ≤ 5 * n + 3 := by
  rw [length_encodeDfsData]
  have hs := list_length_le_of_nodup_fin inv.stack_nodup
  have hp := list_length_le_of_nodup_fin inv.postRev_nodup
  omega

/-- Single-step unfolding of `diffRow` on dropped suffixes `(r.drop i)` and `(sub.drop j)`. -/
theorem diffRow_drop_step {n : ℕ} (r sub : List (Fin n)) (i j : ℕ) (hi : i < r.length) :
    diffRow (r.drop i) (sub.drop j) =
      if sub[j]? = some (r[i]'hi) then diffRow (r.drop (i + 1)) (sub.drop (j + 1))
      else (r[i]'hi) :: diffRow (r.drop (i + 1)) (sub.drop j) := by
  rw [List.drop_eq_getElem_cons hi]
  by_cases hj : j < sub.length
  · rw [List.getElem?_eq_getElem hj, List.drop_eq_getElem_cons hj]
    simp only [diffRow_cons_cons, Option.some.injEq]
    by_cases hEq : (r[i]'hi) = (sub[j]'hj)
    · rw [ite_eq_left hEq, ite_eq_left hEq.symm]
    · rw [ite_eq_right hEq, ite_eq_right (Ne.symm hEq)]
  · have hnil : sub.drop j = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_drop]; omega)
    rw [List.getElem?_eq_none (not_lt.mp hj), hnil]
    simp only [diffRow_nil_right, reduceCtorEq, ↓reduceIte]

/-- Parity of `r.length + r.count v` matches the parity of the number of elements `u ≠ v` in `r`.
-/
theorem parity_nonloop_count {n : ℕ} (v : Fin n) (r : List (Fin n)) :
    (r.filter fun u ↦ decide (u ≠ v)).length + r.count v = r.length := by
  induction r with
  | nil => simp
  | cons a t ih =>
    by_cases hav : a = v
    · subst hav
      have h1 : ((a :: t).filter fun u ↦ decide (u ≠ a)).length =
          (t.filter fun u ↦ decide (u ≠ a)).length := by simp
      have h2 : (a :: t).count a = t.count a + 1 := List.count_cons_self
      rw [h1, h2, List.length_cons]
      omega
    · have h1 : ((a :: t).filter fun u ↦ decide (u ≠ v)).length =
          (t.filter fun u ↦ decide (u ≠ v)).length + 1 := by simp [hav]
      have h2 : (a :: t).count v = t.count v := by simp [hav]
      rw [h1, h2, List.length_cons]
      omega

end Helpers

/-! ### 2. Read-Only Two-Pointer DFS Machine (`readOnlyDfsMachine`) -/

section ReadOnlyDfs

/-- Working-memory state of `readOnlyDfsMachine n`. -/
structure ReadOnlyDfsState (n : ℕ) where
  /-- Reordered subsequences `sub` representing sparse `H ⊆ G` to subtract. -/
  sub : Fin n → List (Fin n)
  /-- Cached lengths `|G.row v|` populated during the initial `n`-step scan. -/
  rowLen : Fin n → ℕ
  /-- Vertex cursor for reading `rowLen` (`0 ≤ initPos ≤ n`). -/
  initPos : ℕ
  /-- Raw read-only cursor into `G.row v` for each vertex `v`. -/
  rawIdx : Fin n → ℕ
  /-- Two-pointer cursor into `sub v` for each vertex `v`. -/
  subPos : Fin n → ℕ
  /-- Underlying DFS spanning-forest state matching `DfsData n`. -/
  dfs : DfsData n

/-- Prefix-free injective word encoding of `ReadOnlyDfsState n`. -/
def encodeReadOnlyDfsState {n : ℕ} (s : ReadOnlyDfsState n) : List ℕ :=
  s.initPos ::
    (encodeFinList s.sub ++
     encodeFinFun s.rowLen ++
     encodeFinFun s.rawIdx ++
     encodeFinFun s.subPos ++
     encodeDfsData s.dfs)

/-- `encodeReadOnlyDfsState` is injective. -/
theorem encodeReadOnlyDfsState_injective {n : ℕ} :
    Function.Injective (@encodeReadOnlyDfsState n) := by
  intro s₁ s₂ h
  simp only [encodeReadOnlyDfsState, List.cons.injEq, List.append_assoc] at h
  obtain ⟨hi, hrest⟩ := h
  obtain ⟨hsub, hrest⟩ := encodeFinList_append_inj hrest
  obtain ⟨hrl, hrest⟩ := encodeFinFun_append_inj hrest
  obtain ⟨hri, hrest⟩ := encodeFinFun_append_inj hrest
  obtain ⟨hsp, hrest⟩ := encodeFinFun_append_inj hrest
  have hdfs : s₁.dfs = s₂.dfs := by
    have h' : encodeDfsData s₁.dfs ++ [] = encodeDfsData s₂.dfs ++ [] := by simpa using hrest
    exact (encodeDfsData_append_inj h').1
  cases s₁; cases s₂
  simp only at hi hsub hrl hri hsp hdfs
  subst hi; subst hsub; subst hrl; subst hri; subst hsp; subst hdfs
  rfl

/-- Word length of `encodeReadOnlyDfsState s`. -/
theorem length_encodeReadOnlyDfsState {n : ℕ} (s : ReadOnlyDfsState n) :
    (encodeReadOnlyDfsState s).length =
      (∑ v : Fin n, (s.sub v).length) + 7 * n + s.dfs.stack.length + s.dfs.postRev.length + 4 := by
  simp only [encodeReadOnlyDfsState, List.length_cons, List.length_append, length_encodeFinList,
    length_encodeFinFun, length_encodeDfsData]
  omega

/-- Read-only Word-RAM `StepMachine` executing iterative DFS on `G - H` via two-pointer skipping
against reordered subsequences `sub : Fin n → List (Fin n)`. -/
@[expose]
def readOnlyDfsMachine (n : ℕ) :
    StepMachine n (Fin n → List (Fin n))
      ((Fin n → List (Fin n)) × (Fin n → Option (Fin n)) × List (Fin n)) where
  State := ReadOnlyDfsState n
  encode := encodeReadOnlyDfsState
  encode_injective := encodeReadOnlyDfsState_injective
  init sub :=
    { sub := sub
      rowLen := fun _ ↦ 0
      initPos := 0
      rawIdx := fun _ ↦ 0
      subPos := fun _ ↦ 0
      dfs := DfsData.init n }
  isHalted s := decide (n ≤ s.initPos) && s.dfs.isHalted
  query s :=
    if hi : s.initPos < n then .adjLen ⟨s.initPos, hi⟩
    else
      match s.dfs.stack with
      | [] => .none
      | v :: _ =>
        if s.rawIdx v < s.rowLen v then .adjEntry v (s.rawIdx v)
        else .none
  transition s ans :=
    if hi : s.initPos < n then
      let v : Fin n := ⟨s.initPos, hi⟩
      ({ s with rowLen := Function.update s.rowLen v ans, initPos := s.initPos + 1 }, none)
    else
      match s.dfs.stack with
      | [] =>
        if hr : s.dfs.scanRoot < n then
          let r : Fin n := ⟨s.dfs.scanRoot, hr⟩
          if s.dfs.visited r then
            ({ s with dfs := { s.dfs with scanRoot := s.dfs.scanRoot + 1 } }, none)
          else
            ({ s with
              dfs :=
                { s.dfs with
                  visited := Function.update s.dfs.visited r true,
                  stack := [r],
                  scanRoot := s.dfs.scanRoot + 1 } }, none)
        else (s, none)
      | v :: rest =>
        if s.rawIdx v < s.rowLen v then
          let u : Fin n := ⟨ans % n, Nat.mod_lt ans (Nat.zero_lt_of_lt v.isLt)⟩
          let raw' := Function.update s.rawIdx v (s.rawIdx v + 1)
          if (s.sub v)[s.subPos v]? = some u then
            ({ s with rawIdx := raw', subPos := Function.update s.subPos v (s.subPos v + 1) },
              none)
          else
            let next' := Function.update s.dfs.nextIdx v (s.dfs.nextIdx v + 1)
            if s.dfs.visited u then
              ({ s with rawIdx := raw', dfs := { s.dfs with nextIdx := next' } }, none)
            else
              ({ s with
                rawIdx := raw',
                dfs :=
                  { s.dfs with
                    visited := Function.update s.dfs.visited u true,
                    parent := Function.update s.dfs.parent u (some v),
                    nextIdx := next',
                    stack := u :: v :: rest } }, none)
        else
          ({ s with dfs := { s.dfs with stack := rest, postRev := v :: s.dfs.postRev } }, none)
  result s := (s.sub, s.dfs.parent, s.dfs.postRev.reverse)

/-- Simulation invariant linking `ReadOnlyDfsState` (with `initPos = n`) to pure `dfsIter` on
`H' := diffGraph G sub hsub hsym`. -/
private structure RoDfsSim {n : ℕ} (G : AdjArrayGraph n) (sub : Fin n → List (Fin n))
    (hsub : ∀ v : Fin n, (sub v).Sublist (G.row v))
    (hsym : ∀ u v : Fin n, (sub u).count v = (sub v).count u)
    (s : ReadOnlyDfsState n) : Prop where
  sub_eq : s.sub = sub
  initPos_eq : s.initPos = n
  rowLen_eq : ∀ v : Fin n, s.rowLen v = (G.row v).length
  rawIdx_le : ∀ v : Fin n, s.rawIdx v ≤ (G.row v).length
  subPos_le : ∀ v : Fin n, s.subPos v ≤ (sub v).length
  drop_eq : ∀ v : Fin n,
    (diffRow (G.row v) (sub v)).drop (s.dfs.nextIdx v) =
      diffRow ((G.row v).drop (s.rawIdx v)) ((sub v).drop (s.subPos v))
  dfs_sim : ∃ k : ℕ, s.dfs = dfsIter (diffGraph G sub hsub hsym).row k (DfsData.init n)

private def roDfsMeasure {n : ℕ} (G : AdjArrayGraph n) (sub : Fin n → List (Fin n))
    (s : ReadOnlyDfsState n) : ℕ :=
  dfsMeasure (fun v ↦ diffRow (G.row v) (sub v)) s.dfs +
    ∑ v : Fin n, ((sub v).length - s.subPos v)

private theorem roDfs_step_sim {n : ℕ} (G : AdjArrayGraph n) (sub : Fin n → List (Fin n))
    (hsub : ∀ v : Fin n, (sub v).Sublist (G.row v))
    (hsym : ∀ u v : Fin n, (sub u).count v = (sub v).count u)
    {s : ReadOnlyDfsState n} (hsim : RoDfsSim G sub hsub hsym s)
    (hnot : (readOnlyDfsMachine n).isHalted s = false) :
    let tr := (readOnlyDfsMachine n).transition s (G.answer ((readOnlyDfsMachine n).query s))
    tr.2 = none ∧
    RoDfsSim G sub hsub hsym tr.1 ∧
    roDfsMeasure G sub tr.1 < roDfsMeasure G sub s := by
  let H' := diffGraph G sub hsub hsym
  have hrowH' : ∀ v : Fin n, H'.row v = diffRow (G.row v) (sub v) :=
    fun v ↦ diffGraph_row G sub hsub hsym v
  have hrowFun : H'.row = fun v ↦ diffRow (G.row v) (sub v) := funext hrowH'
  have hnotDfs : s.dfs.isHalted = false := by
    simp only [readOnlyDfsMachine, hsim.initPos_eq, le_refl, decide_true, Bool.true_and] at hnot
    exact hnot
  have hni : ¬ s.initPos < n := by rw [hsim.initPos_eq]; exact Nat.lt_irrefl n
  obtain ⟨k0, hk0⟩ := hsim.dfs_sim
  have hinv : DfsInv H'.row s.dfs := hk0 ▸ dfsIter_inv H'.mem_row_symm k0 _ (dfsInv_init H'.row)
  cases hs : s.dfs.stack with
  | nil =>
    have hscanLt : s.dfs.scanRoot < n := by
      rw [DfsData.isHalted_eq, hs] at hnotDfs
      simp only [List.isEmpty_nil, Bool.true_and, decide_eq_false_iff_not, not_le] at hnotDfs
      exact hnotDfs
    have hstepEq :
        (readOnlyDfsMachine n).transition s (G.answer ((readOnlyDfsMachine n).query s)) =
          ({ s with dfs := dfsStep H'.row s.dfs }, none) := by
      simp only [readOnlyDfsMachine, dite_eq_right hni, hs, dite_eq_left hscanLt]
      rw [dfsStep_nil H'.row hs, dite_eq_left hscanLt]
      by_cases h : s.dfs.visited ⟨s.dfs.scanRoot, hscanLt⟩ = true <;> simp [h, hs]
    rw [hstepEq]
    refine ⟨rfl, ?_, ?_⟩
    · refine
        { sub_eq := hsim.sub_eq
          initPos_eq := hsim.initPos_eq
          rowLen_eq := hsim.rowLen_eq
          rawIdx_le := hsim.rawIdx_le
          subPos_le := hsim.subPos_le
          drop_eq := fun v ↦ by
            have hnx : (dfsStep H'.row s.dfs).nextIdx v = s.dfs.nextIdx v := by
              rw [dfsStep_nil H'.row hs, dite_eq_left hscanLt]
              by_cases h : s.dfs.visited ⟨s.dfs.scanRoot, hscanLt⟩ = true <;> simp [h]
            rw [hnx]; exact hsim.drop_eq v
          dfs_sim := ⟨k0 + 1, by
            rw [dfsIter_add, ← hk0, dfsIter_succ,
              ite_eq_right (by rw [hnotDfs]; simp), dfsIter_zero]⟩ }
    · simp only [roDfsMeasure, ← hrowFun]
      exact Nat.add_lt_add_right (dfsMeasure_step_lt H'.row hnotDfs) _
  | cons v rest =>
    by_cases hraw : s.rawIdx v < (G.row v).length
    · have hraw' : s.rawIdx v < s.rowLen v := by rw [hsim.rowLen_eq v]; exact hraw
      let u : Fin n := (G.row v)[s.rawIdx v]'hraw
      have hq : (readOnlyDfsMachine n).query s = .adjEntry v (s.rawIdx v) := by
        simp [readOnlyDfsMachine, hni, hs, hraw']
      have hans : G.answer ((readOnlyDfsMachine n).query s) = u.val := by
        rw [hq, G.answer_adjEntry_of_lt v hraw]
      have huMod : (⟨u.val % n, Nat.mod_lt u.val (Nat.zero_lt_of_lt v.isLt)⟩ : Fin n) = u :=
        Fin.ext (Nat.mod_eq_of_lt u.isLt)
      have hdropV := hsim.drop_eq v
      rw [diffRow_drop_step (G.row v) (sub v) (s.rawIdx v) (s.subPos v) hraw] at hdropV
      by_cases hmatch : (sub v)[s.subPos v]? = some u
      · have hsubLt : s.subPos v < (sub v).length := by
          by_contra hge
          rw [List.getElem?_eq_none (not_lt.mp hge)] at hmatch
          cases hmatch
        have hstepEq :
            (readOnlyDfsMachine n).transition s (G.answer ((readOnlyDfsMachine n).query s)) =
              ({ s with
                rawIdx := Function.update s.rawIdx v (s.rawIdx v + 1),
                subPos := Function.update s.subPos v (s.subPos v + 1) }, none) := by
          rw [hans]
          simp [readOnlyDfsMachine, hni, hs, hraw', huMod, hsim.sub_eq, hmatch]
        rw [hstepEq]
        refine ⟨rfl, ?_, ?_⟩
        · refine
            { sub_eq := hsim.sub_eq
              initPos_eq := hsim.initPos_eq
              rowLen_eq := hsim.rowLen_eq
              rawIdx_le := fun w ↦ by
                dsimp only
                by_cases hwv : w = v
                · subst hwv; rw [Function.update_self]; omega
                · rw [Function.update_of_ne hwv]; exact hsim.rawIdx_le w
              subPos_le := fun w ↦ by
                dsimp only
                by_cases hwv : w = v
                · subst hwv; rw [Function.update_self]; omega
                · rw [Function.update_of_ne hwv]; exact hsim.subPos_le w
              drop_eq := fun w ↦ by
                dsimp only
                by_cases hwv : w = v
                · subst hwv
                  rw [Function.update_self, Function.update_self]
                  rw [ite_eq_left hmatch] at hdropV
                  exact hdropV
                · rw [Function.update_of_ne hwv, Function.update_of_ne hwv]
                  exact hsim.drop_eq w
              dfs_sim := ⟨k0, hk0⟩ }
        · simp only [roDfsMeasure]
          have hsubDec := sum_sub_update_succ sub s.subPos hsubLt
          omega
      · rw [ite_eq_right hmatch] at hdropV
        have hnextLt : s.dfs.nextIdx v < (H'.row v).length := by
          by_contra hge
          rw [diffGraph_row] at hge
          have hnil : (diffRow (G.row v) (sub v)).drop (s.dfs.nextIdx v) = [] :=
            List.eq_nil_of_length_eq_zero
              (by rw [List.length_drop]; exact Nat.sub_eq_zero_of_le (not_lt.mp hge))
          rw [hnil] at hdropV
          cases hdropV
        have hnextLt' : s.dfs.nextIdx v < (diffRow (G.row v) (sub v)).length := by
          rwa [← hrowH' v]
        have hdropH' : (diffRow (G.row v) (sub v)).drop (s.dfs.nextIdx v) =
            (diffRow (G.row v) (sub v))[s.dfs.nextIdx v]'hnextLt' ::
              (diffRow (G.row v) (sub v)).drop (s.dfs.nextIdx v + 1) :=
          List.drop_eq_getElem_cons hnextLt'
        have hgetDiff : (diffRow (G.row v) (sub v))[s.dfs.nextIdx v]'hnextLt' = u := by
          rw [hdropH'] at hdropV
          exact (List.cons.inj hdropV).1
        have hgetH' : (H'.row v)[s.dfs.nextIdx v]'hnextLt = u := by
          have hcongr : ∀ {l₁ l₂ : List (Fin n)} (h : l₁ = l₂) (i : ℕ) (hi₁ : i < l₁.length),
              l₁[i]'hi₁ = l₂[i]'(h ▸ hi₁) := by rintro _ _ rfl _ _; rfl
          rw [hcongr (hrowH' v) _ hnextLt, hgetDiff]
        have hdropTail : (diffRow (G.row v) (sub v)).drop (s.dfs.nextIdx v + 1) =
            diffRow ((G.row v).drop (s.rawIdx v + 1)) ((sub v).drop (s.subPos v)) := by
          rw [hdropH'] at hdropV
          exact (List.cons.inj hdropV).2
        have hstepEq :
            (readOnlyDfsMachine n).transition s (G.answer ((readOnlyDfsMachine n).query s)) =
              ({ s with
                rawIdx := Function.update s.rawIdx v (s.rawIdx v + 1),
                dfs := dfsStep H'.row s.dfs }, none) := by
          rw [hans]
          simp only [readOnlyDfsMachine, dite_eq_right hni, hs, ite_eq_left hraw', huMod,
            hsim.sub_eq, ite_eq_right hmatch]
          rw [dfsStep_cons_lt H'.row hs hnextLt]
          rw [hgetH']
          split_ifs <;> simp [hs]
        rw [hstepEq]
        refine ⟨rfl, ?_, ?_⟩
        · refine
            { sub_eq := hsim.sub_eq
              initPos_eq := hsim.initPos_eq
              rowLen_eq := hsim.rowLen_eq
              rawIdx_le := fun w ↦ by
                dsimp only
                by_cases hwv : w = v
                · subst hwv; rw [Function.update_self]; omega
                · rw [Function.update_of_ne hwv]; exact hsim.rawIdx_le w
              subPos_le := hsim.subPos_le
              drop_eq := fun w ↦ by
                dsimp only
                have hnxEq : (dfsStep H'.row s.dfs).nextIdx =
                    Function.update s.dfs.nextIdx v (s.dfs.nextIdx v + 1) := by
                  rw [dfsStep_cons_lt H'.row hs hnextLt]; split_ifs <;> rfl
                rw [hnxEq]
                by_cases hwv : w = v
                · subst hwv; rw [Function.update_self, Function.update_self]; exact hdropTail
                · rw [Function.update_of_ne hwv, Function.update_of_ne hwv]; exact hsim.drop_eq w
              dfs_sim := ⟨k0 + 1, by
                rw [dfsIter_add, ← hk0, dfsIter_succ, ite_eq_right (by rw [hnotDfs]; simp),
                  dfsIter_zero]⟩ }
        · simp only [roDfsMeasure, ← hrowFun]
          exact Nat.add_lt_add_right (dfsMeasure_step_lt H'.row hnotDfs) _
    · have hraw' : ¬ s.rawIdx v < s.rowLen v := by rw [hsim.rowLen_eq v]; exact hraw
      have hrawEq : s.rawIdx v = (G.row v).length := le_antisymm (hsim.rawIdx_le v) (not_lt.mp hraw)
      have hdropV := hsim.drop_eq v
      rw [hrawEq, List.drop_length] at hdropV
      have hnilDiff : diffRow ([] : List (Fin n)) ((sub v).drop (s.subPos v)) = [] :=
        diffRow_nil_left _
      rw [hnilDiff] at hdropV
      have hnextGe : ¬ s.dfs.nextIdx v < (H'.row v).length := by
        intro hlt
        have hlen := congrArg List.length hdropV
        rw [List.length_drop, List.length_nil] at hlen
        rw [diffGraph_row] at hlt
        omega
      have hstepEq :
          (readOnlyDfsMachine n).transition s (G.answer ((readOnlyDfsMachine n).query s)) =
            ({ s with dfs := dfsStep H'.row s.dfs }, none) := by
        simp only [readOnlyDfsMachine, dite_eq_right hni, hs, ite_eq_right hraw']
        rw [dfsStep_cons_ge H'.row hs hnextGe]
      rw [hstepEq]
      refine ⟨rfl, ?_, ?_⟩
      · refine
          { sub_eq := hsim.sub_eq
            initPos_eq := hsim.initPos_eq
            rowLen_eq := hsim.rowLen_eq
            rawIdx_le := hsim.rawIdx_le
            subPos_le := hsim.subPos_le
            drop_eq := fun w ↦ by
              have hnx : (dfsStep H'.row s.dfs).nextIdx w = s.dfs.nextIdx w := by
                rw [dfsStep_cons_ge H'.row hs hnextGe]
              rw [hnx]; exact hsim.drop_eq w
            dfs_sim := ⟨k0 + 1, by
              rw [dfsIter_add, ← hk0, dfsIter_succ, ite_eq_right (by rw [hnotDfs]; simp),
                dfsIter_zero]⟩ }
      · simp only [roDfsMeasure, ← hrowFun]
        exact Nat.add_lt_add_right (dfsMeasure_step_lt H'.row hnotDfs) _

/-- **Read-Only DFS Execution Theorem**: on any read-only `G : AdjArrayGraph n` and reordered
subsequences `sub` of `G` with `∑ v, (sub v).length ≤ B_sub`, `readOnlyDfsMachine n` halts in at
most `4 * n + 2 * G.numEdges` steps using at most `B_sub + 9 * n + 4` words, emitting `[]`, and
returning `(sub, (dfsExec H').parent, dfsPost H')` for `H' := diffGraph G sub hsub hsym`. -/
theorem readOnlyDfsMachine_executesWithin {n : ℕ} (G : AdjArrayGraph n)
    (sub : Fin n → List (Fin n)) (B_sub : ℕ)
    (hsub : ∀ v : Fin n, (sub v).Sublist (G.row v))
    (hsym : ∀ u v : Fin n, (sub u).count v = (sub v).count u)
    (hB : ∑ v : Fin n, (sub v).length ≤ B_sub) :
    ∃ sf : ReadOnlyDfsState n,
      (readOnlyDfsMachine n).ExecutesWithin G sub
        (4 * n + 2 * G.numEdges) (B_sub + 9 * n + 4) sf [] ∧
      (readOnlyDfsMachine n).result sf =
        (sub, (dfsExec (diffGraph G sub hsub hsym)).parent,
          dfsPost (diffGraph G sub hsub hsym)) := by
  let H' := diffGraph G sub hsub hsym
  -- Phase 1: `n` steps read `rowLen v := (G.row v).length` for all `v : Fin n`.
  have hinitRun : ∀ k : ℕ, k ≤ n →
      (readOnlyDfsMachine n).run G k ((readOnlyDfsMachine n).init sub) =
        ({ sub := sub,
           rowLen := fun v ↦ if v.val < k then (G.row v).length else 0,
           initPos := k, rawIdx := fun _ ↦ 0, subPos := fun _ ↦ 0,
           dfs := DfsData.init n }, []) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [readOnlyDfsMachine, StepMachine.run_zero]
    | succ k ih =>
      intro hk
      have hkn : k < n := Nat.lt_of_succ_le hk
      rw [show k + 1 = k + 1 from rfl, StepMachine.run_add, ih (Nat.le_of_lt hkn)]
      dsimp only
      let sK : ReadOnlyDfsState n :=
        { sub := sub, rowLen := fun v ↦ if v.val < k then (G.row v).length else 0,
          initPos := k, rawIdx := fun _ ↦ 0, subPos := fun _ ↦ 0, dfs := DfsData.init n }
      have hnotK : (readOnlyDfsMachine n).isHalted sK = false := by
        simp [readOnlyDfsMachine, sK, Nat.not_le.mpr hkn]
      rw [StepMachine.run_succ_of_not_halted _ _ _ hnotK]
      have hupd : Function.update (fun v : Fin n ↦ if v.val < k then (G.row v).length else 0)
          ⟨k, hkn⟩ (G.row ⟨k, hkn⟩).length =
          fun v : Fin n ↦ if v.val < k + 1 then (G.row v).length else 0 := by
        funext v
        by_cases hvk : v = ⟨k, hkn⟩
        · subst hvk; simp [Function.update_self]
        · rw [Function.update_of_ne hvk]
          have hne : v.val ≠ k := fun h ↦ hvk (Fin.ext h)
          by_cases hlt : v.val < k
          · rw [ite_eq_left hlt, ite_eq_left (Nat.lt_succ_of_lt hlt)]
          · rw [ite_eq_right hlt, ite_eq_right (by omega)]
      have htr : (readOnlyDfsMachine n).transition sK
          (G.answer ((readOnlyDfsMachine n).query sK)) =
          ({ sK with
            rowLen := fun v : Fin n ↦ if v.val < k + 1 then (G.row v).length else 0,
            initPos := k + 1 }, none) := by
        simp [readOnlyDfsMachine, sK, hkn, hupd]
      rw [htr]; rfl
  let sMid : ReadOnlyDfsState n :=
    { sub := sub, rowLen := fun v ↦ (G.row v).length, initPos := n,
      rawIdx := fun _ ↦ 0, subPos := fun _ ↦ 0, dfs := DfsData.init n }
  have hmidEq : (readOnlyDfsMachine n).run G n ((readOnlyDfsMachine n).init sub) = (sMid, []) := by
    have h := hinitRun n (le_refl n)
    have hr : (fun v : Fin n ↦ if v.val < n then (G.row v).length else 0) =
        fun v : Fin n ↦ (G.row v).length := funext fun v ↦ by simp [v.isLt]
    rwa [hr] at h
  have hsimMid : RoDfsSim G sub hsub hsym sMid :=
    { sub_eq := by rfl
      initPos_eq := rfl
      rowLen_eq := fun _ ↦ rfl
      rawIdx_le := fun _ ↦ Nat.zero_le _
      subPos_le := fun _ ↦ Nat.zero_le _
      drop_eq := fun _ ↦ rfl
      dfs_sim := ⟨0, (dfsIter_zero _ _).symm⟩ }
  -- Phase 2: simulate until `roDfsMeasure = 0` (`≤ 3 * n + ∑ v, (G.row v).length` steps).
  have hphase2 : ∀ (k : ℕ) (s : ReadOnlyDfsState n),
      RoDfsSim G sub hsub hsym s →
      ((readOnlyDfsMachine n).run G k s).2 = [] ∧
      RoDfsSim G sub hsub hsym ((readOnlyDfsMachine n).run G k s).1 ∧
      (roDfsMeasure G sub s ≤ k →
        (readOnlyDfsMachine n).isHalted ((readOnlyDfsMachine n).run G k s).1 = true) := by
    intro k
    induction k with
    | zero =>
      intro s hsim
      refine ⟨rfl, hsim, fun hm0 ↦ ?_⟩
      by_contra hnot
      have hnot' := Bool.eq_false_iff.mpr hnot
      have hlt := (roDfs_step_sim G sub hsub hsym hsim hnot').2.2
      omega
    | succ k ih =>
      intro s hsim
      by_cases hh : (readOnlyDfsMachine n).isHalted s = true
      · rw [StepMachine.run_of_isHalted _ _ _ hh]
        exact ⟨rfl, hsim, fun _ ↦ hh⟩
      · have hhF := Bool.eq_false_iff.mpr hh
        obtain ⟨hnone, hsim', hlt⟩ := roDfs_step_sim G sub hsub hsym hsim hhF
        rcases htr : (readOnlyDfsMachine n).transition s
            (G.answer ((readOnlyDfsMachine n).query s)) with ⟨s', o⟩
        rw [htr] at hnone hsim' hlt
        dsimp only at hnone hsim' hlt
        subst hnone
        rw [StepMachine.run_succ_of_not_halted _ _ _ hhF, htr]
        obtain ⟨ho, hsimF, hhaltF⟩ := ih s' hsim'
        exact ⟨ho, hsimF, fun hm ↦ hhaltF (by omega)⟩
  let M2 := 3 * n + ∑ v : Fin n, (G.row v).length
  have hmeasMid : roDfsMeasure G sub sMid = M2 := by
    simp only [roDfsMeasure, sMid, dfsMeasure_init, Nat.sub_zero, M2]
    have hsum : (∑ v : Fin n, (diffRow (G.row v) (sub v)).length) +
        (∑ v : Fin n, (sub v).length) = ∑ v : Fin n, (G.row v).length := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [diffRow_length_of_sublist (hsub v)]
      have hle := (hsub v).length_le
      omega
    omega
  obtain ⟨hout2, hsimF, hhaltF⟩ := hphase2 M2 sMid hsimMid
  have hhalt2 : (readOnlyDfsMachine n).isHalted ((readOnlyDfsMachine n).run G M2 sMid).1 = true :=
    hhaltF (le_of_eq hmeasMid)
  let sf := ((readOnlyDfsMachine n).run G M2 sMid).1
  have hrunTotal : (readOnlyDfsMachine n).run G (n + M2) ((readOnlyDfsMachine n).init sub) =
      (sf, []) := by
    rw [StepMachine.run_add, hmidEq]
    dsimp only
    rw [List.nil_append]
    exact Prod.ext rfl hout2
  have hwordSim : ∀ s : ReadOnlyDfsState n, RoDfsSim G sub hsub hsym s →
      (readOnlyDfsMachine n).wordSize s ≤ B_sub + 9 * n + 4 := by
    intro s hs
    obtain ⟨k', hk'⟩ := hs.dfs_sim
    have hinv' : DfsInv H'.row s.dfs := hk' ▸ dfsIter_inv H'.mem_row_symm k' _ (dfsInv_init H'.row)
    change (encodeReadOnlyDfsState s).length ≤ B_sub + 9 * n + 4
    rw [length_encodeReadOnlyDfsState, hs.sub_eq]
    have hst := list_length_le_of_nodup_fin hinv'.stack_nodup
    have hpo := list_length_le_of_nodup_fin hinv'.postRev_nodup
    omega
  have hspace : ∀ t ≤ n + M2,
      (readOnlyDfsMachine n).wordSize
        ((readOnlyDfsMachine n).run G t ((readOnlyDfsMachine n).init sub)).1 ≤
      B_sub + 9 * n + 4 := by
    intro t ht
    by_cases htn : t ≤ n
    · rw [hinitRun t htn]
      change (encodeReadOnlyDfsState _).length ≤ B_sub + 9 * n + 4
      rw [length_encodeReadOnlyDfsState]
      simp only [DfsData.init_stack, DfsData.init_postRev, List.length_nil]
      omega
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ t by omega)
      rw [StepMachine.run_add, hmidEq]
      dsimp only
      exact hwordSim _ (hphase2 d sMid hsimMid).2.1
  have hTle : n + M2 ≤ 4 * n + 2 * G.numEdges := by
    have hrow := G.sum_length_row_le_two_mul_numEdges
    omega
  have hexec : (readOnlyDfsMachine n).ExecutesWithin G sub
      (4 * n + 2 * G.numEdges) (B_sub + 9 * n + 4) sf [] :=
    (StepMachine.ExecutesWithin.mk hrunTotal hhalt2 hspace).mono hTle (le_refl _)
  refine ⟨sf, hexec, ?_⟩
  obtain ⟨kF, hkF⟩ := hsimF.dfs_sim
  have hdfsHalt : sf.dfs.isHalted = true := by
    change (decide (n ≤ sf.initPos) && sf.dfs.isHalted) = true at hhalt2
    exact ((Bool.and_eq_true _ _).mp hhalt2).2
  have hdfsEq : sf.dfs = dfsExec H' := by
    rw [hkF]
    exact dfsIter_eq_dfsExec_of_halted H' kF (hkF ▸ hdfsHalt)
  change (sf.sub, sf.dfs.parent, sf.dfs.postRev.reverse) =
    (sub, (dfsExec H').parent, dfsPost H')
  rw [hsimF.sub_eq, hdfsEq, dfsPost_eq]

end ReadOnlyDfs

/-! ### 3. Read-Only Parity-Pass Machine (`readOnlyParityMachine`) and Combined Forest Lemma -/

section ReadOnlyParity

/-- Working-memory state of `readOnlyParityMachine n`. -/
structure ReadOnlyParityState (n : ℕ) where
  /-- Reordered subsequences `sub` representing sparse `H ⊆ G` to subtract. -/
  sub : Fin n → List (Fin n)
  /-- Spanning-forest parent pointers produced by `readOnlyDfsMachine`. -/
  parent : Fin n → Option (Fin n)
  /-- Remaining vertices in postorder to process during Phase B. -/
  remPost : List (Fin n)
  /-- Current vertex parity array (`par v = true` iff odd). -/
  par : Fin n → Bool
  /-- Selected forest edges accumulated during Phase B. -/
  acc : List (Fin n × Fin n)
  /-- Phase flag: `0` = scanning `G - H` for initial parities, `1` = postorder pass. -/
  phase : ℕ
  /-- Current vertex index (`0 ≤ curV ≤ n`) during Phase 0. -/
  curV : ℕ
  /-- Sub-stage in Phase 0: `0` = read `|G.row curV|`, `1` = scan `G.row curV`. -/
  subStage : ℕ
  /-- Cached `|G.row curV|` in Phase 0. -/
  rowLen : ℕ
  /-- Raw read cursor in `G.row curV` in Phase 0. -/
  rawIdx : ℕ
  /-- Two-pointer cursor in `sub curV` in Phase 0. -/
  subPos : ℕ

/-- Prefix-free word encoding of `ReadOnlyParityState n`. -/
def encodeReadOnlyParityState {n : ℕ} (s : ReadOnlyParityState n) : List ℕ :=
  [s.phase, s.curV, s.subStage, s.rowLen, s.rawIdx, s.subPos] ++
    encodeFinList s.sub ++
    encodeFinFun (fun v ↦ encodeOptFin (s.parent v)) ++
    encodeFinFun (fun v ↦ encodeBool (s.par v)) ++
    encodeList (s.remPost.map Fin.val) ++
    encodeList (encodeEdgeList s.acc)

/-- `encodeReadOnlyParityState` is injective. -/
theorem encodeReadOnlyParityState_injective {n : ℕ} :
    Function.Injective (@encodeReadOnlyParityState n) := by
  intro s₁ s₂ h
  simp only [encodeReadOnlyParityState, List.cons_append, List.nil_append, List.cons.injEq] at h
  obtain ⟨hph, hcv, hss, hrl, hri, hsp, hrest⟩ := h
  simp only [List.append_assoc] at hrest
  obtain ⟨hsub, hrest⟩ := encodeFinList_append_inj hrest
  obtain ⟨hparF, hrest⟩ := encodeFinFun_append_inj hrest
  obtain ⟨hboolF, hrest⟩ := encodeFinFun_append_inj hrest
  obtain ⟨hpostMap, hrest⟩ := encodeList_append_inj hrest
  have haccEnc : encodeEdgeList s₁.acc = encodeEdgeList s₂.acc := by
    have h' : encodeList (encodeEdgeList s₁.acc) ++ [] =
        encodeList (encodeEdgeList s₂.acc) ++ [] := by simpa using hrest
    exact (encodeList_append_inj h').1
  have hpar : s₁.parent = s₂.parent := funext fun v ↦ encodeOptFin_injective (congrFun hparF v)
  have hbool : s₁.par = s₂.par := funext fun v ↦ encodeBool_injective (congrFun hboolF v)
  have hpost : s₁.remPost = s₂.remPost := List.map_injective_iff.mpr Fin.val_injective hpostMap
  have hacc : s₁.acc = s₂.acc := encodeEdgeList_injective haccEnc
  cases s₁; cases s₂
  simp only at hph hcv hss hrl hri hsp hsub hpar hbool hpost hacc
  subst hph; subst hcv; subst hss; subst hrl; subst hri; subst hsp
  subst hsub; subst hpar; subst hbool; subst hpost; subst hacc
  rfl

/-- Exact word length of `encodeReadOnlyParityState s`. -/
theorem length_encodeReadOnlyParityState {n : ℕ} (s : ReadOnlyParityState n) :
    (encodeReadOnlyParityState s).length =
      (∑ v : Fin n, (s.sub v).length) + 3 * n + s.remPost.length + 2 * s.acc.length + 8 := by
  simp only [encodeReadOnlyParityState, List.length_append, List.length_cons, List.length_nil,
    length_encodeFinList, length_encodeFinFun, length_encodeList, List.length_map,
    length_encodeEdgeList]
  omega

/-- Read-only Word-RAM `StepMachine` computing degree parities of `G - H` in one pass and
executing the postorder parity pass of the Forest Lemma (`main.tex` Section 2). -/
@[expose]
def readOnlyParityMachine (n : ℕ) :
    StepMachine n ((Fin n → List (Fin n)) × (Fin n → Option (Fin n)) × List (Fin n))
      (List (Fin n × Fin n)) where
  State := ReadOnlyParityState n
  encode := encodeReadOnlyParityState
  encode_injective := encodeReadOnlyParityState_injective
  init inp :=
    { sub := inp.1
      parent := inp.2.1
      remPost := inp.2.2
      par := fun _ ↦ false
      acc := []
      phase := 0
      curV := 0
      subStage := 0
      rowLen := 0
      rawIdx := 0
      subPos := 0 }
  isHalted s := decide (s.phase = 1) && s.remPost.isEmpty
  query s :=
    if s.phase = 0 then
      if hv : s.curV < n then
        if s.subStage = 0 then .adjLen ⟨s.curV, hv⟩
        else if s.rawIdx < s.rowLen then .adjEntry ⟨s.curV, hv⟩ s.rawIdx
        else .none
      else .none
    else .none
  transition s ans :=
    if s.phase = 0 then
      if hv : s.curV < n then
        let v : Fin n := ⟨s.curV, hv⟩
        if s.subStage = 0 then
          ({ s with rowLen := ans, rawIdx := 0, subPos := 0, subStage := 1 }, none)
        else if s.rawIdx < s.rowLen then
          let u : Fin n := ⟨ans % n, Nat.mod_lt ans (Nat.zero_lt_of_lt hv)⟩
          if (s.sub v)[s.subPos]? = some u then
            ({ s with rawIdx := s.rawIdx + 1, subPos := s.subPos + 1 }, none)
          else if u ≠ v then
            ({ s with
              par := Function.update s.par v (!s.par v),
              rawIdx := s.rawIdx + 1 }, none)
          else
            ({ s with rawIdx := s.rawIdx + 1 }, none)
        else
          ({ s with curV := s.curV + 1, subStage := 0, rowLen := 0, rawIdx := 0, subPos := 0 },
            none)
      else
        ({ s with phase := 1 }, none)
    else
      match s.remPost with
      | [] => (s, none)
      | v :: rest =>
        if s.par v then
          match s.parent v with
          | some p =>
            ({ s with
              remPost := rest,
              par := Function.update s.par p (!s.par p),
              acc := (v, p) :: s.acc }, none)
          | none => ({ s with remPost := rest }, none)
        else
          ({ s with remPost := rest }, none)
  result s := s.acc

private theorem parity_scan_row {n : ℕ} (G : AdjArrayGraph n)
    (sub : Fin n → List (Fin n)) (parent : Fin n → Option (Fin n)) (post : List (Fin n))
    (v : Fin n) :
    ∀ (rem : ℕ) (rawIdx subPos : ℕ) (par : Fin n → Bool),
      rawIdx + rem = (G.row v).length →
      let s0 : ReadOnlyParityState n :=
        { sub := sub, parent := parent, remPost := post, par := par, acc := [],
          phase := 0, curV := v.val, subStage := 1, rowLen := (G.row v).length,
          rawIdx := rawIdx, subPos := subPos }
      let filt := (diffRow ((G.row v).drop rawIdx) ((sub v).drop subPos)).filter
        fun u ↦ decide (u ≠ v)
      (readOnlyParityMachine n).run G (rem + 1) s0 =
        ({ s0 with
          par := Function.update par v (xor (par v) (decide (Odd filt.length))),
          curV := v.val + 1, subStage := 0, rowLen := 0, rawIdx := 0, subPos := 0 }, []) ∧
      ∀ t ≤ rem + 1,
        ((readOnlyParityMachine n).run G t s0).1.sub = sub ∧
        ((readOnlyParityMachine n).run G t s0).1.remPost = post ∧
        ((readOnlyParityMachine n).run G t s0).1.acc = [] := by
  intro rem
  induction rem with
  | zero =>
    intro rawIdx subPos par hlen
    have hEq : rawIdx = (G.row v).length := by omega
    subst hEq
    let s0 : ReadOnlyParityState n :=
      { sub := sub, parent := parent, remPost := post, par := par, acc := [],
        phase := 0, curV := v.val, subStage := 1, rowLen := (G.row v).length,
        rawIdx := (G.row v).length, subPos := subPos }
    have hnot : (readOnlyParityMachine n).isHalted s0 = false := by
      simp [readOnlyParityMachine, s0]
    have hdrop : (G.row v).drop (G.row v).length = [] := List.drop_length
    have hupd : Function.update par v (xor (par v) false) = par := by
      funext w
      by_cases hwv : w = v
      · subst hwv; rw [Function.update_self]; cases par w <;> rfl
      · rw [Function.update_of_ne hwv]
    have htr : (readOnlyParityMachine n).transition s0
        (G.answer ((readOnlyParityMachine n).query s0)) =
        ({ s0 with curV := v.val + 1, subStage := 0, rowLen := 0, rawIdx := 0, subPos := 0 },
          none) := by
      simp [readOnlyParityMachine, s0, v.isLt]
    refine ⟨?_, fun t ht ↦ ?_⟩
    · rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, htr]
      change ({ s0 with curV := v.val + 1, subStage := 0, rowLen := 0, rawIdx := 0, subPos := 0 },
        []) = _
      simp only [s0, hdrop, diffRow_nil_left, List.filter_nil, List.length_nil, Nat.not_odd_zero,
        decide_false, hupd]; rfl
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
      · exact ⟨rfl, rfl, rfl⟩
      · rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, htr]
        exact ⟨rfl, rfl, rfl⟩
  | succ rem ih =>
    intro rawIdx subPos par hlen
    have hlt : rawIdx < (G.row v).length := by omega
    let u : Fin n := (G.row v)[rawIdx]'hlt
    let s0 : ReadOnlyParityState n :=
      { sub := sub, parent := parent, remPost := post, par := par, acc := [],
        phase := 0, curV := v.val, subStage := 1, rowLen := (G.row v).length,
        rawIdx := rawIdx, subPos := subPos }
    have hnot : (readOnlyParityMachine n).isHalted s0 = false := by
      simp [readOnlyParityMachine, s0]
    have hq : (readOnlyParityMachine n).query s0 = .adjEntry v rawIdx := by
      simp [readOnlyParityMachine, s0, v.isLt, hlt]
    have hans : G.answer ((readOnlyParityMachine n).query s0) = u.val := by
      rw [hq, G.answer_adjEntry_of_lt v hlt]
    have huMod : (⟨u.val % n, Nat.mod_lt u.val (Nat.zero_lt_of_lt v.isLt)⟩ : Fin n) = u :=
      Fin.ext (Nat.mod_eq_of_lt u.isLt)
    have hdiff := diffRow_drop_step (G.row v) (sub v) rawIdx subPos hlt
    by_cases hmatch : (sub v)[subPos]? = some u
    · let s1 : ReadOnlyParityState n := { s0 with rawIdx := rawIdx + 1, subPos := subPos + 1 }
      have hstep : (readOnlyParityMachine n).transition s0
          (G.answer ((readOnlyParityMachine n).query s0)) = (s1, none) := by
        rw [hans]; simp [readOnlyParityMachine, s0, s1, v.isLt, hlt, huMod, hmatch]
      obtain ⟨hrun1, hsp1⟩ := ih (rawIdx + 1) (subPos + 1) par (by omega)
      refine ⟨?_, fun t ht ↦ ?_⟩
      · rw [show rem + 1 + 1 = (rem + 1) + 1 from rfl,
          StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
        dsimp only
        rw [hrun1, hdiff, ite_eq_left hmatch]
      · cases t with
        | zero => exact ⟨rfl, rfl, rfl⟩
        | succ t' =>
          rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
          dsimp only
          exact hsp1 t' (by omega)
    · by_cases huv : u ≠ v
      · let par1 := Function.update par v (!par v)
        let s1 : ReadOnlyParityState n := { s0 with par := par1, rawIdx := rawIdx + 1 }
        have hstep : (readOnlyParityMachine n).transition s0
            (G.answer ((readOnlyParityMachine n).query s0)) = (s1, none) := by
          rw [hans]; simp [readOnlyParityMachine, s0, s1, par1, v.isLt, hlt, huMod, hmatch, huv]
        obtain ⟨hrun1, hsp1⟩ := ih (rawIdx + 1) subPos par1 (by omega)
        have hfiltStep :
            ((diffRow ((G.row v).drop rawIdx) ((sub v).drop subPos)).filter
              fun w ↦ decide (w ≠ v)).length =
            ((diffRow ((G.row v).drop (rawIdx + 1)) ((sub v).drop subPos)).filter
              fun w ↦ decide (w ≠ v)).length + 1 := by
          rw [hdiff, ite_eq_right hmatch, List.filter_cons, ite_eq_left (decide_eq_true huv),
            List.length_cons]
        have hupdEq :
            Function.update par1 v
              (xor (par1 v) (decide (Odd ((diffRow ((G.row v).drop (rawIdx + 1))
                ((sub v).drop subPos)).filter fun w ↦ decide (w ≠ v)).length))) =
            Function.update par v
              (xor (par v) (decide (Odd ((diffRow ((G.row v).drop rawIdx)
                ((sub v).drop subPos)).filter fun w ↦ decide (w ≠ v)).length))) := by
          funext w
          by_cases hwv : w = v
          · subst hwv
            dsimp only [par1]
            rw [Function.update_self, Function.update_self, Function.update_self, hfiltStep]
            generalize ((diffRow ((G.row w).drop (rawIdx + 1)) ((sub w).drop subPos)).filter
              fun z ↦ decide (z ≠ w)).length = m
            have hoddSucc : decide (Odd (m + 1)) = !(decide (Odd m)) := by
              cases hm : decide (Odd m) with
              | true =>
                have ho : Odd m := decide_eq_true_eq.mp hm
                have hno : ¬ Odd (m + 1) := by rw [Nat.odd_iff] at ho ⊢; omega
                simp [hno]
              | false =>
                have hno : ¬ Odd m := decide_eq_false_iff_not.mp hm
                have ho : Odd (m + 1) := by rw [Nat.odd_iff] at hno ⊢; omega
                simp [ho]
            rw [hoddSucc]
            cases par w <;> cases decide (Odd m) <;> rfl
          · dsimp only [par1]
            rw [Function.update_of_ne hwv, Function.update_of_ne hwv, Function.update_of_ne hwv]
        refine ⟨?_, fun t ht ↦ ?_⟩
        · rw [show rem + 1 + 1 = (rem + 1) + 1 from rfl,
            StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
          dsimp only
          rw [hrun1, hupdEq]
        · cases t with
          | zero => exact ⟨rfl, rfl, rfl⟩
          | succ t' =>
            rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
            dsimp only
            exact hsp1 t' (by omega)
      · have huvEq : u = v := not_not.mp huv
        let s1 : ReadOnlyParityState n := { s0 with rawIdx := rawIdx + 1 }
        have hstep : (readOnlyParityMachine n).transition s0
            (G.answer ((readOnlyParityMachine n).query s0)) = (s1, none) := by
          rw [hans]
          simp [readOnlyParityMachine, s0, s1, v.isLt, hlt, huMod, hmatch, huv]
        obtain ⟨hrun1, hsp1⟩ := ih (rawIdx + 1) subPos par (by omega)
        have hfiltEq :
            (diffRow ((G.row v).drop rawIdx) ((sub v).drop subPos)).filter
              (fun w ↦ decide (w ≠ v)) =
            (diffRow ((G.row v).drop (rawIdx + 1)) ((sub v).drop subPos)).filter
              (fun w ↦ decide (w ≠ v)) := by
          dsimp only [u] at huvEq
          rw [hdiff, ite_eq_right hmatch, List.filter_cons, huvEq]
          simp
        refine ⟨?_, fun t ht ↦ ?_⟩
        · rw [show rem + 1 + 1 = (rem + 1) + 1 from rfl,
            StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
          dsimp only
          rw [hrun1, hfiltEq]
        · cases t with
          | zero => exact ⟨rfl, rfl, rfl⟩
          | succ t' =>
            rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
            dsimp only
            exact hsp1 t' (by omega)

private theorem parity_phase1_run {n : ℕ} (G : AdjArrayGraph n)
    (sub : Fin n → List (Fin n)) (parent : Fin n → Option (Fin n)) :
    ∀ (rem : List (Fin n)) (par : Fin n → Bool) (acc : List (Fin n × Fin n)),
      let s0 : ReadOnlyParityState n :=
        { sub := sub, parent := parent, remPost := rem, par := par, acc := acc,
          phase := 1, curV := n, subStage := 0, rowLen := 0, rawIdx := 0, subPos := 0 }
      ∃ sf : ReadOnlyParityState n,
        (readOnlyParityMachine n).run G rem.length s0 = (sf, []) ∧
        (readOnlyParityMachine n).isHalted sf = true ∧
        sf.acc = parityPassAux parent rem par acc ∧
        ∀ t ≤ rem.length,
          ((readOnlyParityMachine n).run G t s0).1.sub = sub ∧
          ((readOnlyParityMachine n).run G t s0).1.remPost.length +
            ((readOnlyParityMachine n).run G t s0).1.acc.length ≤ rem.length + acc.length := by
  intro rem
  induction rem with
  | nil =>
    intro par acc
    let s0 : ReadOnlyParityState n :=
      { sub := sub, parent := parent, remPost := [], par := par, acc := acc,
        phase := 1, curV := n, subStage := 0, rowLen := 0, rawIdx := 0, subPos := 0 }
    refine ⟨s0, rfl, by simp [readOnlyParityMachine, s0], (parityPassAux_nil _ _ _).symm,
      fun t ht ↦ ?_⟩
    have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
    subst ht0
    exact ⟨rfl, le_refl _⟩
  | cons v rest ih =>
    intro par acc
    let s0 : ReadOnlyParityState n :=
      { sub := sub, parent := parent, remPost := v :: rest, par := par, acc := acc,
        phase := 1, curV := n, subStage := 0, rowLen := 0, rawIdx := 0, subPos := 0 }
    have hnot : (readOnlyParityMachine n).isHalted s0 = false := by
      simp [readOnlyParityMachine, s0]
    by_cases hpv : par v = true
    · cases hparV : parent v with
      | none =>
        let s1 : ReadOnlyParityState n := { s0 with remPost := rest }
        have hstep : (readOnlyParityMachine n).transition s0
            (G.answer ((readOnlyParityMachine n).query s0)) = (s1, none) := by
          simp [readOnlyParityMachine, s0, s1, hpv, hparV]
        obtain ⟨sf, hrun1, hhalt1, hacc1, hsp1⟩ := ih par acc
        refine ⟨sf, ?_, hhalt1, ?_, fun t ht ↦ ?_⟩
        · rw [List.length_cons, StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
          exact hrun1
        · rw [parityPassAux_cons, ite_eq_left hpv, hparV]; exact hacc1
        · cases t with
          | zero => exact ⟨rfl, le_refl _⟩
          | succ t' =>
            rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
            dsimp only
            obtain ⟨h1, h2⟩ := hsp1 t' (by simp only [List.length_cons] at ht; omega)
            exact ⟨h1, by dsimp only [s1, s0] at h2 ⊢; simp only [List.length_cons]; omega⟩
      | some p =>
        let par1 := Function.update par p (!par p)
        let s1 : ReadOnlyParityState n :=
          { s0 with remPost := rest, par := par1, acc := (v, p) :: acc }
        have hstep : (readOnlyParityMachine n).transition s0
            (G.answer ((readOnlyParityMachine n).query s0)) = (s1, none) := by
          simp [readOnlyParityMachine, s0, s1, par1, hpv, hparV]
        obtain ⟨sf, hrun1, hhalt1, hacc1, hsp1⟩ := ih par1 ((v, p) :: acc)
        refine ⟨sf, ?_, hhalt1, ?_, fun t ht ↦ ?_⟩
        · rw [List.length_cons, StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
          exact hrun1
        · rw [parityPassAux_cons, ite_eq_left hpv, hparV]; exact hacc1
        · cases t with
          | zero => exact ⟨rfl, le_refl _⟩
          | succ t' =>
            rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
            dsimp only
            obtain ⟨h1, h2⟩ := hsp1 t' (by simp only [List.length_cons] at ht; omega)
            exact ⟨h1, by dsimp only [s1, s0] at h2 ⊢; simp only [List.length_cons] at h2 ⊢; omega⟩
    · let s1 : ReadOnlyParityState n := { s0 with remPost := rest }
      have hstep : (readOnlyParityMachine n).transition s0
          (G.answer ((readOnlyParityMachine n).query s0)) = (s1, none) := by
        simp [readOnlyParityMachine, s0, s1, hpv]
      obtain ⟨sf, hrun1, hhalt1, hacc1, hsp1⟩ := ih par acc
      refine ⟨sf, ?_, hhalt1, ?_, fun t ht ↦ ?_⟩
      · rw [List.length_cons, StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
        exact hrun1
      · rw [parityPassAux_cons, ite_eq_right hpv]; exact hacc1
      · cases t with
        | zero => exact ⟨rfl, le_refl _⟩
        | succ t' =>
          rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
          dsimp only
          obtain ⟨h1, h2⟩ := hsp1 t' (by simp only [List.length_cons] at ht; omega)
          exact ⟨h1, by dsimp only [s1, s0] at h2 ⊢; simp only [List.length_cons]; omega⟩

/-- **Read-Only Parity Machine Execution Theorem**: computes `forestLemmaEdges H'` for
`H' := diffGraph G sub hsub hsym` in at most `3 * n + 2 * G.numEdges + 1` steps and
`B_sub + 6 * n + 8` words. -/
theorem readOnlyParityMachine_executesWithin {n : ℕ} (G : AdjArrayGraph n)
    (sub : Fin n → List (Fin n)) (B_sub : ℕ)
    (hsub : ∀ v : Fin n, (sub v).Sublist (G.row v))
    (hsym : ∀ u v : Fin n, (sub u).count v = (sub v).count u)
    (hB : ∑ v : Fin n, (sub v).length ≤ B_sub) :
    let H' := diffGraph G sub hsub hsym
    let inp := (sub, (dfsExec H').parent, dfsPost H')
    ∃ sf : ReadOnlyParityState n,
      (readOnlyParityMachine n).ExecutesWithin G inp
        (3 * n + 2 * G.numEdges + 1) (B_sub + 6 * n + 8) sf [] ∧
      (readOnlyParityMachine n).result sf = forestLemmaEdges H' := by
  let H' := diffGraph G sub hsub hsym
  let parent := (dfsExec H').parent
  let post := dfsPost H'
  let inp := (sub, parent, post)
  have hpostLen : post.length = n := (dfsExec_spec H').2.2.2.1
  have hparTarget : ∀ v : Fin n,
      decide (Odd ((diffRow (G.row v) (sub v)).filter fun u ↦ decide (u ≠ v)).length) =
        decide (Odd (H'.degree v)) := by
    intro v
    have h1 := parity_nonloop_count v (diffRow (G.row v) (sub v))
    have hdeg : H'.degree v = (diffRow (G.row v) (sub v)).length +
        (diffRow (G.row v) (sub v)).count v := by
      rw [H'.degree_eq, H'.mult_eq, diffGraph_row]
    rw [hdeg]
    have hiff : Odd ((diffRow (G.row v) (sub v)).filter fun u ↦ decide (u ≠ v)).length ↔
        Odd ((diffRow (G.row v) (sub v)).length + (diffRow (G.row v) (sub v)).count v) := by
      rw [Nat.odd_iff, Nat.odd_iff]; omega
    exact decide_eq_decide.mpr hiff
  -- Induction on `k ≤ n` for Phase 0
  have hphase0 : ∀ k : ℕ, k ≤ n →
      let Tk := ∑ v : Fin n, if v.val < k then (G.row v).length + 2 else 0
      let parK : Fin n → Bool := fun v ↦ if v.val < k then decide (Odd (H'.degree v)) else false
      let sK : ReadOnlyParityState n :=
        { sub := sub, parent := parent, remPost := post, par := parK, acc := [],
          phase := 0, curV := k, subStage := 0, rowLen := 0, rawIdx := 0, subPos := 0 }
      (readOnlyParityMachine n).run G Tk ((readOnlyParityMachine n).init inp) = (sK, []) ∧
      ∀ t ≤ Tk,
        (readOnlyParityMachine n).wordSize
          ((readOnlyParityMachine n).run G t ((readOnlyParityMachine n).init inp)).1 ≤
        B_sub + 6 * n + 8 := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨?_, fun t ht ↦ ?_⟩
      · simp [readOnlyParityMachine, StepMachine.run_zero, inp]
      · have ht0 : t = 0 := by
          have h0 : (∑ v : Fin n, if v.val < 0 then (G.row v).length + 2 else 0) = 0 := by simp
          omega
        subst ht0
        change (encodeReadOnlyParityState ((readOnlyParityMachine n).init inp)).length ≤
          B_sub + 6 * n + 8
        dsimp only [readOnlyParityMachine]
        rw [length_encodeReadOnlyParityState]
        simp only [inp, hpostLen, List.length_nil]
        omega
    | succ k ih =>
      intro hk
      have hkn : k < n := Nat.lt_of_succ_le hk
      let v : Fin n := ⟨k, hkn⟩
      obtain ⟨hrunK, hspK⟩ := ih (Nat.le_of_lt hkn)
      let Tk := ∑ w : Fin n, if w.val < k then (G.row w).length + 2 else 0
      let parK : Fin n → Bool := fun w ↦ if w.val < k then decide (Odd (H'.degree w)) else false
      let sK : ReadOnlyParityState n :=
        { sub := sub, parent := parent, remPost := post, par := parK, acc := [],
          phase := 0, curV := k, subStage := 0, rowLen := 0, rawIdx := 0, subPos := 0 }
      -- Sub-stage 0: 1 step reads `|G.row v|`
      let s1 : ReadOnlyParityState n := { sK with rowLen := (G.row v).length, subStage := 1 }
      have hst0 : (readOnlyParityMachine n).run G 1 sK = (s1, []) := by
        have hnotK : (readOnlyParityMachine n).isHalted sK = false := by
          simp [readOnlyParityMachine, sK]
        rw [StepMachine.run_succ_of_not_halted _ _ _ hnotK]
        have htr : (readOnlyParityMachine n).transition sK
            (G.answer ((readOnlyParityMachine n).query sK)) = (s1, none) := by
          simp [readOnlyParityMachine, sK, s1, hkn, v]
        rw [htr]; rfl
      -- Sub-stage 1: `(G.row v).length + 1` steps scan `G.row v`
      obtain ⟨hst1, hsp1⟩ :=
        parity_scan_row G sub parent post v (G.row v).length 0 0 parK (by omega)
      let parK1 : Fin n → Bool :=
        fun w ↦ if w.val < k + 1 then decide (Odd (H'.degree w)) else false
      have hparUpd : Function.update parK v
          (xor (parK v) (decide (Odd ((diffRow (G.row v) (sub v)).filter
            fun u ↦ decide (u ≠ v)).length))) = parK1 := by
        funext w
        by_cases hwv : w = v
        · subst hwv
          rw [Function.update_self, hparTarget v]
          simp [parK, parK1, v]
        · rw [Function.update_of_ne hwv]
          have hne : w.val ≠ k := fun h ↦ hwv (Fin.ext h)
          simp only [parK, parK1]
          by_cases hlt : w.val < k
          · rw [ite_eq_left hlt, ite_eq_left (Nat.lt_succ_of_lt hlt)]
          · rw [ite_eq_right hlt, ite_eq_right (by omega)]
      let sK1 : ReadOnlyParityState n :=
        { sub := sub, parent := parent, remPost := post, par := parK1, acc := [],
          phase := 0, curV := k + 1, subStage := 0, rowLen := 0, rawIdx := 0, subPos := 0 }
      have hst1' : (readOnlyParityMachine n).run G ((G.row v).length + 1) s1 = (sK1, []) := by
        rw [List.drop_zero, List.drop_zero, hparUpd] at hst1
        exact hst1
      let Tk1 := ∑ w : Fin n, if w.val < k + 1 then (G.row w).length + 2 else 0
      have hTk1 : Tk1 = Tk + 1 + ((G.row v).length + 1) := by
        have hpt : ∀ w : Fin n,
            (if w.val < k + 1 then (G.row w).length + 2 else 0) =
              (if w.val < k then (G.row w).length + 2 else 0) +
              (if w = v then (G.row v).length + 2 else 0) := by
          intro w
          by_cases hwv : w = v
          · subst hwv; simp [v]
          · have hne : w.val ≠ k := fun h ↦ hwv (Fin.ext h)
            rw [ite_eq_right hwv, add_zero]
            by_cases hlt : w.val < k
            · rw [ite_eq_left (Nat.lt_succ_of_lt hlt), ite_eq_left hlt]
            · rw [ite_eq_right (by omega), ite_eq_right hlt]
        have hdiff : Tk1 = Tk + ((G.row v).length + 2) := by
          simp only [Tk1, Tk]
          rw [Finset.sum_congr rfl fun w _ ↦ hpt w, Finset.sum_add_distrib]
          simp
        omega
      have hrunK1 : (readOnlyParityMachine n).run G (Tk + 1)
          ((readOnlyParityMachine n).init inp) = (s1, []) := by
        rw [StepMachine.run_add, hrunK]
        dsimp only
        rw [hst0]
        rfl
      refine ⟨?_, fun t ht ↦ ?_⟩
      · change (readOnlyParityMachine n).run G Tk1 ((readOnlyParityMachine n).init inp) = (sK1, [])
        rw [hTk1, StepMachine.run_add, hrunK1]
        dsimp only
        rw [hst1']
        rfl
      · by_cases h1 : t ≤ Tk
        · exact hspK t h1
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show Tk + 1 ≤ t by omega)
          rw [StepMachine.run_add, hrunK1]
          dsimp only
          obtain ⟨hs1, hp1, ha1⟩ := hsp1 d (by omega)
          change (encodeReadOnlyParityState ((readOnlyParityMachine n).run G d s1).1).length ≤
            B_sub + 6 * n + 8
          rw [length_encodeReadOnlyParityState ((readOnlyParityMachine n).run G d s1).1]
          dsimp only [s1, sK] at hs1 hp1 ha1 ⊢
          rw [hs1, hp1, ha1, hpostLen, List.length_nil]
          omega
  -- Transition from Phase 0 (`curV = n`) to Phase 1 (1 step), then `n` steps of Phase 1
  obtain ⟨hrunN, hspN⟩ := hphase0 n (le_refl n)
  let Tn := ∑ w : Fin n, if w.val < n then (G.row w).length + 2 else 0
  let parN : Fin n → Bool := fun w ↦ decide (Odd (H'.degree w))
  have hparN_eq : (fun w : Fin n ↦ if w.val < n then decide (Odd (H'.degree w)) else false) =
      parN := funext fun w ↦ by simp [parN, w.isLt]
  let sN : ReadOnlyParityState n :=
    { sub := sub, parent := parent, remPost := post, par := parN, acc := [],
      phase := 0, curV := n, subStage := 0, rowLen := 0, rawIdx := 0, subPos := 0 }
  have hrunN' : (readOnlyParityMachine n).run G Tn ((readOnlyParityMachine n).init inp) =
      (sN, []) := by
    dsimp only [Tn]
    simpa [sN, hparN_eq] using hrunN
  let sP1 : ReadOnlyParityState n := { sN with phase := 1 }
  have hswitch : (readOnlyParityMachine n).run G 1 sN = (sP1, []) := by
    have hnot : (readOnlyParityMachine n).isHalted sN = false := by
      simp [readOnlyParityMachine, sN]
    rw [StepMachine.run_succ_of_not_halted _ _ _ hnot]
    have htr : (readOnlyParityMachine n).transition sN
        (G.answer ((readOnlyParityMachine n).query sN)) = (sP1, none) := by
      simp [readOnlyParityMachine, sN, sP1]
    rw [htr]; rfl
  have hrunN1 : (readOnlyParityMachine n).run G (Tn + 1)
      ((readOnlyParityMachine n).init inp) = (sP1, []) := by
    rw [StepMachine.run_add, hrunN']
    dsimp only
    rw [hswitch]
    rfl
  obtain ⟨sf, hrunP1, hhaltP1, haccP1, hspP1⟩ := parity_phase1_run G sub parent post parN []
  have hrunTotal : (readOnlyParityMachine n).run G (Tn + 1 + post.length)
      ((readOnlyParityMachine n).init inp) = (sf, []) := by
    rw [StepMachine.run_add, hrunN1]
    dsimp only
    rw [hrunP1]
    rfl
  have hspaceTotal : ∀ t ≤ Tn + 1 + post.length,
      (readOnlyParityMachine n).wordSize
        ((readOnlyParityMachine n).run G t ((readOnlyParityMachine n).init inp)).1 ≤
      B_sub + 6 * n + 8 := by
    intro t ht
    by_cases h1 : t ≤ Tn
    · exact hspN t h1
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show Tn + 1 ≤ t by omega)
      rw [StepMachine.run_add, hrunN1]
      dsimp only
      obtain ⟨hs1, hlen1⟩ := hspP1 d (by omega)
      change (encodeReadOnlyParityState ((readOnlyParityMachine n).run G d sP1).1).length ≤
        B_sub + 6 * n + 8
      rw [length_encodeReadOnlyParityState ((readOnlyParityMachine n).run G d sP1).1]
      dsimp only [sP1, sN] at hs1 hlen1 ⊢
      rw [hs1]
      simp only [List.length_nil, add_zero, hpostLen] at hlen1
      omega
  have hTle : Tn + 1 + post.length ≤ 3 * n + 2 * G.numEdges + 1 := by
    have hTnEq : Tn = (∑ w : Fin n, (G.row w).length) + 2 * n := by
      have hcond : ∀ w : Fin n,
          (if w.val < n then (G.row w).length + 2 else 0) = (G.row w).length + 2 :=
        fun w ↦ ite_eq_left w.isLt
      simp only [Tn, hcond, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
      omega
    have hrow := G.sum_length_row_le_two_mul_numEdges
    omega
  refine ⟨sf,
    (StepMachine.ExecutesWithin.mk hrunTotal hhaltP1 hspaceTotal).mono hTle (le_refl _), ?_⟩
  change sf.acc = forestLemmaEdges H'
  rw [haccP1, forestLemmaEdges_eq]

/-- Combined read-only Word-RAM Forest Lemma machine (`main.tex` Section 2, Lemma) operating on
`G - H` for any reordered subsequence `sub` of `G` (and on `G` itself when `sub := fun _ ↦ []`).
-/
@[expose]
def forestLemmaMachine (n : ℕ) :
    StepMachine n (Fin n → List (Fin n)) (List (Fin n × Fin n)) :=
  (readOnlyDfsMachine n).comp (readOnlyParityMachine n)

/-- **Algorithmic Forest Lemma on `G - H` (`main.tex` Section 2, Lemma)**: runs in
`≤ 7 * n + 4 * G.numEdges + 2` steps and `≤ B_sub + 9 * n + 5` words of working memory,
computing `F := forestLemmaEdges (diffGraph G sub hsub hsym)` with `IsForestEdges F`,
`F ⊆ G - H`, and `(G - H) - F` even. -/
theorem forestLemmaMachine_executesWithin {n : ℕ} (G : AdjArrayGraph n)
    (sub : Fin n → List (Fin n)) (B_sub : ℕ)
    (hsub : ∀ v : Fin n, (sub v).Sublist (G.row v))
    (hsym : ∀ u v : Fin n, (sub u).count v = (sub v).count u)
    (hB : ∑ v : Fin n, (sub v).length ≤ B_sub) :
    let H' := diffGraph G sub hsub hsym
    ∃ sf : (forestLemmaMachine n).State,
      (forestLemmaMachine n).ExecutesWithin G sub
        (7 * n + 4 * G.numEdges + 2) (B_sub + 9 * n + 9) sf [] ∧
      (forestLemmaMachine n).result sf = forestLemmaEdges H' ∧
      IsForestEdges ((forestLemmaMachine n).result sf) ∧
      (∀ u v : Fin n, edgeCount ((forestLemmaMachine n).result sf) u v ≤ H'.mult u v) ∧
      (∀ v : Fin n,
        Even (H'.degree v - edgeListDegree ((forestLemmaMachine n).result sf) v)) := by
  let H' := diffGraph G sub hsub hsym
  obtain ⟨sf₁, hexec₁, hres₁⟩ := readOnlyDfsMachine_executesWithin G sub B_sub hsub hsym hB
  obtain ⟨sf₂, hexec₂, hres₂⟩ := readOnlyParityMachine_executesWithin G sub B_sub hsub hsym hB
  have hcomp := hexec₁.comp (hres₁.symm ▸ hexec₂)
  have hTle : (4 * n + 2 * G.numEdges) + 1 + (3 * n + 2 * G.numEdges + 1) ≤
      7 * n + 4 * G.numEdges + 2 := by omega
  have hWle : max (B_sub + 9 * n + 4) (B_sub + 6 * n + 8) + 1 ≤ B_sub + 9 * n + 9 := by omega
  have hspec := forestLemmaEdges_spec H'
  refine ⟨.inr sf₂, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [forestLemmaMachine]
    simpa only [List.append_nil] using hcomp.mono hTle hWle
  · change (readOnlyParityMachine n).result sf₂ = forestLemmaEdges H'
    exact hres₂
  · change IsForestEdges ((readOnlyParityMachine n).result sf₂)
    rw [hres₂]; exact hspec.1
  · change ∀ u v : Fin n, edgeCount ((readOnlyParityMachine n).result sf₂) u v ≤ H'.mult u v
    rw [hres₂]; exact hspec.2.1
  · change ∀ v : Fin n,
      Even (H'.degree v - edgeListDegree ((readOnlyParityMachine n).result sf₂) v)
    rw [hres₂]; exact hspec.2.2

/-- **Standalone Algorithmic Forest Lemma (`main.tex` Section 2, Lemma)**: given any read-only
multigraph `G : AdjArrayGraph n` with `n` vertices and `m = G.numEdges` edges,
`forestLemmaMachine n` (started on `sub := fun _ ↦ []`) finds a forest `F ⊆ G` in
`≤ 7 * n + 4 * m + 2` steps and `≤ 9 * n + 9` words of working memory such that `G - F` is even
and `(edgesToAdjArray F).toGraph.IsForest`. -/
theorem forest_lemma_machine {n : ℕ} (G : AdjArrayGraph n) :
    ∃ sf : (forestLemmaMachine n).State,
      (forestLemmaMachine n).ExecutesWithin G (fun _ ↦ [])
        (7 * n + 4 * G.numEdges + 2) (9 * n + 9) sf [] ∧
      let F := (forestLemmaMachine n).result sf
      IsForestEdges F ∧
      (edgesToAdjArray F).toGraph.IsForest ∧
      (∀ u v : Fin n, edgeCount F u v ≤ G.mult u v) ∧
      (∀ v : Fin n, Even (G.degree v - edgeListDegree F v)) := by
  have hsub : ∀ v : Fin n, ([] : List (Fin n)).Sublist (G.row v) := fun _ ↦ List.nil_sublist _
  have hsym : ∀ u v : Fin n, ([] : List (Fin n)).count v = ([] : List (Fin n)).count u :=
    fun _ _ ↦ rfl
  have hB : ∑ v : Fin n, ([] : List (Fin n)).length ≤ 0 := by simp
  obtain ⟨sf, hexec, _, hF, hle, heven⟩ :=
    forestLemmaMachine_executesWithin G (fun _ ↦ []) 0 hsub hsym hB
  have hH' : diffGraph G (fun _ ↦ []) hsub hsym = G := diffGraph_nil G hsub hsym
  refine ⟨sf, by simpa using hexec, hF, hF.toGraph_isForest, ?_, ?_⟩
  · intro u v; have h := hle u v; rwa [hH'] at h
  · intro v; have h := heven v; rwa [hH'] at h

end ReadOnlyParity

end Papers.arxiv_2608_19081
