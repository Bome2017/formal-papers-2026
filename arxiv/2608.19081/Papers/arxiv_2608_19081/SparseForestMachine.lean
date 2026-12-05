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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# In-Memory Sparse Forest Lemma Machine

This module implements `sparseForestMachine n`, a pure in-memory Word-RAM `StepMachine`
(`query := .none`) executing the Forest Lemma (`main.tex` Section 2, Lemma) on an explicit sparse
edge list of size `≤ B_E` in `≤ 3 * B_E + 4 * n + 2` steps and `≤ 4 * B_E + 9 * n + 7` words,
used during the batched Main Phase (`main.tex` Section 3.3).
-/

public section

open Set
open scoped Graph Sym2 BigOperators

namespace Papers.arxiv_2608_19081

/-! ### 4. In-Memory Sparse Forest Lemma Machine (`sparseForestMachine`) -/

section SparseForestMachine

/-- Working-memory state of `sparseForestMachine n`, executing the Forest Lemma on an explicit
in-memory sparse edge list (`query := .none`, zero read-only queries to `G`). -/
structure SparseForestState (n : ℕ) where
  /-- Phase `0` = build adjacency lists & parities from `remBuild`, `1` = iterative DFS,
  `2` = postorder parity pass. -/
  phase : ℕ
  /-- Remaining input edges to insert into `adj` and `par` during Phase 0. -/
  remBuild : List (Fin n × Fin n)
  /-- Explicit sparse adjacency lists built in Phase 0. -/
  adj : Fin n → List (Fin n)
  /-- Vertex degree parities computed in Phase 0 and updated in Phase 2. -/
  par : Fin n → Bool
  /-- Iterative DFS state for Phase 1. -/
  dfs : DfsData n
  /-- Remaining postorder vertices for Phase 2. -/
  remPost : List (Fin n)
  /-- Selected forest edges accumulated in Phase 2. -/
  acc : List (Fin n × Fin n)

/-- Prefix-free word encoding of `SparseForestState n`. -/
def encodeSparseForestState {n : ℕ} (s : SparseForestState n) : List ℕ :=
  s.phase ::
    (encodeList (encodeEdgeList s.remBuild) ++
     encodeFinList s.adj ++
     encodeFinFun (fun v ↦ encodeBool (s.par v)) ++
     encodeDfsData s.dfs ++
     encodeList (s.remPost.map Fin.val) ++
     encodeList (encodeEdgeList s.acc))

/-- `encodeSparseForestState` is injective. -/
theorem encodeSparseForestState_injective {n : ℕ} :
    Function.Injective (@encodeSparseForestState n) := by
  intro s₁ s₂ h
  simp only [encodeSparseForestState, List.cons.injEq, List.append_assoc] at h
  obtain ⟨hph, hrest⟩ := h
  obtain ⟨hremEnc, hrest⟩ := encodeList_append_inj hrest
  obtain ⟨hadj, hrest⟩ := encodeFinList_append_inj hrest
  obtain ⟨hparF, hrest⟩ := encodeFinFun_append_inj hrest
  obtain ⟨hdfs, hrest⟩ := encodeDfsData_append_inj hrest
  obtain ⟨hpostMap, hrest⟩ := encodeList_append_inj hrest
  have haccEnc : encodeEdgeList s₁.acc = encodeEdgeList s₂.acc := by
    have h' : encodeList (encodeEdgeList s₁.acc) ++ [] =
        encodeList (encodeEdgeList s₂.acc) ++ [] := by simpa using hrest
    exact (encodeList_append_inj h').1
  have hrem : s₁.remBuild = s₂.remBuild := encodeEdgeList_injective hremEnc
  have hpar : s₁.par = s₂.par := funext fun v ↦ encodeBool_injective (congrFun hparF v)
  have hpost : s₁.remPost = s₂.remPost := List.map_injective_iff.mpr Fin.val_injective hpostMap
  have hacc : s₁.acc = s₂.acc := encodeEdgeList_injective haccEnc
  cases s₁; cases s₂
  simp only at hph hrem hadj hpar hdfs hpost hacc
  subst hph; subst hrem; subst hadj; subst hpar; subst hdfs; subst hpost; subst hacc
  rfl

/-- Exact word length of `encodeSparseForestState s`. -/
theorem length_encodeSparseForestState {n : ℕ} (s : SparseForestState n) :
    (encodeSparseForestState s).length =
      2 * s.remBuild.length + (∑ v : Fin n, (s.adj v).length) + 5 * n +
        s.dfs.stack.length + s.dfs.postRev.length + s.remPost.length + 2 * s.acc.length + 7 := by
  simp only [encodeSparseForestState, List.length_cons, List.length_append, length_encodeList,
    length_encodeEdgeList, length_encodeFinList, length_encodeFinFun, length_encodeDfsData,
    List.length_map]
  omega

/-- Pure in-memory `StepMachine` (`query := .none`) running the Forest Lemma on an explicit
sparse edge list `edges : List (Fin n × Fin n)` in `O(n + |edges|)` steps and `O(n + |edges|)`
words. -/
@[expose]
def sparseForestMachine (n : ℕ) :
    StepMachine n (List (Fin n × Fin n)) (List (Fin n × Fin n)) where
  State := SparseForestState n
  encode := encodeSparseForestState
  encode_injective := encodeSparseForestState_injective
  init edges :=
    { phase := 0
      remBuild := edges.reverse
      adj := fun _ ↦ []
      par := fun _ ↦ false
      dfs := DfsData.init n
      remPost := []
      acc := [] }
  isHalted s := decide (s.phase = 2) && s.remPost.isEmpty
  query _ := .none
  transition s _ :=
    if s.phase = 0 then
      match s.remBuild with
      | [] => ({ s with phase := 1 }, none)
      | (a, b) :: rest =>
        if a = b then
          ({ s with
            remBuild := rest,
            adj := Function.update s.adj a (a :: s.adj a) }, none)
        else
          let adj1 := Function.update s.adj a (b :: s.adj a)
          let adj2 := Function.update adj1 b (a :: adj1 b)
          let par1 := Function.update s.par a (!s.par a)
          let par2 := Function.update par1 b (!par1 b)
          ({ s with remBuild := rest, adj := adj2, par := par2 }, none)
    else if s.phase = 1 then
      if s.dfs.isHalted then
        ({ s with phase := 2, remPost := s.dfs.postRev.reverse }, none)
      else
        ({ s with dfs := dfsStep s.adj s.dfs }, none)
    else
      match s.remPost with
      | [] => (s, none)
      | v :: rest =>
        if s.par v then
          match s.dfs.parent v with
          | some p =>
            ({ s with
              remPost := rest,
              par := Function.update s.par p (!s.par p),
              acc := (v, p) :: s.acc }, none)
          | none => ({ s with remPost := rest }, none)
        else
          ({ s with remPost := rest }, none)
  result s := s.acc

private theorem sparseForest_phase0 {n : ℕ} (G : AdjArrayGraph n) :
    ∀ (rem built : List (Fin n × Fin n)),
      let s0 : SparseForestState n :=
        { phase := 0, remBuild := rem, adj := edgesToAdj built,
          par := fun v ↦ decide (Odd (edgeListDegree built v)),
          dfs := DfsData.init n, remPost := [], acc := [] }
      (sparseForestMachine n).run G (rem.length + 1) s0 =
        ({ s0 with
          phase := 1, remBuild := [],
          adj := edgesToAdj (rem.reverse ++ built),
          par := fun v ↦ decide (Odd (edgeListDegree (rem.reverse ++ built) v)) }, []) ∧
      ∀ t ≤ rem.length + 1,
        let st := ((sparseForestMachine n).run G t s0).1
        st.remBuild.length ≤ rem.length ∧
        (∑ v : Fin n, (st.adj v).length) ≤ 2 * (rem.length + built.length) ∧
        st.dfs = DfsData.init n ∧ st.remPost = [] ∧ st.acc = [] := by
  intro rem
  induction rem with
  | nil =>
    intro built
    let s0 : SparseForestState n :=
      { phase := 0, remBuild := [], adj := edgesToAdj built,
        par := fun v ↦ decide (Odd (edgeListDegree built v)),
        dfs := DfsData.init n, remPost := [], acc := [] }
    have hnot : (sparseForestMachine n).isHalted s0 = false := by
      simp [sparseForestMachine, s0]
    have htr : (sparseForestMachine n).transition s0
        (G.answer ((sparseForestMachine n).query s0)) = ({ s0 with phase := 1 }, none) := by
      simp [sparseForestMachine, s0]
    refine ⟨?_, fun t ht ↦ ?_⟩
    · change (sparseForestMachine n).run G 1 s0 = _
      rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, htr]; rfl
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
      · simp only [List.length_nil, zero_add]
        exact ⟨le_refl 0, sum_length_edgesToAdj_le built, rfl, rfl, rfl⟩
      · rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, htr]
        simp only [List.length_nil, zero_add]
        exact ⟨le_refl 0, sum_length_edgesToAdj_le built, rfl, rfl, rfl⟩
  | cons e rest ih =>
    intro built
    rcases e with ⟨a, b⟩
    let s0 : SparseForestState n :=
      { phase := 0, remBuild := (a, b) :: rest, adj := edgesToAdj built,
        par := fun v ↦ decide (Odd (edgeListDegree built v)),
        dfs := DfsData.init n, remPost := [], acc := [] }
    have hnot : (sparseForestMachine n).isHalted s0 = false := by
      simp [sparseForestMachine, s0]
    have hadjStep : (if a = b then
        Function.update (edgesToAdj built) a (a :: edgesToAdj built a)
      else
        Function.update (Function.update (edgesToAdj built) a (b :: edgesToAdj built a)) b
          (a :: (Function.update (edgesToAdj built) a (b :: edgesToAdj built a)) b)) =
        edgesToAdj ((a, b) :: built) := by
      funext v
      by_cases hab : a = b
      · subst hab
        rw [ite_eq_left rfl]
        by_cases hva : v = a
        · subst hva; simp [Function.update_self, edgesToAdj_cons]
        · rw [Function.update_of_ne hva]; simp [edgesToAdj_cons, Ne.symm hva]
      · rw [ite_eq_right hab]
        by_cases hvb : v = b
        · subst hvb
          rw [Function.update_self, Function.update_of_ne (Ne.symm hab)]
          simp [edgesToAdj_cons, hab]
        · rw [Function.update_of_ne hvb]
          by_cases hva : v = a
          · subst hva; rw [Function.update_self]; simp [edgesToAdj_cons]
          · rw [Function.update_of_ne hva]; simp [edgesToAdj_cons, Ne.symm hva, Ne.symm hvb]
    have hparStep : (if a = b then fun v ↦ decide (Odd (edgeListDegree built v))
      else
        let p1 := Function.update (fun v ↦ decide (Odd (edgeListDegree built v))) a
          (!decide (Odd (edgeListDegree built a)))
        Function.update p1 b (!p1 b)) =
        fun v ↦ decide (Odd (edgeListDegree ((a, b) :: built) v)) := by
      funext v
      rw [edgeListDegree_cons]
      by_cases hab : a = b
      · subst hab
        rw [ite_eq_left rfl]
        have hiff : Odd (edgeListDegree built v) ↔
            Odd (edgeListDegree built v + (if a = v then 1 else 0) + (if a = v then 1 else 0)) := by
          rw [Nat.odd_iff, Nat.odd_iff]; split_ifs <;> omega
        exact decide_eq_decide.mpr hiff
      · rw [ite_eq_right hab]
        by_cases hvb : v = b
        · subst hvb
          rw [Function.update_self, Function.update_of_ne (Ne.symm hab), ite_eq_right hab,
            ite_eq_left rfl, add_zero]
          cases hm : decide (Odd (edgeListDegree built v)) with
          | true =>
            have ho := decide_eq_true_eq.mp hm
            have hno : ¬ Odd (edgeListDegree built v + 1) := by rw [Nat.odd_iff] at ho ⊢; omega
            simp [hno]
          | false =>
            have hno := decide_eq_false_iff_not.mp hm
            have ho : Odd (edgeListDegree built v + 1) := by rw [Nat.odd_iff] at hno ⊢; omega
            simp [ho]
        · rw [Function.update_of_ne hvb, ite_eq_right (Ne.symm hvb), add_zero]
          by_cases hva : v = a
          · subst hva
            rw [Function.update_self, ite_eq_left rfl]
            cases hm : decide (Odd (edgeListDegree built v)) with
            | true =>
              have ho := decide_eq_true_eq.mp hm
              have hno : ¬ Odd (edgeListDegree built v + 1) := by rw [Nat.odd_iff] at ho ⊢; omega
              simp [hno]
            | false =>
              have hno := decide_eq_false_iff_not.mp hm
              have ho : Odd (edgeListDegree built v + 1) := by rw [Nat.odd_iff] at hno ⊢; omega
              simp [ho]
          · rw [Function.update_of_ne hva, ite_eq_right (Ne.symm hva), add_zero]
    let s1 : SparseForestState n :=
      { phase := 0, remBuild := rest, adj := edgesToAdj ((a, b) :: built),
        par := fun v ↦ decide (Odd (edgeListDegree ((a, b) :: built) v)),
        dfs := DfsData.init n, remPost := [], acc := [] }
    have hstep : (sparseForestMachine n).transition s0
        (G.answer ((sparseForestMachine n).query s0)) = (s1, none) := by
      simp only [sparseForestMachine, s0, s1, ↓reduceIte]
      by_cases hab : a = b
      · rw [ite_eq_left hab]
        have ha' : Function.update (edgesToAdj built) a (a :: edgesToAdj built a) =
            edgesToAdj ((a, b) :: built) := by simpa [hab] using hadjStep
        have hp' : (fun v ↦ decide (Odd (edgeListDegree built v))) =
            fun v ↦ decide (Odd (edgeListDegree ((a, b) :: built) v)) := by
          simpa [hab] using hparStep
        rw [ha', hp']
      · rw [ite_eq_right hab]
        have ha' : Function.update
            (Function.update (edgesToAdj built) a (b :: edgesToAdj built a)) b
            (a :: (Function.update (edgesToAdj built) a (b :: edgesToAdj built a)) b) =
            edgesToAdj ((a, b) :: built) := by simpa [hab] using hadjStep
        have hp' : Function.update
            (Function.update (fun v ↦ decide (Odd (edgeListDegree built v))) a
              (!decide (Odd (edgeListDegree built a)))) b
            (!(Function.update (fun v ↦ decide (Odd (edgeListDegree built v))) a
              (!decide (Odd (edgeListDegree built a)))) b) =
            fun v ↦ decide (Odd (edgeListDegree ((a, b) :: built) v)) := by
          simpa [hab] using hparStep
        rw [ha', hp']
    obtain ⟨hrun1, hsp1⟩ := ih ((a, b) :: built)
    have hrevEq : ((a, b) :: rest).reverse ++ built = rest.reverse ++ ((a, b) :: built) := by
      simp
    refine ⟨?_, fun t ht ↦ ?_⟩
    · rw [show ((a, b) :: rest).length + 1 = (rest.length + 1) + 1 from rfl,
        StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
      dsimp only
      rw [hrun1, hrevEq]
    · cases t with
      | zero =>
        simp only [List.length_cons]
        exact ⟨le_refl _, le_trans (sum_length_edgesToAdj_le built) (by omega), rfl, rfl, rfl⟩
      | succ t' =>
        rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
        dsimp only
        obtain ⟨h1, h2, h3, h4, h5⟩ := hsp1 t' (by simp only [List.length_cons] at ht; omega)
        dsimp only [s1] at h1 h2 h3 h4 h5 ⊢
        simp only [List.length_cons] at h2 ⊢
        exact ⟨by omega, by omega, h3, h4, h5⟩

/-- **In-Memory Sparse Forest Lemma Machine Execution Theorem**: for any explicit edge list
`edges : List (Fin n × Fin n)` of length `≤ B_E`, `sparseForestMachine n` halts in at most
`3 * B_E + 4 * n + 2` steps using at most `4 * B_E + 9 * n + 7` words of working memory (with
zero queries to `G` and empty output stream), returning `forestLemmaEdges (edgesToAdjArray edges)`.
-/
theorem sparseForestMachine_executesWithin {n : ℕ} (G : AdjArrayGraph n)
    (edges : List (Fin n × Fin n)) (B_E : ℕ) (hB : edges.length ≤ B_E) :
    let H := edgesToAdjArray edges
    ∃ sf : SparseForestState n,
      (sparseForestMachine n).ExecutesWithin G edges
        (3 * B_E + 4 * n + 2) (4 * B_E + 9 * n + 7) sf [] ∧
      (sparseForestMachine n).result sf = forestLemmaEdges H ∧
      IsForestEdges ((sparseForestMachine n).result sf) ∧
      (∀ u v : Fin n, edgeCount ((sparseForestMachine n).result sf) u v ≤ edgeCount edges u v) ∧
      (∀ v : Fin n,
        Even (edgeListDegree edges v - edgeListDegree ((sparseForestMachine n).result sf) v)) := by
  let H := edgesToAdjArray edges
  -- Phase 0: `edges.length + 1` steps build `adj := edgesToAdj edges` and `par`
  obtain ⟨hrun0, hsp0⟩ := sparseForest_phase0 G edges.reverse []
  have hrevNil : edges.reverse.reverse ++ [] = edges := by simp
  have hinitEq : (sparseForestMachine n).init edges =
      { phase := 0, remBuild := edges.reverse, adj := edgesToAdj [],
        par := fun v ↦ decide (Odd (edgeListDegree ([] : List (Fin n × Fin n)) v)),
        dfs := DfsData.init n, remPost := [], acc := [] } := by
    simp only [sparseForestMachine]
    congr 1
    · funext v; exact (edgesToAdj_nil v).symm
    · funext v; simp [edgeListDegree_nil]
  let parH : Fin n → Bool := fun v ↦ decide (Odd (H.degree v))
  have hparH : (fun v ↦ decide (Odd (edgeListDegree edges v))) = parH := by
    funext v
    dsimp only [parH, H]
    rw [edgesToAdjArray_degree]
  have hHrow : H.row = edgesToAdj edges := funext fun v ↦ edgesToAdjArray_row edges v
  let s1 : SparseForestState n :=
    { phase := 1, remBuild := [], adj := H.row, par := parH,
      dfs := DfsData.init n, remPost := [], acc := [] }
  have hrun0' : (sparseForestMachine n).run G (edges.length + 1)
      ((sparseForestMachine n).init edges) = (s1, []) := by
    rw [hinitEq]
    rw [List.length_reverse, hrevNil, hparH, ← hHrow] at hrun0
    exact hrun0
  -- Phase 1: run `dfsStep H.row` for `M1 := 3 * n + ∑ v, (H.row v).length` steps + 1 switch step
  let M1 := 3 * n + ∑ v : Fin n, (H.row v).length
  have hphase1 : ∀ (k : ℕ) (d : DfsData n),
      DfsInv H.row d →
      (∀ t < k, (dfsIter H.row t d).isHalted = false) →
      let st0 : SparseForestState n :=
        { phase := 1, remBuild := [], adj := H.row, par := parH,
          dfs := d, remPost := [], acc := [] }
      (sparseForestMachine n).run G k st0 =
        ({ st0 with dfs := dfsIter H.row k d }, []) ∧
      ∀ t ≤ k,
        ((sparseForestMachine n).run G t st0).1 = { st0 with dfs := dfsIter H.row t d } := by
    intro k
    induction k with
    | zero =>
      intro d _ _
      refine ⟨by rw [dfsIter_zero]; rfl, fun t ht ↦ ?_⟩
      rw [Nat.eq_zero_of_le_zero ht, dfsIter_zero]; rfl
    | succ k ih =>
      intro d hd hnotAll
      have hnot0 : d.isHalted = false := by
        have h0 := hnotAll 0 (Nat.zero_lt_succ k)
        rwa [dfsIter_zero] at h0
      let st0 : SparseForestState n :=
        { phase := 1, remBuild := [], adj := H.row, par := parH,
          dfs := d, remPost := [], acc := [] }
      have hnotS : (sparseForestMachine n).isHalted st0 = false := by
        simp [sparseForestMachine, st0]
      have hstep : (sparseForestMachine n).transition st0
          (G.answer ((sparseForestMachine n).query st0)) =
          ({ st0 with dfs := dfsStep H.row d }, none) := by
        simp [sparseForestMachine, st0, hnot0]
      have hnot' : ∀ t < k, (dfsIter H.row t (dfsStep H.row d)).isHalted = false := by
        intro t ht
        have h := hnotAll (t + 1) (Nat.succ_lt_succ ht)
        rwa [dfsIter_succ, ite_eq_right (by rw [hnot0]; simp)] at h
      obtain ⟨hrun', htr'⟩ := ih (dfsStep H.row d) (dfsInv_step H.mem_row_symm hd) hnot'
      refine ⟨?_, fun t ht ↦ ?_⟩
      · rw [StepMachine.run_succ_of_not_halted _ _ _ hnotS, hstep]
        dsimp only
        rw [hrun', dfsIter_succ, ite_eq_right (by rw [hnot0]; simp)]
      · cases t with
        | zero => rw [dfsIter_zero]; rfl
        | succ t' =>
          rw [StepMachine.run_succ_of_not_halted _ _ _ hnotS, hstep]
          dsimp only
          rw [htr' t' (Nat.le_of_succ_le_succ ht), dfsIter_succ,
            ite_eq_right (by rw [hnot0]; simp)]
  -- Find first halting time `t1 ≤ M1` of `dfsIter H.row`
  have hM1halt : (dfsIter H.row M1 (DfsData.init n)).isHalted = true :=
    dfsIter_halts H.row M1 (DfsData.init n) (by rw [dfsMeasure_init])
  classical
  let P1 : ℕ → Prop := fun k ↦ (dfsIter H.row k (DfsData.init n)).isHalted = true
  have hex1 : ∃ k, P1 k := ⟨M1, hM1halt⟩
  let t1 := Nat.find hex1
  have ht1Le : t1 ≤ M1 := Nat.find_min' hex1 hM1halt
  have ht1Halt : (dfsIter H.row t1 (DfsData.init n)).isHalted = true := Nat.find_spec hex1
  have ht1Min : ∀ t < t1, (dfsIter H.row t (DfsData.init n)).isHalted = false :=
    fun t ht ↦ Bool.eq_false_iff.mpr (Nat.find_min hex1 ht)
  obtain ⟨hrun1, htr1⟩ := hphase1 t1 (DfsData.init n) (dfsInv_init H.row) ht1Min
  have hdfsEq : dfsIter H.row t1 (DfsData.init n) = dfsExec H :=
    dfsIter_eq_dfsExec_of_halted H t1 ht1Halt
  let s1Done : SparseForestState n := { s1 with dfs := dfsExec H }
  have hrun1' : (sparseForestMachine n).run G t1 s1 = (s1Done, []) := by
    rw [hdfsEq] at hrun1
    exact hrun1
  let s2 : SparseForestState n := { s1Done with phase := 2, remPost := dfsPost H }
  have hswitch : (sparseForestMachine n).run G 1 s1Done = (s2, []) := by
    have hnot : (sparseForestMachine n).isHalted s1Done = false := by
      simp [sparseForestMachine, s1Done, s1]
    rw [StepMachine.run_succ_of_not_halted _ _ _ hnot]
    have htr : (sparseForestMachine n).transition s1Done
        (G.answer ((sparseForestMachine n).query s1Done)) = (s2, none) := by
      simp [sparseForestMachine, s1Done, s1, s2, dfsPost_eq, hdfsEq ▸ ht1Halt]
    rw [htr]; rfl
  -- Phase 2: `n` steps run `parityPassAux`
  have hphase2 : ∀ (rem : List (Fin n)) (par : Fin n → Bool) (acc : List (Fin n × Fin n)),
      let st0 : SparseForestState n :=
        { phase := 2, remBuild := [], adj := H.row, par := par,
          dfs := dfsExec H, remPost := rem, acc := acc }
      ∃ sf : SparseForestState n,
        (sparseForestMachine n).run G rem.length st0 = (sf, []) ∧
        (sparseForestMachine n).isHalted sf = true ∧
        sf.acc = parityPassAux (dfsExec H).parent rem par acc ∧
        ∀ t ≤ rem.length,
          let st := ((sparseForestMachine n).run G t st0).1
          st.remBuild = [] ∧ st.adj = H.row ∧ st.dfs = dfsExec H ∧
          st.remPost.length + st.acc.length ≤ rem.length + acc.length := by
    intro rem
    induction rem with
    | nil =>
      intro par acc
      let st0 : SparseForestState n :=
        { phase := 2, remBuild := [], adj := H.row, par := par,
          dfs := dfsExec H, remPost := [], acc := acc }
      refine ⟨st0, rfl, by simp [sparseForestMachine, st0], (parityPassAux_nil _ _ _).symm,
        fun t ht ↦ ?_⟩
      rw [Nat.eq_zero_of_le_zero ht]
      exact ⟨rfl, rfl, rfl, le_refl _⟩
    | cons v rest ih =>
      intro par acc
      let st0 : SparseForestState n :=
        { phase := 2, remBuild := [], adj := H.row, par := par,
          dfs := dfsExec H, remPost := v :: rest, acc := acc }
      have hnot : (sparseForestMachine n).isHalted st0 = false := by
        simp [sparseForestMachine, st0]
      by_cases hpv : par v = true
      · cases hparV : (dfsExec H).parent v with
        | none =>
          let st1 : SparseForestState n := { st0 with remPost := rest }
          have hstep : (sparseForestMachine n).transition st0
              (G.answer ((sparseForestMachine n).query st0)) = (st1, none) := by
            simp [sparseForestMachine, st0, st1, hpv, hparV]
          obtain ⟨sf, hr, hh, ha, hs⟩ := ih par acc
          refine ⟨sf, ?_, hh, ?_, fun t ht ↦ ?_⟩
          · rw [List.length_cons, StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]; exact hr
          · rw [parityPassAux_cons, ite_eq_left hpv, hparV]; exact ha
          · cases t with
            | zero => exact ⟨rfl, rfl, rfl, le_refl _⟩
            | succ t' =>
              rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
              dsimp only
              obtain ⟨a1, a2, a3, a4⟩ := hs t' (by simp only [List.length_cons] at ht; omega)
              dsimp only [st1, st0] at a1 a2 a3 a4 ⊢
              exact ⟨a1, a2, a3, by simp only [List.length_cons]; omega⟩
        | some p =>
          let par1 := Function.update par p (!par p)
          let st1 : SparseForestState n :=
            { st0 with remPost := rest, par := par1, acc := (v, p) :: acc }
          have hstep : (sparseForestMachine n).transition st0
              (G.answer ((sparseForestMachine n).query st0)) = (st1, none) := by
            simp [sparseForestMachine, st0, st1, par1, hpv, hparV]
          obtain ⟨sf, hr, hh, ha, hs⟩ := ih par1 ((v, p) :: acc)
          refine ⟨sf, ?_, hh, ?_, fun t ht ↦ ?_⟩
          · rw [List.length_cons, StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]; exact hr
          · rw [parityPassAux_cons, ite_eq_left hpv, hparV]; exact ha
          · cases t with
            | zero => exact ⟨rfl, rfl, rfl, le_refl _⟩
            | succ t' =>
              rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
              dsimp only
              obtain ⟨a1, a2, a3, a4⟩ := hs t' (by simp only [List.length_cons] at ht; omega)
              dsimp only [st1, st0] at a1 a2 a3 a4 ⊢
              exact ⟨a1, a2, a3, by simp only [List.length_cons] at a4 ⊢; omega⟩
      · let st1 : SparseForestState n := { st0 with remPost := rest }
        have hstep : (sparseForestMachine n).transition st0
            (G.answer ((sparseForestMachine n).query st0)) = (st1, none) := by
          simp [sparseForestMachine, st0, st1, hpv]
        obtain ⟨sf, hr, hh, ha, hs⟩ := ih par acc
        refine ⟨sf, ?_, hh, ?_, fun t ht ↦ ?_⟩
        · rw [List.length_cons, StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]; exact hr
        · rw [parityPassAux_cons, ite_eq_right hpv]; exact ha
        · cases t with
          | zero => exact ⟨rfl, rfl, rfl, le_refl _⟩
          | succ t' =>
            rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
            dsimp only
            obtain ⟨a1, a2, a3, a4⟩ := hs t' (by simp only [List.length_cons] at ht; omega)
            dsimp only [st1, st0] at a1 a2 a3 a4 ⊢
            exact ⟨a1, a2, a3, by simp only [List.length_cons]; omega⟩
  obtain ⟨sf, hrun2, hhalt2, hacc2, hsp2⟩ := hphase2 (dfsPost H) parH []
  have hpostLen : (dfsPost H).length = n := (dfsExec_spec H).2.2.2.1
  have hHadjSum : ∑ v : Fin n, (H.row v).length ≤ 2 * B_E := by
    rw [hHrow]
    exact le_trans (sum_length_edgesToAdj_le edges) (by omega)
  have hrun01 : (sparseForestMachine n).run G ((edges.length + 1) + t1)
      ((sparseForestMachine n).init edges) = (s1Done, []) := by
    rw [StepMachine.run_add, hrun0']
    dsimp only
    rw [hrun1']
    rfl
  have hrun01s : (sparseForestMachine n).run G ((edges.length + 1) + t1 + 1)
      ((sparseForestMachine n).init edges) = (s2, []) := by
    rw [StepMachine.run_add, hrun01]
    dsimp only
    rw [hswitch]
    rfl
  have hrunTotal :
      (sparseForestMachine n).run G ((edges.length + 1) + t1 + 1 + (dfsPost H).length)
        ((sparseForestMachine n).init edges) = (sf, []) := by
    rw [StepMachine.run_add, hrun01s]
    dsimp only
    rw [hrun2]
    rfl
  have hspaceTotal : ∀ t ≤ (edges.length + 1) + t1 + 1 + (dfsPost H).length,
      (sparseForestMachine n).wordSize
        ((sparseForestMachine n).run G t ((sparseForestMachine n).init edges)).1 ≤
      4 * B_E + 9 * n + 7 := by
    intro t ht
    by_cases h1 : t ≤ edges.length + 1
    · rw [hinitEq]
      obtain ⟨r1, r2, r3, r4, r5⟩ := hsp0 t (by simpa [List.length_reverse] using h1)
      set st : SparseForestState n := ((sparseForestMachine n).run G t
        { phase := 0, remBuild := edges.reverse, adj := edgesToAdj [],
          par := fun v ↦ decide (Odd (edgeListDegree ([] : List (Fin n × Fin n)) v)),
          dfs := DfsData.init n, remPost := [], acc := [] }).1
      change (encodeSparseForestState st).length ≤ 4 * B_E + 9 * n + 7
      rw [length_encodeSparseForestState st, r3, r4, r5]
      simp only [DfsData.init_stack, DfsData.init_postRev, List.length_nil, List.length_reverse,
        add_zero] at r1 r2 ⊢
      omega
    · by_cases h2 : t ≤ (edges.length + 1) + t1
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show edges.length + 1 ≤ t by omega)
        rw [StepMachine.run_add, hrun0']
        dsimp only
        rw [htr1 d (by omega)]
        change (encodeSparseForestState _).length ≤ 4 * B_E + 9 * n + 7
        rw [length_encodeSparseForestState]
        have hinvD : DfsInv H.row (dfsIter H.row d (DfsData.init n)) :=
          dfsIter_inv H.mem_row_symm d _ (dfsInv_init H.row)
        have hs := list_length_le_of_nodup_fin hinvD.stack_nodup
        have hp := list_length_le_of_nodup_fin hinvD.postRev_nodup
        simp only [List.length_nil]
        omega
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le
            (show (edges.length + 1) + t1 + 1 ≤ t by omega)
        rw [StepMachine.run_add, hrun01s]
        dsimp only
        obtain ⟨a1, a2, a3, a4⟩ := hsp2 d (by omega)
        change (encodeSparseForestState ((sparseForestMachine n).run G d s2).1).length ≤
          4 * B_E + 9 * n + 7
        rw [length_encodeSparseForestState ((sparseForestMachine n).run G d s2).1]
        dsimp only [s2, s1Done, s1] at a1 a2 a3 a4 ⊢
        rw [a1, a2, a3]
        have hinvF : DfsInv H.row (dfsExec H) :=
          hdfsEq ▸ dfsIter_inv H.mem_row_symm t1 _ (dfsInv_init H.row)
        have hs := list_length_le_of_nodup_fin hinvF.stack_nodup
        have hp := list_length_le_of_nodup_fin hinvF.postRev_nodup
        simp only [List.length_nil, add_zero, hpostLen] at a4 ⊢
        omega
  have hTle : (edges.length + 1) + t1 + 1 + (dfsPost H).length ≤ 3 * B_E + 4 * n + 2 := by
    omega
  have hspec := forestLemmaEdges_spec H
  refine ⟨sf, (StepMachine.ExecutesWithin.mk hrunTotal hhalt2 hspaceTotal).mono hTle (le_refl _),
    ?_, ?_, ?_, ?_⟩
  · change sf.acc = forestLemmaEdges H
    rw [hacc2, forestLemmaEdges_eq]
  · change IsForestEdges sf.acc
    rw [hacc2, ← forestLemmaEdges_eq]; exact hspec.1
  · intro u v
    change edgeCount sf.acc u v ≤ edgeCount edges u v
    rw [hacc2, ← forestLemmaEdges_eq, ← edgesToAdjArray_mult edges u v]
    exact hspec.2.1 u v
  · intro v
    change Even (edgeListDegree edges v - edgeListDegree sf.acc v)
    rw [hacc2, ← forestLemmaEdges_eq, ← edgesToAdjArray_degree edges v]
    exact hspec.2.2 v

end SparseForestMachine

end Papers.arxiv_2608_19081
