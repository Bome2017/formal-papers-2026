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

public import Papers.arxiv_2608_19081.HierholzerProps

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Section 3.1 First-Visit Vertex Ordering and Skeleton Segmentation Machine

This module implements the `O(n)`-time, `O(n)`-space Word-RAM machine `firstVisitSplitMachine n`
(`main.tex` Section 3.1, also reused for the Section 4 open-walk extension) that scans a spanning
walk `S` from `startV` to `endV`, records vertices in order of first visit (`order` and its
inverse `rank`), and partitions `S` into `n` consecutive walk segments `W₀, ..., W_{n-1}`.
-/

public section

open Set
open scoped Graph Sym2 BigOperators

namespace Papers.arxiv_2608_19081

/-! ### 1. Section 3.1 First-Visit Vertex Ordering and Skeleton Segmentation Machine -/

section FirstVisitSplit

/-- Working-memory state of `firstVisitSplitMachine n` (`main.tex` Section 3.1): scans a spanning
walk `S` edge by edge to compute the first-visit order `order`, its inverse `rank`, and the `n`
walk segments `W₀, ..., W_{n-1}`. -/
structure FirstVisitState (n : ℕ) where
  /-- Phase `0` = scan `rem` building `order`, `rank`, `revSegs`; `1` = reverse each segment;
  `2` = halted. -/
  phase : ℕ
  /-- Remaining edges of `S` in Phase 0. -/
  rem : List (Fin n × Fin n)
  /-- Whether vertex `v` has been visited. -/
  visited : Fin n → Bool
  /-- First-visit ordering `i ↦ vᵢ`. -/
  order : Fin n → Fin n
  /-- Inverse first-visit rank `v ↦ i`. -/
  rank : Fin n → Fin n
  /-- Next rank to assign (`1 ≤ nextRank ≤ n`). -/
  nextRank : ℕ
  /-- Index of the currently active segment (`curIdx < n`). -/
  curIdx : ℕ
  /-- Reversed edges accumulated in the active segment before flushing. -/
  curRev : List (Fin n × Fin n)
  /-- Reversed segments `k ↦ revSegs k`. -/
  revSegs : Fin n → List (Fin n × Fin n)
  /-- Forward segments `k ↦ W k` built in Phase 1. -/
  segs : Fin n → List (Fin n × Fin n)
  /-- Vertex cursor `0 ≤ revV ≤ n` in Phase 1. -/
  revV : ℕ

/-- Prefix-free encoding of `Fin n → List (Fin n × Fin n)` into `2 * (∑ v, (f v).length) + n`
words. -/
def encodeFinEdgeLists {n : ℕ} (f : Fin n → List (Fin n × Fin n)) : List ℕ :=
  (List.finRange n).flatMap fun v ↦ encodeList (encodeEdgeList (f v))

private theorem length_encodeFinEdgeLists_aux {n : ℕ} (vs : List (Fin n))
    (f : Fin n → List (Fin n × Fin n)) :
    (vs.flatMap fun v ↦ encodeList (encodeEdgeList (f v))).length =
      (vs.map fun v ↦ 2 * (f v).length + 1).sum := by
  induction vs with
  | nil => rfl
  | cons v t ih =>
    simp only [List.flatMap_cons, List.length_append, length_encodeList, length_encodeEdgeList,
      List.map_cons, List.sum_cons, ih]

/-- Word length of `encodeFinEdgeLists f`. -/
theorem length_encodeFinEdgeLists {n : ℕ} (f : Fin n → List (Fin n × Fin n)) :
    (encodeFinEdgeLists f).length = 2 * (∑ v : Fin n, (f v).length) + n := by
  rw [encodeFinEdgeLists, length_encodeFinEdgeLists_aux, sum_map_finRange, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  simp

private theorem encodeFinEdgeLists_aux_inj {n : ℕ} (vs : List (Fin n))
    {f₁ f₂ : Fin n → List (Fin n × Fin n)} {r₁ r₂ : List ℕ}
    (h : (vs.flatMap fun v ↦ encodeList (encodeEdgeList (f₁ v))) ++ r₁ =
      (vs.flatMap fun v ↦ encodeList (encodeEdgeList (f₂ v))) ++ r₂) :
    (∀ v ∈ vs, f₁ v = f₂ v) ∧ r₁ = r₂ := by
  induction vs with
  | nil =>
    simp only [List.flatMap_nil, List.nil_append] at h
    exact ⟨fun _ hv ↦ (List.not_mem_nil hv).elim, h⟩
  | cons v t ih =>
    simp only [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨hh, htail⟩ := encodeList_append_inj h
    have hv : f₁ v = f₂ v := encodeEdgeList_injective hh
    obtain ⟨ht, hr⟩ := ih htail
    refine ⟨fun w hw ↦ ?_, hr⟩
    rcases List.mem_cons.mp hw with rfl | hwt
    · exact hv
    · exact ht w hwt

/-- `encodeFinEdgeLists` is prefix-free. -/
theorem encodeFinEdgeLists_append_inj {n : ℕ} {f₁ f₂ : Fin n → List (Fin n × Fin n)}
    {r₁ r₂ : List ℕ} (h : encodeFinEdgeLists f₁ ++ r₁ = encodeFinEdgeLists f₂ ++ r₂) :
    f₁ = f₂ ∧ r₁ = r₂ := by
  obtain ⟨hf, hr⟩ := encodeFinEdgeLists_aux_inj (List.finRange n) h
  exact ⟨funext fun v ↦ hf v (List.mem_finRange v), hr⟩

/-- Prefix-free injective word serialization of `FirstVisitState n`. -/
def encodeFirstVisitState {n : ℕ} (st : FirstVisitState n) : List ℕ :=
  [st.phase, st.nextRank, st.curIdx, st.revV] ++
    encodeList (encodeEdgeList st.rem) ++
    encodeFinFun (fun v ↦ encodeBool (st.visited v)) ++
    encodeFinFun (fun i ↦ (st.order i).val) ++
    encodeFinFun (fun v ↦ (st.rank v).val) ++
    encodeList (encodeEdgeList st.curRev) ++
    encodeFinEdgeLists st.revSegs ++
    encodeFinEdgeLists st.segs

/-- `encodeFirstVisitState` is injective. -/
theorem encodeFirstVisitState_injective {n : ℕ} :
    Function.Injective (@encodeFirstVisitState n) := by
  intro s₁ s₂ h
  simp only [encodeFirstVisitState, List.cons_append, List.nil_append, List.cons.injEq] at h
  obtain ⟨hp, hnr, hci, hrv, hrest⟩ := h
  cases s₁ with | mk p₁ rem₁ vis₁ ord₁ rnk₁ nr₁ ci₁ cr₁ rs₁ sg₁ rv₁ =>
  cases s₂ with | mk p₂ rem₂ vis₂ ord₂ rnk₂ nr₂ ci₂ cr₂ rs₂ sg₂ rv₂ =>
  simp only at hp hnr hci hrv hrest
  subst hp; subst hnr; subst hci; subst hrv
  simp only [List.append_assoc] at hrest
  obtain ⟨hrem, hrest⟩ := encodeList_append_inj hrest
  obtain ⟨hvis, hrest⟩ := encodeFinFun_append_inj hrest
  obtain ⟨hord, hrest⟩ := encodeFinFun_append_inj hrest
  obtain ⟨hrnk, hrest⟩ := encodeFinFun_append_inj hrest
  obtain ⟨hcr, hrest⟩ := encodeList_append_inj hrest
  obtain ⟨hrs, hrest⟩ := encodeFinEdgeLists_append_inj hrest
  have hsg : sg₁ = sg₂ := by
    have h' : encodeFinEdgeLists sg₁ ++ [] = encodeFinEdgeLists sg₂ ++ [] := by simpa using hrest
    exact (encodeFinEdgeLists_append_inj h').1
  have hvis' : vis₁ = vis₂ := funext fun v ↦ encodeBool_injective (congrFun hvis v)
  have hord' : ord₁ = ord₂ := funext fun i ↦ Fin.ext (congrFun hord i)
  have hrnk' : rnk₁ = rnk₂ := funext fun v ↦ Fin.ext (congrFun hrnk v)
  rw [encodeEdgeList_injective hrem, hvis', hord', hrnk', encodeEdgeList_injective hcr, hrs, hsg]

/-- Exact word length of `encodeFirstVisitState`. -/
theorem length_encodeFirstVisitState {n : ℕ} (st : FirstVisitState n) :
    (encodeFirstVisitState st).length =
      2 * st.rem.length + 2 * st.curRev.length +
        2 * (∑ v : Fin n, (st.revSegs v).length) +
        2 * (∑ v : Fin n, (st.segs v).length) + 5 * n + 6 := by
  simp only [encodeFirstVisitState, List.length_append, List.length_cons, List.length_nil,
    length_encodeList, length_encodeEdgeList, length_encodeFinFun, length_encodeFinEdgeLists]
  omega

/-- Output type of `firstVisitSplitMachine n`: `(order, rank, W)`. -/
abbrev SetupSplit (n : ℕ) :=
  (Fin n → Fin n) × (Fin n → Fin n) × (Fin n → List (Fin n × Fin n))

/-- Pure in-memory `StepMachine` (`query := .none`) computing the first-visit ordering `order`,
its inverse `rank`, and the `n` walk segments `W₀, ..., W_{n-1}` partitioning a spanning walk `S`
(`main.tex` Section 3.1). -/
@[expose]
def firstVisitSplitMachine (n : ℕ) :
    StepMachine n (Fin n × List (Fin n × Fin n)) (SetupSplit n) where
  State := FirstVisitState n
  encode := encodeFirstVisitState
  encode_injective := encodeFirstVisitState_injective
  init inp :=
    let s := inp.1
    let zeroFin : Fin n := ⟨0, Nat.zero_lt_of_lt s.isLt⟩
    { phase := 0
      rem := inp.2
      visited := Function.update (fun _ ↦ false) s true
      order := Function.update (fun _ ↦ s) zeroFin s
      rank := Function.update (fun _ ↦ zeroFin) s zeroFin
      nextRank := 1
      curIdx := 0
      curRev := []
      revSegs := fun _ ↦ []
      segs := fun _ ↦ []
      revV := 0 }
  isHalted st := decide (st.phase = 2)
  query _ := .none
  transition st _ :=
    if st.phase = 0 then
      match st.rem with
      | [] =>
        let rs' :=
          if hci : st.curIdx < n then
            Function.update st.revSegs ⟨st.curIdx, hci⟩ st.curRev
          else st.revSegs
        ({ st with phase := 1, curRev := [], revSegs := rs', revV := 0 }, none)
      | (u, v) :: rest =>
        if st.visited v then
          ({ st with rem := rest, curRev := (u, v) :: st.curRev }, none)
        else
          if hnr : st.nextRank < n then
            let r : Fin n := ⟨st.nextRank, hnr⟩
            let rs' :=
              if hci : st.curIdx < n then
                Function.update st.revSegs ⟨st.curIdx, hci⟩ ((u, v) :: st.curRev)
              else st.revSegs
            ({ st with
              rem := rest,
              visited := Function.update st.visited v true,
              order := Function.update st.order r v,
              rank := Function.update st.rank v r,
              nextRank := st.nextRank + 1,
              curIdx := st.nextRank,
              curRev := [],
              revSegs := rs' }, none)
          else
            ({ st with rem := rest, curRev := (u, v) :: st.curRev }, none)
    else if st.phase = 1 then
      if hrv : st.revV < n then
        let i : Fin n := ⟨st.revV, hrv⟩
        match st.revSegs i with
        | [] => ({ st with revV := st.revV + 1 }, none)
        | e :: rest =>
          ({ st with
            revSegs := Function.update st.revSegs i rest,
            segs := Function.update st.segs i (e :: st.segs i) }, none)
      else
        ({ st with phase := 2 }, none)
    else (st, none)
  result st := (st.order, st.rank, st.segs)

private theorem phase1_revSegs_row {n : ℕ} (G : AdjArrayGraph n)
    (ord rnk : Fin n → Fin n) (vis : Fin n → Bool) (nr ci : ℕ) (i : Fin n) :
    ∀ (l acc : List (Fin n × Fin n)) (rs sg : Fin n → List (Fin n × Fin n)),
      rs i = l → sg i = acc →
      let s0 : FirstVisitState n :=
        { phase := 1, rem := [], visited := vis, order := ord, rank := rnk,
          nextRank := nr, curIdx := ci, curRev := [], revSegs := rs, segs := sg, revV := i.val }
      (firstVisitSplitMachine n).run G (l.length + 1) s0 =
        ({ s0 with
          revSegs := Function.update rs i [],
          segs := Function.update sg i (l.reverse ++ acc),
          revV := i.val + 1 }, []) ∧
      ∀ t ≤ l.length + 1,
        let st := ((firstVisitSplitMachine n).run G t s0).1
        st.rem = [] ∧ st.curRev = [] ∧
          (∑ v : Fin n, (st.revSegs v).length) + (∑ v : Fin n, (st.segs v).length) =
            (∑ v : Fin n, (rs v).length) + (∑ v : Fin n, (sg v).length) := by
  intro l
  induction l with
  | nil =>
    intro acc rs sg hrs hsg
    let s0 : FirstVisitState n :=
      { phase := 1, rem := [], visited := vis, order := ord, rank := rnk,
        nextRank := nr, curIdx := ci, curRev := [], revSegs := rs, segs := sg, revV := i.val }
    have hnot : (firstVisitSplitMachine n).isHalted s0 = false := by
      simp [firstVisitSplitMachine, s0]
    have hstep : (firstVisitSplitMachine n).transition s0
        (G.answer ((firstVisitSplitMachine n).query s0)) =
          ({ s0 with revV := i.val + 1 }, none) := by
      simp [firstVisitSplitMachine, s0, i.isLt, hrs]
    have hrsUpd : Function.update rs i [] = rs := by
      funext v; by_cases hv : v = i
      · subst hv; rw [Function.update_self, hrs]
      · rw [Function.update_of_ne hv]
    have hsgUpd : Function.update sg i acc = sg := by
      funext v; by_cases hv : v = i
      · subst hv; rw [Function.update_self, hsg]
      · rw [Function.update_of_ne hv]
    refine ⟨?_, fun t ht ↦ ?_⟩
    · rw [List.length_nil, Nat.zero_add, StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
      change ({ s0 with revV := i.val + 1 }, []) = _
      simp only [s0, hrsUpd, List.reverse_nil, List.nil_append, hsgUpd]; rfl
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using ht) with rfl | rfl
      · exact ⟨rfl, rfl, rfl⟩
      · rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
        exact ⟨rfl, rfl, rfl⟩
  | cons e rest ih =>
    intro acc rs sg hrs hsg
    let s0 : FirstVisitState n :=
      { phase := 1, rem := [], visited := vis, order := ord, rank := rnk,
        nextRank := nr, curIdx := ci, curRev := [], revSegs := rs, segs := sg, revV := i.val }
    have hnot : (firstVisitSplitMachine n).isHalted s0 = false := by
      simp [firstVisitSplitMachine, s0]
    let rs1 := Function.update rs i rest
    let sg1 := Function.update sg i (e :: acc)
    have hsgEq : Function.update sg i (e :: sg i) = sg1 := by rw [hsg]
    let s1 : FirstVisitState n := { s0 with revSegs := rs1, segs := sg1 }
    have hstep : (firstVisitSplitMachine n).transition s0
        (G.answer ((firstVisitSplitMachine n).query s0)) = (s1, none) := by
      simp [firstVisitSplitMachine, s0, s1, i.isLt, hrs, rs1, hsgEq]
    have hsumEq : (∑ v : Fin n, (rs1 v).length) + (∑ v : Fin n, (sg1 v).length) =
        (∑ v : Fin n, (rs v).length) + (∑ v : Fin n, (sg v).length) := by
      have h1 : (∑ v : Fin n, (rs1 v).length) + 1 = ∑ v : Fin n, (rs v).length := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ (fun v ↦ (rs v).length) (Finset.mem_univ i)]
        have hr : (∑ v ∈ Finset.univ.erase i, (rs1 v).length) =
            ∑ v ∈ Finset.univ.erase i, (rs v).length :=
          Finset.sum_congr rfl fun v hv ↦ by
            dsimp only [rs1]
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
        dsimp only [rs1]
        rw [hr, Function.update_self, hrs, List.length_cons]; omega
      have h2 : (∑ v : Fin n, (sg1 v).length) = (∑ v : Fin n, (sg v).length) + 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ (fun v ↦ (sg v).length) (Finset.mem_univ i)]
        have hr : (∑ v ∈ Finset.univ.erase i, (sg1 v).length) =
            ∑ v ∈ Finset.univ.erase i, (sg v).length :=
          Finset.sum_congr rfl fun v hv ↦ by
            dsimp only [sg1]
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
        dsimp only [sg1]
        rw [hr, Function.update_self, hsg, List.length_cons]; omega
      omega
    obtain ⟨hrun, hsp⟩ := ih (e :: acc) rs1 sg1 (by simp [rs1]) (by simp [sg1])
    refine ⟨?_, fun t ht ↦ ?_⟩
    · rw [List.length_cons, Nat.add_right_comm, StepMachine.run_succ_of_not_halted _ _ _ hnot,
        hstep]
      dsimp only
      rw [hrun]
      simp [rs1, sg1, List.reverse_cons, List.append_assoc]
    · cases t with
      | zero => exact ⟨rfl, rfl, rfl⟩
      | succ t' =>
        rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
        dsimp only
        obtain ⟨h1, h2, h3⟩ := hsp t' (by simp only [List.length_cons] at ht; omega)
        dsimp only [s1, s0] at h1 h2 h3 ⊢
        exact ⟨h1, h2, h3.trans hsumEq⟩

/-- **First-Visit Split Execution Theorem (`main.tex` Section 3.1)**: on any spanning valid walk `S`
from `startV` to `endV` (`S.length ≤ B_S`), `firstVisitSplitMachine n` executes in
`≤ 2 * B_S + n + 2` steps and `≤ 2 * B_S + 5 * n + 6` words of working memory (`query := .none`,
`out = []`), returning `(order, rank, W)` where `order`/`rank` are inverse bijections on `Fin n`
with `order 0 = startV`, `(List.finRange n).flatMap W = S`, every `W i` (`i + 1 < n`) is a valid
walk from `order i` to `order (i + 1)`, and `W (n - 1)` is a valid walk from `order (n - 1)` to
`endV`. -/
theorem firstVisitSplitMachine_executesWithin {n : ℕ} (G : AdjArrayGraph n)
    {startV endV : Fin n} {S : List (Fin n × Fin n)} {B_S : ℕ}
    (hB : S.length ≤ B_S) (hwalk : IsValidWalk S startV endV)
    (hspan : ∀ v : Fin n, v ∈ walkVertices startV S) :
    ∃ sf : FirstVisitState n,
      (firstVisitSplitMachine n).ExecutesWithin G (startV, S)
        (2 * B_S + n + 2) (2 * B_S + 5 * n + 6) sf [] ∧
      let (order, rank, W) := (firstVisitSplitMachine n).result sf
      (∀ i : Fin n, rank (order i) = i) ∧
      (∀ v : Fin n, order (rank v) = v) ∧
      order ⟨0, Nat.zero_lt_of_lt startV.isLt⟩ = startV ∧
      (List.finRange n).flatMap W = S ∧
      (∀ i : Fin n, ∀ hi : i.val + 1 < n,
        IsValidWalk (W i) (order i) (order ⟨i.val + 1, hi⟩)) ∧
      IsValidWalk (W ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt startV.isLt) Nat.zero_lt_one⟩)
        (order ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt startV.isLt) Nat.zero_lt_one⟩) endV := by
  have hnPos : 0 < n := Nat.zero_lt_of_lt startV.isLt
  -- Phase 0 invariant for `S = done ++ rem` with current vertex `curV`.
  let P0Inv (st : FirstVisitState n) (done : List (Fin n × Fin n)) (curV : Fin n) : Prop :=
    st.phase = 0 ∧
    1 ≤ st.nextRank ∧ st.nextRank ≤ n ∧
    st.curIdx + 1 = st.nextRank ∧
    done ++ st.rem = S ∧
    IsValidWalk st.rem curV endV ∧
    (st.order ⟨0, hnPos⟩ = startV) ∧
    (∀ i : Fin n, i.val < st.nextRank →
      st.visited (st.order i) = true ∧ st.rank (st.order i) = i) ∧
    (∀ v : Fin n, st.visited v = true →
      (st.rank v).val < st.nextRank ∧ st.order (st.rank v) = v) ∧
    (∀ v : Fin n, st.visited v = true ↔ v ∈ walkVertices startV done) ∧
    (∀ (i : Fin n) (hi : i.val + 1 < n), i.val + 1 < st.nextRank →
      IsValidWalk (st.revSegs i).reverse (st.order i) (st.order ⟨i.val + 1, hi⟩)) ∧
    (∀ i : Fin n, st.curIdx ≤ i.val → st.revSegs i = []) ∧
    (∀ hci : st.curIdx < n, IsValidWalk st.curRev.reverse (st.order ⟨st.curIdx, hci⟩) curV) ∧
    (((List.finRange n).take st.curIdx).flatMap fun i ↦ (st.revSegs i).reverse) ++
      st.curRev.reverse = done ∧
    (∑ i : Fin n, (st.revSegs i).length) + st.curRev.length + st.rem.length = S.length ∧
    st.segs = fun _ ↦ []
  -- Induction on `rem` for Phase 0 (`rem.length + 1` steps to Phase 1).
  have hph0 : ∀ (rem : List (Fin n × Fin n)) (done : List (Fin n × Fin n)) (curV : Fin n)
      (st : FirstVisitState n), P0Inv st done curV → st.rem = rem →
      ∃ st1 : FirstVisitState n,
        (firstVisitSplitMachine n).run G (rem.length + 1) st = (st1, []) ∧
        st1.phase = 1 ∧ st1.rem = [] ∧ st1.curRev = [] ∧ st1.revV = 0 ∧
        st1.segs = (fun _ ↦ []) ∧
        (∑ i : Fin n, (st1.revSegs i).length) = S.length ∧
        (∀ i : Fin n, st1.rank (st1.order i) = i) ∧
        (∀ v : Fin n, st1.order (st1.rank v) = v) ∧
        st1.order ⟨0, hnPos⟩ = startV ∧
        ((List.finRange n).flatMap fun i ↦ (st1.revSegs i).reverse) = S ∧
        (∀ i : Fin n, ∀ hi : i.val + 1 < n,
          IsValidWalk (st1.revSegs i).reverse (st1.order i) (st1.order ⟨i.val + 1, hi⟩)) ∧
        IsValidWalk (st1.revSegs ⟨n - 1, Nat.sub_lt hnPos Nat.zero_lt_one⟩).reverse
          (st1.order ⟨n - 1, Nat.sub_lt hnPos Nat.zero_lt_one⟩) endV ∧
        ∀ t ≤ rem.length + 1,
          (firstVisitSplitMachine n).wordSize ((firstVisitSplitMachine n).run G t st).1 ≤
            2 * B_S + 5 * n + 6 := by
    intro rem
    induction rem with
    | nil =>
      intro done curV st inv hremNil
      obtain ⟨hph, hnr1, hnrLe, hciEq, hdoneEq, hremW, hord0, hordInj, hrnkInv, hvisIff,
        hsegW, hsegNil, hcurW, hflat, hsumLen, hsegsNil⟩ := inv
      rw [hremNil] at hdoneEq hremW hsumLen
      cases hremW
      rw [List.append_nil] at hdoneEq
      subst done
      -- All `n` vertices are visited, so `st.nextRank = n` and `st.curIdx = n - 1`!
      have hvisAll : ∀ v : Fin n, st.visited v = true := fun v ↦ (hvisIff v).mpr (hspan v)
      have hnrEq : st.nextRank = n := by
        by_contra hne
        have hlt : st.nextRank < n := lt_of_le_of_ne hnrLe hne
        have hcardLe : (Finset.univ : Finset (Fin n)).card ≤
            (Finset.univ.filter fun i : Fin n ↦ i.val < st.nextRank).card := by
          have hinj : Function.Injective st.rank := fun u v huv ↦ by
            have hu := (hrnkInv u (hvisAll u)).2
            have hv := (hrnkInv v (hvisAll v)).2
            rw [← hu, ← hv, huv]
          have hsub : Finset.univ.image st.rank ⊆
              Finset.univ.filter fun i : Fin n ↦ i.val < st.nextRank := by
            intro i hi
            obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hi
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hrnkInv v (hvisAll v)).1⟩
          calc
            (Finset.univ : Finset (Fin n)).card = (Finset.univ.image st.rank).card :=
              (Finset.card_image_of_injective _ hinj).symm
            _ ≤ (Finset.univ.filter fun i : Fin n ↦ i.val < st.nextRank).card :=
              Finset.card_le_card hsub
        have hfiltLt : (Finset.univ.filter fun i : Fin n ↦ i.val < st.nextRank).card < n := by
          have hss : (Finset.univ.filter fun i : Fin n ↦ i.val < st.nextRank) ⊂ Finset.univ := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun hEq ↦ ?_⟩
            have hm : (⟨st.nextRank, hlt⟩ : Fin n) ∈
                Finset.univ.filter fun i : Fin n ↦ i.val < st.nextRank := by
              rw [hEq]; exact Finset.mem_univ _
            exact Nat.lt_irrefl _ (Finset.mem_filter.mp hm).2
          simpa using Finset.card_lt_card hss
        simp only [Finset.card_univ, Fintype.card_fin] at hcardLe
        omega
      have hciVal : st.curIdx = n - 1 := by omega
      let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hnPos Nat.zero_lt_one⟩
      have hciLt : st.curIdx < n := by omega
      let rs1 := Function.update st.revSegs ⟨st.curIdx, hciLt⟩ st.curRev
      let st1 : FirstVisitState n :=
        { st with phase := 1, curRev := [], revSegs := rs1, revV := 0 }
      have hnot : (firstVisitSplitMachine n).isHalted st = false := by
        simp [firstVisitSplitMachine, hph]
      have hstep : (firstVisitSplitMachine n).transition st
          (G.answer ((firstVisitSplitMachine n).query st)) = (st1, none) := by
        simp [firstVisitSplitMachine, hph, hremNil, hciLt, st1, rs1]
      have hsum1 : (∑ i : Fin n, (rs1 i).length) = S.length := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨st.curIdx, hciLt⟩)]
        have hr : (∑ i ∈ Finset.univ.erase ⟨st.curIdx, hciLt⟩, (rs1 i).length) =
            ∑ i ∈ Finset.univ.erase ⟨st.curIdx, hciLt⟩, (st.revSegs i).length :=
          Finset.sum_congr rfl fun i hi ↦ by
            dsimp only [rs1]
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        have hnilCur : st.revSegs ⟨st.curIdx, hciLt⟩ = [] := hsegNil ⟨st.curIdx, hciLt⟩ (le_refl _)
        have hsumOld : (∑ i : Fin n, (st.revSegs i).length) =
            ∑ i ∈ Finset.univ.erase ⟨st.curIdx, hciLt⟩, (st.revSegs i).length := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨st.curIdx, hciLt⟩), hnilCur,
            List.length_nil, zero_add]
        dsimp only [rs1]
        rw [hr, Function.update_self, ← hsumOld]
        simp only [List.length_nil, add_zero] at hsumLen; omega
      have hflat1 : ((List.finRange n).flatMap fun i ↦ (rs1 i).reverse) = S := by
        have hsplitFin : List.finRange n =
            (List.finRange n).take (n - 1) ++ [lastIdx] := by
          refine List.ext_getElem (by simp; omega) fun k hk _ ↦ ?_
          by_cases hlt : k < n - 1
          · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
          · have hkEq : k = n - 1 := by simp only [List.length_finRange] at hk; omega
            subst hkEq
            rw [List.getElem_append_right (by simp)]
            simp [lastIdx]
        rw [hsplitFin, List.flatMap_append, List.flatMap_singleton]
        have hpreEq : ((List.finRange n).take (n - 1)).flatMap (fun i ↦ (rs1 i).reverse) =
            ((List.finRange n).take st.curIdx).flatMap (fun i ↦ (st.revSegs i).reverse) := by
          rw [hciVal]
          refine List.flatMap_congr fun i hi ↦ ?_
          obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hi
          have hkLt : k < n - 1 := by
            simp only [List.length_take, List.length_finRange] at hk; omega
          have hiVal : i.val = k := by
            rw [← hget, List.getElem_take, List.getElem_finRange]; rfl
          have hneI : i ≠ ⟨st.curIdx, hciLt⟩ := fun hEq ↦ by
            have := congrArg Fin.val hEq; simp only [hciVal] at this; omega
          dsimp only [rs1]
          rw [Function.update_of_ne hneI]
        have hlastEq : rs1 lastIdx = st.curRev := by
          have hEq : lastIdx = ⟨st.curIdx, hciLt⟩ := Fin.ext (by simp [lastIdx, hciVal])
          dsimp only [rs1]
          rw [hEq, Function.update_self]
        rw [hpreEq, hlastEq]
        exact hflat
      refine ⟨st1, ?_, rfl, hremNil, rfl, rfl, hsegsNil, hsum1,
        fun i ↦ (hordInj i (by rw [hnrEq]; exact i.isLt)).2,
        fun v ↦ (hrnkInv v (hvisAll v)).2, hord0, hflat1, ?_, ?_, fun t ht ↦ ?_⟩
      · rw [List.length_nil, Nat.zero_add, StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
        rfl
      · intro i hi
        have hneI : i ≠ ⟨st.curIdx, hciLt⟩ := fun hEq ↦ by
          have := congrArg Fin.val hEq; simp only [hciVal] at this; omega
        dsimp only [st1, rs1]
        rw [Function.update_of_ne hneI]
        exact hsegW i hi (by omega)
      · have hEq : lastIdx = ⟨st.curIdx, hciLt⟩ := Fin.ext (by simp [lastIdx, hciVal])
        change IsValidWalk (rs1 lastIdx).reverse (st.order lastIdx) endV
        dsimp only [rs1]
        rw [hEq, Function.update_self]
        exact hcurW hciLt
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using ht) with rfl | rfl
        · change (encodeFirstVisitState st).length ≤ _
          rw [length_encodeFirstVisitState, hremNil, hsegsNil]
          simp only [List.length_nil, Finset.sum_const_zero, mul_zero, add_zero]
          omega
        · rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
          change (encodeFirstVisitState st1).length ≤ _
          rw [length_encodeFirstVisitState]
          simp only [st1, hremNil, hsegsNil, List.length_nil, Finset.sum_const_zero, mul_zero,
            add_zero, hsum1]
          omega
    | cons e rest ih =>
      intro done curV st inv hremCons
      rcases e with ⟨u, v⟩
      obtain ⟨hph, hnr1, hnrLe, hciEq, hdoneEq, hremW, hord0, hordInj, hrnkInv, hvisIff,
        hsegW, hsegNil, hcurW, hflat, hsumLen, hsegsNil⟩ := inv
      rw [hremCons] at hdoneEq hremW hsumLen
      cases hremW with
      | cons hrestW =>
        have hnot : (firstVisitSplitMachine n).isHalted st = false := by
          simp [firstVisitSplitMachine, hph]
        have hdoneW : IsValidWalk done startV curV := by
          have h1 := isValidWalk_split_edge (hdoneEq ▸ hwalk)
          exact h1.1
        have hdoneVerts : ∀ w : Fin n,
            w ∈ walkVertices startV (done ++ [(curV, v)]) ↔
              w ∈ walkVertices startV done ∨ w = v := by
          intro w
          rw [mem_walkVertices_append hdoneW, walkVertices_cons, walkVertices_nil,
            List.mem_cons, List.mem_singleton]
          constructor
          · rintro (h1 | rfl | rfl)
            · exact Or.inl h1
            · exact Or.inl (target_mem_walkVertices hdoneW)
            · exact Or.inr rfl
          · rintro (h1 | rfl)
            · exact Or.inl h1
            · exact Or.inr (Or.inr rfl)
        by_cases hvisV : st.visited v = true
        · let st' : FirstVisitState n := { st with rem := rest, curRev := (curV, v) :: st.curRev }
          have hstep : (firstVisitSplitMachine n).transition st
              (G.answer ((firstVisitSplitMachine n).query st)) = (st', none) := by
            simp [firstVisitSplitMachine, hph, hremCons, hvisV, st']
          have hinv' : P0Inv st' (done ++ [(curV, v)]) v := by
            refine ⟨hph, hnr1, hnrLe, hciEq, by simpa [List.append_assoc] using hdoneEq, hrestW,
              hord0, hordInj, hrnkInv, fun w ↦ ?_, hsegW, hsegNil, fun hci ↦ ?_, ?_, ?_, hsegsNil⟩
            · rw [hdoneVerts w, hvisIff w]
              exact ⟨Or.inl, fun h ↦ h.elim id fun hEq ↦ hEq ▸ (hvisIff v).mp hvisV⟩
            · simp only [st', List.reverse_cons]
              exact (hcurW hci).append (IsValidWalk.cons (IsValidWalk.nil v))
            · simp only [st', List.reverse_cons, ← List.append_assoc, hflat]
            · simp only [st', List.length_cons] at hsumLen ⊢; omega
          obtain ⟨st1, hrunR, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hspR⟩ :=
            ih (done ++ [(curV, v)]) v st' hinv' rfl
          refine ⟨st1, ?_, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, fun t ht ↦ ?_⟩
          · rw [List.length_cons, Nat.add_right_comm, StepMachine.run_succ_of_not_halted _ _ _ hnot,
              hstep]
            exact hrunR
          · cases t with
            | zero =>
              change (encodeFirstVisitState st).length ≤ _
              rw [length_encodeFirstVisitState, hremCons, hsegsNil]
              simp only [List.length_nil, Finset.sum_const_zero, mul_zero, add_zero]
              omega
            | succ t' =>
              rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
              exact hspR t' (by simp only [List.length_cons] at ht; omega)
        · -- Unvisited `v`: must have `st.nextRank < n`!
          have hnrLt : st.nextRank < n := by
            by_contra hge
            have hnrEq : st.nextRank = n := le_antisymm hnrLe (not_lt.mp hge)
            have hinj : Function.Injective st.order := fun i j hij ↦ by
              have hi := (hordInj i (by rw [hnrEq]; exact i.isLt)).2
              have hj := (hordInj j (by rw [hnrEq]; exact j.isLt)).2
              rw [← hi, ← hj, hij]
            have hsurj : Function.Surjective st.order := Finite.injective_iff_surjective.mp hinj
            obtain ⟨i, hi⟩ := hsurj v
            exact hvisV (hi ▸ (hordInj i (by rw [hnrEq]; exact i.isLt)).1)
          have hciLt : st.curIdx < n := by omega
          let r : Fin n := ⟨st.nextRank, hnrLt⟩
          let rs' := Function.update st.revSegs ⟨st.curIdx, hciLt⟩ ((curV, v) :: st.curRev)
          let st' : FirstVisitState n :=
            { st with
              rem := rest,
              visited := Function.update st.visited v true,
              order := Function.update st.order r v,
              rank := Function.update st.rank v r,
              nextRank := st.nextRank + 1,
              curIdx := st.nextRank,
              curRev := [],
              revSegs := rs' }
          have hstep : (firstVisitSplitMachine n).transition st
              (G.answer ((firstVisitSplitMachine n).query st)) = (st', none) := by
            simp [firstVisitSplitMachine, hph, hremCons, hvisV, hnrLt, hciLt, st', r, rs']
          have hsumRs' : (∑ i : Fin n, (rs' i).length) =
              (∑ i : Fin n, (st.revSegs i).length) + st.curRev.length + 1 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨st.curIdx, hciLt⟩)]
            have hr : (∑ i ∈ Finset.univ.erase ⟨st.curIdx, hciLt⟩, (rs' i).length) =
                ∑ i ∈ Finset.univ.erase ⟨st.curIdx, hciLt⟩, (st.revSegs i).length :=
              Finset.sum_congr rfl fun i hi ↦ by
                dsimp only [rs']
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
            have hnilCur : st.revSegs ⟨st.curIdx, hciLt⟩ = [] :=
              hsegNil ⟨st.curIdx, hciLt⟩ (le_refl _)
            have hsumOld : (∑ i : Fin n, (st.revSegs i).length) =
                ∑ i ∈ Finset.univ.erase ⟨st.curIdx, hciLt⟩, (st.revSegs i).length := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨st.curIdx, hciLt⟩), hnilCur,
                List.length_nil, zero_add]
            dsimp only [rs']
            rw [hr, Function.update_self, List.length_cons, ← hsumOld]; omega
          have hinv' : P0Inv st' (done ++ [(curV, v)]) v := by
            refine ⟨hph, by dsimp only [st']; omega, hnrLt, rfl,
              by simpa [List.append_assoc] using hdoneEq, hrestW,
              ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsegsNil⟩
            · have h0ne : (⟨0, hnPos⟩ : Fin n) ≠ r := fun hEq ↦ by
                have := congrArg Fin.val hEq; simp only [r] at this; omega
              dsimp only [st']
              rw [Function.update_of_ne h0ne]; exact hord0
            · intro i hi
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | hEq
              · have hneR : i ≠ r := fun h ↦ by
                  have := congrArg Fin.val h; simp only [r] at this; omega
                have hneV : st.order i ≠ v := fun h ↦ hvisV (h ▸ (hordInj i hlt).1)
                simp only [st', Function.update_of_ne hneR, Function.update_of_ne hneV]
                exact hordInj i hlt
              · have hiR : i = r := Fin.ext hEq
                subst hiR
                simp [st', Function.update_self]
            · intro w hw
              by_cases hwv : w = v
              · subst hwv; simp [st', r, Function.update_self]
              · simp only [st', Function.update_of_ne hwv] at hw ⊢
                obtain ⟨hlt, hback⟩ := hrnkInv w hw
                have hneR : st.rank w ≠ r := fun h ↦ by
                  have := congrArg Fin.val h; simp only [r] at this; omega
                rw [Function.update_of_ne hneR]
                exact ⟨Nat.lt_succ_of_lt hlt, hback⟩
            · intro w
              rw [hdoneVerts w, ← hvisIff w]
              by_cases hwv : w = v
              · subst hwv; simp [st', Function.update_self]
              · simp [st', hwv]
            · intro i hi hltSucc
              dsimp only [st'] at hltSucc
              have hneR : i ≠ r := fun h ↦ by
                have := congrArg Fin.val h; simp only [r] at this; omega
              by_cases hciI : i.val = st.curIdx
              · have hiEq : i = ⟨st.curIdx, hciLt⟩ := Fin.ext hciI
                have hnextEq : (⟨i.val + 1, hi⟩ : Fin n) = r :=
                  Fin.ext (by simp only [r]; omega)
                simp only [st', rs', Function.update_of_ne hneR, hnextEq, Function.update_self]
                rw [hiEq, Function.update_self, List.reverse_cons]
                exact (hcurW hciLt).append (IsValidWalk.cons (IsValidWalk.nil v))
              · have hiLt : i.val + 1 < st.nextRank := by omega
                have hneC : i ≠ ⟨st.curIdx, hciLt⟩ := fun h ↦ hciI (congrArg Fin.val h)
                have hneR2 : (⟨i.val + 1, hi⟩ : Fin n) ≠ r :=
                  fun h ↦ by have := congrArg Fin.val h; simp only [r] at this; omega
                simp only [st', rs', Function.update_of_ne hneC, Function.update_of_ne hneR,
                  Function.update_of_ne hneR2]
                exact hsegW i hi hiLt
            · intro i hi
              dsimp only [st'] at hi
              have hneC : i ≠ ⟨st.curIdx, hciLt⟩ := fun h ↦ by
                have := congrArg Fin.val h; simp only at this; omega
              simp only [st', rs', Function.update_of_ne hneC]
              exact hsegNil i (by omega)
            · intro hci'
              simp only [st', List.reverse_nil]
              have hrEq : (⟨st.nextRank, hci'⟩ : Fin n) = r := rfl
              rw [hrEq, Function.update_self]
              exact IsValidWalk.nil v
            · simp only [st', List.reverse_nil, List.append_nil]
              have htake : (List.finRange n).take st.nextRank =
                  (List.finRange n).take st.curIdx ++ [⟨st.curIdx, hciLt⟩] := by
                refine List.ext_getElem (by simp; omega) fun k hk _ ↦ ?_
                by_cases hkLt : k < st.curIdx
                · rw [List.getElem_append_left (by simp; omega), List.getElem_take,
                    List.getElem_take]
                · have hkEq : k = st.curIdx := by
                    simp only [List.length_take, List.length_finRange] at hk; omega
                  subst hkEq
                  rw [List.getElem_append_right (by simp)]
                  simp
              dsimp only [rs']
              rw [htake, List.flatMap_append, List.flatMap_singleton, Function.update_self,
                List.reverse_cons]
              have hpreEq :
                  ((List.finRange n).take st.curIdx).flatMap
                    (fun i ↦ (Function.update st.revSegs ⟨st.curIdx, hciLt⟩
                      ((curV, v) :: st.curRev) i).reverse) =
                    ((List.finRange n).take st.curIdx).flatMap
                      (fun i ↦ (st.revSegs i).reverse) := by
                refine List.flatMap_congr fun i hi ↦ ?_
                obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hi
                have hkLt : k < st.curIdx := by
                  simp only [List.length_take, List.length_finRange] at hk; omega
                have hiVal : i.val = k := by
                  rw [← hget, List.getElem_take, List.getElem_finRange]; rfl
                have hneC : i ≠ ⟨st.curIdx, hciLt⟩ := fun h ↦ by
                  have := congrArg Fin.val h; simp only at this; omega
                rw [Function.update_of_ne hneC]
              rw [hpreEq, ← List.append_assoc, hflat]
            · simp only [st', List.length_nil, hsumRs']
              simp only [List.length_cons] at hsumLen; omega
          obtain ⟨st1, hrunR, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hspR⟩ :=
            ih (done ++ [(curV, v)]) v st' hinv' rfl
          refine ⟨st1, ?_, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, fun t ht ↦ ?_⟩
          · rw [List.length_cons, Nat.add_right_comm, StepMachine.run_succ_of_not_halted _ _ _ hnot,
              hstep]
            exact hrunR
          · cases t with
            | zero =>
              change (encodeFirstVisitState st).length ≤ _
              rw [length_encodeFirstVisitState, hremCons, hsegsNil]
              simp only [List.length_nil, Finset.sum_const_zero, mul_zero, add_zero]
              omega
            | succ t' =>
              rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
              exact hspR t' (by simp only [List.length_cons] at ht; omega)
  -- Initial Phase-0 state satisfies `P0Inv` for `done = []`, `curV = startV`.
  have hinv0 : P0Inv ((firstVisitSplitMachine n).init (startV, S)) [] startV := by
    refine ⟨rfl, le_refl 1, hnPos, rfl, List.nil_append S, hwalk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, rfl⟩
    · simp [firstVisitSplitMachine]
    · intro i hi
      change i.val < 1 at hi
      have hi0 : i = ⟨0, hnPos⟩ := Fin.ext (by dsimp only; omega)
      subst hi0
      simp [firstVisitSplitMachine, Function.update_self]
    · intro v hv
      simp only [firstVisitSplitMachine] at hv ⊢
      by_cases hvs : v = startV
      · subst hvs; simp [Function.update_self]
      · rw [Function.update_of_ne hvs] at hv; cases hv
    · intro v
      rw [walkVertices_nil, List.mem_singleton]
      simp only [firstVisitSplitMachine]
      by_cases hvs : v = startV
      · subst hvs; simp [Function.update_self]
      · simp [hvs]
    · intro i _ hi
      change i.val + 1 < 1 at hi
      omega
    · intro _ _; rfl
    · intro _
      simp only [firstVisitSplitMachine, List.reverse_nil, Function.update_self]
      exact IsValidWalk.nil startV
    · simp [firstVisitSplitMachine]
    · simp [firstVisitSplitMachine]
  obtain ⟨st1, hrun0, hph1, hrem1, hcr1, hrv1, hsg1, hsum1, hordInj, hrnkInv, hord0, hflat1,
    hsegW1, hlastW1, hsp0⟩ :=
    hph0 S [] startV ((firstVisitSplitMachine n).init (startV, S)) hinv0 rfl
  -- Phase 1: reverse all `n` rows in `(∑ i, (st1.revSegs i).length) + n` steps, then 1 halt step.
  have hph1Run : ∀ k : ℕ, k ≤ n →
      let Tk := ∑ i : Fin n, if i.val < k then (st1.revSegs i).length + 1 else 0
      let rsK : Fin n → List (Fin n × Fin n) :=
        fun i ↦ if i.val < k then [] else st1.revSegs i
      let sgK : Fin n → List (Fin n × Fin n) :=
        fun i ↦ if i.val < k then (st1.revSegs i).reverse else []
      let sK : FirstVisitState n :=
        { st1 with revSegs := rsK, segs := sgK, revV := k }
      (firstVisitSplitMachine n).run G Tk st1 = (sK, []) ∧
      ∀ t ≤ Tk,
        (firstVisitSplitMachine n).wordSize ((firstVisitSplitMachine n).run G t st1).1 ≤
          2 * B_S + 5 * n + 6 := by
    intro k
    induction k with
    | zero =>
      intro _
      have hrs0 : (fun i : Fin n ↦ if i.val < 0 then [] else st1.revSegs i) = st1.revSegs :=
        funext fun i ↦ by simp
      have hsg0 : (fun i : Fin n ↦ if i.val < 0 then (st1.revSegs i).reverse else []) = st1.segs :=
        funext fun i ↦ by simp [hsg1]
      refine ⟨?_, fun t ht ↦ ?_⟩
      · have hT0 : (∑ i : Fin n, if i.val < 0 then (st1.revSegs i).length + 1 else 0) = 0 := by
          simp
        rw [hT0]
        refine Prod.ext ?_ rfl
        change st1 = { st1 with
          revSegs := fun i ↦ if i.val < 0 then [] else st1.revSegs i,
          segs := fun i ↦ if i.val < 0 then (st1.revSegs i).reverse else [],
          revV := 0 }
        rw [hrs0, hsg0]
        cases st1; simp_all
      · have hT0 : (∑ i : Fin n, if i.val < 0 then (st1.revSegs i).length + 1 else 0) = 0 := by
          simp
        rw [hT0] at ht
        rw [Nat.eq_zero_of_le_zero ht]
        change (encodeFirstVisitState st1).length ≤ _
        rw [length_encodeFirstVisitState, hrem1, hcr1, hsg1, hsum1]
        simp only [List.length_nil, Finset.sum_const_zero, mul_zero, add_zero]; omega
    | succ k ih =>
      intro hk
      have hkn : k < n := Nat.lt_of_succ_le hk
      let idx : Fin n := ⟨k, hkn⟩
      obtain ⟨hrunK, hspK⟩ := ih (Nat.le_of_lt hkn)
      let Tk := ∑ i : Fin n, if i.val < k then (st1.revSegs i).length + 1 else 0
      let rsK : Fin n → List (Fin n × Fin n) :=
        fun i ↦ if i.val < k then [] else st1.revSegs i
      let sgK : Fin n → List (Fin n × Fin n) :=
        fun i ↦ if i.val < k then (st1.revSegs i).reverse else []
      let sK : FirstVisitState n := { st1 with revSegs := rsK, segs := sgK, revV := k }
      have hsumK : (∑ i : Fin n, (rsK i).length) + (∑ i : Fin n, (sgK i).length) = S.length := by
        rw [← Finset.sum_add_distrib, ← hsum1]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [rsK, sgK]
        split_ifs <;> simp
      obtain ⟨hrow, hrowSp⟩ := phase1_revSegs_row G st1.order st1.rank st1.visited st1.nextRank
        st1.curIdx idx (st1.revSegs idx) [] rsK sgK (by simp [rsK, idx]) (by simp [sgK, idx])
      have hrsUpd : Function.update rsK idx [] =
          fun i : Fin n ↦ if i.val < k + 1 then [] else st1.revSegs i := by
        funext i
        by_cases hi : i = idx
        · subst hi; simp [Function.update_self, idx]
        · rw [Function.update_of_ne hi]
          have hne : i.val ≠ k := fun h ↦ hi (Fin.ext h)
          simp only [rsK]
          by_cases hlt : i.val < k
          · rw [ite_eq_left hlt, ite_eq_left (Nat.lt_succ_of_lt hlt)]
          · rw [ite_eq_right hlt, ite_eq_right (by omega)]
      have hsgUpd : Function.update sgK idx ((st1.revSegs idx).reverse ++ []) =
          fun i : Fin n ↦ if i.val < k + 1 then (st1.revSegs i).reverse else [] := by
        funext i
        by_cases hi : i = idx
        · subst hi; simp [Function.update_self, idx]
        · rw [Function.update_of_ne hi]
          have hne : i.val ≠ k := fun h ↦ hi (Fin.ext h)
          simp only [sgK]
          by_cases hlt : i.val < k
          · rw [ite_eq_left hlt, ite_eq_left (Nat.lt_succ_of_lt hlt)]
          · rw [ite_eq_right hlt, ite_eq_right (by omega)]
      have hTk1 : (∑ i : Fin n, if i.val < k + 1 then (st1.revSegs i).length + 1 else 0) =
          Tk + ((st1.revSegs idx).length + 1) := by
        have hpt : ∀ i : Fin n,
            (if i.val < k + 1 then (st1.revSegs i).length + 1 else 0) =
              (if i.val < k then (st1.revSegs i).length + 1 else 0) +
              (if i = idx then (st1.revSegs idx).length + 1 else 0) := by
          intro i
          by_cases hi : i = idx
          · subst hi; simp [idx]
          · have hne : i.val ≠ k := fun h ↦ hi (Fin.ext h)
            rw [ite_eq_right hi, add_zero]
            by_cases hlt : i.val < k
            · rw [ite_eq_left (Nat.lt_succ_of_lt hlt), ite_eq_left hlt]
            · rw [ite_eq_right (by omega), ite_eq_right hlt]
        rw [Finset.sum_congr rfl fun i _ ↦ hpt i, Finset.sum_add_distrib]
        simp [Tk]
      have hsKeq :
          ({ st1 with
            revSegs := fun i ↦ if i.val < k then [] else st1.revSegs i,
            segs := fun i ↦ if i.val < k then (st1.revSegs i).reverse else [],
            revV := k } : FirstVisitState n) =
          { phase := 1, rem := [], visited := st1.visited, order := st1.order, rank := st1.rank,
            nextRank := st1.nextRank, curIdx := st1.curIdx, curRev := [], revSegs := rsK,
            segs := sgK, revV := idx.val } := by
        cases st1; simp_all [rsK, sgK, idx]
      refine ⟨?_, fun t ht ↦ ?_⟩
      · rw [hTk1, StepMachine.run_add (firstVisitSplitMachine n) G Tk _ st1, hrunK]
        dsimp only
        rw [hsKeq, hrow, List.nil_append]
        refine Prod.ext ?_ rfl
        dsimp only
        rw [hrsUpd, hsgUpd]
        cases st1
        dsimp only at hph1 hrem1 hcr1
        simp only [hph1, hrem1, hcr1, idx]
        rfl
      · by_cases hle : t ≤ Tk
        · exact hspK t hle
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show Tk ≤ t by omega)
          rw [StepMachine.run_add (firstVisitSplitMachine n) G Tk d st1, hrunK]
          dsimp only
          rw [hsKeq]
          obtain ⟨h1, h2, h3⟩ := hrowSp d (by omega)
          set stCur : FirstVisitState n := ((firstVisitSplitMachine n).run G d
            { phase := 1, rem := [], visited := st1.visited, order := st1.order, rank := st1.rank,
              nextRank := st1.nextRank, curIdx := st1.curIdx, curRev := [], revSegs := rsK,
              segs := sgK, revV := idx.val }).1
          change (encodeFirstVisitState stCur).length ≤ _
          rw [length_encodeFirstVisitState stCur]
          simp only [h1, h2, List.length_nil] at h3 ⊢
          omega
  obtain ⟨hrunN, hspN⟩ := hph1Run n (le_refl n)
  let Tn := ∑ i : Fin n, if i.val < n then (st1.revSegs i).length + 1 else 0
  have hTnEq : Tn = S.length + n := by
    have hcond : ∀ i : Fin n,
        (if i.val < n then (st1.revSegs i).length + 1 else 0) = (st1.revSegs i).length + 1 :=
      fun i ↦ ite_eq_left i.isLt
    simp only [Tn, hcond, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, hsum1]
  let sN : FirstVisitState n :=
    { st1 with revSegs := fun _ ↦ [], segs := fun i ↦ (st1.revSegs i).reverse, revV := n }
  have hrunN' : (firstVisitSplitMachine n).run G Tn st1 = (sN, []) := by
    have hrsN : (fun i : Fin n ↦ if i.val < n then [] else st1.revSegs i) = fun _ ↦ [] :=
      funext fun i ↦ by simp [i.isLt]
    have hsgN : (fun i : Fin n ↦ if i.val < n then (st1.revSegs i).reverse else []) =
        fun i ↦ (st1.revSegs i).reverse := funext fun i ↦ by simp [i.isLt]
    dsimp only [Tn]
    rw [hrsN, hsgN] at hrunN
    exact hrunN
  let sf : FirstVisitState n := { sN with phase := 2 }
  have hnotN : (firstVisitSplitMachine n).isHalted sN = false := by
    simp [firstVisitSplitMachine, sN, hph1]
  have hstepN : (firstVisitSplitMachine n).transition sN
      (G.answer ((firstVisitSplitMachine n).query sN)) = (sf, none) := by
    simp [firstVisitSplitMachine, sN, sf, hph1]
  have hrunNf : (firstVisitSplitMachine n).run G 1 sN = (sf, []) := by
    rw [StepMachine.run_succ_of_not_halted _ _ _ hnotN, hstepN]
    rfl
  have hrun0N : (firstVisitSplitMachine n).run G ((S.length + 1) + Tn)
      ((firstVisitSplitMachine n).init (startV, S)) = (sN, []) := by
    rw [StepMachine.run_add, hrun0]; dsimp only; rw [hrunN']; rfl
  have hrunTot : (firstVisitSplitMachine n).run G ((S.length + 1) + Tn + 1)
      ((firstVisitSplitMachine n).init (startV, S)) = (sf, []) := by
    rw [StepMachine.run_add, hrun0N]; dsimp only; rw [hrunNf]; rfl
  have hspTot : ∀ t ≤ (S.length + 1) + Tn + 1,
      (firstVisitSplitMachine n).wordSize
        ((firstVisitSplitMachine n).run G t ((firstVisitSplitMachine n).init (startV, S))).1 ≤
      2 * B_S + 5 * n + 6 := by
    intro t ht
    by_cases h1 : t ≤ S.length + 1
    · exact hsp0 t h1
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show S.length + 1 ≤ t by omega)
      rw [StepMachine.run_add, hrun0]
      dsimp only
      by_cases h2 : d ≤ Tn
      · exact hspN d h2
      · have hdEq : d = Tn + 1 := by omega
        subst hdEq
        rw [StepMachine.run_add (firstVisitSplitMachine n) G Tn 1 st1, hrunN']
        dsimp only
        rw [hrunNf]
        change (encodeFirstVisitState sf).length ≤ _
        rw [length_encodeFirstVisitState]
        simp only [sf, sN, hrem1, hcr1, List.length_nil, Finset.sum_const_zero, mul_zero,
          add_zero, List.length_reverse, hsum1]
        omega
  refine ⟨sf, (StepMachine.ExecutesWithin.mk hrunTot (by simp [firstVisitSplitMachine, sf])
    hspTot).mono (by omega) (le_refl _), hordInj, hrnkInv, hord0, hflat1, hsegW1, hlastW1⟩

end FirstVisitSplit

end Papers.arxiv_2608_19081
