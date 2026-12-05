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

public import Papers.arxiv_2608_19081.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Multigraph Subtraction, Subsequence Reordering, and Acyclic Forest Edge Lists

This module formalizes Section 2 ("Multigraph Subtraction") of
*Space-Efficient Hierholzer for Undirected Graphs* (`arXiv:2608.19081`) together with reusable
sparse-subgraph and forest-edge-list primitives:

- `encodeFinList`: prefix-free word encoding of vertex-indexed adjacency lists.
- `reorderRow`, `diffRow`, `diffGraph`, `reorderMachine`: frequency-table subsequence reordering
  of a sparse subgraph `H ⊆ G` (with automatic zero-reset of the shared frequency table, avoiding
  `O(n)` per-vertex resets) and two-pointer streaming of `G - H`, executed by a `StepMachine` in
  `O(m + n + |E(H)|)` steps and `O(n + |E(H)|)` words.
- `edgesToAdj`, `edgesToAdjArray`, `edgeListDegree`, `IsForestEdges`: sparse edge-list
  multigraphs, degree parity along valid walks, acyclic forest certificates, emptiness of even
  forests (`main.tex` Section 3.1), impossibility of non-empty circuits inside a forest
  (`main.tex` Sections 3.2–3.3), and the bridge to `PaperLib`'s `Graph.IsForest`.
-/

public section

open Set
open scoped Graph Sym2 BigOperators

namespace Papers.arxiv_2608_19081

/-! ### 1. Prefix-Free Encoding of Vertex-Indexed Adjacency Lists -/

section EncodeFinList

/-- Prefix-free encoding of a vertex-indexed family of neighbor lists `f : Fin n → List (Fin n)`.
Each row `f v` is stored with a 1-word length prefix followed by its vertex indices. -/
def encodeFinList {n : ℕ} (f : Fin n → List (Fin n)) : List ℕ :=
  (List.finRange n).flatMap fun v ↦ encodeList ((f v).map Fin.val)

private theorem encodeFinList_flatMap_length {n : ℕ} (vs : List (Fin n))
    (f : Fin n → List (Fin n)) :
    (vs.flatMap fun v ↦ encodeList ((f v).map Fin.val)).length =
      (vs.map fun v ↦ (f v).length + 1).sum := by
  induction vs with
  | nil => rfl
  | cons v t ih =>
    simp only [List.flatMap_cons, List.length_append, length_encodeList, List.length_map,
      List.map_cons, List.sum_cons, ih]

/-- Sum of a mapped `List.finRange n` equals the `Finset.univ` sum over `Fin n`. -/
theorem sum_map_finRange {n : ℕ} (g : Fin n → ℕ) :
    ((List.finRange n).map g).sum = ∑ v : Fin n, g v := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ,
      ih (g ∘ Fin.succ)]
    rfl

/-- Exact word length of `encodeFinList f`: `(∑ v, (f v).length) + n`. -/
theorem length_encodeFinList {n : ℕ} (f : Fin n → List (Fin n)) :
    (encodeFinList f).length = (∑ v : Fin n, (f v).length) + n := by
  rw [encodeFinList, encodeFinList_flatMap_length, sum_map_finRange, Finset.sum_add_distrib]
  simp

private theorem encodeFinList_flatMap_append_inj {n : ℕ} (vs : List (Fin n))
    {f₁ f₂ : Fin n → List (Fin n)} {r₁ r₂ : List ℕ}
    (h : (vs.flatMap fun v ↦ encodeList ((f₁ v).map Fin.val)) ++ r₁ =
      (vs.flatMap fun v ↦ encodeList ((f₂ v).map Fin.val)) ++ r₂) :
    (∀ v ∈ vs, f₁ v = f₂ v) ∧ r₁ = r₂ := by
  induction vs with
  | nil =>
    simp only [List.flatMap_nil, List.nil_append] at h
    exact ⟨fun _ hv ↦ (List.not_mem_nil hv).elim, h⟩
  | cons v t ih =>
    simp only [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨hhead, htail⟩ := encodeList_append_inj h
    have hv : f₁ v = f₂ v := List.map_injective_iff.mpr Fin.val_injective hhead
    obtain ⟨ht, hr⟩ := ih htail
    refine ⟨fun w hw ↦ ?_, hr⟩
    rcases List.mem_cons.mp hw with rfl | hwt
    · exact hv
    · exact ht w hwt

/-- `encodeFinList` is prefix-free. -/
theorem encodeFinList_append_inj {n : ℕ} {f₁ f₂ : Fin n → List (Fin n)} {r₁ r₂ : List ℕ}
    (h : encodeFinList f₁ ++ r₁ = encodeFinList f₂ ++ r₂) :
    f₁ = f₂ ∧ r₁ = r₂ := by
  obtain ⟨hf, hr⟩ := encodeFinList_flatMap_append_inj (List.finRange n) h
  exact ⟨funext fun v ↦ hf v (List.mem_finRange v), hr⟩

/-- `encodeFinList` is injective. -/
theorem encodeFinList_injective {n : ℕ} : Function.Injective (@encodeFinList n) := by
  intro f₁ f₂ h
  have h' : encodeFinList f₁ ++ [] = encodeFinList f₂ ++ [] := by simp [h]
  exact (encodeFinList_append_inj h').1

end EncodeFinList

/-! ### 2. Frequency-Table Subsequence Reordering and Two-Pointer Multigraph Subtraction -/

section MultigraphSubtraction

private theorem sublist_count_le_local {α : Type*} [DecidableEq α] {l₁ l₂ : List α}
    (h : l₁.Sublist l₂) (x : α) : l₁.count x ≤ l₂.count x := by
  induction h with
  | slnil => exact le_refl 0
  | cons a _ ih =>
    simp only [List.count_cons, beq_iff_eq]
    split_ifs <;> omega
  | cons_cons a _ ih =>
    simp only [List.count_cons, beq_iff_eq]
    split_ifs <;> omega

/-- Frequency-table pass (`main.tex` Section 2, Multigraph Subtraction): iterates through row `r`
of `G`, outputting each element `u` while `freq u > 0` and decrementing `freq u`. -/
def reorderRow {n : ℕ} (freq : Fin n → ℕ) : List (Fin n) → List (Fin n) × (Fin n → ℕ)
  | [] => ([], freq)
  | u :: rest =>
    if 0 < freq u then
      let res := reorderRow (Function.update freq u (freq u - 1)) rest
      (u :: res.1, res.2)
    else
      reorderRow freq rest

/-- Equation lemma for `reorderRow` on the empty list. -/
@[simp]
theorem reorderRow_nil {n : ℕ} (freq : Fin n → ℕ) :
    reorderRow freq [] = ([], freq) := by rfl

/-- Equation lemma for `reorderRow` on a cons step. -/
theorem reorderRow_cons {n : ℕ} (freq : Fin n → ℕ) (u : Fin n) (rest : List (Fin n)) :
    reorderRow freq (u :: rest) =
      if 0 < freq u then
        let res := reorderRow (Function.update freq u (freq u - 1)) rest
        (u :: res.1, res.2)
      else reorderRow freq rest := by rfl

/-- The reordered list `(reorderRow freq r).1` is always a sublist of `r`. -/
theorem reorderRow_sublist {n : ℕ} (freq : Fin n → ℕ) (r : List (Fin n)) :
    (reorderRow freq r).1.Sublist r := by
  induction r generalizing freq with
  | nil => simp [reorderRow]
  | cons u rest ih =>
    rw [reorderRow_cons]
    split_ifs
    · exact List.Sublist.cons_cons u (ih _)
    · exact List.Sublist.cons u (ih _)

/-- **Correctness and Auto-Reset of `reorderRow`** (`main.tex` Section 2): when `freq` is bounded
by the multiplicities of `r`, `(reorderRow freq r).1` has exact element counts `freq` and the
returned frequency table `(reorderRow freq r).2` is reset to all zeros. -/
theorem reorderRow_spec {n : ℕ} (freq : Fin n → ℕ) (r : List (Fin n))
    (hle : ∀ x : Fin n, freq x ≤ r.count x) :
    (∀ x : Fin n, (reorderRow freq r).1.count x = freq x) ∧
      (∀ x : Fin n, (reorderRow freq r).2 x = 0) := by
  induction r generalizing freq with
  | nil =>
    simp only [reorderRow_nil, List.count_nil] at hle ⊢
    exact ⟨fun x ↦ by have := hle x; omega, fun x ↦ by have := hle x; omega⟩
  | cons u rest ih =>
    rw [reorderRow_cons]
    by_cases hu : 0 < freq u
    · rw [ite_eq_left hu]
      let freq' := Function.update freq u (freq u - 1)
      have hle' : ∀ x : Fin n, freq' x ≤ rest.count x := by
        intro x
        have hx := hle x
        rw [List.count_cons] at hx
        simp only [beq_iff_eq] at hx
        by_cases hxu : x = u
        · subst hxu
          simp only [freq', Function.update_self]
          rw [ite_eq_left rfl] at hx
          omega
        · simp only [freq', Function.update_of_ne hxu]
          rw [ite_eq_right (Ne.symm hxu), add_zero] at hx
          exact hx
      obtain ⟨hcnt, hzero⟩ := ih freq' hle'
      refine ⟨fun x ↦ ?_, hzero⟩
      dsimp only
      rw [List.count_cons, hcnt x]
      simp only [beq_iff_eq, freq']
      by_cases hxu : x = u
      · subst hxu
        rw [Function.update_self, ite_eq_left rfl]
        omega
      · rw [Function.update_of_ne hxu, ite_eq_right (Ne.symm hxu), add_zero]
    · rw [ite_eq_right hu]
      have hle' : ∀ x : Fin n, freq x ≤ rest.count x := by
        intro x
        have hx := hle x
        rw [List.count_cons] at hx
        simp only [beq_iff_eq] at hx
        by_cases hxu : x = u
        · subst hxu; omega
        · rw [ite_eq_right (Ne.symm hxu), add_zero] at hx
          exact hx
      exact ih freq hle'

/-- Two-pointer streaming subtraction of a subsequence `sub` from row `r`: skips one occurrence
of each element in `sub` in order (`main.tex` Section 2, Multigraph Subtraction). -/
def diffRow {n : ℕ} : List (Fin n) → List (Fin n) → List (Fin n)
  | [], _ => []
  | u :: rest, [] => u :: rest
  | u :: rest, h :: t =>
    if u = h then diffRow rest t else u :: diffRow rest (h :: t)

/-- `diffRow` with an empty left list returns `[]`. -/
@[simp]
theorem diffRow_nil_left {n : ℕ} (sub : List (Fin n)) : diffRow [] sub = [] := by rfl

/-- `diffRow` with an empty subsequence leaves `r` unchanged. -/
@[simp]
theorem diffRow_nil_right {n : ℕ} (r : List (Fin n)) : diffRow r [] = r := by
  cases r <;> rfl

/-- `diffRow` on two non-empty lists. -/
@[simp]
theorem diffRow_cons_cons {n : ℕ} (u h : Fin n) (rest t : List (Fin n)) :
    diffRow (u :: rest) (h :: t) =
      if u = h then diffRow rest t else u :: diffRow rest (h :: t) := by rfl

/-- Exact multiplicity conservation for two-pointer streaming subtraction `diffRow` on any
subsequence `sub.Sublist r`. -/
theorem diffRow_count_of_sublist {n : ℕ} {sub r : List (Fin n)} (hsub : sub.Sublist r)
    (x : Fin n) :
    (diffRow r sub).count x = r.count x - sub.count x := by
  induction r generalizing sub with
  | nil =>
    cases hsub
    rfl
  | cons a rest ih =>
    cases sub with
    | nil => simp [diffRow]
    | cons b t =>
      simp only [diffRow]
      by_cases hab : a = b
      · subst hab
        rw [ite_eq_left rfl]
        have ht : t.Sublist rest := by
          cases hsub with
          | cons _ h' => exact (List.Sublist.cons a (List.Sublist.refl t)).trans h'
          | cons_cons _ h' => exact h'
        rw [ih ht]
        simp only [List.count_cons, beq_iff_eq]
        split_ifs <;> omega
      · rw [ite_eq_right hab]
        have hbt : (b :: t).Sublist rest := by
          cases hsub with
          | cons _ h' => exact h'
          | cons_cons _ _ => exact absurd rfl hab
        have hle : (b :: t).count x ≤ rest.count x := sublist_count_le_local hbt x
        rw [List.count_cons, ih hbt]
        conv_rhs => rw [List.count_cons]
        split_ifs <;> omega

/-- Length of `diffRow r sub` equals `r.length - sub.length` whenever `sub.Sublist r`. -/
theorem diffRow_length_of_sublist {n : ℕ} {sub r : List (Fin n)} (hsub : sub.Sublist r) :
    (diffRow r sub).length = r.length - sub.length := by
  rw [list_length_eq_sum_count, list_length_eq_sum_count r, list_length_eq_sum_count sub]
  have hpt : ∀ x : Fin n, (diffRow r sub).count x + sub.count x = r.count x := fun x ↦ by
    have hle := sublist_count_le_local hsub x
    rw [diffRow_count_of_sublist hsub x]
    omega
  have hsum : (∑ x : Fin n, (diffRow r sub).count x) + (∑ x : Fin n, sub.count x) =
      ∑ x : Fin n, r.count x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ hpt x
  omega

/-- Subtracted multigraph `G - H` realized by two-pointer `diffRow` against reordered
subsequences `sub` of `G`. -/
def diffGraph {n : ℕ} (G : AdjArrayGraph n) (sub : Fin n → List (Fin n))
    (hsub : ∀ v : Fin n, (sub v).Sublist (G.row v))
    (hsym : ∀ u v : Fin n, (sub u).count v = (sub v).count u) : AdjArrayGraph n where
  adj v := Array.mk (diffRow (G.row v) (sub v))
  symm u v := by
    change (diffRow (G.row u) (sub u)).count v = (diffRow (G.row v) (sub v)).count u
    rw [diffRow_count_of_sublist (hsub u), diffRow_count_of_sublist (hsub v),
      ← G.mult_eq u v, ← G.mult_eq v u, G.mult_symm u v, hsym u v]

/-- Edge multiplicity in `diffGraph` is exact subtraction `G.mult u v - (sub u).count v`. -/
theorem diffGraph_mult {n : ℕ} (G : AdjArrayGraph n) (sub : Fin n → List (Fin n))
    (hsub : ∀ v : Fin n, (sub v).Sublist (G.row v))
    (hsym : ∀ u v : Fin n, (sub u).count v = (sub v).count u) (u v : Fin n) :
    (diffGraph G sub hsub hsym).mult u v = G.mult u v - (sub u).count v := by
  rw [AdjArrayGraph.mult_eq, AdjArrayGraph.row_eq, G.mult_eq]
  exact diffRow_count_of_sublist (hsub u) v

/-- Row of `diffGraph` at `v` is literally `diffRow (G.row v) (sub v)`. -/
theorem diffGraph_row {n : ℕ} (G : AdjArrayGraph n) (sub : Fin n → List (Fin n))
    (hsub : ∀ v : Fin n, (sub v).Sublist (G.row v))
    (hsym : ∀ u v : Fin n, (sub u).count v = (sub v).count u) (v : Fin n) :
    (diffGraph G sub hsub hsym).row v = diffRow (G.row v) (sub v) := by
  rw [AdjArrayGraph.row_eq]; rfl

/-- Subtracting empty subsequences returns `G` unchanged. -/
theorem diffGraph_nil {n : ℕ} (G : AdjArrayGraph n)
    (hsub : ∀ v : Fin n, ([] : List (Fin n)).Sublist (G.row v))
    (hsym : ∀ u v : Fin n, ([] : List (Fin n)).count v = ([] : List (Fin n)).count u) :
    diffGraph G (fun _ ↦ []) hsub hsym = G := by
  refine AdjArrayGraph.ext (funext fun v ↦ ?_)
  change Array.mk (diffRow (G.row v) []) = G.adj v
  rw [diffRow_nil_right, G.row_eq]

end MultigraphSubtraction

/-! ### 3. Read-Only Word-RAM Subsequence Reordering Machine (`reorderMachine`) -/

section ReorderMachine

/-- Working-memory state of the frequency-table subsequence-reordering machine
(`main.tex` Section 2, Multigraph Subtraction). -/
structure ReorderState (n : ℕ) where
  /-- Input sparse adjacency lists of `H`. -/
  hAdj : Fin n → List (Fin n)
  /-- Output reordered subsequences of `G` computed for vertices `< curV`. -/
  outSub : Fin n → List (Fin n)
  /-- Shared frequency table (automatically reset to zero at the end of each vertex). -/
  freq : Fin n → ℕ
  /-- Current vertex index (`0 ≤ curV ≤ n`; halted when `curV = n`). -/
  curV : ℕ
  /-- Sub-phase within vertex `curV`: `0` load `freq`, `1` read `|A(v)|`, `2` scan `A(v)`,
  `3` store reversed subsequence and advance. -/
  stage : ℕ
  /-- Remaining entries of `hAdj curV` to insert into `freq` during stage `0`. -/
  remLoad : List (Fin n)
  /-- Cached length `|A(curV)|` obtained during stage `1`. -/
  rowLen : ℕ
  /-- Current read cursor in `A(curV)` during stage `2`. -/
  idx : ℕ
  /-- Reversed subsequence accumulated during stage `2`. -/
  revSub : List (Fin n)

/-- Injective serialization of `ReorderState n` into machine words. -/
def encodeReorderState {n : ℕ} (s : ReorderState n) : List ℕ :=
  [s.curV, s.stage, s.rowLen, s.idx] ++
    encodeFinList s.hAdj ++
    encodeFinList s.outSub ++
    encodeFinFun s.freq ++
    encodeList (s.remLoad.map Fin.val) ++
    encodeList (s.revSub.map Fin.val)

/-- `encodeReorderState` is injective. -/
theorem encodeReorderState_injective {n : ℕ} : Function.Injective (@encodeReorderState n) := by
  intro s₁ s₂ h
  simp only [encodeReorderState, List.cons_append, List.nil_append, List.cons.injEq] at h
  obtain ⟨hcur, hst, hlen, hidx, hrest⟩ := h
  simp only [List.append_assoc] at hrest
  obtain ⟨hhAdj, hrest⟩ := encodeFinList_append_inj hrest
  obtain ⟨hout, hrest⟩ := encodeFinList_append_inj hrest
  obtain ⟨hfreq, hrest⟩ := encodeFinFun_append_inj hrest
  obtain ⟨hremMap, hrest⟩ := encodeList_append_inj hrest
  have hrevMap : s₁.revSub.map Fin.val = s₂.revSub.map Fin.val := by
    have h' : encodeList (s₁.revSub.map Fin.val) ++ [] =
        encodeList (s₂.revSub.map Fin.val) ++ [] := by simpa using hrest
    exact (encodeList_append_inj h').1
  have hrem : s₁.remLoad = s₂.remLoad := List.map_injective_iff.mpr Fin.val_injective hremMap
  have hrev : s₁.revSub = s₂.revSub := List.map_injective_iff.mpr Fin.val_injective hrevMap
  cases s₁; cases s₂
  simp only at hcur hst hlen hidx hhAdj hout hfreq hrem hrev
  subst hcur; subst hst; subst hlen; subst hidx; subst hhAdj; subst hout; subst hfreq
  subst hrem; subst hrev
  rfl

/-- Exact word length of `encodeReorderState s`. -/
theorem length_encodeReorderState {n : ℕ} (s : ReorderState n) :
    (encodeReorderState s).length =
      (∑ v : Fin n, (s.hAdj v).length) + (∑ v : Fin n, (s.outSub v).length) +
        3 * n + s.remLoad.length + s.revSub.length + 6 := by
  simp only [encodeReorderState, List.length_append, List.length_cons, List.length_nil,
    length_encodeFinList, length_encodeFinFun, length_encodeList, List.length_map]
  omega

/-- Read-only Word-RAM `StepMachine` implementing `main.tex` Section 2 ("Multigraph Subtraction"):
reorders the adjacency lists of a sparse subgraph `H ⊆ G` into subsequences of `G`'s read-only
adjacency arrays in `O(m + n + |E(H)|)` steps and `O(n + |E(H)|)` words. -/
@[expose]
def reorderMachine (n : ℕ) :
    StepMachine n (Fin n → List (Fin n)) (Fin n → List (Fin n)) where
  State := ReorderState n
  encode := encodeReorderState
  encode_injective := encodeReorderState_injective
  init hAdj :=
    { hAdj := hAdj
      outSub := fun _ ↦ []
      freq := fun _ ↦ 0
      curV := 0
      stage := 0
      remLoad := if h : 0 < n then hAdj ⟨0, h⟩ else []
      rowLen := 0
      idx := 0
      revSub := [] }
  isHalted s := decide (n ≤ s.curV)
  query s :=
    if hv : s.curV < n then
      if s.stage = 1 then .adjLen ⟨s.curV, hv⟩
      else if s.stage = 2 ∧ s.idx < s.rowLen then .adjEntry ⟨s.curV, hv⟩ s.idx
      else .none
    else .none
  transition s ans :=
    if hv : s.curV < n then
      let v : Fin n := ⟨s.curV, hv⟩
      if s.stage = 0 then
        match s.remLoad with
        | [] => ({ s with stage := 1 }, none)
        | u :: rest =>
          ({ s with freq := Function.update s.freq u (s.freq u + 1), remLoad := rest }, none)
      else if s.stage = 1 then
        ({ s with rowLen := ans, idx := 0, revSub := [], stage := 2 }, none)
      else if s.stage = 2 then
        if s.idx < s.rowLen then
          let u : Fin n := ⟨ans % n, Nat.mod_lt ans (Nat.zero_lt_of_lt hv)⟩
          if 0 < s.freq u then
            ({ s with
              freq := Function.update s.freq u (s.freq u - 1),
              idx := s.idx + 1,
              revSub := u :: s.revSub }, none)
          else
            ({ s with idx := s.idx + 1 }, none)
        else
          ({ s with stage := 3 }, none)
      else
        let nextV := s.curV + 1
        ({ s with
          outSub := Function.update s.outSub v s.revSub.reverse,
          curV := nextV,
          stage := 0,
          remLoad := if hnext : nextV < n then s.hAdj ⟨nextV, hnext⟩ else [],
          rowLen := 0,
          idx := 0,
          revSub := [] }, none)
    else (s, none)
  result s := s.outSub

private theorem reorderMachine_stage0_run {n : ℕ} (G : AdjArrayGraph n)
    (hAdj outSub : Fin n → List (Fin n)) (v : Fin n) :
    ∀ (rem : List (Fin n)) (freq : Fin n → ℕ),
      let s0 : ReorderState n :=
        { hAdj := hAdj, outSub := outSub, freq := freq, curV := v.val, stage := 0,
          remLoad := rem, rowLen := 0, idx := 0, revSub := [] }
      (reorderMachine n).run G (rem.length + 1) s0 =
        ({ s0 with
          freq := fun x ↦ freq x + rem.count x,
          stage := 1,
          remLoad := [] }, []) ∧
      ∀ t ≤ rem.length + 1,
        ((reorderMachine n).run G t s0).1.hAdj = hAdj ∧
        ((reorderMachine n).run G t s0).1.outSub = outSub ∧
        ((reorderMachine n).run G t s0).1.remLoad.length ≤ rem.length ∧
        ((reorderMachine n).run G t s0).1.revSub = [] := by
  intro rem
  induction rem with
  | nil =>
    intro freq
    have hnot : (reorderMachine n).isHalted
        { hAdj := hAdj, outSub := outSub, freq := freq, curV := v.val, stage := 0,
          remLoad := [], rowLen := 0, idx := 0, revSub := [] } = false := by
      simp [reorderMachine, Nat.not_le.mpr v.isLt]
    refine ⟨?_, fun t ht ↦ ?_⟩
    · rw [StepMachine.run_succ_of_not_halted _ _ _ hnot]
      simp [reorderMachine, v.isLt]
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
      · exact ⟨rfl, rfl, le_refl _, rfl⟩
      · rw [StepMachine.run_succ_of_not_halted _ _ _ hnot]
        simp [reorderMachine, v.isLt]
  | cons u rest ih =>
    intro freq
    let s0 : ReorderState n :=
      { hAdj := hAdj, outSub := outSub, freq := freq, curV := v.val, stage := 0,
        remLoad := u :: rest, rowLen := 0, idx := 0, revSub := [] }
    have hnot : (reorderMachine n).isHalted s0 = false := by
      simp [reorderMachine, s0, Nat.not_le.mpr v.isLt]
    let freq1 := Function.update freq u (freq u + 1)
    let s1 : ReorderState n := { s0 with freq := freq1, remLoad := rest }
    have hstep : (reorderMachine n).transition s0 (G.answer ((reorderMachine n).query s0)) =
        (s1, none) := by
      simp [reorderMachine, s0, s1, freq1, v.isLt]
    obtain ⟨hrun1, hsp1⟩ := ih freq1
    have hfreqEq : (fun x ↦ freq1 x + rest.count x) = (fun x ↦ freq x + (u :: rest).count x) := by
      funext x
      rw [List.count_cons]
      simp only [beq_iff_eq, freq1]
      by_cases hxu : x = u
      · subst hxu; rw [Function.update_self, ite_eq_left rfl]; omega
      · rw [Function.update_of_ne hxu, ite_eq_right (Ne.symm hxu), add_zero]
    refine ⟨?_, fun t ht ↦ ?_⟩
    · rw [show (u :: rest).length + 1 = (rest.length + 1) + 1 from rfl,
        StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
      dsimp only
      rw [hrun1, hfreqEq]
    · cases t with
      | zero => exact ⟨rfl, rfl, le_refl _, rfl⟩
      | succ t' =>
        rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
        dsimp only
        obtain ⟨h1, h2, h3, h4⟩ := hsp1 t' (by simp only [List.length_cons] at ht; omega)
        exact ⟨h1, h2, le_trans h3 (Nat.le_succ _), h4⟩

private theorem reorderMachine_stage2_run {n : ℕ} (G : AdjArrayGraph n)
    (hAdj outSub : Fin n → List (Fin n)) (v : Fin n) :
    ∀ (rem : ℕ) (idx : ℕ) (freq : Fin n → ℕ) (revSub : List (Fin n)),
      idx + rem = (G.row v).length →
      let s0 : ReorderState n :=
        { hAdj := hAdj, outSub := outSub, freq := freq, curV := v.val, stage := 2,
          remLoad := [], rowLen := (G.row v).length, idx := idx, revSub := revSub }
      let res := reorderRow freq ((G.row v).drop idx)
      (reorderMachine n).run G (rem + 1) s0 =
        ({ s0 with
          freq := res.2,
          stage := 3,
          idx := (G.row v).length,
          revSub := res.1.reverse ++ revSub }, []) ∧
      ∀ t ≤ rem + 1,
        ((reorderMachine n).run G t s0).1.hAdj = hAdj ∧
        ((reorderMachine n).run G t s0).1.outSub = outSub ∧
        ((reorderMachine n).run G t s0).1.remLoad = [] ∧
        ((reorderMachine n).run G t s0).1.revSub.length ≤ revSub.length + res.1.length := by
  intro rem
  induction rem with
  | zero =>
    intro idx freq revSub hlen
    have hidxEq : idx = (G.row v).length := by omega
    subst hidxEq
    let s0 : ReorderState n :=
      { hAdj := hAdj, outSub := outSub, freq := freq, curV := v.val, stage := 2,
        remLoad := [], rowLen := (G.row v).length, idx := (G.row v).length, revSub := revSub }
    have hnot : (reorderMachine n).isHalted s0 = false := by
      simp [reorderMachine, s0, Nat.not_le.mpr v.isLt]
    have hdrop : (G.row v).drop (G.row v).length = [] := List.drop_length
    refine ⟨?_, fun t ht ↦ ?_⟩
    · rw [StepMachine.run_succ_of_not_halted _ _ _ hnot]
      simp [reorderMachine, s0, hdrop, v.isLt]
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
      · exact ⟨rfl, rfl, rfl, Nat.le_add_right _ _⟩
      · rw [StepMachine.run_succ_of_not_halted _ _ _ hnot]
        simp [reorderMachine, s0, hdrop, v.isLt]
  | succ rem ih =>
    intro idx freq revSub hlen
    have hlt : idx < (G.row v).length := by omega
    let s0 : ReorderState n :=
      { hAdj := hAdj, outSub := outSub, freq := freq, curV := v.val, stage := 2,
        remLoad := [], rowLen := (G.row v).length, idx := idx, revSub := revSub }
    have hnot : (reorderMachine n).isHalted s0 = false := by
      simp [reorderMachine, s0, Nat.not_le.mpr v.isLt]
    let u : Fin n := (G.row v)[idx]'hlt
    have hdrop : (G.row v).drop idx = u :: (G.row v).drop (idx + 1) :=
      List.drop_eq_getElem_cons hlt
    have hq : (reorderMachine n).query s0 = .adjEntry v idx := by
      simp [reorderMachine, s0, v.isLt, hlt]
    have hans : G.answer ((reorderMachine n).query s0) = u.val := by
      rw [hq, G.answer_adjEntry_of_lt v hlt]
    have huMod : (⟨u.val % n, Nat.mod_lt u.val (Nat.zero_lt_of_lt v.isLt)⟩ : Fin n) = u := by
      exact Fin.ext (Nat.mod_eq_of_lt u.isLt)
    by_cases hpos : 0 < freq u
    · let freq1 := Function.update freq u (freq u - 1)
      let s1 : ReorderState n := { s0 with freq := freq1, idx := idx + 1, revSub := u :: revSub }
      have hstep : (reorderMachine n).transition s0 (G.answer ((reorderMachine n).query s0)) =
          (s1, none) := by
        rw [hans]
        simp [reorderMachine, s0, s1, freq1, v.isLt, hlt, huMod, hpos]
      obtain ⟨hrun1, hsp1⟩ := ih (idx + 1) freq1 (u :: revSub) (by omega)
      have hres : reorderRow freq ((G.row v).drop idx) =
          (u :: (reorderRow freq1 ((G.row v).drop (idx + 1))).1,
            (reorderRow freq1 ((G.row v).drop (idx + 1))).2) := by
        rw [hdrop, reorderRow_cons, ite_eq_left hpos]
      refine ⟨?_, fun t ht ↦ ?_⟩
      · rw [show rem + 1 + 1 = (rem + 1) + 1 from rfl,
          StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
        dsimp only
        rw [hrun1, hres]
        simp
      · cases t with
        | zero =>
          exact ⟨rfl, rfl, rfl, Nat.le_add_right _ _⟩
        | succ t' =>
          rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
          dsimp only
          obtain ⟨h1, h2, h3, h4⟩ := hsp1 t' (by omega)
          refine ⟨h1, h2, h3, ?_⟩
          have h4' : ((reorderMachine n).run G t' s1).1.revSub.length ≤
              (u :: revSub).length + (reorderRow freq1 ((G.row v).drop (idx + 1))).1.length := h4
          have hlenRes : (reorderRow freq ((G.row v).drop idx)).1.length =
              (reorderRow freq1 ((G.row v).drop (idx + 1))).1.length + 1 := by
            rw [hres]; rfl
          rw [List.length_cons] at h4'
          change ((reorderMachine n).run G t' s1).1.revSub.length ≤
            revSub.length + (reorderRow freq ((G.row v).drop idx)).1.length
          omega
    · let s1 : ReorderState n := { s0 with idx := idx + 1 }
      have hstep : (reorderMachine n).transition s0 (G.answer ((reorderMachine n).query s0)) =
          (s1, none) := by
        rw [hans]
        simp [reorderMachine, s0, s1, v.isLt, hlt, huMod, hpos]
      obtain ⟨hrun1, hsp1⟩ := ih (idx + 1) freq revSub (by omega)
      have hres : reorderRow freq ((G.row v).drop idx) =
          reorderRow freq ((G.row v).drop (idx + 1)) := by
        rw [hdrop, reorderRow_cons, ite_eq_right hpos]
      refine ⟨?_, fun t ht ↦ ?_⟩
      · rw [show rem + 1 + 1 = (rem + 1) + 1 from rfl,
          StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
        dsimp only
        rw [hrun1, hres]
      · cases t with
        | zero =>
          exact ⟨rfl, rfl, rfl, Nat.le_add_right _ _⟩
        | succ t' =>
          rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
          dsimp only
          obtain ⟨h1, h2, h3, h4⟩ := hsp1 t' (by omega)
          rw [hres]
          exact ⟨h1, h2, h3, h4⟩

/-- **Multigraph Subtraction Reordering Theorem (`main.tex` Section 2)**: given any sparse
subgraph `H ⊆ G` represented by unsorted adjacency lists `hAdj : Fin n → List (Fin n)` with
`∑ v, (hAdj v).length ≤ B`, `reorderMachine n` halts in at most `B + 2 * G.numEdges + 4 * n`
steps using at most `4 * B + 3 * n + 6` words of working memory, emitting no output, and
returning reordered subsequences `outSub` of `G` with the exact multiplicities of `H`. -/
theorem reorderMachine_executesWithin {n : ℕ} (G : AdjArrayGraph n)
    (hAdj : Fin n → List (Fin n)) (B : ℕ)
    (hle : ∀ v u : Fin n, (hAdj v).count u ≤ G.mult v u)
    (hB : ∑ v : Fin n, (hAdj v).length ≤ B) :
    ∃ sf : ReorderState n,
      (reorderMachine n).ExecutesWithin G hAdj
        (B + 2 * G.numEdges + 4 * n) (4 * B + 3 * n + 6) sf [] ∧
      (∀ v : Fin n, ((reorderMachine n).result sf v).Sublist (G.row v)) ∧
      (∀ v u : Fin n, ((reorderMachine n).result sf v).count u = (hAdj v).count u) := by
  let targetOut : Fin n → List (Fin n) :=
    fun v ↦ (reorderRow (fun u ↦ (hAdj v).count u) (G.row v)).1
  have htarget_sub : ∀ v : Fin n, (targetOut v).Sublist (G.row v) :=
    fun v ↦ reorderRow_sublist _ _
  have hle' : ∀ v x : Fin n, (hAdj v).count x ≤ (G.row v).count x := fun v x ↦ by
    rw [← G.mult_eq]; exact hle v x
  have htarget_cnt : ∀ v u : Fin n, (targetOut v).count u = (hAdj v).count u := fun v u ↦
    (reorderRow_spec (fun x ↦ (hAdj v).count x) (G.row v) (hle' v)).1 u
  have htarget_len : ∀ v : Fin n, (targetOut v).length = (hAdj v).length := fun v ↦ by
    rw [list_length_eq_sum_count, list_length_eq_sum_count (hAdj v)]
    exact Finset.sum_congr rfl fun u _ ↦ htarget_cnt v u
  have htarget_zero : ∀ v u : Fin n, (reorderRow (fun x ↦ (hAdj v).count x) (G.row v)).2 u = 0 :=
    fun v u ↦ (reorderRow_spec (fun x ↦ (hAdj v).count x) (G.row v) (hle' v)).2 u
  -- Prove by induction on `k ≤ n` that from `curV = 0`, after `Tk` steps we reach `curV = k`.
  have hprefix : ∀ k : ℕ, k ≤ n →
      let outK : Fin n → List (Fin n) := fun v ↦ if v.val < k then targetOut v else []
      let sK : ReorderState n :=
        { hAdj := hAdj, outSub := outK, freq := fun _ ↦ 0, curV := k, stage := 0,
          remLoad := if hk : k < n then hAdj ⟨k, hk⟩ else [],
          rowLen := 0, idx := 0, revSub := [] }
      let Tk : ℕ := ∑ v : Fin n, if v.val < k then (hAdj v).length + (G.row v).length + 4 else 0
      (reorderMachine n).run G Tk ((reorderMachine n).init hAdj) = (sK, []) ∧
      ∀ t ≤ Tk,
        (reorderMachine n).wordSize
          ((reorderMachine n).run G t ((reorderMachine n).init hAdj)).1 ≤
        4 * B + 3 * n + 6 := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨?_, fun t ht ↦ ?_⟩
      · simp [reorderMachine, StepMachine.run_zero]
      · have ht0 : t = 0 := by
          have : (∑ v : Fin n,
              if v.val < 0 then (hAdj v).length + (G.row v).length + 4 else 0) = 0 := by
            simp
          omega
        subst ht0
        rw [StepMachine.run_zero]
        let sInit : ReorderState n := (reorderMachine n).init hAdj
        change (encodeReorderState sInit).length ≤ 4 * B + 3 * n + 6
        rw [length_encodeReorderState sInit]
        have hremLe : sInit.remLoad.length ≤ B := by
          simp only [sInit, reorderMachine]
          split_ifs with h0
          · exact le_trans (Finset.single_le_sum (f := fun v ↦ (hAdj v).length)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, h0⟩ : Fin n))) hB
          · exact Nat.zero_le B
        have hout0 : (∑ v : Fin n, (sInit.outSub v).length) = 0 := by
          simp [sInit, reorderMachine]
        have hrev0 : sInit.revSub.length = 0 := by rfl
        have hhAdj0 : (∑ v : Fin n, (sInit.hAdj v).length) ≤ B := hB
        omega
    | succ k ih =>
      intro hk
      have hkn : k < n := Nat.lt_of_succ_le hk
      let v : Fin n := ⟨k, hkn⟩
      obtain ⟨hrunK, hspK⟩ := ih (Nat.le_of_lt hkn)
      let outK : Fin n → List (Fin n) := fun w ↦ if w.val < k then targetOut w else []
      let sK : ReorderState n :=
        { hAdj := hAdj, outSub := outK, freq := fun _ ↦ 0, curV := k, stage := 0,
          remLoad := hAdj v, rowLen := 0, idx := 0, revSub := [] }
      have hsK_eq : (if h : k < n then hAdj ⟨k, h⟩ else []) = hAdj v := by rw [dite_eq_left hkn]
      -- Step through stages 0, 1, 2, 3 for vertex `v`
      have hsumOutK : ∑ w : Fin n, (outK w).length ≤ B := by
        calc
          ∑ w : Fin n, (outK w).length
              ≤ ∑ w : Fin n, (hAdj w).length := by
                refine Finset.sum_le_sum fun w _ ↦ ?_
                simp only [outK]
                split_ifs
                · rw [htarget_len w]
                · exact Nat.zero_le _
          _ ≤ B := hB
      have hlenV_le : (hAdj v).length ≤ B :=
        le_trans (Finset.single_le_sum (f := fun w ↦ (hAdj w).length)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)) hB
      -- Stage 0: `(hAdj v).length + 1` steps
      obtain ⟨hst0, hsp0⟩ := reorderMachine_stage0_run G hAdj outK v (hAdj v) (fun _ ↦ 0)
      let s1 : ReorderState n :=
        { hAdj := hAdj, outSub := outK, freq := fun x ↦ (hAdj v).count x, curV := v.val,
          stage := 1, remLoad := [], rowLen := 0, idx := 0, revSub := [] }
      have hst0' : (reorderMachine n).run G ((hAdj v).length + 1) sK = (s1, []) := by
        have hfreq : (fun x ↦ (0 : ℕ) + (hAdj v).count x) = fun x ↦ (hAdj v).count x :=
          funext fun x ↦ Nat.zero_add _
        change (reorderMachine n).run G ((hAdj v).length + 1)
          { hAdj := hAdj, outSub := outK, freq := fun _ ↦ 0, curV := v.val, stage := 0,
            remLoad := hAdj v, rowLen := 0, idx := 0, revSub := [] } = (s1, [])
        rw [hst0]
        exact Prod.ext (congrArg (fun f ↦ { s1 with freq := f }) hfreq) rfl
      -- Stage 1: `1` step
      let s2 : ReorderState n :=
        { s1 with rowLen := (G.row v).length, idx := 0, revSub := [], stage := 2 }
      have hst1 : (reorderMachine n).run G 1 s1 = (s2, []) := by
        have hnot1 : (reorderMachine n).isHalted s1 = false := by
          simp [reorderMachine, s1, Nat.not_le.mpr v.isLt]
        rw [StepMachine.run_succ_of_not_halted _ _ _ hnot1]
        simp [reorderMachine, s1, s2, v.isLt]
      -- Stage 2: `(G.row v).length + 1` steps
      obtain ⟨hst2, hsp2⟩ := reorderMachine_stage2_run G hAdj outK v (G.row v).length 0
        (fun x ↦ (hAdj v).count x) [] (by omega)
      let s3 : ReorderState n :=
        { s2 with
          freq := fun _ ↦ 0,
          stage := 3,
          idx := (G.row v).length,
          revSub := (targetOut v).reverse }
      have hst2' : (reorderMachine n).run G ((G.row v).length + 1) s2 = (s3, []) := by
        have hfreqZero : (reorderRow (fun x ↦ (hAdj v).count x) (G.row v)).2 = fun _ ↦ 0 :=
          funext (htarget_zero v)
        rw [List.drop_zero, List.append_nil, hfreqZero] at hst2
        exact hst2
      -- Stage 3: `1` step
      let outK1 : Fin n → List (Fin n) := fun w ↦ if w.val < k + 1 then targetOut w else []
      have houtUpd : Function.update outK v (targetOut v) = outK1 := by
        funext w
        by_cases hwv : w = v
        · subst hwv
          rw [Function.update_self]
          simp [outK1, v]
        · rw [Function.update_of_ne hwv]
          have hne : w.val ≠ k := fun h ↦ hwv (Fin.ext h)
          simp only [outK, outK1]
          by_cases hlt : w.val < k
          · rw [ite_eq_left hlt, ite_eq_left (Nat.lt_succ_of_lt hlt)]
          · rw [ite_eq_right hlt, ite_eq_right (by omega)]
      let sK1 : ReorderState n :=
        { hAdj := hAdj, outSub := outK1, freq := fun _ ↦ 0, curV := k + 1, stage := 0,
          remLoad := if hk1 : k + 1 < n then hAdj ⟨k + 1, hk1⟩ else [],
          rowLen := 0, idx := 0, revSub := [] }
      have hst3 : (reorderMachine n).run G 1 s3 = (sK1, []) := by
        have hnot3 : (reorderMachine n).isHalted s3 = false := by
          simp [reorderMachine, s3, s2, s1, Nat.not_le.mpr v.isLt]
        rw [StepMachine.run_succ_of_not_halted _ _ _ hnot3]
        have htr3 : (reorderMachine n).transition s3 (G.answer ((reorderMachine n).query s3)) =
            (sK1, none) := by
          have hvlt : s3.curV < n := v.isLt
          simp [reorderMachine, s3, s2, s1, sK1, v, houtUpd, hvlt]
        rw [htr3]; exact StepMachine.run_zero (reorderMachine n) G sK1
      -- Time sum identity
      let Tk : ℕ := ∑ w : Fin n, if w.val < k then (hAdj w).length + (G.row w).length + 4 else 0
      let Tk1 : ℕ :=
        ∑ w : Fin n, if w.val < k + 1 then (hAdj w).length + (G.row w).length + 4 else 0
      have hTk1 : Tk1 = Tk + ((hAdj v).length + 1) + 1 + ((G.row v).length + 1) + 1 := by
        have hdiff : Tk1 = Tk + ((hAdj v).length + (G.row v).length + 4) := by
          have hpt : ∀ w : Fin n,
              (if w.val < k + 1 then (hAdj w).length + (G.row w).length + 4 else 0) =
                (if w.val < k then (hAdj w).length + (G.row w).length + 4 else 0) +
                (if w = v then (hAdj v).length + (G.row v).length + 4 else 0) := by
            intro w
            by_cases hwv : w = v
            · subst hwv
              simp only [v, Nat.lt_succ_self, ↓reduceIte, lt_irrefl, zero_add]
            · have hne : w.val ≠ k := fun h ↦ hwv (Fin.ext h)
              rw [ite_eq_right hwv, add_zero]
              by_cases hlt : w.val < k
              · rw [ite_eq_left (Nat.lt_succ_of_lt hlt), ite_eq_left hlt]
              · rw [ite_eq_right (by omega), ite_eq_right hlt]
          simp only [Tk1, Tk]
          rw [Finset.sum_congr rfl fun w _ ↦ hpt w, Finset.sum_add_distrib]
          simp
        omega
      have hrunK' : (reorderMachine n).run G Tk ((reorderMachine n).init hAdj) = (sK, []) := by
        simpa [sK, hsK_eq] using hrunK
      refine ⟨?_, fun t ht ↦ ?_⟩
      · change (reorderMachine n).run G Tk1 ((reorderMachine n).init hAdj) = (sK1, [])
        have hr1 : (reorderMachine n).run G (Tk + ((hAdj v).length + 1))
            ((reorderMachine n).init hAdj) = (s1, []) := by
          rw [StepMachine.run_add, hrunK', hst0']; rfl
        have hr2 : (reorderMachine n).run G (Tk + ((hAdj v).length + 1) + 1)
            ((reorderMachine n).init hAdj) = (s2, []) := by
          rw [StepMachine.run_add, hr1, hst1]; rfl
        have hr3 : (reorderMachine n).run G
            (Tk + ((hAdj v).length + 1) + 1 + ((G.row v).length + 1))
            ((reorderMachine n).init hAdj) = (s3, []) := by
          rw [StepMachine.run_add, hr2, hst2']; rfl
        rw [hTk1, StepMachine.run_add, hr3, hst3]; rfl
      · -- Space bound at step `t ≤ Tk1` across the 5 sub-intervals
        have hwordBound : ∀ st : ReorderState n,
            st.hAdj = hAdj → (∑ w : Fin n, (st.outSub w).length) ≤ B →
            st.remLoad.length ≤ B → st.revSub.length ≤ B →
            (reorderMachine n).wordSize st ≤ 4 * B + 3 * n + 6 := by
          intro st h1 h2 h3 h4
          change (encodeReorderState st).length ≤ 4 * B + 3 * n + 6
          rw [length_encodeReorderState, h1]
          omega
        by_cases h1 : t ≤ Tk
        · exact hspK t h1
        · by_cases h2 : t ≤ Tk + ((hAdj v).length + 1)
          · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show Tk ≤ t by omega)
            simp only [StepMachine.run_add, hrunK']
            obtain ⟨ha, ho, hrl, hrv⟩ := hsp0 d (by omega)
            exact hwordBound _ ha (by rw [ho]; exact hsumOutK) (le_trans hrl hlenV_le)
              (by rw [hrv]; exact Nat.zero_le B)
          · by_cases h3 : t ≤ Tk + ((hAdj v).length + 1) + 1
            · have htEq : t = Tk + ((hAdj v).length + 1) + 1 := by omega
              have hr2 : (reorderMachine n).run G (Tk + ((hAdj v).length + 1) + 1)
                  ((reorderMachine n).init hAdj) = (s2, []) := by
                rw [StepMachine.run_add, StepMachine.run_add, hrunK', hst0', hst1]; rfl
              rw [htEq, hr2]
              exact hwordBound s2 rfl hsumOutK (Nat.zero_le B) (Nat.zero_le B)
            · by_cases h4 : t ≤ Tk + ((hAdj v).length + 1) + 1 + ((G.row v).length + 1)
              · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le
                  (show Tk + ((hAdj v).length + 1) + 1 ≤ t by omega)
                have hr2 : (reorderMachine n).run G (Tk + ((hAdj v).length + 1) + 1)
                    ((reorderMachine n).init hAdj) = (s2, []) := by
                  rw [StepMachine.run_add, StepMachine.run_add, hrunK', hst0', hst1]; rfl
                rw [StepMachine.run_add, hr2]
                obtain ⟨ha, ho, hrl, hrv⟩ := hsp2 d (by omega)
                have htarget_len_le : (targetOut v).length ≤ B := by
                  rw [htarget_len v]; exact hlenV_le
                exact hwordBound _ ha (by rw [ho]; exact hsumOutK)
                  (by rw [hrl]; exact Nat.zero_le B)
                  (by
                    have hrv' : ((reorderMachine n).run G d s2).1.revSub.length ≤
                        (targetOut v).length := by
                      simpa [targetOut] using hrv
                    exact le_trans hrv' htarget_len_le)
              · have htEq : t = Tk1 := by omega
                have hr1 : (reorderMachine n).run G (Tk + ((hAdj v).length + 1))
                    ((reorderMachine n).init hAdj) = (s1, []) := by
                  rw [StepMachine.run_add, hrunK', hst0']; rfl
                have hr2 : (reorderMachine n).run G (Tk + ((hAdj v).length + 1) + 1)
                    ((reorderMachine n).init hAdj) = (s2, []) := by
                  rw [StepMachine.run_add, hr1, hst1]; rfl
                have hr3 : (reorderMachine n).run G
                    (Tk + ((hAdj v).length + 1) + 1 + ((G.row v).length + 1))
                    ((reorderMachine n).init hAdj) = (s3, []) := by
                  rw [StepMachine.run_add, hr2, hst2']; rfl
                have hr4 : (reorderMachine n).run G Tk1 ((reorderMachine n).init hAdj) =
                    (sK1, []) := by
                  rw [hTk1, StepMachine.run_add, hr3, hst3]; rfl
                rw [htEq, hr4]
                have hsumOutK1 : ∑ w : Fin n, (outK1 w).length ≤ B := by
                  calc
                    ∑ w : Fin n, (outK1 w).length ≤ ∑ w : Fin n, (hAdj w).length := by
                      refine Finset.sum_le_sum fun w _ ↦ ?_
                      simp only [outK1]; split_ifs
                      · rw [htarget_len w]
                      · exact Nat.zero_le _
                    _ ≤ B := hB
                have hremK1 : sK1.remLoad.length ≤ B := by
                  simp only [sK1]
                  split_ifs with hk1
                  · exact le_trans (Finset.single_le_sum (f := fun w ↦ (hAdj w).length)
                      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨k + 1, hk1⟩ : Fin n))) hB
                  · exact Nat.zero_le B
                exact hwordBound sK1 rfl hsumOutK1 hremK1 (Nat.zero_le B)
  obtain ⟨hrunN, hspN⟩ := hprefix n (le_refl n)
  let outN : Fin n → List (Fin n) := fun v ↦ if v.val < n then targetOut v else []
  let sf : ReorderState n :=
    { hAdj := hAdj, outSub := outN, freq := fun _ ↦ 0, curV := n, stage := 0,
      remLoad := if hn : n < n then hAdj ⟨n, hn⟩ else [], rowLen := 0, idx := 0, revSub := [] }
  let Tn : ℕ := ∑ v : Fin n, if v.val < n then (hAdj v).length + (G.row v).length + 4 else 0
  have hTn_le : Tn ≤ B + 2 * G.numEdges + 4 * n := by
    have hTn_eq :
        Tn = (∑ v : Fin n, (hAdj v).length) + (∑ v : Fin n, (G.row v).length) + 4 * n := by
      simp only [Tn, Fin.isLt, ↓reduceIte, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    have hrow := G.sum_length_row_le_two_mul_numEdges
    omega
  have hexecTn : (reorderMachine n).ExecutesWithin G hAdj Tn (4 * B + 3 * n + 6) sf [] :=
    StepMachine.ExecutesWithin.mk hrunN (by simp [reorderMachine, sf]) hspN
  refine ⟨sf, hexecTn.mono hTn_le (le_refl _), fun v ↦ ?_, fun v u ↦ ?_⟩
  · change (outN v).Sublist (G.row v)
    simp only [outN, v.isLt, ↓reduceIte]
    exact htarget_sub v
  · change (outN v).count u = (hAdj v).count u
    simp only [outN, v.isLt, ↓reduceIte]
    exact htarget_cnt v u

end ReorderMachine

/-! ### 4. Sparse Edge Lists, Walk-Degree Parity, and Acyclic Forest Certificates -/

section ForestEdgeLists

/-- Adjacency list of vertex `v` built from an undirected edge list `edges` (non-loop edges
appear once in each endpoint's list; self-loops `(v, v)` appear once in `v`'s list). -/
def edgesToAdj {n : ℕ} (edges : List (Fin n × Fin n)) (v : Fin n) : List (Fin n) :=
  edges.flatMap fun e ↦
    if e.1 = v then [e.2]
    else if e.2 = v then [e.1]
    else []

/-- `edgesToAdj` on the empty edge list is empty at every vertex. -/
@[simp]
theorem edgesToAdj_nil {n : ℕ} (v : Fin n) :
    edgesToAdj ([] : List (Fin n × Fin n)) v = [] := by rfl

/-- `edgesToAdj` on a cons edge `(a, b) :: rest`. -/
@[simp]
theorem edgesToAdj_cons {n : ℕ} (a b : Fin n) (rest : List (Fin n × Fin n)) (v : Fin n) :
    edgesToAdj ((a, b) :: rest) v =
      (if a = v then [b] else if b = v then [a] else []) ++ edgesToAdj rest v := by rfl

/-- Exact multiplicity identity: `(edgesToAdj edges u).count v = edgeCount edges u v`. -/
theorem edgesToAdj_count {n : ℕ} (edges : List (Fin n × Fin n)) (u v : Fin n) :
    (edgesToAdj edges u).count v = edgeCount edges u v := by
  induction edges with
  | nil => simp [edgesToAdj]
  | cons e rest ih =>
    simp only [edgesToAdj, List.flatMap_cons, List.count_append, edgeCount_cons] at ih ⊢
    rw [ih]
    rcases e with ⟨a, b⟩
    dsimp only
    by_cases hau : a = u
    · subst hau
      rw [ite_eq_left rfl, List.count_cons, List.count_nil, zero_add]
      simp only [beq_iff_eq]
      by_cases hbv : b = v
      · subst hbv; rw [ite_eq_left rfl, ite_eq_left rfl]; omega
      · rw [ite_eq_right hbv]
        have hne : s(a, b) ≠ s(a, v) := by
          intro h
          rcases Sym2.eq_iff.mp h with ⟨_, h1⟩ | ⟨h1, h2⟩
          · exact hbv h1
          · exact hbv (h2.trans h1)
        rw [ite_eq_right hne]; omega
    · rw [ite_eq_right hau]
      by_cases hbu : b = u
      · subst hbu
        rw [ite_eq_left rfl, List.count_cons, List.count_nil, zero_add]
        simp only [beq_iff_eq]
        by_cases hav : a = v
        · subst hav
          rw [ite_eq_left rfl, ite_eq_left (Sym2.eq_swap)]
          omega
        · rw [ite_eq_right hav]
          have hne : s(a, b) ≠ s(b, v) := by
            intro h
            rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
            · exact hau h1
            · exact hav h1
          rw [ite_eq_right hne]; omega
      · rw [ite_eq_right hbu, List.count_nil, zero_add]
        have hne : s(a, b) ≠ s(u, v) := by
          intro h
          rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hau h1
          · exact hbu h2
        rw [ite_eq_right hne]; omega

/-- Total adjacency-list length of `edgesToAdj edges` is at most `2 * edges.length`. -/
theorem sum_length_edgesToAdj_le {n : ℕ} (edges : List (Fin n × Fin n)) :
    ∑ v : Fin n, (edgesToAdj edges v).length ≤ 2 * edges.length := by
  induction edges with
  | nil => simp [edgesToAdj]
  | cons e rest ih =>
    have hstep : ∀ v : Fin n,
        (edgesToAdj (e :: rest) v).length =
          (if e.1 = v then 1 else if e.2 = v then 1 else 0) + (edgesToAdj rest v).length := by
      intro v
      simp only [edgesToAdj, List.flatMap_cons, List.length_append]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun v _ ↦ hstep v, Finset.sum_add_distrib, List.length_cons]
    have h2 : (∑ v : Fin n, if e.1 = v then (1 : ℕ) else if e.2 = v then 1 else 0) ≤ 2 := by
      calc
        (∑ v : Fin n, if e.1 = v then (1 : ℕ) else if e.2 = v then 1 else 0)
            ≤ ∑ v : Fin n, ((if e.1 = v then (1 : ℕ) else 0) + (if e.2 = v then 1 else 0)) := by
              refine Finset.sum_le_sum fun v _ ↦ ?_
              split_ifs <;> omega
        _ = 2 := by rw [Finset.sum_add_distrib]; simp
    omega

/-- Construct an `AdjArrayGraph n` directly from an undirected edge list `edges`. -/
def edgesToAdjArray {n : ℕ} (edges : List (Fin n × Fin n)) : AdjArrayGraph n where
  adj v := Array.mk (edgesToAdj edges v)
  symm u v := by
    change (edgesToAdj edges u).count v = (edgesToAdj edges v).count u
    rw [edgesToAdj_count, edgesToAdj_count, edgeCount_symm]

/-- Row list of `edgesToAdjArray edges` at `v` equals `edgesToAdj edges v`. -/
theorem edgesToAdjArray_row {n : ℕ} (edges : List (Fin n × Fin n)) (v : Fin n) :
    (edgesToAdjArray edges).row v = edgesToAdj edges v := by
  rw [AdjArrayGraph.row_eq]
  rfl

/-- Edge multiplicity in `edgesToAdjArray edges` equals `edgeCount edges`. -/
theorem edgesToAdjArray_mult {n : ℕ} (edges : List (Fin n × Fin n)) (u v : Fin n) :
    (edgesToAdjArray edges).mult u v = edgeCount edges u v := by
  rw [AdjArrayGraph.mult_eq, AdjArrayGraph.row_eq]
  exact edgesToAdj_count edges u v

/-- Degree of vertex `v` in an edge list `edges` (counting non-loops once and loops twice). -/
def edgeListDegree {n : ℕ} (edges : List (Fin n × Fin n)) (v : Fin n) : ℕ :=
  (∑ u : Fin n, edgeCount edges v u) + edgeCount edges v v

/-- Expansion of `edgeListDegree edges v` as sum of incident multiplicities plus self-loops. -/
theorem edgeListDegree_eq_sum_add_self {n : ℕ} (edges : List (Fin n × Fin n)) (v : Fin n) :
    edgeListDegree edges v = (∑ u : Fin n, edgeCount edges v u) + edgeCount edges v v := by rfl

/-- Empty edge list has degree `0` at every vertex. -/
@[simp]
theorem edgeListDegree_nil {n : ℕ} (v : Fin n) :
    edgeListDegree ([] : List (Fin n × Fin n)) v = 0 := by
  simp [edgeListDegree]

/-- `edgeListDegree` is additive under list concatenation. -/
@[simp]
theorem edgeListDegree_append {n : ℕ} (l₁ l₂ : List (Fin n × Fin n)) (v : Fin n) :
    edgeListDegree (l₁ ++ l₂) v = edgeListDegree l₁ v + edgeListDegree l₂ v := by
  simp only [edgeListDegree, edgeCount_append, Finset.sum_add_distrib]
  omega

/-- Adding a single edge `(a, b)` increases `edgeListDegree` at `v` by
`(if a = v then 1 else 0) + (if b = v then 1 else 0)` (hence by `2` for a loop at `v`). -/
@[simp]
theorem edgeListDegree_cons {n : ℕ} (a b : Fin n) (l : List (Fin n × Fin n)) (v : Fin n) :
    edgeListDegree ((a, b) :: l) v =
      edgeListDegree l v + (if a = v then 1 else 0) + (if b = v then 1 else 0) := by
  simp only [edgeListDegree, edgeCount_cons, Finset.sum_add_distrib]
  have hcontrib :
      (∑ u : Fin n, if s(a, b) = s(v, u) then (1 : ℕ) else 0) +
        (if s(a, b) = s(v, v) then 1 else 0) =
      (if a = v then 1 else 0) + (if b = v then 1 else 0) := by
    by_cases hab : a = b
    · subst hab
      have h1 : ∀ u : Fin n, (if s(a, a) = s(v, u) then (1 : ℕ) else 0) =
          if a = v ∧ a = u then 1 else 0 := by
        intro u
        by_cases h : s(a, a) = s(v, u)
        · rw [ite_eq_left h]
          rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [ite_eq_left ⟨h1, h2⟩]
          · rw [ite_eq_left ⟨h2, h1⟩]
        · rw [ite_eq_right h, ite_eq_right]
          rintro ⟨rfl, rfl⟩; exact h rfl
      rw [Finset.sum_congr rfl fun u _ ↦ h1 u]
      by_cases hav : a = v
      · subst hav
        have hsum : (∑ u : Fin n, if a = a ∧ a = u then (1 : ℕ) else 0) = 1 := by simp
        rw [hsum, ite_eq_left rfl, ite_eq_left rfl]
      · have hsum : (∑ u : Fin n, if a = v ∧ a = u then (1 : ℕ) else 0) = 0 := by simp [hav]
        have hne : s(a, a) ≠ s(v, v) := by
          intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact hav h1
        rw [hsum, ite_eq_right hne, ite_eq_right hav]
    · have hloop : s(a, b) ≠ s(v, v) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;> exact hab h2.symm
      rw [ite_eq_right hloop, add_zero]
      by_cases hav : a = v
      · subst hav
        have hbv : b ≠ a := Ne.symm hab
        rw [ite_eq_left rfl, ite_eq_right hbv, add_zero]
        have h1 : ∀ u : Fin n, (if s(a, b) = s(a, u) then (1 : ℕ) else 0) =
            if b = u then 1 else 0 := by
          intro u
          by_cases hbu : b = u
          · subst hbu; rw [ite_eq_left rfl, ite_eq_left rfl]
          · rw [ite_eq_right hbu, ite_eq_right]
            intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩
            · exact hbu h2
            · exact hab h2.symm
        rw [Finset.sum_congr rfl fun u _ ↦ h1 u]; simp
      · rw [ite_eq_right hav, zero_add]
        by_cases hbv : b = v
        · subst hbv
          rw [ite_eq_left rfl]
          have h1 : ∀ u : Fin n, (if s(a, b) = s(b, u) then (1 : ℕ) else 0) =
              if a = u then 1 else 0 := by
            intro u
            by_cases hau : a = u
            · subst hau; rw [ite_eq_left Sym2.eq_swap, ite_eq_left rfl]
            · rw [ite_eq_right hau, ite_eq_right]
              intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hab h1
              · exact hau h1
          rw [Finset.sum_congr rfl fun u _ ↦ h1 u]; simp
        · rw [ite_eq_right hbv]
          have h1 : ∀ u : Fin n, (if s(a, b) = s(v, u) then (1 : ℕ) else 0) = 0 := by
            intro u
            rw [ite_eq_right]
            intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hav h1
            · exact hbv h2
          rw [Finset.sum_congr rfl fun u _ ↦ h1 u]; simp
  omega

/-- Degree of `edgesToAdjArray edges` matches `edgeListDegree edges`. -/
theorem edgesToAdjArray_degree {n : ℕ} (edges : List (Fin n × Fin n)) (v : Fin n) :
    (edgesToAdjArray edges).degree v = edgeListDegree edges v := by
  rw [AdjArrayGraph.degree_eq_sum_mult_add_self, edgeListDegree]
  simp only [edgesToAdjArray_mult]

/-- Parity of `edgeListDegree` along any valid walk from `u` to `w`: every interior vertex has
even degree, while `u` and `w` each flip parity by `1` (canceling when `u = w`). -/
theorem IsValidWalk.edgeListDegree_mod_two {n : ℕ} {l : List (Fin n × Fin n)} {u w : Fin n}
    (h : IsValidWalk l u w) (v : Fin n) :
    edgeListDegree l v % 2 = ((if u = v then 1 else 0) + (if w = v then 1 else 0)) % 2 := by
  induction h with
  | nil u =>
    rw [edgeListDegree_nil]
    split_ifs <;> omega
  | @cons a b w rest _ ih =>
    rw [edgeListDegree_cons]
    split_ifs at ih ⊢ <;> omega

/-- Every closed valid walk (`IsValidWalk l u u`) has even `edgeListDegree` at every vertex. -/
theorem IsValidWalk.even_edgeListDegree {n : ℕ} {l : List (Fin n × Fin n)} {u : Fin n}
    (h : IsValidWalk l u u) (v : Fin n) : Even (edgeListDegree l v) := by
  rw [Nat.even_iff, h.edgeListDegree_mod_two v]
  split_ifs <;> omega

/-- A list of undirected edges `F : List (Fin n × Fin n)` is a *forest edge list* if it is
loopless, simple (`edgeCount F x y ≤ 1`), and admits an acyclic parent/postorder orientation
`(parent, ord)` where every edge connects a child to its parent with strictly increasing `ord`. -/
def IsForestEdges {n : ℕ} (F : List (Fin n × Fin n)) : Prop :=
  (∀ e ∈ F, e.1 ≠ e.2) ∧
  (∀ x y : Fin n, edgeCount F x y ≤ 1) ∧
  ∃ (parent : Fin n → Option (Fin n)) (ord : Fin n → ℕ),
    ∀ e ∈ F,
      (parent e.1 = some e.2 ∧ ord e.1 < ord e.2) ∨
      (parent e.2 = some e.1 ∧ ord e.2 < ord e.1)

/-- Characterization of `IsForestEdges`. -/
theorem isForestEdges_iff {n : ℕ} {F : List (Fin n × Fin n)} :
    IsForestEdges F ↔
      (∀ e ∈ F, e.1 ≠ e.2) ∧
      (∀ x y : Fin n, edgeCount F x y ≤ 1) ∧
      ∃ (parent : Fin n → Option (Fin n)) (ord : Fin n → ℕ),
        ∀ e ∈ F,
          (parent e.1 = some e.2 ∧ ord e.1 < ord e.2) ∨
          (parent e.2 = some e.1 ∧ ord e.2 < ord e.1) := Iff.rfl

/-- The empty edge list is a forest. -/
theorem isForestEdges_nil (n : ℕ) : IsForestEdges ([] : List (Fin n × Fin n)) :=
  ⟨fun _ h ↦ (List.not_mem_nil h).elim, fun _ _ ↦ by simp,
    fun _ ↦ none, fun _ ↦ 0, fun _ h ↦ (List.not_mem_nil h).elim⟩

/-- Any edge list dominated in multiplicity by a forest edge list is itself a forest edge list. -/
theorem IsForestEdges.of_le {n : ℕ} {F C : List (Fin n × Fin n)} (hF : IsForestEdges F)
    (hle : ∀ x y : Fin n, edgeCount C x y ≤ edgeCount F x y) :
    IsForestEdges C := by
  obtain ⟨hloop, hsimp, parent, ord, hori⟩ := hF
  have hmemF : ∀ e ∈ C, ∃ e' ∈ F, s(e.1, e.2) = s(e'.1, e'.2) := by
    intro e he
    have hpos : 0 < edgeCount C e.1 e.2 :=
      (edgeCount_pos_iff C e.1 e.2).mpr ⟨e, he, rfl⟩
    have hposF : 0 < edgeCount F e.1 e.2 := lt_of_lt_of_le hpos (hle e.1 e.2)
    obtain ⟨e', he'F, heq⟩ := (edgeCount_pos_iff F e.1 e.2).mp hposF
    exact ⟨e', he'F, heq.symm⟩
  refine ⟨fun e he ↦ ?_, fun x y ↦ le_trans (hle x y) (hsimp x y), parent, ord, fun e he ↦ ?_⟩
  · obtain ⟨e', he'F, heq⟩ := hmemF e he
    intro hself
    rw [hself] at heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hloop e' he'F (h1.symm.trans h2)
    · exact hloop e' he'F (h2.symm.trans h1)
  · obtain ⟨e', he'F, heq⟩ := hmemF e he
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact hori e' he'F
    · rw [h1, h2]; exact (hori e' he'F).symm

/-- Every non-empty forest edge list has a leaf vertex of `edgeListDegree = 1`. -/
theorem IsForestEdges.exists_deg_one_of_ne_nil {n : ℕ} {F : List (Fin n × Fin n)}
    (hF : IsForestEdges F) (hne : F ≠ []) :
    ∃ v : Fin n, edgeListDegree F v = 1 := by
  obtain ⟨hloop, hsimp, parent, ord, hori⟩ := hF
  let S : Finset (Fin n) := Finset.univ.filter (fun v ↦ 0 < edgeListDegree F v)
  have hSne : S.Nonempty := by
    cases F with
    | nil => exact absurd rfl hne
    | cons e rest =>
      refine ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [edgeListDegree_cons, ite_eq_left rfl]
      omega
  obtain ⟨v₀, hv₀S, hv₀min⟩ := Finset.exists_min_image S ord hSne
  have hv₀pos : 0 < edgeListDegree F v₀ := (Finset.mem_filter.mp hv₀S).2
  have hnoLoop : edgeCount F v₀ v₀ = 0 := by
    by_contra hnz
    have hpos : 0 < edgeCount F v₀ v₀ := Nat.pos_of_ne_zero hnz
    obtain ⟨e, heF, heq⟩ := (edgeCount_pos_iff F v₀ v₀).mp hpos
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hloop e heF (h1.trans h2.symm)
    · exact hloop e heF (h1.trans h2.symm)
  have hallParent : ∀ u : Fin n, 0 < edgeCount F v₀ u → parent v₀ = some u := by
    intro u hu
    have huS : u ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hle1 : edgeCount F u v₀ ≤ ∑ w : Fin n, edgeCount F u w :=
        Finset.single_le_sum (f := fun w ↦ edgeCount F u w) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ v₀)
      rw [edgeListDegree]
      rw [edgeCount_symm F u v₀] at hle1
      omega
    have hmin : ord v₀ ≤ ord u := hv₀min u huS
    obtain ⟨e, heF, heq⟩ := (edgeCount_pos_iff F v₀ u).mp hu
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hori e heF with ⟨hp, _⟩ | ⟨_, hlt⟩
      · rw [← h1, ← h2]; exact hp
      · rw [h1, h2] at hlt; omega
    · rcases hori e heF with ⟨_, hlt⟩ | ⟨hp, _⟩
      · rw [h1, h2] at hlt; omega
      · rw [← h1, ← h2]; exact hp
  have hdegLe : edgeListDegree F v₀ ≤ 1 := by
    rw [edgeListDegree, hnoLoop, add_zero]
    cases hp : parent v₀ with
    | none =>
      have h0 : ∀ u : Fin n, edgeCount F v₀ u = 0 := fun u ↦ by
        by_contra hnz
        have hpar := hallParent u (Nat.pos_of_ne_zero hnz)
        rw [hp] at hpar
        cases hpar
      simp [h0]
    | some w₀ =>
      have hzero : ∀ u : Fin n, u ≠ w₀ → edgeCount F v₀ u = 0 := fun u hne ↦ by
        by_contra hnz
        have hpar := hallParent u (Nat.pos_of_ne_zero hnz)
        rw [hp] at hpar
        exact hne (Option.some.inj hpar).symm
      rw [Finset.sum_eq_single w₀ (fun u _ hne ↦ hzero u hne)
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      exact hsimp v₀ w₀
  exact ⟨v₀, by omega⟩

/-- **Emptiness of Even Forests (`main.tex` Section 3.1)**: every forest edge list whose vertices
all have even degree is empty. -/
theorem IsForestEdges.eq_nil_of_even {n : ℕ} {F : List (Fin n × Fin n)} (hF : IsForestEdges F)
    (heven : ∀ v : Fin n, Even (edgeListDegree F v)) : F = [] := by
  by_contra hne
  obtain ⟨v, hv⟩ := hF.exists_deg_one_of_ne_nil hne
  obtain ⟨k, hk⟩ := heven v
  omega

/-- **Forest Circuit-Free / Touch Lemma (`main.tex` Sections 3.2–3.3)**: no non-empty closed
edge-simple walk can be contained inside a forest edge list `F`. -/
theorem IsForestEdges.closed_walk_eq_nil {n : ℕ} {F C : List (Fin n × Fin n)} {u : Fin n}
    (hF : IsForestEdges F) (hC : IsValidWalk C u u)
    (hle : ∀ x y : Fin n, edgeCount C x y ≤ edgeCount F x y) : C = [] :=
  (hF.of_le hle).eq_nil_of_even hC.even_edgeListDegree

/-- A forest edge list on `n ≥ 1` vertices has strictly fewer than `n` edges (`F.length ≤ n - 1`).
-/
theorem IsForestEdges.length_lt {n : ℕ} {F : List (Fin n × Fin n)} (hF : IsForestEdges F)
    (hn : 0 < n) : F.length < n := by
  obtain ⟨hloop, hsimp, parent, ord, hori⟩ := hF
  let child : Fin n × Fin n → Fin n := fun e ↦ if ord e.1 < ord e.2 then e.1 else e.2
  have hchild_spec : ∀ e ∈ F,
      (parent (child e) = some (if ord e.1 < ord e.2 then e.2 else e.1)) ∧
      ord (child e) < ord (if ord e.1 < ord e.2 then e.2 else e.1) := by
    intro e he
    rcases hori e he with ⟨hp, hlt⟩ | ⟨hp, hlt⟩
    · simp only [child, ite_eq_left hlt]; exact ⟨hp, hlt⟩
    · have hnlt : ¬ ord e.1 < ord e.2 := not_lt_of_gt hlt
      simp only [child, ite_eq_right hnlt]; exact ⟨hp, hlt⟩
  have hnd : (F.map child).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hEq
    apply Fin.ext
    dsimp only
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map] at hEq
    let e₁ := F[i]'hi
    let e₂ := F[j]'hj
    have he₁ : e₁ ∈ F := List.getElem_mem hi
    have he₂ : e₂ ∈ F := List.getElem_mem hj
    obtain ⟨hp₁, _⟩ := hchild_spec e₁ he₁
    obtain ⟨hp₂, _⟩ := hchild_spec e₂ he₂
    rw [← hEq] at hp₂
    have hother : (if ord e₁.1 < ord e₁.2 then e₁.2 else e₁.1) =
        (if ord e₂.1 < ord e₂.2 then e₂.2 else e₂.1) :=
      Option.some.inj (hp₁.symm.trans hp₂)
    have hsym : s(e₁.1, e₁.2) = s(e₂.1, e₂.2) := by
      simp only [child] at hEq
      split_ifs at hEq hother
      · rw [hEq, hother]
      · rw [hEq, hother, Sym2.eq_swap]
      · rw [hEq, hother, Sym2.eq_swap]
      · rw [hEq, hother]
    by_contra hij
    -- Two distinct positions `i ≠ j` give `edgeCount ≥ 2`, contradicting `hsimp`.
    have hge2 : 2 ≤ (F.map fun e ↦ s(e.1, e.2)).count s(e₁.1, e₁.2) := by
      have hcard : 2 ≤ (Finset.univ.filter fun k : Fin F.length ↦
          s((F[k.val]'k.isLt).1, (F[k.val]'k.isLt).2) = s(e₁.1, e₁.2)).card := by
        have hsub : ({⟨i, hi⟩, ⟨j, hj⟩} : Finset (Fin F.length)) ⊆
            Finset.univ.filter fun k : Fin F.length ↦
              s((F[k.val]'k.isLt).1, (F[k.val]'k.isLt).2) = s(e₁.1, e₁.2) := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hk with rfl | rfl
          · rfl
          · exact hsym.symm
        have hneFin : (⟨i, hi⟩ : Fin F.length) ≠ ⟨j, hj⟩ := fun h ↦
          hij (congrArg Fin.val h)
        have h2 := Finset.card_le_card hsub
        rwa [Finset.card_pair hneFin] at h2
      have hcntEq : (F.map fun e ↦ s(e.1, e.2)).count s(e₁.1, e₁.2) =
          (Finset.univ.filter fun k : Fin F.length ↦
            s((F[k.val]'k.isLt).1, (F[k.val]'k.isLt).2) = s(e₁.1, e₁.2)).card := by
        have haux : ∀ {m : ℕ} (f : Fin m → Sym2 (Fin n)) (p : Sym2 (Fin n)),
            (List.ofFn f).count p = (Finset.univ.filter fun k : Fin m ↦ f k = p).card := by
          intro m
          induction m with
          | zero => intro _ _; simp
          | succ m ih =>
            intro f p
            rw [List.ofFn_succ, List.count_cons, Finset.card_filter, Fin.sum_univ_succ,
              ← Finset.card_filter, ← ih (fun k ↦ f k.succ) p]
            simp only [beq_iff_eq]; split_ifs <;> omega
        have hofFn : F = List.ofFn (fun k : Fin F.length ↦ F[k.val]'k.isLt) :=
          List.ext_getElem (by simp) (fun m hm _ ↦ by simp)
        conv_lhs => rw [hofFn, List.map_ofFn]
        exact haux (fun k : Fin F.length ↦ s((F[k.val]'k.isLt).1, (F[k.val]'k.isLt).2))
          s(e₁.1, e₁.2)
      omega
    have hle1 := hsimp e₁.1 e₁.2
    rw [edgeCount_eq_pairEdgeCount, pairEdgeCount_eq_count_map] at hle1
    omega
  have hunivNe : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨vMax, _, hvMax⟩ := Finset.exists_max_image Finset.univ ord hunivNe
  have hvMaxNot : vMax ∉ (F.map child).toFinset := by
    intro hmem
    obtain ⟨e, heF, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
    obtain ⟨_, hlt⟩ := hchild_spec e heF
    rw [heq] at hlt
    have hle := hvMax (if ord e.1 < ord e.2 then e.2 else e.1) (Finset.mem_univ _)
    omega
  have hsub : (F.map child).toFinset ⊆ Finset.univ.erase vMax := by
    intro v hv
    refine Finset.mem_erase.mpr ⟨fun heq ↦ hvMaxNot (heq ▸ hv), Finset.mem_univ _⟩
  have hcardLe := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, List.length_map,
    Finset.card_erase_of_mem (Finset.mem_univ vMax), Finset.card_univ, Fintype.card_fin] at hcardLe
  omega

private def walkProj {n : ℕ} {F : List (Fin n × Fin n)} :
    {a b : Fin n} → (edgesToAdjArray F).toGraph.Walk a b → List (Fin n × Fin n)
  | _, _, .nil => []
  | _, _, .cons (x := a) (y := b) _ _ rest => (a, b) :: walkProj rest

/-- Bridge to `PaperLib`'s `Graph.IsForest`: if `IsForestEdges F`, then the canonical multigraph
`(edgesToAdjArray F).toGraph` is a `Graph.IsForest`. -/
theorem IsForestEdges.toGraph_isForest {n : ℕ} {F : List (Fin n × Fin n)} (hF : IsForestEdges F) :
    (edgesToAdjArray F).toGraph.IsForest := by
  rw [Graph.isForest_def]
  intro u c hc
  have hvalid : ∀ {a b : Fin n} (p : (edgesToAdjArray F).toGraph.Walk a b),
      IsValidWalk (walkProj p) a b := by
    intro a b p
    induction p with
    | nil => exact IsValidWalk.nil _
    | cons _ _ _ ih => exact IsValidWalk.cons ih
  have hlen : ∀ {a b : Fin n} (p : (edgesToAdjArray F).toGraph.Walk a b),
      (walkProj p).length = p.length := by
    intro a b p
    induction p with
    | nil => simp [walkProj]
    | cons _ _ _ ih => simp only [walkProj, List.length_cons, Graph.Walk.length_cons, ih]
  have hcnt : ∀ {a b : Fin n} (p : (edgesToAdjArray F).toGraph.Walk a b) (x y : Fin n),
      edgeCount (walkProj p) x y = p.edges.countP (fun e ↦ decide (e.1 = s(x, y))) := by
    intro a b p x y
    induction p with
    | nil => simp [walkProj]
    | @cons a b _ e hlink rest ih =>
      simp only [walkProj, edgeCount_cons, Graph.Walk.edges_cons, List.countP_cons, ih,
        decide_eq_true_eq]
      rw [AdjArrayGraph.isLink_toGraph] at hlink
      rw [hlink.1]
  have hle : ∀ x y : Fin n, edgeCount (walkProj c) x y ≤ edgeCount F x y := by
    intro x y
    rw [hcnt c x y]
    have hnd : c.edges.Nodup := (Graph.Walk.isTrail_def c).mp hc.isTrail
    have hfiltNd : (c.edges.filter (fun e ↦ decide (e.1 = s(x, y)))).Nodup := hnd.filter _
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hfiltNd]
    have hsub : (c.edges.filter (fun e ↦ decide (e.1 = s(x, y)))).toFinset ⊆
        (Finset.range (edgeCount F x y)).image (fun k ↦ (s(x, y), k)) := by
      intro e he
      have hmem := List.mem_filter.mp (List.mem_toFinset.mp he)
      have heE : e ∈ E((edgesToAdjArray F).toGraph) := c.edges_subset_edgeSet hmem.1
      have hp : e.1 = s(x, y) := decide_eq_true_eq.mp hmem.2
      rw [AdjArrayGraph.mem_edgeSet_toGraph, hp, AdjArrayGraph.pairMult_mk,
        edgesToAdjArray_mult] at heE
      refine Finset.mem_image.mpr ⟨e.2, Finset.mem_range.mpr heE, ?_⟩
      exact Prod.ext hp.symm rfl
    calc
      (c.edges.filter (fun e ↦ decide (e.1 = s(x, y)))).toFinset.card
          ≤ ((Finset.range (edgeCount F x y)).image (fun k ↦ (s(x, y), k))).card :=
            Finset.card_le_card hsub
      _ ≤ (Finset.range (edgeCount F x y)).card := Finset.card_image_le
      _ = edgeCount F x y := Finset.card_range _
  have hnil : walkProj c = [] := hF.closed_walk_eq_nil (hvalid c) hle
  have hc0 : c.length = 0 := by rw [← hlen c, hnil]; rfl
  exact hc.not_nil (Graph.Walk.length_eq_zero_iff.mp hc0)

/-- Updating a `false` entry of a Boolean array `Fin n → Bool` to `true` decreases the number of
`false` entries by `1`. -/
theorem card_filter_update_true {n : ℕ} (vis : Fin n → Bool) {r : Fin n}
    (hr : vis r = false) :
    (Finset.univ.filter fun v : Fin n ↦ Function.update vis r true v = false).card + 1 =
      (Finset.univ.filter fun v : Fin n ↦ vis v = false).card := by
  have hEq : (Finset.univ.filter fun v : Fin n ↦ Function.update vis r true v = false) =
      (Finset.univ.filter fun v : Fin n ↦ vis v = false).erase r := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hvr : v = r
    · subst hvr; simp [Function.update_self]
    · simp [hvr]
  rw [hEq]
  have hmem : r ∈ Finset.univ.filter fun v : Fin n ↦ vis v = false :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩
  exact Finset.card_erase_add_one hmem

/-- Incrementing a cursor `nextIdx v` below `(adj v).length` decreases the total remaining list
length `∑ w, ((adj w).length - nextIdx w)` by `1`. -/
theorem sum_sub_update_succ {n : ℕ} {α : Type*} (adj : Fin n → List α) (nextIdx : Fin n → ℕ)
    {v : Fin n} (hidx : nextIdx v < (adj v).length) :
    (∑ w : Fin n, ((adj w).length - Function.update nextIdx v (nextIdx v + 1) w)) + 1 =
      ∑ w : Fin n, ((adj w).length - nextIdx w) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v),
    ← Finset.add_sum_erase _ (fun w ↦ (adj w).length - nextIdx w) (Finset.mem_univ v)]
  have hrest :
      (∑ w ∈ Finset.univ.erase v, ((adj w).length - Function.update nextIdx v (nextIdx v + 1) w)) =
        ∑ w ∈ Finset.univ.erase v, ((adj w).length - nextIdx w) := by
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]
  rw [Function.update_self, hrest]
  omega

end ForestEdgeLists

end Papers.arxiv_2608_19081
