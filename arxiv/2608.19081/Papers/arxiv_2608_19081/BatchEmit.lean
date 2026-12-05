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

public import Papers.arxiv_2608_19081.WeightedSplit

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Section 3.3 Circuit Anchoring, On-the-Fly Virtual-Edge Expansion, and Streaming Emitter

This module implements Sub-step D of each Section 3.3 batch (`main.tex` Section 3.3, L472–483):
given the component circuits `cs` of `(F_{i-1} + N_i + ... + N_{j-1}) - F_j` produced by
`hierholzerMachine n`:

1. Anchors and rotates each non-empty circuit `c ∈ cs` at a vertex `a` with `startK ≤ rank a < endK`
   (guaranteed to exist by `circuit_touches_batch`), inserting the rotated odd-weight virtual
   circuit into bucket `buckets (rank a)`.
2. For each `k = startK, ..., endK - 1`, streams `expandWeightedWalk (buckets k)` one edge per
   step using `O(1)` extra working-memory scalars (never materializing expanded parallel edges in
   RAM), followed by the skeleton walk segment `W k` one edge per step, onto the append-only
   output stream.
-/

public section

open Set
open scoped Graph Sym2 BigOperators

namespace Papers.arxiv_2608_19081

/-! ### 1. Prefix-Free Encoding of Bucket Arrays and Batch-Emit State -/

section BatchEmit

/-- Prefix-free encoding of `Fin n → List (WeightedEdge n)` into `3 * (∑ v, (f v).length) + n`
words. -/
def encodeFinWeightedEdgeLists {n : ℕ} (f : Fin n → List (WeightedEdge n)) : List ℕ :=
  (List.finRange n).flatMap fun v ↦ encodeList (encodeWeightedEdgeList (f v))

private theorem length_encodeFinWeightedEdgeLists_aux {n : ℕ} (vs : List (Fin n))
    (f : Fin n → List (WeightedEdge n)) :
    (vs.flatMap fun v ↦ encodeList (encodeWeightedEdgeList (f v))).length =
      (vs.map fun v ↦ 3 * (f v).length + 1).sum := by
  induction vs with
  | nil => rfl
  | cons v t ih =>
    simp only [List.flatMap_cons, List.length_append, length_encodeList,
      length_encodeWeightedEdgeList, List.map_cons, List.sum_cons, ih]

/-- Word length of `encodeFinWeightedEdgeLists f`. -/
theorem length_encodeFinWeightedEdgeLists {n : ℕ} (f : Fin n → List (WeightedEdge n)) :
    (encodeFinWeightedEdgeLists f).length = 3 * (∑ v : Fin n, (f v).length) + n := by
  rw [encodeFinWeightedEdgeLists, length_encodeFinWeightedEdgeLists_aux, sum_map_finRange,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  simp

private theorem encodeFinWeightedEdgeLists_aux_inj {n : ℕ} (vs : List (Fin n))
    {f₁ f₂ : Fin n → List (WeightedEdge n)} {r₁ r₂ : List ℕ}
    (h : (vs.flatMap fun v ↦ encodeList (encodeWeightedEdgeList (f₁ v))) ++ r₁ =
      (vs.flatMap fun v ↦ encodeList (encodeWeightedEdgeList (f₂ v))) ++ r₂) :
    (∀ v ∈ vs, f₁ v = f₂ v) ∧ r₁ = r₂ := by
  induction vs with
  | nil =>
    simp only [List.flatMap_nil, List.nil_append] at h
    exact ⟨fun _ hv ↦ (List.not_mem_nil hv).elim, h⟩
  | cons v t ih =>
    simp only [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨hh, htail⟩ := encodeList_append_inj h
    have hv : f₁ v = f₂ v := encodeWeightedEdgeList_injective hh
    obtain ⟨ht, hr⟩ := ih htail
    refine ⟨fun w hw ↦ ?_, hr⟩
    rcases List.mem_cons.mp hw with rfl | hwt
    · exact hv
    · exact ht w hwt

/-- `encodeFinWeightedEdgeLists` is prefix-free. -/
theorem encodeFinWeightedEdgeLists_append_inj {n : ℕ} {f₁ f₂ : Fin n → List (WeightedEdge n)}
    {r₁ r₂ : List ℕ}
    (h : encodeFinWeightedEdgeLists f₁ ++ r₁ = encodeFinWeightedEdgeLists f₂ ++ r₂) :
    f₁ = f₂ ∧ r₁ = r₂ := by
  obtain ⟨hf, hr⟩ := encodeFinWeightedEdgeLists_aux_inj (List.finRange n) h
  exact ⟨funext fun v ↦ hf v (List.mem_finRange v), hr⟩

/-- Input to `batchAnchorEmitMachine n`: `((order, rank, W), startK, endK, cs)`. -/
abbrev BatchEmitInput (n : ℕ) :=
  SetupSplit n × ℕ × ℕ × List (Fin n × List (IdEdge n))

/-- Working-memory state of `batchAnchorEmitMachine n` (`main.tex` Section 3.3). -/
structure BatchEmitState (n : ℕ) where
  /-- First-visit order `order`. -/
  order : Fin n → Fin n
  /-- Inverse rank `rank`. -/
  rank : Fin n → Fin n
  /-- Skeleton walk segments `W₀, ..., W_{n-1}`. -/
  W : Fin n → List (Fin n × Fin n)
  /-- Batch start rank `startK`. -/
  startK : ℕ
  /-- Batch exclusive end rank `endK`. -/
  endK : ℕ
  /-- Stage: `0` = pop circuit, `1` = find anchor in `[startK, endK)`, `2` = strip suffix,
  `3` = prepend prefix to bucket, `4` = prepend suffix to bucket, `5` = stream bucket `curK`,
  `6` = on-the-fly virtual-edge expansion, `7` = stream `W curK`, `8` = halted. -/
  stage : ℕ
  /-- Remaining component circuits from `hierholzerMachine`. -/
  remCircuits : List (Fin n × List (IdEdge n))
  /-- Remaining `IdEdge`s of the active circuit being rotated. -/
  curId : List (IdEdge n)
  /-- Reversed prefix before the anchor vertex. -/
  revPre : List (WeightedEdge n)
  /-- Reversed suffix starting at the anchor vertex. -/
  revSuf : List (WeightedEdge n)
  /-- Anchor rank `rank a ∈ [startK, endK)` for the active circuit. -/
  anchor : Option (Fin n)
  /-- Per-rank buckets storing rotated odd-weight closed walks at `order k`. -/
  buckets : Fin n → List (WeightedEdge n)
  /-- Active emission rank cursor `startK ≤ curK ≤ endK`. -/
  curK : ℕ
  /-- Active virtual edge `(expU, expV)` being streamed in Stage 6 (`O(1)` words!). -/
  expU : Option (Fin n)
  /-- Target endpoint of active virtual edge in Stage 6. -/
  expV : Option (Fin n)
  /-- Remaining multiplicity copies to emit in Stage 6. -/
  expRem : ℕ
  /-- Alternating direction flag for non-loop expansion in Stage 6. -/
  expFlip : Bool
  /-- Remaining edges of `W curK` being streamed in Stage 7. -/
  curW : List (Fin n × Fin n)

/-- Prefix-free injective word serialization of `BatchEmitState n`. -/
def encodeBatchEmitState {n : ℕ} (st : BatchEmitState n) : List ℕ :=
  [st.startK, st.endK, st.stage, encodeOptFin st.anchor, st.curK,
    encodeOptFin st.expU, encodeOptFin st.expV, st.expRem, encodeBool st.expFlip] ++
    encodeFinFun (fun i ↦ (st.order i).val) ++
    encodeFinFun (fun v ↦ (st.rank v).val) ++
    encodeFinEdgeLists st.W ++
    encodeList (encodeCircuitList st.remCircuits) ++
    encodeList (encodeIdEdgeList st.curId) ++
    encodeList (encodeWeightedEdgeList st.revPre) ++
    encodeList (encodeWeightedEdgeList st.revSuf) ++
    encodeFinWeightedEdgeLists st.buckets ++
    encodeList (encodeEdgeList st.curW)

/-- `encodeBatchEmitState` is injective. -/
theorem encodeBatchEmitState_injective {n : ℕ} :
    Function.Injective (@encodeBatchEmitState n) := by
  intro s₁ s₂ h
  simp only [encodeBatchEmitState, List.cons_append, List.nil_append, List.cons.injEq] at h
  obtain ⟨hsk, hek, hst, han, hck, heu, hev, her, hef, hrest⟩ := h
  cases s₁ with
  | mk o₁ r₁ w₁ sk₁ ek₁ st₁ rc₁ ci₁ rp₁ rs₁ an₁ bk₁ ck₁ eu₁ ev₁ er₁ ef₁ cw₁ =>
  cases s₂ with
  | mk o₂ r₂ w₂ sk₂ ek₂ st₂ rc₂ ci₂ rp₂ rs₂ an₂ bk₂ ck₂ eu₂ ev₂ er₂ ef₂ cw₂ =>
  simp only at hsk hek hst han hck heu hev her hef hrest
  obtain rfl := encodeOptFin_injective han; obtain rfl := encodeOptFin_injective heu
  obtain rfl := encodeOptFin_injective hev; obtain rfl := encodeBool_injective hef
  subst hsk; subst hek; subst hst; subst hck; subst her
  simp only [List.append_assoc] at hrest
  obtain ⟨ho, hrest⟩ := encodeFinFun_append_inj hrest
  obtain ⟨hr, hrest⟩ := encodeFinFun_append_inj hrest
  obtain ⟨hw, hrest⟩ := encodeFinEdgeLists_append_inj hrest
  obtain ⟨hrc, hrest⟩ := encodeList_append_inj hrest
  obtain ⟨hci, hrest⟩ := encodeList_append_inj hrest
  obtain ⟨hrp, hrest⟩ := encodeList_append_inj hrest
  obtain ⟨hrs, hrest⟩ := encodeList_append_inj hrest
  obtain ⟨hbk, hcw⟩ := encodeFinWeightedEdgeLists_append_inj hrest
  have hcw' : cw₁ = cw₂ := encodeEdgeList_injective
    (encodeList_append_inj (r₁ := []) (r₂ := []) (by simpa using hcw)).1
  rw [funext fun i ↦ Fin.ext (congrFun ho i), funext fun v ↦ Fin.ext (congrFun hr v), hw,
    encodeCircuitList_injective hrc, encodeIdEdgeList_injective hci,
    encodeWeightedEdgeList_injective hrp, encodeWeightedEdgeList_injective hrs, hbk, hcw']

/-- Exact word length of `encodeBatchEmitState`. -/
theorem length_encodeBatchEmitState {n : ℕ} (st : BatchEmitState n) :
    (encodeBatchEmitState st).length =
      4 * n + 2 * (∑ i : Fin n, (st.W i).length) +
        4 * (st.remCircuits.map fun c ↦ c.2.length).sum + 2 * st.remCircuits.length +
        4 * st.curId.length + 3 * st.revPre.length + 3 * st.revSuf.length +
        3 * (∑ i : Fin n, (st.buckets i).length) + 2 * st.curW.length + 14 := by
  simp only [encodeBatchEmitState, List.length_append, List.length_cons, List.length_nil,
    length_encodeFinFun, length_encodeFinEdgeLists, length_encodeList, length_encodeCircuitList,
    length_encodeIdEdgeList, length_encodeWeightedEdgeList, length_encodeFinWeightedEdgeLists,
    length_encodeEdgeList]
  omega

/-- Pure in-memory streaming `StepMachine` (`query := .none`) anchoring each batch circuit into its
rank bucket in `[startK, endK)` and emitting `expandWeightedWalk (buckets k) ++ W k` one edge per
step onto the append-only output stream (`main.tex` Section 3.3). -/
@[expose]
def batchAnchorEmitMachine (n : ℕ) : StepMachine n (BatchEmitInput n) Unit where
  State := BatchEmitState n
  encode := encodeBatchEmitState
  encode_injective := encodeBatchEmitState_injective
  init inp :=
    { order := inp.1.1, rank := inp.1.2.1, W := inp.1.2.2,
      startK := inp.2.1, endK := inp.2.2.1, stage := 0,
      remCircuits := inp.2.2.2, curId := [], revPre := [], revSuf := [], anchor := none,
      buckets := fun _ ↦ [], curK := inp.2.1, expU := none, expV := none, expRem := 0,
      expFlip := false, curW := [] }
  isHalted st := decide (st.stage = 8)
  query _ := .none
  transition st _ :=
    if st.stage = 0 then
      match st.remCircuits with
      | [] => ({ st with stage := 5, curK := st.startK }, none)
      | (_, C) :: rest =>
        ({ st with
          stage := 1, remCircuits := rest, curId := C, revPre := [], revSuf := [],
          anchor := none }, none)
    else if st.stage = 1 then
      match st.curId with
      | [] => ({ st with stage := 0 }, none)
      | (a, b, _, wt) :: rest =>
        if st.startK ≤ (st.rank a).val ∧ (st.rank a).val < st.endK then
          ({ st with
            stage := 2, anchor := some (st.rank a), curId := rest, revSuf := [(a, b, wt)] }, none)
        else
          ({ st with curId := rest, revPre := (a, b, wt) :: st.revPre }, none)
    else if st.stage = 2 then
      match st.curId with
      | [] => ({ st with stage := 3 }, none)
      | (a, b, _, wt) :: rest =>
        ({ st with curId := rest, revSuf := (a, b, wt) :: st.revSuf }, none)
    else if st.stage = 3 then
      match st.revPre with
      | [] => ({ st with stage := 4 }, none)
      | e :: rest =>
        match st.anchor with
        | some k =>
          ({ st with revPre := rest, buckets := Function.update st.buckets k (e :: st.buckets k) },
            none)
        | none => ({ st with revPre := rest }, none)
    else if st.stage = 4 then
      match st.revSuf with
      | [] => ({ st with stage := 0, anchor := none }, none)
      | e :: rest =>
        match st.anchor with
        | some k =>
          ({ st with revSuf := rest, buckets := Function.update st.buckets k (e :: st.buckets k) },
            none)
        | none => ({ st with revSuf := rest }, none)
    else if st.stage = 5 then
      if h : st.curK < st.endK ∧ st.curK < n then
        let k : Fin n := ⟨st.curK, h.2⟩
        match st.buckets k with
        | [] => ({ st with stage := 7, curW := st.W k }, none)
        | (u, v, w) :: rest =>
          ({ st with
            stage := 6, buckets := Function.update st.buckets k rest,
            expU := some u, expV := some v, expRem := w, expFlip := false }, none)
      else ({ st with stage := 8 }, none)
    else if st.stage = 6 then
      match st.expRem with
      | 0 => ({ st with stage := 5 }, none)
      | r + 1 =>
        match st.expU, st.expV with
        | some u, some v =>
          if u = v then
            ({ st with expRem := r }, some (u, u))
          else if !st.expFlip then
            ({ st with expRem := r, expFlip := true }, some (u, v))
          else
            ({ st with expRem := r, expFlip := false }, some (v, u))
        | _, _ => ({ st with stage := 5, expRem := 0 }, none)
    else if st.stage = 7 then
      match st.curW with
      | [] => ({ st with stage := 5, curK := st.curK + 1 }, none)
      | e :: rest => ({ st with curW := rest }, some e)
    else (st, none)
  result _ := ()

/-! ### 2. Stage-by-Stage Lemmas for Anchoring and On-the-Fly Streaming -/

private theorem sum_update_length {n : ℕ} {α : Type*} (f : Fin n → List α) (k : Fin n)
    (val : List α) :
    (∑ i : Fin n, (Function.update f k val i).length) + (f k).length =
      (∑ i : Fin n, (f i).length) + val.length := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase _ (fun i ↦ (f i).length) (Finset.mem_univ k)]
  have hr : (∑ i ∈ Finset.univ.erase k, (Function.update f k val i).length) =
      ∑ i ∈ Finset.univ.erase k, (f i).length :=
    Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hr, Function.update_self]; omega

private theorem sum_map_eq_sum_toFinset {α : Type*} [DecidableEq α] (l : List α) (f : α → ℕ)
    (hl : l.Nodup) : (l.map f).sum = ∑ i ∈ l.toFinset, f i := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (fun hm ↦ hl.1 (List.mem_toFinset.mp hm)), ih hl.2]

private theorem length_le_sum_circuit_lens {n : ℕ} (l : List (Fin n × List (IdEdge n)))
    (hl : ∀ c ∈ l, c.2 ≠ []) : l.length ≤ (l.map fun c ↦ c.2.length).sum := by
  induction l with
  | nil => exact le_refl 0
  | cons x t ihL =>
    have hpos : 0 < x.2.length := List.length_pos_iff.mpr (hl x List.mem_cons_self)
    have h2 := ihL fun z hz ↦ hl z (List.mem_cons_of_mem x hz)
    simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

private theorem drain_revPre_run {n : ℕ} (G : AdjArrayGraph n)
    (st0 : BatchEmitState n) (k : Fin n) (hstage : st0.stage = 3) (hanc : st0.anchor = some k) :
    ∀ (rp : List (WeightedEdge n)) (bk : Fin n → List (WeightedEdge n)),
      let s0 : BatchEmitState n := { st0 with revPre := rp, buckets := bk }
      (batchAnchorEmitMachine n).run G (rp.length + 1) s0 =
        ({ s0 with
          stage := 4, revPre := [], buckets := Function.update bk k (rp.reverse ++ bk k) }, []) ∧
      ∀ t ≤ rp.length + 1,
        let st := ((batchAnchorEmitMachine n).run G t s0).1
        st.W = st0.W ∧ st.remCircuits = st0.remCircuits ∧ st.curId = st0.curId ∧
        st.revSuf = st0.revSuf ∧ st.curW = st0.curW ∧
        st.revPre.length + (∑ i : Fin n, (st.buckets i).length) =
          rp.length + (∑ i : Fin n, (bk i).length) := by
  intro rp
  induction rp with
  | nil =>
    intro bk
    let s0 : BatchEmitState n := { st0 with revPre := [], buckets := bk }
    have hnot : (batchAnchorEmitMachine n).isHalted s0 = false := by
      simp [batchAnchorEmitMachine, s0, hstage]
    have hstep : (batchAnchorEmitMachine n).transition s0
        (G.answer ((batchAnchorEmitMachine n).query s0)) = ({ s0 with stage := 4 }, none) := by
      simp [batchAnchorEmitMachine, s0, hstage]
    refine ⟨?_, fun t ht ↦ ?_⟩
    · rw [List.length_nil, Nat.zero_add, StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
      change ({ s0 with stage := 4 }, []) = _
      simp only [s0, List.reverse_nil, List.nil_append, Function.update_eq_self]; rfl
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using ht) with rfl | rfl
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons e rest ih =>
    intro bk
    let s0 : BatchEmitState n := { st0 with revPre := e :: rest, buckets := bk }
    have hnot : (batchAnchorEmitMachine n).isHalted s0 = false := by
      simp [batchAnchorEmitMachine, s0, hstage]
    let bk1 := Function.update bk k (e :: bk k)
    let s1 : BatchEmitState n := { s0 with revPre := rest, buckets := bk1 }
    have hstep : (batchAnchorEmitMachine n).transition s0
        (G.answer ((batchAnchorEmitMachine n).query s0)) = (s1, none) := by
      simp [batchAnchorEmitMachine, s0, s1, hstage, hanc, bk1]
    have hsum1 : (∑ i : Fin n, (bk1 i).length) = (∑ i : Fin n, (bk i).length) + 1 := by
      have h := sum_update_length bk k (e :: bk k)
      dsimp only [bk1]; simp only [List.length_cons] at h; omega
    obtain ⟨hr, hsp⟩ := ih bk1
    refine ⟨?_, fun t ht ↦ ?_⟩
    · rw [List.length_cons, Nat.add_right_comm,
        StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
      dsimp only; rw [hr]
      simp [bk1, List.reverse_cons, List.append_assoc]
    · cases t with
      | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | succ t' =>
        rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
        dsimp only
        obtain ⟨a, b, c, d, f, g⟩ := hsp t' (by simp only [List.length_cons] at ht; omega)
        dsimp only [s1, s0] at a b c d f g ⊢
        exact ⟨a, b, c, d, f, by simp only [List.length_cons] at g ⊢; omega⟩

private theorem drain_revSuf_run {n : ℕ} (G : AdjArrayGraph n)
    (st0 : BatchEmitState n) (k : Fin n) (hstage : st0.stage = 4) (hanc : st0.anchor = some k) :
    ∀ (rs : List (WeightedEdge n)) (bk : Fin n → List (WeightedEdge n)),
      let s0 : BatchEmitState n := { st0 with revSuf := rs, buckets := bk }
      (batchAnchorEmitMachine n).run G (rs.length + 1) s0 =
        ({ s0 with
          stage := 0, anchor := none, revSuf := [],
          buckets := Function.update bk k (rs.reverse ++ bk k) }, []) ∧
      ∀ t ≤ rs.length + 1,
        let st := ((batchAnchorEmitMachine n).run G t s0).1
        st.W = st0.W ∧ st.remCircuits = st0.remCircuits ∧ st.curId = st0.curId ∧
        st.revPre = st0.revPre ∧ st.curW = st0.curW ∧
        st.revSuf.length + (∑ i : Fin n, (st.buckets i).length) =
          rs.length + (∑ i : Fin n, (bk i).length) := by
  intro rs
  induction rs with
  | nil =>
    intro bk
    let s0 : BatchEmitState n := { st0 with revSuf := [], buckets := bk }
    have hnot : (batchAnchorEmitMachine n).isHalted s0 = false := by
      simp [batchAnchorEmitMachine, s0, hstage]
    have hstep : (batchAnchorEmitMachine n).transition s0
        (G.answer ((batchAnchorEmitMachine n).query s0)) =
        ({ s0 with stage := 0, anchor := none }, none) := by
      simp [batchAnchorEmitMachine, s0, hstage]
    refine ⟨?_, fun t ht ↦ ?_⟩
    · rw [List.length_nil, Nat.zero_add, StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
      change ({ s0 with stage := 0, anchor := none }, []) = _
      simp only [s0, List.reverse_nil, List.nil_append, Function.update_eq_self]; rfl
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using ht) with rfl | rfl
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons e rest ih =>
    intro bk
    let s0 : BatchEmitState n := { st0 with revSuf := e :: rest, buckets := bk }
    have hnot : (batchAnchorEmitMachine n).isHalted s0 = false := by
      simp [batchAnchorEmitMachine, s0, hstage]
    let bk1 := Function.update bk k (e :: bk k)
    let s1 : BatchEmitState n := { s0 with revSuf := rest, buckets := bk1 }
    have hstep : (batchAnchorEmitMachine n).transition s0
        (G.answer ((batchAnchorEmitMachine n).query s0)) = (s1, none) := by
      simp [batchAnchorEmitMachine, s0, s1, hstage, hanc, bk1]
    have hsum1 : (∑ i : Fin n, (bk1 i).length) = (∑ i : Fin n, (bk i).length) + 1 := by
      have h := sum_update_length bk k (e :: bk k)
      dsimp only [bk1]; simp only [List.length_cons] at h; omega
    obtain ⟨hr, hsp⟩ := ih bk1
    refine ⟨?_, fun t ht ↦ ?_⟩
    · rw [List.length_cons, Nat.add_right_comm,
        StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
      dsimp only; rw [hr]
      simp [bk1, List.reverse_cons, List.append_assoc]
    · cases t with
      | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | succ t' =>
        rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
        dsimp only
        obtain ⟨a, b, c, d, f, g⟩ := hsp t' (by simp only [List.length_cons] at ht; omega)
        dsimp only [s1, s0] at a b c d f g ⊢
        exact ⟨a, b, c, d, f, by simp only [List.length_cons] at g ⊢; omega⟩

private theorem stage6_expandEdge_run {n : ℕ} (G : AdjArrayGraph n) (st0 : BatchEmitState n)
    (u v : Fin n) (w : ℕ) (hw : Odd w) (hstage : st0.stage = 6)
    (hu : st0.expU = some u) (hv : st0.expV = some v) (hrem : st0.expRem = w)
    (hflip : st0.expFlip = false) :
    ∃ sf : BatchEmitState n,
      (batchAnchorEmitMachine n).run G (w + 1) st0 = (sf, expandEdge u v w) ∧
      sf.stage = 5 ∧ sf.W = st0.W ∧ sf.order = st0.order ∧ sf.rank = st0.rank ∧
      sf.startK = st0.startK ∧ sf.endK = st0.endK ∧ sf.curK = st0.curK ∧
      sf.buckets = st0.buckets ∧ sf.remCircuits = st0.remCircuits ∧
      sf.curId = st0.curId ∧ sf.revPre = st0.revPre ∧ sf.revSuf = st0.revSuf ∧
      sf.curW = st0.curW ∧
      ∀ t ≤ w + 1,
        (batchAnchorEmitMachine n).wordSize ((batchAnchorEmitMachine n).run G t st0).1 =
          (batchAnchorEmitMachine n).wordSize st0 := by
  have hconstW : ∀ (st : BatchEmitState n),
      st.W = st0.W → st.remCircuits = st0.remCircuits → st.curId = st0.curId →
      st.revPre = st0.revPre → st.revSuf = st0.revSuf → st.buckets = st0.buckets →
      st.curW = st0.curW →
      (batchAnchorEmitMachine n).wordSize st = (batchAnchorEmitMachine n).wordSize st0 := by
    intro st h1 h2 h3 h4 h5 h6 h7
    change (encodeBatchEmitState st).length = (encodeBatchEmitState st0).length
    rw [length_encodeBatchEmitState st, length_encodeBatchEmitState st0,
      h1, h2, h3, h4, h5, h6, h7]
  by_cases huv : u = v
  · subst huv
    have hloop : ∀ (k : ℕ) (st : BatchEmitState n),
        st.stage = 6 → st.expU = some u → st.expV = some u → st.expRem = k →
        st.W = st0.W → st.order = st0.order → st.rank = st0.rank → st.startK = st0.startK →
        st.endK = st0.endK → st.curK = st0.curK → st.buckets = st0.buckets →
        st.remCircuits = st0.remCircuits → st.curId = st0.curId → st.revPre = st0.revPre →
        st.revSuf = st0.revSuf → st.curW = st0.curW →
        ∃ sf : BatchEmitState n,
          (batchAnchorEmitMachine n).run G (k + 1) st = (sf, List.replicate k (u, u)) ∧
          sf.stage = 5 ∧ sf.W = st0.W ∧ sf.order = st0.order ∧ sf.rank = st0.rank ∧
          sf.startK = st0.startK ∧ sf.endK = st0.endK ∧ sf.curK = st0.curK ∧
          sf.buckets = st0.buckets ∧ sf.remCircuits = st0.remCircuits ∧
          sf.curId = st0.curId ∧ sf.revPre = st0.revPre ∧ sf.revSuf = st0.revSuf ∧
          sf.curW = st0.curW ∧
          ∀ t ≤ k + 1,
            (batchAnchorEmitMachine n).wordSize ((batchAnchorEmitMachine n).run G t st).1 =
              (batchAnchorEmitMachine n).wordSize st0 := by
      intro k
      induction k with
      | zero =>
        intro st hs h1 h2 h3 hW ho hr hsk hek hck hbk hrc hci hrp hrs hcw
        have hnot : (batchAnchorEmitMachine n).isHalted st = false := by
          simp [batchAnchorEmitMachine, hs]
        have hstep : (batchAnchorEmitMachine n).transition st
            (G.answer ((batchAnchorEmitMachine n).query st)) = ({ st with stage := 5 }, none) := by
          simp [batchAnchorEmitMachine, hs, h3]
        refine ⟨{ st with stage := 5 }, ?_, rfl, hW, ho, hr, hsk, hek, hck, hbk, hrc, hci, hrp,
          hrs, hcw, fun t ht ↦ ?_⟩
        · rw [Nat.zero_add, StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]; rfl
        · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
          · exact hconstW st hW hrc hci hrp hrs hbk hcw
          · rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
            exact hconstW _ hW hrc hci hrp hrs hbk hcw
      | succ k ih =>
        intro st hs h1 h2 h3 hW ho hr hsk hek hck hbk hrc hci hrp hrs hcw
        have hnot : (batchAnchorEmitMachine n).isHalted st = false := by
          simp [batchAnchorEmitMachine, hs]
        let st1 : BatchEmitState n := { st with expRem := k }
        have hstep : (batchAnchorEmitMachine n).transition st
            (G.answer ((batchAnchorEmitMachine n).query st)) = (st1, some (u, u)) := by
          simp [batchAnchorEmitMachine, hs, h1, h2, h3, st1]
        obtain ⟨sf, hr1, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, hsp⟩ :=
          ih st1 hs h1 h2 rfl hW ho hr hsk hek hck hbk hrc hci hrp hrs hcw
        refine ⟨sf, ?_, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, fun t ht ↦ ?_⟩
        · rw [Nat.add_right_comm, StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
          dsimp only; rw [hr1]; rfl
        · cases t with
          | zero => exact hconstW st hW hrc hci hrp hrs hbk hcw
          | succ t' =>
            rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
            dsimp only; exact hsp t' (by omega)
    rw [expandEdge_self]
    exact hloop w st0 hstage hu hv hrem rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · obtain ⟨q, rfl⟩ := hw
    have halt : ∀ (k : ℕ) (st : BatchEmitState n),
        st.stage = 6 → st.expU = some u → st.expV = some v → st.expRem = 2 * k →
        st.expFlip = true →
        st.W = st0.W → st.order = st0.order → st.rank = st0.rank → st.startK = st0.startK →
        st.endK = st0.endK → st.curK = st0.curK → st.buckets = st0.buckets →
        st.remCircuits = st0.remCircuits → st.curId = st0.curId → st.revPre = st0.revPre →
        st.revSuf = st0.revSuf → st.curW = st0.curW →
        ∃ sf : BatchEmitState n,
          (batchAnchorEmitMachine n).run G (2 * k + 1) st =
            (sf, (List.replicate k [(v, u), (u, v)]).flatten) ∧
          sf.stage = 5 ∧ sf.W = st0.W ∧ sf.order = st0.order ∧ sf.rank = st0.rank ∧
          sf.startK = st0.startK ∧ sf.endK = st0.endK ∧ sf.curK = st0.curK ∧
          sf.buckets = st0.buckets ∧ sf.remCircuits = st0.remCircuits ∧
          sf.curId = st0.curId ∧ sf.revPre = st0.revPre ∧ sf.revSuf = st0.revSuf ∧
          sf.curW = st0.curW ∧
          ∀ t ≤ 2 * k + 1,
            (batchAnchorEmitMachine n).wordSize ((batchAnchorEmitMachine n).run G t st).1 =
              (batchAnchorEmitMachine n).wordSize st0 := by
      intro k
      induction k with
      | zero =>
        intro st hs h1 h2 h3 _ hW ho hr hsk hek hck hbk hrc hci hrp hrs hcw
        have hnot : (batchAnchorEmitMachine n).isHalted st = false := by
          simp [batchAnchorEmitMachine, hs]
        have hstep : (batchAnchorEmitMachine n).transition st
            (G.answer ((batchAnchorEmitMachine n).query st)) = ({ st with stage := 5 }, none) := by
          simp [batchAnchorEmitMachine, hs, h3]
        refine ⟨{ st with stage := 5 }, ?_, rfl, hW, ho, hr, hsk, hek, hck, hbk, hrc, hci, hrp,
          hrs, hcw, fun t ht ↦ ?_⟩
        · rw [mul_zero, Nat.zero_add, StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]; rfl
        · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega) with rfl | rfl
          · exact hconstW st hW hrc hci hrp hrs hbk hcw
          · rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
            exact hconstW _ hW hrc hci hrp hrs hbk hcw
      | succ k ih =>
        intro st hs h1 h2 h3 hf hW ho hr hsk hek hck hbk hrc hci hrp hrs hcw
        have hnot0 : (batchAnchorEmitMachine n).isHalted st = false := by
          simp [batchAnchorEmitMachine, hs]
        let st1 : BatchEmitState n := { st with expRem := 2 * k + 1, expFlip := false }
        have hstep1 : (batchAnchorEmitMachine n).transition st
            (G.answer ((batchAnchorEmitMachine n).query st)) = (st1, some (v, u)) := by
          have hrEq : st.expRem = (2 * k + 1) + 1 := by omega
          simp [batchAnchorEmitMachine, hs, h1, h2, hrEq, huv, hf, st1]
        have hnot1 : (batchAnchorEmitMachine n).isHalted st1 = false := by
          simp [batchAnchorEmitMachine, st1, hs]
        let st2 : BatchEmitState n := { st1 with expRem := 2 * k, expFlip := true }
        have hstep2 : (batchAnchorEmitMachine n).transition st1
            (G.answer ((batchAnchorEmitMachine n).query st1)) = (st2, some (u, v)) := by
          simp [batchAnchorEmitMachine, st1, st2, hs, h1, h2, huv]
        obtain ⟨sf, hr2, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, hsp⟩ :=
          ih st2 hs h1 h2 rfl rfl hW ho hr hsk hek hck hbk hrc hci hrp hrs hcw
        refine ⟨sf, ?_, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, fun t ht ↦ ?_⟩
        · rw [show 2 * (k + 1) + 1 = ((2 * k + 1) + 1) + 1 by omega,
            StepMachine.run_succ_of_not_halted _ _ _ hnot0, hstep1]
          dsimp only
          rw [StepMachine.run_succ_of_not_halted _ _ _ hnot1, hstep2]
          dsimp only; rw [hr2]
          simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append]; rfl
        · cases t with
          | zero => exact hconstW st hW hrc hci hrp hrs hbk hcw
          | succ t' =>
            rw [StepMachine.run_succ_of_not_halted _ _ _ hnot0, hstep1]
            dsimp only
            cases t' with
            | zero => exact hconstW st1 hW hrc hci hrp hrs hbk hcw
            | succ t'' =>
              rw [StepMachine.run_succ_of_not_halted _ _ _ hnot1, hstep2]
              dsimp only; exact hsp t'' (by omega)
    have hnot0 : (batchAnchorEmitMachine n).isHalted st0 = false := by
      simp [batchAnchorEmitMachine, hstage]
    let st1 : BatchEmitState n := { st0 with expRem := 2 * q, expFlip := true }
    have hstep0 : (batchAnchorEmitMachine n).transition st0
        (G.answer ((batchAnchorEmitMachine n).query st0)) = (st1, some (u, v)) := by
      simp [batchAnchorEmitMachine, hstage, hu, hv, hrem, huv, hflip, st1]
    obtain ⟨sf, hr, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, hsp⟩ :=
      halt q st1 hstage hu hv rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rw [expandEdge_odd_ne huv q]
    refine ⟨sf, ?_, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, fun t ht ↦ ?_⟩
    · rw [StepMachine.run_succ_of_not_halted _ _ _ hnot0, hstep0]
      dsimp only; rw [hr]; rfl
    · cases t with
      | zero => rfl
      | succ t' =>
        rw [StepMachine.run_succ_of_not_halted _ _ _ hnot0, hstep0]
        dsimp only; exact hsp t' (by omega)

private theorem stage7_streamW_run {n : ℕ} (G : AdjArrayGraph n) (st0 : BatchEmitState n)
    (hstage : st0.stage = 7) :
    ∀ (cw : List (Fin n × Fin n)),
      let s0 : BatchEmitState n := { st0 with curW := cw }
      (batchAnchorEmitMachine n).run G (cw.length + 1) s0 =
        ({ s0 with stage := 5, curK := st0.curK + 1, curW := [] }, cw) ∧
      ∀ t ≤ cw.length + 1,
        (batchAnchorEmitMachine n).wordSize ((batchAnchorEmitMachine n).run G t s0).1 ≤
          (batchAnchorEmitMachine n).wordSize s0 := by
  intro cw
  induction cw with
  | nil =>
    let s0 : BatchEmitState n := { st0 with curW := [] }
    have hnot : (batchAnchorEmitMachine n).isHalted s0 = false := by
      simp [batchAnchorEmitMachine, s0, hstage]
    have hstep : (batchAnchorEmitMachine n).transition s0
        (G.answer ((batchAnchorEmitMachine n).query s0)) =
        ({ s0 with stage := 5, curK := st0.curK + 1 }, none) := by
      simp [batchAnchorEmitMachine, s0, hstage]
    refine ⟨?_, fun t ht ↦ ?_⟩
    · rw [List.length_nil, Nat.zero_add, StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]; rfl
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using ht) with rfl | rfl
      · exact le_refl _
      · rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
        dsimp only
        change (encodeBatchEmitState { s0 with stage := 5, curK := st0.curK + 1 }).length ≤
          (encodeBatchEmitState s0).length
        rw [length_encodeBatchEmitState, length_encodeBatchEmitState]
  | cons e rest ih =>
    let s0 : BatchEmitState n := { st0 with curW := e :: rest }
    have hnot : (batchAnchorEmitMachine n).isHalted s0 = false := by
      simp [batchAnchorEmitMachine, s0, hstage]
    let s1 : BatchEmitState n := { st0 with curW := rest }
    have hstep : (batchAnchorEmitMachine n).transition s0
        (G.answer ((batchAnchorEmitMachine n).query s0)) = (s1, some e) := by
      simp [batchAnchorEmitMachine, s0, s1, hstage]
    obtain ⟨hr, hsp⟩ := ih
    refine ⟨?_, fun t ht ↦ ?_⟩
    · rw [List.length_cons, Nat.add_right_comm,
        StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
      dsimp only; rw [hr]
    · cases t with
      | zero => exact le_refl _
      | succ t' =>
        rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
        dsimp only
        have h1 : (batchAnchorEmitMachine n).wordSize ((batchAnchorEmitMachine n).run G t' s1).1 ≤
            (batchAnchorEmitMachine n).wordSize s1 :=
          hsp t' (by simp only [List.length_cons] at ht; omega)
        have h2 :
            (batchAnchorEmitMachine n).wordSize s1 ≤ (batchAnchorEmitMachine n).wordSize s0 := by
          change (encodeBatchEmitState s1).length ≤ (encodeBatchEmitState s0).length
          rw [length_encodeBatchEmitState s1, length_encodeBatchEmitState s0]
          simp only [s1, s0, List.length_cons]; omega
        exact le_trans h1 h2

private theorem filter_finRange_range_cons {n curK endK : ℕ} (hlt : curK < endK)
    (hek : endK ≤ n) :
    ((List.finRange n).filter fun i ↦ decide (curK ≤ i.val ∧ i.val < endK)) =
      ⟨curK, lt_of_lt_of_le hlt hek⟩ ::
        ((List.finRange n).filter fun i ↦ decide (curK + 1 ≤ i.val ∧ i.val < endK)) := by
  let k : Fin n := ⟨curK, lt_of_lt_of_le hlt hek⟩
  have hfilt : ∀ m : ℕ, m ≤ n →
      ∀ l : List (Fin n),
        (∀ j (hj : j < l.length), (l[j]'hj).val = m + j) →
        l.length + m = n → m ≤ curK →
        (l.filter fun i ↦ decide (curK ≤ i.val ∧ i.val < endK)) =
          k :: (l.filter fun i ↦ decide (curK + 1 ≤ i.val ∧ i.val < endK)) := by
    intro m _ l
    induction l generalizing m with
    | nil => intro _ hlen hm; simp only [List.length_nil] at hlen; omega
    | cons x t ihL =>
      intro hget hlen hm
      have hxVal : x.val = m := by simpa using hget 0 (Nat.zero_lt_succ _)
      simp only [List.filter_cons]
      by_cases hmc : m = curK
      · have hxk : x = k := Fin.ext (hxVal.trans hmc)
        rw [ite_eq_left (by simp [hxVal, hmc, hlt]), ite_eq_right (by simp [hxVal, hmc]), hxk]
        congr 1
        refine List.filter_congr fun y hy ↦ ?_
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
        have hyVal : (t[j]'hj).val = m + (j + 1) := by
          simpa [Nat.add_assoc] using hget (j + 1) (Nat.succ_lt_succ hj)
        simp only [hyVal, hmc]
        exact decide_eq_decide.mpr ⟨fun h ↦ ⟨by omega, h.2⟩, fun h ↦ ⟨by omega, h.2⟩⟩
      · rw [ite_eq_right (by simp [hxVal]; omega), ite_eq_right (by simp [hxVal]; omega)]
        refine ihL (m + 1) (by omega) (fun j hj ↦ ?_)
          (by simp only [List.length_cons] at hlen; omega) (by omega)
        have h1 := hget (j + 1) (Nat.succ_lt_succ hj)
        simp only [List.getElem_cons_succ] at h1; omega
  exact hfilt 0 (Nat.zero_le n) (List.finRange n) (fun j hj ↦ by simp) (by simp) (Nat.zero_le _)

/-! ### 3. Main Batch Anchor-and-Emit Execution Theorem -/

/-- **Section 3.3 Batch Anchor-and-Emit Execution Theorem (`main.tex` Section 3.3)**: given
`SetupSplit n = (order, rank, W)` (`∑ |W i| ≤ 2n`), batch bounds `startK < endK ≤ n`, and
non-empty odd-weight component circuits `cs` (`∑ c.2.length ≤ B_E`) each touching at least one
vertex in `[startK, endK)`, `batchAnchorEmitMachine n` executes in
`≤ out.length + 10 * B_E + 2 * (endK - startK) + 2` steps and `≤ 6 * B_E + 12 * n + 14` words,
emitting `out` on the append-only output stream such that:
- `out` is a valid walk from `order startK` to `order endK` (`endK < n`) or `endV` (`endK = n`),
- for every `x y : Fin n`, `edgeCount out x y = weightedEdgeCount (cs.flatMap (stripIds ·.2)) x y +
  edgeCount (((List.finRange n).filter (fun k ↦ startK ≤ k.val ∧ k.val < endK)).flatMap W) x y`.
-/
theorem batchAnchorEmitMachine_executesWithin {n : ℕ} (G : AdjArrayGraph n)
    (sp : SetupSplit n) (endV : Fin n) (hnPos : 0 < n)
    (hor : ∀ v : Fin n, sp.1 (sp.2.1 v) = v)
    (hseg : ∀ i : Fin n, ∀ hi : i.val + 1 < n,
      IsValidWalk (sp.2.2 i) (sp.1 i) (sp.1 ⟨i.val + 1, hi⟩))
    (hlast : IsValidWalk (sp.2.2 ⟨n - 1, Nat.sub_lt hnPos Nat.zero_lt_one⟩)
      (sp.1 ⟨n - 1, Nat.sub_lt hnPos Nat.zero_lt_one⟩) endV)
    (hWlen : ∑ i : Fin n, (sp.2.2 i).length ≤ 2 * n)
    {startK endK B_E : ℕ} (hsk : startK < endK) (hek : endK ≤ n)
    (cs : List (Fin n × List (IdEdge n)))
    (hBE : (cs.map fun c ↦ c.2.length).sum ≤ B_E)
    (hvalid : ∀ c ∈ cs, c.2 ≠ [] ∧ IsValidWalk (stripIdWeights c.2) c.1 c.1)
    (hodd : ∀ c ∈ cs, ∀ e ∈ c.2, Odd e.2.2.2)
    (htouch : ∀ c ∈ cs, ∃ e ∈ c.2, startK ≤ (sp.2.1 e.1).val ∧ (sp.2.1 e.1).val < endK) :
    ∃ (sf : BatchEmitState n) (out : List (Fin n × Fin n)),
      (batchAnchorEmitMachine n).ExecutesWithin G (sp, startK, endK, cs)
        (out.length + 10 * B_E + 2 * (endK - startK) + 2) (6 * B_E + 12 * n + 14) sf out ∧
      (∀ he : endK < n,
        IsValidWalk out (sp.1 ⟨startK, lt_of_lt_of_le hsk hek⟩) (sp.1 ⟨endK, he⟩)) ∧
      (endK = n → IsValidWalk out (sp.1 ⟨startK, lt_of_lt_of_le hsk hek⟩) endV) ∧
      (∀ x y : Fin n,
        edgeCount out x y =
          weightedEdgeCount (cs.flatMap fun c ↦ stripIds c.2) x y +
          edgeCount (((List.finRange n).filter
            fun k ↦ decide (startK ≤ k.val ∧ k.val < endK)).flatMap sp.2.2) x y) := by
  set order := sp.1
  set rank := sp.2.1
  set W := sp.2.2
  -- Part A: Stages 0–4 anchor & rotate every circuit in `cs` into `buckets`.
  have hanchorAll : ∀ (rem : List (Fin n × List (IdEdge n)))
      (bk : Fin n → List (WeightedEdge n)),
      (∀ c ∈ rem, c.2 ≠ [] ∧ IsValidWalk (stripIdWeights c.2) c.1 c.1) →
      (∀ c ∈ rem, ∀ e ∈ c.2, Odd e.2.2.2) →
      (∀ c ∈ rem, ∃ e ∈ c.2, startK ≤ (rank e.1).val ∧ (rank e.1).val < endK) →
      (rem.map fun c ↦ c.2.length).sum + (∑ i : Fin n, (bk i).length) ≤ B_E →
      (∀ i : Fin n, IsValidWalk (stripWeights (bk i)) (order i) (order i)) →
      (∀ i : Fin n, ∀ e ∈ bk i, Odd e.2.2) →
      (∀ i : Fin n, ¬ (startK ≤ i.val ∧ i.val < endK) → bk i = []) →
      let s0 : BatchEmitState n :=
        { order := order, rank := rank, W := W, startK := startK, endK := endK, stage := 0,
          remCircuits := rem, curId := [], revPre := [], revSuf := [], anchor := none,
          buckets := bk, curK := startK, expU := none, expV := none, expRem := 0,
          expFlip := false, curW := [] }
      ∃ (T : ℕ) (bk' : Fin n → List (WeightedEdge n)),
        T ≤ 2 * (rem.map fun c ↦ c.2.length).sum + 6 * rem.length + 1 ∧
        (batchAnchorEmitMachine n).run G T s0 =
          ({ s0 with stage := 5, remCircuits := [], buckets := bk', curK := startK }, []) ∧
        (∑ i : Fin n, (bk' i).length) =
          (rem.map fun c ↦ c.2.length).sum + (∑ i : Fin n, (bk i).length) ∧
        (∀ i : Fin n, IsValidWalk (stripWeights (bk' i)) (order i) (order i)) ∧
        (∀ i : Fin n, ∀ e ∈ bk' i, Odd e.2.2) ∧
        (∀ i : Fin n, ¬ (startK ≤ i.val ∧ i.val < endK) → bk' i = []) ∧
        (∀ x y : Fin n,
          (∑ i : Fin n, weightedEdgeCount (bk' i) x y) =
            (∑ i : Fin n, weightedEdgeCount (bk i) x y) +
              weightedEdgeCount (rem.flatMap fun c ↦ stripIds c.2) x y) ∧
        ∀ t ≤ T,
          (batchAnchorEmitMachine n).wordSize ((batchAnchorEmitMachine n).run G t s0).1 ≤
            6 * B_E + 12 * n + 14 := by
    intro rem
    induction rem with
    | nil =>
      intro bk _ _ _ hsum hbkW hbkOdd hbkOut
      let s0 : BatchEmitState n :=
        { order := order, rank := rank, W := W, startK := startK, endK := endK, stage := 0,
          remCircuits := [], curId := [], revPre := [], revSuf := [], anchor := none,
          buckets := bk, curK := startK, expU := none, expV := none, expRem := 0,
          expFlip := false, curW := [] }
      have hnot : (batchAnchorEmitMachine n).isHalted s0 = false := by
        simp [batchAnchorEmitMachine, s0]
      have hstep : (batchAnchorEmitMachine n).transition s0
          (G.answer ((batchAnchorEmitMachine n).query s0)) = ({ s0 with stage := 5 }, none) := by
        simp [batchAnchorEmitMachine, s0]
      refine ⟨1, bk, by omega, ?_, by simp, hbkW, hbkOdd, hbkOut, fun x y ↦ by simp,
        fun t ht ↦ ?_⟩
      · rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]; rfl
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
        · change (encodeBatchEmitState s0).length ≤ _
          rw [length_encodeBatchEmitState s0]
          simp only [s0, List.map_nil, List.sum_nil, List.length_nil] at hsum ⊢; omega
        · rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
          dsimp only
          change (encodeBatchEmitState { s0 with stage := 5 }).length ≤ _
          rw [length_encodeBatchEmitState]
          simp only [s0, List.map_nil, List.sum_nil, List.length_nil] at hsum ⊢; omega
    | cons c rest ih =>
      intro bk hvalR hoddR htouchR hsum hbkW hbkOdd hbkOut
      rcases c with ⟨r, C⟩
      obtain ⟨hCne, hCwalk⟩ := hvalR (r, C) List.mem_cons_self
      have hCodd : ∀ e ∈ C, Odd e.2.2.2 := hoddR (r, C) List.mem_cons_self
      have hCtouch : ∃ e ∈ C, startK ≤ (rank e.1).val ∧ (rank e.1).val < endK :=
        htouchR (r, C) List.mem_cons_self
      -- Split `C` at the FIRST edge `(a, b, eid, wt)` with `startK ≤ (rank a).val < endK`.
      have hsplitC : ∃ preId sufId : List (IdEdge n), ∃ a b : Fin n, ∃ eid wt : ℕ,
          C = preId ++ (a, b, eid, wt) :: sufId ∧
          (startK ≤ (rank a).val ∧ (rank a).val < endK) ∧
          ∀ e ∈ preId, ¬ (startK ≤ (rank e.1).val ∧ (rank e.1).val < endK) := by
        clear hCne hCwalk hCodd hvalR hoddR htouchR hsum
        induction C with
        | nil => obtain ⟨_, hm, _⟩ := hCtouch; exact (List.not_mem_nil hm).elim
        | cons e t ihC =>
          by_cases h : startK ≤ (rank e.1).val ∧ (rank e.1).val < endK
          · rcases e with ⟨a, b, eid, wt⟩
            exact ⟨[], t, a, b, eid, wt, rfl, h, fun _ hm ↦ (List.not_mem_nil hm).elim⟩
          · have hmem' : ∃ e' ∈ t, startK ≤ (rank e'.1).val ∧ (rank e'.1).val < endK := by
              obtain ⟨e', he', h'⟩ := hCtouch
              rcases List.mem_cons.mp he' with rfl | ht'
              · exact (h h').elim
              · exact ⟨e', ht', h'⟩
            obtain ⟨preId, sufId, a, b, eid, wt, rfl, hab, hpre⟩ := ihC hmem'
            refine ⟨e :: preId, sufId, a, b, eid, wt, rfl, hab, fun x hx ↦ ?_⟩
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact h
            · exact hpre x hx'
      obtain ⟨preId, sufId, a, b, eid, wt, hCeq, haIn, hpreOut⟩ := hsplitC
      have hlenC : C.length = preId.length + 1 + sufId.length := by
        rw [hCeq, List.length_append, List.length_cons]; omega
      let s0 : BatchEmitState n :=
        { order := order, rank := rank, W := W, startK := startK, endK := endK, stage := 0,
          remCircuits := (r, C) :: rest, curId := [], revPre := [], revSuf := [], anchor := none,
          buckets := bk, curK := startK, expU := none, expV := none, expRem := 0,
          expFlip := false, curW := [] }
      have hnot0 : (batchAnchorEmitMachine n).isHalted s0 = false := by
        simp [batchAnchorEmitMachine, s0]
      let s1 : BatchEmitState n := { s0 with stage := 1, remCircuits := rest, curId := C }
      have hstep0 : (batchAnchorEmitMachine n).transition s0
          (G.answer ((batchAnchorEmitMachine n).query s0)) = (s1, none) := by
        simp [batchAnchorEmitMachine, s0, s1]
      -- Stage 1: scan `preId` + hit `(a, b, eid, wt)` in `preId.length + 1` steps.
      have hst1 : ∀ (p : List (IdEdge n)) (rp : List (WeightedEdge n)),
          (∀ e ∈ p, ¬ (startK ≤ (rank e.1).val ∧ (rank e.1).val < endK)) →
          let stA : BatchEmitState n :=
            { s1 with curId := p ++ (a, b, eid, wt) :: sufId, revPre := rp }
          (batchAnchorEmitMachine n).run G (p.length + 1) stA =
            ({ s1 with
              stage := 2, anchor := some (rank a), curId := sufId,
              revPre := (stripIds p).reverse ++ rp, revSuf := [(a, b, wt)] }, []) ∧
          ∀ t ≤ p.length + 1,
            let st := ((batchAnchorEmitMachine n).run G t stA).1
            st.W = W ∧ st.remCircuits = rest ∧ st.buckets = bk ∧ st.curW = [] ∧
            st.curId.length + st.revPre.length + st.revSuf.length =
              p.length + 1 + sufId.length + rp.length := by
        intro p
        induction p with
        | nil =>
          intro rp _
          let stA : BatchEmitState n :=
            { s1 with curId := [] ++ (a, b, eid, wt) :: sufId, revPre := rp }
          have hnotA : (batchAnchorEmitMachine n).isHalted stA = false := by
            simp [batchAnchorEmitMachine, stA, s1]
          let stB : BatchEmitState n :=
            { s1 with
              stage := 2, anchor := some (rank a), curId := sufId,
              revPre := rp, revSuf := [(a, b, wt)] }
          have hstepA : (batchAnchorEmitMachine n).transition stA
              (G.answer ((batchAnchorEmitMachine n).query stA)) = (stB, none) := by
            simp [batchAnchorEmitMachine, stA, stB, s1, s0, haIn]
          refine ⟨?_, fun t ht ↦ ?_⟩
          · rw [List.length_nil, Nat.zero_add, StepMachine.run_succ_of_not_halted _ _ _ hnotA,
              hstepA]; change (stB, []) = _
            simp only [stB, stripIds_nil, List.reverse_nil, List.nil_append]; rfl
          · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using ht) with rfl | rfl
            · exact ⟨rfl, rfl, rfl, rfl, by
                change stA.curId.length + stA.revPre.length + stA.revSuf.length = _
                simp only [stA, s1, s0, List.nil_append, List.length_cons, List.length_nil]; omega⟩
            · rw [StepMachine.run_succ_of_not_halted _ _ _ hnotA, hstepA]
              exact ⟨rfl, rfl, rfl, rfl, by
                change stB.curId.length + stB.revPre.length + stB.revSuf.length = _
                simp only [stB, List.length_singleton, List.length_nil]; omega⟩
        | cons e t ihP =>
          intro rp hneAll
          rcases e with ⟨x, y, ei, w'⟩
          have hne0 : ¬ (startK ≤ (rank x).val ∧ (rank x).val < endK) :=
            hneAll (x, y, ei, w') List.mem_cons_self
          let stA : BatchEmitState n :=
            { s1 with curId := ((x, y, ei, w') :: t) ++ (a, b, eid, wt) :: sufId, revPre := rp }
          have hnotA : (batchAnchorEmitMachine n).isHalted stA = false := by
            simp [batchAnchorEmitMachine, stA, s1]
          let stB : BatchEmitState n :=
            { s1 with curId := t ++ (a, b, eid, wt) :: sufId, revPre := (x, y, w') :: rp }
          have hstepA : (batchAnchorEmitMachine n).transition stA
              (G.answer ((batchAnchorEmitMachine n).query stA)) = (stB, none) := by
            simp [batchAnchorEmitMachine, stA, stB, s1, s0, hne0]
          obtain ⟨hr, hsp⟩ := ihP ((x, y, w') :: rp) fun z hz ↦ hneAll z (List.mem_cons_of_mem _ hz)
          refine ⟨?_, fun t' ht' ↦ ?_⟩
          · rw [List.length_cons, Nat.add_right_comm,
              StepMachine.run_succ_of_not_halted _ _ _ hnotA, hstepA]
            dsimp only; rw [hr]
            simp [stripIds_cons, List.reverse_cons, List.append_assoc]
          · cases t' with
            | zero => exact ⟨rfl, rfl, rfl, rfl, by
                change stA.curId.length + stA.revPre.length + stA.revSuf.length = _
                simp only [stA, s1, s0, List.length_append, List.length_cons, List.length_nil]
                omega⟩
            | succ t'' =>
              rw [StepMachine.run_succ_of_not_halted _ _ _ hnotA, hstepA]
              dsimp only
              obtain ⟨a1, a2, a3, a4, a5⟩ := hsp t'' (by simp only [List.length_cons] at ht'; omega)
              dsimp only [stB, stA] at a1 a2 a3 a4 a5 ⊢
              refine ⟨a1, a2, a3, a4, ?_⟩
              simp only [List.length_cons] at a5 ⊢; omega
      -- Stage 2: strip `sufId` onto `revSuf` in `sufId.length + 1` steps.
      have hst2 : ∀ (sfL : List (IdEdge n)) (rs : List (WeightedEdge n)),
          let stA : BatchEmitState n :=
            { s1 with
              stage := 2, anchor := some (rank a), curId := sfL,
              revPre := (stripIds preId).reverse, revSuf := rs }
          (batchAnchorEmitMachine n).run G (sfL.length + 1) stA =
            ({ stA with stage := 3, curId := [], revSuf := (stripIds sfL).reverse ++ rs }, []) ∧
          ∀ t ≤ sfL.length + 1,
            let st := ((batchAnchorEmitMachine n).run G t stA).1
            st.W = W ∧ st.remCircuits = rest ∧ st.buckets = bk ∧ st.curW = [] ∧
            st.revPre = (stripIds preId).reverse ∧
            st.curId.length + st.revSuf.length = sfL.length + rs.length := by
        intro sfL
        induction sfL with
        | nil =>
          intro rs
          let stA : BatchEmitState n :=
            { s1 with
              stage := 2, anchor := some (rank a), curId := [],
              revPre := (stripIds preId).reverse, revSuf := rs }
          have hnotA : (batchAnchorEmitMachine n).isHalted stA = false := by
            simp [batchAnchorEmitMachine, stA]
          have hstepA : (batchAnchorEmitMachine n).transition stA
              (G.answer ((batchAnchorEmitMachine n).query stA)) =
              ({ stA with stage := 3 }, none) := by
            simp [batchAnchorEmitMachine, stA]
          refine ⟨?_, fun t ht ↦ ?_⟩
          · rw [List.length_nil, Nat.zero_add, StepMachine.run_succ_of_not_halted _ _ _ hnotA,
              hstepA]
            change ({ stA with stage := 3 }, []) = _
            simp only [stA, stripIds_nil, List.reverse_nil, List.nil_append]; rfl
          · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using ht) with rfl | rfl
            · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
            · rw [StepMachine.run_succ_of_not_halted _ _ _ hnotA, hstepA]
              exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        | cons e t ihS =>
          intro rs
          rcases e with ⟨x, y, ei, w'⟩
          let stA : BatchEmitState n :=
            { s1 with
              stage := 2, anchor := some (rank a), curId := (x, y, ei, w') :: t,
              revPre := (stripIds preId).reverse, revSuf := rs }
          have hnotA : (batchAnchorEmitMachine n).isHalted stA = false := by
            simp [batchAnchorEmitMachine, stA]
          let stB : BatchEmitState n := { stA with curId := t, revSuf := (x, y, w') :: rs }
          have hstepA : (batchAnchorEmitMachine n).transition stA
              (G.answer ((batchAnchorEmitMachine n).query stA)) = (stB, none) := by
            simp [batchAnchorEmitMachine, stA, stB]
          obtain ⟨hr, hsp⟩ := ihS ((x, y, w') :: rs)
          refine ⟨?_, fun t' ht' ↦ ?_⟩
          · rw [List.length_cons, Nat.add_right_comm,
              StepMachine.run_succ_of_not_halted _ _ _ hnotA, hstepA]
            dsimp only; rw [hr]
            simp [stripIds_cons, List.reverse_cons, List.append_assoc]
          · cases t' with
            | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
            | succ t'' =>
              rw [StepMachine.run_succ_of_not_halted _ _ _ hnotA, hstepA]
              dsimp only
              obtain ⟨a1, a2, a3, a4, a5, a6⟩ :=
                hsp t'' (by simp only [List.length_cons] at ht'; omega)
              dsimp only [stB, stA] at a1 a2 a3 a4 a5 a6 ⊢
              refine ⟨a1, a2, a3, a4, a5, ?_⟩
              simp only [List.length_cons] at a6 ⊢; omega
      obtain ⟨hr1, hsp1⟩ := hst1 preId [] hpreOut
      obtain ⟨hr2, hsp2⟩ := hst2 sufId [(a, b, wt)]
      let s2 : BatchEmitState n :=
        { s1 with
          stage := 2, anchor := some (rank a), curId := sufId,
          revPre := (stripIds preId).reverse, revSuf := [(a, b, wt)] }
      let s3 : BatchEmitState n :=
        { s1 with
          stage := 3, anchor := some (rank a), curId := [],
          revPre := (stripIds preId).reverse,
          revSuf := (stripIds ((a, b, eid, wt) :: sufId)).reverse }
      obtain ⟨hr3, hsp3⟩ := drain_revPre_run G s3 (rank a) rfl rfl (stripIds preId).reverse bk
      let bkMid := Function.update bk (rank a) (stripIds preId ++ bk (rank a))
      let s4 : BatchEmitState n := { s3 with stage := 4, revPre := [], buckets := bkMid }
      obtain ⟨hr4, hsp4⟩ := drain_revSuf_run G s4 (rank a) rfl rfl
        (stripIds ((a, b, eid, wt) :: sufId)).reverse bkMid
      let rotW : List (WeightedEdge n) :=
        stripIds ((a, b, eid, wt) :: sufId) ++ stripIds preId
      let bk1 := Function.update bk (rank a) (rotW ++ bk (rank a))
      have hbk1Eq : Function.update bkMid (rank a)
          ((stripIds ((a, b, eid, wt) :: sufId)).reverse.reverse ++ bkMid (rank a)) = bk1 := by
        funext i
        by_cases hi : i = rank a
        · subst hi; simp [bk1, bkMid, rotW, Function.update_self, List.append_assoc]
        · simp [bk1, bkMid, Function.update_of_ne hi]
      let Tcirc := 1 + (preId.length + 1) + (sufId.length + 1) + (preId.length + 1) +
        (sufId.length + 2)
      have hrotLen : rotW.length = C.length := by
        simp only [rotW, List.length_append, length_stripIds, List.length_cons]; omega
      have hsumBk1 : (∑ i : Fin n, (bk1 i).length) = (∑ i : Fin n, (bk i).length) + C.length := by
        have h := sum_update_length bk (rank a) (rotW ++ bk (rank a))
        dsimp only [bk1]; rw [List.length_append, hrotLen] at h; omega
      have hrotWalk : IsValidWalk (stripWeights rotW) (order (rank a)) (order (rank a)) := by
        rw [hor a]
        have hCsplit : stripIdWeights C =
            stripIdWeights preId ++ (a, b) :: stripIdWeights sufId := by
          rw [hCeq, stripIdWeights_append, stripIdWeights_cons]
        obtain ⟨hpreW, hsufW⟩ := isValidWalk_split_edge (hCsplit ▸ hCwalk)
        simp only [rotW, stripWeights_append, stripWeights_stripIds, stripIdWeights_cons]
        exact (IsValidWalk.cons hsufW).append hpreW
      have hrotOdd : ∀ e ∈ rotW, Odd e.2.2 := by
        intro e he
        simp only [rotW, List.mem_append, mem_stripIds_iff] at he
        rcases he with ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
        · exact hCodd e' (by rw [hCeq]; exact List.mem_append_right _ he')
        · exact hCodd e' (by rw [hCeq]; exact List.mem_append_left _ he')
      have hrotWC : ∀ x y : Fin n,
          weightedEdgeCount rotW x y = weightedEdgeCount (stripIds C) x y := by
        intro x y
        rw [hCeq, stripIds_append]
        simp only [rotW, weightedEdgeCount_append]
        omega
      have hbk1W : ∀ i : Fin n, IsValidWalk (stripWeights (bk1 i)) (order i) (order i) := by
        intro i; dsimp only [bk1]
        by_cases hi : i = rank a
        · subst hi; rw [Function.update_self, stripWeights_append]
          exact hrotWalk.append (hbkW (rank a))
        · rw [Function.update_of_ne hi]; exact hbkW i
      have hbk1Odd : ∀ i : Fin n, ∀ e ∈ bk1 i, Odd e.2.2 := by
        intro i e he; dsimp only [bk1] at he
        by_cases hi : i = rank a
        · subst hi; rw [Function.update_self, List.mem_append] at he
          exact he.elim (hrotOdd e) (hbkOdd (rank a) e)
        · rw [Function.update_of_ne hi] at he; exact hbkOdd i e he
      have hbk1Out : ∀ i : Fin n, ¬ (startK ≤ i.val ∧ i.val < endK) → bk1 i = [] := by
        intro i hiOut; dsimp only [bk1]
        have hne : i ≠ rank a := fun hEq ↦ hiOut (hEq ▸ haIn)
        rw [Function.update_of_ne hne]; exact hbkOut i hiOut
      have hbk1WC : ∀ x y : Fin n,
          (∑ i : Fin n, weightedEdgeCount (bk1 i) x y) =
            (∑ i : Fin n, weightedEdgeCount (bk i) x y) + weightedEdgeCount (stripIds C) x y := by
        intro x y
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (rank a)),
          ← Finset.add_sum_erase _
            (fun i ↦ weightedEdgeCount (bk i) x y) (Finset.mem_univ (rank a))]
        have hr : (∑ i ∈ Finset.univ.erase (rank a), weightedEdgeCount (bk1 i) x y) =
            ∑ i ∈ Finset.univ.erase (rank a), weightedEdgeCount (bk i) x y :=
          Finset.sum_congr rfl fun i hi ↦ by
            dsimp only [bk1]; rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        dsimp only [bk1]; rw [hr, Function.update_self, weightedEdgeCount_append, hrotWC x y]; omega
      have hsumRest : (rest.map fun c ↦ c.2.length).sum + (∑ i : Fin n, (bk1 i).length) ≤ B_E := by
        simp only [List.map_cons, List.sum_cons] at hsum; omega
      obtain ⟨Trest, bk', hTrestLe, hrIH, hsumBk', hbk'W, hbk'Odd, hbk'Out, hbk'WC, hspIH⟩ :=
        ih bk1 (fun c' hc' ↦ hvalR c' (List.mem_cons_of_mem _ hc'))
          (fun c' hc' ↦ hoddR c' (List.mem_cons_of_mem _ hc'))
          (fun c' hc' ↦ htouchR c' (List.mem_cons_of_mem _ hc'))
          hsumRest hbk1W hbk1Odd hbk1Out
      have hstep0' : (batchAnchorEmitMachine n).run G 1 s0 = (s1, []) := by
        rw [StepMachine.run_succ_of_not_halted _ _ _ hnot0, hstep0]; rfl
      have h1s : s1 = { s1 with curId := preId ++ (a, b, eid, wt) :: sufId, revPre := [] } := by
        simp [s1, s0, hCeq]
      have hstep1' : (batchAnchorEmitMachine n).run G (preId.length + 1) s1 = (s2, []) := by
        have h1 := hr1; rw [List.append_nil] at h1; rw [h1s]; exact h1
      have hstep2' : (batchAnchorEmitMachine n).run G (sufId.length + 1) s2 = (s3, []) := by
        have hrev : (stripIds sufId).reverse ++ [(a, b, wt)] =
            (stripIds ((a, b, eid, wt) :: sufId)).reverse := by
          rw [stripIds_cons, List.reverse_cons]
        have h2 := hr2; rw [hrev] at h2; exact h2
      have hstep3' : (batchAnchorEmitMachine n).run G (preId.length + 1) s3 = (s4, []) := by
        have h3 := hr3
        simp only [List.length_reverse, length_stripIds, List.reverse_reverse] at h3
        exact h3
      have hstep4' : (batchAnchorEmitMachine n).run G (sufId.length + 2) s4 =
          ({ s0 with remCircuits := rest, buckets := bk1 }, []) := by
        have h4 := hr4
        simp only [List.length_reverse, length_stripIds, List.length_cons, hbk1Eq] at h4
        exact h4
      have hr01 : (batchAnchorEmitMachine n).run G (1 + (preId.length + 1)) s0 = (s2, []) := by
        rw [StepMachine.run_add (batchAnchorEmitMachine n) G 1 _ s0, hstep0']; exact hstep1'
      have hr02 : (batchAnchorEmitMachine n).run G (1 + (preId.length + 1) + (sufId.length + 1))
          s0 = (s3, []) := by
        rw [StepMachine.run_add (batchAnchorEmitMachine n) G _ _ s0, hr01]; exact hstep2'
      have hr03 : (batchAnchorEmitMachine n).run G
          (1 + (preId.length + 1) + (sufId.length + 1) + (preId.length + 1)) s0 = (s4, []) := by
        rw [StepMachine.run_add (batchAnchorEmitMachine n) G _ _ s0, hr02]; exact hstep3'
      have hrunCirc : (batchAnchorEmitMachine n).run G Tcirc s0 =
          ({ s0 with remCircuits := rest, buckets := bk1 }, []) := by
        rw [StepMachine.run_add (batchAnchorEmitMachine n) G _ (sufId.length + 2) s0, hr03]
        exact hstep4'
      have hcsRestLe : rest.length ≤ (rest.map fun c ↦ c.2.length).sum :=
        length_le_sum_circuit_lens rest fun c' hc' ↦ (hvalR c' (List.mem_cons_of_mem _ hc')).1
      refine ⟨Tcirc + Trest, bk', ?_, ?_, ?_, hbk'W, hbk'Odd, hbk'Out, fun x y ↦ ?_,
        fun t ht ↦ ?_⟩
      · simp only [Tcirc, List.map_cons, List.sum_cons, List.length_cons]; omega
      · rw [StepMachine.run_add (batchAnchorEmitMachine n) G Tcirc Trest s0, hrunCirc]
        dsimp only; exact hrIH
      · simp only [List.map_cons, List.sum_cons]; omega
      · rw [hbk'WC x y, hbk1WC x y, List.flatMap_cons, weightedEdgeCount_append]; dsimp only; omega
      · by_cases h0 : t = 0
        · subst h0; change (encodeBatchEmitState s0).length ≤ _
          rw [length_encodeBatchEmitState s0]
          simp only [s0, List.map_cons, List.sum_cons, List.length_cons, List.length_nil] at hsum ⊢
          omega
        · by_cases h1 : t ≤ 1 + (preId.length + 1)
          · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ t by omega)
            rw [StepMachine.run_add (batchAnchorEmitMachine n) G 1 d s0, hstep0', h1s]
            set st : BatchEmitState n := ((batchAnchorEmitMachine n).run G d _).1
            change (encodeBatchEmitState st).length ≤ _
            rw [length_encodeBatchEmitState st]
            obtain ⟨a1, a2, a3, a4, a5⟩ := hsp1 d (by omega)
            dsimp only [st] at a1 a2 a3 a4 a5 ⊢; rw [a1, a2, a3, a4]
            simp only [List.length_nil, List.map_cons, List.sum_cons] at hsum a5 ⊢; omega
          · by_cases h2 : t ≤ 1 + (preId.length + 1) + (sufId.length + 1)
            · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show 1 + (preId.length + 1) ≤ t by omega)
              rw [StepMachine.run_add (batchAnchorEmitMachine n) G _ d s0, hr01]
              set st : BatchEmitState n := ((batchAnchorEmitMachine n).run G d s2).1
              change (encodeBatchEmitState st).length ≤ _
              rw [length_encodeBatchEmitState st]
              obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hsp2 d (by omega)
              dsimp only [st, s2] at a1 a2 a3 a4 a5 a6 ⊢; rw [a1, a2, a3, a4, a5]
              simp only [List.length_nil, List.length_reverse, length_stripIds,
                List.length_singleton, List.map_cons, List.sum_cons] at hsum a6 ⊢; omega
            · by_cases h3 : t ≤ 1 + (preId.length + 1) + (sufId.length + 1) + (preId.length + 1)
              · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le
                  (show 1 + (preId.length + 1) + (sufId.length + 1) ≤ t by omega)
                rw [StepMachine.run_add (batchAnchorEmitMachine n) G _ d s0, hr02]
                set st : BatchEmitState n := ((batchAnchorEmitMachine n).run G d s3).1
                change (encodeBatchEmitState st).length ≤ _
                rw [length_encodeBatchEmitState st]
                obtain ⟨a1, a2, a3, a4, a5, a6⟩ :=
                  hsp3 d (by simp only [List.length_reverse, length_stripIds]; omega)
                dsimp only [st, s3, s1, s0] at a1 a2 a3 a4 a5 a6 ⊢; rw [a1, a2, a3, a4, a5]
                simp only [List.length_nil, List.length_reverse, length_stripIds,
                  List.length_cons, List.map_cons, List.sum_cons] at hsum a6 ⊢; omega
              · by_cases h4 : t ≤ Tcirc
                · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le
                    (show 1 + (preId.length + 1) + (sufId.length + 1) + (preId.length + 1) ≤ t by
                      omega)
                  rw [StepMachine.run_add (batchAnchorEmitMachine n) G _ d s0, hr03]
                  set st : BatchEmitState n := ((batchAnchorEmitMachine n).run G d s4).1
                  change (encodeBatchEmitState st).length ≤ _
                  rw [length_encodeBatchEmitState st]
                  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hsp4 d (by
                    simp only [List.length_reverse, length_stripIds, List.length_cons]
                    dsimp only [Tcirc] at h4; omega)
                  have hsumMid : (∑ i : Fin n, (bkMid i).length) =
                      (∑ i : Fin n, (bk i).length) + preId.length := by
                    have h := sum_update_length bk (rank a) (stripIds preId ++ bk (rank a))
                    dsimp only [bkMid]; simp only [List.length_append, length_stripIds] at h; omega
                  dsimp only [st, s4, s3, s1, s0] at a1 a2 a3 a4 a5 a6 ⊢; rw [a1, a2, a3, a4, a5]
                  simp only [List.length_nil, List.length_reverse, length_stripIds,
                    List.length_cons, List.map_cons, List.sum_cons] at hsum a6 ⊢; omega
                · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show Tcirc ≤ t by omega)
                  rw [StepMachine.run_add (batchAnchorEmitMachine n) G Tcirc d s0, hrunCirc]
                  exact hspIH d (by omega)
  have hcsLenLe : cs.length ≤ B_E :=
    le_trans (length_le_sum_circuit_lens cs fun c hc ↦ (hvalid c hc).1) hBE
  obtain ⟨Tanc, bk, hTancLe, hrunAnc, hsumBk, hbkW, hbkOdd, hbkOut, hbkWC, hspAnc⟩ :=
    hanchorAll cs (fun _ ↦ []) hvalid hodd htouch (by simpa using hBE)
      (fun i ↦ by rw [stripWeights_nil]; exact IsValidWalk.nil (order i))
      (fun _ _ h ↦ (List.not_mem_nil h).elim) (fun _ _ ↦ rfl)
  simp only [List.length_nil, Finset.sum_const_zero, add_zero] at hsumBk
  -- Part B: Stages 5–7 stream `expandWeightedWalk (bk k) ++ W k` for `k = startK .. endK - 1`.
  let sMid : BatchEmitState n :=
    { order := order, rank := rank, W := W, startK := startK, endK := endK, stage := 5,
      remCircuits := [], curId := [], revPre := [], revSuf := [], anchor := none,
      buckets := bk, curK := startK, expU := none, expV := none, expRem := 0,
      expFlip := false, curW := [] }
  have hstreamOne : ∀ (k : Fin n), startK ≤ k.val → k.val < endK →
      ∀ (l : List (WeightedEdge n)) (st : BatchEmitState n),
        st.stage = 5 → st.order = order → st.rank = rank → st.W = W →
        st.startK = startK → st.endK = endK → st.curK = k.val →
        st.remCircuits = [] → st.curId = [] → st.revPre = [] → st.revSuf = [] → st.curW = [] →
        st.buckets k = l → (∀ e ∈ l, Odd e.2.2) →
        (∑ i : Fin n, (st.buckets i).length) ≤ B_E →
        ∃ sf : BatchEmitState n,
          let Tk := (expandWeightedWalk l).length + 2 * l.length + (W k).length + 2
          (batchAnchorEmitMachine n).run G Tk st = (sf, expandWeightedWalk l ++ W k) ∧
          sf.stage = 5 ∧ sf.order = order ∧ sf.rank = rank ∧ sf.W = W ∧
          sf.startK = startK ∧ sf.endK = endK ∧ sf.curK = k.val + 1 ∧
          sf.remCircuits = [] ∧ sf.curId = [] ∧ sf.revPre = [] ∧ sf.revSuf = [] ∧ sf.curW = [] ∧
          sf.buckets = Function.update st.buckets k [] ∧
          ∀ t ≤ Tk,
            (batchAnchorEmitMachine n).wordSize ((batchAnchorEmitMachine n).run G t st).1 ≤
              6 * B_E + 12 * n + 14 := by
    intro k hge hlt l
    induction l with
    | nil =>
      intro st hs ho hr hW hsk' hek' hck hrc hci hrp hrs hcw hbkK _ hsumB
      have hnot : (batchAnchorEmitMachine n).isHalted st = false := by
        simp [batchAnchorEmitMachine, hs]
      let s7 : BatchEmitState n := { st with stage := 7, curW := W k }
      have hstep : (batchAnchorEmitMachine n).transition st
          (G.answer ((batchAnchorEmitMachine n).query st)) = (s7, none) := by
        simp [batchAnchorEmitMachine, hs, hck, hek', hlt, k.isLt, hbkK, hW, s7]
      obtain ⟨hr7, hsp7⟩ := stage7_streamW_run G s7 rfl (W k)
      have hupd : Function.update st.buckets k [] = st.buckets := by
        funext i; by_cases hi : i = k
        · subst hi; rw [Function.update_self, hbkK]
        · rw [Function.update_of_ne hi]
      have hlenW : (W k).length ≤ 2 * n :=
        le_trans (Finset.single_le_sum (f := fun i ↦ (W i).length)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)) hWlen
      have hr1' : (batchAnchorEmitMachine n).run G 1 st = (s7, []) := by
        rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]; rfl
      refine ⟨{ s7 with stage := 5, curK := k.val + 1, curW := [] }, ?_, rfl, ho, hr, hW, hsk',
        hek', rfl, hrc, hci, hrp, hrs, rfl, hupd.symm, fun t ht ↦ ?_⟩
      · simp only [expandWeightedWalk_nil, List.length_nil, List.nil_append, mul_zero, zero_add]
        rw [show (W k).length + 2 = 1 + ((W k).length + 1) by omega,
          StepMachine.run_add (batchAnchorEmitMachine n) G 1 _ st, hr1']
        dsimp only; rw [List.nil_append, hr7]; simp only [s7, hck]; rfl
      · simp only [expandWeightedWalk_nil, List.length_nil, mul_zero, zero_add] at ht
        cases t with
        | zero =>
          change (encodeBatchEmitState st).length ≤ _
          rw [length_encodeBatchEmitState st, hW, hrc, hci, hrp, hrs, hcw]
          simp only [List.map_nil, List.sum_nil, List.length_nil]; omega
        | succ t' =>
          rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
          dsimp only
          have h1 := hsp7 t' (by omega)
          have h2 : (batchAnchorEmitMachine n).wordSize s7 ≤ 6 * B_E + 12 * n + 14 := by
            change (encodeBatchEmitState s7).length ≤ _
            rw [length_encodeBatchEmitState s7]
            simp only [s7, hW, hrc, hci, hrp, hrs, List.map_nil, List.sum_nil, List.length_nil]
            omega
          exact le_trans h1 h2
    | cons ed rest ih =>
      intro st hs ho hr hW hsk' hek' hck hrc hci hrp hrs hcw hbkK hoddL hsumB
      rcases ed with ⟨u, v, w⟩
      have hwOdd : Odd w := hoddL (u, v, w) List.mem_cons_self
      have hnot : (batchAnchorEmitMachine n).isHalted st = false := by
        simp [batchAnchorEmitMachine, hs]
      let bk1 := Function.update st.buckets k rest
      let s6 : BatchEmitState n :=
        { st with
          stage := 6, buckets := bk1, expU := some u, expV := some v,
          expRem := w, expFlip := false }
      have hstep : (batchAnchorEmitMachine n).transition st
          (G.answer ((batchAnchorEmitMachine n).query st)) = (s6, none) := by
        simp [batchAnchorEmitMachine, hs, hck, hek', hlt, k.isLt, hbkK, s6, bk1]
      obtain ⟨s5', hr6, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, hsp6⟩ :=
        stage6_expandEdge_run G s6 u v w hwOdd rfl rfl rfl rfl rfl
      have hsumBk1 : (∑ i : Fin n, (bk1 i).length) + 1 = ∑ i : Fin n, (st.buckets i).length := by
        have h := sum_update_length st.buckets k rest
        dsimp only [bk1]; rw [hbkK, List.length_cons] at h; omega
      obtain ⟨sf, hrRest, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, hspRest⟩ :=
        ih s5' a1 (a3.trans ho) (a4.trans hr) (a2.trans hW) (a5.trans hsk') (a6.trans hek')
          (a7.trans hck) (a9.trans hrc) (a10.trans hci) (a11.trans hrp) (a12.trans hrs)
          (a13.trans hcw) (by rw [a8]; dsimp only [s6, bk1]; exact Function.update_self _ _ _)
          (fun e he ↦ hoddL e (List.mem_cons_of_mem _ he)) (by rw [a8]; dsimp only [s6]; omega)
      have hupdEq : Function.update s5'.buckets k [] = Function.update st.buckets k [] := by
        rw [a8]; dsimp only [s6, bk1]; simp
      have hlenExp : (expandWeightedWalk ((u, v, w) :: rest)).length =
          w + (expandWeightedWalk rest).length := by
        rw [expandWeightedWalk_cons, List.length_append, length_expandEdge u v hwOdd]
      have hwsSt : (batchAnchorEmitMachine n).wordSize st ≤ 6 * B_E + 12 * n + 14 := by
        change (encodeBatchEmitState st).length ≤ _
        rw [length_encodeBatchEmitState st, hW, hrc, hci, hrp, hrs, hcw]
        simp only [List.map_nil, List.sum_nil, List.length_nil]; omega
      have hwsS6 : (batchAnchorEmitMachine n).wordSize s6 ≤ 6 * B_E + 12 * n + 14 := by
        change (encodeBatchEmitState s6).length ≤ _
        rw [length_encodeBatchEmitState s6]
        simp only [s6, hW, hrc, hci, hrp, hrs, hcw, List.map_nil, List.sum_nil, List.length_nil]
        omega
      have hrSt6 : (batchAnchorEmitMachine n).run G 1 st = (s6, []) := by
        rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]; rfl
      have hrSt5 : (batchAnchorEmitMachine n).run G (1 + (w + 1)) st = (s5', expandEdge u v w) := by
        rw [StepMachine.run_add (batchAnchorEmitMachine n) G 1 (w + 1) st, hrSt6]
        dsimp only; rw [hr6]; rfl
      refine ⟨sf, ?_, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13.trans hupdEq,
        fun t ht ↦ ?_⟩
      · rw [hlenExp, List.length_cons,
          show w + (expandWeightedWalk rest).length + 2 * (rest.length + 1) + (W k).length + 2 =
            1 + (w + 1) + ((expandWeightedWalk rest).length + 2 * rest.length + (W k).length + 2) by
            omega,
          StepMachine.run_add (batchAnchorEmitMachine n) G (1 + (w + 1)) _ st, hrSt5]
        dsimp only; rw [hrRest]; simp only [expandWeightedWalk_cons, List.append_assoc]; rfl
      · by_cases h0 : t = 0
        · subst h0; exact hwsSt
        · by_cases h1 : t ≤ 1 + (w + 1)
          · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ t by omega)
            rw [StepMachine.run_add (batchAnchorEmitMachine n) G 1 d st, hrSt6]
            dsimp only; rw [hsp6 d (by omega)]; exact hwsS6
          · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show 1 + (w + 1) ≤ t by omega)
            rw [StepMachine.run_add (batchAnchorEmitMachine n) G (1 + (w + 1)) d st, hrSt5]
            exact hspRest d (by rw [hlenExp, List.length_cons] at ht; omega)
  -- Iterate `hstreamOne` across `k = startK, ..., endK - 1`.
  have hstreamRange : ∀ (remK curK : ℕ) (st : BatchEmitState n),
      curK + remK = endK → startK ≤ curK →
      st.stage = 5 → st.order = order → st.rank = rank → st.W = W →
      st.startK = startK → st.endK = endK → st.curK = curK →
      st.remCircuits = [] → st.curId = [] → st.revPre = [] → st.revSuf = [] → st.curW = [] →
      (∀ i : Fin n, curK ≤ i.val → st.buckets i = bk i) →
      (∀ i : Fin n, i.val < curK → st.buckets i = []) →
      let ks := (List.finRange n).filter fun i ↦ decide (curK ≤ i.val ∧ i.val < endK)
      let outR := ks.flatMap fun i ↦ expandWeightedWalk (bk i) ++ W i
      let T_R := outR.length + 2 * (ks.map fun i ↦ (bk i).length).sum + 2 * remK + 1
      ∃ sf : BatchEmitState n,
        (batchAnchorEmitMachine n).run G T_R st = (sf, outR) ∧
        (batchAnchorEmitMachine n).isHalted sf = true ∧
        ∀ t ≤ T_R,
          (batchAnchorEmitMachine n).wordSize ((batchAnchorEmitMachine n).run G t st).1 ≤
            6 * B_E + 12 * n + 14 := by
    intro remK
    induction remK with
    | zero =>
      intro curK st hEq _ hs ho hr hW hsk' hek' hck hrc hci hrp hrs hcw hgeBk hltBk
      have hckEq : curK = endK := by omega
      subst hckEq
      have hnot : (batchAnchorEmitMachine n).isHalted st = false := by
        simp [batchAnchorEmitMachine, hs]
      have hstep : (batchAnchorEmitMachine n).transition st
          (G.answer ((batchAnchorEmitMachine n).query st)) = ({ st with stage := 8 }, none) := by
        simp [batchAnchorEmitMachine, hs, hck, hek']
      have hksNil :
          ((List.finRange n).filter fun i ↦ decide (curK ≤ i.val ∧ i.val < curK)) = [] := by
        rw [List.filter_eq_nil_iff]; intro i _; simp
      have hsumSt : (∑ i : Fin n, (st.buckets i).length) ≤ B_E := by
        have hle : ∑ i : Fin n, (st.buckets i).length ≤ ∑ i : Fin n, (bk i).length :=
          Finset.sum_le_sum fun i _ ↦ by
            by_cases h : curK ≤ i.val
            · rw [hgeBk i h]
            · rw [hltBk i (not_le.mp h)]; simp
        omega
      refine ⟨{ st with stage := 8 }, ?_, by simp [batchAnchorEmitMachine], fun t ht ↦ ?_⟩
      · simp only [hksNil, List.flatMap_nil, List.map_nil, List.sum_nil, List.length_nil,
          mul_zero, zero_add]
        rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]; rfl
      · simp only [hksNil, List.flatMap_nil, List.map_nil, List.sum_nil, List.length_nil] at ht
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega) with rfl | rfl
        · change (encodeBatchEmitState st).length ≤ _
          rw [length_encodeBatchEmitState st, hW, hrc, hci, hrp, hrs, hcw]
          simp only [List.map_nil, List.sum_nil, List.length_nil]; omega
        · rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
          dsimp only
          change (encodeBatchEmitState { st with stage := 8 }).length ≤ _
          rw [length_encodeBatchEmitState]
          simp only [hW, hrc, hci, hrp, hrs, hcw, List.map_nil, List.sum_nil, List.length_nil]
          omega
    | succ remK ih =>
      intro curK st hEq hgeS hs ho hr hW hsk' hek' hck hrc hci hrp hrs hcw hgeBk hltBk
      have hltE : curK < endK := by omega
      have hltN : curK < n := lt_of_lt_of_le hltE hek
      let k : Fin n := ⟨curK, hltN⟩
      have hsumSt : (∑ i : Fin n, (st.buckets i).length) ≤ B_E := by
        have hle : ∑ i : Fin n, (st.buckets i).length ≤ ∑ i : Fin n, (bk i).length :=
          Finset.sum_le_sum fun i _ ↦ by
            by_cases h : curK ≤ i.val
            · rw [hgeBk i h]
            · rw [hltBk i (not_le.mp h)]; simp
        omega
      obtain ⟨sNext, hr1, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, hsp1⟩ :=
        hstreamOne k hgeS hltE (bk k) st hs ho hr hW hsk' hek' hck hrc hci hrp hrs hcw
          (hgeBk k (le_refl _)) (hbkOdd k) hsumSt
      obtain ⟨sf, hrR, hhaltR, hspR⟩ := ih (curK + 1) sNext (by omega) (by omega) a1 a2 a3 a4 a5
        a6 a7 a8 a9 a10 a11 a12
        (fun i hi ↦ by
          have hne : i ≠ k := fun h ↦ by have := congrArg Fin.val h; simp only [k] at this; omega
          rw [a13, Function.update_of_ne hne]
          exact hgeBk i (by omega))
        (fun i hi ↦ by
          rw [a13]
          by_cases hik : i = k
          · subst hik; exact Function.update_self _ _ _
          · rw [Function.update_of_ne hik]
            have hne : i.val ≠ curK := fun h ↦ hik (Fin.ext h)
            exact hltBk i (by omega))
      have hksCons := filter_finRange_range_cons hltE hek
      let T1 := (expandWeightedWalk (bk k)).length + 2 * (bk k).length + (W k).length + 2
      let ksR := (List.finRange n).filter fun i ↦ decide (curK + 1 ≤ i.val ∧ i.val < endK)
      let outR := ksR.flatMap fun i ↦ expandWeightedWalk (bk i) ++ W i
      let TR := outR.length + 2 * (ksR.map fun i ↦ (bk i).length).sum + 2 * remK + 1
      have hTeq : ((k :: ksR).flatMap fun i ↦ expandWeightedWalk (bk i) ++ W i).length +
          2 * ((k :: ksR).map fun i ↦ (bk i).length).sum + 2 * (remK + 1) + 1 = T1 + TR := by
        simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, T1, TR,
          outR]
        omega
      refine ⟨sf, ?_, hhaltR, fun t ht ↦ ?_⟩
      · rw [hksCons, hTeq, StepMachine.run_add (batchAnchorEmitMachine n) G T1 TR st, hr1]
        dsimp only; rw [hrR]; simp only [List.flatMap_cons, List.append_assoc]; rfl
      · rw [hksCons, hTeq] at ht
        by_cases h1 : t ≤ T1
        · exact hsp1 t h1
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show T1 ≤ t by omega)
          rw [StepMachine.run_add (batchAnchorEmitMachine n) G T1 d st, hr1]
          exact hspR d (by dsimp only [TR, outR, ksR] at ht ⊢; omega)
  obtain ⟨sf, hrunStr, hhaltStr, hspStr⟩ := hstreamRange (endK - startK) startK sMid (by omega)
    (le_refl _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ _ ↦ rfl)
    (fun i hi ↦ hbkOut i (by omega))
  let ks := (List.finRange n).filter fun i ↦ decide (startK ≤ i.val ∧ i.val < endK)
  let out := ks.flatMap fun i ↦ expandWeightedWalk (bk i) ++ W i
  let Tstr := out.length + 2 * (ks.map fun i ↦ (bk i).length).sum + 2 * (endK - startK) + 1
  have hksSumLe : (ks.map fun i ↦ (bk i).length).sum ≤ B_E := by
    rw [sum_map_eq_sum_toFinset ks _ ((List.nodup_finRange n).filter _)]
    exact le_trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _) (by omega)
  have hinitEq : (batchAnchorEmitMachine n).init (sp, startK, endK, cs) =
      { order := order, rank := rank, W := W, startK := startK, endK := endK, stage := 0,
        remCircuits := cs, curId := [], revPre := [], revSuf := [], anchor := none,
        buckets := fun _ ↦ [], curK := startK, expU := none, expV := none, expRem := 0,
        expFlip := false, curW := [] } := rfl
  have hrunTot : (batchAnchorEmitMachine n).run G (Tanc + Tstr)
      ((batchAnchorEmitMachine n).init (sp, startK, endK, cs)) = (sf, out) := by
    rw [StepMachine.run_add (batchAnchorEmitMachine n) G Tanc Tstr _, hinitEq, hrunAnc]
    dsimp only; rw [hrunStr]; rfl
  have hspTot : ∀ t ≤ Tanc + Tstr,
      (batchAnchorEmitMachine n).wordSize
        ((batchAnchorEmitMachine n).run G t
          ((batchAnchorEmitMachine n).init (sp, startK, endK, cs))).1 ≤
      6 * B_E + 12 * n + 14 := by
    intro t ht
    by_cases h1 : t ≤ Tanc
    · rw [hinitEq]; exact hspAnc t h1
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show Tanc ≤ t by omega)
      rw [StepMachine.run_add (batchAnchorEmitMachine n) G Tanc d _, hinitEq, hrunAnc]
      exact hspStr d (by dsimp only [Tstr, out, ks] at ht ⊢; omega)
  -- Walk validity of `out` and edge count of `out`!
  have hwalkRange : ∀ (remK curK : ℕ), curK + remK = endK → ∀ hlt : curK < endK,
      let ksR := (List.finRange n).filter fun i ↦ decide (curK ≤ i.val ∧ i.val < endK)
      let outR := ksR.flatMap fun i ↦ expandWeightedWalk (bk i) ++ W i
      (∀ he : endK < n, IsValidWalk outR (order ⟨curK, lt_of_lt_of_le hlt hek⟩)
        (order ⟨endK, he⟩)) ∧
      (endK = n → IsValidWalk outR (order ⟨curK, lt_of_lt_of_le hlt hek⟩) endV) := by
    intro remK
    induction remK with
    | zero => intro curK hEq hlt; omega
    | succ remK ih =>
      intro curK hEq hlt
      have hltN : curK < n := lt_of_lt_of_le hlt hek
      let k : Fin n := ⟨curK, hltN⟩
      have hksCons := filter_finRange_range_cons hlt hek
      have hCwalkK : IsValidWalk (expandWeightedWalk (bk k)) (order k) (order k) :=
        isValidWalk_expandWeightedWalk (hbkW k) (hbkOdd k)
      cases remK with
      | zero =>
        have hendEq : curK + 1 = endK := by omega
        have hksNil : ((List.finRange n).filter
            fun i ↦ decide (curK + 1 ≤ i.val ∧ i.val < endK)) = [] := by
          rw [List.filter_eq_nil_iff]; intro i _; simp; omega
        refine ⟨fun he ↦ ?_, fun heN ↦ ?_⟩
        · simp only [hksCons, hksNil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          have hk1Lt : k.val + 1 < n := by dsimp only [k]; omega
          have h1 : IsValidWalk (W k) (order k) (order ⟨k.val + 1, hk1Lt⟩) := hseg k hk1Lt
          have hEqFin : (⟨k.val + 1, hk1Lt⟩ : Fin n) = ⟨endK, he⟩ := Fin.ext hendEq
          rw [hEqFin] at h1
          exact hCwalkK.append h1
        · simp only [hksCons, hksNil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          change IsValidWalk (expandWeightedWalk (bk k) ++ W k) (order k) endV
          have hkLast : k = ⟨n - 1, Nat.sub_lt hnPos Nat.zero_lt_one⟩ :=
            Fin.ext (by dsimp only [k]; omega)
          rw [hkLast]
          exact (hkLast ▸ hCwalkK).append hlast
      | succ remK' =>
        have hltNext : curK + 1 < endK := by omega
        have hltNextN : curK + 1 < n := lt_of_lt_of_le hltNext hek
        obtain ⟨ihLt, ihEq⟩ := ih (curK + 1) (by omega) hltNext
        have hWstep : IsValidWalk (W k) (order k) (order ⟨curK + 1, hltNextN⟩) := hseg k hltNextN
        refine ⟨fun he ↦ ?_, fun heN ↦ ?_⟩
        · simp only [hksCons, List.flatMap_cons]
          exact (hCwalkK.append hWstep).append (ihLt he)
        · simp only [hksCons, List.flatMap_cons]
          exact (hCwalkK.append hWstep).append (ihEq heN)
  obtain ⟨hwalkLt, hwalkEq⟩ := hwalkRange (endK - startK) startK (by omega) hsk
  have houtCnt : ∀ x y : Fin n,
      edgeCount out x y =
        weightedEdgeCount (cs.flatMap fun c ↦ stripIds c.2) x y +
        edgeCount (ks.flatMap W) x y := by
    intro x y
    have hsplitOut : ∀ l : List (Fin n),
        edgeCount (l.flatMap fun i ↦ expandWeightedWalk (bk i) ++ W i) x y =
          (l.map fun i ↦ weightedEdgeCount (bk i) x y).sum + edgeCount (l.flatMap W) x y := by
      intro l
      induction l with
      | nil => simp [edgeCount_nil]
      | cons i t ihL =>
        rw [List.flatMap_cons, List.flatMap_cons, edgeCount_append, edgeCount_append,
          edgeCount_append, edgeCount_expandWeightedWalk (hbkOdd i) x y, List.map_cons,
          List.sum_cons, ihL]
        omega
    rw [hsplitOut ks]
    have hsumKs : (ks.map fun i ↦ weightedEdgeCount (bk i) x y).sum =
        ∑ i : Fin n, weightedEdgeCount (bk i) x y := by
      rw [sum_map_eq_sum_toFinset ks _ ((List.nodup_finRange n).filter _)]
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hiNot ↦ ?_
      have hiOut : ¬ (startK ≤ i.val ∧ i.val < endK) := fun hIn ↦
        hiNot (List.mem_toFinset.mpr
          (List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hIn⟩))
      rw [hbkOut i hiOut, weightedEdgeCount_nil]
    rw [hsumKs, hbkWC x y]
    simp
  refine ⟨sf, out, (StepMachine.ExecutesWithin.mk hrunTot hhaltStr hspTot).mono (by omega)
    (le_refl _), hwalkLt, hwalkEq, houtCnt⟩

end BatchEmit

end Papers.arxiv_2608_19081
