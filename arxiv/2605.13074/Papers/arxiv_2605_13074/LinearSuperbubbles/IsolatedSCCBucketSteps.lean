module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Schmidt, Juha Harviainen,
   Corentin Moumard, Aleksandr Politov, Francisco Sena, Alexandru I. Tomescu, "Computing
   Ultrabubbles in Linear Time by Reduction to Weak Superbubbles in the Double Covering Graph",
   arXiv:2605.13074, https://arxiv.org/abs/2605.13074. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13074.LinearSuperbubbles.IsolatedSCCCactusSteps
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Engine 3c Word-RAM Steps (Phase 4a): 3-ECC Bucket Construction and Local Digraph Model

Defines the concrete per-3-ECC bucket lists (`compVertsOf`, `compIntEdgesOf`, `compQOutOf`,
`compQInOf`), the concrete local shortcut digraph `localDigraphOf` satisfying `LocalDigraphSpec`,
and the five `O(H.n + H.m)` Word-RAM bucket-emission / local-ID assignment passes feeding
`buildCSRFromPairs`:

* `Papers.«arxiv-2605.13074».emitVertBucketProg`: emits `(comp[x], x)` pairs (`O(H.n)`).
* `Papers.«arxiv-2605.13074».assignLocIdProg`: writes `locIdB[x] = idxOf x (compVertsOf i)`
  across all 3-ECCs in one pass (`O(H.n)`).
* `Papers.«arxiv-2605.13074».emitIntBucketProg`: emits `(comp[src e], e)` for internal arcs
  (`O(H.m)`).
* `Papers.«arxiv-2605.13074».emitQuotOutBucketProg`,
  `Papers.«arxiv-2605.13074».emitQuotInBucketProg`: emit `(Q.src q, q)` and `(Q.dst q, q)`
  pairs (`O(Q.m)`).
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.Algorithms.WordRAM.DFS Cslib.DataStructure
open Cslib.WordRAM Cslib.WordRAM.Realization StateTransitionSpec

/-! ### Concrete 3-ECC bucket lists and `localDigraphOf` (`LocalDigraphSpec`) -/

/-- Vertices of `H_dir` belonging to 3-ECC `i`, in increasing vertex-index order. -/
@[expose] def compVertsOf (H_dir : MultiDigraph) {numC : ℕ}
    (comp : Fin H_dir.n → Fin numC) (i : Fin numC) : List (Fin H_dir.n) :=
  (List.finRange H_dir.n).filter fun x => decide (comp x = i)

/-- Internal arcs of `H_dir` with both endpoints in 3-ECC `i`, in increasing arc-index order. -/
@[expose] def compIntEdgesOf (H_dir : MultiDigraph) {numC : ℕ}
    (comp : Fin H_dir.n → Fin numC) (i : Fin numC) : List (Fin H_dir.m) :=
  (List.finRange H_dir.m).filter fun e =>
    decide (comp (H_dir.src e) = i ∧ comp (H_dir.dst e) = i)

/-- Outgoing quotient edges at 3-ECC `i`, in increasing quotient-edge order. -/
@[expose] def compQOutOf (Q_dir : MultiDigraph) (i : Fin Q_dir.n) : List (Fin Q_dir.m) :=
  (List.finRange Q_dir.m).filter fun q => decide (Q_dir.src q = i)

/-- Incoming quotient edges at 3-ECC `i`, in increasing quotient-edge order. -/
@[expose] def compQInOf (Q_dir : MultiDigraph) (i : Fin Q_dir.n) : List (Fin Q_dir.m) :=
  (List.finRange Q_dir.m).filter fun q => decide (Q_dir.dst q = i)

theorem compVertsOf_nodup (H_dir : MultiDigraph) {numC : ℕ}
    (comp : Fin H_dir.n → Fin numC) (i : Fin numC) : (compVertsOf H_dir comp i).Nodup :=
  (List.nodup_finRange H_dir.n).filter _

theorem mem_compVertsOf_iff (H_dir : MultiDigraph) {numC : ℕ}
    (comp : Fin H_dir.n → Fin numC) (i : Fin numC) (x : Fin H_dir.n) :
    x ∈ compVertsOf H_dir comp i ↔ comp x = i := by
  simp [compVertsOf]

theorem compIntEdgesOf_nodup (H_dir : MultiDigraph) {numC : ℕ}
    (comp : Fin H_dir.n → Fin numC) (i : Fin numC) : (compIntEdgesOf H_dir comp i).Nodup :=
  (List.nodup_finRange H_dir.m).filter _

theorem mem_compIntEdgesOf_iff (H_dir : MultiDigraph) {numC : ℕ}
    (comp : Fin H_dir.n → Fin numC) (i : Fin numC) (e : Fin H_dir.m) :
    e ∈ compIntEdgesOf H_dir comp i ↔ comp (H_dir.src e) = i ∧ comp (H_dir.dst e) = i := by
  simp [compIntEdgesOf]

theorem compQOutOf_nodup (Q_dir : MultiDigraph) (i : Fin Q_dir.n) :
    (compQOutOf Q_dir i).Nodup :=
  (List.nodup_finRange Q_dir.m).filter _

theorem mem_compQOutOf_iff (Q_dir : MultiDigraph) (i : Fin Q_dir.n) (q : Fin Q_dir.m) :
    q ∈ compQOutOf Q_dir i ↔ Q_dir.src q = i := by
  simp [compQOutOf]

theorem compQInOf_nodup (Q_dir : MultiDigraph) (i : Fin Q_dir.n) :
    (compQInOf Q_dir i).Nodup :=
  (List.nodup_finRange Q_dir.m).filter _

theorem mem_compQInOf_iff (Q_dir : MultiDigraph) (i : Fin Q_dir.n) (q : Fin Q_dir.m) :
    q ∈ compQInOf Q_dir i ↔ Q_dir.dst q = i := by
  simp [compQInOf]

theorem compVertsOf_length_le (H_dir : MultiDigraph) {numC : ℕ}
    (comp : Fin H_dir.n → Fin numC) (i : Fin numC) :
    (compVertsOf H_dir comp i).length ≤ H_dir.n := by
  simpa [compVertsOf] using List.length_filter_le _ (List.finRange H_dir.n)

theorem compIntEdgesOf_length_le (H_dir : MultiDigraph) {numC : ℕ}
    (comp : Fin H_dir.n → Fin numC) (i : Fin numC) :
    (compIntEdgesOf H_dir comp i).length ≤ H_dir.m := by
  simpa [compIntEdgesOf] using List.length_filter_le _ (List.finRange H_dir.m)

theorem compQOutOf_length_le (Q_dir : MultiDigraph) (i : Fin Q_dir.n) :
    (compQOutOf Q_dir i).length ≤ Q_dir.m := by
  simpa [compQOutOf] using List.length_filter_le _ (List.finRange Q_dir.m)

theorem compQInOf_length_le (Q_dir : MultiDigraph) (i : Fin Q_dir.n) :
    (compQInOf Q_dir i).length ≤ Q_dir.m := by
  simpa [compQInOf] using List.length_filter_le _ (List.finRange Q_dir.m)

/-- Vertex-bucket pairs `(comp x, x)` embedded in `Fin H_dir.n × Fin H_dir.n` (`numC ≤ H_dir.n`). -/
@[expose] def vBuckPairs (H_dir : MultiDigraph) {numC : ℕ}
    (comp : Fin H_dir.n → Fin numC) (hle : numC ≤ H_dir.n) :
    List (Fin H_dir.n × Fin H_dir.n) :=
  (List.finRange H_dir.n).map fun x => (⟨(comp x).val, lt_of_lt_of_le (comp x).isLt hle⟩, x)

theorem length_vBuckPairs (H_dir : MultiDigraph) {numC : ℕ}
    (comp : Fin H_dir.n → Fin numC) (hle : numC ≤ H_dir.n) :
    (vBuckPairs H_dir comp hle).length = H_dir.n := by
  simp [vBuckPairs]

theorem adjFromPairs_vBuckPairs (H_dir : MultiDigraph) {numC : ℕ}
    (comp : Fin H_dir.n → Fin numC) (hle : numC ≤ H_dir.n) (i : Fin numC) :
    adjFromPairs H_dir.n (vBuckPairs H_dir comp hle) ⟨i.val, lt_of_lt_of_le i.isLt hle⟩ =
      compVertsOf H_dir comp i := by
  simp only [adjFromPairs_eq, vBuckPairs, compVertsOf, List.filter_map, List.map_map]
  have hfn : (fun x : Fin H_dir.n =>
      decide ((⟨(comp x).val, lt_of_lt_of_le (comp x).isLt hle⟩ : Fin H_dir.n) =
        ⟨i.val, lt_of_lt_of_le i.isLt hle⟩)) =
      (fun x : Fin H_dir.n => decide (comp x = i)) := by
    funext x; simp [Fin.ext_iff]
  simp only [Function.comp_def, hfn]; exact List.map_id' _

/-- Internal-arc bucket pairs `(comp (src e), e)` embedded in `Fin H_dir.m × Fin H_dir.m`. -/
@[expose] def intBuckPairs (H_dir : MultiDigraph) {numC : ℕ}
    (comp : Fin H_dir.n → Fin numC) (hle : numC ≤ H_dir.m) :
    List (Fin H_dir.m × Fin H_dir.m) :=
  ((List.finRange H_dir.m).filter fun e => decide (comp (H_dir.src e) = comp (H_dir.dst e))).map
    fun e => (⟨(comp (H_dir.src e)).val, lt_of_lt_of_le (comp (H_dir.src e)).isLt hle⟩, e)

theorem length_intBuckPairs_le (H_dir : MultiDigraph) {numC : ℕ}
    (comp : Fin H_dir.n → Fin numC) (hle : numC ≤ H_dir.m) :
    (intBuckPairs H_dir comp hle).length ≤ H_dir.m := by
  calc (intBuckPairs H_dir comp hle).length =
        ((List.finRange H_dir.m).filter fun e =>
          decide (comp (H_dir.src e) = comp (H_dir.dst e))).length := List.length_map _
    _ ≤ (List.finRange H_dir.m).length := List.length_filter_le _ _
    _ = H_dir.m := List.length_finRange

theorem adjFromPairs_intBuckPairs (H_dir : MultiDigraph) {numC : ℕ}
    (comp : Fin H_dir.n → Fin numC) (hle : numC ≤ H_dir.m) (i : Fin numC) :
    adjFromPairs H_dir.m (intBuckPairs H_dir comp hle) ⟨i.val, lt_of_lt_of_le i.isLt hle⟩ =
      compIntEdgesOf H_dir comp i := by
  simp only [adjFromPairs_eq, intBuckPairs, compIntEdgesOf, List.filter_map, List.map_map,
    List.filter_filter]
  have hfn : (fun e : Fin H_dir.m =>
      (decide ((⟨(comp (H_dir.src e)).val, lt_of_lt_of_le (comp (H_dir.src e)).isLt hle⟩ :
          Fin H_dir.m) = ⟨i.val, lt_of_lt_of_le i.isLt hle⟩) &&
        decide (comp (H_dir.src e) = comp (H_dir.dst e)))) =
      (fun e : Fin H_dir.m => decide (comp (H_dir.src e) = i ∧ comp (H_dir.dst e) = i)) := by
    funext e
    simp only [Fin.mk.injEq, Fin.val_inj]
    by_cases h1 : comp (H_dir.src e) = i <;> by_cases h2 : comp (H_dir.dst e) = i
    · simp [h1, h2]
    · simp [h1, h2, Ne.symm h2]
    · simp [h1]
    · simp [h1]
  simp only [Function.comp_def, hfn]; exact List.map_id' _

/-- Outgoing quotient-edge bucket pairs `(Q.src q, q)` embedded in `Fin N × Fin N`. -/
@[expose] def qOutBuckPairs (Q_dir : MultiDigraph) {N : ℕ}
    (hn : Q_dir.n ≤ N) (hm : Q_dir.m ≤ N) : List (Fin N × Fin N) :=
  (List.finRange Q_dir.m).map fun q =>
    (⟨(Q_dir.src q).val, lt_of_lt_of_le (Q_dir.src q).isLt hn⟩, ⟨q.val, lt_of_lt_of_le q.isLt hm⟩)

/-- Incoming quotient-edge bucket pairs `(Q.dst q, q)` embedded in `Fin N × Fin N`. -/
@[expose] def qInBuckPairs (Q_dir : MultiDigraph) {N : ℕ}
    (hn : Q_dir.n ≤ N) (hm : Q_dir.m ≤ N) : List (Fin N × Fin N) :=
  (List.finRange Q_dir.m).map fun q =>
    (⟨(Q_dir.dst q).val, lt_of_lt_of_le (Q_dir.dst q).isLt hn⟩, ⟨q.val, lt_of_lt_of_le q.isLt hm⟩)

theorem length_qOutBuckPairs (Q_dir : MultiDigraph) {N : ℕ}
    (hn : Q_dir.n ≤ N) (hm : Q_dir.m ≤ N) : (qOutBuckPairs Q_dir hn hm).length = Q_dir.m := by
  simp [qOutBuckPairs]

theorem length_qInBuckPairs (Q_dir : MultiDigraph) {N : ℕ}
    (hn : Q_dir.n ≤ N) (hm : Q_dir.m ≤ N) : (qInBuckPairs Q_dir hn hm).length = Q_dir.m := by
  simp [qInBuckPairs]

theorem adjFromPairs_qOutBuckPairs (Q_dir : MultiDigraph) {N : ℕ}
    (hn : Q_dir.n ≤ N) (hm : Q_dir.m ≤ N) (i : Fin Q_dir.n) :
    adjFromPairs N (qOutBuckPairs Q_dir hn hm) ⟨i.val, lt_of_lt_of_le i.isLt hn⟩ =
      (compQOutOf Q_dir i).map (fun q => ⟨q.val, lt_of_lt_of_le q.isLt hm⟩) := by
  simp only [adjFromPairs_eq, qOutBuckPairs, compQOutOf, List.filter_map, List.map_map]
  have hfn : (fun q : Fin Q_dir.m =>
      decide ((⟨(Q_dir.src q).val, lt_of_lt_of_le (Q_dir.src q).isLt hn⟩ : Fin N) =
        ⟨i.val, lt_of_lt_of_le i.isLt hn⟩)) =
      (fun q : Fin Q_dir.m => decide (Q_dir.src q = i)) := by
    funext q; simp [Fin.ext_iff]
  simp only [Function.comp_def, hfn]

theorem adjFromPairs_qInBuckPairs (Q_dir : MultiDigraph) {N : ℕ}
    (hn : Q_dir.n ≤ N) (hm : Q_dir.m ≤ N) (i : Fin Q_dir.n) :
    adjFromPairs N (qInBuckPairs Q_dir hn hm) ⟨i.val, lt_of_lt_of_le i.isLt hn⟩ =
      (compQInOf Q_dir i).map (fun q => ⟨q.val, lt_of_lt_of_le q.isLt hm⟩) := by
  simp only [adjFromPairs_eq, qInBuckPairs, compQInOf, List.filter_map, List.map_map]
  have hfn : (fun q : Fin Q_dir.m =>
      decide ((⟨(Q_dir.dst q).val, lt_of_lt_of_le (Q_dir.dst q).isLt hn⟩ : Fin N) =
        ⟨i.val, lt_of_lt_of_le i.isLt hn⟩)) =
      (fun q : Fin Q_dir.m => decide (Q_dir.dst q = i)) := by
    funext q; simp [Fin.ext_iff]
  simp only [Function.comp_def, hfn]

/-- For every outgoing quotient edge `q_out` at `i`, there is a unique incoming quotient edge
`q_in` at `i` in the same cactus cycle (`q_in ≠ q_out`). -/
theorem exists_unique_qIn_of_qOut {Q_dir : MultiDigraph} {hnl : ∀ e, Q_dir.src e ≠ Q_dir.dst e}
    (hscQ : Q_dir.IsStronglyConnected)
    (htriv : ∀ u v, (Q_dir.toMultiGraph hnl).ThreeEdgeConn u v → u = v)
    (T : DFSTree (Q_dir.toMultiGraph hnl)) {i : Fin Q_dir.n}
    {q_out : Fin Q_dir.m} (hso : Q_dir.src q_out = i) :
    let h2Q := isTwoEdgeConnected_toMultiGraph hnl hscQ
    ∃ q_in : Fin Q_dir.m, q_out ≠ q_in ∧
      cactusCycId h2Q htriv T q_in = cactusCycId h2Q htriv T q_out ∧
      Q_dir.dst q_in = i ∧
      ∀ q : Fin Q_dir.m, Q_dir.dst q = i →
        cactusCycId h2Q htriv T q = cactusCycId h2Q htriv T q_out → q = q_in := by
  let h2Q := isTwoEdgeConnected_toMultiGraph hnl hscQ
  let b := cactusCycId h2Q htriv T q_out
  have hb_nt : ¬T.IsTreeEdge b := cactusCycId_not_treeEdge h2Q htriv T q_out
  have hi_cyc : i ∈ cactusCycVerts h2Q htriv T b :=
    mem_cactusCycVerts_of_inc h2Q htriv T q_out i (Or.inl hso)
  obtain ⟨qo, qi, hne, hco, hci, hso', hdi', huniq⟩ :=
    cactusCycVerts_unique_in_out hscQ htriv T hb_nt hi_cyc
  have hqo_eq : q_out = qo := by
    rcases huniq q_out rfl (Or.inl hso) with h | h
    · exact h
    · exfalso; rw [h] at hso; exact hnl qi (hso.trans hdi'.symm)
  subst hqo_eq
  refine ⟨qi, hne, hci.trans hco.symm, hdi', fun q hdq hcq => ?_⟩
  rcases huniq q (hcq.trans hco) (Or.inr hdq) with h | h
  · exfalso; rw [h] at hdq; exact hnl q_out (hso'.trans hdq.symm)
  · exact h

/-- Unique incoming quotient edge at `i` matching `q_out` in its cactus cycle. -/
@[expose] noncomputable def matchQIn {Q_dir : MultiDigraph} {hnl : ∀ e, Q_dir.src e ≠ Q_dir.dst e}
    (hscQ : Q_dir.IsStronglyConnected)
    (htriv : ∀ u v, (Q_dir.toMultiGraph hnl).ThreeEdgeConn u v → u = v)
    (T : DFSTree (Q_dir.toMultiGraph hnl)) {i : Fin Q_dir.n}
    (q_out : Fin Q_dir.m) (hso : Q_dir.src q_out = i) : Fin Q_dir.m :=
  (exists_unique_qIn_of_qOut hscQ htriv T hso).choose

theorem matchQIn_spec {Q_dir : MultiDigraph} {hnl : ∀ e, Q_dir.src e ≠ Q_dir.dst e}
    (hscQ : Q_dir.IsStronglyConnected)
    (htriv : ∀ u v, (Q_dir.toMultiGraph hnl).ThreeEdgeConn u v → u = v)
    (T : DFSTree (Q_dir.toMultiGraph hnl)) {i : Fin Q_dir.n}
    (q_out : Fin Q_dir.m) (hso : Q_dir.src q_out = i) :
    let h2Q := isTwoEdgeConnected_toMultiGraph hnl hscQ
    let q_in := matchQIn hscQ htriv T q_out hso
    q_out ≠ q_in ∧
    cactusCycId h2Q htriv T q_in = cactusCycId h2Q htriv T q_out ∧
    Q_dir.dst q_in = i ∧
    ∀ q : Fin Q_dir.m, Q_dir.dst q = i →
      cactusCycId h2Q htriv T q = cactusCycId h2Q htriv T q_out → q = q_in :=
  (exists_unique_qIn_of_qOut hscQ htriv T hso).choose_spec

/-- Concrete local shortcut `MultiDigraph` `L(K_i)` built directly from `compVertsOf`,
`compIntEdgesOf`, and `compQOutOf` + `matchQIn`. -/
@[expose] noncomputable def localDigraphOf {H_dir : MultiDigraph}
    {hnl : ∀ e, H_dir.src e ≠ H_dir.dst e} {Q_dir : MultiDigraph}
    {comp : Fin H_dir.n → Fin Q_dir.n} {edgeMap : Fin Q_dir.m → Fin H_dir.m}
    (hQ : IsQuotientGraph H_dir hnl Q_dir comp edgeMap) (hscH : H_dir.IsStronglyConnected)
    (T : DFSTree (Q_dir.toMultiGraph hQ.no_loop)) (i : Fin Q_dir.n) : MultiDigraph where
  n := (compVertsOf H_dir comp i).length
  m := (compIntEdgesOf H_dir comp i).length + (compQOutOf Q_dir i).length
  src a :=
    let verts := compVertsOf H_dir comp i
    let ints := compIntEdgesOf H_dir comp i
    let qouts := compQOutOf Q_dir i
    if ha : a.val < ints.length then
      let e := ints[a.val]'ha
      have hmem : H_dir.src e ∈ verts :=
        (mem_compVertsOf_iff H_dir comp i _).mpr
          ((mem_compIntEdgesOf_iff H_dir comp i e).mp (List.getElem_mem ha)).1
      ⟨verts.idxOf (H_dir.src e), List.idxOf_lt_length_of_mem hmem⟩
    else
      have ha' : a.val - ints.length < qouts.length := by
        have := a.isLt; dsimp only [ints, qouts] at ha ⊢; omega
      let qo := qouts[a.val - ints.length]'ha'
      have hso : Q_dir.src qo = i :=
        (mem_compQOutOf_iff Q_dir i qo).mp (List.getElem_mem ha')
      have hmem : H_dir.src (edgeMap qo) ∈ verts :=
        (mem_compVertsOf_iff H_dir comp i _).mpr ((hQ.src_eq qo).symm.trans hso)
      ⟨verts.idxOf (H_dir.src (edgeMap qo)), List.idxOf_lt_length_of_mem hmem⟩
  dst a :=
    let verts := compVertsOf H_dir comp i
    let ints := compIntEdgesOf H_dir comp i
    let qouts := compQOutOf Q_dir i
    if ha : a.val < ints.length then
      let e := ints[a.val]'ha
      have hmem : H_dir.dst e ∈ verts :=
        (mem_compVertsOf_iff H_dir comp i _).mpr
          ((mem_compIntEdgesOf_iff H_dir comp i e).mp (List.getElem_mem ha)).2
      ⟨verts.idxOf (H_dir.dst e), List.idxOf_lt_length_of_mem hmem⟩
    else
      have ha' : a.val - ints.length < qouts.length := by
        have := a.isLt; dsimp only [ints, qouts] at ha ⊢; omega
      let qo := qouts[a.val - ints.length]'ha'
      have hso : Q_dir.src qo = i :=
        (mem_compQOutOf_iff Q_dir i qo).mp (List.getElem_mem ha')
      let qi := matchQIn (hQ.stronglyConnected hscH) (hQ.threeEdgeConn_trivial hscH) T qo hso
      have hdi : Q_dir.dst qi = i :=
        (matchQIn_spec (hQ.stronglyConnected hscH) (hQ.threeEdgeConn_trivial hscH) T qo hso).2.2.1
      have hmem : H_dir.dst (edgeMap qi) ∈ verts :=
        (mem_compVertsOf_iff H_dir comp i _).mpr ((hQ.dst_eq qi).symm.trans hdi)
      ⟨verts.idxOf (H_dir.dst (edgeMap qi)), List.idxOf_lt_length_of_mem hmem⟩

theorem localDigraphOf_src_int {H_dir : MultiDigraph} {hnl : ∀ e, H_dir.src e ≠ H_dir.dst e}
    {Q_dir : MultiDigraph} {comp : Fin H_dir.n → Fin Q_dir.n} {edgeMap : Fin Q_dir.m → Fin H_dir.m}
    (hQ : IsQuotientGraph H_dir hnl Q_dir comp edgeMap) (hscH : H_dir.IsStronglyConnected)
    (T : DFSTree (Q_dir.toMultiGraph hQ.no_loop)) (i : Fin Q_dir.n)
    {r : ℕ} (hr : r < (compIntEdgesOf H_dir comp i).length)
    (hrm : r < (localDigraphOf hQ hscH T i).m) :
    ((localDigraphOf hQ hscH T i).src ⟨r, hrm⟩).val =
      (compVertsOf H_dir comp i).idxOf (H_dir.src ((compIntEdgesOf H_dir comp i)[r]'hr)) := by
  dsimp only [localDigraphOf]; rw [dite_eq_left hr]

theorem localDigraphOf_dst_int {H_dir : MultiDigraph} {hnl : ∀ e, H_dir.src e ≠ H_dir.dst e}
    {Q_dir : MultiDigraph} {comp : Fin H_dir.n → Fin Q_dir.n} {edgeMap : Fin Q_dir.m → Fin H_dir.m}
    (hQ : IsQuotientGraph H_dir hnl Q_dir comp edgeMap) (hscH : H_dir.IsStronglyConnected)
    (T : DFSTree (Q_dir.toMultiGraph hQ.no_loop)) (i : Fin Q_dir.n)
    {r : ℕ} (hr : r < (compIntEdgesOf H_dir comp i).length)
    (hrm : r < (localDigraphOf hQ hscH T i).m) :
    ((localDigraphOf hQ hscH T i).dst ⟨r, hrm⟩).val =
      (compVertsOf H_dir comp i).idxOf (H_dir.dst ((compIntEdgesOf H_dir comp i)[r]'hr)) := by
  dsimp only [localDigraphOf]; rw [dite_eq_left hr]

theorem localDigraphOf_src_sc {H_dir : MultiDigraph} {hnl : ∀ e, H_dir.src e ≠ H_dir.dst e}
    {Q_dir : MultiDigraph} {comp : Fin H_dir.n → Fin Q_dir.n} {edgeMap : Fin Q_dir.m → Fin H_dir.m}
    (hQ : IsQuotientGraph H_dir hnl Q_dir comp edgeMap) (hscH : H_dir.IsStronglyConnected)
    (T : DFSTree (Q_dir.toMultiGraph hQ.no_loop)) (i : Fin Q_dir.n)
    {r : ℕ} (hr : r < (compQOutOf Q_dir i).length)
    (hrm : (compIntEdgesOf H_dir comp i).length + r < (localDigraphOf hQ hscH T i).m) :
    ((localDigraphOf hQ hscH T i).src ⟨(compIntEdgesOf H_dir comp i).length + r, hrm⟩).val =
      (compVertsOf H_dir comp i).idxOf (H_dir.src (edgeMap ((compQOutOf Q_dir i)[r]'hr))) := by
  dsimp only [localDigraphOf]
  rw [dite_eq_right (by omega)]
  simp only [Nat.add_sub_cancel_left]

theorem localDigraphOf_dst_sc {H_dir : MultiDigraph} {hnl : ∀ e, H_dir.src e ≠ H_dir.dst e}
    {Q_dir : MultiDigraph} {comp : Fin H_dir.n → Fin Q_dir.n} {edgeMap : Fin Q_dir.m → Fin H_dir.m}
    (hQ : IsQuotientGraph H_dir hnl Q_dir comp edgeMap) (hscH : H_dir.IsStronglyConnected)
    (T : DFSTree (Q_dir.toMultiGraph hQ.no_loop)) (i : Fin Q_dir.n)
    {r : ℕ} (hr : r < (compQOutOf Q_dir i).length)
    (hrm : (compIntEdgesOf H_dir comp i).length + r < (localDigraphOf hQ hscH T i).m) :
    ((localDigraphOf hQ hscH T i).dst ⟨(compIntEdgesOf H_dir comp i).length + r, hrm⟩).val =
      (compVertsOf H_dir comp i).idxOf (H_dir.dst (edgeMap (matchQIn (hQ.stronglyConnected hscH)
        (hQ.threeEdgeConn_trivial hscH) T ((compQOutOf Q_dir i)[r]'hr)
        ((mem_compQOutOf_iff Q_dir i _).mp (List.getElem_mem hr))))) := by
  dsimp only [localDigraphOf]
  rw [dite_eq_right (by omega)]
  simp only [Nat.add_sub_cancel_left]

/-- `localDigraphOf hQ hscH T i` satisfies `LocalDigraphSpec hQ hscH T i`. -/
noncomputable def localDigraphSpec_of {H_dir : MultiDigraph}
    {hnl : ∀ e, H_dir.src e ≠ H_dir.dst e} {Q_dir : MultiDigraph}
    {comp : Fin H_dir.n → Fin Q_dir.n} {edgeMap : Fin Q_dir.m → Fin H_dir.m}
    (hQ : IsQuotientGraph H_dir hnl Q_dir comp edgeMap) (hscH : H_dir.IsStronglyConnected)
    (T : DFSTree (Q_dir.toMultiGraph hQ.no_loop)) (i : Fin Q_dir.n) :
    LocalDigraphSpec hQ hscH T i (localDigraphOf hQ hscH T i) where
  vMap a := (compVertsOf H_dir comp i)[a.val]'a.isLt
  vMap_inj := fun _ _ h =>
    (List.nodup_iff_injective_getElem.mp (compVertsOf_nodup H_dir comp i)) h
  vMap_range x := by
    rw [← mem_compVertsOf_iff H_dir comp i x]
    constructor
    · intro hx; obtain ⟨k, hk, hke⟩ := List.getElem_of_mem hx; exact ⟨⟨k, hk⟩, hke⟩
    · rintro ⟨a, rfl⟩; exact List.getElem_mem a.isLt
  arcKind a :=
    let ints := compIntEdgesOf H_dir comp i
    let qouts := compQOutOf Q_dir i
    if ha : a.val < ints.length then Sum.inl (ints[a.val]'ha)
    else
      let qo := qouts[a.val - ints.length]'(by
        have := a.isLt; dsimp only [localDigraphOf, ints, qouts] at ha this ⊢; omega)
      Sum.inr (cactusCycId
        (isTwoEdgeConnected_toMultiGraph hQ.no_loop (hQ.stronglyConnected hscH))
        (hQ.threeEdgeConn_trivial hscH) T qo)
  internal_spec a e ha := by
    dsimp only at ha
    split_ifs at ha with hlt
    cases ha
    simp only [localDigraphOf, dite_eq_left hlt]
    exact ⟨List.getElem_idxOf _, List.getElem_idxOf _⟩
  internal_surj e hs hd := by
    have hmem : e ∈ compIntEdgesOf H_dir comp i :=
      (mem_compIntEdgesOf_iff H_dir comp i e).mpr ⟨hs, hd⟩
    obtain ⟨k, hk, hke⟩ := List.getElem_of_mem hmem
    refine ⟨⟨k, by dsimp [localDigraphOf]; omega⟩, ?_⟩
    dsimp only; rw [dite_eq_left hk]; exact congrArg Sum.inl hke
  shortcut_spec a b ha := by
    dsimp only at ha
    split_ifs at ha with hlt
    have hb : b = cactusCycId
        (isTwoEdgeConnected_toMultiGraph hQ.no_loop (hQ.stronglyConnected hscH))
        (hQ.threeEdgeConn_trivial hscH) T
        ((compQOutOf Q_dir i)[a.val - (compIntEdgesOf H_dir comp i).length]'(by
          have := a.isLt; dsimp [localDigraphOf] at this; omega)) := (Sum.inr.inj ha).symm
    subst hb
    set qo := (compQOutOf Q_dir i)[a.val - (compIntEdgesOf H_dir comp i).length]'(by
      have := a.isLt; dsimp [localDigraphOf] at this; omega)
    have hso : Q_dir.src qo = i :=
      (mem_compQOutOf_iff Q_dir i qo).mp (List.getElem_mem _)
    set qi := matchQIn (hQ.stronglyConnected hscH) (hQ.threeEdgeConn_trivial hscH) T qo hso
    have hm := matchQIn_spec (hQ.stronglyConnected hscH) (hQ.threeEdgeConn_trivial hscH) T qo hso
    refine ⟨cactusCycId_not_treeEdge _ _ T qo, qo, qi, hm.1, rfl, hm.2.1, ?_, ?_⟩
    · simp only [localDigraphOf, dite_eq_right hlt]; exact List.getElem_idxOf _
    · simp only [localDigraphOf, dite_eq_right hlt]; exact List.getElem_idxOf _
  shortcut_inj a₁ a₂ b h1 h2 := by
    dsimp only at h1 h2
    split_ifs at h1 with hl1
    split_ifs at h2 with hl2
    set ints := compIntEdgesOf H_dir comp i
    set qouts := compQOutOf Q_dir i
    have hi1 : a₁.val - ints.length < qouts.length := by
      have := a₁.isLt; dsimp only [localDigraphOf] at this
      dsimp only [ints, qouts] at hl1 ⊢; omega
    have hi2 : a₂.val - ints.length < qouts.length := by
      have := a₂.isLt; dsimp only [localDigraphOf] at this
      dsimp only [ints, qouts] at hl2 ⊢; omega
    set q1 := qouts[a₁.val - ints.length]'hi1
    set q2 := qouts[a₂.val - ints.length]'hi2
    have hc1 := Sum.inr.inj h1
    have hc2 := Sum.inr.inj h2
    have hscQ := hQ.stronglyConnected hscH
    have h2Q := isTwoEdgeConnected_toMultiGraph hQ.no_loop hscQ
    have htriv := hQ.threeEdgeConn_trivial hscH
    have hb_nt : ¬T.IsTreeEdge b := hc1 ▸ cactusCycId_not_treeEdge h2Q htriv T q1
    have hs1 : Q_dir.src q1 = i := (mem_compQOutOf_iff Q_dir i q1).mp (List.getElem_mem hi1)
    have hs2 : Q_dir.src q2 = i := (mem_compQOutOf_iff Q_dir i q2).mp (List.getElem_mem hi2)
    have hi_cyc : i ∈ cactusCycVerts h2Q htriv T b :=
      hc1 ▸ mem_cactusCycVerts_of_inc h2Q htriv T q1 i (Or.inl hs1)
    obtain ⟨qo, qi, _, _, _, _, hdi, huniq⟩ :=
      cactusCycVerts_unique_in_out hscQ htriv T hb_nt hi_cyc
    have hq1_eq : q1 = qo := (huniq q1 hc1 (Or.inl hs1)).resolve_right fun h =>
      hQ.no_loop qi (h ▸ hs1 |>.trans hdi.symm)
    have hq2_eq : q2 = qo := (huniq q2 hc2 (Or.inl hs2)).resolve_right fun h =>
      hQ.no_loop qi (h ▸ hs2 |>.trans hdi.symm)
    have hidx_eq : a₁.val - ints.length = a₂.val - ints.length :=
      congrArg Fin.val ((List.nodup_iff_injective_getElem.mp (compQOutOf_nodup Q_dir i))
        (a₁ := ⟨a₁.val - ints.length, hi1⟩) (a₂ := ⟨a₂.val - ints.length, hi2⟩)
        (hq1_eq.trans hq2_eq.symm))
    exact Fin.ext (by omega)
  shortcut_surj b hb_nt hi_cyc := by
    have hscQ := hQ.stronglyConnected hscH
    have h2Q := isTwoEdgeConnected_toMultiGraph hQ.no_loop hscQ
    have htriv := hQ.threeEdgeConn_trivial hscH
    obtain ⟨qo, _, _, hco, _, hso, _, _⟩ :=
      cactusCycVerts_unique_in_out hscQ htriv T hb_nt hi_cyc
    have hmem : qo ∈ compQOutOf Q_dir i := (mem_compQOutOf_iff Q_dir i qo).mpr hso
    obtain ⟨r, hr, hre⟩ := List.getElem_of_mem hmem
    refine ⟨⟨(compIntEdgesOf H_dir comp i).length + r, by dsimp only [localDigraphOf]; omega⟩, ?_⟩
    dsimp only
    rw [dite_eq_right (by omega)]
    simp only [Nat.add_sub_cancel_left, hre, hco]

/-- On indices `< (compIntEdgesOf H_dir comp i).length`, `localDigraphSpec_of.arcKind` returns the
corresponding internal arc `Sum.inl`. -/
theorem localDigraphSpec_of_arcKind_lt {H_dir : MultiDigraph}
    {hnl : ∀ e, H_dir.src e ≠ H_dir.dst e} {Q_dir : MultiDigraph}
    {comp : Fin H_dir.n → Fin Q_dir.n} {edgeMap : Fin Q_dir.m → Fin H_dir.m}
    (hQ : IsQuotientGraph H_dir hnl Q_dir comp edgeMap) (hscH : H_dir.IsStronglyConnected)
    (T : DFSTree (Q_dir.toMultiGraph hQ.no_loop)) (i : Fin Q_dir.n)
    (a : Fin (localDigraphOf hQ hscH T i).m)
    (ha : a.val < (compIntEdgesOf H_dir comp i).length) :
    (localDigraphSpec_of hQ hscH T i).arcKind a =
      Sum.inl ((compIntEdgesOf H_dir comp i)[a.val]'ha) := by
  dsimp only [localDigraphSpec_of]; rw [dite_eq_left ha]

/-- On shifted shortcut indices `(compIntEdgesOf H_dir comp i).length + r`,
`localDigraphSpec_of.arcKind` returns `Sum.inr (cactusCycId ... (compQOutOf Q_dir i)[r])`. -/
theorem localDigraphSpec_of_arcKind_ge {H_dir : MultiDigraph}
    {hnl : ∀ e, H_dir.src e ≠ H_dir.dst e} {Q_dir : MultiDigraph}
    {comp : Fin H_dir.n → Fin Q_dir.n} {edgeMap : Fin Q_dir.m → Fin H_dir.m}
    (hQ : IsQuotientGraph H_dir hnl Q_dir comp edgeMap) (hscH : H_dir.IsStronglyConnected)
    (T : DFSTree (Q_dir.toMultiGraph hQ.no_loop)) (i : Fin Q_dir.n)
    {r : ℕ} (hr : r < (compQOutOf Q_dir i).length) :
    (localDigraphSpec_of hQ hscH T i).arcKind
        ⟨(compIntEdgesOf H_dir comp i).length + r, by dsimp [localDigraphOf]; omega⟩ =
      Sum.inr (cactusCycId
        (isTwoEdgeConnected_toMultiGraph hQ.no_loop (hQ.stronglyConnected hscH))
        (hQ.threeEdgeConn_trivial hscH) T ((compQOutOf Q_dir i)[r]'hr)) := by
  dsimp only [localDigraphSpec_of]
  rw [dite_eq_right (by omega)]
  simp only [Nat.add_sub_cancel_left]

/-- When `2 ≤ Q_dir.n`, every `localDigraphOf hQ hscH T i` has `0 < n` and `0 < m`. -/
theorem localDigraphOf_pos {H_dir : MultiDigraph} {hnl : ∀ e, H_dir.src e ≠ H_dir.dst e}
    {Q_dir : MultiDigraph} {comp : Fin H_dir.n → Fin Q_dir.n}
    {edgeMap : Fin Q_dir.m → Fin H_dir.m}
    (hQ : IsQuotientGraph H_dir hnl Q_dir comp edgeMap) (hscH : H_dir.IsStronglyConnected)
    (T : DFSTree (Q_dir.toMultiGraph hQ.no_loop)) (h2 : 2 ≤ Q_dir.n) (i : Fin Q_dir.n) :
    0 < (localDigraphOf hQ hscH T i).n ∧ 0 < (localDigraphOf hQ hscH T i).m ∧
    0 < (compQOutOf Q_dir i).length := by
  have hn_pos : 0 < (compVertsOf H_dir comp i).length := by
    obtain ⟨x, hx⟩ := hQ.comp_surj i
    exact List.length_pos_of_mem ((mem_compVertsOf_iff H_dir comp i x).mpr hx)
  have hscQ := hQ.stronglyConnected hscH
  let j : Fin Q_dir.n := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hne : i ≠ j := fun h => by
    have hv := congrArg Fin.val h; dsimp only [j] at hv; split_ifs at hv <;> simp at hv <;> omega
  have htr : Relation.TransGen Q_dir.EdgeAll i j :=
    (Relation.reflTransGen_iff_eq_or_transGen.mp (hscQ i j)).resolve_left hne.symm
  obtain ⟨_, ⟨qo, hso, _⟩, _⟩ := Relation.TransGen.head'_iff.mp htr
  have hq_pos : 0 < (compQOutOf Q_dir i).length :=
    List.length_pos_of_mem ((mem_compQOutOf_iff Q_dir i qo).mpr hso)
  exact ⟨hn_pos, by dsimp [localDigraphOf]; omega, hq_pos⟩

/-! ### Subprogram 6: Vertex bucketing & local-ID assignment -/

/-- Emit `(compOfB[x], x)` into `vBuckPairB + 2*x`. -/
def emitVertBucketStep : (ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((compOfB, vBuckPairB), x) => do
    let c ← Memory.read (compOfB + x)
    Memory.write (vBuckPairB + x + x) c
    Memory.write (vBuckPairB + x + x + 1) x
    pure (x + 1)

/-- Realization precondition for `emitVertBucketStep`. -/
@[expose] def emitVertBucketSafe (w : ℕ) (d : (ℕ × ℕ) × ℕ) (_s : Memory.State) : Prop :=
  let ((compOfB, vBuckPairB), x) := d
  Fits w (compOfB + x) ∧ Fits w (vBuckPairB + 2 * x + 1) ∧ Fits w (x + 1)

theorem emitVertBucketStep_realizes :
    Realizes .exact emitVertBucketStep (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ)) emitVertBucketSafe (fun _ _ => 0) := by
  unfold emitVertBucketStep
  realize
  all_goals (
    rcases d with ⟨⟨cB, vB⟩, x⟩
    dsimp only [emitVertBucketSafe] at h ⊢
    first | exact h.1 | exact h.2.1.of_le (by omega))

/-- Iterated pass emitting `(cycleId, vertex)` bucket pairs for all vertices. -/
@[expose] def emitVertBucketProg : ((ℕ × ℕ) × ℕ) → Memory.Prog ℕ
  | (env, hn) => iterate emitVertBucketStep env hn 0

theorem emitVertBucketProg_realizes :
    Realizes .exact emitVertBucketProg (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => iterationSafe emitVertBucketStep emitVertBucketSafe w d.1 d.2 0 s)
      (fun _ _ => 0) := by
  unfold emitVertBucketProg
  realize [emitVertBucketStep_realizes]
  rcases d with ⟨env, hn⟩
  refine iterationSafe_map (step := emitVertBucketStep) (safe := emitVertBucketSafe) ?_ ?_ _ _ _ h
  · intro _; rfl
  · intro _ _ hx; exact hx

private theorem update_two_outside {mem : ℕ → ℕ} {a b c v1 v2 : ℕ}
    (h1 : a ≠ b) (h2 : a ≠ c) :
    Function.update (Function.update mem b v1) c v2 a = mem a := by
  rw [Function.update_of_ne h2, Function.update_of_ne h1]

private theorem iterate_succ_combine {δ σ : Type} {step : δ × σ → Memory.Prog σ}
    {safe : ℕ → δ × σ → Memory.State → Prop} {w : ℕ} {env : δ} {rem : ℕ} {a a1 : σ}
    {t t1 : Memory.State} {c1 c2 : ℕ}
    (hsafe1 : safe w (env, a) t)
    (hvh1 : (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t (step (env, a))))
    (hmc1 : memoryCost (step (env, a)) t ≤ c1)
    (hres1 : (Memory.spec 0).clientResult t (step (env, a)) = a1)
    (hst1 : (Memory.spec 0).clientState t (step (env, a)) = t1)
    (hih_safe : iterationSafe step safe w env rem a1 t1)
    (hih_vh : (Memory.spec w).ValidHistory t1
      ((Memory.spec w).clientHistory t1 (iterate step env rem a1)))
    (hih_mc : memoryCost (iterate step env rem a1) t1 ≤ c2) :
    iterationSafe step safe w env (rem + 1) a t ∧
    (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (iterate step env (rem + 1) a)) ∧
    memoryCost (iterate step env (rem + 1) a) t ≤ c1 + c2 ∧
    (Memory.spec 0).clientState t (iterate step env (rem + 1) a) =
      (Memory.spec 0).clientState t1 (iterate step env rem a1) :=
  ⟨⟨hsafe1, by rw [hres1, hst1]; exact hih_safe⟩,
    validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih_vh),
    by unfold iterate; rw [memoryCost_bind', hres1, hst1]; omega,
    by change (Memory.spec 0).clientState t (step (env, a) >>= iterate step env rem) = _
       rw [clientState_bind, hres1, hst1]⟩

theorem emitVertBucket_spec (H_dir : MultiDigraph) {numC : ℕ}
    (comp : Fin H_dir.n → Fin numC) (hle : numC ≤ H_dir.n)
    {w compOfB vBuckPairB : ℕ} (hd : compOfB + H_dir.n ≤ vBuckPairB)
    (hfit : Fits w (vBuckPairB + 2 * H_dir.n + 1))
    {s : Memory.State} (hfr : vBuckPairB + 2 * H_dir.n ≤ s.frontier)
    (hcomp : ∀ x : Fin H_dir.n, s.mem (compOfB + x.val) = (comp x).val) :
    let prog := emitVertBucketProg ((compOfB, vBuckPairB), H_dir.n)
    let t := (Memory.spec 0).clientState s prog
    iterationSafe emitVertBucketStep emitVertBucketSafe w (compOfB, vBuckPairB) H_dir.n 0 s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 3 * H_dir.n ∧
    t.frontier = s.frontier ∧
    PairsAt (vBuckPairs H_dir comp hle) vBuckPairB t.mem ∧
    (∀ a, a < vBuckPairB ∨ vBuckPairB + 2 * H_dir.n ≤ a → t.mem a = s.mem a) := by
  have hgo : ∀ (rem x : ℕ) (t : Memory.State) (_hx : x + rem = H_dir.n), t.frontier = s.frontier →
      (∀ q (hq : q < x),
        t.mem (vBuckPairB + q + q) = (comp ⟨q, by omega⟩).val ∧
        t.mem (vBuckPairB + q + q + 1) = q) →
      (∀ a, a < vBuckPairB ∨ vBuckPairB + 2 * H_dir.n ≤ a → t.mem a = s.mem a) →
      let prog := iterate emitVertBucketStep (compOfB, vBuckPairB) rem x
      let t' := (Memory.spec 0).clientState t prog
      iterationSafe emitVertBucketStep emitVertBucketSafe w (compOfB, vBuckPairB) rem x t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 3 * rem ∧
      t'.frontier = s.frontier ∧
      (∀ q (hq : q < H_dir.n),
        t'.mem (vBuckPairB + q + q) = (comp ⟨q, hq⟩).val ∧
        t'.mem (vBuckPairB + q + q + 1) = q) ∧
      (∀ a, a < vBuckPairB ∨ vBuckPairB + 2 * H_dir.n ≤ a → t'.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro x t hx hfr_t hdone hout
      refine ⟨trivial, validHistory_pure _ _ _, by simp [iterate, memoryCost_pure],
        by unfold iterate; rw [clientState_pure]; exact hfr_t,
        fun q hq => by unfold iterate; rw [clientState_pure]; exact hdone q (by omega),
        fun a ha => by unfold iterate; rw [clientState_pure]; exact hout a ha⟩
    | succ rem ih =>
      intro x t hx hfr_t hdone hout
      let xF : Fin H_dir.n := ⟨x, by omega⟩
      have hc_m : t.mem (compOfB + x) = (comp xF).val :=
        (hout _ (Or.inl (by omega))).trans (hcomp xF)
      have hsafe1 : emitVertBucketSafe w ((compOfB, vBuckPairB), x) t :=
        ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega)⟩
      set m1 := Function.update (Function.update t.mem (vBuckPairB + x + x) (comp xF).val)
        (vBuckPairB + x + x + 1) x
      set t1 : Memory.State := ⟨m1, t.frontier⟩
      have hres1 : (Memory.spec 0).clientResult t
          (emitVertBucketStep ((compOfB, vBuckPairB), x)) = x + 1 := by
        unfold emitVertBucketStep
        rw [clientResult_bind_read, hc_m, clientResult_bind_write, clientResult_bind_write,
          clientResult_pure]
      have hst1 : (Memory.spec 0).clientState t
          (emitVertBucketStep ((compOfB, vBuckPairB), x)) = t1 := by
        unfold emitVertBucketStep
        rw [clientState_bind_read, hc_m, clientState_bind_write, clientState_bind_write,
          clientState_pure]
      have hvh1 : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (emitVertBucketStep ((compOfB, vBuckPairB), x))) := by
        unfold emitVertBucketStep
        refine validHistory_read_bind (by omega) ?_; rw [hc_m]
        have := (comp xF).isLt
        exact validHistory_write_bind (by omega) (hfit.of_le (by omega))
          (validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega))
            (validHistory_pure _ _ _))
      have hmc1 : memoryCost (emitVertBucketStep ((compOfB, vBuckPairB), x)) t ≤ 3 := by
        unfold emitVertBucketStep
        rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hc_m,
          memoryCost_bind', memoryCost_write, clientState_write,
          memoryCost_bind', memoryCost_write, memoryCost_pure]
      have hdone1 : ∀ q (hq : q < x + 1),
          t1.mem (vBuckPairB + q + q) = (comp ⟨q, by omega⟩).val ∧
          t1.mem (vBuckPairB + q + q + 1) = q := by
        intro q hq
        by_cases hqx : q = x
        · subst hqx; dsimp only [t1, m1, xF]
          exact ⟨by rw [Function.update_of_ne (by omega), Function.update_self],
            by rw [Function.update_self]⟩
        · dsimp only [t1, m1]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hdone q (by omega)
      have hout1 : ∀ a, a < vBuckPairB ∨ vBuckPairB + 2 * H_dir.n ≤ a → t1.mem a = s.mem a :=
        fun a ha => (update_two_outside (by rcases ha with h | h <;> omega)
          (by rcases ha with h | h <;> omega)).trans (hout a ha)
      have hih := ih (x + 1) t1 (by omega) hfr_t hdone1 hout1
      obtain ⟨hs, hvh, hmc, hst⟩ :=
        iterate_succ_combine hsafe1 hvh1 hmc1 hres1 hst1 hih.1 hih.2.1 hih.2.2.1
      exact ⟨hs, hvh, by omega, by rw [hst]; exact hih.2.2.2⟩
  have hres := hgo H_dir.n 0 s (Nat.zero_add _) rfl (fun _ hq => by omega) (fun _ _ => rfl)
  refine ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, fun q hq => ?_, hres.2.2.2.2.2⟩
  have hq' : q < H_dir.n := by simpa [length_vBuckPairs] using hq
  have hget : (vBuckPairs H_dir comp hle)[q]'hq =
      (⟨(comp ⟨q, hq'⟩).val, lt_of_lt_of_le (comp ⟨q, hq'⟩).isLt hle⟩, ⟨q, hq'⟩) := by
    simp [vBuckPairs]
  rw [hget]; exact hres.2.2.2.2.1 q hq'

/-- Inner step of `assignLocIdProg`: set `locIdB[vElemB[p]] := t` and advance `(p + 1, t + 1)`. -/
def assignLocIdInnerStep : (ℕ × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((vElemB, locIdB), (p, t)) => do
    let x ← Memory.read (vElemB + p)
    Memory.write (locIdB + x) t
    pure (p + 1, t + 1)

/-- Realization precondition for `assignLocIdInnerStep`. -/
@[expose] def assignLocIdInnerSafe (w : ℕ) (d : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let ((vElemB, locIdB), (p, t)) := d
  let x := s.mem (vElemB + p)
  Fits w (vElemB + p) ∧ Fits w (locIdB + x) ∧ Fits w (p + 1) ∧ Fits w (t + 1)

theorem assignLocIdInnerStep_realizes :
    Realizes .exact assignLocIdInnerStep (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ)) assignLocIdInnerSafe (fun _ _ => 0) := by
  unfold assignLocIdInnerStep
  realize
  all_goals (
    rcases d with ⟨⟨veB, lB⟩, ⟨p, t⟩⟩
    dsimp only [assignLocIdInnerSafe] at h ⊢
    first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2)

/-- Outer step of `assignLocIdProg`: assign local IDs `0 .. n_i - 1` for all vertices in bucket `i`.
-/
def assignLocIdRowStep : ((ℕ × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | (((vOffB, vElemB), locIdB), i) => do
    let j0 ← Memory.read (vOffB + i)
    let j1 ← Memory.read (vOffB + i + 1)
    let _ ← iterate assignLocIdInnerStep (vElemB, locIdB) (j1 - j0) (j0, 0)
    pure (i + 1)

/-- Realization precondition for `assignLocIdRowStep`. -/
@[expose] def assignLocIdRowSafe (w : ℕ) (d : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let (((vOffB, vElemB), locIdB), i) := d
  let j0 := s.mem (vOffB + i)
  let j1 := s.mem (vOffB + i + 1)
  Fits w (vOffB + i + 1) ∧ Fits w (i + 1) ∧ j0 ≤ j1 ∧
  iterationSafe assignLocIdInnerStep assignLocIdInnerSafe w (vElemB, locIdB) (j1 - j0) (j0, 0) s

theorem assignLocIdRowStep_realizes :
    Realizes .exact assignLocIdRowStep (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ)) assignLocIdRowSafe (fun _ _ => 0) := by
  unfold assignLocIdRowStep
  realize [assignLocIdInnerStep_realizes]
  all_goals (
    rcases d with ⟨⟨⟨voB, veB⟩, lB⟩, i⟩
    dsimp only [assignLocIdRowSafe] at h ⊢
    first
    | exact h.1.of_le (by omega) | exact h.2.2.1
    | (refine iterationSafe_map (step := assignLocIdInnerStep) (safe := assignLocIdInnerSafe)
        ?_ ?_ _ _ _ h.2.2.2
       · intro _; rfl
       · intro ⟨_, _⟩ _ hx; exact hx))

/-- Iterated pass assigning contiguous local vertex IDs inside each cactus cycle. -/
@[expose] def assignLocIdProg : (((ℕ × ℕ) × ℕ) × ℕ) → Memory.Prog ℕ
  | (env, numC) => iterate assignLocIdRowStep env numC 0

theorem assignLocIdProg_realizes :
    Realizes .exact assignLocIdProg (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => iterationSafe assignLocIdRowStep assignLocIdRowSafe w d.1 d.2 0 s)
      (fun _ _ => 0) := by
  unfold assignLocIdProg
  realize [assignLocIdRowStep_realizes]
  rcases d with ⟨env, numC⟩
  refine iterationSafe_map (step := assignLocIdRowStep) (safe := assignLocIdRowSafe) ?_ ?_ _ _ _ h
  · intro _; rfl
  · intro _ _ hx; exact hx

theorem assignLocId_spec (H_dir : MultiDigraph) {numC : ℕ}
    (comp : Fin H_dir.n → Fin numC) (hle : numC ≤ H_dir.n)
    {w vOffB vElemB locIdB : ℕ}
    (hd1 : vOffB + H_dir.n + 1 ≤ locIdB) (hd2 : vElemB + H_dir.n ≤ locIdB)
    (hfit : Fits w (locIdB + H_dir.n + 1))
    {s : Memory.State} (hfr : locIdB + H_dir.n ≤ s.frontier)
    (hcsr : CSRAt (adjFromPairs H_dir.n (vBuckPairs H_dir comp hle)) vOffB vElemB s.mem) :
    let env := ((vOffB, vElemB), locIdB)
    let prog := assignLocIdProg (env, numC)
    let t := (Memory.spec 0).clientState s prog
    iterationSafe assignLocIdRowStep assignLocIdRowSafe w env numC 0 s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 2 * numC + 2 * H_dir.n ∧
    t.frontier = s.frontier ∧
    (∀ x : Fin H_dir.n, t.mem (locIdB + x.val) = (compVertsOf H_dir comp (comp x)).idxOf x) ∧
    (∀ a, a < locIdB ∨ locIdB + H_dir.n ≤ a → t.mem a = s.mem a) := by
  let adjV := adjFromPairs H_dir.n (vBuckPairs H_dir comp hle)
  have hfull_off : csrOffset adjV H_dir.n = H_dir.n := by
    rw [csrOffset_adjFromPairs_full, length_vBuckPairs]
  have hgo : ∀ (rem i : ℕ) (t : Memory.State), i + rem = numC → t.frontier = s.frontier →
      (∀ x : Fin H_dir.n, (comp x).val < i →
        t.mem (locIdB + x.val) = (compVertsOf H_dir comp (comp x)).idxOf x) →
      (∀ a, a < locIdB ∨ locIdB + H_dir.n ≤ a → t.mem a = s.mem a) →
      let env := ((vOffB, vElemB), locIdB)
      let prog := iterate assignLocIdRowStep env rem i
      let t' := (Memory.spec 0).clientState t prog
      iterationSafe assignLocIdRowStep assignLocIdRowSafe w env rem i t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 2 * rem + 2 * (csrOffset adjV numC - csrOffset adjV i) ∧
      t'.frontier = s.frontier ∧
      (∀ x : Fin H_dir.n, t'.mem (locIdB + x.val) = (compVertsOf H_dir comp (comp x)).idxOf x) ∧
      (∀ a, a < locIdB ∨ locIdB + H_dir.n ≤ a → t'.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro i t hi hfr_t hdone hout
      refine ⟨trivial, validHistory_pure _ _ _, by simp [iterate, memoryCost_pure],
        by unfold iterate; rw [clientState_pure]; exact hfr_t,
        fun x => by
          unfold iterate; rw [clientState_pure]
          exact hdone x (by have := (comp x).isLt; omega),
        fun a ha => by unfold iterate; rw [clientState_pure]; exact hout a ha⟩
    | succ rem ih =>
      intro i t hi hfr_t hdone hout
      let iF : Fin numC := ⟨i, by omega⟩
      let iH : Fin H_dir.n := ⟨i, by omega⟩
      have hadj_eq : adjV iH = compVertsOf H_dir comp iF :=
        adjFromPairs_vBuckPairs H_dir comp hle iF
      have hj0 : t.mem (vOffB + i) = csrOffset adjV i :=
        (hout _ (Or.inl (by omega))).trans (hcsr.1 i (by omega))
      have hj1 : t.mem (vOffB + i + 1) = csrOffset adjV (i + 1) :=
        (hout _ (Or.inl (by omega))).trans (hcsr.1 (i + 1) (by omega))
      have hsucc : csrOffset adjV (i + 1) = csrOffset adjV i + (adjV iH).length :=
        csrOffset_succ_fin' adjV iH
      have hoff_le : csrOffset adjV (i + 1) ≤ csrOffset adjV numC :=
        csrOffset_mono adjV (by omega)
      have hnum_le : csrOffset adjV numC ≤ H_dir.n :=
        le_trans (csrOffset_mono adjV hle) (le_of_eq hfull_off)
      -- Inner loop over `q = 0 .. (adjV iH).length - 1`
      have hinner : ∀ (r q : ℕ) (u : Memory.State) (_hq : q + r = (adjV iH).length),
          u.frontier = s.frontier →
          (∀ k (hk : k < q), u.mem (locIdB + ((adjV iH)[k]'(by omega)).val) = k) →
          (∀ x : Fin H_dir.n, (comp x).val < i →
            u.mem (locIdB + x.val) = (compVertsOf H_dir comp (comp x)).idxOf x) →
          (∀ a, a < locIdB ∨ locIdB + H_dir.n ≤ a → u.mem a = s.mem a) →
          let prog := iterate assignLocIdInnerStep (vElemB, locIdB) r (csrOffset adjV i + q, q)
          let u' := (Memory.spec 0).clientState u prog
          iterationSafe assignLocIdInnerStep assignLocIdInnerSafe w (vElemB, locIdB) r
            (csrOffset adjV i + q, q) u ∧
          (Memory.spec w).ValidHistory u ((Memory.spec w).clientHistory u prog) ∧
          memoryCost prog u ≤ 2 * r ∧
          u'.frontier = s.frontier ∧
          (∀ k (hk : k < (adjV iH).length), u'.mem (locIdB + ((adjV iH)[k]'hk).val) = k) ∧
          (∀ x : Fin H_dir.n, (comp x).val < i →
            u'.mem (locIdB + x.val) = (compVertsOf H_dir comp (comp x)).idxOf x) ∧
          (∀ a, a < locIdB ∨ locIdB + H_dir.n ≤ a → u'.mem a = s.mem a) := by
        intro r
        induction r with
        | zero =>
          intro q u hq hfr_u hloc_u hprev_u hout_u
          refine ⟨trivial, validHistory_pure _ _ _, by simp [iterate, memoryCost_pure],
            by unfold iterate; rw [clientState_pure]; exact hfr_u,
            fun k hk => by unfold iterate; rw [clientState_pure]; exact hloc_u k (by omega),
            fun x hx => by unfold iterate; rw [clientState_pure]; exact hprev_u x hx,
            fun a ha => by unfold iterate; rw [clientState_pure]; exact hout_u a ha⟩
        | succ r ihr =>
          intro q u hq hfr_u hloc_u hprev_u hout_u
          have hq_lt : q < (adjV iH).length := by omega
          set x := (adjV iH)[q]'hq_lt
          have hx_comp : comp x = iF :=
            (mem_compVertsOf_iff H_dir comp iF x).mp (hadj_eq ▸ List.getElem_mem hq_lt)
          have hx_m : u.mem (vElemB + (csrOffset adjV i + q)) = x.val :=
            (hout_u _ (Or.inl (by omega))).trans (by rw [← Nat.add_assoc]; exact hcsr.2 iH q hq_lt)
          have hsafe_in : assignLocIdInnerSafe w
              ((vElemB, locIdB), (csrOffset adjV i + q, q)) u := by
            dsimp only [assignLocIdInnerSafe]; rw [hx_m]; have := x.isLt
            exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
              hfit.of_le (by omega)⟩
          set u1 : Memory.State := ⟨Function.update u.mem (locIdB + x.val) q, u.frontier⟩
          have hres_in : (Memory.spec 0).clientResult u
              (assignLocIdInnerStep ((vElemB, locIdB), (csrOffset adjV i + q, q))) =
              (csrOffset adjV i + (q + 1), q + 1) := by
            unfold assignLocIdInnerStep
            rw [clientResult_bind_read, hx_m, clientResult_bind_write, clientResult_pure,
              Nat.add_assoc]
          have hst_in : (Memory.spec 0).clientState u
              (assignLocIdInnerStep ((vElemB, locIdB), (csrOffset adjV i + q, q))) = u1 := by
            unfold assignLocIdInnerStep
            rw [clientState_bind_read, hx_m, clientState_bind_write, clientState_pure]
          have hvh_in : (Memory.spec w).ValidHistory u
              ((Memory.spec w).clientHistory u
                (assignLocIdInnerStep ((vElemB, locIdB), (csrOffset adjV i + q, q)))) := by
            unfold assignLocIdInnerStep
            refine validHistory_read_bind (by omega) ?_; rw [hx_m]
            exact validHistory_write_bind (by have := x.isLt; omega) (hfit.of_le (by omega))
              (validHistory_pure _ _ _)
          have hmc_in : memoryCost
              (assignLocIdInnerStep ((vElemB, locIdB), (csrOffset adjV i + q, q))) u ≤ 2 := by
            unfold assignLocIdInnerStep
            rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hx_m,
              memoryCost_bind', memoryCost_write, memoryCost_pure]
          have hloc1 : ∀ k (hk : k < q + 1),
              u1.mem (locIdB + ((adjV iH)[k]'(by omega)).val) = k := by
            intro k hk
            by_cases hkq : k = q
            · subst hkq; dsimp only [u1]; exact Function.update_self _ _ _
            · have hnd : (adjV iH).Nodup := hadj_eq ▸ compVertsOf_nodup H_dir comp iF
              have hne_v : (adjV iH)[k]'(by omega) ≠ x := fun h =>
                hkq (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
                  (a₁ := ⟨k, by omega⟩) (a₂ := ⟨q, hq_lt⟩) h))
              dsimp only [u1]
              rw [Function.update_of_ne (fun h => hne_v (Fin.ext (by omega)))]
              exact hloc_u k (by omega)
          have hprev1 : ∀ y : Fin H_dir.n, (comp y).val < i →
              u1.mem (locIdB + y.val) = (compVertsOf H_dir comp (comp y)).idxOf y := fun y hy => by
            have hne : y ≠ x := fun h => by rw [h, hx_comp] at hy; dsimp only [iF] at hy; omega
            dsimp only [u1]
            rw [Function.update_of_ne (fun h => hne (Fin.ext (by omega)))]
            exact hprev_u y hy
          have hout1 : ∀ a, a < locIdB ∨ locIdB + H_dir.n ≤ a → u1.mem a = s.mem a :=
            fun a ha => by
              dsimp only [u1]
              rw [Function.update_of_ne (by have := x.isLt; rcases ha with h | h <;> omega)]
              exact hout_u a ha
          have hihr := ihr (q + 1) u1 (by omega) hfr_u hloc1 hprev1 hout1
          refine ⟨⟨hsafe_in, by rw [hres_in, hst_in]; exact hihr.1⟩,
            validHistory_bind_step hvh_in (by rw [hres_in, hst_in]; exact hihr.2.1),
            by unfold iterate; rw [memoryCost_bind', hres_in, hst_in]; have := hihr.2.2.1; omega,
            by unfold iterate; rw [clientState_bind, hres_in, hst_in]; exact hihr.2.2.2.1,
            by unfold iterate; rw [clientState_bind, hres_in, hst_in]; exact hihr.2.2.2.2.1,
            by unfold iterate; rw [clientState_bind, hres_in, hst_in]; exact hihr.2.2.2.2.2.1,
            by unfold iterate; rw [clientState_bind, hres_in, hst_in]; exact hihr.2.2.2.2.2.2⟩
      have hin0 := hinner (adjV iH).length 0 t (Nat.zero_add _) hfr_t (fun _ hk => by omega)
        hdone hout
      have hsub_eq : csrOffset adjV (i + 1) - csrOffset adjV i = (adjV iH).length := by omega
      have hadd0 : csrOffset adjV i + 0 = csrOffset adjV i := Nat.add_zero _
      rw [hadd0] at hin0
      set env := ((vOffB, vElemB), locIdB)
      set t1 := (Memory.spec 0).clientState t
        (iterate assignLocIdInnerStep (vElemB, locIdB) (adjV iH).length (csrOffset adjV i, 0))
      have hsafe1 : assignLocIdRowSafe w (env, i) t := by
        dsimp only [assignLocIdRowSafe, env]; rw [hj0, hj1, hsub_eq]
        exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), by omega, hin0.1⟩
      have hres1 : (Memory.spec 0).clientResult t (assignLocIdRowStep (env, i)) = i + 1 := by
        unfold assignLocIdRowStep
        rw [clientResult_bind_read, hj0, clientResult_bind_read, hj1, clientResult_bind,
          clientResult_pure]
      have hst1 : (Memory.spec 0).clientState t (assignLocIdRowStep (env, i)) = t1 := by
        unfold assignLocIdRowStep
        rw [clientState_bind_read, hj0, clientState_bind_read, hj1, hsub_eq, clientState_bind,
          clientState_pure]
      have hvh1 : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (assignLocIdRowStep (env, i))) := by
        unfold assignLocIdRowStep
        refine validHistory_read_bind (by omega) ?_; rw [hj0]
        refine validHistory_read_bind (by omega) ?_; rw [hj1, hsub_eq]
        exact validHistory_bind_step hin0.2.1 (validHistory_pure _ _ _)
      have hmc1 : memoryCost (assignLocIdRowStep (env, i)) t ≤ 2 + 2 * (adjV iH).length := by
        unfold assignLocIdRowStep
        rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hj0,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hj1, hsub_eq,
          memoryCost_bind', memoryCost_pure]
        have := hin0.2.2.1; omega
      have hdone1 : ∀ x : Fin H_dir.n, (comp x).val < i + 1 →
          t1.mem (locIdB + x.val) = (compVertsOf H_dir comp (comp x)).idxOf x := fun x hx => by
        by_cases hxi : (comp x).val = i
        · have hcx : comp x = iF := Fin.ext hxi
          have hx_in : x ∈ adjV iH := hadj_eq ▸ (mem_compVertsOf_iff H_dir comp iF x).mpr hcx
          obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hx_in
          have hk_idx : (compVertsOf H_dir comp (comp x)).idxOf x = k := by
            rw [hcx, ← hadj_eq, ← hkx]
            exact List.Nodup.idxOf_getElem (hadj_eq ▸ compVertsOf_nodup H_dir comp iF) k hk
          rw [hk_idx, ← hkx]; exact hin0.2.2.2.2.1 k hk
        · exact hin0.2.2.2.2.2.1 x (by omega)
      have hih := ih (i + 1) t1 (by omega) hin0.2.2.2.1 hdone1 hin0.2.2.2.2.2.2
      obtain ⟨hs, hvh, hmc, hst⟩ :=
        iterate_succ_combine hsafe1 hvh1 hmc1 hres1 hst1 hih.1 hih.2.1 hih.2.2.1
      exact ⟨hs, hvh, by omega, by rw [hst]; exact hih.2.2.2⟩
  have hres := hgo numC 0 s (Nat.zero_add _) rfl (fun _ h => by omega) (fun _ _ => rfl)
  have hnum_le : csrOffset adjV numC ≤ H_dir.n :=
    le_trans (csrOffset_mono adjV hle) (le_of_eq hfull_off)
  have h0 : csrOffset adjV 0 = 0 := rfl
  exact ⟨hres.1, hres.2.1, le_trans hres.2.2.1 (by omega), hres.2.2.2.1, hres.2.2.2.2.1,
    hres.2.2.2.2.2⟩

/-! ### Subprogram 7: Internal-arc and quotient-edge bucket emission -/

/-- Scan split arc `e`: if `comp[u] = comp[v]`, emit `(comp[u], e)` into `intPairB + 2*intM`. -/
def emitIntBucketStep : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (((hPairB, compOfB), intPairB), (e, intM)) => do
    let u ← Memory.read (hPairB + e + e)
    let v ← Memory.read (hPairB + e + e + 1)
    let cu ← Memory.read (compOfB + u)
    let cv ← Memory.read (compOfB + v)
    if cu = cv then do
      Memory.write (intPairB + intM + intM) cu
      Memory.write (intPairB + intM + intM + 1) e
      pure (e + 1, intM + 1)
    else pure (e + 1, intM)

/-- Realization precondition for `emitIntBucketStep`. -/
@[expose] def emitIntBucketSafe (w : ℕ) (d : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let (((hPairB, compOfB), intPairB), (e, intM)) := d
  let u := s.mem (hPairB + e + e)
  let v := s.mem (hPairB + e + e + 1)
  Fits w (hPairB + 2 * e + 1) ∧ Fits w (compOfB + u) ∧ Fits w (compOfB + v) ∧
  Fits w (intPairB + 2 * intM + 1) ∧ Fits w (e + 1) ∧ Fits w (intM + 1)

theorem emitIntBucketStep_realizes :
    Realizes .exact emitIntBucketStep (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ)) emitIntBucketSafe (fun _ _ => 0) := by
  unfold emitIntBucketStep
  realize
  all_goals (
    rcases d with ⟨⟨⟨hB, cB⟩, iB⟩, ⟨e, im⟩⟩
    dsimp only [emitIntBucketSafe] at h ⊢
    obtain ⟨h1, h2, h3, h4, _, _⟩ := h
    first
    | exact h1.of_le (by omega) | exact h2 | exact h3
    | exact h4.of_le (by omega))

/-- Iterated pass bucketing intra-cycle arcs by their cactus cycle ID. -/
@[expose] def emitIntBucketProg : (((ℕ × ℕ) × ℕ) × ℕ) → Memory.Prog (ℕ × ℕ)
  | (env, hm) => iterate emitIntBucketStep env hm (0, 0)

theorem emitIntBucketProg_realizes :
    Realizes .exact emitIntBucketProg (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s => iterationSafe emitIntBucketStep emitIntBucketSafe w d.1 d.2 (0, 0) s)
      (fun _ _ => 0) := by
  unfold emitIntBucketProg
  realize [emitIntBucketStep_realizes]
  rcases d with ⟨env, hm⟩
  refine iterationSafe_map (step := emitIntBucketStep) (safe := emitIntBucketSafe) ?_ ?_ _ _ _ h
  · intro _; rfl
  · intro _ _ hx; exact hx

theorem emitIntBucket_spec (H_dir : MultiDigraph) {numC : ℕ}
    (comp : Fin H_dir.n → Fin numC) (hle : numC ≤ H_dir.m)
    {w hPairB compOfB intPairB : ℕ}
    (hd1 : hPairB + 2 * H_dir.m ≤ intPairB) (hd2 : compOfB + H_dir.n ≤ intPairB)
    (hfit : Fits w (intPairB + 2 * H_dir.m + 1))
    {s : Memory.State} (hfr : intPairB + 2 * H_dir.m ≤ s.frontier)
    (hpairs : MultiPairsAt H_dir hPairB s.mem)
    (hcomp : ∀ x : Fin H_dir.n, s.mem (compOfB + x.val) = (comp x).val) :
    let env := ((hPairB, compOfB), intPairB)
    let prog := emitIntBucketProg (env, H_dir.m)
    let res := (Memory.spec 0).clientResult s prog
    let t := (Memory.spec 0).clientState s prog
    iterationSafe emitIntBucketStep emitIntBucketSafe w env H_dir.m (0, 0) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 6 * H_dir.m ∧
    res = (H_dir.m, (intBuckPairs H_dir comp hle).length) ∧
    t.frontier = s.frontier ∧
    PairsAt (intBuckPairs H_dir comp hle) intPairB t.mem ∧
    (∀ a, a < intPairB ∨ intPairB + 2 * H_dir.m ≤ a → t.mem a = s.mem a) := by
  let env := ((hPairB, compOfB), intPairB)
  let pref (k : ℕ) : List (Fin H_dir.m) :=
    ((List.finRange H_dir.m).take k).filter fun e =>
      decide (comp (H_dir.src e) = comp (H_dir.dst e))
  have hpref_le : ∀ k, (pref k).length ≤ k := fun k =>
    le_trans (List.length_filter_le _ _) (List.length_take_le _ _)
  have hgo : ∀ (rem e : ℕ) (t : Memory.State), e + rem = H_dir.m → t.frontier = s.frontier →
      (∀ q (hq : q < (pref e).length),
        t.mem (intPairB + q + q) = (comp (H_dir.src ((pref e)[q]'hq))).val ∧
        t.mem (intPairB + q + q + 1) = ((pref e)[q]'hq).val) →
      (∀ a, a < intPairB ∨ intPairB + 2 * H_dir.m ≤ a → t.mem a = s.mem a) →
      let prog := iterate emitIntBucketStep env rem (e, (pref e).length)
      let res := (Memory.spec 0).clientResult t prog
      let t' := (Memory.spec 0).clientState t prog
      iterationSafe emitIntBucketStep emitIntBucketSafe w env rem (e, (pref e).length) t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 6 * rem ∧
      res = (H_dir.m, (pref H_dir.m).length) ∧
      t'.frontier = s.frontier ∧
      (∀ q (hq : q < (pref H_dir.m).length),
        t'.mem (intPairB + q + q) = (comp (H_dir.src ((pref H_dir.m)[q]'hq))).val ∧
        t'.mem (intPairB + q + q + 1) = ((pref H_dir.m)[q]'hq).val) ∧
      (∀ a, a < intPairB ∨ intPairB + 2 * H_dir.m ≤ a → t'.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro e t he hfr_t hdone hout
      have he_eq : e = H_dir.m := by omega
      subst he_eq
      refine ⟨trivial, validHistory_pure _ _ _, by simp [iterate, memoryCost_pure],
        by simp [iterate, clientResult_pure],
        by unfold iterate; rw [clientState_pure]; exact hfr_t,
        fun q hq => by unfold iterate; rw [clientState_pure]; exact hdone q hq,
        fun a ha => by unfold iterate; rw [clientState_pure]; exact hout a ha⟩
    | succ rem ih =>
      intro e t he hfr_t hdone hout
      let eF : Fin H_dir.m := ⟨e, by omega⟩
      have hq_le : (pref e).length ≤ e := hpref_le e
      have hu_m : t.mem (hPairB + e + e) = (H_dir.src eF).val :=
        (hout _ (Or.inl (by omega))).trans (hpairs eF).1
      have hv_m : t.mem (hPairB + e + e + 1) = (H_dir.dst eF).val :=
        (hout _ (Or.inl (by omega))).trans (hpairs eF).2
      have hcu_m : t.mem (compOfB + (H_dir.src eF).val) = (comp (H_dir.src eF)).val :=
        (hout _ (Or.inl (by have := (H_dir.src eF).isLt; omega))).trans (hcomp (H_dir.src eF))
      have hcv_m : t.mem (compOfB + (H_dir.dst eF).val) = (comp (H_dir.dst eF)).val :=
        (hout _ (Or.inl (by have := (H_dir.dst eF).isLt; omega))).trans (hcomp (H_dir.dst eF))
      have hsafe1 : emitIntBucketSafe w (env, (e, (pref e).length)) t := by
        dsimp only [emitIntBucketSafe, env]; rw [hu_m, hv_m]
        have := (H_dir.src eF).isLt; have := (H_dir.dst eF).isLt
        exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
          hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega)⟩
      have hpref_succ : pref (e + 1) =
          pref e ++ if comp (H_dir.src eF) = comp (H_dir.dst eF) then [eF] else [] := by
        dsimp only [pref]
        have hlt : e < (List.finRange H_dir.m).length := by simp; omega
        rw [List.take_succ_eq_append_getElem hlt, List.filter_append, List.getElem_finRange]
        have hce : (Fin.cast (by simp) ⟨e, hlt⟩ : Fin H_dir.m) = eF := Fin.ext rfl
        rw [hce]; simp only [List.filter_cons, List.filter_nil]
        by_cases hs : comp (H_dir.src eF) = comp (H_dir.dst eF) <;> simp [hs]
      by_cases hsame : comp (H_dir.src eF) = comp (H_dir.dst eF)
      · have hval_eq : (comp (H_dir.src eF)).val = (comp (H_dir.dst eF)).val :=
          congrArg Fin.val hsame
        have hpref_eq : pref (e + 1) = pref e ++ [eF] := by rw [hpref_succ]; simp [hsame]
        have hlen_s : (pref (e + 1)).length = (pref e).length + 1 := by
          rw [hpref_eq, List.length_append, List.length_singleton]
        set q0 := (pref e).length
        set m1 := Function.update
          (Function.update t.mem (intPairB + q0 + q0) (comp (H_dir.src eF)).val)
          (intPairB + q0 + q0 + 1) e
        set t1 : Memory.State := ⟨m1, t.frontier⟩
        have hres1 : (Memory.spec 0).clientResult t (emitIntBucketStep (env, (e, q0))) =
            (e + 1, (pref (e + 1)).length) := by
          unfold emitIntBucketStep
          rw [clientResult_bind_read, hu_m, clientResult_bind_read, hv_m,
            clientResult_bind_read, hcu_m, clientResult_bind_read, hcv_m,
            ite_eq_left hval_eq, clientResult_bind_write, clientResult_bind_write,
            clientResult_pure, hlen_s]
        have hst1 : (Memory.spec 0).clientState t (emitIntBucketStep (env, (e, q0))) = t1 := by
          unfold emitIntBucketStep
          rw [clientState_bind_read, hu_m, clientState_bind_read, hv_m,
            clientState_bind_read, hcu_m, clientState_bind_read, hcv_m,
            ite_eq_left hval_eq, clientState_bind_write, clientState_bind_write,
            clientState_pure]
        have hvh1 : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (emitIntBucketStep (env, (e, q0)))) := by
          unfold emitIntBucketStep
          refine validHistory_read_bind (by omega) ?_; rw [hu_m]
          refine validHistory_read_bind (by omega) ?_; rw [hv_m]
          refine validHistory_read_bind (by have := (H_dir.src eF).isLt; omega) ?_; rw [hcu_m]
          refine validHistory_read_bind (by have := (H_dir.dst eF).isLt; omega) ?_; rw [hcv_m]
          rw [ite_eq_left hval_eq]
          have := (comp (H_dir.src eF)).isLt
          exact validHistory_write_bind (by omega) (hfit.of_le (by omega))
            (validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega))
              (validHistory_pure _ _ _))
        have hmc1 : memoryCost (emitIntBucketStep (env, (e, q0))) t ≤ 6 := by
          unfold emitIntBucketStep
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hu_m,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hv_m,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hcu_m,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hcv_m,
            ite_eq_left hval_eq, memoryCost_bind', memoryCost_write, clientState_write,
            memoryCost_bind', memoryCost_write, memoryCost_pure]
        have hdone1 : ∀ q (hq : q < (pref (e + 1)).length),
            t1.mem (intPairB + q + q) = (comp (H_dir.src ((pref (e + 1))[q]'hq))).val ∧
            t1.mem (intPairB + q + q + 1) = ((pref (e + 1))[q]'hq).val := by
          intro q hq
          by_cases hql : q < q0
          · have hget : (pref (e + 1))[q]'hq = (pref e)[q]'hql := by
              simp only [hpref_eq, List.getElem_append_left hql]
            rw [hget]; dsimp only [t1, m1]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hdone q hql
          · have hqq : q = q0 := by omega
            subst hqq
            have hget : (pref (e + 1))[q0]'hq = eF := by
              simp only [hpref_eq, q0, List.getElem_append_right le_rfl, Nat.sub_self,
                List.getElem_singleton]
            rw [hget]; dsimp only [t1, m1]
            exact ⟨by rw [Function.update_of_ne (by omega), Function.update_self],
              by rw [Function.update_self]⟩
        have hout1 : ∀ a, a < intPairB ∨ intPairB + 2 * H_dir.m ≤ a → t1.mem a = s.mem a :=
          fun a ha => (update_two_outside (by rcases ha with h | h <;> omega)
            (by rcases ha with h | h <;> omega)).trans (hout a ha)
        have hih := ih (e + 1) t1 (by omega) hfr_t hdone1 hout1
        refine ⟨⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
          validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.2.1),
          by unfold iterate; rw [memoryCost_bind', hres1, hst1]; have := hih.2.2.1; omega,
          by unfold iterate; rw [clientResult_bind, hres1, hst1]; exact hih.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.2⟩
      · have hval_ne : (comp (H_dir.src eF)).val ≠ (comp (H_dir.dst eF)).val :=
          fun h => hsame (Fin.ext h)
        have hpref_eq : pref (e + 1) = pref e := by rw [hpref_succ]; simp [hsame]
        have hres1 : (Memory.spec 0).clientResult t
            (emitIntBucketStep (env, (e, (pref e).length))) = (e + 1, (pref (e + 1)).length) := by
          unfold emitIntBucketStep
          rw [clientResult_bind_read, hu_m, clientResult_bind_read, hv_m,
            clientResult_bind_read, hcu_m, clientResult_bind_read, hcv_m,
            ite_eq_right hval_ne, clientResult_pure, hpref_eq]
        have hst1 : (Memory.spec 0).clientState t
            (emitIntBucketStep (env, (e, (pref e).length))) = t := by
          unfold emitIntBucketStep
          rw [clientState_bind_read, hu_m, clientState_bind_read, hv_m,
            clientState_bind_read, hcu_m, clientState_bind_read, hcv_m,
            ite_eq_right hval_ne, clientState_pure]
        have hvh1 : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (emitIntBucketStep (env, (e, (pref e).length)))) := by
          unfold emitIntBucketStep
          refine validHistory_read_bind (by omega) ?_; rw [hu_m]
          refine validHistory_read_bind (by omega) ?_; rw [hv_m]
          refine validHistory_read_bind (by have := (H_dir.src eF).isLt; omega) ?_; rw [hcu_m]
          refine validHistory_read_bind (by have := (H_dir.dst eF).isLt; omega) ?_; rw [hcv_m]
          rw [ite_eq_right hval_ne]; exact validHistory_pure _ _ _
        have hmc1 : memoryCost (emitIntBucketStep (env, (e, (pref e).length))) t ≤ 6 := by
          unfold emitIntBucketStep
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hu_m,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hv_m,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hcu_m,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hcv_m,
            ite_eq_right hval_ne, memoryCost_pure]; omega
        have hih := ih (e + 1) t (by omega) hfr_t (by simpa only [hpref_eq] using hdone) hout
        refine ⟨⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
          validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.2.1),
          by unfold iterate; rw [memoryCost_bind', hres1, hst1]; have := hih.2.2.1; omega,
          by unfold iterate; rw [clientResult_bind, hres1, hst1]; exact hih.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.2⟩
  have hfull : (pref H_dir.m).length = (intBuckPairs H_dir comp hle).length := by
    simp only [pref, intBuckPairs, List.length_map]
    rw [List.take_of_length_le (by simp)]
  have h0 : (pref 0).length = 0 := by simp [pref]
  have hres := hgo H_dir.m 0 s (Nat.zero_add _) rfl (fun _ hq => by simp [pref] at hq)
    (fun _ _ => rfl)
  simp only [h0] at hres
  refine ⟨hres.1, hres.2.1, hres.2.2.1, by rw [← hfull]; exact hres.2.2.2.1,
    hres.2.2.2.2.1, fun q hq => ?_, hres.2.2.2.2.2.2⟩
  have hqp : q < (pref H_dir.m).length := hfull ▸ hq
  have hget : (intBuckPairs H_dir comp hle)[q]'hq =
      (⟨(comp (H_dir.src ((pref H_dir.m)[q]'hqp))).val,
        lt_of_lt_of_le (comp (H_dir.src ((pref H_dir.m)[q]'hqp))).isLt hle⟩,
       (pref H_dir.m)[q]'hqp) := by
    have hfl : pref H_dir.m =
        (List.finRange H_dir.m).filter fun e =>
          decide (comp (H_dir.src e) = comp (H_dir.dst e)) := by
      dsimp only [pref]; rw [List.take_of_length_le (by simp)]
    simp only [intBuckPairs, List.getElem_map, ← hfl]
  rw [hget]; exact hres.2.2.2.2.2.1 q hqp

/-- Emit `(qPairB[2*q + epOff], q)` into `outPairB + 2*q` (`epOff = 0` for `src`, `1` for `dst`).
-/
def emitQuotEpBucketStep : ((ℕ × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | (((qPairB, outPairB), epOff), q) => do
    let u ← Memory.read (qPairB + q + q + epOff)
    Memory.write (outPairB + q + q) u
    Memory.write (outPairB + q + q + 1) q
    pure (q + 1)

/-- Realization precondition for `emitQuotEpBucketStep`. -/
@[expose] def emitQuotEpBucketSafe (w : ℕ) (d : ((ℕ × ℕ) × ℕ) × ℕ) (_s : Memory.State) : Prop :=
  let (((qPairB, outPairB), epOff), q) := d
  Fits w (qPairB + 2 * q + epOff) ∧ Fits w (outPairB + 2 * q + 1) ∧ Fits w (q + 1)

theorem emitQuotEpBucketStep_realizes :
    Realizes .exact emitQuotEpBucketStep (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ)) emitQuotEpBucketSafe (fun _ _ => 0) := by
  unfold emitQuotEpBucketStep
  realize
  all_goals (
    rcases d with ⟨⟨⟨qB, oB⟩, off⟩, q⟩
    dsimp only [emitQuotEpBucketSafe] at h ⊢
    first | exact h.1.of_le (by omega) | exact h.2.1.of_le (by omega))

/-- Iterated pass bucketing quotient-graph arc endpoints by cactus cycle ID. -/
@[expose] def emitQuotEpBucketProg : (((ℕ × ℕ) × ℕ) × ℕ) → Memory.Prog ℕ
  | (env, qM) => iterate emitQuotEpBucketStep env qM 0

theorem emitQuotEpBucketProg_realizes :
    Realizes .exact emitQuotEpBucketProg (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => iterationSafe emitQuotEpBucketStep emitQuotEpBucketSafe w d.1 d.2 0 s)
      (fun _ _ => 0) := by
  unfold emitQuotEpBucketProg
  realize [emitQuotEpBucketStep_realizes]
  rcases d with ⟨env, qM⟩
  refine iterationSafe_map (step := emitQuotEpBucketStep) (safe := emitQuotEpBucketSafe)
    ?_ ?_ _ _ _ h
  · intro _; rfl
  · intro _ _ hx; exact hx

theorem emitQuotOutBucket_spec (Q_dir : MultiDigraph) {N : ℕ}
    (hn : Q_dir.n ≤ N) (hm : Q_dir.m ≤ N)
    {w qPairB outPairB : ℕ} (hd : qPairB + 2 * Q_dir.m ≤ outPairB)
    (hfit : Fits w (max (outPairB + 2 * Q_dir.m + 1) N))
    {s : Memory.State} (hfr : outPairB + 2 * Q_dir.m ≤ s.frontier)
    (hpairs : MultiPairsAt Q_dir qPairB s.mem) :
    let env := ((qPairB, outPairB), 0)
    let prog := emitQuotEpBucketProg (env, Q_dir.m)
    let t := (Memory.spec 0).clientState s prog
    iterationSafe emitQuotEpBucketStep emitQuotEpBucketSafe w env Q_dir.m 0 s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 3 * Q_dir.m ∧
    t.frontier = s.frontier ∧
    PairsAt (qOutBuckPairs Q_dir hn hm) outPairB t.mem ∧
    (∀ a, a < outPairB ∨ outPairB + 2 * Q_dir.m ≤ a → t.mem a = s.mem a) := by
  let env := ((qPairB, outPairB), 0)
  have hgo : ∀ (rem q : ℕ) (t : Memory.State) (_hq : q + rem = Q_dir.m), t.frontier = s.frontier →
      (∀ k (hk : k < q),
        t.mem (outPairB + k + k) = (Q_dir.src ⟨k, by omega⟩).val ∧
        t.mem (outPairB + k + k + 1) = k) →
      (∀ a, a < outPairB ∨ outPairB + 2 * Q_dir.m ≤ a → t.mem a = s.mem a) →
      let prog := iterate emitQuotEpBucketStep env rem q
      let t' := (Memory.spec 0).clientState t prog
      iterationSafe emitQuotEpBucketStep emitQuotEpBucketSafe w env rem q t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 3 * rem ∧
      t'.frontier = s.frontier ∧
      (∀ k (hk : k < Q_dir.m),
        t'.mem (outPairB + k + k) = (Q_dir.src ⟨k, hk⟩).val ∧
        t'.mem (outPairB + k + k + 1) = k) ∧
      (∀ a, a < outPairB ∨ outPairB + 2 * Q_dir.m ≤ a → t'.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro q t hq hfr_t hdone hout
      refine ⟨trivial, validHistory_pure _ _ _, by simp [iterate, memoryCost_pure],
        by unfold iterate; rw [clientState_pure]; exact hfr_t,
        fun k hk => by unfold iterate; rw [clientState_pure]; exact hdone k (by omega),
        fun a ha => by unfold iterate; rw [clientState_pure]; exact hout a ha⟩
    | succ rem ih =>
      intro q t hq hfr_t hdone hout
      let qF : Fin Q_dir.m := ⟨q, by omega⟩
      have hu_m : t.mem (qPairB + q + q + 0) = (Q_dir.src qF).val :=
        (hout _ (Or.inl (by omega))).trans (hpairs qF).1
      have hsafe1 : emitQuotEpBucketSafe w (env, q) t :=
        ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega)⟩
      set m1 := Function.update (Function.update t.mem (outPairB + q + q) (Q_dir.src qF).val)
        (outPairB + q + q + 1) q
      set t1 : Memory.State := ⟨m1, t.frontier⟩
      have hres1 : (Memory.spec 0).clientResult t (emitQuotEpBucketStep (env, q)) = q + 1 := by
        unfold emitQuotEpBucketStep
        rw [clientResult_bind_read, hu_m, clientResult_bind_write, clientResult_bind_write,
          clientResult_pure]
      have hst1 : (Memory.spec 0).clientState t (emitQuotEpBucketStep (env, q)) = t1 := by
        unfold emitQuotEpBucketStep
        rw [clientState_bind_read, hu_m, clientState_bind_write, clientState_bind_write,
          clientState_pure]
      have hvh1 : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (emitQuotEpBucketStep (env, q))) := by
        unfold emitQuotEpBucketStep
        refine validHistory_read_bind (by omega) ?_; rw [hu_m]
        have := (Q_dir.src qF).isLt
        exact validHistory_write_bind (by omega) (hfit.of_le (by omega))
          (validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega))
            (validHistory_pure _ _ _))
      have hmc1 : memoryCost (emitQuotEpBucketStep (env, q)) t ≤ 3 := by
        unfold emitQuotEpBucketStep
        rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hu_m,
          memoryCost_bind', memoryCost_write, clientState_write,
          memoryCost_bind', memoryCost_write, memoryCost_pure]
      have hdone1 : ∀ k (hk : k < q + 1),
          t1.mem (outPairB + k + k) = (Q_dir.src ⟨k, by omega⟩).val ∧
          t1.mem (outPairB + k + k + 1) = k := by
        intro k hk
        by_cases hkq : k = q
        · subst hkq; dsimp only [t1, m1, qF]
          exact ⟨by rw [Function.update_of_ne (by omega), Function.update_self],
            by rw [Function.update_self]⟩
        · dsimp only [t1, m1]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hdone k (by omega)
      have hout1 : ∀ a, a < outPairB ∨ outPairB + 2 * Q_dir.m ≤ a → t1.mem a = s.mem a :=
        fun a ha => (update_two_outside (by rcases ha with h | h <;> omega)
          (by rcases ha with h | h <;> omega)).trans (hout a ha)
      have hih := ih (q + 1) t1 (by omega) hfr_t hdone1 hout1
      obtain ⟨hs, hvh, hmc, hst⟩ :=
        iterate_succ_combine hsafe1 hvh1 hmc1 hres1 hst1 hih.1 hih.2.1 hih.2.2.1
      exact ⟨hs, hvh, by omega, by rw [hst]; exact hih.2.2.2⟩
  have hres := hgo Q_dir.m 0 s (Nat.zero_add _) rfl (fun _ hk => by omega) (fun _ _ => rfl)
  refine ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, fun k hk => ?_, hres.2.2.2.2.2⟩
  have hk' : k < Q_dir.m := by simpa [length_qOutBuckPairs] using hk
  have hget : (qOutBuckPairs Q_dir hn hm)[k]'hk =
      (⟨(Q_dir.src ⟨k, hk'⟩).val, lt_of_lt_of_le (Q_dir.src ⟨k, hk'⟩).isLt hn⟩,
       ⟨k, lt_of_lt_of_le hk' hm⟩) := by simp [qOutBuckPairs]
  rw [hget]; exact hres.2.2.2.2.1 k hk'

theorem emitQuotInBucket_spec (Q_dir : MultiDigraph) {N : ℕ}
    (hn : Q_dir.n ≤ N) (hm : Q_dir.m ≤ N)
    {w qPairB outPairB : ℕ} (hd : qPairB + 2 * Q_dir.m ≤ outPairB)
    (hfit : Fits w (max (outPairB + 2 * Q_dir.m + 1) N))
    {s : Memory.State} (hfr : outPairB + 2 * Q_dir.m ≤ s.frontier)
    (hpairs : MultiPairsAt Q_dir qPairB s.mem) :
    let env := ((qPairB, outPairB), 1)
    let prog := emitQuotEpBucketProg (env, Q_dir.m)
    let t := (Memory.spec 0).clientState s prog
    iterationSafe emitQuotEpBucketStep emitQuotEpBucketSafe w env Q_dir.m 0 s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 3 * Q_dir.m ∧
    t.frontier = s.frontier ∧
    PairsAt (qInBuckPairs Q_dir hn hm) outPairB t.mem ∧
    (∀ a, a < outPairB ∨ outPairB + 2 * Q_dir.m ≤ a → t.mem a = s.mem a) := by
  let env := ((qPairB, outPairB), 1)
  have hgo : ∀ (rem q : ℕ) (t : Memory.State) (_hq : q + rem = Q_dir.m), t.frontier = s.frontier →
      (∀ k (hk : k < q),
        t.mem (outPairB + k + k) = (Q_dir.dst ⟨k, by omega⟩).val ∧
        t.mem (outPairB + k + k + 1) = k) →
      (∀ a, a < outPairB ∨ outPairB + 2 * Q_dir.m ≤ a → t.mem a = s.mem a) →
      let prog := iterate emitQuotEpBucketStep env rem q
      let t' := (Memory.spec 0).clientState t prog
      iterationSafe emitQuotEpBucketStep emitQuotEpBucketSafe w env rem q t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 3 * rem ∧
      t'.frontier = s.frontier ∧
      (∀ k (hk : k < Q_dir.m),
        t'.mem (outPairB + k + k) = (Q_dir.dst ⟨k, hk⟩).val ∧
        t'.mem (outPairB + k + k + 1) = k) ∧
      (∀ a, a < outPairB ∨ outPairB + 2 * Q_dir.m ≤ a → t'.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro q t hq hfr_t hdone hout
      refine ⟨trivial, validHistory_pure _ _ _, by simp [iterate, memoryCost_pure],
        by unfold iterate; rw [clientState_pure]; exact hfr_t,
        fun k hk => by unfold iterate; rw [clientState_pure]; exact hdone k (by omega),
        fun a ha => by unfold iterate; rw [clientState_pure]; exact hout a ha⟩
    | succ rem ih =>
      intro q t hq hfr_t hdone hout
      let qF : Fin Q_dir.m := ⟨q, by omega⟩
      have hu_m : t.mem (qPairB + q + q + 1) = (Q_dir.dst qF).val :=
        (hout _ (Or.inl (by omega))).trans (hpairs qF).2
      have hsafe1 : emitQuotEpBucketSafe w (env, q) t :=
        ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega)⟩
      set m1 := Function.update (Function.update t.mem (outPairB + q + q) (Q_dir.dst qF).val)
        (outPairB + q + q + 1) q
      set t1 : Memory.State := ⟨m1, t.frontier⟩
      have hres1 : (Memory.spec 0).clientResult t (emitQuotEpBucketStep (env, q)) = q + 1 := by
        unfold emitQuotEpBucketStep
        rw [clientResult_bind_read, hu_m, clientResult_bind_write, clientResult_bind_write,
          clientResult_pure]
      have hst1 : (Memory.spec 0).clientState t (emitQuotEpBucketStep (env, q)) = t1 := by
        unfold emitQuotEpBucketStep
        rw [clientState_bind_read, hu_m, clientState_bind_write, clientState_bind_write,
          clientState_pure]
      have hvh1 : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (emitQuotEpBucketStep (env, q))) := by
        unfold emitQuotEpBucketStep
        refine validHistory_read_bind (by omega) ?_; rw [hu_m]
        have := (Q_dir.dst qF).isLt
        exact validHistory_write_bind (by omega) (hfit.of_le (by omega))
          (validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega))
            (validHistory_pure _ _ _))
      have hmc1 : memoryCost (emitQuotEpBucketStep (env, q)) t ≤ 3 := by
        unfold emitQuotEpBucketStep
        rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hu_m,
          memoryCost_bind', memoryCost_write, clientState_write,
          memoryCost_bind', memoryCost_write, memoryCost_pure]
      have hdone1 : ∀ k (hk : k < q + 1),
          t1.mem (outPairB + k + k) = (Q_dir.dst ⟨k, by omega⟩).val ∧
          t1.mem (outPairB + k + k + 1) = k := by
        intro k hk
        by_cases hkq : k = q
        · subst hkq; dsimp only [t1, m1, qF]
          exact ⟨by rw [Function.update_of_ne (by omega), Function.update_self],
            by rw [Function.update_self]⟩
        · dsimp only [t1, m1]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hdone k (by omega)
      have hout1 : ∀ a, a < outPairB ∨ outPairB + 2 * Q_dir.m ≤ a → t1.mem a = s.mem a :=
        fun a ha => (update_two_outside (by rcases ha with h | h <;> omega)
          (by rcases ha with h | h <;> omega)).trans (hout a ha)
      have hih := ih (q + 1) t1 (by omega) hfr_t hdone1 hout1
      obtain ⟨hs, hvh, hmc, hst⟩ :=
        iterate_succ_combine hsafe1 hvh1 hmc1 hres1 hst1 hih.1 hih.2.1 hih.2.2.1
      exact ⟨hs, hvh, by omega, by rw [hst]; exact hih.2.2.2⟩
  have hres := hgo Q_dir.m 0 s (Nat.zero_add _) rfl (fun _ hk => by omega) (fun _ _ => rfl)
  refine ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, fun k hk => ?_, hres.2.2.2.2.2⟩
  have hk' : k < Q_dir.m := by simpa [length_qInBuckPairs] using hk
  have hget : (qInBuckPairs Q_dir hn hm)[k]'hk =
      (⟨(Q_dir.dst ⟨k, hk'⟩).val, lt_of_lt_of_le (Q_dir.dst ⟨k, hk'⟩).isLt hn⟩,
       ⟨k, lt_of_lt_of_le hk' hm⟩) := by simp [qInBuckPairs]
  rw [hget]; exact hres.2.2.2.2.1 k hk'

end Papers.arxiv_2605_13074
