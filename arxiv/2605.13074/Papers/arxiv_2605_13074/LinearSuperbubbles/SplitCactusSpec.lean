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

public import Papers.arxiv_2605_13074.LinearSuperbubbles.FeedbackArcSpec
public import Papers.arxiv_2605_13074.LinearSuperbubbles.TsinSpec
import Papers.arxiv_2605_13074.LinearSuperbubbles.TsinStep
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Split Graph, 3-ECC Contracted Cactus, and Local Shortcut Digraphs

Pure mathematical specification and structural theorems for the split-graph / 3-ECC cactus
decomposition used in Engine 3c (`IsolatedSCCSpec.lean`) to compute a non-interior witness vertex
for an isolated strongly connected component `C` in linear time:

1. **Split graph `splitDigraph M` / `splitGraph M`**: splits each vertex `v ∈ Fin M.n` into
   `2*v` (`v_in`) and `2*v + 1` (`v_out`) joined by black arc `2*v → 2*v+1`, with grey arc
   `2*(M.src j)+1 → 2*(M.dst j)` for each arc `j` of `M`. Whenever `M` is strongly connected,
   `splitDigraph M` is strongly connected and `splitGraph M` is loopless and 2-edge-connected.
2. **3-ECC quotient cactus (`IsQuotientGraph`)**: contracting every 3-ECC of `H` to a single
   vertex yields a 2-edge-connected strongly connected multigraph `Q` whose 3-ECCs are singletons.
   On any DFS tree `T : DFSTree Q`, every non-root vertex has **exactly one** outgoing back-edge
   (`outBackEdges_card_eq_one_of_trivial_threeECC`), partitioning `E(Q)` into directed simple
   cycles indexed by the non-tree edges `b` of `T`.
3. **Local shortcut digraphs (`LocalDigraphSpec`)**: for each 3-ECC `K_i`, collapsing each
   incident cactus cycle `b` into a single shortcut arc `u_{i,b} → v_{i,b}` gives a strongly
   connected multigraph `L(K_i)` in which **at most one** shortcut arc is a size-1 feedback arc
   (`localDigraph_at_most_one_shortcut_feedback`).
4. **Sink-cycle existence (`exists_sink_cycle_of_pointers`)**: if every 3-ECC `i` points to an
   incident cycle `ptr i`, the cycle `b*` maximizing `T.tin (T.hiEp b)` among `{b | ptr (hiEp b)
   = b}` is a sink cycle (`∀ x ∈ cycVerts b*, ptr x = b*`).

## Main definitions

* `Papers.«arxiv-2605.13074».splitDigraph`, `Papers.«arxiv-2605.13074».splitGraph`: directed and
  undirected split multigraphs of a `MultiDigraph`.
* `Papers.«arxiv-2605.13074».IsQuotientGraph`: specification of the 3-ECC contracted quotient.
* `Papers.«arxiv-2605.13074».CactusCycles`: DFS-tree cycle decomposition (`upBackEdge`, `cycId`,
  `cycVerts`, `cycEdges`, directed-cycle orientation).

## Main results

* `Papers.«arxiv-2605.13074».isTwoEdgeConnected_splitGraph`: `splitGraph M` is 2-edge-connected
  whenever `M` is strongly connected.
* `Papers.«arxiv-2605.13074».outBackEdges_card_eq_one_of_trivial_threeECC`: DFS-tree cactus
  characterization (`(T.outBackEdges v).card = 1` for all `v ≠ T.root`).
* `Papers.«arxiv-2605.13074».cactus_cycle_consistent_dir`: every cactus cycle is a directed cycle.
* `Papers.«arxiv-2605.13074».exists_sink_cycle_of_pointers`: existence of a sink cactus cycle.
-/

public section

namespace Papers.arxiv_2605_13074

/-! ### Strongly connected `MultiDigraph` → 2-edge-connected underlying `MultiGraph` -/

/-- Underlying undirected loopless multigraph of a loopless `MultiDigraph`. -/
abbrev MultiDigraph.toMultiGraph (D : MultiDigraph)
    (hnl : ∀ e : Fin D.m, D.src e ≠ D.dst e) : MultiGraph where
  n := D.n
  m := D.m
  ep1 := D.src
  ep2 := D.dst
  no_loop := hnl

theorem MultiDigraph.toMultiGraph_n (D : MultiDigraph) (hnl : ∀ e : Fin D.m, D.src e ≠ D.dst e) :
    (D.toMultiGraph hnl).n = D.n := rfl

theorem MultiDigraph.toMultiGraph_m (D : MultiDigraph) (hnl : ∀ e : Fin D.m, D.src e ≠ D.dst e) :
    (D.toMultiGraph hnl).m = D.m := rfl

/-- A `MultiDigraph` is strongly connected if every vertex reaches every other vertex. -/
@[expose] def MultiDigraph.IsStronglyConnected (D : MultiDigraph) : Prop :=
  ∀ u v : Fin D.n, Relation.ReflTransGen D.EdgeAll u v

theorem MultiDigraph.exists_crossing_arc_of_reach {D : MultiDigraph} {A : Finset (Fin D.n)}
    {u v : Fin D.n} (h : Relation.ReflTransGen D.EdgeAll u v) (hu : u ∈ A) (hv : v ∉ A) :
    ∃ e : Fin D.m, D.src e ∈ A ∧ D.dst e ∉ A := by
  induction h with
  | refl => exact absurd hu hv
  | @tail b c _ hbc ih =>
    by_cases hb : b ∈ A
    · obtain ⟨e, hs, hd⟩ := hbc
      exact ⟨e, hs ▸ hb, hd ▸ hv⟩
    · exact ih hb

/-- Every strongly connected loopless directed multigraph has a 2-edge-connected underlying
undirected multigraph. -/
theorem isTwoEdgeConnected_toMultiGraph {D : MultiDigraph}
    (hnl : ∀ e : Fin D.m, D.src e ≠ D.dst e) (hsc : D.IsStronglyConnected) :
    (D.toMultiGraph hnl).IsTwoEdgeConnected := by
  classical
  let U := D.toMultiGraph hnl
  intro e₀ u v
  by_contra hnot
  let A : Finset (Fin D.n) := Finset.univ.filter fun x => U.ReachWithout {e₀} u x
  have huA : u ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩
  have hvA : v ∉ A := fun hm => hnot (Finset.mem_filter.mp hm).2
  have honly : ∀ e : Fin D.m, U.Crosses A e → e = e₀ := by
    intro e hcr
    by_contra hne
    have hnot_s : e ∉ ({e₀} : Finset (Fin D.m)) := Finset.notMem_singleton.mpr hne
    rcases hcr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp h1).2.tail ⟨e, hnot_s, Or.inl ⟨rfl, rfl⟩⟩⟩)
    · exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp h2).2.tail ⟨e, hnot_s, Or.inr ⟨rfl, rfl⟩⟩⟩)
  obtain ⟨e1, hs1, hd1⟩ := D.exists_crossing_arc_of_reach (hsc u v) huA hvA
  have he1 : e1 = e₀ := honly e1 (Or.inl ⟨hs1, hd1⟩)
  obtain ⟨e2, hs2, hd2⟩ := D.exists_crossing_arc_of_reach (hsc v u) (A := Finset.univ \ A)
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvA⟩)
    (fun hm => (Finset.mem_sdiff.mp hm).2 huA)
  have hs2' : D.src e2 ∉ A := (Finset.mem_sdiff.mp hs2).2
  have hd2' : D.dst e2 ∈ A := by
    by_contra hm; exact hd2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hm⟩)
  have he2 : e2 = e₀ := honly e2 (Or.inr ⟨hs2', hd2'⟩)
  rw [he1] at hs1; rw [he2] at hs2'
  exact hs2' hs1

/-! ### Split directed and undirected multigraphs `H_dir(M)` and `H(M)` -/

/-- Directed split multigraph `H_dir(M)` on `2 * M.n` vertices (`2*v = v_in`, `2*v+1 = v_out`) with
`M.n` black edges `2*v → 2*v+1` followed by `M.m` grey edges `2*(M.src j)+1 → 2*(M.dst j)`. -/
@[expose] def splitDigraph (M : MultiDigraph) : MultiDigraph where
  n := 2 * M.n
  m := M.n + M.m
  src e :=
    if h : e.val < M.n then ⟨2 * e.val, by omega⟩
    else ⟨2 * (M.src ⟨e.val - M.n, by omega⟩).val + 1, by omega⟩
  dst e :=
    if h : e.val < M.n then ⟨2 * e.val + 1, by omega⟩
    else ⟨2 * (M.dst ⟨e.val - M.n, by omega⟩).val, by omega⟩

theorem splitDigraph_no_loop (M : MultiDigraph) (e : Fin (splitDigraph M).m) :
    (splitDigraph M).src e ≠ (splitDigraph M).dst e := by
  intro heq
  have hval := congrArg Fin.val heq
  dsimp only [splitDigraph] at hval
  split_ifs at hval <;> dsimp only at hval <;> omega

/-- Undirected loopless split multigraph `H(M)`. -/
@[expose] def splitGraph (M : MultiDigraph) : MultiGraph :=
  (splitDigraph M).toMultiGraph (splitDigraph_no_loop M)

/-- Black edge index for vertex `v : Fin M.n` in `splitDigraph M` / `splitGraph M`. -/
@[expose] def splitBlackEdge (M : MultiDigraph) (v : Fin M.n) : Fin (splitDigraph M).m :=
  ⟨v.val, by dsimp [splitDigraph]; omega⟩

/-- Grey edge index for arc `j : Fin M.m` in `splitDigraph M` / `splitGraph M`. -/
@[expose] def splitGreyEdge (M : MultiDigraph) (j : Fin M.m) : Fin (splitDigraph M).m :=
  ⟨M.n + j.val, by dsimp [splitDigraph]; omega⟩

/-- `v_in` vertex `2 * v` in `splitDigraph M`. -/
@[expose] def splitIn (M : MultiDigraph) (v : Fin M.n) : Fin (splitDigraph M).n :=
  ⟨2 * v.val, by dsimp [splitDigraph]; omega⟩

/-- `v_out` vertex `2 * v + 1` in `splitDigraph M`. -/
@[expose] def splitOut (M : MultiDigraph) (v : Fin M.n) : Fin (splitDigraph M).n :=
  ⟨2 * v.val + 1, by dsimp [splitDigraph]; omega⟩

theorem splitDigraph_n (M : MultiDigraph) : (splitDigraph M).n = 2 * M.n := rfl
theorem splitDigraph_m (M : MultiDigraph) : (splitDigraph M).m = M.n + M.m := rfl
theorem splitDigraph_src (M : MultiDigraph) (e : Fin (splitDigraph M).m) :
    (splitDigraph M).src e =
      if h : e.val < M.n then ⟨2 * e.val, by change 2 * e.val < 2 * M.n; omega⟩
      else ⟨2 * (M.src ⟨e.val - M.n, by have : e.val < M.n + M.m := e.isLt; omega⟩).val + 1,
        by change _ < 2 * M.n; omega⟩ := rfl
theorem splitDigraph_dst (M : MultiDigraph) (e : Fin (splitDigraph M).m) :
    (splitDigraph M).dst e =
      if h : e.val < M.n then ⟨2 * e.val + 1, by change 2 * e.val + 1 < 2 * M.n; omega⟩
      else ⟨2 * (M.dst ⟨e.val - M.n, by have : e.val < M.n + M.m := e.isLt; omega⟩).val,
        by change _ < 2 * M.n; omega⟩ := rfl
theorem splitGraph_n (M : MultiDigraph) : (splitGraph M).n = 2 * M.n := rfl
theorem splitGraph_m (M : MultiDigraph) : (splitGraph M).m = M.n + M.m := rfl
theorem splitBlackEdge_val (M : MultiDigraph) (v : Fin M.n) :
    (splitBlackEdge M v).val = v.val := rfl
theorem splitGreyEdge_val (M : MultiDigraph) (j : Fin M.m) :
    (splitGreyEdge M j).val = M.n + j.val := rfl
theorem splitIn_val (M : MultiDigraph) (v : Fin M.n) :
    (splitIn M v).val = 2 * v.val := rfl
theorem splitOut_val (M : MultiDigraph) (v : Fin M.n) :
    (splitOut M v).val = 2 * v.val + 1 := rfl

theorem splitDigraph_src_black (M : MultiDigraph) (v : Fin M.n) :
    (splitDigraph M).src (splitBlackEdge M v) = splitIn M v := by
  ext; simp [splitDigraph, splitBlackEdge, splitIn, v.isLt]

theorem splitDigraph_dst_black (M : MultiDigraph) (v : Fin M.n) :
    (splitDigraph M).dst (splitBlackEdge M v) = splitOut M v := by
  ext; simp [splitDigraph, splitBlackEdge, splitOut, v.isLt]

theorem splitDigraph_src_grey (M : MultiDigraph) (j : Fin M.m) :
    (splitDigraph M).src (splitGreyEdge M j) = splitOut M (M.src j) := by
  ext
  have hnot : ¬(M.n + j.val < M.n) := by omega
  simp [splitDigraph, splitGreyEdge, splitOut, hnot]

theorem splitDigraph_dst_grey (M : MultiDigraph) (j : Fin M.m) :
    (splitDigraph M).dst (splitGreyEdge M j) = splitIn M (M.dst j) := by
  ext
  have hnot : ¬(M.n + j.val < M.n) := by omega
  simp [splitDigraph, splitGreyEdge, splitIn, hnot]

theorem splitDigraph_stronglyConnected {M : MultiDigraph} (hn : 2 ≤ M.n)
    (hsc : M.IsStronglyConnected) : (splitDigraph M).IsStronglyConnected := by
  have hlift : ∀ a b : Fin M.n, Relation.ReflTransGen M.EdgeAll a b →
      Relation.ReflTransGen (splitDigraph M).EdgeAll (splitIn M a) (splitIn M b) := by
    intro a b h
    induction h with
    | refl => exact .refl
    | @tail x y _ hxy ih =>
      obtain ⟨j, hs, hd⟩ := hxy
      have h1 : (splitDigraph M).EdgeAll (splitIn M x) (splitOut M x) :=
        ⟨splitBlackEdge M x, splitDigraph_src_black M x, splitDigraph_dst_black M x⟩
      have h2 : (splitDigraph M).EdgeAll (splitOut M x) (splitIn M y) :=
        ⟨splitGreyEdge M j, by rw [splitDigraph_src_grey, hs], by rw [splitDigraph_dst_grey, hd]⟩
      exact (ih.tail h1).tail h2
  have hout_in : ∀ a : Fin M.n,
      Relation.ReflTransGen (splitDigraph M).EdgeAll (splitOut M a) (splitIn M a) := by
    intro a
    let b : Fin M.n := if h : a.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hab : a ≠ b := by
      intro heq
      have hv := congrArg Fin.val heq
      dsimp only [b] at hv
      split_ifs at hv <;> dsimp only at hv <;> omega
    have htr : Relation.TransGen M.EdgeAll a b :=
      (Relation.reflTransGen_iff_eq_or_transGen.mp (hsc a b)).resolve_left hab.symm
    obtain ⟨c, hac, hcb⟩ := Relation.TransGen.head'_iff.mp htr
    obtain ⟨j, hs, hd⟩ := hac
    have h1 : (splitDigraph M).EdgeAll (splitOut M a) (splitIn M c) :=
      ⟨splitGreyEdge M j, by rw [splitDigraph_src_grey, hs], by rw [splitDigraph_dst_grey, hd]⟩
    exact Relation.ReflTransGen.head h1 (hlift c a (hsc c a))
  have hin_out : ∀ a : Fin M.n,
      Relation.ReflTransGen (splitDigraph M).EdgeAll (splitIn M a) (splitOut M a) := fun a =>
    .single ⟨splitBlackEdge M a, splitDigraph_src_black M a, splitDigraph_dst_black M a⟩
  intro x y
  let ax : Fin M.n := ⟨x.val / 2, by have := x.isLt; dsimp [splitDigraph] at this; omega⟩
  let ay : Fin M.n := ⟨y.val / 2, by have := y.isLt; dsimp [splitDigraph] at this; omega⟩
  have h1 : Relation.ReflTransGen (splitDigraph M).EdgeAll x (splitIn M ax) := by
    by_cases hev : x.val % 2 = 0
    · have : x = splitIn M ax := Fin.ext (by dsimp [splitIn, ax]; omega)
      rw [this]
    · have : x = splitOut M ax := Fin.ext (by dsimp [splitOut, ax]; omega)
      rw [this]; exact hout_in ax
  have h2 : Relation.ReflTransGen (splitDigraph M).EdgeAll (splitIn M ay) y := by
    by_cases hev : y.val % 2 = 0
    · have : y = splitIn M ay := Fin.ext (by dsimp [splitIn, ay]; omega)
      rw [this]
    · have : y = splitOut M ay := Fin.ext (by dsimp [splitOut, ay]; omega)
      rw [this]; exact hin_out ay
  exact (h1.trans (hlift ax ay (hsc ax ay))).trans h2

/-- `splitGraph M` is 2-edge-connected whenever `M` is strongly connected with `M.n ≥ 2`. -/
theorem isTwoEdgeConnected_splitGraph {M : MultiDigraph} (hn : 2 ≤ M.n)
    (hsc : M.IsStronglyConnected) : (splitGraph M).IsTwoEdgeConnected :=
  isTwoEdgeConnected_toMultiGraph (splitDigraph_no_loop M) (splitDigraph_stronglyConnected hn hsc)

/-! ### 3-ECC quotient graph `Q` and DFS-tree cactus characterization -/

/-- Specification of the 3-ECC contracted directed quotient `Q_dir` of a loopless directed
multigraph `H_dir` under a 3-ECC component map `comp : Fin H_dir.n → Fin Q_dir.n`. -/
structure IsQuotientGraph (H_dir : MultiDigraph) (hnl : ∀ e, H_dir.src e ≠ H_dir.dst e)
    (Q_dir : MultiDigraph) (comp : Fin H_dir.n → Fin Q_dir.n)
    (edgeMap : Fin Q_dir.m → Fin H_dir.m) : Prop where
  /-- `comp` identifies vertices iff they are 3-edge-connected in `H`. -/
  comp_eq_iff : ∀ x y : Fin H_dir.n, comp x = comp y ↔ (H_dir.toMultiGraph hnl).ThreeEdgeConn x y
  /-- `comp` is surjective onto `Fin Q_dir.n`. -/
  comp_surj : Function.Surjective comp
  /-- `edgeMap` injects `Q_dir`'s edges into `H_dir`'s edges. -/
  edgeMap_inj : Function.Injective edgeMap
  /-- `edgeMap` hits exactly the inter-component edges of `H_dir`. -/
  edgeMap_range : ∀ e : Fin H_dir.m,
    comp (H_dir.src e) ≠ comp (H_dir.dst e) ↔ ∃ q : Fin Q_dir.m, edgeMap q = e
  /-- Source of quotient edge `q`. -/
  src_eq : ∀ q : Fin Q_dir.m, Q_dir.src q = comp (H_dir.src (edgeMap q))
  /-- Target of quotient edge `q`. -/
  dst_eq : ∀ q : Fin Q_dir.m, Q_dir.dst q = comp (H_dir.dst (edgeMap q))

theorem IsQuotientGraph.no_loop {H_dir : MultiDigraph} {hnl : ∀ e, H_dir.src e ≠ H_dir.dst e}
    {Q_dir : MultiDigraph} {comp : Fin H_dir.n → Fin Q_dir.n}
    {edgeMap : Fin Q_dir.m → Fin H_dir.m} (hQ : IsQuotientGraph H_dir hnl Q_dir comp edgeMap)
    (q : Fin Q_dir.m) : Q_dir.src q ≠ Q_dir.dst q := by
  rw [hQ.src_eq, hQ.dst_eq]
  exact (hQ.edgeMap_range (edgeMap q)).mpr ⟨q, rfl⟩

theorem IsQuotientGraph.stronglyConnected {H_dir : MultiDigraph}
    {hnl : ∀ e, H_dir.src e ≠ H_dir.dst e} {Q_dir : MultiDigraph}
    {comp : Fin H_dir.n → Fin Q_dir.n} {edgeMap : Fin Q_dir.m → Fin H_dir.m}
    (hQ : IsQuotientGraph H_dir hnl Q_dir comp edgeMap) (hsc : H_dir.IsStronglyConnected) :
    Q_dir.IsStronglyConnected := by
  intro i j
  obtain ⟨x, rfl⟩ := hQ.comp_surj i
  obtain ⟨y, rfl⟩ := hQ.comp_surj j
  have h := hsc x y
  induction h with
  | refl => exact .refl
  | @tail b c _ hbc ih =>
    obtain ⟨e, hs, hd⟩ := hbc
    by_cases hsame : comp b = comp c
    · exact hsame ▸ ih
    · obtain ⟨q, hq⟩ := (hQ.edgeMap_range e).mp (by rw [hs, hd]; exact hsame)
      exact ih.tail ⟨q, by rw [hQ.src_eq, hq, hs], by rw [hQ.dst_eq, hq, hd]⟩

/-- Pullback of a 2-edge-cut in `Q` to a 2-edge-cut in `H`, and pushforward of `ThreeEdgeConn`. -/
theorem IsQuotientGraph.isTwoEdgeCut_pullback {H_dir : MultiDigraph}
    {hnl : ∀ e, H_dir.src e ≠ H_dir.dst e} {Q_dir : MultiDigraph}
    {comp : Fin H_dir.n → Fin Q_dir.n} {edgeMap : Fin Q_dir.m → Fin H_dir.m}
    (hQ : IsQuotientGraph H_dir hnl Q_dir comp edgeMap)
    {q₁ q₂ : Fin Q_dir.m} {A : Finset (Fin Q_dir.n)}
    (hcut : IsTwoEdgeCut (Q_dir.toMultiGraph hQ.no_loop) q₁ q₂ A) :
    ∃ B : Finset (Fin H_dir.n), (∀ x : Fin H_dir.n, x ∈ B ↔ comp x ∈ A) ∧
      IsTwoEdgeCut (H_dir.toMultiGraph hnl) (edgeMap q₁) (edgeMap q₂) B := by
  classical
  let B : Finset (Fin H_dir.n) := Finset.univ.filter fun x : Fin H_dir.n => comp x ∈ A
  have hmemB : ∀ x : Fin H_dir.n, x ∈ B ↔ comp x ∈ A := by
    intro x; simp [B]
  obtain ⟨⟨i₀, hi0⟩, hprop, hne12, hcr_iff⟩ := hcut
  obtain ⟨x₀, hx0⟩ := hQ.comp_surj i₀
  have hnot_all : ∃ j₀, j₀ ∉ A := by
    by_contra hall; push Not at hall
    exact hprop (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨j₀, hj0⟩ := hnot_all
  obtain ⟨y₀, hy0⟩ := hQ.comp_surj j₀
  refine ⟨B, hmemB, ⟨x₀, (hmemB x₀).mpr (hx0 ▸ hi0)⟩,
    fun huniv => hj0 (hy0 ▸ (hmemB y₀).mp (huniv ▸ Finset.mem_univ y₀)),
    fun h => hne12 (hQ.edgeMap_inj h), fun e => ?_⟩
  constructor
  · intro hcr
    have hdiff : comp (H_dir.src e) ≠ comp (H_dir.dst e) := by
      rcases hcr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · intro h; exact h2 ((hmemB _).mpr (h ▸ (hmemB _).mp h1))
      · intro h; exact h1 ((hmemB _).mpr (h.symm ▸ (hmemB _).mp h2))
    obtain ⟨q, rfl⟩ := (hQ.edgeMap_range e).mp hdiff
    have hcrQ : (Q_dir.toMultiGraph hQ.no_loop).Crosses A q := by
      rcases hcr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by change Q_dir.src q ∈ A; rw [hQ.src_eq]; exact (hmemB _).mp h1,
          fun hm => h2 ((hmemB _).mpr (by rw [← hQ.dst_eq]; exact hm))⟩
      · exact Or.inr ⟨fun hm => h1 ((hmemB _).mpr (by rw [← hQ.src_eq]; exact hm)),
          by change Q_dir.dst q ∈ A; rw [hQ.dst_eq]; exact (hmemB _).mp h2⟩
    rcases (hcr_iff q).mp hcrQ with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · have hcrQ := (hcr_iff q₁).mpr (Or.inl rfl)
      rcases hcrQ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(hmemB _).mpr (by rw [← hQ.src_eq]; exact h1),
          fun hm => h2 (by change Q_dir.dst q₁ ∈ A; rw [hQ.dst_eq]; exact (hmemB _).mp hm)⟩
      · exact Or.inr ⟨fun hm => h1 (by
            change Q_dir.src q₁ ∈ A; rw [hQ.src_eq]; exact (hmemB _).mp hm),
          (hmemB _).mpr (by rw [← hQ.dst_eq]; exact h2)⟩
    · have hcrQ := (hcr_iff q₂).mpr (Or.inr rfl)
      rcases hcrQ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(hmemB _).mpr (by rw [← hQ.src_eq]; exact h1),
          fun hm => h2 (by change Q_dir.dst q₂ ∈ A; rw [hQ.dst_eq]; exact (hmemB _).mp hm)⟩
      · exact Or.inr ⟨fun hm => h1 (by
            change Q_dir.src q₂ ∈ A; rw [hQ.src_eq]; exact (hmemB _).mp hm),
          (hmemB _).mpr (by rw [← hQ.dst_eq]; exact h2)⟩

theorem IsQuotientGraph.threeEdgeConn_trivial {H_dir : MultiDigraph}
    {hnl : ∀ e, H_dir.src e ≠ H_dir.dst e} {Q_dir : MultiDigraph}
    {comp : Fin H_dir.n → Fin Q_dir.n} {edgeMap : Fin Q_dir.m → Fin H_dir.m}
    (hQ : IsQuotientGraph H_dir hnl Q_dir comp edgeMap)
    (hsc : H_dir.IsStronglyConnected) :
    ∀ i j : Fin Q_dir.n, (Q_dir.toMultiGraph hQ.no_loop).ThreeEdgeConn i j → i = j := by
  classical
  let H := H_dir.toMultiGraph hnl
  let Q := Q_dir.toMultiGraph hQ.no_loop
  have h2H : H.IsTwoEdgeConnected := isTwoEdgeConnected_toMultiGraph hnl hsc
  have h2Q : Q.IsTwoEdgeConnected :=
    isTwoEdgeConnected_toMultiGraph hQ.no_loop (hQ.stronglyConnected hsc)
  intro i j h3Q
  obtain ⟨x, rfl⟩ := hQ.comp_surj i
  obtain ⟨y, rfl⟩ := hQ.comp_surj j
  rw [hQ.comp_eq_iff]
  refine (threeEdgeConn_iff_forall_cut h2H x y).mpr ?_
  intro e₁ e₂ B hcutH
  -- Since `B` is a union of 3-ECCs, `B` pushes down to a 2-edge-cut `A` of `Q`!
  have hB_closed : ∀ a b, comp a = comp b → (a ∈ B ↔ b ∈ B) := fun a b hab =>
    (threeEdgeConn_iff_forall_cut h2H a b).mp ((hQ.comp_eq_iff a b).mp hab) e₁ e₂ B hcutH
  have hdiff1 : comp (H_dir.src e₁) ≠ comp (H_dir.dst e₁) := by
    have hcr := (hcutH.2.2.2 e₁).mpr (Or.inl rfl)
    intro h; rcases hcr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 ((hB_closed _ _ h).mp h1)
    · exact h1 ((hB_closed _ _ h).mpr h2)
  have hdiff2 : comp (H_dir.src e₂) ≠ comp (H_dir.dst e₂) := by
    have hcr := (hcutH.2.2.2 e₂).mpr (Or.inr rfl)
    intro h; rcases hcr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 ((hB_closed _ _ h).mp h1)
    · exact h1 ((hB_closed _ _ h).mpr h2)
  obtain ⟨q₁, hq1⟩ := (hQ.edgeMap_range e₁).mp hdiff1
  obtain ⟨q₂, hq2⟩ := (hQ.edgeMap_range e₂).mp hdiff2
  let A : Finset (Fin Q_dir.n) := B.image comp
  have hmemA : ∀ z : Fin H_dir.n, comp z ∈ A ↔ z ∈ B := by
    intro z; simp only [A, Finset.mem_image]
    exact ⟨fun ⟨w, hwB, hwz⟩ => (hB_closed w z hwz).mp hwB, fun hz => ⟨z, hz, rfl⟩⟩
  have hcutQ : IsTwoEdgeCut Q q₁ q₂ A := by
    obtain ⟨⟨x₀, hx0⟩, hprop, hne12, hcr_iff⟩ := hcutH
    have hnotB : ∃ y₀, y₀ ∉ B := by
      by_contra hall; push Not at hall; exact hprop (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨y₀, hy0⟩ := hnotB
    refine ⟨⟨comp x₀, (hmemA x₀).mpr hx0⟩,
      fun huniv => hy0 ((hmemA y₀).mp (huniv ▸ Finset.mem_univ _)),
      fun h => hne12 (hq1.symm.trans (congrArg edgeMap h |>.trans hq2)), fun q => ?_⟩
    have hcr_eq : Q.Crosses A q ↔ H.Crosses B (edgeMap q) := by
      rw [MultiGraph.crosses_iff]
      change (Q_dir.src q ∈ A ∧ Q_dir.dst q ∉ A) ∨ (Q_dir.src q ∉ A ∧ Q_dir.dst q ∈ A) ↔
        (H_dir.src (edgeMap q) ∈ B ∧ H_dir.dst (edgeMap q) ∉ B) ∨
        (H_dir.src (edgeMap q) ∉ B ∧ H_dir.dst (edgeMap q) ∈ B)
      rw [hQ.src_eq, hQ.dst_eq, hmemA, hmemA]
    rw [hcr_eq, hcr_iff (edgeMap q), ← hq1, ← hq2]
    exact ⟨fun h => h.elim (fun h1 => Or.inl (hQ.edgeMap_inj h1))
        (fun h2 => Or.inr (hQ.edgeMap_inj h2)),
      fun h => h.elim (fun h1 => Or.inl (congrArg edgeMap h1))
        (fun h2 => Or.inr (congrArg edgeMap h2))⟩
  have := (threeEdgeConn_iff_forall_cut h2Q (comp x) (comp y)).mp h3Q q₁ q₂ A hcutQ
  rw [hmemA, hmemA] at this
  exact this

/-- **DFS-tree cactus theorem**: if `Q` is 2-edge-connected and every 3-ECC of `Q` is a singleton,
then on ANY DFS tree `T : DFSTree Q`, every non-root vertex has **exact** outgoing back-edge count
`1`. -/
theorem outBackEdges_card_eq_one_of_trivial_threeECC {Q : MultiGraph}
    (h2 : Q.IsTwoEdgeConnected) (htriv : ∀ i j : Fin Q.n, Q.ThreeEdgeConn i j → i = j)
    (T : DFSTree Q) {v : Fin Q.n} (hv : v ≠ T.root) :
    (T.outBackEdges v).card = 1 := by
  classical
  have hpos := (T.outBackEdges_nonempty_of_twoEdgeConn h2 hv).card_pos
  by_contra hne1
  have hge2 : 2 ≤ (T.outBackEdges v).card := by omega
  obtain ⟨b₁, hb1, b₂, hb2, hb_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < (T.outBackEdges v).card)
  -- WLOG `T.tin (T.hiEp b₁) ≤ T.tin (T.hiEp b₂)`
  suffices hmain : ∀ c₁ c₂ : Fin Q.m, c₁ ∈ T.outBackEdges v → c₂ ∈ T.outBackEdges v → c₁ ≠ c₂ →
      T.tin (T.hiEp c₁) ≤ T.tin (T.hiEp c₂) → False by
    rcases le_total (T.tin (T.hiEp b₁)) (T.tin (T.hiEp b₂)) with hle | hle
    · exact hmain b₁ b₂ hb1 hb2 hb_ne hle
    · exact hmain b₂ b₁ hb2 hb1 hb_ne.symm hle
  intro c₁ c₂ hc1 hc2 hc_ne hle12
  set h₁ := T.hiEp c₁
  set l₁ := T.loEp c₁
  set h₂ := T.hiEp c₂
  set l₂ := T.loEp c₂
  obtain ⟨hnt1, hl1v, hh1v⟩ := (T.mem_outBackEdges_iff v c₁).mp hc1
  obtain ⟨hnt2, hl2v, hh2v⟩ := (T.mem_outBackEdges_iff v c₂).mp hc2
  have hh1_le_h2 : T.tin h₁ ≤ T.tin h₂ := hle12
  have hh2_lt_v : T.tin h₂ < T.tin v := hh2v
  -- Pick `x ∈ T.subtree v` maximizing `T.tin x` with `l₁, l₂ ∈ T.subtree x`
  let S : Finset (Fin Q.n) :=
    (T.subtree v).filter fun u => l₁ ∈ T.subtree u ∧ l₂ ∈ T.subtree u
  have hvS : v ∈ S := Finset.mem_filter.mpr ⟨T.self_mem_subtree v, hl1v, hl2v⟩
  obtain ⟨x, hxS, hxmax⟩ := Finset.exists_max_image S T.tin ⟨v, hvS⟩
  obtain ⟨hxv, hl1x, hl2x⟩ := Finset.mem_filter.mp hxS
  have hx_v' := (T.mem_subtree_iff v x).mp hxv; rw [DFSTree.inSubtree_iff] at hx_v'
  have hh2_lt_x : T.tin h₂ < T.tin x := by omega
  have hh2_ne_x : h₂ ≠ x := fun h => by rw [h] at hh2_lt_x; exact Nat.lt_irrefl _ hh2_lt_x
  have hxh2 : x ∈ T.subtree h₂ := by
    have hl2_h2 := (T.hiEp_loEp_props c₂).2.1
    rcases T.subtree_disjoint_or_nested h₂ x with hd | hsub | hsub
    · exact absurd hl2x (Finset.disjoint_left.mp hd hl2_h2)
    · exfalso
      have h1 := (T.mem_subtree_iff x h₂).mp (hsub (T.self_mem_subtree h₂))
      rw [DFSTree.inSubtree_iff] at h1; omega
    · exact hsub (T.self_mem_subtree x)
  -- Show `Q.ThreeEdgeConn h₂ x`, contradicting `htriv`!
  have h3 : Q.ThreeEdgeConn h₂ x := by
    rw [threeEdgeConn_iff_forall_cut h2]
    intro e₁ e₂ A hcut
    suffices hnr : ∀ B, IsTwoEdgeCut Q e₁ e₂ B → T.root ∉ B → (h₂ ∈ B ↔ x ∈ B) by
      by_cases hr : T.root ∈ A
      · let B := Finset.univ \ A
        have hB : IsTwoEdgeCut Q e₁ e₂ B := by
          refine ⟨?_, ?_, hcut.2.2.1, fun e => ?_⟩
          · by_contra hne
            rw [Finset.not_nonempty_iff_eq_empty] at hne
            exact hcut.2.1 (Finset.eq_univ_iff_forall.mpr fun z => by
              by_contra hz
              have : z ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz⟩
              rw [hne] at this; exact Finset.notMem_empty z this)
          · intro heq; exact (Finset.mem_sdiff.mp (heq ▸ Finset.mem_univ T.root)).2 hr
          · rw [← hcut.2.2.2 e]; simp only [MultiGraph.crosses_iff]
            simp [B, or_comm]
        have := hnr B hB (fun hm => (Finset.mem_sdiff.mp hm).2 hr)
        simp only [B, Finset.mem_sdiff, Finset.mem_univ, true_and] at this
        exact not_iff_not.mp this
      · exact hnr A hcut hr
    intro B hB hrB
    rcases twoEdgeCut_classification h2 T hB hrB with
      ⟨u, _, b, _, hout_b, rfl⟩ | ⟨u, z, _, _, hzu, hzu_ne, _, hout_eq, rfl⟩
    · constructor
      · intro hh2u; exact T.subtree_subset_of_mem hh2u hxh2
      · intro hxu
        by_contra hh2u
        have hu_h2 : u ∈ T.subtree h₂ := by
          rcases T.subtree_disjoint_or_nested h₂ u with hd | hsub | hsub
          · exact absurd hxu (Finset.disjoint_left.mp hd hxh2)
          · exact absurd (hsub (T.self_mem_subtree h₂)) hh2u
          · exact hsub (T.self_mem_subtree u)
        have hu_h2' := (T.mem_subtree_iff h₂ u).mp hu_h2; rw [DFSTree.inSubtree_iff] at hu_h2'
        have hne_hu : h₂ ≠ u := fun h => hh2u (h ▸ T.self_mem_subtree u)
        have htin_lt : T.tin h₂ < T.tin u := by
          have : T.tin h₂ ≠ T.tin u := fun h => hne_hu (T.tin_inj h); omega
        have hc1u : c₁ ∈ T.outBackEdges u := (T.mem_outBackEdges_iff u c₁).mpr
          ⟨hnt1, T.subtree_subset_of_mem hxu hl1x, lt_of_le_of_lt hh1_le_h2 htin_lt⟩
        have hc2u : c₂ ∈ T.outBackEdges u := (T.mem_outBackEdges_iff u c₂).mpr
          ⟨hnt2, T.subtree_subset_of_mem hxu hl2x, htin_lt⟩
        rw [hout_b, Finset.mem_singleton] at hc1u hc2u
        exact hc_ne (hc1u.trans hc2u.symm)
    · constructor
      · intro hh2B
        obtain ⟨hh2u, hh2z⟩ := Finset.mem_sdiff.mp hh2B
        refine Finset.mem_sdiff.mpr ⟨T.subtree_subset_of_mem hh2u hxh2, fun hxz => ?_⟩
        have hz_h2 : z ∈ T.subtree h₂ := by
          rcases T.subtree_disjoint_or_nested h₂ z with hd | hsub | hsub
          · exact absurd hxz (Finset.disjoint_left.mp hd hxh2)
          · exact absurd (hsub (T.self_mem_subtree h₂)) hh2z
          · exact hsub (T.self_mem_subtree z)
        have hz_h2' := (T.mem_subtree_iff h₂ z).mp hz_h2; rw [DFSTree.inSubtree_iff] at hz_h2'
        have hne_hz : h₂ ≠ z := fun h => hh2z (h ▸ T.self_mem_subtree z)
        have htin_lt : T.tin h₂ < T.tin z := by
          have : T.tin h₂ ≠ T.tin z := fun h => hne_hz (T.tin_inj h); omega
        have hc2z : c₂ ∈ T.outBackEdges z := (T.mem_outBackEdges_iff z c₂).mpr
          ⟨hnt2, T.subtree_subset_of_mem hxz hl2x, htin_lt⟩
        have hc2u : c₂ ∈ T.outBackEdges u := hout_eq.symm ▸ hc2z
        have hlt_u : T.tin h₂ < T.tin u := ((T.mem_outBackEdges_iff u c₂).mp hc2u).2.2
        have hh2u' := (T.mem_subtree_iff u h₂).mp hh2u; rw [DFSTree.inSubtree_iff] at hh2u'
        omega
      · intro hxB
        obtain ⟨hxu, hxz⟩ := Finset.mem_sdiff.mp hxB
        by_contra hh2B
        have hh2u : h₂ ∉ T.subtree u := fun hm => by
          have hh2z : h₂ ∈ T.subtree z := by
            by_contra hnz; exact hh2B (Finset.mem_sdiff.mpr ⟨hm, hnz⟩)
          exact hxz (T.subtree_subset_of_mem hh2z hxh2)
        have hu_h2 : u ∈ T.subtree h₂ := by
          rcases T.subtree_disjoint_or_nested h₂ u with hd | hsub | hsub
          · exact absurd hxu (Finset.disjoint_left.mp hd hxh2)
          · exact absurd (hsub (T.self_mem_subtree h₂)) hh2u
          · exact hsub (T.self_mem_subtree u)
        have hu_h2' := (T.mem_subtree_iff h₂ u).mp hu_h2; rw [DFSTree.inSubtree_iff] at hu_h2'
        have hne_hu : h₂ ≠ u := fun h => hh2u (h ▸ T.self_mem_subtree u)
        have htin_lt : T.tin h₂ < T.tin u := by
          have : T.tin h₂ ≠ T.tin u := fun h => hne_hu (T.tin_inj h); omega
        have hc1z : c₁ ∈ T.outBackEdges z := hout_eq ▸ (T.mem_outBackEdges_iff u c₁).mpr
          ⟨hnt1, T.subtree_subset_of_mem hxu hl1x, lt_of_le_of_lt hh1_le_h2 htin_lt⟩
        have hc2z : c₂ ∈ T.outBackEdges z := hout_eq ▸ (T.mem_outBackEdges_iff u c₂).mpr
          ⟨hnt2, T.subtree_subset_of_mem hxu hl2x, htin_lt⟩
        have hl1z := ((T.mem_outBackEdges_iff z c₁).mp hc1z).2.1
        have hl2z := ((T.mem_outBackEdges_iff z c₂).mp hc2z).2.1
        have hzx : z ∈ T.subtree x := by
          rcases T.subtree_disjoint_or_nested x z with hd | hsub | hsub
          · exact absurd hl1z (Finset.disjoint_left.mp hd hl1x)
          · exact absurd (hsub (T.self_mem_subtree x)) hxz
          · exact hsub (T.self_mem_subtree z)
        have hzv : z ∈ T.subtree v := T.subtree_subset_of_mem hxv hzx
        have hzS : z ∈ S := Finset.mem_filter.mpr ⟨hzv, hl1z, hl2z⟩
        have hzx' := (T.mem_subtree_iff x z).mp hzx; rw [DFSTree.inSubtree_iff] at hzx'
        have hne_xz : x ≠ z := fun h => hxz (h ▸ T.self_mem_subtree z)
        have htin_ne : T.tin x ≠ T.tin z := fun h => hne_xz (T.tin_inj h)
        have hle_max := hxmax z hzS
        omega
  exact hh2_ne_x (htriv h₂ x h3)

/-! ### Cycle partition of `Q` on a DFS tree `T : DFSTree Q` -/

/-- Unique outgoing back-edge of a non-root vertex `v` in a cactus DFS tree `T`. -/
noncomputable def cactusUpBack {Q : MultiGraph} (h2 : Q.IsTwoEdgeConnected)
    (_htriv : ∀ i j, Q.ThreeEdgeConn i j → i = j) (T : DFSTree Q)
    (v : Fin Q.n) (hv : v ≠ T.root) : Fin Q.m :=
  (T.outBackEdges_nonempty_of_twoEdgeConn h2 hv).choose

theorem cactusUpBack_mem {Q : MultiGraph} (h2 : Q.IsTwoEdgeConnected)
    (htriv : ∀ i j, Q.ThreeEdgeConn i j → i = j) (T : DFSTree Q)
    {v : Fin Q.n} (hv : v ≠ T.root) :
    cactusUpBack h2 htriv T v hv ∈ T.outBackEdges v :=
  (T.outBackEdges_nonempty_of_twoEdgeConn h2 hv).choose_spec

theorem outBackEdges_eq_singleton_cactusUpBack {Q : MultiGraph} (h2 : Q.IsTwoEdgeConnected)
    (htriv : ∀ i j, Q.ThreeEdgeConn i j → i = j) (T : DFSTree Q)
    {v : Fin Q.n} (hv : v ≠ T.root) :
    T.outBackEdges v = {cactusUpBack h2 htriv T v hv} := by
  have hcard := outBackEdges_card_eq_one_of_trivial_threeECC h2 htriv T hv
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcard
  have hm := cactusUpBack_mem h2 htriv T hv
  rw [hb, Finset.mem_singleton] at hm
  rw [hb, hm]

/-- Cycle identifier (`Fin Q.m` back-edge representative) of every edge `q : Fin Q.m` of a cactus
`Q` with DFS tree `T`. -/
noncomputable def cactusCycId {Q : MultiGraph} (h2 : Q.IsTwoEdgeConnected)
    (htriv : ∀ i j, Q.ThreeEdgeConn i j → i = j) (T : DFSTree Q) (q : Fin Q.m) : Fin Q.m := by
  classical
  exact if h : T.IsTreeEdge q then
    cactusUpBack h2 htriv T h.choose h.choose_spec.1
  else q

theorem cactusCycId_parentEdge {Q : MultiGraph} (h2 : Q.IsTwoEdgeConnected)
    (htriv : ∀ i j, Q.ThreeEdgeConn i j → i = j) (T : DFSTree Q)
    {v : Fin Q.n} (hv : v ≠ T.root) :
    cactusCycId h2 htriv T (T.parentEdge v) = cactusUpBack h2 htriv T v hv := by
  classical
  have ht : T.IsTreeEdge (T.parentEdge v) := ⟨v, hv, rfl⟩
  simp only [cactusCycId, ht, ↓reduceDIte]
  have heq : ht.choose = v := T.parentEdge_inj ht.choose v ht.choose_spec.1 hv ht.choose_spec.2
  congr 1

theorem cactusCycId_backEdge {Q : MultiGraph} (h2 : Q.IsTwoEdgeConnected)
    (htriv : ∀ i j, Q.ThreeEdgeConn i j → i = j) (T : DFSTree Q)
    {b : Fin Q.m} (hb : ¬T.IsTreeEdge b) :
    cactusCycId h2 htriv T b = b := by
  classical
  simp only [cactusCycId, hb, ↓reduceDIte]

/-- Vertex set of the fundamental cactus cycle `Γ(b)` for a non-tree edge `b` of `T`. -/
noncomputable def cactusCycVerts {Q : MultiGraph} (h2 : Q.IsTwoEdgeConnected)
    (htriv : ∀ i j, Q.ThreeEdgeConn i j → i = j) (T : DFSTree Q) (b : Fin Q.m) :
    Finset (Fin Q.n) := by
  classical
  exact Finset.univ.filter fun v =>
    v = T.hiEp b ∨ ∃ hv : v ≠ T.root, cactusUpBack h2 htriv T v hv = b

theorem mem_cactusCycVerts_iff {Q : MultiGraph} (h2 : Q.IsTwoEdgeConnected)
    (htriv : ∀ i j, Q.ThreeEdgeConn i j → i = j) (T : DFSTree Q) (b : Fin Q.m) (v : Fin Q.n) :
    v ∈ cactusCycVerts h2 htriv T b ↔
      v = T.hiEp b ∨ ∃ hv : v ≠ T.root, cactusUpBack h2 htriv T v hv = b := by
  classical
  simp [cactusCycVerts]

/-- In a cactus DFS tree, `v ≠ root` has `cactusUpBack v = b` iff `b` leaves `T.subtree v`. -/
theorem cactusUpBack_eq_iff {Q : MultiGraph} (h2 : Q.IsTwoEdgeConnected)
    (htriv : ∀ i j, Q.ThreeEdgeConn i j → i = j) (T : DFSTree Q)
    {v : Fin Q.n} (hv : v ≠ T.root) (b : Fin Q.m) :
    cactusUpBack h2 htriv T v hv = b ↔ b ∈ T.outBackEdges v := by
  rw [outBackEdges_eq_singleton_cactusUpBack h2 htriv T hv, Finset.mem_singleton]
  exact eq_comm

/-- Two distinct edges of a cactus `Q` form a 2-edge-cut iff they belong to the same fundamental
cycle (`cactusCycId q₁ = cactusCycId q₂`). -/
theorem isTwoEdgeCut_cactus_iff_cycId_eq {Q : MultiGraph} (h2 : Q.IsTwoEdgeConnected)
    (htriv : ∀ i j, Q.ThreeEdgeConn i j → i = j) (T : DFSTree Q) (q₁ q₂ : Fin Q.m)
    (hne : q₁ ≠ q₂) :
    (∃ A, IsTwoEdgeCut Q q₁ q₂ A) ↔
      cactusCycId h2 htriv T q₁ = cactusCycId h2 htriv T q₂ := by
  classical
  constructor
  · rintro ⟨A, hcut⟩
    -- Pass to the side not containing `T.root`
    suffices hnr : ∀ B, IsTwoEdgeCut Q q₁ q₂ B → T.root ∉ B →
        cactusCycId h2 htriv T q₁ = cactusCycId h2 htriv T q₂ by
      by_cases hr : T.root ∈ A
      · let B := Finset.univ \ A
        refine hnr B ⟨?_, ?_, hcut.2.2.1, fun e => ?_⟩ (fun hm => (Finset.mem_sdiff.mp hm).2 hr)
        · by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
          exact hcut.2.1 (Finset.eq_univ_iff_forall.mpr fun z => by
            by_contra hz
            have : z ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz⟩
            rw [he] at this; exact Finset.notMem_empty z this)
        · intro heq; exact (Finset.mem_sdiff.mp (heq ▸ Finset.mem_univ T.root)).2 hr
        · rw [← hcut.2.2.2 e]; simp only [MultiGraph.crosses_iff]
          simp [B, or_comm]
      · exact hnr A hcut hr
    intro B hB hrB
    rcases twoEdgeCut_classification h2 T hB hrB with
      ⟨u, hu, b, hpair, hout, _⟩ | ⟨u, z, hu, hz, _, _, hpair, hout_eq, _⟩
    · have hbu : cactusUpBack h2 htriv T u hu = b :=
        (cactusUpBack_eq_iff h2 htriv T hu b).mpr (by rw [hout]; exact Finset.mem_singleton_self _)
      have hnt : ¬T.IsTreeEdge b :=
        ((T.mem_outBackEdges u b).mp (by rw [hout]; exact Finset.mem_singleton_self _)).1
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [cactusCycId_parentEdge h2 htriv T hu, cactusCycId_backEdge h2 htriv T hnt, hbu]
      · rw [cactusCycId_backEdge h2 htriv T hnt, cactusCycId_parentEdge h2 htriv T hu, hbu]
    · have hu_eq := outBackEdges_eq_singleton_cactusUpBack h2 htriv T hu
      have hz_eq := outBackEdges_eq_singleton_cactusUpBack h2 htriv T hz
      have hub : cactusUpBack h2 htriv T u hu = cactusUpBack h2 htriv T z hz := by
        rw [hu_eq, hz_eq] at hout_eq; exact Finset.singleton_injective hout_eq
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [cactusCycId_parentEdge h2 htriv T hu, cactusCycId_parentEdge h2 htriv T hz, hub]
      · rw [cactusCycId_parentEdge h2 htriv T hz, cactusCycId_parentEdge h2 htriv T hu, hub]
  · intro heq
    have cut_from_deg : ∀ A : Finset (Fin Q.n), A.Nonempty → A ≠ Finset.univ →
        Q.cutDeg A = 2 → Q.Crosses A q₁ → Q.Crosses A q₂ → IsTwoEdgeCut Q q₁ q₂ A := by
      intro A hneA hpropA hdeg hc1 hc2
      obtain ⟨e₁, e₂, hcut⟩ := Q.exists_isTwoEdgeCut_of_cutDeg_eq_two hneA hpropA hdeg
      have hm1 := (hcut.2.2.2 q₁).mp hc1
      have hm2 := (hcut.2.2.2 q₂).mp hc2
      refine ⟨hcut.1, hcut.2.1, hne, fun e => ?_⟩
      rw [hcut.2.2.2 e]
      rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
      · exact absurd rfl hne
      · rfl
      · exact or_comm
      · exact absurd rfl hne
    by_cases ht1 : T.IsTreeEdge q₁ <;> by_cases ht2 : T.IsTreeEdge q₂
    · obtain ⟨u, hu, rfl⟩ := ht1
      obtain ⟨z, hz, rfl⟩ := ht2
      rw [cactusCycId_parentEdge h2 htriv T hu, cactusCycId_parentEdge h2 htriv T hz] at heq
      have hout_eq : T.outBackEdges u = T.outBackEdges z := by
        rw [outBackEdges_eq_singleton_cactusUpBack h2 htriv T hu,
          outBackEdges_eq_singleton_cactusUpBack h2 htriv T hz, heq]
      have huz_ne : u ≠ z := fun h => hne (congrArg T.parentEdge h)
      have hlo_both : T.loEp (cactusUpBack h2 htriv T u hu) ∈ T.subtree u ∧
          T.loEp (cactusUpBack h2 htriv T u hu) ∈ T.subtree z :=
        ⟨((T.mem_outBackEdges_iff u _).mp (cactusUpBack_mem h2 htriv T hu)).2.1,
         ((T.mem_outBackEdges_iff z _).mp (heq ▸ cactusUpBack_mem h2 htriv T hz)).2.1⟩
      suffices hord : ∀ a b : Fin Q.n, a ≠ T.root → b ≠ T.root →
          T.outBackEdges a = T.outBackEdges b → b ∈ T.subtree a → b ≠ a →
          ∃ A, IsTwoEdgeCut Q (T.parentEdge a) (T.parentEdge b) A by
        rcases T.subtree_disjoint_or_nested u z with hd | hsub | hsub
        · exact absurd hlo_both.2 (Finset.disjoint_left.mp hd hlo_both.1)
        · obtain ⟨A, hA⟩ := hord z u hz hu hout_eq.symm (hsub (T.self_mem_subtree u)) huz_ne
          exact ⟨A, hA.1, hA.2.1, hne, fun e => by rw [hA.2.2.2 e, or_comm]⟩
        · exact hord u z hu hz hout_eq (hsub (T.self_mem_subtree z)) huz_ne.symm
      intro a b ha hb hout_ab hba hba_ne
      let A := T.subtree a \ T.subtree b
      have haA : a ∈ A := Finset.mem_sdiff.mpr ⟨T.self_mem_subtree a, fun hm => by
        have h1 := (T.mem_subtree_iff a b).mp hba; have h2' := (T.mem_subtree_iff b a).mp hm
        rw [DFSTree.inSubtree_iff] at h1 h2'
        exact hba_ne (T.tin_inj (le_antisymm h2'.1 h1.1))⟩
      have hb_not : b ∉ A := fun hm => (Finset.mem_sdiff.mp hm).2 (T.self_mem_subtree b)
      have hdeg : Q.cutDeg A = 2 := by
        rw [Q.cutDeg_sdiff_subtree T hba hba_ne (hout_ab.symm ▸ Finset.Subset.refl _)]
        simp only [ha, ↓reduceIte, hout_ab, Nat.sub_self]
      have hcr_a : Q.Crosses A (T.parentEdge a) := by
        have hp := T.parent_props a ha
        have hpa_not : T.parent a ∉ A := fun hm => by
          have h1 := (T.mem_subtree_iff a _).mp (Finset.mem_sdiff.mp hm).1
          rw [DFSTree.inSubtree_iff] at h1; omega
        rcases hp.2.2 with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
        · exact Or.inr ⟨h1.symm ▸ hpa_not, h2'.symm ▸ haA⟩
        · exact Or.inl ⟨h1.symm ▸ haA, h2'.symm ▸ hpa_not⟩
      have hcr_b : Q.Crosses A (T.parentEdge b) := by
        have hp := T.parent_props b hb
        have hpb_in : T.parent b ∈ A := Finset.mem_sdiff.mpr
          ⟨(T.mem_subtree_iff a _).mpr (T.parent_step_in a b hb ((T.mem_subtree_iff a b).mp hba).1
            ((T.mem_subtree_iff a b).mp hba).2 hba_ne.symm),
          fun hm => by have h1 :=
            (T.mem_subtree_iff b _).mp hm; rw [DFSTree.inSubtree_iff] at h1; omega⟩
        rcases hp.2.2 with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
        · exact Or.inl ⟨h1.symm ▸ hpb_in, h2'.symm ▸ hb_not⟩
        · exact Or.inr ⟨h1.symm ▸ hb_not, h2'.symm ▸ hpb_in⟩
      exact ⟨A, by
        obtain ⟨e₁, e₂, hcut⟩ := Q.exists_isTwoEdgeCut_of_cutDeg_eq_two ⟨a, haA⟩
          (fun huniv => hb_not (huniv ▸ Finset.mem_univ b)) hdeg
        have hm1 := (hcut.2.2.2 (T.parentEdge a)).mp hcr_a
        have hm2 := (hcut.2.2.2 (T.parentEdge b)).mp hcr_b
        have hne_ab : T.parentEdge a ≠ T.parentEdge b := fun h =>
          hba_ne (T.parentEdge_inj a b ha hb h).symm
        refine ⟨hcut.1, hcut.2.1, hne_ab, fun e => ?_⟩
        rw [hcut.2.2.2 e]
        rcases hm1 with h1 | h1 <;> rcases hm2 with h2' | h2'
        · exact absurd (h1.trans h2'.symm) hne_ab
        · rw [h1, h2']
        · rw [h1, h2', or_comm]
        · exact absurd (h1.trans h2'.symm) hne_ab⟩
    · obtain ⟨u, hu, rfl⟩ := ht1
      rw [cactusCycId_parentEdge h2 htriv T hu, cactusCycId_backEdge h2 htriv T ht2] at heq
      have hdeg : Q.cutDeg (T.subtree u) = 2 := by
        rw [Q.cutDeg_subtree T u, outBackEdges_card_eq_one_of_trivial_threeECC h2 htriv T hu]
        simp only [hu, ↓reduceIte]
      have hr_not : T.root ∉ T.subtree u := fun hm => by
        have h1 := (T.mem_subtree_iff u T.root).mp hm; rw [DFSTree.inSubtree_iff] at h1
        have := T.tin_root; exact hu (T.tin_inj (by omega))
      have hc1 : Q.Crosses (T.subtree u) (T.parentEdge u) :=
        (T.parentEdge_crosses_subtree_iff hu).mpr rfl
      have hc2 : Q.Crosses (T.subtree u) q₂ :=
        ((T.mem_outBackEdges u q₂).mp (heq ▸ cactusUpBack_mem h2 htriv T hu)).2
      exact ⟨T.subtree u, cut_from_deg (T.subtree u) ⟨u, T.self_mem_subtree u⟩
        (fun huniv => hr_not (huniv ▸ Finset.mem_univ T.root)) hdeg hc1 hc2⟩
    · obtain ⟨u, hu, rfl⟩ := ht2
      rw [cactusCycId_backEdge h2 htriv T ht1, cactusCycId_parentEdge h2 htriv T hu] at heq
      have hdeg : Q.cutDeg (T.subtree u) = 2 := by
        rw [Q.cutDeg_subtree T u, outBackEdges_card_eq_one_of_trivial_threeECC h2 htriv T hu]
        simp only [hu, ↓reduceIte]
      have hr_not : T.root ∉ T.subtree u := fun hm => by
        have h1 := (T.mem_subtree_iff u T.root).mp hm; rw [DFSTree.inSubtree_iff] at h1
        have := T.tin_root; exact hu (T.tin_inj (by omega))
      have hc1 : Q.Crosses (T.subtree u) q₁ :=
        ((T.mem_outBackEdges u q₁).mp (heq.symm ▸ cactusUpBack_mem h2 htriv T hu)).2
      have hc2 : Q.Crosses (T.subtree u) (T.parentEdge u) :=
        (T.parentEdge_crosses_subtree_iff hu).mpr rfl
      exact ⟨T.subtree u, cut_from_deg (T.subtree u) ⟨u, T.self_mem_subtree u⟩
        (fun huniv => hr_not (huniv ▸ Finset.mem_univ T.root)) hdeg hc1 hc2⟩
    · rw [cactusCycId_backEdge h2 htriv T ht1, cactusCycId_backEdge h2 htriv T ht2] at heq
      exact absurd heq hne

/-- **Directed cactus cycle property**: in a strongly connected cactus `Q_dir`, for any 2-edge-cut
`{q₁, q₂}` with side `A`, one of `q₁, q₂` leaves `A` and the other enters `A`. -/
theorem twoEdgeCut_opposite_dir_of_stronglyConnected {Q_dir : MultiDigraph}
    {hnl : ∀ e, Q_dir.src e ≠ Q_dir.dst e} (hsc : Q_dir.IsStronglyConnected)
    {q₁ q₂ : Fin Q_dir.m} {A : Finset (Fin Q_dir.n)}
    (hcut : IsTwoEdgeCut (Q_dir.toMultiGraph hnl) q₁ q₂ A) :
    ((Q_dir.src q₁ ∈ A ∧ Q_dir.dst q₁ ∉ A) ∧ (Q_dir.src q₂ ∉ A ∧ Q_dir.dst q₂ ∈ A)) ∨
    ((Q_dir.src q₁ ∉ A ∧ Q_dir.dst q₁ ∈ A) ∧ (Q_dir.src q₂ ∈ A ∧ Q_dir.dst q₂ ∉ A)) := by
  obtain ⟨⟨u, hu⟩, hprop, hne12, hcr_iff⟩ := hcut
  have hnotA : ∃ v, v ∉ A := by
    by_contra hall; push Not at hall; exact hprop (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨v, hv⟩ := hnotA
  obtain ⟨e_out, hs_out, hd_out⟩ := Q_dir.exists_crossing_arc_of_reach (hsc u v) hu hv
  have he_out : e_out = q₁ ∨ e_out = q₂ := (hcr_iff e_out).mp (Or.inl ⟨hs_out, hd_out⟩)
  obtain ⟨e_in, hs_in', hd_in'⟩ := Q_dir.exists_crossing_arc_of_reach (hsc v u)
    (A := Finset.univ \ A) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩)
    (fun hm => (Finset.mem_sdiff.mp hm).2 hu)
  have hs_in : Q_dir.src e_in ∉ A := (Finset.mem_sdiff.mp hs_in').2
  have hd_in : Q_dir.dst e_in ∈ A := by
    by_contra hm; exact hd_in' (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hm⟩)
  have he_in : e_in = q₁ ∨ e_in = q₂ := (hcr_iff e_in).mp (Or.inr ⟨hs_in, hd_in⟩)
  rcases he_out with rfl | rfl <;> rcases he_in with heq | heq
  · rw [heq] at hs_in; exact absurd hs_out hs_in
  · rw [heq] at hs_in hd_in; exact Or.inl ⟨⟨hs_out, hd_out⟩, ⟨hs_in, hd_in⟩⟩
  · rw [heq] at hs_in hd_in; exact Or.inr ⟨⟨hs_in, hd_in⟩, ⟨hs_out, hd_out⟩⟩
  · rw [heq] at hs_in; exact absurd hs_out hs_in

/-- Every vertex `i ∈ cactusCycVerts b` has a unique outgoing edge and a unique incoming edge in
cycle `b` (and these two edges form a 2-edge-cut separating `i` from `cactusCycVerts b \ {i}`). -/
theorem cactusCycVerts_unique_in_out {Q_dir : MultiDigraph}
    {hnl : ∀ e, Q_dir.src e ≠ Q_dir.dst e} (hsc : Q_dir.IsStronglyConnected)
    (htriv : ∀ i j, (Q_dir.toMultiGraph hnl).ThreeEdgeConn i j → i = j)
    (T : DFSTree (Q_dir.toMultiGraph hnl)) {b : Fin Q_dir.m} (hb : ¬T.IsTreeEdge b)
    {i : Fin Q_dir.n}
    (hi : i ∈ cactusCycVerts (isTwoEdgeConnected_toMultiGraph hnl hsc) htriv T b) :
    ∃ q_out q_in : Fin Q_dir.m, q_out ≠ q_in ∧
      cactusCycId (isTwoEdgeConnected_toMultiGraph hnl hsc) htriv T q_out = b ∧
      cactusCycId (isTwoEdgeConnected_toMultiGraph hnl hsc) htriv T q_in = b ∧
      Q_dir.src q_out = i ∧ Q_dir.dst q_in = i ∧
      (∀ q : Fin Q_dir.m,
        cactusCycId (isTwoEdgeConnected_toMultiGraph hnl hsc) htriv T q = b →
        (Q_dir.src q = i ∨ Q_dir.dst q = i) → q = q_out ∨ q = q_in) := by
  classical
  let Q := Q_dir.toMultiGraph hnl
  have h2 : Q.IsTwoEdgeConnected := isTwoEdgeConnected_toMultiGraph hnl hsc
  -- Step 1: Collect the two edges of cycle `b` incident to `i`!
  have hpair : ∃ e₁ e₂ : Fin Q.m, e₁ ≠ e₂ ∧
      cactusCycId h2 htriv T e₁ = b ∧ cactusCycId h2 htriv T e₂ = b ∧
      (Q.ep1 e₁ = i ∨ Q.ep2 e₁ = i) ∧ (Q.ep1 e₂ = i ∨ Q.ep2 e₂ = i) ∧
      ∀ q, cactusCycId h2 htriv T q = b → (Q.ep1 q = i ∨ Q.ep2 q = i) → q = e₁ ∨ q = e₂ := by
    have hhl := T.hiEp_loEp_props b
    -- Helper: if `e` has `cactusCycId e = b`, either `e = b` or `e = parentEdge v` with `loEp b ∈
    -- T_v`
    have hmem_cyc : ∀ q, cactusCycId h2 htriv T q = b →
        q = b ∨ ∃ v, ∃ hv : v ≠ T.root, q = T.parentEdge v ∧ cactusUpBack h2 htriv T v hv = b := by
      intro q hq
      by_cases ht : T.IsTreeEdge q
      · obtain ⟨v, hv, rfl⟩ := ht
        rw [cactusCycId_parentEdge h2 htriv T hv] at hq
        exact Or.inr ⟨v, hv, rfl, hq⟩
      · rw [cactusCycId_backEdge h2 htriv T ht] at hq
        exact Or.inl hq
    -- Uniqueness of child of `i` in `cactusCycVerts b` (since `loEp b` lies in at most 1 child!)
    have huniq_child : ∀ c₁ c₂ : Fin Q.n, ∀ hc₁ : c₁ ≠ T.root, ∀ hc₂ : c₂ ≠ T.root,
        T.parent c₁ = i → T.parent c₂ = i →
        cactusUpBack h2 htriv T c₁ hc₁ = b → cactusUpBack h2 htriv T c₂ hc₂ = b → c₁ = c₂ := by
      intro c₁ c₂ hc₁ hc₂ hp1 hp2 hb1 hb2
      have hlo1 := ((T.mem_outBackEdges_iff c₁ b).mp
        ((cactusUpBack_eq_iff h2 htriv T hc₁ b).mp hb1)).2.1
      have hlo2 := ((T.mem_outBackEdges_iff c₂ b).mp
        ((cactusUpBack_eq_iff h2 htriv T hc₂ b).mp hb2)).2.1
      by_contra hne
      exact Finset.disjoint_left.mp
        (T.disjoint_subtree_children ((T.mem_childrenSet i c₁).mpr ⟨hc₁, hp1⟩)
          ((T.mem_childrenSet i c₂).mpr ⟨hc₂, hp2⟩) hne) hlo1 hlo2
    have hinc_parent : ∀ v (hv : v ≠ T.root),
        (Q.ep1 (T.parentEdge v) = i ∨ Q.ep2 (T.parentEdge v) = i) →
        v = i ∨ T.parent v = i := by
      intro v hv hinc
      rcases (T.parent_props v hv).2.2 with ⟨h1, h2'⟩ | ⟨h1, h2'⟩ <;> rcases hinc with h | h
      · exact Or.inr (h1.symm.trans h)
      · exact Or.inl (h2'.symm.trans h)
      · exact Or.inl (h1.symm.trans h)
      · exact Or.inr (h2'.symm.trans h)
    have hinc_b : (Q.ep1 b = i ∨ Q.ep2 b = i) → i = T.hiEp b ∨ i = T.loEp b := by
      intro hinc
      rcases hhl.2.2 with ⟨h1, h2'⟩ | ⟨h1, h2'⟩ <;> rcases hinc with h | h
      · exact Or.inl (h.symm.trans h1)
      · exact Or.inr (h.symm.trans h2')
      · exact Or.inr (h.symm.trans h1)
      · exact Or.inl (h.symm.trans h2')
    rcases (mem_cactusCycVerts_iff h2 htriv T b i).mp hi with rfl | ⟨hi_nr, hi_up⟩
    · -- Case 1: `i = T.hiEp b` — incident edges are `b` and `parentEdge c`
      have hne_lo : T.loEp b ≠ T.hiEp b := fun h => by
        have := hhl.1; rw [h] at this; exact Nat.lt_irrefl _ this
      obtain ⟨c, hc, hlo_c⟩ := T.exists_unique_child_subtree hhl.2.1 hne_lo
      obtain ⟨hc_nr, hc_par⟩ := (T.mem_childrenSet _ c).mp hc
      have hcb : cactusUpBack h2 htriv T c hc_nr = b :=
        (cactusUpBack_eq_iff h2 htriv T hc_nr b).mpr
          ((T.mem_outBackEdges_iff c b).mpr ⟨hb, hlo_c, (child_mem_subtree hc).2.2.2⟩)
      have hne_bc : b ≠ T.parentEdge c := fun h => hb ⟨c, hc_nr, h.symm⟩
      refine ⟨b, T.parentEdge c, hne_bc, cactusCycId_backEdge h2 htriv T hb,
        by rw [cactusCycId_parentEdge h2 htriv T hc_nr, hcb], ?_, ?_, ?_⟩
      · rcases hhl.2.2 with ⟨h1, _⟩ | ⟨_, h2'⟩
        · exact Or.inl h1
        · exact Or.inr h2'
      · rcases (T.parent_props c hc_nr).2.2 with ⟨h1, _⟩ | ⟨_, h2'⟩
        · exact Or.inl (h1.trans hc_par)
        · exact Or.inr (h2'.trans hc_par)
      · intro q hq hinc
        rcases hmem_cyc q hq with rfl | ⟨v, hv, rfl, hvb⟩
        · exact Or.inl rfl
        · rcases hinc_parent v hv hinc with rfl | hpar
          · exfalso
            have := ((T.mem_outBackEdges_iff _ b).mp
              ((cactusUpBack_eq_iff h2 htriv T hv b).mp hvb)).2.2
            exact Nat.lt_irrefl _ this
          · right; exact congrArg T.parentEdge (huniq_child v c hv hc_nr hpar hc_par hvb hcb)
    · -- Case 2: `i ≠ T.root` and `cactusUpBack i = b`
      have hi_mem_b := (cactusUpBack_eq_iff h2 htriv T hi_nr b).mp hi_up
      obtain ⟨_, hlo_i, hhi_lt_i⟩ := (T.mem_outBackEdges_iff i b).mp hi_mem_b
      by_cases hi_lo : T.loEp b = i
      · -- Subcase 2a: `i = T.loEp b` — incident edges are `b` and `parentEdge i`
        have hne_bi : b ≠ T.parentEdge i := fun h => hb ⟨i, hi_nr, h.symm⟩
        refine ⟨b, T.parentEdge i, hne_bi, cactusCycId_backEdge h2 htriv T hb,
          by rw [cactusCycId_parentEdge h2 htriv T hi_nr, hi_up], ?_, ?_, ?_⟩
        · rcases hhl.2.2 with ⟨_, h2'⟩ | ⟨h1, _⟩
          · exact Or.inr (h2'.trans hi_lo)
          · exact Or.inl (h1.trans hi_lo)
        · rcases (T.parent_props i hi_nr).2.2 with ⟨_, h2'⟩ | ⟨h1, _⟩
          · exact Or.inr h2'
          · exact Or.inl h1
        · intro q hq hinc
          rcases hmem_cyc q hq with rfl | ⟨v, hv, rfl, hvb⟩
          · exact Or.inl rfl
          · rcases hinc_parent v hv hinc with rfl | hpar
            · exact Or.inr rfl
            · exfalso
              have hlo_v := ((T.mem_outBackEdges_iff v b).mp
                ((cactusUpBack_eq_iff h2 htriv T hv b).mp hvb)).2.1
              rw [hi_lo] at hlo_v
              have h1 := (T.mem_subtree_iff v i).mp hlo_v
              have hp := (T.parent_props v hv).1; rw [hpar] at hp
              rw [DFSTree.inSubtree_iff] at h1; omega
      · -- Subcase 2b: `i` strictly between `hiEp b` and `loEp b` (`parentEdge i`/`parentEdge c`)
        obtain ⟨c, hc, hlo_c⟩ := T.exists_unique_child_subtree hlo_i hi_lo
        obtain ⟨hc_nr, hc_par⟩ := (T.mem_childrenSet i c).mp hc
        have htwc := (child_mem_subtree hc).2.2.2
        have hcb : cactusUpBack h2 htriv T c hc_nr = b :=
          (cactusUpBack_eq_iff h2 htriv T hc_nr b).mpr
            ((T.mem_outBackEdges_iff c b).mpr ⟨hb, hlo_c, by omega⟩)
        have hne_ic : T.parentEdge i ≠ T.parentEdge c := fun h => by
          have := T.parentEdge_inj i c hi_nr hc_nr h; subst this; omega
        refine ⟨T.parentEdge i, T.parentEdge c, hne_ic,
          by rw [cactusCycId_parentEdge h2 htriv T hi_nr, hi_up],
          by rw [cactusCycId_parentEdge h2 htriv T hc_nr, hcb], ?_, ?_, ?_⟩
        · rcases (T.parent_props i hi_nr).2.2 with ⟨_, h2'⟩ | ⟨h1, _⟩
          · exact Or.inr h2'
          · exact Or.inl h1
        · rcases (T.parent_props c hc_nr).2.2 with ⟨h1, _⟩ | ⟨_, h2'⟩
          · exact Or.inl (h1.trans hc_par)
          · exact Or.inr (h2'.trans hc_par)
        · intro q hq hinc
          rcases hmem_cyc q hq with rfl | ⟨v, hv, rfl, hvb⟩
          · exfalso
            rcases hinc_b hinc with h1 | h2'
            · rw [h1] at hhi_lt_i; exact Nat.lt_irrefl _ hhi_lt_i
            · exact hi_lo h2'.symm
          · rcases hinc_parent v hv hinc with rfl | hpar
            · exact Or.inl rfl
            · right; exact congrArg T.parentEdge (huniq_child v c hv hc_nr hpar hc_par hvb hcb)
  -- Step 2: By `isTwoEdgeCut_cactus_iff_cycId_eq` + `twoEdgeCut_opposite_dir_of_stronglyConnected`,
  -- one of `e₁, e₂` leaves `i` and the other enters `i`!
  obtain ⟨e₁, e₂, hne12, hc1, hc2, hinc1, hinc2, hall⟩ := hpair
  obtain ⟨A, hcut⟩ :=
    (isTwoEdgeCut_cactus_iff_cycId_eq h2 htriv T e₁ e₂ hne12).mpr (hc1.trans hc2.symm)
  -- Wait: `i` must belong to either `A` or `Finset.univ \ A`; passing to the side containing `i`:
  have hdir : (Q_dir.src e₁ = i ∧ Q_dir.dst e₂ = i) ∨ (Q_dir.src e₂ = i ∧ Q_dir.dst e₁ = i) := by
    change Q_dir.src e₁ = i ∨ Q_dir.dst e₁ = i at hinc1
    change Q_dir.src e₂ = i ∨ Q_dir.dst e₂ = i at hinc2
    rcases twoEdgeCut_opposite_dir_of_stronglyConnected hsc hcut with
      ⟨⟨hs1, hd1⟩, ⟨hs2, hd2⟩⟩ | ⟨⟨hs1, hd1⟩, ⟨hs2, hd2⟩⟩
    · by_cases hiA : i ∈ A
      · have hs1' : Q_dir.src e₁ = i := hinc1.resolve_right (fun h => hd1 (h ▸ hiA))
        have hd2' : Q_dir.dst e₂ = i := hinc2.resolve_left (fun h => hs2 (h ▸ hiA))
        exact Or.inl ⟨hs1', hd2'⟩
      · have hd1' : Q_dir.dst e₁ = i := hinc1.resolve_left (fun h => hiA (h ▸ hs1))
        have hs2' : Q_dir.src e₂ = i := hinc2.resolve_right (fun h => hiA (h ▸ hd2))
        exact Or.inr ⟨hs2', hd1'⟩
    · by_cases hiA : i ∈ A
      · have hd1' : Q_dir.dst e₁ = i := hinc1.resolve_left (fun h => hs1 (h ▸ hiA))
        have hs2' : Q_dir.src e₂ = i := hinc2.resolve_right (fun h => hd2 (h ▸ hiA))
        exact Or.inr ⟨hs2', hd1'⟩
      · have hs1' : Q_dir.src e₁ = i := hinc1.resolve_right (fun h => hiA (h ▸ hd1))
        have hd2' : Q_dir.dst e₂ = i := hinc2.resolve_left (fun h => hiA (h ▸ hs2))
        exact Or.inl ⟨hs1', hd2'⟩
  rcases hdir with ⟨hs1, hd2⟩ | ⟨hs2, hd1⟩
  · exact ⟨e₁, e₂, hne12, hc1, hc2, hs1, hd2, hall⟩
  · exact ⟨e₂, e₁, hne12.symm, hc2, hc1, hs2, hd1, fun q hq hinc => (hall q hq hinc).symm⟩

/-! ### Sink-cycle existence on a DFS-rooted cactus -/

/-- **Sink-cycle theorem**: given a 2-edge-connected cactus `Q` with `2 ≤ Q.n`, a DFS tree `T`, and
a pointer function `ptr : Fin Q.n → Fin Q.m` sending every vertex `i` to an incident fundamental
cycle `ptr i` (`¬T.IsTreeEdge (ptr i)` and `i ∈ cactusCycVerts (ptr i)`), there exists a sink
cycle `b*` (`¬T.IsTreeEdge b*`) such that `∀ x ∈ cactusCycVerts b*, ptr x = b*` — specifically any
cycle `b*` maximizing `T.tin (T.hiEp b)` among `{b | ¬T.IsTreeEdge b ∧ ptr (T.hiEp b) = b}`. -/
theorem exists_sink_cycle_of_pointers {Q : MultiGraph} (h2 : Q.IsTwoEdgeConnected)
    (htriv : ∀ i j, Q.ThreeEdgeConn i j → i = j) (T : DFSTree Q)
    (ptr : Fin Q.n → Fin Q.m)
    (hptr_nt : ∀ i : Fin Q.n, ¬T.IsTreeEdge (ptr i))
    (hptr_inc : ∀ i : Fin Q.n, i ∈ cactusCycVerts h2 htriv T (ptr i)) :
    ∃ b : Fin Q.m, ¬T.IsTreeEdge b ∧
      ∀ x ∈ cactusCycVerts h2 htriv T b, ptr x = b := by
  classical
  let Cands : Finset (Fin Q.m) :=
    Finset.univ.filter fun b => ¬T.IsTreeEdge b ∧ ptr (T.hiEp b) = b
  -- `ptr T.root` belongs to `Cands` since `T.root` has no parent cycle!
  have hroot_cand : ptr T.root ∈ Cands := by
    have hr_mem := (mem_cactusCycVerts_iff h2 htriv T (ptr T.root) T.root).mp (hptr_inc T.root)
    have hr_hi : T.root = T.hiEp (ptr T.root) := hr_mem.resolve_right (fun ⟨hnr, _⟩ => hnr rfl)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hptr_nt T.root, hr_hi ▸ rfl⟩
  obtain ⟨b, hb_mem, hb_max⟩ :=
    Finset.exists_max_image Cands (fun e => T.tin (T.hiEp e)) ⟨ptr T.root, hroot_cand⟩
  obtain ⟨hb_nt, hb_ptr⟩ := (Finset.mem_filter.mp hb_mem).2
  refine ⟨b, hb_nt, fun x hx => ?_⟩
  rcases (mem_cactusCycVerts_iff h2 htriv T b x).mp hx with rfl | ⟨hx_nr, hx_up⟩
  · exact hb_ptr
  · have hpx_mem := (mem_cactusCycVerts_iff h2 htriv T (ptr x) x).mp (hptr_inc x)
    rcases hpx_mem with hhi_eq | ⟨_, hup_eq⟩
    · -- `x = T.hiEp (ptr x)` implies `ptr x ∈ Cands`, contradicting maximality of `b`!
      exfalso
      have hcand : ptr x ∈ Cands :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hptr_nt x, hhi_eq ▸ rfl⟩
      have hle := hb_max (ptr x) hcand
      have hlt := ((T.mem_outBackEdges_iff x b).mp
        ((cactusUpBack_eq_iff h2 htriv T hx_nr b).mp hx_up)).2.2
      rw [← hhi_eq] at hle; omega
    · exact hup_eq.symm.trans hx_up

end Papers.arxiv_2605_13074
