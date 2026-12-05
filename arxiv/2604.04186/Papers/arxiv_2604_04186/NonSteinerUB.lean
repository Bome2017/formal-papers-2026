module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Hsien-Chih Chang, Jonathan
   Conroy, Arnold Filtser, Eunjin Oh, Nicole Wein, Da Wei Zheng, "DAG Covers for Structured
   Graphs: The Steiner Point Effect", arXiv:2604.04186, https://arxiv.org/abs/2604.04186.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04186.Defs
import Papers.arxiv_2604_04186.CentroidDecomp
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Steiner DAG Cover Upper Bound for Bounded-Treewidth Digraphs (Theorem 2)

Formalizes Theorem 2 (`thm:NonStienerUB`) and its accompanying Remark (Section 3,
`main.tex` lines 611–673):

Every `n`-vertex weighted digraph `G` of treewidth `tw` admits an exact non-Steiner
`(1, O(log n), O(n · tw · log² n))`-DAG cover (in fact with union extra-edge count
`O(n · tw · log n)`), and every DAG in the cover has treewidth `O(tw · log n)`.

Our construction builds a balanced-separator centroid decomposition tree `T` (`CentroidDecomp`)
of height `h ≤ Nat.log 2 n + 1` and assigns each vertex `v` a separating codeword
`S v ∈ Bool^{2(Nat.log 2 n + 1)}` (binary index concatenated with its bitwise complement).
In DAG `D_i`, vertices are totally ordered by the rank
- `(false, -(depth v), idx v)` for `S v i = false`, before
- `(true, +(depth v), idx v)` for `S v i = true`.

For every shortest path `u ↝ v`, letting `p` be the highest centroid node meeting the path at
some `z ∈ p.bag` and choosing `i` with `S u i = false`, `S v i = true`, every case satisfies
`rank_i(u) < rank_i(z) < rank_i(v)` (or direct edge `(u, v)` if `u ∈ p.bag` or `v ∈ p.bag`),
preserving `d_G(u, v)` exactly without missing detours through higher separator bags.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2604_04186

open scoped ENNReal

section Construction

variable {V : Type*}

/-- Separating codeword family of length `2 * b` on `Fin n`: the first `b` bits are the binary
representation of `idx`, and the last `b` bits are its bitwise complement. -/
private def codeword (b : ℕ) (idx : ℕ) (i : Fin (2 * b)) : Bool :=
  if i.1 < b then Nat.testBit idx i.1 else !(Nat.testBit idx (i.1 - b))

private lemma exists_codeword_false_true {b x y : ℕ} (hx : x < 2 ^ b) (hy : y < 2 ^ b)
    (hxy : x ≠ y) :
    ∃ i : Fin (2 * b), codeword b x i = false ∧ codeword b y i = true := by
  have hex : ∃ k : ℕ, Nat.testBit x k ≠ Nat.testBit y k := by
    by_contra hall
    push Not at hall
    exact hxy (Nat.eq_of_testBit_eq hall)
  obtain ⟨k, hk⟩ := hex
  have hkb : k < b := by
    by_contra hge
    push Not at hge
    have hx_lt : x < 2 ^ k := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hge)
    have hy_lt : y < 2 ^ k := lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) hge)
    rw [Nat.testBit_lt_two_pow hx_lt, Nat.testBit_lt_two_pow hy_lt] at hk
    exact hk rfl
  cases hxk : Nat.testBit x k
  · have hyk : Nat.testBit y k = true := by
      cases hyk' : Nat.testBit y k
      · exact (hk (hxk.trans hyk'.symm)).elim
      · rfl
    refine ⟨⟨k, by omega⟩, ?_, ?_⟩
    · simp [codeword, hkb, hxk]
    · simp [codeword, hkb, hyk]
  · have hyk : Nat.testBit y k = false := by
      cases hyk' : Nat.testBit y k
      · rfl
      · exact (hk (hxk.trans hyk'.symm)).elim
    refine ⟨⟨b + k, by omega⟩, ?_, ?_⟩
    · have hnot : ¬ (b + k < b) := by omega
      simp [codeword, hnot, hxk]
    · have hnot : ¬ (b + k < b) := by omega
      simp [codeword, hnot, hyk]

/-- Natural-number rank ordering for DAG `i` in the centroid-codeword construction:
vertices with `bit = false` precede vertices with `bit = true`; among `false` vertices, deeper
centroid nodes precede shallower ones; among `true` vertices, shallower centroid nodes precede
deeper ones. -/
private def dagRank (H N : ℕ) (bit : V → Bool) (depth idx : V → ℕ) (v : V) : ℕ :=
  if bit v = false then
    (H - depth v) * N + idx v
  else
    (H + 1 + depth v) * N + idx v

private lemma dagRank_lt_of_false_true {H N : ℕ} {bit : V → Bool} {depth idx : V → ℕ}
    {u v : V} (hd_u : depth u ≤ H) (hidx_u : idx u < N)
    (hu : bit u = false) (hv : bit v = true) :
    dagRank H N bit depth idx u < dagRank H N bit depth idx v := by
  unfold dagRank
  simp only [hu, hv, ↓reduceIte, Bool.true_eq_false]
  have h1 : (H - depth u) * N + idx u < (H - depth u + 1) * N := by
    rw [add_mul, one_mul]; omega
  have h2 : (H - depth u + 1) * N ≤ (H + 1 + depth v) * N :=
    Nat.mul_le_mul_right N (by omega)
  omega

private lemma dagRank_lt_of_false_false {H N : ℕ} {bit : V → Bool} {depth idx : V → ℕ}
    {u v : V} (hd_u : depth u ≤ H) (hidx_u : idx u < N)
    (hu : bit u = false) (hv : bit v = false) (hd : depth v < depth u) :
    dagRank H N bit depth idx u < dagRank H N bit depth idx v := by
  unfold dagRank
  simp only [hu, hv, ↓reduceIte]
  have h1 : (H - depth u) * N + idx u < (H - depth u + 1) * N := by
    rw [add_mul, one_mul]; omega
  have h2 : (H - depth u + 1) * N ≤ (H - depth v) * N :=
    Nat.mul_le_mul_right N (by omega)
  omega

private lemma dagRank_lt_of_true_true {H N : ℕ} {bit : V → Bool} {depth idx : V → ℕ}
    {u v : V} (hidx_u : idx u < N)
    (hu : bit u = true) (hv : bit v = true) (hd : depth u < depth v) :
    dagRank H N bit depth idx u < dagRank H N bit depth idx v := by
  unfold dagRank
  simp only [hu, hv, Bool.true_eq_false, ↓reduceIte]
  have h1 : (H + 1 + depth u) * N + idx u < (H + 1 + depth u + 1) * N := by nlinarith
  have h2 : (H + 1 + depth u + 1) * N ≤ (H + 1 + depth v) * N :=
    Nat.mul_le_mul_right N (by omega)
  omega

/-- Auxiliary DAG `D_i` on `V`: contains directed edge `(u, v)` of weight `d_G(u, v)` whenever
`rank u < rank v`, `u` can reach `v` in `G`, and `u, v` are linked through some centroid node `p`
with one endpoint in `p.bag` and the other in `p.verts`. -/
private noncomputable def centroidDAG (G : WeightedDigraph V)
    (T : CentroidTree V) (rank : V → ℕ) : WeightedDigraph V where
  Adj u v :=
    rank u < rank v ∧ G.Reachable u v ∧
      ∃ p : T.Node, (u ∈ p.bag ∧ v ∈ p.verts) ∨ (v ∈ p.bag ∧ u ∈ p.verts)
  loopless _ h := lt_irrefl _ h.1
  weight u v := (G.dist u v).toReal
  weight_nonneg _ := ENNReal.toReal_nonneg

private lemma centroidDAG_isDAG (G : WeightedDigraph V)
    (T : CentroidTree V) (rank : V → ℕ) :
    (centroidDAG G T rank).IsDAG :=
  WeightedDigraph.isDAG_of_rank rank fun _ _ h ↦ h.1

private lemma centroidDAG_dominates (G : WeightedDigraph V)
    (T : CentroidTree V) (rank : V → ℕ) (u v : V) :
    G.dist u v ≤ (centroidDAG G T rank).dist u v := by
  rw [WeightedDigraph.le_dist_iff]
  intro p
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    rw [WeightedDigraph.DWalk.walkWeight_cons]
    have hfin : G.dist a b ≠ ⊤ := WeightedDigraph.dist_ne_top_iff.mpr hab.2.1
    have hwt : ENNReal.ofReal ((centroidDAG G T rank).weight a b) = G.dist a b := by
      change ENNReal.ofReal (G.dist a b).toReal = G.dist a b
      exact ENNReal.ofReal_toReal hfin
    rw [hwt]
    exact (G.dist_triangle a b c).trans (add_le_add le_rfl ih)

private lemma centroidDAG_edge_dist {G : WeightedDigraph V}
    {T : CentroidTree V} {rank : V → ℕ} {u v : V}
    (hadj : (centroidDAG G T rank).Adj u v) :
    (centroidDAG G T rank).dist u v ≤ G.dist u v := by
  have hfin : G.dist u v ≠ ⊤ := WeightedDigraph.dist_ne_top_iff.mpr hadj.2.1
  calc (centroidDAG G T rank).dist u v
      ≤ ENNReal.ofReal ((centroidDAG G T rank).weight u v) :=
        (centroidDAG G T rank).dist_le_edge hadj
    _ = ENNReal.ofReal (G.dist u v).toReal := rfl
    _ = G.dist u v := ENNReal.ofReal_toReal hfin

private lemma centroidDAG_treewidth_le [Fintype V] (G : WeightedDigraph V)
    {T : CentroidTree V} (hT : T.IsValid G.underlyingGraph G.treewidth Finset.univ)
    (rank : V → ℕ) :
    (centroidDAG G T rank).treewidth ≤ T.height * (G.treewidth + 1) - 1 := by
  rw [WeightedDigraph.treewidth_eq]
  refine hT.treewidth_le_of_adj_ancestor (H := (centroidDAG G T rank).underlyingGraph) ?_
  intro u v huv
  rw [WeightedDigraph.underlyingGraph_adj] at huv
  rcases huv with h | h
  · exact h.2.2
  · rcases h.2.2 with ⟨p, h1 | h2⟩
    · exact ⟨p, Or.inr h1⟩
    · exact ⟨p, Or.inl h2⟩

end Construction

/-- **Theorem 2 (`thm:NonStienerUB`) and Remark** (Section 3,
`main.tex`, lines 611–673):

Every `n`-vertex weighted digraph `G` of treewidth `tw = G.treewidth` admits an exact non-Steiner
`(1, g, μ)`-DAG cover with:
- `g ≤ max 1 (4 * Nat.log 2 n)` DAGs (in particular `g ≤ 4 * Nat.log 2 n` for `n ≥ 2`),
- `μ ≤ 8 * n * tw * (Nat.log 2 n) ^ 2` extra edges in the union (in fact
  `μ ≤ 8 * n * tw * Nat.log 2 n`), and
- every DAG `D i` in the cover has treewidth at most `4 * tw * Nat.log 2 n`. -/
theorem nonSteiner_treewidth_upper_bound {V : Type*} [Fintype V] (G : WeightedDigraph V) :
    ∃ (g μ : ℕ) (D : Fin g → WeightedDigraph V),
      g ≤ max 1 (4 * Nat.log 2 (Fintype.card V)) ∧
      μ ≤ 8 * Fintype.card V * G.treewidth * (Nat.log 2 (Fintype.card V)) ^ 2 ∧
      G.IsNonSteinerDAGCover 1 g μ D ∧
      ∀ i : Fin g, (D i).treewidth ≤ 4 * G.treewidth * Nat.log 2 (Fintype.card V) := by
  classical
  let n := Fintype.card V
  by_cases htriv : n ≤ 1 ∨ G.treewidth = 0
  · -- Degenerate case (`n ≤ 1` or `tw = 0`): `G` has no edges, so `{G}` is a `(1, 1, 0)`-DAG cover.
    have hno_edge : ∀ u v : V, ¬ G.Adj u v := by
      intro u v huv
      rcases htriv with hn1 | htw0
      · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hn1
        exact G.loopless u (Subsingleton.elim v u ▸ huv)
      · rw [WeightedDigraph.treewidth_eq, SimpleGraph.treewidth_eq_zero_iff] at htw0
        have hu : G.underlyingGraph.Adj u v :=
          WeightedDigraph.underlyingGraph_adj.mpr (Or.inl huv)
        rw [htw0] at hu
        exact hu
    refine ⟨1, 0, fun _ ↦ G, le_max_left _ _, Nat.zero_le _, ?_, ?_⟩
    · rw [WeightedDigraph.isNonSteinerDAGCover_iff]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro _
        exact WeightedDigraph.isDAG_of_rank (fun _ : V ↦ 0) (fun u v h ↦ (hno_edge u v h).elim)
      · intro _ u v; exact le_rfl
      · intro u v _
        exact ⟨0, by simp⟩
      · exact Set.toFinite _
      · have hempty : G.nonSteinerExtraEdgeSet (fun _ : Fin 1 ↦ G) = ∅ := by
          ext ⟨u, v⟩
          simp [WeightedDigraph.mem_nonSteinerExtraEdgeSet_iff, hno_edge u v]
        rw [hempty, Set.ncard_empty]
    · intro _
      have hbot : G.underlyingGraph = ⊥ := by
        ext u v
        simp [WeightedDigraph.underlyingGraph_adj, hno_edge u v, hno_edge v u]
      rw [WeightedDigraph.treewidth_eq, hbot, SimpleGraph.treewidth_bot]
      exact Nat.zero_le _
  · push Not at htriv
    obtain ⟨hn2, htw_pos⟩ := htriv
    have hlog_pos : 1 ≤ Nat.log 2 n :=
      Nat.le_log_of_pow_le (by norm_num) (by omega)
    have huniv_ne : (Finset.univ : Finset V).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      have : n = 0 := by
        dsimp [n]
        rw [← Finset.card_univ, h, Finset.card_empty]
      omega
    obtain ⟨T, hT_raw⟩ :=
      CentroidTree.exists_valid_centroidTree G.underlyingGraph Finset.univ huniv_ne
    have hT : T.IsValid G.underlyingGraph G.treewidth Finset.univ := by
      rwa [WeightedDigraph.treewidth_eq]
    have hheight : T.height ≤ Nat.log 2 n + 1 := by
      simpa [n] using hT.height_le huniv_ne
    let b := Nat.log 2 n + 1
    let g := 2 * b
    let e : V ≃ Fin n := Fintype.equivFin V
    let idx : V → ℕ := fun v ↦ (e v).1
    let depth : V → ℕ := fun v ↦ hT.vertexDepth v
    have hdepth_le : ∀ v : V, depth v ≤ T.height := by
      intro v
      obtain ⟨p, hp, _⟩ := hT.existsUnique_homeNode (Finset.mem_univ v)
      have heq : depth v = p.depth := hT.vertexDepth_eq_of_mem_bag hp
      have hlt := CentroidTree.Node.depth_lt_height p
      omega
    have hidx_lt : ∀ v : V, idx v < n := fun v ↦ (e v).2
    let rk (i : Fin g) (v : V) : ℕ :=
      dagRank T.height n (fun w ↦ codeword b (idx w) i) depth idx v
    let D (i : Fin g) : WeightedDigraph V := centroidDAG G T (rk i)
    -- Bound the union of all edges across all `D i`.
    have : Finite T.Node := CentroidTree.Node.finite_node T
    let _ : Fintype T.Node := Fintype.ofFinite T.Node
    let U : Finset (V × V) :=
      Finset.univ.biUnion fun p : T.Node ↦ (p.bag ×ˢ p.verts) ∪ (p.verts ×ˢ p.bag)
    have hU_card : U.card ≤ 2 * (G.treewidth + 1) * n * T.height := by
      calc U.card
          ≤ ∑ p : T.Node, ((p.bag ×ˢ p.verts) ∪ (p.verts ×ˢ p.bag)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ p : T.Node, ((p.bag ×ˢ p.verts).card + (p.verts ×ˢ p.bag).card) :=
            Finset.sum_le_sum fun p _ ↦ Finset.card_union_le _ _
        _ = ∑ p : T.Node, (2 * (p.bag.card * p.verts.card)) := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            simp only [Finset.card_product]
            ring
        _ ≤ ∑ p : T.Node, (2 * ((G.treewidth + 1) * p.verts.card)) := by
            refine Finset.sum_le_sum fun p _ ↦ ?_
            have hbc : p.bag.card ≤ G.treewidth + 1 := hT.bag_card_le p
            exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hbc)
        _ = 2 * (G.treewidth + 1) * ∑ p : T.Node, p.verts.card := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ by ring
        _ = 2 * (G.treewidth + 1) *
              ∑ v : V, (Finset.univ.filter fun p : T.Node ↦ v ∈ p.verts).card := by
            congr 1
            trans ∑ p : T.Node, ∑ v : V, if v ∈ p.verts then 1 else 0
            · refine Finset.sum_congr rfl fun p _ ↦ ?_
              simp
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              simp
        _ ≤ 2 * (G.treewidth + 1) * ∑ _v : V, T.height := by
            refine Nat.mul_le_mul_left _ (Finset.sum_le_sum fun v _ ↦ ?_)
            have hnc := hT.card_nodes_containing_le v
            have hceq : (Finset.univ.filter fun p : T.Node ↦ v ∈ p.verts).card =
                ({p : T.Node | v ∈ p.verts}).ncard := by
              rw [← Set.ncard_coe_finset]
              congr 1
              ext p
              simp
            omega
        _ = 2 * (G.treewidth + 1) * n * T.height := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
            ring
    have hU_sub : G.nonSteinerExtraEdgeSet D ⊆ (U : Set (V × V)) := by
      rintro ⟨u, v⟩ huv
      rw [WeightedDigraph.mem_nonSteinerExtraEdgeSet_iff] at huv
      obtain ⟨⟨i, hi⟩, _⟩ := huv
      rcases hi.2.2 with ⟨p, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
      · simp only [U, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_union, Finset.mem_product]
        exact ⟨p, Or.inl ⟨hu, hv⟩⟩
      · simp only [U, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_union, Finset.mem_product]
        exact ⟨p, Or.inr ⟨hu, hv⟩⟩
    have hmu_tight : 2 * (G.treewidth + 1) * n * T.height ≤
        8 * n * G.treewidth * (Nat.log 2 n) ^ 2 := by
      have h1 : G.treewidth + 1 ≤ 2 * G.treewidth := by omega
      have h2 : T.height ≤ 2 * Nat.log 2 n := by omega
      have h3 : Nat.log 2 n ≤ (Nat.log 2 n) ^ 2 := by
        calc Nat.log 2 n = Nat.log 2 n * 1 := (mul_one _).symm
          _ ≤ Nat.log 2 n * Nat.log 2 n := Nat.mul_le_mul_left _ hlog_pos
          _ = (Nat.log 2 n) ^ 2 := (sq _).symm
      calc 2 * (G.treewidth + 1) * n * T.height
          ≤ 2 * (2 * G.treewidth) * n * (2 * Nat.log 2 n) := by
            refine Nat.mul_le_mul ?_ h2
            refine Nat.mul_le_mul_right n ?_
            exact Nat.mul_le_mul_left 2 h1
        _ = 8 * n * G.treewidth * Nat.log 2 n := by ring
        _ ≤ 8 * n * G.treewidth * (Nat.log 2 n) ^ 2 :=
            Nat.mul_le_mul_left _ h3
    refine ⟨g, 8 * n * G.treewidth * (Nat.log 2 n) ^ 2, D, ?_, le_rfl, ?_, ?_⟩
    · have hg_le : g ≤ 4 * Nat.log 2 n := by dsimp [g, b]; omega
      exact hg_le.trans (le_max_right _ _)
    · rw [WeightedDigraph.isNonSteinerDAGCover_iff]
      refine ⟨fun i ↦ centroidDAG_isDAG G T (rk i),
        fun i u v ↦ centroidDAG_dominates G T (rk i) u v,
        ?_, Set.toFinite _, ?_⟩
      · -- Exact stretch `1` for every reachable pair `(u, v)`.
        intro u v hreach
        rw [ENNReal.ofReal_one, one_mul]
        by_cases huv : u = v
        · subst huv
          exact ⟨⟨0, by dsimp [g, b]; omega⟩, by simp⟩
        · have hidx_ne : idx u ≠ idx v := fun heq ↦ huv (e.injective (Fin.ext heq))
          have hpow : n < 2 ^ b := Nat.lt_pow_succ_log_self (by norm_num) n
          obtain ⟨i, hiu, hiv⟩ := exists_codeword_false_true
            (lt_trans (hidx_lt u) hpow) (lt_trans (hidx_lt v) hpow) hidx_ne
          refine ⟨i, ?_⟩
          obtain ⟨w, _, hw_wt⟩ := G.exists_isPath_walkWeight_eq_dist hreach
          have hw_und : ∀ z ∈ w.toUnderlyingWalk.support, z ∈ (Finset.univ : Finset V) :=
            fun _ _ ↦ Finset.mem_univ _
          obtain ⟨p, hp_verts, z, hz_sup, hz_bag⟩ :=
            hT.exists_separator_node_of_walk w.toUnderlyingWalk hw_und
          rw [WeightedDigraph.DWalk.support_toUnderlyingWalk] at hp_verts hz_sup
          have hu_verts : u ∈ p.verts := hp_verts u w.start_mem_support
          have hv_verts : v ∈ p.verts := hp_verts v w.end_mem_support
          have hrk_uv : rk i u < rk i v :=
            dagRank_lt_of_false_true (hdepth_le u) (hidx_lt u) hiu hiv
          by_cases hub : u ∈ p.bag
          · have hadj : (D i).Adj u v := ⟨hrk_uv, hreach, ⟨p, Or.inl ⟨hub, hv_verts⟩⟩⟩
            exact centroidDAG_edge_dist hadj
          · by_cases hvb : v ∈ p.bag
            · have hadj : (D i).Adj u v := ⟨hrk_uv, hreach, ⟨p, Or.inr ⟨hvb, hu_verts⟩⟩⟩
              exact centroidDAG_edge_dist hadj
            · have hdz_u : depth z < depth u :=
                hT.vertexDepth_lt_of_mem_verts_sdiff_bag hz_bag hu_verts hub
              have hdz_v : depth z < depth v :=
                hT.vertexDepth_lt_of_mem_verts_sdiff_bag hz_bag hv_verts hvb
              have hrk_uz : rk i u < rk i z := by
                cases hiz : codeword b (idx z) i
                · exact dagRank_lt_of_false_false (hdepth_le u) (hidx_lt u) hiu hiz hdz_u
                · exact dagRank_lt_of_false_true (hdepth_le u) (hidx_lt u) hiu hiz
              have hrk_zv : rk i z < rk i v := by
                cases hiz : codeword b (idx z) i
                · exact dagRank_lt_of_false_true (hdepth_le z) (hidx_lt z) hiz hiv
                · exact dagRank_lt_of_true_true (hidx_lt z) hiz hiv hdz_v
              have hsum : G.dist u z + G.dist z v = G.dist u v :=
                G.dist_add_dist_eq_of_mem_shortest w hw_wt hz_sup
              have hne_top : G.dist u z + G.dist z v ≠ ⊤ :=
                hsum.symm ▸ WeightedDigraph.dist_ne_top_iff.mpr hreach
              have huz_reach : G.Reachable u z :=
                WeightedDigraph.dist_ne_top_iff.mp fun h ↦ hne_top (by rw [h, top_add])
              have hzv_reach : G.Reachable z v :=
                WeightedDigraph.dist_ne_top_iff.mp fun h ↦ hne_top (by rw [h, add_top])
              have hadj_uz : (D i).Adj u z := ⟨hrk_uz, huz_reach, ⟨p, Or.inr ⟨hz_bag, hu_verts⟩⟩⟩
              have hadj_zv : (D i).Adj z v := ⟨hrk_zv, hzv_reach, ⟨p, Or.inl ⟨hz_bag, hv_verts⟩⟩⟩
              calc (D i).dist u v
                  ≤ (D i).dist u z + (D i).dist z v := (D i).dist_triangle u z v
                _ ≤ G.dist u z + G.dist z v :=
                    add_le_add (centroidDAG_edge_dist hadj_uz) (centroidDAG_edge_dist hadj_zv)
                _ = G.dist u v := hsum
      · calc (G.nonSteinerExtraEdgeSet D).ncard
            ≤ (U : Set (V × V)).ncard := Set.ncard_le_ncard hU_sub (Finset.finite_toSet U)
          _ = U.card := Set.ncard_coe_finset U
          _ ≤ 2 * (G.treewidth + 1) * n * T.height := hU_card
          _ ≤ 8 * n * G.treewidth * (Nat.log 2 n) ^ 2 := hmu_tight
    · -- Treewidth bound for every DAG `D i` (Remark on Theorem 2).
      intro i
      have htw_i : (D i).treewidth ≤ T.height * (G.treewidth + 1) - 1 :=
        centroidDAG_treewidth_le G hT (rk i)
      have h1 : G.treewidth + 1 ≤ 2 * G.treewidth := by omega
      have h2 : T.height ≤ 2 * Nat.log 2 n := by omega
      have h3 : T.height * (G.treewidth + 1) ≤ 4 * G.treewidth * Nat.log 2 n := by
        calc T.height * (G.treewidth + 1)
            ≤ (2 * Nat.log 2 n) * (2 * G.treewidth) := Nat.mul_le_mul h2 h1
          _ = 4 * G.treewidth * Nat.log 2 n := by ring
      dsimp only [n] at h3
      omega

end Papers.arxiv_2604_04186
