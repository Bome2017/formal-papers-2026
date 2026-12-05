module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Gutin, Y. Hao, Y. Zhou, "An
   $O(k\log(n/k))$ Bound on Spanning Bipartite Connectivity", arXiv:2609.23262,
   https://arxiv.org/abs/2609.23262. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23262.AdmissiblePartition
public import Papers.arxiv_2609_23262.BipartiteBarrier

/-!
# Potential Function and Bipartite $k$-Connected Subgraph Extraction

This module formalizes under standard Lean axioms the two-colouring vertex bipartitions,
bichromatic attachment edge sets, merger subgraphs $J(W)$, exponential potential function
$\Phi(W)$, minimum-degree pruning invariant, and $k$-vertex-connected bipartite subgraph extraction
procedure from G. Gutin, Y. Hao, and Y. Zhou, *An $O(k\log(n/k))$ Bound on Spanning Bipartite
Connectivity* (`arXiv:2609.23262`).

## Main declarations

* `Papers.arxiv_2609_23262.vertexColor`: global vertex 2-colouring induced by a part-sign
  outcome `c : ↥P.parts → Bool`, proper on every chosen part graph `partGraph`.
* `Papers.arxiv_2609_23262.bichromEdges`: bichromatic subset $F_i \subseteq S_i$ of initial
  attachment edges under colouring outcome `c`, together with its inter-part compatibility
  decomposition `bichromEdges_filter_part_eq_ite` and cardinality formula
  `card_bichromEdges_eq_sum_ite`.
* `Papers.arxiv_2609_23262.partUnion` and `Papers.arxiv_2609_23262.retainedEdges`: vertex
  union $U(W) = \bigcup_{i \in W} V_i$ and retained bichromatic attachment edge set
  $F_i(W) = F_i \cap E(V_i, U(W) \setminus V_i)$.
* `Papers.arxiv_2609_23262.mergerGraph`: simple graph $J(W)$ on $U(W)$ formed by the chosen part
  subgraphs $H_i$ and retained attachment sets $F_i(W)$ for $i \in W$, proved to be a bipartite
  spanning subgraph of $G[U(W)]$ (`mergerGraph_le_induce`, `mergerGraph_isBipartite`) satisfying
  the singleton full-star degree identity `card_retainedEdges_eq_degree_of_singleton`.
* `Papers.arxiv_2609_23262.partWeight` and `Papers.arxiv_2609_23262.potential`: part weights
  $w_i \in \{1, \omega(k, d)\}$ and potential function
  $\Phi(W) = \sum_{i \in W} w_i 2^{-|F_i(W)|/(k - 1)}$, with non-singleton/singleton decomposition
  `potential_eq_sum_nonSingleton_add_singleton` and single-part normalization
  `potential_singleton_eq_one_of_one_lt`.
* `Papers.arxiv_2609_23262.degree_mergerGraph_ge_of_minimal` and
  `Papers.arxiv_2609_23262.minDegree_mergerGraph_ge_of_minimal`: any cardinality-minimal part set
  $W$ satisfying $|U(W)| \ge d$ and $\Phi(W) < 1$ has $\delta(J(W)) \ge k$.
* `Papers.arxiv_2609_23262.exists_kConnected_mergerGraph_of_potential_lt_one` and
  `Papers.arxiv_2609_23262.exists_hasSpanningBipartiteKConnected_of_potential_lt_one`: whenever
  $|U([t])| \ge d$ and $\Phi([t]) < 1$, there exists $W \subseteq [t]$ with $|W| \ge 2$,
  $|U(W)| \ge d$, and $J(W)$ bipartite and $k$-vertex-connected.

## Source correspondence

* Section 3 (lines 165–169): two-colouring outcomes and bichromatic attachment edge sets $F_i$
  (`vertexColor`, `vertexColor_of_mem_leftPart`, `vertexColor_of_mem_rightPart`,
  `vertexColor_ne_of_partGraph_adj`, `bichromEdges`, `bichromEdges_filter_part_eq_ite`,
  `card_bichromEdges_eq_sum_ite`).
* Section 3 (lines 170–179) and eq. (3): vertex unions $U(W)$
  (`partUnion`), retained edges $F_i(W)$ (`retainedEdges`), merger graphs $J(W)$ (`mergerGraph`,
  `mergerGraph_le_induce`, `mergerGraph_isBipartiteWith`, `mergerGraph_isBipartite`), matching
  property `retainedEdges_disjoint_of_one_lt`, and singleton full-star degree identity
  `card_retainedEdges_eq_degree_of_singleton`.
* Section 3, eq. (5) (`\label{eq:potential}`, lines 188–193) and Observation 3.3
  (`\label{obs:phi=1}`, lines 195–201): `partWeight`, `potential`,
  `potential_eq_sum_nonSingleton_add_singleton`, and `potential_singleton_eq_one_of_one_lt`.
* Section 3, Claim 3.7 (`\label{cl:mdk}`, lines 233–258): `degree_mergerGraph_ge_of_minimal` and
  `minDegree_mergerGraph_ge_of_minimal`.
* Section 3, Lemma 3.6 (`\label{lem:extraction}`, lines 223–287):
  `exists_kConnected_mergerGraph_of_potential_lt_one` and
  `exists_hasSpanningBipartiteKConnected_of_potential_lt_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_23262

/-! ### Two-colouring outcomes and bichromatic attachment edges -/

/-- Global vertex two-colouring induced by a part-orientation assignment `c : ↥P.parts → Bool`:
for a vertex `x` in part `i = partOf P x`, `vertexColor` assigns `c i` on `leftPart hPadm i` and
`!(c i)` on `rightPart hPadm i`. -/
noncomputable def vertexColor {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hPadm : IsAdmissiblePartition G k d P) (c : ↥P.parts → Bool) (x : V) : Bool :=
  if x ∈ leftPart hPadm (partOf P x) then c (partOf P x) else !(c (partOf P x))

/-- Definitional unfolding of `vertexColor`. -/
theorem vertexColor_def {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hPadm : IsAdmissiblePartition G k d P) (c : ↥P.parts → Bool) (x : V) :
    vertexColor hPadm c x =
      if x ∈ leftPart hPadm (partOf P x) then c (partOf P x) else !(c (partOf P x)) := by
  rfl

/-- Every vertex in `leftPart hPadm i` receives colour `c i`. -/
theorem vertexColor_of_mem_leftPart {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hPadm : IsAdmissiblePartition G k d P) (c : ↥P.parts → Bool)
    {i : ↥P.parts} {x : V} (hx : x ∈ leftPart hPadm i) :
    vertexColor hPadm c x = c i := by
  have hpart : partOf P x = i := partOf_eq_iff.mpr (leftPart_subset hPadm i hx)
  rw [vertexColor_def, hpart]
  split_ifs
  rfl

/-- Every vertex in `rightPart hPadm i` receives colour `!(c i)`. -/
theorem vertexColor_of_mem_rightPart {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hPadm : IsAdmissiblePartition G k d P) (c : ↥P.parts → Bool)
    {i : ↥P.parts} {x : V} (hx : x ∈ rightPart hPadm i) :
    vertexColor hPadm c x = !(c i) := by
  have hpart : partOf P x = i := partOf_eq_iff.mpr (rightPart_subset hPadm i hx)
  have hxnotL : x ∉ leftPart hPadm i :=
    Finset.disjoint_right.mp (disjoint_leftPart_rightPart hPadm i) hx
  rw [vertexColor_def, hpart]
  split_ifs
  rfl

/-- The induced global colouring `vertexColor hPadm c` is proper on every chosen part graph
`partGraph hPadm i`. -/
theorem vertexColor_ne_of_partGraph_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hPadm : IsAdmissiblePartition G k d P) (c : ↥P.parts → Bool)
    {i : ↥P.parts} {u v : ↥(i.1 : Set V)} (hadj : (partGraph hPadm i).Adj u v) :
    vertexColor hPadm c u.1 ≠ vertexColor hPadm c v.1 := by
  rcases partGraph_adj_mem_leftPart_rightPart hPadm i hadj with ⟨huL, hvR⟩ | ⟨huR, hvL⟩
  · rw [vertexColor_of_mem_leftPart hPadm c huL, vertexColor_of_mem_rightPart hPadm c hvR]
    cases c i <;> decide
  · rw [vertexColor_of_mem_rightPart hPadm c huR, vertexColor_of_mem_leftPart hPadm c hvL]
    cases c i <;> decide

/-- Bichromatic attachment edge set $F_i = \{xy \in S_i : c'(x) \ne c'(y)\}$ of part `i` under
colouring outcome `c`. -/
noncomputable def bichromEdges {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (c : ↥P.parts → Bool) (i : ↥P.parts) : Finset (Sym2 V) :=
  (attachmentEdges hk hd hP ht hconn i).filter fun e ↦
    Sym2.lift ⟨fun x y ↦ vertexColor hP.1 c x != vertexColor hP.1 c y, fun x y ↦ by
      cases hx : vertexColor hP.1 c x <;> cases hy : vertexColor hP.1 c y <;>
        simp [hx, hy]⟩ e = true

/-- Definitional unfolding of `bichromEdges`. -/
theorem bichromEdges_def {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (c : ↥P.parts → Bool) (i : ↥P.parts) :
    bichromEdges hk hd hP ht hconn c i =
      (attachmentEdges hk hd hP ht hconn i).filter fun e ↦
        Sym2.lift ⟨fun x y ↦ vertexColor hP.1 c x != vertexColor hP.1 c y, fun x y ↦ by
          cases hx : vertexColor hP.1 c x <;> cases hy : vertexColor hP.1 c y <;>
            simp [hx, hy]⟩ e = true := by
  rfl

/-- Membership characterization for `bichromEdges`. -/
@[simp, grind =]
theorem mem_bichromEdges_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    {hk : 2 ≤ k} {hd : 2 * k ≤ d} {hP : IsMinAdmissiblePartition G k d P}
    {ht : 2 ≤ P.parts.card} {hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ)}
    {c : ↥P.parts → Bool} {i : ↥P.parts} {e : Sym2 V} :
    e ∈ bichromEdges hk hd hP ht hconn c i ↔
      e ∈ attachmentEdges hk hd hP ht hconn i ∧
        Sym2.lift ⟨fun x y ↦ vertexColor hP.1 c x != vertexColor hP.1 c y, fun x y ↦ by
          cases hx : vertexColor hP.1 c x <;> cases hy : vertexColor hP.1 c y <;>
            simp [hx, hy]⟩ e = true :=
  Finset.mem_filter

/-- Pair-edge membership characterization for `bichromEdges`: `s(u, w)` belongs to `bichromEdges`
if and only if it belongs to `attachmentEdges` and its endpoints receive opposite colours. -/
theorem mk_mem_bichromEdges_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    {hk : 2 ≤ k} {hd : 2 * k ≤ d} {hP : IsMinAdmissiblePartition G k d P}
    {ht : 2 ≤ P.parts.card} {hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ)}
    {c : ↥P.parts → Bool} {i : ↥P.parts} {u w : V} :
    s(u, w) ∈ bichromEdges hk hd hP ht hconn c i ↔
      s(u, w) ∈ attachmentEdges hk hd hP ht hconn i ∧
        vertexColor hP.1 c u ≠ vertexColor hP.1 c w := by
  rw [mem_bichromEdges_iff, Sym2.lift_mk, bne_iff_ne]

/-- Every bichromatic attachment edge belongs to `attachmentEdges`. -/
theorem bichromEdges_subset_attachmentEdges {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (c : ↥P.parts → Bool) (i : ↥P.parts) :
    bichromEdges hk hd hP ht hconn c i ⊆ attachmentEdges hk hd hP ht hconn i :=
  Finset.filter_subset _ _

/-- Inter-part compatibility decomposition of `bichromEdges`: the bichromatic attachment edges of
part `i` entering part `j` equal `compatEdgesP ... i j` when `c j = c i` and `compatEdgesQ ... i j`
when `c j ≠ c i`. -/
theorem bichromEdges_filter_part_eq_ite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (c : ↥P.parts → Bool) (i j : ↥P.parts) :
    (bichromEdges hk hd hP ht hconn c i).filter
        (fun e ↦ ∃ u ∈ i.1, ∃ w ∈ j.1, e = s(u, w)) =
      if c j = c i then compatEdgesP hk hd hP ht hconn i j
      else compatEdgesQ hk hd hP ht hconn i j := by
  ext e
  split_ifs with hcij
  · constructor
    · intro he
      obtain ⟨heB, u, hui, w, hwj, rfl⟩ := Finset.mem_filter.mp he
      obtain ⟨heS, hcol⟩ := mk_mem_bichromEdges_iff.mp heB
      have hPQ : s(u, w) ∈ compatEdgesP hk hd hP ht hconn i j ∪
          compatEdgesQ hk hd hP ht hconn i j := by
        rw [compatEdgesP_union_compatEdgesQ]
        exact Finset.mem_filter.mpr ⟨heS, u, hui, w, hwj, rfl⟩
      rcases Finset.mem_union.mp hPQ with heP | heQ
      · exact heP
      · exfalso
        obtain ⟨-, ⟨a, ha, a', ha', heq⟩ | ⟨b, hb, b', hb', heq⟩⟩ := mem_compatEdgesQ_iff.mp heQ
        · have hcol' : vertexColor hP.1 c a ≠ vertexColor hP.1 c a' :=
            (mk_mem_bichromEdges_iff.mp (heq ▸ heB)).2
          rw [vertexColor_of_mem_leftPart hP.1 c ha,
            vertexColor_of_mem_leftPart hP.1 c ha', hcij] at hcol'
          exact hcol' rfl
        · have hcol' : vertexColor hP.1 c b ≠ vertexColor hP.1 c b' :=
            (mk_mem_bichromEdges_iff.mp (heq ▸ heB)).2
          rw [vertexColor_of_mem_rightPart hP.1 c hb,
            vertexColor_of_mem_rightPart hP.1 c hb', hcij] at hcol'
          exact hcol' rfl
    · intro heP
      obtain ⟨heS, ⟨a, ha, b, hb, rfl⟩ | ⟨b, hb, a, ha, rfl⟩⟩ := mem_compatEdgesP_iff.mp heP
      · refine Finset.mem_filter.mpr ⟨mk_mem_bichromEdges_iff.mpr ⟨heS, ?_⟩,
          a, leftPart_subset hP.1 i ha, b, rightPart_subset hP.1 j hb, rfl⟩
        rw [vertexColor_of_mem_leftPart hP.1 c ha, vertexColor_of_mem_rightPart hP.1 c hb, hcij]
        cases c i <;> decide
      · refine Finset.mem_filter.mpr ⟨mk_mem_bichromEdges_iff.mpr ⟨heS, ?_⟩,
          b, rightPart_subset hP.1 i hb, a, leftPart_subset hP.1 j ha, rfl⟩
        rw [vertexColor_of_mem_rightPart hP.1 c hb, vertexColor_of_mem_leftPart hP.1 c ha, hcij]
        cases c i <;> decide
  · constructor
    · intro he
      obtain ⟨heB, u, hui, w, hwj, rfl⟩ := Finset.mem_filter.mp he
      obtain ⟨heS, -⟩ := mk_mem_bichromEdges_iff.mp heB
      have hPQ : s(u, w) ∈ compatEdgesP hk hd hP ht hconn i j ∪
          compatEdgesQ hk hd hP ht hconn i j := by
        rw [compatEdgesP_union_compatEdgesQ]
        exact Finset.mem_filter.mpr ⟨heS, u, hui, w, hwj, rfl⟩
      rcases Finset.mem_union.mp hPQ with heP | heQ
      · exfalso
        obtain ⟨-, ⟨a, ha, b, hb, heq⟩ | ⟨b, hb, a, ha, heq⟩⟩ := mem_compatEdgesP_iff.mp heP
        · have hcol' : vertexColor hP.1 c a ≠ vertexColor hP.1 c b :=
            (mk_mem_bichromEdges_iff.mp (heq ▸ heB)).2
          rw [vertexColor_of_mem_leftPart hP.1 c ha,
            vertexColor_of_mem_rightPart hP.1 c hb] at hcol'
          cases hci : c i <;> cases hcj : c j <;> simp_all
        · have hcol' : vertexColor hP.1 c b ≠ vertexColor hP.1 c a :=
            (mk_mem_bichromEdges_iff.mp (heq ▸ heB)).2
          rw [vertexColor_of_mem_rightPart hP.1 c hb,
            vertexColor_of_mem_leftPart hP.1 c ha] at hcol'
          cases hci : c i <;> cases hcj : c j <;> simp_all
      · exact heQ
    · intro heQ
      obtain ⟨heS, ⟨a, ha, a', ha', rfl⟩ | ⟨b, hb, b', hb', rfl⟩⟩ := mem_compatEdgesQ_iff.mp heQ
      · refine Finset.mem_filter.mpr ⟨mk_mem_bichromEdges_iff.mpr ⟨heS, ?_⟩,
          a, leftPart_subset hP.1 i ha, a', leftPart_subset hP.1 j ha', rfl⟩
        rw [vertexColor_of_mem_leftPart hP.1 c ha, vertexColor_of_mem_leftPart hP.1 c ha']
        exact Ne.symm hcij
      · refine Finset.mem_filter.mpr ⟨mk_mem_bichromEdges_iff.mpr ⟨heS, ?_⟩,
          b, rightPart_subset hP.1 i hb, b', rightPart_subset hP.1 j hb', rfl⟩
        rw [vertexColor_of_mem_rightPart hP.1 c hb, vertexColor_of_mem_rightPart hP.1 c hb']
        cases hci : c i <;> cases hcj : c j <;> simp_all

/-- Cardinality of the bichromatic attachment edges of part `i` entering part `j`: equals $p_{ij}$
when `c j = c i` and $q_{ij}$ when `c j ≠ c i`. -/
theorem card_bichromEdges_filter_part_eq_ite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (c : ↥P.parts → Bool) (i j : ↥P.parts) :
    ((bichromEdges hk hd hP ht hconn c i).filter
        (fun e ↦ ∃ u ∈ i.1, ∃ w ∈ j.1, e = s(u, w))).card =
      if c j = c i then compatCountP hk hd hP ht hconn i j
      else compatCountQ hk hd hP ht hconn i j := by
  rw [bichromEdges_filter_part_eq_ite]
  split_ifs <;> simp [compatCountP_def, compatCountQ_def]

/-- Partition formula for $|F_i|$: the number of bichromatic attachment edges of part `i` is the
sum over $j \ne i$ of `if c j = c i then p_{ij} else q_{ij}`. -/
theorem card_bichromEdges_eq_sum_ite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (c : ↥P.parts → Bool) (i : ↥P.parts) :
    (bichromEdges hk hd hP ht hconn c i).card =
      ∑ j ∈ Finset.univ.erase i,
        (if c j = c i then compatCountP hk hd hP ht hconn i j
        else compatCountQ hk hd hP ht hconn i j) := by
  let F := bichromEdges hk hd hP ht hconn c i
  let E : ↥P.parts → Finset (Sym2 V) := fun j ↦
    F.filter (fun e ↦ ∃ u ∈ i.1, ∃ w ∈ j.1, e = s(u, w))
  have hdisj : ((Finset.univ.erase i : Finset ↥P.parts) : Set ↥P.parts).PairwiseDisjoint E := by
    intro j₁ hj₁ j₂ _ hj₁₂
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨-, u₁, _, w₁, hw₁, rfl⟩ := Finset.mem_filter.mp he₁
    obtain ⟨-, u₂, hu₂, w₂, hw₂, heq⟩ := Finset.mem_filter.mp he₂
    have hij₁ : i ≠ j₁ := (Finset.ne_of_mem_erase hj₁).symm
    rcases Sym2.eq_iff.mp heq with ⟨-, rfl⟩ | ⟨-, hw₁u₂⟩
    · exact Finset.disjoint_left.mp (disjoint_parts_of_ne hj₁₂) hw₁ hw₂
    · exact Finset.disjoint_left.mp (disjoint_parts_of_ne hij₁) hu₂ (hw₁u₂ ▸ hw₁)
  have hbiUnion : (Finset.univ.erase i).biUnion E = F := by
    ext e
    simp only [E, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_filter]
    refine ⟨fun ⟨_, _, heF, _⟩ ↦ heF, fun heF ↦ ?_⟩
    have heS : e ∈ attachmentEdges hk hd hP ht hconn i :=
      bichromEdges_subset_attachmentEdges hk hd hP ht hconn c i heF
    obtain ⟨u, hui, w, hw_sdiff, rfl⟩ := attachmentEdges_endpoints hk hd hP ht hconn i e heS
    have hwi : w ∉ i.1 := (Finset.mem_sdiff.mp hw_sdiff).2
    let j : ↥P.parts := partOf P w
    have hwj : w ∈ j.1 := mem_partOf P w
    have hji : j ≠ i := fun h ↦ hwi (h ▸ hwj)
    exact ⟨j, hji, heF, u, hui, w, hwj, rfl⟩
  change F.card = _
  rw [← hbiUnion, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact card_bichromEdges_filter_part_eq_ite hk hd hP ht hconn c i j

/-! ### Part unions $U(W)$, retained edges $F_i(W)$, and merger graphs $J(W)$ -/

/-- Vertex union $U(W) = \bigcup_{i \in W} V_i$ of a subset `W` of partition parts. -/
def partUnion {V : Type*} [Fintype V] [DecidableEq V]
    {P : Finpartition (Finset.univ : Finset V)} (W : Finset ↥P.parts) : Finset V :=
  W.biUnion Subtype.val

/-- Definitional unfolding of `partUnion`. -/
theorem partUnion_def {V : Type*} [Fintype V] [DecidableEq V]
    {P : Finpartition (Finset.univ : Finset V)} (W : Finset ↥P.parts) :
    partUnion W = W.biUnion Subtype.val := by
  rfl

/-- Membership characterization for `partUnion`. -/
@[simp, grind =]
theorem mem_partUnion_iff {V : Type*} [Fintype V] [DecidableEq V]
    {P : Finpartition (Finset.univ : Finset V)} {W : Finset ↥P.parts} {x : V} :
    x ∈ partUnion W ↔ ∃ i ∈ W, x ∈ i.1 :=
  Finset.mem_biUnion

/-- A vertex `x` lies in `partUnion W` if and only if its containing part `partOf P x` lies in
`W`. -/
theorem mem_partUnion_iff_partOf_mem {V : Type*} [Fintype V] [DecidableEq V]
    {P : Finpartition (Finset.univ : Finset V)} {W : Finset ↥P.parts} {x : V} :
    x ∈ partUnion W ↔ partOf P x ∈ W := by
  rw [mem_partUnion_iff]
  refine ⟨fun ⟨i, hiW, hxi⟩ ↦ ?_, fun hmem ↦ ⟨partOf P x, hmem, mem_partOf P x⟩⟩
  rwa [partOf_eq_iff.mpr hxi]

/-- `partUnion` on the empty part set is empty. -/
@[simp]
theorem partUnion_empty {V : Type*} [Fintype V] [DecidableEq V]
    {P : Finpartition (Finset.univ : Finset V)} :
    partUnion (∅ : Finset ↥P.parts) = ∅ :=
  Finset.biUnion_empty

/-- `partUnion` on a singleton `{i}` equals `i.1`. -/
@[simp]
theorem partUnion_singleton {V : Type*} [Fintype V] [DecidableEq V]
    {P : Finpartition (Finset.univ : Finset V)} (i : ↥P.parts) :
    partUnion ({i} : Finset ↥P.parts) = i.1 :=
  Finset.singleton_biUnion

/-- Monotonicity of `partUnion` with respect to subset inclusion on `W`. -/
theorem partUnion_mono {V : Type*} [Fintype V] [DecidableEq V]
    {P : Finpartition (Finset.univ : Finset V)} {W₁ W₂ : Finset ↥P.parts} (h : W₁ ⊆ W₂) :
    partUnion W₁ ⊆ partUnion W₂ :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

/-- Removing a part `i` from `W` removes `i.1` from `partUnion W`. -/
theorem partUnion_erase {V : Type*} [Fintype V] [DecidableEq V]
    {P : Finpartition (Finset.univ : Finset V)} (W : Finset ↥P.parts) (i : ↥P.parts) :
    partUnion (W.erase i) = partUnion W \ i.1 := by
  ext x
  rw [Finset.mem_sdiff, mem_partUnion_iff_partOf_mem, mem_partUnion_iff_partOf_mem,
    Finset.mem_erase, ← partOf_eq_iff, and_comm]

/-- Cardinality of `partUnion W` as the sum of part cardinalities over `W`. -/
theorem card_partUnion {V : Type*} [Fintype V] [DecidableEq V]
    {P : Finpartition (Finset.univ : Finset V)} (W : Finset ↥P.parts) :
    (partUnion W).card = ∑ i ∈ W, i.1.card :=
  card_biUnion_parts P W

/-- The union of all parts in `Finset.univ` is `Finset.univ`. -/
theorem partUnion_univ {V : Type*} [Fintype V] [DecidableEq V]
    {P : Finpartition (Finset.univ : Finset V)} :
    partUnion (Finset.univ : Finset ↥P.parts) = Finset.univ :=
  biUnion_univ_parts P

/-- The cardinality of `partUnion Finset.univ` equals `Fintype.card V`. -/
theorem card_partUnion_univ {V : Type*} [Fintype V] [DecidableEq V]
    {P : Finpartition (Finset.univ : Finset V)} :
    (partUnion (Finset.univ : Finset ↥P.parts)).card = Fintype.card V := by
  rw [partUnion_univ, Finset.card_univ]

/-- Retained bichromatic attachment edge set $F_i(W) = F_i \cap E(V_i, U(W) \setminus V_i)$ for
part `i` relative to `W`. -/
noncomputable def retainedEdges {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (c : ↥P.parts → Bool) (W : Finset ↥P.parts) (i : ↥P.parts) : Finset (Sym2 V) :=
  (bichromEdges hk hd hP ht hconn c i).filter
    (fun e ↦ ∃ u ∈ i.1, ∃ w ∈ partUnion W \ i.1, e = s(u, w))

/-- Definitional unfolding of `retainedEdges`. -/
theorem retainedEdges_def {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (c : ↥P.parts → Bool) (W : Finset ↥P.parts) (i : ↥P.parts) :
    retainedEdges hk hd hP ht hconn c W i =
      (bichromEdges hk hd hP ht hconn c i).filter
        (fun e ↦ ∃ u ∈ i.1, ∃ w ∈ partUnion W \ i.1, e = s(u, w)) := by
  rfl

/-- Membership characterization for `retainedEdges`. -/
@[simp, grind =]
theorem mem_retainedEdges_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    {hk : 2 ≤ k} {hd : 2 * k ≤ d} {hP : IsMinAdmissiblePartition G k d P}
    {ht : 2 ≤ P.parts.card} {hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ)}
    {c : ↥P.parts → Bool} {W : Finset ↥P.parts} {i : ↥P.parts} {e : Sym2 V} :
    e ∈ retainedEdges hk hd hP ht hconn c W i ↔
      e ∈ bichromEdges hk hd hP ht hconn c i ∧
        ∃ u ∈ i.1, ∃ w ∈ partUnion W \ i.1, e = s(u, w) :=
  Finset.mem_filter

/-- Every edge of `retainedEdges` belongs to `bichromEdges`. -/
theorem retainedEdges_subset_bichromEdges {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (c : ↥P.parts → Bool) (W : Finset ↥P.parts) (i : ↥P.parts) :
    retainedEdges hk hd hP ht hconn c W i ⊆ bichromEdges hk hd hP ht hconn c i :=
  Finset.filter_subset _ _

/-- Every edge of `retainedEdges` belongs to `attachmentEdges`. -/
theorem retainedEdges_subset_attachmentEdges {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (c : ↥P.parts → Bool) (W : Finset ↥P.parts) (i : ↥P.parts) :
    retainedEdges hk hd hP ht hconn c W i ⊆ attachmentEdges hk hd hP ht hconn i :=
  (retainedEdges_subset_bichromEdges hk hd hP ht hconn c W i).trans
    (bichromEdges_subset_attachmentEdges hk hd hP ht hconn c i)

/-- Monotonicity of `retainedEdges` in the part set `W`. -/
theorem retainedEdges_mono {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (c : ↥P.parts → Bool) {W₁ W₂ : Finset ↥P.parts} (h : W₁ ⊆ W₂) (i : ↥P.parts) :
    retainedEdges hk hd hP ht hconn c W₁ i ⊆ retainedEdges hk hd hP ht hconn c W₂ i := by
  intro e he
  obtain ⟨heB, u, hui, w, hw, rfl⟩ := mem_retainedEdges_iff.mp he
  refine mem_retainedEdges_iff.mpr ⟨heB, u, hui, w, ?_, rfl⟩
  exact Finset.sdiff_subset_sdiff (partUnion_mono h) Finset.Subset.rfl hw

/-- On the full part set `Finset.univ`, `retainedEdges` recovers all of `bichromEdges`. -/
theorem retainedEdges_univ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (c : ↥P.parts → Bool) (i : ↥P.parts) :
    retainedEdges hk hd hP ht hconn c Finset.univ i = bichromEdges hk hd hP ht hconn c i := by
  apply Finset.Subset.antisymm (retainedEdges_subset_bichromEdges hk hd hP ht hconn c _ i)
  intro e heB
  have heS : e ∈ attachmentEdges hk hd hP ht hconn i :=
    bichromEdges_subset_attachmentEdges hk hd hP ht hconn c i heB
  obtain ⟨u, hui, w, hw, rfl⟩ := attachmentEdges_endpoints hk hd hP ht hconn i e heS
  have hw' : w ∈ partUnion (Finset.univ : Finset ↥P.parts) \ i.1 := by
    rwa [partUnion_univ]
  exact mem_retainedEdges_iff.mpr ⟨heB, u, hui, w, hw', rfl⟩

/-- On a single-part set `{i}`, `retainedEdges ... {i} i` is empty. -/
@[simp]
theorem retainedEdges_singleton {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (c : ↥P.parts → Bool) (i : ↥P.parts) :
    retainedEdges hk hd hP ht hconn c {i} i = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  obtain ⟨-, _, _, w, hw, -⟩ := mem_retainedEdges_iff.mp he
  rw [partUnion_singleton, sdiff_self] at hw
  exact Finset.notMem_empty w hw

/-- For any non-singleton part (`1 < i.1.card`), the retained attachment edges in `retainedEdges`
are pairwise vertex-disjoint (forming a matching). -/
theorem retainedEdges_disjoint_of_one_lt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (c : ↥P.parts → Bool) (W : Finset ↥P.parts) {i : ↥P.parts} (hi : 1 < i.1.card) :
    ∀ ⦃e₁⦄, e₁ ∈ retainedEdges hk hd hP ht hconn c W i →
      ∀ ⦃e₂⦄, e₂ ∈ retainedEdges hk hd hP ht hconn c W i →
        ∀ ⦃x⦄, x ∈ e₁ → x ∈ e₂ → e₁ = e₂ := by
  intro e₁ he₁ e₂ he₂ x hx₁ hx₂
  exact attachmentEdges_disjoint_of_one_lt hk hd hP ht hconn hi
    (retainedEdges_subset_attachmentEdges hk hd hP ht hconn c W i he₁)
    (retainedEdges_subset_attachmentEdges hk hd hP ht hconn c W i he₂) hx₁ hx₂

/-- Merger graph $J(W)$ on `↥(partUnion W : Set V)` formed by the union of the part graphs $H_i$
and the retained bichromatic attachment edge sets $F_i(W)$ over $i \in W$. -/
noncomputable def mergerGraph {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (c : ↥P.parts → Bool) (W : Finset ↥P.parts) : SimpleGraph ↥(partUnion W : Set V) where
  Adj x y :=
    (∃ i ∈ W, ∃ hx : x.1 ∈ i.1, ∃ hy : y.1 ∈ i.1, (partGraph hP.1 i).Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩) ∨
      (∃ i ∈ W, s(x.1, y.1) ∈ retainedEdges hk hd hP ht hconn c W i)
  symm.symm := fun x y hadj ↦ by
    rcases hadj with ⟨i, hiW, hx, hy, hadjH⟩ | ⟨i, hiW, he⟩
    · exact Or.inl ⟨i, hiW, hy, hx, hadjH.symm⟩
    · exact Or.inr ⟨i, hiW, Sym2.eq_swap ▸ he⟩
  loopless := ⟨fun x hx ↦ by
    rcases hx with ⟨i, -, hxi, _, hadjH⟩ | ⟨i, -, he⟩
    · exact (partGraph hP.1 i).loopless.irrefl ⟨x.1, hxi⟩ hadjH
    · have heG : s(x.1, x.1) ∈ G.edgeSet :=
        attachmentEdges_mem_edgeSet hk hd hP ht hconn i _
          (retainedEdges_subset_attachmentEdges hk hd hP ht hconn c W i he)
      exact G.loopless.irrefl x.1 heG⟩

/-- Adjacency characterization for `mergerGraph`. -/
@[simp, grind =]
theorem mergerGraph_adj_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    {hk : 2 ≤ k} {hd : 2 * k ≤ d} {hP : IsMinAdmissiblePartition G k d P}
    {ht : 2 ≤ P.parts.card} {hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ)}
    {c : ↥P.parts → Bool} {W : Finset ↥P.parts} {x y : ↥(partUnion W : Set V)} :
    (mergerGraph hk hd hP ht hconn c W).Adj x y ↔
      (∃ i ∈ W, ∃ hx : x.1 ∈ i.1, ∃ hy : y.1 ∈ i.1,
        (partGraph hP.1 i).Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩) ∨
        (∃ i ∈ W, s(x.1, y.1) ∈ retainedEdges hk hd hP ht hconn c W i) :=
  Iff.rfl

/-- `mergerGraph` is a spanning subgraph of the induced subgraph
`G.induce (partUnion W : Set V)`. -/
theorem mergerGraph_le_induce {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (c : ↥P.parts → Bool) (W : Finset ↥P.parts) :
    mergerGraph hk hd hP ht hconn c W ≤ G.induce (partUnion W : Set V) := by
  intro x y hadj
  change G.Adj x.1 y.1
  rcases hadj with ⟨i, -, _, _, hadjH⟩ | ⟨i, -, he⟩
  · exact partGraph_le hP.1 i hadjH
  · exact attachmentEdges_mem_edgeSet hk hd hP ht hconn i _
      (retainedEdges_subset_attachmentEdges hk hd hP ht hconn c W i he)

/-- Every edge of `mergerGraph` joins vertices of opposite `vertexColor`. -/
theorem vertexColor_ne_of_mergerGraph_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (c : ↥P.parts → Bool) {W : Finset ↥P.parts} {x y : ↥(partUnion W : Set V)}
    (hadj : (mergerGraph hk hd hP ht hconn c W).Adj x y) :
    vertexColor hP.1 c x.1 ≠ vertexColor hP.1 c y.1 := by
  rcases hadj with ⟨i, -, hx, hy, hadjH⟩ | ⟨i, -, he⟩
  · exact vertexColor_ne_of_partGraph_adj hP.1 c hadjH
  · exact (mk_mem_bichromEdges_iff.mp (mem_retainedEdges_iff.mp he).1).2

/-- Explicit bipartition of `mergerGraph` into colour classes `false` and `true` of
`vertexColor`. -/
theorem mergerGraph_isBipartiteWith {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (c : ↥P.parts → Bool) (W : Finset ↥P.parts) :
    (mergerGraph hk hd hP ht hconn c W).IsBipartiteWith
      {x : ↥(partUnion W : Set V) | vertexColor hP.1 c x.1 = false}
      {x : ↥(partUnion W : Set V) | vertexColor hP.1 c x.1 = true} := by
  refine ⟨Set.disjoint_left.mpr fun x hxf hxt ↦ ?_, fun x y hadj ↦ ?_⟩
  · rw [Set.mem_ofPred_eq] at hxf hxt
    exact Bool.false_ne_true (hxf.symm.trans hxt)
  · have hne := vertexColor_ne_of_mergerGraph_adj hk hd hP ht hconn c hadj
    simp only [Set.mem_ofPred_eq]
    cases hcx : vertexColor hP.1 c x.1 <;> cases hcy : vertexColor hP.1 c y.1
    · exact (hne (hcx.trans hcy.symm)).elim
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact (hne (hcx.trans hcy.symm)).elim

/-- Every merger graph `mergerGraph hk hd hP ht hconn c W` is bipartite. -/
theorem mergerGraph_isBipartite {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (c : ↥P.parts → Bool) (W : Finset ↥P.parts) :
    (mergerGraph hk hd hP ht hconn c W).IsBipartite :=
  (mergerGraph_isBipartiteWith hk hd hP ht hconn c W).isBipartite

private theorem sym2_mk_val_injective {V : Type*} {s : Set V} (v : V) :
    Function.Injective (fun y : ↥s ↦ s(v, y.1)) := by
  intro y₁ y₂ heq
  apply Subtype.ext
  rcases Sym2.eq_iff.mp heq with ⟨-, hy⟩ | ⟨hvy₂, hy₁v⟩
  · exact hy
  · exact hy₁v.trans hvy₂

/-- Full-star degree identity for singleton parts: if `i ∈ W` is a singleton part `i.1 = {v}`, then
`retainedEdges ... W i` consists precisely of the edges of `mergerGraph ... W` incident with `v`,
so `(retainedEdges ... W i).card = (mergerGraph ... W).degree ⟨v, _⟩`. -/
theorem card_retainedEdges_eq_degree_of_singleton {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (c : ↥P.parts → Bool) {W : Finset ↥P.parts} {i : ↥P.parts} (hiW : i ∈ W)
    {v : V} (hv : i.1 = {v})
    [Fintype ((mergerGraph hk hd hP ht hconn c W).neighborSet
      ⟨v, Finset.mem_coe.mpr (mem_partUnion_iff.mpr ⟨i, hiW, hv ▸ Finset.mem_singleton_self v⟩)⟩)] :
    (retainedEdges hk hd hP ht hconn c W i).card =
      (mergerGraph hk hd hP ht hconn c W).degree
        ⟨v, Finset.mem_coe.mpr
          (mem_partUnion_iff.mpr ⟨i, hiW, hv ▸ Finset.mem_singleton_self v⟩)⟩ := by
  let J := mergerGraph hk hd hP ht hconn c W
  let hvW : v ∈ (partUnion W : Set V) :=
    Finset.mem_coe.mpr (mem_partUnion_iff.mpr ⟨i, hiW, hv ▸ Finset.mem_singleton_self v⟩)
  let vW : ↥(partUnion W : Set V) := ⟨v, hvW⟩
  have hi1 : i.1.card = 1 := by rw [hv, Finset.card_singleton]
  have himg : (J.neighborFinset vW).image (fun y : ↥(partUnion W : Set V) ↦ s(v, y.1)) =
      retainedEdges hk hd hP ht hconn c W i := by
    ext e
    rw [Finset.mem_image]
    constructor
    · rintro ⟨y, hyN, rfl⟩
      have hadj : J.Adj vW y := (J.mem_neighborFinset vW y).mp hyN
      have hvy : v ≠ y.1 := fun h ↦ J.ne_of_adj hadj (Subtype.ext h)
      have hy_not_i : y.1 ∉ i.1 := by rw [hv, Finset.mem_singleton]; exact hvy.symm
      have hy_sdiff : y.1 ∈ partUnion W \ i.1 :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp y.2, hy_not_i⟩
      have hvi : v ∈ i.1 := hv ▸ Finset.mem_singleton_self v
      rcases hadj with ⟨j, -, hvj, hyj, _⟩ | ⟨j, -, hej⟩
      · have hji : j = i := Subtype.ext (P.eq_of_mem_parts j.2 i.2 hvj hvi)
        exact (hy_not_i (hji ▸ hyj)).elim
      · have heBj : s(v, y.1) ∈ bichromEdges hk hd hP ht hconn c j :=
          (mem_retainedEdges_iff.mp hej).1
        have hcol : vertexColor hP.1 c v ≠ vertexColor hP.1 c y.1 :=
          (mk_mem_bichromEdges_iff.mp heBj).2
        have heG : s(v, y.1) ∈ G.edgeSet :=
          attachmentEdges_mem_edgeSet hk hd hP ht hconn j _
            (bichromEdges_subset_attachmentEdges hk hd hP ht hconn c j heBj)
        have heSi : s(v, y.1) ∈ attachmentEdges hk hd hP ht hconn i :=
          (mem_attachmentEdges_iff_of_singleton hk hd hP ht hconn hv _).mpr
            ⟨heG, Sym2.mem_mk_left v y.1⟩
        exact mem_retainedEdges_iff.mpr ⟨mk_mem_bichromEdges_iff.mpr ⟨heSi, hcol⟩,
          v, hvi, y.1, hy_sdiff, rfl⟩
    · intro he
      obtain ⟨-, u, hui, w, hw, rfl⟩ := mem_retainedEdges_iff.mp he
      have huv : u = v := Finset.mem_singleton.mp (hv ▸ hui)
      subst huv
      let y : ↥(partUnion W : Set V) := ⟨w, Finset.mem_coe.mpr (Finset.mem_sdiff.mp hw).1⟩
      have hadj : J.Adj vW y := Or.inr ⟨i, hiW, he⟩
      exact ⟨y, (J.mem_neighborFinset vW y).mpr hadj, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ (sym2_mk_val_injective v),
    SimpleGraph.card_neighborFinset_eq_degree]

/-! ### Potential function $\Phi(W)$ and single-part normalization -/

/-- Part weight $w_i$ in the potential function: $\omega(k, d)$ on singleton parts and $1$ on
non-singleton parts. -/
noncomputable def partWeight {V : Type*} [Fintype V] [DecidableEq V] (k d : ℕ)
    {P : Finpartition (Finset.univ : Finset V)} (i : ↥P.parts) : ℝ :=
  if i.1.card = 1 then singletonWeight k d else 1

/-- Definitional unfolding of `partWeight`. -/
theorem partWeight_def {V : Type*} [Fintype V] [DecidableEq V] (k d : ℕ)
    {P : Finpartition (Finset.univ : Finset V)} (i : ↥P.parts) :
    partWeight k d i = if i.1.card = 1 then singletonWeight k d else 1 := by
  rfl

/-- On a singleton part (`i.1.card = 1`), `partWeight k d i = singletonWeight k d`. -/
theorem partWeight_of_card_eq_one {V : Type*} [Fintype V] [DecidableEq V] (k d : ℕ)
    {P : Finpartition (Finset.univ : Finset V)} {i : ↥P.parts} (h1 : i.1.card = 1) :
    partWeight k d i = singletonWeight k d := by
  rw [partWeight_def]
  split_ifs
  rfl

/-- On a non-singleton part (`1 < i.1.card`), `partWeight k d i = 1`. -/
theorem partWeight_of_one_lt {V : Type*} [Fintype V] [DecidableEq V] (k d : ℕ)
    {P : Finpartition (Finset.univ : Finset V)} {i : ↥P.parts} (hi : 1 < i.1.card) :
    partWeight k d i = 1 := by
  rw [partWeight_def]
  split_ifs with h1
  · omega
  · rfl

/-- For $k \ge 2$, every part weight `partWeight k d i` is strictly positive. -/
theorem partWeight_pos {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (hk : 2 ≤ k) (d : ℕ)
    {P : Finpartition (Finset.univ : Finset V)} (i : ↥P.parts) :
    0 < partWeight k d i := by
  rw [partWeight_def]
  split_ifs
  · exact singletonWeight_pos hk
  · exact zero_lt_one

/-- For $k \ge 2$, every part weight `partWeight k d i` is nonnegative. -/
theorem partWeight_nonneg {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (hk : 2 ≤ k) (d : ℕ)
    {P : Finpartition (Finset.univ : Finset V)} (i : ↥P.parts) :
    0 ≤ partWeight k d i :=
  (partWeight_pos hk d i).le

/-- Potential function
$$\Phi(W) = \sum_{i \in W} w_i 2^{-|F_i(W)| / (k - 1)}$$
of a subset `W` of partition parts under colouring outcome `c`. -/
noncomputable def potential {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (c : ↥P.parts → Bool) (W : Finset ↥P.parts) : ℝ :=
  ∑ i ∈ W, partWeight k d i *
    (2 : ℝ) ^ (-((retainedEdges hk hd hP ht hconn c W i).card : ℝ) / ((k : ℝ) - 1))

/-- Definitional unfolding of `potential`. -/
theorem potential_def {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (c : ↥P.parts → Bool) (W : Finset ↥P.parts) :
    potential hk hd hP ht hconn c W =
      ∑ i ∈ W, partWeight k d i *
        (2 : ℝ) ^ (-((retainedEdges hk hd hP ht hconn c W i).card : ℝ) / ((k : ℝ) - 1)) := by
  rfl

/-- `potential` on the empty part set is `0`. -/
@[simp]
theorem potential_empty {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (c : ↥P.parts → Bool) :
    potential hk hd hP ht hconn c ∅ = 0 := by
  simp [potential_def]

/-- `potential` is always nonnegative. -/
theorem potential_nonneg {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (c : ↥P.parts → Bool) (W : Finset ↥P.parts) :
    0 ≤ potential hk hd hP ht hconn c W := by
  refine Finset.sum_nonneg fun i _ ↦ ?_
  exact mul_nonneg (partWeight_nonneg hk d i) (by positivity)

/-- Decomposition of $\Phi(W)$ into non-singleton parts (weight $1$) and singleton parts (weight
$\omega(k, d)$). -/
theorem potential_eq_sum_nonSingleton_add_singleton {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (c : ↥P.parts → Bool) (W : Finset ↥P.parts) :
    potential hk hd hP ht hconn c W =
      (∑ i ∈ W.filter (fun i : ↥P.parts ↦ 1 < i.1.card),
        (2 : ℝ) ^ (-((retainedEdges hk hd hP ht hconn c W i).card : ℝ) / ((k : ℝ) - 1))) +
      singletonWeight k d *
        ∑ i ∈ W.filter (fun i : ↥P.parts ↦ i.1.card = 1),
          (2 : ℝ) ^ (-((retainedEdges hk hd hP ht hconn c W i).card : ℝ) / ((k : ℝ) - 1)) := by
  rw [potential_def, ← Finset.sum_filter_add_sum_filter_not W (fun i : ↥P.parts ↦ 1 < i.1.card)]
  have hfilt : W.filter (fun i : ↥P.parts ↦ ¬ 1 < i.1.card) =
      W.filter (fun i : ↥P.parts ↦ i.1.card = 1) := by
    refine Finset.filter_congr fun i _ ↦ ?_
    have hge : 1 ≤ i.1.card := one_le_card_part P i
    omega
  rw [hfilt, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [partWeight_of_one_lt k d (Finset.mem_filter.mp hi).2, one_mul]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [partWeight_of_card_eq_one k d (Finset.mem_filter.mp hi).2]

/-- On `Finset.univ`, `potential` sums `partWeight k d i * 2^{-|F_i| / (k - 1)}` over all parts. -/
theorem potential_univ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (c : ↥P.parts → Bool) :
    potential hk hd hP ht hconn c Finset.univ =
      ∑ i : ↥P.parts, partWeight k d i *
        (2 : ℝ) ^ (-((bichromEdges hk hd hP ht hconn c i).card : ℝ) / ((k : ℝ) - 1)) := by
  rw [potential_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [retainedEdges_univ]

/-- If `W = {i}` for a non-singleton part `i` (`1 < i.1.card`), then `potential ... {i} = 1`. -/
theorem potential_singleton_eq_one_of_one_lt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (c : ↥P.parts → Bool) {i : ↥P.parts} (hi : 1 < i.1.card) :
    potential hk hd hP ht hconn c {i} = 1 := by
  rw [potential_def, Finset.sum_singleton, partWeight_of_one_lt k d hi,
    retainedEdges_singleton, Finset.card_empty]
  simp

/-- Potential barrier on sub-threshold part unions: if `k + 1 ≤ (partUnion W).card < d`, then every
part in `W` is a singleton and `1 ≤ potential hk hd hP ht hconn c W`. -/
theorem one_le_potential_of_card_partUnion_lt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (c : ↥P.parts → Bool) {W : Finset ↥P.parts}
    (hkW : k + 1 ≤ (partUnion W).card) (hdW : (partUnion W).card < d) :
    1 ≤ potential hk hd hP ht hconn c W := by
  classical
  let Q := mergerGraph hk hd hP ht hconn c W
  have hall_one : ∀ i ∈ W, i.1.card = 1 :=
    fun i hi ↦ card_part_eq_one_of_card_biUnion_lt hP.1 hdW hi
  have hcard_UW : Fintype.card ↥(partUnion W : Set V) = (partUnion W).card := by
    simpa using Fintype.card_coe (partUnion W)
  have hkz : k + 1 ≤ Fintype.card ↥(partUnion W : Set V) := by omega
  have hzd : Fintype.card ↥(partUnion W : Set V) ≤ d - 1 := by omega
  have hbar := bipartite_degree_potential_ge_one Q hk
    (mergerGraph_isBipartite hk hd hP ht hconn c W) hkz hzd
  suffices heq : singletonWeight k d *
      ∑ x : ↥(partUnion W : Set V), (2 : ℝ) ^ (-(Q.degree x : ℝ) / ((k : ℝ) - 1)) =
      potential hk hd hP ht hconn c W by
    rwa [heq] at hbar
  rw [Finset.mul_sum, potential_def]
  refine Finset.sum_nbij (fun x : ↥(partUnion W : Set V) ↦ partOf P x.1) ?_ ?_ ?_ ?_
  · intro x _
    exact mem_partUnion_iff_partOf_mem.mp (Finset.mem_coe.mp x.2)
  · intro x₁ _ x₂ _ hpart
    apply Subtype.ext
    dsimp only at hpart
    have hiW : partOf P x₁.1 ∈ W := mem_partUnion_iff_partOf_mem.mp (Finset.mem_coe.mp x₁.2)
    have hcard1 : (partOf P x₁.1).1.card ≤ 1 := (hall_one _ hiW).le
    exact Finset.card_le_one.mp hcard1 x₁.1 (mem_partOf P x₁.1) x₂.1
      (hpart ▸ mem_partOf P x₂.1)
  · intro i hiW
    obtain ⟨v, hv⟩ := exists_eq_singleton_of_card_eq_one (hall_one i hiW)
    have hvW : v ∈ (partUnion W : Set V) :=
      Finset.mem_coe.mpr (mem_partUnion_iff.mpr ⟨i, hiW, hv ▸ Finset.mem_singleton_self v⟩)
    exact ⟨⟨v, hvW⟩, Finset.mem_univ _, partOf_eq_iff.mpr (hv ▸ Finset.mem_singleton_self v)⟩
  · intro x _
    let i : ↥P.parts := partOf P x.1
    have hiW : i ∈ W := mem_partUnion_iff_partOf_mem.mp (Finset.mem_coe.mp x.2)
    have hi1 : i.1.card = 1 := hall_one i hiW
    obtain ⟨v, hv⟩ := exists_eq_singleton_of_card_eq_one hi1
    have hxv : x.1 = v := Finset.mem_singleton.mp (hv ▸ mem_partOf P x.1)
    have hvx : i.1 = {x.1} := hxv ▸ hv
    have hdeg := card_retainedEdges_eq_degree_of_singleton hk hd hP ht hconn c hiW hvx
    rw [partWeight_of_card_eq_one k d hi1, hdeg]

/-! ### Minimum-degree pruning invariant and $k$-connected extraction -/

/-- Removing a singleton part `i.1 = {v}` from `W` deletes at most one edge from `retainedEdges` of
any other part `j`. -/
private theorem card_retainedEdges_sdiff_erase_singleton_le_one
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (c : ↥P.parts → Bool) (W : Finset ↥P.parts) {i : ↥P.parts} {v : V} (hv : i.1 = {v})
    (j : ↥P.parts) :
    ((retainedEdges hk hd hP ht hconn c W j) \
      (retainedEdges hk hd hP ht hconn c (W.erase i) j)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
  have hend : ∀ {e : Sym2 V},
      e ∈ retainedEdges hk hd hP ht hconn c W j \
        retainedEdges hk hd hP ht hconn c (W.erase i) j →
      e ∈ attachmentEdges hk hd hP ht hconn j ∧ ∃ u ∈ j.1, e = s(u, v) := by
    intro e he
    obtain ⟨heW, henotW'⟩ := Finset.mem_sdiff.mp he
    obtain ⟨heB, u, huj, w, hw_sdiff, rfl⟩ := mem_retainedEdges_iff.mp heW
    obtain ⟨hwW, hwnotj⟩ := Finset.mem_sdiff.mp hw_sdiff
    have hwi : w ∈ i.1 := by
      by_contra hwnoti
      have hwW' : w ∈ partUnion (W.erase i) \ j.1 := by
        rw [partUnion_erase]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hwW, hwnoti⟩, hwnotj⟩
      exact henotW' (mem_retainedEdges_iff.mpr ⟨heB, u, huj, w, hwW', rfl⟩)
    rw [hv, Finset.mem_singleton] at hwi
    exact ⟨bichromEdges_subset_attachmentEdges hk hd hP ht hconn c j heB, u, huj, hwi ▸ rfl⟩
  obtain ⟨he₁S, u₁, hu₁, rfl⟩ := hend he₁
  obtain ⟨he₂S, u₂, hu₂, rfl⟩ := hend he₂
  by_cases hj : 1 < j.1.card
  · exact attachmentEdges_disjoint_of_one_lt hk hd hP ht hconn hj he₁S he₂S
      (Sym2.mem_mk_right u₁ v) (Sym2.mem_mk_right u₂ v)
  · have hj_ge : 1 ≤ j.1.card := one_le_card_part P j
    have hj_le : j.1.card ≤ 1 := by omega
    rw [Finset.card_le_one.mp hj_le u₁ hu₁ u₂ hu₂]

/-- If `W` has minimum cardinality among part sets satisfying `d ≤ (partUnion W).card` and
`potential ... W < 1`, then every vertex of `mergerGraph ... W` has degree at least `k`. -/
theorem degree_mergerGraph_ge_of_minimal {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (c : ↥P.parts → Bool) {W : Finset ↥P.parts}
    [DecidableRel (mergerGraph hk hd hP ht hconn c W).Adj]
    (hdW : d ≤ (partUnion W).card)
    (hphiW : potential hk hd hP ht hconn c W < 1)
    (hminW : ∀ W' : Finset ↥P.parts,
      d ≤ (partUnion W').card → potential hk hd hP ht hconn c W' < 1 → W.card ≤ W'.card)
    (x : ↥(partUnion W : Set V)) :
    k ≤ (mergerGraph hk hd hP ht hconn c W).degree x := by
  let J := mergerGraph hk hd hP ht hconn c W
  let i : ↥P.parts := partOf P x.1
  have hiW : i ∈ W := mem_partUnion_iff_partOf_mem.mp (Finset.mem_coe.mp x.2)
  have hxi : x.1 ∈ i.1 := mem_partOf P x.1
  by_cases hi : 1 < i.1.card
  · classical
    have hHconn := partGraph_isVertexConnected_of_one_lt hP.1 hi
    have hHdeg : k ≤ (partGraph hP.1 i).degree ⟨x.1, hxi⟩ :=
      le_degree_of_isVertexConnected (by omega) hHconn ⟨x.1, hxi⟩
    let ι : ↥(i.1 : Set V) → ↥(partUnion W : Set V) := fun y ↦
      ⟨y.1, Finset.mem_coe.mpr (mem_partUnion_iff.mpr ⟨i, hiW, y.2⟩)⟩
    have hι_inj : Function.Injective ι :=
      fun _ _ h ↦ Subtype.ext (congrArg (fun z : ↥(partUnion W : Set V) ↦ z.1) h)
    have hsub : ((partGraph hP.1 i).neighborFinset ⟨x.1, hxi⟩).image ι ⊆ J.neighborFinset x := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      have hadj : (partGraph hP.1 i).Adj ⟨x.1, hxi⟩ y :=
        ((partGraph hP.1 i).mem_neighborFinset _ y).mp hy
      exact (J.mem_neighborFinset x (ι y)).mpr (Or.inl ⟨i, hiW, hxi, y.2, hadj⟩)
    calc
      k ≤ (partGraph hP.1 i).degree ⟨x.1, hxi⟩ := hHdeg
      _ = (((partGraph hP.1 i).neighborFinset ⟨x.1, hxi⟩).image ι).card := by
            rw [Finset.card_image_of_injective _ hι_inj,
              SimpleGraph.card_neighborFinset_eq_degree]
      _ ≤ (J.neighborFinset x).card := Finset.card_le_card hsub
      _ = J.degree x := by
            convert J.card_neighborFinset_eq_degree x
  · have hi_ge : 1 ≤ i.1.card := one_le_card_part P i
    have hi1 : i.1.card = 1 := by omega
    obtain ⟨v, hv⟩ := exists_eq_singleton_of_card_eq_one hi1
    have hxv : x.1 = v := Finset.mem_singleton.mp (hv ▸ hxi)
    have hvx : i.1 = {x.1} := hxv ▸ hv
    by_contra! hlt_deg
    have hdeg_le : J.degree x ≤ k - 1 := by
      dsimp only [J] at hlt_deg ⊢
      omega
    have hF_le : (retainedEdges hk hd hP ht hconn c W i).card ≤ k - 1 := by
      rw [card_retainedEdges_eq_degree_of_singleton hk hd hP ht hconn c hiW hvx]
      exact hdeg_le
    let W' : Finset ↥P.parts := W.erase i
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hterm_i :
        1 - (2 : ℝ) ^ (-(1 : ℝ) / ((k : ℝ) - 1)) ≤
          partWeight k d i *
            (2 : ℝ) ^ (-((retainedEdges hk hd hP ht hconn c W i).card : ℝ) / ((k : ℝ) - 1)) := by
      rw [partWeight_of_card_eq_one k d hi1]
      exact singleton_degree_le_term_ge hk hF_le
    have hsplit : potential hk hd hP ht hconn c W =
        partWeight k d i *
          (2 : ℝ) ^ (-((retainedEdges hk hd hP ht hconn c W i).card : ℝ) / ((k : ℝ) - 1)) +
        ∑ j ∈ W', partWeight k d j *
          (2 : ℝ) ^ (-((retainedEdges hk hd hP ht hconn c W j).card : ℝ) / ((k : ℝ) - 1)) := by
      rw [potential_def, ← Finset.add_sum_erase _ _ hiW]
    have hrest_le :
        ∑ j ∈ W', partWeight k d j *
          (2 : ℝ) ^ (-((retainedEdges hk hd hP ht hconn c W j).card : ℝ) / ((k : ℝ) - 1)) ≤
        potential hk hd hP ht hconn c W - (1 - (2 : ℝ) ^ (-(1 : ℝ) / ((k : ℝ) - 1))) := by
      linarith
    have hphiW'_bound : potential hk hd hP ht hconn c W' ≤
        (2 : ℝ) ^ ((1 : ℝ) / ((k : ℝ) - 1)) *
          (potential hk hd hP ht hconn c W - (1 - (2 : ℝ) ^ (-(1 : ℝ) / ((k : ℝ) - 1)))) := by
      calc
        potential hk hd hP ht hconn c W'
          = ∑ j ∈ W', partWeight k d j *
              (2 : ℝ) ^ (-((retainedEdges hk hd hP ht hconn c W' j).card : ℝ) / ((k : ℝ) - 1)) :=
              potential_def hk hd hP ht hconn c W'
        _ ≤ ∑ j ∈ W', (2 : ℝ) ^ ((1 : ℝ) / ((k : ℝ) - 1)) *
              (partWeight k d j *
                (2 : ℝ) ^
                  (-((retainedEdges hk hd hP ht hconn c W j).card : ℝ) / ((k : ℝ) - 1))) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hsub_ret := retainedEdges_mono hk hd hP ht hconn c (Finset.erase_subset i W) j
              have hcard_eq := Finset.card_sdiff_add_card_eq_card hsub_ret
              have hsdiff_le := card_retainedEdges_sdiff_erase_singleton_le_one
                hk hd hP ht hconn c W hvx j
              have hcard_le :
                  (retainedEdges hk hd hP ht hconn c W j).card ≤
                    (retainedEdges hk hd hP ht hconn c W' j).card + 1 := by
                dsimp only [W'] at *
                omega
              have hexp_le :
                  -((retainedEdges hk hd hP ht hconn c W' j).card : ℝ) / ((k : ℝ) - 1) ≤
                    (1 : ℝ) / ((k : ℝ) - 1) +
                      (-((retainedEdges hk hd hP ht hconn c W j).card : ℝ) / ((k : ℝ) - 1)) := by
                rw [← add_div]
                apply div_le_div_of_nonneg_right _ hk1_pos.le
                have hcast : ((retainedEdges hk hd hP ht hconn c W j).card : ℝ) ≤
                    ((retainedEdges hk hd hP ht hconn c W' j).card : ℝ) + 1 := by
                  exact_mod_cast hcard_le
                linarith
              have hrpow_le :
                  (2 : ℝ) ^
                    (-((retainedEdges hk hd hP ht hconn c W' j).card : ℝ) / ((k : ℝ) - 1)) ≤
                  (2 : ℝ) ^ ((1 : ℝ) / ((k : ℝ) - 1)) *
                    (2 : ℝ) ^
                      (-((retainedEdges hk hd hP ht hconn c W j).card : ℝ) / ((k : ℝ) - 1)) := by
                rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_le
              have hmul := mul_le_mul_of_nonneg_left hrpow_le (partWeight_nonneg hk d j)
              linarith
        _ = (2 : ℝ) ^ ((1 : ℝ) / ((k : ℝ) - 1)) *
              ∑ j ∈ W', partWeight k d j *
                (2 : ℝ) ^
                  (-((retainedEdges hk hd hP ht hconn c W j).card : ℝ) / ((k : ℝ) - 1)) := by
              rw [Finset.mul_sum]
        _ ≤ (2 : ℝ) ^ ((1 : ℝ) / ((k : ℝ) - 1)) *
              (potential hk hd hP ht hconn c W - (1 - (2 : ℝ) ^ (-(1 : ℝ) / ((k : ℝ) - 1)))) :=
              mul_le_mul_of_nonneg_left hrest_le (by positivity)
    have hphiW' : potential hk hd hP ht hconn c W' < 1 :=
      (singleton_prune_potential_lt hk hphiW hphiW'_bound).trans hphiW
    have hdW' : d ≤ (partUnion W').card := by
      by_contra! hlt_d
      have herase_u : partUnion W' = (partUnion W).erase x.1 := by
        rw [partUnion_erase, hvx, Finset.sdiff_singleton_eq_erase]
      have hcard_u : (partUnion W').card + 1 = (partUnion W).card := by
        rw [herase_u]
        exact Finset.card_erase_add_one (Finset.mem_coe.mp x.2)
      have hkW' : k + 1 ≤ (partUnion W').card := by omega
      have hge1 := one_le_potential_of_card_partUnion_lt hk hd hP ht hconn c hkW' hlt_d
      linarith
    have hcard_lt : W'.card < W.card := Finset.card_erase_lt_of_mem hiW
    exact hcard_lt.not_ge (hminW W' hdW' hphiW')

/-- Minimum-degree formulation: any cardinality-minimal part set `W` satisfying
`d ≤ (partUnion W).card` and `potential ... W < 1` obeys `k ≤ (mergerGraph ... W).minDegree`. -/
theorem minDegree_mergerGraph_ge_of_minimal {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (c : ↥P.parts → Bool) {W : Finset ↥P.parts}
    [DecidableRel (mergerGraph hk hd hP ht hconn c W).Adj]
    (hdW : d ≤ (partUnion W).card)
    (hphiW : potential hk hd hP ht hconn c W < 1)
    (hminW : ∀ W' : Finset ↥P.parts,
      d ≤ (partUnion W').card → potential hk hd hP ht hconn c W' < 1 → W.card ≤ W'.card) :
    k ≤ (mergerGraph hk hd hP ht hconn c W).minDegree := by
  have hne : Nonempty ↥(partUnion W : Set V) := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (partUnion W).card)
    exact ⟨⟨v, Finset.mem_coe.mpr hv⟩⟩
  exact (mergerGraph hk hd hP ht hconn c W).le_minDegree_of_forall_le_degree k
    (degree_mergerGraph_ge_of_minimal hk hd hP ht hconn c hdW hphiW hminW)

/-- After deleting a vertex subset `S` of cardinality at most `k - 1` from `mergerGraph ... W`,
all surviving vertices belonging to the same part `i ∈ W` lie in the same connected component of
`mergerGraph ... W - S`. -/
private theorem connectedComponentMk_eq_of_mem_part {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (c : ↥P.parts → Bool) {W : Finset ↥P.parts}
    {S : Finset ↥(partUnion W : Set V)} (hScard : S.card ≤ k - 1)
    {i : ↥P.parts} (hiW : i ∈ W)
    {u₁ u₂ : ↥(S : Set ↥(partUnion W : Set V))ᶜ}
    (hu₁ : u₁.1.1 ∈ i.1) (hu₂ : u₂.1.1 ∈ i.1) :
    ((mergerGraph hk hd hP ht hconn c W).induce
      (S : Set ↥(partUnion W : Set V))ᶜ).connectedComponentMk u₁ =
    ((mergerGraph hk hd hP ht hconn c W).induce
      (S : Set ↥(partUnion W : Set V))ᶜ).connectedComponentMk u₂ := by
  by_cases hi : 1 < i.1.card
  · classical
    let Si : Finset ↥(i.1 : Set V) :=
      Finset.univ.filter fun z : ↥(i.1 : Set V) ↦ ∃ s ∈ S, s.1 = z.1
    have hSi_le : Si.card ≤ k - 1 := by
      let f : ↥(i.1 : Set V) → V := Subtype.val
      have hf : Function.Injective f := Subtype.val_injective
      have himg : Si.image f ⊆ S.image Subtype.val := by
        intro v hv
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨-, s, hsS, hsz⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_image.mpr ⟨s, hsS, hsz⟩
      calc
        Si.card = (Si.image f).card := (Finset.card_image_of_injective Si hf).symm
        _ ≤ (S.image Subtype.val).card := Finset.card_le_card himg
        _ ≤ S.card := Finset.card_image_le
        _ ≤ k - 1 := hScard
    have hHconn : ((partGraph hP.1 i).induce (Si : Set ↥(i.1 : Set V))ᶜ).Connected :=
      ((isVertexConnected_iff_card_and_induce_connected (partGraph hP.1 i) (by omega)).mp
        (partGraph_isVertexConnected_of_one_lt hP.1 hi)).2 Si hSi_le
    let φ : (partGraph hP.1 i).induce (Si : Set ↥(i.1 : Set V))ᶜ →g
        (mergerGraph hk hd hP ht hconn c W).induce (S : Set ↥(partUnion W : Set V))ᶜ :=
      { toFun z := ⟨⟨z.1.1, Finset.mem_coe.mpr (mem_partUnion_iff.mpr ⟨i, hiW, z.1.2⟩)⟩,
          fun hzS ↦ z.2 (Finset.mem_coe.mpr
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hzS, rfl⟩))⟩
        map_rel' hadj := Or.inl ⟨i, hiW, _, _, hadj⟩ }
    have hu₁_not_Si : (⟨u₁.1.1, hu₁⟩ : ↥(i.1 : Set V)) ∉ (Si : Set ↥(i.1 : Set V)) := by
      intro hmem
      obtain ⟨-, s, hsS, hsu⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hmem)
      exact u₁.2 (Subtype.ext hsu ▸ hsS)
    have hu₂_not_Si : (⟨u₂.1.1, hu₂⟩ : ↥(i.1 : Set V)) ∉ (Si : Set ↥(i.1 : Set V)) := by
      intro hmem
      obtain ⟨-, s, hsS, hsu⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hmem)
      exact u₂.2 (Subtype.ext hsu ▸ hsS)
    let z₁ : ↥(Si : Set ↥(i.1 : Set V))ᶜ := ⟨⟨u₁.1.1, hu₁⟩, hu₁_not_Si⟩
    let z₂ : ↥(Si : Set ↥(i.1 : Set V))ᶜ := ⟨⟨u₂.1.1, hu₂⟩, hu₂_not_Si⟩
    have hφ₁ : φ z₁ = u₁ := by ext; rfl
    have hφ₂ : φ z₂ = u₂ := by ext; rfl
    apply SimpleGraph.ConnectedComponent.eq.mpr
    rw [← hφ₁, ← hφ₂]
    exact (hHconn.preconnected z₁ z₂).map φ
  · have hi_ge : 1 ≤ i.1.card := one_le_card_part P i
    have hi_le : i.1.card ≤ 1 := by omega
    have heq_val : u₁.1.1 = u₂.1.1 := Finset.card_le_one.mp hi_le u₁.1.1 hu₁ u₂.1.1 hu₂
    have heq_u : u₁ = u₂ := Subtype.ext (Subtype.ext heq_val)
    rw [heq_u]

/-- If the full vertex union has at least `d` vertices and the initial potential satisfies
`potential ... Finset.univ < 1`, then there exists a subset `W` of at least two parts whose vertex
union has at least `d` vertices and whose merger graph `mergerGraph ... W` is bipartite and
`k`-vertex-connected. -/
theorem exists_kConnected_mergerGraph_of_potential_lt_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (c : ↥P.parts → Bool)
    (hd_univ : d ≤ (partUnion (Finset.univ : Finset ↥P.parts)).card)
    (hphi : potential hk hd hP ht hconn c Finset.univ < 1) :
    ∃ W : Finset ↥P.parts, 2 ≤ W.card ∧ d ≤ (partUnion W).card ∧
      (mergerGraph hk hd hP ht hconn c W).IsBipartite ∧
      (mergerGraph hk hd hP ht hconn c W).IsVertexConnected k := by
  classical
  let M : Set ℕ := {m : ℕ | ∃ W : Finset ↥P.parts,
    d ≤ (partUnion W).card ∧ potential hk hd hP ht hconn c W < 1 ∧ W.card = m}
  have hM : M.Nonempty := ⟨Finset.univ.card, Finset.univ, hd_univ, hphi, rfl⟩
  obtain ⟨W, hdW, hphiW, hWcard⟩ := Nat.sInf_mem hM
  have hminW : ∀ W' : Finset ↥P.parts,
      d ≤ (partUnion W').card → potential hk hd hP ht hconn c W' < 1 → W.card ≤ W'.card :=
    fun W' hdW' hphiW' ↦ hWcard ▸ Nat.sInf_le ⟨W', hdW', hphiW', rfl⟩
  have hW2 : 2 ≤ W.card := by
    by_contra! hlt2
    rcases (by omega : W.card = 0 ∨ W.card = 1) with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, partUnion_empty, Finset.card_empty] at hdW
      omega
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
      rw [partUnion_singleton] at hdW
      have hi_gt : 1 < i.1.card := by omega
      have heq1 := potential_singleton_eq_one_of_one_lt hk hd hP ht hconn c hi_gt
      linarith
  let J := mergerGraph hk hd hP ht hconn c W
  have hJbip : J.IsBipartite := mergerGraph_isBipartite hk hd hP ht hconn c W
  refine ⟨W, hW2, hdW, hJbip, ?_⟩
  have hδ : k ≤ J.minDegree :=
    minDegree_mergerGraph_ge_of_minimal hk hd hP ht hconn c hdW hphiW hminW
  by_contra hnot_conn
  have hcard_UW_eq : Fintype.card ↥(partUnion W : Set V) = (partUnion W).card := by
    simpa using Fintype.card_coe (partUnion W)
  have hcard_UW : k + 1 ≤ Fintype.card ↥(partUnion W : Set V) := by omega
  have hnot_conn' :
      ¬ (k + 1 ≤ Fintype.card ↥(partUnion W : Set V) ∧
          ∀ X : Finset ↥(partUnion W : Set V), X.card ≤ k - 1 →
            (J.induce (X : Set ↥(partUnion W : Set V))ᶜ).Connected) := by
    rwa [← isVertexConnected_iff_card_and_induce_connected J (by omega)]
  rw [not_and, not_forall] at hnot_conn'
  obtain ⟨S, hSnot⟩ := hnot_conn' hcard_UW
  rw [not_imp] at hSnot
  obtain ⟨hScard, hJSnot_conn⟩ := hSnot
  let JS := J.induce (S : Set ↥(partUnion W : Set V))ᶜ
  obtain ⟨u₀_val, -, hu₀S⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := S) (t := Finset.univ) (by rw [Finset.card_univ]; omega)
  let u₀ : ↥(S : Set ↥(partUnion W : Set V))ᶜ := ⟨u₀_val, hu₀S⟩
  have hex_ne : ∃ u₁ : ↥(S : Set ↥(partUnion W : Set V))ᶜ,
      JS.connectedComponentMk u₁ ≠ JS.connectedComponentMk u₀ := by
    by_contra! hall_eq
    apply hJSnot_conn
    refine (SimpleGraph.connected_iff JS).mpr ⟨fun x y ↦ ?_, ⟨u₀⟩⟩
    exact SimpleGraph.ConnectedComponent.eq.mp ((hall_eq x).trans (hall_eq y).symm)
  obtain ⟨u₁, hu₁_ne⟩ := hex_ne
  let C₀ := JS.connectedComponentMk u₀
  let C₁ := JS.connectedComponentMk u₁
  let partsOfComp : JS.ConnectedComponent → Finset ↥P.parts := fun C ↦
    W.filter fun i ↦ ∃ u ∈ C.supp, u.1.1 ∈ i.1
  let term : ↥P.parts → ℝ := fun i ↦
    partWeight k d i *
      (2 : ℝ) ^ (-((retainedEdges hk hd hP ht hconn c W i).card : ℝ) / ((k : ℝ) - 1))
  have hterm_nonneg : ∀ i, 0 ≤ term i :=
    fun i ↦ mul_nonneg (partWeight_nonneg hk d i) (by positivity)
  have hdisj_parts : Disjoint (partsOfComp C₀) (partsOfComp C₁) := by
    rw [Finset.disjoint_left]
    intro i hi₀ hi₁
    obtain ⟨hiW, z₀, hz₀C, hz₀i⟩ := Finset.mem_filter.mp hi₀
    obtain ⟨-, z₁, hz₁C, hz₁i⟩ := Finset.mem_filter.mp hi₁
    have hcc := connectedComponentMk_eq_of_mem_part hk hd hP ht hconn c hScard hiW hz₀i hz₁i
    rw [(SimpleGraph.ConnectedComponent.mem_supp_iff C₀ z₀).mp hz₀C,
      (SimpleGraph.ConnectedComponent.mem_supp_iff C₁ z₁).mp hz₁C] at hcc
    exact hu₁_ne hcc.symm
  have hsum_two :
      (∑ i ∈ partsOfComp C₀, term i) + (∑ i ∈ partsOfComp C₁, term i) ≤
        potential hk hd hP ht hconn c W := by
    rw [← Finset.sum_union hdisj_parts, potential_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.union_subset (Finset.filter_subset _ W) (Finset.filter_subset _ W))
      (fun i _ _ ↦ hterm_nonneg i)
  obtain ⟨C, C', hCne, hmass⟩ :
      ∃ C C' : JS.ConnectedComponent, C' ≠ C ∧
        ∑ i ∈ partsOfComp C, term i ≤ potential hk hd hP ht hconn c W / 2 := by
    rcases le_total (∑ i ∈ partsOfComp C₀, term i) (∑ i ∈ partsOfComp C₁, term i) with hle | hle
    · exact ⟨C₀, C₁, hu₁_ne, by linarith⟩
    · exact ⟨C₁, C₀, hu₁_ne.symm, by linarith⟩
  let W' : Finset ↥P.parts := partsOfComp C
  -- `W'` is a proper subset of `W` because `C'` meets a part outside `W'`.
  have hW'_lt : W'.card < W.card := by
    obtain ⟨z', hz'⟩ := C'.nonempty_supp
    let i' : ↥P.parts := partOf P z'.1.1
    have hi'W : i' ∈ W := mem_partUnion_iff_partOf_mem.mp (Finset.mem_coe.mp z'.1.2)
    have hi'notW' : i' ∉ W' := by
      intro hi'W'
      obtain ⟨-, z, hzC, hzi'⟩ := Finset.mem_filter.mp hi'W'
      have hcc := connectedComponentMk_eq_of_mem_part hk hd hP ht hconn c hScard hi'W
        (mem_partOf P z'.1.1) hzi'
      rw [(SimpleGraph.ConnectedComponent.mem_supp_iff C' z').mp hz',
        (SimpleGraph.ConnectedComponent.mem_supp_iff C z).mp hzC] at hcc
      exact hCne hcc
    exact Finset.card_lt_card
      ⟨Finset.filter_subset _ W, fun hsub ↦ hi'notW' (hsub hi'W)⟩
  -- Every part `i ∈ W'` loses at most `|S| ≤ k - 1` retained edges when passing from `W` to `W'`.
  let Sval : Finset V := S.image Subtype.val
  have hSval_card : Sval.card ≤ k - 1 := Finset.card_image_le.trans hScard
  have hlost_le : ∀ i ∈ W',
      ((retainedEdges hk hd hP ht hconn c W i) \
        (retainedEdges hk hd hP ht hconn c W' i)).card ≤ k - 1 := by
    intro i hiW'
    obtain ⟨hiW, uC, huCsupp, huCi⟩ := Finset.mem_filter.mp hiW'
    let D := (retainedEdges hk hd hP ht hconn c W i) \
      (retainedEdges hk hd hP ht hconn c W' i)
    have hhit_S : ∀ e ∈ D, ∃ x ∈ i.1, ∃ y ∈ partUnion W \ i.1,
        e = s(x, y) ∧ (x ∈ Sval ∨ y ∈ Sval) := by
      intro e heD
      obtain ⟨heW, henotW'⟩ := Finset.mem_sdiff.mp heD
      obtain ⟨heB, x, hxi, y, hy_sdiff, rfl⟩ := mem_retainedEdges_iff.mp heW
      refine ⟨x, hxi, y, hy_sdiff, rfl, ?_⟩
      by_contra! hnotS
      obtain ⟨hxnotSval, hynotSval⟩ := hnotS
      have hxUW : x ∈ (partUnion W : Set V) :=
        Finset.mem_coe.mpr (mem_partUnion_iff.mpr ⟨i, hiW, hxi⟩)
      have hyUW : y ∈ (partUnion W : Set V) :=
        Finset.mem_coe.mpr (Finset.mem_sdiff.mp hy_sdiff).1
      have hxnotS : (⟨x, hxUW⟩ : ↥(partUnion W : Set V)) ∉ (S : Set ↥(partUnion W : Set V)) :=
        fun hmem ↦ hxnotSval (Finset.mem_image_of_mem Subtype.val hmem)
      have hynotS : (⟨y, hyUW⟩ : ↥(partUnion W : Set V)) ∉ (S : Set ↥(partUnion W : Set V)) :=
        fun hmem ↦ hynotSval (Finset.mem_image_of_mem Subtype.val hmem)
      let xJS : ↥(S : Set ↥(partUnion W : Set V))ᶜ := ⟨⟨x, hxUW⟩, hxnotS⟩
      let yJS : ↥(S : Set ↥(partUnion W : Set V))ᶜ := ⟨⟨y, hyUW⟩, hynotS⟩
      have hxC : xJS ∈ C.supp := by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
        have hcc := connectedComponentMk_eq_of_mem_part hk hd hP ht hconn c hScard hiW
          (u₁ := xJS) (u₂ := uC) hxi huCi
        exact hcc.trans ((SimpleGraph.ConnectedComponent.mem_supp_iff C uC).mp huCsupp)
      have hadj_JS : JS.Adj xJS yJS := Or.inr ⟨i, hiW, heW⟩
      have hyC : yJS ∈ C.supp := C.mem_supp_of_adj_mem_supp hxC hadj_JS
      let j : ↥P.parts := partOf P y
      have hjW : j ∈ W := mem_partUnion_iff_partOf_mem.mp (Finset.mem_sdiff.mp hy_sdiff).1
      have hjW' : j ∈ W' := Finset.mem_filter.mpr ⟨hjW, yJS, hyC, mem_partOf P y⟩
      have hyW' : y ∈ partUnion W' \ i.1 :=
        Finset.mem_sdiff.mpr
          ⟨mem_partUnion_iff.mpr ⟨j, hjW', mem_partOf P y⟩, (Finset.mem_sdiff.mp hy_sdiff).2⟩
      exact henotW' (mem_retainedEdges_iff.mpr ⟨heB, x, hxi, y, hyW', rfl⟩)
    by_cases hi : 1 < i.1.card
    · have hex_mem : ∀ e : Sym2 V, e ∈ D → ∃ z ∈ Sval, z ∈ e := by
        intro e heD
        obtain ⟨x, _, y, _, rfl, hxS | hyS⟩ := hhit_S e heD
        · exact ⟨x, hxS, Sym2.mem_mk_left x y⟩
        · exact ⟨y, hyS, Sym2.mem_mk_right x y⟩
      let g : ↥D → V := fun e ↦ (hex_mem e.1 e.2).choose
      have hg_inj : Function.Injective g := by
        intro e₁ e₂ hg_eq
        apply Subtype.ext
        have hz₁ := (hex_mem e₁.1 e₁.2).choose_spec.2
        have hz₂ : g e₁ ∈ e₂.1 := hg_eq ▸ (hex_mem e₂.1 e₂.2).choose_spec.2
        exact retainedEdges_disjoint_of_one_lt hk hd hP ht hconn c W hi
          (Finset.sdiff_subset e₁.2) (Finset.sdiff_subset e₂.2) hz₁ hz₂
      have himg_sub : (Finset.univ : Finset ↥D).image g ⊆ Sval := by
        intro z hz
        obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hz
        exact (hex_mem e.1 e.2).choose_spec.1
      calc
        D.card = (Finset.univ : Finset ↥D).card := (Fintype.card_coe D).symm
        _ = ((Finset.univ : Finset ↥D).image g).card :=
              (Finset.card_image_of_injective _ hg_inj).symm
        _ ≤ Sval.card := Finset.card_le_card himg_sub
        _ ≤ k - 1 := hSval_card
    · have hi_ge : 1 ≤ i.1.card := one_le_card_part P i
      obtain ⟨v, hv⟩ := exists_eq_singleton_of_card_eq_one (by omega : i.1.card = 1)
      have huv : uC.1.1 = v := Finset.mem_singleton.mp (hv ▸ huCi)
      have hvnotSval : v ∉ Sval := by
        intro hvS
        obtain ⟨s, hsS, hsv⟩ := Finset.mem_image.mp hvS
        exact uC.2 (Subtype.ext (hsv.trans huv.symm) ▸ hsS)
      have hsub_img : D ⊆ Sval.image (fun y ↦ s(v, y)) := by
        intro e heD
        obtain ⟨x, hxi, y, _, rfl, hxS | hyS⟩ := hhit_S e heD
        · rw [hv, Finset.mem_singleton] at hxi
          exact (hvnotSval (hxi ▸ hxS)).elim
        · rw [hv, Finset.mem_singleton] at hxi
          subst hxi
          exact Finset.mem_image_of_mem _ hyS
      exact (Finset.card_le_card hsub_img).trans (Finset.card_image_le.trans hSval_card)
  -- Bound `potential ... W' ≤ 2 * (potential ... W / 2) = potential ... W < 1`.
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hphiW' : potential hk hd hP ht hconn c W' < 1 := by
    have hle_two : potential hk hd hP ht hconn c W' ≤ 2 * ∑ i ∈ W', term i := by
      rw [potential_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hiW' ↦ ?_
      have hsub_ret :
          retainedEdges hk hd hP ht hconn c W' i ⊆ retainedEdges hk hd hP ht hconn c W i :=
        retainedEdges_mono hk hd hP ht hconn c (Finset.filter_subset _ W) i
      have hcard_eq := Finset.card_sdiff_add_card_eq_card hsub_ret
      have hsdiff_le := hlost_le i hiW'
      have hcard_le :
          (retainedEdges hk hd hP ht hconn c W i).card ≤
            (retainedEdges hk hd hP ht hconn c W' i).card + (k - 1) := by omega
      have hexp_le :
          -((retainedEdges hk hd hP ht hconn c W' i).card : ℝ) / ((k : ℝ) - 1) ≤
            1 + (-((retainedEdges hk hd hP ht hconn c W i).card : ℝ) / ((k : ℝ) - 1)) := by
        rw [one_add_div hk1_pos.ne']
        apply div_le_div_of_nonneg_right _ hk1_pos.le
        have hcast : ((retainedEdges hk hd hP ht hconn c W i).card : ℝ) ≤
            ((retainedEdges hk hd hP ht hconn c W' i).card : ℝ) + ((k - 1 : ℕ) : ℝ) := by
          exact_mod_cast hcard_le
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hcast
        linarith
      have hrpow_le :
          (2 : ℝ) ^ (-((retainedEdges hk hd hP ht hconn c W' i).card : ℝ) / ((k : ℝ) - 1)) ≤
            2 * (2 : ℝ) ^
              (-((retainedEdges hk hd hP ht hconn c W i).card : ℝ) / ((k : ℝ) - 1)) := by
        have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_le
        rwa [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one] at h
      have hmul := mul_le_mul_of_nonneg_left hrpow_le (partWeight_nonneg hk d i)
      dsimp only [term]
      linarith
    linarith
  -- Bound `d ≤ (partUnion W').card` using component size + bipartite barrier.
  have hCcard : k + 1 ≤ C.supp.ncard :=
    bipartite_component_ncard_ge_add_one J (by omega) hJbip hδ S hScard C
  have hkW' : k + 1 ≤ (partUnion W').card := by
    let Cfin : Finset ↥(S : Set ↥(partUnion W : Set V))ᶜ := C.supp.toFinset
    let f : ↥(S : Set ↥(partUnion W : Set V))ᶜ → V := fun u ↦ u.1.1
    have hf_inj : Function.Injective f := fun u₁ u₂ h ↦ Subtype.ext (Subtype.ext h)
    have hsub_UW' : Cfin.image f ⊆ partUnion W' := by
      intro v hv
      obtain ⟨u, huC, rfl⟩ := Finset.mem_image.mp hv
      have huCsupp : u ∈ C.supp := (Set.mem_toFinset).mp huC
      let i : ↥P.parts := partOf P u.1.1
      have hiW : i ∈ W := mem_partUnion_iff_partOf_mem.mp (Finset.mem_coe.mp u.1.2)
      have hiW' : i ∈ W' := Finset.mem_filter.mpr ⟨hiW, u, huCsupp, mem_partOf P u.1.1⟩
      exact mem_partUnion_iff.mpr ⟨i, hiW', mem_partOf P u.1.1⟩
    calc
      k + 1 ≤ C.supp.ncard := hCcard
      _ = Cfin.card := Set.ncard_eq_toFinset_card' C.supp
      _ = (Cfin.image f).card := (Finset.card_image_of_injective Cfin hf_inj).symm
      _ ≤ (partUnion W').card := Finset.card_le_card hsub_UW'
  have hdW' : d ≤ (partUnion W').card := by
    by_contra! hlt_d
    have hge1 := one_le_potential_of_card_partUnion_lt hk hd hP ht hconn c hkW' hlt_d
    linarith
  exact hW'_lt.not_ge (hminW W' hdW' hphiW')

/-- Extraction corollary in terms of `HasSpanningBipartiteKConnected`: if
`d ≤ (partUnion Finset.univ).card` and `potential ... Finset.univ < 1`, there exists `W` of size at
least `2` with `d ≤ (partUnion W).card` whose induced subgraph `G[U(W)]` contains a spanning
bipartite `k`-vertex-connected subgraph. -/
theorem exists_hasSpanningBipartiteKConnected_of_potential_lt_one
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k d : ℕ}
    {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (c : ↥P.parts → Bool)
    (hd_univ : d ≤ (partUnion (Finset.univ : Finset ↥P.parts)).card)
    (hphi : potential hk hd hP ht hconn c Finset.univ < 1) :
    ∃ W : Finset ↥P.parts, 2 ≤ W.card ∧ d ≤ (partUnion W).card ∧
      HasSpanningBipartiteKConnected (G.induce (partUnion W : Set V)) k := by
  obtain ⟨W, hW2, hdW, hbip, hJconn⟩ :=
    exists_kConnected_mergerGraph_of_potential_lt_one hk hd hP ht hconn c hd_univ hphi
  exact ⟨W, hW2, hdW, hasSpanningBipartiteKConnected_iff.mpr
    ⟨mergerGraph hk hd hP ht hconn c W, mergerGraph_le_induce hk hd hP ht hconn c W, hbip, hJconn⟩⟩

end Papers.arxiv_2609_23262
