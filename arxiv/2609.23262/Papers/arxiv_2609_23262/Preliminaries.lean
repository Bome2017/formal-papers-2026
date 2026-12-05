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

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Preliminaries on Spanning Bipartite Connectivity

This module formalizes the foundational definitions, extremal connectivity function, elementary
bounds, subgraph merging operations, and bipartite boundary matching/cover alternative for
G. Gutin, Y. Hao, and Y. Zhou, *An $O(k\log(n/k))$ Bound on Spanning Bipartite Connectivity*
(`arXiv:2609.23262`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_23262.isVertexConnected_iff_card_and_induce_connected`: on a finite vertex
  type, a simple graph $H$ is $k$-vertex-connected (for $k \ge 1$) if and only if $|V(H)| \ge k + 1$
  and $H - X$ is connected whenever $X \subseteq V(H)$ satisfies $|X| \le k - 1$.
* `Papers.arxiv_2609_23262.HasSpanningBipartiteKConnected`: predicate asserting that a simple
  graph $G$ contains a spanning bipartite $k$-vertex-connected subgraph.
* `Papers.arxiv_2609_23262.spanningBipartiteConnectivity`: the extremal function $f(k, n)$ giving
  the least $s \in \mathbb{N}$ such that every $s$-vertex-connected graph on $n$ vertices contains a
  spanning bipartite $k$-vertex-connected subgraph.
* `Papers.arxiv_2609_23262.eq_top_of_isVertexConnected_card_sub_one` and
  `Papers.arxiv_2609_23262.spanningBipartiteConnectivity_le_sub_one`: an $(n - 1)$-connected
  graph on $n$ vertices is complete, yielding $f(k, n) \le n - 1$ for $1 \le k$ and $2k \le n$.
* `Papers.arxiv_2609_23262.spanningBipartiteConnectivity_one`: for $n \ge 2$, $f(1, n) = 1$.
* `Papers.arxiv_2609_23262.hasSpanningBipartiteKConnected_union_of_matching` and
  `Papers.arxiv_2609_23262.hasSpanningBipartiteKConnected_finset_union_of_matching`: merging two
  vertex-disjoint bipartite $k$-connected subgraphs across a cross-bipartition matching of size at
  least $k$.
* `Papers.arxiv_2609_23262.hasSpanningBipartiteKConnected_insert_of_neighbors` and
  `Papers.arxiv_2609_23262.hasSpanningBipartiteKConnected_finset_insert_of_neighbors`: absorbing
  an external vertex with at least $k$ neighbors in one color class of a bipartite $k$-connected
  subgraph.
* `Papers.arxiv_2609_23262.exists_boundary_matching_or_cover`: defect Hall/König alternative for
  the boundary bipartite graph between $U$ and $V(G) \setminus U$ at threshold $d \le |U|$.

## Source correspondence

* Section 1 (lines 48–60): $k$-connectivity characterization
  (`isVertexConnected_iff_card_and_induce_connected`), extremal function $f(k, n)$
  (`HasSpanningBipartiteKConnected`, `spanningBipartiteConnectivity`), and $f(1, n) = 1$
  (`spanningBipartiteConnectivity_one`).
* Section 2 (lines 88–108): vertex-connectivity degree lower bounds
  (`le_degree_of_isVertexConnected`, `le_minDegree_of_isVertexConnected`), elementary bound
  $f(k, n) \le n - 1$ (`eq_top_of_isVertexConnected_card_sub_one`,
  `spanningBipartiteConnectivity_le_sub_one`), Proposition 2.1 (`\label{prop:merge}`,
  `hasSpanningBipartiteKConnected_union_of_matching`,
  `hasSpanningBipartiteKConnected_finset_union_of_matching`), and Proposition 2.2
  (`\label{prop:absorb}`, `hasSpanningBipartiteKConnected_insert_of_neighbors`,
  `hasSpanningBipartiteKConnected_finset_insert_of_neighbors`).
* Section 3, König cover/matching step of Lemma 3.1 (`\label{lem:boundary}`, lines 121–122):
  `isVertexCover_between_compl_iff` and `exists_boundary_matching_or_cover`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_23262

/-! ### Finite characterization and degree bounds for $k$-vertex-connectivity -/

/-- On a finite vertex type and for $k \ge 1$, a simple graph $H$ is $k$-vertex-connected if and
only if $|V(H)| \ge k + 1$ and $H - X$ is connected for every vertex subset $X$ with
$|X| \le k - 1$. -/
theorem isVertexConnected_iff_card_and_induce_connected {V : Type*} [Fintype V]
    (H : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    H.IsVertexConnected k ↔ k + 1 ≤ Fintype.card V ∧
      ∀ X : Finset V, X.card ≤ k - 1 → (H.induce (X : Set V)ᶜ).Connected := by
  classical
  rw [SimpleGraph.isVertexConnected_iff, ENat.card_eq_coe_fintype_card]
  have hcard_iff : ((k : ℕ∞) + 1 ≤ (Fintype.card V : ℕ∞)) ↔ k + 1 ≤ Fintype.card V := by
    exact_mod_cast Iff.rfl
  rw [hcard_iff]
  refine and_congr_right fun hcard ↦ ⟨fun h X hX ↦ ?_, fun h s hs ↦ ?_⟩
  · have hlt : ((X : Set V).encard : ℕ∞) < k := by
      rw [Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast Nat.lt_of_le_of_lt hX (by omega)
    have hne : Nonempty ↥((X : Set V)ᶜ) := by
      obtain ⟨v, -, hvX⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := X) (t := Finset.univ) (by rw [Finset.card_univ]; omega)
      exact ⟨⟨v, hvX⟩⟩
    exact (SimpleGraph.connected_iff _).mpr ⟨h hlt, hne⟩
  · lift s to Finset V using s.toFinite
    rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_lt] at hs
    exact (h s (by omega)).preconnected

/-- Every vertex in a $k$-vertex-connected graph with $k \ge 1$ and finitely many neighbors has
degree at least $k$. -/
theorem le_degree_of_isVertexConnected {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (hG : G.IsVertexConnected k) (v : V) [Fintype (G.neighborSet v)] :
    k ≤ G.degree v := by
  have hnt : Nontrivial V := by
    rw [← ENat.one_lt_card_iff_nontrivial]
    have h1 : (2 : ℕ∞) ≤ (k : ℕ∞) + 1 := by exact_mod_cast Nat.add_le_add_right hk 1
    exact lt_of_lt_of_le (by decide : (1 : ℕ∞) < 2) (h1.trans hG.add_one_le_card)
  exact_mod_cast hG.isEdgeConnected.le_degree (u := v)

/-- A finite $k$-vertex-connected graph with $k \ge 1$ has minimum degree at least $k$. -/
theorem le_minDegree_of_isVertexConnected {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (hG : G.IsVertexConnected k) :
    k ≤ G.minDegree := by
  have hne : Nonempty V := hG.nonempty
  exact G.le_minDegree_of_forall_le_degree k fun v ↦ le_degree_of_isVertexConnected hk hG v

/-! ### Spanning bipartite $k$-connected subgraphs -/

/-- A simple graph $G$ has a spanning bipartite $k$-vertex-connected subgraph if there exists a
spanning subgraph $H \le G$ that is bipartite and $k$-vertex-connected. -/
def HasSpanningBipartiteKConnected {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ H.IsVertexConnected k

/-- Definitional unfolding of `HasSpanningBipartiteKConnected`. -/
theorem hasSpanningBipartiteKConnected_def {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    HasSpanningBipartiteKConnected G k =
      (∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ H.IsVertexConnected k) := by
  rfl

/-- Characterization of `HasSpanningBipartiteKConnected` via a spanning `SimpleGraph` below `G`. -/
@[simp, grind =]
theorem hasSpanningBipartiteKConnected_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    HasSpanningBipartiteKConnected G k ↔
      ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ H.IsVertexConnected k := by
  rfl

private theorem iso_isBipartite_iff {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) : G₁.IsBipartite ↔ G₂.IsBipartite :=
  ⟨fun ⟨c⟩ ↦ ⟨c.comp e.symm.toHom⟩, fun ⟨c⟩ ↦ ⟨c.comp e.toHom⟩⟩

/-- Characterization of `HasSpanningBipartiteKConnected` via `SimpleGraph.Subgraph.IsSpanning`. -/
theorem hasSpanningBipartiteKConnected_iff_exists_isSpanning {V : Type*} {G : SimpleGraph V}
    {k : ℕ} :
    HasSpanningBipartiteKConnected G k ↔
      ∃ H : G.Subgraph, H.IsSpanning ∧ H.coe.IsBipartite ∧ H.coe.IsVertexConnected k := by
  constructor
  · rintro ⟨H, hHG, hbip, hconn⟩
    let H' : G.Subgraph := G.toSubgraph H hHG
    have hspan : H'.IsSpanning := fun v ↦ Set.mem_univ v
    let e : H ≃g H'.coe := H'.spanningCoeEquivCoeOfSpanning hspan
    exact ⟨H', hspan, (iso_isBipartite_iff e).mp hbip, e.isVertexConnected_iff.mpr hconn⟩
  · rintro ⟨H, hspan, hbip, hconn⟩
    let e : H.spanningCoe ≃g H.coe := H.spanningCoeEquivCoeOfSpanning hspan
    exact ⟨H.spanningCoe, H.spanningCoe_le, (iso_isBipartite_iff e).mpr hbip,
      e.isVertexConnected_iff.mp hconn⟩

/-- Monotonicity of `HasSpanningBipartiteKConnected` with respect to adding edges to the ambient
graph. -/
theorem HasSpanningBipartiteKConnected.mono {V : Type*} {G G' : SimpleGraph V} {k : ℕ}
    (hGG' : G ≤ G') (h : HasSpanningBipartiteKConnected G k) :
    HasSpanningBipartiteKConnected G' k := by
  rcases h with ⟨H, hHG, hbip, hconn⟩
  exact ⟨H, hHG.trans hGG', hbip, hconn⟩

/-- Antitonicity of `HasSpanningBipartiteKConnected` in the connectivity parameter $k$. -/
theorem HasSpanningBipartiteKConnected.anti {V : Type*} {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (h : HasSpanningBipartiteKConnected G k₂) :
    HasSpanningBipartiteKConnected G k₁ := by
  rcases h with ⟨H, hHG, hbip, hconn⟩
  exact ⟨H, hHG, hbip, hconn.anti (Nat.cast_le.mpr hk)⟩

private theorem hasSpanningBipartiteKConnected_of_iso {V W : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph W} (e : G ≃g G') {k : ℕ} (h : HasSpanningBipartiteKConnected G k) :
    HasSpanningBipartiteKConnected G' k := by
  rcases h with ⟨H, hHG, hbip, hconn⟩
  let H' : SimpleGraph W := H.comap e.symm
  let eH : H ≃g H' :=
    { e.toEquiv with
      map_rel_iff' := by
        intro x y
        change H.Adj (e.symm (e x)) (e.symm (e y)) ↔ H.Adj x y
        simp }
  have hH'G : H' ≤ G' := fun x y hxy ↦ e.symm.map_rel_iff.mp (hHG hxy)
  exact ⟨H', hH'G, (iso_isBipartite_iff eH).mp hbip, eH.isVertexConnected_iff.mpr hconn⟩

/-- Invariance of `HasSpanningBipartiteKConnected` under graph isomorphism. -/
theorem hasSpanningBipartiteKConnected_congr {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') {k : ℕ} :
    HasSpanningBipartiteKConnected G k ↔ HasSpanningBipartiteKConnected G' k :=
  ⟨hasSpanningBipartiteKConnected_of_iso e, hasSpanningBipartiteKConnected_of_iso e.symm⟩

/-! ### The extremal connectivity function $f(k, n)$ -/

/-- The extremal function $f(k, n)$: the least natural number $s$ such that every
$s$-vertex-connected simple graph on $n$ vertices contains a spanning bipartite
$k$-vertex-connected subgraph. -/
noncomputable def spanningBipartiteConnectivity (k n : ℕ) : ℕ :=
  sInf {s : ℕ | ∀ G : SimpleGraph (Fin n), G.IsVertexConnected s →
    HasSpanningBipartiteKConnected G k}

/-- Definitional unfolding of `spanningBipartiteConnectivity`. -/
theorem spanningBipartiteConnectivity_def (k n : ℕ) :
    spanningBipartiteConnectivity k n =
      sInf {s : ℕ | ∀ G : SimpleGraph (Fin n), G.IsVertexConnected s →
        HasSpanningBipartiteKConnected G k} := by
  rfl

/-- No simple graph on $n$ vertices is $n$-vertex-connected, so $s = n$ vacuously belongs to the
defining set of `spanningBipartiteConnectivity k n`. -/
private theorem mem_definingSet_self (k n : ℕ) :
    n ∈ {s : ℕ | ∀ G : SimpleGraph (Fin n), G.IsVertexConnected s →
      HasSpanningBipartiteKConnected G k} := by
  intro G hG
  have hcard := hG.add_one_le_card
  rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hcard
  have hbad : n + 1 ≤ n := by exact_mod_cast hcard
  omega

/-- The defining set of `spanningBipartiteConnectivity k n` is nonempty for all
$k, n \in \mathbb{N}$. -/
theorem definingSet_spanningBipartiteConnectivity_nonempty (k n : ℕ) :
    {s : ℕ | ∀ G : SimpleGraph (Fin n), G.IsVertexConnected s →
      HasSpanningBipartiteKConnected G k}.Nonempty :=
  ⟨n, mem_definingSet_self k n⟩

/-- The defining set of `spanningBipartiteConnectivity k n` is upward-closed in $s$. -/
theorem definingSet_spanningBipartiteConnectivity_upward {k n s₁ s₂ : ℕ} (hs : s₁ ≤ s₂)
    (h₁ : ∀ G : SimpleGraph (Fin n), G.IsVertexConnected s₁ → HasSpanningBipartiteKConnected G k) :
    ∀ G : SimpleGraph (Fin n), G.IsVertexConnected s₂ → HasSpanningBipartiteKConnected G k :=
  fun G hG ↦ h₁ G (hG.anti (Nat.cast_le.mpr hs))

/-- Universal threshold property of $f(k, n)$: `spanningBipartiteConnectivity k n ≤ s` holds if and
only if every $s$-vertex-connected graph on `Fin n` has a spanning bipartite $k$-vertex-connected
subgraph. -/
@[simp, grind =]
theorem spanningBipartiteConnectivity_le_iff {k n s : ℕ} :
    spanningBipartiteConnectivity k n ≤ s ↔
      ∀ G : SimpleGraph (Fin n), G.IsVertexConnected s → HasSpanningBipartiteKConnected G k := by
  constructor
  · intro hle
    have hmem : spanningBipartiteConnectivity k n ∈
        {t : ℕ | ∀ G : SimpleGraph (Fin n), G.IsVertexConnected t →
          HasSpanningBipartiteKConnected G k} :=
      Nat.sInf_mem (definingSet_spanningBipartiteConnectivity_nonempty k n)
    exact definingSet_spanningBipartiteConnectivity_upward hle hmem
  · intro hs
    exact Nat.sInf_le hs

/-- Trivial upper bound $f(k, n) \le n$ valid for all $k, n \in \mathbb{N}$. -/
theorem spanningBipartiteConnectivity_le_self (k n : ℕ) :
    spanningBipartiteConnectivity k n ≤ n :=
  Nat.sInf_le (mem_definingSet_self k n)

/-- Transfer of the $f(k, n)$ threshold from `Fin n` to an arbitrary finite vertex type `V` of
cardinality `n`. -/
theorem hasSpanningBipartiteKConnected_of_spanningBipartiteConnectivity_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k n s : ℕ} (hcard : Fintype.card V = n)
    (hs : spanningBipartiteConnectivity k n ≤ s) (hG : G.IsVertexConnected s) :
    HasSpanningBipartiteKConnected G k := by
  let σ : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let G' : SimpleGraph (Fin n) := G.comap σ.symm
  let e : G ≃g G' :=
    { σ with
      map_rel_iff' := by
        intro x y
        change G.Adj (σ.symm (σ x)) (σ.symm (σ y)) ↔ G.Adj x y
        simp }
  have hG' : G'.IsVertexConnected s := e.isVertexConnected_iff.mpr hG
  exact (hasSpanningBipartiteKConnected_congr e).mpr
    ((spanningBipartiteConnectivity_le_iff.mp hs) G' hG')

/-- Every $f(k, |V|)$-vertex-connected graph on a finite vertex type $V$ contains a spanning
bipartite $k$-vertex-connected subgraph. -/
theorem hasSpanningBipartiteKConnected_of_isVertexConnected {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsVertexConnected (spanningBipartiteConnectivity k (Fintype.card V))) :
    HasSpanningBipartiteKConnected G k :=
  hasSpanningBipartiteKConnected_of_spanningBipartiteConnectivity_le rfl le_rfl hG

/-! ### Elementary bounds on $f(k, n)$ -/

/-- Any $(|V| - 1)$-vertex-connected simple graph on a finite vertex type $V$ is the complete
graph. -/
theorem eq_top_of_isVertexConnected_card_sub_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected (Fintype.card V - 1 : ℕ)) : G = ⊤ := by
  classical
  ext u v
  simp only [SimpleGraph.top_adj]
  refine ⟨G.ne_of_adj, fun huv ↦ ?_⟩
  have htwo : 2 ≤ Fintype.card V := by
    have hcard : ({u, v} : Finset V).card ≤ (Finset.univ : Finset V).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_pair huv, Finset.card_univ] at hcard
    exact hcard
  let X : Finset V := Finset.univ \ {u, v}
  have hXcard : X.card = Fintype.card V - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_pair huv]
  have hXlt : ((X : Set V).encard : ℕ∞) < (Fintype.card V - 1 : ℕ) := by
    rw [Set.encard_coe_eq_coe_finsetCard, hXcard, Nat.cast_lt]
    omega
  have huX : u ∉ (X : Set V) := by simp [X]
  have hvX : v ∉ (X : Set V) := by simp [X]
  obtain ⟨p, hp⟩ := SimpleGraph.isVertexReachable_iff_exists_walk.mp
    (hG.isVertexReachable u v) hXlt huX hvX
  cases p with
  | nil => exact (huv rfl).elim
  | @cons _ w _ hadj rest =>
    have hw_not_X : w ∉ X := hp w (List.mem_cons_of_mem u rest.start_mem_support)
    have hw_uv : w = u ∨ w = v := by
      simp only [X, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_not] at hw_not_X
      exact hw_not_X
    rcases hw_uv with rfl | rfl
    · exact (hadj.ne rfl).elim
    · exact hadj

/-- For integers $k \ge 1$ and $n \ge 2k$, $f(k, n) \le n - 1$, witnessed on $K_n$ by the spanning
complete bipartite graph $K_{k, n - k}$. -/
theorem spanningBipartiteConnectivity_le_sub_one {k n : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    spanningBipartiteConnectivity k n ≤ n - 1 := by
  rw [spanningBipartiteConnectivity_le_iff]
  intro G hG
  have hG' : G.IsVertexConnected (Fintype.card (Fin n) - 1 : ℕ) := by simpa using hG
  have htop : G = ⊤ := eq_top_of_isVertexConnected_card_sub_one hG'
  subst htop
  let A : Set (Fin n) := {i : Fin n | i.1 < k}
  let H : SimpleGraph (Fin n) := (⊤ : SimpleGraph (Fin n)).between A Aᶜ
  refine hasSpanningBipartiteKConnected_iff.mpr ⟨H, le_top, ?_, ?_⟩
  · exact SimpleGraph.between_isBipartite disjoint_compl_right
  · rw [isVertexConnected_iff_card_and_induce_connected H hk, Fintype.card_fin]
    refine ⟨by omega, fun X hX ↦ ?_⟩
    let Afin : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < k
    let Bfin : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ k ≤ i.1
    have hAfin_card : Afin.card = k := by
      have hbij : Afin = (Finset.univ : Finset (Fin k)).map
          ⟨Fin.castLE (by omega), Fin.castLE_injective (by omega)⟩ := by
        ext i
        simp only [Afin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
      rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hdisjAB : Disjoint Afin Bfin := by
      rw [Finset.disjoint_left]
      intro i hiA hiB
      simp only [Afin, Bfin, Finset.mem_filter, Finset.mem_univ, true_and] at hiA hiB
      omega
    have hunionAB : Afin ∪ Bfin = Finset.univ := by
      ext i
      simp only [Afin, Bfin, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (lt_or_ge i.1 k)
    have hBfin_card : Bfin.card = n - k := by
      have hsum := Finset.card_union_of_disjoint hdisjAB
      rw [hunionAB, Finset.card_univ, Fintype.card_fin, hAfin_card] at hsum
      omega
    obtain ⟨a₀, ha₀A, ha₀X⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := X) (t := Afin) (by omega)
    obtain ⟨b₀, hb₀B, hb₀X⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := X) (t := Bfin) (by omega)
    have ha₀_lt : a₀.1 < k := (Finset.mem_filter.mp ha₀A).2
    have hb₀_ge : k ≤ b₀.1 := (Finset.mem_filter.mp hb₀B).2
    have hadj_a₀b₀ : H.Adj a₀ b₀ := by
      refine ⟨(SimpleGraph.top_adj _ _).mpr fun h ↦ by subst h; omega, Or.inl ⟨ha₀_lt, ?_⟩⟩
      change ¬ b₀.1 < k
      omega
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨a₀, ha₀X⟩, fun y ↦ ?_⟩
    by_cases hy : y.1.1 < k
    · have hadj_b₀y : H.Adj b₀ y.1 := by
        refine ⟨(SimpleGraph.top_adj _ _).mpr fun h ↦ by subst h; omega, Or.inr ⟨?_, hy⟩⟩
        change ¬ b₀.1 < k
        omega
      exact (SimpleGraph.Adj.reachable (G := H.induce (X : Set (Fin n))ᶜ) (u := ⟨a₀, ha₀X⟩)
        (v := ⟨b₀, hb₀X⟩) hadj_a₀b₀).trans (SimpleGraph.Adj.reachable hadj_b₀y)
    · obtain rfl | hne := eq_or_ne y.1 a₀
      · exact .rfl
      · have hadj_a₀y : H.Adj a₀ y.1 :=
          ⟨(SimpleGraph.top_adj _ _).mpr hne.symm, Or.inl ⟨ha₀_lt, hy⟩⟩
        exact SimpleGraph.Adj.reachable hadj_a₀y

/-- For every $n \ge 2$, a spanning tree witnesses $f(1, n) \le 1$ and the edgeless graph witnesses
$f(1, n) \ge 1$, so $f(1, n) = 1$. -/
theorem spanningBipartiteConnectivity_one {n : ℕ} (hn : 2 ≤ n) :
    spanningBipartiteConnectivity 1 n = 1 := by
  apply le_antisymm
  · rw [spanningBipartiteConnectivity_le_iff]
    intro G hG
    rw [Nat.cast_one, SimpleGraph.isVertexConnected_one] at hG
    rcases hG with ⟨hconn, hnt⟩
    obtain ⟨T, hTG, hT⟩ := hconn.exists_isTree_le
    exact hasSpanningBipartiteKConnected_iff.mpr ⟨T, hTG, hT.isBipartite, by
      rw [Nat.cast_one, SimpleGraph.isVertexConnected_one]
      exact ⟨hT.connected, hnt⟩⟩
  · by_contra! hlt
    have hle0 : spanningBipartiteConnectivity 1 n ≤ 0 := by omega
    have hbot_conn : (⊥ : SimpleGraph (Fin n)).IsVertexConnected (0 : ℕ) := by
      rw [Nat.cast_zero, SimpleGraph.isVertexConnected_zero]
      exact ⟨⟨0, by omega⟩⟩
    obtain ⟨H, hHbot, -, hH1⟩ :=
      hasSpanningBipartiteKConnected_iff.mp
        ((spanningBipartiteConnectivity_le_iff.mp hle0) ⊥ hbot_conn)
    have hHeq : H = ⊥ := le_bot_iff.mp hHbot
    subst hHeq
    rw [Nat.cast_one, SimpleGraph.isVertexConnected_one] at hH1
    have hreach : (⊥ : SimpleGraph (Fin n)).Reachable ⟨0, by omega⟩ ⟨1, by omega⟩ :=
      hH1.1 ⟨0, by omega⟩ ⟨1, by omega⟩
    rw [SimpleGraph.reachable_bot] at hreach
    simp at hreach

/-! ### Merging and absorbing bipartite $k$-connected subgraphs -/

/-- Auxiliary cross-class merging lemma when all edges of the matching `M` lie in
$E_G(A_1, B_2) \cup E_G(B_1, A_2)$. -/
private theorem hasSpanningBipartiteKConnected_union_of_matching_aux {V : Type*}
    {G : SimpleGraph V} {H₁ H₂ M : G.Subgraph} {A₁ B₁ A₂ B₂ : Set V} {k : ℕ}
    (hdisj : Disjoint H₁.verts H₂.verts)
    (hH₁conn : H₁.coe.IsVertexConnected k) (hH₂conn : H₂.coe.IsVertexConnected k)
    (hAB₁ : Disjoint A₁ B₁) (hU₁ : A₁ ∪ B₁ = H₁.verts)
    (hbip₁ : ∀ ⦃u v⦄, H₁.Adj u v → (u ∈ A₁ ∧ v ∈ B₁) ∨ (u ∈ B₁ ∧ v ∈ A₁))
    (hAB₂ : Disjoint A₂ B₂) (hU₂ : A₂ ∪ B₂ = H₂.verts)
    (hbip₂ : ∀ ⦃u v⦄, H₂.Adj u v → (u ∈ A₂ ∧ v ∈ B₂) ∨ (u ∈ B₂ ∧ v ∈ A₂))
    (hM : M.IsMatching) (hkM : (k : ℕ∞) ≤ M.edgeSet.encard)
    (hMcross : M.edgeSet ⊆ (G.between A₁ B₂).edgeSet ∪ (G.between B₁ A₂).edgeSet) :
    HasSpanningBipartiteKConnected (G.induce (H₁.verts ∪ H₂.verts)) k := by
  let W : Set V := H₁.verts ∪ H₂.verts
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · rw [Nat.cast_zero] at hH₁conn
    have hne₁ : Nonempty H₁.verts := SimpleGraph.isVertexConnected_zero.mp hH₁conn
    have hneW : Nonempty ↥W := ⟨⟨hne₁.some.1, Or.inl hne₁.some.2⟩⟩
    exact hasSpanningBipartiteKConnected_iff.mpr
      ⟨⊥, bot_le, SimpleGraph.IsBipartite.bot _, by
        rw [Nat.cast_zero, SimpleGraph.isVertexConnected_zero]
        exact hneW⟩
  let K : SimpleGraph V := H₁.spanningCoe ⊔ H₂.spanningCoe ⊔ M.spanningCoe
  let H : SimpleGraph ↥W := K.induce W
  have hHG : H ≤ G.induce W := by
    refine SimpleGraph.comap_monotone _ ?_
    exact sup_le (sup_le H₁.spanningCoe_le H₂.spanningCoe_le) M.spanningCoe_le
  have hKbip : K.IsBipartiteWith (A₁ ∪ A₂) (B₁ ∪ B₂) := by
    have hA₁H₁ : A₁ ⊆ H₁.verts := hU₁ ▸ Set.subset_union_left
    have hB₁H₁ : B₁ ⊆ H₁.verts := hU₁ ▸ Set.subset_union_right
    have hA₂H₂ : A₂ ⊆ H₂.verts := hU₂ ▸ Set.subset_union_left
    have hB₂H₂ : B₂ ⊆ H₂.verts := hU₂ ▸ Set.subset_union_right
    refine ⟨(hAB₁.union_left (hdisj.symm.mono hA₂H₂ hB₁H₁)).union_right
      ((hdisj.mono hA₁H₁ hB₂H₂).union_left hAB₂), fun u v hadj ↦ ?_⟩
    simp only [K, SimpleGraph.sup_adj, SimpleGraph.Subgraph.spanningCoe_adj] at hadj
    rcases hadj with (h1 | h2) | hm
    · rcases hbip₁ h1 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      exacts [Or.inl ⟨Or.inl hu, Or.inl hv⟩, Or.inr ⟨Or.inl hu, Or.inl hv⟩]
    · rcases hbip₂ h2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      exacts [Or.inl ⟨Or.inr hu, Or.inr hv⟩, Or.inr ⟨Or.inr hu, Or.inr hv⟩]
    · rcases hMcross (M.mem_edgeSet.mpr hm) with hc1 | hc2
      · rcases hc1.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
        exacts [Or.inl ⟨Or.inl hu, Or.inr hv⟩, Or.inr ⟨Or.inr hu, Or.inl hv⟩]
      · rcases hc2.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
        exacts [Or.inr ⟨Or.inl hu, Or.inr hv⟩, Or.inl ⟨Or.inr hu, Or.inl hv⟩]
  have hHbip : H.IsBipartite := by
    obtain ⟨c⟩ := hKbip.isBipartite
    exact ⟨c.comp (SimpleGraph.Embedding.induce W).toHom⟩
  refine hasSpanningBipartiteKConnected_iff.mpr ⟨H, hHG, hHbip, ?_⟩
  rw [SimpleGraph.isVertexConnected_iff]
  refine ⟨hH₁conn.add_one_le_card.trans
    (ENat.card_le_card_of_injective (Set.inclusion_injective Set.subset_union_left)), fun s hs ↦ ?_⟩
  classical
  let S : Set V := Subtype.val '' s
  have hS_lt : S.encard < (k : ℕ∞) := by rwa [Subtype.val_injective.encard_image]
  -- At least one edge of the matching `M` avoids `S`.
  obtain ⟨w₁, w₂, hw₁H₁, hw₂H₂, hMw₁w₂, hw₁S, hw₂S⟩ :
      ∃ w₁ w₂, w₁ ∈ H₁.verts ∧ w₂ ∈ H₂.verts ∧ M.Adj w₁ w₂ ∧ w₁ ∉ S ∧ w₂ ∉ S := by
    have hex : ∃ u v, M.Adj u v ∧ u ∉ S ∧ v ∉ S := by
      by_contra! hall
      let g : V → Sym2 V := fun x ↦
        if hx : x ∈ M.verts then (hM.toEdge ⟨x, hx⟩ : Sym2 V) else s(x, x)
      have hsub : M.edgeSet ⊆ g '' S := by
        intro e he
        induction e using Sym2.ind with | _ u v =>
        have huv : M.Adj u v := he
        by_cases huS : u ∈ S
        · exact ⟨u, huS, by simp [g, huv.fst_mem, hM.toEdge_eq_of_adj huv]⟩
        · exact ⟨v, hall u v huv huS,
            by simp [g, huv.snd_mem, hM.toEdge_eq_of_adj huv.symm, Sym2.eq_swap]⟩
      exact (hkM.trans ((Set.encard_le_encard hsub).trans (Set.encard_image_le g S))).not_gt hS_lt
    obtain ⟨u, v, huv, huS, hvS⟩ := hex
    have hA₁H₁ : A₁ ⊆ H₁.verts := hU₁ ▸ Set.subset_union_left
    have hB₁H₁ : B₁ ⊆ H₁.verts := hU₁ ▸ Set.subset_union_right
    have hA₂H₂ : A₂ ⊆ H₂.verts := hU₂ ▸ Set.subset_union_left
    have hB₂H₂ : B₂ ⊆ H₂.verts := hU₂ ▸ Set.subset_union_right
    rcases hMcross (M.mem_edgeSet.mpr huv) with hc1 | hc2
    · rcases hc1.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact ⟨u, v, hA₁H₁ hu, hB₂H₂ hv, huv, huS, hvS⟩
      · exact ⟨v, u, hA₁H₁ hv, hB₂H₂ hu, huv.symm, hvS, huS⟩
    · rcases hc2.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact ⟨u, v, hB₁H₁ hu, hA₂H₂ hv, huv, huS, hvS⟩
      · exact ⟨v, u, hB₁H₁ hv, hA₂H₂ hu, huv.symm, hvS, huS⟩
  let s₁ : Set ↥H₁.verts := Subtype.val ⁻¹' S
  let s₂ : Set ↥H₂.verts := Subtype.val ⁻¹' S
  have hpre₁ : (H₁.coe.induce s₁ᶜ).Preconnected :=
    (SimpleGraph.isVertexConnected_iff.mp hH₁conn).2
      ((Set.encard_preimage_val_le_encard_right H₁.verts S).trans_lt hS_lt)
  have hpre₂ : (H₂.coe.induce s₂ᶜ).Preconnected :=
    (SimpleGraph.isVertexConnected_iff.mp hH₂conn).2
      ((Set.encard_preimage_val_le_encard_right H₂.verts S).trans_lt hS_lt)
  let φ₁ : H₁.coe.induce s₁ᶜ →g H.induce sᶜ :=
    { toFun z := ⟨⟨z.1.1, Or.inl z.1.2⟩, fun hzs ↦ z.2 ⟨_, hzs, rfl⟩⟩
      map_rel' hadj := Or.inl (Or.inl hadj) }
  let φ₂ : H₂.coe.induce s₂ᶜ →g H.induce sᶜ :=
    { toFun z := ⟨⟨z.1.1, Or.inr z.1.2⟩, fun hzs ↦ z.2 ⟨_, hzs, rfl⟩⟩
      map_rel' hadj := Or.inl (Or.inr hadj) }
  let z₁ : ↥(s₁ᶜ : Set ↥H₁.verts) := ⟨⟨w₁, hw₁H₁⟩, hw₁S⟩
  let z₂ : ↥(s₂ᶜ : Set ↥H₂.verts) := ⟨⟨w₂, hw₂H₂⟩, hw₂S⟩
  have hadj_bridge : (H.induce sᶜ).Adj (φ₁ z₁) (φ₂ z₂) := Or.inr hMw₁w₂
  have hreach_z₁ : ∀ x : ↥(sᶜ : Set ↥W), (H.induce sᶜ).Reachable (φ₁ z₁) x := fun x ↦ by
    rcases x.1.2 with hx1 | hx2
    · let x₁ : ↥(s₁ᶜ : Set ↥H₁.verts) :=
        ⟨⟨x.1.1, hx1⟩, fun ⟨y, hys, hyval⟩ ↦ x.2 (Subtype.ext hyval ▸ hys)⟩
      have heq : φ₁ x₁ = x := by ext; rfl
      exact heq ▸ (hpre₁ z₁ x₁).map φ₁
    · let x₂ : ↥(s₂ᶜ : Set ↥H₂.verts) :=
        ⟨⟨x.1.1, hx2⟩, fun ⟨y, hys, hyval⟩ ↦ x.2 (Subtype.ext hyval ▸ hys)⟩
      have heq : φ₂ x₂ = x := by ext; rfl
      exact hadj_bridge.reachable.trans (heq ▸ (hpre₂ z₂ x₂).map φ₂)
  exact fun x y ↦ (hreach_z₁ x).symm.trans (hreach_z₁ y)

/-- If $H_1$ and $H_2$ are vertex-disjoint bipartite $k$-vertex-connected subgraphs of $G$ with
bipartitions $(A_1, B_1)$ and $(A_2, B_2)$, and $G$ contains a matching $M$ of size at least $k$
whose edges all lie in $E_G(A_1, B_2) \cup E_G(B_1, A_2)$ or all lie in
$E_G(A_1, A_2) \cup E_G(B_1, B_2)$, then $G[V(H_1) \cup V(H_2)]$ has a spanning bipartite
$k$-vertex-connected subgraph. -/
theorem hasSpanningBipartiteKConnected_union_of_matching {V : Type*} {G : SimpleGraph V}
    {H₁ H₂ M : G.Subgraph} {A₁ B₁ A₂ B₂ : Set V} {k : ℕ}
    (hdisj : Disjoint H₁.verts H₂.verts)
    (hH₁conn : H₁.coe.IsVertexConnected k) (hH₂conn : H₂.coe.IsVertexConnected k)
    (hAB₁ : Disjoint A₁ B₁) (hU₁ : A₁ ∪ B₁ = H₁.verts)
    (hbip₁ : ∀ ⦃u v⦄, H₁.Adj u v → (u ∈ A₁ ∧ v ∈ B₁) ∨ (u ∈ B₁ ∧ v ∈ A₁))
    (hAB₂ : Disjoint A₂ B₂) (hU₂ : A₂ ∪ B₂ = H₂.verts)
    (hbip₂ : ∀ ⦃u v⦄, H₂.Adj u v → (u ∈ A₂ ∧ v ∈ B₂) ∨ (u ∈ B₂ ∧ v ∈ A₂))
    (hM : M.IsMatching) (hkM : (k : ℕ∞) ≤ M.edgeSet.encard)
    (hMcross : M.edgeSet ⊆ (G.between A₁ B₂).edgeSet ∪ (G.between B₁ A₂).edgeSet ∨
      M.edgeSet ⊆ (G.between A₁ A₂).edgeSet ∪ (G.between B₁ B₂).edgeSet) :
    HasSpanningBipartiteKConnected (G.induce (H₁.verts ∪ H₂.verts)) k := by
  rcases hMcross with hcross | hcross
  · exact hasSpanningBipartiteKConnected_union_of_matching_aux hdisj hH₁conn hH₂conn
      hAB₁ hU₁ hbip₁ hAB₂ hU₂ hbip₂ hM hkM hcross
  · exact hasSpanningBipartiteKConnected_union_of_matching_aux hdisj hH₁conn hH₂conn
      hAB₁ hU₁ hbip₁ hAB₂.symm (Set.union_comm B₂ A₂ ▸ hU₂)
      (fun u v huv ↦ (hbip₂ huv).symm) hM hkM hcross

/-- Lift a subgraph `H ≤ G.induce s` on a subtype `↥s` to a `Subgraph` of `G` with vertex set
`s`. -/
private def liftInducedSubgraph {V : Type*} {G : SimpleGraph V} {s : Set V}
    (H : SimpleGraph ↥s) (hHG : H ≤ G.induce s) : G.Subgraph where
  verts := s
  Adj u v := ∃ (hu : u ∈ s) (hv : v ∈ s), H.Adj ⟨u, hu⟩ ⟨v, hv⟩
  adj_sub := fun ⟨_, _, hadj⟩ ↦ hHG hadj
  edge_vert := fun ⟨hu, _, _⟩ ↦ hu
  symm.symm := fun _ _ ⟨hu, hv, hadj⟩ ↦ ⟨hv, hu, hadj.symm⟩

private theorem coe_liftInducedSubgraph {V : Type*} {G : SimpleGraph V} {s : Set V}
    (H : SimpleGraph ↥s) (hHG : H ≤ G.induce s) :
    (liftInducedSubgraph H hHG).coe = H := by
  ext a b
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨a.2, b.2, h⟩⟩

/-- `Finset` specialization of `hasSpanningBipartiteKConnected_union_of_matching` for disjoint
finite vertex sets `V₁, V₂` supporting bipartite `k`-vertex-connected graphs and a cross-class
matching edge finset `M` of cardinality at least `k`. -/
theorem hasSpanningBipartiteKConnected_finset_union_of_matching {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {V₁ V₂ A₁ B₁ A₂ B₂ : Finset V}
    {H₁ : SimpleGraph ↥(V₁ : Set V)} {H₂ : SimpleGraph ↥(V₂ : Set V)}
    {M : Finset (Sym2 V)} {k : ℕ}
    (hdisj : Disjoint V₁ V₂)
    (hH₁G : H₁ ≤ G.induce (V₁ : Set V)) (hH₁conn : H₁.IsVertexConnected k)
    (hH₂G : H₂ ≤ G.induce (V₂ : Set V)) (hH₂conn : H₂.IsVertexConnected k)
    (hAB₁ : Disjoint A₁ B₁) (hU₁ : A₁ ∪ B₁ = V₁)
    (hbip₁ : ∀ ⦃u v : ↥(V₁ : Set V)⦄, H₁.Adj u v →
      ((u : V) ∈ A₁ ∧ (v : V) ∈ B₁) ∨ ((u : V) ∈ B₁ ∧ (v : V) ∈ A₁))
    (hAB₂ : Disjoint A₂ B₂) (hU₂ : A₂ ∪ B₂ = V₂)
    (hbip₂ : ∀ ⦃u v : ↥(V₂ : Set V)⦄, H₂.Adj u v →
      ((u : V) ∈ A₂ ∧ (v : V) ∈ B₂) ∨ ((u : V) ∈ B₂ ∧ (v : V) ∈ A₂))
    (hMG : M ⊆ G.edgeFinset) (hkM : k ≤ M.card)
    (hMdisj : ∀ ⦃e₁⦄, e₁ ∈ M → ∀ ⦃e₂⦄, e₂ ∈ M → ∀ ⦃x⦄, x ∈ e₁ → x ∈ e₂ → e₁ = e₂)
    (hMcross : (∀ e ∈ M, (∃ a ∈ A₁, ∃ b ∈ B₂, e = s(a, b)) ∨ (∃ b ∈ B₁, ∃ a ∈ A₂, e = s(b, a))) ∨
      (∀ e ∈ M, (∃ a ∈ A₁, ∃ a' ∈ A₂, e = s(a, a')) ∨ (∃ b ∈ B₁, ∃ b' ∈ B₂, e = s(b, b')))) :
    HasSpanningBipartiteKConnected (G.induce ((V₁ ∪ V₂ : Finset V) : Set V)) k := by
  let H₁' : G.Subgraph := liftInducedSubgraph H₁ hH₁G
  let H₂' : G.Subgraph := liftInducedSubgraph H₂ hH₂G
  let M' : G.Subgraph :=
    { verts := {v : V | ∃ e ∈ M, v ∈ e}
      Adj u v := s(u, v) ∈ M
      adj_sub := fun huv ↦ SimpleGraph.mem_edgeFinset.mp (hMG huv)
      edge_vert := fun {u v} huv ↦ ⟨s(u, v), huv, Sym2.mem_mk_left u v⟩
      symm.symm := fun u v huv ↦ by rwa [Sym2.eq_swap] }
  have hM'edgeSet : M'.edgeSet = (M : Set (Sym2 V)) := Set.ext (Sym2.ind fun _ _ ↦ Iff.rfl)
  have hM'uniq : ∀ {v w₁ w₂ : V}, s(v, w₁) ∈ M → s(v, w₂) ∈ M → w₁ = w₂ := fun h₁ h₂ ↦ by
    have heq := hMdisj h₁ h₂ (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
    rcases Sym2.eq_iff.mp heq with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact ((SimpleGraph.mem_edgeFinset.mp (hMG h₁)).ne rfl).elim
  have hM'match : M'.IsMatching := by
    rintro v ⟨e, heM, hve⟩
    induction e using Sym2.ind with | _ a b =>
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    · exact ⟨b, heM, fun _ hy ↦ hM'uniq hy heM⟩
    · have heM' : s(v, a) ∈ M := by rwa [Sym2.eq_swap]
      exact ⟨a, heM', fun _ hy ↦ hM'uniq hy heM'⟩
  have hkM' : (k : ℕ∞) ≤ M'.edgeSet.encard := by
    rw [hM'edgeSet, Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hkM
  have hM'cross : M'.edgeSet ⊆ (G.between (A₁ : Set V) (B₂ : Set V)).edgeSet ∪
        (G.between (B₁ : Set V) (A₂ : Set V)).edgeSet ∨
      M'.edgeSet ⊆ (G.between (A₁ : Set V) (A₂ : Set V)).edgeSet ∪
        (G.between (B₁ : Set V) (B₂ : Set V)).edgeSet := by
    rcases hMcross with hc1 | hc2
    · refine Or.inl fun e he ↦ ?_
      have heM : e ∈ M := Finset.mem_coe.mp (hM'edgeSet ▸ he)
      have heG : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (hMG heM)
      rcases hc1 e heM with ⟨a, ha, b, hb, rfl⟩ | ⟨b, hb, a, ha, rfl⟩
      · exact Or.inl ⟨heG, Or.inl ⟨ha, hb⟩⟩
      · exact Or.inr ⟨heG, Or.inl ⟨hb, ha⟩⟩
    · refine Or.inr fun e he ↦ ?_
      have heM : e ∈ M := Finset.mem_coe.mp (hM'edgeSet ▸ he)
      have heG : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (hMG heM)
      rcases hc2 e heM with ⟨a, ha, a', ha', rfl⟩ | ⟨b, hb, b', hb', rfl⟩
      · exact Or.inl ⟨heG, Or.inl ⟨ha, ha'⟩⟩
      · exact Or.inr ⟨heG, Or.inl ⟨hb, hb'⟩⟩
  rw [Finset.coe_union]
  exact hasSpanningBipartiteKConnected_union_of_matching
    (H₁ := H₁') (H₂ := H₂') (M := M')
    (Finset.disjoint_coe.mpr hdisj)
    (coe_liftInducedSubgraph H₁ hH₁G ▸ hH₁conn) (coe_liftInducedSubgraph H₂ hH₂G ▸ hH₂conn)
    (Finset.disjoint_coe.mpr hAB₁) (by rw [← Finset.coe_union, hU₁]; rfl)
    (fun _ _ ⟨_, _, hadj⟩ ↦ hbip₁ hadj)
    (Finset.disjoint_coe.mpr hAB₂) (by rw [← Finset.coe_union, hU₂]; rfl)
    (fun _ _ ⟨_, _, hadj⟩ ↦ hbip₂ hadj) hM'match hkM' hM'cross

private theorem isVertexConnected_of_induce_compl_singleton {V : Type*} {G : SimpleGraph V}
    {v : V} {k : ℕ} (hcompl : (G.induce ({v}ᶜ : Set V)).IsVertexConnected k)
    (hk : (k : ℕ∞) ≤ (G.neighborSet v).encard) :
    G.IsVertexConnected k := by
  rw [SimpleGraph.isVertexConnected_iff]
  refine ⟨hcompl.add_one_le_card.trans (ENat.card_le_card_of_injective Subtype.val_injective),
    fun s hs ↦ ?_⟩
  let s' : Set ↥({v}ᶜ : Set V) := Subtype.val ⁻¹' s
  have hpre : ((G.induce ({v}ᶜ : Set V)).induce s'ᶜ).Preconnected :=
    (SimpleGraph.isVertexConnected_iff.mp hcompl).2
      ((Set.encard_preimage_val_le_encard_right ({v}ᶜ) s).trans_lt hs)
  let φ : (G.induce ({v}ᶜ : Set V)).induce s'ᶜ →g G.induce sᶜ :=
    { toFun z := ⟨z.1.1, fun hzs ↦ z.2 hzs⟩
      map_rel' hadj := hadj }
  by_cases hvs : v ∈ s
  · intro x y
    have hxv : x.1 ≠ v := fun h ↦ x.2 (h ▸ hvs)
    have hyv : y.1 ≠ v := fun h ↦ y.2 (h ▸ hvs)
    let x' : ↥(s'ᶜ : Set ↥({v}ᶜ : Set V)) := ⟨⟨x.1, hxv⟩, x.2⟩
    let y' : ↥(s'ᶜ : Set ↥({v}ᶜ : Set V)) := ⟨⟨y.1, hyv⟩, y.2⟩
    exact (hpre x' y').map φ
  · have hne : (G.neighborSet v \ s).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      exact (hk.trans (Set.encard_le_encard hempty)).not_gt hs
    obtain ⟨u, huN, hus⟩ := hne
    have huv : u ≠ v := (G.ne_of_adj huN).symm
    let u₀ : ↥sᶜ := ⟨u, hus⟩
    let v₀ : ↥sᶜ := ⟨v, hvs⟩
    let u₀' : ↥(s'ᶜ : Set ↥({v}ᶜ : Set V)) := ⟨⟨u, huv⟩, hus⟩
    have hadj_vu : (G.induce sᶜ).Adj v₀ u₀ := huN
    have hreach_u₀ : ∀ z : ↥sᶜ, (G.induce sᶜ).Reachable u₀ z := fun z ↦ by
      by_cases hzv : z.1 = v
      · have hz_eq : z = v₀ := Subtype.ext hzv
        exact hz_eq ▸ hadj_vu.symm.reachable
      · let z' : ↥(s'ᶜ : Set ↥({v}ᶜ : Set V)) := ⟨⟨z.1, hzv⟩, z.2⟩
        exact (hpre u₀' z').map φ
    exact fun x y ↦ (hreach_u₀ x).symm.trans (hreach_u₀ y)

/-- Auxiliary vertex-absorption lemma when `v` has at least `k` neighbors in the second color class
`B` of `H`. -/
private theorem hasSpanningBipartiteKConnected_insert_of_neighbors_aux {V : Type*}
    {G : SimpleGraph V} {H : G.Subgraph} {A B : Set V} {v : V} {k : ℕ}
    (hHconn : H.coe.IsVertexConnected k)
    (hAB : Disjoint A B) (hU : A ∪ B = H.verts)
    (hbip : ∀ ⦃x y⦄, H.Adj x y → (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A))
    (hv : v ∉ H.verts) (hkN : (k : ℕ∞) ≤ {u ∈ B | G.Adj v u}.encard) :
    HasSpanningBipartiteKConnected (G.induce (H.verts ∪ {v})) k := by
  let W : Set V := H.verts ∪ {v}
  have hvB : v ∉ B := fun hvB ↦ hv (hU ▸ Set.mem_union_right A hvB)
  let H' : SimpleGraph ↥W :=
    { Adj x y := H.Adj x.1 y.1 ∨
        (x.1 = v ∧ y.1 ∈ B ∧ G.Adj v y.1) ∨
        (y.1 = v ∧ x.1 ∈ B ∧ G.Adj v x.1)
      symm.symm := fun _ _ hxy ↦ by
        rcases hxy with h | h | h
        exacts [Or.inl h.symm, Or.inr (Or.inr h), Or.inr (Or.inl h)]
      loopless.irrefl := fun _ hx ↦ by
        rcases hx with h | ⟨hxv, _, hadj⟩ | ⟨hxv, _, hadj⟩
        exacts [H.loopless.irrefl _ h, G.loopless.irrefl _ (hxv ▸ hadj),
          G.loopless.irrefl _ (hxv ▸ hadj)] }
  have hH'G : H' ≤ G.induce W := fun x y hxy ↦ by
    change G.Adj x.1 y.1
    rcases hxy with h | ⟨hxv, -, hadj⟩ | ⟨hyv, -, hadj⟩
    exacts [H.adj_sub h, hxv.symm ▸ hadj, hyv.symm ▸ hadj.symm]
  have hH'bip : H'.IsBipartiteWith {x : ↥W | x.1 ∈ A ∪ {v}} {x : ↥W | x.1 ∈ B} := by
    refine ⟨Set.disjoint_left.mpr ?_, fun x y hxy ↦ ?_⟩
    · rintro x (hxA | hxv) hxB
      exacts [Set.disjoint_left.mp hAB hxA hxB, hvB (hxv ▸ hxB)]
    · rcases hxy with h | ⟨hx, hyB, -⟩ | ⟨hy, hxB, -⟩
      · rcases hbip h with ⟨hxA, hyB⟩ | ⟨hxB, hyA⟩
        exacts [Or.inl ⟨Or.inl hxA, hyB⟩, Or.inr ⟨hxB, Or.inl hyA⟩]
      · exact Or.inl ⟨Or.inr hx, hyB⟩
      · exact Or.inr ⟨hxB, Or.inr hy⟩
  let vW : ↥W := ⟨v, Or.inr rfl⟩
  let e : H'.induce ({vW}ᶜ : Set ↥W) ≃g H.coe :=
    { toFun z := ⟨z.1.1, z.1.2.resolve_right fun hzv ↦ z.2 (Subtype.ext hzv)⟩
      invFun y := ⟨⟨y.1, Or.inl y.2⟩, fun hy ↦ by
        have hyv : y.1 = v := congrArg Subtype.val hy
        exact hv (hyv ▸ y.2)⟩
      left_inv z := by ext; rfl
      right_inv y := by ext; rfl
      map_rel_iff' := fun {z₁ z₂} ↦ by
        have hz₁v : z₁.1.1 ≠ v := fun h ↦ z₁.2 (Subtype.ext h)
        have hz₂v : z₂.1.1 ≠ v := fun h ↦ z₂.2 (Subtype.ext h)
        change H.Adj z₁.1.1 z₂.1.1 ↔
          (H.Adj z₁.1.1 z₂.1.1 ∨ (z₁.1.1 = v ∧ z₂.1.1 ∈ B ∧ G.Adj v z₂.1.1) ∨
            (z₂.1.1 = v ∧ z₁.1.1 ∈ B ∧ G.Adj v z₁.1.1))
        simp [hz₁v, hz₂v] }
  have hcompl_conn : (H'.induce ({vW}ᶜ : Set ↥W)).IsVertexConnected k :=
    e.isVertexConnected_iff.mp hHconn
  have hN_eq : Subtype.val '' H'.neighborSet vW = {u ∈ B | G.Adj v u} := by
    ext u
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Set.mem_ofPred_eq]
    refine ⟨?_, fun ⟨huB, hadj⟩ ↦
      ⟨⟨u, Or.inl (hU ▸ Set.mem_union_right A huB)⟩, Or.inr (Or.inl ⟨rfl, huB, hadj⟩), rfl⟩⟩
    rintro ⟨y, hy, rfl⟩
    rcases hy with hH | ⟨-, hyB, hadj⟩ | ⟨-, -, hadj⟩
    exacts [(hv (H.edge_vert hH)).elim, ⟨hyB, hadj⟩, (G.loopless.irrefl v hadj).elim]
  have hk_deg : (k : ℕ∞) ≤ (H'.neighborSet vW).encard := by
    rwa [← Subtype.val_injective.encard_image, hN_eq]
  exact hasSpanningBipartiteKConnected_iff.mpr ⟨H', hH'G, hH'bip.isBipartite,
    isVertexConnected_of_induce_compl_singleton hcompl_conn hk_deg⟩

/-- If $H = (A, B)$ is a bipartite $k$-vertex-connected subgraph of $G$ and $v \notin V(H)$ has at
least $k$ neighbors in $A$ or at least $k$ neighbors in $B$, then $G[V(H) \cup \{v\}]$ has a
spanning bipartite $k$-vertex-connected subgraph. -/
theorem hasSpanningBipartiteKConnected_insert_of_neighbors {V : Type*} {G : SimpleGraph V}
    {H : G.Subgraph} {A B : Set V} {v : V} {k : ℕ}
    (hHconn : H.coe.IsVertexConnected k)
    (hAB : Disjoint A B) (hU : A ∪ B = H.verts)
    (hbip : ∀ ⦃x y⦄, H.Adj x y → (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A))
    (hv : v ∉ H.verts)
    (hkN : (k : ℕ∞) ≤ {u ∈ A | G.Adj v u}.encard ∨ (k : ℕ∞) ≤ {u ∈ B | G.Adj v u}.encard) :
    HasSpanningBipartiteKConnected (G.induce (H.verts ∪ {v})) k := by
  rcases hkN with hkA | hkB
  · exact hasSpanningBipartiteKConnected_insert_of_neighbors_aux hHconn hAB.symm
      (Set.union_comm B A ▸ hU) (fun x y hxy ↦ (hbip hxy).symm) hv hkA
  · exact hasSpanningBipartiteKConnected_insert_of_neighbors_aux hHconn hAB hU hbip hv hkB

/-- `Finset` specialization of `hasSpanningBipartiteKConnected_insert_of_neighbors` for a finite
vertex set `U` supporting a bipartite `k`-vertex-connected graph and an external vertex `v ∉ U`
with at least `k` neighbors in `A` or in `B`. -/
theorem hasSpanningBipartiteKConnected_finset_insert_of_neighbors {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U A B : Finset V}
    {H : SimpleGraph ↥(U : Set V)} {v : V} {k : ℕ}
    (hHG : H ≤ G.induce (U : Set V)) (hHconn : H.IsVertexConnected k)
    (hAB : Disjoint A B) (hU : A ∪ B = U)
    (hbip : ∀ ⦃x y : ↥(U : Set V)⦄, H.Adj x y →
      ((x : V) ∈ A ∧ (y : V) ∈ B) ∨ ((x : V) ∈ B ∧ (y : V) ∈ A))
    (hv : v ∉ U)
    (hkN : k ≤ (A.filter (G.Adj v ·)).card ∨ k ≤ (B.filter (G.Adj v ·)).card) :
    HasSpanningBipartiteKConnected (G.induce ((insert v U : Finset V) : Set V)) k := by
  let H' : G.Subgraph := liftInducedSubgraph H hHG
  have hkN' : (k : ℕ∞) ≤ {u ∈ (A : Set V) | G.Adj v u}.encard ∨
      (k : ℕ∞) ≤ {u ∈ (B : Set V) | G.Adj v u}.encard := by
    have hAeq : ({u ∈ (A : Set V) | G.Adj v u} : Set V) = ↑(A.filter (G.Adj v ·)) := by ext; simp
    have hBeq : ({u ∈ (B : Set V) | G.Adj v u} : Set V) = ↑(B.filter (G.Adj v ·)) := by ext; simp
    rw [hAeq, hBeq, Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard]
    exact hkN.imp (by exact_mod_cast id) (by exact_mod_cast id)
  have hset : ((insert v U : Finset V) : Set V) = H'.verts ∪ {v} := by
    rw [Finset.coe_insert, Set.insert_eq, Set.union_comm]; rfl
  rw [hset]
  exact hasSpanningBipartiteKConnected_insert_of_neighbors
    (H := H') (coe_liftInducedSubgraph H hHG ▸ hHconn)
    (Finset.disjoint_coe.mpr hAB) (by rw [← Finset.coe_union, hU]; rfl)
    (fun _ _ ⟨_, _, hadj⟩ ↦ hbip hadj) hv hkN'

/-! ### Finite bipartite boundary matching / vertex cover alternative -/

/-- Explicit characterization of a vertex cover of the boundary bipartite graph between `U` and its
complement. -/
theorem isVertexCover_between_compl_iff {V : Type*} {G : SimpleGraph V} {U C : Finset V} :
    (G.between (U : Set V) ((U : Set V)ᶜ)).IsVertexCover (C : Set V) ↔
      ∀ u ∈ U, ∀ w ∉ U, G.Adj u w → u ∈ C ∨ w ∈ C := by
  refine ⟨fun h u hu w hw hadj ↦ h ⟨hadj, Or.inl ⟨hu, hw⟩⟩, fun h x y hadj ↦ ?_⟩
  rcases hadj.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
  exacts [h x hx y hy hadj.1, (h y hy x hx hadj.1.symm).symm]

/-- **Boundary matching or vertex cover alternative.** For any finite simple graph $G$, subset
$U \subseteq V(G)$, and integer $d \le |U|$, either $E_G(U, V(G) \setminus U)$ contains a matching
$S$ of $d$ pairwise vertex-disjoint edges, or the boundary bipartite graph between $U$ and
$V(G) \setminus U$ admits a vertex cover $C$ of size strictly less than $d$. -/
theorem exists_boundary_matching_or_cover {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (U : Finset V) {d : ℕ} (hd : d ≤ U.card) :
    (∃ S : Finset (Sym2 V), S.card = d ∧ S ⊆ G.edgeFinset ∧
        (∀ e ∈ S, ∃ u ∈ U, ∃ w ∈ Finset.univ \ U, e = s(u, w)) ∧
        ∀ ⦃e₁⦄, e₁ ∈ S → ∀ ⦃e₂⦄, e₂ ∈ S → ∀ ⦃x⦄, x ∈ e₁ → x ∈ e₂ → e₁ = e₂) ∨
      ∃ C : Finset V, C.card < d ∧
        (G.between (U : Set V) ((U : Set V)ᶜ)).IsVertexCover (C : Set V) := by
  classical
  let W : Finset V := Finset.univ \ U
  let t : ↥U → Finset (↥W ⊕ Fin (U.card - d)) := fun u ↦
    (W.attach.filter fun w ↦ G.Adj u.1 w.1).map Function.Embedding.inl ∪
      Finset.univ.map Function.Embedding.inr
  by_cases hHall : ∀ s : Finset ↥U, s.card ≤ (s.biUnion t).card
  · obtain ⟨f, hf_inj, hf_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
    let U_left : Finset ↥U := Finset.univ.filter fun u : ↥U ↦ (f u).isLeft
    let U_right : Finset ↥U := Finset.univ.filter fun u : ↥U ↦ ¬ (f u).isLeft
    have hdisj_lr : Disjoint U_left U_right := Finset.disjoint_left.mpr fun u huL huR ↦
      (Finset.mem_filter.mp huR).2 (Finset.mem_filter.mp huL).2
    have hunion_lr : U_left ∪ U_right = Finset.univ := by
      ext u
      simp only [U_left, U_right, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (em _)
    have hsum_lr : U_left.card + U_right.card = U.card := by
      have h := Finset.card_union_of_disjoint hdisj_lr
      rwa [hunion_lr, Finset.card_univ, Fintype.card_coe, eq_comm] at h
    have hright_le : U_right.card ≤ U.card - d := by
      have hsub : U_right.image f ⊆ Finset.univ.map Function.Embedding.inr := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨u, huR, rfl⟩
        have hnotL : ¬ (f u).isLeft := (Finset.mem_filter.mp huR).2
        cases hfu : f u <;> simp_all
      have hcard_im := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ hf_inj, Finset.card_map, Finset.card_univ,
        Fintype.card_fin] at hcard_im
    obtain ⟨U₀, hU₀_sub, hU₀_card⟩ := Finset.exists_subset_card_eq (by omega : d ≤ U_left.card)
    let wOf : ↥U → V := fun u ↦ Sum.elim Subtype.val (fun _ ↦ u.1) (f u)
    have hwOf_spec : ∀ u ∈ U₀, wOf u ∈ W ∧ G.Adj u.1 (wOf u) := fun u hu₀ ↦ by
      have huL : (f u).isLeft := (Finset.mem_filter.mp (hU₀_sub hu₀)).2
      have hmem := hf_mem u
      cases hfu : f u with
      | inl w =>
        rw [hfu] at hmem
        simp only [t, Finset.mem_union, Finset.mem_map, Function.Embedding.inl_apply,
          Sum.inl.injEq, Function.Embedding.inr_apply, reduceCtorEq, and_false, exists_false,
          or_false, exists_eq_right, Finset.mem_filter, Finset.mem_attach, true_and] at hmem
        exact ⟨by simp [wOf, hfu], by simpa [wOf, hfu] using hmem⟩
      | inr j => rw [hfu] at huL; simp at huL
    have hwOf_mem : ∀ u ∈ U₀, wOf u ∈ W := fun u hu ↦ (hwOf_spec u hu).1
    have hwOf_adj : ∀ u ∈ U₀, G.Adj u.1 (wOf u) := fun u hu ↦ (hwOf_spec u hu).2
    have hwOf_inj : ∀ u₁ ∈ U₀, ∀ u₂ ∈ U₀, wOf u₁ = wOf u₂ → u₁ = u₂ := fun u₁ hu₁ u₂ hu₂ heq ↦ by
      have hu₁L : (f u₁).isLeft := (Finset.mem_filter.mp (hU₀_sub hu₁)).2
      have hu₂L : (f u₂).isLeft := (Finset.mem_filter.mp (hU₀_sub hu₂)).2
      cases h1 : f u₁ with
      | inr _ => simp_all
      | inl w₁ =>
        cases h2 : f u₂ with
        | inr _ => simp_all
        | inl w₂ =>
          have hw12 : w₁ = w₂ := Subtype.ext (by simpa [wOf, h1, h2] using heq)
          exact hf_inj (by rw [h1, h2, hw12])
    let edgeOf : ↥U → Sym2 V := fun u ↦ s(u.1, wOf u)
    have hedge_inj : Set.InjOn edgeOf (U₀ : Set ↥U) := fun u₁ _ u₂ hu₂ heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨hu12, -⟩ | ⟨hu1w2, -⟩
      · exact Subtype.ext hu12
      · exact ((Finset.mem_sdiff.mp (hwOf_mem u₂ hu₂)).2 (hu1w2 ▸ u₁.2)).elim
    refine Or.inl ⟨U₀.image edgeOf, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn hedge_inj, hU₀_card]
    · intro e he
      rcases Finset.mem_image.mp he with ⟨u, hu₀, rfl⟩
      exact SimpleGraph.mem_edgeFinset.mpr (hwOf_adj u hu₀)
    · intro e he
      rcases Finset.mem_image.mp he with ⟨u, hu₀, rfl⟩
      exact ⟨u.1, u.2, wOf u, hwOf_mem u hu₀, rfl⟩
    · intro e₁ he₁ e₂ he₂ x hx₁ hx₂
      rcases Finset.mem_image.mp he₁ with ⟨u₁, hu₁, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨u₂, hu₂, rfl⟩
      have hw₁U : wOf u₁ ∉ U := (Finset.mem_sdiff.mp (hwOf_mem u₁ hu₁)).2
      have hw₂U : wOf u₂ ∉ U := (Finset.mem_sdiff.mp (hwOf_mem u₂ hu₂)).2
      by_cases hxU : x ∈ U
      · have hxu₁ : x = u₁.1 := (Sym2.mem_iff.mp hx₁).resolve_right fun h ↦ hw₁U (h ▸ hxU)
        have hxu₂ : x = u₂.1 := (Sym2.mem_iff.mp hx₂).resolve_right fun h ↦ hw₂U (h ▸ hxU)
        rw [Subtype.ext (hxu₁.symm.trans hxu₂)]
      · have hxw₁ : x = wOf u₁ := (Sym2.mem_iff.mp hx₁).resolve_left fun h ↦ hxU (h ▸ u₁.2)
        have hxw₂ : x = wOf u₂ := (Sym2.mem_iff.mp hx₂).resolve_left fun h ↦ hxU (h ▸ u₂.2)
        rw [hwOf_inj u₁ hu₁ u₂ hu₂ (hxw₁.symm.trans hxw₂)]
  · push Not at hHall
    obtain ⟨s, hs_lt⟩ := hHall
    obtain ⟨u₀, hu₀⟩ : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦ by simp [h] at hs_lt
    let B_W : Finset ↥W := s.biUnion fun u ↦ W.attach.filter fun w ↦ G.Adj u.1 w.1
    have hbiUnion_eq : s.biUnion t =
        B_W.map Function.Embedding.inl ∪ Finset.univ.map Function.Embedding.inr := by
      ext z
      simp only [t, B_W, Finset.mem_biUnion, Finset.mem_union, Finset.mem_map,
        Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ]
      cases z with
      | inl w => simp
      | inr j => exact ⟨fun _ ↦ Or.inr ⟨j, rfl⟩, fun _ ↦ ⟨u₀, hu₀, Or.inr ⟨j, rfl⟩⟩⟩
    have hdisj_biUnion :
        Disjoint (B_W.map Function.Embedding.inl)
          (Finset.univ.map (Function.Embedding.inr : Fin (U.card - d) ↪ _)) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_map.mp hz1 with ⟨w, -, rfl⟩
      rcases Finset.mem_map.mp hz2 with ⟨j, -, hj⟩
      cases hj
    have hcard_biUnion : (s.biUnion t).card = B_W.card + (U.card - d) := by
      rw [hbiUnion_eq, Finset.card_union_of_disjoint hdisj_biUnion, Finset.card_map,
        Finset.card_map, Finset.card_univ, Fintype.card_fin]
    let S_U : Finset V := s.map ⟨Subtype.val, Subtype.val_injective⟩
    let N_S : Finset V := B_W.map ⟨Subtype.val, Subtype.val_injective⟩
    have hSU_sub : S_U ⊆ U := fun v hv ↦ by
      rcases Finset.mem_map.mp hv with ⟨u, -, rfl⟩; exact u.2
    have hSU_card : S_U.card = s.card := Finset.card_map _
    have hNS_card : N_S.card = B_W.card := Finset.card_map _
    have hs_le_U : s.card ≤ U.card := hSU_card ▸ Finset.card_le_card hSU_sub
    let C : Finset V := (U \ S_U) ∪ N_S
    refine Or.inr ⟨C, ?_, ?_⟩
    · have hC_le : C.card ≤ (U.card - s.card) + B_W.card :=
        (Finset.card_union_le _ _).trans_eq
          (by rw [Finset.card_sdiff_of_subset hSU_sub, hSU_card, hNS_card])
      omega
    · rw [isVertexCover_between_compl_iff]
      intro u hu w hw hadj
      by_cases hus : (⟨u, hu⟩ : ↥U) ∈ s
      · refine Or.inr (Finset.mem_union_right _ (Finset.mem_map.mpr
          ⟨⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩⟩, ?_, rfl⟩))
        exact Finset.mem_biUnion.mpr
          ⟨⟨u, hu⟩, hus, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hadj⟩⟩
      · refine Or.inl (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu, fun huS ↦ ?_⟩))
        rcases Finset.mem_map.mp huS with ⟨u', hu's, rfl⟩
        exact hus hu's

end Papers.arxiv_2609_23262
