module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gyeongwon Jeong, Seonghun Park, Hongseok
   Yang, "An Introduction to Razborov's Flag Algebra as a Proof System for Extremal Graph
   Theory", arXiv:2601.12741 (v1), https://arxiv.org/abs/2601.12741. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FlagAlgebra.Inducibility
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Sequences

/-!
# Core Graph Universe, Induced Subgraph Density, and Limiting Graphs

This module formalizes the foundational graph universe $\mathcal{G}$, induced subgraph density
$p(H, G)$, convergent graph sequences, sequential compactness of $[0, 1]^{\mathcal{G}}$, and the
space $\Phi$ of limiting graphs.

## Main declarations

* `Papers.arxiv_2601_12741.natIcc`: the standard vertex set $[n] = \{1, \dots, n\}$.
* `Papers.arxiv_2601_12741.NatGraph`: the countably infinite type $\mathcal{G}$ of finite simple
  undirected graphs whose vertex set is a finite subset of $\mathbb{N}$.
* `Papers.arxiv_2601_12741.inducedDensity`: the induced subgraph density $p(H, G)$ defined on
  canonical `SimpleGraph.inducedSubgraphDensity`, together with subset-probability and
  isomorphism-characterization theorems.
* `Papers.arxiv_2601_12741.IsIncreasingGraphSeq`,
  `Papers.arxiv_2601_12741.IsConvergentGraphSeq`: increasing and pointwise density-convergent
  sequences of graphs.
* `Papers.arxiv_2601_12741.exists_convergent_subseq_of_increasing`: sequential compactness
  showing every increasing sequence of graphs admits a convergent subsequence.
* `Papers.arxiv_2601_12741.LimitingGraph`: the space $\Phi$ of limiting graphs
  $\phi : \mathcal{G} \to [0, 1]$, together with `edgelessLimitingGraph`.

## Source correspondence

* `paper.tex`, lines 277–296 (Section 1 notation and $\mathcal{G}$),
  lines 297–344, and lines 345–369 in `arXiv:2601.12741v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_12741

open Filter SimpleGraph Topology

/-! ### 1. Standard vertex sets $[n]$ and the countable universe $\mathcal{G}$ -/

/-- The standard $n$-element subset $[n] = \{1, \dots, n\}$ of $\mathbb{N}$. -/
@[expose]
def natIcc (n : ℕ) : Finset ℕ := Finset.Icc 1 n

lemma natIcc_def (n : ℕ) : natIcc n = Finset.Icc 1 n := by rfl

@[simp]
lemma mem_natIcc {n x : ℕ} : x ∈ natIcc n ↔ 1 ≤ x ∧ x ≤ n := Finset.mem_Icc

@[simp]
lemma natIcc_zero : natIcc 0 = ∅ := by
  ext x
  simp only [mem_natIcc, Finset.notMem_empty, iff_false]
  omega

@[simp]
lemma card_natIcc (n : ℕ) : (natIcc n).card = n := by
  rw [natIcc, Nat.card_Icc]
  omega

/-- Canonical equivalence between `Fin n` and the standard vertex set $[n] = \{1, \dots, n\}$. -/
@[expose]
def finEquivNatIcc (n : ℕ) : Fin n ≃ ↥(natIcc n) where
  toFun i := ⟨i.1 + 1, mem_natIcc.mpr ⟨by omega, by omega⟩⟩
  invFun x := ⟨x.1 - 1, by have hx := mem_natIcc.mp x.2; omega⟩
  left_inv i := by ext; simp
  right_inv x := by
    ext
    have hx := mem_natIcc.mp x.2
    simp
    omega

@[simp]
lemma finEquivNatIcc_apply_coe {n : ℕ} (i : Fin n) :
    ((finEquivNatIcc n i) : ℕ) = i.1 + 1 := by rfl

@[simp]
lemma finEquivNatIcc_symm_apply_coe {n : ℕ} (x : ↥(natIcc n)) :
    ((finEquivNatIcc n).symm x).1 = x.1 - 1 := by rfl

/-- A finite simple undirected graph in $\mathcal{G}$, consisting of a finite vertex set
$V \subseteq \mathbb{N}$ together with a canonical `SimpleGraph` structure on `↥V`. -/
@[ext]
structure NatGraph : Type where
  /-- The finite vertex set $V(G) \subseteq \mathbb{N}$. -/
  verts : Finset ℕ
  /-- The simple undirected graph on `↥verts`. -/
  graph : SimpleGraph ↥verts

/-- Canonical equivalence between `NatGraph` and `(V : Finset ℕ) × SimpleGraph ↥V`. -/
def natGraphEquivSigma : NatGraph ≃ Σ V : Finset ℕ, SimpleGraph ↥V where
  toFun G := ⟨G.verts, G.graph⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv G := by cases G; rfl
  right_inv p := by cases p; rfl

/-- The universe $\mathcal{G}$ of finite simple graphs on subsets of $\mathbb{N}$ is countable. -/
instance instCountableNatGraph : Countable NatGraph := by
  have : ∀ V : Finset ℕ, Finite (SimpleGraph ↥V) := fun _ ↦ inferInstance
  exact Countable.of_equiv _ natGraphEquivSigma.symm

/-- Discrete measurable space structure on $\mathcal{G}$. -/
instance instMeasurableSpaceNatGraph : MeasurableSpace NatGraph := ⊤

/-- Every subset of $\mathcal{G}$ is measurable under the discrete $\sigma$-algebra. -/
instance instDiscreteMeasurableSpaceNatGraph : DiscreteMeasurableSpace NatGraph :=
  ⟨fun _ ↦ trivial⟩

/-- Number of vertices $v(G) = |V(G)|$ of a graph $G \in \mathcal{G}$. -/
def NatGraph.order (G : NatGraph) : ℕ := G.verts.card

lemma NatGraph.order_def (G : NatGraph) : G.order = G.verts.card := by rfl

@[simp]
lemma NatGraph.order_mk (V : Finset ℕ) (g : SimpleGraph ↥V) :
    (NatGraph.mk V g).order = V.card := by rfl

/-- Number of edges $e(G) = |E(G)|$ of a graph $G \in \mathcal{G}$. -/
noncomputable def NatGraph.edgeCount (G : NatGraph) : ℕ := by
  classical exact G.graph.edgeFinset.card

/-- Induced subgraph $G[U]$ on a vertex subset $U \subseteq V(G)$. -/
@[expose]
def NatGraph.induce (G : NatGraph) (U : Finset ℕ) (hU : U ⊆ G.verts) : NatGraph where
  verts := U
  graph := G.graph.comap (Set.inclusion hU)

@[simp]
lemma NatGraph.induce_verts (G : NatGraph) (U : Finset ℕ) (hU : U ⊆ G.verts) :
    (G.induce U hU).verts = U := by rfl

@[simp]
lemma NatGraph.induce_order (G : NatGraph) (U : Finset ℕ) (hU : U ⊆ G.verts) :
    (G.induce U hU).order = U.card := by rfl

@[simp]
lemma NatGraph.induce_adj {G : NatGraph} {U : Finset ℕ} {hU : U ⊆ G.verts} (x y : ↥U) :
    (G.induce U hU).graph.Adj x y ↔ G.graph.Adj ⟨x.1, hU x.2⟩ ⟨y.1, hU y.2⟩ := Iff.rfl

/-- Graph isomorphism $H \simeq G$ in $\mathcal{G}$, defined as existence of a canonical
`SimpleGraph` isomorphism `H.graph ≃g G.graph`. -/
def NatGraph.IsIso (H G : NatGraph) : Prop := Nonempty (H.graph ≃g G.graph)

lemma NatGraph.isIso_def (H G : NatGraph) : H.IsIso G ↔ Nonempty (H.graph ≃g G.graph) := by rfl

lemma NatGraph.IsIso.refl (G : NatGraph) : G.IsIso G := ⟨SimpleGraph.Iso.refl⟩

lemma NatGraph.IsIso.symm {H G : NatGraph} (h : H.IsIso G) : G.IsIso H :=
  h.map SimpleGraph.Iso.symm

lemma NatGraph.IsIso.trans {F H G : NatGraph} (h₁ : F.IsIso H) (h₂ : H.IsIso G) : F.IsIso G :=
  h₁.elim fun e₁ ↦ h₂.map fun e₂ ↦ e₁.trans e₂

lemma NatGraph.IsIso.order_eq {H G : NatGraph} (h : H.IsIso G) : H.order = G.order := by
  rcases h with ⟨e⟩
  have hc := Fintype.card_congr e.toEquiv
  simpa [NatGraph.order_def] using hc

/-- Complement $\overline{G}$ of a graph $G \in \mathcal{G}$ on the same vertex set $V(G)$. -/
@[expose]
def NatGraph.compl (G : NatGraph) : NatGraph where
  verts := G.verts
  graph := G.graphᶜ

@[simp]
lemma NatGraph.compl_verts (G : NatGraph) : G.compl.verts = G.verts := by rfl

@[simp]
lemma NatGraph.compl_graph (G : NatGraph) : G.compl.graph = G.graphᶜ := by rfl

@[simp]
lemma NatGraph.compl_order (G : NatGraph) : G.compl.order = G.order := by
  simp [NatGraph.order_def]

@[simp]
lemma NatGraph.compl_compl (G : NatGraph) : G.compl.compl = G := by
  cases G with
  | mk V g =>
    change NatGraph.mk V gᶜᶜ = NatGraph.mk V g
    rw [ _root_.compl_compl]

/-- The graph $\emptyset \in \mathcal{G}$ with empty vertex set. -/
@[expose]
def emptyNatGraph : NatGraph where
  verts := ∅
  graph := ⊥

@[simp]
lemma emptyNatGraph_verts : emptyNatGraph.verts = ∅ := by rfl

@[simp]
lemma emptyNatGraph_order : emptyNatGraph.order = 0 := by
  simp [NatGraph.order_def]

/-- The complete graph $K_n$ on vertex set $[n]$. -/
@[expose]
def completeNatGraph (n : ℕ) : NatGraph where
  verts := natIcc n
  graph := ⊤

@[simp]
lemma completeNatGraph_verts (n : ℕ) : (completeNatGraph n).verts = natIcc n := by rfl

@[simp]
lemma completeNatGraph_graph (n : ℕ) : (completeNatGraph n).graph = ⊤ := by rfl

@[simp]
lemma completeNatGraph_order (n : ℕ) : (completeNatGraph n).order = n := by
  simp [NatGraph.order_def]

/-- The edgeless graph $I_n$ on vertex set $[n]$. -/
@[expose]
def edgelessNatGraph (n : ℕ) : NatGraph where
  verts := natIcc n
  graph := ⊥

@[simp]
lemma edgelessNatGraph_verts (n : ℕ) : (edgelessNatGraph n).verts = natIcc n := by rfl

@[simp]
lemma edgelessNatGraph_graph (n : ℕ) : (edgelessNatGraph n).graph = ⊥ := by rfl

@[simp]
lemma edgelessNatGraph_order (n : ℕ) : (edgelessNatGraph n).order = n := by
  simp [NatGraph.order_def]

@[simp]
lemma compl_completeNatGraph (n : ℕ) : (completeNatGraph n).compl = edgelessNatGraph n := by
  change NatGraph.mk (natIcc n) (⊤ : SimpleGraph ↥(natIcc n))ᶜ = edgelessNatGraph n
  rw [compl_top]
  rfl

@[simp]
lemma compl_edgelessNatGraph (n : ℕ) : (edgelessNatGraph n).compl = completeNatGraph n := by
  change NatGraph.mk (natIcc n) (⊥ : SimpleGraph ↥(natIcc n))ᶜ = completeNatGraph n
  rw [compl_bot]
  rfl

/-- The path graph $P_n$ on vertex set $[n]$ with edges $\{\{i, i+1\} : i \in [n-1]\}$. -/
@[expose]
def pathNatGraph (n : ℕ) : NatGraph where
  verts := natIcc n
  graph := (pathGraph n).comap (finEquivNatIcc n).symm

@[simp]
lemma pathNatGraph_verts (n : ℕ) : (pathNatGraph n).verts = natIcc n := by rfl

@[simp]
lemma pathNatGraph_order (n : ℕ) : (pathNatGraph n).order = n := by
  simp [NatGraph.order_def]

/-- Canonical isomorphism from `pathGraph n` to `(pathNatGraph n).graph`. -/
def pathNatGraphIso (n : ℕ) : pathGraph n ≃g (pathNatGraph n).graph where
  toEquiv := finEquivNatIcc n
  map_rel_iff' := by
    intro a b
    change (pathGraph n).Adj ((finEquivNatIcc n).symm (finEquivNatIcc n a))
      ((finEquivNatIcc n).symm (finEquivNatIcc n b)) ↔ (pathGraph n).Adj a b
    simp

/-- The universe $\mathcal{G}$ is countably infinite. -/
instance instInfiniteNatGraph : Infinite NatGraph :=
  Infinite.of_injective edgelessNatGraph fun m n h ↦ by
    have := congrArg NatGraph.order h
    simpa using this

/-- Every graph $G \in \mathcal{G}$ of order $n$ is isomorphic to a graph on $[n]$. -/
lemma exists_verts_eq_natIcc_isIso (G : NatGraph) :
    ∃ G' : NatGraph, G'.verts = natIcc G.order ∧ G.IsIso G' := by
  have hcard : Fintype.card ↥G.verts = Fintype.card ↥(natIcc G.order) := by
    rw [Fintype.card_coe, Fintype.card_coe, card_natIcc, NatGraph.order_def]
  let e : ↥G.verts ≃ ↥(natIcc G.order) := Fintype.equivOfCardEq hcard
  refine ⟨⟨natIcc G.order, G.graph.comap e.symm⟩, rfl, ⟨?_⟩⟩
  exact ⟨e, by simp⟩

/-! ### 2. Induced subgraph density $p(H, G)$ -/

/-- The induced subgraph density $p(H, G)$ of pattern graph $H$ in host graph $G$, defined on
canonical `SimpleGraph.inducedSubgraphDensity`. -/
noncomputable def inducedDensity (H G : NatGraph) : ℝ :=
  SimpleGraph.inducedSubgraphDensity H.graph G.graph

lemma inducedDensity_def (H G : NatGraph) :
    inducedDensity H G = SimpleGraph.inducedSubgraphDensity H.graph G.graph := by rfl

lemma inducedDensity_nonneg (H G : NatGraph) : 0 ≤ inducedDensity H G :=
  SimpleGraph.inducedSubgraphDensity_nonneg H.graph G.graph

lemma inducedDensity_le_one (H G : NatGraph) : inducedDensity H G ≤ 1 :=
  SimpleGraph.inducedSubgraphDensity_le_one H.graph G.graph

lemma inducedDensity_mem_Icc (H G : NatGraph) : inducedDensity H G ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨inducedDensity_nonneg H G, inducedDensity_le_one H G⟩

/-- By convention, $p(H, G) = 0$ whenever $v(H) > v(G)$. -/
lemma inducedDensity_eq_zero_of_lt {H G : NatGraph} (h : G.order < H.order) :
    inducedDensity H G = 0 := by
  rw [inducedDensity_def, SimpleGraph.inducedSubgraphDensity_def,
    SimpleGraph.inducedSubgraphCount_eq_zero_of_lt H.graph G.graph]
  · simp
  · simpa [NatGraph.order_def] using h

/-- Isomorphic pattern and host graphs have identical induced subgraph densities. -/
lemma inducedDensity_congr {H₁ H₂ G₁ G₂ : NatGraph} (hH : H₁.IsIso H₂) (hG : G₁.IsIso G₂) :
    inducedDensity H₁ G₁ = inducedDensity H₂ G₂ := by
  rcases hH with ⟨eH⟩
  rcases hG with ⟨eG⟩
  exact SimpleGraph.inducedSubgraphDensity_congr eH eG

@[simp]
lemma inducedDensity_compl (H G : NatGraph) :
    inducedDensity H.compl G.compl = inducedDensity H G :=
  SimpleGraph.inducedSubgraphDensity_compl H.graph G.graph

@[simp]
lemma inducedDensity_complete_compl (t : ℕ) (G : NatGraph) :
    inducedDensity (completeNatGraph t) G.compl = inducedDensity (edgelessNatGraph t) G := by
  rw [← compl_edgelessNatGraph t, inducedDensity_compl]

/-- Explicit subset-probability formula for $p(H, G)$ over subsets $U \subseteq V(G)$ of size
$v(H)$. -/
theorem inducedDensity_eq_subset_prob (H G : NatGraph)
    [DecidablePred fun U : { U // U ∈ G.verts.powersetCard H.order } ↦
      (G.induce U.1 (Finset.mem_powersetCard.mp U.2).1).IsIso H] :
    inducedDensity H G =
      ((((G.verts.powersetCard H.order).attach.filter fun U ↦
          (G.induce U.1 (Finset.mem_powersetCard.mp U.2).1).IsIso H).card : ℝ) /
        (G.order.choose H.order : ℝ)) := by
  classical
  rw [inducedDensity_def, SimpleGraph.inducedSubgraphDensity_def,
    SimpleGraph.inducedSubgraphCount_def]
  have hcardH : Fintype.card ↥H.verts = H.order := Fintype.card_coe H.verts
  have hcardG : Fintype.card ↥G.verts = G.order := Fintype.card_coe G.verts
  rw [hcardH, hcardG]
  congr 2
  refine Finset.card_bij
    (fun S hS ↦ ⟨S.map (Function.Embedding.subtype _), by
      have hSp := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx ↦ ?_, by simp [hSp.2]⟩
      rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
      exact y.2⟩) ?_ ?_ ?_
  · intro S hS
    rcases Finset.mem_filter.mp hS with ⟨_, ⟨eS⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩
    let U := S.map (Function.Embedding.subtype fun x ↦ x ∈ G.verts)
    have hUsub : U ⊆ G.verts := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
      exact y.2
    let eqv : ↥U ≃ ↥S :=
      { toFun := fun x ↦ ⟨⟨x.1, hUsub x.2⟩, by
          rcases Finset.mem_map.mp x.2 with ⟨y, hy, hyx⟩
          have : (⟨x.1, hUsub x.2⟩ : ↥G.verts) = y := Subtype.ext hyx.symm
          rwa [this]⟩
        invFun := fun y ↦ ⟨y.1.1, Finset.mem_map.mpr ⟨y.1, y.2, rfl⟩⟩
        left_inv := fun x ↦ by ext; rfl
        right_inv := fun y ↦ by ext; rfl }
    have isoUS : (G.induce U hUsub).graph ≃g G.graph.induce (S : Set ↥G.verts) :=
      ⟨eqv, by intro a b; rfl⟩
    exact ⟨isoUS.trans eS.symm⟩
  · intro S₁ _ S₂ _ hEq
    have hmap : S₁.map (Function.Embedding.subtype _) = S₂.map (Function.Embedding.subtype _) :=
      congrArg Subtype.val hEq
    exact Finset.map_injective (Function.Embedding.subtype _) hmap
  · rintro ⟨U, hU⟩ hUfilt
    have hUp := Finset.mem_powersetCard.mp hU
    let S : Finset ↥G.verts := G.verts.attach.filter fun y ↦ y.1 ∈ U
    have hSmap : S.map (Function.Embedding.subtype _) = U := by
      ext x
      simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
        Function.Embedding.coe_subtype, Subtype.exists]
      exact ⟨fun ⟨a, _, haU, hax⟩ ↦ hax ▸ haU, fun hxU ↦ ⟨x, hUp.1 hxU, hxU, rfl⟩⟩
    have hScard : S.card = H.order := by
      have := congrArg Finset.card hSmap
      simpa using this.trans hUp.2
    refine ⟨S,
      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩, ?_⟩,
      Subtype.ext hSmap⟩
    rcases (Finset.mem_filter.mp hUfilt).2 with ⟨eU⟩
    let eqv : ↥U ≃ ↥S :=
      { toFun := fun x ↦ ⟨⟨x.1, hUp.1 x.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, x.2⟩⟩
        invFun := fun y ↦ ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩
        left_inv := fun x ↦ by ext; rfl
        right_inv := fun y ↦ by ext; rfl }
    have isoUS : (G.induce U hUp.1).graph ≃g G.graph.induce (S : Set ↥G.verts) :=
      ⟨eqv, by intro a b; rfl⟩
    exact ⟨eU.symm.trans isoUS⟩

@[simp]
lemma inducedDensity_emptyNatGraph (G : NatGraph) : inducedDensity emptyNatGraph G = 1 := by
  classical
  rw [inducedDensity_eq_subset_prob]
  have hmem0 : (∅ : Finset ℕ) ∈ G.verts.powersetCard emptyNatGraph.order := by simp
  have hden : (G.order.choose emptyNatGraph.order : ℝ) = 1 := by simp
  rw [hden, div_one]
  norm_cast
  rw [Finset.card_eq_one]
  refine ⟨⟨∅, hmem0⟩, ?_⟩
  ext ⟨U, hU⟩
  simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_singleton,
    Subtype.mk.injEq]
  constructor
  · intro _
    have hcard0 : U.card = 0 := by simpa using (Finset.mem_powersetCard.mp hU).2
    exact Finset.card_eq_zero.mp hcard0
  · rintro rfl
    exact ⟨⟨Equiv.refl ↥(∅ : Finset ℕ), fun {a} ↦ (Finset.notMem_empty a.1 a.2).elim⟩⟩

lemma inducedDensity_self (G : NatGraph) : inducedDensity G G = 1 := by
  classical
  rw [inducedDensity_eq_subset_prob]
  simp only [Nat.choose_self, Nat.cast_one, div_one]
  norm_cast
  rw [Finset.card_eq_one]
  have hmemG : G.verts ∈ G.verts.powersetCard G.order :=
    Finset.mem_powersetCard.mpr ⟨Finset.Subset.refl _, (NatGraph.order_def G).symm⟩
  refine ⟨⟨G.verts, hmemG⟩, ?_⟩
  ext ⟨U, hU⟩
  simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_singleton,
    Subtype.mk.injEq]
  constructor
  · intro _
    have hUp := Finset.mem_powersetCard.mp hU
    exact Finset.eq_of_subset_of_card_le hUp.1 (by rw [hUp.2, NatGraph.order_def])
  · rintro rfl
    exact ⟨⟨Equiv.refl _, by intro a b; rfl⟩⟩

/-- Worked inline example: $p(K_2, K_3) = 1$. -/
theorem inducedDensity_completeNatGraph_two_three :
    inducedDensity (completeNatGraph 2) (completeNatGraph 3) = 1 :=
  SimpleGraph.inducedSubgraphDensity_top (by simp)

/-- Worked inline example: $p(K_2, P_3) = 2 / 3$. -/
theorem inducedDensity_completeNatGraph_two_pathNatGraph_three :
    inducedDensity (completeNatGraph 2) (pathNatGraph 3) = 2 / 3 := by
  have hpow : (Finset.univ : Finset (Fin 3)).powersetCard 2 =
      {({0, 1} : Finset (Fin 3)), ({1, 2} : Finset (Fin 3)), ({0, 2} : Finset (Fin 3))} := by
    decide
  have h01 : Nonempty ((⊤ : SimpleGraph (Fin 2)) ≃g
      (pathGraph 3).induce (({0, 1} : Finset (Fin 3)) : Set (Fin 3))) := by
    refine ⟨⟨{ toFun := fun i ↦ if i = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
               invFun := fun x ↦ if x.1 = 0 then 0 else 1
               left_inv := by intro i; fin_cases i <;> rfl
               right_inv := by rintro ⟨x, hx⟩; fin_cases x <;> simp at hx ⊢ }, ?_⟩⟩
    intro a b
    fin_cases a <;> fin_cases b <;> decide
  have h12 : Nonempty ((⊤ : SimpleGraph (Fin 2)) ≃g
      (pathGraph 3).induce (({1, 2} : Finset (Fin 3)) : Set (Fin 3))) := by
    refine ⟨⟨{ toFun := fun i ↦ if i = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩
               invFun := fun x ↦ if x.1 = 1 then 0 else 1
               left_inv := by intro i; fin_cases i <;> rfl
               right_inv := by rintro ⟨x, hx⟩; fin_cases x <;> simp at hx ⊢ }, ?_⟩⟩
    intro a b
    fin_cases a <;> fin_cases b <;> decide
  have h02 : ¬ Nonempty ((⊤ : SimpleGraph (Fin 2)) ≃g
      (pathGraph 3).induce (({0, 2} : Finset (Fin 3)) : Set (Fin 3))) := by
    rintro ⟨e⟩
    have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
    have hmap := e.map_rel_iff.mpr hadj
    rcases he0 : e 0 with ⟨x, hx⟩
    rcases he1 : e 1 with ⟨y, hy⟩
    rw [he0, he1] at hmap
    fin_cases x <;> fin_cases y <;> simp [pathGraph_adj] at hx hy hmap
  have eH : (completeNatGraph 2).graph ≃g (⊤ : SimpleGraph (Fin 2)) :=
    ⟨(finEquivNatIcc 2).symm, by
      intro a b
      exact (finEquivNatIcc 2).symm.injective.ne_iff⟩
  have eG : (pathNatGraph 3).graph ≃g pathGraph 3 := (pathNatGraphIso 3).symm
  classical
  rw [inducedDensity_def, SimpleGraph.inducedSubgraphDensity_congr eH eG,
    SimpleGraph.inducedSubgraphDensity_def, SimpleGraph.inducedSubgraphCount_def]
  simp only [Fintype.card_fin]
  have hcount :
      (((Finset.univ : Finset (Fin 3)).powersetCard 2).filter fun S : Finset (Fin 3) ↦
        Nonempty ((⊤ : SimpleGraph (Fin 2)) ≃g (pathGraph 3).induce (S : Set (Fin 3)))).card =
      2 := by
    rw [hpow]
    simp only [Finset.filter_insert, Finset.filter_singleton, h01, h12, h02, ↓reduceIte]
    have hne1 : ({0, 1} : Finset (Fin 3)) ∉
        insert ({1, 2} : Finset (Fin 3)) (∅ : Finset (Finset (Fin 3))) := by
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false]
      intro h
      have : (0 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)) := h ▸ Finset.mem_insert_self 0 {1}
      simp at this
    rw [Finset.card_insert_of_notMem hne1,
      Finset.card_insert_of_notMem (Finset.notMem_empty _), Finset.card_empty]
  rw [hcount]
  norm_num

/-- The infinite-dimensional density vector $p(\_, G) \in [0, 1]^{\mathcal{G}}$ determines $G$
uniquely up to graph isomorphism. -/
theorem forall_inducedDensity_eq_iff_isIso (G G' : NatGraph) :
    (∀ H : NatGraph, inducedDensity H G = inducedDensity H G') ↔ G.IsIso G' := by
  constructor
  · intro h
    have hGG' : inducedDensity G G' = 1 := by rw [← h G, inducedDensity_self]
    have hG'G : inducedDensity G' G = 1 := by rw [h G', inducedDensity_self]
    have hle1 : G.order ≤ G'.order := by
      by_contra hlt
      push Not at hlt
      have := inducedDensity_eq_zero_of_lt hlt
      linarith
    have hle2 : G'.order ≤ G.order := by
      by_contra hlt
      push Not at hlt
      have := inducedDensity_eq_zero_of_lt hlt
      linarith
    have hord : G.order = G'.order := le_antisymm hle1 hle2
    classical
    rw [inducedDensity_eq_subset_prob, hord] at hGG'
    simp only [Nat.choose_self, Nat.cast_one, div_one] at hGG'
    have hne : ((G'.verts.powersetCard G'.order).attach.filter fun U ↦
        (G'.induce U.1 (Finset.mem_powersetCard.mp U.2).1).IsIso G).card = 1 := by
      exact_mod_cast hGG'
    rcases Finset.card_eq_one.mp hne with ⟨⟨U, hU⟩, hsing⟩
    have hmem : ⟨U, hU⟩ ∈ (G'.verts.powersetCard G'.order).attach.filter fun U ↦
        (G'.induce U.1 (Finset.mem_powersetCard.mp U.2).1).IsIso G := by
      rw [hsing]
      exact Finset.mem_singleton_self _
    have hUp := Finset.mem_powersetCard.mp hU
    have hUG' : U = G'.verts :=
      Finset.eq_of_subset_of_card_le hUp.1 (by rw [hUp.2, NatGraph.order_def])
    subst hUG'
    rcases (Finset.mem_filter.mp hmem).2 with ⟨e⟩
    have eId : G'.graph ≃g (G'.induce G'.verts hUp.1).graph :=
      ⟨Equiv.refl _, by intro a b; rfl⟩
    exact NatGraph.IsIso.symm ⟨eId.trans e⟩
  · intro h H
    exact inducedDensity_congr (NatGraph.IsIso.refl H) h

/-! ### 3. Convergent graph sequences, sequential compactness, and limiting graphs $\Phi$ -/

/-- A sequence of graphs $(G_n)_{n \in \mathbb{N}}$ is increasing if $v(G_n) < v(G_{n+1})$ for
every $n \in \mathbb{N}$. -/
def IsIncreasingGraphSeq (G : ℕ → NatGraph) : Prop :=
  ∀ n : ℕ, (G n).order < (G (n + 1)).order

lemma isIncreasingGraphSeq_def (G : ℕ → NatGraph) :
    IsIncreasingGraphSeq G ↔ ∀ n : ℕ, (G n).order < (G (n + 1)).order := by rfl

lemma IsIncreasingGraphSeq.strictMono_order {G : ℕ → NatGraph} (hG : IsIncreasingGraphSeq G) :
    StrictMono (fun n ↦ (G n).order) :=
  strictMono_nat_of_lt_succ hG

lemma IsIncreasingGraphSeq.id_le_order {G : ℕ → NatGraph} (hG : IsIncreasingGraphSeq G) (n : ℕ) :
    n ≤ (G n).order :=
  hG.strictMono_order.id_le n

lemma IsIncreasingGraphSeq.tendsto_order_atTop {G : ℕ → NatGraph} (hG : IsIncreasingGraphSeq G) :
    Tendsto (fun n ↦ (G n).order) atTop atTop :=
  tendsto_atTop_mono hG.id_le_order tendsto_id

lemma IsIncreasingGraphSeq.comp_strictMono {G : ℕ → NatGraph} (hG : IsIncreasingGraphSeq G)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : IsIncreasingGraphSeq (G ∘ φ) :=
  fun n ↦ hG.strictMono_order (hφ (Nat.lt_succ_self n))

/-- A sequence of graphs $(G_n)_{n \in \mathbb{N}}$ is convergent if it is increasing and
$\lim_{n \to \infty} p(H, G_n)$ exists for every pattern graph $H \in \mathcal{G}$. -/
def IsConvergentGraphSeq (G : ℕ → NatGraph) : Prop :=
  IsIncreasingGraphSeq G ∧
    ∀ H : NatGraph, ∃ l : ℝ, Tendsto (fun n ↦ inducedDensity H (G n)) atTop (𝓝 l)

lemma isConvergentGraphSeq_def (G : ℕ → NatGraph) :
    IsConvergentGraphSeq G ↔
      IsIncreasingGraphSeq G ∧
        ∀ H : NatGraph, ∃ l : ℝ, Tendsto (fun n ↦ inducedDensity H (G n)) atTop (𝓝 l) := by rfl

/-- Sequential compactness of $[0, 1]^{\mathcal{G}}$: every increasing sequence of graphs admits a
convergent subsequence. -/
theorem exists_convergent_subseq_of_increasing {G : ℕ → NatGraph} (hG : IsIncreasingGraphSeq G) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsConvergentGraphSeq (G ∘ φ) := by
  let vec : ℕ → (NatGraph → Set.Icc (0 : ℝ) 1) :=
    fun n H ↦ ⟨inducedDensity H (G n), inducedDensity_mem_Icc H (G n)⟩
  obtain ⟨a, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq vec
  refine ⟨φ, hφ, hG.comp_strictMono hφ, fun H ↦ ⟨(a H : ℝ), ?_⟩⟩
  have hH := (tendsto_pi_nhds.mp hlim) H
  exact continuous_subtype_val.continuousAt.tendsto.comp hH

/-- Predicate characterizing limiting graphs $\phi : \mathcal{G} \to [0, 1]$ arising as pointwise
limits of convergent sequences of finite graphs. -/
def IsLimitingGraph (φ : NatGraph → Set.Icc (0 : ℝ) 1) : Prop :=
  ∃ G : ℕ → NatGraph, IsConvergentGraphSeq G ∧
    ∀ H : NatGraph, Tendsto (fun n ↦ inducedDensity H (G n)) atTop (𝓝 (φ H : ℝ))

lemma isLimitingGraph_def (φ : NatGraph → Set.Icc (0 : ℝ) 1) :
    IsLimitingGraph φ ↔
      ∃ G : ℕ → NatGraph, IsConvergentGraphSeq G ∧
        ∀ H : NatGraph, Tendsto (fun n ↦ inducedDensity H (G n)) atTop (𝓝 (φ H : ℝ)) := by rfl

/-- The space $\Phi$ of limiting graphs $\phi : \mathcal{G} \to [0, 1]$. -/
abbrev LimitingGraph : Type := { φ : NatGraph → Set.Icc (0 : ℝ) 1 // IsLimitingGraph φ }

/-- Evaluate a limiting graph $\phi \in \Phi$ at a pattern graph $H \in \mathcal{G}$. -/
def LimitingGraph.eval (φ : LimitingGraph) (H : NatGraph) : ℝ := (φ.1 H : ℝ)

instance instCoeFunLimitingGraph : CoeFun LimitingGraph (fun _ ↦ NatGraph → ℝ) :=
  ⟨LimitingGraph.eval⟩

@[simp]
lemma LimitingGraph.coe_mk (φ : NatGraph → Set.Icc (0 : ℝ) 1) (hφ : IsLimitingGraph φ)
    (H : NatGraph) : ((⟨φ, hφ⟩ : LimitingGraph) : NatGraph → ℝ) H = (φ H : ℝ) := by rfl

@[ext]
lemma LimitingGraph.ext {φ₁ φ₂ : LimitingGraph} (h : ∀ H : NatGraph, φ₁ H = φ₂ H) : φ₁ = φ₂ := by
  apply Subtype.ext
  funext H
  exact Subtype.ext (h H)

lemma LimitingGraph.nonneg (φ : LimitingGraph) (H : NatGraph) : 0 ≤ φ H := (φ.1 H).2.1

lemma LimitingGraph.le_one (φ : LimitingGraph) (H : NatGraph) : φ H ≤ 1 := (φ.1 H).2.2

lemma LimitingGraph.exists_convergent_seq (φ : LimitingGraph) :
    ∃ G : ℕ → NatGraph, IsConvergentGraphSeq G ∧
      ∀ H : NatGraph, Tendsto (fun n ↦ inducedDensity H (G n)) atTop (𝓝 (φ H)) := φ.2

/-- Every convergent sequence of graphs determines a unique limiting graph $\phi \in \Phi$. -/
theorem existsUnique_limitingGraph_of_convergent {G : ℕ → NatGraph} (hG : IsConvergentGraphSeq G) :
    ∃! φ : LimitingGraph, ∀ H : NatGraph,
      Tendsto (fun n ↦ inducedDensity H (G n)) atTop (𝓝 (φ H)) := by
  choose l hl using hG.2
  have hl_mem : ∀ H, l H ∈ Set.Icc (0 : ℝ) 1 := fun H ↦
    ⟨ge_of_tendsto (hl H) (Eventually.of_forall fun n ↦ inducedDensity_nonneg H (G n)),
     le_of_tendsto (hl H) (Eventually.of_forall fun n ↦ inducedDensity_le_one H (G n))⟩
  let φ₀ : LimitingGraph := ⟨fun H ↦ ⟨l H, hl_mem H⟩, ⟨G, hG, hl⟩⟩
  refine ⟨φ₀, hl, fun ψ hψ ↦ LimitingGraph.ext fun H ↦ tendsto_nhds_unique (hψ H) (hl H)⟩

/-- Helper extracting a limiting graph from any increasing sequence $(G_n)_{n \in \mathbb{N}}$
such that any already-convergent density coordinate retains its limit. -/
theorem exists_limitingGraph_extending_increasing {G : ℕ → NatGraph}
    (hG : IsIncreasingGraphSeq G) :
    ∃ φ : LimitingGraph, ∀ (H : NatGraph) (c : ℝ),
      Tendsto (fun n ↦ inducedDensity H (G n)) atTop (𝓝 c) → φ H = c := by
  obtain ⟨ψ, hψ, hconv⟩ := exists_convergent_subseq_of_increasing hG
  obtain ⟨φ, hφ, -⟩ := existsUnique_limitingGraph_of_convergent hconv
  refine ⟨φ, fun H c hc ↦ ?_⟩
  exact tendsto_nhds_unique (hφ H) (hc.comp hψ.tendsto_atTop)

/-- Concrete limiting graph extracted from the increasing sequence of edgeless graphs
$(I_{n+1})_{n \in \mathbb{N}}$. -/
noncomputable def edgelessLimitingGraph : LimitingGraph :=
  (exists_limitingGraph_extending_increasing
    (G := fun n ↦ edgelessNatGraph (n + 1)) (fun n ↦ by simp)).choose

noncomputable instance instInhabitedLimitingGraph : Inhabited LimitingGraph :=
  ⟨edgelessLimitingGraph⟩

lemma edgelessLimitingGraph_edgeless (k : ℕ) :
    edgelessLimitingGraph (edgelessNatGraph k) = 1 := by
  have hinc : IsIncreasingGraphSeq (fun n ↦ edgelessNatGraph (n + 1)) := fun n ↦ by simp
  apply (exists_limitingGraph_extending_increasing hinc).choose_spec (edgelessNatGraph k) 1
  have hev : (fun n : ℕ ↦ (1 : ℝ)) =ᶠ[atTop]
      fun n : ℕ ↦ inducedDensity (edgelessNatGraph k) (edgelessNatGraph (n + 1)) := by
    filter_upwards [Filter.eventually_ge_atTop k] with n hn
    symm
    apply SimpleGraph.inducedSubgraphDensity_bot
    rw [Fintype.card_coe, Fintype.card_coe, edgelessNatGraph_verts, edgelessNatGraph_verts,
      card_natIcc, card_natIcc]
    omega
  exact tendsto_const_nhds.congr' hev

lemma edgelessLimitingGraph_complete_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    edgelessLimitingGraph (completeNatGraph k) = 0 := by
  have hinc : IsIncreasingGraphSeq (fun n ↦ edgelessNatGraph (n + 1)) := fun n ↦ by simp
  apply (exists_limitingGraph_extending_increasing hinc).choose_spec (completeNatGraph k) 0
  have hev : ∀ n : ℕ, inducedDensity (completeNatGraph k) (edgelessNatGraph (n + 1)) = 0 := by
    intro n
    classical
    rw [inducedDensity_eq_subset_prob]
    suffices h0 : (((edgelessNatGraph (n + 1)).verts.powersetCard
        (completeNatGraph k).order).attach.filter fun U ↦
        ((edgelessNatGraph (n + 1)).induce U.1 (Finset.mem_powersetCard.mp U.2).1).IsIso
          (completeNatGraph k)).card = 0 by
      rw [h0]
      simp
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨U, hU⟩ - ⟨e⟩
    let u₁ : ↥(natIcc k) := ⟨1, mem_natIcc.mpr ⟨le_refl 1, by omega⟩⟩
    let u₂ : ↥(natIcc k) := ⟨2, mem_natIcc.mpr ⟨by omega, hk⟩⟩
    have hne : u₁ ≠ u₂ := by
      intro h
      have hval : (1 : ℕ) = 2 := congrArg Subtype.val h
      omega
    have hadj : (completeNatGraph k).graph.Adj u₁ u₂ := hne
    exact e.symm.map_rel_iff.mpr hadj
  simp [hev]

end Papers.arxiv_2601_12741
