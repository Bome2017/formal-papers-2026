module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Xia,
   "Ollivier--Ricci Idleness Functions and Edge-Connectivity of Hypergraphs"
   (arXiv metadata title: "Lin--Lu--Yau Curvature and Edge-Connectivity of Hypergraphs"),
   arXiv:2608.06029, https://arxiv.org/abs/2608.06029.
   Original paper copyright (c) 2026 Qing Xia, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphCurvature.WeightedForman
public import PaperLib.Combinatorics.Hypergraph.Component
public import PaperLib.Combinatorics.Hypergraph.EdgeInduced
public import PaperLib.Combinatorics.Hypergraph.Metric

/-!
# Preliminaries: Hypergraphs, `2`-Sections, Circuit Rank, and Hypergraph Metric

Foundational definitions and structural lemmas for hypergraphs (`Hypergraph V`), `2`-sections,
circuit rank of finite graphs and Levi incidence graphs, and the discrete hyperpath metric space
`HypergraphMetric H`.

## Main declarations

- `Papers.arxiv_2608_06029.IsLocallyFinite`, `Papers.arxiv_2608_06029.IsFiniteLoopless`,
  `Papers.arxiv_2608_06029.IsLeaf`, `Papers.arxiv_2608_06029.HAdj`: local finiteness,
  finite loopless hyperedges (`2 ≤ e.ncard`), leaves, and strict vertex adjacency.
- `Papers.arxiv_2608_06029.twoSection`, `Papers.arxiv_2608_06029.twoSectionLocallyFinite`,
  `Papers.arxiv_2608_06029.twoSection_degree_eq_mul`,
  `Papers.arxiv_2608_06029.ncard_neighborSet_eq_mul`: the `2`-section graph on `V(H)` and
  degree identity for uniform linear hypergraphs.
- `Papers.arxiv_2608_06029.circuitRank`, `Papers.arxiv_2608_06029.circuitRank_nonneg`,
  `Papers.arxiv_2608_06029.circuitRank_leviGraph`,
  `Papers.arxiv_2608_06029.order_le_size_mul_sub_one_add_one`: graph circuit rank,
  nonnegativity, Levi incidence graph evaluation, and vertex-edge bound.
- `Papers.arxiv_2608_06029.HypergraphMetric`, `Papers.arxiv_2608_06029.toHypergraphMetric`,
  `Papers.arxiv_2608_06029.ofHypergraphMetric`,
  `Papers.arxiv_2608_06029.edist_toHypergraphMetric`: discrete hyperpath metric space and
  canonical equivalences with `V(H)`.

## Source correspondence

- `\label{sec:prelim}` (`arXiv:2608.06029`): Section 2.1 hypergraph, `2`-section,
  and circuit-rank preliminaries.
- `\label{eq:2section-degree}`: `twoSection_degree_eq_mul`, `ncard_neighborSet_eq_mul`.
- `\label{eq:circuit_rank_formula}`, `\label{eq:circuit_rank}`: `circuitRank`,
  `circuitRank_nonneg`, `circuitRank_leviGraph`, `order_le_size_mul_sub_one_add_one`.

## Formalization Notes

None.
-/

@[expose] public section

open Set
open scoped Hypergraph

namespace Papers.arxiv_2608_06029

section HypergraphPrelim

variable {V : Type*}

/-- A hypergraph `H` is *locally finite* if every vertex in `V(H)` belongs to finitely many
hyperedges of `H`. -/
def IsLocallyFinite (H : Hypergraph V) : Prop :=
  ∀ x ∈ V(H), (H.incEdges x).Finite

/-- Definitional unfolding of `IsLocallyFinite`. -/
lemma isLocallyFinite_def (H : Hypergraph V) :
    IsLocallyFinite H ↔ ∀ x ∈ V(H), (H.incEdges x).Finite := Iff.rfl

/-- In a locally finite hypergraph, `H.incEdges x` is finite for every `x : V`. -/
theorem IsLocallyFinite.finite_incEdges {H : Hypergraph V} (hLF : IsLocallyFinite H) (x : V) :
    (H.incEdges x).Finite := by
  by_cases hx : x ∈ V(H)
  · exact hLF x hx
  · rw [H.incEdges_eq_empty_of_notMem hx]; exact Set.finite_empty

/-- Every hypergraph with a finite vertex set is locally finite. -/
theorem isLocallyFinite_of_finite_vertexSet {H : Hypergraph V} (hV : V(H).Finite) :
    IsLocallyFinite H :=
  fun x _ ↦ H.finite_incEdges hV x

/-- Local finiteness is inherited by subhypergraphs. -/
theorem IsLocallyFinite.of_isSubhypergraph {H' H : Hypergraph V} (hLF : IsLocallyFinite H)
    (hsub : H'.IsSubhypergraph H) : IsLocallyFinite H' :=
  fun x _ ↦ (hLF.finite_incEdges x).subset fun _ he ↦ ⟨hsub.2 he.1, he.2⟩

/-- A hypergraph `H` has *finite loopless hyperedges* if every hyperedge `e ∈ E(H)` is finite and
has cardinality at least `2`. -/
def IsFiniteLoopless (H : Hypergraph V) : Prop :=
  ∀ e ∈ E(H), e.Finite ∧ 2 ≤ e.ncard

/-- Definitional unfolding of `IsFiniteLoopless`. -/
lemma isFiniteLoopless_def (H : Hypergraph V) :
    IsFiniteLoopless H ↔ ∀ e ∈ E(H), e.Finite ∧ 2 ≤ e.ncard := Iff.rfl

/-- Every hyperedge of a finite-loopless hypergraph is finite. -/
theorem IsFiniteLoopless.finite_of_mem {H : Hypergraph V} (hFL : IsFiniteLoopless H)
    {e : Set V} (he : e ∈ E(H)) : e.Finite := (hFL e he).1

/-- Every hyperedge of a finite-loopless hypergraph has cardinality at least `2`. -/
theorem IsFiniteLoopless.two_le_ncard {H : Hypergraph V} (hFL : IsFiniteLoopless H)
    {e : Set V} (he : e ∈ E(H)) : 2 ≤ e.ncard := (hFL e he).2

/-- Every finite-loopless hypergraph has nonempty hyperedges. -/
theorem IsFiniteLoopless.hasNonemptyEdges {H : Hypergraph V} (hFL : IsFiniteLoopless H) :
    H.HasNonemptyEdges :=
  fun _ he ↦ (Set.ncard_pos (hFL.finite_of_mem he)).mp (by linarith [hFL.two_le_ncard he])

/-- Every `r`-uniform hypergraph with `2 ≤ r` has finite loopless hyperedges. -/
theorem isFiniteLoopless_of_isUniform {H : Hypergraph V} {r : ℕ} (hu : H.IsUniform r)
    (hr : 2 ≤ r) : IsFiniteLoopless H :=
  fun _ he ↦ ⟨hu.finite_of_mem he, (hu.ncard_eq he).symm ▸ hr⟩

/-- `IsFiniteLoopless` is inherited by subhypergraphs. -/
theorem IsFiniteLoopless.of_isSubhypergraph {H' H : Hypergraph V} (hFL : IsFiniteLoopless H)
    (hsub : H'.IsSubhypergraph H) : IsFiniteLoopless H' :=
  fun _ he ↦ hFL _ (hsub.2 he)

/-- In a locally finite hypergraph with finite hyperedges, every vertex has a finite open
neighborhood. -/
theorem finite_neighborSet_of_isLocallyFinite {H : Hypergraph V} (hLF : IsLocallyFinite H)
    (hFL : IsFiniteLoopless H) (x : V) : (H.neighborSet x).Finite :=
  ((hLF.finite_incEdges x).biUnion fun _ he ↦ hFL.finite_of_mem he.1).subset
    fun _ ⟨_, _, he, hxe, hye⟩ ↦ Set.mem_biUnion ⟨he, hxe⟩ hye

/-- A vertex `x` is a *leaf* of `H` if `x ∈ V(H)` and its incidence degree equals `1`. -/
def IsLeaf (H : Hypergraph V) (x : V) : Prop :=
  x ∈ V(H) ∧ H.degree x = 1

/-- Definitional unfolding of `IsLeaf`. -/
@[simp, grind =]
lemma isLeaf_iff {H : Hypergraph V} {x : V} :
    IsLeaf H x ↔ x ∈ V(H) ∧ H.degree x = 1 := Iff.rfl

/-- Strict hypergraph vertex adjacency: `x` and `y` are distinct vertices sharing a hyperedge of
`H`. -/
def HAdj (H : Hypergraph V) (x y : V) : Prop :=
  x ≠ y ∧ H.Adj x y

/-- Definitional unfolding of `HAdj`. -/
lemma hAdj_def (H : Hypergraph V) (x y : V) :
    HAdj H x y ↔ x ≠ y ∧ H.Adj x y := Iff.rfl

/-- Strict adjacency in `H` coincides with adjacency in `H.primalGraph`. -/
@[grind =]
theorem hAdj_iff_primalGraph_adj {H : Hypergraph V} {x y : V} :
    HAdj H x y ↔ H.primalGraph.Adj x y := Iff.rfl

/-- Symmetry of strict hypergraph adjacency. -/
@[symm]
theorem HAdj.symm {H : Hypergraph V} {x y : V} (h : HAdj H x y) : HAdj H y x :=
  ⟨h.1.symm, h.2.symm⟩

/-- Symmetry equivalence for `HAdj`. -/
theorem hAdj_comm {H : Hypergraph V} {x y : V} : HAdj H x y ↔ HAdj H y x :=
  ⟨HAdj.symm, HAdj.symm⟩

/-- Strictly adjacent vertices are distinct. -/
theorem HAdj.ne {H : Hypergraph V} {x y : V} (h : HAdj H x y) : x ≠ y := h.1

/-- Left vertex-set membership from `HAdj H x y`. -/
theorem HAdj.mem_left {H : Hypergraph V} {x y : V} (h : HAdj H x y) : x ∈ V(H) :=
  let ⟨_, he, hx, _⟩ := h.2; H.mem_vertexSet_of_mem_edgeSet he hx

/-- Right vertex-set membership from `HAdj H x y`. -/
theorem HAdj.mem_right {H : Hypergraph V} {x y : V} (h : HAdj H x y) : y ∈ V(H) :=
  h.symm.mem_left

/-- Strictly adjacent vertices are mutually reachable in `H`. -/
theorem HAdj.vertReachable {H : Hypergraph V} {x y : V} (h : HAdj H x y) :
    H.VertReachable x y := Hypergraph.VertReachable.of_adj h.2

/-- Strictly adjacent vertices have extended hyperpath distance `1`. -/
theorem HAdj.edist_eq_one {H : Hypergraph V} {x y : V} (h : HAdj H x y) :
    H.edist x y = 1 := Hypergraph.edist_eq_one_iff.mpr h

/-- Strictly adjacent vertices have natural hyperpath distance `1`. -/
theorem HAdj.dist_eq_one {H : Hypergraph V} {x y : V} (h : HAdj H x y) :
    H.dist x y = 1 := Hypergraph.dist_eq_one_iff.mpr h

/-- A vertex with a strict neighbor is not isolated. -/
theorem HAdj.not_isIsolated_left {H : Hypergraph V} {x y : V} (h : HAdj H x y) :
    ¬ H.IsIsolated x := let ⟨e, he, hx, _⟩ := h.2; fun hiso ↦ hiso e he hx

/-- In a locally finite hypergraph, a vertex with a strict neighbor has positive incidence
degree. -/
theorem HAdj.degree_pos_left {H : Hypergraph V} (hLF : IsLocallyFinite H) {x y : V}
    (h : HAdj H x y) : 0 < H.degree x :=
  let ⟨e, he, hx, _⟩ := h.2; (Set.ncard_pos (hLF.finite_incEdges x)).mpr ⟨e, he, hx⟩

/-- If an `r`-uniform hypergraph has a pair of strictly adjacent vertices, then `2 ≤ r`. -/
theorem HAdj.two_le_of_isUniform {H : Hypergraph V} {r : ℕ} (hu : H.IsUniform r) {x y : V}
    (h : HAdj H x y) : 2 ≤ r := by
  obtain ⟨hne, e, he, hx, hy⟩ := h
  rw [← hu.ncard_eq he, ← Set.ncard_pair hne]
  exact Set.ncard_le_ncard (Set.pair_subset hx hy) (hu.finite_of_mem he)

/-- In a linear hypergraph, every pair of strictly adjacent vertices belongs to a unique
hyperedge. -/
theorem HAdj.existsUnique_edge_of_isLinear {H : Hypergraph V} (hlin : H.IsLinear) {x y : V}
    (h : HAdj H x y) : ∃! e, e ∈ E(H) ∧ x ∈ e ∧ y ∈ e := by
  obtain ⟨hne, e, he, hx, hy⟩ := h
  refine ⟨e, ⟨he, hx, hy⟩, fun f ⟨hf, hxf, hyf⟩ ↦ ?_⟩
  by_contra hfe
  exact hne (hlin.inter_subsingleton hf he hfe ⟨hxf, hx⟩ ⟨hyf, hy⟩)

/-- Membership in `H.neighborSet x` is equivalent to `HAdj H x y`. -/
theorem mem_neighborSet_iff_hAdj {H : Hypergraph V} {x y : V} :
    y ∈ H.neighborSet x ↔ HAdj H x y := by
  rw [Hypergraph.mem_neighborSet_iff, hAdj_def, ne_comm, Hypergraph.adj_comm]

/-- The *`2`-section* `[H]_2` of a hypergraph `H`: the simple graph on `V(H)` in which two vertices
are adjacent precisely when they are strictly adjacent in `H`. -/
def twoSection (H : Hypergraph V) : SimpleGraph V(H) :=
  H.primalGraph.induce V(H)

/-- Definitional unfolding of `twoSection`. -/
lemma twoSection_def (H : Hypergraph V) :
    twoSection H = H.primalGraph.induce V(H) := rfl

/-- Adjacency characterization in `twoSection H`. -/
@[simp, grind =]
theorem twoSection_adj {H : Hypergraph V} {u v : V(H)} :
    (twoSection H).Adj u v ↔ HAdj H u.1 v.1 := Iff.rfl

/-- Extended shortest-path distance in `twoSection H` agrees with `H.edist`. -/
@[simp, grind =]
theorem twoSection_edist {H : Hypergraph V} (u v : V(H)) :
    (twoSection H).edist u v = H.edist u.1 v.1 :=
  (H.edist_eq_primalGraph_induce_edist u v).symm

/-- Natural shortest-path distance in `twoSection H` agrees with `H.dist`. -/
@[simp, grind =]
theorem twoSection_dist {H : Hypergraph V} (u v : V(H)) :
    (twoSection H).dist u v = H.dist u.1 v.1 := by
  rw [SimpleGraph.dist, twoSection_edist, Hypergraph.dist_def]

/-- Reachability in `twoSection H` agrees with `H.VertReachable`. -/
@[simp, grind =]
theorem twoSection_reachable_iff {H : Hypergraph V} {u v : V(H)} :
    (twoSection H).Reachable u v ↔ H.VertReachable u.1 v.1 :=
  H.primalGraph_induce_reachable_iff

/-- Pushing `Subtype.val` onto `(twoSection H).neighborSet x` recovers `H.neighborSet x.1`. -/
theorem image_val_twoSection_neighborSet {H : Hypergraph V} (x : V(H)) :
    Subtype.val '' (twoSection H).neighborSet x = H.neighborSet x.1 := by
  ext w
  simp only [Set.mem_image, SimpleGraph.mem_neighborSet, twoSection_adj, Subtype.exists,
    mem_neighborSet_iff_hAdj]
  exact ⟨fun ⟨y, _, hxy, hyw⟩ ↦ hyw ▸ hxy, fun hxy ↦ ⟨w, hxy.mem_right, hxy, rfl⟩⟩

/-- Local finiteness of `twoSection H` whenever `H` is locally finite with finite hyperedges. -/
@[instance_reducible]
noncomputable def twoSectionLocallyFinite {H : Hypergraph V} (hLF : IsLocallyFinite H)
    (hFL : IsFiniteLoopless H) : (twoSection H).LocallyFinite := fun x ↦
  (Set.Finite.of_finite_image ((image_val_twoSection_neighborSet x).symm ▸
    finite_neighborSet_of_isLocallyFinite hLF hFL x.1) Subtype.val_injective.injOn).fintype

/-- The degree of `x` in `twoSection H` equals `(H.neighborSet x.1).ncard`. -/
theorem twoSection_degree_eq_ncard_neighborSet {H : Hypergraph V} (x : V(H))
    [Fintype ((twoSection H).neighborSet x)] :
    (twoSection H).degree x = (H.neighborSet x.1).ncard := by
  rw [SimpleGraph.degree, ← Set.ncard_coe_finset, SimpleGraph.coe_neighborFinset,
    ← image_val_twoSection_neighborSet x, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- Under `hLF` and `hFL`, `(twoSection H).degree` using `twoSectionLocallyFinite` equals
`(H.neighborSet x.1).ncard`. -/
theorem twoSection_degree_eq_ncard_neighborSet_of_isLocallyFinite {H : Hypergraph V}
    (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H) (x : V(H)) :
    @SimpleGraph.degree _ (twoSection H) x (twoSectionLocallyFinite hLF hFL x) =
      (H.neighborSet x.1).ncard := by
  let _ := twoSectionLocallyFinite hLF hFL x
  exact twoSection_degree_eq_ncard_neighborSet x

/-- In a locally finite `r`-uniform linear hypergraph, every vertex `x` has open-neighborhood
cardinality `(r - 1) * H.degree x`. -/
theorem ncard_neighborSet_eq_mul {H : Hypergraph V} {r : ℕ} (hLF : IsLocallyFinite H)
    (hu : H.IsUniform r) (hlin : H.IsLinear) (x : V) :
    (H.neighborSet x).ncard = (r - 1) * H.degree x := by
  rcases Nat.lt_or_ge r 2 with hr2 | hr2
  · have hemp : H.neighborSet x = ∅ := Set.eq_empty_of_forall_notMem fun y hy ↦
      Nat.not_le_of_lt hr2 ((mem_neighborSet_iff_hAdj.mp hy).two_le_of_isUniform hu)
    rw [hemp, Set.ncard_empty, Nat.sub_eq_zero_of_le (by omega : r ≤ 1), zero_mul]
  · classical
    have hFL : IsFiniteLoopless H := isFiniteLoopless_of_isUniform hu hr2
    have hfinN : (H.neighborSet x).Finite := finite_neighborSet_of_isLocallyFinite hLF hFL x
    let E₀ : Finset (Set V) := (hLF.finite_incEdges x).toFinset
    let part : Set V → Finset V := fun e ↦
      if he : e ∈ E(H) then ((hu.finite_of_mem he).sdiff (t := {x})).toFinset else ∅
    have hmem_part : ∀ e ∈ E₀, ∀ y : V, y ∈ part e ↔ y ∈ e ∧ y ≠ x := fun e he y ↦ by
      obtain ⟨heE, _⟩ := (Set.Finite.mem_toFinset _).mp he
      simp [part, dite_eq_left heE]
    have htoF : hfinN.toFinset = E₀.biUnion part := by
      ext y
      simp only [Set.Finite.mem_toFinset, mem_neighborSet_iff_hAdj, hAdj_def, Hypergraph.Adj,
        Finset.mem_biUnion]
      constructor
      · rintro ⟨hxy, e, heE, hxe, hye⟩
        have he0 : e ∈ E₀ := (Set.Finite.mem_toFinset _).mpr ⟨heE, hxe⟩
        exact ⟨e, he0, (hmem_part e he0 y).mpr ⟨hye, hxy.symm⟩⟩
      · rintro ⟨e, he0, hy⟩
        obtain ⟨heE, hxe⟩ := (Set.Finite.mem_toFinset _).mp he0
        obtain ⟨hye, hyx⟩ := (hmem_part e he0 y).mp hy
        exact ⟨Ne.symm hyx, e, heE, hxe, hye⟩
    have hdisj : (E₀ : Set (Set V)).PairwiseDisjoint part := fun e₁ he₁ e₂ he₂ hne ↦ by
      obtain ⟨he₁E, hx₁⟩ := (Set.Finite.mem_toFinset _).mp he₁
      obtain ⟨he₂E, hx₂⟩ := (Set.Finite.mem_toFinset _).mp he₂
      refine Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
      obtain ⟨hy₁e, hyx⟩ := (hmem_part e₁ he₁ y).mp hy₁
      obtain ⟨hy₂e, _⟩ := (hmem_part e₂ he₂ y).mp hy₂
      exact hyx (hlin.inter_subsingleton he₁E he₂E hne ⟨hy₁e, hy₂e⟩ ⟨hx₁, hx₂⟩)
    rw [Set.ncard_eq_toFinset_card _ hfinN, htoF, Finset.card_biUnion hdisj]
    have hterm : ∀ e ∈ E₀, (part e).card = r - 1 := fun e he ↦ by
      obtain ⟨heE, hxe⟩ := (Set.Finite.mem_toFinset _).mp he
      have hd : (e \ {x}).Finite := (hu.finite_of_mem heE).sdiff
      have hcard : (part e).card = (e \ {x}).ncard := by
        rw [Set.ncard_eq_toFinset_card _ hd]; simp [part, dite_eq_left heE]
      rw [hcard, Set.ncard_sdiff_singleton_of_mem hxe, hu.ncard_eq heE]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm, Hypergraph.degree_def,
      Set.ncard_eq_toFinset_card _ (hLF.finite_incEdges x)]

/-- In a locally finite `r`-uniform linear hypergraph, the degree of every vertex `x` in
`twoSection H` equals `(r - 1) * H.degree x.1`. -/
theorem twoSection_degree_eq_mul {H : Hypergraph V} {r : ℕ} (hLF : IsLocallyFinite H)
    (hu : H.IsUniform r) (hlin : H.IsLinear) (x : V(H))
    [Fintype ((twoSection H).neighborSet x)] :
    (twoSection H).degree x = (r - 1) * H.degree x.1 := by
  rw [twoSection_degree_eq_ncard_neighborSet x, ncard_neighborSet_eq_mul hLF hu hlin x.1]

end HypergraphPrelim

section CircuitRank

variable {V W : Type*}

/-- The *circuit rank* (cyclomatic number) of a simple graph `G`:
`|E(G)| - |V(G)| + c(G)`. -/
noncomputable def circuitRank (G : SimpleGraph W) : ℤ :=
  (Nat.card G.edgeSet : ℤ) - (Nat.card W : ℤ) + (Nat.card G.ConnectedComponent : ℤ)

/-- Definitional unfolding of `circuitRank`. -/
lemma circuitRank_def (G : SimpleGraph W) :
    circuitRank G =
      (Nat.card G.edgeSet : ℤ) - (Nat.card W : ℤ) + (Nat.card G.ConnectedComponent : ℤ) := rfl

/-- The empty simple graph `⊥` has circuit rank `0`. -/
@[simp]
theorem circuitRank_bot : circuitRank (⊥ : SimpleGraph W) = 0 := by
  have hcc : Nat.card (⊥ : SimpleGraph W).ConnectedComponent = Nat.card W :=
    Nat.card_congr ⟨fun c ↦ c.lift id (fun _ _ p _ ↦ by
        cases p with | nil => rfl | cons hadj _ => exact False.elim hadj),
      (⊥ : SimpleGraph W).connectedComponentMk, fun c ↦ c.ind fun _ ↦ rfl, fun _ ↦ rfl⟩
  simp [circuitRank_def, hcc]

/-- Every finite simple graph has nonnegative circuit rank. -/
theorem circuitRank_nonneg [Finite W] (G : SimpleGraph W) : 0 ≤ circuitRank G := by
  obtain ⟨F, hFG, hacyc, hreach⟩ := G.exists_isAcyclic_reachable_eq_le
  have htree := hacyc.ncard_edgeSet_add_card_connectedComponent
  have hFedge : F.edgeSet.ncard = Nat.card F.edgeSet := (Nat.card_coe_set_eq F.edgeSet).symm
  have hGedge : G.edgeSet.ncard = Nat.card G.edgeSet := (Nat.card_coe_set_eq G.edgeSet).symm
  have hle : Nat.card F.edgeSet ≤ Nat.card G.edgeSet := by
    rw [← hFedge, ← hGedge]
    exact Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hFG) (Set.toFinite G.edgeSet)
  have hcc : Nat.card F.ConnectedComponent = Nat.card G.ConnectedComponent :=
    Nat.card_congr
      { toFun := SimpleGraph.ConnectedComponent.map (.ofLE hFG)
        invFun := fun c ↦ c.lift F.connectedComponentMk (fun _ _ p _ ↦
          SimpleGraph.ConnectedComponent.sound (hreach.symm ▸ p.reachable))
        left_inv := fun c ↦ c.ind fun _ ↦ rfl
        right_inv := fun c ↦ c.ind fun _ ↦ rfl }
  rw [circuitRank_def]; omega

/-- When `H` is connected with nonempty hyperedges, its Levi incidence graph `H.leviGraph` is
connected. -/
theorem leviGraph_connected {H : Hypergraph V} (hc : H.IsConnected) (hne : H.HasNonemptyEdges) :
    H.leviGraph.Connected := by
  obtain ⟨u₀, hu₀⟩ := hc.1
  have hreach_inl : ∀ u v : V(H), H.leviGraph.Reachable (Sum.inl u) (Sum.inl v) := fun u v ↦ by
    have key : ∀ {x y : V} (hx : x ∈ V(H)) (hy : y ∈ V(H)),
        Relation.ReflTransGen H.Adj x y →
        H.leviGraph.Reachable (Sum.inl ⟨x, hx⟩) (Sum.inl ⟨y, hy⟩) := by
      intro x y hx hy hr
      induction hr with
      | refl => exact SimpleGraph.Reachable.refl _
      | @tail z w _ hadj ih =>
        obtain ⟨e, he, hz, hw⟩ := hadj
        have hzV : z ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he hz
        have h1 : H.leviGraph.Adj (Sum.inl ⟨z, hzV⟩) (Sum.inr ⟨e, he⟩) := hz
        have h2 : H.leviGraph.Adj (Sum.inr ⟨e, he⟩) (Sum.inl ⟨w, hy⟩) := hw
        exact (ih hzV).trans (h1.reachable.trans h2.reachable)
    exact key u.2 v.2 (hc.2 u.2 v.2).2.2
  refine (SimpleGraph.connected_iff_exists_forall_reachable H.leviGraph).mpr
    ⟨Sum.inl ⟨u₀, hu₀⟩, ?_⟩
  rintro (v | e)
  · exact hreach_inl ⟨u₀, hu₀⟩ v
  · obtain ⟨w, hwe⟩ := hne e.1 e.2
    have hwV : w ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet e.2 hwe
    have hadj : H.leviGraph.Adj (Sum.inl ⟨w, hwV⟩) (Sum.inr e) := hwe
    exact (hreach_inl ⟨u₀, hu₀⟩ ⟨w, hwV⟩).trans hadj.reachable

/-- When `H` is connected with nonempty hyperedges, `H.leviGraph` has a single connected
component. -/
theorem card_leviGraph_connectedComponent_eq_one {H : Hypergraph V} (hc : H.IsConnected)
    (hne : H.HasNonemptyEdges) : Nat.card H.leviGraph.ConnectedComponent = 1 :=
  SimpleGraph.card_connectedComponent_eq_one_iff.mpr (leviGraph_connected hc hne)

/-- The vertex set `V(H) ⊕ E(H)` of `H.leviGraph` has cardinality `H.order + H.size` when `V(H)`
is finite. -/
theorem card_leviGraph_verts {H : Hypergraph V} (hV : V(H).Finite) :
    Nat.card (V(H) ⊕ E(H)) = H.order + H.size := by
  have _ : Finite V(H) := hV.to_subtype
  have _ : Finite E(H) := (H.finite_edgeSet_of_finite_vertexSet hV).to_subtype
  rw [Nat.card_sum, Nat.card_coe_set_eq, Nat.card_coe_set_eq, Hypergraph.order_def,
    Hypergraph.size_def]

/-- In a finite `r`-uniform hypergraph, `H.leviGraph` has `r * H.size` edges. -/
theorem card_leviGraph_edgeSet {H : Hypergraph V} {r : ℕ} (hV : V(H).Finite)
    (hu : H.IsUniform r) : Nat.card H.leviGraph.edgeSet = r * H.size := by
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  have _ : Finite V(H) := hV.to_subtype
  have _ : Finite E(H) := hE.to_subtype
  let Inc := Σ e : E(H), {v : V(H) // v.1 ∈ e.1}
  let f : Inc → H.leviGraph.edgeSet := fun p ↦ ⟨s(Sum.inl p.2.1, Sum.inr p.1), p.2.2⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun p₁ p₂ heq ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
    · rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨h1, h2⟩ | ⟨h1, _⟩
      · rcases p₁ with ⟨e₁, v₁, _⟩; rcases p₂ with ⟨e₂, v₂, _⟩
        obtain rfl : e₁ = e₂ := Sum.inr.inj h2
        obtain rfl : v₁ = v₂ := Sum.inl.inj h1
        rfl
      · exact nomatch h1
    · rcases q with ⟨a, b⟩
      cases a <;> cases b
      · exact False.elim hq
      · rename_i v e; exact ⟨⟨e, ⟨v, hq⟩⟩, rfl⟩
      · rename_i e v; exact ⟨⟨e, ⟨v, hq⟩⟩, Subtype.ext Sym2.eq_swap⟩
      · exact False.elim hq
  rw [← Nat.card_congr (Equiv.ofBijective f hf_bij)]
  have _ : Fintype E(H) := Fintype.ofFinite E(H)
  rw [Nat.card_sigma]
  have hfiber : ∀ e : E(H), Nat.card {v : V(H) // v.1 ∈ e.1} = r := fun e ↦ by
    have hev : {v : V(H) // v.1 ∈ e.1} ≃ e.1 :=
      ⟨fun v ↦ ⟨v.1.1, v.2⟩, fun x ↦ ⟨⟨x.1, H.mem_vertexSet_of_mem_edgeSet e.2 x.2⟩, x.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr hev, Nat.card_coe_set_eq, hu.ncard_eq e.2]
  simp only [hfiber, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card, smul_eq_mul,
    mul_comm _ r, Hypergraph.size_def, Nat.card_coe_set_eq]

/-- Circuit rank formula for the Levi incidence graph of a finite connected `r`-uniform hypergraph
with nonempty hyperedges (`1 ≤ r`). -/
theorem circuitRank_leviGraph {H : Hypergraph V} {r : ℕ} (hV : V(H).Finite)
    (hu : H.IsUniform r) (hr : 1 ≤ r) (hc : H.IsConnected) :
    circuitRank H.leviGraph = (r : ℤ) * H.size - (H.order + H.size) + 1 := by
  rw [circuitRank_def, card_leviGraph_edgeSet hV hu, card_leviGraph_verts hV,
    card_leviGraph_connectedComponent_eq_one hc (hu.hasNonemptyEdges hr)]
  push_cast; ring

/-- Circuit rank formula for the Levi incidence graph of a finite connected `r`-uniform hypergraph
with `E(H).Nonempty` and `IsFiniteLoopless H`. -/
theorem circuitRank_leviGraph_of_nonempty {H : Hypergraph V} {r : ℕ} (hV : V(H).Finite)
    (hFL : IsFiniteLoopless H) (hu : H.IsUniform r) (hc : H.IsConnected) (hE : E(H).Nonempty) :
    circuitRank H.leviGraph = (r : ℤ) * H.size - (H.order + H.size) + 1 := by
  obtain ⟨e, he⟩ := hE
  have h2 := hFL.two_le_ncard he; rw [hu.ncard_eq he] at h2
  exact circuitRank_leviGraph hV hu (by omega) hc

/-- Vertex-edge upper bound for a finite connected `r`-uniform hypergraph (`1 ≤ r`):
`H.order ≤ H.size * (r - 1) + 1`. -/
theorem order_le_size_mul_sub_one_add_one {H : Hypergraph V} {r : ℕ} (hV : V(H).Finite)
    (hu : H.IsUniform r) (hr : 1 ≤ r) (hc : H.IsConnected) :
    H.order ≤ H.size * (r - 1) + 1 := by
  have _ : Finite V(H) := hV.to_subtype
  have _ : Finite E(H) := (H.finite_edgeSet_of_finite_vertexSet hV).to_subtype
  have hnn : 0 ≤ circuitRank H.leviGraph := circuitRank_nonneg H.leviGraph
  rw [circuitRank_leviGraph hV hu hr hc] at hnn
  have hle : (H.order : ℤ) ≤ (H.size : ℤ) * ((r - 1 : ℕ) : ℤ) + 1 := by
    rw [Nat.cast_sub hr, Nat.cast_one]; linarith
  exact_mod_cast hle

end CircuitRank

section MetricWrapper

variable {V : Type*}

/-- The vertex subtype `V(H)` equipped with the hyperpath extended metric `(H.edist _ _).toENNReal`
and the discrete measurable structure via `SimpleGraph.WithGraphMetric (twoSection H)`. -/
abbrev HypergraphMetric (H : Hypergraph V) : Type _ :=
  SimpleGraph.WithGraphMetric (twoSection H)

/-- Canonical equivalence sending `V(H)` into `HypergraphMetric H`. -/
def toHypergraphMetric (H : Hypergraph V) : V(H) ≃ HypergraphMetric H :=
  SimpleGraph.toGraphMetric (twoSection H)

/-- Canonical equivalence reading vertices in `V(H)` back from `HypergraphMetric H`. -/
def ofHypergraphMetric (H : Hypergraph V) : HypergraphMetric H ≃ V(H) :=
  SimpleGraph.ofGraphMetric (twoSection H)

/-- `ofHypergraphMetric` is left inverse to `toHypergraphMetric`. -/
@[simp, grind =]
theorem ofHypergraphMetric_toHypergraphMetric (H : Hypergraph V) (u : V(H)) :
    ofHypergraphMetric H (toHypergraphMetric H u) = u := rfl

/-- `toHypergraphMetric` is left inverse to `ofHypergraphMetric`. -/
@[simp, grind =]
theorem toHypergraphMetric_ofHypergraphMetric (H : Hypergraph V) (z : HypergraphMetric H) :
    toHypergraphMetric H (ofHypergraphMetric H z) = z := rfl

/-- Extended distance in `HypergraphMetric H` equals `(H.edist u.1 v.1).toENNReal`. -/
@[grind =]
theorem edist_toHypergraphMetric (H : Hypergraph V) (u v : V(H)) :
    edist (toHypergraphMetric H u) (toHypergraphMetric H v) = (H.edist u.1 v.1).toENNReal := by
  change EDist.edist (SimpleGraph.toGraphMetric (twoSection H) u)
    (SimpleGraph.toGraphMetric (twoSection H) v) = _
  rw [SimpleGraph.edist_withGraphMetric, SimpleGraph.ofGraphMetric_toGraphMetric,
    SimpleGraph.ofGraphMetric_toGraphMetric, twoSection_edist]

end MetricWrapper

end Papers.arxiv_2608_06029
