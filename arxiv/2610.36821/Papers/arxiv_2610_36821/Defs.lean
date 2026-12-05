module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Prabha, B. Sandhiya, Paul Manuel, "The
   Edge Geodesic Transversal Problem", arXiv:2610.36821, https://arxiv.org/abs/2610.36821.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_36821/README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BoxProductMetric
public import PaperLib.Combinatorics.SimpleGraph.GeodesicTransversal

/-!
# Edge Geodesic Transversals, the Edge-Cut Transversal Theorem, and Box-Product Geodesics

This module formalizes the foundational definitions, preliminary bounds, the edge-cut transversal
theorem, Cartesian product graph families, and maximal geodesic projections in binary Cartesian
products for R. Prabha, B. Sandhiya, and Paul Manuel, *The Edge Geodesic Transversal Problem*,
`arXiv:2610.36821v1`, under standard Lean axioms:

1. **Edge geodesic transversals and $\mathrm{gt}_e(G)$**: `IsEdgeGeodesicTransversal`,
   `IsEdgeGeodesicHitting`, `edgeGeodesicTransversalNum`, `IsGeodesicTransversalSet`,
   `IsEdgeGeodesicTransversalSet`, subsingleton degeneracy, and isomorphism invariance.
2. **Preliminary vertex-degree bounds**: $\mathrm{gt}(G) \le \mathrm{gt}_e(G)$
   (`geodesicTransversalNum_le_edgeGeodesicTransversalNum`), 1-vertex sharpness
   (`not_le_edgeGeodesicTransversalNum_of_unique`), and
   $\mathrm{gt}_e(G) \le \sum_{u \in S} d_G(u)$ (`edgeGeodesicTransversalNum_le_sum_degree`).
3. **Edge cuts, edge-disjoint maximal geodesics, and the edge-cut transversal theorem**:
   `edgeCut`, `IsEdgeCut`, `edgeCutFinset`, `HasTwoConnectedComponents`, `IsEdgeGeodesicPacking`,
   `edgeGeodesicPackingNum`, `edgeGeodesicTransversalNum_le_card_of_isEdgeCut`,
   `le_edgeGeodesicTransversalNum_of_isEdgeGeodesicPacking`, and
   `edgeGeodesicTransversalNum_eq_card_of_isEdgeCut`.
4. **Cartesian product graph families and box-product maximal geodesics**: `ladderGraph`,
   `stackedPrismGraph`, `dist_boxProd`, `isGeodesic_boxProd_iff`, `isMaximalGeodesic_boxProd_iff`,
   edge-projection correspondences, and lifted edge cuts
   `hasTwoConnectedComponents_deleteEdges_boxProd_fst` / `ncard_edgeSet_inter_edgeCut_boxProd_fst`.

## Main declarations

* `Papers.arxiv_2610_36821.IsEdgeGeodesicTransversal`,
  `Papers.arxiv_2610_36821.IsEdgeGeodesicHitting`,
  `Papers.arxiv_2610_36821.edgeGeodesicTransversalNum`,
  `Papers.arxiv_2610_36821.IsGeodesicTransversalSet`,
  `Papers.arxiv_2610_36821.IsEdgeGeodesicTransversalSet`.
* `Papers.arxiv_2610_36821.geodesicTransversalNum_le_edgeGeodesicTransversalNum`,
  `Papers.arxiv_2610_36821.edgeGeodesicTransversalNum_le_sum_degree`.
* `Papers.arxiv_2610_36821.edgeCut`, `Papers.arxiv_2610_36821.IsEdgeCut`,
  `Papers.arxiv_2610_36821.HasTwoConnectedComponents`,
  `Papers.arxiv_2610_36821.IsEdgeGeodesicPacking`,
  `Papers.arxiv_2610_36821.edgeGeodesicPackingNum`,
  `Papers.arxiv_2610_36821.edgeGeodesicTransversalNum_le_card_of_isEdgeCut`,
  `Papers.arxiv_2610_36821.le_edgeGeodesicTransversalNum_of_isEdgeGeodesicPacking`,
  `Papers.arxiv_2610_36821.edgeGeodesicTransversalNum_eq_card_of_isEdgeCut`.
* `Papers.arxiv_2610_36821.ladderGraph`, `Papers.arxiv_2610_36821.stackedPrismGraph`,
  `Papers.arxiv_2610_36821.dist_boxProd`, `Papers.arxiv_2610_36821.edges_boxProdLeft`,
  `Papers.arxiv_2610_36821.edges_boxProdRight`,
  `Papers.arxiv_2610_36821.isGeodesic_boxProd_iff`,
  `Papers.arxiv_2610_36821.isMaximalGeodesic_boxProd_iff`,
  `Papers.arxiv_2610_36821.ncard_edgeSet_inter_edgeCut_boxProd_fst`.

## Source correspondence

* Abstract & Section 1 (`main.tex` lines 68, 81, 85): `IsEdgeGeodesicTransversal`,
  `edgeGeodesicTransversalNum`, `IsGeodesicTransversalSet`, `IsEdgeGeodesicTransversalSet`.
* Section 3, Lemma 1 (`main.tex` lines 97–103):
  `geodesicTransversalNum_le_edgeGeodesicTransversalNum`.
* Section 3, Lemma 2 (`main.tex` lines 105–111):
  `isEdgeGeodesicTransversal_biUnion_incidenceFinset`,
  `edgeGeodesicTransversalNum_le_sum_degree_of_isGeodesicTransversal`,
  `edgeGeodesicTransversalNum_le_sum_degree`.
* Section 4 (`main.tex` line 128): `edgeCut`, `IsEdgeCut`, `HasTwoConnectedComponents`.
* Section 4, Lemma 3 (`main.tex` lines 130–135):
  `edgeGeodesicTransversalNum_le_card_of_isEdgeCut`,
  `edgeGeodesicTransversalNum_le_card_of_isEdgeCut_toFinset`.
* Section 4, Lemma 4 (`main.tex` lines 137–142):
  `card_le_edgeGeodesicTransversalNum_of_isEdgeGeodesicPacking`,
  `le_edgeGeodesicTransversalNum_of_isEdgeGeodesicPacking`.
* Section 4, Theorem 5 (`main.tex` lines 145–153):
  `edgeGeodesicTransversalNum_eq_card_of_isEdgeCut`,
  `edgeGeodesicTransversalNum_eq_card_of_isEdgeCut_toFinset`,
  `isEdgeGeodesicTransversalSet_of_isEdgeCut`.
* Section 4 (`main.tex` lines 155–156, 431–443): `ladderGraph`, `ladderGraphIsoPathBoxPath`,
  `ladderGraphIsoBoxComm`, `stackedPrismGraph`, `stackedPrismGraphIsoCycleBoxPath`.

## Formalization Notes

None in Sections 1–4 up to Theorem 5 for nontrivial connected graphs ($|V(G)| \ge 2$); on the
degenerate 1-vertex graph $K_1$ (no edges and a unique trivial maximal geodesic of length $0$), no
edge subset hits that maximal geodesic, so Lemmas 1, 2, and 4 include `[Nontrivial V]` explicitly.
-/

@[expose] public section

namespace Papers.arxiv_2610_36821

/-! ### 1. Edge Geodesic Transversals and the $\mathrm{gt}_e$-Number -/

section EdgeGeodesicTransversal
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- On a connected graph with at least two vertices, every maximal geodesic has positive length. -/
theorem length_pos_of_isMaximalGeodesic [Nontrivial V] (hconn : G.Connected) {u v : V}
    {p : G.Walk u v} (hp : p.IsMaximalGeodesic) : 0 < p.length := by
  cases p with
  | nil =>
    obtain ⟨w, hwu⟩ := exists_ne u
    obtain ⟨u', hadj⟩ := (hconn u w).nonempty_neighborSet_left hwu.symm
    have hleft := ((SimpleGraph.Walk.isMaximalGeodesic_iff_forall_adj _).mp hp).2.1 u' hadj.symm
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm, SimpleGraph.dist_self] at hleft
    omega
  | cons _ _ => simp

/-- On a connected graph with at least two vertices, the edge list of every maximal geodesic is
nonempty. -/
theorem edges_nonempty_of_isMaximalGeodesic [Nontrivial V] (hconn : G.Connected) {u v : V}
    {p : G.Walk u v} (hp : p.IsMaximalGeodesic) : p.edges ≠ [] := by
  rw [ne_eq, SimpleGraph.Walk.edges_eq_nil, SimpleGraph.Walk.not_nil_iff_lt_length]
  exact length_pos_of_isMaximalGeodesic hconn hp

/-- A set `S : Set (Sym2 V)` is an **edge geodesic transversal** of `G` if `S ⊆ G.edgeSet` and
every maximal geodesic of `G` traverses at least one edge in `S`. -/
def IsEdgeGeodesicTransversal (G : SimpleGraph V) (S : Set (Sym2 V)) : Prop :=
  S ⊆ G.edgeSet ∧ ∀ ⦃u v : V⦄ (p : G.Walk u v), p.IsMaximalGeodesic → ∃ e ∈ p.edges, e ∈ S

/-- Definitional expansion of `IsEdgeGeodesicTransversal`. -/
theorem isEdgeGeodesicTransversal_def (G : SimpleGraph V) (S : Set (Sym2 V)) :
    IsEdgeGeodesicTransversal G S ↔
      S ⊆ G.edgeSet ∧
        ∀ ⦃u v : V⦄ (p : G.Walk u v), p.IsMaximalGeodesic → ∃ e ∈ p.edges, e ∈ S := Iff.rfl

/-- A set `S : Set (Sym2 V)` is **edge-geodesic hitting** for `G` if every maximal geodesic of `G`
traverses at least one element of `S` (without requiring `S ⊆ G.edgeSet`). -/
def IsEdgeGeodesicHitting (G : SimpleGraph V) (S : Set (Sym2 V)) : Prop :=
  ∀ ⦃u v : V⦄ (p : G.Walk u v), p.IsMaximalGeodesic → ∃ e ∈ p.edges, e ∈ S

/-- Definitional expansion of `IsEdgeGeodesicHitting`. -/
theorem isEdgeGeodesicHitting_def (G : SimpleGraph V) (S : Set (Sym2 V)) :
    IsEdgeGeodesicHitting G S ↔
      ∀ ⦃u v : V⦄ (p : G.Walk u v), p.IsMaximalGeodesic → ∃ e ∈ p.edges, e ∈ S := Iff.rfl

/-- Every edge geodesic transversal is contained in `G.edgeSet`. -/
theorem IsEdgeGeodesicTransversal.subset_edgeSet {S : Set (Sym2 V)}
    (hS : IsEdgeGeodesicTransversal G S) : S ⊆ G.edgeSet := hS.1

/-- Every edge geodesic transversal hits all maximal geodesics of `G`. -/
theorem IsEdgeGeodesicTransversal.isEdgeGeodesicHitting {S : Set (Sym2 V)}
    (hS : IsEdgeGeodesicTransversal G S) : IsEdgeGeodesicHitting G S := hS.2

/-- Superset monotonicity for `IsEdgeGeodesicHitting`. -/
theorem IsEdgeGeodesicHitting.mono {S T : Set (Sym2 V)} (hS : IsEdgeGeodesicHitting G S)
    (hST : S ⊆ T) : IsEdgeGeodesicHitting G T :=
  fun _ _ p hp ↦ let ⟨e, hep, heS⟩ := hS p hp; ⟨e, hep, hST heS⟩

/-- Superset monotonicity within `G.edgeSet` for `IsEdgeGeodesicTransversal`. -/
theorem IsEdgeGeodesicTransversal.mono {S T : Set (Sym2 V)}
    (hS : IsEdgeGeodesicTransversal G S) (hST : S ⊆ T) (hT : T ⊆ G.edgeSet) :
    IsEdgeGeodesicTransversal G T :=
  ⟨hT, hS.isEdgeGeodesicHitting.mono hST⟩

/-- Intersecting any set `S : Set (Sym2 V)` with `G.edgeSet` yields an edge geodesic transversal of
`G` if and only if `S` hits every maximal geodesic of `G`. -/
@[simp, grind =] theorem isEdgeGeodesicTransversal_inter_edgeSet_iff (G : SimpleGraph V)
    (S : Set (Sym2 V)) :
    IsEdgeGeodesicTransversal G (S ∩ G.edgeSet) ↔ IsEdgeGeodesicHitting G S := by
  refine ⟨fun h u v p hp ↦ ?_, fun h ↦ ⟨Set.inter_subset_right, fun u v p hp ↦ ?_⟩⟩
  · obtain ⟨e, hep, heS, -⟩ := h.2 p hp; exact ⟨e, hep, heS⟩
  · obtain ⟨e, hep, heS⟩ := h p hp; exact ⟨e, hep, heS, p.edges_subset_edgeSet hep⟩

/-- On a connected graph with at least two vertices, `G.edgeSet` is an edge geodesic transversal. -/
theorem isEdgeGeodesicTransversal_edgeSet [Nontrivial V] (hconn : G.Connected) :
    IsEdgeGeodesicTransversal G G.edgeSet := by
  refine ⟨subset_rfl, fun u v p hp ↦ ?_⟩
  obtain ⟨e, hep⟩ :=
    List.exists_mem_of_ne_nil p.edges (edges_nonempty_of_isMaximalGeodesic hconn hp)
  exact ⟨e, hep, p.edges_subset_edgeSet hep⟩

/-- On a subsingleton vertex type, `Walk.nil` is a maximal geodesic. -/
theorem isMaximalGeodesic_nil_of_subsingleton [Subsingleton V] (G : SimpleGraph V) (v : V) :
    (SimpleGraph.Walk.nil : G.Walk v v).IsMaximalGeodesic :=
  ⟨SimpleGraph.Walk.isGeodesic_nil, fun _ _ q _ _ ↦ by
    rw [(SimpleGraph.Walk.nil_of_subsingleton q).length_eq_zero]; exact Nat.zero_le _⟩

/-- On a 1-vertex graph (`[Nonempty V] [Subsingleton V]`), no set hits every maximal geodesic. -/
theorem not_isEdgeGeodesicHitting_of_subsingleton [Nonempty V] [Subsingleton V]
    (G : SimpleGraph V) (S : Set (Sym2 V)) : ¬ IsEdgeGeodesicHitting G S := by
  obtain ⟨v⟩ := ‹Nonempty V›
  intro h
  obtain ⟨e, hep, -⟩ := h SimpleGraph.Walk.nil (isMaximalGeodesic_nil_of_subsingleton G v)
  simp at hep

/-- On a 1-vertex graph (`[Nonempty V] [Subsingleton V]`), no edge geodesic transversal exists. -/
theorem not_isEdgeGeodesicTransversal_of_subsingleton [Nonempty V] [Subsingleton V]
    (G : SimpleGraph V) (S : Set (Sym2 V)) : ¬ IsEdgeGeodesicTransversal G S :=
  fun h ↦ not_isEdgeGeodesicHitting_of_subsingleton G S h.2

/-- The **edge geodesic transversal number** $\mathrm{gt}_e(G)$ of a simple graph `G`, defined as
the minimum cardinality of a finite edge geodesic transversal of `G`. -/
noncomputable def edgeGeodesicTransversalNum (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset (Sym2 V), S.card = k ∧ IsEdgeGeodesicTransversal G (S : Set (Sym2 V))}

/-- Definitional expansion of `edgeGeodesicTransversalNum`. -/
theorem edgeGeodesicTransversalNum_def (G : SimpleGraph V) :
    edgeGeodesicTransversalNum G =
      sInf {k : ℕ |
        ∃ S : Finset (Sym2 V), S.card = k ∧ IsEdgeGeodesicTransversal G (S : Set (Sym2 V))} := rfl

/-- On a finite nontrivial connected graph, there exists a finite edge geodesic transversal
achieving cardinality `edgeGeodesicTransversalNum G`. -/
theorem exists_finset_card_eq_edgeGeodesicTransversalNum [Finite V] [Nontrivial V]
    (hconn : G.Connected) :
    ∃ S : Finset (Sym2 V),
      S.card = edgeGeodesicTransversalNum G ∧ IsEdgeGeodesicTransversal G (S : Set (Sym2 V)) := by
  classical
  let _ := Fintype.ofFinite V
  have hne : {k : ℕ | ∃ S : Finset (Sym2 V),
      S.card = k ∧ IsEdgeGeodesicTransversal G (S : Set (Sym2 V))}.Nonempty :=
    ⟨G.edgeFinset.card, G.edgeFinset, rfl, by simpa using isEdgeGeodesicTransversal_edgeSet hconn⟩
  exact Nat.sInf_mem hne

/-- Any finite edge geodesic transversal of `G` has cardinality at least
`edgeGeodesicTransversalNum G`. -/
theorem edgeGeodesicTransversalNum_le_of_isEdgeGeodesicTransversal {S : Finset (Sym2 V)}
    (hS : IsEdgeGeodesicTransversal G (S : Set (Sym2 V))) :
    edgeGeodesicTransversalNum G ≤ S.card := Nat.sInf_le ⟨S, rfl, hS⟩

/-- Any finite edge-geodesic hitting set `S` satisfies `edgeGeodesicTransversalNum G ≤ S.card`. -/
theorem edgeGeodesicTransversalNum_le_of_isEdgeGeodesicHitting {S : Finset (Sym2 V)}
    (hS : IsEdgeGeodesicHitting G (S : Set (Sym2 V))) :
    edgeGeodesicTransversalNum G ≤ S.card := by
  classical
  let T : Finset (Sym2 V) := S.filter (· ∈ G.edgeSet)
  have hT : (T : Set (Sym2 V)) = (S : Set (Sym2 V)) ∩ G.edgeSet := by ext e; simp [T]
  have htrans : IsEdgeGeodesicTransversal G (T : Set (Sym2 V)) := by
    rwa [hT, isEdgeGeodesicTransversal_inter_edgeSet_iff]
  exact (edgeGeodesicTransversalNum_le_of_isEdgeGeodesicTransversal htrans).trans
    (Finset.card_filter_le _ _)

/-- On a nontrivial connected graph with finitely many edges, `edgeGeodesicTransversalNum G` is at
most `G.edgeFinset.card`. -/
theorem edgeGeodesicTransversalNum_le_card_edgeFinset [Fintype G.edgeSet] [Nontrivial V]
    (hconn : G.Connected) : edgeGeodesicTransversalNum G ≤ G.edgeFinset.card :=
  edgeGeodesicTransversalNum_le_of_isEdgeGeodesicTransversal
    (by simpa using isEdgeGeodesicTransversal_edgeSet hconn)

/-- Every finite nontrivial connected graph has edge geodesic transversal number at least `1`. -/
theorem one_le_edgeGeodesicTransversalNum [Finite V] [Nontrivial V] (hconn : G.Connected) :
    1 ≤ edgeGeodesicTransversalNum G := by
  obtain ⟨S, hScard, hS⟩ := exists_finset_card_eq_edgeGeodesicTransversalNum hconn
  have _ : Nonempty V := hconn.nonempty
  obtain ⟨u, v, p, hp⟩ := G.exists_isMaximalGeodesic_of_nonempty
  obtain ⟨e, -, heS⟩ := hS.2 p hp
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨e, heS⟩
  omega

/-- On any subsingleton vertex type (`0` or `1` vertices), `edgeGeodesicTransversalNum G = 0`. -/
@[simp] theorem edgeGeodesicTransversalNum_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    edgeGeodesicTransversalNum G = 0 := by
  by_cases hne : Nonempty V
  · have hemp : {k : ℕ | ∃ S : Finset (Sym2 V),
        S.card = k ∧ IsEdgeGeodesicTransversal G (S : Set (Sym2 V))} = ∅ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      exact fun S _ hS ↦ not_isEdgeGeodesicTransversal_of_subsingleton G S hS
    simp [edgeGeodesicTransversalNum, hemp]
  · have _ : IsEmpty V := not_nonempty_iff.mp hne
    have htrans : IsEdgeGeodesicTransversal G ((∅ : Finset (Sym2 V)) : Set (Sym2 V)) :=
      ⟨by simp, fun u ↦ isEmptyElim u⟩
    exact Nat.eq_zero_of_le_zero (edgeGeodesicTransversalNum_le_of_isEdgeGeodesicTransversal htrans)

/-- A finite vertex subset `S : Finset V` is a **geodesic transversal set** ($\mathrm{gt}$-set) of
`G` if it is a geodesic transversal of minimum cardinality `G.geodesicTransversalNum`. -/
def IsGeodesicTransversalSet (G : SimpleGraph V) (S : Finset V) : Prop :=
  G.IsGeodesicTransversal (S : Set V) ∧ S.card = G.geodesicTransversalNum

/-- Definitional expansion of `IsGeodesicTransversalSet`. -/
@[simp, grind =] theorem isGeodesicTransversalSet_iff (G : SimpleGraph V) (S : Finset V) :
    IsGeodesicTransversalSet G S ↔
      G.IsGeodesicTransversal (S : Set V) ∧ S.card = G.geodesicTransversalNum := Iff.rfl

/-- Alias of `isGeodesicTransversalSet_iff`. -/
theorem isGeodesicTransversalSet_def (G : SimpleGraph V) (S : Finset V) :
    IsGeodesicTransversalSet G S ↔
      G.IsGeodesicTransversal (S : Set V) ∧ S.card = G.geodesicTransversalNum := Iff.rfl

/-- Every finite graph admits a $\mathrm{gt}$-set. -/
theorem exists_isGeodesicTransversalSet [Finite V] (G : SimpleGraph V) :
    ∃ S : Finset V, IsGeodesicTransversalSet G S :=
  let ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_geodesicTransversalNum; ⟨S, hS, hcard⟩

/-- A finite edge subset `S : Finset (Sym2 V)` is an **edge geodesic transversal set**
($\mathrm{gt}_e$-set) of `G` if it is an edge geodesic transversal of minimum cardinality
`edgeGeodesicTransversalNum G`. -/
def IsEdgeGeodesicTransversalSet (G : SimpleGraph V) (S : Finset (Sym2 V)) : Prop :=
  IsEdgeGeodesicTransversal G (S : Set (Sym2 V)) ∧ S.card = edgeGeodesicTransversalNum G

/-- Definitional expansion of `IsEdgeGeodesicTransversalSet`. -/
@[simp, grind =] theorem isEdgeGeodesicTransversalSet_iff (G : SimpleGraph V)
    (S : Finset (Sym2 V)) :
    IsEdgeGeodesicTransversalSet G S ↔
      IsEdgeGeodesicTransversal G (S : Set (Sym2 V)) ∧ S.card = edgeGeodesicTransversalNum G :=
  Iff.rfl

/-- Alias of `isEdgeGeodesicTransversalSet_iff`. -/
theorem isEdgeGeodesicTransversalSet_def (G : SimpleGraph V) (S : Finset (Sym2 V)) :
    IsEdgeGeodesicTransversalSet G S ↔
      IsEdgeGeodesicTransversal G (S : Set (Sym2 V)) ∧ S.card = edgeGeodesicTransversalNum G :=
  Iff.rfl

/-- Every finite nontrivial connected graph admits a $\mathrm{gt}_e$-set. -/
theorem exists_isEdgeGeodesicTransversalSet [Finite V] [Nontrivial V] (hconn : G.Connected) :
    ∃ S : Finset (Sym2 V), IsEdgeGeodesicTransversalSet G S :=
  let ⟨S, hcard, hS⟩ := exists_finset_card_eq_edgeGeodesicTransversalNum hconn; ⟨S, hS, hcard⟩

private lemma walk_edges_map_hom {u v : V} (f : G →g H) (p : G.Walk u v) :
    (p.map f).edges = p.edges.map (Sym2.map f) := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Graph isomorphisms preserve and reflect edge geodesic transversals via `Sym2.map`. -/
theorem Iso.isEdgeGeodesicTransversal_iff (e : G ≃g H) {S : Set (Sym2 V)} :
    IsEdgeGeodesicTransversal H (Sym2.map e '' S) ↔ IsEdgeGeodesicTransversal G S := by
  have hinj : Function.Injective (Sym2.map e) := Sym2.map.injective e.injective
  have hsub : Sym2.map e '' S ⊆ H.edgeSet ↔ S ⊆ G.edgeSet := by
    constructor
    · intro h d hd
      refine Sym2.ind (fun x y hxy ↦ ?_) d hd
      have hmem : Sym2.map e s(x, y) ∈ H.edgeSet := h ⟨s(x, y), hxy, rfl⟩
      exact e.map_rel_iff.mp (by simpa using hmem)
    · rintro h _ ⟨d, hd, rfl⟩
      exact e.toHom.map_mem_edgeSet (h hd)
  refine ⟨fun ⟨hsubH, hhitH⟩ ↦ ⟨hsub.mp hsubH, fun u v p hp ↦ ?_⟩,
    fun ⟨hsubG, hhitG⟩ ↦ ⟨hsub.mpr hsubG, fun u v q hq ↦ ?_⟩⟩
  · obtain ⟨d', hd'p, d, hdS, rfl⟩ := hhitH (p.map e.toHom) (hp.map_iso e)
    rw [walk_edges_map_hom, List.mem_map] at hd'p
    obtain ⟨d₀, hd₀p, heq⟩ := hd'p
    exact ⟨d₀, hd₀p, hinj heq ▸ hdS⟩
  · obtain ⟨d, hdp, hdS⟩ := hhitG (q.map e.symm.toHom) (hq.map_iso e.symm)
    rw [walk_edges_map_hom, List.mem_map] at hdp
    obtain ⟨d', hd'q, rfl⟩ := hdp
    exact ⟨d', hd'q, Sym2.map e.symm d', hdS, by simp [Sym2.map_map]⟩

/-- Graph isomorphisms preserve the edge geodesic transversal number. -/
theorem Iso.edgeGeodesicTransversalNum_eq (e : G ≃g H) :
    edgeGeodesicTransversalNum G = edgeGeodesicTransversalNum H := by
  let emb : Sym2 V ↪ Sym2 W := ⟨Sym2.map e, Sym2.map.injective e.injective⟩
  let embSymm : Sym2 W ↪ Sym2 V := ⟨Sym2.map e.symm, Sym2.map.injective e.symm.injective⟩
  have heq :
      {k : ℕ | ∃ S : Finset (Sym2 V),
        S.card = k ∧ IsEdgeGeodesicTransversal G (S : Set (Sym2 V))} =
      {k : ℕ | ∃ T : Finset (Sym2 W),
        T.card = k ∧ IsEdgeGeodesicTransversal H (T : Set (Sym2 W))} := by
    ext k; constructor
    · rintro ⟨S, rfl, hS⟩
      refine ⟨S.map emb, Finset.card_map _, ?_⟩
      have himg : ((S.map emb : Finset (Sym2 W)) : Set (Sym2 W)) = Sym2.map e '' (S : Set _) := by
        ext d; simp [emb]
      exact himg ▸ (Iso.isEdgeGeodesicTransversal_iff e).mpr hS
    · rintro ⟨T, rfl, hT⟩
      refine ⟨T.map embSymm, Finset.card_map _, ?_⟩
      have himg : ((T.map embSymm : Finset (Sym2 V)) : Set (Sym2 V)) =
          Sym2.map e.symm '' (T : Set _) := by ext d; simp [embSymm]
      exact himg ▸ (Iso.isEdgeGeodesicTransversal_iff e.symm).mpr hT
  simp only [edgeGeodesicTransversalNum, heq]

end EdgeGeodesicTransversal

/-! ### 2. Preliminary Bounds: Vertex Geodesic Transversal Number and Degree Sum (Lemmas 1–2) -/

section PreliminaryBounds

/-- On any finite nontrivial connected graph `G`, $\mathrm{gt}(G) \le \mathrm{gt}_e(G)$. -/
theorem geodesicTransversalNum_le_edgeGeodesicTransversalNum {V : Type*} [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hconn : G.Connected) :
    G.geodesicTransversalNum ≤ edgeGeodesicTransversalNum G := by
  classical
  obtain ⟨T, hTcard, hT⟩ := exists_finset_card_eq_edgeGeodesicTransversalNum hconn
  have hex : ∀ e : Sym2 V, ∃ w : V, w ∈ e :=
    fun e ↦ Sym2.ind (fun a b ↦ ⟨a, Sym2.mem_mk_left a b⟩) e
  choose f hf using hex
  have hS : G.IsGeodesicTransversal ((T.image f : Finset V) : Set V) := fun _ _ p hp ↦ by
    obtain ⟨e, hep, heT⟩ := hT.2 p hp
    exact ⟨f e, SimpleGraph.Walk.mem_support_iff_exists_mem_edges.mpr (Or.inr ⟨e, hep, hf e⟩),
      Finset.mem_coe.mpr (Finset.mem_image_of_mem f heT)⟩
  exact (G.geodesicTransversalNum_le_of_isGeodesicTransversal hS).trans
    (Finset.card_image_le.trans_eq hTcard)

/-- Sharpness of `[Nontrivial V]` in `geodesicTransversalNum_le_edgeGeodesicTransversalNum`: on
`⊤ : SimpleGraph (Fin 1)`, $\mathrm{gt}(K_1) = 1 > 0 = \mathrm{gt}_e(K_1)$. -/
theorem not_le_edgeGeodesicTransversalNum_of_unique :
    ¬ (⊤ : SimpleGraph (Fin 1)).geodesicTransversalNum ≤
      edgeGeodesicTransversalNum (⊤ : SimpleGraph (Fin 1)) := by
  have h1 := SimpleGraph.one_le_geodesicTransversalNum (⊤ : SimpleGraph (Fin 1))
  have h0 := edgeGeodesicTransversalNum_of_subsingleton (⊤ : SimpleGraph (Fin 1))
  omega

private lemma exists_mem_edges_of_mem_support_of_length_pos {V : Type*} {G : SimpleGraph V}
    {u v w : V} {p : G.Walk u v} (hpos : 0 < p.length) (hw : w ∈ p.support) :
    ∃ e ∈ p.edges, w ∈ e := by
  rcases SimpleGraph.Walk.mem_support_iff_exists_mem_edges.mp hw with rfl | ⟨e, hep, hwe⟩
  · have hrev : ¬ p.reverse.Nil := by
      rw [SimpleGraph.Walk.not_nil_iff_lt_length, SimpleGraph.Walk.length_reverse]; exact hpos
    obtain ⟨x, _, _, hq⟩ := SimpleGraph.Walk.not_nil_iff.mp hrev
    have he_rev : s(w, x) ∈ p.reverse.edges := by simp [hq]
    rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he_rev
    exact ⟨s(w, x), he_rev, Sym2.mem_mk_left w x⟩
  · exact ⟨e, hep, hwe⟩

/-- On a finite nontrivial connected graph, the union of incident edge sets over any geodesic
transversal `S` forms an edge geodesic transversal. -/
theorem isEdgeGeodesicTransversal_biUnion_incidenceFinset {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {S : Finset V}
    (hS : G.IsGeodesicTransversal (S : Set V)) :
    IsEdgeGeodesicTransversal G
      ((S.biUnion fun u ↦ G.incidenceFinset u : Finset (Sym2 V)) : Set (Sym2 V)) := by
  refine ⟨fun e he ↦ ?_, fun u v p hp ↦ ?_⟩
  · rw [Finset.mem_coe, Finset.mem_biUnion] at he
    obtain ⟨w, -, hew⟩ := he
    exact SimpleGraph.mem_edgeFinset.mp (G.incidenceFinset_subset w hew)
  · obtain ⟨w, hwp, hwS⟩ := hS p hp
    obtain ⟨e, hep, hwe⟩ := exists_mem_edges_of_mem_support_of_length_pos
      (length_pos_of_isMaximalGeodesic hconn hp) hwp
    refine ⟨e, hep, ?_⟩
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨w, hwS, SimpleGraph.mem_incidenceFinset.mpr ⟨p.edges_subset_edgeSet hep, hwe⟩⟩

/-- On a finite nontrivial connected graph, $\mathrm{gt}_e(G) \le \sum_{u \in S} d_G(u)$ for any
finite geodesic transversal `S`. -/
theorem edgeGeodesicTransversalNum_le_sum_degree_of_isGeodesicTransversal {V : Type*} [Fintype V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    {S : Finset V} (hS : G.IsGeodesicTransversal (S : Set V)) :
    edgeGeodesicTransversalNum G ≤ ∑ u ∈ S, G.degree u := by
  classical
  calc
    edgeGeodesicTransversalNum G
      ≤ (S.biUnion fun u ↦ G.incidenceFinset u).card :=
        edgeGeodesicTransversalNum_le_of_isEdgeGeodesicTransversal
          (isEdgeGeodesicTransversal_biUnion_incidenceFinset hconn hS)
    _ ≤ ∑ u ∈ S, (G.incidenceFinset u).card := Finset.card_biUnion_le
    _ = ∑ u ∈ S, G.degree u := by simp

/-- On a finite nontrivial connected graph, $\mathrm{gt}_e(G) \le \sum_{u \in S} d_G(u)$ for any
$\mathrm{gt}$-set `S` of `G`. -/
theorem edgeGeodesicTransversalNum_le_sum_degree {V : Type*} [Fintype V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {S : Finset V}
    (hS : IsGeodesicTransversalSet G S) :
    edgeGeodesicTransversalNum G ≤ ∑ u ∈ S, G.degree u :=
  edgeGeodesicTransversalNum_le_sum_degree_of_isGeodesicTransversal hconn hS.1

end PreliminaryBounds

/-! ### 3. Edge Cuts, Edge Packings, Lemmas 3–4, and the Edge-Cut Transversal Theorem -/

section EdgeCutTransversal

/-- The **edge cut** $E_G[X, V \setminus X]$ induced by a vertex subset `X : Set V`. -/
def edgeCut {V : Type*} (G : SimpleGraph V) (X : Set V) : Set (Sym2 V) :=
  {e ∈ G.edgeSet | ∃ x ∈ X, ∃ y ∈ Xᶜ, e = s(x, y)}

/-- Definitional expansion of `edgeCut`. -/
theorem edgeCut_def {V : Type*} (G : SimpleGraph V) (X : Set V) :
    edgeCut G X = {e ∈ G.edgeSet | ∃ x ∈ X, ∃ y ∈ Xᶜ, e = s(x, y)} := rfl

/-- Membership characterization for `edgeCut`. -/
@[simp, grind =] theorem mem_edgeCut_iff {V : Type*} {G : SimpleGraph V} {X : Set V} {e : Sym2 V} :
    e ∈ edgeCut G X ↔ e ∈ G.edgeSet ∧ ∃ x ∈ X, ∃ y ∈ Xᶜ, e = s(x, y) := Iff.rfl

/-- `s(u, v)` belongs to `edgeCut G X` iff `u` and `v` are adjacent across `(X, Xᶜ)`. -/
theorem mk_mem_edgeCut_iff {V : Type*} {G : SimpleGraph V} {X : Set V} {u v : V} :
    s(u, v) ∈ edgeCut G X ↔ G.Adj u v ∧ (u ∈ X ∧ v ∉ X ∨ u ∉ X ∧ v ∈ X) := by
  rw [mem_edgeCut_iff, SimpleGraph.mem_edgeSet]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨x, hx, y, hy, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inr ⟨hy, hx⟩
  · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · exact ⟨u, hu, v, hv, rfl⟩
    · exact ⟨v, hv, u, hu, Sym2.eq_swap⟩

/-- Every edge cut of `G` is a subset of `G.edgeSet`. -/
theorem edgeCut_subset_edgeSet {V : Type*} (G : SimpleGraph V) (X : Set V) :
    edgeCut G X ⊆ G.edgeSet := fun _ h ↦ h.1

/-- Symmetry of `edgeCut` under complementation of `X`. -/
@[simp] theorem edgeCut_compl {V : Type*} (G : SimpleGraph V) (X : Set V) :
    edgeCut G Xᶜ = edgeCut G X := by
  ext e; refine Sym2.ind (fun u v ↦ ?_) e
  rw [mk_mem_edgeCut_iff, mk_mem_edgeCut_iff]
  simp [or_comm]

/-- A set `S : Set (Sym2 V)` is an **edge cut** of `G` if `S = edgeCut G X` for some nontrivial
bipartition `(X, Xᶜ)` of `V`. -/
def IsEdgeCut {V : Type*} (G : SimpleGraph V) (S : Set (Sym2 V)) : Prop :=
  ∃ X : Set V, X.Nonempty ∧ Xᶜ.Nonempty ∧ S = edgeCut G X

/-- Definitional expansion of `IsEdgeCut`. -/
theorem isEdgeCut_def {V : Type*} (G : SimpleGraph V) (S : Set (Sym2 V)) :
    IsEdgeCut G S ↔ ∃ X : Set V, X.Nonempty ∧ Xᶜ.Nonempty ∧ S = edgeCut G X := Iff.rfl

/-- Every edge cut of `G` is contained in `G.edgeSet`. -/
theorem IsEdgeCut.subset_edgeSet {V : Type*} {G : SimpleGraph V} {S : Set (Sym2 V)}
    (hS : IsEdgeCut G S) : S ⊆ G.edgeSet := by
  rcases hS with ⟨X, -, -, rfl⟩; exact edgeCut_subset_edgeSet G X

/-- Existence of an edge cut implies that `V` has at least two vertices. -/
theorem IsEdgeCut.nontrivial {V : Type*} {G : SimpleGraph V} {S : Set (Sym2 V)}
    (hS : IsEdgeCut G S) : Nontrivial V := by
  rcases hS with ⟨X, ⟨x, hx⟩, ⟨y, hy⟩, -⟩; exact ⟨⟨x, y, fun hxy ↦ hy (hxy ▸ hx)⟩⟩

/-- Finite edge cut `Finset (Sym2 V)` induced by `X : Finset V` on a finite decidable graph. -/
def edgeCutFinset {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ ∃ x ∈ X, ∃ y, y ∉ X ∧ e = s(x, y)

/-- Definitional expansion of `edgeCutFinset`. -/
theorem edgeCutFinset_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset V) :
    edgeCutFinset G X = G.edgeFinset.filter fun e ↦ ∃ x ∈ X, ∃ y, y ∉ X ∧ e = s(x, y) := rfl

/-- Coercion of `edgeCutFinset G X` to `Set (Sym2 V)` agrees with `edgeCut G (X : Set V)`. -/
@[simp, norm_cast] theorem coe_edgeCutFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    (edgeCutFinset G X : Set (Sym2 V)) = edgeCut G (X : Set V) := by
  ext e; simp [edgeCutFinset, edgeCut]

/-- Membership characterization for `edgeCutFinset`. -/
@[simp] theorem mem_edgeCutFinset {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X : Finset V} {e : Sym2 V} :
    e ∈ edgeCutFinset G X ↔ e ∈ edgeCut G (X : Set V) := by
  rw [← Finset.mem_coe, coe_edgeCutFinset]

/-- Predicate expressing that a simple graph `H` has exactly two connected components. -/
def HasTwoConnectedComponents {V : Type*} (H : SimpleGraph V) : Prop :=
  Nat.card H.ConnectedComponent = 2

/-- Definitional expansion of `HasTwoConnectedComponents`. -/
theorem hasTwoConnectedComponents_def {V : Type*} (H : SimpleGraph V) :
    HasTwoConnectedComponents H ↔ Nat.card H.ConnectedComponent = 2 := Iff.rfl

/-- `H` has two connected components iff two distinct components exhaust `H.ConnectedComponent`. -/
theorem hasTwoConnectedComponents_iff {V : Type*} (H : SimpleGraph V) :
    HasTwoConnectedComponents H ↔
      ∃ c₁ c₂ : H.ConnectedComponent, c₁ ≠ c₂ ∧ ∀ c, c = c₁ ∨ c = c₂ := by
  rw [HasTwoConnectedComponents, Nat.card_eq_two_iff]
  refine exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦ ?_
  simp [Set.ext_iff]

private lemma walk_induce_of_support_subset {V : Type*} {H : SimpleGraph V} {X : Set V}
    {u v : V} (p : H.Walk u v) (hsub : ∀ w ∈ p.support, w ∈ X) :
    (H.induce X).Reachable ⟨u, hsub u p.start_mem_support⟩ ⟨v, hsub v p.end_mem_support⟩ := by
  induction p with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons a b _ hadj q ih =>
    have hadj' : (H.induce X).Adj ⟨a, hsub a (by simp)⟩
        ⟨b, hsub b (by simp [q.start_mem_support])⟩ := hadj
    exact hadj'.reachable.trans (ih fun w hw ↦ hsub w (by simp [hw]))

private lemma not_reachable_of_edgeCut_eq_empty {V : Type*} {H : SimpleGraph V} {X : Set V}
    (hcut : edgeCut H X = ∅) {u v : V} (hu : u ∈ X) (hv : v ∈ Xᶜ) : ¬ H.Reachable u v := by
  rintro ⟨p⟩
  induction p with
  | nil => exact hv hu
  | @cons a b _ hadj _ ih =>
    by_cases hb : b ∈ X
    · exact ih hb hv
    · have hmem : s(a, b) ∈ edgeCut H X := mk_mem_edgeCut_iff.mpr ⟨hadj, Or.inl ⟨hu, hb⟩⟩
      rwa [hcut] at hmem

/-- `H` has two connected components iff `V` splits into `(X, Xᶜ)` with both induced subgraphs
connected and `edgeCut H X = ∅`. -/
theorem hasTwoConnectedComponents_iff_exists_induce_connected {V : Type*} (H : SimpleGraph V) :
    HasTwoConnectedComponents H ↔
      ∃ X : Set V, (H.induce X).Connected ∧ (H.induce Xᶜ).Connected ∧ edgeCut H X = ∅ := by
  rw [hasTwoConnectedComponents_iff]
  have hsupp_conn : ∀ c : H.ConnectedComponent, (H.induce c.supp).Connected := fun c ↦ by
    have _ : Nonempty c.supp := c.nonempty_supp.to_subtype
    refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (hu.trans hv.symm)
    have hsub : ∀ w ∈ p.support, w ∈ c.supp := fun w hw ↦ by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, ← hu]
      exact (SimpleGraph.ConnectedComponent.sound
        (p.reachable_of_mem_support p.start_mem_support hw)).symm
    exact walk_induce_of_support_subset p hsub
  constructor
  · rintro ⟨c₁, c₂, hne, hall⟩
    have hcompl : (c₁.supp)ᶜ = c₂.supp := by
      ext v
      simp only [Set.mem_compl_iff, SimpleGraph.ConnectedComponent.mem_supp_iff]
      rcases hall (H.connectedComponentMk v) with h1 | h2 <;> simp [*, hne.symm]
    refine ⟨c₁.supp, hsupp_conn c₁, hcompl ▸ hsupp_conn c₂, ?_⟩
    ext e; refine Sym2.ind (fun u v ↦ ?_) e
    rw [mk_mem_edgeCut_iff]
    simp only [Set.mem_empty_iff_false, iff_false, not_and]
    intro hadj _; have := c₁.mem_supp_congr_adj hadj; tauto
  · rintro ⟨X, hX, hXc, hcut⟩
    obtain ⟨⟨x₀, hx₀⟩⟩ := hX.nonempty
    obtain ⟨⟨y₀, hy₀⟩⟩ := hXc.nonempty
    refine ⟨H.connectedComponentMk x₀, H.connectedComponentMk y₀,
      fun heq ↦ not_reachable_of_edgeCut_eq_empty hcut hx₀ hy₀
        (SimpleGraph.ConnectedComponent.exact heq),
      SimpleGraph.ConnectedComponent.ind fun v ↦ ?_⟩
    by_cases hv : v ∈ X
    · exact Or.inl (SimpleGraph.ConnectedComponent.sound
        ((hX.preconnected ⟨v, hv⟩ ⟨x₀, hx₀⟩).map (SimpleGraph.Hom.comap Subtype.val H)))
    · exact Or.inr (SimpleGraph.ConnectedComponent.sound
        ((hXc.preconnected ⟨v, hv⟩ ⟨y₀, hy₀⟩).map (SimpleGraph.Hom.comap Subtype.val H)))

/-- Whenever `G.induce X` and `G.induce Xᶜ` are connected, `edgeCut G X` is an edge cut of `G`. -/
theorem isEdgeCut_edgeCut_of_induce_connected {V : Type*} {G : SimpleGraph V} {X : Set V}
    (hX : (G.induce X).Connected) (hXc : (G.induce Xᶜ).Connected) :
    IsEdgeCut G (edgeCut G X) :=
  let ⟨⟨x, hx⟩⟩ := hX.nonempty; let ⟨⟨y, hy⟩⟩ := hXc.nonempty; ⟨X, ⟨x, hx⟩, ⟨y, hy⟩, rfl⟩

/-- Removing `edgeCut G X` disconnects `G` into two connected components whenever both `G.induce X`
and `G.induce Xᶜ` are connected. -/
theorem hasTwoConnectedComponents_deleteEdges_edgeCut {V : Type*} {G : SimpleGraph V} {X : Set V}
    (hX : (G.induce X).Connected) (hXc : (G.induce Xᶜ).Connected) :
    HasTwoConnectedComponents (G.deleteEdges (edgeCut G X)) := by
  rw [hasTwoConnectedComponents_iff_exists_induce_connected]
  refine ⟨X, ?_, ?_, ?_⟩
  · have heq : (G.deleteEdges (edgeCut G X)).induce X = G.induce X := by
      ext ⟨u, hu⟩ ⟨v, hv⟩
      change (G.deleteEdges (edgeCut G X)).Adj u v ↔ G.Adj u v
      rw [SimpleGraph.deleteEdges_adj, mk_mem_edgeCut_iff]
      tauto
    rwa [heq]
  · have heq : (G.deleteEdges (edgeCut G X)).induce Xᶜ = G.induce Xᶜ := by
      ext ⟨u, hu⟩ ⟨v, hv⟩
      change (G.deleteEdges (edgeCut G X)).Adj u v ↔ G.Adj u v
      have hu' : u ∉ X := hu; have hv' : v ∉ X := hv
      rw [SimpleGraph.deleteEdges_adj, mk_mem_edgeCut_iff]
      tauto
    rwa [heq]
  · ext e; refine Sym2.ind (fun u v ↦ ?_) e
    rw [mk_mem_edgeCut_iff, SimpleGraph.deleteEdges_adj, mk_mem_edgeCut_iff]
    simp only [Set.mem_empty_iff_false, iff_false]
    tauto

/-- A family `ℱ` of walks in `G` is an **edge geodesic packing** if every member is a maximal
geodesic and distinct members share no edge. -/
def IsEdgeGeodesicPacking {V : Type*} (G : SimpleGraph V)
    (ℱ : Set (Σ u v : V, G.Walk u v)) : Prop :=
  (∀ p ∈ ℱ, p.2.2.IsMaximalGeodesic) ∧
    ℱ.Pairwise fun p q ↦ ∀ e : Sym2 V, e ∈ p.2.2.edges → e ∉ q.2.2.edges

/-- Definitional expansion of `IsEdgeGeodesicPacking`. -/
theorem isEdgeGeodesicPacking_def {V : Type*} (G : SimpleGraph V)
    (ℱ : Set (Σ u v : V, G.Walk u v)) :
    IsEdgeGeodesicPacking G ℱ ↔
      (∀ p ∈ ℱ, p.2.2.IsMaximalGeodesic) ∧
        ℱ.Pairwise fun p q ↦ ∀ e : Sym2 V, e ∈ p.2.2.edges → e ∉ q.2.2.edges := Iff.rfl

/-- The empty family is an edge geodesic packing. -/
@[simp] theorem isEdgeGeodesicPacking_empty {V : Type*} (G : SimpleGraph V) :
    IsEdgeGeodesicPacking G ∅ :=
  ⟨fun _ h ↦ (Set.notMem_empty _ h).elim, Set.pairwise_empty _⟩

/-- Any maximal geodesic forms a singleton edge geodesic packing. -/
theorem isEdgeGeodesicPacking_singleton {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsMaximalGeodesic) :
    IsEdgeGeodesicPacking G {⟨u, v, p⟩} :=
  ⟨fun _ hq ↦ by rcases Set.mem_singleton_iff.mp hq with rfl; exact hp, Set.pairwise_singleton _ _⟩

/-- Characterization of `IsEdgeGeodesicPacking` via disjointness of `edges.toFinset`. -/
theorem isEdgeGeodesicPacking_iff_disjoint_toFinset {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {ℱ : Set (Σ u v : V, G.Walk u v)} :
    IsEdgeGeodesicPacking G ℱ ↔
      (∀ p ∈ ℱ, p.2.2.IsMaximalGeodesic) ∧
        ℱ.Pairwise fun p q ↦ Disjoint p.2.2.edges.toFinset q.2.2.edges.toFinset := by
  refine and_congr_right fun _ ↦ eq_iff_iff.mp ?_
  congr with p q; simp [Finset.disjoint_left]

/-- Every vertex-disjoint geodesic packing is an edge-disjoint geodesic packing. -/
theorem IsEdgeGeodesicPacking.of_isGeodesicPacking {V : Type*} {G : SimpleGraph V}
    {ℱ : Set (Σ u v : V, G.Walk u v)} (hℱ : G.IsGeodesicPacking ℱ) :
    IsEdgeGeodesicPacking G ℱ := by
  refine ⟨hℱ.1, fun p hp q hq hne e hep heq ↦ ?_⟩
  obtain ⟨w, hwe⟩ : ∃ w : V, w ∈ e := Sym2.ind (fun a b ↦ ⟨a, Sym2.mem_mk_left a b⟩) e
  exact hℱ.2 hp hq hne w
    (SimpleGraph.Walk.mem_support_iff_exists_mem_edges.mpr (Or.inr ⟨e, hep, hwe⟩))
    (SimpleGraph.Walk.mem_support_iff_exists_mem_edges.mpr (Or.inr ⟨e, heq, hwe⟩))

/-- The **edge geodesic packing number** of `G`, defined as the supremum of cardinalities of finite
families of mutually edge-disjoint maximal geodesics in `G`. -/
noncomputable def edgeGeodesicPackingNum {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ ℱ : Finset (Σ u v : V, G.Walk u v),
    ℱ.card = k ∧ IsEdgeGeodesicPacking G (ℱ : Set _)}

/-- Definitional expansion of `edgeGeodesicPackingNum`. -/
theorem edgeGeodesicPackingNum_def {V : Type*} (G : SimpleGraph V) :
    edgeGeodesicPackingNum G =
      sSup {k : ℕ | ∃ ℱ : Finset (Σ u v : V, G.Walk u v),
        ℱ.card = k ∧ IsEdgeGeodesicPacking G (ℱ : Set _)} := rfl

/-- **Finite edge weak duality**: the cardinality of any finite family of mutually edge-disjoint
maximal geodesics is at most the cardinality of any finite edge-geodesic hitting set. -/
theorem card_le_card_of_isEdgeGeodesicPacking_isEdgeGeodesicHitting {V : Type*}
    {G : SimpleGraph V} {ℱ : Finset (Σ u v : V, G.Walk u v)} {S : Finset (Sym2 V)}
    (hℱ : IsEdgeGeodesicPacking G (ℱ : Set _)) (hS : IsEdgeGeodesicHitting G (S : Set (Sym2 V))) :
    ℱ.card ≤ S.card := by
  classical
  have hchoice : ∀ p : Σ u v : V, G.Walk u v, p ∈ ℱ → ∃ e ∈ S, e ∈ p.2.2.edges := fun p hp ↦
    let ⟨e, hep, heS⟩ := hS p.2.2 (hℱ.1 p hp); ⟨e, heS, hep⟩
  choose f hfS hfp using hchoice
  refine Finset.card_le_card_of_injOn
    (fun p ↦ if hp : p ∈ ℱ then f p hp else s(p.1, p.1)) ?_ ?_
  · intro p hp; have hp' : p ∈ ℱ := hp; simpa [hp'] using hfS p hp'
  · intro p hp q hq heq
    have hp' : p ∈ ℱ := hp; have hq' : q ∈ ℱ := hq
    have hfeq : f p hp' = f q hq' := by simpa [hp', hq'] using heq
    by_contra hpq
    exact hℱ.2 hp hq hpq (f p hp') (hfp p hp') (hfeq ▸ hfp q hq')

/-- The cardinality of any finite family of mutually edge-disjoint maximal geodesics is at most the
cardinality of any finite edge geodesic transversal. -/
theorem card_le_card_of_isEdgeGeodesicPacking_isEdgeGeodesicTransversal {V : Type*}
    {G : SimpleGraph V} {ℱ : Finset (Σ u v : V, G.Walk u v)} {S : Finset (Sym2 V)}
    (hℱ : IsEdgeGeodesicPacking G (ℱ : Set _))
    (hS : IsEdgeGeodesicTransversal G (S : Set (Sym2 V))) : ℱ.card ≤ S.card :=
  card_le_card_of_isEdgeGeodesicPacking_isEdgeGeodesicHitting hℱ hS.2

/-- On a finite nontrivial connected graph, there exists a finite edge geodesic packing achieving
cardinality `edgeGeodesicPackingNum G`. -/
theorem exists_finset_card_eq_edgeGeodesicPackingNum {V : Type*} [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hconn : G.Connected) :
    ∃ ℱ : Finset (Σ u v : V, G.Walk u v),
      ℱ.card = edgeGeodesicPackingNum G ∧ IsEdgeGeodesicPacking G (ℱ : Set _) := by
  classical
  let _ := Fintype.ofFinite V
  have hne : {k : ℕ | ∃ ℱ : Finset (Σ u v : V, G.Walk u v),
      ℱ.card = k ∧ IsEdgeGeodesicPacking G (ℱ : Set _)}.Nonempty :=
    ⟨0, ∅, Finset.card_empty, by simp⟩
  refine Nat.sSup_mem hne ⟨G.edgeFinset.card, ?_⟩
  rintro k ⟨ℱ, rfl, hℱ⟩
  exact card_le_card_of_isEdgeGeodesicPacking_isEdgeGeodesicTransversal hℱ
    (by simpa using isEdgeGeodesicTransversal_edgeSet hconn)

/-- On a finite nontrivial connected graph, any finite edge geodesic packing has cardinality at
most `edgeGeodesicPackingNum G`. -/
theorem card_le_edgeGeodesicPackingNum {V : Type*} [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) {ℱ : Finset (Σ u v : V, G.Walk u v)}
    (hℱ : IsEdgeGeodesicPacking G (ℱ : Set _)) : ℱ.card ≤ edgeGeodesicPackingNum G := by
  classical
  let _ := Fintype.ofFinite V
  refine le_csSup ⟨G.edgeFinset.card, ?_⟩ ⟨ℱ, rfl, hℱ⟩
  rintro k ⟨ℱ', rfl, hℱ'⟩
  exact card_le_card_of_isEdgeGeodesicPacking_isEdgeGeodesicTransversal hℱ'
    (by simpa using isEdgeGeodesicTransversal_edgeSet hconn)

/-- Weak duality on finite nontrivial connected graphs:
`edgeGeodesicPackingNum G ≤ edgeGeodesicTransversalNum G`. -/
theorem edgeGeodesicPackingNum_le_edgeGeodesicTransversalNum {V : Type*} [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hconn : G.Connected) :
    edgeGeodesicPackingNum G ≤ edgeGeodesicTransversalNum G := by
  obtain ⟨ℱ, hℱcard, hℱ⟩ := exists_finset_card_eq_edgeGeodesicPackingNum hconn
  obtain ⟨S, hScard, hS⟩ := exists_finset_card_eq_edgeGeodesicTransversalNum hconn
  rw [← hℱcard, ← hScard]
  exact card_le_card_of_isEdgeGeodesicPacking_isEdgeGeodesicTransversal hℱ hS

/-- `(p.edgeSet ∩ S).ncard = 1` iff `p` traverses a unique edge belonging to `S`. -/
theorem ncard_edgeSet_inter_eq_one_iff_existsUnique {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (S : Set (Sym2 V)) :
    (p.edgeSet ∩ S).ncard = 1 ↔ ∃! e : Sym2 V, e ∈ p.edges ∧ e ∈ S := by
  have hfin : (p.edgeSet ∩ S).Finite :=
    (List.finite_toSet p.edges).subset Set.inter_subset_left
  constructor
  · intro h1
    obtain ⟨e, he⟩ := (Set.ncard_pos hfin).mp (by omega)
    refine ⟨e, he, fun e' he' ↦ ?_⟩
    by_contra hne'
    have hsub : ({e', e} : Set (Sym2 V)) ⊆ p.edgeSet ∩ S := fun x hx ↦ by
      rcases Set.mem_insert_iff.mp hx with rfl | hx'
      · exact he'
      · exact Set.mem_singleton_iff.mp hx' ▸ he
    have h2 : 2 ≤ (p.edgeSet ∩ S).ncard := by
      simpa [Set.ncard_pair hne'] using Set.ncard_le_ncard hsub hfin
    omega
  · rintro ⟨e, he, huniq⟩
    have heq : p.edgeSet ∩ S = {e} := Set.ext fun e' ↦
      ⟨fun h ↦ Set.mem_singleton_iff.mpr (huniq e' h), fun h ↦ Set.mem_singleton_iff.mp h ▸ he⟩
    rw [heq, Set.ncard_singleton]

/-- Over a decidable vertex type, `(p.edges.toFinset ∩ S).card = 1` iff `p` traverses a unique
edge belonging to `S`. -/
theorem card_edges_toFinset_inter_eq_one_iff_existsUnique {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (S : Finset (Sym2 V)) :
    (p.edges.toFinset ∩ S).card = 1 ↔ ∃! e : Sym2 V, e ∈ p.edges ∧ e ∈ S := by
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨e, heq⟩
    have hmem : e ∈ p.edges.toFinset ∩ S := heq ▸ Finset.mem_singleton_self e
    rw [Finset.mem_inter, List.mem_toFinset] at hmem
    refine ⟨e, hmem, fun e' he' ↦ ?_⟩
    simpa [heq] using Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr he'.1, he'.2⟩
  · rintro ⟨e, he, huniq⟩
    refine ⟨e, Finset.ext fun e' ↦ ?_⟩
    simp only [Finset.mem_inter, List.mem_toFinset, Finset.mem_singleton]
    exact ⟨huniq e', fun h ↦ h ▸ he⟩

/-- If `S` is an edge cut of `G` and every maximal geodesic of `G` intersects `S` in a single edge,
then `S` is an edge geodesic transversal of `G`. -/
theorem isEdgeGeodesicTransversal_of_isEdgeCut {V : Type*} {G : SimpleGraph V} {S : Set (Sym2 V)}
    (hcut : IsEdgeCut G S)
    (hinter : ∀ ⦃u v : V⦄ (p : G.Walk u v), p.IsMaximalGeodesic → (p.edgeSet ∩ S).ncard = 1) :
    IsEdgeGeodesicTransversal G S := by
  refine ⟨hcut.subset_edgeSet, fun u v p hp ↦ ?_⟩
  obtain ⟨e, ⟨hep, heS⟩, -⟩ := (ncard_edgeSet_inter_eq_one_iff_existsUnique p S).mp (hinter p hp)
  exact ⟨e, hep, heS⟩

/-- **Edge-cut upper bound**: if `S` is a finite edge cut of `G` such that every maximal geodesic
`P` satisfies $|E(P) \cap S| = 1$, then $\mathrm{gt}_e(G) \le |S|$. -/
theorem edgeGeodesicTransversalNum_le_card_of_isEdgeCut {V : Type*} {G : SimpleGraph V}
    {S : Finset (Sym2 V)} (hcut : IsEdgeCut G (S : Set (Sym2 V)))
    (hinter : ∀ ⦃u v : V⦄ (p : G.Walk u v),
      p.IsMaximalGeodesic → (p.edgeSet ∩ (S : Set (Sym2 V))).ncard = 1) :
    edgeGeodesicTransversalNum G ≤ S.card :=
  edgeGeodesicTransversalNum_le_of_isEdgeGeodesicTransversal
    (isEdgeGeodesicTransversal_of_isEdgeCut hcut hinter)

/-- Decidable `Finset`-intersection formulation of
`edgeGeodesicTransversalNum_le_card_of_isEdgeCut`. -/
theorem edgeGeodesicTransversalNum_le_card_of_isEdgeCut_toFinset {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {S : Finset (Sym2 V)} (hcut : IsEdgeCut G (S : Set (Sym2 V)))
    (hinter : ∀ ⦃u v : V⦄ (p : G.Walk u v),
      p.IsMaximalGeodesic → (p.edges.toFinset ∩ S).card = 1) :
    edgeGeodesicTransversalNum G ≤ S.card :=
  edgeGeodesicTransversalNum_le_card_of_isEdgeCut hcut fun _ _ p hp ↦
    (ncard_edgeSet_inter_eq_one_iff_existsUnique p _).mpr
      ((card_edges_toFinset_inter_eq_one_iff_existsUnique p S).mp (hinter p hp))

/-- **Edge-packing lower bound**: on a finite nontrivial connected graph `G`, any finite family `ℱ`
of mutually edge-disjoint maximal geodesics satisfies `ℱ.card ≤ edgeGeodesicTransversalNum G`. -/
theorem card_le_edgeGeodesicTransversalNum_of_isEdgeGeodesicPacking {V : Type*} [Finite V]
    [Nontrivial V] {G : SimpleGraph V} (hconn : G.Connected)
    {ℱ : Finset (Σ u v : V, G.Walk u v)} (hℱ : IsEdgeGeodesicPacking G (ℱ : Set _)) :
    ℱ.card ≤ edgeGeodesicTransversalNum G := by
  obtain ⟨T, hTcard, hT⟩ := exists_finset_card_eq_edgeGeodesicTransversalNum hconn
  rw [← hTcard]
  exact card_le_card_of_isEdgeGeodesicPacking_isEdgeGeodesicTransversal hℱ hT

/-- On a finite nontrivial connected graph `G`, if `G` admits at least `k` mutually edge-disjoint
maximal geodesics, then `k ≤ edgeGeodesicTransversalNum G`. -/
theorem le_edgeGeodesicTransversalNum_of_isEdgeGeodesicPacking {V : Type*} [Finite V]
    [Nontrivial V] {G : SimpleGraph V} (hconn : G.Connected) {k : ℕ}
    (hpack : ∃ ℱ : Finset (Σ u v : V, G.Walk u v),
      k ≤ ℱ.card ∧ IsEdgeGeodesicPacking G (ℱ : Set _)) :
    k ≤ edgeGeodesicTransversalNum G :=
  let ⟨_, hk, hℱ⟩ := hpack
  hk.trans (card_le_edgeGeodesicTransversalNum_of_isEdgeGeodesicPacking hconn hℱ)

/-- Sharpness of `[Nontrivial V]` in `card_le_edgeGeodesicTransversalNum_of_isEdgeGeodesicPacking`:
on `⊤ : SimpleGraph (Fin 1)`, `{⟨0, 0, Walk.nil⟩}` is an edge geodesic packing of cardinality `1`,
while `edgeGeodesicTransversalNum = 0`. -/
theorem not_card_le_edgeGeodesicTransversalNum_of_unique :
    ∃ ℱ : Finset (Σ u v : Fin 1, (⊤ : SimpleGraph (Fin 1)).Walk u v),
      IsEdgeGeodesicPacking (⊤ : SimpleGraph (Fin 1)) (ℱ : Set _) ∧
        ¬ ℱ.card ≤ edgeGeodesicTransversalNum (⊤ : SimpleGraph (Fin 1)) :=
  ⟨{⟨0, 0, SimpleGraph.Walk.nil⟩},
    by simpa using isEdgeGeodesicPacking_singleton (isMaximalGeodesic_nil_of_subsingleton _ 0),
    by simp [edgeGeodesicTransversalNum_of_subsingleton]⟩

/-- General exact evaluation of `edgeGeodesicTransversalNum G` from `S ⊆ G.edgeSet` hitting every
maximal geodesic alongside an edge geodesic packing of cardinality at least `S.card`. -/
theorem edgeGeodesicTransversalNum_eq_card_of_subset_edgeSet {V : Type*} {G : SimpleGraph V}
    {S : Finset (Sym2 V)} (hsub : (S : Set (Sym2 V)) ⊆ G.edgeSet)
    (hhit : IsEdgeGeodesicHitting G (S : Set (Sym2 V)))
    (hpack : ∃ ℱ : Finset (Σ u v : V, G.Walk u v),
      S.card ≤ ℱ.card ∧ IsEdgeGeodesicPacking G (ℱ : Set _)) :
    edgeGeodesicTransversalNum G = S.card := by
  have htransS : IsEdgeGeodesicTransversal G (S : Set (Sym2 V)) := ⟨hsub, hhit⟩
  obtain ⟨T, hTcard, hT⟩ := Nat.sInf_mem
    (s := {m : ℕ | ∃ T : Finset (Sym2 V),
      T.card = m ∧ IsEdgeGeodesicTransversal G (T : Set (Sym2 V))})
    ⟨S.card, S, rfl, htransS⟩
  obtain ⟨ℱ, hSℱ, hℱ⟩ := hpack
  refine le_antisymm (edgeGeodesicTransversalNum_le_of_isEdgeGeodesicTransversal htransS) ?_
  rw [edgeGeodesicTransversalNum, ← hTcard]
  exact hSℱ.trans (card_le_card_of_isEdgeGeodesicPacking_isEdgeGeodesicTransversal hℱ hT)

/-- **Edge-cut transversal theorem**: if `S` is a finite edge cut of `G` such that every maximal
geodesic `P` in `G` satisfies $|E(P) \cap S| = 1$ and `G` admits at least `|S|` mutually
edge-disjoint maximal geodesics, then $\mathrm{gt}_e(G) = |S|$. -/
theorem edgeGeodesicTransversalNum_eq_card_of_isEdgeCut {V : Type*} {G : SimpleGraph V}
    {S : Finset (Sym2 V)} (hcut : IsEdgeCut G (S : Set (Sym2 V)))
    (hinter : ∀ ⦃u v : V⦄ (p : G.Walk u v),
      p.IsMaximalGeodesic → (p.edgeSet ∩ (S : Set (Sym2 V))).ncard = 1)
    (hpack : ∃ ℱ : Finset (Σ u v : V, G.Walk u v),
      S.card ≤ ℱ.card ∧ IsEdgeGeodesicPacking G (ℱ : Set _)) :
    edgeGeodesicTransversalNum G = S.card :=
  let htrans := isEdgeGeodesicTransversal_of_isEdgeCut hcut hinter
  edgeGeodesicTransversalNum_eq_card_of_subset_edgeSet htrans.1 htrans.2 hpack

/-- Under the hypotheses of `edgeGeodesicTransversalNum_eq_card_of_isEdgeCut`, `S` is a
$\mathrm{gt}_e$-set of `G`. -/
theorem isEdgeGeodesicTransversalSet_of_isEdgeCut {V : Type*} {G : SimpleGraph V}
    {S : Finset (Sym2 V)} (hcut : IsEdgeCut G (S : Set (Sym2 V)))
    (hinter : ∀ ⦃u v : V⦄ (p : G.Walk u v),
      p.IsMaximalGeodesic → (p.edgeSet ∩ (S : Set (Sym2 V))).ncard = 1)
    (hpack : ∃ ℱ : Finset (Σ u v : V, G.Walk u v),
      S.card ≤ ℱ.card ∧ IsEdgeGeodesicPacking G (ℱ : Set _)) :
    IsEdgeGeodesicTransversalSet G S :=
  ⟨isEdgeGeodesicTransversal_of_isEdgeCut hcut hinter,
    (edgeGeodesicTransversalNum_eq_card_of_isEdgeCut hcut hinter hpack).symm⟩

/-- Decidable `Finset`-intersection formulation of the edge-cut transversal theorem. -/
theorem edgeGeodesicTransversalNum_eq_card_of_isEdgeCut_toFinset {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {S : Finset (Sym2 V)} (hcut : IsEdgeCut G (S : Set (Sym2 V)))
    (hinter : ∀ ⦃u v : V⦄ (p : G.Walk u v),
      p.IsMaximalGeodesic → (p.edges.toFinset ∩ S).card = 1)
    (hpack : ∃ ℱ : Finset (Σ u v : V, G.Walk u v),
      S.card ≤ ℱ.card ∧ IsEdgeGeodesicPacking G (ℱ : Set _)) :
    edgeGeodesicTransversalNum G = S.card :=
  edgeGeodesicTransversalNum_eq_card_of_isEdgeCut hcut (fun _ _ p hp ↦
    (ncard_edgeSet_inter_eq_one_iff_existsUnique p _).mpr
      ((card_edges_toFinset_inter_eq_one_iff_existsUnique p S).mp (hinter p hp))) hpack

end EdgeCutTransversal

/-! ### 4. Ladder and Stacked Prism Graph Families -/

section ProductGraphFamilies

/-- The **ladder graph** $L_n = P_n \mathbin{\square} K_2$ on `Fin n × Fin 2`. -/
abbrev ladderGraph (n : ℕ) : SimpleGraph (Fin n × Fin 2) := SimpleGraph.pathGraph n □ ⊤

/-- Definitional expansion of `ladderGraph`. -/
theorem ladderGraph_def (n : ℕ) :
    ladderGraph n = SimpleGraph.pathGraph n □ (⊤ : SimpleGraph (Fin 2)) := rfl

/-- Propositional identity $L_n = P_n \mathbin{\square} P_2$. -/
theorem ladderGraph_eq_pathBoxPath (n : ℕ) :
    ladderGraph n = SimpleGraph.pathGraph n □ SimpleGraph.pathGraph 2 := by
  rw [ladderGraph_def, SimpleGraph.pathGraph_two_eq_top]

/-- Canonical graph isomorphism $L_n \simeq_g P_n \mathbin{\square} P_2$. -/
def ladderGraphIsoPathBoxPath (n : ℕ) :
    ladderGraph n ≃g SimpleGraph.pathGraph n □ SimpleGraph.pathGraph 2 where
  toEquiv := Equiv.refl _
  map_rel_iff' := by simp [SimpleGraph.pathGraph_two_eq_top]

@[simp, grind =] theorem ladderGraphIsoPathBoxPath_apply (n : ℕ) (x : Fin n × Fin 2) :
    ladderGraphIsoPathBoxPath n x = x := rfl

@[simp, grind =] theorem ladderGraphIsoPathBoxPath_symm_apply (n : ℕ) (x : Fin n × Fin 2) :
    (ladderGraphIsoPathBoxPath n).symm x = x := rfl

/-- Canonical graph isomorphism $L_n \simeq_g P_2 \mathbin{\square} P_n$. -/
def ladderGraphIsoBoxComm (n : ℕ) :
    ladderGraph n ≃g SimpleGraph.pathGraph 2 □ SimpleGraph.pathGraph n :=
  (ladderGraphIsoPathBoxPath n).trans
    (SimpleGraph.boxProdComm (SimpleGraph.pathGraph n) (SimpleGraph.pathGraph 2))

@[simp, grind =] theorem ladderGraphIsoBoxComm_apply (n : ℕ) (x : Fin n × Fin 2) :
    ladderGraphIsoBoxComm n x = x.swap := rfl

@[simp, grind =] theorem ladderGraphIsoBoxComm_symm_apply (n : ℕ) (x : Fin 2 × Fin n) :
    (ladderGraphIsoBoxComm n).symm x = x.swap := rfl

/-- The ladder graph `ladderGraph n` is connected if and only if `n ≠ 0`. -/
theorem connected_ladderGraph {n : ℕ} : (ladderGraph n).Connected ↔ n ≠ 0 := by
  simp [ladderGraph_def]

/-- The **stacked prism graph** $SP_{n,k} = P_n \mathbin{\square} C_k$ on `Fin n × Fin k`. -/
abbrev stackedPrismGraph (n k : ℕ) : SimpleGraph (Fin n × Fin k) :=
  SimpleGraph.pathGraph n □ SimpleGraph.cycleGraph k

/-- Definitional expansion of `stackedPrismGraph`. -/
theorem stackedPrismGraph_def (n k : ℕ) :
    stackedPrismGraph n k = SimpleGraph.pathGraph n □ SimpleGraph.cycleGraph k := rfl

/-- Canonical graph isomorphism $SP_{n,k} \simeq_g C_k \mathbin{\square} P_n$. -/
def stackedPrismGraphIsoCycleBoxPath (n k : ℕ) :
    stackedPrismGraph n k ≃g SimpleGraph.cycleGraph k □ SimpleGraph.pathGraph n :=
  SimpleGraph.boxProdComm (SimpleGraph.pathGraph n) (SimpleGraph.cycleGraph k)

@[simp, grind =] theorem stackedPrismGraphIsoCycleBoxPath_apply (n k : ℕ) (x : Fin n × Fin k) :
    stackedPrismGraphIsoCycleBoxPath n k x = x.swap := rfl

@[simp, grind =] theorem stackedPrismGraphIsoCycleBoxPath_symm_apply (n k : ℕ)
    (x : Fin k × Fin n) : (stackedPrismGraphIsoCycleBoxPath n k).symm x = x.swap := rfl

/-- `SimpleGraph.cycleGraph k` is connected if and only if `k ≠ 0`. -/
@[simp] theorem connected_cycleGraph_iff {k : ℕ} :
    (SimpleGraph.cycleGraph k).Connected ↔ k ≠ 0 := by
  cases k with
  | zero => simp [SimpleGraph.connected_iff]
  | succ _ => simp [SimpleGraph.connected_cycleGraph_add_one]

/-- `stackedPrismGraph n k` is connected if and only if `n ≠ 0` and `k ≠ 0`. -/
theorem connected_stackedPrismGraph {n k : ℕ} :
    (stackedPrismGraph n k).Connected ↔ n ≠ 0 ∧ k ≠ 0 := by
  simp [stackedPrismGraph_def]

end ProductGraphFamilies

/-! ### 5. Geodesics, Maximal Geodesics, and Edge Cuts in Binary Cartesian Products -/

section BoxProdGeodesics
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Coordinatewise additivity of natural-number graph distance in `G □ H` for reachable pairs. -/
theorem dist_boxProd_of_reachable {x y : V × W} (hG : G.Reachable x.1 y.1)
    (hH : H.Reachable x.2 y.2) :
    (G □ H).dist x y = G.dist x.1 y.1 + H.dist x.2 y.2 := by
  have hGH : (G □ H).Reachable x y := SimpleGraph.reachable_boxProd.mpr ⟨hG, hH⟩
  exact Nat.cast_injective (R := ℕ∞) (by
    rw [hGH.coe_dist_eq_edist, SimpleGraph.edist_boxProd, Nat.cast_add,
      hG.coe_dist_eq_edist, hH.coe_dist_eq_edist])

/-- Coordinatewise additivity of natural-number graph distance in `G □ H` for connected factors. -/
theorem dist_boxProd (hG : G.Connected) (hH : H.Connected) (x y : V × W) :
    (G □ H).dist x y = G.dist x.1 y.1 + H.dist x.2 y.2 :=
  dist_boxProd_of_reachable (hG x.1 y.1) (hH x.2 y.2)

/-- Extended diameter additivity for binary Cartesian products of nonempty graphs. -/
theorem ediam_boxProd [Nonempty V] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G □ H).ediam = G.ediam + H.ediam := by
  refine le_antisymm
    (SimpleGraph.ediam_le_of_edist_le fun x y ↦ by
      rw [SimpleGraph.edist_boxProd]
      exact add_le_add SimpleGraph.edist_le_ediam SimpleGraph.edist_le_ediam) ?_
  by_cases htop : G.ediam = ⊤ ∨ H.ediam = ⊤
  · rcases htop with hGtop | hHtop
    · have hprod : (G □ H).ediam = ⊤ := by
        rw [SimpleGraph.ediam_eq_top]
        intro b hb
        obtain ⟨u₁, u₂, hlt⟩ := (SimpleGraph.ediam_eq_top.mp hGtop) b hb
        refine ⟨(u₁, Classical.arbitrary W), (u₂, Classical.arbitrary W), ?_⟩
        rw [SimpleGraph.edist_boxProd]; exact hlt.trans_le le_self_add
      rw [hprod]; exact le_top
    · have hprod : (G □ H).ediam = ⊤ := by
        rw [SimpleGraph.ediam_eq_top]
        intro b hb
        obtain ⟨w₁, w₂, hlt⟩ := (SimpleGraph.ediam_eq_top.mp hHtop) b hb
        refine ⟨(Classical.arbitrary V, w₁), (Classical.arbitrary V, w₂), ?_⟩
        rw [SimpleGraph.edist_boxProd]; exact hlt.trans_le le_add_self
      rw [hprod]; exact le_top
  · push Not at htop
    obtain ⟨u₁, u₂, hu⟩ := SimpleGraph.exists_edist_eq_ediam_of_ne_top htop.1
    obtain ⟨w₁, w₂, hw⟩ := SimpleGraph.exists_edist_eq_ediam_of_ne_top htop.2
    exact (hu ▸ hw ▸ (SimpleGraph.edist_boxProd (u₁, w₁) (u₂, w₂)).symm).trans_le
      SimpleGraph.edist_le_ediam

/-- Finite diameter additivity for binary Cartesian products of finite connected graphs. -/
theorem diam_boxProd [Finite V] [Finite W] (hG : G.Connected) (hH : H.Connected) :
    (G □ H).diam = G.diam + H.diam := by
  have _ : Nonempty V := hG.nonempty; have _ : Nonempty W := hH.nonempty
  rw [SimpleGraph.diam, ediam_boxProd,
    ← SimpleGraph.natCast_diam_eq_ediam_iff.mpr (SimpleGraph.connected_iff_ediam_ne_top.mp hG),
    ← SimpleGraph.natCast_diam_eq_ediam_iff.mpr (SimpleGraph.connected_iff_ediam_ne_top.mp hH),
    ← Nat.cast_add, ENat.toNat_natCast]

/-- Edge list of a horizontal walk `p.boxProdLeft H b`. -/
theorem edges_boxProdLeft {a₁ a₂ : V} (b : W) (p : G.Walk a₁ a₂) :
    (p.boxProdLeft H b).edges = p.edges.map (Sym2.map fun a ↦ (a, b)) :=
  walk_edges_map_hom (G.boxProdLeft H b).toHom p

/-- Edge list of a vertical walk `p.boxProdRight G a`. -/
theorem edges_boxProdRight (a : V) {b₁ b₂ : W} (p : H.Walk b₁ b₂) :
    (p.boxProdRight G a).edges = p.edges.map (Sym2.map fun b ↦ (a, b)) :=
  walk_edges_map_hom (G.boxProdRight H a).toHom p

/-- Characterization of edges in the lifted horizontal edge cut
`edgeCut (G □ H) (Prod.fst ⁻¹' X)`. -/
theorem mem_edgeCut_boxProd_fst_iff {X : Set V} {e : Sym2 (V × W)} :
    e ∈ edgeCut (G □ H) (Prod.fst ⁻¹' X) ↔
      e ∈ (G □ H).edgeSet ∧ e.map Prod.fst ∈ edgeCut G X := by
  refine Sym2.ind (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ ?_) e
  rw [mk_mem_edgeCut_iff, SimpleGraph.mem_edgeSet, Sym2.map_mk, mk_mem_edgeCut_iff,
    SimpleGraph.boxProd_adj]
  simp only [Set.mem_preimage]
  refine ⟨fun ⟨hadj, hside⟩ ↦ ⟨hadj, ?_, hside⟩, fun ⟨hadj, _, hside⟩ ↦ ⟨hadj, hside⟩⟩
  rcases hadj with ⟨hG, _⟩ | ⟨_, rfl⟩
  · exact hG
  · exfalso; tauto

/-- Left projection of a `G`-step walk in `G □ H`. -/
@[simp] theorem ofBoxProdLeft_cons_left [DecidableEq W] [DecidableRel G.Adj]
    {a₁ a₂ : V} {b : W} {z : V × W}
    (h : (G □ H).Adj (a₁, b) (a₂, b)) (hadj : G.Adj a₁ a₂) (w : (G □ H).Walk (a₂, b) z) :
    (SimpleGraph.Walk.cons h w).ofBoxProdLeft = SimpleGraph.Walk.cons hadj w.ofBoxProdLeft := by
  simp [SimpleGraph.Walk.ofBoxProdLeft, Or.by_cases, hadj]

/-- Left projection of an `H`-step walk in `G □ H`. -/
@[simp] theorem ofBoxProdLeft_cons_right [DecidableEq W] [DecidableRel G.Adj]
    {a : V} {b₁ b₂ : W} {z : V × W}
    (h : (G □ H).Adj (a, b₁) (a, b₂)) (w : (G □ H).Walk (a, b₂) z) :
    (SimpleGraph.Walk.cons h w).ofBoxProdLeft = w.ofBoxProdLeft := by
  simp [SimpleGraph.Walk.ofBoxProdLeft, Or.by_cases]

/-- Right projection of a `G`-step walk in `G □ H`. -/
@[simp] theorem ofBoxProdRight_cons_left [DecidableEq V] [DecidableRel H.Adj]
    {a₁ a₂ : V} {b : W} {z : V × W}
    (h : (G □ H).Adj (a₁, b) (a₂, b)) (w : (G □ H).Walk (a₂, b) z) :
    (SimpleGraph.Walk.cons h w).ofBoxProdRight = w.ofBoxProdRight := by
  simp [SimpleGraph.Walk.ofBoxProdRight, Or.by_cases]

/-- Right projection of an `H`-step walk in `G □ H`. -/
@[simp] theorem ofBoxProdRight_cons_right [DecidableEq V] [DecidableRel H.Adj]
    {a : V} {b₁ b₂ : W} {z : V × W}
    (h : (G □ H).Adj (a, b₁) (a, b₂)) (hadj : H.Adj b₁ b₂) (w : (G □ H).Walk (a, b₂) z) :
    (SimpleGraph.Walk.cons h w).ofBoxProdRight = SimpleGraph.Walk.cons hadj w.ofBoxProdRight := by
  simp [SimpleGraph.Walk.ofBoxProdRight, Or.by_cases, hadj]

/-- Left projection of a vertical walk `w.boxProdRight G a` is trivial. -/
@[simp] theorem ofBoxProdLeft_boxProdRight [DecidableEq W] [DecidableRel G.Adj]
    {a : V} {b₁ b₂ : W} (w : H.Walk b₁ b₂) :
    (w.boxProdRight G a).ofBoxProdLeft = SimpleGraph.Walk.nil := by
  induction w with
  | nil => rfl
  | cons h q ih =>
    change (SimpleGraph.Walk.cons (SimpleGraph.boxProd_adj_right.mpr h)
      (q.boxProdRight G a)).ofBoxProdLeft = SimpleGraph.Walk.nil
    rw [ofBoxProdLeft_cons_right, ih]

/-- Right projection of a horizontal walk `w.boxProdLeft H b` is trivial. -/
@[simp] theorem ofBoxProdRight_boxProdLeft [DecidableEq V] [DecidableRel H.Adj]
    {a₁ a₂ : V} {b : W} (w : G.Walk a₁ a₂) :
    (w.boxProdLeft H b).ofBoxProdRight = SimpleGraph.Walk.nil := by
  induction w with
  | nil => rfl
  | cons h q ih =>
    change (SimpleGraph.Walk.cons (SimpleGraph.boxProd_adj_left.mpr h)
      (q.boxProdLeft H b)).ofBoxProdRight = SimpleGraph.Walk.nil
    rw [ofBoxProdRight_cons_left, ih]

/-- `ofBoxProdLeft` commutes with walk concatenation. -/
@[simp] theorem ofBoxProdLeft_append [DecidableEq W] [DecidableRel G.Adj]
    {x y z : V × W} (p : (G □ H).Walk x y) (q : (G □ H).Walk y z) :
    (p.append q).ofBoxProdLeft = p.ofBoxProdLeft.append q.ofBoxProdLeft := by
  induction p with
  | nil => rfl
  | @cons u v _ h _ ih =>
    rcases u with ⟨a₁, b₁⟩; rcases v with ⟨a₂, b₂⟩
    rcases SimpleGraph.boxProd_adj.mp h with ⟨hG, hb⟩ | ⟨_, ha⟩
    · dsimp at hG hb; subst hb
      simp [SimpleGraph.Walk.cons_append, ofBoxProdLeft_cons_left h hG, ih]
    · dsimp at ha; subst ha
      simp [SimpleGraph.Walk.cons_append, ofBoxProdLeft_cons_right h, ih]

/-- `ofBoxProdRight` commutes with walk concatenation. -/
@[simp] theorem ofBoxProdRight_append [DecidableEq V] [DecidableRel H.Adj]
    {x y z : V × W} (p : (G □ H).Walk x y) (q : (G □ H).Walk y z) :
    (p.append q).ofBoxProdRight = p.ofBoxProdRight.append q.ofBoxProdRight := by
  induction p with
  | nil => rfl
  | @cons u v _ h _ ih =>
    rcases u with ⟨a₁, b₁⟩; rcases v with ⟨a₂, b₂⟩
    rcases SimpleGraph.boxProd_adj.mp h with ⟨_, hb⟩ | ⟨hH, ha⟩
    · dsimp at hb; subst hb
      simp [SimpleGraph.Walk.cons_append, ofBoxProdRight_cons_left h, ih]
    · dsimp at hH ha; subst ha
      simp [SimpleGraph.Walk.cons_append, ofBoxProdRight_cons_right h hH, ih]

/-- A walk in `G □ H` is a geodesic if and only if both coordinate projections are geodesics. -/
theorem isGeodesic_boxProd_iff [DecidableEq V] [DecidableEq W]
    [DecidableRel G.Adj] [DecidableRel H.Adj] {x y : V × W} (p : (G □ H).Walk x y) :
    p.IsGeodesic ↔ p.ofBoxProdLeft.IsGeodesic ∧ p.ofBoxProdRight.IsGeodesic := by
  rcases x with ⟨a₁, b₁⟩; rcases y with ⟨a₂, b₂⟩
  have hlen := p.length_boxProd
  have hdist : (G □ H).dist (a₁, b₁) (a₂, b₂) = G.dist a₁ a₂ + H.dist b₁ b₂ :=
    dist_boxProd_of_reachable ⟨p.ofBoxProdLeft⟩ ⟨p.ofBoxProdRight⟩
  have hleL : G.dist a₁ a₂ ≤ p.ofBoxProdLeft.length := SimpleGraph.dist_le _
  have hleR : H.dist b₁ b₂ ≤ p.ofBoxProdRight.length := SimpleGraph.dist_le _
  simp only [SimpleGraph.Walk.isGeodesic_iff, hlen, hdist]
  change _ ↔ p.ofBoxProdLeft.length = G.dist a₁ a₂ ∧ p.ofBoxProdRight.length = H.dist b₁ b₂
  omega

/-- **Characterization of maximal geodesics in `G □ H`**: a walk in `G □ H` is a maximal geodesic
if and only if both `p.ofBoxProdLeft` and `p.ofBoxProdRight` are maximal geodesics. -/
theorem isMaximalGeodesic_boxProd_iff [DecidableEq V] [DecidableEq W]
    [DecidableRel G.Adj] [DecidableRel H.Adj] {x y : V × W} (p : (G □ H).Walk x y) :
    p.IsMaximalGeodesic ↔
      p.ofBoxProdLeft.IsMaximalGeodesic ∧ p.ofBoxProdRight.IsMaximalGeodesic := by
  rcases x with ⟨a₁, b₁⟩; rcases y with ⟨a₂, b₂⟩
  rw [SimpleGraph.Walk.isMaximalGeodesic_iff_forall_adj,
    SimpleGraph.Walk.isMaximalGeodesic_iff_forall_adj,
    SimpleGraph.Walk.isMaximalGeodesic_iff_forall_adj, isGeodesic_boxProd_iff]
  have hrG : G.Reachable a₁ a₂ := ⟨p.ofBoxProdLeft⟩
  have hrH : H.Reachable b₁ b₂ := ⟨p.ofBoxProdRight⟩
  have hdist0 : (G □ H).dist (a₁, b₁) (a₂, b₂) = G.dist a₁ a₂ + H.dist b₁ b₂ :=
    dist_boxProd_of_reachable hrG hrH
  constructor
  · rintro ⟨⟨hgeoL, hgeoR⟩, hleft, hright⟩
    refine ⟨⟨hgeoL, fun a' ha' ↦ ?_, fun a' ha' ↦ ?_⟩,
      ⟨hgeoR, fun b' hb' ↦ ?_, fun b' hb' ↦ ?_⟩⟩
    · have hd : (G □ H).dist (a', b₁) (a₂, b₂) = G.dist a' a₂ + H.dist b₁ b₂ :=
        dist_boxProd_of_reachable (ha'.reachable.trans hrG) hrH
      have hle := hleft (a', b₁) (SimpleGraph.boxProd_adj_left.mpr ha')
      change G.dist a' a₂ ≤ G.dist a₁ a₂; omega
    · have hd : (G □ H).dist (a₁, b₁) (a', b₂) = G.dist a₁ a' + H.dist b₁ b₂ :=
        dist_boxProd_of_reachable (hrG.trans ha'.reachable) hrH
      have hle := hright (a', b₂) (SimpleGraph.boxProd_adj_left.mpr ha')
      change G.dist a₁ a' ≤ G.dist a₁ a₂; omega
    · have hd : (G □ H).dist (a₁, b') (a₂, b₂) = G.dist a₁ a₂ + H.dist b' b₂ :=
        dist_boxProd_of_reachable hrG (hb'.reachable.trans hrH)
      have hle := hleft (a₁, b') (SimpleGraph.boxProd_adj_right.mpr hb')
      change H.dist b' b₂ ≤ H.dist b₁ b₂; omega
    · have hd : (G □ H).dist (a₁, b₁) (a₂, b') = G.dist a₁ a₂ + H.dist b₁ b' :=
        dist_boxProd_of_reachable hrG (hrH.trans hb'.reachable)
      have hle := hright (a₂, b') (SimpleGraph.boxProd_adj_right.mpr hb')
      change H.dist b₁ b' ≤ H.dist b₁ b₂; omega
  · rintro ⟨⟨hgeoL, hleftL, hrightL⟩, ⟨hgeoR, hleftR, hrightR⟩⟩
    refine ⟨⟨hgeoL, hgeoR⟩, fun ⟨a', b'⟩ hadj ↦ ?_, fun ⟨a', b'⟩ hadj ↦ ?_⟩
    · rcases SimpleGraph.boxProd_adj.mp hadj with ⟨ha', hb'⟩ | ⟨hb', ha'⟩
      · dsimp at ha' hb'; subst hb'
        have hd : (G □ H).dist (a', b') (a₂, b₂) = G.dist a' a₂ + H.dist b' b₂ :=
          dist_boxProd_of_reachable (ha'.reachable.trans hrG) hrH
        have hle : G.dist a' a₂ ≤ G.dist a₁ a₂ := hleftL a' ha'; omega
      · dsimp at hb' ha'; subst ha'
        have hd : (G □ H).dist (a', b') (a₂, b₂) = G.dist a' a₂ + H.dist b' b₂ :=
          dist_boxProd_of_reachable hrG (hb'.reachable.trans hrH)
        have hle : H.dist b' b₂ ≤ H.dist b₁ b₂ := hleftR b' hb'; omega
    · rcases SimpleGraph.boxProd_adj.mp hadj with ⟨ha', hb'⟩ | ⟨hb', ha'⟩
      · dsimp at ha' hb'; subst hb'
        have hd : (G □ H).dist (a₁, b₁) (a', b₂) = G.dist a₁ a' + H.dist b₁ b₂ :=
          dist_boxProd_of_reachable (hrG.trans ha'.reachable) hrH
        have hle : G.dist a₁ a' ≤ G.dist a₁ a₂ := hrightL a' ha'; omega
      · dsimp at hb' ha'; subst ha'
        have hd : (G □ H).dist (a₁, b₁) (a₂, b') = G.dist a₁ a₂ + H.dist b₁ b' :=
          dist_boxProd_of_reachable hrG (hrH.trans hb'.reachable)
        have hle : H.dist b₁ b' ≤ H.dist b₁ b₂ := hrightR b' hb'; omega

/-- Filtering the non-diagonal first-coordinate projections of `p.edges` recovers
`p.ofBoxProdLeft.edges` in exact traversal order. -/
theorem map_fst_filter_edges_eq_edges_ofBoxProdLeft [DecidableEq V] [DecidableEq W]
    [DecidableRel G.Adj] {x y : V × W} (p : (G □ H).Walk x y) :
    (p.edges.filter fun e ↦ ¬ (e.map Prod.fst).IsDiag).map (Sym2.map Prod.fst) =
      p.ofBoxProdLeft.edges := by
  induction p with
  | nil => rfl
  | @cons u v _ h q ih =>
    rcases u with ⟨a₁, b₁⟩; rcases v with ⟨a₂, b₂⟩
    rcases SimpleGraph.boxProd_adj.mp h with ⟨hG, hb⟩ | ⟨_, ha⟩
    · dsimp at hG hb; subst hb
      rw [SimpleGraph.Walk.edges_cons, ofBoxProdLeft_cons_left h hG, SimpleGraph.Walk.edges_cons,
        List.filter_cons_of_pos (by simp [hG.ne]), List.map_cons, Sym2.map_mk, ih]
    · dsimp at ha; subst ha
      rw [SimpleGraph.Walk.edges_cons, ofBoxProdLeft_cons_right h,
        List.filter_cons_of_neg (by simp), ih]

/-- Filtering the non-diagonal second-coordinate projections of `p.edges` recovers
`p.ofBoxProdRight.edges` in exact traversal order. -/
theorem map_snd_filter_edges_eq_edges_ofBoxProdRight [DecidableEq V] [DecidableEq W]
    [DecidableRel H.Adj] {x y : V × W} (p : (G □ H).Walk x y) :
    (p.edges.filter fun e ↦ ¬ (e.map Prod.snd).IsDiag).map (Sym2.map Prod.snd) =
      p.ofBoxProdRight.edges := by
  induction p with
  | nil => rfl
  | @cons u v _ h q ih =>
    rcases u with ⟨a₁, b₁⟩; rcases v with ⟨a₂, b₂⟩
    rcases SimpleGraph.boxProd_adj.mp h with ⟨_, hb⟩ | ⟨hH, ha⟩
    · dsimp at hb; subst hb
      rw [SimpleGraph.Walk.edges_cons, ofBoxProdRight_cons_left h,
        List.filter_cons_of_neg (by simp), ih]
    · dsimp at hH ha; subst ha
      rw [SimpleGraph.Walk.edges_cons, ofBoxProdRight_cons_right h hH, SimpleGraph.Walk.edges_cons,
        List.filter_cons_of_pos (by simp [hH.ne]), List.map_cons, Sym2.map_mk, ih]

/-- Every `G`-direction edge traversed by `p` projects into `p.ofBoxProdLeft.edges`. -/
theorem mem_edges_ofBoxProdLeft_of_mem_edges [DecidableEq W] [DecidableRel G.Adj]
    {x y : V × W} {p : (G □ H).Walk x y}
    {a₁ a₂ : V} {b : W} (he : s((a₁, b), (a₂, b)) ∈ p.edges) :
    s(a₁, a₂) ∈ p.ofBoxProdLeft.edges := by
  classical
  have hG : G.Adj a₁ a₂ := SimpleGraph.boxProd_adj_left.mp (p.adj_of_mem_edges he)
  rw [← map_fst_filter_edges_eq_edges_ofBoxProdLeft, List.mem_map]
  exact ⟨s((a₁, b), (a₂, b)), List.mem_filter.mpr ⟨he, by simp [hG.ne]⟩, rfl⟩

/-- Conversely, every edge `s(a₁, a₂) ∈ p.ofBoxProdLeft.edges` arises from some horizontal edge
`s((a₁, b), (a₂, b)) ∈ p.edges` with `b ∈ p.ofBoxProdRight.support`. -/
theorem exists_mem_edges_of_mem_edges_ofBoxProdLeft [DecidableEq V] [DecidableEq W]
    [DecidableRel G.Adj] [DecidableRel H.Adj] {x y : V × W} {p : (G □ H).Walk x y}
    {a₁ a₂ : V} (he : s(a₁, a₂) ∈ p.ofBoxProdLeft.edges) :
    ∃ b ∈ p.ofBoxProdRight.support, s((a₁, b), (a₂, b)) ∈ p.edges := by
  induction p with
  | nil =>
    change s(a₁, a₂) ∈ [] at he
    cases he
  | @cons u v _ h q ih =>
    rcases u with ⟨u₁, v₁⟩; rcases v with ⟨u₂, v₂⟩
    rcases SimpleGraph.boxProd_adj.mp h with ⟨hG, hv⟩ | ⟨hH, hu⟩
    · dsimp at hG hv; subst hv
      rw [ofBoxProdLeft_cons_left h hG, SimpleGraph.Walk.edges_cons, List.mem_cons] at he
      rw [ofBoxProdRight_cons_left h]
      rcases he with heq | he
      · refine ⟨v₁, q.ofBoxProdRight.start_mem_support, ?_⟩
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Sym2.eq_swap]
      · obtain ⟨b, hb, hmem⟩ := ih he; exact ⟨b, hb, List.mem_cons_of_mem _ hmem⟩
    · dsimp at hH hu; subst hu
      rw [ofBoxProdLeft_cons_right h] at he; rw [ofBoxProdRight_cons_right h hH]
      obtain ⟨b, hb, hmem⟩ := ih he
      exact ⟨b, List.mem_cons_of_mem _ hb, List.mem_cons_of_mem _ hmem⟩

/-- Every `H`-direction edge traversed by `p` projects into `p.ofBoxProdRight.edges`. -/
theorem mem_edges_ofBoxProdRight_of_mem_edges [DecidableEq V] [DecidableRel H.Adj]
    {x y : V × W} {p : (G □ H).Walk x y}
    {a : V} {b₁ b₂ : W} (he : s((a, b₁), (a, b₂)) ∈ p.edges) :
    s(b₁, b₂) ∈ p.ofBoxProdRight.edges := by
  classical
  have hH : H.Adj b₁ b₂ := SimpleGraph.boxProd_adj_right.mp (p.adj_of_mem_edges he)
  rw [← map_snd_filter_edges_eq_edges_ofBoxProdRight, List.mem_map]
  exact ⟨s((a, b₁), (a, b₂)), List.mem_filter.mpr ⟨he, by simp [hH.ne]⟩, rfl⟩

/-- Conversely, every edge `s(b₁, b₂) ∈ p.ofBoxProdRight.edges` arises from some vertical edge
`s((a, b₁), (a, b₂)) ∈ p.edges` with `a ∈ p.ofBoxProdLeft.support`. -/
theorem exists_mem_edges_of_mem_edges_ofBoxProdRight [DecidableEq V] [DecidableEq W]
    [DecidableRel G.Adj] [DecidableRel H.Adj] {x y : V × W} {p : (G □ H).Walk x y}
    {b₁ b₂ : W} (he : s(b₁, b₂) ∈ p.ofBoxProdRight.edges) :
    ∃ a ∈ p.ofBoxProdLeft.support, s((a, b₁), (a, b₂)) ∈ p.edges := by
  induction p with
  | nil =>
    change s(b₁, b₂) ∈ [] at he
    cases he
  | @cons u v _ h q ih =>
    rcases u with ⟨u₁, v₁⟩; rcases v with ⟨u₂, v₂⟩
    rcases SimpleGraph.boxProd_adj.mp h with ⟨hG, hv⟩ | ⟨hH, hu⟩
    · dsimp at hG hv; subst hv
      rw [ofBoxProdRight_cons_left h] at he; rw [ofBoxProdLeft_cons_left h hG]
      obtain ⟨a, ha, hmem⟩ := ih he
      exact ⟨a, List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hmem⟩
    · dsimp at hH hu; subst hu
      rw [ofBoxProdRight_cons_right h hH, SimpleGraph.Walk.edges_cons, List.mem_cons] at he
      rw [ofBoxProdLeft_cons_right h]
      rcases he with heq | he
      · refine ⟨u₁, q.ofBoxProdLeft.start_mem_support, ?_⟩
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Sym2.eq_swap]
      · obtain ⟨a, ha, hmem⟩ := ih he; exact ⟨a, ha, List.mem_cons_of_mem _ hmem⟩

private lemma injOn_of_nodup_map {α β : Type*} {L : List α} {f : α → β}
    (hnodup : (L.map f).Nodup) : Set.InjOn f {x | x ∈ L} := by
  intro x hx y hy hfxy
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  have hi' : i < (L.map f).length := by simpa using hi
  have hj' : j < (L.map f).length := by simpa using hj
  have heq : (L.map f).get ⟨i, hi'⟩ = (L.map f).get ⟨j, hj'⟩ := by
    simpa [List.get_eq_getElem, List.getElem_map] using hfxy
  have hij : i = j := Fin.val_eq_of_eq ((List.nodup_iff_injective_get.mp hnodup) heq)
  subst hij; rfl

/-- For any walk `p` in `G □ H` whose left projection is a trail (in particular, any geodesic),
the number of edges of `p` in `edgeCut (G □ H) (Prod.fst ⁻¹' X)` equals the number of edges of
`p.ofBoxProdLeft` in `edgeCut G X`. -/
theorem ncard_edgeSet_inter_edgeCut_boxProd_fst [DecidableEq W] [DecidableRel G.Adj]
    {x y : V × W} {p : (G □ H).Walk x y}
    (htrail : p.ofBoxProdLeft.IsTrail) (X : Set V) :
    (p.edgeSet ∩ edgeCut (G □ H) (Prod.fst ⁻¹' X)).ncard =
      (p.ofBoxProdLeft.edgeSet ∩ edgeCut G X).ncard := by
  classical
  let L := p.edges.filter fun e ↦ ¬ (e.map Prod.fst).IsDiag
  have hmap : L.map (Sym2.map Prod.fst) = p.ofBoxProdLeft.edges :=
    map_fst_filter_edges_eq_edges_ofBoxProdLeft p
  have hinjL : Set.InjOn (Sym2.map Prod.fst) {e | e ∈ L} :=
    injOn_of_nodup_map (hmap ▸ htrail.edges_nodup)
  have hsub : p.edgeSet ∩ edgeCut (G □ H) (Prod.fst ⁻¹' X) ⊆ {e | e ∈ L} := fun e ⟨hep, hecut⟩ ↦ by
    obtain ⟨-, heG⟩ := mem_edgeCut_boxProd_fst_iff.mp hecut
    exact List.mem_filter.mpr ⟨hep, by simp [G.not_isDiag_of_mem_edgeSet heG.1]⟩
  have himg : Sym2.map Prod.fst '' (p.edgeSet ∩ edgeCut (G □ H) (Prod.fst ⁻¹' X)) =
      p.ofBoxProdLeft.edgeSet ∩ edgeCut G X := by
    ext d; constructor
    · rintro ⟨e, ⟨hep, hecut⟩, rfl⟩
      refine ⟨?_, (mem_edgeCut_boxProd_fst_iff.mp hecut).2⟩
      rw [SimpleGraph.Walk.mem_edgeSet, ← hmap, List.mem_map]
      exact ⟨e, hsub ⟨hep, hecut⟩, rfl⟩
    · rintro ⟨hdL, hdcut⟩
      rw [SimpleGraph.Walk.mem_edgeSet, ← hmap, List.mem_map] at hdL
      obtain ⟨e, heL, rfl⟩ := hdL
      have hep : e ∈ p.edges := (List.mem_filter.mp heL).1
      exact ⟨e, ⟨hep, mem_edgeCut_boxProd_fst_iff.mpr ⟨p.edges_subset_edgeSet hep, hdcut⟩⟩, rfl⟩
  exact himg ▸ (hinjL.mono hsub).ncard_image.symm

/-- Induced subgraph isomorphism `((G □ H).induce (Prod.fst ⁻¹' X)) ≃g (G.induce X) □ H`. -/
def boxProdInduceFstIso (G : SimpleGraph V) (H : SimpleGraph W) (X : Set V) :
    (G □ H).induce (Prod.fst ⁻¹' X) ≃g G.induce X □ H where
  toFun z := (⟨z.1.1, z.2⟩, z.1.2)
  invFun z := ⟨(z.1.1, z.2), z.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by simp

@[simp, grind =] theorem boxProdInduceFstIso_apply (G : SimpleGraph V) (H : SimpleGraph W)
    (X : Set V) (z : V × W) (hz : z ∈ Prod.fst ⁻¹' X) :
    boxProdInduceFstIso G H X ⟨z, hz⟩ = (⟨z.1, hz⟩, z.2) := rfl

@[simp, grind =] theorem boxProdInduceFstIso_symm_apply (G : SimpleGraph V) (H : SimpleGraph W)
    (X : Set V) (x : X) (y : W) :
    ((boxProdInduceFstIso G H X).symm (x, y)).val = (x.val, y) := rfl

/-- If `G.induce X`, `G.induce Xᶜ`, and `H` are connected, then `edgeCut (G □ H) (Prod.fst ⁻¹' X)`
is an edge cut of `G □ H` whose removal leaves two connected components. -/
theorem hasTwoConnectedComponents_deleteEdges_boxProd_fst {X : Set V}
    (hX : (G.induce X).Connected) (hXc : (G.induce Xᶜ).Connected) (hH : H.Connected) :
    IsEdgeCut (G □ H) (edgeCut (G □ H) (Prod.fst ⁻¹' X)) ∧
      HasTwoConnectedComponents ((G □ H).deleteEdges (edgeCut (G □ H) (Prod.fst ⁻¹' X))) := by
  have h1 : ((G □ H).induce (Prod.fst ⁻¹' X)).Connected :=
    (boxProdInduceFstIso G H X).connected_iff.mpr (hX.boxProd hH)
  have h2 : ((G □ H).induce (Prod.fst ⁻¹' X)ᶜ).Connected :=
    (boxProdInduceFstIso G H Xᶜ).connected_iff.mpr (hXc.boxProd hH)
  exact ⟨isEdgeCut_edgeCut_of_induce_connected h1 h2,
    hasTwoConnectedComponents_deleteEdges_edgeCut h1 h2⟩

/-- Characterization of edges in the lifted vertical edge cut
`edgeCut (G □ H) (Prod.snd ⁻¹' Y)`. -/
theorem mem_edgeCut_boxProd_snd_iff {Y : Set W} {e : Sym2 (V × W)} :
    e ∈ edgeCut (G □ H) (Prod.snd ⁻¹' Y) ↔
      e ∈ (G □ H).edgeSet ∧ e.map Prod.snd ∈ edgeCut H Y := by
  refine Sym2.ind (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ ?_) e
  rw [mk_mem_edgeCut_iff, SimpleGraph.mem_edgeSet, Sym2.map_mk, mk_mem_edgeCut_iff,
    SimpleGraph.boxProd_adj]
  simp only [Set.mem_preimage]
  refine ⟨fun ⟨hadj, hside⟩ ↦ ⟨hadj, ?_, hside⟩, fun ⟨hadj, _, hside⟩ ↦ ⟨hadj, hside⟩⟩
  rcases hadj with ⟨_, rfl⟩ | ⟨hH, _⟩
  · exfalso; tauto
  · exact hH

/-- For any walk `p` in `G □ H` whose right projection is a trail (in particular, any geodesic),
the number of edges of `p` in `edgeCut (G □ H) (Prod.snd ⁻¹' Y)` equals the number of edges of
`p.ofBoxProdRight` in `edgeCut H Y`. -/
theorem ncard_edgeSet_inter_edgeCut_boxProd_snd [DecidableEq V] [DecidableRel H.Adj]
    {x y : V × W} {p : (G □ H).Walk x y}
    (htrail : p.ofBoxProdRight.IsTrail) (Y : Set W) :
    (p.edgeSet ∩ edgeCut (G □ H) (Prod.snd ⁻¹' Y)).ncard =
      (p.ofBoxProdRight.edgeSet ∩ edgeCut H Y).ncard := by
  classical
  let L := p.edges.filter fun e ↦ ¬ (e.map Prod.snd).IsDiag
  have hmap : L.map (Sym2.map Prod.snd) = p.ofBoxProdRight.edges :=
    map_snd_filter_edges_eq_edges_ofBoxProdRight p
  have hinjL : Set.InjOn (Sym2.map Prod.snd) {e | e ∈ L} :=
    injOn_of_nodup_map (hmap ▸ htrail.edges_nodup)
  have hsub : p.edgeSet ∩ edgeCut (G □ H) (Prod.snd ⁻¹' Y) ⊆ {e | e ∈ L} := fun e ⟨hep, hecut⟩ ↦ by
    obtain ⟨-, heH⟩ := mem_edgeCut_boxProd_snd_iff.mp hecut
    exact List.mem_filter.mpr ⟨hep, by simp [H.not_isDiag_of_mem_edgeSet heH.1]⟩
  have himg : Sym2.map Prod.snd '' (p.edgeSet ∩ edgeCut (G □ H) (Prod.snd ⁻¹' Y)) =
      p.ofBoxProdRight.edgeSet ∩ edgeCut H Y := by
    ext d; constructor
    · rintro ⟨e, ⟨hep, hecut⟩, rfl⟩
      refine ⟨?_, (mem_edgeCut_boxProd_snd_iff.mp hecut).2⟩
      rw [SimpleGraph.Walk.mem_edgeSet, ← hmap, List.mem_map]
      exact ⟨e, hsub ⟨hep, hecut⟩, rfl⟩
    · rintro ⟨hdR, hdcut⟩
      rw [SimpleGraph.Walk.mem_edgeSet, ← hmap, List.mem_map] at hdR
      obtain ⟨e, heL, rfl⟩ := hdR
      have hep : e ∈ p.edges := (List.mem_filter.mp heL).1
      exact ⟨e, ⟨hep, mem_edgeCut_boxProd_snd_iff.mpr ⟨p.edges_subset_edgeSet hep, hdcut⟩⟩, rfl⟩
  exact himg ▸ (hinjL.mono hsub).ncard_image.symm

end BoxProdGeodesics

/-! ### 6. Benchmark Non-Vacuity Witnesses -/

section Witnesses

/-- On `⊤ : SimpleGraph (Fin 2)`, `{s(0, 1)}` is an edge geodesic transversal, `∅` is not, and
`edgeGeodesicTransversalNum = 1`. -/
theorem edgeGeodesicTransversalNum_top_fin_two :
    IsEdgeGeodesicTransversal (⊤ : SimpleGraph (Fin 2)) {s(0, 1)} ∧
      ¬ IsEdgeGeodesicTransversal (⊤ : SimpleGraph (Fin 2)) ∅ ∧
      edgeGeodesicTransversalNum (⊤ : SimpleGraph (Fin 2)) = 1 := by
  have hconn : (⊤ : SimpleGraph (Fin 2)).Connected := SimpleGraph.connected_top
  have hedge : (⊤ : SimpleGraph (Fin 2)).edgeSet = {s(0, 1)} := by
    ext e; refine Sym2.ind (fun u v ↦ ?_) e
    fin_cases u <;> fin_cases v <;> simp [Sym2.eq_swap]
  have htrans : IsEdgeGeodesicTransversal (⊤ : SimpleGraph (Fin 2)) {s(0, 1)} :=
    hedge ▸ isEdgeGeodesicTransversal_edgeSet hconn
  have hnot : ¬ IsEdgeGeodesicTransversal (⊤ : SimpleGraph (Fin 2)) ∅ := by
    intro hemp
    have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
    have hp : (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil).IsMaximalGeodesic := by
      rw [SimpleGraph.Walk.isMaximalGeodesic_iff_forall_adj]
      refine ⟨SimpleGraph.Walk.isGeodesic_cons_nil hadj, fun u hu ↦ ?_, fun v hv ↦ ?_⟩
      · fin_cases u <;> simp at hu ⊢
      · fin_cases v <;> simp at hv ⊢
    obtain ⟨_, -, he⟩ := hemp.2 _ hp; exact he
  refine ⟨htrans, hnot, le_antisymm ?_ (one_le_edgeGeodesicTransversalNum hconn)⟩
  simpa using edgeGeodesicTransversalNum_le_of_isEdgeGeodesicTransversal
    (S := {s((0 : Fin 2), 1)}) (by simpa using htrans)

end Witnesses

end Papers.arxiv_2610_36821
