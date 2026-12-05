module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Chen, Jialin He, Tianying Xie,
   "Saturation numbers for $3$-uniform Berge-$K_4$", arXiv:2601.18455,
   https://arxiv.org/abs/2601.18455. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.List.Sublists
public import Papers.arxiv_2601_18455.Invariants

import Mathlib.Tactic.FinCases

/-!
# Search and Saturation Verification Algorithms for $3$-Uniform Berge-$K_4$

Incidence-graph and auxiliary bipartite-matching algorithms for enumerating non-isomorphic
$3$-uniform Berge-$K_4$-saturated hypergraphs (`arXiv:2601.18455v1`) under standard Lean axioms.

## Main declarations

- **Incidence & pair-incidence bipartite graphs**: `Papers.arxiv_2601_18455.toLeviVert`,
  `Papers.arxiv_2601_18455.toLeviEdge`,
  `Papers.arxiv_2601_18455.toHypergraph_leviGraph_adj_iff`,
  `Papers.arxiv_2601_18455.pairIncidenceBipartite`,
  `Papers.arxiv_2601_18455.exists_isMatching_pairIncidenceBipartite_iff`,
  `Papers.arxiv_2601_18455.containsBerge_bergeK4Graph_iff_pairIncidenceMatching`.
- **Freeness & saturation checkers**: `Papers.arxiv_2601_18455.alg2IsBergeK4Free`,
  `Papers.arxiv_2601_18455.alg2IsBergeK4Free_eq_true_iff`,
  `Papers.arxiv_2601_18455.commonDeg3Neighbors`,
  `Papers.arxiv_2601_18455.isGoodPair_iff_commonDeg3Neighbors_matching`,
  `Papers.arxiv_2601_18455.alg3LiteralIsBergeK4Saturated`,
  `Papers.arxiv_2601_18455.alg3RepairedIsBergeK4Saturated`,
  `Papers.arxiv_2601_18455.alg3RepairedIsBergeK4Saturated_eq_true_iff`,
  `Papers.arxiv_2601_18455.alg3LiteralIsBergeK4Saturated_sound`,
  `Papers.arxiv_2601_18455.alg3CounterexampleH`,
  `Papers.arxiv_2601_18455.alg3Literal_order5No1_counterexample`.
- **Search pipeline**: `Papers.arxiv_2601_18455.generateCandidateHypergraphs`,
  `Papers.arxiv_2601_18455.selectBergeK4Saturated`,
  `Papers.arxiv_2601_18455.dedupNonIsomorphic`,
  `Papers.arxiv_2601_18455.alg1SearchBergeK4Saturated`,
  `Papers.arxiv_2601_18455.alg1SearchBergeK4Saturated_sound`,
  `Papers.arxiv_2601_18455.alg1SearchBergeK4Saturated_pairwise_not_isIso`,
  `Papers.arxiv_2601_18455.alg1SearchBergeK4Saturated_complete`.

## Source correspondence & errata

- `saturation_numbers_for_Berge_K4-260126.tex`, Section 4 (`Sec: Algorithm`, lines 528–651):
  Algorithms 1–3 (`alg:Searching`, `alg:is_berge_k4_free`, `alg:is_berge_k4_saturated`).
- In Algorithm 3 (line 609), the early-exit test uses `|commonNeighbors| < 3` rather than `< 2`
  (cf. line 591). On Order $5$, No. $1$ in Table 1 (`alg3CounterexampleH`), literal Algorithm 3
  falsely returns `false`, whereas repaired `< 2` (`alg3RepairedIsBergeK4Saturated`) is exact
  (`alg3Literal_order5No1_counterexample`, `alg3RepairedIsBergeK4Saturated_eq_true_iff`).
-/

public section

namespace Papers.arxiv_2601_18455

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### Levi incidence graph and auxiliary pair-incidence bipartite graph -/

section IncidenceAndAuxiliaryGraphs

variable {V : Type*}

/-- Lift a vertex `v : V` to the vertex subtype of `H.toHypergraph`. -/
@[expose] def toLeviVert (H : UniformHypergraph 3 V) (v : V) : H.toHypergraph.vertexSet :=
  ⟨v, H.toHypergraph_vertexSet ▸ Set.mem_univ v⟩
/-- Definitional unfolding of `toLeviVert H v`. -/
lemma toLeviVert_def (H : UniformHypergraph 3 V) (v : V) :
    toLeviVert H v = ⟨v, H.toHypergraph_vertexSet ▸ Set.mem_univ v⟩ := rfl

/-- Lift a hyperedge `e : H.edges` to the edge subtype of `H.toHypergraph`. -/
@[expose] def toLeviEdge (H : UniformHypergraph 3 V) (e : H.edges) : H.toHypergraph.edgeSet :=
  ⟨(e.1 : Set V), coe_mem_toHypergraph_edgeSet.mpr e.2⟩
/-- Definitional unfolding of `toLeviEdge H e`. -/
lemma toLeviEdge_def (H : UniformHypergraph 3 V) (e : H.edges) :
    toLeviEdge H e = ⟨(e.1 : Set V), coe_mem_toHypergraph_edgeSet.mpr e.2⟩ := rfl

/-- Vertex-hyperedge adjacency in `H.toHypergraph.leviGraph` coincides with membership. -/
@[grind =] theorem toHypergraph_leviGraph_adj_iff {H : UniformHypergraph 3 V}
    {v : V} {e : H.edges} :
    H.toHypergraph.leviGraph.Adj (Sum.inl (toLeviVert H v)) (Sum.inr (toLeviEdge H e)) ↔
      v ∈ e.1 := by simp [toLeviVert, toLeviEdge]

/-- Auxiliary bipartite graph on `P ⊕ H.edges` with `Sum.inl p` adjacent to `Sum.inr e` iff
every vertex of `p` belongs to `e`. -/
def pairIncidenceBipartite (H : UniformHypergraph 3 V) (P : Finset (Sym2 V)) :
    SimpleGraph (P ⊕ H.edges) where
  Adj
    | Sum.inl p, Sum.inr e | Sum.inr e, Sum.inl p => ∀ v ∈ p.1, v ∈ e.1
    | _, _ => False
  symm := ⟨fun x y ↦ by cases x <;> cases y <;> exact id⟩
  loopless := ⟨fun x ↦ by cases x <;> exact id⟩
/-- Definitional unfolding of adjacency in `pairIncidenceBipartite H P`. -/
lemma pairIncidenceBipartite_def (H : UniformHypergraph 3 V) (P : Finset (Sym2 V)) :
    (pairIncidenceBipartite H P).Adj = fun x y ↦ match x, y with
      | Sum.inl p, Sum.inr e | Sum.inr e, Sum.inl p => ∀ v ∈ p.1, v ∈ e.1
      | _, _ => False := by rfl
/-- Left-to-right adjacency in `pairIncidenceBipartite H P`. -/
@[simp, grind =] lemma pairIncidenceBipartite_adj_inl_inr {H : UniformHypergraph 3 V}
    {P : Finset (Sym2 V)} {p : P} {e : H.edges} :
    (pairIncidenceBipartite H P).Adj (Sum.inl p) (Sum.inr e) ↔ ∀ v ∈ p.1, v ∈ e.1 := by rfl
/-- Right-to-left adjacency in `pairIncidenceBipartite H P`. -/
@[simp, grind =] lemma pairIncidenceBipartite_adj_inr_inl {H : UniformHypergraph 3 V}
    {P : Finset (Sym2 V)} {e : H.edges} {p : P} :
    (pairIncidenceBipartite H P).Adj (Sum.inr e) (Sum.inl p) ↔ ∀ v ∈ p.1, v ∈ e.1 := by rfl
/-- No two pair nodes in `P` are adjacent in `pairIncidenceBipartite H P`. -/
@[simp] lemma not_pairIncidenceBipartite_adj_inl_inl {H : UniformHypergraph 3 V}
    {P : Finset (Sym2 V)} {p₁ p₂ : P} :
    ¬ (pairIncidenceBipartite H P).Adj (Sum.inl p₁) (Sum.inl p₂) := by exact id
/-- No two hyperedge nodes in `H.edges` are adjacent in `pairIncidenceBipartite H P`. -/
@[simp] lemma not_pairIncidenceBipartite_adj_inr_inr {H : UniformHypergraph 3 V}
    {P : Finset (Sym2 V)} {e₁ e₂ : H.edges} :
    ¬ (pairIncidenceBipartite H P).Adj (Sum.inr e₁) (Sum.inr e₂) := by exact id

/-- Adjacency in `pairIncidenceBipartite H P` reduces to common incidence in `leviGraph`. -/
theorem pairIncidenceBipartite_adj_iff_leviGraph {H : UniformHypergraph 3 V}
    {P : Finset (Sym2 V)} {p : P} {e : H.edges} :
    (pairIncidenceBipartite H P).Adj (Sum.inl p) (Sum.inr e) ↔ ∀ v ∈ p.1,
      H.toHypergraph.leviGraph.Adj (Sum.inl (toLeviVert H v)) (Sum.inr (toLeviEdge H e)) := by
  simp [toLeviVert, toLeviEdge]

/-- Decidability of adjacency in `pairIncidenceBipartite H P`. -/
instance instDecidableRelPairIncidenceBipartiteAdj [DecidableEq V]
    (H : UniformHypergraph 3 V) (P : Finset (Sym2 V)) :
    DecidableRel (pairIncidenceBipartite H P).Adj
  | Sum.inl p, Sum.inr e | Sum.inr e, Sum.inl p =>
    decidable_of_iff (p.1 ∈ e.1.sym2) (by simp [mem_sym2_iff])
  | Sum.inl _, Sum.inl _ | Sum.inr _, Sum.inr _ => isFalse (by simp)

private lemma mem_edgeSet_pairIncidenceBipartite_iff {H : UniformHypergraph 3 V}
    {P : Finset (Sym2 V)} {q : Sym2 (P ⊕ H.edges)} :
    q ∈ (pairIncidenceBipartite H P).edgeSet ↔
      ∃ (p : P) (e : H.edges), q = s(Sum.inl p, Sum.inr e) ∧ ∀ v ∈ p.1, v ∈ e.1 := by
  refine Sym2.ind (fun x y ↦ ?_) q; rw [SimpleGraph.mem_edgeSet]; cases x <;> cases y <;> simp

private lemma exists_leftEndpoint_injective {H : UniformHypergraph 3 V} {P : Finset (Sym2 V)}
    {M : (pairIncidenceBipartite H P).Subgraph} (hM : M.IsMatching) :
    ∃ π : M.edgeSet → P, Function.Injective π ∧
      ∀ q : M.edgeSet, ∃ e : H.edges, q.1 = s(Sum.inl (π q), Sum.inr e) := by
  classical
  have hex := fun q : M.edgeSet ↦ mem_edgeSet_pairIncidenceBipartite_iff.mp (M.edgeSet_subset q.2)
  refine ⟨fun q ↦ (hex q).choose, fun q₁ q₂ hEq ↦ ?_,
    fun q ↦ ⟨(hex q).choose_spec.choose, (hex q).choose_spec.choose_spec.1⟩⟩
  have hch : (hex q₁).choose = (hex q₂).choose := hEq
  rcases (hex q₁).choose_spec with ⟨e₁, hq₁, _⟩; rcases (hex q₂).choose_spec with ⟨e₂, hq₂, _⟩
  have he := hM.eq_of_adj_left (M.mem_edgeSet.mp (hq₁ ▸ q₁.2)) (hch ▸ M.mem_edgeSet.mp (hq₂ ▸ q₂.2))
  exact Subtype.ext (hq₁.trans (by rw [hch, he]; exact hq₂.symm))

/-- Every matching in `pairIncidenceBipartite H P` has at most `#P` edges. -/
theorem ncard_edgeSet_le_card_of_isMatching {H : UniformHypergraph 3 V} {P : Finset (Sym2 V)}
    {M : (pairIncidenceBipartite H P).Subgraph} (hM : M.IsMatching) : M.edgeSet.ncard ≤ #P := by
  classical
  rcases exists_leftEndpoint_injective hM with ⟨π, hπ, _⟩
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← Fintype.card_coe P]
  exact Fintype.card_le_of_injective π hπ

/-- `pairIncidenceBipartite H P` admits a matching of size `#P` iff there is an injective
assignment `f : P ↪ H.edges` covering both vertices of every pair `p : P`. -/
theorem exists_isMatching_pairIncidenceBipartite_iff {H : UniformHypergraph 3 V}
    {P : Finset (Sym2 V)} :
    (∃ M : (pairIncidenceBipartite H P).Subgraph, M.IsMatching ∧ M.edgeSet.ncard = #P) ↔
      ∃ f : P ↪ H.edges, ∀ (p : P) (w : V), w ∈ p.1 → w ∈ (f p).1 := by
  classical
  constructor
  · rintro ⟨M, hM, hcard⟩; rcases exists_leftEndpoint_injective hM with ⟨π, hπ, hspec⟩
    have hcard_eq : Fintype.card M.edgeSet = Fintype.card P := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hcard, Fintype.card_coe]
    let eqv := Equiv.ofBijective π ((Fintype.bijective_iff_injective_and_card π).mpr ⟨hπ, hcard_eq⟩)
    let fFun : P → H.edges := fun p ↦ (hspec (eqv.symm p)).choose
    have hf_adj (p : P) : M.Adj (Sum.inl p) (Sum.inr (fFun p)) := by
      have hπs : π (eqv.symm p) = p := eqv.apply_symm_apply p
      have hq : (eqv.symm p).1 = s(Sum.inl (π (eqv.symm p)), Sum.inr (fFun p)) :=
        (hspec (eqv.symm p)).choose_spec
      generalize fFun p = ef at hq ⊢; rw [hπs] at hq; exact M.mem_edgeSet.mp (hq ▸ (eqv.symm p).2)
    exact ⟨⟨fFun, fun _ _ hEq ↦ Sum.inl.inj (hM.eq_of_adj_right (hf_adj _) (hEq ▸ hf_adj _))⟩,
      fun p w hw ↦ (pairIncidenceBipartite_adj_inl_inr.mp (M.adj_sub (hf_adj p))) w hw⟩
  · rintro ⟨f, hf⟩
    let M : (pairIncidenceBipartite H P).Subgraph :=
      { verts := Set.range Sum.inl ∪ (Sum.inr '' Set.range f)
        Adj := fun x y ↦ (∃ p : P, x = Sum.inl p ∧ y = Sum.inr (f p)) ∨
          (∃ p : P, x = Sum.inr (f p) ∧ y = Sum.inl p)
        adj_sub := by rintro _ _ (⟨p, rfl, rfl⟩ | ⟨p, rfl, rfl⟩) <;> exact hf p
        edge_vert := by
          rintro _ _ (⟨p, rfl, rfl⟩ | ⟨p, rfl, rfl⟩)
          exacts [Or.inl ⟨p, rfl⟩, Or.inr ⟨f p, ⟨p, rfl⟩, rfl⟩] }
    have hM : M.IsMatching := by
      rintro v (⟨p, rfl⟩ | ⟨_, ⟨p, rfl⟩, rfl⟩)
      · refine ⟨Sum.inr (f p), Or.inl ⟨p, rfl, rfl⟩, ?_⟩
        rintro _ (⟨_, hp', rfl⟩ | ⟨_, hp', _⟩)
        exacts [congrArg (fun q ↦ Sum.inr (f q)) (Sum.inl.inj hp').symm, absurd hp' (by simp)]
      · refine ⟨Sum.inl p, Or.inr ⟨p, rfl, rfl⟩, ?_⟩
        rintro _ (⟨_, hp', _⟩ | ⟨_, hp', rfl⟩)
        exacts [absurd hp' (by simp), congrArg Sum.inl (f.injective (Sum.inr.inj hp')).symm]
    let g : P → Sym2 (P ⊕ H.edges) := fun p ↦ s(Sum.inl p, Sum.inr (f p))
    have hg_inj : Function.Injective g := fun _ _ hEq ↦
      (Sym2.eq_iff.mp hEq).elim (fun ⟨h1, _⟩ ↦ Sum.inl.inj h1) (fun ⟨h1, _⟩ ↦ absurd h1 (by simp))
    have hrange : M.edgeSet = Set.range g := by
      ext q; refine Sym2.ind (fun x y ↦ ?_) q
      simp only [SimpleGraph.Subgraph.mem_edgeSet, Set.mem_range, g, M]; constructor
      · rintro (⟨p, rfl, rfl⟩ | ⟨p, rfl, rfl⟩); exacts [⟨p, rfl⟩, ⟨p, Sym2.eq_swap⟩]
      · rintro ⟨p, hEq⟩; rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [Or.inl ⟨p, rfl, rfl⟩, Or.inr ⟨p, rfl, rfl⟩]
    exact ⟨M, hM, by
      rw [hrange, Set.ncard_range_of_injective hg_inj, Nat.card_eq_fintype_card, Fintype.card_coe]⟩

/-- Bridge between computable `hasPairMatching` and matchings in `pairIncidenceBipartite H P`. -/
theorem hasPairMatching_edgeList_iff_pairIncidenceMatching {n : ℕ}
    {H : UniformHypergraph 3 (Fin n)} {ps : List (Fin n × Fin n)}
    (hnodup : (ps.map fun q ↦ s(q.1, q.2)).Nodup) :
    hasPairMatching ps (edgeList H) = true ↔
      ∃ M : (pairIncidenceBipartite H (ps.map fun q ↦ s(q.1, q.2)).toFinset).Subgraph,
        M.IsMatching ∧ M.edgeSet.ncard = ps.length := by
  let P : Finset (Sym2 (Fin n)) := (ps.map fun q ↦ s(q.1, q.2)).toFinset
  have hcardP : #P = ps.length := by rw [List.toFinset_card_of_nodup hnodup, List.length_map]
  rw [← hcardP, exists_isMatching_pairIncidenceBipartite_iff,
    hasPairMatching_eq_true_iff (edgeList_nodup H)]
  let idxToP : Fin ps.length → P := fun i ↦
    ⟨s(ps[i].1, ps[i].2), List.mem_toFinset.mpr (List.mem_map.mpr ⟨ps[i], List.getElem_mem _, rfl⟩)⟩
  have hidx_inj : Function.Injective idxToP := fun i j hEq ↦ by
    have hget : (ps.map fun q ↦ s(q.1, q.2))[i.1]'(by simp) =
        (ps.map fun q ↦ s(q.1, q.2))[j.1]'(by simp) := by
      simp only [List.getElem_map]; exact congrArg Subtype.val hEq
    exact Fin.ext ((hnodup.getElem_inj_iff).mp hget)
  let eqv := Equiv.ofBijective idxToP ((Fintype.bijective_iff_injective_and_card idxToP).mpr
    ⟨hidx_inj, by rw [Fintype.card_fin, Fintype.card_coe, hcardP]⟩)
  constructor
  · rintro ⟨f, hfinj, hf⟩
    refine ⟨eqv.symm.toEmbedding.trans ⟨fun i ↦ ⟨f i, mem_edgeList_iff.mp (hf i).1⟩,
      fun _ _ hEq ↦ hfinj (congrArg Subtype.val hEq)⟩, fun p w hw ↦ ?_⟩
    have hip : s(ps[eqv.symm p].1, ps[eqv.symm p].2) = p.1 :=
      congrArg Subtype.val (eqv.apply_symm_apply p)
    rw [← hip] at hw
    exact (Sym2.mem_iff.mp hw).elim (fun h ↦ h ▸ (hf _).2.1) (fun h ↦ h ▸ (hf _).2.2)
  · rintro ⟨g, hg⟩
    exact ⟨fun i ↦ (g (idxToP i)).1, fun _ _ hEq ↦ hidx_inj (g.injective (Subtype.ext hEq)),
      fun i ↦ ⟨mem_edgeList_iff.mpr (g (idxToP i)).2, hg (idxToP i) _ (Sym2.mem_mk_left _ _),
        hg (idxToP i) _ (Sym2.mem_mk_right _ _)⟩⟩

/-- The finset of unordered pairs of distinct vertices chosen from `T : Finset V`. -/
def unorderedPairsOf [DecidableEq V] (T : Finset V) : Finset (Sym2 V) :=
  T.sym2.filter (¬ ·.IsDiag)
/-- Definitional unfolding of `unorderedPairsOf T`. -/
lemma unorderedPairsOf_def [DecidableEq V] (T : Finset V) :
    unorderedPairsOf T = T.sym2.filter (¬ ·.IsDiag) := by rfl
/-- Membership characterization in `unorderedPairsOf T`. -/
@[simp, grind =] lemma mem_unorderedPairsOf_iff [DecidableEq V] {T : Finset V} {p : Sym2 V} :
    p ∈ unorderedPairsOf T ↔ (∀ v ∈ p, v ∈ T) ∧ ¬ p.IsDiag := by
  rw [unorderedPairsOf_def, mem_filter, mem_sym2_iff]
/-- Pair-constructor membership in `unorderedPairsOf T`. -/
@[grind =] lemma mk_mem_unorderedPairsOf_iff [DecidableEq V] {T : Finset V} {u v : V} :
    s(u, v) ∈ unorderedPairsOf T ↔ u ∈ T ∧ v ∈ T ∧ u ≠ v := by
  rw [mem_unorderedPairsOf_iff, Sym2.mk_isDiag_iff, ← and_assoc]
  exact and_congr ⟨fun h ↦ ⟨h u (Sym2.mem_mk_left u v), h v (Sym2.mem_mk_right u v)⟩,
    fun ⟨hu, hv⟩ z hz ↦ by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption⟩ Iff.rfl

private noncomputable def k4EdgeEquivUnorderedPairs [DecidableEq V] (fv : Fin 4 ↪ V) :
    bergeK4Graph.edgeSet ≃ unorderedPairsOf ((univ : Finset (Fin 4)).map fv) :=
  Equiv.ofBijective
    (fun q ↦ ⟨q.1.map fv, Sym2.ind (fun i j hij ↦ mk_mem_unorderedPairsOf_iff.mpr
      ⟨mem_map_of_mem fv (mem_univ i), mem_map_of_mem fv (mem_univ j),
        fv.injective.ne (bergeK4Graph.mem_edgeSet.mp hij)⟩) q.1 q.2⟩)
    ⟨fun _ _ hEq ↦ Subtype.ext (Sym2.map.injective fv.injective (congrArg Subtype.val hEq)),
     fun ⟨p, hp⟩ ↦ Sym2.ind (fun _ _ hab ↦ by
      rcases mk_mem_unorderedPairsOf_iff.mp hab with ⟨ha, hb, hne⟩
      rcases mem_map.mp ha with ⟨i, _, rfl⟩; rcases mem_map.mp hb with ⟨j, _, rfl⟩
      exact ⟨⟨s(i, j), bergeK4Graph.mem_edgeSet.mpr (fun h ↦ hne (congrArg fv h))⟩, rfl⟩) p hp⟩

private lemma k4EdgeEquivUnorderedPairs_coe [DecidableEq V] (fv : Fin 4 ↪ V)
    (q : bergeK4Graph.edgeSet) : (k4EdgeEquivUnorderedPairs fv q).1 = q.1.map fv := rfl

private lemma map_fin4_equiv_eq {T : Finset V} (eqv : Fin 4 ≃ T) :
    (univ : Finset (Fin 4)).map (eqv.toEmbedding.trans (Function.Embedding.subtype _)) = T := by
  ext x; simp only [mem_map, mem_univ, true_and, Function.Embedding.trans_apply,
    Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eqv i).2, fun hx ↦ ⟨eqv.symm ⟨x, hx⟩, by simp⟩⟩

/-- Every `4`-element vertex subset `T` spans `6` unordered pairs. -/
theorem card_unorderedPairsOf_of_card_eq_four [DecidableEq V] {T : Finset V} (hT : #T = 4) :
    #(unorderedPairsOf T) = 6 := by
  let eqv : Fin 4 ≃ T := (Fintype.equivOfCardEq (by simp [hT])).symm
  rw [← map_fin4_equiv_eq eqv, ← Fintype.card_coe,
    ← Fintype.card_congr (k4EdgeEquivUnorderedPairs _), bergeK4Graph_card_edgeSet]

/-- On a finite vertex set `V`, `H` contains a Berge-$K_4$ iff some `4`-subset `T` admits a
`6`-edge matching in `pairIncidenceBipartite H (unorderedPairsOf T)`. -/
theorem containsBerge_bergeK4Graph_iff_pairIncidenceMatching [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} :
    H.ContainsBerge bergeK4Graph ↔ ∃ T ∈ (univ : Finset V).powersetCard 4,
      ∃ M : (pairIncidenceBipartite H (unorderedPairsOf T)).Subgraph,
        M.IsMatching ∧ M.edgeSet.ncard = 6 := by
  rw [containsBerge_iff]; constructor
  · rintro ⟨b⟩; let T : Finset V := (univ : Finset (Fin 4)).map b.toVert
    have hT : #T = 4 := by simp [T]
    refine ⟨T, mem_powersetCard.mpr ⟨subset_univ T, hT⟩, ?_⟩
    rw [← card_unorderedPairsOf_of_card_eq_four hT, exists_isMatching_pairIncidenceBipartite_iff]
    let eqv := k4EdgeEquivUnorderedPairs b.toVert
    refine ⟨eqv.symm.toEmbedding.trans b.toEdge, fun p w hw ↦ ?_⟩
    have hqp : (eqv.symm p).1.map b.toVert = p.1 := (k4EdgeEquivUnorderedPairs_coe b.toVert _).symm
      |>.trans (congrArg Subtype.val (eqv.apply_symm_apply p))
    rw [← hqp] at hw; rcases Sym2.mem_map.mp hw with ⟨i, hi, rfl⟩; exact b.mem_toEdge _ hi
  · rintro ⟨T, hTmem, M, hM, hcard6⟩; have hT : #T = 4 := (mem_powersetCard.mp hTmem).2
    rw [← card_unorderedPairsOf_of_card_eq_four hT] at hcard6
    rcases exists_isMatching_pairIncidenceBipartite_iff.mp ⟨M, hM, hcard6⟩ with ⟨g, hg⟩
    let eqvT : Fin 4 ≃ T := (Fintype.equivOfCardEq (by simp [hT])).symm
    let fv : Fin 4 ↪ V := eqvT.toEmbedding.trans (Function.Embedding.subtype _)
    have hmap : (univ : Finset (Fin 4)).map fv = T := map_fin4_equiv_eq eqvT
    let g' : unorderedPairsOf ((univ : Finset (Fin 4)).map fv) ↪ H.edges :=
      ⟨fun p ↦ g ⟨p.1, hmap ▸ p.2⟩, fun _ _ hEq ↦ Subtype.ext (Subtype.mk.inj (g.injective hEq))⟩
    let eqvE := k4EdgeEquivUnorderedPairs fv
    exact ⟨{ toVert := fv, toEdge := eqvE.toEmbedding.trans g',
             mem_toEdge := fun q i hi ↦
               hg ⟨(eqvE q).1, hmap ▸ (eqvE q).2⟩ (fv i) (Sym2.mem_map.mpr ⟨i, hi, rfl⟩) }⟩

end IncidenceAndAuxiliaryGraphs

/-! ### Berge-$K_4$-freeness checker -/

section Alg2BergeK4Free

private lemma pairwise_lt_finRange (n : ℕ) : (List.finRange n).Pairwise (· < ·) :=
  List.pairwise_iff_getElem.mpr fun _ _ _ _ hij ↦ by simp [hij]

/-- Ordered list of all `4`-tuples `(v₁, v₂, v₃, v₄)` in `Fin n` with `v₁ < v₂ < v₃ < v₄`. -/
@[expose] def allQuadCoords (n : ℕ) : List (Fin n × Fin n × Fin n × Fin n) :=
  (List.finRange n).flatMap fun v₁ ↦ ((List.finRange n).filter (v₁ < ·)).flatMap fun v₂ ↦
    ((List.finRange n).filter (v₂ < ·)).flatMap fun v₃ ↦
      ((List.finRange n).filter (v₃ < ·)).map fun v₄ ↦ (v₁, v₂, v₃, v₄)
/-- Definitional unfolding of `allQuadCoords n`. -/
lemma allQuadCoords_def (n : ℕ) : allQuadCoords n =
    (List.finRange n).flatMap fun v₁ ↦ ((List.finRange n).filter (v₁ < ·)).flatMap fun v₂ ↦
      ((List.finRange n).filter (v₂ < ·)).flatMap fun v₃ ↦
        ((List.finRange n).filter (v₃ < ·)).map fun v₄ ↦ (v₁, v₂, v₃, v₄) := rfl
/-- Membership characterization of `allQuadCoords n`. -/
@[simp, grind =] lemma mem_allQuadCoords_iff {n : ℕ} {v₁ v₂ v₃ v₄ : Fin n} :
    (v₁, v₂, v₃, v₄) ∈ allQuadCoords n ↔ v₁ < v₂ ∧ v₂ < v₃ ∧ v₃ < v₄ := by simp [allQuadCoords_def]

private lemma six_pairs_toFinset_eq {n : ℕ} {v₁ v₂ v₃ v₄ : Fin n}
    (h₁₂ : v₁ < v₂) (h₂₃ : v₂ < v₃) (h₃₄ : v₃ < v₄) :
    ([(v₁, v₂), (v₁, v₃), (v₁, v₄), (v₂, v₃), (v₂, v₄), (v₃, v₄)].map
      fun q ↦ s(q.1, q.2)).toFinset = unorderedPairsOf {v₁, v₂, v₃, v₄} := by
  ext p; revert p; refine Sym2.forall.mpr fun a b ↦ ?_
  simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil, mem_insert,
    notMem_empty, or_false, mk_mem_unorderedPairsOf_iff, mem_singleton, Sym2.eq_iff]
  have := h₁₂.ne; have := h₂₃.ne; have := h₃₄.ne
  have := (h₁₂.trans h₂₃).ne; have := (h₂₃.trans h₃₄).ne; have := ((h₁₂.trans h₂₃).trans h₃₄).ne
  constructor
  · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) <;> grind
  · rintro ⟨rfl | rfl | rfl | rfl, rfl | rfl | rfl | rfl, hne⟩ <;> simp_all

private lemma six_pairs_nodup {n : ℕ} {v₁ v₂ v₃ v₄ : Fin n}
    (h₁₂ : v₁ < v₂) (h₂₃ : v₂ < v₃) (h₃₄ : v₃ < v₄) :
    ([(v₁, v₂), (v₁, v₃), (v₁, v₄), (v₂, v₃), (v₂, v₄), (v₃, v₄)].map
      fun q ↦ s(q.1, q.2)).Nodup := by
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or, Sym2.eq_iff, List.nodup_nil, and_true]
  have := h₁₂.ne; have := h₂₃.ne; have := h₃₄.ne
  have := (h₁₂.trans h₂₃).ne; have := (h₂₃.trans h₃₄).ne; have := ((h₁₂.trans h₂₃).trans h₃₄).ne
  grind

/-- Auxiliary-matching Berge-$K_4$-freeness test over `4`-element vertex subsets. -/
@[expose] def alg2IsBergeK4Free {n : ℕ} (H : UniformHypergraph 3 (Fin n)) : Bool :=
  !(allQuadCoords n).any fun (v₁, v₂, v₃, v₄) ↦
    hasPairMatching [(v₁, v₂), (v₁, v₃), (v₁, v₄), (v₂, v₃), (v₂, v₄), (v₃, v₄)] (edgeList H)
/-- Definitional unfolding of `alg2IsBergeK4Free H`. -/
lemma alg2IsBergeK4Free_def {n : ℕ} (H : UniformHypergraph 3 (Fin n)) :
    alg2IsBergeK4Free H = !(allQuadCoords n).any fun (v₁, v₂, v₃, v₄) ↦
      hasPairMatching [(v₁, v₂), (v₁, v₃), (v₁, v₄), (v₂, v₃), (v₂, v₄), (v₃, v₄)]
        (edgeList H) := rfl

/-- `alg2IsBergeK4Free H = true` iff `H` is Berge-$K_4$-free. -/
theorem alg2IsBergeK4Free_eq_true_iff {n : ℕ} {H : UniformHypergraph 3 (Fin n)} :
    alg2IsBergeK4Free H = true ↔ H.IsBergeFree bergeK4Graph := by
  rw [alg2IsBergeK4Free_def, Bool.not_eq_true', List.any_eq_false, isBergeFree_iff,
    containsBerge_bergeK4Graph_iff_pairIncidenceMatching]
  simp only [Prod.forall, mem_allQuadCoords_iff, Bool.not_eq_true]; constructor
  · rintro hall ⟨T, hTmem, hexM⟩
    let s : List (Fin n) := (List.finRange n).filter (· ∈ T)
    have hs_set : s.toFinset = T := by ext x; simp [s]
    have hs_lt : s.Pairwise (· < ·) := (pairwise_lt_finRange n).filter _
    have hs_len : s.length = 4 := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _), hs_set,
        (mem_powersetCard.mp hTmem).2]
    rcases s with _ | ⟨v₁, _ | ⟨v₂, _ | ⟨v₃, _ | ⟨v₄, _ | _⟩⟩⟩⟩ <;> simp at hs_len
    have h₁₂ : v₁ < v₂ := (List.pairwise_cons.mp hs_lt).1 v₂ (by simp)
    have hpw1 := (List.pairwise_cons.mp hs_lt).2
    have h₂₃ : v₂ < v₃ := (List.pairwise_cons.mp hpw1).1 v₃ (by simp)
    have h₃₄ : v₃ < v₄ := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw1).2).1 v₄ (by simp)
    have hTeq : T = {v₁, v₂, v₃, v₄} := by rw [← hs_set]; ext x; simp
    rw [hTeq, ← six_pairs_toFinset_eq h₁₂ h₂₃ h₃₄] at hexM
    exact absurd ((hasPairMatching_edgeList_iff_pairIncidenceMatching
      (six_pairs_nodup h₁₂ h₂₃ h₃₄)).mpr hexM) (by rw [hall v₁ v₂ v₃ v₄ ⟨h₁₂, h₂₃, h₃₄⟩]; decide)
  · rintro hno v₁ v₂ v₃ v₄ ⟨h₁₂, h₂₃, h₃₄⟩; by_contra hne
    have hm := (hasPairMatching_edgeList_iff_pairIncidenceMatching
      (six_pairs_nodup h₁₂ h₂₃ h₃₄)).mp (Bool.eq_true_of_ne_false hne)
    rw [six_pairs_toFinset_eq h₁₂ h₂₃ h₃₄] at hm
    have hcard4 : #({v₁, v₂, v₃, v₄} : Finset (Fin n)) = 4 := by
      rw [card_insert_of_notMem (by simp [h₁₂.ne, (h₁₂.trans h₂₃).ne,
        ((h₁₂.trans h₂₃).trans h₃₄).ne]),
        card_insert_of_notMem (by simp [h₂₃.ne, (h₂₃.trans h₃₄).ne]), card_pair h₃₄.ne]
    exact hno ⟨{v₁, v₂, v₃, v₄}, mem_powersetCard.mpr ⟨subset_univ _, hcard4⟩, hm⟩

end Alg2BergeK4Free

/-! ### Berge-$K_4$-saturation checker (literal vs. repaired) and counterexample -/

section Alg3BergeK4Saturated

/-- Ordered list of all coordinate pairs `(u, v)` in `Fin n` with `u < v`. -/
@[expose] def allPairCoords (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun u ↦ ((List.finRange n).filter (u < ·)).map fun v ↦ (u, v)
/-- Definitional unfolding of `allPairCoords n`. -/
lemma allPairCoords_def (n : ℕ) : allPairCoords n =
    (List.finRange n).flatMap fun u ↦ ((List.finRange n).filter (u < ·)).map fun v ↦ (u, v) := rfl
/-- Membership characterization of `allPairCoords n`. -/
@[simp, grind =] lemma mem_allPairCoords_iff {n : ℕ} {u v : Fin n} :
    (u, v) ∈ allPairCoords n ↔ u < v := by simp [allPairCoords_def]

/-- Duplicate-free list of common neighbors `w ∉ {u, v}` of `u` and `v` of degree at least `3`. -/
@[expose] def commonDeg3Neighbors {n : ℕ} (H : UniformHypergraph 3 (Fin n))
    (u v : Fin n) : List (Fin n) :=
  let es := edgeList H
  (List.finRange n).filter fun w ↦
    decide (w ≠ u ∧ w ≠ v) && es.any (fun e ↦ decide (u ∈ e ∧ w ∈ e)) &&
      es.any (fun e ↦ decide (v ∈ e ∧ w ∈ e)) && decide (3 ≤ (es.filter (w ∈ ·)).length)
/-- Definitional unfolding of `commonDeg3Neighbors H u v`. -/
lemma commonDeg3Neighbors_def {n : ℕ} (H : UniformHypergraph 3 (Fin n)) (u v : Fin n) :
    commonDeg3Neighbors H u v = (List.finRange n).filter fun w ↦
      decide (w ≠ u ∧ w ≠ v) && (edgeList H).any (fun e ↦ decide (u ∈ e ∧ w ∈ e)) &&
        (edgeList H).any (fun e ↦ decide (v ∈ e ∧ w ∈ e)) &&
        decide (3 ≤ ((edgeList H).filter (w ∈ ·)).length) := rfl
/-- `commonDeg3Neighbors H u v` has no duplicate vertices. -/
lemma nodup_commonDeg3Neighbors {n : ℕ} (H : UniformHypergraph 3 (Fin n)) (u v : Fin n) :
    (commonDeg3Neighbors H u v).Nodup := (List.nodup_finRange n).filter _

private lemma filter_edgeList_length_eq_degree {n : ℕ} (H : UniformHypergraph 3 (Fin n))
    (w : Fin n) : ((edgeList H).filter (w ∈ ·)).length = H.degree w := by
  rw [degree_def, incEdges_def]
  have hset : ((edgeList H).filter (w ∈ ·)).toFinset = H.edges.filter (w ∈ ·) := by ext e; simp
  rw [← hset, List.toFinset_card_of_nodup ((edgeList_nodup H).filter _)]

/-- Membership characterization of `commonDeg3Neighbors H u v`. -/
@[simp, grind =] theorem mem_commonDeg3Neighbors_iff {n : ℕ} {H : UniformHypergraph 3 (Fin n)}
    {u v w : Fin n} : w ∈ commonDeg3Neighbors H u v ↔
      w ≠ u ∧ w ≠ v ∧ w ∈ incNeighbors H u ∧ w ∈ incNeighbors H v ∧ 3 ≤ H.degree w := by
  rw [commonDeg3Neighbors_def]
  simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq,
    List.any_eq_true, mem_edgeList_iff, filter_edgeList_length_eq_degree, mem_incNeighbors_iff]
  tauto

private lemma three_le_degree_of_three_inc_edges {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {w : V} (e₁ e₂ e₃ : H.edges)
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    (hw₁ : w ∈ e₁.1) (hw₂ : w ∈ e₂.1) (hw₃ : w ∈ e₃.1) : 3 ≤ H.degree w := by
  have hsub : ({e₁.1, e₂.1, e₃.1} : Finset (Finset V)) ⊆ H.incEdges w := fun e he ↦ by
    rcases mem_insert.mp he with rfl | he'
    · exact mem_incEdges_iff.mpr ⟨e₁.2, hw₁⟩
    · rcases mem_insert.mp he' with rfl | he''
      · exact mem_incEdges_iff.mpr ⟨e₂.2, hw₂⟩
      · rw [mem_singleton.mp he'']; exact mem_incEdges_iff.mpr ⟨e₃.2, hw₃⟩
  have hcard : #({e₁.1, e₂.1, e₃.1} : Finset (Finset V)) = 3 := by
    rw [card_insert_of_notMem (by simp [Subtype.ext_iff.not.mp h₁₂, Subtype.ext_iff.not.mp h₁₃]),
      card_pair (Subtype.ext_iff.not.mp h₂₃)]
  have hle := card_le_card hsub; rw [degree_def]; omega

private lemma five_pairs_toFinset_eq {n : ℕ} {u v x y : Fin n}
    (huv : u ≠ v) (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v) (hxy : x ≠ y) :
    ([(u, x), (u, y), (v, x), (v, y), (x, y)].map fun q ↦ s(q.1, q.2)).toFinset =
      (unorderedPairsOf {u, v, x, y}).erase s(u, v) := by
  ext p; refine Sym2.ind (fun a b ↦ ?_) p
  simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil, mem_insert,
    notMem_empty, or_false, mem_erase, mk_mem_unorderedPairsOf_iff, mem_singleton, Sym2.eq_iff]
  constructor
  · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) <;> grind
  · rintro ⟨_, rfl | rfl | rfl | rfl, rfl | rfl | rfl | rfl, _⟩ <;> simp_all

private lemma five_pairs_nodup {n : ℕ} {u v x y : Fin n}
    (huv : u ≠ v) (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v) (hxy : x ≠ y) :
    ([(u, x), (u, y), (v, x), (v, y), (x, y)].map fun q ↦ s(q.1, q.2)).Nodup := by
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or, Sym2.eq_iff, List.nodup_nil, and_true]; grind

/-- `IsGoodPair H u v` holds iff `u ≠ v` and there exist distinct
`x, y ∈ commonDeg3Neighbors H u v` whose `5` non-`s(u, v)` pairs admit a `5`-edge matching in
`pairIncidenceBipartite`. -/
theorem isGoodPair_iff_commonDeg3Neighbors_matching {n : ℕ} {H : UniformHypergraph 3 (Fin n)}
    {u v : Fin n} :
    IsGoodPair H u v ↔ u ≠ v ∧ ∃ x ∈ commonDeg3Neighbors H u v,
      ∃ y ∈ commonDeg3Neighbors H u v, x ≠ y ∧ ∃ M : (pairIncidenceBipartite H
          ((unorderedPairsOf ({u, v, x, y} : Finset (Fin n))).erase s(u, v))).Subgraph,
        M.IsMatching ∧ M.edgeSet.ncard = 5 := by
  constructor
  · intro hg; rcases isGoodPair_iff.mp hg with ⟨b, rfl, rfl⟩
    let kEdges : Fin 5 → bergeK4MinusEdge.edgeSet :=
      ![⟨s(0, 2), by decide⟩, ⟨s(0, 3), by decide⟩, ⟨s(1, 2), by decide⟩,
        ⟨s(1, 3), by decide⟩, ⟨s(2, 3), by decide⟩]
    have hk_inj : Function.Injective kEdges := by intro i j h; revert i j h; decide
    let g : Fin 5 → H.edges := b.toEdge ∘ kEdges
    have hg_inj : Function.Injective g := b.toEdge.injective.comp hk_inj
    have hv := b.toVert.injective
    have hcn (w : Fin 4) (i₀ i₁ i₂ : Fin 5) (hw0 : w ≠ 0) (hw1 : w ≠ 1) (h01 : i₀ ≠ i₁)
        (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) (hu : (0 : Fin 4) ∈ (kEdges i₀).1)
        (hw₀ : w ∈ (kEdges i₀).1) (hv' : (1 : Fin 4) ∈ (kEdges i₁).1) (hw₁ : w ∈ (kEdges i₁).1)
        (hw₂ : w ∈ (kEdges i₂).1) : b.toVert w ∈ commonDeg3Neighbors H (b.toVert 0) (b.toVert 1) :=
      mem_commonDeg3Neighbors_iff.mpr ⟨hv.ne hw0, hv.ne hw1,
        mem_incNeighbors_iff.mpr
          ⟨hv.ne hw0, (g i₀).1, (g i₀).2, b.mem_toEdge _ hu, b.mem_toEdge _ hw₀⟩,
        mem_incNeighbors_iff.mpr
          ⟨hv.ne hw1, (g i₁).1, (g i₁).2, b.mem_toEdge _ hv', b.mem_toEdge _ hw₁⟩,
        three_le_degree_of_three_inc_edges (g i₀) (g i₁) (g i₂) (hg_inj.ne h01) (hg_inj.ne h02)
          (hg_inj.ne h12) (b.mem_toEdge _ hw₀) (b.mem_toEdge _ hw₁) (b.mem_toEdge _ hw₂)⟩
    have hpm : hasPairMatching [(b.toVert 0, b.toVert 2), (b.toVert 0, b.toVert 3),
        (b.toVert 1, b.toVert 2), (b.toVert 1, b.toVert 3), (b.toVert 2, b.toVert 3)]
        (edgeList H) = true := (hasPairMatching_eq_true_iff (edgeList_nodup H)).mpr
      ⟨fun i ↦ (g i).1, fun _ _ h ↦ hg_inj (Subtype.ext h), fun i ↦ by
        fin_cases i <;> exact ⟨mem_edgeList_iff.mpr (g _).2,
          b.mem_toEdge _ (Sym2.mem_mk_left _ _), b.mem_toEdge _ (Sym2.mem_mk_right _ _)⟩⟩
    have hm := (hasPairMatching_edgeList_iff_pairIncidenceMatching
      (five_pairs_nodup (hv.ne (by decide)) (hv.ne (by decide)) (hv.ne (by decide))
        (hv.ne (by decide)) (hv.ne (by decide)) (hv.ne (by decide)))).mp hpm
    rw [five_pairs_toFinset_eq (hv.ne (by decide)) (hv.ne (by decide)) (hv.ne (by decide))
      (hv.ne (by decide)) (hv.ne (by decide)) (hv.ne (by decide))] at hm
    exact ⟨hv.ne (by decide), b.toVert 2,
      hcn 2 0 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide),
      b.toVert 3,
      hcn 3 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), hv.ne (by decide), hm⟩
  · rintro ⟨huv, x, hx_cn, y, hy_cn, hxy, hmatch⟩
    rcases mem_commonDeg3Neighbors_iff.mp hx_cn with ⟨hxu, hxv, _, _, _⟩
    rcases mem_commonDeg3Neighbors_iff.mp hy_cn with ⟨hyu, hyv, _, _, _⟩
    rw [← five_pairs_toFinset_eq huv hxu hxv hyu hyv hxy] at hmatch
    rcases (hasPairMatching_eq_true_iff (edgeList_nodup H)).mp
      ((hasPairMatching_edgeList_iff_pairIncidenceMatching
        (five_pairs_nodup huv hxu hxv hyu hyv hxy)).mpr hmatch) with ⟨f, hfinj, hf⟩
    let g : Fin 5 → H.edges := fun i ↦ ⟨f i, mem_edgeList_iff.mp (hf i).1⟩
    have hg : Function.Injective g := fun _ _ hEq ↦ hfinj (congrArg Subtype.val hEq)
    exact isGoodPair_iff_explicit.mpr ⟨huv, x, y, hxu, hxv, hyu, hyv, hxy,
      g 0, g 1, g 2, g 3, g 4, hg.ne (by decide), hg.ne (by decide), hg.ne (by decide),
      hg.ne (by decide), hg.ne (by decide), hg.ne (by decide), hg.ne (by decide),
      hg.ne (by decide), hg.ne (by decide), hg.ne (by decide), (hf 0).2.1, (hf 0).2.2,
      (hf 1).2.1, (hf 1).2.2, (hf 2).2.1, (hf 2).2.2, (hf 3).2.1, (hf 3).2.2,
      (hf 4).2.1, (hf 4).2.2⟩

/-- Candidate bad pairs with early-exit threshold `< minCN` on `commonDeg3Neighbors`. -/
@[expose] def alg3BadPairsWithThreshold {n : ℕ} (minCN : ℕ) (H : UniformHypergraph 3 (Fin n)) :
    List (Fin n × Fin n) :=
  let es := edgeList H
  (allPairCoords n).filter fun p ↦
    let cn := commonDeg3Neighbors H p.1 p.2
    if decide (cn.length < minCN) then true
    else !(cn.any fun x ↦ (cn.filter (x < ·)).any fun y ↦
      hasPairMatching [(p.1, x), (p.1, y), (p.2, x), (p.2, y), (x, y)] es)

/-- Saturation test on `H` given a list `bad` of candidate bad pairs. -/
@[expose] def alg3SaturatedFromBadPairs {n : ℕ} (H : UniformHypergraph 3 (Fin n))
    (bad : List (Fin n × Fin n)) : Bool :=
  if !alg2IsBergeK4Free H then false
  else !(allTripleCoords n).any fun (a, b, c) ↦
    decide ((a, b) ∈ bad ∧ (b, c) ∈ bad ∧ (a, c) ∈ bad) && decide ({a, b, c} ∉ H.edges)

/-- Candidate bad pairs computed with the literal `< 3` threshold on `commonDeg3Neighbors`. -/
@[expose] def alg3LiteralBadPairs {n : ℕ} (H : UniformHypergraph 3 (Fin n)) :
    List (Fin n × Fin n) := alg3BadPairsWithThreshold 3 H
/-- Literal saturation checker implementing the `< 3` common-neighbor threshold verbatim. -/
@[expose] def alg3LiteralIsBergeK4Saturated {n : ℕ} (H : UniformHypergraph 3 (Fin n)) : Bool :=
  alg3SaturatedFromBadPairs H (alg3LiteralBadPairs H)
/-- Definitional unfolding of `alg3LiteralIsBergeK4Saturated H`. -/
lemma alg3LiteralIsBergeK4Saturated_def {n : ℕ} (H : UniformHypergraph 3 (Fin n)) :
    alg3LiteralIsBergeK4Saturated H = alg3SaturatedFromBadPairs H (alg3LiteralBadPairs H) := rfl

/-- Bad pairs computed with the repaired `< 2` threshold on `commonDeg3Neighbors`. -/
@[expose] def alg3RepairedBadPairs {n : ℕ} (H : UniformHypergraph 3 (Fin n)) :
    List (Fin n × Fin n) := alg3BadPairsWithThreshold 2 H
/-- Repaired saturation checker replacing the `< 3` threshold with `< 2`. -/
@[expose] def alg3RepairedIsBergeK4Saturated {n : ℕ} (H : UniformHypergraph 3 (Fin n)) : Bool :=
  alg3SaturatedFromBadPairs H (alg3RepairedBadPairs H)
/-- Definitional unfolding of `alg3RepairedIsBergeK4Saturated H`. -/
lemma alg3RepairedIsBergeK4Saturated_def {n : ℕ} (H : UniformHypergraph 3 (Fin n)) :
    alg3RepairedIsBergeK4Saturated H = alg3SaturatedFromBadPairs H (alg3RepairedBadPairs H) := rfl

private lemma cn_any_pair_iff_isGoodPair {n : ℕ} {H : UniformHypergraph 3 (Fin n)}
    {u v : Fin n} (huv : u ≠ v) :
    ((commonDeg3Neighbors H u v).any fun x ↦
      ((commonDeg3Neighbors H u v).filter (x < ·)).any fun y ↦
        hasPairMatching [(u, x), (u, y), (v, x), (v, y), (x, y)] (edgeList H)) = true ↔
      IsGoodPair H u v := by
  rw [isGoodPair_iff_commonDeg3Neighbors_matching]
  simp only [List.any_eq_true, List.mem_filter, decide_eq_true_eq]; constructor
  · rintro ⟨x, hx, y, ⟨hy, hxy⟩, hpm⟩
    rcases mem_commonDeg3Neighbors_iff.mp hx with ⟨hxu, hxv, _, _, _⟩
    rcases mem_commonDeg3Neighbors_iff.mp hy with ⟨hyu, hyv, _, _, _⟩
    have hm := (hasPairMatching_edgeList_iff_pairIncidenceMatching
      (five_pairs_nodup huv hxu hxv hyu hyv hxy.ne)).mp hpm
    rw [five_pairs_toFinset_eq huv hxu hxv hyu hyv hxy.ne] at hm
    exact ⟨huv, x, hx, y, hy, hxy.ne, hm⟩
  · rintro ⟨_, x, hx, y, hy, hxy, hm⟩
    rcases mem_commonDeg3Neighbors_iff.mp hx with ⟨hxu, hxv, _, _, _⟩
    rcases mem_commonDeg3Neighbors_iff.mp hy with ⟨hyu, hyv, _, _, _⟩
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · rw [← five_pairs_toFinset_eq huv hxu hxv hyu hyv hxy] at hm
      exact ⟨x, hx, y, ⟨hy, hlt⟩, (hasPairMatching_edgeList_iff_pairIncidenceMatching
        (five_pairs_nodup huv hxu hxv hyu hyv hxy)).mpr hm⟩
    · have hset : ({u, v, x, y} : Finset (Fin n)) = {u, v, y, x} := by ext z; simp; grind
      rw [hset, ← five_pairs_toFinset_eq huv hyu hyv hxu hxv hxy.symm] at hm
      exact ⟨y, hy, x, ⟨hx, hgt⟩, (hasPairMatching_edgeList_iff_pairIncidenceMatching
        (five_pairs_nodup huv hyu hyv hxu hxv hxy.symm)).mpr hm⟩

/-- A pair `(u, v)` belongs to `alg3RepairedBadPairs H` iff `u < v` and `IsBadPair H u v`. -/
@[simp, grind =] theorem mem_alg3RepairedBadPairs_iff {n : ℕ} {H : UniformHypergraph 3 (Fin n)}
    {u v : Fin n} : (u, v) ∈ alg3RepairedBadPairs H ↔ u < v ∧ IsBadPair H u v := by
  rw [alg3RepairedBadPairs, alg3BadPairsWithThreshold, List.mem_filter, mem_allPairCoords_iff,
    isBadPair_iff]
  refine and_congr_right fun huv ↦ ?_; dsimp only; split_ifs with hlt2
  · have hlt2' : (commonDeg3Neighbors H u v).length < 2 := of_decide_eq_true hlt2
    refine iff_of_true rfl ⟨huv.ne, fun hg ↦ ?_⟩
    rcases isGoodPair_iff_commonDeg3Neighbors_matching.mp hg with ⟨_, x, hx, y, hy, hxy, _⟩
    have hsub : ({x, y} : Finset (Fin n)) ⊆ (commonDeg3Neighbors H u v).toFinset := fun z hz ↦ by
      rcases mem_insert.mp hz with rfl | hz'
      · exact List.mem_toFinset.mpr hx
      · rw [mem_singleton.mp hz']; exact List.mem_toFinset.mpr hy
    have hcard := card_le_card hsub
    rw [card_pair hxy, List.toFinset_card_of_nodup (nodup_commonDeg3Neighbors H u v)] at hcard
    omega
  · rw [Bool.not_eq_true', ← Bool.not_eq_true, cn_any_pair_iff_isGoodPair huv.ne]
    exact ⟨fun hng ↦ ⟨huv.ne, hng⟩, And.right⟩

/-- Every genuinely bad pair `(u, v)` with `u < v` is also marked bad by
`alg3LiteralBadPairs H`. -/
lemma alg3RepairedBadPairs_subset_alg3LiteralBadPairs {n : ℕ} (H : UniformHypergraph 3 (Fin n)) :
    ∀ p ∈ alg3RepairedBadPairs H, p ∈ alg3LiteralBadPairs H := by
  rintro ⟨u, v⟩ hp; rcases mem_alg3RepairedBadPairs_iff.mp hp with ⟨huv, hbad⟩
  rw [alg3LiteralBadPairs, alg3BadPairsWithThreshold, List.mem_filter, mem_allPairCoords_iff]
  refine ⟨huv, ?_⟩; dsimp only; split_ifs with hlt3
  · rfl
  · rw [Bool.not_eq_true', ← Bool.not_eq_true, cn_any_pair_iff_isGoodPair huv.ne]
    exact hbad.not_isGoodPair

private lemma isGoodPair_of_mem_finset3 {n : ℕ} {H : UniformHypergraph 3 (Fin n)}
    {a b c x y : Fin n} (hx : x ∈ ({a, b, c} : Finset (Fin n)))
    (hy : y ∈ ({a, b, c} : Finset (Fin n))) (hg : IsGoodPair H x y) :
    IsGoodPair H a b ∨ IsGoodPair H b c ∨ IsGoodPair H a c := by
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> first
    | exact absurd rfl hg.ne | exact Or.inl hg | exact Or.inl hg.symm
    | exact Or.inr (Or.inl hg) | exact Or.inr (Or.inl hg.symm)
    | exact Or.inr (Or.inr hg) | exact Or.inr (Or.inr hg.symm)

/-- Repaired saturation checker `alg3RepairedIsBergeK4Saturated` is both sound and complete for
`H.IsBergeSaturated bergeK4Graph`. -/
theorem alg3RepairedIsBergeK4Saturated_eq_true_iff {n : ℕ} {H : UniformHypergraph 3 (Fin n)} :
    alg3RepairedIsBergeK4Saturated H = true ↔ H.IsBergeSaturated bergeK4Graph := by
  rw [alg3RepairedIsBergeK4Saturated_def, alg3SaturatedFromBadPairs,
    isBergeSaturated_bergeK4Graph_iff]
  cases hfreeB : alg2IsBergeK4Free H
  · exact iff_of_false (by simp)
      (fun ⟨hf, _⟩ ↦ absurd (alg2IsBergeK4Free_eq_true_iff.mpr hf) (by simp [hfreeB]))
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true',
      List.any_eq_false, Prod.forall, mem_allTripleCoords_iff, Bool.and_eq_true,
      decide_eq_true_eq, not_and, mem_alg3RepairedBadPairs_iff]
    refine ⟨fun hall ↦ ⟨alg2IsBergeK4Free_eq_true_iff.mp hfreeB, fun a b c hab hbc hac hnot ↦ ?_⟩,
      fun ⟨_, hgood⟩ a b c ⟨hab, hbc⟩ ⟨⟨_, hbad1⟩, ⟨_, hbad2⟩, _, hbad3⟩ hnot ↦
        (hgood a b c hab.ne hbc.ne (hab.trans hbc).ne hnot).elim hbad1.not_isGoodPair
          (fun h ↦ h.elim hbad2.not_isGoodPair hbad3.not_isGoodPair)⟩
    let s : List (Fin n) := (List.finRange n).filter (· ∈ ({a, b, c} : Finset (Fin n)))
    have hs_set : s.toFinset = {a, b, c} := by ext w; simp [s]
    have hs_lt : s.Pairwise (· < ·) := (pairwise_lt_finRange n).filter _
    have hs_len : s.length = 3 := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _), hs_set,
        card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
    rcases s with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;> simp at hs_len
    have hxy : x < y := (List.pairwise_cons.mp hs_lt).1 y (by simp)
    have hyz : y < z := (List.pairwise_cons.mp (List.pairwise_cons.mp hs_lt).2).1 z (by simp)
    have hset : ({x, y, z} : Finset (Fin n)) = {a, b, c} := by rw [← hs_set]; ext w; simp
    by_contra hno; push Not at hno
    have hng (u v : Fin n) (hu : u ∈ ({a, b, c} : Finset (Fin n)))
        (hv : v ∈ ({a, b, c} : Finset (Fin n))) : ¬ IsGoodPair H u v := fun hg ↦
      (isGoodPair_of_mem_finset3 hu hv hg).elim hno.1 (fun h ↦ h.elim hno.2.1 hno.2.2)
    exact hall x y z ⟨hxy, hyz⟩
      ⟨⟨hxy, isBadPair_iff.mpr ⟨hxy.ne, hng x y (hset ▸ by simp) (hset ▸ by simp)⟩⟩,
       ⟨hyz, isBadPair_iff.mpr ⟨hyz.ne, hng y z (hset ▸ by simp) (hset ▸ by simp)⟩⟩,
       hxy.trans hyz,
       isBadPair_iff.mpr ⟨(hxy.trans hyz).ne, hng x z (hset ▸ by simp) (hset ▸ by simp)⟩⟩
      (hset.symm ▸ hnot)

/-- Literal saturation checker `alg3LiteralIsBergeK4Saturated` is one-sided sound. -/
theorem alg3LiteralIsBergeK4Saturated_sound {n : ℕ} {H : UniformHypergraph 3 (Fin n)}
    (h : alg3LiteralIsBergeK4Saturated H = true) : H.IsBergeSaturated bergeK4Graph := by
  rw [← alg3RepairedIsBergeK4Saturated_eq_true_iff, alg3RepairedIsBergeK4Saturated_def,
    alg3SaturatedFromBadPairs]
  rw [alg3LiteralIsBergeK4Saturated_def, alg3SaturatedFromBadPairs] at h
  cases hfreeB : alg2IsBergeK4Free H
  · simp [hfreeB] at h
  · simp only [hfreeB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true',
      List.any_eq_false, Prod.forall, Bool.and_eq_true, decide_eq_true_eq, not_and] at h ⊢
    exact fun a b c ht ⟨h1, h2, h3⟩ hnot ↦ h a b c ht
      ⟨alg3RepairedBadPairs_subset_alg3LiteralBadPairs H (a, b) h1,
       alg3RepairedBadPairs_subset_alg3LiteralBadPairs H (b, c) h2,
       alg3RepairedBadPairs_subset_alg3LiteralBadPairs H (a, c) h3⟩ hnot

/-- Five-vertex extremal Berge-$K_4$-saturated $3$-graph witnessing a false negative for the
literal `< 3` threshold. -/
@[expose] def alg3CounterexampleH : UniformHypergraph 3 (Fin 5) :=
  mkHypergraphFromTriples [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 3), (0, 3, 4)] (by decide)
/-- Definitional unfolding of `alg3CounterexampleH`. -/
lemma alg3CounterexampleH_def : alg3CounterexampleH =
    mkHypergraphFromTriples [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 3), (0, 3, 4)]
      (by decide) := rfl

/-- `alg3CounterexampleH` is Berge-$K_4$-saturated, yet `alg3LiteralIsBergeK4Saturated` returns
`false` while `alg3RepairedIsBergeK4Saturated` returns `true`. -/
theorem alg3Literal_order5No1_counterexample :
    alg3CounterexampleH.IsBergeSaturated bergeK4Graph ∧
      alg3LiteralIsBergeK4Saturated alg3CounterexampleH = false ∧
      alg3RepairedIsBergeK4Saturated alg3CounterexampleH = true :=
  ⟨decideBergeK4Saturated_eq_true_iff.mp (by decide), by decide, by decide⟩

end Alg3BergeK4Saturated

/-! ### Exhaustive non-isomorphic search pipeline -/

section Alg1Search

/-- Build a `3`-uniform hypergraph on `Fin n` from a list of vertex finsets by retaining all
`3`-element subsets. -/
@[expose] def mkHypergraphOfEdgeList {n : ℕ} (es : List (Finset (Fin n))) :
    UniformHypergraph 3 (Fin n) where
  edges := (es.filter fun e ↦ decide (#e = 3)).toFinset
  edge_card _ he := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp he)).2
/-- Definitional unfolding of `(mkHypergraphOfEdgeList es).edges`. -/
lemma mkHypergraphOfEdgeList_def {n : ℕ} (es : List (Finset (Fin n))) :
    (mkHypergraphOfEdgeList es).edges = (es.filter fun e ↦ decide (#e = 3)).toFinset := rfl

private lemma mkHypergraphOfEdgeList_edges_of_sublist {n : ℕ} {es : List (Finset (Fin n))}
    (hsub : List.Sublist es (allTriplesList n)) :
    (mkHypergraphOfEdgeList es).edges = es.toFinset := by
  rw [mkHypergraphOfEdgeList_def, List.filter_eq_self.mpr
    fun e he ↦ decide_eq_true (mem_allTriplesList_iff.mp (hsub.subset he))]

/-- Candidate hypergraph generator enumerating all `nEdges`-hyperedge `3`-uniform hypergraphs on
`Fin n` in which every vertex has degree at least `minDeg`. -/
@[expose] def generateCandidateHypergraphs (n nEdges minDeg : ℕ) :
    List (UniformHypergraph 3 (Fin n)) :=
  ((List.sublistsLen nEdges (allTriplesList n)).map mkHypergraphOfEdgeList).filter fun H ↦
    (List.finRange n).all fun v ↦ decide (minDeg ≤ ((edgeList H).filter (v ∈ ·)).length)
/-- Definitional unfolding of `generateCandidateHypergraphs n nEdges minDeg`. -/
lemma generateCandidateHypergraphs_def (n nEdges minDeg : ℕ) :
    generateCandidateHypergraphs n nEdges minDeg =
      ((List.sublistsLen nEdges (allTriplesList n)).map mkHypergraphOfEdgeList).filter fun H ↦
        (List.finRange n).all fun v ↦
          decide (minDeg ≤ ((edgeList H).filter (v ∈ ·)).length) := rfl
/-- `H ∈ generateCandidateHypergraphs n nEdges minDeg` iff `#H.edges = nEdges` and every vertex
of `H` has degree at least `minDeg`. -/
@[simp, grind =] theorem mem_generateCandidateHypergraphs_iff {n nEdges minDeg : ℕ}
    {H : UniformHypergraph 3 (Fin n)} :
    H ∈ generateCandidateHypergraphs n nEdges minDeg ↔
      #H.edges = nEdges ∧ ∀ v : Fin n, minDeg ≤ H.degree v := by
  rw [generateCandidateHypergraphs_def, List.mem_filter]
  simp only [List.mem_map, List.mem_sublistsLen, List.all_eq_true, List.mem_finRange,
    true_implies, decide_eq_true_eq, filter_edgeList_length_eq_degree]; constructor
  · rintro ⟨⟨es, ⟨hsub, hlen⟩, rfl⟩, hdeg⟩
    rw [mkHypergraphOfEdgeList_edges_of_sublist hsub,
      List.toFinset_card_of_nodup (hsub.nodup (allTriplesList_nodup n)), hlen]
    exact ⟨rfl, hdeg⟩
  · rintro ⟨hcard, hdeg⟩
    have hsub : List.Sublist (edgeList H) (allTriplesList n) := by
      rw [edgeList_def]; exact List.filter_sublist
    refine ⟨⟨edgeList H, ⟨hsub, (length_edgeList H).trans hcard⟩, ?_⟩, hdeg⟩
    ext e; rw [mkHypergraphOfEdgeList_edges_of_sublist hsub, List.mem_toFinset, mem_edgeList_iff]

/-- Filter a candidate list to Berge-$K_4$-saturated hypergraphs via
`alg3RepairedIsBergeK4Saturated`. -/
@[expose] def selectBergeK4Saturated {n : ℕ}
    (candidates : List (UniformHypergraph 3 (Fin n))) : List (UniformHypergraph 3 (Fin n)) :=
  candidates.filter alg3RepairedIsBergeK4Saturated
/-- Definitional unfolding of `selectBergeK4Saturated candidates`. -/
lemma selectBergeK4Saturated_def {n : ℕ} (candidates : List (UniformHypergraph 3 (Fin n))) :
    selectBergeK4Saturated candidates = candidates.filter alg3RepairedIsBergeK4Saturated := rfl
/-- Membership characterization of `selectBergeK4Saturated candidates`. -/
@[simp, grind =] theorem mem_selectBergeK4Saturated_iff {n : ℕ}
    {candidates : List (UniformHypergraph 3 (Fin n))} {H : UniformHypergraph 3 (Fin n)} :
    H ∈ selectBergeK4Saturated candidates ↔
      H ∈ candidates ∧ H.IsBergeSaturated bergeK4Graph := by
  rw [selectBergeK4Saturated_def, List.mem_filter, alg3RepairedIsBergeK4Saturated_eq_true_iff]

/-- Deduplicate a list of `3`-uniform hypergraphs on `Fin n` modulo `UniformHypergraph.IsIso`. -/
noncomputable def dedupNonIsomorphic {n : ℕ} :
    List (UniformHypergraph 3 (Fin n)) → List (UniformHypergraph 3 (Fin n))
  | [] => []
  | H :: Hs =>
    let rest := dedupNonIsomorphic Hs
    @ite _ (∃ H' ∈ rest, H.IsIso H') (Classical.dec _) rest (H :: rest)

/-- Every hypergraph retained by `dedupNonIsomorphic l` belongs to `l`. -/
theorem mem_of_mem_dedupNonIsomorphic {n : ℕ} {l : List (UniformHypergraph 3 (Fin n))}
    {H : UniformHypergraph 3 (Fin n)} (h : H ∈ dedupNonIsomorphic l) : H ∈ l := by
  classical
  induction l with
  | nil => simp [dedupNonIsomorphic] at h
  | cons H₀ Hs ih =>
    dsimp only [dedupNonIsomorphic] at h; split_ifs at h with hex
    · exact List.mem_cons_of_mem H₀ (ih h)
    · exact (List.mem_cons.mp h).elim (fun hEq ↦ hEq ▸ List.mem_cons_self)
        (fun h' ↦ List.mem_cons_of_mem H₀ (ih h'))

/-- The output of `dedupNonIsomorphic l` is pairwise non-isomorphic. -/
theorem pairwise_not_isIso_dedupNonIsomorphic {n : ℕ} (l : List (UniformHypergraph 3 (Fin n))) :
    (dedupNonIsomorphic l).Pairwise (fun H₁ H₂ ↦ ¬ H₁.IsIso H₂) := by
  classical
  induction l with
  | nil => exact List.Pairwise.nil
  | cons H₀ Hs ih =>
    dsimp only [dedupNonIsomorphic]; split_ifs with hex
    · exact ih
    · exact List.pairwise_cons.mpr ⟨fun H' hH' hIso ↦ hex ⟨H', hH', hIso⟩, ih⟩

/-- Every hypergraph in `l` is isomorphic to some representative in `dedupNonIsomorphic l`. -/
theorem exists_mem_dedupNonIsomorphic_isIso {n : ℕ} {l : List (UniformHypergraph 3 (Fin n))}
    {H : UniformHypergraph 3 (Fin n)} (h : H ∈ l) :
    ∃ H' ∈ dedupNonIsomorphic l, H.IsIso H' := by
  classical
  induction l with
  | nil => simp at h
  | cons H₀ Hs ih =>
    dsimp only [dedupNonIsomorphic]
    rcases List.mem_cons.mp h with rfl | h'
    · split_ifs with hex; exacts [hex, ⟨H, List.mem_cons_self, isIso_refl H⟩]
    · rcases ih h' with ⟨H', hH', hIso⟩
      split_ifs with hex; exacts [⟨H', hH', hIso⟩, ⟨H', List.mem_cons_of_mem H₀ hH', hIso⟩]

/-- Complete search pipeline for pairwise non-isomorphic `3`-uniform Berge-$K_4$-saturated
hypergraphs on `Fin n` with `nEdges` hyperedges and vertex degrees at least `minDeg`. -/
noncomputable def alg1SearchBergeK4Saturated (n nEdges minDeg : ℕ) :
    List (UniformHypergraph 3 (Fin n)) :=
  dedupNonIsomorphic (selectBergeK4Saturated (generateCandidateHypergraphs n nEdges minDeg))
/-- Definitional unfolding of `alg1SearchBergeK4Saturated n nEdges minDeg`. -/
lemma alg1SearchBergeK4Saturated_def (n nEdges minDeg : ℕ) :
    alg1SearchBergeK4Saturated n nEdges minDeg =
      dedupNonIsomorphic
        (selectBergeK4Saturated (generateCandidateHypergraphs n nEdges minDeg)) := by rfl

/-- Soundness of `alg1SearchBergeK4Saturated` for arbitrary `n`. -/
theorem alg1SearchBergeK4Saturated_sound_degree {n nEdges minDeg : ℕ}
    {H : UniformHypergraph 3 (Fin n)} (h : H ∈ alg1SearchBergeK4Saturated n nEdges minDeg) :
    H.IsBergeSaturated bergeK4Graph ∧ #H.edges = nEdges ∧ ∀ v : Fin n, minDeg ≤ H.degree v := by
  rcases mem_selectBergeK4Saturated_iff.mp (mem_of_mem_dedupNonIsomorphic h) with ⟨hcand, hsat⟩
  rcases mem_generateCandidateHypergraphs_iff.mp hcand with ⟨hcard, hdeg⟩
  exact ⟨hsat, hcard, hdeg⟩

/-- Soundness of `alg1SearchBergeK4Saturated` on nonempty vertex sets `[NeZero n]`. -/
theorem alg1SearchBergeK4Saturated_sound {n nEdges minDeg : ℕ} [NeZero n]
    {H : UniformHypergraph 3 (Fin n)} (h : H ∈ alg1SearchBergeK4Saturated n nEdges minDeg) :
    H.IsBergeSaturated bergeK4Graph ∧ #H.edges = nEdges ∧ minDeg ≤ H.minDegree := by
  rcases alg1SearchBergeK4Saturated_sound_degree h with ⟨hsat, hcard, hdeg⟩
  exact ⟨hsat, hcard, le_minDegree_of_forall_le_degree hdeg⟩

/-- Pairwise non-isomorphism of `alg1SearchBergeK4Saturated n nEdges minDeg`. -/
theorem alg1SearchBergeK4Saturated_pairwise_not_isIso (n nEdges minDeg : ℕ) :
    (alg1SearchBergeK4Saturated n nEdges minDeg).Pairwise (fun H₁ H₂ ↦ ¬ H₁.IsIso H₂) :=
  pairwise_not_isIso_dedupNonIsomorphic _

/-- Completeness of `alg1SearchBergeK4Saturated`: every Berge-$K_4$-saturated `3`-uniform
hypergraph on `Fin n` (`[NeZero n]`) with `nEdges` hyperedges and `minDeg ≤ H.minDegree` is
isomorphic to a representative in `alg1SearchBergeK4Saturated n nEdges minDeg`. -/
theorem alg1SearchBergeK4Saturated_complete {n nEdges minDeg : ℕ} [NeZero n]
    {H : UniformHypergraph 3 (Fin n)} (hsat : H.IsBergeSaturated bergeK4Graph)
    (hcard : #H.edges = nEdges) (hdeg : minDeg ≤ H.minDegree) :
    ∃ H' ∈ alg1SearchBergeK4Saturated n nEdges minDeg, H.IsIso H' :=
  exists_mem_dedupNonIsomorphic_isIso (mem_selectBergeK4Saturated_iff.mpr
    ⟨mem_generateCandidateHypergraphs_iff.mpr
      ⟨hcard, fun v ↦ hdeg.trans (H.minDegree_le_degree v)⟩, hsat⟩)

end Alg1Search

end Papers.arxiv_2601_18455
