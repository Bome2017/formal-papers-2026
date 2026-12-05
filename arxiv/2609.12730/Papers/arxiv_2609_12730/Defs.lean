module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paramhans Kushwaha, "On the Hilbert Series
   and Multiplicity of Generalized Binomial Edge Ideals", arXiv:2609.12730,
   https://arxiv.org/abs/2609.12730. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import PaperLib.RingTheory.GradedAlgebra.HilbertReduction
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.RingTheory.MvPolynomial.DeterminantalIdeal
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.Tactic.Ring

/-!
# Definitions and Foundations for Generalized Binomial Edge Ideals

This module develops, under standard Lean axioms, the combinatorial and algebraic carriers and
foundational APIs for generalized binomial edge ideals $J_{m, G}$ of simple graphs:

* Maximal cliques, clique degree $\mathrm{cdeg}_G(v)$, free and internal vertices $\mathrm{iv}(G)$,
  closed-neighborhood clique completion $G_v$, and vertex / subset deletions $G \setminus v$ and
  $G \setminus T$.
* Connected-component counts, cut vertices, cut sets $\mathscr{C}(G)$, free cliques, and free
  clique degree $\mathrm{fcdeg}_G(v)$.
* Partial joins $H(*)^r K_q$, edgeless graphs $K_q^c$, doubly whiskered graphs $W^2(G)$, disjoint
  path unions, multifan graphs $M_{n_1, \ldots, n_r}$, wheel graphs $W_{n+1}$, and the concrete
  benchmark graphs from the source figures (reusing Mathlib's
  `SimpleGraph.completeMultipartiteGraph` for complete $r$-partite graphs).
* Generic $2$-minors, binomial edge ideals of graph pairs $J_{G_1, G_2}$, generalized binomial edge
  ideals $J_{m, G}$, minimal-prime candidate ideals $P_T(m, G)$ (both in reachability form and as
  componentwise complete-graph sums), and quotient Hilbert functions, Hilbert series, and Krull
  dimensions together with isomorphism invariance under $G \simeq_g G'$.

## Main declarations

* `Papers.«arxiv-2609.12730».maximalCliques`, `Papers.«arxiv-2609.12730».cdeg`,
  `Papers.«arxiv-2609.12730».IsFreeVertex`, `Papers.«arxiv-2609.12730».iv`,
  `Papers.«arxiv-2609.12730».cliqueCompletion`, `Papers.«arxiv-2609.12730».deleteVertex`,
  `Papers.«arxiv-2609.12730».deleteVertices`
* `Papers.«arxiv-2609.12730».numComponents`, `Papers.«arxiv-2609.12730».compCount`,
  `Papers.«arxiv-2609.12730».IsCutVertexIn`, `Papers.«arxiv-2609.12730».IsCutSet`,
  `Papers.«arxiv-2609.12730».cutSets`, `Papers.«arxiv-2609.12730».IsFreeClique`,
  `Papers.«arxiv-2609.12730».fcdeg`
* `Papers.«arxiv-2609.12730».partialJoin`, `Papers.«arxiv-2609.12730».partialJoinComplete`,
  `Papers.«arxiv-2609.12730».edgelessGraph`, `Papers.«arxiv-2609.12730».doublyWhiskered`,
  `Papers.«arxiv-2609.12730».disjointPaths`, `Papers.«arxiv-2609.12730».multifan`,
  `Papers.«arxiv-2609.12730».wheelGraph`, `Papers.«arxiv-2609.12730».figJoinGraph`,
  `Papers.«arxiv-2609.12730».figPartialJoinGraph`, `Papers.«arxiv-2609.12730».figVertexDeleteGraph`
* `Papers.«arxiv-2609.12730».minor2`, `Papers.«arxiv-2609.12730».binomEdgeIdealPair`,
  `Papers.«arxiv-2609.12730».genBinomEdgeIdeal`, `Papers.«arxiv-2609.12730».varIdeal`,
  `Papers.«arxiv-2609.12730».primeIdealCut`, `Papers.«arxiv-2609.12730».hilbertFun`,
  `Papers.«arxiv-2609.12730».hilbertSeries`, `Papers.«arxiv-2609.12730».krullDimQuotient`

## Source correspondence

* Section 1 (`arx-corrected.tex` lines 99–118): `minor2`, `binomEdgeIdealPair`,
  `binomEdgeIdealPair_eq_span_lt`, `genBinomEdgeIdeal`,
  `genBinomEdgeIdeal_top_eq_determinantalIdeal`.
* Section 2.1 (`arx-corrected.tex` lines 135–137): `maximalCliques`, `cdeg`, `IsFreeVertex`, `iv`,
  `cliqueCompletion`, `deleteVertex`, `deleteVertices`.
* Section 2.2 (`arx-corrected.tex` lines 138–176): `hilbertFun`, `hilbertSeries`,
  `krullDimQuotient`, `numComponents`, `compCount`, `IsCutVertexIn`, `IsCutSet`, `cutSets`,
  `varIdeal`, `primeIdealCut`, `primeIdealCut_eq_varIdeal_sup_iSup_connectedComponent`.
* Section 3 (`arx-corrected.tex` lines 209–328, 420–423): `figJoinLeft`, `figJoinRight`,
  `figJoinGraph`, `partialJoin`, `partialJoinComplete`, `figPartialLeft`, `figPartialJoinGraph`,
  `edgelessGraph`.
* Section 4 (`arx-corrected.tex` lines 441–445, 478–560): `IsFreeClique`, `fcdeg`,
  `doublyWhiskered`, `figVertexDeleteGraph`.
* Section 5 (`arx-corrected.tex` lines 563–566, 618–622): `disjointPaths`, `multifan`,
  `wheelGraph`.
-/

public section

namespace Papers.arxiv_2609_12730

/-! ### Cliques, clique degree, free/internal vertices, completion, and deletion -/

section CliquesAndDeletion

variable {V V' : Type*}

/-- The finite set of maximal cliques of a simple graph `G` on a finite vertex type `V`. -/
noncomputable def maximalCliques (G : SimpleGraph V) [Fintype V] : Finset (Finset V) :=
  have := Classical.decPred fun C : Finset V ↦ Maximal G.IsClique (C : Set V)
  Finset.univ.filter fun C : Finset V ↦ Maximal G.IsClique (C : Set V)

theorem maximalCliques_def (G : SimpleGraph V) [Fintype V] :
    maximalCliques G =
      (have := Classical.decPred fun C : Finset V ↦ Maximal G.IsClique (C : Set V)
       Finset.univ.filter fun C : Finset V ↦ Maximal G.IsClique (C : Set V)) := by rfl

@[simp, grind =]
theorem mem_maximalCliques_iff [Fintype V] {G : SimpleGraph V} {C : Finset V} :
    C ∈ maximalCliques G ↔ Maximal G.IsClique (C : Set V) := by
  simp [maximalCliques]

/-- Every clique of a graph on a finite vertex type is contained in a maximal clique. -/
theorem exists_mem_maximalCliques_superset [Fintype V] {G : SimpleGraph V} {s : Set V}
    (hs : G.IsClique s) : ∃ C ∈ maximalCliques G, s ⊆ (C : Set V) := by
  classical
  let S : Finset (Finset V) :=
    Finset.univ.filter fun D : Finset V ↦ G.IsClique (D : Set V) ∧ s ⊆ (D : Set V)
  have hS : S.Nonempty := ⟨s.toFinset, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by simpa using hs, fun _ hx ↦ Set.mem_toFinset.mpr hx⟩⟩
  obtain ⟨C, hCS, hmax⟩ := S.exists_max_image Finset.card hS
  obtain ⟨_, hC_cl, hsC⟩ := Finset.mem_filter.mp hCS
  refine ⟨C, mem_maximalCliques_iff.mpr ⟨hC_cl, fun t ht hCt ↦ ?_⟩, hsC⟩
  have htS : t.toFinset ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by simpa using ht, hsC.trans (by simpa using hCt)⟩
  have hEq : C = t.toFinset :=
    Finset.eq_of_subset_of_card_le (fun _ hx ↦ Set.mem_toFinset.mpr (hCt hx)) (hmax _ htS)
  intro x hx
  simpa [hEq] using hx

/-- Transport of maximal-clique membership along a graph isomorphism `e : G ≃g G'`. -/
theorem mem_maximalCliques_map_iso [Fintype V] [Fintype V'] {G : SimpleGraph V}
    {G' : SimpleGraph V'} (e : G ≃g G') (C : Finset V) :
    C.map e.toEquiv.toEmbedding ∈ maximalCliques G' ↔ C ∈ maximalCliques G := by
  have hcl : ∀ s : Set V, G'.IsClique (e '' s) ↔ G.IsClique s := fun s ↦ by
    refine ⟨fun h u hu w hw hne ↦ e.map_adj_iff.mp (h ⟨u, hu, rfl⟩ ⟨w, hw, rfl⟩
      (e.injective.ne hne)), ?_⟩
    rintro h _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩ hne
    exact e.map_adj_iff.mpr (h hu hw (ne_of_apply_ne e hne))
  rw [mem_maximalCliques_iff, mem_maximalCliques_iff, Finset.coe_map, Equiv.coe_toEmbedding]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨(hcl C).mp h1, fun t ht hCt x hx ↦ ?_⟩,
    fun ⟨h1, h2⟩ ↦ ⟨(hcl C).mpr h1, fun t ht hCt y hy ↦ ?_⟩⟩
  · rcases h2 ((hcl t).mpr ht) (Set.image_mono hCt) ⟨x, hx, rfl⟩ with ⟨z, hz, hzx⟩
    exact e.injective hzx ▸ hz
  · have hpre : G.IsClique (e.symm '' t) := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
      exact e.symm.map_adj_iff.mpr (ht ha hb (ne_of_apply_ne e.symm hne))
    have hsub : (C : Set V) ⊆ e.symm '' t := fun u hu ↦
      ⟨e u, hCt ⟨u, hu, rfl⟩, e.symm_apply_apply u⟩
    exact ⟨e.symm y, h2 hpre hsub ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩

/-- The *clique degree* $\mathrm{cdeg}_G(v)$ of a vertex `v` in a finite simple graph `G`, equal to
the number of maximal cliques of `G` containing `v`. -/
noncomputable def cdeg (G : SimpleGraph V) [Fintype V] (v : V) : ℕ :=
  have := Classical.decEq V
  ((maximalCliques G).filter (v ∈ ·)).card

theorem cdeg_def (G : SimpleGraph V) [Fintype V] (v : V) :
    cdeg G v = (have := Classical.decEq V; ((maximalCliques G).filter (v ∈ ·)).card) := by rfl

/-- Evaluation of `cdeg` under any `[DecidableEq V]` instance. -/
theorem cdeg_eq_card_filter (G : SimpleGraph V) [Fintype V] [DecidableEq V] (v : V) :
    cdeg G v = ((maximalCliques G).filter (v ∈ ·)).card := by
  rw [cdeg_def]
  cases Subsingleton.elim (Classical.decEq V) ‹DecidableEq V›
  rfl

/-- Every vertex in a finite simple graph belongs to at least one maximal clique. -/
theorem one_le_cdeg (G : SimpleGraph V) [Fintype V] (v : V) : 1 ≤ cdeg G v := by
  classical
  rw [cdeg_eq_card_filter]
  obtain ⟨C, hC, hvC⟩ := exists_mem_maximalCliques_superset (G.isClique_singleton v)
  exact Finset.card_pos.mpr ⟨C, Finset.mem_filter.mpr ⟨hC, hvC rfl⟩⟩

theorem cdeg_pos (G : SimpleGraph V) [Fintype V] (v : V) : 0 < cdeg G v := one_le_cdeg G v

/-- A vertex `v` has clique degree `1` iff its closed neighborhood `insert v (G.neighborSet v)` is
a clique in `G`. -/
theorem cdeg_eq_one_iff_isClique_closedNeighbor [Fintype V] {G : SimpleGraph V} {v : V} :
    cdeg G v = 1 ↔ G.IsClique (insert v (G.neighborSet v)) := by
  classical
  rw [cdeg_eq_card_filter]
  have hsub_nbhd : ∀ {t : Set V}, G.IsClique t → v ∈ t → t ⊆ insert v (G.neighborSet v) := by
    intro t ht hv u hu
    rcases eq_or_ne u v with rfl | hne
    · exact Set.mem_insert u _
    · exact Set.mem_insert_of_mem v (ht hv hu hne.symm)
  refine ⟨fun hcard ↦ ?_, fun hcl ↦ ?_⟩
  · obtain ⟨C, hC_eq⟩ := Finset.card_eq_one.mp hcard
    obtain ⟨hC_max, hvC⟩ := Finset.mem_filter.mp (hC_eq ▸ Finset.mem_singleton_self C)
    refine (mem_maximalCliques_iff.mp hC_max).1.subset fun u hu ↦ ?_
    rcases Set.mem_insert_iff.mp hu with rfl | huv
    · exact hvC
    · obtain ⟨D, hD_max, hvuD⟩ :=
        exists_mem_maximalCliques_superset (G.isClique_pair.mpr fun _ ↦ huv)
      have hDC : D = C := Finset.mem_singleton.mp
        (hC_eq ▸ Finset.mem_filter.mpr ⟨hD_max, hvuD (Set.mem_insert v _)⟩)
      exact hDC ▸ hvuD (Set.mem_insert_of_mem v rfl)
  · let N : Finset V := (insert v (G.neighborSet v)).toFinset
    have hN_coe : (N : Set V) = insert v (G.neighborSet v) := Set.coe_toFinset _
    have hvN : v ∈ N := Set.mem_toFinset.mpr (Set.mem_insert v _)
    have hN_max : N ∈ maximalCliques G := mem_maximalCliques_iff.mpr
      ⟨hN_coe ▸ hcl, fun t ht hNt ↦ hN_coe ▸ hsub_nbhd ht (hNt hvN)⟩
    have hfilt : (maximalCliques G).filter (v ∈ ·) = {N} := by
      ext C
      rw [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨hC, hvC⟩ ↦ ?_, fun hCN ↦ hCN ▸ ⟨hN_max, hvN⟩⟩
      obtain ⟨hC_cl, hC_up⟩ := mem_maximalCliques_iff.mp hC
      have hCN_sub : (C : Set V) ⊆ (N : Set V) := hN_coe ▸ hsub_nbhd hC_cl hvC
      exact Finset.coe_inj.mp (Set.Subset.antisymm hCN_sub (hC_up (hN_coe ▸ hcl) hCN_sub))
    rw [hfilt, Finset.card_singleton]

/-- Invariance of clique degree under a graph isomorphism `e : G ≃g G'`. -/
theorem cdeg_iso [Fintype V] [Fintype V'] {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') (v : V) : cdeg G' (e v) = cdeg G v := by
  classical
  rw [cdeg_eq_card_filter, cdeg_eq_card_filter]
  refine Finset.card_bij (fun C _ ↦ C.map e.symm.toEquiv.toEmbedding) ?_ ?_ ?_
  · intro C hC
    obtain ⟨hCm, hvC⟩ := Finset.mem_filter.mp hC
    exact Finset.mem_filter.mpr ⟨(mem_maximalCliques_map_iso e.symm C).mpr hCm,
      Finset.mem_map.mpr ⟨e v, hvC, e.symm_apply_apply v⟩⟩
  · intro _ _ _ _ hEq
    exact Finset.map_injective e.symm.toEquiv.toEmbedding hEq
  · intro D hD
    obtain ⟨hDm, hvD⟩ := Finset.mem_filter.mp hD
    refine ⟨D.map e.toEquiv.toEmbedding, Finset.mem_filter.mpr
      ⟨(mem_maximalCliques_map_iso e D).mpr hDm, Finset.mem_map_of_mem _ hvD⟩, ?_⟩
    rw [Finset.map_map]
    convert Finset.map_refl (s := D)
    ext y
    exact e.symm_apply_apply y

/-- A vertex `v` of a finite simple graph `G` is a *free vertex* if `cdeg G v = 1`. -/
def IsFreeVertex (G : SimpleGraph V) [Fintype V] (v : V) : Prop := cdeg G v = 1

theorem isFreeVertex_def (G : SimpleGraph V) [Fintype V] (v : V) :
    IsFreeVertex G v = (cdeg G v = 1) := by rfl

@[grind =] theorem isFreeVertex_iff [Fintype V] {G : SimpleGraph V} {v : V} :
    IsFreeVertex G v ↔ cdeg G v = 1 := Iff.rfl

theorem isFreeVertex_iff_isClique_closedNeighbor [Fintype V] {G : SimpleGraph V} {v : V} :
    IsFreeVertex G v ↔ G.IsClique (insert v (G.neighborSet v)) :=
  cdeg_eq_one_iff_isClique_closedNeighbor

theorem isFreeVertex_iso [Fintype V] [Fintype V'] {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') (v : V) : IsFreeVertex G' (e v) ↔ IsFreeVertex G v := by
  rw [isFreeVertex_iff, isFreeVertex_iff, cdeg_iso e v]

/-- The set $\mathrm{iv}(G)$ of *internal vertices* (non-free vertices) of `G`. -/
def iv (G : SimpleGraph V) [Fintype V] : Set V := {v : V | cdeg G v ≠ 1}

theorem iv_def (G : SimpleGraph V) [Fintype V] : iv G = {v : V | cdeg G v ≠ 1} := by rfl

@[simp, grind =] theorem mem_iv_iff [Fintype V] {G : SimpleGraph V} {v : V} :
    v ∈ iv G ↔ cdeg G v ≠ 1 := Iff.rfl

theorem mem_iv_iff_not_isFreeVertex [Fintype V] {G : SimpleGraph V} {v : V} :
    v ∈ iv G ↔ ¬ IsFreeVertex G v := Iff.rfl

/-- A vertex belongs to `iv G` iff `2 ≤ cdeg G v`. -/
theorem mem_iv_iff_two_le_cdeg [Fintype V] {G : SimpleGraph V} {v : V} :
    v ∈ iv G ↔ 2 ≤ cdeg G v := by have := one_le_cdeg G v; rw [mem_iv_iff]; omega

/-- A vertex belongs to `iv G` iff `insert v (G.neighborSet v)` is not a clique in `G`. -/
theorem mem_iv_iff_not_isClique_closedNeighbor [Fintype V] {G : SimpleGraph V} {v : V} :
    v ∈ iv G ↔ ¬ G.IsClique (insert v (G.neighborSet v)) := by
  rw [mem_iv_iff, ne_eq, cdeg_eq_one_iff_isClique_closedNeighbor]

theorem mem_iv_iso [Fintype V] [Fintype V'] {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') (v : V) : e v ∈ iv G' ↔ v ∈ iv G := by
  rw [mem_iv_iff, mem_iv_iff, cdeg_iso e v]

/-- The *clique completion* $G_v$ of `G` at `v`, obtained by adding all edges needed to make the
closed neighborhood `insert v (G.neighborSet v)` a clique. -/
def cliqueCompletion (G : SimpleGraph V) (v : V) : SimpleGraph V where
  Adj x y :=
    G.Adj x y ∨ (x ≠ y ∧ x ∈ insert v (G.neighborSet v) ∧ y ∈ insert v (G.neighborSet v))
  symm.symm _ _ h := h.elim (Or.inl ∘ SimpleGraph.Adj.symm)
    fun ⟨hne, hx, hy⟩ ↦ Or.inr ⟨hne.symm, hy, hx⟩
  loopless.irrefl x h := h.elim (G.loopless.irrefl x) fun ⟨hne, _⟩ ↦ hne rfl

theorem cliqueCompletion_def (G : SimpleGraph V) (v : V) :
    (cliqueCompletion G v).Adj = fun x y ↦ G.Adj x y ∨
      (x ≠ y ∧ x ∈ insert v (G.neighborSet v) ∧ y ∈ insert v (G.neighborSet v)) := by rfl

@[simp, grind =] theorem cliqueCompletion_adj {G : SimpleGraph V} {v x y : V} :
    (cliqueCompletion G v).Adj x y ↔ G.Adj x y ∨
      (x ≠ y ∧ x ∈ insert v (G.neighborSet v) ∧ y ∈ insert v (G.neighborSet v)) := by rfl

/-- Decidability of adjacency in `cliqueCompletion G v`. -/
instance instDecidableRelCliqueCompletionAdj (G : SimpleGraph V) (v : V) [DecidableEq V]
    [DecidableRel G.Adj] : DecidableRel (cliqueCompletion G v).Adj :=
  fun _ _ ↦ decidable_of_iff' _ cliqueCompletion_adj

/-- Every graph `G` is a spanning subgraph of `cliqueCompletion G v`. -/
theorem le_cliqueCompletion (G : SimpleGraph V) (v : V) : G ≤ cliqueCompletion G v :=
  fun _ _ h ↦ Or.inl h

/-- Completing the neighborhood of `v` preserves the open neighborhood of `v` itself. -/
@[simp] theorem neighborSet_cliqueCompletion_self (G : SimpleGraph V) (v : V) :
    (cliqueCompletion G v).neighborSet v = G.neighborSet v := by
  ext u; simp only [SimpleGraph.mem_neighborSet, cliqueCompletion_adj, Set.mem_insert_iff, true_or,
    true_and]
  exact ⟨fun h ↦ h.elim id fun ⟨hne, hvu⟩ ↦ hvu.elim (fun hvv ↦ (hne hvv.symm).elim) id, Or.inl⟩

/-- The closed neighborhood of `v` in `cliqueCompletion G v` is a clique in
`cliqueCompletion G v`. -/
theorem isClique_closedNeighbor_cliqueCompletion (G : SimpleGraph V) (v : V) :
    (cliqueCompletion G v).IsClique (insert v ((cliqueCompletion G v).neighborSet v)) := by
  rw [neighborSet_cliqueCompletion_self]; exact fun _ hx _ hy hne ↦ Or.inr ⟨hne, hx, hy⟩

/-- `cliqueCompletion G v = G` iff `insert v (G.neighborSet v)` is already a clique in `G`. -/
theorem cliqueCompletion_eq_self_iff {G : SimpleGraph V} {v : V} :
    cliqueCompletion G v = G ↔ G.IsClique (insert v (G.neighborSet v)) := by
  refine ⟨fun h ↦ ?_, fun hcl ↦ le_antisymm ?_ (le_cliqueCompletion G v)⟩
  · have hc := isClique_closedNeighbor_cliqueCompletion G v
    rwa [neighborSet_cliqueCompletion_self, h] at hc
  · exact fun _ _ hxy ↦ hxy.elim id fun ⟨hne, hx, hy⟩ ↦ hcl hx hy hne

/-- In `cliqueCompletion G v`, the vertex `v` is always a free vertex. -/
theorem isFreeVertex_cliqueCompletion_self (G : SimpleGraph V) [Fintype V] (v : V) :
    IsFreeVertex (cliqueCompletion G v) v :=
  isFreeVertex_iff_isClique_closedNeighbor.mpr (isClique_closedNeighbor_cliqueCompletion G v)

/-- A graph isomorphism `e : G ≃g G'` induces `cliqueCompletion G v ≃g cliqueCompletion G' (e v)`.
-/
def cliqueCompletionIso {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G') (v : V) :
    cliqueCompletion G v ≃g cliqueCompletion G' (e v) where
  toEquiv := e.toEquiv
  map_rel_iff' {_ _} := by
    simp only [RelIso.coe_fn_toEquiv, cliqueCompletion_adj, ne_eq, Set.mem_insert_iff,
      SimpleGraph.mem_neighborSet, e.map_adj_iff, e.injective.eq_iff]

/-- Single-vertex deletion $G \setminus v$, defined as `G.induce {u : V | u ≠ v}`. -/
def deleteVertex (G : SimpleGraph V) (v : V) : SimpleGraph {u : V // u ≠ v} :=
  G.induce {u : V | u ≠ v}

theorem deleteVertex_def (G : SimpleGraph V) (v : V) :
    deleteVertex G v = G.induce {u : V | u ≠ v} := by rfl

@[simp, grind =] theorem deleteVertex_adj {G : SimpleGraph V} {v : V} {u w : {x : V // x ≠ v}} :
    (deleteVertex G v).Adj u w ↔ G.Adj u.1 w.1 := by rfl

/-- Decidability of adjacency in `deleteVertex G v`. -/
instance instDecidableRelDeleteVertexAdj (G : SimpleGraph V) (v : V) [DecidableRel G.Adj] :
    DecidableRel (deleteVertex G v).Adj := fun _ _ ↦ decidable_of_iff' _ deleteVertex_adj

theorem deleteVertex_mono {G H : SimpleGraph V} (h : G ≤ H) (v : V) :
    deleteVertex G v ≤ deleteVertex H v :=
  fun _ _ hadj ↦ by rw [deleteVertex_adj] at hadj ⊢; exact h hadj

/-- Subset deletion $G \setminus T$, defined as `G.induce Tᶜ`. -/
def deleteVertices (G : SimpleGraph V) (T : Set V) : SimpleGraph {u : V // u ∉ T} := G.induce Tᶜ

theorem deleteVertices_def (G : SimpleGraph V) (T : Set V) :
    deleteVertices G T = G.induce Tᶜ := by rfl

@[simp, grind =] theorem deleteVertices_adj {G : SimpleGraph V} {T : Set V}
    {u w : {x : V // x ∉ T}} : (deleteVertices G T).Adj u w ↔ G.Adj u.1 w.1 := by rfl

/-- Decidability of adjacency in `deleteVertices G T`. -/
instance instDecidableRelDeleteVerticesAdj (G : SimpleGraph V) (T : Set V) [DecidableRel G.Adj] :
    DecidableRel (deleteVertices G T).Adj := fun _ _ ↦ decidable_of_iff' _ deleteVertices_adj

theorem deleteVertices_mono {G H : SimpleGraph V} (h : G ≤ H) (T : Set V) :
    deleteVertices G T ≤ deleteVertices H T :=
  fun _ _ hadj ↦ by rw [deleteVertices_adj] at hadj ⊢; exact h hadj

/-- Deleting a vertex `w ≠ v` commutes with clique completion at `v`. -/
theorem deleteVertex_cliqueCompletion_of_ne {G : SimpleGraph V} {v w : V} (hvw : v ≠ w) :
    deleteVertex (cliqueCompletion G v) w = cliqueCompletion (deleteVertex G w) ⟨v, hvw⟩ := by
  ext x y; simp [Subtype.ext_iff]

/-- Deleting a vertex subset `T` avoiding `v` commutes with clique completion at `v`. -/
theorem deleteVertices_cliqueCompletion_of_notMem {G : SimpleGraph V} {v : V} {T : Set V}
    (hv : v ∉ T) :
    deleteVertices (cliqueCompletion G v) T = cliqueCompletion (deleteVertices G T) ⟨v, hv⟩ := by
  ext x y; simp [Subtype.ext_iff]

/-- Canonical graph isomorphism `deleteVertices G ∅ ≃g G`. -/
def deleteVerticesEmptyIso (G : SimpleGraph V) : deleteVertices G ∅ ≃g G :=
  ⟨⟨Subtype.val, fun v ↦ ⟨v, Set.notMem_empty v⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩, by simp⟩

/-- Canonical graph isomorphism `deleteVertices G {v} ≃g deleteVertex G v`. -/
def deleteVerticesSingletonIso (G : SimpleGraph V) (v : V) :
    deleteVertices G {v} ≃g deleteVertex G v :=
  ⟨⟨fun u ↦ ⟨u.1, fun h ↦ u.2 (Set.mem_singleton_iff.mpr h)⟩,
    fun u ↦ ⟨u.1, fun h ↦ u.2 (Set.mem_singleton_iff.mp h)⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩,
    by simp⟩

/-- Canonical graph isomorphism identifying `(G \ (T \ {v})) \ v` with `G \ T` when `v ∈ T`. -/
def deleteVertexDeleteVerticesDiffIso (G : SimpleGraph V) {T : Set V} {v : V} (hv : v ∈ T) :
    deleteVertex (deleteVertices G (T \ {v})) ⟨v, by simp⟩ ≃g deleteVertices G T :=
  ⟨⟨fun u ↦ ⟨u.1.1, fun hT ↦ u.1.2 ⟨hT, fun hEq ↦ u.2 (Subtype.ext hEq)⟩⟩,
    fun u ↦ ⟨⟨u.1, fun h ↦ u.2 h.1⟩, fun hEq ↦ u.2 (congrArg Subtype.val hEq ▸ hv)⟩,
    fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩, by simp⟩

/-- A graph isomorphism `e : G ≃g G'` induces `deleteVertex G v ≃g deleteVertex G' (e v)`. -/
def deleteVertexIso {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G') (v : V) :
    deleteVertex G v ≃g deleteVertex G' (e v) :=
  ⟨⟨fun u ↦ ⟨e u.1, e.injective.ne u.2⟩,
    fun u ↦ ⟨e.symm u.1, fun h ↦ u.2 (by simpa using congrArg e h)⟩,
    fun u ↦ Subtype.ext (e.symm_apply_apply u.1), fun u ↦ Subtype.ext (e.apply_symm_apply u.1)⟩,
    by simp [e.map_rel_iff]⟩

/-- A graph isomorphism `e : G ≃g G'` induces `deleteVertices G T ≃g deleteVertices G' (e '' T)`.
-/
def deleteVerticesIso {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G') (T : Set V) :
    deleteVertices G T ≃g deleteVertices G' (e '' T) :=
  ⟨⟨fun u ↦ ⟨e u.1, fun ⟨_, hw, hwe⟩ ↦ u.2 (e.injective hwe ▸ hw)⟩,
    fun u ↦ ⟨e.symm u.1, fun hT ↦ u.2 ⟨e.symm u.1, hT, e.apply_symm_apply u.1⟩⟩,
    fun u ↦ Subtype.ext (e.symm_apply_apply u.1), fun u ↦ Subtype.ext (e.apply_symm_apply u.1)⟩,
    by simp [e.map_rel_iff]⟩
end CliquesAndDeletion

/-! ### Connected components, cut vertices, cut sets, and free clique degree -/

section ConnectivityAndCutSets

variable {V V' W W₁ W₂ : Type*}

/-- Number of connected components of a simple graph `H` on a finite vertex type `W`. -/
noncomputable def numComponents [Fintype W] (H : SimpleGraph W) : ℕ :=
  let := Fintype.ofFinite H.ConnectedComponent
  Fintype.card H.ConnectedComponent

theorem numComponents_def [Fintype W] (H : SimpleGraph W) :
    numComponents H =
      (let := Fintype.ofFinite H.ConnectedComponent; Fintype.card H.ConnectedComponent) := by rfl

private theorem numComponents_congr_fintype (i₁ i₂ : Fintype W) (H : SimpleGraph W) :
    @numComponents W i₁ H = @numComponents W i₂ H := by
  cases Subsingleton.elim i₁ i₂; rfl

theorem numComponents_eq_nat_card [Fintype W] (H : SimpleGraph W) :
    numComponents H = Nat.card H.ConnectedComponent := by
  rw [numComponents_def]
  let := Fintype.ofFinite H.ConnectedComponent
  exact Nat.card_eq_fintype_card.symm

theorem numComponents_eq_fintype_card [Fintype W] (H : SimpleGraph W)
    [Fintype H.ConnectedComponent] :
    numComponents H = Fintype.card H.ConnectedComponent := by
  rw [numComponents_eq_nat_card, Nat.card_eq_fintype_card]

@[simp]
theorem numComponents_of_isEmpty [Fintype W] [IsEmpty W] (H : SimpleGraph W) :
    numComponents H = 0 := by
  let := Fintype.ofFinite H.ConnectedComponent
  rw [numComponents_eq_fintype_card]
  exact Fintype.card_eq_zero

@[simp]
theorem numComponents_eq_one_iff_connected [Fintype W] (H : SimpleGraph W) :
    numComponents H = 1 ↔ H.Connected := by
  rw [numComponents_eq_nat_card, SimpleGraph.card_connectedComponent_eq_one_iff]

private def sumConnectedComponentEquiv (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) :
    (H₁ ⊕g H₂).ConnectedComponent ≃ H₁.ConnectedComponent ⊕ H₂.ConnectedComponent where
  toFun := Quot.lift
    (fun | .inl u => .inl (H₁.connectedComponentMk u) | .inr w => .inr (H₂.connectedComponentMk w))
    (fun u w hr ↦ by
      obtain ⟨p⟩ := hr
      induction p with
      | nil => rfl
      | @cons a b _ hadj _ ih =>
        cases a <;> cases b
        · exact (congrArg Sum.inl (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
            (SimpleGraph.sum_adj_inl.mp hadj))).trans ih
        · exact (SimpleGraph.not_adj_sum_inl_inr _ _ hadj).elim
        · exact (SimpleGraph.not_adj_sum_inl_inr _ _ hadj.symm).elim
        · exact (congrArg Sum.inr (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
            (SimpleGraph.sum_adj_inr.mp hadj))).trans ih)
  invFun := Sum.elim
    (SimpleGraph.ConnectedComponent.map SimpleGraph.Embedding.sumInl.toHom)
    (SimpleGraph.ConnectedComponent.map SimpleGraph.Embedding.sumInr.toHom)
  left_inv c := c.ind fun x ↦ by cases x <;> rfl
  right_inv s := by rcases s with c | c <;> exact c.ind fun _ ↦ rfl

@[simp] theorem numComponents_sum [Fintype W₁] [Fintype W₂]
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) :
    numComponents (H₁ ⊕g H₂) = numComponents H₁ + numComponents H₂ := by
  rw [numComponents_eq_nat_card, numComponents_eq_nat_card, numComponents_eq_nat_card,
    Nat.card_congr (sumConnectedComponentEquiv H₁ H₂), Nat.card_sum]

@[simp] theorem numComponents_bot [Fintype W] :
    numComponents (⊥ : SimpleGraph W) = Fintype.card W := by
  rw [numComponents_eq_nat_card]
  let heq : (⊥ : SimpleGraph W).ConnectedComponent ≃ W :=
    ⟨Quot.lift id fun _ _ hr ↦ SimpleGraph.reachable_bot.mp hr,
      (⊥ : SimpleGraph W).connectedComponentMk, fun c ↦ c.ind fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card]

@[simp] theorem numComponents_top [Fintype W] [Nonempty W] :
    numComponents (⊤ : SimpleGraph W) = 1 :=
  (numComponents_eq_one_iff_connected _).mpr SimpleGraph.connected_top

/-- Invariance of `numComponents` under a graph isomorphism `e : H₁ ≃g H₂`. -/
theorem numComponents_iso [Fintype W₁] [Fintype W₂] {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) : numComponents H₁ = numComponents H₂ := by
  rw [numComponents_eq_nat_card, numComponents_eq_nat_card]
  exact Nat.card_congr e.connectedComponentEquiv

/-- The number $c_G(T)$ of connected components of `deleteVertices G T`. -/
noncomputable def compCount (G : SimpleGraph V) [Fintype V] (T : Set V) : ℕ :=
  let := Classical.decPred (· ∈ T)
  numComponents (deleteVertices G T)

theorem compCount_def (G : SimpleGraph V) [Fintype V] (T : Set V) :
    compCount G T =
      (let := Classical.decPred (· ∈ T); numComponents (deleteVertices G T)) := by rfl

theorem compCount_eq_numComponents (G : SimpleGraph V) [Fintype V] (T : Set V)
    [Fintype {u : V // u ∉ T}] :
    compCount G T = numComponents (deleteVertices G T) := by
  rw [compCount_def]; exact numComponents_congr_fintype _ _ _

@[simp] theorem compCount_empty (G : SimpleGraph V) [Fintype V] :
    compCount G ∅ = numComponents G := by
  classical rw [compCount_eq_numComponents]; exact numComponents_iso (deleteVerticesEmptyIso G)

@[simp] theorem compCount_univ (G : SimpleGraph V) [Fintype V] : compCount G Set.univ = 0 := by
  classical
  rw [compCount_eq_numComponents]
  have : IsEmpty {u : V // u ∉ (Set.univ : Set V)} := ⟨fun u ↦ u.2 trivial⟩
  exact numComponents_of_isEmpty _

/-- Invariance of `compCount` under a graph isomorphism `e : G ≃g G'`. -/
theorem compCount_iso [Fintype V] [Fintype V'] {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') (T : Set V) : compCount G' (e '' T) = compCount G T := by
  classical
  rw [compCount_eq_numComponents, compCount_eq_numComponents]
  exact (numComponents_iso (deleteVerticesIso e T)).symm

/-- A vertex `v` is a *cut vertex* in `G` if `numComponents G < numComponents (deleteVertex G v)`.
-/
def IsCutVertexIn (G : SimpleGraph V) [Fintype V] (v : V) : Prop :=
  let := Classical.decEq V
  numComponents G < numComponents (deleteVertex G v)

theorem isCutVertexIn_def (G : SimpleGraph V) [Fintype V] (v : V) :
    IsCutVertexIn G v =
      (let := Classical.decEq V; numComponents G < numComponents (deleteVertex G v)) := by rfl

@[grind =] theorem isCutVertexIn_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V} {v : V} :
    IsCutVertexIn G v ↔ numComponents G < numComponents (deleteVertex G v) := by
  rw [isCutVertexIn_def]
  exact iff_of_eq (congrArg (numComponents G < ·)
    (numComponents_congr_fintype _ _ (deleteVertex G v)))

theorem isCutVertexIn_iff_compCount [Fintype V] {G : SimpleGraph V} {v : V} :
    IsCutVertexIn G v ↔ compCount G ∅ < compCount G {v} := by
  classical
  rw [isCutVertexIn_iff, compCount_empty, compCount_eq_numComponents,
    numComponents_iso (deleteVerticesSingletonIso G v)]

theorem isCutVertexIn_iso [Fintype V] [Fintype V'] {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') (v : V) : IsCutVertexIn G' (e v) ↔ IsCutVertexIn G v := by
  classical
  rw [isCutVertexIn_iff, isCutVertexIn_iff, numComponents_iso e,
    numComponents_iso (deleteVertexIso e v)]

/-- A vertex subset `T : Set V` is a *cut set* in `G` if `compCount G (T \ {v}) < compCount G T`
for every `v ∈ T`. -/
def IsCutSet (G : SimpleGraph V) [Fintype V] (T : Set V) : Prop :=
  ∀ v ∈ T, compCount G (T \ {v}) < compCount G T

theorem isCutSet_def (G : SimpleGraph V) [Fintype V] (T : Set V) :
    IsCutSet G T = (∀ v ∈ T, compCount G (T \ {v}) < compCount G T) := by rfl

@[grind =] theorem isCutSet_iff [Fintype V] {G : SimpleGraph V} {T : Set V} :
    IsCutSet G T ↔ ∀ v ∈ T, compCount G (T \ {v}) < compCount G T := Iff.rfl

/-- `T` is a cut set of `G` iff every `v ∈ T` is a cut vertex of `deleteVertices G (T \ {v})`. -/
theorem isCutSet_iff_forall_isCutVertexIn [Fintype V] {G : SimpleGraph V} {T : Set V} :
    IsCutSet G T ↔ ∀ (v : V) (_ : v ∈ T),
      let := Classical.decPred (· ∈ T \ {v})
      IsCutVertexIn (deleteVertices G (T \ {v})) ⟨v, by simp⟩ := by
  refine ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
  · let _ := Classical.decPred (· ∈ T \ {v})
    let _ := Classical.decPred (· ∈ T)
    let _ := Classical.decEq {u : V // u ∉ T \ {v}}
    have hlt := h v hv
    rw [compCount_eq_numComponents, compCount_eq_numComponents] at hlt
    rwa [isCutVertexIn_iff, numComponents_iso (deleteVertexDeleteVerticesDiffIso G hv)]
  · let _ := Classical.decPred (· ∈ T \ {v})
    let _ := Classical.decPred (· ∈ T)
    let _ := Classical.decEq {u : V // u ∉ T \ {v}}
    have hlt := h v hv
    rw [isCutVertexIn_iff, numComponents_iso (deleteVertexDeleteVerticesDiffIso G hv)] at hlt
    rwa [compCount_eq_numComponents, compCount_eq_numComponents]

@[simp] theorem isCutSet_empty (G : SimpleGraph V) [Fintype V] : IsCutSet G (∅ : Set V) :=
  fun _ hv ↦ hv.elim

theorem not_isCutSet_univ (G : SimpleGraph V) [Fintype V] [Nonempty V] :
    ¬ IsCutSet G Set.univ := by
  obtain ⟨v⟩ := ‹Nonempty V›
  intro h; have hlt := h v trivial; rw [compCount_univ] at hlt; exact Nat.not_lt_zero _ hlt

/-- Invariance of `IsCutSet` under a graph isomorphism `e : G ≃g G'`. -/
theorem isCutSet_iso [Fintype V] [Fintype V'] {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') (T : Set V) : IsCutSet G' (e '' T) ↔ IsCutSet G T := by
  have himg : ∀ v : V, (e '' T) \ {e v} = e '' (T \ {v}) := fun v ↦ by
    ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, hx, rfl⟩, hne⟩
      exact ⟨x, ⟨hx, fun hxv ↦ hne (congrArg e hxv)⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxv⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, fun hEq ↦ hxv (e.injective hEq)⟩
  rw [isCutSet_iff, isCutSet_iff]
  refine ⟨fun h v hv ↦ ?_, ?_⟩
  · have hlt := h (e v) ⟨v, hv, rfl⟩
    rwa [himg v, compCount_iso e, compCount_iso e] at hlt
  · rintro h _ ⟨v, hv, rfl⟩
    rw [himg v, compCount_iso e, compCount_iso e]
    exact h v hv

/-- The finite collection $\mathscr{C}(G)$ of all cut sets of a finite simple graph `G`. -/
noncomputable def cutSets (G : SimpleGraph V) [Fintype V] : Finset (Finset V) :=
  have := Classical.decPred fun T : Finset V ↦ IsCutSet G (T : Set V)
  Finset.univ.filter fun T : Finset V ↦ IsCutSet G (T : Set V)

theorem cutSets_def (G : SimpleGraph V) [Fintype V] :
    cutSets G =
      (have := Classical.decPred fun T : Finset V ↦ IsCutSet G (T : Set V)
       Finset.univ.filter fun T : Finset V ↦ IsCutSet G (T : Set V)) := by rfl

@[simp, grind =]
theorem mem_cutSets_iff [Fintype V] {G : SimpleGraph V} {T : Finset V} :
    T ∈ cutSets G ↔ IsCutSet G (T : Set V) := by
  simp [cutSets]

theorem empty_mem_cutSets (G : SimpleGraph V) [Fintype V] : ∅ ∈ cutSets G := by simp

/-- On a nonempty finite vertex type, `Finset.univ` is never in `cutSets G`. -/
theorem univ_notMem_cutSets (G : SimpleGraph V) [Fintype V] [Nonempty V] :
    Finset.univ ∉ cutSets G := by
  rw [mem_cutSets_iff, Finset.coe_univ]
  exact not_isCutSet_univ G

theorem mem_cutSets_map_iso [Fintype V] [Fintype V'] {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') (T : Finset V) :
    T.map e.toEquiv.toEmbedding ∈ cutSets G' ↔ T ∈ cutSets G := by
  rw [mem_cutSets_iff, mem_cutSets_iff, Finset.coe_map, Equiv.coe_toEmbedding]
  exact isCutSet_iso e T

/-- A maximal clique `C` containing `v` is a *free clique* of `v` in `G` if either
`C = Finset.univ` or every vertex of `C` other than `v` is a free vertex of `G`. -/
def IsFreeClique (G : SimpleGraph V) [Fintype V] (v : V) (C : Finset V) : Prop :=
  C ∈ maximalCliques G ∧ v ∈ C ∧ (C = Finset.univ ∨ ∀ u ∈ C, u ≠ v → IsFreeVertex G u)

theorem isFreeClique_def (G : SimpleGraph V) [Fintype V] (v : V) (C : Finset V) :
    IsFreeClique G v C =
      (C ∈ maximalCliques G ∧ v ∈ C ∧ (C = Finset.univ ∨ ∀ u ∈ C, u ≠ v → IsFreeVertex G u)) := by
  rfl

@[grind =]
theorem isFreeClique_iff [Fintype V] {G : SimpleGraph V} {v : V} {C : Finset V} :
    IsFreeClique G v C ↔
      C ∈ maximalCliques G ∧ v ∈ C ∧ (C = Finset.univ ∨ ∀ u ∈ C, u ≠ v → IsFreeVertex G u) :=
  Iff.rfl

theorem isFreeClique_iso [Fintype V] [Fintype V'] {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') (v : V) (C : Finset V) :
    IsFreeClique G' (e v) (C.map e.toEquiv.toEmbedding) ↔ IsFreeClique G v C := by
  have hmem_map : ∀ x : V, e x ∈ C.map e.toEquiv.toEmbedding ↔ x ∈ C := fun x ↦
    ⟨fun hx ↦ by rcases Finset.mem_map.mp hx with ⟨z, hz, hzx⟩; exact e.injective hzx ▸ hz,
     fun hx ↦ Finset.mem_map_of_mem _ hx⟩
  have huniv : C.map e.toEquiv.toEmbedding = Finset.univ ↔ C = Finset.univ := by
    refine ⟨fun h ↦ Finset.eq_univ_iff_forall.mpr fun x ↦ (hmem_map x).mp (h ▸ Finset.mem_univ _),
      fun h ↦ Finset.eq_univ_iff_forall.mpr fun y ↦ ?_⟩
    exact Finset.mem_map.mpr ⟨e.symm y, h ▸ Finset.mem_univ _, e.apply_symm_apply y⟩
  rw [isFreeClique_iff, isFreeClique_iff, mem_maximalCliques_map_iso e, huniv]
  refine and_congr_right fun _ ↦ and_congr (hmem_map v) (or_congr_right ?_)
  refine ⟨fun h u hu huv ↦ (isFreeVertex_iso e u).mp
    (h (e u) (Finset.mem_map_of_mem _ hu) (e.injective.ne huv)), fun h w hw hwe ↦ ?_⟩
  rcases Finset.mem_map.mp hw with ⟨u, hu, rfl⟩
  exact (isFreeVertex_iso e u).mpr (h u hu (ne_of_apply_ne e hwe))

/-- The *free clique degree* $\mathrm{fcdeg}_G(v)$ of a vertex `v` in a finite simple graph `G`,
equal to the number of free cliques of `v`. -/
noncomputable def fcdeg (G : SimpleGraph V) [Fintype V] (v : V) : ℕ :=
  have := Classical.decPred (IsFreeClique G v)
  ((maximalCliques G).filter (IsFreeClique G v)).card

theorem fcdeg_def (G : SimpleGraph V) [Fintype V] (v : V) :
    fcdeg G v =
      (have := Classical.decPred (IsFreeClique G v)
       ((maximalCliques G).filter (IsFreeClique G v)).card) := by rfl

/-- The free clique degree `fcdeg G v` never exceeds `cdeg G v`. -/
theorem fcdeg_le_cdeg (G : SimpleGraph V) [Fintype V] (v : V) : fcdeg G v ≤ cdeg G v := by
  classical
  rw [fcdeg_def, cdeg_eq_card_filter]
  refine Finset.card_le_card fun C hC ↦ ?_
  obtain ⟨hCm, hfc⟩ := (@Finset.mem_filter _ (IsFreeClique G v) (Classical.decPred _) _ _).mp hC
  exact Finset.mem_filter.mpr ⟨hCm, hfc.2.1⟩

/-- Invariance of `fcdeg` under a graph isomorphism `e : G ≃g G'`. -/
theorem fcdeg_iso [Fintype V] [Fintype V'] {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') (v : V) : fcdeg G' (e v) = fcdeg G v := by
  rw [fcdeg_def, fcdeg_def]
  refine Finset.card_bij (fun C _ ↦ C.map e.symm.toEquiv.toEmbedding) ?_ ?_ ?_
  · intro C hC
    obtain ⟨hCm, hfc⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hC
    refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨(mem_maximalCliques_map_iso e.symm C).mpr hCm, ?_⟩
    have hfc' := (isFreeClique_iso e.symm (e v) C).mpr hfc
    simpa using hfc'
  · intro _ _ _ _ hEq
    exact Finset.map_injective e.symm.toEquiv.toEmbedding hEq
  · intro D hD
    obtain ⟨hDm, hfc⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hD
    refine ⟨D.map e.toEquiv.toEmbedding, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨(mem_maximalCliques_map_iso e D).mpr hDm, (isFreeClique_iso e v D).mpr hfc⟩, ?_⟩
    rw [Finset.map_map]
    convert Finset.map_refl (s := D)
    ext y
    exact e.symm_apply_apply y

end ConnectivityAndCutSets

/-! ### Special graph constructions and concrete benchmark graphs -/

section SpecialGraphs

/-- The *partial join* of `H : SimpleGraph V` and `H' : SimpleGraph W` along `S : Set W`, joining
every vertex of `V` to every vertex of `S ⊆ W` while preserving the edges of `H` and `H'`. -/
def partialJoin {V W : Type*} (H : SimpleGraph V) (H' : SimpleGraph W) (S : Set W) :
    SimpleGraph (V ⊕ W) where
  Adj
    | .inl u, .inl v => H.Adj u v
    | .inr u, .inr v => H'.Adj u v
    | .inl _, .inr w | .inr w, .inl _ => w ∈ S
  symm.symm
    | .inl _, .inl _ => H.adj_symm
    | .inr _, .inr _ => H'.adj_symm
    | .inl _, .inr _ | .inr _, .inl _ => id
  loopless.irrefl
    | .inl u => H.loopless.irrefl u
    | .inr w => H'.loopless.irrefl w

theorem partialJoin_def {V W : Type*} (H : SimpleGraph V) (H' : SimpleGraph W) (S : Set W) :
    (partialJoin H H' S).Adj = fun x y ↦ match x, y with
      | .inl u, .inl v => H.Adj u v
      | .inr u, .inr v => H'.Adj u v
      | .inl _, .inr w | .inr w, .inl _ => w ∈ S := by rfl

@[simp, grind =] theorem partialJoin_adj_inl {V W : Type*} {H : SimpleGraph V} {H' : SimpleGraph W}
    {S : Set W} {u v : V} : (partialJoin H H' S).Adj (.inl u) (.inl v) ↔ H.Adj u v := by rfl
@[simp, grind =] theorem partialJoin_adj_inr {V W : Type*} {H : SimpleGraph V} {H' : SimpleGraph W}
    {S : Set W} {u v : W} : (partialJoin H H' S).Adj (.inr u) (.inr v) ↔ H'.Adj u v := by rfl
@[simp, grind =] theorem partialJoin_adj_inl_inr {V W : Type*} {H : SimpleGraph V}
    {H' : SimpleGraph W} {S : Set W} {u : V} {w : W} :
    (partialJoin H H' S).Adj (.inl u) (.inr w) ↔ w ∈ S := by rfl
@[simp, grind =] theorem partialJoin_adj_inr_inl {V W : Type*} {H : SimpleGraph V}
    {H' : SimpleGraph W} {S : Set W} {w : W} {u : V} :
    (partialJoin H H' S).Adj (.inr w) (.inl u) ↔ w ∈ S := by rfl

/-- Decidability of adjacency in `partialJoin H H' S`. -/
instance instDecidableRelPartialJoinAdj {V W : Type*} (H : SimpleGraph V) (H' : SimpleGraph W)
    (S : Set W) [DecidableRel H.Adj] [DecidableRel H'.Adj] [DecidablePred (· ∈ S)] :
    DecidableRel (partialJoin H H' S).Adj
  | .inl _, .inl _ => decidable_of_iff' _ partialJoin_adj_inl
  | .inr _, .inr _ => decidable_of_iff' _ partialJoin_adj_inr
  | .inl _, .inr _ => decidable_of_iff' _ partialJoin_adj_inl_inr
  | .inr _, .inl _ => decidable_of_iff' _ partialJoin_adj_inr_inl

@[simp] theorem partialJoin_empty {V W : Type*} (H : SimpleGraph V) (H' : SimpleGraph W) :
    partialJoin H H' ∅ = H ⊕g H' := by ext x y; cases x <;> cases y <;> simp

@[simp] theorem partialJoin_univ {V W : Type*} (H : SimpleGraph V) (H' : SimpleGraph W) :
    partialJoin H H' Set.univ = H.join H' := by ext x y; cases x <;> cases y <;> simp

/-- The partial join $H(*)^r K_q$ of `H` with the first `r` vertices of `⊤ : SimpleGraph (Fin q)`.
-/
def partialJoinComplete {V : Type*} (H : SimpleGraph V) (q r : ℕ) : SimpleGraph (V ⊕ Fin q) :=
  partialJoin H (⊤ : SimpleGraph (Fin q)) {j : Fin q | j.1 < r}

theorem partialJoinComplete_def {V : Type*} (H : SimpleGraph V) (q r : ℕ) :
    partialJoinComplete H q r =
      partialJoin H (⊤ : SimpleGraph (Fin q)) {j : Fin q | j.1 < r} := by rfl

/-- When `r = q`, `partialJoinComplete H q q` coincides with `H.join ⊤`. -/
@[simp] theorem partialJoinComplete_self {V : Type*} (H : SimpleGraph V) (q : ℕ) :
    partialJoinComplete H q q = H.join (⊤ : SimpleGraph (Fin q)) := by
  rw [partialJoinComplete_def, show {j : Fin q | j.1 < q} = Set.univ from
    Set.eq_univ_of_forall fun j ↦ j.2, partialJoin_univ]

@[simp] theorem partialJoinComplete_zero {V : Type*} (H : SimpleGraph V) (q : ℕ) :
    partialJoinComplete H q 0 = H ⊕g (⊤ : SimpleGraph (Fin q)) := by
  rw [partialJoinComplete_def, show {j : Fin q | j.1 < 0} = ∅ by ext; simp, partialJoin_empty]

/-- The *edgeless graph* $K_q^c$ on `Fin q` isolated vertices. -/
def edgelessGraph (q : ℕ) : SimpleGraph (Fin q) := ⊥

theorem edgelessGraph_def (q : ℕ) : edgelessGraph q = (⊥ : SimpleGraph (Fin q)) := by rfl

@[simp] theorem not_edgelessGraph_adj {q : ℕ} (u v : Fin q) : ¬ (edgelessGraph q).Adj u v := by
  rw [edgelessGraph_def]; simp

/-- The *doubly whiskered graph* $W^2(G)$ on `V ⊕ (V × Fin 2)`, attaching two leaf whiskers
`.inr (v, 0)` and `.inr (v, 1)` to each vertex `.inl v` of `G`. -/
def doublyWhiskered {V : Type*} (G : SimpleGraph V) : SimpleGraph (V ⊕ (V × Fin 2)) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inl v, .inr wk | .inr wk, .inl v => wk.1 = v
    | .inr _, .inr _ => False
  symm.symm
    | .inl _, .inl _ => G.adj_symm
    | .inl _, .inr _ | .inr _, .inl _ | .inr _, .inr _ => id
  loopless.irrefl
    | .inl u => G.loopless.irrefl u
    | .inr _ => id

theorem doublyWhiskered_def {V : Type*} (G : SimpleGraph V) :
    (doublyWhiskered G).Adj = fun x y ↦ match x, y with
      | .inl u, .inl v => G.Adj u v
      | .inl v, .inr wk | .inr wk, .inl v => wk.1 = v
      | .inr _, .inr _ => False := by rfl

@[simp, grind =] theorem doublyWhiskered_adj_inl {V : Type*} {G : SimpleGraph V} {u v : V} :
    (doublyWhiskered G).Adj (.inl u) (.inl v) ↔ G.Adj u v := by rfl
@[simp] theorem doublyWhiskered_adj_inr {V : Type*} {G : SimpleGraph V} {x y : V × Fin 2} :
    ¬ (doublyWhiskered G).Adj (.inr x) (.inr y) := by change ¬ False; simp
@[simp, grind =] theorem doublyWhiskered_adj_inl_inr {V : Type*} {G : SimpleGraph V} {v : V}
    {wk : V × Fin 2} : (doublyWhiskered G).Adj (.inl v) (.inr wk) ↔ wk.1 = v := by rfl
@[simp, grind =] theorem doublyWhiskered_adj_inr_inl {V : Type*} {G : SimpleGraph V}
    {wk : V × Fin 2} {v : V} : (doublyWhiskered G).Adj (.inr wk) (.inl v) ↔ wk.1 = v := by rfl

/-- Decidability of adjacency in `doublyWhiskered G`. -/
instance instDecidableRelDoublyWhiskeredAdj {V : Type*} (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] : DecidableRel (doublyWhiskered G).Adj
  | .inl _, .inl _ => decidable_of_iff' _ doublyWhiskered_adj_inl
  | .inl _, .inr _ => decidable_of_iff' _ doublyWhiskered_adj_inl_inr
  | .inr _, .inl _ => decidable_of_iff' _ doublyWhiskered_adj_inr_inl
  | .inr _, .inr _ => isFalse doublyWhiskered_adj_inr

/-- The disjoint union $\bigsqcup_{i=1}^r P_{n_i}$ of `r` path graphs on `Σ i : Fin r, Fin (n i)`.
-/
def disjointPaths {r : ℕ} (n : Fin r → ℕ) : SimpleGraph (Σ i : Fin r, Fin (n i)) where
  Adj x y := ∃ h : x.1 = y.1, (SimpleGraph.pathGraph (n x.1)).Adj x.2 (h ▸ y.2)
  symm.symm x y := by
    rintro ⟨h, hadj⟩; cases x; cases y; cases h; exact ⟨rfl, hadj.symm⟩
  loopless.irrefl x := by
    rintro ⟨h, hadj⟩; rw [Subsingleton.elim h rfl] at hadj
    exact (SimpleGraph.pathGraph (n x.1)).loopless.irrefl x.2 hadj

theorem disjointPaths_def {r : ℕ} (n : Fin r → ℕ) :
    (disjointPaths n).Adj = fun x y ↦
      ∃ h : x.1 = y.1, (SimpleGraph.pathGraph (n x.1)).Adj x.2 (h ▸ y.2) := by rfl

@[simp, grind =] theorem disjointPaths_adj_mk {r : ℕ} {n : Fin r → ℕ} {i : Fin r}
    {a b : Fin (n i)} :
    (disjointPaths n).Adj ⟨i, a⟩ ⟨i, b⟩ ↔ (SimpleGraph.pathGraph (n i)).Adj a b := by
  simp [disjointPaths]

@[simp] theorem not_disjointPaths_adj_of_ne {r : ℕ} {n : Fin r → ℕ} {x y : Σ i : Fin r, Fin (n i)}
    (h : x.1 ≠ y.1) : ¬ (disjointPaths n).Adj x y := fun ⟨heq, _⟩ ↦ h heq

theorem disjointPaths_adj_iff_val {r : ℕ} {n : Fin r → ℕ} {x y : Σ i : Fin r, Fin (n i)} :
    (disjointPaths n).Adj x y ↔
      x.1 = y.1 ∧ (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val) := by
  cases x with | mk i a =>
  cases y with | mk j b =>
  by_cases hij : i = j
  · subst hij; simp [SimpleGraph.pathGraph_adj]
  · simp [hij]

/-- Decidability of adjacency in `disjointPaths n`. -/
instance instDecidableRelDisjointPathsAdj {r : ℕ} (n : Fin r → ℕ) :
    DecidableRel (disjointPaths n).Adj :=
  fun _ _ ↦ decidable_of_iff' _ disjointPaths_adj_iff_val

/-- The *multifan graph* $M_{n_1, \ldots, n_r} = \{v\} * (\bigsqcup_{i=1}^r P_{n_i})$, defined as
`(⊤ : SimpleGraph Unit).join (disjointPaths n)`. -/
def multifan {r : ℕ} (n : Fin r → ℕ) : SimpleGraph (Unit ⊕ (Σ i : Fin r, Fin (n i))) :=
  (⊤ : SimpleGraph Unit).join (disjointPaths n)

theorem multifan_def {r : ℕ} (n : Fin r → ℕ) :
    multifan n = (⊤ : SimpleGraph Unit).join (disjointPaths n) := by rfl

@[simp, grind =] theorem multifan_adj_inr {r : ℕ} {n : Fin r → ℕ} {x y : Σ i : Fin r, Fin (n i)} :
    (multifan n).Adj (.inr x) (.inr y) ↔ (disjointPaths n).Adj x y := by rfl
@[simp, grind .] theorem multifan_adj_inl_inr {r : ℕ} {n : Fin r → ℕ} (u : Unit)
    (x : Σ i : Fin r, Fin (n i)) : (multifan n).Adj (.inl u) (.inr x) := by
  rw [multifan_def]; exact SimpleGraph.join_adj_inl_inr ..
@[simp, grind .] theorem multifan_adj_inr_inl {r : ℕ} {n : Fin r → ℕ}
    (x : Σ i : Fin r, Fin (n i)) (u : Unit) : (multifan n).Adj (.inr x) (.inl u) := by
  rw [multifan_def]; exact SimpleGraph.join_adj_inr_inl ..

/-- The *wheel graph* $W_{n+1} = C_n * \{v\}$ on `Fin n ⊕ Unit`. -/
def wheelGraph (n : ℕ) : SimpleGraph (Fin n ⊕ Unit) :=
  (SimpleGraph.cycleGraph n).join (⊤ : SimpleGraph Unit)

theorem wheelGraph_def (n : ℕ) :
    wheelGraph n = (SimpleGraph.cycleGraph n).join (⊤ : SimpleGraph Unit) := by rfl

@[simp, grind =] theorem wheelGraph_adj_inl {n : ℕ} {u v : Fin n} :
    (wheelGraph n).Adj (.inl u) (.inl v) ↔ (SimpleGraph.cycleGraph n).Adj u v := by rfl
@[simp, grind .] theorem wheelGraph_adj_inl_inr {n : ℕ} (u : Fin n) (v : Unit) :
    (wheelGraph n).Adj (.inl u) (.inr v) := by
  rw [wheelGraph_def]; exact SimpleGraph.join_adj_inl_inr ..
@[simp, grind .] theorem wheelGraph_adj_inr_inl {n : ℕ} (v : Unit) (u : Fin n) :
    (wheelGraph n).Adj (.inr v) (.inl u) := by
  rw [wheelGraph_def]; exact SimpleGraph.join_adj_inr_inl ..

/-- Left factor $H = K_3^c$ of the six-vertex join benchmark graph. -/
def figJoinLeft : SimpleGraph (Fin 3) := ⊥

theorem figJoinLeft_def : figJoinLeft = (⊥ : SimpleGraph (Fin 3)) := by rfl

/-- Right factor $H'$ on `Fin 3` with `0` isolated and sole edge `{1, 2}` in the six-vertex join
benchmark graph. -/
def figJoinRight : SimpleGraph (Fin 3) := SimpleGraph.edge 1 2

theorem figJoinRight_def : figJoinRight = SimpleGraph.edge (1 : Fin 3) 2 := by rfl

/-- The six-vertex complete join graph `figJoinLeft.join figJoinRight` on `Fin 3 ⊕ Fin 3`. -/
def figJoinGraph : SimpleGraph (Fin 3 ⊕ Fin 3) := figJoinLeft.join figJoinRight

theorem figJoinGraph_def : figJoinGraph = figJoinLeft.join figJoinRight := by rfl

/-- Left factor $H$ on `Fin 3` with `0` isolated and sole edge `{1, 2}` in the seven-vertex
partial-join benchmark graph. -/
def figPartialLeft : SimpleGraph (Fin 3) := SimpleGraph.edge 1 2

theorem figPartialLeft_def : figPartialLeft = SimpleGraph.edge (1 : Fin 3) 2 := by rfl

/-- The seven-vertex partial join graph `partialJoinComplete figPartialLeft 4 2` ($H(*)^2 K_4$). -/
def figPartialJoinGraph : SimpleGraph (Fin 3 ⊕ Fin 4) := partialJoinComplete figPartialLeft 4 2

theorem figPartialJoinGraph_def : figPartialJoinGraph = partialJoinComplete figPartialLeft 4 2 := by
  rfl

/-- The ten-vertex benchmark graph on `Fin 10` consisting of triangles `{0, 1, 2}` and `{0, 7, 8}`,
whisker `{0, 6}`, four-clique `{0, 3, 4, 5}`, and whisker `{4, 9}` (with hub `0` and secondary
internal vertex `4`). -/
def figVertexDeleteGraph : SimpleGraph (Fin 10) where
  Adj x y :=
    x ≠ y ∧
      ((x ∈ ({0, 1, 2} : Finset (Fin 10)) ∧ y ∈ ({0, 1, 2} : Finset (Fin 10))) ∨
       (x ∈ ({0, 7, 8} : Finset (Fin 10)) ∧ y ∈ ({0, 7, 8} : Finset (Fin 10))) ∨
       (x ∈ ({0, 6} : Finset (Fin 10)) ∧ y ∈ ({0, 6} : Finset (Fin 10))) ∨
       (x ∈ ({0, 3, 4, 5} : Finset (Fin 10)) ∧ y ∈ ({0, 3, 4, 5} : Finset (Fin 10))) ∨
       (x ∈ ({4, 9} : Finset (Fin 10)) ∧ y ∈ ({4, 9} : Finset (Fin 10))))
  symm.symm _ _ h := ⟨h.1.symm, by tauto⟩
  loopless.irrefl _ h := h.1 rfl

theorem figVertexDeleteGraph_adj {x y : Fin 10} :
    figVertexDeleteGraph.Adj x y ↔
      x ≠ y ∧
        ((x ∈ ({0, 1, 2} : Finset (Fin 10)) ∧ y ∈ ({0, 1, 2} : Finset (Fin 10))) ∨
         (x ∈ ({0, 7, 8} : Finset (Fin 10)) ∧ y ∈ ({0, 7, 8} : Finset (Fin 10))) ∨
         (x ∈ ({0, 6} : Finset (Fin 10)) ∧ y ∈ ({0, 6} : Finset (Fin 10))) ∨
         (x ∈ ({0, 3, 4, 5} : Finset (Fin 10)) ∧ y ∈ ({0, 3, 4, 5} : Finset (Fin 10))) ∨
         (x ∈ ({4, 9} : Finset (Fin 10)) ∧ y ∈ ({4, 9} : Finset (Fin 10)))) := by rfl

/-- Decidability of adjacency in `figVertexDeleteGraph`. -/
instance instDecidableRelFigVertexDeleteGraphAdj : DecidableRel figVertexDeleteGraph.Adj :=
  fun _ _ ↦ decidable_of_iff' _ figVertexDeleteGraph_adj

end SpecialGraphs

/-! ### Generalized binomial edge ideals, cut-set prime candidates, and graded invariants -/

section BinomialEdgeIdeals

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The generic $2$-minor $[i_1\ i_2 \mid u_1\ u_2] = X_{(i_1, u_1)} X_{(i_2, u_2)} -
X_{(i_1, u_2)} X_{(i_2, u_1)}$ in `MvPolynomial (U × V) K`. -/
noncomputable def minor2 (K : Type*) [CommRing K] {U V : Type*} (i₁ i₂ : U) (u₁ u₂ : V) :
    MvPolynomial (U × V) K :=
  MvPolynomial.X (i₁, u₁) * MvPolynomial.X (i₂, u₂) -
    MvPolynomial.X (i₁, u₂) * MvPolynomial.X (i₂, u₁)

theorem minor2_def (K : Type*) [CommRing K] {U V : Type*} (i₁ i₂ : U) (u₁ u₂ : V) :
    minor2 K i₁ i₂ u₁ u₂ =
      MvPolynomial.X (i₁, u₁) * MvPolynomial.X (i₂, u₂) -
        MvPolynomial.X (i₁, u₂) * MvPolynomial.X (i₂, u₁) := by rfl

/-- Swapping row indices negates `minor2`. -/
theorem minor2_swap_left (K : Type*) [CommRing K] {U V : Type*} (i₁ i₂ : U) (u₁ u₂ : V) :
    minor2 K i₂ i₁ u₁ u₂ = -minor2 K i₁ i₂ u₁ u₂ := by rw [minor2_def, minor2_def]; ring

/-- Swapping column indices negates `minor2`. -/
theorem minor2_swap_right (K : Type*) [CommRing K] {U V : Type*} (i₁ i₂ : U) (u₁ u₂ : V) :
    minor2 K i₁ i₂ u₂ u₁ = -minor2 K i₁ i₂ u₁ u₂ := by rw [minor2_def, minor2_def]; ring

theorem minor2_swap_both (K : Type*) [CommRing K] {U V : Type*} (i₁ i₂ : U) (u₁ u₂ : V) :
    minor2 K i₂ i₁ u₂ u₁ = minor2 K i₁ i₂ u₁ u₂ := by
  rw [minor2_swap_left, minor2_swap_right, neg_neg]

@[simp]
theorem minor2_self_left (K : Type*) [CommRing K] {U V : Type*} (i : U) (u₁ u₂ : V) :
    minor2 K i i u₁ u₂ = 0 := by rw [minor2_def]; ring

@[simp]
theorem minor2_self_right (K : Type*) [CommRing K] {U V : Type*} (i₁ i₂ : U) (u : V) :
    minor2 K i₁ i₂ u u = 0 := by rw [minor2_def]; ring

/-- Every $2$-minor `minor2 K i₁ i₂ u₁ u₂` is homogeneous of total degree `2`. -/
theorem isHomogeneous_minor2 (K : Type*) [CommRing K] {U V : Type*} (i₁ i₂ : U) (u₁ u₂ : V) :
    (minor2 K i₁ i₂ u₁ u₂).IsHomogeneous 2 := by
  rw [← MvPolynomial.mem_homogeneousSubmodule, minor2_def]
  exact Submodule.sub_mem _
    ((MvPolynomial.isHomogeneous_X K (i₁, u₁)).mul (MvPolynomial.isHomogeneous_X K (i₂, u₂)))
    ((MvPolynomial.isHomogeneous_X K (i₁, u₂)).mul (MvPolynomial.isHomogeneous_X K (i₂, u₁)))

@[simp]
theorem rename_minor2 (K : Type*) [CommRing K] {U U' V V' : Type*} (f : U → U') (g : V → V')
    (i₁ i₂ : U) (u₁ u₂ : V) :
    MvPolynomial.rename (Prod.map f g) (minor2 K i₁ i₂ u₁ u₂) =
      minor2 K (f i₁) (f i₂) (g u₁) (g u₂) := by simp [minor2_def]

theorem mvPolynomialMinor_fin_two_eq_minor2 (K : Type*) [CommRing K] {U V : Type*}
    (row : Fin 2 → U) (col : Fin 2 → V) :
    Matrix.mvPolynomialMinor K row col = minor2 K (row 0) (row 1) (col 0) (col 1) := by
  rw [Matrix.mvPolynomialMinor_eq_det_submatrix, Matrix.det_fin_two]; rfl

/-- The *binomial edge ideal* $J_{G_1, G_2}$ of a pair of simple graphs `G₁ : SimpleGraph U` and
`G₂ : SimpleGraph V` over a commutative ring `K`. -/
noncomputable def binomEdgeIdealPair (K : Type*) [CommRing K] {U V : Type*}
    (G₁ : SimpleGraph U) (G₂ : SimpleGraph V) : Ideal (MvPolynomial (U × V) K) :=
  Ideal.span {p | ∃ i₁ i₂ u₁ u₂, G₁.Adj i₁ i₂ ∧ G₂.Adj u₁ u₂ ∧ p = minor2 K i₁ i₂ u₁ u₂}

theorem binomEdgeIdealPair_def (K : Type*) [CommRing K] {U V : Type*}
    (G₁ : SimpleGraph U) (G₂ : SimpleGraph V) :
    binomEdgeIdealPair K G₁ G₂ =
      Ideal.span {p | ∃ i₁ i₂ u₁ u₂, G₁.Adj i₁ i₂ ∧ G₂.Adj u₁ u₂ ∧
        p = minor2 K i₁ i₂ u₁ u₂} := by rfl

/-- When `U` and `V` carry linear orders, `binomEdgeIdealPair K G₁ G₂` is generated by the strictly
ordered $2$-minors `minor2 K i₁ i₂ u₁ u₂` with `i₁ < i₂` and `u₁ < u₂`. -/
theorem binomEdgeIdealPair_eq_span_lt (K : Type*) [CommRing K] {U V : Type*}
    [LinearOrder U] [LinearOrder V] (G₁ : SimpleGraph U) (G₂ : SimpleGraph V) :
    binomEdgeIdealPair K G₁ G₂ =
      Ideal.span {p | ∃ i₁ i₂ u₁ u₂, i₁ < i₂ ∧ u₁ < u₂ ∧
        G₁.Adj i₁ i₂ ∧ G₂.Adj u₁ u₂ ∧ p = minor2 K i₁ i₂ u₁ u₂} := by
  refine le_antisymm (Ideal.span_le.mpr ?_)
    (Ideal.span_mono fun _ ⟨i₁, i₂, u₁, u₂, _, _, h₁, h₂, hp⟩ ↦ ⟨i₁, i₂, u₁, u₂, h₁, h₂, hp⟩)
  rintro _ ⟨i₁, i₂, u₁, u₂, h₁, h₂, rfl⟩
  rcases lt_or_gt_of_ne h₁.ne with hi | hi <;> rcases lt_or_gt_of_ne h₂.ne with hu | hu
  · exact Ideal.subset_span ⟨i₁, i₂, u₁, u₂, hi, hu, h₁, h₂, rfl⟩
  · rw [← neg_neg (minor2 K i₁ i₂ u₁ u₂), ← minor2_swap_right]
    exact neg_mem (Ideal.subset_span ⟨i₁, i₂, u₂, u₁, hi, hu, h₁, h₂.symm, rfl⟩)
  · rw [← neg_neg (minor2 K i₁ i₂ u₁ u₂), ← minor2_swap_left]
    exact neg_mem (Ideal.subset_span ⟨i₂, i₁, u₁, u₂, hi, hu, h₁.symm, h₂, rfl⟩)
  · rw [← minor2_swap_both]
    exact Ideal.subset_span ⟨i₂, i₁, u₂, u₁, hi, hu, h₁.symm, h₂.symm, rfl⟩

/-- Homogeneity of `binomEdgeIdealPair K G₁ G₂` under the standard total-degree grading. -/
theorem isHomogeneous_binomEdgeIdealPair (K : Type*) [CommRing K] {U V : Type*}
    (G₁ : SimpleGraph U) (G₂ : SimpleGraph V) :
    (binomEdgeIdealPair K G₁ G₂).IsHomogeneous (MvPolynomial.homogeneousSubmodule (U × V) K) := by
  refine Ideal.homogeneous_span _ _ ?_
  rintro _ ⟨i₁, i₂, u₁, u₂, _, _, rfl⟩
  exact ⟨2, isHomogeneous_minor2 K i₁ i₂ u₁ u₂⟩

/-- The *generalized binomial edge ideal* $J_{m, G} = J_{K_m, G}$ associated to `m : ℕ` and
`G : SimpleGraph V`. -/
noncomputable def genBinomEdgeIdeal (K : Type*) [CommRing K] (m : ℕ) {V : Type*}
    (G : SimpleGraph V) : Ideal (MvPolynomial (Fin m × V) K) :=
  binomEdgeIdealPair K (⊤ : SimpleGraph (Fin m)) G

theorem genBinomEdgeIdeal_def (K : Type*) [CommRing K] (m : ℕ) {V : Type*} (G : SimpleGraph V) :
    genBinomEdgeIdeal K m G = binomEdgeIdealPair K (⊤ : SimpleGraph (Fin m)) G := by rfl

theorem genBinomEdgeIdeal_eq_span (K : Type*) [CommRing K] (m : ℕ) {V : Type*}
    (G : SimpleGraph V) :
    genBinomEdgeIdeal K m G =
      Ideal.span {p | ∃ (i₁ i₂ : Fin m) (u₁ u₂ : V),
        i₁ ≠ i₂ ∧ G.Adj u₁ u₂ ∧ p = minor2 K i₁ i₂ u₁ u₂} := by rfl

theorem genBinomEdgeIdeal_eq_span_lt (K : Type*) [CommRing K] (m : ℕ) {V : Type*}
    [LinearOrder V] (G : SimpleGraph V) :
    genBinomEdgeIdeal K m G =
      Ideal.span {p | ∃ (i₁ i₂ : Fin m) (u₁ u₂ : V),
        i₁ < i₂ ∧ u₁ < u₂ ∧ G.Adj u₁ u₂ ∧ p = minor2 K i₁ i₂ u₁ u₂} := by
  rw [genBinomEdgeIdeal_def, binomEdgeIdealPair_eq_span_lt]
  congr 1; ext p
  simp only [Set.mem_ofPred_eq, SimpleGraph.top_adj]
  exact ⟨fun ⟨i₁, i₂, u₁, u₂, hi, hu, _, hG, hp⟩ ↦ ⟨i₁, i₂, u₁, u₂, hi, hu, hG, hp⟩,
    fun ⟨i₁, i₂, u₁, u₂, hi, hu, hG, hp⟩ ↦ ⟨i₁, i₂, u₁, u₂, hi, hu, hi.ne, hG, hp⟩⟩

theorem minor2_mem_genBinomEdgeIdeal {K : Type*} [CommRing K] {m : ℕ} {V : Type*}
    {G : SimpleGraph V} (i₁ i₂ : Fin m) {u₁ u₂ : V} (hu : G.Adj u₁ u₂) :
    minor2 K i₁ i₂ u₁ u₂ ∈ genBinomEdgeIdeal K m G := by
  rcases eq_or_ne i₁ i₂ with rfl | hne; · simp
  exact Ideal.subset_span ⟨i₁, i₂, u₁, u₂, hne, hu, rfl⟩

/-- Homogeneity of `genBinomEdgeIdeal K m G` under the standard total-degree grading. -/
theorem isHomogeneous_genBinomEdgeIdeal (K : Type*) [CommRing K] (m : ℕ) {V : Type*}
    (G : SimpleGraph V) :
    (genBinomEdgeIdeal K m G).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m × V) K) :=
  isHomogeneous_binomEdgeIdealPair K (⊤ : SimpleGraph (Fin m)) G

theorem genBinomEdgeIdeal_mono (K : Type*) [CommRing K] (m : ℕ) {V : Type*}
    {G H : SimpleGraph V} (h : G ≤ H) : genBinomEdgeIdeal K m G ≤ genBinomEdgeIdeal K m H :=
  Ideal.span_mono fun _ ⟨i₁, i₂, u₁, u₂, hi, hu, hp⟩ ↦ ⟨i₁, i₂, u₁, u₂, hi, h hu, hp⟩

@[simp] theorem genBinomEdgeIdeal_bot (K : Type*) [CommRing K] (m : ℕ) {V : Type*} :
    genBinomEdgeIdeal K m (⊥ : SimpleGraph V) = ⊥ := by
  rw [genBinomEdgeIdeal_eq_span, Ideal.span_eq_bot]; rintro _ ⟨_, _, _, _, _, hu, _⟩; exact hu.elim

/-- `genBinomEdgeIdeal K m ⊤` coincides with `MvPolynomial.determinantalIdeal K (Fin m) V (Fin 2)`.
-/
theorem genBinomEdgeIdeal_top_eq_determinantalIdeal (K : Type*) [CommRing K] (m : ℕ) (V : Type*) :
    genBinomEdgeIdeal K m (⊤ : SimpleGraph V) =
      MvPolynomial.determinantalIdeal K (Fin m) V (Fin 2) := by
  refine le_antisymm (Ideal.span_le.mpr ?_) (MvPolynomial.determinantalIdeal_le_iff.mpr ?_)
  · rintro _ ⟨i₁, i₂, u₁, u₂, _, _, rfl⟩
    have hmin : Matrix.mvPolynomialMinor K ![i₁, i₂] ![u₁, u₂] = minor2 K i₁ i₂ u₁ u₂ := by
      simp [mvPolynomialMinor_fin_two_eq_minor2]
    exact hmin ▸ MvPolynomial.mvPolynomialMinor_mem_determinantalIdeal ![i₁, i₂] ![u₁, u₂]
  · intro row col; rw [mvPolynomialMinor_fin_two_eq_minor2]
    rcases eq_or_ne (col 0) (col 1) with hcol | hcol
    · rw [hcol, minor2_self_right]; exact Ideal.zero_mem _
    · exact minor2_mem_genBinomEdgeIdeal (row 0) (row 1) hcol

/-- Over a nontrivial commutative ring `K`, `MvPolynomial (Fin m × V) K ⧸ genBinomEdgeIdeal K m G`
is always nontrivial. -/
instance instNontrivialQuotientGenBinomEdgeIdeal (K : Type*) [CommRing K] [Nontrivial K] (m : ℕ)
    {V : Type*} (G : SimpleGraph V) :
    Nontrivial (MvPolynomial (Fin m × V) K ⧸ genBinomEdgeIdeal K m G) := by
  refine Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ ?_
  have hle : genBinomEdgeIdeal K m G ≤ RingHom.ker MvPolynomial.constantCoeff :=
    Ideal.span_le.mpr fun _ ⟨_, _, _, _, _, _, h⟩ ↦ by subst h; simp [minor2_def]
  have h1 := @hle 1 (htop ▸ Submodule.mem_top); simp at h1

/-- Coordinate `K`-algebra equivalence on `MvPolynomial (Fin m × V) K` induced by `e : V ≃ V'`. -/
noncomputable def renameEquivOfEquiv (K : Type*) [CommRing K] (m : ℕ) {V V' : Type*}
    (e : V ≃ V') : MvPolynomial (Fin m × V) K ≃ₐ[K] MvPolynomial (Fin m × V') K :=
  MvPolynomial.renameEquiv K (Equiv.prodCongr (Equiv.refl (Fin m)) e)

@[simp]
theorem renameEquivOfEquiv_apply (K : Type*) [CommRing K] (m : ℕ) {V V' : Type*} (e : V ≃ V')
    (p : MvPolynomial (Fin m × V) K) :
    renameEquivOfEquiv K m e p = MvPolynomial.rename (Prod.map id e) p := by rfl

/-- A graph isomorphism `e : G ≃g G'` maps `genBinomEdgeIdeal K m G` onto
`genBinomEdgeIdeal K m G'`. -/
theorem map_genBinomEdgeIdeal_of_iso (K : Type*) [CommRing K] (m : ℕ) {V V' : Type*}
    {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G') :
    (genBinomEdgeIdeal K m G).map (renameEquivOfEquiv K m e.toEquiv).toRingHom =
      genBinomEdgeIdeal K m G' := by
  rw [genBinomEdgeIdeal_eq_span, genBinomEdgeIdeal_eq_span, Ideal.map_span]
  congr 1; ext q
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨i₁, i₂, u₁, u₂, hi, hu, rfl⟩, rfl⟩
    refine ⟨i₁, i₂, e u₁, e u₂, hi, e.map_adj_iff.mpr hu, ?_⟩
    change MvPolynomial.rename (Prod.map id e.toEquiv) _ = _
    simp
  · rintro ⟨i₁, i₂, w₁, w₂, hi, hw, rfl⟩
    refine ⟨minor2 K i₁ i₂ (e.symm w₁) (e.symm w₂),
      ⟨i₁, i₂, e.symm w₁, e.symm w₂, hi, e.symm.map_adj_iff.mpr hw, rfl⟩, ?_⟩
    change MvPolynomial.rename (Prod.map id e.toEquiv) _ = _
    simp

/-- Quotient `K`-algebra equivalence induced by a graph isomorphism `e : G ≃g G'`. -/
noncomputable def quotientGenBinomEdgeIdealAlgEquiv (K : Type*) [CommRing K] (m : ℕ)
    {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G') :
    (MvPolynomial (Fin m × V) K ⧸ genBinomEdgeIdeal K m G) ≃ₐ[K]
      (MvPolynomial (Fin m × V') K ⧸ genBinomEdgeIdeal K m G') :=
  Ideal.quotientEquivAlg (genBinomEdgeIdeal K m G) (genBinomEdgeIdeal K m G')
    (renameEquivOfEquiv K m e.toEquiv) (map_genBinomEdgeIdeal_of_iso K m e).symm

@[simp]
theorem quotientGenBinomEdgeIdealAlgEquiv_mk (K : Type*) [CommRing K] (m : ℕ) {V V' : Type*}
    {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G') (p : MvPolynomial (Fin m × V) K) :
    quotientGenBinomEdgeIdealAlgEquiv K m e (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (renameEquivOfEquiv K m e.toEquiv p) := by rfl

/-- Degree-`j` graded piece `K`-linear equivalence induced by `e : G ≃g G'`. -/
noncomputable def quotientPieceGenBinomEdgeIdealLinearEquiv (K : Type*) [CommRing K] (m : ℕ)
    {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G') (j : ℕ) :
    TauCeti.GradedAlgebra.quotientPiece
        (MvPolynomial.homogeneousSubmodule (Fin m × V) K) (genBinomEdgeIdeal K m G) j ≃ₗ[K]
      TauCeti.GradedAlgebra.quotientPiece
        (MvPolynomial.homogeneousSubmodule (Fin m × V') K) (genBinomEdgeIdeal K m G') j := by
  let φ := quotientGenBinomEdgeIdealAlgEquiv K m e
  have hmap : (TauCeti.GradedAlgebra.quotientPiece
      (MvPolynomial.homogeneousSubmodule (Fin m × V) K) (genBinomEdgeIdeal K m G) j).map
        φ.toLinearEquiv.toLinearMap =
      TauCeti.GradedAlgebra.quotientPiece
        (MvPolynomial.homogeneousSubmodule (Fin m × V') K) (genBinomEdgeIdeal K m G') j := by
    ext y
    simp only [Submodule.mem_map, TauCeti.GradedAlgebra.mem_quotientPiece_iff,
      MvPolynomial.mem_homogeneousSubmodule, AlgEquiv.toLinearEquiv_toLinearMap,
      AlgEquiv.toLinearMap_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      rw [quotientGenBinomEdgeIdealAlgEquiv_mk]
      exact ⟨renameEquivOfEquiv K m e.toEquiv p,
        by rw [renameEquivOfEquiv_apply]; exact hp.rename_isHomogeneous, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      refine ⟨Ideal.Quotient.mk _ (renameEquivOfEquiv K m e.toEquiv.symm q),
        ⟨renameEquivOfEquiv K m e.toEquiv.symm q,
          by rw [renameEquivOfEquiv_apply]; exact hq.rename_isHomogeneous, rfl⟩, ?_⟩
      rw [quotientGenBinomEdgeIdealAlgEquiv_mk, renameEquivOfEquiv_apply, renameEquivOfEquiv_apply,
        MvPolynomial.rename_rename]
      have hid : (Prod.map (id : Fin m → Fin m) (e.toEquiv : V → V')) ∘
          (Prod.map (id : Fin m → Fin m) (e.toEquiv.symm : V' → V)) = id := by
        ext ⟨_, w⟩
        · rfl
        · exact e.apply_symm_apply w
      rw [hid, MvPolynomial.rename_id_apply]
  exact (φ.toLinearEquiv.submoduleMap _).trans (LinearEquiv.ofEq _ _ hmap)

/-- The monomial variable ideal $\langle x_{iv} : i \in \mathrm{Fin}\ m,\, v \in T \rangle$
associated to `T : Set V`. -/
noncomputable def varIdeal (K : Type*) [CommRing K] (m : ℕ) {V : Type*} (T : Set V) :
    Ideal (MvPolynomial (Fin m × V) K) :=
  Ideal.span {p | ∃ (i : Fin m) (v : V), v ∈ T ∧ p = MvPolynomial.X (i, v)}

theorem varIdeal_def (K : Type*) [CommRing K] (m : ℕ) {V : Type*} (T : Set V) :
    varIdeal K m T =
      Ideal.span {p | ∃ (i : Fin m) (v : V), v ∈ T ∧ p = MvPolynomial.X (i, v)} := by rfl

theorem X_mem_varIdeal {K : Type*} [CommRing K] {m : ℕ} {V : Type*} {T : Set V} (i : Fin m)
    {v : V} (hv : v ∈ T) : MvPolynomial.X (i, v) ∈ varIdeal K m T :=
  Ideal.subset_span ⟨i, v, hv, rfl⟩

/-- Homogeneity of `varIdeal K m T` under the standard total-degree grading. -/
theorem isHomogeneous_varIdeal (K : Type*) [CommRing K] (m : ℕ) {V : Type*} (T : Set V) :
    (varIdeal K m T).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m × V) K) := by
  refine Ideal.homogeneous_span _ _ ?_
  rintro _ ⟨i, v, _, rfl⟩
  exact ⟨1, MvPolynomial.isHomogeneous_X K (i, v)⟩

@[simp] theorem varIdeal_empty (K : Type*) [CommRing K] (m : ℕ) {V : Type*} :
    varIdeal K m (∅ : Set V) = ⊥ := by
  rw [varIdeal_def, Ideal.span_eq_bot]; rintro _ ⟨_, _, hv, _⟩; exact hv.elim

@[simp] theorem varIdeal_union (K : Type*) [CommRing K] (m : ℕ) {V : Type*} (S T : Set V) :
    varIdeal K m (S ∪ T) = varIdeal K m S ⊔ varIdeal K m T := by
  rw [varIdeal_def, varIdeal_def, varIdeal_def, ← Ideal.span_union]
  congr 1; ext p; simp only [Set.mem_ofPred_eq, Set.mem_union]
  exact ⟨fun ⟨i, v, hST, hp⟩ ↦ hST.elim (fun hS ↦ Or.inl ⟨i, v, hS, hp⟩)
      fun hT ↦ Or.inr ⟨i, v, hT, hp⟩,
    fun h ↦ h.elim (fun ⟨i, v, hS, hp⟩ ↦ ⟨i, v, Or.inl hS, hp⟩)
      fun ⟨i, v, hT, hp⟩ ↦ ⟨i, v, Or.inr hT, hp⟩⟩

theorem varIdeal_mono (K : Type*) [CommRing K] (m : ℕ) {V : Type*} {S T : Set V} (h : S ⊆ T) :
    varIdeal K m S ≤ varIdeal K m T :=
  Ideal.span_mono fun _ ⟨i, v, hv, hp⟩ ↦ ⟨i, v, h hv, hp⟩

/-- The minimal-prime candidate ideal $P_T(m, G)$ associated to `T : Set V`. -/
noncomputable def primeIdealCut (K : Type*) [CommRing K] (m : ℕ) {V : Type*} (G : SimpleGraph V)
    (T : Set V) : Ideal (MvPolynomial (Fin m × V) K) :=
  varIdeal K m T ⊔
    Ideal.span {p | ∃ (i₁ i₂ : Fin m) (u w : {x : V // x ∉ T}),
      (deleteVertices G T).Reachable u w ∧ p = minor2 K i₁ i₂ u.1 w.1}

theorem primeIdealCut_def (K : Type*) [CommRing K] (m : ℕ) {V : Type*} (G : SimpleGraph V)
    (T : Set V) :
    primeIdealCut K m G T =
      varIdeal K m T ⊔
        Ideal.span {p | ∃ (i₁ i₂ : Fin m) (u w : {x : V // x ∉ T}),
          (deleteVertices G T).Reachable u w ∧ p = minor2 K i₁ i₂ u.1 w.1} := by rfl

/-- Homogeneity of `primeIdealCut K m G T` under the standard total-degree grading. -/
theorem isHomogeneous_primeIdealCut (K : Type*) [CommRing K] (m : ℕ) {V : Type*}
    (G : SimpleGraph V) (T : Set V) :
    (primeIdealCut K m G T).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m × V) K) := by
  refine (isHomogeneous_varIdeal K m T).sup (Ideal.homogeneous_span _ _ ?_)
  rintro _ ⟨i₁, i₂, u, w, _, rfl⟩
  exact ⟨2, isHomogeneous_minor2 K i₁ i₂ u.1 w.1⟩

/-- Every `genBinomEdgeIdeal K m G` is contained in `primeIdealCut K m G T`. -/
theorem genBinomEdgeIdeal_le_primeIdealCut (K : Type*) [CommRing K] (m : ℕ) {V : Type*}
    (G : SimpleGraph V) (T : Set V) :
    genBinomEdgeIdeal K m G ≤ primeIdealCut K m G T := by
  rw [genBinomEdgeIdeal_eq_span, primeIdealCut_def]
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨i₁, i₂, u₁, u₂, _, hu, rfl⟩
  by_cases hu₁ : u₁ ∈ T
  · refine Ideal.mem_sup_left ?_; rw [minor2_def]
    exact sub_mem (Ideal.mul_mem_right _ _ (X_mem_varIdeal i₁ hu₁))
      (Ideal.mul_mem_left _ _ (X_mem_varIdeal i₂ hu₁))
  · by_cases hu₂ : u₂ ∈ T
    · refine Ideal.mem_sup_left ?_; rw [minor2_def]
      exact sub_mem (Ideal.mul_mem_left _ _ (X_mem_varIdeal i₂ hu₂))
        (Ideal.mul_mem_right _ _ (X_mem_varIdeal i₁ hu₂))
    · refine Ideal.mem_sup_right (Ideal.subset_span ⟨i₁, i₂, ⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩, ?_, rfl⟩)
      exact SimpleGraph.Adj.reachable (deleteVertices_adj.mpr hu)

theorem primeIdealCut_empty_of_preconnected (K : Type*) [CommRing K] (m : ℕ) {V : Type*}
    {G : SimpleGraph V} (hG : G.Preconnected) :
    primeIdealCut K m G ∅ = genBinomEdgeIdeal K m (⊤ : SimpleGraph V) := by
  rw [primeIdealCut_def, varIdeal_empty, bot_sup_eq]
  refine le_antisymm (Ideal.span_le.mpr ?_) ?_
  · rintro _ ⟨i₁, i₂, u, w, _, rfl⟩
    rcases eq_or_ne u.1 w.1 with hEq | hne
    · rw [hEq, minor2_self_right]; exact Ideal.zero_mem _
    · exact minor2_mem_genBinomEdgeIdeal i₁ i₂ hne
  · rw [genBinomEdgeIdeal_eq_span, Ideal.span_le]
    rintro _ ⟨i₁, i₂, u₁, u₂, _, _, rfl⟩
    have hr : (deleteVertices G ∅).Reachable ⟨u₁, Set.notMem_empty _⟩ ⟨u₂, Set.notMem_empty _⟩ :=
      (deleteVerticesEmptyIso G).reachable_iff.mp (hG u₁ u₂)
    exact Ideal.subset_span ⟨i₁, i₂, ⟨u₁, Set.notMem_empty _⟩, ⟨u₂, Set.notMem_empty _⟩, hr, rfl⟩

@[simp] theorem primeIdealCut_empty_top (K : Type*) [CommRing K] (m : ℕ) {V : Type*} :
    primeIdealCut K m (⊤ : SimpleGraph V) (∅ : Set V) =
      genBinomEdgeIdeal K m (⊤ : SimpleGraph V) :=
  primeIdealCut_empty_of_preconnected K m SimpleGraph.preconnected_top

/-- Equivalence of `primeIdealCut K m G T` with the componentwise sum
$\langle x_{iv} : v \in T \rangle + \sum_C J_{m, \widetilde{G_C}}$ over all connected components
`C` of `deleteVertices G T`. -/
theorem primeIdealCut_eq_varIdeal_sup_iSup_connectedComponent (K : Type*) [CommRing K] (m : ℕ)
    {V : Type*} (G : SimpleGraph V) (T : Set V) :
    primeIdealCut K m G T =
      varIdeal K m T ⊔
        ⨆ C : (deleteVertices G T).ConnectedComponent,
          (genBinomEdgeIdeal K m (⊤ : SimpleGraph C)).map
            (MvPolynomial.rename (Prod.map id fun u : C ↦ u.1.1)).toRingHom := by
  rw [primeIdealCut_def]; congr 1
  refine le_antisymm (Ideal.span_le.mpr ?_) (iSup_le fun C ↦ ?_)
  · rintro _ ⟨i₁, i₂, u, w, hr, rfl⟩
    rcases eq_or_ne u w with rfl | huw
    · simp
    let C : (deleteVertices G T).ConnectedComponent := (deleteVertices G T).connectedComponentMk u
    have huC : u ∈ C := rfl
    have hwC : w ∈ C := SimpleGraph.ConnectedComponent.eq.mpr hr.symm
    refine Ideal.mem_iSup_of_mem C ?_
    have hmem : minor2 K i₁ i₂ (⟨u, huC⟩ : C) (⟨w, hwC⟩ : C) ∈
        genBinomEdgeIdeal K m (⊤ : SimpleGraph C) :=
      minor2_mem_genBinomEdgeIdeal i₁ i₂ (Subtype.coe_ne_coe.mp huw)
    have hren : (MvPolynomial.rename (Prod.map id fun x : C ↦ x.1.1)).toRingHom
        (minor2 K i₁ i₂ (⟨u, huC⟩ : C) (⟨w, hwC⟩ : C)) = minor2 K i₁ i₂ u.1 w.1 := by
      change MvPolynomial.rename (Prod.map id fun x : C ↦ x.1.1) _ = _; simp
    exact hren ▸ Ideal.mem_map_of_mem _ hmem
  · rw [Ideal.map_le_iff_le_comap, genBinomEdgeIdeal_eq_span, Ideal.span_le]
    rintro _ ⟨i₁, i₂, u, w, _, _, rfl⟩
    refine Ideal.mem_comap.mpr ?_
    have hren : (MvPolynomial.rename (Prod.map id fun x : C ↦ x.1.1)).toRingHom
        (minor2 K i₁ i₂ u w) = minor2 K i₁ i₂ u.1.1 w.1.1 := by
      change MvPolynomial.rename (Prod.map id fun x : C ↦ x.1.1) _ = _; simp
    rw [hren]
    exact Ideal.subset_span ⟨i₁, i₂, u.1, w.1, C.reachable_of_mem_supp u.2 w.2, rfl⟩

theorem map_primeIdealCut_of_iso (K : Type*) [CommRing K] (m : ℕ) {V V' : Type*}
    {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G') (T : Set V) :
    (primeIdealCut K m G T).map (renameEquivOfEquiv K m e.toEquiv).toRingHom =
      primeIdealCut K m G' (e '' T) := by
  rw [primeIdealCut_def, primeIdealCut_def, Ideal.map_sup]; congr 1
  · rw [varIdeal_def, varIdeal_def, Ideal.map_span]
    congr 1; ext q; simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨i, v, hv, rfl⟩, rfl⟩
      refine ⟨i, e v, ⟨v, hv, rfl⟩, ?_⟩
      change MvPolynomial.rename (Prod.map id e.toEquiv) _ = _; simp
    · rintro ⟨i, _, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨MvPolynomial.X (i, v), ⟨i, v, hv, rfl⟩, ?_⟩
      change MvPolynomial.rename (Prod.map id e.toEquiv) _ = _; simp
  · rw [Ideal.map_span]
    congr 1; ext q; simp only [Set.mem_image, Set.mem_ofPred_eq]
    let φ := deleteVerticesIso e T
    have hφ : ∀ u : {x : V // x ∉ T}, (φ u).1 = e u.1 := fun _ ↦ rfl
    have hφs : ∀ u' : {x : V' // x ∉ e '' T}, (φ.symm u').1 = e.symm u'.1 := fun _ ↦ rfl
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨i₁, i₂, u, w, hr, rfl⟩, rfl⟩
      refine ⟨i₁, i₂, φ u, φ w, φ.reachable_iff.mpr hr, ?_⟩
      change MvPolynomial.rename (Prod.map id e.toEquiv) _ = _; simp [hφ]
    · rintro ⟨i₁, i₂, u', w', hr', rfl⟩
      refine ⟨minor2 K i₁ i₂ (φ.symm u').1 (φ.symm w').1,
        ⟨i₁, i₂, φ.symm u', φ.symm w', φ.symm.reachable_iff.mpr hr', rfl⟩, ?_⟩
      change MvPolynomial.rename (Prod.map id e.toEquiv) _ = _; simp [hφs]

/-- The *Hilbert function* $\mathrm{HF}(R/I, j) = \dim_K (R/I)_j$ of `MvPolynomial ι K ⧸ I`. -/
noncomputable def hilbertFun (K : Type*) [Field K] {ι : Type*}
    (I : Ideal (MvPolynomial ι K)) (j : ℕ) : ℕ :=
  Module.finrank K (TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule ι K) I j)

theorem hilbertFun_def (K : Type*) [Field K] {ι : Type*}
    (I : Ideal (MvPolynomial ι K)) (j : ℕ) :
    hilbertFun K I j =
      Module.finrank K
        (TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule ι K) I j) := by rfl

/-- The *Hilbert series* $\mathrm{HS}(R/I, t) = \sum_{j \ge 0} \mathrm{HF}(R/I, j)\, t^j$ of
`MvPolynomial ι K ⧸ I` in `PowerSeries ℤ`. -/
noncomputable def hilbertSeries (K : Type*) [Field K] {ι : Type*}
    (I : Ideal (MvPolynomial ι K)) : PowerSeries ℤ :=
  GradedAlgebra.hilbertSeries K
    (TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule ι K) I)

theorem hilbertSeries_def (K : Type*) [Field K] {ι : Type*}
    (I : Ideal (MvPolynomial ι K)) :
    hilbertSeries K I =
      GradedAlgebra.hilbertSeries K
        (TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule ι K) I) := by rfl

@[simp, grind =] theorem coeff_hilbertSeries_eq_hilbertFun (K : Type*) [Field K] {ι : Type*}
    (I : Ideal (MvPolynomial ι K)) (j : ℕ) :
    PowerSeries.coeff j (hilbertSeries K I) = (hilbertFun K I j : ℤ) := by
  rw [hilbertSeries_def, hilbertFun_def]; exact GradedAlgebra.coeff_hilbertSeries K _ j

/-- The natural-number *Krull dimension* $\dim(R/I)$ of `MvPolynomial ι K ⧸ I`. -/
noncomputable def krullDimQuotient (K : Type*) [Field K] {ι : Type*}
    (I : Ideal (MvPolynomial ι K)) : ℕ :=
  ((ringKrullDim (MvPolynomial ι K ⧸ I)).unbotD 0).toNat

theorem krullDimQuotient_def (K : Type*) [Field K] {ι : Type*}
    (I : Ideal (MvPolynomial ι K)) :
    krullDimQuotient K I = ((ringKrullDim (MvPolynomial ι K ⧸ I)).unbotD 0).toNat := by rfl

@[simp] theorem krullDimQuotient_of_ringKrullDim_eq_natCast (K : Type*) [Field K] {ι : Type*}
    {I : Ideal (MvPolynomial ι K)} {d : ℕ}
    (h : ringKrullDim (MvPolynomial ι K ⧸ I) = d) :
    krullDimQuotient K I = d := by rw [krullDimQuotient_def, h]; rfl

/-- For every nontrivial quotient `MvPolynomial ι K ⧸ I`, `(krullDimQuotient K I : WithBot ℕ∞)`
recovers `ringKrullDim (MvPolynomial ι K ⧸ I)`. -/
theorem natCast_krullDimQuotient_eq_ringKrullDim (K : Type*) [Field K] {ι : Type*} [Finite ι]
    (I : Ideal (MvPolynomial ι K)) [Nontrivial (MvPolynomial ι K ⧸ I)] :
    (krullDimQuotient K I : WithBot ℕ∞) = ringKrullDim (MvPolynomial ι K ⧸ I) := by
  have hle : ringKrullDim (MvPolynomial ι K ⧸ I) ≤ Nat.card ι := by
    calc ringKrullDim (MvPolynomial ι K ⧸ I)
        ≤ ringKrullDim (MvPolynomial ι K) := ringKrullDim_quotient_le I
      _ = ringKrullDim K + Nat.card ι := MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite
      _ = Nat.card ι := by simp
  have hnonneg : 0 ≤ ringKrullDim (MvPolynomial ι K ⧸ I) := ringKrullDim_nonneg_of_nontrivial
  have hne_bot : ringKrullDim (MvPolynomial ι K ⧸ I) ≠ ⊥ := fun h ↦
    WithBot.not_coe_le_bot 0 (h ▸ hnonneg)
  lift ringKrullDim (MvPolynomial ι K ⧸ I) to ℕ∞ using hne_bot with d hd
  have hd_ne_top : d ≠ ⊤ := fun htop ↦
    ENat.top_ne_natCast (Nat.card ι) (top_unique (WithBot.coe_le_coe.mp (htop ▸ hle))).symm
  lift d to ℕ using hd_ne_top with n
  rw [krullDimQuotient_def, ← hd]
  rfl

theorem krullDimQuotient_bot (K : Type*) [Field K] {ι : Type*} [Fintype ι] :
    krullDimQuotient K (⊥ : Ideal (MvPolynomial ι K)) = Fintype.card ι := by
  apply krullDimQuotient_of_ringKrullDim_eq_natCast
  rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot (MvPolynomial ι K)),
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite]
  simp [Nat.card_eq_fintype_card]

/-- Invariance of `hilbertFun` of `genBinomEdgeIdeal` under `e : G ≃g G'`. -/
theorem hilbertFun_genBinomEdgeIdeal_iso (K : Type*) [Field K] (m : ℕ) {V V' : Type*}
    {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G') (j : ℕ) :
    hilbertFun K (genBinomEdgeIdeal K m G) j = hilbertFun K (genBinomEdgeIdeal K m G') j := by
  rw [hilbertFun_def, hilbertFun_def]
  exact (quotientPieceGenBinomEdgeIdealLinearEquiv K m e j).finrank_eq

/-- Invariance of `hilbertSeries` of `genBinomEdgeIdeal` under `e : G ≃g G'`. -/
theorem hilbertSeries_genBinomEdgeIdeal_iso (K : Type*) [Field K] (m : ℕ) {V V' : Type*}
    {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G') :
    hilbertSeries K (genBinomEdgeIdeal K m G) = hilbertSeries K (genBinomEdgeIdeal K m G') := by
  ext j
  rw [coeff_hilbertSeries_eq_hilbertFun, coeff_hilbertSeries_eq_hilbertFun,
    hilbertFun_genBinomEdgeIdeal_iso K m e j]

/-- Invariance of `krullDimQuotient` of `genBinomEdgeIdeal` under `e : G ≃g G'`. -/
theorem krullDimQuotient_genBinomEdgeIdeal_iso (K : Type*) [Field K] (m : ℕ) {V V' : Type*}
    {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G') :
    krullDimQuotient K (genBinomEdgeIdeal K m G) =
      krullDimQuotient K (genBinomEdgeIdeal K m G') := by
  rw [krullDimQuotient_def, krullDimQuotient_def,
    ringKrullDim_eq_of_ringEquiv (quotientGenBinomEdgeIdealAlgEquiv K m e).toRingEquiv]

end BinomialEdgeIdeals

end Papers.arxiv_2609_12730
