module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Chudnovsky, Julien Codsi,
   Matjaž Krnc, Martin Milanič, "Excluding paths and bicliques", arXiv:2607.13995,
   https://arxiv.org/abs/2607.13995. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.Treedepth
public import PaperLib.Combinatorics.HereditaryGraph.CliquePolynomial
public import PaperLib.Combinatorics.HereditaryGraph.GalvinRivalSands

import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Preliminaries, Basic Tools, and Pathwidth Bounds

This module formalizes the preliminaries, graph-class predicates, folklore structural facts, and
external path-number and pathwidth bounds from Section 1 and Subsection 2.1 of
*Excluding paths and bicliques* (`arXiv:2607.13995`) under standard Lean axioms (plus the
explicitly passed preprint hypothesis `SimpleGraph.HajebiPolynomialPathwidthHypothesis` where
stated).

## Main declarations

* `Papers.arxiv_2607_13995.IsPathBicliqueFree`,
  `Papers.arxiv_2607_13995.IsPathCliqueBicliqueFree`,
  `Papers.arxiv_2607_13995.pathBicliqueFreeClass`,
  `Papers.arxiv_2607_13995.isHereditaryGraphClass_pathBicliqueFreeClass`,
  `Papers.arxiv_2607_13995.nonIsolatedSubgraph`: `{P_s, K_{t,t}}`-free and
  `{P_r, K_s, K_{t,t}}`-free predicates, hereditary class wrapper, and non-isolated subgraph.
* `Papers.arxiv_2607_13995.fact1_components`,
  `Papers.arxiv_2607_13995.fact2_monotone_le`,
  `Papers.arxiv_2607_13995.fact2_monotone_copy`,
  `Papers.arxiv_2607_13995.fact3_ignoreIsolates`,
  `Papers.arxiv_2607_13995.fact4_subgraph_interval`,
  `Papers.arxiv_2607_13995.fact5_clique_in_bag`,
  `Papers.arxiv_2607_13995.fact6_parameter_chain`,
  `Papers.arxiv_2607_13995.fact6_treedepth_le_pathNumber_le_two_pow`: basic properties of
  pathwidth, treedepth, path number, clique number, and path decompositions.
* `Papers.arxiv_2607_13995.thm_galvin_rival_sands`,
  `Papers.arxiv_2607_13995.thm_chs_pathwidth_bound`,
  `Papers.arxiv_2607_13995.thm_hajebi_poly_pathwidth`,
  `Papers.arxiv_2607_13995.thm_hajebi_isCliquePolynomial`,
  `Papers.arxiv_2607_13995.cor_poly_pathwidth`: Galvin–Rival–Sands path-number bound,
  Chudnovsky–Hajebi–Spirkl pathwidth bound, Hajebi's clique-polynomiality of pathwidth, and the
  polynomial pathwidth bound for `{P_s, K_{t,t}}`-free graphs.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.13995`):
* `\label{sec:prelim}` — `IsPathBicliqueFree`, `IsPathCliqueBicliqueFree`,
  `pathBicliqueFreeClass`, `isHereditaryGraphClass_pathBicliqueFreeClass`, `nonIsolatedSubgraph`.
* `\label{obs:components}` — `fact1_components`.
* `\label{fct:monotone}` — `fact2_monotone_le`, `fact2_monotone_copy`.
* `\label{fct:ignoreIsolates}` — `fact3_ignoreIsolates`.
* `\label{fct:subgraph-interval}` — `fact4_subgraph_interval`.
* `\label{fct:clique-in-bag}` — `fact5_clique_in_bag`.
* `\label{treedepth-path-number}` — `fact6_parameter_chain`,
  `fact6_treedepth_le_pathNumber_le_two_pow`.
* `\label{path-number}` — `thm_galvin_rival_sands`.
* `\label{CHS}` — `thm_chs_pathwidth_bound`.
* `\label{thm:hajebi1}` — `thm_hajebi_poly_pathwidth`, `thm_hajebi_isCliquePolynomial`.
* `\label{polypathwdith}` — `cor_poly_pathwidth`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_13995

open SimpleGraph

/-! ### 1. Preliminaries and Graph-Class Predicates -/

/-- A simple graph `G` is `{P_s, K_{t,t}}`-free if it forbids both `pathGraph s` and
`completeBipartiteGraph (Fin t) (Fin t)` as induced subgraphs. -/
def IsPathBicliqueFree {V : Type*} (G : SimpleGraph V) (s t : ℕ) : Prop :=
  G.IsInducedSubgraphFree (pathGraph s) ∧
    G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t))

lemma isPathBicliqueFree_def {V : Type*} (G : SimpleGraph V) (s t : ℕ) :
    IsPathBicliqueFree G s t =
      (G.IsInducedSubgraphFree (pathGraph s) ∧
        G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t))) := by rfl

@[simp, grind =]
lemma isPathBicliqueFree_iff {V : Type*} {G : SimpleGraph V} {s t : ℕ} :
    IsPathBicliqueFree G s t ↔
      G.IsInducedSubgraphFree (pathGraph s) ∧
        G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)) := by rfl

/-- Being `{P_s, K_{t,t}}`-free is preserved by taking induced subgraphs. -/
theorem IsPathBicliqueFree.induce {V : Type*} {G : SimpleGraph V} {s t : ℕ}
    (h : IsPathBicliqueFree G s t) (S : Set V) :
    IsPathBicliqueFree (G.induce S) s t :=
  ⟨h.1.induce S, h.2.induce S⟩

/-- Graph isomorphisms preserve the `{P_s, K_{t,t}}`-free predicate. -/
theorem Iso.isPathBicliqueFree_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {s t : ℕ} :
    IsPathBicliqueFree G s t ↔ IsPathBicliqueFree H s t := by
  rw [Papers.arxiv_2607_13995.isPathBicliqueFree_iff,
    Papers.arxiv_2607_13995.isPathBicliqueFree_iff,
    e.isInducedSubgraphFree_iff_left (pathGraph s),
    e.isInducedSubgraphFree_iff_left (completeBipartiteGraph (Fin t) (Fin t))]

/-- A simple graph `G` is `{P_r, K_s, K_{t,t}}`-free if it forbids `pathGraph r` as an induced
subgraph, contains no `s`-clique, and forbids `completeBipartiteGraph (Fin t) (Fin t)` as an
induced subgraph. -/
def IsPathCliqueBicliqueFree {V : Type*} (G : SimpleGraph V) (r s t : ℕ) : Prop :=
  G.IsInducedSubgraphFree (pathGraph r) ∧ G.CliqueFree s ∧
    G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t))

lemma isPathCliqueBicliqueFree_def {V : Type*} (G : SimpleGraph V) (r s t : ℕ) :
    IsPathCliqueBicliqueFree G r s t =
      (G.IsInducedSubgraphFree (pathGraph r) ∧ G.CliqueFree s ∧
        G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t))) := by rfl

@[simp, grind =]
lemma isPathCliqueBicliqueFree_iff {V : Type*} {G : SimpleGraph V} {r s t : ℕ} :
    IsPathCliqueBicliqueFree G r s t ↔
      G.IsInducedSubgraphFree (pathGraph r) ∧ G.CliqueFree s ∧
        G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)) := by rfl

/-- The graph class consisting of all `{P_s, K_{t,t}}`-free simple graphs. -/
def pathBicliqueFreeClass (s t : ℕ) : GraphClass :=
  fun ⦃_⦄ G ↦ IsPathBicliqueFree G s t

lemma pathBicliqueFreeClass_def (s t : ℕ) :
    pathBicliqueFreeClass s t = fun ⦃_⦄ G ↦ IsPathBicliqueFree G s t := by rfl

@[simp, grind =]
lemma pathBicliqueFreeClass_apply (s t : ℕ) {V : Type} (G : SimpleGraph V) :
    pathBicliqueFreeClass s t G ↔ IsPathBicliqueFree G s t := by rfl

/-- For every `s` and `t`, the class of `{P_s, K_{t,t}}`-free graphs is hereditary. -/
theorem isHereditaryGraphClass_pathBicliqueFreeClass (s t : ℕ) :
    IsHereditaryGraphClass (pathBicliqueFreeClass s t) :=
  ⟨fun _ _ _ _ e h ↦ (Iso.isPathBicliqueFree_iff e).mp h, fun _ _ S h ↦ h.induce S⟩

/-- The induced subgraph obtained by deleting all isolated vertices from `G`. -/
def nonIsolatedSubgraph {V : Type*} (G : SimpleGraph V) :
    SimpleGraph {v : V // ¬ G.IsIsolated v} :=
  G.induce {v : V | ¬ G.IsIsolated v}

lemma nonIsolatedSubgraph_def {V : Type*} (G : SimpleGraph V) :
    nonIsolatedSubgraph G = G.induce {v : V | ¬ G.IsIsolated v} := by rfl

@[simp, grind =]
lemma nonIsolatedSubgraph_eq {V : Type*} (G : SimpleGraph V) :
    nonIsolatedSubgraph G = G.induce {v : V | ¬ G.IsIsolated v} := by rfl

/-! ### 2. Connected Components, Monotonicity, Bag Intervals, and Parameter Bounds -/

/-- Pathwidth, treedepth, and path number of a finite simple graph each equal the supremum over
its connected components. -/
theorem fact1_components {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.pathwidth = (⨆ C : G.ConnectedComponent, C.toSimpleGraph.pathwidth) ∧
      G.treedepth = (⨆ C : G.ConnectedComponent, C.toSimpleGraph.treedepth) ∧
      G.pathNumber = (⨆ C : G.ConnectedComponent, C.toSimpleGraph.pathNumber) :=
  ⟨G.pathwidth_eq_iSup_connectedComponent,
    G.treedepth_eq_iSup_connectedComponent,
    G.pathNumber_eq_iSup_connectedComponent⟩

/-- Path number, pathwidth, treedepth, and clique number are monotone under spanning
subgraphs. -/
theorem fact2_monotone_le {V : Type*} [Finite V] {H G : SimpleGraph V} (hle : H ≤ G) :
    H.pathNumber ≤ G.pathNumber ∧ H.pathwidth ≤ G.pathwidth ∧
      H.treedepth ≤ G.treedepth ∧ H.cliqueNum ≤ G.cliqueNum := by
  refine ⟨pathNumber_mono hle, pathwidth_mono hle, treedepth_mono hle, ?_⟩
  obtain ⟨s, hs⟩ := H.exists_isNClique_cliqueNum
  have hcl : G.IsClique (s : Set V) := fun _ hu _ hv huv ↦ hle (hs.isClique hu hv huv)
  exact hs.card_eq ▸ hcl.card_le_cliqueNum

/-- Path number, pathwidth, treedepth, and clique number are monotone under subgraph
embeddings. -/
theorem fact2_monotone_copy {V W : Type*} [Finite V] [Finite W]
    {H : SimpleGraph W} {G : SimpleGraph V} (f : H.Copy G) :
    H.pathNumber ≤ G.pathNumber ∧ H.pathwidth ≤ G.pathwidth ∧
      H.treedepth ≤ G.treedepth ∧ H.cliqueNum ≤ G.cliqueNum := by
  have hle : H ≤ G.comap f := fun _ _ hadj ↦ f.toHom.map_adj hadj
  have hemb : (G.comap f) ↪g G :=
    { toEmbedding := f.toEmbedding
      map_rel_iff' := Iff.rfl }
  refine ⟨f.pathNumber_le, (pathwidth_mono hle).trans hemb.pathwidth_le, f.treedepth_le, ?_⟩
  obtain ⟨s, hs⟩ := H.exists_isNClique_cliqueNum
  have hcl : G.IsClique ((s.map f.toEmbedding : Finset V) : Set V) := by
    intro a ha b hb hab
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at ha hb
    obtain ⟨u, hu, rfl⟩ := ha
    obtain ⟨v, hv, rfl⟩ := hb
    exact f.toHom.map_adj (hs.isClique hu hv fun huv ↦ hab (congrArg f huv))
  simpa [hs.card_eq] using hcl.card_le_cliqueNum

/-- Deleting all isolated vertices from a finite simple graph with at least one edge preserves
path number, treedepth, and pathwidth. -/
theorem fact3_ignoreIsolates {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G ≠ ⊥) :
    (nonIsolatedSubgraph G).pathNumber = G.pathNumber ∧
      (nonIsolatedSubgraph G).treedepth = G.treedepth ∧
      (nonIsolatedSubgraph G).pathwidth = G.pathwidth := by
  simp only [nonIsolatedSubgraph_eq]
  exact ⟨G.pathNumber_induce_not_isIsolated hG,
    G.treedepth_induce_not_isIsolated hG,
    G.pathwidth_induce_not_isIsolated hG⟩

/-- In any path decomposition `X`, the indices of bags intersecting a connected subgraph `H` form
a nonempty closed interval `[l, k]`. -/
theorem fact4_subgraph_interval {V : Type*} {G : SimpleGraph V} {m : ℕ} {X : Fin m → Set V}
    (hX : G.IsPathDecomposition X) {H : G.Subgraph} (hH : H.Connected) :
    ∃ l k : Fin m, l ≤ k ∧ ∀ j : Fin m, (X j ∩ H.verts).Nonempty ↔ l ≤ j ∧ j ≤ k :=
  hX.exists_icc_bag_inter_verts_of_connected hH

/-- Every finite clique in a graph `G` is contained in at least one bag of any path decomposition
of `G`. -/
theorem fact5_clique_in_bag {V : Type*} {G : SimpleGraph V} {m : ℕ} {X : Fin m → Set V}
    (hX : G.IsPathDecomposition X) {K : Set V} (hKfin : K.Finite) (hK : G.IsClique K) :
    ∃ i : Fin m, K ⊆ X i :=
  hX.exists_bag_superset_of_isClique hKfin hK

/-- The structural parameter inequality chain on nonempty finite graphs:
`G.cliqueNum ≤ G.pathwidth + 1 ≤ G.treedepth ≤ G.pathNumber ≤ 2 ^ G.treedepth - 1`. -/
theorem fact6_parameter_chain {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    G.cliqueNum ≤ G.pathwidth + 1 ∧ G.pathwidth + 1 ≤ G.treedepth ∧
      G.treedepth ≤ G.pathNumber ∧ G.pathNumber ≤ 2 ^ G.treedepth - 1 :=
  ⟨G.cliqueNum_le_pathwidth_add_one,
    G.pathwidth_add_one_le_treedepth,
    G.treedepth_le_pathNumber,
    G.pathNumber_le_two_pow_treedepth_sub_one⟩

/-- The upper chain `G.treedepth ≤ G.pathNumber ≤ 2 ^ G.treedepth - 1` holds on all finite
graphs, including the empty graph. -/
theorem fact6_treedepth_le_pathNumber_le_two_pow {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.treedepth ≤ G.pathNumber ∧ G.pathNumber ≤ 2 ^ G.treedepth - 1 :=
  ⟨G.treedepth_le_pathNumber, G.pathNumber_le_two_pow_treedepth_sub_one⟩

/-! ### 3. Path-Number and Pathwidth Bounds for Excluded Paths and Bicliques -/

/-- Galvin–Rival–Sands theorem: for positive integers `s` and `t`, the path number of every
finite `{P_s, K_{t,t}}`-free graph is bounded by a function of its clique number. -/
theorem thm_galvin_rival_sands {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ∃ f : ℕ → ℕ, ∀ {V : Type*} [Finite V] (G : SimpleGraph V),
      IsPathBicliqueFree G s t → G.pathNumber ≤ f G.cliqueNum := by
  obtain ⟨f, hf⟩ := galvin_rival_sands hs ht
  exact ⟨f, fun G hG ↦ hf G hG.1 hG.2⟩

/-- Chudnovsky–Hajebi–Spirkl pathwidth bound: for positive integers `r`, `s`, and `t`, the
pathwidth of every finite `{P_r, K_s, K_{t,t}}`-free graph is uniformly bounded. -/
theorem thm_chs_pathwidth_bound {r s t : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ∃ k : ℕ, ∀ {V : Type*} [Finite V] (G : SimpleGraph V),
      IsPathCliqueBicliqueFree G r s t → G.pathwidth ≤ k := by
  obtain ⟨N, hN⟩ := exists_pathNumber_le_of_pathGraph_completeGraph_biclique_free hr hs ht
  exact ⟨N, fun G hG ↦ G.pathwidth_le_pathNumber.trans (hN G hG.1 hG.2.1 hG.2.2)⟩

/-- Under Hajebi's polynomial pathwidth hypothesis, every hereditary graph class on which
pathwidth is bounded by a function of the clique number admits a polynomial upper bound on
pathwidth in terms of the clique number. -/
theorem thm_hajebi_poly_pathwidth (hHajebi : HajebiPolynomialPathwidthHypothesis) :
    ∀ ⦃G : GraphClass⦄, IsHereditaryGraphClass G →
      IsBoundedByCliqueNumOn (natGraphParam fun ⦃_⦄ _ H ↦ H.pathwidth) G →
      IsPolyBoundedByCliqueNumOn (natGraphParam fun ⦃_⦄ _ H ↦ H.pathwidth) G :=
  isCliquePolynomial_iff.mp (hajebiPolynomialPathwidthHypothesis_iff.mp hHajebi)

/-- Equivalent clique-polynomial formulation of Hajebi's polynomial pathwidth hypothesis. -/
theorem thm_hajebi_isCliquePolynomial (hHajebi : HajebiPolynomialPathwidthHypothesis) :
    IsCliquePolynomial (natGraphParam fun ⦃_⦄ _ H ↦ H.pathwidth) :=
  hajebiPolynomialPathwidthHypothesis_iff.mp hHajebi

/-- Under Hajebi's polynomial pathwidth hypothesis, for positive integers `s` and `t`, there
exists `c ≥ 1` such that every finite `{P_s, K_{t,t}}`-free graph `G` satisfies
`G.pathwidth ≤ G.cliqueNum ^ c`. -/
theorem cor_poly_pathwidth (hHajebi : HajebiPolynomialPathwidthHypothesis)
    {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ {V : Type*} [Finite V] (G : SimpleGraph V),
      IsPathBicliqueFree G s t → G.pathwidth ≤ G.cliqueNum ^ c := by
  classical
  choose f hf using fun ω : ℕ ↦ thm_chs_pathwidth_bound hs (Nat.succ_pos ω) ht
  have hbdd :
      IsBoundedByCliqueNumOn (natGraphParam fun ⦃_⦄ _ H ↦ H.pathwidth)
        (pathBicliqueFreeClass s t) := by
    refine isBoundedByCliqueNumOn_iff.mpr ⟨f, fun V _ G hG ↦ ?_⟩
    have hcf : G.CliqueFree (G.cliqueNum + 1) := by
      intro T hT
      have hle := hT.isClique.card_le_cliqueNum
      have hcard := hT.card_eq
      omega
    have hpcb : IsPathCliqueBicliqueFree G s (G.cliqueNum + 1) t :=
      ⟨hG.1, hcf, hG.2⟩
    rw [natGraphParam_apply]
    exact_mod_cast hf G.cliqueNum G hpcb
  obtain ⟨p, hp⟩ := isPolyBoundedByCliqueNumOn_iff.mp
    (thm_hajebi_poly_pathwidth hHajebi (isHereditaryGraphClass_pathBicliqueFreeClass s t) hbdd)
  obtain ⟨c, hc1, hc⟩ := Polynomial.exists_nat_pow_ge_eval_of_two_le p
  refine ⟨c, hc1, fun {V} _ G hG ↦ ?_⟩
  by_cases hω : G.cliqueNum ≤ 1
  · have hbot : G = ⊥ := by
      ext u v
      simp only [bot_adj, iff_false]
      intro huv
      have hcl : G.IsClique ({u, v} : Finset V) := by
        intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · exact huv
        · exact huv.symm
        · exact (hxy rfl).elim
      have hcard : ({u, v} : Finset V).card = 2 := Finset.card_pair huv.ne
      have hle := hcl.card_le_cliqueNum
      omega
    rw [hbot, pathwidth_bot]
    exact Nat.zero_le _
  · have h2 : 2 ≤ G.cliqueNum := by omega
    let e := Finite.equivFin V
    let G' : SimpleGraph (Fin (Nat.card V)) := G.comap e.symm
    let iso : G ≃g G' :=
      { toEquiv := e
        map_rel_iff' := fun {u v} ↦ by simp [G'] }
    have hG' : pathBicliqueFreeClass s t G' :=
      (Iso.isPathBicliqueFree_iff iso).mp hG
    have heval := hp G' hG'
    rw [natGraphParam_apply] at heval
    have hpw_eq : G.pathwidth = G'.pathwidth := iso.pathwidth_eq
    have hω_eq : G.cliqueNum = G'.cliqueNum := cliqueNum_congr iso
    have hle_real : ((G'.pathwidth : ℕ) : ℝ) ≤ ((G'.cliqueNum ^ c : ℕ) : ℝ) := by
      have heval' : ((G'.pathwidth : ℕ) : ℝ) ≤ p.eval (G'.cliqueNum : ℝ) := by
        exact_mod_cast heval
      exact heval'.trans (hc G'.cliqueNum (hω_eq ▸ h2))
    rw [hpw_eq, hω_eq]
    exact_mod_cast hle_real

end Papers.arxiv_2607_13995
