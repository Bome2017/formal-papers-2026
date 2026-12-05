module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Wu, Yong Lu, "A Proof of the
   Chen--Raspaud Conjecture", arXiv:2608.15257, https://arxiv.org/abs/2608.15257. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_15257/README.md.
-/

public import Papers.arxiv_2608_15257.Threads
public import Papers.arxiv_2608_15257.IncidentThreads

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Copy

/-!
# Choi's Four-Stage Minimal Counterexample and Structural Reductions

This module formalizes the $3^+$-vertex count $\eta(G)$, counterexamples to the $(2k + 1 : k)$
Kneser-coloring bound, Kneser-coloring extension lemmas across degree-$\le 1$ vertices, connected
components, $2$-regular graphs, long threads, and pendent cycles, Choi's four-stage minimal
counterexample construction ($G_k$ and its pruned connected core $G_0$), the Stage-1 colorability
criterion, and Choi's structural reductions from Section 2 of Qi Wu and
Yong Lu, *A Proof of the Chen--Raspaud Conjecture* (`arXiv:2608.15257`). All results are proved
under standard Lean axioms.

## Main declarations

- **`3⁺`-vertex count and counterexamples**: `threePlusCount`, `threePlusCount_def`,
  `threePlusCount_eq_card_filter`, `threePlusCount_eq_fintype_card`, `iso_threePlusCount_eq`,
  `threePlusCount_induce_le`, `IsCRCounterexample`, `isCRCounterexample_def`,
  `isCRCounterexample_iff`, `iso_isCRCounterexample_iff`, `isCRCounterexample_induce`.
- **Coloring extension lemmas**: `nonempty_hom_kneserGraph_of_degree_le_one`,
  `nonempty_hom_kneserGraph_of_connectedComponents`,
  `nonempty_hom_kneserGraph_of_connected_forall_degree_eq_two`,
  `nonempty_hom_kneserGraph_of_isThread_two_mul_le`,
  `nonempty_hom_kneserGraph_of_pendentCycle`.
- **Choi's four-stage choice and structural reductions**: `IsFourStageOptimalCounterexample`,
  `isFourStageOptimalCounterexample_def`, `isFourStageOptimalCounterexample_iff`,
  `nonempty_hom_kneserGraph_of_threePlusCount_lt`,
  `card_le_two_mul_sub_one_of_mem_strongThreadEdgeSets`,
  `exists_choi_minimal_counterexample`, `choi_structural_reduction`.

## Source correspondence

Corresponds to `A_Proof_of_the_Chen__Raspaud_Conjecture.tex`,
Section 2:
- Lines 209--220: $\eta(G)$ (`threePlusCount`), Choi's four-stage counterexample choice $G_k$,
  degree-one pruning to a connected minimum-degree-$\ge 2$ non-cycle component $G_0$
  (`IsFourStageOptimalCounterexample`, `exists_choi_minimal_counterexample`), and Stage-1
  colorability (`nonempty_hom_kneserGraph_of_threePlusCount_lt`).
-  (lines 224--228): $G_0$ has no $2k$-thread and no pendent cycle
  (`choi_structural_reduction`), and every strong thread has length at most $2k - 1$
  (`card_le_two_mul_sub_one_of_mem_strongThreadEdgeSets`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_15257

open SimpleGraph

/-! ### 1. `3⁺`-Vertex Count and Counterexample Predicate -/

section ThreePlusAndCounterexample

/-- The number $\eta(G)$ of `3⁺`-vertices (vertices of degree at least `3`) in a finite simple
graph `G`. -/
noncomputable def threePlusCount {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  let := Classical.decRel G.Adj
  (Finset.univ.filter fun v : V ↦ 3 ≤ G.degree v).card

/-- Definitional expansion of `threePlusCount`. -/
theorem threePlusCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    threePlusCount G =
      let := Classical.decRel G.Adj
      (Finset.univ.filter fun v : V ↦ 3 ≤ G.degree v).card := by
  rfl

/-- Filter-cardinality formula for `threePlusCount` under any `[DecidableRel G.Adj]` instance. -/
@[simp]
theorem threePlusCount_eq_card_filter {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    threePlusCount G = (Finset.univ.filter fun v : V ↦ 3 ≤ G.degree v).card := by
  rw [threePlusCount_def]
  have hdec : Classical.decRel G.Adj = ‹DecidableRel G.Adj› := Subsingleton.elim _ _
  congr!

/-- Subtype-cardinality formula for `threePlusCount`. -/
theorem threePlusCount_eq_fintype_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    threePlusCount G = Fintype.card {v : V // 3 ≤ G.degree v} := by
  rw [threePlusCount_eq_card_filter, ← Fintype.card_subtype (fun v : V ↦ 3 ≤ G.degree v)]

/-- Graph isomorphisms preserve `threePlusCount`. -/
theorem iso_threePlusCount_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    threePlusCount G = threePlusCount H := by
  classical
  rw [threePlusCount_eq_card_filter, threePlusCount_eq_card_filter]
  refine Finset.card_bij (fun v _ ↦ e v) ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_filter] at hv ⊢
    exact ⟨Finset.mem_univ _, by rw [e.degree_eq v]; exact hv.2⟩
  · intro u _ v _ huv
    exact e.injective huv
  · intro w hw
    rw [Finset.mem_filter] at hw
    refine ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply w⟩
    rw [← e.degree_eq (e.symm w), e.apply_symm_apply]
    exact hw.2

private lemma degree_induce_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj] (x : S) :
    (G.induce S).degree x ≤ G.degree x.1 := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  have hsub : ((G.induce S).neighborFinset x).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
      G.neighborFinset x.1 := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hw
    rw [mem_neighborFinset] at hy ⊢
    exact hy
  exact (Finset.card_map _).symm.trans_le (Finset.card_le_card hsub)

/-- Passing to an induced subgraph cannot increase `threePlusCount`. -/
theorem threePlusCount_induce_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Set V) [Fintype S] :
    threePlusCount (G.induce S) ≤ threePlusCount G := by
  classical
  rw [threePlusCount_eq_card_filter, threePlusCount_eq_card_filter]
  have hsub : (Finset.univ.filter fun x : S ↦ 3 ≤ (G.induce S).degree x).map
      ⟨Subtype.val, Subtype.val_injective⟩ ⊆
      Finset.univ.filter fun v : V ↦ 3 ≤ G.degree v := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, hx.2.trans (degree_induce_le G S x)⟩
  exact (Finset.card_map _).symm.trans_le (Finset.card_le_card hsub)

private lemma filter_threePlus_induce_map_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Set V} [Fintype S] [DecidableRel (G.induce S).Adj]
    (heq : threePlusCount (G.induce S) = threePlusCount G) :
    (Finset.univ.filter fun x : S ↦ 3 ≤ (G.induce S).degree x).map
      ⟨Subtype.val, Subtype.val_injective⟩ =
      Finset.univ.filter fun v : V ↦ 3 ≤ G.degree v := by
  have hsub : (Finset.univ.filter fun x : S ↦ 3 ≤ (G.induce S).degree x).map
      ⟨Subtype.val, Subtype.val_injective⟩ ⊆
      Finset.univ.filter fun v : V ↦ 3 ≤ G.degree v := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, hx.2.trans (degree_induce_le G S x)⟩
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Finset.card_map, ← threePlusCount_eq_card_filter, ← threePlusCount_eq_card_filter, heq]

private lemma mem_and_three_le_degree_induce_of_threePlusCount_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Set V} [Fintype S]
    [DecidableRel (G.induce S).Adj] (heq : threePlusCount (G.induce S) = threePlusCount G)
    {v : V} (hv : 3 ≤ G.degree v) :
    ∃ hS : v ∈ S, 3 ≤ (G.induce S).degree ⟨v, hS⟩ := by
  have hmem : v ∈ Finset.univ.filter fun w : V ↦ 3 ≤ G.degree w :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
  rw [← filter_threePlus_induce_map_eq heq, Finset.mem_map] at hmem
  obtain ⟨⟨w, hwS⟩, hx, rfl⟩ := hmem
  exact ⟨hwS, (Finset.mem_filter.mp hx).2⟩

private lemma degree_eq_two_of_degree_induce_eq_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Set V} [Fintype S] [DecidableRel (G.induce S).Adj]
    (heq : threePlusCount (G.induce S) = threePlusCount G) {x : S}
    (hx : (G.induce S).degree x = 2) :
    G.degree x.1 = 2 := by
  have hle : 2 ≤ G.degree x.1 := hx ▸ degree_induce_le G S x
  by_contra hne
  have h3 : 3 ≤ G.degree x.1 := by omega
  obtain ⟨hS, hdeg3⟩ := mem_and_three_le_degree_induce_of_threePlusCount_eq heq h3
  have hx_eq : (⟨x.1, hS⟩ : S) = x := Subtype.ext rfl
  rw [hx_eq] at hdeg3
  omega

/-- A finite simple graph `G` is a **counterexample at parameter `k`** if `G` has extended odd
girth at least `2k + 1`, maximum average degree strictly below `2 + 1 / k`, and no homomorphism
to `kneserGraph (Fin (2 * k + 1)) k`. -/
def IsCRCounterexample (k : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ((2 * k + 1 : ℕ) : ℕ∞) ≤ G.eoddGirth ∧
    G.maxAverageDegree < 2 + 1 / (k : ℝ) ∧
    IsEmpty (G →g kneserGraph (Fin (2 * k + 1)) k)

/-- Definitional expansion of `IsCRCounterexample`. -/
theorem isCRCounterexample_def (k : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsCRCounterexample k G =
      (((2 * k + 1 : ℕ) : ℕ∞) ≤ G.eoddGirth ∧
        G.maxAverageDegree < 2 + 1 / (k : ℝ) ∧
        IsEmpty (G →g kneserGraph (Fin (2 * k + 1)) k)) := by
  rfl

@[simp, grind =]
theorem isCRCounterexample_iff {k : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V} :
    IsCRCounterexample k G ↔
      ((2 * k + 1 : ℕ) : ℕ∞) ≤ G.eoddGirth ∧
        G.maxAverageDegree < 2 + 1 / (k : ℝ) ∧
        IsEmpty (G →g kneserGraph (Fin (2 * k + 1)) k) := by
  rfl

/-- Graph isomorphisms preserve `IsCRCounterexample`. -/
theorem iso_isCRCounterexample_iff {k : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsCRCounterexample k G ↔ IsCRCounterexample k H := by
  rw [isCRCounterexample_iff, isCRCounterexample_iff, e.eoddGirth_eq, e.maxAverageDegree_eq]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun h ↦ ⟨fun f ↦ h.false (f.comp e.toHom)⟩,
    fun h ↦ ⟨fun f ↦ h.false (f.comp e.symm.toHom)⟩⟩

/-- Any uncolorable induced subgraph of a counterexample is again a counterexample. -/
theorem isCRCounterexample_induce {k : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsCRCounterexample k G) (S : Set V) [Fintype S]
    (hempty : IsEmpty (G.induce S →g kneserGraph (Fin (2 * k + 1)) k)) :
    IsCRCounterexample k (G.induce S) :=
  ⟨hG.1.trans (IsContained.eoddGirth_le ⟨Copy.induce G S⟩),
    (G.maxAverageDegree_induce_le S).trans_lt hG.2.1, hempty⟩

end ThreePlusAndCounterexample

/-! ### 2. Kneser-Coloring Extension Lemmas -/

section ColoringExtensions

private lemma exists_kneserGraph_color {k : ℕ} :
    Nonempty {s : Finset (Fin (2 * k + 1)) // s.card = k} := by
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin (2 * k + 1)))) (n := k) (by simp; omega)
  exact ⟨⟨s, hs⟩⟩

/-- Deleting a vertex `z` of degree at most `1` preserves `(2k + 1 : k)`-colorability (`1 ≤ k`):
any coloring of `G.induce {w | w ≠ z}` extends to `G`. -/
theorem nonempty_hom_kneserGraph_of_degree_le_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) {z : V}
    (hz : G.degree z ≤ 1)
    (hcol : Nonempty (G.induce {w : V | w ≠ z} →g kneserGraph (Fin (2 * k + 1)) k)) :
    Nonempty (G →g kneserGraph (Fin (2 * k + 1)) k) := by
  classical
  obtain ⟨f⟩ := hcol
  obtain ⟨S₀⟩ := exists_kneserGraph_color (k := k)
  by_cases hne_nf : (G.neighborFinset z).Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne_nf
    have hcard_le : (G.neighborFinset z).card ≤ 1 := by
      rwa [card_neighborFinset_eq_degree]
    have hy₀_ne : y₀ ≠ z := (G.ne_of_adj ((mem_neighborFinset G z y₀).mp hy₀)).symm
    let X := f ⟨y₀, hy₀_ne⟩
    have hcompat : IsThreadCompatible k (2 * k - 1 + 1) X X :=
      isThreadCompatible_of_two_mul_le (by omega) X X
    obtain ⟨Y, hadjXY, -⟩ :=
      (exists_adj_kneserGraph_and_isThreadCompatible_iff hk X X).mpr hcompat
    refine ⟨{ toFun := fun w ↦ if hw : w = z then Y else f ⟨w, hw⟩
              map_rel' := fun {a b} hadj ↦ ?_ }⟩
    by_cases ha : a = z
    · subst ha
      have hb : b ≠ a := (G.ne_of_adj hadj).symm
      have hb_mem : b ∈ G.neighborFinset a := (mem_neighborFinset G a b).mpr hadj
      have hby₀ : b = y₀ := Finset.card_le_one.mp hcard_le b hb_mem y₀ hy₀
      subst hby₀
      simp only [↓reduceDIte, hb]
      exact hadjXY.symm
    · by_cases hb : b = z
      · subst hb
        have ha_mem : a ∈ G.neighborFinset b := (mem_neighborFinset G b a).mpr hadj.symm
        have hay₀ : a = y₀ := Finset.card_le_one.mp hcard_le a ha_mem y₀ hy₀
        subst hay₀
        simp only [ha, ↓reduceDIte]
        exact hadjXY
      · simp only [ha, hb, ↓reduceDIte]
        exact f.map_rel hadj
  · rw [Finset.not_nonempty_iff_eq_empty] at hne_nf
    refine ⟨{ toFun := fun w ↦ if hw : w = z then S₀ else f ⟨w, hw⟩
              map_rel' := fun {a b} hadj ↦ ?_ }⟩
    have ha : a ≠ z := by
      rintro rfl
      have : b ∈ G.neighborFinset a := (mem_neighborFinset G a b).mpr hadj
      rw [hne_nf] at this
      exact Finset.notMem_empty _ this
    have hb : b ≠ z := by
      rintro rfl
      have : a ∈ G.neighborFinset b := (mem_neighborFinset G b a).mpr hadj.symm
      rw [hne_nf] at this
      exact Finset.notMem_empty _ this
    simp only [ha, hb, ↓reduceDIte]
    exact f.map_rel hadj

/-- If every connected component `G.induce C.supp` of `G` admits a `(2k + 1 : k)`-coloring, then
`G` itself admits a `(2k + 1 : k)`-coloring. -/
theorem nonempty_hom_kneserGraph_of_connectedComponents {V : Type*}
    {G : SimpleGraph V} {k : ℕ}
    (hcomp : ∀ C : G.ConnectedComponent,
      Nonempty (G.induce C.supp →g kneserGraph (Fin (2 * k + 1)) k)) :
    Nonempty (G →g kneserGraph (Fin (2 * k + 1)) k) :=
  ⟨G.homOfConnectedComponents fun C ↦ Classical.choice (hcomp C)⟩

private lemma cycle_toSubgraph_adj_of_degree_eq_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} {c : G.Walk v v} (hc : c.IsCycle)
    {x y : V} (hx : x ∈ c.support) (hdeg : G.degree x = 2) (hadj : G.Adj x y) :
    c.toSubgraph.Adj x y := by
  classical
  let N_sub : Finset V := (c.toSubgraph.neighborSet x).toFinset
  have hsub : N_sub ⊆ G.neighborFinset x := by
    intro z hz
    rw [Set.mem_toFinset, Subgraph.mem_neighborSet] at hz
    exact (mem_neighborFinset G x z).mpr (c.toSubgraph.adj_sub hz)
  have hcard_sub : N_sub.card = 2 := by
    rw [Set.toFinset_card, Set.fintypeCard_eq_ncard]
    exact hc.ncard_neighborSet_toSubgraph_eq_two hx
  have hcard_nf : (G.neighborFinset x).card = 2 := by
    rw [card_neighborFinset_eq_degree, hdeg]
  have heq : N_sub = G.neighborFinset x := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hy : y ∈ N_sub := by
    rw [heq]
    exact (mem_neighborFinset G x y).mpr hadj
  rwa [Set.mem_toFinset, Subgraph.mem_neighborSet] at hy

private lemma cycle_isThreadCompatible_self_of_eoddGirth {V : Type*} {G : SimpleGraph V}
    {k : ℕ} (hog : ((2 * k + 1 : ℕ) : ℕ∞) ≤ G.eoddGirth) {v : V} {c : G.Walk v v}
    (hc : c.IsCycle) (S : {s : Finset (Fin (2 * k + 1)) // s.card = k}) :
    IsThreadCompatible k c.length S S := by
  rcases Nat.even_or_odd c.length with heven | hodd
  · rw [isThreadCompatible_iff_of_even heven, Finset.inter_self, S.2]
    omega
  · have hle_enat : ((2 * k + 1 : ℕ) : ℕ∞) ≤ (c.length : ℕ∞) :=
      hog.trans (hc.eoddGirth_le_length hodd)
    have hle : 2 * k + 1 ≤ c.length := Nat.cast_le.mp hle_enat
    exact isThreadCompatible_of_two_mul_le (by omega) S S

/-- Every finite connected `2`-regular simple graph with extended odd girth at least `2k + 1`
admits a `(2k + 1 : k)`-coloring (`1 ≤ k`). -/
theorem nonempty_hom_kneserGraph_of_connected_forall_degree_eq_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hconn : G.Connected) (hog : ((2 * k + 1 : ℕ) : ℕ∞) ≤ G.eoddGirth)
    (hdeg : ∀ v, G.degree v = 2) :
    Nonempty (G →g kneserGraph (Fin (2 * k + 1)) k) := by
  by_cases hacyc : G.IsAcyclic
  · exact nonempty_hom_kneserGraph_of_isBipartite hk hacyc.isBipartite
  · obtain ⟨v₀, c, hc⟩ := not_isAcyclic_iff_exists_isCycle.mp hacyc
    have hclosed : ∀ x ∈ c.support, ∀ y, G.Adj x y → y ∈ c.support := fun x hx y hxy ↦
      c.mem_verts_toSubgraph.mp
        (c.toSubgraph.edge_vert (cycle_toSubgraph_adj_of_degree_eq_two hc hx (hdeg x) hxy).symm)
    have hsupp : ∀ u : V, u ∈ c.support := by
      intro u
      obtain ⟨w⟩ := hconn.preconnected v₀ u
      have hwalk : ∀ {a b : V} (q : G.Walk a b), a ∈ c.support → b ∈ c.support := by
        intro a b q ha
        induction q with
        | nil => exact ha
        | cons hadj _ ih => exact ih (hclosed _ ha _ hadj)
      exact hwalk w c.start_mem_support
    obtain ⟨S₀⟩ := exists_kneserGraph_color (k := k)
    have hcompat := cycle_isThreadCompatible_self_of_eoddGirth hog hc S₀
    obtain ⟨col, -⟩ :=
      (walk_isCycle_exists_kneserGraph_coloring_iff_isThreadCompatible hc hk).mpr hcompat
    refine ⟨{ toFun := fun u ↦ col ⟨u, c.mem_verts_toSubgraph.mpr (hsupp u)⟩
              map_rel' := fun {a b} hadj ↦
                col.map_rel (cycle_toSubgraph_adj_of_degree_eq_two hc (hsupp a) (hdeg a) hadj) }⟩

/-- Deleting the internal vertices of any `t`-thread of length `t ≥ 2k` (`1 ≤ k`) preserves
`(2k + 1 : k)`-colorability: any coloring of `G.induce {w | w ∉ walkInternalVerts p}` extends to
`G`. -/
theorem nonempty_hom_kneserGraph_of_isThread_two_mul_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k t : ℕ} (hk : 1 ≤ k)
    {u v : V} {p : G.Walk u v} (hp : IsThread G p t) (ht : 2 * k ≤ t)
    (hcol : Nonempty (G.induce {w : V | w ∉ walkInternalVerts p} →g
      kneserGraph (Fin (2 * k + 1)) k)) :
    Nonempty (G →g kneserGraph (Fin (2 * k + 1)) k) := by
  classical
  obtain ⟨f_old⟩ := hcol
  have hu : u ∉ walkInternalVerts p := start_notMem_walkInternalVerts hp.isPath
  have hv : v ∉ walkInternalVerts p := end_notMem_walkInternalVerts hp.isPath
  let S := f_old ⟨u, hu⟩
  let X := f_old ⟨v, hv⟩
  have hcompat : IsThreadCompatible k p.length S X :=
    isThreadCompatible_of_two_mul_le (hp.length_eq.symm ▸ ht) S X
  obtain ⟨col_p, hcol_u, hcol_v⟩ :=
    (walk_isPath_exists_kneserGraph_coloring_iff_isThreadCompatible hp.isPath hk).mpr hcompat
  have hint_supp : ∀ w, w ∈ walkInternalVerts p → w ∈ p.support := fun w hw ↦
    ((mem_walkInternalVerts_iff_of_isPath hp.isPath).mp hw).1
  let g : V → {s : Finset (Fin (2 * k + 1)) // s.card = k} := fun w ↦
    if hw : w ∈ walkInternalVerts p then
      col_p ⟨w, p.mem_verts_toSubgraph.mpr (hint_supp w hw)⟩
    else
      f_old ⟨w, hw⟩
  have hg_old : ∀ w (hw : w ∉ walkInternalVerts p), g w = f_old ⟨w, hw⟩ := by
    intro w hw
    dsimp only [g]
    simp only [hw, ↓reduceDIte]
  have hg_supp : ∀ w (hw : w ∈ p.support),
      g w = col_p ⟨w, p.mem_verts_toSubgraph.mpr hw⟩ := by
    intro w hw
    by_cases hw_int : w ∈ walkInternalVerts p
    · dsimp only [g]
      simp only [hw_int, ↓reduceDIte]
    · dsimp only [g]
      simp only [hw_int, ↓reduceDIte]
      by_cases hwu : w = u
      · subst hwu
        exact hcol_u.symm
      · have hwv : w = v := by
          by_contra hwv
          exact hw_int ((mem_walkInternalVerts_iff_of_isPath hp.isPath).mpr ⟨hw, hwu, hwv⟩)
        subst hwv
        exact hcol_v.symm
  refine ⟨{ toFun := g
            map_rel' := fun {a b} hadj ↦ ?_ }⟩
  by_cases ha : a ∈ walkInternalVerts p
  · have hedge : s(a, b) ∈ p.edgeSet :=
      isThread_adj_mem_edgeSet_of_mem_walkInternalVerts hp ha hadj
    have hsub_adj : p.toSubgraph.Adj a b := p.mem_edges_toSubgraph.mpr hedge
    have ha_s : a ∈ p.support := hint_supp a ha
    have hb_s : b ∈ p.support := p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hsub_adj.symm)
    rw [hg_supp a ha_s, hg_supp b hb_s]
    exact col_p.map_rel hsub_adj
  · by_cases hb : b ∈ walkInternalVerts p
    · have hedge : s(b, a) ∈ p.edgeSet :=
        isThread_adj_mem_edgeSet_of_mem_walkInternalVerts hp hb hadj.symm
      have hsub_adj : p.toSubgraph.Adj b a := p.mem_edges_toSubgraph.mpr hedge
      have hb_s : b ∈ p.support := hint_supp b hb
      have ha_s : a ∈ p.support :=
        p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hsub_adj.symm)
      rw [hg_supp a ha_s, hg_supp b hb_s]
      exact col_p.map_rel hsub_adj.symm
    · rw [hg_old a ha, hg_old b hb]
      exact f_old.map_rel hadj

/-- Deleting the degree-`2` vertices of a pendent cycle `c` at `v` in a graph with extended odd
girth at least `2k + 1` (`1 ≤ k`) preserves `(2k + 1 : k)`-colorability: any coloring of
`G.induce {w | w = v ∨ w ∉ c.support}` extends to `G`. -/
theorem nonempty_hom_kneserGraph_of_pendentCycle {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hog : ((2 * k + 1 : ℕ) : ℕ∞) ≤ G.eoddGirth) {v : V} {c : G.Walk v v}
    (hc : c.IsCycle) (hdeg : ∀ w ∈ c.support, w ≠ v → G.degree w = 2)
    (hcol : Nonempty (G.induce {w : V | w = v ∨ w ∉ c.support} →g
      kneserGraph (Fin (2 * k + 1)) k)) :
    Nonempty (G →g kneserGraph (Fin (2 * k + 1)) k) := by
  classical
  obtain ⟨f_old⟩ := hcol
  let S := f_old ⟨v, Or.inl rfl⟩
  have hcompat := cycle_isThreadCompatible_self_of_eoddGirth hog hc S
  obtain ⟨col_c, hcol_v⟩ :=
    (walk_isCycle_exists_kneserGraph_coloring_iff_isThreadCompatible hc hk).mpr hcompat
  let g : V → {s : Finset (Fin (2 * k + 1)) // s.card = k} := fun w ↦
    if hw : w ∈ c.support then
      col_c ⟨w, c.mem_verts_toSubgraph.mpr hw⟩
    else
      f_old ⟨w, Or.inr hw⟩
  have hg_cyc : ∀ w (hw : w ∈ c.support),
      g w = col_c ⟨w, c.mem_verts_toSubgraph.mpr hw⟩ := by
    intro w hw
    simp [g, hw]
  have hg_old : ∀ w (hw : w = v ∨ w ∉ c.support), g w = f_old ⟨w, hw⟩ := by
    intro w hw
    by_cases hwc : w ∈ c.support
    · rcases hw with rfl | hnot
      · simp only [g, hwc, ↓reduceDIte]
        exact hcol_v
      · exact False.elim (hnot hwc)
    · simp [g, hwc]
  refine ⟨{ toFun := g
            map_rel' := fun {a b} hadj ↦ ?_ }⟩
  by_cases ha : a ∈ c.support ∧ a ≠ v
  · have hsub_adj : c.toSubgraph.Adj a b :=
      cycle_toSubgraph_adj_of_degree_eq_two hc ha.1 (hdeg a ha.1 ha.2) hadj
    have hb_s : b ∈ c.support := c.mem_verts_toSubgraph.mp (c.toSubgraph.edge_vert hsub_adj.symm)
    rw [hg_cyc a ha.1, hg_cyc b hb_s]
    exact col_c.map_rel hsub_adj
  · by_cases hb : b ∈ c.support ∧ b ≠ v
    · have hsub_adj : c.toSubgraph.Adj b a :=
        cycle_toSubgraph_adj_of_degree_eq_two hc hb.1 (hdeg b hb.1 hb.2) hadj.symm
      have ha_s : a ∈ c.support :=
        c.mem_verts_toSubgraph.mp (c.toSubgraph.edge_vert hsub_adj.symm)
      rw [hg_cyc a ha_s, hg_cyc b hb.1]
      exact col_c.map_rel hsub_adj.symm
    · have ha_old : a = v ∨ a ∉ c.support := by tauto
      have hb_old : b = v ∨ b ∉ c.support := by tauto
      rw [hg_old a ha_old, hg_old b hb_old]
      exact f_old.map_rel hadj

end ColoringExtensions

/-! ### 3. Strong-Thread Transport Across Isomorphisms and Induced Subgraphs -/

section StrongThreadTransport

private def mapSym2FinsetEmb {V W : Type*} (f : V ↪ W) : Finset (Sym2 V) ↪ Finset (Sym2 W) :=
  ⟨fun E ↦ E.map ⟨Sym2.map f, Sym2.map.injective f.injective⟩,
    fun _ _ h ↦ Finset.map_injective _ h⟩

private lemma coe_mapSym2FinsetEmb_eq_walk_map_edgeSet {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ↪g H) {u v : V} (p : G.Walk u v) {E : Finset (Sym2 V)}
    (hE : (E : Set (Sym2 V)) = p.edgeSet) :
    ((mapSym2FinsetEmb f.toEmbedding E : Finset (Sym2 W)) : Set (Sym2 W)) =
      (p.map f.toHom).edgeSet := by
  ext e
  simp only [Finset.mem_coe]
  change e ∈ E.map ⟨Sym2.map f.toEmbedding, Sym2.map.injective f.toEmbedding.injective⟩ ↔
    e ∈ (p.map f.toHom).edgeSet
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Walk.mem_edgeSet, Walk.edges_map,
    List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, Walk.mem_edgeSet.mp (hE ▸ Finset.mem_coe.mpr ha), rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, Finset.mem_coe.mp (hE.symm ▸ Walk.mem_edgeSet.mpr ha), rfl⟩

private lemma iso_map_isStrongThread {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) {u v : V} {p : G.Walk u v} (hp : IsStrongThread G p) :
    IsStrongThread H (p.map e.toHom) := by
  refine isStrongThread_iff.mpr ⟨hp.isPath.map e.injective, ?_, e.injective.ne hp.ne, ?_, ?_, ?_⟩
  · rw [Walk.length_map]; exact hp.length_pos
  · change 3 ≤ H.degree (e u); rw [e.degree_eq u]; exact hp.three_le_degree_fst
  · change 3 ≤ H.degree (e v); rw [e.degree_eq v]; exact hp.three_le_degree_snd
  · intro i hi0 hil
    rw [Walk.length_map] at hil
    rw [Walk.getVert_map]
    change H.degree (e (p.getVert i)) = 2
    rw [e.degree_eq]
    exact hp.degree_getVert_eq_two hi0 hil

private lemma iso_strongThreadEdgeSets_eq_map {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    strongThreadEdgeSets H =
      (strongThreadEdgeSets G).map (mapSym2FinsetEmb e.toEquiv.toEmbedding) := by
  ext E'
  simp only [Finset.mem_map, mem_strongThreadEdgeSets]
  constructor
  · rintro ⟨u', v', p', hp', hE'⟩
    let q := p'.map e.symm.toHom
    have hq : IsStrongThread G q := iso_map_isStrongThread e.symm hp'
    let E := mapSym2FinsetEmb e.symm.toEquiv.toEmbedding E'
    have hE : (E : Set (Sym2 V)) = q.edgeSet :=
      coe_mapSym2FinsetEmb_eq_walk_map_edgeSet e.symm.toEmbedding p' hE'
    refine ⟨E, ⟨e.symm u', e.symm v', q, hq, hE⟩, ?_⟩
    ext x
    simp only [E, mapSym2FinsetEmb, Function.Embedding.coeFn_mk, Finset.mem_map]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa [Sym2.map_map] using hz
    · intro hx
      exact ⟨Sym2.map e.symm x, ⟨x, hx, rfl⟩, by simp [Sym2.map_map]⟩
  · rintro ⟨E, ⟨u, v, p, hp, hE⟩, rfl⟩
    exact ⟨e u, e v, p.map e.toHom, iso_map_isStrongThread e hp,
      coe_mapSym2FinsetEmb_eq_walk_map_edgeSet e.toEmbedding p hE⟩

private lemma iso_card_strongThreadEdgeSets_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    (strongThreadEdgeSets G).card = (strongThreadEdgeSets H).card := by
  rw [iso_strongThreadEdgeSets_eq_map e, Finset.card_map]

private lemma iso_sum_card_strongThreadEdgeSets_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    (∑ E ∈ strongThreadEdgeSets G, E.card) = ∑ E ∈ strongThreadEdgeSets H, E.card := by
  rw [iso_strongThreadEdgeSets_eq_map e, Finset.sum_map]
  refine Finset.sum_congr rfl fun E _ ↦ ?_
  simp [mapSym2FinsetEmb]

private lemma induce_map_isStrongThread_of_threePlusCount_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Set V} [Fintype S]
    [DecidableRel (G.induce S).Adj] (heq : threePlusCount (G.induce S) = threePlusCount G)
    {a b : S} {q : (G.induce S).Walk a b} (hq : IsStrongThread (G.induce S) q) :
    IsStrongThread G (q.map (Embedding.induce S).toHom) := by
  refine isStrongThread_iff.mpr
    ⟨hq.isPath.map Subtype.val_injective, ?_, Subtype.val_injective.ne hq.ne,
      hq.three_le_degree_fst.trans (degree_induce_le G S a),
      hq.three_le_degree_snd.trans (degree_induce_le G S b), ?_⟩
  · rw [Walk.length_map]; exact hq.length_pos
  · intro i hi0 hil
    rw [Walk.length_map] at hil
    rw [Walk.getVert_map]
    exact degree_eq_two_of_degree_induce_eq_two heq (hq.degree_getVert_eq_two hi0 hil)

private lemma induce_strongThreadEdgeSets_map_subset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Set V} [Fintype S]
    [DecidableRel (G.induce S).Adj] (heq : threePlusCount (G.induce S) = threePlusCount G) :
    (strongThreadEdgeSets (G.induce S)).map
      (mapSym2FinsetEmb ⟨Subtype.val, Subtype.val_injective⟩) ⊆
      strongThreadEdgeSets G := by
  intro E' hE'
  obtain ⟨E, hE_mem, rfl⟩ := Finset.mem_map.mp hE'
  obtain ⟨a, b, q, hq, hE_coe⟩ := mem_strongThreadEdgeSets.mp hE_mem
  exact mem_strongThreadEdgeSets.mpr
    ⟨a.1, b.1, q.map (Embedding.induce S).toHom,
      induce_map_isStrongThread_of_threePlusCount_eq heq hq,
      coe_mapSym2FinsetEmb_eq_walk_map_edgeSet (Embedding.induce S) q hE_coe⟩

private lemma induce_strongThreadEdgeSets_eq_map {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Set V} [Fintype S]
    [DecidableRel (G.induce S).Adj] (heq : threePlusCount (G.induce S) = threePlusCount G)
    (hsupp : ∀ {u v : V} (p : G.Walk u v), IsStrongThread G p → ∀ w ∈ p.support, w ∈ S) :
    strongThreadEdgeSets G =
      (strongThreadEdgeSets (G.induce S)).map
        (mapSym2FinsetEmb ⟨Subtype.val, Subtype.val_injective⟩) := by
  classical
  apply Finset.Subset.antisymm _ (induce_strongThreadEdgeSets_map_subset heq)
  intro E' hE'
  obtain ⟨u, v, p, hp, hE'_coe⟩ := mem_strongThreadEdgeSets.mp hE'
  have hp_supp : ∀ w ∈ p.support, w ∈ S := hsupp p hp
  have huS : u ∈ S := hp_supp u p.start_mem_support
  have hvS : v ∈ S := hp_supp v p.end_mem_support
  let q : (G.induce S).Walk ⟨u, huS⟩ ⟨v, hvS⟩ := p.induce S hp_supp
  have hmap_q : q.map (Embedding.induce S).toHom = p := p.map_induce hp_supp
  have hq_len : q.length = p.length := by
    have := congrArg Walk.length hmap_q
    rwa [Walk.length_map] at this
  have hq_path : q.IsPath := Walk.IsPath.of_map (hmap_q ▸ hp.isPath)
  obtain ⟨huS', hdu3⟩ := mem_and_three_le_degree_induce_of_threePlusCount_eq heq
    hp.three_le_degree_fst
  obtain ⟨hvS', hdv3⟩ := mem_and_three_le_degree_induce_of_threePlusCount_eq heq
    hp.three_le_degree_snd
  have hq : IsStrongThread (G.induce S) q := by
    refine isStrongThread_iff.mpr ⟨hq_path, hq_len ▸ hp.length_pos,
      fun h ↦ hp.ne (congrArg Subtype.val h), hdu3, hdv3, ?_⟩
    intro i hi0 hil
    have hil_p : i < p.length := hq_len ▸ hil
    have hget_val : (q.getVert i).1 = p.getVert i := by
      have := congrArg (fun w ↦ w.getVert i) hmap_q
      rwa [Walk.getVert_map] at this
    have hle2 : (G.induce S).degree (q.getVert i) ≤ 2 := by
      have hle := degree_induce_le G S (q.getVert i)
      rw [hget_val, hp.degree_getVert_eq_two hi0 hil_p] at hle
      exact hle
    have hadj_prev : (G.induce S).Adj (q.getVert i) (q.getVert (i - 1)) := by
      have h := (walk_adj_getVert_succ_and_mem_edges q (j := i - 1) (by omega)).1
      rw [show i - 1 + 1 = i by omega] at h
      exact h.symm
    have hadj_next : (G.induce S).Adj (q.getVert i) (q.getVert (i + 1)) :=
      (walk_adj_getVert_succ_and_mem_edges q hil).1
    have hne_pn : q.getVert (i - 1) ≠ q.getVert (i + 1) := by
      intro h
      have := isPath_getVert_injOn hq_path (by omega) (by omega) h
      omega
    have hpair : ({q.getVert (i - 1), q.getVert (i + 1)} : Finset S) ⊆
        (G.induce S).neighborFinset (q.getVert i) := by
      intro z hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [mem_neighborFinset]
      exact hz.elim (fun h ↦ h ▸ hadj_prev) (fun h ↦ h ▸ hadj_next)
    have hge2 : 2 ≤ (G.induce S).degree (q.getVert i) := by
      rw [← card_neighborFinset_eq_degree, ← Finset.card_pair hne_pn]
      exact Finset.card_le_card hpair
    omega
  refine Finset.mem_map.mpr ⟨q.edges.toFinset, hq.mem_strongThreadEdgeSets, ?_⟩
  rw [← Finset.coe_inj, hE'_coe]
  have hq_coe : ((q.edges.toFinset : Finset (Sym2 S)) : Set (Sym2 S)) = q.edgeSet := by
    rw [List.coe_toFinset]; rfl
  change ((mapSym2FinsetEmb (Embedding.induce (G := G) S).toEmbedding q.edges.toFinset :
      Finset (Sym2 V)) : Set (Sym2 V)) = p.edgeSet
  rw [coe_mapSym2FinsetEmb_eq_walk_map_edgeSet (Embedding.induce S) q hq_coe, hmap_q]; rfl

private lemma induce_strongThreadEdgeSets_card_and_sum_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Set V} [Fintype S]
    [DecidableRel (G.induce S).Adj] (heq : threePlusCount (G.induce S) = threePlusCount G)
    (hsupp : ∀ {u v : V} (p : G.Walk u v), IsStrongThread G p → ∀ w ∈ p.support, w ∈ S) :
    (strongThreadEdgeSets (G.induce S)).card = (strongThreadEdgeSets G).card ∧
      (∑ E ∈ strongThreadEdgeSets (G.induce S), E.card) =
        ∑ E ∈ strongThreadEdgeSets G, E.card := by
  have hmap := induce_strongThreadEdgeSets_eq_map heq hsupp
  refine ⟨?_, ?_⟩
  · rw [hmap, Finset.card_map]
  · rw [hmap, Finset.sum_map]
    refine Finset.sum_congr rfl fun E _ ↦ ?_
    simp [mapSym2FinsetEmb]

private lemma card_edgeFinset_induce_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj] :
    (G.induce S).edgeFinset.card ≤ G.edgeFinset.card := by
  have hsub : ((G.induce S).edgeFinset).map ⟨Sym2.map Subtype.val,
      Sym2.map.injective Subtype.val_injective⟩ ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp he
    induction e₀ using Sym2.ind with
    | _ x y =>
      rw [mem_edgeFinset] at he₀ ⊢
      exact he₀
  exact (Finset.card_map _).symm.trans_le (Finset.card_le_card hsub)

private lemma card_edgeFinset_induce_lt_of_adj_notMem {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Set V} [Fintype S] [DecidableRel (G.induce S).Adj]
    {a b : V} (hadj : G.Adj a b) (hb : b ∉ S) :
    (G.induce S).edgeFinset.card < G.edgeFinset.card := by
  classical
  have hmem_ab : s(a, b) ∈ G.edgeFinset := mem_edgeFinset.mpr hadj
  have hsub : ((G.induce S).edgeFinset).map ⟨Sym2.map Subtype.val,
      Sym2.map.injective Subtype.val_injective⟩ ⊆ G.edgeFinset.erase s(a, b) := by
    intro e he
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp he
    induction e₀ using Sym2.ind with
    | _ x y =>
      rw [mem_edgeFinset] at he₀
      refine Finset.mem_erase.mpr ⟨?_, mem_edgeFinset.mpr he₀⟩
      intro heq
      simp only [Function.Embedding.coeFn_mk, Sym2.map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨_, hyb⟩ | ⟨hxb, _⟩
      · exact hb (hyb ▸ y.2)
      · exact hb (hxb ▸ x.2)
  calc
    (G.induce S).edgeFinset.card
      = (((G.induce S).edgeFinset).map ⟨Sym2.map Subtype.val,
          Sym2.map.injective Subtype.val_injective⟩).card := (Finset.card_map _).symm
    _ ≤ (G.edgeFinset.erase s(a, b)).card := Finset.card_le_card hsub
    _ < G.edgeFinset.card := Finset.card_erase_lt_of_mem hmem_ab

end StrongThreadTransport

/-! ### 4. Choi's Four-Stage Optimal Counterexample and Structural Reductions -/

section ChoiMinimalCounterexample

/-- A finite simple graph `G` is a **four-stage optimal counterexample** at parameter `k` if `G`
is a counterexample (`IsCRCounterexample k G`) and, compared against every counterexample
`H : SimpleGraph (Fin n)`:
1. `G` minimizes `threePlusCount`;
2. subject to (1), `G` minimizes `(strongThreadEdgeSets ·).card`;
3. subject to (1) and (2), `G` maximizes `∑ E ∈ strongThreadEdgeSets ·, E.card`;
4. subject to (1), (2), and (3), `G` minimizes `edgeFinset.card`. -/
def IsFourStageOptimalCounterexample (k : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  IsCRCounterexample k G ∧
    ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      IsCRCounterexample k H →
        threePlusCount G ≤ threePlusCount H ∧
        (threePlusCount H = threePlusCount G →
          (strongThreadEdgeSets G).card ≤ (strongThreadEdgeSets H).card) ∧
        (threePlusCount H = threePlusCount G →
          (strongThreadEdgeSets H).card = (strongThreadEdgeSets G).card →
          (∑ E ∈ strongThreadEdgeSets H, E.card) ≤ ∑ E ∈ strongThreadEdgeSets G, E.card) ∧
        (threePlusCount H = threePlusCount G →
          (strongThreadEdgeSets H).card = (strongThreadEdgeSets G).card →
          (∑ E ∈ strongThreadEdgeSets H, E.card) = (∑ E ∈ strongThreadEdgeSets G, E.card) →
          G.edgeFinset.card ≤ H.edgeFinset.card)

/-- Definitional expansion of `IsFourStageOptimalCounterexample`. -/
theorem isFourStageOptimalCounterexample_def (k : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsFourStageOptimalCounterexample k G =
      (IsCRCounterexample k G ∧
        ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
          IsCRCounterexample k H →
            threePlusCount G ≤ threePlusCount H ∧
            (threePlusCount H = threePlusCount G →
              (strongThreadEdgeSets G).card ≤ (strongThreadEdgeSets H).card) ∧
            (threePlusCount H = threePlusCount G →
              (strongThreadEdgeSets H).card = (strongThreadEdgeSets G).card →
              (∑ E ∈ strongThreadEdgeSets H, E.card) ≤ ∑ E ∈ strongThreadEdgeSets G, E.card) ∧
            (threePlusCount H = threePlusCount G →
              (strongThreadEdgeSets H).card = (strongThreadEdgeSets G).card →
              (∑ E ∈ strongThreadEdgeSets H, E.card) = (∑ E ∈ strongThreadEdgeSets G, E.card) →
              G.edgeFinset.card ≤ H.edgeFinset.card)) := by
  rfl

@[simp, grind =]
theorem isFourStageOptimalCounterexample_iff {k : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsFourStageOptimalCounterexample k G ↔
      IsCRCounterexample k G ∧
        ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
          IsCRCounterexample k H →
            threePlusCount G ≤ threePlusCount H ∧
            (threePlusCount H = threePlusCount G →
              (strongThreadEdgeSets G).card ≤ (strongThreadEdgeSets H).card) ∧
            (threePlusCount H = threePlusCount G →
              (strongThreadEdgeSets H).card = (strongThreadEdgeSets G).card →
              (∑ E ∈ strongThreadEdgeSets H, E.card) ≤ ∑ E ∈ strongThreadEdgeSets G, E.card) ∧
            (threePlusCount H = threePlusCount G →
              (strongThreadEdgeSets H).card = (strongThreadEdgeSets G).card →
              (∑ E ∈ strongThreadEdgeSets H, E.card) = (∑ E ∈ strongThreadEdgeSets G, E.card) →
              G.edgeFinset.card ≤ H.edgeFinset.card) := by
  rfl

private lemma isFourStageOptimal_compare {k : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hopt : IsFourStageOptimalCounterexample k G)
    (H : SimpleGraph W) [DecidableRel H.Adj] (hce : IsCRCounterexample k H) :
    threePlusCount G ≤ threePlusCount H ∧
      (threePlusCount H = threePlusCount G →
        (strongThreadEdgeSets G).card ≤ (strongThreadEdgeSets H).card) ∧
      (threePlusCount H = threePlusCount G →
        (strongThreadEdgeSets H).card = (strongThreadEdgeSets G).card →
        (∑ E ∈ strongThreadEdgeSets H, E.card) ≤ ∑ E ∈ strongThreadEdgeSets G, E.card) ∧
      (threePlusCount H = threePlusCount G →
        (strongThreadEdgeSets H).card = (strongThreadEdgeSets G).card →
        (∑ E ∈ strongThreadEdgeSets H, E.card) = (∑ E ∈ strongThreadEdgeSets G, E.card) →
        G.edgeFinset.card ≤ H.edgeFinset.card) := by
  let equiv := (Fintype.equivFin W).symm
  let H' : SimpleGraph (Fin (Fintype.card W)) := H.comap equiv
  let iso : H' ≃g H := Iso.comap equiv H
  have hce' : IsCRCounterexample k H' := (iso_isCRCounterexample_iff iso).mpr hce
  have hcmp := hopt.2 (Fintype.card W) H' hce'
  rw [iso_threePlusCount_eq iso, iso_card_strongThreadEdgeSets_eq iso,
    iso_sum_card_strongThreadEdgeSets_eq iso, iso.card_edgeFinset_eq] at hcmp
  exact hcmp

private lemma iso_isFourStageOptimalCounterexample {k : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (hopt : IsFourStageOptimalCounterexample k G) :
    IsFourStageOptimalCounterexample k H := by
  refine ⟨(iso_isCRCounterexample_iff e).mp hopt.1, fun n F _ hceF ↦ ?_⟩
  have hcmp := hopt.2 n F hceF
  rwa [iso_threePlusCount_eq e, iso_card_strongThreadEdgeSets_eq e,
    iso_sum_card_strongThreadEdgeSets_eq e, e.card_edgeFinset_eq] at hcmp

/-- **Stage-1 colorability criterion**: if `G` is a four-stage optimal counterexample at parameter
`k`, then every finite simple graph `R` with extended odd girth at least `2k + 1`, maximum average
degree strictly below `2 + 1 / k`, and `threePlusCount R < threePlusCount G` admits a
`(2k + 1 : k)`-coloring. -/
theorem nonempty_hom_kneserGraph_of_threePlusCount_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hopt : IsFourStageOptimalCounterexample k G)
    {W : Type*} [Fintype W] (R : SimpleGraph W)
    (hog : ((2 * k + 1 : ℕ) : ℕ∞) ≤ R.eoddGirth)
    (hmad : R.maxAverageDegree < 2 + 1 / (k : ℝ))
    (hη : threePlusCount R < threePlusCount G) :
    Nonempty (R →g kneserGraph (Fin (2 * k + 1)) k) := by
  classical
  by_contra hnot
  have hce : IsCRCounterexample k R := ⟨hog, hmad, not_nonempty_iff.mp hnot⟩
  have hle := (isFourStageOptimal_compare hopt R hce).1
  omega

/-- Auxiliary Stage-2 bound: in any counterexample `G` minimizing `threePlusCount` and, subject to
that, minimizing `(strongThreadEdgeSets ·).card` (`1 ≤ k`), every strong thread has length at most
`2 * k - 1`. -/
private lemma strongThread_card_le_of_stage2 {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hce : IsCRCounterexample k G)
    (hmin12 : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      IsCRCounterexample k H →
        threePlusCount G ≤ threePlusCount H ∧
        (threePlusCount H = threePlusCount G →
          (strongThreadEdgeSets G).card ≤ (strongThreadEdgeSets H).card)) :
    ∀ E ∈ strongThreadEdgeSets G, E.card ≤ 2 * k - 1 := by
  classical
  intro E hE
  obtain ⟨u, v, p, hp, hE_coe⟩ := mem_strongThreadEdgeSets.mp hE
  have hcard_eq : E.card = p.length := hp.card_eq_length_of_coe_eq_edgeSet hE_coe
  by_contra hgt
  have hge : 2 * k ≤ p.length := by omega
  let S : Set V := {w : V | w ∉ walkInternalVerts p}
  have hempty : IsEmpty (G.induce S →g kneserGraph (Fin (2 * k + 1)) k) :=
    ⟨fun f ↦ hce.2.2.false (Classical.choice
      (nonempty_hom_kneserGraph_of_isThread_two_mul_le hk hp.isThread hge ⟨f⟩))⟩
  have hceS : IsCRCounterexample k (G.induce S) := isCRCounterexample_induce hce S hempty
  let equiv := (Fintype.equivFin S).symm
  let H' : SimpleGraph (Fin (Fintype.card S)) := (G.induce S).comap equiv
  let iso : H' ≃g G.induce S := Iso.comap equiv (G.induce S)
  have hcmp := hmin12 (Fintype.card S) H' ((iso_isCRCounterexample_iff iso).mpr hceS)
  rw [iso_threePlusCount_eq iso, iso_card_strongThreadEdgeSets_eq iso] at hcmp
  have hη_le : threePlusCount (G.induce S) ≤ threePlusCount G := threePlusCount_induce_le G S
  have hη_eq : threePlusCount (G.induce S) = threePlusCount G := le_antisymm hη_le hcmp.1
  have hsub_map := induce_strongThreadEdgeSets_map_subset hη_eq
  have hlen2 : 2 ≤ p.length := by omega
  have hw1_int : p.getVert 1 ∈ walkInternalVerts p :=
    mem_walkInternalVerts.mpr ⟨1, Nat.zero_lt_one, hlen2, rfl⟩
  have he01_mem : s(u, p.getVert 1) ∈ (E : Set (Sym2 V)) := by
    rw [hE_coe, Walk.mem_edgeSet]
    simpa only [Walk.getVert_zero] using
      (walk_adj_getVert_succ_and_mem_edges p (j := 0) (by omega)).2
  have hsub_erase :
      (strongThreadEdgeSets (G.induce S)).map
        (mapSym2FinsetEmb ⟨Subtype.val, Subtype.val_injective⟩) ⊆
      (strongThreadEdgeSets G).erase E := by
    intro F hF
    refine Finset.mem_erase.mpr ⟨?_, hsub_map hF⟩
    rintro rfl
    obtain ⟨F₀, -, hF₀⟩ := Finset.mem_map.mp hF
    have he_in : s(u, p.getVert 1) ∈ (mapSym2FinsetEmb ⟨Subtype.val, Subtype.val_injective⟩ F₀ :
        Finset (Sym2 V)) := hF₀.symm ▸ Finset.mem_coe.mp he01_mem
    obtain ⟨e₀, -, he₀_eq⟩ := Finset.mem_map.mp he_in
    induction e₀ using Sym2.ind with
    | _ x y =>
      simp only [Function.Embedding.coeFn_mk, Sym2.map_mk, Sym2.eq_iff] at he₀_eq
      rcases he₀_eq with ⟨_, hy⟩ | ⟨hx, _⟩
      · exact y.2 (hy ▸ hw1_int)
      · exact x.2 (hx ▸ hw1_int)
  have hlt_s : (strongThreadEdgeSets (G.induce S)).card < (strongThreadEdgeSets G).card := by
    calc
      (strongThreadEdgeSets (G.induce S)).card
        = ((strongThreadEdgeSets (G.induce S)).map
            (mapSym2FinsetEmb ⟨Subtype.val, Subtype.val_injective⟩)).card :=
            (Finset.card_map _).symm
      _ ≤ ((strongThreadEdgeSets G).erase E).card := Finset.card_le_card hsub_erase
      _ < (strongThreadEdgeSets G).card := Finset.card_erase_lt_of_mem hE
  have := hcmp.2 hη_eq
  omega

/-- Every strong-thread edge set in a four-stage optimal counterexample (`1 ≤ k`) has cardinality
at most `2 * k - 1`. -/
theorem card_le_two_mul_sub_one_of_mem_strongThreadEdgeSets {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hopt : IsFourStageOptimalCounterexample k G) {E : Finset (Sym2 V)}
    (hE : E ∈ strongThreadEdgeSets G) :
    E.card ≤ 2 * k - 1 :=
  strongThread_card_le_of_stage2 hk hopt.1
    (fun n H _ hce ↦ ⟨(hopt.2 n H hce).1, (hopt.2 n H hce).2.1⟩) E hE

/-- Existence of Choi's four-stage optimal counterexample `G_k` via four nested `Nat.find`
stages over finite graphs on `Fin n`. -/
private lemma exists_fourStageOptimalCounterexample {k : ℕ} (hk : 1 ≤ k)
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hce : IsCRCounterexample k G) :
    ∃ (n_k : ℕ) (G_k : SimpleGraph (Fin n_k)) (_ : DecidableRel G_k.Adj),
      IsFourStageOptimalCounterexample k G_k := by
  classical
  let equiv₀ := (Fintype.equivFin V).symm
  let G_init : SimpleGraph (Fin (Fintype.card V)) := G.comap equiv₀
  have hce_init : IsCRCounterexample k G_init :=
    (iso_isCRCounterexample_iff (Iso.comap equiv₀ G)).mpr hce
  -- Stage 1: minimize `threePlusCount`
  let P₁ : ℕ → Prop := fun η ↦
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)), IsCRCounterexample k H ∧ threePlusCount H = η
  have hP₁ : ∃ η, P₁ η := ⟨threePlusCount G_init, Fintype.card V, G_init, hce_init, rfl⟩
  let η_min := Nat.find hP₁
  obtain ⟨n₁, H₁, hce₁, hη₁⟩ := Nat.find_spec hP₁
  have hmin₁ : ∀ (n : ℕ) (H : SimpleGraph (Fin n)), IsCRCounterexample k H →
      η_min ≤ threePlusCount H := fun n H hceH ↦ by
    by_contra hlt
    exact Nat.find_min hP₁ (Nat.lt_of_not_ge hlt) ⟨n, H, hceH, rfl⟩
  -- Stage 2: minimize `(strongThreadEdgeSets H).card` among `threePlusCount H = η_min`
  let P₂ : ℕ → Prop := fun s ↦
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
      IsCRCounterexample k H ∧ threePlusCount H = η_min ∧ (strongThreadEdgeSets H).card = s
  have hP₂ : ∃ s, P₂ s := ⟨_, n₁, H₁, Classical.decRel H₁.Adj, hce₁, hη₁, rfl⟩
  let s_min := Nat.find hP₂
  obtain ⟨n₂, H₂, dec₂, hce₂, hη₂, hs₂⟩ := Nat.find_spec hP₂
  have hmin₂ : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      IsCRCounterexample k H → threePlusCount H = η_min →
        s_min ≤ (strongThreadEdgeSets H).card := by
    intro n H instH hceH hηH
    by_contra hlt
    exact Nat.find_min hP₂ (Nat.lt_of_not_ge hlt) ⟨n, H, instH, hceH, hηH, rfl⟩
  -- Upper bound on `∑ E ∈ strongThreadEdgeSets H, E.card` for `(η_min, s_min)` counterexamples
  let B := s_min * (2 * k - 1)
  have hsum_le_B : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      IsCRCounterexample k H → threePlusCount H = η_min →
      (strongThreadEdgeSets H).card = s_min →
      (∑ E ∈ strongThreadEdgeSets H, E.card) ≤ B := by
    intro n H instH hceH hηH hsH
    have hle_each : ∀ E ∈ strongThreadEdgeSets H, E.card ≤ 2 * k - 1 := by
      refine strongThread_card_le_of_stage2 hk hceH ?_
      intro m F instF hceF
      exact ⟨hηH ▸ hmin₁ m F hceF, fun hηF ↦ hsH ▸ hmin₂ m F hceF (hηF.trans hηH)⟩
    calc
      (∑ E ∈ strongThreadEdgeSets H, E.card)
        ≤ ∑ _ ∈ strongThreadEdgeSets H, (2 * k - 1) := Finset.sum_le_sum hle_each
      _ = (strongThreadEdgeSets H).card * (2 * k - 1) := by simp
      _ = B := by rw [hsH]
  -- Stage 3: maximize `L(H) = ∑ E ∈ strongThreadEdgeSets H, E.card` by minimizing `B - L(H)`
  let P₃ : ℕ → Prop := fun d ↦
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
      IsCRCounterexample k H ∧ threePlusCount H = η_min ∧
      (strongThreadEdgeSets H).card = s_min ∧
      B - (∑ E ∈ strongThreadEdgeSets H, E.card) = d
  have hP₃ : ∃ d, P₃ d := ⟨_, n₂, H₂, dec₂, hce₂, hη₂, hs₂, rfl⟩
  let d_min := Nat.find hP₃
  obtain ⟨n₃, H₃, dec₃, hce₃, hη₃, hs₃, hd₃⟩ := Nat.find_spec hP₃
  let L_max := @Finset.sum _ _ _ (@strongThreadEdgeSets _ _ H₃ dec₃) Finset.card
  have hL₃_le_B : L_max ≤ B := @hsum_le_B n₃ H₃ dec₃ hce₃ hη₃ hs₃
  have hmax₃ : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      IsCRCounterexample k H → threePlusCount H = η_min →
      (strongThreadEdgeSets H).card = s_min →
      (∑ E ∈ strongThreadEdgeSets H, E.card) ≤ L_max := by
    intro n H instH hceH hηH hsH
    have hleB := hsum_le_B n H hceH hηH hsH
    have hd_le : d_min ≤ B - ∑ E ∈ strongThreadEdgeSets H, E.card := by
      by_contra hlt
      exact Nat.find_min hP₃ (Nat.lt_of_not_ge hlt) ⟨n, H, instH, hceH, hηH, hsH, rfl⟩
    change B - L_max = d_min at hd₃
    omega
  -- Stage 4: minimize `H.edgeFinset.card` among `(η_min, s_min, L_max)` counterexamples
  let P₄ : ℕ → Prop := fun e ↦
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
      IsCRCounterexample k H ∧ threePlusCount H = η_min ∧
      (strongThreadEdgeSets H).card = s_min ∧
      (∑ E ∈ strongThreadEdgeSets H, E.card) = L_max ∧
      H.edgeFinset.card = e
  have hP₄ : ∃ e, P₄ e := ⟨_, n₃, H₃, dec₃, hce₃, hη₃, hs₃, rfl, rfl⟩
  let e_min := Nat.find hP₄
  obtain ⟨n_k, G_k, dec_k, hce_k, hη_k, hs_k, hL_k, he_k⟩ := Nat.find_spec hP₄
  refine ⟨n_k, G_k, dec_k, hce_k, ?_⟩
  intro n H instH hceH
  refine ⟨hη_k ▸ hmin₁ n H hceH, fun hηH ↦ ?_, fun hηH hsH ↦ ?_, fun hηH hsH hLH ↦ ?_⟩
  · exact hs_k ▸ hmin₂ n H hceH (hηH.trans hη_k)
  · exact hL_k ▸ hmax₃ n H hceH (hηH.trans hη_k) (hsH.trans hs_k)
  · rw [he_k]
    by_contra hlt
    exact Nat.find_min hP₄ (Nat.lt_of_not_ge hlt)
      ⟨n, H, instH, hceH, hηH.trans hη_k, hsH.trans hs_k, hLH.trans hL_k, rfl⟩

/-- Iterative pruning of degree-`≤ 1` vertices from a four-stage optimal counterexample yields a
four-stage optimal counterexample with minimum degree at least `2`. -/
private lemma exists_fourStageOptimal_forall_two_le_degree :
    ∀ (m : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = m →
      {k : ℕ} → 1 ≤ k →
      IsFourStageOptimalCounterexample k G →
      ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
        IsFourStageOptimalCounterexample k H ∧ ∀ w, 2 ≤ H.degree w := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro V _ G _ hm k hk hopt
    by_cases hmin : ∀ w : V, 2 ≤ G.degree w
    · let equiv := (Fintype.equivFin V).symm
      let H : SimpleGraph (Fin (Fintype.card V)) := G.comap equiv
      let iso : H ≃g G := Iso.comap equiv G
      refine ⟨Fintype.card V, H, inferInstance,
        iso_isFourStageOptimalCounterexample iso.symm hopt, fun w ↦ ?_⟩
      rw [← iso.degree_eq w]
      exact hmin (iso w)
    · classical
      push Not at hmin
      obtain ⟨z, hz⟩ := hmin
      have hz1 : G.degree z ≤ 1 := by omega
      let S : Set V := {w : V | w ≠ z}
      have hempty : IsEmpty (G.induce S →g kneserGraph (Fin (2 * k + 1)) k) :=
        ⟨fun f ↦ hopt.1.2.2.false (Classical.choice
          (nonempty_hom_kneserGraph_of_degree_le_one hk hz1 ⟨f⟩))⟩
      have hceS : IsCRCounterexample k (G.induce S) := isCRCounterexample_induce hopt.1 S hempty
      have hcmp := isFourStageOptimal_compare hopt (G.induce S) hceS
      have hη_eq : threePlusCount (G.induce S) = threePlusCount G :=
        le_antisymm (threePlusCount_induce_le G S) hcmp.1
      have hsupp : ∀ {u v : V} (p : G.Walk u v), IsStrongThread G p → ∀ w ∈ p.support, w ∈ S := by
        intro u v p hp w hw
        change w ≠ z
        rintro rfl
        by_cases hwu : w = u
        · have := hp.three_le_degree_fst; subst hwu; omega
        · by_cases hwv : w = v
          · have := hp.three_le_degree_snd; subst hwv; omega
          · obtain ⟨i, hi0, hil, rfl⟩ := mem_walkInternalVerts.mp
              ((mem_walkInternalVerts_iff_of_isPath hp.isPath).mpr ⟨hw, hwu, hwv⟩)
            have := hp.degree_getVert_eq_two hi0 hil
            omega
      obtain ⟨hs_eq, hL_eq⟩ := induce_strongThreadEdgeSets_card_and_sum_eq hη_eq hsupp
      have he_eq : (G.induce S).edgeFinset.card = G.edgeFinset.card :=
        le_antisymm (card_edgeFinset_induce_le G S) (hcmp.2.2.2 hη_eq hs_eq hL_eq)
      have hoptS : IsFourStageOptimalCounterexample k (G.induce S) := by
        refine ⟨hceS, fun n F _ hceF ↦ ?_⟩
        have hF := hopt.2 n F hceF
        rwa [← hη_eq, ← hs_eq, ← hL_eq, ← he_eq] at hF
      have hcard_lt : Fintype.card S < m := by
        rw [← hm]
        exact Fintype.card_subtype_lt (x := z) (by simp [S])
      exact ih (Fintype.card S) hcard_lt (G.induce S) rfl hk hoptS

/-- **Choi's minimal counterexample existence**: if a finite counterexample exists at parameter
`k` (`1 ≤ k`), then there exists a finite simple graph `G₀ : SimpleGraph (Fin n₀)` that is a
four-stage optimal counterexample, is connected, has minimum degree at least `2`, is not a cycle
(`∃ w, 3 ≤ G₀.degree w`), and satisfies the Stage-1 colorability criterion for every finite graph
with fewer `3⁺`-vertices. -/
theorem exists_choi_minimal_counterexample {k : ℕ} (hk : 1 ≤ k)
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hce : IsCRCounterexample k G) :
    ∃ (n₀ : ℕ) (G₀ : SimpleGraph (Fin n₀)) (_ : DecidableRel G₀.Adj),
      IsFourStageOptimalCounterexample k G₀ ∧
      G₀.Connected ∧
      (∀ w, 2 ≤ G₀.degree w) ∧
      (∃ w, 3 ≤ G₀.degree w) ∧
      (∀ {W : Type*} [Fintype W] (R : SimpleGraph W),
        ((2 * k + 1 : ℕ) : ℕ∞) ≤ R.eoddGirth →
        R.maxAverageDegree < 2 + 1 / (k : ℝ) →
        threePlusCount R < threePlusCount G₀ →
        Nonempty (R →g kneserGraph (Fin (2 * k + 1)) k)) := by
  obtain ⟨n_k, G_k, dec_k, hopt_k⟩ := exists_fourStageOptimalCounterexample hk hce
  obtain ⟨n₁, H, decH, hoptH, hminH⟩ :=
    @exists_fourStageOptimal_forall_two_le_degree n_k (Fin n_k) _ G_k dec_k
      (Fintype.card_fin n_k) k hk hopt_k
  classical
  have hex_comp : ∃ C : H.ConnectedComponent,
      IsEmpty (H.induce C.supp →g kneserGraph (Fin (2 * k + 1)) k) := by
    by_contra hall
    push Not at hall
    have hcol : ∀ C : H.ConnectedComponent,
        Nonempty (H.induce C.supp →g kneserGraph (Fin (2 * k + 1)) k) :=
      hall
    exact hoptH.1.2.2.false
      (Classical.choice (nonempty_hom_kneserGraph_of_connectedComponents hcol))
  obtain ⟨C, hemptyC⟩ := hex_comp
  have hceC : IsCRCounterexample k (H.induce C.supp) :=
    isCRCounterexample_induce hoptH.1 C.supp hemptyC
  have hcmp := isFourStageOptimal_compare hoptH (H.induce C.supp) hceC
  have hη_eq : threePlusCount (H.induce C.supp) = threePlusCount H :=
    le_antisymm (threePlusCount_induce_le H C.supp) hcmp.1
  have hsuppC : ∀ {u v : Fin n₁} (p : H.Walk u v),
      IsStrongThread H p → ∀ w ∈ p.support, w ∈ C.supp := by
    intro u v p hp w hw
    obtain ⟨huC, -⟩ :=
      mem_and_three_le_degree_induce_of_threePlusCount_eq hη_eq hp.three_le_degree_fst
    have hreach : H.Reachable u w := p.reachable_of_mem_support p.start_mem_support hw
    rw [ConnectedComponent.mem_supp_iff] at huC ⊢
    exact (ConnectedComponent.eq.mpr hreach.symm).trans huC
  obtain ⟨hs_eq, hL_eq⟩ := induce_strongThreadEdgeSets_card_and_sum_eq hη_eq hsuppC
  have he_eq : (H.induce C.supp).edgeFinset.card = H.edgeFinset.card :=
    le_antisymm (card_edgeFinset_induce_le H C.supp) (hcmp.2.2.2 hη_eq hs_eq hL_eq)
  have hoptC : IsFourStageOptimalCounterexample k (H.induce C.supp) := by
    refine ⟨hceC, fun n F _ hceF ↦ ?_⟩
    have hF := hoptH.2 n F hceF
    rwa [← hη_eq, ← hs_eq, ← hL_eq, ← he_eq] at hF
  have hconnC : (H.induce C.supp).Connected := C.connected_toSimpleGraph
  have hminC : ∀ x : C.supp, 2 ≤ (H.induce C.supp).degree x := by
    intro x
    have hsub : (H.neighborFinset x.1) ⊆
        ((H.induce C.supp).neighborFinset x).map ⟨Subtype.val, Subtype.val_injective⟩ := by
      intro y hy
      have hadj : H.Adj x.1 y := (mem_neighborFinset H x.1 y).mp hy
      have hyC : y ∈ C.supp := by
        have hxC := x.2
        rw [ConnectedComponent.mem_supp_iff] at hxC ⊢
        exact (ConnectedComponent.eq.mpr hadj.symm.reachable).trans hxC
      exact Finset.mem_map.mpr ⟨⟨y, hyC⟩, (mem_neighborFinset _ _ _).mpr hadj, rfl⟩
    calc
      2 ≤ H.degree x.1 := hminH x.1
      _ = (H.neighborFinset x.1).card := (card_neighborFinset_eq_degree _ _).symm
      _ ≤ (((H.induce C.supp).neighborFinset x).map
            ⟨Subtype.val, Subtype.val_injective⟩).card := Finset.card_le_card hsub
      _ = (H.induce C.supp).degree x := by rw [Finset.card_map, card_neighborFinset_eq_degree]
  let equiv₀ := (Fintype.equivFin C.supp).symm
  let G₀ : SimpleGraph (Fin (Fintype.card C.supp)) := (H.induce C.supp).comap equiv₀
  let iso₀ : G₀ ≃g H.induce C.supp := Iso.comap equiv₀ (H.induce C.supp)
  have hopt₀ : IsFourStageOptimalCounterexample k G₀ :=
    iso_isFourStageOptimalCounterexample iso₀.symm hoptC
  have hconn₀ : G₀.Connected := by
    have : Nonempty (Fin (Fintype.card C.supp)) := (Equiv.nonempty_congr equiv₀).mpr hconnC.nonempty
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨w⟩ := hconnC.preconnected (iso₀ a) (iso₀ b)
    have hw' := w.map iso₀.symm.toHom
    simpa using hw'.reachable
  have hmin₀ : ∀ w, 2 ≤ G₀.degree w := fun w ↦ by
    rw [← iso₀.degree_eq w]
    exact hminC (iso₀ w)
  have hthree₀ : ∃ w, 3 ≤ G₀.degree w := by
    by_contra hnone
    push Not at hnone
    have hreg2 : ∀ w, G₀.degree w = 2 := fun w ↦ by
      have h1 := hmin₀ w
      have h2 := hnone w
      omega
    exact hopt₀.1.2.2.false (Classical.choice
      (nonempty_hom_kneserGraph_of_connected_forall_degree_eq_two hk hconn₀ hopt₀.1.1 hreg2))
  exact ⟨Fintype.card C.supp, G₀, inferInstance, hopt₀, hconn₀, hmin₀, hthree₀,
    fun R hog hmad hη ↦ nonempty_hom_kneserGraph_of_threePlusCount_lt hopt₀ R hog hmad hη⟩

private lemma strongThread_end_eq_of_internal_mem_pendentCycle {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} {c : G.Walk v v}
    (hc : c.IsCycle) (hv : 3 ≤ G.degree v)
    (hdeg : ∀ w ∈ c.support, w ≠ v → G.degree w = 2)
    {a b : V} {q : G.Walk a b} (hq : IsStrongThread G q)
    {i : ℕ} (hi0 : 0 < i) (hil : i < q.length) (hmem : q.getVert i ∈ c.support) :
    b = v := by
  have hstep : ∀ m : ℕ, i + m ≤ q.length → q.getVert (i + m) ∈ c.support := by
    intro m
    induction m with
    | zero => intro _; simpa using hmem
    | succ m ih =>
      intro hm
      have hcur : q.getVert (i + m) ∈ c.support := ih (by omega)
      have hdeg_cur : G.degree (q.getVert (i + m)) = 2 :=
        hq.degree_getVert_eq_two (by omega) (by omega)
      have hne_v : q.getVert (i + m) ≠ v := fun h ↦ by subst h; omega
      have hadj : G.Adj (q.getVert (i + m)) (q.getVert (i + m + 1)) :=
        (walk_adj_getVert_succ_and_mem_edges q (j := i + m) (by omega)).1
      have hsub_adj := cycle_toSubgraph_adj_of_degree_eq_two hc hcur
        (hdeg _ hcur hne_v) hadj
      exact c.mem_verts_toSubgraph.mp (c.toSubgraph.edge_vert hsub_adj.symm)
  have hb_mem : b ∈ c.support := by
    have h := hstep (q.length - i) (by omega)
    rwa [show i + (q.length - i) = q.length by omega, Walk.getVert_length] at h
  by_contra hbv
  have hb2 := hdeg b hb_mem hbv
  have hb3 := hq.three_le_degree_snd
  omega

/-- **Choi's structural reductions**: any connected four-stage optimal counterexample `G₀` (`1 ≤ k`)
with minimum degree at least `2` and at least one `3⁺`-vertex contains neither a pendent cycle nor
a `2k`-thread. -/
theorem choi_structural_reduction {V : Type*} [Fintype V] {G₀ : SimpleGraph V}
    [DecidableRel G₀.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hopt : IsFourStageOptimalCounterexample k G₀)
    (hconn : G₀.Connected) (hmin : ∀ w, 2 ≤ G₀.degree w)
    (hthree : ∃ w, 3 ≤ G₀.degree w) :
    ¬ HasPendentCycle G₀ ∧ ¬ ∃ (u v : V) (p : G₀.Walk u v), IsThread G₀ p (2 * k) := by
  classical
  have hnocyc : ¬ HasPendentCycle G₀ := by
    intro hcyc
    obtain ⟨v, c, hc, hv, hdeg⟩ := hasPendentCycle_iff.mp hcyc
    let S : Set V := {w : V | w = v ∨ w ∉ c.support}
    have hempty : IsEmpty (G₀.induce S →g kneserGraph (Fin (2 * k + 1)) k) :=
      ⟨fun f ↦ hopt.1.2.2.false (Classical.choice
        (nonempty_hom_kneserGraph_of_pendentCycle hk hopt.1.1 hc hdeg ⟨f⟩))⟩
    have hceS : IsCRCounterexample k (G₀.induce S) := isCRCounterexample_induce hopt.1 S hempty
    have hcmp := isFourStageOptimal_compare hopt (G₀.induce S) hceS
    have hη_eq : threePlusCount (G₀.induce S) = threePlusCount G₀ :=
      le_antisymm (threePlusCount_induce_le G₀ S) hcmp.1
    have hsupp : ∀ {a b : V} (p : G₀.Walk a b),
        IsStrongThread G₀ p → ∀ w ∈ p.support, w ∈ S := by
      intro a b p hp w hw
      by_contra hw_not
      simp only [S, Set.mem_ofPred_eq, not_or, Classical.not_not] at hw_not
      rcases hw_not with ⟨hwv, hwc⟩
      have hdw2 : G₀.degree w = 2 := hdeg w hwc hwv
      have hwa : w ≠ a := fun h ↦ by have := hp.three_le_degree_fst; subst h; omega
      have hwb : w ≠ b := fun h ↦ by have := hp.three_le_degree_snd; subst h; omega
      obtain ⟨i, hi0, hil, rfl⟩ := mem_walkInternalVerts.mp
        ((mem_walkInternalVerts_iff_of_isPath hp.isPath).mpr ⟨hw, hwa, hwb⟩)
      have hbv : b = v :=
        strongThread_end_eq_of_internal_mem_pendentCycle hc hv hdeg hp hi0 hil hwc
      have hav : a = v := by
        have hi_rev0 : 0 < p.length - i := by omega
        have hi_revl : p.length - i < p.reverse.length := by rw [Walk.length_reverse]; omega
        have hmem_rev : p.reverse.getVert (p.length - i) ∈ c.support := by
          rw [Walk.getVert_reverse, show p.length - (p.length - i) = i by omega]
          exact hwc
        exact strongThread_end_eq_of_internal_mem_pendentCycle hc hv hdeg hp.reverse
          hi_rev0 hi_revl hmem_rev
      exact hp.ne (hav.trans hbv.symm)
    obtain ⟨hs_eq, hL_eq⟩ := induce_strongThreadEdgeSets_card_and_sum_eq hη_eq hsupp
    cases c with
    | nil => exact hc.ne_nil rfl
    | @cons _ y _ hadj_vy q =>
      have hyv : y ≠ v := (G₀.ne_of_adj hadj_vy).symm
      have hy_supp : y ∈ (Walk.cons hadj_vy q).support := by simp
      have hy_notS : y ∉ S := by
        simp only [S, Set.mem_ofPred_eq, not_or, Classical.not_not]
        exact ⟨hyv, hy_supp⟩
      have he_lt : (G₀.induce S).edgeFinset.card < G₀.edgeFinset.card :=
        card_edgeFinset_induce_lt_of_adj_notMem hadj_vy hy_notS
      have he_ge := hcmp.2.2.2 hη_eq hs_eq hL_eq
      omega
  refine ⟨hnocyc, ?_⟩
  rintro ⟨u, v, p, hp⟩
  obtain ⟨a, b, T, hT, -, hlen⟩ :=
    exists_strongThread_extending_of_isThread hconn hmin hthree hnocyc hp (by omega)
  have hmem : T.edges.toFinset ∈ strongThreadEdgeSets G₀ := hT.mem_strongThreadEdgeSets
  have hle := card_le_two_mul_sub_one_of_mem_strongThreadEdgeSets hk hopt hmem
  rw [hT.card_edges_eq_length] at hle
  omega

end ChoiMinimalCounterexample

end Papers.arxiv_2608_15257
