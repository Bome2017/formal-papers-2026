module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned, Valentin Clarisse,
   "Kruskal-style algorithm for Boltzmann equation molecule reduction", arXiv:2609.38061,
   https://arxiv.org/abs/2609.38061v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38061.KruskalCutting

/-!
# The UP and DOWN Cutting Algorithms

This module formalizes the upside-down duality `Molecule.reverse`, structural degree/child
invariants for `noTopFixedEnd` and `noBottomFixedEnd` molecules, and the constructive `UP` and
`DOWN` cutting traces (`UpTrace`, `DownTrace`, `[DHM25a, Definition 12.1]`).

## Main declarations

* `Molecule.reverse`: upside-down reversal of a molecule swapping `edgeChild`/`edgeParent` and
  reversing layers and particle-line chains, preserving `bondGraph` and `degree`.
* `Molecule.no_child_of_not_topFixed_degree_eq_two`,
  `Molecule.eq_of_parentDigraph_adj_of_not_topFixed_degree_eq_three`: edge-budget lemmas limiting
  children of degree-2 and degree-3 atoms without top fixed ends.
* `UpBlockTrace`, `UpTrace`, `UpTrace.cuttingTrace`, `UpTrace.exists_exhaustive`: faithful `UP`
  algorithm reducing any `noTopFixedEnd` molecule to a Kruskal spanning forest (and spanning tree
  when connected).
* `DownTrace`, `DownTrace.cuttingTrace`, `DownTrace.exists_exhaustive`: dual `DOWN` algorithm on
  `noBottomFixedEnd` molecules via `Molecule.reverse`.

## Source correspondence

* Section 1 & Section 3.3 (`main.tex` lines 1157–1272, 4625–4653, 5209): `UpTrace`,
  `DownTrace`, `Molecule.reverse`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_38061

open Set Relation
open scoped Graph

namespace Molecule

/-! ### Upside-down reversal `Molecule.reverse` -/

section Reverse

variable {α β : Type*}

private lemma isParticleEdgeChain_reverse {α β : Type*}
    (edgeChild edgeParent : β → Option α) (L : List β)
    (h : IsParticleEdgeChain edgeChild edgeParent L) :
    IsParticleEdgeChain edgeParent edgeChild L.reverse := by
  refine ⟨List.reverse_ne_nil_iff.mpr h.1, ?_⟩
  rcases h.2 with ⟨e, rfl, hc, hp⟩ | ⟨hhead, hlast, hchain, hinc⟩
  · left; exact ⟨e, rfl, hp, hc⟩
  · right
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hne
      have hne0 : L ≠ [] := List.reverse_ne_nil_iff.mp hne
      rw [List.head_reverse hne]
      exact hlast hne0
    · intro hne
      have hne0 : L ≠ [] := List.reverse_ne_nil_iff.mp hne
      rw [List.getLast_reverse hne]
      exact hhead hne0
    · rw [List.isChain_reverse]
      exact hchain.imp (fun x y ⟨a, hp, hc⟩ ↦ ⟨a, hc, hp⟩)
    · intro e he
      rw [List.mem_reverse] at he
      exact (hinc e he).symm

/-- Upside-down reversal of a molecule `M`: swaps `edgeChild` and `edgeParent`, reverses layers via
`ℓ ↦ maxLayer + minLayer - ℓ`, reverses particle-line chains, and drops `initialLinks` (since
bottom ends become top ends). -/
noncomputable def reverse (M : Molecule α β) : Molecule α β where
  atoms := M.atoms
  edges := M.edges
  minLayer := M.minLayer
  maxLayer := M.maxLayer
  minLayer_le_maxLayer := M.minLayer_le_maxLayer
  layer a := M.maxLayer + M.minLayer - M.layer a
  layer_mem_Icc a ha := by
    have h := M.layer_mem_Icc a ha
    omega
  edgeChild := M.edgeParent
  edgeParent := M.edgeChild
  edgeFixed := M.edgeFixed
  edgeChild_mem e he a ha := M.edgeParent_mem e he a ha
  edgeParent_mem e he a ha := M.edgeChild_mem e he a ha
  bond_not_fixed e he hc hp := M.bond_not_fixed e he hp hc
  emptyEnd_free e he hc hp := M.emptyEnd_free e he hp hc
  ncard_topEdges := M.ncard_bottomEdges
  ncard_bottomEdges := M.ncard_topEdges
  parentDigraph_isAcyclic := by
    have hD : (⟨fun x y ↦ x ∈ M.atoms ∧ y ∈ M.atoms ∧
        ∃ e ∈ M.edges, M.edgeParent e = some x ∧ M.edgeChild e = some y⟩ : Digraph α) =
        M.parentDigraph.reverse := by
      ext x y
      simp only [Digraph.reverse_adj, parentDigraph_adj_iff]
      tauto
    rw [hD]
    exact Digraph.isAcyclic_reverse_iff.mpr M.parentDigraph_isAcyclic
  layer_le_of_bond e he c p hc hp := by
    have h1 := M.layer_mem_Icc c (M.edgeParent_mem e he c hc)
    have h2 := M.layer_mem_Icc p (M.edgeChild_mem e he p hp)
    have hle := M.layer_le_of_bond e he p c hp hc
    omega
  particleLines := by
    classical
    exact M.particleLines.image (fun p ↦
      ⟨p.edges.reverse, M.maxLayer + M.minLayer - p.upperLayer,
        M.maxLayer + M.minLayer - p.lowerLayer⟩)
  particleLines_valid q hq := by
    classical
    rw [Finset.mem_image] at hq
    obtain ⟨p, hpM, rfl⟩ := hq
    obtain ⟨hpE, hp_nd, hp_chain, hmin_p, hlu_p, hmax_p, hlayer_p⟩ := M.particleLines_valid p hpM
    refine ⟨fun e he ↦ hpE e (List.mem_reverse.mp he), List.nodup_reverse.mpr hp_nd,
      isParticleEdgeChain_reverse M.edgeChild M.edgeParent p.edges hp_chain,
      by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
      fun a ⟨e, he, hinc⟩ ↦ ?_⟩
    have heM := hpE e (List.mem_reverse.mp he)
    have haM : a ∈ M.atoms := by
      rcases hinc with hp | hc
      · exact M.edgeParent_mem e heM a hp
      · exact M.edgeChild_mem e heM a hc
    have hIcc := M.layer_mem_Icc a haM
    have hlu := hlayer_p a ⟨e, List.mem_reverse.mp he, hinc.symm⟩
    dsimp only at *
    omega
  edge_mem_unique_particleLine e he := by
    classical
    obtain ⟨p, ⟨hpM, hep⟩, hp_uniq⟩ := M.edge_mem_unique_particleLine e he
    refine ⟨⟨p.edges.reverse, M.maxLayer + M.minLayer - p.upperLayer,
      M.maxLayer + M.minLayer - p.lowerLayer⟩, ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_image.mpr ⟨p, hpM, rfl⟩
    · exact List.mem_reverse.mpr hep
    · intro q ⟨hq_im, heq⟩
      rw [Finset.mem_image] at hq_im
      obtain ⟨p', hp'M, rfl⟩ := hq_im
      have hep' : e ∈ p'.edges := List.mem_reverse.mp heq
      rw [hp_uniq p' ⟨hp'M, hep'⟩]
  initialLinks := ∅
  initialLinks_valid _ h := False.elim (Finset.notMem_empty _ h)

@[simp]
theorem reverse_atoms (M : Molecule α β) : M.reverse.atoms = M.atoms := rfl

@[simp]
theorem reverse_edges (M : Molecule α β) : M.reverse.edges = M.edges := rfl

@[simp]
theorem reverse_edgeChild (M : Molecule α β) : M.reverse.edgeChild = M.edgeParent := rfl

@[simp]
theorem reverse_edgeParent (M : Molecule α β) : M.reverse.edgeParent = M.edgeChild := rfl

@[simp]
theorem reverse_edgeFixed (M : Molecule α β) : M.reverse.edgeFixed = M.edgeFixed := rfl

@[simp]
theorem reverse_bonds (M : Molecule α β) : M.reverse.bonds = M.bonds := by
  ext e; simp [mem_bonds_iff, and_comm]

@[simp]
theorem reverse_bondGraph (M : Molecule α β) : M.reverse.bondGraph = M.bondGraph := by
  refine Graph.ext rfl fun e x y ↦ ?_
  rw [bondGraph_isLink_iff, bondGraph_isLink_iff]
  simp only [reverse_edges, reverse_edgeChild, reverse_edgeParent]
  constructor <;> rintro ⟨he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact ⟨he, Or.inr ⟨h2, h1⟩⟩
  · exact ⟨he, Or.inl ⟨h2, h1⟩⟩
  · exact ⟨he, Or.inr ⟨h2, h1⟩⟩
  · exact ⟨he, Or.inl ⟨h2, h1⟩⟩

@[simp]
theorem reverse_parentDigraph (M : Molecule α β) :
    M.reverse.parentDigraph = M.parentDigraph.reverse := by
  ext x y
  simp only [parentDigraph_adj_iff, reverse_atoms, reverse_edges, reverse_edgeChild,
    reverse_edgeParent, Digraph.reverse_adj]
  constructor
  · rintro ⟨hx, hy, e, he, hc, hp⟩
    exact ⟨hy, hx, e, he, hp, hc⟩
  · rintro ⟨hy, hx, e, he, hp, hc⟩
    exact ⟨hx, hy, e, he, hc, hp⟩

@[simp]
theorem reverse_incidentEdges [DecidableEq α] (M : Molecule α β) (a : α) :
    M.reverse.incidentEdges a = M.incidentEdges a := by
  ext e; simp [mem_incidentEdges_iff, or_comm]

@[simp]
theorem reverse_degree [DecidableEq α] (M : Molecule α β) (a : α) :
    M.reverse.degree a = M.degree a := by
  have hnf : M.reverse.nonFixedIncidentEdges a = M.nonFixedIncidentEdges a := by
    ext e; simp [mem_nonFixedIncidentEdges_iff]
  rw [degree_def, degree_def, hnf]

@[simp]
theorem reverse_removedBonds [DecidableEq α] (M : Molecule α β) (S : Finset α) :
    M.reverse.removedBonds S = M.removedBonds S := by
  ext e; simp [mem_removedBonds_iff, or_comm, and_comm]

theorem reverse_noTopFixedEnd_iff (M : Molecule α β) :
    M.reverse.noTopFixedEnd ↔ M.noBottomFixedEnd := by
  simp only [noTopFixedEnd_def, noBottomFixedEnd_def, isTopFixedEnd_def, isBottomFixedEnd_def,
    reverse_edges, reverse_edgeChild, reverse_edgeParent, reverse_edgeFixed]
  constructor <;> intro h e a ⟨h1, h2, h3, h4⟩ <;> exact h e a ⟨h1, h3, h2, h4⟩

theorem reverse_noBottomFixedEnd_iff (M : Molecule α β) :
    M.reverse.noBottomFixedEnd ↔ M.noTopFixedEnd := by
  simp only [noTopFixedEnd_def, noBottomFixedEnd_def, isTopFixedEnd_def, isBottomFixedEnd_def,
    reverse_edges, reverse_edgeChild, reverse_edgeParent, reverse_edgeFixed]
  constructor <;> intro h e a ⟨h1, h2, h3, h4⟩ <;> exact h e a ⟨h1, h3, h2, h4⟩

@[simp]
theorem reverse_descendants (M : Molecule α β) (n : α) :
    M.reverse.descendants n = M.ancestors n := by
  ext m
  have hrev : M.parentDigraph.reverse.Adj = fun x y ↦ M.parentDigraph.Adj y x := by
    ext x y; exact Digraph.reverse_adj M.parentDigraph x y
  simp only [mem_descendants_iff, mem_ancestors_iff, reverse_atoms, reverse_parentDigraph,
    hrev, reflTransGen_swap]

@[simp]
theorem reverse_ancestors (M : Molecule α β) (n : α) :
    M.reverse.ancestors n = M.descendants n := by
  ext m
  have hrev : M.parentDigraph.reverse.Adj = fun x y ↦ M.parentDigraph.Adj y x := by
    ext x y; exact Digraph.reverse_adj M.parentDigraph x y
  simp only [mem_descendants_iff, mem_ancestors_iff, reverse_atoms, reverse_parentDigraph,
    hrev, reflTransGen_swap]

end Reverse

/-! ### Edge-budget invariants for fixed-end-free atoms and connected downward sets -/

section EdgeBudgetAndOrder

variable {α β : Type*}

/-- If atom `a ∈ M.atoms` has no top fixed end, every fixed end at `a` is a bottom edge, leaving at
least `2` non-fixed edges (`M.degree a ≥ 2`) and bounding `(M.fixedEndsAt a).card ≤ 2`. -/
theorem fixedEndsAt_subset_bottomEdges [DecidableEq α] (M : Molecule α β) {a : α}
    (hnoTop : ∀ e, ¬ M.isTopFixedEnd e a) :
    M.fixedEndsAt a ⊆ M.edges.filter (fun e ↦ M.edgeParent e = some a) := by
  intro e he
  rw [mem_fixedEndsAt_iff] at he
  obtain ⟨heM, hce | hpe, hfix⟩ := he
  · cases hpe0 : M.edgeParent e with
    | none => exact False.elim (hnoTop e ⟨heM, hce, hpe0, hfix⟩)
    | some p =>
      exact False.elim (by
        simpa [hfix] using M.bond_not_fixed e heM (by simp [hce]) (by simp [hpe0]))
  · exact Finset.mem_filter.mpr ⟨heM, hpe⟩

theorem degree_ge_two_of_not_topFixed [DecidableEq α] (M : Molecule α β) {a : α}
    (ha : a ∈ M.atoms) (hnoTop : ∀ e, ¬ M.isTopFixedEnd e a) : 2 ≤ M.degree a := by
  have hsub := M.fixedEndsAt_subset_bottomEdges hnoTop
  have hle : (M.fixedEndsAt a).card ≤ 2 := by
    calc (M.fixedEndsAt a).card
        ≤ (M.edges.filter (fun e ↦ M.edgeParent e = some a)).card := Finset.card_le_card hsub
      _ = 2 := M.card_bottomEdges ha
  have hsum := M.degree_add_card_fixedEndsAt ha
  omega

/-- If atom `a ∈ M.atoms` has no top fixed end and `M.degree a = 2`, both bottom edges of `a` are
fixed ends, so `a` has no children in `M.parentDigraph`. -/
theorem no_child_of_not_topFixed_degree_eq_two [DecidableEq α] (M : Molecule α β) {a : α}
    (ha : a ∈ M.atoms) (hnoTop : ∀ e, ¬ M.isTopFixedEnd e a) (hdeg : M.degree a = 2) :
    ∀ c, ¬ M.parentDigraph.Adj c a := by
  have hsub := M.fixedEndsAt_subset_bottomEdges hnoTop
  have hsum := M.degree_add_card_fixedEndsAt ha
  have hcard : (M.fixedEndsAt a).card = 2 := by omega
  have heq : M.fixedEndsAt a = M.edges.filter (fun e ↦ M.edgeParent e = some a) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, M.card_bottomEdges ha])
  intro c hc
  rw [parentDigraph_adj_iff] at hc
  obtain ⟨_, _, e, heM, hce, hpe⟩ := hc
  have he_fix : e ∈ M.fixedEndsAt a := by rw [heq]; exact Finset.mem_filter.mpr ⟨heM, hpe⟩
  rw [mem_fixedEndsAt_iff] at he_fix
  have hbf := M.bond_not_fixed e heM (by simp [hce]) (by simp [hpe])
  rw [he_fix.2.2] at hbf
  cases hbf

/-- If atom `a ∈ M.atoms` has no top fixed end and `M.degree a = 3`, `a` has at most one child in
`M.parentDigraph`. -/
theorem eq_of_parentDigraph_adj_of_not_topFixed_degree_eq_three [DecidableEq α] (M : Molecule α β)
    {a : α} (ha : a ∈ M.atoms) (hnoTop : ∀ e, ¬ M.isTopFixedEnd e a) (hdeg : M.degree a = 3)
    {c₁ c₂ : α} (hc₁ : M.parentDigraph.Adj c₁ a) (hc₂ : M.parentDigraph.Adj c₂ a) :
    c₁ = c₂ := by
  classical
  have hsub := M.fixedEndsAt_subset_bottomEdges hnoTop
  have hsum := M.degree_add_card_fixedEndsAt ha
  have hfix_card : (M.fixedEndsAt a).card = 1 := by omega
  obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hfix_card
  have he₀_mem : e₀ ∈ M.edges.filter (fun e ↦ M.edgeParent e = some a) :=
    hsub (he₀ ▸ Finset.mem_singleton_self e₀)
  have he₀_fix : M.edgeFixed e₀ = true :=
    (mem_fixedEndsAt_iff.mp (he₀ ▸ Finset.mem_singleton_self e₀)).2.2
  rw [parentDigraph_adj_iff] at hc₁ hc₂
  obtain ⟨_, _, e₁, he₁M, hc₁e, hp₁e⟩ := hc₁
  obtain ⟨_, _, e₂, he₂M, hc₂e, hp₂e⟩ := hc₂
  have hbot : (M.edges.filter (fun e ↦ M.edgeParent e = some a)).card = 2 := M.card_bottomEdges ha
  have he₁_ne_e₀ : e₁ ≠ e₀ := by
    rintro rfl
    have hbf := M.bond_not_fixed e₁ he₁M (by simp [hc₁e]) (by simp [hp₁e])
    rw [he₀_fix] at hbf; cases hbf
  have he₂_ne_e₀ : e₂ ≠ e₀ := by
    rintro rfl
    have hbf := M.bond_not_fixed e₂ he₂M (by simp [hc₂e]) (by simp [hp₂e])
    rw [he₀_fix] at hbf; cases hbf
  have hcard_sdiff : ((M.edges.filter (fun e ↦ M.edgeParent e = some a)) \ {e₀}).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr he₀_mem),
      Finset.card_singleton, hbot]
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcard_sdiff
  have he₁_sdiff : e₁ ∈ (M.edges.filter (fun e ↦ M.edgeParent e = some a)) \ {e₀} :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨he₁M, hp₁e⟩, Finset.notMem_singleton.mpr he₁_ne_e₀⟩
  have he₂_sdiff : e₂ ∈ (M.edges.filter (fun e ↦ M.edgeParent e = some a)) \ {e₀} :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨he₂M, hp₂e⟩, Finset.notMem_singleton.mpr he₂_ne_e₀⟩
  rw [hb, Finset.mem_singleton] at he₁_sdiff he₂_sdiff
  have heq_e : e₁ = e₂ := he₁_sdiff.trans he₂_sdiff.symm
  rw [heq_e, hc₂e, Option.some.injEq] at hc₁e
  exact hc₁e.symm

/-- Any atom `a ∈ M.atoms` with `M.noBottomFixedEnd` has `2 ≤ M.degree a`. -/
theorem degree_ge_two_of_noBottomFixedEnd [DecidableEq α] (M : Molecule α β)
    (hnoBot : M.noBottomFixedEnd) {a : α} (ha : a ∈ M.atoms) : 2 ≤ M.degree a := by
  rw [← M.reverse_degree a]
  exact M.reverse.degree_ge_two_of_not_topFixed (by simpa using ha)
    (fun e ↦ (M.reverse_noTopFixedEnd_iff.mpr hnoBot) e a)

/-- Any degree-2 atom in a `noBottomFixedEnd` molecule has no parents in `M.parentDigraph`. -/
theorem no_parent_of_noBottomFixedEnd_degree_eq_two [DecidableEq α] (M : Molecule α β)
    (hnoBot : M.noBottomFixedEnd) {a : α} (ha : a ∈ M.atoms) (hdeg : M.degree a = 2) :
    ∀ p, ¬ M.parentDigraph.Adj a p := by
  have h := M.reverse.no_child_of_not_topFixed_degree_eq_two (by simpa using ha)
    (fun e ↦ (M.reverse_noTopFixedEnd_iff.mpr hnoBot) e a) (by simpa using hdeg)
  intro p hp
  exact h p (by simpa [reverse_parentDigraph] using hp)

/-- `M.descendants n` is downward-closed in `M.parentDigraph`. -/
theorem descendants_downwardClosed (M : Molecule α β) (n : α) :
    ∀ c p, p ∈ M.descendants n → M.parentDigraph.Adj c p → c ∈ M.descendants n :=
  fun _ _ hp hcp ↦ mem_descendants_of_adj hp hcp

/-- `M.ancestors n` is upward-closed in `M.parentDigraph`. -/
theorem ancestors_upwardClosed (M : Molecule α β) (n : α) :
    ∀ c p, c ∈ M.ancestors n → M.parentDigraph.Adj c p → p ∈ M.ancestors n :=
  fun _ _ hc hcp ↦ mem_ancestors_of_adj hc hcp

/-- `M.descendants n` induces a connected subgraph of `M.bondGraph` whenever `n ∈ M.atoms`. -/
theorem descendants_induce_connected (M : Molecule α β) {n : α} (hn : n ∈ M.atoms) :
    (M.bondGraph.induce (M.descendants n : Set α)).Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨n, Finset.mem_coe.mpr (mem_descendants_self hn)⟩, fun x y hx hy ↦ ?_⟩
  have hreach_to_n : ∀ {z : α}, z ∈ M.descendants n →
      (M.bondGraph.induce (M.descendants n : Set α)).Reachable z n := by
    intro z hz
    obtain ⟨hzM, htr⟩ := mem_descendants_iff.mp hz
    clear hz hzM
    induction htr using ReflTransGen.head_induction_on with
    | refl => exact Graph.Reachable.refl (Finset.mem_coe.mpr (mem_descendants_self hn))
    | @head a b hab hbn ih =>
      have ha_mem : a ∈ M.descendants n :=
        mem_descendants_iff.mpr ⟨(M.parentDigraph_adj_iff.mp hab).1, ReflTransGen.head hab hbn⟩
      have hb_mem : b ∈ M.descendants n :=
        mem_descendants_iff.mpr ⟨(M.parentDigraph_adj_iff.mp hab).2.1, hbn⟩
      obtain ⟨e, he⟩ := M.bondGraph_adj_of_parentDigraph hab
      have hl : (M.bondGraph.induce (M.descendants n : Set α)).IsLink e a b :=
        (Graph.induce_isLink ..).mpr ⟨he, ha_mem, hb_mem⟩
      exact hl.reachable.trans ih
  exact (hreach_to_n (Finset.mem_coe.mp hx)).trans (hreach_to_n (Finset.mem_coe.mp hy)).symm

/-- Inducing on `A ∪ B` is connected whenever `A` and `B` induce connected subgraphs joined by an
edge `M.bondGraph.Adj a b` with `a ∈ A`, `b ∈ B`. -/
theorem induce_union_connected_of_adj [DecidableEq α] (M : Molecule α β) {A B : Finset α}
    (hA : (M.bondGraph.induce (A : Set α)).Connected)
    (hB : (M.bondGraph.induce (B : Set α)).Connected)
    {a b : α} (ha : a ∈ A) (hb : b ∈ B) (hadj : M.bondGraph.Adj a b) :
    (M.bondGraph.induce ((A ∪ B : Finset α) : Set α)).Connected := by
  rw [Graph.connected_iff_forall_reachable] at hA hB ⊢
  refine ⟨⟨a, by simp [ha]⟩, fun x y hx hy ↦ ?_⟩
  have hleA : M.bondGraph.induce (A : Set α) ≤ M.bondGraph.induce ((A ∪ B : Finset α) : Set α) :=
    ⟨Finset.coe_subset.mpr Finset.subset_union_left, fun _ _ _ h ↦
      (Graph.induce_isLink ..).mpr
        ⟨h.1, Finset.mem_coe.mpr (Finset.mem_union_left B h.2.1),
          Finset.mem_coe.mpr (Finset.mem_union_left B h.2.2)⟩⟩
  have hleB : M.bondGraph.induce (B : Set α) ≤ M.bondGraph.induce ((A ∪ B : Finset α) : Set α) :=
    ⟨Finset.coe_subset.mpr Finset.subset_union_right, fun _ _ _ h ↦
      (Graph.induce_isLink ..).mpr
        ⟨h.1, Finset.mem_coe.mpr (Finset.mem_union_right A h.2.1),
          Finset.mem_coe.mpr (Finset.mem_union_right A h.2.2)⟩⟩
  have hab : (M.bondGraph.induce ((A ∪ B : Finset α) : Set α)).Reachable a b := by
    obtain ⟨e, he⟩ := hadj
    exact ((Graph.induce_isLink ..).mpr ⟨he, by simp [ha], by simp [hb]⟩).reachable
  have hreach_a : ∀ z ∈ ((A ∪ B : Finset α) : Set α),
      (M.bondGraph.induce ((A ∪ B : Finset α) : Set α)).Reachable a z := by
    rintro z hz
    rw [Finset.coe_union, Set.mem_union] at hz
    rcases hz with hzA | hzB
    · exact (hA.2 ha hzA).mono hleA
    · exact hab.trans ((hB.2 hb hzB).mono hleB)
  exact (hreach_a x hx).symm.trans (hreach_a y hy)

end EdgeBudgetAndOrder

end Molecule

/-! ### `UP` cutting algorithm (`[DHM25a, Definition 12.1]`) -/

section UpAlgorithm

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Step-3 inner cutting execution inside fixed descendant block `S₀` (`UP` Step 3): repeatedly
pick a highest remaining atom `m ∈ M.atoms ∩ S₀` and cut `{m, m'}` if `deg m = 3` and an
adjacent remaining atom `m'` has `deg m' = 3`, or `{m}` otherwise, until `M.atoms ∩ S₀ = ∅`. -/
inductive UpBlockTrace :
    Molecule α β → Finset α → Graph α β → List (Finset α) → Graph α β → Prop
  | done (M : Molecule α β) (S₀ : Finset α) (G : Graph α β)
      (hdone : M.atoms ∩ S₀ = ∅) : UpBlockTrace M S₀ G [] G
  | stepSingle (M : Molecule α β) (S₀ : Finset α) (G : Graph α β) (m : α)
      (hm : m ∈ M.atoms ∩ S₀)
      (hhighest : ∀ x ∈ M.atoms ∩ S₀, ¬ M.parentDigraph.Adj m x)
      (hnotPair : ¬ (M.degree m = 3 ∧ ∃ m' ∈ M.atoms, M.degree m' = 3 ∧
        (M.parentDigraph.Adj m' m ∨ M.parentDigraph.Adj m m')))
      (K : Finset β) (hKsub : K ⊆ M.removedBonds {m})
      (hKdisj : Disjoint E(G) (K : Set β))
      (hKforest : (augmentGraph G M (K : Set β) hKdisj).IsForest)
      (hKmax : ∀ e ∈ M.removedBonds {m} \ K,
        ∀ hKins : Disjoint E(G) ((insert e K : Finset β) : Set β),
          ¬ (augmentGraph G M ((insert e K : Finset β) : Set β) hKins).IsForest)
      (rest : List (Finset α)) (G_final : Graph α β)
      (htail : UpBlockTrace (M.cutAtoms {m}) S₀
        (augmentGraph G M (K : Set β) hKdisj) rest G_final) :
      UpBlockTrace M S₀ G ({m} :: rest) G_final
  | stepPairChild (M : Molecule α β) (S₀ : Finset α) (G : Graph α β) (m m' : α)
      (hm : m ∈ M.atoms ∩ S₀)
      (hhighest : ∀ x ∈ M.atoms ∩ S₀, ¬ M.parentDigraph.Adj m x)
      (hdegm : M.degree m = 3)
      (hm' : m' ∈ M.atoms) (hadj : M.parentDigraph.Adj m' m) (hdegm' : M.degree m' = 3)
      (K : Finset β) (hKsub : K ⊆ M.removedBonds {m, m'})
      (hKdisj : Disjoint E(G) (K : Set β))
      (hKforest : (augmentGraph G M (K : Set β) hKdisj).IsForest)
      (hKmax : ∀ e ∈ M.removedBonds {m, m'} \ K,
        ∀ hKins : Disjoint E(G) ((insert e K : Finset β) : Set β),
          ¬ (augmentGraph G M ((insert e K : Finset β) : Set β) hKins).IsForest)
      (rest : List (Finset α)) (G_final : Graph α β)
      (htail : UpBlockTrace (M.cutAtoms {m, m'}) S₀
        (augmentGraph G M (K : Set β) hKdisj) rest G_final) :
      UpBlockTrace M S₀ G ({m, m'} :: rest) G_final
  | stepPairParent (M : Molecule α β) (S₀ : Finset α) (G : Graph α β) (m m' : α)
      (hm : m ∈ M.atoms ∩ S₀)
      (hhighest : ∀ x ∈ M.atoms ∩ S₀, ¬ M.parentDigraph.Adj m x)
      (hdegm : M.degree m = 3)
      (hm' : m' ∈ M.atoms) (hadj : M.parentDigraph.Adj m m') (hdegm' : M.degree m' = 3)
      (K : Finset β) (hKsub : K ⊆ M.removedBonds {m, m'})
      (hKdisj : Disjoint E(G) (K : Set β))
      (hKforest : (augmentGraph G M (K : Set β) hKdisj).IsForest)
      (hKmax : ∀ e ∈ M.removedBonds {m, m'} \ K,
        ∀ hKins : Disjoint E(G) ((insert e K : Finset β) : Set β),
          ¬ (augmentGraph G M ((insert e K : Finset β) : Set β) hKins).IsForest)
      (rest : List (Finset α)) (G_final : Graph α β)
      (htail : UpBlockTrace (M.cutAtoms {m, m'}) S₀
        (augmentGraph G M (K : Set β) hKdisj) rest G_final) :
      UpBlockTrace M S₀ G ({m, m'} :: rest) G_final

/-- Full `UP` cutting execution (`[DHM25a, Definition 12.1]`): cut degree-2 atoms until none remain
(Step 1), then pick a lowest remaining degree-3 atom `n` (or lowest atom if none) (Step 2) and
exhaust `S_n = M.descendants n` via `UpBlockTrace` (Step 3), repeating until `M.atoms = ∅`. -/
inductive UpTrace : Molecule α β → Graph α β → List (Finset α) → Graph α β → Prop
  | nil (M : Molecule α β) (G : Graph α β) (hempty : M.atoms = ∅) : UpTrace M G [] G
  | cutDegTwo (M : Molecule α β) (G : Graph α β) (n : α)
      (hn : n ∈ M.atoms) (hdeg : M.degree n = 2)
      (K : Finset β) (hKsub : K ⊆ M.removedBonds {n})
      (hKdisj : Disjoint E(G) (K : Set β))
      (hKforest : (augmentGraph G M (K : Set β) hKdisj).IsForest)
      (hKmax : ∀ e ∈ M.removedBonds {n} \ K,
        ∀ hKins : Disjoint E(G) ((insert e K : Finset β) : Set β),
          ¬ (augmentGraph G M ((insert e K : Finset β) : Set β) hKins).IsForest)
      (rest : List (Finset α)) (G_final : Graph α β)
      (htail : UpTrace (M.cutAtoms {n}) (augmentGraph G M (K : Set β) hKdisj) rest G_final) :
      UpTrace M G ({n} :: rest) G_final
  | cutBlock (M : Molecule α β) (G : Graph α β) (n : α)
      (hno2 : ∀ a ∈ M.atoms, M.degree a ≠ 2)
      (hn : n ∈ M.atoms)
      (hchoice :
        (M.degree n = 3 ∧
          ∀ a ∈ M.atoms, M.degree a = 3 → ¬ TransGen M.parentDigraph.Adj a n) ∨
        ((∀ a ∈ M.atoms, M.degree a ≠ 3) ∧
          ∀ a ∈ M.atoms, ¬ TransGen M.parentDigraph.Adj a n))
      (steps_b rest : List (Finset α)) (G_mid G_final : Graph α β)
      (hblock : UpBlockTrace M (M.descendants n) G steps_b G_mid)
      (htail : UpTrace (residualMolecule M steps_b) G_mid rest G_final) :
      UpTrace M G (steps_b ++ rest) G_final

/-- Associativity of `residualMolecule` over list concatenation. -/
theorem residualMolecule_append (M : Molecule α β) (s₁ s₂ : List (Finset α)) :
    residualMolecule M (s₁ ++ s₂) = residualMolecule (residualMolecule M s₁) s₂ := by
  induction s₁ generalizing M with
  | nil => rfl
  | cons a t ih => rw [List.cons_append, residualMolecule_cons, residualMolecule_cons, ih]

/-- Concatenation of two `CuttingTrace`s produces a valid `CuttingTrace`. -/
theorem cuttingTrace_append {M : Molecule α β} {G G_mid G_final : Graph α β}
    {s₁ s₂ : List (Finset α)} (h₁ : CuttingTrace M G s₁ G_mid)
    (h₂ : CuttingTrace (residualMolecule M s₁) G_mid s₂ G_final) :
    CuttingTrace M G (s₁ ++ s₂) G_final := by
  induction h₁ with
  | nil => simpa using h₂
  | cons M G S rest K hKsub hKdisj hKforest hKmax G_mid htail ih =>
    exact CuttingTrace.cons M G S (rest ++ s₂) K hKsub hKdisj hKforest hKmax G_final (ih h₂)

/-- Every `UpBlockTrace` induces a valid `CuttingTrace` unconditionally. -/
theorem UpBlockTrace.toCuttingTrace {M : Molecule α β} {S₀ : Finset α}
    {G G_final : Graph α β} {steps : List (Finset α)}
    (hb : UpBlockTrace M S₀ G steps G_final) :
    CuttingTrace M G steps G_final := by
  induction hb with
  | done M S₀ G _ => exact CuttingTrace.nil M G
  | stepSingle M S₀ G m _ _ _ K hKsub hKdisj hKforest hKmax rest G_final _ ih =>
    exact CuttingTrace.cons M G {m} rest K hKsub hKdisj hKforest hKmax G_final ih
  | stepPairChild M S₀ G m m' _ _ _ _ _ _ K hKsub hKdisj hKforest hKmax rest G_final _ ih =>
    exact CuttingTrace.cons M G {m, m'} rest K hKsub hKdisj hKforest hKmax G_final ih
  | stepPairParent M S₀ G m m' _ _ _ _ _ _ K hKsub hKdisj hKforest hKmax rest G_final _ ih =>
    exact CuttingTrace.cons M G {m, m'} rest K hKsub hKdisj hKforest hKmax G_final ih

private lemma cutAtoms_noTopFixedEnd_outside {M : Molecule α β} {S₀ S : Finset α}
    (hnoOut : ∀ a ∈ M.atoms \ S₀, ∀ e, ¬ M.isTopFixedEnd e a)
    (hnoChild : ∀ a ∈ S, ∀ c ∈ M.atoms \ S₀, ¬ M.parentDigraph.Adj c a) :
    ∀ a ∈ (M.cutAtoms S).atoms \ S₀, ∀ e, ¬ (M.cutAtoms S).isTopFixedEnd e a := by
  intro a ha e htop
  rw [Molecule.cutAtoms_isTopFixedEnd_iff] at htop
  rw [Molecule.cutAtoms_atoms, Finset.mem_sdiff] at ha
  have haM : a ∈ M.atoms \ S₀ := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp ha.1).1, ha.2⟩
  obtain ⟨_, hbase | ⟨heM, hca, p, hpS, hpa⟩⟩ := htop
  · exact hnoOut a haM e hbase
  · obtain ⟨hpM, hpS'⟩ := Finset.mem_inter.mp hpS
    exact hnoChild p hpS' a haM ⟨(Finset.mem_sdiff.mp haM).1, hpM, e, heM, hca, hpa⟩

/-- Any `UpBlockTrace` on a downward-closed subset `S₀` with no top fixed ends outside `S₀`
produces a valid `CuttingTrace` and leaves `residualMolecule M steps_b` with `noTopFixedEnd`. -/
theorem UpBlockTrace.cuttingTrace {M : Molecule α β} {S₀ : Finset α} {G G_final : Graph α β}
    {steps : List (Finset α)} (hb : UpBlockTrace M S₀ G steps G_final)
    (hdown : ∀ c p, p ∈ S₀ → M.parentDigraph.Adj c p → c ∈ S₀)
    (hnoOut : ∀ a ∈ M.atoms \ S₀, ∀ e, ¬ M.isTopFixedEnd e a) :
    CuttingTrace M G steps G_final ∧ (residualMolecule M steps).noTopFixedEnd := by
  revert hdown hnoOut
  induction hb with
  | done M S₀ G hdone =>
    intro _ hnoOut
    refine ⟨CuttingTrace.nil M G, fun e a ha ↦ ?_⟩
    have ha_sdiff : a ∈ M.atoms \ S₀ := by
      rw [Finset.mem_sdiff]
      refine ⟨M.edgeChild_mem e ha.1 a ha.2.1, fun haS ↦ ?_⟩
      have hmem : a ∈ M.atoms ∩ S₀ :=
        Finset.mem_inter.mpr ⟨M.edgeChild_mem e ha.1 a ha.2.1, haS⟩
      rw [hdone] at hmem
      exact Finset.notMem_empty a hmem
    exact hnoOut a ha_sdiff e ha
  | stepSingle M S₀ G m hm _ _ K hKsub hKdisj hKforest hKmax rest G_final htail ih =>
    intro hdown hnoOut
    have hdown' : ∀ c p, p ∈ S₀ → (M.cutAtoms {m}).parentDigraph.Adj c p → c ∈ S₀ := by
      intro c p hp hadj
      rw [Molecule.parentDigraph_adj_iff] at hadj
      obtain ⟨hc, hpM, e, he, hce, hpe⟩ := hadj
      have hc' := (M.cutAtoms_edgeChild_eq_some_iff {m} e c).mp hce
      have hp' := (M.cutAtoms_edgeParent_eq_some_iff {m} e p).mp hpe
      have heM : e ∈ M.edges := by
        have hmem : e ∈ (M.cutAtoms {m}).incidentEdges c :=
          Molecule.mem_incidentEdges_iff.mpr ⟨he, Or.inl hce⟩
        rw [M.cutAtoms_incidentEdges (by simpa [Molecule.cutAtoms_atoms] using hc),
          Molecule.mem_incidentEdges_iff] at hmem
        exact hmem.1
      exact hdown c p hp ⟨(Finset.mem_sdiff.mp hc'.2).1, (Finset.mem_sdiff.mp hp'.2).1,
        e, heM, hc'.1, hp'.1⟩
    have hnoOut' :
        ∀ a ∈ (M.cutAtoms {m}).atoms \ S₀, ∀ e, ¬ (M.cutAtoms {m}).isTopFixedEnd e a :=
      cutAtoms_noTopFixedEnd_outside hnoOut (fun a ha c hc hadj ↦ by
        rw [Finset.mem_singleton] at ha; subst ha
        exact (Finset.mem_sdiff.mp hc).2 (hdown c a (Finset.mem_inter.mp hm).2 hadj))
    obtain ⟨hct, hno⟩ := ih hdown' hnoOut'
    exact ⟨CuttingTrace.cons M G {m} rest K hKsub hKdisj hKforest hKmax G_final hct, hno⟩
  | stepPairChild M S₀ G m m' hm _ _ hm' hadj _ K hKsub hKdisj hKforest hKmax rest G_final
      htail ih =>
    intro hdown hnoOut
    have hm'S : m' ∈ S₀ := hdown m' m (Finset.mem_inter.mp hm).2 hadj
    have hdown' : ∀ c p, p ∈ S₀ → (M.cutAtoms {m, m'}).parentDigraph.Adj c p → c ∈ S₀ := by
      intro c p hp hadj'
      rw [Molecule.parentDigraph_adj_iff] at hadj'
      obtain ⟨hc, hpM, e, he, hce, hpe⟩ := hadj'
      have hc' := (M.cutAtoms_edgeChild_eq_some_iff {m, m'} e c).mp hce
      have hp' := (M.cutAtoms_edgeParent_eq_some_iff {m, m'} e p).mp hpe
      have heM : e ∈ M.edges := by
        have hmem : e ∈ (M.cutAtoms {m, m'}).incidentEdges c :=
          Molecule.mem_incidentEdges_iff.mpr ⟨he, Or.inl hce⟩
        rw [M.cutAtoms_incidentEdges (by simpa [Molecule.cutAtoms_atoms] using hc),
          Molecule.mem_incidentEdges_iff] at hmem
        exact hmem.1
      exact hdown c p hp ⟨(Finset.mem_sdiff.mp hc'.2).1, (Finset.mem_sdiff.mp hp'.2).1,
        e, heM, hc'.1, hp'.1⟩
    have hnoOut' :
        ∀ a ∈ (M.cutAtoms {m, m'}).atoms \ S₀, ∀ e, ¬ (M.cutAtoms {m, m'}).isTopFixedEnd e a :=
      cutAtoms_noTopFixedEnd_outside hnoOut (fun a ha c hc hadj' ↦ by
        rw [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact (Finset.mem_sdiff.mp hc).2 (hdown c a (Finset.mem_inter.mp hm).2 hadj')
        · exact (Finset.mem_sdiff.mp hc).2 (hdown c a hm'S hadj'))
    obtain ⟨hct, hno⟩ := ih hdown' hnoOut'
    exact ⟨CuttingTrace.cons M G {m, m'} rest K hKsub hKdisj hKforest hKmax G_final hct, hno⟩
  | stepPairParent M S₀ G m m' hm _ _ hm' hadj hdegm' K hKsub hKdisj hKforest hKmax rest G_final
      htail ih =>
    intro hdown hnoOut
    have hdown' : ∀ c p, p ∈ S₀ → (M.cutAtoms {m, m'}).parentDigraph.Adj c p → c ∈ S₀ := by
      intro c p hp hadj'
      rw [Molecule.parentDigraph_adj_iff] at hadj'
      obtain ⟨hc, hpM, e, he, hce, hpe⟩ := hadj'
      have hc' := (M.cutAtoms_edgeChild_eq_some_iff {m, m'} e c).mp hce
      have hp' := (M.cutAtoms_edgeParent_eq_some_iff {m, m'} e p).mp hpe
      have heM : e ∈ M.edges := by
        have hmem : e ∈ (M.cutAtoms {m, m'}).incidentEdges c :=
          Molecule.mem_incidentEdges_iff.mpr ⟨he, Or.inl hce⟩
        rw [M.cutAtoms_incidentEdges (by simpa [Molecule.cutAtoms_atoms] using hc),
          Molecule.mem_incidentEdges_iff] at hmem
        exact hmem.1
      exact hdown c p hp ⟨(Finset.mem_sdiff.mp hc'.2).1, (Finset.mem_sdiff.mp hp'.2).1,
        e, heM, hc'.1, hp'.1⟩
    have hnoOut' :
        ∀ a ∈ (M.cutAtoms {m, m'}).atoms \ S₀, ∀ e, ¬ (M.cutAtoms {m, m'}).isTopFixedEnd e a :=
      cutAtoms_noTopFixedEnd_outside hnoOut (fun a ha c hc hadj' ↦ by
        rw [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact (Finset.mem_sdiff.mp hc).2 (hdown c a (Finset.mem_inter.mp hm).2 hadj')
        · by_cases haS : a ∈ S₀
          · exact (Finset.mem_sdiff.mp hc).2 (hdown c a haS hadj')
          · have hnoTop_a : ∀ e, ¬ M.isTopFixedEnd e a :=
              hnoOut a (Finset.mem_sdiff.mpr ⟨hm', haS⟩)
            have heq := M.eq_of_parentDigraph_adj_of_not_topFixed_degree_eq_three
              hm' hnoTop_a hdegm' hadj' hadj
            rw [heq] at hc
            exact (Finset.mem_sdiff.mp hc).2 (Finset.mem_inter.mp hm).2)
    obtain ⟨hct, hno⟩ := ih hdown' hnoOut'
    exact ⟨CuttingTrace.cons M G {m, m'} rest K hKsub hKdisj hKforest hKmax G_final hct, hno⟩

/-- Every `UpTrace` induces an exhaustive `CuttingTrace`. -/
theorem UpTrace.cuttingTrace {M : Molecule α β} {G G_final : Graph α β}
    {steps : List (Finset α)} (hu : UpTrace M G steps G_final) :
    CuttingTrace M G steps G_final ∧ (residualMolecule M steps).atoms = ∅ := by
  induction hu with
  | nil M G hempty => exact ⟨CuttingTrace.nil M G, hempty⟩
  | cutDegTwo M G n _ _ K hKsub hKdisj hKforest hKmax rest G_final _ ih =>
    exact ⟨CuttingTrace.cons M G {n} rest K hKsub hKdisj hKforest hKmax G_final ih.1, ih.2⟩
  | cutBlock M G n _ _ _ steps_b rest G_mid G_final hblock _ ih =>
    rw [residualMolecule_append]
    exact ⟨cuttingTrace_append hblock.toCuttingTrace ih.1, ih.2⟩

/-- Existence of an `UpBlockTrace` exhausting any subset `S₀` from any valid forest `G`. -/
theorem exists_upBlockTrace_of_downward {M : Molecule α β} {S₀ : Finset α}
    {G : Graph α β} (hG : G.IsForest) (hV : (M.atoms : Set α) ⊆ V(G))
    (hdisj : Disjoint E(G) (M.bonds : Set β)) :
    ∃ steps_b G_mid, UpBlockTrace M S₀ G steps_b G_mid := by
  suffices h : ∀ k : ℕ, ∀ (M : Molecule α β) (G : Graph α β),
      (M.atoms ∩ S₀).card ≤ k →
      G.IsForest → (M.atoms : Set α) ⊆ V(G) → Disjoint E(G) (M.bonds : Set β) →
      ∃ steps_b G_mid, UpBlockTrace M S₀ G steps_b G_mid from
    h (M.atoms ∩ S₀).card M G le_rfl hG hV hdisj
  intro k
  induction k with
  | zero =>
    intro M G hcard _ _ _
    have hdone : M.atoms ∩ S₀ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    exact ⟨[], G, UpBlockTrace.done M S₀ G hdone⟩
  | succ k ih =>
    intro M G hcard hGF hGV hGdisj
    by_cases hne : (M.atoms ∩ S₀).Nonempty
    · obtain ⟨m, hm, hhighest⟩ := M.exists_highest_in hne
      have hm_inter : m ∈ M.atoms ∩ S₀ := hm
      have hcard_lt : ∀ {T : Finset α}, m ∈ T →
          ((M.cutAtoms T).atoms ∩ S₀).card ≤ k := by
        intro T hmT
        have hsub : (M.cutAtoms T).atoms ∩ S₀ ⊆ (M.atoms ∩ S₀).erase m := by
          intro x hx
          rw [Molecule.cutAtoms_atoms, Finset.mem_inter, Finset.mem_sdiff] at hx
          exact Finset.mem_erase.mpr ⟨fun hxm ↦ hx.1.2 (hxm ▸ hmT),
            Finset.mem_inter.mpr ⟨hx.1.1, hx.2⟩⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hm_inter] at hle
        omega
      by_cases hpair : M.degree m = 3 ∧ ∃ m' ∈ M.atoms, M.degree m' = 3 ∧
          (M.parentDigraph.Adj m' m ∨ M.parentDigraph.Adj m m')
      · obtain ⟨hdegm, m', hm', hdegm', hadj⟩ := hpair
        let R := M.removedBonds {m, m'}
        have hdisjR : Disjoint E(G) (R : Set β) :=
          hGdisj.mono_right (Finset.coe_subset.mpr (M.removedBonds_subset_bonds {m, m'}))
        have hcardR : R.card = Fintype.card ↥R := (Fintype.card_coe R).symm
        let σ : Fin R.card ≃ ↥R := (finCongr hcardR).trans (Fintype.equivFin ↥R).symm
        let K := (stepExtensionMatroid G M R hdisjR).greedyFinsetOn R σ
        obtain ⟨hKsub, ⟨hKdisj, hKforest⟩, _, hKmax, -⟩ :=
          main_proposition_greedy hGF hGV hGdisj {m, m'} σ
        have hdisj' : Disjoint E(augmentGraph G M (K : Set β) hKdisj)
            ((M.cutAtoms {m, m'}).bonds : Set β) := by
          have hKB : (K : Set β) ⊆ (M.bonds : Set β) :=
            Finset.coe_subset.mpr (hKsub.trans (M.removedBonds_subset_bonds {m, m'}))
          rw [edgeSet_augmentGraph hKdisj hKB]
          refine Set.disjoint_union_left.mpr ⟨?_, ?_⟩
          · exact hGdisj.mono_right (Finset.coe_subset.mpr (by
              rw [M.cutAtoms_bonds {m, m'}]; exact Finset.sdiff_subset))
          · rw [Set.disjoint_right]
            intro e heC heK
            exact Finset.disjoint_right.mp (M.cutAtoms_disjoint_bonds_removedBonds {m, m'})
              (hKsub (Finset.mem_coe.mp heK)) (Finset.mem_coe.mp heC)
        have hV' : ((M.cutAtoms {m, m'}).atoms : Set α) ⊆
            V(augmentGraph G M (K : Set β) hKdisj) := by
          rw [vertexSet_augmentGraph hKdisj hGV, Molecule.cutAtoms_atoms]
          exact Set.Subset.trans (Finset.coe_subset.mpr Finset.sdiff_subset) hGV
        obtain ⟨rest, G_mid, htail⟩ :=
          ih (M.cutAtoms {m, m'}) (augmentGraph G M (K : Set β) hKdisj)
            (hcard_lt (Finset.mem_insert_self m {m'})) hKforest hV' hdisj'
        rcases hadj with hadj_c | hadj_p
        · exact ⟨{m, m'} :: rest, G_mid, UpBlockTrace.stepPairChild M S₀ G m m' hm_inter
            hhighest hdegm hm' hadj_c hdegm' K hKsub hKdisj hKforest
            (fun e he hKins ↦ hKmax e he hKins) rest G_mid htail⟩
        · exact ⟨{m, m'} :: rest, G_mid, UpBlockTrace.stepPairParent M S₀ G m m' hm_inter
            hhighest hdegm hm' hadj_p hdegm' K hKsub hKdisj hKforest
            (fun e he hKins ↦ hKmax e he hKins) rest G_mid htail⟩
      · let R := M.removedBonds {m}
        have hdisjR : Disjoint E(G) (R : Set β) :=
          hGdisj.mono_right (Finset.coe_subset.mpr (M.removedBonds_subset_bonds {m}))
        have hcardR : R.card = Fintype.card ↥R := (Fintype.card_coe R).symm
        let σ : Fin R.card ≃ ↥R := (finCongr hcardR).trans (Fintype.equivFin ↥R).symm
        let K := (stepExtensionMatroid G M R hdisjR).greedyFinsetOn R σ
        obtain ⟨hKsub, ⟨hKdisj, hKforest⟩, _, hKmax, -⟩ :=
          main_proposition_greedy hGF hGV hGdisj {m} σ
        have hdisj' : Disjoint E(augmentGraph G M (K : Set β) hKdisj)
            ((M.cutAtoms {m}).bonds : Set β) := by
          have hKB : (K : Set β) ⊆ (M.bonds : Set β) :=
            Finset.coe_subset.mpr (hKsub.trans (M.removedBonds_subset_bonds {m}))
          rw [edgeSet_augmentGraph hKdisj hKB]
          refine Set.disjoint_union_left.mpr ⟨?_, ?_⟩
          · exact hGdisj.mono_right (Finset.coe_subset.mpr (by
              rw [M.cutAtoms_bonds {m}]; exact Finset.sdiff_subset))
          · rw [Set.disjoint_right]
            intro e heC heK
            exact Finset.disjoint_right.mp (M.cutAtoms_disjoint_bonds_removedBonds {m})
              (hKsub (Finset.mem_coe.mp heK)) (Finset.mem_coe.mp heC)
        have hV' : ((M.cutAtoms {m}).atoms : Set α) ⊆
            V(augmentGraph G M (K : Set β) hKdisj) := by
          rw [vertexSet_augmentGraph hKdisj hGV, Molecule.cutAtoms_atoms]
          exact Set.Subset.trans (Finset.coe_subset.mpr Finset.sdiff_subset) hGV
        obtain ⟨rest, G_mid, htail⟩ :=
          ih (M.cutAtoms {m}) (augmentGraph G M (K : Set β) hKdisj)
            (hcard_lt (Finset.mem_singleton_self m)) hKforest hV' hdisj'
        exact ⟨{m} :: rest, G_mid, UpBlockTrace.stepSingle M S₀ G m hm_inter
          hhighest hpair K hKsub hKdisj hKforest (fun e he hKins ↦ hKmax e he hKins)
          rest G_mid htail⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨[], G, UpBlockTrace.done M S₀ G hne⟩

/-- A `CuttingTrace` preserves disjointness of `E(G_final)` from residual bonds and keeps
`residualMolecule` inside `M`. -/
theorem cuttingTrace_state_invariants {M : Molecule α β} {G G_final : Graph α β}
    {steps : List (Finset α)} (ht : CuttingTrace M G steps G_final)
    (hdisj : Disjoint E(G) (M.bonds : Set β)) :
    Disjoint E(G_final) ((residualMolecule M steps).bonds : Set β) ∧
    (residualMolecule M steps).atoms ⊆ M.atoms ∧
    (residualMolecule M steps).bondGraph ≤ M.bondGraph := by
  revert hdisj
  induction ht with
  | nil M G =>
    intro hdisj
    exact ⟨hdisj, Finset.Subset.rfl, le_rfl⟩
  | cons M G S rest K hKsub hKdisj _ _ G_final htail ih =>
    intro hdisj
    have hKB : (K : Set β) ⊆ (M.bonds : Set β) :=
      Finset.coe_subset.mpr (hKsub.trans (M.removedBonds_subset_bonds S))
    have hdisj' : Disjoint E(augmentGraph G M (K : Set β) hKdisj)
        ((M.cutAtoms S).bonds : Set β) := by
      rw [edgeSet_augmentGraph hKdisj hKB]
      refine Set.disjoint_union_left.mpr ⟨?_, ?_⟩
      · exact hdisj.mono_right (Finset.coe_subset.mpr (by
          rw [M.cutAtoms_bonds S]; exact Finset.sdiff_subset))
      · rw [Set.disjoint_right]
        intro e heC heK
        exact Finset.disjoint_right.mp (M.cutAtoms_disjoint_bonds_removedBonds S)
          (hKsub (Finset.mem_coe.mp heK)) (Finset.mem_coe.mp heC)
    obtain ⟨hdisj_fin, hatoms_fin, hbg_fin⟩ := ih hdisj'
    exact ⟨hdisj_fin,
      hatoms_fin.trans (by rw [Molecule.cutAtoms_atoms]; exact Finset.sdiff_subset),
      hbg_fin.trans (cutAtoms_bondGraph_le M S)⟩

/-- Any `UpBlockTrace` on `S₀` leaves no atoms of `S₀` in `residualMolecule M steps`. -/
theorem upBlockTrace_atoms_inter_eq_empty {M : Molecule α β} {S₀ : Finset α}
    {G G_final : Graph α β} {steps : List (Finset α)}
    (hb : UpBlockTrace M S₀ G steps G_final) :
    (residualMolecule M steps).atoms ∩ S₀ = ∅ := by
  induction hb with
  | done _ _ _ hdone => exact hdone
  | stepSingle _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | stepPairChild _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | stepPairParent _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih

/-- Unconditional existence of a `UP` execution `UpTrace` from any intermediate forest
`G ≤s M₀.bondGraph` disjoint from `M.bonds` (`M.bondGraph ≤ M₀.bondGraph`), without fixed-end
hypotheses (used in Step 4 of Toy model III). -/
theorem UpTrace.exists_from_any (M₀ M : Molecule α β) (G : Graph α β)
    (hMle : M.bondGraph ≤ M₀.bondGraph)
    (hGspan : G ≤s M₀.bondGraph) (hGF : G.IsForest)
    (hGdisj : Disjoint E(G) (M.bonds : Set β)) :
    ∃ steps G_final, UpTrace M G steps G_final := by
  have hmain : ∀ k : ℕ, ∀ (M : Molecule α β) (G : Graph α β),
      M.atoms.card ≤ k →
      M.bondGraph ≤ M₀.bondGraph → G ≤s M₀.bondGraph →
      G.IsForest → Disjoint E(G) (M.bonds : Set β) →
      ∃ steps G_final, UpTrace M G steps G_final := by
    intro k
    induction k with
    | zero =>
      intro M G hcard _ _ _ _
      exact ⟨[], G, UpTrace.nil M G (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard))⟩
    | succ k ih =>
      intro M G hcard hMle hGspan hGF hGdisj
      by_cases hempty : M.atoms = ∅
      · exact ⟨[], G, UpTrace.nil M G hempty⟩
      · have hne : M.atoms.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
        have hGV : (M.atoms : Set α) ⊆ V(G) := by
          rw [hGspan.vertexSet_eq, ← Molecule.vertexSet_bondGraph]
          exact hMle.vertexSet_mono
        by_cases hdeg2 : ∃ n ∈ M.atoms, M.degree n = 2
        · obtain ⟨n, hn, hdegn⟩ := hdeg2
          let R := M.removedBonds {n}
          have hdisjR : Disjoint E(G) (R : Set β) :=
            hGdisj.mono_right (Finset.coe_subset.mpr (M.removedBonds_subset_bonds {n}))
          have hcardR : R.card = Fintype.card ↥R := (Fintype.card_coe R).symm
          let σ : Fin R.card ≃ ↥R := (finCongr hcardR).trans (Fintype.equivFin ↥R).symm
          let K := (stepExtensionMatroid G M R hdisjR).greedyFinsetOn R σ
          obtain ⟨hKsub, ⟨hKdisj, hKforest⟩, _, hKmax, -⟩ :=
            main_proposition_greedy hGF hGV hGdisj {n} σ
          have hKB : (K : Set β) ⊆ (M.bonds : Set β) :=
            Finset.coe_subset.mpr (hKsub.trans (M.removedBonds_subset_bonds {n}))
          have hG'eq : augmentGraph G M (K : Set β) hKdisj =
              M₀.bondGraph.restrict (E(G) ∪ (K : Set β)) :=
            augmentGraph_eq_restrict hGspan hMle hKB hKdisj
          have hG'span : augmentGraph G M (K : Set β) hKdisj ≤s M₀.bondGraph := by
            rw [hG'eq]; exact M₀.bondGraph.restrict_isSpanningSubgraph _
          have hdisj' : Disjoint E(augmentGraph G M (K : Set β) hKdisj)
              ((M.cutAtoms {n}).bonds : Set β) := by
            rw [edgeSet_augmentGraph hKdisj hKB]
            refine Set.disjoint_union_left.mpr ⟨?_, ?_⟩
            · exact hGdisj.mono_right (Finset.coe_subset.mpr (by
                rw [M.cutAtoms_bonds {n}]; exact Finset.sdiff_subset))
            · rw [Set.disjoint_right]
              intro e heC heK
              exact Finset.disjoint_right.mp (M.cutAtoms_disjoint_bonds_removedBonds {n})
                (hKsub (Finset.mem_coe.mp heK)) (Finset.mem_coe.mp heC)
          have hcard' : (M.cutAtoms {n}).atoms.card ≤ k := by
            rw [Molecule.cutAtoms_atoms,
              Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hn),
              Finset.card_singleton]
            omega
          obtain ⟨rest, G_final, htail⟩ := ih (M.cutAtoms {n})
            (augmentGraph G M (K : Set β) hKdisj) hcard'
            ((cutAtoms_bondGraph_le M {n}).trans hMle) hG'span hKforest hdisj'
          exact ⟨{n} :: rest, G_final, UpTrace.cutDegTwo M G n hn hdegn K hKsub hKdisj hKforest
            (fun e he hKins ↦ hKmax e he hKins) rest G_final htail⟩
        · push Not at hdeg2
          have hdeg_choice : ∃ n ∈ M.atoms,
              (M.degree n = 3 ∧
                ∀ a ∈ M.atoms, M.degree a = 3 → ¬ TransGen M.parentDigraph.Adj a n) ∨
              ((∀ a ∈ M.atoms, M.degree a ≠ 3) ∧
                ∀ a ∈ M.atoms, ¬ TransGen M.parentDigraph.Adj a n) := by
            by_cases h3 : (M.atoms.filter (fun a ↦ M.degree a = 3)).Nonempty
            · obtain ⟨n, hn3, hmin⟩ := M.exists_minimal_transGen_in h3
              rw [Finset.mem_filter] at hn3
              exact ⟨n, hn3.1, Or.inl ⟨hn3.2, fun a haM ha3 ↦
                hmin a (Finset.mem_filter.mpr ⟨haM, ha3⟩)⟩⟩
            · rw [Finset.not_nonempty_iff_eq_empty] at h3
              obtain ⟨n, hnM, hmin⟩ := M.exists_minimal_transGen_in hne
              refine ⟨n, hnM, Or.inr ⟨fun a haM ha3 ↦ ?_, hmin⟩⟩
              have hmem : a ∈ M.atoms.filter (fun x ↦ M.degree x = 3) :=
                Finset.mem_filter.mpr ⟨haM, ha3⟩
              rw [h3] at hmem
              exact Finset.notMem_empty a hmem
          obtain ⟨n, hn, hchoice⟩ := hdeg_choice
          obtain ⟨steps_b, G_mid, hblock⟩ := exists_upBlockTrace_of_downward hGF hGV hGdisj
            (S₀ := M.descendants n)
          have hct_b := hblock.toCuttingTrace
          obtain ⟨hF_mid, hspan_mid, _, _⟩ := hct_b.invariant hMle hGspan hGF hGdisj
          obtain ⟨hdisj_mid, hatoms_mid, hM_mid_le⟩ := cuttingTrace_state_invariants hct_b hGdisj
          have hdone_b := upBlockTrace_atoms_inter_eq_empty hblock
          have hn_notin : n ∉ (residualMolecule M steps_b).atoms := by
            intro hmem
            have hmem2 : n ∈ (residualMolecule M steps_b).atoms ∩ M.descendants n :=
              Finset.mem_inter.mpr ⟨hmem, Molecule.mem_descendants_self hn⟩
            rw [hdone_b] at hmem2
            exact Finset.notMem_empty n hmem2
          have hcard_mid : (residualMolecule M steps_b).atoms.card ≤ k := by
            have hsub : (residualMolecule M steps_b).atoms ⊆ M.atoms.erase n :=
              fun a ha ↦ Finset.mem_erase.mpr ⟨fun hEq ↦ hn_notin (hEq ▸ ha), hatoms_mid ha⟩
            have hle := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hn] at hle
            omega
          obtain ⟨rest, G_final, htail⟩ := ih (residualMolecule M steps_b) G_mid hcard_mid
            (hM_mid_le.trans hMle) hspan_mid hF_mid hdisj_mid
          exact ⟨steps_b ++ rest, G_final,
            UpTrace.cutBlock M G n hdeg2 hn hchoice steps_b rest G_mid G_final hblock htail⟩
  exact hmain M.atoms.card M G le_rfl hMle hGspan hGF hGdisj

/-- Starting from any intermediate forest `G ≤s M₀.bondGraph` disjoint from `M.bonds`, every
`noTopFixedEnd` molecule `M` with `M.bondGraph ≤ M₀.bondGraph` admits a `UP` execution `UpTrace`
from `G`. -/
theorem UpTrace.exists_from (M₀ M : Molecule α β) (G : Graph α β)
    (hno : M.noTopFixedEnd) (hMle : M.bondGraph ≤ M₀.bondGraph)
    (hGspan : G ≤s M₀.bondGraph) (hGF : G.IsForest)
    (hGdisj : Disjoint E(G) (M.bonds : Set β)) :
    ∃ steps G_final, UpTrace M G steps G_final := by
  have hmain : ∀ k : ℕ, ∀ (M : Molecule α β) (G : Graph α β),
      M.atoms.card ≤ k → M.noTopFixedEnd →
      M.bondGraph ≤ M₀.bondGraph → G ≤s M₀.bondGraph →
      G.IsForest → Disjoint E(G) (M.bonds : Set β) →
      ∃ steps G_final, UpTrace M G steps G_final := by
    intro k
    induction k with
    | zero =>
      intro M G hcard _ _ _ _ _
      exact ⟨[], G, UpTrace.nil M G (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard))⟩
    | succ k ih =>
      intro M G hcard hnoM hMle hGspan hGF hGdisj
      by_cases hempty : M.atoms = ∅
      · exact ⟨[], G, UpTrace.nil M G hempty⟩
      · have hne : M.atoms.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
        have hGV : (M.atoms : Set α) ⊆ V(G) := by
          rw [hGspan.vertexSet_eq, ← Molecule.vertexSet_bondGraph]
          exact hMle.vertexSet_mono
        by_cases hdeg2 : ∃ n ∈ M.atoms, M.degree n = 2
        · obtain ⟨n, hn, hdegn⟩ := hdeg2
          let R := M.removedBonds {n}
          have hdisjR : Disjoint E(G) (R : Set β) :=
            hGdisj.mono_right (Finset.coe_subset.mpr (M.removedBonds_subset_bonds {n}))
          have hcardR : R.card = Fintype.card ↥R := (Fintype.card_coe R).symm
          let σ : Fin R.card ≃ ↥R := (finCongr hcardR).trans (Fintype.equivFin ↥R).symm
          let K := (stepExtensionMatroid G M R hdisjR).greedyFinsetOn R σ
          obtain ⟨hKsub, ⟨hKdisj, hKforest⟩, _, hKmax, -⟩ :=
            main_proposition_greedy hGF hGV hGdisj {n} σ
          have hKB : (K : Set β) ⊆ (M.bonds : Set β) :=
            Finset.coe_subset.mpr (hKsub.trans (M.removedBonds_subset_bonds {n}))
          have hG'eq : augmentGraph G M (K : Set β) hKdisj =
              M₀.bondGraph.restrict (E(G) ∪ (K : Set β)) :=
            augmentGraph_eq_restrict hGspan hMle hKB hKdisj
          have hG'span : augmentGraph G M (K : Set β) hKdisj ≤s M₀.bondGraph := by
            rw [hG'eq]; exact M₀.bondGraph.restrict_isSpanningSubgraph _
          have hno' : (M.cutAtoms {n}).noTopFixedEnd :=
            M.cutAtoms_noTopFixedEnd hnoM (fun c p hp hcp ↦ by
              rw [Finset.mem_singleton] at hp; rw [hp] at hcp
              exact False.elim (M.no_child_of_not_topFixed_degree_eq_two hn
                (fun e ↦ hnoM e n) hdegn c hcp))
          have hdisj' : Disjoint E(augmentGraph G M (K : Set β) hKdisj)
              ((M.cutAtoms {n}).bonds : Set β) := by
            rw [edgeSet_augmentGraph hKdisj hKB]
            refine Set.disjoint_union_left.mpr ⟨?_, ?_⟩
            · exact hGdisj.mono_right (Finset.coe_subset.mpr (by
                rw [M.cutAtoms_bonds {n}]; exact Finset.sdiff_subset))
            · rw [Set.disjoint_right]
              intro e heC heK
              exact Finset.disjoint_right.mp (M.cutAtoms_disjoint_bonds_removedBonds {n})
                (hKsub (Finset.mem_coe.mp heK)) (Finset.mem_coe.mp heC)
          have hcard' : (M.cutAtoms {n}).atoms.card ≤ k := by
            rw [Molecule.cutAtoms_atoms,
              Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hn),
              Finset.card_singleton]
            omega
          obtain ⟨rest, G_final, htail⟩ := ih (M.cutAtoms {n})
            (augmentGraph G M (K : Set β) hKdisj) hcard' hno'
            ((cutAtoms_bondGraph_le M {n}).trans hMle) hG'span hKforest hdisj'
          exact ⟨{n} :: rest, G_final, UpTrace.cutDegTwo M G n hn hdegn K hKsub hKdisj hKforest
            (fun e he hKins ↦ hKmax e he hKins) rest G_final htail⟩
        · push Not at hdeg2
          have hdeg_choice : ∃ n ∈ M.atoms,
              (M.degree n = 3 ∧
                ∀ a ∈ M.atoms, M.degree a = 3 → ¬ TransGen M.parentDigraph.Adj a n) ∨
              ((∀ a ∈ M.atoms, M.degree a ≠ 3) ∧
                ∀ a ∈ M.atoms, ¬ TransGen M.parentDigraph.Adj a n) := by
            by_cases h3 : (M.atoms.filter (fun a ↦ M.degree a = 3)).Nonempty
            · obtain ⟨n, hn3, hmin⟩ := M.exists_minimal_transGen_in h3
              rw [Finset.mem_filter] at hn3
              exact ⟨n, hn3.1, Or.inl ⟨hn3.2, fun a haM ha3 ↦
                hmin a (Finset.mem_filter.mpr ⟨haM, ha3⟩)⟩⟩
            · rw [Finset.not_nonempty_iff_eq_empty] at h3
              obtain ⟨n, hnM, hmin⟩ := M.exists_minimal_transGen_in hne
              refine ⟨n, hnM, Or.inr ⟨fun a haM ha3 ↦ ?_, hmin⟩⟩
              have hmem : a ∈ M.atoms.filter (fun x ↦ M.degree x = 3) :=
                Finset.mem_filter.mpr ⟨haM, ha3⟩
              rw [h3] at hmem
              exact Finset.notMem_empty a hmem
          obtain ⟨n, hn, hchoice⟩ := hdeg_choice
          obtain ⟨steps_b, G_mid, hblock⟩ := exists_upBlockTrace_of_downward hGF hGV hGdisj
            (S₀ := M.descendants n)
          obtain ⟨hct_b, hno_mid⟩ :=
            hblock.cuttingTrace (M.descendants_downwardClosed n) (fun a _ e ↦ hnoM e a)
          obtain ⟨hF_mid, hspan_mid, _, _⟩ := hct_b.invariant hMle hGspan hGF hGdisj
          obtain ⟨hdisj_mid, hatoms_mid, hM_mid_le⟩ := cuttingTrace_state_invariants hct_b hGdisj
          have hdone_b := upBlockTrace_atoms_inter_eq_empty hblock
          have hn_notin : n ∉ (residualMolecule M steps_b).atoms := by
            intro hmem
            have hmem2 : n ∈ (residualMolecule M steps_b).atoms ∩ M.descendants n :=
              Finset.mem_inter.mpr ⟨hmem, Molecule.mem_descendants_self hn⟩
            rw [hdone_b] at hmem2
            exact Finset.notMem_empty n hmem2
          have hcard_mid : (residualMolecule M steps_b).atoms.card ≤ k := by
            have hsub : (residualMolecule M steps_b).atoms ⊆ M.atoms.erase n :=
              fun a ha ↦ Finset.mem_erase.mpr ⟨fun hEq ↦ hn_notin (hEq ▸ ha), hatoms_mid ha⟩
            have hle := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hn] at hle
            omega
          obtain ⟨rest, G_final, htail⟩ := ih (residualMolecule M steps_b) G_mid hcard_mid
            hno_mid (hM_mid_le.trans hMle) hspan_mid hF_mid hdisj_mid
          exact ⟨steps_b ++ rest, G_final,
            UpTrace.cutBlock M G n hdeg2 hn hchoice steps_b rest G_mid G_final hblock htail⟩
  exact hmain M.atoms.card M G le_rfl hno hMle hGspan hGF hGdisj

/-- Every finite molecule `M` with `M.noTopFixedEnd` admits an exhaustive `UP` execution yielding
a spanning forest (and spanning tree when `M.bondGraph.Connected`) equal to a Kruskal greedy base.
-/
theorem UpTrace.exists_exhaustive (M : Molecule α β) (hno : M.noTopFixedEnd) :
    ∃ steps G_final,
      UpTrace M (Graph.noEdge (M.atoms : Set α) β) steps G_final ∧
      CuttingTrace M (Graph.noEdge (M.atoms : Set α) β) steps G_final ∧
      (residualMolecule M steps).atoms = ∅ := by
  let G₀ := Graph.noEdge (M.atoms : Set α) β
  have hG0_span : G₀ ≤s M.bondGraph :=
    ⟨Graph.noEdge_le_iff.mpr (M.vertexSet_bondGraph ▸ Set.Subset.rfl),
      by rw [Graph.vertexSet_noEdge, M.vertexSet_bondGraph]⟩
  have hG0_F : G₀.IsForest := Graph.isForest_noEdge _
  have hG0_disj : Disjoint E(G₀) (M.bonds : Set β) := by
    rw [Graph.edgeSet_noEdge]; exact Set.empty_disjoint _
  obtain ⟨steps, G_final, hu⟩ := UpTrace.exists_from M M G₀ hno le_rfl hG0_span hG0_F hG0_disj
  obtain ⟨hct, hempty⟩ := hu.cuttingTrace
  exact ⟨steps, G_final, hu, hct, hempty⟩

end UpAlgorithm

/-! ### `DOWN` cutting algorithm (via `Molecule.reverse`) -/

section DownAlgorithm

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

private def SwappedBondData (M₁ M₂ : Molecule α β) : Prop :=
  M₁.atoms = M₂.atoms ∧
  M₁.bonds = M₂.bonds ∧
  M₁.bondGraph = M₂.bondGraph ∧
  (∀ e a, M₁.edgeChild e = some a ↔ M₂.edgeParent e = some a) ∧
  (∀ e a, M₁.edgeParent e = some a ↔ M₂.edgeChild e = some a)

omit [DecidableEq α] [DecidableEq β] in
private lemma swappedBondData_reverse (M : Molecule α β) : SwappedBondData M.reverse M :=
  ⟨rfl, M.reverse_bonds, M.reverse_bondGraph, fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩

omit [DecidableEq β] in
private lemma swappedBondData_removedBonds {M₁ M₂ : Molecule α β}
    (h : SwappedBondData M₁ M₂) (S : Finset α) :
    M₁.removedBonds S = M₂.removedBonds S := by
  ext e
  simp only [Molecule.mem_removedBonds_iff, ← Molecule.mem_bonds_iff, h.2.1, h.2.2.2.1,
    h.2.2.2.2, or_comm]

private lemma swappedBondData_cutAtoms {M₁ M₂ : Molecule α β}
    (h : SwappedBondData M₁ M₂) (S : Finset α) :
    SwappedBondData (M₁.cutAtoms S) (M₂.cutAtoms S) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Molecule.cutAtoms_atoms, Molecule.cutAtoms_atoms, h.1]
  · rw [Molecule.cutAtoms_bonds, Molecule.cutAtoms_bonds, h.2.1, swappedBondData_removedBonds h S]
  · rw [Molecule.cutAtoms_bondGraph_eq_deleteVerts, Molecule.cutAtoms_bondGraph_eq_deleteVerts,
      h.2.2.1]
  · intro e a
    rw [Molecule.cutAtoms_edgeChild_eq_some_iff, Molecule.cutAtoms_edgeParent_eq_some_iff, h.1,
      h.2.2.2.1]
  · intro e a
    rw [Molecule.cutAtoms_edgeParent_eq_some_iff, Molecule.cutAtoms_edgeChild_eq_some_iff, h.1,
      h.2.2.2.2]

omit [DecidableEq α] [DecidableEq β] in
private lemma augmentGraph_congr_bondGraph {G : Graph α β} {M₁ M₂ : Molecule α β} {K : Set β}
    (hbg : M₁.bondGraph = M₂.bondGraph) (hdisj : Disjoint E(G) K) :
    augmentGraph G M₁ K hdisj = augmentGraph G M₂ K hdisj := by
  refine Graph.ext ?_ fun e x y ↦ ?_
  · rw [vertexSet_augmentGraph_eq, vertexSet_augmentGraph_eq, hbg]
  · rw [augmentGraph_isLink_iff, augmentGraph_isLink_iff, hbg]

private lemma cuttingTrace_of_swappedBondData {M₁ M₂ : Molecule α β} {G G_final : Graph α β}
    {steps : List (Finset α)} (h : SwappedBondData M₁ M₂) (ht : CuttingTrace M₁ G steps G_final) :
    CuttingTrace M₂ G steps G_final ∧
      (residualMolecule M₁ steps).atoms = (residualMolecule M₂ steps).atoms := by
  revert M₂ h
  induction ht with
  | nil M₁ G =>
    intro M₂ h
    exact ⟨CuttingTrace.nil M₂ G, h.1⟩
  | cons M₁ G S rest K hKsub hKdisj hKforest hKmax G_final htail ih =>
    intro M₂ h
    have hrem := swappedBondData_removedBonds h S
    have haug := augmentGraph_congr_bondGraph h.2.2.1 hKdisj
    have hKsub' : K ⊆ M₂.removedBonds S := hrem ▸ hKsub
    have hKforest' : (augmentGraph G M₂ (K : Set β) hKdisj).IsForest := haug ▸ hKforest
    have hKmax' : ∀ e ∈ M₂.removedBonds S \ K,
        ∀ hKins : Disjoint E(G) ((insert e K : Finset β) : Set β),
          ¬ (augmentGraph G M₂ ((insert e K : Finset β) : Set β) hKins).IsForest := by
      intro e he hKins hF
      rw [← hrem] at he
      rw [← augmentGraph_congr_bondGraph h.2.2.1 hKins] at hF
      exact hKmax e he hKins hF
    obtain ⟨hct', hatoms'⟩ := ih (swappedBondData_cutAtoms h S)
    have hct2 : CuttingTrace (M₂.cutAtoms S)
        (augmentGraph G M₂ (K : Set β) hKdisj) rest G_final := haug ▸ hct'
    exact ⟨CuttingTrace.cons M₂ G S rest K hKsub' hKdisj hKforest' hKmax' G_final hct2, hatoms'⟩

/-- The `DOWN` cutting algorithm (`main.tex` line 5209): applying `UP` to the upside-down
reversed molecule `M.reverse`. -/
def DownTrace (M : Molecule α β) (G : Graph α β) (steps : List (Finset α))
    (G_final : Graph α β) : Prop :=
  UpTrace M.reverse G steps G_final

/-- Every `DownTrace` yields a valid exhaustive `CuttingTrace` on the original molecule `M`. -/
theorem DownTrace.cuttingTrace {M : Molecule α β} {G G_final : Graph α β}
    {steps : List (Finset α)} (hd : DownTrace M G steps G_final) :
    CuttingTrace M G steps G_final ∧ (residualMolecule M steps).atoms = ∅ := by
  obtain ⟨hct_rev, hempty_rev⟩ := UpTrace.cuttingTrace hd
  obtain ⟨hct, hatoms⟩ := cuttingTrace_of_swappedBondData (swappedBondData_reverse M) hct_rev
  exact ⟨hct, hatoms.symm.trans hempty_rev⟩

/-- Starting from any intermediate forest `G ≤s M₀.bondGraph` disjoint from `M.bonds`, every
`noBottomFixedEnd` molecule `M` with `M.bondGraph ≤ M₀.bondGraph` admits a `DOWN` execution
`DownTrace` from `G`. -/
theorem DownTrace.exists_from (M₀ M : Molecule α β) (G : Graph α β)
    (hnoBot : M.noBottomFixedEnd) (hMle : M.bondGraph ≤ M₀.bondGraph)
    (hGspan : G ≤s M₀.bondGraph) (hGF : G.IsForest)
    (hGdisj : Disjoint E(G) (M.bonds : Set β)) :
    ∃ steps G_final, DownTrace M G steps G_final := by
  have hnoTop : M.reverse.noTopFixedEnd := (M.reverse_noTopFixedEnd_iff).mpr hnoBot
  have hMle' : M.reverse.bondGraph ≤ M₀.bondGraph := by
    rw [Molecule.reverse_bondGraph]; exact hMle
  have hGdisj' : Disjoint E(G) (M.reverse.bonds : Set β) := by
    rw [Molecule.reverse_bonds]; exact hGdisj
  exact UpTrace.exists_from M₀ M.reverse G hnoTop hMle' hGspan hGF hGdisj'

/-- Every finite molecule `M` with `M.noBottomFixedEnd` admits an exhaustive `DOWN` execution
yielding a spanning forest (and spanning tree when `M.bondGraph.Connected`) in Kruskal order. -/
theorem DownTrace.exists_exhaustive (M : Molecule α β) (hnoBot : M.noBottomFixedEnd) :
    ∃ steps G_final,
      DownTrace M (Graph.noEdge (M.atoms : Set α) β) steps G_final ∧
      CuttingTrace M (Graph.noEdge (M.atoms : Set α) β) steps G_final ∧
      (residualMolecule M steps).atoms = ∅ := by
  have hnoTop : M.reverse.noTopFixedEnd := (M.reverse_noTopFixedEnd_iff).mpr hnoBot
  obtain ⟨steps, G_final, hu, _, _⟩ := UpTrace.exists_exhaustive M.reverse hnoTop
  have hd : DownTrace M (Graph.noEdge (M.atoms : Set α) β) steps G_final := hu
  obtain ⟨hct, hempty⟩ := hd.cuttingTrace
  exact ⟨steps, G_final, hd, hct, hempty⟩

end DownAlgorithm

end Papers.arxiv_2609_38061
