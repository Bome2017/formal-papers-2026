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

public import Papers.arxiv_2609_38061.UpAlgorithm

/-!
# `[DHM25a, Lemma 11.16]` and the `3COMPUP` Cutting Algorithm

This module formalizes the tree-decomposition lemma `[DHM25a, Lemma 11.16]` and the `3COMPUP`
algorithm (`[DHM25a, Definition 11.17]`, `main.tex` lines 5201–5242) used in Toy model II.

## Main declarations

* `residualMolecule_atoms_subset`, `residualMolecule_bondGraph_le`, `residualMolecule_degree_le`,
  `residualMolecule_degree_lt_of_adj`: structural monotonicity and strict cross-boundary degree drop
  under iterated atom cuts.
* `exists_downwardClosed_connected_two_deg3`, `lemma_11_16_DHM25a`: first-principles proof of
  `[DHM25a, Lemma 11.16]` — every connected downward-closed subset `A₀` of a forest molecule with
  `noTopFixedEnd` containing at least two degree-3 atoms contains a connected downward-closed
  subset `A ⊆ A₀` with exactly two degree-3 atoms.
* `ThreeCompUpBlockTrace`, `ThreeCompUpTrace`: inductive traces modeling Steps (1)–(5) of
  `3COMPUP`, together with `ThreeCompUpTrace.cuttingTrace`, `ThreeCompUpTrace.exists_from`, and
  `ThreeCompUpTrace.exists_exhaustive`.

## Source correspondence

* Section 3.3, Toy model II / `3COMPUP` (`main.tex` lines 5201–5242): `lemma_11_16_DHM25a`,
  `ThreeCompUpBlockTrace`, `ThreeCompUpTrace`, `ThreeCompUpTrace.cuttingTrace`,
  `ThreeCompUpTrace.exists_from`, `ThreeCompUpTrace.exists_exhaustive`.

## Formalization Notes

None (the Toy model II regime bound `#comp(X) ≫ |X|` is treated in `ToyModels` and
`Counterexamples`).
-/

@[expose] public section

namespace Papers.arxiv_2609_38061

open Set Relation
open scoped Graph

/-! ### Residual-molecule monotonicity and cross-cut degree drop -/

section ResidualInvariants

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Remaining atoms after cutting `steps` form a subset of the original atoms. -/
theorem residualMolecule_atoms_subset (M : Molecule α β) (steps : List (Finset α)) :
    (residualMolecule M steps).atoms ⊆ M.atoms := by
  induction steps generalizing M with
  | nil => exact Finset.Subset.rfl
  | cons S rest ih =>
    rw [residualMolecule_cons]
    exact (ih (M.cutAtoms S)).trans (by rw [Molecule.cutAtoms_atoms]; exact Finset.sdiff_subset)

/-- The bond graph of `residualMolecule M steps` is a subgraph of `M.bondGraph`. -/
theorem residualMolecule_bondGraph_le (M : Molecule α β) (steps : List (Finset α)) :
    (residualMolecule M steps).bondGraph ≤ M.bondGraph := by
  induction steps generalizing M with
  | nil => exact le_rfl
  | cons S rest ih =>
    rw [residualMolecule_cons]
    exact (ih (M.cutAtoms S)).trans (cutAtoms_bondGraph_le M S)

/-- Cutting `steps` never increases the degree of any surviving atom. -/
theorem residualMolecule_degree_le (M : Molecule α β) (steps : List (Finset α)) {a : α}
    (ha : a ∈ (residualMolecule M steps).atoms) :
    (residualMolecule M steps).degree a ≤ M.degree a := by
  induction steps generalizing M with
  | nil => exact le_rfl
  | cons S rest ih =>
    rw [residualMolecule_cons] at ha ⊢
    have ha_cut : a ∈ (M.cutAtoms S).atoms := residualMolecule_atoms_subset (M.cutAtoms S) rest ha
    have hle1 := ih (M.cutAtoms S) ha
    rw [Molecule.cutAtoms_atoms] at ha_cut
    exact hle1.trans (M.cutAtoms_degree_le ha_cut)

/-- If a surviving atom `y ∈ (residualMolecule M steps).atoms` is bonded in `M` to an atom `x`
removed along `steps`, then `(residualMolecule M steps).degree y < M.degree y`. -/
theorem residualMolecule_degree_lt_of_adj (M : Molecule α β) (steps : List (Finset α)) {x y : α}
    (hx : x ∈ M.atoms \ (residualMolecule M steps).atoms)
    (hy : y ∈ (residualMolecule M steps).atoms) (hadj : M.bondGraph.Adj x y) :
    (residualMolecule M steps).degree y < M.degree y := by
  induction steps generalizing M with
  | nil =>
    rw [residualMolecule_nil, Finset.sdiff_self] at hx
    exact False.elim (Finset.notMem_empty x hx)
  | cons S rest ih =>
    rw [residualMolecule_cons] at hx hy ⊢
    have hy_cut : y ∈ (M.cutAtoms S).atoms := residualMolecule_atoms_subset (M.cutAtoms S) rest hy
    have hy_sdiff : y ∈ M.atoms \ S := by
      rwa [Molecule.cutAtoms_atoms] at hy_cut
    have hle_res : (residualMolecule (M.cutAtoms S) rest).degree y ≤ (M.cutAtoms S).degree y :=
      residualMolecule_degree_le (M.cutAtoms S) rest hy
    by_cases hxS : x ∈ S
    · exact lt_of_le_of_lt hle_res (M.cutAtoms_degree_lt_of_adj hy_sdiff hxS hadj.symm)
    · have hxM : x ∈ M.atoms := (Finset.mem_sdiff.mp hx).1
      have hx_not_res : x ∉ (residualMolecule (M.cutAtoms S) rest).atoms :=
        (Finset.mem_sdiff.mp hx).2
      have hx_cut : x ∈ (M.cutAtoms S).atoms := by
        rw [Molecule.cutAtoms_atoms]; exact Finset.mem_sdiff.mpr ⟨hxM, hxS⟩
      have hadj_cut : (M.cutAtoms S).bondGraph.Adj x y := by
        rw [M.cutAtoms_bondGraph_eq_deleteVerts S]
        obtain ⟨e, he⟩ := hadj
        exact ⟨e, (Graph.deleteVerts_isLink ..).mpr ⟨he, hxS, (Finset.mem_sdiff.mp hy_sdiff).2⟩⟩
      exact lt_of_lt_of_le
        (ih (M.cutAtoms S) (Finset.mem_sdiff.mpr ⟨hx_cut, hx_not_res⟩) hy hadj_cut)
        (M.cutAtoms_degree_le hy_sdiff)

end ResidualInvariants

/-! ### `[DHM25a, Lemma 11.16]`: Minimal connected downward-closed two-deg-3 set -/

section Lemma1116

variable {α β : Type*}

private lemma induce_deleteVerts_singleton_eq_induce_erase [DecidableEq α] (G : Graph α β)
    (A : Finset α) (h : α) :
    (G.induce (A : Set α)).deleteVerts {h} = G.induce ((A.erase h : Finset α) : Set α) := by
  refine Graph.ext ?_ fun e x y ↦ ?_
  · rw [Graph.vertexSet_deleteVerts, Graph.vertexSet_induce, Graph.vertexSet_induce,
      Finset.coe_erase]
  · simp only [Graph.deleteVerts_isLink, Graph.induce_isLink, Set.mem_singleton_iff,
      Finset.mem_coe, Finset.mem_erase]
    tauto

private lemma induce_isForest_of_isForest {G : Graph α β} (hF : G.IsForest) (S : Set α)
    (hS : S ⊆ V(G)) : (G.induce S).IsForest :=
  hF.anti ⟨hS, fun _ _ _ h ↦ h.1⟩

private lemma exists_neighbor_in_of_connected_ge_two {G : Graph α β} {A : Finset α}
    (hconn : (G.induce (A : Set α)).Connected) {h : α} (hh : h ∈ A) (hcard : 2 ≤ A.card) :
    ∃ y ∈ A, y ≠ h ∧ G.Adj h y := by
  obtain ⟨z, hzA, hzh⟩ : ∃ z ∈ A, z ≠ h := by
    have hlt : 1 < A.card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hlt
    by_cases hha : a = h
    · exact ⟨b, hb, fun hbh ↦ hab (hha.trans hbh.symm)⟩
    · exact ⟨a, ha, hha⟩
  obtain ⟨p, hp⟩ := (hconn.reachable (Finset.mem_coe.mpr hh)
    (Finset.mem_coe.mpr hzA)).exists_isPath
  cases p with
  | nil => exact False.elim (hzh rfl)
  | @cons _ y _ e hlink q =>
    have hyh : h ≠ y := by
      obtain ⟨_, hnot⟩ := (Graph.Walk.isPath_cons e hlink q).mp hp
      exact fun hEq ↦ hnot (hEq ▸ q.start_mem_support)
    have hlink' := hlink
    rw [Graph.induce_isLink] at hlink'
    exact ⟨y, hlink'.2.2, hyh.symm, ⟨e, hlink'.1⟩⟩

private lemma isLeaf_of_unique_neighbor {G : Graph α β} {A : Finset α}
    (hT : (G.induce (A : Set α)).IsTree) {h y : α} (hh : h ∈ A) (hy : y ∈ A)
    (huniq : ∀ z ∈ A, G.Adj h z → z = y) (hadj : G.Adj h y) :
    (G.induce (A : Set α)).IsLeaf h := by
  rw [Graph.isLeaf_iff_existsUnique_inc_and_not_isLoopAt]
  obtain ⟨e₀, he₀⟩ := hadj
  have he₀_ind : (G.induce (A : Set α)).IsLink e₀ h y :=
    (Graph.induce_isLink ..).mpr ⟨he₀, hh, hy⟩
  refine ⟨⟨e₀, he₀_ind.inc_left, fun f hf ↦ ?_⟩, fun f ↦ hT.loopless.not_isLoopAt f h⟩
  obtain ⟨z, hfz⟩ := hf
  have hfz' := hfz
  rw [Graph.induce_isLink] at hfz'
  have hzy : z = y := huniq z hfz'.2.2 ⟨f, hfz'.1⟩
  subst hzy
  exact hT.simple.eq_of_isLink hfz he₀_ind

private lemma induce_reachable_component_connected [DecidableEq α] {G : Graph α β}
    {A S : Finset α} {h c : α} (hc : c ∈ A.erase h)
    (hS : ∀ z, z ∈ S ↔ z ∈ A.erase h ∧
      ((G.induce (A : Set α)).deleteVerts {h}).Reachable z c) :
    (G.induce (S : Set α)).Connected := by
  let G_del := (G.induce (A : Set α)).deleteVerts {h}
  have hGdel_eq : G_del = G.induce ((A.erase h : Finset α) : Set α) :=
    induce_deleteVerts_singleton_eq_induce_erase G A h
  have hS_ind : G_del.induce (S : Set α) = G.induce (S : Set α) := by
    rw [hGdel_eq]
    refine Graph.ext ?_ fun e x y ↦ ?_
    · rw [Graph.vertexSet_induce, Graph.vertexSet_induce]
    · simp only [Graph.induce_isLink, Finset.mem_coe]
      exact ⟨fun ⟨⟨h1, _, _⟩, hxS, hyS⟩ ↦ ⟨h1, hxS, hyS⟩,
        fun ⟨h1, hxS, hyS⟩ ↦ ⟨⟨h1, (hS x).mp hxS |>.1, (hS y).mp hyS |>.1⟩, hxS, hyS⟩⟩
  rw [← hS_ind, Graph.connected_iff_forall_reachable]
  have hcV : c ∈ V(G_del) := by
    rw [hGdel_eq, Graph.vertexSet_induce]; exact Finset.mem_coe.mpr hc
  have hcS : c ∈ S := (hS c).mpr ⟨hc, Graph.Reachable.refl hcV⟩
  refine ⟨⟨c, Finset.mem_coe.mpr hcS⟩, fun x y hx hy ↦ ?_⟩
  have hwalk_ind : ∀ {u v : α} (p : G_del.Walk u v), G_del.Reachable v c →
      (G_del.induce (S : Set α)).Reachable u v := by
    intro u v p hvc
    induction p with
    | nil =>
      have huV : _ ∈ V(G_del) := hvc.left_mem
      rw [hGdel_eq, Graph.vertexSet_induce, Finset.mem_coe] at huV
      exact Graph.Reachable.refl (Finset.mem_coe.mpr ((hS _).mpr ⟨huV, hvc⟩))
    | @cons u w v e hlink q ih =>
      have hwS : w ∈ S := by
        have hwV : w ∈ V(G_del) := hlink.right_mem
        rw [hGdel_eq, Graph.vertexSet_induce, Finset.mem_coe] at hwV
        exact (hS w).mpr ⟨hwV, (q.reachable hlink.right_mem).trans hvc⟩
      have huS : u ∈ S := by
        have huV : u ∈ V(G_del) := hlink.left_mem
        rw [hGdel_eq, Graph.vertexSet_induce, Finset.mem_coe] at huV
        exact (hS u).mpr ⟨huV, hlink.reachable.trans ((q.reachable hlink.right_mem).trans hvc)⟩
      have hlink_ind : (G_del.induce (S : Set α)).IsLink e u w :=
        (Graph.induce_isLink ..).mpr ⟨hlink, huS, hwS⟩
      exact hlink_ind.reachable.trans (ih hvc)
  have hto_c : ∀ {z : α}, z ∈ S → (G_del.induce (S : Set α)).Reachable z c := by
    intro z hzS
    obtain ⟨p, _⟩ := ((hS z).mp hzS).2.exists_isPath
    exact hwalk_ind p (Graph.Reachable.refl hcV)
  exact (hto_c (Finset.mem_coe.mp hx)).trans (hto_c (Finset.mem_coe.mp hy)).symm

private lemma neighbors_card_le_two_of_no_parent {M : Molecule α β} {A N : Finset α} {h : α}
    (hh : h ∈ M.atoms) (hnoP : ∀ z ∈ A, ¬ M.parentDigraph.Adj h z)
    (hN : ∀ z, z ∈ N ↔ z ∈ A ∧ M.bondGraph.Adj h z) : N.card ≤ 2 := by
  classical
  let B := M.edges.filter (fun e ↦ M.edgeParent e = some h)
  have hchild_mem : ∀ z : ↥N, ∃ e ∈ B, M.edgeChild e = some z.1 := by
    rintro ⟨z, hz⟩
    have hz' := (hN z).mp hz
    have hch : M.parentDigraph.Adj z h :=
      (M.bondGraph_adj_iff_parentDigraph.mp hz'.2).resolve_left (hnoP z hz'.1)
    obtain ⟨_, _, e, heM, hce, hpe⟩ := M.parentDigraph_adj_iff.mp hch
    exact ⟨e, Finset.mem_filter.mpr ⟨heM, hpe⟩, hce⟩
  let f : ↥N → ↥B := fun z ↦ ⟨(hchild_mem z).choose, (hchild_mem z).choose_spec.1⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ heq
    have h1 := (hchild_mem ⟨z₁, hz₁⟩).choose_spec.2
    have h2 := (hchild_mem ⟨z₂, hz₂⟩).choose_spec.2
    have hce : (hchild_mem ⟨z₁, hz₁⟩).choose = (hchild_mem ⟨z₂, hz₂⟩).choose :=
      congrArg Subtype.val heq
    rw [hce] at h1
    exact Subtype.ext (Option.some.inj (h1.symm.trans h2))
  have hle := Fintype.card_le_of_injective f hf_inj
  simp only [Fintype.card_coe] at hle
  exact hle.trans (M.card_bottomEdges hh).le

private lemma two_neighbors_dichotomy_of_highest {M : Molecule α β} {A : Finset α} {h : α}
    (hhM : h ∈ M.atoms) (hhA : h ∈ A) (hcard : 2 ≤ A.card)
    (hconn : (M.bondGraph.induce (A : Set α)).Connected)
    (hhighest : ∀ z ∈ A, ¬ M.parentDigraph.Adj h z) :
    (∃ y ∈ A, y ≠ h ∧ M.bondGraph.Adj h y ∧ ∀ z ∈ A, M.bondGraph.Adj h z → z = y) ∨
      (∃ c₁ ∈ A, ∃ c₂ ∈ A, c₁ ≠ c₂ ∧ c₁ ≠ h ∧ c₂ ≠ h ∧
        M.parentDigraph.Adj c₁ h ∧ M.parentDigraph.Adj c₂ h ∧
        ∀ z ∈ A, M.bondGraph.Adj h z → z = c₁ ∨ z = c₂) := by
  classical
  let N := A.filter (fun z ↦ M.bondGraph.Adj h z)
  have hN_iff : ∀ z, z ∈ N ↔ z ∈ A ∧ M.bondGraph.Adj h z := fun z ↦ Finset.mem_filter
  have hNle2 : N.card ≤ 2 := neighbors_card_le_two_of_no_parent hhM hhighest hN_iff
  obtain ⟨y₀, hy₀A, hy₀h, hadj₀⟩ := exists_neighbor_in_of_connected_ge_two hconn hhA hcard
  have hy₀N : y₀ ∈ N := (hN_iff y₀).mpr ⟨hy₀A, hadj₀⟩
  have hNpos : 1 ≤ N.card := Finset.card_pos.mpr ⟨y₀, hy₀N⟩
  by_cases hN1 : N.card = 1
  · left
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hN1
    have hy₀_eq : y₀ = y := by
      have : y₀ ∈ ({y} : Finset α) := by rw [← hy_eq]; exact hy₀N
      exact Finset.mem_singleton.mp this
    subst hy₀_eq
    refine ⟨y₀, hy₀A, hy₀h, hadj₀, fun z hzA hadj ↦ ?_⟩
    have hzN : z ∈ N := (hN_iff z).mpr ⟨hzA, hadj⟩
    rw [hy_eq, Finset.mem_singleton] at hzN
    exact hzN
  · right
    have hN2 : N.card = 2 := by omega
    obtain ⟨c₁, c₂, hc₁₂, hc_eq⟩ := Finset.card_eq_two.mp hN2
    have hc₁N : c₁ ∈ A ∧ M.bondGraph.Adj h c₁ := (hN_iff c₁).mp (by rw [hc_eq]; simp)
    have hc₂N : c₂ ∈ A ∧ M.bondGraph.Adj h c₂ := (hN_iff c₂).mp (by rw [hc_eq]; simp)
    have hc₁_ch : M.parentDigraph.Adj c₁ h :=
      (M.bondGraph_adj_iff_parentDigraph.mp hc₁N.2).resolve_left (hhighest c₁ hc₁N.1)
    have hc₂_ch : M.parentDigraph.Adj c₂ h :=
      (M.bondGraph_adj_iff_parentDigraph.mp hc₂N.2).resolve_left (hhighest c₂ hc₂N.1)
    have hc₁h : c₁ ≠ h := fun hEq ↦
      M.isAcyclic_parentDigraph h (.single (hEq ▸ hc₁_ch))
    have hc₂h : c₂ ≠ h := fun hEq ↦
      M.isAcyclic_parentDigraph h (.single (hEq ▸ hc₂_ch))
    refine ⟨c₁, hc₁N.1, c₂, hc₂N.1, hc₁₂, hc₁h, hc₂h, hc₁_ch, hc₂_ch, fun z hzA hadj ↦ ?_⟩
    have hzN : z ∈ N := (hN_iff z).mpr ⟨hzA, hadj⟩
    rw [hc_eq, Finset.mem_insert, Finset.mem_singleton] at hzN
    exact hzN

private lemma not_reachable_deleteVerts_two_children {M : Molecule α β} {A : Finset α}
    {h c₁ c₂ : α} (hT : (M.bondGraph.induce (A : Set α)).IsTree)
    (hhA : h ∈ A) (hc₁A : c₁ ∈ A) (hc₂A : c₂ ∈ A)
    (hc₁₂ : c₁ ≠ c₂) (hc₁h : c₁ ≠ h) (hc₂h : c₂ ≠ h)
    (hadj₁ : M.bondGraph.Adj c₁ h) (hadj₂ : M.bondGraph.Adj h c₂) :
    ¬ ((M.bondGraph.induce (A : Set α)).deleteVerts {h}).Reachable c₁ c₂ := by
  intro hreach
  let G_A := M.bondGraph.induce (A : Set α)
  let G_del := G_A.deleteVerts {h}
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  let q : G_A.Walk c₁ c₂ := p.mapLe Graph.deleteVerts_le
  have hq : q.IsPath := (Graph.Walk.isPath_mapLe Graph.deleteVerts_le p).mpr hp
  have h_not_q : h ∉ q.support := by
    intro hmem
    rw [Graph.Walk.support_mapLe_eq_support] at hmem
    have hc₁V : c₁ ∈ V(G_del) := by
      rw [Graph.vertexSet_deleteVerts, Graph.vertexSet_induce]
      exact ⟨Finset.mem_coe.mpr hc₁A, by simp [hc₁h]⟩
    have hV := p.support_subset_vertexSet hc₁V h hmem
    rw [Graph.vertexSet_deleteVerts] at hV
    exact hV.2 (Set.mem_singleton h)
  obtain ⟨e₁, he₁⟩ := hadj₁
  obtain ⟨e₂, he₂⟩ := hadj₂
  have hl₁ : G_A.IsLink e₁ c₁ h := (Graph.induce_isLink ..).mpr ⟨he₁, hc₁A, hhA⟩
  have hl₂ : G_A.IsLink e₂ h c₂ := (Graph.induce_isLink ..).mpr ⟨he₂, hhA, hc₂A⟩
  let r : G_A.Walk c₁ c₂ := .cons e₁ hl₁ (.cons e₂ hl₂ .nil)
  have hr : r.IsPath := by
    rw [Graph.Walk.isPath_def]
    simp [r, hc₁h, hc₁₂, hc₂h.symm]
  have heq : q = r := (hT.existsUnique_isPath (Finset.mem_coe.mpr hc₁A)
    (Finset.mem_coe.mpr hc₂A)).unique hq hr
  rw [heq] at h_not_q
  exact h_not_q (by simp [r])

private lemma reachable_split_two_children [DecidableEq α] {G : Graph α β} {A : Finset α}
    {h c₁ c₂ : α} (hconn : (G.induce (A : Set α)).Connected)
    (hhA : h ∈ A) (huniq : ∀ z ∈ A, G.Adj h z → z = c₁ ∨ z = c₂)
    {z : α} (hz : z ∈ A.erase h) :
    ((G.induce (A : Set α)).deleteVerts {h}).Reachable z c₁ ∨
      ((G.induce (A : Set α)).deleteVerts {h}).Reachable z c₂ := by
  let G_A := G.induce (A : Set α)
  let G_del := G_A.deleteVerts {h}
  obtain ⟨hz_ne, hzA⟩ := Finset.mem_erase.mp hz
  obtain ⟨p, hp⟩ := (hconn.reachable (Finset.mem_coe.mpr hzA)
    (Finset.mem_coe.mpr hhA)).exists_isPath
  have hrev_path : p.reverse.IsPath := (Graph.Walk.isPath_reverse p).mpr hp
  have hstep : ∀ {u v : α} (q : G_A.Walk u v), u ≠ v → q.IsPath →
      ∃ w, ∃ e, G_A.IsLink e u w ∧ ∃ q' : G_A.Walk w v, u ∉ q'.support := by
    intro u v q huv hq
    cases q with
    | nil => exact False.elim (huv rfl)
    | @cons _ w _ e hl q' =>
      exact ⟨w, e, hl, q', ((Graph.Walk.isPath_cons e hl q').mp hq).2⟩
  obtain ⟨w, e, hlink, q, hh_not_q⟩ := hstep p.reverse hz_ne.symm hrev_path
  have hwA : w ∈ A := Finset.mem_coe.mp hlink.right_mem
  have hlink' := hlink
  rw [Graph.induce_isLink] at hlink'
  have hGw : G.Adj h w := ⟨e, hlink'.1⟩
  have hq_del : G_del.Reachable z w := by
    refine Graph.reachable_deleteVerts_iff_exists_walk.mpr ⟨q.reverse, Finset.mem_coe.mpr hzA, ?_⟩
    intro u hu hu_mem
    rw [Set.mem_singleton_iff] at hu_mem
    rw [Graph.Walk.support_reverse, List.mem_reverse] at hu
    exact hh_not_q (hu_mem ▸ hu)
  rcases huniq w hwA hGw with rfl | rfl
  · exact Or.inl hq_del
  · exact Or.inr hq_del

/-- General version of `[DHM25a, Lemma 11.16]`: every connected downward-closed subset `A₀` of
a forest molecule with `noTopFixedEnd` containing at least two degree-3 atoms contains a connected
downward-closed subset `A ⊆ A₀` with exactly two degree-3 atoms. -/
theorem exists_downwardClosed_connected_two_deg3 [DecidableEq α] (M : Molecule α β)
    (hF : M.bondGraph.IsForest) (hnoTop : M.noTopFixedEnd)
    {A₀ : Finset α} (hA₀_sub : A₀ ⊆ M.atoms)
    (hA₀_conn : (M.bondGraph.induce (A₀ : Set α)).Connected)
    (hA₀_down : ∀ c p, p ∈ A₀ → M.parentDigraph.Adj c p → c ∈ A₀)
    (hA₀_deg3 : 2 ≤ (A₀.filter (fun a ↦ M.degree a = 3)).card) :
    ∃ A ⊆ A₀, A.Nonempty ∧ (M.bondGraph.induce (A : Set α)).Connected ∧
      (∀ c p, p ∈ A → M.parentDigraph.Adj c p → c ∈ A) ∧
      (A.filter (fun a ↦ M.degree a = 3)).card = 2 := by
  classical
  suffices h : ∀ k : ℕ, ∀ A : Finset α, A.card ≤ k → A ⊆ A₀ →
      (M.bondGraph.induce (A : Set α)).Connected →
      (∀ c p, p ∈ A → M.parentDigraph.Adj c p → c ∈ A) →
      2 ≤ (A.filter (fun a ↦ M.degree a = 3)).card →
      ∃ B ⊆ A, B.Nonempty ∧ (M.bondGraph.induce (B : Set α)).Connected ∧
        (∀ c p, p ∈ B → M.parentDigraph.Adj c p → c ∈ B) ∧
        (B.filter (fun a ↦ M.degree a = 3)).card = 2 by
    exact h A₀.card A₀ le_rfl Finset.Subset.rfl hA₀_conn hA₀_down hA₀_deg3
  intro k
  induction k with
  | zero =>
    intro A hk _ _ _ h3
    have hA_le : (A.filter (fun a ↦ M.degree a = 3)).card ≤ A.card :=
      Finset.card_filter_le _ _
    omega
  | succ k ih =>
    intro A hk hAA₀ hconn hdown h3
    have hcard_ge2 : 2 ≤ A.card :=
      le_trans h3 (Finset.card_filter_le A (fun a ↦ M.degree a = 3))
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    by_cases h_eq2 : (A.filter (fun a ↦ M.degree a = 3)).card = 2
    · exact ⟨A, Finset.Subset.rfl, hAne, hconn, hdown, h_eq2⟩
    · obtain ⟨h, hhA, hhighest⟩ := M.exists_highest_in hAne
      have hhM : h ∈ M.atoms := hA₀_sub (hAA₀ hhA)
      have hT : (M.bondGraph.induce (A : Set α)).IsTree :=
        (Graph.isTree_def _).mpr ⟨hconn, induce_isForest_of_isForest hF (A : Set α)
          (by rw [Molecule.vertexSet_bondGraph]; exact Finset.coe_subset.mpr (hAA₀.trans hA₀_sub))⟩
      rcases two_neighbors_dichotomy_of_highest hhM hhA hcard_ge2 hconn hhighest with
          ⟨y, hyA, hyh, hadj, huniq⟩ |
          ⟨c₁, hc₁A, c₂, hc₂A, hc₁₂, hc₁h, hc₂h, hc₁_ch, hc₂_ch, huniq⟩
      · have hleaf : (M.bondGraph.induce (A : Set α)).IsLeaf h :=
          isLeaf_of_unique_neighbor hT hhA hyA huniq hadj
        have hne_del : (V(M.bondGraph.induce (A : Set α)) \ {h}).Nonempty := by
          rw [Graph.vertexSet_induce]
          exact ⟨y, Finset.mem_coe.mpr hyA, fun hEq ↦ by
            rw [Set.mem_singleton_iff] at hEq; exact hyh hEq⟩
        have hT' : ((M.bondGraph.induce (A : Set α)).deleteVerts {h}).IsTree :=
          hT.isTree_deleteVerts_singleton_of_isLeaf hleaf hne_del
        rw [induce_deleteVerts_singleton_eq_induce_erase] at hT'
        have hdown' : ∀ c p, p ∈ A.erase h → M.parentDigraph.Adj c p → c ∈ A.erase h := by
          intro c p hp hcp
          rw [Finset.mem_erase] at hp ⊢
          refine ⟨fun hEq ↦ hhighest p hp.2 (hEq ▸ hcp), hdown c p hp.2 hcp⟩
        have h3' : 2 ≤ ((A.erase h).filter (fun a ↦ M.degree a = 3)).card := by
          have hsub : (A.filter (fun a ↦ M.degree a = 3)).erase h ⊆
              (A.erase h).filter (fun a ↦ M.degree a = 3) := by
            intro z hz
            rw [Finset.mem_erase, Finset.mem_filter] at hz
            exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hz.1, hz.2.1⟩, hz.2.2⟩
          have hle := Finset.card_le_card hsub
          have hle_er : (A.filter (fun a ↦ M.degree a = 3)).card - 1 ≤
              ((A.filter (fun a ↦ M.degree a = 3)).erase h).card :=
            Finset.pred_card_le_card_erase
          omega
        have hk' : (A.erase h).card ≤ k := by
          rw [Finset.card_erase_of_mem hhA]; omega
        obtain ⟨B, hBA', hBne, hBconn, hBdown, hB3⟩ :=
          ih (A.erase h) hk' ((Finset.erase_subset h A).trans hAA₀) hT'.connected hdown' h3'
        exact ⟨B, hBA'.trans (Finset.erase_subset h A), hBne, hBconn, hBdown, hB3⟩
      · have hdeg_ne3 : M.degree h ≠ 3 := fun hdeg3 ↦
          hc₁₂ (M.eq_of_parentDigraph_adj_of_not_topFixed_degree_eq_three
            hhM (fun e ↦ hnoTop e h) hdeg3 hc₁_ch hc₂_ch)
        let G_del := (M.bondGraph.induce (A : Set α)).deleteVerts {h}
        let A₁ := (A.erase h).filter (fun z ↦ G_del.Reachable z c₁)
        let A₂ := (A.erase h).filter (fun z ↦ G_del.Reachable z c₂)
        have hA₁_iff : ∀ z, z ∈ A₁ ↔ z ∈ A.erase h ∧ G_del.Reachable z c₁ :=
          fun z ↦ Finset.mem_filter
        have hA₂_iff : ∀ z, z ∈ A₂ ↔ z ∈ A.erase h ∧ G_del.Reachable z c₂ :=
          fun z ↦ Finset.mem_filter
        have hnot12 : ¬ G_del.Reachable c₁ c₂ :=
          not_reachable_deleteVerts_two_children hT hhA hc₁A hc₂A hc₁₂ hc₁h hc₂h
            (M.bondGraph_adj_of_parentDigraph hc₁_ch)
            (M.bondGraph_adj_of_parentDigraph hc₂_ch).symm
        have hdisj : Disjoint A₁ A₂ := by
          rw [Finset.disjoint_left]
          intro z hz₁ hz₂
          exact hnot12 (((hA₁_iff z).mp hz₁).2.symm.trans ((hA₂_iff z).mp hz₂).2)
        have hunion : A.erase h = A₁ ∪ A₂ := by
          ext z
          simp only [Finset.mem_union, hA₁_iff, hA₂_iff]
          constructor
          · intro hz
            rcases reachable_split_two_children hconn hhA huniq hz with h1 | h2
            · exact Or.inl ⟨hz, h1⟩
            · exact Or.inr ⟨hz, h2⟩
          · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
        have hsplit3 : (A.filter (fun a ↦ M.degree a = 3)).card =
            (A₁.filter (fun a ↦ M.degree a = 3)).card +
              (A₂.filter (fun a ↦ M.degree a = 3)).card := by
          have hf_eq : A.filter (fun a ↦ M.degree a = 3) =
              (A.erase h).filter (fun a ↦ M.degree a = 3) := by
            ext z
            simp only [Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨hzA, hdz⟩
              exact ⟨⟨fun hEq ↦ hdeg_ne3 (hEq ▸ hdz), hzA⟩, hdz⟩
            · rintro ⟨⟨_, hzA⟩, hdz⟩
              exact ⟨hzA, hdz⟩
          rw [hf_eq, hunion, Finset.filter_union,
            Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun z hz1 hz2 ↦
              Finset.disjoint_left.mp hdisj
                (Finset.filter_subset _ _ hz1) (Finset.filter_subset _ _ hz2))]
        have hconn1 : (M.bondGraph.induce (A₁ : Set α)).Connected :=
          induce_reachable_component_connected (Finset.mem_erase.mpr ⟨hc₁h, hc₁A⟩) hA₁_iff
        have hconn2 : (M.bondGraph.induce (A₂ : Set α)).Connected :=
          induce_reachable_component_connected (Finset.mem_erase.mpr ⟨hc₂h, hc₂A⟩) hA₂_iff
        have hdown1 : ∀ c p, p ∈ A₁ → M.parentDigraph.Adj c p → c ∈ A₁ := by
          intro c p hp hcp
          obtain ⟨hp_er, hp_reach⟩ := (hA₁_iff p).mp hp
          obtain ⟨hp_ne, hpA⟩ := Finset.mem_erase.mp hp_er
          have hch : c ≠ h := fun hEq ↦ hhighest p hpA (hEq ▸ hcp)
          have hcA : c ∈ A := hdown c p hpA hcp
          refine (hA₁_iff c).mpr
            ⟨Finset.mem_erase.mpr ⟨hch, hcA⟩, Graph.Reachable.trans ?_ hp_reach⟩
          obtain ⟨e, he⟩ := M.bondGraph_adj_of_parentDigraph hcp
          exact ((Graph.deleteVerts_isLink ..).mpr
            ⟨(Graph.induce_isLink ..).mpr ⟨he, hcA, hpA⟩, hch, hp_ne⟩).reachable
        have hdown2 : ∀ c p, p ∈ A₂ → M.parentDigraph.Adj c p → c ∈ A₂ := by
          intro c p hp hcp
          obtain ⟨hp_er, hp_reach⟩ := (hA₂_iff p).mp hp
          obtain ⟨hp_ne, hpA⟩ := Finset.mem_erase.mp hp_er
          have hch : c ≠ h := fun hEq ↦ hhighest p hpA (hEq ▸ hcp)
          have hcA : c ∈ A := hdown c p hpA hcp
          refine (hA₂_iff c).mpr
            ⟨Finset.mem_erase.mpr ⟨hch, hcA⟩, Graph.Reachable.trans ?_ hp_reach⟩
          obtain ⟨e, he⟩ := M.bondGraph_adj_of_parentDigraph hcp
          exact ((Graph.deleteVerts_isLink ..).mpr
            ⟨(Graph.induce_isLink ..).mpr ⟨he, hcA, hpA⟩, hch, hp_ne⟩).reachable
        have hA₁_sub : A₁ ⊆ A.erase h := fun z hz ↦ ((hA₁_iff z).mp hz).1
        have hA₂_sub : A₂ ⊆ A.erase h := fun z hz ↦ ((hA₂_iff z).mp hz).1
        have hcard1 : A₁.card ≤ k := by
          have hle := Finset.card_le_card hA₁_sub
          rw [Finset.card_erase_of_mem hhA] at hle
          omega
        have hcard2 : A₂.card ≤ k := by
          have hle := Finset.card_le_card hA₂_sub
          rw [Finset.card_erase_of_mem hhA] at hle
          omega
        by_cases h1_ge2 : 2 ≤ (A₁.filter (fun a ↦ M.degree a = 3)).card
        · obtain ⟨B, hBA1, hBne, hBconn, hBdown, hB3⟩ := ih A₁ hcard1
            (hA₁_sub.trans ((Finset.erase_subset h A).trans hAA₀)) hconn1 hdown1 h1_ge2
          exact ⟨B, hBA1.trans (hA₁_sub.trans (Finset.erase_subset h A)),
            hBne, hBconn, hBdown, hB3⟩
        · have h2_ge2 : 2 ≤ (A₂.filter (fun a ↦ M.degree a = 3)).card := by omega
          obtain ⟨B, hBA2, hBne, hBconn, hBdown, hB3⟩ := ih A₂ hcard2
            (hA₂_sub.trans ((Finset.erase_subset h A).trans hAA₀)) hconn2 hdown2 h2_ge2
          exact ⟨B, hBA2.trans (hA₂_sub.trans (Finset.erase_subset h A)),
            hBne, hBconn, hBdown, hB3⟩

/-- **`[DHM25a, Lemma 11.16]`** (`main.tex` line 5212): if `M` is a tree molecule with no top fixed
end and at least two degree-3 atoms, then `M` contains a connected downward-closed subset
`A ⊆ M.atoms` with exactly two degree-3 atoms. -/
theorem lemma_11_16_DHM25a [DecidableEq α] (M : Molecule α β)
    (hT : M.bondGraph.IsTree) (hnoTop : M.noTopFixedEnd)
    (hdeg3 : 2 ≤ (M.atoms.filter (fun a ↦ M.degree a = 3)).card) :
    ∃ A ⊆ M.atoms, A.Nonempty ∧ (M.bondGraph.induce (A : Set α)).Connected ∧
      (∀ c p, p ∈ A → M.parentDigraph.Adj c p → c ∈ A) ∧
      (A.filter (fun a ↦ M.degree a = 3)).card = 2 := by
  have hconn : (M.bondGraph.induce (M.atoms : Set α)).Connected := by
    rw [← Molecule.vertexSet_bondGraph, Graph.induce_vertexSet]
    exact hT.connected
  exact exists_downwardClosed_connected_two_deg3 M hT.isForest hnoTop Finset.Subset.rfl hconn
    (fun c _ _ hcp ↦ (M.parentDigraph_adj_iff.mp hcp).1) hdeg3

end Lemma1116

/-! ### `3COMPUP` cutting algorithm (`[DHM25a, Definition 11.17]`) -/

section ThreeCompUp

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Inner loop of `3COMPUP` on a fixed subset `A` (Steps (2)–(4), `main.tex` lines 5214–5239):
once no degree-2 atoms exist, pick a lowest remaining degree-3 atom `n ∈ M.atoms ∩ A` and
exhaust `S_n = M.descendants n` via `UpBlockTrace`, then cut all remaining degree-2 atoms of `M`,
repeating until `M.atoms ∩ A = ∅` and `M` has no degree-2 atoms. -/
inductive ThreeCompUpBlockTrace :
    Molecule α β → Finset α → Graph α β → List (Finset α) → Graph α β → Prop
  | done (M : Molecule α β) (A : Finset α) (G : Graph α β)
      (hdone : M.atoms ∩ A = ∅) (hno2 : ∀ a ∈ M.atoms, M.degree a ≠ 2) :
      ThreeCompUpBlockTrace M A G [] G
  | cutDegTwo (M : Molecule α β) (A : Finset α) (G : Graph α β) (n : α)
      (hn : n ∈ M.atoms) (hdeg : M.degree n = 2)
      (K : Finset β) (hKsub : K ⊆ M.removedBonds {n})
      (hKdisj : Disjoint E(G) (K : Set β))
      (hKforest : (augmentGraph G M (K : Set β) hKdisj).IsForest)
      (hKmax : ∀ e ∈ M.removedBonds {n} \ K,
        ∀ hKins : Disjoint E(G) ((insert e K : Finset β) : Set β),
          ¬ (augmentGraph G M ((insert e K : Finset β) : Set β) hKins).IsForest)
      (rest : List (Finset α)) (G_final : Graph α β)
      (htail : ThreeCompUpBlockTrace (M.cutAtoms {n}) A
        (augmentGraph G M (K : Set β) hKdisj) rest G_final) :
      ThreeCompUpBlockTrace M A G ({n} :: rest) G_final
  | cutBlock (M : Molecule α β) (A : Finset α) (G : Graph α β) (n : α)
      (hno2 : ∀ a ∈ M.atoms, M.degree a ≠ 2)
      (hn : n ∈ M.atoms ∩ A) (hdeg3 : M.degree n = 3)
      (hlowest : ∀ a ∈ M.atoms ∩ A, M.degree a = 3 → ¬ TransGen M.parentDigraph.Adj a n)
      (steps_b rest : List (Finset α)) (G_mid G_final : Graph α β)
      (hblock : UpBlockTrace M (M.descendants n) G steps_b G_mid)
      (htail : ThreeCompUpBlockTrace (residualMolecule M steps_b) A G_mid rest G_final) :
      ThreeCompUpBlockTrace M A G (steps_b ++ rest) G_final

/-- Full `3COMPUP` cutting execution (`[DHM25a, Definition 11.17]`, `main.tex` lines 5212–5241):
drain degree-2 atoms, repeatedly pick a connected downward-closed subset `A ⊆ M.atoms` with
exactly two degree-3 atoms via `[DHM25a, Lemma 11.16]` and exhaust `A` via `ThreeCompUpBlockTrace`
(Steps (1)–(4)), until every connected downward-closed subset contains at most one degree-3 atom,
then finish off the remaining molecule via `UP` (`UpTrace`, Step (5)). -/
inductive ThreeCompUpTrace : Molecule α β → Graph α β → List (Finset α) → Graph α β → Prop
  | finishUp (M : Molecule α β) (G : Graph α β)
      (hno2 : ∀ a ∈ M.atoms, M.degree a ≠ 2)
      (hle1 : ∀ C ⊆ M.atoms, (M.bondGraph.induce (C : Set α)).Connected →
        (∀ c p, p ∈ C → M.parentDigraph.Adj c p → c ∈ C) →
        (C.filter (fun a ↦ M.degree a = 3)).card ≤ 1)
      (steps : List (Finset α)) (G_final : Graph α β)
      (hup : UpTrace M G steps G_final) :
      ThreeCompUpTrace M G steps G_final
  | cutDegTwo (M : Molecule α β) (G : Graph α β) (n : α)
      (hn : n ∈ M.atoms) (hdeg : M.degree n = 2)
      (K : Finset β) (hKsub : K ⊆ M.removedBonds {n})
      (hKdisj : Disjoint E(G) (K : Set β))
      (hKforest : (augmentGraph G M (K : Set β) hKdisj).IsForest)
      (hKmax : ∀ e ∈ M.removedBonds {n} \ K,
        ∀ hKins : Disjoint E(G) ((insert e K : Finset β) : Set β),
          ¬ (augmentGraph G M ((insert e K : Finset β) : Set β) hKins).IsForest)
      (rest : List (Finset α)) (G_final : Graph α β)
      (htail : ThreeCompUpTrace (M.cutAtoms {n})
        (augmentGraph G M (K : Set β) hKdisj) rest G_final) :
      ThreeCompUpTrace M G ({n} :: rest) G_final
  | stepComp (M : Molecule α β) (G : Graph α β) (A : Finset α)
      (hno2 : ∀ a ∈ M.atoms, M.degree a ≠ 2)
      (hAsub : A ⊆ M.atoms) (hAconn : (M.bondGraph.induce (A : Set α)).Connected)
      (hAdown : ∀ c p, p ∈ A → M.parentDigraph.Adj c p → c ∈ A)
      (hA2 : (A.filter (fun a ↦ M.degree a = 3)).card = 2)
      (steps_a rest : List (Finset α)) (G_mid G_final : Graph α β)
      (hblock : ThreeCompUpBlockTrace M A G steps_a G_mid)
      (htail : ThreeCompUpTrace (residualMolecule M steps_a) G_mid rest G_final) :
      ThreeCompUpTrace M G (steps_a ++ rest) G_final

/-- Every `ThreeCompUpBlockTrace` from a `noTopFixedEnd` molecule `M` induces a valid
`CuttingTrace`, preserves `noTopFixedEnd`, clears `A`, and leaves no degree-2 atoms. -/
theorem ThreeCompUpBlockTrace.cuttingTrace {M : Molecule α β} {A : Finset α}
    {G G_final : Graph α β} {steps : List (Finset α)}
    (hb : ThreeCompUpBlockTrace M A G steps G_final) (hno : M.noTopFixedEnd) :
    CuttingTrace M G steps G_final ∧
      (residualMolecule M steps).noTopFixedEnd ∧
      (residualMolecule M steps).atoms ∩ A = ∅ ∧
      ∀ a ∈ (residualMolecule M steps).atoms, (residualMolecule M steps).degree a ≠ 2 := by
  revert hno
  induction hb with
  | done M A G hdone hno2 =>
    intro hno
    exact ⟨CuttingTrace.nil M G, hno, hdone, hno2⟩
  | cutDegTwo M A G n hn hdeg K hKsub hKdisj hKforest hKmax rest G_final htail ih =>
    intro hno
    have hno_child := M.no_child_of_not_topFixed_degree_eq_two hn (fun e ↦ hno e n) hdeg
    have hno' : (M.cutAtoms {n}).noTopFixedEnd :=
      M.cutAtoms_noTopFixedEnd hno (fun c p hp hcp ↦ by
        rw [Finset.mem_singleton] at hp; subst hp; exact False.elim (hno_child c hcp))
    obtain ⟨hct, hno_fin, hempty_A, hno2_fin⟩ := ih hno'
    exact ⟨CuttingTrace.cons M G {n} rest K hKsub hKdisj hKforest hKmax G_final hct,
      hno_fin, hempty_A, hno2_fin⟩
  | cutBlock M A G n _ _ _ _ steps_b rest G_mid G_final hblock _ ih =>
    intro hno
    obtain ⟨hct_b, hno_mid⟩ := hblock.cuttingTrace (M.descendants_downwardClosed n)
      (fun a _ e ↦ hno e a)
    obtain ⟨hct_t, hno_fin, hempty_A, hno2_fin⟩ := ih hno_mid
    rw [residualMolecule_append]
    exact ⟨cuttingTrace_append hct_b hct_t, hno_fin, hempty_A, hno2_fin⟩

/-- Every `ThreeCompUpTrace` from a `noTopFixedEnd` molecule `M` induces an exhaustive
`CuttingTrace`. -/
theorem ThreeCompUpTrace.cuttingTrace {M : Molecule α β} {G G_final : Graph α β}
    {steps : List (Finset α)} (ht : ThreeCompUpTrace M G steps G_final) (hno : M.noTopFixedEnd) :
    CuttingTrace M G steps G_final ∧ (residualMolecule M steps).atoms = ∅ := by
  revert hno
  induction ht with
  | finishUp M G _ _ steps G_final hup =>
    intro _
    exact hup.cuttingTrace
  | cutDegTwo M G n hn hdeg K hKsub hKdisj hKforest hKmax rest G_final htail ih =>
    intro hno
    have hno_child := M.no_child_of_not_topFixed_degree_eq_two hn (fun e ↦ hno e n) hdeg
    have hno' : (M.cutAtoms {n}).noTopFixedEnd :=
      M.cutAtoms_noTopFixedEnd hno (fun c p hp hcp ↦ by
        rw [Finset.mem_singleton] at hp; subst hp; exact False.elim (hno_child c hcp))
    obtain ⟨hct, hempty⟩ := ih hno'
    exact ⟨CuttingTrace.cons M G {n} rest K hKsub hKdisj hKforest hKmax G_final hct, hempty⟩
  | stepComp M G A _ _ _ _ _ steps_a rest G_mid G_final hblock _ ih =>
    intro hno
    obtain ⟨hct_a, hno_mid, -, -⟩ := hblock.cuttingTrace hno
    obtain ⟨hct_t, hempty⟩ := ih hno_mid
    rw [residualMolecule_append]
    exact ⟨cuttingTrace_append hct_a hct_t, hempty⟩

omit [DecidableEq β] in
private lemma exists_boundary_edge_of_walk {G : Graph α β} {A : Finset α} {R : Finset α}
    {u v : α} (p : (G.induce (A : Set α)).Walk u v) (hu : u ∈ R) (hv : v ∉ R) :
    ∃ y ∈ R ∩ A, ∃ w ∈ A \ R, G.Adj y w := by
  induction p with
  | nil => exact False.elim (hv hu)
  | @cons u w v e hlink q ih =>
    have hwA : w ∈ A := Finset.mem_coe.mp hlink.right_mem
    by_cases hwR : w ∈ R
    · exact ih hwR hv
    · have huA : u ∈ A := Finset.mem_coe.mp hlink.left_mem
      have hlink' := hlink
      rw [Graph.induce_isLink] at hlink'
      exact ⟨u, Finset.mem_inter.mpr ⟨hu, huA⟩, w, Finset.mem_sdiff.mpr ⟨hwA, hwR⟩,
        ⟨e, hlink'.1⟩⟩

private lemma exists_threeCompUpBlockTrace (M₀ M_init : Molecule α β) (A : Finset α)
    (hAsub : A ⊆ M_init.atoms) (hAconn : (M_init.bondGraph.induce (A : Set α)).Connected)
    (hA2 : (A.filter (fun a ↦ M_init.degree a = 3)).card = 2)
    (hM_init_le : M_init.bondGraph ≤ M₀.bondGraph) :
    ∀ k : ℕ, ∀ (pfx : List (Finset α)) (G : Graph α β),
      (residualMolecule M_init pfx).atoms.card ≤ k →
      (residualMolecule M_init pfx).noTopFixedEnd → G ≤s M₀.bondGraph → G.IsForest →
      Disjoint E(G) ((residualMolecule M_init pfx).bonds : Set β) →
      ∃ steps_a G_mid, ThreeCompUpBlockTrace (residualMolecule M_init pfx) A G steps_a G_mid := by
  intro k
  induction k with
  | zero =>
    intro pfx G hk _ _ _ _
    have hempty : (residualMolecule M_init pfx).atoms = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    exact ⟨[], G, ThreeCompUpBlockTrace.done _ A G
      (by rw [hempty, Finset.empty_inter]) (fun a ha ↦ by rw [hempty] at ha; simp at ha)⟩
  | succ k ih =>
    intro pfx G hk hnoM hGspan hGF hGdisj
    set M := residualMolecule M_init pfx
    have hMle_init : M.bondGraph ≤ M_init.bondGraph :=
      residualMolecule_bondGraph_le M_init pfx
    have hMle : M.bondGraph ≤ M₀.bondGraph := hMle_init.trans hM_init_le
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
      have hres_eq : residualMolecule M_init (pfx ++ [{n}]) = M.cutAtoms {n} := by
        rw [residualMolecule_append, residualMolecule_cons, residualMolecule_nil]
      have hcard' : (residualMolecule M_init (pfx ++ [{n}])).atoms.card ≤ k := by
        rw [hres_eq, Molecule.cutAtoms_atoms,
          Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hn),
          Finset.card_singleton]
        omega
      obtain ⟨rest, G_mid, htail⟩ := ih (pfx ++ [{n}])
        (augmentGraph G M (K : Set β) hKdisj) hcard' (hres_eq ▸ hno') hG'span hKforest
        (hres_eq ▸ hdisj')
      rw [hres_eq] at htail
      exact ⟨{n} :: rest, G_mid, ThreeCompUpBlockTrace.cutDegTwo M A G n hn hdegn K hKsub
        hKdisj hKforest (fun e he hKins ↦ hKmax e he hKins) rest G_mid htail⟩
    · push Not at hdeg2
      by_cases hdone : M.atoms ∩ A = ∅
      · exact ⟨[], G, ThreeCompUpBlockTrace.done M A G hdone hdeg2⟩
      · have hneA : (M.atoms ∩ A).Nonempty := Finset.nonempty_iff_ne_empty.mpr hdone
        have hex3 : ∃ y ∈ M.atoms ∩ A, M.degree y = 3 := by
          by_cases hsub : A ⊆ M.atoms
          · have hA3 : (A.filter (fun a ↦ M_init.degree a = 3)).Nonempty :=
              Finset.card_pos.mp (by omega)
            obtain ⟨z, hz⟩ := hA3
            rw [Finset.mem_filter] at hz
            have hzM : z ∈ M.atoms := hsub hz.1
            have hle : M.degree z ≤ M_init.degree z := residualMolecule_degree_le M_init pfx hzM
            have hge : 2 ≤ M.degree z := M.degree_ge_two_of_not_topFixed hzM (fun e ↦ hnoM e z)
            have hne2 := hdeg2 z hzM
            exact ⟨z, Finset.mem_inter.mpr ⟨hzM, hz.1⟩, by omega⟩
          · rw [Finset.not_subset] at hsub
            obtain ⟨x, hxA, hx_notM⟩ := hsub
            obtain ⟨z, hz⟩ := hneA
            obtain ⟨hzM, hzA⟩ := Finset.mem_inter.mp hz
            obtain ⟨p, _⟩ :=
              (hAconn.reachable (Finset.mem_coe.mpr hzA) (Finset.mem_coe.mpr hxA)).exists_isPath
            obtain ⟨y, hy, w, hw, hadj⟩ := exists_boundary_edge_of_walk p hzM hx_notM
            obtain ⟨hyM, hyA⟩ := Finset.mem_inter.mp hy
            obtain ⟨hwA, hw_notM⟩ := Finset.mem_sdiff.mp hw
            have hlt : M.degree y < M_init.degree y :=
              residualMolecule_degree_lt_of_adj M_init pfx
                (Finset.mem_sdiff.mpr ⟨hAsub hwA, hw_notM⟩) hyM hadj.symm
            have hle4 : M_init.degree y ≤ 4 := M_init.degree_le_four (hAsub hyA)
            have hge2 : 2 ≤ M.degree y := M.degree_ge_two_of_not_topFixed hyM (fun e ↦ hnoM e y)
            have hne2 := hdeg2 y hyM
            exact ⟨y, hy, by omega⟩
        let C3 := (M.atoms ∩ A).filter (fun a ↦ M.degree a = 3)
        have hC3ne : C3.Nonempty := by
          obtain ⟨y, hy, hy3⟩ := hex3
          exact ⟨y, Finset.mem_filter.mpr ⟨hy, hy3⟩⟩
        obtain ⟨n, hn3, hmin⟩ := M.exists_minimal_transGen_in hC3ne
        rw [Finset.mem_filter] at hn3
        obtain ⟨hn_inter, hdegn⟩ := hn3
        have hnM : n ∈ M.atoms := (Finset.mem_inter.mp hn_inter).1
        have hlowest :
            ∀ a ∈ M.atoms ∩ A, M.degree a = 3 → ¬ TransGen M.parentDigraph.Adj a n :=
          fun a ha ha3 ↦ hmin a (Finset.mem_filter.mpr ⟨ha, ha3⟩)
        obtain ⟨steps_b, G_mid, hblock⟩ :=
          exists_upBlockTrace_of_downward hGF hGV hGdisj (S₀ := M.descendants n)
        obtain ⟨hct_b, hno_mid⟩ :=
          hblock.cuttingTrace (M.descendants_downwardClosed n) (fun a _ e ↦ hnoM e a)
        obtain ⟨hF_mid, hspan_mid, _, _⟩ := hct_b.invariant hMle hGspan hGF hGdisj
        obtain ⟨hdisj_mid, hatoms_mid, _⟩ := cuttingTrace_state_invariants hct_b hGdisj
        have hdone_b := upBlockTrace_atoms_inter_eq_empty hblock
        have hn_notin : n ∉ (residualMolecule M steps_b).atoms := by
          intro hmem
          have hmem2 : n ∈ (residualMolecule M steps_b).atoms ∩ M.descendants n :=
            Finset.mem_inter.mpr ⟨hmem, Molecule.mem_descendants_self hnM⟩
          rw [hdone_b] at hmem2
          exact Finset.notMem_empty n hmem2
        have hres_eq : residualMolecule M_init (pfx ++ steps_b) = residualMolecule M steps_b := by
          rw [residualMolecule_append]
        have hcard_mid : (residualMolecule M_init (pfx ++ steps_b)).atoms.card ≤ k := by
          rw [hres_eq]
          have hsub : (residualMolecule M steps_b).atoms ⊆ M.atoms.erase n :=
            fun a ha ↦ Finset.mem_erase.mpr ⟨fun hEq ↦ hn_notin (hEq ▸ ha), hatoms_mid ha⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hnM] at hle
          omega
        obtain ⟨rest, G_final, htail⟩ := ih (pfx ++ steps_b) G_mid hcard_mid
          (hres_eq ▸ hno_mid) hspan_mid hF_mid (hres_eq ▸ hdisj_mid)
        rw [hres_eq] at htail
        exact ⟨steps_b ++ rest, G_final, ThreeCompUpBlockTrace.cutBlock M A G n hdeg2
          hn_inter hdegn hlowest steps_b rest G_mid G_final hblock htail⟩

/-- Starting from any intermediate forest `G ≤s M₀.bondGraph` disjoint from `M.bonds`, every
forest molecule `M` with `M.noTopFixedEnd` and `M.bondGraph ≤ M₀.bondGraph` admits a `3COMPUP`
execution `ThreeCompUpTrace` from `G`. -/
theorem ThreeCompUpTrace.exists_from (M₀ M : Molecule α β) (G : Graph α β)
    (hF : M.bondGraph.IsForest) (hno : M.noTopFixedEnd)
    (hMle : M.bondGraph ≤ M₀.bondGraph) (hGspan : G ≤s M₀.bondGraph)
    (hGF : G.IsForest) (hGdisj : Disjoint E(G) (M.bonds : Set β)) :
    ∃ steps G_final, ThreeCompUpTrace M G steps G_final := by
  have hmain : ∀ k : ℕ, ∀ (M : Molecule α β) (G : Graph α β),
      M.atoms.card ≤ k → M.bondGraph.IsForest → M.noTopFixedEnd →
      M.bondGraph ≤ M₀.bondGraph → G ≤s M₀.bondGraph →
      G.IsForest → Disjoint E(G) (M.bonds : Set β) →
      ∃ steps G_final, ThreeCompUpTrace M G steps G_final := by
    intro k
    induction k with
    | zero =>
      intro M G hk _ _ _ _ _ _
      have hempty : M.atoms = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
      refine ⟨[], G, ThreeCompUpTrace.finishUp M G
        (fun a ha ↦ by rw [hempty] at ha; simp at ha)
        (fun C hC _ _ ↦ by
          have : C = ∅ := Finset.subset_empty.mp (hC.trans hempty.subset)
          simp [this])
        [] G (UpTrace.nil M G hempty)⟩
    | succ k ih =>
      intro M G hk hMF hnoM hMle hGspan hGF hGdisj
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
          (augmentGraph G M (K : Set β) hKdisj) hcard' (hMF.anti (cutAtoms_bondGraph_le M {n}))
          hno' ((cutAtoms_bondGraph_le M {n}).trans hMle) hG'span hKforest hdisj'
        exact ⟨{n} :: rest, G_final, ThreeCompUpTrace.cutDegTwo M G n hn hdegn K hKsub hKdisj
          hKforest (fun e he hKins ↦ hKmax e he hKins) rest G_final htail⟩
      · push Not at hdeg2
        by_cases hle1 : ∀ C ⊆ M.atoms, (M.bondGraph.induce (C : Set α)).Connected →
            (∀ c p, p ∈ C → M.parentDigraph.Adj c p → c ∈ C) →
            (C.filter (fun a ↦ M.degree a = 3)).card ≤ 1
        · obtain ⟨steps_u, G_final, hup⟩ :=
            UpTrace.exists_from M₀ M G hnoM hMle hGspan hGF hGdisj
          exact ⟨steps_u, G_final, ThreeCompUpTrace.finishUp M G hdeg2 hle1 steps_u G_final hup⟩
        · push Not at hle1
          obtain ⟨A₀, hA₀sub, hA₀conn, hA₀down, hA₀_ge2⟩ := hle1
          obtain ⟨A, hAA₀, hAne, hAconn, hAdown, hA2⟩ :=
            exists_downwardClosed_connected_two_deg3 M hMF hnoM hA₀sub hA₀conn hA₀down hA₀_ge2
          obtain ⟨steps_a, G_mid, hblock⟩ :=
            exists_threeCompUpBlockTrace M₀ M A (hAA₀.trans hA₀sub) hAconn hA2 hMle
              M.atoms.card [] G le_rfl hnoM hGspan hGF hGdisj
          rw [residualMolecule_nil] at hblock
          obtain ⟨hct_a, hno_mid, hempty_A, -⟩ := hblock.cuttingTrace hnoM
          obtain ⟨hF_mid, hspan_mid, _, _⟩ := hct_a.invariant hMle hGspan hGF hGdisj
          obtain ⟨hdisj_mid, hatoms_mid, hM_mid_le⟩ := cuttingTrace_state_invariants hct_a hGdisj
          obtain ⟨x₀, hx₀A⟩ := hAne
          have hx₀_notin : x₀ ∉ (residualMolecule M steps_a).atoms := by
            intro hx₀M
            have := Finset.mem_inter.mpr ⟨hx₀M, hx₀A⟩
            rw [hempty_A] at this
            exact Finset.notMem_empty x₀ this
          have hcard_mid : (residualMolecule M steps_a).atoms.card ≤ k := by
            have hsub : (residualMolecule M steps_a).atoms ⊆ M.atoms.erase x₀ :=
              fun a ha ↦ Finset.mem_erase.mpr ⟨fun hEq ↦ hx₀_notin (hEq ▸ ha), hatoms_mid ha⟩
            have hle := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (hAA₀.trans hA₀sub hx₀A)] at hle
            omega
          obtain ⟨rest, G_final, htail⟩ := ih (residualMolecule M steps_a) G_mid hcard_mid
            (hMF.anti (residualMolecule_bondGraph_le M steps_a)) hno_mid (hM_mid_le.trans hMle)
            hspan_mid hF_mid hdisj_mid
          exact ⟨steps_a ++ rest, G_final, ThreeCompUpTrace.stepComp M G A hdeg2
            (hAA₀.trans hA₀sub) hAconn hAdown hA2 steps_a rest G_mid G_final hblock htail⟩
  exact hmain M.atoms.card M G le_rfl hF hno hMle hGspan hGF hGdisj

/-- Every forest molecule `M` with `M.noTopFixedEnd` admits an exhaustive `3COMPUP` execution
(`ThreeCompUpTrace`) yielding a Kruskal spanning forest (and spanning tree when connected). -/
theorem ThreeCompUpTrace.exists_exhaustive (M : Molecule α β)
    (hF : M.bondGraph.IsForest) (hno : M.noTopFixedEnd) :
    ∃ steps G_final,
      ThreeCompUpTrace M (Graph.noEdge (M.atoms : Set α) β) steps G_final ∧
      CuttingTrace M (Graph.noEdge (M.atoms : Set α) β) steps G_final ∧
      (residualMolecule M steps).atoms = ∅ := by
  let G₀ := Graph.noEdge (M.atoms : Set α) β
  have hG0_span : G₀ ≤s M.bondGraph :=
    ⟨Graph.noEdge_le_iff.mpr (M.vertexSet_bondGraph ▸ Set.Subset.rfl),
      by rw [Graph.vertexSet_noEdge, M.vertexSet_bondGraph]⟩
  have hG0_F : G₀.IsForest := Graph.isForest_noEdge _
  have hG0_disj : Disjoint E(G₀) (M.bonds : Set β) := by
    rw [Graph.edgeSet_noEdge]; exact Set.empty_disjoint _
  obtain ⟨steps, G_final, ht⟩ :=
    ThreeCompUpTrace.exists_from M M G₀ hF hno le_rfl hG0_span hG0_F hG0_disj
  obtain ⟨hct, hempty⟩ := ht.cuttingTrace hno
  exact ⟨steps, G_final, ht, hct, hempty⟩

end ThreeCompUp

end Papers.arxiv_2609_38061
