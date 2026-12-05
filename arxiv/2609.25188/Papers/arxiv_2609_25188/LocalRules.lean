module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Arrighi, Marin Costes, Luidnel
   Maignan, "Causal graph rewriting", arXiv:2609.25188 (v1), https://arxiv.org/abs/2609.25188v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25188.Graphs

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Lattice

/-!
# Forward Cones, Neighbourhood Schemes, Local Rules, and Space-Time Diagrams

This module formalizes Section 3.2 (forward cones, neighbourhood schemes, extensivity and
idempotence, local rules, position preservation, and boundary/interior preservation) and
Section 4.1 (valid update sequences, space-time diagrams, and space-time backgrounds) of
Pablo Arrighi, Marin Costes, and Luidnel Maignan, *Causal graph rewriting*
(`arXiv:2609.25188v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_25188.IsForwardCone`, `Papers.arxiv_2609_25188.coneSet`,
  `Papers.arxiv_2609_25188.allCones`,
  `Papers.arxiv_2609_25188.exists_not_isForwardCone_inaccessible`
- `Papers.arxiv_2609_25188.NeighbourhoodScheme`,
  `Papers.arxiv_2609_25188.NeighbourhoodScheme.disk`,
  `Papers.arxiv_2609_25188.NeighbourhoodScheme.diskSet`,
  `Papers.arxiv_2609_25188.NeighbourhoodScheme.disk_disk`,
  `Papers.arxiv_2609_25188.nonExtensiveNbhd`,
  `Papers.arxiv_2609_25188.non_extensive_counterexample`
- `Papers.arxiv_2609_25188.LocalRule`, `Papers.arxiv_2609_25188.LocalRule.ext_on_diskSet`,
  `Papers.arxiv_2609_25188.LocalRule.ofDiskAction`
- `Papers.arxiv_2609_25188.posSet_internal_apply_disk_subset`,
  `Papers.arxiv_2609_25188.posSet_internal_apply_subset`,
  `Papers.arxiv_2609_25188.danglingEdges_apply_disk_subset`,
  `Papers.arxiv_2609_25188.mem_internal_apply_of_mem_boundary_of_mem_posSet`,
  `Papers.arxiv_2609_25188.posSet_internal_sdiff_subset_interior`,
  `Papers.arxiv_2609_25188.LocalRule.PreservesInternalPositions`,
  `Papers.arxiv_2609_25188.boundary_and_danglingEdges_preserved`
- `Papers.arxiv_2609_25188.actSeq`, `Papers.arxiv_2609_25188.ValidSeq`,
  `Papers.arxiv_2609_25188.spaceTimeDiagram`,
  `Papers.arxiv_2609_25188.spaceTimeBackgroundVerts`,
  `Papers.arxiv_2609_25188.spaceTimeBackgroundEdges`

## Source correspondence

- `main.tex` (Section 3.2, lines 1341–1708):
  - Def. 3.8 & Fig. 7(c) (lines 1364–1396): `IsForwardCone`, `coneSet`, `allCones`,
    `IsForwardCone.internal_finite`, `IsForwardCone.verts_finite`,
    `IsForwardCone.posSet_verts_finite`, `IsForwardCone.renaming_actGraph`,
    `exists_not_isForwardCone_inaccessible`.
  - Def. 3.9, Rmk. 3.5 & Ex. 3.5 (lines 1411–1510): `NeighbourhoodScheme`,
    `NeighbourhoodScheme.disk`, `NeighbourhoodScheme.diskSet`,
    `NeighbourhoodScheme.nbhd_eq_of_le`, `NeighbourhoodScheme.posSet_internal_disk`,
    `NeighbourhoodScheme.disk_mem_dom`, `NeighbourhoodScheme.nbhd_disk`,
    `NeighbourhoodScheme.disk_disk`, `nonExtensiveNbhd`, `non_extensive_counterexample`.
  - Def. 3.10 & Rmk. 3.6 (lines 1562–1578): `LocalRule`, `LocalRule.ext_on_diskSet`,
    `LocalRule.ofDiskAction`.
  - Lem. 3.2 (lines 1609–1623): `posSet_internal_apply_disk_subset`,
    `disjoint_internal_apply_disk_compl`, `posSet_internal_apply_subset`.
  - Lem. 3.3 & Rmk. 3.7 (lines 1625–1643): `danglingEdges_apply_disk_subset`,
    `mem_internal_apply_of_mem_boundary_of_mem_posSet`,
    `posSet_internal_sdiff_subset_interior`, `LocalRule.PreservesInternalPositions`,
    `boundary_and_danglingEdges_preserved`.
- `main.tex` (Section 4.1, lines 1731–1787):
  - Def. 4.1 (lines 1737–1742): `actSeq`, `ValidSeq`, `validSeq_cons_iff`,
    `validSeq_append_iff`, `validSeq_renaming`.
  - Def. 4.2 (lines 1778–1787): `spaceTimeDiagram`, `spaceTimeBackgroundVerts`,
    `spaceTimeBackgroundEdges`.

## Formalization Notes

In Lemma 3.3 (`\label{lem:border edges are preserved}`, lines 1625–1636), the reverse inclusion
`(A x G).danglingEdges ⊆ G.danglingEdges` and Remark 3.7
(`Name.posSet ((A x G).internal \ G.internal) ⊆ H.interior (N.nbhd x H)`) hold unconditionally,
and every boundary vertex whose position remains in `Name.posSet (A x G).internal` is preserved
(`mem_internal_apply_of_mem_boundary_of_mem_posSet`); full boundary-vertex and forward
dangling-edge preservation holds under `LocalRule.PreservesInternalPositions`
(`boundary_and_danglingEdges_preserved`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2609_25188

open Digraph Digraph.PortGraph Function Relation

/-! ### 1. Forward Cones and Non-Cone Accessibility Witness -/

/-- A causal graph `C` is a forward cone of spatial position `x` in family `S` when `C ∈ S`,
`x` is the position of a past vertex of `C`, and every internal vertex of `C` is reachable from
that past vertex along a directed path lying entirely within `C.internal`. -/
def IsForwardCone {X Pi Sigma : Type*} (S : Set (CausalGraph X Pi Sigma)) (x : X)
    (C : CausalGraph X Pi Sigma) : Prop :=
  C ∈ S ∧ x ∈ Name.posSet C.past ∧ ∀ v ∈ C.internal, ∃ u ∈ C.past, u.pos = x ∧
    ReflTransGen (fun a b ↦ a ∈ C.internal ∧ b ∈ C.internal ∧ C.Adj a b) u v

theorem isForwardCone_def {X Pi Sigma : Type*} (S : Set (CausalGraph X Pi Sigma)) (x : X)
    (C : CausalGraph X Pi Sigma) :
    IsForwardCone S x C = (C ∈ S ∧ x ∈ Name.posSet C.past ∧ ∀ v ∈ C.internal, ∃ u ∈ C.past,
      u.pos = x ∧ ReflTransGen (fun a b ↦ a ∈ C.internal ∧ b ∈ C.internal ∧ C.Adj a b) u v) := by
  rfl

/-- Set of all forward cones at position `x` within family `S`. -/
def coneSet {X Pi Sigma : Type*} (S : Set (CausalGraph X Pi Sigma)) (x : X) :
    Set (CausalGraph X Pi Sigma) := {C | IsForwardCone S x C}

theorem coneSet_def {X Pi Sigma : Type*} (S : Set (CausalGraph X Pi Sigma)) (x : X) :
    coneSet S x = {C | IsForwardCone S x C} := by rfl

@[simp, grind =] theorem mem_coneSet_iff {X Pi Sigma : Type*}
    {S : Set (CausalGraph X Pi Sigma)} {x : X} {C : CausalGraph X Pi Sigma} :
    C ∈ coneSet S x ↔ IsForwardCone S x C := by rfl

/-- Union of `coneSet S x` over all spatial positions `x : X`. -/
def allCones {X Pi Sigma : Type*} (S : Set (CausalGraph X Pi Sigma)) :
    Set (CausalGraph X Pi Sigma) := ⋃ x : X, coneSet S x

theorem allCones_def {X Pi Sigma : Type*} (S : Set (CausalGraph X Pi Sigma)) :
    allCones S = ⋃ x : X, coneSet S x := by rfl

@[simp, grind =] theorem mem_allCones_iff {X Pi Sigma : Type*}
    {S : Set (CausalGraph X Pi Sigma)} {C : CausalGraph X Pi Sigma} :
    C ∈ allCones S ↔ ∃ x : X, IsForwardCone S x C := by simp [allCones]

namespace IsForwardCone
section Cones
variable {X Pi Sigma : Type*} {S : Set (CausalGraph X Pi Sigma)} {x : X}
  {C : CausalGraph X Pi Sigma}

/-- Every forward cone belongs to the ambient family `S`. -/
theorem mem_family (hC : IsForwardCone S x C) : C ∈ S := hC.1

/-- The apex position `x` occurs in `Name.posSet C.past`. -/
theorem mem_posSet_past (hC : IsForwardCone S x C) : x ∈ Name.posSet C.past := hC.2.1

/-- Over a finite port alphabet `Pi`, every forward cone has finitely many internal vertices. -/
theorem internal_finite [Finite Pi] (hC : IsForwardCone S x C) : C.internal.Finite := by
  obtain ⟨t, ht⟩ := Name.mem_posSet_iff.mp hC.2.1
  have hu₀I : (⟨t, x⟩ : Name X) ∈ C.internal := (C.mem_past_iff.mp ht).1
  refine (C.reachable_finite ⟨t, x⟩).subset fun v hv ↦ ?_
  obtain ⟨u, huP, hux, hpath⟩ := hC.2.2 v hv
  have hu_eq : u = ⟨t, x⟩ := C.unique_pos
    (C.mem_verts_iff.mpr (Or.inl (C.mem_past_iff.mp huP).1))
    (C.mem_verts_iff.mpr (Or.inl hu₀I)) hux
  rw [← hu_eq]
  clear hv
  induction hpath with
  | refl => exact .refl
  | tail _ hab ih => exact ih.tail hab.2.2

/-- Over a finite port alphabet `Pi`, every forward cone has finitely many total vertices. -/
theorem verts_finite [Finite Pi] (hC : IsForwardCone S x C) : C.verts.Finite :=
  C.verts_finite_of_internal_finite hC.internal_finite

/-- Over a finite port alphabet `Pi`, the spatial positions of all vertices of a forward cone form
a finite set. -/
theorem posSet_verts_finite [Finite Pi] (hC : IsForwardCone S x C) :
    (Name.posSet C.verts).Finite := Name.posSet_finite hC.verts_finite

/-- Forward cones in a closed graph family are transported to forward cones by renamings. -/
theorem renaming_actGraph (hS : IsClosedFamily S) (hC : IsForwardCone S x C) (R : Renaming X) :
    IsForwardCone S (R.posEquiv x) (R.actGraph C) := by
  refine ⟨hS.renaming_mem hC.1 R, ?_, fun v' hv' ↦ ?_⟩
  · rw [R.past_actGraph C, R.posSet_image_toNameEquiv]; exact ⟨x, hC.2.1, rfl⟩
  · rw [R.actGraph_internal] at hv'
    rcases hv' with ⟨v, hv, rfl⟩
    obtain ⟨u, huP, hux, hpath⟩ := hC.2.2 v hv
    refine ⟨R.toNameEquiv u, by rw [R.past_actGraph]; exact ⟨u, huP, rfl⟩, by simp [hux], ?_⟩
    clear hv
    induction hpath with
    | refl => exact .refl
    | @tail a b _ hab ih =>
      refine ih.tail ⟨by rw [R.actGraph_internal]; exact ⟨a, hab.1, rfl⟩,
        by rw [R.actGraph_internal]; exact ⟨b, hab.2.1, rfl⟩, ?_⟩
      rw [R.actGraph_adj, Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact hab.2.2

end Cones
end IsForwardCone

private lemma isAcyclic_and_isChainFinite_of_no_two_step {V : Type*} {D : Digraph V}
    (hno : ∀ a b c : V, D.Adj a b → ¬ D.Adj b c) : D.IsAcyclic ∧ D.IsChainFinite := by
  have hacyc : D.IsAcyclic := fun v hv ↦ by
    rcases TransGen.tail'_iff.mp hv with ⟨b, hvb, hbv⟩
    rcases reflTransGen_iff_eq_or_transGen.mp hvb with rfl | htr
    · exact hno b b b hbv hbv
    · obtain ⟨a, _, hab⟩ := TransGen.tail'_iff.mp htr; exact hno a b v hab hbv
  refine ⟨hacyc, (isChainFinite_iff_no_infinite_walk hacyc).mpr
    ⟨fun ⟨f, hf⟩ ↦ hno (f 0) (f 1) (f 2) (hf 0) (hf 1),
     fun ⟨f, hf⟩ ↦ hno (f 2) (f 1) (f 0) (hf 1) (hf 0)⟩⟩

/-- Existence of a 2-vertex causal graph `C` over `ℤ` containing a past vertex `⟨0, x⟩` together
with a disconnected internal vertex `⟨0, y⟩` (`x ≠ y`), witnessing `x ∈ Name.posSet C.past` while
violating forward-cone accessibility (`¬ IsForwardCone Set.univ x C`). -/
theorem exists_not_isForwardCone_inaccessible {x y : ℤ} (hxy : x ≠ y) :
    ∃ C : CausalGraph ℤ Bool Bool,
      (⟨0, x⟩ : Name ℤ) ∈ C.past ∧ (⟨0, y⟩ : Name ℤ) ∈ C.internal ∧
      x ∈ Name.posSet C.past ∧ ¬ IsForwardCone Set.univ x C := by
  let ux : Name ℤ := ⟨0, x⟩; let uy : Name ℤ := ⟨0, y⟩
  let P : PortGraph (Name ℤ) Bool Bool :=
    { internal := {ux, uy}, border := ∅, edges := ∅
      state := fun u ↦ if u = ux ∨ u = uy then some false else none }
  have hAC := isAcyclic_and_isChainFinite_of_no_two_step (D := P.toDigraph) fun a b _ hab _ ↦ by
    rw [PortGraph.toDigraph_adj, PortGraph.adj_iff] at hab
    obtain ⟨_, _, he⟩ := hab; exact he
  let C : CausalGraph ℤ Bool Bool :=
    ⟨P, { state_none := fun u hu ↦ by simp [P] at hu; simp [P, hu.1, hu.2]
          disjoint_internal_border := by simp [P]
          edges_mem_verts := fun _ he ↦ he.elim
          edges_not_both_border := fun _ he ↦ he.elim
          border_attached := fun _ hu ↦ hu.elim
          port_saturated := fun _ he ↦ he.elim
          acyclic := hAC.1, chainFinite := hAC.2
          unique_pos := fun u hu v hv hpos ↦ by
            simp only [P, PortGraph.verts_def, Set.union_empty, Set.mem_insert_iff,
              Set.mem_singleton_iff] at hu hv
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
            · rfl
            · exact absurd hpos hxy
            · exact absurd hpos hxy.symm
            · rfl }⟩
  have hCI : C.internal = {ux, uy} := C.internal_def
  have hCE : C.edges = ∅ := C.edges_def
  have huxP : ux ∈ C.past := by
    rw [C.mem_past_iff, hCI]
    refine ⟨Or.inl rfl, fun v hv ↦ ?_⟩
    obtain ⟨_, _, he⟩ := C.adj_iff.mp hv; rw [hCE] at he; exact he
  have huyI : uy ∈ C.internal := by rw [hCI]; exact Or.inr rfl
  refine ⟨C, huxP, huyI, Name.pos_mem_posSet huxP, fun hcone ↦ ?_⟩
  obtain ⟨u, _, hupos, hpath⟩ := hcone.2.2 uy huyI
  have hu_eq : u = uy := by
    cases hpath with
    | refl => rfl
    | @tail a _ _ hab =>
      obtain ⟨_, _, he⟩ := C.adj_iff.mp hab.2.2; rw [hCE] at he; exact he.elim
  exact hxy (hupos.symm.trans (congrArg Name.pos hu_eq))

/-! ### 2. Neighbourhood Schemes, Idempotence, and Non-Extensivity Witness -/

/-- A forward neighbourhood scheme over a causal graph family `S`, assigning to each spatial
position `x` a domain `dom x ⊆ S` and a neighbourhood map `nbhd x` satisfying the cone,
upward-stability, extensivity, and renaming-invariance axioms. -/
structure NeighbourhoodScheme {X Pi Sigma : Type*} (S : Set (CausalGraph X Pi Sigma)) where
  /-- Domain `dom x ⊆ S` of graphs containing enough information around `x`. -/
  dom : X → Set (CausalGraph X Pi Sigma)
  /-- Neighbourhood position selector `nbhd x G` around position `x`. -/
  nbhd : X → CausalGraph X Pi Sigma → Set X
  /-- Every domain `dom x` is a subset of `S`. -/
  dom_subset : ∀ x : X, dom x ⊆ S
  /-- On `dom x`, `nbhd x G` selects internal positions inducing a forward cone of `x`. -/
  cone : ∀ {x : X} {G : CausalGraph X Pi Sigma}, G ∈ dom x →
    nbhd x G ⊆ Name.posSet G.internal ∧ IsForwardCone S x (G.inducePos (nbhd x G))
  /-- Upward stability of `dom x` within `S` above the induced neighbourhood disk. -/
  stability : ∀ {x : X} {G H : CausalGraph X Pi Sigma},
    G ∈ dom x → H ∈ S → G.inducePos (nbhd x G) ≤ H → H ∈ dom x
  /-- Extensivity: any intermediate graph `H ∈ S` between the disk and `G` has the same disk. -/
  extensivity : ∀ {x : X} {G H : CausalGraph X Pi Sigma},
    G ∈ dom x → H ∈ S → G.inducePos (nbhd x G) ≤ H → H ≤ G →
      G.inducePos (nbhd x G) = H.inducePos (nbhd x H)
  /-- Equivariance of `dom` under vertex renamings. -/
  renaming_dom : ∀ {x : X} {G : CausalGraph X Pi Sigma},
    G ∈ dom x → ∀ R : Renaming X, R.actGraph G ∈ dom (R.posEquiv x)
  /-- Equivariance of `nbhd` under vertex renamings. -/
  renaming_nbhd : ∀ {x : X} {G : CausalGraph X Pi Sigma},
    G ∈ dom x → ∀ R : Renaming X, nbhd (R.posEquiv x) (R.actGraph G) = R.posEquiv '' nbhd x G

namespace NeighbourhoodScheme
section Basic
variable {X Pi Sigma : Type*} {S : Set (CausalGraph X Pi Sigma)} (N : NeighbourhoodScheme S)

/-- Induced neighbourhood disk `G.inducePos (N.nbhd x G)` of `G` around position `x`. -/
noncomputable def disk (x : X) (G : CausalGraph X Pi Sigma) : CausalGraph X Pi Sigma :=
  G.inducePos (N.nbhd x G)

theorem disk_def (x : X) (G : CausalGraph X Pi Sigma) :
    N.disk x G = G.inducePos (N.nbhd x G) := by rfl

/-- Set of neighbourhood disks `{N.disk x G | G ∈ N.dom x}` around position `x`. -/
def diskSet (x : X) : Set (CausalGraph X Pi Sigma) := {D | ∃ G ∈ N.dom x, D = N.disk x G}

theorem diskSet_def (x : X) : N.diskSet x = {D | ∃ G ∈ N.dom x, D = N.disk x G} := by rfl

@[simp, grind =] theorem mem_diskSet_iff {x : X} {D : CausalGraph X Pi Sigma} :
    D ∈ N.diskSet x ↔ ∃ G ∈ N.dom x, D = N.disk x G := by rfl

theorem disk_mem_diskSet {x : X} {G : CausalGraph X Pi Sigma} (hG : G ∈ N.dom x) :
    N.disk x G ∈ N.diskSet x := ⟨G, hG, rfl⟩

theorem disk_le (x : X) (G : CausalGraph X Pi Sigma) : N.disk x G ≤ G :=
  G.inducePos_le (N.nbhd x G)

theorem disk_mem_family {x : X} {G : CausalGraph X Pi Sigma} (hG : G ∈ N.dom x) :
    N.disk x G ∈ S := (N.cone hG).2.1

theorem diskSet_subset (x : X) : N.diskSet x ⊆ S := by
  rintro _ ⟨G, hG, rfl⟩; exact N.disk_mem_family hG

@[simp] theorem actGraph_mem_dom_iff (R : Renaming X) (x : X) (G : CausalGraph X Pi Sigma) :
    R.actGraph G ∈ N.dom (R.posEquiv x) ↔ G ∈ N.dom x := by
  refine ⟨fun h ↦ ?_, fun h ↦ N.renaming_dom h R⟩
  have h' := N.renaming_dom h R.symm
  have hpos : R.symm.posEquiv (R.posEquiv x) = x := by
    have h1 := congrArg Name.pos (R.toNameEquiv.symm_apply_apply ⟨0, x⟩)
    rwa [← R.toNameEquiv_symm, Renaming.toNameEquiv_pos, Renaming.toNameEquiv_pos] at h1
  rwa [R.symm_actGraph_actGraph, hpos] at h'

/-- Internal positions of `N.disk x G` coincide with `N.nbhd x G` whenever `G ∈ N.dom x`. -/
theorem posSet_internal_disk {x : X} {G : CausalGraph X Pi Sigma} (hG : G ∈ N.dom x) :
    Name.posSet (N.disk x G).internal = N.nbhd x G :=
  G.posSet_internal_inducePos_of_subset (N.cone hG).1

/-- Any intermediate graph `H ∈ S` with `N.disk x G ≤ H ≤ G` has the same neighbourhood set
as `G`. -/
theorem nbhd_eq_of_le {x : X} {G H : CausalGraph X Pi Sigma} (hG : G ∈ N.dom x) (hH : H ∈ S)
    (hdisk : N.disk x G ≤ H) (hle : H ≤ G) : N.nbhd x G = N.nbhd x H := by
  have hHdom : H ∈ N.dom x := N.stability hG hH hdisk
  rw [← N.posSet_internal_disk hG, ← N.posSet_internal_disk hHdom, N.disk_def, N.disk_def,
    N.extensivity hG hH hdisk hle]

/-- Equivariance of neighbourhood disks under vertex renamings. -/
theorem disk_actGraph {x : X} {G : CausalGraph X Pi Sigma} (hG : G ∈ N.dom x) (R : Renaming X) :
    N.disk (R.posEquiv x) (R.actGraph G) = R.actGraph (N.disk x G) := by
  rw [disk_def, disk_def, N.renaming_nbhd hG R, R.actGraph_inducePos]

/-- Every disk `N.disk x G` extracted from `G ∈ N.dom x` itself lies in `N.dom x`. -/
theorem disk_mem_dom {x : X} {G : CausalGraph X Pi Sigma} (hG : G ∈ N.dom x) :
    N.disk x G ∈ N.dom x := N.stability hG (N.disk_mem_family hG) le_rfl

/-- Idempotence of the neighbourhood position selector on disks. -/
@[simp] theorem nbhd_disk {x : X} {G : CausalGraph X Pi Sigma} (hG : G ∈ N.dom x) :
    N.nbhd x (N.disk x G) = N.nbhd x G :=
  (N.nbhd_eq_of_le hG (N.disk_mem_family hG) le_rfl (N.disk_le x G)).symm

/-- Idempotence of disk extraction: `N.disk x (N.disk x G) = N.disk x G`. -/
@[simp] theorem disk_disk {x : X} {G : CausalGraph X Pi Sigma} (hG : G ∈ N.dom x) :
    N.disk x (N.disk x G) = N.disk x G :=
  (N.extensivity hG (N.disk_mem_family hG) le_rfl (N.disk_le x G)).symm

end Basic
end NeighbourhoodScheme

/-- Non-local candidate neighbourhood selector on `CausalGraph ℤ Bool Bool` that inspects whether
any internal vertex globally carries state `some true`, returning `{x - 1, x, x + 1}` if so and
`{x}` otherwise. -/
noncomputable def nonExtensiveNbhd (x : ℤ) (H : CausalGraph ℤ Bool Bool) : Set ℤ :=
  @ite _ (∃ u ∈ H.internal, H.state u = some true) (Classical.propDecidable _)
    {x - 1, x, x + 1} {x}

theorem nonExtensiveNbhd_of_exists_true (x : ℤ) {H : CausalGraph ℤ Bool Bool}
    (h : ∃ u ∈ H.internal, H.state u = some true) :
    nonExtensiveNbhd x H = {x - 1, x, x + 1} := by
  classical
  rw [nonExtensiveNbhd, ite_eq_left_iff.mpr fun hc ↦ absurd h hc]

theorem nonExtensiveNbhd_of_forall_ne_true (x : ℤ) {H : CausalGraph ℤ Bool Bool}
    (h : ¬ ∃ u ∈ H.internal, H.state u = some true) :
    nonExtensiveNbhd x H = {x} := by
  classical
  rw [nonExtensiveNbhd, ite_eq_right_iff.mpr fun hc ↦ absurd hc h]

/-- Explicit causal graphs `G` and `H` over `ℤ` demonstrating that `nonExtensiveNbhd` satisfies
the forward-cone condition on both `G` and `H` with `G = H.inducePos (nonExtensiveNbhd x H) ≤ H`,
yet violates idempotence and extensivity because `H` contains a disconnected `true`-state internal
vertex outside `{x - 1, x, x + 1}` whereas `G` contains only `false`-state vertices. -/
theorem non_extensive_counterexample (x : ℤ) :
    ∃ G H : CausalGraph ℤ Bool Bool,
      G = H.inducePos (nonExtensiveNbhd x H) ∧
      IsForwardCone Set.univ x (G.inducePos (nonExtensiveNbhd x G)) ∧
      IsForwardCone Set.univ x (H.inducePos (nonExtensiveNbhd x H)) ∧
      nonExtensiveNbhd x H = {x - 1, x, x + 1} ∧
      nonExtensiveNbhd x (H.inducePos (nonExtensiveNbhd x H)) = {x} ∧
      nonExtensiveNbhd x (H.inducePos (nonExtensiveNbhd x H)) ≠ nonExtensiveNbhd x H ∧
      (H.inducePos (nonExtensiveNbhd x H)).inducePos
        (nonExtensiveNbhd x (H.inducePos (nonExtensiveNbhd x H))) ≠
          H.inducePos (nonExtensiveNbhd x H) := by
  let ux : Name ℤ := ⟨0, x⟩; let ul : Name ℤ := ⟨0, x - 1⟩
  let ur : Name ℤ := ⟨0, x + 1⟩; let uz : Name ℤ := ⟨0, x + 2⟩
  let el : PortName ℤ Bool × PortName ℤ Bool := (⟨ux, false⟩, ⟨ul, false⟩)
  let er : PortName ℤ Bool × PortName ℤ Bool := (⟨ux, true⟩, ⟨ur, true⟩)
  let PG : PortGraph (Name ℤ) Bool Bool :=
    { internal := {ux, ul, ur}, border := ∅, edges := {el, er}
      state := fun u ↦ if u = ux ∨ u = ul ∨ u = ur then some false else none }
  let PH : PortGraph (Name ℤ) Bool Bool :=
    { internal := {ux, ul, ur, uz}, border := ∅, edges := {el, er}
      state := fun u ↦ if u = uz then some true
        else if u = ux ∨ u = ul ∨ u = ur then some false else none }
  have hnoG : ∀ a b c : Name ℤ, PG.toDigraph.Adj a b → ¬ PG.toDigraph.Adj b c := by
    intro a b c hab hbc
    rw [PortGraph.toDigraph_adj, PortGraph.adj_iff] at hab hbc
    obtain ⟨p, q, hab⟩ := hab; obtain ⟨p', q', hbc⟩ := hbc
    rcases hab with hab | hab <;> rcases hbc with hbc | hbc <;>
      (have h1 := congrArg (Name.pos ∘ PortRef.vertex ∘ Prod.snd) hab
       have h2 := congrArg (Name.pos ∘ PortRef.vertex ∘ Prod.fst) hbc
       dsimp [el, er, ul, ur, ux] at h1 h2; omega)
  have hACG := isAcyclic_and_isChainFinite_of_no_two_step hnoG
  have hPH_dig : PH.toDigraph = PG.toDigraph := by ext a b; simp [PH, PG]
  have hsat : ∀ e₁ ∈ ({el, er} : Set (PortName ℤ Bool × PortName ℤ Bool)),
      ∀ e₂ ∈ ({el, er} : Set (PortName ℤ Bool × PortName ℤ Bool)),
        e₁.1 ≠ e₂.2 ∧ (e₁.1 = e₂.1 ↔ e₁.2 = e₂.2) := by
    rintro e₁ (rfl | rfl) e₂ (rfl | rfl)
    · refine ⟨fun h ↦ ?_, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
      have hp := congrArg (Name.pos ∘ PortRef.vertex) h; dsimp [el, ux, ul] at hp; omega
    · exact ⟨by simp [el, er], ⟨by simp [el, er], by simp [el, er]⟩⟩
    · exact ⟨by simp [el, er], ⟨by simp [el, er], by simp [el, er]⟩⟩
    · refine ⟨fun h ↦ ?_, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
      have hp := congrArg (Name.pos ∘ PortRef.vertex) h; dsimp [er, ux, ur] at hp; omega
  let G : CausalGraph ℤ Bool Bool :=
    ⟨PG, { state_none := fun u hu ↦ by simp [PG] at hu; simp [PG, hu.1, hu.2.1, hu.2.2]
           disjoint_internal_border := by simp [PG]
           edges_mem_verts := by rintro e (rfl | rfl) <;> simp [PG, PortGraph.verts_def, el, er]
           edges_not_both_border := by rintro e (rfl | rfl) <;> simp [PG, el, er]
           border_attached := fun _ hu ↦ hu.elim, port_saturated := hsat
           acyclic := hACG.1, chainFinite := hACG.2
           unique_pos := fun u hu v hv hpos ↦ by
             simp only [PG, PortGraph.verts_def, Set.union_empty, Set.mem_insert_iff,
               Set.mem_singleton_iff] at hu hv
             rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
               dsimp [ux, ul, ur] at hpos <;> first | rfl | omega }⟩
  let H : CausalGraph ℤ Bool Bool :=
    ⟨PH, { state_none := fun u hu ↦ by
             simp [PH] at hu; simp [PH, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2]
           disjoint_internal_border := by simp [PH]
           edges_mem_verts := by rintro e (rfl | rfl) <;> simp [PH, PortGraph.verts_def, el, er]
           edges_not_both_border := by rintro e (rfl | rfl) <;> simp [PH, el, er]
           border_attached := fun _ hu ↦ hu.elim, port_saturated := hsat
           acyclic := hPH_dig ▸ hACG.1, chainFinite := hPH_dig ▸ hACG.2
           unique_pos := fun u hu v hv hpos ↦ by
             simp only [PH, PortGraph.verts_def, Set.union_empty, Set.mem_insert_iff,
               Set.mem_singleton_iff] at hu hv
             rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
               dsimp [ux, ul, ur, uz] at hpos <;> first | rfl | omega }⟩
  have hGI : G.internal = {ux, ul, ur} := G.internal_def
  have hGB : G.border = ∅ := G.border_def
  have hGE : G.edges = {el, er} := G.edges_def
  have hGS : G.state = PG.state := G.state_def
  have hHI : H.internal = {ux, ul, ur, uz} := H.internal_def
  have hHB : H.border = ∅ := H.border_def
  have hHE : H.edges = {el, er} := H.edges_def
  have hHS : H.state = PH.state := H.state_def
  have hnbhdH : nonExtensiveNbhd x H = {x - 1, x, x + 1} :=
    nonExtensiveNbhd_of_exists_true x
      ⟨uz, by rw [hHI]; exact Or.inr (Or.inr (Or.inr rfl)), by rw [hHS]; simp [PH]⟩
  have hnbhdG : nonExtensiveNbhd x G = {x} := by
    refine nonExtensiveNbhd_of_forall_ne_true x ?_
    rintro ⟨u, hu, hst⟩; rw [hGI] at hu; rw [hGS] at hst
    rcases hu with rfl | rfl | rfl <;> simp [PG] at hst
  have hGH : G = H.inducePos (nonExtensiveNbhd x H) := by
    rw [hnbhdH]; apply CausalGraph.ext
    · ext u
      rw [CausalGraph.inducePos_internal, Set.mem_inter_iff, Name.mem_liftPos_iff, hGI, hHI]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
        · exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr rfl)⟩
      · rintro ⟨rfl | rfl | rfl | rfl, hp⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · dsimp [uz] at hp; omega
    · ext w
      rw [CausalGraph.inducePos_border, hGB, H.verts_def, hHI, hHB, hHE]
      simp only [Set.mem_empty_iff_false, false_iff, Set.mem_sep_iff, not_and]
      rintro ⟨_, hwNot⟩ ⟨e, rfl | rfl, _, rfl | rfl⟩
      · exact hwNot ⟨Or.inl rfl, Name.mem_liftPos_iff.mpr (Or.inr (Or.inl rfl))⟩
      · exact hwNot ⟨Or.inr (Or.inl rfl), Name.mem_liftPos_iff.mpr (Or.inl rfl)⟩
      · exact hwNot ⟨Or.inl rfl, Name.mem_liftPos_iff.mpr (Or.inr (Or.inl rfl))⟩
      · exact hwNot ⟨Or.inr (Or.inr (Or.inl rfl)), Name.mem_liftPos_iff.mpr (Or.inr (Or.inr rfl))⟩
    · ext e
      rw [CausalGraph.inducePos_edges, hGE, hHE, hHI, Set.mem_sep_iff]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun h ↦ ⟨h, ?_⟩, fun h ↦ h.1⟩
      rcases h with rfl | rfl <;>
        exact Or.inl ⟨Or.inl rfl, Name.mem_liftPos_iff.mpr (Or.inr (Or.inl rfl))⟩
    · intro u hu; rw [hGI] at hu
      have huH : u ∈ H.internal := by
        rw [hHI]; rcases hu with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      have hpos : u.pos ∈ ({x - 1, x, x + 1} : Set ℤ) := by
        rcases hu with rfl | rfl | rfl <;> simp [ux, ul, ur]
      have hunz : u ≠ uz := by
        rcases hu with rfl | rfl | rfl <;> intro h <;>
          (have hp := congrArg Name.pos h; dsimp [ux, ul, ur, uz] at hp; omega)
      rw [H.inducePos_state_of_mem _ huH hpos, hGS, hHS]
      rcases hu with rfl | rfl | rfl <;> simp [PG, PH, hunz]
  have huxG : ux ∈ G.internal := by rw [hGI]; exact Or.inl rfl
  have hux_pastG : ux ∈ G.past := by
    rw [G.mem_past_iff]
    refine ⟨huxG, fun v hv ↦ ?_⟩
    obtain ⟨p, q, he⟩ := G.adj_iff.mp hv; rw [hGE] at he
    rcases he with h | h <;>
      (have hp := congrArg (Name.pos ∘ PortRef.vertex ∘ Prod.snd) h
       dsimp [el, er, ux, ul, ur] at hp; omega)
  have hconeG : IsForwardCone Set.univ x (G.inducePos (nonExtensiveNbhd x G)) := by
    rw [hnbhdG]
    have hux_pastGx : ux ∈ (G.inducePos {x}).past := by
      rw [(G.inducePos {x}).mem_past_iff, G.inducePos_internal, Set.mem_inter_iff,
        Name.mem_liftPos_iff]
      refine ⟨⟨huxG, rfl⟩, fun v hv ↦ (G.mem_past_iff.mp hux_pastG).2 v ?_⟩
      rw [G.inducePos_def, G.induce_adj_iff] at hv; exact hv.1
    refine ⟨trivial, Name.pos_mem_posSet hux_pastGx, fun v hv ↦ ?_⟩
    rw [G.inducePos_internal, Set.mem_inter_iff, Name.mem_liftPos_iff] at hv
    have hv_eq : v = ux := G.unique_pos (G.mem_verts_iff.mpr (Or.inl hv.1))
      (G.mem_verts_iff.mpr (Or.inl huxG)) hv.2
    exact ⟨ux, hux_pastGx, rfl, hv_eq ▸ .refl⟩
  have hconeH : IsForwardCone Set.univ x (H.inducePos (nonExtensiveNbhd x H)) := by
    rw [← hGH]
    refine ⟨trivial, Name.pos_mem_posSet hux_pastG, fun v hv ↦ ⟨ux, hux_pastG, rfl, ?_⟩⟩
    rw [hGI] at hv
    rcases hv with rfl | rfl | rfl
    · exact .refl
    · exact ReflTransGen.single ⟨huxG, by rw [hGI]; exact Or.inr (Or.inl rfl),
        G.adj_iff.mpr ⟨false, false, by rw [hGE]; exact Or.inl rfl⟩⟩
    · exact ReflTransGen.single ⟨huxG, by rw [hGI]; exact Or.inr (Or.inr rfl),
        G.adj_iff.mpr ⟨true, true, by rw [hGE]; exact Or.inr rfl⟩⟩
  refine ⟨G, H, hGH, hconeG, hconeH, hnbhdH, by rw [← hGH, hnbhdG], ?_, ?_⟩
  · rw [← hGH, hnbhdG, hnbhdH]; intro h
    have hmem : x - 1 ∈ ({x} : Set ℤ) := h.symm ▸ Or.inl rfl; simp at hmem
  · rw [← hGH, hnbhdG]; intro heq
    have hsub : Name.posSet G.internal ⊆ {x} := (G.inducePos_eq_self_iff {x}).mp heq
    have hul : ul ∈ G.internal := by rw [hGI]; exact Or.inr (Or.inl rfl)
    have hmem : x - 1 ∈ ({x} : Set ℤ) := hsub (Name.pos_mem_posSet hul); simp at hmem

/-! ### 3. Local Rules, Determination by Disks, and Disk-Action Constructor -/

/-- A local rewriting rule `A` associated with neighbourhood scheme `N` on family `S`:
a renaming-equivariant operator mapping `S` into `S`, acting outside `N.dom x` as the identity
and decomposing on `G ∈ N.dom x` as `(A x (N.disk x G)).join (G.inducePos (N.nbhd x G)ᶜ)` while
preserving disk borders. -/
structure LocalRule {X Pi Sigma : Type*} {S : Set (CausalGraph X Pi Sigma)}
    (N : NeighbourhoodScheme S) where
  /-- Underlying graph rewrite operator `(x, G) ↦ A_x G`. -/
  apply : X → CausalGraph X Pi Sigma → CausalGraph X Pi Sigma
  /-- Closure of `S` under `apply x`. -/
  apply_mem : ∀ {x : X} {G : CausalGraph X Pi Sigma}, G ∈ S → apply x G ∈ S
  /-- Equivariance of `apply` under vertex renamings on `S`. -/
  renaming_invariant : ∀ {x : X} {G : CausalGraph X Pi Sigma}, G ∈ S → ∀ R : Renaming X,
    apply (R.posEquiv x) (R.actGraph G) = R.actGraph (apply x G)
  /-- Compatibility of the rewritten disk with the complementary context subgraph. -/
  compatible_on_dom : ∀ {x : X} {G : CausalGraph X Pi Sigma}, G ∈ N.dom x →
    CausalGraph.Compatible (apply x (N.disk x G)) (G.inducePos (N.nbhd x G)ᶜ)
  /-- Locality decomposition `A_x G = (A_x (N.disk x G)) ⊔ G_{\overline{N_x(G)}}` on `N.dom x`. -/
  apply_of_mem_dom : ∀ {x : X} {G : CausalGraph X Pi Sigma}, G ∈ N.dom x →
    apply x G = (apply x (N.disk x G)).join (G.inducePos (N.nbhd x G)ᶜ)
  /-- Trivial action `A_x G = G` when `G ∈ S \ N.dom x`. -/
  apply_of_not_mem_dom : ∀ {x : X} {G : CausalGraph X Pi Sigma},
    G ∈ S → G ∉ N.dom x → apply x G = G
  /-- Border preservation `(A_x (N.disk x G)).border = (N.disk x G).border` on disks. -/
  border_eq_on_disk : ∀ {x : X} {G : CausalGraph X Pi Sigma}, G ∈ N.dom x →
    (apply x (N.disk x G)).border = (N.disk x G).border

namespace LocalRule
section Basic
variable {X Pi Sigma : Type*} {S : Set (CausalGraph X Pi Sigma)} {N : NeighbourhoodScheme S}

/-- Coercion allowing `A x G` notation for `LocalRule.apply A x G`. -/
instance instCoeFun :
    CoeFun (LocalRule N) (fun _ ↦ X → CausalGraph X Pi Sigma → CausalGraph X Pi Sigma) :=
  ⟨LocalRule.apply⟩

@[ext] theorem ext {A₁ A₂ : LocalRule N} (h : ∀ x : X, ∀ G, A₁ x G = A₂ x G) : A₁ = A₂ := by
  cases A₁; cases A₂; simp only [mk.injEq]; funext x G; exact h x G

/-- Two local rules that agree on every neighbourhood disk `D ∈ N.diskSet x` agree on every
graph `G ∈ S`. -/
theorem ext_on_diskSet {A₁ A₂ : LocalRule N}
    (h : ∀ x : X, ∀ D ∈ N.diskSet x, A₁ x D = A₂ x D) (x : X) {G : CausalGraph X Pi Sigma}
    (hG : G ∈ S) : A₁ x G = A₂ x G := by
  by_cases hdom : G ∈ N.dom x
  · rw [A₁.apply_of_mem_dom hdom, A₂.apply_of_mem_dom hdom,
      h x (N.disk x G) (N.disk_mem_diskSet hdom)]
  · rw [A₁.apply_of_not_mem_dom hG hdom, A₂.apply_of_not_mem_dom hG hdom]

private lemma disk_compl_eq_empty {x : X} {D : CausalGraph X Pi Sigma} (hD : D ∈ N.diskSet x) :
    D.inducePos (N.nbhd x D)ᶜ = CausalGraph.empty := by
  obtain ⟨G, hG, rfl⟩ := hD
  refine (N.disk x G).inducePos_eq_empty_of_disjoint ?_
  rw [N.posSet_internal_disk hG, N.nbhd_disk hG]
  exact disjoint_compl_right

/-- Constructs a `LocalRule N` from an on-site disk transformation `diskAct` that preserves disk
borders, is renaming-equivariant on `N.diskSet`, and recombines compatibly inside `S` with the
complement context `G.inducePos (N.nbhd x G)ᶜ` for every `G ∈ N.dom x`. -/
noncomputable def ofDiskAction
    (diskAct : X → CausalGraph X Pi Sigma → CausalGraph X Pi Sigma)
    (hcompat : ∀ {x : X} {G : CausalGraph X Pi Sigma}, G ∈ N.dom x →
      CausalGraph.Compatible (diskAct x (N.disk x G)) (G.inducePos (N.nbhd x G)ᶜ))
    (hmem : ∀ {x : X} {G : CausalGraph X Pi Sigma}, G ∈ N.dom x →
      (diskAct x (N.disk x G)).join (G.inducePos (N.nbhd x G)ᶜ) ∈ S)
    (hborder : ∀ {x : X} {D : CausalGraph X Pi Sigma}, D ∈ N.diskSet x →
      (diskAct x D).border = D.border)
    (hren : ∀ {x : X} {D : CausalGraph X Pi Sigma}, D ∈ N.diskSet x → ∀ R : Renaming X,
      diskAct (R.posEquiv x) (R.actGraph D) = R.actGraph (diskAct x D)) : LocalRule N := by
  classical
  let fn : X → CausalGraph X Pi Sigma → CausalGraph X Pi Sigma := fun x G ↦
    if G ∈ N.dom x then (diskAct x (N.disk x G)).join (G.inducePos (N.nbhd x G)ᶜ) else G
  have hfn_disk : ∀ {x : X} {D : CausalGraph X Pi Sigma}, D ∈ N.diskSet x →
      fn x D = diskAct x D := by
    rintro x _ ⟨G, hG, rfl⟩
    have hDdom : N.disk x G ∈ N.dom x := N.disk_mem_dom hG
    dsimp [fn]
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd hDdom hc, N.disk_disk hG,
      disk_compl_eq_empty ⟨G, hG, rfl⟩, CausalGraph.join_empty_right]
  refine
    { apply := fn
      apply_mem := fun {x G} hGS ↦ by
        dsimp [fn]
        split_ifs with hdom
        · exact hmem hdom
        · exact hGS
      renaming_invariant := fun {x G} _ R ↦ by
        dsimp [fn]
        by_cases hdom : G ∈ N.dom x
        · have hRdom : R.actGraph G ∈ N.dom (R.posEquiv x) := N.renaming_dom hdom R
          have hcompl_img : (N.nbhd (R.posEquiv x) (R.actGraph G))ᶜ =
              R.posEquiv '' (N.nbhd x G)ᶜ := by
            rw [N.renaming_nbhd hdom R]; ext z; simp only [Set.mem_compl_iff, Set.mem_image]
            refine ⟨fun hz ↦ ⟨R.posEquiv.symm z, fun h ↦ hz ⟨_, h, R.posEquiv.apply_symm_apply z⟩,
              R.posEquiv.apply_symm_apply z⟩, ?_⟩
            rintro ⟨w, hw, rfl⟩ ⟨w', hw', hw'w⟩
            exact hw (R.posEquiv.injective hw'w ▸ hw')
          rw [ite_eq_left_iff.mpr fun hc ↦ absurd hRdom hc,
            ite_eq_left_iff.mpr fun hc ↦ absurd hdom hc, N.disk_actGraph hdom R,
            hren (N.disk_mem_diskSet hdom) R, hcompl_img, ← R.actGraph_inducePos, R.actGraph_join]
        · have hRdom : R.actGraph G ∉ N.dom (R.posEquiv x) :=
            fun h ↦ hdom ((N.actGraph_mem_dom_iff R x G).mp h)
          rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hRdom,
            ite_eq_right_iff.mpr fun hc ↦ absurd hc hdom]
      compatible_on_dom := fun hdom ↦ by
        rw [hfn_disk (N.disk_mem_diskSet hdom)]; exact hcompat hdom
      apply_of_mem_dom := fun hdom ↦ by
        rw [hfn_disk (N.disk_mem_diskSet hdom)]
        dsimp [fn]; exact ite_eq_left_iff.mpr fun hc ↦ absurd hdom hc
      apply_of_not_mem_dom := fun _ hnot ↦ by
        dsimp [fn]; exact ite_eq_right_iff.mpr fun hc ↦ absurd hc hnot
      border_eq_on_disk := fun hdom ↦ by
        rw [hfn_disk (N.disk_mem_diskSet hdom)]; exact hborder (N.disk_mem_diskSet hdom) }

theorem ofDiskAction_apply_of_mem_diskSet
    (diskAct : X → CausalGraph X Pi Sigma → CausalGraph X Pi Sigma)
    (hcompat : ∀ {x : X} {G : CausalGraph X Pi Sigma}, G ∈ N.dom x →
      CausalGraph.Compatible (diskAct x (N.disk x G)) (G.inducePos (N.nbhd x G)ᶜ))
    (hmem : ∀ {x : X} {G : CausalGraph X Pi Sigma}, G ∈ N.dom x →
      (diskAct x (N.disk x G)).join (G.inducePos (N.nbhd x G)ᶜ) ∈ S)
    (hborder : ∀ {x : X} {D : CausalGraph X Pi Sigma}, D ∈ N.diskSet x →
      (diskAct x D).border = D.border)
    (hren : ∀ {x : X} {D : CausalGraph X Pi Sigma}, D ∈ N.diskSet x → ∀ R : Renaming X,
      diskAct (R.posEquiv x) (R.actGraph D) = R.actGraph (diskAct x D))
    {x : X} {D : CausalGraph X Pi Sigma} (hD : D ∈ N.diskSet x) :
    ofDiskAction diskAct hcompat hmem hborder hren x D = diskAct x D := by
  classical
  obtain ⟨G, hG, rfl⟩ := hD
  have hDdom : N.disk x G ∈ N.dom x := N.disk_mem_dom hG
  change (if N.disk x G ∈ N.dom x then _ else _) = _
  rw [ite_eq_left_iff.mpr fun hc ↦ absurd hDdom hc, N.disk_disk hG,
    disk_compl_eq_empty ⟨G, hG, rfl⟩, CausalGraph.join_empty_right]

end Basic
end LocalRule

/-! ### 4. Position Preservation and Disjointness from Context -/

private lemma exists_disjoint_equiv_of_finite {X : Type*} [Infinite X] {F : Set X} (hF : F.Finite)
    {x y : X} (hx : x ∈ F) (hy : y ∉ F) :
    ∃ ρ : X ≃ X, ρ x = y ∧ Disjoint F (ρ '' F) := by
  classical
  have hxy : x ≠ y := fun h ↦ hy (h ▸ hx)
  have hFdiff_fin : (F \ {x}).Finite := hF.sdiff
  have _ : Finite ↑(F \ {x}) := hFdiff_fin.to_subtype
  obtain ⟨n, ⟨eFin⟩⟩ := Finite.exists_equiv_fin ↑(F \ {x})
  have hcompl_inf : (F ∪ {y})ᶜ.Infinite := fun hfin ↦ Set.infinite_univ <| by
    rw [← Set.union_compl_self (F ∪ {y})]
    exact (hF.union (Set.finite_singleton y)).union hfin
  have _ : Infinite ↑((F ∪ {y})ᶜ) := hcompl_inf.to_subtype
  let emb := Infinite.natEmbedding ↑((F ∪ {y})ᶜ)
  let g : ↑(F \ {x}) → X := fun z ↦ (emb (eFin z).1).1
  have hg_inj : Injective g := fun z₁ z₂ h ↦
    eFin.injective (Fin.ext (emb.injective (Subtype.ext h)))
  have hg_notF : ∀ z : ↑(F \ {x}), g z ∉ F := fun z hzF ↦ (emb (eFin z).1).2 (Or.inl hzF)
  have hg_ney : ∀ z : ↑(F \ {x}), g z ≠ y := fun z hzy ↦ (emb (eFin z).1).2 (Or.inr hzy)
  have hg_nex : ∀ z : ↑(F \ {x}), g z ≠ x := fun z hzx ↦ hg_notF z (hzx ▸ hx)
  let toFun : X → X := fun w ↦
    if hwx : w = x then y
    else if w = y then x
    else if hwF : w ∈ F then g ⟨w, hwF, hwx⟩
    else if hG : ∃ z : ↑(F \ {x}), g z = w then (Classical.choose hG).1
    else w
  have ht_x : toFun x = y := by
    dsimp only [toFun]; split_ifs with h1
    · rfl
    · exact absurd rfl h1
  have ht_y : toFun y = x := by
    dsimp only [toFun]; split_ifs with h1 h2
    all_goals first | rfl | exact absurd h1 hxy.symm | exact absurd rfl h2
  have ht_F : ∀ z : ↑(F \ {x}), toFun z.1 = g z := fun z ↦ by
    dsimp only [toFun]; split_ifs with h1 h2 h3
    · exact absurd h1 z.2.2
    · exact absurd (h2 ▸ z.2.1) hy
    · rfl
    · exact absurd z.2.1 h3
    · exact absurd z.2.1 h3
  have ht_g : ∀ z : ↑(F \ {x}), toFun (g z) = z.1 := fun z ↦ by
    dsimp only [toFun]; split_ifs with h1 h2 h3 h4
    · exact absurd h1 (hg_nex z)
    · exact absurd h2 (hg_ney z)
    · exact absurd h3 (hg_notF z)
    · exact congrArg Subtype.val (hg_inj (Classical.choose_spec h4))
    · exact absurd ⟨z, rfl⟩ h4
  have hinv : Involutive toFun := fun w ↦ by
    by_cases hwx : w = x
    · rw [hwx, ht_x, ht_y]
    · by_cases hwy : w = y
      · rw [hwy, ht_y, ht_x]
      · by_cases hwF : w ∈ F
        · rw [ht_F ⟨w, hwF, hwx⟩, ht_g ⟨w, hwF, hwx⟩]
        · by_cases hG : ∃ z : ↑(F \ {x}), g z = w
          · obtain ⟨z, rfl⟩ := hG; rw [ht_g z, ht_F z]
          · have hnone : toFun w = w := by dsimp only [toFun]; split_ifs; rfl
            rw [hnone, hnone]
  let ρ : X ≃ X := ⟨toFun, toFun, hinv, hinv⟩
  have hρ_apply : ∀ w : X, ρ w = toFun w := fun _ ↦ rfl
  refine ⟨ρ, (hρ_apply x).trans ht_x, Set.disjoint_left.mpr ?_⟩
  rintro a haF ⟨b, hbF, rfl⟩
  rw [hρ_apply] at haF
  by_cases hbx : b = x
  · subst hbx; rw [ht_x] at haF; exact hy haF
  · rw [ht_F ⟨b, hbF, hbx⟩] at haF; exact hg_notF ⟨b, hbF, hbx⟩ haF

section Preservation
variable {X Pi Sigma : Type*} {S : Set (CausalGraph X Pi Sigma)}

/-- On a closed graph family `S` over infinite positions `X` and finite port alphabet `Pi`, the
action of any local rule `A` on a disk `N.disk x G` (`G ∈ N.dom x`) creates internal vertices only
at positions already belonging to `N.nbhd x G`. -/
theorem posSet_internal_apply_disk_subset [Infinite X] [Finite Pi] (hS : IsClosedFamily S)
    {N : NeighbourhoodScheme S} (A : LocalRule N) {x : X} {G : CausalGraph X Pi Sigma}
    (hG : G ∈ N.dom x) :
    Name.posSet (A x (N.disk x G)).internal ⊆ N.nbhd x G := by
  classical
  let D := N.disk x G
  have hD_dom : D ∈ N.dom x := N.disk_mem_dom hG
  have hD_cone : IsForwardCone S x D := (N.cone hG).2
  have hD_mem : D ∈ S := hD_cone.1
  have hposD : Name.posSet D.internal = N.nbhd x G := N.posSet_internal_disk hG
  intro y hyA
  obtain ⟨t₁, ht₁⟩ := Name.mem_posSet_iff.mp hyA
  by_contra hy_not
  have hy_notI : y ∉ Name.posSet D.internal := hposD.symm ▸ hy_not
  have hy_notB : y ∉ Name.posSet D.border := fun hB ↦ by
    obtain ⟨tb, htb⟩ := Name.mem_posSet_iff.mp hB
    rw [← A.border_eq_on_disk hG] at htb
    have heq : (⟨t₁, y⟩ : Name X) = ⟨tb, y⟩ :=
      (A x D).unique_pos ((A x D).mem_verts_iff.mpr (Or.inl ht₁))
        ((A x D).mem_verts_iff.mpr (Or.inr htb)) rfl
    exact (A x D).not_mem_border_of_mem_internal ht₁ (heq ▸ htb)
  let F : Set X := Name.posSet D.verts
  have hy_notF : y ∉ F := by
    change y ∉ Name.posSet D.verts; rw [D.verts_def, Name.posSet_union]
    exact fun h ↦ h.elim hy_notI hy_notB
  obtain ⟨t₀, ht₀P⟩ := Name.mem_posSet_iff.mp hD_cone.2.1
  have ht₀I : (⟨t₀, x⟩ : Name X) ∈ D.internal := (D.mem_past_iff.mp ht₀P).1
  have hx_F : x ∈ F := Name.pos_mem_posSet (D.mem_verts_iff.mpr (Or.inl ht₀I))
  obtain ⟨ρ, hρx, hdisjF⟩ :=
    exists_disjoint_equiv_of_finite hD_cone.posSet_verts_finite hx_F hy_notF
  let R : Renaming X := ⟨ρ, fun z ↦ if z = x then (t₁ + 1) - t₀ else 0⟩
  have hdisj_pos : Disjoint (Name.posSet D.verts) (Name.posSet (R.actGraph D).verts) := by
    rw [R.posSet_actGraph_verts]; exact hdisjF
  have hdisj_verts : Disjoint D.verts (R.actGraph D).verts :=
    CausalGraph.disjoint_verts_of_disjoint_posSet hdisj_pos
  have hcomp_DR : CausalGraph.Compatible D (R.actGraph D) :=
    CausalGraph.compatible_of_disjoint_posSet_verts hdisj_pos
  let D' := D.join (R.actGraph D)
  have hD'_mem : D' ∈ S :=
    hS.disjoint_posSet_join_mem hD_mem (hS.renaming_mem hD_mem R) hdisj_pos
  have hD_le_D' : D ≤ D' := CausalGraph.le_join_left hcomp_DR
  have hD'_dom : D' ∈ N.dom x :=
    N.stability hD_dom hD'_mem (by rw [← N.disk_def, N.disk_disk hG]; exact hD_le_D')
  have hdiskD'_le_D : N.disk x D' ≤ D := by
    have hdisk_le_D' : N.disk x D' ≤ D' := N.disk_le x D'
    rw [CausalGraph.le_iff_eq_induce_internal.mp hdisk_le_D',
      CausalGraph.le_iff_eq_induce_internal.mp hD_le_D']
    refine CausalGraph.induce_mono le_rfl fun v hv ↦ ?_
    obtain ⟨u, huP, hux, hpath⟩ := (N.cone hD'_dom).2.2.2 v hv
    have huD' : u ∈ D'.verts := CausalGraph.verts_subset_of_le hdisk_le_D'
      ((N.disk x D').mem_verts_iff.mpr (Or.inl ((N.disk x D').mem_past_iff.mp huP).1))
    have ht₀D' : (⟨t₀, x⟩ : Name X) ∈ D'.verts :=
      CausalGraph.verts_subset_of_le hD_le_D' (D.mem_verts_iff.mpr (Or.inl ht₀I))
    have hu_eq : u = ⟨t₀, x⟩ := D'.unique_pos huD' ht₀D' hux
    have hpathD' : ReflTransGen D'.Adj ⟨t₀, x⟩ v := by
      rw [← hu_eq]
      clear hv
      induction hpath with
      | refl => exact .refl
      | tail _ hab ih =>
        obtain ⟨p, q, he⟩ := (N.disk x D').adj_iff.mp hab.2.2
        exact ih.tail (D'.adj_iff.mpr ⟨p, q, CausalGraph.edges_subset_of_le hdisk_le_D' he⟩)
    have hv_vertsD : v ∈ D.verts := by
      have hstep : ∀ {a b : Name X}, ReflTransGen D'.Adj a b → a ∈ D.verts → b ∈ D.verts := by
        intro a b htr ha
        induction htr with
        | refl => exact ha
        | @tail w z _ hwz ih =>
          obtain ⟨p, q, he⟩ := D'.adj_iff.mp hwz
          rw [CausalGraph.join_edges hcomp_DR] at he
          exact he.elim (fun heD ↦ (D.edges_mem_verts heD).2) fun heRD ↦
            absurd ((R.actGraph D).edges_mem_verts heRD).1
              (Set.disjoint_left.mp hdisj_verts ih)
      exact hstep hpathD' (D.mem_verts_iff.mpr (Or.inl ht₀I))
    have hvD'I : v ∈ D'.internal := CausalGraph.internal_subset_of_le hdisk_le_D' hv
    rw [CausalGraph.join_internal hcomp_DR] at hvD'I
    exact hvD'I.resolve_right fun hvRD ↦
      Set.disjoint_left.mp hdisj_verts hv_vertsD ((R.actGraph D).mem_verts_iff.mpr (Or.inl hvRD))
  have hdisk_eq : N.disk x D' = D :=
    (N.extensivity hD'_dom hD_mem hdiskD'_le_D hD_le_D').trans (N.disk_disk hG)
  have hnbhd_eq : N.nbhd x D' = N.nbhd x G :=
    (N.nbhd_eq_of_le hD'_dom hD_mem hdiskD'_le_D hD_le_D').trans (N.nbhd_disk hG)
  have hcomp_final : CausalGraph.Compatible (A x D) (D'.inducePos (N.nbhd x G)ᶜ) := by
    have hc := A.compatible_on_dom hD'_dom; rwa [hdisk_eq, hnbhd_eq] at hc
  have hw_RD : (⟨t₁ + 1, y⟩ : Name X) ∈ (R.actGraph D).internal := by
    rw [R.actGraph_internal]
    refine ⟨⟨t₀, x⟩, ht₀I, ?_⟩
    ext
    · simp [R]
    · simp [R, hρx]
  have hw_compl : (⟨t₁ + 1, y⟩ : Name X) ∈ (D'.inducePos (N.nbhd x G)ᶜ).internal := by
    rw [D'.inducePos_internal, Set.mem_inter_iff, Name.mem_liftPos_iff,
      CausalGraph.join_internal hcomp_DR]
    exact ⟨Or.inr hw_RD, hy_not⟩
  rw [CausalGraph.compatible_def] at hcomp_final
  obtain ⟨K, hAK, hCK⟩ := hcomp_final
  have h_eq : (⟨t₁, y⟩ : Name X) = ⟨t₁ + 1, y⟩ :=
    K.unique_pos (CausalGraph.verts_subset_of_le hAK ((A x D).mem_verts_iff.mpr (Or.inl ht₁)))
      (CausalGraph.verts_subset_of_le hCK
        ((D'.inducePos (N.nbhd x G)ᶜ).mem_verts_iff.mpr (Or.inl hw_compl))) rfl
  have ht_eq := congrArg Name.time h_eq; dsimp at ht_eq; omega

/-- Internal vertices of the rewritten disk `A x (N.disk x G)` are disjoint from internal vertices
of the complement context `G.inducePos (N.nbhd x G)ᶜ`. -/
theorem disjoint_internal_apply_disk_compl [Infinite X] [Finite Pi] (hS : IsClosedFamily S)
    {N : NeighbourhoodScheme S} (A : LocalRule N) {x : X} {G : CausalGraph X Pi Sigma}
    (hG : G ∈ N.dom x) :
    Disjoint (A x (N.disk x G)).internal (G.inducePos (N.nbhd x G)ᶜ).internal := by
  refine Set.disjoint_left.mpr fun u huA huC ↦ ?_
  rw [G.inducePos_internal, Set.mem_inter_iff, Name.mem_liftPos_iff, Set.mem_compl_iff] at huC
  exact huC.2 (posSet_internal_apply_disk_subset hS A hG (Name.pos_mem_posSet huA))

/-- Position preservation for local rules: for every `G ∈ S`, the internal positions of `A x G`
are contained in the internal positions of `G`. -/
theorem posSet_internal_apply_subset [Infinite X] [Finite Pi] (hS : IsClosedFamily S)
    {N : NeighbourhoodScheme S} (A : LocalRule N) {x : X} {G : CausalGraph X Pi Sigma}
    (hG : G ∈ S) : Name.posSet (A x G).internal ⊆ Name.posSet G.internal := by
  by_cases hdom : G ∈ N.dom x
  · rw [A.apply_of_mem_dom hdom, CausalGraph.join_internal (A.compatible_on_dom hdom),
      Name.posSet_union]
    exact Set.union_subset ((posSet_internal_apply_disk_subset hS A hdom).trans (N.cone hdom).1)
      (Name.posSet_mono (CausalGraph.internal_subset_of_le (G.inducePos_le _)))
  · rw [A.apply_of_not_mem_dom hG hdom]

/-! ### 5. Boundary Preservation, Dangling Edges, and Interior Modification -/

private lemma disk_border_subset_compl_internal {N : NeighbourhoodScheme S} {x : X}
    {H : CausalGraph X Pi Sigma} (hsub : (N.disk x H).verts ⊆ H.internal) :
    (N.disk x H).border ⊆ (H.inducePos (N.nbhd x H)ᶜ).internal := by
  intro v hvB
  have hvH : v ∈ H.internal := hsub ((N.disk x H).mem_verts_iff.mpr (Or.inr hvB))
  have hvNot : v.pos ∉ N.nbhd x H := fun hpos ↦
    (N.disk x H).not_mem_internal_of_mem_border hvB (by
      rw [N.disk_def, H.inducePos_internal, Set.mem_inter_iff, Name.mem_liftPos_iff]
      exact ⟨hvH, hpos⟩)
  rw [H.inducePos_internal, Set.mem_inter_iff, Name.mem_liftPos_iff]
  exact ⟨hvH, hvNot⟩

/-- Unconditional reverse dangling-edge inclusion on sufficiently large disks: whenever
`G = N.disk x H` with `H ∈ N.dom x` and `G.verts ⊆ H.internal`, every dangling edge of `A x G`
was already a dangling edge of `G`. -/
theorem danglingEdges_apply_disk_subset [Infinite X] [Finite Pi] (hS : IsClosedFamily S)
    {N : NeighbourhoodScheme S} (A : LocalRule N) {x : X} {H G : CausalGraph X Pi Sigma}
    (hH : H ∈ N.dom x) (hGH : N.disk x H = G) (hsub : G.verts ⊆ H.internal) :
    (A x G).danglingEdges ⊆ G.danglingEdges := by
  subst hGH
  have hBsub : (N.disk x H).border ⊆ (H.inducePos (N.nbhd x H)ᶜ).internal :=
    disk_border_subset_compl_internal hsub
  have hcomp := A.compatible_on_dom hH
  intro e heDang
  obtain ⟨heA, heB⟩ := (A x (N.disk x H)).mem_danglingEdges_iff.mp heDang
  rw [A.border_eq_on_disk hH] at heB
  refine (N.disk x H).mem_danglingEdges_iff.mpr ⟨?_, heB⟩
  let C := H.inducePos (N.nbhd x H)ᶜ
  let J := (A x (N.disk x H)).join C
  have hAJ : A x (N.disk x H) ≤ J := CausalGraph.le_join_left hcomp
  have hCJ : C ≤ J := CausalGraph.le_join_right hcomp
  have heC : e ∈ C.edges := by
    rw [CausalGraph.le_iff_eq_induce_internal.mp hCJ, J.induce_edges,
      Set.inter_eq_right.mpr (CausalGraph.internal_subset_of_le hCJ)]
    exact ⟨CausalGraph.edges_subset_of_le hAJ heA, heB.imp (fun h ↦ hBsub h) (fun h ↦ hBsub h)⟩
  have heH : e ∈ H.edges := CausalGraph.edges_subset_of_le (H.inducePos_le _) heC
  rw [N.disk_def, H.inducePos_edges]
  refine ⟨heH, ?_⟩
  rcases (A x (N.disk x H)).edges_not_both_border heA with h1A | h2A
  · have hp1 : e.1.vertex.pos ∈ N.nbhd x H :=
      posSet_internal_apply_disk_subset hS A hH (Name.pos_mem_posSet h1A)
    exact Or.inl ⟨H.mem_internal_of_pos_mem_posSet (H.edges_mem_verts heH).1
      ((N.cone hH).1 hp1), Name.mem_liftPos_iff.mpr hp1⟩
  · have hp2 : e.2.vertex.pos ∈ N.nbhd x H :=
      posSet_internal_apply_disk_subset hS A hH (Name.pos_mem_posSet h2A)
    exact Or.inr ⟨H.mem_internal_of_pos_mem_posSet (H.edges_mem_verts heH).2
      ((N.cone hH).1 hp2), Name.mem_liftPos_iff.mpr hp2⟩

/-- Unconditional boundary-vertex stability for retained positions: for `G = N.disk x H` with
`H ∈ N.dom x` and `G.verts ⊆ H.internal`, any internal boundary vertex `u ∈ G.internal` whose
spatial position still occurs in `Name.posSet (A x G).internal` keeps its exact vertex name
`u ∈ (A x G).internal`. -/
theorem mem_internal_apply_of_mem_boundary_of_mem_posSet {N : NeighbourhoodScheme S}
    (A : LocalRule N) {x : X} {H G : CausalGraph X Pi Sigma} (hH : H ∈ N.dom x)
    (hGH : N.disk x H = G) (hsub : G.verts ⊆ H.internal) {u : Name X} (hu : u ∈ G.internal)
    (hbound : u.pos ∈ H.boundary (N.nbhd x H))
    (hpos : u.pos ∈ Name.posSet (A x G).internal) : u ∈ (A x G).internal := by
  subst hGH
  obtain ⟨v, ⟨hvH, hvNotG⟩, e, heDang, huv⟩ :=
    H.exists_internal_danglingEdge_of_mem_boundary (N.cone hH).1 hsub hu hbound
  let C := H.inducePos (N.nbhd x H)ᶜ
  have hvCI : v ∈ H.internal ∩ Name.liftPos (N.nbhd x H)ᶜ := by
    refine ⟨hvH, Name.mem_liftPos_iff.mpr fun hp ↦ hvNotG ?_⟩
    rw [H.inducePos_internal]; exact ⟨hvH, Name.mem_liftPos_iff.mpr hp⟩
  have heH : e ∈ H.edges :=
    CausalGraph.edges_subset_of_le (N.disk_le x H)
      ((N.disk x H).mem_danglingEdges_iff.mp heDang).1
  have heC : e ∈ C.edges := by
    rw [H.inducePos_edges]
    exact ⟨heH, huv.elim (fun h ↦ Or.inr (h.2.symm ▸ hvCI)) (fun h ↦ Or.inl (h.1.symm ▸ hvCI))⟩
  have huCV : u ∈ C.verts :=
    huv.elim (fun h ↦ h.1 ▸ (C.edges_mem_verts heC).1) (fun h ↦ h.2 ▸ (C.edges_mem_verts heC).2)
  obtain ⟨t', ht'⟩ := Name.mem_posSet_iff.mp hpos
  have hcomp := A.compatible_on_dom hH
  rw [CausalGraph.compatible_def] at hcomp
  obtain ⟨K, hAK, hCK⟩ := hcomp
  have heq : (⟨t', u.pos⟩ : Name X) = u :=
    K.unique_pos (CausalGraph.verts_subset_of_le hAK
      ((A x (N.disk x H)).mem_verts_iff.mpr (Or.inl ht')))
      (CausalGraph.verts_subset_of_le hCK huCV) rfl
  exact heq ▸ ht'

/-- Only names of interior vertices can be modified: for `G = N.disk x H` with `H ∈ N.dom x` and
`G.verts ⊆ H.internal`, every new internal vertex name in `(A x G).internal \ G.internal` lies at
a position in the interior `H.interior (N.nbhd x H)`. -/
theorem posSet_internal_sdiff_subset_interior [Infinite X] [Finite Pi] (hS : IsClosedFamily S)
    {N : NeighbourhoodScheme S} (A : LocalRule N) {x : X} {H G : CausalGraph X Pi Sigma}
    (hH : H ∈ N.dom x) (hGH : N.disk x H = G) (hsub : G.verts ⊆ H.internal) :
    Name.posSet ((A x G).internal \ G.internal) ⊆ H.interior (N.nbhd x H) := by
  subst hGH
  intro y hyDiff
  obtain ⟨t', ht'A, ht'NotG⟩ := Name.mem_posSet_iff.mp hyDiff
  have hy_nbhd : y ∈ N.nbhd x H :=
    posSet_internal_apply_disk_subset hS A hH (Name.pos_mem_posSet ht'A)
  have hyU : y ∈ H.interior (N.nbhd x H) ∪ H.boundary (N.nbhd x H) := by
    rwa [H.interior_union_boundary]
  rcases hyU with hyInt | hyBnd
  · exact hyInt
  · obtain ⟨t, htG⟩ : ∃ t : ℤ, (⟨t, y⟩ : Name X) ∈ (N.disk x H).internal := by
      rwa [← Name.mem_posSet_iff, N.posSet_internal_disk hH]
    have htA : (⟨t, y⟩ : Name X) ∈ (A x (N.disk x H)).internal :=
      mem_internal_apply_of_mem_boundary_of_mem_posSet A hH rfl hsub htG hyBnd
        (Name.mem_posSet_iff.mpr ⟨t', ht'A⟩)
    have heq : (⟨t', y⟩ : Name X) = ⟨t, y⟩ :=
      (A x (N.disk x H)).unique_pos ((A x (N.disk x H)).mem_verts_iff.mpr (Or.inl ht'A))
        ((A x (N.disk x H)).mem_verts_iff.mpr (Or.inl htA)) rfl
    exact absurd (heq ▸ htG) ht'NotG

/-- Condition that a local rule retains every spatial position of each rewritten disk's internal
vertex set (`Name.posSet (N.disk x G).internal ⊆ Name.posSet (A x (N.disk x G)).internal`). -/
def LocalRule.PreservesInternalPositions {N : NeighbourhoodScheme S} (A : LocalRule N) : Prop :=
  ∀ x : X, ∀ G ∈ N.dom x,
    Name.posSet (N.disk x G).internal ⊆ Name.posSet (A x (N.disk x G)).internal

theorem LocalRule.preservesInternalPositions_def {N : NeighbourhoodScheme S} (A : LocalRule N) :
    A.PreservesInternalPositions = ∀ x : X, ∀ G ∈ N.dom x,
      Name.posSet (N.disk x G).internal ⊆ Name.posSet (A x (N.disk x G)).internal := by rfl

/-- Over infinite `X` and finite `Pi` on a closed family `S`, `A.PreservesInternalPositions` is
equivalent to exact preservation `Name.posSet (A x G).internal = Name.posSet G.internal` for all
`G ∈ S`. -/
theorem LocalRule.preservesInternalPositions_iff_forall_posSet_eq [Infinite X] [Finite Pi]
    (hS : IsClosedFamily S) {N : NeighbourhoodScheme S} (A : LocalRule N) :
    A.PreservesInternalPositions ↔
      ∀ x : X, ∀ G ∈ S, Name.posSet (A x G).internal = Name.posSet G.internal := by
  refine ⟨fun hP x G hGS ↦ Set.Subset.antisymm (posSet_internal_apply_subset hS A hGS) ?_,
    fun heq x G hdom ↦ (heq x (N.disk x G) (N.disk_mem_family hdom)).symm.subset⟩
  by_cases hdom : G ∈ N.dom x
  · intro y hyG
    obtain ⟨t, ht⟩ := Name.mem_posSet_iff.mp hyG
    rw [A.apply_of_mem_dom hdom, CausalGraph.join_internal (A.compatible_on_dom hdom),
      Name.posSet_union]
    by_cases hy : y ∈ N.nbhd x G
    · exact Or.inl (hP x G hdom ((N.posSet_internal_disk hdom).symm ▸ hy))
    · refine Or.inr (Name.mem_posSet_iff.mpr ⟨t, ?_⟩)
      rw [G.inducePos_internal]; exact ⟨ht, Name.mem_liftPos_iff.mpr hy⟩
  · rw [A.apply_of_not_mem_dom hGS hdom]

/-- Full boundary-vertex and dangling-edge preservation for position-preserving local rules on
sufficiently large disks (`G = N.disk x H`, `H ∈ N.dom x`, `G.verts ⊆ H.internal`). -/
theorem boundary_and_danglingEdges_preserved [Infinite X] [Finite Pi] (hS : IsClosedFamily S)
    {N : NeighbourhoodScheme S} {A : LocalRule N} (hP : A.PreservesInternalPositions) {x : X}
    {H G : CausalGraph X Pi Sigma} (hH : H ∈ N.dom x) (hGH : N.disk x H = G)
    (hsub : G.verts ⊆ H.internal) :
    (∀ u ∈ G.internal, u.pos ∈ H.boundary (N.nbhd x H) → u ∈ (A x G).internal) ∧
      G.danglingEdges = (A x G).danglingEdges := by
  subst hGH
  have hBnd : ∀ u ∈ (N.disk x H).internal,
      u.pos ∈ H.boundary (N.nbhd x H) → u ∈ (A x (N.disk x H)).internal :=
    fun u hu hbound ↦ mem_internal_apply_of_mem_boundary_of_mem_posSet A hH rfl hsub hu hbound
      (hP x H hH (Name.pos_mem_posSet hu))
  refine ⟨hBnd, Set.Subset.antisymm ?_ (danglingEdges_apply_disk_subset hS A hH rfl hsub)⟩
  intro e heDang
  obtain ⟨heG, heB⟩ := (N.disk x H).mem_danglingEdges_iff.mp heDang
  refine (A x (N.disk x H)).mem_danglingEdges_iff.mpr ⟨?_, (A.border_eq_on_disk hH).symm ▸ heB⟩
  let C := H.inducePos (N.nbhd x H)ᶜ
  have hBsub : (N.disk x H).border ⊆ C.internal := disk_border_subset_compl_internal hsub
  have heH : e ∈ H.edges := CausalGraph.edges_subset_of_le (N.disk_le x H) heG
  have heC : e ∈ C.edges := by
    rw [H.inducePos_edges]
    exact ⟨heH, heB.imp (fun h ↦ H.inducePos_internal _ ▸ hBsub h)
      (fun h ↦ H.inducePos_internal _ ▸ hBsub h)⟩
  have hcomp := A.compatible_on_dom hH
  let J := (A x (N.disk x H)).join C
  have hAJ : A x (N.disk x H) ≤ J := CausalGraph.le_join_left hcomp
  have hCJ : C ≤ J := CausalGraph.le_join_right hcomp
  rw [CausalGraph.le_iff_eq_induce_internal.mp hAJ, J.induce_edges,
    Set.inter_eq_right.mpr (CausalGraph.internal_subset_of_le hAJ)]
  refine ⟨CausalGraph.edges_subset_of_le hCJ heC, ?_⟩
  have h_end_in_A : ∀ {u v : Name X}, u ∈ (N.disk x H).internal → v ∈ (N.disk x H).border →
      ((e.1.vertex = u ∧ e.2.vertex = v) ∨ (e.1.vertex = v ∧ e.2.vertex = u)) →
        u ∈ (A x (N.disk x H)).internal := by
    intro u v huI hvB huv
    have huH_nbhd : u ∈ H.internal ∧ u.pos ∈ N.nbhd x H := by
      have hu' := huI
      rwa [N.disk_def, H.inducePos_internal, Set.mem_inter_iff, Name.mem_liftPos_iff] at hu'
    refine hBnd u huI (H.mem_boundary_iff.mpr ⟨huH_nbhd.2, fun hInt ↦ ?_⟩)
    have hvC := hBsub hvB
    rw [H.inducePos_internal, Set.mem_inter_iff, Name.mem_liftPos_iff] at hvC
    refine hvC.2 ((H.mem_interior_iff.mp hInt).2 (Name.pos_mem_posSet ?_))
    have he_u : e ∈ (H.inducePos {u.pos}).edges := by
      rw [H.inducePos_edges]
      refine ⟨heH, huv.elim
        (fun h ↦ Or.inl ⟨h.1 ▸ huH_nbhd.1, Name.mem_liftPos_iff.mpr (by simp [h.1])⟩)
        (fun h ↦ Or.inr ⟨h.2 ▸ huH_nbhd.1, Name.mem_liftPos_iff.mpr (by simp [h.2])⟩)⟩
    exact huv.elim (fun h ↦ h.2 ▸ ((H.inducePos {u.pos}).edges_mem_verts he_u).2)
      (fun h ↦ h.1 ▸ ((H.inducePos {u.pos}).edges_mem_verts he_u).1)
  rcases (N.disk x H).edges_not_both_border heG with h1I | h2I
  · exact Or.inl (h_end_in_A h1I
      (heB.resolve_left ((N.disk x H).not_mem_border_of_mem_internal h1I)) (Or.inl ⟨rfl, rfl⟩))
  · exact Or.inr (h_end_in_A h2I
      (heB.resolve_right ((N.disk x H).not_mem_border_of_mem_internal h2I)) (Or.inr ⟨rfl, rfl⟩))

end Preservation

/-! ### 6. Valid Update Sequences, Space-Time Diagrams, and Backgrounds -/

section Dynamics
variable {X Pi Sigma : Type*} {S : Set (CausalGraph X Pi Sigma)}

/-- Right-to-left sequential application `A_ω G` of a list of update positions `ω : List X`, where
`actSeq A (y :: ω) G = A y (actSeq A ω G)`. -/
def actSeq {N : NeighbourhoodScheme S} (A : LocalRule N) :
    List X → CausalGraph X Pi Sigma → CausalGraph X Pi Sigma
  | [], G => G
  | y :: ω, G => A y (actSeq A ω G)

@[simp, grind =] theorem actSeq_nil {N : NeighbourhoodScheme S} (A : LocalRule N)
    (G : CausalGraph X Pi Sigma) : actSeq A [] G = G := by rfl

@[simp, grind =] theorem actSeq_cons {N : NeighbourhoodScheme S} (A : LocalRule N) (y : X)
    (ω : List X) (G : CausalGraph X Pi Sigma) :
    actSeq A (y :: ω) G = A y (actSeq A ω G) := by rfl

theorem actSeq_singleton {N : NeighbourhoodScheme S} (A : LocalRule N) (x : X)
    (G : CausalGraph X Pi Sigma) : actSeq A [x] G = A x G := by rfl

@[simp] theorem actSeq_append {N : NeighbourhoodScheme S} (A : LocalRule N) (β α : List X)
    (G : CausalGraph X Pi Sigma) : actSeq A (β ++ α) G = actSeq A β (actSeq A α G) := by
  induction β with
  | nil => rfl
  | cons y β ih => simp [ih]

theorem actSeq_mem {N : NeighbourhoodScheme S} (A : LocalRule N) (ω : List X)
    {G : CausalGraph X Pi Sigma} (hG : G ∈ S) : actSeq A ω G ∈ S := by
  induction ω with
  | nil => exact hG
  | cons y ω ih => exact A.apply_mem ih

theorem actSeq_renaming {N : NeighbourhoodScheme S} (A : LocalRule N) (ω : List X)
    {G : CausalGraph X Pi Sigma} (hG : G ∈ S) (R : Renaming X) :
    actSeq A (ω.map R.posEquiv) (R.actGraph G) = R.actGraph (actSeq A ω G) := by
  induction ω with
  | nil => rfl
  | cons y ω ih =>
    simp only [List.map_cons, actSeq_cons, ih]; exact A.renaming_invariant (actSeq_mem A ω hG) R

theorem posSet_internal_actSeq_subset [Infinite X] [Finite Pi] (hS : IsClosedFamily S)
    {N : NeighbourhoodScheme S} (A : LocalRule N) (ω : List X) {G : CausalGraph X Pi Sigma}
    (hG : G ∈ S) : Name.posSet (actSeq A ω G).internal ⊆ Name.posSet G.internal := by
  induction ω with
  | nil => exact Set.Subset.rfl
  | cons y ω ih => exact (posSet_internal_apply_subset hS A (actSeq_mem A ω hG)).trans ih

/-- Validity predicate `ValidSeq N A G ω` for a right-to-left update schedule `ω : List X`:
for every decomposition `ω = β ++ x :: α`, the intermediate graph `actSeq A α G` belongs to
`N.dom x`. -/
def ValidSeq (N : NeighbourhoodScheme S) (A : LocalRule N) (G : CausalGraph X Pi Sigma)
    (ω : List X) : Prop :=
  ∀ (β : List X) (x : X) (α : List X), ω = β ++ x :: α → actSeq A α G ∈ N.dom x

theorem validSeq_def (N : NeighbourhoodScheme S) (A : LocalRule N) (G : CausalGraph X Pi Sigma)
    (ω : List X) :
    ValidSeq N A G ω =
      ∀ (β : List X) (x : X) (α : List X), ω = β ++ x :: α → actSeq A α G ∈ N.dom x := by rfl

@[simp] theorem validSeq_nil (N : NeighbourhoodScheme S) (A : LocalRule N)
    (G : CausalGraph X Pi Sigma) : ValidSeq N A G [] := by
  intro β x α h; cases β <;> simp at h

@[simp, grind =] theorem validSeq_cons_iff {N : NeighbourhoodScheme S} {A : LocalRule N}
    {G : CausalGraph X Pi Sigma} {y : X} {ω : List X} :
    ValidSeq N A G (y :: ω) ↔ ValidSeq N A G ω ∧ actSeq A ω G ∈ N.dom y := by
  refine ⟨fun h ↦ ⟨fun β x α hω ↦ h (y :: β) x α (by simp [hω]), h [] y ω rfl⟩, ?_⟩
  rintro ⟨hω, hy⟩ β x α heq
  cases β with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩; exact hy
  | cons z β =>
    simp only [List.cons_append, List.cons.injEq] at heq; exact hω β x α heq.2

theorem validSeq_singleton_iff {N : NeighbourhoodScheme S} {A : LocalRule N}
    {G : CausalGraph X Pi Sigma} {x : X} : ValidSeq N A G [x] ↔ G ∈ N.dom x := by simp

theorem validSeq_append_iff {N : NeighbourhoodScheme S} {A : LocalRule N}
    {G : CausalGraph X Pi Sigma} {β α : List X} :
    ValidSeq N A G (β ++ α) ↔ ValidSeq N A G α ∧ ValidSeq N A (actSeq A α G) β := by
  induction β with
  | nil => simp
  | cons y β ih => simp [ih, and_assoc]

theorem validSeq_renaming {N : NeighbourhoodScheme S} {A : LocalRule N}
    {G : CausalGraph X Pi Sigma} (hG : G ∈ S) {ω : List X} (R : Renaming X) :
    ValidSeq N A (R.actGraph G) (ω.map R.posEquiv) ↔ ValidSeq N A G ω := by
  induction ω with
  | nil => simp
  | cons y ω ih =>
    simp only [List.map_cons, validSeq_cons_iff, ih, actSeq_renaming A ω hG R,
      N.actGraph_mem_dom_iff]

/-- Space-time diagram `spaceTimeDiagram N A G` generated from initial graph `G` by all valid
update sequences `ω : List X`. -/
def spaceTimeDiagram (N : NeighbourhoodScheme S) (A : LocalRule N)
    (G : CausalGraph X Pi Sigma) : Set (CausalGraph X Pi Sigma) :=
  {H | ∃ ω : List X, ValidSeq N A G ω ∧ H = actSeq A ω G}

theorem spaceTimeDiagram_def (N : NeighbourhoodScheme S) (A : LocalRule N)
    (G : CausalGraph X Pi Sigma) :
    spaceTimeDiagram N A G = {H | ∃ ω : List X, ValidSeq N A G ω ∧ H = actSeq A ω G} := by rfl

@[simp, grind =] theorem mem_spaceTimeDiagram_iff {N : NeighbourhoodScheme S} {A : LocalRule N}
    {G H : CausalGraph X Pi Sigma} :
    H ∈ spaceTimeDiagram N A G ↔ ∃ ω : List X, ValidSeq N A G ω ∧ H = actSeq A ω G := by rfl

theorem self_mem_spaceTimeDiagram (N : NeighbourhoodScheme S) (A : LocalRule N)
    (G : CausalGraph X Pi Sigma) : G ∈ spaceTimeDiagram N A G :=
  ⟨[], validSeq_nil N A G, rfl⟩

theorem actSeq_mem_spaceTimeDiagram {N : NeighbourhoodScheme S} {A : LocalRule N}
    {G : CausalGraph X Pi Sigma} {ω : List X} (hω : ValidSeq N A G ω) :
    actSeq A ω G ∈ spaceTimeDiagram N A G := ⟨ω, hω, rfl⟩

theorem act_mem_spaceTimeDiagram {N : NeighbourhoodScheme S} {A : LocalRule N}
    {G H : CausalGraph X Pi Sigma} {x : X} (hH : H ∈ spaceTimeDiagram N A G)
    (hx : H ∈ N.dom x) : A x H ∈ spaceTimeDiagram N A G := by
  obtain ⟨ω, hω, rfl⟩ := hH; exact ⟨x :: ω, validSeq_cons_iff.mpr ⟨hω, hx⟩, rfl⟩

theorem spaceTimeDiagram_subset {N : NeighbourhoodScheme S} {A : LocalRule N}
    {G : CausalGraph X Pi Sigma} (hG : G ∈ S) : spaceTimeDiagram N A G ⊆ S := by
  rintro _ ⟨ω, _, rfl⟩; exact actSeq_mem A ω hG

/-- Vertex set of the space-time background associated with `spaceTimeDiagram N A G`. -/
def spaceTimeBackgroundVerts (N : NeighbourhoodScheme S) (A : LocalRule N)
    (G : CausalGraph X Pi Sigma) : Set (Name X) := ⋃ H ∈ spaceTimeDiagram N A G, H.verts

theorem spaceTimeBackgroundVerts_def (N : NeighbourhoodScheme S) (A : LocalRule N)
    (G : CausalGraph X Pi Sigma) :
    spaceTimeBackgroundVerts N A G = ⋃ H ∈ spaceTimeDiagram N A G, H.verts := by rfl

@[simp, grind =] theorem mem_spaceTimeBackgroundVerts_iff {N : NeighbourhoodScheme S}
    {A : LocalRule N} {G : CausalGraph X Pi Sigma} {u : Name X} :
    u ∈ spaceTimeBackgroundVerts N A G ↔ ∃ H ∈ spaceTimeDiagram N A G, u ∈ H.verts := by
  simp [spaceTimeBackgroundVerts]

/-- Edge set of the space-time background associated with `spaceTimeDiagram N A G`. -/
def spaceTimeBackgroundEdges (N : NeighbourhoodScheme S) (A : LocalRule N)
    (G : CausalGraph X Pi Sigma) : Set (PortName X Pi × PortName X Pi) :=
  ⋃ H ∈ spaceTimeDiagram N A G, H.edges

theorem spaceTimeBackgroundEdges_def (N : NeighbourhoodScheme S) (A : LocalRule N)
    (G : CausalGraph X Pi Sigma) :
    spaceTimeBackgroundEdges N A G = ⋃ H ∈ spaceTimeDiagram N A G, H.edges := by rfl

@[simp, grind =] theorem mem_spaceTimeBackgroundEdges_iff {N : NeighbourhoodScheme S}
    {A : LocalRule N} {G : CausalGraph X Pi Sigma} {e : PortName X Pi × PortName X Pi} :
    e ∈ spaceTimeBackgroundEdges N A G ↔ ∃ H ∈ spaceTimeDiagram N A G, e ∈ H.edges := by
  simp [spaceTimeBackgroundEdges]

end Dynamics

end Papers.arxiv_2609_25188
