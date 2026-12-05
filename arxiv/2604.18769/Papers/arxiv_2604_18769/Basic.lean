module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Troyanov, "The Isoperimetric Problem
   in Regular Trees", arXiv:2604.18769, https://arxiv.org/abs/2604.18769. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.TreeOuterBoundary

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith

/-!
# Preliminaries on Domains, Boundaries, and Regular Trees

Section 2 formalization for Marc Troyanov, *The Isoperimetric Problem in Regular Trees*
(`arXiv:2604.18769`, `RegularTrees.tex`), using canonical
`SimpleGraph` carriers from `Mathlib` and `PaperLib`.

## Main declarations

- **Domains and internal degrees**: `IsDomain`, `domainFinset`, `boundaryFinset`, `degIn`,
  `eulerChar`, `eulerChar_eq_card_connectedComponent_of_isAcyclic`,
  `eulerChar_eq_one_iff_isTree`.
- **Tree domain bridges**: `outerBoundary_existsUnique_adj`, `isIndepSet_outerBoundary`,
  `exists_domain_iso_of_isTree`.
- **Leaf and residual boundaries**: `leafBoundary`, `residualBoundary`, `leafBoundaryFinset`,
  `residualBoundaryFinset`, `IsFullDomain`, `two_le_ncard_leafBoundary`,
  `mem_leafBoundary_iff_connected_sdiff`, `isFullDomain_of_ncard_eq_two`.
- **Outer and edge boundary identity**: `ncard_outerBoundary_eq_of_isDomain`,
  `ncard_outerBoundary_eq_sum_innerBoundary`, `ncard_edgeBoundarySet_eq_of_isDomain`,
  `ncard_edgeBoundarySet_eq_sum_innerBoundary`.

## Source correspondence

Corresponds to Section 2 (`\label{sec.prelim}`, `RegularTrees.tex:211-377`):
- Basic notions (`RegularTrees.tex:215-257`): `IsDomain`, `degIn`, `eulerChar`,
  `SimpleGraph.innerBoundary`, `SimpleGraph.outerBoundary`, `SimpleGraph.edgeBoundarySet`.
- `\label{lem:outer-boundary-tree}` (`RegularTrees.tex:261-264`):
  `outerBoundary_existsUnique_adj`, `isIndepSet_outerBoundary`.
- `\label{lem:embedding}` (`RegularTrees.tex:280-282`): `exists_domain_iso_of_isTree`.
- Leaf/residual boundary (`RegularTrees.tex:304-313`): `leafBoundary`, `residualBoundary`.
- `\label{lem:leaf-connected-complement}` (`RegularTrees.tex:315-318`):
  `two_le_ncard_leafBoundary`, `mem_leafBoundary_iff_connected_sdiff`.
- Full domain definition (`RegularTrees.tex:322-325`): `IsFullDomain`.
- `\label{prop.outerboundary}` and `\label{eq.outerboundary}` (`RegularTrees.tex:329-334`) and
  Remark (i) (`RegularTrees.tex:369-371`): `ncard_outerBoundary_eq_of_isDomain`,
  `ncard_outerBoundary_eq_sum_innerBoundary`, `ncard_edgeBoundarySet_eq_of_isDomain`.

## Formalization Notes

None for Section 2.
-/

public section

namespace Papers.arxiv_2604_18769

open SimpleGraph

/-! ### 1. Domains, Internal Degrees, and Euler Characteristic -/

section BasicNotions

variable {V W : Type*}

/-- A **domain** in a simple graph `G` is a finite nonempty connected vertex subset `D ⊆ V`
(identified with the induced subgraph `G.induce D`). -/
def IsDomain (G : SimpleGraph V) (D : Set V) : Prop :=
  D.Finite ∧ (G.induce D).Connected

/-- Definitional expansion of `IsDomain`. -/
theorem isDomain_def (G : SimpleGraph V) (D : Set V) :
    IsDomain G D = (D.Finite ∧ (G.induce D).Connected) := by
  rfl

/-- Equivalence characterization of `IsDomain`. -/
theorem isDomain_iff {G : SimpleGraph V} {D : Set V} :
    IsDomain G D ↔ D.Finite ∧ (G.induce D).Connected := by
  rfl

/-- A domain is finite. -/
theorem IsDomain.finite {G : SimpleGraph V} {D : Set V} (hD : IsDomain G D) : D.Finite :=
  ((isDomain_iff).mp hD).1

/-- The subgraph induced by a domain is connected. -/
theorem IsDomain.connected {G : SimpleGraph V} {D : Set V} (hD : IsDomain G D) :
    (G.induce D).Connected :=
  ((isDomain_iff).mp hD).2

/-- A domain is nonempty. -/
theorem IsDomain.nonempty {G : SimpleGraph V} {D : Set V} (hD : IsDomain G D) : D.Nonempty :=
  Set.nonempty_coe_sort.mp hD.connected.nonempty

/-- Every domain has cardinality at least `1`. -/
theorem IsDomain.ncard_pos {G : SimpleGraph V} {D : Set V} (hD : IsDomain G D) :
    0 < D.ncard :=
  hD.nonempty.ncard_pos hD.finite

/-- The induced subgraph of a domain in a tree is a finite tree. -/
theorem IsDomain.isTree {T : SimpleGraph V} {D : Set V} (hD : IsDomain T D) (hT : T.IsTree) :
    (T.induce D).IsTree :=
  ⟨hD.connected, hT.isAcyclic.induce D⟩

/-- The domain viewed as a `Finset V`. -/
noncomputable def domainFinset {G : SimpleGraph V} {D : Set V} (hD : IsDomain G D) : Finset V :=
  hD.finite.toFinset

@[simp]
theorem coe_domainFinset {G : SimpleGraph V} {D : Set V} (hD : IsDomain G D) :
    (domainFinset hD : Set V) = D := by
  unfold domainFinset
  exact hD.finite.coe_toFinset

@[simp, grind =]
theorem mem_domainFinset {G : SimpleGraph V} {D : Set V} (hD : IsDomain G D) {x : V} :
    x ∈ domainFinset hD ↔ x ∈ D := by
  unfold domainFinset
  exact hD.finite.mem_toFinset

@[simp]
theorem card_domainFinset {G : SimpleGraph V} {D : Set V} (hD : IsDomain G D) :
    (domainFinset hD).card = D.ncard := by
  unfold domainFinset
  exact (Set.ncard_eq_toFinset_card D hD.finite).symm

/-- The inner vertex boundary of a domain `D` viewed as a `Finset V`. -/
noncomputable def boundaryFinset (G : SimpleGraph V) {D : Set V} (hD : IsDomain G D) :
    Finset V :=
  (G.finite_innerBoundary_of_finite hD.finite).toFinset

@[simp]
theorem coe_boundaryFinset (G : SimpleGraph V) {D : Set V} (hD : IsDomain G D) :
    (boundaryFinset G hD : Set V) = G.innerBoundary D := by
  unfold boundaryFinset
  exact (G.finite_innerBoundary_of_finite hD.finite).coe_toFinset

@[simp, grind =]
theorem mem_boundaryFinset (G : SimpleGraph V) {D : Set V} (hD : IsDomain G D) {x : V} :
    x ∈ boundaryFinset G hD ↔ x ∈ G.innerBoundary D := by
  unfold boundaryFinset
  exact (G.finite_innerBoundary_of_finite hD.finite).mem_toFinset

@[simp]
theorem card_boundaryFinset (G : SimpleGraph V) {D : Set V} (hD : IsDomain G D) :
    (boundaryFinset G hD).card = (G.innerBoundary D).ncard := by
  unfold boundaryFinset
  exact (Set.ncard_eq_toFinset_card (G.innerBoundary D)
    (G.finite_innerBoundary_of_finite hD.finite)).symm

/-- The inner boundary of a domain has cardinality at most `|D|`. -/
theorem IsDomain.ncard_innerBoundary_le {G : SimpleGraph V} {D : Set V} (hD : IsDomain G D) :
    (G.innerBoundary D).ncard ≤ D.ncard :=
  Set.ncard_le_ncard (G.innerBoundary_subset D) hD.finite

/-- In an infinite connected graph, every domain has a nonempty inner boundary. -/
theorem IsDomain.innerBoundary_nonempty [Infinite V] {G : SimpleGraph V} (hconn : G.Connected)
    {D : Set V} (hD : IsDomain G D) : (G.innerBoundary D).Nonempty := by
  have hDc : Dᶜ.Nonempty := hD.finite.infinite_compl.nonempty
  obtain ⟨e, he⟩ := G.edgeBoundarySet_nonempty_of_connected hconn hD.nonempty hDc
  obtain ⟨⟨u, v⟩, hab⟩ := Quot.exists_rep e
  have hab' : s(u, v) = e := hab
  have hmem := (mem_edgeBoundarySet_mk G D u v).mp (hab' ▸ he)
  rcases hmem with ⟨hadj, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
  · exact ⟨u, hu, v, hv, hadj⟩
  · exact ⟨v, hv, u, hu, hadj.symm⟩

/-- In a locally finite `d`-regular tree (`2 ≤ d`), every domain has at least one inner
boundary vertex. -/
theorem IsDomain.one_le_ncard_innerBoundary {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {D : Set V} (hD : IsDomain T D) : 1 ≤ (T.innerBoundary D).ncard := by
  have _ : Infinite V := hT.infinite_of_isRegularOfDegree hreg hd
  exact (hD.innerBoundary_nonempty hT.connected).ncard_pos
    (T.finite_innerBoundary_of_finite hD.finite)

/-- Graph isomorphisms preserve domains. -/
theorem Iso.isDomain_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (D : Set V) : IsDomain H (e '' D) ↔ IsDomain G D := by
  let iso : G.induce D ≃g H.induce (e '' D) :=
    { toEquiv :=
        { toFun := fun x ↦ ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y ↦
            ⟨e.symm y.1, by
              rcases y.2 with ⟨x, hx, hxy⟩
              rwa [← hxy, e.symm_apply_apply]⟩
          left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
          right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
      map_rel_iff' := fun {a b} ↦ e.map_rel_iff }
  rw [isDomain_iff, isDomain_iff, Set.finite_image_iff e.injective.injOn, iso.connected_iff]

/-- Induced graph embeddings map domains to domains. -/
theorem IsDomain.embedding {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ↪g H)
    {D : Set V} (hD : IsDomain G D) : IsDomain H (φ '' D) := by
  let iso : G.induce D ≃g H.induce (φ '' D) :=
    { toEquiv := Equiv.Set.image φ D φ.injective
      map_rel_iff' := fun {a b} ↦ φ.map_rel_iff }
  exact (isDomain_iff).mpr ⟨hD.finite.image φ, iso.connected_iff.mp hD.connected⟩

/-- The **degree of `x` in `D`**: `deg_D(x) = |N_G(x) ∩ D|`. -/
noncomputable def degIn (G : SimpleGraph V) (D : Set V) (x : V) : ℕ :=
  (G.neighborSet x ∩ D).ncard

/-- Definitional expansion of `degIn`. -/
theorem degIn_def (G : SimpleGraph V) (D : Set V) (x : V) :
    degIn G D x = (G.neighborSet x ∩ D).ncard := by
  rfl

/-- For `x ∈ D`, `degIn G D x` equals the degree of `⟨x, hx⟩` in `G.induce D`. -/
theorem degIn_eq_induce_degree {G : SimpleGraph V} {D : Set V} {x : V} (hx : x ∈ D)
    [Fintype ((G.induce D).neighborSet ⟨x, hx⟩)] :
    degIn G D x = (G.induce D).degree ⟨x, hx⟩ := by
  let e : (G.induce D).neighborSet ⟨x, hx⟩ ≃ ↑(G.neighborSet x ∩ D) :=
    { toFun := fun u ↦ ⟨u.1.1, u.2, u.1.2⟩
      invFun := fun u ↦ ⟨⟨u.1, u.2.2⟩, u.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [degIn_def, ← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
    ← Nat.card_coe_set_eq]
  exact Nat.card_congr e.symm

/-- In a locally finite graph, `degIn G D x ≤ G.degree x`. -/
theorem degIn_le_degree (G : SimpleGraph V) [G.LocallyFinite] (D : Set V) (x : V) :
    degIn G D x ≤ G.degree x := by
  rw [degIn_def, ← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq]
  exact Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite (G.neighborSet x))

/-- In a locally finite `d`-regular graph, `degIn G D x ≤ d`. -/
theorem degIn_le_of_isRegularOfDegree {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (D : Set V) (x : V) : degIn G D x ≤ d :=
  (degIn_le_degree G D x).trans_eq (hreg x)

/-- For `x ∈ D` in a locally finite graph, `x ∈ G.innerBoundary D` iff
`degIn G D x < G.degree x`. -/
theorem mem_innerBoundary_iff_degIn_lt (G : SimpleGraph V) [G.LocallyFinite] {D : Set V}
    {x : V} (hx : x ∈ D) : x ∈ G.innerBoundary D ↔ degIn G D x < G.degree x := by
  classical
  have _ : Finite ↥(G.neighborSet x ∩ D) :=
    ((Set.toFinite (G.neighborSet x)).inter_of_left D).to_subtype
  let e : (G.induce D).neighborSet ⟨x, hx⟩ ≃ ↑(G.neighborSet x ∩ D) :=
    { toFun := fun u ↦ ⟨u.1.1, u.2, u.1.2⟩
      invFun := fun u ↦ ⟨⟨u.1, u.2.2⟩, u.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let _ : Fintype ((G.induce D).neighborSet ⟨x, hx⟩) := Fintype.ofEquiv _ e.symm
  rw [G.mem_innerBoundary_iff_induce_degree_lt hx, degIn_eq_induce_degree hx]

/-- In a locally finite `d`-regular graph, every boundary vertex `x ∈ G.innerBoundary D` has
`degIn G D x < d`. -/
theorem degIn_lt_of_mem_innerBoundary_of_isRegularOfDegree {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) {D : Set V} {x : V} (hx : x ∈ G.innerBoundary D) :
    degIn G D x < d := by
  have hlt := (mem_innerBoundary_iff_degIn_lt G hx.1).mp hx
  rwa [hreg x] at hlt

/-- For `x ∈ D \ G.innerBoundary D` in a locally finite graph, `degIn G D x = G.degree x`. -/
theorem degIn_eq_degree_of_notMem_innerBoundary (G : SimpleGraph V) [G.LocallyFinite]
    {D : Set V} {x : V} (hx : x ∈ D) (hx' : x ∉ G.innerBoundary D) :
    degIn G D x = G.degree x := by
  have hle := degIn_le_degree G D x
  have hnot : ¬ degIn G D x < G.degree x := fun h ↦
    hx' ((mem_innerBoundary_iff_degIn_lt G hx).mpr h)
  omega

/-- For `x ∈ D \ G.innerBoundary D` in a locally finite `d`-regular graph, `degIn G D x = d`. -/
theorem degIn_eq_of_notMem_innerBoundary_of_isRegularOfDegree {G : SimpleGraph V}
    [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d) {D : Set V} {x : V}
    (hx : x ∈ D) (hx' : x ∉ G.innerBoundary D) : degIn G D x = d :=
  (degIn_eq_degree_of_notMem_innerBoundary G hx hx').trans (hreg x)

/-- Every vertex of a domain with `|D| ≥ 2` has `degIn G D x ≥ 1`. -/
theorem degIn_pos_of_isDomain {G : SimpleGraph V} {D : Set V} (hD : IsDomain G D)
    (h2 : 2 ≤ D.ncard) {x : V} (hx : x ∈ D) : 1 ≤ degIn G D x := by
  classical
  have _ : Finite D := hD.finite.to_subtype
  let _ : Fintype D := hD.finite.fintype
  have hnt : Nontrivial D := Finite.one_lt_card_iff_nontrivial.mp
    (by rwa [Nat.card_coe_set_eq])
  obtain ⟨y, hy⟩ := exists_ne (⟨x, hx⟩ : D)
  obtain ⟨p⟩ := hD.connected ⟨x, hx⟩ y
  cases p with
  | nil => exact absurd rfl hy.symm
  | @cons _ w _ hxw _ =>
    rw [degIn_eq_induce_degree hx]
    exact Adj.degree_pos_left hxw

/-- Graph isomorphisms preserve `degIn`. -/
theorem Iso.degIn_image {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (D : Set V) (x : V) : degIn H (e '' D) (e x) = degIn G D x := by
  let f : ↑(G.neighborSet x ∩ D) ≃ ↑(H.neighborSet (e x) ∩ (e '' D)) :=
    { toFun := fun ⟨y, hyN, hyD⟩ ↦ ⟨e y, e.map_adj_iff.mpr hyN, y, hyD, rfl⟩
      invFun := fun ⟨w, hwN, hwD⟩ ↦
        ⟨e.symm w, e.map_adj_iff.mp (by simpa using hwN),
          by
            rcases hwD with ⟨y, hy, rfl⟩
            simpa using hy⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (e.symm_apply_apply _)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (e.apply_symm_apply _) }
  rw [degIn_def, degIn_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr f.symm

/-- Induced embeddings preserve `degIn` of subsets within their image. -/
theorem Embedding.degIn_image {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ↪g H)
    (D : Set V) (x : V) : degIn H (φ '' D) (φ x) = degIn G D x := by
  let f : ↑(G.neighborSet x ∩ D) ≃ ↑(H.neighborSet (φ x) ∩ (φ '' D)) :=
    { toFun := fun ⟨y, hyN, hyD⟩ ↦ ⟨φ y, φ.map_rel_iff.mpr hyN, y, hyD, rfl⟩
      invFun := fun w ↦
        let y := Classical.choose w.2.2
        have hy := Classical.choose_spec w.2.2
        ⟨y, φ.map_rel_iff.mp (hy.2.symm ▸ w.2.1), hy.1⟩
      left_inv := fun ⟨y, hyN, hyD⟩ ↦ by
        apply Subtype.ext
        dsimp only
        exact φ.injective (Classical.choose_spec (⟨y, hyD, rfl⟩ : φ y ∈ φ '' D)).2
      right_inv := fun ⟨w, hwN, hw⟩ ↦ by
        apply Subtype.ext
        exact (Classical.choose_spec hw).2 }
  rw [degIn_def, degIn_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr f.symm

/-- If `D₁ ⊆ D₂` and every neighbor of `x` in `D₂` lies in `D₁`, then
`degIn G D₁ x = degIn G D₂ x`. -/
theorem degIn_eq_of_subset {G : SimpleGraph V} {D₁ D₂ : Set V} (hsub : D₁ ⊆ D₂) {x : V}
    (hmem : G.neighborSet x ∩ D₂ ⊆ D₁) : degIn G D₁ x = degIn G D₂ x := by
  have heq : G.neighborSet x ∩ D₁ = G.neighborSet x ∩ D₂ := by
    ext y
    exact ⟨fun ⟨hyN, hy1⟩ ↦ ⟨hyN, hsub hy1⟩, fun ⟨hyN, hy2⟩ ↦ ⟨hyN, hmem ⟨hyN, hy2⟩⟩⟩
  rw [degIn_def, degIn_def, heq]

/-- Handshaking sum for internal degrees of a domain in a tree. -/
theorem sum_degIn_eq_twice_sub_one {T : SimpleGraph V} (hT : T.IsTree) {D : Set V}
    (hD : IsDomain T D) : ∑ x ∈ domainFinset hD, degIn T D x = 2 * (D.ncard - 1) := by
  classical
  let _ : Fintype D := hD.finite.fintype
  have htreeD : (T.induce D).IsTree := hD.isTree hT
  have hsum_in : ∑ x : D, degIn T D x.1 = ∑ x : D, (T.induce D).degree x :=
    Finset.sum_congr rfl fun x _ ↦ degIn_eq_induce_degree x.2
  have hsum_deg : ∑ x : D, (T.induce D).degree x = 2 * (Fintype.card D - 1) := by
    rw [sum_degrees_eq_twice_card_edges]
    have hcard_e := htreeD.card_edgeFinset
    omega
  have hcardD : Fintype.card D = D.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hsum_fin : ∑ x : D, degIn T D x.1 = ∑ x ∈ domainFinset hD, degIn T D x := by
    rw [← Finset.sum_coe_sort (domainFinset hD)]
    refine Finset.sum_equiv (Equiv.subtypeEquivRight fun x ↦ (mem_domainFinset hD).symm)
      (fun _ ↦ by simp) (fun _ _ ↦ rfl)
  rw [← hsum_fin, hsum_in, hsum_deg, hcardD]

/-- Integer form of the handshaking sum `∑ x ∈ D, degIn T D x = 2 * |D| - 2`. -/
theorem sum_degIn_int_eq {T : SimpleGraph V} (hT : T.IsTree) {D : Set V}
    (hD : IsDomain T D) :
    ∑ x ∈ domainFinset hD, (degIn T D x : ℤ) = 2 * (D.ncard : ℤ) - 2 := by
  have hnat := sum_degIn_eq_twice_sub_one hT hD
  have hpos : 1 ≤ D.ncard := hD.ncard_pos
  zify [hpos] at hnat
  linarith

/-- The **Euler characteristic** of a finite simple graph `G`: `χ(G) = |V(G)| - |E(G)|`. -/
noncomputable def eulerChar (G : SimpleGraph V) [Finite V] : ℤ :=
  (@Fintype.card V (Fintype.ofFinite V) : ℤ) - (G.edgeSet.ncard : ℤ)

/-- Definitional expansion of `eulerChar`. -/
theorem eulerChar_def (G : SimpleGraph V) [Finite V] :
    eulerChar G = (Nat.card V : ℤ) - (G.edgeSet.ncard : ℤ) := by
  unfold eulerChar
  rw [@Fintype.card_eq_nat_card V (Fintype.ofFinite V)]

/-- For a finite acyclic graph (forest), `eulerChar G` equals the number of connected
components of `G`. -/
theorem eulerChar_eq_card_connectedComponent_of_isAcyclic {G : SimpleGraph V} [Finite V]
    (hG : G.IsAcyclic) : eulerChar G = (Nat.card G.ConnectedComponent : ℤ) := by
  have h := hG.ncard_edgeSet_add_card_connectedComponent
  rw [eulerChar_def]
  omega

/-- A connected finite graph has Euler characteristic `1` if and only if it is a finite tree. -/
theorem eulerChar_eq_one_iff_isTree {G : SimpleGraph V} [Finite V] (hG : G.Connected) :
    eulerChar G = 1 ↔ G.IsTree := by
  rw [eulerChar_def, isTree_iff_connected_and_card, ← Nat.card_coe_set_eq]
  simp only [hG, true_and]
  omega

/-- Any domain `D` in a tree `T` satisfies `eulerChar (T.induce D) = 1`. -/
theorem eulerChar_induce_domain {T : SimpleGraph V} (hT : T.IsTree) {D : Set V}
    (hD : IsDomain T D) : @eulerChar D (T.induce D) hD.finite.to_subtype = 1 :=
  let _ : Finite D := hD.finite.to_subtype
  (eulerChar_eq_one_iff_isTree hD.connected).mpr (hD.isTree hT)

end BasicNotions

/-! ### 2. Tree Boundaries and Finite Tree Embeddings -/

section TreeDomains

variable {V W : Type*}

/-- Every vertex in the outer boundary of a tree domain `D` has a unique neighbor in `D`. -/
theorem outerBoundary_existsUnique_adj {T : SimpleGraph V} (hT : T.IsTree) {D : Set V}
    (hD : IsDomain T D) {x : V} (hx : x ∈ T.outerBoundary D) :
    ∃! y : V, y ∈ D ∧ T.Adj x y :=
  hT.outerBoundary_existsUnique_adj hD.connected hx

/-- The outer boundary of a tree domain `D` is an independent set in `T`. -/
theorem isIndepSet_outerBoundary {T : SimpleGraph V} (hT : T.IsTree) {D : Set V}
    (hD : IsDomain T D) : T.IsIndepSet (T.outerBoundary D) :=
  hT.isIndepSet_outerBoundary hD.connected

/-- Every finite tree `G` of maximum degree at most `d` embeds as a domain in any locally finite
`d`-regular tree `T`, sending `w₀` to `v₀`. -/
theorem exists_domain_iso_of_isTree {G : SimpleGraph W} [Finite W] [G.LocallyFinite]
    (hG : G.IsTree) {d : ℕ} (hdeg : ∀ w, G.degree w ≤ d) {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hreg : T.IsRegularOfDegree d) (w₀ : W) (v₀ : V) :
    ∃ (D : Set V) (e : G ≃g T.induce D), IsDomain T D ∧ (e w₀).1 = v₀ := by
  obtain ⟨φ, hφ⟩ := hG.exists_embedding_of_degree_le hdeg hT hreg w₀ v₀
  have hconn : (T.induce (Set.range φ)).Connected := φ.isoInduceRange.connected_iff.mp hG.connected
  exact ⟨Set.range φ, φ.isoInduceRange, (isDomain_iff).mpr ⟨Set.finite_range φ, hconn⟩, hφ⟩

end TreeDomains

/-! ### 3. Leaf Boundary, Residual Boundary, Full Domains, and Boundary Identity -/

section LeavesAndResidual

variable {V W : Type*}

/-- The **leaf boundary** of `D` in `G`: boundary vertices of internal degree `1`. -/
def leafBoundary (G : SimpleGraph V) (D : Set V) : Set V :=
  {x ∈ G.innerBoundary D | degIn G D x = 1}

/-- The **residual boundary** of `D` in `G`: boundary vertices of internal degree at least `2`. -/
def residualBoundary (G : SimpleGraph V) (D : Set V) : Set V :=
  {x ∈ G.innerBoundary D | 2 ≤ degIn G D x}

/-- Definitional expansion of `leafBoundary`. -/
theorem leafBoundary_def (G : SimpleGraph V) (D : Set V) :
    leafBoundary G D = {x ∈ G.innerBoundary D | degIn G D x = 1} := by
  rfl

/-- Definitional expansion of `residualBoundary`. -/
theorem residualBoundary_def (G : SimpleGraph V) (D : Set V) :
    residualBoundary G D = {x ∈ G.innerBoundary D | 2 ≤ degIn G D x} := by
  rfl

@[simp, grind =]
theorem mem_leafBoundary_iff {G : SimpleGraph V} {D : Set V} {x : V} :
    x ∈ leafBoundary G D ↔ x ∈ G.innerBoundary D ∧ degIn G D x = 1 := by
  rfl

@[simp, grind =]
theorem mem_residualBoundary_iff {G : SimpleGraph V} {D : Set V} {x : V} :
    x ∈ residualBoundary G D ↔ x ∈ G.innerBoundary D ∧ 2 ≤ degIn G D x := by
  rfl

theorem leafBoundary_subset_innerBoundary (G : SimpleGraph V) (D : Set V) :
    leafBoundary G D ⊆ G.innerBoundary D :=
  fun _ hx ↦ hx.1

theorem residualBoundary_subset_innerBoundary (G : SimpleGraph V) (D : Set V) :
    residualBoundary G D ⊆ G.innerBoundary D :=
  fun _ hx ↦ hx.1

theorem leafBoundary_subset (G : SimpleGraph V) (D : Set V) : leafBoundary G D ⊆ D :=
  (leafBoundary_subset_innerBoundary G D).trans (G.innerBoundary_subset D)

theorem residualBoundary_subset (G : SimpleGraph V) (D : Set V) : residualBoundary G D ⊆ D :=
  (residualBoundary_subset_innerBoundary G D).trans (G.innerBoundary_subset D)

theorem finite_leafBoundary {G : SimpleGraph V} {D : Set V} (hD : IsDomain G D) :
    (leafBoundary G D).Finite :=
  hD.finite.subset (leafBoundary_subset G D)

theorem finite_residualBoundary {G : SimpleGraph V} {D : Set V} (hD : IsDomain G D) :
    (residualBoundary G D).Finite :=
  hD.finite.subset (residualBoundary_subset G D)

/-- The leaf boundary viewed as a `Finset V`. -/
noncomputable def leafBoundaryFinset (G : SimpleGraph V) {D : Set V} (hD : IsDomain G D) :
    Finset V :=
  (finite_leafBoundary hD).toFinset

/-- The residual boundary viewed as a `Finset V`. -/
noncomputable def residualBoundaryFinset (G : SimpleGraph V) {D : Set V} (hD : IsDomain G D) :
    Finset V :=
  (finite_residualBoundary hD).toFinset

@[simp]
theorem coe_leafBoundaryFinset (G : SimpleGraph V) {D : Set V} (hD : IsDomain G D) :
    (leafBoundaryFinset G hD : Set V) = leafBoundary G D := by
  unfold leafBoundaryFinset
  exact (finite_leafBoundary hD).coe_toFinset

@[simp, grind =]
theorem mem_leafBoundaryFinset {G : SimpleGraph V} {D : Set V} (hD : IsDomain G D) {x : V} :
    x ∈ leafBoundaryFinset G hD ↔ x ∈ leafBoundary G D := by
  unfold leafBoundaryFinset
  exact (finite_leafBoundary hD).mem_toFinset

@[simp]
theorem card_leafBoundaryFinset (G : SimpleGraph V) {D : Set V} (hD : IsDomain G D) :
    (leafBoundaryFinset G hD).card = (leafBoundary G D).ncard := by
  unfold leafBoundaryFinset
  exact (Set.ncard_eq_toFinset_card (leafBoundary G D) (finite_leafBoundary hD)).symm

@[simp]
theorem coe_residualBoundaryFinset (G : SimpleGraph V) {D : Set V} (hD : IsDomain G D) :
    (residualBoundaryFinset G hD : Set V) = residualBoundary G D := by
  unfold residualBoundaryFinset
  exact (finite_residualBoundary hD).coe_toFinset

@[simp, grind =]
theorem mem_residualBoundaryFinset {G : SimpleGraph V} {D : Set V} (hD : IsDomain G D) {x : V} :
    x ∈ residualBoundaryFinset G hD ↔ x ∈ residualBoundary G D := by
  unfold residualBoundaryFinset
  exact (finite_residualBoundary hD).mem_toFinset

@[simp]
theorem card_residualBoundaryFinset (G : SimpleGraph V) {D : Set V} (hD : IsDomain G D) :
    (residualBoundaryFinset G hD).card = (residualBoundary G D).ncard := by
  unfold residualBoundaryFinset
  exact (Set.ncard_eq_toFinset_card (residualBoundary G D) (finite_residualBoundary hD)).symm

/-- `leafBoundary G D` and `residualBoundary G D` are disjoint. -/
theorem disjoint_leafBoundary_residualBoundary (G : SimpleGraph V) (D : Set V) :
    Disjoint (leafBoundary G D) (residualBoundary G D) := by
  rw [Set.disjoint_left]
  intro x hxL hxR
  have h1 := hxL.2
  have h2 := hxR.2
  omega

/-- For any domain `D` with `|D| ≥ 2`, `∂D = L(D) ∪ R(D)`. -/
theorem leafBoundary_union_residualBoundary {G : SimpleGraph V} {D : Set V} (hD : IsDomain G D)
    (h2 : 2 ≤ D.ncard) : leafBoundary G D ∪ residualBoundary G D = G.innerBoundary D := by
  ext x
  simp only [Set.mem_union, mem_leafBoundary_iff, mem_residualBoundary_iff]
  constructor
  · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  · intro hx
    have hpos := degIn_pos_of_isDomain hD h2 hx.1
    by_cases h1 : degIn G D x = 1
    · exact Or.inl ⟨hx, h1⟩
    · exact Or.inr ⟨hx, by omega⟩

/-- For any domain `D` with `|D| ≥ 2`, `|L(D)| + |R(D)| = |∂D|`. -/
theorem ncard_leafBoundary_add_ncard_residualBoundary {G : SimpleGraph V} {D : Set V}
    (hD : IsDomain G D) (h2 : 2 ≤ D.ncard) :
    (leafBoundary G D).ncard + (residualBoundary G D).ncard = (G.innerBoundary D).ncard := by
  rw [← Set.ncard_union_eq (disjoint_leafBoundary_residualBoundary G D)
      (finite_leafBoundary hD) (finite_residualBoundary hD),
    leafBoundary_union_residualBoundary hD h2]

/-- In a locally finite `d`-regular graph, `x ∈ residualBoundary G D` iff
`x ∈ G.innerBoundary D ∧ 2 ≤ degIn G D x ∧ degIn G D x ≤ d - 1`. -/
theorem mem_residualBoundary_iff_of_isRegularOfDegree {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) {D : Set V} {x : V} :
    x ∈ residualBoundary G D ↔
      x ∈ G.innerBoundary D ∧ 2 ≤ degIn G D x ∧ degIn G D x ≤ d - 1 := by
  rw [mem_residualBoundary_iff]
  constructor
  · rintro ⟨hx, hge⟩
    have hlt := degIn_lt_of_mem_innerBoundary_of_isRegularOfDegree hreg hx
    exact ⟨hx, hge, by omega⟩
  · rintro ⟨hx, hge, _⟩
    exact ⟨hx, hge⟩

/-- Graph isomorphisms preserve `leafBoundary`. -/
theorem Iso.image_leafBoundary {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (D : Set V) : e '' leafBoundary G D = leafBoundary H (e '' D) := by
  ext w
  simp only [Set.mem_image, mem_leafBoundary_iff]
  constructor
  · rintro ⟨x, ⟨hxB, hx1⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← Iso.image_innerBoundary e D]
      exact ⟨x, hxB, rfl⟩
    · rwa [Iso.degIn_image e]
  · rintro ⟨hwB, hw1⟩
    rw [← Iso.image_innerBoundary e D] at hwB
    rcases hwB with ⟨x, hxB, rfl⟩
    refine ⟨x, ⟨hxB, ?_⟩, rfl⟩
    rwa [← Iso.degIn_image e]

/-- Graph isomorphisms preserve `residualBoundary`. -/
theorem Iso.image_residualBoundary {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (D : Set V) : e '' residualBoundary G D = residualBoundary H (e '' D) := by
  ext w
  simp only [Set.mem_image, mem_residualBoundary_iff]
  constructor
  · rintro ⟨x, ⟨hxB, hx2⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← Iso.image_innerBoundary e D]
      exact ⟨x, hxB, rfl⟩
    · rwa [Iso.degIn_image e]
  · rintro ⟨hwB, hw2⟩
    rw [← Iso.image_innerBoundary e D] at hwB
    rcases hwB with ⟨x, hxB, rfl⟩
    refine ⟨x, ⟨hxB, ?_⟩, rfl⟩
    rwa [← Iso.degIn_image e]

/-- In a locally finite `d`-regular tree (`2 ≤ d`), the leaf boundary of a domain `D` (`|D| ≥ 2`)
coincides with the leaf set of the induced tree `T.induce D`. -/
theorem leafBoundary_eq_image_leafSet {T : SimpleGraph V} [T.LocallyFinite]
    {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {D : Set V} (hD : IsDomain T D) :
    leafBoundary T D = Subtype.val '' (T.induce D).leafSet := by
  classical
  let _ : Fintype D := hD.finite.fintype
  ext x
  simp only [mem_leafBoundary_iff, Set.mem_image, mem_leafSet_iff, Subtype.exists]
  constructor
  · rintro ⟨hxB, hdeg1⟩
    refine ⟨x, hxB.1, ?_, rfl⟩
    rw [isLeaf_iff_degree_eq_one, ← degIn_eq_induce_degree hxB.1]
    exact hdeg1
  · rintro ⟨y, hyD, hleaf, rfl⟩
    have hdeg1 : degIn T D y = 1 := by
      rw [degIn_eq_induce_degree hyD]
      exact (isLeaf_iff_degree_eq_one).mp hleaf
    have hlt : degIn T D y < T.degree y := by
      rw [hdeg1, hreg y]
      omega
    exact ⟨(mem_innerBoundary_iff_degIn_lt T hyD).mpr hlt, hdeg1⟩

/-- Every domain `D` with `|D| ≥ 2` in a `d`-regular tree (`2 ≤ d`) contains at least two leaves
in its boundary. -/
theorem two_le_ncard_leafBoundary {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree)
    {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {D : Set V} (hD : IsDomain T D) (h2 : 2 ≤ D.ncard) :
    2 ≤ (leafBoundary T D).ncard := by
  rw [leafBoundary_eq_image_leafSet hreg hd hD,
    Set.ncard_image_of_injective _ Subtype.val_injective]
  exact hT.two_le_ncard_leafSet_of_induce hD.finite hD.connected h2

/-- Every domain `D` with `|D| ≥ 2` in a `d`-regular tree (`2 ≤ d`) has `|∂D| ≥ 2`. -/
theorem two_le_ncard_innerBoundary {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree)
    {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {D : Set V} (hD : IsDomain T D) (h2 : 2 ≤ D.ncard) :
    2 ≤ (T.innerBoundary D).ncard :=
  (two_le_ncard_leafBoundary hT hreg hd hD h2).trans
    (Set.ncard_le_ncard (leafBoundary_subset_innerBoundary T D)
      (T.finite_innerBoundary_of_finite hD.finite))

/-- In a `d`-regular tree (`2 ≤ d`), for a domain `D` (`|D| ≥ 2`) and `x ∈ D`, we have
`x ∈ leafBoundary T D` if and only if `T.induce (D \ {x})` is connected. -/
theorem mem_leafBoundary_iff_connected_sdiff {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {D : Set V} (hD : IsDomain T D) (h2 : 2 ≤ D.ncard) {x : V} (hx : x ∈ D) :
    x ∈ leafBoundary T D ↔ (T.induce (D \ {x})).Connected := by
  rw [leafBoundary_eq_image_leafSet hreg hd hD]
  have hin : x ∈ Subtype.val '' (T.induce D).leafSet ↔ (T.induce D).IsLeaf ⟨x, hx⟩ := by
    constructor
    · rintro ⟨u, huL, rfl⟩; exact huL
    · intro hL; exact ⟨⟨x, hx⟩, hL, rfl⟩
  rw [hin]
  exact hT.isLeaf_induce_iff_connected_sdiff hD.finite hD.connected h2 hx

/-- Removing a boundary leaf `x ∈ leafBoundary T D` from a domain `D` (`|D| ≥ 2`) yields a domain
`D \ {x}` of size `|D| - 1`. -/
theorem isDomain_sdiff_of_mem_leafBoundary {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {D : Set V} (hD : IsDomain T D) (h2 : 2 ≤ D.ncard) {x : V} (hx : x ∈ leafBoundary T D) :
    IsDomain T (D \ {x}) ∧ (D \ {x}).ncard + 1 = D.ncard := by
  have hxD : x ∈ D := (leafBoundary_subset T D) hx
  have hconn := (mem_leafBoundary_iff_connected_sdiff hT hreg hd hD h2 hxD).mp hx
  refine ⟨(isDomain_iff).mpr ⟨hD.finite.sdiff, hconn⟩, ?_⟩
  rw [Set.ncard_sdiff_singleton_add_one hxD hD.finite]

/-- A domain `D` (`|D| ≥ 2`) is **full** (has a full leaf boundary) if `∂D = L(D)`. -/
def IsFullDomain (G : SimpleGraph V) (D : Set V) : Prop :=
  IsDomain G D ∧ 2 ≤ D.ncard ∧ G.innerBoundary D = leafBoundary G D

/-- Definitional expansion of `IsFullDomain`. -/
theorem isFullDomain_def (G : SimpleGraph V) (D : Set V) :
    IsFullDomain G D = (IsDomain G D ∧ 2 ≤ D.ncard ∧ G.innerBoundary D = leafBoundary G D) := by
  rfl

/-- Equivalence characterization of `IsFullDomain`. -/
theorem isFullDomain_iff {G : SimpleGraph V} {D : Set V} :
    IsFullDomain G D ↔ IsDomain G D ∧ 2 ≤ D.ncard ∧ G.innerBoundary D = leafBoundary G D := by
  rfl

theorem IsFullDomain.isDomain {G : SimpleGraph V} {D : Set V} (hF : IsFullDomain G D) :
    IsDomain G D := ((isFullDomain_iff).mp hF).1

theorem IsFullDomain.two_le_ncard {G : SimpleGraph V} {D : Set V} (hF : IsFullDomain G D) :
    2 ≤ D.ncard := ((isFullDomain_iff).mp hF).2.1

theorem IsFullDomain.innerBoundary_eq_leafBoundary {G : SimpleGraph V} {D : Set V}
    (hF : IsFullDomain G D) : G.innerBoundary D = leafBoundary G D :=
  ((isFullDomain_iff).mp hF).2.2

/-- A domain with `|D| ≥ 2` is full if and only if its residual boundary is empty. -/
theorem isFullDomain_iff_residualBoundary_empty {G : SimpleGraph V} {D : Set V} :
    IsFullDomain G D ↔ IsDomain G D ∧ 2 ≤ D.ncard ∧ residualBoundary G D = ∅ := by
  rw [isFullDomain_iff]
  constructor
  · rintro ⟨hD, h2, hL⟩
    refine ⟨hD, h2, ?_⟩
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hxR
    have hxL : x ∈ leafBoundary G D := hL ▸ (residualBoundary_subset_innerBoundary G D hxR)
    exact (Set.disjoint_left.mp (disjoint_leafBoundary_residualBoundary G D) hxL) hxR
  · rintro ⟨hD, h2, hR⟩
    refine ⟨hD, h2, ?_⟩
    have hunion := leafBoundary_union_residualBoundary hD h2
    rw [hR, Set.union_empty] at hunion
    exact hunion.symm

theorem IsFullDomain.residualBoundary_empty {G : SimpleGraph V} {D : Set V}
    (hF : IsFullDomain G D) : residualBoundary G D = ∅ :=
  (isFullDomain_iff_residualBoundary_empty.mp hF).2.2

theorem IsFullDomain.ncard_residualBoundary_eq_zero {G : SimpleGraph V} {D : Set V}
    (hF : IsFullDomain G D) : (residualBoundary G D).ncard = 0 := by
  rw [hF.residualBoundary_empty, Set.ncard_empty]

/-- Every domain of cardinality `2` in a graph `G` is a full domain. -/
theorem isFullDomain_of_ncard_eq_two {G : SimpleGraph V} {D : Set V} (hD : IsDomain G D)
    (hcard : D.ncard = 2) : IsFullDomain G D := by
  rw [isFullDomain_iff_residualBoundary_empty]
  refine ⟨hD, by omega, ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hxR
  have hsub : G.neighborSet x ∩ D ⊆ D \ {x} := by
    intro y ⟨hyN, hyD⟩
    exact ⟨hyD, fun hyx ↦ G.ne_of_adj hyN (Set.mem_singleton_iff.mp hyx).symm⟩
  have hle : degIn G D x ≤ (D \ {x}).ncard := by
    rw [degIn_def]
    exact Set.ncard_le_ncard hsub hD.finite.sdiff
  have hcard1 : (D \ {x}).ncard + 1 = D.ncard :=
    Set.ncard_sdiff_singleton_add_one (residualBoundary_subset G D hxR) hD.finite
  have hge2 := (mem_residualBoundary_iff.mp hxR).2
  omega

/-- Graph isomorphisms preserve `IsFullDomain`. -/
theorem Iso.isFullDomain_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (D : Set V) : IsFullDomain H (e '' D) ↔ IsFullDomain G D := by
  rw [Papers.arxiv_2604_18769.isFullDomain_iff,
    Papers.arxiv_2604_18769.isFullDomain_iff, Iso.isDomain_image_iff e D,
    Set.ncard_image_of_injective D e.injective, ← Iso.image_innerBoundary e D,
    ← Iso.image_leafBoundary e D, Set.image_eq_image e.injective]

/-- **Proposition (`\label{prop.outerboundary}` / `\label{eq.outerboundary}`)**:
For any domain `D` in a locally finite `d`-regular tree (`2 ≤ d`),
`|\partial' D| = (d - 2)|D| + 2`. -/
theorem ncard_outerBoundary_eq_of_isDomain {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {D : Set V} (hD : IsDomain T D) :
    (T.outerBoundary D).ncard = (d - 2) * D.ncard + 2 :=
  hT.ncard_outerBoundary_of_isRegularOfDegree hreg hd hD.finite hD.connected

/-- Second equality of `\label{prop.outerboundary}`:
`|\partial' D| = ∑ x ∈ ∂D, (d - deg_D(x))`. -/
theorem ncard_outerBoundary_eq_sum_innerBoundary {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d)
    {D : Set V} (hD : IsDomain T D) :
    (T.outerBoundary D).ncard = ∑ x ∈ boundaryFinset T hD, (d - degIn T D x) := by
  classical
  let _ : Fintype D := hD.finite.fintype
  rw [hT.ncard_outerBoundary_eq_sum_sub_degree hreg hD.connected]
  have hsum_dom : ∑ x : D, (d - (T.induce D).degree x) =
      ∑ x ∈ domainFinset hD, (d - degIn T D x) := by
    have hcongr : ∑ x : D, (d - (T.induce D).degree x) = ∑ x : D, (d - degIn T D x.1) :=
      Finset.sum_congr rfl fun x _ ↦ by rw [degIn_eq_induce_degree x.2]
    rw [hcongr, ← Finset.sum_coe_sort (domainFinset hD)]
    exact Finset.sum_equiv (Equiv.subtypeEquivRight fun x ↦ (mem_domainFinset hD).symm)
      (fun _ ↦ by simp) (fun _ _ ↦ rfl)
  rw [hsum_dom]
  symm
  refine Finset.sum_subset (fun x hx ↦ ?_) (fun x hxD hxB ↦ ?_)
  · rw [mem_domainFinset]
    exact T.innerBoundary_subset D ((mem_boundaryFinset T hD).mp hx)
  · rw [mem_domainFinset] at hxD
    rw [mem_boundaryFinset] at hxB
    rw [degIn_eq_of_notMem_innerBoundary_of_isRegularOfDegree hreg hxD hxB, Nat.sub_self]

/-- Edge-boundary version of `\label{prop.outerboundary}` (`RegularTrees.tex:370`, Remark (i)):
`|\partial_{\mathrm{edge}} D| = (d - 2)|D| + 2`. -/
theorem ncard_edgeBoundarySet_eq_of_isDomain {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {D : Set V} (hD : IsDomain T D) :
    (T.edgeBoundarySet D).ncard = (d - 2) * D.ncard + 2 := by
  rw [hT.ncard_edgeBoundarySet_eq_ncard_outerBoundary hD.connected]
  exact ncard_outerBoundary_eq_of_isDomain hT hreg hd hD

/-- Edge-boundary sum formula (`RegularTrees.tex:370`, Remark (i)):
`|\partial_{\mathrm{edge}} D| = ∑ x ∈ ∂D, (d - deg_D(x))`. -/
theorem ncard_edgeBoundarySet_eq_sum_innerBoundary {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d)
    {D : Set V} (hD : IsDomain T D) :
    (T.edgeBoundarySet D).ncard = ∑ x ∈ boundaryFinset T hD, (d - degIn T D x) := by
  rw [hT.ncard_edgeBoundarySet_eq_ncard_outerBoundary hD.connected]
  exact ncard_outerBoundary_eq_sum_innerBoundary hT hreg hD

end LeavesAndResidual

end Papers.arxiv_2604_18769
