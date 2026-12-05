module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sichen Wang, "A Bound Below 2.8 for Tuza's
   Conjecture", arXiv:2609.13831, https://arxiv.org/abs/2609.13831. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TrianglePacking.Basic
public import PaperLib.Combinatorics.TrianglePacking.Transversal

/-!
# Core Definitions for Colored Triangle Families and Books

This module sets up the combinatorial infrastructure for Sichen Wang's proof of
`τ(G) ≤ (165 / 59) * ν(G)` (`arXiv:2609.13831`):
* Edge sets of triangles (`triEdges`) and of triangle families (`packingEdges`).
* Packings, maximal packings, maximum packings, and transversals of a triangle family `𝒯`,
  together with bridges to `SimpleGraph.maxEdgeDisjointTriangles` and
  `SimpleGraph.minTriangleTransversal`.
* Red-blue colored triangle families `coloredTriangles H R` (`ℱ(H)`), red/blue edge sets
  `redEdges P R` (`R(P)`) and `blueEdges P R` (`B(P)`), surviving families
  `survivingTriangles H R P` (`ℱ_P = ℱ(H - B(P))`), and private edges.
* Books of triangles sharing a spine (`Book`).
-/

public section

namespace Papers.arxiv_2609_13831

open Finset SimpleGraph

section TriangleEdges

variable {V : Type*} [DecidableEq V]

/-- The finset of non-diagonal unordered pairs (edges) spanned by a vertex set `t`. -/
def triEdges (t : Finset V) : Finset (Sym2 V) :=
  t.sym2.filter (fun e => ¬ e.IsDiag)

/-- Unfolding lemma for `triEdges`. -/
theorem triEdges_def (t : Finset V) :
    triEdges t = t.sym2.filter (fun e => ¬ e.IsDiag) := by rfl

/-- Membership characterization for `triEdges`. -/
@[simp]
theorem mem_triEdges_iff {t : Finset V} {e : Sym2 V} :
    e ∈ triEdges t ↔ (∀ v ∈ e, v ∈ t) ∧ ¬ e.IsDiag := by
  simp [triEdges_def]

/-- Membership of an explicit pair `s(u, v)` in `triEdges t`. -/
theorem mk_mem_triEdges_iff {t : Finset V} {u v : V} :
    s(u, v) ∈ triEdges t ↔ u ∈ t ∧ v ∈ t ∧ u ≠ v := by
  simp only [mem_triEdges_iff, Sym2.mk_isDiag_iff]
  constructor
  · rintro ⟨h, hne⟩
    exact ⟨h u (Sym2.mem_mk_left u v), h v (Sym2.mem_mk_right u v), hne⟩
  · rintro ⟨hu, hv, hne⟩
    refine ⟨fun w hw => ?_, hne⟩
    rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption

/-- Explicit edge set of a three-vertex triangle `{u, v, x}`. -/
theorem triEdges_triple {u v x : V} (huv : u ≠ v) (hux : u ≠ x) (hvx : v ≠ x) :
    triEdges ({u, v, x} : Finset V) = {s(u, v), s(u, x), s(v, x)} := by
  ext e
  induction e using Sym2.ind with | _ a b =>
  simp only [mk_mem_triEdges_iff, mem_insert, mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
    Prod.swap_prod_mk]
  grind

/-- Every 3-element vertex set has exactly 3 edges in `triEdges`. -/
theorem card_triEdges_of_card_three {t : Finset V} (ht : #t = 3) : #(triEdges t) = 3 := by
  obtain ⟨u, v, x, huv, hux, hvx, rfl⟩ := Finset.card_eq_three.mp ht
  rw [triEdges_triple huv hux hvx]
  refine Finset.card_eq_three.mpr ⟨s(u, v), s(u, x), s(v, x), ?_, ?_, ?_, rfl⟩ <;>
    simp [huv, hux, hvx, huv.symm, hvx.symm]

/-- Every edge of a 3-clique of `G` lies in `G.edgeSet`. -/
theorem mem_edgeSet_of_mem_triEdges {G : SimpleGraph V} {t : Finset V}
    (ht : G.IsNClique 3 t) {e : Sym2 V} (he : e ∈ triEdges t) : e ∈ G.edgeSet := by
  induction e using Sym2.ind with | _ u v =>
  obtain ⟨hu, hv, hne⟩ := mk_mem_triEdges_iff.mp he
  exact ht.isClique hu hv hne

/-- The edge set of a 3-clique of a finite graph is contained in `G.edgeFinset`. -/
theorem triEdges_subset_edgeFinset {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {t : Finset V} (ht : G.IsNClique 3 t) : triEdges t ⊆ G.edgeFinset := by
  intro e he
  exact mem_edgeFinset.mpr (mem_edgeSet_of_mem_triEdges ht he)

/-- Two vertex sets have disjoint `triEdges` iff they share at most one vertex. -/
theorem disjoint_triEdges_iff_card_inter_le_one {s t : Finset V} :
    Disjoint (triEdges s) (triEdges t) ↔ #(s ∩ t) ≤ 1 := by
  rw [Finset.disjoint_left, Finset.card_le_one]
  constructor
  · intro h a ha b hb
    by_contra hne
    have hmem : s(a, b) ∈ triEdges s :=
      mk_mem_triEdges_iff.mpr ⟨(mem_inter.mp ha).1, (mem_inter.mp hb).1, hne⟩
    have hmem' : s(a, b) ∈ triEdges t :=
      mk_mem_triEdges_iff.mpr ⟨(mem_inter.mp ha).2, (mem_inter.mp hb).2, hne⟩
    exact h hmem hmem'
  · intro h e hs ht
    induction e using Sym2.ind with | _ a b =>
    obtain ⟨has, hbs, hab⟩ := mk_mem_triEdges_iff.mp hs
    obtain ⟨hat, hbt, _⟩ := mk_mem_triEdges_iff.mp ht
    exact hab (h a (mem_inter.mpr ⟨has, hat⟩) b (mem_inter.mpr ⟨hbs, hbt⟩))

/-- A 3-element set containing edge `s(u, v)` has a unique third vertex `x`. -/
theorem exists_third_vertex {t : Finset V} {u v : V}
    (ht : #t = 3) (huv : s(u, v) ∈ triEdges t) :
    ∃ x : V, x ≠ u ∧ x ≠ v ∧ t = {u, v, x} := by
  obtain ⟨hu, hv, hne⟩ := mk_mem_triEdges_iff.mp huv
  have hsub : ({u, v} : Finset V) ⊆ t := by
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact hu
    · rw [mem_singleton.mp hw]; exact hv
  have hcard : #(t \ {u, v}) = 1 := by
    rw [card_sdiff_of_subset hsub, ht, card_pair hne]
  obtain ⟨x, hx⟩ := card_eq_one.mp hcard
  have hxmem : x ∈ t \ {u, v} := by rw [hx]; exact mem_singleton_self x
  obtain ⟨hxt, hxuv⟩ := mem_sdiff.mp hxmem
  have hxu : x ≠ u := fun h => hxuv (by simp [h])
  have hxv : x ≠ v := fun h => hxuv (by simp [h])
  refine ⟨x, hxu, hxv, ?_⟩
  ext w
  simp only [mem_insert, mem_singleton]
  constructor
  · intro hw
    by_cases hwu : w = u
    · exact Or.inl hwu
    · by_cases hwv : w = v
      · exact Or.inr (Or.inl hwv)
      · have : w ∈ t \ {u, v} := mem_sdiff.mpr ⟨hw, by simp [hwu, hwv]⟩
        rw [hx, mem_singleton] at this
        exact Or.inr (Or.inr this)
  · rintro (rfl | rfl | rfl) <;> assumption

/-- Uniqueness of the third vertex of `{u, v, x}`. -/
theorem third_vertex_eq {u v x y : V} (hxu : x ≠ u) (hxv : x ≠ v)
    (heq : ({u, v, x} : Finset V) = {u, v, y}) : x = y := by
  have hx : x ∈ ({u, v, y} : Finset V) := heq ▸ by simp
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact absurd rfl hxu
  · exact absurd rfl hxv
  · rfl

/-- Three pairwise adjacent vertices form a 3-clique. -/
theorem isNClique_triple {G : SimpleGraph V} {u v x : V}
    (huv : G.Adj u v) (hux : G.Adj u x) (hvx : G.Adj v x) :
    G.IsNClique 3 ({u, v, x} : Finset V) :=
  is3Clique_iff.mpr ⟨u, v, x, huv, hux, hvx, rfl⟩

/-- A vertex set is a 3-clique of `G.deleteEdges X` iff it is a 3-clique of `G` avoiding `X`. -/
theorem isNClique_deleteEdges_iff {G : SimpleGraph V} {X : Finset (Sym2 V)} {t : Finset V} :
    (G.deleteEdges (X : Set (Sym2 V))).IsNClique 3 t ↔
      G.IsNClique 3 t ∧ Disjoint (triEdges t) X := by
  constructor
  · intro ht
    refine ⟨ht.mono (G.deleteEdges_le _), Finset.disjoint_left.mpr fun e het heX => ?_⟩
    induction e using Sym2.ind with | _ u v =>
    obtain ⟨hu, hv, hne⟩ := mk_mem_triEdges_iff.mp het
    exact (deleteEdges_adj.mp (ht.isClique hu hv hne)).2 heX
  · rintro ⟨ht, hdisj⟩
    refine ⟨fun u hu v hv hne => deleteEdges_adj.mpr ⟨ht.isClique hu hv hne, ?_⟩, ht.card_eq⟩
    exact Finset.disjoint_left.mp hdisj (mk_mem_triEdges_iff.mpr ⟨hu, hv, hne⟩)

/-- The union `E(P)` of edge sets of triangles in `P`. -/
def packingEdges (P : Finset (Finset V)) : Finset (Sym2 V) :=
  P.biUnion triEdges

/-- Unfolding lemma for `packingEdges`. -/
theorem packingEdges_def (P : Finset (Finset V)) :
    packingEdges P = P.biUnion triEdges := by rfl

/-- Membership characterization for `packingEdges`. -/
@[simp]
theorem mem_packingEdges_iff {P : Finset (Finset V)} {e : Sym2 V} :
    e ∈ packingEdges P ↔ ∃ t ∈ P, e ∈ triEdges t := by
  simp [packingEdges_def]

/-- Monotonicity of `packingEdges`. -/
theorem packingEdges_mono {P Q : Finset (Finset V)} (h : P ⊆ Q) :
    packingEdges P ⊆ packingEdges Q :=
  Finset.biUnion_subset_biUnion_of_subset_left triEdges h

/-- Every edge of `packingEdges P` lies in `G.edgeSet` if every member of `P` is a 3-clique. -/
theorem mem_edgeSet_of_mem_packingEdges {G : SimpleGraph V} {P : Finset (Finset V)}
    (hP : ∀ t ∈ P, G.IsNClique 3 t) {e : Sym2 V} (he : e ∈ packingEdges P) : e ∈ G.edgeSet := by
  obtain ⟨t, ht, het⟩ := mem_packingEdges_iff.mp he
  exact mem_edgeSet_of_mem_triEdges (hP t ht) het

/-- Cardinality of `packingEdges P` for an edge-disjoint triangle family `P` is `3 * #P`. -/
theorem card_packingEdges {G : SimpleGraph V} {P : Finset (Finset V)}
    (hP : G.IsEdgeDisjointTriangleFamily P) : #(packingEdges P) = 3 * #P := by
  rw [packingEdges_def, Finset.card_biUnion]
  · calc
      ∑ t ∈ P, #(triEdges t) = ∑ _t ∈ P, 3 :=
        Finset.sum_congr rfl fun t ht => card_triEdges_of_card_three (hP.isNClique ht).card_eq
      _ = #P * 3 := by simp
      _ = 3 * #P := mul_comm _ _
  · intro s hs t ht hne
    exact disjoint_triEdges_iff_card_inter_le_one.mpr (hP.card_inter_le_one hs ht hne)

/-- If two triangles in an edge-disjoint family share an edge, they are equal. -/
theorem eq_of_mem_triEdges_of_packing {G : SimpleGraph V} {P : Finset (Finset V)}
    (hP : G.IsEdgeDisjointTriangleFamily P) {s t : Finset V} {e : Sym2 V}
    (hs : s ∈ P) (ht : t ∈ P) (hes : e ∈ triEdges s) (het : e ∈ triEdges t) : s = t := by
  by_contra hne
  exact Finset.disjoint_left.mp
    (disjoint_triEdges_iff_card_inter_le_one.mpr (hP.card_inter_le_one hs ht hne)) hes het

end TriangleEdges

section FamilyPackingsAndTransversals

variable {V : Type*} [DecidableEq V]

/-- `P` is a packing in a triangle family `𝒯` of `G` if `P ⊆ 𝒯` and `P` is pairwise
edge-disjoint. -/
def IsFamilyPacking (G : SimpleGraph V) (𝒯 P : Finset (Finset V)) : Prop :=
  P ⊆ 𝒯 ∧ G.IsEdgeDisjointTriangleFamily P

/-- Unfolding lemma for `IsFamilyPacking`. -/
theorem isFamilyPacking_def {G : SimpleGraph V} {𝒯 P : Finset (Finset V)} :
    IsFamilyPacking G 𝒯 P ↔ P ⊆ 𝒯 ∧ G.IsEdgeDisjointTriangleFamily P := Iff.rfl

/-- Constructor for `IsFamilyPacking`. -/
theorem IsFamilyPacking.mk {G : SimpleGraph V} {𝒯 P : Finset (Finset V)}
    (hsub : P ⊆ 𝒯) (hdisj : G.IsEdgeDisjointTriangleFamily P) : IsFamilyPacking G 𝒯 P :=
  ⟨hsub, hdisj⟩

/-- A packing in `𝒯` is a subset of `𝒯`. -/
theorem IsFamilyPacking.subset {G : SimpleGraph V} {𝒯 P : Finset (Finset V)}
    (hP : IsFamilyPacking G 𝒯 P) : P ⊆ 𝒯 := hP.1

/-- A packing in `𝒯` is an edge-disjoint triangle family of `G`. -/
theorem IsFamilyPacking.isEdgeDisjoint {G : SimpleGraph V} {𝒯 P : Finset (Finset V)}
    (hP : IsFamilyPacking G 𝒯 P) : G.IsEdgeDisjointTriangleFamily P := hP.2

/-- `P` is a maximal packing in `𝒯` if no triangle in `𝒯 \ P` can be added to `P`. -/
def IsMaximalFamilyPacking (G : SimpleGraph V) (𝒯 P : Finset (Finset V)) : Prop :=
  IsFamilyPacking G 𝒯 P ∧ ∀ t ∈ 𝒯, t ∉ P → ¬ IsFamilyPacking G 𝒯 (insert t P)

/-- Unfolding lemma for `IsMaximalFamilyPacking`. -/
theorem isMaximalFamilyPacking_def {G : SimpleGraph V} {𝒯 P : Finset (Finset V)} :
    IsMaximalFamilyPacking G 𝒯 P ↔
      IsFamilyPacking G 𝒯 P ∧ ∀ t ∈ 𝒯, t ∉ P → ¬ IsFamilyPacking G 𝒯 (insert t P) := Iff.rfl

/-- A maximal packing in `𝒯` is a packing in `𝒯`. -/
theorem IsMaximalFamilyPacking.packing {G : SimpleGraph V} {𝒯 P : Finset (Finset V)}
    (hP : IsMaximalFamilyPacking G 𝒯 P) : IsFamilyPacking G 𝒯 P := hP.1

/-- `P` is a maximum packing in `𝒯` if it achieves the maximum size among packings in `𝒯`. -/
def IsMaxFamilyPacking (G : SimpleGraph V) (𝒯 P : Finset (Finset V)) : Prop :=
  IsFamilyPacking G 𝒯 P ∧ ∀ P', IsFamilyPacking G 𝒯 P' → #P' ≤ #P

/-- Unfolding lemma for `IsMaxFamilyPacking`. -/
theorem isMaxFamilyPacking_def {G : SimpleGraph V} {𝒯 P : Finset (Finset V)} :
    IsMaxFamilyPacking G 𝒯 P ↔
      IsFamilyPacking G 𝒯 P ∧ ∀ P', IsFamilyPacking G 𝒯 P' → #P' ≤ #P := Iff.rfl

/-- A maximum packing in `𝒯` is a packing in `𝒯`. -/
theorem IsMaxFamilyPacking.packing {G : SimpleGraph V} {𝒯 P : Finset (Finset V)}
    (hP : IsMaxFamilyPacking G 𝒯 P) : IsFamilyPacking G 𝒯 P := hP.1

/-- Every packing in `𝒯` has cardinality at most a maximum packing. -/
theorem IsMaxFamilyPacking.card_le {G : SimpleGraph V} {𝒯 P : Finset (Finset V)}
    (hP : IsMaxFamilyPacking G 𝒯 P) {P' : Finset (Finset V)} (hP' : IsFamilyPacking G 𝒯 P') :
    #P' ≤ #P := hP.2 P' hP'

/-- Every maximum packing in `𝒯` is maximal in `𝒯`. -/
theorem IsMaxFamilyPacking.isMaximal {G : SimpleGraph V} {𝒯 P : Finset (Finset V)}
    (hP : IsMaxFamilyPacking G 𝒯 P) : IsMaximalFamilyPacking G 𝒯 P := by
  refine ⟨hP.1, fun t _ htP hadd => ?_⟩
  have hle := hP.2 (insert t P) hadd
  rw [Finset.card_insert_of_notMem htP] at hle
  omega

/-- Every triangle in `𝒯` shares an edge with a maximal packing `P` in `𝒯`. -/
theorem IsMaximalFamilyPacking.exists_mem_packingEdges {G : SimpleGraph V}
    {𝒯 P : Finset (Finset V)} (h𝒯 : ∀ t ∈ 𝒯, G.IsNClique 3 t)
    (hP : IsMaximalFamilyPacking G 𝒯 P) {t : Finset V} (ht : t ∈ 𝒯) :
    ∃ e ∈ triEdges t, e ∈ packingEdges P := by
  by_cases htP : t ∈ P
  · obtain ⟨u, v, x, huv, _, _, rfl⟩ := Finset.card_eq_three.mp (h𝒯 t ht).card_eq
    have he : s(u, v) ∈ triEdges {u, v, x} := by simp [huv]
    exact ⟨s(u, v), he, mem_packingEdges_iff.mpr ⟨{u, v, x}, htP, he⟩⟩
  · by_contra hno
    push Not at hno
    apply hP.2 t ht htP
    refine ⟨Finset.insert_subset_iff.mpr ⟨ht, hP.1.1⟩, ?_⟩
    rw [isEdgeDisjointTriangleFamily_def]
    refine ⟨fun s hs => ?_, ?_⟩
    · rcases Finset.mem_insert.mp hs with hst | hs
      · exact hst ▸ h𝒯 t ht
      · exact hP.1.2.isNClique hs
    · intro s hs s' hs' hne
      rcases Finset.mem_insert.mp hs with hst | hsP <;>
        rcases Finset.mem_insert.mp hs' with hs't | hs'P
      · exact absurd (hst.trans hs't.symm) hne
      · subst hst
        exact disjoint_triEdges_iff_card_inter_le_one.mp
          (Finset.disjoint_left.mpr fun e hes hes' =>
            hno e hes (mem_packingEdges_iff.mpr ⟨s', hs'P, hes'⟩))
      · subst hs't
        exact disjoint_triEdges_iff_card_inter_le_one.mp
          (Finset.disjoint_right.mpr fun e hes' hes =>
            hno e hes' (mem_packingEdges_iff.mpr ⟨s, hsP, hes⟩))
      · exact hP.1.2.card_inter_le_one hsP hs'P hne

/-- Any packing of size equal to a maximum packing is itself maximum (hence maximal). -/
theorem isMaxFamilyPacking_of_card_eq {G : SimpleGraph V} {𝒯 P Q : Finset (Finset V)}
    (hP : IsMaxFamilyPacking G 𝒯 P) (hQ : IsFamilyPacking G 𝒯 Q) (hcard : #Q = #P) :
    IsMaxFamilyPacking G 𝒯 Q :=
  ⟨hQ, fun P' hP' => hcard ▸ hP.2 P' hP'⟩

/-- Every finite triangle family `𝒯` admits a maximum packing. -/
theorem exists_isMaxFamilyPacking (G : SimpleGraph V) (𝒯 : Finset (Finset V)) :
    ∃ P : Finset (Finset V), IsMaxFamilyPacking G 𝒯 P := by
  classical
  let S := 𝒯.powerset.filter (fun P => G.IsEdgeDisjointTriangleFamily P)
  have hS : S.Nonempty := ⟨∅, by simp [S]⟩
  obtain ⟨P, hPS, hmax⟩ := Finset.exists_max_image S Finset.card hS
  simp only [S, Finset.mem_filter, Finset.mem_powerset] at hPS
  refine ⟨P, ⟨hPS.1, hPS.2⟩, fun P' hP' => hmax P' ?_⟩
  simp only [S, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨hP'.1, hP'.2⟩

/-- `E'` is a transversal of a triangle family `𝒯` in `G` if `E' ⊆ G.edgeSet` and `E'` hits
every triangle in `𝒯`. -/
def IsFamilyTransversal (G : SimpleGraph V) (𝒯 : Finset (Finset V))
    (E' : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ E', e ∈ G.edgeSet) ∧ ∀ t ∈ 𝒯, ∃ e ∈ E', e ∈ triEdges t

/-- Unfolding lemma for `IsFamilyTransversal`. -/
theorem isFamilyTransversal_def {G : SimpleGraph V} {𝒯 : Finset (Finset V)}
    {E' : Finset (Sym2 V)} :
    IsFamilyTransversal G 𝒯 E' ↔
      (∀ e ∈ E', e ∈ G.edgeSet) ∧ ∀ t ∈ 𝒯, ∃ e ∈ E', e ∈ triEdges t := Iff.rfl

/-- Constructor for `IsFamilyTransversal`. -/
theorem IsFamilyTransversal.mk {G : SimpleGraph V} {𝒯 : Finset (Finset V)}
    {E' : Finset (Sym2 V)} (hedge : ∀ e ∈ E', e ∈ G.edgeSet)
    (hhit : ∀ t ∈ 𝒯, ∃ e ∈ E', e ∈ triEdges t) : IsFamilyTransversal G 𝒯 E' :=
  ⟨hedge, hhit⟩

/-- Every edge of a family transversal lies in `G.edgeSet`. -/
theorem IsFamilyTransversal.edge_mem {G : SimpleGraph V} {𝒯 : Finset (Finset V)}
    {E' : Finset (Sym2 V)} (hE' : IsFamilyTransversal G 𝒯 E') {e : Sym2 V} (he : e ∈ E') :
    e ∈ G.edgeSet := hE'.1 e he

/-- Every triangle in `𝒯` meets a family transversal of `𝒯`. -/
theorem IsFamilyTransversal.hits {G : SimpleGraph V} {𝒯 : Finset (Finset V)}
    {E' : Finset (Sym2 V)} (hE' : IsFamilyTransversal G 𝒯 E') {t : Finset V} (ht : t ∈ 𝒯) :
    ∃ e ∈ E', e ∈ triEdges t := hE'.2 t ht

/-- Decidability of `IsFamilyTransversal` for finite graphs. -/
instance instDecidableIsFamilyTransversal (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (𝒯 : Finset (Finset V)) (E' : Finset (Sym2 V)) :
    Decidable (IsFamilyTransversal G 𝒯 E') :=
  decidable_of_iff
    ((∀ e ∈ E', e ∈ G.edgeFinset) ∧ ∀ t ∈ 𝒯, ∃ e ∈ E', e ∈ triEdges t)
    (by simp [isFamilyTransversal_def])

/-- The minimum transversal size `τ(𝒯)` of a triangle family `𝒯 ⊆ G.cliqueFinset 3`
(returns `0` if no transversal exists within `G.edgeFinset`, which never occurs when
`𝒯 ⊆ G.cliqueFinset 3`). -/
def familyTransversalNumber (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (𝒯 : Finset (Finset V)) : ℕ :=
  let S := G.edgeFinset.powerset.filter (IsFamilyTransversal G 𝒯)
  if h : S.Nonempty then S.inf' h Finset.card else 0

/-- Every transversal of `𝒯` bounds `familyTransversalNumber G 𝒯` from above. -/
theorem IsFamilyTransversal.familyTransversalNumber_le {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {𝒯 : Finset (Finset V)} {E' : Finset (Sym2 V)}
    (hE' : IsFamilyTransversal G 𝒯 E') :
    familyTransversalNumber G 𝒯 ≤ #E' := by
  have hmem : E' ∈ G.edgeFinset.powerset.filter (IsFamilyTransversal G 𝒯) := by
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun e he => mem_edgeFinset.mpr (hE'.1 e he), hE'⟩
  have hne : (G.edgeFinset.powerset.filter (IsFamilyTransversal G 𝒯)).Nonempty := ⟨E', hmem⟩
  simp only [familyTransversalNumber, hne, ↓reduceDIte]
  exact Finset.inf'_le Finset.card hmem

/-- Every triangle family `𝒯 ⊆ G.cliqueFinset 3` has a minimum transversal achieving
`familyTransversalNumber G 𝒯`. -/
theorem exists_isFamilyTransversal_card_eq {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {𝒯 : Finset (Finset V)} (h𝒯 : ∀ t ∈ 𝒯, G.IsNClique 3 t) :
    ∃ E' : Finset (Sym2 V), IsFamilyTransversal G 𝒯 E' ∧ #E' = familyTransversalNumber G 𝒯 := by
  have hall : IsFamilyTransversal G 𝒯 G.edgeFinset := by
    refine ⟨fun e he => mem_edgeFinset.mp he, fun t ht => ?_⟩
    obtain ⟨u, v, x, huv, _, _, rfl⟩ := is3Clique_iff.mp (h𝒯 t ht)
    exact ⟨s(u, v), mem_edgeFinset.mpr huv, by simp [huv.ne]⟩
  have hne : (G.edgeFinset.powerset.filter (IsFamilyTransversal G 𝒯)).Nonempty :=
    ⟨G.edgeFinset, by simp [hall]⟩
  obtain ⟨E', hE', hmin⟩ := Finset.exists_mem_eq_inf' hne Finset.card
  simp only [Finset.mem_filter, Finset.mem_powerset] at hE'
  refine ⟨E', hE'.2, ?_⟩
  simp only [familyTransversalNumber, hne, ↓reduceDIte]
  exact hmin.symm

/-- Bridge: a packing in `G.cliqueFinset 3` is an edge-disjoint triangle family of `G`. -/
theorem isFamilyPacking_cliqueFinset_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {P : Finset (Finset V)} :
    IsFamilyPacking G (G.cliqueFinset 3) P ↔ G.IsEdgeDisjointTriangleFamily P := by
  rw [isFamilyPacking_def, isEdgeDisjointTriangleFamily_iff]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- Bridge: a maximum packing in `G.cliqueFinset 3` has cardinality `G.maxEdgeDisjointTriangles`. -/
theorem IsMaxFamilyPacking.card_eq_maxEdgeDisjointTriangles {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {P : Finset (Finset V)}
    (hP : IsMaxFamilyPacking G (G.cliqueFinset 3) P) :
    #P = G.maxEdgeDisjointTriangles := by
  obtain ⟨Q, hQ, hQcard⟩ := G.exists_isEdgeDisjointTriangleFamily_card_eq_maxEdgeDisjointTriangles
  apply le_antisymm
  · exact hP.1.2.card_le_maxEdgeDisjointTriangles
  · rw [← hQcard]
    exact hP.2 Q (isFamilyPacking_cliqueFinset_iff.mpr hQ)

/-- Bridge: a transversal of `G.cliqueFinset 3` is a `SimpleGraph.IsTriangleTransversal`. -/
theorem isFamilyTransversal_cliqueFinset_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {E' : Finset (Sym2 V)} :
    IsFamilyTransversal G (G.cliqueFinset 3) E' ↔ G.IsTriangleTransversal E' := by
  rw [isFamilyTransversal_def, isTriangleTransversal_iff_exists_sym2]
  refine and_congr_right fun hsub => ?_
  constructor
  · intro h s hs
    obtain ⟨e, heE', het⟩ := h s (mem_cliqueFinset_iff.mpr hs)
    exact ⟨e, heE', (mem_triEdges_iff.mp het).1⟩
  · intro h s hs
    obtain ⟨e, heE', hsub_s⟩ := h s (mem_cliqueFinset_iff.mp hs)
    exact ⟨e, heE', mem_triEdges_iff.mpr ⟨hsub_s, G.not_isDiag_of_mem_edgeSet (hsub e heE')⟩⟩

/-- Bridge: `familyTransversalNumber G (G.cliqueFinset 3)` equals `G.minTriangleTransversal`. -/
theorem familyTransversalNumber_cliqueFinset {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] :
    familyTransversalNumber G (G.cliqueFinset 3) = G.minTriangleTransversal := by
  apply le_antisymm
  · obtain ⟨E', hE', hcard⟩ := G.exists_isTriangleTransversal_card_eq_minTriangleTransversal
    rw [← hcard]
    exact (isFamilyTransversal_cliqueFinset_iff.mpr hE').familyTransversalNumber_le
  · obtain ⟨E', hE', hcard⟩ :=
      exists_isFamilyTransversal_card_eq (G := G) (𝒯 := G.cliqueFinset 3)
        (fun t ht => mem_cliqueFinset_iff.mp ht)
    rw [← hcard]
    exact (isFamilyTransversal_cliqueFinset_iff.mp hE').minTriangleTransversal_le

end FamilyPackingsAndTransversals

section ColoredFamilies

variable {V : Type*} [DecidableEq V]

/-- Given a graph `H` and a set `R` of red edges, `coloredTriangles H R` (`ℱ(H)`) is the family
of all triangles of `H` having exactly one red edge (and two blue edges). -/
def coloredTriangles (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    (R : Finset (Sym2 V)) : Finset (Finset V) :=
  (H.cliqueFinset 3).filter (fun t => #(triEdges t ∩ R) = 1)

/-- Membership characterization for `coloredTriangles`. -/
@[simp]
theorem mem_coloredTriangles_iff {H : SimpleGraph V} [Fintype V] [DecidableRel H.Adj]
    {R : Finset (Sym2 V)} {t : Finset V} :
    t ∈ coloredTriangles H R ↔ H.IsNClique 3 t ∧ #(triEdges t ∩ R) = 1 := by
  simp [coloredTriangles]

/-- Every member of `coloredTriangles H R` is a 3-clique of `H`. -/
theorem isNClique_of_mem_coloredTriangles {H : SimpleGraph V} [Fintype V] [DecidableRel H.Adj]
    {R : Finset (Sym2 V)} {t : Finset V} (ht : t ∈ coloredTriangles H R) : H.IsNClique 3 t :=
  (mem_coloredTriangles_iff.mp ht).1

/-- Every member of `coloredTriangles H R` has a unique red edge. -/
theorem exists_unique_red_edge {H : SimpleGraph V} [Fintype V] [DecidableRel H.Adj]
    {R : Finset (Sym2 V)} {t : Finset V} (ht : t ∈ coloredTriangles H R) :
    ∃! e : Sym2 V, e ∈ triEdges t ∧ e ∈ R := by
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp (mem_coloredTriangles_iff.mp ht).2
  refine ⟨e, ?_, fun e' he' => ?_⟩
  · have : e ∈ triEdges t ∩ R := by rw [he]; exact mem_singleton_self e
    exact mem_inter.mp this
  · have : e' ∈ triEdges t ∩ R := mem_inter.mpr he'
    rw [he, mem_singleton] at this
    exact this

/-- Every member of `coloredTriangles H R` has exactly 2 blue edges (edges outside `R`). -/
theorem card_blue_triEdges {H : SimpleGraph V} [Fintype V] [DecidableRel H.Adj]
    {R : Finset (Sym2 V)} {t : Finset V} (ht : t ∈ coloredTriangles H R) :
    #(triEdges t \ R) = 2 := by
  have h1 := (mem_coloredTriangles_iff.mp ht).2
  have h3 := card_triEdges_of_card_three (mem_coloredTriangles_iff.mp ht).1.card_eq
  have hsum := Finset.card_sdiff_add_card_inter (triEdges t) R
  omega

/-- The red edges `R(P)` used by a triangle packing `P`. -/
def redEdges (P : Finset (Finset V)) (R : Finset (Sym2 V)) : Finset (Sym2 V) :=
  packingEdges P ∩ R

/-- The blue edges `B(P)` used by a triangle packing `P`. -/
def blueEdges (P : Finset (Finset V)) (R : Finset (Sym2 V)) : Finset (Sym2 V) :=
  packingEdges P \ R

/-- Membership in `redEdges P R`. -/
@[simp]
theorem mem_redEdges_iff {P : Finset (Finset V)} {R : Finset (Sym2 V)} {e : Sym2 V} :
    e ∈ redEdges P R ↔ (∃ t ∈ P, e ∈ triEdges t) ∧ e ∈ R := by
  simp [redEdges]

/-- Membership in `blueEdges P R`. -/
@[simp]
theorem mem_blueEdges_iff {P : Finset (Finset V)} {R : Finset (Sym2 V)} {e : Sym2 V} :
    e ∈ blueEdges P R ↔ (∃ t ∈ P, e ∈ triEdges t) ∧ e ∉ R := by
  simp [blueEdges]

/-- `redEdges P R` is a subset of `packingEdges P`. -/
theorem redEdges_subset_packingEdges (P : Finset (Finset V)) (R : Finset (Sym2 V)) :
    redEdges P R ⊆ packingEdges P :=
  Finset.inter_subset_left

/-- `blueEdges P R` is a subset of `packingEdges P`. -/
theorem blueEdges_subset_packingEdges (P : Finset (Finset V)) (R : Finset (Sym2 V)) :
    blueEdges P R ⊆ packingEdges P :=
  Finset.sdiff_subset

/-- `redEdges P R` and `blueEdges P R` partition `packingEdges P`. -/
theorem redEdges_union_blueEdges (P : Finset (Finset V)) (R : Finset (Sym2 V)) :
    redEdges P R ∪ blueEdges P R = packingEdges P := by
  ext e; simp [redEdges, blueEdges]

/-- `redEdges P R` and `blueEdges P R` are disjoint. -/
theorem disjoint_redEdges_blueEdges (P : Finset (Finset V)) (R : Finset (Sym2 V)) :
    Disjoint (redEdges P R) (blueEdges P R) := by
  rw [Finset.disjoint_left]
  intro e hr hb
  exact (mem_blueEdges_iff.mp hb).2 (mem_redEdges_iff.mp hr).2

/-- A packing `P` in `ℱ(H)` has `#(redEdges P R) = #P`. -/
theorem card_redEdges {H : SimpleGraph V} [Fintype V] [DecidableRel H.Adj]
    {R : Finset (Sym2 V)} {P : Finset (Finset V)}
    (hP : IsFamilyPacking H (coloredTriangles H R) P) :
    #(redEdges P R) = #P := by
  have heq : redEdges P R = P.biUnion (fun t => triEdges t ∩ R) := by
    ext e
    simp only [mem_redEdges_iff, Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · rintro ⟨⟨t, ht, het⟩, heR⟩; exact ⟨t, ht, het, heR⟩
    · rintro ⟨t, ht, het, heR⟩; exact ⟨⟨t, ht, het⟩, heR⟩
  rw [heq, Finset.card_biUnion]
  · calc
      ∑ t ∈ P, #(triEdges t ∩ R) = ∑ _t ∈ P, 1 :=
        Finset.sum_congr rfl fun t ht => (mem_coloredTriangles_iff.mp (hP.1 ht)).2
      _ = #P := by simp
  · intro s hs t ht hne
    exact (disjoint_triEdges_iff_card_inter_le_one.mpr
      (hP.2.card_inter_le_one hs ht hne)).mono Finset.inter_subset_left Finset.inter_subset_left

/-- A packing `P` in `ℱ(H)` has `#(blueEdges P R) = 2 * #P`. -/
theorem card_blueEdges {H : SimpleGraph V} [Fintype V] [DecidableRel H.Adj]
    {R : Finset (Sym2 V)} {P : Finset (Finset V)}
    (hP : IsFamilyPacking H (coloredTriangles H R) P) :
    #(blueEdges P R) = 2 * #P := by
  have h1 := card_redEdges hP
  have h3 := card_packingEdges hP.2
  have hsum := Finset.card_sdiff_add_card_inter (packingEdges P) R
  change #(blueEdges P R) + #(redEdges P R) = #(packingEdges P) at hsum
  omega

/-- The surviving family `ℱ_P = ℱ(H - B(P))`. -/
def survivingTriangles (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    (R : Finset (Sym2 V)) (P : Finset (Finset V)) : Finset (Finset V) :=
  coloredTriangles (H.deleteEdges (blueEdges P R : Set (Sym2 V))) R

/-- Unfolding lemma for `survivingTriangles`. -/
theorem survivingTriangles_def (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    (R : Finset (Sym2 V)) (P : Finset (Finset V)) :
    survivingTriangles H R P =
      coloredTriangles (H.deleteEdges (blueEdges P R : Set (Sym2 V))) R := by rfl

/-- Membership characterization for `survivingTriangles H R P`. -/
@[simp]
theorem mem_survivingTriangles_iff {H : SimpleGraph V} [Fintype V] [DecidableRel H.Adj]
    {R : Finset (Sym2 V)} {P : Finset (Finset V)} {t : Finset V} :
    t ∈ survivingTriangles H R P ↔
      t ∈ coloredTriangles H R ∧ Disjoint (triEdges t) (blueEdges P R) := by
  simp only [survivingTriangles, mem_coloredTriangles_iff, isNClique_deleteEdges_iff]
  tauto

/-- `survivingTriangles H R P` is a subset of `coloredTriangles H R`. -/
theorem survivingTriangles_subset {H : SimpleGraph V} [Fintype V] [DecidableRel H.Adj]
    (R : Finset (Sym2 V)) (P : Finset (Finset V)) :
    survivingTriangles H R P ⊆ coloredTriangles H R :=
  fun _ ht => (mem_survivingTriangles_iff.mp ht).1

/-- For a maximum packing `P` in `ℱ(H)`, every member of `ℱ_P` has its red edge in `R(P)`. -/
theorem red_edge_mem_redEdges_of_mem_surviving {H : SimpleGraph V} [Fintype V]
    [DecidableRel H.Adj] {R : Finset (Sym2 V)} {P : Finset (Finset V)}
    (hP : IsMaxFamilyPacking H (coloredTriangles H R) P)
    {t : Finset V} (ht : t ∈ survivingTriangles H R P)
    {e : Sym2 V} (het : e ∈ triEdges t) (heR : e ∈ R) :
    e ∈ redEdges P R := by
  obtain ⟨htF, hdisjB⟩ := mem_survivingTriangles_iff.mp ht
  obtain ⟨e', ⟨he't, he'R⟩, huniq⟩ := exists_unique_red_edge htF
  have hee' : e = e' := huniq e ⟨het, heR⟩
  subst hee'
  obtain ⟨f, hft, hfP⟩ := hP.isMaximal.exists_mem_packingEdges
    (fun s hs => isNClique_of_mem_coloredTriangles hs) htF
  by_cases hfR : f ∈ R
  · have hfe : f = e := huniq f ⟨hft, hfR⟩
    subst hfe
    exact mem_inter.mpr ⟨hfP, heR⟩
  · exact absurd (mem_sdiff.mpr ⟨hfP, hfR⟩) (Finset.disjoint_left.mp hdisjB hft)

/-- No member of a packing `P` in `ℱ(H)` survives in `ℱ_P`. -/
theorem not_mem_survivingTriangles_of_mem {H : SimpleGraph V} [Fintype V] [DecidableRel H.Adj]
    {R : Finset (Sym2 V)} {P : Finset (Finset V)}
    (hP : IsFamilyPacking H (coloredTriangles H R) P)
    {t : Finset V} (ht : t ∈ P) : t ∉ survivingTriangles H R P := by
  intro hts
  have hdisj := (mem_survivingTriangles_iff.mp hts).2
  have h2 : #(triEdges t \ R) = 2 := card_blue_triEdges (hP.1 ht)
  obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < #(triEdges t \ R))
  obtain ⟨het, heR⟩ := mem_sdiff.mp he
  exact Finset.disjoint_left.mp hdisj het (mem_blueEdges_iff.mpr ⟨⟨t, ht, het⟩, heR⟩)

/-- An edge `e` is *private* in a triangle family `𝒯` if exactly one member of `𝒯` contains `e`. -/
def IsPrivateEdge (𝒯 : Finset (Finset V)) (e : Sym2 V) : Prop :=
  #(𝒯.filter (fun t => e ∈ triEdges t)) = 1

/-- Unfolding lemma for `IsPrivateEdge`. -/
theorem isPrivateEdge_def {𝒯 : Finset (Finset V)} {e : Sym2 V} :
    IsPrivateEdge 𝒯 e ↔ #(𝒯.filter (fun t => e ∈ triEdges t)) = 1 := Iff.rfl

/-- Decidability of `IsPrivateEdge`. -/
instance instDecidableIsPrivateEdge (𝒯 : Finset (Finset V)) (e : Sym2 V) :
    Decidable (IsPrivateEdge 𝒯 e) :=
  inferInstanceAs (Decidable (#(𝒯.filter (fun t => e ∈ triEdges t)) = 1))

/-- Characterization of `IsPrivateEdge` via unique existence. -/
theorem isPrivateEdge_iff {𝒯 : Finset (Finset V)} {e : Sym2 V} :
    IsPrivateEdge 𝒯 e ↔ ∃! t, t ∈ 𝒯 ∧ e ∈ triEdges t := by
  rw [isPrivateEdge_def, Finset.card_eq_one]
  constructor
  · rintro ⟨t, ht⟩
    have hmem : t ∈ 𝒯.filter (fun s => e ∈ triEdges s) := by rw [ht]; exact mem_singleton_self t
    refine ⟨t, Finset.mem_filter.mp hmem, fun s hs => ?_⟩
    have : s ∈ 𝒯.filter (fun s => e ∈ triEdges s) := Finset.mem_filter.mpr hs
    rw [ht, mem_singleton] at this
    exact this
  · rintro ⟨t, ht, huniq⟩
    refine ⟨t, ?_⟩
    ext s
    simp only [Finset.mem_filter, mem_singleton]
    exact ⟨fun hs => huniq s hs, fun h => h ▸ ht⟩

/-- Monotonicity of privacy to subfamilies containing the witnessing triangle. -/
theorem IsPrivateEdge.mono_subfamily {𝒯 𝒮 : Finset (Finset V)} {e : Sym2 V} {t : Finset V}
    (hpriv : IsPrivateEdge 𝒯 e) (hsub : 𝒮 ⊆ 𝒯) (ht : t ∈ 𝒮) (het : e ∈ triEdges t) :
    IsPrivateEdge 𝒮 e := by
  obtain ⟨t', _, huniq⟩ := isPrivateEdge_iff.mp hpriv
  have htt' : t = t' := huniq t ⟨hsub ht, het⟩
  subst htt'
  exact isPrivateEdge_iff.mpr ⟨t, ⟨ht, het⟩, fun s hs => huniq s ⟨hsub hs.1, hs.2⟩⟩

/-- Members of `P` whose red edge is private in `𝒯`. -/
def privateRedTriangles (𝒯 P : Finset (Finset V)) (R : Finset (Sym2 V)) : Finset (Finset V) :=
  P.filter (fun t => ∃ e ∈ triEdges t, e ∈ R ∧ IsPrivateEdge 𝒯 e)

/-- The number of members of `P` whose red edge is private in `𝒯`. -/
def privateRedCount (𝒯 P : Finset (Finset V)) (R : Finset (Sym2 V)) : ℕ :=
  #(privateRedTriangles 𝒯 P R)

/-- Unfolding lemma for `privateRedCount`. -/
theorem privateRedCount_def (𝒯 P : Finset (Finset V)) (R : Finset (Sym2 V)) :
    privateRedCount 𝒯 P R = #(privateRedTriangles 𝒯 P R) := by rfl

/-- `privateRedTriangles 𝒯 P R` is a subset of `P`. -/
theorem privateRedTriangles_subset (𝒯 P : Finset (Finset V)) (R : Finset (Sym2 V)) :
    privateRedTriangles 𝒯 P R ⊆ P :=
  Finset.filter_subset _ _

/-- Membership characterization for `privateRedTriangles`. -/
@[simp]
theorem mem_privateRedTriangles_iff {𝒯 P : Finset (Finset V)} {R : Finset (Sym2 V)}
    {t : Finset V} :
    t ∈ privateRedTriangles 𝒯 P R ↔ t ∈ P ∧ ∃ e ∈ triEdges t, e ∈ R ∧ IsPrivateEdge 𝒯 e := by
  simp [privateRedTriangles]

/-- `privateRedCount 𝒯 P R ≤ #P`. -/
theorem privateRedCount_le_card (𝒯 P : Finset (Finset V)) (R : Finset (Sym2 V)) :
    privateRedCount 𝒯 P R ≤ #P :=
  Finset.card_filter_le _ _

end ColoredFamilies

section Books

variable {V : Type*} [DecidableEq V]

/-- A *book* of triangles sharing a common spine edge. -/
@[ext]
structure Book (V : Type*) where
  /-- The common spine edge shared by all pages of the book. -/
  spine : Sym2 V
  /-- The finite set of triangle pages containing `spine`. -/
  pages : Finset (Finset V)
  deriving DecidableEq

/-- A `Book V` is a valid book in `G` if it has at least one page and every page is a 3-clique
of `G` containing `spine`. -/
def Book.IsValid (G : SimpleGraph V) (B : Book V) : Prop :=
  B.pages.Nonempty ∧ ∀ t ∈ B.pages, G.IsNClique 3 t ∧ B.spine ∈ triEdges t

/-- Unfolding lemma for `Book.IsValid`. -/
theorem Book.isValid_def {G : SimpleGraph V} {B : Book V} :
    B.IsValid G ↔ B.pages.Nonempty ∧ ∀ t ∈ B.pages, G.IsNClique 3 t ∧ B.spine ∈ triEdges t :=
  Iff.rfl

/-- Constructor for `Book.IsValid`. -/
theorem Book.IsValid.mk {G : SimpleGraph V} {B : Book V} (hne : B.pages.Nonempty)
    (hpages : ∀ t ∈ B.pages, G.IsNClique 3 t ∧ B.spine ∈ triEdges t) : B.IsValid G :=
  ⟨hne, hpages⟩

/-- A valid book has at least one page. -/
theorem Book.IsValid.nonempty {G : SimpleGraph V} {B : Book V} (hB : B.IsValid G) :
    B.pages.Nonempty := hB.1

/-- Every page of a valid book is a 3-clique of `G`. -/
theorem Book.IsValid.isNClique {G : SimpleGraph V} {B : Book V} (hB : B.IsValid G)
    {t : Finset V} (ht : t ∈ B.pages) : G.IsNClique 3 t := (hB.2 t ht).1

/-- Every page of a valid book contains the spine. -/
theorem Book.IsValid.spine_mem_triEdges {G : SimpleGraph V} {B : Book V} (hB : B.IsValid G)
    {t : Finset V} (ht : t ∈ B.pages) : B.spine ∈ triEdges t := (hB.2 t ht).2

/-- The support of a book is the union of the edge sets of its pages. -/
def Book.support (B : Book V) : Finset (Sym2 V) :=
  packingEdges B.pages

/-- Unfolding lemma for `Book.support`. -/
theorem Book.support_def (B : Book V) : B.support = packingEdges B.pages := by rfl

/-- Membership characterization for `Book.support`. -/
@[simp]
theorem Book.mem_support_iff {B : Book V} {e : Sym2 V} :
    e ∈ B.support ↔ ∃ t ∈ B.pages, e ∈ triEdges t := by
  simp [Book.support_def]

/-- The spine of a valid book lies in its support and in `G.edgeSet`. -/
theorem Book.spine_mem_support {G : SimpleGraph V} {B : Book V} (hB : B.IsValid G) :
    B.spine ∈ B.support := by
  obtain ⟨t, ht⟩ := hB.1
  exact Book.mem_support_iff.mpr ⟨t, ht, (hB.2 t ht).2⟩

/-- The spine of a valid book is an edge of `G`. -/
theorem Book.spine_mem_edgeSet {G : SimpleGraph V} {B : Book V} (hB : B.IsValid G) :
    B.spine ∈ G.edgeSet := by
  obtain ⟨t, ht⟩ := hB.1
  exact mem_edgeSet_of_mem_triEdges (hB.2 t ht).1 (hB.2 t ht).2

/-- The core edge set `C(ℬ)` of Lemma 2.2: all edges of one-page books and the spines of
multi-page books. -/
def bookCore (ℬ : Finset (Book V)) : Finset (Sym2 V) :=
  ℬ.biUnion fun B => if #B.pages = 1 then B.support else {B.spine}

/-- Unfolding lemma for `bookCore`. -/
theorem bookCore_def (ℬ : Finset (Book V)) :
    bookCore ℬ = ℬ.biUnion fun B => if #B.pages = 1 then B.support else {B.spine} := by rfl

/-- Every spine of a book in `ℬ` lies in `bookCore ℬ` (provided the book is valid). -/
theorem spine_mem_bookCore {G : SimpleGraph V} {ℬ : Finset (Book V)} {B : Book V}
    (hBℬ : B ∈ ℬ) (hB : B.IsValid G) : B.spine ∈ bookCore ℬ := by
  rw [bookCore_def, Finset.mem_biUnion]
  refine ⟨B, hBℬ, ?_⟩
  split_ifs
  · exact B.spine_mem_support hB
  · exact mem_singleton_self B.spine

/-- Every edge of a 1-page book in `ℬ` lies in `bookCore ℬ`. -/
theorem mem_bookCore_of_card_one {ℬ : Finset (Book V)} {B : Book V}
    (hBℬ : B ∈ ℬ) (h1 : #B.pages = 1) {e : Sym2 V} (he : e ∈ B.support) : e ∈ bookCore ℬ := by
  rw [bookCore_def, Finset.mem_biUnion]
  exact ⟨B, hBℬ, by simp [h1, he]⟩

/-- Every edge in `bookCore ℬ` lies in `G.edgeSet` when all books in `ℬ` are valid. -/
theorem mem_edgeSet_of_mem_bookCore {G : SimpleGraph V} {ℬ : Finset (Book V)}
    (hvalid : ∀ B ∈ ℬ, B.IsValid G) {e : Sym2 V} (he : e ∈ bookCore ℬ) : e ∈ G.edgeSet := by
  rw [bookCore_def, Finset.mem_biUnion] at he
  obtain ⟨B, hBℬ, heB⟩ := he
  split_ifs at heB
  · exact mem_edgeSet_of_mem_packingEdges (fun t ht => (hvalid B hBℬ).2 t ht |>.1) heB
  · rw [mem_singleton.mp heB]
    exact Book.spine_mem_edgeSet (hvalid B hBℬ)

/-- A two-page book `B` with spine `s(u, v)` and pages `{u, v, x}`, `{u, v, y}` has opposite
edge `s(x, y)`. This predicate says `e` is the opposite edge of `B` in `G`. -/
def Book.IsOppositeEdge (G : SimpleGraph V) (B : Book V) (e : Sym2 V) : Prop :=
  #B.pages = 2 ∧ e ∈ G.edgeSet ∧
    ∃ u v x y : V, B.spine = s(u, v) ∧ e = s(x, y) ∧
      B.pages = {{u, v, x}, {u, v, y}}

/-- Unfolding lemma for `Book.IsOppositeEdge`. -/
theorem Book.isOppositeEdge_def {G : SimpleGraph V} {B : Book V} {e : Sym2 V} :
    B.IsOppositeEdge G e ↔
      #B.pages = 2 ∧ e ∈ G.edgeSet ∧
        ∃ u v x y : V, B.spine = s(u, v) ∧ e = s(x, y) ∧
          B.pages = {{u, v, x}, {u, v, y}} := Iff.rfl

/-- A two-page book has at most one opposite edge. -/
theorem Book.isOppositeEdge_unique {G : SimpleGraph V} {B : Book V} {e₁ e₂ : Sym2 V}
    (hB : B.IsValid G) (h1 : B.IsOppositeEdge G e₁) (h2 : B.IsOppositeEdge G e₂) :
    e₁ = e₂ := by
  obtain ⟨_, _, u₁, v₁, x₁, y₁, hsp₁, rfl, hpg₁⟩ := h1
  obtain ⟨_, _, u₂, v₂, x₂, y₂, hsp₂, rfl, hpg₂⟩ := h2
  have hsp : s(u₁, v₁) = s(u₂, v₂) := hsp₁.symm.trans hsp₂
  have hx₁_mem : ({u₁, v₁, x₁} : Finset V) ∈ B.pages := hpg₁ ▸ by simp
  have hy₁_mem : ({u₁, v₁, y₁} : Finset V) ∈ B.pages := hpg₁ ▸ by simp
  have hx₁_cl := (hB.2 _ hx₁_mem).1
  have hy₁_cl := (hB.2 _ hy₁_mem).1
  have hx₁_ne_u₁ : x₁ ≠ u₁ := by
    intro h; subst h
    have hc := hx₁_cl.card_eq
    have : #({x₁, v₁, x₁} : Finset V) ≤ 2 := by
      have : ({x₁, v₁, x₁} : Finset V) = {x₁, v₁} := by ext z; simp [or_comm]
      rw [this]; exact card_le_two
    omega
  have hx₁_ne_v₁ : x₁ ≠ v₁ := by
    intro h; subst h
    have hc := hx₁_cl.card_eq
    have : #({u₁, x₁, x₁} : Finset V) ≤ 2 := by
      have : ({u₁, x₁, x₁} : Finset V) = {u₁, x₁} := by ext z; simp
      rw [this]; exact card_le_two
    omega
  have hy₁_ne_u₁ : y₁ ≠ u₁ := by
    intro h; subst h
    have hc := hy₁_cl.card_eq
    have : #({y₁, v₁, y₁} : Finset V) ≤ 2 := by
      have : ({y₁, v₁, y₁} : Finset V) = {y₁, v₁} := by ext z; simp [or_comm]
      rw [this]; exact card_le_two
    omega
  have hy₁_ne_v₁ : y₁ ≠ v₁ := by
    intro h; subst h
    have hc := hy₁_cl.card_eq
    have : #({u₁, y₁, y₁} : Finset V) ≤ 2 := by
      have : ({u₁, y₁, y₁} : Finset V) = {u₁, y₁} := by ext z; simp
      rw [this]; exact card_le_two
    omega
  have hpg_eq : ({{u₁, v₁, x₁}, {u₁, v₁, y₁}} : Finset (Finset V)) =
      {{u₁, v₁, x₂}, {u₁, v₁, y₂}} := by
    rw [← hpg₁, hpg₂]
    rcases Sym2.eq_iff.mp hsp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · have h1' : ({v₁, u₁, x₂} : Finset V) = {u₁, v₁, x₂} := by ext z; simp; tauto
      have h2' : ({v₁, u₁, y₂} : Finset V) = {u₁, v₁, y₂} := by ext z; simp; tauto
      rw [h1', h2']
  have hx₁_in : ({u₁, v₁, x₁} : Finset V) = {u₁, v₁, x₂} ∨
      ({u₁, v₁, x₁} : Finset V) = {u₁, v₁, y₂} := by
    have : ({u₁, v₁, x₁} : Finset V) ∈ ({{u₁, v₁, x₂}, {u₁, v₁, y₂}} : Finset (Finset V)) :=
      hpg_eq ▸ by simp
    simpa using this
  have hy₁_in : ({u₁, v₁, y₁} : Finset V) = {u₁, v₁, x₂} ∨
      ({u₁, v₁, y₁} : Finset V) = {u₁, v₁, y₂} := by
    have : ({u₁, v₁, y₁} : Finset V) ∈ ({{u₁, v₁, x₂}, {u₁, v₁, y₂}} : Finset (Finset V)) :=
      hpg_eq ▸ by simp
    simpa using this
  have hx₁_ne_y₁ : x₁ ≠ y₁ := by
    intro h; subst h
    have : #B.pages = 1 := by rw [hpg₁]; simp
    omega
  rcases hx₁_in with hx | hx <;> rcases hy₁_in with hy | hy
  · have h1' := third_vertex_eq hx₁_ne_u₁ hx₁_ne_v₁ hx
    have h2' := third_vertex_eq hy₁_ne_u₁ hy₁_ne_v₁ hy
    exact absurd (h1'.trans h2'.symm) hx₁_ne_y₁
  · have h1' := third_vertex_eq hx₁_ne_u₁ hx₁_ne_v₁ hx
    have h2' := third_vertex_eq hy₁_ne_u₁ hy₁_ne_v₁ hy
    rw [h1', h2']
  · have h1' := third_vertex_eq hx₁_ne_u₁ hx₁_ne_v₁ hx
    have h2' := third_vertex_eq hy₁_ne_u₁ hy₁_ne_v₁ hy
    rw [h1', h2', Sym2.eq_swap]
  · have h1' := third_vertex_eq hx₁_ne_u₁ hx₁_ne_v₁ hx
    have h2' := third_vertex_eq hy₁_ne_u₁ hy₁_ne_v₁ hy
    exact absurd (h1'.trans h2'.symm) hx₁_ne_y₁

end Books

end Papers.arxiv_2609_13831
