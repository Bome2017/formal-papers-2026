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

public import Papers.arxiv_2604_18769.StemDecomposition

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Admissible Reconstruction Data and the Quotient Graph

Section 7.4 (first part) of Marc Troyanov, *The Isoperimetric Problem in Regular Trees*
(`arXiv:2604.18769`, `RegularTrees.tex:1752-1875`), proved under standard Lean axioms on canonical
`SimpleGraph` carriers.

## Main declarations

- **Admissible reconstruction data**: `ReconstructionDatum`,
  `ReconstructionDatum.deg_le_ncard_innerBoundary`, `ReconstructionDatum.attach_image_isIndepSet`,
  `ReconstructionDatum.coreSet`, `ReconstructionDatum.coreSet_isDomain`,
  `ReconstructionDatum.attach_unique_neighbor_in_core`.
- **Quotient graph construction**:
  `ReconstructionDatum.ReconDisjointVertex`, `ReconstructionDatum.reconDisjointGraph`,
  `ReconstructionDatum.reconSetoid`, `ReconstructionDatum.ReconVertex`,
  `ReconstructionDatum.reconProj`, `ReconstructionDatum.reconGraph`,
  `ReconstructionDatum.reconRedSet`, `ReconstructionDatum.reconBranch`,
  `ReconstructionDatum.reconVertexEquiv`, `ReconstructionDatum.reconStemProj`.
- **Structure of `G = X / ~`**:
  `ReconstructionDatum.finite_reconVertex`, `ReconstructionDatum.reconProj_inj_red`,
  `ReconstructionDatum.reconProj_inj_core`, `ReconstructionDatum.reconVertex_partition`,
  `ReconstructionDatum.reconStemProj_reconProj_red`,
  `ReconstructionDatum.reconStemProj_of_mem_branch`,
  `ReconstructionDatum.reconStemProj_surjective`,
  `ReconstructionDatum.reconStemProj_adj_or_eq`, `ReconstructionDatum.reconBranch_isConnected`,
  `ReconstructionDatum.reconBranchCompEquiv`,
  `ReconstructionDatum.reconBranch_eq_connectedComponents`,
  `ReconstructionDatum.reconGraph_adj_red_red`, `ReconstructionDatum.reconGraph_adj_red_branch`,
  `ReconstructionDatum.reconGraph_adj_branch_branch`, `ReconstructionDatum.reconGraph_degree_red`,
  `ReconstructionDatum.reconGraph_degree_branch`, `ReconstructionDatum.reconGraph_degree_le`,
  `ReconstructionDatum.reconGraph_connected`, `ReconstructionDatum.reconGraph_isTree`.

## Source correspondence

Corresponds to Section 7.4 (`RegularTrees.tex:1752-1875`):
- Definition (`\label{def.ARD}`, `RegularTrees.tex:1765-1788`): `ReconstructionDatum` (with the
  repaired two-vertex admissibility condition for `|F_b| = 2`).
- Quotient graph construction and projection `\label{def.mappi}` (`RegularTrees.tex:1800-1816`):
  `ReconDisjointVertex`, `reconDisjointGraph`, `reconSetoid`, `ReconVertex`, `reconProj`,
  `reconGraph`, `coreSet`, `reconRedSet`, `reconBranch`, `reconStemProj`, `reconVertexEquiv`.
- Lemma (`\label{lem:G-is-tree}`, `RegularTrees.tex:1818-1874`): `finite_reconVertex`,
  `reconProj_inj_red`, `reconProj_inj_core`, `reconVertex_partition`,
  `reconStemProj_reconProj_red`, `reconStemProj_of_mem_branch`, `reconStemProj_surjective`,
  `reconStemProj_adj_or_eq`, `reconBranch_isConnected`, `reconBranchCompEquiv`,
  `reconBranch_eq_connectedComponents`, `reconGraph_degree_red`, `reconGraph_degree_branch`,
  `reconGraph_degree_le`, `reconGraph_connected`, `reconGraph_isTree`.

## Formalization Notes

Two minor discrepancies in Section 7.4 of `arXiv:2604.18769` are handled cleanly here:
1. In Definition `\label{def.ARD}` (`RegularTrees.tex:1765-1788`), when a full component `F_b` has
   cardinality `2` (a single edge, so `|∂ F_b| = 2`), the literal admissibility inequality
   `deg_{G*}(b) ≤ |∂ F_b|` permits `deg_{G*}(b) = 2`, which makes `F_b' = ∅` and breaks
   Lemma `\label{lem:G-is-tree}` (b)–(d). The field `two_vertex_deg_le_one` enforces the sharp
   repaired condition `|F_b| = 2 → deg_{G*}(b) ≤ 1`.
2. In the proof of Lemma `\label{lem:G-is-tree}` (`RegularTrees.tex:1851`), the text asserts that
   the red subgraph `R` of `G*` is connected; in general `G*[R]` can be disconnected. Here
   `reconGraph_connected` is proved unconditionally by lifting arbitrary walks in the tree `G*`.
-/

public section

namespace Papers.arxiv_2604_18769

open SimpleGraph

/-! ### 1. Admissible Reconstruction Data -/

/-- An **admissible reconstruction datum** `(G*, (F_b), (g_b))` (`\label{def.ARD}`,
`RegularTrees.tex:1765-1788`), equipped with the repaired admissibility condition
`two_vertex_deg_le_one` ensuring that every two-vertex full component has nonempty core `F_b'`. -/
structure ReconstructionDatum {W V : Type*} (Gstar : SimpleGraph W) (R B : Set W)
    (T : SimpleGraph V) (d : ℕ) where
  /-- The underlying abstract stem diagram `G*` with red/blue partition `(R, B)`. -/
  isStemDiagram : IsStemDiagram Gstar R B
  /-- Every red vertex has degree at most `d - 1` in `G*` (lower bound `≥ 2` is automatic). -/
  red_degree_le : ∀ x ∈ R, (Gstar.neighborSet x).ncard ≤ d - 1
  /-- The full domain `F_b ⊆ V` assigned to each blue vertex `b ∈ B`. -/
  fullComp : B → Set V
  /-- Each `F_b` is a full domain in `T`. -/
  isFullDomain : ∀ b : B, IsFullDomain T (fullComp b)
  /-- The gluing map `g_b : N_{G*}(b) → ∂ F_b` for each blue vertex `b ∈ B`. -/
  attach : ∀ b : B, Gstar.neighborSet b.1 → T.innerBoundary (fullComp b)
  /-- Each gluing map `g_b` is injective. -/
  attach_injective : ∀ b : B, Function.Injective (attach b)
  /-- Repaired admissibility for two-vertex components: if `|F_b| = 2`, then `deg_{G*}(b) ≤ 1`. -/
  two_vertex_deg_le_one : ∀ b : B, (fullComp b).ncard = 2 → (Gstar.neighborSet b.1).ncard ≤ 1

namespace ReconstructionDatum

variable {W V : Type*} {Gstar : SimpleGraph W} {R B : Set W} {T : SimpleGraph V} {d : ℕ}

/-- Every neighbor of a blue vertex in `G*` is a red vertex. -/
theorem mem_red_of_adj_blue (D : ReconstructionDatum Gstar R B T d) {b : B} {x : W}
    (h : Gstar.Adj b.1 x) : x ∈ R :=
  (D.isStemDiagram.mem_red_or_mem_blue x).resolve_right fun hxB ↦
    D.isStemDiagram.isIndepSet_blue b.2 hxB (Gstar.ne_of_adj h) h

/-- Injectivity of `attach b` yields the admissibility inequality `deg_{G*}(b) ≤ |∂ F_b|`. -/
theorem deg_le_ncard_innerBoundary (D : ReconstructionDatum Gstar R B T d) (b : B) :
    (Gstar.neighborSet b.1).ncard ≤ (T.innerBoundary (D.fullComp b)).ncard := by
  classical
  have _ : Finite W := D.isStemDiagram.finite
  let _ : Fintype (Gstar.neighborSet b.1) := Fintype.ofFinite _
  have _ : Finite (T.innerBoundary (D.fullComp b)) :=
    (T.finite_innerBoundary_of_finite (D.isFullDomain b).isDomain.finite).to_subtype
  let _ : Fintype (T.innerBoundary (D.fullComp b)) := Fintype.ofFinite _
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective (D.attach b) (D.attach_injective b)

private theorem eq_of_adj_of_degIn_eq_one {S : Set V} (hS : S.Finite) {x y z : V}
    (hy : y ∈ S) (hxy : T.Adj x y) (hdx : degIn T S x = 1) (hz : z ∈ S) (hxz : T.Adj x z) :
    z = y := by
  by_contra hzy
  have hsub : ({y, z} : Set V) ⊆ T.neighborSet x ∩ S := by
    rintro u (rfl | rfl)
    · exact ⟨hxy, hy⟩
    · exact ⟨hxz, hz⟩
  have hle := Set.ncard_le_ncard hsub (hS.inter_of_right _)
  rw [Set.ncard_pair (Ne.symm hzy)] at hle
  rw [degIn_def] at hdx
  omega

private theorem walk_internal_two_le_degIn {S : Set V} (hS : S.Finite)
    {a c : S} (p : (T.induce S).Walk a c) (hp : p.IsPath)
    {w : S} (hw : w ∈ p.support) (hwa : w ≠ a) (hwc : w ≠ c) :
    2 ≤ degIn T S w.1 := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hw
    exact absurd hw hwa
  | @cons a e c hadj q ih =>
    have hq : q.IsPath := hp.of_cons
    have ha_nmem : a ∉ q.support := ((Walk.cons_isPath_iff hadj q).mp hp).2
    simp only [Walk.support_cons, List.mem_cons] at hw
    have hwq : w ∈ q.support := hw.resolve_left hwa
    by_cases hwe : w = e
    · subst hwe
      cases q with
      | nil => exact absurd rfl hwc
      | @cons _ f _ hadj' r =>
        have hf_mem : f ∈ (Walk.cons hadj' r).support :=
          List.mem_cons_of_mem _ (Walk.start_mem_support r)
        have haf : a.1 ≠ f.1 := fun h ↦ ha_nmem (Subtype.ext h ▸ hf_mem)
        have hsub : ({a.1, f.1} : Set V) ⊆ T.neighborSet w.1 ∩ S := by
          rintro z (rfl | rfl)
          · exact ⟨hadj.symm, a.2⟩
          · exact ⟨hadj', f.2⟩
        have hle := Set.ncard_le_ncard hsub (hS.inter_of_right _)
        rw [Set.ncard_pair haf] at hle
        rw [degIn_def]
        exact hle
    · exact ih hq hwq hwe hwc

variable (D : ReconstructionDatum Gstar R B T d)

/-- Every attached boundary vertex `g_b(u)` has internal degree `1` in `F_b`. -/
theorem degIn_fullComp_attach (b : B) (u : Gstar.neighborSet b.1) :
    degIn T (D.fullComp b) (D.attach b u).1 = 1 := by
  have hL : (D.attach b u).1 ∈ leafBoundary T (D.fullComp b) :=
    (D.isFullDomain b).innerBoundary_eq_leafBoundary ▸ (D.attach b u).2
  exact (mem_leafBoundary_iff.mp hL).2

/-- For each `b : B`, the image `g_b(N_{G*}(b))` is an independent set in `T`. -/
theorem attach_image_isIndepSet (b : B) :
    T.IsIndepSet (Set.range (fun u ↦ (D.attach b u).1)) := by
  have _ : Finite W := D.isStemDiagram.finite
  rintro x ⟨u₁, rfl⟩ y ⟨u₂, rfl⟩ hne hadj
  have hF := D.isFullDomain b
  have h2 : 2 ≤ (D.fullComp b).ncard := hF.two_le_ncard
  by_cases hcard2 : (D.fullComp b).ncard = 2
  · have hdeg1 : (Gstar.neighborSet b.1).ncard ≤ 1 := D.two_vertex_deg_le_one b hcard2
    rw [← Nat.card_coe_set_eq] at hdeg1
    have hss : Subsingleton (Gstar.neighborSet b.1) :=
      Finite.card_le_one_iff_subsingleton.mp hdeg1
    exact hne (congrArg (fun u ↦ (D.attach b u).1) (Subsingleton.elim u₁ u₂))
  · have hxF : (D.attach b u₁).1 ∈ D.fullComp b := T.innerBoundary_subset _ (D.attach b u₁).2
    have hyF : (D.attach b u₂).1 ∈ D.fullComp b := T.innerBoundary_subset _ (D.attach b u₂).2
    have hex : ∃ z ∈ D.fullComp b, z ≠ (D.attach b u₁).1 ∧ z ≠ (D.attach b u₂).1 := by
      by_contra hall
      push Not at hall
      have hsub : D.fullComp b ⊆ {(D.attach b u₁).1, (D.attach b u₂).1} := fun z hz ↦ by
        by_cases hzx : z = (D.attach b u₁).1
        · exact Or.inl hzx
        · exact Or.inr (hall z hz hzx)
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_pair hne] at hle
      omega
    obtain ⟨z, hzF, hzx, hzy⟩ := hex
    obtain ⟨p, hp⟩ := (hF.isDomain.connected ⟨_, hxF⟩ ⟨z, hzF⟩).exists_isPath
    cases p with
    | nil => exact hzx rfl
    | @cons _ w _ hxw q =>
      have hw_eq : w = ⟨_, hyF⟩ := Subtype.ext
        (eq_of_adj_of_degIn_eq_one hF.isDomain.finite hyF hadj
          (D.degIn_fullComp_attach b u₁) w.2 hxw)
      subst hw_eq
      cases q with
      | nil => exact hzy rfl
      | @cons _ w' _ hyw' r =>
        have hw'_eq : w' = ⟨_, hxF⟩ := Subtype.ext
          (eq_of_adj_of_degIn_eq_one hF.isDomain.finite hxF hadj.symm
            (D.degIn_fullComp_attach b u₂) w'.2 hyw')
        subst hw'_eq
        exact (List.nodup_cons.mp hp.support_nodup).1 (by simp)

/-- The core subset `F_b' = F_b \ g_b(N_{G*}(b))` of a full component `F_b`
(`RegularTrees.tex:1809`). -/
def coreSet (b : B) : Set V :=
  D.fullComp b \ Set.range (fun u ↦ (D.attach b u).1)

/-- Definitional expansion of `coreSet`. -/
theorem coreSet_def (b : B) :
    D.coreSet b = D.fullComp b \ Set.range (fun u ↦ (D.attach b u).1) := by
  rfl

@[simp]
theorem mem_coreSet_iff {b : B} {z : V} :
    z ∈ D.coreSet b ↔ z ∈ D.fullComp b ∧ z ∉ Set.range (fun u ↦ (D.attach b u).1) := by
  rfl

theorem coreSet_subset (b : B) : D.coreSet b ⊆ D.fullComp b :=
  Set.sdiff_subset

/-- Any neighbor in `F_b` of an attached leaf `g_b(u)` lies in the core `F_b'`. -/
theorem mem_coreSet_of_adj_attach (b : B) (u : Gstar.neighborSet b.1) {y : V}
    (hyF : y ∈ D.fullComp b) (hxy : T.Adj (D.attach b u).1 y) : y ∈ D.coreSet b :=
  ⟨hyF, fun hy_img ↦
    D.attach_image_isIndepSet b ⟨u, rfl⟩ hy_img (T.ne_of_adj hxy) hxy⟩

/-- Each attached leaf `g_b(u)` has a unique neighbor in `F_b`. -/
theorem attach_unique_neighbor_in_fullComp (b : B) (u : Gstar.neighborSet b.1) :
    ∃! y : V, y ∈ D.fullComp b ∧ T.Adj (D.attach b u).1 y := by
  have hdeg1 : (T.neighborSet (D.attach b u).1 ∩ D.fullComp b).ncard = 1 := by
    rw [← degIn_def]
    exact D.degIn_fullComp_attach b u
  obtain ⟨y, hy⟩ := Set.ncard_eq_one.mp hdeg1
  refine ⟨y, ?_, fun z hz ↦ ?_⟩
  · have hmem : y ∈ T.neighborSet (D.attach b u).1 ∩ D.fullComp b := by rw [hy]; exact rfl
    exact ⟨hmem.2, hmem.1⟩
  · have hmem : z ∈ T.neighborSet (D.attach b u).1 ∩ D.fullComp b := ⟨hz.2, hz.1⟩
    rw [hy] at hmem
    exact hmem

/-- Each attached leaf `g_b(u)` has a unique neighbor in `F_b'`, coinciding with its unique
neighbor in `F_b`. -/
theorem attach_unique_neighbor_in_core (b : B) (u : Gstar.neighborSet b.1) :
    ∃! y : V, y ∈ D.coreSet b ∧ T.Adj (D.attach b u).1 y := by
  obtain ⟨y, ⟨hyF, hxy⟩, huniq⟩ := D.attach_unique_neighbor_in_fullComp b u
  exact ⟨y, ⟨D.mem_coreSet_of_adj_attach b u hyF hxy, hxy⟩,
    fun z ⟨hzC, hxz⟩ ↦ huniq z ⟨D.coreSet_subset b hzC, hxz⟩⟩

/-- Each core subset `F_b' = F_b \ g_b(N_{G*}(b))` is a domain in `T` (in particular, finite,
nonempty, and connected). -/
theorem coreSet_isDomain (b : B) : IsDomain T (D.coreSet b) := by
  have hF := D.isFullDomain b
  rw [isDomain_iff]
  refine ⟨hF.isDomain.finite.subset (D.coreSet_subset b), ?_⟩
  have hne : (D.coreSet b).Nonempty := by
    by_cases hN : (Gstar.neighborSet b.1).Nonempty
    · obtain ⟨x, hx⟩ := hN
      obtain ⟨y, ⟨hyC, _⟩, _⟩ := D.attach_unique_neighbor_in_core b ⟨x, hx⟩
      exact ⟨y, hyC⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hN
      obtain ⟨y, hyF⟩ := hF.isDomain.nonempty
      refine ⟨y, hyF, ?_⟩
      rintro ⟨u, _⟩
      exact (hN ▸ u.2 : u.1 ∈ (∅ : Set W))
  have _ : Nonempty (D.coreSet b) := hne.to_subtype
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨p, hp⟩ := (hF.isDomain.connected ⟨x.1, D.coreSet_subset b x.2⟩
    ⟨y.1, D.coreSet_subset b y.2⟩).exists_isPath
  have hmem : ∀ w ∈ p.support, w.1 ∈ D.coreSet b := by
    intro w hw
    by_cases hwx : w = ⟨x.1, D.coreSet_subset b x.2⟩
    · exact hwx ▸ x.2
    · by_cases hwy : w = ⟨y.1, D.coreSet_subset b y.2⟩
      · exact hwy ▸ y.2
      · have hdeg2 : 2 ≤ degIn T (D.fullComp b) w.1 :=
          walk_internal_two_le_degIn hF.isDomain.finite p hp hw hwx hwy
        refine ⟨w.2, ?_⟩
        rintro ⟨u, hu⟩
        dsimp only at hu
        have hdeg1 := D.degIn_fullComp_attach b u
        rw [hu] at hdeg1
        omega
  have hwalk : ∀ {a c : D.fullComp b} (q : (T.induce (D.fullComp b)).Walk a c),
      (∀ w ∈ q.support, w.1 ∈ D.coreSet b) →
      ∃ ha : a.1 ∈ D.coreSet b, ∃ hc : c.1 ∈ D.coreSet b,
        (T.induce (D.coreSet b)).Reachable ⟨a.1, ha⟩ ⟨c.1, hc⟩ := by
    intro a c q
    induction q with
    | @nil a =>
      intro hq
      have ha : a.1 ∈ D.coreSet b := hq a (Walk.start_mem_support _)
      exact ⟨ha, ha, Reachable.refl _⟩
    | @cons a₁ a₂ c hadj q ih =>
      intro hq
      have ha₁ : a₁.1 ∈ D.coreSet b := hq a₁ (by simp)
      obtain ⟨ha₂, hc, hr⟩ := ih fun w hw ↦ hq w (by simp [hw])
      exact ⟨ha₁, hc, (show (T.induce (D.coreSet b)).Adj ⟨a₁.1, ha₁⟩ ⟨a₂.1, ha₂⟩ from
        hadj).reachable.trans hr⟩
  exact (hwalk p hmem).2.2

/-- Cardinality relation `|F_b'| + |N_{G*}(b)| = |F_b|`. -/
theorem ncard_coreSet_add_deg (b : B) :
    (D.coreSet b).ncard + (Gstar.neighborSet b.1).ncard = (D.fullComp b).ncard := by
  have hsub : Set.range (fun u ↦ (D.attach b u).1) ⊆ D.fullComp b := by
    rintro _ ⟨u, rfl⟩
    exact T.innerBoundary_subset _ (D.attach b u).2
  have hinj : Function.Injective (fun u : Gstar.neighborSet b.1 ↦ (D.attach b u).1) :=
    Subtype.val_injective.comp (D.attach_injective b)
  have _ : Finite W := D.isStemDiagram.finite
  have hcard_img : (Set.range (fun u ↦ (D.attach b u).1)).ncard =
      (Gstar.neighborSet b.1).ncard := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
      Nat.card_coe_set_eq]
  rw [coreSet_def, ← hcard_img]
  exact Set.ncard_sdiff_add_ncard_of_subset hsub (D.isFullDomain b).isDomain.finite

/-! ### 2. Construction of `X`, `G = X / ~`, `ω`, `B_b`, and `π` (`RegularTrees.tex:1800-1816`) -/

/-- The disjoint union vertex set `X = R ⊔ ⨆_{b ∈ B} F_b` (`RegularTrees.tex:1803`). -/
abbrev ReconDisjointVertex : Type _ :=
  R ⊕ (Σ b : B, D.fullComp b)

/-- The disjoint union graph on `X = R ⊔ ⨆_{b ∈ B} F_b`: `G*[R]` on `R`, `T[F_b]` on each `F_b`,
and no cross-edges. -/
def reconDisjointGraph : SimpleGraph D.ReconDisjointVertex where
  Adj u v :=
    match u, v with
    | Sum.inl x, Sum.inl y => Gstar.Adj x.1 y.1
    | Sum.inr ⟨b₁, z₁⟩, Sum.inr ⟨b₂, z₂⟩ => b₁ = b₂ ∧ T.Adj z₁.1 z₂.1
    | _, _ => False
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | inl x => exact Gstar.loopless.irrefl x.1 h
    | inr p => exact T.loopless.irrefl p.2.1 h.2⟩

/-- Definitional expansion of adjacency in `reconDisjointGraph`. -/
theorem reconDisjointGraph_adj_def (u v : D.ReconDisjointVertex) :
    D.reconDisjointGraph.Adj u v =
      match u, v with
      | Sum.inl x, Sum.inl y => Gstar.Adj x.1 y.1
      | Sum.inr ⟨b₁, z₁⟩, Sum.inr ⟨b₂, z₂⟩ => b₁ = b₂ ∧ T.Adj z₁.1 z₂.1
      | _, _ => False := by
  rfl

@[simp]
theorem reconDisjointGraph_adj_inl_inl (x y : R) :
    D.reconDisjointGraph.Adj (Sum.inl x) (Sum.inl y) ↔ Gstar.Adj x.1 y.1 := by
  rfl

@[simp]
theorem reconDisjointGraph_adj_inl_inr (x : R) (p : Σ b : B, D.fullComp b) :
    ¬ D.reconDisjointGraph.Adj (Sum.inl x) (Sum.inr p) := by
  exact not_false

@[simp]
theorem reconDisjointGraph_adj_inr_inl (p : Σ b : B, D.fullComp b) (x : R) :
    ¬ D.reconDisjointGraph.Adj (Sum.inr p) (Sum.inl x) := by
  exact not_false

@[simp]
theorem reconDisjointGraph_adj_inr_inr (b₁ b₂ : B) (z₁ : D.fullComp b₁) (z₂ : D.fullComp b₂) :
    D.reconDisjointGraph.Adj (Sum.inr ⟨b₁, z₁⟩) (Sum.inr ⟨b₂, z₂⟩) ↔
      b₁ = b₂ ∧ T.Adj z₁.1 z₂.1 := by
  rfl

/-- The gluing equivalence relation `~` on `X = R ⊔ ⨆_b F_b` identifying each red vertex
`x ∈ N_{G*}(b)` with `g_b(x) ∈ ∂ F_b` (and transitively identifying `g_{b₁}(x)` with `g_{b₂}(x)`
for blue neighbors `b₁, b₂` of the same `x ∈ R`). -/
def reconSetoid : Setoid D.ReconDisjointVertex where
  r u v :=
    match u, v with
    | Sum.inl x, Sum.inl y => x = y
    | Sum.inl x, Sum.inr ⟨b, z⟩ =>
        ∃ h : Gstar.Adj b.1 x.1, (D.attach b ⟨x.1, h⟩).1 = z.1
    | Sum.inr ⟨b, z⟩, Sum.inl x =>
        ∃ h : Gstar.Adj b.1 x.1, (D.attach b ⟨x.1, h⟩).1 = z.1
    | Sum.inr ⟨b₁, z₁⟩, Sum.inr ⟨b₂, z₂⟩ =>
        (b₁ = b₂ ∧ z₁.1 = z₂.1) ∨
          ∃ (x : W) (h₁ : Gstar.Adj b₁.1 x) (h₂ : Gstar.Adj b₂.1 x),
            (D.attach b₁ ⟨x, h₁⟩).1 = z₁.1 ∧ (D.attach b₂ ⟨x, h₂⟩).1 = z₂.1
  iseqv :=
    ⟨fun u ↦ by cases u <;> [rfl; exact Or.inl ⟨rfl, rfl⟩],
     fun {u v} h ↦ by
      cases u <;> cases v
      · exact h.symm
      · exact h
      · exact h
      · rcases h with ⟨hb, hz⟩ | ⟨x, h₁, h₂, hz₁, hz₂⟩
        · exact Or.inl ⟨hb.symm, hz.symm⟩
        · exact Or.inr ⟨x, h₂, h₁, hz₂, hz₁⟩,
     fun {u v w} h₁ h₂ ↦ by
      cases u with
      | inl x =>
        cases v with
        | inl y => subst h₁; exact h₂
        | inr p =>
          rcases p with ⟨b, z⟩
          rcases h₁ with ⟨hbx, hzx⟩
          cases w with
          | inl y =>
            rcases h₂ with ⟨hby, hzy⟩
            have hinj := D.attach_injective b (Subtype.ext (hzx.trans hzy.symm))
            exact Subtype.ext (congrArg (Subtype.val : Gstar.neighborSet b.1 → W) hinj)
          | inr q =>
            rcases q with ⟨b₂, z₂⟩
            rcases h₂ with ⟨rfl, hz⟩ | ⟨x', _, h₂', hz₁, hz₂⟩
            · exact ⟨hbx, hzx.trans hz⟩
            · have hx_eq : x.1 = x' := congrArg (Subtype.val : Gstar.neighborSet b.1 → W)
                (D.attach_injective b (Subtype.ext (hzx.trans hz₁.symm)))
              subst hx_eq; exact ⟨h₂', hz₂⟩
      | inr p =>
        rcases p with ⟨b₁, z₁⟩
        cases v with
        | inl x =>
          rcases h₁ with ⟨hb₁x, hz₁x⟩
          cases w with
          | inl y => subst h₂; exact ⟨hb₁x, hz₁x⟩
          | inr q =>
            rcases q with ⟨b₂, z₂⟩
            rcases h₂ with ⟨hb₂x, hz₂x⟩
            exact Or.inr ⟨x.1, hb₁x, hb₂x, hz₁x, hz₂x⟩
        | inr q =>
          rcases q with ⟨b₂, z₂⟩
          cases w with
          | inl y =>
            rcases h₂ with ⟨hb₂y, hz₂y⟩
            rcases h₁ with ⟨rfl, hz⟩ | ⟨x', h₁', _, hz₁, hz₂⟩
            · exact ⟨hb₂y, hz₂y.trans hz.symm⟩
            · have hx_eq : x' = y.1 := congrArg (Subtype.val : Gstar.neighborSet b₂.1 → W)
                (D.attach_injective b₂ (Subtype.ext (hz₂.trans hz₂y.symm)))
              subst hx_eq; exact ⟨h₁', hz₁⟩
          | inr r =>
            rcases r with ⟨b₃, z₃⟩
            rcases h₁ with ⟨rfl, hz₁₂⟩ | ⟨x₁, ha₁, ha₂, hz₁, hz₂⟩
            · rcases h₂ with ⟨rfl, hz₂₃⟩ | ⟨x₂, hb₂, hb₃, hz₂', hz₃⟩
              · exact Or.inl ⟨rfl, hz₁₂.trans hz₂₃⟩
              · exact Or.inr ⟨x₂, hb₂, hb₃, hz₂'.trans hz₁₂.symm, hz₃⟩
            · rcases h₂ with ⟨rfl, hz₂₃⟩ | ⟨x₂, _, hb₃, hz₂', hz₃⟩
              · exact Or.inr ⟨x₁, ha₁, ha₂, hz₁, hz₂.trans hz₂₃⟩
              · have hx_eq : x₁ = x₂ := congrArg (Subtype.val : Gstar.neighborSet b₂.1 → W)
                  (D.attach_injective b₂ (Subtype.ext (hz₂.trans hz₂'.symm)))
                subst hx_eq; exact Or.inr ⟨x₁, ha₁, hb₃, hz₁, hz₃⟩⟩

@[simp]
theorem reconSetoid_rel_inl_inl (x y : R) :
    D.reconSetoid.r (Sum.inl x) (Sum.inl y) ↔ x = y := by
  rfl

@[simp]
theorem reconSetoid_rel_inl_inr (x : R) (b : B) (z : D.fullComp b) :
    D.reconSetoid.r (Sum.inl x) (Sum.inr ⟨b, z⟩) ↔
      ∃ h : Gstar.Adj b.1 x.1, (D.attach b ⟨x.1, h⟩).1 = z.1 := by
  rfl

@[simp]
theorem reconSetoid_rel_inr_inl (b : B) (z : D.fullComp b) (x : R) :
    D.reconSetoid.r (Sum.inr ⟨b, z⟩) (Sum.inl x) ↔
      ∃ h : Gstar.Adj b.1 x.1, (D.attach b ⟨x.1, h⟩).1 = z.1 := by
  rfl

@[simp]
theorem reconSetoid_rel_inr_inr (b₁ b₂ : B) (z₁ : D.fullComp b₁) (z₂ : D.fullComp b₂) :
    D.reconSetoid.r (Sum.inr ⟨b₁, z₁⟩) (Sum.inr ⟨b₂, z₂⟩) ↔
      (b₁ = b₂ ∧ z₁.1 = z₂.1) ∨
        ∃ (x : W) (h₁ : Gstar.Adj b₁.1 x) (h₂ : Gstar.Adj b₂.1 x),
          (D.attach b₁ ⟨x, h₁⟩).1 = z₁.1 ∧ (D.attach b₂ ⟨x, h₂⟩).1 = z₂.1 := by
  rfl

/-- The vertex type `V(G) = X / ~` of the reconstructed graph (`RegularTrees.tex:1806`). -/
abbrev ReconVertex : Type _ :=
  Quotient D.reconSetoid

/-- The canonical projection `ω : X → G` (`RegularTrees.tex:1806`). -/
def reconProj : D.ReconDisjointVertex → D.ReconVertex :=
  Quotient.mk D.reconSetoid

/-- Definitional expansion of `reconProj`. -/
theorem reconProj_def : D.reconProj = Quotient.mk D.reconSetoid := by
  rfl

theorem reconProj_surjective : Function.Surjective D.reconProj :=
  Quotient.mk_surjective

theorem reconProj_eq_iff {u v : D.ReconDisjointVertex} :
    D.reconProj u = D.reconProj v ↔ D.reconSetoid.r u v := by
  rw [reconProj_def, Quotient.eq]

/-- A core vertex `z ∈ F_b'` is only equivalent to itself in `X`. -/
theorem reconProj_eq_inr_core_iff {b : B} {z : D.fullComp b} (hz : z.1 ∈ D.coreSet b)
    {u : D.ReconDisjointVertex} :
    D.reconProj u = D.reconProj (Sum.inr ⟨b, z⟩) ↔ u = Sum.inr ⟨b, z⟩ := by
  rw [reconProj_eq_iff]
  constructor
  · intro h
    cases u with
    | inl x =>
      rcases h with ⟨hbx, hzx⟩
      exact absurd ⟨⟨x.1, hbx⟩, hzx⟩ (D.mem_coreSet_iff.mp hz).2
    | inr p =>
      rcases p with ⟨b', z'⟩
      rcases h with ⟨rfl, hz'⟩ | ⟨x, _, hb, _, hzx⟩
      · exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Subtype.ext hz')))
      · exact absurd ⟨⟨x, hb⟩, hzx⟩ (D.mem_coreSet_iff.mp hz).2
  · rintro rfl
    exact D.reconSetoid.iseqv.refl _

/-- The quotient graph `G = X / ~` (`RegularTrees.tex:1806`). -/
def reconGraph : SimpleGraph D.ReconVertex :=
  D.reconDisjointGraph.quotientGraph D.reconSetoid

/-- Definitional expansion of `reconGraph`. -/
theorem reconGraph_def :
    D.reconGraph = D.reconDisjointGraph.quotientGraph D.reconSetoid := by
  rfl

theorem reconGraph_adj_iff {v₁ v₂ : D.ReconVertex} :
    D.reconGraph.Adj v₁ v₂ ↔
      v₁ ≠ v₂ ∧
        ∃ u₁ u₂ : D.ReconDisjointVertex,
          D.reconDisjointGraph.Adj u₁ u₂ ∧ D.reconProj u₁ = v₁ ∧ D.reconProj u₂ = v₂ := by
  rw [reconGraph_def, quotientGraph_adj_iff]
  rfl

/-- The red vertex set `ω(R) ⊆ V(G)` (`RegularTrees.tex:1823`). -/
def reconRedSet : Set D.ReconVertex :=
  {v | ∃ x : R, D.reconProj (Sum.inl x) = v}

/-- Definitional expansion of `reconRedSet`. -/
theorem reconRedSet_def : D.reconRedSet = {v | ∃ x : R, D.reconProj (Sum.inl x) = v} := by
  rfl

@[simp]
theorem mem_reconRedSet_iff {v : D.ReconVertex} :
    v ∈ D.reconRedSet ↔ ∃ x : R, D.reconProj (Sum.inl x) = v := by
  rfl

/-- The branch `B_b = ω(F_b') ⊆ V(G)` associated to a blue vertex `b ∈ B`
(`RegularTrees.tex:1809`). -/
def reconBranch (b : B) : Set D.ReconVertex :=
  {v | ∃ z : D.fullComp b, z.1 ∈ D.coreSet b ∧ D.reconProj (Sum.inr ⟨b, z⟩) = v}

/-- Definitional expansion of `reconBranch`. -/
theorem reconBranch_def (b : B) :
    D.reconBranch b =
      {v | ∃ z : D.fullComp b, z.1 ∈ D.coreSet b ∧ D.reconProj (Sum.inr ⟨b, z⟩) = v} := by
  rfl

@[simp]
theorem mem_reconBranch_iff {b : B} {v : D.ReconVertex} :
    v ∈ D.reconBranch b ↔
      ∃ z : D.fullComp b, z.1 ∈ D.coreSet b ∧ D.reconProj (Sum.inr ⟨b, z⟩) = v := by
  rfl

/-- Each branch `B_b = ω(F_b')` is nonempty. -/
theorem reconBranch_nonempty (b : B) : (D.reconBranch b).Nonempty := by
  obtain ⟨z, hzC⟩ := (D.coreSet_isDomain b).nonempty
  exact ⟨D.reconProj (Sum.inr ⟨b, ⟨z, D.coreSet_subset b hzC⟩⟩),
    ⟨z, D.coreSet_subset b hzC⟩, hzC, rfl⟩

/-- **Lemma (`\label{lem:G-is-tree}` (a), part 1, `RegularTrees.tex:1822`)**:
The projection `ω` is injective on `R`. -/
theorem reconProj_inj_red : Function.Injective (fun x : R ↦ D.reconProj (Sum.inl x)) := by
  intro x y h
  exact (D.reconProj_eq_iff).mp h

/-- **Lemma (`\label{lem:G-is-tree}` (a), part 2, `RegularTrees.tex:1822`)**:
For each `b ∈ B`, the projection `ω` is injective on `F_b'`. -/
theorem reconProj_inj_core (b : B) :
    Function.Injective
      (fun z : D.coreSet b ↦ D.reconProj (Sum.inr ⟨b, ⟨z.1, D.coreSet_subset b z.2⟩⟩)) := by
  intro z₁ z₂ h
  have heq := (D.reconProj_eq_inr_core_iff z₂.2).mp h
  have hsig : (⟨b, ⟨z₁.1, D.coreSet_subset b z₁.2⟩⟩ : Σ b : B, D.fullComp b) =
      ⟨b, ⟨z₂.1, D.coreSet_subset b z₂.2⟩⟩ := Sum.inr.inj heq
  have hval : (⟨z₁.1, D.coreSet_subset b z₁.2⟩ : D.fullComp b) =
      ⟨z₂.1, D.coreSet_subset b z₂.2⟩ := eq_of_heq (Sigma.mk.inj hsig).2
  exact Subtype.ext (congrArg (Subtype.val : D.fullComp b → V) hval)

/-- Canonical partition equivalence `V(G) ≃ R ⊕ (Σ b : B, F_b')`. -/
noncomputable def reconVertexEquiv : D.ReconVertex ≃ R ⊕ (Σ b : B, D.coreSet b) :=
  (Equiv.ofBijective
    (Sum.elim (fun x : R ↦ D.reconProj (Sum.inl x))
      (fun p : Σ b : B, D.coreSet b ↦
        D.reconProj (Sum.inr ⟨p.1, ⟨p.2.1, D.coreSet_subset p.1 p.2.2⟩⟩))) <| by
    constructor
    · intro a b hab
      cases a with
      | inl x =>
        cases b with
        | inl y => exact congrArg Sum.inl (D.reconProj_inj_red hab)
        | inr q => exact nomatch ((D.reconProj_eq_inr_core_iff q.2.2).mp hab)
      | inr p =>
        cases b with
        | inl y => exact nomatch ((D.reconProj_eq_inr_core_iff p.2.2).mp hab.symm)
        | inr q =>
          have h := (D.reconProj_eq_inr_core_iff q.2.2).mp hab
          rcases p with ⟨b₁, z₁⟩
          rcases q with ⟨b₂, z₂⟩
          have hsig : (⟨b₁, ⟨z₁.1, D.coreSet_subset b₁ z₁.2⟩⟩ : Σ b : B, D.fullComp b) =
              ⟨b₂, ⟨z₂.1, D.coreSet_subset b₂ z₂.2⟩⟩ := Sum.inr.inj h
          have hb : b₁ = b₂ := (Sigma.mk.inj hsig).1
          subst hb
          have hval : (⟨z₁.1, D.coreSet_subset b₁ z₁.2⟩ : D.fullComp b₁) =
              ⟨z₂.1, D.coreSet_subset b₁ z₂.2⟩ := eq_of_heq (Sigma.mk.inj hsig).2
          have hz : z₁ = z₂ := Subtype.ext (congrArg (Subtype.val : D.fullComp b₁ → V) hval)
          subst hz
          rfl
    · intro v
      obtain ⟨u, rfl⟩ := D.reconProj_surjective v
      cases u with
      | inl x => exact ⟨Sum.inl x, rfl⟩
      | inr p =>
        rcases p with ⟨b, z⟩
        by_cases hz : z.1 ∈ Set.range (fun w ↦ (D.attach b w).1)
        · rcases hz with ⟨⟨x, hbx⟩, hzx⟩
          exact ⟨Sum.inl ⟨x, D.mem_red_of_adj_blue hbx⟩, D.reconProj_eq_iff.mpr ⟨hbx, hzx⟩⟩
        · exact ⟨Sum.inr ⟨b, ⟨z.1, z.2, hz⟩⟩, rfl⟩).symm

@[simp]
theorem reconVertexEquiv_symm_inl (x : R) :
    D.reconVertexEquiv.symm (Sum.inl x) = D.reconProj (Sum.inl x) := by
  rfl

@[simp]
theorem reconVertexEquiv_symm_inr (b : B) (z : D.coreSet b) :
    D.reconVertexEquiv.symm (Sum.inr ⟨b, z⟩) =
      D.reconProj (Sum.inr ⟨b, ⟨z.1, D.coreSet_subset b z.2⟩⟩) := by
  rfl

@[simp]
theorem reconVertexEquiv_red (x : R) :
    D.reconVertexEquiv (D.reconProj (Sum.inl x)) = Sum.inl x := by
  rw [← D.reconVertexEquiv_symm_inl x, Equiv.apply_symm_apply]

@[simp]
theorem reconVertexEquiv_core (b : B) (z : D.coreSet b) :
    D.reconVertexEquiv (D.reconProj (Sum.inr ⟨b, ⟨z.1, D.coreSet_subset b z.2⟩⟩)) =
      Sum.inr ⟨b, z⟩ := by
  rw [← D.reconVertexEquiv_symm_inr b z, Equiv.apply_symm_apply]

/-- Every vertex of `G = X / ~` is either `ω(x)` for some `x ∈ R` or `ω(z)` for some `b ∈ B`
and `z ∈ F_b'`. -/
theorem eq_reconProj_inl_or_inr (v : D.ReconVertex) :
    (∃ x : R, v = D.reconProj (Sum.inl x)) ∨
      ∃ (b : B) (z : D.coreSet b),
        v = D.reconProj (Sum.inr ⟨b, ⟨z.1, D.coreSet_subset b z.2⟩⟩) := by
  cases hv : D.reconVertexEquiv v with
  | inl x =>
    exact Or.inl ⟨x, by simpa using congrArg D.reconVertexEquiv.symm hv⟩
  | inr p =>
    rcases p with ⟨b, z⟩
    exact Or.inr ⟨b, z, by simpa using congrArg D.reconVertexEquiv.symm hv⟩

/-- The projection map `π : G → G*` (`\label{def.mappi}`, `RegularTrees.tex:1812-1815`), sending
`ω(x) ↦ x` for `x ∈ R` and collapsing each branch `B_b` to `b`. -/
noncomputable def reconStemProj : D.ReconVertex → W :=
  fun v ↦
    match D.reconVertexEquiv v with
    | Sum.inl x => x.1
    | Sum.inr ⟨b, _⟩ => b.1

/-- Definitional expansion of `reconStemProj`. -/
theorem reconStemProj_def :
    D.reconStemProj = fun v ↦
      match D.reconVertexEquiv v with
      | Sum.inl x => x.1
      | Sum.inr ⟨b, _⟩ => b.1 := by
  rfl

/-! ### 3. Properties of `G = X / ~` -/

/-- The vertex set of `G = X / ~` is finite. -/
theorem finite_reconVertex : Finite D.ReconVertex := by
  have _ : Finite R := D.isStemDiagram.finite_red.to_subtype
  have _ : Finite B := D.isStemDiagram.finite_blue.to_subtype
  have _ : ∀ b : B, Finite (D.coreSet b) := fun b ↦ (D.coreSet_isDomain b).finite.to_subtype
  exact Finite.of_equiv _ D.reconVertexEquiv.symm

/-- **Lemma (`\label{lem:G-is-tree}` (b), `RegularTrees.tex:1823`)**:
`V(G) = ω(R) ⊔ ⨆_{b ∈ B} B_b`. -/
theorem reconVertex_partition :
    D.reconRedSet ∪ (⋃ b : B, D.reconBranch b) = Set.univ ∧
      (∀ b : B, Disjoint D.reconRedSet (D.reconBranch b)) ∧
      Pairwise fun b₁ b₂ : B ↦ Disjoint (D.reconBranch b₁) (D.reconBranch b₂) := by
  refine ⟨?_, ?_, ?_⟩
  · ext v
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_univ, iff_true,
      mem_reconRedSet_iff, mem_reconBranch_iff]
    rcases D.eq_reconProj_inl_or_inr v with ⟨x, rfl⟩ | ⟨b, z, rfl⟩
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨b, ⟨z.1, D.coreSet_subset b z.2⟩, z.2, rfl⟩
  · intro b
    rw [Set.disjoint_left]
    rintro v ⟨x, rfl⟩ ⟨z, hzC, hz⟩
    exact nomatch ((D.reconProj_eq_inr_core_iff hzC).mp hz.symm)
  · intro b₁ b₂ hne
    rw [Set.disjoint_left]
    rintro v ⟨z₁, _, rfl⟩ ⟨z₂, hz₂, h⟩
    have hsig : (⟨b₁, z₁⟩ : Σ b : B, D.fullComp b) = ⟨b₂, z₂⟩ :=
      Sum.inr.inj ((D.reconProj_eq_inr_core_iff hz₂).mp h.symm)
    exact hne (Sigma.mk.inj hsig).1

/-- **Lemma (`\label{lem:G-is-tree}` (c), part 1, `RegularTrees.tex:1824`)**:
`π(ω(x)) = x` for every `x ∈ R`. -/
@[simp]
theorem reconStemProj_reconProj_red (x : R) :
    D.reconStemProj (D.reconProj (Sum.inl x)) = x.1 := by
  rw [reconStemProj_def]
  dsimp only
  rw [D.reconVertexEquiv_red x]

@[simp]
theorem reconStemProj_reconProj_core (b : B) (z : D.coreSet b) :
    D.reconStemProj (D.reconProj (Sum.inr ⟨b, ⟨z.1, D.coreSet_subset b z.2⟩⟩)) = b.1 := by
  rw [reconStemProj_def]
  dsimp only
  rw [D.reconVertexEquiv_core b z]

/-- **Lemma (`\label{lem:G-is-tree}` (c), part 2, `RegularTrees.tex:1824`)**:
`π` collapses every branch `B_b` to `b`. -/
theorem reconStemProj_of_mem_branch {b : B} {v : D.ReconVertex} (hv : v ∈ D.reconBranch b) :
    D.reconStemProj v = b.1 := by
  rcases hv with ⟨z, hzC, rfl⟩
  exact D.reconStemProj_reconProj_core b ⟨z.1, hzC⟩

/-- The projection `π : G → G*` is surjective. -/
theorem reconStemProj_surjective : Function.Surjective D.reconStemProj := by
  intro w
  rcases D.isStemDiagram.mem_red_or_mem_blue w with hwR | hwB
  · exact ⟨D.reconProj (Sum.inl ⟨w, hwR⟩), D.reconStemProj_reconProj_red ⟨w, hwR⟩⟩
  · obtain ⟨v, hv⟩ := D.reconBranch_nonempty ⟨w, hwB⟩
    exact ⟨v, D.reconStemProj_of_mem_branch hv⟩

/-- Exact adjacency between two red vertices in `G = X / ~`:
`ω(x)` and `ω(y)` are adjacent in `G` iff `x` and `y` are adjacent in `G*`. -/
theorem reconGraph_adj_red_red (x y : R) :
    D.reconGraph.Adj (D.reconProj (Sum.inl x)) (D.reconProj (Sum.inl y)) ↔ Gstar.Adj x.1 y.1 := by
  rw [reconGraph_adj_iff]
  constructor
  · rintro ⟨_, u₁, u₂, hadj, hu₁, hu₂⟩
    cases u₁ with
    | inl x' =>
      cases u₂ with
      | inl y' =>
        have hx : x' = x := D.reconProj_inj_red hu₁
        have hy : y' = y := D.reconProj_inj_red hu₂
        subst hx; subst hy; exact hadj
      | inr _ => exact absurd hadj (reconDisjointGraph_adj_inl_inr D _ _)
    | inr p₁ =>
      cases u₂ with
      | inl _ => exact absurd hadj (reconDisjointGraph_adj_inr_inl D _ _)
      | inr p₂ =>
        rcases p₁ with ⟨b₁, w₁⟩
        rcases p₂ with ⟨b₂, w₂⟩
        rcases hadj with ⟨rfl, hw⟩
        rcases D.reconProj_eq_iff.mp hu₁ with ⟨h₁, hw₁⟩
        rcases D.reconProj_eq_iff.mp hu₂ with ⟨h₂, hw₂⟩
        exact absurd hw (D.attach_image_isIndepSet b₁ ⟨⟨x.1, h₁⟩, hw₁⟩ ⟨⟨y.1, h₂⟩, hw₂⟩
          (T.ne_of_adj hw))
  · intro hxy
    refine ⟨fun heq ↦ Gstar.ne_of_adj hxy (congrArg Subtype.val (D.reconProj_inj_red heq)),
      Sum.inl x, Sum.inl y, hxy, rfl, rfl⟩

/-- Exact adjacency between a red vertex `ω(x)` and a branch vertex `ω(z)` (`z ∈ F_b'`):
adjacent in `G` iff `b` is adjacent to `x` in `G*` and `g_b(x)` is adjacent to `z` in `T`. -/
theorem reconGraph_adj_red_branch (x : R) (b : B) {z : D.fullComp b} (hz : z.1 ∈ D.coreSet b) :
    D.reconGraph.Adj (D.reconProj (Sum.inl x)) (D.reconProj (Sum.inr ⟨b, z⟩)) ↔
      ∃ h : Gstar.Adj b.1 x.1, T.Adj (D.attach b ⟨x.1, h⟩).1 z.1 := by
  rw [reconGraph_adj_iff]
  constructor
  · rintro ⟨_, u₁, u₂, hadj, hu₁, hu₂⟩
    have hu₂_eq : u₂ = Sum.inr ⟨b, z⟩ := (D.reconProj_eq_inr_core_iff hz).mp hu₂
    subst hu₂_eq
    cases u₁ with
    | inl _ => exact absurd hadj (reconDisjointGraph_adj_inl_inr D _ _)
    | inr p =>
      rcases p with ⟨b', w⟩
      rcases hadj with ⟨rfl, hwz⟩
      rcases D.reconProj_eq_iff.mp hu₁ with ⟨hbx, hwx⟩
      exact ⟨hbx, hwx.symm ▸ hwz⟩
  · rintro ⟨hbx, hadj⟩
    have hne : D.reconProj (Sum.inl x) ≠ D.reconProj (Sum.inr ⟨b, z⟩) := fun heq ↦
      nomatch ((D.reconProj_eq_inr_core_iff hz).mp heq)
    let w : D.fullComp b := ⟨(D.attach b ⟨x.1, hbx⟩).1,
      T.innerBoundary_subset _ (D.attach b ⟨x.1, hbx⟩).2⟩
    exact ⟨hne, Sum.inr ⟨b, w⟩, Sum.inr ⟨b, z⟩, ⟨rfl, hadj⟩, D.reconProj_eq_iff.mpr ⟨hbx, rfl⟩,
      rfl⟩

/-- Exact adjacency between two branch vertices `ω(z₁)` (`z₁ ∈ F_{b₁}'`) and `ω(z₂)`
(`z₂ ∈ F_{b₂}'`): adjacent in `G` iff `b₁ = b₂` and `T.Adj z₁ z₂`. In particular, there are no
edges between distinct branches. -/
theorem reconGraph_adj_branch_branch {b₁ b₂ : B} {z₁ : D.fullComp b₁} (hz₁ : z₁.1 ∈ D.coreSet b₁)
    {z₂ : D.fullComp b₂} (hz₂ : z₂.1 ∈ D.coreSet b₂) :
    D.reconGraph.Adj (D.reconProj (Sum.inr ⟨b₁, z₁⟩)) (D.reconProj (Sum.inr ⟨b₂, z₂⟩)) ↔
      b₁ = b₂ ∧ T.Adj z₁.1 z₂.1 := by
  rw [reconGraph_adj_iff]
  constructor
  · rintro ⟨_, u₁, u₂, hadj, hu₁, hu₂⟩
    have hu₁_eq : u₁ = Sum.inr ⟨b₁, z₁⟩ := (D.reconProj_eq_inr_core_iff hz₁).mp hu₁
    have hu₂_eq : u₂ = Sum.inr ⟨b₂, z₂⟩ := (D.reconProj_eq_inr_core_iff hz₂).mp hu₂
    subst hu₁_eq; subst hu₂_eq; exact hadj
  · rintro ⟨rfl, hadj⟩
    have hne : D.reconProj (Sum.inr ⟨b₁, z₁⟩) ≠ D.reconProj (Sum.inr ⟨b₁, z₂⟩) := fun heq ↦ by
      have hsig : (⟨b₁, z₁⟩ : Σ b : B, D.fullComp b) = ⟨b₁, z₂⟩ :=
        Sum.inr.inj ((D.reconProj_eq_inr_core_iff hz₂).mp heq)
      exact T.ne_of_adj hadj (congrArg (Subtype.val : D.fullComp b₁ → V)
        (eq_of_heq (Sigma.mk.inj hsig).2))
    exact ⟨hne, Sum.inr ⟨b₁, z₁⟩, Sum.inr ⟨b₁, z₂⟩, ⟨rfl, hadj⟩, rfl, rfl⟩

/-- Every edge of `G` maps under `π` to either a single vertex or an edge of `G*`. -/
theorem reconStemProj_adj_or_eq {u v : D.ReconVertex} (huv : D.reconGraph.Adj u v) :
    D.reconStemProj u = D.reconStemProj v ∨
      Gstar.Adj (D.reconStemProj u) (D.reconStemProj v) := by
  rcases D.eq_reconProj_inl_or_inr u with ⟨x, rfl⟩ | ⟨b₁, z₁, rfl⟩ <;>
    rcases D.eq_reconProj_inl_or_inr v with ⟨y, rfl⟩ | ⟨b₂, z₂, rfl⟩
  · rw [D.reconStemProj_reconProj_red, D.reconStemProj_reconProj_red]
    exact Or.inr ((D.reconGraph_adj_red_red x y).mp huv)
  · rw [D.reconStemProj_reconProj_red, D.reconStemProj_reconProj_core]
    exact Or.inr ((D.reconGraph_adj_red_branch x b₂ z₂.2).mp huv).choose.symm
  · rw [D.reconStemProj_reconProj_core, D.reconStemProj_reconProj_red]
    exact Or.inr ((D.reconGraph_adj_red_branch y b₁ z₁.2).mp huv.symm).choose
  · rw [D.reconStemProj_reconProj_core, D.reconStemProj_reconProj_core]
    exact Or.inl (congrArg Subtype.val ((D.reconGraph_adj_branch_branch z₁.2 z₂.2).mp huv).1)

/-- Graph isomorphism `T[F_b'] ≃g G[B_b]` induced by `ω`. -/
noncomputable def reconBranchIsoCore (b : B) :
    T.induce (D.coreSet b) ≃g D.reconGraph.induce (D.reconBranch b) where
  toEquiv :=
    Equiv.ofBijective
      (fun z : D.coreSet b ↦
        ⟨D.reconProj (Sum.inr ⟨b, ⟨z.1, D.coreSet_subset b z.2⟩⟩),
          ⟨⟨z.1, D.coreSet_subset b z.2⟩, z.2, rfl⟩⟩) <| by
      constructor
      · intro z₁ z₂ heq
        exact D.reconProj_inj_core b (congrArg Subtype.val heq)
      · rintro ⟨v, z, hzC, rfl⟩
        exact ⟨⟨z.1, hzC⟩, Subtype.ext rfl⟩
  map_rel_iff' {z₁ z₂} := by
    change D.reconGraph.Adj (D.reconProj (Sum.inr ⟨b, ⟨z₁.1, D.coreSet_subset b z₁.2⟩⟩))
        (D.reconProj (Sum.inr ⟨b, ⟨z₂.1, D.coreSet_subset b z₂.2⟩⟩)) ↔ T.Adj z₁.1 z₂.1
    rw [D.reconGraph_adj_branch_branch z₁.2 z₂.2]
    simp

/-- **Lemma (`\label{lem:G-is-tree}` (d), part 1, `RegularTrees.tex:1825`)**:
Each branch `B_b` induces a connected subgraph of `G`. -/
theorem reconBranch_isConnected (b : B) :
    (D.reconGraph.induce (D.reconBranch b)).Connected :=
  (D.reconBranchIsoCore b).connected_iff.mp (D.coreSet_isDomain b).connected

theorem reconBranch_subset_compl_red (b : B) : D.reconBranch b ⊆ D.reconRedSetᶜ :=
  (D.reconVertex_partition.2.1 b).subset_compl_left

theorem mem_reconRedSet_compl_iff {v : D.ReconVertex} :
    v ∈ D.reconRedSetᶜ ↔ ∃ b : B, v ∈ D.reconBranch b := by
  constructor
  · intro hv
    have hu : v ∈ D.reconRedSet ∪ ⋃ b : B, D.reconBranch b :=
      D.reconVertex_partition.1.symm ▸ Set.mem_univ v
    exact Set.mem_iUnion.mp (hu.resolve_left hv)
  · rintro ⟨b, hvb⟩
    exact D.reconBranch_subset_compl_red b hvb

private theorem reconBranch_eq_of_induce_compl_reachable
    {u v : ↥(D.reconRedSetᶜ)} (hr : (D.reconGraph.induce D.reconRedSetᶜ).Reachable u v)
    {b₁ b₂ : B} (hu : u.1 ∈ D.reconBranch b₁) (hv : v.1 ∈ D.reconBranch b₂) :
    b₁ = b₂ := by
  obtain ⟨p⟩ := hr
  induction p generalizing b₁ with
  | nil =>
    by_contra hne
    exact Set.disjoint_left.mp (D.reconVertex_partition.2.2 hne) hu hv
  | @cons x y z hxy _ ih =>
    obtain ⟨b', hy⟩ := D.mem_reconRedSet_compl_iff.mp y.2
    rcases hu with ⟨zx, hzxC, hxu⟩
    rcases hy with ⟨zy, hzyC, hyv⟩
    have hadj : D.reconGraph.Adj (D.reconProj (Sum.inr ⟨b₁, zx⟩))
        (D.reconProj (Sum.inr ⟨b', zy⟩)) := by
      rw [hxu, hyv]; exact hxy
    exact ((D.reconGraph_adj_branch_branch hzxC hzyC).mp hadj).1.trans (ih ⟨zy, hzyC, hyv⟩ hv)

private theorem induce_compl_reachable_of_mem_reconBranch {b : B}
    {u v : ↥(D.reconRedSetᶜ)} (hu : u.1 ∈ D.reconBranch b) (hv : v.1 ∈ D.reconBranch b) :
    (D.reconGraph.induce D.reconRedSetᶜ).Reachable u v := by
  obtain ⟨p⟩ := (D.reconBranch_isConnected b) ⟨u.1, hu⟩ ⟨v.1, hv⟩
  have hwalk : ∀ {a c : D.reconBranch b}, (D.reconGraph.induce (D.reconBranch b)).Walk a c →
      (D.reconGraph.induce D.reconRedSetᶜ).Reachable
        ⟨a.1, D.reconBranch_subset_compl_red b a.2⟩
        ⟨c.1, D.reconBranch_subset_compl_red b c.2⟩ := by
    intro a c q
    induction q with
    | nil => exact Reachable.refl _
    | @cons x y z hxy _ ih =>
      exact (show (D.reconGraph.induce D.reconRedSetᶜ).Adj
        ⟨x.1, D.reconBranch_subset_compl_red b x.2⟩
        ⟨y.1, D.reconBranch_subset_compl_red b y.2⟩ from hxy).reachable.trans ih
  exact hwalk p

private noncomputable def reconCompToBlue :
    (D.reconGraph.induce D.reconRedSetᶜ).ConnectedComponent → B :=
  Quot.lift
    (fun v : ↥(D.reconRedSetᶜ) ↦
      ⟨D.reconStemProj v.1, by
        obtain ⟨b, hvb⟩ := D.mem_reconRedSet_compl_iff.mp v.2
        rw [D.reconStemProj_of_mem_branch hvb]; exact b.2⟩)
    (fun u v hr ↦ by
      obtain ⟨b₁, hu⟩ := D.mem_reconRedSet_compl_iff.mp u.2
      obtain ⟨b₂, hv⟩ := D.mem_reconRedSet_compl_iff.mp v.2
      have hb : b₁ = b₂ := D.reconBranch_eq_of_induce_compl_reachable hr hu hv
      apply Subtype.ext
      dsimp only
      rw [D.reconStemProj_of_mem_branch hu, D.reconStemProj_of_mem_branch hv, hb])

/-- Explicit equivalence `B ≃ (G[ω(R)ᶜ]).ConnectedComponent` identifying blue vertices with the
connected components of `G \ ω(R)` (`\label{lem:G-is-tree}` (d), `RegularTrees.tex:1825`). -/
noncomputable def reconBranchCompEquiv :
    B ≃ (D.reconGraph.induce D.reconRedSetᶜ).ConnectedComponent :=
  (Equiv.ofBijective D.reconCompToBlue <| by
    constructor
    · intro c₁ c₂ heq
      induction c₁ using ConnectedComponent.ind with
      | h u =>
        induction c₂ using ConnectedComponent.ind with
        | h v =>
          obtain ⟨b₁, hu⟩ := D.mem_reconRedSet_compl_iff.mp u.2
          obtain ⟨b₂, hv⟩ := D.mem_reconRedSet_compl_iff.mp v.2
          have hval : D.reconStemProj u.1 = D.reconStemProj v.1 := congrArg Subtype.val heq
          rw [D.reconStemProj_of_mem_branch hu, D.reconStemProj_of_mem_branch hv] at hval
          have hb : b₁ = b₂ := Subtype.ext hval
          subst hb
          exact ConnectedComponent.eq.mpr (D.induce_compl_reachable_of_mem_reconBranch hu hv)
    · intro b
      obtain ⟨v, hvb⟩ := D.reconBranch_nonempty b
      refine ⟨(D.reconGraph.induce D.reconRedSetᶜ).connectedComponentMk
        ⟨v, D.reconBranch_subset_compl_red b hvb⟩, ?_⟩
      exact Subtype.ext (D.reconStemProj_of_mem_branch hvb)).symm

@[simp]
theorem reconBranchCompEquiv_symm_mk_val (u : ↥(D.reconRedSetᶜ)) :
    (D.reconBranchCompEquiv.symm
      ((D.reconGraph.induce D.reconRedSetᶜ).connectedComponentMk u)).1 = D.reconStemProj u.1 := by
  rfl

/-- **Lemma (`\label{lem:G-is-tree}` (d), part 2, `RegularTrees.tex:1825`)**:
The branches `B_b` are precisely the connected components of `G \ ω(R)`. -/
theorem reconBranch_eq_connectedComponents (b : B) :
    D.reconBranch b =
      {v : D.ReconVertex | ∃ hv : v ∈ D.reconRedSetᶜ,
        (D.reconGraph.induce D.reconRedSetᶜ).connectedComponentMk ⟨v, hv⟩ =
          D.reconBranchCompEquiv b} := by
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hvb
    refine ⟨D.reconBranch_subset_compl_red b hvb, ?_⟩
    apply D.reconBranchCompEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    exact Subtype.ext (D.reconStemProj_of_mem_branch hvb)
  · rintro ⟨hv, hmk⟩
    have hval := congrArg (fun c ↦ (D.reconBranchCompEquiv.symm c).1) hmk
    rw [Equiv.symm_apply_apply, D.reconBranchCompEquiv_symm_mk_val] at hval
    obtain ⟨b', hvb'⟩ := D.mem_reconRedSet_compl_iff.mp hv
    have hEq : b' = b := Subtype.ext ((D.reconStemProj_of_mem_branch hvb').symm.trans hval)
    exact hEq ▸ hvb'

/-! ### 4. Exact Degrees, Connectedness, and Tree Property of `G = X / ~` -/

/-- Exact neighbor-set cardinality of a red vertex in `G = X / ~`:
`|N_G(ω(x))| = |N_{G*}(x)|`. -/
theorem reconGraph_ncard_neighborSet_red (x : R) :
    (D.reconGraph.neighborSet (D.reconProj (Sum.inl x))).ncard =
      (Gstar.neighborSet x.1).ncard := by
  let f : D.reconGraph.neighborSet (D.reconProj (Sum.inl x)) → Gstar.neighborSet x.1 :=
    fun v ↦ ⟨D.reconStemProj v.1, by
      rcases D.reconStemProj_adj_or_eq v.2 with heq | hadj
      · rw [D.reconStemProj_reconProj_red x] at heq
        rcases D.eq_reconProj_inl_or_inr v.1 with ⟨y, hv_eq⟩ | ⟨b, z, hv_eq⟩
        · rw [hv_eq, D.reconStemProj_reconProj_red y] at heq
          exact absurd (hv_eq.trans (congrArg (fun r ↦ D.reconProj (Sum.inl r))
            (Subtype.ext heq.symm))) (D.reconGraph.ne_of_adj v.2).symm
        · rw [hv_eq, D.reconStemProj_reconProj_core b z] at heq
          exact absurd (heq ▸ b.2) (D.isStemDiagram.notMem_blue_of_mem_red x.2)
      · rwa [D.reconStemProj_reconProj_red x] at hadj⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq
      have hproj : D.reconStemProj v₁ = D.reconStemProj v₂ := congrArg Subtype.val heq
      apply Subtype.ext
      dsimp only
      rcases D.eq_reconProj_inl_or_inr v₁ with ⟨y₁, rfl⟩ | ⟨b₁, z₁, rfl⟩ <;>
        rcases D.eq_reconProj_inl_or_inr v₂ with ⟨y₂, rfl⟩ | ⟨b₂, z₂, rfl⟩
      · rw [D.reconStemProj_reconProj_red, D.reconStemProj_reconProj_red] at hproj
        rw [Subtype.ext hproj]
      · rw [D.reconStemProj_reconProj_red, D.reconStemProj_reconProj_core] at hproj
        exact absurd (hproj ▸ b₂.2) (D.isStemDiagram.notMem_blue_of_mem_red y₁.2)
      · rw [D.reconStemProj_reconProj_core, D.reconStemProj_reconProj_red] at hproj
        exact absurd (hproj.symm ▸ b₁.2) (D.isStemDiagram.notMem_blue_of_mem_red y₂.2)
      · rw [D.reconStemProj_reconProj_core, D.reconStemProj_reconProj_core] at hproj
        have hb : b₁ = b₂ := Subtype.ext hproj
        subst hb
        obtain ⟨h₁', hadj₁⟩ := (D.reconGraph_adj_red_branch x b₁ z₁.2).mp hv₁
        obtain ⟨_, hadj₂⟩ := (D.reconGraph_adj_red_branch x b₁ z₂.2).mp hv₂
        obtain ⟨_, _, huniq⟩ := D.attach_unique_neighbor_in_core b₁ ⟨x.1, h₁'⟩
        have hz_eq : z₁.1 = z₂.1 :=
          (huniq z₁.1 ⟨z₁.2, hadj₁⟩).trans (huniq z₂.1 ⟨z₂.2, hadj₂⟩).symm
        have hz_sub : (⟨z₁.1, D.coreSet_subset b₁ z₁.2⟩ : D.fullComp b₁) =
            ⟨z₂.1, D.coreSet_subset b₁ z₂.2⟩ := Subtype.ext hz_eq
        rw [hz_sub]
    · rintro ⟨w, hxw⟩
      rcases D.isStemDiagram.mem_red_or_mem_blue w with hwR | hwB
      · exact ⟨⟨D.reconProj (Sum.inl ⟨w, hwR⟩), (D.reconGraph_adj_red_red x ⟨w, hwR⟩).mpr hxw⟩,
          Subtype.ext (D.reconStemProj_reconProj_red ⟨w, hwR⟩)⟩
      · let b : B := ⟨w, hwB⟩
        obtain ⟨z, ⟨hzC, hadj⟩, _⟩ := D.attach_unique_neighbor_in_core b ⟨x.1, hxw.symm⟩
        exact ⟨⟨D.reconProj (Sum.inr ⟨b, ⟨z, D.coreSet_subset b hzC⟩⟩),
          (D.reconGraph_adj_red_branch x b hzC).mpr ⟨hxw.symm, hadj⟩⟩,
          Subtype.ext (D.reconStemProj_reconProj_core b ⟨z, hzC⟩)⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.ofBijective f hf_bij)

/-- **Lemma (`\label{lem:G-is-tree}`, red degree, `RegularTrees.tex:1867-1871`)**:
For every red vertex `x ∈ R`, `deg_G(ω(x)) = deg_{G*}(x)`. -/
theorem reconGraph_degree_red (x : R)
    [Fintype (D.reconGraph.neighborSet (D.reconProj (Sum.inl x)))]
    [Fintype (Gstar.neighborSet x.1)] :
    D.reconGraph.degree (D.reconProj (Sum.inl x)) = Gstar.degree x.1 := by
  rw [← ncard_neighborSet, ← ncard_neighborSet]
  exact D.reconGraph_ncard_neighborSet_red x

/-- Degree bounds for every red vertex in `G = X / ~`: `2 ≤ deg_G(ω(x)) ≤ d - 1`. -/
theorem reconGraph_degree_red_bounds (x : R)
    [Fintype (D.reconGraph.neighborSet (D.reconProj (Sum.inl x)))] :
    2 ≤ D.reconGraph.degree (D.reconProj (Sum.inl x)) ∧
      D.reconGraph.degree (D.reconProj (Sum.inl x)) ≤ d - 1 := by
  rw [← ncard_neighborSet, D.reconGraph_ncard_neighborSet_red x]
  exact ⟨D.isStemDiagram.two_le_ncard_neighborSet_of_mem_red x.2, D.red_degree_le x.1 x.2⟩

/-- Exact neighbor-set cardinality of a branch vertex `ω(z)` (`z ∈ F_b'`):
`|N_G(ω(z))| = deg_{F_b}(z)`. -/
theorem reconGraph_ncard_neighborSet_branch (b : B) {z : D.fullComp b} (hz : z.1 ∈ D.coreSet b) :
    (D.reconGraph.neighborSet (D.reconProj (Sum.inr ⟨b, z⟩))).ncard =
      degIn T (D.fullComp b) z.1 := by
  let f : ↑(T.neighborSet z.1 ∩ D.fullComp b) →
      D.reconGraph.neighborSet (D.reconProj (Sum.inr ⟨b, z⟩)) :=
    fun ⟨w, hzw, hwF⟩ ↦ ⟨D.reconProj (Sum.inr ⟨b, ⟨w, hwF⟩⟩), by
      rw [mem_neighborSet, reconGraph_adj_iff]
      refine ⟨fun heq ↦ ?_, Sum.inr ⟨b, z⟩, Sum.inr ⟨b, ⟨w, hwF⟩⟩, ⟨rfl, hzw⟩, rfl, rfl⟩
      have hsig : (⟨b, ⟨w, hwF⟩⟩ : Σ b : B, D.fullComp b) = ⟨b, z⟩ :=
        Sum.inr.inj ((D.reconProj_eq_inr_core_iff hz).mp heq.symm)
      exact T.ne_of_adj hzw (congrArg (Subtype.val : D.fullComp b → V)
        (eq_of_heq (Sigma.mk.inj hsig).2)).symm⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · rintro ⟨w₁, h₁, hw₁⟩ ⟨w₂, h₂, hw₂⟩ heq
      have hrel := D.reconProj_eq_iff.mp (congrArg Subtype.val heq)
      rcases hrel with ⟨_, hw⟩ | ⟨x, _, _, hw₁', hw₂'⟩
      · exact Subtype.ext hw
      · exact Subtype.ext (hw₁'.symm.trans hw₂')
    · rintro ⟨v, hv⟩
      obtain ⟨_, u₁, u₂, hadj, hu₁, rfl⟩ := D.reconGraph_adj_iff.mp hv
      have hu₁_eq : u₁ = Sum.inr ⟨b, z⟩ := (D.reconProj_eq_inr_core_iff hz).mp hu₁
      subst hu₁_eq
      cases u₂ with
      | inl _ => exact absurd hadj (reconDisjointGraph_adj_inr_inl D _ _)
      | inr p =>
        rcases p with ⟨b', w⟩
        rcases hadj with ⟨rfl, hzw⟩
        exact ⟨⟨w.1, hzw, w.2⟩, Subtype.ext rfl⟩
  rw [degIn_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.ofBijective f hf_bij).symm

/-- **Lemma (`\label{lem:G-is-tree}`, branch degree, `RegularTrees.tex:1862-1866`)**:
For every branch vertex `z ∈ F_b'`, `deg_G(ω(z)) = deg_{F_b}(z)`. -/
theorem reconGraph_degree_branch (b : B) {z : D.fullComp b} (hz : z.1 ∈ D.coreSet b)
    [Fintype (D.reconGraph.neighborSet (D.reconProj (Sum.inr ⟨b, z⟩)))] :
    D.reconGraph.degree (D.reconProj (Sum.inr ⟨b, z⟩)) = degIn T (D.fullComp b) z.1 := by
  rw [← ncard_neighborSet]
  exact D.reconGraph_ncard_neighborSet_branch b hz

/-- **Lemma (`\label{lem:G-is-tree}`, degree bound, `RegularTrees.tex:1819, 1872`)**:
In a locally finite `d`-regular graph `T`, every vertex of `G = X / ~` has degree at most `d`. -/
theorem reconGraph_degree_le [T.LocallyFinite] (hreg : T.IsRegularOfDegree d)
    [D.reconGraph.LocallyFinite] (v : D.ReconVertex) :
    D.reconGraph.degree v ≤ d := by
  rcases D.eq_reconProj_inl_or_inr v with ⟨x, rfl⟩ | ⟨b, z, rfl⟩
  · have hle := (D.reconGraph_degree_red_bounds x).2
    omega
  · rw [D.reconGraph_degree_branch b z.2]
    exact degIn_le_of_isRegularOfDegree hreg (D.fullComp b) z.1

private theorem reconGraph_reachable_of_reconStemProj_eq {u v : D.ReconVertex}
    (h : D.reconStemProj u = D.reconStemProj v) : D.reconGraph.Reachable u v := by
  rcases D.eq_reconProj_inl_or_inr u with ⟨x, rfl⟩ | ⟨b₁, z₁, rfl⟩ <;>
    rcases D.eq_reconProj_inl_or_inr v with ⟨y, rfl⟩ | ⟨b₂, z₂, rfl⟩
  · rw [D.reconStemProj_reconProj_red, D.reconStemProj_reconProj_red] at h
    rw [Subtype.ext h]
  · rw [D.reconStemProj_reconProj_red, D.reconStemProj_reconProj_core] at h
    exact absurd (h ▸ b₂.2) (D.isStemDiagram.notMem_blue_of_mem_red x.2)
  · rw [D.reconStemProj_reconProj_core, D.reconStemProj_reconProj_red] at h
    exact absurd (h.symm ▸ b₁.2) (D.isStemDiagram.notMem_blue_of_mem_red y.2)
  · rw [D.reconStemProj_reconProj_core, D.reconStemProj_reconProj_core] at h
    have hb : b₁ = b₂ := Subtype.ext h
    subst hb
    obtain ⟨q⟩ := D.reconBranch_isConnected b₁
      ⟨D.reconProj (Sum.inr ⟨b₁, ⟨z₁.1, D.coreSet_subset b₁ z₁.2⟩⟩),
        ⟨⟨z₁.1, D.coreSet_subset b₁ z₁.2⟩, z₁.2, rfl⟩⟩
      ⟨D.reconProj (Sum.inr ⟨b₁, ⟨z₂.1, D.coreSet_subset b₁ z₂.2⟩⟩),
        ⟨⟨z₂.1, D.coreSet_subset b₁ z₂.2⟩, z₂.2, rfl⟩⟩
    exact ⟨q.map (Embedding.induce (D.reconBranch b₁)).toHom⟩

private theorem reconGraph_lift_adj {w₁ w₂ : W} (h : Gstar.Adj w₁ w₂) :
    ∃ a c : D.ReconVertex, D.reconStemProj a = w₁ ∧ D.reconStemProj c = w₂ ∧
      D.reconGraph.Adj a c := by
  rcases D.isStemDiagram.mem_red_or_mem_blue w₁ with h₁R | h₁B
  · rcases D.isStemDiagram.mem_red_or_mem_blue w₂ with h₂R | h₂B
    · exact ⟨D.reconProj (Sum.inl ⟨w₁, h₁R⟩), D.reconProj (Sum.inl ⟨w₂, h₂R⟩),
        D.reconStemProj_reconProj_red ⟨w₁, h₁R⟩, D.reconStemProj_reconProj_red ⟨w₂, h₂R⟩,
        (D.reconGraph_adj_red_red ⟨w₁, h₁R⟩ ⟨w₂, h₂R⟩).mpr h⟩
    · let b : B := ⟨w₂, h₂B⟩
      obtain ⟨z, ⟨hzC, hadj⟩, _⟩ := D.attach_unique_neighbor_in_core b ⟨w₁, h.symm⟩
      exact ⟨D.reconProj (Sum.inl ⟨w₁, h₁R⟩),
        D.reconProj (Sum.inr ⟨b, ⟨z, D.coreSet_subset b hzC⟩⟩),
        D.reconStemProj_reconProj_red ⟨w₁, h₁R⟩,
        D.reconStemProj_reconProj_core b ⟨z, hzC⟩,
        (D.reconGraph_adj_red_branch ⟨w₁, h₁R⟩ b hzC).mpr ⟨h.symm, hadj⟩⟩
  · rcases D.isStemDiagram.mem_red_or_mem_blue w₂ with h₂R | h₂B
    · let b : B := ⟨w₁, h₁B⟩
      obtain ⟨z, ⟨hzC, hadj⟩, _⟩ := D.attach_unique_neighbor_in_core b ⟨w₂, h⟩
      exact ⟨D.reconProj (Sum.inr ⟨b, ⟨z, D.coreSet_subset b hzC⟩⟩),
        D.reconProj (Sum.inl ⟨w₂, h₂R⟩),
        D.reconStemProj_reconProj_core b ⟨z, hzC⟩,
        D.reconStemProj_reconProj_red ⟨w₂, h₂R⟩,
        ((D.reconGraph_adj_red_branch ⟨w₂, h₂R⟩ b hzC).mpr ⟨h, hadj⟩).symm⟩
    · exact absurd h (D.isStemDiagram.isIndepSet_blue h₁B h₂B (Gstar.ne_of_adj h))

/-- **Lemma (`\label{lem:G-is-tree}`, connectedness, `RegularTrees.tex:1849-1853`)**:
The reconstructed graph `G = X / ~` is connected (proved by lifting walks in `G*`, without
assuming connectedness of `G*[R]`). -/
theorem reconGraph_connected : D.reconGraph.Connected := by
  have _ : Nonempty D.ReconVertex := by
    obtain ⟨b, hb⟩ := D.isStemDiagram.nonempty_blue
    obtain ⟨v, _⟩ := D.reconBranch_nonempty ⟨b, hb⟩
    exact ⟨v⟩
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨p⟩ := D.isStemDiagram.isTree.connected (D.reconStemProj u) (D.reconStemProj v)
  have hwalk : ∀ {w₁ w₂ : W} (q : Gstar.Walk w₁ w₂) (a c : D.ReconVertex),
      D.reconStemProj a = w₁ → D.reconStemProj c = w₂ → D.reconGraph.Reachable a c := by
    intro w₁ w₂ q
    induction q with
    | nil =>
      intro a c ha hc
      exact D.reconGraph_reachable_of_reconStemProj_eq (ha.trans hc.symm)
    | @cons x y z hxy q ih =>
      intro a c ha hc
      obtain ⟨a', b', ha', hb', hadj⟩ := D.reconGraph_lift_adj hxy
      exact (D.reconGraph_reachable_of_reconStemProj_eq (ha.trans ha'.symm)).trans
        (hadj.reachable.trans (ih b' c hb' hc))
  exact hwalk p u v rfl rfl

/-- **Lemma (`\label{lem:G-is-tree}`, tree property, `RegularTrees.tex:1819, 1845-1858`)**:
When `T` is a tree, the reconstructed graph `G = X / ~` is a finite tree. -/
theorem reconGraph_isTree (hT : T.IsTree) : D.reconGraph.IsTree := by
  classical
  have _ : Finite W := D.isStemDiagram.finite
  let _ : Fintype W := Fintype.ofFinite W
  have _ : Finite R := D.isStemDiagram.finite_red.to_subtype
  let _ : Fintype R := Fintype.ofFinite R
  have _ : Finite B := D.isStemDiagram.finite_blue.to_subtype
  let _ : Fintype B := Fintype.ofFinite B
  have _ : ∀ b : B, Finite (D.coreSet b) := fun b ↦ (D.coreSet_isDomain b).finite.to_subtype
  let _ : ∀ b : B, Fintype (D.coreSet b) := fun b ↦ Fintype.ofFinite (D.coreSet b)
  have _ : Finite D.ReconVertex := D.finite_reconVertex
  let _ : Fintype D.ReconVertex := Fintype.ofFinite D.ReconVertex
  have hcardV : Fintype.card D.ReconVertex =
      Fintype.card R + ∑ b : B, Fintype.card (D.coreSet b) := by
    rw [Fintype.card_congr D.reconVertexEquiv, Fintype.card_sum, Fintype.card_sigma]
  have hsumG : ∑ v : D.ReconVertex, D.reconGraph.degree v =
      (∑ x : R, Gstar.degree x.1) +
        ∑ b : B, ∑ z : D.coreSet b, degIn T (D.fullComp b) z.1 := by
    rw [← Equiv.sum_comp D.reconVertexEquiv.symm, Fintype.sum_sum_type, Fintype.sum_sigma]
    congr 1
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [D.reconVertexEquiv_symm_inl x, D.reconGraph_degree_red x]
    · refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
      rw [D.reconVertexEquiv_symm_inr b z, D.reconGraph_degree_branch b z.2]
  have hbranch_sum : ∀ b : B,
      (∑ z : D.coreSet b, degIn T (D.fullComp b) z.1) + 2 =
        2 * Fintype.card (D.coreSet b) + Gstar.degree b.1 := by
    intro b
    have hF := D.isFullDomain b
    have hdom_sum := sum_degIn_eq_twice_sub_one hT hF.isDomain
    have hfin_core : (D.coreSet b).Finite := (D.coreSet_isDomain b).finite
    have hfin_att : (Set.range (fun u ↦ (D.attach b u).1)).Finite :=
      hF.isDomain.finite.subset fun _ ⟨u, hu⟩ ↦ hu ▸ T.innerBoundary_subset _ (D.attach b u).2
    have hdisj : Disjoint hfin_core.toFinset hfin_att.toFinset := by
      rw [Finset.disjoint_left]
      intro v hvC hvA
      exact (D.mem_coreSet_iff.mp (hfin_core.mem_toFinset.mp hvC)).2
        (hfin_att.mem_toFinset.mp hvA)
    have hunion : hfin_core.toFinset ∪ hfin_att.toFinset = domainFinset hF.isDomain := by
      ext v
      simp only [Finset.mem_union, Set.Finite.mem_toFinset, mem_domainFinset, mem_coreSet_iff]
      constructor
      · rintro (⟨hvF, _⟩ | ⟨u, rfl⟩)
        · exact hvF
        · exact T.innerBoundary_subset _ (D.attach b u).2
      · intro hvF
        by_cases hvA : v ∈ Set.range (fun u ↦ (D.attach b u).1)
        · exact Or.inr hvA
        · exact Or.inl ⟨hvF, hvA⟩
    have hsplit : (∑ v ∈ hfin_core.toFinset, degIn T (D.fullComp b) v) +
        ∑ v ∈ hfin_att.toFinset, degIn T (D.fullComp b) v =
        2 * ((D.fullComp b).ncard - 1) := by
      rw [← Finset.sum_union hdisj, hunion, hdom_sum]
    have hatt_sum : ∑ v ∈ hfin_att.toFinset, degIn T (D.fullComp b) v = Gstar.degree b.1 := by
      have hones : ∑ v ∈ hfin_att.toFinset, degIn T (D.fullComp b) v =
          hfin_att.toFinset.card := by
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        rcases hfin_att.mem_toFinset.mp hv with ⟨u, rfl⟩
        exact D.degIn_fullComp_attach b u
      rw [hones, ← Set.ncard_eq_toFinset_card _ hfin_att, ← ncard_neighborSet]
      have hinj : Function.Injective (fun u : Gstar.neighborSet b.1 ↦ (D.attach b u).1) :=
        Subtype.val_injective.comp (D.attach_injective b)
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
        Nat.card_coe_set_eq]
    have hcore_sum : ∑ z : D.coreSet b, degIn T (D.fullComp b) z.1 =
        ∑ v ∈ hfin_core.toFinset, degIn T (D.fullComp b) v := by
      rw [← Finset.sum_coe_sort hfin_core.toFinset]
      refine Finset.sum_equiv (Equiv.subtypeEquivRight fun v ↦ hfin_core.mem_toFinset.symm)
        (fun _ ↦ by simp) (fun _ _ ↦ rfl)
    have hcard_core : Fintype.card (D.coreSet b) + Gstar.degree b.1 = (D.fullComp b).ncard := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← ncard_neighborSet]
      exact D.ncard_coreSet_add_deg b
    have h2 : 2 ≤ (D.fullComp b).ncard := hF.two_le_ncard
    omega
  have hsum_branches :
      (∑ b : B, ∑ z : D.coreSet b, degIn T (D.fullComp b) z.1) + 2 * Fintype.card B =
        2 * (∑ b : B, Fintype.card (D.coreSet b)) + ∑ b : B, Gstar.degree b.1 := by
    calc
      (∑ b : B, ∑ z : D.coreSet b, degIn T (D.fullComp b) z.1) + 2 * Fintype.card B
          = ∑ b : B, ((∑ z : D.coreSet b, degIn T (D.fullComp b) z.1) + 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ = ∑ b : B, (2 * Fintype.card (D.coreSet b) + Gstar.degree b.1) :=
          Finset.sum_congr rfl fun b _ ↦ hbranch_sum b
      _ = 2 * (∑ b : B, Fintype.card (D.coreSet b)) + ∑ b : B, Gstar.degree b.1 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hstar_sum :
      (∑ x : R, Gstar.degree x.1) + (∑ b : B, Gstar.degree b.1) + 2 =
        2 * Fintype.card R + 2 * Fintype.card B := by
    let eRB : R ⊕ B ≃ W :=
      Equiv.ofBijective (Sum.elim Subtype.val Subtype.val) <| by
        constructor
        · intro a b hab
          cases a with
          | inl x =>
            cases b with
            | inl y => exact congrArg Sum.inl (Subtype.ext hab)
            | inr y =>
              change x.1 = y.1 at hab
              exact absurd (hab ▸ y.2) (D.isStemDiagram.notMem_blue_of_mem_red x.2)
          | inr x =>
            cases b with
            | inl y =>
              change x.1 = y.1 at hab
              exact absurd (hab.symm ▸ x.2) (D.isStemDiagram.notMem_blue_of_mem_red y.2)
            | inr y => exact congrArg Sum.inr (Subtype.ext hab)
        · intro w
          rcases D.isStemDiagram.mem_red_or_mem_blue w with hwR | hwB
          · exact ⟨Sum.inl ⟨w, hwR⟩, rfl⟩
          · exact ⟨Sum.inr ⟨w, hwB⟩, rfl⟩
    have hdegW : (∑ x : R, Gstar.degree x.1) + ∑ b : B, Gstar.degree b.1 =
        ∑ w : W, Gstar.degree w := by
      rw [← Equiv.sum_comp eRB, Fintype.sum_sum_type]
      rfl
    have hcardW : Fintype.card R + Fintype.card B = Fintype.card W := by
      rw [← Fintype.card_sum, Fintype.card_congr eRB]
    have hhandW := Gstar.sum_degrees_eq_twice_card_edges
    have htreeW : Gstar.edgeFinset.card + 1 = Fintype.card W := by
      have hc := (isTree_iff_connected_and_card.mp D.isStemDiagram.isTree).2
      rw [Nat.card_coe_set_eq, ← Gstar.coe_edgeFinset, Set.ncard_coe_finset,
        Nat.card_eq_fintype_card] at hc
      exact hc
    omega
  have hhandG := D.reconGraph.sum_degrees_eq_twice_card_edges
  rw [isTree_iff_connected_and_card]
  refine ⟨D.reconGraph_connected, ?_⟩
  rw [Nat.card_coe_set_eq, ← D.reconGraph.coe_edgeFinset, Set.ncard_coe_finset,
    Nat.card_eq_fintype_card]
  omega

end ReconstructionDatum

end Papers.arxiv_2604_18769
