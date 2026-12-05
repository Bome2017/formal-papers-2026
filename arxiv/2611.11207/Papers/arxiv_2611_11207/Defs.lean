module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pingshan Li, "On the K\H{o}nig-Egerv\'{a}ry
   theorem for $k$-trees", arXiv:2611.11207 (v1), https://arxiv.org/abs/2611.11207. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Order.Lattice.Nat

/-!
# Core Definitions for the König-Egerváry Theorem for $k$-Trees

This file defines $k$-tree subgraphs, generalized $k$-matchings and $\nu_k(G)$, generalized
$k$-vertex covers and $\tau_k(G)$, the class $\mathcal{J}_k$, the $k$-tree insertion operation
$\mathrm{Tio}_k(H)$, and the $k$-subdivision $\mathrm{Sub}_k(H)$, along with their foundational
properties.

## Main declarations

- `Papers.«arxiv-2611.11207».IsKTreeSubgraph`: a subgraph that is a tree on $k$ vertices.
- `Papers.«arxiv-2611.11207».IsGenKMatching`, `Papers.«arxiv-2611.11207».genKMatchingNum`:
  generalized $k$-matchings and $\nu_k(G)$.
- `Papers.«arxiv-2611.11207».IsGenKVertexCover`, `Papers.«arxiv-2611.11207».genKVertexCoverNum`:
  generalized $k$-vertex covers and $\tau_k(G)$.
- `Papers.«arxiv-2611.11207».InClassJ`: the hereditary class $\mathcal{J}_k$ where
  $\nu_k(H) = \tau_k(H)$ for every induced subgraph $H$.
- `Papers.«arxiv-2611.11207».IsTio`, `Papers.«arxiv-2611.11207».IsSub`: the $k$-tree insertion
  operation $\mathrm{Tio}_k(H)$ and $k$-subdivision $\mathrm{Sub}_k(H)$ on a multigraph $H$.

## Source correspondence

- `K-E-theorem_for_trees.tex`, Section 1 (definitions of
  $k$-tree, generalized $k$-matching $\nu_k$, generalized $k$-vertex cover $\tau_k$,
  $\nu_k(G) \le \tau_k(G)$, class $\mathcal{J}_k$) and Section 2 (lines 138–152,
  component characterization of covers, $\mathrm{Tio}_k(H)$, $\mathrm{Sub}_k(H)$),
  `arXiv:2611.11207v1`.
-/

namespace Papers.arxiv_2611_11207

open SimpleGraph
open scoped Graph

public section

/-- A $k$-tree subgraph of `G` is a subgraph `S` whose underlying graph `S.coe` is a tree on
`k` vertices. -/
def IsKTreeSubgraph {V : Type*} (G : SimpleGraph V) (k : ℕ) (S : G.Subgraph) : Prop :=
  S.verts.Finite ∧ S.verts.ncard = k ∧ S.coe.IsTree

theorem isKTreeSubgraph_def {V : Type*} (G : SimpleGraph V) (k : ℕ) (S : G.Subgraph) :
    IsKTreeSubgraph G k S ↔ S.verts.Finite ∧ S.verts.ncard = k ∧ S.coe.IsTree :=
  Iff.rfl

theorem IsKTreeSubgraph.finite {V : Type*} {G : SimpleGraph V} {k : ℕ} {S : G.Subgraph}
    (hS : IsKTreeSubgraph G k S) : S.verts.Finite :=
  hS.1

theorem IsKTreeSubgraph.ncard_eq {V : Type*} {G : SimpleGraph V} {k : ℕ} {S : G.Subgraph}
    (hS : IsKTreeSubgraph G k S) : S.verts.ncard = k :=
  hS.2.1

theorem IsKTreeSubgraph.isTree {V : Type*} {G : SimpleGraph V} {k : ℕ} {S : G.Subgraph}
    (hS : IsKTreeSubgraph G k S) : S.coe.IsTree :=
  hS.2.2

theorem IsKTreeSubgraph.nonempty {V : Type*} {G : SimpleGraph V} {k : ℕ} {S : G.Subgraph}
    (hS : IsKTreeSubgraph G k S) : S.verts.Nonempty := by
  obtain ⟨v⟩ := hS.isTree.connected.nonempty
  exact ⟨v.1, v.2⟩

theorem IsKTreeSubgraph.pos_of {V : Type*} {G : SimpleGraph V} {k : ℕ} {S : G.Subgraph}
    (hS : IsKTreeSubgraph G k S) : 0 < k := by
  rw [← hS.ncard_eq]
  exact hS.nonempty.ncard_pos hS.finite

/-- Mapping a $k$-tree subgraph along an injective graph homomorphism yields a $k$-tree
subgraph. -/
theorem IsKTreeSubgraph.map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {k : ℕ} {S : G.Subgraph} (hS : IsKTreeSubgraph G k S) (f : G →g H)
    (hf : Function.Injective f) : IsKTreeSubgraph H k (S.map f) := by
  classical
  refine ⟨hS.finite.image f, ?_, ?_⟩
  · rw [Subgraph.map_verts, Set.ncard_image_of_injective _ hf, hS.ncard_eq]
  · have hIso : S.coe ≃g (S.map f).coe :=
      { toFun := fun v ↦ ⟨f v.1, ⟨v.1, v.2, rfl⟩⟩
        invFun := fun w ↦ ⟨w.2.choose, w.2.choose_spec.1⟩
        left_inv := fun v ↦ by
          apply Subtype.ext
          exact hf (Classical.choose_spec (⟨v.1, v.2, rfl⟩ :
            ∃ a ∈ S.verts, f a = f v.1)).2
        right_inv := fun w ↦ by
          apply Subtype.ext
          exact w.2.choose_spec.2
        map_rel_iff' := fun {a b} ↦ by
          change (S.map f).Adj (f a.1) (f b.1) ↔ S.Adj a.1 b.1
          constructor
          · rintro ⟨x, y, hxy, hx, hy⟩
            rw [hf hx] at hxy
            rw [hf hy] at hxy
            exact hxy
          · intro hab
            exact ⟨a.1, b.1, hab, rfl, rfl⟩ }
    exact hIso.symm.isTree_iff.mpr hS.isTree

/-- Pulling back a $k$-tree subgraph along a graph isomorphism yields a $k$-tree subgraph. -/
theorem IsKTreeSubgraph.of_map_le {V : Type*} {G H : SimpleGraph V} (_hGH : G ≤ H)
    {k : ℕ} {S : H.Subgraph} (hS : IsKTreeSubgraph H k S)
    (hAdj : ∀ ⦃u v : V⦄, S.Adj u v → G.Adj u v) :
    ∃ S₀ : G.Subgraph, IsKTreeSubgraph G k S₀ ∧ S₀.verts = S.verts := by
  let S₀ : G.Subgraph :=
    { verts := S.verts
      Adj := S.Adj
      adj_sub := fun h ↦ hAdj h
      edge_vert := fun h ↦ S.edge_vert h
      symm := ⟨fun _ _ h ↦ S.adj_symm h⟩ }
  refine ⟨S₀, ⟨hS.finite, hS.ncard_eq, ?_⟩, rfl⟩
  have hIso : S.coe ≃g S₀.coe :=
    { toFun := fun v ↦ ⟨v.1, v.2⟩
      invFun := fun v ↦ ⟨v.1, v.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact hIso.symm.isTree_iff.mpr hS.isTree

/-- Every finite connected graph of order at least `k` (`1 ≤ k`) contains a $k$-tree
subgraph. -/
theorem exists_isKTreeSubgraph_of_connected {V : Type*} [Finite V] (G : SimpleGraph V)
    (hG : G.Connected) {k : ℕ} (hk1 : 1 ≤ k) (hkV : k ≤ Nat.card V) :
    ∃ S : G.Subgraph, IsKTreeSubgraph G k S := by
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  suffices h : ∀ (W : Type _) [Finite W] (T₀ : SimpleGraph W),
      T₀.IsTree → k ≤ Nat.card W → ∃ S : T₀.Subgraph, IsKTreeSubgraph T₀ k S by
    obtain ⟨S, hS⟩ := h V T hT hkV
    refine ⟨S.map (Hom.ofLE hTG), hS.map (Hom.ofLE hTG) Function.injective_id⟩
  intro W _ T₀ hT₀ hkW
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hkW
  induction m generalizing W with
  | zero =>
    rw [add_zero] at hm
    refine ⟨⊤, Set.toFinite _, ?_, ?_⟩
    · rw [Subgraph.verts_top, Set.ncard_univ, hm]
    · exact (Subgraph.topIso (G := T₀)).isTree_iff.mpr hT₀
  | succ m ih =>
    classical
    have := Fintype.ofFinite W
    have hcard : 2 ≤ Fintype.card W := by
      rw [← Nat.card_eq_fintype_card]
      omega
    have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, _, _, hdu, _⟩ := hT₀.exists_ne_and_degree_eq_one
    have hconn' : (T₀.induce ({u}ᶜ : Set W)).Connected :=
      hT₀.connected.induce_compl_singleton_of_degree_eq_one hdu
    have hacyc' : (T₀.induce ({u}ᶜ : Set W)).IsAcyclic :=
      hT₀.isAcyclic.induce _
    have hT' : (T₀.induce ({u}ᶜ : Set W)).IsTree := ⟨hconn', hacyc'⟩
    have hcard' : Nat.card ({u}ᶜ : Set W) + 1 = Nat.card W := by
      rw [Nat.card_coe_set_eq, show ({u}ᶜ : Set W) = Set.univ \ {u} from Set.compl_eq_univ_sdiff _,
        Set.ncard_sdiff_singleton_add_one (Set.mem_univ u) Set.finite_univ, Set.ncard_univ]
    have hk' : k ≤ Nat.card ({u}ᶜ : Set W) := by omega
    have hm' : Nat.card ({u}ᶜ : Set W) = k + m := by omega
    obtain ⟨S', hS'⟩ := ih ({u}ᶜ : Set W) (T₀.induce _) hT' hk' hm'
    let incl : T₀.induce ({u}ᶜ : Set W) →g T₀ := (Embedding.induce ({u}ᶜ : Set W)).toHom
    exact ⟨S'.map incl, hS'.map incl Subtype.coe_injective⟩

/-- A generalized $k$-matching in `G` is a family of pairwise vertex-disjoint $k$-tree
subgraphs of `G`. -/
def IsGenKMatching {V : Type*} (G : SimpleGraph V) (k : ℕ) (M : Set G.Subgraph) : Prop :=
  (∀ S ∈ M, IsKTreeSubgraph G k S) ∧ M.Pairwise fun S₁ S₂ ↦ Disjoint S₁.verts S₂.verts

theorem isGenKMatching_def {V : Type*} (G : SimpleGraph V) (k : ℕ) (M : Set G.Subgraph) :
    IsGenKMatching G k M ↔
      (∀ S ∈ M, IsKTreeSubgraph G k S) ∧ M.Pairwise fun S₁ S₂ ↦ Disjoint S₁.verts S₂.verts :=
  Iff.rfl

theorem isGenKMatching_empty {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    IsGenKMatching G k ∅ :=
  ⟨fun _ h ↦ h.elim, Set.pairwise_empty _⟩

/-- The generalized $k$-matching number $\nu_k(G)$ is the maximum cardinality of a finite
generalized $k$-matching in `G`. -/
noncomputable def genKMatchingNum {V : Type*} (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ M : Set G.Subgraph, M.Finite ∧ IsGenKMatching G k M ∧ M.ncard = n}

theorem genKMatchingNum_def {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    genKMatchingNum G k =
      sSup {n : ℕ | ∃ M : Set G.Subgraph, M.Finite ∧ IsGenKMatching G k M ∧ M.ncard = n} := by
  unfold genKMatchingNum; rfl

/-- Any finite generalized $k$-matching in a finite graph uses `M.ncard * k` vertices, so
`M.ncard * k ≤ Nat.card V`. -/
theorem IsGenKMatching.ncard_mul_le_card {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    {M : Set G.Subgraph} (hMfin : M.Finite) (hM : IsGenKMatching G k M) :
    M.ncard * k ≤ Nat.card V := by
  classical
  let := hMfin.fintype
  let := Fintype.ofFinite V
  let f : M → Finset V := fun S ↦ (hM.1 S.1 S.2).finite.toFinset
  have hdisj : Pairwise fun a b : M ↦ Disjoint (f a) (f b) := by
    intro a b hab
    have hne : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
    have hd := hM.2 a.2 b.2 hne
    rw [Finset.disjoint_left]
    intro v hva hvb
    rw [Set.Finite.mem_toFinset] at hva hvb
    exact hd.le_bot ⟨hva, hvb⟩
  have hsum : (Finset.univ.biUnion f).card = ∑ a : M, (f a).card :=
    Finset.card_biUnion fun a _ b _ hab ↦ hdisj hab
  have hcard_each : ∀ a : M, (f a).card = k := fun a ↦ by
    rw [← (hM.1 a.1 a.2).ncard_eq, Set.ncard_eq_toFinset_card _ (hM.1 a.1 a.2).finite]
  have hle : (Finset.univ.biUnion f).card ≤ Nat.card V := by
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _
  rw [hsum, Finset.sum_congr rfl fun a _ ↦ hcard_each a, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, ← hMfin.card_toFinset,
    ← Set.ncard_eq_toFinset_card M hMfin] at hle
  exact hle

theorem exists_isGenKMatching_ncard_eq {V : Type*} [Finite V] (G : SimpleGraph V) {k : ℕ}
    (hk : 1 ≤ k) :
    ∃ M : Set G.Subgraph, M.Finite ∧ IsGenKMatching G k M ∧ M.ncard = genKMatchingNum G k := by
  let S : Set ℕ := {n : ℕ | ∃ M : Set G.Subgraph, M.Finite ∧ IsGenKMatching G k M ∧ M.ncard = n}
  have hne : S.Nonempty := ⟨0, ∅, Set.finite_empty, isGenKMatching_empty G k, Set.ncard_empty _⟩
  have hbdd : BddAbove S := by
    refine ⟨Nat.card V, ?_⟩
    rintro n ⟨M, hMfin, hM, rfl⟩
    exact le_trans (Nat.le_mul_of_pos_right M.ncard hk) (hM.ncard_mul_le_card hMfin)
  exact Nat.sSup_mem hne hbdd

theorem IsGenKMatching.ncard_le_genKMatchingNum {V : Type*} [Finite V] {G : SimpleGraph V}
    {k : ℕ} (hk : 1 ≤ k) {M : Set G.Subgraph} (hMfin : M.Finite) (hM : IsGenKMatching G k M) :
    M.ncard ≤ genKMatchingNum G k := by
  let S : Set ℕ := {n : ℕ | ∃ M : Set G.Subgraph, M.Finite ∧ IsGenKMatching G k M ∧ M.ncard = n}
  have hbdd : BddAbove S := by
    refine ⟨Nat.card V, ?_⟩
    rintro n ⟨M', hM'fin, hM', rfl⟩
    exact le_trans (Nat.le_mul_of_pos_right M'.ncard hk) (hM'.ncard_mul_le_card hM'fin)
  exact le_csSup hbdd ⟨M, hMfin, hM, rfl⟩

theorem genKMatchingNum_mul_le_card {V : Type*} [Finite V] (G : SimpleGraph V) {k : ℕ}
    (hk : 1 ≤ k) : genKMatchingNum G k * k ≤ Nat.card V := by
  obtain ⟨M, hMfin, hM, hcard⟩ := exists_isGenKMatching_ncard_eq G hk
  rw [← hcard]
  exact hM.ncard_mul_le_card hMfin

theorem genKMatchingNum_eq_zero_of_card_lt {V : Type*} [Finite V] (G : SimpleGraph V) {k : ℕ}
    (hk : 1 ≤ k) (hcard : Nat.card V < k) : genKMatchingNum G k = 0 := by
  have h := genKMatchingNum_mul_le_card G hk
  by_contra hne
  have hpos : 1 ≤ genKMatchingNum G k := Nat.pos_of_ne_zero hne
  have hk_le : k ≤ genKMatchingNum G k * k := Nat.le_mul_of_pos_left k hpos
  omega

theorem genKMatchingNum_mono {V : Type*} [Finite V] {G H : SimpleGraph V} (hGH : G ≤ H)
    {k : ℕ} (hk : 1 ≤ k) : genKMatchingNum G k ≤ genKMatchingNum H k := by
  obtain ⟨M, hMfin, hM, hcard⟩ := exists_isGenKMatching_ncard_eq G hk
  let M' : Set H.Subgraph := Subgraph.map (Hom.ofLE hGH) '' M
  have hM'fin : M'.Finite := hMfin.image _
  have hM' : IsGenKMatching H k M' := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨S, hS, rfl⟩
      exact (hM.1 S hS).map (Hom.ofLE hGH) Function.injective_id
    · rintro _ ⟨S₁, hS₁, rfl⟩ _ ⟨S₂, hS₂, rfl⟩ hne
      have hne' : S₁ ≠ S₂ := fun h ↦ hne (congrArg _ h)
      simpa using hM.2 hS₁ hS₂ hne'
  have hinj : Set.InjOn (Subgraph.map (Hom.ofLE hGH)) M := by
    intro S₁ hS₁ S₂ hS₂ heq
    have hdisj := hM.2 hS₁ hS₂
    by_contra hne
    have hv : S₁.verts = S₂.verts := by
      have := congrArg Subgraph.verts heq
      simpa using this
    obtain ⟨v, hv1⟩ := (hM.1 S₁ hS₁).nonempty
    exact (hdisj hne).le_bot ⟨hv1, hv ▸ hv1⟩
  calc
    genKMatchingNum G k = M.ncard := hcard.symm
    _ = M'.ncard := (hinj.ncard_image).symm
    _ ≤ genKMatchingNum H k := hM'.ncard_le_genKMatchingNum hk hM'fin

private theorem Iso.genKMatchingNum_le {A B : Type*} [Finite A] [Finite B]
    {GA : SimpleGraph A} {GB : SimpleGraph B} (f : GA ≃g GB) {k : ℕ} (hk : 1 ≤ k) :
    genKMatchingNum GA k ≤ genKMatchingNum GB k := by
  obtain ⟨M, hMfin, hM, hcard⟩ := exists_isGenKMatching_ncard_eq GA hk
  let M' : Set GB.Subgraph := Subgraph.map f.toHom '' M
  have hM'fin : M'.Finite := hMfin.image _
  have hM' : IsGenKMatching GB k M' := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨S, hS, rfl⟩
      exact (hM.1 S hS).map f.toHom f.injective
    · rintro _ ⟨S₁, hS₁, rfl⟩ _ ⟨S₂, hS₂, rfl⟩ hne
      have hne' : S₁ ≠ S₂ := fun h ↦ hne (congrArg _ h)
      simpa [Subgraph.map_verts, Set.disjoint_image_iff f.injective] using hM.2 hS₁ hS₂ hne'
  have hinj : Set.InjOn (Subgraph.map f.toHom) M := by
    intro S₁ hS₁ S₂ hS₂ heq
    by_contra hne
    have hv : f '' S₁.verts = f '' S₂.verts := by
      simpa [Subgraph.map_verts] using congrArg Subgraph.verts heq
    obtain ⟨v, hv1⟩ := (hM.1 S₁ hS₁).nonempty
    have hv2 : f v ∈ f '' S₂.verts := hv ▸ Set.mem_image_of_mem f hv1
    obtain ⟨w, hw2, hfw⟩ := hv2
    exact (hM.2 hS₁ hS₂ hne).le_bot ⟨hv1, f.injective hfw ▸ hw2⟩
  calc
    genKMatchingNum GA k = M.ncard := hcard.symm
    _ = M'.ncard := (hinj.ncard_image).symm
    _ ≤ genKMatchingNum GB k := hM'.ncard_le_genKMatchingNum hk hM'fin

theorem Iso.genKMatchingNum_eq {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} (hk : 1 ≤ k) :
    genKMatchingNum G k = genKMatchingNum H k :=
  le_antisymm (Iso.genKMatchingNum_le e hk) (Iso.genKMatchingNum_le e.symm hk)

/-- A generalized $k$-vertex cover of `G` is a vertex set `X` meeting every $k$-tree subgraph
of `G`. -/
def IsGenKVertexCover {V : Type*} (G : SimpleGraph V) (k : ℕ) (X : Set V) : Prop :=
  ∀ S : G.Subgraph, IsKTreeSubgraph G k S → (X ∩ S.verts).Nonempty

theorem isGenKVertexCover_def {V : Type*} (G : SimpleGraph V) (k : ℕ) (X : Set V) :
    IsGenKVertexCover G k X ↔ ∀ S : G.Subgraph, IsKTreeSubgraph G k S → (X ∩ S.verts).Nonempty :=
  Iff.rfl

theorem isGenKVertexCover_univ {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    IsGenKVertexCover G k Set.univ := by
  intro S hS
  rw [Set.univ_inter]
  exact hS.nonempty

/-- The generalized $k$-vertex cover number $\tau_k(G)$ is the minimum cardinality of a finite
generalized $k$-vertex cover of `G`. -/
noncomputable def genKVertexCoverNum {V : Type*} (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ X : Set V, X.Finite ∧ IsGenKVertexCover G k X ∧ X.ncard = n}

theorem genKVertexCoverNum_def {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    genKVertexCoverNum G k =
      sInf {n : ℕ | ∃ X : Set V, X.Finite ∧ IsGenKVertexCover G k X ∧ X.ncard = n} := by
  unfold genKVertexCoverNum; rfl

theorem exists_isGenKVertexCover_ncard_eq {V : Type*} [Finite V] (G : SimpleGraph V) (k : ℕ) :
    ∃ X : Set V, X.Finite ∧ IsGenKVertexCover G k X ∧ X.ncard = genKVertexCoverNum G k := by
  let S : Set ℕ := {n : ℕ | ∃ X : Set V, X.Finite ∧ IsGenKVertexCover G k X ∧ X.ncard = n}
  have hne : S.Nonempty := ⟨_, Set.univ, Set.toFinite _, isGenKVertexCover_univ G k, rfl⟩
  exact Nat.sInf_mem hne

theorem genKVertexCoverNum_le_ncard {V : Type*} {G : SimpleGraph V} {k : ℕ} {X : Set V}
    (hXfin : X.Finite) (hX : IsGenKVertexCover G k X) :
    genKVertexCoverNum G k ≤ X.ncard :=
  Nat.sInf_le ⟨X, hXfin, hX, rfl⟩

/-- Weak duality: $\nu_k(G) \le \tau_k(G)$ for every finite graph `G`. -/
theorem genKMatchingNum_le_genKVertexCoverNum {V : Type*} [Finite V] (G : SimpleGraph V)
    {k : ℕ} (hk : 1 ≤ k) : genKMatchingNum G k ≤ genKVertexCoverNum G k := by
  obtain ⟨M, hMfin, hM, hMcard⟩ := exists_isGenKMatching_ncard_eq G hk
  obtain ⟨X, hXfin, hX, hXcard⟩ := exists_isGenKVertexCover_ncard_eq G k
  rw [← hMcard, ← hXcard]
  classical
  let := hMfin.fintype
  let := hXfin.fintype
  have hhit : ∀ S ∈ M, ∃ x ∈ X, x ∈ S.verts := fun S hS ↦ by
    obtain ⟨x, hxX, hxS⟩ := hX S (hM.1 S hS)
    exact ⟨x, hxX, hxS⟩
  choose f hfX hfS using fun S : M ↦ hhit S.1 S.2
  have hinj : Function.Injective f := by
    intro S₁ S₂ heq
    by_contra hne
    have hne' : S₁.1 ≠ S₂.1 := fun h ↦ hne (Subtype.ext h)
    have hdisj := hM.2 S₁.2 S₂.2 hne'
    exact hdisj.le_bot ⟨hfS S₁, heq ▸ hfS S₂⟩
  calc
    M.ncard = Fintype.card M := by rw [Set.ncard_eq_toFinset_card M hMfin, Set.Finite.card_toFinset]
    _ ≤ Fintype.card hXfin.toFinset := by
      refine Fintype.card_le_of_injective (fun S ↦ ⟨f S, ?_⟩)
        (fun a b h ↦ hinj (congrArg Subtype.val h))
      exact (Set.Finite.mem_toFinset hXfin).mpr (hfX S)
    _ = X.ncard := by rw [Set.ncard_eq_toFinset_card X hXfin, Fintype.card_coe]

theorem genKVertexCoverNum_mono {V : Type*} [Finite V] {G H : SimpleGraph V} (hGH : G ≤ H)
    (k : ℕ) : genKVertexCoverNum G k ≤ genKVertexCoverNum H k := by
  obtain ⟨X, hXfin, hX, hXcard⟩ := exists_isGenKVertexCover_ncard_eq H k
  rw [← hXcard]
  refine genKVertexCoverNum_le_ncard hXfin fun S hS ↦ ?_
  simpa using hX (S.map (Hom.ofLE hGH)) (hS.map (Hom.ofLE hGH) Function.injective_id)

private theorem Iso.genKVertexCoverNum_le {A B : Type*} [Finite B]
    {GA : SimpleGraph A} {GB : SimpleGraph B} (f : GA ≃g GB) (k : ℕ) :
    genKVertexCoverNum GA k ≤ genKVertexCoverNum GB k := by
  obtain ⟨X, hXfin, hX, hXcard⟩ := exists_isGenKVertexCover_ncard_eq GB k
  let X' : Set A := f.symm '' X
  have hX'fin : X'.Finite := hXfin.image _
  have hX' : IsGenKVertexCover GA k X' := by
    intro S hS
    obtain ⟨w, hwX, hwS⟩ := hX (S.map f.toHom) (hS.map f.toHom f.injective)
    obtain ⟨v, hvS, rfl⟩ := hwS
    exact ⟨v, ⟨f v, hwX, f.symm_apply_apply v⟩, hvS⟩
  calc
    genKVertexCoverNum GA k ≤ X'.ncard := genKVertexCoverNum_le_ncard hX'fin hX'
    _ = X.ncard := Set.ncard_image_of_injective X f.symm.injective
    _ = genKVertexCoverNum GB k := hXcard

theorem Iso.genKVertexCoverNum_eq {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    genKVertexCoverNum G k = genKVertexCoverNum H k :=
  le_antisymm (Iso.genKVertexCoverNum_le e k) (Iso.genKVertexCoverNum_le e.symm k)

/-- A vertex set `X` is a generalized $k$-vertex cover if and only if every connected component
of `G - X` has fewer than `k` vertices (Section 2, line 139). -/
theorem isGenKVertexCover_iff_forall_component_ncard_lt {V : Type*} [Finite V]
    (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) (X : Set V) :
    IsGenKVertexCover G k X ↔
      ∀ C : (G.induce Xᶜ).ConnectedComponent, C.supp.ncard < k := by
  constructor
  · intro hX C
    by_contra hge
    push Not at hge
    let Gc := C.toSimpleGraph
    have hconn : Gc.Connected := C.connected_toSimpleGraph
    have hcard_eq : Nat.card ↥C = C.supp.ncard := by
      have : (↥C) = (↥C.supp) := rfl
      rw [this, Nat.card_coe_set_eq]
    have hkC : k ≤ Nat.card ↥C := by
      rw [hcard_eq]
      exact hge
    obtain ⟨S, hS⟩ := exists_isKTreeSubgraph_of_connected Gc hconn hk hkC
    let incl : Gc →g G :=
      (Embedding.induce (Xᶜ : Set V)).toHom.comp C.toSimpleGraph_hom
    have hinj : Function.Injective incl :=
      Subtype.coe_injective.comp Subtype.coe_injective
    have hS' : IsKTreeSubgraph G k (S.map incl) := hS.map incl hinj
    obtain ⟨v, hvX, hvS'⟩ := hX (S.map incl) hS'
    obtain ⟨w, _, rfl⟩ := hvS'
    exact w.1.2 hvX
  · intro hC S hS
    by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    have hsub : S.verts ⊆ Xᶜ := by
      intro v hv hvX
      exact Set.eq_empty_iff_forall_notMem.mp hdisj v ⟨hvX, hv⟩
    let S₀ : (G.induce Xᶜ).Subgraph :=
      { verts := {v : ↥Xᶜ | v.1 ∈ S.verts}
        Adj := fun u v ↦ S.Adj u.1 v.1
        adj_sub := fun h ↦ S.adj_sub h
        edge_vert := fun h ↦ S.edge_vert h
        symm := ⟨fun _ _ h ↦ S.adj_symm h⟩ }
    have hIso : S.coe ≃g S₀.coe :=
      { toFun := fun v ↦ ⟨⟨v.1, hsub v.2⟩, v.2⟩
        invFun := fun v ↦ ⟨v.1.1, v.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    have hS₀tree : S₀.coe.IsTree := hIso.symm.isTree_iff.mpr hS.isTree
    obtain ⟨v₀⟩ := hS₀tree.connected.nonempty
    let C := (G.induce Xᶜ).connectedComponentMk v₀.1
    have hsubC : S₀.verts ⊆ C.supp := by
      intro w hw
      have hreach : S₀.coe.Reachable v₀ ⟨w, hw⟩ := hS₀tree.connected v₀ ⟨w, hw⟩
      have hreach' : (G.induce Xᶜ).Reachable v₀.1 w :=
        hreach.map S₀.hom
      rw [ConnectedComponent.mem_supp_iff]
      exact (ConnectedComponent.eq.mpr hreach').symm
    have hcard_S₀ : S₀.verts.ncard = k := by
      have himg : Subtype.val '' S₀.verts = S.verts := by
        ext v
        simp only [Set.mem_image, Subtype.exists, Set.mem_ofPred_eq, exists_and_right,
          exists_eq_right, S₀]
        exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨hsub hv, hv⟩⟩
      have hcardS := hS.ncard_eq
      rw [← himg, Set.ncard_image_of_injective _ Subtype.coe_injective] at hcardS
      exact hcardS
    have hle := Set.ncard_le_ncard hsubC (Set.toFinite C.supp)
    have hlt := hC C
    omega

/-- The class $\mathcal{J}_k$ of graphs `G` such that $\nu_k(H) = \tau_k(H)$ for every induced
subgraph `H` of `G` (Section 1, line 126). -/
def InClassJ {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ S : Set V, genKMatchingNum (G.induce S) k = genKVertexCoverNum (G.induce S) k

theorem inClassJ_def {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    InClassJ G k ↔
      ∀ S : Set V, genKMatchingNum (G.induce S) k = genKVertexCoverNum (G.induce S) k :=
  Iff.rfl

theorem InClassJ.genKMatchingNum_eq {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : 1 ≤ k) (hG : InClassJ G k) :
    genKMatchingNum G k = genKVertexCoverNum G k := by
  let e : G.induce Set.univ ≃g G :=
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, Set.mem_univ v⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  rw [← Iso.genKMatchingNum_eq e hk, ← Iso.genKVertexCoverNum_eq e]
  exact hG Set.univ

/-- $\mathcal{J}_k$ is hereditary under taking induced subgraphs. -/
theorem InClassJ.induce {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (hG : InClassJ G k) (S : Set V) : InClassJ (G.induce S) k := by
  intro T
  let e : (G.induce S).induce T ≃g G.induce (Subtype.val '' T) :=
    { toFun := fun v ↦ ⟨v.1.1, ⟨v.1, v.2, rfl⟩⟩
      invFun := fun v ↦ ⟨⟨v.1, v.2.choose_spec.2 ▸ v.2.choose.2⟩, by
        have h : v.2.choose = ⟨v.1, v.2.choose_spec.2 ▸ v.2.choose.2⟩ :=
          Subtype.ext v.2.choose_spec.2
        exact h ▸ v.2.choose_spec.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {a b} ↦ by
        change G.Adj a.1.1 b.1.1 ↔ G.Adj a.1.1 b.1.1
        rfl }
  rw [Iso.genKMatchingNum_eq e hk, Iso.genKVertexCoverNum_eq e]
  exact hG (Subtype.val '' T)

private theorem Iso.inClassJ_of {A B : Type*} [Finite A]
    {GA : SimpleGraph A} {GB : SimpleGraph B} (f : GA ≃g GB) {k : ℕ} (hk : 1 ≤ k)
    (hGB : InClassJ GB k) : InClassJ GA k := by
  intro S
  let eS : GA.induce S ≃g GB.induce (f '' S) :=
    { toFun := fun v ↦ ⟨f v.1, ⟨v.1, v.2, rfl⟩⟩
      invFun := fun w ↦ ⟨w.2.choose, w.2.choose_spec.1⟩
      left_inv := fun v ↦ by
        apply Subtype.ext
        exact f.injective (Classical.choose_spec (⟨v.1, v.2, rfl⟩ :
          ∃ a ∈ S, f a = f v.1)).2
      right_inv := fun w ↦ by
        apply Subtype.ext
        exact w.2.choose_spec.2
      map_rel_iff' := fun {a b} ↦ f.map_rel_iff }
  rw [Iso.genKMatchingNum_eq eS hk, Iso.genKVertexCoverNum_eq eS]
  exact hGB (f '' S)

theorem Iso.inClassJ_iff {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} (hk : 1 ≤ k) :
    InClassJ G k ↔ InClassJ H k :=
  ⟨fun hG ↦ Iso.inClassJ_of e.symm hk hG, fun hH ↦ Iso.inClassJ_of e hk hH⟩

/-- Every $k$-tree subgraph of `G` has its vertex set contained in a single connected component
of `G`. -/
theorem IsKTreeSubgraph.verts_subset_connectedComponent_supp {V : Type*} {G : SimpleGraph V}
    {k : ℕ} {S : G.Subgraph} (hS : IsKTreeSubgraph G k S) (C : G.ConnectedComponent)
    (hne : (S.verts ∩ C.supp).Nonempty) : S.verts ⊆ C.supp := by
  obtain ⟨v, hvS, hvC⟩ := hne
  intro w hwS
  have hreach : S.coe.Reachable ⟨v, hvS⟩ ⟨w, hwS⟩ := hS.isTree.connected ⟨v, hvS⟩ ⟨w, hwS⟩
  have hreachG : G.Reachable v w := hreach.map S.hom
  rw [ConnectedComponent.mem_supp_iff] at hvC ⊢
  rw [← hvC]
  exact (ConnectedComponent.eq.mpr hreachG).symm

private lemma disjoint_supp_of_ne {V : Type*} {G : SimpleGraph V}
    {C₁ C₂ : G.ConnectedComponent} (hC : C₁ ≠ C₂) : Disjoint C₁.supp C₂.supp :=
  Set.disjoint_left.mpr fun v hv₁ hv₂ ↦
    hC (by rw [← (C₁.mem_supp_iff v).mp hv₁, ← (C₂.mem_supp_iff v).mp hv₂])

/-- Additivity of `genKMatchingNum` and `genKVertexCoverNum` over connected components of `G`. -/
theorem genKMatchingNum_eq_sum_connectedComponent {V : Type*} [Finite V] (G : SimpleGraph V)
    {k : ℕ} (hk : 1 ≤ k) :
    genKMatchingNum G k =
      ∑ᶠ C : G.ConnectedComponent, genKMatchingNum (G.induce C.supp) k := by
  classical
  let := Fintype.ofFinite V
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  apply le_antisymm
  · obtain ⟨M, hMfin, hM, hcard⟩ := exists_isGenKMatching_ncard_eq G hk
    rw [← hcard]
    have hMcomp : ∀ C : G.ConnectedComponent,
        (M ∩ {S | S.verts ⊆ C.supp}).ncard ≤ genKMatchingNum (G.induce C.supp) k := by
      intro C
      let toComp : G.Subgraph → (G.induce C.supp).Subgraph := fun S ↦
        { verts := {v : C.supp | v.1 ∈ S.verts}
          Adj := fun u v ↦ S.Adj u.1 v.1
          adj_sub := fun h ↦ S.adj_sub h
          edge_vert := fun h ↦ S.edge_vert h
          symm := ⟨fun _ _ h ↦ S.adj_symm h⟩ }
      let MC' : Set (G.induce C.supp).Subgraph := toComp '' (M ∩ {S | S.verts ⊆ C.supp})
      have hMC'fin : MC'.Finite := (hMfin.inter_of_left _).image _
      have hinj : Set.InjOn toComp (M ∩ {S | S.verts ⊆ C.supp}) := by
        intro S₁ h₁ S₂ h₂ heq
        by_contra hne
        have hv : (toComp S₁).verts = (toComp S₂).verts := congrArg Subgraph.verts heq
        obtain ⟨v, hv1⟩ := (hM.1 S₁ h₁.1).nonempty
        have hvC : v ∈ C.supp := h₁.2 hv1
        have hv2 : (⟨v, hvC⟩ : C.supp) ∈ (toComp S₂).verts := hv ▸ hv1
        exact (hM.2 h₁.1 h₂.1 hne).le_bot ⟨hv1, hv2⟩
      have hMC' : IsGenKMatching (G.induce C.supp) k MC' := by
        refine ⟨?_, ?_⟩
        · rintro _ ⟨S, ⟨hSM, hSC⟩, rfl⟩
          have hfin : (toComp S).verts.Finite := Set.toFinite _
          have hIso : S.coe ≃g (toComp S).coe :=
            { toFun := fun v ↦ ⟨⟨v.1, hSC v.2⟩, v.2⟩
              invFun := fun v ↦ ⟨v.1.1, v.2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl
              map_rel_iff' := Iff.rfl }
          have hcardS : (toComp S).verts.ncard = k := by
            have himg : Subtype.val '' (toComp S).verts = S.verts := by
              ext x
              simp only [Set.mem_image, Subtype.exists, Set.mem_ofPred_eq, exists_and_right,
                exists_eq_right, toComp]
              exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hSC h, h⟩⟩
            have hMcardS := (hM.1 S hSM).ncard_eq
            rw [← himg, Set.ncard_image_of_injective _ Subtype.coe_injective] at hMcardS
            exact hMcardS
          exact ⟨hfin, hcardS, hIso.symm.isTree_iff.mpr (hM.1 S hSM).isTree⟩
        · rintro _ ⟨S₁, h₁, rfl⟩ _ ⟨S₂, h₂, rfl⟩ hne
          have hne' : S₁ ≠ S₂ := fun h ↦ hne (congrArg toComp h)
          rw [Set.disjoint_left]
          intro v hv₁ hv₂
          exact (hM.2 h₁.1 h₂.1 hne').le_bot ⟨hv₁, hv₂⟩
      calc
        (M ∩ {S | S.verts ⊆ C.supp}).ncard = MC'.ncard := (hinj.ncard_image).symm
        _ ≤ genKMatchingNum (G.induce C.supp) k := hMC'.ncard_le_genKMatchingNum hk hMC'fin
    let := hMfin.fintype
    have hpart : M.ncard = ∑ C : G.ConnectedComponent, (M ∩ {S | S.verts ⊆ C.supp}).ncard := by
      have hsub : ∀ S ∈ M, ∃! C : G.ConnectedComponent, S.verts ⊆ C.supp := by
        intro S hS
        obtain ⟨v, hv⟩ := (hM.1 S hS).nonempty
        refine ⟨G.connectedComponentMk v, ?_, ?_⟩
        · exact (hM.1 S hS).verts_subset_connectedComponent_supp _ ⟨v, hv, rfl⟩
        · intro C' hC'
          have hvC' := hC' hv
          rw [ConnectedComponent.mem_supp_iff] at hvC'
          exact hvC'.symm
      rw [Set.ncard_eq_toFinset_card M hMfin, Set.Finite.card_toFinset]
      have hcard_eq : Fintype.card M = ∑ C : G.ConnectedComponent,
          Fintype.card {S : M // S.1.verts ⊆ C.supp} := by
        rw [← Fintype.card_sigma]
        refine Fintype.card_congr ?_
        exact
          { toFun := fun S ↦ ⟨(hsub S.1 S.2).choose, ⟨S, (hsub S.1 S.2).choose_spec.1⟩⟩
            invFun := fun ⟨_, ⟨S, _⟩⟩ ↦ S
            left_inv := fun _ ↦ rfl
            right_inv := fun ⟨C, ⟨S, hSC⟩⟩ ↦ by
              have hCeq := (hsub S.1 S.2).choose_spec.2 C hSC
              subst hCeq
              rfl }
      rw [hcard_eq]
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      let := (hMfin.inter_of_left {S | S.verts ⊆ C.supp}).fintype
      rw [Set.ncard_eq_toFinset_card _ (hMfin.inter_of_left _), Set.Finite.card_toFinset]
      refine Fintype.card_congr ?_
      exact
        { toFun := fun ⟨⟨S, hS⟩, hSC⟩ ↦ ⟨S, ⟨hS, hSC⟩⟩
          invFun := fun ⟨S, ⟨hS, hSC⟩⟩ ↦ ⟨⟨S, hS⟩, hSC⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    rw [hpart]
    exact Finset.sum_le_sum fun C _ ↦ hMcomp C
  · choose MC hMCfin hMC hMCcard using fun C : G.ConnectedComponent ↦
      exists_isGenKMatching_ncard_eq (G.induce C.supp) hk
    let liftSubgraph : ∀ C : G.ConnectedComponent, (G.induce C.supp).Subgraph → G.Subgraph :=
      fun C S ↦ S.map (Embedding.induce C.supp).toHom
    let M : Set G.Subgraph := ⋃ C : G.ConnectedComponent, liftSubgraph C '' MC C
    have hMfin : M.Finite := Set.finite_iUnion fun C ↦ (hMCfin C).image _
    have hM : IsGenKMatching G k M := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨_, ⟨C, rfl⟩, S, hS, rfl⟩
        exact ((hMC C).1 S hS).map (Embedding.induce C.supp).toHom Subtype.coe_injective
      · rintro _ ⟨_, ⟨C₁, rfl⟩, S₁, hS₁, rfl⟩ _ ⟨_, ⟨C₂, rfl⟩, S₂, hS₂, rfl⟩ hne
        by_cases hC : C₁ = C₂
        · subst hC
          have hne' : S₁ ≠ S₂ := fun h ↦ hne (congrArg (liftSubgraph C₁) h)
          rw [Set.disjoint_left]
          intro v hv₁ hv₂
          obtain ⟨w₁, hw₁, rfl⟩ := hv₁
          obtain ⟨w₂, hw₂, heq⟩ := hv₂
          exact ((hMC C₁).2 hS₁ hS₂ hne').le_bot ⟨hw₁, Subtype.ext heq.symm ▸ hw₂⟩
        · rw [Set.disjoint_left]
          intro v hv₁ hv₂
          obtain ⟨w₁, _, rfl⟩ := hv₁
          obtain ⟨w₂, _, heq⟩ := hv₂
          have heq' : w₂.1 = w₁.1 := heq
          exact (disjoint_supp_of_ne hC).le_bot ⟨w₁.2, heq' ▸ w₂.2⟩
    have hcardM : M.ncard = ∑ C : G.ConnectedComponent, (MC C).ncard := by
      have hdisj : Pairwise fun C₁ C₂ : G.ConnectedComponent ↦
          Disjoint (liftSubgraph C₁ '' MC C₁) (liftSubgraph C₂ '' MC C₂) := by
        intro C₁ C₂ hne
        rw [Set.disjoint_left]
        rintro _ ⟨S₁, hS₁, rfl⟩ ⟨S₂, hS₂, heq⟩
        have hverts : (liftSubgraph C₁ S₁).verts = (liftSubgraph C₂ S₂).verts :=
          congrArg Subgraph.verts heq.symm
        obtain ⟨v, hv⟩ := ((hMC C₁).1 S₁ hS₁).nonempty
        have hv1 : v.1 ∈ (liftSubgraph C₁ S₁).verts := ⟨v, hv, rfl⟩
        rw [hverts] at hv1
        obtain ⟨w, _, heqw⟩ := hv1
        have heqw' : w.1 = v.1 := heqw
        exact (disjoint_supp_of_ne hne).le_bot ⟨v.2, heqw' ▸ w.2⟩
      have hinj : ∀ C : G.ConnectedComponent, Set.InjOn (liftSubgraph C) (MC C) := by
        intro C S₁ hS₁ S₂ hS₂ heq
        by_contra hne
        have hverts : (liftSubgraph C S₁).verts = (liftSubgraph C S₂).verts :=
          congrArg Subgraph.verts heq
        obtain ⟨v, hv⟩ := ((hMC C).1 S₁ hS₁).nonempty
        have hv1 : v.1 ∈ (liftSubgraph C S₁).verts := ⟨v, hv, rfl⟩
        rw [hverts] at hv1
        obtain ⟨w, hw2, heqw⟩ := hv1
        have hvw : v = w := Subtype.ext heqw.symm
        exact ((hMC C).2 hS₁ hS₂ hne).le_bot ⟨hv, hvw ▸ hw2⟩
      rw [Set.ncard_iUnion_of_finite (fun C ↦ (hMCfin C).image _) hdisj,
        finsum_eq_sum_of_fintype]
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      exact (hinj C).ncard_image
    calc
      ∑ C : G.ConnectedComponent, genKMatchingNum (G.induce C.supp) k =
          ∑ C : G.ConnectedComponent, (MC C).ncard :=
        Finset.sum_congr rfl fun C _ ↦ (hMCcard C).symm
      _ = M.ncard := hcardM.symm
      _ ≤ genKMatchingNum G k := hM.ncard_le_genKMatchingNum hk hMfin

theorem genKVertexCoverNum_eq_sum_connectedComponent {V : Type*} [Finite V] (G : SimpleGraph V)
    (k : ℕ) :
    genKVertexCoverNum G k =
      ∑ᶠ C : G.ConnectedComponent, genKVertexCoverNum (G.induce C.supp) k := by
  classical
  let := Fintype.ofFinite V
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  apply le_antisymm
  · choose XC hXCfin hXC hXCcard using fun C : G.ConnectedComponent ↦
      exists_isGenKVertexCover_ncard_eq (G.induce C.supp) k
    let X : Set V := ⋃ C : G.ConnectedComponent, Subtype.val '' XC C
    have hXfin : X.Finite := Set.finite_iUnion fun C ↦ (hXCfin C).image _
    have hX : IsGenKVertexCover G k X := by
      intro S hS
      obtain ⟨v, hvS⟩ := hS.nonempty
      let C := G.connectedComponentMk v
      have hSC : S.verts ⊆ C.supp := hS.verts_subset_connectedComponent_supp C ⟨v, hvS, rfl⟩
      let SC : (G.induce C.supp).Subgraph :=
        { verts := {w : C.supp | w.1 ∈ S.verts}
          Adj := fun u w ↦ S.Adj u.1 w.1
          adj_sub := fun h ↦ S.adj_sub h
          edge_vert := fun h ↦ S.edge_vert h
          symm := ⟨fun _ _ h ↦ S.adj_symm h⟩ }
      have hIso : S.coe ≃g SC.coe :=
        { toFun := fun w ↦ ⟨⟨w.1, hSC w.2⟩, w.2⟩
          invFun := fun w ↦ ⟨w.1.1, w.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := Iff.rfl }
      have hSCcard : SC.verts.ncard = k := by
        have himg : Subtype.val '' SC.verts = S.verts := by
          ext x
          simp only [Set.mem_image, Subtype.exists, Set.mem_ofPred_eq, exists_and_right,
            exists_eq_right, SC]
          exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hSC h, h⟩⟩
        have hScard := hS.ncard_eq
        rw [← himg, Set.ncard_image_of_injective _ Subtype.coe_injective] at hScard
        exact hScard
      have hSCtree : IsKTreeSubgraph (G.induce C.supp) k SC :=
        ⟨Set.toFinite _, hSCcard, hIso.symm.isTree_iff.mpr hS.isTree⟩
      obtain ⟨w, hwXC, hwSC⟩ := hXC C SC hSCtree
      refine ⟨w.1, Set.mem_iUnion.mpr ⟨C, w, hwXC, rfl⟩, hwSC⟩
    have hcardX : X.ncard = ∑ C : G.ConnectedComponent, (XC C).ncard := by
      have hdisj : Pairwise fun C₁ C₂ : G.ConnectedComponent ↦
          Disjoint (Subtype.val '' XC C₁) (Subtype.val '' XC C₂) := by
        intro C₁ C₂ hne
        rw [Set.disjoint_left]
        rintro _ ⟨w₁, _, rfl⟩ ⟨w₂, _, heq⟩
        exact (disjoint_supp_of_ne hne).le_bot ⟨w₁.2, heq ▸ w₂.2⟩
      rw [Set.ncard_iUnion_of_finite (fun C ↦ (hXCfin C).image _) hdisj,
        finsum_eq_sum_of_fintype]
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      exact Set.ncard_image_of_injective _ Subtype.coe_injective
    calc
      genKVertexCoverNum G k ≤ X.ncard := genKVertexCoverNum_le_ncard hXfin hX
      _ = ∑ C : G.ConnectedComponent, (XC C).ncard := hcardX
      _ = ∑ C : G.ConnectedComponent, genKVertexCoverNum (G.induce C.supp) k :=
        Finset.sum_congr rfl fun C _ ↦ hXCcard C
  · obtain ⟨X, hXfin, hX, hXcard⟩ := exists_isGenKVertexCover_ncard_eq G k
    have hXC : ∀ C : G.ConnectedComponent,
        genKVertexCoverNum (G.induce C.supp) k ≤ (X ∩ C.supp).ncard := by
      intro C
      let XC : Set C.supp := {w : C.supp | w.1 ∈ X}
      have hXCfin : XC.Finite := Set.toFinite _
      have hXCcov : IsGenKVertexCover (G.induce C.supp) k XC := by
        intro S hS
        obtain ⟨v, hvX, hvS⟩ := hX (S.map (Embedding.induce C.supp).toHom)
          (hS.map (Embedding.induce C.supp).toHom Subtype.coe_injective)
        obtain ⟨w, hwS, rfl⟩ := hvS
        exact ⟨w, hvX, hwS⟩
      have hcard_eq : XC.ncard = (X ∩ C.supp).ncard := by
        have himg : Subtype.val '' XC = X ∩ C.supp := by
          ext v
          simp only [Set.mem_image, Subtype.exists, Set.mem_ofPred_eq, exists_and_right,
            exists_eq_right, Set.mem_inter_iff, XC]
          exact ⟨fun ⟨hvC, hvX⟩ ↦ ⟨hvX, hvC⟩, fun ⟨hvX, hvC⟩ ↦ ⟨hvC, hvX⟩⟩
        rw [← himg, Set.ncard_image_of_injective _ Subtype.coe_injective]
      rw [← hcard_eq]
      exact genKVertexCoverNum_le_ncard hXCfin hXCcov
    have hsum : (∑ C : G.ConnectedComponent, (X ∩ C.supp).ncard) ≤ X.ncard := by
      have hdisj : Pairwise fun C₁ C₂ : G.ConnectedComponent ↦
          Disjoint (X ∩ C₁.supp) (X ∩ C₂.supp) := by
        intro C₁ C₂ hne
        exact (disjoint_supp_of_ne hne).mono Set.inter_subset_right Set.inter_subset_right
      rw [← finsum_eq_sum_of_fintype,
        ← Set.ncard_iUnion_of_finite (fun C ↦ Set.toFinite _) hdisj]
      exact Set.ncard_le_ncard (Set.iUnion_subset fun _ ↦ Set.inter_subset_left) hXfin
    calc
      ∑ C : G.ConnectedComponent, genKVertexCoverNum (G.induce C.supp) k ≤
          ∑ C : G.ConnectedComponent, (X ∩ C.supp).ncard :=
        Finset.sum_le_sum fun C _ ↦ hXC C
      _ ≤ X.ncard := hsum
      _ = genKVertexCoverNum G k := hXcard

theorem inClassJ_iff_forall_component {V : Type*} [Finite V] (G : SimpleGraph V)
    {k : ℕ} (hk : 1 ≤ k) :
    InClassJ G k ↔ ∀ C : G.ConnectedComponent, InClassJ (G.induce C.supp) k := by
  constructor
  · intro hG C
    exact hG.induce hk C.supp
  · intro hC S
    rw [genKMatchingNum_eq_sum_connectedComponent _ hk,
      genKVertexCoverNum_eq_sum_connectedComponent _ k]
    refine finsum_congr fun D ↦ ?_
    obtain ⟨v, hvD⟩ := D.nonempty_supp
    let C := G.connectedComponentMk v.1
    have hDsub : Subtype.val '' D.supp ⊆ C.supp := by
      rintro x ⟨w, hwD, rfl⟩
      have hreachS : (G.induce S).Reachable v w := by
        rw [← ConnectedComponent.eq]
        have h1 := (D.mem_supp_iff v).mp hvD
        have h2 := (D.mem_supp_iff w).mp hwD
        exact h1.trans h2.symm
      have hreachG : G.Reachable v.1 w.1 := hreachS.map (Embedding.induce S).toHom
      rw [ConnectedComponent.mem_supp_iff]
      exact (ConnectedComponent.eq.mpr hreachG).symm
    let T : Set C.supp := {x : C.supp | x.1 ∈ Subtype.val '' D.supp}
    have e : (G.induce S).induce D.supp ≃g (G.induce C.supp).induce T :=
      { toFun := fun x ↦ ⟨⟨x.1.1, hDsub ⟨x.1, x.2, rfl⟩⟩, ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y ↦ ⟨⟨y.1.1, by
          obtain ⟨z, _, hz⟩ := y.2
          exact hz ▸ z.2⟩, by
          obtain ⟨z, hzD, hz⟩ := y.2
          have hzx : z = ⟨y.1.1, hz ▸ z.2⟩ := Subtype.ext hz
          exact hzx ▸ hzD⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    rw [Iso.genKMatchingNum_eq e hk, Iso.genKVertexCoverNum_eq e]
    exact hC C T

/-- `IsTio G B k H` states that the induced subgraph `G[B]` is obtained from the multigraph
`H : Graph V β` by the $k$-tree insertion operation $\mathrm{Tio}_k(H)$ (Section 2, lines 142–151).
Each edge `e ∈ E(H)` is replaced by a connected vertex-disjoint piece `pieces e` of `k - 1`
vertices attached to the endpoints `(ep e).1, (ep e).2` of `e` via `(att e).1, (att e).2`
(distinct when `e` is a loop). -/
def IsTio {V β : Type*} (G : SimpleGraph V) (B : Set V) (k : ℕ) (H : Graph V β) : Prop :=
  V(H) ⊆ B ∧
  ∃ (pieces : E(H) → Set V) (ep : E(H) → V × V) (att : E(H) → V × V),
    (∀ e, pieces e ⊆ B \ V(H)) ∧
    (∀ e, (pieces e).Finite ∧ (pieces e).ncard = k - 1) ∧
    (∀ e, (G.induce (pieces e)).Connected) ∧
    (Pairwise fun e₁ e₂ ↦ Disjoint (pieces e₁) (pieces e₂)) ∧
    (⋃ e, pieces e) = B \ V(H) ∧
    (∀ e, H.IsLink e.1 (ep e).1 (ep e).2) ∧
    (∀ e, (att e).1 ∈ pieces e ∧ (att e).2 ∈ pieces e) ∧
    (∀ e, (ep e).1 = (ep e).2 → (att e).1 ≠ (att e).2) ∧
    (∀ e w, w ∈ V(H) → ∀ z ∈ pieces e,
      G.Adj w z ↔ (w = (ep e).1 ∧ z = (att e).1) ∨ (w = (ep e).2 ∧ z = (att e).2)) ∧
    (∀ u ∈ V(H), ∀ v ∈ V(H), ¬ G.Adj u v) ∧
    (∀ e₁ e₂, e₁ ≠ e₂ → ∀ z₁ ∈ pieces e₁, ∀ z₂ ∈ pieces e₂, ¬ G.Adj z₁ z₂)

theorem isTio_def {V β : Type*} (G : SimpleGraph V) (B : Set V) (k : ℕ) (H : Graph V β) :
    IsTio G B k H ↔
      V(H) ⊆ B ∧
      ∃ (pieces : E(H) → Set V) (ep : E(H) → V × V) (att : E(H) → V × V),
        (∀ e, pieces e ⊆ B \ V(H)) ∧
        (∀ e, (pieces e).Finite ∧ (pieces e).ncard = k - 1) ∧
        (∀ e, (G.induce (pieces e)).Connected) ∧
        (Pairwise fun e₁ e₂ ↦ Disjoint (pieces e₁) (pieces e₂)) ∧
        (⋃ e, pieces e) = B \ V(H) ∧
        (∀ e, H.IsLink e.1 (ep e).1 (ep e).2) ∧
        (∀ e, (att e).1 ∈ pieces e ∧ (att e).2 ∈ pieces e) ∧
        (∀ e, (ep e).1 = (ep e).2 → (att e).1 ≠ (att e).2) ∧
        (∀ e w, w ∈ V(H) → ∀ z ∈ pieces e,
          G.Adj w z ↔ (w = (ep e).1 ∧ z = (att e).1) ∨ (w = (ep e).2 ∧ z = (att e).2)) ∧
        (∀ u ∈ V(H), ∀ v ∈ V(H), ¬ G.Adj u v) ∧
        (∀ e₁ e₂, e₁ ≠ e₂ → ∀ z₁ ∈ pieces e₁, ∀ z₂ ∈ pieces e₂, ¬ G.Adj z₁ z₂) :=
  Iff.rfl

/-- `IsSub G B k H` states that `G[B]` is the $k$-subdivision $\mathrm{Sub}_k(H)$ of the
multigraph `H` (Section 2, line 151): each inserted graph on `pieces e` is a path of order
`k - 1` whose two endpoints are `(att e).1` and `(att e).2`. -/
def IsSub {V β : Type*} (G : SimpleGraph V) (B : Set V) (k : ℕ) (H : Graph V β) : Prop :=
  3 ≤ k ∧
  V(H) ⊆ B ∧
  ∃ (pieces : E(H) → Set V) (ep : E(H) → V × V) (att : E(H) → V × V),
    (∀ e, pieces e ⊆ B \ V(H)) ∧
    (∀ e, (pieces e).Finite ∧ (pieces e).ncard = k - 1) ∧
    (∀ e, ∃ (φ : G.induce (pieces e) ≃g pathGraph (k - 1))
      (h1 : (att e).1 ∈ pieces e) (h2 : (att e).2 ∈ pieces e),
      (φ ⟨(att e).1, h1⟩).1 = 0 ∧ (φ ⟨(att e).2, h2⟩).1 = k - 2) ∧
    (Pairwise fun e₁ e₂ ↦ Disjoint (pieces e₁) (pieces e₂)) ∧
    (⋃ e, pieces e) = B \ V(H) ∧
    (∀ e, H.IsLink e.1 (ep e).1 (ep e).2) ∧
    (∀ e w, w ∈ V(H) → ∀ z ∈ pieces e,
      G.Adj w z ↔ (w = (ep e).1 ∧ z = (att e).1) ∨ (w = (ep e).2 ∧ z = (att e).2)) ∧
    (∀ u ∈ V(H), ∀ v ∈ V(H), ¬ G.Adj u v) ∧
    (∀ e₁ e₂, e₁ ≠ e₂ → ∀ z₁ ∈ pieces e₁, ∀ z₂ ∈ pieces e₂, ¬ G.Adj z₁ z₂)

theorem isSub_def {V β : Type*} (G : SimpleGraph V) (B : Set V) (k : ℕ) (H : Graph V β) :
    IsSub G B k H ↔
      3 ≤ k ∧
      V(H) ⊆ B ∧
      ∃ (pieces : E(H) → Set V) (ep : E(H) → V × V) (att : E(H) → V × V),
        (∀ e, pieces e ⊆ B \ V(H)) ∧
        (∀ e, (pieces e).Finite ∧ (pieces e).ncard = k - 1) ∧
        (∀ e, ∃ (φ : G.induce (pieces e) ≃g pathGraph (k - 1))
          (h1 : (att e).1 ∈ pieces e) (h2 : (att e).2 ∈ pieces e),
          (φ ⟨(att e).1, h1⟩).1 = 0 ∧ (φ ⟨(att e).2, h2⟩).1 = k - 2) ∧
        (Pairwise fun e₁ e₂ ↦ Disjoint (pieces e₁) (pieces e₂)) ∧
        (⋃ e, pieces e) = B \ V(H) ∧
        (∀ e, H.IsLink e.1 (ep e).1 (ep e).2) ∧
        (∀ e w, w ∈ V(H) → ∀ z ∈ pieces e,
          G.Adj w z ↔ (w = (ep e).1 ∧ z = (att e).1) ∨ (w = (ep e).2 ∧ z = (att e).2)) ∧
        (∀ u ∈ V(H), ∀ v ∈ V(H), ¬ G.Adj u v) ∧
        (∀ e₁ e₂, e₁ ≠ e₂ → ∀ z₁ ∈ pieces e₁, ∀ z₂ ∈ pieces e₂, ¬ G.Adj z₁ z₂) :=
  Iff.rfl

theorem IsSub.isTio {V β : Type*} {G : SimpleGraph V} {B : Set V} {k : ℕ} {H : Graph V β}
    (h : IsSub G B k H) : IsTio G B k H := by
  rcases h with ⟨hk3, hVB, pieces, ep, att, hsub, hcard, hpath, hdisj, hunion, hlink, hadj,
    hnoV, hnoP⟩
  refine ⟨hVB, pieces, ep, att, hsub, hcard, ?_, hdisj, hunion, hlink, ?_, ?_, hadj, hnoV, hnoP⟩
  · intro e
    obtain ⟨φ, _, _, _⟩ := hpath e
    have hconnPath : (pathGraph (k - 1)).Connected := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k - 1 by omega)
      rw [show k - 1 = m + 1 by omega]
      exact (isTree_pathGraph_add_one m).connected
    exact (Iso.connected_iff φ).mpr hconnPath
  · intro e
    obtain ⟨_, h1, h2, _⟩ := hpath e
    exact ⟨h1, h2⟩
  · intro e _ heq
    obtain ⟨φ, h1, h2, h0, hk2⟩ := hpath e
    have hne : φ ⟨(att e).1, h1⟩ ≠ φ ⟨(att e).2, h2⟩ := by
      intro h
      have hv : (φ ⟨(att e).1, h1⟩).1 = (φ ⟨(att e).2, h2⟩).1 := congrArg Fin.val h
      omega
    exact hne (congrArg φ (Subtype.ext heq))

end

end Papers.arxiv_2611_11207
