module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasem Hamoud, "On Epimorphisms of
   Hypergraphic Automata and Input Symbol Semigroups", arXiv:2606.19394,
   https://arxiv.org/abs/2606.19394. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Hypergraph.Basic
public import Mathlib.Data.ENat.Basic

import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Image
import Mathlib.Logic.Equiv.Set

/-!
# Hypergraphs, Effective `p`-Definable Hypergraphs, and Morphisms

This module formalizes the foundational hypergraph definitions from Section 2 of Jasem Hamoud,
"On Epimorphisms of Hypergraphic Automata and Input Symbol Semigroups" (`arXiv:2606.19394`), built
on Mathlib's `Hypergraph` carrier (`Mathlib.Combinatorics.Hypergraph.Basic`).

## Main definitions

- `ofEdges`: constructs a `Hypergraph X` with full vertex set `Set.univ` and edge family `L`.
- `IsBounded`, `IsEffective`, `HasPDefinableEdges`, `IsPHypergraph`: bounded vertex subsets,
  effective hypergraphs, hypergraphs with `p`-definable edges, and `p`-hypergraphs.
- `HypergraphHom`, `HypergraphEnd`, `HypergraphIso`, `HypergraphAut`: hypergraph homomorphisms,
  endomorphisms (with Plotkin's diagram-order `Monoid` multiplication `(φ * φ') x = φ' (φ x)`),
  isomorphisms, and the automorphism group.
- `HypergraphHom.IsMono`, `HypergraphHom.IsWeakEpi`, `HypergraphHom.IsStrongEpi`: monomorphisms,
  weak epimorphisms, and strong epimorphisms.
- `imageHypergraph`, `vertexKernelSetoid`, `edgeKernelSetoid`, `quotientHypergraph`: the image
  hypergraph, kernel congruences, and quotient hypergraph.

## Main results

- `hasPDefinableEdges_iff_inter_lt`: equivalence of `p`-definability with edge intersections of
  cardinality strictly less than `p` (`main.tex:220-221`).
- `IsPHypergraph.isEffective` and `IsPHypergraph.hasPDefinableEdges`: every `p`-hypergraph (with
  `1 ≤ p` for effectiveness) is an effective hypergraph with `p`-definable edges (`main.tex:236`).
- `HypergraphIso.ofBijectiveHom`: for `p`-definable hypergraphs, a bijective homomorphism whose
  inverse is a homomorphism automatically preserves and reflects edges.
- `quotientIsoImage`: canonical isomorphism `H_Y / g ≃ g(H_Y)`.
-/

public section

namespace Papers.arxiv_2606_19394

open Set

universe u v w

section HypergraphPredicates

variable {X : Type u}

/-- Construct a `Hypergraph X` whose vertex set is `Set.univ` and whose edge family is `L`. -/
def ofEdges (L : Set (Set X)) : Hypergraph X where
  vertexSet := Set.univ
  edgeSet := L
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

@[simp]
theorem ofEdges_vertexSet (L : Set (Set X)) : (ofEdges L).vertexSet = Set.univ := by rfl

@[simp]
theorem ofEdges_edgeSet (L : Set (Set X)) : (ofEdges L).edgeSet = L := by rfl

/-- A subset `s ⊆ X` is *bounded* in a hypergraph `H` if `s ⊆ e` for some edge `e ∈ E(H)`
(`main.tex:204-205`). -/
def IsBounded (H : Hypergraph X) (s : Set X) : Prop :=
  ∃ e ∈ H.edgeSet, s ⊆ e

/-- Characterization of `IsBounded`. -/
theorem isBounded_iff {H : Hypergraph X} {s : Set X} :
    IsBounded H s ↔ ∃ e ∈ H.edgeSet, s ⊆ e := by
  rfl

/-- Any subset of a bounded set is bounded. -/
theorem IsBounded.subset {H : Hypergraph X} {s t : Set X} (ht : IsBounded H t) (hst : s ⊆ t) :
    IsBounded H s :=
  let ⟨e, he, hte⟩ := ht
  ⟨e, he, hst.trans hte⟩

/-- Every edge of `H` is bounded. -/
theorem isBounded_of_mem_edgeSet {H : Hypergraph X} {e : Set X} (he : e ∈ H.edgeSet) :
    IsBounded H e :=
  ⟨e, he, Subset.rfl⟩

/-- A hypergraph `H` on `X` is *effective* (`\label{def:effective}`, `main.tex:209-212`) if every
vertex `x : X` is incident to at least one edge of `H`. -/
def IsEffective (H : Hypergraph X) : Prop :=
  ∀ x : X, ∃ e ∈ H.edgeSet, x ∈ e

/-- Characterization of `IsEffective`. -/
theorem isEffective_iff {H : Hypergraph X} :
    IsEffective H ↔ ∀ x : X, ∃ e ∈ H.edgeSet, x ∈ e := by
  rfl

/-- Every effective hypergraph on `X` has full vertex set `Set.univ`. -/
theorem IsEffective.vertexSet_eq_univ {H : Hypergraph X} (hH : IsEffective H) :
    H.vertexSet = Set.univ := by
  ext x
  simp only [mem_univ, iff_true]
  obtain ⟨e, he, hx⟩ := hH x
  exact H.mem_vertexSet_of_mem_edgeSet he hx

/-- In an effective hypergraph, every singleton `{x}` is bounded. -/
theorem IsEffective.isBounded_singleton {H : Hypergraph X} (hH : IsEffective H) (x : X) :
    IsBounded H {x} := by
  obtain ⟨e, he, hx⟩ := hH x
  exact ⟨e, he, singleton_subset_iff.mpr hx⟩

/-- In an effective hypergraph on a nonempty vertex type, the edge set is nonempty. -/
theorem IsEffective.edgeSet_nonempty [Nonempty X] {H : Hypergraph X} (hH : IsEffective H) :
    H.edgeSet.Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨e, he, _⟩ := hH x
  exact ⟨e, he⟩

/-- In an effective hypergraph on `X`, no vertex is isolated. -/
theorem IsEffective.not_isIsolated {H : Hypergraph X} (hH : IsEffective H) (x : X) :
    ¬H.IsIsolated x := by
  intro hiso
  obtain ⟨e, he, hx⟩ := hH x
  exact hiso e he hx

/-- A hypergraph `H` has *`p`-definable edges* (`\label{def:p-definable}`, `main.tex:214-218`) if
every edge contains at least `p + 1` vertices and any `p` vertices belong to at most one common
edge. Using `Set.encard` handles both finite and infinite edges without totalization artifacts. -/
structure HasPDefinableEdges (H : Hypergraph X) (p : ℕ) : Prop where
  /-- Every edge contains at least `p + 1` vertices. -/
  edge_card_ge : ∀ e ∈ H.edgeSet, (p + 1 : ℕ∞) ≤ e.encard
  /-- Any `p`-element vertex subset lies in at most one edge. -/
  unique_of_subset :
    ∀ s : Set X, s.encard = p → ∀ e₁ ∈ H.edgeSet, ∀ e₂ ∈ H.edgeSet,
      s ⊆ e₁ → s ⊆ e₂ → e₁ = e₂

/-- Equivalent intersection characterization of `p`-definable edges (`main.tex:220-221`):
every edge has cardinality `≥ p + 1`, and distinct edges intersect in strictly fewer than `p`
vertices. -/
theorem hasPDefinableEdges_iff_inter_lt {H : Hypergraph X} {p : ℕ} :
    HasPDefinableEdges H p ↔
      (∀ e ∈ H.edgeSet, (p + 1 : ℕ∞) ≤ e.encard) ∧
      (∀ e₁ ∈ H.edgeSet, ∀ e₂ ∈ H.edgeSet, e₁ ≠ e₂ → (e₁ ∩ e₂).encard < p) := by
  constructor
  · intro h
    refine ⟨h.edge_card_ge, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
    by_contra hle
    push Not at hle
    obtain ⟨s, hs_sub, hs_card⟩ := Set.exists_subset_encard_eq hle
    exact hne (h.unique_of_subset s hs_card e₁ he₁ e₂ he₂
      (hs_sub.trans Set.inter_subset_left) (hs_sub.trans Set.inter_subset_right))
  · rintro ⟨hcard, hinter⟩
    refine ⟨hcard, fun s hs e₁ he₁ e₂ he₂ hs₁ hs₂ ↦ ?_⟩
    by_contra hne
    have hlt := hinter e₁ he₁ e₂ he₂ hne
    have hle : (p : ℕ∞) ≤ (e₁ ∩ e₂).encard := hs ▸ Set.encard_le_encard (Set.subset_inter hs₁ hs₂)
    exact (not_le_of_gt hlt) hle

/-- Two edges in a `p`-definable hypergraph that share at least `p` vertices must be equal. -/
theorem HasPDefinableEdges.eq_of_inter_ge {H : Hypergraph X} {p : ℕ} (hH : HasPDefinableEdges H p)
    {e₁ e₂ : Set X} (he₁ : e₁ ∈ H.edgeSet) (he₂ : e₂ ∈ H.edgeSet)
    (hle : (p : ℕ∞) ≤ (e₁ ∩ e₂).encard) : e₁ = e₂ := by
  by_contra hne
  have hlt := (hasPDefinableEdges_iff_inter_lt.mp hH).2 e₁ he₁ e₂ he₂ hne
  exact (not_le_of_gt hlt) hle

/-- If one edge is contained in another in a `p`-definable hypergraph, they are equal. -/
theorem HasPDefinableEdges.eq_of_subset {H : Hypergraph X} {p : ℕ} (hH : HasPDefinableEdges H p)
    {e₁ e₂ : Set X} (he₁ : e₁ ∈ H.edgeSet) (he₂ : e₂ ∈ H.edgeSet) (hsub : e₁ ⊆ e₂) :
    e₁ = e₂ := by
  apply hH.eq_of_inter_ge he₁ he₂
  rw [Set.inter_eq_left.mpr hsub]
  exact le_trans (by exact_mod_cast Nat.le_succ p) (hH.edge_card_ge e₁ he₁)

/-- Every edge of a `p`-definable hypergraph is nonempty. -/
theorem HasPDefinableEdges.nonempty_of_mem_edgeSet {H : Hypergraph X} {p : ℕ}
    (hH : HasPDefinableEdges H p) {e : Set X} (he : e ∈ H.edgeSet) : e.Nonempty := by
  have hpos : (0 : ℕ∞) < e.encard :=
    lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos p) (hH.edge_card_ge e he)
  exact Set.encard_pos.mp hpos

/-- A *`p`-hypergraph* (`\label{def0p0hypergraph}`, `main.tex:225-234`) satisfies axioms:
(A1) every `p`-element subset belongs to a unique edge,
(A2) every edge has at least `p + 1` vertices, and
(A3) there exists an unbounded `(p + 1)`-element subset of `X`. -/
structure IsPHypergraph (H : Hypergraph X) (p : ℕ) : Prop where
  /-- (A1) Any `p` vertices belong to a unique common edge. -/
  existsUnique_edge : ∀ s : Set X, s.encard = p → ∃! e, e ∈ H.edgeSet ∧ s ⊆ e
  /-- (A2) Every edge contains at least `p + 1` vertices. -/
  edge_card_ge : ∀ e ∈ H.edgeSet, (p + 1 : ℕ∞) ≤ e.encard
  /-- (A3) There exists a `(p + 1)`-element subset not contained in any edge. -/
  exists_unbounded : ∃ s : Set X, s.encard = p + 1 ∧ ¬IsBounded H s

/-- Every `p`-hypergraph has `p`-definable edges (`main.tex:236`). -/
theorem IsPHypergraph.hasPDefinableEdges {H : Hypergraph X} {p : ℕ} (hH : IsPHypergraph H p) :
    HasPDefinableEdges H p where
  edge_card_ge := hH.edge_card_ge
  unique_of_subset s hs e₁ he₁ e₂ he₂ hs₁ hs₂ := by
    obtain ⟨e, -, huniq⟩ := hH.existsUnique_edge s hs
    exact (huniq e₁ ⟨he₁, hs₁⟩).trans (huniq e₂ ⟨he₂, hs₂⟩).symm

/-- Every `p`-hypergraph with `1 ≤ p` is effective (`main.tex:236`). -/
theorem IsPHypergraph.isEffective {H : Hypergraph X} {p : ℕ} (hH : IsPHypergraph H p)
    (hp : 1 ≤ p) : IsEffective H := by
  classical
  intro x
  obtain ⟨t, ht_card, -⟩ := hH.exists_unbounded
  have hle_diff : ((p - 1 : ℕ) : ℕ∞) ≤ (t \ {x}).encard := by
    have ht_fin : t.Finite := Set.finite_of_encard_eq_coe ht_card
    have h1 : (t \ {x}).encard + 1 ≥ t.encard := by
      have hsub : t ⊆ (t \ {x}) ∪ {x} := fun y hy ↦
        if h : y = x then Or.inr h else Or.inl ⟨hy, h⟩
      calc t.encard ≤ ((t \ {x}) ∪ {x}).encard := Set.encard_le_encard hsub
        _ ≤ (t \ {x}).encard + ({x} : Set X).encard := Set.encard_union_le _ _
        _ = (t \ {x}).encard + 1 := by simp
    rw [ht_card] at h1
    have hfin_diff : (t \ {x}).Finite := ht_fin.subset Set.sdiff_subset
    rw [← hfin_diff.cast_ncard_eq] at h1 ⊢
    norm_cast at h1 ⊢
    omega
  obtain ⟨u, hu_sub, hu_card⟩ := Set.exists_subset_encard_eq hle_diff
  have hx_notMem : x ∉ u := fun hx ↦ (hu_sub hx).2 rfl
  have hs_card : (insert x u).encard = p := by
    rw [Set.encard_insert_of_notMem hx_notMem, hu_card]
    norm_cast
    omega
  obtain ⟨e, ⟨he, hsub⟩, -⟩ := hH.existsUnique_edge (insert x u) hs_card
  exact ⟨e, he, hsub (Set.mem_insert x u)⟩

/-- In a `p`-hypergraph, every subset of cardinality `≤ p` is bounded. -/
theorem IsPHypergraph.isBounded_of_encard_le {H : Hypergraph X} {p : ℕ} (hH : IsPHypergraph H p)
    {s : Set X} (hs : s.encard ≤ p) : IsBounded H s := by
  classical
  obtain ⟨t, ht_card, -⟩ := hH.exists_unbounded
  have hfin_s : s.Finite := Set.finite_of_encard_le_coe hs
  have hfin_t : t.Finite := Set.finite_of_encard_eq_coe ht_card
  have hs_ncard : s.ncard ≤ p := by
    rw [← hfin_s.cast_ncard_eq] at hs
    exact_mod_cast hs
  have ht_ncard : t.ncard = p + 1 := by
    rw [← hfin_t.cast_ncard_eq] at ht_card
    exact_mod_cast ht_card
  have hdiff_ge : ((p - s.ncard : ℕ) : ℕ∞) ≤ (t \ s).encard := by
    have h1 : t.ncard ≤ (t \ s).ncard + s.ncard := by
      have hsub : t ⊆ (t \ s) ∪ s := fun y hy ↦
        if h : y ∈ s then Or.inr h else Or.inl ⟨hy, h⟩
      calc t.ncard ≤ ((t \ s) ∪ s).ncard :=
            Set.ncard_le_ncard hsub ((hfin_t.subset Set.sdiff_subset).union hfin_s)
        _ ≤ (t \ s).ncard + s.ncard := Set.ncard_union_le _ _
    rw [(hfin_t.subset Set.sdiff_subset).cast_ncard_eq.symm]
    norm_cast
    omega
  obtain ⟨u, hu_sub, hu_card⟩ := Set.exists_subset_encard_eq hdiff_ge
  have hdisj : Disjoint s u := Set.disjoint_left.mpr fun x hxs hxu ↦ (hu_sub hxu).2 hxs
  have hsu_card : (s ∪ u).encard = p := by
    rw [Set.encard_union_eq hdisj, ← hfin_s.cast_ncard_eq, hu_card]
    norm_cast
    omega
  obtain ⟨e, ⟨he, hsub⟩, -⟩ := hH.existsUnique_edge (s ∪ u) hsu_card
  exact ⟨e, he, Set.subset_union_left.trans hsub⟩

end HypergraphPredicates

section HypergraphMorphisms

variable {X : Type u} {Y : Type v} {Z : Type w}

/-- A *homomorphism* of hypergraphs `φ : H_X → H_Y` (`main.tex:241-246`) maps every edge of `H_X`
into a bounded subset of `H_Y`. -/
structure HypergraphHom (H_X : Hypergraph X) (H_Y : Hypergraph Y) where
  /-- The underlying map on vertices. -/
  toFun : X → Y
  /-- Every edge of `H_X` maps into some edge of `H_Y`. -/
  map_edge' : ∀ e ∈ H_X.edgeSet, IsBounded H_Y (toFun '' e)

namespace HypergraphHom

instance {H_X : Hypergraph X} {H_Y : Hypergraph Y} :
    FunLike (HypergraphHom H_X H_Y) X Y where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    {φ ψ : HypergraphHom H_X H_Y} (h : ∀ x, φ x = ψ x) : φ = ψ :=
  DFunLike.ext φ ψ h

@[simp]
theorem coe_mk {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    (f : X → Y) (hf : ∀ e ∈ H_X.edgeSet, IsBounded H_Y (f '' e)) (x : X) :
    (HypergraphHom.mk f hf : HypergraphHom H_X H_Y) x = f x := by rfl

/-- Every edge of `H_X` maps to a bounded set of `H_Y` under a homomorphism. -/
theorem map_edge {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    (φ : HypergraphHom H_X H_Y) {e : Set X} (he : e ∈ H_X.edgeSet) :
    IsBounded H_Y (φ '' e) :=
  φ.map_edge' e he

/-- Homomorphisms map bounded sets to bounded sets. -/
theorem map_isBounded {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    (φ : HypergraphHom H_X H_Y) {s : Set X} (hs : IsBounded H_X s) :
    IsBounded H_Y (φ '' s) := by
  obtain ⟨e, he, hse⟩ := hs
  exact (φ.map_edge he).subset (Set.image_mono hse)

/-- The identity homomorphism on a hypergraph (`Δ_X`, `main.tex:199`). -/
def id (H : Hypergraph X) : HypergraphHom H H where
  toFun := _root_.id
  map_edge' e he := ⟨e, he, by simp⟩

@[simp]
theorem id_apply (H : Hypergraph X) (x : X) : id H x = x := by rfl

/-- Composition of hypergraph homomorphisms `(ψ.comp φ) x = ψ (φ x)`. -/
def comp {H_X : Hypergraph X} {H_Y : Hypergraph Y} {H_Z : Hypergraph Z}
    (ψ : HypergraphHom H_Y H_Z) (φ : HypergraphHom H_X H_Y) : HypergraphHom H_X H_Z where
  toFun := ψ ∘ φ
  map_edge' e he := by
    rw [Set.image_comp]
    exact ψ.map_isBounded (φ.map_edge he)

@[simp]
theorem comp_apply {H_X : Hypergraph X} {H_Y : Hypergraph Y} {H_Z : Hypergraph Z}
    (ψ : HypergraphHom H_Y H_Z) (φ : HypergraphHom H_X H_Y) (x : X) :
    (ψ.comp φ) x = ψ (φ x) := by rfl

@[simp]
theorem comp_id {H_X : Hypergraph X} {H_Y : Hypergraph Y} (φ : HypergraphHom H_X H_Y) :
    φ.comp (id H_X) = φ := by
  ext x; rfl

@[simp]
theorem id_comp {H_X : Hypergraph X} {H_Y : Hypergraph Y} (φ : HypergraphHom H_X H_Y) :
    (id H_Y).comp φ = φ := by
  ext x; rfl

theorem comp_assoc {W : Type*} {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    {H_Z : Hypergraph Z} {H_W : Hypergraph W}
    (χ : HypergraphHom H_Z H_W) (ψ : HypergraphHom H_Y H_Z) (φ : HypergraphHom H_X H_Y) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := by
  ext x; rfl

/-- Any function whose range is bounded in `H_Y` defines a homomorphism `H_X → H_Y`
(`main.tex:247-248`). -/
def ofRangeBounded {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    (f : X → Y) (hf : IsBounded H_Y (Set.range f)) : HypergraphHom H_X H_Y where
  toFun := f
  map_edge' _ _ := hf.subset (Set.image_subset_range f _)

@[simp]
theorem ofRangeBounded_apply {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    (f : X → Y) (hf : IsBounded H_Y (Set.range f)) (x : X) :
    ofRangeBounded (H_X := H_X) f hf x = f x := by rfl

/-- A constant mapping `C_b : X → Y` into an effective hypergraph `H_Y` is a homomorphism
(`main.tex:197, 247-248`). -/
def const (H_X : Hypergraph X) {H_Y : Hypergraph Y} (hY : IsEffective H_Y) (b : Y) :
    HypergraphHom H_X H_Y where
  toFun := Function.const X b
  map_edge' e _ := (hY.isBounded_singleton b).subset (by
    rintro y ⟨x, _, rfl⟩
    exact Set.mem_singleton b)

@[simp]
theorem const_apply (H_X : Hypergraph X) {H_Y : Hypergraph Y} (hY : IsEffective H_Y)
    (b : Y) (x : X) : const H_X hY b x = b := by rfl

/-- A homomorphism is a *monomorphism* if it is injective on vertices (`main.tex:251`). -/
def IsMono {H_X : Hypergraph X} {H_Y : Hypergraph Y} (φ : HypergraphHom H_X H_Y) : Prop :=
  Function.Injective φ

/-- Characterization of `HypergraphHom.IsMono`. -/
theorem isMono_iff {H_X : Hypergraph X} {H_Y : Hypergraph Y} {φ : HypergraphHom H_X H_Y} :
    φ.IsMono ↔ Function.Injective φ := by rfl

/-- A homomorphism is a *weak epimorphism* (`\label{def:weak-epi}`, `main.tex:259-262`) if it is
surjective on vertices. -/
def IsWeakEpi {H_X : Hypergraph X} {H_Y : Hypergraph Y} (g : HypergraphHom H_X H_Y) : Prop :=
  Function.Surjective g

/-- Characterization of `HypergraphHom.IsWeakEpi`. -/
theorem isWeakEpi_iff {H_X : Hypergraph X} {H_Y : Hypergraph Y} {g : HypergraphHom H_X H_Y} :
    g.IsWeakEpi ↔ Function.Surjective g := by rfl

/-- Extract vertex surjectivity from a weak epimorphism. -/
theorem IsWeakEpi.surjective {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    {g : HypergraphHom H_X H_Y} (hg : g.IsWeakEpi) : Function.Surjective g := hg

/-- A homomorphism is a *strong epimorphism* (`\label{def:strong-epi}`, `main.tex:264-272`) if it
is surjective on vertices and every edge of the codomain is the image of some edge of the
domain. -/
def IsStrongEpi {H_X : Hypergraph X} {H_Y : Hypergraph Y} (g : HypergraphHom H_X H_Y) : Prop :=
  Function.Surjective g ∧ ∀ l₁ ∈ H_Y.edgeSet, ∃ l ∈ H_X.edgeSet, g '' l = l₁

/-- Characterization of `HypergraphHom.IsStrongEpi`. -/
theorem isStrongEpi_iff {H_X : Hypergraph X} {H_Y : Hypergraph Y} {g : HypergraphHom H_X H_Y} :
    g.IsStrongEpi ↔
      Function.Surjective g ∧ ∀ l₁ ∈ H_Y.edgeSet, ∃ l ∈ H_X.edgeSet, g '' l = l₁ := by rfl

/-- Every strong epimorphism is a weak epimorphism (`main.tex:274`). -/
theorem IsStrongEpi.isWeakEpi {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    {g : HypergraphHom H_X H_Y} (hg : g.IsStrongEpi) : g.IsWeakEpi :=
  hg.1

/-- Extract vertex surjectivity from a strong epimorphism. -/
theorem IsStrongEpi.surjective {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    {g : HypergraphHom H_X H_Y} (hg : g.IsStrongEpi) : Function.Surjective g :=
  hg.1

/-- Extract edge preimage existence from a strong epimorphism. -/
theorem IsStrongEpi.exists_edge {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    {g : HypergraphHom H_X H_Y} (hg : g.IsStrongEpi) {l₁ : Set Y} (hl₁ : l₁ ∈ H_Y.edgeSet) :
    ∃ l ∈ H_X.edgeSet, g '' l = l₁ :=
  hg.2 l₁ hl₁

end HypergraphHom

/-- Endomorphism monoid `End H` of a hypergraph `H` (`main.tex:254-255`), equipped with Plotkin's
diagram-order multiplication `(φ * φ') x = φ' (φ x)` (`main.tex:112-113, 333`). -/
structure HypergraphEnd (H : Hypergraph X) where
  /-- The underlying hypergraph homomorphism `H → H`. -/
  toHom : HypergraphHom H H

namespace HypergraphEnd

instance {H : Hypergraph X} : FunLike (HypergraphEnd H) X X where
  coe φ := φ.toHom
  coe_injective φ ψ h := by
    cases φ; cases ψ
    congr
    exact DFunLike.coe_injective h

@[ext]
theorem ext {H : Hypergraph X} {φ ψ : HypergraphEnd H} (h : ∀ x, φ x = ψ x) : φ = ψ :=
  DFunLike.ext φ ψ h

/-- Coercion from `HypergraphEnd H` to `HypergraphHom H H`. -/
@[simp]
theorem coe_toHom {H : Hypergraph X} (φ : HypergraphEnd H) (x : X) :
    φ.toHom x = φ x := by rfl

@[simp]
theorem coe_mk {H : Hypergraph X} (φ : HypergraphHom H H) (x : X) :
    (HypergraphEnd.mk φ : HypergraphEnd H) x = φ x := by rfl

instance {H : Hypergraph X} : Monoid (HypergraphEnd H) where
  mul φ ψ := ⟨ψ.toHom.comp φ.toHom⟩
  one := ⟨HypergraphHom.id H⟩
  mul_assoc _ _ _ := by ext x; rfl
  one_mul _ := by ext x; rfl
  mul_one _ := by ext x; rfl

/-- Plotkin diagram-order multiplication in `End H`: `(φ * ψ) x = ψ (φ x)`. -/
@[simp]
theorem mul_apply {H : Hypergraph X} (φ ψ : HypergraphEnd H) (x : X) :
    (φ * ψ) x = ψ (φ x) := by rfl

/-- The identity element of `End H` is the identity map `Δ_X`. -/
@[simp]
theorem one_apply {H : Hypergraph X} (x : X) : (1 : HypergraphEnd H) x = x := by rfl

/-- Constant endomorphism `C_a` on an effective hypergraph. -/
def const {H : Hypergraph X} (hH : IsEffective H) (a : X) : HypergraphEnd H :=
  ⟨HypergraphHom.const H hH a⟩

@[simp]
theorem const_apply {H : Hypergraph X} (hH : IsEffective H) (a x : X) :
    const hH a x = a := by rfl

end HypergraphEnd

/-- An *isomorphism* of hypergraphs `H_X ≃ H_Y` (`main.tex:251-253`): a bijection preserving and
reflecting edges (`l ∈ E(H_X) ↔ f '' l ∈ E(H_Y)`). -/
structure HypergraphIso (H_X : Hypergraph X) (H_Y : Hypergraph Y) where
  /-- The underlying bijection on vertices. -/
  toEquiv : X ≃ Y
  /-- An edge belongs to `H_X` iff its image belongs to `H_Y`. -/
  map_edge_iff' : ∀ l : Set X, l ∈ H_X.edgeSet ↔ toEquiv '' l ∈ H_Y.edgeSet

namespace HypergraphIso

instance {H_X : Hypergraph X} {H_Y : Hypergraph Y} :
    EquivLike (HypergraphIso H_X H_Y) X Y where
  coe f := f.toEquiv
  inv f := f.toEquiv.symm
  left_inv f := f.toEquiv.left_inv
  right_inv f := f.toEquiv.right_inv
  coe_injective' f g h _ := by
    cases f; cases g; congr
    exact DFunLike.coe_injective h

@[ext]
theorem ext {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    {f g : HypergraphIso H_X H_Y} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp]
theorem coe_toEquiv {H_X : Hypergraph X} {H_Y : Hypergraph Y} (f : HypergraphIso H_X H_Y) (x : X) :
    f.toEquiv x = f x := by rfl

/-- Edge preservation and reflection under a hypergraph isomorphism. -/
theorem map_edge_iff {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    (f : HypergraphIso H_X H_Y) (l : Set X) :
    l ∈ H_X.edgeSet ↔ f '' l ∈ H_Y.edgeSet :=
  f.map_edge_iff' l

/-- The inverse of a hypergraph isomorphism. -/
def symm {H_X : Hypergraph X} {H_Y : Hypergraph Y} (f : HypergraphIso H_X H_Y) :
    HypergraphIso H_Y H_X where
  toEquiv := f.toEquiv.symm
  map_edge_iff' l₁ := by
    have h := f.map_edge_iff' (f.toEquiv.symm '' l₁)
    rw [Equiv.image_symm_image] at h
    exact h.symm

@[simp]
theorem symm_toEquiv {H_X : Hypergraph X} {H_Y : Hypergraph Y} (f : HypergraphIso H_X H_Y) :
    f.symm.toEquiv = f.toEquiv.symm := by rfl

theorem symm_apply {H_X : Hypergraph X} {H_Y : Hypergraph Y} (f : HypergraphIso H_X H_Y) (y : Y) :
    f.symm y = f.toEquiv.symm y := by rfl

@[simp]
theorem symm_symm {H_X : Hypergraph X} {H_Y : Hypergraph Y} (f : HypergraphIso H_X H_Y) :
    f.symm.symm = f := by
  ext x; rfl

@[simp]
theorem symm_apply_apply {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    (f : HypergraphIso H_X H_Y) (x : X) : f.symm (f x) = x :=
  f.toEquiv.symm_apply_apply x

@[simp]
theorem apply_symm_apply {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    (f : HypergraphIso H_X H_Y) (y : Y) : f (f.symm y) = y :=
  f.toEquiv.apply_symm_apply y

/-- View a hypergraph isomorphism as a hypergraph homomorphism. -/
def toHom {H_X : Hypergraph X} {H_Y : Hypergraph Y} (f : HypergraphIso H_X H_Y) :
    HypergraphHom H_X H_Y where
  toFun := f
  map_edge' l hl := ⟨f '' l, (f.map_edge_iff l).mp hl, Subset.rfl⟩

@[simp]
theorem toHom_apply {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    (f : HypergraphIso H_X H_Y) (x : X) : f.toHom x = f x := by rfl

/-- Identity hypergraph isomorphism. -/
def refl (H : Hypergraph X) : HypergraphIso H H where
  toEquiv := Equiv.refl X
  map_edge_iff' l := by simp

@[simp]
theorem refl_apply (H : Hypergraph X) (x : X) : refl H x = x := by rfl

/-- Composition of hypergraph isomorphisms `(f.trans g) x = g (f x)`. -/
def trans {H_X : Hypergraph X} {H_Y : Hypergraph Y} {H_Z : Hypergraph Z}
    (f : HypergraphIso H_X H_Y) (g : HypergraphIso H_Y H_Z) : HypergraphIso H_X H_Z where
  toEquiv := f.toEquiv.trans g.toEquiv
  map_edge_iff' l := by
    rw [f.map_edge_iff', g.map_edge_iff']
    have hcomp : (f.toEquiv.trans g.toEquiv : X → Z) = g.toEquiv ∘ f.toEquiv := rfl
    rw [hcomp, Set.image_comp]

@[simp]
theorem trans_apply {H_X : Hypergraph X} {H_Y : Hypergraph Y} {H_Z : Hypergraph Z}
    (f : HypergraphIso H_X H_Y) (g : HypergraphIso H_Y H_Z) (x : X) :
    (f.trans g) x = g (f x) := by rfl

/-- An isomorphism induces a bijection between the edge families `E(H_X)` and `E(H_Y)`. -/
def edgeEquiv {H_X : Hypergraph X} {H_Y : Hypergraph Y} (f : HypergraphIso H_X H_Y) :
    H_X.edgeSet ≃ H_Y.edgeSet where
  toFun e := ⟨f '' e.1, (f.map_edge_iff e.1).mp e.2⟩
  invFun e₁ := ⟨f.symm '' e₁.1, (f.symm.map_edge_iff e₁.1).mp e₁.2⟩
  left_inv e := Subtype.ext (by
    change f.toEquiv.symm '' (f.toEquiv '' e.1) = e.1
    exact f.toEquiv.symm_image_image e.1)
  right_inv e₁ := Subtype.ext (by
    change f.toEquiv '' (f.toEquiv.symm '' e₁.1) = e₁.1
    exact f.toEquiv.image_symm_image e₁.1)

/-- An isomorphism preserves and reflects boundedness. -/
theorem isBounded_image_iff {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    (f : HypergraphIso H_X H_Y) {s : Set X} :
    IsBounded H_Y (f '' s) ↔ IsBounded H_X s := by
  constructor
  · rintro ⟨l₁, hl₁, hsub⟩
    refine ⟨f.symm '' l₁, (f.symm.map_edge_iff l₁).mp hl₁, ?_⟩
    intro x hx
    exact ⟨f x, hsub (Set.mem_image_of_mem f hx), f.toEquiv.symm_apply_apply x⟩
  · exact f.toHom.map_isBounded

/-- For `p`-definable hypergraphs, a bijection `e : X ≃ Y` that is a homomorphism in both
directions is automatically a `HypergraphIso` (`l ∈ E(H_X) ↔ e '' l ∈ E(H_Y)`). -/
def ofBijectiveHom {H_X : Hypergraph X} {H_Y : Hypergraph Y} {p : ℕ}
    (hX : HasPDefinableEdges H_X p) (hY : HasPDefinableEdges H_Y p)
    (e : X ≃ Y)
    (hf : ∀ l ∈ H_X.edgeSet, IsBounded H_Y (e '' l))
    (hfinv : ∀ l₁ ∈ H_Y.edgeSet, IsBounded H_X (e.symm '' l₁)) :
    HypergraphIso H_X H_Y where
  toEquiv := e
  map_edge_iff' l := by
    constructor
    · intro hl
      obtain ⟨l₁, hl₁, hsub₁⟩ := hf l hl
      obtain ⟨l', hl', hsub'⟩ := hfinv l₁ hl₁
      have hll' : l ⊆ l' := by
        intro x hx
        have hfx : e x ∈ l₁ := hsub₁ (Set.mem_image_of_mem e hx)
        simpa using hsub' (Set.mem_image_of_mem e.symm hfx)
      have heq : l = l' := hX.eq_of_subset hl hl' hll'
      have hle : e '' l = l₁ := by
        apply Set.Subset.antisymm hsub₁
        intro y hy
        have hy' : e.symm y ∈ l := heq ▸ hsub' (Set.mem_image_of_mem e.symm hy)
        exact ⟨e.symm y, hy', e.apply_symm_apply y⟩
      exact hle ▸ hl₁
    · intro hl₁
      obtain ⟨l', hl', hsub'⟩ := hfinv (e '' l) hl₁
      obtain ⟨l₁', hl₁', hsub₁'⟩ := hf l' hl'
      have hll' : l ⊆ l' := by
        intro x hx
        simpa using hsub' (Set.mem_image_of_mem e.symm (Set.mem_image_of_mem e hx))
      have hsub₁ : e '' l ⊆ l₁' := (Set.image_mono hll').trans hsub₁'
      have heq₁ : e '' l = l₁' := hY.eq_of_subset hl₁ hl₁' hsub₁
      have heq : l = l' := by
        apply Set.Subset.antisymm hll'
        intro x hx
        have hfx : e x ∈ e '' l := heq₁ ▸ hsub₁' (Set.mem_image_of_mem e hx)
        obtain ⟨x', hx', hxx'⟩ := hfx
        exact e.injective hxx' ▸ hx'
      exact heq ▸ hl'

@[simp]
theorem ofBijectiveHom_apply {H_X : Hypergraph X} {H_Y : Hypergraph Y} {p : ℕ}
    (hX : HasPDefinableEdges H_X p) (hY : HasPDefinableEdges H_Y p)
    (e : X ≃ Y)
    (hf : ∀ l ∈ H_X.edgeSet, IsBounded H_Y (e '' l))
    (hfinv : ∀ l₁ ∈ H_Y.edgeSet, IsBounded H_X (e.symm '' l₁)) (x : X) :
    ofBijectiveHom hX hY e hf hfinv x = e x := by rfl

@[simp]
theorem ofBijectiveHom_symm_apply {H_X : Hypergraph X} {H_Y : Hypergraph Y} {p : ℕ}
    (hX : HasPDefinableEdges H_X p) (hY : HasPDefinableEdges H_Y p)
    (e : X ≃ Y)
    (hf : ∀ l ∈ H_X.edgeSet, IsBounded H_Y (e '' l))
    (hfinv : ∀ l₁ ∈ H_Y.edgeSet, IsBounded H_X (e.symm '' l₁)) (y : Y) :
    (ofBijectiveHom hX hY e hf hfinv).symm y = e.symm y := by rfl

/-- Every hypergraph isomorphism is a strong epimorphism. -/
theorem isStrongEpi_toHom {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    (f : HypergraphIso H_X H_Y) : f.toHom.IsStrongEpi := by
  refine ⟨f.toEquiv.surjective, fun l₁ hl₁ ↦ ?_⟩
  refine ⟨f.symm '' l₁, (f.symm.map_edge_iff l₁).mp hl₁, ?_⟩
  change f.toEquiv '' (f.toEquiv.symm '' l₁) = l₁
  exact f.toEquiv.image_symm_image l₁

end HypergraphIso

/-- The automorphism group `Aut H` of a hypergraph `H` (`main.tex:42, 974`), with standard
function composition `(f * g) x = f (g x)`. -/
abbrev HypergraphAut (H : Hypergraph X) := HypergraphIso H H

namespace HypergraphAut

instance {H : Hypergraph X} : Group (HypergraphAut H) where
  mul f g := g.trans f
  one := HypergraphIso.refl H
  inv f := f.symm
  mul_assoc _ _ _ := by ext x; rfl
  one_mul _ := by ext x; rfl
  mul_one _ := by ext x; rfl
  inv_mul_cancel f := by ext x; exact f.toEquiv.symm_apply_apply x

@[simp]
theorem mul_apply {H : Hypergraph X} (f g : HypergraphAut H) (x : X) :
    (f * g) x = f (g x) := by rfl

@[simp]
theorem one_apply {H : Hypergraph X} (x : X) : (1 : HypergraphAut H) x = x := by rfl

@[simp]
theorem inv_apply {H : Hypergraph X} (f : HypergraphAut H) (x : X) :
    (f⁻¹) x = f.toEquiv.symm x := by rfl

end HypergraphAut

end HypergraphMorphisms

section ImageAndQuotient

variable {Y : Type u} {Y₁ : Type v}

/-- The *image hypergraph* `g(H_Y)` (`\label{def:image-hypergraph}`, `main.tex:276-285`) as a
`Hypergraph` on the range subtype `Set.range g`, built directly via Mathlib's `Hypergraph.image`.
When `H_Y` has full vertex set `Set.univ`, `(imageHypergraph H_Y g).vertexSet = Set.univ`. -/
def imageHypergraph (H_Y : Hypergraph Y) (g : Y → Y₁) : Hypergraph (Set.range g) :=
  H_Y.image (Set.rangeFactorization g)

@[simp]
theorem imageHypergraph_edgeSet (H_Y : Hypergraph Y) (g : Y → Y₁) :
    (imageHypergraph H_Y g).edgeSet = (Set.image (Set.rangeFactorization g)) '' H_Y.edgeSet := by
  rfl

/-- The image hypergraph of an effective hypergraph is effective. -/
theorem isEffective_imageHypergraph {H_Y : Hypergraph Y} (hY : IsEffective H_Y) (g : Y → Y₁) :
    IsEffective (imageHypergraph H_Y g) := by
  rintro ⟨y₁, y, rfl⟩
  obtain ⟨l, hl, hy⟩ := hY y
  exact ⟨Set.rangeFactorization g '' l, Set.mem_image_of_mem _ hl,
    Set.mem_image_of_mem _ hy⟩

/-- The *vertex kernel* congruence `\ker_V(g)` (`\label{def:quotient-hypergraph}`,
`main.tex:290-293`) as a `Setoid Y`. -/
abbrev vertexKernelSetoid (g : Y → Y₁) : Setoid Y :=
  Setoid.ker g

/-- The *edge kernel* congruence `\ker_E(g)` (`\label{def:quotient-hypergraph}`,
`main.tex:294-298`) on `H_Y.edgeSet` as a `Setoid H_Y.edgeSet`. -/
abbrev edgeKernelSetoid (H_Y : Hypergraph Y) (g : Y → Y₁) : Setoid H_Y.edgeSet :=
  Setoid.ker fun l : H_Y.edgeSet ↦ g '' l.1

/-- The *quotient hypergraph* `H_Y / g` (`\label{def:quotient-hypergraph}`, `main.tex:299-307`) on
`Quotient (vertexKernelSetoid g)`, whose edges are the quotient images of edges of `H_Y`.
Incidence `[y] ∈ [l]` holds iff `∃ y' ∈ l, g y' = g y` (equivalently `g y ∈ g '' l`), which is
well-defined on `ker_V(g)`-classes and yields the canonical isomorphism `H_Y / g ≃ g(H_Y)`. -/
def quotientHypergraph (H_Y : Hypergraph Y) (g : Y → Y₁) :
    Hypergraph (Quotient (vertexKernelSetoid g)) :=
  ofEdges ((Set.image (Quotient.mk (vertexKernelSetoid g))) '' H_Y.edgeSet)

@[simp]
theorem quotientHypergraph_edgeSet (H_Y : Hypergraph Y) (g : Y → Y₁) :
    (quotientHypergraph H_Y g).edgeSet =
      (Set.image (Quotient.mk (vertexKernelSetoid g))) '' H_Y.edgeSet := by
  rfl

/-- The canonical isomorphism `H_Y / g ≃ g(H_Y)` (`\label{def:quotient-hypergraph}`,
`main.tex:306-307`). -/
noncomputable def quotientIsoImage (H_Y : Hypergraph Y) (g : Y → Y₁) :
    HypergraphIso (quotientHypergraph H_Y g) (imageHypergraph H_Y g) where
  toEquiv := Setoid.quotientKerEquivRange g
  map_edge_iff' s := by
    have hcomp :
        (Setoid.quotientKerEquivRange g : Quotient (Setoid.ker g) → Set.range g) ∘
          Quotient.mk (Setoid.ker g) = Set.rangeFactorization g := by
      ext y; rfl
    simp only [quotientHypergraph_edgeSet, imageHypergraph_edgeSet, Set.mem_image]
    constructor
    · rintro ⟨l, hl, rfl⟩
      refine ⟨l, hl, ?_⟩
      rw [← Set.image_comp, hcomp]
    · rintro ⟨l, hl, hs⟩
      refine ⟨l, hl, ?_⟩
      apply Set.image_injective.mpr (Setoid.quotientKerEquivRange g).injective
      rw [← Set.image_comp, hcomp, hs]

/-- When `g : Y → Y₁` is surjective and maps the edge family `E(H_Y)` onto `E(H_Y₁)`
(i.e. `Set.image g '' E(H_Y) = E(H_Y₁)`), the quotient hypergraph `H_Y / g` is canonically
isomorphic to `H_Y₁`. -/
noncomputable def quotientIsoCodomain {H_Y : Hypergraph Y} {H_Y₁ : Hypergraph Y₁}
    (g : Y → Y₁) (hg_surj : Function.Surjective g)
    (hg_edges : (Set.image g) '' H_Y.edgeSet = H_Y₁.edgeSet) :
    HypergraphIso (quotientHypergraph H_Y g) H_Y₁ where
  toEquiv := Setoid.quotientKerEquivOfSurjective g hg_surj
  map_edge_iff' s := by
    have hcomp :
        (Setoid.quotientKerEquivOfSurjective g hg_surj : Quotient (Setoid.ker g) → Y₁) ∘
          Quotient.mk (Setoid.ker g) = g := by
      ext y; rfl
    simp only [quotientHypergraph_edgeSet, Set.mem_image]
    constructor
    · rintro ⟨l, hl, rfl⟩
      rw [← Set.image_comp, hcomp, ← hg_edges]
      exact Set.mem_image_of_mem _ hl
    · intro hs
      rw [← hg_edges] at hs
      obtain ⟨l, hl, hgl⟩ := hs
      refine ⟨l, hl, ?_⟩
      apply Set.image_injective.mpr (Setoid.quotientKerEquivOfSurjective g hg_surj).injective
      rw [← Set.image_comp, hcomp, hgl]

end ImageAndQuotient

end Papers.arxiv_2606_19394
