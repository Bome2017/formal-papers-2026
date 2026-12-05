module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Bülte, Philip Mayer, Lars Müller,
   Petra Mutzel, "A Separator-based Algorithm for the Graph Edit Distance Problem",
   arXiv:2608.04583, https://arxiv.org/abs/2608.04583. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Balanced Graph Separators and the Separator Rebalancing Lemma

This module formalizes balanced `α`-separators (`main.tex:249-255`), hereditary
`(α, s)`-balanced-separability (`main.tex:515-521`, `main.tex:640`), the Subset-Sum
characterization of `α`-separators (`main.tex:545-546`), the component-wise to two-part
`(2/3)`-separator bridge, and Lemma `lemma:balance-sep` (`main.tex:582-597`).

## Formalization Note on `lemma:balance-sep`

In `main.tex:587` (and `main.tex:596`, `main.tex:606`), the constant factor in
`lemma:balance-sep` is written as `c = 2 ^ ⌈log_β (1 / ε)⌉` for `β ∈ (0, 1)` and `ε ∈ (0, 1/2)`.
Because `β ∈ (0, 1)` and `1 / ε > 2`, `log_β (1 / ε) < 0`, so `2 ^ ⌈log_β (1 / ε)⌉ ≤ 1`.
We include public counterexamples (`not_balance_sep_literal_intCeil` and
`not_balance_sep_literal_natCeil`) on `K_3` (`β = 2/3`, `s ≡ 1`, `ε = 1/10`) and prove the
sharp repaired lemma (`exists_alphaSeparator_rebalance`, `isAlphaBalancedSeparable_rebalance`)
with `c = 2 ^ ⌈log_{1/β} (1 / ε)⌉₊ = 2 ^ ⌈log_β ε⌉₊`.

## Main definitions

* `Papers.arxiv_2608_04583.IsSeparatorPartition`: bipartition `V₁ ⊔ V₂ = V \ S` with no
  edges between `V₁` and `V₂`.
* `Papers.arxiv_2608_04583.IsAlphaSeparator`: `α`-separator (`main.tex:249-255`).
* `Papers.arxiv_2608_04583.IsAlphaBalancedSeparable`: hereditary `(α, s)`-balanced-separability
  of a graph (`main.tex:515-521`).
* `Papers.arxiv_2608_04583.rebalanceFactor`: sharp constant `2 ^ ⌈log_{1/β} (1 / ε)⌉₊`.

## Main results

* `Papers.arxiv_2608_04583.isAlphaSeparator_two_thirds_of_components_le`: converts any
  component-wise `(2/3)`-balanced separator into a two-part `IsAlphaSeparator G (2/3) S`.
* `Papers.arxiv_2608_04583.isAlphaSeparator_iff_exists_component_subsetSum`: exact reduction to
  component Subset Sum (`main.tex:545-546`).
* `Papers.arxiv_2608_04583.not_balance_sep_literal_intCeil` and
  `Papers.arxiv_2608_04583.not_balance_sep_literal_natCeil`: disproofs of the literal negative
  logarithm exponent in `main.tex:587`.
* `Papers.arxiv_2608_04583.exists_alphaSeparator_rebalance` and
  `Papers.arxiv_2608_04583.isAlphaBalancedSeparable_rebalance`: repaired `lemma:balance-sep`.
-/

public section

namespace Papers.arxiv_2608_04583

open scoped BigOperators

/-! ### 1. Balanced Separators and Hereditary Separability -/

section SeparatorDefs

variable {V W : Type*}

/-- A triple `(S, V₁, V₂)` is a *separator partition* of `G` if `V₁` and `V₂` are disjoint sets
whose union is `Sᶜ` with no edges of `G` between `V₁` and `V₂` (`main.tex:250`). -/
structure IsSeparatorPartition (G : SimpleGraph V) (S V₁ V₂ : Set V) : Prop where
  /-- `V₁` and `V₂` are disjoint. -/
  disjoint : Disjoint V₁ V₂
  /-- `V₁ ∪ V₂` equals the complement `Sᶜ`. -/
  union_eq : V₁ ∪ V₂ = Sᶜ
  /-- No edge of `G` connects a vertex in `V₁` to a vertex in `V₂`. -/
  no_edges : ∀ ⦃u v : V⦄, u ∈ V₁ → v ∈ V₂ → ¬ G.Adj u v

/-- A vertex subset `S ⊆ V` is an *`α`-separator* of `G` if `G - S` decomposes into two
vertex-disjoint subgraphs `G[V₁]` and `G[V₂]` with no cross-edges and
`max(|V₁|, |V₂|) ≤ α * |V|` (`main.tex:249-255`). -/
def IsAlphaSeparator (G : SimpleGraph V) (α : ℝ) (S : Set V) : Prop :=
  ∃ V₁ V₂ : Set V, IsSeparatorPartition G S V₁ V₂ ∧
    (V₁.ncard : ℝ) ≤ α * (Nat.card V : ℝ) ∧ (V₂.ncard : ℝ) ≤ α * (Nat.card V : ℝ)

/-- A graph `G` is *`(α, s)`-balanced-separable* if every induced subgraph `G[X]` (`X ⊆ V`)
admits an `α`-separator `S ⊆ X` of cardinality at most `s(|X|)` (`main.tex:515-518`). -/
def IsAlphaBalancedSeparable (G : SimpleGraph V) (α : ℝ) (s : ℕ → ℕ) : Prop :=
  ∀ X : Set V, ∃ S : Set X, IsAlphaSeparator (G.induce X) α S ∧ S.ncard ≤ s (Nat.card X)

/-- A graph predicate `𝒞` is *hereditary* if it is closed under taking induced subgraphs
(`main.tex:640`). -/
def IsHereditaryClass.{u} (𝒞 : ∀ {X : Type u}, SimpleGraph X → Prop) : Prop :=
  ∀ {X : Type u} (G : SimpleGraph X), 𝒞 G → ∀ U : Set X, 𝒞 (G.induce U)

/-- A graph class `𝒞` is *`(α, s)`-balanced-separable* if every graph `G` in `𝒞` is
`(α, s)`-balanced-separable (`main.tex:519`). -/
def IsClassAlphaBalancedSeparable.{u} (𝒞 : ∀ {X : Type u}, SimpleGraph X → Prop)
    (α : ℝ) (s : ℕ → ℕ) : Prop :=
  ∀ {X : Type u} (G : SimpleGraph X), 𝒞 G → IsAlphaBalancedSeparable G α s

/-- Unpack an `α`-separator into a witnessing separator partition `(V₁, V₂)`. -/
theorem IsAlphaSeparator.exists_partition {G : SimpleGraph V} {α : ℝ} {S : Set V}
    (h : IsAlphaSeparator G α S) :
    ∃ V₁ V₂ : Set V, IsSeparatorPartition G S V₁ V₂ ∧
      (V₁.ncard : ℝ) ≤ α * (Nat.card V : ℝ) ∧ (V₂.ncard : ℝ) ≤ α * (Nat.card V : ℝ) :=
  h

/-- Construct an `α`-separator from a balanced separator partition `(V₁, V₂)`. -/
theorem isAlphaSeparator_of_partition {G : SimpleGraph V} {α : ℝ} {S V₁ V₂ : Set V}
    (hp : IsSeparatorPartition G S V₁ V₂)
    (h1 : (V₁.ncard : ℝ) ≤ α * (Nat.card V : ℝ))
    (h2 : (V₂.ncard : ℝ) ≤ α * (Nat.card V : ℝ)) :
    IsAlphaSeparator G α S :=
  ⟨V₁, V₂, hp, h1, h2⟩

/-- Apply `IsClassAlphaBalancedSeparable` to a graph `G` in the class `𝒞`. -/
theorem IsClassAlphaBalancedSeparable.apply.{u} {𝒞 : ∀ {X : Type u}, SimpleGraph X → Prop}
    {α : ℝ} {s : ℕ → ℕ} (h : IsClassAlphaBalancedSeparable 𝒞 α s)
    {X : Type u} (G : SimpleGraph X) (hG : 𝒞 G) :
    IsAlphaBalancedSeparable G α s :=
  h G hG

/-- Construct `IsAlphaBalancedSeparable` from an induced-subgraph separator family. -/
theorem isAlphaBalancedSeparable_of_forall {G : SimpleGraph V} {α : ℝ} {s : ℕ → ℕ}
    (h : ∀ X : Set V, ∃ S : Set X, IsAlphaSeparator (G.induce X) α S ∧ S.ncard ≤ s (Nat.card X)) :
    IsAlphaBalancedSeparable G α s :=
  h

/-- Construct `IsHereditaryClass` from induced-subgraph closure. -/
theorem isHereditaryClass_of_forall.{u} {𝒞 : ∀ {X : Type u}, SimpleGraph X → Prop}
    (h : ∀ {X : Type u} (G : SimpleGraph X), 𝒞 G → ∀ U : Set X, 𝒞 (G.induce U)) :
    IsHereditaryClass 𝒞 :=
  h

/-- An induced subgraph of a graph in a hereditary class `𝒞` remains in `𝒞`. -/
theorem IsHereditaryClass.induce.{u} {𝒞 : ∀ {X : Type u}, SimpleGraph X → Prop}
    (h : IsHereditaryClass 𝒞) {X : Type u} (G : SimpleGraph X) (hG : 𝒞 G) (U : Set X) :
    𝒞 (G.induce U) :=
  h G hG U

/-- Construct `IsClassAlphaBalancedSeparable` from a hereditary class whose graphs each admit an
`α`-separator of size at most `s(|V|)`. -/
theorem isClassAlphaBalancedSeparable_of_hereditary.{u} {𝒞 : ∀ {X : Type u}, SimpleGraph X → Prop}
    {α : ℝ} {s : ℕ → ℕ} (hher : IsHereditaryClass 𝒞)
    (hsep : ∀ {X : Type u} (G : SimpleGraph X), 𝒞 G →
      ∃ S : Set X, IsAlphaSeparator G α S ∧ S.ncard ≤ s (Nat.card X)) :
    IsClassAlphaBalancedSeparable 𝒞 α s :=
  fun G hG X ↦ hsep (G.induce X) (hher G hG X)

theorem isAlphaSeparator_univ (G : SimpleGraph V) {α : ℝ} (hα : 0 ≤ α) :
    IsAlphaSeparator G α Set.univ := by
  refine ⟨∅, ∅, ⟨Set.empty_disjoint _, by simp, fun _ _ hu ↦ hu.elim⟩, ?_, ?_⟩ <;>
    simp [mul_nonneg hα (Nat.cast_nonneg _)]

theorem IsAlphaSeparator.mono_alpha {G : SimpleGraph V} {α β : ℝ} {S : Set V}
    (h : IsAlphaSeparator G α S) (hαβ : α ≤ β) :
    IsAlphaSeparator G β S := by
  rcases h with ⟨V₁, V₂, hp, h1, h2⟩
  exact ⟨V₁, V₂, hp, h1.trans (mul_le_mul_of_nonneg_right hαβ (Nat.cast_nonneg _)),
    h2.trans (mul_le_mul_of_nonneg_right hαβ (Nat.cast_nonneg _))⟩

theorem IsAlphaSeparator.of_le {G H : SimpleGraph V} (hle : G ≤ H) {α : ℝ} {S : Set V}
    (h : IsAlphaSeparator H α S) :
    IsAlphaSeparator G α S := by
  rcases h with ⟨V₁, V₂, ⟨hd, hu, hno⟩, h1, h2⟩
  exact ⟨V₁, V₂, ⟨hd, hu, fun u v hu' hv' hadj ↦ hno hu' hv' (hle hadj)⟩, h1, h2⟩

theorem IsAlphaSeparator.mono_set [Finite V] {G : SimpleGraph V} {α : ℝ} {S S' : Set V}
    (h : IsAlphaSeparator G α S) (hsub : S ⊆ S') :
    IsAlphaSeparator G α S' := by
  rcases h with ⟨V₁, V₂, ⟨hd, hu, hno⟩, h1, h2⟩
  refine ⟨V₁ \ S', V₂ \ S', ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact hd.mono Set.sdiff_subset Set.sdiff_subset
  · rw [← Set.union_sdiff_distrib, hu]
    ext x
    simp only [Set.mem_sdiff, Set.mem_compl_iff]
    exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨fun hS ↦ hx (hsub hS), hx⟩⟩
  · intro u v hu' hv'
    exact hno hu'.1 hv'.1
  · exact (Nat.cast_le.mpr (Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite _))).trans h1
  · exact (Nat.cast_le.mpr (Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite _))).trans h2

/-- Transport of an `α`-separator across a graph isomorphism `G ≃g H`. -/
theorem IsAlphaSeparator.map_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {α : ℝ} {S : Set V} (h : IsAlphaSeparator G α S) :
    IsAlphaSeparator H α (e '' S) := by
  rcases h with ⟨V₁, V₂, ⟨hd, hu, hno⟩, h1, h2⟩
  refine ⟨e '' V₁, e '' V₂, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact Set.disjoint_image_of_injective e.injective hd
  · rw [← Set.image_union, hu, Set.image_compl_eq e.bijective]
  · rintro _ _ ⟨u, hu', rfl⟩ ⟨v, hv', rfl⟩ hadj
    exact hno hu' hv' ((e.map_rel_iff).mp hadj)
  · rw [Set.ncard_image_of_injective _ e.injective, ← Nat.card_congr e.toEquiv]
    exact h1
  · rw [Set.ncard_image_of_injective _ e.injective, ← Nat.card_congr e.toEquiv]
    exact h2

/-- Transport of `(α, s)`-balanced-separability across a graph isomorphism `G ≃g H`. -/
theorem IsAlphaBalancedSeparable.of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {α : ℝ} {s : ℕ → ℕ} (h : IsAlphaBalancedSeparable G α s) :
    IsAlphaBalancedSeparable H α s := by
  intro Y
  let X : Set V := e.symm '' Y
  obtain ⟨S, hS, hScard⟩ := h X
  let eXY : (G.induce X) ≃g (H.induce Y) :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨e v, by rcases hv with ⟨w, hw, rfl⟩; simpa using hw⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨e.symm w, ⟨w, hw, rfl⟩⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (e.symm_apply_apply v)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (e.apply_symm_apply w)
      map_rel_iff' := fun {a b} ↦ e.map_rel_iff }
  refine ⟨eXY '' S, hS.map_iso eXY, ?_⟩
  rw [Set.ncard_image_of_injective _ eXY.injective, ← Nat.card_congr eXY.toEquiv]
  exact hScard

/-- Every induced subgraph of an `(α, s)`-balanced-separable graph is
`(α, s)`-balanced-separable. -/
theorem IsAlphaBalancedSeparable.induce {G : SimpleGraph V} {α : ℝ} {s : ℕ → ℕ}
    (h : IsAlphaBalancedSeparable G α s) (U : Set V) :
    IsAlphaBalancedSeparable (G.induce U) α s := by
  intro Y
  let X : Set V := Subtype.val '' Y
  obtain ⟨S, hS, hScard⟩ := h X
  let eXY : (G.induce X) ≃g ((G.induce U).induce Y) :=
    { toFun := fun ⟨v, hv⟩ ↦
        ⟨⟨v, by rcases hv with ⟨u, _, rfl⟩; exact u.2⟩,
         by rcases hv with ⟨u, hu, rfl⟩; exact hu⟩
      invFun := fun ⟨u, hu⟩ ↦ ⟨u.1, ⟨u, hu, rfl⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      map_rel_iff' := Iff.rfl }
  refine ⟨eXY '' S, hS.map_iso eXY, ?_⟩
  rw [Set.ncard_image_of_injective _ eXY.injective, ← Nat.card_congr eXY.toEquiv]
  exact hScard

/-- Monotonicity of `(α, s)`-balanced-separability in the bound function `s`. -/
theorem IsAlphaBalancedSeparable.mono_s {G : SimpleGraph V} {α : ℝ} {s s' : ℕ → ℕ}
    (h : IsAlphaBalancedSeparable G α s) (hs : ∀ n, s n ≤ s' n) :
    IsAlphaBalancedSeparable G α s' := by
  intro X
  obtain ⟨S, hS, hScard⟩ := h X
  exact ⟨S, hS, hScard.trans (hs _)⟩

/-- Monotonicity of `(α, s)`-balanced-separability in the balance factor `α`. -/
theorem IsAlphaBalancedSeparable.mono_alpha {G : SimpleGraph V} {α β : ℝ} {s : ℕ → ℕ}
    (h : IsAlphaBalancedSeparable G α s) (hαβ : α ≤ β) :
    IsAlphaBalancedSeparable G β s := by
  intro X
  obtain ⟨S, hS, hScard⟩ := h X
  exact ⟨S, hS.mono_alpha hαβ, hScard⟩

/-- Extracting an `α`-separator of the whole graph `G` from `IsAlphaBalancedSeparable G α s`. -/
theorem IsAlphaBalancedSeparable.exists_alphaSeparator {G : SimpleGraph V} {α : ℝ} {s : ℕ → ℕ}
    (h : IsAlphaBalancedSeparable G α s) :
    ∃ S : Set V, IsAlphaSeparator G α S ∧ S.ncard ≤ s (Nat.card V) := by
  obtain ⟨S, hS, hScard⟩ := h Set.univ
  let e : (G.induce Set.univ) ≃g G :=
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, trivial⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  refine ⟨e '' S, hS.map_iso e, ?_⟩
  rw [Set.ncard_image_of_injective _ e.injective, ← Nat.card_congr e.toEquiv]
  exact hScard

/-- Any nonempty `(α, s)`-balanced-separable graph with `α < 1` must satisfy `1 ≤ s 1`
(obtained by taking a singleton induced subgraph `X = {v}`). -/
theorem IsAlphaBalancedSeparable.one_le_s_one {G : SimpleGraph V} [Nonempty V] {α : ℝ}
    {s : ℕ → ℕ} (hα : α < 1) (h : IsAlphaBalancedSeparable G α s) :
    1 ≤ s 1 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨S, ⟨V₁, V₂, ⟨_, hu, _⟩, h1, h2⟩, hScard⟩ := h {v₀}
  have hcard1 : Nat.card ({v₀} : Set V) = 1 := by simp
  rw [hcard1] at h1 h2 hScard
  simp only [Nat.cast_one, mul_one] at h1 h2
  have hV1 : V₁.ncard = 0 := by
    have : (V₁.ncard : ℝ) < 1 := h1.trans_lt hα
    exact Nat.lt_one_iff.mp (by exact_mod_cast this)
  have hV2 : V₂.ncard = 0 := by
    have : (V₂.ncard : ℝ) < 1 := h2.trans_lt hα
    exact Nat.lt_one_iff.mp (by exact_mod_cast this)
  have hV1e : V₁ = ∅ := (Set.ncard_eq_zero (Set.toFinite V₁)).mp hV1
  have hV2e : V₂ = ∅ := (Set.ncard_eq_zero (Set.toFinite V₂)).mp hV2
  have hSu : S = Set.univ := by
    have hc : Sᶜ = ∅ := by rw [← hu, hV1e, hV2e, Set.union_empty]
    exact Set.compl_empty_iff.mp hc
  rw [hSu, Set.ncard_univ, hcard1] at hScard
  exact hScard

/-- For any nonempty finite `(α, s)`-balanced-separable graph with `α < 1` and non-decreasing `s`,
there exists a **nonempty** `α`-separator `S` of size at most `s(|V|)` (`main.tex:401, 425`). -/
theorem IsAlphaBalancedSeparable.exists_nonempty_alphaSeparator [Finite V] [Nonempty V]
    {G : SimpleGraph V} {α : ℝ} {s : ℕ → ℕ} (hα : α < 1) (hs : Monotone s)
    (h : IsAlphaBalancedSeparable G α s) :
    ∃ S : Set V, S.Nonempty ∧ IsAlphaSeparator G α S ∧ S.ncard ≤ s (Nat.card V) := by
  obtain ⟨S, hS, hScard⟩ := h.exists_alphaSeparator
  by_cases hne : S.Nonempty
  · exact ⟨S, hne, hS, hScard⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have h1 : 1 ≤ s 1 := h.one_le_s_one hα
    have hcard_pos : 1 ≤ Nat.card V := Nat.card_pos
    refine ⟨{v₀}, Set.singleton_nonempty v₀, hS.mono_set (Set.empty_subset _), ?_⟩
    rw [Set.ncard_singleton]
    exact h1.trans (hs hcard_pos)

end SeparatorDefs

/-! ### 2. Greedy Partitioning, Component Bridges, and Component Subset Sum -/

section GreedyAndBridges

variable {V : Type*}

/-- Greedy 2-bin partitioning on `Fin n`: if every weight `w i ≤ M`, then there is a subset
`I : Finset (Fin n)` with `2 * ∑_{i ∈ I} w i ≤ (∑ i, w i) + M` and
`2 * ∑_{i ∉ I} w i ≤ (∑ i, w i) + M`. -/
theorem exists_bipartition_fin_weights : ∀ (n : ℕ) (w : Fin n → ℕ) (M : ℕ),
    (∀ i, w i ≤ M) →
    ∃ I : Finset (Fin n),
      2 * (∑ i ∈ I, w i) ≤ (∑ i, w i) + M ∧
      2 * (∑ i ∈ Finset.univ \ I, w i) ≤ (∑ i, w i) + M
  | 0, _, _, _ => ⟨∅, by simp, by simp⟩
  | n + 1, w, M, hM => by
    obtain ⟨I₀, h1, h2⟩ :=
      exists_bipartition_fin_weights n (fun i : Fin n ↦ w i.succ) M (fun i ↦ hM i.succ)
    let sT := ∑ i ∈ I₀, w i.succ
    let sF := ∑ i ∈ Finset.univ \ I₀, w i.succ
    have htot : sT + sF = ∑ i : Fin n, w i.succ := by
      have := Finset.sum_sdiff (s₁ := I₀) (s₂ := Finset.univ) (f := fun i : Fin n ↦ w i.succ)
        (Finset.subset_univ I₀)
      omega
    have h0 : w 0 ≤ M := hM 0
    let emb : Fin n ↪ Fin (n + 1) := ⟨Fin.succ, Fin.succ_injective n⟩
    have h0_notMem : (0 : Fin (n + 1)) ∉ I₀.map emb := by
      simp [emb]
    have h0_notMem_c : (0 : Fin (n + 1)) ∉ (Finset.univ \ I₀).map emb := by
      simp [emb]
    by_cases hle : sT ≤ sF
    · refine ⟨insert 0 (I₀.map emb), ?_, ?_⟩
      · rw [Finset.sum_insert h0_notMem, Finset.sum_map, Fin.sum_univ_succ]
        change 2 * (w 0 + sT) ≤ w 0 + (∑ i : Fin n, w i.succ) + M
        omega
      · have hcomp : Finset.univ \ insert 0 (I₀.map emb) = (Finset.univ \ I₀).map emb := by
          ext x
          refine Fin.cases ?_ (fun i ↦ ?_) x
          · simp [emb]
          · simp [emb]
        rw [hcomp, Finset.sum_map, Fin.sum_univ_succ]
        change 2 * sF ≤ w 0 + (∑ i : Fin n, w i.succ) + M
        omega
    · refine ⟨I₀.map emb, ?_, ?_⟩
      · rw [Finset.sum_map, Fin.sum_univ_succ]
        change 2 * sT ≤ w 0 + (∑ i : Fin n, w i.succ) + M
        omega
      · have hcomp : Finset.univ \ I₀.map emb = insert 0 ((Finset.univ \ I₀).map emb) := by
          ext x
          refine Fin.cases ?_ (fun i ↦ ?_) x
          · simp [emb]
          · simp [emb]
        rw [hcomp, Finset.sum_insert h0_notMem_c, Finset.sum_map, Fin.sum_univ_succ]
        change 2 * (w 0 + sF) ≤ w 0 + (∑ i : Fin n, w i.succ) + M
        omega

/-- Real-threshold greedy partitioning on any finite family of nonnegative integers:
if every `w i ≤ B` (with `0 ≤ B`), then there is a subset `I : Set ι` with
`∑ i ∈ I, w i ≤ (∑ i, w i) / 2 + B / 2` and `∑ i ∉ I, w i ≤ (∑ i, w i) / 2 + B / 2`. -/
theorem exists_bipartition_fintype_weights {ι : Type*} [Fintype ι] (w : ι → ℕ)
    {B : ℝ} (hB : 0 ≤ B) (hw : ∀ i : ι, (w i : ℝ) ≤ B) :
    ∃ I : Set ι,
      let _ : Fintype I := Fintype.ofFinite I
      let _ : Fintype (Iᶜ : Set ι) := Fintype.ofFinite (Iᶜ : Set ι)
      ((∑ i : I, w i.1 : ℕ) : ℝ) ≤ ((∑ i : ι, w i : ℕ) : ℝ) / 2 + B / 2 ∧
      ((∑ i : (Iᶜ : Set ι), w i.1 : ℕ) : ℝ) ≤ ((∑ i : ι, w i : ℕ) : ℝ) / 2 + B / 2 := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let M : ℕ := ⌊B⌋₊
  have hM : ∀ k : Fin (Fintype.card ι), w (e k) ≤ M := fun k ↦ Nat.le_floor (hw (e k))
  obtain ⟨J, h1, h2⟩ := exists_bipartition_fin_weights (Fintype.card ι) (fun k ↦ w (e k)) M hM
  let I : Set ι := {i : ι | e.symm i ∈ J}
  let _ : Fintype I := Fintype.ofFinite I
  let _ : Fintype (Iᶜ : Set ι) := Fintype.ofFinite (Iᶜ : Set ι)
  have hsum_tot : (∑ k : Fin (Fintype.card ι), w (e k)) = ∑ i : ι, w i :=
    Fintype.sum_equiv e (fun k ↦ w (e k)) w (fun _ ↦ rfl)
  have hsum_I : ∑ i : I, w i.1 = ∑ k ∈ J, w (e k) := by
    let eI : I ≃ {k : Fin (Fintype.card ι) // k ∈ J} :=
      { toFun := fun ⟨i, hi⟩ ↦ ⟨e.symm i, hi⟩
        invFun := fun ⟨k, hk⟩ ↦ ⟨e k, by simpa [I] using hk⟩
        left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (e.apply_symm_apply i)
        right_inv := fun ⟨k, _⟩ ↦ Subtype.ext (e.symm_apply_apply k) }
    rw [← Finset.sum_coe_sort J (fun k ↦ w (e k))]
    exact Fintype.sum_equiv eI (fun i ↦ w i.1) (fun k ↦ w (e k.1))
      (fun ⟨i, _⟩ ↦ by simp [eI])
  have hsum_Ic : ∑ i : (Iᶜ : Set ι), w i.1 = ∑ k ∈ Finset.univ \ J, w (e k) := by
    let eIc : (Iᶜ : Set ι) ≃ {k : Fin (Fintype.card ι) // k ∈ Finset.univ \ J} :=
      { toFun := fun ⟨i, hi⟩ ↦ ⟨e.symm i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩
        invFun := fun ⟨k, hk⟩ ↦
          ⟨e k, by simpa [I] using (Finset.mem_sdiff.mp hk).2⟩
        left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (e.apply_symm_apply i)
        right_inv := fun ⟨k, _⟩ ↦ Subtype.ext (e.symm_apply_apply k) }
    rw [← Finset.sum_coe_sort (Finset.univ \ J) (fun k ↦ w (e k))]
    exact Fintype.sum_equiv eIc (fun i ↦ w i.1) (fun k ↦ w (e k.1))
      (fun ⟨i, _⟩ ↦ by simp [eIc])
  have hM_le : (M : ℝ) ≤ B := Nat.floor_le hB
  refine ⟨I, ?_, ?_⟩
  · rw [hsum_I]
    have h1r : (2 : ℝ) * ((∑ k ∈ J, w (e k) : ℕ) : ℝ) ≤
        ((∑ k : Fin (Fintype.card ι), w (e k) : ℕ) : ℝ) + (M : ℝ) := by exact_mod_cast h1
    rw [hsum_tot] at h1r
    linarith
  · rw [hsum_Ic]
    have h2r : (2 : ℝ) * ((∑ k ∈ Finset.univ \ J, w (e k) : ℕ) : ℝ) ≤
        ((∑ k : Fin (Fintype.card ι), w (e k) : ℕ) : ℝ) + (M : ℝ) := by exact_mod_cast h2
    rw [hsum_tot] at h2r
    linarith

private lemma ncard_biUnion_finset {α β : Type*} {s : Finset α} {f : α → Set β}
    (hdisj : (s : Set α).PairwiseDisjoint f) (hfin : ∀ a ∈ s, (f a).Finite) :
    (⋃ a ∈ s, f a).ncard = ∑ a ∈ s, (f a).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hda : Disjoint (f a) (⋃ b ∈ s, f b) := by
      rw [Set.disjoint_iUnion₂_right]
      intro b hb
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) (fun h ↦ ha (h ▸ hb))
    have hfin_s : (⋃ b ∈ s, f b).Finite :=
      s.finite_toSet.biUnion (fun b hb ↦ hfin b (Finset.mem_insert_of_mem hb))
    rw [Set.ncard_union_eq hda (hfin a (Finset.mem_insert_self a s)) hfin_s]
    congr 1
    exact ih (hdisj.subset (fun x hx ↦ Finset.mem_coe.mpr
      (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx))))
      (fun b hb ↦ hfin b (Finset.mem_insert_of_mem hb))

/-- Partitioning a finite disjoint family of non-adjacent subsets of `Sᶜ`: if `P : ι → Set V`
partitions `Sᶜ` with no edges between distinct parts and every part satisfies
`|P i| ≤ B` with `0 ≤ B`, then `S` admits a separator partition with
`max(|V₁|, |V₂|) ≤ |V| / 2 + B / 2`. -/
theorem exists_separatorPartition_of_parts_le [Finite V] {G : SimpleGraph V} {S : Set V}
    {ι : Type*} [Finite ι] (P : ι → Set V)
    (hdisj : Pairwise (fun i j ↦ Disjoint (P i) (P j)))
    (hunion : (⋃ i, P i) = Sᶜ)
    (hno : ∀ ⦃i j : ι⦄, i ≠ j → ∀ ⦃u v : V⦄, u ∈ P i → v ∈ P j → ¬ G.Adj u v)
    {B : ℝ} (hB : 0 ≤ B) (hcardP : ∀ i : ι, ((P i).ncard : ℝ) ≤ B) :
    ∃ V₁ V₂ : Set V, IsSeparatorPartition G S V₁ V₂ ∧
      (V₁.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2 + B / 2 ∧
      (V₂.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2 + B / 2 := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let w : ι → ℕ := fun i ↦ (P i).ncard
  obtain ⟨I, hI1, hI2⟩ := exists_bipartition_fintype_weights w hB hcardP
  let _ : Fintype I := Fintype.ofFinite I
  let _ : Fintype (Iᶜ : Set ι) := Fintype.ofFinite (Iᶜ : Set ι)
  let V₁ : Set V := ⋃ i : I, P i.1
  let V₂ : Set V := ⋃ i : (Iᶜ : Set ι), P i.1
  have hpart : IsSeparatorPartition G S V₁ V₂ := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro v hv1 hv2
      rcases Set.mem_iUnion.mp hv1 with ⟨⟨i, hi⟩, hvi⟩
      rcases Set.mem_iUnion.mp hv2 with ⟨⟨j, hj⟩, hvj⟩
      have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      exact Set.disjoint_left.mp (hdisj hij) hvi hvj
    · ext v
      rw [← hunion]
      simp only [V₁, V₂, Set.mem_union, Set.mem_iUnion]
      constructor
      · rintro (⟨i, hvi⟩ | ⟨i, hvi⟩)
        · exact ⟨i.1, hvi⟩
        · exact ⟨i.1, hvi⟩
      · rintro ⟨i, hvi⟩
        by_cases hi : i ∈ I
        · exact Or.inl ⟨⟨i, hi⟩, hvi⟩
        · exact Or.inr ⟨⟨i, hi⟩, hvi⟩
    · intro u v hu hv
      rcases Set.mem_iUnion.mp hu with ⟨⟨i, hi⟩, hui⟩
      rcases Set.mem_iUnion.mp hv with ⟨⟨j, hj⟩, hvj⟩
      exact hno (fun h : i = j ↦ hj (h ▸ hi)) hui hvj
  have hncard_union : ∀ (J : Set ι),
      let _ : Fintype J := Fintype.ofFinite J
      (⋃ i : J, P i.1).ncard = ∑ i : J, (P i.1).ncard := by
    intro J
    let _ : Fintype J := Fintype.ofFinite J
    have hfin : ∀ i : J, (P i.1).Finite := fun _ ↦ Set.toFinite _
    have hpair : Pairwise (fun i j : J ↦ Disjoint (P i.1) (P j.1)) :=
      fun i j hij ↦ hdisj (fun h ↦ hij (Subtype.ext h))
    have hcoe : (⋃ i : J, P i.1) = ⋃ i ∈ (Finset.univ : Finset J), P i.1 := by simp
    rw [hcoe]
    have hdisj' : ((Finset.univ : Finset J) : Set J).PairwiseDisjoint (fun i : J ↦ P i.1) :=
      fun i _ j _ hij ↦ hpair hij
    simpa using ncard_biUnion_finset hdisj' (fun i _ ↦ hfin i)
  have hsum_tot : ∑ i : ι, (P i).ncard ≤ Nat.card V := by
    have hdisj' : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint P :=
      fun i _ j _ hij ↦ hdisj hij
    have htot : (⋃ i ∈ (Finset.univ : Finset ι), P i).ncard = ∑ i : ι, (P i).ncard := by
      simpa using ncard_biUnion_finset hdisj' (fun i _ ↦ Set.toFinite _)
    rw [← htot]
    simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  have hsum_tot_r : ((∑ i : ι, w i : ℕ) : ℝ) ≤ (Nat.card V : ℝ) := by exact_mod_cast hsum_tot
  refine ⟨V₁, V₂, hpart, ?_, ?_⟩
  · have h1 := hncard_union I
    change (V₁.ncard : ℝ) ≤ _
    rw [show V₁.ncard = ∑ i : I, w i.1 from h1]
    linarith
  · have h2 := hncard_union Iᶜ
    change (V₂.ncard : ℝ) ≤ _
    rw [show V₂.ncard = ∑ i : (Iᶜ : Set ι), w i.1 from h2]
    linarith

/-- **2/3-Partition Lemma for Parts**: if a finite disjoint family of non-adjacent subsets
partitions `Sᶜ` and every part has size at most `2 * |V| / 3`, then `S` is a `(2/3)`-separator
in the 2-part sense (`IsAlphaSeparator G (2/3) S`). -/
theorem isAlphaSeparator_two_thirds_of_parts_le [Finite V] {G : SimpleGraph V} {S : Set V}
    {ι : Type*} [Finite ι] (P : ι → Set V)
    (hdisj : Pairwise (fun i j ↦ Disjoint (P i) (P j)))
    (hunion : (⋃ i, P i) = Sᶜ)
    (hno : ∀ ⦃i j : ι⦄, i ≠ j → ∀ ⦃u v : V⦄, u ∈ P i → v ∈ P j → ¬ G.Adj u v)
    (hcardP : ∀ i : ι, ((P i).ncard : ℝ) ≤ (2 / 3 : ℝ) * (Nat.card V : ℝ)) :
    IsAlphaSeparator G (2 / 3) S := by
  classical
  by_cases hbig : ∃ i₀ : ι, (Nat.card V : ℝ) / 3 ≤ ((P i₀).ncard : ℝ)
  · rcases hbig with ⟨i₀, hi₀⟩
    let V₁ : Set V := P i₀
    let V₂ : Set V := ⋃ (i : ι) (_ : i ≠ i₀), P i
    refine ⟨V₁, V₂, ⟨?_, ?_, ?_⟩, hcardP i₀, ?_⟩
    · rw [Set.disjoint_left]
      intro v hv1 hv2
      rcases Set.mem_iUnion₂.mp hv2 with ⟨j, hji, hvj⟩
      exact Set.disjoint_left.mp (hdisj hji.symm) hv1 hvj
    · ext v
      rw [← hunion]
      simp only [V₁, V₂, Set.mem_union, Set.mem_iUnion]
      constructor
      · rintro (h | ⟨i, _, h⟩)
        · exact ⟨i₀, h⟩
        · exact ⟨i, h⟩
      · rintro ⟨i, h⟩
        by_cases hi : i = i₀
        · exact Or.inl (hi ▸ h)
        · exact Or.inr ⟨i, hi, h⟩
    · intro u v hu hv
      rcases Set.mem_iUnion₂.mp hv with ⟨j, hji, hvj⟩
      exact hno hji.symm hu hvj
    · have hdisj12 : Disjoint V₁ V₂ := by
        rw [Set.disjoint_left]
        intro v hv1 hv2
        rcases Set.mem_iUnion₂.mp hv2 with ⟨j, hji, hvj⟩
        exact Set.disjoint_left.mp (hdisj hji.symm) hv1 hvj
      have hle : V₁.ncard + V₂.ncard ≤ Nat.card V := by
        rw [← Set.ncard_union_eq hdisj12 (Set.toFinite _) (Set.toFinite _)]
        simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      have hler : (V₁.ncard : ℝ) + (V₂.ncard : ℝ) ≤ (Nat.card V : ℝ) := by exact_mod_cast hle
      linarith
  · push Not at hbig
    have hcardP' : ∀ i : ι, ((P i).ncard : ℝ) ≤ (Nat.card V : ℝ) / 3 := fun i ↦ (hbig i).le
    obtain ⟨V₁, V₂, hpart, h1, h2⟩ := exists_separatorPartition_of_parts_le P hdisj hunion hno
      (by positivity) hcardP'
    exact ⟨V₁, V₂, hpart, by linarith, by linarith⟩

/-- Bridge from component-wise `(2/3)`-balanced separation to the paper's two-part
`IsAlphaSeparator G (2/3) S`. -/
theorem isAlphaSeparator_two_thirds_of_components_le [Finite V] {G : SimpleGraph V}
    {S : Set V}
    (h : ∀ C : (G.induce Sᶜ).ConnectedComponent,
      (C.supp.ncard : ℝ) ≤ (2 / 3 : ℝ) * (Nat.card V : ℝ)) :
    IsAlphaSeparator G (2 / 3) S := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (G.induce Sᶜ).ConnectedComponent := Fintype.ofFinite _
  let P : (G.induce Sᶜ).ConnectedComponent → Set V := fun C ↦ Subtype.val '' C.supp
  have hdisj : Pairwise (fun C₁ C₂ ↦ Disjoint (P C₁) (P C₂)) := by
    intro C₁ C₂ hne
    rw [Set.disjoint_left]
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
    have hx : x₁ = x₂ := Subtype.ext heq.symm
    subst hx
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx₁ hx₂
    exact hne (hx₁.symm.trans hx₂)
  have hunion : (⋃ C, P C) = Sᶜ := by
    ext v
    simp only [P, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨_, x, _, rfl⟩; exact x.2
    · intro hv
      refine ⟨(G.induce Sᶜ).connectedComponentMk ⟨v, hv⟩, ⟨v, hv⟩, ?_, rfl⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
  have hno : ∀ ⦃C₁ C₂ : (G.induce Sᶜ).ConnectedComponent⦄, C₁ ≠ C₂ →
      ∀ ⦃u v : V⦄, u ∈ P C₁ → v ∈ P C₂ → ¬ G.Adj u v := by
    rintro C₁ C₂ hne _ _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩ hadj
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx₁ hx₂
    apply hne
    rw [← hx₁, ← hx₂, SimpleGraph.ConnectedComponent.eq]
    exact (show (G.induce Sᶜ).Adj x₁ x₂ from hadj).reachable
  have hcardP : ∀ C : (G.induce Sᶜ).ConnectedComponent,
      ((P C).ncard : ℝ) ≤ (2 / 3 : ℝ) * (Nat.card V : ℝ) := by
    intro C
    rw [show (P C).ncard = C.supp.ncard from Set.ncard_image_of_injective _ Subtype.coe_injective]
    exact h C
  exact isAlphaSeparator_two_thirds_of_parts_le P hdisj hunion hno hcardP

/-- Bridge from component-wise `(1/2)`-balanced separation to `IsAlphaSeparator G (2/3) S`. -/
theorem isAlphaSeparator_two_thirds_of_half_components_le [Finite V] {G : SimpleGraph V}
    {S : Set V}
    (h : ∀ C : (G.induce Sᶜ).ConnectedComponent, 2 * C.supp.ncard ≤ Nat.card V) :
    IsAlphaSeparator G (2 / 3) S := by
  apply isAlphaSeparator_two_thirds_of_components_le
  intro C
  have hCr : (2 : ℝ) * (C.supp.ncard : ℝ) ≤ (Nat.card V : ℝ) := by exact_mod_cast h C
  linarith

/-- **Component Subset-Sum Characterization** (`main.tex:545-546`): a subset `S ⊆ V` is an
`α`-separator of `G` if and only if there is a subset `J` of connected components of `G - S`
whose total vertex count `k` satisfies `k ≤ α * |V|` and `|V \ S| - k ≤ α * |V|`. -/
theorem isAlphaSeparator_iff_exists_component_subsetSum [Finite V] (G : SimpleGraph V)
    (α : ℝ) (S : Set V) :
    IsAlphaSeparator G α S ↔
      ∃ J : Set (G.induce Sᶜ).ConnectedComponent,
        let _ : Fintype J := Fintype.ofFinite J
        let _ : Fintype (Jᶜ : Set (G.induce Sᶜ).ConnectedComponent) := Fintype.ofFinite _
        ((∑ C : J, C.1.supp.ncard : ℕ) : ℝ) ≤ α * (Nat.card V : ℝ) ∧
        ((∑ C : (Jᶜ : Set (G.induce Sᶜ).ConnectedComponent), C.1.supp.ncard : ℕ) : ℝ) ≤
          α * (Nat.card V : ℝ) := by
  classical
  let _ : Fintype (G.induce Sᶜ).ConnectedComponent := Fintype.ofFinite _
  let P : (G.induce Sᶜ).ConnectedComponent → Set V := fun C ↦ Subtype.val '' C.supp
  have hdisj : Pairwise (fun C₁ C₂ ↦ Disjoint (P C₁) (P C₂)) := by
    intro C₁ C₂ hne
    rw [Set.disjoint_left]
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
    have hx : x₁ = x₂ := Subtype.ext heq.symm
    subst hx
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx₁ hx₂
    exact hne (hx₁.symm.trans hx₂)
  have hncard_iUnion : ∀ (J : Set (G.induce Sᶜ).ConnectedComponent),
      let _ : Fintype J := Fintype.ofFinite J
      (⋃ C : J, P C.1).ncard = ∑ C : J, C.1.supp.ncard := by
    intro J
    let _ : Fintype J := Fintype.ofFinite J
    have hcoe : (⋃ C : J, P C.1) = ⋃ C ∈ (Finset.univ : Finset J), P C.1 := by simp
    rw [hcoe]
    have hdisj' : ((Finset.univ : Finset J) : Set J).PairwiseDisjoint (fun C : J ↦ P C.1) :=
      fun C₁ _ C₂ _ hne ↦ hdisj (fun h ↦ hne (Subtype.ext h))
    rw [ncard_biUnion_finset hdisj' (fun C _ ↦ Set.toFinite _)]
    refine Finset.sum_congr rfl (fun C _ ↦ ?_)
    exact Set.ncard_image_of_injective _ Subtype.coe_injective
  constructor
  · rintro ⟨V₁, V₂, ⟨hd, hu, hno⟩, h1, h2⟩
    let J : Set (G.induce Sᶜ).ConnectedComponent :=
      {C | ∃ x : (Sᶜ : Set V), x ∈ C.supp ∧ x.1 ∈ V₁}
    have hcomp_in : ∀ C : (G.induce Sᶜ).ConnectedComponent,
        (C ∈ J → P C ⊆ V₁) ∧ (C ∉ J → P C ⊆ V₂) := by
      intro C
      constructor
      · intro hC
        rcases hC with ⟨x₀, hx₀, hx₀V1⟩
        rintro _ ⟨x, hx, rfl⟩
        have hreach : (G.induce Sᶜ).Reachable x₀ x := by
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx₀ hx
          exact SimpleGraph.ConnectedComponent.exact (hx₀.trans hx.symm)
        obtain ⟨p⟩ := hreach
        induction p with
        | nil => exact hx₀V1
        | @cons a b c hab _ ih =>
          have hb_supp : b ∈ C.supp := by
            rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx₀ ⊢
            exact (SimpleGraph.ConnectedComponent.eq.mpr ⟨hab.toWalk⟩).symm.trans hx₀
          have hbU : b.1 ∈ V₁ ∪ V₂ := hu.symm ▸ b.2
          have hb1 : b.1 ∈ V₁ := by
            rcases hbU with h | h
            · exact h
            · exact False.elim (hno hx₀V1 h hab)
          exact ih hb_supp hb1 hx
      · intro hC
        rintro _ ⟨x, hx, rfl⟩
        have hxU : x.1 ∈ V₁ ∪ V₂ := hu.symm ▸ x.2
        exact hxU.resolve_left (fun hx1 ↦ hC ⟨x, hx, hx1⟩)
    have hJ1 : (⋃ C : J, P C.1) = V₁ := by
      ext v
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨⟨C, hC⟩, hv⟩; exact (hcomp_in C).1 hC hv
      · intro hv
        have hvS : v ∈ Sᶜ := hu ▸ Or.inl hv
        let C := (G.induce Sᶜ).connectedComponentMk ⟨v, hvS⟩
        have hCJ : C ∈ J :=
          ⟨⟨v, hvS⟩, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, hv⟩
        exact ⟨⟨C, hCJ⟩, ⟨⟨v, hvS⟩, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, rfl⟩⟩
    have hJ2 : (⋃ C : (Jᶜ : Set (G.induce Sᶜ).ConnectedComponent), P C.1) = V₂ := by
      ext v
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨⟨C, hC⟩, hv⟩; exact (hcomp_in C).2 hC hv
      · intro hv
        have hvS : v ∈ Sᶜ := hu ▸ Or.inr hv
        let C := (G.induce Sᶜ).connectedComponentMk ⟨v, hvS⟩
        have hCJc : C ∈ Jᶜ := by
          intro hC
          have hv1 : v ∈ V₁ := (hcomp_in C).1 hC
            ⟨⟨v, hvS⟩, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, rfl⟩
          exact Set.disjoint_left.mp hd hv1 hv
        exact ⟨⟨C, hCJc⟩, ⟨⟨v, hvS⟩,
          (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, rfl⟩⟩
    refine ⟨J, ?_, ?_⟩
    · have h := hncard_iUnion J
      rw [hJ1] at h
      rw [← h]
      exact h1
    · have h := hncard_iUnion Jᶜ
      rw [hJ2] at h
      rw [← h]
      exact h2
  · rintro ⟨J, hJ1, hJ2⟩
    refine ⟨⋃ C : J, P C.1, ⋃ C : (Jᶜ : Set (G.induce Sᶜ).ConnectedComponent), P C.1,
      ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [Set.disjoint_left]
      intro v hv1 hv2
      rcases Set.mem_iUnion.mp hv1 with ⟨⟨C₁, hC₁⟩, hvC₁⟩
      rcases Set.mem_iUnion.mp hv2 with ⟨⟨C₂, hC₂⟩, hvC₂⟩
      have hne : C₁ ≠ C₂ := fun h ↦ hC₂ (h ▸ hC₁)
      exact Set.disjoint_left.mp (hdisj hne) hvC₁ hvC₂
    · ext v
      simp only [Set.mem_union, Set.mem_iUnion, P, Set.mem_image]
      constructor
      · rintro (⟨_, x, _, rfl⟩ | ⟨_, x, _, rfl⟩)
        · exact x.2
        · exact x.2
      · intro hv
        let C := (G.induce Sᶜ).connectedComponentMk ⟨v, hv⟩
        by_cases hC : C ∈ J
        · exact Or.inl ⟨⟨C, hC⟩, ⟨v, hv⟩,
            (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, rfl⟩
        · exact Or.inr ⟨⟨C, hC⟩, ⟨v, hv⟩,
            (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, rfl⟩
    · intro u v hu hv hadj
      rcases Set.mem_iUnion.mp hu with ⟨⟨C₁, hC₁⟩, x₁, hx₁, rfl⟩
      rcases Set.mem_iUnion.mp hv with ⟨⟨C₂, hC₂⟩, x₂, hx₂, rfl⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx₁ hx₂
      dsimp only at hx₁ hx₂
      have heq : C₁ = C₂ := by
        rw [← hx₁, ← hx₂, SimpleGraph.ConnectedComponent.eq]
        exact (show (G.induce Sᶜ).Adj x₁ x₂ from hadj).reachable
      exact hC₂ (heq ▸ hC₁)
    · rw [hncard_iUnion J]; exact hJ1
    · rw [hncard_iUnion Jᶜ]; exact hJ2

end GreedyAndBridges

/-! ### 3. Disproof of the Literal Constant in `lemma:balance-sep` (`main.tex:587`) -/

section BalanceSepDisproof

/-- `K_3` is `(2/3, 1)`-balanced-separable: every induced subgraph of `K_3` admits a
`(2/3)`-separator of size at most `1`. -/
theorem isAlphaBalancedSeparable_completeGraph_fin3_two_thirds :
    IsAlphaBalancedSeparable (⊤ : SimpleGraph (Fin 3)) (2 / 3) (fun _ ↦ 1) := by
  classical
  intro X
  by_cases hne : X.Nonempty
  · obtain ⟨v₀, hv₀⟩ := hne
    let S : Set X := {⟨v₀, hv₀⟩}
    have hcardX : Nat.card X ≤ 3 := by
      have : Nat.card X ≤ Nat.card (Fin 3) :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      simpa using this
    have hScard : S.ncard ≤ 1 := by simp [S]
    refine ⟨S, ⟨Sᶜ, ∅, ⟨Set.disjoint_empty _, by simp, fun _ _ _ h ↦ h.elim⟩, ?_, ?_⟩, hScard⟩
    · have hcardSc : (Sᶜ : Set X).ncard + 1 = Nat.card X := by
        have h1 := Set.ncard_add_ncard_compl S (Set.toFinite _)
        have hS1 : S.ncard = 1 := Set.ncard_singleton _
        omega
      have h1r : ((Sᶜ : Set X).ncard : ℝ) + 1 = (Nat.card X : ℝ) := by exact_mod_cast hcardSc
      have h3r : (Nat.card X : ℝ) ≤ 3 := by exact_mod_cast hcardX
      linarith
    · simp
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    refine ⟨∅, ⟨∅, ∅, ⟨Set.empty_disjoint _, ?_, fun _ _ h ↦ h.elim⟩, ?_, ?_⟩, by simp⟩
    · ext ⟨x, hx⟩; exact hx.elim
    · simp
    · simp

/-- `K_3` admits no `(3/5)`-separator of size at most `1`. -/
theorem not_exists_alphaSeparator_completeGraph_fin3_three_fifths :
    ¬ ∃ S : Set (Fin 3), IsAlphaSeparator (⊤ : SimpleGraph (Fin 3)) (3 / 5) S ∧ S.ncard ≤ 1 := by
  rintro ⟨S, ⟨V₁, V₂, ⟨hd, hu, hno⟩, h1, h2⟩, hScard⟩
  have hcard : Nat.card (Fin 3) = 3 := by simp
  rw [hcard] at h1 h2
  have h1n : V₁.ncard ≤ 1 := by
    have : (V₁.ncard : ℝ) < 2 := by linarith
    have : V₁.ncard < 2 := by exact_mod_cast this
    omega
  have h2n : V₂.ncard ≤ 1 := by
    have : (V₂.ncard : ℝ) < 2 := by linarith
    have : V₂.ncard < 2 := by exact_mod_cast this
    omega
  have hsum : V₁.ncard + V₂.ncard + S.ncard = 3 := by
    have hc := Set.ncard_add_ncard_compl S (Set.toFinite _)
    rw [← hu, Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _), hcard] at hc
    omega
  have h1e : V₁.ncard = 1 := by omega
  have h2e : V₂.ncard = 1 := by omega
  obtain ⟨u, hu1⟩ := Set.nonempty_of_ncard_ne_zero (by omega : V₁.ncard ≠ 0)
  obtain ⟨v, hv2⟩ := Set.nonempty_of_ncard_ne_zero (by omega : V₂.ncard ≠ 0)
  have huv : u ≠ v := fun h ↦ Set.disjoint_left.mp hd hu1 (h ▸ hv2)
  exact hno hu1 hv2 huv

/-- **Disproof of literal `lemma:balance-sep` (`main.tex:587`, integer ceiling)**: for `β = 2/3`,
`ε = 1/10`, `s ≡ 1`, and `G = K_3`, the literal expression `2 ^ ⌈log_β (1 / ε)⌉` is strictly less
than `1` (because `log_{2/3}(10) < 0`), so no `(1/2 + ε)`-separator of size at most
`2 ^ ⌈log_β (1 / ε)⌉ * s(3)` exists. -/
theorem not_balance_sep_literal_intCeil :
    ¬ (∀ (ε β : ℝ) (s : ℕ → ℕ), 0 < ε → ε < 1 / 2 → 0 < β → β < 1 → Monotone s →
        ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
          IsAlphaBalancedSeparable G β s →
          ∃ S : Set V, IsAlphaSeparator G (1 / 2 + ε) S ∧
            (S.ncard : ℝ) ≤ (2 : ℝ) ^ (⌈Real.logb β (1 / ε)⌉ : ℤ) * (s (Fintype.card V) : ℝ)) := by
  intro h
  obtain ⟨S, hS, hScard⟩ := h (1 / 10) (2 / 3) (fun _ ↦ 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) monotone_const (Fin 3) (⊤ : SimpleGraph (Fin 3))
    isAlphaBalancedSeparable_completeGraph_fin3_two_thirds
  have hlog_neg : Real.logb (2 / 3 : ℝ) (1 / (1 / 10 : ℝ)) < 0 := by
    rw [Real.logb]
    have hnum : 0 < Real.log (1 / (1 / 10 : ℝ)) := Real.log_pos (by norm_num)
    have hden : Real.log (2 / 3 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    exact div_neg_of_pos_of_neg hnum hden
  have hceil_le : (⌈Real.logb (2 / 3 : ℝ) (1 / (1 / 10 : ℝ))⌉ : ℤ) ≤ 0 :=
    Int.ceil_le.mpr (by exact_mod_cast hlog_neg.le)
  have hpow_le : (2 : ℝ) ^ (⌈Real.logb (2 / 3 : ℝ) (1 / (1 / 10 : ℝ))⌉ : ℤ) ≤ 1 := by
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hceil_le
    simpa using this
  have hle1 : (S.ncard : ℝ) ≤ 1 := by
    have : (S.ncard : ℝ) ≤ (2 : ℝ) ^ (⌈Real.logb (2 / 3 : ℝ) (1 / (1 / 10 : ℝ))⌉ : ℤ) * 1 := by
      simpa using hScard
    linarith
  have hle1n : S.ncard ≤ 1 := by exact_mod_cast hle1
  have hα : (1 / 2 : ℝ) + 1 / 10 = 3 / 5 := by norm_num
  rw [hα] at hS
  exact not_exists_alphaSeparator_completeGraph_fin3_three_fifths ⟨S, hS, hle1n⟩

/-- **Disproof of literal `lemma:balance-sep` (`main.tex:587`, natural ceiling)**: even under
`Nat.ceil`, `log_{2/3}(10) < 0` yields `⌈log_{2/3}(10)⌉₊ = 0` and factor `2 ^ 0 = 1`, which still
fails for `G = K_3` at `β = 2/3, ε = 1/10, s ≡ 1`. -/
theorem not_balance_sep_literal_natCeil :
    ¬ (∀ (ε β : ℝ) (s : ℕ → ℕ), 0 < ε → ε < 1 / 2 → 0 < β → β < 1 → Monotone s →
        ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
          IsAlphaBalancedSeparable G β s →
          ∃ S : Set V, IsAlphaSeparator G (1 / 2 + ε) S ∧
            S.ncard ≤ 2 ^ ⌈Real.logb β (1 / ε)⌉₊ * s (Fintype.card V)) := by
  intro h
  obtain ⟨S, hS, hScard⟩ := h (1 / 10) (2 / 3) (fun _ ↦ 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) monotone_const (Fin 3) (⊤ : SimpleGraph (Fin 3))
    isAlphaBalancedSeparable_completeGraph_fin3_two_thirds
  have hlog_neg : Real.logb (2 / 3 : ℝ) (1 / (1 / 10 : ℝ)) < 0 := by
    rw [Real.logb]
    have hnum : 0 < Real.log (1 / (1 / 10 : ℝ)) := Real.log_pos (by norm_num)
    have hden : Real.log (2 / 3 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    exact div_neg_of_pos_of_neg hnum hden
  have hceil_zero : ⌈Real.logb (2 / 3 : ℝ) (1 / (1 / 10 : ℝ))⌉₊ = 0 :=
    Nat.ceil_eq_zero.mpr hlog_neg.le
  rw [hceil_zero] at hScard
  simp only [pow_zero, one_mul] at hScard
  have hα : (1 / 2 : ℝ) + 1 / 10 = 3 / 5 := by norm_num
  rw [hα] at hS
  exact not_exists_alphaSeparator_completeGraph_fin3_three_fifths ⟨S, hS, hScard⟩

end BalanceSepDisproof

/-! ### 4. Repaired Rebalancing Lemma (`lemma:balance-sep`, `main.tex:582-597`) -/

section BalanceSepRepair

variable {V : Type*}

/-- Sharp rebalancing multiplier `c(β, ε) = 2 ^ ⌈log_{1/β} (1 / ε)⌉₊` for `lemma:balance-sep`. -/
noncomputable def rebalanceFactor (β ε : ℝ) : ℕ :=
  2 ^ ⌈Real.logb (1 / β) (1 / ε)⌉₊

private lemma pow_le_of_ceil_logb {β ε : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hε0 : 0 < ε) :
    β ^ ⌈Real.logb (1 / β) (1 / ε)⌉₊ ≤ ε := by
  set k : ℕ := ⌈Real.logb (1 / β) (1 / ε)⌉₊
  have hinv_gt : 1 < 1 / β := one_lt_one_div hβ0 hβ1
  have hlog_pos : 0 < Real.log (1 / β) := Real.log_pos hinv_gt
  have hle : Real.logb (1 / β) (1 / ε) ≤ (k : ℝ) := Nat.le_ceil _
  rw [Real.logb, div_le_iff₀ hlog_pos] at hle
  have hlog_inv_β : Real.log (1 / β) = -Real.log β := by rw [one_div, Real.log_inv]
  have hlog_inv_ε : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
  rw [hlog_inv_β, hlog_inv_ε] at hle
  have hprod : (k : ℝ) * Real.log β ≤ Real.log ε := by linarith
  have hpow : Real.log (β ^ k) ≤ Real.log ε := by
    rw [Real.log_pow]
    exact hprod
  exact (Real.log_le_log_iff (pow_pos hβ0 _) hε0).mp hpow

/-- Recursive binary decomposition of a subset `X ⊆ V` into at most `2 ^ l` pairwise non-adjacent
leaves of size at most `β ^ l * |X|`, removing a union of separators of total size at most
`(2 ^ l - 1) * s(|X|)`. -/
private lemma exists_recursive_decomposition [Finite V] {G : SimpleGraph V} {β : ℝ} {s : ℕ → ℕ}
    (hβ0 : 0 < β) (hs : Monotone s) (hG : IsAlphaBalancedSeparable G β s) :
    ∀ (l : ℕ) (X : Set V),
      ∃ (S : Set V) (ι : Type) (_ : Fintype ι) (P : ι → Set V),
        S ⊆ X ∧
        S.ncard ≤ (2 ^ l - 1) * s X.ncard ∧
        Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
        (⋃ i, P i) = X \ S ∧
        (∀ ⦃i j : ι⦄, i ≠ j → ∀ ⦃u v : V⦄, u ∈ P i → v ∈ P j → ¬ G.Adj u v) ∧
        (∀ i : ι, ((P i).ncard : ℝ) ≤ β ^ l * (X.ncard : ℝ)) := by
  intro l
  induction l with
  | zero =>
    intro X
    refine ⟨∅, Unit, inferInstance, fun _ ↦ X, Set.empty_subset X, by simp, ?_, ?_, ?_, ?_⟩
    · intro i j hij; exact absurd (Subsingleton.elim i j) hij
    · simp [Set.iUnion_const]
    · intro i j hij; exact absurd (Subsingleton.elim i j) hij
    · intro _; simp
  | succ l ih =>
    intro X
    obtain ⟨SX, ⟨A₁, A₂, ⟨hAd, hAu, hAno⟩, hA1, hA2⟩, hSXcard⟩ := hG X
    let S₀ : Set V := Subtype.val '' SX
    let X₁ : Set V := Subtype.val '' A₁
    let X₂ : Set V := Subtype.val '' A₂
    have hXcard' : Nat.card X = X.ncard := Nat.card_coe_set_eq X
    have hS0_sub : S₀ ⊆ X := by rintro _ ⟨x, _, rfl⟩; exact x.2
    have hX1_sub : X₁ ⊆ X := by rintro _ ⟨x, _, rfl⟩; exact x.2
    have hX2_sub : X₂ ⊆ X := by rintro _ ⟨x, _, rfl⟩; exact x.2
    have hS0_card : S₀.ncard ≤ s X.ncard := by
      rw [Set.ncard_image_of_injective _ Subtype.coe_injective, ← hXcard']
      exact hSXcard
    have hX1_card : (X₁.ncard : ℝ) ≤ β * (X.ncard : ℝ) := by
      rw [Set.ncard_image_of_injective _ Subtype.coe_injective, ← hXcard']
      exact hA1
    have hX2_card : (X₂.ncard : ℝ) ≤ β * (X.ncard : ℝ) := by
      rw [Set.ncard_image_of_injective _ Subtype.coe_injective, ← hXcard']
      exact hA2
    have hX12_disj : Disjoint X₁ X₂ := Set.disjoint_image_of_injective Subtype.coe_injective hAd
    have hX12_union : X₁ ∪ X₂ = X \ S₀ := by
      ext v
      simp only [X₁, X₂, S₀, Set.mem_union, Set.mem_image, Set.mem_sdiff]
      constructor
      · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
        · refine ⟨x.2, ?_⟩
          rintro ⟨y, hy, hyx⟩
          have heq : y = x := Subtype.ext hyx
          subst heq
          have hxS : y ∈ SXᶜ := hAu ▸ Or.inl hx
          exact hxS hy
        · refine ⟨x.2, ?_⟩
          rintro ⟨y, hy, hyx⟩
          have heq : y = x := Subtype.ext hyx
          subst heq
          have hxS : y ∈ SXᶜ := hAu ▸ Or.inr hx
          exact hxS hy
      · rintro ⟨hvX, hvS⟩
        have hvSc : (⟨v, hvX⟩ : X) ∈ SXᶜ := fun hmem ↦ hvS ⟨⟨v, hvX⟩, hmem, rfl⟩
        rw [← hAu] at hvSc
        rcases hvSc with h1 | h2
        · exact Or.inl ⟨⟨v, hvX⟩, h1, rfl⟩
        · exact Or.inr ⟨⟨v, hvX⟩, h2, rfl⟩
    have hX12_no : ∀ ⦃u v : V⦄, u ∈ X₁ → v ∈ X₂ → ¬ G.Adj u v := by
      rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hadj
      exact hAno hx hy hadj
    obtain ⟨S₁, ι₁, hF₁, P₁, hS1_sub, hS1_card, hP1_disj, hP1_un, hP1_no, hP1_le⟩ := ih X₁
    obtain ⟨S₂, ι₂, hF₂, P₂, hS2_sub, hS2_card, hP2_disj, hP2_un, hP2_no, hP2_le⟩ := ih X₂
    refine ⟨S₀ ∪ (S₁ ∪ S₂), ι₁ ⊕ ι₂, inferInstance, Sum.elim P₁ P₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Set.union_subset hS0_sub (Set.union_subset (hS1_sub.trans hX1_sub)
        (hS2_sub.trans hX2_sub))
    · have hX1_le : X₁.ncard ≤ X.ncard := Set.ncard_le_ncard hX1_sub (Set.toFinite _)
      have hX2_le : X₂.ncard ≤ X.ncard := Set.ncard_le_ncard hX2_sub (Set.toFinite _)
      have hS1_le : S₁.ncard ≤ (2 ^ l - 1) * s X.ncard :=
        hS1_card.trans (Nat.mul_le_mul_left _ (hs hX1_le))
      have hS2_le : S₂.ncard ≤ (2 ^ l - 1) * s X.ncard :=
        hS2_card.trans (Nat.mul_le_mul_left _ (hs hX2_le))
      have hu1 : (S₀ ∪ (S₁ ∪ S₂)).ncard ≤ S₀.ncard + (S₁ ∪ S₂).ncard :=
        Set.ncard_union_le _ _
      have hu2 : (S₁ ∪ S₂).ncard ≤ S₁.ncard + S₂.ncard := Set.ncard_union_le _ _
      have hpow_pos : 1 ≤ 2 ^ l := Nat.one_le_two_pow
      have hpow_eq : 2 ^ (l + 1) - 1 = 1 + (2 ^ l - 1) + (2 ^ l - 1) := by
        rw [pow_succ]; omega
      rw [hpow_eq, add_mul, add_mul, one_mul]
      omega
    · rintro (i₁ | i₂) (j₁ | j₂) hne
      · exact hP1_disj (fun h ↦ hne (congrArg Sum.inl h))
      · refine hX12_disj.mono ?_ ?_
        · intro x hx; exact (hP1_un ▸ Set.mem_iUnion.mpr ⟨i₁, hx⟩).1
        · intro x hx; exact (hP2_un ▸ Set.mem_iUnion.mpr ⟨j₂, hx⟩).1
      · refine hX12_disj.symm.mono ?_ ?_
        · intro x hx; exact (hP2_un ▸ Set.mem_iUnion.mpr ⟨i₂, hx⟩).1
        · intro x hx; exact (hP1_un ▸ Set.mem_iUnion.mpr ⟨j₁, hx⟩).1
      · exact hP2_disj (fun h ↦ hne (congrArg Sum.inr h))
    · ext v
      simp only [Set.mem_iUnion, Sum.exists, Sum.elim_inl, Sum.elim_inr, Set.mem_sdiff,
        Set.mem_union]
      constructor
      · rintro (⟨i, hv⟩ | ⟨j, hv⟩)
        · have hv1 : v ∈ X₁ \ S₁ := hP1_un ▸ Set.mem_iUnion.mpr ⟨i, hv⟩
          have hvX : v ∈ X \ S₀ := hX12_union ▸ Or.inl hv1.1
          refine ⟨hvX.1, ?_⟩
          rintro (h0 | h1 | h2)
          · exact hvX.2 h0
          · exact hv1.2 h1
          · exact Set.disjoint_left.mp hX12_disj hv1.1 (hS2_sub h2)
        · have hv2 : v ∈ X₂ \ S₂ := hP2_un ▸ Set.mem_iUnion.mpr ⟨j, hv⟩
          have hvX : v ∈ X \ S₀ := hX12_union ▸ Or.inr hv2.1
          refine ⟨hvX.1, ?_⟩
          rintro (h0 | h1 | h2)
          · exact hvX.2 h0
          · exact Set.disjoint_left.mp hX12_disj (hS1_sub h1) hv2.1
          · exact hv2.2 h2
      · rintro ⟨hvX, hnot⟩
        push Not at hnot
        have hvX12 : v ∈ X₁ ∪ X₂ := hX12_union.symm ▸ ⟨hvX, hnot.1⟩
        rcases hvX12 with hv1 | hv2
        · have hv' : v ∈ ⋃ i, P₁ i := hP1_un.symm ▸ ⟨hv1, hnot.2.1⟩
          rcases Set.mem_iUnion.mp hv' with ⟨i, hi⟩
          exact Or.inl ⟨i, hi⟩
        · have hv' : v ∈ ⋃ j, P₂ j := hP2_un.symm ▸ ⟨hv2, hnot.2.2⟩
          rcases Set.mem_iUnion.mp hv' with ⟨j, hj⟩
          exact Or.inr ⟨j, hj⟩
    · rintro (i₁ | i₂) (j₁ | j₂) hne u v hu hv
      · exact hP1_no (fun h ↦ hne (congrArg Sum.inl h)) hu hv
      · exact hX12_no (hP1_un ▸ Set.mem_iUnion.mpr ⟨i₁, hu⟩).1
          (hP2_un ▸ Set.mem_iUnion.mpr ⟨j₂, hv⟩).1
      · intro hadj
        exact hX12_no (hP1_un ▸ Set.mem_iUnion.mpr ⟨j₁, hv⟩).1
          (hP2_un ▸ Set.mem_iUnion.mpr ⟨i₂, hu⟩).1 hadj.symm
      · exact hP2_no (fun h ↦ hne (congrArg Sum.inr h)) hu hv
    · rintro (i₁ | i₂)
      · calc
          ((P₁ i₁).ncard : ℝ) ≤ β ^ l * (X₁.ncard : ℝ) := hP1_le i₁
          _ ≤ β ^ l * (β * (X.ncard : ℝ)) :=
              mul_le_mul_of_nonneg_left hX1_card (pow_nonneg hβ0.le l)
          _ = β ^ (l + 1) * (X.ncard : ℝ) := by rw [pow_succ]; ring
      · calc
          ((P₂ i₂).ncard : ℝ) ≤ β ^ l * (X₂.ncard : ℝ) := hP2_le i₂
          _ ≤ β ^ l * (β * (X.ncard : ℝ)) :=
              mul_le_mul_of_nonneg_left hX2_card (pow_nonneg hβ0.le l)
          _ = β ^ (l + 1) * (X.ncard : ℝ) := by rw [pow_succ]; ring

/-- **Repaired Lemma `lemma:balance-sep`** (`main.tex:582-588`): for any `ε ∈ (0, 1/2)`,
`β ∈ (0, 1)`, non-decreasing `s : ℕ → ℕ`, and finite `(β, s)`-balanced-separable graph `G`,
there exists a `(1/2 + ε)`-separator `S` of `G` of size at most
`rebalanceFactor β ε * s(|V|)` where `rebalanceFactor β ε = 2 ^ ⌈log_{1/β} (1 / ε)⌉₊`. -/
theorem exists_alphaSeparator_rebalance [Finite V] {G : SimpleGraph V} {ε β : ℝ} {s : ℕ → ℕ}
    (hε0 : 0 < ε) (hβ0 : 0 < β) (hβ1 : β < 1) (hs : Monotone s)
    (hG : IsAlphaBalancedSeparable G β s) :
    ∃ S : Set V, IsAlphaSeparator G (1 / 2 + ε) S ∧
      S.ncard ≤ rebalanceFactor β ε * s (Nat.card V) := by
  let l : ℕ := ⌈Real.logb (1 / β) (1 / ε)⌉₊
  obtain ⟨S, ι, hF, P, -, hScard, hP_disj, hP_un, hP_no, hP_le⟩ :=
    exists_recursive_decomposition hβ0 hs hG l Set.univ
  have hβl : β ^ l ≤ ε := pow_le_of_ceil_logb hβ0 hβ1 hε0
  have hun : (⋃ i, P i) = Sᶜ := by
    rw [hP_un]
    ext x
    simp
  have hP_le' : ∀ i : ι, ((P i).ncard : ℝ) ≤ ε * (Nat.card V : ℝ) := by
    intro i
    calc
      ((P i).ncard : ℝ) ≤ β ^ l * ((Set.univ : Set V).ncard : ℝ) := hP_le i
      _ = β ^ l * (Nat.card V : ℝ) := by rw [Set.ncard_univ]
      _ ≤ ε * (Nat.card V : ℝ) := mul_le_mul_of_nonneg_right hβl (Nat.cast_nonneg _)
  obtain ⟨V₁, V₂, hpart, h1, h2⟩ :=
    exists_separatorPartition_of_parts_le P hP_disj hun hP_no
      (mul_nonneg hε0.le (Nat.cast_nonneg _)) hP_le'
  refine ⟨S, ⟨V₁, V₂, hpart, ?_, ?_⟩, ?_⟩
  · have hn : (0 : ℝ) ≤ (Nat.card V : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have hn : (0 : ℝ) ≤ (Nat.card V : ℝ) := Nat.cast_nonneg _
    nlinarith
  · rw [Set.ncard_univ] at hScard
    exact hScard.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ 1))

/-- Hereditary form of repaired `lemma:balance-sep`: every finite `(β, s)`-balanced-separable
graph `G` is `(1/2 + ε, fun n ↦ rebalanceFactor β ε * s n)`-balanced-separable. -/
theorem isAlphaBalancedSeparable_rebalance [Finite V] {G : SimpleGraph V} {ε β : ℝ} {s : ℕ → ℕ}
    (hε0 : 0 < ε) (hβ0 : 0 < β) (hβ1 : β < 1) (hs : Monotone s)
    (hG : IsAlphaBalancedSeparable G β s) :
    IsAlphaBalancedSeparable G (1 / 2 + ε) (fun n ↦ rebalanceFactor β ε * s n) := by
  intro X
  exact exists_alphaSeparator_rebalance hε0 hβ0 hβ1 hs (hG.induce X)

end BalanceSepRepair

end Papers.arxiv_2608_04583
