module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Zinchenko, "Two Types of Cards in
   Kelly-Ulam Conjecture", arXiv:2611.13728 (v1), https://arxiv.org/abs/2611.13728v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-!
# Two Types of Cards in the Kelly–Ulam Conjecture: Preliminaries and Reduction

This module formalizes Section 1.2 (Preliminaries) and Section 2 (Reducing to main case) of
Max Zinchenko, *Two Types of Cards in Kelly-Ulam Conjecture* (`arXiv:2611.13728v1`).

## Main declarations

* `Papers.arxiv_2611_13728.card`: vertex-deleted subgraph `G - v`.
* `Papers.arxiv_2611_13728.SameDeck`: deck-equivalence relation `G ~ H`.
* `Papers.arxiv_2611_13728.cardTypeCount`: number of isomorphism classes of cards `t(G)`.
* `Papers.arxiv_2611_13728.kelly_card_edgeFinset_eq`: edge-count preservation.
* `Papers.arxiv_2611_13728.iso_of_sameDeck_of_card_degree_const`: reconstruction criterion.
* `Papers.arxiv_2611_13728.reduction_of_counterexample`: reduction to `{d, d + 1}`.
* `Papers.arxiv_2611_13728.Counterexample`: minimal counterexample bundle and parameters.
* `Papers.arxiv_2611_13728.Counterexample.compl`: complement counterexample duality.

## Source correspondence

* Section 1.2 (`Ulam_s_conjecture________________.tex:97-118`): `card`, `SameDeck`,
  `cardTypeCount`.
* Lemma `l2.1`: `kelly_card_edgeFinset_eq`, `kelly_degree_eq`, `degree_eq_of_card_iso`.
* Lemma `l2.2`: `iso_of_sameDeck_of_card_degree_const`.
* Proposition `p2.3`: `reduction_of_counterexample`.
* Lemma `l2.4`: `card_iso_of_same_degree`, `sameDeck_parameters`.
* Lemma `l2.5`: `Counterexample.compl`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2611_13728

open SimpleGraph

section CardDefs

variable {V : Type*}

/-- The vertex-deleted card `G - v`, defined as the subgraph of `G` induced on `{x : V | x ≠ v}`. -/
def card (G : SimpleGraph V) (v : V) : SimpleGraph {x : V // x ≠ v} :=
  G.induce {x : V | x ≠ v}

/-- Scoped decidability of adjacency in a vertex-deleted card `card G v`. -/
scoped instance instDecidableRelCardAdj (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    DecidableRel (card G v).Adj :=
  fun a b => inferInstanceAs (Decidable (G.Adj a.1 b.1))

/-- Scoped finiteness of the vertex subtype `{x : V // x ≠ v}` via classical decidability. -/
scoped instance instFintypeNe [Fintype V] [DecidableEq V] (v : V) :
    Fintype {x : V // x ≠ v} :=
  Subtype.fintype (fun x : V => x ≠ v)

/-- Unfolding lemma for `card`. -/
theorem card_def (G : SimpleGraph V) (v : V) :
    card G v = G.induce {x : V | x ≠ v} := rfl

/-- Adjacency in `card G v` is adjacency in `G` on the underlying vertices. -/
@[simp, grind =] theorem card_adj (G : SimpleGraph V) (v : V) (x y : {x : V // x ≠ v}) :
    (card G v).Adj x y ↔ G.Adj x.1 y.1 := Iff.rfl

/-- Complement commutes with taking a vertex-deleted card. -/
theorem card_compl (G : SimpleGraph V) (v : V) :
    card Gᶜ v = (card G v)ᶜ := by
  ext x y
  simp [card_adj, compl_adj, Subtype.ext_iff]

/-- Setoid on `V` relating vertices whose vertex-deleted cards are isomorphic. -/
def cardIsoSetoid (G : SimpleGraph V) : Setoid V where
  r u v := Nonempty (card G u ≃g card G v)
  iseqv :=
    ⟨fun _ => ⟨Iso.refl⟩,
     fun ⟨e⟩ => ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩

/-- Two graphs `G` and `H` on the same vertex set `V` have the same deck (`G ~ H`) if there is a
permutation `σ` of `V` such that `G - v ≅ H - σ v` for every `v : V`. -/
def SameDeck (G H : SimpleGraph V) : Prop :=
  ∃ σ : Equiv.Perm V, ∀ v : V, Nonempty (card G v ≃g card H (σ v))

/-- Unfolding lemma for `SameDeck`. -/
theorem sameDeck_def (G H : SimpleGraph V) :
    SameDeck G H = (∃ σ : Equiv.Perm V, ∀ v : V, Nonempty (card G v ≃g card H (σ v))) := rfl

/-- Equivalence characterization of `SameDeck`. -/
@[simp, grind =] theorem sameDeck_iff (G H : SimpleGraph V) :
    SameDeck G H ↔ ∃ σ : Equiv.Perm V, ∀ v : V, Nonempty (card G v ≃g card H (σ v)) :=
  Iff.rfl

/-- Symmetry of `SameDeck`. -/
theorem SameDeck.symm {G H : SimpleGraph V} (h : SameDeck G H) : SameDeck H G := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨σ.symm, fun v => ?_⟩
  obtain ⟨e⟩ := hσ (σ.symm v)
  rw [Equiv.apply_symm_apply] at e
  exact ⟨e.symm⟩

/-- Transitivity of `SameDeck`. -/
theorem SameDeck.trans {G K H : SimpleGraph V} (h₁ : SameDeck G K) (h₂ : SameDeck K H) :
    SameDeck G H := by
  obtain ⟨σ₁, hσ₁⟩ := h₁
  obtain ⟨σ₂, hσ₂⟩ := h₂
  refine ⟨σ₁.trans σ₂, fun v => ?_⟩
  obtain ⟨e₁⟩ := hσ₁ v
  obtain ⟨e₂⟩ := hσ₂ (σ₁ v)
  exact ⟨e₁.trans e₂⟩

/-- Complement graphs have the same deck when `G` and `H` do. -/
theorem SameDeck.compl {G H : SimpleGraph V} (h : SameDeck G H) : SameDeck Gᶜ Hᶜ := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨σ, fun v => ?_⟩
  obtain ⟨e⟩ := hσ v
  refine ⟨{ toEquiv := e.toEquiv, map_rel_iff' := fun {x y} => ?_ }⟩
  have h1 : (card H (σ v)).Adj (e x) (e y) ↔ (card G v).Adj x y := e.map_rel_iff
  have h2 : (e x).1 = (e y).1 ↔ x.1 = y.1 :=
    Subtype.val_injective.eq_iff.trans
      (e.injective.eq_iff.trans Subtype.val_injective.eq_iff.symm)
  change (card Hᶜ (σ v)).Adj (e x) (e y) ↔ (card Gᶜ v).Adj x y
  simp only [card_adj, compl_adj] at h1 ⊢
  simp [h1, h2]

/-- Isomorphic graphs have the same deck. -/
theorem SameDeck.of_iso {G H : SimpleGraph V} (e : G ≃g H) : SameDeck G H := by
  refine ⟨e.toEquiv, fun v => ⟨{
    toEquiv := {
      toFun := fun x => ⟨e x.1, fun h => x.2 (e.injective h)⟩
      invFun := fun y => ⟨e.symm y.1, fun h => y.2 (by simpa using congrArg e h)⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
    map_rel_iff' := fun {x y} => e.map_rel_iff }⟩⟩

/-- The number `t(G)` of isomorphism classes among the vertex-deleted cards of `G`. -/
noncomputable def cardTypeCount (G : SimpleGraph V) : ℕ :=
  Nat.card (Quotient (cardIsoSetoid G))

/-- `cardTypeCount` is invariant under graph complementation. -/
theorem cardTypeCount_compl (G : SimpleGraph V) :
    cardTypeCount Gᶜ = cardTypeCount G := by
  classical
  have hrel : ∀ u v : V, (cardIsoSetoid Gᶜ).r u v ↔ (cardIsoSetoid G).r u v := by
    intro u v
    constructor
    · rintro ⟨e⟩
      refine ⟨{ toEquiv := e.toEquiv, map_rel_iff' := fun {x y} => ?_ }⟩
      change (card G v).Adj (e x) (e y) ↔ (card G u).Adj x y
      by_cases hxy : x = y
      · subst hxy; simp [SimpleGraph.irrefl]
      · have he : e x ≠ e y := fun h => hxy (e.injective h)
        have h1 : (card Gᶜ v).Adj (e x) (e y) ↔ (card Gᶜ u).Adj x y := e.map_rel_iff
        have hne1 : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
        have hne2 : (e x).1 ≠ (e y).1 := fun h => he (Subtype.ext h)
        simp only [card_adj, compl_adj, hne1, hne2, ne_eq, not_false_eq_true, true_and] at h1
        simp only [card_adj]
        exact not_iff_not.mp h1
    · rintro ⟨e⟩
      refine ⟨{ toEquiv := e.toEquiv, map_rel_iff' := fun {x y} => ?_ }⟩
      have h1 : (card G v).Adj (e x) (e y) ↔ (card G u).Adj x y := e.map_rel_iff
      have h2 : (e x).1 = (e y).1 ↔ x.1 = y.1 :=
        Subtype.val_injective.eq_iff.trans
          (e.injective.eq_iff.trans Subtype.val_injective.eq_iff.symm)
      change (card Gᶜ v).Adj (e x) (e y) ↔ (card Gᶜ u).Adj x y
      simp only [card_adj, compl_adj] at h1 ⊢
      simp [h1, h2]
  have hq : Quotient (cardIsoSetoid Gᶜ) ≃ Quotient (cardIsoSetoid G) :=
    ⟨Quotient.lift (Quotient.mk (cardIsoSetoid G))
        (fun a b hab => Quotient.sound ((hrel a b).mp hab)),
     Quotient.lift (Quotient.mk (cardIsoSetoid Gᶜ))
        (fun a b hab => Quotient.sound ((hrel a b).mpr hab)),
     fun q => Quotient.inductionOn q fun _ => rfl,
     fun q => Quotient.inductionOn q fun _ => rfl⟩
  exact Nat.card_congr hq

end CardDefs

section KellyLemmas

variable {V : Type*} [Fintype V]

/-- Degree of a vertex `x ≠ v` in the card `G - v` plus `[G.Adj x v]` equals `G.degree x`. -/
theorem card_degree_add_ite [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    (x : {x : V // x ≠ v}) :
    (card G v).degree x + (if G.Adj x.1 v then 1 else 0) = G.degree x.1 := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  have himg : ((card G v).neighborFinset x).map
      ⟨Subtype.val, Subtype.val_injective⟩ = (G.neighborFinset x.1).erase v := by
    ext y
    simp only [Finset.mem_map, mem_neighborFinset, card_adj, Function.Embedding.coeFn_mk,
      Subtype.exists, exists_and_right, exists_eq_right, Finset.mem_erase, ne_eq]
    tauto
  have hcard : ((card G v).neighborFinset x).card = ((G.neighborFinset x.1).erase v).card := by
    rw [← himg, Finset.card_map]
  rw [hcard]
  by_cases hadj : G.Adj x.1 v
  · simp only [hadj, ↓reduceIte]
    exact Finset.card_erase_add_one (by rw [mem_neighborFinset]; exact hadj)
  · simp only [hadj, ↓reduceIte, add_zero]
    rw [Finset.erase_eq_of_notMem (by rw [mem_neighborFinset]; exact hadj)]

private lemma sum_subtype_ne {α : Type*} [AddCommMonoid α] [DecidableEq V] (v : V) (f : V → α) :
    ∑ x : {x : V // x ≠ v}, f x.1 = ∑ x ∈ Finset.univ.filter (fun x : V => x ≠ v), f x := by
  have heq : ∑ x : {x : V // x ≠ v}, f x.1 =
      ∑ x : {x : V // x ∈ Finset.univ.filter (fun x : V => x ≠ v)}, f x.1 :=
    Fintype.sum_equiv (Equiv.subtypeEquiv (Equiv.refl V) (by
      intro x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl)) _ _ fun _ => rfl
  rw [heq, Finset.sum_coe_sort (Finset.univ.filter (fun x : V => x ≠ v)) f]

/-- In a card `G - v`, the number of edges plus `G.degree v` equals `G.edgeFinset.card`. -/
theorem card_edgeFinset_add_degree [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) :
    (card G v).edgeFinset.card + G.degree v = G.edgeFinset.card := by
  classical
  have h1 : ∑ x : {x : V // x ≠ v}, (card G v).degree x = 2 * (card G v).edgeFinset.card :=
    sum_degrees_eq_twice_card_edges (card G v)
  have h2 : ∑ x : {x : V // x ≠ v}, (if G.Adj x.1 v then (1 : ℕ) else 0) = G.degree v := by
    rw [sum_subtype_ne v (fun x => if G.Adj x v then (1 : ℕ) else 0), ← Finset.sum_filter]
    have hfilt : (Finset.univ.filter (fun x : V => x ≠ v)).filter (fun x => G.Adj x v) =
        G.neighborFinset v := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborFinset, adj_comm]
      exact ⟨fun h => h.2, fun h => ⟨G.ne_of_adj h.symm, h⟩⟩
    rw [hfilt, Finset.sum_const, smul_eq_mul, mul_one, card_neighborFinset_eq_degree]
  have h3 : ∑ x : {x : V // x ≠ v}, G.degree x.1 + G.degree v = ∑ x : V, G.degree x := by
    rw [sum_subtype_ne v (fun x => G.degree x)]
    have huniv : (Finset.univ : Finset V) = insert v (Finset.univ.filter (fun x : V => x ≠ v)) := by
      ext x; simp [em]
    conv_rhs => rw [huniv, Finset.sum_insert (by simp)]
    omega
  have h4 : ∑ x : {x : V // x ≠ v}, ((card G v).degree x + if G.Adj x.1 v then 1 else 0) =
      ∑ x : {x : V // x ≠ v}, G.degree x.1 :=
    Finset.sum_congr rfl fun x _ => card_degree_add_ite G v x
  rw [Finset.sum_add_distrib, h1, h2] at h4
  have h5 := sum_degrees_eq_twice_card_edges G
  omega

/-- Sum of edge counts over all cards equals `(n - 2) * G.edgeFinset.card`. -/
theorem sum_card_edgeFinset [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) :
    ∑ v : V, (card G v).edgeFinset.card = (Fintype.card V - 2) * G.edgeFinset.card := by
  classical
  have hsum : ∑ v : V, ((card G v).edgeFinset.card + G.degree v) =
      ∑ _v : V, G.edgeFinset.card :=
    Finset.sum_congr rfl fun v _ => card_edgeFinset_add_degree G v
  rw [Finset.sum_add_distrib, sum_degrees_eq_twice_card_edges, Finset.sum_const,
    Finset.card_univ, smul_eq_mul] at hsum
  have hmul : (Fintype.card V - 2) * G.edgeFinset.card + 2 * G.edgeFinset.card =
      Fintype.card V * G.edgeFinset.card := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hn]
  omega

/-- An isomorphism between two graphs preserves edge counts. -/
theorem card_edgeFinset_eq_of_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) :
    G₁.edgeFinset.card = G₂.edgeFinset.card := by
  classical
  change G₁.edgeSet.toFinset.card = G₂.edgeSet.toFinset.card
  rw [Set.toFinset_card, Set.toFinset_card]
  exact Fintype.card_congr e.mapEdgeSet

/-- Edge count preservation: if `n ≥ 3` and `G ~ H`, then
`G.edgeFinset.card = H.edgeFinset.card`. -/
theorem kelly_card_edgeFinset_eq {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hn : 3 ≤ Fintype.card V) (hsim : SameDeck G H) :
    G.edgeFinset.card = H.edgeFinset.card := by
  classical
  obtain ⟨σ, hσ⟩ := hsim
  have hsumG := sum_card_edgeFinset G (by omega)
  have hsumH := sum_card_edgeFinset H (by omega)
  have hcards : ∑ v : V, (card G v).edgeFinset.card =
      ∑ v : V, (card H v).edgeFinset.card := by
    calc ∑ v : V, (card G v).edgeFinset.card
        = ∑ v : V, (card H (σ v)).edgeFinset.card := by
          refine Finset.sum_congr rfl fun v _ => ?_
          obtain ⟨e⟩ := hσ v
          exact card_edgeFinset_eq_of_iso e
      _ = ∑ v : V, (card H v).edgeFinset.card :=
          Fintype.sum_equiv σ _ _ fun _ => rfl
  rw [hsumG, hsumH] at hcards
  have hpos : 0 < Fintype.card V - 2 := by omega
  exact Nat.eq_of_mul_eq_mul_left hpos hcards

/-- Degree preservation: if `n ≥ 3` and `σ` witnesses `G ~ H`, then `H.degree (σ v) = G.degree v`
for every vertex `v`. -/
theorem kelly_degree_eq {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hn : 3 ≤ Fintype.card V) {σ : Equiv.Perm V}
    (hσ : ∀ v : V, Nonempty (card G v ≃g card H (σ v))) (v : V) :
    H.degree (σ v) = G.degree v := by
  classical
  have hE := kelly_card_edgeFinset_eq hn ⟨σ, hσ⟩
  obtain ⟨e⟩ := hσ v
  have hc := card_edgeFinset_eq_of_iso e
  have hG := card_edgeFinset_add_degree G v
  have hH := card_edgeFinset_add_degree H (σ v)
  omega

/-- Isomorphic cards have equal deleted-vertex degrees: if `G - u ≅ G - u'`, then
`G.degree u = G.degree u'`. -/
theorem degree_eq_of_card_iso {G : SimpleGraph V} [DecidableRel G.Adj]
    (_hn : 3 ≤ Fintype.card V) {u u' : V} (hiso : Nonempty (card G u ≃g card G u')) :
    G.degree u = G.degree u' := by
  classical
  obtain ⟨e⟩ := hiso
  have hc := card_edgeFinset_eq_of_iso e
  have h1 := card_edgeFinset_add_degree G u
  have h2 := card_edgeFinset_add_degree G u'
  omega

/-- Suppose `n ≥ 3` and there exists `v : V` such that whenever `x, y ≠ v` have the same degree
in `G - v`, either both are adjacent to `v` or neither is. Then every `H ~ G` is isomorphic to
`G`. -/
theorem iso_of_sameDeck_of_card_degree_const [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj]
    (hn : 3 ≤ Fintype.card V) (hsim : SameDeck G H)
    (v : V) (hconst : ∀ x y : {x : V // x ≠ v},
      (card G v).degree x = (card G v).degree y → (G.Adj x.1 v ↔ G.Adj y.1 v)) :
    Nonempty (G ≃g H) := by
  classical
  obtain ⟨σ, hσ⟩ := hsim
  let v' := σ v
  obtain ⟨φ⟩ := hσ v
  have hdeg_eq : ∀ w : V, H.degree (σ w) = G.degree w := fun w => kelly_degree_eq hn hσ w
  have hc_eq : ∀ x : {x : V // x ≠ v},
      (card H v').degree (φ x) = (card G v).degree x := by
    intro x
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    exact Finset.card_bij (fun y _ => φ.symm y)
      (fun y hy => by
        rw [mem_neighborFinset] at hy ⊢
        simpa [φ.symm_apply_apply] using φ.symm.map_rel_iff.mpr hy)
      (fun a _ b _ hab => φ.symm.injective hab)
      (fun a ha => ⟨φ a, by
        rw [mem_neighborFinset] at ha ⊢
        exact φ.map_rel_iff.mpr ha, φ.symm_apply_apply a⟩)
  let c : {x : V // x ≠ v} → ℕ := fun x => (card G v).degree x
  let s : {x : V // x ≠ v} → Bool := fun x => decide (G.Adj x.1 v)
  let t : {x : V // x ≠ v} → Bool := fun x => decide (H.Adj (φ x).1 v')
  have hdegG : ∀ x, G.degree x.1 = c x + (if s x then 1 else 0) := by
    intro x
    simpa [c, s] using (card_degree_add_ite G v x).symm
  have hdegH : ∀ x, H.degree (φ x).1 = c x + (if t x then 1 else 0) := by
    intro x
    have h := card_degree_add_ite H v' (φ x)
    rw [hc_eq x] at h
    simpa [c, t] using h.symm
  have hdeg_multiset : ∀ j : ℕ,
      (Finset.univ.filter fun x : {x : V // x ≠ v} =>
        c x + (if s x then 1 else 0) = j).card =
      (Finset.univ.filter fun x : {x : V // x ≠ v} =>
        c x + (if t x then 1 else 0) = j).card := by
    intro j
    have hG_sub : (Finset.univ.filter fun x : {x : V // x ≠ v} =>
          c x + (if s x then 1 else 0) = j).card +
        (if G.degree v = j then 1 else 0) =
        (Finset.univ.filter fun w : V => G.degree w = j).card := by
      have heq : (Finset.univ.filter fun x : {x : V // x ≠ v} =>
            c x + (if s x then 1 else 0) = j).card =
          ((Finset.univ.filter fun w : V => w ≠ v).filter fun w => G.degree w = j).card := by
        refine Finset.card_bij (fun x _ => x.1)
          (fun x hx => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact ⟨x.2, by rw [hdegG x]; exact hx⟩)
          (fun a _ b _ hab => Subtype.ext hab)
          (fun w hw => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
            refine ⟨⟨w, hw.1⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← hdegG ⟨w, hw.1⟩]; exact hw.2)
      rw [heq]
      have hpart : (Finset.univ.filter fun w : V => G.degree w = j) =
          (if G.degree v = j then insert v else id)
            ((Finset.univ.filter fun w : V => w ≠ v).filter fun w => G.degree w = j) := by
        ext w
        by_cases hdv : G.degree v = j
        · simp only [hdv, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert]
          constructor
          · intro hw
            by_cases hwv : w = v
            · exact Or.inl hwv
            · exact Or.inr ⟨hwv, hw⟩
          · rintro (rfl | ⟨_, hw⟩) <;> assumption
        · simp only [hdv, ↓reduceIte, id_eq, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hw; exact ⟨fun h => hdv (h ▸ hw), hw⟩
          · exact fun ⟨_, hw⟩ => hw
      rw [hpart]
      by_cases hdv : G.degree v = j
      · simp only [hdv, ↓reduceIte]
        rw [Finset.card_insert_of_notMem (by simp)]
      · simp only [hdv, ↓reduceIte, id_eq, add_zero]
    have hH_sub : (Finset.univ.filter fun x : {x : V // x ≠ v} =>
          c x + (if t x then 1 else 0) = j).card +
        (if H.degree v' = j then 1 else 0) =
        (Finset.univ.filter fun w : V => H.degree w = j).card := by
      have heq : (Finset.univ.filter fun x : {x : V // x ≠ v} =>
            c x + (if t x then 1 else 0) = j).card =
          ((Finset.univ.filter fun w : V => w ≠ v').filter fun w => H.degree w = j).card := by
        refine Finset.card_bij (fun x _ => (φ x).1)
          (fun x hx => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact ⟨(φ x).2, by rw [hdegH x]; exact hx⟩)
          (fun a _ b _ hab => φ.injective (Subtype.ext hab))
          (fun w hw => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
            refine ⟨φ.symm ⟨w, hw.1⟩, ?_, by simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have h0 := hdegH (φ.symm ⟨w, hw.1⟩)
            rw [RelIso.apply_symm_apply] at h0
            dsimp only at h0
            exact h0.symm.trans hw.2)
      rw [heq]
      have hpart : (Finset.univ.filter fun w : V => H.degree w = j) =
          (if H.degree v' = j then insert v' else id)
            ((Finset.univ.filter fun w : V => w ≠ v').filter fun w => H.degree w = j) := by
        ext w
        by_cases hdv : H.degree v' = j
        · simp only [hdv, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert]
          constructor
          · intro hw
            by_cases hwv : w = v'
            · exact Or.inl hwv
            · exact Or.inr ⟨hwv, hw⟩
          · rintro (rfl | ⟨_, hw⟩) <;> assumption
        · simp only [hdv, ↓reduceIte, id_eq, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hw; exact ⟨fun h => hdv (h ▸ hw), hw⟩
          · exact fun ⟨_, hw⟩ => hw
      rw [hpart]
      by_cases hdv : H.degree v' = j
      · simp only [hdv, ↓reduceIte]
        rw [Finset.card_insert_of_notMem (by simp)]
      · simp only [hdv, ↓reduceIte, id_eq, add_zero]
    have hV_deg : (Finset.univ.filter fun w : V => G.degree w = j).card =
        (Finset.univ.filter fun w : V => H.degree w = j).card :=
      Finset.card_bij (fun w _ => σ w)
        (fun w hw => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          rw [hdeg_eq w]; exact hw)
        (fun a _ b _ hab => σ.injective hab)
        (fun w hw => ⟨σ.symm w, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          rw [← hdeg_eq (σ.symm w), Equiv.apply_symm_apply]; exact hw, by simp⟩)
    have hdv' : H.degree v' = G.degree v := hdeg_eq v
    rw [hdv'] at hH_sub
    omega
  have hsplit_s : ∀ k : ℕ,
      (Finset.univ.filter fun x : {x : V // x ≠ v} => c x = k ∧ s x = false).card +
      (Finset.univ.filter fun x : {x : V // x ≠ v} => c x = k ∧ s x = true).card =
      (Finset.univ.filter fun x : {x : V // x ≠ v} => c x = k).card := by
    intro k
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases s x <;> tauto
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      rw [hx1.2] at hx2; cases hx2.2
  have hsplit_t : ∀ k : ℕ,
      (Finset.univ.filter fun x : {x : V // x ≠ v} => c x = k ∧ t x = false).card +
      (Finset.univ.filter fun x : {x : V // x ≠ v} => c x = k ∧ t x = true).card =
      (Finset.univ.filter fun x : {x : V // x ≠ v} => c x = k).card := by
    intro k
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases t x <;> tauto
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      rw [hx1.2] at hx2; cases hx2.2
  have hdeg_s_step : ∀ k : ℕ,
      (Finset.univ.filter fun x : {x : V // x ≠ v} => c x = k + 1 ∧ s x = false).card +
      (Finset.univ.filter fun x : {x : V // x ≠ v} => c x = k ∧ s x = true).card =
      (Finset.univ.filter fun x : {x : V // x ≠ v} =>
        c x + (if s x then 1 else 0) = k + 1).card := by
    intro k
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases s x <;> simp
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      omega
  have hdeg_t_step : ∀ k : ℕ,
      (Finset.univ.filter fun x : {x : V // x ≠ v} => c x = k + 1 ∧ t x = false).card +
      (Finset.univ.filter fun x : {x : V // x ≠ v} => c x = k ∧ t x = true).card =
      (Finset.univ.filter fun x : {x : V // x ≠ v} =>
        c x + (if t x then 1 else 0) = k + 1).card := by
    intro k
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases t x <;> simp
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      omega
  have hcount : ∀ k : ℕ,
      (Finset.univ.filter fun x : {x : V // x ≠ v} => c x = k ∧ s x = true).card =
      (Finset.univ.filter fun x : {x : V // x ≠ v} => c x = k ∧ t x = true).card := by
    intro k
    induction k with
    | zero =>
      have h0s : (Finset.univ.filter fun x : {x : V // x ≠ v} =>
            c x = 0 ∧ s x = false).card =
          (Finset.univ.filter fun x : {x : V // x ≠ v} =>
            c x + (if s x then 1 else 0) = 0).card := by
        congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases s x <;> simp
      have h0t : (Finset.univ.filter fun x : {x : V // x ≠ v} =>
            c x = 0 ∧ t x = false).card =
          (Finset.univ.filter fun x : {x : V // x ≠ v} =>
            c x + (if t x then 1 else 0) = 0).card := by
        congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases t x <;> simp
      have hm := hdeg_multiset 0
      have hs := hsplit_s 0
      have ht := hsplit_t 0
      omega
    | succ k ih =>
      have hm := hdeg_multiset (k + 1)
      have hds := hdeg_s_step k
      have hdt := hdeg_t_step k
      have hs := hsplit_s (k + 1)
      have ht := hsplit_t (k + 1)
      omega
  have hts : ∀ x : {x : V // x ≠ v}, t x = s x := by
    intro x
    set k := c x
    by_cases hsx : s x = true
    · have h_all : (Finset.univ.filter fun y : {y : V // y ≠ v} => c y = k ∧ s y = true).card =
          (Finset.univ.filter fun y : {y : V // y ≠ v} => c y = k).card := by
        congr 1; ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun h => h.1, fun hy => ⟨hy, ?_⟩⟩
        have hadj := (hconst y x hy).mpr (by simpa [s] using hsx)
        simpa [s] using hadj
      have ht_all : (Finset.univ.filter fun y : {y : V // y ≠ v} => c y = k ∧ t y = true).card =
          (Finset.univ.filter fun y : {y : V // y ≠ v} => c y = k).card := by
        rw [← hcount k, h_all]
      have hmem : (Finset.univ.filter fun y : {y : V // y ≠ v} => c y = k ∧ t y = true) =
          (Finset.univ.filter fun y : {y : V // y ≠ v} => c y = k) := by
        refine Finset.eq_of_subset_of_card_le ?_ (by rw [ht_all])
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact hy.1
      have hx_mem : x ∈ Finset.univ.filter
          (fun y : {y : V // y ≠ v} => c y = k ∧ t y = true) := by
        rw [hmem]; simp [k]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx_mem
      rw [hsx, hx_mem.2]
    · have hsx' : s x = false := Bool.eq_false_iff.mpr hsx
      have h_none : (Finset.univ.filter fun y : {y : V // y ≠ v} =>
          c y = k ∧ s y = true).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro y _ ⟨hy, hsy⟩
        have hadj := (hconst y x hy).mp (by simpa [s] using hsy)
        have : s x = true := by simpa [s] using hadj
        rw [hsx'] at this; cases this
      have ht_none : (Finset.univ.filter fun y : {y : V // y ≠ v} =>
          c y = k ∧ t y = true).card = 0 := by
        rw [← hcount k, h_none]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at ht_none
      have htx : ¬ t x = true := fun h => ht_none (Finset.mem_univ x) ⟨rfl, h⟩
      rw [hsx', Bool.eq_false_iff.mpr htx]
  refine ⟨{
    toEquiv := {
      toFun := fun w => if hw : w = v then v' else (φ ⟨w, hw⟩).1
      invFun := fun w => if hw : w = v' then v else (φ.symm ⟨w, hw⟩).1
      left_inv := fun w => by
        by_cases hw : w = v
        · subst hw; simp [v']
        · have hne : (φ ⟨w, hw⟩).1 ≠ v' := (φ ⟨w, hw⟩).2
          simp [hw, hne]
      right_inv := fun w => by
        by_cases hw : w = v'
        · subst hw; simp
        · have hne : (φ.symm ⟨w, hw⟩).1 ≠ v := (φ.symm ⟨w, hw⟩).2
          simp [hw, hne] }
    map_rel_iff' := fun {a b} => by
      by_cases ha : a = v <;> by_cases hb : b = v
      · subst ha hb; simp [SimpleGraph.irrefl]
      · subst ha
        simp only [Equiv.coe_fn_mk, hb, ↓reduceDIte]
        have h := hts ⟨b, hb⟩
        simp only [s, t, decide_eq_decide] at h
        rw [G.adj_comm a b, H.adj_comm v' (φ ⟨b, hb⟩).1]
        exact h
      · subst hb
        simp only [Equiv.coe_fn_mk, ha, ↓reduceDIte]
        have h := hts ⟨a, ha⟩
        simp only [s, t, decide_eq_decide] at h
        exact h
      · simp only [Equiv.coe_fn_mk, ha, hb, ↓reduceDIte]
        exact φ.map_rel_iff (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) }⟩

end KellyLemmas

section Reduction

variable {V : Type*} [Fintype V]

/-- If `n ≥ 3`, `t(G) = 2`, `H ~ G`, and `G ≇ H`, then there exists `d : ℕ` such that every
vertex has degree `d` or `d + 1`, both degrees occur, and every vertex has a neighbor of degree
`d + 1` and a distinct non-neighbor of degree `d`. -/
theorem reduction_of_counterexample {G H : SimpleGraph V}
    [DecidableRel G.Adj]
    (hn : 3 ≤ Fintype.card V) (ht : cardTypeCount G = 2)
    (hsim : SameDeck G H) (hniso : IsEmpty (G ≃g H)) :
    ∃ d : ℕ,
      (∀ v : V, G.degree v = d ∨ G.degree v = d + 1) ∧
      (∃ v : V, G.degree v = d) ∧ (∃ w : V, G.degree w = d + 1) ∧
      (∀ v : V, (∃ w : V, G.Adj v w ∧ G.degree w = d + 1) ∧
        (∃ x : V, x ≠ v ∧ ¬ G.Adj v x ∧ G.degree x = d)) := by
  classical
  have hcard_le : (Finset.univ.image fun v : V => G.degree v).card ≤ 2 := by
    have hinj : Function.Injective (fun s : Finset.univ.image (fun v : V => G.degree v) =>
        let v := Classical.choose (Finset.mem_image.mp s.2)
        Quotient.mk (cardIsoSetoid G) v) := by
      intro s₁ s₂ heq
      have h1 := Classical.choose_spec (Finset.mem_image.mp s₁.2)
      have h2 := Classical.choose_spec (Finset.mem_image.mp s₂.2)
      have hiso : (cardIsoSetoid G).r
          (Classical.choose (Finset.mem_image.mp s₁.2))
          (Classical.choose (Finset.mem_image.mp s₂.2)) := Quotient.exact heq
      have hdeg := degree_eq_of_card_iso hn hiso
      exact Subtype.ext (h1.2.symm.trans (hdeg.trans h2.2))
    have hnat : Nat.card (Finset.univ.image fun v : V => G.degree v) ≤
        Nat.card (Quotient (cardIsoSetoid G)) :=
      Nat.card_le_card_of_injective _ hinj
    rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hnat
    rw [← cardTypeCount, ht] at hnat
    exact hnat
  have hdiff1 : ∃ u w : V, G.degree w = G.degree u + 1 := by
    by_contra hno
    push Not at hno
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v⟩ := hne
    have hconst : ∀ x y : {x : V // x ≠ v},
        (card G v).degree x = (card G v).degree y → (G.Adj x.1 v ↔ G.Adj y.1 v) := by
      intro x y hxy
      have hx := card_degree_add_ite G v x
      have hy := card_degree_add_ite G v y
      rw [hxy] at hx
      by_cases hax : G.Adj x.1 v <;> by_cases hay : G.Adj y.1 v
      · exact ⟨fun _ => hay, fun _ => hax⟩
      · exfalso
        have : G.degree x.1 = G.degree y.1 + 1 := by
          simp only [hax, ↓reduceIte] at hx; simp only [hay, ↓reduceIte] at hy; omega
        exact hno y.1 x.1 this
      · exfalso
        have : G.degree y.1 = G.degree x.1 + 1 := by
          simp only [hax, ↓reduceIte] at hx; simp only [hay, ↓reduceIte] at hy; omega
        exact hno x.1 y.1 this
      · exact ⟨fun h => absurd h hax, fun h => absurd h hay⟩
    obtain ⟨iso⟩ := iso_of_sameDeck_of_card_degree_const hn hsim v hconst
    exact hniso.elim iso
  obtain ⟨u₀, w₀, hwu⟩ := hdiff1
  have hdeg_all : ∀ x : V, G.degree x = G.degree u₀ ∨ G.degree x = G.degree u₀ + 1 := by
    intro x
    by_contra hx
    push Not at hx
    have hsub : {G.degree u₀, G.degree u₀ + 1, G.degree x} ⊆
        Finset.univ.image (fun v : V => G.degree v) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ u₀)
      · exact hwu ▸ Finset.mem_image_of_mem _ (Finset.mem_univ w₀)
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
    have h3 : ({G.degree u₀, G.degree u₀ + 1, G.degree x} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp; omega
      · simp; omega
    have := Finset.card_le_card hsub
    omega
  refine ⟨G.degree u₀, hdeg_all, ⟨u₀, rfl⟩, ⟨w₀, hwu⟩, ?_⟩
  intro v
  constructor
  · by_contra hno_high
    push Not at hno_high
    have hconst : ∀ x y : {x : V // x ≠ v},
        (card G v).degree x = (card G v).degree y → (G.Adj x.1 v ↔ G.Adj y.1 v) := by
      intro x y hxy
      have hx := card_degree_add_ite G v x
      have hy := card_degree_add_ite G v y
      rw [hxy] at hx
      have hax : G.Adj x.1 v → G.degree x.1 = G.degree u₀ := fun hadj => by
        rcases hdeg_all x.1 with h | h
        · exact h
        · exact absurd h (hno_high x.1 hadj.symm)
      have hay : G.Adj y.1 v → G.degree y.1 = G.degree u₀ := fun hadj => by
        rcases hdeg_all y.1 with h | h
        · exact h
        · exact absurd h (hno_high y.1 hadj.symm)
      by_cases hxadj : G.Adj x.1 v <;> by_cases hyadj : G.Adj y.1 v
      · exact ⟨fun _ => hyadj, fun _ => hxadj⟩
      · exfalso
        have hdx := hax hxadj
        simp only [hxadj, ↓reduceIte] at hx
        simp only [hyadj, ↓reduceIte] at hy
        rcases hdeg_all y.1 with hdy | hdy <;> omega
      · exfalso
        have hdy := hay hyadj
        simp only [hxadj, ↓reduceIte] at hx
        simp only [hyadj, ↓reduceIte] at hy
        rcases hdeg_all x.1 with hdx | hdx <;> omega
      · exact ⟨fun h => absurd h hxadj, fun h => absurd h hyadj⟩
    obtain ⟨iso⟩ := iso_of_sameDeck_of_card_degree_const hn hsim v hconst
    exact hniso.elim iso
  · by_contra hno_low
    push Not at hno_low
    have hconst : ∀ x y : {x : V // x ≠ v},
        (card G v).degree x = (card G v).degree y → (G.Adj x.1 v ↔ G.Adj y.1 v) := by
      intro x y hxy
      have hx := card_degree_add_ite G v x
      have hy := card_degree_add_ite G v y
      rw [hxy] at hx
      have hax : ¬ G.Adj x.1 v → G.degree x.1 = G.degree u₀ + 1 := fun hnadj => by
        rcases hdeg_all x.1 with h | h
        · exact absurd h (hno_low x.1 x.2 (fun hadj => hnadj hadj.symm))
        · exact h
      have hay : ¬ G.Adj y.1 v → G.degree y.1 = G.degree u₀ + 1 := fun hnadj => by
        rcases hdeg_all y.1 with h | h
        · exact absurd h (hno_low y.1 y.2 (fun hadj => hnadj hadj.symm))
        · exact h
      by_cases hxadj : G.Adj x.1 v <;> by_cases hyadj : G.Adj y.1 v
      · exact ⟨fun _ => hyadj, fun _ => hxadj⟩
      · exfalso
        have hdy := hay hyadj
        simp only [hxadj, ↓reduceIte] at hx
        simp only [hyadj, ↓reduceIte] at hy
        rcases hdeg_all x.1 with hdx | hdx <;> omega
      · exfalso
        have hdx := hax hxadj
        simp only [hxadj, ↓reduceIte] at hx
        simp only [hyadj, ↓reduceIte] at hy
        rcases hdeg_all y.1 with hdy | hdy <;> omega
      · exact ⟨fun h => absurd h hxadj, fun h => absurd h hyadj⟩
    obtain ⟨iso⟩ := iso_of_sameDeck_of_card_degree_const hn hsim v hconst
    exact hniso.elim iso

/-- If `t(G) = 2` and `n ≥ 3`, then vertices of the same degree have isomorphic cards. -/
theorem card_iso_of_same_degree {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn : 3 ≤ Fintype.card V) (ht : cardTypeCount G = 2)
    {d : ℕ} (_hdeg : ∀ v : V, G.degree v = d ∨ G.degree v = d + 1)
    (hl : ∃ v : V, G.degree v = d) (hu : ∃ w : V, G.degree w = d + 1)
    {u v : V} (huv : G.degree u = G.degree v) :
    Nonempty (card G u ≃g card G v) := by
  classical
  obtain ⟨v₀, hv₀⟩ := hl
  obtain ⟨w₀, hw₀⟩ := hu
  have hne_iso : ¬ (cardIsoSetoid G).r v₀ w₀ := by
    intro h
    have := degree_eq_of_card_iso hn h
    omega
  have hne1 : Quotient.mk (cardIsoSetoid G) v₀ ≠ Quotient.mk (cardIsoSetoid G) w₀ :=
    fun h => hne_iso (Quotient.exact h)
  have hquot_all : ∀ x : V,
      Quotient.mk (cardIsoSetoid G) x = Quotient.mk (cardIsoSetoid G) v₀ ∨
      Quotient.mk (cardIsoSetoid G) x = Quotient.mk (cardIsoSetoid G) w₀ := by
    intro x
    by_contra hx
    push Not at hx
    have hsub : {Quotient.mk (cardIsoSetoid G) v₀,
        Quotient.mk (cardIsoSetoid G) w₀,
        Quotient.mk (cardIsoSetoid G) x} ⊆ (Finset.univ : Finset (Quotient (cardIsoSetoid G))) :=
      Finset.subset_univ _
    have hne2 : Quotient.mk (cardIsoSetoid G) w₀ ≠ Quotient.mk (cardIsoSetoid G) x :=
      hx.2.symm
    have hne3 : Quotient.mk (cardIsoSetoid G) v₀ ≠ Quotient.mk (cardIsoSetoid G) x :=
      hx.1.symm
    have h3 : ({Quotient.mk (cardIsoSetoid G) v₀,
        Quotient.mk (cardIsoSetoid G) w₀,
        Quotient.mk (cardIsoSetoid G) x} : Finset (Quotient (cardIsoSetoid G))).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne2]
      · simp [hne1, hne3]
    have hcard_univ : (Finset.univ : Finset (Quotient (cardIsoSetoid G))).card = 2 := by
      simpa [cardTypeCount, Nat.card_eq_fintype_card] using ht
    have := Finset.card_le_card hsub
    omega
  rcases hquot_all u with hu' | hu' <;> rcases hquot_all v with hv' | hv'
  · exact Quotient.exact (hu'.trans hv'.symm)
  · exfalso
    have hdu := degree_eq_of_card_iso hn (Quotient.exact hu')
    have hdv := degree_eq_of_card_iso hn (Quotient.exact hv')
    omega
  · exfalso
    have hdu := degree_eq_of_card_iso hn (Quotient.exact hu')
    have hdv := degree_eq_of_card_iso hn (Quotient.exact hv')
    omega
  · exact Quotient.exact (hu'.trans hv'.symm)

/-- Counting vertices of degree `d + 1` in `card G v`: equals
`q - #{w | G.Adj v w ∧ G.degree w = d + 1}` for low `v`, and `q - 1 - ...` for high `v`. -/
theorem card_high_count [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hdeg : ∀ v : V, G.degree v = d ∨ G.degree v = d + 1) (v : V) :
    (Finset.univ.filter fun x : {x : V // x ≠ v} => (card G v).degree x = d + 1).card +
        (Finset.univ.filter fun w : V => G.Adj v w ∧ G.degree w = d + 1).card +
        (if G.degree v = d + 1 then 1 else 0) =
      (Finset.univ.filter fun w : V => G.degree w = d + 1).card := by
  classical
  have hmem : ∀ x : {x : V // x ≠ v},
      (card G v).degree x = d + 1 ↔ G.degree x.1 = d + 1 ∧ ¬ G.Adj v x.1 := by
    intro x
    have h := card_degree_add_ite G v x
    rw [G.adj_comm v x.1]
    rcases hdeg x.1 with hdx | hdx <;> by_cases hadj : G.Adj x.1 v <;>
      simp only [hadj, ↓reduceIte] at h
    · constructor <;> intro h' <;> omega
    · constructor <;> intro h' <;> omega
    · constructor
      · intro h'; exfalso; omega
      · intro h'; exact False.elim (h'.2 hadj)
    · constructor
      · intro _; exact ⟨hdx, hadj⟩
      · intro _; omega
  have h1 : (Finset.univ.filter fun x : {x : V // x ≠ v} => (card G v).degree x = d + 1).card =
      (Finset.univ.filter fun w : V => G.degree w = d + 1 ∧ w ≠ v ∧ ¬ G.Adj v w).card := by
    refine Finset.card_bij (fun x _ => x.1)
      (fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        have := (hmem x).mp hx
        exact ⟨this.1, x.2, this.2⟩)
      (fun a _ b _ hab => Subtype.ext hab)
      (fun w hw => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        refine ⟨⟨w, hw.2.1⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hmem ⟨w, hw.2.1⟩).mpr ⟨hw.1, hw.2.2⟩)
  rw [h1]
  have hpart : (Finset.univ.filter fun w : V => G.degree w = d + 1) =
      (Finset.univ.filter fun w : V => G.degree w = d + 1 ∧ w ≠ v ∧ ¬ G.Adj v w) ∪
      (Finset.univ.filter fun w : V => G.Adj v w ∧ G.degree w = d + 1) ∪
      (if G.degree v = d + 1 then {v} else ∅) := by
    ext w
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hwv : w = v
    · subst hwv
      by_cases hdv : G.degree w = d + 1
      · simp [hdv]
      · simp [hdv]
    · by_cases hdv : G.degree v = d + 1
      · simp [hdv, hwv]; tauto
      · simp [hdv, hwv]; tauto
  have hdisj12 : Disjoint
      (Finset.univ.filter fun w : V => G.degree w = d + 1 ∧ w ≠ v ∧ ¬ G.Adj v w)
      (Finset.univ.filter fun w : V => G.Adj v w ∧ G.degree w = d + 1) := by
    rw [Finset.disjoint_left]; intro w h1' h2'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1' h2'
    exact h1'.2.2 h2'.1
  have hdisj123 : Disjoint
      ((Finset.univ.filter fun w : V => G.degree w = d + 1 ∧ w ≠ v ∧ ¬ G.Adj v w) ∪
       (Finset.univ.filter fun w : V => G.Adj v w ∧ G.degree w = d + 1))
      (if G.degree v = d + 1 then ({v} : Finset V) else ∅) := by
    rw [Finset.disjoint_left]; intro w h12 h3
    by_cases hdv : G.degree v = d + 1
    · simp only [hdv, ↓reduceIte, Finset.mem_singleton] at h3; subst h3
      simp at h12
    · simp only [hdv, ↓reduceIte] at h3; simp at h3
  rw [hpart, Finset.card_union_of_disjoint hdisj123, Finset.card_union_of_disjoint hdisj12]
  by_cases hdv : G.degree v = d + 1
  · simp only [hdv, ↓reduceIte, Finset.card_singleton]
  · simp only [hdv, ↓reduceIte, Finset.card_empty]

private lemma card_degree_eq_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) (x : V₁) : G₁.degree x = G₂.degree (e x) := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  exact Finset.card_bij (fun y _ => e y)
    (fun y hy => by
      rw [mem_neighborFinset] at hy ⊢
      exact e.map_rel_iff.mpr hy)
    (fun a _ b _ hab => e.injective hab)
    (fun z hz => ⟨e.symm z, by
      rw [mem_neighborFinset] at hz ⊢
      exact (e.map_rel_iff (a := x) (b := e.symm z)).mp (by simpa using hz), by simp⟩)

private lemma card_degree_d_add_one_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) (m : ℕ) :
    (Finset.univ.filter fun x : V₁ => G₁.degree x = m).card =
    (Finset.univ.filter fun y : V₂ => G₂.degree y = m).card := by
  classical
  refine Finset.card_bij (fun x _ => e x)
    (fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [← card_degree_eq_iso e x]; exact hx)
    (fun a _ b _ hab => e.injective hab)
    (fun y hy => ⟨e.symm y, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [card_degree_eq_iso e (e.symm y)]
      simpa using hy, by simp⟩)

/-- Under the two-card-type degree dichotomy with both low and high vertices present, there
exist constants `b, e` such that every low vertex has `b` high neighbors, every high vertex has
`e` high neighbors, and every `K ~ G` has the same degrees, multiplicities `p, q`, and
parameters `b, e`. -/
theorem sameDeck_parameters {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn : 3 ≤ Fintype.card V) (ht : cardTypeCount G = 2)
    {d : ℕ} (hdeg : ∀ v : V, G.degree v = d ∨ G.degree v = d + 1)
    (hl : ∃ v : V, G.degree v = d) (hu : ∃ w : V, G.degree w = d + 1) :
    ∃ b e : ℕ,
      (∀ v : V, G.degree v = d →
        (Finset.univ.filter fun w : V => G.Adj v w ∧ G.degree w = d + 1).card = b) ∧
      (∀ w : V, G.degree w = d + 1 →
        (Finset.univ.filter fun w' : V => G.Adj w w' ∧ G.degree w' = d + 1).card = e) ∧
      (∀ (K : SimpleGraph V) [DecidableRel K.Adj], SameDeck G K →
        (∀ v : V, K.degree v = d ∨ K.degree v = d + 1) ∧
        (Finset.univ.filter fun v : V => K.degree v = d).card =
          (Finset.univ.filter fun v : V => G.degree v = d).card ∧
        (Finset.univ.filter fun w : V => K.degree w = d + 1).card =
          (Finset.univ.filter fun w : V => G.degree w = d + 1).card ∧
        (∀ v : V, K.degree v = d →
          (Finset.univ.filter fun w : V => K.Adj v w ∧ K.degree w = d + 1).card = b) ∧
        (∀ w : V, K.degree w = d + 1 →
          (Finset.univ.filter fun w' : V => K.Adj w w' ∧ K.degree w' = d + 1).card = e)) := by
  classical
  obtain ⟨v₀, hv₀⟩ := hl
  obtain ⟨w₀, hw₀⟩ := hu
  refine ⟨(Finset.univ.filter fun w : V => G.Adj v₀ w ∧ G.degree w = d + 1).card,
    (Finset.univ.filter fun w' : V => G.Adj w₀ w' ∧ G.degree w' = d + 1).card, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨φ⟩ := card_iso_of_same_degree hn ht hdeg ⟨v₀, hv₀⟩ ⟨w₀, hw₀⟩ (hv.trans hv₀.symm)
    have hcnt := card_degree_d_add_one_iso φ (d + 1)
    have c1 := card_high_count hdeg v
    have c2 := card_high_count hdeg v₀
    have hnv : ¬ G.degree v = d + 1 := by omega
    have hnv0 : ¬ G.degree v₀ = d + 1 := by omega
    simp only [hnv, ↓reduceIte] at c1
    simp only [hnv0, ↓reduceIte] at c2
    omega
  · intro w hw
    obtain ⟨φ⟩ := card_iso_of_same_degree hn ht hdeg ⟨v₀, hv₀⟩ ⟨w₀, hw₀⟩ (hw.trans hw₀.symm)
    have hcnt := card_degree_d_add_one_iso φ (d + 1)
    have c1 := card_high_count hdeg w
    have c2 := card_high_count hdeg w₀
    simp only [hw, ↓reduceIte] at c1
    simp only [hw₀, ↓reduceIte] at c2
    omega
  · intro K _ hGK
    obtain ⟨σ, hσ⟩ := hGK
    have hdegK : ∀ v : V, K.degree v = d ∨ K.degree v = d + 1 := fun v => by
      have := kelly_degree_eq hn hσ (σ.symm v)
      rw [Equiv.apply_symm_apply] at this
      rw [this]
      exact hdeg (σ.symm v)
    have hpK : (Finset.univ.filter fun v : V => K.degree v = d).card =
        (Finset.univ.filter fun v : V => G.degree v = d).card :=
      Finset.card_bij (fun v _ => σ.symm v)
        (fun v hv => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          have := kelly_degree_eq hn hσ (σ.symm v)
          rw [Equiv.apply_symm_apply] at this
          omega)
        (fun a _ b _ hab => σ.symm.injective hab)
        (fun v hv => ⟨σ v, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          rw [kelly_degree_eq hn hσ v]; exact hv, by simp⟩)
    have hqK : (Finset.univ.filter fun w : V => K.degree w = d + 1).card =
        (Finset.univ.filter fun w : V => G.degree w = d + 1).card :=
      Finset.card_bij (fun w _ => σ.symm w)
        (fun w hw => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          have := kelly_degree_eq hn hσ (σ.symm w)
          rw [Equiv.apply_symm_apply] at this
          omega)
        (fun a _ b _ hab => σ.symm.injective hab)
        (fun w hw => ⟨σ w, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          rw [kelly_degree_eq hn hσ w]; exact hw, by simp⟩)
    have hcard_count_K : ∀ u : V,
        (Finset.univ.filter fun x : {x : V // x ≠ u} => (card K u).degree x = d + 1).card =
        (Finset.univ.filter fun x : {x : V // x ≠ σ.symm u} =>
          (card G (σ.symm u)).degree x = d + 1).card := by
      intro u
      obtain ⟨e⟩ := hσ (σ.symm u)
      rw [Equiv.apply_symm_apply] at e
      exact (card_degree_d_add_one_iso e (d + 1)).symm
    refine ⟨hdegK, hpK, hqK, ?_, ?_⟩
    · intro v hv
      have hv0 : G.degree (σ.symm v) = d := by
        have := kelly_degree_eq hn hσ (σ.symm v)
        rw [Equiv.apply_symm_apply] at this
        omega
      obtain ⟨φ⟩ := card_iso_of_same_degree hn ht hdeg ⟨v₀, hv₀⟩ ⟨w₀, hw₀⟩ (hv0.trans hv₀.symm)
      have hcnt1 := hcard_count_K v
      have hcnt2 := card_degree_d_add_one_iso φ (d + 1)
      have cK := card_high_count hdegK v
      have cG := card_high_count hdeg v₀
      have hnv : ¬ K.degree v = d + 1 := by omega
      have hnv0 : ¬ G.degree v₀ = d + 1 := by omega
      simp only [hnv, ↓reduceIte] at cK
      simp only [hnv0, ↓reduceIte] at cG
      omega
    · intro w hw
      have hw0 : G.degree (σ.symm w) = d + 1 := by
        have := kelly_degree_eq hn hσ (σ.symm w)
        rw [Equiv.apply_symm_apply] at this
        omega
      obtain ⟨φ⟩ := card_iso_of_same_degree hn ht hdeg ⟨v₀, hv₀⟩ ⟨w₀, hw₀⟩ (hw0.trans hw₀.symm)
      have hcnt1 := hcard_count_K w
      have hcnt2 := card_degree_d_add_one_iso φ (d + 1)
      have cK := card_high_count hdegK w
      have cG := card_high_count hdeg w₀
      simp only [hw, ↓reduceIte] at cK
      simp only [hw₀, ↓reduceIte] at cG
      omega

end Reduction

section CounterexampleDef

/-- A counterexample pair `(G, H)` satisfying `n ≥ 3`, `t(G) = 2`, `G ~ H`, `G ≇ H`, together
with the degree dichotomy `{d, d + 1}` and neighbor/non-neighbor conditions. -/
structure Counterexample {V : Type*} [Fintype V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] where
  /-- Vertex count is at least 3. -/
  card_ge_three : 3 ≤ Fintype.card V
  /-- There are exactly two isomorphism classes of cards. -/
  cardTypeCount_eq_two : cardTypeCount G = 2
  /-- `G` and `H` have the same deck. -/
  sameDeck : SameDeck G H
  /-- `G` and `H` are non-isomorphic. -/
  not_iso : IsEmpty (G ≃g H)
  /-- Base degree `d` so that all vertices have degree `d` or `d + 1`. -/
  d : ℕ
  /-- Every vertex has degree `d` or `d + 1`. -/
  degree_dichotomy : ∀ v : V, G.degree v = d ∨ G.degree v = d + 1
  /-- There exists at least one low vertex of degree `d`. -/
  exists_low : ∃ v : V, G.degree v = d
  /-- There exists at least one high vertex of degree `d + 1`. -/
  exists_high : ∃ w : V, G.degree w = d + 1
  /-- Every vertex has a high neighbor and a distinct low non-neighbor. -/
  cond_ii : ∀ v : V, (∃ w : V, G.Adj v w ∧ G.degree w = d + 1) ∧
    (∃ x : V, x ≠ v ∧ ¬ G.Adj v x ∧ G.degree x = d)

namespace Counterexample

variable {V : Type*} [Fintype V]
variable {G H : SimpleGraph V} [DecidableRel G.Adj]

/-- Construct a `Counterexample` structure from any non-reconstructible graph with `n ≥ 3` and
`t(G) = 2`. -/
noncomputable def ofHypotheses (hn : 3 ≤ Fintype.card V) (ht : cardTypeCount G = 2)
    (hsim : SameDeck G H) (hniso : IsEmpty (G ≃g H)) : Counterexample G H :=
  let h := reduction_of_counterexample hn ht hsim hniso
  { card_ge_three := hn
    cardTypeCount_eq_two := ht
    sameDeck := hsim
    not_iso := hniso
    d := Classical.choose h
    degree_dichotomy := (Classical.choose_spec h).1
    exists_low := (Classical.choose_spec h).2.1
    exists_high := (Classical.choose_spec h).2.2.1
    cond_ii := (Classical.choose_spec h).2.2.2 }

/-- Set of low vertices (`deg = d`) in `G`. -/
def lowFinset (ce : Counterexample G H) : Finset V :=
  Finset.univ.filter fun v => G.degree v = ce.d

/-- Set of high vertices (`deg = d + 1`) in `G`. -/
def highFinset (ce : Counterexample G H) : Finset V :=
  Finset.univ.filter fun v => G.degree v = ce.d + 1

/-- Number of low vertices `p = |L|`. -/
def p (ce : Counterexample G H) : ℕ := ce.lowFinset.card

/-- Number of high vertices `q = |U|`. -/
def q (ce : Counterexample G H) : ℕ := ce.highFinset.card

/-- Parameter `b`: number of high neighbors of any low vertex. -/
noncomputable def b (ce : Counterexample G H) : ℕ :=
  Classical.choose (sameDeck_parameters ce.card_ge_three ce.cardTypeCount_eq_two
    ce.degree_dichotomy ce.exists_low ce.exists_high)

/-- Parameter `e`: number of high neighbors of any high vertex. -/
noncomputable def e (ce : Counterexample G H) : ℕ :=
  Classical.choose (Classical.choose_spec (sameDeck_parameters ce.card_ge_three
    ce.cardTypeCount_eq_two ce.degree_dichotomy ce.exists_low ce.exists_high))

/-- Spectral parameter `θ = e - b : ℤ`. -/
noncomputable def theta (ce : Counterexample G H) : ℤ :=
  (ce.e : ℤ) - (ce.b : ℤ)

/-- Number of low neighbors `c = d + 1 - e` of a high vertex. -/
noncomputable def c (ce : Counterexample G H) : ℕ :=
  ce.d + 1 - ce.e

theorem b_spec (ce : Counterexample G H) :
    ∀ v : V, G.degree v = ce.d →
      (Finset.univ.filter fun w : V => G.Adj v w ∧ G.degree w = ce.d + 1).card = ce.b :=
  (Classical.choose_spec (Classical.choose_spec (sameDeck_parameters ce.card_ge_three
    ce.cardTypeCount_eq_two ce.degree_dichotomy ce.exists_low ce.exists_high))).1

theorem e_spec (ce : Counterexample G H) :
    ∀ w : V, G.degree w = ce.d + 1 →
      (Finset.univ.filter fun w' : V => G.Adj w w' ∧ G.degree w' = ce.d + 1).card = ce.e :=
  (Classical.choose_spec (Classical.choose_spec (sameDeck_parameters ce.card_ge_three
    ce.cardTypeCount_eq_two ce.degree_dichotomy ce.exists_low ce.exists_high))).2.1

theorem sameDeck_params_spec (ce : Counterexample G H) (K : SimpleGraph V) [DecidableRel K.Adj]
    (hK : SameDeck G K) :
    (∀ v : V, K.degree v = ce.d ∨ K.degree v = ce.d + 1) ∧
    (Finset.univ.filter fun v : V => K.degree v = ce.d).card = ce.p ∧
    (Finset.univ.filter fun w : V => K.degree w = ce.d + 1).card = ce.q ∧
    (∀ v : V, K.degree v = ce.d →
      (Finset.univ.filter fun w : V => K.Adj v w ∧ K.degree w = ce.d + 1).card = ce.b) ∧
    (∀ w : V, K.degree w = ce.d + 1 →
      (Finset.univ.filter fun w' : V => K.Adj w w' ∧ K.degree w' = ce.d + 1).card = ce.e) :=
  (Classical.choose_spec (Classical.choose_spec (sameDeck_parameters ce.card_ge_three
    ce.cardTypeCount_eq_two ce.degree_dichotomy ce.exists_low ce.exists_high))).2.2 K hK

theorem p_pos (ce : Counterexample G H) : 0 < ce.p := by
  obtain ⟨v, hv⟩ := ce.exists_low
  exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩

theorem q_pos (ce : Counterexample G H) : 0 < ce.q := by
  obtain ⟨w, hw⟩ := ce.exists_high
  exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩

theorem b_pos (ce : Counterexample G H) : 0 < ce.b := by
  obtain ⟨v, hv⟩ := ce.exists_low
  obtain ⟨⟨w, hvw, hw⟩, _⟩ := ce.cond_ii v
  rw [← ce.b_spec v hv]
  exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hvw, hw⟩⟩

theorem e_le_d_add_one (ce : Counterexample G H) : ce.e ≤ ce.d + 1 := by
  obtain ⟨w, hw⟩ := ce.exists_high
  rw [← ce.e_spec w hw, ← hw, ← card_neighborFinset_eq_degree]
  refine Finset.card_le_card fun x hx => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborFinset] at hx ⊢
  exact hx.1

theorem b_le_d (ce : Counterexample G H) : ce.b ≤ ce.d := by
  obtain ⟨v, hv⟩ := ce.exists_low
  rw [← ce.b_spec v hv, ← hv, ← card_neighborFinset_eq_degree]
  refine Finset.card_le_card fun x hx => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborFinset] at hx ⊢
  exact hx.1

theorem d_add_one_lt_card (ce : Counterexample G H) : ce.d + 1 < Fintype.card V := by
  obtain ⟨w, hw⟩ := ce.exists_high
  rw [← hw]
  exact degree_lt_card_verts w

theorem p_add_q (ce : Counterexample G H) : ce.p + ce.q = Fintype.card V := by
  classical
  rw [p, q, ← Finset.card_union_of_disjoint]
  · have huniv : ce.lowFinset ∪ ce.highFinset = Finset.univ := by
      ext v
      simp only [Finset.mem_union, lowFinset, highFinset, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      exact ce.degree_dichotomy v
    rw [huniv, Finset.card_univ]
  · rw [Finset.disjoint_left]; intro v hv1 hv2
    simp only [lowFinset, highFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    omega

/-- Double counting of edges between low and high vertices: `p * b = q * c`. -/
theorem p_mul_b_eq_q_mul_c (ce : Counterexample G H) : ce.p * ce.b = ce.q * ce.c := by
  classical
  have hL : ∑ v ∈ ce.lowFinset,
      (Finset.univ.filter fun w : V => G.Adj v w ∧ G.degree w = ce.d + 1).card = ce.p * ce.b := by
    calc ∑ v ∈ ce.lowFinset,
          (Finset.univ.filter fun w : V => G.Adj v w ∧ G.degree w = ce.d + 1).card
        = ∑ _v ∈ ce.lowFinset, ce.b :=
          Finset.sum_congr rfl fun v hv => ce.b_spec v (Finset.mem_filter.mp hv).2
      _ = ce.p * ce.b := by simp [p]
  have hU_c : ∀ w : V, G.degree w = ce.d + 1 →
      (Finset.univ.filter fun v : V => G.Adj w v ∧ G.degree v = ce.d).card = ce.c := by
    intro w hw
    have hsplit : (G.neighborFinset w).card =
        (Finset.univ.filter fun v : V => G.Adj w v ∧ G.degree v = ce.d).card +
        (Finset.univ.filter fun v : V => G.Adj w v ∧ G.degree v = ce.d + 1).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext v
        simp only [mem_neighborFinset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and]
        rcases ce.degree_dichotomy v with hd | hd <;> [exact ⟨fun h => Or.inl ⟨h, hd⟩, by tauto⟩;
          exact ⟨fun h => Or.inr ⟨h, hd⟩, by tauto⟩]
      · rw [Finset.disjoint_left]; intro v hv1 hv2; simp at hv1 hv2; omega
    rw [card_neighborFinset_eq_degree, hw, ce.e_spec w hw] at hsplit
    rw [c]; omega
  have hU : ∑ w ∈ ce.highFinset,
      (Finset.univ.filter fun v : V => G.Adj w v ∧ G.degree v = ce.d).card = ce.q * ce.c := by
    calc ∑ w ∈ ce.highFinset,
          (Finset.univ.filter fun v : V => G.Adj w v ∧ G.degree v = ce.d).card
        = ∑ _w ∈ ce.highFinset, ce.c :=
          Finset.sum_congr rfl fun w hw => hU_c w (Finset.mem_filter.mp hw).2
      _ = ce.q * ce.c := by simp [q]
  rw [← hL, ← hU]
  have h1 : ∑ v ∈ ce.lowFinset,
      (Finset.univ.filter fun w : V => G.Adj v w ∧ G.degree w = ce.d + 1).card =
      ∑ v : V, ∑ w : V,
        if G.degree v = ce.d ∧ G.Adj v w ∧ G.degree w = ce.d + 1 then 1 else 0 := by
    rw [lowFinset, Finset.sum_filter]
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hdv : G.degree v = ce.d
    · simp only [hdv, true_and, ↓reduceIte]
    · simp only [hdv, false_and, ↓reduceIte, Finset.sum_const_zero]
  have h2 : ∑ w ∈ ce.highFinset,
      (Finset.univ.filter fun v : V => G.Adj w v ∧ G.degree v = ce.d).card =
      ∑ w : V, ∑ v : V,
        if G.degree w = ce.d + 1 ∧ G.Adj w v ∧ G.degree v = ce.d then 1 else 0 := by
    rw [highFinset, Finset.sum_filter]
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hdw : G.degree w = ce.d + 1
    · simp only [hdw, true_and, ↓reduceIte]
    · simp only [hdw, false_and, ↓reduceIte, Finset.sum_const_zero]
  rw [h1, h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [G.adj_comm v w]
  by_cases hdw : G.degree w = ce.d + 1 <;> by_cases hdv : G.degree v = ce.d <;>
    by_cases hwv : G.Adj w v <;> simp [hdw, hdv, hwv]

/-- Complementing a counterexample `(G, H)` yields a counterexample `(Gᶜ, Hᶜ)` with
`d' = n - 2 - d`, interchanged low and high vertex classes, and `θ' = -θ`. -/
noncomputable def compl [DecidableEq V] (ce : Counterexample G H) :
    Counterexample Gᶜ Hᶜ where
  card_ge_three := ce.card_ge_three
  cardTypeCount_eq_two := by rw [cardTypeCount_compl]; exact ce.cardTypeCount_eq_two
  sameDeck := ce.sameDeck.compl
  not_iso := ⟨fun e => ce.not_iso.elim {
    toEquiv := e.toEquiv
    map_rel_iff' := fun {x y} => by
      by_cases hxy : x = y
      · subst hxy; simp [SimpleGraph.irrefl]
      · have he : e x ≠ e y := fun h => hxy (e.injective h)
        have h : Hᶜ.Adj (e x) (e y) ↔ Gᶜ.Adj x y := e.map_rel_iff
        simp only [compl_adj, hxy, he, ne_eq, not_false_eq_true, true_and] at h
        exact not_iff_not.mp h }⟩
  d := Fintype.card V - 2 - ce.d
  degree_dichotomy v := by
    have hd := ce.d_add_one_lt_card
    rw [degree_compl]
    rcases ce.degree_dichotomy v with hv | hv <;> [right; left] <;> omega
  exists_low := by
    obtain ⟨w, hw⟩ := ce.exists_high
    have hd := ce.d_add_one_lt_card
    refine ⟨w, ?_⟩
    rw [degree_compl, hw]
    omega
  exists_high := by
    obtain ⟨v, hv⟩ := ce.exists_low
    have hd := ce.d_add_one_lt_card
    refine ⟨v, ?_⟩
    rw [degree_compl, hv]
    omega
  cond_ii v := by
    have hd := ce.d_add_one_lt_card
    obtain ⟨⟨w, hvw, hw⟩, ⟨x, hxv, hnvx, hx⟩⟩ := ce.cond_ii v
    refine ⟨⟨x, ?_, ?_⟩, ⟨w, ?_, ?_, ?_⟩⟩
    · rw [compl_adj]; exact ⟨hxv.symm, hnvx⟩
    · rw [degree_compl, hx]; omega
    · exact fun h => G.loopless.irrefl v (h ▸ hvw)
    · rw [compl_adj]; exact fun ⟨_, h⟩ => h hvw
    · rw [degree_compl, hw]; omega

theorem compl_d [DecidableEq V] (ce : Counterexample G H) :
    ce.compl.d = Fintype.card V - 2 - ce.d := rfl

theorem compl_theta [DecidableEq V] (ce : Counterexample G H) :
    ce.compl.theta = -ce.theta := by
  classical
  have hd := ce.d_add_one_lt_card
  have hlow_compl : ∀ v : V, Gᶜ.degree v = ce.compl.d ↔ G.degree v = ce.d + 1 := by
    intro v; rw [degree_compl, compl_d]
    rcases ce.degree_dichotomy v with hv | hv <;> omega
  have hhigh_compl : ∀ v : V, Gᶜ.degree v = ce.compl.d + 1 ↔ G.degree v = ce.d := by
    intro v; rw [degree_compl, compl_d]
    rcases ce.degree_dichotomy v with hv | hv <;> omega
  obtain ⟨w₀, hw₀⟩ := ce.exists_high
  have hb' : ce.compl.b + ce.c = ce.p := by
    have hspec := ce.compl.b_spec w₀ ((hlow_compl w₀).mpr hw₀)
    have hsplit : ce.lowFinset.card =
        (Finset.univ.filter fun x : V => Gᶜ.Adj w₀ x ∧ Gᶜ.degree x = ce.compl.d + 1).card +
        (Finset.univ.filter fun x : V => G.Adj w₀ x ∧ G.degree x = ce.d).card := by
      rw [lowFinset, ← Finset.card_union_of_disjoint]
      · congr 1; ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          compl_adj, hhigh_compl]
        by_cases hxw : w₀ = x
        · rw [← hxw]
          constructor
          · intro h; exfalso; omega
          · rintro (⟨⟨h, _⟩, _⟩ | ⟨h, _⟩)
            · exact absurd rfl h
            · exact absurd h (G.loopless.irrefl _)
        · by_cases hadj : G.Adj w₀ x <;> [exact ⟨fun h => Or.inr ⟨hadj, h⟩, by tauto⟩;
            exact ⟨fun h => Or.inl ⟨⟨hxw, hadj⟩, h⟩, by tauto⟩]
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, compl_adj] at hx1 hx2
        exact hx1.1.2 hx2.1
    have hc_cnt : (Finset.univ.filter fun x : V => G.Adj w₀ x ∧ G.degree x = ce.d).card = ce.c := by
      have hsplit2 : (G.neighborFinset w₀).card =
          (Finset.univ.filter fun x : V => G.Adj w₀ x ∧ G.degree x = ce.d).card +
          (Finset.univ.filter fun x : V => G.Adj w₀ x ∧ G.degree x = ce.d + 1).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext x
          simp only [mem_neighborFinset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and]
          rcases ce.degree_dichotomy x with hx | hx <;> [exact ⟨fun h => Or.inl ⟨h, hx⟩, by tauto⟩;
            exact ⟨fun h => Or.inr ⟨h, hx⟩, by tauto⟩]
        · rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
          omega
      rw [card_neighborFinset_eq_degree, hw₀, ce.e_spec w₀ hw₀] at hsplit2
      rw [c]; omega
    rw [hspec, hc_cnt] at hsplit
    exact hsplit.symm
  obtain ⟨v₀, hv₀⟩ := ce.exists_low
  have he' : ce.compl.e + 1 + (ce.d - ce.b) = ce.p := by
    have hspec := ce.compl.e_spec v₀ ((hhigh_compl v₀).mpr hv₀)
    have hsplit : ce.lowFinset.card =
        (Finset.univ.filter fun x : V => Gᶜ.Adj v₀ x ∧ Gᶜ.degree x = ce.compl.d + 1).card +
        (Finset.univ.filter fun x : V => G.Adj v₀ x ∧ G.degree x = ce.d).card + 1 := by
      have h1 : ce.lowFinset.card = (ce.lowFinset.erase v₀).card + 1 := by
        rw [lowFinset, Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀⟩)]
      rw [h1]
      congr 1
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext x
        simp only [lowFinset, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, compl_adj, hhigh_compl]
        by_cases hxv : x = v₀
        · rw [hxv]
          constructor
          · intro h; exact absurd rfl h.1
          · rintro (⟨⟨h, _⟩, _⟩ | ⟨h, _⟩)
            · exact absurd rfl h
            · exact absurd h (G.loopless.irrefl _)
        · by_cases hadj : G.Adj v₀ x
          · exact ⟨fun h => Or.inr ⟨hadj, h.2⟩, by tauto⟩
          · exact ⟨fun h => Or.inl ⟨⟨Ne.symm hxv, hadj⟩, h.2⟩,
              by rintro (h | h) <;> exact ⟨hxv, h.2⟩⟩
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, compl_adj] at hx1 hx2
        exact hx1.1.2 hx2.1
    have hlow_nb : (Finset.univ.filter fun x : V => G.Adj v₀ x ∧ G.degree x = ce.d).card =
        ce.d - ce.b := by
      have hsplit2 : (G.neighborFinset v₀).card =
          (Finset.univ.filter fun x : V => G.Adj v₀ x ∧ G.degree x = ce.d).card +
          (Finset.univ.filter fun x : V => G.Adj v₀ x ∧ G.degree x = ce.d + 1).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext x
          simp only [mem_neighborFinset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and]
          rcases ce.degree_dichotomy x with hx | hx <;> [exact ⟨fun h => Or.inl ⟨h, hx⟩, by tauto⟩;
            exact ⟨fun h => Or.inr ⟨h, hx⟩, by tauto⟩]
        · rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
          omega
      rw [card_neighborFinset_eq_degree, hv₀, ce.b_spec v₀ hv₀] at hsplit2
      omega
    rw [hspec, hlow_nb] at hsplit
    rw [p]
    omega
  have hbe : ce.b ≤ ce.d := ce.b_le_d
  have hed : ce.e ≤ ce.d + 1 := ce.e_le_d_add_one
  have hc_def : ce.c = ce.d + 1 - ce.e := rfl
  simp only [theta]
  omega

end Counterexample

end CounterexampleDef

end Papers.arxiv_2611_13728

end
