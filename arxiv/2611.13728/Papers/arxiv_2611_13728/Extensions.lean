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

public import Papers.arxiv_2611_13728.Reduction
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Data.Rat.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-!
# Two Types of Cards in the Kelly–Ulam Conjecture: Card Extensions

This module formalizes Section 3 (Card extensions) and Section 4 (Every card has only two
extensions) of Max Zinchenko, *Two Types of Cards in Kelly-Ulam Conjecture*
(`arXiv:2611.13728v1`).

## Main declarations

* `Papers.arxiv_2611_13728.deckClass`: the class `𝒦` of graphs `K ~ G`.
* `Papers.arxiv_2611_13728.cardExtensions`: the extension class `𝒞_G(u)`.
* `Papers.arxiv_2611_13728.chiVec`: indicator vector `χ_K` of high vertices over `ℚ`.
* `Papers.arxiv_2611_13728.zVec`: difference vector `z[K₁, K₂; u]` over `ℚ`.
* `Papers.arxiv_2611_13728.kCount`: number `k[K₁, K₂; u]` of lost neighbors.
* `Papers.arxiv_2611_13728.adjMatrix_mulVec_chiVec`: Equation `(1)`.
* `Papers.arxiv_2611_13728.Counterexample.kappa`, `k0`, `k1`: invariant extension counts.
* `Papers.arxiv_2611_13728.lostNeighbors`, `gainedNeighbors`: sets `S(K)` and `S₁`, `R₁`.
* `Papers.arxiv_2611_13728.exists_unique_alt_extension`: Theorem 4.4 (`|𝒞_G(v)| = 2`).
* `Papers.arxiv_2611_13728.Counterexample.alt`: unique alternative extension `alt(u)`.

## Source correspondence

* Section 3 (`Ulam_s_conjecture________________.tex:286-496`): `deckClass`, `cardExtensions`,
  `chiVec`, `zVec`, `kCount`, Eq. `(1)`, `l3.1`–`c3.5`, `k0`, `k1`.
* Section 4 (`Ulam_s_conjecture________________.tex:498-733`): `lostNeighbors`, `gainedNeighbors`,
  Eq. `(*)`, `altHigh`, `l4.1`–`l4.3`, `thm4.4`, `c4.5`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2611_13728

open SimpleGraph Matrix

section GraphOps

variable {V : Type*}

/-- Push forward a simple graph along a vertex permutation `π`. -/
def graphMap (π : Equiv.Perm V) (X : SimpleGraph V) : SimpleGraph V where
  Adj a b := X.Adj (π.symm a) (π.symm b)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => X.loopless.irrefl (π.symm a) h⟩

/-- Unfolding lemma for `graphMap`. -/
theorem graphMap_def (π : Equiv.Perm V) (X : SimpleGraph V) :
    graphMap π X =
      { Adj := fun a b => X.Adj (π.symm a) (π.symm b)
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun a h => X.loopless.irrefl (π.symm a) h⟩ } := rfl

@[simp, grind =] theorem graphMap_adj (π : Equiv.Perm V) (X : SimpleGraph V) (a b : V) :
    (graphMap π X).Adj a b ↔ X.Adj (π.symm a) (π.symm b) := Iff.rfl

theorem graphMap_adj_apply (π : Equiv.Perm V) (X : SimpleGraph V) (a b : V) :
    (graphMap π X).Adj (π a) (π b) ↔ X.Adj a b := by simp [graphMap_adj]

/-- Every `graphMap π X` is isomorphic to `X`. -/
def graphMap_iso (π : Equiv.Perm V) (X : SimpleGraph V) : X ≃g graphMap π X where
  toEquiv := π
  map_rel_iff' := by simp [graphMap_adj]

theorem graphMap_symm_self (π : Equiv.Perm V) (X : SimpleGraph V) :
    graphMap π.symm (graphMap π X) = X := by ext a b; simp [graphMap_adj]

theorem graphMap_injective (π : Equiv.Perm V) : Function.Injective (graphMap π) := by
  intro X Y h
  simpa [graphMap_symm_self] using congrArg (graphMap π.symm) h

/-- Extend a bijection between `{y // y ≠ u}` and `{y // y ≠ x}` to a permutation of `V` sending
`u ↦ x`. -/
noncomputable def extendPerm [DecidableEq V] {u x : V}
    (ψ : {y : V // y ≠ u} ≃ {y : V // y ≠ x}) : Equiv.Perm V where
  toFun a := if ha : a = u then x else (ψ ⟨a, ha⟩).1
  invFun b := if hb : b = x then u else (ψ.symm ⟨b, hb⟩).1
  left_inv a := by
    by_cases ha : a = u
    · subst ha; simp
    · simp [ha, (ψ ⟨a, ha⟩).2]
  right_inv b := by
    by_cases hb : b = x
    · subst hb; simp
    · simp [hb, (ψ.symm ⟨b, hb⟩).2]

@[simp] theorem extendPerm_apply_self [DecidableEq V] {u x : V}
    (ψ : {y : V // y ≠ u} ≃ {y : V // y ≠ x}) : extendPerm ψ u = x := by simp [extendPerm]

theorem extendPerm_apply_ne [DecidableEq V] {u x a : V} (ha : a ≠ u)
    (ψ : {y : V // y ≠ u} ≃ {y : V // y ≠ x}) : extendPerm ψ a = (ψ ⟨a, ha⟩).1 := by
  simp [extendPerm, ha]

theorem extendPerm_symm_apply_ne [DecidableEq V] {u x b : V} (hb : b ≠ x)
    (ψ : {y : V // y ≠ u} ≃ {y : V // y ≠ x}) : (extendPerm ψ).symm b = (ψ.symm ⟨b, hb⟩).1 := by
  simp [extendPerm, hb]

end GraphOps

section Section3Defs

variable {V : Type*}

/-- The deck class `𝒦` of graphs on `V` having the same deck as `G`. -/
def deckClass (G : SimpleGraph V) : Set (SimpleGraph V) := {K : SimpleGraph V | SameDeck G K}

theorem deckClass_def (G : SimpleGraph V) :
    deckClass G = {K : SimpleGraph V | SameDeck G K} := rfl

@[simp, grind =] theorem mem_deckClass (G K : SimpleGraph V) :
    K ∈ deckClass G ↔ SameDeck G K := Iff.rfl

theorem mem_deckClass_self (G : SimpleGraph V) : G ∈ deckClass G := SameDeck.of_iso Iso.refl

/-- The set `𝒞_G(u)` of extensions of the card `G - u` in `𝒦`. -/
def cardExtensions (G : SimpleGraph V) (u : V) : Set (SimpleGraph V) :=
  {K : SimpleGraph V | SameDeck G K ∧ ∀ x y, x ≠ u → y ≠ u → (K.Adj x y ↔ G.Adj x y)}

theorem cardExtensions_def (G : SimpleGraph V) (u : V) :
    cardExtensions G u =
      {K : SimpleGraph V | SameDeck G K ∧ ∀ x y, x ≠ u → y ≠ u → (K.Adj x y ↔ G.Adj x y)} :=
  rfl

@[simp, grind =] theorem mem_cardExtensions (G K : SimpleGraph V) (u : V) :
    K ∈ cardExtensions G u ↔
      SameDeck G K ∧ ∀ x y, x ≠ u → y ≠ u → (K.Adj x y ↔ G.Adj x y) := Iff.rfl

theorem mem_cardExtensions_self (G : SimpleGraph V) (u : V) : G ∈ cardExtensions G u :=
  ⟨mem_deckClass_self G, fun _ _ _ _ => Iff.rfl⟩

theorem cardExtensions_eq_of_mem {G K : SimpleGraph V} {u : V} (hK : K ∈ cardExtensions G u) :
    cardExtensions K u = cardExtensions G u := by
  ext L; simp only [mem_cardExtensions]
  exact ⟨fun ⟨hKL, h⟩ => ⟨SameDeck.trans hK.1 hKL,
      fun x y hx hy => (h x y hx hy).trans (hK.2 x y hx hy)⟩,
    fun ⟨hGL, h⟩ => ⟨SameDeck.trans (SameDeck.symm hK.1) hGL,
      fun x y hx hy => (h x y hx hy).trans (hK.2 x y hx hy).symm⟩⟩

theorem compl_mem_cardExtensions {G K : SimpleGraph V} {v : V} (hK : K ∈ cardExtensions G v) :
    Kᶜ ∈ cardExtensions Gᶜ v := by
  refine ⟨hK.1.compl, fun x y hx hy => ?_⟩
  simp only [compl_adj]; exact and_congr_right fun _ => not_congr (hK.2 x y hx hy)

/-- Difference vector `z[K₁, K₂; u]` of neighborhoods of `u` over `ℚ`. -/
def zVec (K₁ K₂ : SimpleGraph V) [DecidableRel K₁.Adj] [DecidableRel K₂.Adj] (u x : V) : ℚ :=
  (if K₁.Adj u x then 1 else 0) - (if K₂.Adj u x then 1 else 0)

theorem zVec_def (K₁ K₂ : SimpleGraph V) [DecidableRel K₁.Adj] [DecidableRel K₂.Adj] (u : V) :
    zVec K₁ K₂ u = fun x => (if K₁.Adj u x then 1 else 0) - (if K₂.Adj u x then 1 else 0) :=
  rfl

@[simp, grind =] theorem zVec_apply (K₁ K₂ : SimpleGraph V) [DecidableRel K₁.Adj]
    [DecidableRel K₂.Adj] (u x : V) :
    zVec K₁ K₂ u x = (if K₁.Adj u x then 1 else 0) - (if K₂.Adj u x then 1 else 0) := rfl

theorem zVec_apply_self (K₁ K₂ : SimpleGraph V) [DecidableRel K₁.Adj]
    [DecidableRel K₂.Adj] (u : V) : zVec K₁ K₂ u u = 0 := by
  simp [zVec_apply, SimpleGraph.irrefl]

theorem zVec_values (K₁ K₂ : SimpleGraph V) [DecidableRel K₁.Adj] [DecidableRel K₂.Adj]
    (u x : V) : zVec K₁ K₂ u x = 1 ∨ zVec K₁ K₂ u x = 0 ∨ zVec K₁ K₂ u x = -1 := by
  by_cases h1 : K₁.Adj u x <;> by_cases h2 : K₂.Adj u x <;> simp [zVec_apply, h1, h2]

theorem zVec_eq_one_iff (K₁ K₂ : SimpleGraph V) [DecidableRel K₁.Adj] [DecidableRel K₂.Adj]
    (u x : V) : zVec K₁ K₂ u x = 1 ↔ K₁.Adj u x ∧ ¬ K₂.Adj u x := by
  by_cases h1 : K₁.Adj u x <;> by_cases h2 : K₂.Adj u x
  · simp [zVec_apply, h1, h2]
  · simp [zVec_apply, h1, h2]
  · simp [zVec_apply, h1, h2]; norm_num
  · simp [zVec_apply, h1, h2]

theorem zVec_eq_neg_one_iff (K₁ K₂ : SimpleGraph V) [DecidableRel K₁.Adj] [DecidableRel K₂.Adj]
    (u x : V) : zVec K₁ K₂ u x = -1 ↔ ¬ K₁.Adj u x ∧ K₂.Adj u x := by
  by_cases h1 : K₁.Adj u x <;> by_cases h2 : K₂.Adj u x
  · simp [zVec_apply, h1, h2]
  · simp [zVec_apply, h1, h2]; norm_num
  · simp [zVec_apply, h1, h2]
  · simp [zVec_apply, h1, h2]

theorem eq_of_coincide_of_zVec_eq_zero {K₁ K₂ : SimpleGraph V} [DecidableRel K₁.Adj]
    [DecidableRel K₂.Adj] {u : V} (hco : ∀ x y, x ≠ u → y ≠ u → (K₁.Adj x y ↔ K₂.Adj x y))
    (hz : zVec K₁ K₂ u = 0) : K₁ = K₂ := by
  ext x y
  by_cases hx : x = u
  · subst hx; have hzx := congrFun hz y; simp only [Pi.zero_apply, zVec_apply] at hzx
    by_cases h1 : K₁.Adj x y <;> by_cases h2 : K₂.Adj x y <;> simp [h1, h2] at hzx ⊢
  · by_cases hy : y = u
    · subst hy; have hzx := congrFun hz x; simp only [Pi.zero_apply, zVec_apply] at hzx
      rw [K₁.adj_comm x y, K₂.adj_comm x y]
      by_cases h1 : K₁.Adj y x <;> by_cases h2 : K₂.Adj y x <;> simp [h1, h2] at hzx ⊢
    · exact hco x y hx hy

variable [Fintype V]

/-- Indicator vector `χ_K` of high vertices (`deg_K(v) = d + 1`) over `ℚ`. -/
def chiVec (K : SimpleGraph V) [DecidableRel K.Adj] (d : ℕ) (v : V) : ℚ :=
  if K.degree v = d + 1 then 1 else 0

theorem chiVec_def (K : SimpleGraph V) [DecidableRel K.Adj] (d : ℕ) :
    chiVec K d = fun v => if K.degree v = d + 1 then 1 else 0 := rfl

@[simp, grind =] theorem chiVec_apply (K : SimpleGraph V) [DecidableRel K.Adj] (d : ℕ) (v : V) :
    chiVec K d v = if K.degree v = d + 1 then 1 else 0 := rfl

theorem chiVec_eq_one_of_degree (K : SimpleGraph V) [DecidableRel K.Adj] {d : ℕ} {v : V}
    (hv : K.degree v = d + 1) : chiVec K d v = 1 := by simp [chiVec_apply, hv]

theorem chiVec_eq_zero_of_degree (K : SimpleGraph V) [DecidableRel K.Adj] {d : ℕ} {v : V}
    (hv : K.degree v = d) : chiVec K d v = 0 := by
  have hne : K.degree v ≠ d + 1 := by omega
  simp [chiVec_apply, hne]

/-- Number `k[K₁, K₂; u]` of neighbors of `u` in `K₁` that are non-neighbors of `u` in `K₂`. -/
def kCount (K₁ K₂ : SimpleGraph V) [DecidableRel K₁.Adj] [DecidableRel K₂.Adj] (u : V) : ℕ :=
  (Finset.univ.filter fun y : V => K₁.Adj u y ∧ ¬ K₂.Adj u y).card

theorem kCount_def (K₁ K₂ : SimpleGraph V) [DecidableRel K₁.Adj] [DecidableRel K₂.Adj] (u : V) :
    kCount K₁ K₂ u = (Finset.univ.filter fun y : V => K₁.Adj u y ∧ ¬ K₂.Adj u y).card := rfl

@[simp, grind =] theorem kCount_eq_card (K₁ K₂ : SimpleGraph V) [DecidableRel K₁.Adj]
    [DecidableRel K₂.Adj] (u : V) :
    kCount K₁ K₂ u = (Finset.univ.filter fun y : V => K₁.Adj u y ∧ ¬ K₂.Adj u y).card := rfl

theorem kCount_eq_card_zVec_one (K₁ K₂ : SimpleGraph V) [DecidableRel K₁.Adj]
    [DecidableRel K₂.Adj] (u : V) :
    kCount K₁ K₂ u = (Finset.univ.filter fun x : V => zVec K₁ K₂ u x = 1).card := by
  classical
  rw [kCount_eq_card]; congr 2; ext x; simp only [zVec_eq_one_iff]

end Section3Defs

section Section3Lemmas

variable {V : Type*} [Fintype V] {G H : SimpleGraph V} [DecidableRel G.Adj]

private lemma theta_val (ce : Counterexample G H) :
    (ce.theta : ℚ) = (ce.e : ℚ) - (ce.b : ℚ) := by
  rw [show ce.theta = (ce.e : ℤ) - (ce.b : ℤ) from rfl]; push_cast; ring

private lemma mem_highFinset (ce : Counterexample G H) (x : V) :
    x ∈ ce.highFinset ↔ G.degree x = ce.d + 1 := by
  rw [show ce.highFinset = Finset.univ.filter fun v => G.degree v = ce.d + 1 from rfl]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma mem_lowFinset (ce : Counterexample G H) (x : V) :
    x ∈ ce.lowFinset ↔ G.degree x = ce.d := by
  rw [show ce.lowFinset = Finset.univ.filter fun v => G.degree v = ce.d from rfl]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- For every `K ∈ deckClass G`, `A_K χ_K = b 𝟏 + θ χ_K`. -/
theorem adjMatrix_mulVec_chiVec (ce : Counterexample G H) {K : SimpleGraph V}
    [DecidableRel K.Adj] (hK : K ∈ deckClass G) :
    (K.adjMatrix ℚ) *ᵥ chiVec K ce.d =
      fun v => (ce.b : ℚ) + (ce.theta : ℚ) * chiVec K ce.d v := by
  classical
  obtain ⟨hdegK, _, _, hbK, heK⟩ := ce.sameDeck_params_spec K hK
  ext v; rw [adjMatrix_mulVec_apply]
  have hsum : ∑ u ∈ K.neighborFinset v, chiVec K ce.d u =
      ((Finset.univ.filter fun u : V => K.Adj v u ∧ K.degree u = ce.d + 1).card : ℚ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, K.neighborFinset_eq_filter,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hadj : K.Adj v u <;> by_cases hdu : K.degree u = ce.d + 1 <;>
      simp [chiVec_apply, hadj, hdu]
  rw [hsum]
  rcases hdegK v with hv | hv
  · rw [hbK v hv, chiVec_eq_zero_of_degree K hv]; ring
  · rw [heK v hv, chiVec_eq_one_of_degree K hv, theta_val ce]; ring

omit [Fintype V] in
private lemma card_eq_of_coincide {K₁ K₂ : SimpleGraph V} {u : V}
    (hco : ∀ x y, x ≠ u → y ≠ u → (K₁.Adj x y ↔ K₂.Adj x y)) : card K₁ u = card K₂ u := by
  ext x y; exact hco x.1 y.1 x.2 y.2

private lemma degree_sub_degree_eq_zVec {K₁ K₂ : SimpleGraph V}
    [DecidableRel K₁.Adj] [DecidableRel K₂.Adj] {u : V}
    (hco : ∀ x y, x ≠ u → y ≠ u → (K₁.Adj x y ↔ K₂.Adj x y))
    (hdeg_u : K₁.degree u = K₂.degree u) (x : V) :
    (K₁.degree x : ℚ) - (K₂.degree x : ℚ) = zVec K₁ K₂ u x := by
  classical
  by_cases hxu : x = u
  · subst hxu; simp [hdeg_u]
  · have h1 := card_degree_add_ite K₁ u ⟨x, hxu⟩
    have h2 := card_degree_add_ite K₂ u ⟨x, hxu⟩
    have hcard : (card K₁ u).degree ⟨x, hxu⟩ = (card K₂ u).degree ⟨x, hxu⟩ := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      congr 1; ext y; simp only [mem_neighborFinset, card_adj]; exact hco x y.1 hxu y.2
    rw [hcard] at h1
    have hq : (K₁.degree x : ℚ) - (K₂.degree x : ℚ) =
        (if K₁.Adj x u then (1 : ℚ) else 0) - (if K₂.Adj x u then (1 : ℚ) else 0) := by
      have hz1 : (K₁.degree x : ℚ) =
          ((card K₂ u).degree ⟨x, hxu⟩ : ℚ) + (if K₁.Adj x u then 1 else 0) := by
        exact_mod_cast h1.symm
      have hz2 : (K₂.degree x : ℚ) =
          ((card K₂ u).degree ⟨x, hxu⟩ : ℚ) + (if K₂.Adj x u then 1 else 0) := by
        exact_mod_cast h2.symm
      linarith
    rw [hq, zVec_apply]; simp only [K₁.adj_comm x u, K₂.adj_comm x u]

/-- If `K₁, K₂ ∈ deckClass G` coincide outside `u`, then `K₁.degree u = K₂.degree u`,
`∑ x, z[K₁, K₂; u](x) = 0`, `k[K₂, K₁; u] = k[K₁, K₂; u]`, and
`χ_{K₁} - χ_{K₂} = z[K₁, K₂; u]`. -/
theorem lemma3_1_a (ce : Counterexample G H) {K₁ K₂ : SimpleGraph V}
    [DecidableRel K₁.Adj] [DecidableRel K₂.Adj] (hK₁ : K₁ ∈ deckClass G)
    (hK₂ : K₂ ∈ deckClass G) {u : V}
    (hco : ∀ x y, x ≠ u → y ≠ u → (K₁.Adj x y ↔ K₂.Adj x y)) :
    K₁.degree u = K₂.degree u ∧ (∑ x : V, zVec K₁ K₂ u x = 0) ∧
    kCount K₂ K₁ u = kCount K₁ K₂ u ∧ chiVec K₁ ce.d - chiVec K₂ ce.d = zVec K₁ K₂ u := by
  classical
  have h12 : SameDeck K₁ K₂ := SameDeck.trans (SameDeck.symm hK₁) hK₂
  have hE : K₁.edgeFinset.card = K₂.edgeFinset.card :=
    kelly_card_edgeFinset_eq ce.card_ge_three h12
  have hc1 := card_edgeFinset_add_degree K₁ u
  have hc2 := card_edgeFinset_add_degree K₂ u
  have hc_eq : (card K₁ u).edgeFinset.card = (card K₂ u).edgeFinset.card := by
    have hcg := card_eq_of_coincide hco
    simp only [SimpleGraph.edgeFinset, Set.toFinset_card, Fintype.card_eq_nat_card, hcg]
  have hdeg_u : K₁.degree u = K₂.degree u := by omega
  have hk_eq : kCount K₂ K₁ u = kCount K₁ K₂ u := by
    have hs1 : K₁.degree u =
        (Finset.univ.filter fun y : V => K₁.Adj u y ∧ K₂.Adj u y).card + kCount K₁ K₂ u := by
      rw [← card_neighborFinset_eq_degree, kCount_eq_card, ← Finset.card_union_of_disjoint]
      · congr 1; ext y; simp [mem_neighborFinset]; tauto
      · rw [Finset.disjoint_left]; intro y hy1 hy2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2; exact hy2.2 hy1.2
    have hs2 : K₂.degree u =
        (Finset.univ.filter fun y : V => K₁.Adj u y ∧ K₂.Adj u y).card + kCount K₂ K₁ u := by
      rw [← card_neighborFinset_eq_degree, kCount_eq_card, ← Finset.card_union_of_disjoint]
      · congr 1; ext y; simp [mem_neighborFinset]; tauto
      · rw [Finset.disjoint_left]; intro y hy1 hy2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2; exact hy2.2 hy1.1
    omega
  obtain ⟨hdeg1, _⟩ := ce.sameDeck_params_spec K₁ hK₁
  obtain ⟨hdeg2, _⟩ := ce.sameDeck_params_spec K₂ hK₂
  have hchi : chiVec K₁ ce.d - chiVec K₂ ce.d = zVec K₁ K₂ u := by
    ext x; simp only [Pi.sub_apply]
    have hc1x : chiVec K₁ ce.d x = (K₁.degree x : ℚ) - (ce.d : ℚ) := by
      rcases hdeg1 x with h | h
      · rw [chiVec_eq_zero_of_degree K₁ h, h]; ring
      · rw [chiVec_eq_one_of_degree K₁ h, h]; push_cast; ring
    have hc2x : chiVec K₂ ce.d x = (K₂.degree x : ℚ) - (ce.d : ℚ) := by
      rcases hdeg2 x with h | h
      · rw [chiVec_eq_zero_of_degree K₂ h, h]; ring
      · rw [chiVec_eq_one_of_degree K₂ h, h]; push_cast; ring
    rw [hc1x, hc2x]; linarith [degree_sub_degree_eq_zVec hco hdeg_u x]
  have hsum_z : ∑ x : V, zVec K₁ K₂ u x = 0 := by
    have hz : ∑ x : V, zVec K₁ K₂ u x = ∑ x : V, ((K₁.degree x : ℚ) - (K₂.degree x : ℚ)) :=
      Finset.sum_congr rfl fun x _ => (degree_sub_degree_eq_zVec hco hdeg_u x).symm
    have hs1 : ∑ x : V, (K₁.degree x : ℚ) = 2 * (K₁.edgeFinset.card : ℚ) := by
      exact_mod_cast sum_degrees_eq_twice_card_edges K₁
    have hs2 : ∑ x : V, (K₂.degree x : ℚ) = 2 * (K₂.edgeFinset.card : ℚ) := by
      exact_mod_cast sum_degrees_eq_twice_card_edges K₂
    rw [hz, Finset.sum_sub_distrib, hs1, hs2, hE, sub_self]
  exact ⟨hdeg_u, hsum_z, hk_eq, hchi⟩

/-- If `z[K₁, K₂; u](x) = 1`, `x` is high in `K₁`; if `-1`, `x` is low in `K₁`. -/
theorem lemma3_1_b (ce : Counterexample G H) {K₁ K₂ : SimpleGraph V}
    [DecidableRel K₁.Adj] [DecidableRel K₂.Adj] (hK₁ : K₁ ∈ deckClass G)
    (hK₂ : K₂ ∈ deckClass G) {u : V}
    (hco : ∀ x y, x ≠ u → y ≠ u → (K₁.Adj x y ↔ K₂.Adj x y)) (x : V) :
    (zVec K₁ K₂ u x = 1 → K₁.degree x = ce.d + 1) ∧
    (zVec K₁ K₂ u x = -1 → K₁.degree x = ce.d) := by
  obtain ⟨_, _, _, hchi⟩ := lemma3_1_a ce hK₁ hK₂ hco
  obtain ⟨hdeg1, _⟩ := ce.sameDeck_params_spec K₁ hK₁
  have hzx := congrFun hchi x; simp only [Pi.sub_apply] at hzx
  refine ⟨fun hz1 => ?_, fun hz1 => ?_⟩
  · rw [hz1] at hzx; rcases hdeg1 x with hx | hx
    · rw [chiVec_eq_zero_of_degree K₁ hx] at hzx
      by_cases h2 : K₂.degree x = ce.d + 1
      · simp [chiVec_apply, h2] at hzx; norm_num at hzx
      · simp [chiVec_apply, h2] at hzx
    · exact hx
  · rw [hz1] at hzx; rcases hdeg1 x with hx | hx
    · exact hx
    · rw [chiVec_eq_one_of_degree K₁ hx] at hzx
      by_cases h2 : K₂.degree x = ce.d + 1
      · simp [chiVec_apply, h2] at hzx
      · simp [chiVec_apply, h2] at hzx; norm_num at hzx

/-- Eigenvector-like relation for the extension difference vector:
`(A_{K₁} - (θ - s) I) z[K₁, K₂; u] = k[K₁, K₂; u] ε_u`. -/
theorem lemma3_1_c [DecidableEq V] (ce : Counterexample G H) {K₁ K₂ : SimpleGraph V}
    [DecidableRel K₁.Adj] [DecidableRel K₂.Adj] (hK₁ : K₁ ∈ deckClass G)
    (hK₂ : K₂ ∈ deckClass G) {u : V}
    (hco : ∀ x y, x ≠ u → y ≠ u → (K₁.Adj x y ↔ K₂.Adj x y)) :
    (K₁.adjMatrix ℚ - ((ce.theta : ℚ) - chiVec K₁ ce.d u) • (1 : Matrix V V ℚ)) *ᵥ
        zVec K₁ K₂ u =
      (kCount K₁ K₂ u : ℚ) • Pi.single u (1 : ℚ) := by
  obtain ⟨hdeg_u, _, _, hchi⟩ := lemma3_1_a ce hK₁ hK₂ hco
  have heq1 := adjMatrix_mulVec_chiVec ce hK₁
  have heq2 := adjMatrix_mulVec_chiVec ce hK₂
  have hchi1 : chiVec K₁ ce.d = chiVec K₂ ce.d + zVec K₁ K₂ u := by rw [← hchi]; ext y; simp
  have hs_eq : chiVec K₂ ce.d u = chiVec K₁ ce.d u := by simp [chiVec_apply, hdeg_u]
  ext x; rw [sub_mulVec, smul_mulVec, one_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hxu : x = u
  · subst hxu
    rw [zVec_apply_self, mul_zero, sub_zero, Pi.single_eq_same, mul_one, adjMatrix_mulVec_apply,
      kCount_eq_card, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter,
      K₁.neighborFinset_eq_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h1 : K₁.Adj x y <;> by_cases h2 : K₂.Adj x y <;> simp [zVec_apply, h1, h2]
  · rw [Pi.single_eq_of_ne hxu, mul_zero]
    have hsub : ((K₁.adjMatrix ℚ) *ᵥ chiVec K₂ ce.d) x -
        ((K₂.adjMatrix ℚ) *ᵥ chiVec K₂ ce.d) x =
        ∑ y : V, (K₁.adjMatrix ℚ x y - K₂.adjMatrix ℚ x y) * chiVec K₂ ce.d y := by
      simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    have hterm : ∀ y : V, y ≠ u →
        (K₁.adjMatrix ℚ x y - K₂.adjMatrix ℚ x y) * chiVec K₂ ce.d y = 0 := by
      intro y hyu; have hxy : K₁.Adj x y ↔ K₂.Adj x y := hco x y hxu hyu
      by_cases h : K₁.Adj x y
      · simp [adjMatrix_apply, h, hxy.mp h]
      · simp [adjMatrix_apply, h, show ¬ K₂.Adj x y from fun hc => h (hxy.mpr hc)]
    rw [Finset.sum_eq_single u (fun y _ hy => hterm y hy) (by simp)] at hsub
    have hmat : K₁.adjMatrix ℚ x u - K₂.adjMatrix ℚ x u = zVec K₁ K₂ u x := by
      simp only [adjMatrix_apply, zVec_apply, K₁.adj_comm x u, K₂.adj_comm x u]
    rw [hmat, hs_eq] at hsub
    have h1x := congrFun heq1 x; have h2x := congrFun heq2 x
    rw [hchi1, mulVec_add] at h1x; simp only [Pi.add_apply] at h1x
    have hzx := congrFun hchi x; simp only [Pi.sub_apply] at hzx
    linarith

/-- Distinct extensions differ in at least one incident edge: if `K₁ ≠ K₂`, then
`1 ≤ k[K₁, K₂; u]`. -/
theorem lemma3_1_d (ce : Counterexample G H) {K₁ K₂ : SimpleGraph V}
    [DecidableRel K₁.Adj] [DecidableRel K₂.Adj] (hK₁ : K₁ ∈ deckClass G)
    (hK₂ : K₂ ∈ deckClass G) {u : V}
    (hco : ∀ x y, x ≠ u → y ≠ u → (K₁.Adj x y ↔ K₂.Adj x y)) (hne : K₁ ≠ K₂) :
    1 ≤ kCount K₁ K₂ u := by
  classical
  by_contra hk
  have hk0 : kCount K₁ K₂ u = 0 := by omega
  have hk0' : kCount K₂ K₁ u = 0 := (lemma3_1_a ce hK₁ hK₂ hco).2.2.1.trans hk0
  refine hne (eq_of_coincide_of_zVec_eq_zero hco ?_)
  ext x; simp only [Pi.zero_apply]
  rcases zVec_values K₁ K₂ u x with h | h | h
  · have hmem : x ∈ Finset.univ.filter fun y => K₁.Adj u y ∧ ¬ K₂.Adj u y := by
      simp [(zVec_eq_one_iff K₁ K₂ u x).mp h]
    have hpos : 0 < kCount K₁ K₂ u := Finset.card_pos.mpr ⟨x, hmem⟩
    omega
  · exact h
  · have h' := (zVec_eq_neg_one_iff K₁ K₂ u x).mp h
    have hmem : x ∈ Finset.univ.filter fun y => K₂.Adj u y ∧ ¬ K₁.Adj u y := by simp [h'.1, h'.2]
    have hpos : 0 < kCount K₂ K₁ u := Finset.card_pos.mpr ⟨x, hmem⟩
    omega

omit [Fintype V] in
private lemma extend_card_helper [DecidableEq V] {K X : SimpleGraph V} {u x : V}
    (hsim : SameDeck K X) (ψ : card K u ≃g card X x) :
    let π := extendPerm ψ.toEquiv; let K' := graphMap π.symm X
    K' ∈ cardExtensions K u ∧ Nonempty (K' ≃g X) := by
  intro π K'; have hiso : K' ≃g X := (graphMap_iso π.symm X).symm
  refine ⟨⟨SameDeck.trans hsim (SameDeck.of_iso hiso.symm), fun a b ha hb => ?_⟩, ⟨hiso⟩⟩
  have ha' : π a = (ψ ⟨a, ha⟩).1 := extendPerm_apply_ne ha ψ.toEquiv
  have hb' : π b = (ψ ⟨b, hb⟩).1 := extendPerm_apply_ne hb ψ.toEquiv
  calc K'.Adj a b ↔ X.Adj (π a) (π b) := by simp [K', graphMap_adj]
    _ ↔ (card X x).Adj (ψ ⟨a, ha⟩) (ψ ⟨b, hb⟩) := by rw [ha', hb']; rfl
    _ ↔ (card K u).Adj ⟨a, ha⟩ ⟨b, hb⟩ := ψ.map_rel_iff
    _ ↔ K.Adj a b := Iff.rfl

/-- For every `K ∈ deckClass G` and `u : V`, `𝒞_K(u)` contains a graph isomorphic to `G` and a
graph isomorphic to `H`; in particular, there exists `K' ∈ 𝒞_K(u)` with `K' ≠ K`. -/
theorem lemma3_2 (ce : Counterexample G H) {K : SimpleGraph V} (hK : K ∈ deckClass G) (u : V) :
    (∃ K_G ∈ cardExtensions K u, Nonempty (K_G ≃g G)) ∧
    (∃ K_H ∈ cardExtensions K u, Nonempty (K_H ≃g H)) ∧
    (∃ K' ∈ cardExtensions K u, K' ≠ K) := by
  classical
  obtain ⟨σG, hσG⟩ := SameDeck.symm hK
  obtain ⟨σH, hσH⟩ := SameDeck.trans (SameDeck.symm hK) ce.sameDeck
  obtain ⟨ψG⟩ := hσG u; obtain ⟨ψH⟩ := hσH u
  obtain ⟨hmemG, hisoG⟩ := extend_card_helper (SameDeck.symm hK) ψG
  obtain ⟨hmemH, hisoH⟩ := extend_card_helper (SameDeck.trans (SameDeck.symm hK) ce.sameDeck) ψH
  refine ⟨⟨_, hmemG, hisoG⟩, ⟨_, hmemH, hisoH⟩, ?_⟩
  by_cases hG : graphMap (extendPerm ψG.toEquiv).symm G = K
  · refine ⟨_, hmemH, fun hH => ?_⟩
    obtain ⟨eG⟩ := hisoG; obtain ⟨eH⟩ := hisoH; rw [hG] at eG; rw [hH] at eH
    exact ce.not_iso.elim (eG.symm.trans eH)
  · exact ⟨_, hmemG, hG⟩

/-- If `K ∈ deckClass G`, `u : V`, `s = χ_K(u)`, and `A_K f = (θ - s) f`, then `f u = 0`.
Consequently, `f x = 0` for all `x` with `χ_K(x) = χ_K(u)`. -/
theorem lemma3_3 (ce : Counterexample G H) {K : SimpleGraph V}
    [DecidableRel K.Adj] (hK : K ∈ deckClass G) (u : V) (f : V → ℚ)
    (heig : (K.adjMatrix ℚ) *ᵥ f = ((ce.theta : ℚ) - chiVec K ce.d u) • f) :
    f u = 0 ∧ ∀ x : V, chiVec K ce.d x = chiVec K ce.d u → f x = 0 := by
  classical
  have hvanish : ∀ v : V,
      (K.adjMatrix ℚ) *ᵥ f = ((ce.theta : ℚ) - chiVec K ce.d v) • f → f v = 0 := by
    intro v hv
    obtain ⟨_, _, K', hK', hne⟩ := lemma3_2 ce hK v
    have hk_pos : 1 ≤ kCount K K' v :=
      lemma3_1_d ce hK (SameDeck.trans hK hK'.1)
        (fun x y hx hy => (hK'.2 x y hx hy).symm) hne.symm
    have hdot := congrArg (dotProduct f)
      (lemma3_1_c ce hK (SameDeck.trans hK hK'.1) (fun x y hx hy => (hK'.2 x y hx hy).symm))
    have hrhs : f ⬝ᵥ ((kCount K K' v : ℚ) • Pi.single v (1 : ℚ)) =
        (kCount K K' v : ℚ) * f v := by simp [dotProduct, Pi.single_apply, mul_comm]
    have hlhs : f ⬝ᵥ ((K.adjMatrix ℚ - ((ce.theta : ℚ) - chiVec K ce.d v) •
        (1 : Matrix V V ℚ)) *ᵥ zVec K K' v) = 0 := by
      rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_mulVec,
        ← mulVec_transpose, transpose_adjMatrix, hv, smul_dotProduct, smul_eq_mul, sub_self]
    rw [hlhs, hrhs] at hdot
    have hk_ne : (kCount K K' v : ℚ) ≠ 0 := by exact_mod_cast (by omega : kCount K K' v ≠ 0)
    exact (mul_eq_zero.mp hdot.symm).resolve_left hk_ne
  refine ⟨hvanish u heig, fun x hx => hvanish x (hx ▸ heig)⟩

/-- For `K ∈ deckClass G`, `u : V`, and `K₁, K₂ ∈ 𝒞_K(u) \ {K}`, `k[K, K₁; u] = k[K, K₂; u]`
and `z[K, K₁; u](x) = z[K, K₂; u](x)` on `{x | χ_K(x) = χ_K(u)}`. -/
theorem lemma3_4 (ce : Counterexample G H) {K : SimpleGraph V} [DecidableRel K.Adj]
    (hK : K ∈ deckClass G) (u : V) {K₁ K₂ : SimpleGraph V} [DecidableRel K₁.Adj]
    [DecidableRel K₂.Adj] (hK₁ : K₁ ∈ cardExtensions K u) (hK₂ : K₂ ∈ cardExtensions K u)
    (hne₁ : K₁ ≠ K) (hne₂ : K₂ ≠ K) :
    kCount K K₁ u = kCount K K₂ u ∧
    ∀ x : V, chiVec K ce.d x = chiVec K ce.d u → zVec K K₁ u x = zVec K K₂ u x := by
  classical
  have hK₁' : K₁ ∈ deckClass G := SameDeck.trans hK hK₁.1
  have hK₂' : K₂ ∈ deckClass G := SameDeck.trans hK hK₂.1
  have hco₁ : ∀ x y, x ≠ u → y ≠ u → (K.Adj x y ↔ K₁.Adj x y) :=
    fun x y hx hy => (hK₁.2 x y hx hy).symm
  have hco₂ : ∀ x y, x ≠ u → y ≠ u → (K.Adj x y ↔ K₂.Adj x y) :=
    fun x y hx hy => (hK₂.2 x y hx hy).symm
  let k₁ := kCount K K₁ u; let k₂ := kCount K K₂ u
  have hk₁_pos : 1 ≤ k₁ := lemma3_1_d ce hK hK₁' hco₁ hne₁.symm
  have hk₂_pos : 1 ≤ k₂ := lemma3_1_d ce hK hK₂' hco₂ hne₂.symm
  let y : V → ℚ := (k₂ : ℚ) • zVec K K₁ u - (k₁ : ℚ) • zVec K K₂ u
  have hy_eig : (K.adjMatrix ℚ) *ᵥ y = ((ce.theta : ℚ) - chiVec K ce.d u) • y := by
    have hdiff : (K.adjMatrix ℚ - ((ce.theta : ℚ) - chiVec K ce.d u) • (1 : Matrix V V ℚ)) *ᵥ y =
        0 := by
      simp only [y, mulVec_sub, mulVec_smul, lemma3_1_c ce hK hK₁' hco₁,
        lemma3_1_c ce hK hK₂' hco₂, smul_smul]
      dsimp only [k₁, k₂]; rw [mul_comm (kCount K K₂ u : ℚ) (kCount K K₁ u : ℚ), sub_self]
    rwa [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hdiff
  have hy_vanish := (lemma3_3 ce hK u y hy_eig).2
  have hfind : ∃ x₀ : V, chiVec K ce.d x₀ = chiVec K ce.d u ∧
      zVec K K₁ u x₀ = zVec K K₂ u x₀ ∧ zVec K K₁ u x₀ ≠ 0 := by
    rcases (ce.sameDeck_params_spec K hK).1 u with hu | hu
    · have hk_opp : kCount K₁ K u = k₁ := (lemma3_1_a ce hK hK₁' hco₁).2.2.1
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by rw [← kCount_eq_card, hk_opp]; omega :
        0 < (Finset.univ.filter fun x : V => K₁.Adj u x ∧ ¬ K.Adj u x).card)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₀
      have hz1 : zVec K K₁ u x₀ = -1 := (zVec_eq_neg_one_iff K K₁ u x₀).mpr ⟨hx₀.2, hx₀.1⟩
      have hchi_eq : chiVec K ce.d x₀ = chiVec K ce.d u := by
        rw [chiVec_eq_zero_of_degree K ((lemma3_1_b ce hK hK₁' hco₁ x₀).2 hz1),
          chiVec_eq_zero_of_degree K hu]
      have hy0 := hy_vanish x₀ hchi_eq
      simp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hz1] at hy0
      have hz2 : zVec K K₂ u x₀ = -1 := by
        rcases zVec_values K K₂ u x₀ with h | h | h
        · rw [h] at hy0
          have hpos' : (0 : ℚ) < (k₁ : ℚ) + (k₂ : ℚ) := by positivity
          linarith
        · rw [h] at hy0; have : k₂ = 0 := by exact_mod_cast (by linarith : (k₂ : ℚ) = 0)
          omega
        · exact h
      exact ⟨x₀, hchi_eq, by rw [hz1, hz2], by rw [hz1]; norm_num⟩
    · obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by rw [← kCount_eq_card]; exact hk₁_pos :
        0 < (Finset.univ.filter fun x : V => K.Adj u x ∧ ¬ K₁.Adj u x).card)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₀
      have hz1 : zVec K K₁ u x₀ = 1 := (zVec_eq_one_iff K K₁ u x₀).mpr hx₀
      have hchi_eq : chiVec K ce.d x₀ = chiVec K ce.d u := by
        rw [chiVec_eq_one_of_degree K ((lemma3_1_b ce hK hK₁' hco₁ x₀).1 hz1),
          chiVec_eq_one_of_degree K hu]
      have hy0 := hy_vanish x₀ hchi_eq
      simp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hz1] at hy0
      have hz2 : zVec K K₂ u x₀ = 1 := by
        rcases zVec_values K K₂ u x₀ with h | h | h
        · exact h
        · rw [h] at hy0; have : k₂ = 0 := by exact_mod_cast (by linarith : (k₂ : ℚ) = 0)
          omega
        · rw [h] at hy0
          have hpos' : (0 : ℚ) < (k₁ : ℚ) + (k₂ : ℚ) := by positivity
          linarith
      exact ⟨x₀, hchi_eq, by rw [hz1, hz2], by rw [hz1]; norm_num⟩
  obtain ⟨x₀, hx₀_chi, hx₀_z, hx₀_ne⟩ := hfind
  have hy0 := hy_vanish x₀ hx₀_chi
  simp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← hx₀_z] at hy0
  have hk_rat : (k₂ : ℚ) = (k₁ : ℚ) := by
    have hfac : ((k₂ : ℚ) - (k₁ : ℚ)) * zVec K K₁ u x₀ = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hx₀_ne)
  have hk_eq : k₁ = k₂ := by exact_mod_cast hk_rat.symm
  refine ⟨hk_eq, fun x hx => ?_⟩
  have hyx := hy_vanish x hx
  simp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← hk_eq] at hyx
  have hk1_ne : (k₁ : ℚ) ≠ 0 := by exact_mod_cast (by omega : k₁ ≠ 0)
  have hfac : (k₁ : ℚ) * (zVec K K₁ u x - zVec K K₂ u x) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hk1_ne)

namespace Counterexample

variable (ce : Counterexample G H)

/-- The invariant extension difference count `κ(u) = k[G, K; u]` for `K ∈ 𝒞_G(u) \ {G}`. -/
noncomputable def kappa (u : V) : ℕ :=
  let K := Classical.choose (lemma3_2 ce (mem_deckClass_self G) u).2.2
  have : DecidableRel K.Adj := Classical.decRel _
  kCount G K u

/-- `κ(u) ≥ 1`, and `k[X, Y; u] = κ(u)` for all distinct `X, Y ∈ cardExtensions G u`. -/
theorem kappa_pos (u : V) : 1 ≤ ce.kappa u := by
  classical
  have hspec := Classical.choose_spec (lemma3_2 ce (mem_deckClass_self G) u).2.2
  exact lemma3_1_d ce (mem_deckClass_self G) hspec.1.1
    (fun x y hx hy => (hspec.1.2 x y hx hy).symm) hspec.2.symm

theorem kCount_eq_kappa (u : V) {X Y : SimpleGraph V} [DecidableRel X.Adj] [DecidableRel Y.Adj]
    (hX : X ∈ cardExtensions G u) (hY : Y ∈ cardExtensions G u) (hXY : X ≠ Y) :
    kCount X Y u = ce.kappa u := by
  classical
  let K₀ := Classical.choose (lemma3_2 ce (mem_deckClass_self G) u).2.2
  have hK₀ : K₀ ∈ cardExtensions G u ∧ K₀ ≠ G :=
    Classical.choose_spec (lemma3_2 ce (mem_deckClass_self G) u).2.2
  have hk0_eq : kCount G K₀ u = ce.kappa u := by simp only [kappa]; congr 1
  by_cases hXg : X = G
  · have hkq : kCount X Y u = kCount G Y u := by
      simp only [kCount_eq_card]; congr 2; ext y; simp [hXg]
    rw [hkq]
    exact (lemma3_4 ce (mem_deckClass_self G) u hY hK₀.1 (hXg ▸ hXY).symm hK₀.2).1.trans hk0_eq
  · have hYX : Y ∈ cardExtensions X u := (cardExtensions_eq_of_mem hX).symm ▸ hY
    have hGX : G ∈ cardExtensions X u :=
      (cardExtensions_eq_of_mem hX).symm ▸ mem_cardExtensions_self G u
    have h1 : kCount X Y u = kCount X G u :=
      (lemma3_4 ce hX.1 u hYX hGX hXY.symm (fun h => hXg h.symm)).1
    have h2 : kCount X G u = kCount G X u :=
      (lemma3_1_a ce (mem_deckClass_self G) hX.1 (fun a b ha hb => (hX.2 a b ha hb).symm)).2.2.1
    have h3 : kCount G X u = kCount G K₀ u :=
      (lemma3_4 ce (mem_deckClass_self G) u hX hK₀.1 hXg hK₀.2).1
    rw [h1, h2, h3, hk0_eq]

/-- If `G.degree u = G.degree u'`, there is a permutation `π` with `π u = u'` such that
`graphMap π` maps `cardExtensions G u` bijectively onto `cardExtensions G u'`, and
`κ(u) = κ(u')`. -/
theorem cardExtensions_bij_of_same_degree {u u' : V} (hdeg : G.degree u = G.degree u') :
    ∃ π : Equiv.Perm V, π u = u' ∧
      (∀ X : SimpleGraph V, X ∈ cardExtensions G u ↔ graphMap π X ∈ cardExtensions G u') ∧
      ce.kappa u = ce.kappa u' := by
  classical
  obtain ⟨ψ⟩ := card_iso_of_same_degree ce.card_ge_three ce.cardTypeCount_eq_two
    ce.degree_dichotomy ce.exists_low ce.exists_high hdeg
  let π := extendPerm ψ.toEquiv
  have hπu : π u = u' := extendPerm_apply_self ψ.toEquiv
  have hiff : ∀ X : SimpleGraph V,
      X ∈ cardExtensions G u ↔ graphMap π X ∈ cardExtensions G u' := by
    intro X; constructor
    · intro hX
      refine ⟨SameDeck.trans hX.1 (SameDeck.of_iso (graphMap_iso π X)), fun a b ha hb => ?_⟩
      have ha' := extendPerm_symm_apply_ne ha ψ.toEquiv
      have hb' := extendPerm_symm_apply_ne hb ψ.toEquiv
      calc (graphMap π X).Adj a b ↔ X.Adj (π.symm a) (π.symm b) := graphMap_adj π X a b
        _ ↔ G.Adj (π.symm a) (π.symm b) :=
            hX.2 _ _ (by rw [ha']; exact (ψ.symm ⟨a, ha⟩).2) (by rw [hb']; exact (ψ.symm ⟨b, hb⟩).2)
        _ ↔ (card G u).Adj (ψ.symm ⟨a, ha⟩) (ψ.symm ⟨b, hb⟩) := by rw [ha', hb']; rfl
        _ ↔ (card G u').Adj ⟨a, ha⟩ ⟨b, hb⟩ := ψ.symm.map_rel_iff
        _ ↔ G.Adj a b := Iff.rfl
    · intro hπX
      have hinv : graphMap π.symm (graphMap π X) ∈ cardExtensions G u := by
        refine ⟨SameDeck.trans hπX.1 (SameDeck.of_iso (graphMap_iso π.symm (graphMap π X))),
          fun a b ha hb => ?_⟩
        have ha' := extendPerm_apply_ne ha ψ.toEquiv
        have hb' := extendPerm_apply_ne hb ψ.toEquiv
        calc (graphMap π.symm (graphMap π X)).Adj a b ↔ (graphMap π X).Adj (π a) (π b) := by
                simp [graphMap_adj]
          _ ↔ G.Adj (π a) (π b) :=
              hπX.2 _ _ (by rw [ha']; exact (ψ ⟨a, ha⟩).2) (by rw [hb']; exact (ψ ⟨b, hb⟩).2)
          _ ↔ (card G u').Adj (ψ ⟨a, ha⟩) (ψ ⟨b, hb⟩) := by rw [ha', hb']; rfl
          _ ↔ (card G u).Adj ⟨a, ha⟩ ⟨b, hb⟩ := ψ.map_rel_iff
          _ ↔ G.Adj a b := Iff.rfl
      simpa [graphMap_symm_self] using hinv
  have hkappa : ce.kappa u = ce.kappa u' := by
    obtain ⟨_, _, K', hK', hne⟩ := lemma3_2 ce (mem_deckClass_self G) u
    have hπG : graphMap π G ∈ cardExtensions G u' := (hiff G).mp (mem_cardExtensions_self G u)
    have hπK : graphMap π K' ∈ cardExtensions G u' := (hiff K').mp hK'
    have hπ_ne : graphMap π K' ≠ graphMap π G := fun h => hne (graphMap_injective π h)
    have hk1 := ce.kCount_eq_kappa u (mem_cardExtensions_self G u) hK' hne.symm
    have hk2 := ce.kCount_eq_kappa u' hπG hπK hπ_ne.symm
    have hcount_eq : kCount (graphMap π G) (graphMap π K') u' = kCount G K' u := by
      simp only [kCount_eq_card]
      refine Finset.card_bij (fun y _ => π.symm y)
        (fun y hy => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, graphMap_adj, ← hπu,
            Equiv.symm_apply_apply] at hy
          simpa using hy)
        (fun _ _ _ _ h => π.symm.injective h)
        (fun y hy => ⟨π y, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          simpa [graphMap_adj, ← hπu] using hy, π.symm_apply_apply y⟩)
    rw [← hk1, ← hk2, hcount_eq]
  exact ⟨π, hπu, hiff, hkappa⟩

/-- Parameter `k₀ = κ(v)` for low vertices `v ∈ L`. -/
noncomputable def k0 : ℕ := ce.kappa (Classical.choose ce.exists_low)

/-- Parameter `k₁ = κ(w)` for high vertices `w ∈ U`. -/
noncomputable def k1 : ℕ := ce.kappa (Classical.choose ce.exists_high)

theorem kappa_eq_k0 {v : V} (hv : G.degree v = ce.d) : ce.kappa v = ce.k0 := by
  obtain ⟨_, _, _, hk⟩ := ce.cardExtensions_bij_of_same_degree
    (hv.trans (Classical.choose_spec ce.exists_low).symm)
  rw [k0]; exact hk

theorem kappa_eq_k1 {w : V} (hw : G.degree w = ce.d + 1) : ce.kappa w = ce.k1 := by
  obtain ⟨_, _, _, hk⟩ := ce.cardExtensions_bij_of_same_degree
    (hw.trans (Classical.choose_spec ce.exists_high).symm)
  rw [k1]; exact hk

theorem k0_pos : 1 ≤ ce.k0 := ce.kappa_pos _

theorem k1_pos : 1 ≤ ce.k1 := ce.kappa_pos _

end Counterexample

end Section3Lemmas

section Section4

variable {V : Type*} [Fintype V]

/-- Set `{x : z[G, K; v](x) = 1}` of neighbors lost by `v` in `K` (`S(K)` or `R₁(v)`). -/
def lostNeighbors (G K : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel K.Adj] (v : V) :
    Finset V :=
  Finset.univ.filter fun x : V => zVec G K v x = 1

/-- Set `{x : z[G, K; v](x) = -1}` of neighbors gained by `v` in `K`. -/
def gainedNeighbors (G K : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel K.Adj] (v : V) :
    Finset V :=
  Finset.univ.filter fun x : V => zVec G K v x = -1

@[simp, grind =] theorem mem_lostNeighbors (G K : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel K.Adj] (v x : V) : x ∈ lostNeighbors G K v ↔ G.Adj v x ∧ ¬ K.Adj v x := by
  simp only [lostNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, zVec_eq_one_iff]

@[simp, grind =] theorem mem_gainedNeighbors (G K : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel K.Adj] (v x : V) : x ∈ gainedNeighbors G K v ↔ ¬ G.Adj v x ∧ K.Adj v x := by
  simp only [gainedNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, zVec_eq_neg_one_iff]

variable {G H : SimpleGraph V} [DecidableRel G.Adj]

theorem lostNeighbors_card (ce : Counterexample G H) {v : V} {K : SimpleGraph V}
    [DecidableRel K.Adj] (hK : K ∈ cardExtensions G v) (hne : K ≠ G) :
    (lostNeighbors G K v).card = ce.kappa v := by
  classical
  have h1 : (lostNeighbors G K v).card = kCount G K v := by rw [kCount_eq_card_zVec_one]; rfl
  rw [h1, ce.kCount_eq_kappa v (mem_cardExtensions_self G v) hK hne.symm]

theorem gainedNeighbors_card (ce : Counterexample G H) {v : V} {K : SimpleGraph V}
    [DecidableRel K.Adj] (hK : K ∈ cardExtensions G v) (hne : K ≠ G) :
    (gainedNeighbors G K v).card = ce.kappa v := by
  classical
  have h1 : (gainedNeighbors G K v).card = kCount K G v := by
    rw [kCount_eq_card]; congr 2; ext x; simp [mem_gainedNeighbors, and_comm]
  have h2 : kCount K G v = kCount G K v :=
    (lemma3_1_a ce (mem_deckClass_self G) hK.1 (fun a b ha hb => (hK.2 a b ha hb).symm)).2.2.1
  rw [h1, h2, ce.kCount_eq_kappa v (mem_cardExtensions_self G v) hK hne.symm]

theorem lostNeighbors_subset [DecidableEq V] (ce : Counterexample G H) {v : V}
    {K : SimpleGraph V} [DecidableRel K.Adj] (hK : K ∈ cardExtensions G v) :
    lostNeighbors G K v ⊆ G.neighborFinset v ∩ ce.highFinset := by
  intro x hx; simp only [mem_lostNeighbors] at hx
  have hdeg : G.degree x = ce.d + 1 :=
    (lemma3_1_b ce (mem_deckClass_self G) hK.1
      (fun a b ha hb => (hK.2 a b ha hb).symm) x).1 ((zVec_eq_one_iff G K v x).mpr hx)
  exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G v x).mpr hx.1, (mem_highFinset ce x).mpr hdeg⟩

theorem gainedNeighbors_subset [DecidableEq V] (ce : Counterexample G H) {v : V}
    {K : SimpleGraph V} [DecidableRel K.Adj] (hK : K ∈ cardExtensions G v) :
    gainedNeighbors G K v ⊆ ce.lowFinset \ insert v (G.neighborFinset v) := by
  intro x hx; simp only [mem_gainedNeighbors] at hx
  have hdeg : G.degree x = ce.d :=
    (lemma3_1_b ce (mem_deckClass_self G) hK.1
      (fun a b ha hb => (hK.2 a b ha hb).symm) x).2 ((zVec_eq_neg_one_iff G K v x).mpr hx)
  have hne : x ≠ v := fun h => by subst h; exact K.loopless.irrefl _ hx.2
  refine Finset.mem_sdiff.mpr ⟨(mem_lowFinset ce x).mpr hdeg, fun h => ?_⟩
  simp only [Finset.mem_insert, mem_neighborFinset] at h; exact h.elim hne hx.1

private lemma zVec_high_eq_ite [DecidableEq V] (ce : Counterexample G H) {v : V}
    {K : SimpleGraph V} [DecidableRel K.Adj] (hK : K ∈ cardExtensions G v) {x : V}
    (hx : G.degree x = ce.d + 1) :
    zVec G K v x = if x ∈ lostNeighbors G K v then 1 else 0 := by
  rcases zVec_values G K v x with h | h | h
  · have hmem : x ∈ lostNeighbors G K v :=
      (mem_lostNeighbors G K v x).mpr ((zVec_eq_one_iff G K v x).mp h)
    simp only [h, hmem, ↓reduceIte]
  · have hmem : x ∉ lostNeighbors G K v := fun hc => by
      have h1 := (zVec_eq_one_iff G K v x).mpr ((mem_lostNeighbors G K v x).mp hc); linarith
    simp only [h, hmem, ↓reduceIte]
  · have := (lemma3_1_b ce (mem_deckClass_self G) hK.1
      (fun a b ha hb => (hK.2 a b ha hb).symm) x).2 h
    omega

/-- Extension difference vector satisfies `(A_G - λ_v I) z_K = κ(v) ε_v` for
`K ∈ 𝒞_G(v) \ {G}`. -/
theorem adjMatrix_mulVec_zVec_extension [DecidableEq V] (ce : Counterexample G H) {v : V}
    {K : SimpleGraph V} [DecidableRel K.Adj] (hK : K ∈ cardExtensions G v) (hne : K ≠ G) :
    (G.adjMatrix ℚ - ((ce.theta : ℚ) - chiVec G ce.d v) • (1 : Matrix V V ℚ)) *ᵥ
        zVec G K v =
      (ce.kappa v : ℚ) • Pi.single v (1 : ℚ) := by
  have h31c := lemma3_1_c ce (mem_deckClass_self G) hK.1 (fun a b ha hb => (hK.2 a b ha hb).symm)
  rwa [ce.kCount_eq_kappa v (mem_cardExtensions_self G v) hK hne.symm] at h31c

/-- For low `v` and two extensions `K₁, K₂ ∈ 𝒞_G(v) \ {G}`, `z_{K₁} - z_{K₂}` is a
`θ`-eigenvector of `A_G`. -/
theorem adjMatrix_mulVec_zVec_sub (ce : Counterexample G H) {v : V}
    (hv : G.degree v = ce.d) {K₁ K₂ : SimpleGraph V} [DecidableRel K₁.Adj]
    [DecidableRel K₂.Adj] (hK₁ : K₁ ∈ cardExtensions G v) (hK₂ : K₂ ∈ cardExtensions G v)
    (hne₁ : K₁ ≠ G) (hne₂ : K₂ ≠ G) :
    (G.adjMatrix ℚ) *ᵥ (zVec G K₁ v - zVec G K₂ v) =
      (ce.theta : ℚ) • (zVec G K₁ v - zVec G K₂ v) := by
  classical
  have h1 := adjMatrix_mulVec_zVec_extension ce hK₁ hne₁
  have h2 := adjMatrix_mulVec_zVec_extension ce hK₂ hne₂
  rw [chiVec_eq_zero_of_degree G hv, sub_zero] at h1 h2
  have hdiff : (G.adjMatrix ℚ - (ce.theta : ℚ) • (1 : Matrix V V ℚ)) *ᵥ
      (zVec G K₁ v - zVec G K₂ v) = 0 := by rw [mulVec_sub, h1, h2, sub_self]
  rwa [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hdiff

namespace Counterexample

/-- Fixed extension `A_w ∈ 𝒞_G(w) \ {G}` for each vertex `w` (used for high vertices). -/
noncomputable def altHigh (ce : Counterexample G H) (w : V) : SimpleGraph V :=
  Classical.choose (lemma3_2 ce (mem_deckClass_self G) w).2.2

theorem altHigh_mem (ce : Counterexample G H) (w : V) : ce.altHigh w ∈ cardExtensions G w :=
  (Classical.choose_spec (lemma3_2 ce (mem_deckClass_self G) w).2.2).1

theorem altHigh_ne (ce : Counterexample G H) (w : V) : ce.altHigh w ≠ G :=
  (Classical.choose_spec (lemma3_2 ce (mem_deckClass_self G) w).2.2).2

end Counterexample

/-- For low `v` with `K ∈ 𝒞_G(v) \ {G}` and high `w` with `K' ∈ 𝒞_G(w) \ {G}`,
`⟨z_K, z_{K'}⟩ = k₁ z_K(w) - k₀ z_{K'}(v)`. -/
theorem lemma4_1_a (ce : Counterexample G H) {v w : V} (hv : G.degree v = ce.d)
    (hw : G.degree w = ce.d + 1) {K K' : SimpleGraph V} [DecidableRel K.Adj]
    [DecidableRel K'.Adj] (hK : K ∈ cardExtensions G v) (hK' : K' ∈ cardExtensions G w)
    (hne : K ≠ G) (hne' : K' ≠ G) :
    zVec G K v ⬝ᵥ zVec G K' w =
      (ce.k1 : ℚ) * zVec G K v w - (ce.k0 : ℚ) * zVec G K' w v := by
  classical
  have eqK := adjMatrix_mulVec_zVec_extension ce hK hne
  have eqK' := adjMatrix_mulVec_zVec_extension ce hK' hne'
  rw [chiVec_eq_zero_of_degree G hv, sub_zero, ce.kappa_eq_k0 hv] at eqK
  rw [chiVec_eq_one_of_degree G hw, ce.kappa_eq_k1 hw] at eqK'
  rw [sub_mulVec, smul_mulVec, one_mulVec] at eqK eqK'
  have d1 := congrArg (dotProduct (zVec G K' w)) eqK
  have d2 := congrArg (dotProduct (zVec G K v)) eqK'
  have hsym : zVec G K' w ⬝ᵥ (G.adjMatrix ℚ *ᵥ zVec G K v) =
      zVec G K v ⬝ᵥ (G.adjMatrix ℚ *ᵥ zVec G K' w) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_adjMatrix, dotProduct_comm]
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul] at d1 d2
  have hr1 : zVec G K' w ⬝ᵥ ((ce.k0 : ℚ) • Pi.single v (1 : ℚ)) =
      (ce.k0 : ℚ) * zVec G K' w v := by simp [dotProduct, Pi.single_apply, mul_comm]
  have hr2 : zVec G K v ⬝ᵥ ((ce.k1 : ℚ) • Pi.single w (1 : ℚ)) =
      (ce.k1 : ℚ) * zVec G K v w := by simp [dotProduct, Pi.single_apply, mul_comm]
  rw [hr1, hsym, dotProduct_comm (zVec G K' w)] at d1; rw [hr2] at d2; linarith

/-- If `deg v = deg v'`, `K ∈ 𝒞_G(v) \ {G}`, and `K' ∈ 𝒞_G(v') \ {G}`, then `z_K(v') = z_{K'}(v)`.
In particular, for high `v, v'`, `v ∈ R₁(v') ↔ v' ∈ R₁(v)`. -/
theorem lemma4_1_b (ce : Counterexample G H) {v v' : V} (hdeg : G.degree v = G.degree v')
    {K K' : SimpleGraph V} [DecidableRel K.Adj] [DecidableRel K'.Adj]
    (hK : K ∈ cardExtensions G v) (hK' : K' ∈ cardExtensions G v')
    (hne : K ≠ G) (hne' : K' ≠ G) :
    zVec G K v v' = zVec G K' v' v := by
  classical
  have eqK := adjMatrix_mulVec_zVec_extension ce hK hne
  have eqK' := adjMatrix_mulVec_zVec_extension ce hK' hne'
  obtain ⟨_, _, _, hkap⟩ := ce.cardExtensions_bij_of_same_degree hdeg
  rw [show chiVec G ce.d v' = chiVec G ce.d v by simp [chiVec_apply, hdeg], hkap.symm] at eqK'
  rw [sub_mulVec, smul_mulVec, one_mulVec] at eqK eqK'
  have d1 := congrArg (dotProduct (zVec G K' v')) eqK
  have d2 := congrArg (dotProduct (zVec G K v)) eqK'
  have hsym : zVec G K' v' ⬝ᵥ (G.adjMatrix ℚ *ᵥ zVec G K v) =
      zVec G K v ⬝ᵥ (G.adjMatrix ℚ *ᵥ zVec G K' v') := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_adjMatrix, dotProduct_comm]
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul] at d1 d2
  have hr1 : zVec G K' v' ⬝ᵥ ((ce.kappa v : ℚ) • Pi.single v (1 : ℚ)) =
      (ce.kappa v : ℚ) * zVec G K' v' v := by simp [dotProduct, Pi.single_apply, mul_comm]
  have hr2 : zVec G K v ⬝ᵥ ((ce.kappa v : ℚ) • Pi.single v' (1 : ℚ)) =
      (ce.kappa v : ℚ) * zVec G K v v' := by simp [dotProduct, Pi.single_apply, mul_comm]
  rw [hr1, hsym, dotProduct_comm (zVec G K' v')] at d1; rw [hr2] at d2
  have hk_ne : (ce.kappa v : ℚ) ≠ 0 := by
    have := ce.kappa_pos v; exact_mod_cast (by omega : ce.kappa v ≠ 0)
  exact mul_left_cancel₀ hk_ne (by linarith)

theorem mem_lostNeighbors_altHigh_comm (ce : Counterexample G H) {v v' : V}
    (hv : G.degree v = ce.d + 1) (hv' : G.degree v' = ce.d + 1)
    [DecidableRel (ce.altHigh v).Adj] [DecidableRel (ce.altHigh v').Adj] :
    v ∈ lostNeighbors G (ce.altHigh v') v' ↔ v' ∈ lostNeighbors G (ce.altHigh v) v := by
  simp only [lostNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [lemma4_1_b ce (hv'.trans hv.symm) (ce.altHigh_mem v') (ce.altHigh_mem v)
    (ce.altHigh_ne v') (ce.altHigh_ne v)]

/-- Structure of `θ`-eigenvectors: if `A_G f = θ f`, then
(a) `f(x) = 0` for every low vertex `x`;
(b) `f` is constant on `S(K)` for every low `v` and `K ∈ 𝒞_G(v) \ {G}`;
(c) `f(x) = f(w)` for every high `w` and `x ∈ R₁(w)`. -/
theorem lemma4_2 (ce : Counterexample G H) (f : V → ℚ)
    (hf : (G.adjMatrix ℚ) *ᵥ f = (ce.theta : ℚ) • f) :
    (∀ x : V, G.degree x = ce.d → f x = 0) ∧
    (∀ (v : V) (K : SimpleGraph V) [DecidableRel K.Adj],
      G.degree v = ce.d → K ∈ cardExtensions G v → K ≠ G →
      ∀ x y : V, x ∈ lostNeighbors G K v → y ∈ lostNeighbors G K v → f x = f y) ∧
    (∀ (w : V) [DecidableRel (ce.altHigh w).Adj],
      G.degree w = ce.d + 1 → ∀ x ∈ lostNeighbors G (ce.altHigh w) w, f x = f w) := by
  classical
  have ha : ∀ x : V, G.degree x = ce.d → f x = 0 := fun x hx =>
    (lemma3_3 ce (mem_deckClass_self G) x f
      (by rwa [chiVec_eq_zero_of_degree G hx, sub_zero])).1
  have hb : ∀ (v : V) (K : SimpleGraph V) [DecidableRel K.Adj],
      G.degree v = ce.d → K ∈ cardExtensions G v → K ≠ G →
      ∀ x y : V, x ∈ lostNeighbors G K v → y ∈ lostNeighbors G K v → f x = f y := by
    intro v K _ hv hK hne x y hx hy
    let k := ce.k0; let C : ℚ := zVec G K v ⬝ᵥ f; let g : V → ℚ := f + (C / (k : ℚ)) • zVec K G v
    have hk_eq : kCount K G v = k := by
      have h1 := (lemma3_1_a ce (mem_deckClass_self G) hK.1
        (fun a b ha hb => (hK.2 a b ha hb).symm)).2.2.1
      rw [h1, ce.kCount_eq_kappa v (mem_cardExtensions_self G v) hK hne.symm, ce.kappa_eq_k0 hv]
    have hk_pos : (k : ℚ) ≠ 0 := by have := ce.k0_pos; exact_mod_cast (by omega : k ≠ 0)
    have hK_deg_v : K.degree v = ce.d := by
      have h1 := (lemma3_1_a ce (mem_deckClass_self G) hK.1
        (fun a b ha hb => (hK.2 a b ha hb).symm)).1
      exact h1.symm.trans hv
    have hKf : (K.adjMatrix ℚ) *ᵥ f = (ce.theta : ℚ) • f - C • Pi.single v (1 : ℚ) := by
      ext u; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      by_cases huv : u = v
      · subst huv; rw [Pi.single_eq_same, mul_one]
        have hdiff : ((G.adjMatrix ℚ) *ᵥ f) u - ((K.adjMatrix ℚ) *ᵥ f) u = C := by
          simp only [C, dotProduct, mulVec, zVec_apply, adjMatrix_apply, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun w _ => ?_
          by_cases h1 : G.Adj u w <;> by_cases h2 : K.Adj u w <;> simp [h1, h2]
        have hgu := congrFun hf u; simp only [Pi.smul_apply, smul_eq_mul, ha u hv, mul_zero] at hgu
        rw [ha u hv, mul_zero]; linarith
      · rw [Pi.single_eq_of_ne huv, mul_zero, sub_zero]
        have hsame : ((K.adjMatrix ℚ) *ᵥ f) u = ((G.adjMatrix ℚ) *ᵥ f) u := by
          simp only [mulVec, dotProduct, adjMatrix_apply]
          refine Finset.sum_congr rfl fun w _ => ?_
          by_cases hwv : w = v
          · subst hwv; simp [ha w hv]
          · have hadj := hK.2 u w huv hwv
            by_cases h : G.Adj u w
            · simp [h, hadj.mpr h]
            · simp [h, show ¬ K.Adj u w from fun hc => h (hadj.mp hc)]
        rw [hsame]; exact congrFun hf u
    have hKz' := lemma3_1_c ce hK.1 (mem_deckClass_self G) hK.2
    rw [chiVec_eq_zero_of_degree K hK_deg_v, sub_zero, hk_eq, sub_mulVec, smul_mulVec, one_mulVec,
      sub_eq_iff_eq_add] at hKz'
    have hgeig : (K.adjMatrix ℚ) *ᵥ g = ((ce.theta : ℚ) - chiVec K ce.d v) • g := by
      rw [chiVec_eq_zero_of_degree K hK_deg_v, sub_zero]
      simp only [g, mulVec_add, mulVec_smul, hKf, hKz', smul_add, smul_smul]
      ext u; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hk_pos]; ring
    have hg_vanish := (lemma3_3 ce hK.1 v g hgeig).2
    have hval : ∀ w : V, w ∈ lostNeighbors G K v → f w = C / (k : ℚ) := by
      intro w hw; simp only [mem_lostNeighbors] at hw
      have hdw_G : G.degree w = ce.d + 1 :=
        (lemma3_1_b ce (mem_deckClass_self G) hK.1
          (fun a b ha hb => (hK.2 a b ha hb).symm) w).1 ((zVec_eq_one_iff G K v w).mpr hw)
      have hdw_K : K.degree w = ce.d := by
        have hsub := degree_sub_degree_eq_zVec (fun a b ha hb => (hK.2 a b ha hb).symm)
          ((lemma3_1_a ce (mem_deckClass_self G) hK.1
            (fun a b ha hb => (hK.2 a b ha hb).symm)).1) w
        rw [(zVec_eq_one_iff G K v w).mpr hw, hdw_G] at hsub
        exact_mod_cast (by push_cast at hsub ⊢; linarith : (K.degree w : ℚ) = (ce.d : ℚ))
      have hchi_eq : chiVec K ce.d w = chiVec K ce.d v := by
        rw [chiVec_eq_zero_of_degree K hdw_K, chiVec_eq_zero_of_degree K hK_deg_v]
      have hgw := hg_vanish w hchi_eq
      have hzw : zVec K G v w = -1 := (zVec_eq_neg_one_iff K G v w).mpr ⟨hw.2, hw.1⟩
      simp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hzw] at hgw; linarith
    exact (hval x hx).trans (hval y hy).symm
  refine ⟨ha, hb, fun w instW hw x hx => ?_⟩
  have hsum_w : ∀ u : V, G.degree u = ce.d + 1 →
      (ce.k1 : ℚ) * f u = ∑ y ∈ lostNeighbors G (ce.altHigh u) u, f y := by
    intro u hu
    have hdot := congrArg (dotProduct f)
      (adjMatrix_mulVec_zVec_extension ce (ce.altHigh_mem u) (ce.altHigh_ne u))
    rw [chiVec_eq_one_of_degree G hu, ce.kappa_eq_k1 hu, sub_mulVec, smul_mulVec, one_mulVec]
      at hdot
    have hlhs : f ⬝ᵥ (G.adjMatrix ℚ *ᵥ zVec G (ce.altHigh u) u -
        ((ce.theta : ℚ) - 1) • zVec G (ce.altHigh u) u) = f ⬝ᵥ zVec G (ce.altHigh u) u := by
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_mulVec,
        ← mulVec_transpose, transpose_adjMatrix, hf, smul_dotProduct, smul_eq_mul]; ring
    have hrhs : f ⬝ᵥ ((ce.k1 : ℚ) • Pi.single u (1 : ℚ)) = (ce.k1 : ℚ) * f u := by
      simp [dotProduct, Pi.single_apply, mul_comm]
    rw [hlhs, hrhs] at hdot
    have hsum_eq : f ⬝ᵥ zVec G (ce.altHigh u) u = ∑ y ∈ lostNeighbors G (ce.altHigh u) u, f y := by
      rw [dotProduct, lostNeighbors, Finset.sum_filter]; refine Finset.sum_congr rfl fun y _ => ?_
      rcases zVec_values G (ce.altHigh u) u y with hz | hz | hz
      · simp only [hz, mul_one, ↓reduceIte]
      · simp only [hz, mul_zero]; norm_num
      · have hyL := (lemma3_1_b ce (mem_deckClass_self G) (ce.altHigh_mem u).1
          (fun a b ha hb => ((ce.altHigh_mem u).2 a b ha hb).symm) y).2 hz
        simp [ha y hyL]
    rw [← hsum_eq, hdot]
  have hsq_zero : ∑ u ∈ ce.highFinset, ∑ y ∈ lostNeighbors G (ce.altHigh u) u,
      (f y - f u) ^ 2 = 0 := by
    have hexp : ∑ u ∈ ce.highFinset, ∑ y ∈ lostNeighbors G (ce.altHigh u) u, (f y - f u) ^ 2 =
        (∑ u ∈ ce.highFinset, ∑ y ∈ lostNeighbors G (ce.altHigh u) u, f y ^ 2) -
        2 * (∑ u ∈ ce.highFinset, ∑ y ∈ lostNeighbors G (ce.altHigh u) u, f y * f u) +
        (∑ u ∈ ce.highFinset, ∑ y ∈ lostNeighbors G (ce.altHigh u) u, f u ^ 2) := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; congr 1
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun y _ => by ring
    have hterm1 : ∑ u ∈ ce.highFinset, ∑ y ∈ lostNeighbors G (ce.altHigh u) u, f y ^ 2 =
        (ce.k1 : ℚ) * ∑ u ∈ ce.highFinset, f u ^ 2 := by
      have hrewrite :
          ∑ u ∈ ce.highFinset, ∑ y ∈ lostNeighbors G (ce.altHigh u) u, f y ^ 2 =
          ∑ u ∈ ce.highFinset, ∑ y ∈ ce.highFinset,
            if y ∈ lostNeighbors G (ce.altHigh u) u then f y ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_filter]; congr 1; ext y; rw [Finset.mem_filter, mem_highFinset ce]
        exact ⟨fun hy => ⟨(mem_highFinset ce y).mp (Finset.mem_inter.mp
          (lostNeighbors_subset ce (ce.altHigh_mem u) hy)).2, hy⟩, fun h => h.2⟩
      rw [hrewrite, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy_deg := (mem_highFinset ce y).mp hy
      have hcomm : (∑ u ∈ ce.highFinset,
            if y ∈ lostNeighbors G (ce.altHigh u) u then f y ^ 2 else 0) =
          ∑ u ∈ lostNeighbors G (ce.altHigh y) y, f y ^ 2 := by
        rw [← Finset.sum_filter]; congr 1; ext u; rw [Finset.mem_filter, mem_highFinset ce]
        refine ⟨fun ⟨hu, hyu⟩ => (mem_lostNeighbors_altHigh_comm ce hy_deg hu).mp hyu,
          fun huy => ?_⟩
        have hu_deg := (mem_highFinset ce u).mp (Finset.mem_inter.mp
          (lostNeighbors_subset ce (ce.altHigh_mem y) huy)).2
        exact ⟨hu_deg, (mem_lostNeighbors_altHigh_comm ce hy_deg hu_deg).mpr huy⟩
      rw [hcomm, Finset.sum_const, nsmul_eq_mul,
        lostNeighbors_card ce (ce.altHigh_mem y) (ce.altHigh_ne y), ce.kappa_eq_k1 hy_deg]
    have hterm2 : ∑ u ∈ ce.highFinset, ∑ y ∈ lostNeighbors G (ce.altHigh u) u, f y * f u =
        (ce.k1 : ℚ) * ∑ u ∈ ce.highFinset, f u ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u hu => ?_
      rw [← Finset.sum_mul, ← hsum_w u ((mem_highFinset ce u).mp hu)]; ring
    have hterm3 : ∑ u ∈ ce.highFinset, ∑ y ∈ lostNeighbors G (ce.altHigh u) u, f u ^ 2 =
        (ce.k1 : ℚ) * ∑ u ∈ ce.highFinset, f u ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.sum_const, nsmul_eq_mul,
        lostNeighbors_card ce (ce.altHigh_mem u) (ce.altHigh_ne u),
        ce.kappa_eq_k1 ((mem_highFinset ce u).mp hu)]
    rw [hexp, hterm1, hterm2, hterm3]; ring
  have hinner := (Finset.sum_eq_zero_iff_of_nonneg
    (fun u _ => Finset.sum_nonneg fun y _ => sq_nonneg (f y - f u))).mp
    hsq_zero w ((mem_highFinset ce w).mpr hw)
  have hx' : x ∈ @lostNeighbors V _ G (ce.altHigh w) _ (Classical.decRel _) w := by
    rw [mem_lostNeighbors]; exact (@mem_lostNeighbors V _ G (ce.altHigh w) _ instW w x).mp hx
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    fun y _ => sq_nonneg (f y - f w)).mp hinner x hx'))

/-- For a low vertex `v` and `K₁, K₂ ∈ 𝒞_G(v) \ {G}`, if `S(K₁) ∩ S(K₂) ≠ ∅`, then `K₁ = K₂`. -/
theorem lemma4_3 [DecidableEq V] (ce : Counterexample G H) {v : V} (hv : G.degree v = ce.d)
    {K₁ K₂ : SimpleGraph V} [DecidableRel K₁.Adj] [DecidableRel K₂.Adj]
    (hK₁ : K₁ ∈ cardExtensions G v) (hK₂ : K₂ ∈ cardExtensions G v)
    (hne₁ : K₁ ≠ G) (hne₂ : K₂ ≠ G)
    (hinter : (lostNeighbors G K₁ v ∩ lostNeighbors G K₂ v).Nonempty) :
    K₁ = K₂ := by
  classical
  let f : V → ℚ := zVec G K₁ v - zVec G K₂ v
  obtain ⟨hfa, hfb, _⟩ := lemma4_2 ce f (adjMatrix_mulVec_zVec_sub ce hv hK₁ hK₂ hne₁ hne₂)
  obtain ⟨x₀, hx₀⟩ := hinter; rw [Finset.mem_inter] at hx₀
  have hx₀_deg : G.degree x₀ = ce.d + 1 :=
    (mem_highFinset ce x₀).mp (Finset.mem_inter.mp (lostNeighbors_subset ce hK₁ hx₀.1)).2
  have hfx0 : f x₀ = 0 := by
    simp only [f, Pi.sub_apply, zVec_high_eq_ite ce hK₁ hx₀_deg,
      zVec_high_eq_ite ce hK₂ hx₀_deg, hx₀.1, hx₀.2, ↓reduceIte, sub_self]
  have hsub12 : lostNeighbors G K₁ v ⊆ lostNeighbors G K₂ v := by
    intro x hx
    have hfx : f x = 0 := (hfb v K₁ hv hK₁ hne₁ x x₀ hx hx₀.1).trans hfx0
    have hx_deg := (mem_highFinset ce x).mp (Finset.mem_inter.mp (lostNeighbors_subset ce hK₁ hx)).2
    simp only [f, Pi.sub_apply, zVec_high_eq_ite ce hK₁ hx_deg,
      zVec_high_eq_ite ce hK₂ hx_deg, hx, ↓reduceIte] at hfx
    by_contra hnot; simp [hnot] at hfx
  have hsub21 : lostNeighbors G K₂ v ⊆ lostNeighbors G K₁ v := by
    intro x hx
    have hfx : f x = 0 := (hfb v K₂ hv hK₂ hne₂ x x₀ hx hx₀.2).trans hfx0
    have hx_deg := (mem_highFinset ce x).mp (Finset.mem_inter.mp (lostNeighbors_subset ce hK₂ hx)).2
    simp only [f, Pi.sub_apply, zVec_high_eq_ite ce hK₁ hx_deg,
      zVec_high_eq_ite ce hK₂ hx_deg, hx, ↓reduceIte] at hfx
    by_contra hnot; simp [hnot] at hfx
  have hS_eq : lostNeighbors G K₁ v = lostNeighbors G K₂ v := Finset.Subset.antisymm hsub12 hsub21
  have hf_zero : f = 0 := by
    ext x; rcases ce.degree_dichotomy x with hx | hx
    · simp only [Pi.zero_apply]; exact hfa x hx
    · simp only [f, Pi.sub_apply, Pi.zero_apply, zVec_high_eq_ite ce hK₁ hx,
        zVec_high_eq_ite ce hK₂ hx, hS_eq, sub_self]
  have hz12 : zVec K₁ K₂ v = 0 := by
    ext x; have hx := congrFun (sub_eq_zero.mp hf_zero) x
    simp only [Pi.zero_apply, zVec_apply] at hx ⊢; linarith
  exact eq_of_coincide_of_zVec_eq_zero
    (fun x y hx hy => (hK₁.2 x y hx hy).trans (hK₂.2 x y hx hy).symm) hz12

private lemma exists_unique_alt_low (ce : Counterexample G H) {v : V} (hv : G.degree v = ce.d) :
    ∃! K : SimpleGraph V, K ∈ cardExtensions G v ∧ K ≠ G := by
  classical
  obtain ⟨_, _, K₀, hK₀, hne₀⟩ := lemma3_2 ce (mem_deckClass_self G) v
  refine ⟨K₀, ⟨hK₀, hne₀⟩, ?_⟩
  rintro K₁ ⟨hK₁, hne₁⟩; by_contra hne
  have hcard1 : (lostNeighbors G K₁ v).card = ce.k0 := by
    rw [lostNeighbors_card ce hK₁ hne₁, ce.kappa_eq_k0 hv]
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [hcard1]; exact ce.k0_pos)
  have hw_deg := (mem_highFinset ce w).mp (Finset.mem_inter.mp (lostNeighbors_subset ce hK₁ hw)).2
  have hstep1 : ce.k1 ≤ ce.k0 - 1 := by
    let f : V → ℚ := zVec G K₁ v - zVec G K₀ v
    have hfc := (lemma4_2 ce f (adjMatrix_mulVec_zVec_sub ce hv hK₁ hK₀ hne₁ hne₀)).2.2
    have hdisj : Disjoint (lostNeighbors G K₁ v) (lostNeighbors G K₀ v) := by
      rw [Finset.disjoint_iff_inter_eq_empty]; by_contra hne_empty
      exact hne (lemma4_3 ce hv hK₁ hK₀ hne₁ hne₀ (Finset.nonempty_iff_ne_empty.mpr hne_empty))
    have hfw : f w = 1 := by
      simp only [f, Pi.sub_apply, zVec_high_eq_ite ce hK₁ hw_deg, zVec_high_eq_ite ce hK₀ hw_deg,
        hw, Finset.disjoint_left.mp hdisj hw, ↓reduceIte, sub_zero]
    have hR1_sub : lostNeighbors G (ce.altHigh w) w ⊆ (lostNeighbors G K₁ v).erase w := by
      intro x hx
      have hx_deg := (mem_highFinset ce x).mp
        (Finset.mem_inter.mp (lostNeighbors_subset ce (ce.altHigh_mem w) hx)).2
      have hfx : f x = 1 := (hfc w hw_deg x hx).trans hfw
      simp only [f, Pi.sub_apply, zVec_high_eq_ite ce hK₁ hx_deg,
        zVec_high_eq_ite ce hK₀ hx_deg] at hfx
      have hx1 : x ∈ lostNeighbors G K₁ v := by
        by_contra hnot
        by_cases hx2 : x ∈ lostNeighbors G K₀ v
        · simp [hnot, hx2] at hfx; norm_num at hfx
        · simp [hnot, hx2] at hfx
      exact Finset.mem_erase.mpr ⟨fun heq => by subst heq; simp [mem_lostNeighbors] at hx, hx1⟩
    have hle := Finset.card_le_card hR1_sub
    rw [lostNeighbors_card ce (ce.altHigh_mem w) (ce.altHigh_ne w), ce.kappa_eq_k1 hw_deg,
      Finset.card_erase_of_mem hw, hcard1] at hle; exact hle
  have hstep2 : ce.k0 ≤ ce.k1 - 1 := by
    have hS1_card : (gainedNeighbors G (ce.altHigh w) w).card = ce.k1 := by
      rw [gainedNeighbors_card ce (ce.altHigh_mem w) (ce.altHigh_ne w), ce.kappa_eq_k1 hw_deg]
    obtain ⟨v', hv'⟩ := Finset.card_pos.mp (by rw [hS1_card]; exact ce.k1_pos)
    have hv'_sub := Finset.mem_sdiff.mp (gainedNeighbors_subset ce (ce.altHigh_mem w) hv')
    have hv'_deg : G.degree v' = ce.d := (mem_lowFinset ce v').mp hv'_sub.1
    have hwv'_nadj : ¬ G.Adj w v' := fun hadj => hv'_sub.2 (by simp [Finset.mem_insert, hadj])
    obtain ⟨π, _, hπ_iff, _⟩ := ce.cardExtensions_bij_of_same_degree (hv.trans hv'_deg.symm)
    let Gπ := graphMap π G; let K₁π := graphMap π K₁; let K₀π := graphMap π K₀
    have hGπ := (hπ_iff G).mp (mem_cardExtensions_self G v)
    have hK₁π := (hπ_iff K₁).mp hK₁; have hK₀π := (hπ_iff K₀).mp hK₀
    have hne_01 : K₁π ≠ K₀π := fun h => hne (graphMap_injective π h)
    have hne_1G : K₁π ≠ Gπ := fun h => hne₁ (graphMap_injective π h)
    have hne_0G : K₀π ≠ Gπ := fun h => hne₀ (graphMap_injective π h)
    have hexists_pair : ∃ M₁ M₂ : SimpleGraph V, M₁ ∈ cardExtensions G v' ∧
        M₂ ∈ cardExtensions G v' ∧ M₁ ≠ G ∧ M₂ ≠ G ∧ M₁ ≠ M₂ := by
      by_cases h1 : K₁π = G
      · exact ⟨Gπ, K₀π, hGπ, hK₀π, fun h => hne_1G (h1.trans h.symm),
          fun h => hne_01 (h1.trans h.symm), fun h => hne_0G h.symm⟩
      · by_cases h0 : K₀π = G
        · exact ⟨Gπ, K₁π, hGπ, hK₁π, fun h => hne_0G (h0.trans h.symm), h1,
            fun h => hne_1G h.symm⟩
        · exact ⟨K₁π, K₀π, hK₁π, hK₀π, h1, h0, hne_01⟩
    obtain ⟨M₁, M₂, hM₁, hM₂, hM₁_ne, hM₂_ne, hM_ne⟩ := hexists_pair
    have hzM1_w : zVec G M₁ v' w = 0 := by
      rcases zVec_values G M₁ v' w with h | h | h
      · exact False.elim (hwv'_nadj ((zVec_eq_one_iff G M₁ v' w).mp h).1.symm)
      · exact h
      · have := (lemma3_1_b ce (mem_deckClass_self G) hM₁.1
          (fun a b ha hb => (hM₁.2 a b ha hb).symm) w).2 h; omega
    have hR1_disj : Disjoint (lostNeighbors G (ce.altHigh w) w) (lostNeighbors G M₁ v') := by
      rw [Finset.disjoint_left]; intro x hxR hxM1
      have hx_not_M2 : x ∉ lostNeighbors G M₂ v' := fun hxM2 =>
        hM_ne (lemma4_3 ce hv'_deg hM₁ hM₂ hM₁_ne hM₂_ne
          ⟨x, Finset.mem_inter.mpr ⟨hxM1, hxM2⟩⟩)
      let f' : V → ℚ := zVec G M₁ v' - zVec G M₂ v'
      have hf'c := (lemma4_2 ce f' (adjMatrix_mulVec_zVec_sub ce hv'_deg hM₁ hM₂ hM₁_ne hM₂_ne)).2.2
      have hfx : f' x = 1 := by
        have hx1 := (zVec_eq_one_iff G M₁ v' x).mpr ((mem_lostNeighbors G M₁ v' x).mp hxM1)
        have hx2 : zVec G M₂ v' x = 0 := by
          have hx_deg := (mem_highFinset ce x).mp
            (Finset.mem_inter.mp (lostNeighbors_subset ce hM₁ hxM1)).2
          rcases zVec_values G M₂ v' x with h | h | h
          · exact False.elim (hx_not_M2
              ((mem_lostNeighbors G M₂ v' x).mpr ((zVec_eq_one_iff _ _ _ _).mp h)))
          · exact h
          · have := (lemma3_1_b ce (mem_deckClass_self G) hM₂.1
              (fun a b ha hb => (hM₂.2 a b ha hb).symm) x).2 h; omega
        simp only [f', Pi.sub_apply, hx1, hx2, sub_zero]
      have hfw : f' w = 1 := (hf'c w hw_deg x hxR).symm.trans hfx
      have hcontra : f' w = - zVec G M₂ v' w := by simp only [f', Pi.sub_apply, hzM1_w, zero_sub]
      rw [hfw] at hcontra
      rcases zVec_values G M₂ v' w with h | h | h
      · exact hwv'_nadj ((zVec_eq_one_iff G M₂ v' w).mp h).1.symm
      · rw [h] at hcontra; norm_num at hcontra
      · have := (lemma3_1_b ce (mem_deckClass_self G) hM₂.1
          (fun a b ha hb => (hM₂.2 a b ha hb).symm) w).2 h; omega
    have hdot_eq : zVec G M₁ v' ⬝ᵥ zVec G (ce.altHigh w) w = ce.k0 := by
      have h41 := lemma4_1_a ce hv'_deg hw_deg hM₁ (ce.altHigh_mem w) hM₁_ne (ce.altHigh_ne w)
      have hzw_v' := (zVec_eq_neg_one_iff G (ce.altHigh w) w v').mpr
        ((mem_gainedNeighbors G (ce.altHigh w) w v').mp hv')
      rw [hzM1_w, hzw_v'] at h41; rw [h41]; ring
    have hterm : ∀ x : V, zVec G M₁ v' x * zVec G (ce.altHigh w) w x ≤
        if x ∈ (gainedNeighbors G (ce.altHigh w) w).erase v' then (1 : ℚ) else 0 := by
      intro x; rcases ce.degree_dichotomy x with hx_deg | hx_deg
      · have hz_le0 : ∀ (K : SimpleGraph V) [DecidableRel K.Adj] {u : V},
            K ∈ cardExtensions G u → zVec G K u x = 0 ∨ zVec G K u x = -1 := by
          intro K _ u hK; rcases zVec_values G K u x with h | h | h
          · have := (lemma3_1_b ce (mem_deckClass_self G) hK.1
              (fun a b ha hb => (hK.2 a b ha hb).symm) x).1 h; omega
          · exact Or.inl h
          · exact Or.inr h
        by_cases hxv' : x = v'
        · subst hxv'; simp only [zVec_apply_self, zero_mul, Finset.mem_erase, ne_eq,
            not_true_eq_false, false_and, ↓reduceIte, le_refl]
        · by_cases hxS : x ∈ gainedNeighbors G (ce.altHigh w) w
          · have hxmem := Finset.mem_erase.mpr ⟨hxv', hxS⟩; simp only [hxmem, ↓reduceIte]
            rcases hz_le0 M₁ hM₁ with h1 | h1 <;>
              rcases hz_le0 (ce.altHigh w) (ce.altHigh_mem w) with h2 | h2 <;>
              rw [h1, h2] <;> norm_num
          · have hxnot : x ∉ (gainedNeighbors G (ce.altHigh w) w).erase v' :=
              fun h => hxS (Finset.mem_of_mem_erase h)
            simp only [hxnot, ↓reduceIte]
            have hz2_0 : zVec G (ce.altHigh w) w x = 0 := by
              rcases hz_le0 (ce.altHigh w) (ce.altHigh_mem w) with h | h
              · exact h
              · exact False.elim (hxS ((mem_gainedNeighbors _ _ _ _).mpr
                  ((zVec_eq_neg_one_iff _ _ _ _).mp h)))
            rw [hz2_0, mul_zero]
      · have hz_ge0 : ∀ (K : SimpleGraph V) [DecidableRel K.Adj] {u : V},
            K ∈ cardExtensions G u → zVec G K u x = 0 ∨ zVec G K u x = 1 := by
          intro K _ u hK; rcases zVec_values G K u x with h | h | h
          · exact Or.inr h
          · exact Or.inl h
          · have := (lemma3_1_b ce (mem_deckClass_self G) hK.1
              (fun a b ha hb => (hK.2 a b ha hb).symm) x).2 h; omega
        have hprod0 : zVec G M₁ v' x * zVec G (ce.altHigh w) w x = 0 := by
          rcases hz_ge0 M₁ hM₁ with h1 | h1
          · rw [h1, zero_mul]
          · rcases hz_ge0 (ce.altHigh w) (ce.altHigh_mem w) with h2 | h2
            · rw [h2, mul_zero]
            · exact False.elim (Finset.disjoint_left.mp hR1_disj
                ((mem_lostNeighbors _ _ _ _).mpr ((zVec_eq_one_iff _ _ _ _).mp h2))
                ((mem_lostNeighbors _ _ _ _).mpr ((zVec_eq_one_iff _ _ _ _).mp h1)))
        have hxnot : x ∉ (gainedNeighbors G (ce.altHigh w) w).erase v' := fun hmem => by
          have := (mem_lowFinset ce x).mp (Finset.mem_sdiff.mp (gainedNeighbors_subset ce
            (ce.altHigh_mem w) (Finset.mem_of_mem_erase hmem))).1
          omega
        simp only [hprod0, hxnot, ↓reduceIte, le_refl]
    have hdot_le : zVec G M₁ v' ⬝ᵥ zVec G (ce.altHigh w) w ≤ (ce.k1 : ℚ) - 1 := by
      have hcard_er : (((gainedNeighbors G (ce.altHigh w) w).erase v').card : ℚ) =
          (ce.k1 : ℚ) - 1 := by
        rw [Finset.card_erase_of_mem hv', hS1_card, Nat.cast_sub ce.k1_pos, Nat.cast_one]
      calc zVec G M₁ v' ⬝ᵥ zVec G (ce.altHigh w) w
          ≤ ∑ x : V, if x ∈ (gainedNeighbors G (ce.altHigh w) w).erase v' then (1 : ℚ) else 0 :=
            Finset.sum_le_sum fun x _ => hterm x
        _ = ∑ x ∈ (gainedNeighbors G (ce.altHigh w) w).erase v', (1 : ℚ) := by
            rw [← Finset.sum_filter]; congr 1; ext x; simp
        _ = (ce.k1 : ℚ) - 1 := by simp [hcard_er]
    have hk_rat : (ce.k0 : ℚ) ≤ ((ce.k1 - 1 : ℕ) : ℚ) := by
      rw [Nat.cast_sub ce.k1_pos, Nat.cast_one]; linarith
    exact_mod_cast hk_rat
  have hk0 := ce.k0_pos; have hk1 := ce.k1_pos; omega

/-- Every vertex-deleted card `G - v` has a unique extension `K ∈ 𝒞_G(v)` other than `G`. -/
theorem exists_unique_alt_extension (ce : Counterexample G H) (v : V) :
    ∃! K : SimpleGraph V, K ∈ cardExtensions G v ∧ K ≠ G := by
  classical
  rcases ce.degree_dichotomy v with hv | hv
  · exact exists_unique_alt_low ce hv
  · have hv' : Gᶜ.degree v = ce.compl.d := by
      have hd := ce.d_add_one_lt_card; rw [degree_compl, Counterexample.compl_d]; omega
    obtain ⟨K', ⟨hK', hne'⟩, huniq'⟩ := exists_unique_alt_low ce.compl hv'
    refine ⟨K'ᶜ, ⟨by simpa [compl_compl] using compl_mem_cardExtensions hK',
      fun h => hne' (by simpa [compl_compl] using congrArg Compl.compl h)⟩, ?_⟩
    rintro K ⟨hK, hne⟩
    have hc := huniq' Kᶜ ⟨compl_mem_cardExtensions hK,
      fun h => hne (by simpa [compl_compl] using congrArg Compl.compl h)⟩
    simpa [compl_compl] using congrArg Compl.compl hc

namespace Counterexample

/-- The unique graph `alt(u) ∈ 𝒞_G(u) \ {G}` extending the card `G - u`. -/
noncomputable def alt (ce : Counterexample G H) (u : V) : SimpleGraph V :=
  Classical.choose (exists_unique_alt_extension ce u).exists

/-- Scoped decidability for `(ce.alt u).Adj`. -/
noncomputable scoped instance instDecidableRelAltAdj (ce : Counterexample G H) (u : V) :
    DecidableRel (ce.alt u).Adj := Classical.decRel _

theorem alt_mem (ce : Counterexample G H) (u : V) : ce.alt u ∈ cardExtensions G u :=
  (Classical.choose_spec (exists_unique_alt_extension ce u).exists).1

theorem alt_ne (ce : Counterexample G H) (u : V) : ce.alt u ≠ G :=
  (Classical.choose_spec (exists_unique_alt_extension ce u).exists).2

theorem eq_alt_of_mem_of_ne (ce : Counterexample G H) {u : V} {K : SimpleGraph V}
    (hK : K ∈ cardExtensions G u) (hne : K ≠ G) : K = ce.alt u :=
  (exists_unique_alt_extension ce u).unique ⟨hK, hne⟩ ⟨ce.alt_mem u, ce.alt_ne u⟩

/-- The extension set `𝒞_G(u)` consists of precisely `{G, ce.alt u}`. -/
theorem cardExtensions_eq_pair (ce : Counterexample G H) (u : V) :
    cardExtensions G u = {G, ce.alt u} := by
  ext K; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hK => ?_, ?_⟩
  · by_cases h : K = G
    · exact Or.inl h
    · exact Or.inr (ce.eq_alt_of_mem_of_ne hK h)
  · rintro (h | h)
    · rw [h]; exact mem_cardExtensions_self G u
    · rw [h]; exact ce.alt_mem u

/-- The alternative extension `ce.alt u` is isomorphic to `H`. -/
theorem alt_iso_H (ce : Counterexample G H) (u : V) : Nonempty (ce.alt u ≃g H) := by
  obtain ⟨_, ⟨K_H, hKH, hisoH⟩, _⟩ := lemma3_2 ce (mem_deckClass_self G) u
  have hne : K_H ≠ G := by rintro rfl; exact ce.not_iso.elim hisoH.some
  rwa [← ce.eq_alt_of_mem_of_ne hKH hne]

/-- Any two vertices of the same degree in `G` are mapped to one another by an automorphism of
`G`. -/
theorem exists_aut_of_same_degree (ce : Counterexample G H) {u u' : V}
    (hdeg : G.degree u = G.degree u') : ∃ π : G ≃g G, π u = u' := by
  classical
  obtain ⟨π₀, hπ₀, hiff, _⟩ := ce.cardExtensions_bij_of_same_degree hdeg
  have hmem := (hiff G).mp (mem_cardExtensions_self G u)
  rw [ce.cardExtensions_eq_pair u'] at hmem
  have hG_eq : graphMap π₀ G = G := by
    rcases hmem with h | h
    · exact h
    · exfalso; obtain ⟨eH⟩ := ce.alt_iso_H u'; have eG := (graphMap_iso π₀ G).symm
      rw [h] at eG; exact ce.not_iso.elim (eG.symm.trans eH)
  exact ⟨{ toEquiv := π₀
           map_rel_iff' := fun {a b} => by rw [← graphMap_adj_apply π₀ G a b, hG_eq] }, hπ₀⟩

/-- `Aut(G)` acts transitively on the low vertices `L`. -/
theorem aut_transitive_low (ce : Counterexample G H) {v v' : V}
    (hv : G.degree v = ce.d) (hv' : G.degree v' = ce.d) : ∃ π : G ≃g G, π v = v' :=
  ce.exists_aut_of_same_degree (hv.trans hv'.symm)

/-- `Aut(G)` acts transitively on the high vertices `U`. -/
theorem aut_transitive_high (ce : Counterexample G H) {w w' : V}
    (hw : G.degree w = ce.d + 1) (hw' : G.degree w' = ce.d + 1) : ∃ π : G ≃g G, π w = w' :=
  ce.exists_aut_of_same_degree (hw.trans hw'.symm)

/-- Automorphisms of `G` intertwine the alternative extension map:
`alt(π u) = graphMap π (alt u)`. -/
theorem alt_conj_iso (ce : Counterexample G H) (π : G ≃g G) (u : V) :
    ce.alt (π u) = graphMap π.toEquiv (ce.alt u) := by
  have hG_eq : graphMap π.toEquiv G = G := by
    ext a b; simp only [graphMap_adj]
    calc G.Adj (π.toEquiv.symm a) (π.toEquiv.symm b)
        ↔ G.Adj (π (π.toEquiv.symm a)) (π (π.toEquiv.symm b)) := π.map_rel_iff.symm
      _ ↔ G.Adj a b := by
          change G.Adj (π.toEquiv (π.toEquiv.symm a)) (π.toEquiv (π.toEquiv.symm b)) ↔ G.Adj a b
          simp only [Equiv.apply_symm_apply]
  have hmem : graphMap π.toEquiv (ce.alt u) ∈ cardExtensions G (π u) := by
    refine ⟨SameDeck.trans (ce.alt_mem u).1 (SameDeck.of_iso (graphMap_iso π.toEquiv (ce.alt u))),
      fun a b ha hb => ?_⟩
    have ha' : π.toEquiv.symm a ≠ u := fun h => ha ((Equiv.symm_apply_eq π.toEquiv).mp h)
    have hb' : π.toEquiv.symm b ≠ u := fun h => hb ((Equiv.symm_apply_eq π.toEquiv).mp h)
    calc (graphMap π.toEquiv (ce.alt u)).Adj a b
        ↔ (ce.alt u).Adj (π.toEquiv.symm a) (π.toEquiv.symm b) := graphMap_adj _ _ _ _
      _ ↔ G.Adj (π.toEquiv.symm a) (π.toEquiv.symm b) := (ce.alt_mem u).2 _ _ ha' hb'
      _ ↔ (graphMap π.toEquiv G).Adj a b := (graphMap_adj _ _ _ _).symm
      _ ↔ G.Adj a b := by rw [hG_eq]
  have hne : graphMap π.toEquiv (ce.alt u) ≠ G := fun h =>
    ce.alt_ne u (graphMap_injective π.toEquiv (h.trans hG_eq.symm))
  exact (ce.eq_alt_of_mem_of_ne hmem hne).symm

/-- For any automorphism `π` of `G`, `z_{π u}(π x) = z_u(x)`. -/
theorem zVec_alt_map (ce : Counterexample G H) (π : G ≃g G) (u x : V) :
    zVec G (ce.alt (π u)) (π u) (π x) = zVec G (ce.alt u) u x := by
  classical
  have h1 : G.Adj (π u) (π x) ↔ G.Adj u x := π.map_rel_iff
  have h2 : (ce.alt (π u)).Adj (π u) (π x) ↔ (ce.alt u).Adj u x := by
    rw [ce.alt_conj_iso π u]; exact graphMap_adj_apply π.toEquiv (ce.alt u) u x
  simp only [zVec_apply, h1, h2]

end Counterexample

end Section4

end Papers.arxiv_2611_13728

end
