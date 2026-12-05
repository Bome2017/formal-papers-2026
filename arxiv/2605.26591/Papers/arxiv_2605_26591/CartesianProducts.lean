module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay D'Silva, Alessandra Palmigiano,
   Apostolos Tzimoulis, Caterina Urban, "A proof-theoretic approach to abstract interpretation",
   arXiv:2605.26591 (v1), https://arxiv.org/abs/2605.26591. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Lattice.Order
public import Mathlib.Data.Set.Prod
public import Mathlib.Order.GaloisConnection.Defs
public import Mathlib.Order.Hom.Basic

/-!
# Cartesian Products and Non-Cartesian Abstractions

This module formalizes Sections 3 and 5 of *A proof-theoretic approach to abstract interpretation*
(`arXiv:2605.26591v1`). It establishes the Galois connection between the rectangular hull and the
Cartesian rectangle embedding `ι`, preservation of arbitrary meets, empty-factor collapse,
factorization of Cartesian abstractions `𝔸 ≅ ∏_{k} 𝔸_k` with `γ = ι ∘ γ'`, and injectivity of
the binary rectangle embedding on pairs of nonempty sets.

## Main declarations

* `Papers.«arxiv-2605.26591».rectEmbed`: the `n`-ary Cartesian rectangle embedding
  `(∀ k, Set (S k)) → Set (∀ k, S k)`.
* `Papers.«arxiv-2605.26591».rectHull`: the smallest containing `n`-dimensional rectangle
  `Set (∀ k, S k) → ∀ k, Set (S k)`.
* `Papers.«arxiv-2605.26591».rectHull_gc_rectEmbed`: `rectHull` is left adjoint to `rectEmbed`.
* `Papers.«arxiv-2605.26591».rectEmbed_iInf`: `rectEmbed` preserves arbitrary meets.
* `Papers.«arxiv-2605.26591».rectEmbed_eq_empty_of_exists_empty`: any empty factor yields `∅`.
* `Papers.«arxiv-2605.26591».cartesianOrderIso`: order isomorphism `A ≃o ∀ k, A_k k` for a
  componentwise-factoring Cartesian abstraction.
* `Papers.«arxiv-2605.26591».proj₂_gc_rect₂`: binary Galois connection `(π₁(R), π₂(R)) ⊣ X × Y`.
* `Papers.«arxiv-2605.26591».rect₂_injOn_nonempty`: injectivity of `(X, Y) ↦ X × Y` on pairs of
  nonempty sets.

## Source correspondence

* `main.tex` lines 337–343 (Section 3: Cartesian products; the
  factored concretization is written in diagrammatic composition order `γ = γ' ∘ ι` at line 340
  and formalized as `ι ∘ γ'`).
* `main.tex` lines 407–417 (Section 5: Cartesian and
  non-Cartesian abstractions).
-/

public section

namespace Papers.arxiv_2605_26591

universe u v w w'

section NaryRectangle

variable {ι : Type u} {S : ι → Type v}

/-- The `n`-ary Cartesian rectangle map `ι : (∀ k, Set (S k)) → Set (∀ k, S k)` sending a tuple
of sets `(X_k)_{k}` to the Cartesian product `{x | ∀ k, x k ∈ X k}` (Section 3). -/
def rectEmbed (X : ∀ k, Set (S k)) : Set (∀ k, S k) :=
  Set.univ.pi X

/-- The rectangular hull `λ : Set (∀ k, S k) → ∀ k, Set (S k)` sending a relation `R` to its
coordinate projections `(π_k(R))_k`, the smallest rectangle containing `R` (Section 3). -/
def rectHull (R : Set (∀ k, S k)) (k : ι) : Set (S k) :=
  (fun x : ∀ k, S k ↦ x k) '' R

@[simp]
theorem mem_rectEmbed {X : ∀ k, Set (S k)} {x : ∀ k, S k} :
    x ∈ rectEmbed X ↔ ∀ k, x k ∈ X k := by
  simp [rectEmbed]

@[simp]
theorem mem_rectHull {R : Set (∀ k, S k)} {k : ι} {s : S k} :
    s ∈ rectHull R k ↔ ∃ x ∈ R, x k = s :=
  Iff.rfl

/-- **Section 3 (Adjunction for `ι`)**: the rectangular hull `rectHull` is left adjoint to the
Cartesian rectangle embedding `rectEmbed`. -/
theorem rectHull_gc_rectEmbed : GaloisConnection (@rectHull ι S) (@rectEmbed ι S) := by
  intro R X
  constructor
  · intro h x hx
    rw [mem_rectEmbed]
    intro k
    exact h k ⟨x, hx, rfl⟩
  · rintro h k _ ⟨x, hx, rfl⟩
    exact mem_rectEmbed.mp (h hx) k

/-- `rectEmbed (rectHull R)` contains `R` (unit of the adjunction). -/
theorem subset_rectEmbed_rectHull (R : Set (∀ k, S k)) : R ⊆ rectEmbed (rectHull R) :=
  rectHull_gc_rectEmbed.le_u_l R

/-- **Section 3 (Smallest Containing Rectangle)**: `rectEmbed (rectHull R)` is the smallest
`n`-dimensional rectangle containing `R`. -/
theorem rectEmbed_rectHull_subset_iff {R : Set (∀ k, S k)} {X : ∀ k, Set (S k)} :
    rectEmbed (rectHull R) ⊆ rectEmbed X ↔ R ⊆ rectEmbed X := by
  constructor
  · exact (subset_rectEmbed_rectHull R).trans
  · intro h
    exact rectHull_gc_rectEmbed.monotone_u (rectHull_gc_rectEmbed.l_le h)

/-- **Section 3 (Meet Preservation)**: being a right adjoint, `rectEmbed` preserves all
arbitrary meets (`⋂`). -/
theorem rectEmbed_iInf {κ : Type w} (X : κ → ∀ k, Set (S k)) :
    rectEmbed (⨅ j, X j) = ⋂ j, rectEmbed (X j) := by
  ext x
  simp only [mem_rectEmbed, iInf_apply, Set.iInf_eq_iInter, Set.mem_iInter]
  exact forall_comm

/-- **Section 3 (Empty Factor Collapse)**: if `X k = ∅` for some coordinate `k`, then
`rectEmbed X = ∅`. -/
theorem rectEmbed_eq_empty_of_exists_empty {X : ∀ k, Set (S k)} (h : ∃ k, X k = ∅) :
    rectEmbed X = ∅ := by
  rcases h with ⟨k, hk⟩
  ext x
  simp only [mem_rectEmbed, Set.mem_empty_iff_false, iff_false, not_forall]
  exact ⟨k, by simp [hk]⟩

/-- `rectEmbed X` is empty if and only if at least one coordinate factor `X k` is empty. -/
theorem rectEmbed_eq_empty_iff {X : ∀ k, Set (S k)} :
    rectEmbed X = ∅ ↔ ∃ k, X k = ∅ := by
  refine ⟨fun hempty ↦ ?_, rectEmbed_eq_empty_of_exists_empty⟩
  by_contra hall
  push Not at hall
  choose x hx using hall
  have hxmem : x ∈ rectEmbed X := mem_rectEmbed.mpr hx
  rw [hempty] at hxmem
  exact hxmem

/-- Generalization of Section 5's injectivity property to arbitrary indexed families: `rectEmbed`
is injective on tuples of nonempty sets. -/
theorem rectEmbed_injOn_nonempty :
    Set.InjOn (@rectEmbed ι S) {X : ∀ k, Set (S k) | ∀ k, (X k).Nonempty} := by
  classical
  intro X hX Y hY heq
  funext k
  ext s
  constructor
  · intro hs
    choose w hw using hX
    let x : ∀ j, S j := Function.update w k s
    have hx : x ∈ rectEmbed X := by
      rw [mem_rectEmbed]
      intro j
      by_cases hjk : j = k
      · subst hjk
        simpa [x] using hs
      · simpa [x, hjk] using hw j
    rw [heq, mem_rectEmbed] at hx
    simpa [x] using hx k
  · intro hs
    choose w hw using hY
    let x : ∀ j, S j := Function.update w k s
    have hx : x ∈ rectEmbed Y := by
      rw [mem_rectEmbed]
      intro j
      by_cases hjk : j = k
      · subst hjk
        simpa [x] using hs
      · simpa [x, hjk] using hw j
    rw [← heq, mem_rectEmbed] at hx
    simpa [x] using hx k

end NaryRectangle

section CartesianFactorization

variable {ι : Type u} {S : ι → Type v}
variable {A : Type w} [PartialOrder A] {A_k : ι → Type w'} [∀ k, PartialOrder (A_k k)]

/-- Concretization of an `n`-variable predicate `φ(x̄)` as `{ā | φ(ā)}` (Section 3). -/
def predConcretize (φ : (∀ k, S k) → Prop) : Set (∀ k, S k) :=
  {a | φ a}

@[simp]
theorem mem_predConcretize {φ : (∀ k, S k) → Prop} {a : ∀ k, S k} :
    a ∈ predConcretize φ ↔ φ a :=
  Iff.rfl

/-- **Section 3 (Conjunction of Component Predicates)**: when an `n`-variable predicate is a
coordinatewise conjunction `∀ k, ψ k (x k)`, its concretization is the `n`-dimensional rectangle
`rectEmbed (fun k ↦ {z | ψ k z})`. -/
theorem predConcretize_conj_eq_rectEmbed (ψ : ∀ k, S k → Prop) :
    predConcretize (fun a : ∀ k, S k ↦ ∀ k, ψ k (a k)) =
      rectEmbed (fun k ↦ {z : S k | ψ k z}) := by
  ext a
  simp

/-- **Section 3 (Cartesian Abstraction Factorization)**: when an abstraction `A` decomposes
componentwise via a bijection `equiv : A ≃ ∀ k, A_k k` that preserves and reflects order, `A` is
order-isomorphic to the product poset `∀ k, A_k k`. -/
def cartesianOrderIso (equiv : A ≃ ∀ k, A_k k)
    (hord : ∀ a b : A, a ≤ b ↔ ∀ k, equiv a k ≤ equiv b k) :
    A ≃o (∀ k, A_k k) where
  toEquiv := equiv
  map_rel_iff' {a b} := (hord a b).symm

@[simp]
theorem cartesianOrderIso_apply (equiv : A ≃ ∀ k, A_k k)
    (hord : ∀ a b : A, a ≤ b ↔ ∀ k, equiv a k ≤ equiv b k) (a : A) :
    cartesianOrderIso equiv hord a = equiv a := by
  simp [cartesianOrderIso]

/-- **Section 3 (Predicate Conjunction Factorization)**: when each abstract element `a ∈ A`
denotes a coordinatewise conjunction `φ a x ↔ ∀ k, ψ_k k (equiv a k) (x k)`, the concretization
`a ↦ {x | φ a x}` factors as `rectEmbed ∘ (∏_k γ_k) ∘ e` where `γ_k k c = {z | ψ_k k c z}`. -/
theorem cartesian_pred_concretize_factor
    (φ : A → (∀ k, S k) → Prop) (ψ_k : ∀ k, A_k k → S k → Prop)
    (equiv : A ≃ ∀ k, A_k k)
    (hord : ∀ a b : A, a ≤ b ↔ ∀ k, equiv a k ≤ equiv b k)
    (hconj : ∀ (a : A) (x : ∀ k, S k), φ a x ↔ ∀ k, ψ_k k (equiv a k) (x k)) :
    (fun a : A ↦ predConcretize (φ a)) =
      rectEmbed ∘ (fun (f : ∀ k, A_k k) (k : ι) ↦ {z : S k | ψ_k k (f k) z}) ∘
        cartesianOrderIso equiv hord := by
  funext a
  ext x
  simp [hconj a x]

/-- General concretization factorization `γ = ι ∘ γ' ∘ e` for a Cartesian abstraction. -/
theorem cartesian_concretize_factor (γ : A → Set (∀ k, S k))
    (γ_k : ∀ k, A_k k → Set (S k)) (equiv : A ≃ ∀ k, A_k k)
    (hord : ∀ a b : A, a ≤ b ↔ ∀ k, equiv a k ≤ equiv b k)
    (hfactor : ∀ a : A, γ a = rectEmbed (fun k ↦ γ_k k (equiv a k))) :
    γ = rectEmbed ∘ (fun (f : ∀ k, A_k k) (k : ι) ↦ γ_k k (f k)) ∘
      cartesianOrderIso equiv hord := by
  funext a
  exact hfactor a

/-- If each component concretization `γ_k k : A_k k ↪o Set (S k)` is an order embedding into
nonempty subsets of `S k`, then the product concretization `rectEmbed ∘ (∏_k γ_k)` is an order
embedding into `Set (∀ k, S k)`. -/
def cartesianProductOrderEmbedding (γ_k : ∀ k, A_k k ↪o Set (S k))
    (hne : ∀ (k : ι) (a : A_k k), (γ_k k a).Nonempty) :
    (∀ k, A_k k) ↪o Set (∀ k, S k) where
  toFun f := rectEmbed (fun k ↦ γ_k k (f k))
  inj' f g hfg := by
    have heq : (fun k ↦ γ_k k (f k)) = (fun k ↦ γ_k k (g k)) :=
      rectEmbed_injOn_nonempty (fun k ↦ hne k (f k)) (fun k ↦ hne k (g k)) hfg
    funext k
    exact (γ_k k).injective (congrFun heq k)
  map_rel_iff' {f g} := by
    classical
    change rectEmbed (fun k ↦ γ_k k (f k)) ⊆ rectEmbed (fun k ↦ γ_k k (g k)) ↔ f ≤ g
    constructor
    · intro hsub k
      rw [← (γ_k k).le_iff_le]
      intro s hs
      choose w hw using fun j ↦ hne j (f j)
      let x : ∀ j, S j := Function.update w k s
      have hx : x ∈ rectEmbed (fun j ↦ γ_k j (f j)) := by
        rw [mem_rectEmbed]
        intro j
        by_cases hjk : j = k
        · subst hjk
          simpa [x] using hs
        · simpa [x, hjk] using hw j
      have hxg : x ∈ rectEmbed (fun j ↦ γ_k j (g j)) := hsub hx
      rw [mem_rectEmbed] at hxg
      simpa [x] using hxg k
    · intro hle x hx
      rw [mem_rectEmbed] at hx ⊢
      intro k
      exact (γ_k k).monotone (hle k) (hx k)

/-- Joint non-vacuity check on `Fin 2 → ℤ`: the 2-variable coordinatewise sign abstraction
`Fin 2 → Bool` (interpreting `false` as `{z : ℤ | 0 ≤ z}` and `true` as `Set.univ`) satisfies all
hypotheses of `cartesianProductOrderEmbedding` and `cartesian_pred_concretize_factor`. -/
theorem cartesian_factorization_inhabited :
    ∃ (γ_k : ∀ _ : Fin 2, Bool ↪o Set ℤ)
      (hne : ∀ (k : Fin 2) (b : Bool), (γ_k k b).Nonempty),
      ∀ (a : Fin 2 → Bool),
        predConcretize (fun x : Fin 2 → ℤ ↦ ∀ k, x k ∈ γ_k k (a k)) =
          cartesianProductOrderEmbedding γ_k hne a := by
  let f : Bool → Set ℤ := fun b ↦ if b then Set.univ else {z : ℤ | 0 ≤ z}
  have hf_le : ∀ a b : Bool, f a ⊆ f b ↔ a ≤ b := by
    intro a b
    cases a <;> cases b <;> constructor <;> intro h
    · exact le_rfl
    · exact Set.Subset.rfl
    · exact Bool.false_le _
    · exact Set.subset_univ _
    · exfalso
      have hneg : (-1 : ℤ) ∈ f false := h (by simp [f])
      simp [f] at hneg
    · exact absurd h (by decide)
    · exact le_rfl
    · exact Set.Subset.rfl
  let e : Bool ↪o Set ℤ :=
    { toFun := f
      inj' := fun a b hab ↦ le_antisymm ((hf_le a b).mp hab.subset) ((hf_le b a).mp hab.superset)
      map_rel_iff' := @hf_le }
  have hne : ∀ (k : Fin 2) (b : Bool), (e b).Nonempty := by
    intro _ b
    cases b
    · exact ⟨0, show (0 : ℤ) ∈ f false by simp [f]⟩
    · exact ⟨0, show (0 : ℤ) ∈ f true by simp [f]⟩
  refine ⟨fun _ ↦ e, hne, fun a ↦ ?_⟩
  ext x
  change (∀ k : Fin 2, x k ∈ e (a k)) ↔ x ∈ rectEmbed (fun k ↦ e (a k))
  simp

end CartesianFactorization

section BinaryRectangle

variable {α : Type u} {β : Type v}

/-- The binary Cartesian rectangle map `Set α × Set β → Set (α × β)` sending `(X, Y)` to `X ×ˢ Y`
(Section 5). -/
def rect₂ (p : Set α × Set β) : Set (α × β) :=
  p.1 ×ˢ p.2

/-- The binary projection hull `Set (α × β) → Set α × Set β` sending `R` to `(π₁(R), π₂(R))`
(Section 5). -/
def proj₂ (R : Set (α × β)) : Set α × Set β :=
  (Prod.fst '' R, Prod.snd '' R)

@[simp]
theorem mem_rect₂ {p : Set α × Set β} {x : α × β} :
    x ∈ rect₂ p ↔ x.1 ∈ p.1 ∧ x.2 ∈ p.2 := by
  simp [rect₂]

@[simp]
theorem proj₂_fst (R : Set (α × β)) : (proj₂ R).1 = Prod.fst '' R := by
  simp [proj₂]

@[simp]
theorem proj₂_snd (R : Set (α × β)) : (proj₂ R).2 = Prod.snd '' R := by
  simp [proj₂]

/-- **Section 5 (Binary Adjunction)**: `(π₁(R), π₂(R))` is left adjoint to `(X, Y) ↦ X ×ˢ Y`. -/
theorem proj₂_gc_rect₂ : GaloisConnection (@proj₂ α β) (@rect₂ α β) := by
  intro R p
  constructor
  · rintro ⟨h₁, h₂⟩ ⟨a, b⟩ hab
    exact ⟨h₁ ⟨(a, b), hab, rfl⟩, h₂ ⟨(a, b), hab, rfl⟩⟩
  · intro h
    refine ⟨?_, ?_⟩
    · rintro _ ⟨⟨a, b⟩, hab, rfl⟩
      exact (h hab).1
    · rintro _ ⟨⟨a, b⟩, hab, rfl⟩
      exact (h hab).2

/-- The binary closure `rect₂ (proj₂ R)` equals `π₁(R) × π₂(R)` (`main.tex` line 414). -/
theorem rect₂_proj₂_eq_prod (R : Set (α × β)) :
    rect₂ (proj₂ R) = (Prod.fst '' R) ×ˢ (Prod.snd '' R) := by
  ext ⟨a, b⟩
  simp [rect₂, proj₂]

/-- `R` is contained in its binary rectangular hull `π₁(R) × π₂(R)`. -/
theorem subset_rect₂_proj₂ (R : Set (α × β)) : R ⊆ rect₂ (proj₂ R) :=
  proj₂_gc_rect₂.le_u_l R

/-- `rect₂ (proj₂ R)` is the smallest binary rectangle containing `R`. -/
theorem rect₂_proj₂_subset_iff {R : Set (α × β)} {p : Set α × Set β} :
    rect₂ (proj₂ R) ⊆ rect₂ p ↔ R ⊆ rect₂ p := by
  constructor
  · exact (subset_rect₂_proj₂ R).trans
  · intro h
    exact proj₂_gc_rect₂.monotone_u (proj₂_gc_rect₂.l_le h)

/-- **Section 5 (Meet Preservation)**: `rect₂` preserves all arbitrary meets (`⋂`). -/
theorem rect₂_iInf {κ : Type w} (p : κ → Set α × Set β) :
    rect₂ (⨅ j, p j) = ⋂ j, rect₂ (p j) := by
  ext ⟨a, b⟩
  simp [Prod.fst_iInf, Prod.snd_iInf, forall_and]

/-- **Section 5 (Injectivity on Nonempty Pairs)**: the map `(X, Y) ↦ X ×ˢ Y` is injective when
restricted to `(℘(α) \ {∅}) × (℘(β) \ {∅})`. -/
theorem rect₂_injOn_nonempty :
    Set.InjOn (@rect₂ α β) {p : Set α × Set β | p.1.Nonempty ∧ p.2.Nonempty} := by
  rintro ⟨X₁, Y₁⟩ ⟨hX₁, hY₁⟩ ⟨X₂, Y₂⟩ ⟨hX₂, hY₂⟩ heq
  ext1
  · ext a
    rcases hY₁ with ⟨y₁, hy₁⟩
    rcases hY₂ with ⟨y₂, hy₂⟩
    constructor
    · intro ha
      have hmem : (a, y₁) ∈ rect₂ (X₁, Y₁) := ⟨ha, hy₁⟩
      rw [heq] at hmem
      exact hmem.1
    · intro ha
      have hmem : (a, y₂) ∈ rect₂ (X₂, Y₂) := ⟨ha, hy₂⟩
      rw [← heq] at hmem
      exact hmem.1
  · ext b
    rcases hX₁ with ⟨x₁, hx₁⟩
    rcases hX₂ with ⟨x₂, hx₂⟩
    constructor
    · intro hb
      have hmem : (x₁, b) ∈ rect₂ (X₁, Y₁) := ⟨hx₁, hb⟩
      rw [heq] at hmem
      exact hmem.2
    · intro hb
      have hmem : (x₂, b) ∈ rect₂ (X₂, Y₂) := ⟨hx₂, hb⟩
      rw [← heq] at hmem
      exact hmem.2

end BinaryRectangle

end Papers.arxiv_2605_26591
