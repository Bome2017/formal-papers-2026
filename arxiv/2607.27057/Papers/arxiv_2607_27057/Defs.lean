module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, "Triviality of promise
   polymorphisms", arXiv:2607.27057, https://arxiv.org/abs/2607.27057v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Polymorphisms, Triviality Notions, and Obstructions for Relation Pairs

This module defines multi-sorted $n$-ary polymorphisms of relation pairs $(P, Q)$ over an
arbitrary index type `ι` and coordinate alphabet family `S D : ι → Type*`, together with
$\Phi$-box-triviality, $\Phi$-certificate-triviality, full projections, synchronicity, the Boolean
obstructions, the `ENat.card` and complement helpers, and the preliminary downward-closure and
polymorphism-filtering results.

## Main declarations

- **Polymorphisms and restrictions**: `Papers.arxiv_2607_27057.IsPolymorphism`,
  `Papers.arxiv_2607_27057.IsUnaryPolymorphism`, `Papers.arxiv_2607_27057.asArityOne`,
  `Papers.arxiv_2607_27057.restFirst`, `Papers.arxiv_2607_27057.restSecond`,
  `Papers.arxiv_2607_27057.restLast`, `Papers.arxiv_2607_27057.swapBinary`.
- **Box-triviality and certificate-triviality**: `Papers.arxiv_2607_27057.IsDictatorType`,
  `Papers.arxiv_2607_27057.IsBoxType`, `Papers.arxiv_2607_27057.IsUnaryBoxType`,
  `Papers.arxiv_2607_27057.IsBoxTrivial`, `Papers.arxiv_2607_27057.IsBoxTrivialFor`,
  `Papers.arxiv_2607_27057.IsCertificateType`, `Papers.arxiv_2607_27057.IsCertificateTrivial`,
  `Papers.arxiv_2607_27057.IsCertificateTrivialFor`.
- **Projections, synchronicity, and obstructions**: `Papers.arxiv_2607_27057.HasFullProjections`,
  `Papers.arxiv_2607_27057.IsSynchronous`,
  `Papers.arxiv_2607_27057.HasUnitWitnessObstruction`,
  `Papers.arxiv_2607_27057.HasGenUpsetObstruction`,
  `Papers.arxiv_2607_27057.hasGenUpsetObstruction_iff_compl`,
  `Papers.arxiv_2607_27057.nontrivial_index_of_proper_superset`.
- **Cardinality and two-element complement helpers**:
  `Papers.arxiv_2607_27057.two_le_enatCard_iff_nontrivial`,
  `Papers.arxiv_2607_27057.three_le_enatCard_iff_two_lt`,
  `Papers.arxiv_2607_27057.enatCard_eq_two_iff_existsUnique_ne`,
  `Papers.arxiv_2607_27057.otherElem`,
  `Papers.arxiv_2607_27057.otherElem_ne`, `Papers.arxiv_2607_27057.eq_otherElem_iff_ne`,
  `Papers.arxiv_2607_27057.eq_or_eq_otherElem`, `Papers.arxiv_2607_27057.otherElem_otherElem`,
  `Papers.arxiv_2607_27057.bijective_comp_self_of_enatCard_eq_two`.
- **Preliminary results**: `Papers.arxiv_2607_27057.isBoxTrivialFor_of_le`,
  `Papers.arxiv_2607_27057.isBoxTrivialFor_iff_inter_polymorphisms`,
  `Papers.arxiv_2607_27057.isBoxTrivialFor_zero`,
  `Papers.arxiv_2607_27057.isCertificateTrivialFor_zero`,
  `Papers.arxiv_2607_27057.isBoxTrivialFor_forall_iff_one_le`,
  `Papers.arxiv_2607_27057.isCertificateTrivialFor_forall_iff_one_le`.

## Source correspondence

Corresponds to `arXiv:2607.27057v1`:
- `\label{sec:introduction}`: relation pairs, polymorphisms, box-triviality, full projections,
  synchronicity, and the unit witness and generalized upset obstructions.
- `\label{sec:prel}`: downward closure (`\label{lem:downwards}` ->
  `Papers.arxiv_2607_27057.isBoxTrivialFor_of_le`) and restricting `Φ` to unary polymorphisms
  (`\label{lem:Phi}` -> `Papers.arxiv_2607_27057.isBoxTrivialFor_iff_inter_polymorphisms`).
- `\label{sec:certificate-version}`: certificate-triviality (`IsCertificateType`,
  `IsCertificateTrivial`, `IsCertificateTrivialFor`).
- `\label{sec:reduction-to-unary}`: two-element complement notation (`otherElem`), nontrivial
  index type (`nontrivial_index_of_proper_superset`), and coordinate restrictions (`restFirst`,
  `restSecond`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_27057

/-! ### 1. Polymorphisms and Restrictions -/

section Polymorphisms

variable {ι : Type*} {S D : ι → Type*}

/-- An $n$-ary polymorphism of a relation pair `(P, Q)` is a family of functions
`f i : (Fin n → S i) → D i` mapping every $n$-tuple of rows in `P` columnwise into `Q`. -/
def IsPolymorphism (P : Set (∀ i, S i)) (Q : Set (∀ i, D i)) {n : ℕ}
    (f : ∀ i, (Fin n → S i) → D i) : Prop :=
  ∀ x : Fin n → ∀ i, S i, (∀ s, x s ∈ P) → (fun i ↦ f i (fun s ↦ x s i)) ∈ Q

/-- A unary polymorphism of `(P, Q)` is a family `φ i : S i → D i` mapping every element of `P`
coordinatewise into `Q`. -/
def IsUnaryPolymorphism (P : Set (∀ i, S i)) (Q : Set (∀ i, D i))
    (φ : ∀ i, S i → D i) : Prop :=
  ∀ x ∈ P, (fun i ↦ φ i (x i)) ∈ Q

/-- Promotes a unary function family `φ` to a $1$-ary function family. -/
def asArityOne (φ : ∀ i, S i → D i) : ∀ i, (Fin 1 → S i) → D i :=
  fun i x ↦ φ i (x 0)

/-- Fixes the first argument of a binary function family `f` to `σ`. -/
def restFirst (f : ∀ i, (Fin 2 → S i) → D i) (σ : ∀ i, S i) : ∀ i, S i → D i :=
  fun i τ ↦ f i ![σ i, τ]

/-- Fixes the second argument of a binary function family `f` to `σ`. -/
def restSecond (f : ∀ i, (Fin 2 → S i) → D i) (σ : ∀ i, S i) : ∀ i, S i → D i :=
  fun i τ ↦ f i ![τ, σ i]

/-- Fixes the last argument of an `(n + 1)`-ary function family `f` to `σ`. -/
def restLast {n : ℕ} (f : ∀ i, (Fin (n + 1) → S i) → D i) (σ : ∀ i, S i) :
    ∀ i, (Fin n → S i) → D i :=
  fun i x ↦ f i (Fin.snoc (α := fun _ ↦ S i) x (σ i))

/-- Swaps the two coordinates of a binary function family `f`. -/
def swapBinary (f : ∀ i, (Fin 2 → S i) → D i) : ∀ i, (Fin 2 → S i) → D i :=
  fun i x ↦ f i ![x 1, x 0]

@[grind =]
theorem isPolymorphism_iff {P : Set (∀ i, S i)} {Q : Set (∀ i, D i)} {n : ℕ}
    {f : ∀ i, (Fin n → S i) → D i} :
    IsPolymorphism P Q f ↔
      ∀ x : Fin n → ∀ i, S i, (∀ s, x s ∈ P) → (fun i ↦ f i (fun s ↦ x s i)) ∈ Q := by
  rfl

@[grind =]
theorem isUnaryPolymorphism_iff {P : Set (∀ i, S i)} {Q : Set (∀ i, D i)}
    {φ : ∀ i, S i → D i} :
    IsUnaryPolymorphism P Q φ ↔ ∀ x ∈ P, (fun i ↦ φ i (x i)) ∈ Q := by
  rfl

@[simp, grind =]
theorem asArityOne_apply (φ : ∀ i, S i → D i) (i : ι) (x : Fin 1 → S i) :
    asArityOne φ i x = φ i (x 0) := by
  rfl

@[simp, grind =]
theorem restFirst_apply (f : ∀ i, (Fin 2 → S i) → D i) (σ : ∀ i, S i) (i : ι) (τ : S i) :
    restFirst f σ i τ = f i ![σ i, τ] := by
  rfl

@[simp, grind =]
theorem restSecond_apply (f : ∀ i, (Fin 2 → S i) → D i) (σ : ∀ i, S i) (i : ι) (τ : S i) :
    restSecond f σ i τ = f i ![τ, σ i] := by
  rfl

@[simp, grind =]
theorem restLast_apply {n : ℕ} (f : ∀ i, (Fin (n + 1) → S i) → D i) (σ : ∀ i, S i) (i : ι)
    (x : Fin n → S i) :
    restLast f σ i x = f i (Fin.snoc (α := fun _ ↦ S i) x (σ i)) := by
  rfl

@[simp, grind =]
theorem swapBinary_apply (f : ∀ i, (Fin 2 → S i) → D i) (i : ι) (x : Fin 2 → S i) :
    swapBinary f i x = f i ![x 1, x 0] := by
  rfl

@[simp]
theorem swapBinary_swapBinary (f : ∀ i, (Fin 2 → S i) → D i) :
    swapBinary (swapBinary f) = f := by
  ext i x
  rw [swapBinary_apply, swapBinary_apply]
  exact congrArg (f i) (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

end Polymorphisms

/-! ### 2. Box-Triviality and Certificate-Triviality -/

section Triviality

variable {ι : Type*} {S D : ι → Type*}

/-- A function family `f` is of dictator type with respect to `Φ` if there exist a coordinate
`s : Fin n` and `φ ∈ Φ` such that `f i x = φ i (x s)` for all `i` and `x`. -/
def IsDictatorType (Φ : Set (∀ i, S i → D i)) {n : ℕ}
    (f : ∀ i, (Fin n → S i) → D i) : Prop :=
  ∃ s : Fin n, ∃ φ ∈ Φ, ∀ i x, f i x = φ i (x s)

/-- A function family `f` is of box type with respect to `Q` if the product of the coordinate
images `Set.range (f i)` is contained in `Q`. -/
def IsBoxType (Q : Set (∀ i, D i)) {n : ℕ} (f : ∀ i, (Fin n → S i) → D i) : Prop :=
  ∀ y : ∀ i, D i, (∀ i, y i ∈ Set.range (f i)) → y ∈ Q

/-- A unary function family `φ` is of box type with respect to `Q` if the product of the
coordinate images `Set.range (φ i)` is contained in `Q`. -/
def IsUnaryBoxType (Q : Set (∀ i, D i)) (φ : ∀ i, S i → D i) : Prop :=
  ∀ y : ∀ i, D i, (∀ i, y i ∈ Set.range (φ i)) → y ∈ Q

/-- A function family `f` is `Φ`-box-trivial for `Q` if it is of dictator type for `Φ` or of box
type for `Q`. -/
def IsBoxTrivial (Φ : Set (∀ i, S i → D i)) (Q : Set (∀ i, D i)) {n : ℕ}
    (f : ∀ i, (Fin n → S i) → D i) : Prop :=
  IsDictatorType Φ f ∨ IsBoxType Q f

/-- A relation pair `(P, Q)` is `Φ`-box-trivial for arity `n` if every $n$-ary polymorphism of
`(P, Q)` is `Φ`-box-trivial. -/
def IsBoxTrivialFor (Φ : Set (∀ i, S i → D i)) (P : Set (∀ i, S i)) (Q : Set (∀ i, D i))
    (n : ℕ) : Prop :=
  ∀ f : ∀ i, (Fin n → S i) → D i, IsPolymorphism P Q f → IsBoxTrivial Φ Q f

/-- A function family `f` is of certificate type for `Q` if some index subset `I : Set ι` has
constant witness values `δ i` forcing membership in `Q`. -/
def IsCertificateType (Q : Set (∀ i, D i)) {n : ℕ} (f : ∀ i, (Fin n → S i) → D i) : Prop :=
  ∃ (I : Set ι) (δ : (i : I) → D i),
    (∀ (i : I) x, f i x = δ i) ∧ ∀ y : ∀ i, D i, (∀ i : I, y i = δ i) → y ∈ Q

/-- A function family `f` is `Φ`-certificate-trivial for `Q` if it is of dictator type for `Φ` or
of certificate type for `Q`. -/
def IsCertificateTrivial (Φ : Set (∀ i, S i → D i)) (Q : Set (∀ i, D i)) {n : ℕ}
    (f : ∀ i, (Fin n → S i) → D i) : Prop :=
  IsDictatorType Φ f ∨ IsCertificateType Q f

/-- A relation pair `(P, Q)` is `Φ`-certificate-trivial for arity `n` if every $n$-ary
polymorphism of `(P, Q)` is `Φ`-certificate-trivial. -/
def IsCertificateTrivialFor (Φ : Set (∀ i, S i → D i)) (P : Set (∀ i, S i))
    (Q : Set (∀ i, D i)) (n : ℕ) : Prop :=
  ∀ f : ∀ i, (Fin n → S i) → D i, IsPolymorphism P Q f → IsCertificateTrivial Φ Q f

@[grind =]
theorem isDictatorType_iff {Φ : Set (∀ i, S i → D i)} {n : ℕ} {f : ∀ i, (Fin n → S i) → D i} :
    IsDictatorType Φ f ↔ ∃ s : Fin n, ∃ φ ∈ Φ, ∀ i x, f i x = φ i (x s) := by
  rfl

@[grind =]
theorem isBoxType_iff {Q : Set (∀ i, D i)} {n : ℕ} {f : ∀ i, (Fin n → S i) → D i} :
    IsBoxType Q f ↔ ∀ y : ∀ i, D i, (∀ i, y i ∈ Set.range (f i)) → y ∈ Q := by
  rfl

theorem isBoxType_iff_pi_subset {Q : Set (∀ i, D i)} {n : ℕ} {f : ∀ i, (Fin n → S i) → D i} :
    IsBoxType Q f ↔ Set.univ.pi (fun i ↦ Set.range (f i)) ⊆ Q := by
  simp only [isBoxType_iff, Set.subset_def, Set.mem_univ_pi]

@[grind =]
theorem isUnaryBoxType_iff {Q : Set (∀ i, D i)} {φ : ∀ i, S i → D i} :
    IsUnaryBoxType Q φ ↔ ∀ y : ∀ i, D i, (∀ i, y i ∈ Set.range (φ i)) → y ∈ Q := by
  rfl

@[grind =]
theorem isBoxTrivial_iff {Φ : Set (∀ i, S i → D i)} {Q : Set (∀ i, D i)} {n : ℕ}
    {f : ∀ i, (Fin n → S i) → D i} :
    IsBoxTrivial Φ Q f ↔ IsDictatorType Φ f ∨ IsBoxType Q f := by
  rfl

@[grind =]
theorem isBoxTrivialFor_iff {Φ : Set (∀ i, S i → D i)} {P : Set (∀ i, S i)}
    {Q : Set (∀ i, D i)} {n : ℕ} :
    IsBoxTrivialFor Φ P Q n ↔
      ∀ f : ∀ i, (Fin n → S i) → D i, IsPolymorphism P Q f → IsBoxTrivial Φ Q f := by
  rfl

@[grind =]
theorem isCertificateType_iff {Q : Set (∀ i, D i)} {n : ℕ} {f : ∀ i, (Fin n → S i) → D i} :
    IsCertificateType Q f ↔
      ∃ (I : Set ι) (δ : (i : I) → D i),
        (∀ (i : I) x, f i x = δ i) ∧ ∀ y : ∀ i, D i, (∀ i : I, y i = δ i) → y ∈ Q := by
  rfl

@[grind =]
theorem isCertificateTrivial_iff {Φ : Set (∀ i, S i → D i)} {Q : Set (∀ i, D i)} {n : ℕ}
    {f : ∀ i, (Fin n → S i) → D i} :
    IsCertificateTrivial Φ Q f ↔ IsDictatorType Φ f ∨ IsCertificateType Q f := by
  rfl

@[grind =]
theorem isCertificateTrivialFor_iff {Φ : Set (∀ i, S i → D i)} {P : Set (∀ i, S i)}
    {Q : Set (∀ i, D i)} {n : ℕ} :
    IsCertificateTrivialFor Φ P Q n ↔
      ∀ f : ∀ i, (Fin n → S i) → D i, IsPolymorphism P Q f → IsCertificateTrivial Φ Q f := by
  rfl

end Triviality

/-! ### 3. Projections, Synchronicity, and Obstructions -/

section Obstructions

/-- A relation `P` has full projections if every coordinate value `a : S i` occurs as `x i` for
some `x ∈ P`. -/
def HasFullProjections {ι : Type*} {S : ι → Type*} (P : Set (∀ i, S i)) : Prop :=
  ∀ i (a : S i), ∃ x ∈ P, x i = a

/-- A family `Φ` of function tuples is synchronous if two members agreeing at any single coordinate
`i` must be equal everywhere. -/
def IsSynchronous {ι : Type*} {S D : ι → Type*} (Φ : Set (∀ i, S i → D i)) : Prop :=
  ∀ φ ∈ Φ, ∀ ψ ∈ Φ, ∀ i, φ i = ψ i → φ = ψ

/-- A predicate `Q` has a unit witness obstruction if some coordinate `i` has Boolean alphabet
size `2` and some symbol `b : S i` such that every vector `y` with `y i = b` lies in `Q`. -/
def HasUnitWitnessObstruction {ι : Type*} {S : ι → Type*} (Q : Set (∀ i, S i)) : Prop :=
  ∃ (i : ι) (b : S i), ENat.card (S i) = 2 ∧ ∀ y : ∀ j, S j, y i = b → y ∈ Q

/-- A relation pair `(P, Q)` has a generalized upset obstruction if every alphabet has size `2`
and there is `y ∈ P` such that for every `x ∈ Q \ {y}`, changing any subset of coordinates of `x`
away from `y` stays in `Q`. -/
def HasGenUpsetObstruction {ι : Type*} {S : ι → Type*} (P Q : Set (∀ i, S i)) : Prop :=
  (∀ i, ENat.card (S i) = 2) ∧
    ∃ y ∈ P, ∀ x ∈ Q, x ≠ y → ∀ w : ∀ i, S i, (∀ i, w i = x i ∨ w i ≠ y i) → w ∈ Q

@[grind =]
theorem hasFullProjections_iff {ι : Type*} {S : ι → Type*} {P : Set (∀ i, S i)} :
    HasFullProjections P ↔ ∀ i (a : S i), ∃ x ∈ P, x i = a := by
  rfl

@[grind =]
theorem isSynchronous_iff {ι : Type*} {S D : ι → Type*} {Φ : Set (∀ i, S i → D i)} :
    IsSynchronous Φ ↔ ∀ φ ∈ Φ, ∀ ψ ∈ Φ, ∀ i, φ i = ψ i → φ = ψ := by
  rfl

@[grind =]
theorem hasUnitWitnessObstruction_iff {ι : Type*} {S : ι → Type*} {Q : Set (∀ i, S i)} :
    HasUnitWitnessObstruction Q ↔
      ∃ (i : ι) (b : S i), ENat.card (S i) = 2 ∧ ∀ y : ∀ j, S j, y i = b → y ∈ Q := by
  rfl

@[grind =]
theorem hasGenUpsetObstruction_iff {ι : Type*} {S : ι → Type*} {P Q : Set (∀ i, S i)} :
    HasGenUpsetObstruction P Q ↔
      (∀ i, ENat.card (S i) = 2) ∧
        ∃ y ∈ P, ∀ x ∈ Q, x ≠ y → ∀ w : ∀ i, S i, (∀ i, w i = x i ∨ w i ≠ y i) → w ∈ Q := by
  rfl

end Obstructions

/-! ### 4. Structural, Arity, and Restriction Lemmas -/

section Structural

variable {ι : Type*} {S D : ι → Type*} {Φ Ψ : Set (∀ i, S i → D i)}
  {P : Set (∀ i, S i)} {Q : Set (∀ i, D i)}

/-- Every box-type function family is a polymorphism for any input predicate `P`. -/
theorem IsBoxType.isPolymorphism {n : ℕ} {f : ∀ i, (Fin n → S i) → D i}
    (hf : IsBoxType Q f) : IsPolymorphism P Q f := by
  rw [isPolymorphism_iff]
  intro x _
  exact (isBoxType_iff.mp hf) _ fun i ↦ ⟨fun s ↦ x s i, rfl⟩

/-- Every unary box-type function family is a unary polymorphism for any input predicate `P`. -/
theorem IsUnaryBoxType.isUnaryPolymorphism {φ : ∀ i, S i → D i}
    (hφ : IsUnaryBoxType Q φ) : IsUnaryPolymorphism P Q φ := by
  rw [isUnaryPolymorphism_iff]
  intro x _
  exact (isUnaryBoxType_iff.mp hφ) _ fun i ↦ ⟨x i, rfl⟩

/-- Every certificate-type function family is of box type. -/
theorem IsCertificateType.isBoxType {n : ℕ} {f : ∀ i, (Fin n → S i) → D i}
    (hf : IsCertificateType Q f) : IsBoxType Q f := by
  rw [isBoxType_iff]
  obtain ⟨I, δ, hconst, hQ⟩ := isCertificateType_iff.mp hf
  intro y hy
  refine hQ y fun i ↦ ?_
  obtain ⟨x, hx⟩ := hy i
  rw [← hx, hconst i x]

/-- Certificate-triviality implies box-triviality. -/
theorem IsCertificateTrivial.isBoxTrivial {n : ℕ} {f : ∀ i, (Fin n → S i) → D i}
    (hf : IsCertificateTrivial Φ Q f) : IsBoxTrivial Φ Q f :=
  (isBoxTrivial_iff).mpr <| (isCertificateTrivial_iff.mp hf).elim Or.inl fun h ↦ Or.inr h.isBoxType

/-- Dictator type is monotone under enlarging `Φ`. -/
theorem IsDictatorType.mono {n : ℕ} {f : ∀ i, (Fin n → S i) → D i}
    (hf : IsDictatorType Φ f) (hΦ : Φ ⊆ Ψ) : IsDictatorType Ψ f := by
  obtain ⟨s, φ, hφ, hfx⟩ := isDictatorType_iff.mp hf
  exact isDictatorType_iff.mpr ⟨s, φ, hΦ hφ, hfx⟩

/-- Box-triviality is monotone under enlarging `Φ`. -/
theorem IsBoxTrivial.mono {n : ℕ} {f : ∀ i, (Fin n → S i) → D i}
    (hf : IsBoxTrivial Φ Q f) (hΦ : Φ ⊆ Ψ) : IsBoxTrivial Ψ Q f :=
  isBoxTrivial_iff.mpr <| (isBoxTrivial_iff.mp hf).elim (fun h ↦ Or.inl (h.mono hΦ)) Or.inr

/-- Being `Φ`-box-trivial for `n` is monotone under enlarging `Φ`. -/
theorem IsBoxTrivialFor.mono {n : ℕ}
    (h : IsBoxTrivialFor Φ P Q n) (hΦ : Φ ⊆ Ψ) : IsBoxTrivialFor Ψ P Q n :=
  isBoxTrivialFor_iff.mpr fun f hf ↦ ((isBoxTrivialFor_iff.mp h) f hf).mono hΦ

@[simp]
theorem isBoxTrivialFor_zero : IsBoxTrivialFor Φ P Q 0 := by
  rw [isBoxTrivialFor_iff]
  intro f hf
  refine isBoxTrivial_iff.mpr (Or.inr (isBoxType_iff.mpr fun y hy ↦ ?_))
  have hmem := (isPolymorphism_iff.mp hf) Fin.elim0 fun s ↦ s.elim0
  have heq : y = fun i ↦ f i (fun s ↦ (Fin.elim0 : Fin 0 → ∀ j, S j) s i) := by
    ext i
    obtain ⟨x, hx⟩ := hy i
    rw [← hx, Subsingleton.elim x (fun s ↦ (Fin.elim0 : Fin 0 → ∀ j, S j) s i)]
  rwa [heq]

@[simp]
theorem isCertificateTrivialFor_zero : IsCertificateTrivialFor Φ P Q 0 := by
  rw [isCertificateTrivialFor_iff]
  intro f hf
  refine isCertificateTrivial_iff.mpr (Or.inr (isCertificateType_iff.mpr ?_))
  refine ⟨Set.univ, fun i ↦ f i Fin.elim0, fun i x ↦ ?_, fun y hy ↦ ?_⟩
  · rw [Subsingleton.elim x Fin.elim0]
  · have hmem := (isPolymorphism_iff.mp hf) Fin.elim0 fun s ↦ s.elim0
    have heq : y = fun i ↦ f i (fun s ↦ (Fin.elim0 : Fin 0 → ∀ j, S j) s i) := by
      ext i
      rw [hy ⟨i, Set.mem_univ i⟩]
      exact congrArg (f i) (funext fun s ↦ s.elim0)
    rwa [heq]

/-- Box-triviality for all arities `n` reduces to all arities `1 ≤ n`. -/
theorem isBoxTrivialFor_forall_iff_one_le :
    (∀ n, IsBoxTrivialFor Φ P Q n) ↔ ∀ n, 1 ≤ n → IsBoxTrivialFor Φ P Q n := by
  refine ⟨fun h n _ ↦ h n, fun h n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact isBoxTrivialFor_zero
  · exact h n hn

/-- Certificate-triviality for all arities `n` reduces to all arities `1 ≤ n`. -/
theorem isCertificateTrivialFor_forall_iff_one_le :
    (∀ n, IsCertificateTrivialFor Φ P Q n) ↔ ∀ n, 1 ≤ n → IsCertificateTrivialFor Φ P Q n := by
  refine ⟨fun h n _ ↦ h n, fun h n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact isCertificateTrivialFor_zero
  · exact h n hn

@[simp]
theorem isPolymorphism_asArityOne_iff {φ : ∀ i, S i → D i} :
    IsPolymorphism P Q (asArityOne φ) ↔ IsUnaryPolymorphism P Q φ := by
  rw [isPolymorphism_iff, isUnaryPolymorphism_iff]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · simpa only [asArityOne_apply] using h (fun _ ↦ x) fun _ ↦ hx
  · simpa only [asArityOne_apply] using h (x 0) (hx 0)

@[simp]
theorem isDictatorType_asArityOne_iff {φ : ∀ i, S i → D i} :
    IsDictatorType Φ (asArityOne φ) ↔ φ ∈ Φ := by
  rw [isDictatorType_iff]
  refine ⟨?_, fun hφ ↦ ⟨0, φ, hφ, fun i x ↦ rfl⟩⟩
  rintro ⟨s, ψ, hψ, hs⟩
  have hEq : φ = ψ := by
    ext i a
    simpa only [asArityOne_apply] using hs i fun _ ↦ a
  rwa [hEq]

@[simp]
theorem isBoxType_asArityOne_iff {φ : ∀ i, S i → D i} :
    IsBoxType Q (asArityOne φ) ↔ IsUnaryBoxType Q φ := by
  rw [isBoxType_iff, isUnaryBoxType_iff]
  refine ⟨fun h y hy ↦ h y ?_, fun h y hy ↦ h y ?_⟩ <;> intro i
  · obtain ⟨a, ha⟩ := hy i
    exact ⟨fun _ ↦ a, by simpa only [asArityOne_apply] using ha⟩
  · obtain ⟨x, hx⟩ := hy i
    exact ⟨x 0, by simpa only [asArityOne_apply] using hx⟩

theorem isBoxTrivial_asArityOne_iff {φ : ∀ i, S i → D i} :
    IsBoxTrivial Φ Q (asArityOne φ) ↔ φ ∈ Φ ∨ IsUnaryBoxType Q φ := by
  rw [isBoxTrivial_iff, isDictatorType_asArityOne_iff, isBoxType_asArityOne_iff]

/-- Characterizes `Φ`-box-triviality for arity `1` directly in terms of unary polymorphisms. -/
theorem isBoxTrivialFor_one_iff :
    IsBoxTrivialFor Φ P Q 1 ↔
      ∀ φ, IsUnaryPolymorphism P Q φ → φ ∈ Φ ∨ IsUnaryBoxType Q φ := by
  rw [isBoxTrivialFor_iff]
  refine ⟨fun h φ hφ ↦ ?_, fun h f hf ↦ ?_⟩
  · exact isBoxTrivial_asArityOne_iff.mp (h (asArityOne φ) (isPolymorphism_asArityOne_iff.mpr hφ))
  · let φ : ∀ i, S i → D i := fun i a ↦ f i fun _ ↦ a
    have hEq : asArityOne φ = f := by
      ext i x
      have hx : (fun _ : Fin 1 ↦ x 0) = x :=
        funext fun s ↦ congrArg x (Fin.fin_one_eq_zero s).symm
      simpa only [asArityOne_apply, φ] using congrArg (f i) hx
    have hφ : IsUnaryPolymorphism P Q φ :=
      isPolymorphism_asArityOne_iff.mp (hEq ▸ hf)
    rw [← hEq, isBoxTrivial_asArityOne_iff]
    exact h φ hφ

/-- Fixing the first coordinate of a binary polymorphism to `σ ∈ P` yields a unary
polymorphism. -/
theorem IsPolymorphism.restFirst {f : ∀ i, (Fin 2 → S i) → D i}
    (hf : IsPolymorphism P Q f) {σ : ∀ i, S i} (hσ : σ ∈ P) :
    IsUnaryPolymorphism P Q (Papers.arxiv_2607_27057.restFirst f σ) := by
  rw [isUnaryPolymorphism_iff]
  intro τ hτ
  have hmem := (isPolymorphism_iff.mp hf) ![σ, τ] (Fin.forall_fin_two.2 ⟨hσ, hτ⟩)
  have heq : (fun i ↦ Papers.arxiv_2607_27057.restFirst f σ i (τ i)) =
      fun i ↦ f i fun s ↦ ![σ, τ] s i := by
    ext i
    rw [restFirst_apply]
    exact congrArg (f i) (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  rwa [heq]

/-- Fixing the second coordinate of a binary polymorphism to `σ ∈ P` yields a unary
polymorphism. -/
theorem IsPolymorphism.restSecond {f : ∀ i, (Fin 2 → S i) → D i}
    (hf : IsPolymorphism P Q f) {σ : ∀ i, S i} (hσ : σ ∈ P) :
    IsUnaryPolymorphism P Q (Papers.arxiv_2607_27057.restSecond f σ) := by
  rw [isUnaryPolymorphism_iff]
  intro τ hτ
  have hmem := (isPolymorphism_iff.mp hf) ![τ, σ] (Fin.forall_fin_two.2 ⟨hτ, hσ⟩)
  have heq : (fun i ↦ Papers.arxiv_2607_27057.restSecond f σ i (τ i)) =
      fun i ↦ f i fun s ↦ ![τ, σ] s i := by
    ext i
    rw [restSecond_apply]
    exact congrArg (f i) (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  rwa [heq]

/-- Fixing the last coordinate of an `(n + 1)`-ary polymorphism to `σ ∈ P` yields an `n`-ary
polymorphism. -/
theorem IsPolymorphism.restLast {n : ℕ} {f : ∀ i, (Fin (n + 1) → S i) → D i}
    (hf : IsPolymorphism P Q f) {σ : ∀ i, S i} (hσ : σ ∈ P) :
    IsPolymorphism P Q (Papers.arxiv_2607_27057.restLast f σ) := by
  rw [isPolymorphism_iff]
  intro x hx
  let x' : Fin (n + 1) → ∀ i, S i := Fin.snoc (α := fun _ ↦ ∀ i, S i) x σ
  have hx' : ∀ s, x' s ∈ P := fun s ↦ by
    cases s using Fin.lastCases with
    | last => simpa [x'] using hσ
    | cast j => simpa [x'] using hx j
  have hmem := (isPolymorphism_iff.mp hf) x' hx'
  have heq : (fun i ↦ Papers.arxiv_2607_27057.restLast f σ i (fun s ↦ x s i)) =
      fun i ↦ f i fun s ↦ x' s i := by
    ext i
    rw [restLast_apply]
    congr 1
    ext s
    cases s using Fin.lastCases with
    | last => simp [x']
    | cast j => simp [x']
  rwa [heq]

private theorem isPolymorphism_swapBinary_of {f : ∀ i, (Fin 2 → S i) → D i}
    (hf : IsPolymorphism P Q f) : IsPolymorphism P Q (swapBinary f) := by
  rw [isPolymorphism_iff]
  intro x hx
  have hmem := (isPolymorphism_iff.mp hf) ![x 1, x 0] (Fin.forall_fin_two.2 ⟨hx 1, hx 0⟩)
  have heq : (fun i ↦ swapBinary f i (fun s ↦ x s i)) =
      fun i ↦ f i fun s ↦ ![x 1, x 0] s i := by
    ext i
    rw [swapBinary_apply]
    exact congrArg (f i) (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  rwa [heq]

@[simp]
theorem isPolymorphism_swapBinary_iff {f : ∀ i, (Fin 2 → S i) → D i} :
    IsPolymorphism P Q (swapBinary f) ↔ IsPolymorphism P Q f :=
  ⟨fun h ↦ by simpa only [swapBinary_swapBinary] using isPolymorphism_swapBinary_of h,
    isPolymorphism_swapBinary_of⟩

private theorem isDictatorType_swapBinary_of {f : ∀ i, (Fin 2 → S i) → D i}
    (hf : IsDictatorType Φ f) : IsDictatorType Φ (swapBinary f) := by
  obtain ⟨s, φ, hφ, hs⟩ := isDictatorType_iff.mp hf
  refine isDictatorType_iff.mpr ⟨if s = 0 then 1 else 0, φ, hφ, fun i x ↦ ?_⟩
  rw [swapBinary_apply, hs]
  cases s using Fin.cases with
  | zero => rfl
  | succ s => rw [Fin.fin_one_eq_zero s]; rfl

@[simp]
theorem isDictatorType_swapBinary_iff {f : ∀ i, (Fin 2 → S i) → D i} :
    IsDictatorType Φ (swapBinary f) ↔ IsDictatorType Φ f :=
  ⟨fun h ↦ by simpa only [swapBinary_swapBinary] using isDictatorType_swapBinary_of h,
    isDictatorType_swapBinary_of⟩

private theorem isBoxType_swapBinary_of {f : ∀ i, (Fin 2 → S i) → D i}
    (hf : IsBoxType Q f) : IsBoxType Q (swapBinary f) := by
  rw [isBoxType_iff] at hf ⊢
  intro y hy
  refine hf y fun i ↦ ?_
  obtain ⟨x, hx⟩ := hy i
  exact ⟨![x 1, x 0], by simpa only [swapBinary_apply] using hx⟩

@[simp]
theorem isBoxType_swapBinary_iff {f : ∀ i, (Fin 2 → S i) → D i} :
    IsBoxType Q (swapBinary f) ↔ IsBoxType Q f :=
  ⟨fun h ↦ by simpa only [swapBinary_swapBinary] using isBoxType_swapBinary_of h,
    isBoxType_swapBinary_of⟩

@[simp]
theorem isBoxTrivial_swapBinary_iff {f : ∀ i, (Fin 2 → S i) → D i} :
    IsBoxTrivial Φ Q (swapBinary f) ↔ IsBoxTrivial Φ Q f := by
  rw [isBoxTrivial_iff, isBoxTrivial_iff, isDictatorType_swapBinary_iff, isBoxType_swapBinary_iff]

@[simp]
theorem restFirst_swapBinary (f : ∀ i, (Fin 2 → S i) → D i) (σ : ∀ i, S i) :
    restFirst (swapBinary f) σ = restSecond f σ := by
  ext i τ
  rw [restFirst_apply, swapBinary_apply, restSecond_apply]
  exact congrArg (f i) (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

@[simp]
theorem restSecond_swapBinary (f : ∀ i, (Fin 2 → S i) → D i) (σ : ∀ i, S i) :
    restSecond (swapBinary f) σ = restFirst f σ := by
  ext i τ
  rw [restSecond_apply, swapBinary_apply, restFirst_apply]
  exact congrArg (f i) (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

end Structural

/-! ### 5. Cardinality, Complement Helpers, and Generalized Upset Equivalence -/

section CardinalityAndComplement

/-- An arbitrary type `α` has `ENat.card α ≥ 2` iff `α` is nontrivial. -/
theorem two_le_enatCard_iff_nontrivial {α : Type*} : 2 ≤ ENat.card α ↔ Nontrivial α := by
  rw [← ENat.one_lt_card_iff_nontrivial]
  cases hc : ENat.card α with
  | top => simp [lt_top_iff_ne_top]
  | coe n => norm_cast

/-- An arbitrary type `α` has `ENat.card α ≥ 3` iff `2 < ENat.card α`. -/
theorem three_le_enatCard_iff_two_lt {α : Type*} : 3 ≤ ENat.card α ↔ 2 < ENat.card α := by
  cases hc : ENat.card α with
  | top => simp [lt_top_iff_ne_top]
  | coe n => norm_cast

/-- A type `α` has `ENat.card α = 2` iff any element `x : α` has a unique distinct element. -/
theorem enatCard_eq_two_iff_existsUnique_ne {α : Type*} (x : α) :
    ENat.card α = 2 ↔ ∃! y : α, y ≠ x := by
  rw [← Cardinal.toENat_mk, Cardinal.toENat_eq_ofNat, Cardinal.mk_eq_two_iff' x]

/-- In a two-element type `α` (`ENat.card α = 2`), the unique element distinct from `x`. -/
noncomputable def otherElem {α : Type*} (h : ENat.card α = 2) (x : α) : α :=
  ((enatCard_eq_two_iff_existsUnique_ne x).mp h).choose

@[simp]
theorem otherElem_ne {α : Type*} (h : ENat.card α = 2) (x : α) : otherElem h x ≠ x := by
  exact ((enatCard_eq_two_iff_existsUnique_ne x).mp h).choose_spec.1

/-- An element `x` equals `otherElem h y` iff `x ≠ y`. -/
theorem eq_otherElem_iff_ne {α : Type*} (h : ENat.card α = 2) {x y : α} :
    x = otherElem h y ↔ x ≠ y := by
  refine ⟨fun hxy ↦ hxy ▸ otherElem_ne h y, fun hxy ↦ ?_⟩
  exact ((enatCard_eq_two_iff_existsUnique_ne y).mp h).choose_spec.2 x hxy

/-- Every element `x` in a two-element type equals either `y` or `otherElem h y`. -/
theorem eq_or_eq_otherElem {α : Type*} (h : ENat.card α = 2) (x y : α) :
    x = y ∨ x = otherElem h y := by
  rw [eq_otherElem_iff_ne h]
  exact eq_or_ne x y

@[simp]
theorem otherElem_otherElem {α : Type*} (h : ENat.card α = 2) (x : α) :
    otherElem h (otherElem h x) = x :=
  ((eq_otherElem_iff_ne h).mpr (otherElem_ne h x).symm).symm

/-- Every bijection on a two-element type is an involution. -/
theorem bijective_comp_self_of_enatCard_eq_two {α : Type*} (h : ENat.card α = 2)
    {g : α → α} (hg : Function.Bijective g) (a : α) : g (g a) = a := by
  by_cases hga : g a = a
  · rw [hga, hga]
  · rcases eq_or_eq_otherElem h (g (g a)) a with h2 | h2
    · exact h2
    · have h1 : g a = otherElem h a := (eq_otherElem_iff_ne h).mpr hga
      exact absurd (hg.injective (h2.trans h1.symm)) hga

/-- Explicit coordinate-complement formulation of `HasGenUpsetObstruction P Q`. -/
theorem hasGenUpsetObstruction_iff_compl {ι : Type*} {S : ι → Type*}
    {P Q : Set (∀ i, S i)} :
    HasGenUpsetObstruction P Q ↔
      (∀ i, ENat.card (S i) = 2) ∧
        ∃ y ∈ P, ∃ yBar : ∀ i, S i, (∀ i, yBar i ≠ y i) ∧
          ∀ x ∈ Q, x ≠ y → ∀ (I : Set ι) (w : ∀ i, S i),
            (∀ i ∈ I, w i = yBar i) → (∀ i ∉ I, w i = x i) → w ∈ Q := by
  classical
  rw [hasGenUpsetObstruction_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hcard, y, hyP, hQ⟩
    refine ⟨hcard, y, hyP, fun i ↦ otherElem (hcard i) (y i),
      fun i ↦ otherElem_ne (hcard i) (y i), fun x hxQ hxy I w hwI hwnI ↦ ?_⟩
    refine hQ x hxQ hxy w fun i ↦ ?_
    by_cases hi : i ∈ I
    · exact Or.inr ((hwI i hi).symm ▸ otherElem_ne (hcard i) (y i))
    · exact Or.inl (hwnI i hi)
  · rintro ⟨hcard, y, hyP, yBar, hyBar, hQ⟩
    refine ⟨hcard, y, hyP, fun x hxQ hxy w hw ↦ ?_⟩
    refine hQ x hxQ hxy { i | w i ≠ x i } w (fun i hi ↦ ?_) (fun i hi ↦ ?_)
    · have hwy : w i ≠ y i := (hw i).resolve_left hi
      exact ((eq_otherElem_iff_ne (hcard i)).mpr hwy).trans
        ((eq_otherElem_iff_ne (hcard i)).mpr (hyBar i)).symm
    · exact not_not.mp hi

/-- If `P ⊆ Q` has full projections on a nonempty index type `ι` and `Q ≠ Set.univ`, then `ι`
has at least two distinct indices. -/
theorem nontrivial_index_of_proper_superset {ι : Type*} {S : ι → Type*}
    {P Q : Set (∀ i, S i)} [Nonempty ι] (hP : HasFullProjections P)
    (hPQ : P ⊆ Q) (hQ : Q ≠ Set.univ) : Nontrivial ι := by
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  apply hQ
  rw [Set.eq_univ_iff_forall]
  intro y
  obtain ⟨x, hxP, hxi⟩ := (hasFullProjections_iff.mp hP) i₀ (y i₀)
  have hyx : y = x := by
    ext j
    rw [Subsingleton.elim j i₀, hxi]
  exact hyx ▸ hPQ hxP

end CardinalityAndComplement

/-! ### 6. Preliminary Results -/

section Preliminary

variable {ι : Type*} {S D : ι → Type*} {Φ : Set (∀ i, S i → D i)}
  {P : Set (∀ i, S i)} {Q : Set (∀ i, D i)}

/-- Box-triviality is closed downwards: if `(P, Q)` is `Φ`-box-trivial for `n`, then it is
`Φ`-box-trivial for every `n' ≤ n`. -/
theorem isBoxTrivialFor_of_le {n n' : ℕ}
    (h : IsBoxTrivialFor Φ P Q n) (hle : n' ≤ n) : IsBoxTrivialFor Φ P Q n' := by
  rcases Nat.eq_zero_or_pos n' with rfl | hn'
  · exact isBoxTrivialFor_zero
  · rw [isBoxTrivialFor_iff]
    intro f hf
    let g : ∀ i, (Fin n → S i) → D i := fun i x ↦ f i (x ∘ Fin.castLE hle)
    have hg : IsPolymorphism P Q g := by
      rw [isPolymorphism_iff]
      intro x hx
      have hx' : ∀ s : Fin n', x (Fin.castLE hle s) ∈ P := fun s ↦ hx (Fin.castLE hle s)
      exact (isPolymorphism_iff.mp hf) (fun s ↦ x (Fin.castLE hle s)) hx'
    rcases isBoxTrivial_iff.mp ((isBoxTrivialFor_iff.mp h) g hg) with hdict | hbox
    · obtain ⟨s, φ, hφ, hs⟩ := isDictatorType_iff.mp hdict
      refine isBoxTrivial_iff.mpr (Or.inl (isDictatorType_iff.mpr ?_))
      by_cases hsn' : (s : ℕ) < n'
      · refine ⟨⟨s.1, hsn'⟩, φ, hφ, fun i x ↦ ?_⟩
        let xExt : Fin n → S i := fun t ↦
          if ht : (t : ℕ) < n' then x ⟨t.1, ht⟩ else x ⟨0, hn'⟩
        have hxExt : xExt ∘ Fin.castLE hle = x := by
          ext u
          simp [xExt, Fin.castLE]
        have hsVal : xExt s = x ⟨s.1, hsn'⟩ := by simp [xExt, hsn']
        calc
          f i x = g i xExt := by simp [g, hxExt]
          _ = φ i (xExt s) := hs i xExt
          _ = φ i (x ⟨s.1, hsn'⟩) := by rw [hsVal]
      · refine ⟨⟨0, hn'⟩, φ, hφ, fun i x ↦ ?_⟩
        let xExt : Fin n → S i := fun t ↦
          if ht : (t : ℕ) < n' then x ⟨t.1, ht⟩ else x ⟨0, hn'⟩
        have hxExt : xExt ∘ Fin.castLE hle = x := by
          ext u
          simp [xExt, Fin.castLE]
        have hsVal : xExt s = x ⟨0, hn'⟩ := by simp [xExt, hsn']
        calc
          f i x = g i xExt := by simp [g, hxExt]
          _ = φ i (xExt s) := hs i xExt
          _ = φ i (x ⟨0, hn'⟩) := by rw [hsVal]
    · refine isBoxTrivial_iff.mpr (Or.inr (isBoxType_iff.mpr fun y hy ↦ ?_))
      refine (isBoxType_iff.mp hbox) y fun i ↦ ?_
      obtain ⟨x, hx⟩ := hy i
      let xExt : Fin n → S i := fun t ↦
        if ht : (t : ℕ) < n' then x ⟨t.1, ht⟩ else x ⟨0, hn'⟩
      have hxExt : xExt ∘ Fin.castLE hle = x := by
        ext u
        simp [xExt, Fin.castLE]
      exact ⟨xExt, by simpa [g, hxExt] using hx⟩

/-- Restricting `Φ` to its members that are unary polymorphisms of `(P, Q)` preserves
`Φ`-box-triviality for every arity `n`. -/
theorem isBoxTrivialFor_iff_inter_polymorphisms {n : ℕ} :
    IsBoxTrivialFor Φ P Q n ↔
      IsBoxTrivialFor { φ ∈ Φ | IsUnaryPolymorphism P Q φ } P Q n := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono (Set.sep_subset _ _)⟩
  rw [isBoxTrivialFor_iff]
  intro f hf
  rcases isBoxTrivial_iff.mp ((isBoxTrivialFor_iff.mp h) f hf) with hdict | hbox
  · obtain ⟨s, φ, hφ, hs⟩ := isDictatorType_iff.mp hdict
    have hφPoly : IsUnaryPolymorphism P Q φ := by
      rw [isUnaryPolymorphism_iff]
      intro σ hσ
      have hmem := (isPolymorphism_iff.mp hf) (fun _ ↦ σ) fun _ ↦ hσ
      have heq : (fun i ↦ φ i (σ i)) = fun i ↦ f i (fun _ ↦ σ i) := by
        ext i
        exact (hs i (fun _ ↦ σ i)).symm
      rwa [heq]
    exact isBoxTrivial_iff.mpr (Or.inl (isDictatorType_iff.mpr ⟨s, φ, ⟨hφ, hφPoly⟩, hs⟩))
  · exact isBoxTrivial_iff.mpr (Or.inr hbox)

end Preliminary

end Papers.arxiv_2607_27057
