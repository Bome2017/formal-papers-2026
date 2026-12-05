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

public import PaperLib.Order.Lattice.InvolutionLattice
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.GaloisConnection.Basic
public import Mathlib.Order.Heyting.Basic
public import Mathlib.Order.Hom.Basic

/-!
# Generating a Logic Corresponding to a Finite Abstraction

This module formalizes Section 2 of *A proof-theoretic approach to abstract interpretation*
(`arXiv:2605.26591v1`). Given an abstract ordered algebra `(A, ≤, Op_A)` and a concretization
map `γ : A → Set Struct`, we construct the single-variable proof system `L_A` whose atomic
predicates correspond to elements of `A`, whose logical connectives are the operations preserved
by `γ`, and whose axioms encode the operation tables and order relation of `A`.

## Main declarations

* `Papers.«arxiv-2605.26591».Formula`: single-variable formulas built from atomic predicates
  `pred a` (`a ∈ A`) and unary/binary signature connectives.
* `Papers.«arxiv-2605.26591».Derives`: sequent derivability `φ ⊢ ψ` in `L_A`, together with
  derivable introduction and elimination rules for lattice, Heyting, co-Heyting, and involutive
  negation connectives.
* `Papers.«arxiv-2605.26591».soundness_concrete`: soundness of `L_A` with respect to the
  concretization `γ` (Section 2, Lemma 1).
* `Papers.«arxiv-2605.26591».lindenbaumOrderIso` and `lindenbaumSigAlgebra`: ordered
  `sig`-algebra isomorphism between `A` and the Lindenbaum–Tarski algebra of `L_A`
  (Section 2, Lemma 2).
* `Papers.«arxiv-2605.26591».completeness_concrete`: completeness of `L_A` with respect to `γ`
  when `γ` is an order embedding (Section 2, Lemma 3).
* `Papers.«arxiv-2605.26591».galoisConnection_injective_orderEmbedding` and
  `exists_finite_lattice_orderEmbedding_not_right_adjoint`: every injective right adjoint is an
  order embedding, while a finite bounded distributive lattice can order-embed into a powerset
  preserving `⊥, ⊤` without admitting a left adjoint, strictly strengthening Schmidt's
  Proposition 5.

## Source correspondence

* `main.tex` lines 289–332 (Section 2, items 1–6, Lemmas 1–3).
-/

public section

namespace Papers.arxiv_2605_26591

universe u v w s

/-- Variance polarity of an argument position of a logical connective: monotone (`pos`) or
antitone (`neg`). -/
inductive Polarity : Type
  | pos : Polarity
  | neg : Polarity
  deriving DecidableEq, Repr

/-- A signature of unary and binary logical connectives with specified argument polarities. -/
structure ConnectiveSignature : Type (max (v + 1) (w + 1)) where
  /-- Unary connective symbols. -/
  Unary : Type v
  /-- Binary connective symbols. -/
  Binary : Type w
  /-- Argument polarity of each unary connective. -/
  pol₁ : Unary → Polarity
  /-- Argument polarities of each binary connective. -/
  pol₂ : Binary → Polarity × Polarity

/-- Interpretation of a connective signature on an ordered carrier `α`. -/
structure SigAlgebra (sig : ConnectiveSignature.{v, w}) (α : Type u) [Preorder α] :
    Type (max u v w) where
  /-- Interpretation of unary connectives. -/
  op₁ : sig.Unary → α → α
  /-- Interpretation of binary connectives. -/
  op₂ : sig.Binary → α → α → α
  /-- Unary operations respect their declared polarity. -/
  respects_pol₁ : ∀ (u : sig.Unary) {x y : α},
    (match sig.pol₁ u with | .pos => x ≤ y | .neg => y ≤ x) → op₁ u x ≤ op₁ u y
  /-- Binary operations respect their first declared polarity. -/
  respects_pol₂_left : ∀ (b : sig.Binary) {x₁ y₁ : α} (z : α),
    (match (sig.pol₂ b).1 with | .pos => x₁ ≤ y₁ | .neg => y₁ ≤ x₁) →
      op₂ b x₁ z ≤ op₂ b y₁ z
  /-- Binary operations respect their second declared polarity. -/
  respects_pol₂_right : ∀ (b : sig.Binary) (z : α) {x₂ y₂ : α},
    (match (sig.pol₂ b).2 with | .pos => x₂ ≤ y₂ | .neg => y₂ ≤ x₂) →
      op₂ b z x₂ ≤ op₂ b z y₂

/-- Preservation of all connectives in `sig` by a map `γ : A → C` between `sig`-algebras. -/
structure PreservesSignature {sig : ConnectiveSignature.{v, w}}
    {A : Type u} [Preorder A] (algA : SigAlgebra sig A)
    {C : Type s} [Preorder C] (algC : SigAlgebra sig C)
    (γ : A → C) : Prop where
  /-- `γ` commutes with unary connectives. -/
  map_op₁ : ∀ (u : sig.Unary) (a : A), γ (algA.op₁ u a) = algC.op₁ u (γ a)
  /-- `γ` commutes with binary connectives. -/
  map_op₂ : ∀ (b : sig.Binary) (a₁ a₂ : A),
    γ (algA.op₂ b a₁ a₂) = algC.op₂ b (γ a₁) (γ a₂)

/-- Single-variable formulas `φ(x)` of the logic `L_A` corresponding to an abstract algebra `A`
and connective signature `sig` (Section 2, items 1–2). -/
inductive Formula (A : Type u) (sig : ConnectiveSignature.{v, w}) : Type (max u v w)
  | pred (a : A) : Formula A sig
  | app₁ (u : sig.Unary) (φ : Formula A sig) : Formula A sig
  | app₂ (b : sig.Binary) (φ ψ : Formula A sig) : Formula A sig

section Evaluation

variable {sig : ConnectiveSignature.{v, w}}

/-- Abstract valuation `⟦φ⟧_A ∈ A` interpreting each atomic predicate `a(x)` as `a`. -/
def evalAbstract {A : Type u} [Preorder A] (algA : SigAlgebra sig A) : Formula A sig → A
  | .pred a => a
  | .app₁ u φ => algA.op₁ u (evalAbstract algA φ)
  | .app₂ b φ ψ => algA.op₂ b (evalAbstract algA φ) (evalAbstract algA ψ)

@[simp]
theorem evalAbstract_pred {A : Type u} [Preorder A] (algA : SigAlgebra sig A) (a : A) :
    evalAbstract algA (.pred a) = a := by
  simp [evalAbstract]

@[simp]
theorem evalAbstract_app₁ {A : Type u} [Preorder A] (algA : SigAlgebra sig A)
    (u : sig.Unary) (φ : Formula A sig) :
    evalAbstract algA (.app₁ u φ) = algA.op₁ u (evalAbstract algA φ) := by
  simp [evalAbstract]

@[simp]
theorem evalAbstract_app₂ {A : Type u} [Preorder A] (algA : SigAlgebra sig A)
    (b : sig.Binary) (φ ψ : Formula A sig) :
    evalAbstract algA (.app₂ b φ ψ) =
      algA.op₂ b (evalAbstract algA φ) (evalAbstract algA ψ) := by
  simp [evalAbstract]

/-- Concrete valuation `⟦φ⟧_c ⊆ Struct` interpreting each atomic predicate `a(x)` as `γ a`. -/
def evalConcrete {A : Type u} {Struct : Type s} (algC : SigAlgebra sig (Set Struct))
    (γ : A → Set Struct) : Formula A sig → Set Struct
  | .pred a => γ a
  | .app₁ u φ => algC.op₁ u (evalConcrete algC γ φ)
  | .app₂ b φ ψ => algC.op₂ b (evalConcrete algC γ φ) (evalConcrete algC γ ψ)

@[simp]
theorem evalConcrete_pred {A : Type u} {Struct : Type s} (algC : SigAlgebra sig (Set Struct))
    (γ : A → Set Struct) (a : A) :
    evalConcrete algC γ (.pred a) = γ a := by
  simp [evalConcrete]

@[simp]
theorem evalConcrete_app₁ {A : Type u} {Struct : Type s} (algC : SigAlgebra sig (Set Struct))
    (γ : A → Set Struct) (u : sig.Unary) (φ : Formula A sig) :
    evalConcrete algC γ (.app₁ u φ) = algC.op₁ u (evalConcrete algC γ φ) := by
  simp [evalConcrete]

@[simp]
theorem evalConcrete_app₂ {A : Type u} {Struct : Type s} (algC : SigAlgebra sig (Set Struct))
    (γ : A → Set Struct) (b : sig.Binary) (φ ψ : Formula A sig) :
    evalConcrete algC γ (.app₂ b φ ψ) =
      algC.op₂ b (evalConcrete algC γ φ) (evalConcrete algC γ ψ) := by
  simp [evalConcrete]

/-- When `γ` preserves the signature connectives, concrete evaluation of any formula factors
through `γ` composed with abstract evaluation. -/
theorem evalConcrete_eq_gamma_evalAbstract {A : Type u} [Preorder A] {Struct : Type s}
    (algA : SigAlgebra sig A) (algC : SigAlgebra sig (Set Struct))
    {γ : A → Set Struct} (hγ : PreservesSignature algA algC γ) :
    ∀ φ : Formula A sig, evalConcrete algC γ φ = γ (evalAbstract algA φ)
  | .pred _ => by simp
  | .app₁ u φ => by
    simp [evalConcrete_eq_gamma_evalAbstract algA algC hγ φ, hγ.map_op₁]
  | .app₂ b φ ψ => by
    simp [evalConcrete_eq_gamma_evalAbstract algA algC hγ φ,
      evalConcrete_eq_gamma_evalAbstract algA algC hγ ψ, hγ.map_op₂]

end Evaluation

section ProofSystem

variable {A : Type u} [Preorder A] {sig : ConnectiveSignature.{v, w}}

/-- Sequent derivability `φ ⊢ ψ` in the generated logic `L_A` (Section 2, items 3–6). -/
inductive Derives (algA : SigAlgebra sig A) : Formula A sig → Formula A sig → Prop
  | refl (φ : Formula A sig) : Derives algA φ φ
  | trans {φ ψ χ : Formula A sig} :
      Derives algA φ ψ → Derives algA ψ χ → Derives algA φ χ
  | intro₁_pos (u : sig.Unary) (hpol : sig.pol₁ u = .pos) {φ ψ : Formula A sig} :
      Derives algA φ ψ → Derives algA (.app₁ u φ) (.app₁ u ψ)
  | intro₁_neg (u : sig.Unary) (hpol : sig.pol₁ u = .neg) {φ ψ : Formula A sig} :
      Derives algA ψ φ → Derives algA (.app₁ u φ) (.app₁ u ψ)
  | intro₂_left_pos (b : sig.Binary) (hpol : (sig.pol₂ b).1 = .pos)
      {φ₁ ψ₁ : Formula A sig} (χ : Formula A sig) :
      Derives algA φ₁ ψ₁ → Derives algA (.app₂ b φ₁ χ) (.app₂ b ψ₁ χ)
  | intro₂_left_neg (b : sig.Binary) (hpol : (sig.pol₂ b).1 = .neg)
      {φ₁ ψ₁ : Formula A sig} (χ : Formula A sig) :
      Derives algA ψ₁ φ₁ → Derives algA (.app₂ b φ₁ χ) (.app₂ b ψ₁ χ)
  | intro₂_right_pos (b : sig.Binary) (hpol : (sig.pol₂ b).2 = .pos)
      (χ : Formula A sig) {φ₂ ψ₂ : Formula A sig} :
      Derives algA φ₂ ψ₂ → Derives algA (.app₂ b χ φ₂) (.app₂ b χ ψ₂)
  | intro₂_right_neg (b : sig.Binary) (hpol : (sig.pol₂ b).2 = .neg)
      (χ : Formula A sig) {φ₂ ψ₂ : Formula A sig} :
      Derives algA ψ₂ φ₂ → Derives algA (.app₂ b χ φ₂) (.app₂ b χ ψ₂)
  | bin_table_mp (b : sig.Binary) (a₁ a₂ c : A) (h : algA.op₂ b a₁ a₂ = c) :
      Derives algA (.app₂ b (.pred a₁) (.pred a₂)) (.pred c)
  | bin_table_mpr (b : sig.Binary) (a₁ a₂ c : A) (h : algA.op₂ b a₁ a₂ = c) :
      Derives algA (.pred c) (.app₂ b (.pred a₁) (.pred a₂))
  | un_table_mp (u : sig.Unary) (a c : A) (h : algA.op₁ u a = c) :
      Derives algA (.app₁ u (.pred a)) (.pred c)
  | un_table_mpr (u : sig.Unary) (a c : A) (h : algA.op₁ u a = c) :
      Derives algA (.pred c) (.app₁ u (.pred a))
  | order_ax {a b : A} (h : a ≤ b) :
      Derives algA (.pred a) (.pred b)

/-- Mutual provability `φ ⊣⊢ ψ` in `L_A`. -/
def ProvEquiv (algA : SigAlgebra sig A) (φ ψ : Formula A sig) : Prop :=
  Derives algA φ ψ ∧ Derives algA ψ φ

theorem ProvEquiv.refl (algA : SigAlgebra sig A) (φ : Formula A sig) :
    ProvEquiv algA φ φ :=
  ⟨.refl φ, .refl φ⟩

theorem ProvEquiv.symm {algA : SigAlgebra sig A} {φ ψ : Formula A sig}
    (h : ProvEquiv algA φ ψ) : ProvEquiv algA ψ φ :=
  ⟨h.2, h.1⟩

theorem ProvEquiv.trans {algA : SigAlgebra sig A} {φ ψ χ : Formula A sig}
    (h₁ : ProvEquiv algA φ ψ) (h₂ : ProvEquiv algA ψ χ) : ProvEquiv algA φ χ :=
  ⟨.trans h₁.1 h₂.1, .trans h₂.2 h₁.2⟩

theorem Derives.congr₁ {algA : SigAlgebra sig A} (u : sig.Unary) {φ ψ : Formula A sig}
    (h : ProvEquiv algA φ ψ) : Derives algA (.app₁ u φ) (.app₁ u ψ) := by
  cases hpol : sig.pol₁ u with
  | pos => exact .intro₁_pos u hpol h.1
  | neg => exact .intro₁_neg u hpol h.2

theorem Derives.congr₂ {algA : SigAlgebra sig A} (b : sig.Binary)
    {φ₁ ψ₁ φ₂ ψ₂ : Formula A sig} (h₁ : ProvEquiv algA φ₁ ψ₁) (h₂ : ProvEquiv algA φ₂ ψ₂) :
    Derives algA (.app₂ b φ₁ φ₂) (.app₂ b ψ₁ ψ₂) := by
  refine Derives.trans (ψ := .app₂ b ψ₁ φ₂) ?_ ?_
  · cases hpol₁ : (sig.pol₂ b).1 with
    | pos => exact .intro₂_left_pos b hpol₁ φ₂ h₁.1
    | neg => exact .intro₂_left_neg b hpol₁ φ₂ h₁.2
  · cases hpol₂ : (sig.pol₂ b).2 with
    | pos => exact .intro₂_right_pos b hpol₂ ψ₁ h₂.1
    | neg => exact .intro₂_right_neg b hpol₂ ψ₁ h₂.2

/-- **Section 2, Lemma 1 (Concrete Soundness)**: if `γ : A → Set Struct` is monotone and
preserves the logical connectives of `sig`, then every derivable sequent `φ ⊢ ψ` in `L_A`
satisfies `⟦φ⟧_c ⊆ ⟦ψ⟧_c`. -/
theorem soundness_concrete {Struct : Type s}
    (algA : SigAlgebra sig A) (algC : SigAlgebra sig (Set Struct))
    {γ : A → Set Struct} (hmono : Monotone γ) (hpres : PreservesSignature algA algC γ)
    {φ ψ : Formula A sig} (hd : Derives algA φ ψ) :
    evalConcrete algC γ φ ⊆ evalConcrete algC γ ψ := by
  induction hd with
  | refl _ => exact Set.Subset.rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | intro₁_pos u hpol _ ih =>
    exact algC.respects_pol₁ u (by simpa [hpol] using ih)
  | intro₁_neg u hpol _ ih =>
    exact algC.respects_pol₁ u (by simpa [hpol] using ih)
  | intro₂_left_pos b hpol χ _ ih =>
    exact algC.respects_pol₂_left b (evalConcrete algC γ χ) (by simpa [hpol] using ih)
  | intro₂_left_neg b hpol χ _ ih =>
    exact algC.respects_pol₂_left b (evalConcrete algC γ χ) (by simpa [hpol] using ih)
  | intro₂_right_pos b hpol χ _ ih =>
    exact algC.respects_pol₂_right b (evalConcrete algC γ χ) (by simpa [hpol] using ih)
  | intro₂_right_neg b hpol χ _ ih =>
    exact algC.respects_pol₂_right b (evalConcrete algC γ χ) (by simpa [hpol] using ih)
  | bin_table_mp b a₁ a₂ c h =>
    simp [← h, hpres.map_op₂]
  | bin_table_mpr b a₁ a₂ c h =>
    simp [← h, hpres.map_op₂]
  | un_table_mp u a c h =>
    simp [← h, hpres.map_op₁]
  | un_table_mpr u a c h =>
    simp [← h, hpres.map_op₁]
  | order_ax h =>
    exact hmono h

/-- Soundness of `L_A` with respect to the abstract algebra `A` itself when each predicate
`c(x)` is interpreted as `c` (used in Section 2, Lemma 2). -/
theorem soundness_abstract (algA : SigAlgebra sig A)
    {φ ψ : Formula A sig} (hd : Derives algA φ ψ) :
    evalAbstract algA φ ≤ evalAbstract algA ψ := by
  induction hd with
  | refl _ => exact le_rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | intro₁_pos u hpol _ ih =>
    exact algA.respects_pol₁ u (by simpa [hpol] using ih)
  | intro₁_neg u hpol _ ih =>
    exact algA.respects_pol₁ u (by simpa [hpol] using ih)
  | intro₂_left_pos b hpol χ _ ih =>
    exact algA.respects_pol₂_left b (evalAbstract algA χ) (by simpa [hpol] using ih)
  | intro₂_left_neg b hpol χ _ ih =>
    exact algA.respects_pol₂_left b (evalAbstract algA χ) (by simpa [hpol] using ih)
  | intro₂_right_pos b hpol χ _ ih =>
    exact algA.respects_pol₂_right b (evalAbstract algA χ) (by simpa [hpol] using ih)
  | intro₂_right_neg b hpol χ _ ih =>
    exact algA.respects_pol₂_right b (evalAbstract algA χ) (by simpa [hpol] using ih)
  | bin_table_mp b a₁ a₂ c h =>
    simp [h]
  | bin_table_mpr b a₁ a₂ c h =>
    simp [h]
  | un_table_mp u a c h =>
    simp [h]
  | un_table_mpr u a c h =>
    simp [h]
  | order_ax h =>
    exact h

/-- Every formula `φ` in `L_A` is provably equivalent to the atomic predicate corresponding to
its abstract value `evalAbstract algA φ` (Section 2, proof of Lemma 2). -/
theorem provEquiv_pred_evalAbstract (algA : SigAlgebra sig A) :
    ∀ φ : Formula A sig, ProvEquiv algA φ (.pred (evalAbstract algA φ))
  | .pred a => ProvEquiv.refl algA (.pred a)
  | .app₁ u φ => by
    have ih := provEquiv_pred_evalAbstract algA φ
    refine ⟨.trans (Derives.congr₁ u ih) (.un_table_mp u _ _ rfl),
      .trans (.un_table_mpr u _ _ rfl) (Derives.congr₁ u ih.symm)⟩
  | .app₂ b φ ψ => by
    have ih₁ := provEquiv_pred_evalAbstract algA φ
    have ih₂ := provEquiv_pred_evalAbstract algA ψ
    refine ⟨.trans (Derives.congr₂ b ih₁ ih₂) (.bin_table_mp b _ _ _ rfl),
      .trans (.bin_table_mpr b _ _ _ rfl) (Derives.congr₂ b ih₁.symm ih₂.symm)⟩

/-- **Section 2, Lemma 3 (Atomic Completeness)**: if `γ : A ↪o Set Struct` is an order
embedding, then `γ a ⊆ γ b` implies `a(x) ⊢ b(x)` is derivable in `L_A`. -/
theorem completeness_pred_concrete {Struct : Type s} (algA : SigAlgebra sig A)
    (γ : A ↪o Set Struct) {a b : A} (hsub : γ a ⊆ γ b) :
    Derives algA (.pred a) (.pred b) :=
  .order_ax (γ.le_iff_le.mp hsub)

/-- **Section 2, Lemma 3 (General Formula Completeness)**: if `γ : A ↪o Set Struct` is an
order embedding preserving `sig`, then `⟦φ⟧_c ⊆ ⟦ψ⟧_c` implies `φ ⊢ ψ` for all formulas `φ, ψ`. -/
theorem completeness_concrete {Struct : Type s}
    (algA : SigAlgebra sig A) (algC : SigAlgebra sig (Set Struct))
    (γ : A ↪o Set Struct) (hpres : PreservesSignature algA algC γ)
    {φ ψ : Formula A sig} (hsub : evalConcrete algC γ φ ⊆ evalConcrete algC γ ψ) :
    Derives algA φ ψ := by
  rw [evalConcrete_eq_gamma_evalAbstract algA algC hpres,
    evalConcrete_eq_gamma_evalAbstract algA algC hpres] at hsub
  have hle : evalAbstract algA φ ≤ evalAbstract algA ψ := γ.le_iff_le.mp hsub
  have hφ := (provEquiv_pred_evalAbstract algA φ).1
  have hψ := (provEquiv_pred_evalAbstract algA ψ).2
  exact .trans hφ (.trans (.order_ax hle) hψ)

/-- **Section 2, Item 3 (Derivable Meet Introduction/Elimination)**: when `algA` interprets a
binary connective `land` as lattice meet `⊓`, the left/right elimination and introduction rules
are derivable in `L_A`. -/
theorem derives_meet_elim_left {L : Type u} [Lattice L] (algA : SigAlgebra sig L)
    (land : sig.Binary) (hland : ∀ a b, algA.op₂ land a b = a ⊓ b)
    (φ ψ : Formula L sig) : Derives algA (.app₂ land φ ψ) φ := by
  have h1 := (provEquiv_pred_evalAbstract algA (.app₂ land φ ψ)).1
  have h2 := (provEquiv_pred_evalAbstract algA φ).2
  have hle : evalAbstract algA (.app₂ land φ ψ) ≤ evalAbstract algA φ := by
    simp [hland]
  exact .trans h1 (.trans (.order_ax hle) h2)

theorem derives_meet_elim_right {L : Type u} [Lattice L] (algA : SigAlgebra sig L)
    (land : sig.Binary) (hland : ∀ a b, algA.op₂ land a b = a ⊓ b)
    (φ ψ : Formula L sig) : Derives algA (.app₂ land φ ψ) ψ := by
  have h1 := (provEquiv_pred_evalAbstract algA (.app₂ land φ ψ)).1
  have h2 := (provEquiv_pred_evalAbstract algA ψ).2
  have hle : evalAbstract algA (.app₂ land φ ψ) ≤ evalAbstract algA ψ := by
    simp [hland]
  exact .trans h1 (.trans (.order_ax hle) h2)

theorem derives_meet_intro {L : Type u} [Lattice L] (algA : SigAlgebra sig L)
    (land : sig.Binary) (hland : ∀ a b, algA.op₂ land a b = a ⊓ b)
    {χ φ ψ : Formula L sig} (hφ : Derives algA χ φ) (hψ : Derives algA χ ψ) :
    Derives algA χ (.app₂ land φ ψ) := by
  have hle : evalAbstract algA χ ≤ evalAbstract algA (.app₂ land φ ψ) := by
    simp only [evalAbstract_app₂, hland]
    exact le_inf (soundness_abstract algA hφ) (soundness_abstract algA hψ)
  exact .trans (provEquiv_pred_evalAbstract algA χ).1
    (.trans (.order_ax hle) (provEquiv_pred_evalAbstract algA _).2)

/-- **Section 2, Item 3 (Derivable Join Introduction/Elimination)**: when `algA` interprets a
binary connective `lor` as lattice join `⊔`, the introduction and elimination rules are derivable
in `L_A`. -/
theorem derives_join_intro_left {L : Type u} [Lattice L] (algA : SigAlgebra sig L)
    (lor : sig.Binary) (hlor : ∀ a b, algA.op₂ lor a b = a ⊔ b)
    (φ ψ : Formula L sig) : Derives algA φ (.app₂ lor φ ψ) := by
  have hle : evalAbstract algA φ ≤ evalAbstract algA (.app₂ lor φ ψ) := by
    simp [hlor]
  exact .trans (provEquiv_pred_evalAbstract algA φ).1
    (.trans (.order_ax hle) (provEquiv_pred_evalAbstract algA _).2)

theorem derives_join_intro_right {L : Type u} [Lattice L] (algA : SigAlgebra sig L)
    (lor : sig.Binary) (hlor : ∀ a b, algA.op₂ lor a b = a ⊔ b)
    (φ ψ : Formula L sig) : Derives algA ψ (.app₂ lor φ ψ) := by
  have hle : evalAbstract algA ψ ≤ evalAbstract algA (.app₂ lor φ ψ) := by
    simp [hlor]
  exact .trans (provEquiv_pred_evalAbstract algA ψ).1
    (.trans (.order_ax hle) (provEquiv_pred_evalAbstract algA _).2)

theorem derives_join_elim {L : Type u} [Lattice L] (algA : SigAlgebra sig L)
    (lor : sig.Binary) (hlor : ∀ a b, algA.op₂ lor a b = a ⊔ b)
    {φ ψ χ : Formula L sig} (hφ : Derives algA φ χ) (hψ : Derives algA ψ χ) :
    Derives algA (.app₂ lor φ ψ) χ := by
  have hle : evalAbstract algA (.app₂ lor φ ψ) ≤ evalAbstract algA χ := by
    simp only [evalAbstract_app₂, hlor]
    exact sup_le (soundness_abstract algA hφ) (soundness_abstract algA hψ)
  exact .trans (provEquiv_pred_evalAbstract algA _).1
    (.trans (.order_ax hle) (provEquiv_pred_evalAbstract algA χ).2)

/-- **Section 2, Item 3 (Derivable Heyting Implication Residuation)**: `φ ∧ ψ ⊢ χ ↔ φ ⊢ ψ → χ`. -/
theorem derives_himp_iff {H : Type u} [HeytingAlgebra H] (algA : SigAlgebra sig H)
    (land imp : sig.Binary)
    (hland : ∀ a b, algA.op₂ land a b = a ⊓ b) (himp : ∀ a b, algA.op₂ imp a b = a ⇨ b)
    (φ ψ χ : Formula H sig) :
    Derives algA (.app₂ land φ ψ) χ ↔ Derives algA φ (.app₂ imp ψ χ) := by
  constructor
  · intro h
    have hle : evalAbstract algA φ ≤ evalAbstract algA (.app₂ imp ψ χ) := by
      have hs := soundness_abstract algA h
      simp only [evalAbstract_app₂, hland, himp] at hs ⊢
      exact le_himp_iff.mpr (by simpa [inf_comm] using hs)
    exact .trans (provEquiv_pred_evalAbstract algA φ).1
      (.trans (.order_ax hle) (provEquiv_pred_evalAbstract algA _).2)
  · intro h
    have hle : evalAbstract algA (.app₂ land φ ψ) ≤ evalAbstract algA χ := by
      have hs := soundness_abstract algA h
      simp only [evalAbstract_app₂, hland, himp] at hs ⊢
      simpa [inf_comm] using le_himp_iff.mp hs
    exact .trans (provEquiv_pred_evalAbstract algA _).1
      (.trans (.order_ax hle) (provEquiv_pred_evalAbstract algA χ).2)

/-- **Section 2, Item 3 (Derivable Co-Heyting Co-Implication Residuation)**:
`φ \ ψ ⊢ χ ↔ φ ⊢ ψ ∨ χ`. -/
theorem derives_sdiff_iff {C : Type u} [CoheytingAlgebra C] (algA : SigAlgebra sig C)
    (lor coimp : sig.Binary)
    (hlor : ∀ a b, algA.op₂ lor a b = a ⊔ b) (hcoimp : ∀ a b, algA.op₂ coimp a b = a \ b)
    (φ ψ χ : Formula C sig) :
    Derives algA (.app₂ coimp φ ψ) χ ↔ Derives algA φ (.app₂ lor ψ χ) := by
  constructor
  · intro h
    have hle : evalAbstract algA φ ≤ evalAbstract algA (.app₂ lor ψ χ) := by
      have hs := soundness_abstract algA h
      simp only [evalAbstract_app₂, hlor, hcoimp] at hs ⊢
      simpa [sup_comm] using sdiff_le_iff.mp hs
    exact .trans (provEquiv_pred_evalAbstract algA φ).1
      (.trans (.order_ax hle) (provEquiv_pred_evalAbstract algA _).2)
  · intro h
    have hle : evalAbstract algA (.app₂ coimp φ ψ) ≤ evalAbstract algA χ := by
      have hs := soundness_abstract algA h
      simp only [evalAbstract_app₂, hlor, hcoimp] at hs ⊢
      exact sdiff_le_iff.mpr (by simpa [sup_comm] using hs)
    exact .trans (provEquiv_pred_evalAbstract algA _).1
      (.trans (.order_ax hle) (provEquiv_pred_evalAbstract algA χ).2)

/-- **Section 2, Item 3 (Derivable Involution Laws for Negation)**: when `algA` interprets a unary
connective `neg` as `InvolutionLattice.inv`, contraposition and double-negation equivalence are
derivable in `L_A`. -/
theorem derives_inv_contrapos {L : Type u} [InvolutionLattice L] (algA : SigAlgebra sig L)
    (neg : sig.Unary) (hneg : ∀ a, algA.op₁ neg a = InvolutionLattice.inv a)
    {φ ψ : Formula L sig} (h : Derives algA φ ψ) :
    Derives algA (.app₁ neg ψ) (.app₁ neg φ) := by
  have hle : evalAbstract algA (.app₁ neg ψ) ≤ evalAbstract algA (.app₁ neg φ) := by
    simp only [evalAbstract_app₁, hneg]
    exact InvolutionLattice.inv_antitone (soundness_abstract algA h)
  exact .trans (provEquiv_pred_evalAbstract algA _).1
    (.trans (.order_ax hle) (provEquiv_pred_evalAbstract algA _).2)

theorem provEquiv_inv_inv {L : Type u} [InvolutionLattice L] (algA : SigAlgebra sig L)
    (neg : sig.Unary) (hneg : ∀ a, algA.op₁ neg a = InvolutionLattice.inv a)
    (φ : Formula L sig) : ProvEquiv algA (.app₁ neg (.app₁ neg φ)) φ := by
  have heq : evalAbstract algA (.app₁ neg (.app₁ neg φ)) = evalAbstract algA φ := by
    simp [hneg, InvolutionLattice.inv_inv]
  refine ⟨.trans (provEquiv_pred_evalAbstract algA _).1
      (.trans (.order_ax heq.le) (provEquiv_pred_evalAbstract algA φ).2),
    .trans (provEquiv_pred_evalAbstract algA φ).1
      (.trans (.order_ax heq.ge) (provEquiv_pred_evalAbstract algA _).2)⟩

end ProofSystem

section LindenbaumAlgebra

variable {A : Type u} [PartialOrder A] {sig : ConnectiveSignature.{v, w}}

/-- The setoid of mutual provability `φ ⊣⊢ ψ` on formulas of `L_A`. -/
def lindenbaumSetoid (algA : SigAlgebra sig A) : Setoid (Formula A sig) where
  r := ProvEquiv algA
  iseqv := ⟨ProvEquiv.refl algA, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- The Lindenbaum–Tarski algebra `𝕃` of `L_A` (Section 2, Lemma 2). -/
abbrev Lindenbaum (algA : SigAlgebra sig A) : Type (max u v w) :=
  Quotient (lindenbaumSetoid algA)

/-- Canonical projection `[φ]` of a formula `φ` into the Lindenbaum–Tarski algebra `𝕃`. -/
def lindenbaumMk (algA : SigAlgebra sig A) (φ : Formula A sig) : Lindenbaum algA :=
  Quotient.mk (lindenbaumSetoid algA) φ

/-- Sequent order induced on the Lindenbaum–Tarski algebra `𝕃`. -/
def lindenbaumLe (algA : SigAlgebra sig A) : Lindenbaum algA → Lindenbaum algA → Prop :=
  Quotient.lift₂ (Derives algA) fun _ _ _ _ h₁ h₂ =>
    propext ⟨fun d => .trans h₁.2 (.trans d h₂.1), fun d => .trans h₁.1 (.trans d h₂.2)⟩

instance instPartialOrderLindenbaum (algA : SigAlgebra sig A) :
    PartialOrder (Lindenbaum algA) where
  le := lindenbaumLe algA
  le_refl x := by
    refine Quotient.inductionOn x fun φ => ?_
    exact Derives.refl φ
  le_trans x y z := by
    refine Quotient.inductionOn₃ x y z fun _ _ _ h₁ h₂ => ?_
    exact Derives.trans h₁ h₂
  le_antisymm x y := by
    refine Quotient.inductionOn₂ x y fun _ _ h₁ h₂ => ?_
    exact Quotient.sound ⟨h₁, h₂⟩

/-- Unary connective induced on the Lindenbaum–Tarski algebra `𝕃`. -/
def lindenbaumOp₁ (algA : SigAlgebra sig A) (u : sig.Unary) :
    Lindenbaum algA → Lindenbaum algA :=
  Quotient.lift (fun φ => lindenbaumMk algA (.app₁ u φ)) fun _ _ h =>
    Quotient.sound ⟨Derives.congr₁ u h, Derives.congr₁ u h.symm⟩

/-- Binary connective induced on the Lindenbaum–Tarski algebra `𝕃`. -/
def lindenbaumOp₂ (algA : SigAlgebra sig A) (b : sig.Binary) :
    Lindenbaum algA → Lindenbaum algA → Lindenbaum algA :=
  Quotient.lift₂ (fun φ ψ => lindenbaumMk algA (.app₂ b φ ψ)) fun _ _ _ _ h₁ h₂ =>
    Quotient.sound ⟨Derives.congr₂ b h₁ h₂, Derives.congr₂ b h₁.symm h₂.symm⟩

/-- The Lindenbaum–Tarski algebra `𝕃` equipped with the induced `sig`-algebra operations
(Section 2, Lemma 2). -/
def lindenbaumSigAlgebra (algA : SigAlgebra sig A) : SigAlgebra sig (Lindenbaum algA) where
  op₁ := lindenbaumOp₁ algA
  op₂ := lindenbaumOp₂ algA
  respects_pol₁ u x y h := by
    refine Quotient.inductionOn₂ x y (fun φ ψ h => ?_) h
    cases hpol : sig.pol₁ u with
    | pos =>
      rw [hpol] at h
      exact .intro₁_pos u hpol h
    | neg =>
      rw [hpol] at h
      exact .intro₁_neg u hpol h
  respects_pol₂_left b x₁ y₁ z h := by
    refine Quotient.inductionOn₃ x₁ y₁ z (fun φ₁ ψ₁ χ h => ?_) h
    cases hpol : (sig.pol₂ b).1 with
    | pos =>
      rw [hpol] at h
      exact .intro₂_left_pos b hpol χ h
    | neg =>
      rw [hpol] at h
      exact .intro₂_left_neg b hpol χ h
  respects_pol₂_right b z x₂ y₂ h := by
    refine Quotient.inductionOn₃ z x₂ y₂ (fun χ φ₂ ψ₂ h => ?_) h
    cases hpol : (sig.pol₂ b).2 with
    | pos =>
      rw [hpol] at h
      exact .intro₂_right_pos b hpol χ h
    | neg =>
      rw [hpol] at h
      exact .intro₂_right_neg b hpol χ h

/-- **Section 2, Lemma 2 (Order-Isomorphism with Lindenbaum–Tarski Algebra)**: the canonical map
`e : A → 𝕃` given by `e(a) = [a(x)]` is an order isomorphism between `A` and `𝕃`. -/
def lindenbaumOrderIso (algA : SigAlgebra sig A) : A ≃o Lindenbaum algA where
  toFun a := lindenbaumMk algA (.pred a)
  invFun := Quotient.lift (evalAbstract algA) fun _ _ h =>
    le_antisymm (soundness_abstract algA h.1) (soundness_abstract algA h.2)
  left_inv _ := rfl
  right_inv x := Quotient.inductionOn x fun φ =>
    Quotient.sound (provEquiv_pred_evalAbstract algA φ).symm
  map_rel_iff' :=
    ⟨fun h => soundness_abstract algA h, fun h => Derives.order_ax h⟩

@[simp]
theorem lindenbaumOrderIso_apply (algA : SigAlgebra sig A) (a : A) :
    lindenbaumOrderIso algA a = lindenbaumMk algA (.pred a) := by
  simp only [lindenbaumOrderIso]
  rfl

@[simp]
theorem lindenbaumOrderIso_symm_mk (algA : SigAlgebra sig A) (φ : Formula A sig) :
    (lindenbaumOrderIso algA).symm (lindenbaumMk algA φ) = evalAbstract algA φ := by
  simp [lindenbaumOrderIso, lindenbaumMk]

/-- `lindenbaumOrderIso` commutes with every unary connective of `sig` (Section 2, Lemma 2). -/
theorem lindenbaumOrderIso_map_op₁ (algA : SigAlgebra sig A) (u : sig.Unary) (a : A) :
    lindenbaumOrderIso algA (algA.op₁ u a) =
      lindenbaumOp₁ algA u (lindenbaumOrderIso algA a) :=
  Quotient.sound ⟨.un_table_mpr u a _ rfl, .un_table_mp u a _ rfl⟩

/-- `lindenbaumOrderIso` commutes with every binary connective of `sig` (Section 2, Lemma 2). -/
theorem lindenbaumOrderIso_map_op₂ (algA : SigAlgebra sig A) (b : sig.Binary) (a₁ a₂ : A) :
    lindenbaumOrderIso algA (algA.op₂ b a₁ a₂) =
      lindenbaumOp₂ algA b (lindenbaumOrderIso algA a₁) (lindenbaumOrderIso algA a₂) :=
  Quotient.sound ⟨.bin_table_mpr b a₁ a₂ _ rfl, .bin_table_mp b a₁ a₂ _ rfl⟩

/-- **Section 2, Lemma 2 (Algebra Isomorphism)**: `lindenbaumOrderIso` preserves all operations of
`sig`, making `A ≃o 𝕃` an isomorphism of ordered `sig`-algebras. -/
theorem lindenbaumOrderIso_preservesSignature (algA : SigAlgebra sig A) :
    PreservesSignature algA (lindenbaumSigAlgebra algA) (lindenbaumOrderIso algA) where
  map_op₁ := lindenbaumOrderIso_map_op₁ algA
  map_op₂ := lindenbaumOrderIso_map_op₂ algA

theorem lindenbaumOrderIso_symm_preservesSignature (algA : SigAlgebra sig A) :
    PreservesSignature (lindenbaumSigAlgebra algA) algA (lindenbaumOrderIso algA).symm where
  map_op₁ u x := by
    refine Quotient.inductionOn x fun φ => ?_
    change evalAbstract algA (.app₁ u φ) = algA.op₁ u (evalAbstract algA φ)
    rfl
  map_op₂ b x y := by
    refine Quotient.inductionOn₂ x y fun φ ψ => ?_
    change evalAbstract algA (.app₂ b φ ψ) = algA.op₂ b (evalAbstract algA φ) (evalAbstract algA ψ)
    rfl

end LindenbaumAlgebra

section RemarksAndStrengthening

/-- **Section 2, Item 1 Remark**: every finite bounded distributive lattice carries a canonical
bi-Heyting algebra structure (providing both implication `⇨` and co-implication `\`). -/
noncomputable abbrev finiteDistribLatticeBiheytingAlgebra (A : Type u)
    [DistribLattice A] [BoundedOrder A] [Fintype A] : BiheytingAlgebra A :=
  (Fintype.toCompleteDistribLattice A).toBiheytingAlgebra

/-- Every finite nonempty distributive lattice automatically admits top and bottom bounds and
hence a canonical bi-Heyting algebra structure (`main.tex` line 294). -/
noncomputable abbrev finiteNonemptyDistribLatticeBiheytingAlgebra (A : Type u)
    [DistribLattice A] [Nonempty A] [Fintype A] : BiheytingAlgebra A :=
  let _ : OrderTop A := Fintype.toOrderTop A
  let _ : OrderBot A := Fintype.toOrderBot A
  let _ : BoundedOrder A := {}
  (Fintype.toCompleteDistribLattice A).toBiheytingAlgebra

/-- **Section 2, Remark on Schmidt (2008) Proposition 5**: if `γ : A → B` is an injective right
adjoint in a Galois connection `α ⊣ γ`, then `γ` is an order embedding. -/
def galoisConnection_injective_orderEmbedding {A : Type u} {B : Type v}
    [PartialOrder A] [PartialOrder B] {α : B → A} {γ : A → B}
    (gc : GaloisConnection α γ) (hinj : Function.Injective γ) : A ↪o B where
  toFun := γ
  inj' := hinj
  map_rel_iff' {a b} := by
    change γ a ≤ γ b ↔ a ≤ b
    have hgi : GaloisInsertion α γ := gc.toGaloisInsertion fun x => by
      have h1 : γ (α (γ x)) ≤ γ x := gc.monotone_u (gc.l_u_le x)
      have h2 : γ x ≤ γ (α (γ x)) := gc.le_u_l (γ x)
      exact (hinj (le_antisymm h1 h2)).ge
    rw [← gc.le_iff_le, hgi.l_u_eq]

/-- Strictness of the strengthening over Schmidt (2008) Proposition 5 on an actual finite
bounded distributive lattice concretized into a powerset: `γ : DeMorganDiamond ↪o Set (Fin 3)`
preserves `⊥` and `⊤`, is an order embedding, and admits no left adjoint `α` (since it fails to
preserve binary meet). -/
theorem exists_finite_lattice_orderEmbedding_not_right_adjoint :
    ∃ (A : Type) (_ : DistribLattice A) (_ : BoundedOrder A) (_ : Fintype A)
      (Struct : Type) (γ : A ↪o Set Struct),
      γ ⊥ = ∅ ∧ γ ⊤ = Set.univ ∧ ¬ ∃ α : Set Struct → A, GaloisConnection α γ := by
  let f : DeMorganDiamond → Set (Fin 3) := fun x =>
    {i : Fin 3 | (x.fst = true ∧ i.val ≤ 1) ∨ (x.snd = true ∧ 1 ≤ i.val)}
  have hf_le : ∀ x y : DeMorganDiamond, f x ⊆ f y ↔ x ≤ y := by
    rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    constructor
    · intro hsub
      refine ⟨?_, ?_⟩
      · cases x₁ with
        | false => exact Bool.false_le _
        | true =>
          have h0 : (0 : Fin 3) ∈ f ⟨true, x₂⟩ := Or.inl ⟨rfl, by omega⟩
          rcases hsub h0 with ⟨hy1, _⟩ | ⟨_, hge⟩
          · exact hy1.ge
          · omega
      · cases x₂ with
        | false => exact Bool.false_le _
        | true =>
          have h2 : (2 : Fin 3) ∈ f ⟨x₁, true⟩ := Or.inr ⟨rfl, by omega⟩
          rcases hsub h2 with ⟨_, hle⟩ | ⟨hy2, _⟩
          · omega
          · exact hy2.ge
    · rintro ⟨h1, h2⟩ i hi
      rcases hi with ⟨hx1, hle⟩ | ⟨hx2, hge⟩
      · left; exact ⟨Bool.eq_true_of_true_le (hx1 ▸ h1), hle⟩
      · right; exact ⟨Bool.eq_true_of_true_le (hx2 ▸ h2), hge⟩
  have hf_inj : Function.Injective f := fun x y hxy =>
    le_antisymm ((hf_le x y).mp hxy.subset) ((hf_le y x).mp hxy.superset)
  let γ : DeMorganDiamond ↪o Set (Fin 3) :=
    { toFun := f, inj' := hf_inj, map_rel_iff' := @hf_le }
  let instFin : Fintype DeMorganDiamond :=
    Fintype.ofEquiv (Bool × Bool)
      { toFun := fun p => ⟨p.1, p.2⟩, invFun := fun d => (d.fst, d.snd),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hbot : γ ⊥ = ∅ := by
    ext i
    change i ∈ f ⟨false, false⟩ ↔ False
    simp [f]
  have htop : γ ⊤ = Set.univ := by
    ext i
    change i ∈ f ⟨true, true⟩ ↔ True
    simp only [f, Set.mem_ofPred_eq, true_and, iff_true]
    omega
  refine ⟨DeMorganDiamond, inferInstance, inferInstance, instFin, Fin 3, γ, hbot, htop, ?_⟩
  rintro ⟨α, hgc⟩
  have hinf := hgc.u_inf (b₁ := (⟨true, false⟩ : DeMorganDiamond)) (b₂ := ⟨false, true⟩)
  have hmem : (1 : Fin 3) ∈ γ (⟨true, false⟩ ⊓ ⟨false, true⟩) := by
    rw [hinf]
    exact ⟨Or.inl ⟨rfl, by omega⟩, Or.inr ⟨rfl, by omega⟩⟩
  have hbot' : (⟨true, false⟩ : DeMorganDiamond) ⊓ ⟨false, true⟩ = ⊥ := rfl
  rw [hbot', hbot] at hmem
  exact hmem

/-- General poset form of the strictness strengthening over Schmidt (2008) Proposition 5. -/
theorem exists_orderEmbedding_not_right_adjoint :
    ∃ (A B : Type) (_ : PartialOrder A) (_ : PartialOrder B) (γ : A ↪o B),
      ¬ ∃ α : B → A, GaloisConnection α γ := by
  rcases exists_finite_lattice_orderEmbedding_not_right_adjoint with
    ⟨A, _, _, _, Struct, γ, _, _, hno⟩
  exact ⟨A, Set Struct, inferInstance, inferInstance, γ, hno⟩

/-- Joint non-vacuity check on a concrete finite distributive (bi-Heyting) abstraction: the
4-element parity lattice `Bool × Bool` (`⊥`, `Even`, `Odd`, `⊤`) order-embeds into `Set ℤ` while
preserving `⊥`, `⊤`, and all bi-Heyting connectives (`⊓, ⊔, ⇨, \`). -/
theorem finite_biheyting_abstraction_inhabited :
    ∃ (A : Type) (_ : DistribLattice A) (_ : BoundedOrder A) (_ : Fintype A)
      (γ : A ↪o Set ℤ),
      γ ⊥ = ∅ ∧ γ ⊤ = Set.univ ∧
      (∀ a b, γ (a ⊓ b) = γ a ∩ γ b) ∧ (∀ a b, γ (a ⊔ b) = γ a ∪ γ b) ∧
      (let _ := finiteDistribLatticeBiheytingAlgebra A
       (∀ a b, γ (a ⇨ b) = γ a ⇨ γ b) ∧ (∀ a b, γ (a \ b) = γ a \ γ b)) := by
  let γf : Bool × Bool → Set ℤ := fun p =>
    {z : ℤ | (p.1 = true ∧ z % 2 = 0) ∨ (p.2 = true ∧ z % 2 = 1)}
  have hle : ∀ a b : Bool × Bool, γf a ⊆ γf b ↔ a ≤ b := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    constructor
    · intro hsub
      refine ⟨?_, ?_⟩
      · cases a₁ with
        | false => exact Bool.false_le _
        | true =>
          have h0 : (0 : ℤ) ∈ γf (true, a₂) := Or.inl ⟨rfl, rfl⟩
          rcases hsub h0 with ⟨hb1, _⟩ | ⟨_, hodd⟩
          · exact hb1.ge
          · omega
      · cases a₂ with
        | false => exact Bool.false_le _
        | true =>
          have h1 : (1 : ℤ) ∈ γf (a₁, true) := Or.inr ⟨rfl, rfl⟩
          rcases hsub h1 with ⟨_, hev⟩ | ⟨hb2, _⟩
          · omega
          · exact hb2.ge
    · rintro ⟨h1, h2⟩ z hz
      rcases hz with ⟨ha1, hev⟩ | ⟨ha2, hodd⟩
      · left; exact ⟨Bool.eq_true_of_true_le (ha1 ▸ h1), hev⟩
      · right; exact ⟨Bool.eq_true_of_true_le (ha2 ▸ h2), hodd⟩
  let γ : Bool × Bool ↪o Set ℤ :=
    { toFun := γf
      inj' := fun a b hab => le_antisymm ((hle a b).mp hab.subset) ((hle b a).mp hab.superset)
      map_rel_iff' := @hle }
  have hbot : γ ⊥ = ∅ := by
    ext z
    change z ∈ γf (false, false) ↔ False
    simp [γf]
  have htop : γ ⊤ = Set.univ := by
    ext z
    change z ∈ γf (true, true) ↔ True
    simp only [γf, Set.mem_ofPred_eq, true_and, iff_true]
    omega
  have hinf : ∀ a b, γ (a ⊓ b) = γ a ∩ γ b := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    ext z
    change z ∈ γf (a₁ && b₁, a₂ && b₂) ↔ z ∈ γf (a₁, a₂) ∧ z ∈ γf (b₁, b₂)
    rcases Int.emod_two_eq_zero_or_one z with hz | hz
    · cases a₁ <;> cases b₁ <;> simp [γf, hz]
    · cases a₂ <;> cases b₂ <;> simp [γf, hz]
  have hsup : ∀ a b, γ (a ⊔ b) = γ a ∪ γ b := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    ext z
    change z ∈ γf (a₁ || b₁, a₂ || b₂) ↔ z ∈ γf (a₁, a₂) ∨ z ∈ γf (b₁, b₂)
    rcases Int.emod_two_eq_zero_or_one z with hz | hz
    · cases a₁ <;> cases b₁ <;> simp [γf, hz]
    · cases a₂ <;> cases b₂ <;> simp [γf, hz]
  refine ⟨Bool × Bool, inferInstance, inferInstance, inferInstance, γ, hbot, htop, hinf, hsup, ?_⟩
  let instBH : BiheytingAlgebra (Bool × Bool) :=
    finiteDistribLatticeBiheytingAlgebra (Bool × Bool)
  constructor
  · rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    have hcomp : ∀ x : Bool × Bool, @HImp.himp _ instBH.toHImp (a₁, a₂) (b₁, b₂) = x ↔
        ∀ c : Bool × Bool, c ≤ x ↔ c ⊓ (a₁, a₂) ≤ (b₁, b₂) := fun x =>
      ⟨fun hx c => by rw [← hx]; exact @le_himp_iff _ instBH.toGeneralizedHeytingAlgebra c _ _,
       fun h => le_antisymm
         ((h (@HImp.himp _ instBH.toHImp (a₁, a₂) (b₁, b₂))).mpr
           (@le_himp_iff _ instBH.toGeneralizedHeytingAlgebra _ _ _ |>.mp le_rfl))
         (@le_himp_iff _ instBH.toGeneralizedHeytingAlgebra _ _ _ |>.mpr ((h x).mp le_rfl))⟩
    have hba : @HImp.himp _ instBH.toHImp (a₁, a₂) (b₁, b₂) = (!a₁ || b₁, !a₂ || b₂) := by
      rw [hcomp]
      rintro ⟨c₁, c₂⟩
      cases c₁ <;> cases c₂ <;> cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> decide
    rw [hba]
    ext z
    change z ∈ γf (!a₁ || b₁, !a₂ || b₂) ↔ z ∈ γf (a₁, a₂) → z ∈ γf (b₁, b₂)
    rcases Int.emod_two_eq_zero_or_one z with hz | hz
    · cases a₁ <;> cases b₁ <;> simp [γf, hz]
    · cases a₂ <;> cases b₂ <;> simp [γf, hz]
  · rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    have hcomp : ∀ x : Bool × Bool, @SDiff.sdiff _ instBH.toSDiff (a₁, a₂) (b₁, b₂) = x ↔
        ∀ c : Bool × Bool, x ≤ c ↔ (a₁, a₂) ≤ (b₁, b₂) ⊔ c := fun x =>
      ⟨fun hx c => by rw [← hx]; exact @sdiff_le_iff _ instBH.toGeneralizedCoheytingAlgebra _ _ c,
       fun h => le_antisymm
         (@sdiff_le_iff _ instBH.toGeneralizedCoheytingAlgebra _ _ _ |>.mpr ((h x).mp le_rfl))
         ((h (@SDiff.sdiff _ instBH.toSDiff (a₁, a₂) (b₁, b₂))).mpr
           (@sdiff_le_iff _ instBH.toGeneralizedCoheytingAlgebra _ _ _ |>.mp le_rfl))⟩
    have hba : @SDiff.sdiff _ instBH.toSDiff (a₁, a₂) (b₁, b₂) = (a₁ && !b₁, a₂ && !b₂) := by
      rw [hcomp]
      rintro ⟨c₁, c₂⟩
      cases c₁ <;> cases c₂ <;> cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> decide
    rw [hba]
    ext z
    change z ∈ γf (a₁ && !b₁, a₂ && !b₂) ↔ z ∈ γf (a₁, a₂) ∧ z ∉ γf (b₁, b₂)
    rcases Int.emod_two_eq_zero_or_one z with hz | hz
    · cases a₁ <;> cases b₁ <;> simp [γf, hz]
    · cases a₂ <;> cases b₂ <;> simp [γf, hz]

end RemarksAndStrengthening

end Papers.arxiv_2605_26591
