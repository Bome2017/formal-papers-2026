module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Scozzari, Gianluca Amato,
   "Experimental evaluation of optimal abstract operators for sharing and linearity analysis",
   arXiv:2606.10056, https://arxiv.org/abs/2606.10056. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Order.GaloisConnection.Defs

/-!
# Abstract Interpretation Framework (`arXiv:2606.10056`, Section 2)

Formalizes the abstract interpretation framework presented in Section 2
(`main.tex:255-288`) of Scozzari and Amato, *Experimental evaluation of optimal abstract
operators for sharing and linearity analysis* (`arXiv:2606.10056`).

## Main definitions

* `Papers.arxiv_2606_10056.AbstractInterpretation`: an approximation relation
  `approx : A → C → Prop` on a partially ordered abstract domain `A` satisfying upward
  closure in precision and existence of a least (best) abstraction `bestAbstraction c`
  for every concrete object `c : C`.
* `Papers.arxiv_2606_10056.AbstractInterpretation.IsCorrect`: correctness of an
  abstract operator `f̃ : A → A` with respect to a concrete operator `f : C → C`.
* `Papers.arxiv_2606_10056.AbstractInterpretation.IsOptimal`: optimality of a
  correct abstract operator (least in the pointwise precision ordering).
* `Papers.arxiv_2606_10056.AbstractInterpretation.optimalOp`: the closed-form optimal
  abstract operator `fun a ↦ ⨆ c ∈ concretization a, bestAbstraction (f c)` when `A` is
  a complete lattice.

## Main results

* `Papers.arxiv_2606_10056.AbstractInterpretation.approx_iff_bestAbstraction_le`:
  characterization `a ▷ c ↔ α(c) ≤ a`.
* `Papers.arxiv_2606_10056.AbstractInterpretation.isOptimal_unique`: uniqueness of the
  optimal abstract operator.
* `Papers.arxiv_2606_10056.AbstractInterpretation.galoisConnection`: the induced
  `GaloisConnection` between collecting sets `Set C` and a complete lattice `A`.
* `Papers.arxiv_2606_10056.AbstractInterpretation.isOptimal_optimalOp`: `optimalOp f`
  is the unique optimal abstraction of `f`.
-/

public section

namespace Papers.arxiv_2606_10056

universe u v

/-- An abstract interpretation (`arXiv:2606.10056`, Section 2, `main.tex:261-267`) relates
concrete objects in `C` to abstract properties in a partially ordered abstract domain `A`
via an approximation relation `approx` (`a ▷ c`, read "`a` is a correct abstraction of
`c`"), ordered by precision (`a₁ < a₂` means `a₁` is more precise than `a₂`), such that:
1. `approx a c` and `a ≤ a'` imply `approx a' c`;
2. each `c : C` admits a least (most precise) correct abstraction `bestAbstraction c`. -/
@[ext]
structure AbstractInterpretation (C : Type u) (A : Type v) [PartialOrder A] where
  /-- The approximation relation `a ▷ c` ("`a` is a correct abstraction of `c`"). -/
  approx : A → C → Prop
  /-- Upward closure with respect to precision: coarser elements still approximate `c`. -/
  approx_mono : ∀ {a a' : A} {c : C}, approx a c → a ≤ a' → approx a' c
  /-- The least (most precise) correct abstraction `α(c)` of each concrete object `c`. -/
  bestAbstraction : C → A
  /-- `bestAbstraction c` is a correct abstraction of `c`. -/
  bestAbstraction_approx : ∀ c : C, approx (bestAbstraction c) c
  /-- `bestAbstraction c` is more precise than every correct abstraction of `c`. -/
  bestAbstraction_le : ∀ {a : A} {c : C}, approx a c → bestAbstraction c ≤ a

namespace AbstractInterpretation

section PartialOrder

variable {C : Type u} {A : Type v} [PartialOrder A] (I : AbstractInterpretation C A)

/-- An abstract property `a` approximates `c` if and only if the best abstraction of `c`
is at least as precise as `a`. -/
theorem approx_iff_bestAbstraction_le {a : A} {c : C} :
    I.approx a c ↔ I.bestAbstraction c ≤ a :=
  ⟨I.bestAbstraction_le, fun h ↦ I.approx_mono (I.bestAbstraction_approx c) h⟩

/-- The best abstraction of a concrete object is uniquely determined by the approximation
relation. -/
theorem bestAbstraction_unique {c : C} {a : A}
    (ha : I.approx a c) (hle : ∀ a', I.approx a' c → a ≤ a') :
    a = I.bestAbstraction c :=
  le_antisymm (hle _ (I.bestAbstraction_approx c)) (I.bestAbstraction_le ha)

/-- Concretization map `γ(a) = { c | a ▷ c }` sending each abstract element to the set of
concrete objects it correctly abstracts. -/
def concretization (a : A) : Set C :=
  { c : C | I.approx a c }

/-- Membership in the concretization set coincides with the approximation relation. -/
@[simp]
theorem mem_concretization_iff {a : A} {c : C} :
    c ∈ I.concretization a ↔ I.approx a c :=
  Iff.rfl

/-- Concretization is monotone with respect to the precision ordering. -/
@[gcongr]
theorem concretization_mono : Monotone I.concretization :=
  fun _ _ hle _ hc ↦ I.approx_mono hc hle

/-- Correctness of an abstract operator `f̃ : A → A` with respect to a concrete operator
`f : C → C` (`main.tex:271-278`): `a ▷ c → f̃(a) ▷ f(c)`. -/
def IsCorrect (fAbs : A → A) (f : C → C) : Prop :=
  ∀ a c, I.approx a c → I.approx (fAbs a) (f c)

/-- Characterization of correctness via `bestAbstraction`. -/
theorem isCorrect_iff_bestAbstraction_le {fAbs : A → A} {f : C → C} :
    I.IsCorrect fAbs f ↔ ∀ a c, I.approx a c → I.bestAbstraction (f c) ≤ fAbs a := by
  constructor
  · intro h a c hac
    exact I.bestAbstraction_le (h a c hac)
  · intro h a c hac
    exact (I.approx_iff_bestAbstraction_le).2 (h a c hac)

/-- Composition of correct abstract operators is correct for the composition of concrete
operators. -/
theorem IsCorrect.comp {fAbs gAbs : A → A} {f g : C → C}
    (hg : I.IsCorrect gAbs g) (hf : I.IsCorrect fAbs f) :
    I.IsCorrect (gAbs ∘ fAbs) (g ∘ f) :=
  fun a c hac ↦ hg (fAbs a) (f c) (hf a c hac)

/-- Any operator coarser than a correct abstraction is also correct. -/
theorem IsCorrect.mono {fAbs gAbs : A → A} {f : C → C}
    (hf : I.IsCorrect fAbs f) (hle : fAbs ≤ gAbs) :
    I.IsCorrect gAbs f :=
  fun a c hac ↦ I.approx_mono (hf a c hac) (hle a)

/-- Optimality of an abstract operator `f̃ : A → A` for `f : C → C` (`main.tex:279-287`):
`f̃` is correct and pointwise at least as precise as every correct abstraction `f'` of
`f`. -/
def IsOptimal (fAbs : A → A) (f : C → C) : Prop :=
  I.IsCorrect fAbs f ∧ ∀ f' : A → A, I.IsCorrect f' f → fAbs ≤ f'

/-- Optimality uniquely determines an abstract operator. -/
theorem isOptimal_unique {fAbs gAbs : A → A} {f : C → C}
    (hf : I.IsOptimal fAbs f) (hg : I.IsOptimal gAbs f) :
    fAbs = gAbs :=
  le_antisymm (hf.2 gAbs hg.1) (hg.2 fAbs hf.1)

/-- Correctness of a binary abstract operator `opAbs : A → A → A` with respect to a
concrete binary relation `R : C → C → C → Prop`. -/
def IsCorrectRel₂ (opAbs : A → A → A) (R : C → C → C → Prop) : Prop :=
  ∀ a₁ a₂ c₁ c₂ c, I.approx a₁ c₁ → I.approx a₂ c₂ → R c₁ c₂ c →
    I.approx (opAbs a₁ a₂) c

/-- Optimality of a binary abstract operator with respect to a concrete binary relation. -/
def IsOptimalRel₂ (opAbs : A → A → A) (R : C → C → C → Prop) : Prop :=
  I.IsCorrectRel₂ opAbs R ∧
    ∀ op' : A → A → A, I.IsCorrectRel₂ op' R → ∀ a₁ a₂, opAbs a₁ a₂ ≤ op' a₁ a₂

/-- Uniqueness of an optimal binary abstract operator. -/
theorem isOptimalRel₂_unique {op₁ op₂ : A → A → A} {R : C → C → C → Prop}
    (h₁ : I.IsOptimalRel₂ op₁ R) (h₂ : I.IsOptimalRel₂ op₂ R) :
    op₁ = op₂ := by
  funext a₁ a₂
  exact le_antisymm (h₁.2 op₂ h₂.1 a₁ a₂) (h₂.2 op₁ h₁.1 a₁ a₂)

end PartialOrder

section CompleteLattice

variable {C : Type u} {A : Type v} [CompleteLattice A] (I : AbstractInterpretation C A)

/-- Collecting-semantics abstraction of a set of concrete objects: the join of the best
abstractions of its elements. -/
noncomputable def setAbstraction (S : Set C) : A :=
  ⨆ c ∈ S, I.bestAbstraction c

/-- `setAbstraction` and `concretization` form a Galois connection between the collecting
domain `Set C` and the abstract domain `A`. -/
theorem galoisConnection : GaloisConnection I.setAbstraction I.concretization := by
  intro S a
  constructor
  · intro h c hc
    have hc_le : I.bestAbstraction c ≤ a :=
      (le_iSup₂ (f := fun c _ ↦ I.bestAbstraction c) c hc).trans h
    exact (I.approx_iff_bestAbstraction_le).2 hc_le
  · intro h
    exact iSup₂_le fun c hc ↦ I.bestAbstraction_le (h hc)

/-- Closed-form optimal abstract operator for `f : C → C` on a complete lattice abstract
domain: `optimalOp f a = ⨆ c ∈ γ(a), α(f(c))`. -/
noncomputable def optimalOp (f : C → C) (a : A) : A :=
  ⨆ c ∈ I.concretization a, I.bestAbstraction (f c)

/-- `optimalOp f` is a correct abstraction of `f`. -/
theorem isCorrect_optimalOp (f : C → C) : I.IsCorrect (I.optimalOp f) f := by
  intro a c hac
  rw [I.approx_iff_bestAbstraction_le]
  exact le_iSup₂ (f := fun c _ ↦ I.bestAbstraction (f c)) c hac

/-- `optimalOp f` is the optimal abstraction of `f`. -/
theorem isOptimal_optimalOp (f : C → C) : I.IsOptimal (I.optimalOp f) f := by
  refine ⟨I.isCorrect_optimalOp f, fun f' hf' a ↦ ?_⟩
  exact iSup₂_le fun c hac ↦ I.bestAbstraction_le (hf' a c hac)

/-- The optimal abstract operator is monotone with respect to the precision ordering. -/
@[gcongr]
theorem optimalOp_mono (f : C → C) : Monotone (I.optimalOp f) := by
  intro a₁ a₂ hle
  exact iSup₂_le fun c hc ↦
    le_iSup₂ (f := fun c _ ↦ I.bestAbstraction (f c)) c (I.approx_mono hc hle)

/-- Any optimal abstraction of `f` coincides with `optimalOp f`. -/
theorem eq_optimalOp_of_isOptimal {fAbs : A → A} {f : C → C} (h : I.IsOptimal fAbs f) :
    fAbs = I.optimalOp f :=
  I.isOptimal_unique h (I.isOptimal_optimalOp f)

end CompleteLattice

end AbstractInterpretation

end Papers.arxiv_2606_10056
