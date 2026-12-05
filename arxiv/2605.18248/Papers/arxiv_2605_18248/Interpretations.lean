module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Rabinovich, "Decidability of MSO
   Reparameterization over Countable Chains", arXiv:2605.18248,
   https://arxiv.org/abs/2605.18248. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Semantics
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2605_18248.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.PiLex
import Mathlib.Tactic.FinCases

/-!
# MSO Interpretations and Reparameterization Reduction

This module formalizes Section 3 (`sect:interpretation`) of Alexander Rabinovich, "Decidability of
MSO Reparameterization over Countable Chains" (`arXiv:2605.18248`), including arbitrary relational
MSO formulas over Mathlib `FirstOrder.Language`, many-dimensional point MSO interpretations,
congruence interpretations (`rem:int-injective`), and Proposition 3.3
(`prop:interpretation-parameter`).

## Main definitions

- `Papers.arxiv_2605_18248.RelMSOFormula`: MSO formulas over an arbitrary relational language
  `L : FirstOrder.Language` with element variables `α` and `n` set variables.
- `Papers.arxiv_2605_18248.LStructure`: bundled `L`-structure `(M, L.Structure M)`.
- `Papers.arxiv_2605_18248.MSOInterpretation`: many-dimensional point MSO interpretation
  `f : C → D` with finite component set `Q`, component dimensions `dim : Q → ℕ`, universe formulas
  `univFormula`, and relation formulas `relFormula`.
- `Papers.arxiv_2605_18248.CongruenceMSOInterpretation`: general MSO interpretation with an
  MSO-definable congruence relation (`rem:int-injective`).
- `Papers.arxiv_2605_18248.IsRelReparameterization`: MSO reparameterization over an arbitrary
  class of `L`-structures.
- `Papers.arxiv_2605_18248.HasMSOLinearOrder`: class of `L`-structures equipped with an
  MSO-definable strict linear order.
- `Papers.arxiv_2605_18248.chainLanguage`: relational language of `k`-labelled chains.

## Main results

- `Papers.arxiv_2605_18248.interpretation_reparameterization`: Proposition 3.3
  (`prop:interpretation-parameter`) — if each universe formula of `f` admits a `≤ d`-dimensional
  reparameterization over a class `C` with an MSO-definable linear order, then `f` is equivalent
  to a `d`-dimensional MSO interpretation `h`, with an MSO-definable isomorphism
  `h.Model A ≃[L'] f.Model A` uniform across all `A ∈ C`.

## References

- A. Rabinovich, *Decidability of MSO Reparameterization over Countable Chains*,
  arXiv:2605.18248 (2026).
-/

public section

namespace Papers.arxiv_2605_18248

open FirstOrder

universe u v u' v' w

/-! ### Relational MSO Formulas over Arbitrary Signatures -/

/-- Bundled structure over a first-order language `L`. -/
structure LStructure (L : FirstOrder.Language.{u, v}) where
  /-- Underlying domain of the `L`-structure. -/
  carrier : Type w
  /-- Interpretation of the symbols of `L` on `carrier`. -/
  str : L.Structure carrier

instance (L : FirstOrder.Language.{u, v}) (A : LStructure.{u, v, w} L) :
    L.Structure A.carrier :=
  A.str

/-- MSO formulas over a relational signature `L : FirstOrder.Language`, with free first-order
variables indexed by `α : Type` and `n` free monadic second-order (set) variables. -/
inductive RelMSOFormula (L : FirstOrder.Language.{u, v}) : Type → ℕ → Type (max v 1)
  | rel {α : Type} {n l : ℕ} (R : L.Relations l) (args : Fin l → α) : RelMSOFormula L α n
  | eq {α : Type} {n : ℕ} (x y : α) : RelMSOFormula L α n
  | mem {α : Type} {n : ℕ} (x : α) (X : Fin n) : RelMSOFormula L α n
  | falsum {α : Type} {n : ℕ} : RelMSOFormula L α n
  | imp {α : Type} {n : ℕ} (φ ψ : RelMSOFormula L α n) : RelMSOFormula L α n
  | ex {α : Type} {n : ℕ} (φ : RelMSOFormula L (Option α) n) : RelMSOFormula L α n
  | exSet {α : Type} {n : ℕ} (φ : RelMSOFormula L α (n + 1)) : RelMSOFormula L α n

namespace RelMSOFormula

/-- Satisfaction of a relational MSO formula in an `L`-structure `M`. -/
@[expose]
def Realize {L : FirstOrder.Language.{u, v}} {M : Type w} [L.Structure M] :
    {α : Type} → {n : ℕ} → RelMSOFormula L α n → (α → M) → (Fin n → Set M) → Prop
  | _, _, rel R args, v, _ => FirstOrder.Language.Structure.RelMap R (fun i => v (args i))
  | _, _, eq x y, v, _ => v x = v y
  | _, _, mem x X, v, V => v x ∈ V X
  | _, _, falsum, _, _ => False
  | _, _, imp φ ψ, v, V => φ.Realize v V → ψ.Realize v V
  | _, _, ex φ, v, V => ∃ a : M, φ.Realize (Option.elim' a v) V
  | _, _, exSet φ, v, V => ∃ S : Set M, φ.Realize v (Fin.snoc V S)

@[simp]
theorem realize_rel {L : FirstOrder.Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Type} {n l : ℕ} (R : L.Relations l) (args : Fin l → α) (v : α → M) (V : Fin n → Set M) :
    (rel R args).Realize v V ↔ FirstOrder.Language.Structure.RelMap R (fun i => v (args i)) :=
  Iff.rfl

@[simp]
theorem realize_eq {L : FirstOrder.Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Type} {n : ℕ} (x y : α) (v : α → M) (V : Fin n → Set M) :
    (eq (L := L) x y).Realize v V ↔ v x = v y :=
  Iff.rfl

@[simp]
theorem realize_mem {L : FirstOrder.Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Type} {n : ℕ} (x : α) (X : Fin n) (v : α → M) (V : Fin n → Set M) :
    (mem (L := L) x X).Realize v V ↔ v x ∈ V X :=
  Iff.rfl

@[simp]
theorem realize_falsum {L : FirstOrder.Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Type} {n : ℕ} (v : α → M) (V : Fin n → Set M) :
    (falsum (L := L)).Realize v V ↔ False :=
  Iff.rfl

@[simp]
theorem realize_imp {L : FirstOrder.Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Type} {n : ℕ} (φ ψ : RelMSOFormula L α n) (v : α → M) (V : Fin n → Set M) :
    (imp φ ψ).Realize v V ↔ (φ.Realize v V → ψ.Realize v V) :=
  Iff.rfl

@[simp]
theorem realize_ex {L : FirstOrder.Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Type} {n : ℕ} (φ : RelMSOFormula L (Option α) n) (v : α → M) (V : Fin n → Set M) :
    (ex φ).Realize v V ↔ ∃ a : M, φ.Realize (Option.elim' a v) V :=
  Iff.rfl

@[simp]
theorem realize_exSet {L : FirstOrder.Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Type} {n : ℕ} (φ : RelMSOFormula L α (n + 1)) (v : α → M) (V : Fin n → Set M) :
    (exSet φ).Realize v V ↔ ∃ S : Set M, φ.Realize v (Fin.snoc V S) :=
  Iff.rfl

/-- Negation `¬ φ`. -/
def not {L : FirstOrder.Language.{u, v}} {α : Type} {n : ℕ}
    (φ : RelMSOFormula L α n) : RelMSOFormula L α n :=
  φ.imp falsum

/-- Truth `⊤`. -/
def top {L : FirstOrder.Language.{u, v}} {α : Type} {n : ℕ} : RelMSOFormula L α n :=
  falsum.imp falsum

/-- Disjunction `φ ∨ ψ`. -/
def or {L : FirstOrder.Language.{u, v}} {α : Type} {n : ℕ}
    (φ ψ : RelMSOFormula L α n) : RelMSOFormula L α n :=
  φ.not.imp ψ

/-- Conjunction `φ ∧ ψ`. -/
def and {L : FirstOrder.Language.{u, v}} {α : Type} {n : ℕ}
    (φ ψ : RelMSOFormula L α n) : RelMSOFormula L α n :=
  (φ.imp ψ.not).not

/-- Universal first-order quantifier `∀ x, φ`. -/
def all {L : FirstOrder.Language.{u, v}} {α : Type} {n : ℕ}
    (φ : RelMSOFormula L (Option α) n) : RelMSOFormula L α n :=
  φ.not.ex.not

@[simp]
theorem realize_not {L : FirstOrder.Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Type} {n : ℕ} (φ : RelMSOFormula L α n) (v : α → M) (V : Fin n → Set M) :
    φ.not.Realize v V ↔ ¬ φ.Realize v V :=
  Iff.rfl

@[simp]
theorem realize_top {L : FirstOrder.Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Type} {n : ℕ} (v : α → M) (V : Fin n → Set M) :
    (top (L := L)).Realize v V ↔ True := by
  simp [top]

@[simp]
theorem realize_or {L : FirstOrder.Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Type} {n : ℕ} (φ ψ : RelMSOFormula L α n) (v : α → M) (V : Fin n → Set M) :
    (φ.or ψ).Realize v V ↔ φ.Realize v V ∨ ψ.Realize v V := by
  classical
  simp only [or, realize_imp, realize_not]
  tauto

@[simp]
theorem realize_and {L : FirstOrder.Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Type} {n : ℕ} (φ ψ : RelMSOFormula L α n) (v : α → M) (V : Fin n → Set M) :
    (φ.and ψ).Realize v V ↔ φ.Realize v V ∧ ψ.Realize v V := by
  classical
  simp only [and, realize_not, realize_imp]
  tauto

@[simp]
theorem realize_all {L : FirstOrder.Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Type} {n : ℕ} (φ : RelMSOFormula L (Option α) n) (v : α → M) (V : Fin n → Set M) :
    φ.all.Realize v V ↔ ∀ a : M, φ.Realize (Option.elim' a v) V := by
  classical
  simp only [all, realize_not, realize_ex, not_exists, not_not]

/-- Finite conjunction over a list of relational MSO formulas. -/
def bigAnd {L : FirstOrder.Language.{u, v}} {α : Type} {n : ℕ} :
    List (RelMSOFormula L α n) → RelMSOFormula L α n
  | [] => top
  | φ :: rest => φ.and (bigAnd rest)

/-- Finite disjunction over a list of relational MSO formulas. -/
def bigOr {L : FirstOrder.Language.{u, v}} {α : Type} {n : ℕ} :
    List (RelMSOFormula L α n) → RelMSOFormula L α n
  | [] => falsum
  | φ :: rest => φ.or (bigOr rest)

theorem realize_bigAnd {L : FirstOrder.Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Type} {n : ℕ} (l : List (RelMSOFormula L α n)) (v : α → M) (V : Fin n → Set M) :
    (bigAnd l).Realize v V ↔ ∀ φ ∈ l, φ.Realize v V := by
  induction l with
  | nil => simp [bigAnd]
  | cons φ rest ih => simp [bigAnd, ih]

theorem realize_bigOr {L : FirstOrder.Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Type} {n : ℕ} (l : List (RelMSOFormula L α n)) (v : α → M) (V : Fin n → Set M) :
    (bigOr l).Realize v V ↔ ∃ φ ∈ l, φ.Realize v V := by
  induction l with
  | nil => simp [bigOr]
  | cons φ rest ih => simp [bigOr, ih]

/-- Reindex free first-order and second-order variables. -/
def reindex {L : FirstOrder.Language.{u, v}} :
    {α β : Type} → {n n' : ℕ} → (α → β) → (Fin n → Fin n') →
      RelMSOFormula L α n → RelMSOFormula L β n'
  | _, _, _, _, f, _, rel R args => rel R (f ∘ args)
  | _, _, _, _, f, _, eq x y => eq (f x) (f y)
  | _, _, _, _, f, g, mem x X => mem (f x) (g X)
  | _, _, _, _, _, _, falsum => falsum
  | _, _, _, _, f, g, imp φ ψ => imp (φ.reindex f g) (ψ.reindex f g)
  | _, _, _, _, f, g, ex φ => ex (φ.reindex (Option.map f) g)
  | _, _, _, _, f, g, exSet φ => exSet (φ.reindex f (Fin.snoc (Fin.castSucc ∘ g) (Fin.last _)))

theorem realize_reindex {L : FirstOrder.Language.{u, v}} {M : Type w} [L.Structure M] :
    ∀ {α β : Type} {n n' : ℕ} (f : α → β) (g : Fin n → Fin n')
      (φ : RelMSOFormula L α n) (v : β → M) (V : Fin n' → Set M),
      (φ.reindex f g).Realize v V ↔ φ.Realize (v ∘ f) (V ∘ g)
  | _, _, _, _, _, _, rel _ _, _, _ => Iff.rfl
  | _, _, _, _, _, _, eq _ _, _, _ => Iff.rfl
  | _, _, _, _, _, _, mem _ _, _, _ => Iff.rfl
  | _, _, _, _, _, _, falsum, _, _ => Iff.rfl
  | _, _, _, _, f, g, imp φ ψ, v, V => by
      simp only [reindex, realize_imp, realize_reindex f g φ v V, realize_reindex f g ψ v V]
  | _, _, _, _, f, g, ex φ, v, V => by
      simp only [reindex, realize_ex]
      refine exists_congr fun a => ?_
      rw [realize_reindex (Option.map f) g φ (Option.elim' a v) V]
      have hcomp : Option.elim' a v ∘ Option.map f = Option.elim' a (v ∘ f) := by
        funext x; cases x <;> rfl
      rw [hcomp]
  | _, _, _, _, f, g, exSet φ, v, V => by
      simp only [reindex, realize_exSet]
      refine exists_congr fun S => ?_
      rw [realize_reindex f (Fin.snoc (Fin.castSucc ∘ g) (Fin.last _)) φ v (Fin.snoc V S)]
      have hcomp : Fin.snoc V S ∘ Fin.snoc (Fin.castSucc ∘ g) (Fin.last _) =
          Fin.snoc (V ∘ g) S := by
        funext j
        refine Fin.lastCases ?_ ?_ j
        · simp
        · intro i; simp
      rw [hcomp]

/-- Existentially quantify a block of `k` first-order variables `Fin k`. -/
def exFin {L : FirstOrder.Language.{u, v}} {α : Type} {n : ℕ} :
    (k : ℕ) → RelMSOFormula L (α ⊕ Fin k) n → RelMSOFormula L α n
  | 0, φ => φ.reindex (Sum.elim id Fin.elim0) id
  | k + 1, φ =>
      ex (exFin k (φ.reindex
        (Sum.elim (fun a => Sum.inl (some a))
          (Fin.lastCases (Sum.inl none) (fun i => Sum.inr i))) id))

theorem realize_exFin {L : FirstOrder.Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Type} {n : ℕ} :
    ∀ (k : ℕ) (φ : RelMSOFormula L (α ⊕ Fin k) n) (v : α → M) (V : Fin n → Set M),
      (exFin k φ).Realize v V ↔ ∃ w : Fin k → M, φ.Realize (Sum.elim v w) V
  | 0, φ, v, V => by
      rw [exFin, realize_reindex, Function.comp_id]
      constructor
      · intro h
        refine ⟨Fin.elim0, ?_⟩
        have hEq : Sum.elim v (Fin.elim0 : Fin 0 → M) = v ∘ Sum.elim id Fin.elim0 := by
          funext x
          rcases x with a | i
          · rfl
          · exact i.elim0
        rwa [hEq]
      · rintro ⟨w, hw⟩
        have hEq : v ∘ Sum.elim id Fin.elim0 = Sum.elim v w := by
          funext x
          rcases x with a | i
          · rfl
          · exact i.elim0
        rwa [hEq]
  | k + 1, φ, v, V => by
      rw [exFin, realize_ex]
      simp only [realize_exFin k, realize_reindex, Function.comp_id]
      constructor
      · rintro ⟨a, w, hw⟩
        refine ⟨Fin.snoc w a, ?_⟩
        have hEq : Sum.elim v (Fin.snoc w a) =
            Sum.elim (Option.elim' a v) w ∘
              Sum.elim (fun a => Sum.inl (some a))
                (Fin.lastCases (Sum.inl none) (fun i => Sum.inr i)) := by
          funext x
          rcases x with b | j
          · rfl
          · refine Fin.lastCases ?_ ?_ j <;> simp
        rwa [hEq]
      · rintro ⟨w, hw⟩
        refine ⟨w (Fin.last k), Fin.init w, ?_⟩
        have hEq : Sum.elim (Option.elim' (w (Fin.last k)) v) (Fin.init w) ∘
              Sum.elim (fun a => Sum.inl (some a))
                (Fin.lastCases (Sum.inl none) (fun i => Sum.inr i)) = Sum.elim v w := by
          funext x
          rcases x with b | j
          · rfl
          · refine Fin.lastCases ?_ ?_ j <;> simp [Fin.init]
        rwa [hEq]

/-- Universally quantify a block of `k` first-order variables `Fin k`. -/
def allFin {L : FirstOrder.Language.{u, v}} {α : Type} {n : ℕ}
    (k : ℕ) (φ : RelMSOFormula L (α ⊕ Fin k) n) : RelMSOFormula L α n :=
  (exFin k φ.not).not

theorem realize_allFin {L : FirstOrder.Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Type} {n : ℕ} (k : ℕ) (φ : RelMSOFormula L (α ⊕ Fin k) n)
    (v : α → M) (V : Fin n → Set M) :
    (allFin k φ).Realize v V ↔ ∀ w : Fin k → M, φ.Realize (Sum.elim v w) V := by
  classical
  simp only [allFin, realize_not, realize_exFin, not_exists, not_not]

/-- Existentially quantify a dependent tuple `Σ i : Fin l, Fin (d i)` of first-order variables. -/
def exSigma {L : FirstOrder.Language.{u, v}} {α : Type} {n : ℕ} :
    {l : ℕ} → (d : Fin l → ℕ) →
      RelMSOFormula L (α ⊕ Σ i : Fin l, Fin (d i)) n → RelMSOFormula L α n
  | 0, _, φ => φ.reindex (Sum.elim id fun p => p.1.elim0) id
  | l + 1, d, φ =>
      exFin (d (Fin.last l))
        (exSigma (fun i : Fin l => d i.castSucc)
          (φ.reindex
            (Sum.elim (fun a => Sum.inl (Sum.inl a)) fun p =>
              Fin.lastCases
                (motive := fun j => Fin (d j) → (α ⊕ Fin (d (Fin.last l))) ⊕
                  Σ i : Fin l, Fin (d i.castSucc))
                (fun r => Sum.inl (Sum.inr r))
                (fun i r => Sum.inr ⟨i, r⟩)
                p.1 p.2) id))

theorem realize_exSigma {L : FirstOrder.Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Type} {n : ℕ} :
    ∀ {l : ℕ} (d : Fin l → ℕ) (φ : RelMSOFormula L (α ⊕ Σ i : Fin l, Fin (d i)) n)
      (v : α → M) (V : Fin n → Set M),
      (exSigma d φ).Realize v V ↔
        ∃ w : (i : Fin l) → Fin (d i) → M, φ.Realize (Sum.elim v fun p => w p.1 p.2) V
  | 0, d, φ, v, V => by
      rw [exSigma, realize_reindex, Function.comp_id]
      constructor
      · intro h
        refine ⟨fun i => i.elim0, ?_⟩
        have hEq : Sum.elim v
              (fun p : Σ i : Fin 0, Fin (d i) => (p.1.elim0 : Fin (d p.1) → M) p.2) =
            v ∘ Sum.elim id (fun p : Σ i : Fin 0, Fin (d i) => p.1.elim0) := by
          funext x
          rcases x with a | p
          · rfl
          · exact p.1.elim0
        exact hEq.symm ▸ h
      · rintro ⟨w, hw⟩
        have hEq : v ∘ Sum.elim id (fun p : Σ i : Fin 0, Fin (d i) => p.1.elim0) =
            Sum.elim v (fun p : Σ i : Fin 0, Fin (d i) => w p.1 p.2) := by
          funext x
          rcases x with a | p
          · rfl
          · exact p.1.elim0
        rwa [hEq]
  | l + 1, d, φ, v, V => by
      rw [exSigma, realize_exFin, exists_congr fun wl => realize_exSigma _ _ _ _]
      simp only [realize_reindex, Function.comp_id]
      constructor
      · rintro ⟨wl, wInit, hw⟩
        refine ⟨Fin.lastCases (motive := fun j => Fin (d j) → M) wl wInit, ?_⟩
        have hEq : Sum.elim v
              (fun p : Σ i : Fin (l + 1), Fin (d i) =>
                Fin.lastCases (motive := fun j => Fin (d j) → M) wl wInit p.1 p.2) =
            Sum.elim (Sum.elim v wl)
                (fun p : Σ i : Fin l, Fin (d i.castSucc) => wInit p.1 p.2) ∘
              Sum.elim (fun a => Sum.inl (Sum.inl a))
                (fun p : Σ i : Fin (l + 1), Fin (d i) =>
                  Fin.lastCases
                    (motive := fun j => Fin (d j) → (α ⊕ Fin (d (Fin.last l))) ⊕
                      Σ i : Fin l, Fin (d i.castSucc))
                    (fun r => Sum.inl (Sum.inr r)) (fun i r => Sum.inr ⟨i, r⟩) p.1 p.2) := by
          funext x
          rcases x with a | ⟨j, r⟩
          · rfl
          · have hStep : ∀ (j' : Fin (l + 1)) (r' : Fin (d j')),
                Sum.elim v
                  (fun p : Σ i : Fin (l + 1), Fin (d i) =>
                    Fin.lastCases (motive := fun j => Fin (d j) → M) wl wInit p.1 p.2)
                  (Sum.inr ⟨j', r'⟩) =
                (Sum.elim (Sum.elim v wl)
                    (fun p : Σ i : Fin l, Fin (d i.castSucc) => wInit p.1 p.2) ∘
                  Sum.elim (fun a => Sum.inl (Sum.inl a))
                    (fun p : Σ i : Fin (l + 1), Fin (d i) =>
                      Fin.lastCases
                        (motive := fun j => Fin (d j) → (α ⊕ Fin (d (Fin.last l))) ⊕
                          Σ i : Fin l, Fin (d i.castSucc))
                        (fun r => Sum.inl (Sum.inr r)) (fun i r => Sum.inr ⟨i, r⟩) p.1 p.2))
                  (Sum.inr ⟨j', r'⟩) :=
              fun j' => Fin.lastCases (by intro r'; simp) (by intro i r'; simp) j'
            exact hStep j r
        rwa [hEq]
      · rintro ⟨w, hw⟩
        refine ⟨w (Fin.last l), fun i => w i.castSucc, ?_⟩
        have hEq : Sum.elim (Sum.elim v (w (Fin.last l)))
                (fun p : Σ i : Fin l, Fin (d i.castSucc) => w p.1.castSucc p.2) ∘
              Sum.elim (fun a => Sum.inl (Sum.inl a))
                (fun p : Σ i : Fin (l + 1), Fin (d i) =>
                  Fin.lastCases
                    (motive := fun j => Fin (d j) → (α ⊕ Fin (d (Fin.last l))) ⊕
                      Σ i : Fin l, Fin (d i.castSucc))
                    (fun r => Sum.inl (Sum.inr r)) (fun i r => Sum.inr ⟨i, r⟩) p.1 p.2) =
            Sum.elim v (fun p : Σ i : Fin (l + 1), Fin (d i) => w p.1 p.2) := by
          funext x
          rcases x with a | ⟨j, r⟩
          · rfl
          · have hStep : ∀ (j' : Fin (l + 1)) (r' : Fin (d j')),
                (Sum.elim (Sum.elim v (w (Fin.last l)))
                    (fun p : Σ i : Fin l, Fin (d i.castSucc) => w p.1.castSucc p.2) ∘
                  Sum.elim (fun a => Sum.inl (Sum.inl a))
                    (fun p : Σ i : Fin (l + 1), Fin (d i) =>
                      Fin.lastCases
                        (motive := fun j => Fin (d j) → (α ⊕ Fin (d (Fin.last l))) ⊕
                          Σ i : Fin l, Fin (d i.castSucc))
                        (fun r => Sum.inl (Sum.inr r)) (fun i r => Sum.inr ⟨i, r⟩) p.1 p.2))
                  (Sum.inr ⟨j', r'⟩) =
                Sum.elim v (fun p : Σ i : Fin (l + 1), Fin (d i) => w p.1 p.2)
                  (Sum.inr ⟨j', r'⟩) :=
              fun j' => Fin.lastCases (by intro r'; simp) (by intro i r'; simp) j'
            exact hStep j r
        rwa [hEq]

end RelMSOFormula

/-! ### MSO Interpretations (Definition 3.1 and Remark 3.2) -/

/-- Definition 3.1 (`main.tex:504-557`): a many-dimensional point MSO interpretation from
`L`-structures to relational `L'`-structures. -/
structure MSOInterpretation (L : FirstOrder.Language.{u, v}) (L' : FirstOrder.Language.{u', v'})
    where
  /-- Finite index set of disjoint interpretation components (pieces). -/
  Q : Type
  /-- Finiteness witness for the component index set `Q`. -/
  fintypeQ : Fintype Q
  /-- Dimension (tuple arity) of each component `q : Q`. -/
  dim : Q → ℕ
  /-- Domain formula defining the valid `dim q`-tuples in component `q`. -/
  univFormula : (q : Q) → RelMSOFormula L (Fin (dim q)) 0
  /-- Relation formula interpreting each `l`-ary relation symbol `R` of `L'` on component tuple
  `qs`. -/
  relFormula : ∀ {l : ℕ}, L'.Relations l → (qs : Fin l → Q) →
    RelMSOFormula L (Σ i : Fin l, Fin (dim (qs i))) 0

namespace MSOInterpretation

/-- The output universe of `f` on an input `L`-structure `M`:
`∐_{q ∈ Q} { a ∈ M^{dim q} | M ⊨ univFormula q a }`. -/
@[expose]
def Model {L : FirstOrder.Language.{u, v}} {L' : FirstOrder.Language.{u', v'}}
    (f : MSOInterpretation L L') (M : Type w) [L.Structure M] : Type w :=
  Σ q : f.Q, { a : Fin (f.dim q) → M // (f.univFormula q).Realize a Fin.elim0 }

/-- The `L'`-structure on `f.Model M` when `L'` is relational. -/
instance instStructureModel {L : FirstOrder.Language.{u, v}} {L' : FirstOrder.Language.{u', v'}}
    [L'.IsRelational] (f : MSOInterpretation L L') (M : Type w) [L.Structure M] :
    L'.Structure (f.Model M) where
  funMap fn := (IsEmpty.false fn).elim
  RelMap R xs :=
    (f.relFormula R (fun i => (xs i).1)).Realize (fun p => (xs p.1).2.1 p.2) Fin.elim0

/-- An interpretation `f` is `m`-dimensional if every component has `dim q ≤ m`
(`main.tex:574-575`). -/
def IsDim {L : FirstOrder.Language.{u, v}} {L' : FirstOrder.Language.{u', v'}}
    (f : MSOInterpretation L L') (m : ℕ) : Prop :=
  ∀ q : f.Q, f.dim q ≤ m

/-- Two interpretations `f, h` are equivalent over a class `C` of `L`-structures if for every
`A ∈ C`, `f.Model A.carrier` and `h.Model A.carrier` are `L'`-isomorphic (`main.tex:576-581`). -/
def EquivOn {L : FirstOrder.Language.{u, v}} {L' : FirstOrder.Language.{u', v'}}
    [L'.IsRelational] (C : Set (LStructure.{u, v, w} L))
    (f h : MSOInterpretation L L') : Prop :=
  ∀ A ∈ C, Nonempty (f.Model A.carrier ≃[L'] h.Model A.carrier)

end MSOInterpretation

/-- Remark 3.2 (`rem:int-injective`): general MSO interpretation with an MSO-definable
congruence relation `E` on the output domain. -/
structure CongruenceMSOInterpretation (L : FirstOrder.Language.{u, v})
    (L' : FirstOrder.Language.{u', v'}) extends MSOInterpretation L L' where
  /-- Congruence formula defining equality between tuples in components `q₁` and `q₂`. -/
  eqFormula : (q₁ q₂ : Q) → RelMSOFormula L (Fin (dim q₁) ⊕ Fin (dim q₂)) 0

namespace CongruenceMSOInterpretation

/-- The binary relation `E` defined by `eqFormula` on `f.toMSOInterpretation.Model M`. -/
def eqRel {L : FirstOrder.Language.{u, v}} {L' : FirstOrder.Language.{u', v'}}
    (f : CongruenceMSOInterpretation L L') (M : Type w) [L.Structure M]
    (x y : f.toMSOInterpretation.Model M) : Prop :=
  (f.eqFormula x.1 y.1).Realize (Sum.elim x.2.1 y.2.1) Fin.elim0

/-- `E` is a congruence on `f.toMSOInterpretation.Model M`: an equivalence relation respecting
all interpreted `L'`-relations. -/
structure IsCongruence {L : FirstOrder.Language.{u, v}} {L' : FirstOrder.Language.{u', v'}}
    [L'.IsRelational] (f : CongruenceMSOInterpretation L L') (M : Type w) [L.Structure M] :
    Prop where
  equiv : Equivalence (f.eqRel M)
  compat : ∀ {l : ℕ} (R : L'.Relations l) (x y : Fin l → f.toMSOInterpretation.Model M),
    (∀ i, f.eqRel M (x i) (y i)) →
    (FirstOrder.Language.Structure.RelMap R x ↔ FirstOrder.Language.Structure.RelMap R y)

/-- Quotient `L'`-structure modulo an MSO-definable congruence (`rem:int-injective`). -/
@[expose]
def QuotientModel {L : FirstOrder.Language.{u, v}} {L' : FirstOrder.Language.{u', v'}}
    [L'.IsRelational] (f : CongruenceMSOInterpretation L L') (M : Type w) [L.Structure M]
    (hcong : f.IsCongruence M) : Type w :=
  Quotient (Setoid.mk (f.eqRel M) hcong.equiv)

/-- The induced `L'`-structure on `f.QuotientModel M hcong`. -/
@[instance_reducible]
def quotientStructure {L : FirstOrder.Language.{u, v}} {L' : FirstOrder.Language.{u', v'}}
    [L'.IsRelational] (f : CongruenceMSOInterpretation L L') (M : Type w) [L.Structure M]
    (hcong : f.IsCongruence M) : L'.Structure (f.QuotientModel M hcong) where
  funMap fn := (IsEmpty.false fn).elim
  RelMap R qs :=
    let _ : Setoid (f.toMSOInterpretation.Model M) := Setoid.mk (f.eqRel M) hcong.equiv
    Quotient.liftOn (Quotient.choice qs)
      (fun xs => FirstOrder.Language.Structure.RelMap R xs)
      (fun _ _ h => propext (hcong.compat R _ _ h))

end CongruenceMSOInterpretation

/-! ### Relational Reparameterizations and MSO-Definable Linear Orders -/

/-- MSO-definable reparameterization of a relational MSO formula `φ(x̄)` of arity `m` by `d`
variables over a class `C` of `L`-structures (Definition 1.1 generalized to arbitrary relational
signatures). -/
def IsRelReparameterization {L : FirstOrder.Language.{u, v}} {m d : ℕ}
    (C : Set (LStructure.{u, v, w} L))
    (φ : RelMSOFormula L (Fin m) 0) (G : RelMSOFormula L (Fin m ⊕ Fin d) 0) : Prop :=
  (∀ A ∈ C, ∀ x : Fin m → A.carrier,
    (φ.Realize x Fin.elim0 → ∃! y : Fin d → A.carrier, G.Realize (Sum.elim x y) Fin.elim0) ∧
    ((∃ y : Fin d → A.carrier, G.Realize (Sum.elim x y) Fin.elim0) → φ.Realize x Fin.elim0)) ∧
  ∃ N : ℕ, ∀ A ∈ C, ∀ y : Fin d → A.carrier,
    { x : Fin m → A.carrier | G.Realize (Sum.elim x y) Fin.elim0 }.encard ≤ N

/-- An MSO formula `ordFormula(x_0, x_1)` defining a strict linear order on every structure in
`C`. -/
def DefinesLinearOrderOn {L : FirstOrder.Language.{u, v}}
    (C : Set (LStructure.{u, v, w} L)) (ordFormula : RelMSOFormula L (Fin 2) 0) : Prop :=
  ∀ A ∈ C, IsStrictTotalOrder A.carrier (fun a b => ordFormula.Realize ![a, b] Fin.elim0)

/-! ### Lexicographic Order and Lexicographic Rank Formulas -/

/-- Tuple equality formula `⋀_{j : Fin k} x_j = y_j`. -/
def tupleEqFormula {L : FirstOrder.Language.{u, v}} {α : Type} {n : ℕ} (k : ℕ)
    (x y : Fin k → α) : RelMSOFormula L α n :=
  RelMSOFormula.bigAnd ((List.finRange k).map fun j => RelMSOFormula.eq (x j) (y j))

theorem realize_tupleEqFormula {L : FirstOrder.Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Type} {n : ℕ} (k : ℕ) (x y : Fin k → α) (v : α → M) (V : Fin n → Set M) :
    (tupleEqFormula (L := L) k x y).Realize v V ↔ (fun j => v (x j)) = (fun j => v (y j)) := by
  simp only [tupleEqFormula, RelMSOFormula.realize_bigAnd, List.mem_map, List.mem_finRange,
    true_and, forall_exists_index, forall_apply_eq_imp_iff, RelMSOFormula.realize_eq, funext_iff]

/-- Strict lexicographic comparison formula `x <_{lex} y` with respect to `ordFormula`. -/
def lexLtFormula {L : FirstOrder.Language.{u, v}} {α : Type} {n : ℕ}
    (ordFormula : RelMSOFormula L (Fin 2) 0) (k : ℕ) (x y : Fin k → α) :
    RelMSOFormula L α n :=
  RelMSOFormula.bigOr ((List.finRange k).map fun j =>
    RelMSOFormula.and
      (RelMSOFormula.bigAnd (((List.finRange k).filter (· < j)).map fun t =>
        RelMSOFormula.eq (x t) (y t)))
      (ordFormula.reindex (fun i => if i = 0 then x j else y j) Fin.elim0))

/-- Strict lexicographic order on `Fin k → M` induced by a binary relation `r` on `M`. -/
private def tupleLexLt {M : Type w} (r : M → M → Prop) {k : ℕ} (a b : Fin k → M) : Prop :=
  ∃ j : Fin k, (∀ t : Fin k, t < j → a t = b t) ∧ r (a j) (b j)

private theorem realize_lexLtFormula {L : FirstOrder.Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Type} {n : ℕ} (ordFormula : RelMSOFormula L (Fin 2) 0) (k : ℕ)
    (x y : Fin k → α) (v : α → M) (V : Fin n → Set M) :
    (lexLtFormula ordFormula k x y).Realize v V ↔
      tupleLexLt (fun a b => ordFormula.Realize ![a, b] Fin.elim0)
        (fun j => v (x j)) (fun j => v (y j)) := by
  simp only [lexLtFormula, tupleLexLt, RelMSOFormula.realize_bigOr, List.mem_map,
    List.mem_finRange, true_and]
  have hStep : ∀ j : Fin k,
      (RelMSOFormula.and
        (RelMSOFormula.bigAnd (((List.finRange k).filter (· < j)).map fun t =>
          RelMSOFormula.eq (x t) (y t)))
        (ordFormula.reindex (fun i => if i = 0 then x j else y j) Fin.elim0)).Realize v V ↔
      (∀ t : Fin k, t < j → v (x t) = v (y t)) ∧
        ordFormula.Realize ![v (x j), v (y j)] Fin.elim0 := by
    intro j
    simp only [RelMSOFormula.realize_and, RelMSOFormula.realize_bigAnd, List.mem_map,
      List.mem_filter, List.mem_finRange, true_and, RelMSOFormula.realize_reindex]
    refine and_congr ?_ ?_
    · constructor
      · intro h t ht
        exact h _ ⟨t, decide_eq_true ht, rfl⟩
      · rintro h _ ⟨t, ht, rfl⟩
        exact h t (of_decide_eq_true ht)
    · have hfn : (v ∘ fun i : Fin 2 => if i = 0 then x j else y j) = ![v (x j), v (y j)] := by
        funext i; fin_cases i <;> rfl
      have hV : V ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0 := by
        funext i; exact i.elim0
      rw [hfn, hV]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, hj⟩
    exact ⟨j, (hStep j).mp hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨_, ⟨j, rfl⟩, (hStep j).mpr hj⟩

private theorem isStrictTotalOrder_tupleLexLt {M : Type w} {r : M → M → Prop}
    (hr : IsStrictTotalOrder M r) (k : ℕ) :
    IsStrictTotalOrder (Fin k → M) (tupleLexLt r) :=
  { irrefl := fun a ⟨j, _, hj⟩ => hr.irrefl (a j) hj
    trans := by
      rintro a b c ⟨j₁, heq₁, hlt₁⟩ ⟨j₂, heq₂, hlt₂⟩
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · refine ⟨j₁, fun t ht => (heq₁ t ht).trans (heq₂ t (lt_trans ht hlt)), ?_⟩
        rw [← heq₂ j₁ hlt]
        exact hlt₁
      · exact ⟨j₁, fun t ht => (heq₁ t ht).trans (heq₂ t ht), hr.trans _ _ _ hlt₁ hlt₂⟩
      · refine ⟨j₂, fun t ht => (heq₁ t (lt_trans ht hgt)).trans (heq₂ t ht), ?_⟩
        rw [heq₁ j₂ hgt]
        exact hlt₂
    trichotomous := by
      intro a b hnab hnba
      classical
      by_contra hEq
      have hex : ∃ j : Fin k, a j ≠ b j := by
        by_contra hall
        push Not at hall
        exact hEq (funext hall)
      let Sdiff : Finset (Fin k) := Finset.univ.filter fun j => a j ≠ b j
      have hSdiff : Sdiff.Nonempty := by
        obtain ⟨j, hj⟩ := hex
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
      let j₀ : Fin k := Sdiff.min' hSdiff
      have hj₀Ne : a j₀ ≠ b j₀ := (Finset.mem_filter.mp (Finset.min'_mem Sdiff hSdiff)).2
      have hj₀Min : ∀ t : Fin k, t < j₀ → a t = b t := by
        intro t ht
        by_contra hne
        have hle : j₀ ≤ t := Finset.min'_le _ t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        exact not_lt_of_ge hle ht
      have hnr1 : ¬ r (a j₀) (b j₀) := fun h => hnab ⟨j₀, hj₀Min, h⟩
      have hnr2 : ¬ r (b j₀) (a j₀) := fun h => hnba ⟨j₀, fun t ht => (hj₀Min t ht).symm, h⟩
      exact hj₀Ne (hr.trichotomous (a j₀) (b j₀) hnr1 hnr2) }

/-- MSO formula asserting that `x` is the `idx`-th (0-indexed) tuple in the strict lexicographic
order (induced by `ordFormula`) of `{ x' | G(x', y) }`. -/
def lexRankFormula {L : FirstOrder.Language.{u, v}} {k d : ℕ}
    (ordFormula : RelMSOFormula L (Fin 2) 0)
    (G : RelMSOFormula L (Fin k ⊕ Fin d) 0) (idx : ℕ) :
    RelMSOFormula L (Fin k ⊕ Fin d) 0 :=
  RelMSOFormula.and G
    (RelMSOFormula.exSigma (fun _ : Fin idx => k)
      (RelMSOFormula.and
        (RelMSOFormula.bigAnd ((List.finRange idx).map fun t =>
          G.reindex (Sum.elim (fun r => Sum.inr ⟨t, r⟩) (fun j => Sum.inl (Sum.inr j))) id))
        (RelMSOFormula.and
          (RelMSOFormula.bigAnd ((List.finRange idx).flatMap fun t₁ =>
            ((List.finRange idx).filter (t₁ < ·)).map fun t₂ =>
              lexLtFormula ordFormula k (fun r => Sum.inr ⟨t₁, r⟩) (fun r => Sum.inr ⟨t₂, r⟩)))
          (RelMSOFormula.and
            (RelMSOFormula.bigAnd ((List.finRange idx).map fun t =>
              lexLtFormula ordFormula k (fun r => Sum.inr ⟨t, r⟩) (fun r => Sum.inl (Sum.inl r))))
            (RelMSOFormula.allFin k
              (RelMSOFormula.imp
                (RelMSOFormula.and
                  (G.reindex (Sum.elim Sum.inr (fun j => Sum.inl (Sum.inl (Sum.inr j)))) id)
                  (lexLtFormula ordFormula k Sum.inr (fun r => Sum.inl (Sum.inl (Sum.inl r)))))
                (RelMSOFormula.bigOr ((List.finRange idx).map fun t =>
                  tupleEqFormula k Sum.inr (fun r => Sum.inl (Sum.inr ⟨t, r⟩))))))))))

private theorem realize_lexRankFormula {L : FirstOrder.Language.{u, v}} {M : Type w}
    [L.Structure M] {k d : ℕ}
    (ordFormula : RelMSOFormula L (Fin 2) 0)
    (G : RelMSOFormula L (Fin k ⊕ Fin d) 0) (idx : ℕ)
    (x : Fin k → M) (y : Fin d → M) :
    (lexRankFormula ordFormula G idx).Realize (Sum.elim x y) Fin.elim0 ↔
      G.Realize (Sum.elim x y) Fin.elim0 ∧
      ∃ z : Fin idx → Fin k → M,
        (∀ t, G.Realize (Sum.elim (z t) y) Fin.elim0) ∧
        (∀ t₁ t₂, t₁ < t₂ →
          tupleLexLt (fun a b => ordFormula.Realize ![a, b] Fin.elim0) (z t₁) (z t₂)) ∧
        (∀ t, tupleLexLt (fun a b => ordFormula.Realize ![a, b] Fin.elim0) (z t) x) ∧
        (∀ w : Fin k → M, G.Realize (Sum.elim w y) Fin.elim0 →
          tupleLexLt (fun a b => ordFormula.Realize ![a, b] Fin.elim0) w x →
          ∃ t, w = z t) := by
  simp only [lexRankFormula, RelMSOFormula.realize_and, RelMSOFormula.realize_exSigma,
    RelMSOFormula.realize_bigAnd, List.mem_map, List.mem_finRange, true_and,
    forall_exists_index, forall_apply_eq_imp_iff, RelMSOFormula.realize_reindex,
    List.mem_flatMap, List.mem_filter, realize_lexLtFormula, RelMSOFormula.realize_allFin,
    RelMSOFormula.realize_imp, RelMSOFormula.realize_bigOr]
  refine and_congr Iff.rfl (exists_congr fun z => ?_)
  have hG1 : ∀ t, (Sum.elim (Sum.elim x y) (fun p : Σ _ : Fin idx, Fin k => z p.1 p.2) ∘
      Sum.elim (fun r => Sum.inr ⟨t, r⟩) (fun j => Sum.inl (Sum.inr j))) =
      Sum.elim (z t) y := by
    intro t; funext s; cases s <;> rfl
  have hG2 : ∀ w : Fin k → M,
      (Sum.elim (Sum.elim (Sum.elim x y) (fun p : Σ _ : Fin idx, Fin k => z p.1 p.2)) w ∘
      Sum.elim Sum.inr (fun j => Sum.inl (Sum.inl (Sum.inr j)))) = Sum.elim w y := by
    intro w; funext s; cases s <;> rfl
  simp only [hG1, hG2, Function.comp_id, Sum.elim_inl, Sum.elim_inr]
  refine and_congr Iff.rfl (and_congr ?_ (and_congr Iff.rfl ?_))
  · constructor
    · intro h t₁ t₂ ht
      exact (realize_lexLtFormula ordFormula k _ _ _ _).mp (h _ t₁ t₂ ⟨decide_eq_true ht, rfl⟩)
    · rintro h _ t₁ t₂ ⟨ht, rfl⟩
      exact (realize_lexLtFormula ordFormula k _ _ _ _).mpr (h t₁ t₂ (of_decide_eq_true ht))
  · refine forall_congr' fun w => ?_
    constructor
    · intro h hGw hlt
      obtain ⟨_, ⟨t, rfl⟩, heq⟩ := h ⟨hGw, hlt⟩
      rw [realize_tupleEqFormula] at heq
      exact ⟨t, heq⟩
    · rintro h ⟨hGw, hlt⟩
      obtain ⟨t, rfl⟩ := h hGw hlt
      refine ⟨_, ⟨t, rfl⟩, ?_⟩
      rw [realize_tupleEqFormula]
      rfl

/-- Uniqueness of the `idx`-th tuple in strict lexicographic order. -/
private theorem lexRankFormula_unique_x {L : FirstOrder.Language.{u, v}} {M : Type w}
    [L.Structure M] {k d : ℕ}
    {ordFormula : RelMSOFormula L (Fin 2) 0}
    (hord : IsStrictTotalOrder M (fun a b => ordFormula.Realize ![a, b] Fin.elim0))
    (G : RelMSOFormula L (Fin k ⊕ Fin d) 0) (idx : ℕ)
    {y : Fin d → M} {x₁ x₂ : Fin k → M}
    (h₁ : (lexRankFormula ordFormula G idx).Realize (Sum.elim x₁ y) Fin.elim0)
    (h₂ : (lexRankFormula ordFormula G idx).Realize (Sum.elim x₂ y) Fin.elim0) :
    x₁ = x₂ := by
  have hlex := isStrictTotalOrder_tupleLexLt hord k
  let lt := tupleLexLt (k := k) (fun a b : M => ordFormula.Realize ![a, b] Fin.elim0)
  have hnotLt : ∀ a b,
      (lexRankFormula ordFormula G idx).Realize (Sum.elim a y) Fin.elim0 →
      (lexRankFormula ordFormula G idx).Realize (Sum.elim b y) Fin.elim0 →
      ¬ lt a b := by
    intro a b ha hb hab
    rw [realize_lexRankFormula (M := M)] at ha hb
    rcases ha with ⟨hGa, za, hGza, hzaMono, hzaLt, _⟩
    rcases hb with ⟨_, zb, _, _, _, hzbCov⟩
    let f : Fin (idx + 1) → Fin idx := fun i =>
      Fin.lastCases
        (Classical.choose (hzbCov a hGa hab))
        (fun t => Classical.choose (hzbCov (za t) (hGza t) (hlex.trans _ _ _ (hzaLt t) hab))) i
    have hfVal : ∀ i, zb (f i) = Fin.lastCases a za i := by
      intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa [f] using (Classical.choose_spec (hzbCov a hGa hab)).symm
      · intro t
        simpa [f] using (Classical.choose_spec
          (hzbCov (za t) (hGza t) (hlex.trans _ _ _ (hzaLt t) hab))).symm
    have hfinj : Function.Injective f := by
      intro i₁ i₂ heq
      have hval : Fin.lastCases (motive := fun _ => Fin k → M) a za i₁ =
          Fin.lastCases (motive := fun _ => Fin k → M) a za i₂ := by
        rw [← hfVal i₁, ← hfVal i₂, heq]
      revert hval
      refine Fin.lastCases ?_ ?_ i₁
      · refine Fin.lastCases ?_ ?_ i₂
        · intro _; rfl
        · intro t hval
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hval
          exact (hlex.irrefl a (hval ▸ hzaLt t)).elim
      · intro t₁
        refine Fin.lastCases ?_ ?_ i₂
        · intro hval
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hval
          exact (hlex.irrefl a (hval.symm ▸ hzaLt t₁)).elim
        · intro t₂ hval
          simp only [Fin.lastCases_castSucc] at hval
          rcases lt_trichotomy t₁ t₂ with h | rfl | h
          · exact (hlex.irrefl (za t₁) (hval ▸ hzaMono t₁ t₂ h)).elim
          · rfl
          · exact (hlex.irrefl (za t₂) (hval.symm ▸ hzaMono t₂ t₁ h)).elim
    have hcard := Fintype.card_le_of_injective f hfinj
    simp only [Fintype.card_fin] at hcard
    omega
  exact hlex.trichotomous x₁ x₂ (hnotLt x₁ x₂ h₁ h₂) (hnotLt x₂ x₁ h₂ h₁)

/-- Existence and uniqueness of the rank `idx < N` of any `x` with `G(x, y)` when
`{ x' | G(x', y) }.encard ≤ N`. -/
private theorem lexRankFormula_exists_unique_idx {L : FirstOrder.Language.{u, v}} {M : Type w}
    [L.Structure M] {k d N : ℕ}
    {ordFormula : RelMSOFormula L (Fin 2) 0}
    (hord : IsStrictTotalOrder M (fun a b => ordFormula.Realize ![a, b] Fin.elim0))
    (G : RelMSOFormula L (Fin k ⊕ Fin d) 0)
    {y : Fin d → M}
    (hcard : { x : Fin k → M | G.Realize (Sum.elim x y) Fin.elim0 }.encard ≤ N)
    {x : Fin k → M} (hx : G.Realize (Sum.elim x y) Fin.elim0) :
    ∃! idx : Fin N, (lexRankFormula ordFormula G idx.1).Realize (Sum.elim x y) Fin.elim0 := by
  classical
  have hlex := isStrictTotalOrder_tupleLexLt hord k
  let lt := tupleLexLt (k := k) (fun a b : M => ordFormula.Realize ![a, b] Fin.elim0)
  let S : Set (Fin k → M) := { w | G.Realize (Sum.elim w y) Fin.elim0 }
  have hSfin : S.Finite := Set.finite_of_encard_le_coe hcard
  let T : Set (Fin k → M) := { w ∈ S | lt w x }
  have hTsub : T ⊆ S := fun _ hw => hw.1
  have hTfin : T.Finite := hSfin.subset hTsub
  let FT : Finset (Fin k → M) := hTfin.toFinset
  let FS : Finset (Fin k → M) := hSfin.toFinset
  have hFTss : FT ⊂ FS := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun w hw => ?_, fun hEq => ?_⟩
    · exact hSfin.mem_toFinset.mpr (hTsub (hTfin.mem_toFinset.mp hw))
    · have hxFT : x ∈ FT := hEq ▸ hSfin.mem_toFinset.mpr hx
      exact hlex.irrefl x (hTfin.mem_toFinset.mp hxFT).2
  have hFSle : FS.card ≤ N := by
    have h1 : (FS.card : ℕ∞) = S.encard := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
    exact Nat.cast_le.mp (h1 ▸ hcard)
  have hFTlt : FT.card < N := lt_of_lt_of_le (Finset.card_lt_card hFTss) hFSle
  let _ : LinearOrder (Fin k → M) := linearOrderOfSTO lt
  have hlt_eq : ∀ a b : Fin k → M, (a < b) = lt a b := fun _ _ => rfl
  let iso := FT.orderIsoOfFin rfl
  refine ⟨⟨FT.card, hFTlt⟩, ?_, ?_⟩
  · dsimp only
    rw [realize_lexRankFormula (M := M)]
    refine ⟨hx, fun t => (iso t).1, ?_, ?_, ?_, ?_⟩
    · intro t
      exact (hTfin.mem_toFinset.mp (iso t).2).1
    · intro t₁ t₂ ht
      exact iso.strictMono ht
    · intro t
      exact (hTfin.mem_toFinset.mp (iso t).2).2
    · intro w hGw hltw
      have hwFT : w ∈ FT := hTfin.mem_toFinset.mpr ⟨hGw, hltw⟩
      exact ⟨iso.symm ⟨w, hwFT⟩, by simp⟩
  · intro idx' hidx'
    ext
    rw [realize_lexRankFormula (M := M)] at hidx'
    rcases hidx' with ⟨_, z, hGz, hzMono, hzLt, hzCov⟩
    have hzinj : Function.Injective z := by
      intro t₁ t₂ heq
      rcases lt_trichotomy t₁ t₂ with h | rfl | h
      · exact (hlex.irrefl (z t₁) (heq ▸ hzMono t₁ t₂ h)).elim
      · rfl
      · exact (hlex.irrefl (z t₂) (heq.symm ▸ hzMono t₂ t₁ h)).elim
    have hImg : Finset.univ.image z = FT := by
      ext w
      simp only [Finset.mem_image, Finset.mem_univ, true_and, FT, Set.Finite.mem_toFinset, T]
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨hGz t, hzLt t⟩
      · rintro ⟨hGw, hltw⟩
        obtain ⟨t, rfl⟩ := hzCov w hGw hltw
        exact ⟨t, rfl⟩
    calc idx'.1 = (Finset.univ : Finset (Fin idx'.1)).card := (Fintype.card_fin _).symm
      _ = (Finset.univ.image z).card := (Finset.card_image_of_injective _ hzinj).symm
      _ = FT.card := congrArg Finset.card hImg

/-! ### Proposition 3.3 (`prop:interpretation-parameter`) -/

/-- Build the `d`-dimensional reparameterized MSO interpretation `h` from `f` and component
reparameterizations `G_q` with preimage bounds `N_q`. -/
def reparamInterpretation {L : FirstOrder.Language.{u, v}} {L' : FirstOrder.Language.{u', v'}}
    (f : MSOInterpretation L L')
    (ordFormula : RelMSOFormula L (Fin 2) 0)
    (rdim : f.Q → ℕ)
    (G : (q : f.Q) → RelMSOFormula L (Fin (f.dim q) ⊕ Fin (rdim q)) 0)
    (N : f.Q → ℕ) : MSOInterpretation L L' where
  Q := Σ q : f.Q, Fin (N q)
  fintypeQ :=
    let _ : Fintype f.Q := f.fintypeQ
    inferInstance
  dim p := rdim p.1
  univFormula p :=
    RelMSOFormula.exFin (f.dim p.1)
      ((lexRankFormula ordFormula (G p.1) p.2.1).reindex
        (Sum.elim Sum.inr Sum.inl) id)
  relFormula {l} R ps :=
    RelMSOFormula.exSigma (fun j => f.dim (ps j).1)
      (RelMSOFormula.and
        (RelMSOFormula.bigAnd ((List.finRange l).map fun j =>
          (lexRankFormula ordFormula (G (ps j).1) (ps j).2.1).reindex
            (Sum.elim (fun r => Sum.inr ⟨j, r⟩) (fun r => Sum.inl ⟨j, r⟩)) id))
        ((f.relFormula R (fun j => (ps j).1)).reindex Sum.inr id))

/-- Uniform MSO isomorphism formulas between `f` and `reparamInterpretation f ...` (`main.tex:590`).
For each component `p = (q, i)` of `h`, `isoFormula p` defines the graph of the isomorphism on
component `p` into component `q`. -/
def reparamIsoFormula {L : FirstOrder.Language.{u, v}} {L' : FirstOrder.Language.{u', v'}}
    (f : MSOInterpretation L L')
    (ordFormula : RelMSOFormula L (Fin 2) 0)
    (rdim : f.Q → ℕ)
    (G : (q : f.Q) → RelMSOFormula L (Fin (f.dim q) ⊕ Fin (rdim q)) 0)
    (N : f.Q → ℕ) (p : Σ q : f.Q, Fin (N q)) :
    RelMSOFormula L (Fin (f.dim p.1) ⊕ Fin (rdim p.1)) 0 :=
  lexRankFormula ordFormula (G p.1) p.2.1

/-- Private helper constructing the uniform `L'`-isomorphism
`(reparamInterpretation ...).Model A.carrier ≃[L'] f.Model A.carrier` and its MSO graph formula
characterization for a fixed `A ∈ C`. -/
private theorem reparamInterpretation_iso_for_structure
    {L : FirstOrder.Language.{u, v}} {L' : FirstOrder.Language.{u', v'}} [L'.IsRelational]
    {C : Set (LStructure.{u, v, w} L)}
    {ordFormula : RelMSOFormula L (Fin 2) 0} (hord : DefinesLinearOrderOn C ordFormula)
    (f : MSOInterpretation L L') (rdim : f.Q → ℕ)
    (G : (q : f.Q) → RelMSOFormula L (Fin (f.dim q) ⊕ Fin (rdim q)) 0)
    (N : f.Q → ℕ)
    (hG : ∀ q : f.Q, IsRelReparameterization C (f.univFormula q) (G q))
    (hN : ∀ q : f.Q, ∀ A ∈ C, ∀ y : Fin (rdim q) → A.carrier,
      { x : Fin (f.dim q) → A.carrier | (G q).Realize (Sum.elim x y) Fin.elim0 }.encard ≤ N q)
    {A : LStructure.{u, v, w} L} (hA : A ∈ C) :
    let h := reparamInterpretation f ordFormula rdim G N
    ∃ e : h.Model A.carrier ≃[L'] f.Model A.carrier,
      ∀ (p : h.Q) (x : Fin (f.dim p.1) → A.carrier) (y : Fin (h.dim p) → A.carrier),
        (reparamIsoFormula f ordFormula rdim G N p).Realize (Sum.elim x y) Fin.elim0 ↔
          ∃ (hy : (h.univFormula p).Realize y Fin.elim0)
            (hx : (f.univFormula p.1).Realize x Fin.elim0),
            e ⟨p, y, hy⟩ = ⟨p.1, x, hx⟩ := by
  classical
  intro h
  have hAord := hord A hA
  have hUniv : ∀ (p : h.Q) (y : Fin (rdim p.1) → A.carrier),
      (h.univFormula p).Realize y Fin.elim0 ↔
        ∃ x : Fin (f.dim p.1) → A.carrier,
          (lexRankFormula ordFormula (G p.1) p.2.1).Realize (Sum.elim x y) Fin.elim0 := by
    intro p y
    change (RelMSOFormula.exFin (f.dim p.1)
        ((lexRankFormula ordFormula (G p.1) p.2.1).reindex (Sum.elim Sum.inr Sum.inl) id)).Realize
        y Fin.elim0 ↔ _
    rw [RelMSOFormula.realize_exFin]
    refine exists_congr fun x => ?_
    rw [RelMSOFormula.realize_reindex, Function.comp_id]
    have hfn : (Sum.elim y x ∘ Sum.elim Sum.inr Sum.inl) = Sum.elim x y := by
      funext s; cases s <;> rfl
    rw [hfn]
  let toF : h.Model A.carrier → f.Model A.carrier := fun m =>
    let hex := (hUniv m.1 m.2.1).mp m.2.2
    let x := Classical.choose hex
    have hrank : (lexRankFormula ordFormula (G m.1.1) m.1.2.1).Realize
        (Sum.elim x m.2.1) Fin.elim0 := Classical.choose_spec hex
    have hGx : (G m.1.1).Realize (Sum.elim x m.2.1) Fin.elim0 :=
      ((realize_lexRankFormula ordFormula (G m.1.1) m.1.2.1 x m.2.1).mp hrank).1
    ⟨m.1.1, x, ((hG m.1.1).1 A hA x).2 ⟨m.2.1, hGx⟩⟩
  have hToFRank : ∀ m : h.Model A.carrier,
      (lexRankFormula ordFormula (G m.1.1) m.1.2.1).Realize
        (Sum.elim (toF m).2.1 m.2.1) Fin.elim0 := fun m =>
    Classical.choose_spec ((hUniv m.1 m.2.1).mp m.2.2)
  let toH : f.Model A.carrier → h.Model A.carrier := fun m =>
    let hexY := ((hG m.1).1 A hA m.2.1).1 m.2.2
    let y := Classical.choose hexY
    have hGy : (G m.1).Realize (Sum.elim m.2.1 y) Fin.elim0 := (Classical.choose_spec hexY).1
    let hexI := lexRankFormula_exists_unique_idx hAord (G m.1) (hN m.1 A hA y) hGy
    let i := Classical.choose hexI
    have hrank : (lexRankFormula ordFormula (G m.1) i.1).Realize (Sum.elim m.2.1 y) Fin.elim0 :=
      (Classical.choose_spec hexI).1
    ⟨⟨m.1, i⟩, y, (hUniv ⟨m.1, i⟩ y).mpr ⟨m.2.1, hrank⟩⟩
  have hLeft : Function.LeftInverse toH toF := by
    rintro ⟨⟨q, i⟩, y, hy⟩
    have hrank := hToFRank ⟨⟨q, i⟩, y, hy⟩
    have hGx : (G q).Realize (Sum.elim (toF ⟨⟨q, i⟩, y, hy⟩).2.1 y) Fin.elim0 :=
      ((realize_lexRankFormula ordFormula (G q) i.1 _ y).mp hrank).1
    set x := (toF ⟨⟨q, i⟩, y, hy⟩).2.1
    set hx := (toF ⟨⟨q, i⟩, y, hy⟩).2.2
    set hexY := ((hG q).1 A hA x).1 hx
    set y' := Classical.choose hexY
    have hGy' : (G q).Realize (Sum.elim x y') Fin.elim0 := (Classical.choose_spec hexY).1
    have hEqY : y' = y := ((Classical.choose_spec hexY).2 y hGx).symm
    set hexI := lexRankFormula_exists_unique_idx hAord (G q) (hN q A hA y') hGy'
    set i' := Classical.choose hexI
    have hi'rank : (lexRankFormula ordFormula (G q) i'.1).Realize (Sum.elim x y') Fin.elim0 :=
      (Classical.choose_spec hexI).1
    have hEqI : i' = i :=
      (lexRankFormula_exists_unique_idx hAord (G q) (hN q A hA y) hGx).unique
        (hEqY ▸ hi'rank) hrank
    have hMkEq : ∀ (j : Fin (N q)) (z : Fin (rdim q) → A.carrier)
        (hz : (h.univFormula ⟨q, j⟩).Realize z Fin.elim0),
        j = i → z = y → (⟨⟨q, j⟩, z, hz⟩ : h.Model A.carrier) = ⟨⟨q, i⟩, y, hy⟩ := by
      rintro j z hz rfl rfl
      rfl
    exact hMkEq i' y' ((hUniv ⟨q, i'⟩ y').mpr ⟨x, hi'rank⟩) hEqI hEqY
  have hRight : Function.RightInverse toH toF := by
    rintro ⟨q, x, hx⟩
    set hexY := ((hG q).1 A hA x).1 hx
    set y := Classical.choose hexY
    have hGy : (G q).Realize (Sum.elim x y) Fin.elim0 := (Classical.choose_spec hexY).1
    set hexI := lexRankFormula_exists_unique_idx hAord (G q) (hN q A hA y) hGy
    set i := Classical.choose hexI
    have hrank : (lexRankFormula ordFormula (G q) i.1).Realize (Sum.elim x y) Fin.elim0 :=
      (Classical.choose_spec hexI).1
    have hrank2 := hToFRank ⟨⟨q, i⟩, y, (hUniv ⟨q, i⟩ y).mpr ⟨x, hrank⟩⟩
    have hxEq : (toF ⟨⟨q, i⟩, y, (hUniv ⟨q, i⟩ y).mpr ⟨x, hrank⟩⟩).2.1 = x :=
      lexRankFormula_unique_x hAord (G q) i.1 hrank2 hrank
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext hxEq))
  let equiv : h.Model A.carrier ≃[L'] f.Model A.carrier :=
    { toFun := toF
      invFun := toH
      left_inv := hLeft
      right_inv := hRight
      map_fun' := fun {n} fn _ => (IsEmpty.false fn).elim
      map_rel' := by
        intro l R ms
        let ps : Fin l → Σ q : f.Q, Fin (N q) := fun j => (ms j).1
        let yv : (Σ i : Fin l, Fin (rdim (ps i).1)) → A.carrier := fun p => (ms p.1).2.1 p.2
        have hLHS : FirstOrder.Language.Structure.RelMap R (toF ∘ ms) ↔
            (f.relFormula R (fun j => (ps j).1)).Realize
              (fun p => (toF (ms p.1)).2.1 p.2) Fin.elim0 := Iff.rfl
        have hRHS : FirstOrder.Language.Structure.RelMap R ms ↔
            (RelMSOFormula.exSigma (fun j => f.dim (ps j).1)
              (RelMSOFormula.and
                (RelMSOFormula.bigAnd ((List.finRange l).map fun j =>
                  (lexRankFormula ordFormula (G (ps j).1) (ps j).2.1).reindex
                    (Sum.elim (fun r => Sum.inr ⟨j, r⟩) (fun r => Sum.inl ⟨j, r⟩)) id))
                ((f.relFormula R (fun j => (ps j).1)).reindex Sum.inr id))).Realize
              yv Fin.elim0 := Iff.rfl
        rw [hLHS, hRHS, RelMSOFormula.realize_exSigma]
        simp only [RelMSOFormula.realize_and, RelMSOFormula.realize_bigAnd, List.mem_map,
          List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff,
          RelMSOFormula.realize_reindex, Function.comp_id]
        have hCompEq : ∀ (w : (j : Fin l) → Fin (f.dim (ps j).1) → A.carrier) (j : Fin l),
            (Sum.elim yv (fun p : Σ i : Fin l, Fin (f.dim (ps i).1) => w p.1 p.2) ∘
              Sum.elim (fun r => Sum.inr ⟨j, r⟩) (fun r => Sum.inl ⟨j, r⟩)) =
              Sum.elim (w j) (ms j).2.1 := by
          intro w j; funext s; cases s <;> rfl
        simp only [hCompEq]
        constructor
        · intro hRel
          exact ⟨fun j => (toF (ms j)).2.1, fun j => hToFRank (ms j), hRel⟩
        · rintro ⟨w, hwRank, hwRel⟩
          have hwEq : ∀ j, w j = (toF (ms j)).2.1 := fun j =>
            lexRankFormula_unique_x hAord (G (ps j).1) (ps j).2.1
              (hwRank j) (hToFRank (ms j))
          have hFunEq : (fun p : Σ j : Fin l, Fin (f.dim (ps j).1) => w p.1 p.2) =
              (fun p : Σ j : Fin l, Fin (f.dim (ps j).1) => (toF (ms p.1)).2.1 p.2) := by
            funext ⟨j, r⟩
            exact congrFun (hwEq j) r
          simpa [hFunEq] using hwRel }
  refine ⟨equiv, fun p x y => ?_⟩
  constructor
  · intro hrank
    have hy : (h.univFormula p).Realize y Fin.elim0 := (hUniv p y).mpr ⟨x, hrank⟩
    have hGx : (G p.1).Realize (Sum.elim x y) Fin.elim0 :=
      ((realize_lexRankFormula ordFormula (G p.1) p.2.1 x y).mp hrank).1
    have hx : (f.univFormula p.1).Realize x Fin.elim0 := ((hG p.1).1 A hA x).2 ⟨y, hGx⟩
    refine ⟨hy, hx, ?_⟩
    have hrank2 := hToFRank ⟨p, y, hy⟩
    have hxEq : (toF ⟨p, y, hy⟩).2.1 = x :=
      lexRankFormula_unique_x hAord (G p.1) p.2.1 hrank2 hrank
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext hxEq))
  · rintro ⟨hy, hx, heq⟩
    have hrank := hToFRank ⟨p, y, hy⟩
    have hEqX : (toF ⟨p, y, hy⟩).2.1 = x := by
      have hSub : (toF ⟨p, y, hy⟩).2 = ⟨x, hx⟩ := eq_of_heq (Sigma.mk.inj heq).2
      exact congrArg Subtype.val hSub
    rwa [hEqX] at hrank

/-- Proposition 3.3 (`prop:interpretation-parameter`, `main.tex:583-593`):
Let `C` be a class of `L`-structures equipped with an MSO-definable linear order `ordFormula`.
If each universe formula `f.univFormula q` admits an MSO reparameterization `G q` of dimension
`rdim q ≤ d`, then there exists a `d`-dimensional MSO interpretation `h` equivalent to `f` over
`C`, together with a uniform family of MSO formulas `isoFormula` that defines an `L'`-isomorphism
`h.Model A.carrier ≃[L'] f.Model A.carrier` in every `A ∈ C`. -/
theorem interpretation_reparameterization
    {L : FirstOrder.Language.{u, v}} {L' : FirstOrder.Language.{u', v'}} [L'.IsRelational]
    (C : Set (LStructure.{u, v, w} L))
    (ordFormula : RelMSOFormula L (Fin 2) 0) (hord : DefinesLinearOrderOn C ordFormula)
    (f : MSOInterpretation L L') (d : ℕ)
    (hreparam : ∀ q : f.Q, ∃ (rdim : ℕ), rdim ≤ d ∧
      ∃ G : RelMSOFormula L (Fin (f.dim q) ⊕ Fin rdim) 0,
        IsRelReparameterization C (f.univFormula q) G) :
    ∃ (h : MSOInterpretation L L'),
      h.IsDim d ∧
      f.EquivOn C h ∧
      ∃ (compMap : h.Q → f.Q)
        (isoFormula : (p : h.Q) → RelMSOFormula L (Fin (f.dim (compMap p)) ⊕ Fin (h.dim p)) 0),
        ∀ A ∈ C, ∃ e : h.Model A.carrier ≃[L'] f.Model A.carrier,
          ∀ (p : h.Q) (x : Fin (f.dim (compMap p)) → A.carrier) (y : Fin (h.dim p) → A.carrier),
            (isoFormula p).Realize (Sum.elim x y) Fin.elim0 ↔
              ∃ (hy : (h.univFormula p).Realize y Fin.elim0)
                (hx : (f.univFormula (compMap p)).Realize x Fin.elim0),
                e ⟨p, y, hy⟩ = ⟨compMap p, x, hx⟩ := by
  classical
  choose rdim hrdim G hG using hreparam
  choose N hN using fun q => (hG q).2
  let h := reparamInterpretation f ordFormula rdim G N
  refine ⟨h, fun p => hrdim p.1, ?_, fun p => p.1, reparamIsoFormula f ordFormula rdim G N, ?_⟩
  · intro A hA
    obtain ⟨e, _⟩ := reparamInterpretation_iso_for_structure hord f rdim G N hG hN hA
    exact ⟨e.symm⟩
  · intro A hA
    exact reparamInterpretation_iso_for_structure hord f rdim G N hG hN hA

/-! ### Bridge from Labelled Chains (`Chain k`) to Relational Signatures -/

/-- The relational signature `{ <, P_0, ..., P_{k-1} }` of `k`-labelled chains. -/
@[expose]
def chainLanguage (k : ℕ) : FirstOrder.Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 1 => Fin k
    | 2 => Unit
    | _ => Empty

instance (k : ℕ) : (chainLanguage k).IsRelational :=
  fun _ => inferInstanceAs (IsEmpty Empty)

/-- View a `k`-labelled chain as a `chainLanguage k` structure. -/
@[expose]
def Chain.toLStructure {k : ℕ} (M : Chain.{u} k) : LStructure.{0, 0, u} (chainLanguage k) where
  carrier := M.carrier
  str :=
    { funMap := fun fn => fn.elim
      RelMap := fun {l} R args =>
        match l, R, args with
        | 1, p, a => M.pred p (a 0)
        | 2, (), a => a 0 < a 1 }

/-- The order symbol `<` as a `RelMSOFormula` over `chainLanguage k`. -/
def chainOrdFormula (k : ℕ) : RelMSOFormula (chainLanguage k) (Fin 2) 0 :=
  RelMSOFormula.rel (l := 2) () id

/-- Every class of `k`-labelled chains is equipped with the MSO-definable linear order
`chainOrdFormula k`. -/
theorem definesLinearOrderOn_chains {k : ℕ} (C : Set (Chain.{u} k)) :
    DefinesLinearOrderOn (Chain.toLStructure '' C) (chainOrdFormula k) := by
  rintro _ ⟨M, _, rfl⟩
  let _ : LinearOrder M.toLStructure.carrier := M.linearOrder
  exact
    { irrefl := fun a => lt_irrefl a
      trans := fun _ _ _ => lt_trans
      trichotomous := fun a b h1 h2 => le_antisymm (not_lt.mp h2) (not_lt.mp h1) }

/-- Faithful translation of `ChainMSOFormula k m n` into
`RelMSOFormula (chainLanguage k) (Fin m) n`. -/
def ChainMSOFormula.toRel {k : ℕ} :
    {m n : ℕ} → ChainMSOFormula k m n → RelMSOFormula (chainLanguage k) (Fin m) n
  | _, _, ChainMSOFormula.lt x y => RelMSOFormula.rel (l := 2) () ![x, y]
  | _, _, ChainMSOFormula.eq x y => RelMSOFormula.eq x y
  | _, _, ChainMSOFormula.pred p x => RelMSOFormula.rel (l := 1) p ![x]
  | _, _, ChainMSOFormula.mem x X => RelMSOFormula.mem x X
  | _, _, ChainMSOFormula.falsum => RelMSOFormula.falsum
  | _, _, ChainMSOFormula.imp φ ψ => RelMSOFormula.imp φ.toRel ψ.toRel
  | _, _, ChainMSOFormula.ex φ =>
      RelMSOFormula.ex (φ.toRel.reindex (Fin.lastCases none some) id)
  | _, _, ChainMSOFormula.exSet φ => RelMSOFormula.exSet φ.toRel

theorem ChainMSOFormula.realize_toRel {k : ℕ} (M : Chain.{u} k) :
    ∀ {m n : ℕ} (φ : ChainMSOFormula k m n) (v : Fin m → M.carrier) (V : Fin n → Set M.carrier),
      @RelMSOFormula.Realize (chainLanguage k) M.toLStructure.carrier M.toLStructure.str
        (Fin m) n φ.toRel v V ↔ φ.Realize M v V
  | _, _, ChainMSOFormula.lt _ _, _, _ => Iff.rfl
  | _, _, ChainMSOFormula.eq _ _, _, _ => Iff.rfl
  | _, _, ChainMSOFormula.pred _ _, _, _ => Iff.rfl
  | _, _, ChainMSOFormula.mem _ _, _, _ => Iff.rfl
  | _, _, ChainMSOFormula.falsum, _, _ => Iff.rfl
  | _, _, ChainMSOFormula.imp φ ψ, v, V => by
      change (_ → _) ↔ (φ.Realize M v V → ψ.Realize M v V)
      rw [ChainMSOFormula.realize_toRel M φ v V, ChainMSOFormula.realize_toRel M ψ v V]
  | _, _, ChainMSOFormula.ex φ, v, V => by
      let _ : (chainLanguage k).Structure M.carrier := M.toLStructure.str
      change (RelMSOFormula.ex (φ.toRel.reindex (Fin.lastCases none some) id)).Realize v V ↔
        φ.ex.Realize M v V
      rw [RelMSOFormula.realize_ex, ChainMSOFormula.realize_ex]
      refine exists_congr fun a => ?_
      rw [RelMSOFormula.realize_reindex, Function.comp_id]
      have hfn : Option.elim' a v ∘ Fin.lastCases none some = Fin.snoc v a := by
        funext i
        refine Fin.lastCases ?_ ?_ i <;> simp
      rw [hfn]
      exact ChainMSOFormula.realize_toRel M φ (Fin.snoc v a) V
  | _, _, ChainMSOFormula.exSet φ, v, V => by
      let _ : (chainLanguage k).Structure M.carrier := M.toLStructure.str
      change (RelMSOFormula.exSet φ.toRel).Realize v V ↔ φ.exSet.Realize M v V
      rw [RelMSOFormula.realize_exSet, ChainMSOFormula.realize_exSet]
      exact exists_congr fun S => ChainMSOFormula.realize_toRel M φ v (Fin.snoc V S)

/-- Chain-level reparameterization `IsReparameterization` translates directly to relational
reparameterization `IsRelReparameterization`. -/
theorem isRelReparameterization_of_isReparameterization {k m d : ℕ}
    {C : Set (CountableChain k)} {φ : ChainMSOFormula k m 0} {G : ChainMSOFormula k (m + d) 0}
    (h : IsReparameterization C φ d G) :
    IsRelReparameterization ((fun M : CountableChain k => M.toChain.toLStructure) '' C) φ.toRel
      (G.toRel.reindex (Fin.addCases Sum.inl Sum.inr) id) := by
  have hG : ∀ (M : Chain.{0} k) (x : Fin m → M.carrier) (y : Fin d → M.carrier),
      @RelMSOFormula.Realize (chainLanguage k) M.toLStructure.carrier M.toLStructure.str
        (Fin m ⊕ Fin d) 0 (G.toRel.reindex (Fin.addCases Sum.inl Sum.inr) id)
        (Sum.elim x y) Fin.elim0 ↔
      G.Realize M (Fin.append x y) Fin.elim0 := by
    intro M x y
    let _ : (chainLanguage k).Structure M.carrier := M.toLStructure.str
    change (G.toRel.reindex (Fin.addCases Sum.inl Sum.inr) id).Realize (Sum.elim x y) Fin.elim0 ↔
      G.Realize M (Fin.append x y) Fin.elim0
    rw [RelMSOFormula.realize_reindex, Function.comp_id]
    have hfn : Sum.elim x y ∘ Fin.addCases Sum.inl Sum.inr = Fin.append x y := by
      funext i
      refine Fin.addCases ?_ ?_ i <;> simp
    rw [hfn]
    exact ChainMSOFormula.realize_toRel M G (Fin.append x y) Fin.elim0
  refine ⟨?_, ?_⟩
  · rintro _ ⟨M, hM, rfl⟩ x
    let _ : (chainLanguage k).Structure M.toChain.toLStructure.carrier := M.toChain.toLStructure.str
    constructor
    · intro hφ
      have hφ' := (ChainMSOFormula.realize_toRel M.toChain φ x Fin.elim0).mp hφ
      obtain ⟨y, hy⟩ := (h.same_domain M hM x).mp hφ'
      refine ⟨y, (hG M.toChain x y).mpr hy, fun y' hy' => ?_⟩
      exact h.functional M hM x y' y ((hG M.toChain x y').mp hy') hy
    · rintro ⟨y, hy⟩
      exact (ChainMSOFormula.realize_toRel M.toChain φ x Fin.elim0).mpr
        ((h.same_domain M hM x).mpr ⟨y, (hG M.toChain x y).mp hy⟩)
  · obtain ⟨N, hN⟩ := h.bounded_preimage
    refine ⟨N, ?_⟩
    rintro _ ⟨M, hM, rfl⟩ y
    have hEq : { x : Fin m → M.toChain.toLStructure.carrier |
        @RelMSOFormula.Realize (chainLanguage k) M.toChain.toLStructure.carrier
          M.toChain.toLStructure.str (Fin m ⊕ Fin d) 0
          (G.toRel.reindex (Fin.addCases Sum.inl Sum.inr) id) (Sum.elim x y) Fin.elim0 } =
        { x : Fin m → M.carrier | G.Realize M.toChain (Fin.append x y) Fin.elim0 } := by
      ext x
      exact hG M.toChain x y
    exact hEq.symm ▸ hN M hM y

end Papers.arxiv_2605_18248

end
