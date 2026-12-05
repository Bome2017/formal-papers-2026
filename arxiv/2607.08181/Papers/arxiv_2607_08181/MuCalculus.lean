module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Lehr, Florian Bruse, "Finite
   Convergence of the Modal Mu-Calculus on Almost-Periodic Words", arXiv:2607.08181,
   https://arxiv.org/abs/2607.08181. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.OmegaSequence.Defs
public import Mathlib.Order.FixedPoints

import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order

/-!
# Linear-Time μ-Calculus Syntax, Semantics, and Bottom-Up Unfoldings

Formalizes the syntax and semantics of the Linear-Time μ-calculus `L_μ` (`main.tex:230-264`),
bottom-up fixpoint unfoldings (`def:unfolding`, `main.tex:286-295`), and finite convergence
definitions (`def:finite-unfolding`, `main.tex:298-305`) of Lehr and Bruse,
*Finite Convergence of the Modal μ-Calculus on Almost-Periodic Words* (`arXiv:2607.08181`).

## Main definitions

* `updateEnv`: classical point update for variable assignments.
* `FixpointOp`, `Formula`: syntax of `L_μ` over alphabet `α` and variable type `Var`.
* `Formula.WellFormed`, `Formula.IsClosed`, `Formula.sem`: well-formedness (even negation
  parity of bound variables), closedness, and Knaster-Tarski semantics on `Cslib.ωSequence α`.
* `Formula.unfold`: bottom-up `n`-th syntactic unfolding (`def:unfolding`).
* `EquivToUnfolding`, `HasFiniteConvergence`, `HasUniformFiniteConvergence`: finite convergence
  notions (`def:finite-unfolding`).

## Main results

* `Formula.sem_mono_signed`: polarity-respecting monotonicity/antitonicity of `Formula.sem`.
* `Formula.sem_fp_mu_eq_lfp`, `Formula.sem_fp_nu_eq_gfp`: bridge to `OrderHom.lfp` and
  `OrderHom.gfp`.
* `Formula.sem_substEnv_of_avoid`, `Formula.unfold_substEnv_of_avoid`: capture-avoiding
  substitution laws for semantics and bottom-up unfoldings.
-/

public section

namespace Papers.arxiv_2607_08181

open Cslib Cslib.ωSequence

universe u v w

variable {α : Type u} {Var : Type v}

/-! ### Variable-Environment Update Helper -/

/-- Classical point update of a variable assignment `f[X ↦ v]`. -/
noncomputable def updateEnv {β : Type w} (f : Var → β) (X : Var) (v : β) (Y : Var) : β :=
  @ite _ (Y = X) (Classical.propDecidable _) v (f Y)

@[simp]
theorem updateEnv_self {β : Type w} (f : Var → β) (X : Var) (v : β) :
    updateEnv f X v X = v := by
  simp [updateEnv]

theorem updateEnv_of_ne {β : Type w} (f : Var → β) {X Y : Var} (v : β) (h : Y ≠ X) :
    updateEnv f X v Y = f Y := by
  simp [updateEnv, h]

theorem updateEnv_idem {β : Type w} (f : Var → β) (X : Var) (v₁ v₂ : β) :
    updateEnv (updateEnv f X v₁) X v₂ = updateEnv f X v₂ := by
  funext Y
  by_cases h : Y = X
  · subst h; simp
  · simp [updateEnv_of_ne, h]

theorem updateEnv_comm {β : Type w} (f : Var → β) {X Y : Var} (v₁ v₂ : β) (h : X ≠ Y) :
    updateEnv (updateEnv f X v₁) Y v₂ = updateEnv (updateEnv f Y v₂) X v₁ := by
  funext Z
  by_cases hZX : Z = X
  · subst hZX; simp [updateEnv_of_ne, h]
  · by_cases hZY : Z = Y
    · subst hZY; simp [updateEnv_of_ne, Ne.symm h]
    · simp [updateEnv_of_ne, hZX, hZY]

/-! ### Fixpoint Operators and `L_μ` Syntax (`main.tex:230-244`) -/

/-- Fixpoint polarity: least (`mu`) or greatest (`nu`). -/
inductive FixpointOp : Type
  | mu
  | nu
  deriving DecidableEq, Repr

namespace FixpointOp

/-- Dual fixpoint operator (`μ ↔ ν`). -/
def dual : FixpointOp → FixpointOp
  | .mu => .nu
  | .nu => .mu

@[simp]
theorem dual_mu : FixpointOp.mu.dual = .nu := by rw [dual]

@[simp]
theorem dual_nu : FixpointOp.nu.dual = .mu := by rw [dual]

@[simp]
theorem dual_dual (σ : FixpointOp) : σ.dual.dual = σ := by
  cases σ <;> rfl

/-- Initial approximation set `∅` for `μ` and `Set.univ` for `ν`. -/
def initSet : FixpointOp → Set ℕ
  | .mu => ∅
  | .nu => Set.univ

@[simp]
theorem initSet_mu : FixpointOp.mu.initSet = ∅ := by rw [initSet]

@[simp]
theorem initSet_nu : FixpointOp.nu.initSet = Set.univ := by rw [initSet]

end FixpointOp

/-- Syntax of the Linear-Time μ-calculus `L_μ` (`main.tex:232-243`), including core connectives
and standard syntactic sugar (`bot`, `top`, `and`, `ν`). -/
inductive Formula (α : Type u) (Var : Type v) : Type (max u v)
  | bot
  | top
  | atom (a : α)
  | or (φ ψ : Formula α Var)
  | and (φ ψ : Formula α Var)
  | neg (φ : Formula α Var)
  | next (φ : Formula α Var)
  | var (X : Var)
  | fp (σ : FixpointOp) (X : Var) (φ : Formula α Var)
  deriving DecidableEq

namespace Formula

/-- Initial constant formula `ff` for `μ` and `tt` for `ν` (`main.tex:288`). -/
def initFormula : FixpointOp → Formula α Var
  | .mu => .bot
  | .nu => .top

@[simp]
theorem initFormula_mu : (initFormula .mu : Formula α Var) = .bot := by rw [initFormula]

@[simp]
theorem initFormula_nu : (initFormula .nu : Formula α Var) = .top := by rw [initFormula]

/-- Signed free occurrence of variable `X` in `φ`: `pos = true` means occurrence under an even
number of negations; `pos = false` means occurrence under an odd number of negations. -/
def SignedOccurs (pos : Bool) (X : Var) : Formula α Var → Prop
  | .bot => False
  | .top => False
  | .atom _ => False
  | .or φ ψ => SignedOccurs pos X φ ∨ SignedOccurs pos X ψ
  | .and φ ψ => SignedOccurs pos X φ ∨ SignedOccurs pos X ψ
  | .neg φ => SignedOccurs (!pos) X φ
  | .next φ => SignedOccurs pos X φ
  | .var Y => pos = true ∧ X = Y
  | .fp _ Y φ => X ≠ Y ∧ SignedOccurs pos X φ

/-- `X` occurs only positively (under an even number of negations) in `φ` (`main.tex:236-237`). -/
def IsPositiveIn (X : Var) (φ : Formula α Var) : Prop :=
  ¬ SignedOccurs false X φ

/-- Well-formedness of an `L_μ` formula: every bound variable `X` in `σ X. φ` occurs under an
even number of negations in `φ` (`main.tex:236-237`). -/
def WellFormed : Formula α Var → Prop
  | .bot => True
  | .top => True
  | .atom _ => True
  | .or φ ψ => WellFormed φ ∧ WellFormed ψ
  | .and φ ψ => WellFormed φ ∧ WellFormed ψ
  | .neg φ => WellFormed φ
  | .next φ => WellFormed φ
  | .var _ => True
  | .fp _ X φ => IsPositiveIn X φ ∧ WellFormed φ

/-- Set of free variables of `φ`. -/
def freeVars : Formula α Var → Set Var
  | .bot => ∅
  | .top => ∅
  | .atom _ => ∅
  | .or φ ψ => freeVars φ ∪ freeVars ψ
  | .and φ ψ => freeVars φ ∪ freeVars ψ
  | .neg φ => freeVars φ
  | .next φ => freeVars φ
  | .var Y => {Y}
  | .fp _ Y φ => freeVars φ \ {Y}

/-- Set of bound variables of `φ`. -/
def boundVars : Formula α Var → Set Var
  | .bot => ∅
  | .top => ∅
  | .atom _ => ∅
  | .or φ ψ => boundVars φ ∪ boundVars ψ
  | .and φ ψ => boundVars φ ∪ boundVars ψ
  | .neg φ => boundVars φ
  | .next φ => boundVars φ
  | .var _ => ∅
  | .fp _ Y φ => insert Y (boundVars φ)

/-- A formula is closed if it has no free variables (`main.tex:258`). -/
def IsClosed (φ : Formula α Var) : Prop :=
  φ.freeVars = ∅

/-- A formula is fixpoint-free (basic modal logic with variables). -/
def IsFixpointFree : Formula α Var → Prop
  | .bot => True
  | .top => True
  | .atom _ => True
  | .or φ ψ => IsFixpointFree φ ∧ IsFixpointFree ψ
  | .and φ ψ => IsFixpointFree φ ∧ IsFixpointFree ψ
  | .neg φ => IsFixpointFree φ
  | .next φ => IsFixpointFree φ
  | .var _ => True
  | .fp _ _ _ => False

/-- A formula contains no negation constructor. -/
def IsNegFree : Formula α Var → Prop
  | .bot => True
  | .top => True
  | .atom _ => True
  | .or φ ψ => IsNegFree φ ∧ IsNegFree ψ
  | .and φ ψ => IsNegFree φ ∧ IsNegFree ψ
  | .neg _ => False
  | .next φ => IsNegFree φ
  | .var _ => True
  | .fp _ _ φ => IsNegFree φ

/-- Simultaneous syntactic substitution of free variables by `σ`. -/
noncomputable def substEnv (σ : Var → Formula α Var) : Formula α Var → Formula α Var
  | .bot => .bot
  | .top => .top
  | .atom a => .atom a
  | .or φ ψ => .or (substEnv σ φ) (substEnv σ ψ)
  | .and φ ψ => .and (substEnv σ φ) (substEnv σ ψ)
  | .neg φ => .neg (substEnv σ φ)
  | .next φ => .next (substEnv σ φ)
  | .var X => σ X
  | .fp op Y φ => .fp op Y (substEnv (updateEnv σ Y (.var Y)) φ)

/-- Single-variable syntactic substitution `φ[r / X]`. -/
noncomputable def subst (X : Var) (r : Formula α Var) (φ : Formula α Var) : Formula α Var :=
  substEnv (updateEnv Formula.var X r) φ

/-- Iterated substitution `ψ^n` starting from `base`: `ψ^0 = base`, `ψ^{j+1} = ψ[ψ^j / X]`. -/
noncomputable def iterSubst : ℕ → Var → Formula α Var → Formula α Var → Formula α Var
  | 0, _, _, base => base
  | n + 1, X, ψ, base => subst X (iterSubst n X ψ base) ψ

/-- Bottom-up `n`-th unfolding of a formula (`def:unfolding`, `main.tex:286-295`): unfolds inner
fixpoints before enclosing ones, replacing each `σ X. ψ` by `n` iterations starting from
`ff` (`μ`) or `tt` (`ν`). -/
noncomputable def unfold (n : ℕ) : Formula α Var → Formula α Var
  | .bot => .bot
  | .top => .top
  | .atom a => .atom a
  | .or φ ψ => .or (unfold n φ) (unfold n ψ)
  | .and φ ψ => .and (unfold n φ) (unfold n ψ)
  | .neg φ => .neg (unfold n φ)
  | .next φ => .next (unfold n φ)
  | .var X => .var X
  | .fp σ X ψ => iterSubst n X (unfold n ψ) (initFormula σ)

/-- Semantics `⟦φ⟧^w_env ⊆ ℕ` of an `L_μ` formula (`main.tex:246-256`). -/
noncomputable def sem (w : ωSequence α) : (Var → Set ℕ) → Formula α Var → Set ℕ
  | _, .bot => ∅
  | _, .top => Set.univ
  | _, .atom a => {i : ℕ | w i = a}
  | env, .or φ ψ => sem w env φ ∪ sem w env ψ
  | env, .and φ ψ => sem w env φ ∩ sem w env ψ
  | env, .neg φ => (sem w env φ)ᶜ
  | env, .next φ => {i : ℕ | i + 1 ∈ sem w env φ}
  | env, .var X => env X
  | env, .fp .mu X φ => sInf {S : Set ℕ | sem w (updateEnv env X S) φ ⊆ S}
  | env, .fp .nu X φ => sSup {S : Set ℕ | S ⊆ sem w (updateEnv env X S) φ}

/-- Closed-formula semantics evaluated at the empty variable assignment. -/
noncomputable def semClosed (w : ωSequence α) (φ : Formula α Var) : Set ℕ :=
  sem w (fun _ ↦ ∅) φ

theorem sem_initFormula (w : ωSequence α) (env : Var → Set ℕ) (σ : FixpointOp) :
    sem w env (initFormula σ) = σ.initSet := by
  cases σ <;> rfl

theorem mem_freeVars_iff_signedOccurs {X : Var} {φ : Formula α Var} :
    X ∈ φ.freeVars ↔ SignedOccurs true X φ ∨ SignedOccurs false X φ := by
  induction φ with
  | bot | top | atom _ => simp [freeVars, SignedOccurs]
  | or φ ψ ih1 ih2 =>
    simp only [freeVars, Set.mem_union, SignedOccurs, ih1, ih2]
    tauto
  | and φ ψ ih1 ih2 =>
    simp only [freeVars, Set.mem_union, SignedOccurs, ih1, ih2]
    tauto
  | neg φ ih =>
    simp only [freeVars, SignedOccurs, Bool.not_true, Bool.not_false, ih]
    tauto
  | next φ ih => exact ih
  | var Y =>
    simp only [freeVars, Set.mem_singleton_iff, SignedOccurs, true_and, Bool.false_eq_true,
      false_and, or_false]
  | fp _ Y φ ih =>
    simp only [freeVars, Set.mem_sdiff, Set.mem_singleton_iff, SignedOccurs, ih]
    tauto

theorem not_signedOccurs_false_of_isNegFree {X : Var} {φ : Formula α Var} (h : φ.IsNegFree) :
    ¬ SignedOccurs false X φ := by
  induction φ with
  | bot | top | atom _ => intro hc; exact hc
  | or φ ψ ih1 ih2 | and φ ψ ih1 ih2 =>
    rintro (h1 | h2)
    · exact ih1 h.1 h1
    · exact ih2 h.2 h2
  | neg _ => exact False.elim h
  | next φ ih => exact ih h
  | var _ => rintro ⟨hc, _⟩; exact Bool.false_ne_true hc
  | fp _ _ φ ih => rintro ⟨_, h1⟩; exact ih h h1

theorem wellFormed_of_isNegFree {φ : Formula α Var} (h : φ.IsNegFree) : φ.WellFormed := by
  induction φ with
  | bot | top | atom _ | var _ => trivial
  | or φ ψ ih1 ih2 | and φ ψ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | neg _ => exact False.elim h
  | next φ ih => exact ih h
  | fp _ _ φ ih => exact ⟨not_signedOccurs_false_of_isNegFree h, ih h⟩

theorem sem_congr_env {w : ωSequence α} {env₁ env₂ : Var → Set ℕ} {φ : Formula α Var}
    (h : ∀ X ∈ φ.freeVars, env₁ X = env₂ X) :
    sem w env₁ φ = sem w env₂ φ := by
  induction φ generalizing env₁ env₂ with
  | bot | top | atom _ => rfl
  | or φ ψ ih1 ih2 =>
    simp only [sem]
    rw [ih1 (fun X hX ↦ h X (Or.inl hX)), ih2 (fun X hX ↦ h X (Or.inr hX))]
  | and φ ψ ih1 ih2 =>
    simp only [sem]
    rw [ih1 (fun X hX ↦ h X (Or.inl hX)), ih2 (fun X hX ↦ h X (Or.inr hX))]
  | neg φ ih | next φ ih =>
    simp only [sem]
    rw [ih h]
  | var X => exact h X (Set.mem_singleton X)
  | fp σ Y φ ih =>
    cases σ <;> simp only [sem] <;> congr 1 <;> ext S <;>
    · have heq : sem w (updateEnv env₁ Y S) φ = sem w (updateEnv env₂ Y S) φ := by
        apply ih
        intro X hX
        by_cases hXY : X = Y
        · subst hXY; simp
        · simp only [updateEnv_of_ne _ _ hXY]
          exact h X ⟨hX, hXY⟩
      simp only [Set.mem_ofPred_eq, heq]

theorem sem_closed_eq {w : ωSequence α} {φ : Formula α Var} (hcl : φ.IsClosed)
    (env : Var → Set ℕ) : sem w env φ = semClosed w φ :=
  sem_congr_env (fun X hX ↦ False.elim (by rw [hcl] at hX; exact hX))

theorem sem_mono_signed {w : ωSequence α} {X : Var} {φ : Formula α Var} :
    (∀ env (S₁ S₂ : Set ℕ), S₁ ⊆ S₂ → ¬ SignedOccurs false X φ →
      sem w (updateEnv env X S₁) φ ⊆ sem w (updateEnv env X S₂) φ) ∧
    (∀ env (S₁ S₂ : Set ℕ), S₁ ⊆ S₂ → ¬ SignedOccurs true X φ →
      sem w (updateEnv env X S₂) φ ⊆ sem w (updateEnv env X S₁) φ) := by
  induction φ with
  | bot | top | atom _ =>
    exact ⟨fun _ _ _ _ _ ↦ Set.Subset.rfl, fun _ _ _ _ _ ↦ Set.Subset.rfl⟩
  | or φ ψ ih1 ih2 =>
    refine ⟨fun env S₁ S₂ hS hno ↦ ?_, fun env S₁ S₂ hS hno ↦ ?_⟩
    · simp only [SignedOccurs, not_or] at hno
      exact Set.union_subset_union (ih1.1 env S₁ S₂ hS hno.1) (ih2.1 env S₁ S₂ hS hno.2)
    · simp only [SignedOccurs, not_or] at hno
      exact Set.union_subset_union (ih1.2 env S₁ S₂ hS hno.1) (ih2.2 env S₁ S₂ hS hno.2)
  | and φ ψ ih1 ih2 =>
    refine ⟨fun env S₁ S₂ hS hno ↦ ?_, fun env S₁ S₂ hS hno ↦ ?_⟩
    · simp only [SignedOccurs, not_or] at hno
      exact Set.inter_subset_inter (ih1.1 env S₁ S₂ hS hno.1) (ih2.1 env S₁ S₂ hS hno.2)
    · simp only [SignedOccurs, not_or] at hno
      exact Set.inter_subset_inter (ih1.2 env S₁ S₂ hS hno.1) (ih2.2 env S₁ S₂ hS hno.2)
  | neg φ ih =>
    refine ⟨fun env S₁ S₂ hS hno ↦ ?_, fun env S₁ S₂ hS hno ↦ ?_⟩
    · exact Set.compl_subset_compl.mpr (ih.2 env S₁ S₂ hS hno)
    · exact Set.compl_subset_compl.mpr (ih.1 env S₁ S₂ hS hno)
  | next φ ih =>
    refine ⟨fun env S₁ S₂ hS hno i hi ↦ ih.1 env S₁ S₂ hS hno hi,
      fun env S₁ S₂ hS hno i hi ↦ ih.2 env S₁ S₂ hS hno hi⟩
  | var Y =>
    refine ⟨fun env S₁ S₂ hS _ ↦ ?_, fun env S₁ S₂ hS hno ↦ ?_⟩
    · by_cases hXY : Y = X
      · subst hXY; simpa [sem] using hS
      · simp [sem, updateEnv_of_ne _ _ hXY]
    · by_cases hXY : X = Y
      · exact False.elim (hno ⟨rfl, hXY⟩)
      · simp [sem, updateEnv_of_ne _ _ (Ne.symm hXY)]
  | fp σ Y φ ih =>
    refine ⟨fun env S₁ S₂ hS hno ↦ ?_, fun env S₁ S₂ hS hno ↦ ?_⟩
    · by_cases hXY : X = Y
      · subst hXY
        cases σ <;> simp only [sem, updateEnv_idem] <;> exact Set.Subset.rfl
      · have hno' : ¬ SignedOccurs false X φ := fun h ↦ hno ⟨hXY, h⟩
        cases σ
        · apply sInf_le_sInf
          intro T hT
          have hsub : sem w (updateEnv (updateEnv env X S₁) Y T) φ ⊆
              sem w (updateEnv (updateEnv env X S₂) Y T) φ := by
            rw [updateEnv_comm _ _ _ hXY, updateEnv_comm _ _ _ hXY]
            exact ih.1 (updateEnv env Y T) S₁ S₂ hS hno'
          exact hsub.trans hT
        · apply sSup_le_sSup
          intro T hT
          have hsub : sem w (updateEnv (updateEnv env X S₁) Y T) φ ⊆
              sem w (updateEnv (updateEnv env X S₂) Y T) φ := by
            rw [updateEnv_comm _ _ _ hXY, updateEnv_comm _ _ _ hXY]
            exact ih.1 (updateEnv env Y T) S₁ S₂ hS hno'
          exact hT.trans hsub
    · by_cases hXY : X = Y
      · subst hXY
        cases σ <;> simp only [sem, updateEnv_idem] <;> exact Set.Subset.rfl
      · have hno' : ¬ SignedOccurs true X φ := fun h ↦ hno ⟨hXY, h⟩
        cases σ
        · apply sInf_le_sInf
          intro T hT
          have hsub : sem w (updateEnv (updateEnv env X S₂) Y T) φ ⊆
              sem w (updateEnv (updateEnv env X S₁) Y T) φ := by
            rw [updateEnv_comm _ _ _ hXY, updateEnv_comm _ _ _ hXY]
            exact ih.2 (updateEnv env Y T) S₁ S₂ hS hno'
          exact hsub.trans hT
        · apply sSup_le_sSup
          intro T hT
          have hsub : sem w (updateEnv (updateEnv env X S₂) Y T) φ ⊆
              sem w (updateEnv (updateEnv env X S₁) Y T) φ := by
            rw [updateEnv_comm _ _ _ hXY, updateEnv_comm _ _ _ hXY]
            exact ih.2 (updateEnv env Y T) S₁ S₂ hS hno'
          exact hT.trans hsub

/-- Monotone operator induced by a formula `φ` that is positive in `X`. -/
noncomputable def semOrderHom (w : ωSequence α) (env : Var → Set ℕ) (X : Var)
    (φ : Formula α Var) (hpos : IsPositiveIn X φ) : Set ℕ →o Set ℕ where
  toFun S := sem w (updateEnv env X S) φ
  monotone' S₁ S₂ hS := sem_mono_signed.1 env S₁ S₂ hS hpos

@[simp]
theorem semOrderHom_apply (w : ωSequence α) (env : Var → Set ℕ) (X : Var)
    (φ : Formula α Var) (hpos : IsPositiveIn X φ) (S : Set ℕ) :
    semOrderHom w env X φ hpos S = sem w (updateEnv env X S) φ := by
  rw [semOrderHom]
  rfl

theorem sem_fp_mu_eq_lfp {w : ωSequence α} {env : Var → Set ℕ} {X : Var} {φ : Formula α Var}
    (hpos : IsPositiveIn X φ) :
    sem w env (.fp .mu X φ) = OrderHom.lfp (semOrderHom w env X φ hpos) := by
  rw [sem, semOrderHom]
  rfl

theorem sem_fp_nu_eq_gfp {w : ωSequence α} {env : Var → Set ℕ} {X : Var} {φ : Formula α Var}
    (hpos : IsPositiveIn X φ) :
    sem w env (.fp .nu X φ) = OrderHom.gfp (semOrderHom w env X φ hpos) := by
  rw [sem, semOrderHom]
  rfl

/-! ### Substitution and Unfolding Semantics -/

theorem isFixpointFree_substEnv {σ : Var → Formula α Var} {φ : Formula α Var}
    (hφ : φ.IsFixpointFree) (hσ : ∀ X ∈ φ.freeVars, (σ X).IsFixpointFree) :
    (substEnv σ φ).IsFixpointFree := by
  induction φ with
  | bot | top | atom _ => trivial
  | or φ ψ ih1 ih2 =>
    exact ⟨ih1 hφ.1 (fun X hX ↦ hσ X (Or.inl hX)), ih2 hφ.2 (fun X hX ↦ hσ X (Or.inr hX))⟩
  | and φ ψ ih1 ih2 =>
    exact ⟨ih1 hφ.1 (fun X hX ↦ hσ X (Or.inl hX)), ih2 hφ.2 (fun X hX ↦ hσ X (Or.inr hX))⟩
  | neg φ ih | next φ ih => exact ih hφ hσ
  | var X => exact hσ X (Set.mem_singleton X)
  | fp _ _ _ => exact hφ

theorem isFixpointFree_iterSubst {n : ℕ} {X : Var} {ψ base : Formula α Var}
    (hψ : ψ.IsFixpointFree) (hbase : base.IsFixpointFree) :
    (iterSubst n X ψ base).IsFixpointFree := by
  induction n with
  | zero => exact hbase
  | succ n ih =>
    refine isFixpointFree_substEnv hψ fun Y _ ↦ ?_
    by_cases hYX : Y = X
    · subst hYX; simpa using ih
    · simp [updateEnv_of_ne _ _ hYX, IsFixpointFree]

theorem isFixpointFree_unfold (n : ℕ) (φ : Formula α Var) :
    (unfold n φ).IsFixpointFree := by
  induction φ with
  | bot | top | atom _ | var _ => trivial
  | or φ ψ ih1 ih2 | and φ ψ ih1 ih2 => exact ⟨ih1, ih2⟩
  | neg φ ih | next φ ih => exact ih
  | fp σ X ψ ih =>
    refine isFixpointFree_iterSubst ih ?_
    cases σ <;> trivial

theorem boundVars_eq_empty_of_isFixpointFree {φ : Formula α Var} (h : φ.IsFixpointFree) :
    φ.boundVars = ∅ := by
  induction φ with
  | bot | top | atom _ | var _ => rfl
  | or φ ψ ih1 ih2 | and φ ψ ih1 ih2 =>
    simp [boundVars, ih1 h.1, ih2 h.2]
  | neg φ ih | next φ ih => exact ih h
  | fp _ _ _ => exact False.elim h

theorem isNegFree_substEnv {σ : Var → Formula α Var} {φ : Formula α Var}
    (hφ : φ.IsNegFree) (hσ : ∀ X ∈ φ.freeVars, (σ X).IsNegFree) :
    (substEnv σ φ).IsNegFree := by
  induction φ generalizing σ with
  | bot | top | atom _ => trivial
  | or φ ψ ih1 ih2 =>
    exact ⟨ih1 hφ.1 (fun X hX ↦ hσ X (Or.inl hX)), ih2 hφ.2 (fun X hX ↦ hσ X (Or.inr hX))⟩
  | and φ ψ ih1 ih2 =>
    exact ⟨ih1 hφ.1 (fun X hX ↦ hσ X (Or.inl hX)), ih2 hφ.2 (fun X hX ↦ hσ X (Or.inr hX))⟩
  | neg _ => exact False.elim hφ
  | next φ ih => exact ih hφ hσ
  | var X => exact hσ X (Set.mem_singleton X)
  | fp _ Y φ ih =>
    refine ih hφ fun X hX ↦ ?_
    by_cases hXY : X = Y
    · subst hXY; simp [IsNegFree]
    · simp only [updateEnv_of_ne _ _ hXY]
      exact hσ X ⟨hX, hXY⟩

theorem freeVars_substEnv_subset {σ : Var → Formula α Var} {φ : Formula α Var} :
    (substEnv σ φ).freeVars ⊆ ⋃ X ∈ φ.freeVars, (σ X).freeVars := by
  induction φ generalizing σ with
  | bot | top | atom _ => simp [substEnv, freeVars]
  | or φ ψ ih1 ih2 =>
    intro Z hZ
    rcases hZ with hZ | hZ
    · obtain ⟨X, hX, hZX⟩ := Set.mem_iUnion₂.mp (ih1 hZ)
      exact Set.mem_iUnion₂.mpr ⟨X, Or.inl hX, hZX⟩
    · obtain ⟨X, hX, hZX⟩ := Set.mem_iUnion₂.mp (ih2 hZ)
      exact Set.mem_iUnion₂.mpr ⟨X, Or.inr hX, hZX⟩
  | and φ ψ ih1 ih2 =>
    intro Z hZ
    rcases hZ with hZ | hZ
    · obtain ⟨X, hX, hZX⟩ := Set.mem_iUnion₂.mp (ih1 hZ)
      exact Set.mem_iUnion₂.mpr ⟨X, Or.inl hX, hZX⟩
    · obtain ⟨X, hX, hZX⟩ := Set.mem_iUnion₂.mp (ih2 hZ)
      exact Set.mem_iUnion₂.mpr ⟨X, Or.inr hX, hZX⟩
  | neg φ ih | next φ ih => exact ih
  | var X =>
    intro Z hZ
    exact Set.mem_iUnion₂.mpr ⟨X, Set.mem_singleton X, hZ⟩
  | fp _ Y φ ih =>
    intro Z ⟨hZ, hZY⟩
    obtain ⟨X, hX, hZX⟩ := Set.mem_iUnion₂.mp (ih hZ)
    by_cases hXY : X = Y
    · subst hXY
      simp only [updateEnv_self, freeVars, Set.mem_singleton_iff] at hZX
      exact False.elim (hZY hZX)
    · simp only [updateEnv_of_ne _ _ hXY] at hZX
      exact Set.mem_iUnion₂.mpr ⟨X, ⟨hX, hXY⟩, hZX⟩

theorem boundVars_substEnv_subset {σ : Var → Formula α Var} {φ : Formula α Var} :
    (substEnv σ φ).boundVars ⊆ φ.boundVars ∪ ⋃ X ∈ φ.freeVars, (σ X).boundVars := by
  induction φ generalizing σ with
  | bot | top | atom _ => simp [substEnv, boundVars]
  | or φ ψ ih1 ih2 =>
    intro Z hZ
    rcases hZ with hZ | hZ
    · rcases ih1 hZ with h1 | h2
      · exact Or.inl (Or.inl h1)
      · obtain ⟨X, hX, hZX⟩ := Set.mem_iUnion₂.mp h2
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨X, Or.inl hX, hZX⟩)
    · rcases ih2 hZ with h1 | h2
      · exact Or.inl (Or.inr h1)
      · obtain ⟨X, hX, hZX⟩ := Set.mem_iUnion₂.mp h2
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨X, Or.inr hX, hZX⟩)
  | and φ ψ ih1 ih2 =>
    intro Z hZ
    rcases hZ with hZ | hZ
    · rcases ih1 hZ with h1 | h2
      · exact Or.inl (Or.inl h1)
      · obtain ⟨X, hX, hZX⟩ := Set.mem_iUnion₂.mp h2
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨X, Or.inl hX, hZX⟩)
    · rcases ih2 hZ with h1 | h2
      · exact Or.inl (Or.inr h1)
      · obtain ⟨X, hX, hZX⟩ := Set.mem_iUnion₂.mp h2
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨X, Or.inr hX, hZX⟩)
  | neg φ ih | next φ ih => exact ih
  | var X =>
    intro Z hZ
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨X, Set.mem_singleton X, hZ⟩)
  | fp _ Y φ ih =>
    intro Z hZ
    rcases hZ with rfl | hZ
    · exact Or.inl (Or.inl rfl)
    · rcases ih hZ with h1 | h2
      · exact Or.inl (Or.inr h1)
      · obtain ⟨X, hX, hZX⟩ := Set.mem_iUnion₂.mp h2
        by_cases hXY : X = Y
        · subst hXY
          simp only [updateEnv_self, boundVars, Set.mem_empty_iff_false] at hZX
        · simp only [updateEnv_of_ne _ _ hXY] at hZX
          exact Or.inr (Set.mem_iUnion₂.mpr ⟨X, ⟨hX, hXY⟩, hZX⟩)

theorem freeVars_iterSubst_subset {n : ℕ} {X : Var} {ψ base : Formula α Var} :
    (iterSubst n X ψ base).freeVars ⊆ (ψ.freeVars \ {X}) ∪ base.freeVars := by
  induction n with
  | zero => exact Set.subset_union_right
  | succ n ih =>
    intro Z hZ
    obtain ⟨Y, hY, hZY⟩ := Set.mem_iUnion₂.mp (freeVars_substEnv_subset hZ)
    by_cases hYX : Y = X
    · subst hYX
      simp only [updateEnv_self] at hZY
      exact ih hZY
    · simp only [updateEnv_of_ne _ _ hYX, freeVars, Set.mem_singleton_iff] at hZY
      subst hZY
      exact Or.inl ⟨hY, hYX⟩

theorem freeVars_unfold_subset (n : ℕ) (φ : Formula α Var) :
    (unfold n φ).freeVars ⊆ φ.freeVars := by
  induction φ with
  | bot | top | atom _ | var _ => exact Set.Subset.rfl
  | or φ ψ ih1 ih2 | and φ ψ ih1 ih2 => exact Set.union_subset_union ih1 ih2
  | neg φ ih | next φ ih => exact ih
  | fp σ X ψ ih =>
    have hbase : (initFormula σ : Formula α Var).freeVars = ∅ := by cases σ <;> rfl
    refine freeVars_iterSubst_subset.trans ?_
    rw [hbase, Set.union_empty]
    exact Set.sdiff_subset_sdiff_left ih

theorem substEnv_congr {σ₁ σ₂ : Var → Formula α Var} {φ : Formula α Var}
    (h : ∀ X ∈ φ.freeVars, σ₁ X = σ₂ X) :
    substEnv σ₁ φ = substEnv σ₂ φ := by
  induction φ generalizing σ₁ σ₂ with
  | bot | top | atom _ => rfl
  | or φ ψ ih1 ih2 =>
    simp only [substEnv]
    rw [ih1 (fun X hX ↦ h X (Or.inl hX)), ih2 (fun X hX ↦ h X (Or.inr hX))]
  | and φ ψ ih1 ih2 =>
    simp only [substEnv]
    rw [ih1 (fun X hX ↦ h X (Or.inl hX)), ih2 (fun X hX ↦ h X (Or.inr hX))]
  | neg φ ih | next φ ih =>
    simp only [substEnv]
    rw [ih h]
  | var X => exact h X (Set.mem_singleton X)
  | fp op Y φ ih =>
    simp only [substEnv]
    congr 1
    apply ih
    intro X hX
    by_cases hXY : X = Y
    · subst hXY; simp
    · simp only [updateEnv_of_ne _ _ hXY]
      exact h X ⟨hX, hXY⟩

theorem substEnv_var (φ : Formula α Var) : substEnv Formula.var φ = φ := by
  induction φ with
  | bot | top | atom _ | var _ => rfl
  | or φ ψ ih1 ih2 | and φ ψ ih1 ih2 => simp [substEnv, ih1, ih2]
  | neg φ ih | next φ ih => simp [substEnv, ih]
  | fp op Y φ ih =>
    simp only [substEnv]
    congr 1
    have hupd : updateEnv (Formula.var (α := α)) Y (.var Y) = Formula.var := by
      funext X
      by_cases h : X = Y
      · subst h; simp
      · simp [updateEnv_of_ne _ _ h]
    rw [hupd, ih]

theorem substEnv_comp_of_isFixpointFree {τ σ : Var → Formula α Var} {φ : Formula α Var}
    (hφ : φ.IsFixpointFree) :
    substEnv τ (substEnv σ φ) = substEnv (fun X ↦ substEnv τ (σ X)) φ := by
  induction φ with
  | bot | top | atom _ | var _ => rfl
  | or φ ψ ih1 ih2 | and φ ψ ih1 ih2 => simp [substEnv, ih1 hφ.1, ih2 hφ.2]
  | neg φ ih | next φ ih => simp [substEnv, ih hφ]
  | fp _ _ _ => exact False.elim hφ

theorem sem_substEnv_of_avoid {w : ωSequence α} {env : Var → Set ℕ} {σ : Var → Formula α Var}
    {φ : Formula α Var}
    (havoid : ∀ X ∈ φ.freeVars, σ X ≠ .var X → ∀ Y ∈ φ.boundVars, Y ∉ (σ X).freeVars) :
    sem w env (substEnv σ φ) = sem w (fun X ↦ sem w env (σ X)) φ := by
  induction φ generalizing env σ with
  | bot | top | atom _ | var _ => rfl
  | or φ ψ ih1 ih2 =>
    simp only [substEnv, sem]
    rw [ih1 (fun X hX hne Y hY ↦ havoid X (Or.inl hX) hne Y (Or.inl hY)),
      ih2 (fun X hX hne Y hY ↦ havoid X (Or.inr hX) hne Y (Or.inr hY))]
  | and φ ψ ih1 ih2 =>
    simp only [substEnv, sem]
    rw [ih1 (fun X hX hne Y hY ↦ havoid X (Or.inl hX) hne Y (Or.inl hY)),
      ih2 (fun X hX hne Y hY ↦ havoid X (Or.inr hX) hne Y (Or.inr hY))]
  | neg φ ih | next φ ih =>
    simp only [substEnv, sem]
    rw [ih havoid]
  | fp op Y φ ih =>
    have hinner : ∀ S : Set ℕ,
        sem w (updateEnv env Y S) (substEnv (updateEnv σ Y (.var Y)) φ) =
          sem w (updateEnv (fun X ↦ sem w env (σ X)) Y S) φ := by
      intro S
      rw [ih (fun X hX hne Z hZ ↦ by
        by_cases hXY : X = Y
        · subst hXY; simp at hne
        · simp only [updateEnv_of_ne _ _ hXY] at hne ⊢
          exact havoid X ⟨hX, hXY⟩ hne Z (Or.inr hZ))]
      apply sem_congr_env
      intro X hX
      by_cases hXY : X = Y
      · subst hXY; simp [sem]
      · simp only [updateEnv_of_ne _ _ hXY]
        by_cases hvar : σ X = .var X
        · rw [hvar]; simp [sem, updateEnv_of_ne _ _ hXY]
        · apply sem_congr_env
          intro Z hZ
          have hZY : Z ≠ Y := fun h ↦ havoid X ⟨hX, hXY⟩ hvar Y (Or.inl rfl) (h ▸ hZ)
          simp [updateEnv_of_ne _ _ hZY]
    cases op <;> simp only [substEnv, sem] <;> congr 1 <;> ext S <;>
      simp only [Set.mem_ofPred_eq, hinner S]

theorem sem_subst_of_isFixpointFree {w : ωSequence α} {env : Var → Set ℕ} {X : Var}
    {r φ : Formula α Var} (hφ : φ.IsFixpointFree) :
    sem w env (subst X r φ) = sem w (updateEnv env X (sem w env r)) φ := by
  have hbound : φ.boundVars = ∅ := boundVars_eq_empty_of_isFixpointFree hφ
  rw [subst, sem_substEnv_of_avoid (by intro _ _ _ Y hY; rw [hbound] at hY; exact False.elim hY)]
  apply sem_congr_env
  intro Y _
  by_cases hYX : Y = X
  · subst hYX; simp
  · simp [updateEnv_of_ne _ _ hYX, sem]

theorem sem_iterSubst_of_isFixpointFree {w : ωSequence α} {env : Var → Set ℕ} {n : ℕ} {X : Var}
    {ψ base : Formula α Var} (hψ : ψ.IsFixpointFree) :
    sem w env (iterSubst n X ψ base) =
      (fun S ↦ sem w (updateEnv env X S) ψ)^[n] (sem w env base) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change sem w env (subst X (iterSubst n X ψ base) ψ) = _
    rw [sem_subst_of_isFixpointFree hψ, ih]

theorem sem_unfold_fp (w : ωSequence α) (env : Var → Set ℕ) (n : ℕ) (σ : FixpointOp)
    (X : Var) (ψ : Formula α Var) :
    sem w env (unfold n (.fp σ X ψ)) =
      (fun S ↦ sem w (updateEnv env X S) (unfold n ψ))^[n] σ.initSet := by
  rw [unfold, sem_iterSubst_of_isFixpointFree (isFixpointFree_unfold n ψ), sem_initFormula]

theorem unfold_substEnv_of_avoid {n : ℕ} {σ : Var → Formula α Var} {φ : Formula α Var}
    (havoid : ∀ X ∈ φ.freeVars, σ X ≠ .var X → ∀ Y ∈ φ.boundVars, Y ∉ (σ X).freeVars) :
    unfold n (substEnv σ φ) = substEnv (fun X ↦ unfold n (σ X)) (unfold n φ) := by
  induction φ generalizing σ with
  | bot | top | atom _ | var _ => rfl
  | or φ ψ ih1 ih2 =>
    simp only [substEnv, unfold]
    rw [ih1 (fun X hX hne Y hY ↦ havoid X (Or.inl hX) hne Y (Or.inl hY)),
      ih2 (fun X hX hne Y hY ↦ havoid X (Or.inr hX) hne Y (Or.inr hY))]
  | and φ ψ ih1 ih2 =>
    simp only [substEnv, unfold]
    rw [ih1 (fun X hX hne Y hY ↦ havoid X (Or.inl hX) hne Y (Or.inl hY)),
      ih2 (fun X hX hne Y hY ↦ havoid X (Or.inr hX) hne Y (Or.inr hY))]
  | neg φ ih | next φ ih =>
    simp only [substEnv, unfold]
    rw [ih havoid]
  | fp op Y ψ ih =>
    simp only [substEnv, unfold]
    have hinner : unfold n (substEnv (updateEnv σ Y (.var Y)) ψ) =
        substEnv (updateEnv (fun X ↦ unfold n (σ X)) Y (.var Y)) (unfold n ψ) := by
      rw [ih (fun X hX hne Z hZ ↦ by
        by_cases hXY : X = Y
        · subst hXY; simp at hne
        · simp only [updateEnv_of_ne _ _ hXY] at hne ⊢
          exact havoid X ⟨hX, hXY⟩ hne Z (Or.inr hZ))]
      apply substEnv_congr
      intro X _
      by_cases hXY : X = Y
      · subst hXY; simp [unfold]
      · simp [updateEnv_of_ne _ _ hXY]
    rw [hinner]
    set θ := unfold n ψ
    have hθ : θ.IsFixpointFree := isFixpointFree_unfold n ψ
    have hbase : substEnv (fun X ↦ unfold n (σ X)) (initFormula op) = initFormula op := by
      cases op <;> rfl
    have hiter : ∀ k : ℕ,
        iterSubst k Y (substEnv (updateEnv (fun X ↦ unfold n (σ X)) Y (.var Y)) θ)
          (initFormula op) =
        substEnv (fun X ↦ unfold n (σ X)) (iterSubst k Y θ (initFormula op)) := by
      intro k
      induction k with
      | zero => exact hbase.symm
      | succ k ihk =>
        change subst Y _ (substEnv (updateEnv (fun X ↦ unfold n (σ X)) Y (.var Y)) θ) =
          substEnv (fun X ↦ unfold n (σ X)) (subst Y (iterSubst k Y θ (initFormula op)) θ)
        rw [ihk, subst, subst, substEnv_comp_of_isFixpointFree hθ,
          substEnv_comp_of_isFixpointFree hθ]
        apply substEnv_congr
        intro X hX
        by_cases hXY : X = Y
        · subst hXY; simp [substEnv]
        · simp only [updateEnv_of_ne _ _ hXY, substEnv]
          by_cases hvar : σ X = .var X
          · rw [hvar]; simp [unfold, substEnv, updateEnv_of_ne _ _ hXY]
          · have hXψ : X ∈ ψ.freeVars := freeVars_unfold_subset n ψ hX
            have hYnot : Y ∉ (unfold n (σ X)).freeVars := fun hmem ↦
              havoid X ⟨hXψ, hXY⟩ hvar Y (Or.inl rfl) (freeVars_unfold_subset n (σ X) hmem)
            conv_rhs => rw [← substEnv_var (unfold n (σ X))]
            apply substEnv_congr
            intro Z hZ
            have hZY : Z ≠ Y := fun h ↦ hYnot (h ▸ hZ)
            simp [updateEnv_of_ne _ _ hZY]
    exact hiter n

/-! ### Constructor Equation & Interface Lemmas -/

@[simp] theorem freeVars_bot : (Formula.bot : Formula α Var).freeVars = ∅ := by rw [freeVars]
@[simp] theorem freeVars_top : (Formula.top : Formula α Var).freeVars = ∅ := by rw [freeVars]
@[simp] theorem freeVars_atom (a : α) : (Formula.atom a : Formula α Var).freeVars = ∅ := by
  rw [freeVars]
@[simp] theorem freeVars_or (φ ψ : Formula α Var) :
    (Formula.or φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by rw [freeVars]
@[simp] theorem freeVars_and (φ ψ : Formula α Var) :
    (Formula.and φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by rw [freeVars]
@[simp] theorem freeVars_neg (φ : Formula α Var) : (Formula.neg φ).freeVars = φ.freeVars := by
  rw [freeVars]
@[simp] theorem freeVars_next (φ : Formula α Var) : (Formula.next φ).freeVars = φ.freeVars := by
  rw [freeVars]
@[simp] theorem freeVars_var (X : Var) : (Formula.var X : Formula α Var).freeVars = {X} := by
  rw [freeVars]
@[simp] theorem freeVars_fp (σ : FixpointOp) (X : Var) (φ : Formula α Var) :
    (Formula.fp σ X φ).freeVars = φ.freeVars \ {X} := by rw [freeVars]

@[simp] theorem boundVars_bot : (Formula.bot : Formula α Var).boundVars = ∅ := by rw [boundVars]
@[simp] theorem boundVars_top : (Formula.top : Formula α Var).boundVars = ∅ := by rw [boundVars]
@[simp] theorem boundVars_atom (a : α) : (Formula.atom a : Formula α Var).boundVars = ∅ := by
  rw [boundVars]
@[simp] theorem boundVars_or (φ ψ : Formula α Var) :
    (Formula.or φ ψ).boundVars = φ.boundVars ∪ ψ.boundVars := by rw [boundVars]
@[simp] theorem boundVars_and (φ ψ : Formula α Var) :
    (Formula.and φ ψ).boundVars = φ.boundVars ∪ ψ.boundVars := by rw [boundVars]
@[simp] theorem boundVars_neg (φ : Formula α Var) : (Formula.neg φ).boundVars = φ.boundVars := by
  rw [boundVars]
@[simp] theorem boundVars_next (φ : Formula α Var) :
    (Formula.next φ).boundVars = φ.boundVars := by rw [boundVars]
@[simp] theorem boundVars_var (X : Var) : (Formula.var X : Formula α Var).boundVars = ∅ := by
  rw [boundVars]
@[simp] theorem boundVars_fp (σ : FixpointOp) (X : Var) (φ : Formula α Var) :
    (Formula.fp σ X φ).boundVars = insert X φ.boundVars := by rw [boundVars]

theorem isClosed_iff {φ : Formula α Var} : φ.IsClosed ↔ φ.freeVars = ∅ := Iff.rfl

@[simp] theorem isNegFree_bot : (Formula.bot : Formula α Var).IsNegFree := by
  rw [IsNegFree]; trivial
@[simp] theorem isNegFree_top : (Formula.top : Formula α Var).IsNegFree := by
  rw [IsNegFree]; trivial
@[simp] theorem isNegFree_atom (a : α) : (Formula.atom a : Formula α Var).IsNegFree := by
  rw [IsNegFree]; trivial
@[simp] theorem isNegFree_var (X : Var) : (Formula.var X : Formula α Var).IsNegFree := by
  rw [IsNegFree]; trivial
theorem isNegFree_or_iff {φ ψ : Formula α Var} :
    (Formula.or φ ψ).IsNegFree ↔ φ.IsNegFree ∧ ψ.IsNegFree := Iff.rfl
theorem isNegFree_and_iff {φ ψ : Formula α Var} :
    (Formula.and φ ψ).IsNegFree ↔ φ.IsNegFree ∧ ψ.IsNegFree := Iff.rfl
@[simp] theorem isNegFree_next_iff (φ : Formula α Var) :
    (Formula.next φ).IsNegFree ↔ φ.IsNegFree := Iff.rfl
@[simp] theorem isNegFree_fp_iff (σ : FixpointOp) (X : Var) (φ : Formula α Var) :
    (Formula.fp σ X φ).IsNegFree ↔ φ.IsNegFree := Iff.rfl

@[simp] theorem isFixpointFree_bot : (Formula.bot : Formula α Var).IsFixpointFree := by
  rw [IsFixpointFree]; trivial
@[simp] theorem isFixpointFree_top : (Formula.top : Formula α Var).IsFixpointFree := by
  rw [IsFixpointFree]; trivial
@[simp] theorem isFixpointFree_atom (a : α) : (Formula.atom a : Formula α Var).IsFixpointFree := by
  rw [IsFixpointFree]; trivial
@[simp] theorem isFixpointFree_var (X : Var) : (Formula.var X : Formula α Var).IsFixpointFree := by
  rw [IsFixpointFree]; trivial
theorem isFixpointFree_or_iff {φ ψ : Formula α Var} :
    (Formula.or φ ψ).IsFixpointFree ↔ φ.IsFixpointFree ∧ ψ.IsFixpointFree := Iff.rfl
theorem isFixpointFree_and_iff {φ ψ : Formula α Var} :
    (Formula.and φ ψ).IsFixpointFree ↔ φ.IsFixpointFree ∧ ψ.IsFixpointFree := Iff.rfl
@[simp] theorem isFixpointFree_neg_iff (φ : Formula α Var) :
    (Formula.neg φ).IsFixpointFree ↔ φ.IsFixpointFree := Iff.rfl
@[simp] theorem isFixpointFree_next_iff (φ : Formula α Var) :
    (Formula.next φ).IsFixpointFree ↔ φ.IsFixpointFree := Iff.rfl
@[simp] theorem not_isFixpointFree_fp (σ : FixpointOp) (X : Var) (φ : Formula α Var) :
    ¬ (Formula.fp σ X φ).IsFixpointFree := by rw [IsFixpointFree]; exact id

@[simp] theorem wellFormed_bot : (Formula.bot : Formula α Var).WellFormed := by
  rw [WellFormed]; trivial
@[simp] theorem wellFormed_top : (Formula.top : Formula α Var).WellFormed := by
  rw [WellFormed]; trivial
@[simp] theorem wellFormed_atom (a : α) : (Formula.atom a : Formula α Var).WellFormed := by
  rw [WellFormed]; trivial
@[simp] theorem wellFormed_var (X : Var) : (Formula.var X : Formula α Var).WellFormed := by
  rw [WellFormed]; trivial
theorem wellFormed_or_iff {φ ψ : Formula α Var} :
    (Formula.or φ ψ).WellFormed ↔ φ.WellFormed ∧ ψ.WellFormed := Iff.rfl
theorem wellFormed_and_iff {φ ψ : Formula α Var} :
    (Formula.and φ ψ).WellFormed ↔ φ.WellFormed ∧ ψ.WellFormed := Iff.rfl
@[simp] theorem wellFormed_neg_iff (φ : Formula α Var) :
    (Formula.neg φ).WellFormed ↔ φ.WellFormed := Iff.rfl
@[simp] theorem wellFormed_next_iff (φ : Formula α Var) :
    (Formula.next φ).WellFormed ↔ φ.WellFormed := Iff.rfl
theorem wellFormed_fp_iff {σ : FixpointOp} {X : Var} {φ : Formula α Var} :
    (Formula.fp σ X φ).WellFormed ↔ IsPositiveIn X φ ∧ φ.WellFormed := Iff.rfl

@[simp] theorem signedOccurs_bot (b : Bool) (X : Var) :
    ¬ SignedOccurs b X (Formula.bot : Formula α Var) := by rw [SignedOccurs]; exact id
@[simp] theorem signedOccurs_top (b : Bool) (X : Var) :
    ¬ SignedOccurs b X (Formula.top : Formula α Var) := by rw [SignedOccurs]; exact id
@[simp] theorem signedOccurs_atom (b : Bool) (X : Var) (a : α) :
    ¬ SignedOccurs b X (Formula.atom a : Formula α Var) := by rw [SignedOccurs]; exact id
theorem signedOccurs_or_iff {b : Bool} {X : Var} {φ ψ : Formula α Var} :
    SignedOccurs b X (.or φ ψ) ↔ SignedOccurs b X φ ∨ SignedOccurs b X ψ := Iff.rfl
theorem signedOccurs_and_iff {b : Bool} {X : Var} {φ ψ : Formula α Var} :
    SignedOccurs b X (.and φ ψ) ↔ SignedOccurs b X φ ∨ SignedOccurs b X ψ := Iff.rfl
@[simp] theorem signedOccurs_neg_iff (b : Bool) (X : Var) (φ : Formula α Var) :
    SignedOccurs b X (.neg φ) ↔ SignedOccurs (!b) X φ := Iff.rfl
@[simp] theorem signedOccurs_next_iff (b : Bool) (X : Var) (φ : Formula α Var) :
    SignedOccurs b X (.next φ) ↔ SignedOccurs b X φ := Iff.rfl
theorem signedOccurs_var_iff {b : Bool} {X Y : Var} :
    SignedOccurs b X (Formula.var Y : Formula α Var) ↔ b = true ∧ X = Y := Iff.rfl
theorem signedOccurs_fp_iff {b : Bool} {X Y : Var} {σ : FixpointOp} {φ : Formula α Var} :
    SignedOccurs b X (.fp σ Y φ) ↔ X ≠ Y ∧ SignedOccurs b X φ := Iff.rfl
theorem isPositiveIn_iff {X : Var} {φ : Formula α Var} :
    IsPositiveIn X φ ↔ ¬ SignedOccurs false X φ := Iff.rfl

@[simp] theorem unfold_bot (n : ℕ) : (Formula.bot : Formula α Var).unfold n = .bot := by rw [unfold]
@[simp] theorem unfold_top (n : ℕ) : (Formula.top : Formula α Var).unfold n = .top := by rw [unfold]
@[simp] theorem unfold_atom (n : ℕ) (a : α) :
    (Formula.atom a : Formula α Var).unfold n = .atom a := by rw [unfold]
@[simp] theorem unfold_or (n : ℕ) (φ ψ : Formula α Var) :
    (Formula.or φ ψ).unfold n = .or (φ.unfold n) (ψ.unfold n) := by rw [unfold]
@[simp] theorem unfold_and (n : ℕ) (φ ψ : Formula α Var) :
    (Formula.and φ ψ).unfold n = .and (φ.unfold n) (ψ.unfold n) := by rw [unfold]
@[simp] theorem unfold_neg (n : ℕ) (φ : Formula α Var) :
    (Formula.neg φ).unfold n = .neg (φ.unfold n) := by rw [unfold]
@[simp] theorem unfold_next (n : ℕ) (φ : Formula α Var) :
    (Formula.next φ).unfold n = .next (φ.unfold n) := by rw [unfold]
@[simp] theorem unfold_var (n : ℕ) (X : Var) :
    (Formula.var X : Formula α Var).unfold n = .var X := by rw [unfold]
@[simp] theorem unfold_fp (n : ℕ) (σ : FixpointOp) (X : Var) (ψ : Formula α Var) :
    (Formula.fp σ X ψ).unfold n = iterSubst n X (ψ.unfold n) (initFormula σ) := by rw [unfold]

@[simp] theorem substEnv_bot (σ : Var → Formula α Var) :
    substEnv σ .bot = .bot := by rw [substEnv]
@[simp] theorem substEnv_top (σ : Var → Formula α Var) :
    substEnv σ .top = .top := by rw [substEnv]
@[simp] theorem substEnv_atom (σ : Var → Formula α Var) (a : α) :
    substEnv σ (.atom a) = .atom a := by rw [substEnv]
@[simp] theorem substEnv_or (σ : Var → Formula α Var) (φ ψ : Formula α Var) :
    substEnv σ (.or φ ψ) = .or (substEnv σ φ) (substEnv σ ψ) := by rw [substEnv]
@[simp] theorem substEnv_and (σ : Var → Formula α Var) (φ ψ : Formula α Var) :
    substEnv σ (.and φ ψ) = .and (substEnv σ φ) (substEnv σ ψ) := by rw [substEnv]
@[simp] theorem substEnv_neg (σ : Var → Formula α Var) (φ : Formula α Var) :
    substEnv σ (.neg φ) = .neg (substEnv σ φ) := by rw [substEnv]
@[simp] theorem substEnv_next (σ : Var → Formula α Var) (φ : Formula α Var) :
    substEnv σ (.next φ) = .next (substEnv σ φ) := by rw [substEnv]
@[simp] theorem substEnv_var_apply (σ : Var → Formula α Var) (X : Var) :
    substEnv σ (.var X) = σ X := by rw [substEnv]
@[simp] theorem substEnv_fp (σ : Var → Formula α Var) (op : FixpointOp) (Y : Var)
    (φ : Formula α Var) :
    substEnv σ (.fp op Y φ) = .fp op Y (substEnv (updateEnv σ Y (.var Y)) φ) := by rw [substEnv]

@[simp] theorem iterSubst_zero (X : Var) (ψ base : Formula α Var) :
    iterSubst 0 X ψ base = base := by rw [iterSubst]
@[simp] theorem iterSubst_succ (n : ℕ) (X : Var) (ψ base : Formula α Var) :
    iterSubst (n + 1) X ψ base = subst X (iterSubst n X ψ base) ψ := by rw [iterSubst]

theorem unfold_eq_self_of_isFixpointFree {n : ℕ} {φ : Formula α Var} (h : φ.IsFixpointFree) :
    φ.unfold n = φ := by
  induction φ with
  | bot | top | atom _ | var _ => rfl
  | or φ ψ ih1 ih2 | and φ ψ ih1 ih2 => simp [ih1 h.1, ih2 h.2]
  | neg φ ih | next φ ih => simp [ih h]
  | fp _ _ _ => exact False.elim h

@[simp] theorem sem_bot (w : ωSequence α) (env : Var → Set ℕ) :
    Formula.sem w env .bot = ∅ := by rw [sem]
@[simp] theorem sem_top (w : ωSequence α) (env : Var → Set ℕ) :
    Formula.sem w env .top = Set.univ := by rw [sem]
@[simp] theorem sem_atom (w : ωSequence α) (env : Var → Set ℕ) (a : α) :
    Formula.sem w env (.atom a) = {i : ℕ | w i = a} := by rw [sem]
@[simp] theorem sem_or (w : ωSequence α) (env : Var → Set ℕ) (φ ψ : Formula α Var) :
    Formula.sem w env (.or φ ψ) = Formula.sem w env φ ∪ Formula.sem w env ψ := by rw [sem]
@[simp] theorem sem_and (w : ωSequence α) (env : Var → Set ℕ) (φ ψ : Formula α Var) :
    Formula.sem w env (.and φ ψ) = Formula.sem w env φ ∩ Formula.sem w env ψ := by rw [sem]
@[simp] theorem sem_neg (w : ωSequence α) (env : Var → Set ℕ) (φ : Formula α Var) :
    Formula.sem w env (.neg φ) = (Formula.sem w env φ)ᶜ := by rw [sem]
@[simp] theorem sem_next (w : ωSequence α) (env : Var → Set ℕ) (φ : Formula α Var) :
    Formula.sem w env (.next φ) = {i : ℕ | i + 1 ∈ Formula.sem w env φ} := by rw [sem]
@[simp] theorem sem_var (w : ωSequence α) (env : Var → Set ℕ) (X : Var) :
    Formula.sem w env (.var X) = env X := by rw [sem]

theorem sem_fp_mu (w : ωSequence α) (env : Var → Set ℕ) (X : Var) (φ : Formula α Var) :
    Formula.sem w env (.fp .mu X φ) =
      sInf {S : Set ℕ | Formula.sem w (updateEnv env X S) φ ⊆ S} := by rw [sem]

theorem sem_fp_nu (w : ωSequence α) (env : Var → Set ℕ) (X : Var) (φ : Formula α Var) :
    Formula.sem w env (.fp .nu X φ) =
      sSup {S : Set ℕ | S ⊆ Formula.sem w (updateEnv env X S) φ} := by rw [sem]

theorem semClosed_eq (w : ωSequence α) (φ : Formula α Var) :
    Formula.semClosed w φ = Formula.sem w (fun _ ↦ ∅) φ := by rw [semClosed]

theorem subst_eq_substEnv (X : Var) (r φ : Formula α Var) :
    Formula.subst X r φ = Formula.substEnv (updateEnv Formula.var X r) φ := by rw [subst]

end Formula

/-! ### Finite Convergence Definitions (`def:finite-unfolding`, `main.tex:298-305`) -/

/-- Over a word `w`, a formula `φ` is equivalent to its `n`-th unfolding if `φ^m` and `φ`
define the same set of positions on `w` for all `m ≥ n` (`main.tex:298-299`). -/
def EquivToUnfolding (w : ωSequence α) (φ : Formula α Var) (n : ℕ) : Prop :=
  ∀ m ≥ n, Formula.semClosed w (φ.unfold m) = Formula.semClosed w φ

theorem equivToUnfolding_iff {w : ωSequence α} {φ : Formula α Var} {n : ℕ} :
    EquivToUnfolding w φ n ↔ ∀ m ≥ n, Formula.semClosed w (φ.unfold m) = Formula.semClosed w φ :=
  Iff.rfl

/-- An infinite word `w` has finite convergence (`def:finite-unfolding`, `main.tex:301-305`) if
every well-formed closed `L_μ`-formula is equivalent to its `n`-th unfolding on `w` for some
`n` depending on `w` and `φ`. -/
def HasFiniteConvergence (w : ωSequence α) : Prop :=
  ∀ φ : Formula α ℕ, φ.WellFormed → φ.IsClosed → ∃ n : ℕ, EquivToUnfolding w φ n

theorem hasFiniteConvergence_iff {w : ωSequence α} :
    HasFiniteConvergence w ↔
      ∀ φ : Formula α ℕ, φ.WellFormed → φ.IsClosed → ∃ n : ℕ, EquivToUnfolding w φ n :=
  Iff.rfl

/-- Uniform finite convergence at a fixed unfolding bound `n` (`main.tex:310-311`). -/
def HasUniformFiniteConvergence (w : ωSequence α) (n : ℕ) : Prop :=
  ∀ φ : Formula α ℕ, φ.WellFormed → φ.IsClosed → EquivToUnfolding w φ n

theorem hasUniformFiniteConvergence_iff {w : ωSequence α} {n : ℕ} :
    HasUniformFiniteConvergence w n ↔
      ∀ φ : Formula α ℕ, φ.WellFormed → φ.IsClosed → EquivToUnfolding w φ n :=
  Iff.rfl

end Papers.arxiv_2607_08181
