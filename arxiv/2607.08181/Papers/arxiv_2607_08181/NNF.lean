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
public import Papers.arxiv_2607_08181.MuCalculus

import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order

/-!
# Negation Normal Form and Unique-Binder Renaming for `L_μ`

Defines negation normal form (`NNF`) for the Linear-Time μ-calculus `L_μ`, proves exact semantic
and unfolding-preserving translation `Formula.toNNF` from well-formed closed `L_μ` formulas, and
establishes outer-before-inner unique-binder alpha-renaming (`NNF.renameUnique`, `NNF.WellNamed`)
together with the finite subformula closure `NNF.subformulas` used by the parity-game reduction.

## Main definitions

* `NNF`: negation-normal-form `L_μ` formulas (negation pushed to atomic propositions `natom`).
* `NNF.sem`, `NNF.semClosed`, `NNF.unfold`: semantics and bottom-up unfoldings on `NNF`.
* `Formula.toNNF`: translation of `Formula` into `NNF`.
* `NNF.renameUnique`, `NNF.WellNamed`, `NNF.subformulas`: unique-binder renaming in strictly
  increasing outer-to-inner index order and finite subformula list.

## Main results

* `Formula.toNNF_sem`, `Formula.toNNF_unfold_sem`: semantic and unfolding equivalence of
  `Formula.toNNF` for closed well-formed formulas.
* `NNF.sem_renameUnique`, `NNF.sem_unfold_renameUnique`: semantic and unfolding equivalence of
  `NNF.renameUnique`.
* `NNF.binder_unique_of_wellNamed`, `NNF.exists_binder_of_wellNamed`: unique binder lookup for
  well-named `NNF` formulas.
-/

public section

namespace Papers.arxiv_2607_08181

open Cslib Cslib.ωSequence

universe u v w

variable {α : Type u} {Var : Type v}

/-! ### Negation Normal Form Syntax and Semantics -/

/-- Negation-normal-form `L_μ` formulas over alphabet `α` and variable type `Var`. -/
inductive NNF (α : Type u) (Var : Type v) : Type (max u v)
  | bot
  | top
  | atom (a : α)
  | natom (a : α)
  | or (φ ψ : NNF α Var)
  | and (φ ψ : NNF α Var)
  | next (φ : NNF α Var)
  | var (X : Var)
  | fp (σ : FixpointOp) (X : Var) (φ : NNF α Var)
  deriving DecidableEq

namespace NNF

/-- Initial constant formula `ff` for `μ` and `tt` for `ν`. -/
def initFormula : FixpointOp → NNF α Var
  | .mu => .bot
  | .nu => .top

@[simp]
theorem initFormula_mu : (initFormula .mu : NNF α Var) = .bot := by rw [initFormula]

@[simp]
theorem initFormula_nu : (initFormula .nu : NNF α Var) = .top := by rw [initFormula]

/-- Set of free variables of an `NNF` formula. -/
def freeVars : NNF α Var → Set Var
  | .bot => ∅
  | .top => ∅
  | .atom _ => ∅
  | .natom _ => ∅
  | .or φ ψ => freeVars φ ∪ freeVars ψ
  | .and φ ψ => freeVars φ ∪ freeVars ψ
  | .next φ => freeVars φ
  | .var Y => {Y}
  | .fp _ Y φ => freeVars φ \ {Y}

/-- Set of bound variables of an `NNF` formula. -/
def boundVars : NNF α Var → Set Var
  | .bot => ∅
  | .top => ∅
  | .atom _ => ∅
  | .natom _ => ∅
  | .or φ ψ => boundVars φ ∪ boundVars ψ
  | .and φ ψ => boundVars φ ∪ boundVars ψ
  | .next φ => boundVars φ
  | .var _ => ∅
  | .fp _ Y φ => insert Y (boundVars φ)

/-- Closedness of an `NNF` formula. -/
def IsClosed (φ : NNF α Var) : Prop :=
  φ.freeVars = ∅

theorem isClosed_iff {φ : NNF α Var} : φ.IsClosed ↔ φ.freeVars = ∅ := Iff.rfl

/-- Predicate that an `NNF` formula contains no fixpoint operators. -/
def IsFixpointFree : NNF α Var → Prop
  | .bot => True
  | .top => True
  | .atom _ => True
  | .natom _ => True
  | .or φ ψ => IsFixpointFree φ ∧ IsFixpointFree ψ
  | .and φ ψ => IsFixpointFree φ ∧ IsFixpointFree ψ
  | .next φ => IsFixpointFree φ
  | .var _ => True
  | .fp _ _ _ => False

/-- Simultaneous syntactic substitution on `NNF` formulas. -/
noncomputable def substEnv (σ : Var → NNF α Var) : NNF α Var → NNF α Var
  | .bot => .bot
  | .top => .top
  | .atom a => .atom a
  | .natom a => .natom a
  | .or φ ψ => .or (substEnv σ φ) (substEnv σ ψ)
  | .and φ ψ => .and (substEnv σ φ) (substEnv σ ψ)
  | .next φ => .next (substEnv σ φ)
  | .var X => σ X
  | .fp op Y φ => .fp op Y (substEnv (updateEnv σ Y (.var Y)) φ)

/-- Single-variable syntactic substitution `φ[r / X]` on `NNF` formulas. -/
noncomputable def subst (X : Var) (r : NNF α Var) (φ : NNF α Var) : NNF α Var :=
  substEnv (updateEnv NNF.var X r) φ

/-- Iterated syntactic substitution on `NNF` formulas. -/
noncomputable def iterSubst : ℕ → Var → NNF α Var → NNF α Var → NNF α Var
  | 0, _, _, base => base
  | n + 1, X, ψ, base => subst X (iterSubst n X ψ base) ψ

/-- Bottom-up `n`-th unfolding of an `NNF` formula. -/
noncomputable def unfold (n : ℕ) : NNF α Var → NNF α Var
  | .bot => .bot
  | .top => .top
  | .atom a => .atom a
  | .natom a => .natom a
  | .or φ ψ => .or (unfold n φ) (unfold n ψ)
  | .and φ ψ => .and (unfold n φ) (unfold n ψ)
  | .next φ => .next (unfold n φ)
  | .var X => .var X
  | .fp σ X ψ => iterSubst n X (unfold n ψ) (initFormula σ)

/-- Knaster-Tarski semantics of an `NNF` formula on `w : Cslib.ωSequence α`. -/
noncomputable def sem (w : ωSequence α) : (Var → Set ℕ) → NNF α Var → Set ℕ
  | _, .bot => ∅
  | _, .top => Set.univ
  | _, .atom a => {i : ℕ | w i = a}
  | _, .natom a => {i : ℕ | w i ≠ a}
  | env, .or φ ψ => sem w env φ ∪ sem w env ψ
  | env, .and φ ψ => sem w env φ ∩ sem w env ψ
  | env, .next φ => {i : ℕ | i + 1 ∈ sem w env φ}
  | env, .var X => env X
  | env, .fp .mu X φ => sInf {S : Set ℕ | sem w (updateEnv env X S) φ ⊆ S}
  | env, .fp .nu X φ => sSup {S : Set ℕ | S ⊆ sem w (updateEnv env X S) φ}

/-- Closed `NNF` semantics evaluated at the empty assignment. -/
noncomputable def semClosed (w : ωSequence α) (φ : NNF α Var) : Set ℕ :=
  sem w (fun _ ↦ ∅) φ

@[simp] theorem sem_bot (w : ωSequence α) (env : Var → Set ℕ) : sem w env .bot = ∅ := by rw [sem]
@[simp] theorem sem_top (w : ωSequence α) (env : Var → Set ℕ) : sem w env .top = Set.univ := by
  rw [sem]
@[simp] theorem sem_atom (w : ωSequence α) (env : Var → Set ℕ) (a : α) :
    sem w env (.atom a) = {i : ℕ | w i = a} := by rw [sem]
@[simp] theorem sem_natom (w : ωSequence α) (env : Var → Set ℕ) (a : α) :
    sem w env (.natom a) = {i : ℕ | w i ≠ a} := by rw [sem]
@[simp] theorem sem_or (w : ωSequence α) (env : Var → Set ℕ) (φ ψ : NNF α Var) :
    sem w env (.or φ ψ) = sem w env φ ∪ sem w env ψ := by rw [sem]
@[simp] theorem sem_and (w : ωSequence α) (env : Var → Set ℕ) (φ ψ : NNF α Var) :
    sem w env (.and φ ψ) = sem w env φ ∩ sem w env ψ := by rw [sem]
@[simp] theorem sem_next (w : ωSequence α) (env : Var → Set ℕ) (φ : NNF α Var) :
    sem w env (.next φ) = {i : ℕ | i + 1 ∈ sem w env φ} := by rw [sem]
@[simp] theorem sem_var (w : ωSequence α) (env : Var → Set ℕ) (X : Var) :
    sem w env (.var X) = env X := by rw [sem]

theorem sem_fp_mu (w : ωSequence α) (env : Var → Set ℕ) (X : Var) (φ : NNF α Var) :
    sem w env (.fp .mu X φ) = sInf {S : Set ℕ | sem w (updateEnv env X S) φ ⊆ S} := by rw [sem]

theorem sem_fp_nu (w : ωSequence α) (env : Var → Set ℕ) (X : Var) (φ : NNF α Var) :
    sem w env (.fp .nu X φ) = sSup {S : Set ℕ | S ⊆ sem w (updateEnv env X S) φ} := by rw [sem]

theorem semClosed_eq (w : ωSequence α) (φ : NNF α Var) :
    semClosed w φ = sem w (fun _ ↦ ∅) φ := by rw [semClosed]

theorem sem_initFormula (w : ωSequence α) (env : Var → Set ℕ) (σ : FixpointOp) :
    sem w env (initFormula σ) = σ.initSet := by
  cases σ <;> simp [initFormula]

@[simp] theorem unfold_bot (n : ℕ) : (NNF.bot : NNF α Var).unfold n = .bot := by rw [unfold]
@[simp] theorem unfold_top (n : ℕ) : (NNF.top : NNF α Var).unfold n = .top := by rw [unfold]
@[simp] theorem unfold_atom (n : ℕ) (a : α) :
    (NNF.atom a : NNF α Var).unfold n = .atom a := by rw [unfold]
@[simp] theorem unfold_natom (n : ℕ) (a : α) :
    (NNF.natom a : NNF α Var).unfold n = .natom a := by rw [unfold]
@[simp] theorem unfold_or (n : ℕ) (φ ψ : NNF α Var) :
    (NNF.or φ ψ).unfold n = .or (φ.unfold n) (ψ.unfold n) := by rw [unfold]
@[simp] theorem unfold_and (n : ℕ) (φ ψ : NNF α Var) :
    (NNF.and φ ψ).unfold n = .and (φ.unfold n) (ψ.unfold n) := by rw [unfold]
@[simp] theorem unfold_next (n : ℕ) (φ : NNF α Var) :
    (NNF.next φ).unfold n = .next (φ.unfold n) := by rw [unfold]
@[simp] theorem unfold_var (n : ℕ) (X : Var) :
    (NNF.var X : NNF α Var).unfold n = .var X := by rw [unfold]
@[simp] theorem unfold_fp (n : ℕ) (σ : FixpointOp) (X : Var) (ψ : NNF α Var) :
    (NNF.fp σ X ψ).unfold n = iterSubst n X (ψ.unfold n) (initFormula σ) := by rw [unfold]

@[simp] theorem iterSubst_zero (X : Var) (ψ base : NNF α Var) :
    iterSubst 0 X ψ base = base := by rw [iterSubst]

@[simp] theorem iterSubst_succ (n : ℕ) (X : Var) (ψ base : NNF α Var) :
    iterSubst (n + 1) X ψ base = subst X (iterSubst n X ψ base) ψ := by rw [iterSubst]

theorem sem_mono (w : ωSequence α) {env₁ env₂ : Var → Set ℕ} (h : ∀ X, env₁ X ⊆ env₂ X)
    (φ : NNF α Var) : sem w env₁ φ ⊆ sem w env₂ φ := by
  induction φ generalizing env₁ env₂ with
  | bot | top | atom _ | natom _ => exact Set.Subset.rfl
  | or φ ψ ih1 ih2 => exact Set.union_subset_union (ih1 h) (ih2 h)
  | and φ ψ ih1 ih2 => exact Set.inter_subset_inter (ih1 h) (ih2 h)
  | next φ ih => intro i hi; exact ih h hi
  | var X => exact h X
  | fp σ X φ ih =>
    have hupd : ∀ S : Set ℕ, ∀ Y, updateEnv env₁ X S Y ⊆ updateEnv env₂ X S Y := by
      intro S Y
      by_cases hYX : Y = X
      · subst hYX; simp
      · simp [updateEnv_of_ne _ _ hYX, h Y]
    cases σ with
    | mu =>
      refine le_sInf ?_
      rintro S hS
      exact sInf_le ((ih (hupd S)).trans hS)
    | nu =>
      refine sSup_le ?_
      rintro S hS
      exact le_sSup (hS.trans (ih (hupd S)))

theorem sem_congr (w : ωSequence α) {env₁ env₂ : Var → Set ℕ} {φ : NNF α Var}
    (h : ∀ X ∈ φ.freeVars, env₁ X = env₂ X) : sem w env₁ φ = sem w env₂ φ := by
  induction φ generalizing env₁ env₂ with
  | bot | top | atom _ | natom _ => rfl
  | or φ ψ ih1 ih2 =>
    simp only [sem_or]
    rw [ih1 (fun X hX ↦ h X (Or.inl hX)), ih2 (fun X hX ↦ h X (Or.inr hX))]
  | and φ ψ ih1 ih2 =>
    simp only [sem_and]
    rw [ih1 (fun X hX ↦ h X (Or.inl hX)), ih2 (fun X hX ↦ h X (Or.inr hX))]
  | next φ ih =>
    simp only [sem_next]
    rw [ih h]
  | var X => exact h X rfl
  | fp σ X φ ih =>
    have hcongr : ∀ S : Set ℕ,
        sem w (updateEnv env₁ X S) φ = sem w (updateEnv env₂ X S) φ := by
      intro S
      apply ih
      intro Y hY
      by_cases hYX : Y = X
      · subst hYX; simp
      · simp only [updateEnv_of_ne _ _ hYX]
        exact h Y ⟨hY, hYX⟩
    cases σ <;> simp only [sem_fp_mu, sem_fp_nu, hcongr]

/-- Monotone operator `S ↦ ⟦φ⟧^w_{env[X ↦ S]}` for an `NNF` formula. -/
noncomputable def semOrderHom (w : ωSequence α) (env : Var → Set ℕ) (X : Var)
    (φ : NNF α Var) : Set ℕ →o Set ℕ where
  toFun S := sem w (updateEnv env X S) φ
  monotone' _ _ hS := sem_mono w (fun Y ↦ by
    by_cases hYX : Y = X
    · subst hYX; simpa using hS
    · simp [updateEnv_of_ne _ _ hYX]) φ

theorem sem_fp_mu_eq_lfp (w : ωSequence α) (env : Var → Set ℕ) (X : Var) (φ : NNF α Var) :
    sem w env (.fp .mu X φ) = OrderHom.lfp (semOrderHom w env X φ) := by
  rfl

theorem sem_fp_nu_eq_gfp (w : ωSequence α) (env : Var → Set ℕ) (X : Var) (φ : NNF α Var) :
    sem w env (.fp .nu X φ) = OrderHom.gfp (semOrderHom w env X φ) := by
  rfl

theorem sem_fp_unfold (w : ωSequence α) (env : Var → Set ℕ) (σ : FixpointOp) (X : Var)
    (φ : NNF α Var) :
    sem w env (.fp σ X φ) = sem w (updateEnv env X (sem w env (.fp σ X φ))) φ := by
  cases σ with
  | mu =>
    rw [sem_fp_mu_eq_lfp]
    exact (OrderHom.map_lfp (semOrderHom w env X φ)).symm
  | nu =>
    rw [sem_fp_nu_eq_gfp]
    exact (OrderHom.map_gfp (semOrderHom w env X φ)).symm

theorem isFixpointFree_substEnv {σ : Var → NNF α Var} {φ : NNF α Var}
    (hφ : φ.IsFixpointFree) (hσ : ∀ X, (σ X).IsFixpointFree) :
    (substEnv σ φ).IsFixpointFree := by
  induction φ with
  | bot | top | atom _ | natom _ => trivial
  | or φ ψ ih1 ih2 => exact ⟨ih1 hφ.1, ih2 hφ.2⟩
  | and φ ψ ih1 ih2 => exact ⟨ih1 hφ.1, ih2 hφ.2⟩
  | next φ ih => exact ih hφ
  | var X => exact hσ X
  | fp _ _ _ => exact False.elim hφ

theorem isFixpointFree_subst {X : Var} {r φ : NNF α Var}
    (hr : r.IsFixpointFree) (hφ : φ.IsFixpointFree) :
    (subst X r φ).IsFixpointFree :=
  isFixpointFree_substEnv hφ fun Y ↦ by
    by_cases hYX : Y = X
    · subst hYX; simpa using hr
    · simp [updateEnv_of_ne _ _ hYX, IsFixpointFree]

theorem isFixpointFree_iterSubst {n : ℕ} {X : Var} {ψ base : NNF α Var}
    (hψ : ψ.IsFixpointFree) (hbase : base.IsFixpointFree) :
    (iterSubst n X ψ base).IsFixpointFree := by
  induction n with
  | zero => exact hbase
  | succ n ih => exact isFixpointFree_subst ih hψ

theorem isFixpointFree_unfold (n : ℕ) (φ : NNF α Var) : (φ.unfold n).IsFixpointFree := by
  induction φ with
  | bot | top | atom _ | natom _ | var _ => trivial
  | or φ ψ ih1 ih2 => exact ⟨ih1, ih2⟩
  | and φ ψ ih1 ih2 => exact ⟨ih1, ih2⟩
  | next φ ih => exact ih
  | fp σ X ψ ih =>
    apply isFixpointFree_iterSubst ih
    cases σ <;> trivial

theorem sem_substEnv_of_isFixpointFree (w : ωSequence α) (env : Var → Set ℕ)
    (σ : Var → NNF α Var) {φ : NNF α Var} (hφ : φ.IsFixpointFree) :
    sem w env (substEnv σ φ) = sem w (fun X ↦ sem w env (σ X)) φ := by
  induction φ with
  | bot | top | atom _ | natom _ | var _ => rfl
  | or φ ψ ih1 ih2 => simp only [substEnv, sem_or, ih1 hφ.1, ih2 hφ.2]
  | and φ ψ ih1 ih2 => simp only [substEnv, sem_and, ih1 hφ.1, ih2 hφ.2]
  | next φ ih => simp only [substEnv, sem_next, ih hφ]
  | fp _ _ _ => exact False.elim hφ

theorem sem_subst_of_isFixpointFree (w : ωSequence α) (env : Var → Set ℕ)
    (X : Var) (r : NNF α Var) {φ : NNF α Var} (hφ : φ.IsFixpointFree) :
    sem w env (subst X r φ) = sem w (updateEnv env X (sem w env r)) φ := by
  rw [subst, sem_substEnv_of_isFixpointFree w env _ hφ]
  congr 1
  funext Y
  by_cases hYX : Y = X
  · subst hYX; simp
  · simp [updateEnv_of_ne _ _ hYX]

theorem sem_iterSubst_succ_of_isFixpointFree (w : ωSequence α) (env : Var → Set ℕ)
    (n : ℕ) (X : Var) {ψ : NNF α Var} (base : NNF α Var) (hψ : ψ.IsFixpointFree) :
    sem w env (iterSubst (n + 1) X ψ base) =
      sem w (updateEnv env X (sem w env (iterSubst n X ψ base))) ψ := by
  rw [iterSubst_succ, sem_subst_of_isFixpointFree w env X _ hψ]

theorem substEnv_var (φ : NNF α Var) : substEnv NNF.var φ = φ := by
  induction φ with
  | bot | top | atom _ | natom _ | var _ => rfl
  | or a b iha ihb | and a b iha ihb => simp [substEnv, iha, ihb]
  | next a iha => simp [substEnv, iha]
  | fp op Z a iha =>
    have hupd : updateEnv (NNF.var (α := α) (Var := Var)) Z (.var Z) = NNF.var := by
      funext W
      by_cases hWZ : W = Z
      · subst hWZ; simp
      · simp [updateEnv_of_ne _ _ hWZ]
    simp only [substEnv, hupd, iha]

end NNF

/-! ### Translation from `Formula` to `NNF` -/

namespace Formula

/-- Negation-pushing translation of `Formula` into `NNF` at polarity `pol`. -/
def toNNFAux (pol : Bool) : Formula α Var → NNF α Var
  | .bot => if pol then .bot else .top
  | .top => if pol then .top else .bot
  | .atom a => if pol then .atom a else .natom a
  | .or φ ψ =>
    if pol then .or (toNNFAux true φ) (toNNFAux true ψ)
    else .and (toNNFAux false φ) (toNNFAux false ψ)
  | .and φ ψ =>
    if pol then .and (toNNFAux true φ) (toNNFAux true ψ)
    else .or (toNNFAux false φ) (toNNFAux false ψ)
  | .neg φ => toNNFAux (!pol) φ
  | .next φ => .next (toNNFAux pol φ)
  | .var X => .var X
  | .fp σ X φ => .fp (if pol then σ else σ.dual) X (toNNFAux pol φ)

/-- Translation of a `Formula` into negation normal form (`NNF`). -/
def toNNF (φ : Formula α Var) : NNF α Var :=
  φ.toNNFAux true

theorem freeVars_toNNFAux (pol : Bool) (φ : Formula α Var) :
    (φ.toNNFAux pol).freeVars = φ.freeVars := by
  induction φ generalizing pol with
  | bot => cases pol <;> simp [toNNFAux, NNF.freeVars]
  | top => cases pol <;> simp [toNNFAux, NNF.freeVars]
  | atom _ => cases pol <;> simp [toNNFAux, NNF.freeVars]
  | or φ ψ ih1 ih2 => cases pol <;> simp [toNNFAux, NNF.freeVars, ih1, ih2]
  | and φ ψ ih1 ih2 => cases pol <;> simp [toNNFAux, NNF.freeVars, ih1, ih2]
  | neg φ ih => simp [toNNFAux, ih (!pol)]
  | next φ ih => simp [toNNFAux, NNF.freeVars, ih pol]
  | var X => simp [toNNFAux, NNF.freeVars]
  | fp σ X φ ih => simp [toNNFAux, NNF.freeVars, ih pol]

theorem toNNF_isClosed {φ : Formula α Var} (h : φ.IsClosed) : φ.toNNF.IsClosed := by
  rw [NNF.isClosed_iff, toNNF, freeVars_toNNFAux]
  exact Formula.isClosed_iff.mp h

theorem toNNFAux_sem (w : ωSequence α) {envN envF : Var → Set ℕ} {flipped : Var → Bool}
    (henv : ∀ X, envN X = if flipped X then (envF X)ᶜ else envF X)
    {pol : Bool} {φ : Formula α Var} (hwf : φ.WellFormed)
    (hpol : ∀ X, (SignedOccurs true X φ → flipped X = !pol) ∧
      (SignedOccurs false X φ → flipped X = pol)) :
    NNF.sem w envN (φ.toNNFAux pol) =
      if pol then Formula.sem w envF φ else (Formula.sem w envF φ)ᶜ := by
  induction φ generalizing envN envF flipped pol with
  | bot => cases pol <;> simp [toNNFAux]
  | top => cases pol <;> simp [toNNFAux]
  | atom a =>
    cases pol
    · ext i; simp [toNNFAux]
    · simp [toNNFAux]
  | or φ ψ ih1 ih2 =>
    obtain ⟨hwf1, hwf2⟩ := wellFormed_or_iff.mp hwf
    have hp1 : ∀ X, (SignedOccurs true X φ → flipped X = !pol) ∧
        (SignedOccurs false X φ → flipped X = pol) :=
      fun X ↦ ⟨fun h ↦ (hpol X).1 (signedOccurs_or_iff.mpr (Or.inl h)),
        fun h ↦ (hpol X).2 (signedOccurs_or_iff.mpr (Or.inl h))⟩
    have hp2 : ∀ X, (SignedOccurs true X ψ → flipped X = !pol) ∧
        (SignedOccurs false X ψ → flipped X = pol) :=
      fun X ↦ ⟨fun h ↦ (hpol X).1 (signedOccurs_or_iff.mpr (Or.inr h)),
        fun h ↦ (hpol X).2 (signedOccurs_or_iff.mpr (Or.inr h))⟩
    cases pol
    · simp only [toNNFAux, Bool.false_eq_true, ↓reduceIte, NNF.sem_and, Formula.sem_or,
        Set.compl_union]
      rw [ih1 henv hwf1 hp1, ih2 henv hwf2 hp2]
      simp
    · simp only [toNNFAux, ↓reduceIte, NNF.sem_or, Formula.sem_or]
      rw [ih1 henv hwf1 hp1, ih2 henv hwf2 hp2]
      simp
  | and φ ψ ih1 ih2 =>
    obtain ⟨hwf1, hwf2⟩ := wellFormed_and_iff.mp hwf
    have hp1 : ∀ X, (SignedOccurs true X φ → flipped X = !pol) ∧
        (SignedOccurs false X φ → flipped X = pol) :=
      fun X ↦ ⟨fun h ↦ (hpol X).1 (signedOccurs_and_iff.mpr (Or.inl h)),
        fun h ↦ (hpol X).2 (signedOccurs_and_iff.mpr (Or.inl h))⟩
    have hp2 : ∀ X, (SignedOccurs true X ψ → flipped X = !pol) ∧
        (SignedOccurs false X ψ → flipped X = pol) :=
      fun X ↦ ⟨fun h ↦ (hpol X).1 (signedOccurs_and_iff.mpr (Or.inr h)),
        fun h ↦ (hpol X).2 (signedOccurs_and_iff.mpr (Or.inr h))⟩
    cases pol
    · simp only [toNNFAux, Bool.false_eq_true, ↓reduceIte, NNF.sem_or, Formula.sem_and,
        Set.compl_inter]
      rw [ih1 henv hwf1 hp1, ih2 henv hwf2 hp2]
      simp
    · simp only [toNNFAux, ↓reduceIte, NNF.sem_and, Formula.sem_and]
      rw [ih1 henv hwf1 hp1, ih2 henv hwf2 hp2]
      simp
  | neg φ ih =>
    have hwf' : φ.WellFormed := (wellFormed_neg_iff φ).mp hwf
    have hp' : ∀ X, (SignedOccurs true X φ → flipped X = !(!pol)) ∧
        (SignedOccurs false X φ → flipped X = !pol) := by
      intro X
      constructor
      · intro h; simpa using (hpol X).2 ((signedOccurs_neg_iff false X φ).mpr (by simpa using h))
      · intro h; exact (hpol X).1 ((signedOccurs_neg_iff true X φ).mpr (by simpa using h))
    have hih := ih henv hwf' hp'
    cases pol <;> simpa [toNNFAux] using hih
  | next φ ih =>
    have hih := ih henv ((wellFormed_next_iff φ).mp hwf) (fun X ↦
      ⟨fun h ↦ (hpol X).1 ((signedOccurs_next_iff true X φ).mpr h),
       fun h ↦ (hpol X).2 ((signedOccurs_next_iff false X φ).mpr h)⟩)
    cases pol
    · ext i
      simp only [toNNFAux, NNF.sem_next, Formula.sem_next]
      simp only [Bool.false_eq_true, ↓reduceIte] at hih
      change i + 1 ∈ NNF.sem w envN (φ.toNNFAux false) ↔ i + 1 ∉ Formula.sem w envF φ
      rw [hih]; rfl
    · ext i
      simp only [toNNFAux, NNF.sem_next, Formula.sem_next]
      simp only [↓reduceIte] at hih
      change i + 1 ∈ NNF.sem w envN (φ.toNNFAux true) ↔ i + 1 ∈ Formula.sem w envF φ
      rw [hih]
  | var X =>
    have hfl : flipped X = !pol := (hpol X).1 (signedOccurs_var_iff.mpr ⟨rfl, rfl⟩)
    rw [toNNFAux, NNF.sem_var, henv X, hfl]
    cases pol <;> simp
  | fp σ X φ ih =>
    obtain ⟨hpos, hwfφ⟩ := wellFormed_fp_iff.mp hwf
    have hpφ : ∀ Y, (SignedOccurs true Y φ → updateEnv flipped X (!pol) Y = !pol) ∧
        (SignedOccurs false Y φ → updateEnv flipped X (!pol) Y = pol) := by
      intro Y
      by_cases hYX : Y = X
      · subst hYX
        exact ⟨fun _ ↦ updateEnv_self _ _ _,
          fun hf ↦ False.elim (isPositiveIn_iff.mp hpos hf)⟩
      · simp only [updateEnv_of_ne _ _ hYX]
        exact ⟨fun h ↦ (hpol Y).1 (signedOccurs_fp_iff.mpr ⟨hYX, h⟩),
          fun h ↦ (hpol Y).2 (signedOccurs_fp_iff.mpr ⟨hYX, h⟩)⟩
    cases pol with
    | true =>
      have hbody : ∀ S : Set ℕ,
          NNF.sem w (updateEnv envN X S) (φ.toNNFAux true) =
            Formula.sem w (updateEnv envF X S) φ := by
        intro S
        have henv' : ∀ Y, updateEnv envN X S Y =
            if updateEnv flipped X false Y then (updateEnv envF X S Y)ᶜ
            else updateEnv envF X S Y := by
          intro Y
          by_cases hYX : Y = X
          · subst hYX; simp
          · simp [updateEnv_of_ne _ _ hYX, henv Y]
        simpa using ih henv' hwfφ hpφ
      cases σ <;> simp [toNNFAux, NNF.sem_fp_mu, NNF.sem_fp_nu,
        Formula.sem_fp_mu, Formula.sem_fp_nu, hbody]
    | false =>
      have hbody : ∀ S : Set ℕ,
          NNF.sem w (updateEnv envN X S) (φ.toNNFAux false) =
            (Formula.sem w (updateEnv envF X Sᶜ) φ)ᶜ := by
        intro S
        have henv' : ∀ Y, updateEnv envN X S Y =
            if updateEnv flipped X true Y then (updateEnv envF X Sᶜ Y)ᶜ
            else updateEnv envF X Sᶜ Y := by
          intro Y
          by_cases hYX : Y = X
          · subst hYX; simp
          · simp [updateEnv_of_ne _ _ hYX, henv Y]
        simpa using ih henv' hwfφ hpφ
      cases σ with
      | mu =>
        simp only [toNNFAux, Bool.false_eq_true, ↓reduceIte, FixpointOp.dual_mu,
          NNF.sem_fp_nu, Formula.sem_fp_mu, hbody]
        ext i
        rw [Set.sSup_eq_sUnion, Set.sInf_eq_sInter]
        simp only [Set.mem_sUnion, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_sInter,
          not_forall]
        constructor
        · rintro ⟨T, hT, hiT⟩
          refine ⟨Tᶜ, ?_, by simpa using hiT⟩
          intro j hj
          exact fun hjT ↦ hT hjT hj
        · rintro ⟨S, hS, hiS⟩
          refine ⟨Sᶜ, ?_, hiS⟩
          intro j hj
          rw [compl_compl]
          exact fun hmem ↦ hj (hS hmem)
      | nu =>
        simp only [toNNFAux, Bool.false_eq_true, ↓reduceIte, FixpointOp.dual_nu,
          NNF.sem_fp_mu, Formula.sem_fp_nu, hbody]
        ext i
        rw [Set.sInf_eq_sInter, Set.sSup_eq_sUnion]
        simp only [Set.mem_sInter, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_sUnion,
          not_exists, not_and]
        constructor
        · intro h S hS
          have hcl : (Formula.sem w (updateEnv envF X (Sᶜ)ᶜ) φ)ᶜ ⊆ Sᶜ := by
            rw [compl_compl]
            exact Set.compl_subset_compl.mpr hS
          exact h Sᶜ hcl
        · intro h T hT
          by_contra hiT
          have hsub : Tᶜ ⊆ Formula.sem w (updateEnv envF X Tᶜ) φ := by
            intro j hj
            by_contra hnot
            exact hj (hT hnot)
          exact h Tᶜ hsub hiT

theorem toNNF_sem (w : ωSequence α) {φ : Formula α Var} (hwf : φ.WellFormed)
    (hcl : φ.IsClosed) : NNF.semClosed w φ.toNNF = Formula.semClosed w φ := by
  have hpol : ∀ X, (SignedOccurs true X φ → false = !true) ∧
      (SignedOccurs false X φ → false = true) := by
    intro X
    have hnot : X ∉ φ.freeVars := by
      rw [Formula.isClosed_iff.mp hcl]; exact Set.notMem_empty X
    have hns := mt mem_freeVars_iff_signedOccurs.mpr hnot
    exact ⟨fun h ↦ False.elim (hns (Or.inl h)), fun h ↦ False.elim (hns (Or.inr h))⟩
  simpa [NNF.semClosed, Formula.semClosed_eq, toNNF] using
    toNNFAux_sem w (envN := fun _ ↦ ∅) (envF := fun _ ↦ ∅) (flipped := fun _ ↦ false)
      (fun _ ↦ by simp) (pol := true) hwf hpol

theorem signedOccurs_substEnv_imp {b : Bool} {X : Var} {σ : Var → Formula α Var}
    {ψ : Formula α Var} (h : SignedOccurs b X (Formula.substEnv σ ψ)) :
    ∃ Y p, SignedOccurs p Y ψ ∧ SignedOccurs (if p then b else !b) X (σ Y) := by
  induction ψ generalizing b σ with
  | bot => rw [substEnv_bot] at h; exact False.elim (signedOccurs_bot b X h)
  | top => rw [substEnv_top] at h; exact False.elim (signedOccurs_top b X h)
  | atom a => rw [substEnv_atom] at h; exact False.elim (signedOccurs_atom b X a h)
  | or φ₁ φ₂ ih1 ih2 =>
    rw [substEnv_or, signedOccurs_or_iff] at h
    rcases h with h1 | h2
    · obtain ⟨Y, p, hp, hσ⟩ := ih1 h1
      exact ⟨Y, p, signedOccurs_or_iff.mpr (Or.inl hp), hσ⟩
    · obtain ⟨Y, p, hp, hσ⟩ := ih2 h2
      exact ⟨Y, p, signedOccurs_or_iff.mpr (Or.inr hp), hσ⟩
  | and φ₁ φ₂ ih1 ih2 =>
    rw [substEnv_and, signedOccurs_and_iff] at h
    rcases h with h1 | h2
    · obtain ⟨Y, p, hp, hσ⟩ := ih1 h1
      exact ⟨Y, p, signedOccurs_and_iff.mpr (Or.inl hp), hσ⟩
    · obtain ⟨Y, p, hp, hσ⟩ := ih2 h2
      exact ⟨Y, p, signedOccurs_and_iff.mpr (Or.inr hp), hσ⟩
  | neg φ ih =>
    rw [substEnv_neg, signedOccurs_neg_iff] at h
    obtain ⟨Y, p, hp, hσ⟩ := ih h
    refine ⟨Y, !p, (signedOccurs_neg_iff (!p) Y φ).mpr (by simpa using hp), ?_⟩
    cases p <;> cases b <;> simpa using hσ
  | next φ ih =>
    rw [substEnv_next, signedOccurs_next_iff] at h
    obtain ⟨Y, p, hp, hσ⟩ := ih h
    exact ⟨Y, p, (signedOccurs_next_iff p Y φ).mpr hp, hσ⟩
  | var Z =>
    rw [substEnv_var_apply] at h
    exact ⟨Z, true, signedOccurs_var_iff.mpr ⟨rfl, rfl⟩, by simpa using h⟩
  | fp op Z φ ih =>
    rw [substEnv_fp, signedOccurs_fp_iff] at h
    obtain ⟨hXZ, hφ⟩ := h
    obtain ⟨Y, p, hp, hσ⟩ := ih hφ
    by_cases hYZ : Y = Z
    · subst hYZ
      simp only [updateEnv_self] at hσ
      exact False.elim (hXZ (signedOccurs_var_iff.mp hσ).2)
    · simp only [updateEnv_of_ne _ _ hYZ] at hσ
      exact ⟨Y, p, signedOccurs_fp_iff.mpr ⟨hYZ, hp⟩, hσ⟩

theorem signedOccurs_subst_imp {b : Bool} {X Y : Var} {r ψ : Formula α Var}
    (hpos : IsPositiveIn Y ψ) (h : SignedOccurs b X (Formula.subst Y r ψ)) :
    (X ≠ Y ∧ SignedOccurs b X ψ) ∨ SignedOccurs b X r := by
  rw [subst_eq_substEnv] at h
  obtain ⟨Z, p, hp, hσ⟩ := signedOccurs_substEnv_imp h
  by_cases hZY : Z = Y
  · subst hZY
    cases p
    · exact False.elim (isPositiveIn_iff.mp hpos hp)
    · simp only [updateEnv_self, ↓reduceIte] at hσ
      exact Or.inr hσ
  · simp only [updateEnv_of_ne _ _ hZY] at hσ
    rcases signedOccurs_var_iff.mp hσ with ⟨hpb, rfl⟩
    have hpb' : p = b := by cases p <;> cases b <;> simp_all
    subst hpb'
    exact Or.inl ⟨hZY, hp⟩

theorem signedOccurs_iterSubst_init_imp {n : ℕ} {b : Bool} {X Y : Var} {σ : FixpointOp}
    {ψ : Formula α Var} (hpos : IsPositiveIn Y ψ)
    (h : SignedOccurs b X (Formula.iterSubst n Y ψ (Formula.initFormula σ))) :
    X ≠ Y ∧ SignedOccurs b X ψ := by
  induction n with
  | zero =>
    rw [iterSubst_zero] at h
    cases σ with
    | mu => rw [Formula.initFormula_mu] at h; exact False.elim (signedOccurs_bot b X h)
    | nu => rw [Formula.initFormula_nu] at h; exact False.elim (signedOccurs_top b X h)
  | succ n ih =>
    rw [iterSubst_succ] at h
    rcases signedOccurs_subst_imp hpos h with h1 | h2
    · exact h1
    · exact ih h2

theorem signedOccurs_unfold_imp {n : ℕ} {b : Bool} {X : Var} {φ : Formula α Var}
    (hwf : φ.WellFormed) (h : SignedOccurs b X (φ.unfold n)) :
    SignedOccurs b X φ := by
  induction φ generalizing b X with
  | bot => rw [Formula.unfold_bot] at h; exact False.elim (signedOccurs_bot b X h)
  | top => rw [Formula.unfold_top] at h; exact False.elim (signedOccurs_top b X h)
  | atom a => rw [Formula.unfold_atom] at h; exact False.elim (signedOccurs_atom b X a h)
  | var Y => simpa using h
  | or φ₁ φ₂ ih1 ih2 =>
    obtain ⟨hwf1, hwf2⟩ := wellFormed_or_iff.mp hwf
    rw [unfold_or, signedOccurs_or_iff] at h
    rcases h with h1 | h2
    · exact signedOccurs_or_iff.mpr (Or.inl (ih1 hwf1 h1))
    · exact signedOccurs_or_iff.mpr (Or.inr (ih2 hwf2 h2))
  | and φ₁ φ₂ ih1 ih2 =>
    obtain ⟨hwf1, hwf2⟩ := wellFormed_and_iff.mp hwf
    rw [unfold_and, signedOccurs_and_iff] at h
    rcases h with h1 | h2
    · exact signedOccurs_and_iff.mpr (Or.inl (ih1 hwf1 h1))
    · exact signedOccurs_and_iff.mpr (Or.inr (ih2 hwf2 h2))
  | neg φ ih =>
    rw [unfold_neg, signedOccurs_neg_iff] at h
    exact (signedOccurs_neg_iff b X φ).mpr (ih ((wellFormed_neg_iff φ).mp hwf) h)
  | next φ ih =>
    rw [unfold_next, signedOccurs_next_iff] at h
    exact (signedOccurs_next_iff b X φ).mpr (ih ((wellFormed_next_iff φ).mp hwf) h)
  | fp σ Y ψ ih =>
    obtain ⟨hpos, hwfψ⟩ := wellFormed_fp_iff.mp hwf
    rw [unfold_fp] at h
    have hpos_u : IsPositiveIn Y (ψ.unfold n) :=
      isPositiveIn_iff.mpr fun hf ↦ isPositiveIn_iff.mp hpos (ih hwfψ hf)
    obtain ⟨hXY, hψ⟩ := signedOccurs_iterSubst_init_imp hpos_u h
    exact signedOccurs_fp_iff.mpr ⟨hXY, ih hwfψ hψ⟩

theorem toNNFAux_subst {pol target : Bool} {X : Var} (r : Formula α Var) {ψ : Formula α Var}
    (hno : ¬ SignedOccurs (!(pol == target)) X ψ) :
    (Formula.subst X r ψ).toNNFAux pol = NNF.subst X (r.toNNFAux target) (ψ.toNNFAux pol) := by
  induction ψ generalizing pol with
  | bot => rw [subst_eq_substEnv, substEnv_bot]; cases pol <;> rfl
  | top => rw [subst_eq_substEnv, substEnv_top]; cases pol <;> rfl
  | atom a => rw [subst_eq_substEnv, substEnv_atom]; cases pol <;> rfl
  | or φ₁ φ₂ ih1 ih2 =>
    have h1 := ih1 (fun h ↦ hno (signedOccurs_or_iff.mpr (Or.inl h)))
    have h2 := ih2 (fun h ↦ hno (signedOccurs_or_iff.mpr (Or.inr h)))
    rw [subst_eq_substEnv, substEnv_or]
    rw [subst_eq_substEnv] at h1 h2
    cases pol <;> simp only [toNNFAux, NNF.subst, NNF.substEnv,
      Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢ <;> rw [h1, h2]
  | and φ₁ φ₂ ih1 ih2 =>
    have h1 := ih1 (fun h ↦ hno (signedOccurs_and_iff.mpr (Or.inl h)))
    have h2 := ih2 (fun h ↦ hno (signedOccurs_and_iff.mpr (Or.inr h)))
    rw [subst_eq_substEnv, substEnv_and]
    rw [subst_eq_substEnv] at h1 h2
    cases pol <;> simp only [toNNFAux, NNF.subst, NNF.substEnv,
      Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢ <;> rw [h1, h2]
  | neg φ ih =>
    have hno' : ¬ SignedOccurs (!((!pol) == target)) X φ := by
      intro hf
      apply hno
      rw [signedOccurs_neg_iff]
      cases pol <;> cases target <;> simpa using hf
    rw [subst_eq_substEnv, substEnv_neg, toNNFAux, toNNFAux]
    simpa [subst_eq_substEnv] using ih hno'
  | next φ ih =>
    rw [subst_eq_substEnv, substEnv_next, toNNFAux, toNNFAux, NNF.subst, NNF.substEnv]
    congr 1
    simpa [subst_eq_substEnv, NNF.subst] using
      ih (fun hf ↦ hno ((signedOccurs_next_iff _ X φ).mpr hf))
  | var Y =>
    rw [subst_eq_substEnv, substEnv_var_apply, toNNFAux, NNF.subst, NNF.substEnv]
    by_cases hYX : Y = X
    · subst hYX
      have hpt : pol = target := by
        cases pol <;> cases target
        · rfl
        · exfalso; exact hno (signedOccurs_var_iff.mpr ⟨rfl, rfl⟩)
        · exfalso; exact hno (signedOccurs_var_iff.mpr ⟨rfl, rfl⟩)
        · rfl
      subst hpt
      simp
    · simp [updateEnv_of_ne _ _ hYX, toNNFAux]
  | fp σ Y φ ih =>
    rw [subst_eq_substEnv, substEnv_fp, toNNFAux, toNNFAux, NNF.subst, NNF.substEnv]
    congr 1
    by_cases hYX : Y = X
    · subst hYX
      have hF : updateEnv (updateEnv Formula.var Y r) Y (.var Y) = Formula.var := by
        funext Z
        by_cases hZY : Z = Y
        · subst hZY; simp
        · simp [updateEnv_of_ne _ _ hZY]
      have hN : updateEnv (updateEnv NNF.var Y (r.toNNFAux target)) Y (.var Y) = NNF.var := by
        funext Z
        by_cases hZY : Z = Y
        · subst hZY; simp
        · simp [updateEnv_of_ne _ _ hZY]
      rw [hF, hN, Formula.substEnv_var, NNF.substEnv_var]
    · have hF : updateEnv (updateEnv Formula.var X r) Y (.var Y) =
          updateEnv Formula.var X r := by
        funext Z
        by_cases hZY : Z = Y
        · subst hZY; simp [updateEnv_of_ne _ _ hYX]
        · simp [updateEnv_of_ne _ _ hZY]
      have hN : updateEnv (updateEnv NNF.var X (r.toNNFAux target)) Y (.var Y) =
          updateEnv NNF.var X (r.toNNFAux target) := by
        funext Z
        by_cases hZY : Z = Y
        · subst hZY; simp [updateEnv_of_ne _ _ hYX]
        · simp [updateEnv_of_ne _ _ hZY]
      rw [hF, hN]
      simpa [subst_eq_substEnv, NNF.subst] using
        ih fun hf ↦ hno (signedOccurs_fp_iff.mpr ⟨Ne.symm hYX, hf⟩)

theorem toNNFAux_unfold (n : ℕ) (pol : Bool) {φ : Formula α Var} (hwf : φ.WellFormed) :
    (φ.unfold n).toNNFAux pol = (φ.toNNFAux pol).unfold n := by
  induction φ generalizing pol with
  | bot => rw [Formula.unfold_bot]; cases pol <;> rfl
  | top => rw [Formula.unfold_top]; cases pol <;> rfl
  | atom a => rw [Formula.unfold_atom]; cases pol <;> rfl
  | or φ₁ φ₂ ih1 ih2 =>
    obtain ⟨hwf1, hwf2⟩ := wellFormed_or_iff.mp hwf
    cases pol <;> simp [toNNFAux, ih1 _ hwf1, ih2 _ hwf2]
  | and φ₁ φ₂ ih1 ih2 =>
    obtain ⟨hwf1, hwf2⟩ := wellFormed_and_iff.mp hwf
    cases pol <;> simp [toNNFAux, ih1 _ hwf1, ih2 _ hwf2]
  | neg φ ih =>
    rw [Formula.unfold_neg, toNNFAux, toNNFAux]
    exact ih (!pol) ((wellFormed_neg_iff φ).mp hwf)
  | next φ ih =>
    simp [toNNFAux, ih pol ((wellFormed_next_iff φ).mp hwf)]
  | var X => rw [Formula.unfold_var]; rfl
  | fp σ X ψ ih =>
    obtain ⟨hpos, hwfψ⟩ := wellFormed_fp_iff.mp hwf
    have hpos_u : ¬ SignedOccurs (!(pol == pol)) X (ψ.unfold n) := by
      simp only [beq_self_eq_true, Bool.not_true]
      exact fun hf ↦ isPositiveIn_iff.mp hpos (signedOccurs_unfold_imp hwfψ hf)
    have hinit : (Formula.initFormula (α := α) (Var := Var) σ).toNNFAux pol =
        NNF.initFormula (if pol then σ else σ.dual) := by
      cases pol <;> cases σ <;> simp [toNNFAux]
    simp only [Formula.unfold_fp, toNNFAux, NNF.unfold_fp]
    rw [← ih pol hwfψ, ← hinit]
    have hiter : ∀ k : ℕ,
        (Formula.iterSubst k X (ψ.unfold n) (Formula.initFormula σ)).toNNFAux pol =
          NNF.iterSubst k X ((ψ.unfold n).toNNFAux pol)
            ((Formula.initFormula σ).toNNFAux pol) := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [Formula.iterSubst_succ, NNF.iterSubst_succ, toNNFAux_subst _ hpos_u, ihk]
    exact hiter n

private lemma wellFormed_of_isFixpointFree {ψ : Formula α Var}
    (hff : ψ.IsFixpointFree) : ψ.WellFormed := by
  induction ψ with
  | bot => exact wellFormed_bot
  | top => exact wellFormed_top
  | atom a => exact wellFormed_atom a
  | var X => exact wellFormed_var X
  | or a b iha ihb =>
    obtain ⟨h1, h2⟩ := isFixpointFree_or_iff.mp hff
    exact wellFormed_or_iff.mpr ⟨iha h1, ihb h2⟩
  | and a b iha ihb =>
    obtain ⟨h1, h2⟩ := isFixpointFree_and_iff.mp hff
    exact wellFormed_and_iff.mpr ⟨iha h1, ihb h2⟩
  | neg a iha => exact (wellFormed_neg_iff a).mpr (iha ((isFixpointFree_neg_iff a).mp hff))
  | next a iha => exact (wellFormed_next_iff a).mpr (iha ((isFixpointFree_next_iff a).mp hff))
  | fp σ X a => exact False.elim (not_isFixpointFree_fp σ X a hff)

theorem wellFormed_unfold (n : ℕ) {φ : Formula α Var} : (φ.unfold n).WellFormed :=
  wellFormed_of_isFixpointFree (Formula.isFixpointFree_unfold n φ)

theorem toNNF_unfold_sem (w : ωSequence α) (n : ℕ) {φ : Formula α Var}
    (hwf : φ.WellFormed) (hcl : φ.IsClosed) :
    NNF.semClosed w (φ.toNNF.unfold n) = Formula.semClosed w (φ.unfold n) := by
  rw [toNNF, ← toNNFAux_unfold n true hwf]
  have hcl_u : (φ.unfold n).IsClosed := by
    rw [Formula.isClosed_iff]
    exact Set.subset_empty_iff.mp
      ((Formula.freeVars_unfold_subset n φ).trans (by rw [Formula.isClosed_iff.mp hcl]))
  exact toNNF_sem w (wellFormed_unfold n) hcl_u

end Formula

/-! ### Unique-Binder Renaming (`WellNamed`) and Finite Subformula Closure -/

namespace NNF

/-- State-threading alpha-renaming assigning fresh `ℕ` binder indices in pre-order. -/
noncomputable def renameAux (env : Var → ℕ) (next : ℕ) : NNF α Var → NNF α ℕ × ℕ
  | .bot => (.bot, next)
  | .top => (.top, next)
  | .atom a => (.atom a, next)
  | .natom a => (.natom a, next)
  | .or φ ψ =>
    let p1 := renameAux env next φ
    let p2 := renameAux env p1.2 ψ
    (.or p1.1 p2.1, p2.2)
  | .and φ ψ =>
    let p1 := renameAux env next φ
    let p2 := renameAux env p1.2 ψ
    (.and p1.1 p2.1, p2.2)
  | .next φ =>
    let p1 := renameAux env next φ
    (.next p1.1, p1.2)
  | .var X => (.var (env X), next)
  | .fp σ X φ =>
    let p1 := renameAux (updateEnv env X next) (next + 1) φ
    (.fp σ next p1.1, p1.2)

/-- Alpha-renamed `NNF α ℕ` formula with unique outer-before-inner binders `0, 1, ..., k - 1`. -/
noncomputable def renameUnique (φ : NNF α Var) : NNF α ℕ :=
  (renameAux (fun _ ↦ 0) 0 φ).1

/-- Number of fixpoint binders in `φ.renameUnique`. -/
noncomputable def binderCount (φ : NNF α Var) : ℕ :=
  (renameAux (fun _ ↦ 0) 0 φ).2

/-- Structural well-namedness invariant: all free variables of `φ` lie in `scope`, and all bound
variables of `φ` partition `[lo, hi)` in strictly increasing outer-before-inner pre-order. -/
def WellNamed (scope : Set ℕ) (lo hi : ℕ) : NNF α ℕ → Prop
  | .bot => lo = hi
  | .top => lo = hi
  | .atom _ => lo = hi
  | .natom _ => lo = hi
  | .or φ ψ => ∃ mid, lo ≤ mid ∧ mid ≤ hi ∧ WellNamed scope lo mid φ ∧ WellNamed scope mid hi ψ
  | .and φ ψ => ∃ mid, lo ≤ mid ∧ mid ≤ hi ∧ WellNamed scope lo mid φ ∧ WellNamed scope mid hi ψ
  | .next φ => WellNamed scope lo hi φ
  | .var X => lo = hi ∧ X ∈ scope
  | .fp _ X φ => X = lo ∧ lo < hi ∧ WellNamed (insert lo scope) (lo + 1) hi φ

theorem wellNamed_le {scope : Set ℕ} {lo hi : ℕ} {φ : NNF α ℕ}
    (h : WellNamed scope lo hi φ) : lo ≤ hi := by
  induction φ generalizing scope lo hi with
  | bot | top | atom _ | natom _ => exact le_of_eq h
  | or _ _ _ _ | and _ _ _ _ =>
    obtain ⟨mid, h1, h2, _, _⟩ := h; exact le_trans h1 h2
  | next _ ih => exact ih h
  | var _ => exact le_of_eq h.1
  | fp _ _ _ _ => exact le_of_lt h.2.1

theorem renameAux_le (env : Var → ℕ) (next : ℕ) (φ : NNF α Var) :
    next ≤ (renameAux env next φ).2 := by
  induction φ generalizing env next with
  | bot | top | atom _ | natom _ | var _ => exact le_refl _
  | or φ ψ ih1 ih2 | and φ ψ ih1 ih2 =>
    exact le_trans (ih1 env next) (ih2 env _)
  | next φ ih => exact ih env next
  | fp _ X φ ih =>
    exact le_trans (Nat.le_succ next) (ih (updateEnv env X next) (next + 1))

theorem wellNamed_renameAux (env : Var → ℕ) (next : ℕ) {scope : Set ℕ} {φ : NNF α Var}
    (hfree : ∀ X ∈ φ.freeVars, env X ∈ scope) :
    WellNamed scope next (renameAux env next φ).2 (renameAux env next φ).1 := by
  induction φ generalizing env scope next with
  | bot | top | atom _ | natom _ => rfl
  | or φ ψ ih1 ih2 =>
    have h1 := ih1 env next (fun X hX ↦ hfree X (Or.inl hX))
    have hle1 := renameAux_le env next φ
    have h2 := ih2 env (renameAux env next φ).2 (fun X hX ↦ hfree X (Or.inr hX))
    exact ⟨(renameAux env next φ).2, hle1, renameAux_le env _ ψ, h1, h2⟩
  | and φ ψ ih1 ih2 =>
    have h1 := ih1 env next (fun X hX ↦ hfree X (Or.inl hX))
    have hle1 := renameAux_le env next φ
    have h2 := ih2 env (renameAux env next φ).2 (fun X hX ↦ hfree X (Or.inr hX))
    exact ⟨(renameAux env next φ).2, hle1, renameAux_le env _ ψ, h1, h2⟩
  | next φ ih => exact ih env next hfree
  | var X => exact ⟨rfl, hfree X rfl⟩
  | fp σ X φ ih =>
    have hfree' : ∀ Y ∈ φ.freeVars, updateEnv env X next Y ∈ insert next scope := by
      intro Y hY
      by_cases hYX : Y = X
      · subst hYX; simp
      · simp only [updateEnv_of_ne _ _ hYX]
        exact Set.mem_insert_of_mem next (hfree Y ⟨hY, hYX⟩)
    have h1 := ih (updateEnv env X next) (next + 1) hfree'
    exact ⟨rfl, Nat.lt_of_lt_of_le (Nat.lt_succ_self next) (renameAux_le _ _ φ), h1⟩

theorem renameUnique_wellNamed {φ : NNF α Var} (hcl : φ.IsClosed) :
    WellNamed ∅ 0 φ.binderCount φ.renameUnique := by
  apply wellNamed_renameAux (fun _ ↦ 0) 0
  intro X hX
  rw [hcl] at hX
  exact False.elim hX

theorem sem_renameAux (w : ωSequence α) (env : Var → ℕ) (next : ℕ)
    {envN : ℕ → Set ℕ} {envO : Var → Set ℕ} {φ : NNF α Var}
    (hfree : ∀ X ∈ φ.freeVars, env X < next)
    (henv : ∀ X ∈ φ.freeVars, envN (env X) = envO X) :
    sem w envN (renameAux env next φ).1 = sem w envO φ := by
  induction φ generalizing env next envN envO with
  | bot | top | atom _ | natom _ => rfl
  | or φ ψ ih1 ih2 =>
    simp only [renameAux, sem_or]
    have hle1 := renameAux_le env next φ
    rw [ih1 env next (fun X hX ↦ hfree X (Or.inl hX)) (fun X hX ↦ henv X (Or.inl hX)),
      ih2 env _ (fun X hX ↦ lt_of_lt_of_le (hfree X (Or.inr hX)) hle1)
        (fun X hX ↦ henv X (Or.inr hX))]
  | and φ ψ ih1 ih2 =>
    simp only [renameAux, sem_and]
    have hle1 := renameAux_le env next φ
    rw [ih1 env next (fun X hX ↦ hfree X (Or.inl hX)) (fun X hX ↦ henv X (Or.inl hX)),
      ih2 env _ (fun X hX ↦ lt_of_lt_of_le (hfree X (Or.inr hX)) hle1)
        (fun X hX ↦ henv X (Or.inr hX))]
  | next φ ih =>
    simp only [renameAux, sem_next, ih env next hfree henv]
  | var X => exact henv X rfl
  | fp σ X φ ih =>
    have hbody : ∀ S : Set ℕ,
        sem w (updateEnv envN next S) (renameAux (updateEnv env X next) (next + 1) φ).1 =
          sem w (updateEnv envO X S) φ := by
      intro S
      apply ih (updateEnv env X next) (next + 1)
      · intro Y hY
        by_cases hYX : Y = X
        · subst hYX; simp
        · simp only [updateEnv_of_ne _ _ hYX]
          exact Nat.lt_succ_of_lt (hfree Y ⟨hY, hYX⟩)
      · intro Y hY
        by_cases hYX : Y = X
        · subst hYX; simp
        · simp only [updateEnv_of_ne _ _ hYX]
          have hne : env Y ≠ next := ne_of_lt (hfree Y ⟨hY, hYX⟩)
          rw [updateEnv_of_ne _ _ hne]
          exact henv Y ⟨hY, hYX⟩
    cases σ <;> simp only [renameAux, sem_fp_mu, sem_fp_nu, hbody]

theorem sem_renameUnique (w : ωSequence α) {φ : NNF α Var} (hcl : φ.IsClosed) :
    semClosed w φ.renameUnique = semClosed w φ :=
  sem_renameAux w (fun _ ↦ 0) 0 (fun X hX ↦ by rw [hcl] at hX; exact False.elim hX)
    (fun _ _ ↦ rfl)

theorem sem_unfold_renameAux (w : ωSequence α) (n : ℕ) (env : Var → ℕ) (next : ℕ)
    {envN : ℕ → Set ℕ} {envO : Var → Set ℕ} {φ : NNF α Var}
    (hfree : ∀ X ∈ φ.freeVars, env X < next)
    (henv : ∀ X ∈ φ.freeVars, envN (env X) = envO X) :
    sem w envN ((renameAux env next φ).1.unfold n) = sem w envO (φ.unfold n) := by
  induction φ generalizing env next envN envO with
  | bot | top | atom _ | natom _ => rfl
  | or φ ψ ih1 ih2 =>
    simp only [renameAux, unfold_or, sem_or]
    have hle1 := renameAux_le env next φ
    rw [ih1 env next (fun X hX ↦ hfree X (Or.inl hX)) (fun X hX ↦ henv X (Or.inl hX)),
      ih2 env _ (fun X hX ↦ lt_of_lt_of_le (hfree X (Or.inr hX)) hle1)
        (fun X hX ↦ henv X (Or.inr hX))]
  | and φ ψ ih1 ih2 =>
    simp only [renameAux, unfold_and, sem_and]
    have hle1 := renameAux_le env next φ
    rw [ih1 env next (fun X hX ↦ hfree X (Or.inl hX)) (fun X hX ↦ henv X (Or.inl hX)),
      ih2 env _ (fun X hX ↦ lt_of_lt_of_le (hfree X (Or.inr hX)) hle1)
        (fun X hX ↦ henv X (Or.inr hX))]
  | next φ ih =>
    simp only [renameAux, unfold_next, sem_next, ih env next hfree henv]
  | var X => exact henv X rfl
  | fp σ X ψ ih =>
    simp only [renameAux, unfold_fp]
    have hiter : ∀ j : ℕ,
        sem w envN (iterSubst j next
          ((renameAux (updateEnv env X next) (next + 1) ψ).1.unfold n) (initFormula σ)) =
        sem w envO (iterSubst j X (ψ.unfold n) (initFormula σ)) := by
      intro j
      induction j with
      | zero => simp [sem_initFormula]
      | succ j ihj =>
        rw [sem_iterSubst_succ_of_isFixpointFree _ _ _ _ _ (isFixpointFree_unfold n _),
          sem_iterSubst_succ_of_isFixpointFree _ _ _ _ _ (isFixpointFree_unfold n _), ihj]
        apply ih (updateEnv env X next) (next + 1)
        · intro Y hY
          by_cases hYX : Y = X
          · subst hYX; simp
          · simp only [updateEnv_of_ne _ _ hYX]
            exact Nat.lt_succ_of_lt (hfree Y ⟨hY, hYX⟩)
        · intro Y hY
          by_cases hYX : Y = X
          · subst hYX; simp
          · simp only [updateEnv_of_ne _ _ hYX]
            have hne : env Y ≠ next := ne_of_lt (hfree Y ⟨hY, hYX⟩)
            rw [updateEnv_of_ne _ _ hne]
            exact henv Y ⟨hY, hYX⟩
    exact hiter n

theorem sem_unfold_renameUnique (w : ωSequence α) (n : ℕ) {φ : NNF α Var} (hcl : φ.IsClosed) :
    semClosed w (φ.renameUnique.unfold n) = semClosed w (φ.unfold n) :=
  sem_unfold_renameAux w n (fun _ ↦ 0) 0 (fun X hX ↦ by rw [hcl] at hX; exact False.elim hX)
    (fun _ _ ↦ rfl)

/-- Finite list of all syntactic subformulas of an `NNF` formula. -/
def subformulas : NNF α Var → List (NNF α Var)
  | .bot => [.bot]
  | .top => [.top]
  | .atom a => [.atom a]
  | .natom a => [.natom a]
  | .or φ ψ => .or φ ψ :: (subformulas φ ++ subformulas ψ)
  | .and φ ψ => .and φ ψ :: (subformulas φ ++ subformulas ψ)
  | .next φ => .next φ :: subformulas φ
  | .var X => [.var X]
  | .fp σ X φ => .fp σ X φ :: subformulas φ

theorem self_mem_subformulas (φ : NNF α Var) : φ ∈ φ.subformulas := by
  cases φ <;> simp [subformulas]

theorem mem_subformulas_or_left {φ ψ : NNF α Var} : φ ∈ (NNF.or φ ψ).subformulas :=
  List.mem_cons_of_mem _ (List.mem_append_left _ (self_mem_subformulas φ))

theorem mem_subformulas_or_right {φ ψ : NNF α Var} : ψ ∈ (NNF.or φ ψ).subformulas :=
  List.mem_cons_of_mem _ (List.mem_append_right _ (self_mem_subformulas ψ))

theorem mem_subformulas_and_left {φ ψ : NNF α Var} : φ ∈ (NNF.and φ ψ).subformulas :=
  List.mem_cons_of_mem _ (List.mem_append_left _ (self_mem_subformulas φ))

theorem mem_subformulas_and_right {φ ψ : NNF α Var} : ψ ∈ (NNF.and φ ψ).subformulas :=
  List.mem_cons_of_mem _ (List.mem_append_right _ (self_mem_subformulas ψ))

theorem mem_subformulas_next {φ : NNF α Var} : φ ∈ (NNF.next φ).subformulas :=
  List.mem_cons_of_mem _ (self_mem_subformulas φ)

theorem mem_subformulas_fp {σ : FixpointOp} {X : Var} {φ : NNF α Var} :
    φ ∈ (NNF.fp σ X φ).subformulas :=
  List.mem_cons_of_mem _ (self_mem_subformulas φ)

theorem subformulas_trans {χ ψ φ : NNF α Var}
    (h1 : χ ∈ ψ.subformulas) (h2 : ψ ∈ φ.subformulas) : χ ∈ φ.subformulas := by
  induction φ with
  | bot | top | atom _ | natom _ | var _ =>
    simp only [subformulas, List.mem_singleton] at h2
    subst h2; exact h1
  | or a b iha ihb | and a b iha ihb =>
    simp only [subformulas, List.mem_cons, List.mem_append] at h2 ⊢
    rcases h2 with rfl | h2 | h2
    · simpa [subformulas] using h1
    · exact Or.inr (Or.inl (iha h2))
    · exact Or.inr (Or.inr (ihb h2))
  | next a iha | fp _ _ a iha =>
    simp only [subformulas, List.mem_cons] at h2 ⊢
    rcases h2 with rfl | h2
    · simpa [subformulas] using h1
    · exact Or.inr (iha h2)

theorem mem_subformulas_wellNamed {scope : Set ℕ} {lo hi : ℕ} {φ ψ : NNF α ℕ}
    (hsc : ∀ Y ∈ scope, Y < lo) (h : WellNamed scope lo hi φ) (hmem : ψ ∈ φ.subformulas) :
    ∃ scope' lo' hi', (∀ Y ∈ scope', Y < lo') ∧ lo ≤ lo' ∧ hi' ≤ hi ∧
      WellNamed scope' lo' hi' ψ := by
  induction φ generalizing scope lo hi with
  | bot | top | atom _ | natom _ | var _ =>
    simp only [subformulas, List.mem_singleton] at hmem
    subst hmem; exact ⟨scope, lo, hi, hsc, le_refl _, le_refl _, h⟩
  | or a b iha ihb | and a b iha ihb =>
    obtain ⟨mid, h1, h2, ha, hb⟩ := h
    simp only [subformulas, List.mem_cons, List.mem_append] at hmem
    rcases hmem with rfl | hmem | hmem
    · exact ⟨scope, lo, hi, hsc, le_refl _, le_refl _, ⟨mid, h1, h2, ha, hb⟩⟩
    · obtain ⟨sc', lo', hi', hsc', hlo, hhi, hwn⟩ := iha hsc ha hmem
      exact ⟨sc', lo', hi', hsc', hlo, le_trans hhi h2, hwn⟩
    · obtain ⟨sc', lo', hi', hsc', hlo, hhi, hwn⟩ :=
        ihb (fun Y hY ↦ lt_of_lt_of_le (hsc Y hY) h1) hb hmem
      exact ⟨sc', lo', hi', hsc', le_trans h1 hlo, hhi, hwn⟩
  | next a iha =>
    simp only [subformulas, List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · exact ⟨scope, lo, hi, hsc, le_refl _, le_refl _, h⟩
    · exact iha hsc h hmem
  | fp σ X a iha =>
    obtain ⟨hX, hlt, ha⟩ := h
    simp only [subformulas, List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · exact ⟨scope, lo, hi, hsc, le_refl _, le_refl _, ⟨hX, hlt, ha⟩⟩
    · have hsc_ins : ∀ Y ∈ insert lo scope, Y < lo + 1 := by
        rintro Y (rfl | hY)
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (hsc Y hY)
      obtain ⟨sc', lo', hi', hsc', hlo, hhi, hwn⟩ := iha hsc_ins ha hmem
      exact ⟨sc', lo', hi', hsc', le_trans (Nat.le_succ lo) hlo, hhi, hwn⟩

theorem freeVars_subset_scope_of_wellNamed {scope : Set ℕ} {lo hi : ℕ} {φ : NNF α ℕ}
    (h : WellNamed scope lo hi φ) : φ.freeVars ⊆ scope := by
  induction φ generalizing scope lo hi with
  | bot | top | atom _ | natom _ => exact Set.empty_subset _
  | or a b iha ihb | and a b iha ihb =>
    obtain ⟨mid, _, _, ha, hb⟩ := h
    exact Set.union_subset (iha ha) (ihb hb)
  | next a iha => exact iha h
  | var Y =>
    intro X hX
    simp only [freeVars, Set.mem_singleton_iff] at hX
    subst hX; exact h.2
  | fp σ Y a iha =>
    obtain ⟨hY, _, ha⟩ := h
    intro X hX
    obtain ⟨hXa, hne⟩ := hX
    have hmem := iha ha hXa
    rcases hmem with rfl | hsc
    · exact False.elim (hne hY.symm)
    · exact hsc

theorem boundVars_mem_Ico_of_wellNamed {scope : Set ℕ} {lo hi : ℕ} {φ : NNF α ℕ}
    (h : WellNamed scope lo hi φ) {X : ℕ} (hX : X ∈ φ.boundVars) : lo ≤ X ∧ X < hi := by
  induction φ generalizing scope lo hi with
  | bot | top | atom _ | natom _ | var _ => exact False.elim hX
  | or a b iha ihb | and a b iha ihb =>
    obtain ⟨mid, h1, h2, ha, hb⟩ := h
    rcases hX with hX | hX
    · obtain ⟨hl, hr⟩ := iha ha hX; exact ⟨hl, lt_of_lt_of_le hr h2⟩
    · obtain ⟨hl, hr⟩ := ihb hb hX; exact ⟨le_trans h1 hl, hr⟩
  | next a iha => exact iha h hX
  | fp σ Y a iha =>
    obtain ⟨hY, hlt, ha⟩ := h
    rcases hX with rfl | hX
    · exact ⟨le_of_eq hY.symm, hY ▸ hlt⟩
    · obtain ⟨hl, hr⟩ := iha ha hX; exact ⟨le_trans (Nat.le_succ lo) hl, hr⟩

theorem fp_mem_subformulas_range {scope : Set ℕ} {lo hi : ℕ} {φ ψ : NNF α ℕ} {σ : FixpointOp}
    {X : ℕ} (hsc : ∀ Y ∈ scope, Y < lo) (h : WellNamed scope lo hi φ)
    (hmem : .fp σ X ψ ∈ φ.subformulas) : lo ≤ X ∧ X < hi := by
  obtain ⟨_, lo', hi', _, hlo, hhi, hX, hlt, _⟩ := mem_subformulas_wellNamed hsc h hmem
  exact ⟨hX ▸ hlo, lt_of_lt_of_le (hX ▸ hlt) hhi⟩

theorem var_lt_of_mem_subformulas {hi : ℕ} {φ : NNF α ℕ}
    (h : WellNamed ∅ 0 hi φ) {X : ℕ} (hmem : .var X ∈ φ.subformulas) : X < hi := by
  obtain ⟨sc', lo', hi', hsc', _, hhi, hlo_eq, hXsc⟩ :=
    mem_subformulas_wellNamed (fun _ hY ↦ False.elim hY) h hmem
  exact lt_of_lt_of_le (hsc' X hXsc) (hlo_eq ▸ hhi)

theorem binder_body_freeVars_le {hi : ℕ} {φ ψ : NNF α ℕ} {σ : FixpointOp} {X : ℕ}
    (h : WellNamed ∅ 0 hi φ) (hmem : .fp σ X ψ ∈ φ.subformulas)
    {Y : ℕ} (hY : Y ∈ ψ.freeVars) : Y ≤ X := by
  obtain ⟨sc', lo', hi', hsc', _, _, hX, _, hψ⟩ :=
    mem_subformulas_wellNamed (fun _ hy ↦ False.elim hy) h hmem
  have hmemY := freeVars_subset_scope_of_wellNamed hψ hY
  rcases hmemY with rfl | hscY
  · exact le_of_eq hX.symm
  · exact le_of_lt (hX ▸ hsc' Y hscY)

theorem binder_unique_of_wellNamed {scope : Set ℕ} {lo hi : ℕ} {φ ψ₁ ψ₂ : NNF α ℕ}
    {σ₁ σ₂ : FixpointOp} {X : ℕ} (hsc : ∀ Y ∈ scope, Y < lo) (h : WellNamed scope lo hi φ)
    (h1 : .fp σ₁ X ψ₁ ∈ φ.subformulas) (h2 : .fp σ₂ X ψ₂ ∈ φ.subformulas) :
    σ₁ = σ₂ ∧ ψ₁ = ψ₂ := by
  induction φ generalizing scope lo hi with
  | bot | top | atom _ | natom _ | var _ =>
    simp [subformulas] at h1
  | or a b iha ihb | and a b iha ihb =>
    obtain ⟨mid, h1le, _, ha, hb⟩ := h
    have hsc_b : ∀ Y ∈ scope, Y < mid := fun Y hY ↦ lt_of_lt_of_le (hsc Y hY) h1le
    simp only [subformulas, List.mem_cons, List.mem_append, reduceCtorEq, false_or] at h1 h2
    rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
    · exact iha hsc ha h1a h2a
    · have r1 := fp_mem_subformulas_range hsc ha h1a
      have r2 := fp_mem_subformulas_range hsc_b hb h2b
      omega
    · have r1 := fp_mem_subformulas_range hsc_b hb h1b
      have r2 := fp_mem_subformulas_range hsc ha h2a
      omega
    · exact ihb hsc_b hb h1b h2b
  | next a iha =>
    simp only [subformulas, List.mem_cons, reduceCtorEq, false_or] at h1 h2
    exact iha hsc h h1 h2
  | fp σ Y a iha =>
    obtain ⟨hY, _, ha⟩ := h
    have hsc_ins : ∀ Z ∈ insert lo scope, Z < lo + 1 := by
      rintro Z (rfl | hZ)
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (hsc Z hZ)
    simp only [subformulas, List.mem_cons, NNF.fp.injEq] at h1 h2
    rcases h1 with ⟨rfl, hX1, rfl⟩ | h1a <;> rcases h2 with ⟨rfl, hX2, rfl⟩ | h2a
    · exact ⟨rfl, rfl⟩
    · have r2 := fp_mem_subformulas_range hsc_ins ha h2a; omega
    · have r1 := fp_mem_subformulas_range hsc_ins ha h1a; omega
    · exact iha hsc_ins ha h1a h2a

theorem exists_binder_of_wellNamed {scope : Set ℕ} {lo hi : ℕ} {φ : NNF α ℕ}
    (h : WellNamed scope lo hi φ) {X : ℕ} (hlo : lo ≤ X) (hhi : X < hi) :
    ∃ σ ψ, .fp σ X ψ ∈ φ.subformulas := by
  induction φ generalizing scope lo hi with
  | bot | top | atom _ | natom _ =>
    have heq : lo = hi := h
    omega
  | var _ =>
    have heq : lo = hi := h.1
    omega
  | or a b iha ihb | and a b iha ihb =>
    obtain ⟨mid, h1, h2, ha, hb⟩ := h
    by_cases hlt : X < mid
    · obtain ⟨σ, ψ, hm⟩ := iha ha hlo hlt
      exact ⟨σ, ψ, List.mem_cons_of_mem _ (List.mem_append_left _ hm)⟩
    · obtain ⟨σ, ψ, hm⟩ := ihb hb (by omega) hhi
      exact ⟨σ, ψ, List.mem_cons_of_mem _ (List.mem_append_right _ hm)⟩
  | next a iha =>
    obtain ⟨σ, ψ, hm⟩ := iha h hlo hhi
    exact ⟨σ, ψ, List.mem_cons_of_mem _ hm⟩
  | fp σ Y a iha =>
    obtain ⟨hY, hlt, ha⟩ := h
    by_cases hEq : X = lo
    · subst hEq; rw [← hY]; exact ⟨σ, a, self_mem_subformulas _⟩
    · obtain ⟨σ', ψ', hm⟩ := iha ha (by omega) hhi
      exact ⟨σ', ψ', List.mem_cons_of_mem _ hm⟩

theorem wellNamed_isClosed {hi : ℕ} {φ : NNF α ℕ} (h : WellNamed ∅ 0 hi φ) : φ.IsClosed := by
  rw [isClosed_iff]
  exact Set.subset_empty_iff.mp (freeVars_subset_scope_of_wellNamed h)

theorem wellNamed_var_iff {scope : Set ℕ} {lo hi X : ℕ} :
    WellNamed scope lo hi (NNF.var X : NNF α ℕ) ↔ lo = hi ∧ X ∈ scope := Iff.rfl

theorem wellNamed_or_iff {scope : Set ℕ} {lo hi : ℕ} {φ ψ : NNF α ℕ} :
    WellNamed scope lo hi (.or φ ψ) ↔
      ∃ mid, lo ≤ mid ∧ mid ≤ hi ∧ WellNamed scope lo mid φ ∧ WellNamed scope mid hi ψ := Iff.rfl

theorem wellNamed_and_iff {scope : Set ℕ} {lo hi : ℕ} {φ ψ : NNF α ℕ} :
    WellNamed scope lo hi (.and φ ψ) ↔
      ∃ mid, lo ≤ mid ∧ mid ≤ hi ∧ WellNamed scope lo mid φ ∧ WellNamed scope mid hi ψ := Iff.rfl

theorem wellNamed_next_iff {scope : Set ℕ} {lo hi : ℕ} {φ : NNF α ℕ} :
    WellNamed scope lo hi (.next φ) ↔ WellNamed scope lo hi φ := Iff.rfl

theorem wellNamed_fp_iff {scope : Set ℕ} {lo hi : ℕ} {σ : FixpointOp} {X : ℕ} {φ : NNF α ℕ} :
    WellNamed scope lo hi (.fp σ X φ) ↔
      X = lo ∧ lo < hi ∧ WellNamed (insert lo scope) (lo + 1) hi φ := Iff.rfl

@[simp] theorem freeVars_bot : (NNF.bot : NNF α Var).freeVars = ∅ := by rw [freeVars]
@[simp] theorem freeVars_top : (NNF.top : NNF α Var).freeVars = ∅ := by rw [freeVars]
@[simp] theorem freeVars_atom (a : α) : (NNF.atom a : NNF α Var).freeVars = ∅ := by rw [freeVars]
@[simp] theorem freeVars_natom (a : α) : (NNF.natom a : NNF α Var).freeVars = ∅ := by rw [freeVars]
@[simp] theorem freeVars_or (φ ψ : NNF α Var) :
    (NNF.or φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by rw [freeVars]
@[simp] theorem freeVars_and (φ ψ : NNF α Var) :
    (NNF.and φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by rw [freeVars]
@[simp] theorem freeVars_next (φ : NNF α Var) : (NNF.next φ).freeVars = φ.freeVars := by
  rw [freeVars]
@[simp] theorem freeVars_var (X : Var) : (NNF.var X : NNF α Var).freeVars = {X} := by rw [freeVars]
@[simp] theorem freeVars_fp (σ : FixpointOp) (X : Var) (φ : NNF α Var) :
    (NNF.fp σ X φ).freeVars = φ.freeVars \ {X} := by rw [freeVars]

@[simp] theorem boundVars_bot : (NNF.bot : NNF α Var).boundVars = ∅ := by rw [boundVars]
@[simp] theorem boundVars_top : (NNF.top : NNF α Var).boundVars = ∅ := by rw [boundVars]
@[simp] theorem boundVars_atom (a : α) : (NNF.atom a : NNF α Var).boundVars = ∅ := by rw [boundVars]
@[simp] theorem boundVars_natom (a : α) : (NNF.natom a : NNF α Var).boundVars = ∅ := by
  rw [boundVars]
@[simp] theorem boundVars_or (φ ψ : NNF α Var) :
    (NNF.or φ ψ).boundVars = φ.boundVars ∪ ψ.boundVars := by rw [boundVars]
@[simp] theorem boundVars_and (φ ψ : NNF α Var) :
    (NNF.and φ ψ).boundVars = φ.boundVars ∪ ψ.boundVars := by rw [boundVars]
@[simp] theorem boundVars_next (φ : NNF α Var) : (NNF.next φ).boundVars = φ.boundVars := by
  rw [boundVars]
@[simp] theorem boundVars_var (X : Var) : (NNF.var X : NNF α Var).boundVars = ∅ := by rw [boundVars]
@[simp] theorem boundVars_fp (σ : FixpointOp) (X : Var) (φ : NNF α Var) :
    (NNF.fp σ X φ).boundVars = insert X φ.boundVars := by rw [boundVars]

@[simp] theorem substEnv_bot (σ : Var → NNF α Var) : substEnv σ .bot = .bot := by rw [substEnv]
@[simp] theorem substEnv_top (σ : Var → NNF α Var) : substEnv σ .top = .top := by rw [substEnv]
@[simp] theorem substEnv_atom (σ : Var → NNF α Var) (a : α) :
    substEnv σ (.atom a) = .atom a := by rw [substEnv]
@[simp] theorem substEnv_natom (σ : Var → NNF α Var) (a : α) :
    substEnv σ (.natom a) = .natom a := by rw [substEnv]
@[simp] theorem substEnv_or (σ : Var → NNF α Var) (φ ψ : NNF α Var) :
    substEnv σ (.or φ ψ) = .or (substEnv σ φ) (substEnv σ ψ) := by rw [substEnv]
@[simp] theorem substEnv_and (σ : Var → NNF α Var) (φ ψ : NNF α Var) :
    substEnv σ (.and φ ψ) = .and (substEnv σ φ) (substEnv σ ψ) := by rw [substEnv]
@[simp] theorem substEnv_next (σ : Var → NNF α Var) (φ : NNF α Var) :
    substEnv σ (.next φ) = .next (substEnv σ φ) := by rw [substEnv]
@[simp] theorem substEnv_var_apply (σ : Var → NNF α Var) (X : Var) :
    substEnv σ (.var X) = σ X := by rw [substEnv]
@[simp] theorem substEnv_fp (σ : Var → NNF α Var) (op : FixpointOp) (Y : Var) (φ : NNF α Var) :
    substEnv σ (.fp op Y φ) = .fp op Y (substEnv (updateEnv σ Y (.var Y)) φ) := by rw [substEnv]
theorem subst_eq_substEnv (X : Var) (r φ : NNF α Var) :
    subst X r φ = substEnv (updateEnv NNF.var X r) φ := by rw [subst]

@[simp] theorem renameAux_bot (env : Var → ℕ) (next : ℕ) :
    renameAux env next (NNF.bot : NNF α Var) = (.bot, next) := by rw [renameAux]
@[simp] theorem renameAux_top (env : Var → ℕ) (next : ℕ) :
    renameAux env next (NNF.top : NNF α Var) = (.top, next) := by rw [renameAux]
@[simp] theorem renameAux_atom (env : Var → ℕ) (next : ℕ) (a : α) :
    renameAux env next (NNF.atom a : NNF α Var) = (.atom a, next) := by rw [renameAux]
@[simp] theorem renameAux_natom (env : Var → ℕ) (next : ℕ) (a : α) :
    renameAux env next (NNF.natom a : NNF α Var) = (.natom a, next) := by rw [renameAux]
@[simp] theorem renameAux_or (env : Var → ℕ) (next : ℕ) (φ ψ : NNF α Var) :
    renameAux env next (.or φ ψ) =
      let p1 := renameAux env next φ
      let p2 := renameAux env p1.2 ψ
      (.or p1.1 p2.1, p2.2) := by rw [renameAux]
@[simp] theorem renameAux_and (env : Var → ℕ) (next : ℕ) (φ ψ : NNF α Var) :
    renameAux env next (.and φ ψ) =
      let p1 := renameAux env next φ
      let p2 := renameAux env p1.2 ψ
      (.and p1.1 p2.1, p2.2) := by rw [renameAux]
@[simp] theorem renameAux_next (env : Var → ℕ) (next : ℕ) (φ : NNF α Var) :
    renameAux env next (.next φ) =
      let p1 := renameAux env next φ
      (.next p1.1, p1.2) := by rw [renameAux]
@[simp] theorem renameAux_var (env : Var → ℕ) (next : ℕ) (X : Var) :
    renameAux env next (NNF.var X : NNF α Var) = (.var (env X), next) := by rw [renameAux]
@[simp] theorem renameAux_fp (env : Var → ℕ) (next : ℕ) (σ : FixpointOp) (X : Var)
    (φ : NNF α Var) :
    renameAux env next (.fp σ X φ) =
      let p1 := renameAux (updateEnv env X next) (next + 1) φ
      (.fp σ next p1.1, p1.2) := by rw [renameAux]
theorem renameUnique_eq (φ : NNF α Var) :
    φ.renameUnique = (renameAux (fun _ ↦ 0) 0 φ).1 := by rw [renameUnique]
theorem binderCount_eq (φ : NNF α Var) :
    φ.binderCount = (renameAux (fun _ ↦ 0) 0 φ).2 := by rw [binderCount]

@[simp] theorem subformulas_bot : (NNF.bot : NNF α Var).subformulas = [.bot] := by rw [subformulas]
@[simp] theorem subformulas_top : (NNF.top : NNF α Var).subformulas = [.top] := by rw [subformulas]
@[simp] theorem subformulas_atom (a : α) :
    (NNF.atom a : NNF α Var).subformulas = [.atom a] := by rw [subformulas]
@[simp] theorem subformulas_natom (a : α) :
    (NNF.natom a : NNF α Var).subformulas = [.natom a] := by rw [subformulas]
@[simp] theorem subformulas_or (φ ψ : NNF α Var) :
    (NNF.or φ ψ).subformulas = .or φ ψ :: (φ.subformulas ++ ψ.subformulas) := by rw [subformulas]
@[simp] theorem subformulas_and (φ ψ : NNF α Var) :
    (NNF.and φ ψ).subformulas = .and φ ψ :: (φ.subformulas ++ ψ.subformulas) := by rw [subformulas]
@[simp] theorem subformulas_next (φ : NNF α Var) :
    (NNF.next φ).subformulas = .next φ :: φ.subformulas := by rw [subformulas]
@[simp] theorem subformulas_var (X : Var) :
    (NNF.var X : NNF α Var).subformulas = [.var X] := by rw [subformulas]
@[simp] theorem subformulas_fp (σ : FixpointOp) (X : Var) (φ : NNF α Var) :
    (NNF.fp σ X φ).subformulas = .fp σ X φ :: φ.subformulas := by rw [subformulas]

end NNF

namespace Formula

theorem toNNF_eq (φ : Formula α Var) : φ.toNNF = φ.toNNFAux true := by rw [toNNF]
@[simp] theorem toNNFAux_bot (pol : Bool) :
    (Formula.bot : Formula α Var).toNNFAux pol = if pol then .bot else .top := by rw [toNNFAux]
@[simp] theorem toNNFAux_top (pol : Bool) :
    (Formula.top : Formula α Var).toNNFAux pol = if pol then .top else .bot := by rw [toNNFAux]
@[simp] theorem toNNFAux_atom (pol : Bool) (a : α) :
    (Formula.atom a : Formula α Var).toNNFAux pol = if pol then .atom a else .natom a := by
  rw [toNNFAux]
@[simp] theorem toNNFAux_or (pol : Bool) (φ ψ : Formula α Var) :
    (Formula.or φ ψ).toNNFAux pol =
      if pol then .or (φ.toNNFAux true) (ψ.toNNFAux true)
      else .and (φ.toNNFAux false) (ψ.toNNFAux false) := by rw [toNNFAux]
@[simp] theorem toNNFAux_and (pol : Bool) (φ ψ : Formula α Var) :
    (Formula.and φ ψ).toNNFAux pol =
      if pol then .and (φ.toNNFAux true) (ψ.toNNFAux true)
      else .or (φ.toNNFAux false) (ψ.toNNFAux false) := by rw [toNNFAux]
@[simp] theorem toNNFAux_neg (pol : Bool) (φ : Formula α Var) :
    (Formula.neg φ).toNNFAux pol = φ.toNNFAux (!pol) := by rw [toNNFAux]
@[simp] theorem toNNFAux_next (pol : Bool) (φ : Formula α Var) :
    (Formula.next φ).toNNFAux pol = .next (φ.toNNFAux pol) := by rw [toNNFAux]
@[simp] theorem toNNFAux_var (pol : Bool) (X : Var) :
    (Formula.var X : Formula α Var).toNNFAux pol = .var X := by rw [toNNFAux]
@[simp] theorem toNNFAux_fp (pol : Bool) (σ : FixpointOp) (X : Var) (φ : Formula α Var) :
    (Formula.fp σ X φ).toNNFAux pol =
      .fp (if pol then σ else σ.dual) X (φ.toNNFAux pol) := by rw [toNNFAux]

end Formula

end Papers.arxiv_2607_08181

