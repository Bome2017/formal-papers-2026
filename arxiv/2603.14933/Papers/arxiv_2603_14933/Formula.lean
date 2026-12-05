module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Enqvist-Pyk, "From Herbrand
   schemes to functional interpretation", arXiv:2603.14933, https://arxiv.org/abs/2603.14933.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_14933.SubstInd

/-!
# First-Order and Extended `L⁺`-Formulas

This module defines the formulas of Section 3 of Sebastian Enqvist-Pyk,
*From Herbrand schemes to functional interpretation* (`arXiv:2603.14933`, `main.tex:540, 680`):

- `Formula L Γ`: extended formulas over `L⁺`-terms of type `ι` in typing context `Γ`, where the
  existential quantifier `Formula.ex` binds a typed de Bruijn variable of type `ι`.
- `FOFormula L n`: pure first-order `L`-formulas over Mathlib's `FirstOrder.Language.Term` with
  `n` bound quantifier variables (`Fin n`) and free individual variables in `ℕ`, together with the
  canonical embedding `FOFormula.toFormula` into `Formula L`.
- Renaming, simultaneous substitution (`subst`, `subst0`), individual-variable substitution
  (`substInd`), free individual variables, quantifier-free predicates, and conversion to `QfProp`.
-/

public section

namespace Papers.arxiv_2603_14933

universe u v

variable {L : FirstOrder.Language.{u, v}}

/-! ### Extended `L⁺`-Formulas (`Formula L Γ`) -/

/-- Extended first-order formulas over `L⁺`-terms of type `ι` in `λ`-context `Γ` (`main.tex:680`).
Existential quantifiers bind a de Bruijn variable of type `ι` at the head of `Γ`. -/
inductive Formula (L : FirstOrder.Language.{u, v}) : List Ty → Type (max u v) where
  /-- Atomic relational formula `R(t₁, ..., tₙ)`. -/
  | rel : ∀ {Γ n}, L.Relations n → (Fin n → Term L Γ .iota) → Formula L Γ
  /-- Disjunction `A ∨ B`. -/
  | or : ∀ {Γ}, Formula L Γ → Formula L Γ → Formula L Γ
  /-- Negation `¬ A`. -/
  | not : ∀ {Γ}, Formula L Γ → Formula L Γ
  /-- Existential quantification `∃ x A`. -/
  | ex : ∀ {Γ}, Formula L (.iota :: Γ) → Formula L Γ

/-- Free individual variables (`fvar`) occurring in a `Formula L Γ`. -/
@[expose]
def Formula.freeIndVars {Γ : List Ty} : Formula L Γ → Finset ℕ
  | .rel _ ts => Finset.univ.biUnion (fun i ↦ (ts i).freeIndVars)
  | .or A B => A.freeIndVars ∪ B.freeIndVars
  | .not A => A.freeIndVars
  | .ex A => A.freeIndVars

/-- Predicate stating that an extended formula is quantifier-free. -/
@[expose]
def Formula.IsQuantifierFree {Γ : List Ty} : Formula L Γ → Prop
  | .rel _ _ => True
  | .or A B => A.IsQuantifierFree ∧ B.IsQuantifierFree
  | .not A => A.IsQuantifierFree
  | .ex _ => False

/-- Embed a quantifier-free `Formula L Γ` directly as a `QfProp L Γ`. -/
@[expose]
def Formula.toQfProp {Γ : List Ty} : (A : Formula L Γ) → A.IsQuantifierFree → QfProp L Γ
  | .rel r ts, _ => .rel r ts
  | .or A B, h => .or (A.toQfProp h.1) (B.toQfProp h.2)
  | .not A, h => .not (A.toQfProp h)
  | .ex _, h => False.elim h

/-- Rename `λ`/quantifier de Bruijn variables in a formula along `ρ`. -/
@[expose]
def Formula.ren {Γ Δ : List Ty} (ρ : ∀ {U}, Var Γ U → Var Δ U) : Formula L Γ → Formula L Δ
  | .rel r ts => .rel r (fun i ↦ (ts i).ren ρ)
  | .or A B => .or (A.ren ρ) (B.ren ρ)
  | .not A => .not (A.ren ρ)
  | .ex A => .ex (A.ren (liftRen ρ))

/-- Simultaneously substitute de Bruijn variables in a formula along `σ`. -/
@[expose]
def Formula.subst {Γ Δ : List Ty} (σ : ∀ {U}, Var Γ U → Term L Δ U) : Formula L Γ → Formula L Δ
  | .rel r ts => .rel r (fun i ↦ (ts i).subst σ)
  | .or A B => .or (A.subst σ) (B.subst σ)
  | .not A => .not (A.subst σ)
  | .ex A => .ex (A.subst (liftSubst σ))

/-- Instantiate the outermost bound quantifier variable of `A : Formula L (.iota :: Γ)` with
`t : Term L Γ .iota` (`A[t/x]`). -/
@[expose]
def Formula.subst0 {Γ : List Ty} (A : Formula L (.iota :: Γ)) (t : Term L Γ .iota) : Formula L Γ :=
  A.subst (subst0Env t)

/-- Substitute `t : Term L Γ .iota` for the free individual variable `α : ℕ` in `A : Formula L Γ`.
-/
@[expose]
def Formula.substInd {Γ : List Ty} : Formula L Γ → Term L Γ .iota → ℕ → Formula L Γ
  | .rel r ts, t, α => .rel r (fun i ↦ (ts i).substInd t α)
  | .or A B, t, α => .or (A.substInd t α) (B.substInd t α)
  | .not A, t, α => .not (A.substInd t α)
  | .ex A, t, α => .ex (A.substInd t.weaken α)

/-- Simultaneous substitution preserves `IsQuantifierFree`. -/
theorem Formula.isQuantifierFree_subst {Γ Δ : List Ty}
    (σ : ∀ {U}, Var Γ U → Term L Δ U) {A : Formula L Γ} (h : A.IsQuantifierFree) :
    (A.subst σ).IsQuantifierFree := by
  induction A generalizing Δ with
  | rel _ _ => trivial
  | or A B ihA ihB => exact ⟨ihA σ h.1, ihB σ h.2⟩
  | not A ih => exact ih σ h
  | ex _ => exact False.elim h

/-- `subst0` preserves `IsQuantifierFree`. -/
theorem Formula.isQuantifierFree_subst0 {Γ : List Ty}
    {A : Formula L (.iota :: Γ)} (h : A.IsQuantifierFree) (t : Term L Γ .iota) :
    (A.subst0 t).IsQuantifierFree :=
  Formula.isQuantifierFree_subst (subst0Env t) h

/-- `subst` commutes with `toQfProp` on quantifier-free formulas. -/
theorem Formula.toQfProp_subst {Γ Δ : List Ty}
    (σ : ∀ {U}, Var Γ U → Term L Δ U) {A : Formula L Γ} (h : A.IsQuantifierFree) :
    (A.subst σ).toQfProp (Formula.isQuantifierFree_subst σ h) = (A.toQfProp h).subst σ := by
  induction A generalizing Δ with
  | rel _ _ => rfl
  | or A B ihA ihB =>
    simp [Formula.subst, Formula.toQfProp, QfProp.subst, ihA σ h.1, ihB σ h.2]
  | not A ih => simp [Formula.subst, Formula.toQfProp, QfProp.subst, ih σ h]
  | ex _ => exact False.elim h

/-- `subst0` commutes with `toQfProp` on quantifier-free formulas. -/
theorem Formula.toQfProp_subst0 {Γ : List Ty}
    {A : Formula L (.iota :: Γ)} (h : A.IsQuantifierFree) (t : Term L Γ .iota) :
    (A.subst0 t).toQfProp (Formula.isQuantifierFree_subst0 h t) = (A.toQfProp h).subst0 t :=
  Formula.toQfProp_subst (subst0Env t) h

/-- Pointwise equal substitutions act identically on formulas. -/
theorem Formula.subst_congr {Γ Δ : List Ty} {σ₁ σ₂ : ∀ {U}, Var Γ U → Term L Δ U}
    (h : ∀ {U} (x : Var Γ U), σ₁ x = σ₂ x) (A : Formula L Γ) :
    A.subst σ₁ = A.subst σ₂ := by
  induction A generalizing Δ with
  | rel r ts =>
    simp only [Formula.subst]; congr 1; funext i; exact Term.subst_congr h (ts i)
  | or A B ihA ihB => simp [Formula.subst, ihA h, ihB h]
  | not A ih => simp [Formula.subst, ih h]
  | ex A ih =>
    simp only [Formula.subst]; congr 1
    exact ih (fun x ↦ by cases x with | vz => rfl | vs y => simp [h])

/-- The identity substitution acts trivially on formulas. -/
@[simp]
theorem Formula.subst_bvar {Γ : List Ty} (A : Formula L Γ) :
    A.subst (fun x ↦ .bvar x) = A := by
  induction A with
  | rel r ts =>
    simp only [Formula.subst]; congr 1; funext i; exact Term.subst_bvar (ts i)
  | or A B ihA ihB => simp [Formula.subst, ihA, ihB]
  | not A ih => simp [Formula.subst, ih]
  | ex A ih =>
    simp only [Formula.subst]; congr 1
    rw [Formula.subst_congr (fun x ↦ liftSubst_bvar x), ih]

/-- Composition of simultaneous substitutions on formulas. -/
theorem Formula.subst_subst {Γ₁ Γ₂ Γ₃ : List Ty}
    (σ₁ : ∀ {U}, Var Γ₁ U → Term L Γ₂ U) (σ₂ : ∀ {U}, Var Γ₂ U → Term L Γ₃ U)
    (A : Formula L Γ₁) :
    (A.subst σ₁).subst σ₂ = A.subst (fun x ↦ (σ₁ x).subst σ₂) := by
  induction A generalizing Γ₂ Γ₃ with
  | rel r ts =>
    simp only [Formula.subst]; congr 1; funext i; exact Term.subst_subst σ₁ σ₂ (ts i)
  | or A B ihA ihB => simp [Formula.subst, ihA σ₁ σ₂, ihB σ₁ σ₂]
  | not A ih => simp [Formula.subst, ih σ₁ σ₂]
  | ex A ih =>
    simp only [Formula.subst]; congr 1
    rw [ih (liftSubst σ₁) (liftSubst σ₂)]
    refine Formula.subst_congr (fun x ↦ ?_) A
    cases x with
    | vz => rfl
    | vs y => simp only [liftSubst_vs, Term.subst_liftSubst_weaken]

/-- Substituting for a variable that does not occur free in a formula is a no-op. -/
theorem Formula.substInd_not_mem {Γ : List Ty} (A : Formula L Γ)
    (t : Term L Γ .iota) (α : ℕ) (h : α ∉ A.freeIndVars) :
    A.substInd t α = A := by
  induction A with
  | rel r ts =>
    simp only [Formula.freeIndVars, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at h
    simp only [Formula.substInd]; congr 1; funext i; exact Term.substInd_not_mem (ts i) t α (h i)
  | or A B ihA ihB =>
    simp only [Formula.freeIndVars, Finset.mem_union, not_or] at h
    simp [Formula.substInd, ihA t h.1, ihB t h.2]
  | not A ih => simp [Formula.substInd, ih t h]
  | ex A ih => simp [Formula.substInd, ih t.weaken h]

/-- Upper bound on the free individual variables of `A.substInd t α`. -/
theorem Formula.freeIndVars_substInd_subset {Γ : List Ty} (A : Formula L Γ)
    (t : Term L Γ .iota) (α : ℕ) :
    (A.substInd t α).freeIndVars ⊆ (A.freeIndVars.erase α) ∪ t.freeIndVars := by
  induction A with
  | rel r ts =>
    intro x hx
    simp only [Formula.substInd, Formula.freeIndVars, Finset.mem_biUnion, Finset.mem_univ,
      true_and] at hx
    obtain ⟨i, hi⟩ := hx
    rcases Finset.mem_union.mp (Term.freeIndVars_substInd_subset (ts i) t α hi) with h1 | h2
    · rw [Finset.mem_erase] at h1
      exact Finset.mem_union_left _
        (Finset.mem_erase.mpr ⟨h1.1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h1.2⟩⟩)
    · exact Finset.mem_union_right _ h2
  | or A B ihA ihB =>
    intro x hx
    simp only [Formula.substInd, Formula.freeIndVars, Finset.mem_union] at hx ⊢
    rcases hx with h1 | h2
    · rcases Finset.mem_union.mp (ihA t h1) with ha | hb
      · left; simp only [Finset.mem_erase, Finset.mem_union] at ha ⊢; exact ⟨ha.1, Or.inl ha.2⟩
      · exact Or.inr hb
    · rcases Finset.mem_union.mp (ihB t h2) with ha | hb
      · left; simp only [Finset.mem_erase, Finset.mem_union] at ha ⊢; exact ⟨ha.1, Or.inr ha.2⟩
      · exact Or.inr hb
  | not A ih => exact ih t
  | ex A ih =>
    simpa [Formula.substInd, Formula.freeIndVars] using ih t.weaken

/-- `substInd` distributes over `subst0` on formulas. -/
theorem Formula.substInd_subst0 {Γ : List Ty} (A : Formula L (.iota :: Γ))
    (s t : Term L Γ .iota) (α : ℕ) :
    (A.subst0 s).substInd t α = (A.substInd t.weaken α).subst0 (s.substInd t α) := by
  have hgen : ∀ {Δ₁ Δ₂ : List Ty} (σ : ∀ {U}, Var Δ₁ U → Term L Δ₂ U)
      (B : Formula L Δ₁) (t₀ : Term L Δ₁ .iota) (t₁ : Term L Δ₂ .iota),
      t₀.subst (fun x ↦ (σ x).substInd t₁ α) = t₁ →
      (B.subst σ).substInd t₁ α = (B.substInd t₀ α).subst (fun x ↦ (σ x).substInd t₁ α) := by
    intro Δ₁ Δ₂ σ B
    induction B generalizing Δ₂ with
    | rel r ts =>
      intro t₀ t₁ ht
      simp only [Formula.subst, Formula.substInd]
      congr 1; funext i; exact Term.substInd_subst σ (ts i) t₀ t₁ α ht
    | or B₁ B₂ ih₁ ih₂ =>
      intro t₀ t₁ ht
      simp [Formula.subst, Formula.substInd, ih₁ σ t₀ t₁ ht, ih₂ σ t₀ t₁ ht]
    | not B ih =>
      intro t₀ t₁ ht
      simp [Formula.subst, Formula.substInd, ih σ t₀ t₁ ht]
    | ex B ih =>
      intro t₀ t₁ ht
      simp only [Formula.subst, Formula.substInd]
      congr 1
      have hlift : ∀ {W} (x : Var (.iota :: _) W),
          (liftSubst σ x).substInd (t₁.weaken (W := .iota)) α =
            liftSubst (fun y ↦ (σ y).substInd t₁ α) x := by
        intro W x
        cases x with
        | vz => rfl
        | vs y =>
          rw [liftSubst_vs, liftSubst_vs]
          exact (Term.ren_substInd (fun z ↦ .vs z) (σ y) t₁ α).symm
      have ht' : (t₀.weaken (W := .iota)).subst
          (fun x ↦ (liftSubst σ x).substInd t₁.weaken α) = t₁.weaken := by
        rw [Term.subst_congr hlift, Term.subst_weaken]
        simp only [liftSubst_vs]
        rw [← Term.weaken_subst, ht]
      rw [ih (liftSubst σ) (t₀.weaken (W := .iota)) (t₁.weaken (W := .iota)) ht']
      exact Formula.subst_congr hlift (B.substInd t₀.weaken α)
  have ht : t.weaken.subst (fun x ↦ (subst0Env s x).substInd t α) = t := by
    rw [Term.subst_weaken]
    simp only [subst0Env_vs, Term.substInd, Term.subst_bvar]
  rw [Formula.subst0, hgen (subst0Env s) A t.weaken t ht, Formula.subst0]
  refine Formula.subst_congr (fun x ↦ ?_) _
  cases x <;> rfl

/-- Substituting for a fresh eigenvariable `α ∉ A.freeIndVars` inside `A[α/x]` recovers `A[t/x]`.
-/
theorem Formula.substInd_subst0_fvar {Γ : List Ty} (A : Formula L (.iota :: Γ))
    (t : Term L Γ .iota) (α : ℕ) (hα : α ∉ A.freeIndVars) :
    (A.subst0 (.fvar α)).substInd t α = A.subst0 t := by
  rw [Formula.substInd_subst0, Formula.substInd_not_mem A t.weaken α hα]
  simp [Term.substInd]

/-- Substituting `t` for `β ≠ α` in `A[α/x]` yields `(A[t/β])[α/x]`. -/
theorem Formula.substInd_subst0_fvar_ne {Γ : List Ty} (A : Formula L (.iota :: Γ))
    (t : Term L Γ .iota) (α β : ℕ) (hne : α ≠ β) :
    (A.subst0 (.fvar α)).substInd t β = (A.substInd t.weaken β).subst0 (.fvar α) := by
  rw [Formula.substInd_subst0]
  simp [Term.substInd, hne]

/-- Free individual variables of `A.subst0 t` are bounded by `A.freeIndVars ∪ t.freeIndVars`. -/
theorem Formula.freeIndVars_subst0_subset {Γ : List Ty} (A : Formula L (.iota :: Γ))
    (t : Term L Γ .iota) :
    (A.subst0 t).freeIndVars ⊆ A.freeIndVars ∪ t.freeIndVars := by
  have hgen : ∀ {Δ₁ Δ₂ : List Ty} (σ : ∀ {U}, Var Δ₁ U → Term L Δ₂ U) {S : Finset ℕ}
      (hσ : ∀ {U} (x : Var Δ₁ U), (σ x).freeIndVars ⊆ S) (B : Formula L Δ₁),
      (B.subst σ).freeIndVars ⊆ B.freeIndVars ∪ S := by
    intro Δ₁ Δ₂ σ S hσ B
    induction B generalizing Δ₂ with
    | rel _ ts =>
      intro x hx
      simp only [Formula.subst, Formula.freeIndVars, Finset.mem_biUnion, Finset.mem_univ,
        true_and] at hx
      obtain ⟨i, hi⟩ := hx
      rcases Finset.mem_union.mp (Term.freeIndVars_subst_subset σ hσ (ts i) hi) with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h1⟩)
      · exact Finset.mem_union_right _ h2
    | or B₁ B₂ ih₁ ih₂ =>
      intro x hx
      simp only [Formula.subst, Formula.freeIndVars, Finset.mem_union] at hx ⊢
      rcases hx with h1 | h2
      · rcases Finset.mem_union.mp (ih₁ σ hσ h1) with ha | hb
        · exact Or.inl (Or.inl ha)
        · exact Or.inr hb
      · rcases Finset.mem_union.mp (ih₂ σ hσ h2) with ha | hb
        · exact Or.inl (Or.inr ha)
        · exact Or.inr hb
    | not B ih => exact ih σ hσ
    | ex B ih =>
      refine ih (liftSubst σ) (fun x ↦ ?_)
      cases x with
      | vz => simp [Term.freeIndVars]
      | vs y => simpa using hσ y
  refine hgen (subst0Env t) (fun x ↦ ?_) A
  cases x with
  | vz => exact Finset.Subset.refl _
  | vs _ => simp [Term.freeIndVars]

/-- Substituting a variable for itself is the identity on formulas. -/
@[simp]
theorem Formula.substInd_fvar_self {Γ : List Ty} (A : Formula L Γ) (α : ℕ) :
    A.substInd (.fvar α) α = A := by
  induction A with
  | rel r ts =>
    simp only [Formula.substInd]; congr 1; funext i; exact Term.substInd_fvar_self (ts i) α
  | or A B ihA ihB => simp [Formula.substInd, ihA, ihB]
  | not A ih => simp [Formula.substInd, ih]
  | ex A ih => simpa [Formula.substInd] using ih

/-! ### Pure First-Order `L`-Formulas (`FOFormula L n`) -/

/-- Pure first-order `L`-formulas with free individual variables in `ℕ` and `n` bound quantifier
variables indexed by `Fin n` (`0` = innermost quantifier), built directly on Mathlib's
`FirstOrder.Language.Term` (`main.tex:540`). -/
inductive FOFormula (L : FirstOrder.Language.{u, v}) : ℕ → Type (max u v) where
  /-- Atomic relational formula `R(t₁, ..., tₘ)` over `L`-terms. -/
  | rel : ∀ {n m}, L.Relations m → (Fin m → L.Term (ℕ ⊕ Fin n)) → FOFormula L n
  /-- Disjunction `A ∨ B`. -/
  | or : ∀ {n}, FOFormula L n → FOFormula L n → FOFormula L n
  /-- Negation `¬ A`. -/
  | not : ∀ {n}, FOFormula L n → FOFormula L n
  /-- Existential quantification `∃ x A`. -/
  | ex : ∀ {n}, FOFormula L (n + 1) → FOFormula L n

/-- Free individual variables (`Sum.inl α`) occurring in a pure first-order formula. -/
@[expose]
def FOFormula.freeVars {n : ℕ} : FOFormula L n → Finset ℕ
  | .rel _ ts => Finset.univ.biUnion (fun i ↦ (ts i).varFinsetLeft)
  | .or A B => A.freeVars ∪ B.freeVars
  | .not A => A.freeVars
  | .ex A => A.freeVars

/-- A first-order formula with `0` bound variables is closed (a sentence) if it has no free
individual variables. -/
@[expose]
def FOFormula.IsClosed (A : FOFormula L 0) : Prop :=
  A.freeVars = ∅

/-- Predicate stating that a pure first-order formula is quantifier-free. -/
@[expose]
def FOFormula.IsQuantifierFree {n : ℕ} : FOFormula L n → Prop
  | .rel _ _ => True
  | .or A B => A.IsQuantifierFree ∧ B.IsQuantifierFree
  | .not A => A.IsQuantifierFree
  | .ex _ => False

/-- Simultaneous substitution of `Fin n` bound variables in `L.Term (ℕ ⊕ Fin n)` by `L`-terms in
`L.Term (ℕ ⊕ Fin m)`. -/
@[expose]
def foLiftSubst {n m : ℕ} (σ : Fin n → L.Term (ℕ ⊕ Fin m)) :
    Fin (n + 1) → L.Term (ℕ ⊕ Fin (m + 1)) :=
  Fin.cases (.var (Sum.inr 0)) (fun i ↦ (σ i).relabel (Sum.map id Fin.succ))

/-- Apply a bound-variable substitution `σ : Fin n → L.Term (ℕ ⊕ Fin m)` to an `FOFormula L n`. -/
@[expose]
def FOFormula.substBound {n m : ℕ} (σ : Fin n → L.Term (ℕ ⊕ Fin m)) :
    FOFormula L n → FOFormula L m
  | .rel r ts => .rel r (fun i ↦ (ts i).subst (Sum.elim (fun α ↦ .var (Sum.inl α)) σ))
  | .or A B => .or (A.substBound σ) (B.substBound σ)
  | .not A => .not (A.substBound σ)
  | .ex A => .ex (A.substBound (foLiftSubst σ))

/-- Instantiate the single bound variable of `A : FOFormula L 1` with `t : L.Term ℕ` (`A[t/x]`).
-/
@[expose]
def FOFormula.subst0 (A : FOFormula L 1) (t : L.Term ℕ) : FOFormula L 0 :=
  A.substBound (fun _ ↦ t.relabel Sum.inl)

/-- Instantiate the single bound variable of `A : FOFormula L 1` with a closed `L`-term
`t : L.Term Empty`. -/
@[expose]
def FOFormula.substClosed (A : FOFormula L 1) (t : L.Term Empty) : FOFormula L 0 :=
  A.subst0 (t.relabel Empty.elim)

/-- Map `Fin n` into a typed de Bruijn index of type `ι` in `List.replicate n .iota`. -/
@[expose]
def varOfFin : ∀ {n : ℕ}, Fin n → Var (List.replicate n .iota) .iota
  | 0, i => Fin.elim0 i
  | _ + 1, i => Fin.cases .vz (fun j ↦ .vs (varOfFin j)) i

/-- Embed a first-order term in `L.Term (ℕ ⊕ Fin n)` into `Term L (List.replicate n .iota) .iota`.
-/
@[expose]
def foTermToTerm {n : ℕ} : L.Term (ℕ ⊕ Fin n) → Term L (List.replicate n .iota) .iota
  | .var (Sum.inl α) => .fvar α
  | .var (Sum.inr i) => .bvar (varOfFin i)
  | .func f ts => .func f (fun i ↦ foTermToTerm (ts i))

/-- Canonical embedding of pure first-order formulas `FOFormula L n` into extended `L⁺`-formulas
`Formula L (List.replicate n .iota)`. -/
@[expose]
def FOFormula.toFormula {n : ℕ} : FOFormula L n → Formula L (List.replicate n .iota)
  | .rel r ts => .rel r (fun i ↦ foTermToTerm (ts i))
  | .or A B => .or A.toFormula B.toFormula
  | .not A => .not A.toFormula
  | .ex A => .ex A.toFormula

private theorem freeIndVars_foTermToTerm {n : ℕ} (t : L.Term (ℕ ⊕ Fin n)) :
    (foTermToTerm t).freeIndVars = t.varFinsetLeft := by
  induction t with
  | var x => cases x <;> rfl
  | func f ts ih =>
    simp only [foTermToTerm, Term.freeIndVars, FirstOrder.Language.Term.varFinsetLeft]
    congr 1; funext i; exact ih i

/-- Embedding a pure first-order formula preserves its free individual variables. -/
@[simp]
theorem FOFormula.freeIndVars_toFormula {n : ℕ} (A : FOFormula L n) :
    A.toFormula.freeIndVars = A.freeVars := by
  induction A with
  | rel _ ts =>
    simp only [FOFormula.toFormula, Formula.freeIndVars, FOFormula.freeVars]
    congr 1; funext i; exact freeIndVars_foTermToTerm (ts i)
  | or A B ihA ihB => simp [FOFormula.toFormula, Formula.freeIndVars, FOFormula.freeVars, ihA, ihB]
  | not A ih => simp [FOFormula.toFormula, Formula.freeIndVars, FOFormula.freeVars, ih]
  | ex A ih => simp [FOFormula.toFormula, Formula.freeIndVars, FOFormula.freeVars, ih]

/-- Embedding a pure first-order formula preserves quantifier-freeness. -/
theorem FOFormula.isQuantifierFree_toFormula {n : ℕ} {A : FOFormula L n}
    (h : A.IsQuantifierFree) : A.toFormula.IsQuantifierFree := by
  induction A with
  | rel _ _ => trivial
  | or A B ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | not A ih => exact ih h
  | ex _ => exact False.elim h

private theorem foTermToTerm_relabel_succ {n : ℕ} (t : L.Term (ℕ ⊕ Fin n)) :
    foTermToTerm (t.relabel (Sum.map id Fin.succ)) = (foTermToTerm t).weaken := by
  induction t with
  | var x =>
    cases x with
    | inl α => rfl
    | inr i =>
      simp [foTermToTerm, varOfFin]
  | func f ts ih =>
    simp only [FirstOrder.Language.Term.relabel, foTermToTerm, Term.weaken_func]
    congr 1; funext i; exact ih i

private theorem foTermToTerm_relabel_inl (t : L.Term ℕ) :
    foTermToTerm (n := 0) (t.relabel Sum.inl) = Term.ofFOTerm t := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    simp only [FirstOrder.Language.Term.relabel, foTermToTerm, Term.ofFOTerm_func]
    congr 1; funext i; exact ih i

private theorem ofFOTerm_relabel_elim (t : L.Term Empty) {Γ : List Ty} :
    Term.ofFOTerm (Γ := Γ) (t.relabel Empty.elim) = Term.ofClosedFOTerm t := by
  induction t with
  | var e => exact Empty.elim e
  | func f ts ih =>
    simp only [FirstOrder.Language.Term.relabel, Term.ofFOTerm_func, Term.ofClosedFOTerm_func]
    congr 1; funext i; exact ih i

private def varOfFin_subst {n m : ℕ} (σ : Fin n → L.Term (ℕ ⊕ Fin m)) :
    ∀ {U : Ty}, Var (List.replicate n .iota) U → Term L (List.replicate m .iota) U := by
  induction n with
  | zero => intro U x; exact x.elim0
  | succ n ih =>
    intro U x
    cases x with
    | vz => exact foTermToTerm (σ 0)
    | vs y => exact ih (fun i ↦ σ i.succ) y

private theorem varOfFin_subst_apply {n m : ℕ} (σ : Fin n → L.Term (ℕ ⊕ Fin m)) (i : Fin n) :
    varOfFin_subst σ (varOfFin i) = foTermToTerm (σ i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j; exact ih (fun k ↦ σ k.succ) j

private theorem varOfFin_subst_lift {n m : ℕ} (σ : Fin n → L.Term (ℕ ⊕ Fin m))
    {U : Ty} (x : Var (List.replicate (n + 1) .iota) U) :
    varOfFin_subst (foLiftSubst σ) x = liftSubst (varOfFin_subst σ) x := by
  cases x with
  | vz => rfl
  | vs y =>
    have aux : ∀ {k : ℕ} (τ : Fin k → L.Term (ℕ ⊕ Fin m)) {U : Ty}
        (z : Var (List.replicate k .iota) U),
        varOfFin_subst (fun i ↦ (τ i).relabel (Sum.map id Fin.succ)) z =
          (varOfFin_subst τ z).weaken := by
      intro k
      induction k with
      | zero => intro τ U z; exact z.elim0
      | succ k ihk =>
        intro τ U z
        cases z with
        | vz => exact foTermToTerm_relabel_succ (τ 0)
        | vs z' => exact ihk (fun i ↦ τ i.succ) z'
    exact aux σ y

private theorem foTermToTerm_subst {n m : ℕ} (σ : Fin n → L.Term (ℕ ⊕ Fin m))
    (t : L.Term (ℕ ⊕ Fin n)) :
    foTermToTerm (t.subst (Sum.elim (fun α ↦ .var (Sum.inl α)) σ)) =
      (foTermToTerm t).subst (varOfFin_subst σ) := by
  induction t with
  | var x =>
    cases x with
    | inl α => rfl
    | inr i => exact (varOfFin_subst_apply σ i).symm
  | func f ts ih =>
    simp only [FirstOrder.Language.Term.subst, foTermToTerm, Term.subst]
    congr 1; funext i; exact ih i

/-- Bound-variable substitution on `FOFormula` commutes with embedding into `Formula`. -/
private theorem FOFormula.toFormula_substBound {n m : ℕ} (σ : Fin n → L.Term (ℕ ⊕ Fin m))
    (A : FOFormula L n) :
    (A.substBound σ).toFormula = A.toFormula.subst (varOfFin_subst σ) := by
  induction A generalizing m with
  | rel r ts =>
    simp only [FOFormula.substBound, FOFormula.toFormula, Formula.subst]
    congr 1; funext i; exact foTermToTerm_subst σ (ts i)
  | or A B ihA ihB => simp [FOFormula.substBound, FOFormula.toFormula, Formula.subst, ihA σ, ihB σ]
  | not A ih => simp [FOFormula.substBound, FOFormula.toFormula, Formula.subst, ih σ]
  | ex A ih =>
    simp only [FOFormula.substBound, FOFormula.toFormula, Formula.subst]
    congr 1
    rw [ih (foLiftSubst σ)]
    exact Formula.subst_congr (fun x ↦ varOfFin_subst_lift σ x) A.toFormula

/-- Instantiating `A : FOFormula L 1` with `t : L.Term ℕ` commutes with embedding into `Formula`.
-/
theorem FOFormula.toFormula_subst0 (A : FOFormula L 1) (t : L.Term ℕ) :
    (A.subst0 t).toFormula = A.toFormula.subst0 (Term.ofFOTerm t) := by
  rw [FOFormula.subst0, FOFormula.toFormula_substBound, Formula.subst0]
  refine Formula.subst_congr (fun x ↦ ?_) A.toFormula
  cases x with
  | vz => exact foTermToTerm_relabel_inl t
  | vs y => exact y.elim0

/-- Instantiating `A : FOFormula L 1` with a closed term `t : L.Term Empty` commutes with
embedding into `Formula`. -/
theorem FOFormula.toFormula_substClosed (A : FOFormula L 1) (t : L.Term Empty) :
    (A.substClosed t).toFormula = A.toFormula.subst0 (Term.ofClosedFOTerm t) := by
  rw [FOFormula.substClosed, FOFormula.toFormula_subst0, ofFOTerm_relabel_elim]

/-- Bound-variable substitution preserves `FOFormula.IsQuantifierFree`. -/
theorem FOFormula.isQuantifierFree_substBound {n m : ℕ} (σ : Fin n → L.Term (ℕ ⊕ Fin m))
    {A : FOFormula L n} (h : A.IsQuantifierFree) :
    (A.substBound σ).IsQuantifierFree := by
  induction A generalizing m with
  | rel _ _ => trivial
  | or A B ihA ihB => exact ⟨ihA σ h.1, ihB σ h.2⟩
  | not A ih => exact ih σ h
  | ex _ => exact False.elim h

/-- Instantiating `A : FOFormula L 1` preserves quantifier-freeness. -/
theorem FOFormula.isQuantifierFree_subst0 {A : FOFormula L 1} (h : A.IsQuantifierFree)
    (t : L.Term ℕ) : (A.subst0 t).IsQuantifierFree :=
  FOFormula.isQuantifierFree_substBound _ h

/-- Instantiating `A : FOFormula L 1` with a closed term preserves quantifier-freeness. -/
theorem FOFormula.isQuantifierFree_substClosed {A : FOFormula L 1} (h : A.IsQuantifierFree)
    (t : L.Term Empty) : (A.substClosed t).IsQuantifierFree :=
  FOFormula.isQuantifierFree_subst0 h _

/-- Quantifier-free pure first-order formula directly converted to `QfProp L []`. -/
@[expose]
def FOFormula.toQfProp (A : FOFormula L 0) (h : A.IsQuantifierFree) : QfProp L [] :=
  A.toFormula.toQfProp (FOFormula.isQuantifierFree_toFormula h)

/-! ### Semantic API Lemmas -/

/-- Free individual variables of a relational `Formula`. -/
@[simp]
theorem Formula.freeIndVars_rel {Γ : List Ty} {n : ℕ}
    (r : L.Relations n) (ts : Fin n → Term L Γ .iota) :
    (Formula.rel r ts).freeIndVars = Finset.univ.biUnion (fun i ↦ (ts i).freeIndVars) := rfl

/-- Free individual variables of a disjunction `Formula`. -/
@[simp]
theorem Formula.freeIndVars_or {Γ : List Ty} (A B : Formula L Γ) :
    (Formula.or A B).freeIndVars = A.freeIndVars ∪ B.freeIndVars := rfl

/-- Free individual variables of a negated `Formula`. -/
@[simp]
theorem Formula.freeIndVars_not {Γ : List Ty} (A : Formula L Γ) :
    (Formula.not A).freeIndVars = A.freeIndVars := rfl

/-- Free individual variables of an existential `Formula`. -/
@[simp]
theorem Formula.freeIndVars_ex {Γ : List Ty} (A : Formula L (.iota :: Γ)) :
    (Formula.ex A).freeIndVars = A.freeIndVars := rfl

/-- A relational `Formula` is quantifier-free. -/
@[simp]
theorem Formula.isQuantifierFree_rel {Γ : List Ty} {n : ℕ}
    (r : L.Relations n) (ts : Fin n → Term L Γ .iota) :
    (Formula.rel r ts).IsQuantifierFree := trivial

/-- A disjunction `Formula` is quantifier-free iff both disjuncts are. -/
theorem Formula.isQuantifierFree_or {Γ : List Ty} (A B : Formula L Γ) :
    (Formula.or A B).IsQuantifierFree ↔ A.IsQuantifierFree ∧ B.IsQuantifierFree := Iff.rfl

/-- A negated `Formula` is quantifier-free iff its body is. -/
@[simp]
theorem Formula.isQuantifierFree_not {Γ : List Ty} (A : Formula L Γ) :
    (Formula.not A).IsQuantifierFree ↔ A.IsQuantifierFree := Iff.rfl

/-- An existential `Formula` is never quantifier-free. -/
@[simp]
theorem Formula.not_isQuantifierFree_ex {Γ : List Ty} (A : Formula L (.iota :: Γ)) :
    ¬ (Formula.ex A).IsQuantifierFree := id

/-- Conversion of a relational `Formula` to `QfProp`. -/
@[simp]
theorem Formula.toQfProp_rel {Γ : List Ty} {n : ℕ}
    (r : L.Relations n) (ts : Fin n → Term L Γ .iota) (h : (Formula.rel r ts).IsQuantifierFree) :
    (Formula.rel r ts).toQfProp h = .rel r ts := rfl

/-- Conversion of a disjunction `Formula` to `QfProp`. -/
@[simp]
theorem Formula.toQfProp_or {Γ : List Ty} {A B : Formula L Γ}
    (h : (Formula.or A B).IsQuantifierFree) :
    (Formula.or A B).toQfProp h = .or (A.toQfProp h.1) (B.toQfProp h.2) := rfl

/-- Conversion of a negated `Formula` to `QfProp`. -/
@[simp]
theorem Formula.toQfProp_not {Γ : List Ty} {A : Formula L Γ}
    (h : (Formula.not A).IsQuantifierFree) :
    (Formula.not A).toQfProp h = .not (A.toQfProp h) := rfl

/-- Simultaneous substitution on a relational `Formula`. -/
@[simp]
theorem Formula.subst_rel {Γ Δ : List Ty} (σ : ∀ {U}, Var Γ U → Term L Δ U) {n : ℕ}
    (r : L.Relations n) (ts : Fin n → Term L Γ .iota) :
    (Formula.rel r ts).subst σ = .rel r (fun i ↦ (ts i).subst σ) := rfl

/-- Simultaneous substitution on a disjunction `Formula`. -/
@[simp]
theorem Formula.subst_or {Γ Δ : List Ty} (σ : ∀ {U}, Var Γ U → Term L Δ U)
    (A B : Formula L Γ) :
    (Formula.or A B).subst σ = .or (A.subst σ) (B.subst σ) := rfl

/-- Simultaneous substitution on a negated `Formula`. -/
@[simp]
theorem Formula.subst_not {Γ Δ : List Ty} (σ : ∀ {U}, Var Γ U → Term L Δ U)
    (A : Formula L Γ) :
    (Formula.not A).subst σ = .not (A.subst σ) := rfl

/-- Simultaneous substitution on an existential `Formula`. -/
@[simp]
theorem Formula.subst_ex {Γ Δ : List Ty} (σ : ∀ {U}, Var Γ U → Term L Δ U)
    (A : Formula L (.iota :: Γ)) :
    (Formula.ex A).subst σ = .ex (A.subst (liftSubst σ)) := rfl

/-- Single-variable `subst0` on a relational `Formula`. -/
@[simp]
theorem Formula.subst0_rel {Γ : List Ty} {n : ℕ}
    (r : L.Relations n) (ts : Fin n → Term L (.iota :: Γ) .iota) (t : Term L Γ .iota) :
    (Formula.rel r ts).subst0 t = .rel r (fun i ↦ (ts i).subst0 t) := rfl

/-- Single-variable `subst0` on a disjunction `Formula`. -/
@[simp]
theorem Formula.subst0_or {Γ : List Ty} (A B : Formula L (.iota :: Γ)) (t : Term L Γ .iota) :
    (Formula.or A B).subst0 t = .or (A.subst0 t) (B.subst0 t) := rfl

/-- Single-variable `subst0` on a negated `Formula`. -/
@[simp]
theorem Formula.subst0_not {Γ : List Ty} (A : Formula L (.iota :: Γ)) (t : Term L Γ .iota) :
    (Formula.not A).subst0 t = .not (A.subst0 t) := rfl

/-- Single-variable `subst0` on an existential `Formula`. -/
@[simp]
theorem Formula.subst0_ex {Γ : List Ty} (A : Formula L (.iota :: .iota :: Γ)) (t : Term L Γ .iota) :
    (Formula.ex A).subst0 t = .ex (A.subst (liftSubst (subst0Env t))) := rfl

/-- Individual-variable substitution on a relational `Formula`. -/
@[simp]
theorem Formula.substInd_rel {Γ : List Ty} {n : ℕ}
    (r : L.Relations n) (ts : Fin n → Term L Γ .iota) (t : Term L Γ .iota) (α : ℕ) :
    (Formula.rel r ts).substInd t α = .rel r (fun i ↦ (ts i).substInd t α) := rfl

/-- Individual-variable substitution on a disjunction `Formula`. -/
@[simp]
theorem Formula.substInd_or {Γ : List Ty} (A B : Formula L Γ) (t : Term L Γ .iota) (α : ℕ) :
    (Formula.or A B).substInd t α = .or (A.substInd t α) (B.substInd t α) := rfl

/-- Individual-variable substitution on a negated `Formula`. -/
@[simp]
theorem Formula.substInd_not {Γ : List Ty} (A : Formula L Γ) (t : Term L Γ .iota) (α : ℕ) :
    (Formula.not A).substInd t α = .not (A.substInd t α) := rfl

/-- Individual-variable substitution on an existential `Formula`. -/
@[simp]
theorem Formula.substInd_ex {Γ : List Ty} (A : Formula L (.iota :: Γ))
    (t : Term L Γ .iota) (α : ℕ) :
    (Formula.ex A).substInd t α = .ex (A.substInd t.weaken α) := rfl

/-- Free individual variables of a relational `FOFormula`. -/
@[simp]
theorem FOFormula.freeVars_rel {n m : ℕ}
    (r : L.Relations m) (ts : Fin m → L.Term (ℕ ⊕ Fin n)) :
    (FOFormula.rel r ts).freeVars = Finset.univ.biUnion (fun i ↦ (ts i).varFinsetLeft) := rfl

/-- Free individual variables of a disjunction `FOFormula`. -/
@[simp]
theorem FOFormula.freeVars_or {n : ℕ} (A B : FOFormula L n) :
    (FOFormula.or A B).freeVars = A.freeVars ∪ B.freeVars := rfl

/-- Free individual variables of a negated `FOFormula`. -/
@[simp]
theorem FOFormula.freeVars_not {n : ℕ} (A : FOFormula L n) :
    (FOFormula.not A).freeVars = A.freeVars := rfl

/-- Free individual variables of an existential `FOFormula`. -/
@[simp]
theorem FOFormula.freeVars_ex {n : ℕ} (A : FOFormula L (n + 1)) :
    (FOFormula.ex A).freeVars = A.freeVars := rfl

/-- Characterization of closed pure first-order sentences by empty free variable set. -/
theorem FOFormula.isClosed_iff {A : FOFormula L 0} :
    A.IsClosed ↔ A.freeVars = ∅ := Iff.rfl

/-- Bound-variable substitution on a relational `FOFormula`. -/
@[simp]
theorem FOFormula.substBound_rel {n m k : ℕ} (σ : Fin n → L.Term (ℕ ⊕ Fin m))
    (r : L.Relations k) (ts : Fin k → L.Term (ℕ ⊕ Fin n)) :
    (FOFormula.rel r ts).substBound σ =
      .rel r (fun i ↦ (ts i).subst (Sum.elim (fun α ↦ .var (Sum.inl α)) σ)) := rfl

/-- Bound-variable substitution on a disjunction `FOFormula`. -/
@[simp]
theorem FOFormula.substBound_or {n m : ℕ} (σ : Fin n → L.Term (ℕ ⊕ Fin m))
    (A B : FOFormula L n) :
    (FOFormula.or A B).substBound σ = .or (A.substBound σ) (B.substBound σ) := rfl

/-- Bound-variable substitution on a negated `FOFormula`. -/
@[simp]
theorem FOFormula.substBound_not {n m : ℕ} (σ : Fin n → L.Term (ℕ ⊕ Fin m))
    (A : FOFormula L n) :
    (FOFormula.not A).substBound σ = .not (A.substBound σ) := rfl

/-- Bound-variable substitution on an existential `FOFormula`. -/
@[simp]
theorem FOFormula.substBound_ex {n m : ℕ} (σ : Fin n → L.Term (ℕ ⊕ Fin m))
    (A : FOFormula L (n + 1)) :
    (FOFormula.ex A).substBound σ = .ex (A.substBound (foLiftSubst σ)) := rfl

/-- Single-variable `FOFormula.subst0` on a relational formula. -/
@[simp]
theorem FOFormula.subst0_rel {k : ℕ}
    (r : L.Relations k) (ts : Fin k → L.Term (ℕ ⊕ Fin 1)) (t : L.Term ℕ) :
    (FOFormula.rel r ts).subst0 t =
      .rel r (fun i ↦ (ts i).subst (Sum.elim (fun α ↦ .var (Sum.inl α))
        (fun _ ↦ t.relabel Sum.inl))) := rfl

/-- Single-variable `FOFormula.subst0` on a disjunction. -/
@[simp]
theorem FOFormula.subst0_or (A B : FOFormula L 1) (t : L.Term ℕ) :
    (FOFormula.or A B).subst0 t = .or (A.subst0 t) (B.subst0 t) := rfl

/-- Single-variable `FOFormula.subst0` on a negation. -/
@[simp]
theorem FOFormula.subst0_not (A : FOFormula L 1) (t : L.Term ℕ) :
    (FOFormula.not A).subst0 t = .not (A.subst0 t) := rfl

/-- Single-variable `FOFormula.subst0` on an existential formula. -/
@[simp]
theorem FOFormula.subst0_ex (A : FOFormula L 2) (t : L.Term ℕ) :
    (FOFormula.ex A).subst0 t =
      .ex (A.substBound (foLiftSubst (fun _ ↦ t.relabel Sum.inl))) := rfl

/-- Embedding of a relational `FOFormula` into `Formula`. -/
@[simp]
theorem FOFormula.toFormula_rel {n m : ℕ}
    (r : L.Relations m) (ts : Fin m → L.Term (ℕ ⊕ Fin n)) :
    (FOFormula.rel r ts).toFormula = .rel r (fun i ↦ foTermToTerm (ts i)) := rfl

/-- Embedding of a disjunction `FOFormula` into `Formula`. -/
@[simp]
theorem FOFormula.toFormula_or {n : ℕ} (A B : FOFormula L n) :
    (FOFormula.or A B).toFormula = .or A.toFormula B.toFormula := rfl

/-- Embedding of a negated `FOFormula` into `Formula`. -/
@[simp]
theorem FOFormula.toFormula_not {n : ℕ} (A : FOFormula L n) :
    (FOFormula.not A).toFormula = .not A.toFormula := rfl

/-- Embedding of an existential `FOFormula` into `Formula`. -/
@[simp]
theorem FOFormula.toFormula_ex {n : ℕ} (A : FOFormula L (n + 1)) :
    (FOFormula.ex A).toFormula = .ex A.toFormula := rfl

end Papers.arxiv_2603_14933
