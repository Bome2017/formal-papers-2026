module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe de Groote, Vincent Tourneur, "A
   Typing System for the Linear Lambda-Calculus in de Bruijn Notation", arXiv:2607.20181,
   https://arxiv.org/abs/2607.20181, DOI: https://doi.org/10.4204/EPTCS.449.5. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Batteries.Data.List.Basic
public import Mathlib.Order.Defs.PartialOrder
public import Papers.arxiv_2607_20181.Syntax
import Mathlib.Data.List.Forall2
import Mathlib.Data.Set.Disjoint
import Mathlib.Data.Set.Insert

/-!
# Fragmentary Typing Environments and the FLL Typing System

This module formalizes under standard Lean axioms quasi-types, fragmentary typing environments,
their partial addition, partial subtraction, and flat partial order, together with the intermediate
typing system `⊢_fll` for quasi-linear $\lambda$-terms in de Bruijn notation.

## Main declarations

* `Papers.arxiv_2607_20181.QTy`, `Papers.arxiv_2607_20181.FEnv`, and
  `Papers.arxiv_2607_20181.envToFEnv`: quasi-types `ty ∪ {⊥}`, fragmentary environments, and
  coercion from simple typing environments.
* `Papers.arxiv_2607_20181.qtyAdd`, `Papers.arxiv_2607_20181.qtySub`, and
  `Papers.arxiv_2607_20181.QTyLE`: partial addition, partial subtraction, and flat partial order
  on quasi-types, together with their algebraic identities.
* `Papers.arxiv_2607_20181.fenvAdd`, `Papers.arxiv_2607_20181.fenvSub`,
  `Papers.arxiv_2607_20181.FEnvLE`, `Papers.arxiv_2607_20181.FEnvDisjoint`,
  `Papers.arxiv_2607_20181.minEnv`, and `Papers.arxiv_2607_20181.IsMinEnv`: componentwise
  addition, subtraction, flat partial order, disjointness `Γ ⋈ Δ`, and minimal environments `⊥⊥`
  on fragmentary environments, together with their algebraic identities.
* `Papers.arxiv_2607_20181.FLLTyping`: typing system `⊢_fll Γ ↣ t : α` with fragmentary
  environments and explicit environment splitting at applications.
* `Papers.arxiv_2607_20181.FLLTyping.occ_cases`,
  `Papers.arxiv_2607_20181.exists_fllTyping_of_stTyping`, and
  `Papers.arxiv_2607_20181.isQuasiLinear_and_exists_stTyping_of_fllTyping`: occurrence discipline
  and equivalence between `FLLTyping` and quasi-linear `STTyping`.
* `Papers.arxiv_2607_20181.compCombinator`,
  `Papers.arxiv_2607_20181.isLinear_compCombinator`, and
  `Papers.arxiv_2607_20181.fllTyping_compCombinator`: worked composition-combinator example.

## Source correspondence

Formalizes Section 3 of `LSFA9.tex`:
* Worked example: `compCombinator`,
  `isLinear_compCombinator`, `not_isLinear_var_one`, `not_isLinear_app_var_two_zero`,
  `fllTyping_compCombinator_body`, and `fllTyping_compCombinator`.
* Definitions 7–8: `QTy`, `FEnv`, and `envToFEnv`.
* Definitions 9–11: `qtyAdd`, `qtySub`, and `QTyLE`.
* Definitions 12–14, disjointness `⋈`, and minimal environments `⊥⊥`: `fenvAdd`, `fenvSub`,
  `FEnvLE`, `FEnvDisjoint`, `minEnv`, and `IsMinEnv`.
* Figure 3: `FLLTyping`.
* Lemma 1: `FLLTyping.occ_cases`, `FLLTyping.occ_eq_one_of_envGet_ty`, and
  `FLLTyping.occ_eq_zero_of_envGet_bot`.
* Proposition 1: `exists_fllTyping_of_stTyping`.
* Proposition 2: `isQuasiLinear_and_exists_stTyping_of_fllTyping`.
* Lemma 2: `qtyAdd_qtySub_eq_qtySub_qtySub`,
  `qtyAdd_qtySub_eq_of_qtySub_qtySub`, `qtyAdd_qtySub`, and `qtySub_qtySub_self`.
* Lemma 3: `fenvAdd_fenvSub_eq_fenvSub_fenvSub`,
  `fenvAdd_fenvSub_eq_of_fenvSub_fenvSub`, `fenvAdd_fenvSub`, and `fenvSub_fenvSub_self`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_20181

/-! ### Quasi-types and fragmentary environments -/

/-- Quasi-types over atomic types `A`, adjoining a placeholder `bot` (`⊥`) to `Ty A`. -/
inductive QTy (A : Type*) : Type _
  /-- The discarded-resource placeholder `⊥`. -/
  | bot : QTy A
  /-- A simple type `α : Ty A` regarded as a quasi-type. -/
  | ty (α : Ty A) : QTy A
  deriving DecidableEq, Repr

instance instInhabitedQTy (A : Type*) : Inhabited (QTy A) := ⟨.bot⟩

instance instNontrivialQTy {A : Type*} [Nonempty A] : Nontrivial (QTy A) :=
  let ⟨a⟩ := ‹Nonempty A›; ⟨⟨.bot, .ty (.atom a), by simp⟩⟩

/-- Fragmentary typing environments over atomic types `A`, represented as lists of quasi-types. -/
abbrev FEnv (A : Type*) : Type _ := List (QTy A)

/-- Canonical embedding of a simple typing environment `Γ : Env A` into `FEnv A`. -/
def envToFEnv {A : Type*} (Γ : Env A) : FEnv A := Γ.map QTy.ty

instance instCoeEnvFEnv (A : Type*) : Coe (Env A) (FEnv A) := ⟨envToFEnv⟩

lemma envToFEnv_def {A : Type*} (Γ : Env A) : envToFEnv Γ = Γ.map QTy.ty := rfl
@[simp] lemma envToFEnv_nil {A : Type*} : envToFEnv ([] : Env A) = [] := rfl
@[simp] lemma envToFEnv_cons {A : Type*} (α : Ty A) (Γ : Env A) :
    envToFEnv (α :: Γ) = .ty α :: envToFEnv Γ := rfl
@[simp] lemma envToFEnv_append {A : Type*} (Γ Δ : Env A) :
    envToFEnv (Γ ++ Δ) = envToFEnv Γ ++ envToFEnv Δ := List.map_append
@[simp] lemma length_envToFEnv {A : Type*} (Γ : Env A) :
    (envToFEnv Γ).length = Γ.length := List.length_map _
@[simp] lemma envGet_envToFEnv {A : Type*} (Γ : Env A) (i : ℕ) :
    envGet (envToFEnv Γ) i = (envGet Γ i).map QTy.ty := envGet_map QTy.ty Γ i

lemma envToFEnv_injective {A : Type*} : Function.Injective (@envToFEnv A) := by
  intro Γ Δ h
  induction Γ generalizing Δ with
  | nil => cases Δ <;> simp [envToFEnv] at h ⊢
  | cons α Γ ih =>
    cases Δ with
    | nil => simp [envToFEnv] at h
    | cons β Δ =>
      simp only [envToFEnv_cons, List.cons.injEq, QTy.ty.injEq] at h
      exact congrArg₂ List.cons h.1 (ih h.2)

/-! ### Partial addition, partial subtraction, and flat order on quasi-types -/

/-- Partial addition of quasi-types: `⊥ + ω = ω`, `ω + ⊥ = ω`, and `ty α + ty β` is undefined. -/
def qtyAdd {A : Type*} : QTy A → QTy A → Option (QTy A)
  | .bot, ω => some ω
  | ω, .bot => some ω
  | .ty _, .ty _ => none

/-- Partial subtraction of quasi-types: `ω - ⊥ = ω` and `ω - ω = ⊥`, undefined otherwise. -/
noncomputable def qtySub {A : Type*} : QTy A → QTy A → Option (QTy A)
  | ω, .bot => some ω
  | .bot, .ty _ => none
  | .ty α, .ty β => by classical exact if α = β then some .bot else none

/-- Flat partial order `ψ ⊑ ω` on quasi-types: `ψ = ⊥` or `ψ = ω`. -/
def QTyLE {A : Type*} (ψ ω : QTy A) : Prop := ψ = .bot ∨ ψ = ω

lemma qtyLE_def {A : Type*} (ψ ω : QTy A) : QTyLE ψ ω ↔ ψ = .bot ∨ ψ = ω := Iff.rfl
@[simp] lemma bot_qtyLE {A : Type*} (ω : QTy A) : QTyLE .bot ω := Or.inl rfl
@[simp] lemma qtyLE_refl {A : Type*} (ω : QTy A) : QTyLE ω ω := Or.inr rfl

lemma qtyLE_trans {A : Type*} {φ ψ ω : QTy A} (h₁ : QTyLE φ ψ) (h₂ : QTyLE ψ ω) : QTyLE φ ω := by
  rcases h₁ with rfl | rfl; exacts [bot_qtyLE ω, h₂]

lemma qtyLE_antisymm {A : Type*} {ψ ω : QTy A} (h₁ : QTyLE ψ ω) (h₂ : QTyLE ω ψ) : ψ = ω := by
  rcases h₁ with rfl | rfl
  · rcases h₂ with h | h <;> exact h.symm
  · rfl

instance instPartialOrderQTy (A : Type*) : PartialOrder (QTy A) where
  le := QTyLE
  le_refl := qtyLE_refl
  le_trans _ _ _ := qtyLE_trans
  le_antisymm _ _ := qtyLE_antisymm

@[simp] lemma ty_qtyLE_iff {A : Type*} {α : Ty A} {ω : QTy A} :
    QTyLE (.ty α) ω ↔ ω = .ty α := by simp [QTyLE, eq_comm]
@[simp] lemma qtyLE_bot_iff {A : Type*} {ψ : QTy A} :
    QTyLE ψ .bot ↔ ψ = .bot := by simp [QTyLE]

@[simp] lemma qtyAdd_bot_left {A : Type*} (ω : QTy A) : qtyAdd .bot ω = some ω := rfl
@[simp] lemma qtyAdd_bot_right {A : Type*} (ω : QTy A) : qtyAdd ω .bot = some ω := by
  cases ω <;> rfl
@[simp] lemma qtyAdd_ty_ty {A : Type*} (α β : Ty A) : qtyAdd (.ty α) (.ty β) = none := rfl

lemma qtyAdd_comm {A : Type*} (ψ ω : QTy A) : qtyAdd ψ ω = qtyAdd ω ψ := by
  cases ψ <;> cases ω <;> rfl

lemma qtyAdd_eq_some_iff {A : Type*} {ψ ω χ : QTy A} :
    qtyAdd ψ ω = some χ ↔ (ψ = .bot ∧ ω = χ) ∨ (ω = .bot ∧ ψ = χ) := by
  cases ψ <;> cases ω <;> simp [qtyAdd, eq_comm]

lemma qtyLE_left_of_qtyAdd_eq_some {A : Type*} {ψ ω χ : QTy A} (h : qtyAdd ψ ω = some χ) :
    QTyLE ψ χ := by rcases qtyAdd_eq_some_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

lemma qtyLE_right_of_qtyAdd_eq_some {A : Type*} {ψ ω χ : QTy A} (h : qtyAdd ψ ω = some χ) :
    QTyLE ω χ := qtyLE_left_of_qtyAdd_eq_some ((qtyAdd_comm ω ψ).trans h)

@[simp] lemma qtySub_bot_right {A : Type*} (ω : QTy A) : qtySub ω .bot = some ω := rfl
@[simp] lemma qtySub_bot_ty {A : Type*} (β : Ty A) : qtySub .bot (.ty β) = none := rfl

lemma qtySub_ty_ty {A : Type*} (α β : Ty A) :
    qtySub (.ty α) (.ty β) = (by classical exact if α = β then some .bot else none) := rfl

@[simp] lemma qtySub_self {A : Type*} (ω : QTy A) : qtySub ω ω = some .bot := by
  cases ω with | bot => rfl | ty _ => classical simp [qtySub]

lemma qtySub_ty_ty_of_ne {A : Type*} {α β : Ty A} (h : α ≠ β) :
    qtySub (.ty α) (.ty β) = none := by classical simp [qtySub, h]

lemma qtySub_eq_some_iff {A : Type*} {ψ ω χ : QTy A} :
    qtySub ψ ω = some χ ↔ (ω = .bot ∧ χ = ψ) ∨ (ψ = ω ∧ χ = .bot) := by
  cases ψ with
  | bot => cases ω <;> simp [qtySub, eq_comm]
  | ty α =>
    cases ω with
    | bot => simp [qtySub, eq_comm]
    | ty β => classical by_cases h : α = β <;> simp [qtySub, h, eq_comm]

lemma qtySub_isSome_iff {A : Type*} (ω ψ : QTy A) : (qtySub ω ψ).isSome ↔ QTyLE ψ ω := by
  rw [Option.isSome_iff_exists]
  exact ⟨fun ⟨_, h⟩ ↦ by rcases qtySub_eq_some_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp,
    by rintro (rfl | rfl); exacts [⟨ω, qtySub_bot_right ω⟩, ⟨.bot, qtySub_self ψ⟩]⟩

/-- Quasi-type identity `φ + (ψ - ω) = ψ - (ω - φ)` when the subtractions are defined. -/
theorem qtyAdd_qtySub_eq_qtySub_qtySub {A : Type*} {φ ψ ω x y : QTy A}
    (h₁ : qtySub ψ ω = some x) (h₂ : qtySub ω φ = some y) : qtyAdd φ x = qtySub ψ y := by
  rcases qtySub_eq_some_iff.mp h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [h₁]
  · rcases qtySub_eq_some_iff.mp h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- Explicit 4-witness equality form of `φ + (ψ - ω) = ψ - (ω - φ)` on quasi-types. -/
theorem qtyAdd_qtySub_eq_of_qtySub_qtySub {A : Type*} {φ ψ ω x y lhs rhs : QTy A}
    (h₁ : qtySub ψ ω = some x) (h₂ : qtyAdd φ x = some lhs)
    (h₃ : qtySub ω φ = some y) (h₄ : qtySub ψ y = some rhs) : lhs = rhs :=
  Option.some.inj (h₂.symm.trans ((qtyAdd_qtySub_eq_qtySub_qtySub h₁ h₃).trans h₄))

/-- Quasi-type identity `φ + (ψ - φ) = ψ` when `ψ - φ` is defined. -/
theorem qtyAdd_qtySub {A : Type*} {φ ψ x : QTy A} (h : qtySub ψ φ = some x) :
    qtyAdd φ x = some ψ := by
  rcases qtySub_eq_some_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- Explicit 2-witness equality form of `φ + (ψ - φ) = ψ` on quasi-types. -/
theorem qtyAdd_qtySub_eq {A : Type*} {φ ψ x res : QTy A}
    (h₁ : qtySub ψ φ = some x) (h₂ : qtyAdd φ x = some res) : res = ψ :=
  Option.some.inj (h₂.symm.trans (qtyAdd_qtySub h₁))

/-- Quasi-type identity `φ - (φ - ψ) = ψ` when `φ - ψ` is defined. -/
theorem qtySub_qtySub_self {A : Type*} {φ ψ x : QTy A} (h : qtySub φ ψ = some x) :
    qtySub φ x = some ψ := by
  rcases qtySub_eq_some_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- Explicit 2-witness equality form of `φ - (φ - ψ) = ψ` on quasi-types. -/
theorem qtySub_qtySub_self_eq {A : Type*} {φ ψ x res : QTy A}
    (h₁ : qtySub φ ψ = some x) (h₂ : qtySub φ x = some res) : res = ψ :=
  Option.some.inj (h₂.symm.trans (qtySub_qtySub_self h₁))

/-! ### Componentwise operations, order, disjointness, and minimal environments -/

/-- Componentwise partial addition `Γ + Δ` of fragmentary environments of equal length. -/
def fenvAdd {A : Type*} : FEnv A → FEnv A → Option (FEnv A)
  | [], [] => some []
  | ψ :: Γ, ω :: Δ => (qtyAdd ψ ω).bind fun χ ↦ (fenvAdd Γ Δ).map (χ :: ·)
  | [], _ :: _ => none
  | _ :: _, [] => none

/-- Componentwise partial subtraction `Γ - Δ` of fragmentary environments of equal length. -/
noncomputable def fenvSub {A : Type*} : FEnv A → FEnv A → Option (FEnv A)
  | [], [] => some []
  | ψ :: Γ, ω :: Δ => (qtySub ψ ω).bind fun χ ↦ (fenvSub Γ Δ).map (χ :: ·)
  | [], _ :: _ => none
  | _ :: _, [] => none

/-- Componentwise flat partial order `Γ ⊑ Δ` on fragmentary environments. -/
def FEnvLE {A : Type*} (Γ Δ : FEnv A) : Prop :=
  Γ.length = Δ.length ∧
    ∀ i < Γ.length, ∃ ψ ω, envGet Γ i = some ψ ∧ envGet Δ i = some ω ∧ QTyLE ψ ω

/-- Disjointness `Γ ⋈ Δ` of fragmentary environments: `Γ + Δ` is defined. -/
def FEnvDisjoint {A : Type*} (Γ Δ : FEnv A) : Prop := (fenvAdd Γ Δ).isSome

/-- The minimal fragmentary environment `⊥, ..., ⊥` (`⊥⊥`) of length `n`. -/
def minEnv {A : Type*} (n : ℕ) : FEnv A := List.replicate n .bot

/-- Minimal fragmentary environments (`⊥⊥`), whose every component is `⊥`. -/
def IsMinEnv {A : Type*} (Γ : FEnv A) : Prop := ∀ ω ∈ Γ, ω = .bot

private lemma envGet_cons_eq_of_lt {α : Type*} (x : α) {Γ : List α} {i : ℕ} (hi : i < Γ.length) :
    envGet (x :: Γ) i = envGet Γ i := envGet_append_right (Γ₁ := [x]) hi

private lemma envGet_cons_length {α : Type*} (x : α) (Γ : List α) :
    envGet (x :: Γ) Γ.length = some x := by
  simpa using envGet_append_left (Γ₁ := [x]) (Γ₂ := Γ) (le_refl Γ.length)

private lemma envGet_cons_of_length_eq {α : Type*} (x : α) {Γ : List α} {n : ℕ}
    (hn : Γ.length = n) : envGet (x :: Γ) n = some x := hn ▸ envGet_cons_length x Γ

private def fenvZipWith {A : Type*} (op : QTy A → QTy A → Option (QTy A)) :
    FEnv A → FEnv A → Option (FEnv A)
  | [], [] => some []
  | ψ :: Γ, ω :: Δ => (op ψ ω).bind fun χ ↦ (fenvZipWith op Γ Δ).map (χ :: ·)
  | [], _ :: _ => none
  | _ :: _, [] => none

private lemma fenvAdd_eq_fenvZipWith {A : Type*} (Γ Δ : FEnv A) :
    fenvAdd Γ Δ = fenvZipWith qtyAdd Γ Δ := by
  induction Γ generalizing Δ with
  | nil => cases Δ <;> rfl
  | cons _ _ ih => cases Δ with | nil => rfl | cons _ Δ => simp [fenvAdd, fenvZipWith, ih Δ]

private lemma fenvSub_eq_fenvZipWith {A : Type*} (Γ Δ : FEnv A) :
    fenvSub Γ Δ = fenvZipWith qtySub Γ Δ := by
  induction Γ generalizing Δ with
  | nil => cases Δ <;> rfl
  | cons _ _ ih => cases Δ with | nil => rfl | cons _ Δ => simp [fenvSub, fenvZipWith, ih Δ]

private lemma fenvZipWith_cons_cons_iff {A : Type*} {op : QTy A → QTy A → Option (QTy A)}
    {ψ ω : QTy A} {Γ Δ Ξ : FEnv A} :
    fenvZipWith op (ψ :: Γ) (ω :: Δ) = some Ξ ↔
      ∃ χ Θ, op ψ ω = some χ ∧ fenvZipWith op Γ Δ = some Θ ∧ Ξ = χ :: Θ := by
  simp only [fenvZipWith, Option.bind_eq_some_iff, Option.map_eq_some_iff]
  exact ⟨fun ⟨χ, hχ, Θ, hΘ, hΞ⟩ ↦ ⟨χ, Θ, hχ, hΘ, hΞ.symm⟩,
    fun ⟨χ, Θ, hχ, hΘ, hΞ⟩ ↦ ⟨χ, hχ, Θ, hΘ, hΞ.symm⟩⟩

private lemma length_of_fenvZipWith_eq_some {A : Type*} {op : QTy A → QTy A → Option (QTy A)}
    {Γ Δ Θ : FEnv A} (h : fenvZipWith op Γ Δ = some Θ) :
    Γ.length = Δ.length ∧ Θ.length = Γ.length := by
  induction Γ generalizing Δ Θ with
  | nil => cases Δ with | nil => cases h; simp | cons _ _ => cases h
  | cons _ _ ih =>
    cases Δ with
    | nil => cases h
    | cons _ _ =>
      rcases fenvZipWith_cons_cons_iff.mp h with ⟨_, _, _, hΘ', rfl⟩
      rcases ih hΘ' with ⟨h₁, h₂⟩; simp [h₁, h₂]

private lemma fenvZipWith_append_append {A : Type*} {op : QTy A → QTy A → Option (QTy A)}
    {Γ₁ Γ₂ Δ₁ Δ₂ Θ₁ Θ₂ : FEnv A}
    (h₁ : fenvZipWith op Γ₁ Δ₁ = some Θ₁) (h₂ : fenvZipWith op Γ₂ Δ₂ = some Θ₂) :
    fenvZipWith op (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂) = some (Θ₁ ++ Θ₂) := by
  induction Γ₁ generalizing Δ₁ Θ₁ with
  | nil => cases Δ₁ with | nil => cases h₁; simpa using h₂ | cons _ _ => cases h₁
  | cons _ _ ih =>
    cases Δ₁ with
    | nil => cases h₁
    | cons _ _ =>
      rcases fenvZipWith_cons_cons_iff.mp h₁ with ⟨χ, Θ₁', hχ, hΘ₁', rfl⟩
      simp [fenvZipWith, hχ, ih hΘ₁']

private lemma fenvZipWith_append_eq_some_iff {A : Type*} {op : QTy A → QTy A → Option (QTy A)}
    {Γ₁ Γ₂ Δ₁ Δ₂ Ξ : FEnv A} (hlen : Γ₁.length = Δ₁.length) :
    fenvZipWith op (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂) = some Ξ ↔
      ∃ Θ₁ Θ₂, fenvZipWith op Γ₁ Δ₁ = some Θ₁ ∧ fenvZipWith op Γ₂ Δ₂ = some Θ₂ ∧ Ξ = Θ₁ ++ Θ₂ := by
  induction Γ₁ generalizing Δ₁ Ξ with
  | nil => cases Δ₁ with | nil => simp [fenvZipWith] | cons _ _ => simp at hlen
  | cons ψ Γ₁ ih =>
    cases Δ₁ with
    | nil => simp at hlen
    | cons ω Δ₁ =>
      have hlen' : Γ₁.length = Δ₁.length := Nat.succ.inj hlen
      refine ⟨fun h ↦ ?_, fun ⟨Θ₁, Θ₂, hΘ₁, hΘ₂, hΞ⟩ ↦ ?_⟩
      · rw [List.cons_append, List.cons_append, fenvZipWith_cons_cons_iff] at h
        rcases h with ⟨χ, Θ, hχ, hΘ, rfl⟩
        rcases (ih hlen').mp hΘ with ⟨Θ₁, Θ₂, hΘ₁, hΘ₂, rfl⟩
        exact ⟨χ :: Θ₁, Θ₂, fenvZipWith_cons_cons_iff.mpr ⟨χ, Θ₁, hχ, hΘ₁, rfl⟩, hΘ₂, rfl⟩
      · subst hΞ; rcases fenvZipWith_cons_cons_iff.mp hΘ₁ with ⟨χ, Θ₁', hχ, hΘ₁', rfl⟩
        rw [List.cons_append, List.cons_append, fenvZipWith_cons_cons_iff]
        exact ⟨χ, Θ₁' ++ Θ₂, hχ, (ih hlen').mpr ⟨Θ₁', Θ₂, hΘ₁', hΘ₂, rfl⟩, rfl⟩

private lemma fenvZipWith_snoc_snoc {A : Type*} (op : QTy A → QTy A → Option (QTy A))
    (Γ Δ : FEnv A) (ψ ω : QTy A) :
    fenvZipWith op (Γ ++ [ψ]) (Δ ++ [ω]) =
      (fenvZipWith op Γ Δ).bind fun Θ ↦ (op ψ ω).map fun χ ↦ Θ ++ [χ] := by
  by_cases hlen : Γ.length = Δ.length
  · cases hΓΔ : fenvZipWith op Γ Δ with
    | none =>
      simp only [Option.bind_none]; by_contra hsome
      rcases Option.ne_none_iff_exists'.mp hsome with ⟨Ξ, hΞ⟩
      rcases (fenvZipWith_append_eq_some_iff hlen).mp hΞ with ⟨Θ₁, _, hΘ₁, _, _⟩
      simp [hΓΔ] at hΘ₁
    | some Θ =>
      cases hψω : op ψ ω with
      | none =>
        simp only [Option.bind_some, Option.map_none]; by_contra hsome
        rcases Option.ne_none_iff_exists'.mp hsome with ⟨Ξ, hΞ⟩
        rcases (fenvZipWith_append_eq_some_iff hlen).mp hΞ with ⟨_, Θ₂, _, hΘ₂, _⟩
        rcases fenvZipWith_cons_cons_iff.mp hΘ₂ with ⟨χ, _, hχ, _, _⟩
        simp [hψω] at hχ
      | some χ => simpa [hψω] using fenvZipWith_append_append hΓΔ (by simp [fenvZipWith, hψω])
  · have h₁ : fenvZipWith op Γ Δ = none := by
      by_contra hsome; rcases Option.ne_none_iff_exists'.mp hsome with ⟨Θ, hΘ⟩
      exact hlen (length_of_fenvZipWith_eq_some hΘ).1
    have h₂ : fenvZipWith op (Γ ++ [ψ]) (Δ ++ [ω]) = none := by
      by_contra hsome; rcases Option.ne_none_iff_exists'.mp hsome with ⟨Θ, hΘ⟩
      have hlen' := (length_of_fenvZipWith_eq_some hΘ).1
      simp only [List.length_append, List.length_singleton] at hlen'
      exact hlen (Nat.succ.inj hlen')
    simp [h₁, h₂]

private lemma fenvZipWith_eq_some_iff {A : Type*} {op : QTy A → QTy A → Option (QTy A)}
    {Γ Δ Θ : FEnv A} :
    fenvZipWith op Γ Δ = some Θ ↔
      Γ.length = Δ.length ∧ Θ.length = Γ.length ∧
        ∀ i < Γ.length, ∃ ψ ω χ,
          envGet Γ i = some ψ ∧ envGet Δ i = some ω ∧ op ψ ω = some χ ∧ envGet Θ i = some χ := by
  induction Γ generalizing Δ Θ with
  | nil =>
    refine ⟨fun h ↦ ?_, fun ⟨hlen, hlenΘ, _⟩ ↦ ?_⟩
    · cases Δ with | nil => cases h; simp | cons _ _ => cases h
    · cases Δ with
      | nil => cases Θ with | nil => rfl | cons _ _ => simp at hlenΘ
      | cons _ _ => simp at hlen
  | cons ψ₀ Γ ih =>
    refine ⟨fun h ↦ ?_, fun ⟨hlen, hlenΘ, hcomp⟩ ↦ ?_⟩
    · cases Δ with
      | nil => cases h
      | cons ω₀ Δ =>
        rcases fenvZipWith_cons_cons_iff.mp h with ⟨χ₀, Θ', hχ₀, hΘ', rfl⟩
        rcases ih.mp hΘ' with ⟨hlen, hlenΘ', hcomp⟩
        refine ⟨by simp [hlen], by simp [hlenΘ'], fun i hi ↦ ?_⟩
        by_cases hi' : i < Γ.length
        · rcases hcomp i hi' with ⟨ψ, ω, χ, hΓ, hΔ, hop, hΘ⟩
          exact ⟨ψ, ω, χ, (envGet_cons_eq_of_lt ψ₀ hi').trans hΓ,
            (envGet_cons_eq_of_lt ω₀ (hlen ▸ hi')).trans hΔ, hop,
            (envGet_cons_eq_of_lt χ₀ (hlenΘ'.symm ▸ hi')).trans hΘ⟩
        · have hiEq : i = Γ.length := by simp only [List.length_cons] at hi; omega
          subst hiEq
          exact ⟨ψ₀, ω₀, χ₀, envGet_cons_length ψ₀ Γ, envGet_cons_of_length_eq ω₀ hlen.symm,
            hχ₀, envGet_cons_of_length_eq χ₀ hlenΘ'⟩
    · cases Δ with
      | nil => simp at hlen
      | cons ω₀ Δ =>
        cases Θ with
        | nil => simp at hlenΘ
        | cons χ₀ Θ' =>
          have hlen' : Γ.length = Δ.length := Nat.succ.inj hlen
          have hlenΘ' : Θ'.length = Γ.length := Nat.succ.inj hlenΘ
          rcases hcomp Γ.length (by simp) with ⟨ψ, ω, χ, hψ, hω, hop0, hχ⟩
          cases (envGet_cons_length ψ₀ Γ).symm.trans hψ
          cases (envGet_cons_of_length_eq ω₀ hlen'.symm).symm.trans hω
          cases (envGet_cons_of_length_eq χ₀ hlenΘ').symm.trans hχ
          refine fenvZipWith_cons_cons_iff.mpr ⟨χ₀, Θ', hop0, ih.mpr ⟨hlen', hlenΘ', ?_⟩, rfl⟩
          intro i hi
          rcases hcomp i (Nat.lt_succ_of_lt hi) with ⟨ψ', ω', χ', hΓi, hΔi, hopi, hΘi⟩
          exact ⟨ψ', ω', χ', (envGet_cons_eq_of_lt ψ₀ hi).symm.trans hΓi,
            (envGet_cons_eq_of_lt ω₀ (hlen' ▸ hi)).symm.trans hΔi, hopi,
            (envGet_cons_eq_of_lt χ₀ (hlenΘ'.symm ▸ hi)).symm.trans hΘi⟩

@[simp] lemma fenvAdd_nil_nil {A : Type*} : fenvAdd ([] : FEnv A) [] = some [] := rfl
@[simp] lemma fenvAdd_nil_cons {A : Type*} (ω : QTy A) (Δ : FEnv A) :
    fenvAdd ([] : FEnv A) (ω :: Δ) = none := rfl
@[simp] lemma fenvAdd_cons_nil {A : Type*} (ψ : QTy A) (Γ : FEnv A) :
    fenvAdd (ψ :: Γ) ([] : FEnv A) = none := rfl

lemma fenvAdd_cons_cons {A : Type*} (ψ ω : QTy A) (Γ Δ : FEnv A) :
    fenvAdd (ψ :: Γ) (ω :: Δ) = (qtyAdd ψ ω).bind fun χ ↦ (fenvAdd Γ Δ).map (χ :: ·) := rfl

lemma fenvAdd_cons_cons_eq_some_iff {A : Type*} {ψ ω : QTy A} {Γ Δ Ξ : FEnv A} :
    fenvAdd (ψ :: Γ) (ω :: Δ) = some Ξ ↔
      ∃ χ Θ, qtyAdd ψ ω = some χ ∧ fenvAdd Γ Δ = some Θ ∧ Ξ = χ :: Θ := by
  simpa [fenvAdd_eq_fenvZipWith] using fenvZipWith_cons_cons_iff (op := qtyAdd)

lemma length_of_fenvAdd_eq_some {A : Type*} {Γ Δ Θ : FEnv A} (h : fenvAdd Γ Δ = some Θ) :
    Γ.length = Δ.length ∧ Θ.length = Γ.length :=
  length_of_fenvZipWith_eq_some ((fenvAdd_eq_fenvZipWith Γ Δ).symm.trans h)

lemma fenvAdd_append_append {A : Type*} {Γ₁ Γ₂ Δ₁ Δ₂ Θ₁ Θ₂ : FEnv A}
    (h₁ : fenvAdd Γ₁ Δ₁ = some Θ₁) (h₂ : fenvAdd Γ₂ Δ₂ = some Θ₂) :
    fenvAdd (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂) = some (Θ₁ ++ Θ₂) := by
  rw [fenvAdd_eq_fenvZipWith] at h₁ h₂ ⊢; exact fenvZipWith_append_append h₁ h₂

lemma fenvAdd_append_eq_some_iff {A : Type*} {Γ₁ Γ₂ Δ₁ Δ₂ Ξ : FEnv A}
    (hlen : Γ₁.length = Δ₁.length) :
    fenvAdd (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂) = some Ξ ↔
      ∃ Θ₁ Θ₂, fenvAdd Γ₁ Δ₁ = some Θ₁ ∧ fenvAdd Γ₂ Δ₂ = some Θ₂ ∧ Ξ = Θ₁ ++ Θ₂ := by
  simpa only [fenvAdd_eq_fenvZipWith] using fenvZipWith_append_eq_some_iff (op := qtyAdd) hlen

lemma fenvAdd_snoc_snoc {A : Type*} (Γ Δ : FEnv A) (ψ ω : QTy A) :
    fenvAdd (Γ ++ [ψ]) (Δ ++ [ω]) =
      (fenvAdd Γ Δ).bind fun Θ ↦ (qtyAdd ψ ω).map fun χ ↦ Θ ++ [χ] := by
  simpa only [fenvAdd_eq_fenvZipWith] using fenvZipWith_snoc_snoc qtyAdd Γ Δ ψ ω

lemma fenvAdd_comm {A : Type*} (Γ Δ : FEnv A) : fenvAdd Γ Δ = fenvAdd Δ Γ := by
  induction Γ generalizing Δ with
  | nil => cases Δ <;> rfl
  | cons ψ _ ih =>
    cases Δ with | nil => rfl | cons ω Δ => simp [fenvAdd_cons_cons, qtyAdd_comm ψ ω, ih Δ]

/-- Componentwise right-to-left characterization of `fenvAdd`. -/
theorem fenvAdd_eq_some_iff {A : Type*} {Γ Δ Θ : FEnv A} :
    fenvAdd Γ Δ = some Θ ↔
      Γ.length = Δ.length ∧ Θ.length = Γ.length ∧
        ∀ i < Γ.length, ∃ ψ ω χ,
          envGet Γ i = some ψ ∧ envGet Δ i = some ω ∧
            qtyAdd ψ ω = some χ ∧ envGet Θ i = some χ := by
  simpa only [fenvAdd_eq_fenvZipWith] using fenvZipWith_eq_some_iff (op := qtyAdd)

@[simp] lemma fenvSub_nil_nil {A : Type*} : fenvSub ([] : FEnv A) [] = some [] := rfl
@[simp] lemma fenvSub_nil_cons {A : Type*} (ω : QTy A) (Δ : FEnv A) :
    fenvSub ([] : FEnv A) (ω :: Δ) = none := rfl
@[simp] lemma fenvSub_cons_nil {A : Type*} (ψ : QTy A) (Γ : FEnv A) :
    fenvSub (ψ :: Γ) ([] : FEnv A) = none := rfl

lemma fenvSub_cons_cons {A : Type*} (ψ ω : QTy A) (Γ Δ : FEnv A) :
    fenvSub (ψ :: Γ) (ω :: Δ) = (qtySub ψ ω).bind fun χ ↦ (fenvSub Γ Δ).map (χ :: ·) := rfl

lemma fenvSub_cons_cons_eq_some_iff {A : Type*} {ψ ω : QTy A} {Γ Δ Ξ : FEnv A} :
    fenvSub (ψ :: Γ) (ω :: Δ) = some Ξ ↔
      ∃ χ Θ, qtySub ψ ω = some χ ∧ fenvSub Γ Δ = some Θ ∧ Ξ = χ :: Θ := by
  simpa [fenvSub_eq_fenvZipWith] using fenvZipWith_cons_cons_iff (op := qtySub)

lemma length_of_fenvSub_eq_some {A : Type*} {Γ Δ Θ : FEnv A} (h : fenvSub Γ Δ = some Θ) :
    Γ.length = Δ.length ∧ Θ.length = Γ.length :=
  length_of_fenvZipWith_eq_some ((fenvSub_eq_fenvZipWith Γ Δ).symm.trans h)

lemma fenvSub_append_append {A : Type*} {Γ₁ Γ₂ Δ₁ Δ₂ Θ₁ Θ₂ : FEnv A}
    (h₁ : fenvSub Γ₁ Δ₁ = some Θ₁) (h₂ : fenvSub Γ₂ Δ₂ = some Θ₂) :
    fenvSub (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂) = some (Θ₁ ++ Θ₂) := by
  rw [fenvSub_eq_fenvZipWith] at h₁ h₂ ⊢; exact fenvZipWith_append_append h₁ h₂

lemma fenvSub_append_eq_some_iff {A : Type*} {Γ₁ Γ₂ Δ₁ Δ₂ Ξ : FEnv A}
    (hlen : Γ₁.length = Δ₁.length) :
    fenvSub (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂) = some Ξ ↔
      ∃ Θ₁ Θ₂, fenvSub Γ₁ Δ₁ = some Θ₁ ∧ fenvSub Γ₂ Δ₂ = some Θ₂ ∧ Ξ = Θ₁ ++ Θ₂ := by
  simpa only [fenvSub_eq_fenvZipWith] using fenvZipWith_append_eq_some_iff (op := qtySub) hlen

lemma fenvSub_snoc_snoc {A : Type*} (Γ Δ : FEnv A) (ψ ω : QTy A) :
    fenvSub (Γ ++ [ψ]) (Δ ++ [ω]) =
      (fenvSub Γ Δ).bind fun Θ ↦ (qtySub ψ ω).map fun χ ↦ Θ ++ [χ] := by
  simpa only [fenvSub_eq_fenvZipWith] using fenvZipWith_snoc_snoc qtySub Γ Δ ψ ω

/-- Componentwise right-to-left characterization of `fenvSub`. -/
theorem fenvSub_eq_some_iff {A : Type*} {Γ Δ Θ : FEnv A} :
    fenvSub Γ Δ = some Θ ↔
      Γ.length = Δ.length ∧ Θ.length = Γ.length ∧
        ∀ i < Γ.length, ∃ ψ ω χ,
          envGet Γ i = some ψ ∧ envGet Δ i = some ω ∧
            qtySub ψ ω = some χ ∧ envGet Θ i = some χ := by
  simpa only [fenvSub_eq_fenvZipWith] using fenvZipWith_eq_some_iff (op := qtySub)

/-! ### Order, minimal environments, and algebraic identities on fragmentary environments -/

lemma fenvLE_def {A : Type*} (Γ Δ : FEnv A) :
    FEnvLE Γ Δ ↔
      Γ.length = Δ.length ∧
        ∀ i < Γ.length, ∃ ψ ω, envGet Γ i = some ψ ∧ envGet Δ i = some ω ∧ QTyLE ψ ω := Iff.rfl

/-- `FEnvLE Γ Δ` holds if and only if `List.Forall₂ QTyLE Γ Δ` holds left-to-right. -/
theorem fenvLE_iff_forall₂ {A : Type*} {Γ Δ : FEnv A} :
    FEnvLE Γ Δ ↔ List.Forall₂ QTyLE Γ Δ := by
  induction Γ generalizing Δ with
  | nil =>
    refine ⟨?_, fun h ↦ by cases h; simp [FEnvLE]⟩
    rintro ⟨hlen, _⟩; cases Δ with | nil => exact .nil | cons _ _ => simp at hlen
  | cons ψ₀ Γ ih =>
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨hlen, hcomp⟩
      cases Δ with
      | nil => simp at hlen
      | cons ω₀ Δ =>
        have hlen' : Γ.length = Δ.length := Nat.succ.inj hlen
        rcases hcomp Γ.length (by simp) with ⟨ψ, ω, hψ, hω, hle0⟩
        cases (envGet_cons_length ψ₀ Γ).symm.trans hψ
        cases (envGet_cons_of_length_eq ω₀ hlen'.symm).symm.trans hω
        refine .cons hle0 (ih.mp ⟨hlen', fun i hi ↦ ?_⟩)
        rcases hcomp i (Nat.lt_succ_of_lt hi) with ⟨ψ', ω', hΓi, hΔi, hlei⟩
        exact ⟨ψ', ω', (envGet_cons_eq_of_lt ψ₀ hi).symm.trans hΓi,
          (envGet_cons_eq_of_lt ω₀ (hlen' ▸ hi)).symm.trans hΔi, hlei⟩
    · cases h with
      | @cons _ ω₀ _ Δ' hle0 hrest =>
        rcases ih.mpr hrest with ⟨hlen', hcomp⟩
        refine ⟨by simp [hlen'], fun i hi ↦ ?_⟩
        by_cases hi' : i < Γ.length
        · rcases hcomp i hi' with ⟨ψ, ω, hΓi, hΔi, hlei⟩
          exact ⟨ψ, ω, (envGet_cons_eq_of_lt ψ₀ hi').trans hΓi,
            (envGet_cons_eq_of_lt ω₀ (hlen' ▸ hi')).trans hΔi, hlei⟩
        · have hiEq : i = Γ.length := by simp only [List.length_cons] at hi; omega
          subst hiEq
          exact ⟨ψ₀, ω₀, envGet_cons_length ψ₀ Γ, envGet_cons_of_length_eq ω₀ hlen'.symm, hle0⟩

lemma FEnvLE.length_eq {A : Type*} {Γ Δ : FEnv A} (h : FEnvLE Γ Δ) : Γ.length = Δ.length := h.1

lemma FEnvLE.envGet_qtyLE {A : Type*} {Γ Δ : FEnv A} {i : ℕ} {ψ ω : QTy A}
    (h : FEnvLE Γ Δ) (hΓ : envGet Γ i = some ψ) (hΔ : envGet Δ i = some ω) : QTyLE ψ ω := by
  rcases h.2 i (lt_length_of_envGet_eq_some hΓ) with ⟨ψ', ω', hΓ', hΔ', hle⟩
  cases hΓ.symm.trans hΓ'; cases hΔ.symm.trans hΔ'; exact hle

@[simp] lemma fenvLE_refl {A : Type*} (Γ : FEnv A) : FEnvLE Γ Γ := by
  rw [fenvLE_iff_forall₂]
  induction Γ with | nil => exact .nil | cons ω _ ih => exact .cons (qtyLE_refl ω) ih

lemma fenvLE_trans {A : Type*} {Γ Δ Θ : FEnv A} (h₁ : FEnvLE Γ Δ) (h₂ : FEnvLE Δ Θ) :
    FEnvLE Γ Θ := by
  rw [fenvLE_iff_forall₂] at h₁ h₂ ⊢
  induction h₁ generalizing Θ with
  | nil => cases h₂; exact .nil
  | cons hψω _ ih => cases h₂ with | cons hωχ hrest => exact .cons (qtyLE_trans hψω hωχ) (ih hrest)

lemma fenvLE_antisymm {A : Type*} {Γ Δ : FEnv A} (h₁ : FEnvLE Γ Δ) (h₂ : FEnvLE Δ Γ) : Γ = Δ := by
  rw [fenvLE_iff_forall₂] at h₁ h₂
  induction h₁ with
  | nil => rfl
  | cons hψω _ ih =>
    cases h₂ with | cons hωψ hrest => exact congrArg₂ List.cons (qtyLE_antisymm hψω hωψ) (ih hrest)

instance instPartialOrderFEnv (A : Type*) : PartialOrder (FEnv A) where
  le := FEnvLE
  lt Γ Δ := FEnvLE Γ Δ ∧ ¬ FEnvLE Δ Γ
  le_refl := fenvLE_refl
  le_trans _ _ _ := fenvLE_trans
  le_antisymm _ _ := fenvLE_antisymm
  lt_iff_le_not_ge _ _ := Iff.rfl

@[simp] lemma fenvLE_nil_iff {A : Type*} {Γ : FEnv A} : FEnvLE [] Γ ↔ Γ = [] := by
  rw [fenvLE_iff_forall₂, List.forall₂_nil_left_iff]
@[simp] lemma nil_fenvLE_iff {A : Type*} {Γ : FEnv A} : FEnvLE Γ [] ↔ Γ = [] := by
  rw [fenvLE_iff_forall₂, List.forall₂_nil_right_iff]
@[simp] lemma fenvLE_cons_iff {A : Type*} {ψ ω : QTy A} {Γ Δ : FEnv A} :
    FEnvLE (ψ :: Γ) (ω :: Δ) ↔ QTyLE ψ ω ∧ FEnvLE Γ Δ := by simp [fenvLE_iff_forall₂]

lemma fenvLE_append_iff {A : Type*} {Γ₁ Γ₂ Δ₁ Δ₂ : FEnv A} (hlen : Γ₁.length = Δ₁.length) :
    FEnvLE (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂) ↔ FEnvLE Γ₁ Δ₁ ∧ FEnvLE Γ₂ Δ₂ := by
  induction Γ₁ generalizing Δ₁ with
  | nil => cases Δ₁ with | nil => simp | cons _ _ => simp at hlen
  | cons _ _ ih =>
    cases Δ₁ with
    | nil => simp at hlen
    | cons _ _ => simp only [List.cons_append, fenvLE_cons_iff, ih (Nat.succ.inj hlen), and_assoc]

@[simp] lemma fenvLE_snoc_iff {A : Type*} {Γ Δ : FEnv A} {ψ ω : QTy A} :
    FEnvLE (Γ ++ [ψ]) (Δ ++ [ω]) ↔ FEnvLE Γ Δ ∧ QTyLE ψ ω := by
  refine ⟨fun h ↦ ?_, fun ⟨hΓΔ, hψω⟩ ↦ ?_⟩
  · have hlen : Γ.length = Δ.length := by
      have h' := h.length_eq; simp only [List.length_append, List.length_singleton] at h'; omega
    rcases (fenvLE_append_iff hlen).mp h with ⟨hΓΔ, hsingle⟩
    exact ⟨hΓΔ, (fenvLE_cons_iff.mp hsingle).1⟩
  · exact (fenvLE_append_iff hΓΔ.length_eq).mpr ⟨hΓΔ, fenvLE_cons_iff.mpr ⟨hψω, fenvLE_refl []⟩⟩

/-- Splitting a fragmentary environment bounded below by an append `Δ₁ ++ Δ₂`. -/
lemma FEnvLE.split_append_left {A : Type*} {Δ₁ Δ₂ Ξ : FEnv A} (h : FEnvLE (Δ₁ ++ Δ₂) Ξ) :
    ∃ Ξ₁ Ξ₂, Ξ = Ξ₁ ++ Ξ₂ ∧ Ξ₁.length = Δ₁.length ∧ Ξ₂.length = Δ₂.length ∧
      FEnvLE Δ₁ Ξ₁ ∧ FEnvLE Δ₂ Ξ₂ := by
  have hlen : (Δ₁ ++ Δ₂).length = Ξ.length := h.length_eq
  have hlen₁ : (Ξ.take Δ₁.length).length = Δ₁.length :=
    List.length_take_of_le (by rw [← hlen, List.length_append]; omega)
  refine ⟨Ξ.take Δ₁.length, Ξ.drop Δ₁.length, (List.take_append_drop Δ₁.length Ξ).symm,
    hlen₁, by rw [List.length_drop, ← hlen, List.length_append]; omega, ?_⟩
  exact (fenvLE_append_iff hlen₁.symm).mp (by rwa [List.take_append_drop])

/-- Splitting a fragmentary environment bounded above by an append `Γ₁ ++ Γ₂`. -/
lemma FEnvLE.split_append {A : Type*} {Ξ Γ₁ Γ₂ : FEnv A} (h : FEnvLE Ξ (Γ₁ ++ Γ₂)) :
    ∃ Ξ₁ Ξ₂, Ξ = Ξ₁ ++ Ξ₂ ∧ Ξ₁.length = Γ₁.length ∧ Ξ₂.length = Γ₂.length ∧
      FEnvLE Ξ₁ Γ₁ ∧ FEnvLE Ξ₂ Γ₂ := by
  have hlen : Ξ.length = (Γ₁ ++ Γ₂).length := h.length_eq
  have hlen₁ : (Ξ.take Γ₁.length).length = Γ₁.length :=
    List.length_take_of_le (by rw [hlen, List.length_append]; omega)
  refine ⟨Ξ.take Γ₁.length, Ξ.drop Γ₁.length, (List.take_append_drop Γ₁.length Ξ).symm,
    hlen₁, by rw [List.length_drop, hlen, List.length_append]; omega, ?_⟩
  exact (fenvLE_append_iff hlen₁).mp (by rwa [List.take_append_drop])

lemma fenvLE_left_of_fenvAdd_eq_some {A : Type*} {Γ Δ Θ : FEnv A} (h : fenvAdd Γ Δ = some Θ) :
    FEnvLE Γ Θ := by
  rcases fenvAdd_eq_some_iff.mp h with ⟨_, hlenΘ, hcomp⟩
  refine ⟨hlenΘ.symm, fun i hi ↦ ?_⟩
  rcases hcomp i hi with ⟨ψ, _, χ, hΓ, _, hadd, hΘ⟩
  exact ⟨ψ, χ, hΓ, hΘ, qtyLE_left_of_qtyAdd_eq_some hadd⟩

lemma fenvLE_right_of_fenvAdd_eq_some {A : Type*} {Γ Δ Θ : FEnv A} (h : fenvAdd Γ Δ = some Θ) :
    FEnvLE Δ Θ := fenvLE_left_of_fenvAdd_eq_some ((fenvAdd_comm Δ Γ).trans h)

/-- `fenvSub Δ Γ` is defined if and only if `Γ ⊑ Δ`. -/
theorem fenvSub_isSome_iff {A : Type*} (Δ Γ : FEnv A) : (fenvSub Δ Γ).isSome ↔ FEnvLE Γ Δ := by
  rw [fenvLE_iff_forall₂]
  induction Δ generalizing Γ with
  | nil => cases Γ <;> simp
  | cons ω Δ ih =>
    cases Γ with
    | nil => simp
    | cons ψ Γ =>
      rw [fenvSub_cons_cons, List.forall₂_cons]
      simp only [Option.isSome_bind, Option.isSome_map]
      refine ⟨fun h ↦ ?_, fun ⟨hle, hrest⟩ ↦ ?_⟩
      · cases hsub : qtySub ω ψ with
        | none => simp [hsub] at h
        | some χ =>
          exact ⟨(qtySub_isSome_iff ω ψ).mp (by simp [hsub]), (ih Γ).mp (by simpa [hsub] using h)⟩
      · rcases Option.isSome_iff_exists.mp ((qtySub_isSome_iff ω ψ).mpr hle) with ⟨χ, hsub⟩
        simp [hsub, (ih Γ).mpr hrest]

lemma fenvDisjoint_def {A : Type*} (Γ Δ : FEnv A) :
    FEnvDisjoint Γ Δ ↔ (fenvAdd Γ Δ).isSome := Iff.rfl

lemma fenvDisjoint_comm {A : Type*} {Γ Δ : FEnv A} : FEnvDisjoint Γ Δ ↔ FEnvDisjoint Δ Γ := by
  simp [FEnvDisjoint, fenvAdd_comm Γ Δ]

lemma minEnv_def {A : Type*} (n : ℕ) : minEnv (A := A) n = List.replicate n .bot := rfl
@[simp] lemma minEnv_zero {A : Type*} : minEnv (A := A) 0 = [] := rfl
@[simp] lemma minEnv_succ {A : Type*} (n : ℕ) : minEnv (A := A) (n + 1) = .bot :: minEnv n := rfl
@[simp] lemma length_minEnv {A : Type*} (n : ℕ) :
    (minEnv (A := A) n).length = n := List.length_replicate

lemma minEnv_append_singleton {A : Type*} (n : ℕ) :
    minEnv (A := A) n ++ [.bot] = minEnv (n + 1) := by simp [minEnv, List.replicate_succ']

@[simp] lemma envGet_minEnv {A : Type*} (n i : ℕ) :
    envGet (minEnv (A := A) n) i = if i < n then some QTy.bot else none :=
  envGet_replicate n (QTy.bot : QTy A) i

lemma isMinEnv_def {A : Type*} (Γ : FEnv A) : IsMinEnv Γ ↔ ∀ ω ∈ Γ, ω = .bot := Iff.rfl
@[simp] lemma isMinEnv_nil {A : Type*} : IsMinEnv ([] : FEnv A) := by simp [IsMinEnv]
@[simp] lemma isMinEnv_cons_iff {A : Type*} {ω : QTy A} {Γ : FEnv A} :
    IsMinEnv (ω :: Γ) ↔ ω = .bot ∧ IsMinEnv Γ := by simp [IsMinEnv]

@[simp] lemma isMinEnv_append_iff {A : Type*} {Γ Δ : FEnv A} :
    IsMinEnv (Γ ++ Δ) ↔ IsMinEnv Γ ∧ IsMinEnv Δ := by
  simp only [IsMinEnv, List.mem_append]
  exact ⟨fun h ↦ ⟨fun ω hω ↦ h ω (Or.inl hω), fun ω hω ↦ h ω (Or.inr hω)⟩,
    fun ⟨h₁, h₂⟩ ω hω ↦ hω.elim (h₁ ω) (h₂ ω)⟩

@[simp] lemma isMinEnv_minEnv {A : Type*} (n : ℕ) : IsMinEnv (minEnv (A := A) n) :=
  fun _ hω ↦ List.eq_of_mem_replicate hω

theorem isMinEnv_iff_eq_minEnv {A : Type*} {Γ : FEnv A} : IsMinEnv Γ ↔ Γ = minEnv Γ.length := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isMinEnv_minEnv Γ.length⟩
  induction Γ with
  | nil => rfl
  | cons ω Γ ih => rcases isMinEnv_cons_iff.mp h with ⟨rfl, hΓ⟩; simp [minEnv_succ, ← ih hΓ]

lemma envGet_isMinEnv {A : Type*} {Γ : FEnv A} (hΓ : IsMinEnv Γ) {i : ℕ} (hi : i < Γ.length) :
    envGet Γ i = some .bot := by rw [isMinEnv_iff_eq_minEnv.mp hΓ]; simp [hi]

@[simp] lemma minEnv_fenvLE {A : Type*} (Γ : FEnv A) : FEnvLE (minEnv Γ.length) Γ := by
  refine ⟨by simp, fun i hi ↦ ?_⟩
  have hi' : i < Γ.length := by simpa using hi
  rcases exists_envGet_eq_some_of_lt_length hi' with ⟨ω, hω⟩
  exact ⟨.bot, ω, by simp [hi'], hω, bot_qtyLE ω⟩

@[simp] lemma fenvLE_minEnv_iff {A : Type*} {Γ : FEnv A} {n : ℕ} :
    FEnvLE Γ (minEnv n) ↔ Γ = minEnv n := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ fenvLE_refl _⟩
  have hlen : Γ.length = n := by simpa using h.length_eq
  refine ext_envGet (by simp [hlen]) fun i hi ↦ ?_
  rcases exists_envGet_eq_some_of_lt_length hi with ⟨ψ, hψ⟩
  have hmin : envGet (minEnv (A := A) n) i = some .bot := by simp [← hlen, hi]
  rw [qtyLE_bot_iff.mp (h.envGet_qtyLE hψ hmin)] at hψ
  exact hψ.trans hmin.symm

@[simp] lemma fenvAdd_minEnv_right {A : Type*} (Γ : FEnv A) :
    fenvAdd Γ (minEnv Γ.length) = some Γ := by
  induction Γ with | nil => rfl | cons _ _ ih => simp [minEnv_succ, fenvAdd_cons_cons, ih]

@[simp] lemma fenvAdd_minEnv_left {A : Type*} (Γ : FEnv A) :
    fenvAdd (minEnv Γ.length) Γ = some Γ :=
  (fenvAdd_comm _ _).trans (fenvAdd_minEnv_right Γ)

@[simp] lemma fenvSub_minEnv_right {A : Type*} (Γ : FEnv A) :
    fenvSub Γ (minEnv Γ.length) = some Γ := by
  induction Γ with | nil => rfl | cons _ _ ih => simp [minEnv_succ, fenvSub_cons_cons, ih]

@[simp] lemma fenvSub_self {A : Type*} (Γ : FEnv A) :
    fenvSub Γ Γ = some (minEnv Γ.length) := by
  induction Γ with | nil => rfl | cons _ _ ih => simp [minEnv_succ, fenvSub_cons_cons, ih]

/-- Fragmentary-environment identity `Γ + (Δ - Θ) = Δ - (Θ - Γ)` when defined. -/
theorem fenvAdd_fenvSub_eq_fenvSub_fenvSub {A : Type*} {Γ Δ Θ X Y : FEnv A}
    (h₁ : fenvSub Δ Θ = some X) (h₂ : fenvSub Θ Γ = some Y) : fenvAdd Γ X = fenvSub Δ Y := by
  induction Γ generalizing Δ Θ X Y with
  | nil =>
    cases Θ with
    | nil => cases Δ with | nil => cases h₁; cases h₂; rfl | cons _ _ => simp at h₁
    | cons _ _ => simp at h₂
  | cons _ _ ih =>
    cases Θ with
    | nil => simp at h₂
    | cons _ _ =>
      cases Δ with
      | nil => simp at h₁
      | cons _ _ =>
        rcases fenvSub_cons_cons_eq_some_iff.mp h₁ with ⟨x, X', hx, hX', rfl⟩
        rcases fenvSub_cons_cons_eq_some_iff.mp h₂ with ⟨y, Y', hy, hY', rfl⟩
        simp [fenvAdd_cons_cons, fenvSub_cons_cons,
          qtyAdd_qtySub_eq_qtySub_qtySub hx hy, ih hX' hY']

/-- Explicit 4-witness value equality for `Γ + (Δ - Θ) = Δ - (Θ - Γ)`. -/
theorem fenvAdd_fenvSub_eq_of_fenvSub_fenvSub {A : Type*} {Γ Δ Θ X Y LHS RHS : FEnv A}
    (h₁ : fenvSub Δ Θ = some X) (h₂ : fenvAdd Γ X = some LHS)
    (h₃ : fenvSub Θ Γ = some Y) (h₄ : fenvSub Δ Y = some RHS) : LHS = RHS :=
  Option.some.inj (h₂.symm.trans ((fenvAdd_fenvSub_eq_fenvSub_fenvSub h₁ h₃).trans h₄))

/-- Fragmentary-environment identity `Γ + (Δ - Γ) = Δ` when `Δ - Γ` is defined. -/
theorem fenvAdd_fenvSub {A : Type*} {Γ Δ X : FEnv A} (h : fenvSub Δ Γ = some X) :
    fenvAdd Γ X = some Δ := by
  induction Γ generalizing Δ X with
  | nil => cases Δ with | nil => cases h; rfl | cons _ _ => simp at h
  | cons _ _ ih =>
    cases Δ with
    | nil => simp at h
    | cons _ _ =>
      rcases fenvSub_cons_cons_eq_some_iff.mp h with ⟨_, _, hx, hX', rfl⟩
      simp [fenvAdd_cons_cons, qtyAdd_qtySub hx, ih hX']

/-- Explicit 2-witness value equality for `Γ + (Δ - Γ) = Δ`. -/
theorem fenvAdd_fenvSub_eq {A : Type*} {Γ Δ X RES : FEnv A}
    (h₁ : fenvSub Δ Γ = some X) (h₂ : fenvAdd Γ X = some RES) : RES = Δ :=
  Option.some.inj (h₂.symm.trans (fenvAdd_fenvSub h₁))

/-- Fragmentary-environment identity `Γ - (Γ - Δ) = Δ` when `Γ - Δ` is defined. -/
theorem fenvSub_fenvSub_self {A : Type*} {Γ Δ X : FEnv A} (h : fenvSub Γ Δ = some X) :
    fenvSub Γ X = some Δ := by
  induction Γ generalizing Δ X with
  | nil => cases Δ with | nil => cases h; rfl | cons _ _ => simp at h
  | cons _ _ ih =>
    cases Δ with
    | nil => simp at h
    | cons _ _ =>
      rcases fenvSub_cons_cons_eq_some_iff.mp h with ⟨_, _, hx, hX', rfl⟩
      simp [fenvSub_cons_cons, qtySub_qtySub_self hx, ih hX']

/-- Explicit 2-witness value equality for `Γ - (Γ - Δ) = Δ`. -/
theorem fenvSub_fenvSub_self_eq {A : Type*} {Γ Δ X RES : FEnv A}
    (h₁ : fenvSub Γ Δ = some X) (h₂ : fenvSub Γ X = some RES) : RES = Δ :=
  Option.some.inj (h₂.symm.trans (fenvSub_fenvSub_self h₁))

/-! ### Typing system with fragmentary environments (`⊢_fll`) -/

/-- Typing derivations `FLLTyping τ Γ t α` (`⊢_fll Γ ↣ t : α`) with fragmentary environments for
quasi-linear $\lambda$-terms in de Bruijn notation. -/
inductive FLLTyping {C A : Type*} (τ : C → Ty A) : FEnv A → Term C → Ty A → Prop
  /-- Axiom `(CONST)` assigning `τ c` to constant `c` in any minimal environment `⊥⊥`. -/
  | const {Γ : FEnv A} (hΓ : IsMinEnv Γ) (c : C) : FLLTyping τ Γ (.const c) (τ c)
  /-- Axiom `(VAR)` assigning `α` to index `0` in `⊥⊥, α`. -/
  | var {Γ : FEnv A} (hΓ : IsMinEnv Γ) (α : Ty A) : FLLTyping τ (Γ ++ [.ty α]) (.var 0) α
  /-- Rule `(WEAK)` incrementing variable index `i` when extending `Γ` on the right by `⊥`. -/
  | weak {Γ : FEnv A} {i : ℕ} {α : Ty A} :
      FLLTyping τ Γ (.var i) α → FLLTyping τ (Γ ++ [.bot]) (.var (i + 1)) α
  /-- Multiplicative rule `(APP)` typing `.app t u` in `Θ = Γ + Δ` for disjoint `Γ ⋈ Δ`. -/
  | app {Γ Δ Θ : FEnv A} {t u : Term C} {α β : Ty A} :
      fenvAdd Γ Δ = some Θ → FLLTyping τ Γ t (.arr α β) → FLLTyping τ Δ u α →
      FLLTyping τ Θ (.app t u) β
  /-- Rule `(ABS)` typing `.abs t` with `α → β` from `Γ ++ [ty α]`. -/
  | abs {Γ : FEnv A} {t : Term C} {α β : Ty A} :
      FLLTyping τ (Γ ++ [.ty α]) t β → FLLTyping τ Γ (.abs t) (.arr α β)

/-- Every `FLLTyping` derivation assigns free-occurrence multiplicity `1` to simple-type entries
and `0` to `⊥` entries at all valid environment indices. -/
theorem FLLTyping.occ_cases {C A : Type*} {τ : C → Ty A} {Γ : FEnv A} {t : Term C} {α : Ty A}
    (h : FLLTyping τ Γ t α) {i : ℕ} (hi : i < Γ.length) :
    (∃ β, envGet Γ i = some (.ty β) ∧ occ i t = 1) ∨
      (envGet Γ i = some .bot ∧ occ i t = 0) := by
  induction h generalizing i with
  | @const Γ' hΓ' c => exact Or.inr ⟨envGet_isMinEnv hΓ' hi, occ_const i c⟩
  | @var Γ' hΓ' α' =>
    cases i with
    | zero => exact Or.inl ⟨α', envGet_snoc_zero Γ' (.ty α'), occ_var_self 0⟩
    | succ j =>
      have hj : j < Γ'.length := by
        simp only [List.length_append, List.length_singleton] at hi; omega
      exact Or.inr ⟨(envGet_snoc_succ Γ' (.ty α') j).trans (envGet_isMinEnv hΓ' hj),
        occ_var_of_ne (Nat.succ_ne_zero j)⟩
  | @weak Γ' k α' _ ih =>
    cases i with
    | zero => exact Or.inr ⟨envGet_snoc_zero Γ' .bot, occ_var_of_ne (Nat.zero_ne_add_one k)⟩
    | succ j =>
      have hj : j < Γ'.length := by
        simp only [List.length_append, List.length_singleton] at hi; omega
      rcases ih hj with ⟨β, hget, hocc⟩ | ⟨hget, hocc⟩
      · refine Or.inl ⟨β, by rwa [envGet_snoc_succ], ?_⟩
        by_cases hjk : j = k
        · subst hjk; exact occ_var_self (j + 1)
        · exfalso; rw [occ_var_of_ne hjk] at hocc; omega
      · refine Or.inr ⟨by rwa [envGet_snoc_succ], ?_⟩
        have hjk : j ≠ k := fun hEq ↦ by subst hEq; rw [occ_var_self] at hocc; omega
        exact occ_var_of_ne (fun hEq ↦ hjk (Nat.succ.inj hEq))
  | @app Γ' Δ' Θ' t' u' α' β' hadd _ _ ih₁ ih₂ =>
    rcases fenvAdd_eq_some_iff.mp hadd with ⟨hlen, hlenΘ, hcomp⟩
    have hiΓ : i < Γ'.length := hlenΘ ▸ hi
    have hiΔ : i < Δ'.length := hlen ▸ hiΓ
    rcases hcomp i hiΓ with ⟨ψ, ω, χ, hΓ', hΔ', hqadd, hΘ'⟩
    rcases qtyAdd_eq_some_iff.mp hqadd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases ih₁ hiΓ with ⟨γ, hget₁, _⟩ | ⟨_, hocc₁⟩
      · simp [hΓ'] at hget₁
      · rcases ih₂ hiΔ with ⟨γ, hget₂, hocc₂⟩ | ⟨hget₂, hocc₂⟩
        · cases hΔ'.symm.trans hget₂; exact Or.inl ⟨γ, hΘ', by simp [hocc₁, hocc₂]⟩
        · cases hΔ'.symm.trans hget₂; exact Or.inr ⟨hΘ', by simp [hocc₁, hocc₂]⟩
    · rcases ih₂ hiΔ with ⟨γ, hget₂, _⟩ | ⟨_, hocc₂⟩
      · simp [hΔ'] at hget₂
      · rcases ih₁ hiΓ with ⟨γ, hget₁, hocc₁⟩ | ⟨hget₁, hocc₁⟩
        · cases hΓ'.symm.trans hget₁; exact Or.inl ⟨γ, hΘ', by simp [hocc₁, hocc₂]⟩
        · cases hΓ'.symm.trans hget₁; exact Or.inr ⟨hΘ', by simp [hocc₁, hocc₂]⟩
  | @abs Γ' t' α' β' _ ih =>
    have hi' : i + 1 < (Γ' ++ [QTy.ty α']).length := by
      simp only [List.length_append, List.length_singleton]; omega
    rcases ih hi' with ⟨γ, hget, hocc⟩ | ⟨hget, hocc⟩
    · rw [envGet_snoc_succ] at hget; exact Or.inl ⟨γ, hget, by simpa using hocc⟩
    · rw [envGet_snoc_succ] at hget; exact Or.inr ⟨hget, by simpa using hocc⟩

/-- If `envGet Γ i = some (.ty β)` in `FLLTyping`, then index `i` occurs free once in `t`. -/
theorem FLLTyping.occ_eq_one_of_envGet_ty {C A : Type*} {τ : C → Ty A}
    {Γ : FEnv A} {t : Term C} {α β : Ty A}
    (h : FLLTyping τ Γ t α) {i : ℕ} (hget : envGet Γ i = some (.ty β)) : occ i t = 1 := by
  rcases h.occ_cases (lt_length_of_envGet_eq_some hget) with ⟨_, _, hocc⟩ | ⟨hbot, _⟩
  · exact hocc
  · simp [hget] at hbot

/-- If `envGet Γ i = some .bot` in `FLLTyping`, then index `i` has zero free occurrences in `t`. -/
theorem FLLTyping.occ_eq_zero_of_envGet_bot {C A : Type*} {τ : C → Ty A}
    {Γ : FEnv A} {t : Term C} {α : Ty A}
    (h : FLLTyping τ Γ t α) {i : ℕ} (hget : envGet Γ i = some .bot) : occ i t = 0 := by
  rcases h.occ_cases (lt_length_of_envGet_eq_some hget) with ⟨β, hty, _⟩ | ⟨_, hocc⟩
  · simp [hget] at hty
  · exact hocc

/-- Indices at or beyond `Γ.length` have zero free occurrences in any `FLLTyping`-typed term. -/
theorem FLLTyping.occ_eq_zero_of_ge_length {C A : Type*} {τ : C → Ty A}
    {Γ : FEnv A} {t : Term C} {α : Ty A}
    (h : FLLTyping τ Γ t α) {i : ℕ} (hi : Γ.length ≤ i) : occ i t = 0 := by
  induction h generalizing i with
  | const => exact occ_const i _
  | @var Γ' _ _ =>
    exact occ_var_of_ne (by simp only [List.length_append, List.length_singleton] at hi; omega)
  | @weak Γ' j α' _ ih =>
    cases i with
    | zero => simp only [List.length_append, List.length_singleton] at hi; omega
    | succ k =>
      have h0 : occ k (.var j : Term C) = 0 :=
        ih (by simp only [List.length_append, List.length_singleton] at hi; omega)
      have hkj : k ≠ j := fun hEq ↦ by subst hEq; rw [occ_var_self] at h0; omega
      exact occ_var_of_ne (fun hEq ↦ hkj (Nat.succ.inj hEq))
  | app hadd _ _ ih₁ ih₂ =>
    rcases length_of_fenvAdd_eq_some hadd with ⟨hlen, hlenΘ⟩
    simp [ih₁ (hlenΘ ▸ hi), ih₂ (hlen ▸ hlenΘ ▸ hi)]
  | abs _ ih =>
    rw [occ_abs]; exact ih (by simp only [List.length_append, List.length_singleton]; omega)

/-! ### Equivalence between `FLLTyping` and quasi-linear `STTyping` -/

private lemma isSome_fenvAdd_of_envGet {A : Type*} {Ξ₁ Ξ₂ : FEnv A} (hlen : Ξ₁.length = Ξ₂.length)
    (hcomp : ∀ i < Ξ₁.length, ∃ ψ ω,
      envGet Ξ₁ i = some ψ ∧ envGet Ξ₂ i = some ω ∧ (qtyAdd ψ ω).isSome) :
    (fenvAdd Ξ₁ Ξ₂).isSome := by
  induction Ξ₁ generalizing Ξ₂ with
  | nil => cases Ξ₂ with | nil => simp | cons _ _ => simp at hlen
  | cons ψ₀ Ξ₁ ih =>
    cases Ξ₂ with
    | nil => simp at hlen
    | cons ω₀ Ξ₂ =>
      have hlen' : Ξ₁.length = Ξ₂.length := Nat.succ.inj hlen
      rcases hcomp Ξ₁.length (by simp) with ⟨ψ, ω, hψ, hω, hadd0⟩
      cases (envGet_cons_length ψ₀ Ξ₁).symm.trans hψ
      cases (envGet_cons_of_length_eq ω₀ hlen'.symm).symm.trans hω
      have hrest : (fenvAdd Ξ₁ Ξ₂).isSome := by
        refine ih hlen' fun i hi ↦ ?_
        rcases hcomp i (Nat.lt_succ_of_lt hi) with ⟨ψ', ω', hΞ₁i, hΞ₂i, haddi⟩
        exact ⟨ψ', ω', (envGet_cons_eq_of_lt ψ₀ hi).symm.trans hΞ₁i,
          (envGet_cons_eq_of_lt ω₀ (hlen' ▸ hi)).symm.trans hΞ₂i, haddi⟩
      rcases Option.isSome_iff_exists.mp hadd0 with ⟨χ₀, hχ₀⟩
      rcases Option.isSome_iff_exists.mp hrest with ⟨Θ, hΘ⟩
      simp [fenvAdd_cons_cons, hχ₀, hΘ]

/-- Every quasi-linear simply typed $\lambda$-term `⊢_st Γ ↣ t : α` admits a fragmentary
sub-environment `Δ ⊑ Γ` with `⊢_fll Δ ↣ t : α`. -/
theorem exists_fllTyping_of_stTyping {C A : Type*} {τ : C → Ty A}
    {Γ : Env A} {t : Term C} {α : Ty A} (hq : IsQuasiLinear t) (hst : STTyping τ Γ t α) :
    ∃ Δ : FEnv A, FEnvLE Δ (envToFEnv Γ) ∧ FLLTyping τ Δ t α := by
  induction hst with
  | const Γ' c =>
    exact ⟨minEnv (envToFEnv Γ').length, minEnv_fenvLE _, .const (isMinEnv_minEnv _) c⟩
  | var Γ' α' =>
    refine ⟨minEnv Γ'.length ++ [.ty α'], ?_, .var (isMinEnv_minEnv _) α'⟩
    rw [envToFEnv_append, envToFEnv_cons, envToFEnv_nil, fenvLE_snoc_iff]
    exact ⟨by simpa [length_envToFEnv] using minEnv_fenvLE (envToFEnv Γ'), qtyLE_refl _⟩
  | @weak Γ' i α' β' _ ih =>
    rcases ih (isQuasiLinear_var i) with ⟨Δ, hle, hfll⟩
    refine ⟨Δ ++ [.bot], ?_, .weak hfll⟩
    rw [envToFEnv_append, envToFEnv_cons, envToFEnv_nil, fenvLE_snoc_iff]
    exact ⟨hle, bot_qtyLE _⟩
  | @app Γ' t₁ t₂ α' β' _ _ ih₁ ih₂ =>
    rcases isQuasiLinear_app_iff.mp hq with ⟨hq₁, hq₂, hdisj⟩
    rcases ih₁ hq₁ with ⟨Δ₁, hle₁, hfll₁⟩
    rcases ih₂ hq₂ with ⟨Δ₂, hle₂, hfll₂⟩
    have hlen₁ : Δ₁.length = Γ'.length := by simpa using hle₁.length_eq
    have hlen₂ : Δ₂.length = Γ'.length := by simpa using hle₂.length_eq
    have hdisjFEnv : (fenvAdd Δ₁ Δ₂).isSome := by
      refine isSome_fenvAdd_of_envGet (hlen₁.trans hlen₂.symm) fun i hi ↦ ?_
      rcases exists_envGet_eq_some_of_lt_length hi with ⟨ψ, hψ⟩
      rcases exists_envGet_eq_some_of_lt_length (hlen₂.symm ▸ hlen₁ ▸ hi) with ⟨ω, hω⟩
      refine ⟨ψ, ω, hψ, hω, ?_⟩
      cases ψ with
      | bot => simp
      | ty γ₁ =>
        cases ω with
        | bot => simp
        | ty _ =>
          exfalso
          have hfv₁ : i ∈ fv t₁ := by simp [hfll₁.occ_eq_one_of_envGet_ty hψ]
          have hfv₂ : i ∈ fv t₂ := by simp [hfll₂.occ_eq_one_of_envGet_ty hω]
          exact Set.disjoint_left.mp hdisj hfv₁ hfv₂
    rcases Option.isSome_iff_exists.mp hdisjFEnv with ⟨Θ, hΘ⟩
    refine ⟨Θ, ?_, .app hΘ hfll₁ hfll₂⟩
    rcases fenvAdd_eq_some_iff.mp hΘ with ⟨_, hlenΘ, hcomp⟩
    refine ⟨by simp [hlenΘ, hlen₁], fun i hi ↦ ?_⟩
    have hiΔ₁ : i < Δ₁.length := hlenΘ ▸ hi
    rcases hcomp i hiΔ₁ with ⟨ψ, ω, χ, hΔ₁i, hΔ₂i, hqadd, hΘi⟩
    rcases exists_envGet_eq_some_of_lt_length (hlen₁ ▸ hiΔ₁) with ⟨γ, hΓi⟩
    have henvΓi : envGet (envToFEnv Γ') i = some (.ty γ) := by simp [hΓi]
    refine ⟨χ, .ty γ, hΘi, henvΓi, ?_⟩
    rcases qtyAdd_eq_some_iff.mp hqadd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hle₂.envGet_qtyLE hΔ₂i henvΓi
    · exact hle₁.envGet_qtyLE hΔ₁i henvΓi
  | @abs Γ' u α' β' _ ih =>
    rcases isQuasiLinear_abs_iff.mp hq with ⟨hqu, hocc0⟩
    rcases ih hqu with ⟨Ξ, hle, hfll⟩
    have hΞ' : FEnvLE Ξ (envToFEnv Γ' ++ [.ty α']) := by simpa [envToFEnv_append] using hle
    rcases hΞ'.split_append with ⟨Δ, Ξ₂, rfl, _, hlen₂, hleΔ, hle₂⟩
    rcases List.length_eq_one_iff.mp hlen₂ with ⟨ω, rfl⟩
    rcases (fenvLE_cons_iff.mp hle₂).1 with rfl | rfl
    · exfalso; have := hfll.occ_eq_zero_of_envGet_bot (envGet_snoc_zero Δ .bot); omega
    · exact ⟨Δ, hleΔ, .abs hfll⟩

private lemma stTyping_of_fllTyping_of_fenvLE {C A : Type*} {τ : C → Ty A}
    {Γ : FEnv A} {t : Term C} {α : Ty A} (hfll : FLLTyping τ Γ t α) :
    ∀ {Δ : Env A}, FEnvLE Γ (envToFEnv Δ) → STTyping τ Δ t α := by
  induction hfll with
  | const _ c => exact fun _ ↦ .const _ c
  | @var Γ' _ α' =>
    intro Δ hle
    rcases List.eq_nil_or_concat Δ with rfl | ⟨Δ', β, rfl⟩
    · have hlen := hle.length_eq; simp at hlen
    · rw [List.concat_eq_append] at hle ⊢
      rw [envToFEnv_append, envToFEnv_cons, envToFEnv_nil, fenvLE_snoc_iff] at hle
      cases ty_qtyLE_iff.mp hle.2; exact .var Δ' α'
  | @weak Γ' i α' _ ih =>
    intro Δ hle
    rcases List.eq_nil_or_concat Δ with rfl | ⟨Δ', β, rfl⟩
    · have hlen := hle.length_eq; simp at hlen
    · rw [List.concat_eq_append] at hle ⊢
      rw [envToFEnv_append, envToFEnv_cons, envToFEnv_nil, fenvLE_snoc_iff] at hle
      exact .weak β (ih hle.1)
  | app hadd _ _ ih₁ ih₂ =>
    exact fun hle ↦ .app
      (ih₁ (fenvLE_trans (fenvLE_left_of_fenvAdd_eq_some hadd) hle))
      (ih₂ (fenvLE_trans (fenvLE_right_of_fenvAdd_eq_some hadd) hle))
  | @abs Γ' t' α' β' _ ih =>
    refine fun hle ↦ .abs (ih ?_)
    rw [envToFEnv_append, envToFEnv_cons, envToFEnv_nil, fenvLE_snoc_iff]
    exact ⟨hle, qtyLE_refl _⟩

private lemma exists_env_fenvLE {A : Type*} (defaultTy : Ty A) (Γ : FEnv A) :
    ∃ Δ : Env A, FEnvLE Γ (envToFEnv Δ) := by
  induction Γ with
  | nil => exact ⟨[], fenvLE_refl []⟩
  | cons ψ _ ih =>
    rcases ih with ⟨Δ, hΔ⟩
    cases ψ with
    | bot => exact ⟨defaultTy :: Δ, fenvLE_cons_iff.mpr ⟨bot_qtyLE _, hΔ⟩⟩
    | ty β => exact ⟨β :: Δ, fenvLE_cons_iff.mpr ⟨qtyLE_refl _, hΔ⟩⟩

/-- Every `FLLTyping` derivation types a quasi-linear $\lambda$-term and lifts to a simple typing
derivation `STTyping τ Δ t α` over an environment `Δ` with `Γ ⊑ Δ`. -/
theorem isQuasiLinear_and_exists_stTyping_of_fllTyping {C A : Type*} {τ : C → Ty A}
    {Γ : FEnv A} {t : Term C} {α : Ty A} (hfll : FLLTyping τ Γ t α) :
    IsQuasiLinear t ∧ ∃ Δ : Env A, FEnvLE Γ (envToFEnv Δ) ∧ STTyping τ Δ t α := by
  refine ⟨?_, ?_⟩
  · induction hfll with
    | const _ c => exact isQuasiLinear_const c
    | var => exact isQuasiLinear_var 0
    | @weak _ i _ _ _ => exact isQuasiLinear_var (i + 1)
    | @app Γ' Δ' Θ' t₁ t₂ α' β' hadd hfll₁ hfll₂ ih₁ ih₂ =>
      rw [isQuasiLinear_app_iff]
      refine ⟨ih₁, ih₂, Set.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_⟩
      rcases fenvAdd_eq_some_iff.mp hadd with ⟨_, hlenΘ, hcomp⟩
      by_cases hi : i < Θ'.length
      · rcases hcomp i (hlenΘ ▸ hi) with ⟨ψ, ω, _, hΓ', hΔ', hqadd, _⟩
        rcases qtyAdd_eq_some_iff.mp hqadd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hi₁ (hfll₁.occ_eq_zero_of_envGet_bot hΓ')
        · exact hi₂ (hfll₂.occ_eq_zero_of_envGet_bot hΔ')
      · exact hi₁ (hfll₁.occ_eq_zero_of_ge_length (hlenΘ ▸ Nat.le_of_not_lt hi))
    | @abs Γ' u α' β' hfllu ih =>
      rw [isQuasiLinear_abs_iff]
      exact ⟨ih, hfllu.occ_eq_one_of_envGet_ty (envGet_snoc_zero Γ' (.ty α'))⟩
  · rcases exists_env_fenvLE α Γ with ⟨Δ, hle⟩
    exact ⟨Δ, hle, stTyping_of_fllTyping_of_fenvLE hfll hle⟩

/-! ### Worked example: composition combinator and fragmentary application -/

/-- Closed de Bruijn composition combinator `(λ (λ (λ (1 (2 0)))))` representing
`λ x y z. y (x z)`. -/
def compCombinator {C : Type*} : Term C :=
  .abs (.abs (.abs (.app (.var 1) (.app (.var 2) (.var 0)))))

/-- Subterm `var 1` of the body of `compCombinator` is quasi-linear but not linear. -/
theorem not_isLinear_var_one {C : Type*} :
    IsQuasiLinear (.var 1 : Term C) ∧ ¬ IsLinear (.var 1 : Term C) :=
  ⟨isQuasiLinear_var 1, by simp [isLinear_var_iff]⟩

/-- Subterm `(2 0)` of the body of `compCombinator` is quasi-linear but not linear. -/
theorem not_isLinear_app_var_two_zero {C : Type*} :
    IsQuasiLinear (.app (.var 2) (.var 0) : Term C) ∧
      ¬ IsLinear (.app (.var 2) (.var 0) : Term C) := by
  refine ⟨isQuasiLinear_app_iff.mpr ⟨isQuasiLinear_var 2, isQuasiLinear_var 0, by simp⟩, fun h ↦ ?_⟩
  have h1 : (1 : ℕ) ∈ fv (.app (.var 2) (.var 0) : Term C) := h.2.2 2 1 (by simp) (by omega)
  simp at h1

/-- The closed composition combinator `compCombinator` is a linear $\lambda$-term. -/
theorem isLinear_compCombinator {C : Type*} :
    IsLinear (compCombinator : Term C) := by
  have hbody : IsQuasiLinear (.app (.var 1) (.app (.var 2) (.var 0)) : Term C) :=
    isQuasiLinear_app_iff.mpr ⟨isQuasiLinear_var 1, not_isLinear_app_var_two_zero.1, by simp⟩
  rw [compCombinator, isLinear_iff_isQuasiLinear_and]
  refine ⟨?_, fun i _ hi _ ↦ ?_⟩
  · rw [isQuasiLinear_abs_iff, isQuasiLinear_abs_iff, isQuasiLinear_abs_iff]
    exact ⟨⟨⟨hbody, by simp⟩, by simp⟩, by simp⟩
  · simp only [mem_fv_abs_iff, fv_app, fv_var, Set.mem_union, Set.mem_singleton_iff] at hi
    omega

/-- Fragmentary-environment typing derivations of the two premises and conclusion for the body
`(1 (2 0))` of `compCombinator` over `[a → b, b → c, a]`. -/
theorem fllTyping_compCombinator_body {C A : Type*} (τ : C → Ty A) (a b c : Ty A) :
    FLLTyping τ [.bot, .ty (.arr b c), .bot] (.var 1) (.arr b c) ∧
      FLLTyping τ [.ty (.arr a b), .bot, .ty a] (.app (.var 2) (.var 0)) b ∧
      FLLTyping τ [.ty (.arr a b), .ty (.arr b c), .ty a]
        (.app (.var 1) (.app (.var 2) (.var 0))) c := by
  have hprem₁ : FLLTyping τ [.bot, .ty (.arr b c), .bot] (.var 1) (.arr b c) :=
    .weak (Γ := [.bot] ++ [.ty (.arr b c)]) (.var (by simp) (.arr b c))
  have hvar₂ : FLLTyping τ [.ty (.arr a b), .bot, .bot] (.var 2) (.arr a b) :=
    .weak (Γ := [.ty (.arr a b), .bot])
      (.weak (Γ := [] ++ [.ty (.arr a b)]) (.var isMinEnv_nil (.arr a b)))
  have hvar₀ : FLLTyping τ [.bot, .bot, .ty a] (.var 0) a :=
    .var (Γ := [.bot, .bot]) (by simp) a
  have hprem₂ : FLLTyping τ [.ty (.arr a b), .bot, .ty a] (.app (.var 2) (.var 0)) b :=
    .app rfl hvar₂ hvar₀
  exact ⟨hprem₁, hprem₂, .app rfl hprem₁ hprem₂⟩

/-- In the empty fragmentary environment, `compCombinator` has type
`(a → b) → ((b → c) → (a → c))` in `FLLTyping`. -/
theorem fllTyping_compCombinator {C A : Type*} (τ : C → Ty A) (a b c : Ty A) :
    FLLTyping τ [] compCombinator (.arr (.arr a b) (.arr (.arr b c) (.arr a c))) :=
  .abs (.abs (.abs (by simpa using (fllTyping_compCombinator_body τ a b c).2.2)))

end Papers.arxiv_2607_20181
