module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina Kubyshkina and Mattia Petrolo,
   "Ignorance with(out) Grasping", arXiv:2603.09569 (arXiv:2603.09569v1,
   Ignorance_without_grasping.tex), https://arxiv.org/abs/2603.09569v1. Original paper copyright
   (c) 2026 Ekaterina Kubyshkina and Mattia Petrolo, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Data.Set.Basic
import Mathlib.Order.Zorn

/-!
# Shared Classical Propositional Calculus, Lindenbaum Extension, and S5 Box Helpers

This module provides reusable classical propositional calculus, maximal consistent set (Lindenbaum)
infrastructure, and global S5 $\Box$-modality canonical-world helpers shared across the Hilbert
calculi `IW`, `IU`, `DI`, `HIW`, `HIU`, and `HDI` in Ekaterina Kubyshkina and Mattia Petrolo,
*Ignorance with(out) Grasping* (`arXiv:2603.09569v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_09569.PropOps`, `Papers.arxiv_2603_09569.IsClassicalCalc`,
  `Papers.arxiv_2603_09569.IsS5BoxCalc`: syntactic Boolean-connective operations, classical
  propositional calculus laws, and S5 modal laws for $\Box$.
- `Papers.arxiv_2603_09569.chainImp`, `Papers.arxiv_2603_09569.conjNonempty`,
  `Papers.arxiv_2603_09569.disjNonempty`,
  `Papers.arxiv_2603_09569.exists_list_map_of_forall_mem`: iterated implication chains, nonempty
  conjunctions/disjunctions, and list-preimage extraction.
- `Papers.arxiv_2603_09569.Deduces`, `Papers.arxiv_2603_09569.Consistent`,
  `Papers.arxiv_2603_09569.IsMaxConsistent`,
  `Papers.arxiv_2603_09569.IsClassicalCalc.lindenbaum`: syntactic deducibility, consistency,
  maximal consistent sets, and Lindenbaum's extension lemma.
- `Papers.arxiv_2603_09569.boxSet`, `Papers.arxiv_2603_09569.BoxEquiv`,
  `Papers.arxiv_2603_09569.IsS5BoxCalc.boxSet_eq_of_boxEquiv`,
  `Papers.arxiv_2603_09569.IsS5BoxCalc.exists_mcs_boxEquiv_neg_of_not_mem_box`,
  `Papers.arxiv_2603_09569.IsS5BoxCalc.box_imp_of_not_consistent_insert_union`: canonical
  $\Box$-equivalence classes, global $\Box$-truth lemma support, and consistency transfer across
  $\Gamma[\Box] \cup S$.

## Source correspondence

- `Ignorance_without_grasping.tex` (Appendices A–C): shared Lindenbaum
  extension, maximal consistent set equivalences, and S5 $\Box$-accessibility properties.

## Formalization Notes

See `README.md#formalization-notes` for completeness and canonical-model errata in
`HIW`, `HIU`, and `HDI`.
-/

@[expose] public section

namespace Papers.arxiv_2603_09569

section PropCombinators

universe u

/-- Classical propositional connective operations and Boolean valuation evaluator on a formula
carrier `F`. -/
structure PropOps (F : Type u) where
  /-- Classical negation $\neg \varphi$. -/
  neg : F → F
  /-- Classical conjunction $\varphi \land \psi$. -/
  and : F → F → F
  /-- Classical disjunction $\varphi \lor \psi$. -/
  or : F → F → F
  /-- Material implication $\varphi \to \psi$. -/
  imp : F → F → F
  /-- Material biconditional $\varphi \leftrightarrow \psi$. -/
  iff : F → F → F
  /-- Boolean truth evaluation relative to an assignment `ν : F → Bool` on atomic/modal atoms. -/
  evalBool : (F → Bool) → F → Bool

/-- Right-associated implication chain `φ₁ → φ₂ → ... → φₙ → ψ`. -/
def chainImp {F : Type u} (imp : F → F → F) : List F → F → F
  | [], ψ => ψ
  | φ :: l, ψ => imp φ (chainImp imp l ψ)

lemma chainImp_def {F : Type u} (imp : F → F → F) (l : List F) (ψ : F) :
    chainImp imp l ψ = match l with
      | [] => ψ
      | φ :: l' => imp φ (chainImp imp l' ψ) := by
  cases l <;> rfl

@[simp, grind =] theorem chainImp_nil {F : Type u} (imp : F → F → F) (ψ : F) :
    chainImp imp [] ψ = ψ := rfl

@[simp, grind =] theorem chainImp_cons {F : Type u} (imp : F → F → F) (φ : F) (l : List F)
    (ψ : F) : chainImp imp (φ :: l) ψ = imp φ (chainImp imp l ψ) := rfl

/-- Right-associated nonempty conjunction `x ∧ y₁ ∧ ... ∧ yₙ`. -/
def conjNonempty {F : Type u} (and : F → F → F) : F → List F → F
  | x, [] => x
  | x, y :: ys => and x (conjNonempty and y ys)

lemma conjNonempty_def {F : Type u} (and : F → F → F) (x : F) (xs : List F) :
    conjNonempty and x xs = match xs with
      | [] => x
      | y :: ys => and x (conjNonempty and y ys) := by
  cases xs <;> rfl

@[simp, grind =] theorem conjNonempty_nil {F : Type u} (and : F → F → F) (x : F) :
    conjNonempty and x [] = x := rfl

@[simp, grind =] theorem conjNonempty_cons {F : Type u} (and : F → F → F) (x y : F)
    (ys : List F) : conjNonempty and x (y :: ys) = and x (conjNonempty and y ys) := rfl

/-- Right-associated nonempty disjunction `x ∨ y₁ ∨ ... ∨ yₙ`. -/
def disjNonempty {F : Type u} (or : F → F → F) : F → List F → F
  | x, [] => x
  | x, y :: ys => or x (disjNonempty or y ys)

lemma disjNonempty_def {F : Type u} (or : F → F → F) (x : F) (xs : List F) :
    disjNonempty or x xs = match xs with
      | [] => x
      | y :: ys => or x (disjNonempty or y ys) := by
  cases xs <;> rfl

@[simp, grind =] theorem disjNonempty_nil {F : Type u} (or : F → F → F) (x : F) :
    disjNonempty or x [] = x := rfl

@[simp, grind =] theorem disjNonempty_cons {F : Type u} (or : F → F → F) (x y : F)
    (ys : List F) : disjNonempty or x (y :: ys) = or x (disjNonempty or y ys) := rfl

/-- Extracts a preimage list `l₀` whose elements satisfy `P` from a list `l` of `f`-images. -/
theorem exists_list_map_of_forall_mem {α β : Type*} {f : α → β} {P : α → Prop} :
    ∀ l : List β, (∀ y ∈ l, ∃ x, P x ∧ y = f x) → ∃ l₀ : List α, (∀ x ∈ l₀, P x) ∧ l = l₀.map f
  | [], _ => ⟨[], by simp⟩
  | y :: ys, h => by
    obtain ⟨x, hx, rfl⟩ := h y (by simp)
    obtain ⟨l₀, hl₀, rfl⟩ := exists_list_map_of_forall_mem ys (fun z hz ↦ h z (by simp [hz]))
    refine ⟨x :: l₀, fun z hz ↦ ?_, rfl⟩
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact hx
    · exact hl₀ z hz'

end PropCombinators

section ClassicalCalc

universe u

/-- Predicate asserting that `(O, proves)` satisfies standard classical propositional calculus
with tautologies (`CPL`) and modus ponens (`MP`). -/
def IsClassicalCalc {F : Type u} (O : PropOps F) (proves : F → Prop) : Prop :=
  (∀ φ ψ, O.or φ ψ = O.neg (O.and (O.neg φ) (O.neg ψ))) ∧
  (∀ φ ψ, O.imp φ ψ = O.neg (O.and φ (O.neg ψ))) ∧
  (∀ φ ψ, O.iff φ ψ = O.and (O.imp φ ψ) (O.imp ψ φ)) ∧
  (∀ ν φ, O.evalBool ν (O.neg φ) = !(O.evalBool ν φ)) ∧
  (∀ ν φ ψ, O.evalBool ν (O.and φ ψ) = (O.evalBool ν φ && O.evalBool ν ψ)) ∧
  (∀ {φ}, (∀ ν : F → Bool, O.evalBool ν φ = true) → proves φ) ∧
  (∀ {φ ψ}, proves (O.imp φ ψ) → proves φ → proves ψ)

lemma isClassicalCalc_def {F : Type u} (O : PropOps F) (proves : F → Prop) :
    IsClassicalCalc O proves =
      ((∀ φ ψ, O.or φ ψ = O.neg (O.and (O.neg φ) (O.neg ψ))) ∧
      (∀ φ ψ, O.imp φ ψ = O.neg (O.and φ (O.neg ψ))) ∧
      (∀ φ ψ, O.iff φ ψ = O.and (O.imp φ ψ) (O.imp ψ φ)) ∧
      (∀ ν φ, O.evalBool ν (O.neg φ) = !(O.evalBool ν φ)) ∧
      (∀ ν φ ψ, O.evalBool ν (O.and φ ψ) = (O.evalBool ν φ && O.evalBool ν ψ)) ∧
      (∀ {φ}, (∀ ν : F → Bool, O.evalBool ν φ = true) → proves φ) ∧
      (∀ {φ ψ}, proves (O.imp φ ψ) → proves φ → proves ψ)) := rfl

/-- Syntactic deducibility `Γ ⊢ ψ` in `(O, proves)`: finite conjunction of hypotheses in `Γ`
implies `ψ`. -/
def Deduces {F : Type u} (O : PropOps F) (proves : F → Prop) (Γ : Set F) (ψ : F) : Prop :=
  ∃ l : List F, (∀ χ ∈ l, χ ∈ Γ) ∧ proves (chainImp O.imp l ψ)

lemma deduces_def {F : Type u} (O : PropOps F) (proves : F → Prop) (Γ : Set F) (ψ : F) :
    Deduces O proves Γ ψ =
      (∃ l : List F, (∀ χ ∈ l, χ ∈ Γ) ∧ proves (chainImp O.imp l ψ)) := rfl

theorem deduces_iff {F : Type u} {O : PropOps F} {proves : F → Prop} {Γ : Set F} {ψ : F} :
    Deduces O proves Γ ψ ↔ ∃ l : List F, (∀ χ ∈ l, χ ∈ Γ) ∧ proves (chainImp O.imp l ψ) :=
  Iff.rfl

/-- Consistency of a formula set `Γ` with respect to `(O, proves)`. -/
def Consistent {F : Type u} (O : PropOps F) (proves : F → Prop) (Γ : Set F) : Prop :=
  ¬ ∃ ψ : F, Deduces O proves Γ ψ ∧ Deduces O proves Γ (O.neg ψ)

lemma consistent_def {F : Type u} (O : PropOps F) (proves : F → Prop) (Γ : Set F) :
    Consistent O proves Γ =
      ¬ ∃ ψ : F, Deduces O proves Γ ψ ∧ Deduces O proves Γ (O.neg ψ) := rfl

theorem consistent_iff {F : Type u} {O : PropOps F} {proves : F → Prop} {Γ : Set F} :
    Consistent O proves Γ ↔ ¬ ∃ ψ : F, Deduces O proves Γ ψ ∧ Deduces O proves Γ (O.neg ψ) :=
  Iff.rfl

/-- Maximal consistency of a formula set `Γ` with respect to `(O, proves)`. -/
def IsMaxConsistent {F : Type u} (O : PropOps F) (proves : F → Prop) (Γ : Set F) : Prop :=
  Consistent O proves Γ ∧ ∀ Δ : Set F, Consistent O proves Δ → Γ ⊆ Δ → Δ = Γ

lemma isMaxConsistent_def {F : Type u} (O : PropOps F) (proves : F → Prop) (Γ : Set F) :
    IsMaxConsistent O proves Γ =
      (Consistent O proves Γ ∧ ∀ Δ : Set F, Consistent O proves Δ → Γ ⊆ Δ → Δ = Γ) := rfl

theorem isMaxConsistent_iff {F : Type u} {O : PropOps F} {proves : F → Prop} {Γ : Set F} :
    IsMaxConsistent O proves Γ ↔
      Consistent O proves Γ ∧ ∀ Δ : Set F, Consistent O proves Δ → Γ ⊆ Δ → Δ = Γ :=
  Iff.rfl

private lemma list_subset_mem_of_chain {F : Type*} {c : Set (Set F)}
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) :
    ∀ l : List F, (∀ x ∈ l, x ∈ ⋃₀ c) → ∃ s ∈ c, ∀ x ∈ l, x ∈ s
  | [], _ => let ⟨s, hs⟩ := hne; ⟨s, hs, fun _ h ↦ (List.not_mem_nil h).elim⟩
  | x :: l, h => by
    obtain ⟨s₁, hs₁, hxs₁⟩ := h x (by simp)
    obtain ⟨s₂, hs₂, hls₂⟩ := list_subset_mem_of_chain hc hne l (fun y hy ↦ h y (by simp [hy]))
    rcases hc.total hs₁ hs₂ with h12 | h21
    · exact ⟨s₂, hs₂, fun y hy ↦
        (List.mem_cons.mp hy).elim (fun e ↦ e ▸ h12 hxs₁) (hls₂ y)⟩
    · exact ⟨s₁, hs₁, fun y hy ↦
        (List.mem_cons.mp hy).elim (fun e ↦ e ▸ hxs₁) (fun hy' ↦ h21 (hls₂ y hy'))⟩

namespace IsClassicalCalc

variable {F : Type u} {O : PropOps F} {proves : F → Prop}

theorem deduces_mono {Γ Δ : Set F} {ψ : F} (hsub : Γ ⊆ Δ)
    (h : Deduces O proves Γ ψ) : Deduces O proves Δ ψ :=
  let ⟨l, hl, hp⟩ := h; ⟨l, fun χ hχ ↦ hsub (hl χ hχ), hp⟩

/-- Lindenbaum's lemma: every consistent set extends to a maximal consistent set. -/
theorem lindenbaum {Γ : Set F} (hΓ : Consistent O proves Γ) :
    ∃ Δ : Set F, Γ ⊆ Δ ∧ IsMaxConsistent O proves Δ := by
  let S : Set (Set F) := {Δ | Γ ⊆ Δ ∧ Consistent O proves Δ}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hc hne
    refine ⟨⋃₀ c, ⟨let ⟨s, hs⟩ := hne; (hcS hs).1.trans (Set.subset_sUnion_of_mem hs), ?_⟩,
      fun _ hs ↦ Set.subset_sUnion_of_mem hs⟩
    rintro ⟨ψ, ⟨l₁, hl₁, hp₁⟩, ⟨l₂, hl₂, hp₂⟩⟩
    obtain ⟨s, hs, hsub⟩ := list_subset_mem_of_chain hc hne (l₁ ++ l₂) (fun x hx ↦
      (List.mem_append.mp hx).elim (hl₁ x) (hl₂ x))
    exact (hcS hs).2 ⟨ψ, ⟨l₁, fun x hx ↦ hsub x (List.mem_append_left _ hx), hp₁⟩,
      ⟨l₂, fun x hx ↦ hsub x (List.mem_append_right _ hx), hp₂⟩⟩
  obtain ⟨M, hsubM, hmax⟩ := zorn_subset_nonempty S hchain Γ ⟨Set.Subset.rfl, hΓ⟩
  exact ⟨M, hsubM, hmax.prop.2, fun Δ hΔ hMΔ ↦ (hmax.eq_of_subset ⟨hsubM.trans hMΔ, hΔ⟩ hMΔ).symm⟩

variable (hC : IsClassicalCalc O proves)

include hC

/-- Negation evaluation under `IsClassicalCalc`. -/
theorem evalBool_neg (ν : F → Bool) (φ : F) :
    O.evalBool ν (O.neg φ) = !(O.evalBool ν φ) := hC.2.2.2.1 ν φ

/-- Conjunction evaluation under `IsClassicalCalc`. -/
theorem evalBool_and (ν : F → Bool) (φ ψ : F) :
    O.evalBool ν (O.and φ ψ) = (O.evalBool ν φ && O.evalBool ν ψ) := hC.2.2.2.2.1 ν φ ψ

/-- Classical tautology introduction rule. -/
theorem cpl {φ : F} (ht : ∀ ν : F → Bool, O.evalBool ν φ = true) : proves φ :=
  hC.2.2.2.2.2.1 ht

/-- Modus ponens rule. -/
theorem mp {φ ψ : F} (himp : proves (O.imp φ ψ)) (hφ : proves φ) : proves ψ :=
  hC.2.2.2.2.2.2 himp hφ

/-- Implication evaluation under `IsClassicalCalc`. -/
theorem evalBool_imp (ν : F → Bool) (φ ψ : F) :
    O.evalBool ν (O.imp φ ψ) = (!(O.evalBool ν φ) || O.evalBool ν ψ) := by
  rw [hC.2.1, hC.evalBool_neg, hC.evalBool_and, hC.evalBool_neg]
  cases O.evalBool ν φ <;> cases O.evalBool ν ψ <;> rfl

/-- Disjunction evaluation under `IsClassicalCalc`. -/
theorem evalBool_or (ν : F → Bool) (φ ψ : F) :
    O.evalBool ν (O.or φ ψ) = (O.evalBool ν φ || O.evalBool ν ψ) := by
  rw [hC.1, hC.evalBool_neg, hC.evalBool_and, hC.evalBool_neg, hC.evalBool_neg]
  cases O.evalBool ν φ <;> cases O.evalBool ν ψ <;> rfl

/-- Biconditional evaluation under `IsClassicalCalc`. -/
theorem evalBool_iff (ν : F → Bool) (φ ψ : F) :
    O.evalBool ν (O.iff φ ψ) = (O.evalBool ν φ == O.evalBool ν ψ) := by
  rw [hC.2.2.1, hC.evalBool_and, hC.evalBool_imp, hC.evalBool_imp]
  cases O.evalBool ν φ <;> cases O.evalBool ν ψ <;> rfl

theorem evalBool_imp_eq_true_iff (ν : F → Bool) (φ ψ : F) :
    O.evalBool ν (O.imp φ ψ) = true ↔
      (O.evalBool ν φ = true → O.evalBool ν ψ = true) := by
  rw [hC.evalBool_imp]; cases O.evalBool ν φ <;> cases O.evalBool ν ψ <;> simp

theorem evalBool_neg_eq_true_iff (ν : F → Bool) (φ : F) :
    O.evalBool ν (O.neg φ) = true ↔ O.evalBool ν φ ≠ true := by
  rw [hC.evalBool_neg]; cases O.evalBool ν φ <;> simp

theorem evalBool_and_eq_true_iff (ν : F → Bool) (φ ψ : F) :
    O.evalBool ν (O.and φ ψ) = true ↔
      O.evalBool ν φ = true ∧ O.evalBool ν ψ = true := by
  rw [hC.evalBool_and, Bool.and_eq_true]

theorem evalBool_or_eq_true_iff (ν : F → Bool) (φ ψ : F) :
    O.evalBool ν (O.or φ ψ) = true ↔
      O.evalBool ν φ = true ∨ O.evalBool ν ψ = true := by
  rw [hC.evalBool_or, Bool.or_eq_true]

theorem evalBool_iff_eq_true_iff (ν : F → Bool) (φ ψ : F) :
    O.evalBool ν (O.iff φ ψ) = true ↔
      (O.evalBool ν φ = true ↔ O.evalBool ν ψ = true) := by
  rw [hC.evalBool_iff]; cases O.evalBool ν φ <;> cases O.evalBool ν ψ <;> simp

theorem evalBool_conjNonempty (ν : F → Bool) (x : F) (xs : List F) :
    O.evalBool ν (conjNonempty O.and x xs) = true ↔
      O.evalBool ν x = true ∧ ∀ y ∈ xs, O.evalBool ν y = true := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    simp only [conjNonempty_cons, hC.evalBool_and, Bool.and_eq_true, ih, List.mem_cons,
      forall_eq_or_imp]

theorem evalBool_disjNonempty (ν : F → Bool) (x : F) (xs : List F) :
    O.evalBool ν (disjNonempty O.or x xs) = true ↔
      O.evalBool ν x = true ∨ ∃ y ∈ xs, O.evalBool ν y = true := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    simp only [disjNonempty_cons, hC.evalBool_or, Bool.or_eq_true, ih, List.mem_cons,
      exists_eq_or_imp]

theorem evalBool_chainImp (ν : F → Bool) (l : List F) (ψ : F) :
    O.evalBool ν (chainImp O.imp l ψ) = true ↔
      ((∀ χ ∈ l, O.evalBool ν χ = true) → O.evalBool ν ψ = true) := by
  induction l with
  | nil => simp
  | cons χ l ih =>
    simp only [chainImp_cons, hC.evalBool_imp_eq_true_iff, List.mem_cons, forall_eq_or_imp, ih]
    tauto

/-- Single-premise propositional consequence rule. -/
theorem proves_of_imp₁ {A C : F} (hA : proves A)
    (ht : ∀ ν : F → Bool, O.evalBool ν A = true → O.evalBool ν C = true) : proves C :=
  hC.mp (hC.cpl fun ν ↦ (hC.evalBool_imp_eq_true_iff ν A C).mpr (ht ν)) hA

/-- Two-premise propositional consequence rule. -/
theorem proves_of_imp₂ {A₁ A₂ C : F} (h₁ : proves A₁) (h₂ : proves A₂)
    (ht : ∀ ν : F → Bool,
      O.evalBool ν A₁ = true → O.evalBool ν A₂ = true → O.evalBool ν C = true) :
    proves C :=
  hC.mp (hC.proves_of_imp₁ h₁ fun ν a₁ ↦ (hC.evalBool_imp_eq_true_iff ν A₂ C).mpr (ht ν a₁)) h₂

/-- Three-premise propositional consequence rule. -/
theorem proves_of_imp₃ {A₁ A₂ A₃ C : F}
    (h₁ : proves A₁) (h₂ : proves A₂) (h₃ : proves A₃)
    (ht : ∀ ν : F → Bool, O.evalBool ν A₁ = true → O.evalBool ν A₂ = true →
      O.evalBool ν A₃ = true → O.evalBool ν C = true) : proves C :=
  hC.mp (hC.proves_of_imp₂ h₁ h₂ fun ν a₁ a₂ ↦
    (hC.evalBool_imp_eq_true_iff ν A₃ C).mpr (ht ν a₁ a₂)) h₃

/-- Converts a non-empty implication chain into an implication from `conjNonempty`. -/
theorem proves_conjNonempty_imp {x : F} {xs : List F} {ψ : F}
    (h : proves (chainImp O.imp (x :: xs) ψ)) :
    proves (O.imp (conjNonempty O.and x xs) ψ) :=
  hC.proves_of_imp₁ h fun ν hch ↦ by
    rw [hC.evalBool_imp_eq_true_iff, hC.evalBool_conjNonempty]
    rw [hC.evalBool_chainImp] at hch
    rintro ⟨hx, hxs⟩
    exact hch fun y hy ↦ (List.mem_cons.mp hy).elim (fun e ↦ e ▸ hx) (hxs y)

/-- Converts a negated-antecedent implication chain into an implication into `disjNonempty`. -/
theorem proves_imp_disjNonempty {x : F} {xs : List F} {ψ : F}
    (h : proves (chainImp O.imp ((x :: xs).map O.neg) (O.neg ψ))) :
    proves (O.imp ψ (disjNonempty O.or x xs)) :=
  hC.proves_of_imp₁ h fun ν hch ↦ by
    rw [hC.evalBool_imp_eq_true_iff, hC.evalBool_disjNonempty]
    rw [hC.evalBool_chainImp] at hch
    intro hψ
    by_contra hnot
    simp only [not_or, not_exists, not_and] at hnot
    have hch' := hch fun y hy ↦ by
      rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
      rw [hC.evalBool_neg_eq_true_iff]
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hnot.1
      · exact hnot.2 z hz'
    rw [hC.evalBool_neg_eq_true_iff] at hch'
    exact hch' hψ

theorem deduces_of_mem {Γ : Set F} {ψ : F} (hψ : ψ ∈ Γ) : Deduces O proves Γ ψ :=
  ⟨[ψ], by simp [hψ], hC.cpl fun ν ↦ by rw [hC.evalBool_chainImp]; exact fun h ↦ h ψ (by simp)⟩

theorem deduces_mp {Γ : Set F} {α β : F}
    (h₁ : Deduces O proves Γ (O.imp α β)) (h₂ : Deduces O proves Γ α) :
    Deduces O proves Γ β := by
  obtain ⟨l₁, hl₁, hp₁⟩ := h₁
  obtain ⟨l₂, hl₂, hp₂⟩ := h₂
  refine ⟨l₁ ++ l₂, fun χ hχ ↦ (List.mem_append.mp hχ).elim (hl₁ χ) (hl₂ χ),
    hC.proves_of_imp₂ hp₁ hp₂ fun ν hf ha ↦ ?_⟩
  rw [hC.evalBool_chainImp] at hf ha ⊢
  intro hm
  have hαβ := hf fun χ hχ ↦ hm χ (List.mem_append_left _ hχ)
  rw [hC.evalBool_imp_eq_true_iff] at hαβ
  exact hαβ (ha fun χ hχ ↦ hm χ (List.mem_append_right _ hχ))

/-- Syntactic deduction theorem for `Deduces`. -/
theorem deduces_deduction {Γ : Set F} {α ψ : F} :
    Deduces O proves (insert α Γ) ψ ↔ Deduces O proves Γ (O.imp α ψ) := by
  classical
  constructor
  · rintro ⟨l, hl, hp⟩
    refine ⟨l.filter (fun χ ↦ decide (χ ≠ α)), fun χ hχ ↦ ?_,
      hC.proves_of_imp₁ hp fun ν hmem ↦ ?_⟩
    · simp only [List.mem_filter, decide_eq_true_eq] at hχ
      exact (hl χ hχ.1).resolve_left hχ.2
    · rw [hC.evalBool_chainImp] at hmem ⊢
      intro hrest
      rw [hC.evalBool_imp_eq_true_iff]
      intro hα
      exact hmem fun χ hχ ↦ if hxa : χ = α then hxa ▸ hα else
        hrest χ (List.mem_filter.mpr ⟨hχ, decide_eq_true hxa⟩)
  · rintro ⟨l, hl, hp⟩
    refine ⟨α :: l, fun χ hχ ↦ ?_, hC.proves_of_imp₁ hp fun ν h ↦ ?_⟩
    · rcases List.mem_cons.mp hχ with rfl | h'
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hl χ h')
    · rw [hC.evalBool_chainImp] at h ⊢
      rw [hC.evalBool_imp_eq_true_iff] at h
      intro hmem
      exact h (fun χ hχ ↦ hmem χ (by simp [hχ])) (hmem α (by simp))

/-- Inserting `α` breaks consistency iff `Γ ⊢ ¬α`. -/
theorem not_consistent_insert_iff {Γ : Set F} {α : F} :
    ¬ Consistent O proves (insert α Γ) ↔ Deduces O proves Γ (O.neg α) := by
  constructor
  · intro hnc
    rw [consistent_iff, Classical.not_not] at hnc
    obtain ⟨β, hβ, hnβ⟩ := hnc
    have h₁ := hC.deduces_deduction.mp hβ
    have h₂ := hC.deduces_deduction.mp hnβ
    have haux : Deduces O proves Γ (O.imp (O.imp α β) (O.imp (O.imp α (O.neg β)) (O.neg α))) :=
      ⟨[], by simp, hC.cpl fun ν ↦ by
        rw [chainImp_nil, hC.evalBool_imp_eq_true_iff, hC.evalBool_imp_eq_true_iff,
          hC.evalBool_imp_eq_true_iff, hC.evalBool_imp_eq_true_iff, hC.evalBool_neg_eq_true_iff,
          hC.evalBool_neg_eq_true_iff]
        exact fun h1 h2 hα ↦ h2 hα (h1 hα)⟩
    exact hC.deduces_mp (hC.deduces_mp haux h₁) h₂
  · intro hna hc
    exact hc ⟨α, hC.deduces_of_mem (Set.mem_insert α Γ),
      deduces_mono (Set.subset_insert α Γ) hna⟩

/-- If `φ` is unprovable, `{¬φ}` is consistent. -/
theorem consistent_singleton_neg_of_not_proves {φ : F} (hn : ¬ proves φ) :
    Consistent O proves {O.neg φ} := by
  intro hc
  have hc' : ¬ Consistent O proves (insert (O.neg φ) ∅) := fun hcons ↦ by
    apply hcons
    simpa using hc
  obtain ⟨l, hl, hp⟩ := hC.not_consistent_insert_iff.mp hc'
  have hnil : l = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx ↦ hl x hx
  subst hnil
  exact hn (hC.proves_of_imp₁ hp fun ν h ↦ by
    rw [chainImp_nil, hC.evalBool_neg_eq_true_iff] at h
    have h1 : O.evalBool ν (O.neg φ) ≠ true := h
    rw [hC.evalBool_neg] at h1
    cases hφ : O.evalBool ν φ <;> simp_all)

theorem mem_iff_deduces {Γ : Set F} (hΓ : IsMaxConsistent O proves Γ) (φ : F) :
    φ ∈ Γ ↔ Deduces O proves Γ φ := by
  refine ⟨hC.deduces_of_mem, fun hded ↦ ?_⟩
  by_contra hnot
  have hnc : ¬ Consistent O proves (insert φ Γ) := fun hcons ↦
    hnot ((hΓ.2 (insert φ Γ) hcons (Set.subset_insert φ Γ)) ▸ Set.mem_insert φ Γ)
  exact hΓ.1 ⟨φ, hded, hC.not_consistent_insert_iff.mp hnc⟩

theorem mem_of_proves {Γ : Set F} (hΓ : IsMaxConsistent O proves Γ) {φ : F}
    (h : proves φ) : φ ∈ Γ :=
  (hC.mem_iff_deduces hΓ φ).mpr ⟨[], by simp, h⟩

theorem mem_neg_iff {Γ : Set F} (hΓ : IsMaxConsistent O proves Γ) (φ : F) :
    O.neg φ ∈ Γ ↔ φ ∉ Γ := by
  refine ⟨fun hn hφ ↦ hΓ.1 ⟨φ, hC.deduces_of_mem hφ, hC.deduces_of_mem hn⟩, fun hnot ↦ ?_⟩
  by_contra hnnot
  have hnc : ¬ Consistent O proves (insert φ Γ) := fun hcons ↦
    hnot ((hΓ.2 (insert φ Γ) hcons (Set.subset_insert φ Γ)) ▸ Set.mem_insert φ Γ)
  exact hnnot ((hC.mem_iff_deduces hΓ _).mpr (hC.not_consistent_insert_iff.mp hnc))

theorem mem_and_iff {Γ : Set F} (hΓ : IsMaxConsistent O proves Γ) (φ ψ : F) :
    O.and φ ψ ∈ Γ ↔ φ ∈ Γ ∧ ψ ∈ Γ := by
  have hm := hC.mem_iff_deduces hΓ
  constructor
  · intro h
    have hd := (hm _).mp h
    exact ⟨(hm φ).mpr (hC.deduces_mp ⟨[], by simp, hC.cpl fun ν ↦ by
      rw [chainImp_nil, hC.evalBool_imp_eq_true_iff, hC.evalBool_and_eq_true_iff]
      exact And.left⟩ hd),
      (hm ψ).mpr (hC.deduces_mp ⟨[], by simp, hC.cpl fun ν ↦ by
      rw [chainImp_nil, hC.evalBool_imp_eq_true_iff, hC.evalBool_and_eq_true_iff]
      exact And.right⟩ hd)⟩
  · rintro ⟨hφ, hψ⟩
    exact (hm _).mpr (hC.deduces_mp (hC.deduces_mp ⟨[], by simp, hC.cpl fun ν ↦ by
      rw [chainImp_nil, hC.evalBool_imp_eq_true_iff, hC.evalBool_imp_eq_true_iff,
        hC.evalBool_and_eq_true_iff]
      exact And.intro⟩ ((hm φ).mp hφ)) ((hm ψ).mp hψ))

theorem mem_imp_iff {Γ : Set F} (hΓ : IsMaxConsistent O proves Γ) (φ ψ : F) :
    O.imp φ ψ ∈ Γ ↔ (φ ∈ Γ → ψ ∈ Γ) := by
  rw [hC.2.1, hC.mem_neg_iff hΓ, hC.mem_and_iff hΓ, hC.mem_neg_iff hΓ]; tauto

theorem mem_or_iff {Γ : Set F} (hΓ : IsMaxConsistent O proves Γ) (φ ψ : F) :
    O.or φ ψ ∈ Γ ↔ φ ∈ Γ ∨ ψ ∈ Γ := by
  rw [hC.1, hC.mem_neg_iff hΓ, hC.mem_and_iff hΓ, hC.mem_neg_iff hΓ, hC.mem_neg_iff hΓ]; tauto

theorem mem_iff_iff {Γ : Set F} (hΓ : IsMaxConsistent O proves Γ) (φ ψ : F) :
    O.iff φ ψ ∈ Γ ↔ (φ ∈ Γ ↔ ψ ∈ Γ) := by
  rw [hC.2.2.1, hC.mem_and_iff hΓ, hC.mem_imp_iff hΓ, hC.mem_imp_iff hΓ]; tauto

theorem mem_of_imp_mem {Γ : Set F} (hΓ : IsMaxConsistent O proves Γ) {φ ψ : F}
    (himp : proves (O.imp φ ψ)) (hφ : φ ∈ Γ) : ψ ∈ Γ :=
  (hC.mem_imp_iff hΓ φ ψ).mp (hC.mem_of_proves hΓ himp) hφ

end IsClassicalCalc

end ClassicalCalc

section S5BoxCalc

universe u

/-- Predicate asserting that `(O, proves, box)` satisfies the standard S5 axioms (`K`, `T`,
`4`, `5`) and necessitation rule for $\Box$. -/
def IsS5BoxCalc {F : Type u} (O : PropOps F) (proves : F → Prop) (box : F → F) : Prop :=
  (∀ φ ψ, proves (O.imp (box (O.imp φ ψ)) (O.imp (box φ) (box ψ)))) ∧
  (∀ φ, proves (O.imp (box φ) φ)) ∧
  (∀ φ, proves (O.imp (box φ) (box (box φ)))) ∧
  (∀ φ, proves (O.imp (O.neg (box φ)) (box (O.neg (box φ))))) ∧
  (∀ {φ}, proves φ → proves (box φ))

lemma isS5BoxCalc_def {F : Type u} (O : PropOps F) (proves : F → Prop) (box : F → F) :
    IsS5BoxCalc O proves box =
      ((∀ φ ψ, proves (O.imp (box (O.imp φ ψ)) (O.imp (box φ) (box ψ)))) ∧
      (∀ φ, proves (O.imp (box φ) φ)) ∧
      (∀ φ, proves (O.imp (box φ) (box (box φ)))) ∧
      (∀ φ, proves (O.imp (O.neg (box φ)) (box (O.neg (box φ))))) ∧
      (∀ {φ}, proves φ → proves (box φ))) := rfl

/-- The $\Box$-projection $\Gamma[\Box] := \{\varphi \mid \Box\varphi \in \Gamma\}$. -/
def boxSet {F : Type u} (box : F → F) (Γ : Set F) : Set F := {φ | box φ ∈ Γ}

lemma boxSet_def {F : Type u} (box : F → F) (Γ : Set F) :
    boxSet box Γ = {φ | box φ ∈ Γ} := rfl

@[simp, grind =] theorem mem_boxSet_iff {F : Type u} {box : F → F} {Γ : Set F} {φ : F} :
    φ ∈ boxSet box Γ ↔ box φ ∈ Γ := Iff.rfl

/-- Canonical $\Box$-accessibility relation
$\Gamma \sim \Delta \iff \Gamma[\Box] \subseteq \Delta$. -/
def BoxEquiv {F : Type u} (box : F → F) (Γ Δ : Set F) : Prop := boxSet box Γ ⊆ Δ

lemma boxEquiv_def {F : Type u} (box : F → F) (Γ Δ : Set F) :
    BoxEquiv box Γ Δ = (boxSet box Γ ⊆ Δ) := rfl

@[simp, grind =] theorem boxEquiv_iff {F : Type u} {box : F → F} {Γ Δ : Set F} :
    BoxEquiv box Γ Δ ↔ boxSet box Γ ⊆ Δ := Iff.rfl

namespace IsS5BoxCalc

variable {F : Type u} {O : PropOps F} {proves : F → Prop} {box : F → F}

theorem k_box (hB : IsS5BoxCalc O proves box) (φ ψ : F) :
    proves (O.imp (box (O.imp φ ψ)) (O.imp (box φ) (box ψ))) := hB.1 φ ψ

theorem t_box (hB : IsS5BoxCalc O proves box) (φ : F) :
    proves (O.imp (box φ) φ) := hB.2.1 φ

theorem four_box (hB : IsS5BoxCalc O proves box) (φ : F) :
    proves (O.imp (box φ) (box (box φ))) := hB.2.2.1 φ

theorem five_box (hB : IsS5BoxCalc O proves box) (φ : F) :
    proves (O.imp (O.neg (box φ)) (box (O.neg (box φ)))) := hB.2.2.2.1 φ

theorem nec_box (hB : IsS5BoxCalc O proves box) {φ : F} (h : proves φ) :
    proves (box φ) := hB.2.2.2.2 h

theorem box_mp_mem (hC : IsClassicalCalc O proves) (hB : IsS5BoxCalc O proves box)
    {Γ : Set F} (hΓ : IsMaxConsistent O proves Γ) {φ ψ : F}
    (himp : proves (O.imp φ ψ)) (hφ : box φ ∈ Γ) : box ψ ∈ Γ :=
  hC.mem_of_imp_mem hΓ (hC.mp (hB.k_box φ ψ) (hB.nec_box himp)) hφ

theorem box_imp₂ (hC : IsClassicalCalc O proves) (hB : IsS5BoxCalc O proves box)
    {A B C : F} (h : proves (O.imp A (O.imp B C))) :
    proves (O.imp (box A) (O.imp (box B) (box C))) := by
  have h1 : proves (O.imp (box A) (box (O.imp B C))) :=
    hC.mp (hB.k_box A (O.imp B C)) (hB.nec_box h)
  have h2 : proves (O.imp (box (O.imp B C)) (O.imp (box B) (box C))) := hB.k_box B C
  exact hC.proves_of_imp₂ h1 h2 fun ν a b ↦ by
    rw [hC.evalBool_imp_eq_true_iff] at a b ⊢
    intro hA
    exact b (a hA)

theorem boxSet_subset_self (hC : IsClassicalCalc O proves) (hB : IsS5BoxCalc O proves box)
    {Γ : Set F} (hΓ : IsMaxConsistent O proves Γ) : boxSet box Γ ⊆ Γ :=
  fun φ hφ ↦ hC.mem_of_imp_mem hΓ (hB.t_box φ) hφ

theorem boxEquiv_refl (hC : IsClassicalCalc O proves) (hB : IsS5BoxCalc O proves box)
    {Γ : Set F} (hΓ : IsMaxConsistent O proves Γ) : BoxEquiv box Γ Γ :=
  hB.boxSet_subset_self hC hΓ

/-- For any two maximal consistent sets with $\Gamma \sim \Delta$, $\Gamma[\Box] = \Delta[\Box]$.
-/
theorem boxSet_eq_of_boxEquiv (hC : IsClassicalCalc O proves) (hB : IsS5BoxCalc O proves box)
    {Γ Δ : Set F} (hΓ : IsMaxConsistent O proves Γ) (hΔ : IsMaxConsistent O proves Δ)
    (heq : BoxEquiv box Γ Δ) : boxSet box Γ = boxSet box Δ := by
  ext φ
  constructor
  · intro hφ
    exact heq (hC.mem_of_imp_mem hΓ (hB.four_box φ) hφ)
  · intro hφ
    by_contra hnot
    have hn : O.neg (box φ) ∈ Γ := (hC.mem_neg_iff hΓ (box φ)).mpr hnot
    have hbn : O.neg (box φ) ∈ Δ := heq (hC.mem_of_imp_mem hΓ (hB.five_box φ) hn)
    exact (hC.mem_neg_iff hΔ (box φ)).mp hbn hφ

theorem boxEquiv_symm (hC : IsClassicalCalc O proves) (hB : IsS5BoxCalc O proves box)
    {Γ Δ : Set F} (hΓ : IsMaxConsistent O proves Γ) (hΔ : IsMaxConsistent O proves Δ)
    (heq : BoxEquiv box Γ Δ) : BoxEquiv box Δ Γ := by
  rw [boxEquiv_iff, ← hB.boxSet_eq_of_boxEquiv hC hΓ hΔ heq]
  exact hB.boxSet_subset_self hC hΓ

theorem boxEquiv_trans (hC : IsClassicalCalc O proves) (hB : IsS5BoxCalc O proves box)
    {Γ Δ Θ : Set F} (hΓ : IsMaxConsistent O proves Γ) (hΔ : IsMaxConsistent O proves Δ)
    (heq₁ : BoxEquiv box Γ Δ) (heq₂ : BoxEquiv box Δ Θ) : BoxEquiv box Γ Θ := by
  rw [boxEquiv_iff, hB.boxSet_eq_of_boxEquiv hC hΓ hΔ heq₁]
  exact heq₂

theorem box_conjNonempty_mem (hC : IsClassicalCalc O proves) (hB : IsS5BoxCalc O proves box)
    {Γ : Set F} (hΓ : IsMaxConsistent O proves Γ)
    (x : F) (xs : List F) (hx : box x ∈ Γ) (hxs : ∀ y ∈ xs, box y ∈ Γ) :
    box (conjNonempty O.and x xs) ∈ Γ := by
  induction xs generalizing x with
  | nil => exact hx
  | cons y ys ih =>
    have hrest := ih y (hxs y (by simp)) (fun z hz ↦ hxs z (by simp [hz]))
    have hand : proves (O.imp x (O.imp (conjNonempty O.and y ys)
        (O.and x (conjNonempty O.and y ys)))) :=
      hC.cpl fun ν ↦ by
        rw [hC.evalBool_imp_eq_true_iff, hC.evalBool_imp_eq_true_iff, hC.evalBool_and_eq_true_iff]
        exact And.intro
    have himp_mem : O.imp (box (conjNonempty O.and y ys))
        (box (O.and x (conjNonempty O.and y ys))) ∈ Γ :=
      hC.mem_of_imp_mem hΓ (hB.box_imp₂ hC hand) hx
    exact (hC.mem_imp_iff hΓ _ _).mp himp_mem hrest

/-- Whenever `□ψ ∉ Γ`, there exists a `□`-equivalent maximal consistent set `Δ` with `ψ ∉ Δ`. -/
theorem exists_mcs_boxEquiv_neg_of_not_mem_box (hC : IsClassicalCalc O proves)
    (hB : IsS5BoxCalc O proves box) {Γ : Set F} (hΓ : IsMaxConsistent O proves Γ)
    {ψ : F} (hnbox : box ψ ∉ Γ) :
    ∃ Δ : Set F, IsMaxConsistent O proves Δ ∧ BoxEquiv box Γ Δ ∧ ψ ∉ Δ := by
  have hcons : Consistent O proves (insert (O.neg ψ) (boxSet box Γ)) := by
    by_contra hinc
    obtain ⟨l, hl, hp⟩ := hC.not_consistent_insert_iff.mp hinc
    have hhp : proves (chainImp O.imp l ψ) :=
      hC.proves_of_imp₁ hp fun ν hch ↦ by
        rw [hC.evalBool_chainImp] at hch ⊢
        intro hmem
        have hnn := hch hmem
        rw [hC.evalBool_neg_eq_true_iff] at hnn
        have h1 : O.evalBool ν (O.neg ψ) ≠ true := hnn
        rw [hC.evalBool_neg] at h1
        cases hψ : O.evalBool ν ψ <;> simp_all
    cases l with
    | nil =>
      exact hnbox (hC.mem_of_proves hΓ (hB.nec_box (by simpa [chainImp_nil] using hhp)))
    | cons β₀ bs =>
      have hbox_conj : box (conjNonempty O.and β₀ bs) ∈ Γ :=
        hB.box_conjNonempty_mem hC hΓ β₀ bs (hl β₀ (by simp)) fun z hz ↦ hl z (by simp [hz])
      exact hnbox (hB.box_mp_mem hC hΓ (hC.proves_conjNonempty_imp hhp) hbox_conj)
  obtain ⟨Δ, hsub, hΔ⟩ := IsClassicalCalc.lindenbaum hcons
  exact ⟨Δ, hΔ, fun χ hχ ↦ hsub (Set.mem_insert_of_mem _ hχ),
    (hC.mem_neg_iff hΔ ψ).mp (hsub (Set.mem_insert _ _))⟩

/-- Extracts a finite list `l` from `S` whose `chainImp` into `¬α` becomes boxed in `Γ` whenever
`insert α (Γ[□] ∪ S)` is inconsistent. -/
theorem box_imp_of_not_consistent_insert_union (hC : IsClassicalCalc O proves)
    (hB : IsS5BoxCalc O proves box) {Γ S : Set F} (hΓ : IsMaxConsistent O proves Γ)
    {α : F} (hinc : ¬ Consistent O proves (insert α (boxSet box Γ ∪ S))) :
    ∃ l : List F, (∀ χ ∈ l, χ ∈ S) ∧ box (chainImp O.imp l (O.neg α)) ∈ Γ := by
  classical
  obtain ⟨l₀, hl₀, hp⟩ := hC.not_consistent_insert_iff.mp hinc
  let l_box := l₀.filter (fun χ ↦ decide (χ ∈ boxSet box Γ))
  let l_S := l₀.filter (fun χ ↦ decide (χ ∉ boxSet box Γ))
  have hl_box : ∀ β ∈ l_box, box β ∈ Γ := fun β hβ ↦ by
    simp only [l_box, List.mem_filter, decide_eq_true_eq] at hβ; exact hβ.2
  have hl_S : ∀ χ ∈ l_S, χ ∈ S := fun χ hχ ↦ by
    simp only [l_S, List.mem_filter, decide_eq_true_eq] at hχ
    exact (hl₀ χ hχ.1).resolve_left hχ.2
  have hsplit : proves (chainImp O.imp l_box (chainImp O.imp l_S (O.neg α))) :=
    hC.proves_of_imp₁ hp fun ν h0 ↦ by
      rw [hC.evalBool_chainImp] at h0 ⊢
      intro h1
      rw [hC.evalBool_chainImp]
      intro h2
      refine h0 fun χ hχ ↦ ?_
      by_cases hmem : χ ∈ boxSet box Γ
      · exact h1 χ (List.mem_filter.mpr ⟨hχ, decide_eq_true hmem⟩)
      · exact h2 χ (List.mem_filter.mpr ⟨hχ, decide_eq_true hmem⟩)
  refine ⟨l_S, hl_S, ?_⟩
  rcases hlb : l_box with _ | ⟨β₀, bs⟩
  · rw [hlb, chainImp_nil] at hsplit
    exact hC.mem_of_proves hΓ (hB.nec_box hsplit)
  · rw [hlb] at hsplit hl_box
    have hbox_conj : box (conjNonempty O.and β₀ bs) ∈ Γ :=
      hB.box_conjNonempty_mem hC hΓ β₀ bs (hl_box β₀ (by simp))
        fun y hy ↦ hl_box y (by simp [hy])
    exact hB.box_mp_mem hC hΓ (hC.proves_conjNonempty_imp hsplit) hbox_conj

end IsS5BoxCalc

end S5BoxCalc

end Papers.arxiv_2603_09569
