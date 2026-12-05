module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Warren Ericson, "Finishing Oltean's
   Completeness Proof in Lean 4 for Hybrid Logic $L(\forall)$", arXiv:2606.19761 (v1),
   https://arxiv.org/abs/2606.19761v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_19761.Form
public import Papers.arxiv_2606_19761.Tautology

/-!
# List Subtype Utilities and Conjunction Inclusion Helpers for Hybrid Logic $L(\forall)$

Defines list utilities over formula subsets `Γ : Set (Form N)` used in the deduction theorem and
Lindenbaum extension: empty-list collapse `empty_list`, weighted formula-list maximum
`List.max_form` with maximality `List.max_is_max`, subtype-free membership and filtering (`elem'`,
`filter'`), list subtype conversions (`list_convert_general`, `list_convert`, `list_convert_rev`),
conjunction preservation across set inclusions (`conj_incl_general`, `conj_incl`, `conj_incl_rev`,
`conj_incl_linden`), and the propositional deduction helper `deduction_helper`.

## Main declarations

- `Papers.arxiv_2606_19761.empty_list`: any list over `{x : Form N | False}` is empty.
- `Papers.arxiv_2606_19761.List.max_form`, `List.max_is_max`: maximum of a `Form N → ℕ` weight
  over a list of formulas in `Γ`.
- `Papers.arxiv_2606_19761.filter'`, `elem'`, `filter'_filters`, `filter'_doesnt_filter`:
  decidable formula removal and membership on `List Γ`.
- `Papers.arxiv_2606_19761.list_convert_general`, `list_convert`, `list_convert_rev`:
  subtype conversions for formula lists under set inclusion and singleton removal.
- `Papers.arxiv_2606_19761.conj_incl_general`, `conj_incl`, `conj_incl_rev`, `conj_incl_linden`:
  preservation of `conjunction` under subtype conversions.
- `Papers.arxiv_2606_19761.conj_idempotent`, `conj_helper`, `deduction_helper`: tautology and
  conjunction-reordering lemmas supporting the deduction theorem.

## Source correspondence

- `arxiv_with_code.tex` (§2 Background: `ListUtils`, Appendix
  listing `Hybrid/ListUtils.lean`).
- `lean-listings/Hybrid-ListUtils.lean`: complete module translation.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_19761

/-- Any list of formulas drawn from the empty predicate `{_x : Form N | False}` is empty. -/
theorem empty_list {N : Set ℕ} (L : List {_x : Form N | False}) : L = [] := by
  match L with
  | [] => rfl
  | h :: _ => exact h.2.elim

/-- Maximum of a `Form N → ℕ` weight function over a list of formulas in `Γ` (defaulting to
`f ⊥` on the empty list). -/
def List.max_form {N : Set ℕ} {Γ : Set (Form N)} : List Γ → (Form N → ℕ) → ℕ
  | .nil, f => f ⊥
  | .cons h t, f =>
      if f h > List.max_form t f then f h else List.max_form t f

/-- Empty-list clause for `List.max_form`. -/
@[simp] theorem List.max_form_nil {N : Set ℕ} {Γ : Set (Form N)} (f : Form N → ℕ) :
    List.max_form ([] : List Γ) f = f ⊥ := rfl

/-- Cons clause for `List.max_form`. -/
@[simp] theorem List.max_form_cons {N : Set ℕ} {Γ : Set (Form N)} (h : Γ) (t : List Γ)
    (f : Form N → ℕ) :
    List.max_form (h :: t) f =
      if f h > List.max_form t f then f h else List.max_form t f := rfl

/-- Every element of `L` has weight at most `List.max_form L f`. -/
theorem List.max_is_max {N : Set ℕ} {Γ : Set (Form N)} (L : List Γ) (f : Form N → ℕ) :
    ∀ φ, φ ∈ L → f φ ≤ List.max_form L f := by
  intro φ in_list
  induction L with
  | nil => contradiction
  | cons h t ih =>
      simp only [_root_.List.mem_cons] at in_list
      rcases in_list with hyp | hyp
      · rw [hyp, List.max_form_cons]
        split_ifs with hc
        · exact Nat.le_refl _
        · exact Nat.le_of_not_lt hc
      · rw [List.max_form_cons]
        have ih' := ih hyp
        split_ifs with hc
        · exact Nat.le_trans ih' (Nat.le_of_lt hc)
        · exact ih'

/-- Remove all occurrences of formula `φ` from a list of formulas in `Γ`. -/
def filter' {N : Set ℕ} {Γ : Set (Form N)} : List Γ → Form N → List Γ
  | [], _ => []
  | h :: t, φ =>
      match h.val == φ with
      | true => filter' t φ
      | false => h :: filter' t φ

/-- Empty-list clause for `filter'`. -/
@[simp] theorem filter'_nil {N : Set ℕ} {Γ : Set (Form N)} (φ : Form N) :
    filter' ([] : List Γ) φ = [] := rfl

/-- Cons clause for `filter'`. -/
@[simp] theorem filter'_cons {N : Set ℕ} {Γ : Set (Form N)} (h : Γ) (t : List Γ) (φ : Form N) :
    filter' (h :: t) φ =
      match h.val == φ with
      | true => filter' t φ
      | false => h :: filter' t φ := rfl

/-- Boolean membership test for a formula `φ : Form N` in a list of formulas drawn from `Γ`. -/
def elem' {N : Set ℕ} {Γ : Set (Form N)} : List Γ → Form N → Bool
  | [], _ => false
  | h :: t, φ =>
      match h.val == φ with
      | true => true
      | false => elem' t φ

/-- Empty-list clause for `elem'`. -/
@[simp] theorem elem'_nil {N : Set ℕ} {Γ : Set (Form N)} (φ : Form N) :
    elem' ([] : List Γ) φ = false := rfl

/-- Cons clause for `elem'`. -/
@[simp] theorem elem'_cons {N : Set ℕ} {Γ : Set (Form N)} (h : Γ) (t : List Γ) (φ : Form N) :
    elem' (h :: t) φ =
      match h.val == φ with
      | true => true
      | false => elem' t φ := rfl

/-- Filtering out `φ` removes all occurrences of `φ` as detected by `elem'`. -/
theorem filter'_filters {N : Set ℕ} {Γ : Set (Form N)} {φ : Form N} {L : List ↑(Γ ∪ {φ})} :
    ¬elem' (filter' L φ) φ := by
  induction L with
  | nil => simp only [filter'_nil, elem'_nil, Bool.false_eq_true, not_false_eq_true]
  | cons h t ih =>
      cases c : h.val == φ
      · simp only [filter'_cons, c, elem'_cons]
        exact ih
      · simp only [filter'_cons, c]
        exact ih

/-- If `φ` does not occur in `L`, then `filter' L φ` returns `L` unchanged. -/
theorem filter'_doesnt_filter {N : Set ℕ} {Γ : Set (Form N)} {L : List Γ} {φ : Form N}
    (hyp : ¬elem' L φ) : filter' L φ = L := by
  induction L with
  | nil => simp only [filter'_nil]
  | cons h t ih =>
      cases c : h.val == φ
      · simp only [elem'_cons, c] at hyp
        simp only [filter'_cons, c, ih hyp]
      · simp only [elem'_cons, c] at hyp
        contradiction

/-- Convert a list of formulas in `Γ` to a list of formulas in `Δ` using `Γ ⊆ Δ`. -/
def list_convert_general {N : Set ℕ} {Γ Δ : Set (Form N)} (h_incl : Γ ⊆ Δ) (L : List Γ) :
    List Δ :=
  match L with
  | [] => []
  | h :: t => ⟨h.val, h_incl h.prop⟩ :: list_convert_general h_incl t

/-- Empty-list clause for `list_convert_general`. -/
@[simp] theorem list_convert_general_nil {N : Set ℕ} {Γ Δ : Set (Form N)} (h_incl : Γ ⊆ Δ) :
    list_convert_general h_incl [] = [] := rfl

/-- Cons clause for `list_convert_general`. -/
@[simp] theorem list_convert_general_cons {N : Set ℕ} {Γ Δ : Set (Form N)} (h_incl : Γ ⊆ Δ)
    (h : Γ) (t : List Γ) :
    list_convert_general h_incl (h :: t) =
      ⟨h.val, h_incl h.prop⟩ :: list_convert_general h_incl t := rfl

/-- Conjunction over `Γ` equals conjunction over `Δ` along `list_convert_general`. -/
theorem conj_incl_general {N : Set ℕ} {Γ Δ : Set (Form N)} (h_incl : Γ ⊆ Δ) (L : List Γ) :
    conjunction Γ L = conjunction Δ (list_convert_general h_incl L) := by
  induction L with
  | nil => simp only [list_convert_general_nil, conjunction_nil]
  | cons h t ih =>
      simp only [list_convert_general_cons, conjunction_cons]
      rw [ih]

/-- Convert a list of formulas in `Γ` to a list of formulas in `Γ ∪ {ψ}`. -/
def list_convert {N : Set ℕ} {Γ : Set (Form N)} {ψ : Form N} (L : List Γ) : List ↑(Γ ∪ {ψ}) :=
  list_convert_general Set.subset_union_left L

/-- Definitional expansion of `list_convert` in terms of `list_convert_general`. -/
@[simp] theorem list_convert_def {N : Set ℕ} {Γ : Set (Form N)} {ψ : Form N} (L : List Γ) :
    list_convert (ψ := ψ) L = list_convert_general Set.subset_union_left L := rfl

/-- Conjunction over `Γ` equals conjunction over `Γ ∪ {ψ}` along `list_convert`. -/
theorem conj_incl {N : Set ℕ} {Γ : Set (Form N)} {ψ : Form N} (L : List Γ) :
    conjunction Γ L = conjunction (Γ ∪ {ψ}) (list_convert L) :=
  conj_incl_general Set.subset_union_left L

universe u

/-- Membership in `Γ ∪ {ψ}` together with `φ ≠ ψ` implies membership in `Γ`. -/
theorem help {α : Type u} {Γ : Set α} {φ ψ : α} (h1 : φ ∈ Γ ∪ {ψ}) (h2 : φ ≠ ψ) : φ ∈ Γ := by
  simp only [Set.mem_union, Set.mem_singleton_iff, h2, or_false] at h1
  exact h1

/-- If `a` does not occur in `h :: t`, then `a` does not occur in `t`. -/
theorem help2 {N : Set ℕ} {Γ : Set (Form N)} {h : Γ} {a : Form N} {t : List Γ} :
    elem' (h :: t) a = false → elem' t a = false := by
  intro hyp
  cases c : h.val == a
  · simp only [elem'_cons, c] at hyp
    exact hyp
  · simp only [elem'_cons, c] at hyp
    contradiction

/-- Convert a list of formulas in `Γ ∪ {ψ}` avoiding `ψ` into a list of formulas in `Γ`. -/
def list_convert_rev {N : Set ℕ} {Γ : Set (Form N)} {ψ : Form N}
    (L : List ↑(Γ ∪ {ψ})) (hyp : elem' L ψ = false) : List Γ :=
  match L with
  | [] => []
  | h :: t =>
      dite (ψ = h.val)
        (fun _ ↦ list_convert_rev t (help2 hyp))
        (fun neq ↦ ⟨h.val, help h.prop (Ne.symm neq)⟩ :: list_convert_rev t (help2 hyp))

/-- Empty-list clause for `list_convert_rev`. -/
@[simp] theorem list_convert_rev_nil {N : Set ℕ} {Γ : Set (Form N)} {ψ : Form N}
    (hyp : elem' ([] : List ↑(Γ ∪ {ψ})) ψ = false) :
    list_convert_rev ([] : List ↑(Γ ∪ {ψ})) hyp = [] := rfl

/-- Cons clause for `list_convert_rev`. -/
@[simp] theorem list_convert_rev_cons {N : Set ℕ} {Γ : Set (Form N)} {ψ : Form N}
    (h : ↑(Γ ∪ {ψ})) (t : List ↑(Γ ∪ {ψ}))
    (hyp : elem' (h :: t) ψ = false) :
    list_convert_rev (h :: t) hyp =
      dite (ψ = h.val)
        (fun _ ↦ list_convert_rev t (help2 hyp))
        (fun neq ↦ ⟨h.val, help h.prop (Ne.symm neq)⟩ :: list_convert_rev t (help2 hyp)) := rfl

/-- Conjunction over `Γ ∪ {ψ}` of a list avoiding `ψ` equals conjunction over `Γ` along
`list_convert_rev`. -/
theorem conj_incl_rev {N : Set ℕ} {Γ : Set (Form N)} {ψ : Form N}
    (L : List ↑(Γ ∪ {ψ})) (hyp : elem' L ψ = false) :
    conjunction (Γ ∪ {ψ}) L = conjunction Γ (list_convert_rev L hyp) := by
  induction L with
  | nil => simp only [list_convert_rev_nil, conjunction_nil]
  | cons h t ih =>
      by_cases eq : ψ = h.val
      · have beq : (h.val == ψ) = true := beq_iff_eq.mpr eq.symm
        simp only [elem'_cons, beq] at hyp
        contradiction
      · rw [list_convert_rev_cons]
        split_ifs
        simp only [conjunction_cons]
        rw [ih (help2 hyp)]

/-- A conjunction over `Γ` whose elements all belong to `Δ` is also a conjunction over `Δ`. -/
theorem conj_incl_linden {N : Set ℕ} {Γ Δ : Set (Form N)} (L : List Γ)
    (hyp : {↑φ | φ ∈ L} ⊆ Δ) :
    ∃ L' : List Δ, conjunction Γ L = conjunction Δ L' := by
  induction L with
  | nil =>
      refine ⟨[], ?_⟩
      simp only [conjunction_nil]
  | cons h t ih =>
      have h_sub : {x | ∃ φ, φ ∈ t ∧ ↑φ = x} ⊆ Δ := by
        intro x x_mem
        rcases x_mem with ⟨φ, a, b⟩
        exact hyp ⟨φ, _root_.List.mem_cons_of_mem h a, b⟩
      obtain ⟨L'', h_conj⟩ := ih h_sub
      have h_mem : (h : Form N) ∈ Δ := hyp ⟨h, _root_.List.mem_cons_self, rfl⟩
      let h_d : Δ := ⟨h.val, h_mem⟩
      refine ⟨h_d :: L'', ?_⟩
      simp only [conjunction_cons, h_conj]
      rfl

/-- Appending an element `φ` already occurring in `L` leaves propositional evaluation of
`conjunction Γ L` unchanged. -/
theorem conj_idempotent {N : Set ℕ} {e : Eval N} {Γ : Set (Form N)} {L : List Γ}
    {φ : Form N} (hyp : elem' L φ) :
    e.f (conjunction Γ L) ∧ e.f φ ↔ e.f (conjunction Γ L) := by
  induction L with
  | nil =>
      simp only [elem'_nil, Bool.false_eq_true] at hyp
  | cons h t ih =>
      by_cases eq : h.val == φ
      · have h_eq : h.val = φ := beq_iff_eq.mp eq
        simp only [conjunction_cons, e_conj, h_eq]
        tauto
      · have h_false : (h.val == φ) = false := Bool.eq_false_of_ne_true eq
        simp only [elem'_cons, h_false] at hyp
        have ih' := ih hyp
        simp only [conjunction_cons, e_conj] at ih' ⊢
        tauto

/-- Evaluating `conjunction Γ (filter' L φ) ⋀ φ` is equivalent to evaluating `conjunction Γ L`
whenever `φ` occurs in `L`. -/
theorem conj_helper {N : Set ℕ} {e : Eval N} {Γ : Set (Form N)} {L : List Γ}
    {φ : Form N} (hyp : elem' L φ) :
    e.f (conjunction Γ (filter' L φ) ⋀ φ) = true ↔ e.f (conjunction Γ L) = true := by
  induction L with
  | nil =>
      simp only [elem'_nil, Bool.false_eq_true] at hyp
  | cons h t ih =>
      by_cases eq : h.val == φ
      · have h_eq : h.val = φ := beq_iff_eq.mp eq
        simp only [filter'_cons, eq, conjunction_cons]
        rw [h_eq]
        by_cases phi_in_t : elem' t φ
        · have ih' := ih phi_in_t
          rw [e_conj] at ih' ⊢
          rw [e_conj]
          tauto
        · have hf : filter' t φ = t := filter'_doesnt_filter phi_in_t
          rw [hf, e_conj, e_conj, and_comm]
      · have h_false : (h.val == φ) = false := Bool.eq_false_of_ne_true eq
        simp only [elem'_cons, h_false] at hyp
        have ih' := ih hyp
        simp only [filter'_cons, h_false, conjunction_cons, e_conj] at ih' ⊢
        tauto

/-- Propositional tautology shuffling an occurring premise `φ` out of `conjunction Γ L` via
`filter' L φ`, used in the syntactic deduction theorem. -/
theorem deduction_helper {N : Set ℕ} {Γ : Set (Form N)} (L : List Γ) (φ ψ : Form N)
    (h : elem' L φ) :
    Tautology ((conjunction Γ L ⟶ ψ) ⟶ (conjunction Γ (filter' L φ) ⟶ φ ⟶ ψ)) := by
  intro e
  rw [e_impl, e_impl, e_impl, e_impl]
  intro h1 h2 h3
  have l1 := e_conj.mpr ⟨h2, h3⟩
  rw [conj_helper h] at l1
  exact h1 l1

end Papers.arxiv_2606_19761
