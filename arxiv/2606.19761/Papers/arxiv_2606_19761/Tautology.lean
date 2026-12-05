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

/-!
# Propositional Tautologies for Hybrid Logic $L(\forall)$

Defines Boolean propositional valuations `Eval N` treating non-implicational / non-falsum formulas
as propositional atoms, the `Tautology` predicate, closure under nominal substitution, and the
complete suite of classical propositional tautologies used throughout the Hilbert proof system.

## Main declarations

- `Papers.arxiv_2606_19761.Eval`, `Tautology`: Boolean propositional evaluations and validity.
- `Papers.arxiv_2606_19761.tautology_nom_subst`: tautologies are closed under nominal
  substitution.
- `Papers.arxiv_2606_19761.hs_taut`, `ax_1`, `neg_intro`, `conj_intro`, `conj_intro_hs`,
  `iff_intro`, `iff_elim_l`, `iff_elim_r`, `iff_rw`, `iff_imp`, `disj_intro_l`, `disj_intro_r`,
  `disj_elim`, `mp_help`, and companion classical tautology lemmas.

## Source correspondence

- `arxiv_with_code.tex` (§1.6 Step B: propositional tautology
  obligations; §2 Background: Hilbert proof system).
- `lean-listings/Hybrid-Tautology.lean`: complete module translation.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_19761

/-- Boolean propositional evaluation on `Form N` respecting `⊥` and `⟶`. -/
structure Eval (N : Set ℕ) where
  /-- Assignment of truth values to formulas. -/
  f : Form N → Bool
  /-- Falsum evaluates to `false`. -/
  p1 : f ⊥ = false
  /-- Material implication matches classical Boolean implication. -/
  p2 : ∀ φ ψ : Form N, (f (φ ⟶ ψ) = true) ↔ (¬(f φ) = true ∨ (f ψ) = true)

/-- A formula `φ : Form N` is a propositional tautology if every `Eval N` assigns it `true`. -/
def Tautology {N : Set ℕ} (φ : Form N) : Prop := ∀ e : Eval N, e.f φ = true

/-- Definitional expansion of `Tautology`. -/
lemma tautology_def {N : Set ℕ} (φ : Form N) :
    Tautology φ = ∀ e : Eval N, e.f φ = true := rfl

/-- Tautologies are preserved under nominal substitution. -/
theorem tautology_nom_subst {N : Set ℕ} {φ : Form N} (h : Tautology φ) (new old : NOM N) :
    Tautology (φ[new // old]) := by
  intro e
  let f : Form N → Bool := fun ψ ↦ e.f (ψ[new // old])
  have p1 : f ⊥ = false := by simp only [f, nom_subst_nom_bttm, e.p1]
  have p2 : ∀ ψ χ, f (ψ ⟶ χ) = true ↔ (¬ f ψ = true ∨ f χ = true) := by
    intro ψ χ
    change e.f ((ψ ⟶ χ)[new // old]) = true ↔ _
    simp only [nom_subst_nom_impl, f]
    exact e.p2 (ψ[new // old]) (χ[new // old])
  exact h ⟨f, p1, p2⟩

/-- Evaluation of negated formula being `false` iff the body evaluates to `true`. -/
theorem e_dn {N : Set ℕ} {e : Eval N} {φ : Form N} : e.f (∼φ) = false ↔ e.f φ = true := by
  rw [Form.neg_def, ← Bool.not_eq_true, e.p2, e.p1]
  simp [Bool.not_eq_true]

/-- Evaluation of negated formula being `true` iff the body evaluates to `false`. -/
theorem e_neg {N : Set ℕ} {e : Eval N} {φ : Form N} : e.f (∼φ) = true ↔ e.f φ = false := by
  have c := not_congr (@e_dn N e φ)
  rw [Bool.not_eq_false, Bool.not_eq_true] at c
  exact c

/-- Evaluation of conjunction `φ ⋀ ψ`. -/
theorem e_conj {N : Set ℕ} {e : Eval N} {φ ψ : Form N} :
    e.f (φ ⋀ ψ) = true ↔ (e.f φ = true ∧ e.f ψ = true) := by
  rw [Form.conj_def, ← Bool.not_eq_false, e_dn, e.p2, not_or, not_not, Bool.not_eq_true, e_dn]

/-- Evaluation of disjunction `φ ⋁ ψ`. -/
theorem e_disj {N : Set ℕ} {e : Eval N} {φ ψ : Form N} :
    e.f (φ ⋁ ψ) = true ↔ (e.f φ = true ∨ e.f ψ = true) := by
  rw [Form.disj_def, e.p2, Bool.not_eq_true, e_dn]

/-- Evaluation of implication `φ ⟶ ψ`. -/
theorem e_impl {N : Set ℕ} {e : Eval N} {φ ψ : Form N} :
    e.f (φ ⟶ ψ) = true ↔ (e.f φ = true → e.f ψ = true) := by
  simp only [e.p2, imp_iff_not_or]

section Tautologies

variable {N : Set ℕ} {φ ψ χ τ a b : Form N}

/-- Hypothetical syllogism tautology. -/
theorem hs_taut : Tautology ((φ ⟶ ψ) ⟶ (ψ ⟶ χ) ⟶ (φ ⟶ χ)) := by
  intro e
  simp only [e_impl]
  tauto

/-- Weakening / K-axiom tautology `φ ⟶ ψ ⟶ φ`. -/
theorem ax_1 : Tautology (φ ⟶ ψ ⟶ φ) := by
  intro e
  simp only [e_impl]
  tauto

/-- Equivalence between `φ ⟶ ∼ψ` and `∼(φ ⋀ ψ)`. -/
theorem neg_conj : Tautology ((φ ⟶ ∼ψ) ⟷ ∼(φ ⋀ ψ)) := by
  intro e
  rw [Form.iff_def]
  simp only [e_conj, e_impl, e_neg, ← Bool.not_eq_true]
  tauto

/-- Contrapositive tautology `(φ ⟶ ψ) ⟶ (∼ψ ⟶ ∼φ)`. -/
theorem contrapositive : Tautology ((φ ⟶ ψ) ⟶ (∼ψ ⟶ ∼φ)) := by
  intro e
  simp only [e_impl, e_neg, ← Bool.not_eq_true]
  tauto

/-- Converse contrapositive tautology `(∼ψ ⟶ ∼φ) ⟶ (φ ⟶ ψ)`. -/
theorem contrapositive' : Tautology ((∼ψ ⟶ ∼φ) ⟶ (φ ⟶ ψ)) := by
  intro e
  simp only [e_impl, e_neg, ← Bool.not_eq_true]
  tauto

/-- Negation introduction tautology `(φ ⟶ ψ) ⟶ (φ ⟶ ∼ψ) ⟶ ∼φ`. -/
theorem neg_intro : Tautology ((φ ⟶ ψ) ⟶ (φ ⟶ ∼ψ) ⟶ ∼φ) := by
  intro e
  simp only [e_impl, e_neg, ← Bool.not_eq_true]
  tauto

/-- Reflexivity of implication `φ ⟶ φ`. -/
theorem imp_refl : Tautology (φ ⟶ φ) := by
  intro e
  simp only [e_impl]
  tauto

/-- Negated implication equivalence `∼(φ ⟶ ψ) ⟷ (φ ⋀ ∼ψ)`. -/
theorem imp_neg : Tautology (∼(φ ⟶ ψ) ⟷ (φ ⋀ ∼ψ)) := by
  intro e
  rw [Form.iff_def]
  simp only [e_conj, e_neg, e_impl, ← Bool.not_eq_true]
  tauto

/-- Double-negation elimination `∼∼φ ⟶ φ`. -/
theorem dne : Tautology (∼∼φ ⟶ φ) := by
  intro e
  simp only [e_impl, e_neg, ← Bool.not_eq_true]
  tauto

/-- Double-negation introduction `φ ⟶ ∼∼φ`. -/
theorem dni : Tautology (φ ⟶ ∼∼φ) := by
  intro e
  simp only [e_impl, e_neg, ← Bool.not_eq_true]
  tauto

/-- Double-negation equivalence `φ ⟷ ∼∼φ`. -/
theorem dn : Tautology (φ ⟷ ∼∼φ) := by
  intro e
  rw [Form.iff_def, e_conj]
  exact ⟨dni e, dne e⟩

/-- Conjunction introduction `φ ⟶ ψ ⟶ (φ ⋀ ψ)`. -/
theorem conj_intro : Tautology (φ ⟶ ψ ⟶ (φ ⋀ ψ)) := by
  intro e
  simp only [e_impl, e_conj]
  tauto

/-- Paired implication conjunction `(φ ⟶ ψ) ⟶ (φ ⟶ χ) ⟶ (φ ⟶ (ψ ⋀ χ))`. -/
theorem conj_intro_hs : Tautology ((φ ⟶ ψ) ⟶ (φ ⟶ χ) ⟶ (φ ⟶ (ψ ⋀ χ))) := by
  intro e
  simp only [e_impl, e_conj]
  tauto

/-- Left conjunction elimination `(φ ⋀ ψ) ⟶ φ`. -/
theorem conj_elim_l : Tautology ((φ ⋀ ψ) ⟶ φ) := by
  intro e
  simp only [e_impl, e_conj]
  tauto

/-- Right conjunction elimination `(φ ⋀ ψ) ⟶ ψ`. -/
theorem conj_elim_r : Tautology ((φ ⋀ ψ) ⟶ ψ) := by
  intro e
  simp only [e_impl, e_conj]
  tauto

/-- Conjunction commutativity `(φ ⋀ ψ) ⟶ (ψ ⋀ φ)`. -/
theorem conj_comm_t : Tautology ((φ ⋀ ψ) ⟶ (ψ ⋀ φ)) := by
  intro e
  simp only [e_impl, e_conj]
  tauto

/-- Negated conjunction commutativity `∼(φ ⋀ ψ) ⟶ ∼(ψ ⋀ φ)`. -/
theorem conj_comm_t' : Tautology (∼(φ ⋀ ψ) ⟶ ∼(ψ ⋀ φ)) := by
  intro e
  simp only [e_impl, e_neg, ← Bool.not_eq_true, e_conj]
  tauto

/-- Biconditional introduction `(φ ⟶ ψ) ⟶ (ψ ⟶ φ) ⟶ (φ ⟷ ψ)`. -/
theorem iff_intro : Tautology ((φ ⟶ ψ) ⟶ (ψ ⟶ φ) ⟶ (φ ⟷ ψ)) := by
  intro e
  rw [Form.iff_def]
  simp only [e_impl, e_conj]
  tauto

/-- Left projection of biconditional `(φ ⟷ ψ) ⟶ (φ ⟶ ψ)`. -/
theorem iff_elim_l : Tautology ((φ ⟷ ψ) ⟶ (φ ⟶ ψ)) := by
  intro e
  rw [Form.iff_def]
  simp only [e_impl, e_conj]
  tauto

/-- Right projection of biconditional `(φ ⟷ ψ) ⟶ (ψ ⟶ φ)`. -/
theorem iff_elim_r : Tautology ((φ ⟷ ψ) ⟶ (ψ ⟶ φ)) := by
  intro e
  rw [Form.iff_def]
  simp only [e_impl, e_conj]
  tauto

/-- Transitivity of biconditional `(φ ⟷ ψ) ⟶ (ψ ⟷ χ) ⟶ (φ ⟷ χ)`. -/
theorem iff_rw : Tautology ((φ ⟷ ψ) ⟶ (ψ ⟷ χ) ⟶ (φ ⟷ χ)) := by
  intro e
  rw [Form.iff_def, Form.iff_def, Form.iff_def]
  simp only [e_impl, e_conj]
  tauto

/-- Congruence of biconditional over implication. -/
theorem iff_imp : Tautology ((φ ⟷ ψ) ⟶ (χ ⟷ τ) ⟶ ((φ ⟶ χ) ⟷ (ψ ⟶ τ))) := by
  intro e
  rw [Form.iff_def, Form.iff_def, Form.iff_def]
  simp only [e_impl, e_conj]
  tauto

/-- Forward projection of a tautological biconditional. -/
theorem taut_iff_mp (h : Tautology (φ ⟷ ψ)) : Tautology (φ ⟶ ψ) := by
  rw [Form.iff_def] at h
  intro e
  have he := h e
  rw [e_conj] at he
  exact he.left

/-- Backward projection of a tautological biconditional. -/
theorem taut_iff_mpr (h : Tautology (φ ⟷ ψ)) : Tautology (ψ ⟶ φ) := by
  rw [Form.iff_def] at h
  intro e
  have he := h e
  rw [e_conj] at he
  exact he.right

/-- Left disjunction introduction `φ ⟶ (φ ⋁ ψ)`. -/
theorem disj_intro_l : Tautology (φ ⟶ (φ ⋁ ψ)) := by
  intro e
  simp only [e_impl, e_disj]
  tauto

/-- Right disjunction introduction `φ ⟶ (ψ ⋁ φ)`. -/
theorem disj_intro_r : Tautology (φ ⟶ (ψ ⋁ φ)) := by
  intro e
  simp only [e_impl, e_disj]
  tauto

/-- Disjunction elimination `(φ ⋁ ψ) ⟶ (φ ⟶ χ) ⟶ (ψ ⟶ χ) ⟶ χ`. -/
theorem disj_elim : Tautology ((φ ⋁ ψ) ⟶ (φ ⟶ χ) ⟶ (ψ ⟶ χ) ⟶ χ) := by
  intro e
  simp only [e_impl, e_disj]
  tauto

/-- Contraction of repeated antecedents `(χ ⟶ ψ ⟶ ψ ⟶ φ) ⟶ (χ ⟶ ψ ⟶ φ)`. -/
theorem idem : Tautology ((χ ⟶ ψ ⟶ ψ ⟶ φ) ⟶ (χ ⟶ ψ ⟶ φ)) := by
  intro e
  simp only [e_impl]
  tauto

/-- Exportation `((φ ⋀ ψ) ⟶ χ) ⟶ (φ ⟶ ψ ⟶ χ)`. -/
theorem exp : Tautology (((φ ⋀ ψ) ⟶ χ) ⟶ (φ ⟶ ψ ⟶ χ)) := by
  intro e
  simp only [e_impl, e_conj]
  tauto

/-- Importation `(φ ⟶ ψ ⟶ χ) ⟶ ((φ ⋀ ψ) ⟶ χ)`. -/
theorem imp : Tautology ((φ ⟶ ψ ⟶ χ) ⟶ ((φ ⋀ ψ)) ⟶ χ) := by
  intro e
  simp only [e_impl, e_conj]
  tauto

/-- Import-export equivalence `((φ ⋀ ψ) ⟶ χ) ⟷ (φ ⟶ ψ ⟶ χ)`. -/
theorem impexp : Tautology (((φ ⋀ ψ) ⟶ χ) ⟷ (φ ⟶ ψ ⟶ χ)) := by
  intro e
  rw [Form.iff_def, e_conj]
  exact ⟨exp e, imp e⟩

/-- Exchange of two antecedents `(φ ⟶ (ψ ⟶ χ)) ⟶ (ψ ⟶ (φ ⟶ χ))`. -/
theorem com12 : Tautology ((φ ⟶ (ψ ⟶ χ)) ⟶ (ψ ⟶ (φ ⟶ χ))) := by
  intro e
  simp only [e_impl]
  intro h1 h2 h3
  exact h1 h3 h2

/-- Context modus ponens helper `(a ⟶ (φ ⟶ ψ)) ⟶ ((b ⟶ φ) ⟶ (a ⟶ b ⟶ ψ))`. -/
theorem mp_help : Tautology ((a ⟶ (φ ⟶ ψ)) ⟶ ((b ⟶ φ) ⟶ (a ⟶ b ⟶ ψ))) := by
  intro e
  simp only [e_impl]
  tauto

/-- Variant of a Boolean evaluation swapping a nominal for a state variable. -/
def Eval.nom_variant (e e' : Eval N) (i : NOM N) (x : SVAR) : Prop :=
  e'.f = fun φ : Form N ↦ if φ = i then e.f x else e.f φ

/-- Negation congruence for biconditionals `(φ ⟷ ψ) ⟷ (∼φ ⟷ ∼ψ)`. -/
theorem iff_not : Tautology ((φ ⟷ ψ) ⟷ (∼φ ⟷ ∼ψ)) := by
  intro e
  rw [Form.iff_def, Form.iff_def, Form.iff_def]
  simp only [e_conj, e_neg, e_impl, ← Bool.not_eq_true]
  tauto

/-- Modus ponens elimination of a known tautology `(φ ⟶ ψ) ⟶ ψ`. -/
theorem imp_taut (h : Tautology φ) : Tautology ((φ ⟶ ψ) ⟶ ψ) := by
  intro e
  have he := h e
  simp only [e_impl]
  intro himp
  exact himp he

end Tautologies

end Papers.arxiv_2606_19761
