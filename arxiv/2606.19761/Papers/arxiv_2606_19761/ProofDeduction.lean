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

public import Papers.arxiv_2606_19761.Util
public import Papers.arxiv_2606_19761.Form
public import Papers.arxiv_2606_19761.Tautology
public import Papers.arxiv_2606_19761.Proof
public import Papers.arxiv_2606_19761.VarSubstitutions
public import Papers.arxiv_2606_19761.ListUtils

/-!
# Derived Proof Rules, Alpha-Renaming, and the Deduction Theorem for Hybrid Logic $L(\forall)$

Formalizes basic derived rules for the Hilbert calculus `Proof` and syntactic consequence `Γ ⊢ φ`,
including biconditional projections (`iff_mp`, `iff_mpr`), hypothetical syllogism (`hs`),
capture-avoiding alpha-renaming of bound state variables (`rename_bound`, `rename_bound_ex`), the
syntactic deduction theorem (`Deduction`), monotonicity (`increasing_consequence`), equivalence of
empty-context consequence with theoremhood (`Γ_empty`, `Γ_theorem`, `Γ_theorem_rev`,
`Γ_theorem_iff`), and derived propositional and universal introduction rules in context.

## Main declarations

- `Papers.arxiv_2606_19761.Proof.iff_mp`, `Proof.iff_mpr`, `Proof.hs`:
  basic derived Hilbert rules.
- `Papers.arxiv_2606_19761.Proof.rename_bound`, `Proof.rename_bound_ex`: alpha-conversion for
  universal and existential binders.
- `Papers.arxiv_2606_19761.Proof.Deduction`: syntactic deduction theorem
  `(Γ⊢(ψ ⟶ φ)) ⇔ ((Γ ∪ {ψ})⊢φ)`.
- `Papers.arxiv_2606_19761.Proof.increasing_consequence`, `Proof.Γ_empty`, `Proof.Γ_theorem`,
  `Proof.Γ_premise`, `Proof.Γ_mp`, `Proof.Γ_univ_intro`, `Proof.Γ_univ_intro'`,
  `Proof.dn_equiv_premise`: syntactic consequence rules in context `Γ`.

## Source correspondence

- `arxiv_with_code.tex` (§2 Background: proof calculus and
  deduction theorem).
- `lean-listings/Hybrid-ProofUtils.lean`: lines 6–267.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_19761

namespace Proof

noncomputable section

/-- Forward projection of a provable biconditional `⊢(φ ⟷ ψ)` to `⊢(φ ⟶ ψ)`. -/
def iff_mp {N : Set ℕ} {φ ψ : Form N} (h : ⊢(φ ⟷ ψ)) : ⊢(φ ⟶ ψ) :=
  mp (tautology conj_elim_l) h

/-- Backward projection of a provable biconditional `⊢(φ ⟷ ψ)` to `⊢(ψ ⟶ φ)`. -/
def iff_mpr {N : Set ℕ} {φ ψ : Form N} (h : ⊢(φ ⟷ ψ)) : ⊢(ψ ⟶ φ) :=
  mp (tautology conj_elim_r) h

/-- Hypothetical syllogism rule: from `⊢(φ ⟶ ψ)` and `⊢(ψ ⟶ χ)`, derive `⊢(φ ⟶ χ)`. -/
def hs {N : Set ℕ} {φ ψ χ : Form N} (h1 : ⊢(φ ⟶ ψ)) (h2 : ⊢(ψ ⟶ χ)) : ⊢(φ ⟶ χ) :=
  mp (mp (tautology hs_taut) h1) h2

/-- Alpha-renaming for universal quantification when `y` does not occur in `φ` and is
capture-free for `x` in `φ`. -/
def rename_bound {N : Set ℕ} {x y : SVAR} {φ : Form N} (h1 : occurs y φ = false)
    (h2 : is_substable φ y x) : ⊢((all x, φ) ⟷ all y, φ[y // x]) := by
  rw [Form.iff_def]
  apply mp
  · apply mp
    · apply tautology
      apply conj_intro
    · have l1 := ax_q2_svar φ x y h2
      have l2 := general y l1
      have l3 := ax_q1 (all x, φ) (φ[y // x]) (preserve_notfree y x (notoccurs_notfree h1))
      exact mp l3 l2
  · have ⟨resubst, reid⟩ := rereplacement φ x y h1 h2
    have l1 := ax_q2_svar (φ[y // x]) y x resubst
    rw [reid] at l1
    have l3 := general x l1
    by_cases xy : x = y
    · rw [← xy] at h1
      have notf := preserve_notfree x y (notoccurs_notfree (notocc_beforeafter_subst (y := y) h1))
      have l4 := ax_q1 (all y, φ[y // x]) φ notf
      exact mp l4 l3
    · have notf := preserve_notfree x y (notfree_after_subst (φ := φ) xy)
      have l4 := ax_q1 (all y, φ[y // x]) φ notf
      exact mp l4 l3

/-- Alpha-renaming for existential quantification when `y` does not occur in `φ` and is
capture-free for `x` in `φ`. -/
def rename_bound_ex {N : Set ℕ} {x y : SVAR} {φ : Form N} (h1 : occurs y φ = false)
    (h2 : is_substable φ y x) : ⊢((ex x, φ) ⟷ ex y, φ[y // x]) := by
  rw [Form.bind_dual_def, Form.bind_dual_def]
  have hneg : (∼φ)[y // x] = ∼(φ[y // x]) := by
    rw [Form.neg_def, Form.neg_def, subst_svar_impl, subst_svar_bttm]
  rw [← hneg]
  apply mp (mp (tautology iff_elim_l) (tautology iff_not))
  apply rename_bound
  · rw [Form.neg_def, occurs_impl, occurs_bttm, Bool.or_false]
    exact h1
  · exact subst_neg.mpr h2

/-- Syntactic deduction theorem: `Γ⊢(ψ ⟶ φ)` if and only if `(Γ ∪ {ψ})⊢φ`. -/
def Deduction {N : Set ℕ} {Γ : Set (Form N)} {ψ φ : Form N} :
    (Γ⊢(ψ ⟶ φ)) ⇔ ((Γ ∪ {ψ})⊢φ) := by
  apply TypeIff.intro
  · intro h
    rw [syntacticConsequence_def] at h ⊢
    obtain ⟨L, hpf⟩ := h
    have l1 := mp (tautology com12) hpf
    have l2 := mp (tautology imp) l1
    have pfmem : ψ ∈ Γ ∪ {ψ} := by simp
    let L' : List ↑(Γ ∪ {ψ}) := ⟨ψ, pfmem⟩ :: list_convert L
    rw [conj_incl (ψ := ψ) L, ← conjunction_cons (Γ ∪ {ψ}) ⟨ψ, pfmem⟩ (list_convert L)] at l2
    exact ⟨L', l2⟩
  · intro h
    rw [syntacticConsequence_def] at h ⊢
    obtain ⟨L', hpf⟩ := h
    have t_ax1 := tautology (@ax_1 N (conjunction (Γ ∪ {ψ}) L' ⟶ φ) ψ)
    have l1 := mp t_ax1 hpf
    have l2 := mp (tautology com12) l1
    by_cases elem : elem' L' ψ
    · have t_help := tautology (deduction_helper L' ψ (ψ ⟶ φ) elem)
      have l3 := mp t_help l2
      have l4 := mp (tautology idem) l3
      have not_elem_L' := Bool.eq_false_of_ne_true (@filter'_filters N Γ ψ L')
      let L : List Γ := list_convert_rev (filter' L' ψ) not_elem_L'
      rw [conj_incl_rev (filter' L' ψ) not_elem_L'] at l4
      exact ⟨L, l4⟩
    · have elem_f : elem' L' ψ = false := Bool.eq_false_iff.mpr elem
      let L : List Γ := list_convert_rev L' elem_f
      rw [conj_incl_rev L' elem_f] at l2
      exact ⟨L, l2⟩

/-- Weakening / monotonicity of syntactic consequence with respect to context inclusion. -/
def increasing_consequence {N : Set ℕ} {Γ Δ : Set (Form N)} {φ : Form N}
    (h1 : Γ⊢φ) (h2 : Γ ⊆ Δ) : Δ⊢φ := by
  rw [syntacticConsequence_def] at h1 ⊢
  obtain ⟨L, pf⟩ := h1
  let L' := list_convert_general h2 L
  rw [conj_incl_general h2 L] at pf
  exact ⟨L', pf⟩

/-- Syntactic consequence from the empty context is equivalent to theoremhood. -/
def Γ_empty {N : Set ℕ} {φ : Form N} : ((∅ : Set (Form N))⊢φ) ⇔ (⊢φ) := by
  rw [syntacticConsequence_def]
  apply TypeIff.intro
  · intro pf
    obtain ⟨L, pf⟩ := pf
    have hL : L = [] := empty_list L
    rw [hL, conjunction_nil] at pf
    have hbot : Tautology ((⊥ : Form N) ⟶ ⊥) := imp_refl
    exact mp (tautology (imp_taut hbot)) pf
  · intro pf
    refine ⟨([] : List ↑{x : Form N | False}), ?_⟩
    rw [conjunction_nil]
    exact mp (tautology ax_1) pf

/-- Any theorem is syntactically derivable from every context `Γ`. -/
def Γ_theorem {N : Set ℕ} {φ : Form N} : (⊢φ) → (∀ Γ : Set (Form N), Γ⊢φ) := by
  intro h Γ
  exact increasing_consequence (Γ_empty.mpr h) (Set.empty_subset Γ)

/-- Any formula derivable from every context `Γ` is a theorem. -/
def Γ_theorem_rev {N : Set ℕ} {φ : Form N} : (∀ Γ : Set (Form N), Γ⊢φ) → ⊢φ := by
  intro h
  exact Γ_empty.mp (h ∅)

/-- Theoremhood is equivalent to syntactic derivability from every context `Γ`. -/
def Γ_theorem_iff {N : Set ℕ} {φ : Form N} : (⊢φ) ⇔ (∀ Γ : Set (Form N), Γ⊢φ) :=
  TypeIff.intro _ _ Γ_theorem Γ_theorem_rev

/-- Premise rule: every member of `Γ` is syntactically derivable from `Γ`. -/
def Γ_premise {N : Set ℕ} {Γ : Set (Form N)} {φ : Form N} : φ ∈ Γ → Γ⊢φ := by
  intro mem
  have heq : Γ = Γ ∪ {φ} := by simp [mem]
  rw [heq]
  apply Deduction.mp
  apply Γ_theorem
  exact tautology imp_refl

/-- Import-export equivalence inside syntactic consequence. -/
def Γ_mp_helper1 {N : Set ℕ} {Γ : Set (Form N)} {φ ψ χ : Form N} :
    (Γ⊢((φ ⋀ ψ) ⟶ χ)) ⇔ ((Γ ∪ {φ})⊢(ψ ⟶ χ)) := by
  apply TypeIff.intro
  · intro h
    rw [syntacticConsequence_def] at h
    obtain ⟨L, hL⟩ := h
    have l1 := hs hL (tautology exp)
    have l2 : Γ⊢(φ ⟶ ψ ⟶ χ) := by
      rw [syntacticConsequence_def]
      exact ⟨L, l1⟩
    exact Deduction.mp l2
  · intro h
    have h' := Deduction.mpr h
    rw [syntacticConsequence_def] at h' ⊢
    obtain ⟨L, hL⟩ := h'
    exact ⟨L, hs hL (tautology imp)⟩

/-- Elimination of a finite conjunction premise `conjunction Γ L` in syntactic consequence. -/
def Γ_mp_helper2 {N : Set ℕ} {Γ : Set (Form N)} {ψ : Form N} {L : List Γ}
    (h : Γ⊢(conjunction Γ L ⟶ ψ)) : Γ⊢ψ := by
  induction L with
  | nil =>
      rw [conjunction_nil, syntacticConsequence_def] at h
      rw [syntacticConsequence_def]
      obtain ⟨L', hL⟩ := h
      have l1 := mp (tautology com12) hL
      have l2 := mp (tautology (imp_taut imp_refl)) l1
      exact ⟨L', l2⟩
  | cons head tail ih =>
      rw [conjunction_cons] at h
      have h' := Γ_mp_helper1.mp h
      have heq : Γ ∪ {↑head} = Γ := by simp [head.2]
      rw [heq] at h'
      exact ih h'

/-- Modus ponens for syntactic consequence: from `Γ⊢(φ ⟶ ψ)` and `Γ⊢φ`, derive `Γ⊢ψ`. -/
def Γ_mp {N : Set ℕ} {Γ : Set (Form N)} {φ ψ : Form N}
    (h1 : Γ⊢(φ ⟶ ψ)) (h2 : Γ⊢φ) : Γ⊢ψ := by
  rw [syntacticConsequence_def] at h1 h2
  obtain ⟨L1, hL1⟩ := h1
  obtain ⟨L2, hL2⟩ := h2
  have hpf := mp (mp (tautology mp_help) hL1) hL2
  have hcon : Γ⊢(conjunction Γ L2 ⟶ ψ) := by
    rw [syntacticConsequence_def]
    exact ⟨L1, hpf⟩
  exact Γ_mp_helper2 hcon

/-- Negation introduction in context: from `Γ⊢(φ ⟶ ψ)` and `Γ⊢(φ ⟶ ∼ψ)`, derive `Γ⊢(∼φ)`. -/
def Γ_neg_intro {N : Set ℕ} {Γ : Set (Form N)} {φ ψ : Form N}
    (h1 : Γ⊢(φ ⟶ ψ)) (h2 : Γ⊢(φ ⟶ ∼ψ)) : Γ⊢(∼φ) := by
  have l1 := tautology (@neg_intro N φ ψ)
  have l2 := Γ_theorem l1 Γ
  have l3 := Γ_mp l2 h1
  exact Γ_mp l3 h2

/-- Double-negation elimination in context: from `Γ⊢(∼∼φ)`, derive `Γ⊢φ`. -/
def Γ_neg_elim {N : Set ℕ} {Γ : Set (Form N)} {φ : Form N} (h : Γ⊢(∼∼φ)) : Γ⊢φ := by
  have l1 := tautology (@dne N φ)
  have l2 := Γ_theorem l1 Γ
  exact Γ_mp l2 h

/-- Conjunction introduction in context: from `Γ⊢φ` and `Γ⊢ψ`, derive `Γ⊢(φ ⋀ ψ)`. -/
def Γ_conj_intro {N : Set ℕ} {Γ : Set (Form N)} {φ ψ : Form N}
    (h1 : Γ⊢φ) (h2 : Γ⊢ψ) : Γ⊢(φ ⋀ ψ) := by
  have l1 := tautology (@conj_intro N φ ψ)
  have l2 := Γ_theorem l1 Γ
  have l3 := Γ_mp l2 h1
  exact Γ_mp l3 h2

/-- Left conjunction elimination in context: from `Γ⊢(φ ⋀ ψ)`, derive `Γ⊢φ`. -/
def Γ_conj_elim_l {N : Set ℕ} {Γ : Set (Form N)} {φ ψ : Form N} (h : Γ⊢(φ ⋀ ψ)) : Γ⊢φ := by
  have l1 := tautology (@conj_elim_l N φ ψ)
  have l2 := Γ_theorem l1 Γ
  exact Γ_mp l2 h

/-- Right conjunction elimination in context: from `Γ⊢(φ ⋀ ψ)`, derive `Γ⊢ψ`. -/
def Γ_conj_elim_r {N : Set ℕ} {Γ : Set (Form N)} {φ ψ : Form N} (h : Γ⊢(φ ⋀ ψ)) : Γ⊢ψ := by
  have l1 := tautology (@conj_elim_r N φ ψ)
  have l2 := Γ_theorem l1 Γ
  exact Γ_mp l2 h

/-- Left disjunction introduction in context: from `Γ⊢φ`, derive `Γ⊢(φ ⋁ ψ)`. -/
def Γ_disj_intro_l {N : Set ℕ} {Γ : Set (Form N)} {φ ψ : Form N} (h : Γ⊢φ) : Γ⊢(φ ⋁ ψ) := by
  have l1 := tautology (@disj_intro_l N φ ψ)
  have l2 := Γ_theorem l1 Γ
  exact Γ_mp l2 h

/-- Right disjunction introduction in context: from `Γ⊢φ`, derive `Γ⊢(ψ ⋁ φ)`. -/
def Γ_disj_intro_r {N : Set ℕ} {Γ : Set (Form N)} {φ ψ : Form N} (h : Γ⊢φ) : Γ⊢(ψ ⋁ φ) := by
  have l1 := tautology (@disj_intro_r N φ ψ)
  have l2 := Γ_theorem l1 Γ
  exact Γ_mp l2 h

/-- Disjunction elimination in context: from `Γ⊢(φ ⋁ ψ)`, `Γ⊢(φ ⟶ χ)`, and `Γ⊢(ψ ⟶ χ)`,
derive `Γ⊢χ`. -/
def Γ_disj_elim {N : Set ℕ} {Γ : Set (Form N)} {φ ψ χ : Form N}
    (h1 : Γ⊢(φ ⋁ ψ)) (h2 : Γ⊢(φ ⟶ χ)) (h3 : Γ⊢(ψ ⟶ χ)) : Γ⊢χ := by
  have l1 := tautology (@disj_elim N φ ψ χ)
  have l2 := Γ_theorem l1 Γ
  have l3 := Γ_mp l2 h1
  have l4 := Γ_mp l3 h2
  exact Γ_mp l4 h3

/-- Universal introduction in context with alpha-renaming when `x` is not free in `Γ`, `y` does
not occur in `φ`, and `y` is capture-free for `x` in `φ`. -/
def Γ_univ_intro {N : Set ℕ} {x y : SVAR} {Γ : Set (Form N)} {φ : Form N}
    (h1 : ∀ ψ : Γ, is_free x ψ.1 = false) (h2 : occurs y φ = false)
    (h3 : is_substable φ y x) : Γ⊢φ → Γ⊢(all y, φ[y // x]) := by
  intro hpf
  rw [syntacticConsequence_def] at hpf ⊢
  obtain ⟨L, l1⟩ := hpf
  have l2 := general x l1
  have hnf := notfreeset L h1
  have l3 := ax_q1 (conjunction Γ L) φ hnf
  have l4 := mp l3 l2
  have l5 := iff_mp (rename_bound h2 h3)
  exact ⟨L, hs l4 l5⟩

/-- Universal introduction in context when `x` is not free in any formula of `Γ`. -/
def Γ_univ_intro' {N : Set ℕ} {x : SVAR} {Γ : Set (Form N)} {φ : Form N}
    (h1 : ∀ ψ : Γ, is_free x ψ.1 = false) : Γ⊢φ → Γ⊢(all x, φ) := by
  intro hpf
  rw [syntacticConsequence_def] at hpf ⊢
  obtain ⟨L, l1⟩ := hpf
  have l2 := general x l1
  have hnf := notfreeset L h1
  have l3 := ax_q1 (conjunction Γ L) φ hnf
  exact ⟨L, mp l3 l2⟩

/-- Double negation equivalence in context: `(Γ⊢(∼∼φ)) ⇔ (Γ⊢φ)`. -/
def dn_equiv_premise {N : Set ℕ} {Γ : Set (Form N)} {φ : Form N} :
    (Γ⊢(∼∼φ)) ⇔ (Γ⊢φ) := by
  have l1 := tautology (@dne N φ)
  have l2 := tautology (@dni N φ)
  rw [syntacticConsequence_def, syntacticConsequence_def]
  apply TypeIff.intro
  · intro ⟨L, hpf⟩
    exact ⟨L, hs hpf l1⟩
  · intro ⟨L, hpf⟩
    exact ⟨L, hs hpf l2⟩

end

end Proof

end Papers.arxiv_2606_19761
