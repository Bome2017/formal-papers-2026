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
public import Papers.arxiv_2606_19761.NomSubstitutions
public import Papers.arxiv_2606_19761.ProofDeduction

/-!
# Derived Modal, Quantifier, Hybrid, and Maximal Consistent Set Rules for $L(\forall)$

Formalizes derived Hilbert and syntactic consequence rules for hybrid logic $L(\forall)$, including
nominal and variable instantiation instances (`ax_nom_instance`, `ax_nom_instance'`,
`ax_q2_svar_instance`, `Γ_univ_elim`), capture-free variable renaming (`rename_var`), existential
introduction contrapositives (`ax_q2_contrap`, `ax_q2_svar_contrap`), quantifier/modal distribution
and duality laws (`b361`, `b362`, `ex_conj_comm`, `b362'`, `b363`, `dn_nec`, `dn_all`,
`bind_dual`, `nec_dual`, `all_iff_notfree`, `not_nec_to_diamond`, `diw_impl`, `ax_brcn_contrap`),
maximal consistent set closure properties (`MCS_pf` through `MCS_with_svar_witness`), and
biconditional transitivity (`iff_subst`, `pf_iff_subst`).

## Main declarations

- `Papers.arxiv_2606_19761.Proof.ax_nom_instance`, `Proof.ax_nom_instance'`,
  `Proof.ax_q2_svar_instance`, `Proof.Γ_univ_elim`, `Proof.rename_var`: instantiation and
  alpha-renaming rules.
- `Papers.arxiv_2606_19761.Proof.ax_q2_contrap`, `Proof.ax_q2_svar_contrap`, `Proof.b361`,
  `Proof.b362`, `Proof.ex_conj_comm`, `Proof.b362'`, `Proof.b363`, `Proof.dn_nec`, `Proof.dn_all`,
  `Proof.bind_dual`, `Proof.nec_dual`, `Proof.all_iff_notfree`, `Proof.not_nec_to_diamond`,
  `Proof.diw_impl`, `Proof.ax_brcn_contrap`: derived quantifier, modal, and Barcan laws.
- `Papers.arxiv_2606_19761.Proof.MCS_pf`, `Proof.MCS_thm`, `Proof.MCS_mp`, `Proof.MCS_conj`,
  `Proof.MCS_max`, `Proof.MCS_impl`, `Proof.MCS_iff`, `Proof.MCS_rw`, `Proof.MCS_rich`,
  `Proof.MCS_with_svar_witness`: maximal consistent set closure and witnessing properties.
- `Papers.arxiv_2606_19761.Proof.iff_subst`, `Proof.pf_iff_subst`: biconditional transitivity.

## Source correspondence

- `arxiv_with_code.tex` (§1.6 Step B; §2 Background: proof
  system; §3 Witnessed MCSs; §8 `Hybrid/ProofUtils.lean`).
- `lean-listings/Hybrid-ProofUtils.lean`: lines 542–962.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_19761

namespace Proof

noncomputable section

/-- Nominal instantiation of the `Nom` axiom: `◇^m (i ⋀ φ) ⟶ □^n (i ⟶ φ)`. -/
def ax_nom_instance {N : Set ℕ} {φ : Form N} (i : NOM N) (m n : ℕ) :
    ⊢(iterate_pos m (i ⋀ φ) ⟶ iterate_nec n (i ⟶ φ)) := by
  let x := φ.new_var
  have x_geq : x ≥ φ.new_var := Nat.le_refl _
  have l1 := @ax_nom N (φ[x // i]) x m n
  have l2 := ax_q2_nom
    (iterate_pos m (x ⋀ (φ[x // i])) ⟶ iterate_nec n (x ⟶ (φ[x // i]))) x i
  have l3 := mp l2 l1
  rw [subst_nom_impl, pos_subst, nec_subst, nom_svar_rereplacement x_geq] at l3
  exact l3

/-- Universal instantiation at the same state variable: `(∀ x, φ) ⟶ φ`. -/
def ax_q2_svar_instance {N : Set ℕ} {x : SVAR} {φ : Form N} : ⊢((all x, φ) ⟶ φ) := by
  have hge : φ.new_var ≥ φ.new_var := Nat.le_refl _
  have ⟨l, r⟩ := rereplacement φ x φ.new_var new_var_is_new (new_var_subst'' hge)
  have h1 := iff_mp (rename_bound (x := x) new_var_is_new (new_var_subst'' hge))
  have h2 := ax_q2_svar (φ[φ.new_var // x]) φ.new_var x l
  rw [r] at h2
  exact hs h1 h2

/-- Universal elimination in syntactic consequence context `Γ`. -/
def Γ_univ_elim {N : Set ℕ} {Γ : Set (Form N)} {x : SVAR} {φ : Form N}
    (h : Γ⊢(all x, φ)) : Γ⊢φ :=
  Γ_mp (Γ_theorem ax_q2_svar_instance Γ) h

/-- Equivalence between theoremhood of `φ` and `φ[y // x]` when `y` does not occur in `φ` and
is capture-free for `x` in `φ`. -/
def rename_var {N : Set ℕ} {x y : SVAR} {φ : Form N} (h1 : occurs y φ = false)
    (h2 : is_substable φ y x) : (⊢φ) ⇔ (⊢(φ[y // x])) := by
  apply TypeIff.intro
  · intro h
    have h1' := iff_mp (rename_bound h1 h2)
    exact mp ax_q2_svar_instance (mp h1' (general x h))
  · intro h
    have h1' := iff_mpr (rename_bound h1 h2)
    exact mp ax_q2_svar_instance (mp h1' (general y h))

/-- Existential introduction for nominals: `φ[i // x] ⟶ ∃ x, φ`. -/
def ax_q2_contrap {N : Set ℕ} {φ : Form N} {i : NOM N} {x : SVAR} :
    ⊢(φ[i // x] ⟶ ex x, φ) := by
  rw [Form.bind_dual_def]
  apply hs (tautology dni)
  apply mp (tautology contrapositive)
  have hq := ax_q2_nom (∼φ) x i
  rw [Form.neg_def, subst_nom_impl, subst_nom_bttm, ← Form.neg_def] at hq
  exact hq

/-- Existential introduction for capture-free state variables: `φ[y // x] ⟶ ∃ x, φ`. -/
def ax_q2_svar_contrap {N : Set ℕ} {φ : Form N} {x y : SVAR} (h : is_substable φ y x) :
    ⊢(φ[y // x] ⟶ ex x, φ) := by
  rw [Form.bind_dual_def]
  apply hs (tautology dni)
  apply mp (tautology contrapositive)
  have hq := ax_q2_svar (∼φ) x y (subst_neg.mpr h)
  rw [Form.neg_def, subst_svar_impl, subst_svar_bttm, ← Form.neg_def] at hq
  exact hq

/-- State-variable instantiation of the `Nom` axiom: `◇^m (x ⋀ φ) ⟶ □^n (x ⟶ φ)`. -/
def ax_nom_instance' {N : Set ℕ} {φ : Form N} (x : SVAR) (m n : ℕ) :
    ⊢(iterate_pos m (x ⋀ φ) ⟶ iterate_nec n (x ⟶ φ)) :=
  mp ax_q2_svar_instance (ax_nom m n)

/-- Existential distribution into the consequent of an implication:
`(φ ⟶ ∃ x, ψ) ⟶ ∃ x, (φ ⟶ ψ)`. -/
def b361 {N : Set ℕ} {x : SVAR} {ψ φ : Form N} :
    ⊢((φ ⟶ ex x, ψ) ⟶ ex x, (φ ⟶ ψ)) := by
  apply mp (tautology contrapositive')
  apply Γ_empty.mp
  apply Deduction.mpr
  rw [Set.empty_union]
  let Γ : Set (Form N) := {∼(ex x, φ ⟶ ψ)}
  have l1 : Γ⊢(∼(ex x, φ ⟶ ψ)) := Γ_premise (Set.mem_singleton _)
  rw [Form.bind_dual_def] at l1
  have l2 := Γ_theorem (tautology (@dne N (all x, ∼(φ ⟶ ψ)))) Γ
  have l3 := Γ_mp l2 l1
  have l4 := Γ_theorem (ax_q2_svar_instance (x := x) (φ := ∼(φ ⟶ ψ))) Γ
  have l5 := Γ_mp l4 l3
  have l6 := Γ_theorem (tautology (taut_iff_mp (@imp_neg N φ ψ))) Γ
  have l7 := Γ_mp l6 l5
  have l8 := Γ_conj_elim_l l7
  have l9 := Γ_conj_elim_r l7
  have l10 : Γ⊢(∼(ex x, ψ)) := by
    rw [Form.bind_dual_def]
    apply Γ_mp (Γ_theorem (tautology dni) Γ)
    apply Γ_univ_intro' _ l9
    intro ψ'
    have hmem := ψ'.2
    rw [Set.mem_singleton_iff] at hmem
    rw [hmem, Form.neg_def, Form.bind_dual_def, Form.neg_def]
    simp only [is_free_impl, is_free_bttm, is_free_bind, bne_self_eq_false,
      Bool.false_and, Bool.or_self]
  have l11 := Γ_conj_intro l8 l10
  exact Γ_mp (Γ_theorem (tautology (taut_iff_mpr (@imp_neg N φ (ex x, ψ)))) Γ) l11

/-- Pulling a non-free left conjunct under an existential binder:
`(φ ⋀ ∃ x, ψ) ⟶ ∃ x, (φ ⋀ ψ)`. -/
def b362 {N : Set ℕ} {x : SVAR} {ψ φ : Form N} (h : is_free x φ = false) :
    ⊢((φ ⋀ ex x, ψ) ⟶ ex x, (φ ⋀ ψ)) := by
  rw [Form.bind_dual_def, Form.bind_dual_def]
  apply mp (tautology contrapositive')
  apply Γ_empty.mp
  apply Deduction.mpr
  rw [Set.empty_union]
  let Γ : Set (Form N) := {∼∼(all x, ∼(φ ⋀ ψ))}
  have l1 : Γ⊢(all x, ∼(φ ⋀ ψ)) :=
    Γ_mp (Γ_theorem (tautology dne) Γ) (Γ_premise (Set.mem_singleton _))
  have l2 := Γ_theorem (ax_q2_svar_instance (x := x) (φ := ∼(φ ⋀ ψ))) Γ
  have l3 := Γ_mp l2 l1
  have l4 := Γ_mp (Γ_theorem (tautology (taut_iff_mpr (@neg_conj N φ ψ))) Γ) l3
  have l5 : Γ⊢(all x, (φ ⟶ ∼ψ)) := by
    apply Γ_univ_intro' _ l4
    intro ψ'
    have hmem := ψ'.2
    rw [Set.mem_singleton_iff] at hmem
    rw [hmem, Form.neg_def, Form.neg_def]
    simp only [is_free_impl, is_free_bttm, is_free_bind, bne_self_eq_false,
      Bool.false_and, Bool.or_self]
  have l6 := Deduction.mp (Γ_mp (Γ_theorem (ax_q1 φ (∼ψ) h) Γ) l5)
  have l7 := Deduction.mpr (Γ_mp (Γ_theorem (tautology (@dni N (all x, ∼ψ))) (Γ ∪ {φ})) l6)
  exact Γ_mp (Γ_theorem (tautology (taut_iff_mp (@neg_conj N φ (∼(all x, ∼ψ))))) Γ) l7

/-- Existential conjunction commutativity: `(∃ x, φ ⋀ ψ) ⟶ (∃ x, ψ ⋀ φ)`. -/
def ex_conj_comm {N : Set ℕ} {x : SVAR} {φ ψ : Form N} :
    ⊢((ex x, (φ ⋀ ψ)) ⟶ (ex x, (ψ ⋀ φ))) := by
  rw [Form.bind_dual_def, Form.bind_dual_def]
  apply mp (tautology contrapositive')
  apply Γ_empty.mp
  apply Deduction.mpr
  rw [Set.empty_union]
  let Γ : Set (Form N) := {∼∼(all x, ∼(ψ ⋀ φ))}
  have l1 : Γ⊢(∼∼(all x, ∼(ψ ⋀ φ))) := Γ_premise (Set.mem_singleton _)
  have l2 := Γ_theorem (tautology (@dne N (all x, ∼(ψ ⋀ φ)))) Γ
  have l3 := Γ_mp l2 l1
  have l4 := Γ_theorem (ax_q2_svar_instance (x := x) (φ := ∼(ψ ⋀ φ))) Γ
  have l5 := Γ_mp l4 l3
  have l6 := Γ_theorem (tautology (@conj_comm_t' N ψ φ)) Γ
  have l7 := Γ_mp l6 l5
  have l8 : Γ⊢(all x, ∼(φ ⋀ ψ)) := by
    apply Γ_univ_intro' _ l7
    intro ψ'
    have hmem := ψ'.2
    rw [Set.mem_singleton_iff] at hmem
    rw [hmem, Form.neg_def, Form.neg_def]
    simp only [is_free_impl, is_free_bttm, is_free_bind, bne_self_eq_false,
      Bool.false_and, Bool.or_self]
  have l9 := Γ_theorem (tautology (@dni N (all x, ∼(φ ⋀ ψ)))) Γ
  exact Γ_mp l9 l8

/-- Pulling a non-free right conjunct under an existential binder:
`((∃ x, ψ) ⋀ φ) ⟶ ∃ x, (ψ ⋀ φ)`. -/
def b362' {N : Set ℕ} {x : SVAR} {ψ φ : Form N} (h : is_free x φ = false) :
    ⊢(((ex x, ψ) ⋀ φ) ⟶ ex x, (ψ ⋀ φ)) := by
  have l1 := tautology (@conj_comm_t N (ex x, ψ) φ)
  have l2 := @b362 N x ψ φ h
  have l3 := hs l2 ex_conj_comm
  exact hs l1 l3

/-- Universal distribution axiom K for state variables:
`(∀ x, φ ⟶ ψ) ⟶ ((∀ x, φ) ⟶ (∀ x, ψ))`. -/
def b363 {N : Set ℕ} {x : SVAR} {φ ψ : Form N} :
    ⊢((all x, (φ ⟶ ψ)) ⟶ ((all x, φ) ⟶ (all x, ψ))) := by
  let Γ : Set (Form N) := ∅ ∪ {all x, φ ⟶ ψ} ∪ {all x, φ}
  have l1 : Γ⊢(all x, (φ ⟶ ψ)) := Γ_premise (Or.inl (Set.mem_union_right _ (Set.mem_singleton _)))
  have l2 : Γ⊢(φ ⟶ ψ) := Γ_mp (Γ_theorem ax_q2_svar_instance Γ) l1
  have l3 : Γ⊢(all x, φ) := Γ_premise (Set.mem_union_right _ (Set.mem_singleton _))
  have l4 : Γ⊢φ := Γ_mp (Γ_theorem ax_q2_svar_instance Γ) l3
  have l5 : ⊢((all x, φ ⟶ ψ) ⟶ ((all x, φ) ⟶ ψ)) :=
    Γ_empty.mp (Deduction.mpr (Deduction.mpr (Γ_mp l2 l4)))
  have l6 := general x l5
  have hf1 : is_free x (all x, φ ⟶ ψ) = false := by
    simp only [is_free_bind, bne_self_eq_false, Bool.false_and]
  have l7 := ax_q1 (all x, φ ⟶ ψ) ((all x, φ) ⟶ ψ) hf1
  have l8 := mp l7 l6
  have hf2 : is_free x (all x, φ) = false := by
    simp only [is_free_bind, bne_self_eq_false, Bool.false_and]
  have l9 := ax_q1 (all x, φ) ψ hf2
  exact hs l8 l9

/-- Double-negation congruence under necessity: `□ φ ⟷ □ ∼∼φ`. -/
def dn_nec {N : Set ℕ} {φ : Form N} : ⊢(□ φ ⟷ □ ∼∼φ) := by
  rw [Form.iff_def]
  refine mp (mp (tautology conj_intro) ?_) ?_
  · exact mp ax_k (necess (tautology dni))
  · exact mp ax_k (necess (tautology dne))

/-- Double-negation congruence under universal quantification: `(∀ x, φ) ⟷ (∀ x, ∼∼φ)`. -/
def dn_all {N : Set ℕ} {x : SVAR} {φ : Form N} : ⊢((all x, φ) ⟷ all x, ∼∼φ) := by
  rw [Form.iff_def]
  refine mp (mp (tautology conj_intro) ?_) ?_
  · exact mp b363 (general x (tautology dni))
  · exact mp b363 (general x (tautology dne))

/-- Duality between universal and existential quantification: `(∀ x, ψ) ⟷ ∼(∃ x, ∼ψ)`. -/
def bind_dual {N : Set ℕ} {x : SVAR} {ψ : Form N} : ⊢((all x, ψ) ⟷ ∼(ex x, ∼ψ)) := by
  rw [Form.bind_dual_def]
  refine mp (mp (tautology iff_intro) ?_) ?_
  · exact hs (mp (tautology iff_elim_l) dn_all) (tautology dni)
  · exact hs (tautology dne) (mp (tautology iff_elim_r) dn_all)

/-- Duality between necessity and possibility: `(□ ψ) ⟷ ∼(◇ ∼ψ)`. -/
def nec_dual {N : Set ℕ} {ψ : Form N} : ⊢((□ ψ) ⟷ ∼(◇ ∼ψ)) := by
  rw [Form.diamond_def]
  refine mp (mp (tautology iff_intro) ?_) ?_
  · exact hs (mp (tautology iff_elim_l) dn_nec) (tautology dni)
  · exact hs (tautology dne) (mp (tautology iff_elim_r) dn_nec)

/-- When `x` is not free in `ψ`, `∀ x, ψ` and `ψ` are provably equivalent. -/
def all_iff_notfree {N : Set ℕ} {x : SVAR} {ψ : Form N} (h : is_free x ψ = false) :
    ⊢((all x, ψ) ⟷ ψ) := by
  refine mp (mp (tautology iff_intro) ?_) ?_
  · exact ax_q2_svar_instance
  · exact mp (ax_q1 ψ ψ h) (general x (tautology imp_refl))

/-- From `∼(□ φ)` derive `◇ ∼φ`. -/
def not_nec_to_diamond {N : Set ℕ} {φ : Form N} : ⊢((∼(□ φ)) ⟶ (◇ ∼φ)) := by
  have h1 : ⊢((□ φ) ⟷ ∼(◇ ∼φ)) := nec_dual
  have h2 : ⊢((∼(□ φ)) ⟷ ∼∼(◇ ∼φ)) :=
    mp (mp (tautology iff_elim_l) (tautology iff_not)) h1
  have h3 : ⊢((∼(□ φ)) ⟶ ∼∼(◇ ∼φ)) := mp (tautology iff_elim_l) h2
  exact hs h3 (tautology (@dne N (◇ ∼φ)))

/-- Monotonicity of possibility `◇`: from `⊢(φ ⟶ ψ)`, derive `⊢(◇ φ ⟶ ◇ ψ)`. -/
def diw_impl {N : Set ℕ} {φ ψ : Form N} (h : ⊢(φ ⟶ ψ)) : ⊢(◇ φ ⟶ ◇ ψ) := by
  have l1 := mp (tautology contrapositive) h
  have l2 := necess l1
  have l3 := mp ax_k l2
  exact mp (tautology contrapositive) l3

/-- Contrapositive Barcan formula for possibility and existential quantification:
`(◇ ∃ x, φ) ⟶ (∃ x, ◇ φ)`. -/
def ax_brcn_contrap {N : Set ℕ} {x : SVAR} {φ : Form N} :
    ⊢((◇ ex x, φ) ⟶ (ex x, ◇ φ)) := by
  rw [Form.diamond_def, Form.bind_dual_def, Form.diamond_def, Form.bind_dual_def]
  apply mp (tautology contrapositive)
  apply Γ_empty.mp
  apply Deduction.mpr
  rw [Set.empty_union]
  let Γ : Set (Form N) := {all x, ∼∼(□ ∼φ)}
  have l1 : Γ⊢(all x, ∼∼(□ ∼φ)) := Γ_premise (Set.mem_singleton _)
  have l2 := Γ_theorem (mp (tautology iff_elim_r) (@dn_all N x (□ ∼φ))) Γ
  have l3 := Γ_mp l2 l1
  have l4 := Γ_theorem (@ax_brcn N (∼φ) x) Γ
  have l5 := Γ_mp l4 l3
  have l6 := Γ_theorem (mp (tautology iff_elim_l) (@dn_nec N (all x, ∼φ))) Γ
  exact Γ_mp l6 l5

section MCS

/-- Every formula syntactically derivable from a maximal consistent set `Γ` belongs to `Γ`. -/
theorem MCS_pf {N : Set ℕ} {Γ : Set (Form N)} {φ : Form N} (h : MCS Γ) : Γ⊢φ → φ ∈ Γ := by
  classical
  intro pf
  by_contra habs
  have ⟨cons, pf_bot⟩ := Papers.arxiv_2606_19761.MCS_iff.mp h
  have hnc := pf_bot habs
  rw [consistent_iff] at hnc
  obtain ⟨hbot, _⟩ := not_forall.mp hnc
  exact consistent_iff.mp cons (Γ_mp (Deduction.mpr hbot) pf)

/-- Every theorem belongs to every maximal consistent set `Γ`. -/
theorem MCS_thm {N : Set ℕ} {Γ : Set (Form N)} {φ : Form N} (h : MCS Γ) : ⊢φ → φ ∈ Γ :=
  fun pf ↦ MCS_pf h (Γ_theorem pf Γ)

/-- Maximal consistent sets are closed under modus ponens. -/
theorem MCS_mp {N : Set ℕ} {Γ : Set (Form N)} {φ ψ : Form N} (h : MCS Γ)
    (h1 : (φ ⟶ ψ) ∈ Γ) (h2 : φ ∈ Γ) : ψ ∈ Γ :=
  MCS_pf h (Γ_mp (Γ_premise h1) (Γ_premise h2))

/-- Membership of a conjunction `φ ⋀ ψ` in an `MCS` `Γ` is equivalent to membership of both
conjuncts. -/
theorem MCS_conj {N : Set ℕ} {Γ : Set (Form N)} (hmcs : MCS Γ) (φ ψ : Form N) :
    (φ ∈ Γ ∧ ψ ∈ Γ) ↔ (φ ⋀ ψ) ∈ Γ := by
  constructor
  · intro ⟨l, r⟩
    exact MCS_pf hmcs (Γ_conj_intro (Γ_premise l) (Γ_premise r))
  · intro h
    exact ⟨MCS_pf hmcs (Γ_conj_elim_l (Γ_premise h)),
      MCS_pf hmcs (Γ_conj_elim_r (Γ_premise h))⟩

/-- Completeness / maximality of negation in an `MCS`: `φ ∉ Γ ↔ (∼φ) ∈ Γ`. -/
theorem MCS_max {N : Set ℕ} {Γ : Set (Form N)} {φ : Form N} (hmcs : MCS Γ) :
    φ ∉ Γ ↔ (∼φ) ∈ Γ := by
  have ⟨cons, max⟩ := Papers.arxiv_2606_19761.MCS_iff.mp hmcs
  constructor
  · intro h
    have hnc := max h
    rw [consistent_iff] at hnc
    obtain ⟨pf_bot, _⟩ := not_forall.mp hnc
    exact MCS_pf hmcs (Deduction.mpr pf_bot)
  · intro h habs
    exact consistent_iff.mp cons (Γ_mp (Γ_premise h) (Γ_premise habs))

/-- Membership of an implication `φ ⟶ ψ` in an `MCS` `Γ` matches meta-level implication. -/
theorem MCS_impl {N : Set ℕ} {Γ : Set (Form N)} {φ ψ : Form N} (hmcs : MCS Γ) :
    (φ ∈ Γ → ψ ∈ Γ) ↔ (φ ⟶ ψ) ∈ Γ := by
  classical
  constructor
  · intro h
    by_cases hc : φ ∈ Γ
    · exact MCS_pf hmcs (Deduction.mpr
        (increasing_consequence (Γ_premise (h hc)) Set.subset_union_left))
    · rw [MCS_max hmcs, Form.neg_def] at hc
      apply MCS_pf hmcs
      apply Deduction.mpr
      apply Γ_mp
      · refine Γ_theorem (tautology (φ := (⊥ : Form N) ⟶ ψ) ?_) (Γ ∪ {φ})
        intro e
        rw [e_impl]
        intro hbot
        rw [e.p1] at hbot
        cases hbot
      · exact Deduction.mp (Γ_premise hc)
  · intro h1 h2
    exact MCS_pf hmcs (Γ_mp (Γ_premise h1) (Γ_premise h2))

/-- Membership of a biconditional `φ ⟷ ψ` in an `MCS` `Γ` matches meta-level equivalence. -/
theorem MCS_iff {N : Set ℕ} {Γ : Set (Form N)} {φ ψ : Form N} (hmcs : MCS Γ) :
    (φ ⟷ ψ) ∈ Γ ↔ (φ ∈ Γ ↔ ψ ∈ Γ) := by
  rw [Form.iff_def, ← MCS_conj hmcs, ← MCS_impl hmcs, ← MCS_impl hmcs]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun h ↦ ⟨h.mp, h.mpr⟩⟩

/-- Provably equivalent formulas have identical membership in any maximal consistent set `Γ`. -/
theorem MCS_rw {N : Set ℕ} {Γ : Set (Form N)} {φ ψ : Form N} (hmcs : MCS Γ)
    (pf : ⊢(φ ⟷ ψ)) : φ ∈ Γ ↔ ψ ∈ Γ := by
  rw [← MCS_iff hmcs]
  exact MCS_thm hmcs pf

/-- Every witnessed maximal consistent set contains at least one nominal. -/
theorem MCS_rich {N : Set ℕ} {Θ : Set (Form N)} (hmcs : MCS Θ) (wit : witnessed Θ) :
    ∃ i : NOM N, (i : Form N) ∈ Θ := by
  have hax : (ex ⟨0⟩, (⟨0⟩ : SVAR)) ∈ Θ := MCS_thm hmcs (ax_name ⟨0⟩)
  rw [witnessed_def] at wit
  obtain ⟨i, hi⟩ := wit hax
  simp only [subst_nom_svar, ite_true] at hi
  exact ⟨i, hi⟩

/-- If a capture-free instance `φ[y//x]` lies in an `MCS` `Θ`, then `(ex x, φ) ∈ Θ`. -/
theorem MCS_with_svar_witness {N : Set ℕ} {φ : Form N} {Θ : Set (Form N)} {x y : SVAR}
    (h1 : is_substable φ y x) (hmcs : MCS Θ) (h2 : φ[y//x] ∈ Θ) : (ex x, φ) ∈ Θ :=
  MCS_mp hmcs (MCS_thm hmcs (ax_q2_svar_contrap h1)) h2

end MCS

/-- Transitivity of the object-level biconditional as a Hilbert theorem. -/
def iff_subst {N : Set ℕ} {φ ψ χ : Form N} : ⊢((φ ⟷ ψ) ⟶ (ψ ⟷ χ) ⟶ (φ ⟷ χ)) :=
  tautology iff_rw

/-- Transitivity rule for provable biconditionals. -/
def pf_iff_subst {N : Set ℕ} {φ ψ χ : Form N} (h1 : ⊢(φ ⟷ ψ)) (h2 : ⊢(ψ ⟷ χ)) :
    ⊢(φ ⟷ χ) :=
  mp (mp iff_subst h1) h2

end

end Proof

end Papers.arxiv_2606_19761
