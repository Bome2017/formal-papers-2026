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
public import Papers.arxiv_2606_19761.Proof
public import Papers.arxiv_2606_19761.VarSubstitutions
public import Papers.arxiv_2606_19761.Truth
public import Papers.arxiv_2606_19761.Soundness
public import Papers.arxiv_2606_19761.ProofDeduction
public import Papers.arxiv_2606_19761.ProofRules

/-!
# Alpha-Renaming of All Bound Occurrences of a State Variable in Hybrid Logic $L(\forall)$

Defines `Form.replace_bound`, which systematically α-renames every bound occurrence of a target
state variable `x` inside a formula `φ` to fresh state variables above existing occurrences,
together with the structural invariant `Form.no_bind`, depth preservation, capture-avoiding
substitutability after renaming (`substable_after_replace`), syntactic and semantic equivalence
(`rename_all_bound_pf`, `rename_all_bound`), and existential binder elimination (`exists_replace`).

## Main declarations

- `Papers.arxiv_2606_19761.Form.replace_bound`: total bound-variable α-renaming function.
- `Papers.arxiv_2606_19761.replace_neg`, `replace_bound_depth`, `replace_bound_depth'`:
  commutation with negation and depth preservation under `replace_bound`.
- `Papers.arxiv_2606_19761.Form.no_bind`: structural predicate asserting a variable never
  appears as a binder.
- `Papers.arxiv_2606_19761.no_bind_substable`, `no_bind_subst`, `replace_bound_no_bind`,
  `substable_after_replace`: capture-free substitutability via `no_bind`.
- `Papers.arxiv_2606_19761.rename_all_bound_pf`, `rename_all_bound`, `exists_replace`:
  syntactic derivation, semantic validity, and existential consequence under α-renaming.

## Source correspondence

- `arxiv_with_code.tex` (§1.6 Step D; §3 Freshness machinery).
- `lean-listings/Hybrid-RenameBound.lean`: complete module
  translation.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_19761

/-- Alpha-rename every binder `all x, _` occurring inside `φ` to a fresh state variable strictly
above all variables occurring in the renamed body and above `x`. -/
def Form.replace_bound {N : Set ℕ} : Form N → SVAR → Form N
  | .bind z φ, x =>
      if z = x then
        let y := (φ.replace_bound x).new_var + x.letter + 1
        all y, (φ.replace_bound x)[y // x]
      else all z, φ.replace_bound x
  | .impl φ ψ, x => (φ.replace_bound x) ⟶ (ψ.replace_bound x)
  | .box φ, x => □ (φ.replace_bound x)
  | φ, _ => φ

/-- `replace_bound` leaves falsum unchanged. -/
@[simp] theorem Form.replace_bound_bttm {N : Set ℕ} (x : SVAR) :
    (Form.bttm : Form N).replace_bound x = Form.bttm := rfl

/-- `replace_bound` leaves propositional atoms unchanged. -/
@[simp] theorem Form.replace_bound_prop {N : Set ℕ} (p : PROP) (x : SVAR) :
    (Form.prop p : Form N).replace_bound x = Form.prop p := rfl

/-- `replace_bound` leaves state-variable atoms unchanged. -/
@[simp] theorem Form.replace_bound_svar {N : Set ℕ} (z x : SVAR) :
    (Form.svar z : Form N).replace_bound x = Form.svar z := rfl

/-- `replace_bound` leaves nominal atoms unchanged. -/
@[simp] theorem Form.replace_bound_nom {N : Set ℕ} (i : NOM N) (x : SVAR) :
    (Form.nom i : Form N).replace_bound x = Form.nom i := rfl

/-- `replace_bound` distributes over implication. -/
@[simp] theorem Form.replace_bound_impl {N : Set ℕ} (φ ψ : Form N) (x : SVAR) :
    (φ ⟶ ψ).replace_bound x = (φ.replace_bound x) ⟶ (ψ.replace_bound x) := rfl

/-- `replace_bound` distributes over necessity. -/
@[simp] theorem Form.replace_bound_box {N : Set ℕ} (φ : Form N) (x : SVAR) :
    (□ φ).replace_bound x = □ (φ.replace_bound x) := rfl

/-- Constructor equation for `Form.replace_bound` on universal binders. -/
@[simp] theorem Form.replace_bound_bind {N : Set ℕ} (z : SVAR) (φ : Form N) (x : SVAR) :
    (all z, φ).replace_bound x =
      if z = x then
        let y := (φ.replace_bound x).new_var + x.letter + 1
        all y, (φ.replace_bound x)[y // x]
      else all z, φ.replace_bound x := rfl

/-- Bound-variable replacement commutes with negation. -/
theorem replace_neg {N : Set ℕ} {φ : Form N} {x : SVAR} :
    (∼φ).replace_bound x = ∼(φ.replace_bound x) := by
  rw [Form.neg_def, Form.replace_bound_impl, Form.replace_bound_bttm, ← Form.neg_def]

/-- Bound-variable replacement preserves formula depth. -/
theorem replace_bound_depth {N : Set ℕ} {φ : Form N} {x : SVAR} :
    (φ.replace_bound x).depth = φ.depth := by
  induction φ with
  | bttm => simp only [Form.replace_bound_bttm]
  | prop _ => simp only [Form.replace_bound_prop]
  | svar _ => simp only [Form.replace_bound_svar]
  | nom _ => simp only [Form.replace_bound_nom]
  | impl _ _ ih1 ih2 => simp only [Form.replace_bound_impl, Form.depth_impl, ih1, ih2]
  | box _ ih => simp only [Form.replace_bound_box, Form.depth_box, ih]
  | bind z ψ ih =>
      simp only [Form.replace_bound_bind]
      split
      · simp only [Form.depth_bind, subst_depth', ih]
      · simp only [Form.depth_bind, ih]

/-- Substituting a state variable after bound-variable replacement into the body of an
existential binder strictly reduces formula depth. -/
theorem replace_bound_depth' {N : Set ℕ} {ψ : Form N} {x z : SVAR} :
    ((ψ.replace_bound x)[x // z]).depth < (ex x, ψ).depth := by
  rw [subst_depth', replace_bound_depth]
  exact ex_depth

/-- Structural predicate recording that no binder in `φ` is the state variable `y`. -/
def Form.no_bind {N : Set ℕ} (y : SVAR) : Form N → Prop
  | .impl φ ψ => φ.no_bind y ∧ ψ.no_bind y
  | .box φ => φ.no_bind y
  | .bind z φ => z ≠ y ∧ φ.no_bind y
  | _ => True

/-- Falsum contains no binder equal to `y`. -/
@[simp] theorem Form.no_bind_bttm {N : Set ℕ} (y : SVAR) :
    (Form.bttm : Form N).no_bind y ↔ True := Iff.rfl

/-- Propositional atoms contain no binder equal to `y`. -/
@[simp] theorem Form.no_bind_prop {N : Set ℕ} (p : PROP) (y : SVAR) :
    (Form.prop p : Form N).no_bind y ↔ True := Iff.rfl

/-- State-variable atoms contain no binder equal to `y`. -/
@[simp] theorem Form.no_bind_svar {N : Set ℕ} (x y : SVAR) :
    (Form.svar x : Form N).no_bind y ↔ True := Iff.rfl

/-- Nominal atoms contain no binder equal to `y`. -/
@[simp] theorem Form.no_bind_nom {N : Set ℕ} (i : NOM N) (y : SVAR) :
    (Form.nom i : Form N).no_bind y ↔ True := Iff.rfl

/-- `no_bind` distributes over implication. -/
@[simp] theorem Form.no_bind_impl {N : Set ℕ} (φ ψ : Form N) (y : SVAR) :
    (φ ⟶ ψ).no_bind y ↔ φ.no_bind y ∧ ψ.no_bind y := Iff.rfl

/-- `no_bind` passes through necessity. -/
@[simp] theorem Form.no_bind_box {N : Set ℕ} (φ : Form N) (y : SVAR) :
    (□ φ).no_bind y ↔ φ.no_bind y := Iff.rfl

/-- `no_bind` on a universal binder holds iff the bound variable differs from `y` and the body
satisfies `no_bind y`. -/
@[simp] theorem Form.no_bind_bind {N : Set ℕ} (z : SVAR) (φ : Form N) (y : SVAR) :
    (all z, φ).no_bind y ↔ z ≠ y ∧ φ.no_bind y := Iff.rfl

/-- If `y` never appears as a binder in `φ`, then `y` is capture-free for `x` in `φ`. -/
theorem no_bind_substable {N : Set ℕ} {φ : Form N} {y x : SVAR} :
    φ.no_bind y → is_substable φ y x = true := by
  induction φ with
  | bttm => intro _; simp only [is_substable_bttm]
  | prop _ => intro _; simp only [is_substable_prop]
  | svar _ => intro _; simp only [is_substable_svar]
  | nom _ => intro _; simp only [is_substable_nom]
  | impl _ _ ih1 ih2 =>
      intro h
      simp only [Form.no_bind_impl] at h
      simp only [is_substable_impl, Bool.and_eq_true]
      exact ⟨ih1 h.1, ih2 h.2⟩
  | box _ ih =>
      intro h
      simp only [Form.no_bind_box] at h
      simp only [is_substable_box]
      exact ih h
  | bind z ψ ih =>
      intro h
      simp only [Form.no_bind_bind] at h
      simp only [is_substable_bind]
      split
      · rfl
      · simp only [bne_iff_ne, Bool.and_eq_true]
        exact ⟨h.1, ih h.2⟩

/-- Substituting `w` for `y` preserves the absence of binders for `y`. -/
theorem no_bind_subst {N : Set ℕ} {φ : Form N} {y w : SVAR} :
    φ.no_bind y → (φ[w // y]).no_bind y := by
  induction φ with
  | bttm => intro _; simp only [subst_svar_bttm, Form.no_bind_bttm]
  | prop _ => intro _; simp only [subst_svar_prop, Form.no_bind_prop]
  | svar _ =>
      intro _
      simp only [subst_svar_svar]
      split <;> simp only [Form.no_bind_svar]
  | nom _ => intro _; simp only [subst_svar_nom, Form.no_bind_nom]
  | impl _ _ ih1 ih2 =>
      intro h
      simp only [Form.no_bind_impl] at h
      simp only [subst_svar_impl, Form.no_bind_impl]
      exact ⟨ih1 h.1, ih2 h.2⟩
  | box _ ih =>
      intro h
      simp only [Form.no_bind_box] at h
      simp only [subst_svar_box, Form.no_bind_box]
      exact ih h
  | bind z ψ ih =>
      intro h
      simp only [Form.no_bind_bind] at h
      simp only [subst_svar_bind]
      split
      · simp only [Form.no_bind_bind]; exact h
      · simp only [Form.no_bind_bind]; exact ⟨h.1, ih h.2⟩

/-- Replacing all `y`-binders in `φ` produces a formula with no `y`-binders. -/
theorem replace_bound_no_bind {N : Set ℕ} {φ : Form N} {y : SVAR} :
    (φ.replace_bound y).no_bind y := by
  induction φ with
  | bttm => simp only [Form.replace_bound_bttm, Form.no_bind_bttm]
  | prop _ => simp only [Form.replace_bound_prop, Form.no_bind_prop]
  | svar _ => simp only [Form.replace_bound_svar, Form.no_bind_svar]
  | nom _ => simp only [Form.replace_bound_nom, Form.no_bind_nom]
  | impl _ _ ih1 ih2 =>
      simp only [Form.replace_bound_impl, Form.no_bind_impl]
      exact ⟨ih1, ih2⟩
  | box _ ih =>
      simp only [Form.replace_bound_box, Form.no_bind_box]
      exact ih
  | bind z ψ ih =>
      simp only [Form.replace_bound_bind]
      split
      · simp only [Form.no_bind_bind]
        refine ⟨?_, no_bind_subst ih⟩
        simp only [ne_eq, svar_eq, svar_add_letter]
        omega
      · rename_i hzy
        simp only [Form.no_bind_bind]
        exact ⟨hzy, ih⟩

/-- After renaming all `y`-binders in `φ`, `y` is capture-free for every variable `x`. -/
theorem substable_after_replace {N : Set ℕ} {y x : SVAR} (φ : Form N) :
    is_substable (φ.replace_bound y) y x :=
  no_bind_substable replace_bound_no_bind

/-- Syntactic proof of equivalence between `φ` and `φ.replace_bound x`. -/
noncomputable def rename_all_bound_pf {N : Set ℕ} (φ : Form N) (x : SVAR) :
    ⊢ (φ ⟷ (φ.replace_bound x)) := by
  induction φ with
  | bttm =>
      rw [Form.replace_bound_bttm]
      exact Proof.mp (Proof.mp (Proof.tautology iff_intro) (Proof.tautology imp_refl))
        (Proof.tautology imp_refl)
  | prop _ =>
      rw [Form.replace_bound_prop]
      exact Proof.mp (Proof.mp (Proof.tautology iff_intro) (Proof.tautology imp_refl))
        (Proof.tautology imp_refl)
  | svar _ =>
      rw [Form.replace_bound_svar]
      exact Proof.mp (Proof.mp (Proof.tautology iff_intro) (Proof.tautology imp_refl))
        (Proof.tautology imp_refl)
  | nom _ =>
      rw [Form.replace_bound_nom]
      exact Proof.mp (Proof.mp (Proof.tautology iff_intro) (Proof.tautology imp_refl))
        (Proof.tautology imp_refl)
  | impl _ _ ih1 ih2 =>
      rw [Form.replace_bound_impl]
      exact Proof.mp (Proof.mp (Proof.tautology iff_imp) ih1) ih2
  | box _ ih =>
      rw [Form.replace_bound_box]
      let l1 := Proof.mp Proof.ax_k (Proof.necess (Proof.mp (Proof.tautology iff_elim_l) ih))
      let l2 := Proof.mp Proof.ax_k (Proof.necess (Proof.mp (Proof.tautology iff_elim_r) ih))
      exact Proof.mp (Proof.mp (Proof.tautology iff_intro) l1) l2
  | bind z φ ih =>
      rw [Form.replace_bound_bind]
      by_cases h : z = x
      · simp only [h, ite_true]
        let l1 := Proof.mp Proof.b363
          (Proof.general x (Proof.mp (Proof.tautology iff_elim_l) ih))
        let l2 := Proof.mp Proof.b363
          (Proof.general x (Proof.mp (Proof.tautology iff_elim_r) ih))
        let l3 := Proof.mp (Proof.mp (Proof.tautology iff_intro) l1) l2
        let y := (φ.replace_bound x).new_var + x.letter + 1
        have hy : y ≥ (φ.replace_bound x).new_var := by
          simp only [y, ge_iff_le, svar_le_letter, svar_add_letter]
          omega
        let l4 := Proof.rename_bound (x := x) (y := y) (φ := φ.replace_bound x)
          (ge_new_var_is_new hy) (new_var_subst'' hy)
        exact Proof.mp (Proof.mp (Proof.tautology iff_rw) l3) l4
      · simp only [h, ite_false]
        let l1 := Proof.mp Proof.b363
          (Proof.general z (Proof.mp (Proof.tautology iff_elim_l) ih))
        let l2 := Proof.mp Proof.b363
          (Proof.general z (Proof.mp (Proof.tautology iff_elim_r) ih))
        exact Proof.mp (Proof.mp (Proof.tautology iff_intro) l1) l2

/-- Global semantic validity of the equivalence between `φ` and `φ.replace_bound x`. -/
theorem rename_all_bound {N : Set ℕ} (φ : Form N) (x : SVAR) :
    ⊨ (φ ⟷ (φ.replace_bound x)) :=
  WeakSoundness (rename_all_bound_pf φ x)

/-- Existential formula implication from α-renamed body back to the original existential formula:
`⊢ ((∃ x, φ.replace_bound y) ⟶ (∃ x, φ))`. -/
noncomputable def exists_replace {N : Set ℕ} {x y : SVAR} {φ : Form N} :
    ⊢ ((ex x, φ.replace_bound y) ⟶ (ex x, φ)) := by
  let l1 := replace_neg ▸ Proof.mp (Proof.tautology iff_elim_l) (rename_all_bound_pf (∼φ) y)
  let l2 := Proof.mp Proof.b363 (Proof.general x l1)
  let l3 := Proof.mp (Proof.tautology contrapositive) l2
  rw [Form.bind_dual_def, Form.bind_dual_def]
  exact l3

end Papers.arxiv_2606_19761
