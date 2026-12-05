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
# State-Variable Substitution, Freshness, and Capture-Avoidance Lemmas

Develops the state-variable ordering bridge to `ℕ`, formula depth preservation under
substitution, structural freshness properties of `Form.new_var`, substitutability preservation
under nominal and variable renaming, and double-substitution capture-avoidance identities for
hybrid logic $L(\forall)$.

## Main declarations

- `Papers.arxiv_2606_19761.svar_le_letter`, `svar_lt_letter`, `svar_ge_letter`,
  `svar_add_letter`, `svar_max_letter`: arithmetic reductions from `SVAR` to `Nat`.
- `Papers.arxiv_2606_19761.subst_depth`, `subst_depth'`, `subst_depth''`,
  `subst_depth_bind`, `iff_subst_svar`: depth preservation and biconditional distribution.
- `Papers.arxiv_2606_19761.new_var_gt`, `new_var_is_new`, `ge_new_var_is_new`,
  `ge_new_var_subst_nom`, `new_var_geq1`, `new_var_geq2`, `new_var_geq3`: freshness bounds.
- `Papers.arxiv_2606_19761.new_var_subst`, `new_var_subst'`, `new_var_subst''`, `scz`,
  `nom_subst_trans`, `subst_nom_noop`, `rename_svar_nom`, `rereplacement`, `subst_notfree_var`,
  `subst_self_is_self`, `pos_subst`, `nec_subst`, `Form.new_var_properties`: substitutability,
  non-freeness, and capture-avoiding substitution laws.

## Source correspondence

- `arxiv_with_code.tex` (§2 Background: syntax and substitution).
- `lean-listings/Hybrid-Substitutions.lean`: lines 1–538.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_19761

/-- Non-strict ordering on `SVAR` reduces to ordering on underlying `letter` indices. -/
theorem svar_le_letter {x y : SVAR} : (x ≤ y) = (x.letter ≤ y.letter) := rfl

/-- Strict ordering on `SVAR` reduces to strict ordering on underlying `letter` indices. -/
theorem svar_lt_letter {x y : SVAR} : (x < y) = (x.letter < y.letter) := rfl

/-- Reverse ordering on `SVAR` reduces to `≥` on underlying `letter` indices. -/
theorem svar_ge_letter {x y : SVAR} : (x ≥ y) = (x.letter ≥ y.letter) := rfl

/-- Shifting a state variable adds directly to its underlying `letter` index. -/
theorem svar_add_letter {x : SVAR} {n : Nat} : (x + n).letter = x.letter + n := rfl

/-- Maximum of two state variables corresponds to the maximum of their `letter` indices. -/
theorem svar_max_letter {x y : SVAR} : (max x y).letter = max x.letter y.letter := by
  change (ite (x.letter > y.letter) x y).letter = max x.letter y.letter
  split <;> omega

/-- Substituting a nominal for a state variable preserves formula depth. -/
theorem subst_depth {N : Set ℕ} {i : NOM N} {x : SVAR} {φ : Form N} :
    φ[i // x].depth = φ.depth := by
  induction φ with
  | bttm => simp only [subst_nom_bttm]
  | prop _ => simp only [subst_nom_prop]
  | svar _ =>
      simp only [subst_nom_svar]
      split <;> simp only [Form.depth_nom, Form.depth_svar]
  | nom _ => simp only [subst_nom_nom]
  | impl _ _ ih1 ih2 => simp only [subst_nom_impl, Form.depth_impl, ih1, ih2]
  | box _ ih => simp only [subst_nom_box, Form.depth_box, ih]
  | bind _ _ ih =>
      simp only [subst_nom_bind]
      split <;> simp only [Form.depth_bind, ih]

/-- Substituting a state variable for a state variable preserves formula depth. -/
theorem subst_depth' {N : Set ℕ} {x y : SVAR} {φ : Form N} : φ[y // x].depth = φ.depth := by
  induction φ with
  | bttm => simp only [subst_svar_bttm]
  | prop _ => simp only [subst_svar_prop]
  | svar _ =>
      simp only [subst_svar_svar]
      split <;> simp only [Form.depth_svar]
  | nom _ => simp only [subst_svar_nom]
  | impl _ _ ih1 ih2 => simp only [subst_svar_impl, Form.depth_impl, ih1, ih2]
  | box _ ih => simp only [subst_svar_box, Form.depth_box, ih]
  | bind _ _ ih =>
      simp only [subst_svar_bind]
      split <;> simp only [Form.depth_bind, ih]

/-- Substituting a nominal into the body of an existential binder strictly reduces depth. -/
theorem subst_depth'' {N : Set ℕ} {x : SVAR} {i : NOM N} {φ : Form N} :
    (φ[i // x]).depth < (ex x, φ).depth :=
  Nat.lt_of_le_of_lt (Nat.le_of_eq subst_depth) ex_depth

/-- Substituting a nominal into the body of a universal binder strictly reduces depth. -/
theorem subst_depth_bind {N : Set ℕ} {x : SVAR} {i : NOM N} {φ : Form N} :
    (φ[i // x]).depth < (all x, φ).depth :=
  Nat.lt_of_le_of_lt (Nat.le_of_eq subst_depth) (sub_depth_bind x φ)

/-- State-variable substitution distributes over the biconditional connective. -/
theorem iff_subst_svar {N : Set ℕ} {φ ψ : Form N} {y x : SVAR} :
    (φ ⟷ ψ)[y // x] = (φ[y // x] ⟷ ψ[y // x]) := by
  simp only [Form.iff_def, Form.conj_def, Form.neg_def, subst_svar_impl, subst_svar_bttm]

section Variables

/-- Two state variables are equal if and only if their underlying indices are equal. -/
lemma svar_eq {ψ χ : SVAR} : ψ = χ ↔ ψ.1 = χ.1 := by
  cases ψ; cases χ; simp only [SVAR.mk.injEq]

/-- Negating a formula leaves its fresh state-variable bound unchanged. -/
lemma new_var_neg {N : Set ℕ} {ψ : Form N} : (∼ψ).new_var = ψ.new_var := by
  rw [Form.neg_def, svar_eq]
  simp only [Form.new_var_impl, Form.new_var_bttm, svar_max_letter]
  exact Nat.max_zero _

/-- Substitutability is invariant under formula negation. -/
lemma subst_neg {N : Set ℕ} {ψ : Form N} {y x : SVAR} :
    is_substable (∼ψ) y x ↔ is_substable ψ y x := by
  rw [Form.neg_def]
  simp only [is_substable_impl, is_substable_bttm, Bool.and_true]

/-- Every state variable occurring in `φ` lies strictly below `φ.new_var`. -/
lemma new_var_gt {N : Set ℕ} {x : SVAR} {φ : Form N} : occurs x φ → x < φ.new_var := by
  induction φ with
  | bttm => simp only [occurs_bttm, Bool.false_eq_true, false_implies]
  | prop _ => simp only [occurs_prop, Bool.false_eq_true, false_implies]
  | svar y =>
      simp only [occurs_svar, beq_iff_eq, Form.new_var_svar, svar_lt_letter, svar_add_letter]
      intro h; subst h; omega
  | nom _ => simp only [occurs_nom, Bool.false_eq_true, false_implies]
  | impl _ _ ih1 ih2 =>
      simp only [occurs_impl, Bool.or_eq_true, Form.new_var_impl, svar_lt_letter,
        svar_max_letter] at *
      intro h
      rcases h with ha | hb
      · have := ih1 ha; omega
      · have := ih2 hb; omega
  | box _ ih => simp only [occurs_box, Form.new_var_box]; exact ih
  | bind _ _ ih =>
      simp only [occurs_bind, Form.new_var_bind, svar_lt_letter, svar_max_letter,
        svar_add_letter] at *
      intro h; have := ih h; omega

/-- The fresh state variable `φ.new_var` does not occur anywhere in `φ`. -/
lemma new_var_is_new {N : Set ℕ} {φ : Form N} : occurs φ.new_var φ = false := by
  rw [← Bool.eq_false_eq_not_eq_true]
  intro h
  have hlt := new_var_gt h
  rw [svar_lt_letter] at hlt
  exact Nat.lt_irrefl φ.new_var.letter hlt

/-- Any state variable at or above `φ.new_var` does not occur in `φ`. -/
lemma ge_new_var_is_new {N : Set ℕ} {x : SVAR} {φ : Form N} (h : x ≥ φ.new_var) :
    occurs x φ = false := by
  rw [← Bool.eq_false_eq_not_eq_true]
  intro habs
  have hlt := new_var_gt habs
  rw [svar_ge_letter] at h
  rw [svar_lt_letter] at hlt
  omega

/-- Substituting a nominal for a state variable never increases `Form.new_var`. -/
lemma ge_new_var_subst_nom {N : Set ℕ} {φ : Form N} {i : NOM N} {y : SVAR} :
    φ.new_var ≥ φ[i // y].new_var := by
  induction φ with
  | bttm => simp only [subst_nom_bttm, svar_ge_letter, ge_iff_le, le_refl]
  | prop _ => simp only [subst_nom_prop, svar_ge_letter, ge_iff_le, le_refl]
  | svar _ =>
      simp only [subst_nom_svar]
      split
      · simp only [Form.new_var_nom, Form.new_var_svar, svar_ge_letter, svar_add_letter]
        change 0 ≤ _ + 1; omega
      · simp only [svar_ge_letter, ge_iff_le, le_refl]
  | nom _ => simp only [subst_nom_nom, svar_ge_letter, ge_iff_le, le_refl]
  | impl _ _ ih1 ih2 =>
      simp only [subst_nom_impl, Form.new_var_impl, svar_ge_letter, svar_max_letter] at ih1 ih2 ⊢
      omega
  | box _ ih => simp only [subst_nom_box, Form.new_var_box]; exact ih
  | bind _ _ ih =>
      simp only [subst_nom_bind]
      split
      · simp only [svar_ge_letter, ge_iff_le, le_refl]
      · simp only [Form.new_var_bind, svar_ge_letter, svar_max_letter, svar_add_letter] at ih ⊢
        omega

/-- Reaching the freshness bound of an implication suffices for both subformulas. -/
lemma new_var_geq1 {N : Set ℕ} {x : SVAR} {φ ψ : Form N} :
    x ≥ (φ ⟶ ψ).new_var → x ≥ φ.new_var ∧ x ≥ ψ.new_var := by
  intro h
  simp only [Form.new_var_impl, svar_ge_letter, svar_max_letter] at h ⊢
  omega

/-- Reaching the freshness bound of a universal binder exceeds both binder and body. -/
lemma new_var_geq2 {N : Set ℕ} {x y : SVAR} {ψ : Form N} :
    x ≥ (all y, ψ).new_var → x ≥ y + 1 ∧ x ≥ ψ.new_var := by
  intro h
  simp only [Form.new_var_bind, svar_ge_letter, svar_max_letter, svar_add_letter] at h ⊢
  omega

/-- Reaching the freshness bound of a box formula suffices for its body. -/
lemma new_var_geq3 {N : Set ℕ} {x : SVAR} {φ : Form N} :
    x ≥ (□ φ).new_var → x ≥ φ.new_var := by
  intro h; simpa only [Form.new_var_box] using h

/-- Any variable at or above `φ.new_var` is capture-free for `y` in `φ[y // i]`. -/
lemma new_var_subst {N : Set ℕ} {φ : Form N} {i : NOM N} {x y : SVAR} (h : x ≥ φ.new_var) :
    is_substable (φ[y // i]) x y := by
  induction φ with
  | bttm => simp only [nom_subst_svar_bttm, is_substable_bttm]
  | prop _ => simp only [nom_subst_svar_prop, is_substable_prop]
  | svar _ => simp only [nom_subst_svar_svar, is_substable_svar]
  | nom _ =>
      simp only [nom_subst_svar_nom]
      split <;> simp only [is_substable_svar, is_substable_nom]
  | impl _ _ ih1 ih2 =>
      have ⟨h1, h2⟩ := new_var_geq1 h
      simp only [nom_subst_svar_impl, is_substable_impl, Bool.and_eq_true]
      exact ⟨ih1 h1, ih2 h2⟩
  | box _ ih =>
      simp only [nom_subst_svar_box, is_substable_box]
      exact ih (new_var_geq3 h)
  | bind _ _ ih =>
      have ⟨hz, hψ⟩ := new_var_geq2 h
      simp only [nom_subst_svar_bind, is_substable_bind]
      split
      · rfl
      · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
        refine ⟨fun hzx ↦ ?_, ih hψ⟩
        rw [hzx, svar_ge_letter, svar_add_letter] at hz; omega

/-- Any variable at or above `φ.new_var` is capture-free for `y` in `φ`. -/
lemma new_var_subst'' {N : Set ℕ} {φ : Form N} {x y : SVAR} (h : x ≥ φ.new_var) :
    is_substable φ x y := by
  induction φ with
  | bttm => simp only [is_substable_bttm]
  | prop _ => simp only [is_substable_prop]
  | svar _ => simp only [is_substable_svar]
  | nom _ => simp only [is_substable_nom]
  | impl _ _ ih1 ih2 =>
      have ⟨h1, h2⟩ := new_var_geq1 h
      simp only [is_substable_impl, Bool.and_eq_true]
      exact ⟨ih1 h1, ih2 h2⟩
  | box _ ih =>
      simp only [is_substable_box]
      exact ih (new_var_geq3 h)
  | bind _ _ ih =>
      have ⟨hz, hψ⟩ := new_var_geq2 h
      simp only [is_substable_bind]
      split
      · rfl
      · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
        refine ⟨fun hzx ↦ ?_, ih hψ⟩
        rw [hzx, svar_ge_letter, svar_add_letter] at hz; omega

/-- Replacing a nominal `i` by a fresh variable `x` preserves freeness of every `y ≠ x`. -/
lemma scz {N : Set ℕ} {x y : SVAR} {φ : Form N} (i : NOM N) (h : x ≥ φ.new_var) (hy : y ≠ x) :
    is_free y φ ↔ is_free y (φ[x // i]) := by
  induction φ with
  | bttm => simp only [nom_subst_svar_bttm]
  | prop _ => simp only [nom_subst_svar_prop]
  | svar _ => simp only [nom_subst_svar_svar]
  | nom _ =>
      simp only [nom_subst_svar_nom, is_free_nom]
      split
      · simp only [is_free_svar, beq_iff_eq, Bool.false_eq_true, false_iff]; exact hy
      · exact Iff.rfl
  | impl _ _ ih1 ih2 =>
      have ⟨h1, h2⟩ := new_var_geq1 h
      simp only [nom_subst_svar_impl, is_free_impl, Bool.or_eq_true, ih1 h1, ih2 h2]
  | box _ ih =>
      simp only [nom_subst_svar_box, is_free_box]
      exact ih (new_var_geq3 h)
  | bind _ _ ih =>
      have hψ := (new_var_geq2 h).2
      simp only [nom_subst_svar_bind, is_free_bind, Bool.and_eq_true, ih hψ]

/-- Replacing a nominal `i` by a fresh variable `x ≠ y` preserves substitutability for `y`. -/
lemma new_var_subst' {N : Set ℕ} {v : SVAR} {φ : Form N} (i : NOM N) {x y : SVAR}
    (h1 : is_substable φ v y) (h2 : x ≥ φ.new_var) (h3 : y ≠ x) :
    is_substable (φ[x // i]) v y := by
  induction φ with
  | bttm => simp only [nom_subst_svar_bttm, is_substable_bttm]
  | prop _ => simp only [nom_subst_svar_prop, is_substable_prop]
  | svar _ => simp only [nom_subst_svar_svar, is_substable_svar]
  | nom _ =>
      simp only [nom_subst_svar_nom]
      split <;> simp only [is_substable_svar, is_substable_nom]
  | impl _ _ ih1 ih2 =>
      have ⟨hc1, hc2⟩ := new_var_geq1 h2
      simp only [is_substable_impl, Bool.and_eq_true] at h1
      simp only [nom_subst_svar_impl, is_substable_impl, Bool.and_eq_true]
      exact ⟨ih1 h1.1 hc1, ih2 h1.2 hc2⟩
  | box _ ih =>
      simp only [is_substable_box] at h1
      simp only [nom_subst_svar_box, is_substable_box]
      exact ih h1 (new_var_geq3 h2)
  | bind _ ψ ih =>
      have hψ := (new_var_geq2 h2).2
      have heq : is_free y (ψ[x // i]) = is_free y ψ := by
        have hsc := @scz N x y ψ i hψ h3
        cases h' : is_free y ψ <;> cases h'' : is_free y (ψ[x // i]) <;> simp_all
      simp only [nom_subst_svar_bind, is_substable_bind, heq]
      simp only [is_substable_bind] at h1
      by_cases hf : is_free y ψ = true
      · simp only [hf, Bool.true_beq, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h1 ⊢
        exact ⟨h1.1, ih h1.2 hψ⟩
      · have hf' : is_free y ψ = false := Bool.eq_false_iff.mpr hf
        simp only [hf', beq_self_eq_true, ite_true]

/-- Replacing nominal `i` by fresh `y` and then substituting `x` for `y` equals `φ[x // i]`. -/
lemma nom_subst_trans {N : Set ℕ} {φ : Form N} (i : NOM N) (x y : SVAR)
    (h : y ≥ φ.new_var) : φ[y // i][x // y] = φ[x // i] := by
  induction φ with
  | bttm => simp only [nom_subst_svar_bttm, subst_svar_bttm]
  | prop _ => simp only [nom_subst_svar_prop, subst_svar_prop]
  | nom _ =>
      simp only [nom_subst_svar_nom]
      split
      · simp only [subst_svar_svar, ite_true]
      · simp only [subst_svar_nom]
  | svar z =>
      have nocc := ge_new_var_is_new h
      simp only [occurs_svar, beq_eq_false_iff_ne, ne_eq] at nocc
      simp only [nom_subst_svar_svar, subst_svar_svar]
      by_cases hEq : y = z
      · exact absurd hEq nocc
      · simp only [hEq, ite_false]
  | impl _ _ ih1 ih2 =>
      have ⟨h1, h2⟩ := new_var_geq1 h
      simp only [nom_subst_svar_impl, subst_svar_impl, ih1 h1, ih2 h2]
  | box _ ih => simp only [nom_subst_svar_box, subst_svar_box, ih (new_var_geq3 h)]
  | bind z _ ih =>
      have ⟨hz, hψ⟩ := new_var_geq2 h
      have hyz : y ≠ z := by
        intro hEq; rw [hEq, svar_ge_letter, svar_add_letter] at hz; omega
      simp only [nom_subst_svar_bind, subst_svar_bind, hyz, ite_false, ih hψ]

/-- Substituting a nominal `i` for a non-occurring state variable `y` is a no-op. -/
lemma subst_nom_noop {N : Set ℕ} {φ : Form N} {i : NOM N} {y : SVAR}
    (h : occurs y φ = false) : φ[i // y] = φ := by
  induction φ with
  | bttm => simp only [subst_nom_bttm]
  | prop _ => simp only [subst_nom_prop]
  | svar z =>
      simp only [occurs_svar, beq_eq_false_iff_ne, ne_eq] at h
      simp only [subst_nom_svar]
      by_cases hEq : y = z
      · exact absurd hEq h
      · simp only [hEq, ite_false]
  | nom _ => simp only [subst_nom_nom]
  | impl _ _ iha ihb =>
      simp only [occurs_impl, Bool.or_eq_false_iff] at h
      simp only [subst_nom_impl, iha h.1, ihb h.2]
  | box _ ih => simp only [occurs_box] at h; simp only [subst_nom_box, ih h]
  | bind _ _ ih =>
      simp only [occurs_bind] at h
      simp only [subst_nom_bind]
      split <;> simp only [ih h]

/-- Substituting `x` by fresh `y` and then renaming `y` to nominal `i` equals `φ[i // x]`. -/
lemma rename_svar_nom {N : Set ℕ} {φ : Form N} (i : NOM N) (x y : SVAR)
    (h : y ≥ φ.new_var) : φ[y // x][i // y] = φ[i // x] := by
  induction φ with
  | bttm => simp only [subst_svar_bttm, subst_nom_bttm]
  | prop _ => simp only [subst_svar_prop, subst_nom_prop]
  | nom _ => simp only [subst_svar_nom, subst_nom_nom]
  | svar z =>
      have hyz : y ≠ z := by
        have hocc := ge_new_var_is_new h
        simpa only [occurs_svar, beq_eq_false_iff_ne, ne_eq] using hocc
      by_cases hxz : x = z
      · subst hxz; simp only [subst_svar_svar, ite_true, subst_nom_svar]
      · simp only [subst_svar_svar, hxz, ite_false, subst_nom_svar, hyz]
  | impl _ _ ih1 ih2 =>
      have ⟨h1, h2⟩ := new_var_geq1 h
      simp only [subst_svar_impl, subst_nom_impl, ih1 h1, ih2 h2]
  | box _ ih => simp only [subst_svar_box, subst_nom_box, ih (new_var_geq3 h)]
  | bind z ψ ih =>
      have hb := new_var_geq2 h
      have hyz : y ≠ z := by
        intro habs; have hle := hb.1
        rw [habs, svar_ge_letter, svar_add_letter] at hle; omega
      by_cases hxz : x = z
      · subst hxz
        have hnoop : ψ[i // y] = ψ := subst_nom_noop (ge_new_var_is_new hb.2)
        simp only [subst_svar_bind, ite_true, subst_nom_bind, hyz, ite_false, hnoop]
      · simp only [subst_svar_bind, hxz, ite_false, subst_nom_bind, hyz, ih hb.2]

/-- A freshness bound for `χ ⟶ ψ` remains a freshness bound for `χ ⟶ ψ[i // x] ⟶ ⊥`. -/
lemma ge_new_var_subst_helpr {N : Set ℕ} {y : SVAR} {χ ψ : Form N} {i : NOM N} {x : SVAR}
    (h : y ≥ Form.new_var (χ ⟶ ψ)) : y ≥ Form.new_var (χ ⟶ ψ[i // x] ⟶ ⊥) := by
  have ⟨hχ, hψ⟩ := new_var_geq1 h
  have hsub : ψ.new_var ≥ (ψ[i // x]).new_var := ge_new_var_subst_nom
  simp only [Form.new_var_impl, Form.new_var_bttm, svar_ge_letter, svar_max_letter] at hχ hψ hsub ⊢
  change max χ.new_var.letter (max (ψ[i // x]).new_var.letter 0) ≤ y.letter
  omega

/-- If `x` is not free in any member of `Γ`, it is not free in any finite conjunction from `Γ`. -/
lemma notfreeset {N : Set ℕ} {x : SVAR} {Γ : Set (Form N)} (L : List Γ)
    (hyp : ∀ ψ : Γ, is_free x ψ.1 = false) : is_free x (conjunction Γ L) = false := by
  induction L with
  | nil => rw [conjunction_nil]; simp only [is_free_impl, is_free_bttm, Bool.or_false]
  | cons hd _ ih =>
      rw [conjunction_cons, Form.conj_def, Form.neg_def, Form.neg_def]
      simp only [is_free_impl, is_free_bttm, hyp hd, ih, Bool.or_self]

/-- After replacing free occurrences of `x` by `y ≠ x`, `x` is no longer free. -/
lemma notfree_after_subst {N : Set ℕ} {φ : Form N} {x y : SVAR} (h : x ≠ y) :
    is_free x (φ[y // x]) = false := by
  induction φ with
  | bttm => simp only [subst_svar_bttm, is_free_bttm]
  | prop _ => simp only [subst_svar_prop, is_free_prop]
  | svar z =>
      simp only [subst_svar_svar]
      by_cases xz : x = z
      · simp only [eq_true xz, ite_true, is_free_svar, beq_eq_false_iff_ne, ne_eq]; exact h
      · simp only [eq_false xz, ite_false]
        simp only [is_free_svar, beq_eq_false_iff_ne, ne_eq]
        exact xz
  | nom _ => simp only [subst_svar_nom, is_free_nom]
  | impl _ _ ih1 ih2 => simp only [subst_svar_impl, is_free_impl, ih1, ih2, Bool.or_self]
  | box _ ih => simp only [subst_svar_box, is_free_box, ih]
  | bind z _ ih =>
      simp only [subst_svar_bind]
      by_cases xz : x = z
      · subst xz; simp only [ite_true, is_free_bind, bne_self_eq_false, Bool.false_and]
      · simp only [eq_false xz, ite_false, is_free_bind, ih, Bool.and_false]

/-- Substituting `y` for a non-occurring variable `x` preserves non-occurrence of `x`. -/
lemma notocc_beforeafter_subst {N : Set ℕ} {φ : Form N} {x y : SVAR}
    (h : occurs x φ = false) : occurs x (φ[y // x]) = false := by
  induction φ with
  | bttm => simp only [subst_svar_bttm, occurs_bttm]
  | prop _ => simp only [subst_svar_prop, occurs_prop]
  | svar z =>
      simp only [occurs_svar, beq_eq_false_iff_ne, ne_eq] at h
      simp only [subst_svar_svar]
      by_cases xz : x = z
      · exact absurd xz h
      · simp only [eq_false xz, ite_false]
        simp only [occurs_svar, beq_eq_false_iff_ne, ne_eq]
        exact xz
  | nom _ => simp only [subst_svar_nom, occurs_nom]
  | impl _ _ ih1 ih2 =>
      simp only [occurs_impl, Bool.or_eq_false_iff] at h
      simp only [subst_svar_impl, occurs_impl, ih1 h.1, ih2 h.2, Bool.or_self]
  | box _ ih => simp only [occurs_box] at h; simp only [subst_svar_box, occurs_box, ih h]
  | bind z _ ih =>
      simp only [occurs_bind] at h
      simp only [subst_svar_bind]
      by_cases xz : x = z
      · simp only [eq_true xz, ite_true, occurs_bind, h]
      · simp only [eq_false xz, ite_false, occurs_bind, ih h]

/-- Binding another variable `v` preserves non-occurrence of `x`. -/
lemma notoccursbind {N : Set ℕ} {x v : SVAR} {φ : Form N} :
    occurs x φ = false → occurs x (all v, φ) = false := by
  simp only [occurs_bind, imp_self]

/-- Non-occurrence of `x` implies `x` is not free. -/
lemma notoccurs_notfree {N : Set ℕ} {x : SVAR} {φ : Form N} :
    occurs x φ = false → is_free x φ = false := by
  induction φ with
  | bttm => intro _; simp only [is_free_bttm]
  | prop _ => intro _; simp only [is_free_prop]
  | svar _ => simp only [occurs_svar, is_free_svar, imp_self]
  | nom _ => intro _; simp only [is_free_nom]
  | impl _ _ ih1 ih2 =>
      intro h; simp only [occurs_impl, Bool.or_eq_false_iff] at h
      simp only [is_free_impl, ih1 h.1, ih2 h.2, Bool.or_self]
  | box _ ih =>
      intro h; simp only [occurs_box] at h; simp only [is_free_box, ih h]
  | bind _ _ ih =>
      intro h; simp only [occurs_bind] at h; simp only [is_free_bind, ih h, Bool.and_false]

/-- Wrapping a formula in `all v, _` preserves non-freeness of `x`. -/
lemma preserve_notfree {N : Set ℕ} {φ : Form N} (x v : SVAR) :
    is_free x φ = false → is_free x (all v, φ) = false := by
  intro h; simp only [is_free_bind, h, Bool.and_false]

/-- Substituting for a non-free variable `x` is the identity, and non-occurrence yields
substitutability. -/
lemma subst_notfree_var {N : Set ℕ} {φ : Form N} {x y : SVAR} (h : is_free x φ = false) :
    φ[y // x] = φ ∧ (occurs x φ = false → is_substable φ y x) := by
  induction φ with
  | bttm => simp only [subst_svar_bttm, is_substable_bttm, implies_true, and_self]
  | prop _ => simp only [subst_svar_prop, is_substable_prop, implies_true, and_self]
  | svar z =>
      simp only [is_free_svar, beq_eq_false_iff_ne, ne_eq] at h
      simp only [subst_svar_svar, is_substable_svar]
      by_cases heq : x = z
      · exact absurd heq h
      · simp only [eq_false heq, ite_false, implies_true, and_self]
  | nom _ => simp only [subst_svar_nom, is_substable_nom, implies_true, and_self]
  | impl _ _ ih1 ih2 =>
      simp only [is_free_impl, Bool.or_eq_false_iff] at h
      have ⟨h1a, h1b⟩ := ih1 h.1
      have ⟨h2a, h2b⟩ := ih2 h.2
      refine ⟨?_, fun nocc ↦ ?_⟩
      · simp only [subst_svar_impl, h1a, h2a]
      · simp only [occurs_impl, Bool.or_eq_false_iff] at nocc
        simp only [is_substable_impl, Bool.and_eq_true]
        exact ⟨h1b nocc.1, h2b nocc.2⟩
  | box _ ih =>
      simp only [is_free_box] at h
      have ⟨ha, hb⟩ := ih h
      refine ⟨?_, fun nocc ↦ ?_⟩
      · simp only [subst_svar_box, ha]
      · simp only [occurs_box] at nocc; simp only [is_substable_box]; exact hb nocc
  | bind z _ ih =>
      refine ⟨?_, fun nocc ↦ ?_⟩
      · simp only [subst_svar_bind]
        by_cases heq : x = z
        · simp only [eq_true heq, ite_true]
        · have hz : (z != x) = true := bne_iff_ne.mpr (Ne.symm heq)
          simp only [is_free_bind, hz, Bool.true_and] at h
          simp only [eq_false heq, ite_false, (ih h).1]
      · simp only [occurs_bind] at nocc
        simp only [is_substable_bind, notoccurs_notfree nocc, beq_self_eq_true, ite_true]

/-- Capture-avoiding variable replacement `φ[y // x]` is invertible by `[x // y]` when `y` does
not occur in `φ` and is substitutable for `x`. -/
lemma rereplacement {N : Set ℕ} (φ : Form N) (x y : SVAR) (h1 : occurs y φ = false)
    (h2 : is_substable φ y x) : is_substable (φ[y // x]) x y ∧ φ[y // x][x // y] = φ := by
  induction φ with
  | bttm => simp only [subst_svar_bttm, is_substable_bttm, and_self]
  | prop _ => simp only [subst_svar_prop, is_substable_prop, and_self]
  | svar z =>
      simp only [occurs_svar, beq_eq_false_iff_ne, ne_eq] at h1
      simp only [subst_svar_svar]
      by_cases xz : x = z
      · subst xz; simp only [ite_true, is_substable_svar, subst_svar_svar, and_self]
      · by_cases yz : y = z
        · exact absurd yz h1
        · simp only [eq_false xz, eq_false yz, ite_false, is_substable_svar, subst_svar_svar,
            and_self]
  | nom _ => simp only [subst_svar_nom, is_substable_nom, and_self]
  | impl _ _ ih1 ih2 =>
      simp only [occurs_impl, Bool.or_eq_false_iff] at h1
      simp only [is_substable_impl, Bool.and_eq_true] at h2
      have ⟨ha1, hb1⟩ := ih1 h1.1 h2.1
      have ⟨ha2, hb2⟩ := ih2 h1.2 h2.2
      simp only [subst_svar_impl, is_substable_impl, Bool.and_eq_true, hb1, hb2, ha1, ha2, and_self]
  | box _ ih =>
      simp only [occurs_box] at h1
      simp only [is_substable_box] at h2
      have ⟨ha, hb⟩ := ih h1 h2
      simp only [subst_svar_box, is_substable_box, hb, ha, and_self]
  | bind z ψ ih =>
      simp only [occurs_bind] at h1
      by_cases yz : y = z
      · subst yz
        simp only [is_substable_bind, bne_self_eq_false, Bool.false_and] at h2
        have hfx : is_free x ψ = false := by
          cases hf : is_free x ψ
          · rfl
          · simp only [hf, Bool.true_beq, Bool.false_eq_true, ite_false] at h2
        have hnoop_x := (subst_notfree_var (y := y) (preserve_notfree x y hfx)).1
        have h1_all : occurs y (all y, ψ) = false := notoccursbind h1
        have hsub := subst_notfree_var (y := x) (notoccurs_notfree h1_all)
        rw [hnoop_x]
        exact ⟨hsub.2 h1_all, hsub.1⟩
      · by_cases xz : x = z
        · subst xz
          have hfx_all : is_free x (all x, ψ) = false := by
            simp only [is_free_bind, bne_self_eq_false, Bool.false_and]
          have hnoop_x := (subst_notfree_var (y := y) hfx_all).1
          have h1_all : occurs y (all x, ψ) = false := notoccursbind h1
          have hsub := subst_notfree_var (y := x) (notoccurs_notfree h1_all)
          rw [hnoop_x]
          exact ⟨hsub.2 h1_all, hsub.1⟩
        · cases xfree : is_free x ψ
          · have hψx : ψ[y // x] = ψ := (subst_notfree_var xfree).1
            simp only [subst_svar_bind, eq_false xz, ite_false, hψx]
            have h1_all : occurs y (all z, ψ) = false := notoccursbind h1
            have hsub := subst_notfree_var (y := x) (notoccurs_notfree h1_all)
            exact ⟨hsub.2 h1_all, hsub.1⟩
          · simp only [is_substable_bind, xfree, Bool.true_beq, Bool.false_eq_true, ite_false,
              Bool.and_eq_true] at h2
            have ⟨ha, hb⟩ := ih h1 h2.2
            simp only [subst_svar_bind, eq_false xz, ite_false]
            refine ⟨?_, ?_⟩
            · simp only [is_substable_bind]
              split
              · rfl
              · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
                exact ⟨Ne.symm xz, ha⟩
            · simp only [eq_false yz, ite_false, hb]

/-- Substituting a state variable for itself leaves any formula unchanged. -/
lemma subst_self_is_self {N : Set ℕ} (φ : Form N) (x : SVAR) : φ[x // x] = φ := by
  induction φ with
  | bttm => simp only [subst_svar_bttm]
  | prop _ => simp only [subst_svar_prop]
  | svar z =>
      simp only [subst_svar_svar]
      by_cases xy : x = z
      · subst xy; simp only [ite_true]
      · simp only [eq_false xy, ite_false]
  | nom _ => simp only [subst_svar_nom]
  | impl _ _ ih1 ih2 => simp only [subst_svar_impl, ih1, ih2]
  | box _ ih => simp only [subst_svar_box, ih]
  | bind _ _ ih =>
      simp only [subst_svar_bind]
      split <;> simp only [ih]

/-- Nominal substitution for `v` commutes through an iterated possibility prefix. -/
lemma pos_subst {N : Set ℕ} {φ : Form N} {m : ℕ} {i : NOM N} {v : SVAR} :
    (iterate_pos m (v ⋀ φ))[i // v] = iterate_pos m (i ⋀ φ[i // v]) := by
  induction m with
  | zero =>
      simp only [iterate_pos_zero, Form.conj_def, Form.neg_def, subst_nom_impl, subst_nom_bttm,
        subst_nom_svar, ite_true]
  | succ _ ih =>
      simp only [iterate_pos_step, Form.diamond_def, Form.neg_def, subst_nom_impl, subst_nom_bttm,
        subst_nom_box, ih]

/-- Nominal substitution for `v` commutes through an iterated necessity prefix. -/
lemma nec_subst {N : Set ℕ} {φ : Form N} {m : ℕ} {i : NOM N} {v : SVAR} :
    (iterate_nec m (v ⟶ φ))[i // v] = iterate_nec m (i ⟶ φ[i // v]) := by
  induction m with
  | zero => simp only [iterate_nec_zero, subst_nom_impl, subst_nom_svar, ite_true]
  | succ _ ih => simp only [iterate_nec_step, subst_nom_box, ih]

/-- Every formula admits a fresh state variable above `φ.new_var` that does not occur in `φ` and
is substitutable for every variable. -/
theorem Form.new_var_properties {N : Set ℕ} (φ : Form N) :
    ∃ x : SVAR, x ≥ φ.new_var ∧ occurs x φ = false ∧ (∀ y : SVAR, is_substable φ x y) := by
  refine ⟨φ.new_var, ?_, new_var_is_new, fun y ↦ ?_⟩
  · simp only [svar_ge_letter, ge_iff_le, le_refl]
  · apply new_var_subst''
    simp only [svar_ge_letter, ge_iff_le, le_refl]

end Variables

end Papers.arxiv_2606_19761
