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
public import Papers.arxiv_2606_19761.VarSubstitutions

/-!
# Nominal Substitution, Freshness, and Occurrence Lemmas for Hybrid Logic $L(\forall)$

Develops the nominal ordering bridge to `ℕ`, commutation and capture-avoidance identities for
nominal and state-variable substitution, freshness bounds via `Form.new_nom`, nominal-list
occurrence characterizations (`occurs_list_noms`, `occ_bulk`, `nocc_bulk`), and double-substitution
elimination lemmas for hybrid logic $L(\forall)$.

## Main declarations

- `Papers.arxiv_2606_19761.nom_le_letter`, `nom_lt_letter`, `nom_ge_letter`, `nom_add_letter`,
  `nom_max_letter`: arithmetic reductions from `NOM` to `ℕ`.
- `Papers.arxiv_2606_19761.nom_svar_subst_symm`, `nom_nom_subst_symm`, `subst_collect_all`,
  `nom_subst_nocc`, `subst_collect_all_nocc`, `nom_svar_rereplacement`: nominal/variable
  substitution commutation and inverse identities.
- `Papers.arxiv_2606_19761.is_free_nom_subst_nom`, `is_substable_nom_subst_nom`,
  `nom_svar_subst_comm_nom`, `subst_nom_nom_subst`, `nom_subst_iterate_pos`,
  `nom_subst_iterate_nec`, `nom_subst_ax_nom`, `nom_subst_ax_q2_nom`: nominal renaming
  distributivity across connectives, iterated modalities, and axioms.
- `Papers.arxiv_2606_19761.new_nom_gt`, `new_nom_is_nom`, `ge_new_nom_is_new`: freshness
  bounds for `Form.new_nom`.
- `Papers.arxiv_2606_19761.occurs_list_noms`, `list_noms_nom_subst_svar`,
  `list_noms_subst`, `occ_bulk`, `nocc_bulk`: nominal inventory and bulk-substitution
  occurrence bounds.
- `Papers.arxiv_2606_19761.dbl_subst_nom`, `svar_svar_nom_subst`, `nom_subst_self`,
  `eq_new_var`: double-substitution and identity laws.

## Source correspondence

- `arxiv_with_code.tex` (§2 Background: syntax and substitution).
- `lean-listings/Hybrid-Substitutions.lean`: lines 540–780,
  858–987, and 1045–1071.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_19761

/-- Non-strict ordering on `NOM S` reduces to ordering on underlying `letter` indices. -/
theorem nom_le_letter {S : Set ℕ} {x y : NOM S} : (x ≤ y) = (x.letter.1 ≤ y.letter.1) := rfl

/-- Strict ordering on `NOM S` reduces to strict ordering on underlying `letter` indices. -/
theorem nom_lt_letter {S : Set ℕ} {x y : NOM S} : (x < y) = (x.letter.1 < y.letter.1) := rfl

/-- Reverse ordering on `NOM S` reduces to `≥` on underlying `letter` indices. -/
theorem nom_ge_letter {S : Set ℕ} {x y : NOM S} : (x ≥ y) = (x.letter.1 ≥ y.letter.1) := rfl

/-- Shifting a `TotalSet` nominal adds directly to its underlying `letter` index. -/
theorem nom_add_letter {x : NOM TotalSet} {n : Nat} : (x + n).letter.1 = x.letter.1 + n := rfl

/-- Maximum of two nominals corresponds to the maximum of their `letter` indices. -/
theorem nom_max_letter {S : Set ℕ} {x y : NOM S} :
    (max x y).letter.1 = max x.letter.1 y.letter.1 := by
  change (ite (x.letter > y.letter) x y).letter.1 = max x.letter.1 y.letter.1
  split
  · rename_i h
    have h' : x.letter.1 > y.letter.1 := h
    omega
  · rename_i h
    have h' : ¬(x.letter.1 > y.letter.1) := h
    omega

section Nominals

/-- Replacing nominal `i` by `x` commutes with replacing variable `y ≠ x` by `v`. -/
lemma nom_svar_subst_symm {N : Set ℕ} {φ : Form N} {v x y : SVAR} {i : NOM N} (h : y ≠ x) :
    φ[x // i][v // y] = φ[v // y][x // i] := by
  induction φ with
  | bttm => simp only [nom_subst_svar_bttm, subst_svar_bttm]
  | prop _ => simp only [nom_subst_svar_prop, subst_svar_prop]
  | svar _ =>
      simp only [nom_subst_svar_svar, subst_svar_svar]
      split <;> simp only [nom_subst_svar_svar]
  | nom a =>
      simp only [nom_subst_svar_nom]
      by_cases ha : a = i
      · simp only [ha, ite_true, subst_svar_svar, h, ite_false, subst_svar_nom,
          nom_subst_svar_nom]
      · simp only [ha, ite_false, subst_svar_nom, nom_subst_svar_nom]
  | impl _ _ ih1 ih2 => simp only [nom_subst_svar_impl, subst_svar_impl, ih1, ih2]
  | box _ ih => simp only [nom_subst_svar_box, subst_svar_box, ih]
  | bind _ _ ih =>
      simp only [nom_subst_svar_bind, subst_svar_bind]
      split <;> simp only [nom_subst_svar_bind, ih]

/-- Replacing nominal `i` by `x` commutes with replacing variable `y ≠ x` by nominal `j ≠ i`. -/
lemma nom_nom_subst_symm {N : Set ℕ} {φ : Form N} {x y : SVAR} {j i : NOM N}
    (h1 : j ≠ i) (h2 : y ≠ x) : φ[x // i][j // y] = φ[j // y][x // i] := by
  induction φ with
  | bttm => simp only [nom_subst_svar_bttm, subst_nom_bttm]
  | prop _ => simp only [nom_subst_svar_prop, subst_nom_prop]
  | svar _ =>
      simp only [nom_subst_svar_svar, subst_nom_svar]
      split <;> simp only [nom_subst_svar_nom, h1, ite_false, nom_subst_svar_svar]
  | nom a =>
      simp only [nom_subst_svar_nom, subst_nom_nom]
      by_cases ha : a = i
      · simp only [ha, ite_true, subst_nom_svar, h2, ite_false]
      · simp only [ha, ite_false, subst_nom_nom]
  | impl _ _ ih1 ih2 => simp only [nom_subst_svar_impl, subst_nom_impl, ih1, ih2]
  | box _ ih => simp only [nom_subst_svar_box, subst_nom_box, ih]
  | bind _ _ ih =>
      simp only [nom_subst_svar_bind, subst_nom_bind]
      split <;> simp only [nom_subst_svar_bind, ih]

/-- Substituting `i` for `y` and then `x` for `i` collapses to substituting `x` for `i` and `y`. -/
lemma subst_collect_all {N : Set ℕ} {φ : Form N} {x y : SVAR} {i : NOM N} :
    φ[i // y][x // i] = φ[x // i][x // y] := by
  induction φ with
  | bttm => simp only [subst_nom_bttm, nom_subst_svar_bttm, subst_svar_bttm]
  | prop _ => simp only [subst_nom_prop, nom_subst_svar_prop, subst_svar_prop]
  | svar _ =>
      simp only [subst_nom_svar, nom_subst_svar_svar, subst_svar_svar]
      split <;> simp only [nom_subst_svar_nom, ite_true, nom_subst_svar_svar]
  | nom a =>
      simp only [subst_nom_nom, nom_subst_svar_nom]
      by_cases ha : a = i
      · simp only [ha, ite_true, subst_svar_svar, ite_self]
      · simp only [ha, ite_false, subst_svar_nom]
  | impl _ _ ih1 ih2 =>
      simp only [subst_nom_impl, nom_subst_svar_impl, subst_svar_impl, ih1, ih2]
  | box _ ih => simp only [subst_nom_box, nom_subst_svar_box, subst_svar_box, ih]
  | bind _ _ ih =>
      simp only [subst_nom_bind, nom_subst_svar_bind, subst_svar_bind]
      split <;> simp only [nom_subst_svar_bind, ih]

/-- Replacing a non-occurring nominal `i` by a state variable `y` leaves `χ` unchanged. -/
theorem nom_subst_nocc {N : Set ℕ} {i : NOM N} {χ : Form N}
    (h : nom_occurs i χ = false) (y : SVAR) : χ[y // i] = χ := by
  induction χ with
  | bttm => simp only [nom_subst_svar_bttm]
  | prop _ => simp only [nom_subst_svar_prop]
  | svar _ => simp only [nom_subst_svar_svar]
  | nom _ =>
      simp only [nom_occurs_nom, beq_eq_false_iff_ne, ne_eq] at h
      simp only [nom_subst_svar_nom, Ne.symm h, ite_false]
  | impl _ _ ih1 ih2 =>
      simp only [nom_occurs_impl, Bool.or_eq_false_iff] at h
      simp only [nom_subst_svar_impl, ih1 h.1, ih2 h.2]
  | box _ ih =>
      simp only [nom_occurs_box] at h
      simp only [nom_subst_svar_box, ih h]
  | bind _ _ ih =>
      simp only [nom_occurs_bind] at h
      simp only [nom_subst_svar_bind, ih h]

/-- When `i` does not occur in `χ`, substituting `i` for `x` and then `y` for `i` equals
`χ[y // x]`. -/
theorem subst_collect_all_nocc {N : Set ℕ} {i : NOM N} {χ : Form N}
    (h : nom_occurs i χ = false) (x y : SVAR) : χ[i // x][y // i] = χ[y // x] := by
  rw [subst_collect_all, nom_subst_nocc h y]

/-- Replacing nominal `i` by a fresh variable `x` is inverted by replacing `x` with `i`. -/
lemma nom_svar_rereplacement {N : Set ℕ} {x : SVAR} {φ : Form N} {i : NOM N}
    (h : x ≥ φ.new_var) : φ[x // i][i // x] = φ := by
  induction φ with
  | bttm => simp only [nom_subst_svar_bttm, subst_nom_bttm]
  | prop _ => simp only [nom_subst_svar_prop, subst_nom_prop]
  | svar _ =>
      have hocc := ge_new_var_is_new h
      simp only [occurs_svar, beq_eq_false_iff_ne, ne_eq] at hocc
      simp only [nom_subst_svar_svar, subst_nom_svar, hocc, ite_false]
  | nom _ =>
      simp only [nom_subst_svar_nom]
      split
      · simp only [subst_nom_svar, ite_true]
        rename_i ha
        subst ha
        rfl
      · simp only [subst_nom_nom]
  | impl _ _ ih1 ih2 =>
      have ⟨h1, h2⟩ := new_var_geq1 h
      simp only [nom_subst_svar_impl, subst_nom_impl, ih1 h1, ih2 h2]
  | box _ ih => simp only [nom_subst_svar_box, subst_nom_box, ih (new_var_geq3 h)]
  | bind z _ ih =>
      have ⟨hz, hψ⟩ := new_var_geq2 h
      have hxz : x ≠ z := by
        intro hEq
        rw [hEq, svar_ge_letter, svar_add_letter] at hz
        omega
      simp only [nom_subst_svar_bind, subst_nom_bind, hxz, ite_false, ih hψ]

/-- Replacing nominal `i` by `x` distributes through an iterated possibility prefix. -/
lemma pos_subst_nom {N : Set ℕ} {φ : Form N} {m : ℕ} {i : NOM N} {v x : SVAR} :
    (iterate_pos m (v ⋀ φ))[x // i] = iterate_pos m (Form.svar v ⋀ φ[x // i]) := by
  induction m with
  | zero =>
      simp only [iterate_pos_zero, Form.conj_def, Form.neg_def, nom_subst_svar_impl,
        nom_subst_svar_bttm, nom_subst_svar_svar]
  | succ _ ih =>
      simp only [iterate_pos_step, Form.diamond_def, Form.neg_def, nom_subst_svar_impl,
        nom_subst_svar_bttm, nom_subst_svar_box, ih]

/-- Replacing nominal `i` by `x` distributes through an iterated necessity prefix. -/
lemma nec_subst_nom {N : Set ℕ} {φ : Form N} {m : ℕ} {i : NOM N} {v x : SVAR} :
    (iterate_nec m (v ⟶ φ))[x // i] = iterate_nec m (Form.svar v ⟶ φ[x // i]) := by
  induction m with
  | zero => simp only [iterate_nec_zero, nom_subst_svar_impl, nom_subst_svar_svar]
  | succ _ ih => simp only [iterate_nec_step, nom_subst_svar_box, ih]

/-- Any state variable at or above `v + 1` is distinct from `v`. -/
lemma diffsvar {v x : SVAR} (h : x ≥ v + 1) : v ≠ x := by
  rw [svar_ge_letter, svar_add_letter] at h
  intro hEq
  rw [hEq] at h
  omega

/-- Nominal substitution preserves freeness of state variables. -/
theorem is_free_nom_subst_nom {N : Set ℕ} {ψ : Form N} {v : SVAR} {new old : NOM N} :
    is_free v (ψ[new // old]) = is_free v ψ := by
  induction ψ with
  | bttm => simp only [nom_subst_nom_bttm]
  | prop _ => simp only [nom_subst_nom_prop]
  | svar _ => simp only [nom_subst_nom_svar]
  | nom _ =>
      simp only [nom_subst_nom_nom]
      split <;> simp only [is_free_nom]
  | impl _ _ iha ihb => simp only [nom_subst_nom_impl, is_free_impl, iha, ihb]
  | box _ ih => simp only [nom_subst_nom_box, is_free_box, ih]
  | bind _ _ ih => simp only [nom_subst_nom_bind, is_free_bind, ih]

/-- Nominal substitution preserves substitutability of state variables. -/
theorem is_substable_nom_subst_nom {N : Set ℕ} {ψ : Form N} {s v : SVAR} {new old : NOM N} :
    is_substable (ψ[new // old]) s v = is_substable ψ s v := by
  induction ψ with
  | bttm => simp only [nom_subst_nom_bttm]
  | prop _ => simp only [nom_subst_nom_prop]
  | svar _ => simp only [nom_subst_nom_svar]
  | nom _ =>
      simp only [nom_subst_nom_nom]
      split <;> simp only [is_substable_nom]
  | impl _ _ iha ihb => simp only [nom_subst_nom_impl, is_substable_impl, iha, ihb]
  | box _ ih => simp only [nom_subst_nom_box, is_substable_box, ih]
  | bind _ _ ih =>
      simp only [nom_subst_nom_bind, is_substable_bind, is_free_nom_subst_nom, ih]

/-- State-variable substitution commutes with nominal renaming. -/
theorem nom_svar_subst_comm_nom {N : Set ℕ} {ψ : Form N} {new old : NOM N} {s v : SVAR} :
    (ψ[s // v])[new // old] = (ψ[new // old])[s // v] := by
  induction ψ with
  | bttm => simp only [subst_svar_bttm, nom_subst_nom_bttm]
  | prop _ => simp only [subst_svar_prop, nom_subst_nom_prop]
  | svar _ =>
      simp only [subst_svar_svar, nom_subst_nom_svar]
      split <;> simp only [nom_subst_nom_svar]
  | nom _ =>
      simp only [subst_svar_nom, nom_subst_nom_nom]
      split <;> simp only [subst_svar_nom]
  | impl _ _ iha ihb => simp only [subst_svar_impl, nom_subst_nom_impl, iha, ihb]
  | box _ ih => simp only [subst_svar_box, nom_subst_nom_box, ih]
  | bind _ _ ih =>
      simp only [subst_svar_bind, nom_subst_nom_bind]
      split <;> simp only [nom_subst_nom_bind, ih]

/-- Substituting `s` for `v` and then renaming `old` to `new` equals renaming `old` to `new` first
and substituting `if s = old then new else s` for `v`. -/
theorem subst_nom_nom_subst {N : Set ℕ} {ψ : Form N} {s : NOM N} {v : SVAR} {new old : NOM N} :
    (ψ[s // v])[new // old] = (ψ[new // old])[(if s = old then new else s) // v] := by
  induction ψ with
  | bttm => simp only [subst_nom_bttm, nom_subst_nom_bttm]
  | prop _ => simp only [subst_nom_prop, nom_subst_nom_prop]
  | svar _ =>
      simp only [subst_nom_svar, nom_subst_nom_svar]
      split
      · simp only [nom_subst_nom_nom]
        split <;> simp only [*]
      · simp only [nom_subst_nom_svar]
  | nom _ =>
      simp only [subst_nom_nom, nom_subst_nom_nom]
      split <;> simp only [subst_nom_nom]
  | impl _ _ iha ihb => simp only [subst_nom_impl, nom_subst_nom_impl, iha, ihb]
  | box _ ih => simp only [subst_nom_box, nom_subst_nom_box, ih]
  | bind _ _ ih =>
      simp only [subst_nom_bind, nom_subst_nom_bind]
      split <;> simp only [nom_subst_nom_bind, ih]

/-- Nominal substitution distributes over `□`. -/
lemma nom_subst_box {N : Set ℕ} {ψ : Form N} {new old : NOM N} :
    nom_subst_nom (□ ψ) new old = □ (nom_subst_nom ψ new old) :=
  nom_subst_nom_box ψ new old

/-- Nominal substitution distributes over `◇`. -/
lemma nom_subst_diamond {N : Set ℕ} {ψ : Form N} {new old : NOM N} :
    nom_subst_nom (◇ ψ) new old = ◇ (nom_subst_nom ψ new old) := by
  simp only [Form.diamond_def, Form.neg_def, nom_subst_nom_impl, nom_subst_nom_bttm,
    nom_subst_nom_box]

/-- Nominal substitution distributes over iterated possibility `iterate_pos`. -/
theorem nom_subst_iterate_pos {N : Set ℕ} {ψ : Form N} {new old : NOM N} {m : ℕ} :
    nom_subst_nom (iterate_pos m ψ) new old = iterate_pos m (nom_subst_nom ψ new old) := by
  induction m generalizing ψ with
  | zero => simp only [iterate_pos_zero]
  | succ _ ih => simp only [iterate_pos_step, nom_subst_diamond, ih]

/-- Nominal substitution distributes over iterated necessity `iterate_nec`. -/
theorem nom_subst_iterate_nec {N : Set ℕ} {ψ : Form N} {new old : NOM N} {n : ℕ} :
    nom_subst_nom (iterate_nec n ψ) new old = iterate_nec n (nom_subst_nom ψ new old) := by
  induction n generalizing ψ with
  | zero => simp only [iterate_nec_zero]
  | succ _ ih => simp only [iterate_nec_step, nom_subst_box, ih]

/-- Nominal substitution leaves a state variable in `v ⋀ φ` untouched. -/
lemma nom_subst_conj_svar {N : Set ℕ} {φ : Form N} {new old : NOM N} (v : SVAR) :
    nom_subst_nom (v ⋀ φ) new old = v ⋀ nom_subst_nom φ new old := by
  simp only [Form.conj_def, Form.neg_def, nom_subst_nom_impl, nom_subst_nom_bttm,
    nom_subst_nom_svar]

/-- Nominal substitution leaves a state variable antecedent in `v ⟶ φ` untouched. -/
lemma nom_subst_imp_svar {N : Set ℕ} {φ : Form N} {new old : NOM N} (v : SVAR) :
    nom_subst_nom (v ⟶ φ) new old = v ⟶ nom_subst_nom φ new old := by
  simp only [nom_subst_nom_impl, nom_subst_nom_svar]

/-- Nominal substitution distributes over `iterate_pos m (v ⋀ φ)`. -/
lemma nom_subst_iterate_pos_svar {N : Set ℕ} {φ : Form N} {new old : NOM N}
    (m : ℕ) (v : SVAR) :
    nom_subst_nom (iterate_pos m (v ⋀ φ)) new old =
      iterate_pos m (v ⋀ nom_subst_nom φ new old) := by
  rw [nom_subst_iterate_pos, nom_subst_conj_svar]

/-- Nominal substitution distributes over `iterate_nec n (v ⟶ φ)`. -/
lemma nom_subst_iterate_nec_svar {N : Set ℕ} {φ : Form N} {new old : NOM N}
    (n : ℕ) (v : SVAR) :
    nom_subst_nom (iterate_nec n (v ⟶ φ)) new old =
      iterate_nec n (v ⟶ nom_subst_nom φ new old) := by
  rw [nom_subst_iterate_nec, nom_subst_imp_svar]

/-- Nominal substitution transforms an `ax_nom` axiom schema into an `ax_nom` instance. -/
theorem nom_subst_ax_nom {N : Set ℕ} {φ : Form N} {v : SVAR} {m n : ℕ} {new old : NOM N} :
    (all v, (iterate_pos m (v ⋀ φ) ⟶ iterate_nec n (v ⟶ φ)))[new // old] =
      all v, (iterate_pos m (v ⋀ φ[new // old]) ⟶ iterate_nec n (v ⟶ φ[new // old])) := by
  simp only [nom_subst_nom_bind, nom_subst_nom_impl, nom_subst_iterate_pos_svar,
    nom_subst_iterate_nec_svar]

/-- Nominal substitution transforms an `ax_q2_nom` axiom schema into an `ax_q2_nom` instance. -/
theorem nom_subst_ax_q2_nom {N : Set ℕ} {φ : Form N} {v : SVAR} {s new old : NOM N} :
    ((all v, φ) ⟶ φ[s // v])[new // old] =
      (all v, φ[new // old]) ⟶ (φ[new // old])[(if s = old then new else s) // v] := by
  simp only [nom_subst_nom_impl, nom_subst_nom_bind, subst_nom_nom_subst]

section New_NOM

/-- Every nominal occurring in a `TotalSet` formula lies strictly below `φ.new_nom`. -/
lemma new_nom_gt {i : NOM TotalSet} {φ : Form TotalSet} :
    nom_occurs i φ → i.letter < φ.new_nom.letter := by
  induction φ with
  | bttm => simp only [nom_occurs_bttm, Bool.false_eq_true, false_implies]
  | prop _ => simp only [nom_occurs_prop, Bool.false_eq_true, false_implies]
  | svar _ => simp only [nom_occurs_svar, Bool.false_eq_true, false_implies]
  | nom _ =>
      simp only [nom_occurs_nom, beq_iff_eq, Form.new_nom_nom]
      intro h
      subst h
      change i.letter.1 < (i + 1).letter.1
      rw [nom_add_letter]
      omega
  | impl ψ χ ih1 ih2 =>
      simp only [nom_occurs_impl, Bool.or_eq_true, Form.new_nom_impl]
      intro h
      change i.letter.1 < (max ψ.new_nom χ.new_nom).letter.1
      rw [nom_max_letter]
      rcases h with ha | hb
      · have h1 : i.letter.1 < _ := ih1 ha; omega
      · have h2 : i.letter.1 < _ := ih2 hb; omega
  | box _ ih => simp only [nom_occurs_box, Form.new_nom_box]; exact ih
  | bind _ _ ih => simp only [nom_occurs_bind, Form.new_nom_bind]; exact ih

/-- The fresh nominal `φ.new_nom` does not occur anywhere in `φ`. -/
lemma new_nom_is_nom {φ : Form TotalSet} : nom_occurs φ.new_nom φ = false := by
  rw [← Bool.eq_false_eq_not_eq_true]
  intro h
  have hlt : φ.new_nom.letter.1 < φ.new_nom.letter.1 := new_nom_gt h
  exact Nat.lt_irrefl _ hlt

/-- Any nominal at or above `φ.new_nom` does not occur in `φ`. -/
lemma ge_new_nom_is_new {x : NOM TotalSet} {φ : Form TotalSet} (h : x ≥ φ.new_nom) :
    nom_occurs x φ = false := by
  rw [← Bool.eq_false_eq_not_eq_true]
  intro habs
  have hlt : x.letter.1 < φ.new_nom.letter.1 := new_nom_gt habs
  rw [nom_ge_letter] at h
  omega

end New_NOM

/-- Nominal occurrence coincides with membership in `φ.list_noms`. -/
theorem occurs_list_noms {N : Set ℕ} {i : NOM N} {φ : Form N} :
    nom_occurs i φ ↔ i ∈ φ.list_noms := by
  induction φ with
  | bttm =>
      simp only [nom_occurs_bttm, Form.list_noms_bttm, Bool.false_eq_true,
        _root_.List.not_mem_nil]
  | prop _ =>
      simp only [nom_occurs_prop, Form.list_noms_prop, Bool.false_eq_true,
        _root_.List.not_mem_nil]
  | svar _ =>
      simp only [nom_occurs_svar, Form.list_noms_svar, Bool.false_eq_true,
        _root_.List.not_mem_nil]
  | nom _ =>
      simp only [nom_occurs_nom, beq_iff_eq, Form.list_noms_nom, _root_.List.mem_singleton]
  | impl _ _ ih1 ih2 =>
      simp only [Form.list_noms_impl, nom_occurs_impl, Bool.or_eq_true, ih1, ih2,
        _root_.List.mem_dedup, _root_.List.mem_merge]
  | box _ ih => simp only [nom_occurs_box, Form.list_noms_box]; exact ih
  | bind _ _ ih => simp only [nom_occurs_bind, Form.list_noms_bind]; exact ih

/-- After substituting a fresh state variable for a nominal, no new nominals appear and the
replaced nominal disappears from the inventory. -/
theorem list_noms_nom_subst_svar {N : Set ℕ} {φ : Form N} {x : SVAR} {old : NOM N}
    (hx : x ≥ φ.new_var) :
    ∀ {k : NOM N}, k ∈ (φ[x // old]).list_noms → k ∈ φ.list_noms ∧ k ≠ old := by
  intro k hk
  induction φ generalizing x with
  | bttm => simp only [nom_subst_svar_bttm, Form.list_noms_bttm, _root_.List.not_mem_nil] at hk
  | prop _ => simp only [nom_subst_svar_prop, Form.list_noms_prop, _root_.List.not_mem_nil] at hk
  | svar _ => simp only [nom_subst_svar_svar, Form.list_noms_svar, _root_.List.not_mem_nil] at hk
  | nom a =>
      by_cases heq : a = old
      · subst heq
        simp only [nom_subst_svar_nom, ite_true, Form.list_noms_svar,
          _root_.List.not_mem_nil] at hk
      · simp only [nom_subst_svar_nom, heq, ite_false, Form.list_noms_nom,
          _root_.List.mem_singleton] at hk
        subst hk
        exact ⟨_root_.List.mem_singleton.mpr rfl, heq⟩
  | impl _ _ ih1 ih2 =>
      have ⟨hx1, hx2⟩ := new_var_geq1 hx
      simp only [nom_subst_svar_impl, Form.list_noms_impl, _root_.List.mem_dedup,
        _root_.List.mem_merge] at hk
      rcases hk with h | h
      · rcases ih1 hx1 h with ⟨hk', hne⟩
        exact ⟨by
          rw [Form.list_noms_impl, _root_.List.mem_dedup, _root_.List.mem_merge]
          exact Or.inl hk', hne⟩
      · rcases ih2 hx2 h with ⟨hk', hne⟩
        exact ⟨by
          rw [Form.list_noms_impl, _root_.List.mem_dedup, _root_.List.mem_merge]
          exact Or.inr hk', hne⟩
  | box _ ih =>
      simp only [nom_subst_svar_box, Form.list_noms_box] at hk
      exact ih (new_var_geq3 hx) hk
  | bind _ _ ih =>
      simp only [nom_subst_svar_bind, Form.list_noms_bind] at hk
      exact ih (new_var_geq2 hx).2 hk

/-- Any nominal occurring after replacing `old` with `new` either was in `φ` (and differs from
`old`) or equals `new`. -/
theorem list_noms_subst {N : Set ℕ} {i : NOM N} {φ : Form N} {old new : NOM N} :
    i ∈ (φ[new // old]).list_noms → ((i ∈ φ.list_noms ∧ i ≠ old) ∨ i = new) := by
  rw [← occurs_list_noms, ← occurs_list_noms]
  intro h
  induction φ with
  | bttm => simp only [nom_subst_nom_bttm, nom_occurs_bttm, Bool.false_eq_true] at h
  | prop _ => simp only [nom_subst_nom_prop, nom_occurs_prop, Bool.false_eq_true] at h
  | svar _ => simp only [nom_subst_nom_svar, nom_occurs_svar, Bool.false_eq_true] at h
  | nom j =>
      simp only [nom_subst_nom_nom] at h
      split at h
      · simp only [nom_occurs_nom, beq_iff_eq] at h
        exact Or.inr h
      · rename_i hne
        simp only [nom_occurs_nom, beq_iff_eq] at h
        subst h
        exact Or.inl ⟨by simp only [nom_occurs_nom, beq_self_eq_true], hne⟩
  | impl _ _ ih1 ih2 =>
      simp only [nom_subst_nom_impl, nom_occurs_impl, Bool.or_eq_true] at h ⊢
      rcases h with hl | hr
      · rcases ih1 hl with ⟨hmem, hne⟩ | hnew
        · exact Or.inl ⟨Or.inl hmem, hne⟩
        · exact Or.inr hnew
      · rcases ih2 hr with ⟨hmem, hne⟩ | hnew
        · exact Or.inl ⟨Or.inr hmem, hne⟩
        · exact Or.inr hnew
  | box _ ih =>
      simp only [nom_subst_nom_box, nom_occurs_box] at h ⊢
      exact ih h
  | bind _ _ ih =>
      simp only [nom_subst_nom_bind, nom_occurs_bind] at h ⊢
      exact ih h

/-- Any nominal occurring in `φ.bulk_subst l_new l_old` either occurred in `φ` outside `l_old` or
belongs to `l_new`. -/
theorem occ_bulk {N : Set ℕ} {i : NOM N} {l_new l_old : List (NOM N)} {φ : Form N}
    (eq_len : l_new.length = l_old.length) :
    nom_occurs i (φ.bulk_subst l_new l_old) → ((i ∈ φ.list_noms ∧ i ∉ l_old) ∨ i ∈ l_new) := by
  intro h
  induction l_new generalizing φ l_old with
  | nil =>
      cases l_old with
      | nil =>
          simp only [Form.bulk_subst_nil_left] at h
          exact Or.inl ⟨occurs_list_noms.mp h, by simp⟩
      | cons _ _ => simp at eq_len
  | cons h_new t_new ih =>
      cases l_old with
      | nil => simp at eq_len
      | cons h_old t_old =>
          simp only [_root_.List.length_cons, Nat.add_right_cancel_iff] at eq_len
          simp only [Form.bulk_subst_cons] at h
          rcases ih eq_len h with ⟨hmem, hnotin⟩ | hmem_tail
          · rcases list_noms_subst hmem with ⟨hφ, hne⟩ | hnew
            · refine Or.inl ⟨hφ, ?_⟩
              simp only [_root_.List.mem_cons, not_or]
              exact ⟨hne, hnotin⟩
            · subst hnew
              exact Or.inr _root_.List.mem_cons_self
          · exact Or.inr (_root_.List.mem_cons_of_mem h_new hmem_tail)

/-- If `i` avoids `l_new` and either is absent from `φ.list_noms` or is overwritten in `l_old`,
then `i` does not occur in `φ.bulk_subst l_new l_old`. -/
theorem nocc_bulk {N : Set ℕ} {i : NOM N} {l_new l_old : List (NOM N)} {φ : Form N}
    (eq_len : l_new.length = l_old.length) :
    ((i ∉ φ.list_noms ∨ i ∈ l_old) ∧ i ∉ l_new) →
      nom_occurs i (φ.bulk_subst l_new l_old) = false := by
  intro ⟨h1, h2⟩
  rw [← Bool.eq_false_eq_not_eq_true]
  intro hocc
  rcases occ_bulk eq_len hocc with ⟨hmem, hnotin⟩ | hmem_new
  · rcases h1 with hnmem | hold
    · exact hnmem hmem
    · exact hnotin hold
  · exact h2 hmem_new

end Nominals

/-- Renaming `i` to a non-occurring nominal `j` and then replacing `j` by `x` equals `φ[x // i]`. -/
lemma dbl_subst_nom {N : Set ℕ} {φ : Form N} {j : NOM N} {x : SVAR} (i : NOM N)
    (h : nom_occurs j φ = false) : φ[j // i][x // j] = φ[x // i] := by
  induction φ with
  | bttm => simp only [nom_subst_nom_bttm, nom_subst_svar_bttm]
  | prop _ => simp only [nom_subst_nom_prop, nom_subst_svar_prop]
  | svar _ => simp only [nom_subst_nom_svar, nom_subst_svar_svar]
  | nom a =>
      simp only [nom_occurs_nom, beq_eq_false_iff_ne, ne_eq] at h
      simp only [nom_subst_nom_nom]
      by_cases hai : a = i
      · simp only [hai, ite_true, nom_subst_svar_nom]
      · simp only [hai, ite_false, nom_subst_svar_nom, Ne.symm h]
  | impl _ _ ih1 ih2 =>
      simp only [nom_occurs_impl, Bool.or_eq_false_iff] at h
      simp only [nom_subst_nom_impl, nom_subst_svar_impl, ih1 h.1, ih2 h.2]
  | box _ ih =>
      simp only [nom_occurs_box] at h
      simp only [nom_subst_nom_box, nom_subst_svar_box, ih h]
  | bind _ _ ih =>
      simp only [nom_occurs_bind] at h
      simp only [nom_subst_nom_bind, nom_subst_svar_bind, ih h]

/-- Replacing `i` by a fresh variable `x` and then substituting nominal `j` for `x` equals
`φ[j // i]`. -/
lemma svar_svar_nom_subst {N : Set ℕ} {φ : Form N} {i j : NOM N} {x : SVAR}
    (h : x ≥ φ.new_var) : φ[x // i][j // x] = φ[j // i] := by
  induction φ with
  | bttm => simp only [nom_subst_svar_bttm, subst_nom_bttm, nom_subst_nom_bttm]
  | prop _ => simp only [nom_subst_svar_prop, subst_nom_prop, nom_subst_nom_prop]
  | svar _ =>
      have hocc := ge_new_var_is_new h
      simp only [occurs_svar, beq_eq_false_iff_ne, ne_eq] at hocc
      simp only [nom_subst_svar_svar, subst_nom_svar, hocc, ite_false, nom_subst_nom_svar]
  | nom _ =>
      simp only [nom_subst_svar_nom, nom_subst_nom_nom]
      split <;> simp only [subst_nom_svar, ite_true, subst_nom_nom]
  | impl _ _ ih1 ih2 =>
      have ⟨h1, h2⟩ := new_var_geq1 h
      simp only [nom_subst_svar_impl, subst_nom_impl, nom_subst_nom_impl, ih1 h1, ih2 h2]
  | box _ ih =>
      simp only [nom_subst_svar_box, subst_nom_box, nom_subst_nom_box, ih (new_var_geq3 h)]
  | bind z _ ih =>
      have ⟨hz, hψ⟩ := new_var_geq2 h
      have hxz : x ≠ z := (diffsvar hz).symm
      simp only [nom_subst_svar_bind, subst_nom_bind, nom_subst_nom_bind, hxz, ite_false, ih hψ]

/-- Substituting a nominal for itself leaves any formula unchanged. -/
lemma nom_subst_self {N : Set ℕ} {φ : Form N} {i : NOM N} : φ[i // i] = φ := by
  induction φ with
  | bttm => simp only [nom_subst_nom_bttm]
  | prop _ => simp only [nom_subst_nom_prop]
  | svar _ => simp only [nom_subst_nom_svar]
  | nom _ =>
      simp only [nom_subst_nom_nom]
      split
      · rename_i ha; subst ha; rfl
      · rfl
  | impl _ _ ih1 ih2 => simp only [nom_subst_nom_impl, ih1, ih2]
  | box _ ih => simp only [nom_subst_nom_box, ih]
  | bind _ _ ih => simp only [nom_subst_nom_bind, ih]

/-- Nominal substitution leaves `Form.new_var` unchanged. -/
lemma eq_new_var {N : Set ℕ} {φ : Form N} {i j : NOM N} : φ.new_var = (φ[i // j]).new_var := by
  induction φ with
  | bttm => simp only [nom_subst_nom_bttm]
  | prop _ => simp only [nom_subst_nom_prop]
  | svar _ => simp only [nom_subst_nom_svar]
  | nom _ =>
      simp only [Form.new_var_nom, nom_subst_nom_nom]
      split <;> simp only [Form.new_var_nom]
  | impl _ _ ih1 ih2 => simp only [Form.new_var_impl, nom_subst_nom_impl, ih1, ih2]
  | box _ ih => simp only [Form.new_var_box, nom_subst_nom_box, ih]
  | bind _ _ ih => simp only [Form.new_var_bind, nom_subst_nom_bind, ih]

end Papers.arxiv_2606_19761
