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
public import Papers.arxiv_2606_19761.Truth

/-!
# Soundness and Consistency of Hybrid Logic $L(\forall)$

Proves semantic substitution lemmas (`svar_substitution`, `nom_substitution`), satisfaction
characterizations for iterated modalities (`sat_iterated_nec`, `sat_iterated_pos`), tautology
soundness via the pointed-model valuation (`model_val_func`, `model_eval`, `taut_sound`),
weak soundness (`WeakSoundness`), strong soundness (`Soundness`), and syntactic consistency
corollaries (`Consistency`, `npf_negpf`, `pos_npf_not`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_19761.generalize_not_free`, `svar_substitution`, `nom_substitution`:
  vacuous generalization and semantic substitution for state variables and nominals.
- `Papers.arxiv_2606_19761.sat_iterated_nec`, `sat_iterated_pos`, `svar_unique_state`:
  iterated modal path characterizations and state-variable uniqueness.
- `Papers.arxiv_2606_19761.model_val_func`, `model_eval`, `taut_sound`:
  soundness of propositional tautologies with respect to Kripke satisfaction.
- `Papers.arxiv_2606_19761.WeakSoundness`, `Soundness`, `Consistency`, `npf_negpf`,
  `pos_npf_not`: weak and strong soundness of the Hilbert calculus and consistency results.

## Source correspondence

- `arxiv_with_code.tex` (§2 Background: soundness; §A
  `Hybrid/Soundness.lean`).
- `lean-listings/Hybrid-Soundness.lean`: complete module
  translation.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_19761

section Lemmas

/-- If `v` is not free in `φ`, then `φ` is semantically equivalent to `all v, φ`. -/
theorem generalize_not_free {N : Set ℕ} {v : SVAR} {φ : Form N} (h1 : is_free v φ = false) :
    ⊨ (φ ⟷ (all v, φ)) := by
  rw [valid_iff]
  intro M s g
  rw [iff_sat]
  constructor
  · intro h2
    induction φ generalizing s g with
    | bttm =>
        rw [Sat_bttm] at h2
        exact False.elim h2
    | prop p =>
        rw [Sat_prop] at h2
        rw [Sat_bind]
        intro _ _
        rw [Sat_prop]
        exact h2
    | svar x =>
        rw [is_free_svar, beq_eq_false_iff_ne, ne_eq] at h1
        rw [Sat_svar] at h2
        rw [Sat_bind]
        intro g' var
        rw [Sat_svar]
        rw [is_variant_iff] at var
        exact h2.trans (var x h1).symm
    | nom _ =>
        rw [Sat_nom] at h2
        rw [Sat_bind]
        intro _ _
        rw [Sat_nom]
        exact h2
    | impl ψ χ ih1 ih2 =>
        rw [is_free_impl, Bool.or_eq_false_iff] at h1
        rw [Sat_impl] at h2
        rw [Sat_bind]
        intro g' var
        rw [Sat_impl]
        intro h
        have hψ : (M, s, g) ⊨ ψ := ih1 h1.1 s g' h g (is_variant_symm.mp var)
        exact ih2 h1.2 s g (h2 hψ) g' var
    | box ψ ih =>
        rw [is_free_box] at h1
        rw [Sat_box] at h2
        rw [Sat_bind]
        intro g' var
        rw [Sat_box]
        intro s' is_neigh
        exact ih h1 s' g (h2 s' is_neigh) g' var
    | bind u ψ ih =>
        rw [is_free_bind, Bool.and_eq_false_iff] at h1
        rcases h1 with h_uv | nfree_in_ψ
        · simp only [bne, Bool.not_eq_false', beq_iff_eq] at h_uv
          subst h_uv
          rw [Sat_bind] at h2 ⊢
          intro g' variant1 g'' variant2
          exact h2 g'' (is_variant_trans variant2 variant1)
        · rw [bind_comm]
          rw [Sat_bind] at h2 ⊢
          intro g' variant_u
          exact ih nfree_in_ψ s g' (h2 g' variant_u)
  · intro h
    rw [Sat_bind] at h
    exact h g (is_variant_refl v)

/-- Semantic substitution lemma for state variables under capture-avoiding `is_substable`. -/
theorem svar_substitution {N : Set ℕ} {M : Model N} {s : M.W} {y x : SVAR} {φ : Form N}
    {g g' : I M.W} (h_subst : is_substable φ y x) (h_var : is_variant g g' x)
    (h_which_var : g' x = g y) :
    ((M, s, g) ⊨ φ[y // x]) ↔ ((M, s, g') ⊨ φ) := by
  induction φ generalizing s g g' with
  | bttm => simp only [subst_svar_bttm, Sat_bttm]
  | prop _ => simp only [subst_svar_prop, Sat_prop]
  | svar z =>
      rw [subst_svar_svar]
      by_cases xz : x = z
      · subst xz
        simp only [ite_true, Sat_svar, h_which_var]
      · simp only [eq_false xz, ite_false, Sat_svar]
        rw [is_variant_iff] at h_var
        rw [h_var z xz]
  | nom _ => simp only [subst_svar_nom, Sat_nom]
  | impl ψ χ ind_hyp_1 ind_hyp_2 =>
      rw [is_substable_impl, Bool.and_eq_true] at h_subst
      have ih1 := ind_hyp_1 (s := s) h_subst.1 h_var h_which_var
      have ih2 := ind_hyp_2 (s := s) h_subst.2 h_var h_which_var
      rw [subst_svar_impl, Sat_impl, Sat_impl, ih1, ih2]
  | box ψ ind_hyp =>
      rw [is_substable_box] at h_subst
      rw [subst_svar_box, Sat_box, Sat_box]
      constructor
      · intro h1 s' s_R_s'
        exact (ind_hyp (s := s') h_subst h_var h_which_var).mp (h1 s' s_R_s')
      · intro h1 s' s_R_s'
        exact (ind_hyp (s := s') h_subst h_var h_which_var).mpr (h1 s' s_R_s')
  | bind v ψ ind_hyp =>
      cases x_free : is_free x ψ with
      | true =>
          by_cases x_v : x = v
          · simp only [subst_svar_bind, x_v, ite_true]
            subst x_v
            have hnf : is_free x (all x, ψ) = false := by
              simp only [is_free_bind, bne_self_eq_false, Bool.false_and]
            have hgen := generalize_not_free hnf
            rw [valid_iff] at hgen
            constructor
            · intro h
              have hg := (iff_sat.mp (hgen M s g)).mp h
              rw [Sat_bind] at hg
              exact hg g' (is_variant_symm.mp h_var)
            · intro h
              have hg' := (iff_sat.mp (hgen M s g')).mp h
              rw [Sat_bind] at hg'
              exact hg' g h_var
          · by_cases y_v : y = v
            · simp only [is_substable_bind, x_free, Bool.true_beq, Bool.false_eq_true, ite_false,
                y_v, bne_self_eq_false, Bool.false_and, Bool.false_eq_true] at h_subst
            · simp only [is_substable_bind, x_free, Bool.true_beq, Bool.false_eq_true, ite_false,
                Bool.and_eq_true, bne_iff_ne, ne_eq] at h_subst
              constructor
              · intro h1
                simp only [subst_svar_bind, eq_false x_v, ite_false] at h1
                rw [Sat_bind] at h1 ⊢
                intro f' f'_var_g'_v
                obtain ⟨f, f_var_g_v, f_var_f'_x⟩ :=
                  variant_mirror_property g g' f' h_var (is_variant_symm.mp f'_var_g'_v)
                have t1 : f' x = f y := by
                  have hfy : f y = g y := ((is_variant_iff.mp f_var_g_v) y (Ne.symm y_v)).symm
                  have hf'x : f' x = g' x := (is_variant_iff.mp f'_var_g'_v) x (Ne.symm x_v)
                  rw [hfy, hf'x, h_which_var]
                have t2 : (M, s, f) ⊨ ψ[y // x] := h1 f (is_variant_symm.mpr f_var_g_v)
                exact (ind_hyp (s := s) h_subst.2 f_var_f'_x t1).mp t2
              · intro h1
                simp only [subst_svar_bind, eq_false x_v, ite_false]
                rw [Sat_bind] at h1 ⊢
                intro f f_var_g_v
                obtain ⟨f', f_var_f'_x, f'_var_g'_v⟩ :=
                  variant_mirror_property f g g' f_var_g_v h_var
                have t1 : f' x = f y := by
                  have hfy : f y = g y := (is_variant_iff.mp f_var_g_v) y (Ne.symm y_v)
                  have hf'x : f' x = g' x := (is_variant_iff.mp f'_var_g'_v) x (Ne.symm x_v)
                  rw [hfy, hf'x, h_which_var]
                have t2 : (M, s, f') ⊨ ψ := h1 f' f'_var_g'_v
                exact (ind_hyp (s := s) h_subst.2 f_var_f'_x t1).mpr t2
      | false =>
          have x_nfree : is_free x (all v, ψ) = false := preserve_notfree x v x_free
          rw [(subst_notfree_var x_nfree).1]
          have hgen := generalize_not_free x_nfree
          rw [valid_iff] at hgen
          constructor
          · intro h2
            have hg := (iff_sat.mp (hgen M s g)).mp h2
            rw [Sat_bind] at hg
            exact hg g' (is_variant_symm.mp h_var)
          · intro h2
            have hg' := (iff_sat.mp (hgen M s g')).mp h2
            rw [Sat_bind] at hg'
            exact hg' g h_var

/-- Semantic substitution lemma for replacing a free state variable by a nominal. -/
theorem nom_substitution {N : Set ℕ} {M : Model N} {s : M.W} {φ : Form N} {x : SVAR} {i : NOM N}
    {g g' : I M.W} (h_var : is_variant g g' x) (h_which_var : g' x = M.Vₙ i) :
    ((M, s, g) ⊨ φ[i // x]) ↔ ((M, s, g') ⊨ φ) := by
  induction φ generalizing s g g' with
  | bttm => simp only [subst_nom_bttm, Sat_bttm]
  | prop _ => simp only [subst_nom_prop, Sat_prop]
  | svar y =>
      rw [subst_nom_svar]
      by_cases x_y : x = y
      · subst x_y
        simp only [ite_true, Sat_nom, Sat_svar, h_which_var]
      · simp only [eq_false x_y, ite_false, Sat_svar]
        rw [is_variant_iff] at h_var
        rw [h_var y x_y]
  | nom _ => simp only [subst_nom_nom, Sat_nom]
  | impl ψ χ ih1 ih2 =>
      rw [subst_nom_impl, Sat_impl, Sat_impl, ih1 (s := s) h_var h_which_var,
        ih2 (s := s) h_var h_which_var]
  | box ψ ih =>
      rw [subst_nom_box, Sat_box, Sat_box]
      constructor
      · intro h1 s' s_R_s'
        exact (ih (s := s') h_var h_which_var).mp (h1 s' s_R_s')
      · intro h2 s' s_R_s'
        exact (ih (s := s') h_var h_which_var).mpr (h2 s' s_R_s')
  | bind y ψ ih =>
      rw [subst_nom_bind]
      by_cases x_y : x = y
      · simp only [x_y, ite_true, Sat_bind]
        subst x_y
        constructor
        · intro h1 f f_var_g'_x
          exact h1 f (is_variant_trans f_var_g'_x (is_variant_symm.mp h_var))
        · intro h2 f f_var_g_x
          exact h2 f (is_variant_trans f_var_g_x h_var)
      · simp only [eq_false x_y, ite_false, Sat_bind]
        constructor
        · intro h1 f' f'_var_g'_y
          have t1 : f' x = M.Vₙ i :=
            ((is_variant_iff.mp f'_var_g'_y) x (Ne.symm x_y)).trans h_which_var
          obtain ⟨f, g_var_f_y, f_var_f'_x⟩ :=
            variant_mirror_property g g' f' h_var (is_variant_symm.mp f'_var_g'_y)
          have t2 : (M, s, f) ⊨ ψ[i // x] := h1 f (is_variant_symm.mpr g_var_f_y)
          exact (ih (s := s) f_var_f'_x t1).mp t2
        · intro h2 f f_var_g_y
          obtain ⟨f', g'_var_f'_y, f'_var_f_x⟩ :=
            variant_mirror_property g' g f (is_variant_symm.mp h_var)
              (is_variant_symm.mp f_var_g_y)
          have t1 : f' x = M.Vₙ i :=
            ((is_variant_iff.mp g'_var_f'_y) x (Ne.symm x_y)).symm.trans h_which_var
          have t2 : (M, s, f') ⊨ ψ := h2 f' (is_variant_symm.mp g'_var_f'_y)
          exact (ih (s := s) (is_variant_symm.mp f'_var_f_x) t1).mpr t2

/-- Satisfaction of an `n`-fold necessity prefix reduces to universal quantification over
`n`-step reachable worlds. -/
theorem sat_iterated_nec {N : Set ℕ} {M : Model N} {s : M.W} {g : I M.W} {n : Nat} {φ : Form N} :
    ((M, s, g) ⊨ iterate_nec n φ) ↔ (∀ s' : M.W, path M.R s s' n → (M, s', g) ⊨ φ) := by
  induction n generalizing φ with
  | zero =>
      rw [iterate_nec_zero]
      simp only [path_zero]
      constructor
      · intro h _ hs'
        rw [← hs']
        exact h
      · intro h
        exact h s rfl
  | succ m ih =>
      constructor
      · intro h1 s' ex_path1
        rw [iter_nec_succ] at h1
        rw [path_succ] at ex_path1
        obtain ⟨i, i_R_s', ex_path2⟩ := ex_path1
        have hbox := ih.mp h1 i ex_path2
        rw [Sat_box] at hbox
        exact hbox s' i_R_s'
      · intro h2
        rw [iter_nec_succ, ih]
        intro i ex_path2
        rw [Sat_box]
        intro s' i_R_s'
        exact h2 s' (path_succ.mpr ⟨i, i_R_s', ex_path2⟩)

/-- Satisfaction of an `n`-fold possibility prefix reduces to existence of an `n`-step reachable
witness world. -/
theorem sat_iterated_pos {N : Set ℕ} {M : Model N} {s : M.W} {g : I M.W} {n : Nat} {φ : Form N} :
    ((M, s, g) ⊨ iterate_pos n φ) ↔ (∃ s' : M.W, path M.R s s' n ∧ (M, s', g) ⊨ φ) := by
  induction n generalizing φ with
  | zero =>
      rw [iterate_pos_zero]
      simp only [path_zero]
      constructor
      · intro h
        exact ⟨s, rfl, h⟩
      · intro ⟨s', s_s', s'_sat_φ⟩
        rw [s_s']
        exact s'_sat_φ
  | succ m ih =>
      constructor
      · intro h1
        rw [iter_pos_succ] at h1
        obtain ⟨s', ex_path1, s'_pos_φ⟩ := ih.mp h1
        rw [pos_sat] at s'_pos_φ
        obtain ⟨s'', s'_R_s'', s''_φ⟩ := s'_pos_φ
        exact ⟨s'', path_succ.mpr ⟨s', s'_R_s'', ex_path1⟩, s''_φ⟩
      · intro h2
        rw [iter_pos_succ]
        obtain ⟨s', exist, s'_φ⟩ := h2
        rw [path_succ] at exist
        obtain ⟨s'', s''_R_s', ex_path2⟩ := exist
        have s''_pos_φ : (M, s'', g) ⊨ ◇ φ := pos_sat.mpr ⟨s', s''_R_s', s'_φ⟩
        exact ih.mpr ⟨s'', ex_path2, s''_pos_φ⟩

/-- A state variable `v` can be satisfied by at most one world under a fixed assignment `g`. -/
theorem svar_unique_state {N : Set ℕ} {M : Model N} {s : M.W} {g : I M.W} {v : SVAR} :
    ((M, s, g) ⊨ Form.svar v) → (∀ r : M.W, ((M, r, g) ⊨ Form.svar v) → r = s) := by
  intro h1 r h2
  rw [Sat_svar] at h1 h2
  exact h2.trans h1.symm

end Lemmas

section Tautologies

/-- Semantic Boolean valuation induced by a pointed Kripke model `(M, s, g)`. -/
noncomputable def model_val_func {N : Set ℕ} (M : Model N) (s : M.W) (g : I M.W) :
    Form N → Bool :=
  fun φ ↦ by classical exact if (M, s, g) ⊨ φ then true else false

/-- Definitional expansion of `model_val_func`. -/
lemma model_val_func_def {N : Set ℕ} (M : Model N) (s : M.W) (g : I M.W) (φ : Form N) :
    model_val_func M s g φ =
      @ite Bool ((M, s, g) ⊨ φ) (Classical.propDecidable _) true false := rfl

/-- Characterization of `model_val_func` evaluating to `true`. -/
@[simp] theorem model_val_func_eq_true {N : Set ℕ} {M : Model N} {s : M.W} {g : I M.W}
    {φ : Form N} :
    model_val_func M s g φ = true ↔ (M, s, g) ⊨ φ := by
  classical
  rw [model_val_func_def]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨False.elim, fun hp ↦ absurd hp h⟩

/-- Characterization of `model_val_func` evaluating to `false`. -/
@[simp] theorem model_val_func_eq_false {N : Set ℕ} {M : Model N} {s : M.W} {g : I M.W}
    {φ : Form N} :
    model_val_func M s g φ = false ↔ (M, s, g) ⊭ φ := by
  rw [← Bool.not_eq_true, model_val_func_eq_true]

/-- Boolean propositional evaluation `Eval N` induced by a pointed Kripke model `(M, s, g)`. -/
noncomputable def model_eval {N : Set ℕ} (M : Model N) (s : M.W) (g : I M.W) : Eval N :=
  let f := model_val_func M s g
  have p1 : f ⊥ = false := by
    rw [model_val_func_eq_false, Sat_bttm]
    exact id
  have p2 : ∀ φ ψ : Form N, (f (φ ⟶ ψ) = true) ↔ (¬(f φ) = true ∨ (f ψ) = true) := by
    intro φ ψ
    simp only [f, model_val_func_eq_true, Sat_impl]
    tauto
  ⟨f, p1, p2⟩

/-- Evaluation function of `model_eval M s g` applied to `φ` equals `model_val_func M s g φ`. -/
@[simp] theorem model_eval_f_apply {N : Set ℕ} (M : Model N) (s : M.W) (g : I M.W)
    (φ : Form N) :
    (model_eval M s g).f φ = model_val_func M s g φ := rfl

/-- Every propositional tautology is valid across all Kripke models. -/
theorem taut_sound {N : Set ℕ} {φ : Form N} : Tautology φ → ⊨ φ := by
  intro h
  rw [valid_iff]
  intro M s g
  rw [tautology_def] at h
  have he := h (model_eval M s g)
  rw [model_eval_f_apply, model_val_func_eq_true] at he
  exact he

end Tautologies

/-- Weak soundness: every formula provable in the Hilbert calculus is globally valid. -/
theorem WeakSoundness {N : Set ℕ} {φ : Form N} : (⊢ φ) → (⊨ φ) := by
  intro pf
  induction pf with
  | tautology h => exact taut_sound h
  | ax_k =>
      rw [valid_iff]
      intro M s g
      rw [Sat_impl, Sat_impl]
      intro nec_impl nec_phi
      rw [Sat_box] at nec_impl nec_phi ⊢
      intro s' rel
      exact (nec_impl s' rel) (nec_phi s' rel)
  | ax_q1 _ _ p =>
      rw [valid_iff]
      intro M s g
      rw [Sat_impl, Sat_impl, Sat_bind]
      intro h1 h2 g' variant
      have hgen := generalize_not_free p
      rw [valid_iff] at hgen
      have h3 := (iff_sat.mp (hgen M s g)).mp h2
      rw [Sat_bind] at h3
      have h4 := h3 g' variant
      have h5 := h1 g' variant
      rw [Sat_impl] at h5
      exact h5 h4
  | ax_q2_svar _ x y h_subst =>
      classical
      rw [valid_iff]
      intro M s g
      rw [Sat_impl]
      intro h
      let g' : I M.W := fun v ↦ if v ≠ x then g v else g y
      have h_var : is_variant g g' x := by
        rw [is_variant_iff]
        intro v x_not_v
        simp [g', Ne.symm x_not_v]
      have h_which_var : g' x = g y := by simp [g']
      rw [svar_substitution h_subst h_var h_which_var]
      rw [Sat_bind] at h
      exact h g' (is_variant_symm.mp h_var)
  | ax_q2_nom _ x i =>
      classical
      rw [valid_iff]
      intro M s g
      rw [Sat_impl]
      intro h
      let g' : I M.W := fun v ↦ if v ≠ x then g v else M.Vₙ i
      have h_var : is_variant g g' x := by
        rw [is_variant_iff]
        intro v x_not_v
        simp [g', Ne.symm x_not_v]
      have h_which_var : g' x = M.Vₙ i := by simp [g']
      rw [nom_substitution h_var h_which_var]
      rw [Sat_bind] at h
      exact h g' (is_variant_symm.mp h_var)
  | ax_name v =>
      classical
      rw [valid_iff]
      intro M s g
      rw [ex_sat]
      let g' : I M.W := fun x ↦ if v = x then s else g x
      refine ⟨g', ?_, ?_⟩
      · rw [is_variant_iff]
        intro y v_not_y
        simp [g', v_not_y]
      · rw [Sat_svar]
        simp [g']
  | ax_nom m n =>
      rw [valid_iff]
      intro M s g
      rw [Sat_bind]
      intro g' _
      rw [Sat_impl]
      intro h
      rw [sat_iterated_pos] at h
      rw [sat_iterated_nec]
      intro s'' _
      rw [Sat_impl]
      intro s''_sat_v
      obtain ⟨s', _, s'_sat⟩ := h
      rw [and_sat] at s'_sat
      have s''_is_s' := svar_unique_state s'_sat.1 s'' s''_sat_v
      rw [s''_is_s']
      exact s'_sat.2
  | ax_brcn =>
      rw [valid_iff]
      intro M s g
      rw [Sat_impl]
      intro h
      rw [Sat_box]
      intro s' sRs'
      rw [Sat_bind] at h ⊢
      intro g' g'_var_g_v
      have hbox := h g' g'_var_g_v
      rw [Sat_box] at hbox
      exact hbox s' sRs'
  | general _ _ ih =>
      rw [valid_iff] at ih ⊢
      intro M s _
      rw [Sat_bind]
      intro g' _
      exact ih M s g'
  | necess _ ih =>
      rw [valid_iff] at ih ⊢
      intro M _ g
      rw [Sat_box]
      intro s' _
      exact ih M s' g
  | mp _ _ ih_maj ih_min =>
      rw [valid_iff] at ih_maj ih_min ⊢
      intro M s g
      have hmaj := ih_maj M s g
      rw [Sat_impl] at hmaj
      exact hmaj (ih_min M s g)

/-- Strong soundness: syntactic consequence from a premise set `Γ` implies semantic entailment. -/
theorem Soundness {N : Set ℕ} {Γ : Set (Form N)} {φ : Form N} : (Γ ⊢ φ) → (Γ ⊨ φ) := by
  intro h
  rw [syntacticConsequence_def] at h
  obtain ⟨L, conseq⟩ := h
  exact SetEntailment Γ ⟨L, WeakSoundness conseq⟩

/-- Syntactic consistency: falsum `⊥` is not provable in the Hilbert calculus. -/
theorem Consistency : ∀ {N : Set ℕ}, ⊬ (@Form.bttm N) := by
  intro N habs
  have bot_valid := WeakSoundness habs
  rw [valid_iff] at bot_valid
  let M : Model N := ⟨ℕ, fun _ _ ↦ True, fun _ ↦ ∅, fun _ ↦ 0⟩
  let g : I M.W := fun _ ↦ 0
  have hbot := bot_valid M 0 g
  rw [Sat_bttm] at hbot
  exact hbot

/-- If `∼φ` is provable, then `φ` is not provable. -/
theorem npf_negpf {N : Set ℕ} {φ : Form N} : (⊢ (∼φ)) → ⊬ φ := by
  intro h habs
  rw [Form.neg_def] at h
  exact Consistency (Proof.mp h habs)

/-- If `◇ φ` is provable, then `∼φ` is not provable. -/
theorem pos_npf_not {N : Set ℕ} {φ : Form N} : (⊢ (◇ φ)) → ⊬ (∼φ) := by
  intro h habs
  rw [Form.diamond_def, Form.neg_def] at h
  exact Consistency (Proof.mp h (Proof.necess habs))

end Papers.arxiv_2606_19761
