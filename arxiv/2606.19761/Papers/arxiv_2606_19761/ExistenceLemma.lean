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
public import Papers.arxiv_2606_19761.NomSubstitutions
public import Papers.arxiv_2606_19761.ProofDeduction
public import Papers.arxiv_2606_19761.ProofRules

/-!
# Witnessed Diamond-Successor Existence Prerequisites for Hybrid Logic $L(\forall)$

Formalizes the Henkin witness-conditional machinery supporting the witnessed diamond-successor
existence lemma: nonempty-tail list conjunctions `conjunction'` and their projection rule
`conj'_imp_mem`, the existential witness-conjunction distributivity theorem `l313` and its `MCS`
lift `l313'`, the incremental witness-conditional accumulator `wcond_step` and `wcond` with
monotonicity and step membership, finite premise conjoining `Γ_conjunction_of_premises`, and the
diamond-successor seed `succ_seed` with compactness bound `seed_list_bound`.

## Main declarations

- `Papers.arxiv_2606_19761.conjunction'`, `conjunction'_nil`, `conjunction'_singleton`,
  `conjunction'_cons`, `conj'_imp_mem`: finite list conjunctions and member elimination.
- `Papers.arxiv_2606_19761.has_wit_conj`, `has_wit_conj_def`, `has_wit_conj_ex`, `l313`,
  `l313'`: witnessed-conjunction distributivity under possibility for witnessed `MCS`s.
- `Papers.arxiv_2606_19761.wcond_step`, `wcond_step_def`, `wcond`, `wcond_zero`, `wcond_succ`,
  `wcond_succ_mem`, `wcond_mono`, `wcond_step_mem`: incremental Henkin witness-conditional chain.
- `Papers.arxiv_2606_19761.Γ_conjunction_of_premises`, `succ_seed`, `succ_seed_def`,
  `mem_succ_seed_iff`, `seed_list_bound`: successor seed and finite-list compactness bound.

## Source correspondence

- `arxiv_with_code.tex` (§1.6 Step H; §1.7 §TL-fix; §3 Witnessed
  MCSs; §6 `ExistenceLemma`; Appendix A `Hybrid/ExistenceLemma.lean`).
- `lean-listings/Hybrid-ExistenceLemma.lean`: complete module
  translation.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_19761

open Proof

/-- Finite conjunction of a list of formulas in `Form N`, returning `⊥ ⟶ ⊥` on `[]` and `h` on a
singleton `[h]`. -/
def conjunction' {N : Set ℕ} (L : List (Form N)) : Form N :=
  match L with
  | [] => ⊥ ⟶ ⊥
  | [h] => h
  | h :: t => h ⋀ conjunction' t

/-- `conjunction'` of the empty list is `⊥ ⟶ ⊥`. -/
@[simp]
theorem conjunction'_nil {N : Set ℕ} : conjunction' ([] : List (Form N)) = (⊥ ⟶ ⊥) := rfl

/-- `conjunction'` of a singleton list `[h]` is `h`. -/
@[simp]
theorem conjunction'_singleton {N : Set ℕ} (h : Form N) : conjunction' [h] = h := rfl

/-- `conjunction'` on a nonempty tail splits as a top-level conjunction. -/
lemma conjunction'_cons {N : Set ℕ} {a : Form N} {l : List (Form N)} (h : l ≠ []) :
    conjunction' (a :: l) = a ⋀ conjunction' l := by
  cases l with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

/-- Witnessed-conjunction property for `Γ`: when the first formula is `ex x, ψ`, asserts that
`Γ` contains `◇ (((ex x, ψ) ⟶ ψ[i // x]) ⋀ φ)` for some nominal `i`. -/
def has_wit_conj {N : Set ℕ} (Γ : Set (Form N)) (ψ φ : Form N) : Prop :=
  match ψ with
  | ex x, ψ' => ∃ i : NOM N, ◇ (((ex x, ψ') ⟶ ψ'[i // x]) ⋀ φ) ∈ Γ
  | _ => True

/-- Definitional expansion of `has_wit_conj`. -/
lemma has_wit_conj_def {N : Set ℕ} (Γ : Set (Form N)) (ψ φ : Form N) :
    has_wit_conj Γ ψ φ =
      match ψ with
      | ex x, ψ' => ∃ i : NOM N, ◇ (((ex x, ψ') ⟶ ψ'[i // x]) ⋀ φ) ∈ Γ
      | _ => True := rfl

/-- Characterization of `has_wit_conj` on an existential formula `ex x, ψ`. -/
lemma has_wit_conj_ex {N : Set ℕ} (Γ : Set (Form N)) (x : SVAR) (ψ φ : Form N) :
    has_wit_conj Γ (ex x, ψ) φ ↔ ∃ i : NOM N, ◇ (((ex x, ψ) ⟶ ψ[i // x]) ⋀ φ) ∈ Γ :=
  Iff.rfl

/-- Existential witness distribution under `◇`: if `χ` admits capture-free substitution of fresh
`y` for `x` and `y` occurs in neither `τ` nor `χ`, then `◇ τ` provably implies
`ex y, ◇ (((ex x, χ) ⟶ χ[y // x]) ⋀ τ)`. -/
noncomputable def l313 {N : Set ℕ} {τ χ : Form N} {y x : SVAR}
    (h1 : is_substable χ y x) (h2 : occurs y τ = false) (h3 : occurs y χ = false) :
    ⊢(◇ τ ⟶ ex y, ◇ (((ex x, χ) ⟶ χ[y // x]) ⋀ τ)) := by
  have l1 := Γ_empty.mpr (rename_bound_ex h3 h1)
  have l2 := Γ_empty.mp (Γ_conj_elim_l l1)
  have l3 := @b361 N y (χ[y // x]) (ex x, χ)
  have l4 := mp l3 l2
  have l5 := tautology (@ax_1 N ((ex y, (ex x, χ) ⟶ χ[y // x])) τ)
  have l6 := mp l5 l4
  have l7 := tautology (@imp_refl N τ)
  have l8 := tautology (@conj_intro_hs N τ ((ex y, (ex x, χ) ⟶ χ[y // x])) τ)
  have l9 := mp (mp l8 l6) l7
  have l10 := @b362' N y ((ex x, χ) ⟶ χ[y // x]) τ (notoccurs_notfree h2)
  have l11 := hs l9 l10
  have l12 := diw_impl l11
  have l13 := hs l12 ax_brcn_contrap
  exact l13

/-- Witnessed-conjunction lemma: if `Δ` is a witnessed `MCS` and `◇ φ ∈ Δ`, then
`has_wit_conj Δ ψ φ` holds for every formula `ψ`. -/
lemma l313' {N : Set ℕ} {Δ : Set (Form N)} (mcs : MCS Δ) (wit : witnessed Δ)
    {φ : Form N} (mem : ◇ φ ∈ Δ) : ∀ ψ : Form N, has_wit_conj Δ ψ φ := by
  intro ψ
  rw [has_wit_conj_def]
  split
  · next x σ =>
      have ⟨y, geq, nocc, subst⟩ := (φ ⟶ σ ⟶ all x, ⊥).new_var_properties
      have y_ne_x : y ≠ x :=
        (diffsvar (new_var_geq2 (new_var_geq1 (new_var_geq1 geq).2).2).1).symm
      have hsubst := subst x
      simp only [occurs_impl, Bool.or_eq_false_iff] at nocc
      simp only [is_substable_impl, Bool.and_eq_true] at hsubst
      have hdrv := Γ_theorem (l313 hsubst.2.1 nocc.1 nocc.2.1) Δ
      have mem' := MCS_pf mcs (Γ_mp hdrv (Γ_premise mem))
      rw [witnessed_def] at wit
      have has_wit := wit mem'
      have hgeσ : y ≥ σ.new_var := (new_var_geq1 (new_var_geq1 geq).2).1
      have hgeφ : y ≥ φ.new_var := (new_var_geq1 geq).1
      have hσ : occurs y σ = false := ge_new_var_is_new hgeσ
      have hφ : occurs y φ = false := ge_new_var_is_new hgeφ
      obtain ⟨i, hi⟩ := has_wit
      have heq :
          (◇ (((ex x, σ) ⟶ σ[y // x]) ⋀ φ))[i // y] =
            ◇ (((ex x, σ) ⟶ σ[i // x]) ⋀ φ) := by
        simp only [Form.diamond_def, Form.conj_def, Form.bind_dual_def, Form.neg_def,
          subst_nom_impl, subst_nom_bttm, subst_nom_box, subst_nom_bind, y_ne_x, ite_false,
          subst_nom_noop hσ, subst_nom_noop hφ, rename_svar_nom i x y hgeσ]
      rw [heq] at hi
      exact ⟨i, hi⟩
  · trivial

/-- Every formula belonging to a list `l` is provably implied by `conjunction' l`. -/
noncomputable def conj'_imp_mem {N : Set ℕ} {a : Form N} :
    ∀ {l : List (Form N)}, a ∈ l → ⊢(conjunction' l ⟶ a) := by
  intro l hmem
  induction l with
  | nil => exact absurd hmem _root_.List.not_mem_nil
  | cons h t ih =>
      cases t with
      | nil =>
          have hah : a = h := by simpa only [_root_.List.mem_singleton] using hmem
          subst hah
          rw [conjunction'_singleton]
          exact tautology imp_refl
      | cons b t' =>
          rw [conjunction'_cons (_root_.List.cons_ne_nil _ _)]
          by_cases hc : a = h
          · subst hc; exact tautology conj_elim_l
          · have htl : a ∈ b :: t' := by
              rcases _root_.List.mem_cons.mp hmem with h' | h'
              · exact absurd h' hc
              · exact h'
            exact hs (tautology conj_elim_r) (ih htl)

/-- One incremental Henkin witness-conditional step: if `φ` is `ex x, ψ`, prepend a witness
conditional `(ex x, ψ) ⟶ ψ[i // x]` preserving nonemptiness and `◇ conjunction' _ ∈ Δ`;
otherwise return `p` unchanged. -/
noncomputable def wcond_step {N : Set ℕ} {Δ : Set (Form N)} (mcs : MCS Δ) (wit : witnessed Δ)
    (p : { l : List (Form N) // l ≠ [] ∧ ◇ conjunction' l ∈ Δ }) (φ : Form N) :
    { l : List (Form N) // l ≠ [] ∧ ◇ conjunction' l ∈ Δ } :=
  match φ with
  | ex x, ψ =>
      let hwc : ∃ i : NOM N, ◇ (((ex x, ψ) ⟶ ψ[i // x]) ⋀ conjunction' p.val) ∈ Δ :=
        (has_wit_conj_ex Δ x ψ (conjunction' p.val)).mp (l313' mcs wit p.2.2 (ex x, ψ))
      ⟨((ex x, ψ) ⟶ ψ[hwc.choose // x]) :: p.val,
        ⟨_root_.List.cons_ne_nil _ _, by
          rw [conjunction'_cons p.2.1]
          exact hwc.choose_spec⟩⟩
  | _ => p

/-- Definitional expansion of `wcond_step`. -/
lemma wcond_step_def {N : Set ℕ} {Δ : Set (Form N)} (mcs : MCS Δ) (wit : witnessed Δ)
    (p : { l : List (Form N) // l ≠ [] ∧ ◇ conjunction' l ∈ Δ }) (φ : Form N) :
    wcond_step mcs wit p φ =
      match φ with
      | ex x, ψ =>
          let hwc : ∃ i : NOM N, ◇ (((ex x, ψ) ⟶ ψ[i // x]) ⋀ conjunction' p.val) ∈ Δ :=
            (has_wit_conj_ex Δ x ψ (conjunction' p.val)).mp (l313' mcs wit p.2.2 (ex x, ψ))
          ⟨((ex x, ψ) ⟶ ψ[hwc.choose // x]) :: p.val,
            ⟨_root_.List.cons_ne_nil _ _, by
              rw [conjunction'_cons p.2.1]
              exact hwc.choose_spec⟩⟩
      | _ => p := rfl

/-- Accumulating sequence of nonempty formula lists starting from `[φ]` and adding Henkin witness
conditionals along `enum`, preserving `◇ conjunction' _ ∈ Δ`. -/
noncomputable def wcond {N : Set ℕ} (enum : ℕ → Form N) {Δ : Set (Form N)} (mcs : MCS Δ)
    (wit : witnessed Δ) {φ : Form N} (mem : ◇ φ ∈ Δ) :
    (n : ℕ) → { l : List (Form N) // l ≠ [] ∧ ◇ conjunction' l ∈ Δ }
  | 0 => ⟨[φ], ⟨_root_.List.cons_ne_nil _ _, by rw [conjunction'_singleton]; exact mem⟩⟩
  | n + 1 => wcond_step mcs wit (wcond enum mcs wit mem n) (enum n)

/-- Base equation for `wcond` at stage `0`. -/
@[simp]
lemma wcond_zero {N : Set ℕ} (enum : ℕ → Form N) {Δ : Set (Form N)} (mcs : MCS Δ)
    (wit : witnessed Δ) {φ : Form N} (mem : ◇ φ ∈ Δ) :
    wcond enum mcs wit mem 0 =
      ⟨[φ], ⟨_root_.List.cons_ne_nil _ _, by rw [conjunction'_singleton]; exact mem⟩⟩ := rfl

/-- Step equation for `wcond` at stage `n + 1`. -/
@[simp]
lemma wcond_succ {N : Set ℕ} (enum : ℕ → Form N) {Δ : Set (Form N)} (mcs : MCS Δ)
    (wit : witnessed Δ) {φ : Form N} (mem : ◇ φ ∈ Δ) (n : ℕ) :
    wcond enum mcs wit mem (n + 1) =
      wcond_step mcs wit (wcond enum mcs wit mem n) (enum n) := rfl

/-- Every formula in `wcond` at stage `n` remains in stage `n + 1`. -/
lemma wcond_succ_mem {N : Set ℕ} (enum : ℕ → Form N) {Δ : Set (Form N)} (mcs : MCS Δ)
    (wit : witnessed Δ) {φ : Form N} (mem : ◇ φ ∈ Δ) {a : Form N} {n : ℕ}
    (h : a ∈ (wcond enum mcs wit mem n).val) :
    a ∈ (wcond enum mcs wit mem (n + 1)).val := by
  rw [wcond_succ, wcond_step_def]
  split
  · exact _root_.List.mem_cons_of_mem _ h
  · exact h

/-- Membership in `wcond` is monotone with respect to the stage index. -/
lemma wcond_mono {N : Set ℕ} (enum : ℕ → Form N) {Δ : Set (Form N)} (mcs : MCS Δ)
    (wit : witnessed Δ) {φ : Form N} (mem : ◇ φ ∈ Δ) {a : Form N} {m n : ℕ}
    (hmn : m ≤ n) (h : a ∈ (wcond enum mcs wit mem m).val) :
    a ∈ (wcond enum mcs wit mem n).val := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact wcond_succ_mem enum mcs wit mem ih

/-- If `enum n` is `ex x, σ`, stage `n + 1` of `wcond` contains a Henkin witness conditional
`(ex x, σ) ⟶ σ[i // x]` for some nominal `i`. -/
lemma wcond_step_mem {N : Set ℕ} (enum : ℕ → Form N) {Δ : Set (Form N)} (mcs : MCS Δ)
    (wit : witnessed Δ) {φ : Form N} (mem : ◇ φ ∈ Δ) (n : ℕ) (x : SVAR) (σ : Form N)
    (h : enum n = (ex x, σ)) :
    ∃ i : NOM N, ((ex x, σ) ⟶ σ[i // x]) ∈ (wcond enum mcs wit mem (n + 1)).val := by
  rw [wcond_succ, wcond_step_def, h]
  have hwc : ∃ i : NOM N,
      ◇ (((ex x, σ) ⟶ σ[i // x]) ⋀ conjunction' (wcond enum mcs wit mem n).val) ∈ Δ :=
    (has_wit_conj_ex Δ x σ (conjunction' (wcond enum mcs wit mem n).val)).mp
      (l313' mcs wit (wcond enum mcs wit mem n).2.2 (ex x, σ))
  exact ⟨hwc.choose, _root_.List.mem_cons_self⟩

/-- Conjoin a finite list of `S`-premises that are each derivable from `Γ` into a single
`Γ`-derivation of `conjunction S L`. -/
noncomputable def Γ_conjunction_of_premises {N : Set ℕ} {Γ S : Set (Form N)} (L : List S)
    (h : ∀ x ∈ L, Γ⊢x.val) : Γ⊢conjunction S L := by
  induction L with
  | nil =>
      rw [conjunction_nil]
      exact Γ_theorem (tautology imp_refl) Γ
  | cons hd tl ih =>
      rw [conjunction_cons]
      exact Γ_conj_intro (h hd _root_.List.mem_cons_self)
        (ih (fun x hx ↦ h x (_root_.List.mem_cons_of_mem _ hx)))

/-- Witnessed-successor seed generated from `Δ` and `◇ φ ∈ Δ` along `enum`: the box-reduct
`{χ | □ χ ∈ Δ}` together with all accumulated Henkin witness stages `wcond`. -/
noncomputable def succ_seed {N : Set ℕ} (enum : ℕ → Form N) {Δ : Set (Form N)} (mcs : MCS Δ)
    (wit : witnessed Δ) {φ : Form N} (mem : ◇ φ ∈ Δ) : Set (Form N) :=
  {χ | □ χ ∈ Δ} ∪ {χ | ∃ n : ℕ, χ ∈ (wcond enum mcs wit mem n).val}

/-- Definitional expansion of `succ_seed`. -/
lemma succ_seed_def {N : Set ℕ} (enum : ℕ → Form N) {Δ : Set (Form N)} (mcs : MCS Δ)
    (wit : witnessed Δ) {φ : Form N} (mem : ◇ φ ∈ Δ) :
    succ_seed enum mcs wit mem =
      {χ | □ χ ∈ Δ} ∪ {χ | ∃ n : ℕ, χ ∈ (wcond enum mcs wit mem n).val} := rfl

/-- Membership characterization for `succ_seed`. -/
lemma mem_succ_seed_iff {N : Set ℕ} (enum : ℕ → Form N) {Δ : Set (Form N)} (mcs : MCS Δ)
    (wit : witnessed Δ) {φ : Form N} (mem : ◇ φ ∈ Δ) (χ : Form N) :
    χ ∈ succ_seed enum mcs wit mem ↔
      □ χ ∈ Δ ∨ ∃ n : ℕ, χ ∈ (wcond enum mcs wit mem n).val :=
  Iff.rfl

/-- Compactness bound for `succ_seed`: any finite list drawn from `succ_seed` has every element
either in `{χ | □ χ ∈ Δ}` or in a single stage `wcond ... M`. -/
lemma seed_list_bound {N : Set ℕ} (enum : ℕ → Form N) {Δ : Set (Form N)} (mcs : MCS Δ)
    (wit : witnessed Δ) {φ : Form N} (mem : ◇ φ ∈ Δ)
    (L : List ↑(succ_seed enum mcs wit mem)) :
    ∃ M : ℕ, ∀ x ∈ L, (□ x.val ∈ Δ) ∨ x.val ∈ (wcond enum mcs wit mem M).val := by
  induction L with
  | nil => exact ⟨0, fun _ hx ↦ absurd hx _root_.List.not_mem_nil⟩
  | cons h t ih =>
      obtain ⟨M, hM⟩ := ih
      rcases h.2 with hbox | ⟨n, hn⟩
      · refine ⟨M, fun x hx ↦ ?_⟩
        rcases _root_.List.mem_cons.mp hx with rfl | hxt
        · exact Or.inl hbox
        · exact hM x hxt
      · refine ⟨max n M, fun x hx ↦ ?_⟩
        rcases _root_.List.mem_cons.mp hx with rfl | hxt
        · exact Or.inr (wcond_mono enum mcs wit mem (Nat.le_max_left n M) hn)
        · rcases hM x hxt with hb | hw
          · exact Or.inl hb
          · exact Or.inr (wcond_mono enum mcs wit mem (Nat.le_max_right n M) hw)

end Papers.arxiv_2606_19761
