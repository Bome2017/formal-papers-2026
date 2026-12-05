module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Carlos Pereira, Victor
   Barroso-Nascimento, Elaine Pimentel, "Glivenko's theorems from an ecumenical perspective",
   arXiv:2605.02450 (v1), https://arxiv.org/abs/2605.02450v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_02450.FirstOrderSyntax

/-!
# Prawitz's Ecumenical Natural Deduction System NE and Internal Glivenko Theorems

Formalization of Prawitz's first-order ecumenical natural deduction system $\mathsf{NE}$ and the
internal Glivenko theorems relating classical main operators and their intuitionistic counterparts.

## Main declarations

- `Papers.arxiv_2605_02450.NEDerives`: natural deduction derivability relation
  $\Gamma \vdash_{\mathsf{NE}} \varphi$ for `NEFormula`, encompassing intuitionistic rules
  (`imp_int_int`, `imp_elim_int`, `or_int_left_int`, `or_int_right_int`, `or_elim_int`,
  `ex_int_int`, `ex_elim_int`), classical rules (`imp_int_class`, `imp_elim_class`,
  `or_int_class`, `or_elim_class`, `ex_int_class`, `ex_elim_class`, `atom_int_class`,
  `atom_elim_class`), and neutral rules (`and_int`, `and_elim_left`, `and_elim_right`, `bot_elim`,
  `all_int`, `all_elim`).
- `Papers.arxiv_2605_02450.NEDerives.mono`, `cut`, `substBoundDerives`, `weakenDerives`,
  `substLastDerives`, `neg_int`, `neg_elim`: structural and derived negation rules for
  $\mathsf{NE}$.
- `Papers.arxiv_2605_02450.ne_or_class_double_neg`, `ne_imp_class_double_neg`,
  `ne_ex_class_double_neg`, `ne_atom_class_double_neg`: double-negation derivations for classical
  connectives and classical atomic predicates.
- `Papers.arxiv_2605_02450.ne_replaceMainClassicalOp_derives`,
  `Papers.arxiv_2605_02450.ne_double_neg_replaceMainClassicalOp_derives`: derivability of $C$ from
  $C^{*}$ (for all $C$) and from $\neg\neg C^{*}$ (for classical-main-operator $C$).
- `Papers.arxiv_2605_02450.ne_internal_glivenko_first`: first internal Glivenko theorem
  $C \vdash_{\mathsf{NE}} \neg\neg C^{*}$ for classical-main-operator formulas.
- `Papers.arxiv_2605_02450.ne_internal_glivenko_second`: second internal Glivenko theorem
  $\neg C \vdash_{\mathsf{NE}} \neg C^{*}$ for classical-main-operator formulas.

## Source correspondence

- `arXiv:2605.02450v1` Section 2, Figure 1: Prawitz's ecumenical natural deduction system
  $\mathsf{NE}$ (`NEDerives`).
- `arXiv:2605.02450v1` Section 2, Theorem 3: first internal Glivenko theorem
  (`ne_internal_glivenko_first` and `ne_internal_glivenko_first_singleton`), including the
  explicit classical atomic predicate case alongside the displayed proof trees for
  $\vee_c$, $\to_c$, and $\exists_c$.
- `arXiv:2605.02450v1` Section 2, Theorem 4: second internal Glivenko theorem
  (`ne_internal_glivenko_second` and `ne_internal_glivenko_second_singleton`), derived via
  $C^{*} \vdash_{\mathsf{NE}} C$ (`ne_replaceMainClassicalOp_derives`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_02450

open FirstOrder Language

universe u v w

/-- Natural deduction derivability `Γ ⊢_NE φ` in Prawitz's first-order ecumenical system `NE`. -/
inductive NEDerives {L : Language.{u, v}} {α : Type w} :
    ∀ {n : ℕ}, Set (NEFormula L α n) → NEFormula L α n → Prop
  | hyp {n : ℕ} {Γ : Set (NEFormula L α n)} {φ : NEFormula L α n}
      (h : φ ∈ Γ) : NEDerives Γ φ
  | imp_int_int {n : ℕ} {Γ : Set (NEFormula L α n)} {φ ψ : NEFormula L α n} :
      NEDerives (insert φ Γ) ψ → NEDerives Γ (φ.imp .int ψ)
  | imp_elim_int {n : ℕ} {Γ : Set (NEFormula L α n)} {φ ψ : NEFormula L α n} :
      NEDerives Γ (φ.imp .int ψ) → NEDerives Γ φ → NEDerives Γ ψ
  | or_int_left_int {n : ℕ} {Γ : Set (NEFormula L α n)} (φ ψ : NEFormula L α n) :
      NEDerives Γ φ → NEDerives Γ (φ.or .int ψ)
  | or_int_right_int {n : ℕ} {Γ : Set (NEFormula L α n)} (φ ψ : NEFormula L α n) :
      NEDerives Γ ψ → NEDerives Γ (φ.or .int ψ)
  | or_elim_int {n : ℕ} {Γ : Set (NEFormula L α n)} {φ ψ χ : NEFormula L α n} :
      NEDerives Γ (φ.or .int ψ) → NEDerives (insert φ Γ) χ → NEDerives (insert ψ Γ) χ →
        NEDerives Γ χ
  | ex_int_int {n : ℕ} {Γ : Set (NEFormula L α n)} (φ : NEFormula L α (n + 1))
      (t : L.Term (α ⊕ Fin n)) :
      NEDerives Γ (φ.substLast t) → NEDerives Γ (.ex .int φ)
  | ex_elim_int {n : ℕ} {Γ : Set (NEFormula L α n)} {φ : NEFormula L α (n + 1)}
      {ψ : NEFormula L α n} :
      NEDerives Γ (.ex .int φ) →
        NEDerives (insert φ (NEFormula.weakenLast '' Γ)) ψ.weakenLast →
        NEDerives Γ ψ
  | imp_int_class {n : ℕ} {Γ : Set (NEFormula L α n)} {φ ψ : NEFormula L α n} :
      NEDerives (insert φ (insert ψ.neg Γ)) .bot → NEDerives Γ (φ.imp .class ψ)
  | imp_elim_class {n : ℕ} {Γ : Set (NEFormula L α n)} {φ ψ : NEFormula L α n} :
      NEDerives Γ (φ.imp .class ψ) → NEDerives Γ φ → NEDerives Γ ψ.neg → NEDerives Γ .bot
  | or_int_class {n : ℕ} {Γ : Set (NEFormula L α n)} {φ ψ : NEFormula L α n} :
      NEDerives (insert φ.neg (insert ψ.neg Γ)) .bot → NEDerives Γ (φ.or .class ψ)
  | or_elim_class {n : ℕ} {Γ : Set (NEFormula L α n)} {φ ψ : NEFormula L α n} :
      NEDerives Γ (φ.or .class ψ) → NEDerives Γ φ.neg → NEDerives Γ ψ.neg → NEDerives Γ .bot
  | ex_int_class {n : ℕ} {Γ : Set (NEFormula L α n)} {φ : NEFormula L α (n + 1)} :
      NEDerives (insert (.all φ.neg) Γ) .bot → NEDerives Γ (.ex .class φ)
  | ex_elim_class {n : ℕ} {Γ : Set (NEFormula L α n)} {φ : NEFormula L α (n + 1)} :
      NEDerives Γ (.ex .class φ) → NEDerives Γ (.all φ.neg) → NEDerives Γ .bot
  | atom_int_class {n l : ℕ} {Γ : Set (NEFormula L α n)} (R : L.Relations l)
      (ts : Fin l → L.Term (α ⊕ Fin n)) :
      NEDerives (insert (NEFormula.atom .int R ts).neg Γ) .bot →
        NEDerives Γ (.atom .class R ts)
  | atom_elim_class {n l : ℕ} {Γ : Set (NEFormula L α n)} (R : L.Relations l)
      (ts : Fin l → L.Term (α ⊕ Fin n)) :
      NEDerives Γ (.atom .class R ts) → NEDerives Γ (NEFormula.atom .int R ts).neg →
        NEDerives Γ .bot
  | and_int {n : ℕ} {Γ : Set (NEFormula L α n)} {φ ψ : NEFormula L α n} :
      NEDerives Γ φ → NEDerives Γ ψ → NEDerives Γ (φ.and ψ)
  | and_elim_left {n : ℕ} {Γ : Set (NEFormula L α n)} {φ ψ : NEFormula L α n} :
      NEDerives Γ (φ.and ψ) → NEDerives Γ φ
  | and_elim_right {n : ℕ} {Γ : Set (NEFormula L α n)} {φ ψ : NEFormula L α n} :
      NEDerives Γ (φ.and ψ) → NEDerives Γ ψ
  | bot_elim {n : ℕ} {Γ : Set (NEFormula L α n)} (φ : NEFormula L α n) :
      NEDerives Γ .bot → NEDerives Γ φ
  | all_int {n : ℕ} {Γ : Set (NEFormula L α n)} {φ : NEFormula L α (n + 1)} :
      NEDerives (NEFormula.weakenLast '' Γ) φ → NEDerives Γ (.all φ)
  | all_elim {n : ℕ} {Γ : Set (NEFormula L α n)} (φ : NEFormula L α (n + 1))
      (t : L.Term (α ⊕ Fin n)) :
      NEDerives Γ (.all φ) → NEDerives Γ (φ.substLast t)

namespace NEDerives

section Structural

variable {L : Language.{u, v}} {α : Type w}

/-- Context monotonicity (weakening) for `NEDerives`. -/
theorem mono {n : ℕ} {Γ Δ : Set (NEFormula L α n)} {φ : NEFormula L α n}
    (h : NEDerives Γ φ) (hsub : Γ ⊆ Δ) : NEDerives Δ φ := by
  induction h with
  | hyp hmem => exact hyp (hsub hmem)
  | imp_int_int _ ih => exact imp_int_int (ih (Set.insert_subset_insert hsub))
  | imp_elim_int _ _ ih₁ ih₂ => exact imp_elim_int (ih₁ hsub) (ih₂ hsub)
  | or_int_left_int φ ψ _ ih => exact or_int_left_int φ ψ (ih hsub)
  | or_int_right_int φ ψ _ ih => exact or_int_right_int φ ψ (ih hsub)
  | or_elim_int _ _ _ ih₁ ih₂ ih₃ =>
    exact or_elim_int (ih₁ hsub) (ih₂ (Set.insert_subset_insert hsub))
      (ih₃ (Set.insert_subset_insert hsub))
  | ex_int_int φ t _ ih => exact ex_int_int φ t (ih hsub)
  | ex_elim_int _ _ ih₁ ih₂ =>
    exact ex_elim_int (ih₁ hsub) (ih₂ (Set.insert_subset_insert (Set.image_mono hsub)))
  | imp_int_class _ ih =>
    exact imp_int_class (ih (Set.insert_subset_insert (Set.insert_subset_insert hsub)))
  | imp_elim_class _ _ _ ih₁ ih₂ ih₃ => exact imp_elim_class (ih₁ hsub) (ih₂ hsub) (ih₃ hsub)
  | or_int_class _ ih =>
    exact or_int_class (ih (Set.insert_subset_insert (Set.insert_subset_insert hsub)))
  | or_elim_class _ _ _ ih₁ ih₂ ih₃ => exact or_elim_class (ih₁ hsub) (ih₂ hsub) (ih₃ hsub)
  | ex_int_class _ ih => exact ex_int_class (ih (Set.insert_subset_insert hsub))
  | ex_elim_class _ _ ih₁ ih₂ => exact ex_elim_class (ih₁ hsub) (ih₂ hsub)
  | atom_int_class R ts _ ih => exact atom_int_class R ts (ih (Set.insert_subset_insert hsub))
  | atom_elim_class R ts _ _ ih₁ ih₂ => exact atom_elim_class R ts (ih₁ hsub) (ih₂ hsub)
  | and_int _ _ ih₁ ih₂ => exact and_int (ih₁ hsub) (ih₂ hsub)
  | and_elim_left _ ih => exact and_elim_left (ih hsub)
  | and_elim_right _ ih => exact and_elim_right (ih hsub)
  | bot_elim φ _ ih => exact bot_elim φ (ih hsub)
  | all_int _ ih => exact all_int (ih (Set.image_mono hsub))
  | all_elim φ t _ ih => exact all_elim φ t (ih hsub)

/-- Admissibility of cut in `NEDerives`. -/
theorem cut {n : ℕ} {Γ : Set (NEFormula L α n)} {φ ψ : NEFormula L α n}
    (hφ : NEDerives Γ φ) (hψ : NEDerives (insert φ Γ) ψ) : NEDerives Γ ψ :=
  imp_elim_int (imp_int_int hψ) hφ

private theorem image_substBound_weakenLast {n m : ℕ} (Γ : Set (NEFormula L α n))
    (σ : Fin n → L.Term (α ⊕ Fin m)) :
    (fun χ : NEFormula L α (n + 1) ↦ χ.substBound (liftSubst σ)) '' (NEFormula.weakenLast '' Γ) =
      NEFormula.weakenLast '' ((fun ψ : NEFormula L α n ↦ ψ.substBound σ) '' Γ) := by
  ext χ
  simp [NEFormula.weakenLast_substBound]

/-- Simultaneous bound-variable substitution preserves `NEDerives`. -/
theorem substBoundDerives {n m : ℕ} {Γ : Set (NEFormula L α n)} {φ : NEFormula L α n}
    (h : NEDerives Γ φ) (σ : Fin n → L.Term (α ⊕ Fin m)) :
    NEDerives ((fun ψ ↦ ψ.substBound σ) '' Γ) (φ.substBound σ) := by
  induction h generalizing m with
  | hyp hmem => exact hyp (Set.mem_image_of_mem _ hmem)
  | imp_int_int _ ih =>
    simpa only [NEFormula.substBound_imp] using
      imp_int_int (by simpa only [Set.image_insert_eq] using ih σ)
  | imp_elim_int _ _ ih₁ ih₂ =>
    exact imp_elim_int (by simpa only [NEFormula.substBound_imp] using ih₁ σ) (ih₂ σ)
  | or_int_left_int φ ψ _ ih =>
    simpa only [NEFormula.substBound_or] using
      or_int_left_int (φ.substBound σ) (ψ.substBound σ) (ih σ)
  | or_int_right_int φ ψ _ ih =>
    simpa only [NEFormula.substBound_or] using
      or_int_right_int (φ.substBound σ) (ψ.substBound σ) (ih σ)
  | or_elim_int _ _ _ ih₁ ih₂ ih₃ =>
    exact or_elim_int (by simpa only [NEFormula.substBound_or] using ih₁ σ)
      (by simpa only [Set.image_insert_eq] using ih₂ σ)
      (by simpa only [Set.image_insert_eq] using ih₃ σ)
  | ex_int_int φ t _ ih =>
    refine ex_int_int (φ.substBound (liftSubst σ))
      (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) ?_
    rw [NEFormula.substLast_substBound]
    exact ih σ
  | @ex_elim_int _ Γ' φ ψ _ _ ih₁ ih₂ =>
    refine ex_elim_int (by simpa only [NEFormula.substBound_ex] using ih₁ σ) ?_
    have h₂ := ih₂ (liftSubst σ)
    rw [Set.image_insert_eq, image_substBound_weakenLast, ← NEFormula.weakenLast_substBound] at h₂
    exact h₂
  | imp_int_class _ ih =>
    simpa only [NEFormula.substBound_imp] using imp_int_class
      (by simpa only [NEFormula.substBound_neg, NEFormula.substBound_bot,
        Set.image_insert_eq] using ih σ)
  | imp_elim_class _ _ _ ih₁ ih₂ ih₃ =>
    exact imp_elim_class (by simpa only [NEFormula.substBound_imp] using ih₁ σ) (ih₂ σ)
      (by simpa only [NEFormula.substBound_neg] using ih₃ σ)
  | or_int_class _ ih =>
    simpa only [NEFormula.substBound_or] using or_int_class
      (by simpa only [NEFormula.substBound_neg, NEFormula.substBound_bot,
        Set.image_insert_eq] using ih σ)
  | or_elim_class _ _ _ ih₁ ih₂ ih₃ =>
    exact or_elim_class (by simpa only [NEFormula.substBound_or] using ih₁ σ)
      (by simpa only [NEFormula.substBound_neg] using ih₂ σ)
      (by simpa only [NEFormula.substBound_neg] using ih₃ σ)
  | ex_int_class _ ih =>
    refine ex_int_class ?_
    simpa only [NEFormula.substBound_all, NEFormula.substBound_neg, NEFormula.substBound_bot,
      Set.image_insert_eq] using ih σ
  | ex_elim_class _ _ ih₁ ih₂ =>
    exact ex_elim_class (by simpa only [NEFormula.substBound_ex] using ih₁ σ)
      (by simpa only [NEFormula.substBound_all, NEFormula.substBound_neg] using ih₂ σ)
  | atom_int_class R ts _ ih =>
    refine atom_int_class R _ ?_
    simpa only [NEFormula.substBound_atom, NEFormula.substBound_neg, NEFormula.substBound_bot,
      Set.image_insert_eq] using ih σ
  | atom_elim_class R ts _ _ ih₁ ih₂ =>
    refine atom_elim_class R (fun i ↦ (ts i).subst (Sum.elim (Term.var ∘ Sum.inl) σ))
      (by simpa only [NEFormula.substBound_atom] using ih₁ σ) ?_
    simpa only [NEFormula.substBound_atom, NEFormula.substBound_neg] using ih₂ σ
  | and_int _ _ ih₁ ih₂ =>
    simpa only [NEFormula.substBound_and] using and_int (ih₁ σ) (ih₂ σ)
  | and_elim_left _ ih =>
    exact and_elim_left (by simpa only [NEFormula.substBound_and] using ih σ)
  | and_elim_right _ ih =>
    exact and_elim_right (by simpa only [NEFormula.substBound_and] using ih σ)
  | bot_elim φ _ ih =>
    exact bot_elim (φ.substBound σ) (by simpa only [NEFormula.substBound_bot] using ih σ)
  | @all_int _ Γ' φ _ ih =>
    refine all_int ?_
    have h₁ := ih (liftSubst σ)
    rwa [image_substBound_weakenLast] at h₁
  | all_elim φ t _ ih =>
    rw [← NEFormula.substLast_substBound]
    exact all_elim (φ.substBound (liftSubst σ))
      (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
      (by simpa only [NEFormula.substBound_all] using ih σ)

/-- Adding a fresh outermost bound variable preserves `NEDerives`. -/
theorem weakenDerives {n : ℕ} {Γ : Set (NEFormula L α n)} {φ : NEFormula L α n}
    (h : NEDerives Γ φ) : NEDerives (NEFormula.weakenLast '' Γ) φ.weakenLast := by
  have h' := h.substBoundDerives (fun i ↦ &(Fin.castSucc i))
  simpa only [← NEFormula.weakenLast_def] using h'

/-- Instantiating the outermost bound variable with a term preserves `NEDerives`. -/
theorem substLastDerives {n : ℕ} {Γ : Set (NEFormula L α (n + 1))} {φ : NEFormula L α (n + 1)}
    (h : NEDerives Γ φ) (t : L.Term (α ⊕ Fin n)) :
    NEDerives ((fun ψ ↦ ψ.substLast t) '' Γ) (φ.substLast t) := by
  have h' := h.substBoundDerives (Fin.snoc (fun i ↦ &i) t)
  simpa only [← NEFormula.substLast_def] using h'

/-- Derived negation introduction rule in `NE`. -/
theorem neg_int {n : ℕ} {Γ : Set (NEFormula L α n)} {φ : NEFormula L α n}
    (h : NEDerives (insert φ Γ) .bot) : NEDerives Γ φ.neg := by
  rw [NEFormula.neg_def]
  exact imp_int_int h

/-- Derived negation elimination rule in `NE`. -/
theorem neg_elim {n : ℕ} {Γ : Set (NEFormula L α n)} {φ : NEFormula L α n}
    (h₁ : NEDerives Γ φ.neg) (h₂ : NEDerives Γ φ) : NEDerives Γ .bot := by
  rw [NEFormula.neg_def] at h₁
  exact imp_elim_int h₁ h₂

end Structural

end NEDerives

section InternalGlivenko

open NEDerives

variable {L : Language.{u, v}} {α : Type w}

private theorem liftLast_neg {n : ℕ} (φ : NEFormula L α (n + 1)) :
    φ.neg.liftLast = φ.liftLast.neg := by
  rw [NEFormula.liftLast_def, NEFormula.substBound_neg, ← NEFormula.liftLast_def]

/-- Derivation of `¬¬(φ ∨_i ψ)` from `φ ∨_c ψ` in `NE`. -/
theorem ne_or_class_double_neg {n : ℕ} {Γ : Set (NEFormula L α n)} {φ ψ : NEFormula L α n} :
    NEDerives (insert (φ.or .class ψ) Γ) (φ.or .int ψ).neg.neg := by
  apply neg_int
  refine or_elim_class (hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) ?_ ?_
  · apply neg_int
    refine neg_elim (hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) ?_
    exact or_int_left_int φ ψ (hyp (Set.mem_insert _ _))
  · apply neg_int
    refine neg_elim (hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) ?_
    exact or_int_right_int φ ψ (hyp (Set.mem_insert _ _))

/-- Derivation of `¬¬(φ →_i ψ)` from `φ →_c ψ` in `NE`. -/
theorem ne_imp_class_double_neg {n : ℕ} {Γ : Set (NEFormula L α n)} {φ ψ : NEFormula L α n} :
    NEDerives (insert (φ.imp .class ψ) Γ) (φ.imp .int ψ).neg.neg := by
  apply neg_int
  refine neg_elim (hyp (Set.mem_insert _ _)) (imp_int_int (bot_elim ψ ?_))
  refine imp_elim_class
    (hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
    (hyp (Set.mem_insert _ _)) ?_
  apply neg_int
  refine neg_elim
    (hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))) ?_
  exact imp_int_int (hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))

/-- Derivation of `¬¬∃_i x. φ` from `∃_c x. φ` in `NE`. -/
theorem ne_ex_class_double_neg {n : ℕ} {Γ : Set (NEFormula L α n)} {φ : NEFormula L α (n + 1)} :
    NEDerives (insert (NEFormula.ex .class φ) Γ) (NEFormula.ex .int φ).neg.neg := by
  apply neg_int
  refine ex_elim_class (hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (all_int (neg_int ?_))
  have hmem0 : (NEFormula.ex .int φ).neg.weakenLast ∈
      NEFormula.weakenLast '' insert (NEFormula.ex .int φ).neg
        (insert (NEFormula.ex .class φ) Γ) :=
    Set.mem_image_of_mem NEFormula.weakenLast (Set.mem_insert _ _)
  rw [NEFormula.weakenLast_neg, NEFormula.weakenLast_ex] at hmem0
  have hmem : (NEFormula.ex .int φ.liftLast).neg ∈
      insert φ (NEFormula.weakenLast '' insert (NEFormula.ex .int φ).neg
        (insert (NEFormula.ex .class φ) Γ)) :=
    Set.mem_insert_of_mem _ hmem0
  refine neg_elim (hyp hmem) (ex_int_int φ.liftLast (&(Fin.last n)) ?_)
  rw [NEFormula.substLast_liftLast_last]
  exact hyp (Set.mem_insert _ _)

/-- Derivation of `¬¬P_i(ts)` from `P_c(ts)` in `NE`. -/
theorem ne_atom_class_double_neg {n l : ℕ} {Γ : Set (NEFormula L α n)}
    {R : L.Relations l} {ts : Fin l → L.Term (α ⊕ Fin n)} :
    NEDerives (insert (NEFormula.atom .class R ts) Γ) (NEFormula.atom .int R ts).neg.neg := by
  apply neg_int
  exact atom_elim_class R ts (hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    (hyp (Set.mem_insert _ _))

/-- Derivation of `φ ∨_c ψ` from `φ ∨_i ψ` in `NE`. -/
theorem ne_or_int_imp_class {n : ℕ} {Γ : Set (NEFormula L α n)} {φ ψ : NEFormula L α n} :
    NEDerives (insert (φ.or .int ψ) Γ) (φ.or .class ψ) := by
  apply or_int_class
  refine or_elim_int
    (hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))) ?_ ?_
  · exact neg_elim (hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (hyp (Set.mem_insert _ _))
  · exact neg_elim
      (hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
      (hyp (Set.mem_insert _ _))

/-- Derivation of `φ →_c ψ` from `φ →_i ψ` in `NE`. -/
theorem ne_imp_int_imp_class {n : ℕ} {Γ : Set (NEFormula L α n)} {φ ψ : NEFormula L α n} :
    NEDerives (insert (φ.imp .int ψ) Γ) (φ.imp .class ψ) := by
  apply imp_int_class
  exact neg_elim (hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    (imp_elim_int
      (hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
      (hyp (Set.mem_insert _ _)))

/-- Derivation of `∃_c x. φ` from `∃_i x. φ` in `NE`. -/
theorem ne_ex_int_imp_class {n : ℕ} {Γ : Set (NEFormula L α n)} {φ : NEFormula L α (n + 1)} :
    NEDerives (insert (NEFormula.ex .int φ) Γ) (.ex .class φ) := by
  apply ex_int_class
  refine ex_elim_int (hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) ?_
  rw [NEFormula.weakenLast_bot]
  have hmem0 : (NEFormula.all φ.neg).weakenLast ∈
      NEFormula.weakenLast '' insert (NEFormula.all φ.neg) (insert (NEFormula.ex .int φ) Γ) :=
    Set.mem_image_of_mem NEFormula.weakenLast (Set.mem_insert _ _)
  rw [NEFormula.weakenLast_all] at hmem0
  have hmem : .all φ.neg.liftLast ∈
      insert φ (NEFormula.weakenLast '' insert (.all φ.neg) (insert (.ex .int φ) Γ)) :=
    Set.mem_insert_of_mem _ hmem0
  have hneg : NEDerives
      (insert φ (NEFormula.weakenLast '' insert (.all φ.neg) (insert (.ex .int φ) Γ))) φ.neg := by
    simpa only [liftLast_neg, NEFormula.substLast_neg, NEFormula.substLast_liftLast_last] using
      all_elim φ.neg.liftLast (&(Fin.last n)) (hyp hmem)
  exact neg_elim hneg (hyp (Set.mem_insert _ _))

/-- Derivation of `P_c(ts)` from `P_i(ts)` in `NE`. -/
theorem ne_atom_int_imp_class {n l : ℕ} {Γ : Set (NEFormula L α n)}
    {R : L.Relations l} {ts : Fin l → L.Term (α ⊕ Fin n)} :
    NEDerives (insert (NEFormula.atom .int R ts) Γ) (.atom .class R ts) := by
  apply atom_int_class R ts
  exact neg_elim (hyp (Set.mem_insert _ _))
    (hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))

/-- For every `NEFormula` `C`, `C* ⊢_NE C`. -/
theorem ne_replaceMainClassicalOp_derives {n : ℕ} {Γ : Set (NEFormula L α n)}
    {C : NEFormula L α n} :
    NEDerives (insert C.replaceMainClassicalOp Γ) C := by
  cases C with
  | atom m R ts => cases m with
    | int => exact hyp (Set.mem_insert _ _)
    | «class» => exact ne_atom_int_imp_class
  | bot | and | all => exact hyp (Set.mem_insert _ _)
  | or m φ ψ => cases m with
    | int => exact hyp (Set.mem_insert _ _)
    | «class» => exact ne_or_int_imp_class
  | imp m φ ψ => cases m with
    | int => exact hyp (Set.mem_insert _ _)
    | «class» => exact ne_imp_int_imp_class
  | ex m φ => cases m with
    | int => exact hyp (Set.mem_insert _ _)
    | «class» => exact ne_ex_int_imp_class

/-- For every `NEFormula` `C` with a classical main operator, `¬¬C* ⊢_NE C`. -/
theorem ne_double_neg_replaceMainClassicalOp_derives {n : ℕ} {Γ : Set (NEFormula L α n)}
    {C : NEFormula L α n} (h : C.IsClassicalMainOp) :
    NEDerives (insert C.replaceMainClassicalOp.neg.neg Γ) C := by
  cases C with
  | atom m R ts => cases m with
    | int => simp at h
    | «class» =>
      apply atom_int_class R ts
      exact neg_elim (hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        (hyp (Set.mem_insert _ _))
  | bot | and | all => simp at h
  | or m φ ψ => cases m with
    | int => simp at h
    | «class» =>
      apply or_int_class
      refine neg_elim (hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
        (neg_int ?_)
      refine or_elim_int (hyp (Set.mem_insert _ _)) ?_ ?_
      · exact neg_elim
          (hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
          (hyp (Set.mem_insert _ _))
      · exact neg_elim
          (hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
            (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
          (hyp (Set.mem_insert _ _))
  | imp m φ ψ => cases m with
    | int => simp at h
    | «class» =>
      apply imp_int_class
      refine neg_elim (hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
        (neg_int ?_)
      exact neg_elim (hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
        (imp_elim_int (hyp (Set.mem_insert _ _))
          (hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
  | ex m φ => cases m with
    | int => simp at h
    | «class» =>
      apply ex_int_class
      refine neg_elim (hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (neg_int ?_)
      refine ex_elim_int (hyp (Set.mem_insert _ _)) ?_
      rw [NEFormula.weakenLast_bot]
      have hmem0 : (NEFormula.all φ.neg).weakenLast ∈ NEFormula.weakenLast ''
          insert (.ex .int φ) (insert (.all φ.neg) (insert (NEFormula.ex .int φ).neg.neg Γ)) :=
        Set.mem_image_of_mem NEFormula.weakenLast (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      rw [NEFormula.weakenLast_all] at hmem0
      have hmem : .all φ.neg.liftLast ∈ insert φ (NEFormula.weakenLast ''
          insert (.ex .int φ) (insert (.all φ.neg) (insert (NEFormula.ex .int φ).neg.neg Γ))) :=
        Set.mem_insert_of_mem _ hmem0
      have hneg : NEDerives (insert φ (NEFormula.weakenLast ''
          insert (.ex .int φ) (insert (.all φ.neg) (insert (NEFormula.ex .int φ).neg.neg Γ))))
          φ.neg := by
        simpa only [liftLast_neg, NEFormula.substLast_neg, NEFormula.substLast_liftLast_last] using
          all_elim φ.neg.liftLast (&(Fin.last n)) (hyp hmem)
      exact neg_elim hneg (hyp (Set.mem_insert _ _))

/-- First internal Glivenko theorem in `NE`: for any `C` whose main operator is classical,
`Γ, C ⊢_NE ¬¬C*`. -/
theorem ne_internal_glivenko_first {n : ℕ} {Γ : Set (NEFormula L α n)} {C : NEFormula L α n}
    (h : C.IsClassicalMainOp) :
    NEDerives (insert C Γ) C.replaceMainClassicalOp.neg.neg := by
  cases C with
  | atom m R ts => cases m with
    | int => simp at h
    | «class» => exact ne_atom_class_double_neg
  | bot | and | all => simp at h
  | or m φ ψ => cases m with
    | int => simp at h
    | «class» => exact ne_or_class_double_neg
  | imp m φ ψ => cases m with
    | int => simp at h
    | «class» => exact ne_imp_class_double_neg
  | ex m φ => cases m with
    | int => simp at h
    | «class» => exact ne_ex_class_double_neg

/-- Singleton form of the first internal Glivenko theorem: `{C} ⊢_NE ¬¬C*`. -/
theorem ne_internal_glivenko_first_singleton {n : ℕ} {C : NEFormula L α n}
    (h : C.IsClassicalMainOp) :
    NEDerives ({C} : Set (NEFormula L α n)) C.replaceMainClassicalOp.neg.neg := by
  have hset : ({C} : Set (NEFormula L α n)) = insert C ∅ := by ext; simp
  rw [hset]
  exact ne_internal_glivenko_first h

/-- Second internal Glivenko theorem in `NE`: for any `C` whose main operator is classical,
`Γ, ¬C ⊢_NE ¬C*`. -/
theorem ne_internal_glivenko_second {n : ℕ} {Γ : Set (NEFormula L α n)} {C : NEFormula L α n}
    (h : C.IsClassicalMainOp) :
    NEDerives (insert C.neg Γ) C.replaceMainClassicalOp.neg := by
  cases C with
  | atom m R ts => cases m with
    | int => simp at h
    | «class» =>
      exact neg_int (neg_elim (hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        ne_atom_int_imp_class)
  | bot | and | all => simp at h
  | or m φ ψ => cases m with
    | int => simp at h
    | «class» =>
      exact neg_int (neg_elim (hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        ne_or_int_imp_class)
  | imp m φ ψ => cases m with
    | int => simp at h
    | «class» =>
      exact neg_int (neg_elim (hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        ne_imp_int_imp_class)
  | ex m φ => cases m with
    | int => simp at h
    | «class» =>
      exact neg_int (neg_elim (hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        ne_ex_int_imp_class)

/-- Singleton form of the second internal Glivenko theorem: `{¬C} ⊢_NE ¬C*`. -/
theorem ne_internal_glivenko_second_singleton {n : ℕ} {C : NEFormula L α n}
    (h : C.IsClassicalMainOp) :
    NEDerives ({C.neg} : Set (NEFormula L α n)) C.replaceMainClassicalOp.neg := by
  have hset : ({C.neg} : Set (NEFormula L α n)) = insert C.neg ∅ := by ext; simp
  rw [hset]
  exact ne_internal_glivenko_second h

end InternalGlivenko

end Papers.arxiv_2605_02450
