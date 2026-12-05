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
public import PaperLib.Logic.Intuitionistic.Glivenko

/-!
# Glivenko's Theorems in Classical and Intuitionistic Natural Deduction

Prawitz's first-order intuitionistic ($\mathsf{NI}$) and classical ($\mathsf{NK}$) natural
deduction calculi over `NIFormula`, their structural metatheory, Kuroda's negative translation
equivalence between $\mathsf{NK}$ and $\mathsf{NI}$, Glivenko's first and second theorems for the
$\forall$-free first-order fragment and propositional natural deduction, and the deductive
equivalence bridging $\mathsf{NI}$ and $\mathsf{NK}$ to `IntProvable` and `ClassicIntProvable`.

## Main declarations

- `Papers.arxiv_2605_02450.NIDerives`: Prawitz's intuitionistic first-order natural deduction.
- `Papers.arxiv_2605_02450.NKDerives`: Prawitz's classical first-order natural deduction
  extending `NIDerives` with classical reductio `raa`.
- `Papers.arxiv_2605_02450.nkDerives_iff_niDerives_kuroda`: Kuroda's negative translation
  theorem `NKDerives Γ φ ↔ NIDerives (NIFormula.kuroda '' Γ) φ.kuroda`.
- `Papers.arxiv_2605_02450.glivenko_first_allFree`,
  `Papers.arxiv_2605_02450.glivenko_second_allFree`: Glivenko's theorems for the $\forall$-free
  first-order fragment.
- `Papers.arxiv_2605_02450.glivenko_first_prop`,
  `Papers.arxiv_2605_02450.glivenko_second_prop`,
  `Papers.arxiv_2605_02450.intProvable_iff_niDerives`,
  `Papers.arxiv_2605_02450.classicIntProvable_iff_nkDerives`,
  `Papers.arxiv_2605_02450.glivenko_first_hilbert`,
  `Papers.arxiv_2605_02450.glivenko_second_hilbert`: propositional Glivenko theorems in natural
  deduction and Hilbert calculi.

## Source correspondence

- `arXiv:2605.02450v1` Section 1 (p. 2, lines 87–106): propositional Glivenko's theorems, Kuroda's
  negative translation, and Glivenko's theorems for the $\forall$-free first-order fragment.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_02450

open FirstOrder Language

universe u v w

/-! ### Intuitionistic and Classical First-Order Natural Deduction -/

/-- Prawitz's intuitionistic first-order natural deduction derivability `NIDerives Γ φ`. -/
inductive NIDerives {L : FirstOrder.Language.{u, v}} {α : Type w} :
    ∀ {n : ℕ}, Set (NIFormula L α n) → NIFormula L α n → Prop
  | hyp {n : ℕ} {Γ : Set (NIFormula L α n)} {φ : NIFormula L α n} : φ ∈ Γ → NIDerives Γ φ
  | bot_elim {n : ℕ} {Γ : Set (NIFormula L α n)} {φ : NIFormula L α n} :
      NIDerives Γ .bot → NIDerives Γ φ
  | and_int {n : ℕ} {Γ : Set (NIFormula L α n)} {φ ψ : NIFormula L α n} :
      NIDerives Γ φ → NIDerives Γ ψ → NIDerives Γ (φ.and ψ)
  | and_elim_left {n : ℕ} {Γ : Set (NIFormula L α n)} {φ ψ : NIFormula L α n} :
      NIDerives Γ (φ.and ψ) → NIDerives Γ φ
  | and_elim_right {n : ℕ} {Γ : Set (NIFormula L α n)} {φ ψ : NIFormula L α n} :
      NIDerives Γ (φ.and ψ) → NIDerives Γ ψ
  | or_int_left {n : ℕ} {Γ : Set (NIFormula L α n)} {φ ψ : NIFormula L α n} :
      NIDerives Γ φ → NIDerives Γ (φ.or ψ)
  | or_int_right {n : ℕ} {Γ : Set (NIFormula L α n)} {φ ψ : NIFormula L α n} :
      NIDerives Γ ψ → NIDerives Γ (φ.or ψ)
  | or_elim {n : ℕ} {Γ : Set (NIFormula L α n)} {φ ψ χ : NIFormula L α n} :
      NIDerives Γ (φ.or ψ) → NIDerives (insert φ Γ) χ → NIDerives (insert ψ Γ) χ →
        NIDerives Γ χ
  | imp_int {n : ℕ} {Γ : Set (NIFormula L α n)} {φ ψ : NIFormula L α n} :
      NIDerives (insert φ Γ) ψ → NIDerives Γ (φ.imp ψ)
  | imp_elim {n : ℕ} {Γ : Set (NIFormula L α n)} {φ ψ : NIFormula L α n} :
      NIDerives Γ (φ.imp ψ) → NIDerives Γ φ → NIDerives Γ ψ
  | all_int {n : ℕ} {Γ : Set (NIFormula L α n)} {φ : NIFormula L α (n + 1)} :
      NIDerives (NIFormula.weakenLast '' Γ) φ → NIDerives Γ (.all φ)
  | all_elim {n : ℕ} {Γ : Set (NIFormula L α n)} {φ : NIFormula L α (n + 1)}
      (t : L.Term (α ⊕ Fin n)) : NIDerives Γ (.all φ) → NIDerives Γ (φ.substLast t)
  | ex_int {n : ℕ} {Γ : Set (NIFormula L α n)} {φ : NIFormula L α (n + 1)}
      (t : L.Term (α ⊕ Fin n)) : NIDerives Γ (φ.substLast t) → NIDerives Γ (.ex φ)
  | ex_elim {n : ℕ} {Γ : Set (NIFormula L α n)} {φ : NIFormula L α (n + 1)}
      {ψ : NIFormula L α n} :
      NIDerives Γ (.ex φ) → NIDerives (insert φ (NIFormula.weakenLast '' Γ)) ψ.weakenLast →
        NIDerives Γ ψ

/-- Prawitz's classical first-order natural deduction derivability `NKDerives Γ φ`. -/
inductive NKDerives {L : FirstOrder.Language.{u, v}} {α : Type w} :
    ∀ {n : ℕ}, Set (NIFormula L α n) → NIFormula L α n → Prop
  | hyp {n : ℕ} {Γ : Set (NIFormula L α n)} {φ : NIFormula L α n} : φ ∈ Γ → NKDerives Γ φ
  | bot_elim {n : ℕ} {Γ : Set (NIFormula L α n)} {φ : NIFormula L α n} :
      NKDerives Γ .bot → NKDerives Γ φ
  | and_int {n : ℕ} {Γ : Set (NIFormula L α n)} {φ ψ : NIFormula L α n} :
      NKDerives Γ φ → NKDerives Γ ψ → NKDerives Γ (φ.and ψ)
  | and_elim_left {n : ℕ} {Γ : Set (NIFormula L α n)} {φ ψ : NIFormula L α n} :
      NKDerives Γ (φ.and ψ) → NKDerives Γ φ
  | and_elim_right {n : ℕ} {Γ : Set (NIFormula L α n)} {φ ψ : NIFormula L α n} :
      NKDerives Γ (φ.and ψ) → NKDerives Γ ψ
  | or_int_left {n : ℕ} {Γ : Set (NIFormula L α n)} {φ ψ : NIFormula L α n} :
      NKDerives Γ φ → NKDerives Γ (φ.or ψ)
  | or_int_right {n : ℕ} {Γ : Set (NIFormula L α n)} {φ ψ : NIFormula L α n} :
      NKDerives Γ ψ → NKDerives Γ (φ.or ψ)
  | or_elim {n : ℕ} {Γ : Set (NIFormula L α n)} {φ ψ χ : NIFormula L α n} :
      NKDerives Γ (φ.or ψ) → NKDerives (insert φ Γ) χ → NKDerives (insert ψ Γ) χ →
        NKDerives Γ χ
  | imp_int {n : ℕ} {Γ : Set (NIFormula L α n)} {φ ψ : NIFormula L α n} :
      NKDerives (insert φ Γ) ψ → NKDerives Γ (φ.imp ψ)
  | imp_elim {n : ℕ} {Γ : Set (NIFormula L α n)} {φ ψ : NIFormula L α n} :
      NKDerives Γ (φ.imp ψ) → NKDerives Γ φ → NKDerives Γ ψ
  | all_int {n : ℕ} {Γ : Set (NIFormula L α n)} {φ : NIFormula L α (n + 1)} :
      NKDerives (NIFormula.weakenLast '' Γ) φ → NKDerives Γ (.all φ)
  | all_elim {n : ℕ} {Γ : Set (NIFormula L α n)} {φ : NIFormula L α (n + 1)}
      (t : L.Term (α ⊕ Fin n)) : NKDerives Γ (.all φ) → NKDerives Γ (φ.substLast t)
  | ex_int {n : ℕ} {Γ : Set (NIFormula L α n)} {φ : NIFormula L α (n + 1)}
      (t : L.Term (α ⊕ Fin n)) : NKDerives Γ (φ.substLast t) → NKDerives Γ (.ex φ)
  | ex_elim {n : ℕ} {Γ : Set (NIFormula L α n)} {φ : NIFormula L α (n + 1)}
      {ψ : NIFormula L α n} :
      NKDerives Γ (.ex φ) → NKDerives (insert φ (NIFormula.weakenLast '' Γ)) ψ.weakenLast →
        NKDerives Γ ψ
  | raa {n : ℕ} {Γ : Set (NIFormula L α n)} {φ : NIFormula L α n} :
      NKDerives (insert φ.neg Γ) .bot → NKDerives Γ φ

section StructuralMetatheory

variable {L : FirstOrder.Language.{u, v}} {α : Type w}

private theorem image_substBound_weakenLast {n m : ℕ} (σ : Fin n → L.Term (α ⊕ Fin m))
    (Γ : Set (NIFormula L α n)) :
    NIFormula.substBound (liftSubst σ) '' (NIFormula.weakenLast '' Γ) =
      NIFormula.weakenLast '' (NIFormula.substBound σ '' Γ) := by
  ext χ; simp only [Set.mem_image, exists_exists_and_eq_and]
  exact exists_congr fun ψ ↦ and_congr_right fun _ ↦ by rw [NIFormula.weakenLast_substBound]

namespace NIDerives

/-- Weakening (monotonicity) of intuitionistic natural deduction under context inclusion. -/
theorem mono {n : ℕ} {Γ Δ : Set (NIFormula L α n)} {φ : NIFormula L α n}
    (hsub : Γ ⊆ Δ) (h : NIDerives Γ φ) : NIDerives Δ φ := by
  induction h with
  | hyp hmem => exact .hyp (hsub hmem)
  | bot_elim _ ih => exact .bot_elim (ih hsub)
  | and_int _ _ ih₁ ih₂ => exact .and_int (ih₁ hsub) (ih₂ hsub)
  | and_elim_left _ ih => exact .and_elim_left (ih hsub)
  | and_elim_right _ ih => exact .and_elim_right (ih hsub)
  | or_int_left _ ih => exact .or_int_left (ih hsub)
  | or_int_right _ ih => exact .or_int_right (ih hsub)
  | or_elim _ _ _ ih₁ ih₂ ih₃ =>
    exact .or_elim (ih₁ hsub) (ih₂ (Set.insert_subset_insert hsub))
      (ih₃ (Set.insert_subset_insert hsub))
  | imp_int _ ih => exact .imp_int (ih (Set.insert_subset_insert hsub))
  | imp_elim _ _ ih₁ ih₂ => exact .imp_elim (ih₁ hsub) (ih₂ hsub)
  | all_int _ ih => exact .all_int (ih (Set.image_mono hsub))
  | all_elim t _ ih => exact .all_elim t (ih hsub)
  | ex_int t _ ih => exact .ex_int t (ih hsub)
  | ex_elim _ _ ih₁ ih₂ =>
    exact .ex_elim (ih₁ hsub) (ih₂ (Set.insert_subset_insert (Set.image_mono hsub)))

/-- Cut rule for `NIDerives`, proved via `imp_int` and `imp_elim`. -/
theorem cut {n : ℕ} {Γ : Set (NIFormula L α n)} {φ ψ : NIFormula L α n}
    (h₁ : NIDerives Γ φ) (h₂ : NIDerives (insert φ Γ) ψ) : NIDerives Γ ψ :=
  .imp_elim (.imp_int h₂) h₁

/-- Simultaneous bound-variable substitution preserves `NIDerives`. -/
theorem substBoundDerives {n m : ℕ} (σ : Fin n → L.Term (α ⊕ Fin m))
    {Γ : Set (NIFormula L α n)} {φ : NIFormula L α n} (h : NIDerives Γ φ) :
    NIDerives (NIFormula.substBound σ '' Γ) (φ.substBound σ) := by
  induction h generalizing m with
  | hyp hmem => exact .hyp (Set.mem_image_of_mem _ hmem)
  | bot_elim _ ih => exact .bot_elim (ih σ)
  | and_int _ _ ih₁ ih₂ => exact .and_int (ih₁ σ) (ih₂ σ)
  | and_elim_left _ ih => exact .and_elim_left (ih σ)
  | and_elim_right _ ih => exact .and_elim_right (ih σ)
  | or_int_left _ ih => exact .or_int_left (ih σ)
  | or_int_right _ ih => exact .or_int_right (ih σ)
  | or_elim _ _ _ ih₁ ih₂ ih₃ =>
    have h₁ := ih₂ σ; have h₂ := ih₃ σ; rw [Set.image_insert_eq] at h₁ h₂
    exact .or_elim (ih₁ σ) h₁ h₂
  | imp_int _ ih => have h₁ := ih σ; rw [Set.image_insert_eq] at h₁; exact .imp_int h₁
  | imp_elim _ _ ih₁ ih₂ => exact .imp_elim (ih₁ σ) (ih₂ σ)
  | all_int _ ih =>
    have h₁ := ih (liftSubst σ); rw [image_substBound_weakenLast] at h₁; exact .all_int h₁
  | all_elim t _ ih =>
    rw [← NIFormula.substLast_substBound]
    exact .all_elim (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) (ih σ)
  | ex_int t _ ih =>
    have h₁ := ih σ; rw [← NIFormula.substLast_substBound] at h₁
    exact .ex_int (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) h₁
  | ex_elim _ _ ih₁ ih₂ =>
    have h₂ := ih₂ (liftSubst σ)
    rw [Set.image_insert_eq, image_substBound_weakenLast, ← NIFormula.weakenLast_substBound] at h₂
    exact .ex_elim (ih₁ σ) h₂

/-- Weakening the outermost bound variable preserves `NIDerives`. -/
theorem weakenDerives {n : ℕ} {Γ : Set (NIFormula L α n)} {φ : NIFormula L α n}
    (h : NIDerives Γ φ) : NIDerives (NIFormula.weakenLast '' Γ) φ.weakenLast := by
  simp only [NIFormula.weakenLast_def]; exact substBoundDerives _ h

/-- Substituting a term for the outermost bound variable preserves `NIDerives`. -/
theorem substLastDerives {n : ℕ} {Γ : Set (NIFormula L α (n + 1))} {φ : NIFormula L α (n + 1)}
    (t : L.Term (α ⊕ Fin n)) (h : NIDerives Γ φ) :
    NIDerives ((fun ψ : NIFormula L α (n + 1) ↦ ψ.substLast t) '' Γ) (φ.substLast t) := by
  simp only [NIFormula.substLast_def]; exact substBoundDerives _ h

/-- Context substitution (transitivity of derivability) for `NIDerives`. -/
theorem subst_ctx {n : ℕ} {Γ Δ : Set (NIFormula L α n)} {χ : NIFormula L α n}
    (h : NIDerives Δ χ) (hΓ : ∀ ψ ∈ Δ, NIDerives Γ ψ) : NIDerives Γ χ := by
  induction h with
  | hyp hmem => exact hΓ _ hmem
  | bot_elim _ ih => exact .bot_elim (ih hΓ)
  | and_int _ _ ih₁ ih₂ => exact .and_int (ih₁ hΓ) (ih₂ hΓ)
  | and_elim_left _ ih => exact .and_elim_left (ih hΓ)
  | and_elim_right _ ih => exact .and_elim_right (ih hΓ)
  | or_int_left _ ih => exact .or_int_left (ih hΓ)
  | or_int_right _ ih => exact .or_int_right (ih hΓ)
  | or_elim _ _ _ ih₁ ih₂ ih₃ =>
    refine .or_elim (ih₁ hΓ) (ih₂ fun θ hθ ↦ ?_) (ih₃ fun θ hθ ↦ ?_) <;>
      · rcases Set.mem_insert_iff.mp hθ with rfl | hm
        exacts [.hyp (Set.mem_insert _ _), (hΓ _ hm).mono (Set.subset_insert _ _)]
  | imp_int _ ih =>
    refine .imp_int (ih fun θ hθ ↦ ?_)
    rcases Set.mem_insert_iff.mp hθ with rfl | hm
    exacts [.hyp (Set.mem_insert _ _), (hΓ _ hm).mono (Set.subset_insert _ _)]
  | imp_elim _ _ ih₁ ih₂ => exact .imp_elim (ih₁ hΓ) (ih₂ hΓ)
  | all_int _ ih =>
    refine .all_int (ih fun θ ⟨ψ, hψ, hEq⟩ ↦ hEq ▸ weakenDerives (hΓ _ hψ))
  | all_elim t _ ih => exact .all_elim t (ih hΓ)
  | ex_int t _ ih => exact .ex_int t (ih hΓ)
  | ex_elim _ _ ih₁ ih₂ =>
    refine .ex_elim (ih₁ hΓ) (ih₂ fun θ hθ ↦ ?_)
    rcases Set.mem_insert_iff.mp hθ with rfl | ⟨ψ, hψ, rfl⟩
    exacts [.hyp (Set.mem_insert _ _), (weakenDerives (hΓ _ hψ)).mono (Set.subset_insert _ _)]

/-- Reflexivity of implication in `NIDerives`. -/
theorem imp_refl {n : ℕ} (Γ : Set (NIFormula L α n)) (φ : NIFormula L α n) :
    NIDerives Γ (φ.imp φ) := .imp_int (.hyp (Set.mem_insert _ _))

/-- Negation introduction in `NIDerives`. -/
theorem neg_int {n : ℕ} {Γ : Set (NIFormula L α n)} {φ : NIFormula L α n}
    (h : NIDerives (insert φ Γ) .bot) : NIDerives Γ φ.neg := by
  rw [NIFormula.neg_def]; exact .imp_int h

/-- Negation elimination in `NIDerives`. -/
theorem neg_elim {n : ℕ} {Γ : Set (NIFormula L α n)} {φ : NIFormula L α n}
    (h₁ : NIDerives Γ φ.neg) (h₂ : NIDerives Γ φ) : NIDerives Γ .bot := by
  rw [NIFormula.neg_def] at h₁; exact .imp_elim h₁ h₂

/-- Intuitionistic double-negation introduction in `NIDerives`. -/
theorem double_neg_intro {n : ℕ} {Γ : Set (NIFormula L α n)} {φ : NIFormula L α n}
    (h : NIDerives Γ φ) : NIDerives Γ φ.neg.neg :=
  .neg_int (.neg_elim (.hyp (Set.mem_insert _ _)) (h.mono (Set.subset_insert _ _)))

/-- Intuitionistic triple-negation elimination in `NIDerives`. -/
theorem triple_neg_elim {n : ℕ} {Γ : Set (NIFormula L α n)} {φ : NIFormula L α n}
    (h : NIDerives Γ φ.neg.neg.neg) : NIDerives Γ φ.neg :=
  .neg_int (.neg_elim (h.mono (Set.subset_insert _ _))
    (.double_neg_intro (.hyp (Set.mem_insert _ _))))

/-- Distribution of double negation across implication in `NIDerives`. -/
theorem double_neg_imp_distrib {n : ℕ} {Γ : Set (NIFormula L α n)} {φ ψ : NIFormula L α n}
    (h : NIDerives Γ (φ.imp ψ).neg.neg) : NIDerives Γ (φ.neg.neg.imp ψ.neg.neg) := by
  refine .imp_int (.neg_int (.neg_elim (h.mono ((Set.subset_insert _ _).trans
    (Set.subset_insert _ _))) (.imp_int (.bot_elim ?_))))
  refine .neg_elim (φ := φ.neg) (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
    (Set.mem_insert _ _)))) (.neg_int (.neg_elim (φ := ψ) (.hyp (Set.mem_insert_of_mem _
    (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))) (.imp_elim (φ := φ)
    (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (.hyp (Set.mem_insert _ _)))))

/-- Double-negated conjunction implies conjunction of double negations in `NIDerives`. -/
theorem double_neg_and_mp {n : ℕ} {Γ : Set (NIFormula L α n)} {φ ψ : NIFormula L α n}
    (h : NIDerives Γ (φ.and ψ).neg.neg) : NIDerives Γ (φ.neg.neg.and ψ.neg.neg) := by
  refine .and_int (.neg_int (.neg_elim (h.mono (Set.subset_insert _ _)) ?_))
    (.neg_int (.neg_elim (h.mono (Set.subset_insert _ _)) ?_))
  · exact .neg_int (.neg_elim (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      (.and_elim_left (.hyp (Set.mem_insert _ _))))
  · exact .neg_int (.neg_elim (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      (.and_elim_right (.hyp (Set.mem_insert _ _))))

/-- Conjunction of double negations implies double-negated conjunction in `NIDerives`. -/
theorem double_neg_and_mpr {n : ℕ} {Γ : Set (NIFormula L α n)} {φ ψ : NIFormula L α n}
    (h : NIDerives Γ (φ.neg.neg.and ψ.neg.neg)) : NIDerives Γ (φ.and ψ).neg.neg := by
  refine .neg_int (.neg_elim (.and_elim_left (h.mono (Set.subset_insert _ _))) (.neg_int ?_))
  refine .neg_elim (.and_elim_right (h.mono ((Set.subset_insert _ _).trans
    (Set.subset_insert _ _)))) (.neg_int ?_)
  exact .neg_elim (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
    (.and_int (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (.hyp (Set.mem_insert _ _)))

/-- Intuitionistic equivalence of `¬¬(φ ∧ ψ)` and `¬¬φ ∧ ¬¬ψ` in `NIDerives`. -/
theorem double_neg_and {n : ℕ} {Γ : Set (NIFormula L α n)} {φ ψ : NIFormula L α n} :
    NIDerives Γ (φ.and ψ).neg.neg ↔ NIDerives Γ (φ.neg.neg.and ψ.neg.neg) :=
  ⟨double_neg_and_mp, double_neg_and_mpr⟩

/-- Disjunction of double negations implies double-negated disjunction in `NIDerives`. -/
theorem double_neg_or {n : ℕ} {Γ : Set (NIFormula L α n)} {φ ψ : NIFormula L α n}
    (h : NIDerives Γ (φ.neg.neg.or ψ.neg.neg)) : NIDerives Γ (φ.or ψ).neg.neg := by
  refine .neg_int (.or_elim (h.mono (Set.subset_insert _ _)) ?_ ?_)
  · exact .neg_elim (.hyp (Set.mem_insert _ _)) (.neg_int (.neg_elim
      (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
      (.or_int_left (.hyp (Set.mem_insert _ _)))))
  · exact .neg_elim (.hyp (Set.mem_insert _ _)) (.neg_int (.neg_elim
      (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
      (.or_int_right (.hyp (Set.mem_insert _ _)))))

/-- Double negation of falsum implies falsum in `NIDerives`. -/
theorem double_neg_bot_elim {n : ℕ} {Γ : Set (NIFormula L α n)}
    (h : NIDerives Γ (NIFormula.bot : NIFormula L α n).neg.neg) : NIDerives Γ .bot :=
  .neg_elim h (.neg_int (.hyp (Set.mem_insert _ _)))

end NIDerives

namespace NKDerives

/-- Weakening (monotonicity) of classical natural deduction under context inclusion. -/
theorem mono {n : ℕ} {Γ Δ : Set (NIFormula L α n)} {φ : NIFormula L α n}
    (hsub : Γ ⊆ Δ) (h : NKDerives Γ φ) : NKDerives Δ φ := by
  induction h with
  | hyp hmem => exact .hyp (hsub hmem)
  | bot_elim _ ih => exact .bot_elim (ih hsub)
  | and_int _ _ ih₁ ih₂ => exact .and_int (ih₁ hsub) (ih₂ hsub)
  | and_elim_left _ ih => exact .and_elim_left (ih hsub)
  | and_elim_right _ ih => exact .and_elim_right (ih hsub)
  | or_int_left _ ih => exact .or_int_left (ih hsub)
  | or_int_right _ ih => exact .or_int_right (ih hsub)
  | or_elim _ _ _ ih₁ ih₂ ih₃ =>
    exact .or_elim (ih₁ hsub) (ih₂ (Set.insert_subset_insert hsub))
      (ih₃ (Set.insert_subset_insert hsub))
  | imp_int _ ih => exact .imp_int (ih (Set.insert_subset_insert hsub))
  | imp_elim _ _ ih₁ ih₂ => exact .imp_elim (ih₁ hsub) (ih₂ hsub)
  | all_int _ ih => exact .all_int (ih (Set.image_mono hsub))
  | all_elim t _ ih => exact .all_elim t (ih hsub)
  | ex_int t _ ih => exact .ex_int t (ih hsub)
  | ex_elim _ _ ih₁ ih₂ =>
    exact .ex_elim (ih₁ hsub) (ih₂ (Set.insert_subset_insert (Set.image_mono hsub)))
  | raa _ ih => exact .raa (ih (Set.insert_subset_insert hsub))

/-- Cut rule for `NKDerives`, proved via `imp_int` and `imp_elim`. -/
theorem cut {n : ℕ} {Γ : Set (NIFormula L α n)} {φ ψ : NIFormula L α n}
    (h₁ : NKDerives Γ φ) (h₂ : NKDerives (insert φ Γ) ψ) : NKDerives Γ ψ :=
  .imp_elim (.imp_int h₂) h₁

/-- Simultaneous bound-variable substitution preserves `NKDerives`. -/
theorem substBoundDerives {n m : ℕ} (σ : Fin n → L.Term (α ⊕ Fin m))
    {Γ : Set (NIFormula L α n)} {φ : NIFormula L α n} (h : NKDerives Γ φ) :
    NKDerives (NIFormula.substBound σ '' Γ) (φ.substBound σ) := by
  induction h generalizing m with
  | hyp hmem => exact .hyp (Set.mem_image_of_mem _ hmem)
  | bot_elim _ ih => exact .bot_elim (ih σ)
  | and_int _ _ ih₁ ih₂ => exact .and_int (ih₁ σ) (ih₂ σ)
  | and_elim_left _ ih => exact .and_elim_left (ih σ)
  | and_elim_right _ ih => exact .and_elim_right (ih σ)
  | or_int_left _ ih => exact .or_int_left (ih σ)
  | or_int_right _ ih => exact .or_int_right (ih σ)
  | or_elim _ _ _ ih₁ ih₂ ih₃ =>
    have h₁ := ih₂ σ; have h₂ := ih₃ σ; rw [Set.image_insert_eq] at h₁ h₂
    exact .or_elim (ih₁ σ) h₁ h₂
  | imp_int _ ih => have h₁ := ih σ; rw [Set.image_insert_eq] at h₁; exact .imp_int h₁
  | imp_elim _ _ ih₁ ih₂ => exact .imp_elim (ih₁ σ) (ih₂ σ)
  | all_int _ ih =>
    have h₁ := ih (liftSubst σ); rw [image_substBound_weakenLast] at h₁; exact .all_int h₁
  | all_elim t _ ih =>
    rw [← NIFormula.substLast_substBound]
    exact .all_elim (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) (ih σ)
  | ex_int t _ ih =>
    have h₁ := ih σ; rw [← NIFormula.substLast_substBound] at h₁
    exact .ex_int (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) h₁
  | ex_elim _ _ ih₁ ih₂ =>
    have h₂ := ih₂ (liftSubst σ)
    rw [Set.image_insert_eq, image_substBound_weakenLast, ← NIFormula.weakenLast_substBound] at h₂
    exact .ex_elim (ih₁ σ) h₂
  | raa _ ih =>
    have h₁ := ih σ; rw [Set.image_insert_eq, NIFormula.substBound_neg] at h₁; exact .raa h₁

/-- Weakening the outermost bound variable preserves `NKDerives`. -/
theorem weakenDerives {n : ℕ} {Γ : Set (NIFormula L α n)} {φ : NIFormula L α n}
    (h : NKDerives Γ φ) : NKDerives (NIFormula.weakenLast '' Γ) φ.weakenLast := by
  simp only [NIFormula.weakenLast_def]; exact substBoundDerives _ h

/-- Substituting a term for the outermost bound variable preserves `NKDerives`. -/
theorem substLastDerives {n : ℕ} {Γ : Set (NIFormula L α (n + 1))} {φ : NIFormula L α (n + 1)}
    (t : L.Term (α ⊕ Fin n)) (h : NKDerives Γ φ) :
    NKDerives ((fun ψ : NIFormula L α (n + 1) ↦ ψ.substLast t) '' Γ) (φ.substLast t) := by
  simp only [NIFormula.substLast_def]; exact substBoundDerives _ h

/-- Context substitution (transitivity of derivability) for `NKDerives`. -/
theorem subst_ctx {n : ℕ} {Γ Δ : Set (NIFormula L α n)} {χ : NIFormula L α n}
    (h : NKDerives Δ χ) (hΓ : ∀ ψ ∈ Δ, NKDerives Γ ψ) : NKDerives Γ χ := by
  induction h with
  | hyp hmem => exact hΓ _ hmem
  | bot_elim _ ih => exact .bot_elim (ih hΓ)
  | and_int _ _ ih₁ ih₂ => exact .and_int (ih₁ hΓ) (ih₂ hΓ)
  | and_elim_left _ ih => exact .and_elim_left (ih hΓ)
  | and_elim_right _ ih => exact .and_elim_right (ih hΓ)
  | or_int_left _ ih => exact .or_int_left (ih hΓ)
  | or_int_right _ ih => exact .or_int_right (ih hΓ)
  | or_elim _ _ _ ih₁ ih₂ ih₃ =>
    refine .or_elim (ih₁ hΓ) (ih₂ fun θ hθ ↦ ?_) (ih₃ fun θ hθ ↦ ?_) <;>
      · rcases Set.mem_insert_iff.mp hθ with rfl | hm
        exacts [.hyp (Set.mem_insert _ _), (hΓ _ hm).mono (Set.subset_insert _ _)]
  | imp_int _ ih =>
    refine .imp_int (ih fun θ hθ ↦ ?_)
    rcases Set.mem_insert_iff.mp hθ with rfl | hm
    exacts [.hyp (Set.mem_insert _ _), (hΓ _ hm).mono (Set.subset_insert _ _)]
  | imp_elim _ _ ih₁ ih₂ => exact .imp_elim (ih₁ hΓ) (ih₂ hΓ)
  | all_int _ ih =>
    refine .all_int (ih fun θ ⟨ψ, hψ, hEq⟩ ↦ hEq ▸ weakenDerives (hΓ _ hψ))
  | all_elim t _ ih => exact .all_elim t (ih hΓ)
  | ex_int t _ ih => exact .ex_int t (ih hΓ)
  | ex_elim _ _ ih₁ ih₂ =>
    refine .ex_elim (ih₁ hΓ) (ih₂ fun θ hθ ↦ ?_)
    rcases Set.mem_insert_iff.mp hθ with rfl | ⟨ψ, hψ, rfl⟩
    exacts [.hyp (Set.mem_insert _ _), (weakenDerives (hΓ _ hψ)).mono (Set.subset_insert _ _)]
  | raa _ ih =>
    refine .raa (ih fun θ hθ ↦ ?_)
    rcases Set.mem_insert_iff.mp hθ with rfl | hm
    exacts [.hyp (Set.mem_insert _ _), (hΓ _ hm).mono (Set.subset_insert _ _)]

/-- Reflexivity of implication in `NKDerives`. -/
theorem imp_refl {n : ℕ} (Γ : Set (NIFormula L α n)) (φ : NIFormula L α n) :
    NKDerives Γ (φ.imp φ) := .imp_int (.hyp (Set.mem_insert _ _))

/-- Negation introduction in `NKDerives`. -/
theorem neg_int {n : ℕ} {Γ : Set (NIFormula L α n)} {φ : NIFormula L α n}
    (h : NKDerives (insert φ Γ) .bot) : NKDerives Γ φ.neg := by
  rw [NIFormula.neg_def]; exact .imp_int h

/-- Negation elimination in `NKDerives`. -/
theorem neg_elim {n : ℕ} {Γ : Set (NIFormula L α n)} {φ : NIFormula L α n}
    (h₁ : NKDerives Γ φ.neg) (h₂ : NKDerives Γ φ) : NKDerives Γ .bot := by
  rw [NIFormula.neg_def] at h₁; exact .imp_elim h₁ h₂

/-- Classical double-negation introduction in `NKDerives`. -/
theorem double_neg_intro {n : ℕ} {Γ : Set (NIFormula L α n)} {φ : NIFormula L α n}
    (h : NKDerives Γ φ) : NKDerives Γ φ.neg.neg :=
  .neg_int (.neg_elim (.hyp (Set.mem_insert _ _)) (h.mono (Set.subset_insert _ _)))

/-- Classical double-negation elimination in `NKDerives`. -/
theorem dne {n : ℕ} {Γ : Set (NIFormula L α n)} {φ : NIFormula L α n}
    (h : NKDerives Γ φ.neg.neg) : NKDerives Γ φ :=
  .raa (.neg_elim (h.mono (Set.subset_insert _ _)) (.hyp (Set.mem_insert _ _)))

/-- Classical triple-negation elimination in `NKDerives`. -/
theorem triple_neg_elim {n : ℕ} {Γ : Set (NIFormula L α n)} {φ : NIFormula L α n}
    (h : NKDerives Γ φ.neg.neg.neg) : NKDerives Γ φ.neg :=
  .neg_int (.neg_elim (h.mono (Set.subset_insert _ _))
    (.double_neg_intro (.hyp (Set.mem_insert _ _))))

end NKDerives

/-- Every intuitionistic natural deduction derivation is a valid classical derivation. -/
theorem niDerives_imp_nkDerives {n : ℕ} {Γ : Set (NIFormula L α n)} {φ : NIFormula L α n}
    (h : NIDerives Γ φ) : NKDerives Γ φ := by
  induction h with
  | hyp hmem => exact .hyp hmem
  | bot_elim _ ih => exact .bot_elim ih
  | and_int _ _ ih₁ ih₂ => exact .and_int ih₁ ih₂
  | and_elim_left _ ih => exact .and_elim_left ih
  | and_elim_right _ ih => exact .and_elim_right ih
  | or_int_left _ ih => exact .or_int_left ih
  | or_int_right _ ih => exact .or_int_right ih
  | or_elim _ _ _ ih₁ ih₂ ih₃ => exact .or_elim ih₁ ih₂ ih₃
  | imp_int _ ih => exact .imp_int ih
  | imp_elim _ _ ih₁ ih₂ => exact .imp_elim ih₁ ih₂
  | all_int _ ih => exact .all_int ih
  | all_elim t _ ih => exact .all_elim t ih
  | ex_int t _ ih => exact .ex_int t ih
  | ex_elim _ _ ih₁ ih₂ => exact .ex_elim ih₁ ih₂

end StructuralMetatheory

/-! ### Kuroda's Negative Translation Theorem -/

section Kuroda

variable {L : FirstOrder.Language.{u, v}} {α : Type w}

private theorem kuroda_weakenLast {n : ℕ} (φ : NIFormula L α n) :
    φ.weakenLast.kuroda = φ.kuroda.weakenLast := by
  rw [NIFormula.kuroda_def, NIFormula.kurodaInner_weakenLast, NIFormula.kuroda_def,
    NIFormula.weakenLast_neg, NIFormula.weakenLast_neg]

private theorem image_kuroda_weakenLast {n : ℕ} (Γ : Set (NIFormula L α n)) :
    NIFormula.kuroda '' (NIFormula.weakenLast '' Γ) =
      NIFormula.weakenLast '' (NIFormula.kuroda '' Γ) := by
  ext χ; simp only [Set.mem_image, exists_exists_and_eq_and]
  exact exists_congr fun ψ ↦ and_congr_right fun _ ↦ by rw [kuroda_weakenLast]

/-- Forward soundness of Kuroda's negative translation from `NKDerives` into `NIDerives`. -/
theorem nkDerives_imp_niDerives_kuroda {n : ℕ} {Γ : Set (NIFormula L α n)}
    {φ : NIFormula L α n} (h : NKDerives Γ φ) :
    NIDerives (NIFormula.kuroda '' Γ) φ.kuroda := by
  induction h with
  | hyp hmem => exact .hyp (Set.mem_image_of_mem _ hmem)
  | bot_elim _ ih =>
    rw [NIFormula.kuroda_def] at ih ⊢; rw [NIFormula.kurodaInner_bot] at ih
    exact .bot_elim (.double_neg_bot_elim ih)
  | and_int _ _ ih₁ ih₂ =>
    rw [NIFormula.kuroda_def, NIFormula.kurodaInner_and]
    rw [NIFormula.kuroda_def] at ih₁ ih₂; exact .double_neg_and_mpr (.and_int ih₁ ih₂)
  | and_elim_left _ ih =>
    rw [NIFormula.kuroda_def] at ih ⊢; rw [NIFormula.kurodaInner_and] at ih
    exact (NIDerives.double_neg_and_mp ih).and_elim_left
  | and_elim_right _ ih =>
    rw [NIFormula.kuroda_def] at ih ⊢; rw [NIFormula.kurodaInner_and] at ih
    exact (NIDerives.double_neg_and_mp ih).and_elim_right
  | or_int_left _ ih =>
    rw [NIFormula.kuroda_def, NIFormula.kurodaInner_or]; rw [NIFormula.kuroda_def] at ih
    exact .double_neg_or (.or_int_left ih)
  | or_int_right _ ih =>
    rw [NIFormula.kuroda_def, NIFormula.kurodaInner_or]; rw [NIFormula.kuroda_def] at ih
    exact .double_neg_or (.or_int_right ih)
  | @or_elim n Γ φ ψ χ _ _ _ ih₁ ih₂ ih₃ =>
    rw [NIFormula.kuroda_def, NIFormula.kurodaInner_or] at ih₁
    rw [Set.image_insert_eq, NIFormula.kuroda_def, NIFormula.kuroda_def] at ih₂ ih₃
    rw [NIFormula.kuroda_def]
    refine .neg_int (.neg_elim (ih₁.mono (Set.subset_insert _ _)) (.neg_int ?_))
    refine .or_elim (.hyp (Set.mem_insert _ _)) ?_ ?_
    · refine .neg_elim (.cut (.double_neg_intro (.hyp (Set.mem_insert _ _))) ?_)
        (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
      exact ih₂.mono (Set.insert_subset_insert (((Set.subset_insert _ _).trans
        (Set.subset_insert _ _)).trans (Set.subset_insert _ _)))
    · refine .neg_elim (.cut (.double_neg_intro (.hyp (Set.mem_insert _ _))) ?_)
        (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
      exact ih₃.mono (Set.insert_subset_insert (((Set.subset_insert _ _).trans
        (Set.subset_insert _ _)).trans (Set.subset_insert _ _)))
  | @imp_int n Γ φ ψ _ ih =>
    rw [Set.image_insert_eq, NIFormula.kuroda_def, NIFormula.kuroda_def] at ih
    rw [NIFormula.kuroda_def, NIFormula.kurodaInner_imp]
    refine .neg_int (.neg_elim
      (.cut ?_ (ih.mono (Set.insert_subset_insert (Set.subset_insert _ _))))
      (.neg_int (.neg_elim (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        (.imp_int (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))))
    refine .neg_int (.neg_elim (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      (.imp_int (.bot_elim (.neg_elim (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        (.hyp (Set.mem_insert _ _))))))
  | imp_elim _ _ ih₁ ih₂ =>
    rw [NIFormula.kuroda_def, NIFormula.kurodaInner_imp] at ih₁
    rw [NIFormula.kuroda_def] at ih₂ ⊢; exact .imp_elim (.double_neg_imp_distrib ih₁) ih₂
  | all_int _ ih =>
    rw [image_kuroda_weakenLast, NIFormula.kuroda_def] at ih
    rw [NIFormula.kuroda_def, NIFormula.kurodaInner_all]; exact .double_neg_intro (.all_int ih)
  | @all_elim n Γ φ t _ ih =>
    rw [NIFormula.kuroda_def, NIFormula.kurodaInner_all] at ih
    rw [NIFormula.kuroda_def, NIFormula.kurodaInner_substLast]
    have hsub : NIDerives
        (insert φ.kurodaInner.neg.neg.all
          (insert (φ.kurodaInner.substLast t).neg (NIFormula.kuroda '' Γ)))
        (φ.kurodaInner.neg.neg.substLast t) :=
      NIDerives.all_elim (φ := φ.kurodaInner.neg.neg) t (.hyp (Set.mem_insert _ _))
    rw [NIFormula.substLast_neg, NIFormula.substLast_neg] at hsub
    refine .neg_int (.neg_elim (ih.mono (Set.subset_insert _ _)) (.neg_int (.neg_elim
      (φ := (φ.kurodaInner.substLast t).neg)
      hsub
      (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))))
  | @ex_int n Γ φ t _ ih =>
    rw [NIFormula.kuroda_def, NIFormula.kurodaInner_substLast] at ih
    rw [NIFormula.kuroda_def, NIFormula.kurodaInner_ex]
    refine .neg_int (.neg_elim (ih.mono (Set.subset_insert _ _)) (.neg_int (.neg_elim
      (φ := φ.kurodaInner.ex) ?_ ?_)))
    · exact .hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · exact .ex_int t (.hyp (Set.mem_insert _ _))
  | @ex_elim n Γ φ ψ _ _ ih₁ ih₂ =>
    rw [NIFormula.kuroda_def, NIFormula.kurodaInner_ex] at ih₁
    rw [Set.image_insert_eq, image_kuroda_weakenLast, NIFormula.kuroda_def, kuroda_weakenLast,
      NIFormula.kuroda_def, NIFormula.weakenLast_neg, NIFormula.weakenLast_neg] at ih₂
    rw [NIFormula.kuroda_def]
    refine .neg_int (.neg_elim (ih₁.mono (Set.subset_insert _ _)) (.neg_int ?_))
    refine .ex_elim (.hyp (Set.mem_insert _ _)) ?_
    have h₁ : NIDerives (insert φ.kurodaInner (NIFormula.weakenLast '' insert φ.kurodaInner.ex
        (insert ψ.kurodaInner.neg (NIFormula.kuroda '' Γ)))) ψ.kurodaInner.weakenLast.neg.neg := by
      refine .cut (.double_neg_intro (.hyp (Set.mem_insert _ _))) ?_
      exact ih₂.mono (Set.insert_subset_insert ((Set.image_mono
        ((Set.subset_insert _ _).trans (Set.subset_insert _ _))).trans (Set.subset_insert _ _)))
    have h₂ : NIDerives (insert φ.kurodaInner (NIFormula.weakenLast '' insert φ.kurodaInner.ex
        (insert ψ.kurodaInner.neg (NIFormula.kuroda '' Γ)))) ψ.kurodaInner.weakenLast.neg := by
      rw [← NIFormula.weakenLast_neg]
      exact .hyp (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
    exact .neg_elim h₁ h₂
  | @raa n Γ φ _ ih =>
    rw [Set.image_insert_eq, NIFormula.kuroda_def, NIFormula.kurodaInner_neg,
      NIFormula.kuroda_def, NIFormula.kurodaInner_bot] at ih
    rw [NIFormula.kuroda_def]
    refine .neg_int (.double_neg_bot_elim (.cut (.double_neg_intro (.hyp (Set.mem_insert _ _))) ?_))
    exact ih.mono (Set.insert_subset_insert (Set.subset_insert _ _))

private theorem nkDerives_imp_kurodaInner {n : ℕ} :
    ∀ (Γ : Set (NIFormula L α n)) (φ : NIFormula L α n),
      NKDerives Γ (φ.imp φ.kurodaInner) ∧ NKDerives Γ (φ.kurodaInner.imp φ)
  | Γ, .atom _ _ => ⟨.imp_refl _ _, .imp_refl _ _⟩
  | Γ, .bot => ⟨.imp_refl _ _, .imp_refl _ _⟩
  | Γ, .and φ ψ => by
    obtain ⟨hf₁, _⟩ := nkDerives_imp_kurodaInner (insert (φ.and ψ) Γ) φ
    obtain ⟨hf₂, _⟩ := nkDerives_imp_kurodaInner (insert (φ.and ψ) Γ) ψ
    obtain ⟨_, hb₁⟩ := nkDerives_imp_kurodaInner (insert (φ.kurodaInner.and ψ.kurodaInner) Γ) φ
    obtain ⟨_, hb₂⟩ := nkDerives_imp_kurodaInner (insert (φ.kurodaInner.and ψ.kurodaInner) Γ) ψ
    refine ⟨.imp_int (.and_int (.imp_elim hf₁ (.and_elim_left (.hyp (Set.mem_insert _ _))))
        (.imp_elim hf₂ (.and_elim_right (.hyp (Set.mem_insert _ _))))),
      .imp_int (.and_int (.imp_elim hb₁ (.and_elim_left (.hyp (Set.mem_insert _ _))))
        (.imp_elim hb₂ (.and_elim_right (.hyp (Set.mem_insert _ _)))))⟩
  | Γ, .or φ ψ => by
    obtain ⟨hf₁, _⟩ := nkDerives_imp_kurodaInner (insert φ (insert (φ.or ψ) Γ)) φ
    obtain ⟨hf₂, _⟩ := nkDerives_imp_kurodaInner (insert ψ (insert (φ.or ψ) Γ)) ψ
    obtain ⟨_, hb₁⟩ := nkDerives_imp_kurodaInner
      (insert φ.kurodaInner (insert (φ.kurodaInner.or ψ.kurodaInner) Γ)) φ
    obtain ⟨_, hb₂⟩ := nkDerives_imp_kurodaInner
      (insert ψ.kurodaInner (insert (φ.kurodaInner.or ψ.kurodaInner) Γ)) ψ
    refine ⟨.imp_int (.or_elim (.hyp (Set.mem_insert _ _))
        (.or_int_left (.imp_elim hf₁ (.hyp (Set.mem_insert _ _))))
        (.or_int_right (.imp_elim hf₂ (.hyp (Set.mem_insert _ _))))),
      .imp_int (.or_elim (.hyp (Set.mem_insert _ _))
        (.or_int_left (.imp_elim hb₁ (.hyp (Set.mem_insert _ _))))
        (.or_int_right (.imp_elim hb₂ (.hyp (Set.mem_insert _ _)))))⟩
  | Γ, .imp φ ψ => by
    obtain ⟨_, hb₁⟩ := nkDerives_imp_kurodaInner (insert φ.kurodaInner (insert (φ.imp ψ) Γ)) φ
    obtain ⟨hf₂, _⟩ := nkDerives_imp_kurodaInner (insert φ.kurodaInner (insert (φ.imp ψ) Γ)) ψ
    obtain ⟨hf₁', _⟩ := nkDerives_imp_kurodaInner
      (insert φ (insert (φ.kurodaInner.imp ψ.kurodaInner) Γ)) φ
    obtain ⟨_, hb₂'⟩ := nkDerives_imp_kurodaInner
      (insert φ (insert (φ.kurodaInner.imp ψ.kurodaInner) Γ)) ψ
    refine ⟨.imp_int (.imp_int (.imp_elim hf₂ (.imp_elim
        (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        (.imp_elim hb₁ (.hyp (Set.mem_insert _ _)))))),
      .imp_int (.imp_int (.imp_elim hb₂' (.imp_elim
        (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        (.imp_elim hf₁' (.hyp (Set.mem_insert _ _))))))⟩
  | Γ, .all φ => by
    obtain ⟨hf, _⟩ := nkDerives_imp_kurodaInner (NIFormula.weakenLast '' insert (.all φ) Γ) φ
    obtain ⟨_, hb⟩ := nkDerives_imp_kurodaInner
      (NIFormula.weakenLast '' insert (.all φ.kurodaInner.neg.neg) Γ) φ
    refine ⟨.imp_int (.all_int (.double_neg_intro (.imp_elim hf ?_))),
      .imp_int (.all_int (.imp_elim hb (.dne ?_)))⟩
    · have hw : NKDerives (NIFormula.weakenLast '' insert (.all φ) Γ) (.all φ.liftLast) := by
        rw [← NIFormula.weakenLast_all]
        exact .hyp (Set.mem_image_of_mem _ (Set.mem_insert _ _))
      have ha := NKDerives.all_elim (&(Fin.last _)) hw
      rwa [NIFormula.substLast_liftLast_last] at ha
    · have hw : NKDerives (NIFormula.weakenLast '' insert (.all φ.kurodaInner.neg.neg) Γ)
          (.all (φ.kurodaInner.neg.neg).liftLast) := by
        rw [← NIFormula.weakenLast_all]
        exact .hyp (Set.mem_image_of_mem _ (Set.mem_insert _ _))
      have ha := NKDerives.all_elim (&(Fin.last _)) hw
      rwa [NIFormula.substLast_liftLast_last] at ha
  | Γ, .ex φ => by
    obtain ⟨hf, _⟩ := nkDerives_imp_kurodaInner
      (insert φ (NIFormula.weakenLast '' insert (.ex φ) Γ)) φ
    obtain ⟨_, hb⟩ := nkDerives_imp_kurodaInner
      (insert φ.kurodaInner (NIFormula.weakenLast '' insert (.ex φ.kurodaInner) Γ)) φ
    refine ⟨.imp_int (.ex_elim (.hyp (Set.mem_insert _ _)) ?_),
      .imp_int (.ex_elim (.hyp (Set.mem_insert _ _)) ?_)⟩
    · rw [NIFormula.kurodaInner_ex, NIFormula.weakenLast_ex]
      refine .ex_int (&(Fin.last _)) ?_
      rw [NIFormula.substLast_liftLast_last]; exact .imp_elim hf (.hyp (Set.mem_insert _ _))
    · rw [NIFormula.weakenLast_ex]
      refine .ex_int (&(Fin.last _)) ?_
      rw [NIFormula.substLast_liftLast_last]; exact .imp_elim hb (.hyp (Set.mem_insert _ _))

/-- Backward faithfulness of Kuroda's negative translation from `NIDerives` to `NKDerives`. -/
theorem niDerives_kuroda_imp_nkDerives {n : ℕ} {Γ : Set (NIFormula L α n)}
    {φ : NIFormula L α n} (h : NIDerives (NIFormula.kuroda '' Γ) φ.kuroda) :
    NKDerives Γ φ := by
  have hk : NKDerives Γ φ.kuroda := (niDerives_imp_nkDerives h).subst_ctx fun θ hθ ↦ by
    rcases hθ with ⟨ψ, hψ, rfl⟩; rw [NIFormula.kuroda_def]
    exact .double_neg_intro (.imp_elim (nkDerives_imp_kurodaInner Γ ψ).1 (.hyp hψ))
  rw [NIFormula.kuroda_def] at hk
  exact .imp_elim (nkDerives_imp_kurodaInner Γ φ).2 (.dne hk)

/-- **Kuroda's Negative Translation Theorem**: `NKDerives Γ φ ↔ NIDerives (kuroda '' Γ) φ.kuroda`.
-/
theorem nkDerives_iff_niDerives_kuroda {n : ℕ} {Γ : Set (NIFormula L α n)}
    {φ : NIFormula L α n} : NKDerives Γ φ ↔ NIDerives (NIFormula.kuroda '' Γ) φ.kuroda :=
  ⟨nkDerives_imp_niDerives_kuroda, niDerives_kuroda_imp_nkDerives⟩

end Kuroda

/-! ### Glivenko's Theorems for the `∀`-Free Fragment and Propositional Natural Deduction -/

section GlivenkoFirstOrder

variable {L : FirstOrder.Language.{u, v}} {α : Type w}

/-- **Glivenko's First Theorem** for the $\forall$-free first-order fragment: when `Γ` and `φ`
contain no universal quantifiers, `NKDerives Γ φ ↔ NIDerives (neg ∘ neg '' Γ) φ.neg.neg`. -/
theorem glivenko_first_allFree {n : ℕ} {Γ : Set (NIFormula L α n)} {φ : NIFormula L α n}
    (hΓ : ∀ ψ ∈ Γ, ψ.IsAllFree) (hφ : φ.IsAllFree) :
    NKDerives Γ φ ↔ NIDerives ((fun ψ : NIFormula L α n ↦ ψ.neg.neg) '' Γ) φ.neg.neg := by
  have himg : NIFormula.kuroda '' Γ = (fun ψ : NIFormula L α n ↦ ψ.neg.neg) '' Γ := by
    ext χ; simp only [Set.mem_image]
    refine exists_congr fun ψ ↦ and_congr_right fun hψ ↦ ?_
    rw [NIFormula.kuroda_eq_double_neg_of_isAllFree (hΓ ψ hψ)]
  rw [nkDerives_iff_niDerives_kuroda, himg, NIFormula.kuroda_eq_double_neg_of_isAllFree hφ]

/-- Empty-context Glivenko's first theorem for the $\forall$-free first-order fragment. -/
theorem glivenko_first_allFree_empty {n : ℕ} {φ : NIFormula L α n} (hφ : φ.IsAllFree) :
    NKDerives (∅ : Set (NIFormula L α n)) φ ↔ NIDerives (∅ : Set (NIFormula L α n)) φ.neg.neg := by
  simpa using glivenko_first_allFree (Γ := ∅) (fun _ h ↦ h.elim) hφ

/-- **Glivenko's Second Theorem** for the $\forall$-free first-order fragment: when `Γ` and `φ`
contain no universal quantifiers, `NKDerives Γ φ.neg ↔ NIDerives (neg ∘ neg '' Γ) φ.neg`. -/
theorem glivenko_second_allFree {n : ℕ} {Γ : Set (NIFormula L α n)} {φ : NIFormula L α n}
    (hΓ : ∀ ψ ∈ Γ, ψ.IsAllFree) (hφ : φ.IsAllFree) :
    NKDerives Γ φ.neg ↔ NIDerives ((fun ψ : NIFormula L α n ↦ ψ.neg.neg) '' Γ) φ.neg := by
  rw [glivenko_first_allFree hΓ ((NIFormula.isAllFree_neg φ).mpr hφ)]
  exact ⟨NIDerives.triple_neg_elim, NIDerives.double_neg_intro⟩

/-- Empty-context Glivenko's second theorem for the $\forall$-free first-order fragment. -/
theorem glivenko_second_allFree_empty {n : ℕ} {φ : NIFormula L α n} (hφ : φ.IsAllFree) :
    NKDerives (∅ : Set (NIFormula L α n)) φ.neg ↔
      NIDerives (∅ : Set (NIFormula L α n)) φ.neg := by
  simpa using glivenko_second_allFree (Γ := ∅) (fun _ h ↦ h.elim) hφ

/-- Propositional Glivenko's first theorem in natural deduction over `Language.empty` at `n = 0`
for $\forall$-free formulas. -/
theorem glivenko_first_prop {Γ : Set (NIFormula FirstOrder.Language.empty α 0)}
    {φ : NIFormula FirstOrder.Language.empty α 0} (hΓ : ∀ ψ ∈ Γ, ψ.IsAllFree)
    (hφ : φ.IsAllFree) :
    NKDerives Γ φ ↔
      NIDerives ((fun ψ : NIFormula FirstOrder.Language.empty α 0 ↦ ψ.neg.neg) '' Γ) φ.neg.neg :=
  glivenko_first_allFree hΓ hφ

/-- Propositional Glivenko's second theorem in natural deduction over `Language.empty` at `n = 0`
for $\forall$-free formulas. -/
theorem glivenko_second_prop {Γ : Set (NIFormula FirstOrder.Language.empty α 0)}
    {φ : NIFormula FirstOrder.Language.empty α 0} (hΓ : ∀ ψ ∈ Γ, ψ.IsAllFree)
    (hφ : φ.IsAllFree) :
    NKDerives Γ φ.neg ↔
      NIDerives ((fun ψ : NIFormula FirstOrder.Language.empty α 0 ↦ ψ.neg.neg) '' Γ) φ.neg :=
  glivenko_second_allFree hΓ hφ

end GlivenkoFirstOrder

/-! ### Equivalence with Propositional Hilbert Calculi and Glivenko's Propositional Theorems -/

section PropositionalBridge

/-- Purely nullary relational language over propositional variables `P : Type u`. -/
def Language.relationalEmpty (P : Type u) : FirstOrder.Language.{0, u} where
  Functions _ := Empty
  Relations
    | 0 => P
    | _ + 1 => PEmpty.{u + 1}

/-- Embeds a propositional formula `IntFormula P` into `NIFormula` over
`Language.relationalEmpty P`. -/
def intToNI {P : Type u} : IntFormula P → NIFormula (Language.relationalEmpty P) Empty 0
  | .var p => .atom (l := 0) p Fin.elim0
  | .bot => .bot
  | .and φ ψ => (intToNI φ).and (intToNI ψ)
  | .or φ ψ => (intToNI φ).or (intToNI ψ)
  | .imp φ ψ => (intToNI φ).imp (intToNI ψ)

@[simp] theorem intToNI_var {P : Type u} (p : P) :
    intToNI (.var p : IntFormula P) = .atom (l := 0) p Fin.elim0 := rfl
@[simp] theorem intToNI_bot {P : Type u} :
    intToNI (.bot : IntFormula P) = .bot := rfl
@[simp] theorem intToNI_and {P : Type u} (φ ψ : IntFormula P) :
    intToNI (φ.and ψ) = (intToNI φ).and (intToNI ψ) := rfl
@[simp] theorem intToNI_or {P : Type u} (φ ψ : IntFormula P) :
    intToNI (φ.or ψ) = (intToNI φ).or (intToNI ψ) := rfl
@[simp] theorem intToNI_imp {P : Type u} (φ ψ : IntFormula P) :
    intToNI (φ.imp ψ) = (intToNI φ).imp (intToNI ψ) := rfl
@[simp] theorem intToNI_neg {P : Type u} (φ : IntFormula P) :
    intToNI φ.neg = (intToNI φ).neg := by
  rw [IntFormula.neg_def, NIFormula.neg_def, intToNI_imp, intToNI_bot]

/-- Every formula embedded via `intToNI` is $\forall$-free. -/
@[simp] theorem intToNI_isAllFree {P : Type u} (φ : IntFormula P) : (intToNI φ).IsAllFree := by
  induction φ with
  | var => exact NIFormula.isAllFree_atom _ _
  | bot => exact NIFormula.isAllFree_bot
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Quantifier-erasing projection from `NIFormula (Language.relationalEmpty P) Empty n` back to
`IntFormula P`. -/
def eraseQuant {P : Type u} :
    ∀ {n : ℕ}, NIFormula (Language.relationalEmpty P) Empty n → IntFormula P
  | _, @NIFormula.atom _ _ _ l R _ =>
    match l, R with
    | 0, p => .var p
    | _ + 1, r => PEmpty.elim r
  | _, .bot => .bot
  | _, .and φ ψ => (eraseQuant φ).and (eraseQuant ψ)
  | _, .or φ ψ => (eraseQuant φ).or (eraseQuant ψ)
  | _, .imp φ ψ => (eraseQuant φ).imp (eraseQuant ψ)
  | _, .all φ => eraseQuant φ
  | _, .ex φ => eraseQuant φ

@[simp] theorem eraseQuant_bot {P : Type u} {n : ℕ} :
    eraseQuant (.bot : NIFormula (Language.relationalEmpty P) Empty n) = .bot := rfl
@[simp] theorem eraseQuant_and {P : Type u} {n : ℕ}
    (φ ψ : NIFormula (Language.relationalEmpty P) Empty n) :
    eraseQuant (φ.and ψ) = (eraseQuant φ).and (eraseQuant ψ) := rfl
@[simp] theorem eraseQuant_or {P : Type u} {n : ℕ}
    (φ ψ : NIFormula (Language.relationalEmpty P) Empty n) :
    eraseQuant (φ.or ψ) = (eraseQuant φ).or (eraseQuant ψ) := rfl
@[simp] theorem eraseQuant_imp {P : Type u} {n : ℕ}
    (φ ψ : NIFormula (Language.relationalEmpty P) Empty n) :
    eraseQuant (φ.imp ψ) = (eraseQuant φ).imp (eraseQuant ψ) := rfl
@[simp] theorem eraseQuant_neg {P : Type u} {n : ℕ}
    (φ : NIFormula (Language.relationalEmpty P) Empty n) :
    eraseQuant φ.neg = (eraseQuant φ).neg := by
  rw [NIFormula.neg_def, IntFormula.neg_def, eraseQuant_imp, eraseQuant_bot]
@[simp] theorem eraseQuant_all {P : Type u} {n : ℕ}
    (φ : NIFormula (Language.relationalEmpty P) Empty (n + 1)) :
    eraseQuant (.all φ) = eraseQuant φ := rfl
@[simp] theorem eraseQuant_ex {P : Type u} {n : ℕ}
    (φ : NIFormula (Language.relationalEmpty P) Empty (n + 1)) :
    eraseQuant (.ex φ) = eraseQuant φ := rfl

private theorem eraseQuant_substBound {P : Type u} {n m : ℕ}
    (φ : NIFormula (Language.relationalEmpty P) Empty n)
    (σ : Fin n → (Language.relationalEmpty P).Term (Empty ⊕ Fin m)) :
    eraseQuant (φ.substBound σ) = eraseQuant φ := by
  induction φ generalizing m with
  | @atom n l R ts => cases l with | zero => rfl | succ => exact PEmpty.elim R
  | bot => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ ih | ex _ ih => simp [ih]

private theorem eraseQuant_weakenLast {P : Type u} {n : ℕ}
    (φ : NIFormula (Language.relationalEmpty P) Empty n) :
    eraseQuant φ.weakenLast = eraseQuant φ := by
  rw [NIFormula.weakenLast_def, eraseQuant_substBound]

private theorem eraseQuant_substLast {P : Type u} {n : ℕ}
    (φ : NIFormula (Language.relationalEmpty P) Empty (n + 1))
    (t : (Language.relationalEmpty P).Term (Empty ⊕ Fin n)) :
    eraseQuant (φ.substLast t) = eraseQuant φ := by
  rw [NIFormula.substLast_def, eraseQuant_substBound]

@[simp] theorem eraseQuant_intToNI {P : Type u} (φ : IntFormula P) :
    eraseQuant (intToNI φ) = φ := by
  induction φ with
  | var | bot => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]

private theorem image_eraseQuant_weakenLast {P : Type u} {n : ℕ}
    (Γ : Set (NIFormula (Language.relationalEmpty P) Empty n)) :
    eraseQuant '' (NIFormula.weakenLast '' Γ) = eraseQuant '' Γ := by
  ext χ; simp only [Set.mem_image, exists_exists_and_eq_and]
  exact exists_congr fun ψ ↦ and_congr_right fun _ ↦ by rw [eraseQuant_weakenLast]

private theorem intProvable_to_niDerives {P : Type u} {Γ : Set (IntFormula P)}
    {φ : IntFormula P} (h : IntProvable Γ φ) : NIDerives (intToNI '' Γ) (intToNI φ) := by
  induction h with
  | hyp hmem => exact .hyp (Set.mem_image_of_mem _ hmem)
  | mp _ _ ih₁ ih₂ => exact .imp_elim ih₁ ih₂
  | axI1 a b => exact .imp_int (.imp_int (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
  | axI2 a b c =>
    refine .imp_int (.imp_int (.imp_int ?_))
    exact .imp_elim
      (.imp_elim (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
        (.hyp (Set.mem_insert _ _)))
      (.imp_elim (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (.hyp (Set.mem_insert _ _)))
  | axC1 a b => exact .imp_int (.and_elim_left (.hyp (Set.mem_insert _ _)))
  | axC2 a b => exact .imp_int (.and_elim_right (.hyp (Set.mem_insert _ _)))
  | axC3 a b =>
    exact .imp_int (.imp_int (.and_int
      (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (.hyp (Set.mem_insert _ _))))
  | axD1 a b => exact .imp_int (.or_int_left (.hyp (Set.mem_insert _ _)))
  | axD2 a b => exact .imp_int (.or_int_right (.hyp (Set.mem_insert _ _)))
  | axD3 a b c =>
    refine .imp_int (.imp_int (.imp_int (.or_elim (.hyp (Set.mem_insert _ _)) ?_ ?_)))
    · exact .imp_elim (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))) (.hyp (Set.mem_insert _ _))
    · exact .imp_elim (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert _ _)))) (.hyp (Set.mem_insert _ _))
  | axEFQ a => exact .imp_int (.bot_elim (.hyp (Set.mem_insert _ _)))

private theorem niDerives_eraseQuant {P : Type u} {n : ℕ}
    {Γ : Set (NIFormula (Language.relationalEmpty P) Empty n)}
    {φ : NIFormula (Language.relationalEmpty P) Empty n} (h : NIDerives Γ φ) :
    IntProvable (eraseQuant '' Γ) (eraseQuant φ) := by
  induction h with
  | hyp hmem => exact .hyp (Set.mem_image_of_mem _ hmem)
  | bot_elim _ ih => exact .mp (.axEFQ _) ih
  | and_int _ _ ih₁ ih₂ => exact .and_intro ih₁ ih₂
  | and_elim_left _ ih => exact .and_elim_left ih
  | and_elim_right _ ih => exact .and_elim_right ih
  | or_int_left _ ih => exact .mp (.axD1 _ _) ih
  | or_int_right _ ih => exact .mp (.axD2 _ _) ih
  | or_elim _ _ _ ih₁ ih₂ ih₃ =>
    rw [Set.image_insert_eq, IntProvable.insert_iff] at ih₂ ih₃; exact .or_elim ih₂ ih₃ ih₁
  | imp_int _ ih => rw [Set.image_insert_eq, IntProvable.insert_iff] at ih; exact ih
  | imp_elim _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | all_int _ ih => rw [image_eraseQuant_weakenLast] at ih; exact ih
  | all_elim t _ ih => rwa [eraseQuant_substLast]
  | ex_int t _ ih => rw [eraseQuant_substLast] at ih; exact ih
  | ex_elim _ _ ih₁ ih₂ =>
    rw [Set.image_insert_eq, image_eraseQuant_weakenLast, eraseQuant_weakenLast,
      IntProvable.insert_iff] at ih₂
    exact .mp ih₂ ih₁

private theorem nkDerives_eraseQuant {P : Type u} {n : ℕ}
    {Γ : Set (NIFormula (Language.relationalEmpty P) Empty n)}
    {φ : NIFormula (Language.relationalEmpty P) Empty n} (h : NKDerives Γ φ) :
    ClassicIntProvable (eraseQuant '' Γ) (eraseQuant φ) := by
  induction h with
  | hyp hmem => exact .hyp (Set.mem_image_of_mem _ hmem)
  | bot_elim _ ih => exact .mp (.axEFQ _) ih
  | and_int _ _ ih₁ ih₂ => exact .mp (.mp (.axC3 _ _) ih₁) ih₂
  | and_elim_left _ ih => exact .mp (.axC1 _ _) ih
  | and_elim_right _ ih => exact .mp (.axC2 _ _) ih
  | or_int_left _ ih => exact .mp (.axD1 _ _) ih
  | or_int_right _ ih => exact .mp (.axD2 _ _) ih
  | or_elim _ _ _ ih₁ ih₂ ih₃ =>
    rw [Set.image_insert_eq, ClassicIntProvable.insert_iff] at ih₂ ih₃
    exact .mp (.mp (.mp (.axD3 _ _ _) ih₂) ih₃) ih₁
  | imp_int _ ih => rw [Set.image_insert_eq, ClassicIntProvable.insert_iff] at ih; exact ih
  | imp_elim _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | all_int _ ih => rw [image_eraseQuant_weakenLast] at ih; exact ih
  | all_elim t _ ih => rwa [eraseQuant_substLast]
  | ex_int t _ ih => rw [eraseQuant_substLast] at ih; exact ih
  | ex_elim _ _ ih₁ ih₂ =>
    rw [Set.image_insert_eq, image_eraseQuant_weakenLast, eraseQuant_weakenLast,
      ClassicIntProvable.insert_iff] at ih₂
    exact .mp ih₂ ih₁
  | raa _ ih =>
    rw [Set.image_insert_eq, eraseQuant_neg, eraseQuant_bot, ClassicIntProvable.insert_iff] at ih
    exact .mp (.axDNE _) ih

private theorem eraseQuant_image_intToNI {P : Type u} (Γ : Set (IntFormula P)) :
    eraseQuant '' (intToNI '' Γ) = Γ := by ext φ; simp

/-- Equivalence between propositional intuitionistic Hilbert provability and `NIDerives`. -/
theorem intProvable_iff_niDerives {P : Type u} {Γ : Set (IntFormula P)} {φ : IntFormula P} :
    IntProvable Γ φ ↔ NIDerives (intToNI '' Γ) (intToNI φ) := by
  refine ⟨intProvable_to_niDerives, fun h ↦ ?_⟩
  have h' := niDerives_eraseQuant h; rwa [eraseQuant_image_intToNI, eraseQuant_intToNI] at h'

/-- Equivalence between propositional classical Hilbert provability and `NKDerives`. -/
theorem classicIntProvable_iff_nkDerives {P : Type u} {Γ : Set (IntFormula P)} {φ : IntFormula P} :
    ClassicIntProvable Γ φ ↔ NKDerives (intToNI '' Γ) (intToNI φ) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [ClassicIntProvable.iff_intProvable_union_dne] at h
    refine (niDerives_imp_nkDerives (intProvable_to_niDerives h)).subst_ctx fun θ hθ ↦ ?_
    rcases hθ with ⟨ψ, hΓ | ⟨α, rfl⟩, rfl⟩
    · exact .hyp (Set.mem_image_of_mem _ hΓ)
    · rw [intToNI_imp, intToNI_neg, intToNI_neg]
      exact .imp_int (.dne (.hyp (Set.mem_insert _ _)))
  · have h' := nkDerives_eraseQuant h; rwa [eraseQuant_image_intToNI, eraseQuant_intToNI] at h'

/-- **Propositional Glivenko's First Theorem** in Hilbert calculi `ClassicIntProvable` and
`IntProvable`. -/
theorem glivenko_first_hilbert {P : Type u} {Γ : Set (IntFormula P)} {φ : IntFormula P} :
    ClassicIntProvable Γ φ ↔
      IntProvable ((fun ψ : IntFormula P ↦ ψ.neg.neg) '' Γ) φ.neg.neg :=
  ClassicIntProvable.iff_intProvable_double_neg

/-- **Propositional Glivenko's Second Theorem** in Hilbert calculi `ClassicIntProvable` and
`IntProvable`. -/
theorem glivenko_second_hilbert {P : Type u} {Γ : Set (IntFormula P)} {φ : IntFormula P} :
    ClassicIntProvable Γ φ.neg ↔ IntProvable Γ φ.neg :=
  ClassicIntProvable.iff_intProvable_neg

/-- Propositional Glivenko's first theorem in natural deduction for embedded `IntFormula P`. -/
theorem glivenko_first_prop_nd {P : Type u} {Γ : Set (IntFormula P)} {φ : IntFormula P} :
    NKDerives (intToNI '' Γ) (intToNI φ) ↔
      NIDerives ((fun ψ : NIFormula (Language.relationalEmpty P) Empty 0 ↦ ψ.neg.neg) ''
        (intToNI '' Γ)) (intToNI φ).neg.neg :=
  glivenko_first_allFree (fun _ ⟨ψ, _, hEq⟩ ↦ hEq ▸ intToNI_isAllFree ψ) (intToNI_isAllFree φ)

/-- Propositional Glivenko's second theorem in natural deduction for embedded `IntFormula P`. -/
theorem glivenko_second_prop_nd {P : Type u} {Γ : Set (IntFormula P)} {φ : IntFormula P} :
    NKDerives (intToNI '' Γ) (intToNI φ).neg ↔
      NIDerives ((fun ψ : NIFormula (Language.relationalEmpty P) Empty 0 ↦ ψ.neg.neg) ''
        (intToNI '' Γ)) (intToNI φ).neg :=
  glivenko_second_allFree (fun _ ⟨ψ, _, hEq⟩ ↦ hEq ▸ intToNI_isAllFree ψ) (intToNI_isAllFree φ)

end PropositionalBridge

end Papers.arxiv_2605_02450
