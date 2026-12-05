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

public import Papers.arxiv_2605_02450.EcumenicalSyntax
public import Papers.arxiv_2605_02450.GlivenkoClassical

/-!
# Barroso-Nascimento's Ecumenical System ECI

Natural deduction calculus `ECIDerives` for Barroso-Nascimento's generalist ecumenical system
$\mathsf{ECI}$, extending Prawitz's intuitionistic natural deduction with the classical marker
introduction and elimination rules $I_C$ and $E_C$, together with its structural metatheory,
Glivenko-type equivalences in $\mathsf{ECI}$, deductive adequacy and conservative extension via
Barroso-Nascimento's recursive translation `ECIFormula.tECI`, and the reductio-elimination
transformation into classical ecumenical conclusions.

## Main declarations

- `Papers.arxiv_2605_02450.ECIDerives`: natural deduction derivability for $\mathsf{ECI}$.
- `Papers.arxiv_2605_02450.niDerives_imp_eciDerives_toECI`: embedding of $\mathsf{NI}$ into
  $\mathsf{ECI}$ along `NIFormula.toECI`.
- `Papers.arxiv_2605_02450.eci_glivenko_first`, `Papers.arxiv_2605_02450.eci_glivenko_second`,
  `Papers.arxiv_2605_02450.eci_double_neg_imp_classical`,
  `Papers.arxiv_2605_02450.eci_neg_classical_iff_classical_neg`,
  `Papers.arxiv_2605_02450.eci_bot_classical_iff_bot`: Glivenko-type results and classical-marker
  equivalences in $\mathsf{ECI}$.
- `Papers.arxiv_2605_02450.eciDerives_iff_niDerives_tECI`,
  `Papers.arxiv_2605_02450.eciDerives_iff_eciDerives_tECI`,
  `Papers.arxiv_2605_02450.eciDerives_intuitionistic_iff_niDerives`: adequacy of `tECI` and
  conservative extension of $\mathsf{NI}$ on $c$-free formulas.
- `Papers.arxiv_2605_02450.eci_reductio_imp_elim`,
  `Papers.arxiv_2605_02450.nkDerives_imp_eciDerives_classical`: reductio-elimination
  transformation and classical-to-ecumenical translation.

## Source correspondence

- `arXiv:2605.02450v1` Section 3 (lines 294–360): rules $I_C$ and $E_C$ (`ECIDerives`),
  Theorem 5 (`eci_glivenko_first`), Theorem 6 (`eci_glivenko_second`), and Footnote 7
  (`eci_neg_classical_iff_classical_neg`).
- `arXiv:2605.02450v1` Subsection 3.1 (lines 362–508): equivalence $\neg\neg A \vdash A^c$
  (`eci_double_neg_imp_classical`), adequacy of $t\mathsf{ECI}$ (`eciDerives_iff_niDerives_tECI`),
  and reductio-elimination across implication (`eci_reductio_imp_elim`).
- `arXiv:2605.02450v1` Section 5 (line 861): equivalence of $\bot^c$ and $\bot$
  (`eci_bot_classical_iff_bot`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_02450

open FirstOrder Language

universe u v w

/-! ### Natural Deduction System `ECIDerives` -/

/-- Natural deduction derivability `ECIDerives Γ φ` for Barroso-Nascimento's generalist ecumenical
system $\mathsf{ECI}$, extending Prawitz's intuitionistic rules with the classical marker rules
`class_int` ($I_C$) and `class_elim` ($E_C$). -/
inductive ECIDerives {L : FirstOrder.Language.{u, v}} {α : Type w} :
    ∀ {n : ℕ}, Set (ECIFormula L α n) → ECIFormula L α n → Prop
  | hyp {n : ℕ} {Γ : Set (ECIFormula L α n)} {φ : ECIFormula L α n} : φ ∈ Γ → ECIDerives Γ φ
  | bot_elim {n : ℕ} {Γ : Set (ECIFormula L α n)} {φ : ECIFormula L α n} :
      ECIDerives Γ .bot → ECIDerives Γ φ
  | and_int {n : ℕ} {Γ : Set (ECIFormula L α n)} {φ ψ : ECIFormula L α n} :
      ECIDerives Γ φ → ECIDerives Γ ψ → ECIDerives Γ (φ.and ψ)
  | and_elim_left {n : ℕ} {Γ : Set (ECIFormula L α n)} {φ ψ : ECIFormula L α n} :
      ECIDerives Γ (φ.and ψ) → ECIDerives Γ φ
  | and_elim_right {n : ℕ} {Γ : Set (ECIFormula L α n)} {φ ψ : ECIFormula L α n} :
      ECIDerives Γ (φ.and ψ) → ECIDerives Γ ψ
  | or_int_left {n : ℕ} {Γ : Set (ECIFormula L α n)} {φ ψ : ECIFormula L α n} :
      ECIDerives Γ φ → ECIDerives Γ (φ.or ψ)
  | or_int_right {n : ℕ} {Γ : Set (ECIFormula L α n)} {φ ψ : ECIFormula L α n} :
      ECIDerives Γ ψ → ECIDerives Γ (φ.or ψ)
  | or_elim {n : ℕ} {Γ : Set (ECIFormula L α n)} {φ ψ χ : ECIFormula L α n} :
      ECIDerives Γ (φ.or ψ) → ECIDerives (insert φ Γ) χ → ECIDerives (insert ψ Γ) χ →
        ECIDerives Γ χ
  | imp_int {n : ℕ} {Γ : Set (ECIFormula L α n)} {φ ψ : ECIFormula L α n} :
      ECIDerives (insert φ Γ) ψ → ECIDerives Γ (φ.imp ψ)
  | imp_elim {n : ℕ} {Γ : Set (ECIFormula L α n)} {φ ψ : ECIFormula L α n} :
      ECIDerives Γ (φ.imp ψ) → ECIDerives Γ φ → ECIDerives Γ ψ
  | all_int {n : ℕ} {Γ : Set (ECIFormula L α n)} {φ : ECIFormula L α (n + 1)} :
      ECIDerives (ECIFormula.weakenLast '' Γ) φ → ECIDerives Γ (.all φ)
  | all_elim {n : ℕ} {Γ : Set (ECIFormula L α n)} {φ : ECIFormula L α (n + 1)}
      (t : L.Term (α ⊕ Fin n)) : ECIDerives Γ (.all φ) → ECIDerives Γ (φ.substLast t)
  | ex_int {n : ℕ} {Γ : Set (ECIFormula L α n)} {φ : ECIFormula L α (n + 1)}
      (t : L.Term (α ⊕ Fin n)) : ECIDerives Γ (φ.substLast t) → ECIDerives Γ (.ex φ)
  | ex_elim {n : ℕ} {Γ : Set (ECIFormula L α n)} {φ : ECIFormula L α (n + 1)}
      {ψ : ECIFormula L α n} :
      ECIDerives Γ (.ex φ) → ECIDerives (insert φ (ECIFormula.weakenLast '' Γ)) ψ.weakenLast →
        ECIDerives Γ ψ
  | class_int {n : ℕ} {Γ : Set (ECIFormula L α n)} {φ : ECIFormula L α n} :
      ECIDerives (insert φ.neg Γ) .bot → ECIDerives Γ φ.classical
  | class_elim {n : ℕ} {Γ : Set (ECIFormula L α n)} {φ : ECIFormula L α n} :
      ECIDerives Γ φ.classical → ECIDerives Γ φ.neg → ECIDerives Γ .bot

/-! ### Structural Metatheory of `ECIDerives` -/

section StructuralMetatheory

variable {L : FirstOrder.Language.{u, v}} {α : Type w}

private theorem image_substBound_weakenLast {n m : ℕ} (σ : Fin n → L.Term (α ⊕ Fin m))
    (Γ : Set (ECIFormula L α n)) :
    ECIFormula.substBound (liftSubst σ) '' (ECIFormula.weakenLast '' Γ) =
      ECIFormula.weakenLast '' (ECIFormula.substBound σ '' Γ) := by
  ext χ; simp only [Set.mem_image, exists_exists_and_eq_and]
  exact exists_congr fun ψ ↦ and_congr_right fun _ ↦ by rw [ECIFormula.weakenLast_substBound]

namespace ECIDerives

/-- Weakening (monotonicity) of `ECIDerives` under context inclusion. -/
theorem mono {n : ℕ} {Γ Δ : Set (ECIFormula L α n)} {φ : ECIFormula L α n}
    (hsub : Γ ⊆ Δ) (h : ECIDerives Γ φ) : ECIDerives Δ φ := by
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
  | class_int _ ih => exact .class_int (ih (Set.insert_subset_insert hsub))
  | class_elim _ _ ih₁ ih₂ => exact .class_elim (ih₁ hsub) (ih₂ hsub)

/-- Cut rule for `ECIDerives`, proved via `imp_int` and `imp_elim`. -/
theorem cut {n : ℕ} {Γ : Set (ECIFormula L α n)} {φ ψ : ECIFormula L α n}
    (h₁ : ECIDerives Γ φ) (h₂ : ECIDerives (insert φ Γ) ψ) : ECIDerives Γ ψ :=
  .imp_elim (.imp_int h₂) h₁

/-- Simultaneous bound-variable substitution preserves `ECIDerives`. -/
theorem substBoundDerives {n m : ℕ} (σ : Fin n → L.Term (α ⊕ Fin m))
    {Γ : Set (ECIFormula L α n)} {φ : ECIFormula L α n} (h : ECIDerives Γ φ) :
    ECIDerives (ECIFormula.substBound σ '' Γ) (φ.substBound σ) := by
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
    rw [← ECIFormula.substLast_substBound]
    exact .all_elim (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) (ih σ)
  | ex_int t _ ih =>
    have h₁ := ih σ; rw [← ECIFormula.substLast_substBound] at h₁
    exact .ex_int (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) h₁
  | ex_elim _ _ ih₁ ih₂ =>
    have h₂ := ih₂ (liftSubst σ)
    rw [Set.image_insert_eq, image_substBound_weakenLast, ← ECIFormula.weakenLast_substBound] at h₂
    exact .ex_elim (ih₁ σ) h₂
  | class_int _ ih =>
    have h₁ := ih σ; rw [Set.image_insert_eq, ECIFormula.substBound_neg] at h₁; exact .class_int h₁
  | class_elim _ _ ih₁ ih₂ => exact .class_elim (ih₁ σ) (ih₂ σ)

/-- Weakening the outermost bound variable preserves `ECIDerives`. -/
theorem weakenDerives {n : ℕ} {Γ : Set (ECIFormula L α n)} {φ : ECIFormula L α n}
    (h : ECIDerives Γ φ) : ECIDerives (ECIFormula.weakenLast '' Γ) φ.weakenLast := by
  simp only [ECIFormula.weakenLast_def]; exact substBoundDerives _ h

/-- Substituting a term for the outermost bound variable preserves `ECIDerives`. -/
theorem substLastDerives {n : ℕ} {Γ : Set (ECIFormula L α (n + 1))} {φ : ECIFormula L α (n + 1)}
    (t : L.Term (α ⊕ Fin n)) (h : ECIDerives Γ φ) :
    ECIDerives ((fun ψ : ECIFormula L α (n + 1) ↦ ψ.substLast t) '' Γ) (φ.substLast t) := by
  simp only [ECIFormula.substLast_def]; exact substBoundDerives _ h

/-- Context substitution (transitivity of derivability) for `ECIDerives`. -/
theorem subst_ctx {n : ℕ} {Γ Δ : Set (ECIFormula L α n)} {χ : ECIFormula L α n}
    (h : ECIDerives Δ χ) (hΓ : ∀ ψ ∈ Δ, ECIDerives Γ ψ) : ECIDerives Γ χ := by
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
  | class_int _ ih =>
    refine .class_int (ih fun θ hθ ↦ ?_)
    rcases Set.mem_insert_iff.mp hθ with rfl | hm
    exacts [.hyp (Set.mem_insert _ _), (hΓ _ hm).mono (Set.subset_insert _ _)]
  | class_elim _ _ ih₁ ih₂ => exact .class_elim (ih₁ hΓ) (ih₂ hΓ)

/-- Reflexivity of implication in `ECIDerives`. -/
theorem imp_refl {n : ℕ} (Γ : Set (ECIFormula L α n)) (φ : ECIFormula L α n) :
    ECIDerives Γ (φ.imp φ) := .imp_int (.hyp (Set.mem_insert _ _))

/-- Negation introduction in `ECIDerives`. -/
theorem neg_int {n : ℕ} {Γ : Set (ECIFormula L α n)} {φ : ECIFormula L α n}
    (h : ECIDerives (insert φ Γ) .bot) : ECIDerives Γ φ.neg := by
  rw [ECIFormula.neg_def]; exact .imp_int h

/-- Negation elimination in `ECIDerives`. -/
theorem neg_elim {n : ℕ} {Γ : Set (ECIFormula L α n)} {φ : ECIFormula L α n}
    (h₁ : ECIDerives Γ φ.neg) (h₂ : ECIDerives Γ φ) : ECIDerives Γ .bot := by
  rw [ECIFormula.neg_def] at h₁; exact .imp_elim h₁ h₂

/-- Double-negation introduction in `ECIDerives`. -/
theorem double_neg_intro {n : ℕ} {Γ : Set (ECIFormula L α n)} {φ : ECIFormula L α n}
    (h : ECIDerives Γ φ) : ECIDerives Γ φ.neg.neg :=
  .neg_int (.neg_elim (.hyp (Set.mem_insert _ _)) (h.mono (Set.subset_insert _ _)))

/-- Triple-negation elimination in `ECIDerives`. -/
theorem triple_neg_elim {n : ℕ} {Γ : Set (ECIFormula L α n)} {φ : ECIFormula L α n}
    (h : ECIDerives Γ φ.neg.neg.neg) : ECIDerives Γ φ.neg :=
  .neg_int (.neg_elim (h.mono (Set.subset_insert _ _))
    (.double_neg_intro (.hyp (Set.mem_insert _ _))))

/-- Every `ECIDerives`-provable formula admits its classical marker `φ.classical`. -/
theorem class_intro_of_derives {n : ℕ} {Γ : Set (ECIFormula L α n)} {φ : ECIFormula L α n}
    (h : ECIDerives Γ φ) : ECIDerives Γ φ.classical :=
  .class_int (.neg_elim (.hyp (Set.mem_insert _ _)) (h.mono (Set.subset_insert _ _)))

end ECIDerives

private theorem image_toECI_weakenLast {n : ℕ} (Γ : Set (NIFormula L α n)) :
    ECIFormula.weakenLast '' (NIFormula.toECI '' Γ) =
      NIFormula.toECI '' (NIFormula.weakenLast '' Γ) := by
  ext χ; simp only [Set.mem_image, exists_exists_and_eq_and]
  exact exists_congr fun ψ ↦ and_congr_right fun _ ↦ by rw [NIFormula.toECI_weakenLast]

/-- Every intuitionistic natural deduction derivation embeds into `ECIDerives` via
`NIFormula.toECI`. -/
theorem niDerives_imp_eciDerives_toECI {n : ℕ} {Γ : Set (NIFormula L α n)}
    {φ : NIFormula L α n} (h : NIDerives Γ φ) :
    ECIDerives (NIFormula.toECI '' Γ) φ.toECI := by
  induction h with
  | hyp hmem => exact .hyp (Set.mem_image_of_mem _ hmem)
  | bot_elim _ ih => exact .bot_elim ih
  | and_int _ _ ih₁ ih₂ => exact .and_int ih₁ ih₂
  | and_elim_left _ ih => exact .and_elim_left ih
  | and_elim_right _ ih => exact .and_elim_right ih
  | or_int_left _ ih => exact .or_int_left ih
  | or_int_right _ ih => exact .or_int_right ih
  | or_elim _ _ _ ih₁ ih₂ ih₃ =>
    rw [Set.image_insert_eq] at ih₂ ih₃; exact .or_elim ih₁ ih₂ ih₃
  | imp_int _ ih => rw [Set.image_insert_eq] at ih; exact .imp_int ih
  | imp_elim _ _ ih₁ ih₂ => exact .imp_elim ih₁ ih₂
  | all_int _ ih => rw [← image_toECI_weakenLast] at ih; exact .all_int ih
  | all_elim t _ ih => rw [NIFormula.toECI_substLast]; exact .all_elim t ih
  | ex_int t _ ih => rw [NIFormula.toECI_substLast] at ih; exact .ex_int t ih
  | ex_elim _ _ ih₁ ih₂ =>
    rw [Set.image_insert_eq, ← image_toECI_weakenLast, NIFormula.toECI_weakenLast] at ih₂
    exact .ex_elim ih₁ ih₂

end StructuralMetatheory

/-! ### Glivenko-Type Results in `ECI` -/

section GlivenkoECI

variable {L : FirstOrder.Language.{u, v}} {α : Type w}

/-- **Glivenko's First Theorem in $\mathsf{ECI}$** (`arXiv:2605.02450v1` Theorem 5):
$A^c \vdash_{\mathsf{ECI}} \neg\neg A$. -/
theorem eci_glivenko_first {n : ℕ} (Γ : Set (ECIFormula L α n)) (φ : ECIFormula L α n) :
    ECIDerives (insert φ.classical Γ) φ.neg.neg :=
  .neg_int (.class_elim (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    (.hyp (Set.mem_insert _ _)))

/-- Singleton-context form of `eci_glivenko_first`. -/
theorem eci_glivenko_first_singleton {n : ℕ} (φ : ECIFormula L α n) :
    ECIDerives ({φ.classical} : Set (ECIFormula L α n)) φ.neg.neg := by
  simpa using eci_glivenko_first ∅ φ

/-- Converse to Theorem 5 (`arXiv:2605.02450v1` Subsection 3.1):
$\neg\neg A \vdash_{\mathsf{ECI}} A^c$. -/
theorem eci_double_neg_imp_classical {n : ℕ} (Γ : Set (ECIFormula L α n)) (φ : ECIFormula L α n) :
    ECIDerives (insert φ.neg.neg Γ) φ.classical :=
  .class_int (.neg_elim (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    (.hyp (Set.mem_insert _ _)))

/-- Singleton-context form of `eci_double_neg_imp_classical`. -/
theorem eci_double_neg_imp_classical_singleton {n : ℕ} (φ : ECIFormula L α n) :
    ECIDerives ({φ.neg.neg} : Set (ECIFormula L α n)) φ.classical := by
  simpa using eci_double_neg_imp_classical ∅ φ

/-- Derivability equivalence between $A^c$ and $\neg\neg A$ in $\mathsf{ECI}$. -/
theorem eci_classical_iff_double_neg {n : ℕ} (Γ : Set (ECIFormula L α n)) (φ : ECIFormula L α n) :
    ECIDerives Γ φ.classical ↔ ECIDerives Γ φ.neg.neg :=
  ⟨fun h ↦ .cut h (eci_glivenko_first Γ φ), fun h ↦ .cut h (eci_double_neg_imp_classical Γ φ)⟩

/-- **Glivenko's Second Theorem in $\mathsf{ECI}$** (`arXiv:2605.02450v1` Theorem 6):
$(\neg A)^c \vdash_{\mathsf{ECI}} \neg A$. -/
theorem eci_glivenko_second {n : ℕ} (Γ : Set (ECIFormula L α n)) (φ : ECIFormula L α n) :
    ECIDerives (insert φ.neg.classical Γ) φ.neg :=
  .triple_neg_elim (eci_glivenko_first Γ φ.neg)

/-- Singleton-context form of `eci_glivenko_second`. -/
theorem eci_glivenko_second_singleton {n : ℕ} (φ : ECIFormula L α n) :
    ECIDerives ({φ.neg.classical} : Set (ECIFormula L α n)) φ.neg := by
  simpa using eci_glivenko_second ∅ φ

/-- Forward direction of `arXiv:2605.02450v1` Footnote 7:
$(\neg A)^c \vdash_{\mathsf{ECI}} \neg(A^c)$. -/
theorem eci_neg_classical_imp_classical_neg {n : ℕ} (Γ : Set (ECIFormula L α n))
    (φ : ECIFormula L α n) : ECIDerives (insert φ.neg.classical Γ) φ.classical.neg :=
  .neg_int (.class_elim (.hyp (Set.mem_insert _ _))
    ((eci_glivenko_second Γ φ).mono (Set.subset_insert _ _)))

/-- Backward direction of `arXiv:2605.02450v1` Footnote 7:
$\neg(A^c) \vdash_{\mathsf{ECI}} (\neg A)^c$. -/
theorem eci_classical_neg_imp_neg_classical {n : ℕ} (Γ : Set (ECIFormula L α n))
    (φ : ECIFormula L α n) : ECIDerives (insert φ.classical.neg Γ) φ.neg.classical :=
  .class_int (.neg_elim (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    (eci_double_neg_imp_classical (insert φ.classical.neg Γ) φ))

/-- Mutual interderivability $(\neg A)^c \dashv\vdash_{\mathsf{ECI}} \neg(A^c)$
(`arXiv:2605.02450v1` Footnote 7). -/
theorem eci_neg_classical_iff_classical_neg {n : ℕ} (Γ : Set (ECIFormula L α n))
    (φ : ECIFormula L α n) :
    ECIDerives (insert φ.neg.classical Γ) φ.classical.neg ∧
      ECIDerives (insert φ.classical.neg Γ) φ.neg.classical :=
  ⟨eci_neg_classical_imp_classical_neg Γ φ, eci_classical_neg_imp_neg_classical Γ φ⟩

/-- Forward equivalence $\bot \vdash_{\mathsf{ECI}} \bot^c$ (`arXiv:2605.02450v1` Section 5). -/
theorem eci_bot_imp_bot_classical {n : ℕ} (Γ : Set (ECIFormula L α n)) :
    ECIDerives (insert (ECIFormula.bot : ECIFormula L α n) Γ) ECIFormula.bot.classical :=
  .bot_elim (.hyp (Set.mem_insert _ _))

/-- Backward equivalence $\bot^c \vdash_{\mathsf{ECI}} \bot$ (`arXiv:2605.02450v1` Section 5). -/
theorem eci_bot_classical_imp_bot {n : ℕ} (Γ : Set (ECIFormula L α n)) :
    ECIDerives (insert (ECIFormula.bot : ECIFormula L α n).classical Γ) ECIFormula.bot :=
  .class_elim (.hyp (Set.mem_insert _ _)) (.imp_int (.hyp (Set.mem_insert _ _)))

/-- Mutual interderivability $\bot \dashv\vdash_{\mathsf{ECI}} \bot^c$
(`arXiv:2605.02450v1` Section 5). -/
theorem eci_bot_classical_iff_bot {n : ℕ} (Γ : Set (ECIFormula L α n)) :
    ECIDerives (insert (ECIFormula.bot : ECIFormula L α n) Γ) ECIFormula.bot.classical ∧
      ECIDerives (insert (ECIFormula.bot : ECIFormula L α n).classical Γ) ECIFormula.bot :=
  ⟨eci_bot_imp_bot_classical Γ, eci_bot_classical_imp_bot Γ⟩

end GlivenkoECI

/-! ### Adequacy of Barroso-Nascimento's Translation `tECI` -/

section AdequacyTECI

variable {L : FirstOrder.Language.{u, v}} {α : Type w}

private theorem eci_tECI_equiv_aux :
    ∀ {n : ℕ} (Γ : Set (ECIFormula L α n)) (φ : ECIFormula L α n),
      ECIDerives (insert φ Γ) φ.tECI.toECI ∧ ECIDerives (insert φ.tECI.toECI Γ) φ
  | _, _, .atom _ _ => ⟨.hyp (Set.mem_insert _ _), .hyp (Set.mem_insert _ _)⟩
  | _, _, .bot => ⟨.hyp (Set.mem_insert _ _), .hyp (Set.mem_insert _ _)⟩
  | _, Γ, .and φ ψ => by
    obtain ⟨hf₁, hb₁⟩ := eci_tECI_equiv_aux (insert (φ.and ψ) Γ) φ
    obtain ⟨hf₂, hb₂⟩ := eci_tECI_equiv_aux (insert (φ.and ψ) Γ) ψ
    obtain ⟨_, hb₁'⟩ := eci_tECI_equiv_aux (insert (φ.tECI.toECI.and ψ.tECI.toECI) Γ) φ
    obtain ⟨_, hb₂'⟩ := eci_tECI_equiv_aux (insert (φ.tECI.toECI.and ψ.tECI.toECI) Γ) ψ
    refine ⟨.and_int (.cut (.and_elim_left (.hyp (Set.mem_insert _ _))) hf₁)
        (.cut (.and_elim_right (.hyp (Set.mem_insert _ _))) hf₂),
      .and_int (.cut (.and_elim_left (.hyp (Set.mem_insert _ _))) hb₁')
        (.cut (.and_elim_right (.hyp (Set.mem_insert _ _))) hb₂')⟩
  | _, Γ, .or φ ψ => by
    obtain ⟨hf₁, _⟩ := eci_tECI_equiv_aux (insert (φ.or ψ) Γ) φ
    obtain ⟨hf₂, _⟩ := eci_tECI_equiv_aux (insert (φ.or ψ) Γ) ψ
    obtain ⟨_, hb₁⟩ := eci_tECI_equiv_aux (insert (φ.tECI.toECI.or ψ.tECI.toECI) Γ) φ
    obtain ⟨_, hb₂⟩ := eci_tECI_equiv_aux (insert (φ.tECI.toECI.or ψ.tECI.toECI) Γ) ψ
    refine ⟨.or_elim (.hyp (Set.mem_insert _ _)) (.or_int_left hf₁) (.or_int_right hf₂),
      .or_elim (.hyp (Set.mem_insert _ _)) (.or_int_left hb₁) (.or_int_right hb₂)⟩
  | _, Γ, .imp φ ψ => by
    obtain ⟨_, hb₁⟩ := eci_tECI_equiv_aux (insert (φ.imp ψ) Γ) φ
    obtain ⟨hf₂, _⟩ := eci_tECI_equiv_aux (insert φ.tECI.toECI (insert (φ.imp ψ) Γ)) ψ
    obtain ⟨hf₁', _⟩ := eci_tECI_equiv_aux (insert (φ.tECI.toECI.imp ψ.tECI.toECI) Γ) φ
    obtain ⟨_, hb₂'⟩ := eci_tECI_equiv_aux (insert φ (insert (φ.tECI.toECI.imp ψ.tECI.toECI) Γ)) ψ
    refine ⟨.imp_int (.cut (.imp_elim (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) hb₁)
        hf₂),
      .imp_int (.cut (.imp_elim (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) hf₁')
        hb₂')⟩
  | _, Γ, .all φ => by
    obtain ⟨hf, _⟩ := eci_tECI_equiv_aux (ECIFormula.weakenLast '' insert (.all φ) Γ) φ
    obtain ⟨_, hb⟩ :=
      eci_tECI_equiv_aux (ECIFormula.weakenLast '' insert (.all φ.tECI.toECI) Γ) φ
    refine ⟨.all_int (.cut ?_ hf), .all_int (.cut ?_ hb)⟩
    · have hw : ECIDerives (ECIFormula.weakenLast '' insert (.all φ) Γ) (.all φ.liftLast) := by
        rw [← ECIFormula.weakenLast_all]
        exact .hyp (Set.mem_image_of_mem _ (Set.mem_insert _ _))
      have ha := ECIDerives.all_elim (&(Fin.last _)) hw
      rwa [ECIFormula.substLast_liftLast_last] at ha
    · have hw : ECIDerives (ECIFormula.weakenLast '' insert (.all φ.tECI.toECI) Γ)
          (.all φ.tECI.toECI.liftLast) := by
        rw [← ECIFormula.weakenLast_all]
        exact .hyp (Set.mem_image_of_mem _ (Set.mem_insert _ _))
      have ha := ECIDerives.all_elim (&(Fin.last _)) hw
      rwa [ECIFormula.substLast_liftLast_last] at ha
  | _, Γ, .ex φ => by
    obtain ⟨hf, _⟩ :=
      eci_tECI_equiv_aux (ECIFormula.weakenLast '' insert (.ex φ) Γ) φ
    obtain ⟨_, hb⟩ :=
      eci_tECI_equiv_aux (ECIFormula.weakenLast '' insert (.ex φ.tECI.toECI) Γ) φ
    refine ⟨.ex_elim (.hyp (Set.mem_insert _ _)) ?_, .ex_elim (.hyp (Set.mem_insert _ _)) ?_⟩
    · rw [ECIFormula.tECI_ex, NIFormula.toECI_ex, ECIFormula.weakenLast_ex]
      refine .ex_int (&(Fin.last _)) ?_
      rw [ECIFormula.substLast_liftLast_last]; exact hf
    · rw [ECIFormula.weakenLast_ex]
      refine .ex_int (&(Fin.last _)) ?_
      rw [ECIFormula.substLast_liftLast_last]; exact hb
  | _, Γ, .classical φ => by
    obtain ⟨hf, _⟩ :=
      eci_tECI_equiv_aux (insert φ.tECI.toECI.neg (insert φ.classical Γ)) φ
    obtain ⟨_, hb⟩ :=
      eci_tECI_equiv_aux (insert φ.neg (insert φ.tECI.toECI.neg.neg Γ)) φ
    refine ⟨.neg_int (.neg_elim ((eci_glivenko_first Γ φ).mono (Set.subset_insert _ _))
        (.neg_int (.neg_elim (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) hf))),
      .class_int (.neg_elim (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        (.neg_int (.neg_elim (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) hb)))⟩

/-- Every $\mathsf{ECI}$ formula derives its `tECI` translation in $\mathsf{ECI}$. -/
theorem eci_imp_tECI {n : ℕ} (Γ : Set (ECIFormula L α n)) (φ : ECIFormula L α n) :
    ECIDerives (insert φ Γ) φ.tECI.toECI :=
  (eci_tECI_equiv_aux Γ φ).1

/-- Every `tECI`-translated formula derives the original $\mathsf{ECI}$ formula in $\mathsf{ECI}$.
-/
theorem eci_tECI_imp {n : ℕ} (Γ : Set (ECIFormula L α n)) (φ : ECIFormula L α n) :
    ECIDerives (insert φ.tECI.toECI Γ) φ :=
  (eci_tECI_equiv_aux Γ φ).2

private theorem image_tECI_weakenLast {n : ℕ} (Γ : Set (ECIFormula L α n)) :
    NIFormula.weakenLast '' (ECIFormula.tECI '' Γ) =
      ECIFormula.tECI '' (ECIFormula.weakenLast '' Γ) := by
  ext χ; simp only [Set.mem_image, exists_exists_and_eq_and]
  exact exists_congr fun ψ ↦ and_congr_right fun _ ↦ by rw [ECIFormula.tECI_weakenLast]

/-- Forward translation soundness from $\mathsf{ECI}$ to $\mathsf{NI}$ along `tECI`. -/
theorem eciDerives_imp_niDerives_tECI {n : ℕ} {Γ : Set (ECIFormula L α n)}
    {φ : ECIFormula L α n} (h : ECIDerives Γ φ) :
    NIDerives (ECIFormula.tECI '' Γ) φ.tECI := by
  induction h with
  | hyp hmem => exact .hyp (Set.mem_image_of_mem _ hmem)
  | bot_elim _ ih => exact .bot_elim ih
  | and_int _ _ ih₁ ih₂ => exact .and_int ih₁ ih₂
  | and_elim_left _ ih => exact .and_elim_left ih
  | and_elim_right _ ih => exact .and_elim_right ih
  | or_int_left _ ih => exact .or_int_left ih
  | or_int_right _ ih => exact .or_int_right ih
  | or_elim _ _ _ ih₁ ih₂ ih₃ =>
    rw [Set.image_insert_eq] at ih₂ ih₃; exact .or_elim ih₁ ih₂ ih₃
  | imp_int _ ih => rw [Set.image_insert_eq] at ih; exact .imp_int ih
  | imp_elim _ _ ih₁ ih₂ => exact .imp_elim ih₁ ih₂
  | all_int _ ih => rw [← image_tECI_weakenLast] at ih; exact .all_int ih
  | all_elim t _ ih => rw [ECIFormula.tECI_substLast]; exact .all_elim t ih
  | ex_int t _ ih => rw [ECIFormula.tECI_substLast] at ih; exact .ex_int t ih
  | ex_elim _ _ ih₁ ih₂ =>
    rw [Set.image_insert_eq, ← image_tECI_weakenLast, ECIFormula.tECI_weakenLast] at ih₂
    exact .ex_elim ih₁ ih₂
  | class_int _ ih =>
    rw [Set.image_insert_eq, ECIFormula.tECI_neg, ECIFormula.tECI_bot] at ih
    exact .neg_int ih
  | class_elim _ _ ih₁ ih₂ =>
    rw [ECIFormula.tECI_classical] at ih₁
    rw [ECIFormula.tECI_neg] at ih₂
    exact .neg_elim ih₁ ih₂

/-- Backward translation faithfulness from $\mathsf{NI}$ to $\mathsf{ECI}$ along `tECI`. -/
theorem niDerives_tECI_imp_eciDerives {n : ℕ} {Γ : Set (ECIFormula L α n)}
    {φ : ECIFormula L α n} (h : NIDerives (ECIFormula.tECI '' Γ) φ.tECI) :
    ECIDerives Γ φ := by
  have h₁ : ECIDerives (NIFormula.toECI '' (ECIFormula.tECI '' Γ)) φ.tECI.toECI :=
    niDerives_imp_eciDerives_toECI h
  have h₂ : ECIDerives Γ φ.tECI.toECI := by
    refine h₁.subst_ctx fun θ hθ ↦ ?_
    rcases hθ with ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩
    exact .cut (.hyp hψ) (eci_imp_tECI Γ ψ)
  exact .cut h₂ (eci_tECI_imp Γ φ)

/-- **Adequacy of `tECI`** (`arXiv:2605.02450v1` Subsection 3.1):
`ECIDerives Γ φ ↔ NIDerives (ECIFormula.tECI '' Γ) φ.tECI`. -/
theorem eciDerives_iff_niDerives_tECI {n : ℕ} {Γ : Set (ECIFormula L α n)}
    {φ : ECIFormula L α n} :
    ECIDerives Γ φ ↔ NIDerives (ECIFormula.tECI '' Γ) φ.tECI :=
  ⟨eciDerives_imp_niDerives_tECI, niDerives_tECI_imp_eciDerives⟩

/-- Internal adequacy of `tECI` inside `ECIDerives`. -/
theorem eciDerives_iff_eciDerives_tECI {n : ℕ} {Γ : Set (ECIFormula L α n)}
    {φ : ECIFormula L α n} :
    ECIDerives Γ φ ↔ ECIDerives ((fun ψ : ECIFormula L α n ↦ ψ.tECI.toECI) '' Γ) φ.tECI.toECI := by
  constructor
  · intro h
    refine .cut ?_ (eci_imp_tECI _ φ)
    exact h.subst_ctx fun ψ hψ ↦
      .cut (.hyp (Set.mem_image_of_mem _ hψ)) (eci_tECI_imp _ ψ)
  · intro h
    refine .cut ?_ (eci_tECI_imp Γ φ)
    exact h.subst_ctx fun θ ⟨ψ, hψ, hEq⟩ ↦
      hEq ▸ .cut (.hyp hψ) (eci_imp_tECI Γ ψ)

/-- On $c$-free (`IsIntuitionistic`) formulas, `tECI` followed by `toECI` is the identity. -/
theorem ECIFormula.toECI_tECI_of_isIntuitionistic {n : ℕ} {φ : ECIFormula L α n}
    (h : φ.IsIntuitionistic) : φ.tECI.toECI = φ := by
  induction φ with
  | atom | bot => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp only [ECIFormula.isIntuitionistic_and, ECIFormula.isIntuitionistic_or,
      ECIFormula.isIntuitionistic_imp] at h
    simp [ih₁ h.1, ih₂ h.2]
  | all _ ih | ex _ ih => simp [ih h]
  | classical _ => exact False.elim h

/-- Conservative extension of $\mathsf{NI}$ by $\mathsf{ECI}$ on `NIFormula.toECI`-embedded
contexts and conclusions. -/
theorem eciDerives_toECI_iff_niDerives {n : ℕ} {Γ : Set (NIFormula L α n)}
    {φ : NIFormula L α n} :
    ECIDerives (NIFormula.toECI '' Γ) φ.toECI ↔ NIDerives Γ φ := by
  rw [eciDerives_iff_niDerives_tECI]
  have himg : ECIFormula.tECI '' (NIFormula.toECI '' Γ) = Γ := by
    ext ψ; simp [NIFormula.tECI_toECI]
  rw [himg, NIFormula.tECI_toECI]

/-- Conservative extension of $\mathsf{NI}$ by $\mathsf{ECI}$ on $c$-free (`IsIntuitionistic`)
formulas (`arXiv:2605.02450v1` Section 3). -/
theorem eciDerives_intuitionistic_iff_niDerives {n : ℕ} {Γ : Set (ECIFormula L α n)}
    {φ : ECIFormula L α n} (_hΓ : ∀ ψ ∈ Γ, ψ.IsIntuitionistic) (_hφ : φ.IsIntuitionistic) :
    ECIDerives Γ φ ↔ NIDerives (ECIFormula.tECI '' Γ) φ.tECI :=
  eciDerives_iff_niDerives_tECI

end AdequacyTECI

/-! ### Reductio-Elimination Transformation and Classical Embedding -/

section ReductioElimination

variable {L : FirstOrder.Language.{u, v}} {α : Type w}

/-- **Reductio-elimination across implication in $\mathsf{ECI}$**
(`arXiv:2605.02450v1` Subsection 3.1, lines 468–480): if $\neg A \vdash_{\mathsf{ECI}} \bot$
and $\vdash_{\mathsf{ECI}} A \to B$, then $\vdash_{\mathsf{ECI}} B^c$. -/
theorem eci_reductio_imp_elim {n : ℕ} {Γ : Set (ECIFormula L α n)} {φ ψ : ECIFormula L α n}
    (hPi : ECIDerives (insert φ.neg Γ) .bot) (hImp : ECIDerives Γ (φ.imp ψ)) :
    ECIDerives Γ ψ.classical := by
  refine .class_int (.cut ?_ (hPi.mono (Set.insert_subset_insert (Set.subset_insert _ _))))
  refine .neg_int (.neg_elim
    (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    (.imp_elim (hImp.mono ((Set.subset_insert _ _).trans (Set.subset_insert _ _)))
      (.hyp (Set.mem_insert _ _))))

/-- Classical-to-ecumenical translation on $\forall$-free first-order formulas (`IsAllFree`)
with classically marked premises (`arXiv:2605.02450v1` Subsection 3.1, lines 506–507):
if $\Gamma \vdash_{\mathsf{NK}} \varphi$ with $\Gamma, \varphi$ universal-free, then
$\Gamma^c \vdash_{\mathsf{ECI}} \varphi^c$. -/
theorem nkDerives_imp_eciDerives_classical_ctx {n : ℕ} {Γ : Set (NIFormula L α n)}
    {φ : NIFormula L α n} (hΓ : ∀ ψ ∈ Γ, ψ.IsAllFree) (hφ : φ.IsAllFree)
    (h : NKDerives Γ φ) :
    ECIDerives ((fun ψ : NIFormula L α n ↦ ψ.toECI.classical) '' Γ) φ.toECI.classical := by
  have hni : NIDerives ((fun ψ : NIFormula L α n ↦ ψ.neg.neg) '' Γ) φ.neg.neg :=
    (glivenko_first_allFree hΓ hφ).mp h
  have heci : ECIDerives (NIFormula.toECI '' ((fun ψ : NIFormula L α n ↦ ψ.neg.neg) '' Γ))
      φ.toECI.neg.neg := by
    simpa only [NIFormula.toECI_neg] using niDerives_imp_eciDerives_toECI hni
  have hctx : ECIDerives ((fun ψ : NIFormula L α n ↦ ψ.toECI.classical) '' Γ) φ.toECI.neg.neg := by
    refine heci.subst_ctx fun θ hθ ↦ ?_
    rcases hθ with ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩
    simp only [NIFormula.toECI_neg]
    exact .cut (.hyp (Set.mem_image_of_mem _ hψ)) (eci_glivenko_first _ ψ.toECI)
  exact .cut hctx (eci_double_neg_imp_classical _ φ.toECI)

/-- Classical-to-ecumenical translation on $\forall$-free first-order formulas (`IsAllFree`)
with un-marked premises (`arXiv:2605.02450v1` Subsection 3.1, lines 506–507):
if $\Gamma \vdash_{\mathsf{NK}} \varphi$ with $\Gamma, \varphi$ universal-free, then
$\Gamma \vdash_{\mathsf{ECI}} \varphi^c$. -/
theorem nkDerives_imp_eciDerives_classical {n : ℕ} {Γ : Set (NIFormula L α n)}
    {φ : NIFormula L α n} (hΓ : ∀ ψ ∈ Γ, ψ.IsAllFree) (hφ : φ.IsAllFree)
    (h : NKDerives Γ φ) :
    ECIDerives (NIFormula.toECI '' Γ) φ.toECI.classical := by
  refine (nkDerives_imp_eciDerives_classical_ctx hΓ hφ h).subst_ctx fun θ ⟨ψ, hψ, hEq⟩ ↦ ?_
  rw [← hEq]
  exact .class_intro_of_derives (.hyp (Set.mem_image_of_mem _ hψ))

/-- Propositional specialization (`Language.empty` at `n = 0`) of
`nkDerives_imp_eciDerives_classical` (`arXiv:2605.02450v1` Subsection 3.1, lines 401–507). -/
theorem nkDerives_imp_eciDerives_classical_prop
    {Γ : Set (NIFormula FirstOrder.Language.empty α 0)}
    {φ : NIFormula FirstOrder.Language.empty α 0}
    (hΓ : ∀ ψ ∈ Γ, ψ.IsAllFree) (hφ : φ.IsAllFree) (h : NKDerives Γ φ) :
    ECIDerives (NIFormula.toECI '' Γ) φ.toECI.classical :=
  nkDerives_imp_eciDerives_classical hΓ hφ h

/-- Full first-order embedding of $\mathsf{NK}$ into $\mathsf{ECI}$ via Kuroda's negative
translation (`NIFormula.kuroda`). -/
theorem nkDerives_imp_eciDerives_kuroda {n : ℕ} {Γ : Set (NIFormula L α n)}
    {φ : NIFormula L α n} (h : NKDerives Γ φ) :
    ECIDerives (NIFormula.toECI '' (NIFormula.kuroda '' Γ)) φ.kuroda.toECI :=
  niDerives_imp_eciDerives_toECI (nkDerives_imp_niDerives_kuroda h)

end ReductioElimination

end Papers.arxiv_2605_02450
