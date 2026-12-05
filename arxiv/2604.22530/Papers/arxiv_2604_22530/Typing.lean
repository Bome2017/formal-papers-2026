module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Peng, "DEKL 2.0: Trace-Indexed
   Knowledge Evolution in Dependent Type Theory", arXiv:2604.22530,
   https://arxiv.org/abs/2604.22530. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22530.Reduction

/-!
# DEKL 2.0 Typing System and Structural Metatheory

Formalizes the typing rules and structural metatheorems of Chen Peng,
*DEKL 2.0: Trace-Indexed Knowledge Evolution in Dependent Type Theory* (`arXiv:2604.22530`),
Sections 3, 4, 7.5, and Appendix A.

## Main definitions

- `Ctx`, `Lookup`: de Bruijn typing contexts and shifted variable lookup.
- `Judgment`, `Deriv`, `CtxWf` (`⊢ Γ ctx`), and `HasType` (`Γ ⊢ t : A`): context formation and
  typing judgments covering universes, dependent products, conversion, finite traces,
  `trace-elim`, trace extensions, and trace-indexed knowledge restrictions.

## Main results

- `hasType_ren` and `weakening` (Theorem 7.3, `thm:weakening`): admissibility of renaming and
  context weakening.
- `hasType_subst` and `substitution` (Theorem 7.4, `thm:substitution`): simultaneous and
  single-variable substitution admissibility.
- `hasType_ctx_conv`: context conversion admissibility.
- `regularity`: every derivable `Γ ⊢ t : A` has a well-sorted type `Γ ⊢ A : U`.
- `subject_reduction` and `subject_reduction_multi` (Theorem 7.5, `thm:subject-reduction`):
  one-step and multi-step operational reduction preserve typing.
-/

public section

namespace Papers.arxiv_2604_22530

open Opposite

universe u

/-- A de Bruijn typing context `Γ` (head is de Bruijn index `0`). -/
abbrev Ctx (ts : TransitionSystem.{u}) (Kf : KnowledgePresheaf.{u, u} ts) : Type u :=
  List (Term ts Kf)

/-- Judgment tag distinguishing context well-formedness from typing (`main.tex` Appendix A). -/
inductive Judgment (ts : TransitionSystem.{u}) (Kf : KnowledgePresheaf.{u, u} ts) : Type u
  | wf
  | hasType (t A : Term ts Kf)

section Typing

variable {ts : TransitionSystem.{u}} {Kf : KnowledgePresheaf.{u, u} ts}

/-- De Bruijn context lookup returning the bound type shifted into the scope of `Γ`. -/
inductive Lookup : Ctx ts Kf → ℕ → Term ts Kf → Prop
  | zero {Γ : Ctx ts Kf} {A : Term ts Kf} :
      Lookup (A :: Γ) 0 (Term.wk A)
  | succ {Γ : Ctx ts Kf} {n : ℕ} {A B : Term ts Kf} :
      Lookup Γ n A → Lookup (B :: Γ) (n + 1) (Term.wk A)

theorem Lookup.functional {Γ : Ctx ts Kf} {n : ℕ} {A B : Term ts Kf}
    (h₁ : Lookup Γ n A) (h₂ : Lookup Γ n B) : A = B := by
  induction h₁ generalizing B with
  | zero =>
      cases h₂
      rfl
  | succ _ ih =>
      cases h₂ with
      | succ h' => exact congrArg Term.wk (ih h')

/-- Simultaneous inductive derivation system for DEKL 2.0 context formation (`⊢ Γ ctx`)
and typing (`Γ ⊢ t : A`) (`main.tex` Sections 3–4 and Appendix A). -/
inductive Deriv : Ctx ts Kf → Judgment ts Kf → Prop
  | ctxNil : Deriv [] .wf
  | ctxCons {Γ : Ctx ts Kf} {A : Term ts Kf} {s : UniverseSort} :
      Deriv Γ .wf → Deriv Γ (.hasType A (.sort s)) → Deriv (A :: Γ) .wf
  | var {Γ : Ctx ts Kf} {n : ℕ} {A : Term ts Kf} :
      Deriv Γ .wf → Lookup Γ n A → Deriv Γ (.hasType (.var n) A)
  | sort {Γ : Ctx ts Kf} {s₁ s₂ : UniverseSort} :
      Deriv Γ .wf → SortAxiom s₁ s₂ → Deriv Γ (.hasType (.sort s₁) (.sort s₂))
  | stateTy {Γ : Ctx ts Kf} :
      Deriv Γ .wf → Deriv Γ (.hasType .stateTy (.sort (.uc 0)))
  | eventTy {Γ : Ctx ts Kf} :
      Deriv Γ .wf → Deriv Γ (.hasType .eventTy (.sort (.uc 0)))
  | natTy {Γ : Ctx ts Kf} :
      Deriv Γ .wf → Deriv Γ (.hasType .natTy (.sort (.uc 0)))
  | bot {Γ : Ctx ts Kf} :
      Deriv Γ .wf → Deriv Γ (.hasType .bot (.sort .prop))
  | stepTy {Γ σ₁ e σ₂} :
      Deriv Γ (.hasType σ₁ .stateTy) → Deriv Γ (.hasType e .eventTy) →
      Deriv Γ (.hasType σ₂ .stateTy) →
      Deriv Γ (.hasType (.stepTy σ₁ e σ₂) (.sort (.uc 0)))
  | finTraceTy {Γ σ₀ σ₁} :
      Deriv Γ (.hasType σ₀ .stateTy) → Deriv Γ (.hasType σ₁ .stateTy) →
      Deriv Γ (.hasType (.finTraceTy σ₀ σ₁) (.sort (.uc 0)))
  | extTy {Γ σ₀ σ₁ σ₂ τ₁ τ₂} :
      Deriv Γ (.hasType σ₀ .stateTy) → Deriv Γ (.hasType σ₁ .stateTy) →
      Deriv Γ (.hasType σ₂ .stateTy) →
      Deriv Γ (.hasType τ₁ (.finTraceTy σ₀ σ₁)) → Deriv Γ (.hasType τ₂ (.finTraceTy σ₀ σ₂)) →
      Deriv Γ (.hasType (.extTy τ₁ τ₂) (.sort (.uc 0)))
  | knowTy {Γ σ₀ σ₁ τ} :
      Deriv Γ (.hasType σ₀ .stateTy) → Deriv Γ (.hasType σ₁ .stateTy) →
      Deriv Γ (.hasType τ (.finTraceTy σ₀ σ₁)) →
      Deriv Γ (.hasType (.knowTy τ) (.sort (.typeL 0)))
  | pi {Γ A B} {s₁ s₂ s₃ : UniverseSort} :
      Deriv Γ (.hasType A (.sort s₁)) → Deriv (A :: Γ) (.hasType B (.sort s₂)) →
      PiRule s₁ s₂ s₃ → Deriv Γ (.hasType (.pi A B) (.sort s₃))
  | lam {Γ A B t} {s₁ s₂ s₃ : UniverseSort} :
      Deriv Γ (.hasType A (.sort s₁)) → Deriv (A :: Γ) (.hasType B (.sort s₂)) →
      PiRule s₁ s₂ s₃ → Deriv (A :: Γ) (.hasType t B) →
      Deriv Γ (.hasType (.lam A t) (.pi A B))
  | app {Γ f a A B} :
      Deriv Γ (.hasType f (.pi A B)) → Deriv Γ (.hasType a A) →
      Deriv Γ (.hasType (.app f a) (Term.subst0 B a))
  | stateConst {Γ} (σ : ts.State) :
      Deriv Γ .wf → Deriv Γ (.hasType (.stateConst σ) .stateTy)
  | eventConst {Γ} (e : ts.Event) :
      Deriv Γ .wf → Deriv Γ (.hasType (.eventConst e) .eventTy)
  | stepConst {Γ} {σ₁ σ₂ : ts.State} {e : ts.Event} (π : ts.Step σ₁ e σ₂) :
      Deriv Γ .wf →
      Deriv Γ (.hasType (.stepConst π) (.stepTy (.stateConst σ₁) (.eventConst e) (.stateConst σ₂)))
  | zero {Γ} :
      Deriv Γ .wf → Deriv Γ (.hasType .zero .natTy)
  | succ {Γ n} :
      Deriv Γ (.hasType n .natTy) → Deriv Γ (.hasType (.succ n) .natTy)
  | nil {Γ σ} :
      Deriv Γ (.hasType σ .stateTy) → Deriv Γ (.hasType (.nil σ) (.finTraceTy σ σ))
  | step {Γ σ₀ σ₁ σ₂ τ e π} :
      Deriv Γ (.hasType σ₀ .stateTy) → Deriv Γ (.hasType σ₁ .stateTy) →
      Deriv Γ (.hasType σ₂ .stateTy) →
      Deriv Γ (.hasType τ (.finTraceTy σ₀ σ₁)) → Deriv Γ (.hasType e .eventTy) →
      Deriv Γ (.hasType π (.stepTy σ₁ e σ₂)) →
      Deriv Γ (.hasType (.step σ₁ τ e π) (.finTraceTy σ₀ σ₂))
  | traceElim {Γ σ₀ σ₁ P base sc τ} {s : UniverseSort} :
      Deriv Γ (.hasType σ₀ .stateTy) → Deriv Γ (.hasType σ₁ .stateTy) →
      Deriv Γ (.hasType P (Term.traceMotiveTy σ₀ s)) →
      Deriv Γ (.hasType base (.app (.app P σ₀) (.nil σ₀))) →
      Deriv Γ (.hasType sc (Term.traceStepCaseTy σ₀ P)) →
      Deriv Γ (.hasType τ (.finTraceTy σ₀ σ₁)) →
      Deriv Γ (.hasType (.traceElim σ₀ P base sc σ₁ τ) (.app (.app P σ₁) τ))
  | idExt {Γ σ₀ σ₁ τ} :
      Deriv Γ (.hasType σ₀ .stateTy) → Deriv Γ (.hasType σ₁ .stateTy) →
      Deriv Γ (.hasType τ (.finTraceTy σ₀ σ₁)) →
      Deriv Γ (.hasType (.idExt τ) (.extTy τ τ))
  | stepExt {Γ σ₀ σ₁ σ₂ τ e π} :
      Deriv Γ (.hasType σ₀ .stateTy) → Deriv Γ (.hasType σ₁ .stateTy) →
      Deriv Γ (.hasType σ₂ .stateTy) →
      Deriv Γ (.hasType τ (.finTraceTy σ₀ σ₁)) → Deriv Γ (.hasType e .eventTy) →
      Deriv Γ (.hasType π (.stepTy σ₁ e σ₂)) →
      Deriv Γ (.hasType (.stepExt σ₁ τ e π) (.extTy τ (.step σ₁ τ e π)))
  | compExt {Γ σ₀ σ₁ σ₂ σ₃ τ₁ τ₂ τ₃ ε₁ ε₂} :
      Deriv Γ (.hasType σ₀ .stateTy) → Deriv Γ (.hasType σ₁ .stateTy) →
      Deriv Γ (.hasType σ₂ .stateTy) → Deriv Γ (.hasType σ₃ .stateTy) →
      Deriv Γ (.hasType τ₁ (.finTraceTy σ₀ σ₁)) →
      Deriv Γ (.hasType τ₂ (.finTraceTy σ₀ σ₂)) →
      Deriv Γ (.hasType τ₃ (.finTraceTy σ₀ σ₃)) →
      Deriv Γ (.hasType ε₁ (.extTy τ₁ τ₂)) → Deriv Γ (.hasType ε₂ (.extTy τ₂ τ₃)) →
      Deriv Γ (.hasType (.compExt ε₁ ε₂) (.extTy τ₁ τ₃))
  | knowConst {Γ} {τ : FiniteTraceCat ts} (k : Kf.obj (op τ)) :
      Deriv Γ .wf → Deriv Γ (.hasType (.knowConst k) (.knowTy (Term.quoteTrace τ.trace)))
  | restrict {Γ σ₀ σ₁ σ₂ τ₁ τ₂ ε k} :
      Deriv Γ (.hasType σ₀ .stateTy) → Deriv Γ (.hasType σ₁ .stateTy) →
      Deriv Γ (.hasType σ₂ .stateTy) →
      Deriv Γ (.hasType τ₁ (.finTraceTy σ₀ σ₁)) →
      Deriv Γ (.hasType τ₂ (.finTraceTy σ₀ σ₂)) →
      Deriv Γ (.hasType ε (.extTy τ₁ τ₂)) → Deriv Γ (.hasType k (.knowTy τ₂)) →
      Deriv Γ (.hasType (.restrict ε k) (.knowTy τ₁))
  | conv {Γ t A B} {s : UniverseSort} :
      Deriv Γ (.hasType t A) → Deriv Γ (.hasType B (.sort s)) → Conv A B →
      Deriv Γ (.hasType t B)

/-- Context well-formedness judgment `⊢ Γ ctx`. -/
abbrev CtxWf (Γ : Ctx ts Kf) : Prop := Deriv Γ .wf

/-- DEKL 2.0 typing judgment `Γ ⊢ t : A`. -/
abbrev HasType (Γ : Ctx ts Kf) (t A : Term ts Kf) : Prop := Deriv Γ (.hasType t A)

/-- Every derivable judgment lives in a well-formed context. -/
theorem Deriv.ctxWf {Γ : Ctx ts Kf} {J : Judgment ts Kf} (h : Deriv Γ J) : CtxWf Γ := by
  induction h with
  | ctxNil => exact .ctxNil
  | ctxCons hΓ hA _ _ => exact .ctxCons hΓ hA
  | var hΓ _ | sort hΓ _ | stateTy hΓ | eventTy hΓ | natTy hΓ | bot hΓ
  | stateConst _ hΓ | eventConst _ hΓ | stepConst _ hΓ | zero hΓ
  | knowConst _ hΓ => exact hΓ
  | stepTy _ _ _ ih _ _ | finTraceTy _ _ ih _ | extTy _ _ _ _ _ ih _ _ _ _
  | knowTy _ _ _ ih _ _ | pi _ _ _ ih _ | lam _ _ _ _ ih _ _ | app _ _ ih _
  | succ _ ih | nil _ ih | step _ _ _ _ _ _ ih _ _ _ _ _
  | traceElim _ _ _ _ _ _ ih _ _ _ _ _ | idExt _ _ _ ih _ _
  | stepExt _ _ _ _ _ _ ih _ _ _ _ _ | compExt _ _ _ _ _ _ _ _ _ ih _ _ _ _ _ _ _ _
  | restrict _ _ _ _ _ _ _ ih _ _ _ _ _ _ | conv _ _ _ ih _ => exact ih

/-- Canonical typing derivation for `Term.quoteTrace τ`. -/
theorem hasType_quoteTrace {Γ : Ctx ts Kf} (hΓ : CtxWf Γ) {σ₀ : ts.State} :
    ∀ {σ₁ : ts.State} (τ : FinTrace ts σ₀ σ₁),
      HasType Γ (Term.quoteTrace τ) (.finTraceTy (.stateConst σ₀) (.stateConst σ₁))
  | _, .nil => .nil (.stateConst σ₀ hΓ)
  | _, .step (σ₁ := σm) (σ₂ := σ₂) τ' e π =>
      .step (.stateConst σ₀ hΓ) (.stateConst σm hΓ) (.stateConst σ₂ hΓ)
        (hasType_quoteTrace hΓ τ') (.eventConst e hΓ) (.stepConst π hΓ)

/-- Canonical typing derivation for `Term.quoteNat n`. -/
theorem hasType_quoteNat {Γ : Ctx ts Kf} (hΓ : CtxWf Γ) :
    ∀ n : ℕ, HasType Γ (Term.quoteNat n) .natTy
  | 0 => .zero hΓ
  | n + 1 => .succ (hasType_quoteNat hΓ n)

/-! ### Renaming and Weakening (Theorem 7.3) -/

/-- A valid context renaming `ρ` from `Γ` to `Δ`. -/
def RenOk (ρ : ℕ → ℕ) (Γ Δ : Ctx ts Kf) : Prop :=
  ∀ {n : ℕ} {A : Term ts Kf}, Lookup Γ n A → Lookup Δ (ρ n) (Term.ren ρ A)

theorem renOk_lift {ρ : ℕ → ℕ} {Γ Δ : Ctx ts Kf} {A : Term ts Kf} (hρ : RenOk ρ Γ Δ) :
    RenOk (Term.liftRen ρ) (A :: Γ) (Term.ren ρ A :: Δ) := by
  intro n B hlu
  cases hlu with
  | zero =>
      rw [← Term.wk_ren_comm]
      exact .zero
  | @succ _ _ A' _ h' =>
      rw [Term.liftRen_succ, ← Term.wk_ren_comm]
      exact .succ (hρ h')

private theorem deriv_ren {Γ : Ctx ts Kf} {J : Judgment ts Kf} (h : Deriv Γ J) :
    ∀ {Δ : Ctx ts Kf} {ρ : ℕ → ℕ}, CtxWf Δ → RenOk ρ Γ Δ →
      match J with
      | .wf => CtxWf Δ
      | .hasType t A => HasType Δ (Term.ren ρ t) (Term.ren ρ A) := by
  induction h with
  | ctxNil | ctxCons _ _ _ _ => intro _ _ hΔ _; exact hΔ
  | var _ hlu _ => intro _ _ hΔ hρ; exact .var hΔ (hρ hlu)
  | sort _ hax _ => intro _ _ hΔ _; exact .sort hΔ hax
  | stateTy _ _ => intro _ _ hΔ _; exact .stateTy hΔ
  | eventTy _ _ => intro _ _ hΔ _; exact .eventTy hΔ
  | natTy _ _ => intro _ _ hΔ _; exact .natTy hΔ
  | bot _ _ => intro _ _ hΔ _; exact .bot hΔ
  | stepTy _ _ _ ih1 ih2 ih3 =>
      intro _ _ hΔ hρ; exact .stepTy (ih1 hΔ hρ) (ih2 hΔ hρ) (ih3 hΔ hρ)
  | finTraceTy _ _ ih1 ih2 =>
      intro _ _ hΔ hρ; exact .finTraceTy (ih1 hΔ hρ) (ih2 hΔ hρ)
  | extTy _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
      intro _ _ hΔ hρ
      exact .extTy (ih1 hΔ hρ) (ih2 hΔ hρ) (ih3 hΔ hρ) (ih4 hΔ hρ) (ih5 hΔ hρ)
  | knowTy _ _ _ ih1 ih2 ih3 =>
      intro _ _ hΔ hρ; exact .knowTy (ih1 hΔ hρ) (ih2 hΔ hρ) (ih3 hΔ hρ)
  | pi _ _ hr ihA ihB =>
      intro _ _ hΔ hρ
      have hA' := ihA hΔ hρ
      exact .pi hA' (ihB (.ctxCons hΔ hA') (renOk_lift hρ)) hr
  | lam _ _ hr _ ihA ihB iht =>
      intro _ _ hΔ hρ
      have hA' := ihA hΔ hρ
      exact .lam hA' (ihB (.ctxCons hΔ hA') (renOk_lift hρ)) hr
        (iht (.ctxCons hΔ hA') (renOk_lift hρ))
  | app _ _ ihf iha =>
      intro _ _ hΔ hρ
      dsimp only
      rw [Term.ren_subst0]
      exact .app (ihf hΔ hρ) (iha hΔ hρ)
  | stateConst σ _ _ => intro _ _ hΔ _; exact .stateConst σ hΔ
  | eventConst e _ _ => intro _ _ hΔ _; exact .eventConst e hΔ
  | stepConst π _ _ => intro _ _ hΔ _; exact .stepConst π hΔ
  | zero _ _ => intro _ _ hΔ _; exact .zero hΔ
  | succ _ ih => intro _ _ hΔ hρ; exact .succ (ih hΔ hρ)
  | nil _ ih => intro _ _ hΔ hρ; exact .nil (ih hΔ hρ)
  | step _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      intro _ _ hΔ hρ
      exact .step (ih1 hΔ hρ) (ih2 hΔ hρ) (ih3 hΔ hρ) (ih4 hΔ hρ) (ih5 hΔ hρ) (ih6 hΔ hρ)
  | traceElim _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      intro _ _ hΔ hρ
      dsimp only
      have hP' := ih3 hΔ hρ
      dsimp only at hP'
      rw [Term.ren_traceMotiveTy] at hP'
      have hsc' := ih5 hΔ hρ
      dsimp only at hsc'
      rw [Term.ren_traceStepCaseTy] at hsc'
      exact .traceElim (ih1 hΔ hρ) (ih2 hΔ hρ) hP' (ih4 hΔ hρ) hsc' (ih6 hΔ hρ)
  | idExt _ _ _ ih1 ih2 ih3 =>
      intro _ _ hΔ hρ; exact .idExt (ih1 hΔ hρ) (ih2 hΔ hρ) (ih3 hΔ hρ)
  | stepExt _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      intro _ _ hΔ hρ
      exact .stepExt (ih1 hΔ hρ) (ih2 hΔ hρ) (ih3 hΔ hρ) (ih4 hΔ hρ) (ih5 hΔ hρ) (ih6 hΔ hρ)
  | compExt _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 =>
      intro _ _ hΔ hρ
      exact .compExt (ih1 hΔ hρ) (ih2 hΔ hρ) (ih3 hΔ hρ) (ih4 hΔ hρ)
        (ih5 hΔ hρ) (ih6 hΔ hρ) (ih7 hΔ hρ) (ih8 hΔ hρ) (ih9 hΔ hρ)
  | knowConst k _ _ =>
      intro _ _ hΔ _
      simpa only [Term.ren_knowConst, Term.ren_knowTy, Term.ren_quoteTrace] using
        Deriv.knowConst k hΔ
  | restrict _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
      intro _ _ hΔ hρ
      exact .restrict (ih1 hΔ hρ) (ih2 hΔ hρ) (ih3 hΔ hρ) (ih4 hΔ hρ)
        (ih5 hΔ hρ) (ih6 hΔ hρ) (ih7 hΔ hρ)
  | conv _ _ hconv iht ihB =>
      intro _ _ hΔ hρ
      exact .conv (iht hΔ hρ) (ihB hΔ hρ) (conv_ren _ hconv)

/-- General renaming admissibility for DEKL 2.0 typing derivations. -/
theorem hasType_ren {Γ Δ : Ctx ts Kf} {ρ : ℕ → ℕ} {t A : Term ts Kf}
    (ht : HasType Γ t A) (hΔ : CtxWf Δ) (hρ : RenOk ρ Γ Δ) :
    HasType Δ (Term.ren ρ t) (Term.ren ρ A) :=
  deriv_ren ht hΔ hρ

/-- **Theorem 7.3 (Weakening)** (`main.tex` lines 673–679, `thm:weakening`):
if `Γ ⊢ t : A` and `Γ ⊢ B : U`, then `Γ, x : B ⊢ t : A` (with free variables shifted by `wk`). -/
theorem weakening {Γ : Ctx ts Kf} {t A B : Term ts Kf} {s : UniverseSort}
    (ht : HasType Γ t A) (hB : HasType Γ B (.sort s)) :
    HasType (B :: Γ) (Term.wk t) (Term.wk A) :=
  hasType_ren ht (.ctxCons ht.ctxWf hB) (fun hlu ↦ .succ hlu)

/-! ### Simultaneous Substitution and Substitution Theorem (Theorem 7.4) -/

/-- A well-typed simultaneous substitution `σ` from context `Γ` to context `Δ`. -/
def SubstOk (σ : ℕ → Term ts Kf) (Γ Δ : Ctx ts Kf) : Prop :=
  ∀ {n : ℕ} {A : Term ts Kf}, Lookup Γ n A → HasType Δ (σ n) (Term.subst σ A)

theorem substOk_lift {σ : ℕ → Term ts Kf} {Γ Δ : Ctx ts Kf} {A : Term ts Kf} {s : UniverseSort}
    (hΔ : CtxWf Δ) (hA : HasType Δ (Term.subst σ A) (.sort s)) (hσ : SubstOk σ Γ Δ) :
    SubstOk (Term.liftSubst σ) (A :: Γ) (Term.subst σ A :: Δ) := by
  intro n B hlu
  cases hlu with
  | zero =>
      rw [Term.liftSubst_zero, ← Term.wk_subst_comm]
      exact .var (.ctxCons hΔ hA) .zero
  | @succ _ _ A' _ h' =>
      rw [Term.liftSubst_succ, ← Term.wk_subst_comm]
      exact weakening (hσ h') hA

private theorem deriv_subst {Γ : Ctx ts Kf} {J : Judgment ts Kf} (h : Deriv Γ J) :
    ∀ {Δ : Ctx ts Kf} {σ : ℕ → Term ts Kf}, CtxWf Δ → SubstOk σ Γ Δ →
      match J with
      | .wf => CtxWf Δ
      | .hasType t A => HasType Δ (Term.subst σ t) (Term.subst σ A) := by
  induction h with
  | ctxNil | ctxCons _ _ _ _ => intro _ _ hΔ _; exact hΔ
  | var _ hlu _ => intro _ _ _ hσ; exact hσ hlu
  | sort _ hax _ => intro _ _ hΔ _; exact .sort hΔ hax
  | stateTy _ _ => intro _ _ hΔ _; exact .stateTy hΔ
  | eventTy _ _ => intro _ _ hΔ _; exact .eventTy hΔ
  | natTy _ _ => intro _ _ hΔ _; exact .natTy hΔ
  | bot _ _ => intro _ _ hΔ _; exact .bot hΔ
  | stepTy _ _ _ ih1 ih2 ih3 =>
      intro _ _ hΔ hσ; exact .stepTy (ih1 hΔ hσ) (ih2 hΔ hσ) (ih3 hΔ hσ)
  | finTraceTy _ _ ih1 ih2 =>
      intro _ _ hΔ hσ; exact .finTraceTy (ih1 hΔ hσ) (ih2 hΔ hσ)
  | extTy _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
      intro _ _ hΔ hσ
      exact .extTy (ih1 hΔ hσ) (ih2 hΔ hσ) (ih3 hΔ hσ) (ih4 hΔ hσ) (ih5 hΔ hσ)
  | knowTy _ _ _ ih1 ih2 ih3 =>
      intro _ _ hΔ hσ; exact .knowTy (ih1 hΔ hσ) (ih2 hΔ hσ) (ih3 hΔ hσ)
  | pi _ _ hr ihA ihB =>
      intro _ _ hΔ hσ
      have hA' := ihA hΔ hσ
      exact .pi hA' (ihB (.ctxCons hΔ hA') (substOk_lift hΔ hA' hσ)) hr
  | lam _ _ hr _ ihA ihB iht =>
      intro _ _ hΔ hσ
      have hA' := ihA hΔ hσ
      exact .lam hA' (ihB (.ctxCons hΔ hA') (substOk_lift hΔ hA' hσ)) hr
        (iht (.ctxCons hΔ hA') (substOk_lift hΔ hA' hσ))
  | app _ _ ihf iha =>
      intro _ _ hΔ hσ
      dsimp only
      rw [Term.subst_subst0]
      exact .app (ihf hΔ hσ) (iha hΔ hσ)
  | stateConst s _ _ => intro _ _ hΔ _; exact .stateConst s hΔ
  | eventConst e _ _ => intro _ _ hΔ _; exact .eventConst e hΔ
  | stepConst π _ _ => intro _ _ hΔ _; exact .stepConst π hΔ
  | zero _ _ => intro _ _ hΔ _; exact .zero hΔ
  | succ _ ih => intro _ _ hΔ hσ; exact .succ (ih hΔ hσ)
  | nil _ ih => intro _ _ hΔ hσ; exact .nil (ih hΔ hσ)
  | step _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      intro _ _ hΔ hσ
      exact .step (ih1 hΔ hσ) (ih2 hΔ hσ) (ih3 hΔ hσ) (ih4 hΔ hσ) (ih5 hΔ hσ) (ih6 hΔ hσ)
  | traceElim _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      intro _ _ hΔ hσ
      dsimp only
      have hP' := ih3 hΔ hσ
      dsimp only at hP'
      rw [Term.subst_traceMotiveTy] at hP'
      have hsc' := ih5 hΔ hσ
      dsimp only at hsc'
      rw [Term.subst_traceStepCaseTy] at hsc'
      exact .traceElim (ih1 hΔ hσ) (ih2 hΔ hσ) hP' (ih4 hΔ hσ) hsc' (ih6 hΔ hσ)
  | idExt _ _ _ ih1 ih2 ih3 =>
      intro _ _ hΔ hσ; exact .idExt (ih1 hΔ hσ) (ih2 hΔ hσ) (ih3 hΔ hσ)
  | stepExt _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      intro _ _ hΔ hσ
      exact .stepExt (ih1 hΔ hσ) (ih2 hΔ hσ) (ih3 hΔ hσ) (ih4 hΔ hσ) (ih5 hΔ hσ) (ih6 hΔ hσ)
  | compExt _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 =>
      intro _ _ hΔ hσ
      exact .compExt (ih1 hΔ hσ) (ih2 hΔ hσ) (ih3 hΔ hσ) (ih4 hΔ hσ)
        (ih5 hΔ hσ) (ih6 hΔ hσ) (ih7 hΔ hσ) (ih8 hΔ hσ) (ih9 hΔ hσ)
  | knowConst k _ _ =>
      intro _ _ hΔ _
      simpa only [Term.subst_knowConst, Term.subst_knowTy, Term.subst_quoteTrace] using
        Deriv.knowConst k hΔ
  | restrict _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
      intro _ _ hΔ hσ
      exact .restrict (ih1 hΔ hσ) (ih2 hΔ hσ) (ih3 hΔ hσ) (ih4 hΔ hσ)
        (ih5 hΔ hσ) (ih6 hΔ hσ) (ih7 hΔ hσ)
  | conv _ _ hconv iht ihB =>
      intro _ _ hΔ hσ
      exact .conv (iht hΔ hσ) (ihB hΔ hσ) (conv_subst (fun _ ↦ .refl _) hconv)

/-- Simultaneous substitution admissibility for DEKL 2.0 typing derivations. -/
theorem hasType_subst {Γ Δ : Ctx ts Kf} {σ : ℕ → Term ts Kf} {t A : Term ts Kf}
    (ht : HasType Γ t A) (hΔ : CtxWf Δ) (hσ : SubstOk σ Γ Δ) :
    HasType Δ (Term.subst σ t) (Term.subst σ A) :=
  deriv_subst ht hΔ hσ

/-- **Theorem 7.4 (Substitution)** (`main.tex` lines 687–693, `thm:substitution`):
if `Γ, x : A ⊢ t : B` and `Γ ⊢ s : A`, then `Γ ⊢ t[s/x] : B[s/x]`. -/
theorem substitution {Γ : Ctx ts Kf} {A B t s : Term ts Kf}
    (ht : HasType (A :: Γ) t B) (hs : HasType Γ s A) :
    HasType Γ (Term.subst0 t s) (Term.subst0 B s) := by
  refine hasType_subst ht hs.ctxWf ?_
  intro n C hlu
  cases hlu with
  | zero =>
      change HasType Γ s (Term.subst0 (Term.wk A) s)
      rw [Term.subst0_wk]
      exact hs
  | @succ _ k A' _ h' =>
      change HasType Γ (.var k) (Term.subst0 (Term.wk A') s)
      rw [Term.subst0_wk]
      exact .var hs.ctxWf h'

/-- Context conversion admissibility: replacing the head binding `A` by a convertible
well-sorted type `A'` preserves typing. -/
theorem hasType_ctx_conv {Γ : Ctx ts Kf} {A A' t B : Term ts Kf} {sA sA' : UniverseSort}
    (ht : HasType (A :: Γ) t B)
    (hA : HasType Γ A (.sort sA))
    (hA' : HasType Γ A' (.sort sA'))
    (hconv : Conv A A') :
    HasType (A' :: Γ) t B := by
  have hsub := hasType_subst ht (.ctxCons hA'.ctxWf hA') (σ := Term.idSubst) (by
    intro n C hlu
    rw [Term.subst_id]
    cases hlu with
    | zero =>
        exact .conv (.var (.ctxCons hA'.ctxWf hA') .zero) (weakening hA hA')
          (conv_ren Nat.succ (.symm _ _ hconv))
    | succ h' =>
        exact .var (.ctxCons hA'.ctxWf hA') (.succ h'))
  simpa only [Term.subst_id] using hsub

/-! ### Typing Inversion Lemmas -/

theorem inv_pi {Γ : Ctx ts Kf} {A B C : Term ts Kf} (h : HasType Γ (.pi A B) C) :
    ∃ s₁ s₂ s₃, HasType Γ A (.sort s₁) ∧ HasType (A :: Γ) B (.sort s₂) ∧
      PiRule s₁ s₂ s₃ ∧ Conv (.sort s₃) C := by
  have aux : ∀ {Γ' : Ctx ts Kf} {J : Judgment ts Kf}, Deriv Γ' J →
      ∀ {A' B' C' : Term ts Kf}, J = .hasType (.pi A' B') C' →
        ∃ s₁ s₂ s₃, HasType Γ' A' (.sort s₁) ∧ HasType (A' :: Γ') B' (.sort s₂) ∧
          PiRule s₁ s₂ s₃ ∧ Conv (.sort s₃) C' := by
    intro Γ' J hd
    induction hd with
    | pi hA hB hr _ _ =>
        intro A' B' C' hJ
        injection hJ with ht hC
        injection ht with h1 h2
        subst h1; subst h2; subst hC
        exact ⟨_, _, _, hA, hB, hr, .refl _⟩
    | conv _ _ hconv ih _ =>
        intro A' B' C' hJ
        injection hJ with ht hC
        subst hC
        rcases ih (congrArg₂ Judgment.hasType ht rfl) with ⟨s₁, s₂, s₃, hA, hB, hr, hc⟩
        exact ⟨s₁, s₂, s₃, hA, hB, hr, .trans _ _ _ hc hconv⟩
    | _ => intro _ _ _ hJ; cases hJ
  exact aux h rfl

theorem inv_lam {Γ : Ctx ts Kf} {A b C : Term ts Kf} (h : HasType Γ (.lam A b) C) :
    ∃ B s₁ s₂ s₃, HasType Γ A (.sort s₁) ∧ HasType (A :: Γ) B (.sort s₂) ∧
      PiRule s₁ s₂ s₃ ∧ HasType (A :: Γ) b B ∧ Conv (.pi A B) C := by
  have aux : ∀ {Γ' : Ctx ts Kf} {J : Judgment ts Kf}, Deriv Γ' J →
      ∀ {A' b' C' : Term ts Kf}, J = .hasType (.lam A' b') C' →
        ∃ B s₁ s₂ s₃, HasType Γ' A' (.sort s₁) ∧ HasType (A' :: Γ') B (.sort s₂) ∧
          PiRule s₁ s₂ s₃ ∧ HasType (A' :: Γ') b' B ∧ Conv (.pi A' B) C' := by
    intro Γ' J hd
    induction hd with
    | lam hA hB hr hb _ _ _ =>
        intro A' b' C' hJ
        injection hJ with ht hC
        injection ht with h1 h2
        subst h1; subst h2; subst hC
        exact ⟨_, _, _, _, hA, hB, hr, hb, .refl _⟩
    | conv _ _ hconv ih _ =>
        intro A' b' C' hJ
        injection hJ with ht hC
        subst hC
        rcases ih (congrArg₂ Judgment.hasType ht rfl) with ⟨B, s₁, s₂, s₃, hA, hB, hr, hb, hc⟩
        exact ⟨B, s₁, s₂, s₃, hA, hB, hr, hb, .trans _ _ _ hc hconv⟩
    | _ => intro _ _ _ hJ; cases hJ
  exact aux h rfl

theorem inv_nil {Γ : Ctx ts Kf} {σ C : Term ts Kf} (h : HasType Γ (.nil σ) C) :
    HasType Γ σ .stateTy ∧ Conv (.finTraceTy σ σ) C := by
  have aux : ∀ {Γ' : Ctx ts Kf} {J : Judgment ts Kf}, Deriv Γ' J →
      ∀ {σ' C' : Term ts Kf}, J = .hasType (.nil σ') C' →
        HasType Γ' σ' .stateTy ∧ Conv (.finTraceTy σ' σ') C' := by
    intro Γ' J hd
    induction hd with
    | nil hσ _ =>
        intro σ' C' hJ
        injection hJ with ht hC
        injection ht with h1
        subst h1; subst hC
        exact ⟨hσ, .refl _⟩
    | conv _ _ hconv ih _ =>
        intro σ' C' hJ
        injection hJ with ht hC
        subst hC
        rcases ih (congrArg₂ Judgment.hasType ht rfl) with ⟨hσ, hc⟩
        exact ⟨hσ, .trans _ _ _ hc hconv⟩
    | _ => intro _ _ hJ; cases hJ
  exact aux h rfl

theorem inv_step {Γ : Ctx ts Kf} {σ₁ τ e π C : Term ts Kf}
    (h : HasType Γ (.step σ₁ τ e π) C) :
    ∃ σ₀ σ₂, HasType Γ σ₀ .stateTy ∧ HasType Γ σ₁ .stateTy ∧ HasType Γ σ₂ .stateTy ∧
      HasType Γ τ (.finTraceTy σ₀ σ₁) ∧ HasType Γ e .eventTy ∧
      HasType Γ π (.stepTy σ₁ e σ₂) ∧ Conv (.finTraceTy σ₀ σ₂) C := by
  have aux : ∀ {Γ' : Ctx ts Kf} {J : Judgment ts Kf}, Deriv Γ' J →
      ∀ {σ₁' τ' e' π' C' : Term ts Kf}, J = .hasType (.step σ₁' τ' e' π') C' →
        ∃ σ₀ σ₂, HasType Γ' σ₀ .stateTy ∧ HasType Γ' σ₁' .stateTy ∧ HasType Γ' σ₂ .stateTy ∧
          HasType Γ' τ' (.finTraceTy σ₀ σ₁') ∧ HasType Γ' e' .eventTy ∧
          HasType Γ' π' (.stepTy σ₁' e' σ₂) ∧ Conv (.finTraceTy σ₀ σ₂) C' := by
    intro Γ' J hd
    induction hd with
    | step h0 h1 h2 hτ he hπ _ _ _ _ _ _ =>
        intro σ₁' τ' e' π' C' hJ
        injection hJ with ht hC
        injection ht with r1 r2 r3 r4
        subst r1; subst r2; subst r3; subst r4; subst hC
        exact ⟨_, _, h0, h1, h2, hτ, he, hπ, .refl _⟩
    | conv _ _ hconv ih _ =>
        intro σ₁' τ' e' π' C' hJ
        injection hJ with ht hC
        subst hC
        rcases ih (congrArg₂ Judgment.hasType ht rfl) with ⟨σ₀, σ₂, h0, h1, h2, hτ, he, hπ, hc⟩
        exact ⟨σ₀, σ₂, h0, h1, h2, hτ, he, hπ, .trans _ _ _ hc hconv⟩
    | _ => intro _ _ _ _ _ hJ; cases hJ
  exact aux h rfl

theorem inv_idExt {Γ : Ctx ts Kf} {τ C : Term ts Kf} (h : HasType Γ (.idExt τ) C) :
    ∃ σ₀ σ₁, HasType Γ σ₀ .stateTy ∧ HasType Γ σ₁ .stateTy ∧
      HasType Γ τ (.finTraceTy σ₀ σ₁) ∧ Conv (.extTy τ τ) C := by
  have aux : ∀ {Γ' : Ctx ts Kf} {J : Judgment ts Kf}, Deriv Γ' J →
      ∀ {τ' C' : Term ts Kf}, J = .hasType (.idExt τ') C' →
        ∃ σ₀ σ₁, HasType Γ' σ₀ .stateTy ∧ HasType Γ' σ₁ .stateTy ∧
          HasType Γ' τ' (.finTraceTy σ₀ σ₁) ∧ Conv (.extTy τ' τ') C' := by
    intro Γ' J hd
    induction hd with
    | idExt h0 h1 hτ _ _ _ =>
        intro τ' C' hJ
        injection hJ with ht hC
        injection ht with r1
        subst r1; subst hC
        exact ⟨_, _, h0, h1, hτ, .refl _⟩
    | conv _ _ hconv ih _ =>
        intro τ' C' hJ
        injection hJ with ht hC
        subst hC
        rcases ih (congrArg₂ Judgment.hasType ht rfl) with ⟨σ₀, σ₁, h0, h1, hτ, hc⟩
        exact ⟨σ₀, σ₁, h0, h1, hτ, .trans _ _ _ hc hconv⟩
    | _ => intro _ _ hJ; cases hJ
  exact aux h rfl

theorem inv_compExt {Γ : Ctx ts Kf} {ε₁ ε₂ C : Term ts Kf}
    (h : HasType Γ (.compExt ε₁ ε₂) C) :
    ∃ σ₀ σ₁ σ₂ σ₃ τ₁ τ₂ τ₃,
      HasType Γ σ₀ .stateTy ∧ HasType Γ σ₁ .stateTy ∧
      HasType Γ σ₂ .stateTy ∧ HasType Γ σ₃ .stateTy ∧
      HasType Γ τ₁ (.finTraceTy σ₀ σ₁) ∧ HasType Γ τ₂ (.finTraceTy σ₀ σ₂) ∧
      HasType Γ τ₃ (.finTraceTy σ₀ σ₃) ∧
      HasType Γ ε₁ (.extTy τ₁ τ₂) ∧ HasType Γ ε₂ (.extTy τ₂ τ₃) ∧
      Conv (.extTy τ₁ τ₃) C := by
  have aux : ∀ {Γ' : Ctx ts Kf} {J : Judgment ts Kf}, Deriv Γ' J →
      ∀ {ε₁' ε₂' C' : Term ts Kf}, J = .hasType (.compExt ε₁' ε₂') C' →
        ∃ σ₀ σ₁ σ₂ σ₃ τ₁ τ₂ τ₃,
          HasType Γ' σ₀ .stateTy ∧ HasType Γ' σ₁ .stateTy ∧
          HasType Γ' σ₂ .stateTy ∧ HasType Γ' σ₃ .stateTy ∧
          HasType Γ' τ₁ (.finTraceTy σ₀ σ₁) ∧ HasType Γ' τ₂ (.finTraceTy σ₀ σ₂) ∧
          HasType Γ' τ₃ (.finTraceTy σ₀ σ₃) ∧
          HasType Γ' ε₁' (.extTy τ₁ τ₂) ∧ HasType Γ' ε₂' (.extTy τ₂ τ₃) ∧
          Conv (.extTy τ₁ τ₃) C' := by
    intro Γ' J hd
    induction hd with
    | compExt h0 h1 h2 h3 ht1 ht2 ht3 hε1 hε2 _ _ _ _ _ _ _ _ _ =>
        intro ε₁' ε₂' C' hJ
        injection hJ with ht hC
        injection ht with r1 r2
        subst r1; subst r2; subst hC
        exact ⟨_, _, _, _, _, _, _, h0, h1, h2, h3, ht1, ht2, ht3, hε1, hε2, .refl _⟩
    | conv _ _ hconv ih _ =>
        intro ε₁' ε₂' C' hJ
        injection hJ with ht hC
        subst hC
        rcases ih (congrArg₂ Judgment.hasType ht rfl) with
          ⟨σ₀, σ₁, σ₂, σ₃, τ₁, τ₂, τ₃, h0, h1, h2, h3, ht1, ht2, ht3, hε1, hε2, hc⟩
        exact ⟨σ₀, σ₁, σ₂, σ₃, τ₁, τ₂, τ₃, h0, h1, h2, h3, ht1, ht2, ht3, hε1, hε2,
          .trans _ _ _ hc hconv⟩
    | _ => intro _ _ _ hJ; cases hJ
  exact aux h rfl

/-! ### Regularity (Well-Sortedness of Derived Types) -/

theorem lookup_sorted {Γ : Ctx ts Kf} {n : ℕ} {A : Term ts Kf}
    (hΓ : CtxWf Γ) (hlu : Lookup Γ n A) :
    ∃ s : UniverseSort, HasType Γ A (.sort s) := by
  induction hlu with
  | zero =>
      cases hΓ with
      | ctxCons _ hA => exact ⟨_, weakening hA hA⟩
  | succ _ ih =>
      cases hΓ with
      | ctxCons hΓ' hB =>
          rcases ih hΓ' with ⟨s, hs⟩
          exact ⟨s, weakening hs hB⟩

private theorem hasType_app_motive {Γ : Ctx ts Kf} {σ₀ σ₁ P τ : Term ts Kf} {s : UniverseSort}
    (hP : HasType Γ P (Term.traceMotiveTy σ₀ s))
    (h1 : HasType Γ σ₁ .stateTy)
    (hτ : HasType Γ τ (.finTraceTy σ₀ σ₁)) :
    HasType Γ (.app (.app P σ₁) τ) (.sort s) := by
  have hP1 : HasType Γ (.app P σ₁) (.pi (.finTraceTy σ₀ σ₁) (.sort s)) := by
    have h := Deriv.app hP h1
    rwa [Term.subst0_traceMotiveTy_body] at h
  simpa only [Term.subst0_sort] using Deriv.app hP1 hτ

private theorem deriv_regularity {Γ : Ctx ts Kf} {J : Judgment ts Kf} (h : Deriv Γ J) :
    match J with
    | .wf => True
    | .hasType _ A => ∃ s : UniverseSort, HasType Γ A (.sort s) := by
  induction h with
  | ctxNil | ctxCons _ _ _ _ => trivial
  | var hΓ hlu _ => exact lookup_sorted hΓ hlu
  | sort hΓ _ _ | stateTy hΓ _ | eventTy hΓ _ | natTy hΓ _ | bot hΓ _ =>
      exact ⟨_, .sort hΓ (SortAxiom.next_holds _)⟩
  | stepTy h0 _ _ _ _ _ | finTraceTy h0 _ _ _ | extTy h0 _ _ _ _ _ _ _ _ _
  | knowTy h0 _ _ _ _ _ | pi h0 _ _ _ _ =>
      exact ⟨_, .sort h0.ctxWf (SortAxiom.next_holds _)⟩
  | lam hA hB hr _ _ _ _ => exact ⟨_, .pi hA hB hr⟩
  | app _ ha ihf _ =>
      rcases ihf with ⟨_, hpi⟩
      rcases inv_pi hpi with ⟨_, s₂, _, _, hB, _, _⟩
      exact ⟨s₂, substitution hB ha⟩
  | stateConst _ hΓ _ => exact ⟨_, .stateTy hΓ⟩
  | eventConst _ hΓ _ => exact ⟨_, .eventTy hΓ⟩
  | @stepConst _ σ₁ σ₂ e _ hΓ _ =>
      exact ⟨_, .stepTy (.stateConst σ₁ hΓ) (.eventConst e hΓ) (.stateConst σ₂ hΓ)⟩
  | zero hΓ _ => exact ⟨_, .natTy hΓ⟩
  | succ hn _ => exact ⟨_, .natTy hn.ctxWf⟩
  | nil hσ _ => exact ⟨_, .finTraceTy hσ hσ⟩
  | step h0 _ h2 _ _ _ _ _ _ _ _ _ => exact ⟨_, .finTraceTy h0 h2⟩
  | @traceElim _ _ _ _ _ _ _ s _ h1 hP _ _ hτ _ _ _ _ _ _ =>
      exact ⟨s, hasType_app_motive hP h1 hτ⟩
  | idExt h0 h1 hτ _ _ _ => exact ⟨_, .extTy h0 h1 h1 hτ hτ⟩
  | stepExt h0 h1 h2 hτ he hπ _ _ _ _ _ _ =>
      exact ⟨_, .extTy h0 h1 h2 hτ (.step h0 h1 h2 hτ he hπ)⟩
  | compExt h0 h1 _ h3 ht1 _ ht3 _ _ _ _ _ _ _ _ _ _ _ =>
      exact ⟨_, .extTy h0 h1 h3 ht1 ht3⟩
  | @knowConst _ τ _ hΓ _ =>
      exact ⟨_, .knowTy (.stateConst τ.start hΓ) (.stateConst τ.finish hΓ)
        (hasType_quoteTrace hΓ τ.trace)⟩
  | restrict h0 h1 _ ht1 _ _ _ _ _ _ _ _ _ _ => exact ⟨_, .knowTy h0 h1 ht1⟩
  | conv _ hB _ _ _ => exact ⟨_, hB⟩

/-- **Regularity**: every derivable judgment `Γ ⊢ t : A` has a well-sorted type `Γ ⊢ A : U`. -/
theorem regularity {Γ : Ctx ts Kf} {t A : Term ts Kf} (h : HasType Γ t A) :
    ∃ s : UniverseSort, HasType Γ A (.sort s) :=
  deriv_regularity h

/-! ### Helper Lemmas for `trace-elim` Well-Sortedness and 6-Fold Application -/

private theorem weakening_liftN {Γ : Ctx ts Kf} {t A B : Term ts Kf} {s : UniverseSort} {k : ℕ}
    (ht : HasType Γ (Term.liftN k t) (Term.liftN k A)) (hB : HasType Γ B (.sort s)) :
    HasType (B :: Γ) (Term.liftN (k + 1) t) (Term.liftN (k + 1) A) := by
  have h := weakening ht hB
  rwa [Term.wk_liftN, Term.wk_liftN] at h

private theorem hasType_traceMotiveTy {Γ : Ctx ts Kf} {σ₀ : Term ts Kf}
    (hσ₀ : HasType Γ σ₀ .stateTy) (s : UniverseSort) :
    HasType Γ (Term.traceMotiveTy σ₀ s) (.sort s.next) := by
  have hΓ := hσ₀.ctxWf
  have hΓ1 : CtxWf (.stateTy :: Γ) := .ctxCons hΓ (.stateTy hΓ)
  have hσ₀1 : HasType (.stateTy :: Γ) (Term.liftN 1 σ₀) .stateTy :=
    weakening hσ₀ (.stateTy hΓ)
  have hft : HasType (.stateTy :: Γ) (.finTraceTy (Term.liftN 1 σ₀) (.var 0)) (.sort (.uc 0)) :=
    .finTraceTy hσ₀1 (.var hΓ1 .zero)
  have hΓ2 : CtxWf (.finTraceTy (Term.liftN 1 σ₀) (.var 0) :: .stateTy :: Γ) :=
    .ctxCons hΓ1 hft
  have hs : HasType (.finTraceTy (Term.liftN 1 σ₀) (.var 0) :: .stateTy :: Γ)
      (.sort s) (.sort s.next) := .sort hΓ2 (SortAxiom.next_holds s)
  exact .pi (.stateTy hΓ) (.pi hft hs (PiRule.uc0_left s.next)) (PiRule.uc0_left s.next)

private theorem hasType_traceStepCaseTy {Γ : Ctx ts Kf} {σ₀ P : Term ts Kf} {s : UniverseSort}
    (hσ₀ : HasType Γ σ₀ .stateTy) (hP : HasType Γ P (Term.traceMotiveTy σ₀ s)) :
    HasType Γ (Term.traceStepCaseTy σ₀ P) (.sort s) := by
  have hΓ := hσ₀.ctxWf
  have hSt0 : HasType Γ .stateTy (.sort (.uc 0)) := .stateTy hΓ
  let Γ1 : Ctx ts Kf := .stateTy :: Γ
  have hΓ1 : CtxWf Γ1 := .ctxCons hΓ hSt0
  have hSt1 : HasType Γ1 .stateTy (.sort (.uc 0)) := .stateTy hΓ1
  have hσ₀1 : HasType Γ1 (Term.liftN 1 σ₀) .stateTy := weakening hσ₀ hSt0
  have hP1 : HasType Γ1 (Term.liftN 1 P) (Term.liftN 1 (Term.traceMotiveTy σ₀ s)) :=
    weakening hP hSt0
  let Γ2 : Ctx ts Kf := .stateTy :: Γ1
  have hΓ2 : CtxWf Γ2 := .ctxCons hΓ1 hSt1
  have hσ₀2 : HasType Γ2 (Term.liftN 2 σ₀) .stateTy :=
    weakening_liftN (A := .stateTy) hσ₀1 hSt1
  have hP2 : HasType Γ2 (Term.liftN 2 P) (Term.liftN 2 (Term.traceMotiveTy σ₀ s)) :=
    weakening_liftN hP1 hSt1
  have hft2 : HasType Γ2 (.finTraceTy (Term.liftN 2 σ₀) (.var 1)) (.sort (.uc 0)) :=
    .finTraceTy hσ₀2 (.var hΓ2 (.succ .zero))
  let Γ3 : Ctx ts Kf := .finTraceTy (Term.liftN 2 σ₀) (.var 1) :: Γ2
  have hΓ3 : CtxWf Γ3 := .ctxCons hΓ2 hft2
  have hEv3 : HasType Γ3 .eventTy (.sort (.uc 0)) := .eventTy hΓ3
  have hσ₀3 : HasType Γ3 (Term.liftN 3 σ₀) .stateTy :=
    weakening_liftN (A := .stateTy) hσ₀2 hft2
  have hP3 : HasType Γ3 (Term.liftN 3 P) (Term.liftN 3 (Term.traceMotiveTy σ₀ s)) :=
    weakening_liftN hP2 hft2
  let Γ4 : Ctx ts Kf := .eventTy :: Γ3
  have hΓ4 : CtxWf Γ4 := .ctxCons hΓ3 hEv3
  have hσ₀4 : HasType Γ4 (Term.liftN 4 σ₀) .stateTy :=
    weakening_liftN (A := .stateTy) hσ₀3 hEv3
  have hP4 : HasType Γ4 (Term.liftN 4 P) (Term.liftN 4 (Term.traceMotiveTy σ₀ s)) :=
    weakening_liftN hP3 hEv3
  have hStep4 : HasType Γ4 (.stepTy (.var 3) (.var 0) (.var 2)) (.sort (.uc 0)) :=
    .stepTy (.var hΓ4 (.succ (.succ (.succ .zero))))
      (.var hΓ4 .zero) (.var hΓ4 (.succ (.succ .zero)))
  let Γ5 : Ctx ts Kf := .stepTy (.var 3) (.var 0) (.var 2) :: Γ4
  have hΓ5 : CtxWf Γ5 := .ctxCons hΓ4 hStep4
  have hσ₀5 : HasType Γ5 (Term.liftN 5 σ₀) .stateTy :=
    weakening_liftN (A := .stateTy) hσ₀4 hStep4
  have hP5 : HasType Γ5 (Term.liftN 5 P) (Term.traceMotiveTy (Term.liftN 5 σ₀) s) := by
    have h : HasType Γ5 (Term.liftN 5 P) (Term.liftN 5 (Term.traceMotiveTy σ₀ s)) :=
      weakening_liftN hP4 hStep4
    rwa [Term.liftN_traceMotiveTy] at h
  have hτ5 : HasType Γ5 (.var 2) (.finTraceTy (Term.liftN 5 σ₀) (.var 4)) := by
    have hlu : Lookup Γ5 2
        (Term.wk (Term.wk (Term.wk (.finTraceTy (Term.liftN 2 σ₀) (.var 1))))) :=
      .succ (.succ .zero)
    have heq : Term.wk (Term.wk (Term.wk (.finTraceTy (Term.liftN 2 σ₀) (.var 1)))) =
        .finTraceTy (Term.liftN 5 σ₀) (.var 4) := by
      simp only [Term.wk_finTraceTy, Term.wk_liftN, Term.wk_var]
    rw [heq] at hlu
    exact .var hΓ5 hlu
  have hihTy : HasType Γ5 (.app (.app (Term.liftN 5 P) (.var 4)) (.var 2)) (.sort s) :=
    hasType_app_motive hP5 (.var hΓ5 (.succ (.succ (.succ (.succ .zero))))) hτ5
  let Γ6 : Ctx ts Kf := .app (.app (Term.liftN 5 P) (.var 4)) (.var 2) :: Γ5
  have hΓ6 : CtxWf Γ6 := .ctxCons hΓ5 hihTy
  have hσ₀6 : HasType Γ6 (Term.liftN 6 σ₀) .stateTy :=
    weakening_liftN (A := .stateTy) hσ₀5 hihTy
  have hP6 : HasType Γ6 (Term.liftN 6 P) (Term.traceMotiveTy (Term.liftN 6 σ₀) s) := by
    have h : HasType Γ6 (Term.liftN 6 P) (Term.liftN 6 (Term.traceMotiveTy σ₀ s)) :=
      weakening_liftN (weakening_liftN hP4 hStep4) hihTy
    rwa [Term.liftN_traceMotiveTy] at h
  have hτ6 : HasType Γ6 (.var 3) (.finTraceTy (Term.liftN 6 σ₀) (.var 5)) := by
    have h := weakening hτ5 hihTy
    have heq : Term.wk (.finTraceTy (Term.liftN 5 σ₀) (.var 4)) =
        .finTraceTy (Term.liftN 6 σ₀) (.var 5) := by
      simp only [Term.wk_finTraceTy, Term.wk_liftN, Term.wk_var]
    rwa [heq] at h
  have hπ6 : HasType Γ6 (.var 1) (.stepTy (.var 5) (.var 2) (.var 4)) :=
    .var hΓ6 (.succ .zero)
  have hstep6 : HasType Γ6 (.step (.var 5) (.var 3) (.var 2) (.var 1))
      (.finTraceTy (Term.liftN 6 σ₀) (.var 4)) :=
    .step hσ₀6 (.var hΓ6 (.succ (.succ (.succ (.succ (.succ .zero))))))
      (.var hΓ6 (.succ (.succ (.succ (.succ .zero))))) hτ6
      (.var hΓ6 (.succ (.succ .zero))) hπ6
  have hbody6 : HasType Γ6
      (.app (.app (Term.liftN 6 P) (.var 4)) (.step (.var 5) (.var 3) (.var 2) (.var 1)))
      (.sort s) :=
    hasType_app_motive hP6 (.var hΓ6 (.succ (.succ (.succ (.succ .zero))))) hstep6
  exact .pi hSt0 (.pi hSt1 (.pi hft2 (.pi hEv3 (.pi hStep4
    (.pi hihTy hbody6 (PiRule.same s))
    (PiRule.uc0_left s)) (PiRule.uc0_left s)) (PiRule.uc0_left s))
    (PiRule.uc0_left s)) (PiRule.uc0_left s)

private theorem hasType_app6_traceStepCase {Γ : Ctx ts Kf}
    {σ₀ P sc σm σ₂ τ' e π ih : Term ts Kf}
    (hsc : HasType Γ sc (Term.traceStepCaseTy σ₀ P))
    (hσm : HasType Γ σm .stateTy)
    (hσ₂ : HasType Γ σ₂ .stateTy)
    (hτ' : HasType Γ τ' (.finTraceTy σ₀ σm))
    (he : HasType Γ e .eventTy)
    (hπ : HasType Γ π (.stepTy σm e σ₂))
    (hih : HasType Γ ih (.app (.app P σm) τ')) :
    HasType Γ (Term.app6 sc σm σ₂ τ' e π ih) (.app (.app P σ₂) (.step σm τ' e π)) := by
  have hstep1 : HasType Γ (.app sc σm)
      (.pi .stateTy
        (.pi (.finTraceTy (Term.liftN 1 σ₀) (Term.liftN 1 σm))
          (.pi .eventTy
            (.pi (.stepTy (Term.liftN 3 σm) (.var 0) (.var 2))
              (.pi (.app (.app (Term.liftN 4 P) (Term.liftN 4 σm)) (.var 2))
                (.app (.app (Term.liftN 5 P) (.var 4))
                  (.step (Term.liftN 5 σm) (.var 3) (.var 2) (.var 1)))))))) := by
    have h := Deriv.app hsc hσm
    rwa [Term.subst0_traceStepCaseTy_body] at h
  have hstep2 : HasType Γ (.app (.app sc σm) σ₂)
      (.pi (.finTraceTy σ₀ σm)
        (.pi .eventTy
          (.pi (.stepTy (Term.liftN 2 σm) (.var 0) (Term.liftN 2 σ₂))
            (.pi (.app (.app (Term.liftN 3 P) (Term.liftN 3 σm)) (.var 2))
              (.app (.app (Term.liftN 4 P) (Term.liftN 4 σ₂))
                (.step (Term.liftN 4 σm) (.var 3) (.var 2) (.var 1))))))) := by
    have h := Deriv.app hstep1 hσ₂
    rwa [Term.subst0_stepCase1_body] at h
  have hstep3 : HasType Γ (.app (.app (.app sc σm) σ₂) τ')
      (.pi .eventTy
        (.pi (.stepTy (Term.liftN 1 σm) (.var 0) (Term.liftN 1 σ₂))
          (.pi (.app (.app (Term.liftN 2 P) (Term.liftN 2 σm)) (Term.liftN 2 τ'))
            (.app (.app (Term.liftN 3 P) (Term.liftN 3 σ₂))
              (.step (Term.liftN 3 σm) (Term.liftN 3 τ') (.var 2) (.var 1)))))) := by
    have h := Deriv.app hstep2 hτ'
    rwa [Term.subst0_stepCase2_body] at h
  have hstep4 : HasType Γ (.app (.app (.app (.app sc σm) σ₂) τ') e)
      (.pi (.stepTy σm e σ₂)
        (.pi (.app (.app (Term.liftN 1 P) (Term.liftN 1 σm)) (Term.liftN 1 τ'))
          (.app (.app (Term.liftN 2 P) (Term.liftN 2 σ₂))
            (.step (Term.liftN 2 σm) (Term.liftN 2 τ') (Term.liftN 2 e) (.var 1))))) := by
    have h := Deriv.app hstep3 he
    rwa [Term.subst0_stepCase3_body] at h
  have hstep5 : HasType Γ (.app (.app (.app (.app (.app sc σm) σ₂) τ') e) π)
      (.pi (.app (.app P σm) τ')
        (.app (.app (Term.liftN 1 P) (Term.liftN 1 σ₂))
          (.step (Term.liftN 1 σm) (Term.liftN 1 τ') (Term.liftN 1 e) (Term.liftN 1 π)))) := by
    have h := Deriv.app hstep4 hπ
    rwa [Term.subst0_stepCase4_body] at h
  have hstep6 := Deriv.app hstep5 hih
  rwa [Term.subst0_stepCase5_body] at hstep6

/-! ### Subject Reduction (Theorem 7.5) -/

private theorem deriv_subject_reduction {Γ : Ctx ts Kf} {J : Judgment ts Kf} (h : Deriv Γ J) :
    match J with
    | .wf => True
    | .hasType t A => ∀ {t' : Term ts Kf}, Red t t' → HasType Γ t' A := by
  induction h with
  | ctxNil | ctxCons _ _ _ _ => trivial
  | var _ _ _ | sort _ _ _ | stateTy _ _ | eventTy _ _ | natTy _ _ | bot _ _
  | stateConst _ _ _ | eventConst _ _ _ | stepConst _ _ _ | zero _ _ | knowConst _ _ _ =>
      intro _ hred; cases hred
  | stepTy h1 h2 h3 ih1 ih2 ih3 =>
      intro _ hred
      cases hred with
      | stepTy₁ hr => exact .stepTy (ih1 hr) h2 h3
      | stepTy₂ hr => exact .stepTy h1 (ih2 hr) h3
      | stepTy₃ hr => exact .stepTy h1 h2 (ih3 hr)
  | finTraceTy h1 h2 ih1 ih2 =>
      intro _ hred
      cases hred with
      | finTraceTy₁ hr => exact .finTraceTy (ih1 hr) h2
      | finTraceTy₂ hr => exact .finTraceTy h1 (ih2 hr)
  | extTy h0 h1 h2 ht1 ht2 _ _ _ iht1 iht2 =>
      intro _ hred
      cases hred with
      | extTy₁ hr => exact .extTy h0 h1 h2 (iht1 hr) ht2
      | extTy₂ hr => exact .extTy h0 h1 h2 ht1 (iht2 hr)
  | knowTy h0 h1 hτ _ _ ihτ =>
      intro _ hred
      cases hred with
      | knowTy hr => exact .knowTy h0 h1 (ihτ hr)
  | pi hA hB hr ihA ihB =>
      intro _ hred
      cases hred with
      | pi₁ hredA =>
          have hA' := ihA hredA
          exact .pi hA' (hasType_ctx_conv hB hA hA' (red_to_conv hredA)) hr
      | pi₂ hredB => exact .pi hA (ihB hredB) hr
  | lam hA hB hr hb ihA _ ihb =>
      intro _ hred
      cases hred with
      | lam₁ hredA =>
          have hA' := ihA hredA
          have hB' := hasType_ctx_conv hB hA hA' (red_to_conv hredA)
          have hb' := hasType_ctx_conv hb hA hA' (red_to_conv hredA)
          exact .conv (.lam hA' hB' hr hb') (.pi hA hB hr)
            (conv_pi (.symm _ _ (red_to_conv hredA)) (.refl _))
      | lam₂ hredb => exact .lam hA hB hr (ihb hredb)
  | @app _ _ a _ _ hf ha ihf iha =>
      intro _ hred
      cases hred with
      | beta A' b _ =>
          rcases inv_lam hf with ⟨B', _, _, _, hA', _, _, hb', hpiConv⟩
          rcases pi_conv_inj hpiConv with ⟨hAconv, hBconv⟩
          have ha' : HasType _ a A' := .conv ha hA' (.symm _ _ hAconv)
          have hsub : HasType _ (Term.subst0 b a) (Term.subst0 B' a) := substitution hb' ha'
          rcases regularity (Deriv.app hf ha) with ⟨_, hRes⟩
          exact .conv hsub hRes (conv_subst0 hBconv (.refl _))
      | app₁ hrf => exact .app (ihf hrf) ha
      | app₂ hra =>
          have ha' := iha hra
          rcases regularity (Deriv.app hf ha) with ⟨_, hRes⟩
          exact .conv (.app hf ha') hRes (conv_subst0 (.refl _) (.symm _ _ (red_to_conv hra)))
  | succ _ ihn =>
      intro _ hred
      cases hred with
      | succ hr => exact .succ (ihn hr)
  | nil hσ ihσ =>
      intro _ hred
      cases hred with
      | nil hr =>
          have hσ' := ihσ hr
          exact .conv (.nil hσ') (.finTraceTy hσ hσ)
            (conv_finTraceTy (.symm _ _ (red_to_conv hr)) (.symm _ _ (red_to_conv hr)))
  | step h0 h1 h2 hτ he hπ _ ih1 _ ihτ ihe ihπ =>
      intro _ hred
      cases hred with
      | step₁ hr =>
          have h1' := ih1 hr
          have hτ' : HasType _ _ (.finTraceTy _ _) :=
            .conv hτ (.finTraceTy h0 h1') (conv_finTraceTy (.refl _) (red_to_conv hr))
          have hπ' : HasType _ _ (.stepTy _ _ _) :=
            .conv hπ (.stepTy h1' he h2) (conv_stepTy (red_to_conv hr) (.refl _) (.refl _))
          exact .step h0 h1' h2 hτ' he hπ'
      | step₂ hr => exact .step h0 h1 h2 (ihτ hr) he hπ
      | step₃ hr =>
          have he' := ihe hr
          have hπ' := Deriv.conv hπ (.stepTy h1 he' h2)
            (conv_stepTy (.refl _) (red_to_conv hr) (.refl _))
          exact .step h0 h1 h2 hτ he' hπ'
      | step₄ hr => exact .step h0 h1 h2 hτ he (ihπ hr)
  | @traceElim _ σ₀ σ₁ P _ _ _ s h0 h1 hP hbase hsc hτ ih0 ih1 ihP ihbase ihsc ihτ =>
      intro _ hred
      cases hred with
      | traceElim_nil _ _ _ _ _ σ =>
          rcases inv_nil hτ with ⟨_, hftConv⟩
          rcases finTraceTy_conv_inj hftConv with ⟨hσ0, hσ1⟩
          have hRes := hasType_app_motive hP h1 hτ
          have hconv : Conv (.app (.app P σ₀) (.nil σ₀)) (.app (.app P σ₁) (.nil σ)) :=
            conv_app (conv_app (.refl _) (Relation.EqvGen.trans _ _ _ (.symm _ _ hσ0) hσ1))
              (conv_nil (.symm _ _ hσ0))
          exact .conv hbase hRes hconv
      | traceElim_step _ _ _ _ _ σm τ' e π =>
          rcases inv_step hτ with ⟨_, _, _, hσm, _, hτ', he, hπ, hftConv⟩
          rcases finTraceTy_conv_inj hftConv with ⟨h0conv, h2conv⟩
          have hτ'' : HasType _ τ' (.finTraceTy _ σm) :=
            .conv hτ' (.finTraceTy h0 hσm) (conv_finTraceTy h0conv (.refl _))
          have hπ'' : HasType _ π (.stepTy σm e _) :=
            .conv hπ (.stepTy hσm he h1) (conv_stepTy (.refl _) (.refl _) h2conv)
          have hih := Deriv.traceElim h0 hσm hP hbase hsc hτ''
          exact hasType_app6_traceStepCase hsc hσm h1 hτ'' he hπ'' hih
      | traceElim₁ hr =>
          have h0' := ih0 hr
          have hP' : HasType _ _ (Term.traceMotiveTy _ s) :=
            .conv hP (hasType_traceMotiveTy h0' s) (conv_traceMotiveTy (red_to_conv hr) s)
          have hbase' : HasType _ _ (.app (.app _ _) (.nil _)) :=
            .conv hbase (hasType_app_motive hP' h0' (.nil h0'))
              (conv_app (conv_app (.refl _) (red_to_conv hr)) (conv_nil (red_to_conv hr)))
          have hsc' : HasType _ _ (Term.traceStepCaseTy _ _) :=
            .conv hsc (hasType_traceStepCaseTy h0' hP')
              (conv_traceStepCaseTy (red_to_conv hr) (.refl _))
          have hτ' : HasType _ _ (.finTraceTy _ _) :=
            .conv hτ (.finTraceTy h0' h1) (conv_finTraceTy (red_to_conv hr) (.refl _))
          exact .traceElim h0' h1 hP' hbase' hsc' hτ'
      | traceElim₂ hr =>
          have hP' := ihP hr
          have hbase' : HasType _ _ (.app (.app _ _) (.nil _)) :=
            .conv hbase (hasType_app_motive hP' h0 (.nil h0))
              (conv_app (conv_app (red_to_conv hr) (.refl _)) (.refl _))
          have hsc' : HasType _ _ (Term.traceStepCaseTy _ _) :=
            .conv hsc (hasType_traceStepCaseTy h0 hP')
              (conv_traceStepCaseTy (.refl _) (red_to_conv hr))
          exact .conv (.traceElim h0 h1 hP' hbase' hsc' hτ)
            (hasType_app_motive hP h1 hτ)
            (conv_app (conv_app (.symm _ _ (red_to_conv hr)) (.refl _)) (.refl _))
      | traceElim₃ hr => exact .traceElim h0 h1 hP (ihbase hr) hsc hτ
      | traceElim₄ hr => exact .traceElim h0 h1 hP hbase (ihsc hr) hτ
      | traceElim₅ hr =>
          have h1' := ih1 hr
          have hτ' : HasType _ _ (.finTraceTy _ _) :=
            .conv hτ (.finTraceTy h0 h1') (conv_finTraceTy (.refl _) (red_to_conv hr))
          exact .conv (.traceElim h0 h1' hP hbase hsc hτ')
            (hasType_app_motive hP h1 hτ)
            (conv_app (conv_app (.refl _) (.symm _ _ (red_to_conv hr))) (.refl _))
      | traceElim₆ hr =>
          have hτ' := ihτ hr
          exact .conv (.traceElim h0 h1 hP hbase hsc hτ')
            (hasType_app_motive hP h1 hτ)
            (conv_app (.refl _) (.symm _ _ (red_to_conv hr)))
  | idExt h0 h1 hτ _ _ ihτ =>
      intro _ hred
      cases hred with
      | idExt hr =>
          have hτ' := ihτ hr
          exact .conv (.idExt h0 h1 hτ') (.extTy h0 h1 h1 hτ hτ)
            (conv_extTy (.symm _ _ (red_to_conv hr)) (.symm _ _ (red_to_conv hr)))
  | stepExt h0 h1 h2 hτ he hπ _ ih1 _ ihτ ihe ihπ =>
      intro _ hred
      cases hred with
      | stepExt₁ hr =>
          have h1' := ih1 hr
          have hτ' := Deriv.conv hτ (.finTraceTy h0 h1')
            (conv_finTraceTy (.refl _) (red_to_conv hr))
          have hπ' := Deriv.conv hπ (.stepTy h1' he h2)
            (conv_stepTy (red_to_conv hr) (.refl _) (.refl _))
          exact .conv (.stepExt h0 h1' h2 hτ' he hπ')
            (.extTy h0 h1 h2 hτ (.step h0 h1 h2 hτ he hπ))
            (conv_extTy (.refl _)
              (conv_step (.symm _ _ (red_to_conv hr)) (.refl _) (.refl _) (.refl _)))
      | stepExt₂ hr =>
          have hτ' := ihτ hr
          exact .conv (.stepExt h0 h1 h2 hτ' he hπ)
            (.extTy h0 h1 h2 hτ (.step h0 h1 h2 hτ he hπ))
            (conv_extTy (.symm _ _ (red_to_conv hr))
              (conv_step (.refl _) (.symm _ _ (red_to_conv hr)) (.refl _) (.refl _)))
      | stepExt₃ hr =>
          have he' := ihe hr
          have hπ' := Deriv.conv hπ (.stepTy h1 he' h2)
            (conv_stepTy (.refl _) (red_to_conv hr) (.refl _))
          exact .conv (.stepExt h0 h1 h2 hτ he' hπ')
            (.extTy h0 h1 h2 hτ (.step h0 h1 h2 hτ he hπ))
            (conv_extTy (.refl _)
              (conv_step (.refl _) (.refl _) (.symm _ _ (red_to_conv hr)) (.refl _)))
      | stepExt₄ hr =>
          have hπ' := ihπ hr
          exact .conv (.stepExt h0 h1 h2 hτ he hπ')
            (.extTy h0 h1 h2 hτ (.step h0 h1 h2 hτ he hπ))
            (conv_extTy (.refl _)
              (conv_step (.refl _) (.refl _) (.refl _) (.symm _ _ (red_to_conv hr))))
  | compExt h0 h1 h2 h3 ht1 ht2 ht3 hε1 hε2 _ _ _ _ _ _ _ ih1 ih2 =>
      intro _ hred
      cases hred with
      | compExt₁ hr => exact .compExt h0 h1 h2 h3 ht1 ht2 ht3 (ih1 hr) hε2
      | compExt₂ hr => exact .compExt h0 h1 h2 h3 ht1 ht2 ht3 hε1 (ih2 hr)
  | @restrict _ _ _ _ _ _ _ k h0 h1 h2 ht1 ht2 hε hk _ _ _ _ _ ihε ihk =>
      intro _ hred
      cases hred with
      | restrict_id τ _ =>
          rcases inv_idExt hε with ⟨_, _, _, _, _, hextConv⟩
          rcases extTy_conv_inj hextConv with ⟨hτ1, hτ2⟩
          exact .conv hk (.knowTy h0 h1 ht1)
            (conv_knowTy (Relation.EqvGen.trans _ _ _ (.symm _ _ hτ2) hτ1))
      | restrict_comp ε₁ ε₂ _ =>
          rcases inv_compExt hε with ⟨_, _, _, _, τ₁', τ₂', τ₃',
            h0', h1', h2', h3', ht1', ht2', ht3', hε1, hε2, hextConv⟩
          rcases extTy_conv_inj hextConv with ⟨hτ1, hτ3⟩
          have hk' : HasType _ k (.knowTy τ₃') :=
            .conv hk (.knowTy h0' h3' ht3') (conv_knowTy (.symm _ _ hτ3))
          have hres2 : HasType _ (.restrict ε₂ k) (.knowTy τ₂') :=
            .restrict h0' h2' h3' ht2' ht3' hε2 hk'
          have hres1 : HasType _ (.restrict ε₁ (.restrict ε₂ k)) (.knowTy τ₁') :=
            .restrict h0' h1' h2' ht1' ht2' hε1 hres2
          exact .conv hres1 (.knowTy h0 h1 ht1) (conv_knowTy hτ1)
      | restrict₁ hr => exact .restrict h0 h1 h2 ht1 ht2 (ihε hr) hk
      | restrict₂ hr => exact .restrict h0 h1 h2 ht1 ht2 hε (ihk hr)
  | conv _ hB hconv iht _ =>
      intro _ hred
      exact .conv (iht hred) hB hconv

/-- **Theorem 7.5 (Subject Reduction)** (`main.tex` lines 702–708, `thm:subject-reduction`):
if `Γ ⊢ t : A` and `t → t'`, then `Γ ⊢ t' : A`. -/
theorem subject_reduction {Γ : Ctx ts Kf} {t t' A : Term ts Kf}
    (ht : HasType Γ t A) (hred : Red t t') : HasType Γ t' A :=
  deriv_subject_reduction ht hred

/-- Multi-step subject reduction: if `Γ ⊢ t : A` and `t ↠ t'`, then `Γ ⊢ t' : A`. -/
theorem subject_reduction_multi {Γ : Ctx ts Kf} {t t' A : Term ts Kf}
    (ht : HasType Γ t A) (hred : MultiRed t t') : HasType Γ t' A := by
  induction hred with
  | refl => exact ht
  | tail _ hstep ih => exact subject_reduction ih hstep

end Typing

end Papers.arxiv_2604_22530
