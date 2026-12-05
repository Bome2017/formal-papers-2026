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

public import Cslib.Foundations.Relation.Confluence
public import Papers.arxiv_2604_22530.Syntax

/-!
# Operational Reduction, Takahashi Confluence, and Definitional Conversion

Formalizes the computational reduction and definitional equality layer of Chen Peng,
*DEKL 2.0: Trace-Indexed Knowledge Evolution in Dependent Type Theory* (`arXiv:2604.22530`),
Sections 3.4, 4, 7.5, and Appendix A.

## Main definitions

- `Red`: one-step operational reduction covering `Pi-Beta`, `trace-elim` computation on
  `nil` and `step`, and `restrict` functoriality (`idExt` and `compExt`), plus structural
  congruences.
- `MultiRed`: reflexive-transitive closure of `Red`.
- `Conv`: definitional conversion (`Relation.EqvGen Red`).
- `ParRed` and `dev`: Takahashi parallel reduction and complete development.

## Main results

- `parRed_dev`: Takahashi triangle property (`ParRed t u → ParRed u (dev t)`).
- `red_churchRosser` and `conv_iff_joinable`: confluence / Church–Rosser theorem for `Red`
  (bridged with `Cslib.Foundations.Relation.Confluence`).
- Constructor injectivity and disjointness modulo `Conv`: `sort_conv_inj`, `pi_conv_inj`,
  `stepTy_conv_inj`, `finTraceTy_conv_inj`, `extTy_conv_inj`, `knowTy_conv_inj`,
  `stateConst_conv_inj`, `eventConst_conv_inj`, `stepConst_conv_inj`, `quoteNat_conv_inj`,
  `quoteTrace_conv_inj`, `idExt_conv_inj`, `stepExt_conv_inj`, `compExt_conv_inj`, and
  `knowConst_conv_inj`.
- Renaming and substitution preservation for `Red`, `MultiRed`, and `Conv`.
-/

public section

namespace Papers.arxiv_2604_22530

open Opposite

universe u

section Reduction

variable {ts : TransitionSystem.{u}} {Kf : KnowledgePresheaf.{u, u} ts}

/-- One-step operational reduction `t → t'` for DEKL 2.0 (`main.tex` Appendix A.2–A.4):
beta-reduction, `trace-elim` iota-reduction on `nil`/`step`, and `restrict` functoriality
contractions, closed under all syntactic contexts. -/
inductive Red : Term ts Kf → Term ts Kf → Prop
  | beta (A b a : Term ts Kf) :
      Red (.app (.lam A b) a) (Term.subst0 b a)
  | traceElim_nil (σ₀ P base sc σ₁ σ : Term ts Kf) :
      Red (.traceElim σ₀ P base sc σ₁ (.nil σ)) base
  | traceElim_step (σ₀ P base sc σ₂ σ₁ τ e π : Term ts Kf) :
      Red (.traceElim σ₀ P base sc σ₂ (.step σ₁ τ e π))
        (Term.app6 sc σ₁ σ₂ τ e π (.traceElim σ₀ P base sc σ₁ τ))
  | restrict_id (τ k : Term ts Kf) :
      Red (.restrict (.idExt τ) k) k
  | restrict_comp (ε₁ ε₂ k : Term ts Kf) :
      Red (.restrict (.compExt ε₁ ε₂) k) (.restrict ε₁ (.restrict ε₂ k))
  | stepTy₁ {σ₁ σ₁' e σ₂} : Red σ₁ σ₁' → Red (.stepTy σ₁ e σ₂) (.stepTy σ₁' e σ₂)
  | stepTy₂ {σ₁ e e' σ₂} : Red e e' → Red (.stepTy σ₁ e σ₂) (.stepTy σ₁ e' σ₂)
  | stepTy₃ {σ₁ e σ₂ σ₂'} : Red σ₂ σ₂' → Red (.stepTy σ₁ e σ₂) (.stepTy σ₁ e σ₂')
  | finTraceTy₁ {σ₀ σ₀' σ₁} : Red σ₀ σ₀' → Red (.finTraceTy σ₀ σ₁) (.finTraceTy σ₀' σ₁)
  | finTraceTy₂ {σ₀ σ₁ σ₁'} : Red σ₁ σ₁' → Red (.finTraceTy σ₀ σ₁) (.finTraceTy σ₀ σ₁')
  | extTy₁ {τ₁ τ₁' τ₂} : Red τ₁ τ₁' → Red (.extTy τ₁ τ₂) (.extTy τ₁' τ₂)
  | extTy₂ {τ₁ τ₂ τ₂'} : Red τ₂ τ₂' → Red (.extTy τ₁ τ₂) (.extTy τ₁ τ₂')
  | knowTy {τ τ'} : Red τ τ' → Red (.knowTy τ) (.knowTy τ')
  | pi₁ {A A' B} : Red A A' → Red (.pi A B) (.pi A' B)
  | pi₂ {A B B'} : Red B B' → Red (.pi A B) (.pi A B')
  | lam₁ {A A' b} : Red A A' → Red (.lam A b) (.lam A' b)
  | lam₂ {A b b'} : Red b b' → Red (.lam A b) (.lam A b')
  | app₁ {f f' a} : Red f f' → Red (.app f a) (.app f' a)
  | app₂ {f a a'} : Red a a' → Red (.app f a) (.app f a')
  | succ {n n'} : Red n n' → Red (.succ n) (.succ n')
  | nil {σ σ'} : Red σ σ' → Red (.nil σ) (.nil σ')
  | step₁ {σ₁ σ₁' τ e π} : Red σ₁ σ₁' → Red (.step σ₁ τ e π) (.step σ₁' τ e π)
  | step₂ {σ₁ τ τ' e π} : Red τ τ' → Red (.step σ₁ τ e π) (.step σ₁ τ' e π)
  | step₃ {σ₁ τ e e' π} : Red e e' → Red (.step σ₁ τ e π) (.step σ₁ τ e' π)
  | step₄ {σ₁ τ e π π'} : Red π π' → Red (.step σ₁ τ e π) (.step σ₁ τ e π')
  | traceElim₁ {σ₀ σ₀' P base sc σ₁ τ} :
      Red σ₀ σ₀' → Red (.traceElim σ₀ P base sc σ₁ τ) (.traceElim σ₀' P base sc σ₁ τ)
  | traceElim₂ {σ₀ P P' base sc σ₁ τ} :
      Red P P' → Red (.traceElim σ₀ P base sc σ₁ τ) (.traceElim σ₀ P' base sc σ₁ τ)
  | traceElim₃ {σ₀ P base base' sc σ₁ τ} :
      Red base base' → Red (.traceElim σ₀ P base sc σ₁ τ) (.traceElim σ₀ P base' sc σ₁ τ)
  | traceElim₄ {σ₀ P base sc sc' σ₁ τ} :
      Red sc sc' → Red (.traceElim σ₀ P base sc σ₁ τ) (.traceElim σ₀ P base sc' σ₁ τ)
  | traceElim₅ {σ₀ P base sc σ₁ σ₁' τ} :
      Red σ₁ σ₁' → Red (.traceElim σ₀ P base sc σ₁ τ) (.traceElim σ₀ P base sc σ₁' τ)
  | traceElim₆ {σ₀ P base sc σ₁ τ τ'} :
      Red τ τ' → Red (.traceElim σ₀ P base sc σ₁ τ) (.traceElim σ₀ P base sc σ₁ τ')
  | idExt {τ τ'} : Red τ τ' → Red (.idExt τ) (.idExt τ')
  | stepExt₁ {σ₁ σ₁' τ e π} : Red σ₁ σ₁' → Red (.stepExt σ₁ τ e π) (.stepExt σ₁' τ e π)
  | stepExt₂ {σ₁ τ τ' e π} : Red τ τ' → Red (.stepExt σ₁ τ e π) (.stepExt σ₁ τ' e π)
  | stepExt₃ {σ₁ τ e e' π} : Red e e' → Red (.stepExt σ₁ τ e π) (.stepExt σ₁ τ e' π)
  | stepExt₄ {σ₁ τ e π π'} : Red π π' → Red (.stepExt σ₁ τ e π) (.stepExt σ₁ τ e π')
  | compExt₁ {ε₁ ε₁' ε₂} : Red ε₁ ε₁' → Red (.compExt ε₁ ε₂) (.compExt ε₁' ε₂)
  | compExt₂ {ε₁ ε₂ ε₂'} : Red ε₂ ε₂' → Red (.compExt ε₁ ε₂) (.compExt ε₁ ε₂')
  | restrict₁ {ε ε' k} : Red ε ε' → Red (.restrict ε k) (.restrict ε' k)
  | restrict₂ {ε k k'} : Red k k' → Red (.restrict ε k) (.restrict ε k')

/-- Multi-step operational reduction `t ↠ t'`. -/
abbrev MultiRed : Term ts Kf → Term ts Kf → Prop :=
  Relation.ReflTransGen Red

/-- Definitional conversion `t ≡ u` (equivalence closure of `Red`). -/
abbrev Conv : Term ts Kf → Term ts Kf → Prop :=
  Relation.EqvGen Red

/-! ### Parallel Reduction and Takahashi Complete Development -/

/-- Parallel reduction contracting any subset of redexes simultaneously. -/
inductive ParRed : Term ts Kf → Term ts Kf → Prop
  | var (n : ℕ) : ParRed (.var n) (.var n)
  | sort (s : UniverseSort) : ParRed (.sort s) (.sort s)
  | stateTy : ParRed .stateTy .stateTy
  | eventTy : ParRed .eventTy .eventTy
  | natTy : ParRed .natTy .natTy
  | bot : ParRed .bot .bot
  | stepTy {σ₁ σ₁' e e' σ₂ σ₂'} :
      ParRed σ₁ σ₁' → ParRed e e' → ParRed σ₂ σ₂' →
      ParRed (.stepTy σ₁ e σ₂) (.stepTy σ₁' e' σ₂')
  | finTraceTy {σ₀ σ₀' σ₁ σ₁'} :
      ParRed σ₀ σ₀' → ParRed σ₁ σ₁' →
      ParRed (.finTraceTy σ₀ σ₁) (.finTraceTy σ₀' σ₁')
  | extTy {τ₁ τ₁' τ₂ τ₂'} :
      ParRed τ₁ τ₁' → ParRed τ₂ τ₂' →
      ParRed (.extTy τ₁ τ₂) (.extTy τ₁' τ₂')
  | knowTy {τ τ'} : ParRed τ τ' → ParRed (.knowTy τ) (.knowTy τ')
  | pi {A A' B B'} : ParRed A A' → ParRed B B' → ParRed (.pi A B) (.pi A' B')
  | lam {A A' b b'} : ParRed A A' → ParRed b b' → ParRed (.lam A b) (.lam A' b')
  | app {f f' a a'} : ParRed f f' → ParRed a a' → ParRed (.app f a) (.app f' a')
  | beta {A b b' a a'} :
      ParRed b b' → ParRed a a' → ParRed (.app (.lam A b) a) (Term.subst0 b' a')
  | stateConst (σ : ts.State) : ParRed (.stateConst σ) (.stateConst σ)
  | eventConst (e : ts.Event) : ParRed (.eventConst e) (.eventConst e)
  | stepConst {σ₁ σ₂ : ts.State} {e : ts.Event} (π : ts.Step σ₁ e σ₂) :
      ParRed (.stepConst π) (.stepConst π)
  | zero : ParRed .zero .zero
  | succ {n n'} : ParRed n n' → ParRed (.succ n) (.succ n')
  | nil {σ σ'} : ParRed σ σ' → ParRed (.nil σ) (.nil σ')
  | step {σ₁ σ₁' τ τ' e e' π π'} :
      ParRed σ₁ σ₁' → ParRed τ τ' → ParRed e e' → ParRed π π' →
      ParRed (.step σ₁ τ e π) (.step σ₁' τ' e' π')
  | traceElim {σ₀ σ₀' P P' base base' sc sc' σ₁ σ₁' τ τ'} :
      ParRed σ₀ σ₀' → ParRed P P' → ParRed base base' →
      ParRed sc sc' → ParRed σ₁ σ₁' → ParRed τ τ' →
      ParRed (.traceElim σ₀ P base sc σ₁ τ) (.traceElim σ₀' P' base' sc' σ₁' τ')
  | traceElim_nil {σ₀ P base base' sc σ₁ σ} :
      ParRed base base' → ParRed (.traceElim σ₀ P base sc σ₁ (.nil σ)) base'
  | traceElim_step {σ₀ σ₀' P P' base base' sc sc' σ₂ σ₂' σ₁ σ₁' τ τ' e e' π π'} :
      ParRed σ₀ σ₀' → ParRed P P' → ParRed base base' →
      ParRed sc sc' → ParRed σ₂ σ₂' → ParRed σ₁ σ₁' →
      ParRed τ τ' → ParRed e e' → ParRed π π' →
      ParRed (.traceElim σ₀ P base sc σ₂ (.step σ₁ τ e π))
        (Term.app6 sc' σ₁' σ₂' τ' e' π' (.traceElim σ₀' P' base' sc' σ₁' τ'))
  | idExt {τ τ'} : ParRed τ τ' → ParRed (.idExt τ) (.idExt τ')
  | stepExt {σ₁ σ₁' τ τ' e e' π π'} :
      ParRed σ₁ σ₁' → ParRed τ τ' → ParRed e e' → ParRed π π' →
      ParRed (.stepExt σ₁ τ e π) (.stepExt σ₁' τ' e' π')
  | compExt {ε₁ ε₁' ε₂ ε₂'} :
      ParRed ε₁ ε₁' → ParRed ε₂ ε₂' → ParRed (.compExt ε₁ ε₂) (.compExt ε₁' ε₂')
  | knowConst {τ : FiniteTraceCat ts} (k : Kf.obj (op τ)) :
      ParRed (.knowConst k) (.knowConst k)
  | restrict {ε ε' k k'} :
      ParRed ε ε' → ParRed k k' → ParRed (.restrict ε k) (.restrict ε' k')
  | restrict_id {τ k k'} :
      ParRed k k' → ParRed (.restrict (.idExt τ) k) k'
  | restrict_comp {ε₁ ε₁' ε₂ ε₂' k k'} :
      ParRed ε₁ ε₁' → ParRed ε₂ ε₂' → ParRed k k' →
      ParRed (.restrict (.compExt ε₁ ε₂) k) (.restrict ε₁' (.restrict ε₂' k'))

theorem parRed_refl (t : Term ts Kf) : ParRed t t := by
  induction t with
  | var n => exact .var n
  | sort s => exact .sort s
  | stateTy => exact .stateTy
  | eventTy => exact .eventTy
  | natTy => exact .natTy
  | bot => exact .bot
  | stepTy _ _ _ h1 h2 h3 => exact .stepTy h1 h2 h3
  | finTraceTy _ _ h1 h2 => exact .finTraceTy h1 h2
  | extTy _ _ h1 h2 => exact .extTy h1 h2
  | knowTy _ h1 => exact .knowTy h1
  | pi _ _ h1 h2 => exact .pi h1 h2
  | lam _ _ h1 h2 => exact .lam h1 h2
  | app _ _ h1 h2 => exact .app h1 h2
  | stateConst σ => exact .stateConst σ
  | eventConst e => exact .eventConst e
  | stepConst π => exact .stepConst π
  | zero => exact .zero
  | succ _ h1 => exact .succ h1
  | nil _ h1 => exact .nil h1
  | step _ _ _ _ h1 h2 h3 h4 => exact .step h1 h2 h3 h4
  | traceElim _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 => exact .traceElim h1 h2 h3 h4 h5 h6
  | idExt _ h1 => exact .idExt h1
  | stepExt _ _ _ _ h1 h2 h3 h4 => exact .stepExt h1 h2 h3 h4
  | compExt _ _ h1 h2 => exact .compExt h1 h2
  | knowConst k => exact .knowConst k
  | restrict _ _ h1 h2 => exact .restrict h1 h2

theorem parRed_app6 {f f' a₁ a₁' a₂ a₂' a₃ a₃' a₄ a₄' a₅ a₅' a₆ a₆' : Term ts Kf}
    (hf : ParRed f f') (h1 : ParRed a₁ a₁') (h2 : ParRed a₂ a₂') (h3 : ParRed a₃ a₃')
    (h4 : ParRed a₄ a₄') (h5 : ParRed a₅ a₅') (h6 : ParRed a₆ a₆') :
    ParRed (Term.app6 f a₁ a₂ a₃ a₄ a₅ a₆) (Term.app6 f' a₁' a₂' a₃' a₄' a₅' a₆') :=
  .app (.app (.app (.app (.app (.app hf h1) h2) h3) h4) h5) h6

theorem red_to_parRed {t u : Term ts Kf} (h : Red t u) : ParRed t u := by
  induction h with
  | beta _ _ _ => exact .beta (parRed_refl _) (parRed_refl _)
  | traceElim_nil _ _ _ _ _ _ => exact .traceElim_nil (parRed_refl _)
  | traceElim_step _ _ _ _ _ _ _ _ _ =>
      exact .traceElim_step (parRed_refl _) (parRed_refl _) (parRed_refl _)
        (parRed_refl _) (parRed_refl _) (parRed_refl _) (parRed_refl _)
        (parRed_refl _) (parRed_refl _)
  | restrict_id _ _ => exact .restrict_id (parRed_refl _)
  | restrict_comp _ _ _ => exact .restrict_comp (parRed_refl _) (parRed_refl _) (parRed_refl _)
  | stepTy₁ _ ih => exact .stepTy ih (parRed_refl _) (parRed_refl _)
  | stepTy₂ _ ih => exact .stepTy (parRed_refl _) ih (parRed_refl _)
  | stepTy₃ _ ih => exact .stepTy (parRed_refl _) (parRed_refl _) ih
  | finTraceTy₁ _ ih => exact .finTraceTy ih (parRed_refl _)
  | finTraceTy₂ _ ih => exact .finTraceTy (parRed_refl _) ih
  | extTy₁ _ ih => exact .extTy ih (parRed_refl _)
  | extTy₂ _ ih => exact .extTy (parRed_refl _) ih
  | knowTy _ ih => exact .knowTy ih
  | pi₁ _ ih => exact .pi ih (parRed_refl _)
  | pi₂ _ ih => exact .pi (parRed_refl _) ih
  | lam₁ _ ih => exact .lam ih (parRed_refl _)
  | lam₂ _ ih => exact .lam (parRed_refl _) ih
  | app₁ _ ih => exact .app ih (parRed_refl _)
  | app₂ _ ih => exact .app (parRed_refl _) ih
  | succ _ ih => exact .succ ih
  | nil _ ih => exact .nil ih
  | step₁ _ ih => exact .step ih (parRed_refl _) (parRed_refl _) (parRed_refl _)
  | step₂ _ ih => exact .step (parRed_refl _) ih (parRed_refl _) (parRed_refl _)
  | step₃ _ ih => exact .step (parRed_refl _) (parRed_refl _) ih (parRed_refl _)
  | step₄ _ ih => exact .step (parRed_refl _) (parRed_refl _) (parRed_refl _) ih
  | traceElim₁ _ ih =>
      exact .traceElim ih (parRed_refl _) (parRed_refl _) (parRed_refl _)
        (parRed_refl _) (parRed_refl _)
  | traceElim₂ _ ih =>
      exact .traceElim (parRed_refl _) ih (parRed_refl _) (parRed_refl _)
        (parRed_refl _) (parRed_refl _)
  | traceElim₃ _ ih =>
      exact .traceElim (parRed_refl _) (parRed_refl _) ih (parRed_refl _)
        (parRed_refl _) (parRed_refl _)
  | traceElim₄ _ ih =>
      exact .traceElim (parRed_refl _) (parRed_refl _) (parRed_refl _) ih
        (parRed_refl _) (parRed_refl _)
  | traceElim₅ _ ih =>
      exact .traceElim (parRed_refl _) (parRed_refl _) (parRed_refl _)
        (parRed_refl _) ih (parRed_refl _)
  | traceElim₆ _ ih =>
      exact .traceElim (parRed_refl _) (parRed_refl _) (parRed_refl _)
        (parRed_refl _) (parRed_refl _) ih
  | idExt _ ih => exact .idExt ih
  | stepExt₁ _ ih => exact .stepExt ih (parRed_refl _) (parRed_refl _) (parRed_refl _)
  | stepExt₂ _ ih => exact .stepExt (parRed_refl _) ih (parRed_refl _) (parRed_refl _)
  | stepExt₃ _ ih => exact .stepExt (parRed_refl _) (parRed_refl _) ih (parRed_refl _)
  | stepExt₄ _ ih => exact .stepExt (parRed_refl _) (parRed_refl _) (parRed_refl _) ih
  | compExt₁ _ ih => exact .compExt ih (parRed_refl _)
  | compExt₂ _ ih => exact .compExt (parRed_refl _) ih
  | restrict₁ _ ih => exact .restrict ih (parRed_refl _)
  | restrict₂ _ ih => exact .restrict (parRed_refl _) ih

/-! ### Multi-step Congruence Helpers -/

private theorem multiRed_lift1 {f : Term ts Kf → Term ts Kf}
    (hf : ∀ {x y}, Red x y → Red (f x) (f y)) {x y : Term ts Kf}
    (h : MultiRed x y) : MultiRed (f x) (f y) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (hf hstep)

theorem multiRed_stepTy {σ₁ σ₁' e e' σ₂ σ₂' : Term ts Kf}
    (h1 : MultiRed σ₁ σ₁') (h2 : MultiRed e e') (h3 : MultiRed σ₂ σ₂') :
    MultiRed (.stepTy σ₁ e σ₂) (.stepTy σ₁' e' σ₂') :=
  (multiRed_lift1 Red.stepTy₁ h1).trans
    ((multiRed_lift1 Red.stepTy₂ h2).trans (multiRed_lift1 Red.stepTy₃ h3))

theorem multiRed_finTraceTy {σ₀ σ₀' σ₁ σ₁' : Term ts Kf}
    (h1 : MultiRed σ₀ σ₀') (h2 : MultiRed σ₁ σ₁') :
    MultiRed (.finTraceTy σ₀ σ₁) (.finTraceTy σ₀' σ₁') :=
  (multiRed_lift1 Red.finTraceTy₁ h1).trans (multiRed_lift1 Red.finTraceTy₂ h2)

theorem multiRed_extTy {τ₁ τ₁' τ₂ τ₂' : Term ts Kf}
    (h1 : MultiRed τ₁ τ₁') (h2 : MultiRed τ₂ τ₂') :
    MultiRed (.extTy τ₁ τ₂) (.extTy τ₁' τ₂') :=
  (multiRed_lift1 Red.extTy₁ h1).trans (multiRed_lift1 Red.extTy₂ h2)

theorem multiRed_knowTy {τ τ' : Term ts Kf} (h : MultiRed τ τ') :
    MultiRed (.knowTy τ) (.knowTy τ') :=
  multiRed_lift1 Red.knowTy h

theorem multiRed_pi {A A' B B' : Term ts Kf} (hA : MultiRed A A') (hB : MultiRed B B') :
    MultiRed (.pi A B) (.pi A' B') :=
  (multiRed_lift1 Red.pi₁ hA).trans (multiRed_lift1 Red.pi₂ hB)

theorem multiRed_lam {A A' b b' : Term ts Kf} (hA : MultiRed A A') (hb : MultiRed b b') :
    MultiRed (.lam A b) (.lam A' b') :=
  (multiRed_lift1 Red.lam₁ hA).trans (multiRed_lift1 Red.lam₂ hb)

theorem multiRed_app {f f' a a' : Term ts Kf} (hf : MultiRed f f') (ha : MultiRed a a') :
    MultiRed (.app f a) (.app f' a') :=
  (multiRed_lift1 Red.app₁ hf).trans (multiRed_lift1 Red.app₂ ha)

theorem multiRed_app6 {f f' a₁ a₁' a₂ a₂' a₃ a₃' a₄ a₄' a₅ a₅' a₆ a₆' : Term ts Kf}
    (hf : MultiRed f f') (h1 : MultiRed a₁ a₁') (h2 : MultiRed a₂ a₂')
    (h3 : MultiRed a₃ a₃') (h4 : MultiRed a₄ a₄') (h5 : MultiRed a₅ a₅')
    (h6 : MultiRed a₆ a₆') :
    MultiRed (Term.app6 f a₁ a₂ a₃ a₄ a₅ a₆) (Term.app6 f' a₁' a₂' a₃' a₄' a₅' a₆') :=
  multiRed_app (multiRed_app (multiRed_app (multiRed_app (multiRed_app
    (multiRed_app hf h1) h2) h3) h4) h5) h6

theorem multiRed_succ {n n' : Term ts Kf} (h : MultiRed n n') :
    MultiRed (.succ n) (.succ n') :=
  multiRed_lift1 Red.succ h

theorem multiRed_nil {σ σ' : Term ts Kf} (h : MultiRed σ σ') :
    MultiRed (.nil σ) (.nil σ') :=
  multiRed_lift1 Red.nil h

theorem multiRed_step {σ₁ σ₁' τ τ' e e' π π' : Term ts Kf}
    (h1 : MultiRed σ₁ σ₁') (h2 : MultiRed τ τ') (h3 : MultiRed e e') (h4 : MultiRed π π') :
    MultiRed (.step σ₁ τ e π) (.step σ₁' τ' e' π') :=
  (multiRed_lift1 Red.step₁ h1).trans
    ((multiRed_lift1 Red.step₂ h2).trans
      ((multiRed_lift1 Red.step₃ h3).trans (multiRed_lift1 Red.step₄ h4)))

theorem multiRed_traceElim {σ₀ σ₀' P P' base base' sc sc' σ₁ σ₁' τ τ' : Term ts Kf}
    (h1 : MultiRed σ₀ σ₀') (h2 : MultiRed P P') (h3 : MultiRed base base')
    (h4 : MultiRed sc sc') (h5 : MultiRed σ₁ σ₁') (h6 : MultiRed τ τ') :
    MultiRed (.traceElim σ₀ P base sc σ₁ τ) (.traceElim σ₀' P' base' sc' σ₁' τ') :=
  (multiRed_lift1 Red.traceElim₁ h1).trans
    ((multiRed_lift1 Red.traceElim₂ h2).trans
      ((multiRed_lift1 Red.traceElim₃ h3).trans
        ((multiRed_lift1 Red.traceElim₄ h4).trans
          ((multiRed_lift1 Red.traceElim₅ h5).trans (multiRed_lift1 Red.traceElim₆ h6)))))

theorem multiRed_idExt {τ τ' : Term ts Kf} (h : MultiRed τ τ') :
    MultiRed (.idExt τ) (.idExt τ') :=
  multiRed_lift1 Red.idExt h

theorem multiRed_stepExt {σ₁ σ₁' τ τ' e e' π π' : Term ts Kf}
    (h1 : MultiRed σ₁ σ₁') (h2 : MultiRed τ τ') (h3 : MultiRed e e') (h4 : MultiRed π π') :
    MultiRed (.stepExt σ₁ τ e π) (.stepExt σ₁' τ' e' π') :=
  (multiRed_lift1 Red.stepExt₁ h1).trans
    ((multiRed_lift1 Red.stepExt₂ h2).trans
      ((multiRed_lift1 Red.stepExt₃ h3).trans (multiRed_lift1 Red.stepExt₄ h4)))

theorem multiRed_compExt {ε₁ ε₁' ε₂ ε₂' : Term ts Kf}
    (h1 : MultiRed ε₁ ε₁') (h2 : MultiRed ε₂ ε₂') :
    MultiRed (.compExt ε₁ ε₂) (.compExt ε₁' ε₂') :=
  (multiRed_lift1 Red.compExt₁ h1).trans (multiRed_lift1 Red.compExt₂ h2)

theorem multiRed_restrict {ε ε' k k' : Term ts Kf}
    (h1 : MultiRed ε ε') (h2 : MultiRed k k') :
    MultiRed (.restrict ε k) (.restrict ε' k') :=
  (multiRed_lift1 Red.restrict₁ h1).trans (multiRed_lift1 Red.restrict₂ h2)

theorem parRed_to_multiRed {t u : Term ts Kf} (h : ParRed t u) : MultiRed t u := by
  induction h with
  | var _ | sort _ | stateTy | eventTy | natTy | bot | stateConst _ | eventConst _
  | stepConst _ | zero | knowConst _ => exact .refl
  | stepTy _ _ _ h1 h2 h3 => exact multiRed_stepTy h1 h2 h3
  | finTraceTy _ _ h1 h2 => exact multiRed_finTraceTy h1 h2
  | extTy _ _ h1 h2 => exact multiRed_extTy h1 h2
  | knowTy _ h1 => exact multiRed_knowTy h1
  | pi _ _ h1 h2 => exact multiRed_pi h1 h2
  | lam _ _ h1 h2 => exact multiRed_lam h1 h2
  | app _ _ h1 h2 => exact multiRed_app h1 h2
  | beta _ _ ihb iha =>
      exact (multiRed_app (multiRed_lam .refl ihb) iha).tail (.beta _ _ _)
  | succ _ h1 => exact multiRed_succ h1
  | nil _ h1 => exact multiRed_nil h1
  | step _ _ _ _ h1 h2 h3 h4 => exact multiRed_step h1 h2 h3 h4
  | traceElim _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 => exact multiRed_traceElim h1 h2 h3 h4 h5 h6
  | traceElim_nil _ ih =>
      exact (multiRed_traceElim .refl .refl ih .refl .refl .refl).tail
        (.traceElim_nil _ _ _ _ _ _)
  | traceElim_step _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      exact (multiRed_traceElim h1 h2 h3 h4 h5 (multiRed_step h6 h7 h8 h9)).tail
        (.traceElim_step _ _ _ _ _ _ _ _ _)
  | idExt _ h1 => exact multiRed_idExt h1
  | stepExt _ _ _ _ h1 h2 h3 h4 => exact multiRed_stepExt h1 h2 h3 h4
  | compExt _ _ h1 h2 => exact multiRed_compExt h1 h2
  | restrict _ _ h1 h2 => exact multiRed_restrict h1 h2
  | restrict_id _ ih =>
      exact (multiRed_restrict .refl ih).tail (.restrict_id _ _)
  | restrict_comp _ _ _ h1 h2 h3 =>
      exact (multiRed_restrict (multiRed_compExt h1 h2) h3).tail (.restrict_comp _ _ _)

/-! ### Renaming and Substitution Preservation for `ParRed`, `Red`, `MultiRed`, `Conv` -/

theorem parRed_ren (ρ : ℕ → ℕ) {t u : Term ts Kf} (h : ParRed t u) :
    ParRed (Term.ren ρ t) (Term.ren ρ u) := by
  induction h generalizing ρ with
  | var n => exact .var (ρ n)
  | sort s => exact .sort s
  | stateTy => exact .stateTy
  | eventTy => exact .eventTy
  | natTy => exact .natTy
  | bot => exact .bot
  | stepTy _ _ _ h1 h2 h3 => exact .stepTy (h1 ρ) (h2 ρ) (h3 ρ)
  | finTraceTy _ _ h1 h2 => exact .finTraceTy (h1 ρ) (h2 ρ)
  | extTy _ _ h1 h2 => exact .extTy (h1 ρ) (h2 ρ)
  | knowTy _ h1 => exact .knowTy (h1 ρ)
  | pi _ _ h1 h2 => exact .pi (h1 ρ) (h2 (Term.liftRen ρ))
  | lam _ _ h1 h2 => exact .lam (h1 ρ) (h2 (Term.liftRen ρ))
  | app _ _ h1 h2 => exact .app (h1 ρ) (h2 ρ)
  | beta _ _ ihb iha =>
      rw [Term.ren_subst0]
      exact .beta (ihb (Term.liftRen ρ)) (iha ρ)
  | stateConst σ => exact .stateConst σ
  | eventConst e => exact .eventConst e
  | stepConst π => exact .stepConst π
  | zero => exact .zero
  | succ _ h1 => exact .succ (h1 ρ)
  | nil _ h1 => exact .nil (h1 ρ)
  | step _ _ _ _ h1 h2 h3 h4 => exact .step (h1 ρ) (h2 ρ) (h3 ρ) (h4 ρ)
  | traceElim _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 =>
      exact .traceElim (h1 ρ) (h2 ρ) (h3 ρ) (h4 ρ) (h5 ρ) (h6 ρ)
  | traceElim_nil _ ih => exact .traceElim_nil (ih ρ)
  | traceElim_step _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      simpa only [Term.ren_traceElim, Term.ren_step, Term.ren_app6] using
        ParRed.traceElim_step (h1 ρ) (h2 ρ) (h3 ρ) (h4 ρ) (h5 ρ) (h6 ρ)
          (h7 ρ) (h8 ρ) (h9 ρ)
  | idExt _ h1 => exact .idExt (h1 ρ)
  | stepExt _ _ _ _ h1 h2 h3 h4 => exact .stepExt (h1 ρ) (h2 ρ) (h3 ρ) (h4 ρ)
  | compExt _ _ h1 h2 => exact .compExt (h1 ρ) (h2 ρ)
  | knowConst k => exact .knowConst k
  | restrict _ _ h1 h2 => exact .restrict (h1 ρ) (h2 ρ)
  | restrict_id _ ih => exact .restrict_id (ih ρ)
  | restrict_comp _ _ _ h1 h2 h3 => exact .restrict_comp (h1 ρ) (h2 ρ) (h3 ρ)

theorem parRed_subst {σ₁ σ₂ : ℕ → Term ts Kf} (hσ : ∀ n, ParRed (σ₁ n) (σ₂ n))
    {t u : Term ts Kf} (h : ParRed t u) :
    ParRed (Term.subst σ₁ t) (Term.subst σ₂ u) := by
  have hlift : ∀ {s₁ s₂ : ℕ → Term ts Kf},
      (∀ n, ParRed (s₁ n) (s₂ n)) → ∀ n, ParRed (Term.liftSubst s₁ n) (Term.liftSubst s₂ n) := by
    intro s₁ s₂ hs n
    cases n with
    | zero => exact .var 0
    | succ k => exact parRed_ren Nat.succ (hs k)
  induction h generalizing σ₁ σ₂ with
  | var n => exact hσ n
  | sort s => exact .sort s
  | stateTy => exact .stateTy
  | eventTy => exact .eventTy
  | natTy => exact .natTy
  | bot => exact .bot
  | stepTy _ _ _ h1 h2 h3 => exact .stepTy (h1 hσ) (h2 hσ) (h3 hσ)
  | finTraceTy _ _ h1 h2 => exact .finTraceTy (h1 hσ) (h2 hσ)
  | extTy _ _ h1 h2 => exact .extTy (h1 hσ) (h2 hσ)
  | knowTy _ h1 => exact .knowTy (h1 hσ)
  | pi _ _ h1 h2 => exact .pi (h1 hσ) (h2 (hlift hσ))
  | lam _ _ h1 h2 => exact .lam (h1 hσ) (h2 (hlift hσ))
  | app _ _ h1 h2 => exact .app (h1 hσ) (h2 hσ)
  | beta _ _ ihb iha =>
      rw [Term.subst_subst0]
      exact .beta (ihb (hlift hσ)) (iha hσ)
  | stateConst σ => exact .stateConst σ
  | eventConst e => exact .eventConst e
  | stepConst π => exact .stepConst π
  | zero => exact .zero
  | succ _ h1 => exact .succ (h1 hσ)
  | nil _ h1 => exact .nil (h1 hσ)
  | step _ _ _ _ h1 h2 h3 h4 => exact .step (h1 hσ) (h2 hσ) (h3 hσ) (h4 hσ)
  | traceElim _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 =>
      exact .traceElim (h1 hσ) (h2 hσ) (h3 hσ) (h4 hσ) (h5 hσ) (h6 hσ)
  | traceElim_nil _ ih => exact .traceElim_nil (ih hσ)
  | traceElim_step _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      simpa only [Term.subst_traceElim, Term.subst_step, Term.subst_app6] using
        ParRed.traceElim_step (h1 hσ) (h2 hσ) (h3 hσ) (h4 hσ) (h5 hσ) (h6 hσ)
          (h7 hσ) (h8 hσ) (h9 hσ)
  | idExt _ h1 => exact .idExt (h1 hσ)
  | stepExt _ _ _ _ h1 h2 h3 h4 => exact .stepExt (h1 hσ) (h2 hσ) (h3 hσ) (h4 hσ)
  | compExt _ _ h1 h2 => exact .compExt (h1 hσ) (h2 hσ)
  | knowConst k => exact .knowConst k
  | restrict _ _ h1 h2 => exact .restrict (h1 hσ) (h2 hσ)
  | restrict_id _ ih => exact .restrict_id (ih hσ)
  | restrict_comp _ _ _ h1 h2 h3 => exact .restrict_comp (h1 hσ) (h2 hσ) (h3 hσ)

theorem parRed_subst0 {t t' s s' : Term ts Kf} (ht : ParRed t t') (hs : ParRed s s') :
    ParRed (Term.subst0 t s) (Term.subst0 t' s') :=
  parRed_subst (fun n ↦ match n with | 0 => hs | k + 1 => .var k) ht

/-- Takahashi complete development `dev t`: contracts every redex present in `t`
simultaneously. -/
@[expose] def dev : Term ts Kf → Term ts Kf
  | .var n => .var n
  | .sort s => .sort s
  | .stateTy => .stateTy
  | .eventTy => .eventTy
  | .natTy => .natTy
  | .bot => .bot
  | .stepTy σ₁ e σ₂ => .stepTy (dev σ₁) (dev e) (dev σ₂)
  | .finTraceTy σ₀ σ₁ => .finTraceTy (dev σ₀) (dev σ₁)
  | .extTy τ₁ τ₂ => .extTy (dev τ₁) (dev τ₂)
  | .knowTy τ => .knowTy (dev τ)
  | .pi A B => .pi (dev A) (dev B)
  | .lam A b => .lam (dev A) (dev b)
  | .app (.lam _ b) a => Term.subst0 (dev b) (dev a)
  | .app f a => .app (dev f) (dev a)
  | .stateConst σ => .stateConst σ
  | .eventConst e => .eventConst e
  | .stepConst π => .stepConst π
  | .zero => .zero
  | .succ n => .succ (dev n)
  | .nil σ => .nil (dev σ)
  | .step σ₁ τ e π => .step (dev σ₁) (dev τ) (dev e) (dev π)
  | .traceElim _ _ base _ _ (.nil _) => dev base
  | .traceElim σ₀ P base sc σ₂ (.step σ₁ τ e π) =>
      Term.app6 (dev sc) (dev σ₁) (dev σ₂) (dev τ) (dev e) (dev π)
        (.traceElim (dev σ₀) (dev P) (dev base) (dev sc) (dev σ₁) (dev τ))
  | .traceElim σ₀ P base sc σ₁ τ =>
      .traceElim (dev σ₀) (dev P) (dev base) (dev sc) (dev σ₁) (dev τ)
  | .idExt τ => .idExt (dev τ)
  | .stepExt σ₁ τ e π => .stepExt (dev σ₁) (dev τ) (dev e) (dev π)
  | .compExt ε₁ ε₂ => .compExt (dev ε₁) (dev ε₂)
  | .knowConst k => .knowConst k
  | .restrict (.idExt _) k => dev k
  | .restrict (.compExt ε₁ ε₂) k => .restrict (dev ε₁) (.restrict (dev ε₂) (dev k))
  | .restrict ε k => .restrict (dev ε) (dev k)

/-- Takahashi's triangle property: every parallel reduct of `t` parallel-reduces to `dev t`. -/
theorem parRed_dev {t u : Term ts Kf} (h : ParRed t u) : ParRed u (dev t) := by
  induction h with
  | var n => exact .var n
  | sort s => exact .sort s
  | stateTy => exact .stateTy
  | eventTy => exact .eventTy
  | natTy => exact .natTy
  | bot => exact .bot
  | stepTy _ _ _ h1 h2 h3 => exact .stepTy h1 h2 h3
  | finTraceTy _ _ h1 h2 => exact .finTraceTy h1 h2
  | extTy _ _ h1 h2 => exact .extTy h1 h2
  | knowTy _ h1 => exact .knowTy h1
  | pi _ _ h1 h2 => exact .pi h1 h2
  | lam _ _ h1 h2 => exact .lam h1 h2
  | app hf ha ihf iha =>
      cases hf with
      | lam hA hb =>
          cases ihf with
          | lam _ ihb => exact .beta ihb iha
      | _ => exact .app ihf iha
  | beta _ _ ihb iha => exact parRed_subst0 ihb iha
  | stateConst σ => exact .stateConst σ
  | eventConst e => exact .eventConst e
  | stepConst π => exact .stepConst π
  | zero => exact .zero
  | succ _ h1 => exact .succ h1
  | nil _ h1 => exact .nil h1
  | step _ _ _ _ h1 h2 h3 h4 => exact .step h1 h2 h3 h4
  | traceElim h1 h2 h3 h4 h5 h6 ih1 ih2 ih3 ih4 ih5 ih6 =>
      cases h6 with
      | nil hσ => exact .traceElim_nil ih3
      | step hσ1 hτ he hπ =>
          cases ih6 with
          | step ihσ1 ihτ ihe ihπ =>
              exact .traceElim_step ih1 ih2 ih3 ih4 ih5 ihσ1 ihτ ihe ihπ
      | _ => exact .traceElim ih1 ih2 ih3 ih4 ih5 ih6
  | traceElim_nil _ ih => exact ih
  | traceElim_step _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 =>
      exact parRed_app6 ih4 ih6 ih5 ih7 ih8 ih9 (.traceElim ih1 ih2 ih3 ih4 ih6 ih7)
  | idExt _ h1 => exact .idExt h1
  | stepExt _ _ _ _ h1 h2 h3 h4 => exact .stepExt h1 h2 h3 h4
  | compExt _ _ h1 h2 => exact .compExt h1 h2
  | knowConst k => exact .knowConst k
  | restrict hε hk ihε ihk =>
      cases hε with
      | idExt _ => exact .restrict_id ihk
      | compExt _ _ =>
          cases ihε with
          | compExt ih1 ih2 => exact .restrict_comp ih1 ih2 ihk
      | _ => exact .restrict ihε ihk
  | restrict_id _ ih => exact ih
  | restrict_comp _ _ _ ih1 ih2 ih3 => exact .restrict ih1 (.restrict ih2 ih3)

/-- Diamond property for parallel reduction `ParRed`. -/
theorem parRed_diamond : Relation.Diamond (ParRed (ts := ts) (Kf := Kf)) := by
  intro t u₁ u₂ h1 h2
  exact ⟨dev t, parRed_dev h1, parRed_dev h2⟩

theorem multiRed_iff_reflTransGen_parRed {t u : Term ts Kf} :
    MultiRed t u ↔ Relation.ReflTransGen ParRed t u := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.tail (red_to_parRed hstep)
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.trans (parRed_to_multiRed hstep)

/-- **Church–Rosser / Confluence** of DEKL 2.0 operational reduction `Red`. -/
theorem red_confluent : Relation.Confluent (Red (ts := ts) (Kf := Kf)) := by
  intro a b c hab hac
  have hpar : Relation.Confluent (ParRed (ts := ts) (Kf := Kf)) :=
    @Relation.Diamond.to_confluent _ (ParRed (ts := ts) (Kf := Kf)) parRed_diamond
  rcases hpar (multiRed_iff_reflTransGen_parRed.mp hab)
      (multiRed_iff_reflTransGen_parRed.mp hac) with ⟨d, hbd, hcd⟩
  exact ⟨d, multiRed_iff_reflTransGen_parRed.mpr hbd,
    multiRed_iff_reflTransGen_parRed.mpr hcd⟩

/-- Church–Rosser characterization of definitional conversion `Conv`:
two terms are convertible iff they reduce to a common reduct. -/
theorem conv_iff_joinable {t u : Term ts Kf} :
    Conv t u ↔ ∃ w : Term ts Kf, MultiRed t w ∧ MultiRed u w := by
  constructor
  · intro h
    induction h with
    | rel x y hxy => exact ⟨y, .single hxy, .refl⟩
    | refl x => exact ⟨x, .refl, .refl⟩
    | symm _ _ _ ih =>
        rcases ih with ⟨w, hx, hy⟩
        exact ⟨w, hy, hx⟩
    | trans _ _ _ _ _ ih₁ ih₂ =>
        rcases ih₁ with ⟨w₁, hxw₁, hyw₁⟩
        rcases ih₂ with ⟨w₂, hyw₂, hzw₂⟩
        rcases red_confluent hyw₁ hyw₂ with ⟨w, hw₁w, hw₂w⟩
        exact ⟨w, hxw₁.trans hw₁w, hzw₂.trans hw₂w⟩
  · rintro ⟨w, htw, huw⟩
    have toConv : ∀ {x y : Term ts Kf}, MultiRed x y → Conv x y := by
      intro x y h
      induction h with
      | refl => exact .refl _
      | tail _ hstep ih => exact .trans _ _ _ ih (.rel _ _ hstep)
    exact .trans _ _ _ (toConv htw) (.symm _ _ (toConv huw))

theorem multiRed_to_conv {t u : Term ts Kf} (h : MultiRed t u) : Conv t u :=
  conv_iff_joinable.mpr ⟨u, h, .refl⟩

theorem red_to_conv {t u : Term ts Kf} (h : Red t u) : Conv t u :=
  .rel _ _ h

/-! ### Renaming and Substitution Preservation for `Red`, `MultiRed`, `Conv` -/

theorem red_ren (ρ : ℕ → ℕ) {t u : Term ts Kf} (h : Red t u) :
    Red (Term.ren ρ t) (Term.ren ρ u) := by
  induction h generalizing ρ with
  | beta A b a =>
      rw [Term.ren_subst0]
      exact .beta _ _ _
  | traceElim_nil _ _ _ _ _ _ => exact .traceElim_nil _ _ _ _ _ _
  | traceElim_step _ _ _ _ _ _ _ _ _ =>
      simpa only [Term.ren_traceElim, Term.ren_step, Term.ren_app6] using
        Red.traceElim_step (ts := ts) (Kf := Kf) _ _ _ _ _ _ _ _ _
  | restrict_id _ _ => exact .restrict_id _ _
  | restrict_comp _ _ _ => exact .restrict_comp _ _ _
  | stepTy₁ _ ih => exact .stepTy₁ (ih ρ)
  | stepTy₂ _ ih => exact .stepTy₂ (ih ρ)
  | stepTy₃ _ ih => exact .stepTy₃ (ih ρ)
  | finTraceTy₁ _ ih => exact .finTraceTy₁ (ih ρ)
  | finTraceTy₂ _ ih => exact .finTraceTy₂ (ih ρ)
  | extTy₁ _ ih => exact .extTy₁ (ih ρ)
  | extTy₂ _ ih => exact .extTy₂ (ih ρ)
  | knowTy _ ih => exact .knowTy (ih ρ)
  | pi₁ _ ih => exact .pi₁ (ih ρ)
  | pi₂ _ ih => exact .pi₂ (ih (Term.liftRen ρ))
  | lam₁ _ ih => exact .lam₁ (ih ρ)
  | lam₂ _ ih => exact .lam₂ (ih (Term.liftRen ρ))
  | app₁ _ ih => exact .app₁ (ih ρ)
  | app₂ _ ih => exact .app₂ (ih ρ)
  | succ _ ih => exact .succ (ih ρ)
  | nil _ ih => exact .nil (ih ρ)
  | step₁ _ ih => exact .step₁ (ih ρ)
  | step₂ _ ih => exact .step₂ (ih ρ)
  | step₃ _ ih => exact .step₃ (ih ρ)
  | step₄ _ ih => exact .step₄ (ih ρ)
  | traceElim₁ _ ih => exact .traceElim₁ (ih ρ)
  | traceElim₂ _ ih => exact .traceElim₂ (ih ρ)
  | traceElim₃ _ ih => exact .traceElim₃ (ih ρ)
  | traceElim₄ _ ih => exact .traceElim₄ (ih ρ)
  | traceElim₅ _ ih => exact .traceElim₅ (ih ρ)
  | traceElim₆ _ ih => exact .traceElim₆ (ih ρ)
  | idExt _ ih => exact .idExt (ih ρ)
  | stepExt₁ _ ih => exact .stepExt₁ (ih ρ)
  | stepExt₂ _ ih => exact .stepExt₂ (ih ρ)
  | stepExt₃ _ ih => exact .stepExt₃ (ih ρ)
  | stepExt₄ _ ih => exact .stepExt₄ (ih ρ)
  | compExt₁ _ ih => exact .compExt₁ (ih ρ)
  | compExt₂ _ ih => exact .compExt₂ (ih ρ)
  | restrict₁ _ ih => exact .restrict₁ (ih ρ)
  | restrict₂ _ ih => exact .restrict₂ (ih ρ)

theorem multiRed_ren (ρ : ℕ → ℕ) {t u : Term ts Kf} (h : MultiRed t u) :
    MultiRed (Term.ren ρ t) (Term.ren ρ u) :=
  multiRed_lift1 (red_ren ρ) h

theorem conv_ren (ρ : ℕ → ℕ) {t u : Term ts Kf} (h : Conv t u) :
    Conv (Term.ren ρ t) (Term.ren ρ u) := by
  rcases conv_iff_joinable.mp h with ⟨w, ht, hu⟩
  exact conv_iff_joinable.mpr ⟨Term.ren ρ w, multiRed_ren ρ ht, multiRed_ren ρ hu⟩

theorem multiRed_subst {σ₁ σ₂ : ℕ → Term ts Kf} (hσ : ∀ n, MultiRed (σ₁ n) (σ₂ n))
    {t u : Term ts Kf} (h : MultiRed t u) :
    MultiRed (Term.subst σ₁ t) (Term.subst σ₂ u) := by
  have hlift : ∀ {s₁ s₂ : ℕ → Term ts Kf},
      (∀ n, MultiRed (s₁ n) (s₂ n)) →
      ∀ n, MultiRed (Term.liftSubst s₁ n) (Term.liftSubst s₂ n) := by
    intro s₁ s₂ hs n
    cases n with
    | zero => exact .refl
    | succ k => exact multiRed_ren Nat.succ (hs k)
  have hleft : ∀ {s : ℕ → Term ts Kf} {a b : Term ts Kf},
      MultiRed a b → MultiRed (Term.subst s a) (Term.subst s b) := by
    intro s a b hab
    rw [multiRed_iff_reflTransGen_parRed] at hab ⊢
    induction hab with
    | refl => exact .refl
    | tail _ hstep ih =>
        exact ih.tail (parRed_subst (fun _ ↦ parRed_refl _) hstep)
  have hright : ∀ (x : Term ts Kf) {s₁ s₂ : ℕ → Term ts Kf},
      (∀ n, MultiRed (s₁ n) (s₂ n)) →
      MultiRed (Term.subst s₁ x) (Term.subst s₂ x) := by
    intro x
    induction x with
    | var n => intro _ _ hs; exact hs n
    | sort _ | stateTy | eventTy | natTy | bot | stateConst _ | eventConst _
    | stepConst _ | zero | knowConst _ => intro _ _ _; exact .refl
    | stepTy _ _ _ h1 h2 h3 => intro _ _ hs; exact multiRed_stepTy (h1 hs) (h2 hs) (h3 hs)
    | finTraceTy _ _ h1 h2 => intro _ _ hs; exact multiRed_finTraceTy (h1 hs) (h2 hs)
    | extTy _ _ h1 h2 => intro _ _ hs; exact multiRed_extTy (h1 hs) (h2 hs)
    | knowTy _ h1 => intro _ _ hs; exact multiRed_knowTy (h1 hs)
    | pi _ _ h1 h2 => intro _ _ hs; exact multiRed_pi (h1 hs) (h2 (hlift hs))
    | lam _ _ h1 h2 => intro _ _ hs; exact multiRed_lam (h1 hs) (h2 (hlift hs))
    | app _ _ h1 h2 => intro _ _ hs; exact multiRed_app (h1 hs) (h2 hs)
    | succ _ h1 => intro _ _ hs; exact multiRed_succ (h1 hs)
    | nil _ h1 => intro _ _ hs; exact multiRed_nil (h1 hs)
    | step _ _ _ _ h1 h2 h3 h4 =>
        intro _ _ hs; exact multiRed_step (h1 hs) (h2 hs) (h3 hs) (h4 hs)
    | traceElim _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 =>
        intro _ _ hs
        exact multiRed_traceElim (h1 hs) (h2 hs) (h3 hs) (h4 hs) (h5 hs) (h6 hs)
    | idExt _ h1 => intro _ _ hs; exact multiRed_idExt (h1 hs)
    | stepExt _ _ _ _ h1 h2 h3 h4 =>
        intro _ _ hs; exact multiRed_stepExt (h1 hs) (h2 hs) (h3 hs) (h4 hs)
    | compExt _ _ h1 h2 => intro _ _ hs; exact multiRed_compExt (h1 hs) (h2 hs)
    | restrict _ _ h1 h2 => intro _ _ hs; exact multiRed_restrict (h1 hs) (h2 hs)
  exact (hleft h).trans (hright u hσ)

theorem conv_subst {σ₁ σ₂ : ℕ → Term ts Kf} (hσ : ∀ n, Conv (σ₁ n) (σ₂ n))
    {t u : Term ts Kf} (h : Conv t u) :
    Conv (Term.subst σ₁ t) (Term.subst σ₂ u) := by
  have hlift : ∀ {s₁ s₂ : ℕ → Term ts Kf},
      (∀ n, Conv (s₁ n) (s₂ n)) →
      ∀ n, Conv (Term.liftSubst s₁ n) (Term.liftSubst s₂ n) := by
    intro s₁ s₂ hs n
    cases n with
    | zero => exact .refl _
    | succ k => exact conv_ren Nat.succ (hs k)
  have hleft : ∀ {s : ℕ → Term ts Kf} {a b : Term ts Kf},
      Conv a b → Conv (Term.subst s a) (Term.subst s b) := by
    intro s a b hab
    rcases conv_iff_joinable.mp hab with ⟨w, ha, hb⟩
    exact conv_iff_joinable.mpr
      ⟨Term.subst s w, multiRed_subst (fun _ ↦ .refl) ha, multiRed_subst (fun _ ↦ .refl) hb⟩
  have hright : ∀ (x : Term ts Kf) {s₁ s₂ : ℕ → Term ts Kf},
      (∀ n, Conv (s₁ n) (s₂ n)) → Conv (Term.subst s₁ x) (Term.subst s₂ x) := by
    intro x
    induction x with
    | var n => intro _ _ hs; exact hs n
    | sort _ | stateTy | eventTy | natTy | bot | stateConst _ | eventConst _
    | stepConst _ | zero | knowConst _ => intro _ _ _; exact .refl _
    | stepTy _ _ _ h1 h2 h3 =>
        intro _ _ hs
        rcases conv_iff_joinable.mp (h1 hs) with ⟨w1, a1, b1⟩
        rcases conv_iff_joinable.mp (h2 hs) with ⟨w2, a2, b2⟩
        rcases conv_iff_joinable.mp (h3 hs) with ⟨w3, a3, b3⟩
        exact conv_iff_joinable.mpr ⟨.stepTy w1 w2 w3,
          multiRed_stepTy a1 a2 a3, multiRed_stepTy b1 b2 b3⟩
    | finTraceTy _ _ h1 h2 =>
        intro _ _ hs
        rcases conv_iff_joinable.mp (h1 hs) with ⟨w1, a1, b1⟩
        rcases conv_iff_joinable.mp (h2 hs) with ⟨w2, a2, b2⟩
        exact conv_iff_joinable.mpr ⟨.finTraceTy w1 w2,
          multiRed_finTraceTy a1 a2, multiRed_finTraceTy b1 b2⟩
    | extTy _ _ h1 h2 =>
        intro _ _ hs
        rcases conv_iff_joinable.mp (h1 hs) with ⟨w1, a1, b1⟩
        rcases conv_iff_joinable.mp (h2 hs) with ⟨w2, a2, b2⟩
        exact conv_iff_joinable.mpr ⟨.extTy w1 w2,
          multiRed_extTy a1 a2, multiRed_extTy b1 b2⟩
    | knowTy _ h1 =>
        intro _ _ hs
        rcases conv_iff_joinable.mp (h1 hs) with ⟨w1, a1, b1⟩
        exact conv_iff_joinable.mpr ⟨.knowTy w1, multiRed_knowTy a1, multiRed_knowTy b1⟩
    | pi _ _ h1 h2 =>
        intro _ _ hs
        rcases conv_iff_joinable.mp (h1 hs) with ⟨w1, a1, b1⟩
        rcases conv_iff_joinable.mp (h2 (hlift hs)) with ⟨w2, a2, b2⟩
        exact conv_iff_joinable.mpr ⟨.pi w1 w2, multiRed_pi a1 a2, multiRed_pi b1 b2⟩
    | lam _ _ h1 h2 =>
        intro _ _ hs
        rcases conv_iff_joinable.mp (h1 hs) with ⟨w1, a1, b1⟩
        rcases conv_iff_joinable.mp (h2 (hlift hs)) with ⟨w2, a2, b2⟩
        exact conv_iff_joinable.mpr ⟨.lam w1 w2, multiRed_lam a1 a2, multiRed_lam b1 b2⟩
    | app _ _ h1 h2 =>
        intro _ _ hs
        rcases conv_iff_joinable.mp (h1 hs) with ⟨w1, a1, b1⟩
        rcases conv_iff_joinable.mp (h2 hs) with ⟨w2, a2, b2⟩
        exact conv_iff_joinable.mpr ⟨.app w1 w2, multiRed_app a1 a2, multiRed_app b1 b2⟩
    | succ _ h1 =>
        intro _ _ hs
        rcases conv_iff_joinable.mp (h1 hs) with ⟨w1, a1, b1⟩
        exact conv_iff_joinable.mpr ⟨.succ w1, multiRed_succ a1, multiRed_succ b1⟩
    | nil _ h1 =>
        intro _ _ hs
        rcases conv_iff_joinable.mp (h1 hs) with ⟨w1, a1, b1⟩
        exact conv_iff_joinable.mpr ⟨.nil w1, multiRed_nil a1, multiRed_nil b1⟩
    | step _ _ _ _ h1 h2 h3 h4 =>
        intro _ _ hs
        rcases conv_iff_joinable.mp (h1 hs) with ⟨w1, a1, b1⟩
        rcases conv_iff_joinable.mp (h2 hs) with ⟨w2, a2, b2⟩
        rcases conv_iff_joinable.mp (h3 hs) with ⟨w3, a3, b3⟩
        rcases conv_iff_joinable.mp (h4 hs) with ⟨w4, a4, b4⟩
        exact conv_iff_joinable.mpr ⟨.step w1 w2 w3 w4,
          multiRed_step a1 a2 a3 a4, multiRed_step b1 b2 b3 b4⟩
    | traceElim _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 =>
        intro _ _ hs
        rcases conv_iff_joinable.mp (h1 hs) with ⟨w1, a1, b1⟩
        rcases conv_iff_joinable.mp (h2 hs) with ⟨w2, a2, b2⟩
        rcases conv_iff_joinable.mp (h3 hs) with ⟨w3, a3, b3⟩
        rcases conv_iff_joinable.mp (h4 hs) with ⟨w4, a4, b4⟩
        rcases conv_iff_joinable.mp (h5 hs) with ⟨w5, a5, b5⟩
        rcases conv_iff_joinable.mp (h6 hs) with ⟨w6, a6, b6⟩
        exact conv_iff_joinable.mpr ⟨.traceElim w1 w2 w3 w4 w5 w6,
          multiRed_traceElim a1 a2 a3 a4 a5 a6, multiRed_traceElim b1 b2 b3 b4 b5 b6⟩
    | idExt _ h1 =>
        intro _ _ hs
        rcases conv_iff_joinable.mp (h1 hs) with ⟨w1, a1, b1⟩
        exact conv_iff_joinable.mpr ⟨.idExt w1, multiRed_idExt a1, multiRed_idExt b1⟩
    | stepExt _ _ _ _ h1 h2 h3 h4 =>
        intro _ _ hs
        rcases conv_iff_joinable.mp (h1 hs) with ⟨w1, a1, b1⟩
        rcases conv_iff_joinable.mp (h2 hs) with ⟨w2, a2, b2⟩
        rcases conv_iff_joinable.mp (h3 hs) with ⟨w3, a3, b3⟩
        rcases conv_iff_joinable.mp (h4 hs) with ⟨w4, a4, b4⟩
        exact conv_iff_joinable.mpr ⟨.stepExt w1 w2 w3 w4,
          multiRed_stepExt a1 a2 a3 a4, multiRed_stepExt b1 b2 b3 b4⟩
    | compExt _ _ h1 h2 =>
        intro _ _ hs
        rcases conv_iff_joinable.mp (h1 hs) with ⟨w1, a1, b1⟩
        rcases conv_iff_joinable.mp (h2 hs) with ⟨w2, a2, b2⟩
        exact conv_iff_joinable.mpr ⟨.compExt w1 w2,
          multiRed_compExt a1 a2, multiRed_compExt b1 b2⟩
    | restrict _ _ h1 h2 =>
        intro _ _ hs
        rcases conv_iff_joinable.mp (h1 hs) with ⟨w1, a1, b1⟩
        rcases conv_iff_joinable.mp (h2 hs) with ⟨w2, a2, b2⟩
        exact conv_iff_joinable.mpr ⟨.restrict w1 w2,
          multiRed_restrict a1 a2, multiRed_restrict b1 b2⟩
  exact .trans _ _ _ (hleft h) (hright u hσ)

theorem conv_subst0 {t t' s s' : Term ts Kf} (ht : Conv t t') (hs : Conv s s') :
    Conv (Term.subst0 t s) (Term.subst0 t' s') :=
  conv_subst (σ₁ := Term.consSubst s Term.idSubst) (σ₂ := Term.consSubst s' Term.idSubst)
    (fun n ↦ match n with | 0 => hs | _ + 1 => .refl _) ht

/-! ### Conversion Congruences -/

theorem conv_stepTy {σ₁ σ₁' e e' σ₂ σ₂' : Term ts Kf}
    (h1 : Conv σ₁ σ₁') (h2 : Conv e e') (h3 : Conv σ₂ σ₂') :
    Conv (.stepTy σ₁ e σ₂) (.stepTy σ₁' e' σ₂') := by
  rcases conv_iff_joinable.mp h1 with ⟨w1, a1, b1⟩
  rcases conv_iff_joinable.mp h2 with ⟨w2, a2, b2⟩
  rcases conv_iff_joinable.mp h3 with ⟨w3, a3, b3⟩
  exact conv_iff_joinable.mpr ⟨.stepTy w1 w2 w3,
    multiRed_stepTy a1 a2 a3, multiRed_stepTy b1 b2 b3⟩

theorem conv_finTraceTy {σ₀ σ₀' σ₁ σ₁' : Term ts Kf}
    (h1 : Conv σ₀ σ₀') (h2 : Conv σ₁ σ₁') :
    Conv (.finTraceTy σ₀ σ₁) (.finTraceTy σ₀' σ₁') := by
  rcases conv_iff_joinable.mp h1 with ⟨w1, a1, b1⟩
  rcases conv_iff_joinable.mp h2 with ⟨w2, a2, b2⟩
  exact conv_iff_joinable.mpr ⟨.finTraceTy w1 w2,
    multiRed_finTraceTy a1 a2, multiRed_finTraceTy b1 b2⟩

theorem conv_extTy {τ₁ τ₁' τ₂ τ₂' : Term ts Kf}
    (h1 : Conv τ₁ τ₁') (h2 : Conv τ₂ τ₂') :
    Conv (.extTy τ₁ τ₂) (.extTy τ₁' τ₂') := by
  rcases conv_iff_joinable.mp h1 with ⟨w1, a1, b1⟩
  rcases conv_iff_joinable.mp h2 with ⟨w2, a2, b2⟩
  exact conv_iff_joinable.mpr ⟨.extTy w1 w2,
    multiRed_extTy a1 a2, multiRed_extTy b1 b2⟩

theorem conv_knowTy {τ τ' : Term ts Kf} (h : Conv τ τ') :
    Conv (.knowTy τ) (.knowTy τ') := by
  rcases conv_iff_joinable.mp h with ⟨w, a, b⟩
  exact conv_iff_joinable.mpr ⟨.knowTy w, multiRed_knowTy a, multiRed_knowTy b⟩

theorem conv_pi {A A' B B' : Term ts Kf} (hA : Conv A A') (hB : Conv B B') :
    Conv (.pi A B) (.pi A' B') := by
  rcases conv_iff_joinable.mp hA with ⟨wA, aA, bA⟩
  rcases conv_iff_joinable.mp hB with ⟨wB, aB, bB⟩
  exact conv_iff_joinable.mpr ⟨.pi wA wB, multiRed_pi aA aB, multiRed_pi bA bB⟩

theorem conv_app {f f' a a' : Term ts Kf} (hf : Conv f f') (ha : Conv a a') :
    Conv (.app f a) (.app f' a') := by
  rcases conv_iff_joinable.mp hf with ⟨wf, af, bf⟩
  rcases conv_iff_joinable.mp ha with ⟨wa, aa, ba⟩
  exact conv_iff_joinable.mpr ⟨.app wf wa, multiRed_app af aa, multiRed_app bf ba⟩

theorem conv_nil {σ σ' : Term ts Kf} (h : Conv σ σ') :
    Conv (.nil σ) (.nil σ') := by
  rcases conv_iff_joinable.mp h with ⟨w, a, b⟩
  exact conv_iff_joinable.mpr ⟨.nil w, multiRed_nil a, multiRed_nil b⟩

theorem conv_step {σ₁ σ₁' τ τ' e e' π π' : Term ts Kf}
    (h1 : Conv σ₁ σ₁') (h2 : Conv τ τ') (h3 : Conv e e') (h4 : Conv π π') :
    Conv (.step σ₁ τ e π) (.step σ₁' τ' e' π') := by
  rcases conv_iff_joinable.mp h1 with ⟨w1, a1, b1⟩
  rcases conv_iff_joinable.mp h2 with ⟨w2, a2, b2⟩
  rcases conv_iff_joinable.mp h3 with ⟨w3, a3, b3⟩
  rcases conv_iff_joinable.mp h4 with ⟨w4, a4, b4⟩
  exact conv_iff_joinable.mpr ⟨.step w1 w2 w3 w4,
    multiRed_step a1 a2 a3 a4, multiRed_step b1 b2 b3 b4⟩

theorem conv_restrict {ε ε' k k' : Term ts Kf} (hε : Conv ε ε') (hk : Conv k k') :
    Conv (.restrict ε k) (.restrict ε' k') := by
  rcases conv_iff_joinable.mp hε with ⟨wε, aε, bε⟩
  rcases conv_iff_joinable.mp hk with ⟨wk, ak, bk⟩
  exact conv_iff_joinable.mpr ⟨.restrict wε wk, multiRed_restrict aε ak, multiRed_restrict bε bk⟩

theorem conv_traceMotiveTy {σ₀ σ₀' : Term ts Kf} (h : Conv σ₀ σ₀') (s : UniverseSort) :
    Conv (Term.traceMotiveTy σ₀ s) (Term.traceMotiveTy σ₀' s) :=
  conv_pi (.refl _) (conv_pi (conv_finTraceTy (conv_ren _ h) (.refl _)) (.refl _))

theorem conv_traceStepCaseTy {σ₀ σ₀' P P' : Term ts Kf} (hσ : Conv σ₀ σ₀') (hP : Conv P P') :
    Conv (Term.traceStepCaseTy σ₀ P) (Term.traceStepCaseTy σ₀' P') :=
  conv_pi (.refl _) (conv_pi (.refl _) (conv_pi (conv_finTraceTy (conv_ren _ hσ) (.refl _))
    (conv_pi (.refl _) (conv_pi (.refl _)
      (conv_pi (conv_app (conv_app (conv_ren _ hP) (.refl _)) (.refl _))
        (conv_app (conv_app (conv_ren _ hP) (.refl _)) (.refl _)))))))

/-! ### Normal-Form Head Inversion & Constructor Injectivity Modulo `Conv` -/

theorem multiRed_sort_inv {s : UniverseSort} {w : Term ts Kf} (h : MultiRed (.sort s) w) :
    w = .sort s := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => subst ih; cases hstep

theorem multiRed_stateTy_inv {w : Term ts Kf} (h : MultiRed (.stateTy : Term ts Kf) w) :
    w = .stateTy := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => subst ih; cases hstep

theorem multiRed_eventTy_inv {w : Term ts Kf} (h : MultiRed (.eventTy : Term ts Kf) w) :
    w = .eventTy := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => subst ih; cases hstep

theorem multiRed_natTy_inv {w : Term ts Kf} (h : MultiRed (.natTy : Term ts Kf) w) :
    w = .natTy := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => subst ih; cases hstep

theorem multiRed_bot_inv {w : Term ts Kf} (h : MultiRed (.bot : Term ts Kf) w) :
    w = .bot := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => subst ih; cases hstep

theorem multiRed_stateConst_inv {σ : ts.State} {w : Term ts Kf}
    (h : MultiRed (.stateConst σ : Term ts Kf) w) : w = .stateConst σ := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => subst ih; cases hstep

theorem multiRed_eventConst_inv {e : ts.Event} {w : Term ts Kf}
    (h : MultiRed (.eventConst e : Term ts Kf) w) : w = .eventConst e := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => subst ih; cases hstep

theorem multiRed_stepConst_inv {σ₁ σ₂ : ts.State} {e : ts.Event} {π : ts.Step σ₁ e σ₂}
    {w : Term ts Kf} (h : MultiRed (.stepConst π : Term ts Kf) w) : w = .stepConst π := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => subst ih; cases hstep

theorem multiRed_zero_inv {w : Term ts Kf} (h : MultiRed (.zero : Term ts Kf) w) :
    w = .zero := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => subst ih; cases hstep

theorem multiRed_knowConst_inv {τ : FiniteTraceCat ts} {k : Kf.obj (op τ)} {w : Term ts Kf}
    (h : MultiRed (.knowConst k : Term ts Kf) w) : w = .knowConst k := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => subst ih; cases hstep

theorem multiRed_pi_inv {A B w : Term ts Kf} (h : MultiRed (.pi A B) w) :
    ∃ A' B', w = .pi A' B' ∧ MultiRed A A' ∧ MultiRed B B' := by
  induction h with
  | refl => exact ⟨A, B, rfl, .refl, .refl⟩
  | tail _ hstep ih =>
      rcases ih with ⟨A', B', rfl, hA, hB⟩
      cases hstep with
      | pi₁ h' => exact ⟨_, B', rfl, hA.tail h', hB⟩
      | pi₂ h' => exact ⟨A', _, rfl, hA, hB.tail h'⟩

theorem multiRed_stepTy_inv {σ₁ e σ₂ w : Term ts Kf} (h : MultiRed (.stepTy σ₁ e σ₂) w) :
    ∃ σ₁' e' σ₂', w = .stepTy σ₁' e' σ₂' ∧ MultiRed σ₁ σ₁' ∧ MultiRed e e' ∧ MultiRed σ₂ σ₂' := by
  induction h with
  | refl => exact ⟨σ₁, e, σ₂, rfl, .refl, .refl, .refl⟩
  | tail _ hstep ih =>
      rcases ih with ⟨a, b, c, rfl, ha, hb, hc⟩
      cases hstep with
      | stepTy₁ h' => exact ⟨_, b, c, rfl, ha.tail h', hb, hc⟩
      | stepTy₂ h' => exact ⟨a, _, c, rfl, ha, hb.tail h', hc⟩
      | stepTy₃ h' => exact ⟨a, b, _, rfl, ha, hb, hc.tail h'⟩

theorem multiRed_finTraceTy_inv {σ₀ σ₁ w : Term ts Kf} (h : MultiRed (.finTraceTy σ₀ σ₁) w) :
    ∃ σ₀' σ₁', w = .finTraceTy σ₀' σ₁' ∧ MultiRed σ₀ σ₀' ∧ MultiRed σ₁ σ₁' := by
  induction h with
  | refl => exact ⟨σ₀, σ₁, rfl, .refl, .refl⟩
  | tail _ hstep ih =>
      rcases ih with ⟨a, b, rfl, ha, hb⟩
      cases hstep with
      | finTraceTy₁ h' => exact ⟨_, b, rfl, ha.tail h', hb⟩
      | finTraceTy₂ h' => exact ⟨a, _, rfl, ha, hb.tail h'⟩

theorem multiRed_extTy_inv {τ₁ τ₂ w : Term ts Kf} (h : MultiRed (.extTy τ₁ τ₂) w) :
    ∃ τ₁' τ₂', w = .extTy τ₁' τ₂' ∧ MultiRed τ₁ τ₁' ∧ MultiRed τ₂ τ₂' := by
  induction h with
  | refl => exact ⟨τ₁, τ₂, rfl, .refl, .refl⟩
  | tail _ hstep ih =>
      rcases ih with ⟨a, b, rfl, ha, hb⟩
      cases hstep with
      | extTy₁ h' => exact ⟨_, b, rfl, ha.tail h', hb⟩
      | extTy₂ h' => exact ⟨a, _, rfl, ha, hb.tail h'⟩

theorem multiRed_knowTy_inv {τ w : Term ts Kf} (h : MultiRed (.knowTy τ) w) :
    ∃ τ', w = .knowTy τ' ∧ MultiRed τ τ' := by
  induction h with
  | refl => exact ⟨τ, rfl, .refl⟩
  | tail _ hstep ih =>
      rcases ih with ⟨a, rfl, ha⟩
      cases hstep with
      | knowTy h' => exact ⟨_, rfl, ha.tail h'⟩

theorem multiRed_succ_inv {n w : Term ts Kf} (h : MultiRed (.succ n) w) :
    ∃ n', w = .succ n' ∧ MultiRed n n' := by
  induction h with
  | refl => exact ⟨n, rfl, .refl⟩
  | tail _ hstep ih =>
      rcases ih with ⟨a, rfl, ha⟩
      cases hstep with
      | succ h' => exact ⟨_, rfl, ha.tail h'⟩

theorem multiRed_nil_inv {σ w : Term ts Kf} (h : MultiRed (.nil σ) w) :
    ∃ σ', w = .nil σ' ∧ MultiRed σ σ' := by
  induction h with
  | refl => exact ⟨σ, rfl, .refl⟩
  | tail _ hstep ih =>
      rcases ih with ⟨a, rfl, ha⟩
      cases hstep with
      | nil h' => exact ⟨_, rfl, ha.tail h'⟩

theorem multiRed_step_inv {σ₁ τ e π w : Term ts Kf} (h : MultiRed (.step σ₁ τ e π) w) :
    ∃ σ₁' τ' e' π', w = .step σ₁' τ' e' π' ∧
      MultiRed σ₁ σ₁' ∧ MultiRed τ τ' ∧ MultiRed e e' ∧ MultiRed π π' := by
  induction h with
  | refl => exact ⟨σ₁, τ, e, π, rfl, .refl, .refl, .refl, .refl⟩
  | tail _ hstep ih =>
      rcases ih with ⟨a, b, c, d, rfl, ha, hb, hc, hd⟩
      cases hstep with
      | step₁ h' => exact ⟨_, b, c, d, rfl, ha.tail h', hb, hc, hd⟩
      | step₂ h' => exact ⟨a, _, c, d, rfl, ha, hb.tail h', hc, hd⟩
      | step₃ h' => exact ⟨a, b, _, d, rfl, ha, hb, hc.tail h', hd⟩
      | step₄ h' => exact ⟨a, b, c, _, rfl, ha, hb, hc, hd.tail h'⟩

theorem multiRed_idExt_inv {τ w : Term ts Kf} (h : MultiRed (.idExt τ) w) :
    ∃ τ', w = .idExt τ' ∧ MultiRed τ τ' := by
  induction h with
  | refl => exact ⟨τ, rfl, .refl⟩
  | tail _ hstep ih =>
      rcases ih with ⟨a, rfl, ha⟩
      cases hstep with
      | idExt h' => exact ⟨_, rfl, ha.tail h'⟩

theorem multiRed_stepExt_inv {σ₁ τ e π w : Term ts Kf} (h : MultiRed (.stepExt σ₁ τ e π) w) :
    ∃ σ₁' τ' e' π', w = .stepExt σ₁' τ' e' π' ∧
      MultiRed σ₁ σ₁' ∧ MultiRed τ τ' ∧ MultiRed e e' ∧ MultiRed π π' := by
  induction h with
  | refl => exact ⟨σ₁, τ, e, π, rfl, .refl, .refl, .refl, .refl⟩
  | tail _ hstep ih =>
      rcases ih with ⟨a, b, c, d, rfl, ha, hb, hc, hd⟩
      cases hstep with
      | stepExt₁ h' => exact ⟨_, b, c, d, rfl, ha.tail h', hb, hc, hd⟩
      | stepExt₂ h' => exact ⟨a, _, c, d, rfl, ha, hb.tail h', hc, hd⟩
      | stepExt₃ h' => exact ⟨a, b, _, d, rfl, ha, hb, hc.tail h', hd⟩
      | stepExt₄ h' => exact ⟨a, b, c, _, rfl, ha, hb, hc, hd.tail h'⟩

theorem multiRed_compExt_inv {ε₁ ε₂ w : Term ts Kf} (h : MultiRed (.compExt ε₁ ε₂) w) :
    ∃ ε₁' ε₂', w = .compExt ε₁' ε₂' ∧ MultiRed ε₁ ε₁' ∧ MultiRed ε₂ ε₂' := by
  induction h with
  | refl => exact ⟨ε₁, ε₂, rfl, .refl, .refl⟩
  | tail _ hstep ih =>
      rcases ih with ⟨a, b, rfl, ha, hb⟩
      cases hstep with
      | compExt₁ h' => exact ⟨_, b, rfl, ha.tail h', hb⟩
      | compExt₂ h' => exact ⟨a, _, rfl, ha, hb.tail h'⟩

theorem multiRed_quoteNat_inv {n : ℕ} {w : Term ts Kf}
    (h : MultiRed (Term.quoteNat (ts := ts) (Kf := Kf) n) w) : w = Term.quoteNat n := by
  induction n generalizing w with
  | zero => exact multiRed_zero_inv h
  | succ k ih =>
      rcases multiRed_succ_inv h with ⟨n', rfl, hn'⟩
      rw [ih hn']
      rfl

theorem multiRed_quoteTrace_inv {σ₀ σ₁ : ts.State} {τ : FinTrace ts σ₀ σ₁} {w : Term ts Kf}
    (h : MultiRed (Term.quoteTrace (Kf := Kf) τ) w) : w = Term.quoteTrace τ := by
  induction τ generalizing w with
  | nil =>
      rcases multiRed_nil_inv h with ⟨σ', rfl, hσ'⟩
      rw [multiRed_stateConst_inv hσ']
      rfl
  | step τ' e π ih =>
      rcases multiRed_step_inv h with ⟨a, b, c, d, rfl, ha, hb, hc, hd⟩
      rw [multiRed_stateConst_inv ha, ih hb, multiRed_eventConst_inv hc,
        multiRed_stepConst_inv hd]
      rfl

/-! ### Injectivity Theorems Modulo `Conv` -/

theorem sort_conv_inj {s₁ s₂ : UniverseSort}
    (h : Conv (.sort s₁ : Term ts Kf) (.sort s₂)) : s₁ = s₂ := by
  rcases conv_iff_joinable.mp h with ⟨w, h1, h2⟩
  have heq := (multiRed_sort_inv h1).symm.trans (multiRed_sort_inv h2)
  injection heq

theorem pi_conv_inj {A₁ B₁ A₂ B₂ : Term ts Kf}
    (h : Conv (.pi A₁ B₁) (.pi A₂ B₂)) : Conv A₁ A₂ ∧ Conv B₁ B₂ := by
  rcases conv_iff_joinable.mp h with ⟨w, h1, h2⟩
  rcases multiRed_pi_inv h1 with ⟨A₁', B₁', rfl, hA1, hB1⟩
  rcases multiRed_pi_inv h2 with ⟨A₂', B₂', heq, hA2, hB2⟩
  injection heq with hAeq hBeq
  subst hAeq; subst hBeq
  exact ⟨conv_iff_joinable.mpr ⟨_, hA1, hA2⟩, conv_iff_joinable.mpr ⟨_, hB1, hB2⟩⟩

theorem stepTy_conv_inj {σ₁ e σ₂ σ₁' e' σ₂' : Term ts Kf}
    (h : Conv (.stepTy σ₁ e σ₂) (.stepTy σ₁' e' σ₂')) :
    Conv σ₁ σ₁' ∧ Conv e e' ∧ Conv σ₂ σ₂' := by
  rcases conv_iff_joinable.mp h with ⟨w, h1, h2⟩
  rcases multiRed_stepTy_inv h1 with ⟨a1, b1, c1, rfl, ha1, hb1, hc1⟩
  rcases multiRed_stepTy_inv h2 with ⟨a2, b2, c2, heq, ha2, hb2, hc2⟩
  injection heq with ha hb hc
  subst ha; subst hb; subst hc
  exact ⟨conv_iff_joinable.mpr ⟨_, ha1, ha2⟩,
    conv_iff_joinable.mpr ⟨_, hb1, hb2⟩,
    conv_iff_joinable.mpr ⟨_, hc1, hc2⟩⟩

theorem finTraceTy_conv_inj {σ₀ σ₁ σ₀' σ₁' : Term ts Kf}
    (h : Conv (.finTraceTy σ₀ σ₁) (.finTraceTy σ₀' σ₁')) :
    Conv σ₀ σ₀' ∧ Conv σ₁ σ₁' := by
  rcases conv_iff_joinable.mp h with ⟨w, h1, h2⟩
  rcases multiRed_finTraceTy_inv h1 with ⟨a1, b1, rfl, ha1, hb1⟩
  rcases multiRed_finTraceTy_inv h2 with ⟨a2, b2, heq, ha2, hb2⟩
  injection heq with ha hb
  subst ha; subst hb
  exact ⟨conv_iff_joinable.mpr ⟨_, ha1, ha2⟩, conv_iff_joinable.mpr ⟨_, hb1, hb2⟩⟩

theorem extTy_conv_inj {τ₁ τ₂ τ₁' τ₂' : Term ts Kf}
    (h : Conv (.extTy τ₁ τ₂) (.extTy τ₁' τ₂')) :
    Conv τ₁ τ₁' ∧ Conv τ₂ τ₂' := by
  rcases conv_iff_joinable.mp h with ⟨w, h1, h2⟩
  rcases multiRed_extTy_inv h1 with ⟨a1, b1, rfl, ha1, hb1⟩
  rcases multiRed_extTy_inv h2 with ⟨a2, b2, heq, ha2, hb2⟩
  injection heq with ha hb
  subst ha; subst hb
  exact ⟨conv_iff_joinable.mpr ⟨_, ha1, ha2⟩, conv_iff_joinable.mpr ⟨_, hb1, hb2⟩⟩

theorem knowTy_conv_inj {τ τ' : Term ts Kf}
    (h : Conv (.knowTy τ) (.knowTy τ')) : Conv τ τ' := by
  rcases conv_iff_joinable.mp h with ⟨w, h1, h2⟩
  rcases multiRed_knowTy_inv h1 with ⟨a1, rfl, ha1⟩
  rcases multiRed_knowTy_inv h2 with ⟨a2, heq, ha2⟩
  injection heq with ha
  subst ha
  exact conv_iff_joinable.mpr ⟨_, ha1, ha2⟩

theorem stateConst_conv_inj {σ₁ σ₂ : ts.State}
    (h : Conv (.stateConst σ₁ : Term ts Kf) (.stateConst σ₂)) : σ₁ = σ₂ := by
  rcases conv_iff_joinable.mp h with ⟨w, h1, h2⟩
  have heq := (multiRed_stateConst_inv h1).symm.trans (multiRed_stateConst_inv h2)
  injection heq

theorem eventConst_conv_inj {e₁ e₂ : ts.Event}
    (h : Conv (.eventConst e₁ : Term ts Kf) (.eventConst e₂)) : e₁ = e₂ := by
  rcases conv_iff_joinable.mp h with ⟨w, h1, h2⟩
  have heq := (multiRed_eventConst_inv h1).symm.trans (multiRed_eventConst_inv h2)
  injection heq

theorem stepConst_conv_inj {σ₁ σ₂ σ₁' σ₂' : ts.State} {e e' : ts.Event}
    {π₁ : ts.Step σ₁ e σ₂} {π₂ : ts.Step σ₁' e' σ₂'}
    (h : Conv (.stepConst π₁ : Term ts Kf) (.stepConst π₂)) :
    σ₁ = σ₁' ∧ σ₂ = σ₂' ∧ e = e' ∧ HEq π₁ π₂ := by
  rcases conv_iff_joinable.mp h with ⟨w, h1, h2⟩
  have heq := (multiRed_stepConst_inv h1).symm.trans (multiRed_stepConst_inv h2)
  cases heq
  exact ⟨rfl, rfl, rfl, HEq.rfl⟩

theorem quoteNat_conv_inj {m n : ℕ}
    (h : Conv (Term.quoteNat (ts := ts) (Kf := Kf) m) (Term.quoteNat n)) : m = n := by
  rcases conv_iff_joinable.mp h with ⟨w, h1, h2⟩
  exact Term.quoteNat_injective ((multiRed_quoteNat_inv h1).symm.trans (multiRed_quoteNat_inv h2))

theorem quoteTrace_conv_inj_sigma {σ₀ σ₁ σ₀' σ₁' : ts.State}
    {τ₁ : FinTrace ts σ₀ σ₁} {τ₂ : FinTrace ts σ₀' σ₁'}
    (h : Conv (Term.quoteTrace (Kf := Kf) τ₁) (Term.quoteTrace τ₂)) :
    (⟨σ₀, σ₁, τ₁⟩ : FiniteTraceCat ts) = ⟨σ₀', σ₁', τ₂⟩ := by
  rcases conv_iff_joinable.mp h with ⟨w, h1, h2⟩
  exact Term.quoteTrace_injective_sigma τ₁ τ₂
    ((multiRed_quoteTrace_inv h1).symm.trans (multiRed_quoteTrace_inv h2))

theorem quoteTrace_conv_inj {σ₀ σ₁ : ts.State} {τ₁ τ₂ : FinTrace ts σ₀ σ₁}
    (h : Conv (Term.quoteTrace (Kf := Kf) τ₁) (Term.quoteTrace τ₂)) : τ₁ = τ₂ := by
  have heq := quoteTrace_conv_inj_sigma h
  cases heq
  rfl

theorem knowConst_conv_inj {τ₁ τ₂ : FiniteTraceCat ts}
    {k₁ : Kf.obj (op τ₁)} {k₂ : Kf.obj (op τ₂)}
    (h : Conv (.knowConst k₁ : Term ts Kf) (.knowConst k₂)) :
    τ₁ = τ₂ ∧ HEq k₁ k₂ := by
  rcases conv_iff_joinable.mp h with ⟨w, h1, h2⟩
  have heq := (multiRed_knowConst_inv h1).symm.trans (multiRed_knowConst_inv h2)
  cases heq
  exact ⟨rfl, HEq.rfl⟩

end Reduction

end Papers.arxiv_2604_22530
