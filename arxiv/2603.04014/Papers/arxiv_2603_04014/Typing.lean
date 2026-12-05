module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herman Geuvers, "Non-Derivability Results
   in Polymorphic Dependent Type Theory", arXiv:2603.04014 (v1), https://arxiv.org/abs/2603.04014,
   DOI: https://doi.org/10.4204/EPTCS.441.9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_04014.Syntax

/-!
# Typing Rules, Metatheory, and Syntactic Classification of $\lambda P2$

This module formalizes the typing contexts, judgements, renaming and substitution admissibility,
inversion (generation) lemmas, type correctness, context conversion, subject reduction, and
syntactic classification of second-order dependent type theory $\lambda P2$ under standard Lean
axioms, following Section 2 of Herman Geuvers, *Non-Derivability Results in Polymorphic Dependent
Type Theory* (`arXiv:2603.04014`, v1; EPTCS 441, 2026, pp. 148–165).

All declarations reside in `namespace Papers.arxiv_2603_04014.LambdaP2`.

## Main declarations

* `LambdaP2.Ctx`, `LambdaP2.WfCtx`, `LambdaP2.lookupTerm`, `LambdaP2.lookupCtor`,
  `LambdaP2.HasType`: contexts and typing derivations for $\lambda P2$.
* `LambdaP2.HasType.ren`, `LambdaP2.HasType.subst`, `LambdaP2.HasType.substT0`,
  `LambdaP2.HasType.substC0`, `LambdaP2.HasType.type_correct`, `LambdaP2.HasType.ctx_conv`,
  `LambdaP2.HasType.subject_reduction`, `LambdaP2.HasType.subject_reduction_multi`:
  substitution, inversion, context conversion, and subject reduction.
* `LambdaP2.HasType.kind_shape`, `LambdaP2.HasType.headClass_kind`,
  `LambdaP2.HasType.headClass_ctor`, `LambdaP2.HasType.headClass_term`:
  structural kind characterization and syntactic classification.
* `LambdaP2.LiteralPrintedHasType`, `LambdaP2.not_literalPrintedHasType_tvar`: formal check of the
  typographical slip in the printed `(var)` and `(weak)` rules of `arXiv:2603.04014` (v1).

## Source correspondence

- `arXiv:2603.04014` (v1), Section 2 (`SBpaper.tex`, lines 488–544):
  `LambdaP2.Ctx`, `LambdaP2.HasType`, `LambdaP2.WfCtx`, `LambdaP2.HasType.subject_reduction`.
- `arXiv:2603.04014` (v1), Section 2 (`SBpaper.tex`, lines 555–590):
  `LambdaP2.HasType.kind_shape`, `LambdaP2.HasType.headClass_kind`,
  `LambdaP2.HasType.headClass_ctor`, `LambdaP2.HasType.headClass_term`.

## Formalization notes

In `arXiv:2603.04014` (v1, Section 2, `SBpaper.tex`, lines 500–510), the printed `(var)` rule
repeats the weakening conclusion $\Gamma, v : T \vdash M : U$ instead of
$\Gamma, v : T \vdash v : T$, and the printed `(weak)` rule repeats $\Gamma, v : T \vdash M : U$
as its own first premise instead of $\Gamma \vdash M : U$. Under the literal printed rules no term
variable can be typed (`LambdaP2.not_literalPrintedHasType_tvar`); `LambdaP2.HasType` uses the
standard Pure Type System `(var)` and `(weak)` rules intended throughout the paper.
-/

@[expose] public section

namespace Papers.arxiv_2603_04014

namespace LambdaP2

section TypingAndMetatheory

open PTerm

/-- A $\lambda P2$ typing context, listing declarations from most recent to oldest. -/
abbrev Ctx := List (VarSort × PTerm)

/-- Looks up term variable index `n` in context `Γ`, shifted into the scope of `Γ`. -/
def lookupTerm : Ctx → ℕ → Option PTerm
  | [], _ => none
  | (.term, T) :: _, 0 => some (shiftT1 T)
  | (.term, _) :: Γ, n + 1 => (lookupTerm Γ n).map shiftT1
  | (.ctor, _) :: Γ, n => (lookupTerm Γ n).map shiftC1

/-- Looks up constructor variable index `n` in context `Γ`, shifted into the scope of `Γ`. -/
def lookupCtor : Ctx → ℕ → Option PTerm
  | [], _ => none
  | (.ctor, A) :: _, 0 => some (shiftC1 A)
  | (.ctor, _) :: Γ, n + 1 => (lookupCtor Γ n).map shiftC1
  | (.term, _) :: Γ, n => (lookupCtor Γ n).map shiftT1

@[simp, grind =] theorem lookupTerm_nil (n : ℕ) : lookupTerm [] n = none := rfl
@[simp, grind =] theorem lookupTerm_cons_term_zero (T : PTerm) (Γ : Ctx) :
    lookupTerm ((.term, T) :: Γ) 0 = some (shiftT1 T) := rfl
@[simp, grind =] theorem lookupTerm_cons_term_succ (T : PTerm) (Γ : Ctx) (n : ℕ) :
    lookupTerm ((.term, T) :: Γ) (n + 1) = (lookupTerm Γ n).map shiftT1 := rfl
@[simp, grind =] theorem lookupTerm_cons_ctor (A : PTerm) (Γ : Ctx) (n : ℕ) :
    lookupTerm ((.ctor, A) :: Γ) n = (lookupTerm Γ n).map shiftC1 := rfl
@[simp, grind =] theorem lookupCtor_nil (n : ℕ) : lookupCtor [] n = none := rfl
@[simp, grind =] theorem lookupCtor_cons_ctor_zero (A : PTerm) (Γ : Ctx) :
    lookupCtor ((.ctor, A) :: Γ) 0 = some (shiftC1 A) := rfl
@[simp, grind =] theorem lookupCtor_cons_ctor_succ (A : PTerm) (Γ : Ctx) (n : ℕ) :
    lookupCtor ((.ctor, A) :: Γ) (n + 1) = (lookupCtor Γ n).map shiftC1 := rfl
@[simp, grind =] theorem lookupCtor_cons_term (T : PTerm) (Γ : Ctx) (n : ℕ) :
    lookupCtor ((.term, T) :: Γ) n = (lookupCtor Γ n).map shiftT1 := rfl

/-- Typing judgement `Γ ⊢ M : T` of second-order dependent type theory $\lambda P2$. -/
inductive HasType : Ctx → PTerm → PTerm → Prop
  | ax : HasType [] .star .box
  | varTerm {Γ : Ctx} {T : PTerm} :
      HasType Γ T .star → HasType ((.term, T) :: Γ) (.tvar 0) (shiftT1 T)
  | varCtor {Γ : Ctx} {A : PTerm} :
      HasType Γ A .box → HasType ((.ctor, A) :: Γ) (.cvar 0) (shiftC1 A)
  | weakTerm {Γ : Ctx} {M U T : PTerm} :
      HasType Γ M U → HasType Γ T .star → HasType ((.term, T) :: Γ) (shiftT1 M) (shiftT1 U)
  | weakCtor {Γ : Ctx} {M U A : PTerm} :
      HasType Γ M U → HasType Γ A .box → HasType ((.ctor, A) :: Γ) (shiftC1 M) (shiftC1 U)
  | conv {Γ : Ctx} {M T U s : PTerm} :
      HasType Γ M T → HasType Γ U s → IsSort s → BetaConv T U → HasType Γ M U
  | piTT {Γ : Ctx} {U T : PTerm} :
      HasType Γ U .star → HasType ((.term, U) :: Γ) T .star → HasType Γ (.pi .term U T) .star
  | piTK {Γ : Ctx} {U T : PTerm} :
      HasType Γ U .star → HasType ((.term, U) :: Γ) T .box → HasType Γ (.pi .term U T) .box
  | piCT {Γ : Ctx} {U T : PTerm} :
      HasType Γ U .box → HasType ((.ctor, U) :: Γ) T .star → HasType Γ (.pi .ctor U T) .star
  | lamTerm {Γ : Ctx} {U T b s : PTerm} :
      HasType Γ (.pi .term U T) s → IsSort s → HasType ((.term, U) :: Γ) b T →
      HasType Γ (.lam .term U b) (.pi .term U T)
  | lamCtor {Γ : Ctx} {U T b s : PTerm} :
      HasType Γ (.pi .ctor U T) s → IsSort s → HasType ((.ctor, U) :: Γ) b T →
      HasType Γ (.lam .ctor U b) (.pi .ctor U T)
  | appTerm {Γ : Ctx} {f U T a : PTerm} :
      HasType Γ f (.pi .term U T) → HasType Γ a U → HasType Γ (.app f a) (substT0 a T)
  | appCtor {Γ : Ctx} {f U T P : PTerm} :
      HasType Γ f (.pi .ctor U T) → HasType Γ P U → HasType Γ (.app f P) (substC0 P T)

/-- Well-formedness of a $\lambda P2$ typing context. -/
inductive WfCtx : Ctx → Prop
  | nil : WfCtx []
  | consTerm {Γ : Ctx} {T : PTerm} : HasType Γ T .star → WfCtx ((.term, T) :: Γ)
  | consCtor {Γ : Ctx} {A : PTerm} : HasType Γ A .box → WfCtx ((.ctor, A) :: Γ)

/-- Every derivable typing judgement has a well-formed context. -/
theorem HasType.wfCtx {Γ : Ctx} {M T : PTerm} (h : HasType Γ M T) : WfCtx Γ := by
  induction h with
  | ax => exact .nil | varTerm hT | weakTerm _ hT => exact .consTerm hT
  | varCtor hA | weakCtor _ hA => exact .consCtor hA
  | conv _ _ _ _ ih _ | piTT _ _ ih _ | piTK _ _ ih _ | piCT _ _ ih _
  | lamTerm _ _ _ ih _ | lamCtor _ _ _ ih _ | appTerm _ _ ih _ | appCtor _ _ ih _ => exact ih

/-- In every well-formed context, $\star : \mathsf{Kind}$ is derivable. -/
theorem WfCtx.hasType_star {Γ : Ctx} (hΓ : WfCtx Γ) : HasType Γ .star .box := by
  induction Γ with
  | nil => exact .ax
  | cons _ _ ih =>
    cases hΓ with
    | consTerm hT => exact .weakTerm (ih hT.wfCtx) hT
    | consCtor hA => exact .weakCtor (ih hA.wfCtx) hA

/-- Any term variable in a well-formed context is well-typed with its looked-up type. -/
theorem HasType.var_lookupTerm {Γ : Ctx} {n : ℕ} {T : PTerm} (hΓ : WfCtx Γ)
    (h : lookupTerm Γ n = some T) : HasType Γ (.tvar n) T := by
  induction Γ generalizing n T with
  | nil => simp only [lookupTerm_nil] at h; cases h
  | cons _ _ ih =>
    cases hΓ with
    | consTerm hU =>
      cases n with
      | zero =>
        simp only [lookupTerm_cons_term_zero, Option.some.injEq] at h; subst h; exact .varTerm hU
      | succ k =>
        simp only [lookupTerm_cons_term_succ, Option.map_eq_some_iff] at h
        rcases h with ⟨_, hlook, rfl⟩; exact .weakTerm (ih hU.wfCtx hlook) hU
    | consCtor hA =>
      simp only [lookupTerm_cons_ctor, Option.map_eq_some_iff] at h
      rcases h with ⟨_, hlook, rfl⟩; exact .weakCtor (ih hA.wfCtx hlook) hA

/-- Any constructor variable in a well-formed context is well-typed with its looked-up kind. -/
theorem HasType.var_lookupCtor {Γ : Ctx} {n : ℕ} {A : PTerm} (hΓ : WfCtx Γ)
    (h : lookupCtor Γ n = some A) : HasType Γ (.cvar n) A := by
  induction Γ generalizing n A with
  | nil => simp only [lookupCtor_nil] at h; cases h
  | cons _ _ ih =>
    cases hΓ with
    | consCtor hU =>
      cases n with
      | zero =>
        simp only [lookupCtor_cons_ctor_zero, Option.some.injEq] at h; subst h; exact .varCtor hU
      | succ k =>
        simp only [lookupCtor_cons_ctor_succ, Option.map_eq_some_iff] at h
        rcases h with ⟨_, hlook, rfl⟩; exact .weakCtor (ih hU.wfCtx hlook) hU
    | consTerm hT =>
      simp only [lookupCtor_cons_term, Option.map_eq_some_iff] at h
      rcases h with ⟨_, hlook, rfl⟩; exact .weakTerm (ih hT.wfCtx hlook) hT

private lemma isSort_ren {ft fc : ℕ → ℕ} {s : PTerm} (hs : IsSort s) : IsSort (s.ren ft fc) := by
  rcases hs with rfl | rfl <;> simp only [ren_star, ren_box, isSort_star, isSort_box]

private lemma isSort_subst {σt σc : ℕ → PTerm} {s : PTerm} (hs : IsSort s) :
    IsSort (s.subst σt σc) := by
  rcases hs with rfl | rfl <;> simp only [subst_star, subst_box, isSort_star, isSort_box]

private lemma ren_extend_term {Γ Δ : Ctx} {ft fc : ℕ → ℕ} {U : PTerm}
    (ht : ∀ n W, lookupTerm Γ n = some W → lookupTerm Δ (ft n) = some (W.ren ft fc))
    (hc : ∀ n A, lookupCtor Γ n = some A → lookupCtor Δ (fc n) = some (A.ren ft fc)) :
    (∀ n W, lookupTerm ((.term, U) :: Γ) n = some W →
      lookupTerm ((.term, U.ren ft fc) :: Δ) (liftRen ft n) = some (W.ren (liftRen ft) fc)) ∧
    (∀ n A, lookupCtor ((.term, U) :: Γ) n = some A →
      lookupCtor ((.term, U.ren ft fc) :: Δ) (fc n) = some (A.ren (liftRen ft) fc)) := by
  refine ⟨fun n W hlook ↦ ?_, fun n A hlook ↦ ?_⟩
  · cases n with
    | zero =>
      simp only [lookupTerm_cons_term_zero, Option.some.injEq] at hlook; subst hlook
      simp only [liftRen_zero, lookupTerm_cons_term_zero, shiftT1_def, ren_comp]; rfl
    | succ k =>
      simp only [lookupTerm_cons_term_succ, Option.map_eq_some_iff] at hlook
      rcases hlook with ⟨W₀, hk, rfl⟩
      simp only [liftRen_succ, lookupTerm_cons_term_succ, ht k W₀ hk, Option.map_some,
        shiftT1_def, ren_comp]; rfl
  · simp only [lookupCtor_cons_term, Option.map_eq_some_iff] at hlook
    rcases hlook with ⟨A₀, hk, rfl⟩
    simp only [lookupCtor_cons_term, hc n A₀ hk, Option.map_some, shiftT1_def, ren_comp]; rfl

private lemma ren_extend_ctor {Γ Δ : Ctx} {ft fc : ℕ → ℕ} {U : PTerm}
    (ht : ∀ n W, lookupTerm Γ n = some W → lookupTerm Δ (ft n) = some (W.ren ft fc))
    (hc : ∀ n A, lookupCtor Γ n = some A → lookupCtor Δ (fc n) = some (A.ren ft fc)) :
    (∀ n W, lookupTerm ((.ctor, U) :: Γ) n = some W →
      lookupTerm ((.ctor, U.ren ft fc) :: Δ) (ft n) = some (W.ren ft (liftRen fc))) ∧
    (∀ n A, lookupCtor ((.ctor, U) :: Γ) n = some A →
      lookupCtor ((.ctor, U.ren ft fc) :: Δ) (liftRen fc n) = some (A.ren ft (liftRen fc))) := by
  refine ⟨fun n W hlook ↦ ?_, fun n A hlook ↦ ?_⟩
  · simp only [lookupTerm_cons_ctor, Option.map_eq_some_iff] at hlook
    rcases hlook with ⟨W₀, hk, rfl⟩
    simp only [lookupTerm_cons_ctor, ht n W₀ hk, Option.map_some, shiftC1_def, ren_comp]; rfl
  · cases n with
    | zero =>
      simp only [lookupCtor_cons_ctor_zero, Option.some.injEq] at hlook; subst hlook
      simp only [liftRen_zero, lookupCtor_cons_ctor_zero, shiftC1_def, ren_comp]; rfl
    | succ k =>
      simp only [lookupCtor_cons_ctor_succ, Option.map_eq_some_iff] at hlook
      rcases hlook with ⟨A₀, hk, rfl⟩
      simp only [liftRen_succ, lookupCtor_cons_ctor_succ, hc k A₀ hk, Option.map_some,
        shiftC1_def, ren_comp]; rfl

private def RenCtxProp : Ctx → Prop
  | [] => True
  | (.term, U) :: Γ' => ∀ {Δ : Ctx} {ft fc : ℕ → ℕ}, WfCtx Δ →
      (∀ n W, lookupTerm Γ' n = some W → lookupTerm Δ (ft n) = some (W.ren ft fc)) →
      (∀ n A, lookupCtor Γ' n = some A → lookupCtor Δ (fc n) = some (A.ren ft fc)) →
      HasType Δ (U.ren ft fc) .star
  | (.ctor, A) :: Γ' => ∀ {Δ : Ctx} {ft fc : ℕ → ℕ}, WfCtx Δ →
      (∀ n W, lookupTerm Γ' n = some W → lookupTerm Δ (ft n) = some (W.ren ft fc)) →
      (∀ n B, lookupCtor Γ' n = some B → lookupCtor Δ (fc n) = some (B.ren ft fc)) →
      HasType Δ (A.ren ft fc) .box

private lemma hasType_ren_aux {Γ : Ctx} {M T : PTerm} (h : HasType Γ M T) :
    RenCtxProp Γ ∧
    (∀ {Δ : Ctx} {ft fc : ℕ → ℕ}, WfCtx Δ →
      (∀ n U, lookupTerm Γ n = some U → lookupTerm Δ (ft n) = some (U.ren ft fc)) →
      (∀ n A, lookupCtor Γ n = some A → lookupCtor Δ (fc n) = some (A.ren ft fc)) →
      HasType Δ (M.ren ft fc) (T.ren ft fc)) := by
  induction h with
  | ax => exact ⟨trivial, fun hΔ _ _ ↦ hΔ.hasType_star⟩
  | @varTerm _ T₀ _ ih =>
    exact ⟨fun hΔ ht hc ↦ ih.2 hΔ ht hc,
      fun hΔ ht _ ↦ HasType.var_lookupTerm hΔ (ht 0 (shiftT1 T₀) rfl)⟩
  | @varCtor _ A₀ _ ih =>
    exact ⟨fun hΔ ht hc ↦ ih.2 hΔ ht hc,
      fun hΔ _ hc ↦ HasType.var_lookupCtor hΔ (hc 0 (shiftC1 A₀) rfl)⟩
  | weakTerm _ _ ihM ihT =>
    refine ⟨fun hΔ ht hc ↦ ihT.2 hΔ ht hc, fun hΔ ht hc ↦ ?_⟩
    simp only [shiftT1_def, ren_comp]
    refine ihM.2 hΔ (fun n U hlook ↦ ?_) (fun n A hlook ↦ ?_)
    · simpa only [shiftT1_def, ren_comp, Function.comp_apply] using
        ht (n + 1) (shiftT1 U) (by simp only [lookupTerm_cons_term_succ, hlook]; rfl)
    · simpa only [shiftT1_def, ren_comp, Function.comp_apply, id_eq] using
        hc n (shiftT1 A) (by simp only [lookupCtor_cons_term, hlook]; rfl)
  | weakCtor _ _ ihM ihA =>
    refine ⟨fun hΔ ht hc ↦ ihA.2 hΔ ht hc, fun hΔ ht hc ↦ ?_⟩
    simp only [shiftC1_def, ren_comp]
    refine ihM.2 hΔ (fun n U hlook ↦ ?_) (fun n A' hlook ↦ ?_)
    · simpa only [shiftC1_def, ren_comp, Function.comp_apply, id_eq] using
        ht n (shiftC1 U) (by simp only [lookupTerm_cons_ctor, hlook]; rfl)
    · simpa only [shiftC1_def, ren_comp, Function.comp_apply] using
        hc (n + 1) (shiftC1 A') (by simp only [lookupCtor_cons_ctor_succ, hlook]; rfl)
  | conv _ _ hs hconv ihM ihU =>
    exact ⟨ihM.1, fun hΔ ht hc ↦ .conv (ihM.2 hΔ ht hc) (ihU.2 hΔ ht hc) (isSort_ren hs)
      (hconv.ren _ _)⟩
  | piTT _ _ ihU ihT =>
    refine ⟨ihU.1, fun hΔ ht hc ↦ ?_⟩
    have hU' := ihU.2 hΔ ht hc; rcases ren_extend_term ht hc with ⟨ht', hc'⟩
    exact .piTT hU' (ihT.2 (.consTerm hU') ht' hc')
  | piTK _ _ ihU ihT =>
    refine ⟨ihU.1, fun hΔ ht hc ↦ ?_⟩
    have hU' := ihU.2 hΔ ht hc; rcases ren_extend_term ht hc with ⟨ht', hc'⟩
    exact .piTK hU' (ihT.2 (.consTerm hU') ht' hc')
  | piCT _ _ ihU ihT =>
    refine ⟨ihU.1, fun hΔ ht hc ↦ ?_⟩
    have hU' := ihU.2 hΔ ht hc; rcases ren_extend_ctor ht hc with ⟨ht', hc'⟩
    exact .piCT hU' (ihT.2 (.consCtor hU') ht' hc')
  | @lamTerm _ _ _ _ _ _ hs _ ihPi ihb =>
    refine ⟨ihPi.1, fun hΔ ht hc ↦ ?_⟩
    rcases ren_extend_term ht hc with ⟨ht', hc'⟩
    exact .lamTerm (ihPi.2 hΔ ht hc) (isSort_ren hs) (ihb.2 (.consTerm (ihb.1 hΔ ht hc)) ht' hc')
  | @lamCtor _ _ _ _ _ _ hs _ ihPi ihb =>
    refine ⟨ihPi.1, fun hΔ ht hc ↦ ?_⟩
    rcases ren_extend_ctor ht hc with ⟨ht', hc'⟩
    exact .lamCtor (ihPi.2 hΔ ht hc) (isSort_ren hs) (ihb.2 (.consCtor (ihb.1 hΔ ht hc)) ht' hc')
  | appTerm _ _ ihf iha =>
    exact ⟨ihf.1, fun hΔ ht hc ↦ by
      rw [ren_substT0]; exact .appTerm (ihf.2 hΔ ht hc) (iha.2 hΔ ht hc)⟩
  | appCtor _ _ ihf ihP =>
    exact ⟨ihf.1, fun hΔ ht hc ↦ by
      rw [ren_substC0]; exact .appCtor (ihf.2 hΔ ht hc) (ihP.2 hΔ ht hc)⟩

/-- General simultaneous renaming admissibility for `HasType`. -/
theorem HasType.ren {Γ Δ : Ctx} {ft fc : ℕ → ℕ} {M T : PTerm}
    (h : HasType Γ M T) (hΔ : WfCtx Δ)
    (ht : ∀ n U, lookupTerm Γ n = some U → lookupTerm Δ (ft n) = some (U.ren ft fc))
    (hc : ∀ n A, lookupCtor Γ n = some A → lookupCtor Δ (fc n) = some (A.ren ft fc)) :
    HasType Δ (M.ren ft fc) (T.ren ft fc) :=
  (hasType_ren_aux h).2 hΔ ht hc

private lemma subst_extend_term {Γ Δ : Ctx} {σt σc : ℕ → PTerm} {U : PTerm}
    (hU : HasType Δ (U.subst σt σc) .star)
    (ht : ∀ n W, lookupTerm Γ n = some W → HasType Δ (σt n) (W.subst σt σc))
    (hc : ∀ n A, lookupCtor Γ n = some A → HasType Δ (σc n) (A.subst σt σc)) :
    (∀ n W, lookupTerm ((.term, U) :: Γ) n = some W →
      HasType ((.term, U.subst σt σc) :: Δ) (liftSubstT σt n)
        (W.subst (liftSubstT σt) (fun k ↦ (σc k).shiftT1))) ∧
    (∀ n A, lookupCtor ((.term, U) :: Γ) n = some A →
      HasType ((.term, U.subst σt σc) :: Δ) ((σc n).shiftT1)
        (A.subst (liftSubstT σt) (fun k ↦ (σc k).shiftT1))) := by
  have hsh : ∀ X : PTerm, (shiftT1 X).subst (liftSubstT σt) (fun k ↦ (σc k).shiftT1) =
      (X.subst σt σc).shiftT1 := fun X ↦ by simp only [shiftT1_def, subst_ren, ren_subst]; rfl
  refine ⟨fun n W hlook ↦ ?_, fun n A hlook ↦ ?_⟩
  · cases n with
    | zero =>
      simp only [lookupTerm_cons_term_zero, Option.some.injEq] at hlook; subst hlook
      rw [liftSubstT_zero, hsh]; exact .varTerm hU
    | succ k =>
      simp only [lookupTerm_cons_term_succ, Option.map_eq_some_iff] at hlook
      rcases hlook with ⟨W₀, hk, rfl⟩; rw [liftSubstT_succ, hsh]; exact .weakTerm (ht k W₀ hk) hU
  · simp only [lookupCtor_cons_term, Option.map_eq_some_iff] at hlook
    rcases hlook with ⟨A₀, hk, rfl⟩; rw [hsh]; exact .weakTerm (hc n A₀ hk) hU

private lemma subst_extend_ctor {Γ Δ : Ctx} {σt σc : ℕ → PTerm} {U : PTerm}
    (hU : HasType Δ (U.subst σt σc) .box)
    (ht : ∀ n W, lookupTerm Γ n = some W → HasType Δ (σt n) (W.subst σt σc))
    (hc : ∀ n A, lookupCtor Γ n = some A → HasType Δ (σc n) (A.subst σt σc)) :
    (∀ n W, lookupTerm ((.ctor, U) :: Γ) n = some W →
      HasType ((.ctor, U.subst σt σc) :: Δ) ((σt n).shiftC1)
        (W.subst (fun k ↦ (σt k).shiftC1) (liftSubstC σc))) ∧
    (∀ n A, lookupCtor ((.ctor, U) :: Γ) n = some A →
      HasType ((.ctor, U.subst σt σc) :: Δ) (liftSubstC σc n)
        (A.subst (fun k ↦ (σt k).shiftC1) (liftSubstC σc))) := by
  have hsh : ∀ X : PTerm, (shiftC1 X).subst (fun k ↦ (σt k).shiftC1) (liftSubstC σc) =
      (X.subst σt σc).shiftC1 := fun X ↦ by simp only [shiftC1_def, subst_ren, ren_subst]; rfl
  refine ⟨fun n W hlook ↦ ?_, fun n A hlook ↦ ?_⟩
  · simp only [lookupTerm_cons_ctor, Option.map_eq_some_iff] at hlook
    rcases hlook with ⟨W₀, hk, rfl⟩; rw [hsh]; exact .weakCtor (ht n W₀ hk) hU
  · cases n with
    | zero =>
      simp only [lookupCtor_cons_ctor_zero, Option.some.injEq] at hlook; subst hlook
      rw [liftSubstC_zero, hsh]; exact .varCtor hU
    | succ k =>
      simp only [lookupCtor_cons_ctor_succ, Option.map_eq_some_iff] at hlook
      rcases hlook with ⟨A₀, hk, rfl⟩; rw [liftSubstC_succ, hsh]; exact .weakCtor (hc k A₀ hk) hU

private def SubstCtxProp : Ctx → Prop
  | [] => True
  | (.term, U) :: Γ' => ∀ {Δ : Ctx} {σt σc : ℕ → PTerm}, WfCtx Δ →
      (∀ n W, lookupTerm Γ' n = some W → HasType Δ (σt n) (W.subst σt σc)) →
      (∀ n A, lookupCtor Γ' n = some A → HasType Δ (σc n) (A.subst σt σc)) →
      HasType Δ (U.subst σt σc) .star
  | (.ctor, A) :: Γ' => ∀ {Δ : Ctx} {σt σc : ℕ → PTerm}, WfCtx Δ →
      (∀ n W, lookupTerm Γ' n = some W → HasType Δ (σt n) (W.subst σt σc)) →
      (∀ n B, lookupCtor Γ' n = some B → HasType Δ (σc n) (B.subst σt σc)) →
      HasType Δ (A.subst σt σc) .box

private lemma hasType_subst_aux {Γ : Ctx} {M T : PTerm} (h : HasType Γ M T) :
    SubstCtxProp Γ ∧
    (∀ {Δ : Ctx} {σt σc : ℕ → PTerm}, WfCtx Δ →
      (∀ n U, lookupTerm Γ n = some U → HasType Δ (σt n) (U.subst σt σc)) →
      (∀ n A, lookupCtor Γ n = some A → HasType Δ (σc n) (A.subst σt σc)) →
      HasType Δ (M.subst σt σc) (T.subst σt σc)) := by
  induction h with
  | ax => exact ⟨trivial, fun hΔ _ _ ↦ hΔ.hasType_star⟩
  | @varTerm _ T₀ _ ih => exact ⟨fun hΔ ht hc ↦ ih.2 hΔ ht hc, fun _ ht _ ↦ ht 0 (shiftT1 T₀) rfl⟩
  | @varCtor _ A₀ _ ih => exact ⟨fun hΔ ht hc ↦ ih.2 hΔ ht hc, fun _ _ hc ↦ hc 0 (shiftC1 A₀) rfl⟩
  | weakTerm _ _ ihM ihT =>
    refine ⟨fun hΔ ht hc ↦ ihT.2 hΔ ht hc, fun hΔ ht hc ↦ ?_⟩
    simp only [shiftT1_def, subst_ren]
    refine ihM.2 hΔ (fun n U hlook ↦ ?_) (fun n A hlook ↦ ?_)
    · simpa only [shiftT1_def, subst_ren, Function.comp_apply] using
        ht (n + 1) (shiftT1 U) (by simp only [lookupTerm_cons_term_succ, hlook]; rfl)
    · simpa only [shiftT1_def, subst_ren, Function.comp_apply, id_eq] using
        hc n (shiftT1 A) (by simp only [lookupCtor_cons_term, hlook]; rfl)
  | weakCtor _ _ ihM ihA =>
    refine ⟨fun hΔ ht hc ↦ ihA.2 hΔ ht hc, fun hΔ ht hc ↦ ?_⟩
    simp only [shiftC1_def, subst_ren]
    refine ihM.2 hΔ (fun n U hlook ↦ ?_) (fun n A' hlook ↦ ?_)
    · simpa only [shiftC1_def, subst_ren, Function.comp_apply, id_eq] using
        ht n (shiftC1 U) (by simp only [lookupTerm_cons_ctor, hlook]; rfl)
    · simpa only [shiftC1_def, subst_ren, Function.comp_apply] using
        hc (n + 1) (shiftC1 A') (by simp only [lookupCtor_cons_ctor_succ, hlook]; rfl)
  | conv _ _ hs hconv ihM ihU =>
    exact ⟨ihM.1, fun hΔ ht hc ↦ .conv (ihM.2 hΔ ht hc) (ihU.2 hΔ ht hc) (isSort_subst hs)
      (hconv.subst (fun _ ↦ .refl _) (fun _ ↦ .refl _))⟩
  | piTT _ _ ihU ihT =>
    refine ⟨ihU.1, fun hΔ ht hc ↦ ?_⟩
    have hU' := ihU.2 hΔ ht hc; rcases subst_extend_term hU' ht hc with ⟨ht', hc'⟩
    exact .piTT hU' (ihT.2 (.consTerm hU') ht' hc')
  | piTK _ _ ihU ihT =>
    refine ⟨ihU.1, fun hΔ ht hc ↦ ?_⟩
    have hU' := ihU.2 hΔ ht hc; rcases subst_extend_term hU' ht hc with ⟨ht', hc'⟩
    exact .piTK hU' (ihT.2 (.consTerm hU') ht' hc')
  | piCT _ _ ihU ihT =>
    refine ⟨ihU.1, fun hΔ ht hc ↦ ?_⟩
    have hU' := ihU.2 hΔ ht hc; rcases subst_extend_ctor hU' ht hc with ⟨ht', hc'⟩
    exact .piCT hU' (ihT.2 (.consCtor hU') ht' hc')
  | @lamTerm _ _ _ _ _ _ hs _ ihPi ihb =>
    refine ⟨ihPi.1, fun hΔ ht hc ↦ ?_⟩
    have hU' := ihb.1 hΔ ht hc; rcases subst_extend_term hU' ht hc with ⟨ht', hc'⟩
    exact .lamTerm (ihPi.2 hΔ ht hc) (isSort_subst hs) (ihb.2 (.consTerm hU') ht' hc')
  | @lamCtor _ _ _ _ _ _ hs _ ihPi ihb =>
    refine ⟨ihPi.1, fun hΔ ht hc ↦ ?_⟩
    have hU' := ihb.1 hΔ ht hc; rcases subst_extend_ctor hU' ht hc with ⟨ht', hc'⟩
    exact .lamCtor (ihPi.2 hΔ ht hc) (isSort_subst hs) (ihb.2 (.consCtor hU') ht' hc')
  | appTerm _ _ ihf iha =>
    exact ⟨ihf.1, fun hΔ ht hc ↦ by
      rw [subst_substT0]; exact .appTerm (ihf.2 hΔ ht hc) (iha.2 hΔ ht hc)⟩
  | appCtor _ _ ihf ihP =>
    exact ⟨ihf.1, fun hΔ ht hc ↦ by
      rw [subst_substC0]; exact .appCtor (ihf.2 hΔ ht hc) (ihP.2 hΔ ht hc)⟩

/-- General simultaneous parallel substitution lemma for `HasType`. -/
theorem HasType.subst {Γ Δ : Ctx} {σt σc : ℕ → PTerm} {M T : PTerm}
    (h : HasType Γ M T) (hΔ : WfCtx Δ)
    (ht : ∀ n U, lookupTerm Γ n = some U → HasType Δ (σt n) (U.subst σt σc))
    (hc : ∀ n A, lookupCtor Γ n = some A → HasType Δ (σc n) (A.subst σt σc)) :
    HasType Δ (M.subst σt σc) (T.subst σt σc) :=
  (hasType_subst_aux h).2 hΔ ht hc

/-- Single-variable term substitution preserves typing. -/
theorem HasType.substT0 {Γ : Ctx} {U M T a : PTerm}
    (hM : HasType ((.term, U) :: Γ) M T) (ha : HasType Γ a U) :
    HasType Γ (PTerm.substT0 a M) (PTerm.substT0 a T) := by
  refine hM.subst ha.wfCtx (fun n W hlook ↦ ?_) (fun n A hlook ↦ ?_)
  · cases n with
    | zero =>
      simp only [lookupTerm_cons_term_zero, Option.some.injEq] at hlook; subst hlook
      simpa only [substT0Env_zero, ← substT0_def, substT0_shiftT1] using ha
    | succ k =>
      simp only [lookupTerm_cons_term_succ, Option.map_eq_some_iff] at hlook
      rcases hlook with ⟨_, hk, rfl⟩
      simpa only [substT0Env_succ, ← substT0_def, substT0_shiftT1] using
        HasType.var_lookupTerm ha.wfCtx hk
  · simp only [lookupCtor_cons_term, Option.map_eq_some_iff] at hlook
    rcases hlook with ⟨_, hk, rfl⟩
    simpa only [← substT0_def, substT0_shiftT1] using HasType.var_lookupCtor ha.wfCtx hk

/-- Single-variable constructor substitution preserves typing. -/
theorem HasType.substC0 {Γ : Ctx} {A M T P : PTerm}
    (hM : HasType ((.ctor, A) :: Γ) M T) (hP : HasType Γ P A) :
    HasType Γ (PTerm.substC0 P M) (PTerm.substC0 P T) := by
  refine hM.subst hP.wfCtx (fun n W hlook ↦ ?_) (fun n B hlook ↦ ?_)
  · simp only [lookupTerm_cons_ctor, Option.map_eq_some_iff] at hlook
    rcases hlook with ⟨_, hk, rfl⟩
    simpa only [← substC0_def, substC0_shiftC1] using HasType.var_lookupTerm hP.wfCtx hk
  · cases n with
    | zero =>
      simp only [lookupCtor_cons_ctor_zero, Option.some.injEq] at hlook; subst hlook
      simpa only [substC0Env_zero, ← substC0_def, substC0_shiftC1] using hP
    | succ k =>
      simp only [lookupCtor_cons_ctor_succ, Option.map_eq_some_iff] at hlook
      rcases hlook with ⟨_, hk, rfl⟩
      simpa only [substC0Env_succ, ← substC0_def, substC0_shiftC1] using
        HasType.var_lookupCtor hP.wfCtx hk

private lemma shiftT1_eq_star {M : PTerm} (h : shiftT1 M = .star) : M = .star := by
  cases M with | star => rfl | pi vs _ _ | lam vs _ _ => cases vs <;> cases h | _ => cases h
private lemma shiftC1_eq_star {M : PTerm} (h : shiftC1 M = .star) : M = .star := by
  cases M with | star => rfl | pi vs _ _ | lam vs _ _ => cases vs <;> cases h | _ => cases h
private lemma shiftT1_eq_box {M : PTerm} (h : shiftT1 M = .box) : M = .box := by
  cases M with | box => rfl | pi vs _ _ | lam vs _ _ => cases vs <;> cases h | _ => cases h
private lemma shiftC1_eq_box {M : PTerm} (h : shiftC1 M = .box) : M = .box := by
  cases M with | box => rfl | pi vs _ _ | lam vs _ _ => cases vs <;> cases h | _ => cases h
private lemma shiftT1_eq_tvar {M : PTerm} {n : ℕ} (h : shiftT1 M = .tvar n) :
    ∃ k, n = k + 1 ∧ M = .tvar k := by
  cases M with
  | tvar k => simp only [shiftT1_tvar, PTerm.tvar.injEq] at h; exact ⟨k, h.symm, rfl⟩
  | pi vs _ _ | lam vs _ _ => cases vs <;> cases h | _ => cases h
private lemma shiftC1_eq_tvar {M : PTerm} {n : ℕ} (h : shiftC1 M = .tvar n) : M = .tvar n := by
  cases M with
  | tvar k => simp only [shiftC1_tvar, PTerm.tvar.injEq] at h; rw [h]
  | pi vs _ _ | lam vs _ _ => cases vs <;> cases h | _ => cases h
private lemma shiftT1_eq_cvar {M : PTerm} {n : ℕ} (h : shiftT1 M = .cvar n) : M = .cvar n := by
  cases M with
  | cvar k => simp only [shiftT1_cvar, PTerm.cvar.injEq] at h; rw [h]
  | pi vs _ _ | lam vs _ _ => cases vs <;> cases h | _ => cases h
private lemma shiftC1_eq_cvar {M : PTerm} {n : ℕ} (h : shiftC1 M = .cvar n) :
    ∃ k, n = k + 1 ∧ M = .cvar k := by
  cases M with
  | cvar k => simp only [shiftC1_cvar, PTerm.cvar.injEq] at h; exact ⟨k, h.symm, rfl⟩
  | pi vs _ _ | lam vs _ _ => cases vs <;> cases h | _ => cases h
private lemma shiftT1_eq_pi_term {M U T : PTerm} (h : shiftT1 M = .pi .term U T) :
    ∃ U₀ T₀, M = .pi .term U₀ T₀ ∧ U = shiftT1 U₀ ∧ T = T₀.ren (liftRen Nat.succ) id := by
  cases M with
  | pi vs₀ U₀ T₀ => cases vs₀ with
    | term =>
      simp only [shiftT1_def, ren_pi_term, PTerm.pi.injEq] at h
      rcases h with ⟨_, rfl, rfl⟩; exact ⟨U₀, T₀, rfl, rfl, rfl⟩
    | ctor => simp only [shiftT1_def, ren_pi_ctor] at h; cases h
  | lam vs₀ _ _ => cases vs₀ <;> cases h | _ => cases h
private lemma shiftC1_eq_pi_term {M U T : PTerm} (h : shiftC1 M = .pi .term U T) :
    ∃ U₀ T₀, M = .pi .term U₀ T₀ ∧ U = shiftC1 U₀ ∧ T = shiftC1 T₀ := by
  cases M with
  | pi vs₀ U₀ T₀ => cases vs₀ with
    | term =>
      simp only [shiftC1_def, ren_pi_term, liftRen_id, PTerm.pi.injEq] at h
      rcases h with ⟨_, rfl, rfl⟩; exact ⟨U₀, T₀, rfl, rfl, rfl⟩
    | ctor => simp only [shiftC1_def, ren_pi_ctor] at h; cases h
  | lam vs₀ _ _ => cases vs₀ <;> cases h | _ => cases h
private lemma shiftT1_eq_pi_ctor {M U T : PTerm} (h : shiftT1 M = .pi .ctor U T) :
    ∃ U₀ T₀, M = .pi .ctor U₀ T₀ ∧ U = shiftT1 U₀ ∧ T = shiftT1 T₀ := by
  cases M with
  | pi vs₀ U₀ T₀ => cases vs₀ with
    | term => simp only [shiftT1_def, ren_pi_term] at h; cases h
    | ctor =>
      simp only [shiftT1_def, ren_pi_ctor, liftRen_id, PTerm.pi.injEq] at h
      rcases h with ⟨_, rfl, rfl⟩; exact ⟨U₀, T₀, rfl, rfl, rfl⟩
  | lam vs₀ _ _ => cases vs₀ <;> cases h | _ => cases h
private lemma shiftC1_eq_pi_ctor {M U T : PTerm} (h : shiftC1 M = .pi .ctor U T) :
    ∃ U₀ T₀, M = .pi .ctor U₀ T₀ ∧ U = shiftC1 U₀ ∧ T = T₀.ren id (liftRen Nat.succ) := by
  cases M with
  | pi vs₀ U₀ T₀ => cases vs₀ with
    | term => simp only [shiftC1_def, ren_pi_term] at h; cases h
    | ctor =>
      simp only [shiftC1_def, ren_pi_ctor, PTerm.pi.injEq] at h
      rcases h with ⟨_, rfl, rfl⟩; exact ⟨U₀, T₀, rfl, rfl, rfl⟩
  | lam vs₀ _ _ => cases vs₀ <;> cases h | _ => cases h
private lemma shiftT1_eq_lam_term {M U b : PTerm} (h : shiftT1 M = .lam .term U b) :
    ∃ U₀ b₀, M = .lam .term U₀ b₀ ∧ U = shiftT1 U₀ ∧ b = b₀.ren (liftRen Nat.succ) id := by
  cases M with
  | lam vs₀ U₀ b₀ => cases vs₀ with
    | term =>
      simp only [shiftT1_def, ren_lam_term, PTerm.lam.injEq] at h
      rcases h with ⟨_, rfl, rfl⟩; exact ⟨U₀, b₀, rfl, rfl, rfl⟩
    | ctor => simp only [shiftT1_def, ren_lam_ctor] at h; cases h
  | pi vs₀ _ _ => cases vs₀ <;> cases h | _ => cases h
private lemma shiftC1_eq_lam_term {M U b : PTerm} (h : shiftC1 M = .lam .term U b) :
    ∃ U₀ b₀, M = .lam .term U₀ b₀ ∧ U = shiftC1 U₀ ∧ b = shiftC1 b₀ := by
  cases M with
  | lam vs₀ U₀ b₀ => cases vs₀ with
    | term =>
      simp only [shiftC1_def, ren_lam_term, liftRen_id, PTerm.lam.injEq] at h
      rcases h with ⟨_, rfl, rfl⟩; exact ⟨U₀, b₀, rfl, rfl, rfl⟩
    | ctor => simp only [shiftC1_def, ren_lam_ctor] at h; cases h
  | pi vs₀ _ _ => cases vs₀ <;> cases h | _ => cases h
private lemma shiftT1_eq_lam_ctor {M U b : PTerm} (h : shiftT1 M = .lam .ctor U b) :
    ∃ U₀ b₀, M = .lam .ctor U₀ b₀ ∧ U = shiftT1 U₀ ∧ b = shiftT1 b₀ := by
  cases M with
  | lam vs₀ U₀ b₀ => cases vs₀ with
    | term => simp only [shiftT1_def, ren_lam_term] at h; cases h
    | ctor =>
      simp only [shiftT1_def, ren_lam_ctor, liftRen_id, PTerm.lam.injEq] at h
      rcases h with ⟨_, rfl, rfl⟩; exact ⟨U₀, b₀, rfl, rfl, rfl⟩
  | pi vs₀ _ _ => cases vs₀ <;> cases h | _ => cases h
private lemma shiftC1_eq_lam_ctor {M U b : PTerm} (h : shiftC1 M = .lam .ctor U b) :
    ∃ U₀ b₀, M = .lam .ctor U₀ b₀ ∧ U = shiftC1 U₀ ∧ b = b₀.ren id (liftRen Nat.succ) := by
  cases M with
  | lam vs₀ U₀ b₀ => cases vs₀ with
    | term => simp only [shiftC1_def, ren_lam_term] at h; cases h
    | ctor =>
      simp only [shiftC1_def, ren_lam_ctor, PTerm.lam.injEq] at h
      rcases h with ⟨_, rfl, rfl⟩; exact ⟨U₀, b₀, rfl, rfl, rfl⟩
  | pi vs₀ _ _ => cases vs₀ <;> cases h | _ => cases h
private lemma shiftT1_eq_app {M f a : PTerm} (h : shiftT1 M = .app f a) :
    ∃ f₀ a₀, M = .app f₀ a₀ ∧ f = shiftT1 f₀ ∧ a = shiftT1 a₀ := by
  cases M with
  | app f₀ a₀ =>
    simp only [shiftT1_app, PTerm.app.injEq] at h; exact ⟨f₀, a₀, rfl, h.1.symm, h.2.symm⟩
  | pi vs _ _ | lam vs _ _ => cases vs <;> cases h | _ => cases h
private lemma shiftC1_eq_app {M f a : PTerm} (h : shiftC1 M = .app f a) :
    ∃ f₀ a₀, M = .app f₀ a₀ ∧ f = shiftC1 f₀ ∧ a = shiftC1 a₀ := by
  cases M with
  | app f₀ a₀ =>
    simp only [shiftC1_app, PTerm.app.injEq] at h; exact ⟨f₀, a₀, rfl, h.1.symm, h.2.symm⟩
  | pi vs _ _ | lam vs _ _ => cases vs <;> cases h | _ => cases h

private lemma HasType.weakTerm_under_term {Γ : Ctx} {U W M T : PTerm}
    (h : HasType ((.term, U) :: Γ) M T) (hW : HasType Γ W .star) :
    HasType ((.term, shiftT1 U) :: (.term, W) :: Γ)
      (M.ren (liftRen Nat.succ) id) (T.ren (liftRen Nat.succ) id) := by
  have hU : HasType Γ U .star := by cases h.wfCtx with | consTerm hU₀ => exact hU₀
  rcases ren_extend_term (Γ := Γ) (Δ := (.term, W) :: Γ) (ft := Nat.succ) (fc := id) (U := U)
    (fun _ _ hlook ↦ by simp only [lookupTerm_cons_term_succ, hlook]; rfl)
    (fun _ _ hlook ↦ by simp only [id_eq, lookupCtor_cons_term, hlook]; rfl) with ⟨ht', hc'⟩
  exact h.ren (.consTerm (.weakTerm hU hW)) ht' hc'

private lemma HasType.weakTerm_under_ctor {Γ : Ctx} {A W M T : PTerm}
    (h : HasType ((.ctor, A) :: Γ) M T) (hW : HasType Γ W .star) :
    HasType ((.ctor, shiftT1 A) :: (.term, W) :: Γ) (shiftT1 M) (shiftT1 T) := by
  have hA : HasType Γ A .box := by cases h.wfCtx with | consCtor hA₀ => exact hA₀
  rcases ren_extend_ctor (Γ := Γ) (Δ := (.term, W) :: Γ) (ft := Nat.succ) (fc := id) (U := A)
    (fun _ _ hlook ↦ by simp only [lookupTerm_cons_term_succ, hlook]; rfl)
    (fun _ _ hlook ↦ by simp only [id_eq, lookupCtor_cons_term, hlook]; rfl) with ⟨ht', hc'⟩
  simpa only [shiftT1_def, liftRen_id] using h.ren (.consCtor (.weakTerm hA hW)) ht' hc'

private lemma HasType.weakCtor_under_term {Γ : Ctx} {U W M T : PTerm}
    (h : HasType ((.term, U) :: Γ) M T) (hW : HasType Γ W .box) :
    HasType ((.term, shiftC1 U) :: (.ctor, W) :: Γ) (shiftC1 M) (shiftC1 T) := by
  have hU : HasType Γ U .star := by cases h.wfCtx with | consTerm hU₀ => exact hU₀
  rcases ren_extend_term (Γ := Γ) (Δ := (.ctor, W) :: Γ) (ft := id) (fc := Nat.succ) (U := U)
    (fun _ _ hlook ↦ by simp only [id_eq, lookupTerm_cons_ctor, hlook]; rfl)
    (fun _ _ hlook ↦ by simp only [lookupCtor_cons_ctor_succ, hlook]; rfl) with ⟨ht', hc'⟩
  simpa only [shiftC1_def, liftRen_id] using h.ren (.consTerm (.weakCtor hU hW)) ht' hc'

private lemma HasType.weakCtor_under_ctor {Γ : Ctx} {A W M T : PTerm}
    (h : HasType ((.ctor, A) :: Γ) M T) (hW : HasType Γ W .box) :
    HasType ((.ctor, shiftC1 A) :: (.ctor, W) :: Γ)
      (M.ren id (liftRen Nat.succ)) (T.ren id (liftRen Nat.succ)) := by
  have hA : HasType Γ A .box := by cases h.wfCtx with | consCtor hA₀ => exact hA₀
  rcases ren_extend_ctor (Γ := Γ) (Δ := (.ctor, W) :: Γ) (ft := id) (fc := Nat.succ) (U := A)
    (fun _ _ hlook ↦ by simp only [id_eq, lookupTerm_cons_ctor, hlook]; rfl)
    (fun _ _ hlook ↦ by simp only [lookupCtor_cons_ctor_succ, hlook]; rfl) with ⟨ht', hc'⟩
  exact h.ren (.consCtor (.weakCtor hA hW)) ht' hc'

/-- The top sort $\mathsf{Kind}$ (`PTerm.box`) has no type in $\lambda P2$. -/
theorem not_hasType_box {Γ : Ctx} {T : PTerm} (h : HasType Γ .box T) : False := by
  generalize hM : PTerm.box = M at h
  induction h with
  | weakTerm _ _ ih _ => exact ih (shiftT1_eq_box hM.symm).symm
  | weakCtor _ _ ih _ => exact ih (shiftC1_eq_box hM.symm).symm
  | conv _ _ _ _ ih _ => exact ih hM | _ => cases hM

/-- Generation (inversion) lemma for $\star$. -/
theorem HasType.inv_star {Γ : Ctx} {T : PTerm} (h : HasType Γ .star T) : BetaConv T .box := by
  generalize hM : PTerm.star = M at h
  induction h with
  | ax => exact .refl .box
  | weakTerm _ _ ih _ => exact (ih (shiftT1_eq_star hM.symm).symm).shiftT1
  | weakCtor _ _ ih _ => exact (ih (shiftC1_eq_star hM.symm).symm).shiftC1
  | conv _ _ _ hconv ih _ => exact hconv.symm.trans (ih hM) | _ => cases hM

/-- Generation (inversion) lemma for term variables `tvar n`. -/
theorem HasType.inv_tvar {Γ : Ctx} {n : ℕ} {T : PTerm} (h : HasType Γ (.tvar n) T) :
    ∃ U, lookupTerm Γ n = some U ∧ BetaConv U T := by
  generalize hM : PTerm.tvar n = M at h
  induction h generalizing n with
  | varTerm _ => cases hM; exact ⟨shiftT1 _, rfl, .refl _⟩
  | weakTerm _ _ ih _ =>
    rcases shiftT1_eq_tvar hM.symm with ⟨k, rfl, hMk⟩
    rcases ih hMk.symm with ⟨U, hlook, hconv⟩
    exact ⟨shiftT1 U, by simp only [lookupTerm_cons_term_succ, hlook]; rfl, hconv.shiftT1⟩
  | weakCtor _ _ ih _ =>
    rcases ih (shiftC1_eq_tvar hM.symm).symm with ⟨U, hlook, hconv⟩
    exact ⟨shiftC1 U, by simp only [lookupTerm_cons_ctor, hlook]; rfl, hconv.shiftC1⟩
  | conv _ _ _ hconv ih _ =>
    rcases ih hM with ⟨U, hlook, hconv'⟩; exact ⟨U, hlook, hconv'.trans hconv⟩
  | _ => cases hM

/-- Generation (inversion) lemma for constructor variables `cvar n`. -/
theorem HasType.inv_cvar {Γ : Ctx} {n : ℕ} {T : PTerm} (h : HasType Γ (.cvar n) T) :
    ∃ A, lookupCtor Γ n = some A ∧ BetaConv A T := by
  generalize hM : PTerm.cvar n = M at h
  induction h generalizing n with
  | varCtor _ => cases hM; exact ⟨shiftC1 _, rfl, .refl _⟩
  | weakTerm _ _ ih _ =>
    rcases ih (shiftT1_eq_cvar hM.symm).symm with ⟨A, hlook, hconv⟩
    exact ⟨shiftT1 A, by simp only [lookupCtor_cons_term, hlook]; rfl, hconv.shiftT1⟩
  | weakCtor _ _ ih _ =>
    rcases shiftC1_eq_cvar hM.symm with ⟨k, rfl, hMk⟩
    rcases ih hMk.symm with ⟨A, hlook, hconv⟩
    exact ⟨shiftC1 A, by simp only [lookupCtor_cons_ctor_succ, hlook]; rfl, hconv.shiftC1⟩
  | conv _ _ _ hconv ih _ =>
    rcases ih hM with ⟨A, hlook, hconv'⟩; exact ⟨A, hlook, hconv'.trans hconv⟩
  | _ => cases hM

/-- Generation (inversion) lemma for term-bound $\Pi$-types $\Pi x : U.\, T$. -/
theorem HasType.inv_pi_term {Γ : Ctx} {U T W : PTerm} (h : HasType Γ (.pi .term U T) W) :
    HasType Γ U .star ∧ ∃ s, IsSort s ∧ HasType ((.term, U) :: Γ) T s ∧ BetaConv s W := by
  generalize hM : PTerm.pi .term U T = M at h
  induction h generalizing U T with
  | piTT hU hT _ _ => cases hM; exact ⟨hU, .star, isSort_star, hT, .refl _⟩
  | piTK hU hT _ _ => cases hM; exact ⟨hU, .box, isSort_box, hT, .refl _⟩
  | weakTerm _ hW ih _ =>
    rcases shiftT1_eq_pi_term hM.symm with ⟨_, _, hEq, rfl, rfl⟩
    rcases ih hEq.symm with ⟨hU₀, s, hs, hT₀, hconv⟩
    refine ⟨.weakTerm hU₀ hW, s, hs, ?_, ?_⟩
    · rcases hs with rfl | rfl
      · simpa only [ren_star] using hT₀.weakTerm_under_term hW
      · simpa only [ren_box] using hT₀.weakTerm_under_term hW
    · rcases hs with rfl | rfl
      · simpa only [shiftT1_star] using hconv.shiftT1
      · simpa only [shiftT1_box] using hconv.shiftT1
  | weakCtor _ hW ih _ =>
    rcases shiftC1_eq_pi_term hM.symm with ⟨_, _, hEq, rfl, rfl⟩
    rcases ih hEq.symm with ⟨hU₀, s, hs, hT₀, hconv⟩
    refine ⟨.weakCtor hU₀ hW, s, hs, ?_, ?_⟩
    · rcases hs with rfl | rfl
      · simpa only [shiftC1_star] using hT₀.weakCtor_under_term hW
      · simpa only [shiftC1_box] using hT₀.weakCtor_under_term hW
    · rcases hs with rfl | rfl
      · simpa only [shiftC1_star] using hconv.shiftC1
      · simpa only [shiftC1_box] using hconv.shiftC1
  | conv _ _ _ hconv ih _ =>
    rcases ih hM with ⟨hU, s, hs, hT, hconv'⟩; exact ⟨hU, s, hs, hT, hconv'.trans hconv⟩
  | _ => cases hM

/-- Generation (inversion) lemma for constructor-bound $\Pi$-types $\Pi \alpha : U.\, T$. -/
theorem HasType.inv_pi_ctor {Γ : Ctx} {U T W : PTerm} (h : HasType Γ (.pi .ctor U T) W) :
    HasType Γ U .box ∧ HasType ((.ctor, U) :: Γ) T .star ∧ BetaConv .star W := by
  generalize hM : PTerm.pi .ctor U T = M at h
  induction h generalizing U T with
  | piCT hU hT _ _ => cases hM; exact ⟨hU, hT, .refl _⟩
  | weakTerm _ hW ih _ =>
    rcases shiftT1_eq_pi_ctor hM.symm with ⟨_, _, hEq, rfl, rfl⟩
    rcases ih hEq.symm with ⟨hU₀, hT₀, hconv⟩
    exact ⟨.weakTerm hU₀ hW, by simpa only [shiftT1_star] using hT₀.weakTerm_under_ctor hW,
      by simpa only [shiftT1_star] using hconv.shiftT1⟩
  | weakCtor _ hW ih _ =>
    rcases shiftC1_eq_pi_ctor hM.symm with ⟨_, _, hEq, rfl, rfl⟩
    rcases ih hEq.symm with ⟨hU₀, hT₀, hconv⟩
    exact ⟨.weakCtor hU₀ hW, by simpa only [ren_star] using hT₀.weakCtor_under_ctor hW,
      by simpa only [shiftC1_star] using hconv.shiftC1⟩
  | conv _ _ _ hconv ih _ =>
    rcases ih hM with ⟨hU, hT, hconv'⟩; exact ⟨hU, hT, hconv'.trans hconv⟩
  | _ => cases hM

/-- Generation (inversion) lemma for term abstractions $\lambda x : U.\, b$. -/
theorem HasType.inv_lam_term {Γ : Ctx} {U b W : PTerm} (h : HasType Γ (.lam .term U b) W) :
    ∃ T s, IsSort s ∧ HasType Γ (.pi .term U T) s ∧ HasType ((.term, U) :: Γ) b T ∧
      BetaConv (.pi .term U T) W := by
  generalize hM : PTerm.lam .term U b = M at h
  induction h generalizing U b with
  | lamTerm hPi hs hb _ _ => cases hM; exact ⟨_, _, hs, hPi, hb, .refl _⟩
  | weakTerm _ hW ih _ =>
    rcases shiftT1_eq_lam_term hM.symm with ⟨_, _, hEq, rfl, rfl⟩
    rcases ih hEq.symm with ⟨T₀, s, hs, hPi₀, hb₀, hconv⟩
    refine ⟨T₀.ren (liftRen Nat.succ) id, s, hs, ?_, hb₀.weakTerm_under_term hW, ?_⟩
    · rcases hs with rfl | rfl
      · simpa only [shiftT1_def, ren_pi_term, ren_star] using HasType.weakTerm hPi₀ hW
      · simpa only [shiftT1_def, ren_pi_term, ren_box] using HasType.weakTerm hPi₀ hW
    · simpa only [shiftT1_def, ren_pi_term] using hconv.shiftT1
  | weakCtor _ hW ih _ =>
    rcases shiftC1_eq_lam_term hM.symm with ⟨_, _, hEq, rfl, rfl⟩
    rcases ih hEq.symm with ⟨T₀, s, hs, hPi₀, hb₀, hconv⟩
    refine ⟨shiftC1 T₀, s, hs, ?_, hb₀.weakCtor_under_term hW, ?_⟩
    · rcases hs with rfl | rfl
      · simpa only [shiftC1_def, ren_pi_term, liftRen_id, ren_star] using HasType.weakCtor hPi₀ hW
      · simpa only [shiftC1_def, ren_pi_term, liftRen_id, ren_box] using HasType.weakCtor hPi₀ hW
    · simpa only [shiftC1_def, ren_pi_term, liftRen_id] using hconv.shiftC1
  | conv _ _ _ hconv ih _ =>
    rcases ih hM with ⟨T, s, hs, hPi, hb, hconv'⟩; exact ⟨T, s, hs, hPi, hb, hconv'.trans hconv⟩
  | _ => cases hM

/-- Generation (inversion) lemma for constructor abstractions $\lambda \alpha : U.\, b$. -/
theorem HasType.inv_lam_ctor {Γ : Ctx} {U b W : PTerm} (h : HasType Γ (.lam .ctor U b) W) :
    ∃ T s, IsSort s ∧ HasType Γ (.pi .ctor U T) s ∧ HasType ((.ctor, U) :: Γ) b T ∧
      BetaConv (.pi .ctor U T) W := by
  generalize hM : PTerm.lam .ctor U b = M at h
  induction h generalizing U b with
  | lamCtor hPi hs hb _ _ => cases hM; exact ⟨_, _, hs, hPi, hb, .refl _⟩
  | weakTerm _ hW ih _ =>
    rcases shiftT1_eq_lam_ctor hM.symm with ⟨_, _, hEq, rfl, rfl⟩
    rcases ih hEq.symm with ⟨T₀, s, hs, hPi₀, hb₀, hconv⟩
    refine ⟨shiftT1 T₀, s, hs, ?_, hb₀.weakTerm_under_ctor hW, ?_⟩
    · rcases hs with rfl | rfl
      · simpa only [shiftT1_def, ren_pi_ctor, liftRen_id, ren_star] using HasType.weakTerm hPi₀ hW
      · simpa only [shiftT1_def, ren_pi_ctor, liftRen_id, ren_box] using HasType.weakTerm hPi₀ hW
    · simpa only [shiftT1_def, ren_pi_ctor, liftRen_id] using hconv.shiftT1
  | weakCtor _ hW ih _ =>
    rcases shiftC1_eq_lam_ctor hM.symm with ⟨_, _, hEq, rfl, rfl⟩
    rcases ih hEq.symm with ⟨T₀, s, hs, hPi₀, hb₀, hconv⟩
    refine ⟨T₀.ren id (liftRen Nat.succ), s, hs, ?_, hb₀.weakCtor_under_ctor hW, ?_⟩
    · rcases hs with rfl | rfl
      · simpa only [shiftC1_def, ren_pi_ctor, ren_star] using HasType.weakCtor hPi₀ hW
      · simpa only [shiftC1_def, ren_pi_ctor, ren_box] using HasType.weakCtor hPi₀ hW
    · simpa only [shiftC1_def, ren_pi_ctor] using hconv.shiftC1
  | conv _ _ _ hconv ih _ =>
    rcases ih hM with ⟨T, s, hs, hPi, hb, hconv'⟩; exact ⟨T, s, hs, hPi, hb, hconv'.trans hconv⟩
  | _ => cases hM

/-- Generation (inversion) lemma for applications `f a`. -/
theorem HasType.inv_app {Γ : Ctx} {f a W : PTerm} (h : HasType Γ (.app f a) W) :
    (∃ U T, HasType Γ f (.pi .term U T) ∧ HasType Γ a U ∧ BetaConv (PTerm.substT0 a T) W) ∨
    (∃ U T, HasType Γ f (.pi .ctor U T) ∧ HasType Γ a U ∧ BetaConv (PTerm.substC0 a T) W) := by
  generalize hM : PTerm.app f a = M at h
  induction h generalizing f a with
  | appTerm hf ha _ _ => cases hM; exact Or.inl ⟨_, _, hf, ha, .refl _⟩
  | appCtor hf hP _ _ => cases hM; exact Or.inr ⟨_, _, hf, hP, .refl _⟩
  | weakTerm _ hW ih _ =>
    rcases shiftT1_eq_app hM.symm with ⟨_, _, hEq, rfl, rfl⟩
    rcases ih hEq.symm with ⟨U₀, T₀, hf₀, ha₀, hconv⟩ | ⟨U₀, T₀, hf₀, ha₀, hconv⟩
    · exact Or.inl ⟨shiftT1 U₀, T₀.ren (liftRen Nat.succ) id,
        by simpa only [shiftT1_def, ren_pi_term] using HasType.weakTerm hf₀ hW,
        .weakTerm ha₀ hW, by simpa only [shiftT1_def, ren_substT0] using hconv.shiftT1⟩
    · exact Or.inr ⟨shiftT1 U₀, shiftT1 T₀,
        by simpa only [shiftT1_def, ren_pi_ctor, liftRen_id] using HasType.weakTerm hf₀ hW,
        .weakTerm ha₀ hW, by simpa only [shiftT1_def, ren_substC0, liftRen_id] using hconv.shiftT1⟩
  | weakCtor _ hW ih _ =>
    rcases shiftC1_eq_app hM.symm with ⟨_, _, hEq, rfl, rfl⟩
    rcases ih hEq.symm with ⟨U₀, T₀, hf₀, ha₀, hconv⟩ | ⟨U₀, T₀, hf₀, ha₀, hconv⟩
    · exact Or.inl ⟨shiftC1 U₀, shiftC1 T₀,
        by simpa only [shiftC1_def, ren_pi_term, liftRen_id] using HasType.weakCtor hf₀ hW,
        .weakCtor ha₀ hW, by simpa only [shiftC1_def, ren_substT0, liftRen_id] using hconv.shiftC1⟩
    · exact Or.inr ⟨shiftC1 U₀, T₀.ren id (liftRen Nat.succ),
        by simpa only [shiftC1_def, ren_pi_ctor] using HasType.weakCtor hf₀ hW,
        .weakCtor ha₀ hW, by simpa only [shiftC1_def, ren_substC0] using hconv.shiftC1⟩
  | conv _ _ _ hconv ih _ =>
    rcases ih hM with ⟨U, T, hf, ha, hconv'⟩ | ⟨U, T, hf, ha, hconv'⟩
    · exact Or.inl ⟨U, T, hf, ha, hconv'.trans hconv⟩
    · exact Or.inr ⟨U, T, hf, ha, hconv'.trans hconv⟩
  | _ => cases hM

/-- **Type correctness**: whenever `Γ ⊢ M : T`, either `T = box` or `T` is typed by a sort. -/
theorem HasType.type_correct {Γ : Ctx} {M T : PTerm} (h : HasType Γ M T) :
    T = .box ∨ ∃ s, IsSort s ∧ HasType Γ T s := by
  induction h with
  | ax | piTK _ _ => exact Or.inl rfl
  | varTerm hT => exact Or.inr ⟨.star, isSort_star, .weakTerm hT hT⟩
  | varCtor hA => exact Or.inr ⟨.box, isSort_box, .weakCtor hA hA⟩
  | weakTerm _ hT ih _ =>
    rcases ih with rfl | ⟨s, hs, hU⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨s, hs, ?_⟩
      rcases hs with rfl | rfl
      · simpa only [shiftT1_star] using HasType.weakTerm hU hT
      · simpa only [shiftT1_box] using HasType.weakTerm hU hT
  | weakCtor _ hA ih _ =>
    rcases ih with rfl | ⟨s, hs, hU⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨s, hs, ?_⟩
      rcases hs with rfl | rfl
      · simpa only [shiftC1_star] using HasType.weakCtor hU hA
      · simpa only [shiftC1_box] using HasType.weakCtor hU hA
  | conv _ hU hs _ _ _ => exact Or.inr ⟨_, hs, hU⟩
  | piTT hU _ _ _ | piCT hU _ _ _ => exact Or.inr ⟨.box, isSort_box, hU.wfCtx.hasType_star⟩
  | lamTerm hPi hs _ _ _ | lamCtor hPi hs _ _ _ => exact Or.inr ⟨_, hs, hPi⟩
  | appTerm hf ha ihf _ =>
    rcases ihf with hbox | ⟨_, _, hPi⟩
    · cases hbox
    · rcases hPi.inv_pi_term with ⟨_, s', hs', hT, _⟩
      refine Or.inr ⟨s', hs', ?_⟩
      rcases hs' with rfl | rfl
      · simpa only [substT0_star] using hT.substT0 ha
      · simpa only [substT0_box] using hT.substT0 ha
  | appCtor hf hP ihf _ =>
    rcases ihf with hbox | ⟨_, _, hPi⟩
    · cases hbox
    · rcases hPi.inv_pi_ctor with ⟨_, hT, _⟩
      exact Or.inr ⟨.star, isSort_star, by simpa only [substC0_star] using hT.substC0 hP⟩

/-- Pointwise $\beta$-convertibility between two typing contexts of matching length and sorts. -/
inductive CtxConv : Ctx → Ctx → Prop
  | nil : CtxConv [] []
  | cons {vs : VarSort} {T T' : PTerm} {Γ Γ' : Ctx} :
      BetaConv T T' → CtxConv Γ Γ' → CtxConv ((vs, T) :: Γ) ((vs, T') :: Γ')

/-- `CtxConv` is reflexive. -/
theorem CtxConv.refl (Γ : Ctx) : CtxConv Γ Γ := by
  induction Γ with
  | nil => exact .nil
  | cons hd _ ih => rcases hd with ⟨_, T⟩; exact .cons (.refl T) ih

/-- **Context conversion**: typing is preserved across pointwise $\beta$-convertible well-formed
contexts. -/
theorem HasType.ctx_conv {Γ Δ : Ctx} {M T : PTerm}
    (h : HasType Γ M T) (hΔ : WfCtx Δ) (hconv : CtxConv Γ Δ) : HasType Δ M T := by
  induction hconv generalizing M T with
  | nil => exact h
  | @cons vs U U' Γ Γ' hUU' _ ih =>
    cases vs with
    | term =>
      cases hΔ with
      | consTerm hU' =>
        have hU : HasType Γ U .star := by cases h.wfCtx with | consTerm hU₀ => exact hU₀
        have hsub := h.subst (σt := tvar) (σc := cvar) (.consTerm hU')
          (fun n W hlook ↦ ?_) (fun n A hlook ↦ ?_)
        · simpa only [subst_id] using hsub
        · cases n with
          | zero =>
            simp only [lookupTerm_cons_term_zero, Option.some.injEq] at hlook; subst hlook
            simp only [subst_id]
            exact .conv (.varTerm hU') (.weakTerm (ih hU hU'.wfCtx) hU') isSort_star
              hUU'.symm.shiftT1
          | succ k =>
            simp only [lookupTerm_cons_term_succ, Option.map_eq_some_iff] at hlook
            rcases hlook with ⟨_, hk, rfl⟩; simp only [subst_id]
            exact .weakTerm (ih (HasType.var_lookupTerm hU.wfCtx hk) hU'.wfCtx) hU'
        · simp only [lookupCtor_cons_term, Option.map_eq_some_iff] at hlook
          rcases hlook with ⟨_, hk, rfl⟩; simp only [subst_id]
          exact .weakTerm (ih (HasType.var_lookupCtor hU.wfCtx hk) hU'.wfCtx) hU'
    | ctor =>
      cases hΔ with
      | consCtor hU' =>
        have hU : HasType Γ U .box := by cases h.wfCtx with | consCtor hU₀ => exact hU₀
        have hsub := h.subst (σt := tvar) (σc := cvar) (.consCtor hU')
          (fun n W hlook ↦ ?_) (fun n A hlook ↦ ?_)
        · simpa only [subst_id] using hsub
        · simp only [lookupTerm_cons_ctor, Option.map_eq_some_iff] at hlook
          rcases hlook with ⟨_, hk, rfl⟩; simp only [subst_id]
          exact .weakCtor (ih (HasType.var_lookupTerm hU.wfCtx hk) hU'.wfCtx) hU'
        · cases n with
          | zero =>
            simp only [lookupCtor_cons_ctor_zero, Option.some.injEq] at hlook; subst hlook
            simp only [subst_id]
            exact .conv (.varCtor hU') (.weakCtor (ih hU hU'.wfCtx) hU') isSort_box
              hUU'.symm.shiftC1
          | succ k =>
            simp only [lookupCtor_cons_ctor_succ, Option.map_eq_some_iff] at hlook
            rcases hlook with ⟨_, hk, rfl⟩; simp only [subst_id]
            exact .weakCtor (ih (HasType.var_lookupCtor hU.wfCtx hk) hU'.wfCtx) hU'

private lemma substT0_eq_box {a M : PTerm} (h : PTerm.substT0 a M = .box) :
    M = .box ∨ (M = .tvar 0 ∧ a = .box) := by
  cases M with
  | box => exact Or.inl rfl
  | tvar n => cases n with | zero => exact Or.inr ⟨rfl, h⟩ | succ _ => cases h
  | pi vs _ _ | lam vs _ _ => cases vs <;> cases h | _ => cases h

private lemma substC0_eq_box {P M : PTerm} (h : PTerm.substC0 P M = .box) :
    M = .box ∨ (M = .cvar 0 ∧ P = .box) := by
  cases M with
  | box => exact Or.inl rfl
  | cvar n => cases n with | zero => exact Or.inr ⟨rfl, h⟩ | succ _ => cases h
  | pi vs _ _ | lam vs _ _ => cases vs <;> cases h | _ => cases h

/-- Structural characterization of kinds: any expression `A` with `Γ ⊢ A : box` is either `star`
or a term-bound product `Pi x : U. B` with `Γ ⊢ U : star` and `Γ, x : U ⊢ B : box`. -/
theorem HasType.kind_shape {Γ : Ctx} {A : PTerm} (h : HasType Γ A .box) :
    A = .star ∨
      ∃ U B, A = .pi .term U B ∧ HasType Γ U .star ∧ HasType ((.term, U) :: Γ) B .box := by
  generalize hT : PTerm.box = T at h
  induction h with
  | ax => exact Or.inl rfl
  | varTerm hU => exact absurd (shiftT1_eq_box hT.symm ▸ hU) not_hasType_box
  | varCtor hA => exact absurd (shiftC1_eq_box hT.symm ▸ hA) not_hasType_box
  | weakTerm _ hW ih _ =>
    have hEq := shiftT1_eq_box hT.symm; subst hEq
    rcases ih rfl with rfl | ⟨U₀, B₀, rfl, hU₀, hB₀⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨shiftT1 U₀, B₀.ren (liftRen Nat.succ) id, rfl, .weakTerm hU₀ hW,
        by simpa only [ren_box, shiftT1_box] using hB₀.weakTerm_under_term hW⟩
  | weakCtor _ hW ih _ =>
    have hEq := shiftC1_eq_box hT.symm; subst hEq
    rcases ih rfl with rfl | ⟨U₀, B₀, rfl, hU₀, hB₀⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨shiftC1 U₀, shiftC1 B₀, ?_, .weakCtor hU₀ hW,
        by simpa only [shiftC1_box] using hB₀.weakCtor_under_term hW⟩
      simp only [shiftC1_def, ren_pi_term, liftRen_id]
  | conv _ hU _ _ _ _ => subst hT; exact absurd hU not_hasType_box
  | piTK hU hB _ _ => exact Or.inr ⟨_, _, rfl, hU, hB⟩
  | piTT _ _ _ _ | piCT _ _ _ _ | lamTerm _ _ _ _ _ | lamCtor _ _ _ _ _ => cases hT
  | appTerm hf ha _ _ =>
    exfalso; rcases substT0_eq_box hT.symm with rfl | ⟨_, rfl⟩
    · rcases hf.type_correct with hbox | ⟨_, _, hPi⟩
      · cases hbox
      · rcases hPi.inv_pi_term with ⟨_, _, _, hBox, _⟩; exact not_hasType_box hBox
    · exact not_hasType_box ha
  | appCtor hf hP _ _ =>
    exfalso; rcases substC0_eq_box hT.symm with rfl | ⟨_, rfl⟩
    · rcases hf.type_correct with hbox | ⟨_, _, hPi⟩
      · cases hbox
      · rcases hPi.inv_pi_ctor with ⟨_, hBox, _⟩; exact not_hasType_box hBox
    · exact not_hasType_box hP

/-- **Syntactic classification of kinds**: every kind `A` (`Γ ⊢ A : Kind`) has
`A.headClass = .kind`. -/
theorem HasType.headClass_kind {Γ : Ctx} {A : PTerm} (h : HasType Γ A .box) :
    A.headClass = .kind := by
  induction A generalizing Γ with
  | star => rfl
  | pi _ _ _ _ ihB =>
    rcases h.kind_shape with hEq | ⟨_, _, hEq, _, hB₀⟩
    · cases hEq
    · cases hEq; simp only [headClass_pi, ihB hB₀, ↓reduceIte]
  | _ => rcases h.kind_shape with hEq | ⟨_, _, hEq, _, _⟩ <;> cases hEq

/-- **Subject reduction** (type preservation under one-step $\beta$-reduction). -/
theorem HasType.subject_reduction {Γ : Ctx} {M M' T : PTerm}
    (h : HasType Γ M T) (hstep : BetaStep M M') : HasType Γ M' T := by
  induction hstep generalizing Γ T with
  | betaTerm U b a =>
    rcases h.type_correct with rfl | ⟨s, hs, hT⟩
    · exfalso; rcases h.kind_shape with hEq | ⟨_, _, hEq, _, _⟩ <;> cases hEq
    · rcases h.inv_app with ⟨_, _, hf, ha, hconvW⟩ | ⟨_, _, hf, _, _⟩
      · rcases hf.inv_lam_term with ⟨_, _, _, hPi₀, hb₀, hconvPi⟩
        rcases pi_inj_of_betaConv hconvPi with ⟨_, hUconv, hTconv⟩
        rcases hPi₀.inv_pi_term with ⟨hU₀, _, _, _, _⟩
        exact .conv (hb₀.substT0 (.conv ha hU₀ isSort_star hUconv.symm)) hT hs
          ((BetaConv.substT0 (.refl a) hTconv).trans hconvW)
      · rcases hf.inv_lam_term with ⟨_, _, _, _, _, hconvPi⟩
        rcases pi_inj_of_betaConv hconvPi with ⟨hvs, _, _⟩; cases hvs
  | betaCtor U b P =>
    rcases h.type_correct with rfl | ⟨s, hs, hT⟩
    · exfalso; rcases h.kind_shape with hEq | ⟨_, _, hEq, _, _⟩ <;> cases hEq
    · rcases h.inv_app with ⟨_, _, hf, _, _⟩ | ⟨_, _, hf, hP, hconvW⟩
      · rcases hf.inv_lam_ctor with ⟨_, _, _, _, _, hconvPi⟩
        rcases pi_inj_of_betaConv hconvPi with ⟨hvs, _, _⟩; cases hvs
      · rcases hf.inv_lam_ctor with ⟨_, _, _, hPi₀, hb₀, hconvPi⟩
        rcases pi_inj_of_betaConv hconvPi with ⟨_, hUconv, hTconv⟩
        rcases hPi₀.inv_pi_ctor with ⟨hU₀, _, _⟩
        exact .conv (hb₀.substC0 (.conv hP hU₀ isSort_box hUconv.symm)) hT hs
          ((BetaConv.substC0 (.refl P) hTconv).trans hconvW)
  | @piDom vs U U' B hsU ih =>
    cases vs with
    | term =>
      rcases h.inv_pi_term with ⟨hU, s', hs', hB, hconvS⟩
      have hU' := ih hU
      have hB' := hB.ctx_conv (.consTerm hU') (.cons hsU.toBetaConv (.refl Γ))
      have hPi' : HasType Γ (.pi .term U' B) s' := by
        rcases hs' with rfl | rfl
        · exact .piTT hU' hB'
        · exact .piTK hU' hB'
      rcases h.type_correct with rfl | ⟨s, hs, hT⟩
      · rcases hs' with rfl | rfl
        · exact absurd hconvS not_betaConv_star_box
        · exact hPi'
      · exact .conv hPi' hT hs hconvS
    | ctor =>
      rcases h.inv_pi_ctor with ⟨hU, hB, hconvS⟩
      have hU' := ih hU
      have hPi' : HasType Γ (.pi .ctor U' B) .star :=
        .piCT hU' (hB.ctx_conv (.consCtor hU') (.cons hsU.toBetaConv (.refl Γ)))
      rcases h.type_correct with rfl | ⟨s, hs, hT⟩
      · exact absurd hconvS not_betaConv_star_box
      · exact .conv hPi' hT hs hconvS
  | @piBody vs U B B' _ ih =>
    cases vs with
    | term =>
      rcases h.inv_pi_term with ⟨hU, s', hs', hB, hconvS⟩
      have hPi' : HasType Γ (.pi .term U B') s' := by
        rcases hs' with rfl | rfl
        · exact .piTT hU (ih hB)
        · exact .piTK hU (ih hB)
      rcases h.type_correct with rfl | ⟨s, hs, hT⟩
      · rcases hs' with rfl | rfl
        · exact absurd hconvS not_betaConv_star_box
        · exact hPi'
      · exact .conv hPi' hT hs hconvS
    | ctor =>
      rcases h.inv_pi_ctor with ⟨hU, hB, hconvS⟩
      rcases h.type_correct with rfl | ⟨s, hs, hT⟩
      · exact absurd hconvS not_betaConv_star_box
      · exact .conv (.piCT hU (ih hB)) hT hs hconvS
  | @lamDom vs U U' b hsU ih =>
    rcases h.type_correct with rfl | ⟨s, hs, hT⟩
    · exfalso; rcases h.kind_shape with hEq | ⟨_, _, hEq, _, _⟩ <;> cases hEq
    · cases vs with
      | term =>
        rcases h.inv_lam_term with ⟨B, _, _, hPi, hb, hconvPi⟩
        rcases hPi.inv_pi_term with ⟨hU, s'', hs'', hB, _⟩
        have hU' := ih hU
        have hB' := hB.ctx_conv (.consTerm hU') (.cons hsU.toBetaConv (.refl Γ))
        have hb' := hb.ctx_conv (.consTerm hU') (.cons hsU.toBetaConv (.refl Γ))
        have hPi' : HasType Γ (.pi .term U' B) s'' := by
          rcases hs'' with rfl | rfl
          · exact .piTT hU' hB'
          · exact .piTK hU' hB'
        exact .conv (.lamTerm hPi' hs'' hb') hT hs
          ((BetaConv.pi hsU.toBetaConv.symm (.refl B)).trans hconvPi)
      | ctor =>
        rcases h.inv_lam_ctor with ⟨B, _, _, hPi, hb, hconvPi⟩
        rcases hPi.inv_pi_ctor with ⟨hU, hB, _⟩
        have hU' := ih hU
        have hB' := hB.ctx_conv (.consCtor hU') (.cons hsU.toBetaConv (.refl Γ))
        have hb' := hb.ctx_conv (.consCtor hU') (.cons hsU.toBetaConv (.refl Γ))
        exact .conv (.lamCtor (.piCT hU' hB') isSort_star hb') hT hs
          ((BetaConv.pi hsU.toBetaConv.symm (.refl B)).trans hconvPi)
  | @lamBody vs U b b' _ ih =>
    rcases h.type_correct with rfl | ⟨s, hs, hT⟩
    · exfalso; rcases h.kind_shape with hEq | ⟨_, _, hEq, _, _⟩ <;> cases hEq
    · cases vs with
      | term =>
        rcases h.inv_lam_term with ⟨_, _, hs', hPi, hb, hconvPi⟩
        exact .conv (.lamTerm hPi hs' (ih hb)) hT hs hconvPi
      | ctor =>
        rcases h.inv_lam_ctor with ⟨_, _, hs', hPi, hb, hconvPi⟩
        exact .conv (.lamCtor hPi hs' (ih hb)) hT hs hconvPi
  | @appLeft f f' a _ ih =>
    rcases h.type_correct with rfl | ⟨s, hs, hT⟩
    · exfalso; rcases h.kind_shape with hEq | ⟨_, _, hEq, _, _⟩ <;> cases hEq
    · rcases h.inv_app with ⟨_, _, hf, ha, hconvW⟩ | ⟨_, _, hf, hP, hconvW⟩
      · exact .conv (.appTerm (ih hf) ha) hT hs hconvW
      · exact .conv (.appCtor (ih hf) hP) hT hs hconvW
  | @appRight f a a' hsa ih =>
    rcases h.type_correct with rfl | ⟨s, hs, hT⟩
    · exfalso; rcases h.kind_shape with hEq | ⟨_, _, hEq, _, _⟩ <;> cases hEq
    · rcases h.inv_app with ⟨_, B, hf, ha, hconvW⟩ | ⟨_, B, hf, hP, hconvW⟩
      · exact .conv (.appTerm hf (ih ha)) hT hs
          ((BetaConv.substT0 hsa.toBetaConv.symm (.refl B)).trans hconvW)
      · exact .conv (.appCtor hf (ih hP)) hT hs
          ((BetaConv.substC0 hsa.toBetaConv.symm (.refl B)).trans hconvW)

/-- Multi-step **Subject reduction**. -/
theorem HasType.subject_reduction_multi {Γ : Ctx} {M M' T : PTerm}
    (h : HasType Γ M T) (hred : Relation.ReflTransGen BetaStep M M') : HasType Γ M' T := by
  induction hred with | refl => exact h | tail _ hs ih => exact ih.subject_reduction hs

/-- Kinds and types are disjoint up to $\beta$-conversion. -/
theorem not_betaConv_of_hasType_box_star {Γ : Ctx} {A B : PTerm}
    (hA : HasType Γ A .box) (hB : HasType Γ B .star) : ¬ BetaConv A B := by
  intro hconv
  rcases isChurchRosser_betaStep A B hconv with ⟨D, hAD, hBD⟩
  have hDA := hA.subject_reduction_multi hAD; have hDB := hB.subject_reduction_multi hBD
  clear hA hB hconv hAD hBD A B
  induction D generalizing Γ with
  | star => exact not_betaConv_star_box hDB.inv_star
  | pi _ _ _ _ ihT =>
    rcases hDA.kind_shape with hEq | ⟨_, _, hEq, _, hB₀⟩
    · cases hEq
    · cases hEq
      rcases hDB.inv_pi_term with ⟨_, s, hs, hT', hconvS⟩
      rcases hs with rfl | rfl
      · exact ihT hB₀ hT'
      · exact not_betaConv_star_box hconvS.symm
  | _ => rcases hDA.kind_shape with hEq | ⟨_, _, hEq, _, _⟩ <;> cases hEq

private theorem HasType.headClass_ctor_and_term {Γ : Ctx} {M T : PTerm} (h : HasType Γ M T) :
    (HasType Γ T .box → M.headClass = .ctor) ∧ (HasType Γ T .star → M.headClass = .term) := by
  induction h with
  | ax | piTK _ _ =>
    exact ⟨fun hbox ↦ absurd hbox not_hasType_box, fun hbox ↦ absurd hbox not_hasType_box⟩
  | varTerm hU =>
    exact ⟨fun hbox ↦ absurd (.refl _) (not_betaConv_of_hasType_box_star hbox (.weakTerm hU hU)),
      fun _ ↦ rfl⟩
  | varCtor hA =>
    exact ⟨fun _ ↦ rfl,
      fun hstar ↦ absurd (.refl _) (not_betaConv_of_hasType_box_star (.weakCtor hA hA) hstar)⟩
  | weakTerm hM hW ihM _ =>
    refine ⟨fun hbox ↦ ?_, fun hstar ↦ ?_⟩
    · rcases hM.type_correct with rfl | ⟨_, hs, hU⟩
      · exact absurd hbox not_hasType_box
      · rcases hs with rfl | rfl
        · exact absurd (.refl _) (not_betaConv_of_hasType_box_star hbox
            (by simpa only [shiftT1_star] using HasType.weakTerm hU hW))
        · simp only [shiftT1_def, headClass_ren, ihM.1 hU]
    · rcases hM.type_correct with rfl | ⟨_, hs, hU⟩
      · exact absurd hstar not_hasType_box
      · rcases hs with rfl | rfl
        · simp only [shiftT1_def, headClass_ren, ihM.2 hU]
        · exact absurd (.refl _) (not_betaConv_of_hasType_box_star
            (by simpa only [shiftT1_box] using HasType.weakTerm hU hW) hstar)
  | weakCtor hM hW ihM _ =>
    refine ⟨fun hbox ↦ ?_, fun hstar ↦ ?_⟩
    · rcases hM.type_correct with rfl | ⟨_, hs, hU⟩
      · exact absurd hbox not_hasType_box
      · rcases hs with rfl | rfl
        · exact absurd (.refl _) (not_betaConv_of_hasType_box_star hbox
            (by simpa only [shiftC1_star] using HasType.weakCtor hU hW))
        · simp only [shiftC1_def, headClass_ren, ihM.1 hU]
    · rcases hM.type_correct with rfl | ⟨_, hs, hU⟩
      · exact absurd hstar not_hasType_box
      · rcases hs with rfl | rfl
        · simp only [shiftC1_def, headClass_ren, ihM.2 hU]
        · exact absurd (.refl _) (not_betaConv_of_hasType_box_star
            (by simpa only [shiftC1_box] using HasType.weakCtor hU hW) hstar)
  | conv hM _ _ hconv ihM _ =>
    refine ⟨fun hUbox ↦ ?_, fun hUstar ↦ ?_⟩
    · rcases hM.type_correct with rfl | ⟨_, hs', hT⟩
      · exfalso; rcases hUbox.kind_shape with rfl | ⟨_, _, rfl, _, _⟩
        · exact not_betaConv_star_box hconv.symm
        · exact not_betaConv_pi_box _ _ _ hconv.symm
      · rcases hs' with rfl | rfl
        · exact absurd hconv.symm (not_betaConv_of_hasType_box_star hUbox hT)
        · exact ihM.1 hT
    · rcases hM.type_correct with rfl | ⟨_, hs', hT⟩
      · exfalso; rcases isChurchRosser_betaStep .box _ hconv with ⟨D, hBD, hUD⟩
        have hEq := eq_box_of_reflTransGen_betaStep hBD; subst hEq
        exact not_hasType_box (hUstar.subject_reduction_multi hUD)
      · rcases hs' with rfl | rfl
        · exact ihM.2 hT
        · exact absurd hconv (not_betaConv_of_hasType_box_star hT hUstar)
  | piTT _ hT _ ihT | piCT _ hT _ ihT =>
    refine ⟨fun _ ↦ ?_, fun hstar ↦ absurd hstar.inv_star not_betaConv_star_box⟩
    have hTctor : _ = ExprClass.ctor := ihT.1 hT.wfCtx.hasType_star
    simp only [headClass_pi, hTctor, reduceCtorEq, ↓reduceIte]
  | lamTerm _ _ _ _ ihb =>
    refine ⟨fun hbox ↦ ?_, fun hstar ↦ ?_⟩
    · rcases hbox.kind_shape with hEq | ⟨_, _, hEq, _, hBbox⟩
      · cases hEq
      · cases hEq; exact ihb.1 hBbox
    · rcases hstar.inv_pi_term with ⟨_, _, hs', hB, hconvS⟩
      rcases hs' with rfl | rfl
      · exact ihb.2 hB
      · exact absurd hconvS.symm not_betaConv_star_box
  | lamCtor _ _ _ _ ihb =>
    refine ⟨fun hbox ↦ ?_, fun hstar ↦ ?_⟩
    · rcases hbox.kind_shape with hEq | ⟨_, _, hEq, _, _⟩ <;> cases hEq
    · rcases hstar.inv_pi_ctor with ⟨_, hB, _⟩; exact ihb.2 hB
  | appTerm hf ha ihf _ =>
    refine ⟨fun hbox ↦ ?_, fun hstar ↦ ?_⟩
    · rcases hf.type_correct with hEq | ⟨_, hs, hPi⟩
      · cases hEq
      · rcases hs with rfl | rfl
        · rcases hPi.inv_pi_term with ⟨_, _, hs', hB, hconvS⟩
          rcases hs' with rfl | rfl
          · exact absurd (.refl _) (not_betaConv_of_hasType_box_star hbox
              (by simpa only [substT0_star] using hB.substT0 ha))
          · exact absurd hconvS.symm not_betaConv_star_box
        · exact ihf.1 hPi
    · rcases hf.type_correct with hEq | ⟨_, hs, hPi⟩
      · cases hEq
      · rcases hs with rfl | rfl
        · exact ihf.2 hPi
        · rcases hPi.kind_shape with hEq | ⟨_, _, hEq, _, hB⟩
          · cases hEq
          · cases hEq
            exact absurd (.refl _) (not_betaConv_of_hasType_box_star
              (by simpa only [substT0_box] using hB.substT0 ha) hstar)
  | appCtor hf hP ihf _ =>
    refine ⟨fun hbox ↦ ?_, fun hstar ↦ ?_⟩
    · rcases hf.type_correct with hEq | ⟨_, hs, hPi⟩
      · cases hEq
      · rcases hs with rfl | rfl
        · rcases hPi.inv_pi_ctor with ⟨_, hB, _⟩
          exact absurd (.refl _) (not_betaConv_of_hasType_box_star hbox
            (by simpa only [substC0_star] using hB.substC0 hP))
        · rcases hPi.kind_shape with hEq | ⟨_, _, hEq, _, _⟩ <;> cases hEq
    · rcases hf.type_correct with hEq | ⟨_, hs, hPi⟩
      · cases hEq
      · rcases hs with rfl | rfl
        · exact ihf.2 hPi
        · rcases hPi.kind_shape with hEq | ⟨_, _, hEq, _, _⟩ <;> cases hEq

/-- **Syntactic classification of constructors**: every constructor `P` (`Γ ⊢ P : A`,
`Γ ⊢ A : Kind`) has `P.headClass = .ctor`. -/
theorem HasType.headClass_ctor {Γ : Ctx} {P A : PTerm}
    (hP : HasType Γ P A) (hA : HasType Γ A .box) : P.headClass = .ctor :=
  hP.headClass_ctor_and_term.1 hA

/-- **Syntactic classification of terms**: every term `t` (`Γ ⊢ t : σ`, `Γ ⊢ σ : star`) has
`t.headClass = .term`. -/
theorem HasType.headClass_term {Γ : Ctx} {t σ : PTerm}
    (ht : HasType Γ t σ) (hσ : HasType Γ σ .star) : t.headClass = .term :=
  ht.headClass_ctor_and_term.2 hσ

end TypingAndMetatheory

section LiteralPrintedRulesNote

open PTerm

/-- Literal transcription of the printed deduction rules of Definition 2.1 in
`arXiv:2603.04014v1` (`SBpaper.tex`, lines 496–537), where `(var)` carries the weakening conclusion
`Γ, v : T ⊢ M : U` instead of `Γ, v : T ⊢ v : T`, and `(weak)` repeats its own conclusion as its
first premise. -/
inductive LiteralPrintedHasType : Ctx → PTerm → PTerm → Prop
  | ax : LiteralPrintedHasType [] .star .box
  | varTerm {Γ : Ctx} {T M U : PTerm} :
      LiteralPrintedHasType Γ T .star → LiteralPrintedHasType Γ M U →
      LiteralPrintedHasType ((.term, T) :: Γ) (shiftT1 M) (shiftT1 U)
  | varCtor {Γ : Ctx} {A M U : PTerm} :
      LiteralPrintedHasType Γ A .box → LiteralPrintedHasType Γ M U →
      LiteralPrintedHasType ((.ctor, A) :: Γ) (shiftC1 M) (shiftC1 U)
  | weakTerm {Γ : Ctx} {T M U : PTerm} :
      LiteralPrintedHasType ((.term, T) :: Γ) M U → LiteralPrintedHasType Γ T .star →
      LiteralPrintedHasType ((.term, T) :: Γ) M U
  | weakCtor {Γ : Ctx} {A M U : PTerm} :
      LiteralPrintedHasType ((.ctor, A) :: Γ) M U → LiteralPrintedHasType Γ A .box →
      LiteralPrintedHasType ((.ctor, A) :: Γ) M U
  | conv {Γ : Ctx} {M T U s : PTerm} :
      LiteralPrintedHasType Γ M T → LiteralPrintedHasType Γ U s → IsSort s → BetaConv T U →
      LiteralPrintedHasType Γ M U
  | piTT {Γ : Ctx} {U T : PTerm} :
      LiteralPrintedHasType Γ U .star → LiteralPrintedHasType ((.term, U) :: Γ) T .star →
      LiteralPrintedHasType Γ (.pi .term U T) .star
  | piTK {Γ : Ctx} {U T : PTerm} :
      LiteralPrintedHasType Γ U .star → LiteralPrintedHasType ((.term, U) :: Γ) T .box →
      LiteralPrintedHasType Γ (.pi .term U T) .box
  | piCT {Γ : Ctx} {U T : PTerm} :
      LiteralPrintedHasType Γ U .box → LiteralPrintedHasType ((.ctor, U) :: Γ) T .star →
      LiteralPrintedHasType Γ (.pi .ctor U T) .star
  | lamTerm {Γ : Ctx} {U T b s : PTerm} :
      LiteralPrintedHasType Γ (.pi .term U T) s → IsSort s →
      LiteralPrintedHasType ((.term, U) :: Γ) b T →
      LiteralPrintedHasType Γ (.lam .term U b) (.pi .term U T)
  | lamCtor {Γ : Ctx} {U T b s : PTerm} :
      LiteralPrintedHasType Γ (.pi .ctor U T) s → IsSort s →
      LiteralPrintedHasType ((.ctor, U) :: Γ) b T →
      LiteralPrintedHasType Γ (.lam .ctor U b) (.pi .ctor U T)
  | appTerm {Γ : Ctx} {f U T a : PTerm} :
      LiteralPrintedHasType Γ f (.pi .term U T) → LiteralPrintedHasType Γ a U →
      LiteralPrintedHasType Γ (.app f a) (substT0 a T)
  | appCtor {Γ : Ctx} {f U T P : PTerm} :
      LiteralPrintedHasType Γ f (.pi .ctor U T) → LiteralPrintedHasType Γ P U →
      LiteralPrintedHasType Γ (.app f P) (substC0 P T)

/-- Under the literal printed `(var)` and `(weak)` rules of `arXiv:2603.04014v1` (`SBpaper.tex`,
lines 500–510), no term variable `tvar n` is ever typable in any context. -/
theorem not_literalPrintedHasType_tvar (Γ : Ctx) (n : ℕ) (T : PTerm) :
    ¬ LiteralPrintedHasType Γ (.tvar n) T := by
  intro h
  generalize hM : PTerm.tvar n = M at h
  induction h generalizing n with
  | varTerm _ _ _ ihM => rcases shiftT1_eq_tvar hM.symm with ⟨k, _, hMk⟩; exact ihM k hMk.symm
  | varCtor _ _ _ ihM => exact ihM n (shiftC1_eq_tvar hM.symm).symm
  | weakTerm _ _ ih _ | weakCtor _ _ ih _ | conv _ _ _ _ ih _ => exact ih n hM
  | _ => cases hM

end LiteralPrintedRulesNote

end LambdaP2

end Papers.arxiv_2603_04014
