module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Gu, David Pym, Eike Ritter, Edmund
   Robinson, "Continuations and Completeness in Proof-theoretic Semantics", arXiv:2605.04689,
   https://arxiv.org/abs/2605.04689. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Relation

import Mathlib.Data.List.Basic

/-!
# Call-by-Value CPS Transforms, Typed CPS Translation, and Continuation Retractions

This module formalizes Section 5 (`sec:Continuations`) and the proof-relevant retraction remark
from Section 9 (`sec:proof-relevance`) of `main.tex`
(`arXiv:2605.04689`) inside `namespace Papers.«arxiv-2605.04689»`:
1. Untyped de Bruijn lambda terms `LambdaTerm`, capture-avoiding renaming and simultaneous
   substitution, the Plotkin–Fischer call-by-value continuation-passing-style transform
   `LambdaTerm.cps`, weak call-by-value reduction `LambdaTerm.WeakStep`, and CPS reduction
   simulation matching the application trace in Section 5.
2. Intrinsically typed simply-typed lambda calculus (`SimpleTy`, `StlcMem`, `StlcTerm`) and
   Plotkin's call-by-value type-preserving CPS translation `StlcTerm.cps` sending `A` to
   `((A^* → R) → R)`.
3. The Section 9 continuation retraction $A_i \to (\prod_j (A_i \to A_j) \to A_j) \to A_i$ and
   a concrete witness showing it is not an isomorphism.

## Main declarations

- `LambdaTerm`, `LambdaTerm.rename`, `LambdaTerm.substMap`, `LambdaTerm.subst0`,
  `LambdaTerm.IsValue`, `LambdaTerm.WeakStep`, `LambdaTerm.WeakSteps`, `LambdaTerm.EvalCBV`,
  `LambdaTerm.cps`, `LambdaTerm.cpsVal`, `LambdaTerm.cps_substMap`,
  `LambdaTerm.WeakSteps.cps_weakSteps`, `LambdaTerm.cps_weakSteps_app`:
  untyped lambda calculus, Plotkin–Fischer CBV CPS transform, substitution commutation, and CPS
  reduction simulation.
- `SimpleTy`, `SimpleTy.cpsValueTy`, `SimpleTy.cpsCompTy`, `StlcMem`, `StlcTerm`, `StlcTerm.cps`:
  intrinsically typed CBV CPS translation.
- `LambdaCPS.cpsEmbed`, `LambdaCPS.cpsRetract`, `LambdaCPS.cpsRetract_cpsEmbed`,
  `LambdaCPS.exists_cpsEmbed_cpsRetract_ne`: continuation retraction and strictness witness.

## Source correspondence

- `main.tex` (`\label{sec:Continuations}`):
  - Plotkin–Fischer CBV CPS equations: `LambdaTerm.cps`.
  - CBV application CPS reduction trace: `LambdaTerm.WeakSteps.cps_weakSteps`,
    `LambdaTerm.cps_weakSteps_app`.
  - Typed CBV CPS translation: `SimpleTy.cpsValueTy`, `SimpleTy.cpsCompTy`, `StlcTerm.cps`
    (see `README.md#formalization-notes` and `ErrataWitnesses.lean` for the distinction between
    value type `A^* → (B^* → R) → R` and computation type `((A^* → (B^* → R) → R) → R) → R`
    in the informal typing remark of Section 5).
- `main.tex` (`\label{sec:proof-relevance}`):
  - Retraction $a \leftrightarrows \prod_{b} (a \to b) \to b$: `LambdaCPS.cpsEmbed`,
    `LambdaCPS.cpsRetract`, `LambdaCPS.cpsRetract_cpsEmbed`,
    `LambdaCPS.exists_cpsEmbed_cpsRetract_ne`.
-/

@[expose] public section

universe u v

namespace Papers.arxiv_2605_04689

/-! ### Untyped Lambda Calculus and Plotkin–Fischer Call-by-Value CPS Transform -/

/-- Untyped lambda calculus terms in de Bruijn index representation. -/
inductive LambdaTerm : Type where
  /-- De Bruijn variable `var n`. -/
  | var (n : ℕ) : LambdaTerm
  /-- Lambda abstraction `λ. body`. -/
  | lam (body : LambdaTerm) : LambdaTerm
  /-- Application `fn arg`. -/
  | app (fn arg : LambdaTerm) : LambdaTerm
  deriving DecidableEq

namespace LambdaTerm

/-- Syntactic size of a `LambdaTerm`, invariant under variable renaming. -/
def size : LambdaTerm → ℕ
  | var _ => 1
  | lam body => body.size + 1
  | app fn arg => fn.size + arg.size + 1

@[simp, grind =] lemma size_var (n : ℕ) : (var n).size = 1 := rfl
@[simp, grind =] lemma size_lam (body : LambdaTerm) : (lam body).size = body.size + 1 := rfl
@[simp, grind =] lemma size_app (fn arg : LambdaTerm) :
    (app fn arg).size = fn.size + arg.size + 1 := rfl

/-- Renaming lift under a binder: `0 ↦ 0` and `(n + 1) ↦ ρ n + 1`. -/
def liftVar (ρ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => ρ n + 1

@[simp, grind =] lemma liftVar_zero (ρ : ℕ → ℕ) : liftVar ρ 0 = 0 := rfl
@[simp, grind =] lemma liftVar_succ (ρ : ℕ → ℕ) (n : ℕ) : liftVar ρ (n + 1) = ρ n + 1 := rfl

/-- Simultaneous variable renaming along `ρ : ℕ → ℕ`. -/
def rename (ρ : ℕ → ℕ) : LambdaTerm → LambdaTerm
  | var n => var (ρ n)
  | lam body => lam (body.rename (liftVar ρ))
  | app fn arg => app (fn.rename ρ) (arg.rename ρ)

@[simp, grind =] lemma rename_var (ρ : ℕ → ℕ) (n : ℕ) :
    (var n).rename ρ = var (ρ n) := rfl
@[simp, grind =] lemma rename_lam (ρ : ℕ → ℕ) (body : LambdaTerm) :
    (lam body).rename ρ = lam (body.rename (liftVar ρ)) := rfl
@[simp, grind =] lemma rename_app (ρ : ℕ → ℕ) (fn arg : LambdaTerm) :
    (app fn arg).rename ρ = app (fn.rename ρ) (arg.rename ρ) := rfl

@[simp] theorem size_rename (ρ : ℕ → ℕ) (t : LambdaTerm) : (t.rename ρ).size = t.size := by
  induction t generalizing ρ <;> simp [*]

@[simp] theorem liftVar_id : liftVar id = id := by
  funext n; cases n <;> rfl

@[simp] theorem rename_id (t : LambdaTerm) : t.rename id = t := by
  induction t <;> simp [*]

theorem liftVar_comp (ρ₁ ρ₂ : ℕ → ℕ) : liftVar (ρ₁ ∘ ρ₂) = liftVar ρ₁ ∘ liftVar ρ₂ := by
  funext n; cases n <;> rfl

theorem rename_comp (ρ₁ ρ₂ : ℕ → ℕ) (t : LambdaTerm) :
    (t.rename ρ₂).rename ρ₁ = t.rename (ρ₁ ∘ ρ₂) := by
  induction t generalizing ρ₁ ρ₂ <;> simp [liftVar_comp, *]

/-- Shifting free variables `≥ c` up by `d`. -/
def shift (d c : ℕ) (t : LambdaTerm) : LambdaTerm :=
  t.rename fun n ↦ if n < c then n else n + d

/-- Definitional unfolding of `LambdaTerm.shift`. -/
lemma shift_def (d c : ℕ) (t : LambdaTerm) :
    t.shift d c = t.rename fun n ↦ if n < c then n else n + d := rfl

@[simp] lemma size_shift (d c : ℕ) (t : LambdaTerm) : (t.shift d c).size = t.size :=
  size_rename _ t

/-- Lifting a simultaneous substitution `σ : ℕ → LambdaTerm` under a binder. -/
def liftSubst (σ : ℕ → LambdaTerm) : ℕ → LambdaTerm
  | 0 => .var 0
  | n + 1 => (σ n).rename Nat.succ

@[simp, grind =] lemma liftSubst_zero (σ : ℕ → LambdaTerm) : liftSubst σ 0 = .var 0 := rfl
@[simp, grind =] lemma liftSubst_succ (σ : ℕ → LambdaTerm) (n : ℕ) :
    liftSubst σ (n + 1) = (σ n).rename Nat.succ := rfl

/-- Simultaneous capture-avoiding substitution along `σ : ℕ → LambdaTerm`. -/
def substMap (σ : ℕ → LambdaTerm) : LambdaTerm → LambdaTerm
  | var n => σ n
  | lam body => lam (body.substMap (liftSubst σ))
  | app fn arg => app (fn.substMap σ) (arg.substMap σ)

@[simp, grind =] lemma substMap_var (σ : ℕ → LambdaTerm) (n : ℕ) :
    (var n).substMap σ = σ n := rfl
@[simp, grind =] lemma substMap_lam (σ : ℕ → LambdaTerm) (body : LambdaTerm) :
    (lam body).substMap σ = lam (body.substMap (liftSubst σ)) := rfl
@[simp, grind =] lemma substMap_app (σ : ℕ → LambdaTerm) (fn arg : LambdaTerm) :
    (app fn arg).substMap σ = app (fn.substMap σ) (arg.substMap σ) := rfl

/-- Single substitution `t[0 := s]`. -/
def subst0 (t s : LambdaTerm) : LambdaTerm :=
  t.substMap fun n ↦ match n with
    | 0 => s
    | m + 1 => .var m

/-- Definitional unfolding of `LambdaTerm.subst0`. -/
lemma subst0_def (t s : LambdaTerm) :
    t.subst0 s = t.substMap fun n ↦ match n with | 0 => s | m + 1 => .var m := rfl

theorem substMap_rename (σ : ℕ → LambdaTerm) (ρ : ℕ → ℕ) (t : LambdaTerm) :
    (t.rename ρ).substMap σ = t.substMap (σ ∘ ρ) := by
  induction t generalizing σ ρ with
  | var _ => rfl
  | lam body ih =>
    simp only [rename_lam, substMap_lam]
    congr 1
    rw [ih]
    congr 1
    funext n
    cases n <;> rfl
  | app fn arg ihf iha => simp [ihf, iha]

theorem rename_substMap (ρ : ℕ → ℕ) (σ : ℕ → LambdaTerm) (t : LambdaTerm) :
    (t.substMap σ).rename ρ = t.substMap (fun n ↦ (σ n).rename ρ) := by
  induction t generalizing ρ σ with
  | var _ => rfl
  | lam body ih =>
    simp only [substMap_lam, rename_lam]
    congr 1
    rw [ih]
    congr 1
    funext n
    cases n with
    | zero => rfl
    | succ m =>
      simp only [liftSubst_succ, rename_comp]
      congr 1
  | app fn arg ihf iha => simp [ihf, iha]

@[simp] theorem substMap_var_eq (t : LambdaTerm) : t.substMap var = t := by
  induction t with
  | var _ => rfl
  | lam body ih =>
    simp only [substMap_lam]
    congr 1
    have h : liftSubst var = var := by funext n; cases n <;> rfl
    rwa [h]
  | app fn arg ihf iha => simp [ihf, iha]

theorem substMap_substMap (σ₁ σ₂ : ℕ → LambdaTerm) (t : LambdaTerm) :
    (t.substMap σ₂).substMap σ₁ = t.substMap (fun n ↦ (σ₂ n).substMap σ₁) := by
  induction t generalizing σ₁ σ₂ with
  | var _ => rfl
  | lam body ih =>
    simp only [substMap_lam]
    congr 1
    rw [ih]
    congr 1
    funext n
    cases n with
    | zero => rfl
    | succ m =>
      simp only [liftSubst_succ, substMap_rename, rename_substMap]
      rfl
  | app fn arg ihf iha => simp [ihf, iha]

/-- Replacing `0` with `s` in `t.rename Nat.succ` cancels the shift. -/
@[simp] theorem subst0_rename_succ (t s : LambdaTerm) :
    (t.rename Nat.succ).subst0 s = t := by
  rw [subst0_def, substMap_rename]
  exact substMap_var_eq t

/-- Call-by-value syntactic values (variables and lambda abstractions). -/
inductive IsValue : LambdaTerm → Prop where
  | var (n : ℕ) : IsValue (.var n)
  | lam (body : LambdaTerm) : IsValue (.lam body)

/-- Renaming preserves `LambdaTerm.IsValue`. -/
theorem IsValue.rename {t : LambdaTerm} (ht : t.IsValue) (ρ : ℕ → ℕ) :
    (t.rename ρ).IsValue := by
  cases ht with
  | var n => exact .var (ρ n)
  | lam body => exact .lam _

/-- Weak call-by-value single-step reduction (never reducing under `lam`). -/
inductive WeakStep : LambdaTerm → LambdaTerm → Prop where
  /-- Call-by-value β-redex `(λ. body) v ⇝ body[0 := v]` when `v` is a value. -/
  | beta {body v : LambdaTerm} : v.IsValue → WeakStep (.app (.lam body) v) (body.subst0 v)
  /-- Left-congruence `f e ⇝ f' e`. -/
  | appL {f f' e : LambdaTerm} : WeakStep f f' → WeakStep (.app f e) (.app f' e)
  /-- Right-congruence `v e ⇝ v e'` when `v` is a value. -/
  | appR {v e e' : LambdaTerm} : v.IsValue → WeakStep e e' → WeakStep (.app v e) (.app v e')

/-- Multi-step weak call-by-value reduction `⇝*`. -/
abbrev WeakSteps : LambdaTerm → LambdaTerm → Prop := Relation.ReflTransGen WeakStep

/-- Reflexivity of `WeakSteps`. -/
theorem WeakSteps.refl (t : LambdaTerm) : WeakSteps t t := Relation.ReflTransGen.refl

/-- Single step into `WeakSteps`. -/
theorem WeakSteps.single {s t : LambdaTerm} (h : WeakStep s t) : WeakSteps s t :=
  Relation.ReflTransGen.single h

/-- Transitivity of `WeakSteps`. -/
theorem WeakSteps.trans {s t u : LambdaTerm} (h₁ : WeakSteps s t) (h₂ : WeakSteps t u) :
    WeakSteps s u := Relation.ReflTransGen.trans h₁ h₂

/-- Left congruence lifted to `WeakSteps`. -/
theorem WeakSteps.appL {f f' e : LambdaTerm} (h : WeakSteps f f') :
    WeakSteps (.app f e) (.app f' e) := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact ih.tail (.appL hstep)

/-- Right congruence lifted to `WeakSteps`. -/
theorem WeakSteps.appR {v e e' : LambdaTerm} (hv : v.IsValue) (h : WeakSteps e e') :
    WeakSteps (.app v e) (.app v e') := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact ih.tail (.appR hv hstep)

/-- Big-step call-by-value evaluation `EvalCBV t v`. -/
inductive EvalCBV : LambdaTerm → LambdaTerm → Prop where
  | val {v : LambdaTerm} : v.IsValue → EvalCBV v v
  | app {f e body v w : LambdaTerm} :
      EvalCBV f (.lam body) → EvalCBV e v → v.IsValue →
      EvalCBV (body.subst0 v) w → EvalCBV (.app f e) w

theorem EvalCBV.isValue {s v : LambdaTerm} (h : EvalCBV s v) : v.IsValue := by
  induction h with
  | val hv => exact hv
  | app _ _ _ _ => assumption

private lemma evalCBV_of_isValue {v w : LambdaTerm} (hv : v.IsValue) (h : EvalCBV v w) :
    w = v := by
  cases h with
  | val _ => rfl
  | app _ _ _ _ => cases hv

private lemma weakStep_evalCBV_prepend {s t w : LambdaTerm}
    (hst : WeakStep s t) (htw : EvalCBV t w) : EvalCBV s w := by
  induction hst generalizing w with
  | beta hv => exact .app (.val (.lam _)) (.val hv) hv htw
  | appL _ ih =>
    cases htw with
    | val hv => cases hv
    | app hf he hv hw => exact .app (ih hf) he hv hw
  | appR hv _ ih =>
    cases htw with
    | val hw => cases hw
    | app hf he hv' hw =>
      have hlam := evalCBV_of_isValue hv hf
      subst hlam
      exact .app hf (ih he) hv' hw

/-- Every multi-step weak CBV reduction `s ⇝* v` ending at a value `v` defines a big-step
evaluation `EvalCBV s v`. -/
theorem WeakSteps.toEvalCBV {s v : LambdaTerm} (h : WeakSteps s v) (hv : v.IsValue) :
    EvalCBV s v := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact .val hv
  | head hstep _ ih => exact weakStep_evalCBV_prepend hstep ih

/-- Plotkin–Fischer call-by-value CPS transform `[[t]]` on `LambdaTerm`:
- `[[x]] = λ k. k x`
- `[[λ x. e]] = λ k. k (λ x. [[e]])`
- `[[f e]] = λ k. [[f]] (λ h. [[e]] (λ v. h v k))` -/
def cps : LambdaTerm → LambdaTerm
  | var n => .lam (.app (.var 0) (.var (n + 1)))
  | lam body => .lam (.app (.var 0) (.lam (cps (body.rename (liftVar Nat.succ)))))
  | app fn arg =>
      .lam (.app (cps (fn.rename Nat.succ))
        (.lam (.app (cps (arg.rename (· + 2)))
          (.lam (.app (.app (.var 1) (.var 0)) (.var 2))))))
termination_by t => t.size
decreasing_by
  all_goals simp_wf; first | done | omega

/-- CPS value transform `cpsVal` on values (`var n ↦ var n`, `lam body ↦ lam (cps body)`). -/
def cpsVal : LambdaTerm → LambdaTerm
  | var n => .var n
  | lam body => .lam (cps body)
  | app fn arg => cps (.app fn arg)

/-- On any variable `var n`, `cps (var n) = λ k. k (var (n + 1))`. -/
@[simp] lemma cps_var (n : ℕ) :
    cps (.var n) = .lam (.app (.var 0) (.var (n + 1))) := by
  rw [cps]

/-- On any abstraction `lam body`,
`cps (lam body) = λ k. k (λ. cps (body.rename (liftVar Nat.succ)))`. -/
@[simp] lemma cps_lam (body : LambdaTerm) :
    cps (.lam body) = .lam (.app (.var 0) (.lam (cps (body.rename (liftVar Nat.succ))))) := by
  rw [cps]

/-- On any application `app fn arg`,
`cps (app fn arg) = λ k. cps (fn.rename Nat.succ) (λ h. cps (arg.rename (· + 2)) (λ v. h v k))`. -/
@[simp] lemma cps_app (fn arg : LambdaTerm) :
    cps (.app fn arg) =
      .lam (.app (cps (fn.rename Nat.succ))
        (.lam (.app (cps (arg.rename (· + 2)))
          (.lam (.app (.app (.var 1) (.var 0)) (.var 2)))))) := by
  rw [cps]

/-- Every `cps t` is a lambda abstraction, hence a CBV value. -/
theorem isValue_cps (t : LambdaTerm) : (cps t).IsValue := by
  cases t with
  | var n => rw [cps_var]; exact .lam _
  | lam b => rw [cps_lam]; exact .lam _
  | app f e => rw [cps_app]; exact .lam _

/-- Every `cpsVal v` is a CBV value whenever `v` is a CBV value. -/
theorem IsValue.isValue_cpsVal {v : LambdaTerm} (hv : v.IsValue) : (cpsVal v).IsValue := by
  cases hv with
  | var n => exact .var n
  | lam body => exact .lam _

/-- Naturality of `LambdaTerm.cps` under variable renaming. -/
theorem cps_rename (ρ : ℕ → ℕ) (t : LambdaTerm) :
    cps (t.rename ρ) = (cps t).rename ρ := by
  match t with
  | .var n => simp only [rename_var, cps_var, rename_lam, rename_app, liftVar_zero, liftVar_succ]
  | .lam body =>
    simp only [rename_lam, cps_lam, rename_app, rename_var, liftVar_zero]
    have hcomp : ((body.rename (liftVar ρ)).rename (liftVar Nat.succ)) =
        ((body.rename (liftVar Nat.succ)).rename (liftVar (liftVar ρ))) := by
      rw [rename_comp, rename_comp]
      congr 1
      funext n
      cases n with
      | zero => rfl
      | succ m =>
        cases m with
        | zero => rfl
        | succ m' => rfl
    rw [hcomp, cps_rename (liftVar (liftVar ρ)) (body.rename (liftVar Nat.succ))]
  | .app fn arg =>
    simp only [rename_app, cps_app, rename_lam, rename_var, liftVar_zero, liftVar_succ]
    have h1 : (fn.rename ρ).rename Nat.succ = (fn.rename Nat.succ).rename (liftVar ρ) := by
      rw [rename_comp, rename_comp]; rfl
    have h2 : (arg.rename ρ).rename (· + 2) =
        (arg.rename (· + 2)).rename (liftVar (liftVar ρ)) := by
      rw [rename_comp, rename_comp]; rfl
    rw [h1, h2, cps_rename (liftVar ρ) (fn.rename Nat.succ),
      cps_rename (liftVar (liftVar ρ)) (arg.rename (· + 2))]
termination_by t.size
decreasing_by
  all_goals simp_wf; first | done | omega

/-- On any value `v`, `cps v = λ k. k ((cpsVal v).rename Nat.succ)`. -/
theorem IsValue.cps_eq_lam_app {v : LambdaTerm} (hv : v.IsValue) :
    cps v = .lam (.app (.var 0) ((cpsVal v).rename Nat.succ)) := by
  cases hv with
  | var n => simp [cpsVal]
  | lam body =>
    simp only [cps_lam, cpsVal, rename_lam, cps_rename]

private lemma liftSubst_cpsVal_rename_succ {σ : ℕ → LambdaTerm} (hσ : ∀ n, (σ n).IsValue)
    (n : ℕ) : cpsVal (liftSubst σ n) = liftSubst (fun m ↦ cpsVal (σ m)) n := by
  cases n with
  | zero => rfl
  | succ m =>
    simp only [liftSubst_succ]
    match hm : σ m with
    | .var k => rfl
    | .lam b => simp [cpsVal, cps_rename]
    | .app _ _ =>
      have hval := hσ m
      rw [hm] at hval
      cases hval

/-- Value-substitution commutation for Plotkin's CBV CPS transform:
`cps (t.substMap σ) = (cps t).substMap (cpsVal ∘ σ)` whenever every `σ n` is a value. -/
theorem cps_substMap {σ : ℕ → LambdaTerm} (hσ : ∀ n, (σ n).IsValue) (t : LambdaTerm) :
    cps (t.substMap σ) = (cps t).substMap (fun n ↦ cpsVal (σ n)) := by
  match t with
  | .var n =>
    simp only [substMap_var, cps_var, substMap_lam, substMap_app]
    exact (hσ n).cps_eq_lam_app
  | .lam body =>
    simp only [substMap_lam, cps_lam, substMap_app, substMap_var]
    have hσ' : ∀ n, (liftSubst σ n).IsValue := fun n ↦ by
      cases n with
      | zero => exact .var 0
      | succ m => exact (hσ m).rename Nat.succ
    have hσ'' : ∀ n, (liftSubst (liftSubst σ) n).IsValue := fun n ↦ by
      cases n with
      | zero => exact .var 0
      | succ m => exact (hσ' m).rename Nat.succ
    have hren : (body.substMap (liftSubst σ)).rename (liftVar Nat.succ) =
        (body.rename (liftVar Nat.succ)).substMap (liftSubst (liftSubst σ)) := by
      rw [rename_substMap, substMap_rename]
      congr 1
      funext n
      cases n with
      | zero => rfl
      | succ m =>
        simp only [liftSubst_succ, Function.comp_apply, liftVar_succ, rename_comp]
        rfl
    have hfun : (fun n ↦ cpsVal (liftSubst (liftSubst σ) n)) =
        liftSubst (liftSubst (fun n ↦ cpsVal (σ n))) := by
      funext n
      rw [liftSubst_cpsVal_rename_succ hσ' n]
      congr 1
      funext m
      exact liftSubst_cpsVal_rename_succ hσ m
    rw [hren, cps_substMap hσ'' (body.rename (liftVar Nat.succ)), hfun]
    rfl
  | .app fn arg =>
    simp only [substMap_app, cps_app, substMap_lam, substMap_var]
    have hσ' : ∀ n, (liftSubst σ n).IsValue := fun n ↦ by
      cases n with
      | zero => exact .var 0
      | succ m => exact (hσ m).rename Nat.succ
    have hσ'' : ∀ n, (liftSubst (liftSubst σ) n).IsValue := fun n ↦ by
      cases n with
      | zero => exact .var 0
      | succ m => exact (hσ' m).rename Nat.succ
    have h1 : (fn.substMap σ).rename Nat.succ = (fn.rename Nat.succ).substMap (liftSubst σ) := by
      rw [rename_substMap, substMap_rename]; rfl
    have h2 : (arg.substMap σ).rename (· + 2) =
        (arg.rename (· + 2)).substMap (liftSubst (liftSubst σ)) := by
      rw [rename_substMap, substMap_rename]
      congr 1; funext n
      change (σ n).rename (· + 2) = ((σ n).rename Nat.succ).rename Nat.succ
      rw [rename_comp]; rfl
    have hfun1 : (fun n ↦ cpsVal (liftSubst σ n)) = liftSubst (fun n ↦ cpsVal (σ n)) := by
      funext n; exact liftSubst_cpsVal_rename_succ hσ n
    have hfun2 : (fun n ↦ cpsVal (liftSubst (liftSubst σ) n)) =
        liftSubst (liftSubst (fun n ↦ cpsVal (σ n))) := by
      funext n
      rw [liftSubst_cpsVal_rename_succ hσ' n, hfun1]
    rw [h1, h2, cps_substMap hσ' (fn.rename Nat.succ),
      cps_substMap hσ'' (arg.rename (· + 2)), hfun1, hfun2]
    rfl
termination_by t.size
decreasing_by
  all_goals simp_wf; first | done | omega

/-- Single value-substitution commutation: `cps (body.subst0 v) = (cps body).subst0 (cpsVal v)`. -/
theorem cps_subst0 {v : LambdaTerm} (hv : v.IsValue) (body : LambdaTerm) :
    cps (body.subst0 v) = (cps body).subst0 (cpsVal v) := by
  have hσ : ∀ n, (match n with | 0 => v | m + 1 => LambdaTerm.var m).IsValue := fun n ↦ by
    cases n with
    | zero => exact hv
    | succ m => exact .var m
  have hfun : (fun n ↦ cpsVal (match n with | 0 => v | m + 1 => LambdaTerm.var m)) =
      (fun n ↦ match n with | 0 => cpsVal v | m + 1 => LambdaTerm.var m) := by
    funext n; cases n <;> rfl
  rw [subst0_def, subst0_def, cps_substMap hσ body, hfun]

private lemma subst0_cps_app_step (f e K : LambdaTerm) :
    ((app (cps (f.rename Nat.succ))
      (lam (app (cps (e.rename (· + 2)))
        (lam (app (app (var 1) (var 0)) (var 2))))))).subst0 K =
      app (cps f) (lam (app (cps (e.rename Nat.succ))
        (lam (app (app (var 1) (var 0)) ((K.rename Nat.succ).rename Nat.succ))))) := by
  simp only [subst0_def, substMap_app, substMap_lam, substMap_var]
  rw [cps_rename, cps_rename, substMap_rename]
  have hf' : (cps f).substMap
      ((fun n ↦ match n with | 0 => K | m + 1 => var m) ∘ Nat.succ) = cps f := by
    exact substMap_var_eq (cps f)
  have he' : ((cps e).rename (· + 2)).substMap
      (liftSubst fun n ↦ match n with | 0 => K | m + 1 => var m) =
      (cps e).rename Nat.succ := by
    rw [substMap_rename]
    have hfn : (liftSubst fun n ↦ match n with | 0 => K | m + 1 => var m) ∘ (· + 2) =
        fun n ↦ (var n).rename Nat.succ := by
      funext n; rfl
    rw [hfn, ← rename_substMap, substMap_var_eq]
  have h0 : liftSubst (liftSubst fun n ↦ match n with | 0 => K | m + 1 => var m) 0 = var 0 := rfl
  have h1 : liftSubst (liftSubst fun n ↦ match n with | 0 => K | m + 1 => var m) 1 = var 1 := rfl
  have h2 : liftSubst (liftSubst fun n ↦ match n with | 0 => K | m + 1 => var m) 2 =
      (K.rename Nat.succ).rename Nat.succ := rfl
  rw [hf', he', h0, h1, h2, ← cps_rename]

private lemma cps_app_step1 {f e K : LambdaTerm} (hK : K.IsValue) :
    WeakStep (app (cps (app f e)) K)
      (app (cps f) (lam (app (cps (e.rename Nat.succ))
        (lam (app (app (var 1) (var 0)) ((K.rename Nat.succ).rename Nat.succ)))))) := by
  rw [cps_app, ← subst0_cps_app_step f e K]
  exact .beta hK

private lemma cps_app_step2 (e body K : LambdaTerm) :
    WeakStep
      (app (lam (app (cps (e.rename Nat.succ))
        (lam (app (app (var 1) (var 0)) ((K.rename Nat.succ).rename Nat.succ)))))
        (cpsVal (.lam body)))
      (app (cps e) (lam (app (app ((lam (cps body)).rename Nat.succ) (var 0))
        (K.rename Nat.succ)))) := by
  have hsub : (app (cps (e.rename Nat.succ))
      (lam (app (app (var 1) (var 0)) ((K.rename Nat.succ).rename Nat.succ)))).subst0
        (cpsVal (.lam body)) =
      app (cps e) (lam (app (app ((lam (cps body)).rename Nat.succ) (var 0))
        (K.rename Nat.succ))) := by
    simp only [subst0_def, substMap_app, substMap_lam, substMap_var]
    rw [cps_rename, substMap_rename]
    have he' : (cps e).substMap ((fun n ↦ match n with
        | 0 => cpsVal (.lam body) | m + 1 => var m) ∘ Nat.succ) = cps e :=
      substMap_var_eq (cps e)
    have h0 : liftSubst (fun n ↦ match n with
        | 0 => cpsVal (.lam body) | m + 1 => var m) 0 = var 0 := rfl
    have h1 : liftSubst (fun n ↦ match n with
        | 0 => cpsVal (.lam body) | m + 1 => var m) 1 =
        (lam (cps body)).rename Nat.succ := rfl
    have hK' : ((K.rename Nat.succ).rename Nat.succ).substMap
        (liftSubst (fun n ↦ match n with
          | 0 => cpsVal (.lam body) | m + 1 => var m)) =
        K.rename Nat.succ := by
      rw [rename_comp, substMap_rename]
      have hfn : (liftSubst (fun n ↦ match n with
          | 0 => cpsVal (.lam body) | m + 1 => var m)) ∘ (Nat.succ ∘ Nat.succ) =
          fun n ↦ (var n).rename Nat.succ := by
        funext n; rfl
      rw [hfn, ← rename_substMap, substMap_var_eq]
    rw [he', h0, h1, hK']
  rw [← hsub]
  exact .beta (.lam _)

private lemma cps_app_step3 {v : LambdaTerm} (hv : v.IsValue) (body K : LambdaTerm) :
    WeakStep
      (app (lam (app (app ((lam (cps body)).rename Nat.succ) (var 0)) (K.rename Nat.succ)))
        (cpsVal v))
      (app (app (lam (cps body)) (cpsVal v)) K) := by
  have hsub : (app (app ((lam (cps body)).rename Nat.succ) (var 0))
      (K.rename Nat.succ)).subst0 (cpsVal v) =
      app (app (lam (cps body)) (cpsVal v)) K := by
    simp only [subst0_def, substMap_app, substMap_var]
    rw [substMap_rename, substMap_rename]
    have hfn : (fun n ↦ match n with | 0 => cpsVal v | m + 1 => var m) ∘ Nat.succ = var := by
      funext n; rfl
    rw [hfn, substMap_var_eq, substMap_var_eq]
  rw [← hsub]
  exact .beta hv.isValue_cpsVal

/-- CPS simulation on big-step CBV evaluation: if `EvalCBV s w` and `K` is a value (such as a
lambda continuation `λ x. ...`), then `[[s]] K ⇝* K (cpsVal w)`. -/
theorem cps_weakSteps_of_evalCBV {s w K : LambdaTerm} (h : EvalCBV s w) (hK : K.IsValue) :
    WeakSteps (.app (cps s) K) (.app K (cpsVal w)) := by
  induction h generalizing K with
  | @val w hv =>
    rw [hv.cps_eq_lam_app]
    have hstep := WeakStep.beta (body := app (var 0) (w.cpsVal.rename Nat.succ)) hK
    have hsub : (app (var 0) (w.cpsVal.rename Nat.succ)).subst0 K = app K w.cpsVal := by
      simp only [subst0_def, substMap_app, substMap_var, substMap_rename]
      have hfn : (fun n ↦ match n with | 0 => K | m + 1 => var m) ∘ Nat.succ = var := by
        funext n; rfl
      rw [hfn, substMap_var_eq]
    rw [hsub] at hstep
    exact .single hstep
  | @app f e body v w hf he hv hw ihf ihe ihw =>
    let K₁ : LambdaTerm := lam (app (cps (e.rename Nat.succ))
      (lam (app (app (var 1) (var 0)) ((K.rename Nat.succ).rename Nat.succ))))
    let K₂ : LambdaTerm :=
      lam (app (app ((lam (cps body)).rename Nat.succ) (var 0)) (K.rename Nat.succ))
    have h1 : WeakStep (app (cps (app f e)) K) (app (cps f) K₁) := cps_app_step1 hK
    have h2 : WeakSteps (app (cps f) K₁) (app K₁ (cpsVal (.lam body))) := ihf (.lam _)
    have h3 : WeakStep (app K₁ (cpsVal (.lam body))) (app (cps e) K₂) := cps_app_step2 e body K
    have h4 : WeakSteps (app (cps e) K₂) (app K₂ (cpsVal v)) := ihe (.lam _)
    have h5 : WeakStep (app K₂ (cpsVal v)) (app (app (lam (cps body)) (cpsVal v)) K) :=
      cps_app_step3 hv body K
    have h6 : WeakStep (app (app (lam (cps body)) (cpsVal v)) K) (app (cps (body.subst0 v)) K) := by
      rw [cps_subst0 hv body]
      exact .appL (.beta hv.isValue_cpsVal)
    have h7 : WeakSteps (app (cps (body.subst0 v)) K) (app K (cpsVal w)) := ihw hK
    exact (((((WeakSteps.single h1).trans h2).trans (.single h3)).trans h4).trans
      (.single h5)).trans ((WeakSteps.single h6).trans h7)

/-- Plotkin–Fischer CBV CPS simulation theorem for multi-step weak CBV reduction:
if `s ⇝* v` for a value `v` and `K` is a value continuation, then `[[s]] K ⇝* K (cpsVal v)`. -/
theorem WeakSteps.cps_weakSteps {s v K : LambdaTerm} (h : WeakSteps s v) (hv : v.IsValue)
    (hK : K.IsValue) : WeakSteps (.app (cps s) K) (.app K (cpsVal v)) :=
  cps_weakSteps_of_evalCBV (h.toEvalCBV hv) hK

/-- Section 5 application CPS reduction trace (lines 826–838 of `main.tex`):
if `f ⇝* λ. body` and `e ⇝* v` (`v.IsValue`), then for any value continuation `K`,
`[[f e]] K ⇝* [[body[0 := v]]] K`. -/
theorem cps_weakSteps_app {f e body v K : LambdaTerm}
    (hf : WeakSteps f (.lam body)) (he : WeakSteps e v) (hv : v.IsValue) (hK : K.IsValue) :
    WeakSteps (.app (cps (.app f e)) K) (.app (cps (body.subst0 v)) K) := by
  let K₁ : LambdaTerm := lam (app (cps (e.rename Nat.succ))
    (lam (app (app (var 1) (var 0)) ((K.rename Nat.succ).rename Nat.succ))))
  let K₂ : LambdaTerm :=
    lam (app (app ((lam (cps body)).rename Nat.succ) (var 0)) (K.rename Nat.succ))
  have h1 : WeakStep (app (cps (app f e)) K) (app (cps f) K₁) := cps_app_step1 hK
  have h2 : WeakSteps (app (cps f) K₁) (app K₁ (cpsVal (.lam body))) :=
    hf.cps_weakSteps (.lam body) (.lam _)
  have h3 : WeakStep (app K₁ (cpsVal (.lam body))) (app (cps e) K₂) := cps_app_step2 e body K
  have h4 : WeakSteps (app (cps e) K₂) (app K₂ (cpsVal v)) :=
    he.cps_weakSteps hv (.lam _)
  have h5 : WeakStep (app K₂ (cpsVal v)) (app (app (lam (cps body)) (cpsVal v)) K) :=
    cps_app_step3 hv body K
  have h6 : WeakStep (app (app (lam (cps body)) (cpsVal v)) K) (app (cps (body.subst0 v)) K) := by
    rw [cps_subst0 hv body]
    exact .appL (.beta hv.isValue_cpsVal)
  exact (((((WeakSteps.single h1).trans h2).trans (.single h3)).trans h4).trans
    (.single h5)).trans (.single h6)

end LambdaTerm

/-! ### Intrinsically Typed Simply Typed Lambda Calculus and CBV CPS Type Translation -/

/-- Simple types generated from atomic base types `P : Type u` and function arrows `A → B`. -/
inductive SimpleTy (P : Type u) : Type u where
  /-- Base type `base p`. -/
  | base (p : P) : SimpleTy P
  /-- Function type `arr A B`. -/
  | arr (A B : SimpleTy P) : SimpleTy P
  deriving DecidableEq

namespace SimpleTy

variable {P : Type u}

/-- Plotkin CBV value-type translation `A^*` relative to answer type `R`:
- `p^* = p`
- `(A → B)^* = A^* → (B^* → R) → R`. -/
def cpsValueTy (R : SimpleTy P) : SimpleTy P → SimpleTy P
  | base p => base p
  | arr A B => arr (cpsValueTy R A) (arr (arr (cpsValueTy R B) R) R)

/-- Plotkin CBV computation-type translation `((A^* → R) → R)`. -/
def cpsCompTy (R A : SimpleTy P) : SimpleTy P :=
  arr (arr (cpsValueTy R A) R) R

@[simp, grind =] lemma cpsValueTy_base (R : SimpleTy P) (p : P) :
    cpsValueTy R (.base p) = .base p := rfl

@[simp, grind =] lemma cpsValueTy_arr (R A B : SimpleTy P) :
    cpsValueTy R (.arr A B) = .arr (cpsValueTy R A) (arr (arr (cpsValueTy R B) R) R) := rfl

@[simp, grind =] lemma cpsCompTy_def (R A : SimpleTy P) :
    cpsCompTy R A = arr (arr (cpsValueTy R A) R) R := rfl

end SimpleTy

/-- De Bruijn context membership witness `A ∈ Γ`. -/
inductive StlcMem {P : Type u} : SimpleTy P → List (SimpleTy P) → Type u where
  /-- Head variable `0`. -/
  | here {A : SimpleTy P} {Γ : List (SimpleTy P)} : StlcMem A (A :: Γ)
  /-- Weakened variable `n + 1`. -/
  | there {A B : SimpleTy P} {Γ : List (SimpleTy P)} : StlcMem A Γ → StlcMem A (B :: Γ)

/-- Functorial action of `List.map` on `StlcMem`. -/
def StlcMem.map {P : Type u} (f : SimpleTy P → SimpleTy P) {A : SimpleTy P}
    {Γ : List (SimpleTy P)} : StlcMem A Γ → StlcMem (f A) (Γ.map f)
  | .here => .here
  | .there v => .there (v.map f)

/-- Lift a context-membership map under a single type binder. -/
def stlcLiftMem {P : Type u} {A : SimpleTy P} {Γ Δ : List (SimpleTy P)}
    (ρ : ∀ {X}, StlcMem X Γ → StlcMem X Δ) {X : SimpleTy P} :
    StlcMem X (A :: Γ) → StlcMem X (A :: Δ)
  | .here => .here
  | .there m' => .there (ρ m')

/-- Context-membership permutation inserting a type `B` in second position. -/
def stlcInsertSecondMem {P : Type u} {A B : SimpleTy P} {Γ : List (SimpleTy P)}
    {X : SimpleTy P} : StlcMem X (A :: Γ) → StlcMem X (A :: B :: Γ)
  | .here => .here
  | .there m' => .there (.there m')

/-- Intrinsically typed simply-typed lambda calculus terms `StlcTerm Γ A`. -/
inductive StlcTerm {P : Type u} : List (SimpleTy P) → SimpleTy P → Type u where
  /-- Typed variable lookup. -/
  | var {Γ : List (SimpleTy P)} {A : SimpleTy P} : StlcMem A Γ → StlcTerm Γ A
  /-- Typed lambda abstraction. -/
  | lam {Γ : List (SimpleTy P)} {A B : SimpleTy P} : StlcTerm (A :: Γ) B → StlcTerm Γ (.arr A B)
  /-- Typed function application. -/
  | app {Γ : List (SimpleTy P)} {A B : SimpleTy P} :
      StlcTerm Γ (.arr A B) → StlcTerm Γ A → StlcTerm Γ B

namespace StlcTerm

variable {P : Type u}

/-- Context weakening / renaming on `StlcTerm`. -/
def rename {Γ Δ : List (SimpleTy P)} {A : SimpleTy P}
    (ρ : ∀ {X}, StlcMem X Γ → StlcMem X Δ) : StlcTerm Γ A → StlcTerm Δ A
  | .var v => .var (ρ v)
  | .lam body => .lam (body.rename (stlcLiftMem ρ))
  | .app fn arg => .app (fn.rename ρ) (arg.rename ρ)

/-- Weakening by inserting a single type `C` at the head of the context. -/
def weaken1 {Γ : List (SimpleTy P)} {C A : SimpleTy P} (t : StlcTerm Γ A) :
    StlcTerm (C :: Γ) A :=
  t.rename fun m ↦ .there m

/-- Weakening by inserting two types `C₁, C₂` at the head of the context. -/
def weaken2 {Γ : List (SimpleTy P)} {C₁ C₂ A : SimpleTy P} (t : StlcTerm Γ A) :
    StlcTerm (C₁ :: C₂ :: Γ) A :=
  t.rename fun m ↦ .there (.there m)

/-- Type-preserving Plotkin CBV CPS translation on intrinsically typed terms:
maps `StlcTerm Γ A` to `StlcTerm (Γ.map (cpsValueTy R)) (cpsCompTy R A)`. -/
def cps (R : SimpleTy P) {Γ : List (SimpleTy P)} {A : SimpleTy P} :
    StlcTerm Γ A → StlcTerm (Γ.map (SimpleTy.cpsValueTy R)) (SimpleTy.cpsCompTy R A)
  | .var v => .lam (.app (.var .here) (.var (.there (v.map (SimpleTy.cpsValueTy R)))))
  | .lam body =>
      .lam (.app (.var .here) (.lam ((body.cps R).rename stlcInsertSecondMem)))
  | .app fn arg =>
      .lam (.app ((fn.cps R).weaken1)
        (.lam (.app ((arg.cps R).weaken2)
          (.lam (.app (.app (.var (.there .here)) (.var .here)) (.var (.there (.there .here))))))))

end StlcTerm

/-! ### Section 9 Continuation Retraction -/

namespace LambdaCPS

/-- Canonical embedding $a \to \prod_j (a \to A_j) \to A_j$ from Section 9
(`sec:proof-relevance`). -/
def cpsEmbed {ι : Type u} (A : ι → Type v) (i : ι) (x : A i) : ∀ j, (A i → A j) → A j :=
  fun _ k ↦ k x

/-- Canonical retraction $(\prod_j (a \to A_j) \to A_j) \to a$ evaluated at `i` with `id`. -/
def cpsRetract {ι : Type u} (A : ι → Type v) (i : ι) (f : ∀ j, (A i → A j) → A j) : A i :=
  f i id

/-- Definitional unfolding of `LambdaCPS.cpsEmbed`. -/
lemma cpsEmbed_def {ι : Type u} (A : ι → Type v) (i : ι) (x : A i) :
    cpsEmbed A i x = fun _ k ↦ k x := rfl

/-- Definitional unfolding of `LambdaCPS.cpsRetract`. -/
lemma cpsRetract_def {ι : Type u} (A : ι → Type v) (i : ι) (f : ∀ j, (A i → A j) → A j) :
    cpsRetract A i f = f i id := rfl

/-- `cpsRetract` is a left inverse of `cpsEmbed`: $A_i$ is a retract of
$\prod_j (A_i \to A_j) \to A_j$. -/
@[simp, grind =] theorem cpsRetract_cpsEmbed {ι : Type u} (A : ι → Type v) (i : ι) (x : A i) :
    cpsRetract A i (cpsEmbed A i x) = x := rfl

/-- Concrete separation witness showing `cpsEmbed` and `cpsRetract` are not mutual inverses:
there exists `f : ∀ j : Bool, (Bool → Bool) → Bool` with
`cpsEmbed (fun _ ↦ Bool) false (cpsRetract (fun _ ↦ Bool) false f) ≠ f`. -/
theorem exists_cpsEmbed_cpsRetract_ne :
    ∃ f : ∀ j : Bool, ((fun _ : Bool ↦ Bool) false → (fun _ : Bool ↦ Bool) j) →
        (fun _ : Bool ↦ Bool) j,
      cpsEmbed (fun _ : Bool ↦ Bool) false (cpsRetract (fun _ : Bool ↦ Bool) false f) ≠ f := by
  refine ⟨fun j k ↦ match j with | false => k true | true => k false, fun heq ↦ ?_⟩
  have h := congrFun (congrFun heq true) id
  exact Bool.false_ne_true h.symm

end LambdaCPS

end Papers.arxiv_2605_04689
