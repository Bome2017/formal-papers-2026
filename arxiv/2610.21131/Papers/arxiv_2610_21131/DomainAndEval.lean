module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jason Z. S. Hu, "Normalization by Evaluation with Substitutions as Operations",
arXiv:2610.21131 (v1), https://arxiv.org/abs/2610.21131v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2610_21131.Syntax

/-!
# Semantic Domain, Evaluation, Readback, and NbE (`sec_sem.tex`)

This module formalizes Section 5 of Jason Z. S. Hu,
*"Normalization by Evaluation with Substitutions as Operations"* (`arXiv:2610.21131v1`),
under standard Lean axioms.

## Main declarations

* `D`, `Dn`, `Df`, `Env`: semantic domain values, neutrals, annotated normal forms, and
  environments.
* `Eval`, `EvalApp`, `EvalRec`: big-step expression evaluation, application, and `Nat` recursion.
* `ReadNf`, `ReadTy`, `ReadNe`: normal-form, type, and neutral readback relations.
* `evalWk`, `EvalSubst`: weakening and substitution evaluation.
* `Eval.det`, `EvalApp.det`, `EvalRec.det`, `ReadNf.det`, `ReadTy.det`, `ReadNe.det`: determinism.
* `InitEnv`, `Nbe`: initial environment and Normalization by Evaluation relation.

## Source correspondence

* Domain and environments: `\label{def:domain}` (`D`, `Dn`, `Df`, `Env`, `envExt`, `envDrop`).
* Evaluation and readback: `\label{fig:eval}` (`Eval`), `\label{fig:app}` (`EvalApp`),
  `\label{fig:rec}` (`EvalRec`), `\label{fig:readback}` (`ReadNf`, `ReadTy`, `ReadNe`).
* Substitution evaluation and determinism: `sec_sem.tex:406` (`evalSubst_wkToSubst`,
  `evalSubst_id`, `evalSubst_ext`), `\label{lem:det}` (`Eval.det`, `EvalApp.det`, `EvalRec.det`,
  `ReadNf.det`, `ReadTy.det`, `ReadNe.det`).
* Initial environment and NbE: `\label{def:init-env}` (`InitEnv`), `\label{def:nbe}` (`Nbe`).

## Formalization Notes

* In `arXiv:2610.21131v1` (`sec_sem.tex:341–348`, rule `Re-rec`),
  the displayed rule lists four premises leaving `W_T` and `A_z` unbound and reusing `A` for both
  `A_x` and `A_s`, whereas `sec_comp.tex:3997–4006` and `sec_sound.tex:3716–3766` spell out the
  complete eight-premise rule (`ReadNe.recN`). Leaving `W_T` unconstrained violates neutral
  readback determinism (`\label{lem:det}`(6)), witnessed by `readNePrinted_not_det`. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2610_21131

/-! ## Semantic Domain -/

mutual

/-- Semantic domain values `a, b, A, B ∈ D`. -/
inductive D : Type where
  /-- Universe value `U_i`. -/
  | u : ℕ → D
  /-- Natural number type value `N`. -/
  | n : D
  /-- Dependent function type closure `Π(a, T, ρ)`. -/
  | pi : D → Exp → (ℕ → D) → D
  /-- Semantic zero `ze`. -/
  | ze : D
  /-- Semantic successor `su(a)`. -/
  | su : D → D
  /-- Lambda closure `λ(t, ρ)`. -/
  | lam : Exp → (ℕ → D) → D
  /-- Reflected neutral value `↑^A(e)` annotated with semantic type `A`. -/
  | up : D → Dn → D

/-- Semantic neutral values `e ∈ D_n`. -/
inductive Dn : Type where
  /-- Generic free variable `ℓ_n` at de Bruijn level `n`. -/
  | var : ℕ → Dn
  /-- Neutral application `e $ d`. -/
  | app : Dn → Df → Dn
  /-- Neutral `Nat` recursion `rec(T, a_z, s, ρ, e)`. -/
  | recN : Exp → D → Exp → (ℕ → D) → Dn → Dn

/-- Annotated semantic normal forms `d ∈ D_f`. -/
inductive Df : Type where
  /-- Reified value `↓^A(a)` pairing semantic type `A` and value `a`. -/
  | down : D → D → Df

end

/-! ## Environments -/

/-- Semantic environments `ρ ∈ Env = ℕ → D`. -/
abbrev Env : Type := ℕ → D

/-- Environment extension `(ρ, a/x)` at index `0`. -/
@[expose] def envExt (ρ : Env) (a : D) : Env
  | 0 => a
  | y + 1 => ρ y

/-- Environment drop operation `ρ[⇑](x) = ρ(x + 1)`. -/
@[expose] def envDrop (ρ : Env) : Env := fun x => ρ (x + 1)

@[simp]
theorem envExt_zero (ρ : Env) (a : D) : envExt ρ a 0 = a := rfl

@[simp]
theorem envExt_succ (ρ : Env) (a : D) (y : ℕ) : envExt ρ a (y + 1) = ρ y := rfl

@[simp]
theorem envDrop_apply (ρ : Env) (x : ℕ) : envDrop ρ x = ρ (x + 1) := rfl

@[simp]
theorem envDrop_envExt (ρ : Env) (a : D) : envDrop (envExt ρ a) = ρ := by
  funext x
  rfl

/-! ## Evaluation, Application, and Recursion -/

mutual

/-- Big-step expression evaluation `⟦t⟧ρ ↘ a`. -/
inductive Eval : Exp → Env → D → Prop where
  /-- Rule `ev-var`: `⟦x⟧ρ ↘ ρ(x)`. -/
  | var (x : ℕ) (ρ : Env) : Eval (.var x) ρ (ρ x)
  /-- Rule `ev-U`: `⟦Ty_i⟧ρ ↘ U_i`. -/
  | u (i : ℕ) (ρ : Env) : Eval (.ty i) ρ (.u i)
  /-- Rule `ev-N`: `⟦Nat⟧ρ ↘ N`. -/
  | n (ρ : Env) : Eval .nat ρ .n
  /-- Rule `ev-Pi`: `⟦S⟧ρ ↘ a ⟹ ⟦Π(x:S). T⟧ρ ↘ Π(a, T, ρ)`. -/
  | pi {S : Exp} (T : Exp) {ρ : Env} {a : D} :
      Eval S ρ a → Eval (.pi S T) ρ (.pi a T ρ)
  /-- Rule `ev-ze`: `⟦ze⟧ρ ↘ ze`. -/
  | ze (ρ : Env) : Eval .ze ρ .ze
  /-- Rule `ev-su`: `⟦t⟧ρ ↘ a ⟹ ⟦su(t)⟧ρ ↘ su(a)`. -/
  | su {t : Exp} {ρ : Env} {a : D} :
      Eval t ρ a → Eval (.su t) ρ (.su a)
  /-- Rule `ev-lam`: `⟦λ x. t⟧ρ ↘ λ(t, ρ)`. -/
  | lam (t : Exp) (ρ : Env) : Eval (.lam t) ρ (.lam t ρ)
  /-- Rule `ev-app`: `⟦r⟧ρ ↘ f`, `⟦s⟧ρ ↘ a`, `f · a ↘ b ⟹ ⟦r s⟧ρ ↘ b`. -/
  | app {r s : Exp} {ρ : Env} {f a b : D} :
      Eval r ρ f → Eval s ρ a → EvalApp f a b → Eval (.app r s) ρ b
  /-- Rule `ev-rec`: `⟦t⟧ρ ↘ a`, `rec(a, T, z, s, ρ) ↘ b ⟹ ⟦elim_N(x.T, z, x y.s, t)⟧ρ ↘ b`. -/
  | recN {T z s t : Exp} {ρ : Env} {a b : D} :
      Eval t ρ a → EvalRec a T z s ρ b → Eval (.elimN T z s t) ρ b

/-- Big-step semantic application `f · a ↘ b`. -/
inductive EvalApp : D → D → D → Prop where
  /-- Rule `app-lam`: `⟦t⟧(ρ, a/x_0) ↘ b ⟹ λ(t, ρ) · a ↘ b`. -/
  | lam {t : Exp} {ρ : Env} {a b : D} :
      Eval t (envExt ρ a) b → EvalApp (.lam t ρ) a b
  /-- Rule `app-ne`: `⟦T⟧(ρ, a/x_0) ↘ B ⟹ ↑^{Π(A, T, ρ)}(e) · a ↘ ↑^B(e $ ↓^A(a))`. -/
  | ne {A : D} {T : Exp} {ρ : Env} {e : Dn} {a B : D} :
      Eval T (envExt ρ a) B →
      EvalApp (.up (.pi A T ρ) e) a (.up B (.app e (.down A a)))

/-- Big-step semantic `Nat` recursion `rec(a, T, z, s, ρ) ↘ b`. -/
inductive EvalRec : D → Exp → Exp → Exp → Env → D → Prop where
  /-- Rule `rec-ze`: `⟦z⟧ρ ↘ b ⟹ rec(ze, T, z, s, ρ) ↘ b`. -/
  | ze (T : Exp) {z : Exp} (s : Exp) {ρ : Env} {b : D} :
      Eval z ρ b → EvalRec .ze T z s ρ b
  /-- Rule `rec-su`: `rec(a, T, z, s, ρ) ↘ b`, `⟦s⟧(ρ, a/x, b/y) ↘ b' ⟹
  rec(su(a), T, z, s, ρ) ↘ b'`. -/
  | su {a : D} {T z s : Exp} {ρ : Env} {b b' : D} :
      EvalRec a T z s ρ b →
      Eval s (envExt (envExt ρ a) b) b' →
      EvalRec (.su a) T z s ρ b'
  /-- Rule `rec-ne`: `⟦z⟧ρ ↘ a_z`, `⟦T⟧(ρ, ↑^N(e)/x) ↘ A ⟹
  rec(↑^N(e), T, z, s, ρ) ↘ ↑^A(rec(T, a_z, s, ρ, e))`. -/
  | ne {e : Dn} {T z : Exp} (s : Exp) {ρ : Env} {az A : D} :
      Eval z ρ az →
      Eval T (envExt ρ (.up .n e)) A →
      EvalRec (.up .n e) T z s ρ (.up A (.recN T az s ρ e))

end

/-! ## Readback -/

mutual

/-- Normal-form readback `R^nf_n(d) ↘ w`. -/
inductive ReadNf : ℕ → Df → Exp → Prop where
  /-- Rule `Rf-Ty`: `R^ty_n(A) ↘ W ⟹ R^nf_n(↓^{U_i}(A)) ↘ W`. -/
  | ty {n : ℕ} (i : ℕ) {A : D} {W : Exp} :
      ReadTy n A W → ReadNf n (.down (.u i) A) W
  /-- Rule `Rf-N-ze`: `R^nf_n(↓^N(ze)) ↘ ze`. -/
  | nZe (n : ℕ) : ReadNf n (.down .n .ze) .ze
  /-- Rule `Rf-N-su`: `R^nf_n(↓^N(a)) ↘ w ⟹ R^nf_n(↓^N(su(a))) ↘ su(w)`. -/
  | nSu {n : ℕ} {a : D} {w : Exp} :
      ReadNf n (.down .n a) w → ReadNf n (.down .n (.su a)) (.su w)
  /-- Rule `Rf-N-ne`: `R^ne_n(e) ↘ u ⟹ R^nf_n(↓^N(↑^B(e))) ↘ u`. -/
  | nNe {n : ℕ} (B : D) {e : Dn} {u : Exp} :
      ReadNe n e u → ReadNf n (.down .n (.up B e)) u
  /-- Rule `Rf-Pi`: `f · ↑^A(ℓ_n) ↘ b`, `⟦T⟧(ρ, ↑^A(ℓ_n)/x) ↘ B`, `R^nf_{n+1}(↓^B(b)) ↘ w ⟹
  R^nf_n(↓^{Π(A, T, ρ)}(f)) ↘ λ x. w`. -/
  | pi {n : ℕ} {A : D} {T : Exp} {ρ : Env} {f b B : D} {w : Exp} :
      EvalApp f (.up A (.var n)) b →
      Eval T (envExt ρ (.up A (.var n))) B →
      ReadNf (n + 1) (.down B b) w →
      ReadNf n (.down (.pi A T ρ) f) (.lam w)
  /-- Rule `Rf-ne`: `R^ne_n(e) ↘ u ⟹ R^nf_n(↓^{↑^A(e')}(↑^B(e))) ↘ u`. -/
  | ne {n : ℕ} (A : D) (e' : Dn) (B : D) {e : Dn} {u : Exp} :
      ReadNe n e u → ReadNf n (.down (.up A e') (.up B e)) u

/-- Type readback `R^ty_n(A) ↘ W`. -/
inductive ReadTy : ℕ → D → Exp → Prop where
  /-- Rule `Rty-N`: `R^ty_n(N) ↘ Nat`. -/
  | n (n : ℕ) : ReadTy n .n .nat
  /-- Rule `Rty-U`: `R^ty_n(U_i) ↘ Ty_i`. -/
  | u (n i : ℕ) : ReadTy n (.u i) (.ty i)
  /-- Rule `Rty-Pi`: `R^ty_n(a) ↘ W_S`, `⟦T⟧(ρ, ↑^a(ℓ_n)/x) ↘ B`, `R^ty_{n+1}(B) ↘ W_T ⟹
  R^ty_n(Π(a, T, ρ)) ↘ Π(x:W_S). W_T`. -/
  | pi {n : ℕ} {a : D} {T : Exp} {ρ : Env} {WS WT : Exp} {B : D} :
      ReadTy n a WS →
      Eval T (envExt ρ (.up a (.var n))) B →
      ReadTy (n + 1) B WT →
      ReadTy n (.pi a T ρ) (.pi WS WT)
  /-- Rule `Rty-ne`: `R^ne_n(e) ↘ u ⟹ R^ty_n(↑^A(e)) ↘ u`. -/
  | ne {n : ℕ} (A : D) {e : Dn} {u : Exp} :
      ReadNe n e u → ReadTy n (.up A e) u

/-- Neutral readback `R^ne_n(e) ↘ u`. -/
inductive ReadNe : ℕ → Dn → Exp → Prop where
  /-- Rule `Re-var`: `R^ne_n(ℓ_k) ↘ x_{n - k - 1}`. -/
  | var (n k : ℕ) : ReadNe n (.var k) (.var (n - k - 1))
  /-- Rule `Re-app`: `R^ne_n(e) ↘ u`, `R^nf_n(d) ↘ w ⟹ R^ne_n(e $ d) ↘ u w`. -/
  | app {n : ℕ} {e : Dn} {d : Df} {u w : Exp} :
      ReadNe n e u → ReadNf n d w → ReadNe n (.app e d) (.app u w)
  /-- Rule `Re-rec`: reads back the motive `T`, zero branch `a_z`, step branch `s`, and neutral
  scrutinee `e`. -/
  | recN {n : ℕ} {T : Exp} {az : D} {s : Exp} {ρ : Env} {e : Dn}
      {Ax Az bs As : D} {WT wz ws u : Exp} :
      Eval T (envExt ρ (.up .n (.var n))) Ax →
      ReadTy (n + 1) Ax WT →
      Eval T (envExt ρ .ze) Az →
      ReadNf n (.down Az az) wz →
      Eval s (envExt (envExt ρ (.up .n (.var n))) (.up Ax (.var (n + 1)))) bs →
      Eval T (envExt ρ (.su (.up .n (.var n)))) As →
      ReadNf (n + 2) (.down As bs) ws →
      ReadNe n e u →
      ReadNe n (.recN T az s ρ e) (.elimN WT wz ws u)

end

/-! ## Weakening and Substitution Evaluation -/

/-- Evaluation of a weakening `ψ` in an environment `ρ`: `⟦ψ⟧ρ(x) = ρ(ψ(x))`. -/
@[expose] def evalWk (ψ : Wk) (ρ : Env) : Env := fun x => ρ (ψ x)

@[simp]
theorem evalWk_apply (ψ : Wk) (ρ : Env) (x : ℕ) : evalWk ψ ρ x = ρ (ψ x) := rfl

@[simp]
theorem evalWk_id (ρ : Env) : evalWk wkId ρ = ρ := rfl

@[simp]
theorem evalWk_shift (ρ : Env) : evalWk wkShift ρ = envDrop ρ := rfl

@[simp]
theorem evalWk_comp (φ ψ : Wk) (ρ : Env) :
    evalWk (wkComp φ ψ) ρ = evalWk φ (evalWk ψ ρ) := rfl

/-- Pointwise evaluation of a substitution `σ` in an environment `ρ`, written `⟦σ⟧ρ ↘ ρ'`. -/
def EvalSubst (σ : Subst) (ρ ρ' : Env) : Prop :=
  ∀ x : ℕ, Eval (σ x) ρ (ρ' x)

@[simp]
theorem evalSubst_iff {σ : Subst} {ρ ρ' : Env} :
    EvalSubst σ ρ ρ' ↔ ∀ x : ℕ, Eval (σ x) ρ (ρ' x) :=
  Iff.rfl

/-- Componentwise evaluation judgment from `EvalSubst`. -/
theorem EvalSubst.eval {σ : Subst} {ρ ρ' : Env} (h : EvalSubst σ ρ ρ') (x : ℕ) :
    Eval (σ x) ρ (ρ' x) :=
  h x

/-- `⟦ι(ψ)⟧ρ ↘ ⟦ψ⟧ρ`. -/
theorem evalSubst_wkToSubst (ψ : Wk) (ρ : Env) :
    EvalSubst (wkToSubst ψ) ρ (evalWk ψ ρ) :=
  fun x => Eval.var (ψ x) ρ

/-- `⟦id⟧ρ ↘ ρ`. -/
theorem evalSubst_id (ρ : Env) : EvalSubst substId ρ ρ :=
  fun x => Eval.var x ρ

/-- If `⟦σ⟧ρ ↘ ρ'` and `⟦t⟧ρ ↘ a`, then
`⟦σ, t/x⟧ρ ↘ (ρ', a/x)`. -/
theorem evalSubst_ext {σ : Subst} {ρ ρ' : Env} {t : Exp} {a : D}
    (hσ : EvalSubst σ ρ ρ') (ht : Eval t ρ a) :
    EvalSubst (substExt σ t) ρ (envExt ρ' a)
  | 0 => ht
  | x + 1 => hσ x

/-- Single substitution evaluation:
if `⟦s⟧ρ ↘ a`, then `⟦[s/x]⟧ρ ↘ (ρ, a/x)`. -/
theorem evalSubst_single {s : Exp} {ρ : Env} {a : D} (hs : Eval s ρ a) :
    EvalSubst (substSingle s) ρ (envExt ρ a) :=
  evalSubst_ext (evalSubst_id ρ) hs

/-- Shift evaluation: `⟦⇑⟧(ρ, a/x) ↘ ρ`. -/
theorem evalSubst_shift (ρ : Env) (a : D) :
    EvalSubst (wkToSubst wkShift) (envExt ρ a) ρ := by
  intro x
  exact Eval.var (x + 1) (envExt ρ a)

/-! ## Determinism -/

/-- Mutual determinism proof for `Eval`, `EvalApp`, and `EvalRec` via `Eval.rec`, `EvalApp.rec`,
and `EvalRec.rec`. -/
theorem eval_det_mutual :
    (∀ {t : Exp} {ρ : Env} {a : D}, Eval t ρ a → ∀ {a' : D}, Eval t ρ a' → a = a') ∧
    (∀ {f a b : D}, EvalApp f a b → ∀ {b' : D}, EvalApp f a b' → b = b') ∧
    (∀ {a : D} {T z s : Exp} {ρ : Env} {b : D},
      EvalRec a T z s ρ b → ∀ {b' : D}, EvalRec a T z s ρ b' → b = b') := by
  have step_var : ∀ (x : ℕ) (ρ : Env) {a' : D}, Eval (.var x) ρ a' → ρ x = a' := by
    intro x ρ a' h2; cases h2; rfl
  have step_u : ∀ (i : ℕ) (ρ : Env) {a' : D}, Eval (.ty i) ρ a' → D.u i = a' := by
    intro i ρ a' h2; cases h2; rfl
  have step_n : ∀ (ρ : Env) {a' : D}, Eval .nat ρ a' → D.n = a' := by
    intro ρ a' h2; cases h2; rfl
  have step_pi : ∀ {S : Exp} (T : Exp) {ρ : Env} {a : D},
      Eval S ρ a → (∀ {a' : D}, Eval S ρ a' → a = a') →
      ∀ {a' : D}, Eval (.pi S T) ρ a' → D.pi a T ρ = a' := by
    intro S T ρ a _ ihS a' h2
    cases h2 with
    | pi _ hS2 => rw [ihS hS2]
  have step_ze : ∀ (ρ : Env) {a' : D}, Eval .ze ρ a' → D.ze = a' := by
    intro ρ a' h2; cases h2; rfl
  have step_su : ∀ {t : Exp} {ρ : Env} {a : D},
      Eval t ρ a → (∀ {a' : D}, Eval t ρ a' → a = a') →
      ∀ {a' : D}, Eval (.su t) ρ a' → D.su a = a' := by
    intro t ρ a _ iht a' h2
    cases h2 with
    | su ht2 => rw [iht ht2]
  have step_lam : ∀ (t : Exp) (ρ : Env) {a' : D}, Eval (.lam t) ρ a' → D.lam t ρ = a' := by
    intro t ρ a' h2; cases h2; rfl
  have step_app : ∀ {r s : Exp} {ρ : Env} {f a b : D},
      Eval r ρ f → Eval s ρ a → EvalApp f a b →
      (∀ {f' : D}, Eval r ρ f' → f = f') →
      (∀ {a' : D}, Eval s ρ a' → a = a') →
      (∀ {b' : D}, EvalApp f a b' → b = b') →
      ∀ {b' : D}, Eval (.app r s) ρ b' → b = b' := by
    intro r s ρ f a b _ _ _ ihr ihs ihapp b' h2
    cases h2 with
    | app hr2 hs2 happ2 =>
      cases ihr hr2
      cases ihs hs2
      exact ihapp happ2
  have step_recN : ∀ {T z s t : Exp} {ρ : Env} {a b : D},
      Eval t ρ a → EvalRec a T z s ρ b →
      (∀ {a' : D}, Eval t ρ a' → a = a') →
      (∀ {b' : D}, EvalRec a T z s ρ b' → b = b') →
      ∀ {b' : D}, Eval (.elimN T z s t) ρ b' → b = b' := by
    intro T z s t ρ a b _ _ iht ihrec b' h2
    cases h2 with
    | recN ht2 hrec2 =>
      cases iht ht2
      exact ihrec hrec2
  have step_app_lam : ∀ {t : Exp} {ρ : Env} {a b : D},
      Eval t (envExt ρ a) b →
      (∀ {b' : D}, Eval t (envExt ρ a) b' → b = b') →
      ∀ {b' : D}, EvalApp (.lam t ρ) a b' → b = b' := by
    intro t ρ a b _ iht b' h2
    cases h2 with
    | lam ht2 => exact iht ht2
  have step_app_ne : ∀ {A : D} {T : Exp} {ρ : Env} {e : Dn} {a B : D},
      Eval T (envExt ρ a) B →
      (∀ {B' : D}, Eval T (envExt ρ a) B' → B = B') →
      ∀ {b' : D}, EvalApp (.up (.pi A T ρ) e) a b' →
        D.up B (.app e (.down A a)) = b' := by
    intro A T ρ e a B _ ihT b' h2
    cases h2 with
    | ne hT2 => rw [ihT hT2]
  have step_rec_ze : ∀ (T : Exp) {z : Exp} (s : Exp) {ρ : Env} {b : D},
      Eval z ρ b → (∀ {b' : D}, Eval z ρ b' → b = b') →
      ∀ {b' : D}, EvalRec .ze T z s ρ b' → b = b' := by
    intro T z s ρ b _ ihz b' h2
    cases h2 with
    | ze _ _ hz2 => exact ihz hz2
  have step_rec_su : ∀ {a : D} {T z s : Exp} {ρ : Env} {b b' : D},
      EvalRec a T z s ρ b → Eval s (envExt (envExt ρ a) b) b' →
      (∀ {b₂ : D}, EvalRec a T z s ρ b₂ → b = b₂) →
      (∀ {b'₂ : D}, Eval s (envExt (envExt ρ a) b) b'₂ → b' = b'₂) →
      ∀ {b'₂ : D}, EvalRec (.su a) T z s ρ b'₂ → b' = b'₂ := by
    intro a T z s ρ b b' _ _ ihrec ihs b'₂ h2
    cases h2 with
    | su hrec2 hs2 =>
      cases ihrec hrec2
      exact ihs hs2
  have step_rec_ne : ∀ {e : Dn} {T z : Exp} (s : Exp) {ρ : Env} {az A : D},
      Eval z ρ az → Eval T (envExt ρ (.up .n e)) A →
      (∀ {az' : D}, Eval z ρ az' → az = az') →
      (∀ {A' : D}, Eval T (envExt ρ (.up .n e)) A' → A = A') →
      ∀ {b' : D}, EvalRec (.up .n e) T z s ρ b' →
        D.up A (.recN T az s ρ e) = b' := by
    intro e T z s ρ az A _ _ ihz ihT b' h2
    cases h2 with
    | ne _ hz2 hT2 => rw [ihz hz2, ihT hT2]
  refine ⟨fun h1 => @Eval.rec
      (fun t ρ a _ => ∀ {a' : D}, Eval t ρ a' → a = a')
      (fun f a b _ => ∀ {b' : D}, EvalApp f a b' → b = b')
      (fun a T z s ρ b _ => ∀ {b' : D}, EvalRec a T z s ρ b' → b = b')
      step_var step_u step_n step_pi step_ze step_su step_lam step_app step_recN
      step_app_lam step_app_ne step_rec_ze step_rec_su step_rec_ne _ _ _ h1,
    fun h1 => @EvalApp.rec
      (fun t ρ a _ => ∀ {a' : D}, Eval t ρ a' → a = a')
      (fun f a b _ => ∀ {b' : D}, EvalApp f a b' → b = b')
      (fun a T z s ρ b _ => ∀ {b' : D}, EvalRec a T z s ρ b' → b = b')
      step_var step_u step_n step_pi step_ze step_su step_lam step_app step_recN
      step_app_lam step_app_ne step_rec_ze step_rec_su step_rec_ne _ _ _ h1,
    fun h1 => @EvalRec.rec
      (fun t ρ a _ => ∀ {a' : D}, Eval t ρ a' → a = a')
      (fun f a b _ => ∀ {b' : D}, EvalApp f a b' → b = b')
      (fun a T z s ρ b _ => ∀ {b' : D}, EvalRec a T z s ρ b' → b = b')
      step_var step_u step_n step_pi step_ze step_su step_lam step_app step_recN
      step_app_lam step_app_ne step_rec_ze step_rec_su step_rec_ne _ _ _ _ _ _ h1⟩

/-- Determinism of expression evaluation `⟦t⟧ρ ↘ a`. -/
theorem Eval.det {t : Exp} {ρ : Env} {a a' : D}
    (h1 : Eval t ρ a) (h2 : Eval t ρ a') : a = a' :=
  eval_det_mutual.1 h1 h2

/-- Determinism of semantic application `f · a ↘ b`. -/
theorem EvalApp.det {f a b b' : D}
    (h1 : EvalApp f a b) (h2 : EvalApp f a b') : b = b' :=
  eval_det_mutual.2.1 h1 h2

/-- Determinism of semantic recursion
`rec(a, T, z, s, ρ) ↘ b`. -/
theorem EvalRec.det {a : D} {T z s : Exp} {ρ : Env} {b b' : D}
    (h1 : EvalRec a T z s ρ b) (h2 : EvalRec a T z s ρ b') : b = b' :=
  eval_det_mutual.2.2 h1 h2

/-- Mutual determinism proof for `ReadNf`, `ReadTy`, and `ReadNe` via `ReadNf.rec`, `ReadTy.rec`,
and `ReadNe.rec`. -/
theorem read_det_mutual :
    (∀ {n : ℕ} {d : Df} {w : Exp}, ReadNf n d w → ∀ {w' : Exp}, ReadNf n d w' → w = w') ∧
    (∀ {n : ℕ} {A : D} {W : Exp}, ReadTy n A W → ∀ {W' : Exp}, ReadTy n A W' → W = W') ∧
    (∀ {n : ℕ} {e : Dn} {u : Exp}, ReadNe n e u → ∀ {u' : Exp}, ReadNe n e u' → u = u') := by
  have step_ty : ∀ {n : ℕ} (i : ℕ) {A : D} {W : Exp},
      ReadTy n A W → (∀ {W' : Exp}, ReadTy n A W' → W = W') →
      ∀ {w' : Exp}, ReadNf n (.down (.u i) A) w' → W = w' := by
    intro n i A W _ ihA w' h2
    cases h2 with
    | ty _ hA2 => exact ihA hA2
  have step_nZe : ∀ (n : ℕ) {w' : Exp}, ReadNf n (.down .n .ze) w' → Exp.ze = w' := by
    intro n w' h2; cases h2; rfl
  have step_nSu : ∀ {n : ℕ} {a : D} {w : Exp},
      ReadNf n (.down .n a) w → (∀ {w' : Exp}, ReadNf n (.down .n a) w' → w = w') →
      ∀ {w' : Exp}, ReadNf n (.down .n (.su a)) w' → Exp.su w = w' := by
    intro n a w _ iha w' h2
    cases h2 with
    | nSu ha2 => rw [iha ha2]
  have step_nNe : ∀ {n : ℕ} (B : D) {e : Dn} {u : Exp},
      ReadNe n e u → (∀ {u' : Exp}, ReadNe n e u' → u = u') →
      ∀ {w' : Exp}, ReadNf n (.down .n (.up B e)) w' → u = w' := by
    intro n B e u _ ihe w' h2
    cases h2 with
    | nNe _ he2 => exact ihe he2
  have step_pi : ∀ {n : ℕ} {A : D} {T : Exp} {ρ : Env} {f b B : D} {w : Exp},
      EvalApp f (.up A (.var n)) b →
      Eval T (envExt ρ (.up A (.var n))) B →
      ReadNf (n + 1) (.down B b) w →
      (∀ {w' : Exp}, ReadNf (n + 1) (.down B b) w' → w = w') →
      ∀ {w' : Exp}, ReadNf n (.down (.pi A T ρ) f) w' → Exp.lam w = w' := by
    intro n A T ρ f b B w happ1 hT1 _ ihw w' h2
    cases h2 with
    | pi happ2 hT2 hw2 =>
      cases happ1.det happ2
      cases hT1.det hT2
      rw [ihw hw2]
  have step_ne : ∀ {n : ℕ} (A : D) (e' : Dn) (B : D) {e : Dn} {u : Exp},
      ReadNe n e u → (∀ {u' : Exp}, ReadNe n e u' → u = u') →
      ∀ {w' : Exp}, ReadNf n (.down (.up A e') (.up B e)) w' → u = w' := by
    intro n A e' B e u _ ihe w' h2
    cases h2 with
    | ne _ _ _ he2 => exact ihe he2
  have step_rty_n : ∀ (n : ℕ) {W' : Exp}, ReadTy n .n W' → Exp.nat = W' := by
    intro n W' h2; cases h2; rfl
  have step_rty_u : ∀ (n i : ℕ) {W' : Exp}, ReadTy n (.u i) W' → Exp.ty i = W' := by
    intro n i W' h2; cases h2; rfl
  have step_rty_pi : ∀ {n : ℕ} {a : D} {T : Exp} {ρ : Env} {WS WT : Exp} {B : D},
      ReadTy n a WS → Eval T (envExt ρ (.up a (.var n))) B → ReadTy (n + 1) B WT →
      (∀ {WS' : Exp}, ReadTy n a WS' → WS = WS') →
      (∀ {WT' : Exp}, ReadTy (n + 1) B WT' → WT = WT') →
      ∀ {W' : Exp}, ReadTy n (.pi a T ρ) W' → Exp.pi WS WT = W' := by
    intro n a T ρ WS WT B _ hT1 _ iha ihB W' h2
    cases h2 with
    | pi ha2 hT2 hB2 =>
      cases iha ha2
      cases hT1.det hT2
      rw [ihB hB2]
  have step_rty_ne : ∀ {n : ℕ} (A : D) {e : Dn} {u : Exp},
      ReadNe n e u → (∀ {u' : Exp}, ReadNe n e u' → u = u') →
      ∀ {W' : Exp}, ReadTy n (.up A e) W' → u = W' := by
    intro n A e u _ ihe W' h2
    cases h2 with
    | ne _ he2 => exact ihe he2
  have step_rne_var : ∀ (n k : ℕ) {u' : Exp},
      ReadNe n (.var k) u' → Exp.var (n - k - 1) = u' := by
    intro n k u' h2; cases h2; rfl
  have step_rne_app : ∀ {n : ℕ} {e : Dn} {d : Df} {u w : Exp},
      ReadNe n e u → ReadNf n d w →
      (∀ {u' : Exp}, ReadNe n e u' → u = u') →
      (∀ {w' : Exp}, ReadNf n d w' → w = w') →
      ∀ {u' : Exp}, ReadNe n (.app e d) u' → Exp.app u w = u' := by
    intro n e d u w _ _ ihe ihd u' h2
    cases h2 with
    | app he2 hd2 => rw [ihe he2, ihd hd2]
  have step_rne_recN : ∀ {n : ℕ} {T : Exp} {az : D} {s : Exp} {ρ : Env} {e : Dn}
      {Ax Az bs As : D} {WT wz ws u : Exp},
      Eval T (envExt ρ (.up .n (.var n))) Ax →
      ReadTy (n + 1) Ax WT →
      Eval T (envExt ρ .ze) Az →
      ReadNf n (.down Az az) wz →
      Eval s (envExt (envExt ρ (.up .n (.var n))) (.up Ax (.var (n + 1)))) bs →
      Eval T (envExt ρ (.su (.up .n (.var n)))) As →
      ReadNf (n + 2) (.down As bs) ws →
      ReadNe n e u →
      (∀ {WT' : Exp}, ReadTy (n + 1) Ax WT' → WT = WT') →
      (∀ {wz' : Exp}, ReadNf n (.down Az az) wz' → wz = wz') →
      (∀ {ws' : Exp}, ReadNf (n + 2) (.down As bs) ws' → ws = ws') →
      (∀ {u' : Exp}, ReadNe n e u' → u = u') →
      ∀ {u' : Exp}, ReadNe n (.recN T az s ρ e) u' → Exp.elimN WT wz ws u = u' := by
    intro n T az s ρ e Ax Az bs As WT wz ws u
      hAx1 _ hAz1 _ hbs1 hAs1 _ _ ihWT ihwz ihws ihe u' h2
    cases h2 with
    | recN hAx2 hWT2 hAz2 hwz2 hbs2 hAs2 hws2 he2 =>
      cases hAx1.det hAx2
      cases hAz1.det hAz2
      cases hAs1.det hAs2
      cases hbs1.det hbs2
      rw [ihWT hWT2, ihwz hwz2, ihws hws2, ihe he2]
  refine ⟨fun h1 => @ReadNf.rec
      (fun n d w _ => ∀ {w' : Exp}, ReadNf n d w' → w = w')
      (fun n A W _ => ∀ {W' : Exp}, ReadTy n A W' → W = W')
      (fun n e u _ => ∀ {u' : Exp}, ReadNe n e u' → u = u')
      step_ty step_nZe step_nSu step_nNe step_pi step_ne
      step_rty_n step_rty_u step_rty_pi step_rty_ne
      step_rne_var step_rne_app step_rne_recN _ _ _ h1,
    fun h1 => @ReadTy.rec
      (fun n d w _ => ∀ {w' : Exp}, ReadNf n d w' → w = w')
      (fun n A W _ => ∀ {W' : Exp}, ReadTy n A W' → W = W')
      (fun n e u _ => ∀ {u' : Exp}, ReadNe n e u' → u = u')
      step_ty step_nZe step_nSu step_nNe step_pi step_ne
      step_rty_n step_rty_u step_rty_pi step_rty_ne
      step_rne_var step_rne_app step_rne_recN _ _ _ h1,
    fun h1 => @ReadNe.rec
      (fun n d w _ => ∀ {w' : Exp}, ReadNf n d w' → w = w')
      (fun n A W _ => ∀ {W' : Exp}, ReadTy n A W' → W = W')
      (fun n e u _ => ∀ {u' : Exp}, ReadNe n e u' → u = u')
      step_ty step_nZe step_nSu step_nNe step_pi step_ne
      step_rty_n step_rty_u step_rty_pi step_rty_ne
      step_rne_var step_rne_app step_rne_recN _ _ _ h1⟩

/-- Determinism of normal-form readback `R^nf_n(d) ↘ w`. -/
theorem ReadNf.det {n : ℕ} {d : Df} {w w' : Exp}
    (h1 : ReadNf n d w) (h2 : ReadNf n d w') : w = w' :=
  read_det_mutual.1 h1 h2

/-- Determinism of type readback `R^ty_n(A) ↘ W`. -/
theorem ReadTy.det {n : ℕ} {A : D} {W W' : Exp}
    (h1 : ReadTy n A W) (h2 : ReadTy n A W') : W = W' :=
  read_det_mutual.2.1 h1 h2

/-- Determinism of neutral readback `R^ne_n(e) ↘ u`. -/
theorem ReadNe.det {n : ℕ} {e : Dn} {u u' : Exp}
    (h1 : ReadNe n e u) (h2 : ReadNe n e u') : u = u' :=
  read_det_mutual.2.2 h1 h2

/-- Determinism of substitution evaluation `⟦σ⟧ρ ↘ ρ'`. -/
theorem EvalSubst.det {σ : Subst} {ρ ρ₁ ρ₂ : Env}
    (h1 : EvalSubst σ ρ ρ₁) (h2 : EvalSubst σ ρ ρ₂) : ρ₁ = ρ₂ := by
  funext x
  exact (h1 x).det (h2 x)

/-! ## Initial Environment and NbE -/

/-- Relational specification of the initial environment `↑^Γ ↘ ρ`. -/
inductive InitEnv : Ctx → Env → Prop where
  /-- Empty context: `↑^·(x) = ze`. -/
  | nil : InitEnv [] (fun _ => .ze)
  /-- Extended context: if `↑^Γ ↘ ρ` and `⟦T⟧ρ ↘ A`, then
  `↑^{Γ, x : T} ↘ (ρ, ↑^A(ℓ_{|Γ|})/x)`. -/
  | cons {Γ : Ctx} {T : Exp} {ρ : Env} {A : D} :
      InitEnv Γ ρ →
      Eval T ρ A →
      InitEnv (T :: Γ) (envExt ρ (.up A (.var Γ.length)))

/-- Determinism of the initial environment `↑^Γ`. -/
theorem InitEnv.det {Γ : Ctx} {ρ₁ ρ₂ : Env}
    (h1 : InitEnv Γ ρ₁) (h2 : InitEnv Γ ρ₂) : ρ₁ = ρ₂ := by
  induction h1 generalizing ρ₂ with
  | nil =>
    cases h2
    rfl
  | cons hΓ1 hT1 ih =>
    cases h2 with
    | cons hΓ2 hT2 =>
      have hρ := ih hΓ2
      subst hρ
      rw [hT1.det hT2]

/-- The Normalization by Evaluation relation
`nbe^T_Γ(t) ↘ w`, defined as `R^nf_{|Γ|}(↓^{⟦T⟧↑^Γ}(⟦t⟧↑^Γ)) ↘ w`. -/
def Nbe (Γ : Ctx) (t T w : Exp) : Prop :=
  ∃ ρ A a, InitEnv Γ ρ ∧ Eval T ρ A ∧ Eval t ρ a ∧ ReadNf Γ.length (.down A a) w

/-- Definitional characterization of `Nbe Γ t T w`. -/
@[simp]
theorem nbe_iff {Γ : Ctx} {t T w : Exp} :
    Nbe Γ t T w ↔
      ∃ ρ A a, InitEnv Γ ρ ∧ Eval T ρ A ∧ Eval t ρ a ∧ ReadNf Γ.length (.down A a) w :=
  Iff.rfl

/-- Determinism of the NbE procedure: if `nbe^T_Γ(t) ↘ w₁` and `nbe^T_Γ(t) ↘ w₂`,
then `w₁ = w₂`. -/
theorem Nbe.det {Γ : Ctx} {t T w₁ w₂ : Exp}
    (h1 : Nbe Γ t T w₁) (h2 : Nbe Γ t T w₂) : w₁ = w₂ := by
  rcases h1 with ⟨ρ₁, A₁, a₁, hinit1, hT1, ht1, hr1⟩
  rcases h2 with ⟨ρ₂, A₂, a₂, hinit2, hT2, ht2, hr2⟩
  have hρ := hinit1.det hinit2
  subst hρ
  have hA := hT1.det hT2
  have ha := ht1.det ht2
  subst hA ha
  exact hr1.det hr2


/-- Literal four-premise neutral readback relation where `WT`, `Az`, and `A` are left unbound in
the recursion rule. -/
inductive ReadNePrinted : ℕ → Dn → Exp → Prop where
  /-- Variable level readback `R^ne_n(ℓ_k) ↘ x_{n - k - 1}`. -/
  | var (n k : ℕ) : ReadNePrinted n (.var k) (.var (n - k - 1))
  /-- Neutral application readback `R^ne_n(e) ↘ u`, `R^nf_n(d) ↘ w ⟹ R^ne_n(e $ d) ↘ u w`. -/
  | app {n : ℕ} {e : Dn} {d : Df} {u w : Exp} :
      ReadNePrinted n e u → ReadNf n d w → ReadNePrinted n (.app e d) (.app u w)
  /-- Four-premise neutral recursion rule leaving `WT`, `Az`, and `A` unconstrained. -/
  | recN {n : ℕ} {T : Exp} {az : D} {s : Exp} {ρ : Env} {e : Dn}
      {Az A bs : D} {WT wz ws u : Exp} :
      ReadNf n (.down Az az) wz →
      Eval s (envExt (envExt ρ (.up .n (.var n))) (.up A (.var (n + 1)))) bs →
      ReadNf (n + 2) (.down A bs) ws →
      ReadNePrinted n e u →
      ReadNePrinted n (.recN T az s ρ e) (.elimN WT wz ws u)

/-- Witness showing that leaving `WT` unconstrained in the four-premise neutral recursion rule
violates neutral readback determinism on a genuine `Dn.recN` neutral value. -/
theorem readNePrinted_not_det :
    ∃ (n : ℕ) (e : Dn) (u₁ u₂ : Exp),
      ReadNePrinted n e u₁ ∧ ReadNePrinted n e u₂ ∧ u₁ ≠ u₂ := by
  refine ⟨1, .recN .nat .ze (.var 0) (fun _ => .ze) (.var 0),
    .elimN .nat .ze (.var 0) (.var 0), .elimN (.ty 0) .ze (.var 0) (.var 0), ?_, ?_, ?_⟩
  · exact ReadNePrinted.recN (Az := .n) (A := .n)
      (ReadNf.nZe 1) (Eval.var 0 _) (ReadNf.nNe .n (ReadNe.var 3 2)) (ReadNePrinted.var 1 0)
  · exact ReadNePrinted.recN (Az := .n) (A := .n)
      (ReadNf.nZe 1) (Eval.var 0 _) (ReadNf.nNe .n (ReadNe.var 3 2)) (ReadNePrinted.var 1 0)
  · intro h
    cases h

end Papers.arxiv_2610_21131
