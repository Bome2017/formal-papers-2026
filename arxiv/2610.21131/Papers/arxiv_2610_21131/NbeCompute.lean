module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jason Z. S. Hu, "Normalization by Evaluation with Substitutions as Operations",
arXiv:2610.21131 (v1), https://arxiv.org/abs/2610.21131v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2610_21131.DomainAndEval

/-!
# Computable Fuel-Bounded Evaluator, Readback, and NbE (`sec_sem.tex`, `sec_sound.tex`)

This module provides computable fuel-bounded execution functions corresponding to the relational
big-step evaluation, readback, initial-environment, and Normalization by Evaluation judgments of
Jason Z. S. Hu, *"Normalization by Evaluation with Substitutions as Operations"*
(`arXiv:2610.21131v1`), together with fuel monotonicity theorems, under standard Lean axioms.
Soundness, completeness, and `computeNbe` reside in `NbeComputeBridge.lean`.

## Main declarations

* `evalFuel`, `evalAppFuel`, `evalRecFuel`: computable fuel-bounded evaluation, semantic
  application, and `Nat` recursion.
* `readNfFuel`, `readTyFuel`, `readNeFuel`: computable fuel-bounded normal-form, type, and neutral
  readback.
* `initEnvFuel`, `nbeFuel`: computable fuel-bounded initial environment and NbE procedure.
* `evalFuel_mono`, `evalAppFuel_mono`, `evalRecFuel_mono`, `readNfFuel_mono`, `readTyFuel_mono`,
  `readNeFuel_mono`, `initEnvFuel_mono`, `nbeFuel_mono`: monotonicity in the fuel bound.

## Source correspondence

* Evaluation, application, and recursion rules: `\label{fig:eval}` (`evalFuel`),
  `\label{fig:app}` (`evalAppFuel`), `\label{fig:rec}` (`evalRecFuel`).
* Readback rules: `\label{fig:readback}` (`readNfFuel`, `readTyFuel`, `readNeFuel`).
* Initial environment and NbE: `\label{def:init-env}` (`initEnvFuel`),
  `\label{def:nbe}` (`nbeFuel`), supporting computable decision procedures for
  `\label{cor:decidability}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_21131

/-! ## Fuel-Bounded Evaluation -/

mutual

/-- Fuel-bounded computable expression evaluation returning `some a` when `⟦t⟧ρ ↘ a` within `fuel`
steps and `none` otherwise. -/
@[expose] def evalFuel : ℕ → Exp → Env → Option D
  | 0, _, _ => none
  | fuel + 1, t, ρ =>
    match t with
    | .var x => some (ρ x)
    | .ty i => some (.u i)
    | .nat => some .n
    | .pi S T => do
      let a ← evalFuel fuel S ρ
      pure (.pi a T ρ)
    | .ze => some .ze
    | .su s => do
      let a ← evalFuel fuel s ρ
      pure (.su a)
    | .lam s => some (.lam s ρ)
    | .app r s => do
      let f ← evalFuel fuel r ρ
      let a ← evalFuel fuel s ρ
      evalAppFuel fuel f a
    | .elimN T z s u => do
      let a ← evalFuel fuel u ρ
      evalRecFuel fuel a T z s ρ

/-- Fuel-bounded computable semantic application returning `some b` when `f · a ↘ b` within `fuel`
steps and `none` otherwise. -/
@[expose] def evalAppFuel : ℕ → D → D → Option D
  | 0, _, _ => none
  | fuel + 1, f, a =>
    match f with
    | .lam t ρ => evalFuel fuel t (envExt ρ a)
    | .up (.pi A T ρ) e => do
      let B ← evalFuel fuel T (envExt ρ a)
      pure (.up B (.app e (.down A a)))
    | _ => none

/-- Fuel-bounded computable semantic natural-number recursion returning `some b` when
`rec(a, T, z, s, ρ) ↘ b` within `fuel` steps and `none` otherwise. -/
@[expose] def evalRecFuel : ℕ → D → Exp → Exp → Exp → Env → Option D
  | 0, _, _, _, _, _ => none
  | fuel + 1, a, T, z, s, ρ =>
    match a with
    | .ze => evalFuel fuel z ρ
    | .su a' => do
      let b ← evalRecFuel fuel a' T z s ρ
      evalFuel fuel s (envExt (envExt ρ a') b)
    | .up .n e => do
      let az ← evalFuel fuel z ρ
      let A ← evalFuel fuel T (envExt ρ (.up .n e))
      pure (.up A (.recN T az s ρ e))
    | _ => none

end

/-! ## Computable Fuel-Bounded Readback -/

mutual

/-- Fuel-bounded computable normal-form readback returning `some w` when `R^nf_n(d) ↘ w` within
`fuel` steps and `none` otherwise. -/
@[expose] def readNfFuel : ℕ → ℕ → Df → Option Exp
  | 0, _, _ => none
  | fuel + 1, n, .down T v =>
    match T, v with
    | .u _, A => readTyFuel fuel n A
    | .n, .ze => some .ze
    | .n, .su a => do
      let w ← readNfFuel fuel n (.down .n a)
      pure (.su w)
    | .n, .up _ e => readNeFuel fuel n e
    | .pi A S ρ, f => do
      let b ← evalAppFuel fuel f (.up A (.var n))
      let B ← evalFuel fuel S (envExt ρ (.up A (.var n)))
      let w ← readNfFuel fuel (n + 1) (.down B b)
      pure (.lam w)
    | .up _ _, .up _ e => readNeFuel fuel n e
    | _, _ => none

/-- Fuel-bounded computable type readback returning `some W` when `R^ty_n(A) ↘ W` within `fuel`
steps and `none` otherwise. -/
@[expose] def readTyFuel : ℕ → ℕ → D → Option Exp
  | 0, _, _ => none
  | fuel + 1, n, A =>
    match A with
    | .n => some .nat
    | .u i => some (.ty i)
    | .pi a T ρ => do
      let WS ← readTyFuel fuel n a
      let B ← evalFuel fuel T (envExt ρ (.up a (.var n)))
      let WT ← readTyFuel fuel (n + 1) B
      pure (.pi WS WT)
    | .up _ e => readNeFuel fuel n e
    | _ => none

/-- Fuel-bounded computable neutral readback returning `some u` when `R^ne_n(e) ↘ u` within `fuel`
steps and `none` otherwise. -/
@[expose] def readNeFuel : ℕ → ℕ → Dn → Option Exp
  | 0, _, _ => none
  | fuel + 1, n, e =>
    match e with
    | .var k => some (.var (n - k - 1))
    | .app e' d => do
      let u ← readNeFuel fuel n e'
      let w ← readNfFuel fuel n d
      pure (.app u w)
    | .recN T az s ρ e' => do
      let Ax ← evalFuel fuel T (envExt ρ (.up .n (.var n)))
      let WT ← readTyFuel fuel (n + 1) Ax
      let Az ← evalFuel fuel T (envExt ρ .ze)
      let wz ← readNfFuel fuel n (.down Az az)
      let bs ← evalFuel fuel s (envExt (envExt ρ (.up .n (.var n))) (.up Ax (.var (n + 1))))
      let As ← evalFuel fuel T (envExt ρ (.su (.up .n (.var n))))
      let ws ← readNfFuel fuel (n + 2) (.down As bs)
      let u ← readNeFuel fuel n e'
      pure (.elimN WT wz ws u)

end

/-! ## Computable Initial Environment and NbE -/

/-- Fuel-bounded computable initial environment construction returning `some ρ` when `↑^Γ ↘ ρ`
within `fuel` steps and `none` otherwise. -/
@[expose] def initEnvFuel (fuel : ℕ) : Ctx → Option Env
  | [] => some (fun _ => .ze)
  | T :: Γ => do
    let ρ ← initEnvFuel fuel Γ
    let A ← evalFuel fuel T ρ
    pure (envExt ρ (.up A (.var Γ.length)))

/-- Fuel-bounded computable Normalization by Evaluation returning `some w` when `nbe^T_Γ(t) ↘ w`
within `fuel` steps and `none` otherwise. -/
@[expose] def nbeFuel (fuel : ℕ) (Γ : Ctx) (t T : Exp) : Option Exp := do
  let ρ ← initEnvFuel fuel Γ
  let A ← evalFuel fuel T ρ
  let a ← evalFuel fuel t ρ
  readNfFuel fuel Γ.length (.down A a)

/-! ## Equation and Characterization Lemmas -/

@[simp]
theorem evalFuel_zero (t : Exp) (ρ : Env) : evalFuel 0 t ρ = none := rfl

@[simp]
theorem evalFuel_succ_var (k x : ℕ) (ρ : Env) :
    evalFuel (k + 1) (.var x) ρ = some (ρ x) := rfl

@[simp]
theorem evalFuel_succ_ty (k i : ℕ) (ρ : Env) :
    evalFuel (k + 1) (.ty i) ρ = some (.u i) := rfl

@[simp]
theorem evalFuel_succ_nat (k : ℕ) (ρ : Env) :
    evalFuel (k + 1) .nat ρ = some .n := rfl

@[simp]
theorem evalFuel_succ_pi (k : ℕ) (S T : Exp) (ρ : Env) :
    evalFuel (k + 1) (.pi S T) ρ =
      Option.bind (evalFuel k S ρ) (fun a => some (.pi a T ρ)) := rfl

@[simp]
theorem evalFuel_succ_ze (k : ℕ) (ρ : Env) :
    evalFuel (k + 1) .ze ρ = some .ze := rfl

@[simp]
theorem evalFuel_succ_su (k : ℕ) (s : Exp) (ρ : Env) :
    evalFuel (k + 1) (.su s) ρ =
      Option.bind (evalFuel k s ρ) (fun a => some (.su a)) := rfl

@[simp]
theorem evalFuel_succ_lam (k : ℕ) (s : Exp) (ρ : Env) :
    evalFuel (k + 1) (.lam s) ρ = some (.lam s ρ) := rfl

@[simp]
theorem evalFuel_succ_app (k : ℕ) (r s : Exp) (ρ : Env) :
    evalFuel (k + 1) (.app r s) ρ =
      Option.bind (evalFuel k r ρ) (fun f =>
        Option.bind (evalFuel k s ρ) (fun a => evalAppFuel k f a)) := rfl

@[simp]
theorem evalFuel_succ_elimN (k : ℕ) (T z s u : Exp) (ρ : Env) :
    evalFuel (k + 1) (.elimN T z s u) ρ =
      Option.bind (evalFuel k u ρ) (fun a => evalRecFuel k a T z s ρ) := rfl

@[simp]
theorem evalAppFuel_zero (f a : D) : evalAppFuel 0 f a = none := rfl

@[simp]
theorem evalAppFuel_succ_lam (k : ℕ) (t : Exp) (ρ : Env) (a : D) :
    evalAppFuel (k + 1) (.lam t ρ) a = evalFuel k t (envExt ρ a) := rfl

@[simp]
theorem evalAppFuel_succ_up_pi (k : ℕ) (A : D) (T : Exp) (ρ : Env) (e : Dn) (a : D) :
    evalAppFuel (k + 1) (.up (.pi A T ρ) e) a =
      Option.bind (evalFuel k T (envExt ρ a)) (fun B => some (.up B (.app e (.down A a)))) :=
  rfl

/-- Characterization of `evalAppFuel (k + 1) f a = some b`. -/
theorem evalAppFuel_succ_eq_some_iff {k : ℕ} {f a b : D} :
    evalAppFuel (k + 1) f a = some b ↔
      (∃ t ρ, f = .lam t ρ ∧ evalFuel k t (envExt ρ a) = some b) ∨
      (∃ A T ρ e B, f = .up (.pi A T ρ) e ∧
        evalFuel k T (envExt ρ a) = some B ∧ b = .up B (.app e (.down A a))) := by
  constructor
  · intro h
    cases f with
    | lam t ρ =>
      exact Or.inl ⟨t, ρ, rfl, by simpa [evalAppFuel] using h⟩
    | up X e =>
      cases X with
      | pi A T ρ =>
        simp only [evalAppFuel, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.some.injEq] at h
        rcases h with ⟨B, hB, rfl⟩
        exact Or.inr ⟨A, T, ρ, e, B, rfl, hB, rfl⟩
      | _ => simp [evalAppFuel] at h
    | _ => simp [evalAppFuel] at h
  · rintro (⟨t, ρ, rfl, h⟩ | ⟨A, T, ρ, e, B, rfl, hB, rfl⟩)
    · simpa using h
    · simp [hB]

@[simp]
theorem evalRecFuel_zero (a : D) (T z s : Exp) (ρ : Env) :
    evalRecFuel 0 a T z s ρ = none := rfl

@[simp]
theorem evalRecFuel_succ_ze (k : ℕ) (T z s : Exp) (ρ : Env) :
    evalRecFuel (k + 1) .ze T z s ρ = evalFuel k z ρ := rfl

@[simp]
theorem evalRecFuel_succ_su (k : ℕ) (a : D) (T z s : Exp) (ρ : Env) :
    evalRecFuel (k + 1) (.su a) T z s ρ =
      Option.bind (evalRecFuel k a T z s ρ) (fun b => evalFuel k s (envExt (envExt ρ a) b)) :=
  rfl

@[simp]
theorem evalRecFuel_succ_up_n (k : ℕ) (e : Dn) (T z s : Exp) (ρ : Env) :
    evalRecFuel (k + 1) (.up .n e) T z s ρ =
      Option.bind (evalFuel k z ρ) (fun az =>
        Option.bind (evalFuel k T (envExt ρ (.up .n e))) (fun A =>
          some (.up A (.recN T az s ρ e)))) := rfl

/-- Characterization of `evalRecFuel (k + 1) a T z s ρ = some b`. -/
theorem evalRecFuel_succ_eq_some_iff {k : ℕ} {a : D} {T z s : Exp} {ρ : Env} {b : D} :
    evalRecFuel (k + 1) a T z s ρ = some b ↔
      (a = .ze ∧ evalFuel k z ρ = some b) ∨
      (∃ a' b₀, a = .su a' ∧ evalRecFuel k a' T z s ρ = some b₀ ∧
        evalFuel k s (envExt (envExt ρ a') b₀) = some b) ∨
      (∃ e az A, a = .up .n e ∧ evalFuel k z ρ = some az ∧
        evalFuel k T (envExt ρ (.up .n e)) = some A ∧ b = .up A (.recN T az s ρ e)) := by
  constructor
  · intro h
    cases a with
    | ze => exact Or.inl ⟨rfl, by simpa [evalRecFuel] using h⟩
    | su a' =>
      simp only [evalRecFuel, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      rcases h with ⟨b₀, hb₀, hs⟩
      exact Or.inr (Or.inl ⟨a', b₀, rfl, hb₀, hs⟩)
    | up X e =>
      cases X with
      | n =>
        simp only [evalRecFuel, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.some.injEq] at h
        rcases h with ⟨az, haz, A, hA, rfl⟩
        exact Or.inr (Or.inr ⟨e, az, A, rfl, haz, hA, rfl⟩)
      | _ => simp [evalRecFuel] at h
    | _ => simp [evalRecFuel] at h
  · rintro (⟨rfl, h⟩ | ⟨a', b₀, rfl, hb₀, hs⟩ | ⟨e, az, A, rfl, haz, hA, rfl⟩)
    · simpa using h
    · simp [hb₀, hs]
    · simp [haz, hA]

@[simp]
theorem readNfFuel_zero (n : ℕ) (d : Df) : readNfFuel 0 n d = none := rfl

@[simp]
theorem readNfFuel_succ_u (k n i : ℕ) (A : D) :
    readNfFuel (k + 1) n (.down (.u i) A) = readTyFuel k n A := rfl

@[simp]
theorem readNfFuel_succ_n_ze (k n : ℕ) :
    readNfFuel (k + 1) n (.down .n .ze) = some .ze := rfl

@[simp]
theorem readNfFuel_succ_n_su (k n : ℕ) (a : D) :
    readNfFuel (k + 1) n (.down .n (.su a)) =
      Option.bind (readNfFuel k n (.down .n a)) (fun w => some (.su w)) := rfl

@[simp]
theorem readNfFuel_succ_n_up (k n : ℕ) (B : D) (e : Dn) :
    readNfFuel (k + 1) n (.down .n (.up B e)) = readNeFuel k n e := rfl

@[simp]
theorem readNfFuel_succ_pi (k n : ℕ) (A : D) (S : Exp) (ρ : Env) (f : D) :
    readNfFuel (k + 1) n (.down (.pi A S ρ) f) =
      Option.bind (evalAppFuel k f (.up A (.var n))) (fun b =>
        Option.bind (evalFuel k S (envExt ρ (.up A (.var n)))) (fun B =>
          Option.bind (readNfFuel k (n + 1) (.down B b)) (fun w => some (.lam w)))) := rfl

@[simp]
theorem readNfFuel_succ_up_up (k n : ℕ) (A : D) (e' : Dn) (B : D) (e : Dn) :
    readNfFuel (k + 1) n (.down (.up A e') (.up B e)) = readNeFuel k n e := rfl

/-- Characterization of `readNfFuel (k + 1) n d = some w`. -/
theorem readNfFuel_succ_eq_some_iff {k n : ℕ} {d : Df} {w : Exp} :
    readNfFuel (k + 1) n d = some w ↔
      (∃ i A, d = .down (.u i) A ∧ readTyFuel k n A = some w) ∨
      (d = .down .n .ze ∧ w = .ze) ∨
      (∃ a w₀, d = .down .n (.su a) ∧ readNfFuel k n (.down .n a) = some w₀ ∧ w = .su w₀) ∨
      (∃ B e, d = .down .n (.up B e) ∧ readNeFuel k n e = some w) ∨
      (∃ A S ρ f b B w₀, d = .down (.pi A S ρ) f ∧
        evalAppFuel k f (.up A (.var n)) = some b ∧
        evalFuel k S (envExt ρ (.up A (.var n))) = some B ∧
        readNfFuel k (n + 1) (.down B b) = some w₀ ∧ w = .lam w₀) ∨
      (∃ A e' B e, d = .down (.up A e') (.up B e) ∧ readNeFuel k n e = some w) := by
  constructor
  · intro h
    rcases d with ⟨T, v⟩
    cases T with
    | u i => exact Or.inl ⟨i, v, rfl, by simpa [readNfFuel] using h⟩
    | n =>
      cases v with
      | ze =>
        simp only [readNfFuel, Option.some.injEq] at h
        exact Or.inr (Or.inl ⟨rfl, h.symm⟩)
      | su a =>
        simp only [readNfFuel, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.some.injEq] at h
        rcases h with ⟨w₀, hw₀, rfl⟩
        exact Or.inr (Or.inr (Or.inl ⟨a, w₀, rfl, hw₀, rfl⟩))
      | up B e =>
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨B, e, rfl, by simpa [readNfFuel] using h⟩)))
      | _ => simp [readNfFuel] at h
    | pi A S ρ =>
      simp only [readNfFuel, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq] at h
      rcases h with ⟨b, hb, B, hB, w₀, hw₀, rfl⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨A, S, ρ, v, b, B, w₀, rfl, hb, hB, hw₀, rfl⟩))))
    | up A e' =>
      cases v with
      | up B e =>
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨A, e', B, e, rfl, by simpa [readNfFuel] using h⟩))))
      | _ => simp [readNfFuel] at h
    | _ => simp [readNfFuel] at h
  · rintro (⟨i, A, rfl, h⟩ | ⟨rfl, rfl⟩ | ⟨a, w₀, rfl, hw₀, rfl⟩ |
      ⟨B, e, rfl, h⟩ | ⟨A, S, ρ, f, b, B, w₀, rfl, hb, hB, hw₀, rfl⟩ |
      ⟨A, e', B, e, rfl, h⟩)
    · simpa using h
    · rfl
    · simp [hw₀]
    · simpa using h
    · simp [hb, hB, hw₀]
    · simpa using h

@[simp]
theorem readTyFuel_zero (n : ℕ) (A : D) : readTyFuel 0 n A = none := rfl

@[simp]
theorem readTyFuel_succ_n (k n : ℕ) : readTyFuel (k + 1) n .n = some .nat := rfl

@[simp]
theorem readTyFuel_succ_u (k n i : ℕ) : readTyFuel (k + 1) n (.u i) = some (.ty i) := rfl

@[simp]
theorem readTyFuel_succ_pi (k n : ℕ) (a : D) (T : Exp) (ρ : Env) :
    readTyFuel (k + 1) n (.pi a T ρ) =
      Option.bind (readTyFuel k n a) (fun WS =>
        Option.bind (evalFuel k T (envExt ρ (.up a (.var n)))) (fun B =>
          Option.bind (readTyFuel k (n + 1) B) (fun WT => some (.pi WS WT)))) := rfl

@[simp]
theorem readTyFuel_succ_up (k n : ℕ) (A' : D) (e : Dn) :
    readTyFuel (k + 1) n (.up A' e) = readNeFuel k n e := rfl

/-- Characterization of `readTyFuel (k + 1) n A = some W`. -/
theorem readTyFuel_succ_eq_some_iff {k n : ℕ} {A : D} {W : Exp} :
    readTyFuel (k + 1) n A = some W ↔
      (A = .n ∧ W = .nat) ∨
      (∃ i, A = .u i ∧ W = .ty i) ∨
      (∃ a T ρ WS B WT, A = .pi a T ρ ∧ readTyFuel k n a = some WS ∧
        evalFuel k T (envExt ρ (.up a (.var n))) = some B ∧
        readTyFuel k (n + 1) B = some WT ∧ W = .pi WS WT) ∨
      (∃ A' e, A = .up A' e ∧ readNeFuel k n e = some W) := by
  constructor
  · intro h
    cases A with
    | n =>
      simp only [readTyFuel, Option.some.injEq] at h
      exact Or.inl ⟨rfl, h.symm⟩
    | u i =>
      simp only [readTyFuel, Option.some.injEq] at h
      exact Or.inr (Or.inl ⟨i, rfl, h.symm⟩)
    | pi a T ρ =>
      simp only [readTyFuel, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq] at h
      rcases h with ⟨WS, hWS, B, hB, WT, hWT, rfl⟩
      exact Or.inr (Or.inr (Or.inl ⟨a, T, ρ, WS, B, WT, rfl, hWS, hB, hWT, rfl⟩))
    | up A' e => exact Or.inr (Or.inr (Or.inr ⟨A', e, rfl, by simpa [readTyFuel] using h⟩))
    | _ => simp [readTyFuel] at h
  · rintro (⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨a, T, ρ, WS, B, WT, rfl, hWS, hB, hWT, rfl⟩ |
      ⟨A', e, rfl, h⟩)
    · rfl
    · rfl
    · simp [hWS, hB, hWT]
    · simpa using h

@[simp]
theorem readNeFuel_zero (n : ℕ) (e : Dn) : readNeFuel 0 n e = none := rfl

@[simp]
theorem readNeFuel_succ_var (k n m : ℕ) :
    readNeFuel (k + 1) n (.var m) = some (.var (n - m - 1)) := rfl

@[simp]
theorem readNeFuel_succ_app (k n : ℕ) (e' : Dn) (d : Df) :
    readNeFuel (k + 1) n (.app e' d) =
      Option.bind (readNeFuel k n e') (fun u =>
        Option.bind (readNfFuel k n d) (fun w => some (.app u w))) := rfl

@[simp]
theorem readNeFuel_succ_recN (k n : ℕ) (T : Exp) (az : D) (s : Exp) (ρ : Env) (e' : Dn) :
    readNeFuel (k + 1) n (.recN T az s ρ e') =
      Option.bind (evalFuel k T (envExt ρ (.up .n (.var n)))) (fun Ax =>
        Option.bind (readTyFuel k (n + 1) Ax) (fun WT =>
          Option.bind (evalFuel k T (envExt ρ .ze)) (fun Az =>
            Option.bind (readNfFuel k n (.down Az az)) (fun wz =>
              Option.bind
                (evalFuel k s (envExt (envExt ρ (.up .n (.var n))) (.up Ax (.var (n + 1)))))
                (fun bs =>
                  Option.bind (evalFuel k T (envExt ρ (.su (.up .n (.var n))))) (fun As =>
                    Option.bind (readNfFuel k (n + 2) (.down As bs)) (fun ws =>
                      Option.bind (readNeFuel k n e') (fun u =>
                        some (.elimN WT wz ws u))))))))) := rfl

@[simp]
theorem initEnvFuel_nil (fuel : ℕ) :
    initEnvFuel fuel [] = some (fun _ => .ze) := rfl

@[simp]
theorem initEnvFuel_cons (fuel : ℕ) (T : Exp) (Γ : Ctx) :
    initEnvFuel fuel (T :: Γ) =
      Option.bind (initEnvFuel fuel Γ) (fun ρ =>
        Option.bind (evalFuel fuel T ρ) (fun A => some (envExt ρ (.up A (.var Γ.length))))) := rfl

/-- Definitional unfolding of `nbeFuel`. -/
theorem nbeFuel_def (fuel : ℕ) (Γ : Ctx) (t T : Exp) :
    nbeFuel fuel Γ t T =
      Option.bind (initEnvFuel fuel Γ) (fun ρ =>
        Option.bind (evalFuel fuel T ρ) (fun A =>
          Option.bind (evalFuel fuel t ρ) (fun a => readNfFuel fuel Γ.length (.down A a)))) :=
  rfl

/-! ## Fuel Monotonicity -/

private theorem evalFuel_mono_all :
    ∀ k {k' : ℕ}, k ≤ k' →
      (∀ {t : Exp} {ρ : Env} {a : D}, evalFuel k t ρ = some a → evalFuel k' t ρ = some a) ∧
      (∀ {f a b : D}, evalAppFuel k f a = some b → evalAppFuel k' f a = some b) ∧
      (∀ {a : D} {T z s : Exp} {ρ : Env} {b : D},
        evalRecFuel k a T z s ρ = some b → evalRecFuel k' a T z s ρ = some b) := by
  intro k
  induction k with
  | zero =>
    intro k' _
    refine ⟨fun h => by simp [evalFuel] at h, fun h => by simp [evalAppFuel] at h,
      fun h => by simp [evalRecFuel] at h⟩
  | succ k ih =>
    intro k' hk
    cases k' with
    | zero => omega
    | succ k' =>
      obtain ⟨ihE, ihA, ihR⟩ := ih (Nat.le_of_succ_le_succ hk)
      refine ⟨?_, ?_, ?_⟩
      · intro t ρ a h
        cases t with
        | var x => simpa [evalFuel] using h
        | ty i => simpa [evalFuel] using h
        | nat => simpa [evalFuel] using h
        | pi S T =>
          simp only [evalFuel, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff]
            at h ⊢
          rcases h with ⟨aS, haS, heq⟩
          exact ⟨aS, ihE haS, heq⟩
        | ze => simpa [evalFuel] using h
        | su s =>
          simp only [evalFuel, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff]
            at h ⊢
          rcases h with ⟨as, has, heq⟩
          exact ⟨as, ihE has, heq⟩
        | lam s => simpa [evalFuel] using h
        | app r s =>
          simp only [evalFuel, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
          rcases h with ⟨f, hf, a', ha', hab⟩
          exact ⟨f, ihE hf, a', ihE ha', ihA hab⟩
        | elimN T z s u =>
          simp only [evalFuel, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
          rcases h with ⟨au, hau, hrec⟩
          exact ⟨au, ihE hau, ihR hrec⟩
      · intro f a b h
        cases f with
        | lam t ρ =>
          simp only [evalAppFuel] at h ⊢
          exact ihE h
        | up X e =>
          cases X with
          | pi A T ρ =>
            simp only [evalAppFuel, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff]
              at h ⊢
            rcases h with ⟨B, hB, heq⟩
            exact ⟨B, ihE hB, heq⟩
          | _ => simp [evalAppFuel] at h
        | _ => simp [evalAppFuel] at h
      · intro a T z s ρ b h
        cases a with
        | ze =>
          simp only [evalRecFuel] at h ⊢
          exact ihE h
        | su a' =>
          simp only [evalRecFuel, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
          rcases h with ⟨b₀, hb₀, hs⟩
          exact ⟨b₀, ihR hb₀, ihE hs⟩
        | up X e =>
          cases X with
          | n =>
            simp only [evalRecFuel, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff]
              at h ⊢
            rcases h with ⟨az, haz, A, hA, heq⟩
            exact ⟨az, ihE haz, A, ihE hA, heq⟩
          | _ => simp [evalRecFuel] at h
        | _ => simp [evalRecFuel] at h

/-- Monotonicity of `evalFuel` with respect to the fuel bound. -/
theorem evalFuel_mono {k k' : ℕ} {t : Exp} {ρ : Env} {a : D}
    (h : evalFuel k t ρ = some a) (hle : k ≤ k') : evalFuel k' t ρ = some a :=
  (evalFuel_mono_all k hle).1 h

/-- Monotonicity of `evalAppFuel` with respect to the fuel bound. -/
theorem evalAppFuel_mono {k k' : ℕ} {f a b : D}
    (h : evalAppFuel k f a = some b) (hle : k ≤ k') : evalAppFuel k' f a = some b :=
  (evalFuel_mono_all k hle).2.1 h

/-- Monotonicity of `evalRecFuel` with respect to the fuel bound. -/
theorem evalRecFuel_mono {k k' : ℕ} {a : D} {T z s : Exp} {ρ : Env} {b : D}
    (h : evalRecFuel k a T z s ρ = some b) (hle : k ≤ k') : evalRecFuel k' a T z s ρ = some b :=
  (evalFuel_mono_all k hle).2.2 h

private theorem readFuel_mono_all :
    ∀ k {k' : ℕ}, k ≤ k' →
      (∀ {n : ℕ} {d : Df} {w : Exp}, readNfFuel k n d = some w → readNfFuel k' n d = some w) ∧
      (∀ {n : ℕ} {A : D} {W : Exp}, readTyFuel k n A = some W → readTyFuel k' n A = some W) ∧
      (∀ {n : ℕ} {e : Dn} {u : Exp}, readNeFuel k n e = some u → readNeFuel k' n e = some u) := by
  intro k
  induction k with
  | zero =>
    intro k' _
    refine ⟨fun h => by simp [readNfFuel] at h, fun h => by simp [readTyFuel] at h,
      fun h => by simp [readNeFuel] at h⟩
  | succ k ih =>
    intro k' hk
    cases k' with
    | zero => omega
    | succ k' =>
      have hk' : k ≤ k' := Nat.le_of_succ_le_succ hk
      obtain ⟨ihNf, ihTy, ihNe⟩ := ih hk'
      refine ⟨?_, ?_, ?_⟩
      · intro n d w h
        rcases d with ⟨T, v⟩
        cases T with
        | u i => simp only [readNfFuel] at h ⊢; exact ihTy h
        | n =>
          cases v with
          | ze => simpa [readNfFuel] using h
          | su a =>
            simp only [readNfFuel, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff]
              at h ⊢
            rcases h with ⟨w₀, hw₀, heq⟩
            exact ⟨w₀, ihNf hw₀, heq⟩
          | up B e => simp only [readNfFuel] at h ⊢; exact ihNe h
          | _ => simp [readNfFuel] at h
        | pi A S ρ =>
          simp only [readNfFuel, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff]
            at h ⊢
          rcases h with ⟨b, hb, B, hB, w₀, hw₀, heq⟩
          exact ⟨b, evalAppFuel_mono hb hk', B, evalFuel_mono hB hk', w₀, ihNf hw₀, heq⟩
        | up A e' =>
          cases v with
          | up B e => simp only [readNfFuel] at h ⊢; exact ihNe h
          | _ => simp [readNfFuel] at h
        | _ => simp [readNfFuel] at h
      · intro n A W h
        cases A with
        | n => simpa [readTyFuel] using h
        | u i => simpa [readTyFuel] using h
        | pi a T ρ =>
          simp only [readTyFuel, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff]
            at h ⊢
          rcases h with ⟨WS, hWS, B, hB, WT, hWT, heq⟩
          exact ⟨WS, ihTy hWS, B, evalFuel_mono hB hk', WT, ihTy hWT, heq⟩
        | up A' e => simp only [readTyFuel] at h ⊢; exact ihNe h
        | _ => simp [readTyFuel] at h
      · intro n e u h
        cases e with
        | var m => simpa [readNeFuel] using h
        | app e' d =>
          simp only [readNeFuel, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff]
            at h ⊢
          rcases h with ⟨u₀, hu₀, w₀, hw₀, heq⟩
          exact ⟨u₀, ihNe hu₀, w₀, ihNf hw₀, heq⟩
        | recN T az s ρ e' =>
          simp only [readNeFuel, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff]
            at h ⊢
          rcases h with
            ⟨Ax, hAx, WT, hWT, Az, hAz, wz, hwz, bs, hbs, As, hAs, ws, hws, u₀, hu₀, heq⟩
          exact ⟨Ax, evalFuel_mono hAx hk', WT, ihTy hWT, Az, evalFuel_mono hAz hk',
            wz, ihNf hwz, bs, evalFuel_mono hbs hk', As, evalFuel_mono hAs hk',
            ws, ihNf hws, u₀, ihNe hu₀, heq⟩

/-- Monotonicity of `readNfFuel` with respect to the fuel bound. -/
theorem readNfFuel_mono {k k' n : ℕ} {d : Df} {w : Exp}
    (h : readNfFuel k n d = some w) (hle : k ≤ k') : readNfFuel k' n d = some w :=
  (readFuel_mono_all k hle).1 h

/-- Monotonicity of `readTyFuel` with respect to the fuel bound. -/
theorem readTyFuel_mono {k k' n : ℕ} {A : D} {W : Exp}
    (h : readTyFuel k n A = some W) (hle : k ≤ k') : readTyFuel k' n A = some W :=
  (readFuel_mono_all k hle).2.1 h

/-- Monotonicity of `readNeFuel` with respect to the fuel bound. -/
theorem readNeFuel_mono {k k' n : ℕ} {e : Dn} {u : Exp}
    (h : readNeFuel k n e = some u) (hle : k ≤ k') : readNeFuel k' n e = some u :=
  (readFuel_mono_all k hle).2.2 h

/-- Monotonicity of `initEnvFuel` with respect to the fuel bound. -/
theorem initEnvFuel_mono {k k' : ℕ} {Γ : Ctx} {ρ : Env}
    (h : initEnvFuel k Γ = some ρ) (hle : k ≤ k') : initEnvFuel k' Γ = some ρ := by
  induction Γ generalizing ρ with
  | nil => simpa [initEnvFuel] using h
  | cons T Γ ih =>
    simp only [initEnvFuel, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    rcases h with ⟨ρ₀, hρ₀, A, hA, heq⟩
    exact ⟨ρ₀, ih hρ₀, A, evalFuel_mono hA hle, heq⟩

/-- Monotonicity of `nbeFuel` with respect to the fuel bound. -/
theorem nbeFuel_mono {k k' : ℕ} {Γ : Ctx} {t T w : Exp}
    (h : nbeFuel k Γ t T = some w) (hle : k ≤ k') : nbeFuel k' Γ t T = some w := by
  simp only [nbeFuel, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
  rcases h with ⟨ρ, hρ, A, hA, a, ha, hw⟩
  exact ⟨ρ, initEnvFuel_mono hρ hle, A, evalFuel_mono hA hle, a, evalFuel_mono ha hle,
    readNfFuel_mono hw hle⟩

end Papers.arxiv_2610_21131
