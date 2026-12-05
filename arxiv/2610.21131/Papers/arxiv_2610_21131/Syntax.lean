module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jason Z. S. Hu, "Normalization by Evaluation with Substitutions as Operations",
arXiv:2610.21131 (v1), https://arxiv.org/abs/2610.21131v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Data.Nat.Basic
public import Mathlib.Tactic

/-!
# Raw Syntax, Weakenings, and Substitution Definitions (`sec_syn.tex`)

This module formalizes the core syntactic definitions and basic identity and weakening-composition
laws from Section 2 of Jason Z. S. Hu,
*"Normalization by Evaluation with Substitutions as Operations"* (`arXiv:2610.21131v1`),
under standard Lean axioms. Additional index and commutation identities reside in `SyntaxOps.lean`.

## Main declarations

* `Exp`, `Ctx`: raw expressions and de Bruijn typing contexts.
* `Wk`, `wkId`, `wkShift`, `wkQ`, `wkQN`, `wkComp`, `wkShiftN`, `Exp.wk`: weakenings and weakening
  application.
* `Subst`, `substId`, `substExt`, `substSingle`, `substDouble`, `substQ`, `substQN`, `substWk`,
  `substComp`, `Exp.subst`: operational substitutions and substitution application.
* `wkToSubst`: embedding of weakenings into substitutions and basic structural laws.

## Source correspondence

* Raw syntax and contexts: `\label{def:raw-exp}` (`Exp`), `\label{def:ctx}` (`Ctx`).
* Weakenings: `\label{def:wk}` (`Wk`, `wkId`, `wkShift`, `wkQ`), `\label{def:wk-app}` (`Exp.wk`),
  `\label{lem:wk-q-id}` (`wkQ_id`), `\label{lem:wk-id}` (`Exp.wk_id`),
  `\label{lem:wk-q-comp}` (`wkQ_comp`), `\label{lem:wk-qn-comp}` (`wkQN_comp`),
  `\label{lem:wk-comp}` (`Exp.wk_wk`), `\label{lem:wk-cat}` (`wkComp_id_left`,
  `wkComp_id_right`, `wkComp_assoc`).
* Substitutions: `\label{def:subst-ops}` (`Subst`, `substId`, `substExt`, `substQ`, `substWk`,
  `substComp`), `\label{def:subst-app}` (`Exp.subst`), `\label{def:wk-embed}` (`wkToSubst`),
  `\label{lem:wk-embed-correct}` (`Exp.wk_eq_subst_wkToSubst`), `\label{lem:iota-struct}`
  (`wkToSubst_id`, `wkToSubst_shift`, `wkToSubst_q`, `wkToSubst_comp`),
  `\label{lem:subst-q-id}` (`substQ_id`), `\label{lem:subst-id}` (`Exp.subst_id`).

## Formalization Notes

None (the boundary erratum in `\label{lem:qn-index}` is formalized in `SyntaxOps.lean`).
-/

public section

namespace Papers.arxiv_2610_21131

/-! ## Raw Syntax -/

/-- Raw expressions of core Martin-Löf Type Theory.
De Bruijn indices represent bound and free variables. -/
inductive Exp : Type where
  /-- Variable at de Bruijn index `x`. -/
  | var : ℕ → Exp
  /-- Universe type `Ty_i` at level `i`. -/
  | ty : ℕ → Exp
  /-- Natural number type `Nat`. -/
  | nat : Exp
  /-- Dependent function type `Π(x : S). T` with `x` bound in `T`. -/
  | pi : Exp → Exp → Exp
  /-- Zero constructor `ze`. -/
  | ze : Exp
  /-- Successor constructor `su t`. -/
  | su : Exp → Exp
  /-- Natural number eliminator `elim_Nat(x. T, z, x y. s, t)` where `T` binds `x` (1 variable)
  and `s` binds `x, y` (2 variables, with index `1` for `x` and index `0` for `y`). -/
  | elimN : Exp → Exp → Exp → Exp → Exp
  /-- Lambda abstraction `λ x. t` with `x` bound in `t`. -/
  | lam : Exp → Exp
  /-- Function application `r s`. -/
  | app : Exp → Exp → Exp
  deriving DecidableEq, Repr

/-- Typing contexts `Γ ∈ Ctx` as ordered lists of expressions.
The head `S :: Γ` corresponds to the extended context `Γ, x_0 : S`. -/
abbrev Ctx : Type := List Exp

/-! ## Weakenings -/

/-- A weakening `φ : ℕ → ℕ` maps de Bruijn indices to de Bruijn indices. -/
abbrev Wk : Type := ℕ → ℕ

/-- Identity weakening `id(x) = x`. -/
@[expose] def wkId : Wk := fun x => x

/-- Shift weakening `⇑(x) = x + 1`. -/
@[expose] def wkShift : Wk := fun x => x + 1

/-- Lifting a weakening `φ` under a single binder. -/
@[expose] def wkQ (φ : Wk) : Wk
  | 0 => 0
  | x + 1 => φ x + 1

/-- Iterated binder lifting `q^n(φ)` of a weakening `φ`. -/
@[expose] def wkQN : ℕ → Wk → Wk
  | 0, φ => φ
  | n + 1, φ => wkQ (wkQN n φ)

/-- Diagrammatic composition of weakenings `(φ ∘ ψ)(x) = ψ(φ(x))`. -/
@[expose] def wkComp (φ ψ : Wk) : Wk := fun x => ψ (φ x)

/-- Iterated shift weakening `⇑^n`, satisfying `⇑^n(x) = x + n`. -/
@[expose] def wkShiftN : ℕ → Wk
  | 0 => wkId
  | n + 1 => wkComp (wkShiftN n) wkShift

@[simp]
theorem wkId_apply (x : ℕ) : wkId x = x := rfl

@[simp]
theorem wkShift_apply (x : ℕ) : wkShift x = x + 1 := rfl

@[simp]
theorem wkQ_zero (φ : Wk) : wkQ φ 0 = 0 := rfl

@[simp]
theorem wkQ_succ (φ : Wk) (x : ℕ) : wkQ φ (x + 1) = φ x + 1 := rfl

@[simp]
theorem wkQN_zero (φ : Wk) : wkQN 0 φ = φ := rfl

@[simp]
theorem wkQN_succ (n : ℕ) (φ : Wk) : wkQN (n + 1) φ = wkQ (wkQN n φ) := rfl

@[simp]
theorem wkComp_apply (φ ψ : Wk) (x : ℕ) : wkComp φ ψ x = ψ (φ x) := rfl

@[simp]
theorem wkShiftN_zero : wkShiftN 0 = wkId := rfl

@[simp]
theorem wkShiftN_succ (n : ℕ) : wkShiftN (n + 1) = wkComp (wkShiftN n) wkShift := rfl

@[simp]
theorem wkShiftN_apply (n x : ℕ) : wkShiftN n x = x + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [wkShiftN, wkComp, ih, Nat.add_assoc]

/-- Application of a weakening `φ` to an expression `t`, written `t[φ]`. -/
@[expose] def Exp.wk : Exp → Wk → Exp
  | .var x, φ => .var (φ x)
  | .ty i, _ => .ty i
  | .nat, _ => .nat
  | .pi S T, φ => .pi (S.wk φ) (T.wk (wkQ φ))
  | .ze, _ => .ze
  | .su t, φ => .su (t.wk φ)
  | .elimN T z s t, φ => .elimN (T.wk (wkQ φ)) (z.wk φ) (s.wk (wkQ (wkQ φ))) (t.wk φ)
  | .lam t, φ => .lam (t.wk (wkQ φ))
  | .app r s, φ => .app (r.wk φ) (s.wk φ)

@[simp]
theorem Exp.wk_var (x : ℕ) (φ : Wk) : (Exp.var x).wk φ = Exp.var (φ x) := rfl

@[simp]
theorem Exp.wk_ty (i : ℕ) (φ : Wk) : (Exp.ty i).wk φ = Exp.ty i := rfl

@[simp]
theorem Exp.wk_nat (φ : Wk) : Exp.nat.wk φ = Exp.nat := rfl

@[simp]
theorem Exp.wk_pi (S T : Exp) (φ : Wk) :
    (Exp.pi S T).wk φ = Exp.pi (S.wk φ) (T.wk (wkQ φ)) := rfl

@[simp]
theorem Exp.wk_ze (φ : Wk) : Exp.ze.wk φ = Exp.ze := rfl

@[simp]
theorem Exp.wk_su (t : Exp) (φ : Wk) : (Exp.su t).wk φ = Exp.su (t.wk φ) := rfl

@[simp]
theorem Exp.wk_elimN (T z s t : Exp) (φ : Wk) :
    (Exp.elimN T z s t).wk φ =
      Exp.elimN (T.wk (wkQ φ)) (z.wk φ) (s.wk (wkQ (wkQ φ))) (t.wk φ) := rfl

@[simp]
theorem Exp.wk_lam (t : Exp) (φ : Wk) : (Exp.lam t).wk φ = Exp.lam (t.wk (wkQ φ)) := rfl

@[simp]
theorem Exp.wk_app (r s : Exp) (φ : Wk) : (Exp.app r s).wk φ = Exp.app (r.wk φ) (s.wk φ) := rfl

/-- `q(id) = id`. -/
@[simp]
theorem wkQ_id : wkQ wkId = wkId := by
  funext x
  cases x <;> rfl

@[simp]
theorem wkQN_id (n : ℕ) : wkQN n wkId = wkId := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

/-- `t[id] = t`. -/
@[simp]
theorem Exp.wk_id (t : Exp) : t.wk wkId = t := by
  induction t with
  | var x => rfl
  | ty i => rfl
  | nat => rfl
  | pi S T ihS ihT => simp [ihS, ihT]
  | ze => rfl
  | su t iht => simp [iht]
  | elimN T z s t ihT ihz ihs iht => simp [ihT, ihz, ihs, iht]
  | lam t iht => simp [iht]
  | app r s ihr ihs => simp [ihr, ihs]

/-- `q(φ) ∘ q(ψ) = q(φ ∘ ψ)`. -/
theorem wkQ_comp (φ ψ : Wk) : wkComp (wkQ φ) (wkQ ψ) = wkQ (wkComp φ ψ) := by
  funext x
  cases x <;> rfl

/-- `q^n(φ) ∘ q^n(ψ) = q^n(φ ∘ ψ)`. -/
theorem wkQN_comp (n : ℕ) (φ ψ : Wk) :
    wkComp (wkQN n φ) (wkQN n ψ) = wkQN n (wkComp φ ψ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [wkQ_comp, ih]

/-- `t[φ][ψ] = t[φ ∘ ψ]`. -/
theorem Exp.wk_wk (t : Exp) (φ ψ : Wk) : (t.wk φ).wk ψ = t.wk (wkComp φ ψ) := by
  induction t generalizing φ ψ with
  | var x => rfl
  | ty i => rfl
  | nat => rfl
  | pi S T ihS ihT => simp [ihS, ihT, wkQ_comp]
  | ze => rfl
  | su t iht => simp [iht]
  | elimN T z s t ihT ihz ihs iht => simp [ihT, ihz, ihs, iht, wkQ_comp]
  | lam t iht => simp [iht, wkQ_comp]
  | app r s ihr ihs => simp [ihr, ihs]

/-- Left identity `id ∘ φ = φ`. -/
@[simp]
theorem wkComp_id_left (φ : Wk) : wkComp wkId φ = φ := rfl

/-- Right identity `φ ∘ id = φ`. -/
@[simp]
theorem wkComp_id_right (φ : Wk) : wkComp φ wkId = φ := rfl

/-- Associativity `(φ ∘ ψ) ∘ χ = φ ∘ (ψ ∘ χ)`. -/
theorem wkComp_assoc (φ ψ χ : Wk) :
    wkComp (wkComp φ ψ) χ = wkComp φ (wkComp ψ χ) := rfl

/-! ## Substitutions -/

/-- A substitution `σ : ℕ → Exp` maps each de Bruijn index to an expression. -/
abbrev Subst : Type := ℕ → Exp

/-- Identity substitution `id(x) = x`. -/
@[expose] def substId : Subst := Exp.var

/-- Extension `(σ, s/x)` of a substitution `σ` by `s` at index `0`. -/
@[expose] def substExt (σ : Subst) (s : Exp) : Subst
  | 0 => s
  | x + 1 => σ x

/-- Single substitution `[s/x] := (id, s/x)`. -/
@[expose] def substSingle (s : Exp) : Subst := substExt substId s

/-- Double simultaneous substitution `[s₁/x, s₂/y] := (id, s₁/x, s₂/y)`. -/
@[expose] def substDouble (s₁ s₂ : Exp) : Subst := substExt (substExt substId s₁) s₂

/-- Definitional equation for `substSingle`. -/
theorem substSingle_def (s : Exp) : substSingle s = substExt substId s := rfl

/-- Definitional equation for `substDouble`. -/
theorem substDouble_def (s₁ s₂ : Exp) :
    substDouble s₁ s₂ = substExt (substExt substId s₁) s₂ := rfl

/-- Lifting a substitution `σ` under a binder. -/
@[expose] def substQ (σ : Subst) : Subst
  | 0 => .var 0
  | x + 1 => (σ x).wk wkShift

/-- Iterated binder lifting `q^n(σ)` of a substitution `σ`. -/
@[expose] def substQN : ℕ → Subst → Subst
  | 0, σ => σ
  | n + 1, σ => substQ (substQN n σ)

/-- Pointwise application of a weakening `φ` to a substitution `σ`, written `σ[φ]`. -/
@[expose] def substWk (σ : Subst) (φ : Wk) : Subst := fun x => (σ x).wk φ

@[simp]
theorem substId_apply (x : ℕ) : substId x = Exp.var x := rfl

@[simp]
theorem substExt_zero (σ : Subst) (s : Exp) : substExt σ s 0 = s := rfl

@[simp]
theorem substExt_succ (σ : Subst) (s : Exp) (x : ℕ) : substExt σ s (x + 1) = σ x := rfl

@[simp]
theorem substSingle_zero (s : Exp) : substSingle s 0 = s := rfl

@[simp]
theorem substSingle_succ (s : Exp) (x : ℕ) : substSingle s (x + 1) = Exp.var x := rfl

@[simp]
theorem substDouble_zero (s₁ s₂ : Exp) : substDouble s₁ s₂ 0 = s₂ := rfl

@[simp]
theorem substDouble_one (s₁ s₂ : Exp) : substDouble s₁ s₂ 1 = s₁ := rfl

@[simp]
theorem substDouble_succ_succ (s₁ s₂ : Exp) (x : ℕ) :
    substDouble s₁ s₂ (x + 2) = Exp.var x := rfl

@[simp]
theorem substQ_zero (σ : Subst) : substQ σ 0 = Exp.var 0 := rfl

@[simp]
theorem substQ_succ (σ : Subst) (x : ℕ) : substQ σ (x + 1) = (σ x).wk wkShift := rfl

@[simp]
theorem substQN_zero (σ : Subst) : substQN 0 σ = σ := rfl

@[simp]
theorem substQN_succ (n : ℕ) (σ : Subst) : substQN (n + 1) σ = substQ (substQN n σ) := rfl

@[simp]
theorem substWk_apply (σ : Subst) (φ : Wk) (x : ℕ) : substWk σ φ x = (σ x).wk φ := rfl

/-- Application of a substitution `σ` to an expression `t`, written `t[σ]`. -/
@[expose] def Exp.subst : Exp → Subst → Exp
  | .var x, σ => σ x
  | .ty i, _ => .ty i
  | .nat, _ => .nat
  | .pi S T, σ => .pi (S.subst σ) (T.subst (substQ σ))
  | .ze, _ => .ze
  | .su t, σ => .su (t.subst σ)
  | .elimN T z s t, σ =>
      .elimN (T.subst (substQ σ)) (z.subst σ) (s.subst (substQ (substQ σ))) (t.subst σ)
  | .lam t, σ => .lam (t.subst (substQ σ))
  | .app r s, σ => .app (r.subst σ) (s.subst σ)

/-- Composition of substitutions `(σ ∘ τ)(x) = (σ(x))[τ]`. -/
@[expose] def substComp (σ τ : Subst) : Subst := fun x => (σ x).subst τ

@[simp]
theorem substComp_apply (σ τ : Subst) (x : ℕ) : substComp σ τ x = (σ x).subst τ := rfl

@[simp]
theorem Exp.subst_var (x : ℕ) (σ : Subst) : (Exp.var x).subst σ = σ x := rfl

@[simp]
theorem Exp.subst_ty (i : ℕ) (σ : Subst) : (Exp.ty i).subst σ = Exp.ty i := rfl

@[simp]
theorem Exp.subst_nat (σ : Subst) : Exp.nat.subst σ = Exp.nat := rfl

@[simp]
theorem Exp.subst_pi (S T : Exp) (σ : Subst) :
    (Exp.pi S T).subst σ = Exp.pi (S.subst σ) (T.subst (substQ σ)) := rfl

@[simp]
theorem Exp.subst_ze (σ : Subst) : Exp.ze.subst σ = Exp.ze := rfl

@[simp]
theorem Exp.subst_su (t : Exp) (σ : Subst) : (Exp.su t).subst σ = Exp.su (t.subst σ) := rfl

@[simp]
theorem Exp.subst_elimN (T z s t : Exp) (σ : Subst) :
    (Exp.elimN T z s t).subst σ =
      Exp.elimN (T.subst (substQ σ)) (z.subst σ) (s.subst (substQ (substQ σ))) (t.subst σ) := rfl

@[simp]
theorem Exp.subst_lam (t : Exp) (σ : Subst) :
    (Exp.lam t).subst σ = Exp.lam (t.subst (substQ σ)) := rfl

@[simp]
theorem Exp.subst_app (r s : Exp) (σ : Subst) :
    (Exp.app r s).subst σ = Exp.app (r.subst σ) (s.subst σ) := rfl

/-- Embedding `ι(φ)` of a weakening `φ` into substitutions. -/
@[expose] def wkToSubst (φ : Wk) : Subst := fun x => Exp.var (φ x)

@[simp]
theorem wkToSubst_apply (φ : Wk) (x : ℕ) : wkToSubst φ x = Exp.var (φ x) := rfl

/-- `ι(q(φ)) = q(ι(φ))`. -/
theorem wkToSubst_q (φ : Wk) : wkToSubst (wkQ φ) = substQ (wkToSubst φ) := by
  funext x
  cases x <;> rfl

/-- `t[φ] = t[ι(φ)]`. -/
theorem Exp.wk_eq_subst_wkToSubst (t : Exp) (φ : Wk) :
    t.wk φ = t.subst (wkToSubst φ) := by
  induction t generalizing φ with
  | var x => rfl
  | ty i => rfl
  | nat => rfl
  | pi S T ihS ihT => simp [ihS, ihT, wkToSubst_q]
  | ze => rfl
  | su t iht => simp [iht]
  | elimN T z s t ihT ihz ihs iht => simp [ihT, ihz, ihs, iht, wkToSubst_q]
  | lam t iht => simp [iht, wkToSubst_q]
  | app r s ihr ihs => simp [ihr, ihs]

/-- `ι(id) = id`. -/
@[simp]
theorem wkToSubst_id : wkToSubst wkId = substId := rfl

/-- `ι(⇑)(x) = x + 1`. -/
@[simp]
theorem wkToSubst_shift (x : ℕ) : wkToSubst wkShift x = Exp.var (x + 1) := rfl

/-- `ι(φ ∘ ψ) = ι(φ) ∘ ι(ψ)`. -/
theorem wkToSubst_comp (φ ψ : Wk) :
    wkToSubst (wkComp φ ψ) = substComp (wkToSubst φ) (wkToSubst ψ) := rfl

/-- `q(id) = id`. -/
@[simp]
theorem substQ_id : substQ substId = substId := by
  funext x
  cases x <;> rfl

@[simp]
theorem substQN_id (n : ℕ) : substQN n substId = substId := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

/-- `t[id] = t`. -/
@[simp]
theorem Exp.subst_id (t : Exp) : t.subst substId = t := by
  induction t with
  | var x => rfl
  | ty i => rfl
  | nat => rfl
  | pi S T ihS ihT => simp [ihS, ihT]
  | ze => rfl
  | su t iht => simp [iht]
  | elimN T z s t ihT ihz ihs iht => simp [ihT, ihz, ihs, iht]
  | lam t iht => simp [iht]
  | app r s ihr ihs => simp [ihr, ihs]

end Papers.arxiv_2610_21131
