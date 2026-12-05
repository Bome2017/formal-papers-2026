module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Berardi, Ugo de' Liguoro, Daisuke
   Kimura, Daniel Osorio-Valencia, "An Infinitary Lambda Calculus with Global Trace Condition
   (Extended Abstract)", arXiv:2606.23573, https://arxiv.org/abs/2606.23573. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
public import Papers.arxiv_2606_23573.Substitution
import Mathlib.Data.Finset.Union

/-!
# Positions, `cond`-Depth, and One-Step Reduction

This module formalizes tree positions `Pos = {1, 2}*`, the `cond`-depth of a position
(Definition 8, `def:cond-convergence`), the `β`- and `cond`-reduction rules (Definition 5),
position-indexed compatible closure `ReducesAt`, the reduction relations `Reduces` and
`ReducesStar`, normal forms (`Relation.Normal`), and minimum-`cond`-depth redexes from
Sections 1 and 3 of `arXiv:2606.23573`.

## Main definitions

- `Pos`: finite binary paths (`List Bool`, with `false` = `1` and `true` = `2`).
- `Term.condDepth`: number of right (`2`) edges exiting a `cond` node along a position.
- `BetaReduces`, `CondReduces`, `RootReduces`: root notions of reduction (Definition 5).
- `ReducesAt`, `Reduces`, `ReducesStar`: position-tracked compatible closure and its
  reflexive-transitive closure.
- `IsNormalForm`: `Relation.Normal Reduces`.
- `IsMinCondDepthRedex`: redex positions attaining the minimum `cond`-depth in a term.

## Main results

- `ReducesAt.fv_subset`: reduction never introduces free variables.
- `ReducesAt.trunc_eq_of_le_length`: contracting a redex at `p` preserves truncations of depth
  `≤ p.length`.
- `ReducesAt.simulSubst`, `ReducesAt.condDepth_simulSubst`: reduction is closed under
  capture-avoiding simultaneous substitution and preserves both redex position and `cond`-depth.
- `ReducesAt.exists_of_trunc_eq`: redexes at `p` (and their `cond`-depth) are determined by the
  truncation of depth `p.length + 2`.
-/

namespace Papers.arxiv_2606_23573

public section

/-- A tree position in `{1, 2}*`, encoded as `List Bool` with `false` representing `1` (the body
of `abs`/`succ`, or the left argument of `app`/`cond`) and `true` representing `2` (the right
argument of `app`/`cond`). -/
abbrev Pos := List Bool

namespace LNRowTerm

/-- Subterm of a locally nameless infinitary term at position `p`. -/
def subterm (t : LNRowTerm) : Pos → Option LNRowTerm
  | [] => some t
  | false :: q =>
    match t.destView with
    | .abs _ b => b.subterm q
    | .app u _ => u.subterm q
    | .succ u => u.subterm q
    | .cond u _ => u.subterm q
    | _ => none
  | true :: q =>
    match t.destView with
    | .app _ v => v.subterm q
    | .cond _ v => v.subterm q
    | _ => none

/-- The `cond`-depth of position `p` in an `LNRowTerm`: the number of prefixes `q ++ [true]` of `p`
at which `t ↾ q` is a `cond` node (Definition 8, `def:cond-convergence`). -/
def condDepth (t : LNRowTerm) : Pos → ℕ
  | [] => 0
  | false :: q =>
    match t.destView with
    | .abs _ b => b.condDepth q
    | .app u _ => u.condDepth q
    | .succ u => u.condDepth q
    | .cond u _ => u.condDepth q
    | _ => 0
  | true :: q =>
    match t.destView with
    | .app _ v => v.condDepth q
    | .cond _ v => v.condDepth q + 1
    | _ => 0

@[simp]
theorem subterm_nil (t : LNRowTerm) : t.subterm [] = some t := by rfl

@[simp]
theorem condDepth_nil (t : LNRowTerm) : t.condDepth [] = 0 := by rfl

@[simp]
theorem condDepth_abs (A : SimpleType) (b : LNRowTerm) (q : Pos) :
    (abs A b).condDepth (false :: q) = b.condDepth q := by
  simp [condDepth]

@[simp]
theorem condDepth_app_false (u v : LNRowTerm) (q : Pos) :
    (app u v).condDepth (false :: q) = u.condDepth q := by
  simp [condDepth]

@[simp]
theorem condDepth_app_true (u v : LNRowTerm) (q : Pos) :
    (app u v).condDepth (true :: q) = v.condDepth q := by
  simp [condDepth]

@[simp]
theorem condDepth_succ (u : LNRowTerm) (q : Pos) :
    (succ u).condDepth (false :: q) = u.condDepth q := by
  simp [condDepth]

@[simp]
theorem condDepth_cond_false (u v : LNRowTerm) (q : Pos) :
    (cond u v).condDepth (false :: q) = u.condDepth q := by
  simp [condDepth]

@[simp]
theorem condDepth_cond_true (u v : LNRowTerm) (q : Pos) :
    (cond u v).condDepth (true :: q) = v.condDepth q + 1 := by
  simp [condDepth]

/-- `condDepth` is always bounded above by the position length. -/
theorem condDepth_le_length (t : LNRowTerm) (p : Pos) : t.condDepth p ≤ p.length := by
  induction p generalizing t with
  | nil => simp
  | cons b q ih =>
    cases b with
    | false =>
      simp only [condDepth, List.length_cons]
      cases t.destView <;> first | exact Nat.zero_le _ | exact Nat.le_succ_of_le (ih _)
    | true =>
      simp only [condDepth, List.length_cons]
      cases t.destView with
      | app _ v => exact Nat.le_succ_of_le (ih v)
      | cond _ v => exact Nat.succ_le_succ (ih v)
      | _ => exact Nat.zero_le _

/-- Closing a free variable preserves `subterm` validity. -/
theorem subterm_closeRec_isSome (k : ℕ) (x : Var) (t : LNRowTerm) (p : Pos) :
    ((closeRec k x t).subterm p).isSome = (t.subterm p).isSome := by
  induction p generalizing k t with
  | nil => simp
  | cons b q ih =>
    cases hdt : t.destView with
    | bvar i =>
      have ht : t = LNRowTerm.bvar i := by rw [← mkView_destView t, hdt, mkView_bvar]
      subst ht; cases b <;> simp [subterm]
    | fvar y =>
      have ht : t = LNRowTerm.fvar y := by rw [← mkView_destView t, hdt, mkView_fvar]
      subst ht; cases b <;> by_cases hyx : y = x <;> simp [subterm, hyx]
    | abs A u =>
      have ht : t = LNRowTerm.abs A u := by rw [← mkView_destView t, hdt, mkView_abs]
      subst ht; cases b with
      | false => simp only [closeRec_abs, subterm, destView_abs]; exact ih (k + 1) u
      | true => simp [subterm]
    | app u v =>
      have ht : t = LNRowTerm.app u v := by rw [← mkView_destView t, hdt, mkView_app]
      subst ht; cases b with
      | false => simp only [closeRec_app, subterm, destView_app]; exact ih k u
      | true => simp only [closeRec_app, subterm, destView_app]; exact ih k v
    | zero =>
      have ht : t = LNRowTerm.zero := by rw [← mkView_destView t, hdt, mkView_zero]
      subst ht; cases b <;> simp [subterm]
    | succ u =>
      have ht : t = LNRowTerm.succ u := by rw [← mkView_destView t, hdt, mkView_succ]
      subst ht; cases b with
      | false => simp only [closeRec_succ, subterm, destView_succ]; exact ih k u
      | true => simp [subterm]
    | cond u v =>
      have ht : t = LNRowTerm.cond u v := by rw [← mkView_destView t, hdt, mkView_cond]
      subst ht; cases b with
      | false => simp only [closeRec_cond, subterm, destView_cond]; exact ih k u
      | true => simp only [closeRec_cond, subterm, destView_cond]; exact ih k v

/-- Closing a free variable leaves `condDepth` unchanged at every position. -/
theorem condDepth_closeRec (k : ℕ) (x : Var) (t : LNRowTerm) (p : Pos) :
    (closeRec k x t).condDepth p = t.condDepth p := by
  induction p generalizing k t with
  | nil => simp
  | cons b q ih =>
    cases hdt : t.destView with
    | bvar i =>
      have ht : t = LNRowTerm.bvar i := by rw [← mkView_destView t, hdt, mkView_bvar]
      subst ht; cases b <;> simp [condDepth]
    | fvar y =>
      have ht : t = LNRowTerm.fvar y := by rw [← mkView_destView t, hdt, mkView_fvar]
      subst ht; cases b <;> by_cases hyx : y = x <;> simp [condDepth, hyx]
    | abs A u =>
      have ht : t = LNRowTerm.abs A u := by rw [← mkView_destView t, hdt, mkView_abs]
      subst ht; cases b with
      | false => simp only [closeRec_abs, condDepth_abs]; exact ih (k + 1) u
      | true => simp [condDepth]
    | app u v =>
      have ht : t = LNRowTerm.app u v := by rw [← mkView_destView t, hdt, mkView_app]
      subst ht; cases b with
      | false => simp only [closeRec_app, condDepth_app_false]; exact ih k u
      | true => simp only [closeRec_app, condDepth_app_true]; exact ih k v
    | zero =>
      have ht : t = LNRowTerm.zero := by rw [← mkView_destView t, hdt, mkView_zero]
      subst ht; cases b <;> simp [condDepth]
    | succ u =>
      have ht : t = LNRowTerm.succ u := by rw [← mkView_destView t, hdt, mkView_succ]
      subst ht; cases b with
      | false => simp only [closeRec_succ, condDepth_succ]; exact ih k u
      | true => simp [condDepth]
    | cond u v =>
      have ht : t = LNRowTerm.cond u v := by rw [← mkView_destView t, hdt, mkView_cond]
      subst ht; cases b with
      | false => simp only [closeRec_cond, condDepth_cond_false]; exact ih k u
      | true => simp only [closeRec_cond, condDepth_cond_true, ih k v]

/-- Depth-`n` truncation of `openRec k u t` depends only on `trunc n t`. -/
theorem trunc_openRec_eq_of_trunc_eq {k : ℕ} {u : LNRowTerm} {n : ℕ} {t₁ t₂ : LNRowTerm}
    (h : trunc n t₁ = trunc n t₂) :
    trunc n (openRec k u t₁) = trunc n (openRec k u t₂) := by
  induction n generalizing k t₁ t₂ with
  | zero => simp
  | succ n ih =>
    rw [trunc_succ, trunc_succ] at h
    cases h1 : t₁.destView <;> cases h2 : t₂.destView <;>
      simp only [h1, h2, reduceCtorEq] at h
    · have ht1 := (mkView_destView t₁).symm; rw [h1, mkView_bvar] at ht1
      have ht2 := (mkView_destView t₂).symm; rw [h2, mkView_bvar] at ht2
      subst ht1; subst ht2; rw [LNBotTerm.bvar.inj h]
    · have ht1 := (mkView_destView t₁).symm; rw [h1, mkView_fvar] at ht1
      have ht2 := (mkView_destView t₂).symm; rw [h2, mkView_fvar] at ht2
      subst ht1; subst ht2; rw [LNBotTerm.fvar.inj h]
    · have ht1 := (mkView_destView t₁).symm; rw [h1, mkView_abs] at ht1
      have ht2 := (mkView_destView t₂).symm; rw [h2, mkView_abs] at ht2
      subst ht1; subst ht2
      rcases LNBotTerm.abs.inj h with ⟨rfl, hb⟩
      rw [openRec_abs, openRec_abs, trunc_succ_abs, trunc_succ_abs, ih hb]
    · have ht1 := (mkView_destView t₁).symm; rw [h1, mkView_app] at ht1
      have ht2 := (mkView_destView t₂).symm; rw [h2, mkView_app] at ht2
      subst ht1; subst ht2
      rcases LNBotTerm.app.inj h with ⟨ha, hb⟩
      rw [openRec_app, openRec_app, trunc_succ_app, trunc_succ_app, ih ha, ih hb]
    · have ht1 := (mkView_destView t₁).symm; rw [h1, mkView_zero] at ht1
      have ht2 := (mkView_destView t₂).symm; rw [h2, mkView_zero] at ht2
      subst ht1; subst ht2; rfl
    · have ht1 := (mkView_destView t₁).symm; rw [h1, mkView_succ] at ht1
      have ht2 := (mkView_destView t₂).symm; rw [h2, mkView_succ] at ht2
      subst ht1; subst ht2
      rw [openRec_succ, openRec_succ, trunc_succ_succ, trunc_succ_succ,
        ih (LNBotTerm.succ.inj h)]
    · have ht1 := (mkView_destView t₁).symm; rw [h1, mkView_cond] at ht1
      have ht2 := (mkView_destView t₂).symm; rw [h2, mkView_cond] at ht2
      subst ht1; subst ht2
      rcases LNBotTerm.cond.inj h with ⟨ha, hb⟩
      rw [openRec_cond, openRec_cond, trunc_succ_cond, trunc_succ_cond, ih ha, ih hb]

/-- `condDepth t p` depends only on `trunc p.length t`. -/
theorem condDepth_eq_of_trunc_eq {t₁ t₂ : LNRowTerm} {p : Pos}
    (h : t₁.trunc p.length = t₂.trunc p.length) :
    t₁.condDepth p = t₂.condDepth p := by
  induction p generalizing t₁ t₂ with
  | nil => simp
  | cons b q ih =>
    simp only [List.length_cons] at h
    rw [trunc_succ, trunc_succ] at h
    cases h1 : t₁.destView <;> cases h2 : t₂.destView <;>
      simp only [h1, h2, reduceCtorEq] at h
    · cases b <;> simp [condDepth, h1, h2]
    · cases b <;> simp [condDepth, h1, h2]
    · rcases LNBotTerm.abs.inj h with ⟨_, hb⟩
      cases b with
      | false => simp only [condDepth, h1, h2]; exact ih hb
      | true => simp [condDepth, h1, h2]
    · rcases LNBotTerm.app.inj h with ⟨ha, hb⟩
      cases b with
      | false => simp only [condDepth, h1, h2]; exact ih ha
      | true => simp only [condDepth, h1, h2]; exact ih hb
    · cases b <;> simp [condDepth, h1, h2]
    · cases b with
      | false => simp only [condDepth, h1, h2]; exact ih (LNBotTerm.succ.inj h)
      | true => simp [condDepth, h1, h2]
    · rcases LNBotTerm.cond.inj h with ⟨ha, hb⟩
      cases b with
      | false => simp only [condDepth, h1, h2]; exact ih ha
      | true => simp only [condDepth, h1, h2, ih hb]

end LNRowTerm

namespace Term

/-- Predicate asserting that `t` is a variable. -/
abbrev isVar (t : Term) : Prop := ∃ x, t = var x

theorem isVar_var (x : Var) : (var x).isVar := ⟨x, rfl⟩

@[simp]
theorem not_isVar_abs (x : Var) (A : SimpleType) (t : Term) : ¬ (abs x A t).isVar := by
  rintro ⟨y, h⟩; exact var_ne_abs h.symm

@[simp]
theorem not_isVar_app (t s : Term) : ¬ (app t s).isVar := by
  rintro ⟨y, h⟩; exact var_ne_app h.symm

@[simp]
theorem not_isVar_zero : ¬ zero.isVar := by
  rintro ⟨y, h⟩; exact var_ne_zero h.symm

@[simp]
theorem not_isVar_succ (t : Term) : ¬ (succ t).isVar := by
  rintro ⟨y, h⟩; exact var_ne_succ h.symm

@[simp]
theorem not_isVar_cond (t s : Term) : ¬ (cond t s).isVar := by
  rintro ⟨y, h⟩; exact var_ne_cond h.symm

/-- Predicate asserting that `p` is a valid position in the syntactic tree of `t`. -/
def IsPos (t : Term) (p : Pos) : Prop := (t.ln.subterm p).isSome = true

@[simp]
theorem isPos_nil (t : Term) : t.IsPos [] := by simp [IsPos]

theorem isPos_var_iff (x : Var) (p : Pos) : (var x).IsPos p ↔ p = [] := by
  cases p with
  | nil => simp [IsPos]
  | cons b q => cases b <;> simp [IsPos, LNRowTerm.subterm]

theorem isPos_zero_iff (p : Pos) : zero.IsPos p ↔ p = [] := by
  cases p with
  | nil => simp [IsPos]
  | cons b q => cases b <;> simp [IsPos, LNRowTerm.subterm]

theorem isPos_succ_iff (t : Term) (p : Pos) :
    (succ t).IsPos p ↔ p = [] ∨ ∃ q, p = false :: q ∧ t.IsPos q := by
  cases p with
  | nil => simp [IsPos]
  | cons b q => cases b <;> simp [IsPos, LNRowTerm.subterm]

theorem isPos_abs_iff (x : Var) (A : SimpleType) (t : Term) (p : Pos) :
    (abs x A t).IsPos p ↔ p = [] ∨ ∃ q, p = false :: q ∧ t.IsPos q := by
  cases p with
  | nil => simp [IsPos]
  | cons b q =>
    cases b <;> simp [IsPos, LNRowTerm.subterm, LNRowTerm.subterm_closeRec_isSome]

theorem isPos_app_iff (t s : Term) (p : Pos) :
    (app t s).IsPos p ↔
      p = [] ∨ (∃ q, p = false :: q ∧ t.IsPos q) ∨ (∃ q, p = true :: q ∧ s.IsPos q) := by
  cases p with
  | nil => simp [IsPos]
  | cons b q => cases b <;> simp [IsPos, LNRowTerm.subterm]

theorem isPos_cond_iff (t s : Term) (p : Pos) :
    (cond t s).IsPos p ↔
      p = [] ∨ (∃ q, p = false :: q ∧ t.IsPos q) ∨ (∃ q, p = true :: q ∧ s.IsPos q) := by
  cases p with
  | nil => simp [IsPos]
  | cons b q => cases b <;> simp [IsPos, LNRowTerm.subterm]

/-- Validity of a position `p` depends only on `t.trunc (p.length + 1)`. -/
theorem isPos_eq_of_trunc_eq {t₁ t₂ : Term} {p : Pos}
    (h : t₁.trunc (p.length + 1) = t₂.trunc (p.length + 1)) :
    t₁.IsPos p ↔ t₂.IsPos p := by
  suffices ∀ (a b : LNRowTerm) (q : Pos),
      a.trunc (q.length + 1) = b.trunc (q.length + 1) →
      (a.subterm q).isSome = (b.subterm q).isSome by
    rw [trunc_eq_ln_trunc, trunc_eq_ln_trunc] at h
    simp only [IsPos, this t₁.ln t₂.ln p h]
  intro a b q
  induction q generalizing a b with
  | nil => intro _; simp
  | cons dir r ih =>
    intro htr
    simp only [List.length_cons, Nat.succ_add] at htr
    rw [LNRowTerm.trunc_succ, LNRowTerm.trunc_succ] at htr
    cases ha : a.destView <;> cases hb : b.destView <;>
      simp only [ha, hb, reduceCtorEq] at htr
    · cases dir <;> simp [LNRowTerm.subterm, ha, hb]
    · cases dir <;> simp [LNRowTerm.subterm, ha, hb]
    · rcases LNBotTerm.abs.inj htr with ⟨_, hbody⟩
      cases dir with
      | false => simp only [LNRowTerm.subterm, ha, hb]; exact ih _ _ hbody
      | true => simp [LNRowTerm.subterm, ha, hb]
    · rcases LNBotTerm.app.inj htr with ⟨h1, h2⟩
      cases dir with
      | false => simp only [LNRowTerm.subterm, ha, hb]; exact ih _ _ h1
      | true => simp only [LNRowTerm.subterm, ha, hb]; exact ih _ _ h2
    · cases dir <;> simp [LNRowTerm.subterm, ha, hb]
    · cases dir with
      | false => simp only [LNRowTerm.subterm, ha, hb]; exact ih _ _ (LNBotTerm.succ.inj htr)
      | true => simp [LNRowTerm.subterm, ha, hb]
    · rcases LNBotTerm.cond.inj htr with ⟨h1, h2⟩
      cases dir with
      | false => simp only [LNRowTerm.subterm, ha, hb]; exact ih _ _ h1
      | true => simp only [LNRowTerm.subterm, ha, hb]; exact ih _ _ h2

/-- The `cond`-depth of position `p` in `t` (Definition 8, `def:cond-convergence`). -/
def condDepth (t : Term) (p : Pos) : ℕ := t.ln.condDepth p

@[simp]
theorem condDepth_nil (t : Term) : t.condDepth [] = 0 := by simp [condDepth]

@[simp]
theorem condDepth_abs (x : Var) (A : SimpleType) (t : Term) (q : Pos) :
    (abs x A t).condDepth (false :: q) = t.condDepth q := by
  simp [condDepth, LNRowTerm.condDepth_closeRec]

@[simp]
theorem condDepth_app_false (t s : Term) (q : Pos) :
    (app t s).condDepth (false :: q) = t.condDepth q := by
  simp [condDepth]

@[simp]
theorem condDepth_app_true (t s : Term) (q : Pos) :
    (app t s).condDepth (true :: q) = s.condDepth q := by
  simp [condDepth]

@[simp]
theorem condDepth_succ (t : Term) (q : Pos) :
    (succ t).condDepth (false :: q) = t.condDepth q := by
  simp [condDepth]

@[simp]
theorem condDepth_cond_false (t s : Term) (q : Pos) :
    (cond t s).condDepth (false :: q) = t.condDepth q := by
  simp [condDepth]

@[simp]
theorem condDepth_cond_true (t s : Term) (q : Pos) :
    (cond t s).condDepth (true :: q) = s.condDepth q + 1 := by
  simp [condDepth]

/-- `condDepth` is bounded above by the position length. -/
theorem condDepth_le_length (t : Term) (p : Pos) : t.condDepth p ≤ p.length :=
  LNRowTerm.condDepth_le_length t.ln p

/-- `condDepth t p` depends only on `t.trunc p.length`. -/
theorem condDepth_eq_of_trunc_eq {t₁ t₂ : Term} {p : Pos}
    (h : t₁.trunc p.length = t₂.trunc p.length) :
    t₁.condDepth p = t₂.condDepth p := by
  rw [trunc_eq_ln_trunc, trunc_eq_ln_trunc] at h
  exact LNRowTerm.condDepth_eq_of_trunc_eq h

/-- Iterated left-associated application `t s₁ s₂ ⋯ sₖ`. -/
def applyList (t : Term) (args : List Term) : Term :=
  args.foldl app t

@[simp]
theorem applyList_nil (t : Term) : applyList t [] = t := by rfl

@[simp]
theorem applyList_cons (t a : Term) (args : List Term) :
    applyList t (a :: args) = applyList (app t a) args := by rfl

theorem applyList_append (t : Term) (args₁ args₂ : List Term) :
    applyList t (args₁ ++ args₂) = applyList (applyList t args₁) args₂ := by
  simp [applyList, List.foldl_append]

theorem applyList_concat (t : Term) (args : List Term) (a : Term) :
    applyList t (args ++ [a]) = app (applyList t args) a := by
  rw [applyList_append]; rfl

/-- Simultaneous substitution distributes over iterated application. -/
theorem simulSubst_applyList (σ : Var → Term) (t : Term) (args : List Term) :
    (applyList t args).simulSubst σ = applyList (t.simulSubst σ) (args.map (simulSubst σ)) := by
  induction args generalizing t with
  | nil => rfl
  | cons a rest ih =>
    simp only [applyList_cons, List.map_cons, ih, simulSubst_app]

/-- Single substitution distributes over iterated application. -/
theorem subst_applyList (t : Term) (args : List Term) (x : Var) (s : Term) :
    (applyList t args).subst x s = applyList (t.subst x s) (args.map (fun a => a.subst x s)) := by
  simp only [subst_eq_simulSubst]
  exact simulSubst_applyList _ t args

/-- Free variables of `applyList t args`. -/
theorem fv_applyList (t : Term) (args : List Term) :
    (applyList t args).fv = t.fv ∪ ⋃ a ∈ args, a.fv := by
  induction args generalizing t with
  | nil => simp
  | cons a rest ih =>
    rw [applyList_cons, ih, fv_app]
    ext y
    simp only [Set.mem_union, Set.mem_iUnion, List.mem_cons]
    constructor
    · rintro ((ht | ha) | ⟨b, hb, hy⟩)
      · exact Or.inl ht
      · exact Or.inr ⟨a, Or.inl rfl, ha⟩
      · exact Or.inr ⟨b, Or.inr hb, hy⟩
    · rintro (ht | ⟨b, rfl | hb, hy⟩)
      · exact Or.inl (Or.inl ht)
      · exact Or.inl (Or.inr hy)
      · exact Or.inr ⟨b, hb, hy⟩

end Term

/-! ### Reduction Rules and Position-Tracked Compatible Closure (Definition 5) -/

/-- Root `β`-reduction `(λ x : A. t) u ↦_β t[x := u]` (Definition 5). -/
inductive BetaReduces : Term → Term → Prop where
  /-- Standard `β`-contraction at the root. -/
  | beta (x : Var) (A : SimpleType) (t u : Term) :
      BetaReduces (Term.app (Term.abs x A t) u) (t.subst x u)

/-- Root `cond`-reduction `cond(u, f) 0 ↦_cond u` and `cond(u, f) (succ(t)) ↦_cond f t`
(Definition 5). -/
inductive CondReduces : Term → Term → Prop where
  /-- Base case `cond(u, f) 0 ↦_cond u`. -/
  | zero (u f : Term) : CondReduces (Term.app (Term.cond u f) Term.zero) u
  /-- Step case `cond(u, f) (succ(t)) ↦_cond f t`. -/
  | succ (u f t : Term) :
      CondReduces (Term.app (Term.cond u f) (Term.succ t)) (Term.app f t)

/-- Combined root notion of reduction `↦_β ∪ ↦_cond`. -/
abbrev RootReduces (t t' : Term) : Prop :=
  BetaReduces t t' ∨ CondReduces t t'

/-- Position-tracked compatible closure `t ↦_p t'`, recording the exact tree position `p` of the
contracted redex. -/
inductive ReducesAt : Term → Pos → Term → Prop where
  /-- Root contraction at position `[]`. -/
  | root {t t' : Term} : RootReduces t t' → ReducesAt t [] t'
  /-- Contraction inside an abstraction body at position `false :: p`. -/
  | abs (x : Var) (A : SimpleType) {t t' : Term} {p : Pos} :
      ReducesAt t p t' → ReducesAt (Term.abs x A t) (false :: p) (Term.abs x A t')
  /-- Contraction in the function part of an application at position `false :: p`. -/
  | appL {t t' s : Term} {p : Pos} :
      ReducesAt t p t' → ReducesAt (Term.app t s) (false :: p) (Term.app t' s)
  /-- Contraction in the argument part of an application at position `true :: p`. -/
  | appR {t s s' : Term} {p : Pos} :
      ReducesAt s p s' → ReducesAt (Term.app t s) (true :: p) (Term.app t s')
  /-- Contraction inside `succ` at position `false :: p`. -/
  | succ {t t' : Term} {p : Pos} :
      ReducesAt t p t' → ReducesAt (Term.succ t) (false :: p) (Term.succ t')
  /-- Contraction in the base branch of `cond` at position `false :: p`. -/
  | condL {t t' s : Term} {p : Pos} :
      ReducesAt t p t' → ReducesAt (Term.cond t s) (false :: p) (Term.cond t' s)
  /-- Contraction in the step branch of `cond` at position `true :: p`. -/
  | condR {t s s' : Term} {p : Pos} :
      ReducesAt s p s' → ReducesAt (Term.cond t s) (true :: p) (Term.cond t s')

/-- One-step reduction `t ↦ t'` (compatible closure of `↦_β ∪ ↦_cond`). -/
abbrev Reduces (t t' : Term) : Prop := ∃ p : Pos, ReducesAt t p t'

/-- Multi-step finite reduction `t ↦* t'` (reflexive-transitive closure of `↦`). -/
abbrev ReducesStar : Term → Term → Prop := Relation.ReflTransGen Reduces

/-- A term is in normal form iff it contains no redex (`Cslib` `Relation.Normal`). -/
abbrev IsNormalForm (t : Term) : Prop := Relation.Normal Reduces t

/-- Position `p` locates a redex in `t`. -/
abbrev IsRedexPos (t : Term) (p : Pos) : Prop := ∃ t', ReducesAt t p t'

/-- Position `p` is a minimum-`cond`-depth redex of `t`. -/
abbrev IsMinCondDepthRedex (t : Term) (p : Pos) : Prop :=
  IsRedexPos t p ∧ ∀ q, IsRedexPos t q → t.condDepth p ≤ t.condDepth q

/-- Root reduction never introduces free variables. -/
theorem RootReduces.fv_subset {t t' : Term} (h : RootReduces t t') : t'.fv ⊆ t.fv := by
  rcases h with ⟨x, A, u, a⟩ | hcond
  · intro y hy
    have hsub := Term.fv_subst_subset u x a hy
    simp only [Term.fv_app, Term.fv_abs]
    rcases hsub with ⟨hyu, hyx⟩ | hya
    · exact Or.inl ⟨hyu, hyx⟩
    · exact Or.inr hya
  · cases hcond with
    | zero u f =>
      simp only [Term.fv_app, Term.fv_cond, Term.fv_zero, Set.union_empty]
      exact Set.subset_union_left
    | succ u f a =>
      simp only [Term.fv_app, Term.fv_cond, Term.fv_succ]
      exact Set.union_subset (Set.subset_union_of_subset_left Set.subset_union_right _)
        Set.subset_union_right

/-- Position-tracked reduction never introduces free variables. -/
theorem ReducesAt.fv_subset {t t' : Term} {p : Pos} (h : ReducesAt t p t') : t'.fv ⊆ t.fv := by
  induction h with
  | root hr => exact hr.fv_subset
  | abs x A _ ih =>
    simp only [Term.fv_abs]
    exact Set.sdiff_subset_sdiff_left ih
  | appL _ ih =>
    simp only [Term.fv_app]
    exact Set.union_subset_union_left _ ih
  | appR _ ih =>
    simp only [Term.fv_app]
    exact Set.union_subset_union_right _ ih
  | succ _ ih =>
    simp only [Term.fv_succ]; exact ih
  | condL _ ih =>
    simp only [Term.fv_cond]
    exact Set.union_subset_union_left _ ih
  | condR _ ih =>
    simp only [Term.fv_cond]
    exact Set.union_subset_union_right _ ih

/-- One-step reduction never introduces free variables. -/
theorem Reduces.fv_subset {t t' : Term} (h : Reduces t t') : t'.fv ⊆ t.fv := by
  obtain ⟨_, hp⟩ := h; exact hp.fv_subset

/-- Multi-step reduction never introduces free variables. -/
theorem ReducesStar.fv_subset {t t' : Term} (h : ReducesStar t t') : t'.fv ⊆ t.fv := by
  induction h with
  | refl => exact Set.Subset.rfl
  | tail _ hstep ih => exact hstep.fv_subset.trans ih

/-- Every redex position in `t` is a valid position of `t`. -/
theorem ReducesAt.isPos {t t' : Term} {p : Pos} (h : ReducesAt t p t') : t.IsPos p := by
  induction h with
  | root _ => simp [Term.IsPos]
  | abs x A _ ih =>
    simpa [Term.IsPos, LNRowTerm.subterm, LNRowTerm.subterm_closeRec_isSome] using ih
  | appL _ ih => simpa [Term.IsPos, LNRowTerm.subterm] using ih
  | appR _ ih => simpa [Term.IsPos, LNRowTerm.subterm] using ih
  | succ _ ih => simpa [Term.IsPos, LNRowTerm.subterm] using ih
  | condL _ ih => simpa [Term.IsPos, LNRowTerm.subterm] using ih
  | condR _ ih => simpa [Term.IsPos, LNRowTerm.subterm] using ih

/-- Contracting a redex at position `p` preserves all truncations of depth `n ≤ p.length`. -/
theorem ReducesAt.trunc_eq_of_le_length {t t' : Term} {p : Pos} (h : ReducesAt t p t')
    {n : ℕ} (hn : n ≤ p.length) : t.trunc n = t'.trunc n := by
  induction h generalizing n with
  | root _ =>
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
    subst hn0; simp
  | abs x A _ ih =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at hn
      have hsub := ih hn
      simp only [Term.trunc_succ_abs]
      congr 1
      have hclose : ∀ m (k : ℕ) (a b : LNRowTerm),
          a.trunc m = b.trunc m → (a.closeRec k x).trunc m = (b.closeRec k x).trunc m := by
        intro m
        induction m with
        | zero => intro _ _ _ _; simp
        | succ m ihm =>
          intro k a b hab
          rw [LNRowTerm.trunc_succ, LNRowTerm.trunc_succ] at hab
          cases ha : a.destView <;> cases hb : b.destView <;>
            simp only [ha, hb, reduceCtorEq] at hab
          · have ha' := (LNRowTerm.mkView_destView a).symm; rw [ha, LNRowTerm.mkView_bvar] at ha'
            have hb' := (LNRowTerm.mkView_destView b).symm; rw [hb, LNRowTerm.mkView_bvar] at hb'
            subst ha'; subst hb'; rw [LNBotTerm.bvar.inj hab]
          · have ha' := (LNRowTerm.mkView_destView a).symm; rw [ha, LNRowTerm.mkView_fvar] at ha'
            have hb' := (LNRowTerm.mkView_destView b).symm; rw [hb, LNRowTerm.mkView_fvar] at hb'
            subst ha'; subst hb'; rw [LNBotTerm.fvar.inj hab]
          · have ha' := (LNRowTerm.mkView_destView a).symm; rw [ha, LNRowTerm.mkView_abs] at ha'
            have hb' := (LNRowTerm.mkView_destView b).symm; rw [hb, LNRowTerm.mkView_abs] at hb'
            subst ha'; subst hb'
            rcases LNBotTerm.abs.inj hab with ⟨rfl, hbody⟩
            rw [LNRowTerm.closeRec_abs, LNRowTerm.closeRec_abs,
              LNRowTerm.trunc_succ_abs, LNRowTerm.trunc_succ_abs, ihm _ _ _ hbody]
          · have ha' := (LNRowTerm.mkView_destView a).symm; rw [ha, LNRowTerm.mkView_app] at ha'
            have hb' := (LNRowTerm.mkView_destView b).symm; rw [hb, LNRowTerm.mkView_app] at hb'
            subst ha'; subst hb'
            rcases LNBotTerm.app.inj hab with ⟨h1, h2⟩
            rw [LNRowTerm.closeRec_app, LNRowTerm.closeRec_app,
              LNRowTerm.trunc_succ_app, LNRowTerm.trunc_succ_app, ihm _ _ _ h1, ihm _ _ _ h2]
          · have ha' := (LNRowTerm.mkView_destView a).symm; rw [ha, LNRowTerm.mkView_zero] at ha'
            have hb' := (LNRowTerm.mkView_destView b).symm; rw [hb, LNRowTerm.mkView_zero] at hb'
            subst ha'; subst hb'; rfl
          · have ha' := (LNRowTerm.mkView_destView a).symm; rw [ha, LNRowTerm.mkView_succ] at ha'
            have hb' := (LNRowTerm.mkView_destView b).symm; rw [hb, LNRowTerm.mkView_succ] at hb'
            subst ha'; subst hb'
            rw [LNRowTerm.closeRec_succ, LNRowTerm.closeRec_succ,
              LNRowTerm.trunc_succ_succ, LNRowTerm.trunc_succ_succ,
              ihm _ _ _ (LNBotTerm.succ.inj hab)]
          · have ha' := (LNRowTerm.mkView_destView a).symm; rw [ha, LNRowTerm.mkView_cond] at ha'
            have hb' := (LNRowTerm.mkView_destView b).symm; rw [hb, LNRowTerm.mkView_cond] at hb'
            subst ha'; subst hb'
            rcases LNBotTerm.cond.inj hab with ⟨h1, h2⟩
            rw [LNRowTerm.closeRec_cond, LNRowTerm.closeRec_cond,
              LNRowTerm.trunc_succ_cond, LNRowTerm.trunc_succ_cond, ihm _ _ _ h1, ihm _ _ _ h2]
      rw [Term.trunc_eq_ln_trunc, Term.trunc_eq_ln_trunc] at hsub
      exact hclose n 0 _ _ hsub
  | appL _ ih =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at hn
      simp only [Term.trunc_succ_app]
      exact congrArg (fun x => LNBotTerm.app x _) (ih hn)
  | appR _ ih =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at hn
      simp only [Term.trunc_succ_app]
      exact congrArg (LNBotTerm.app _) (ih hn)
  | succ _ ih =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at hn
      simp only [Term.trunc_succ_succ]
      exact congrArg LNBotTerm.succ (ih hn)
  | condL _ ih =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at hn
      simp only [Term.trunc_succ_cond]
      exact congrArg (fun x => LNBotTerm.cond x _) (ih hn)
  | condR _ ih =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at hn
      simp only [Term.trunc_succ_cond]
      exact congrArg (LNBotTerm.cond _) (ih hn)

/-- Contracting a redex of `cond`-depth `≥ d` preserves all truncations of depth `n ≤ d`. -/
theorem ReducesAt.trunc_eq_of_le_condDepth {t t' : Term} {p : Pos} (h : ReducesAt t p t')
    {n : ℕ} (hn : n ≤ t.condDepth p) : t.trunc n = t'.trunc n :=
  h.trunc_eq_of_le_length (hn.trans (t.condDepth_le_length p))

/-- Root reduction is preserved under simultaneous substitution. -/
theorem RootReduces.simulSubst {t t' : Term} (h : RootReduces t t') (σ : Var → Term) :
    RootReduces (t.simulSubst σ) (t'.simulSubst σ) := by
  rcases h with ⟨x, A, body, a⟩ | hcond
  · left
    let S : Finset Var :=
      body.fvFinset ∪ body.fvFinset.biUnion (fun w => (σ w).fvFinset)
    let z := firstFresh S
    have hzS : z ∉ S := firstFresh_not_mem S
    have hz_body : z ∉ body.fv \ {x} := fun hmem =>
      hzS (Finset.mem_union_left _ (Term.mem_fvFinset.2 hmem.1))
    have hz_σ : ∀ w ∈ body.fv, w ≠ x → z ∉ (σ w).fv := fun w hw _ hzw =>
      hzS (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨w, Term.mem_fvFinset.2 hw, Term.mem_fvFinset.2 hzw⟩))
    rw [Term.simulSubst_app, Term.simulSubst_abs σ x z A body hz_body hz_σ]
    have hres :
        (body.simulSubst (Function.update σ x (Term.var z))).subst z (a.simulSubst σ) =
          (body.subst x a).simulSubst σ := by
      rw [Term.simulSubst_update_subst]
      · rw [Term.subst_eq_simulSubst, Term.simulSubst_comp]
        apply Term.simulSubst_eq_of_eqOn
        intro w _
        by_cases hwx : w = x
        · subst hwx; simp
        · simp [hwx]
      · exact hz_body
      · exact hz_σ
    rw [← hres]
    exact BetaReduces.beta z A _ _
  · right
    cases hcond with
    | zero u f =>
      simp only [Term.simulSubst_app, Term.simulSubst_cond, Term.simulSubst_zero]
      exact CondReduces.zero _ _
    | succ u f a =>
      simp only [Term.simulSubst_app, Term.simulSubst_cond, Term.simulSubst_succ]
      exact CondReduces.succ _ _ _

/-- Position-tracked reduction is preserved under simultaneous substitution at the exact same
position `p`. -/
theorem ReducesAt.simulSubst {t t' : Term} {p : Pos} (h : ReducesAt t p t') (σ : Var → Term) :
    ReducesAt (t.simulSubst σ) p (t'.simulSubst σ) := by
  induction h generalizing σ with
  | root hr => exact .root (hr.simulSubst σ)
  | @abs x A u u' q hsub ih =>
    let S : Finset Var :=
      u.fvFinset ∪ u.fvFinset.biUnion (fun w => (σ w).fvFinset)
    let z := firstFresh S
    have hzS : z ∉ S := firstFresh_not_mem S
    have hz_u : z ∉ u.fv \ {x} := fun hmem =>
      hzS (Finset.mem_union_left _ (Term.mem_fvFinset.2 hmem.1))
    have hz_u' : z ∉ u'.fv \ {x} := fun hmem =>
      hz_u ⟨hsub.fv_subset hmem.1, hmem.2⟩
    have hz_σu : ∀ w ∈ u.fv, w ≠ x → z ∉ (σ w).fv := fun w hw _ hzw =>
      hzS (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨w, Term.mem_fvFinset.2 hw, Term.mem_fvFinset.2 hzw⟩))
    have hz_σu' : ∀ w ∈ u'.fv, w ≠ x → z ∉ (σ w).fv := fun w hw hne =>
      hz_σu w (hsub.fv_subset hw) hne
    rw [Term.simulSubst_abs σ x z A u hz_u hz_σu,
      Term.simulSubst_abs σ x z A u' hz_u' hz_σu']
    exact .abs z A (ih (Function.update σ x (Term.var z)))
  | appL _ ih =>
    simp only [Term.simulSubst_app]; exact .appL (ih σ)
  | appR _ ih =>
    simp only [Term.simulSubst_app]; exact .appR (ih σ)
  | succ _ ih =>
    simp only [Term.simulSubst_succ]; exact .succ (ih σ)
  | condL _ ih =>
    simp only [Term.simulSubst_cond]; exact .condL (ih σ)
  | condR _ ih =>
    simp only [Term.simulSubst_cond]; exact .condR (ih σ)

/-- Position-tracked reduction is preserved under single substitution at the exact same position. -/
theorem ReducesAt.subst {t t' : Term} {p : Pos} (h : ReducesAt t p t') (x : Var) (s : Term) :
    ReducesAt (t.subst x s) p (t'.subst x s) := by
  rw [Term.subst_eq_simulSubst, Term.subst_eq_simulSubst]
  exact h.simulSubst _

/-- One-step reduction is preserved under simultaneous substitution. -/
theorem Reduces.simulSubst {t t' : Term} (h : Reduces t t') (σ : Var → Term) :
    Reduces (t.simulSubst σ) (t'.simulSubst σ) := by
  obtain ⟨p, hp⟩ := h; exact ⟨p, hp.simulSubst σ⟩

/-- One-step reduction is preserved under single substitution. -/
theorem Reduces.subst {t t' : Term} (h : Reduces t t') (x : Var) (s : Term) :
    Reduces (t.subst x s) (t'.subst x s) := by
  rw [Term.subst_eq_simulSubst, Term.subst_eq_simulSubst]
  exact h.simulSubst _

/-- Simultaneous substitution preserves the `cond`-depth of any redex position. -/
theorem ReducesAt.condDepth_simulSubst {t t' : Term} {p : Pos} (h : ReducesAt t p t')
    (σ : Var → Term) :
    (t.simulSubst σ).condDepth p = t.condDepth p := by
  induction h generalizing σ with
  | root _ => simp
  | @abs x A u _ q _ ih =>
    let S : Finset Var :=
      u.fvFinset ∪ u.fvFinset.biUnion (fun w => (σ w).fvFinset)
    let z := firstFresh S
    have hzS : z ∉ S := firstFresh_not_mem S
    have hz_u : z ∉ u.fv \ {x} := fun hmem =>
      hzS (Finset.mem_union_left _ (Term.mem_fvFinset.2 hmem.1))
    have hz_σ : ∀ w ∈ u.fv, w ≠ x → z ∉ (σ w).fv := fun w hw _ hzw =>
      hzS (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨w, Term.mem_fvFinset.2 hw, Term.mem_fvFinset.2 hzw⟩))
    rw [Term.simulSubst_abs σ x z A u hz_u hz_σ, Term.condDepth_abs, Term.condDepth_abs]
    exact ih (Function.update σ x (Term.var z))
  | appL _ ih =>
    rw [Term.simulSubst_app, Term.condDepth_app_false, Term.condDepth_app_false]; exact ih σ
  | appR _ ih =>
    rw [Term.simulSubst_app, Term.condDepth_app_true, Term.condDepth_app_true]; exact ih σ
  | succ _ ih =>
    rw [Term.simulSubst_succ, Term.condDepth_succ, Term.condDepth_succ]; exact ih σ
  | condL _ ih =>
    rw [Term.simulSubst_cond, Term.condDepth_cond_false, Term.condDepth_cond_false]; exact ih σ
  | condR _ ih =>
    rw [Term.simulSubst_cond, Term.condDepth_cond_true, Term.condDepth_cond_true, ih σ]

/-- Single substitution preserves the `cond`-depth of any redex position. -/
theorem ReducesAt.condDepth_subst {t t' : Term} {p : Pos} (h : ReducesAt t p t')
    (x : Var) (s : Term) :
    (t.subst x s).condDepth p = t.condDepth p := by
  rw [Term.subst_eq_simulSubst]
  exact h.condDepth_simulSubst _

/-! ### Inversion Lemmas for `ReducesAt` -/

private lemma rootReduces_app_only {t t' : Term} (h : RootReduces t t') :
    ∃ u v, t = Term.app u v := by
  rcases h with ⟨x, A, u, a⟩ | hcond
  · exact ⟨Term.abs x A u, a, rfl⟩
  · cases hcond with
    | zero => exact ⟨_, _, rfl⟩
    | succ => exact ⟨_, _, rfl⟩

@[simp]
theorem not_reducesAt_var (x : Var) (p : Pos) (w : Term) : ¬ ReducesAt (Term.var x) p w := by
  intro h
  generalize heq : Term.var x = u at h
  cases h with
  | root hr =>
    obtain ⟨a, b, hab⟩ := rootReduces_app_only hr
    exact Term.var_ne_app (heq.trans hab)
  | abs _ _ _ => exact Term.var_ne_abs heq
  | appL _ => exact Term.var_ne_app heq
  | appR _ => exact Term.var_ne_app heq
  | succ _ => exact Term.var_ne_succ heq
  | condL _ => exact Term.var_ne_cond heq
  | condR _ => exact Term.var_ne_cond heq

@[simp]
theorem not_reducesAt_zero (p : Pos) (w : Term) : ¬ ReducesAt Term.zero p w := by
  intro h
  generalize heq : Term.zero = u at h
  cases h with
  | root hr =>
    obtain ⟨a, b, hab⟩ := rootReduces_app_only hr
    exact Term.app_ne_zero (hab.symm.trans heq.symm)
  | abs _ _ _ => exact Term.abs_ne_zero heq.symm
  | appL _ => exact Term.app_ne_zero heq.symm
  | appR _ => exact Term.app_ne_zero heq.symm
  | succ _ => exact Term.zero_ne_succ heq
  | condL _ => exact Term.zero_ne_cond heq
  | condR _ => exact Term.zero_ne_cond heq

/-- Inversion of `ReducesAt` at the root position `[]`. -/
theorem reducesAt_nil_iff {t t' : Term} : ReducesAt t [] t' ↔ RootReduces t t' :=
  ⟨fun h => by cases h with | root hr => exact hr, ReducesAt.root⟩

/-- Inversion of `ReducesAt` on `Term.abs x A t` (equivariant under `α`-equivalence). -/
theorem reducesAt_abs_iff {x : Var} {A : SimpleType} {t w : Term} {p : Pos} :
    ReducesAt (Term.abs x A t) p w ↔
      ∃ q t', p = false :: q ∧ ReducesAt t q t' ∧ w = Term.abs x A t' := by
  constructor
  · intro h
    generalize hEq : Term.abs x A t = s at h
    cases h with
    | root hr =>
      obtain ⟨u, v, heq⟩ := rootReduces_app_only hr
      exact (Term.abs_ne_app (hEq.trans heq)).elim
    | @abs y B u u' q hsub =>
      have hAB : A = B := by
        have h1 := congrArg (Term.trunc 1) hEq
        simp only [Term.trunc_succ_abs] at h1
        exact (LNBotTerm.abs.inj h1).1
      subst hAB
      let S : Finset Var := {x, y} ∪ t.fvFinset ∪ u.fvFinset
      let z := firstFresh S
      have hzS : z ∉ S := firstFresh_not_mem S
      simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Term.mem_fvFinset, not_or] at hzS
      have hzx : z ≠ x := hzS.1.1.1
      have hzy : z ≠ y := hzS.1.1.2
      have hzt : z ∉ t.fv := hzS.1.2
      have hzu : z ∉ u.fv := hzS.2
      have hzu' : z ∉ u'.fv := fun hm => hzu (hsub.fv_subset hm)
      have hbody : t.subst x (Term.var z) = u.subst y (Term.var z) := by
        have h1 : Term.abs z A (t.subst x (Term.var z)) =
            Term.abs z A (u.subst y (Term.var z)) := by
          rw [← Term.abs_alpha_rename (fun h => hzt h.1),
            ← Term.abs_alpha_rename (fun h => hzu h.1)]
          exact hEq
        exact ((Term.abs_eq_abs_same_iff z A A _ _).1 h1).2
      have hred_z : ReducesAt (t.subst x (Term.var z)) q (u'.subst y (Term.var z)) := by
        rw [hbody]; exact hsub.subst y (Term.var z)
      have hred_x : ReducesAt ((t.subst x (Term.var z)).subst z (Term.var x)) q
          ((u'.subst y (Term.var z)).subst z (Term.var x)) :=
        hred_z.subst z (Term.var x)
      have hrt : (t.subst x (Term.var z)).subst z (Term.var x) = t := by
        rw [Term.subst_eq_simulSubst, Term.subst_eq_simulSubst, Term.simulSubst_comp]
        conv_rhs => rw [← Term.simulSubst_var_id t]
        apply Term.simulSubst_eq_of_eqOn
        intro v hv
        by_cases hvx : v = x
        · subst hvx; simp
        · have hvz : v ≠ z := fun h => hzt (h ▸ hv)
          simp [hvx, hvz]
      rw [hrt] at hred_x
      refine ⟨q, (u'.subst y (Term.var z)).subst z (Term.var x), rfl, hred_x, ?_⟩
      have hnot_x : x ∉ (u'.subst y (Term.var z)).fv \ {z} →
          Term.abs y A u' = Term.abs x A ((u'.subst y (Term.var z)).subst z (Term.var x)) := by
        intro hx'
        rw [Term.abs_alpha_rename (y := y) (z := z) (fun h => hzu' h.1)]
        exact Term.abs_alpha_rename (y := z) (z := x) hx'
      by_cases hx_in : x ∈ (u'.subst y (Term.var z)).fv \ {z}
      · exfalso
        have hsub' := Term.fv_subst_subset u' y (Term.var z) hx_in.1
        rcases hsub' with ⟨hxu', hxy⟩ | hxz
        · have hxu : x ∈ u.fv := hsub.fv_subset hxu'
          have hx_abs : x ∈ (Term.abs y A u).fv := by
            rw [Term.fv_abs]; exact ⟨hxu, hxy⟩
          rw [← hEq, Term.fv_abs] at hx_abs
          exact hx_abs.2 rfl
        · simp only [Term.fv_var, Set.mem_singleton_iff] at hxz
          exact hzx hxz.symm
      · exact hnot_x hx_in
    | appL _ => exact (Term.abs_ne_app hEq).elim
    | appR _ => exact (Term.abs_ne_app hEq).elim
    | succ _ => exact (Term.abs_ne_succ hEq).elim
    | condL _ => exact (Term.abs_ne_cond hEq).elim
    | condR _ => exact (Term.abs_ne_cond hEq).elim
  · rintro ⟨q, t', rfl, hsub, rfl⟩
    exact .abs x A hsub

/-- Inversion of `ReducesAt` on `Term.succ t`. -/
theorem reducesAt_succ_iff {t w : Term} {p : Pos} :
    ReducesAt (Term.succ t) p w ↔
      ∃ q t', p = false :: q ∧ ReducesAt t q t' ∧ w = Term.succ t' := by
  constructor
  · intro h
    generalize hEq : Term.succ t = s at h
    cases h with
    | root hr =>
      obtain ⟨u, v, heq⟩ := rootReduces_app_only hr
      exact (Term.app_ne_succ (heq.symm.trans hEq.symm)).elim
    | abs _ _ _ => exact (Term.abs_ne_succ hEq.symm).elim
    | appL _ => exact (Term.app_ne_succ hEq.symm).elim
    | appR _ => exact (Term.app_ne_succ hEq.symm).elim
    | @succ u u' q hsub =>
      have htu : t = u := Term.succ_injective hEq
      subst htu
      exact ⟨q, u', rfl, hsub, rfl⟩
    | condL _ => exact (Term.succ_ne_cond hEq).elim
    | condR _ => exact (Term.succ_ne_cond hEq).elim
  · rintro ⟨q, t', rfl, hsub, rfl⟩
    exact .succ hsub

/-- Inversion of `ReducesAt` on `Term.cond t s`. -/
theorem reducesAt_cond_iff {t s w : Term} {p : Pos} :
    ReducesAt (Term.cond t s) p w ↔
      (∃ q t', p = false :: q ∧ ReducesAt t q t' ∧ w = Term.cond t' s) ∨
      (∃ q s', p = true :: q ∧ ReducesAt s q s' ∧ w = Term.cond t s') := by
  constructor
  · intro h
    generalize hEq : Term.cond t s = r at h
    cases h with
    | root hr =>
      obtain ⟨u, v, heq⟩ := rootReduces_app_only hr
      exact (Term.app_ne_cond (heq.symm.trans hEq.symm)).elim
    | abs _ _ _ => exact (Term.abs_ne_cond hEq.symm).elim
    | appL _ => exact (Term.app_ne_cond hEq.symm).elim
    | appR _ => exact (Term.app_ne_cond hEq.symm).elim
    | succ _ => exact (Term.succ_ne_cond hEq.symm).elim
    | @condL u u' v q hsub =>
      rcases Term.cond_injective hEq with ⟨rfl, rfl⟩
      exact Or.inl ⟨q, u', rfl, hsub, rfl⟩
    | @condR u v v' q hsub =>
      rcases Term.cond_injective hEq with ⟨rfl, rfl⟩
      exact Or.inr ⟨q, v', rfl, hsub, rfl⟩
  · rintro (⟨q, t', rfl, hsub, rfl⟩ | ⟨q, s', rfl, hsub, rfl⟩)
    · exact .condL hsub
    · exact .condR hsub

/-- Inversion of `ReducesAt` on `Term.app t s`. -/
theorem reducesAt_app_iff {t s w : Term} {p : Pos} :
    ReducesAt (Term.app t s) p w ↔
      (p = [] ∧ RootReduces (Term.app t s) w) ∨
      (∃ q t', p = false :: q ∧ ReducesAt t q t' ∧ w = Term.app t' s) ∨
      (∃ q s', p = true :: q ∧ ReducesAt s q s' ∧ w = Term.app t s') := by
  constructor
  · intro h
    generalize hEq : Term.app t s = r at h
    cases h with
    | root hr => exact Or.inl ⟨rfl, hEq ▸ hr⟩
    | abs _ _ _ => exact (Term.abs_ne_app hEq.symm).elim
    | @appL u u' v q hsub =>
      rcases Term.app_injective hEq with ⟨rfl, rfl⟩
      exact Or.inr (Or.inl ⟨q, u', rfl, hsub, rfl⟩)
    | @appR u v v' q hsub =>
      rcases Term.app_injective hEq with ⟨rfl, rfl⟩
      exact Or.inr (Or.inr ⟨q, v', rfl, hsub, rfl⟩)
    | succ _ => exact (Term.app_ne_succ hEq).elim
    | condL _ => exact (Term.app_ne_cond hEq).elim
    | condR _ => exact (Term.app_ne_cond hEq).elim
  · rintro (⟨rfl, hr⟩ | ⟨q, t', rfl, hsub, rfl⟩ | ⟨q, s', rfl, hsub, rfl⟩)
    · exact .root hr
    · exact .appL hsub
    · exact .appR hsub

/-- Every numeral `succ^n(0)` is in normal form. -/
theorem numeral_isNormalForm (n : ℕ) : IsNormalForm (Term.numeral n) := by
  induction n with
  | zero =>
    rintro ⟨w, p, hp⟩
    rw [Term.numeral_zero] at hp
    exact not_reducesAt_zero p w hp
  | succ n ih =>
    rintro ⟨w, p, hp⟩
    rw [Term.numeral_succ, reducesAt_succ_iff] at hp
    obtain ⟨q, t', _, hsub, _⟩ := hp
    exact ih ⟨t', q, hsub⟩

/-- A `Term` is a redex at the root iff its depth-2 truncation has a redex head, so agreement on
`trunc (p.length + 2)` transfers redex existence and `cond`-depth. -/
theorem ReducesAt.exists_of_trunc_eq {t t' u : Term} {p : Pos}
    (h : ReducesAt t p t')
    (htrunc : t.trunc (p.length + 2) = u.trunc (p.length + 2)) :
    ∃ u', ReducesAt u p u' ∧ u.condDepth p = t.condDepth p := by
  have hcd : u.condDepth p = t.condDepth p := by
    apply Term.condDepth_eq_of_trunc_eq
    have h1 := Term.trunc_eq_of_trunc_succ_eq htrunc
    have h2 := Term.trunc_eq_of_trunc_succ_eq h1
    exact h2.symm
  suffices hred : ∃ u', ReducesAt u p u' by
    obtain ⟨u', hu'⟩ := hred; exact ⟨u', hu', hcd⟩
  clear hcd
  induction p generalizing t t' u with
  | nil =>
    have hr := reducesAt_nil_iff.1 h
    simp only [List.length_nil, Nat.zero_add] at htrunc
    rcases Term.cases_term u with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨u₁, u₂, rfl⟩ | rfl |
        ⟨_, rfl⟩ | ⟨_, _, rfl⟩
    · exfalso; obtain ⟨a, b, heq⟩ := rootReduces_app_only hr
      subst heq; simp at htrunc
    · exfalso; obtain ⟨a, b, heq⟩ := rootReduces_app_only hr
      subst heq; simp at htrunc
    · rcases hr with ⟨x, A, body, a⟩ | hcond
      · simp only [Term.trunc_succ_app, Term.trunc_succ_abs] at htrunc
        rcases LNBotTerm.app.inj htrunc with ⟨hL, _⟩
        rcases Term.cases_term u₁ with ⟨_, rfl⟩ | ⟨y, B, b, rfl⟩ | ⟨_, _, rfl⟩ | rfl |
            ⟨_, rfl⟩ | ⟨_, _, rfl⟩
        · simp at hL
        · exact ⟨b.subst y u₂, .root (Or.inl (BetaReduces.beta y B b u₂))⟩
        · simp at hL
        · simp at hL
        · simp at hL
        · simp at hL
      · cases hcond with
        | zero v f =>
          simp only [Term.trunc_succ_app, Term.trunc_succ_cond, Term.trunc_succ_zero] at htrunc
          rcases LNBotTerm.app.inj htrunc with ⟨hL, hR⟩
          rcases Term.cases_term u₁ with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | rfl |
              ⟨_, rfl⟩ | ⟨v', f', rfl⟩
          · simp at hL
          · simp at hL
          · simp at hL
          · simp at hL
          · simp at hL
          · rcases Term.cases_term u₂ with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | rfl |
                ⟨_, rfl⟩ | ⟨_, _, rfl⟩
            · simp at hR
            · simp at hR
            · simp at hR
            · exact ⟨v', .root (Or.inr (CondReduces.zero v' f'))⟩
            · simp at hR
            · simp at hR
        | succ v f a =>
          simp only [Term.trunc_succ_app, Term.trunc_succ_cond, Term.trunc_succ_succ] at htrunc
          rcases LNBotTerm.app.inj htrunc with ⟨hL, hR⟩
          rcases Term.cases_term u₁ with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | rfl |
              ⟨_, rfl⟩ | ⟨v', f', rfl⟩
          · simp at hL
          · simp at hL
          · simp at hL
          · simp at hL
          · simp at hL
          · rcases Term.cases_term u₂ with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | rfl |
                ⟨a', rfl⟩ | ⟨_, _, rfl⟩
            · simp at hR
            · simp at hR
            · simp at hR
            · simp at hR
            · exact ⟨Term.app f' a', .root (Or.inr (CondReduces.succ v' f' a'))⟩
            · simp at hR
    · exfalso; obtain ⟨a, b, heq⟩ := rootReduces_app_only hr
      subst heq; simp at htrunc
    · exfalso; obtain ⟨a, b, heq⟩ := rootReduces_app_only hr
      subst heq; simp at htrunc
    · exfalso; obtain ⟨a, b, heq⟩ := rootReduces_app_only hr
      subst heq; simp at htrunc
  | cons dir q ih =>
    simp only [List.length_cons, Nat.succ_add] at htrunc
    cases h with
    | @abs x A t₁ t₂ _ hsub =>
      rcases Term.cases_term u with
          ⟨_, rfl⟩ | ⟨y, B, b, rfl⟩ | ⟨_, _, rfl⟩ | rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩
      · simp at htrunc
      · simp only [Term.trunc_succ_abs] at htrunc
        rcases LNBotTerm.abs.inj htrunc with ⟨rfl, hbody⟩
        have hopen :
            LNRowTerm.trunc (q.length + 2)
              (LNRowTerm.openRec 0 (LNRowTerm.fvar y) (LNRowTerm.closeRec 0 x t₁.ln)) =
            LNRowTerm.trunc (q.length + 2)
              (LNRowTerm.openRec 0 (LNRowTerm.fvar y) (LNRowTerm.closeRec 0 y b.ln)) :=
          LNRowTerm.trunc_openRec_eq_of_trunc_eq hbody
        rw [LNRowTerm.openRec_closeRec t₁.lc, LNRowTerm.openRec_closeRec b.lc,
          Function.update_eq_self, LNRowTerm.substEnv_fvar_id] at hopen
        have ht₁y : (t₁.subst x (Term.var y)).ln =
            LNRowTerm.substEnv (Function.update LNRowTerm.fvar x (LNRowTerm.fvar y)) t₁.ln := by
          rw [Term.subst_eq_simulSubst, Term.ln_simulSubst]
          congr 1; funext w; by_cases hw : w = x <;> simp [hw]
        rw [← ht₁y, ← Term.trunc_eq_ln_trunc, ← Term.trunc_eq_ln_trunc] at hopen
        obtain ⟨b', hb'⟩ := ih (hsub.subst x (Term.var y)) hopen
        exact ⟨Term.abs y A b', .abs y A hb'⟩
      · simp at htrunc
      · simp at htrunc
      · simp at htrunc
      · simp at htrunc
    | appL hsub =>
      rcases Term.cases_term u with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨u₁, u₂, rfl⟩ | rfl |
          ⟨_, rfl⟩ | ⟨_, _, rfl⟩
      · simp at htrunc
      · simp at htrunc
      · simp only [Term.trunc_succ_app] at htrunc
        obtain ⟨u₁', hu₁'⟩ := ih hsub (LNBotTerm.app.inj htrunc).1
        exact ⟨Term.app u₁' u₂, .appL hu₁'⟩
      · simp at htrunc
      · simp at htrunc
      · simp at htrunc
    | appR hsub =>
      rcases Term.cases_term u with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨u₁, u₂, rfl⟩ | rfl |
          ⟨_, rfl⟩ | ⟨_, _, rfl⟩
      · simp at htrunc
      · simp at htrunc
      · simp only [Term.trunc_succ_app] at htrunc
        obtain ⟨u₂', hu₂'⟩ := ih hsub (LNBotTerm.app.inj htrunc).2
        exact ⟨Term.app u₁ u₂', .appR hu₂'⟩
      · simp at htrunc
      · simp at htrunc
      · simp at htrunc
    | succ hsub =>
      rcases Term.cases_term u with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | rfl |
          ⟨u₁, rfl⟩ | ⟨_, _, rfl⟩
      · simp at htrunc
      · simp at htrunc
      · simp at htrunc
      · simp at htrunc
      · simp only [Term.trunc_succ_succ] at htrunc
        obtain ⟨u₁', hu₁'⟩ := ih hsub (LNBotTerm.succ.inj htrunc)
        exact ⟨Term.succ u₁', .succ hu₁'⟩
      · simp at htrunc
    | condL hsub =>
      rcases Term.cases_term u with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | rfl |
          ⟨_, rfl⟩ | ⟨u₁, u₂, rfl⟩
      · simp at htrunc
      · simp at htrunc
      · simp at htrunc
      · simp at htrunc
      · simp at htrunc
      · simp only [Term.trunc_succ_cond] at htrunc
        obtain ⟨u₁', hu₁'⟩ := ih hsub (LNBotTerm.cond.inj htrunc).1
        exact ⟨Term.cond u₁' u₂, .condL hu₁'⟩
    | condR hsub =>
      rcases Term.cases_term u with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | rfl |
          ⟨_, rfl⟩ | ⟨u₁, u₂, rfl⟩
      · simp at htrunc
      · simp at htrunc
      · simp at htrunc
      · simp at htrunc
      · simp at htrunc
      · simp only [Term.trunc_succ_cond] at htrunc
        obtain ⟨u₂', hu₂'⟩ := ih hsub (LNBotTerm.cond.inj htrunc).2
        exact ⟨Term.cond u₁ u₂', .condR hu₂'⟩

end

end Papers.arxiv_2606_23573
