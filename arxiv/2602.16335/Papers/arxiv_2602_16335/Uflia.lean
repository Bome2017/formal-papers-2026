module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Ratschan, Anggha Nugraha, Mikoláš
   Janota, Marek Dančo, "Inductive Satisfiability Certification for Universal Quantifiers and
   Uninterpreted Function Symbols", arXiv:2602.16335, https://arxiv.org/abs/2602.16335. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Image

import Mathlib.Data.Finset.Union
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# UFLIA Fragment, Signs, ReqPivot Condition, and Interval Extension Formulas

This module formalizes Sections 3, 4, and 6 (Definitions 6–7) of Stefan Ratschan, Anggha Nugraha,
Mikoláš Janota, and Marek Dančo, *Inductive Satisfiability Certification for Universal Quantifiers
and Uninterpreted Function Symbols* (`arXiv:2602.16335`).

## Main definitions

- `Sign`, `Sign.mul`, `Sign.lt`, `Sign.le`, `Sign.ofCoeff`: signs `{+, -}` and signed integer
  comparisons `≶^s` and `⋚^s` (`main.tex:382-383`).
- `IntInterval`, `IntInterval.bound`: integer intervals `B = [b_min, b_max]` and endpoint selector
  `bd(B, s)` (`main.tex:383`).
- `LinTerm`, `UfliaTerm`, `UfliaQF`, `UfliaProblem`: syntax and semantics of quantifier-free UFLIA
  formulas with maximal uninterpreted arity 1 and uniform nonzero `x`-coefficients
  (`main.tex:282-295`, `549`).
- `UfliaProblem.phiExt`, `UfliaProblem.phiProp`, `UfliaProblem.clashCond`, `UfliaProblem.psi`:
  extremal, propagability, clash, and interval extension conditions
  (`def:reqpivot-param`, `def:interval-extension-formulas-param`, `main.tex:559-581`, `640-650`).
- `UfliaProblem.phiPropPerTerm`, `UfliaProblem.psiPerTerm`,
  `UfliaProblem.SatisfiesReqPivotSeparate`: literal source variants used to witness the two
  repaired statement discrepancies documented in `README.md`.

## Main results

- `LinTerm.eval_eq`: exact affine decomposition `t(x) = c * x + t(0)`.
- `UfliaProblem.phiProp_iff_phiPropPerTerm_of_atMostOne`: equivalence of per-symbol and per-term
  propagability when each function symbol has at most one term in `S`.
-/

public section

namespace Papers.arxiv_2602_16335

universe uC uF

/-! ### Signs and integer intervals (Section 4, `main.tex:382-383`) -/

/-- Signs `{+, -}` (`main.tex:382`). -/
inductive Sign where
  /-- Positive sign `+`. -/
  | pos : Sign
  /-- Negative sign `-`. -/
  | neg : Sign
  deriving DecidableEq, Repr

/-- Multiplication of signs: `s * s' = +` iff `s = s'` (`main.tex:382`). -/
def Sign.mul : Sign → Sign → Sign
  | .pos, .pos => .pos
  | .neg, .neg => .pos
  | .pos, .neg => .neg
  | .neg, .pos => .neg

@[simp] theorem Sign.mul_pos (s : Sign) : s.mul .pos = s := by cases s <;> rfl
@[simp] theorem Sign.pos_mul (s : Sign) : Sign.pos.mul s = s := by cases s <;> rfl
theorem Sign.mul_neg_pos : Sign.pos.mul .neg = .neg := by simp only [Sign.mul]
@[simp] theorem Sign.mul_neg_neg : Sign.neg.mul .neg = .pos := by simp only [Sign.mul]

/-- Strict signed comparison `a ≶^s b`: `a < b` when `s = +`, `a > b` when `s = -`
(`main.tex:382-383`). -/
def Sign.lt : Sign → ℤ → ℤ → Prop
  | .pos, a, b => a < b
  | .neg, a, b => b < a

/-- Non-strict signed comparison `a ⋚^s b`: `a ≤ b` when `s = +`, `a ≥ b` when `s = -`
(`main.tex:34`, `1114`). -/
def Sign.le : Sign → ℤ → ℤ → Prop
  | .pos, a, b => a ≤ b
  | .neg, a, b => b ≤ a

/-- Sign `σ(c)` of an integer coefficient `c` (`+` if `c > 0`, `-` otherwise). -/
def Sign.ofCoeff (c : ℤ) : Sign :=
  if 0 < c then .pos else .neg

@[simp] theorem Sign.lt_pos (a b : ℤ) : Sign.pos.lt a b ↔ a < b := by simp only [Sign.lt]
@[simp] theorem Sign.lt_neg (a b : ℤ) : Sign.neg.lt a b ↔ b < a := by simp only [Sign.lt]
@[simp] theorem Sign.le_pos (a b : ℤ) : Sign.pos.le a b ↔ a ≤ b := by simp only [Sign.le]
@[simp] theorem Sign.le_neg (a b : ℤ) : Sign.neg.le a b ↔ b ≤ a := by simp only [Sign.le]

theorem Sign.ofCoeff_eq_pos_of_pos {c : ℤ} (hc : 0 < c) : Sign.ofCoeff c = .pos := by
  simp [Sign.ofCoeff, hc]

theorem Sign.ofCoeff_eq_neg_of_neg {c : ℤ} (hc : c < 0) : Sign.ofCoeff c = .neg := by
  have h : ¬ (0 < c) := by omega
  simp [Sign.ofCoeff, h]

theorem Sign.le_refl (s : Sign) (a : ℤ) : s.le a a := by
  cases s <;> simp

theorem Sign.le_of_lt {s : Sign} {a b : ℤ} (h : s.lt a b) : s.le a b := by
  cases s <;> simp only [Sign.lt, Sign.le] at h ⊢ <;> omega

theorem Sign.ne_of_lt {s : Sign} {a b : ℤ} (h : s.lt a b) : a ≠ b := by
  cases s <;> simp only [Sign.lt] at h <;> omega

theorem Sign.lt_trans {s : Sign} {a b c : ℤ} (h₁ : s.lt a b) (h₂ : s.lt b c) : s.lt a c := by
  cases s <;> simp only [Sign.lt] at h₁ h₂ ⊢ <;> omega

theorem Sign.lt_add_of_lt_of_le {s : Sign} {a₁ a₂ d₁ d₂ : ℤ} (ha : s.lt a₁ a₂) (hd : s.le d₁ d₂) :
    s.lt (a₁ + d₁) (a₂ + d₂) := by
  cases s <;> simp only [Sign.lt, Sign.le] at ha hd ⊢ <;> omega

theorem Sign.lt_mul_pos {c z₁ z₂ : ℤ} (hc : c ≠ 0) (hz : z₁ < z₂) :
    ((Sign.ofCoeff c).mul .pos).lt (c * z₁) (c * z₂) := by
  simp only [Sign.mul_pos, Sign.ofCoeff]
  split_ifs with hpos
  · simp only [Sign.lt_pos]
    nlinarith
  · simp only [Sign.lt_neg]
    have hneg : c < 0 := by omega
    nlinarith

theorem Sign.lt_mul_neg {c z₁ z₂ : ℤ} (hc : c ≠ 0) (hz : z₂ < z₁) :
    ((Sign.ofCoeff c).mul .neg).lt (c * z₁) (c * z₂) := by
  simp only [Sign.ofCoeff]
  split_ifs with hpos
  · simp only [Sign.mul_neg_pos, Sign.lt_neg]
    nlinarith
  · simp only [Sign.mul_neg_neg, Sign.lt_pos]
    have hneg : c < 0 := by omega
    nlinarith

/-- Closed integer interval `B = [bMin, bMax]` (`main.tex:383`, `642`). -/
@[ext]
structure IntInterval where
  /-- Lower endpoint `b_min`. -/
  bMin : ℤ
  /-- Upper endpoint `b_max`. -/
  bMax : ℤ

/-- Membership `z ∈ [bMin, bMax]`. -/
def IntInterval.mem (B : IntInterval) (z : ℤ) : Prop :=
  B.bMin ≤ z ∧ z ≤ B.bMax

theorem IntInterval.mem_iff (B : IntInterval) (z : ℤ) :
    B.mem z ↔ B.bMin ≤ z ∧ z ≤ B.bMax := Iff.rfl

/-- Nonemptiness of an integer interval (`bMin ≤ bMax`). -/
def IntInterval.IsNonempty (B : IntInterval) : Prop :=
  B.bMin ≤ B.bMax

theorem IntInterval.isNonempty_iff (B : IntInterval) :
    B.IsNonempty ↔ B.bMin ≤ B.bMax := Iff.rfl

/-- Endpoint selector `bd(B, s)` (`main.tex:383`): `bd(B, -) = bMin`, `bd(B, +) = bMax`. -/
def IntInterval.bound (B : IntInterval) : Sign → ℤ
  | .pos => B.bMax
  | .neg => B.bMin

@[simp] theorem IntInterval.bound_pos (B : IntInterval) : B.bound .pos = B.bMax := by
  simp only [IntInterval.bound]
@[simp] theorem IntInterval.bound_neg (B : IntInterval) : B.bound .neg = B.bMin := by
  simp only [IntInterval.bound]

/-- Symmetric interval `[-n, n]` used by Algorithm 1 at iteration `n`. -/
def IntInterval.symm (n : ℕ) : IntInterval where
  bMin := -(n : ℤ)
  bMax := (n : ℤ)

@[simp] theorem IntInterval.symm_bMin (n : ℕ) : (IntInterval.symm n).bMin = -(n : ℤ) := by
  simp only [IntInterval.symm]
@[simp] theorem IntInterval.symm_bMax (n : ℕ) : (IntInterval.symm n).bMax = (n : ℤ) := by
  simp only [IntInterval.symm]

theorem IntInterval.symm_nonempty (n : ℕ) : (IntInterval.symm n).IsNonempty := by
  simp only [IntInterval.IsNonempty, IntInterval.symm]
  omega

/-- Finite set of integers in `B = [bMin, bMax]`. -/
def IntInterval.toFinset (B : IntInterval) : Finset ℤ :=
  Finset.Icc B.bMin B.bMax

theorem IntInterval.mem_toFinset_iff (B : IntInterval) (z : ℤ) :
    z ∈ B.toFinset ↔ B.mem z := by
  simp [IntInterval.toFinset, IntInterval.mem]

/-! ### UFLIA syntax: linear argument terms, codomain terms, and quantifier-free formulas -/

/-- Linear integer arithmetic argument terms in a single quantified variable `x` and uninterpreted
integer constants `C`. By construction, these contain no uninterpreted function symbols of
non-zero arity (`main.tex:285`). -/
inductive LinTerm (C : Type uC) where
  /-- The single universally quantified integer variable `x`. -/
  | var : LinTerm C
  /-- Integer literal `k ∈ ℤ`. -/
  | lit (k : ℤ) : LinTerm C
  /-- Uninterpreted integer constant symbol `c ∈ C`. -/
  | const (c : C) : LinTerm C
  /-- Addition `t₁ + t₂`. -/
  | add (t₁ t₂ : LinTerm C) : LinTerm C
  /-- Negation `-t`. -/
  | neg (t : LinTerm C) : LinTerm C
  /-- Integer scalar multiplication `k * t`. -/
  | smul (k : ℤ) (t : LinTerm C) : LinTerm C
  deriving DecidableEq

/-- Evaluate a linear term under constant assignment `ρ : C → ℤ` and variable value `x : ℤ`. -/
def LinTerm.eval {C : Type uC} (ρ : C → ℤ) (x : ℤ) : LinTerm C → ℤ
  | .var => x
  | .lit k => k
  | .const c => ρ c
  | .add t₁ t₂ => t₁.eval ρ x + t₂.eval ρ x
  | .neg t => -(t.eval ρ x)
  | .smul k t => k * t.eval ρ x

@[simp] theorem LinTerm.eval_var {C : Type uC} (ρ : C → ℤ) (x : ℤ) :
    (LinTerm.var : LinTerm C).eval ρ x = x := by simp only [LinTerm.eval]
@[simp] theorem LinTerm.eval_lit {C : Type uC} (ρ : C → ℤ) (x k : ℤ) :
    (LinTerm.lit k : LinTerm C).eval ρ x = k := by simp only [LinTerm.eval]
@[simp] theorem LinTerm.eval_const {C : Type uC} (ρ : C → ℤ) (x : ℤ) (c : C) :
    (LinTerm.const c : LinTerm C).eval ρ x = ρ c := by simp only [LinTerm.eval]
@[simp] theorem LinTerm.eval_add {C : Type uC} (ρ : C → ℤ) (x : ℤ) (t₁ t₂ : LinTerm C) :
    (LinTerm.add t₁ t₂).eval ρ x = t₁.eval ρ x + t₂.eval ρ x := by simp only [LinTerm.eval]
@[simp] theorem LinTerm.eval_neg {C : Type uC} (ρ : C → ℤ) (x : ℤ) (t : LinTerm C) :
    (LinTerm.neg t).eval ρ x = -(t.eval ρ x) := by simp only [LinTerm.eval]
@[simp] theorem LinTerm.eval_smul {C : Type uC} (ρ : C → ℤ) (x k : ℤ) (t : LinTerm C) :
    (LinTerm.smul k t).eval ρ x = k * t.eval ρ x := by simp only [LinTerm.eval]

/-- Coefficient of the quantified variable `x` in a linear term. -/
def LinTerm.xCoeff {C : Type uC} : LinTerm C → ℤ
  | .var => 1
  | .lit _ => 0
  | .const _ => 0
  | .add t₁ t₂ => t₁.xCoeff + t₂.xCoeff
  | .neg t => -t.xCoeff
  | .smul k t => k * t.xCoeff

@[simp] theorem LinTerm.xCoeff_var {C : Type uC} : (LinTerm.var : LinTerm C).xCoeff = 1 := by
  simp only [LinTerm.xCoeff]
@[simp] theorem LinTerm.xCoeff_lit {C : Type uC} (k : ℤ) :
    (LinTerm.lit k : LinTerm C).xCoeff = 0 := by simp only [LinTerm.xCoeff]
@[simp] theorem LinTerm.xCoeff_const {C : Type uC} (c : C) :
    (LinTerm.const c : LinTerm C).xCoeff = 0 := by simp only [LinTerm.xCoeff]
@[simp] theorem LinTerm.xCoeff_add {C : Type uC} (t₁ t₂ : LinTerm C) :
    (LinTerm.add t₁ t₂).xCoeff = t₁.xCoeff + t₂.xCoeff := by simp only [LinTerm.xCoeff]
@[simp] theorem LinTerm.xCoeff_neg {C : Type uC} (t : LinTerm C) :
    (LinTerm.neg t).xCoeff = -t.xCoeff := by simp only [LinTerm.xCoeff]
@[simp] theorem LinTerm.xCoeff_smul {C : Type uC} (k : ℤ) (t : LinTerm C) :
    (LinTerm.smul k t).xCoeff = k * t.xCoeff := by simp only [LinTerm.xCoeff]

/-- Substitute an integer literal `z` for `x` in a linear term (`t[x ← ẑ]`). -/
def LinTerm.subst {C : Type uC} (z : ℤ) : LinTerm C → LinTerm C
  | .var => .lit z
  | .lit k => .lit k
  | .const c => .const c
  | .add t₁ t₂ => .add (t₁.subst z) (t₂.subst z)
  | .neg t => .neg (t.subst z)
  | .smul k t => .smul k (t.subst z)

@[simp]
theorem LinTerm.eval_subst {C : Type uC} (ρ : C → ℤ) (z y : ℤ) (t : LinTerm C) :
    (t.subst z).eval ρ y = t.eval ρ z := by
  induction t with
  | var => simp [LinTerm.subst]
  | lit k => simp [LinTerm.subst]
  | const c => simp [LinTerm.subst]
  | add t₁ t₂ ih₁ ih₂ => simp [LinTerm.subst, ih₁, ih₂]
  | neg t ih => simp [LinTerm.subst, ih]
  | smul k t ih => simp [LinTerm.subst, ih]

/-- Every linear term decomposes affinely as `t(x) = t.xCoeff * x + t(0)`. -/
theorem LinTerm.eval_eq {C : Type uC} (t : LinTerm C) (ρ : C → ℤ) (x : ℤ) :
    t.eval ρ x = t.xCoeff * x + t.eval ρ 0 := by
  induction t with
  | var => simp
  | lit k => simp
  | const c => simp
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [LinTerm.eval_add, LinTerm.xCoeff_add]
    linarith
  | neg t ih =>
    simp only [LinTerm.eval_neg, LinTerm.xCoeff_neg]
    linarith
  | smul k t ih =>
    simp only [LinTerm.eval_smul, LinTerm.xCoeff_smul]
    rw [ih]
    ring

/-- Predicate stating that a linear term contains no occurrence of the quantified variable `x`. -/
def LinTerm.IsGround {C : Type uC} : LinTerm C → Prop
  | .var => False
  | .lit _ => True
  | .const _ => True
  | .add t₁ t₂ => t₁.IsGround ∧ t₂.IsGround
  | .neg t => t.IsGround
  | .smul _ t => t.IsGround

@[simp] theorem LinTerm.isGround_var {C : Type uC} :
    (LinTerm.var : LinTerm C).IsGround ↔ False := by simp only [LinTerm.IsGround]
@[simp] theorem LinTerm.isGround_lit {C : Type uC} (k : ℤ) :
    (LinTerm.lit k : LinTerm C).IsGround ↔ True := by simp only [LinTerm.IsGround]
@[simp] theorem LinTerm.isGround_const {C : Type uC} (c : C) :
    (LinTerm.const c : LinTerm C).IsGround ↔ True := by simp only [LinTerm.IsGround]
@[simp] theorem LinTerm.isGround_add {C : Type uC} (t₁ t₂ : LinTerm C) :
    (LinTerm.add t₁ t₂).IsGround ↔ t₁.IsGround ∧ t₂.IsGround := by simp only [LinTerm.IsGround]
@[simp] theorem LinTerm.isGround_neg {C : Type uC} (t : LinTerm C) :
    (LinTerm.neg t).IsGround ↔ t.IsGround := by simp only [LinTerm.IsGround]
@[simp] theorem LinTerm.isGround_smul {C : Type uC} (k : ℤ) (t : LinTerm C) :
    (LinTerm.smul k t).IsGround ↔ t.IsGround := by simp only [LinTerm.IsGround]

theorem LinTerm.eval_of_isGround {C : Type uC} {t : LinTerm C} (hg : t.IsGround)
    (ρ : C → ℤ) (x y : ℤ) : t.eval ρ x = t.eval ρ y := by
  induction t with
  | var => cases hg
  | lit k => rfl
  | const c => rfl
  | add t₁ t₂ ih₁ ih₂ => simp only [LinTerm.eval_add, ih₁ hg.1, ih₂ hg.2]
  | neg t ih => simp only [LinTerm.eval_neg, ih hg]
  | smul k t ih => simp only [LinTerm.eval_smul, ih hg]

theorem LinTerm.isGround_subst {C : Type uC} (z : ℤ) (t : LinTerm C) :
    (t.subst z).IsGround := by
  induction t with
  | var => trivial
  | lit _ => trivial
  | const _ => trivial
  | add _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | neg _ ih => exact ih
  | smul _ _ ih => exact ih

/-- Finite set of uninterpreted constant symbols occurring in a linear term. -/
def LinTerm.consts {C : Type uC} [DecidableEq C] : LinTerm C → Finset C
  | .var => ∅
  | .lit _ => ∅
  | .const c => {c}
  | .add t₁ t₂ => t₁.consts ∪ t₂.consts
  | .neg t => t.consts
  | .smul _ t => t.consts

@[simp] theorem LinTerm.consts_var {C : Type uC} [DecidableEq C] :
    (LinTerm.var : LinTerm C).consts = ∅ := by simp only [LinTerm.consts]
@[simp] theorem LinTerm.consts_lit {C : Type uC} [DecidableEq C] (k : ℤ) :
    (LinTerm.lit k : LinTerm C).consts = ∅ := by simp only [LinTerm.consts]
@[simp] theorem LinTerm.consts_const {C : Type uC} [DecidableEq C] (c : C) :
    (LinTerm.const c : LinTerm C).consts = {c} := by simp only [LinTerm.consts]
@[simp] theorem LinTerm.consts_add {C : Type uC} [DecidableEq C] (t₁ t₂ : LinTerm C) :
    (LinTerm.add t₁ t₂).consts = t₁.consts ∪ t₂.consts := by simp only [LinTerm.consts]
@[simp] theorem LinTerm.consts_neg {C : Type uC} [DecidableEq C] (t : LinTerm C) :
    (LinTerm.neg t).consts = t.consts := by simp only [LinTerm.consts]
@[simp] theorem LinTerm.consts_smul {C : Type uC} [DecidableEq C] (k : ℤ) (t : LinTerm C) :
    (LinTerm.smul k t).consts = t.consts := by simp only [LinTerm.consts]

theorem LinTerm.eval_congr {C : Type uC} [DecidableEq C] {t : LinTerm C} {ρ₁ ρ₂ : C → ℤ}
    (h : ∀ c ∈ t.consts, ρ₁ c = ρ₂ c) (x : ℤ) : t.eval ρ₁ x = t.eval ρ₂ x := by
  induction t with
  | var => rfl
  | lit _ => rfl
  | const c => exact h c (by simp)
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [LinTerm.eval_add]
    rw [ih₁ (fun c hc ↦ h c (by simp [hc])), ih₂ (fun c hc ↦ h c (by simp [hc]))]
  | neg t ih => simp only [LinTerm.eval_neg, ih h]
  | smul k t ih => simp only [LinTerm.eval_smul, ih h]

/-- UFLIA terms with unary uninterpreted function symbols `F` applied only to linear terms
`LinTerm C` (forbidding nested unary uninterpreted function symbols, `main.tex:285`, `291`). -/
inductive UfliaTerm (C : Type uC) (F : Type uF) where
  /-- Pure linear arithmetic term. -/
  | lin (t : LinTerm C) : UfliaTerm C F
  /-- Application `f(t)` of a unary uninterpreted function symbol to a linear term. -/
  | app (f : F) (t : LinTerm C) : UfliaTerm C F
  /-- Addition `e₁ + e₂`. -/
  | add (e₁ e₂ : UfliaTerm C F) : UfliaTerm C F
  /-- Negation `-e`. -/
  | neg (e : UfliaTerm C F) : UfliaTerm C F
  /-- Integer scalar multiplication `k * e`. -/
  | smul (k : ℤ) (e : UfliaTerm C F) : UfliaTerm C F
  deriving DecidableEq

/-- Evaluate a UFLIA term under `(ρ, fVal)` at variable value `x`. -/
def UfliaTerm.eval {C : Type uC} {F : Type uF} (ρ : C → ℤ) (fVal : F → ℤ → ℤ) (x : ℤ) :
    UfliaTerm C F → ℤ
  | .lin t => t.eval ρ x
  | .app f t => fVal f (t.eval ρ x)
  | .add e₁ e₂ => e₁.eval ρ fVal x + e₂.eval ρ fVal x
  | .neg e => -(e.eval ρ fVal x)
  | .smul k e => k * e.eval ρ fVal x

@[simp] theorem UfliaTerm.eval_lin {C : Type uC} {F : Type uF} (ρ : C → ℤ) (fVal : F → ℤ → ℤ)
    (x : ℤ) (t : LinTerm C) : (UfliaTerm.lin (F := F) t).eval ρ fVal x = t.eval ρ x := by
  simp only [UfliaTerm.eval]
@[simp] theorem UfliaTerm.eval_app {C : Type uC} {F : Type uF} (ρ : C → ℤ) (fVal : F → ℤ → ℤ)
    (x : ℤ) (f : F) (t : LinTerm C) :
    (UfliaTerm.app f t).eval ρ fVal x = fVal f (t.eval ρ x) := by
  simp only [UfliaTerm.eval]
@[simp] theorem UfliaTerm.eval_add {C : Type uC} {F : Type uF} (ρ : C → ℤ) (fVal : F → ℤ → ℤ)
    (x : ℤ) (e₁ e₂ : UfliaTerm C F) :
    (UfliaTerm.add e₁ e₂).eval ρ fVal x = e₁.eval ρ fVal x + e₂.eval ρ fVal x := by
  simp only [UfliaTerm.eval]
@[simp] theorem UfliaTerm.eval_neg {C : Type uC} {F : Type uF} (ρ : C → ℤ) (fVal : F → ℤ → ℤ)
    (x : ℤ) (e : UfliaTerm C F) :
    (UfliaTerm.neg e).eval ρ fVal x = -(e.eval ρ fVal x) := by
  simp only [UfliaTerm.eval]
@[simp] theorem UfliaTerm.eval_smul {C : Type uC} {F : Type uF} (ρ : C → ℤ) (fVal : F → ℤ → ℤ)
    (x k : ℤ) (e : UfliaTerm C F) :
    (UfliaTerm.smul k e).eval ρ fVal x = k * e.eval ρ fVal x := by
  simp only [UfliaTerm.eval]

/-- Predicate stating that a UFLIA term contains no occurrence of `x`. -/
def UfliaTerm.IsGround {C : Type uC} {F : Type uF} : UfliaTerm C F → Prop
  | .lin t => t.IsGround
  | .app _ t => t.IsGround
  | .add e₁ e₂ => e₁.IsGround ∧ e₂.IsGround
  | .neg e => e.IsGround
  | .smul _ e => e.IsGround

@[simp] theorem UfliaTerm.isGround_lin {C : Type uC} {F : Type uF} (t : LinTerm C) :
    (UfliaTerm.lin (F := F) t).IsGround ↔ t.IsGround := by simp only [UfliaTerm.IsGround]
@[simp] theorem UfliaTerm.isGround_app {C : Type uC} {F : Type uF} (f : F) (t : LinTerm C) :
    (UfliaTerm.app f t).IsGround ↔ t.IsGround := by simp only [UfliaTerm.IsGround]
@[simp] theorem UfliaTerm.isGround_add {C : Type uC} {F : Type uF} (e₁ e₂ : UfliaTerm C F) :
    (UfliaTerm.add e₁ e₂).IsGround ↔ e₁.IsGround ∧ e₂.IsGround := by simp only [UfliaTerm.IsGround]
@[simp] theorem UfliaTerm.isGround_neg {C : Type uC} {F : Type uF} (e : UfliaTerm C F) :
    (UfliaTerm.neg e).IsGround ↔ e.IsGround := by simp only [UfliaTerm.IsGround]
@[simp] theorem UfliaTerm.isGround_smul {C : Type uC} {F : Type uF} (k : ℤ) (e : UfliaTerm C F) :
    (UfliaTerm.smul k e).IsGround ↔ e.IsGround := by simp only [UfliaTerm.IsGround]

/-- Finite set of all `f(t)` occurrences `(f, t)` in a UFLIA term. -/
def UfliaTerm.ufApps {C : Type uC} {F : Type uF} [DecidableEq C] [DecidableEq F] :
    UfliaTerm C F → Finset (F × LinTerm C)
  | .lin _ => ∅
  | .app f t => {(f, t)}
  | .add e₁ e₂ => e₁.ufApps ∪ e₂.ufApps
  | .neg e => e.ufApps
  | .smul _ e => e.ufApps

@[simp] theorem UfliaTerm.ufApps_lin {C : Type uC} {F : Type uF} [DecidableEq C] [DecidableEq F]
    (t : LinTerm C) : (UfliaTerm.lin (F := F) t).ufApps = ∅ := by simp only [UfliaTerm.ufApps]
@[simp] theorem UfliaTerm.ufApps_app {C : Type uC} {F : Type uF} [DecidableEq C] [DecidableEq F]
    (f : F) (t : LinTerm C) : (UfliaTerm.app f t).ufApps = {(f, t)} := by
  simp only [UfliaTerm.ufApps]
@[simp] theorem UfliaTerm.ufApps_add {C : Type uC} {F : Type uF} [DecidableEq C] [DecidableEq F]
    (e₁ e₂ : UfliaTerm C F) : (UfliaTerm.add e₁ e₂).ufApps = e₁.ufApps ∪ e₂.ufApps := by
  simp only [UfliaTerm.ufApps]
@[simp] theorem UfliaTerm.ufApps_neg {C : Type uC} {F : Type uF} [DecidableEq C] [DecidableEq F]
    (e : UfliaTerm C F) : (UfliaTerm.neg e).ufApps = e.ufApps := by simp only [UfliaTerm.ufApps]
@[simp] theorem UfliaTerm.ufApps_smul {C : Type uC} {F : Type uF} [DecidableEq C] [DecidableEq F]
    (k : ℤ) (e : UfliaTerm C F) : (UfliaTerm.smul k e).ufApps = e.ufApps := by
  simp only [UfliaTerm.ufApps]

/-- Finite set of all uninterpreted constants occurring in a UFLIA term. -/
def UfliaTerm.consts {C : Type uC} {F : Type uF} [DecidableEq C] : UfliaTerm C F → Finset C
  | .lin t => t.consts
  | .app _ t => t.consts
  | .add e₁ e₂ => e₁.consts ∪ e₂.consts
  | .neg e => e.consts
  | .smul _ e => e.consts

@[simp] theorem UfliaTerm.consts_lin {C : Type uC} {F : Type uF} [DecidableEq C] (t : LinTerm C) :
    (UfliaTerm.lin (F := F) t).consts = t.consts := by simp only [UfliaTerm.consts]
@[simp] theorem UfliaTerm.consts_app {C : Type uC} {F : Type uF} [DecidableEq C] (f : F)
    (t : LinTerm C) : (UfliaTerm.app f t).consts = t.consts := by simp only [UfliaTerm.consts]
@[simp] theorem UfliaTerm.consts_add {C : Type uC} {F : Type uF} [DecidableEq C]
    (e₁ e₂ : UfliaTerm C F) : (UfliaTerm.add e₁ e₂).consts = e₁.consts ∪ e₂.consts := by
  simp only [UfliaTerm.consts]
@[simp] theorem UfliaTerm.consts_neg {C : Type uC} {F : Type uF} [DecidableEq C]
    (e : UfliaTerm C F) : (UfliaTerm.neg e).consts = e.consts := by simp only [UfliaTerm.consts]
@[simp] theorem UfliaTerm.consts_smul {C : Type uC} {F : Type uF} [DecidableEq C] (k : ℤ)
    (e : UfliaTerm C F) : (UfliaTerm.smul k e).consts = e.consts := by simp only [UfliaTerm.consts]

theorem UfliaTerm.consts_subset_of_mem_ufApps {C : Type uC} {F : Type uF} [DecidableEq C]
    [DecidableEq F] {e : UfliaTerm C F} {f : F} {t : LinTerm C} (h : (f, t) ∈ e.ufApps) :
    t.consts ⊆ e.consts := by
  induction e with
  | lin _ => simp at h
  | app f' t' =>
    simp only [UfliaTerm.ufApps_app, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [UfliaTerm.ufApps_add, Finset.mem_union] at h
    rcases h with h₁ | h₂
    · exact (ih₁ h₁).trans (by simp)
    · exact (ih₂ h₂).trans (by simp)
  | neg e ih => exact ih h
  | smul _ e ih => exact ih h

/-- Evaluate a UFLIA term after simultaneously replacing each `f(t) ∈ S` by a per-symbol variable
`v f` (`main.tex:557`) and each `f(t) ∉ S` by `u (f, t)`. -/
def UfliaTerm.evalReplaced {C : Type uC} {F : Type uF} [DecidableEq C] [DecidableEq F]
    (S : Finset (F × LinTerm C)) (ρ : C → ℤ) (u : F × LinTerm C → ℤ) (v : F → ℤ) (x : ℤ) :
    UfliaTerm C F → ℤ
  | .lin t => t.eval ρ x
  | .app f t => if (f, t) ∈ S then v f else u (f, t)
  | .add e₁ e₂ => e₁.evalReplaced S ρ u v x + e₂.evalReplaced S ρ u v x
  | .neg e => -(e.evalReplaced S ρ u v x)
  | .smul k e => k * e.evalReplaced S ρ u v x

@[simp] theorem UfliaTerm.evalReplaced_lin {C : Type uC} {F : Type uF} [DecidableEq C]
    [DecidableEq F] (S : Finset (F × LinTerm C)) (ρ : C → ℤ) (u : F × LinTerm C → ℤ) (v : F → ℤ)
    (x : ℤ) (t : LinTerm C) :
    (UfliaTerm.lin (F := F) t).evalReplaced S ρ u v x = t.eval ρ x := by
  simp only [UfliaTerm.evalReplaced]
@[simp] theorem UfliaTerm.evalReplaced_app {C : Type uC} {F : Type uF} [DecidableEq C]
    [DecidableEq F] (S : Finset (F × LinTerm C)) (ρ : C → ℤ) (u : F × LinTerm C → ℤ) (v : F → ℤ)
    (x : ℤ) (f : F) (t : LinTerm C) :
    (UfliaTerm.app f t).evalReplaced S ρ u v x = if (f, t) ∈ S then v f else u (f, t) := by
  simp only [UfliaTerm.evalReplaced]
@[simp] theorem UfliaTerm.evalReplaced_add {C : Type uC} {F : Type uF} [DecidableEq C]
    [DecidableEq F] (S : Finset (F × LinTerm C)) (ρ : C → ℤ) (u : F × LinTerm C → ℤ) (v : F → ℤ)
    (x : ℤ) (e₁ e₂ : UfliaTerm C F) :
    (UfliaTerm.add e₁ e₂).evalReplaced S ρ u v x =
      e₁.evalReplaced S ρ u v x + e₂.evalReplaced S ρ u v x := by
  simp only [UfliaTerm.evalReplaced]
@[simp] theorem UfliaTerm.evalReplaced_neg {C : Type uC} {F : Type uF} [DecidableEq C]
    [DecidableEq F] (S : Finset (F × LinTerm C)) (ρ : C → ℤ) (u : F × LinTerm C → ℤ) (v : F → ℤ)
    (x : ℤ) (e : UfliaTerm C F) :
    (UfliaTerm.neg e).evalReplaced S ρ u v x = -(e.evalReplaced S ρ u v x) := by
  simp only [UfliaTerm.evalReplaced]
@[simp] theorem UfliaTerm.evalReplaced_smul {C : Type uC} {F : Type uF} [DecidableEq C]
    [DecidableEq F] (S : Finset (F × LinTerm C)) (ρ : C → ℤ) (u : F × LinTerm C → ℤ) (v : F → ℤ)
    (x k : ℤ) (e : UfliaTerm C F) :
    (UfliaTerm.smul k e).evalReplaced S ρ u v x = k * e.evalReplaced S ρ u v x := by
  simp only [UfliaTerm.evalReplaced]

/-- Evaluate a UFLIA term after simultaneously replacing each `f(t) ∈ S` by an independent
per-term variable `v (f, t)` (literal notation of `main.tex:573-577`, used to formalize the
statement discrepancy counterexample). -/
def UfliaTerm.evalReplacedPerTerm {C : Type uC} {F : Type uF} [DecidableEq C] [DecidableEq F]
    (S : Finset (F × LinTerm C)) (ρ : C → ℤ) (u v : F × LinTerm C → ℤ) (x : ℤ) :
    UfliaTerm C F → ℤ
  | .lin t => t.eval ρ x
  | .app f t => if (f, t) ∈ S then v (f, t) else u (f, t)
  | .add e₁ e₂ => e₁.evalReplacedPerTerm S ρ u v x + e₂.evalReplacedPerTerm S ρ u v x
  | .neg e => -(e.evalReplacedPerTerm S ρ u v x)
  | .smul k e => k * e.evalReplacedPerTerm S ρ u v x

@[simp] theorem UfliaTerm.evalReplacedPerTerm_lin {C : Type uC} {F : Type uF} [DecidableEq C]
    [DecidableEq F] (S : Finset (F × LinTerm C)) (ρ : C → ℤ) (u v : F × LinTerm C → ℤ) (x : ℤ)
    (t : LinTerm C) :
    (UfliaTerm.lin (F := F) t).evalReplacedPerTerm S ρ u v x = t.eval ρ x := by
  simp only [UfliaTerm.evalReplacedPerTerm]
@[simp] theorem UfliaTerm.evalReplacedPerTerm_app {C : Type uC} {F : Type uF} [DecidableEq C]
    [DecidableEq F] (S : Finset (F × LinTerm C)) (ρ : C → ℤ) (u v : F × LinTerm C → ℤ) (x : ℤ)
    (f : F) (t : LinTerm C) :
    (UfliaTerm.app f t).evalReplacedPerTerm S ρ u v x =
      if (f, t) ∈ S then v (f, t) else u (f, t) := by
  simp only [UfliaTerm.evalReplacedPerTerm]
@[simp] theorem UfliaTerm.evalReplacedPerTerm_add {C : Type uC} {F : Type uF} [DecidableEq C]
    [DecidableEq F] (S : Finset (F × LinTerm C)) (ρ : C → ℤ) (u v : F × LinTerm C → ℤ) (x : ℤ)
    (e₁ e₂ : UfliaTerm C F) :
    (UfliaTerm.add e₁ e₂).evalReplacedPerTerm S ρ u v x =
      e₁.evalReplacedPerTerm S ρ u v x + e₂.evalReplacedPerTerm S ρ u v x := by
  simp only [UfliaTerm.evalReplacedPerTerm]
@[simp] theorem UfliaTerm.evalReplacedPerTerm_neg {C : Type uC} {F : Type uF} [DecidableEq C]
    [DecidableEq F] (S : Finset (F × LinTerm C)) (ρ : C → ℤ) (u v : F × LinTerm C → ℤ) (x : ℤ)
    (e : UfliaTerm C F) :
    (UfliaTerm.neg e).evalReplacedPerTerm S ρ u v x = -(e.evalReplacedPerTerm S ρ u v x) := by
  simp only [UfliaTerm.evalReplacedPerTerm]
@[simp] theorem UfliaTerm.evalReplacedPerTerm_smul {C : Type uC} {F : Type uF} [DecidableEq C]
    [DecidableEq F] (S : Finset (F × LinTerm C)) (ρ : C → ℤ) (u v : F × LinTerm C → ℤ) (x k : ℤ)
    (e : UfliaTerm C F) :
    (UfliaTerm.smul k e).evalReplacedPerTerm S ρ u v x = k * e.evalReplacedPerTerm S ρ u v x := by
  simp only [UfliaTerm.evalReplacedPerTerm]

/-- Quantifier-free UFLIA formulas in a single quantified variable `x`. -/
inductive UfliaQF (C : Type uC) (F : Type uF) where
  /-- Logical falsehood `⊥`. -/
  | falsum : UfliaQF C F
  /-- Logical truth `⊤`. -/
  | verum : UfliaQF C F
  /-- Equality `e₁ = e₂`. -/
  | eq (e₁ e₂ : UfliaTerm C F) : UfliaQF C F
  /-- Strict inequality `e₁ < e₂`. -/
  | lt (e₁ e₂ : UfliaTerm C F) : UfliaQF C F
  /-- Non-strict inequality `e₁ ≤ e₂`. -/
  | le (e₁ e₂ : UfliaTerm C F) : UfliaQF C F
  /-- Divisibility constraint `k ∣ e`. -/
  | dvd (k : ℤ) (e : UfliaTerm C F) : UfliaQF C F
  /-- Negation `¬ φ`. -/
  | not (φ : UfliaQF C F) : UfliaQF C F
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : UfliaQF C F) : UfliaQF C F
  /-- Disjunction `φ ∨ ψ`. -/
  | or (φ ψ : UfliaQF C F) : UfliaQF C F
  /-- Implication `φ → ψ`. -/
  | imp (φ ψ : UfliaQF C F) : UfliaQF C F

/-- Evaluate a quantifier-free UFLIA formula under `(ρ, fVal)` at variable value `x`. -/
def UfliaQF.eval {C : Type uC} {F : Type uF} (ρ : C → ℤ) (fVal : F → ℤ → ℤ) (x : ℤ) :
    UfliaQF C F → Prop
  | .falsum => False
  | .verum => True
  | .eq e₁ e₂ => e₁.eval ρ fVal x = e₂.eval ρ fVal x
  | .lt e₁ e₂ => e₁.eval ρ fVal x < e₂.eval ρ fVal x
  | .le e₁ e₂ => e₁.eval ρ fVal x ≤ e₂.eval ρ fVal x
  | .dvd k e => k ∣ e.eval ρ fVal x
  | .not φ => ¬ φ.eval ρ fVal x
  | .and φ ψ => φ.eval ρ fVal x ∧ ψ.eval ρ fVal x
  | .or φ ψ => φ.eval ρ fVal x ∨ ψ.eval ρ fVal x
  | .imp φ ψ => φ.eval ρ fVal x → ψ.eval ρ fVal x

@[simp] theorem UfliaQF.eval_falsum {C : Type uC} {F : Type uF} (ρ : C → ℤ) (fVal : F → ℤ → ℤ)
    (x : ℤ) : (UfliaQF.falsum : UfliaQF C F).eval ρ fVal x ↔ False := by simp only [UfliaQF.eval]
@[simp] theorem UfliaQF.eval_verum {C : Type uC} {F : Type uF} (ρ : C → ℤ) (fVal : F → ℤ → ℤ)
    (x : ℤ) : (UfliaQF.verum : UfliaQF C F).eval ρ fVal x ↔ True := by simp only [UfliaQF.eval]
@[simp] theorem UfliaQF.eval_eq {C : Type uC} {F : Type uF} (ρ : C → ℤ) (fVal : F → ℤ → ℤ)
    (x : ℤ) (e₁ e₂ : UfliaTerm C F) :
    (UfliaQF.eq e₁ e₂).eval ρ fVal x ↔ e₁.eval ρ fVal x = e₂.eval ρ fVal x := by
  simp only [UfliaQF.eval]
@[simp] theorem UfliaQF.eval_lt {C : Type uC} {F : Type uF} (ρ : C → ℤ) (fVal : F → ℤ → ℤ)
    (x : ℤ) (e₁ e₂ : UfliaTerm C F) :
    (UfliaQF.lt e₁ e₂).eval ρ fVal x ↔ e₁.eval ρ fVal x < e₂.eval ρ fVal x := by
  simp only [UfliaQF.eval]
@[simp] theorem UfliaQF.eval_le {C : Type uC} {F : Type uF} (ρ : C → ℤ) (fVal : F → ℤ → ℤ)
    (x : ℤ) (e₁ e₂ : UfliaTerm C F) :
    (UfliaQF.le e₁ e₂).eval ρ fVal x ↔ e₁.eval ρ fVal x ≤ e₂.eval ρ fVal x := by
  simp only [UfliaQF.eval]
@[simp] theorem UfliaQF.eval_dvd {C : Type uC} {F : Type uF} (ρ : C → ℤ) (fVal : F → ℤ → ℤ)
    (x k : ℤ) (e : UfliaTerm C F) :
    (UfliaQF.dvd k e).eval ρ fVal x ↔ k ∣ e.eval ρ fVal x := by simp only [UfliaQF.eval]
@[simp] theorem UfliaQF.eval_not {C : Type uC} {F : Type uF} (ρ : C → ℤ) (fVal : F → ℤ → ℤ)
    (x : ℤ) (φ : UfliaQF C F) :
    (UfliaQF.not φ).eval ρ fVal x ↔ ¬ φ.eval ρ fVal x := by simp only [UfliaQF.eval]
@[simp] theorem UfliaQF.eval_and {C : Type uC} {F : Type uF} (ρ : C → ℤ) (fVal : F → ℤ → ℤ)
    (x : ℤ) (φ ψ : UfliaQF C F) :
    (UfliaQF.and φ ψ).eval ρ fVal x ↔ φ.eval ρ fVal x ∧ ψ.eval ρ fVal x := by
  simp only [UfliaQF.eval]
@[simp] theorem UfliaQF.eval_or {C : Type uC} {F : Type uF} (ρ : C → ℤ) (fVal : F → ℤ → ℤ)
    (x : ℤ) (φ ψ : UfliaQF C F) :
    (UfliaQF.or φ ψ).eval ρ fVal x ↔ φ.eval ρ fVal x ∨ ψ.eval ρ fVal x := by
  simp only [UfliaQF.eval]
@[simp] theorem UfliaQF.eval_imp {C : Type uC} {F : Type uF} (ρ : C → ℤ) (fVal : F → ℤ → ℤ)
    (x : ℤ) (φ ψ : UfliaQF C F) :
    (UfliaQF.imp φ ψ).eval ρ fVal x ↔ (φ.eval ρ fVal x → ψ.eval ρ fVal x) := by
  simp only [UfliaQF.eval]

/-- Predicate stating that a quantifier-free UFLIA formula contains no occurrence of `x`. -/
def UfliaQF.IsGround {C : Type uC} {F : Type uF} : UfliaQF C F → Prop
  | .falsum => True
  | .verum => True
  | .eq e₁ e₂ => e₁.IsGround ∧ e₂.IsGround
  | .lt e₁ e₂ => e₁.IsGround ∧ e₂.IsGround
  | .le e₁ e₂ => e₁.IsGround ∧ e₂.IsGround
  | .dvd _ e => e.IsGround
  | .not φ => φ.IsGround
  | .and φ ψ => φ.IsGround ∧ ψ.IsGround
  | .or φ ψ => φ.IsGround ∧ ψ.IsGround
  | .imp φ ψ => φ.IsGround ∧ ψ.IsGround

@[simp] theorem UfliaQF.isGround_falsum {C : Type uC} {F : Type uF} :
    (UfliaQF.falsum : UfliaQF C F).IsGround ↔ True := by simp only [UfliaQF.IsGround]
@[simp] theorem UfliaQF.isGround_verum {C : Type uC} {F : Type uF} :
    (UfliaQF.verum : UfliaQF C F).IsGround ↔ True := by simp only [UfliaQF.IsGround]
@[simp] theorem UfliaQF.isGround_eq {C : Type uC} {F : Type uF} (e₁ e₂ : UfliaTerm C F) :
    (UfliaQF.eq e₁ e₂).IsGround ↔ e₁.IsGround ∧ e₂.IsGround := by simp only [UfliaQF.IsGround]
@[simp] theorem UfliaQF.isGround_lt {C : Type uC} {F : Type uF} (e₁ e₂ : UfliaTerm C F) :
    (UfliaQF.lt e₁ e₂).IsGround ↔ e₁.IsGround ∧ e₂.IsGround := by simp only [UfliaQF.IsGround]
@[simp] theorem UfliaQF.isGround_le {C : Type uC} {F : Type uF} (e₁ e₂ : UfliaTerm C F) :
    (UfliaQF.le e₁ e₂).IsGround ↔ e₁.IsGround ∧ e₂.IsGround := by simp only [UfliaQF.IsGround]
@[simp] theorem UfliaQF.isGround_dvd {C : Type uC} {F : Type uF} (k : ℤ) (e : UfliaTerm C F) :
    (UfliaQF.dvd k e).IsGround ↔ e.IsGround := by simp only [UfliaQF.IsGround]
@[simp] theorem UfliaQF.isGround_not {C : Type uC} {F : Type uF} (φ : UfliaQF C F) :
    (UfliaQF.not φ).IsGround ↔ φ.IsGround := by simp only [UfliaQF.IsGround]
@[simp] theorem UfliaQF.isGround_and {C : Type uC} {F : Type uF} (φ ψ : UfliaQF C F) :
    (UfliaQF.and φ ψ).IsGround ↔ φ.IsGround ∧ ψ.IsGround := by simp only [UfliaQF.IsGround]
@[simp] theorem UfliaQF.isGround_or {C : Type uC} {F : Type uF} (φ ψ : UfliaQF C F) :
    (UfliaQF.or φ ψ).IsGround ↔ φ.IsGround ∧ ψ.IsGround := by simp only [UfliaQF.IsGround]
@[simp] theorem UfliaQF.isGround_imp {C : Type uC} {F : Type uF} (φ ψ : UfliaQF C F) :
    (UfliaQF.imp φ ψ).IsGround ↔ φ.IsGround ∧ ψ.IsGround := by simp only [UfliaQF.IsGround]

/-- Finite set `𝒯` of all `f(t)` occurrences in a quantifier-free UFLIA formula. -/
def UfliaQF.ufApps {C : Type uC} {F : Type uF} [DecidableEq C] [DecidableEq F] :
    UfliaQF C F → Finset (F × LinTerm C)
  | .falsum => ∅
  | .verum => ∅
  | .eq e₁ e₂ => e₁.ufApps ∪ e₂.ufApps
  | .lt e₁ e₂ => e₁.ufApps ∪ e₂.ufApps
  | .le e₁ e₂ => e₁.ufApps ∪ e₂.ufApps
  | .dvd _ e => e.ufApps
  | .not φ => φ.ufApps
  | .and φ ψ => φ.ufApps ∪ ψ.ufApps
  | .or φ ψ => φ.ufApps ∪ ψ.ufApps
  | .imp φ ψ => φ.ufApps ∪ ψ.ufApps

@[simp] theorem UfliaQF.ufApps_falsum {C : Type uC} {F : Type uF} [DecidableEq C] [DecidableEq F] :
    (UfliaQF.falsum : UfliaQF C F).ufApps = ∅ := by simp only [UfliaQF.ufApps]
@[simp] theorem UfliaQF.ufApps_verum {C : Type uC} {F : Type uF} [DecidableEq C] [DecidableEq F] :
    (UfliaQF.verum : UfliaQF C F).ufApps = ∅ := by simp only [UfliaQF.ufApps]
@[simp] theorem UfliaQF.ufApps_eq {C : Type uC} {F : Type uF} [DecidableEq C] [DecidableEq F]
    (e₁ e₂ : UfliaTerm C F) : (UfliaQF.eq e₁ e₂).ufApps = e₁.ufApps ∪ e₂.ufApps := by
  simp only [UfliaQF.ufApps]
@[simp] theorem UfliaQF.ufApps_lt {C : Type uC} {F : Type uF} [DecidableEq C] [DecidableEq F]
    (e₁ e₂ : UfliaTerm C F) : (UfliaQF.lt e₁ e₂).ufApps = e₁.ufApps ∪ e₂.ufApps := by
  simp only [UfliaQF.ufApps]
@[simp] theorem UfliaQF.ufApps_le {C : Type uC} {F : Type uF} [DecidableEq C] [DecidableEq F]
    (e₁ e₂ : UfliaTerm C F) : (UfliaQF.le e₁ e₂).ufApps = e₁.ufApps ∪ e₂.ufApps := by
  simp only [UfliaQF.ufApps]
@[simp] theorem UfliaQF.ufApps_dvd {C : Type uC} {F : Type uF} [DecidableEq C] [DecidableEq F]
    (k : ℤ) (e : UfliaTerm C F) : (UfliaQF.dvd k e).ufApps = e.ufApps := by
  simp only [UfliaQF.ufApps]
@[simp] theorem UfliaQF.ufApps_not {C : Type uC} {F : Type uF} [DecidableEq C] [DecidableEq F]
    (φ : UfliaQF C F) : (UfliaQF.not φ).ufApps = φ.ufApps := by simp only [UfliaQF.ufApps]
@[simp] theorem UfliaQF.ufApps_and {C : Type uC} {F : Type uF} [DecidableEq C] [DecidableEq F]
    (φ ψ : UfliaQF C F) : (UfliaQF.and φ ψ).ufApps = φ.ufApps ∪ ψ.ufApps := by
  simp only [UfliaQF.ufApps]
@[simp] theorem UfliaQF.ufApps_or {C : Type uC} {F : Type uF} [DecidableEq C] [DecidableEq F]
    (φ ψ : UfliaQF C F) : (UfliaQF.or φ ψ).ufApps = φ.ufApps ∪ ψ.ufApps := by
  simp only [UfliaQF.ufApps]
@[simp] theorem UfliaQF.ufApps_imp {C : Type uC} {F : Type uF} [DecidableEq C] [DecidableEq F]
    (φ ψ : UfliaQF C F) : (UfliaQF.imp φ ψ).ufApps = φ.ufApps ∪ ψ.ufApps := by
  simp only [UfliaQF.ufApps]

/-- Argument terms `args(φ, f)` of `f` occurring in `φ` (`main.tex:380`). -/
def UfliaQF.argsOf {C : Type uC} {F : Type uF} [DecidableEq C] [DecidableEq F]
    (φ : UfliaQF C F) (f : F) : Finset (LinTerm C) :=
  (φ.ufApps.filter fun p ↦ p.1 = f).image Prod.snd

theorem UfliaQF.mem_argsOf_iff {C : Type uC} {F : Type uF} [DecidableEq C] [DecidableEq F]
    {φ : UfliaQF C F} {f : F} {t : LinTerm C} :
    t ∈ φ.argsOf f ↔ (f, t) ∈ φ.ufApps := by
  simp only [UfliaQF.argsOf, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨f', t', ⟨hmem, rfl⟩, rfl⟩
    exact hmem
  · intro hmem
    exact ⟨f, t, ⟨hmem, rfl⟩, rfl⟩

/-- Finite set of all uninterpreted constant symbols occurring in a quantifier-free UFLIA
formula. -/
def UfliaQF.consts {C : Type uC} {F : Type uF} [DecidableEq C] : UfliaQF C F → Finset C
  | .falsum => ∅
  | .verum => ∅
  | .eq e₁ e₂ => e₁.consts ∪ e₂.consts
  | .lt e₁ e₂ => e₁.consts ∪ e₂.consts
  | .le e₁ e₂ => e₁.consts ∪ e₂.consts
  | .dvd _ e => e.consts
  | .not φ => φ.consts
  | .and φ ψ => φ.consts ∪ ψ.consts
  | .or φ ψ => φ.consts ∪ ψ.consts
  | .imp φ ψ => φ.consts ∪ ψ.consts

@[simp] theorem UfliaQF.consts_falsum {C : Type uC} {F : Type uF} [DecidableEq C] :
    (UfliaQF.falsum : UfliaQF C F).consts = ∅ := by simp only [UfliaQF.consts]
@[simp] theorem UfliaQF.consts_verum {C : Type uC} {F : Type uF} [DecidableEq C] :
    (UfliaQF.verum : UfliaQF C F).consts = ∅ := by simp only [UfliaQF.consts]
@[simp] theorem UfliaQF.consts_eq {C : Type uC} {F : Type uF} [DecidableEq C]
    (e₁ e₂ : UfliaTerm C F) : (UfliaQF.eq e₁ e₂).consts = e₁.consts ∪ e₂.consts := by
  simp only [UfliaQF.consts]
@[simp] theorem UfliaQF.consts_lt {C : Type uC} {F : Type uF} [DecidableEq C]
    (e₁ e₂ : UfliaTerm C F) : (UfliaQF.lt e₁ e₂).consts = e₁.consts ∪ e₂.consts := by
  simp only [UfliaQF.consts]
@[simp] theorem UfliaQF.consts_le {C : Type uC} {F : Type uF} [DecidableEq C]
    (e₁ e₂ : UfliaTerm C F) : (UfliaQF.le e₁ e₂).consts = e₁.consts ∪ e₂.consts := by
  simp only [UfliaQF.consts]
@[simp] theorem UfliaQF.consts_dvd {C : Type uC} {F : Type uF} [DecidableEq C] (k : ℤ)
    (e : UfliaTerm C F) : (UfliaQF.dvd k e).consts = e.consts := by simp only [UfliaQF.consts]
@[simp] theorem UfliaQF.consts_not {C : Type uC} {F : Type uF} [DecidableEq C] (φ : UfliaQF C F) :
    (UfliaQF.not φ).consts = φ.consts := by simp only [UfliaQF.consts]
@[simp] theorem UfliaQF.consts_and {C : Type uC} {F : Type uF} [DecidableEq C]
    (φ ψ : UfliaQF C F) : (UfliaQF.and φ ψ).consts = φ.consts ∪ ψ.consts := by
  simp only [UfliaQF.consts]
@[simp] theorem UfliaQF.consts_or {C : Type uC} {F : Type uF} [DecidableEq C]
    (φ ψ : UfliaQF C F) : (UfliaQF.or φ ψ).consts = φ.consts ∪ ψ.consts := by
  simp only [UfliaQF.consts]
@[simp] theorem UfliaQF.consts_imp {C : Type uC} {F : Type uF} [DecidableEq C]
    (φ ψ : UfliaQF C F) : (UfliaQF.imp φ ψ).consts = φ.consts ∪ ψ.consts := by
  simp only [UfliaQF.consts]

theorem UfliaQF.consts_subset_of_mem_ufApps {C : Type uC} {F : Type uF} [DecidableEq C]
    [DecidableEq F] {φ : UfliaQF C F} {f : F} {t : LinTerm C} (h : (f, t) ∈ φ.ufApps) :
    t.consts ⊆ φ.consts := by
  induction φ with
  | falsum => simp at h
  | verum => simp at h
  | eq e₁ e₂ =>
    simp only [UfliaQF.ufApps_eq, Finset.mem_union] at h
    rcases h with h₁ | h₂
    · exact (UfliaTerm.consts_subset_of_mem_ufApps h₁).trans (by simp)
    · exact (UfliaTerm.consts_subset_of_mem_ufApps h₂).trans (by simp)
  | lt e₁ e₂ =>
    simp only [UfliaQF.ufApps_lt, Finset.mem_union] at h
    rcases h with h₁ | h₂
    · exact (UfliaTerm.consts_subset_of_mem_ufApps h₁).trans (by simp)
    · exact (UfliaTerm.consts_subset_of_mem_ufApps h₂).trans (by simp)
  | le e₁ e₂ =>
    simp only [UfliaQF.ufApps_le, Finset.mem_union] at h
    rcases h with h₁ | h₂
    · exact (UfliaTerm.consts_subset_of_mem_ufApps h₁).trans (by simp)
    · exact (UfliaTerm.consts_subset_of_mem_ufApps h₂).trans (by simp)
  | dvd _ e => exact UfliaTerm.consts_subset_of_mem_ufApps h
  | not φ ih => exact ih h
  | and φ ψ ih₁ ih₂ =>
    simp only [UfliaQF.ufApps_and, Finset.mem_union] at h
    rcases h with h₁ | h₂
    · exact (ih₁ h₁).trans (by simp)
    · exact (ih₂ h₂).trans (by simp)
  | or φ ψ ih₁ ih₂ =>
    simp only [UfliaQF.ufApps_or, Finset.mem_union] at h
    rcases h with h₁ | h₂
    · exact (ih₁ h₁).trans (by simp)
    · exact (ih₂ h₂).trans (by simp)
  | imp φ ψ ih₁ ih₂ =>
    simp only [UfliaQF.ufApps_imp, Finset.mem_union] at h
    rcases h with h₁ | h₂
    · exact (ih₁ h₁).trans (by simp)
    · exact (ih₂ h₂).trans (by simp)

theorem UfliaTerm.eval_congr {C : Type uC} {F : Type uF} [DecidableEq C] [DecidableEq F]
    {e : UfliaTerm C F} {ρ₁ ρ₂ : C → ℤ} {f₁ f₂ : F → ℤ → ℤ} {x : ℤ}
    (hρ : ∀ c ∈ e.consts, ρ₁ c = ρ₂ c)
    (hf : ∀ f t, (f, t) ∈ e.ufApps → f₁ f (t.eval ρ₁ x) = f₂ f (t.eval ρ₂ x)) :
    e.eval ρ₁ f₁ x = e.eval ρ₂ f₂ x := by
  induction e with
  | lin t => exact LinTerm.eval_congr hρ x
  | app f t => exact hf f t (by simp)
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [UfliaTerm.eval_add]
    rw [ih₁ (fun c hc ↦ hρ c (by simp [hc])) (fun f t ht ↦ hf f t (by simp [ht])),
      ih₂ (fun c hc ↦ hρ c (by simp [hc])) (fun f t ht ↦ hf f t (by simp [ht]))]
  | neg e ih => simp only [UfliaTerm.eval_neg, ih hρ hf]
  | smul k e ih => simp only [UfliaTerm.eval_smul, ih hρ hf]

theorem UfliaQF.eval_congr {C : Type uC} {F : Type uF} [DecidableEq C] [DecidableEq F]
    {φ : UfliaQF C F} {ρ₁ ρ₂ : C → ℤ} {f₁ f₂ : F → ℤ → ℤ} {x : ℤ}
    (hρ : ∀ c ∈ φ.consts, ρ₁ c = ρ₂ c)
    (hf : ∀ f t, (f, t) ∈ φ.ufApps → f₁ f (t.eval ρ₁ x) = f₂ f (t.eval ρ₂ x)) :
    φ.eval ρ₁ f₁ x ↔ φ.eval ρ₂ f₂ x := by
  induction φ with
  | falsum => rfl
  | verum => rfl
  | eq e₁ e₂ =>
    simp only [UfliaQF.eval_eq]
    rw [UfliaTerm.eval_congr (fun c hc ↦ hρ c (by simp [hc]))
        (fun f t ht ↦ hf f t (by simp [ht])),
      UfliaTerm.eval_congr (fun c hc ↦ hρ c (by simp [hc]))
        (fun f t ht ↦ hf f t (by simp [ht]))]
  | lt e₁ e₂ =>
    simp only [UfliaQF.eval_lt]
    rw [UfliaTerm.eval_congr (fun c hc ↦ hρ c (by simp [hc]))
        (fun f t ht ↦ hf f t (by simp [ht])),
      UfliaTerm.eval_congr (fun c hc ↦ hρ c (by simp [hc]))
        (fun f t ht ↦ hf f t (by simp [ht]))]
  | le e₁ e₂ =>
    simp only [UfliaQF.eval_le]
    rw [UfliaTerm.eval_congr (fun c hc ↦ hρ c (by simp [hc]))
        (fun f t ht ↦ hf f t (by simp [ht])),
      UfliaTerm.eval_congr (fun c hc ↦ hρ c (by simp [hc]))
        (fun f t ht ↦ hf f t (by simp [ht]))]
  | dvd k e => simp only [UfliaQF.eval_dvd, UfliaTerm.eval_congr hρ hf]
  | not φ ih => simp only [UfliaQF.eval_not, ih hρ hf]
  | and φ ψ ih₁ ih₂ =>
    simp only [UfliaQF.eval_and,
      ih₁ (fun c hc ↦ hρ c (by simp [hc])) (fun f t ht ↦ hf f t (by simp [ht])),
      ih₂ (fun c hc ↦ hρ c (by simp [hc])) (fun f t ht ↦ hf f t (by simp [ht]))]
  | or φ ψ ih₁ ih₂ =>
    simp only [UfliaQF.eval_or,
      ih₁ (fun c hc ↦ hρ c (by simp [hc])) (fun f t ht ↦ hf f t (by simp [ht])),
      ih₂ (fun c hc ↦ hρ c (by simp [hc])) (fun f t ht ↦ hf f t (by simp [ht]))]
  | imp φ ψ ih₁ ih₂ =>
    simp only [UfliaQF.eval_imp,
      ih₁ (fun c hc ↦ hρ c (by simp [hc])) (fun f t ht ↦ hf f t (by simp [ht])),
      ih₂ (fun c hc ↦ hρ c (by simp [hc])) (fun f t ht ↦ hf f t (by simp [ht]))]

/-- Evaluate a quantifier-free UFLIA formula after replacing each `f(t) ∈ S` by `v f` and each
`f(t) ∉ S` by `u (f, t)`. -/
def UfliaQF.evalReplaced {C : Type uC} {F : Type uF} [DecidableEq C] [DecidableEq F]
    (S : Finset (F × LinTerm C)) (ρ : C → ℤ) (u : F × LinTerm C → ℤ) (v : F → ℤ) (x : ℤ) :
    UfliaQF C F → Prop
  | .falsum => False
  | .verum => True
  | .eq e₁ e₂ => e₁.evalReplaced S ρ u v x = e₂.evalReplaced S ρ u v x
  | .lt e₁ e₂ => e₁.evalReplaced S ρ u v x < e₂.evalReplaced S ρ u v x
  | .le e₁ e₂ => e₁.evalReplaced S ρ u v x ≤ e₂.evalReplaced S ρ u v x
  | .dvd k e => k ∣ e.evalReplaced S ρ u v x
  | .not φ => ¬ φ.evalReplaced S ρ u v x
  | .and φ ψ => φ.evalReplaced S ρ u v x ∧ ψ.evalReplaced S ρ u v x
  | .or φ ψ => φ.evalReplaced S ρ u v x ∨ ψ.evalReplaced S ρ u v x
  | .imp φ ψ => φ.evalReplaced S ρ u v x → ψ.evalReplaced S ρ u v x

@[simp] theorem UfliaQF.evalReplaced_falsum {C : Type uC} {F : Type uF} [DecidableEq C]
    [DecidableEq F] (S : Finset (F × LinTerm C)) (ρ : C → ℤ) (u : F × LinTerm C → ℤ) (v : F → ℤ)
    (x : ℤ) : (UfliaQF.falsum : UfliaQF C F).evalReplaced S ρ u v x ↔ False := by
  simp only [UfliaQF.evalReplaced]
@[simp] theorem UfliaQF.evalReplaced_verum {C : Type uC} {F : Type uF} [DecidableEq C]
    [DecidableEq F] (S : Finset (F × LinTerm C)) (ρ : C → ℤ) (u : F × LinTerm C → ℤ) (v : F → ℤ)
    (x : ℤ) : (UfliaQF.verum : UfliaQF C F).evalReplaced S ρ u v x ↔ True := by
  simp only [UfliaQF.evalReplaced]
@[simp] theorem UfliaQF.evalReplaced_eq {C : Type uC} {F : Type uF} [DecidableEq C]
    [DecidableEq F] (S : Finset (F × LinTerm C)) (ρ : C → ℤ) (u : F × LinTerm C → ℤ) (v : F → ℤ)
    (x : ℤ) (e₁ e₂ : UfliaTerm C F) :
    (UfliaQF.eq e₁ e₂).evalReplaced S ρ u v x ↔
      e₁.evalReplaced S ρ u v x = e₂.evalReplaced S ρ u v x := by
  simp only [UfliaQF.evalReplaced]
@[simp] theorem UfliaQF.evalReplaced_lt {C : Type uC} {F : Type uF} [DecidableEq C]
    [DecidableEq F] (S : Finset (F × LinTerm C)) (ρ : C → ℤ) (u : F × LinTerm C → ℤ) (v : F → ℤ)
    (x : ℤ) (e₁ e₂ : UfliaTerm C F) :
    (UfliaQF.lt e₁ e₂).evalReplaced S ρ u v x ↔
      e₁.evalReplaced S ρ u v x < e₂.evalReplaced S ρ u v x := by
  simp only [UfliaQF.evalReplaced]
@[simp] theorem UfliaQF.evalReplaced_le {C : Type uC} {F : Type uF} [DecidableEq C]
    [DecidableEq F] (S : Finset (F × LinTerm C)) (ρ : C → ℤ) (u : F × LinTerm C → ℤ) (v : F → ℤ)
    (x : ℤ) (e₁ e₂ : UfliaTerm C F) :
    (UfliaQF.le e₁ e₂).evalReplaced S ρ u v x ↔
      e₁.evalReplaced S ρ u v x ≤ e₂.evalReplaced S ρ u v x := by
  simp only [UfliaQF.evalReplaced]
@[simp] theorem UfliaQF.evalReplaced_dvd {C : Type uC} {F : Type uF} [DecidableEq C]
    [DecidableEq F] (S : Finset (F × LinTerm C)) (ρ : C → ℤ) (u : F × LinTerm C → ℤ) (v : F → ℤ)
    (x k : ℤ) (e : UfliaTerm C F) :
    (UfliaQF.dvd k e).evalReplaced S ρ u v x ↔ k ∣ e.evalReplaced S ρ u v x := by
  simp only [UfliaQF.evalReplaced]
@[simp] theorem UfliaQF.evalReplaced_not {C : Type uC} {F : Type uF} [DecidableEq C]
    [DecidableEq F] (S : Finset (F × LinTerm C)) (ρ : C → ℤ) (u : F × LinTerm C → ℤ) (v : F → ℤ)
    (x : ℤ) (φ : UfliaQF C F) :
    (UfliaQF.not φ).evalReplaced S ρ u v x ↔ ¬ φ.evalReplaced S ρ u v x := by
  simp only [UfliaQF.evalReplaced]
@[simp] theorem UfliaQF.evalReplaced_and {C : Type uC} {F : Type uF} [DecidableEq C]
    [DecidableEq F] (S : Finset (F × LinTerm C)) (ρ : C → ℤ) (u : F × LinTerm C → ℤ) (v : F → ℤ)
    (x : ℤ) (φ ψ : UfliaQF C F) :
    (UfliaQF.and φ ψ).evalReplaced S ρ u v x ↔
      φ.evalReplaced S ρ u v x ∧ ψ.evalReplaced S ρ u v x := by
  simp only [UfliaQF.evalReplaced]
@[simp] theorem UfliaQF.evalReplaced_or {C : Type uC} {F : Type uF} [DecidableEq C]
    [DecidableEq F] (S : Finset (F × LinTerm C)) (ρ : C → ℤ) (u : F × LinTerm C → ℤ) (v : F → ℤ)
    (x : ℤ) (φ ψ : UfliaQF C F) :
    (UfliaQF.or φ ψ).evalReplaced S ρ u v x ↔
      φ.evalReplaced S ρ u v x ∨ ψ.evalReplaced S ρ u v x := by
  simp only [UfliaQF.evalReplaced]
@[simp] theorem UfliaQF.evalReplaced_imp {C : Type uC} {F : Type uF} [DecidableEq C]
    [DecidableEq F] (S : Finset (F × LinTerm C)) (ρ : C → ℤ) (u : F × LinTerm C → ℤ) (v : F → ℤ)
    (x : ℤ) (φ ψ : UfliaQF C F) :
    (UfliaQF.imp φ ψ).evalReplaced S ρ u v x ↔
      (φ.evalReplaced S ρ u v x → ψ.evalReplaced S ρ u v x) := by
  simp only [UfliaQF.evalReplaced]

/-- Evaluate a quantifier-free UFLIA formula after replacing each `f(t) ∈ S` by an independent
per-term variable `v (f, t)` and each `f(t) ∉ S` by `u (f, t)`. -/
def UfliaQF.evalReplacedPerTerm {C : Type uC} {F : Type uF} [DecidableEq C] [DecidableEq F]
    (S : Finset (F × LinTerm C)) (ρ : C → ℤ) (u v : F × LinTerm C → ℤ) (x : ℤ) :
    UfliaQF C F → Prop
  | .falsum => False
  | .verum => True
  | .eq e₁ e₂ => e₁.evalReplacedPerTerm S ρ u v x = e₂.evalReplacedPerTerm S ρ u v x
  | .lt e₁ e₂ => e₁.evalReplacedPerTerm S ρ u v x < e₂.evalReplacedPerTerm S ρ u v x
  | .le e₁ e₂ => e₁.evalReplacedPerTerm S ρ u v x ≤ e₂.evalReplacedPerTerm S ρ u v x
  | .dvd k e => k ∣ e.evalReplacedPerTerm S ρ u v x
  | .not φ => ¬ φ.evalReplacedPerTerm S ρ u v x
  | .and φ ψ => φ.evalReplacedPerTerm S ρ u v x ∧ ψ.evalReplacedPerTerm S ρ u v x
  | .or φ ψ => φ.evalReplacedPerTerm S ρ u v x ∨ ψ.evalReplacedPerTerm S ρ u v x
  | .imp φ ψ => φ.evalReplacedPerTerm S ρ u v x → ψ.evalReplacedPerTerm S ρ u v x

@[simp] theorem UfliaQF.evalReplacedPerTerm_eq {C : Type uC} {F : Type uF} [DecidableEq C]
    [DecidableEq F] (S : Finset (F × LinTerm C)) (ρ : C → ℤ) (u v : F × LinTerm C → ℤ) (x : ℤ)
    (e₁ e₂ : UfliaTerm C F) :
    (UfliaQF.eq e₁ e₂).evalReplacedPerTerm S ρ u v x ↔
      e₁.evalReplacedPerTerm S ρ u v x = e₂.evalReplacedPerTerm S ρ u v x := by
  simp only [UfliaQF.evalReplacedPerTerm]
@[simp] theorem UfliaQF.evalReplacedPerTerm_not {C : Type uC} {F : Type uF} [DecidableEq C]
    [DecidableEq F] (S : Finset (F × LinTerm C)) (ρ : C → ℤ) (u v : F × LinTerm C → ℤ) (x : ℤ)
    (φ : UfliaQF C F) :
    (UfliaQF.not φ).evalReplacedPerTerm S ρ u v x ↔ ¬ φ.evalReplacedPerTerm S ρ u v x := by
  simp only [UfliaQF.evalReplacedPerTerm]
@[simp] theorem UfliaQF.evalReplacedPerTerm_and {C : Type uC} {F : Type uF} [DecidableEq C]
    [DecidableEq F] (S : Finset (F × LinTerm C)) (ρ : C → ℤ) (u v : F × LinTerm C → ℤ) (x : ℤ)
    (φ ψ : UfliaQF C F) :
    (UfliaQF.and φ ψ).evalReplacedPerTerm S ρ u v x ↔
      φ.evalReplacedPerTerm S ρ u v x ∧ ψ.evalReplacedPerTerm S ρ u v x := by
  simp only [UfliaQF.evalReplacedPerTerm]
@[simp] theorem UfliaQF.evalReplacedPerTerm_imp {C : Type uC} {F : Type uF} [DecidableEq C]
    [DecidableEq F] (S : Finset (F × LinTerm C)) (ρ : C → ℤ) (u v : F × LinTerm C → ℤ) (x : ℤ)
    (φ ψ : UfliaQF C F) :
    (UfliaQF.imp φ ψ).evalReplacedPerTerm S ρ u v x ↔
      (φ.evalReplacedPerTerm S ρ u v x → ψ.evalReplacedPerTerm S ρ u v x) := by
  simp only [UfliaQF.evalReplacedPerTerm]

theorem UfliaTerm.eval_eq_evalReplaced {C : Type uC} {F : Type uF} [DecidableEq C] [DecidableEq F]
    {S : Finset (F × LinTerm C)} {ρ : C → ℤ} {fVal : F → ℤ → ℤ} {u : F × LinTerm C → ℤ}
    {v : F → ℤ} {x : ℤ} {e : UfliaTerm C F}
    (hS : ∀ f t, (f, t) ∈ e.ufApps → (f, t) ∈ S → fVal f (t.eval ρ x) = v f)
    (hN : ∀ f t, (f, t) ∈ e.ufApps → (f, t) ∉ S → fVal f (t.eval ρ x) = u (f, t)) :
    e.eval ρ fVal x = e.evalReplaced S ρ u v x := by
  induction e with
  | lin t => rfl
  | app f t =>
    simp only [UfliaTerm.eval_app, UfliaTerm.evalReplaced_app]
    split_ifs with hmem
    · exact hS f t (by simp) hmem
    · exact hN f t (by simp) hmem
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [UfliaTerm.eval_add, UfliaTerm.evalReplaced_add]
    rw [ih₁ (fun f t ht ↦ hS f t (by simp [ht])) (fun f t ht ↦ hN f t (by simp [ht])),
      ih₂ (fun f t ht ↦ hS f t (by simp [ht])) (fun f t ht ↦ hN f t (by simp [ht]))]
  | neg e ih => simp only [UfliaTerm.eval_neg, UfliaTerm.evalReplaced_neg, ih hS hN]
  | smul k e ih => simp only [UfliaTerm.eval_smul, UfliaTerm.evalReplaced_smul, ih hS hN]

theorem UfliaQF.eval_iff_evalReplaced {C : Type uC} {F : Type uF} [DecidableEq C] [DecidableEq F]
    {S : Finset (F × LinTerm C)} {ρ : C → ℤ} {fVal : F → ℤ → ℤ} {u : F × LinTerm C → ℤ}
    {v : F → ℤ} {x : ℤ} {φ : UfliaQF C F}
    (h : ∀ f t, (f, t) ∈ φ.ufApps → (f, t) ∈ S → fVal f (t.eval ρ x) = v f)
    (hN : ∀ f t, (f, t) ∈ φ.ufApps → (f, t) ∉ S → fVal f (t.eval ρ x) = u (f, t)) :
    φ.eval ρ fVal x ↔ φ.evalReplaced S ρ u v x := by
  induction φ with
  | falsum => rfl
  | verum => rfl
  | eq e₁ e₂ =>
    simp only [UfliaQF.eval_eq, UfliaQF.evalReplaced_eq]
    rw [UfliaTerm.eval_eq_evalReplaced (fun f t ht ↦ h f t (by simp [ht]))
        (fun f t ht ↦ hN f t (by simp [ht])),
      UfliaTerm.eval_eq_evalReplaced (fun f t ht ↦ h f t (by simp [ht]))
        (fun f t ht ↦ hN f t (by simp [ht]))]
  | lt e₁ e₂ =>
    simp only [UfliaQF.eval_lt, UfliaQF.evalReplaced_lt]
    rw [UfliaTerm.eval_eq_evalReplaced (fun f t ht ↦ h f t (by simp [ht]))
        (fun f t ht ↦ hN f t (by simp [ht])),
      UfliaTerm.eval_eq_evalReplaced (fun f t ht ↦ h f t (by simp [ht]))
        (fun f t ht ↦ hN f t (by simp [ht]))]
  | le e₁ e₂ =>
    simp only [UfliaQF.eval_le, UfliaQF.evalReplaced_le]
    rw [UfliaTerm.eval_eq_evalReplaced (fun f t ht ↦ h f t (by simp [ht]))
        (fun f t ht ↦ hN f t (by simp [ht])),
      UfliaTerm.eval_eq_evalReplaced (fun f t ht ↦ h f t (by simp [ht]))
        (fun f t ht ↦ hN f t (by simp [ht]))]
  | dvd k e =>
    simp only [UfliaQF.eval_dvd, UfliaQF.evalReplaced_dvd, UfliaTerm.eval_eq_evalReplaced h hN]
  | not φ ih => simp only [UfliaQF.eval_not, UfliaQF.evalReplaced_not, ih h hN]
  | and φ ψ ih₁ ih₂ =>
    simp only [UfliaQF.eval_and, UfliaQF.evalReplaced_and,
      ih₁ (fun f t ht ↦ h f t (by simp [ht])) (fun f t ht ↦ hN f t (by simp [ht])),
      ih₂ (fun f t ht ↦ h f t (by simp [ht])) (fun f t ht ↦ hN f t (by simp [ht]))]
  | or φ ψ ih₁ ih₂ =>
    simp only [UfliaQF.eval_or, UfliaQF.evalReplaced_or,
      ih₁ (fun f t ht ↦ h f t (by simp [ht])) (fun f t ht ↦ hN f t (by simp [ht])),
      ih₂ (fun f t ht ↦ h f t (by simp [ht])) (fun f t ht ↦ hN f t (by simp [ht]))]
  | imp φ ψ ih₁ ih₂ =>
    simp only [UfliaQF.eval_imp, UfliaQF.evalReplaced_imp,
      ih₁ (fun f t ht ↦ h f t (by simp [ht])) (fun f t ht ↦ hN f t (by simp [ht])),
      ih₂ (fun f t ht ↦ h f t (by simp [ht])) (fun f t ht ↦ hN f t (by simp [ht]))]

private theorem evalReplaced_eq_evalReplacedPerTerm {C : Type uC} {F : Type uF}
    [DecidableEq C] [DecidableEq F] {S : Finset (F × LinTerm C)} {ρ : C → ℤ}
    {u : F × LinTerm C → ℤ} {v : F → ℤ} {v' : F × LinTerm C → ℤ} {x : ℤ} {e : UfliaTerm C F}
    (hv : ∀ f t, (f, t) ∈ S → v f = v' (f, t)) :
    e.evalReplaced S ρ u v x = e.evalReplacedPerTerm S ρ u v' x := by
  induction e with
  | lin _ => rfl
  | app f t =>
    simp only [UfliaTerm.evalReplaced_app, UfliaTerm.evalReplacedPerTerm_app]
    split_ifs with hmem
    · exact hv f t hmem
    · rfl
  | add _ _ ih₁ ih₂ =>
    simp only [UfliaTerm.evalReplaced_add, UfliaTerm.evalReplacedPerTerm_add, ih₁, ih₂]
  | neg _ ih => simp only [UfliaTerm.evalReplaced_neg, UfliaTerm.evalReplacedPerTerm_neg, ih]
  | smul _ _ ih =>
    simp only [UfliaTerm.evalReplaced_smul, UfliaTerm.evalReplacedPerTerm_smul, ih]

private theorem evalReplaced_iff_evalReplacedPerTerm {C : Type uC} {F : Type uF}
    [DecidableEq C] [DecidableEq F] {S : Finset (F × LinTerm C)} {ρ : C → ℤ}
    {u : F × LinTerm C → ℤ} {v : F → ℤ} {v' : F × LinTerm C → ℤ} {x : ℤ} {φ : UfliaQF C F}
    (hv : ∀ f t, (f, t) ∈ S → v f = v' (f, t)) :
    φ.evalReplaced S ρ u v x ↔ φ.evalReplacedPerTerm S ρ u v' x := by
  induction φ with
  | falsum => rfl
  | verum => rfl
  | eq e₁ e₂ =>
    simp only [UfliaQF.evalReplaced, UfliaQF.evalReplacedPerTerm,
      evalReplaced_eq_evalReplacedPerTerm hv]
  | lt e₁ e₂ =>
    simp only [UfliaQF.evalReplaced, UfliaQF.evalReplacedPerTerm,
      evalReplaced_eq_evalReplacedPerTerm hv]
  | le e₁ e₂ =>
    simp only [UfliaQF.evalReplaced, UfliaQF.evalReplacedPerTerm,
      evalReplaced_eq_evalReplacedPerTerm hv]
  | dvd _ e =>
    simp only [UfliaQF.evalReplaced, UfliaQF.evalReplacedPerTerm,
      evalReplaced_eq_evalReplacedPerTerm hv]
  | not _ ih => simp only [UfliaQF.evalReplaced, UfliaQF.evalReplacedPerTerm, ih]
  | and _ _ ih₁ ih₂ => simp only [UfliaQF.evalReplaced, UfliaQF.evalReplacedPerTerm, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp only [UfliaQF.evalReplaced, UfliaQF.evalReplacedPerTerm, ih₁, ih₂]
  | imp _ _ ih₁ ih₂ => simp only [UfliaQF.evalReplaced, UfliaQF.evalReplacedPerTerm, ih₁, ih₂]

/-! ### UFLIA fragment problem, ReqPivot, and Interval Extension Formulas (Definitions 6–7) -/

/-- A UFLIA problem `φ = F ∧ ∀ x. Q` in the fragment of Sections 3 and 6
(`main.tex:282-295`, `549`): `F` is ground quantifier-free, `Q` is quantifier-free in one
variable `x`, all uninterpreted functions have arity `≤ 1` with no nested unary applications, and
each unary symbol `f` occurring in `Q` has a uniform nonzero coefficient `coeff f` for `x`. -/
structure UfliaProblem (C : Type uC) (F : Type uF) [DecidableEq C] [DecidableEq F] where
  /-- Quantifier-free ground part `F`. -/
  ground : UfliaQF C F
  /-- `F` contains no occurrence of the quantified variable `x`. -/
  ground_isGround : ground.IsGround
  /-- Quantifier-free body `Q` of `∀ x. Q`. -/
  body : UfliaQF C F
  /-- Uniform coefficient of `x` in all argument terms of `f` in `Q`. -/
  coeff : F → ℤ
  /-- Every `f(t)` in `Q` has `x`-coefficient `coeff f`. -/
  uniform_coeff : ∀ f t, (f, t) ∈ body.ufApps → t.xCoeff = coeff f
  /-- Every `f` occurring in `Q` has nonzero `x`-coefficient so `σ(f) ∈ {+, -}`. -/
  coeff_ne_zero : ∀ f t, (f, t) ∈ body.ufApps → coeff f ≠ 0

section UfliaDefs

variable {C : Type uC} {F : Type uF} [DecidableEq C] [DecidableEq F]

/-- The finite set `𝒯` of uninterpreted function application terms `f(t)` in `Q`
(`main.tex:557`). -/
def UfliaProblem.terms (φ : UfliaProblem C F) : Finset (F × LinTerm C) :=
  φ.body.ufApps

theorem UfliaProblem.terms_eq (φ : UfliaProblem C F) : φ.terms = φ.body.ufApps := by
  simp only [UfliaProblem.terms]

/-- The sign `σ(f) ∈ {+, -}` of the uniform `x`-coefficient of `f` in `Q` (`main.tex:549`). -/
def UfliaProblem.coeffSign (φ : UfliaProblem C F) (f : F) : Sign :=
  Sign.ofCoeff (φ.coeff f)

theorem UfliaProblem.coeffSign_eq (φ : UfliaProblem C F) (f : F) :
    φ.coeffSign f = Sign.ofCoeff (φ.coeff f) := by
  simp only [UfliaProblem.coeffSign]

/-- Satisfaction of `φ = F ∧ ∀ x. Q` by `(ρ, fVal)`. -/
def UfliaProblem.SatisfiedBy (φ : UfliaProblem C F) (ρ : C → ℤ) (fVal : F → ℤ → ℤ) : Prop :=
  φ.ground.eval ρ fVal 0 ∧ ∀ x : ℤ, φ.body.eval ρ fVal x

theorem UfliaProblem.satisfiedBy_iff (φ : UfliaProblem C F) (ρ : C → ℤ) (fVal : F → ℤ → ℤ) :
    φ.SatisfiedBy ρ fVal ↔ φ.ground.eval ρ fVal 0 ∧ ∀ x : ℤ, φ.body.eval ρ fVal x := Iff.rfl

/-- Satisfiability of `φ = F ∧ ∀ x. Q` over `ℤ`. -/
def UfliaProblem.IsSatisfiable (φ : UfliaProblem C F) : Prop :=
  ∃ (ρ : C → ℤ) (fVal : F → ℤ → ℤ), φ.SatisfiedBy ρ fVal

theorem UfliaProblem.isSatisfiable_iff (φ : UfliaProblem C F) :
    φ.IsSatisfiable ↔ ∃ (ρ : C → ℤ) (fVal : F → ℤ → ℤ), φ.SatisfiedBy ρ fVal := Iff.rfl

/-- Satisfaction of the finite base conjunction `F ∧ ⋀_{x ∈ B} Q[x]` by `(ρ, fVal)`. -/
def UfliaProblem.BaseSatisfiedBy (φ : UfliaProblem C F) (B : IntInterval)
    (ρ : C → ℤ) (fVal : F → ℤ → ℤ) : Prop :=
  φ.ground.eval ρ fVal 0 ∧ ∀ x : ℤ, B.mem x → φ.body.eval ρ fVal x

theorem UfliaProblem.baseSatisfiedBy_iff (φ : UfliaProblem C F) (B : IntInterval)
    (ρ : C → ℤ) (fVal : F → ℤ → ℤ) :
    φ.BaseSatisfiedBy B ρ fVal ↔
      φ.ground.eval ρ fVal 0 ∧ ∀ x : ℤ, B.mem x → φ.body.eval ρ fVal x := Iff.rfl

/-- Extremal condition `Φ^s_ext(S)` (`def:reqpivot-param`, `main.tex:563-569`): for every `f`,
all `f(t), f(t') ∈ S` satisfy `t[x ← 0] = t'[x ← 0]`, and every `f(t) ∈ S` and
`f(t') ∈ 𝒯 \ S` satisfy `t'[x ← 0] ≶^{σ(f)s} t[x ← 0]`. -/
def UfliaProblem.phiExt (φ : UfliaProblem C F) (s : Sign) (S : Finset (F × LinTerm C))
    (ρ : C → ℤ) : Prop :=
  (∀ f t₁ t₂, (f, t₁) ∈ S → (f, t₂) ∈ S → t₁.eval ρ 0 = t₂.eval ρ 0) ∧
  (∀ f t t', (f, t) ∈ S → (f, t') ∈ φ.terms \ S →
    ((φ.coeffSign f).mul s).lt (t'.eval ρ 0) (t.eval ρ 0))

theorem UfliaProblem.phiExt_iff (φ : UfliaProblem C F) (s : Sign) (S : Finset (F × LinTerm C))
    (ρ : C → ℤ) :
    φ.phiExt s S ρ ↔
      (∀ f t₁ t₂, (f, t₁) ∈ S → (f, t₂) ∈ S → t₁.eval ρ 0 = t₂.eval ρ 0) ∧
      (∀ f t t', (f, t) ∈ S → (f, t') ∈ φ.terms \ S →
        ((φ.coeffSign f).mul s).lt (t'.eval ρ 0) (t.eval ρ 0)) := Iff.rfl

/-- Propagability condition `Φ_prop(S)` (`def:reqpivot-param`, `main.tex:557`, `571-577`),
using one existential variable `v_f` per function symbol `f` so all occurrences `f(t) ∈ S` of the
same symbol receive the same value (matching the prose at `main.tex:557`). -/
def UfliaProblem.phiProp (φ : UfliaProblem C F) (S : Finset (F × LinTerm C))
    (ρ : C → ℤ) : Prop :=
  ∀ (x : ℤ) (u : F × LinTerm C → ℤ), ∃ (v : F → ℤ), φ.body.evalReplaced S ρ u v x

theorem UfliaProblem.phiProp_iff (φ : UfliaProblem C F) (S : Finset (F × LinTerm C))
    (ρ : C → ℤ) :
    φ.phiProp S ρ ↔
      ∀ (x : ℤ) (u : F × LinTerm C → ℤ), ∃ (v : F → ℤ), φ.body.evalReplaced S ρ u v x := Iff.rfl

/-- Literal per-term propagability variant `Φ_prop^term(S)` (`main.tex:573-577`), introducing an
independent existential variable `v_{f(t)}` for each term `f(t) ∈ S`. -/
def UfliaProblem.phiPropPerTerm (φ : UfliaProblem C F) (S : Finset (F × LinTerm C))
    (ρ : C → ℤ) : Prop :=
  ∀ (x : ℤ) (u : F × LinTerm C → ℤ), ∃ (v : F × LinTerm C → ℤ),
    φ.body.evalReplacedPerTerm S ρ u v x

theorem UfliaProblem.phiPropPerTerm_iff (φ : UfliaProblem C F) (S : Finset (F × LinTerm C))
    (ρ : C → ℤ) :
    φ.phiPropPerTerm S ρ ↔
      ∀ (x : ℤ) (u : F × LinTerm C → ℤ), ∃ (v : F × LinTerm C → ℤ),
        φ.body.evalReplacedPerTerm S ρ u v x := Iff.rfl

theorem UfliaProblem.phiProp_implies_phiPropPerTerm (φ : UfliaProblem C F)
    {S : Finset (F × LinTerm C)} {ρ : C → ℤ} (h : φ.phiProp S ρ) :
    φ.phiPropPerTerm S ρ := by
  intro x u
  obtain ⟨v, hv⟩ := h x u
  refine ⟨fun p ↦ v p.1, ?_⟩
  exact (evalReplaced_iff_evalReplacedPerTerm (fun _ _ _ ↦ rfl)).mp hv

/-- When `S` contains at most one argument term per function symbol `f`, per-symbol and per-term
propagability coincide. -/
theorem UfliaProblem.phiProp_iff_phiPropPerTerm_of_atMostOne (φ : UfliaProblem C F)
    {S : Finset (F × LinTerm C)} {ρ : C → ℤ}
    (huniq : ∀ f t₁ t₂, (f, t₁) ∈ S → (f, t₂) ∈ S → t₁ = t₂) :
    φ.phiProp S ρ ↔ φ.phiPropPerTerm S ρ := by
  refine ⟨φ.phiProp_implies_phiPropPerTerm, fun h x u ↦ ?_⟩
  obtain ⟨v', hv'⟩ := h x u
  classical
  refine ⟨fun f ↦ if hf : ∃ t, (f, t) ∈ S then v' (f, hf.choose) else 0, ?_⟩
  refine (evalReplaced_iff_evalReplacedPerTerm ?_).mpr hv'
  intro f t ht
  have hex : ∃ t', (f, t') ∈ S := ⟨t, ht⟩
  simp only [hex, ↓reduceDIte]
  rw [huniq f hex.choose t hex.choose_spec ht]

/-- Clash condition for interval `B`, direction `s`, and subset `S`
(`def:interval-extension-formulas-param`, `main.tex:647`). -/
def UfliaProblem.clashCond (φ : UfliaProblem C F) (B : IntInterval) (s : Sign)
    (S : Finset (F × LinTerm C)) (ρ : C → ℤ) : Prop :=
  ∀ f t a, (f, t) ∈ S → a ∈ φ.ground.argsOf f →
    ((φ.coeffSign f).mul s).lt (a.eval ρ 0) (t.eval ρ (B.bound s))

theorem UfliaProblem.clashCond_iff (φ : UfliaProblem C F) (B : IntInterval) (s : Sign)
    (S : Finset (F × LinTerm C)) (ρ : C → ℤ) :
    φ.clashCond B s S ρ ↔
      ∀ f t a, (f, t) ∈ S → a ∈ φ.ground.argsOf f →
        ((φ.coeffSign f).mul s).lt (a.eval ρ 0) (t.eval ρ (B.bound s)) := Iff.rfl

/-- Interval extension formula `Ψ^s(B, S)` (`def:interval-extension-formulas-param`,
`main.tex:640-650`). -/
def UfliaProblem.psi (φ : UfliaProblem C F) (B : IntInterval) (s : Sign)
    (S : Finset (F × LinTerm C)) (ρ : C → ℤ) : Prop :=
  φ.phiExt s S ρ ∧ φ.phiProp S ρ ∧ φ.clashCond B s S ρ

theorem UfliaProblem.psi_iff (φ : UfliaProblem C F) (B : IntInterval) (s : Sign)
    (S : Finset (F × LinTerm C)) (ρ : C → ℤ) :
    φ.psi B s S ρ ↔ φ.phiExt s S ρ ∧ φ.phiProp S ρ ∧ φ.clashCond B s S ρ := Iff.rfl

/-- Literal per-term interval extension formula `Ψ^{s,term}(B, S)` using `phiPropPerTerm`. -/
def UfliaProblem.psiPerTerm (φ : UfliaProblem C F) (B : IntInterval) (s : Sign)
    (S : Finset (F × LinTerm C)) (ρ : C → ℤ) : Prop :=
  φ.phiExt s S ρ ∧ φ.phiPropPerTerm S ρ ∧ φ.clashCond B s S ρ

theorem UfliaProblem.psiPerTerm_iff (φ : UfliaProblem C F) (B : IntInterval) (s : Sign)
    (S : Finset (F × LinTerm C)) (ρ : C → ℤ) :
    φ.psiPerTerm B s S ρ ↔ φ.phiExt s S ρ ∧ φ.phiPropPerTerm S ρ ∧ φ.clashCond B s S ρ := Iff.rfl

/-- Joint `ReqPivot` condition for `φ` (sharp repair matching the proof of Theorem 3 at
`main.tex:1167-1226`): a single model `(ρ, fVal)` of `φ` simultaneously satisfies
`Φ^+_ext(S)`, `Φ_prop(S)`, `Φ^-_ext(S')`, and `Φ_prop(S')` for some `S, S' ⊆ 𝒯`. -/
def UfliaProblem.SatisfiesReqPivotJoint (φ : UfliaProblem C F) : Prop :=
  ∃ (ρ : C → ℤ) (fVal : F → ℤ → ℤ) (S S' : Finset (F × LinTerm C)),
    S ⊆ φ.terms ∧ S' ⊆ φ.terms ∧
    φ.SatisfiedBy ρ fVal ∧
    φ.phiExt .pos S ρ ∧ φ.phiProp S ρ ∧
    φ.phiExt .neg S' ρ ∧ φ.phiProp S' ρ

theorem UfliaProblem.satisfiesReqPivotJoint_iff (φ : UfliaProblem C F) :
    φ.SatisfiesReqPivotJoint ↔
      ∃ (ρ : C → ℤ) (fVal : F → ℤ → ℤ) (S S' : Finset (F × LinTerm C)),
        S ⊆ φ.terms ∧ S' ⊆ φ.terms ∧
        φ.SatisfiedBy ρ fVal ∧
        φ.phiExt .pos S ρ ∧ φ.phiProp S ρ ∧
        φ.phiExt .neg S' ρ ∧ φ.phiProp S' ρ := Iff.rfl

/-- Literal separate-satisfiability `ReqPivot` condition (`def:reqpivot-param`,
`main.tex:579-580`): each of the four formulas `Φ^+_ext(S)`, `Φ_prop(S)`, `Φ^-_ext(S')`, and
`Φ_prop(S')` is individually satisfiable. -/
def UfliaProblem.SatisfiesReqPivotSeparate (φ : UfliaProblem C F) : Prop :=
  ∃ (S S' : Finset (F × LinTerm C)),
    S ⊆ φ.terms ∧ S' ⊆ φ.terms ∧
    (∃ ρ₁, φ.phiExt .pos S ρ₁) ∧
    (∃ ρ₂, φ.phiProp S ρ₂) ∧
    (∃ ρ₃, φ.phiExt .neg S' ρ₃) ∧
    (∃ ρ₄, φ.phiProp S' ρ₄)

theorem UfliaProblem.satisfiesReqPivotSeparate_iff (φ : UfliaProblem C F) :
    φ.SatisfiesReqPivotSeparate ↔
      ∃ (S S' : Finset (F × LinTerm C)),
        S ⊆ φ.terms ∧ S' ⊆ φ.terms ∧
        (∃ ρ₁, φ.phiExt .pos S ρ₁) ∧
        (∃ ρ₂, φ.phiProp S ρ₂) ∧
        (∃ ρ₃, φ.phiExt .neg S' ρ₃) ∧
        (∃ ρ₄, φ.phiProp S' ρ₄) := Iff.rfl

end UfliaDefs

end Papers.arxiv_2602_16335
