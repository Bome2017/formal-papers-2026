module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Pighizzini, "Turn Complexity and
   Bounded Languages", arXiv:2608.24259, https://arxiv.org/abs/2608.24259, DOI:
   https://doi.org/10.4204/EPTCS.451.18. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Computable Cooper Quantifier Elimination for Presburger Arithmetic

This module provides a fully computable decision procedure for Presburger arithmetic over `ℕ`
(via Cooper's quantifier elimination over `ℤ`) together with explicit representations of
semilinear sets (`SemilinearRep`) and computable decision procedures for the turn-boundedness
sentences `φ_k` and `φ_fin` used in `Theorem \ref{theorem:decLetterBounded}`
(`main.tex:618–626`).

## Main definitions

- `LinExpr`, `QFForm`, `NatPresForm`: affine integer expressions, negation-normal quantifier-free
  Cooper formulas, and first-order Presburger formulas over `ℕ`.
- `elimExists`, `toQF`, `decideNatPres`: computable Cooper quantifier elimination and sentence
  decision procedure.
- `LinearRep`, `SemilinearRep`, `evalSemilinearRep`: explicit computable representations of linear
  and semilinear subsets of `Fin m → ℕ`.
- `decideSemilinearTurnBound`, `decideSemilinearFiniteTurns`: computable decision procedures for
  bounded-turn and finite-turn properties of explicit semilinear sets.

## Main results

- `decideNatPres_eq_true_iff`: soundness and completeness of Cooper's algorithm for all Presburger
  sentences over `ℕ`.
- `decideSemilinearTurnBound_eq_true_iff`, `decideSemilinearFiniteTurns_eq_true_iff`: soundness
  and completeness of the turn-bound decision procedures on explicit semilinear sets.
-/

public section

namespace Papers.arxiv_2608_24259

open Pointwise

/-! ### Affine integer expressions -/

/-- An affine integer expression `const + ∑ i, coeffs i * xᵢ` in `n` variables. -/
@[ext]
structure LinExpr (n : ℕ) where
  /-- Constant term. -/
  const : ℤ
  /-- Linear coefficients of the `n` variables. -/
  coeffs : Fin n → ℤ

namespace LinExpr

/-- Evaluate an affine expression at an integer assignment `ρ : Fin n → ℤ`. -/
@[expose] def eval {n : ℕ} (e : LinExpr n) (ρ : Fin n → ℤ) : ℤ :=
  e.const + ∑ i : Fin n, e.coeffs i * ρ i

/-- Constant expression `c`. -/
@[expose] def constExpr {n : ℕ} (c : ℤ) : LinExpr n :=
  ⟨c, fun _ ↦ 0⟩

/-- Variable expression `xᵢ`. -/
@[expose] def var {n : ℕ} (i : Fin n) : LinExpr n :=
  ⟨0, fun j ↦ if j = i then 1 else 0⟩

/-- Variable `x₀` in `n + 1` variables. -/
@[expose] def var0 {n : ℕ} : LinExpr (n + 1) :=
  var 0

/-- The tail of an expression in `n + 1` variables obtained by dropping variable `0`. -/
@[expose] def tail {n : ℕ} (e : LinExpr (n + 1)) : LinExpr n :=
  ⟨e.const, fun i ↦ e.coeffs i.succ⟩

/-- Embed an expression in `n` variables into `n + 1` variables (independent of `x₀`). -/
@[expose] def shift {n : ℕ} (e : LinExpr n) : LinExpr (n + 1) :=
  ⟨e.const, Fin.cons 0 e.coeffs⟩

/-- Negate an affine expression. -/
@[expose] def neg {n : ℕ} (e : LinExpr n) : LinExpr n :=
  ⟨-e.const, fun i ↦ -e.coeffs i⟩

/-- Scale an affine expression by an integer `k`. -/
@[expose] def scale {n : ℕ} (k : ℤ) (e : LinExpr n) : LinExpr n :=
  ⟨k * e.const, fun i ↦ k * e.coeffs i⟩

/-- Add two affine expressions. -/
@[expose] def add {n : ℕ} (e₁ e₂ : LinExpr n) : LinExpr n :=
  ⟨e₁.const + e₂.const, fun i ↦ e₁.coeffs i + e₂.coeffs i⟩

/-- Subtract two affine expressions. -/
@[expose] def sub {n : ℕ} (e₁ e₂ : LinExpr n) : LinExpr n :=
  ⟨e₁.const - e₂.const, fun i ↦ e₁.coeffs i - e₂.coeffs i⟩

/-- Add an integer constant `c` to an affine expression. -/
@[expose] def addConst {n : ℕ} (e : LinExpr n) (c : ℤ) : LinExpr n :=
  ⟨e.const + c, e.coeffs⟩

/-- Substitute `t : LinExpr n` for variable `0` in `e : LinExpr (n + 1)`. -/
@[expose] def subst0 {n : ℕ} (e : LinExpr (n + 1)) (t : LinExpr n) : LinExpr n :=
  ⟨e.const + e.coeffs 0 * t.const, fun i ↦ e.coeffs i.succ + e.coeffs 0 * t.coeffs i⟩

/-- Reindex variables along `f : Fin m → Fin n`. -/
@[expose] def rename {m n : ℕ} (f : Fin m → Fin n) (e : LinExpr m) : LinExpr n :=
  ⟨e.const, fun j ↦ ∑ i : Fin m, if f i = j then e.coeffs i else 0⟩

@[simp] theorem eval_constExpr {n : ℕ} (c : ℤ) (ρ : Fin n → ℤ) :
    (constExpr c).eval ρ = c := by
  simp [eval, constExpr]

@[simp] theorem eval_var {n : ℕ} (i : Fin n) (ρ : Fin n → ℤ) :
    (var i).eval ρ = ρ i := by
  simp [eval, var]

@[simp] theorem eval_var0 {n : ℕ} (x : ℤ) (ρ : Fin n → ℤ) :
    var0.eval (Fin.cons x ρ) = x := by
  simp [var0]

theorem eval_cons {n : ℕ} (e : LinExpr (n + 1)) (x : ℤ) (ρ : Fin n → ℤ) :
    e.eval (Fin.cons x ρ) = e.coeffs 0 * x + e.tail.eval ρ := by
  simp only [eval, tail, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

@[simp] theorem eval_shift {n : ℕ} (e : LinExpr n) (x : ℤ) (ρ : Fin n → ℤ) :
    e.shift.eval (Fin.cons x ρ) = e.eval ρ := by
  simp [eval, shift, Fin.sum_univ_succ]

@[simp] theorem eval_neg {n : ℕ} (e : LinExpr n) (ρ : Fin n → ℤ) :
    e.neg.eval ρ = -e.eval ρ := by
  simp [eval, neg, Finset.sum_neg_distrib]
  ring

@[simp] theorem eval_scale {n : ℕ} (k : ℤ) (e : LinExpr n) (ρ : Fin n → ℤ) :
    (e.scale k).eval ρ = k * e.eval ρ := by
  simp only [eval, scale, mul_assoc, ← Finset.mul_sum, mul_add]

@[simp] theorem eval_add {n : ℕ} (e₁ e₂ : LinExpr n) (ρ : Fin n → ℤ) :
    (e₁.add e₂).eval ρ = e₁.eval ρ + e₂.eval ρ := by
  simp only [eval, add, add_mul, Finset.sum_add_distrib]
  ring

@[simp] theorem eval_sub {n : ℕ} (e₁ e₂ : LinExpr n) (ρ : Fin n → ℤ) :
    (e₁.sub e₂).eval ρ = e₁.eval ρ - e₂.eval ρ := by
  simp only [eval, sub, sub_mul, Finset.sum_sub_distrib]
  ring

@[simp] theorem eval_addConst {n : ℕ} (e : LinExpr n) (c : ℤ) (ρ : Fin n → ℤ) :
    (e.addConst c).eval ρ = e.eval ρ + c := by
  simp only [eval, addConst]
  ring

@[simp] theorem eval_subst0 {n : ℕ} (e : LinExpr (n + 1)) (t : LinExpr n) (ρ : Fin n → ℤ) :
    (e.subst0 t).eval ρ = e.eval (Fin.cons (t.eval ρ) ρ) := by
  rw [eval_cons]
  simp only [eval, subst0, tail, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  ring

theorem eval_rename {m n : ℕ} (f : Fin m → Fin n) (e : LinExpr m) (ρ : Fin n → ℤ) :
    (e.rename f).eval ρ = e.eval (ρ ∘ f) := by
  simp only [eval, rename, Function.comp_apply]
  congr 1
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

end LinExpr

/-! ### Negation-normal quantifier-free Cooper formulas -/

/-- A negation-normal quantifier-free Presburger formula over `ℤ` in `n` variables, built from
strict inequalities `0 < e` and positive divisibilities `d ∣ e`. -/
inductive QFForm (n : ℕ) where
  /-- Logical truth. -/
  | tt : QFForm n
  /-- Logical falsity. -/
  | ff : QFForm n
  /-- Strict positivity `0 < e`. -/
  | lt (e : LinExpr n) : QFForm n
  /-- Divisibility `(d : ℤ) ∣ e` with `0 < d`. -/
  | dvd (d : ℕ) (hd : 0 < d) (e : LinExpr n) : QFForm n
  /-- Conjunction. -/
  | and (φ ψ : QFForm n) : QFForm n
  /-- Disjunction. -/
  | or (φ ψ : QFForm n) : QFForm n

namespace QFForm

/-- Semantics of a quantifier-free Cooper formula at `ρ : Fin n → ℤ`. -/
@[expose] def eval {n : ℕ} : QFForm n → (Fin n → ℤ) → Prop
  | .tt, _ => True
  | .ff, _ => False
  | .lt e, ρ => 0 < e.eval ρ
  | .dvd d _ e, ρ => (d : ℤ) ∣ e.eval ρ
  | .and φ ψ, ρ => φ.eval ρ ∧ ψ.eval ρ
  | .or φ ψ, ρ => φ.eval ρ ∨ ψ.eval ρ

/-- Computable finite disjunction of a list of formulas. -/
@[expose] def bigOr {n : ℕ} : List (QFForm n) → QFForm n
  | [] => .ff
  | φ :: fs => .or φ (bigOr fs)

/-- Computable finite conjunction of a list of formulas. -/
@[expose] def bigAnd {n : ℕ} : List (QFForm n) → QFForm n
  | [] => .tt
  | φ :: fs => .and φ (bigAnd fs)

theorem eval_bigOr {n : ℕ} (fs : List (QFForm n)) (ρ : Fin n → ℤ) :
    (bigOr fs).eval ρ ↔ ∃ φ ∈ fs, φ.eval ρ := by
  induction fs with
  | nil => simp [bigOr, eval]
  | cons φ fs ih =>
    simp only [bigOr, eval, ih, List.mem_cons, exists_eq_or_imp]

theorem eval_bigAnd {n : ℕ} (fs : List (QFForm n)) (ρ : Fin n → ℤ) :
    (bigAnd fs).eval ρ ↔ ∀ φ ∈ fs, φ.eval ρ := by
  induction fs with
  | nil => simp [bigAnd, eval]
  | cons φ fs ih =>
    simp only [bigAnd, eval, ih, List.mem_cons, forall_eq_or_imp]

/-- Push negation into atoms, maintaining negation-normal form. -/
@[expose] def neg {n : ℕ} : QFForm n → QFForm n
  | .tt => .ff
  | .ff => .tt
  | .lt e => .lt (e.neg.addConst 1)
  | .dvd d hd e =>
      bigOr ((List.range (d - 1)).map fun r : ℕ ↦ .dvd d hd (e.addConst ((r : ℤ) + 1)))
  | .and φ ψ => .or φ.neg ψ.neg
  | .or φ ψ => .and φ.neg ψ.neg

private lemma not_dvd_iff_exists_add_dvd {d : ℕ} (hd : 0 < d) (x : ℤ) :
    ¬ ((d : ℤ) ∣ x) ↔ ∃ r ∈ List.range (d - 1), (d : ℤ) ∣ (x + ((r : ℤ) + 1)) := by
  have hdZ : (0 : ℤ) < d := Int.natCast_pos.2 hd
  constructor
  · intro hndvd
    have hmod_ne : x % (d : ℤ) ≠ 0 := fun h ↦ hndvd (Int.dvd_of_emod_eq_zero h)
    have hmod_nonneg : 0 ≤ x % (d : ℤ) := Int.emod_nonneg x (ne_of_gt hdZ)
    have hmod_lt : x % (d : ℤ) < d := Int.emod_lt_of_pos x hdZ
    have hmod_pos : 1 ≤ x % (d : ℤ) := by omega
    let rZ : ℤ := (d : ℤ) - x % (d : ℤ) - 1
    have hrZ_nonneg : 0 ≤ rZ := by omega
    refine ⟨rZ.toNat, List.mem_range.2 (by omega), ?_⟩
    have hcast : ((rZ.toNat : ℤ) + 1) = (d : ℤ) - x % (d : ℤ) := by omega
    rw [hcast]
    refine ⟨x / (d : ℤ) + 1, ?_⟩
    have hdiv := Int.emod_add_mul_ediv x (d : ℤ)
    linarith
  · rintro ⟨r, hr, hdvd⟩ hdvdx
    rw [List.mem_range] at hr
    have hdvdr : (d : ℤ) ∣ ((r : ℤ) + 1) := (Int.dvd_add_right hdvdx).1 hdvd
    have hpos : (0 : ℤ) < ((r : ℤ) + 1) := by omega
    have hle : (d : ℤ) ≤ ((r : ℤ) + 1) := Int.le_of_dvd hpos hdvdr
    omega

/-- Negation preserves semantics. -/
theorem eval_neg {n : ℕ} (φ : QFForm n) (ρ : Fin n → ℤ) :
    φ.neg.eval ρ ↔ ¬ φ.eval ρ := by
  induction φ with
  | tt => simp [neg, eval]
  | ff => simp [neg, eval]
  | lt e =>
    simp only [neg, eval, LinExpr.eval_addConst, LinExpr.eval_neg]
    omega
  | dvd d hd e =>
    simp only [neg, eval_bigOr, List.mem_map, eval]
    rw [not_dvd_iff_exists_add_dvd hd]
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, h⟩
      exact ⟨r, hr, by simpa [eval, LinExpr.eval_addConst] using h⟩
    · rintro ⟨r, hr, h⟩
      exact ⟨_, ⟨r, hr, rfl⟩, by simpa [eval, LinExpr.eval_addConst] using h⟩
  | and φ ψ ihφ ihψ =>
    simp only [neg, eval, ihφ, ihψ, not_and_or]
  | or φ ψ ihφ ihψ =>
    simp only [neg, eval, ihφ, ihψ, not_or]

/-- Substitute `t : LinExpr n` for variable `0` in a formula in `n + 1` variables. -/
@[expose] def subst0 {n : ℕ} : QFForm (n + 1) → LinExpr n → QFForm n
  | .tt, _ => .tt
  | .ff, _ => .ff
  | .lt e, t => .lt (e.subst0 t)
  | .dvd d hd e, t => .dvd d hd (e.subst0 t)
  | .and φ ψ, t => .and (φ.subst0 t) (ψ.subst0 t)
  | .or φ ψ, t => .or (φ.subst0 t) (ψ.subst0 t)

theorem eval_subst0 {n : ℕ} (φ : QFForm (n + 1)) (t : LinExpr n) (ρ : Fin n → ℤ) :
    (φ.subst0 t).eval ρ ↔ φ.eval (Fin.cons (t.eval ρ) ρ) := by
  induction φ with
  | tt => rfl
  | ff => rfl
  | lt e => simp [subst0, eval]
  | dvd d hd e => simp [subst0, eval]
  | and φ ψ ihφ ihψ => simp [subst0, eval, ihφ, ihψ]
  | or φ ψ ihφ ihψ => simp [subst0, eval, ihφ, ihψ]

/-- Computable Boolean evaluator for closed (`0`-variable) quantifier-free Cooper formulas. -/
@[expose] def evalBool0 : QFForm 0 → Bool
  | .tt => true
  | .ff => false
  | .lt e => decide (0 < e.const)
  | .dvd d _ e => decide ((d : ℤ) ∣ e.const)
  | .and φ ψ => φ.evalBool0 && ψ.evalBool0
  | .or φ ψ => φ.evalBool0 || ψ.evalBool0

theorem evalBool0_eq_true_iff (φ : QFForm 0) :
    φ.evalBool0 = true ↔ φ.eval Fin.elim0 := by
  induction φ with
  | tt => simp [evalBool0, eval]
  | ff => simp [evalBool0, eval]
  | lt e => simp [evalBool0, eval, LinExpr.eval]
  | dvd d hd e => simp [evalBool0, eval, LinExpr.eval]
  | and φ ψ ihφ ihψ => simp [evalBool0, eval, ihφ, ihψ]
  | or φ ψ ihφ ihψ => simp [evalBool0, eval, ihφ, ihψ]

/-! ### Cooper's quantifier elimination for a single existential variable `x₀` -/

/-- LCM of the absolute values of all nonzero `x₀`-coefficients in `φ`. -/
@[expose] def coeffLcm {n : ℕ} : QFForm (n + 1) → ℕ
  | .tt | .ff => 1
  | .lt e => if e.coeffs 0 = 0 then 1 else (e.coeffs 0).natAbs
  | .dvd _ _ e => if e.coeffs 0 = 0 then 1 else (e.coeffs 0).natAbs
  | .and φ ψ | .or φ ψ => Nat.lcm (coeffLcm φ) (coeffLcm ψ)

theorem coeffLcm_pos {n : ℕ} (φ : QFForm (n + 1)) : 0 < coeffLcm φ := by
  induction φ with
  | tt => simp [coeffLcm]
  | ff => simp [coeffLcm]
  | lt e =>
    unfold coeffLcm
    split_ifs with h
    · omega
    · exact Int.natAbs_pos.2 h
  | dvd _ _ e =>
    unfold coeffLcm
    split_ifs with h
    · omega
    · exact Int.natAbs_pos.2 h
  | and φ ψ ihφ ihψ => exact Nat.lcm_pos ihφ ihψ
  | or φ ψ ihφ ihψ => exact Nat.lcm_pos ihφ ihψ

/-- Predicate asserting that every nonzero `x₀`-coefficient in `φ` divides `M`. -/
def CoeffsDvd {n : ℕ} (M : ℕ) : QFForm (n + 1) → Prop
  | .tt | .ff => True
  | .lt e => e.coeffs 0 ≠ 0 → (e.coeffs 0).natAbs ∣ M
  | .dvd _ _ e => e.coeffs 0 ≠ 0 → (e.coeffs 0).natAbs ∣ M
  | .and φ ψ | .or φ ψ => CoeffsDvd M φ ∧ CoeffsDvd M ψ

private lemma coeffsDvd_of_dvd {n : ℕ} {M₁ M₂ : ℕ} (hdvd : M₁ ∣ M₂) {φ : QFForm (n + 1)}
    (h : CoeffsDvd M₁ φ) : CoeffsDvd M₂ φ := by
  induction φ with
  | tt | ff => trivial
  | lt e => exact fun hne ↦ (h hne).trans hdvd
  | dvd _ _ e => exact fun hne ↦ (h hne).trans hdvd
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | or _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

private lemma coeffsDvd_coeffLcm {n : ℕ} (φ : QFForm (n + 1)) :
    CoeffsDvd (coeffLcm φ) φ := by
  induction φ with
  | tt | ff => trivial
  | lt e =>
    intro hne
    simp [coeffLcm, hne]
  | dvd _ _ e =>
    intro hne
    simp [coeffLcm, hne]
  | and φ ψ ihφ ihψ =>
    exact ⟨coeffsDvd_of_dvd (Nat.dvd_lcm_left _ _) ihφ,
      coeffsDvd_of_dvd (Nat.dvd_lcm_right _ _) ihψ⟩
  | or φ ψ ihφ ihψ =>
    exact ⟨coeffsDvd_of_dvd (Nat.dvd_lcm_left _ _) ihφ,
      coeffsDvd_of_dvd (Nat.dvd_lcm_right _ _) ihψ⟩

/-- Unitize `x₀`-coefficients by substituting `y = M * x₀` (so every `x₀` coefficient becomes `0`,
`1`, or `-1` in `lt` and `0` or `1` in `dvd`). -/
@[expose] def scaleVar0 {n : ℕ} (M : ℕ) (hM : 0 < M) : QFForm (n + 1) → QFForm (n + 1)
  | .tt => .tt
  | .ff => .ff
  | .lt e =>
      let c := e.coeffs 0
      if c = 0 then .lt e
      else
        let k : ℕ := M / c.natAbs
        let sgn : ℤ := if 0 < c then 1 else -1
        .lt ⟨(k : ℤ) * e.const, Fin.cons sgn (fun i ↦ (k : ℤ) * e.coeffs i.succ)⟩
  | .dvd d hd e =>
      let c := e.coeffs 0
      if c = 0 then .dvd d hd e
      else
        let k : ℕ := M / c.natAbs
        if hpos : 0 < k then
          let mult : ℤ := if 0 < c then (k : ℤ) else -(k : ℤ)
          .dvd (k * d) (Nat.mul_pos hpos hd)
            ⟨mult * e.const, Fin.cons 1 (fun i ↦ mult * e.coeffs i.succ)⟩
        else .dvd d hd e
  | .and φ ψ => .and (scaleVar0 M hM φ) (scaleVar0 M hM ψ)
  | .or φ ψ => .or (scaleVar0 M hM φ) (scaleVar0 M hM ψ)

/-- Predicate asserting that every `lt` atom has `x₀`-coefficient in `{0, 1, -1}` and every `dvd`
atom has `x₀`-coefficient in `{0, 1}`. -/
def IsUnitized {n : ℕ} : QFForm (n + 1) → Prop
  | .tt | .ff => True
  | .lt e => e.coeffs 0 = 0 ∨ e.coeffs 0 = 1 ∨ e.coeffs 0 = -1
  | .dvd _ _ e => e.coeffs 0 = 0 ∨ e.coeffs 0 = 1
  | .and φ ψ | .or φ ψ => IsUnitized φ ∧ IsUnitized ψ

private lemma isUnitized_scaleVar0 {n : ℕ} (M : ℕ) (hM : 0 < M) (φ : QFForm (n + 1))
    (hdiv : CoeffsDvd M φ) : IsUnitized (scaleVar0 M hM φ) := by
  induction φ with
  | tt | ff => trivial
  | lt e =>
    unfold scaleVar0
    dsimp only
    split_ifs with h0 hpos
    · exact Or.inl h0
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  | dvd d hd e =>
    unfold scaleVar0
    dsimp only
    by_cases h0 : e.coeffs 0 = 0
    · simp [h0, IsUnitized]
    · have hdvd : (e.coeffs 0).natAbs ∣ M := hdiv h0
      have hkpos : 0 < M / (e.coeffs 0).natAbs :=
        Nat.div_pos (Nat.le_of_dvd hM hdvd) (Int.natAbs_pos.2 h0)
      simp [h0, hkpos, IsUnitized]
  | and φ ψ ihφ ihψ => exact ⟨ihφ hdiv.1, ihψ hdiv.2⟩
  | or φ ψ ihφ ihψ => exact ⟨ihφ hdiv.1, ihψ hdiv.2⟩

private lemma eval_scaleVar0 {n : ℕ} (M : ℕ) (hM : 0 < M) (φ : QFForm (n + 1))
    (hdiv : CoeffsDvd M φ) (x : ℤ) (ρ : Fin n → ℤ) :
    (scaleVar0 M hM φ).eval (Fin.cons ((M : ℤ) * x) ρ) ↔ φ.eval (Fin.cons x ρ) := by
  induction φ with
  | tt | ff => rfl
  | lt e =>
    unfold scaleVar0
    dsimp only
    by_cases h0 : e.coeffs 0 = 0
    · simp only [h0, ↓reduceIte, eval, LinExpr.eval_cons, zero_mul, zero_add]
    · have hdvd : (e.coeffs 0).natAbs ∣ M := hdiv h0
      have hkpos : 0 < M / (e.coeffs 0).natAbs :=
        Nat.div_pos (Nat.le_of_dvd hM hdvd) (Int.natAbs_pos.2 h0)
      have hkM : (M / (e.coeffs 0).natAbs) * (e.coeffs 0).natAbs = M :=
        Nat.div_mul_cancel hdvd
      have hkZ : (0 : ℤ) < (M / (e.coeffs 0).natAbs : ℕ) := Int.natCast_pos.2 hkpos
      simp only [h0, ↓reduceIte, eval, LinExpr.eval_cons, Fin.cons_zero]
      have htail : (LinExpr.tail
          ⟨↑(M / (e.coeffs 0).natAbs) * e.const,
            Fin.cons (if 0 < e.coeffs 0 then 1 else -1)
              fun i ↦ ↑(M / (e.coeffs 0).natAbs) * e.coeffs i.succ⟩).eval ρ =
          (M / (e.coeffs 0).natAbs : ℕ) * e.tail.eval ρ := by
        simp only [LinExpr.tail, LinExpr.eval, Fin.cons_succ, mul_assoc, ← Finset.mul_sum,
          mul_add]
      rw [htail]
      split_ifs with hpos
      · have hc : ((e.coeffs 0).natAbs : ℤ) = e.coeffs 0 := Int.natAbs_of_nonneg (le_of_lt hpos)
        have hmul : (M : ℤ) = (M / (e.coeffs 0).natAbs : ℕ) * e.coeffs 0 := by
          rw [← hc]; exact_mod_cast hkM.symm
        have hlin : 1 * ((M : ℤ) * x) + ↑(M / (e.coeffs 0).natAbs) * e.tail.eval ρ =
            ↑(M / (e.coeffs 0).natAbs) * (e.coeffs 0 * x + e.tail.eval ρ) := by
          rw [hmul]; ring
        rw [hlin]
        exact mul_pos_iff_of_pos_left hkZ
      · have hneg : e.coeffs 0 < 0 := lt_of_le_of_ne (not_lt.1 hpos) h0
        have hc : ((e.coeffs 0).natAbs : ℤ) = -e.coeffs 0 :=
          Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)
        have hmul : (M : ℤ) = -(M / (e.coeffs 0).natAbs : ℕ) * e.coeffs 0 := by
          have : (M : ℤ) = (M / (e.coeffs 0).natAbs : ℕ) * ((e.coeffs 0).natAbs : ℤ) := by
            exact_mod_cast hkM.symm
          rw [this, hc]; ring
        have hlin : -1 * ((M : ℤ) * x) + ↑(M / (e.coeffs 0).natAbs) * e.tail.eval ρ =
            ↑(M / (e.coeffs 0).natAbs) * (e.coeffs 0 * x + e.tail.eval ρ) := by
          rw [hmul]; ring
        rw [hlin]
        exact mul_pos_iff_of_pos_left hkZ
  | dvd d hd e =>
    unfold scaleVar0
    dsimp only
    by_cases h0 : e.coeffs 0 = 0
    · simp only [h0, ↓reduceIte, eval, LinExpr.eval_cons, zero_mul, zero_add]
    · have hdvd : (e.coeffs 0).natAbs ∣ M := hdiv h0
      have hkpos : 0 < M / (e.coeffs 0).natAbs :=
        Nat.div_pos (Nat.le_of_dvd hM hdvd) (Int.natAbs_pos.2 h0)
      have hkM : (M / (e.coeffs 0).natAbs) * (e.coeffs 0).natAbs = M :=
        Nat.div_mul_cancel hdvd
      have hkZ_ne : ((M / (e.coeffs 0).natAbs : ℕ) : ℤ) ≠ 0 :=
        ne_of_gt (Int.natCast_pos.2 hkpos)
      simp only [h0, ↓reduceIte, hkpos, ↓reduceDIte, eval, LinExpr.eval_cons, Fin.cons_zero]
      have htail : ∀ (mult : ℤ), (LinExpr.tail
          ⟨mult * e.const, Fin.cons 1 fun i ↦ mult * e.coeffs i.succ⟩).eval ρ =
          mult * e.tail.eval ρ := by
        intro mult
        simp only [LinExpr.tail, LinExpr.eval, Fin.cons_succ, mul_assoc, ← Finset.mul_sum,
          mul_add]
      rw [htail]
      split_ifs with hpos
      · have hc : ((e.coeffs 0).natAbs : ℤ) = e.coeffs 0 := Int.natAbs_of_nonneg (le_of_lt hpos)
        have hmul : (M : ℤ) = (M / (e.coeffs 0).natAbs : ℕ) * e.coeffs 0 := by
          rw [← hc]; exact_mod_cast hkM.symm
        have hlin : 1 * ((M : ℤ) * x) + ↑(M / (e.coeffs 0).natAbs) * e.tail.eval ρ =
            ↑(M / (e.coeffs 0).natAbs) * (e.coeffs 0 * x + e.tail.eval ρ) := by
          rw [hmul]; ring
        rw [hlin, Nat.cast_mul]
        exact mul_dvd_mul_iff_left hkZ_ne
      · have hneg : e.coeffs 0 < 0 := lt_of_le_of_ne (not_lt.1 hpos) h0
        have hc : ((e.coeffs 0).natAbs : ℤ) = -e.coeffs 0 :=
          Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)
        have hmul : (M : ℤ) = -(M / (e.coeffs 0).natAbs : ℕ) * e.coeffs 0 := by
          have : (M : ℤ) = (M / (e.coeffs 0).natAbs : ℕ) * ((e.coeffs 0).natAbs : ℤ) := by
            exact_mod_cast hkM.symm
          rw [this, hc]; ring
        have hlin : 1 * ((M : ℤ) * x) + -↑(M / (e.coeffs 0).natAbs) * e.tail.eval ρ =
            -(↑(M / (e.coeffs 0).natAbs) * (e.coeffs 0 * x + e.tail.eval ρ)) := by
          rw [hmul]; ring
        rw [hlin, dvd_neg, Nat.cast_mul]
        exact mul_dvd_mul_iff_left hkZ_ne
  | and φ ψ ihφ ihψ =>
    simp only [scaleVar0, eval, ihφ hdiv.1, ihψ hdiv.2]
  | or φ ψ ihφ ihψ =>
    simp only [scaleVar0, eval, ihφ hdiv.1, ihψ hdiv.2]

/-- LCM of all divisibility moduli `d` appearing in `dvd` atoms of `ψ`. -/
@[expose] def dvdLcm {n : ℕ} : QFForm (n + 1) → ℕ
  | .tt | .ff | .lt _ => 1
  | .dvd d _ _ => d
  | .and φ ψ | .or φ ψ => Nat.lcm (dvdLcm φ) (dvdLcm ψ)

theorem dvdLcm_pos {n : ℕ} (ψ : QFForm (n + 1)) : 0 < dvdLcm ψ := by
  induction ψ with
  | tt | ff | lt _ => simp [dvdLcm]
  | dvd d hd _ => exact hd
  | and φ ψ ihφ ihψ => exact Nat.lcm_pos ihφ ihψ
  | or φ ψ ihφ ihψ => exact Nat.lcm_pos ihφ ihψ

/-- The `y → -∞` limit formula `ψ_{-∞}` of a unitized formula `ψ`. -/
@[expose] def minusInf {n : ℕ} : QFForm (n + 1) → QFForm (n + 1)
  | .tt => .tt
  | .ff => .ff
  | .lt e =>
      if e.coeffs 0 = 1 then .ff
      else if e.coeffs 0 = -1 then .tt
      else .lt e
  | .dvd d hd e => .dvd d hd e
  | .and φ ψ => .and (minusInf φ) (minusInf ψ)
  | .or φ ψ => .or (minusInf φ) (minusInf ψ)

/-- Collect all lower-bound expressions `-e.tail` from `0 < y + e.tail` atoms in `ψ`. -/
@[expose] def lowerBounds {n : ℕ} : QFForm (n + 1) → List (LinExpr n)
  | .tt | .ff | .dvd _ _ _ => []
  | .lt e => if e.coeffs 0 = 1 then [e.tail.neg] else []
  | .and φ ψ | .or φ ψ => lowerBounds φ ++ lowerBounds ψ

/-- Collect all bound expressions (both lower and upper) for `y` in `ψ` (used only in proofs). -/
private def allBoundVals {n : ℕ} (ρ : Fin n → ℤ) : QFForm (n + 1) → List ℤ
  | .tt | .ff | .dvd _ _ _ => []
  | .lt e =>
      if e.coeffs 0 = 1 then [-e.tail.eval ρ]
      else if e.coeffs 0 = -1 then [e.tail.eval ρ]
      else []
  | .and φ ψ | .or φ ψ => allBoundVals ρ φ ++ allBoundVals ρ ψ

private lemma eval_minusInf_of_modEq {n : ℕ} {D : ℕ} (ψ : QFForm (n + 1))
    (hD : dvdLcm ψ ∣ D) (hU : IsUnitized ψ) {y₁ y₂ : ℤ} (hmod : y₁ ≡ y₂ [ZMOD (D : ℤ)])
    (ρ : Fin n → ℤ) :
    (minusInf ψ).eval (Fin.cons y₁ ρ) ↔ (minusInf ψ).eval (Fin.cons y₂ ρ) := by
  induction ψ with
  | tt | ff => rfl
  | lt e =>
    unfold minusInf
    rcases hU with h0 | h1 | hm1
    · simp only [h0, show (0 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ -1 by decide, ↓reduceIte,
        eval, LinExpr.eval_cons, zero_mul]
    · simp [h1, eval]
    · simp [hm1, eval]
  | dvd d hd e =>
    simp only [minusInf, eval, LinExpr.eval_cons]
    rcases hU with h0 | h1
    · simp [h0]
    · rw [h1, one_mul, one_mul]
      have hdD : (d : ℤ) ∣ (D : ℤ) := Int.ofNat_dvd.2 hD
      have hmod' : y₁ ≡ y₂ [ZMOD (d : ℤ)] := Int.ModEq.of_dvd hdD hmod
      have hsub : (d : ℤ) ∣ (y₁ - y₂) := hmod'.symm.dvd
      constructor
      · intro h1'
        have hdiff : y₂ + e.tail.eval ρ = (y₁ + e.tail.eval ρ) - (y₁ - y₂) := by ring
        rw [hdiff]
        exact dvd_sub h1' hsub
      · intro h2'
        have hsum : y₁ + e.tail.eval ρ = (y₂ + e.tail.eval ρ) + (y₁ - y₂) := by ring
        rw [hsum]
        exact dvd_add h2' hsub
  | and φ ψ ihφ ihψ =>
    simp only [minusInf, eval]
    exact and_congr
      (ihφ ((Nat.dvd_lcm_left _ _).trans hD) hU.1)
      (ihψ ((Nat.dvd_lcm_right _ _).trans hD) hU.2)
  | or φ ψ ihφ ihψ =>
    simp only [minusInf, eval]
    exact or_congr
      (ihφ ((Nat.dvd_lcm_left _ _).trans hD) hU.1)
      (ihψ ((Nat.dvd_lcm_right _ _).trans hD) hU.2)

private lemma eval_eq_minusInf_of_small {n : ℕ} (ψ : QFForm (n + 1)) (hU : IsUnitized ψ)
    (ρ : Fin n → ℤ) {y : ℤ} (hsmall : ∀ b ∈ allBoundVals ρ ψ, y < b) :
    ψ.eval (Fin.cons y ρ) ↔ (minusInf ψ).eval (Fin.cons y ρ) := by
  induction ψ with
  | tt | ff => rfl
  | lt e =>
    unfold minusInf
    rcases hU with h0 | h1 | hm1
    · simp [h0]
    · simp only [h1, ↓reduceIte, eval, LinExpr.eval_cons, one_mul]
      have hb : y < -e.tail.eval ρ := hsmall _ (by simp [allBoundVals, h1])
      exact ⟨fun hlt ↦ by omega, False.elim⟩
    · simp only [hm1, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, eval, LinExpr.eval_cons]
      have hb : y < e.tail.eval ρ := hsmall _ (by simp [allBoundVals, hm1])
      exact ⟨fun _ ↦ trivial, fun _ ↦ by omega⟩
  | dvd d hd e => rfl
  | and φ ψ ihφ ihψ =>
    simp only [minusInf, eval]
    exact and_congr
      (ihφ hU.1 fun b hb ↦ hsmall b (List.mem_append_left _ hb))
      (ihψ hU.2 fun b hb ↦ hsmall b (List.mem_append_right _ hb))
  | or φ ψ ihφ ihψ =>
    simp only [minusInf, eval]
    exact or_congr
      (ihφ hU.1 fun b hb ↦ hsmall b (List.mem_append_left _ hb))
      (ihψ hU.2 fun b hb ↦ hsmall b (List.mem_append_right _ hb))

private lemma exists_lt_all (l : List ℤ) : ∃ B : ℤ, ∀ b ∈ l, B < b := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    rcases ih with ⟨B, hB⟩
    refine ⟨min (x - 1) B, fun b hb ↦ ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact lt_of_le_of_lt (min_le_left _ _) (by omega)
    · exact lt_of_le_of_lt (min_le_right _ _) (hB b hb)

private lemma eval_shift_down {n : ℕ} {D : ℕ} (ψ : QFForm (n + 1))
    (hD : dvdLcm ψ ∣ D) (hU : IsUnitized ψ) (ρ : Fin n → ℤ) {y : ℤ}
    (hDpos : 0 < D)
    (hno : ∀ b ∈ lowerBounds ψ, ¬ (y - D ≤ b.eval ρ ∧ b.eval ρ < y))
    (hy : ψ.eval (Fin.cons y ρ)) :
    ψ.eval (Fin.cons (y - D) ρ) := by
  induction ψ with
  | tt => trivial
  | ff => exact hy
  | lt e =>
    simp only [eval, LinExpr.eval_cons] at hy ⊢
    rcases hU with h0 | h1 | hm1
    · simpa [h0] using hy
    · rw [h1, one_mul] at hy ⊢
      have hmem : e.tail.neg ∈ lowerBounds (.lt e) := by simp [lowerBounds, h1]
      have hnot := hno _ hmem
      simp only [LinExpr.eval_neg] at hnot
      omega
    · rw [hm1] at hy ⊢
      omega
  | dvd d hd e =>
    simp only [eval, LinExpr.eval_cons] at hy ⊢
    rcases hU with h0 | h1
    · simpa [h0] using hy
    · rw [h1, one_mul] at hy ⊢
      have hdD : (d : ℤ) ∣ (D : ℤ) := Int.ofNat_dvd.2 hD
      have heq : y - (D : ℤ) + e.tail.eval ρ = (y + e.tail.eval ρ) - (D : ℤ) := by ring
      rw [heq]
      exact dvd_sub hy hdD
  | and φ ψ ihφ ihψ =>
    refine ⟨ihφ ((Nat.dvd_lcm_left _ _).trans hD) hU.1
      (fun b hb ↦ hno b (List.mem_append_left _ hb)) hy.1,
      ihψ ((Nat.dvd_lcm_right _ _).trans hD) hU.2
      (fun b hb ↦ hno b (List.mem_append_right _ hb)) hy.2⟩
  | or φ ψ ihφ ihψ =>
    rcases hy with hy | hy
    · exact Or.inl (ihφ ((Nat.dvd_lcm_left _ _).trans hD) hU.1
        (fun b hb ↦ hno b (List.mem_append_left _ hb)) hy)
    · exact Or.inr (ihψ ((Nat.dvd_lcm_right _ _).trans hD) hU.2
        (fun b hb ↦ hno b (List.mem_append_right _ hb)) hy)

/-- Cooper's quantifier-elimination step on a unitized formula `ψ : QFForm (n + 1)`. -/
@[expose] def cooperElim {n : ℕ} (ψ : QFForm (n + 1)) : QFForm n :=
  let D := dvdLcm ψ
  let infPart := bigOr ((List.range D).map fun j : ℕ ↦
    (minusInf ψ).subst0 (LinExpr.constExpr ((j : ℤ) + 1)))
  let bndPart := bigOr ((lowerBounds ψ).map fun b ↦
    bigOr ((List.range D).map fun j : ℕ ↦
      ψ.subst0 (b.addConst ((j : ℤ) + 1))))
  .or infPart bndPart

/-- Cooper's Theorem: for any unitized formula `ψ`, `cooperElim ψ` is equivalent to `∃ y, ψ(y)`. -/
theorem eval_cooperElim {n : ℕ} (ψ : QFForm (n + 1)) (hU : IsUnitized ψ) (ρ : Fin n → ℤ) :
    (cooperElim ψ).eval ρ ↔ ∃ y : ℤ, ψ.eval (Fin.cons y ρ) := by
  set D := dvdLcm ψ
  have hDpos : 0 < D := dvdLcm_pos ψ
  have hDZ : (0 : ℤ) < D := Int.natCast_pos.2 hDpos
  constructor
  · intro h
    unfold cooperElim at h
    rcases h with hinf | hbnd
    · rw [eval_bigOr] at hinf
      rcases hinf with ⟨_, hmem, hj_eval⟩
      rcases List.mem_map.1 hmem with ⟨j, _, rfl⟩
      rw [eval_subst0, LinExpr.eval_constExpr] at hj_eval
      rcases exists_lt_all (allBoundVals ρ ψ) with ⟨B, hB⟩
      let K : ℕ := (((j : ℤ) + 1) - B).toNat + 1
      let y : ℤ := ((j : ℤ) + 1) - (K : ℤ) * (D : ℤ)
      have hy_lt : y < B := by
        have hKD : (K : ℤ) ≤ (K : ℤ) * (D : ℤ) :=
          le_mul_of_one_le_right (Int.natCast_nonneg K) (by omega)
        omega
      have hmod : y ≡ ((j : ℤ) + 1) [ZMOD (D : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨(K : ℤ), ?_⟩
        dsimp only [y]
        ring
      have hmin : (minusInf ψ).eval (Fin.cons y ρ) :=
        (eval_minusInf_of_modEq ψ dvd_rfl hU hmod ρ).2 hj_eval
      exact ⟨y, (eval_eq_minusInf_of_small ψ hU ρ fun b hb ↦ lt_trans hy_lt (hB b hb)).2 hmin⟩
    · rw [eval_bigOr] at hbnd
      rcases hbnd with ⟨_, hmem1, hb_eval⟩
      rcases List.mem_map.1 hmem1 with ⟨b, _, rfl⟩
      rw [eval_bigOr] at hb_eval
      rcases hb_eval with ⟨_, hmem2, hj_eval⟩
      rcases List.mem_map.1 hmem2 with ⟨j, _, rfl⟩
      rw [eval_subst0] at hj_eval
      exact ⟨(b.addConst ((j : ℤ) + 1)).eval ρ, hj_eval⟩
  · rintro ⟨y₀, hy₀⟩
    unfold cooperElim
    by_cases hall : ∀ K : ℕ, ψ.eval (Fin.cons (y₀ - (K : ℤ) * (D : ℤ)) ρ)
    · left
      rw [eval_bigOr]
      rcases exists_lt_all (allBoundVals ρ ψ) with ⟨B, hB⟩
      let K : ℕ := (y₀ - B).toNat + 1
      let y : ℤ := y₀ - (K : ℤ) * (D : ℤ)
      have hy_lt : y < B := by
        have hKD : (K : ℤ) ≤ (K : ℤ) * (D : ℤ) :=
          le_mul_of_one_le_right (Int.natCast_nonneg K) (by omega)
        omega
      have hy_eval : ψ.eval (Fin.cons y ρ) := hall K
      have hmin_y : (minusInf ψ).eval (Fin.cons y ρ) :=
        (eval_eq_minusInf_of_small ψ hU ρ fun b hb ↦ lt_trans hy_lt (hB b hb)).1 hy_eval
      let rem : ℤ := (y - 1) % (D : ℤ)
      have hrem_nn : 0 ≤ rem := Int.emod_nonneg (y - 1) (ne_of_gt hDZ)
      have hrem_lt : rem < D := Int.emod_lt_of_pos (y - 1) hDZ
      let j : ℕ := rem.toNat
      have hj_lt : j < D := by omega
      have hmod : ((j : ℤ) + 1) ≡ y [ZMOD (D : ℤ)] := by
        have hj_eq : (j : ℤ) = rem := Int.toNat_of_nonneg hrem_nn
        rw [hj_eq, Int.modEq_iff_dvd]
        refine ⟨(y - 1) / (D : ℤ), ?_⟩
        have hdiv := Int.emod_add_mul_ediv (y - 1) (D : ℤ)
        dsimp only [rem]
        linarith
      refine ⟨(minusInf ψ).subst0 (LinExpr.constExpr ((j : ℤ) + 1)),
        List.mem_map.2 ⟨j, List.mem_range.2 hj_lt, rfl⟩, ?_⟩
      rw [eval_subst0, LinExpr.eval_constExpr]
      exact (eval_minusInf_of_modEq ψ dvd_rfl hU hmod ρ).2 hmin_y
    · right
      push Not at hall
      classical
      let K₁ : ℕ := Nat.find hall
      have hK₁_false : ¬ ψ.eval (Fin.cons (y₀ - (K₁ : ℤ) * (D : ℤ)) ρ) := Nat.find_spec hall
      have hK₁_pos : 0 < K₁ := by
        by_contra h0
        have hK0 : K₁ = 0 := by omega
        rw [hK0] at hK₁_false
        simp only [Nat.cast_zero, zero_mul, sub_zero] at hK₁_false
        exact hK₁_false hy₀
      have hprev_true : ψ.eval (Fin.cons (y₀ - ((K₁ - 1 : ℕ) : ℤ) * (D : ℤ)) ρ) :=
        not_not.1 (Nat.find_min hall (by omega))
      set y₁ : ℤ := y₀ - ((K₁ - 1 : ℕ) : ℤ) * (D : ℤ)
      have hy₁_sub : y₁ - (D : ℤ) = y₀ - (K₁ : ℤ) * (D : ℤ) := by
        have hK : ((K₁ - 1 : ℕ) : ℤ) + 1 = (K₁ : ℤ) := by omega
        dsimp only [y₁]
        rw [← hK]
        ring
      have hstep_false : ¬ ψ.eval (Fin.cons (y₁ - (D : ℤ)) ρ) := hy₁_sub ▸ hK₁_false
      have hex_b : ∃ b ∈ lowerBounds ψ, y₁ - (D : ℤ) ≤ b.eval ρ ∧ b.eval ρ < y₁ := by
        by_contra hno
        push Not at hno
        exact hstep_false (eval_shift_down ψ dvd_rfl hU ρ hDpos
          (fun b hb hpair ↦ not_lt.2 (hno b hb hpair.1) hpair.2) hprev_true)
      rcases hex_b with ⟨b, hb, hge, hlt⟩
      let j : ℕ := (y₁ - b.eval ρ - 1).toNat
      have hj_lt : j < D := by omega
      have hy₁_eq : (b.addConst ((j : ℤ) + 1)).eval ρ = y₁ := by
        simp only [LinExpr.eval_addConst]
        omega
      rw [eval_bigOr]
      refine ⟨_, List.mem_map.2 ⟨b, hb, rfl⟩, ?_⟩
      rw [eval_bigOr]
      refine ⟨_, List.mem_map.2 ⟨j, List.mem_range.2 hj_lt, rfl⟩, ?_⟩
      rw [eval_subst0, hy₁_eq]
      exact hprev_true

/-- Complete single-variable existential elimination `∃ x₀ : ℤ, φ(x₀, ρ)`. -/
@[expose] def elimExists {n : ℕ} (φ : QFForm (n + 1)) : QFForm n :=
  let M := coeffLcm φ
  let hM := coeffLcm_pos φ
  let ψ := (scaleVar0 M hM φ).and (.dvd M hM LinExpr.var0)
  cooperElim ψ

/-- Soundness and completeness of `elimExists`. -/
theorem eval_elimExists {n : ℕ} (φ : QFForm (n + 1)) (ρ : Fin n → ℤ) :
    (elimExists φ).eval ρ ↔ ∃ x : ℤ, φ.eval (Fin.cons x ρ) := by
  unfold elimExists
  set M := coeffLcm φ
  have hM : 0 < M := coeffLcm_pos φ
  have hdiv : CoeffsDvd M φ := coeffsDvd_coeffLcm φ
  set ψ := (scaleVar0 M hM φ).and (.dvd M hM LinExpr.var0)
  have hU : IsUnitized ψ :=
    ⟨isUnitized_scaleVar0 M hM φ hdiv, Or.inr (by simp [LinExpr.var0, LinExpr.var])⟩
  rw [eval_cooperElim ψ hU ρ]
  constructor
  · rintro ⟨y, hscale, hdvd⟩
    simp only [eval, LinExpr.eval_var0] at hdvd
    rcases hdvd with ⟨x, rfl⟩
    exact ⟨x, (eval_scaleVar0 M hM φ hdiv x ρ).1 hscale⟩
  · rintro ⟨x, hx⟩
    refine ⟨(M : ℤ) * x, (eval_scaleVar0 M hM φ hdiv x ρ).2 hx, ?_⟩
    simp [eval]

end QFForm

/-! ### First-order Presburger formulas over `ℕ` and their decision procedure -/

/-- A first-order Presburger formula over `ℕ` with `n` free variables (`main.tex:364–367`). -/
inductive NatPresForm : ℕ → Type where
  /-- Logical truth. -/
  | tt {n : ℕ} : NatPresForm n
  /-- Logical falsity. -/
  | ff {n : ℕ} : NatPresForm n
  /-- Equality `t₁ = t₂` of affine expressions over `ℕ`. -/
  | eq {n : ℕ} (t₁ t₂ : LinExpr n) : NatPresForm n
  /-- Inequality `t₁ ≤ t₂` of affine expressions over `ℕ`. -/
  | le {n : ℕ} (t₁ t₂ : LinExpr n) : NatPresForm n
  /-- Negation. -/
  | not {n : ℕ} (φ : NatPresForm n) : NatPresForm n
  /-- Conjunction. -/
  | and {n : ℕ} (φ ψ : NatPresForm n) : NatPresForm n
  /-- Disjunction. -/
  | or {n : ℕ} (φ ψ : NatPresForm n) : NatPresForm n
  /-- Existential quantifier `∃ x : ℕ, φ(x, …)`. -/
  | ex {n : ℕ} (φ : NatPresForm (n + 1)) : NatPresForm n
  /-- Universal quantifier `∀ x : ℕ, φ(x, …)`. -/
  | all {n : ℕ} (φ : NatPresForm (n + 1)) : NatPresForm n

namespace NatPresForm

/-- Semantics of a Presburger formula over `ℕ` at `v : Fin n → ℕ`. -/
@[expose] def eval : ∀ {n : ℕ}, NatPresForm n → (Fin n → ℕ) → Prop
  | _, .tt, _ => True
  | _, .ff, _ => False
  | _, .eq t₁ t₂, v => t₁.eval (fun i ↦ (v i : ℤ)) = t₂.eval (fun i ↦ (v i : ℤ))
  | _, .le t₁ t₂, v => t₁.eval (fun i ↦ (v i : ℤ)) ≤ t₂.eval (fun i ↦ (v i : ℤ))
  | _, .not φ, v => ¬ φ.eval v
  | _, .and φ ψ, v => φ.eval v ∧ ψ.eval v
  | _, .or φ ψ, v => φ.eval v ∨ ψ.eval v
  | _, .ex φ, v => ∃ x : ℕ, φ.eval (Fin.cons x v)
  | _, .all φ, v => ∀ x : ℕ, φ.eval (Fin.cons x v)

/-- Implication `φ → ψ` encoded as `¬φ ∨ ψ`. -/
@[expose] def imp {n : ℕ} (φ ψ : NatPresForm n) : NatPresForm n :=
  .or (.not φ) ψ

/-- Finite disjunction of `NatPresForm n`. -/
@[expose] def bigOr {n : ℕ} : List (NatPresForm n) → NatPresForm n
  | [] => .ff
  | φ :: fs => .or φ (bigOr fs)

/-- Finite conjunction of `NatPresForm n`. -/
@[expose] def bigAnd {n : ℕ} : List (NatPresForm n) → NatPresForm n
  | [] => .tt
  | φ :: fs => .and φ (bigAnd fs)

/-- Translate any Presburger formula over `ℕ` into an equivalent quantifier-free Cooper formula. -/
@[expose] def toQF : ∀ {n : ℕ}, NatPresForm n → QFForm n
  | _, .tt => .tt
  | _, .ff => .ff
  | _, .eq t₁ t₂ => .and (.lt ((t₁.sub t₂).addConst 1)) (.lt ((t₂.sub t₁).addConst 1))
  | _, .le t₁ t₂ => .lt ((t₂.sub t₁).addConst 1)
  | _, .not φ => (toQF φ).neg
  | _, .and φ ψ => .and (toQF φ) (toQF ψ)
  | _, .or φ ψ => .or (toQF φ) (toQF ψ)
  | _, .ex φ => QFForm.elimExists (.and (toQF φ) (.lt (LinExpr.var0.addConst 1)))
  | _, .all φ => (QFForm.elimExists (.and (toQF φ).neg (.lt (LinExpr.var0.addConst 1)))).neg

private lemma fin_cons_natCast {n : ℕ} (x : ℕ) (v : Fin n → ℕ) :
    (fun i : Fin (n + 1) ↦ ((Fin.cons x v : Fin (n + 1) → ℕ) i : ℤ)) =
      Fin.cons (x : ℤ) (fun i ↦ (v i : ℤ)) := by
  funext i
  cases i using Fin.cases <;> simp

/-- `toQF` preserves semantics on all natural-number assignments. -/
theorem eval_toQF {n : ℕ} (φ : NatPresForm n) (v : Fin n → ℕ) :
    (toQF φ).eval (fun i ↦ (v i : ℤ)) ↔ φ.eval v := by
  induction φ with
  | tt => rfl
  | ff => rfl
  | eq t₁ t₂ =>
    simp only [toQF, QFForm.eval, eval, LinExpr.eval_addConst, LinExpr.eval_sub]
    omega
  | le t₁ t₂ =>
    simp only [toQF, QFForm.eval, eval, LinExpr.eval_addConst, LinExpr.eval_sub]
    omega
  | not φ ih =>
    simp only [toQF, QFForm.eval_neg, eval, ih]
  | and φ ψ ihφ ihψ =>
    simp only [toQF, QFForm.eval, eval, ihφ, ihψ]
  | or φ ψ ihφ ihψ =>
    simp only [toQF, QFForm.eval, eval, ihφ, ihψ]
  | ex φ ih =>
    simp only [toQF, QFForm.eval_elimExists, QFForm.eval, LinExpr.eval_addConst,
      LinExpr.eval_var0, eval]
    constructor
    · rintro ⟨x, hx, hnn⟩
      refine ⟨x.toNat, ?_⟩
      have hcast : (x.toNat : ℤ) = x := Int.toNat_of_nonneg (by omega)
      rw [← ih, fin_cons_natCast, hcast]
      exact hx
    · rintro ⟨x, hx⟩
      refine ⟨(x : ℤ), ?_, by omega⟩
      rw [← fin_cons_natCast]
      exact (ih _).2 hx
  | all φ ih =>
    simp only [toQF, QFForm.eval_neg, QFForm.eval_elimExists, QFForm.eval, LinExpr.eval_addConst,
      LinExpr.eval_var0, eval]
    constructor
    · intro hno x
      by_contra hnot
      refine hno ⟨(x : ℤ), ?_, by omega⟩
      rw [← fin_cons_natCast, ih]
      exact hnot
    · rintro hall ⟨x, hx, hnn⟩
      have hcast : (x.toNat : ℤ) = x := Int.toNat_of_nonneg (by omega)
      rw [← hcast, ← fin_cons_natCast, ih] at hx
      exact hx (hall x.toNat)

/-- Computable decision procedure for Presburger sentences over `ℕ` (`main.tex:370–371`). -/
@[expose] def decideSentence (φ : NatPresForm 0) : Bool :=
  (toQF φ).evalBool0

/-- Soundness and completeness of `decideSentence` for all Presburger sentences over `ℕ`. -/
theorem decideSentence_eq_true_iff (φ : NatPresForm 0) :
    decideSentence φ = true ↔ φ.eval Fin.elim0 := by
  unfold decideSentence
  rw [QFForm.evalBool0_eq_true_iff]
  have h0 : (fun i : Fin 0 ↦ ((Fin.elim0 i : ℕ) : ℤ)) = Fin.elim0 := funext fun i ↦ i.elim0
  rw [← h0]
  exact eval_toQF φ Fin.elim0

theorem eval_imp {n : ℕ} (φ ψ : NatPresForm n) (v : Fin n → ℕ) :
    (imp φ ψ).eval v ↔ (φ.eval v → ψ.eval v) := by
  simp [imp, eval, imp_iff_not_or]

theorem eval_bigOr {n : ℕ} (fs : List (NatPresForm n)) (v : Fin n → ℕ) :
    (bigOr fs).eval v ↔ ∃ φ ∈ fs, φ.eval v := by
  induction fs with
  | nil => simp [bigOr, eval]
  | cons φ fs ih => simp [bigOr, eval, ih]

theorem eval_bigAnd {n : ℕ} (fs : List (NatPresForm n)) (v : Fin n → ℕ) :
    (bigAnd fs).eval v ↔ ∀ φ ∈ fs, φ.eval v := by
  induction fs with
  | nil => simp [bigAnd, eval]
  | cons φ fs ih => simp [bigAnd, eval, ih]

/-- Wrap a formula in `k` universal quantifiers, quantifying over `v : Fin k → ℕ`. -/
@[expose] def forAllVec : ∀ (k : ℕ), NatPresForm k → NatPresForm 0
  | 0, φ => φ
  | k + 1, φ => forAllVec k (.all φ)

/-- Semantics of `forAllVec`: holds iff `φ` holds for every vector `v : Fin k → ℕ`. -/
theorem eval_forAllVec (k : ℕ) (φ : NatPresForm k) :
    (forAllVec k φ).eval Fin.elim0 ↔ ∀ v : Fin k → ℕ, φ.eval v := by
  induction k with
  | zero =>
    constructor
    · intro h v
      have hv : v = Fin.elim0 := funext fun i ↦ i.elim0
      exact hv ▸ h
    · exact fun h ↦ h Fin.elim0
  | succ k ih =>
    simp only [forAllVec, ih, eval]
    constructor
    · intro h v
      have hv : Fin.cons (v 0) (fun i : Fin k ↦ v i.succ) = v := by
        funext i
        cases i using Fin.cases <;> rfl
      rw [← hv]
      exact h (fun i ↦ v i.succ) (v 0)
    · intro h v x
      exact h (Fin.cons x v)

end NatPresForm

/-! ### Explicit semilinear representations and turn-bound decidability -/

/-- An explicit representation of a linear set `base + closure(periods)` in `Fin m → ℕ`. -/
abbrev LinearRep (m : ℕ) := (Fin m → ℕ) × List (Fin m → ℕ)

/-- An explicit representation of a semilinear set in `Fin m → ℕ` as a finite list of linear
sets. -/
abbrev SemilinearRep (m : ℕ) := List (LinearRep m)

/-- The subset of `Fin m → ℕ` represented by a `LinearRep m`. -/
def evalLinearRep {m : ℕ} (L : LinearRep m) : Set (Fin m → ℕ) :=
  {x | ∃ c : Fin L.2.length → ℕ, x = L.1 + ∑ j : Fin L.2.length, c j • L.2.get j}

theorem mem_evalLinearRep_iff {m : ℕ} (L : LinearRep m) (x : Fin m → ℕ) :
    x ∈ evalLinearRep L ↔
      ∃ c : Fin L.2.length → ℕ, x = L.1 + ∑ j : Fin L.2.length, c j • L.2.get j :=
  Iff.rfl

/-- The subset of `Fin m → ℕ` represented by a `SemilinearRep m`. -/
def evalSemilinearRep {m : ℕ} (S : SemilinearRep m) : Set (Fin m → ℕ) :=
  ⋃ L ∈ S, evalLinearRep L

theorem mem_evalSemilinearRep_iff {m : ℕ} (S : SemilinearRep m) (x : Fin m → ℕ) :
    x ∈ evalSemilinearRep S ↔ ∃ L ∈ S, x ∈ evalLinearRep L := by
  simp [evalSemilinearRep]

/-- Every `evalLinearRep L` is a Mathlib `IsLinearSet`. -/
theorem isLinearSet_evalLinearRep {m : ℕ} (L : LinearRep m) :
    IsLinearSet (evalLinearRep L) := by
  classical
  rw [isLinearSet_iff]
  refine ⟨L.1, L.2.toFinset, ?_⟩
  ext x
  simp only [evalLinearRep, Set.mem_ofPred_eq, Set.mem_vadd_set, SetLike.mem_coe, vadd_eq_add]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨∑ j : Fin L.2.length, c j • L.2.get j, ?_, rfl⟩
    refine sum_mem fun j _ ↦ nsmul_mem (AddSubmonoid.subset_closure ?_) _
    simp
  · rintro ⟨u, hu, rfl⟩
    have hex : ∃ c : Fin L.2.length → ℕ, u = ∑ j : Fin L.2.length, c j • L.2.get j := by
      induction hu using AddSubmonoid.closure_induction with
      | mem v hv =>
        simp only [List.coe_toFinset, Set.mem_ofPred_eq] at hv
        rcases List.mem_iff_get.1 hv with ⟨j₀, rfl⟩
        refine ⟨fun j ↦ if j = j₀ then 1 else 0, ?_⟩
        simp
      | zero =>
        exact ⟨fun _ ↦ 0, by simp⟩
      | add a b _ _ iha ihb =>
        rcases iha with ⟨c₁, rfl⟩
        rcases ihb with ⟨c₂, rfl⟩
        refine ⟨fun j ↦ c₁ j + c₂ j, ?_⟩
        simp [add_smul, Finset.sum_add_distrib]
    rcases hex with ⟨c, rfl⟩
    exact ⟨c, rfl⟩

/-- Every `evalSemilinearRep S` is a Mathlib `IsSemilinearSet`. -/
theorem isSemilinearSet_evalSemilinearRep {m : ℕ} (S : SemilinearRep m) :
    IsSemilinearSet (evalSemilinearRep S) := by
  classical
  refine IsSemilinearSet.biUnion (List.finite_toSet S) fun L _ ↦
    (isLinearSet_evalLinearRep L).isSemilinearSet

/-- Auxiliary Presburger formula expressing
`∃ c : Fin ps.length → ℕ, ∀ i, targets i = acc i + ∑ j, c j * ps[j] i`. -/
@[expose] def linearRepAux {m : ℕ} :
    ∀ (_ps : List (Fin m → ℕ)) {n : ℕ}, (Fin m → LinExpr n) → (Fin m → LinExpr n) → NatPresForm n
  | [], _, targets, acc =>
      NatPresForm.bigAnd ((List.finRange m).map fun i ↦ NatPresForm.eq (targets i) (acc i))
  | p :: ps, _, targets, acc =>
      NatPresForm.ex (linearRepAux ps
        (fun i ↦ (targets i).shift)
        (fun i ↦ (acc i).shift.add (LinExpr.var0.scale (p i : ℤ))))

private lemma eval_linearRepAux {m : ℕ} (ps : List (Fin m → ℕ)) :
    ∀ {n : ℕ} (targets acc : Fin m → LinExpr n) (w : Fin n → ℕ),
      (linearRepAux ps targets acc).eval w ↔
        ∃ c : Fin ps.length → ℕ, ∀ i : Fin m,
          (targets i).eval (fun j ↦ (w j : ℤ)) =
            (acc i).eval (fun j ↦ (w j : ℤ)) +
              ∑ j : Fin ps.length, (c j : ℤ) * (ps.get j i : ℤ) := by
  induction ps with
  | nil =>
    intro n targets acc w
    simp only [linearRepAux, NatPresForm.eval_bigAnd, List.mem_map, List.mem_finRange,
      true_and, forall_exists_index, forall_apply_eq_imp_iff, NatPresForm.eval, List.length_nil,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    constructor
    · exact fun h ↦ ⟨Fin.elim0, h⟩
    · rintro ⟨_, h⟩; exact h
  | cons p ps ih =>
    intro n targets acc w
    simp only [linearRepAux, NatPresForm.eval, ih]
    constructor
    · rintro ⟨x, c, hc⟩
      refine ⟨Fin.cons x c, fun i ↦ ?_⟩
      have hi := hc i
      have hcons : (fun j : Fin (n + 1) ↦ ((Fin.cons x w : Fin (n + 1) → ℕ) j : ℤ)) =
          Fin.cons (x : ℤ) (fun j ↦ (w j : ℤ)) := by
        funext j; cases j using Fin.cases <;> simp
      rw [hcons, LinExpr.eval_shift, LinExpr.eval_add, LinExpr.eval_shift, LinExpr.eval_scale,
        LinExpr.eval_var0] at hi
      rw [hi]
      change ((acc i).eval fun j ↦ (w j : ℤ)) + (p i : ℤ) * (x : ℤ) +
          ∑ j : Fin ps.length, (c j : ℤ) * (ps.get j i : ℤ) =
        ((acc i).eval fun j ↦ (w j : ℤ)) +
          ∑ j : Fin (ps.length + 1),
            ((Fin.cons x c : Fin (ps.length + 1) → ℕ) j : ℤ) * ((p :: ps).get j i : ℤ)
      have hsucc : ∀ j : Fin ps.length, (p :: ps).get j.succ = ps.get j := fun _ ↦ rfl
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, List.get_cons_zero, hsucc]
      ring
    · rintro ⟨c, hc⟩
      refine ⟨c 0, fun j ↦ c j.succ, fun i ↦ ?_⟩
      have hcons : (fun j : Fin (n + 1) ↦ ((Fin.cons (c 0) w : Fin (n + 1) → ℕ) j : ℤ)) =
          Fin.cons (c 0 : ℤ) (fun j ↦ (w j : ℤ)) := by
        funext j; cases j using Fin.cases <;> simp
      rw [hcons, LinExpr.eval_shift, LinExpr.eval_add, LinExpr.eval_shift, LinExpr.eval_scale,
        LinExpr.eval_var0]
      have hi : (targets i).eval (fun j ↦ (w j : ℤ)) =
          (acc i).eval (fun j ↦ (w j : ℤ)) +
            ∑ j : Fin (ps.length + 1), (c j : ℤ) * ((p :: ps).get j i : ℤ) := hc i
      have hsucc : ∀ j : Fin ps.length, (p :: ps).get j.succ = ps.get j := fun _ ↦ rfl
      rw [Fin.sum_univ_succ] at hi
      simp only [List.get_cons_zero, hsucc] at hi
      linarith

/-- Presburger formula asserting that the `m`-tuple `targets` belongs to `evalLinearRep L`. -/
@[expose] def linearRepForm {m n : ℕ} (L : LinearRep m) (targets : Fin m → LinExpr n) :
    NatPresForm n :=
  linearRepAux L.2 targets (fun i ↦ LinExpr.constExpr (L.1 i : ℤ))

/-- Presburger formula asserting that the `m`-tuple `targets` belongs to `evalSemilinearRep S`. -/
@[expose] def semilinearRepForm {m n : ℕ} (S : SemilinearRep m) (targets : Fin m → LinExpr n) :
    NatPresForm n :=
  NatPresForm.bigOr (S.map fun L ↦ linearRepForm L targets)

/-- Semantics of `linearRepForm` when every target evaluates to a natural number `v i`. -/
theorem eval_linearRepForm {m n : ℕ} (L : LinearRep m) (targets : Fin m → LinExpr n)
    (w : Fin n → ℕ) (v : Fin m → ℕ)
    (ht : ∀ i : Fin m, (targets i).eval (fun j ↦ (w j : ℤ)) = (v i : ℤ)) :
    (linearRepForm L targets).eval w ↔ v ∈ evalLinearRep L := by
  unfold linearRepForm
  rw [eval_linearRepAux]
  simp only [LinExpr.eval_constExpr, evalLinearRep, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    funext i
    have hi := hc i
    rw [ht i] at hi
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hsum : (∑ j : Fin L.2.length, (c j : ℤ) * (L.2.get j i : ℤ)) =
        ((∑ j : Fin L.2.length, c j * L.2.get j i : ℕ) : ℤ) := by
      push_cast; rfl
    rw [hsum] at hi
    exact_mod_cast hi
  · rintro ⟨c, rfl⟩
    refine ⟨c, fun i ↦ ?_⟩
    rw [ht i]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    rfl

/-- Semantics of `semilinearRepForm` when every target evaluates to a natural number `v i`. -/
theorem eval_semilinearRepForm {m n : ℕ} (S : SemilinearRep m) (targets : Fin m → LinExpr n)
    (w : Fin n → ℕ) (v : Fin m → ℕ)
    (ht : ∀ i : Fin m, (targets i).eval (fun j ↦ (w j : ℤ)) = (v i : ℤ)) :
    (semilinearRepForm S targets).eval w ↔ v ∈ evalSemilinearRep S := by
  unfold semilinearRepForm evalSemilinearRep
  rw [NatPresForm.eval_bigOr]
  simp only [List.mem_map, Set.mem_iUnion]
  constructor
  · rintro ⟨_, ⟨L, hLS, rfl⟩, hL⟩
    exact ⟨L, hLS, (eval_linearRepForm L targets w v ht).1 hL⟩
  · rintro ⟨L, hLS, hL⟩
    exact ⟨linearRepForm L targets, ⟨L, hLS, rfl⟩, (eval_linearRepForm L targets w v ht).2 hL⟩

/-- Quantify universally over the first `k` variables, leaving 1 free variable (`Fin.last k`). -/
@[expose] def forAllLeft1 : ∀ (k : ℕ), NatPresForm (k + 1) → NatPresForm 1
  | 0, φ => φ
  | k + 1, φ => forAllLeft1 k (.all φ)

private lemma eval_forAllLeft1 (k : ℕ) (φ : NatPresForm (k + 1)) (b : ℕ) :
    (forAllLeft1 k φ).eval (fun _ ↦ b) ↔
      ∀ v : Fin k → ℕ, φ.eval (Fin.snoc (α := fun _ ↦ ℕ) v b) := by
  induction k with
  | zero =>
    simp only [forAllLeft1]
    constructor
    · intro h v
      have hEq : (Fin.snoc (α := fun _ ↦ ℕ) v b) = fun _ : Fin 1 ↦ b := by
        funext i; rw [Fin.eq_zero i]; rfl
      exact hEq ▸ h
    · intro h
      have hEq : (fun _ : Fin 1 ↦ b) = Fin.snoc (α := fun _ ↦ ℕ) Fin.elim0 b := by
        funext i; rw [Fin.eq_zero i]; rfl
      exact hEq ▸ h Fin.elim0
  | succ k ih =>
    simp only [forAllLeft1, ih, NatPresForm.eval]
    constructor
    · intro h v
      have hEq : Fin.cons (α := fun _ ↦ ℕ) (v 0)
          (Fin.snoc (α := fun _ ↦ ℕ) (fun i : Fin k ↦ v i.succ) b) =
          Fin.snoc (α := fun _ ↦ ℕ) v b := by
        funext i
        cases i using Fin.cases with
        | zero => simp [Fin.snoc]
        | succ j =>
          cases j using Fin.lastCases with
          | last => simp [Fin.snoc]
          | cast r =>
            rw [Fin.cons_succ, Fin.snoc_castSucc,
              show r.castSucc.succ = r.succ.castSucc by ext; rfl, Fin.snoc_castSucc]
      rw [← hEq]
      exact h (fun i ↦ v i.succ) (v 0)
    · intro h v x
      have hEq : Fin.cons (α := fun _ ↦ ℕ) x (Fin.snoc (α := fun _ ↦ ℕ) v b) =
          Fin.snoc (α := fun _ ↦ ℕ) (Fin.cons (α := fun _ ↦ ℕ) x v) b := by
        funext i
        cases i using Fin.cases with
        | zero => simp [Fin.snoc]
        | succ j =>
          cases j using Fin.lastCases with
          | last => simp [Fin.snoc]
          | cast r =>
            rw [Fin.cons_succ, Fin.snoc_castSucc,
              show r.castSucc.succ = r.succ.castSucc by ext; rfl, Fin.snoc_castSucc,
              Fin.cons_succ]
      rw [hEq]
      exact h (Fin.cons (α := fun _ ↦ ℕ) x v)

/-- The Presburger sentence `φ_k` (`main.tex:620–623`): every vector `(i₀, v)` in `S` admits
some `j₀ ≤ k` with `(j₀, v) ∈ S`. -/
@[expose] def semilinearTurnBoundSentence {m : ℕ} (S : SemilinearRep (m + 1)) (k : ℕ) :
    NatPresForm 0 :=
  NatPresForm.forAllVec (m + 1) <|
    NatPresForm.imp
      (semilinearRepForm S fun i ↦ LinExpr.var i)
      (NatPresForm.ex <|
        NatPresForm.and
          (NatPresForm.le LinExpr.var0 (LinExpr.constExpr (k : ℤ)))
          (semilinearRepForm S (Fin.cons LinExpr.var0 fun i : Fin m ↦ LinExpr.var i.succ.succ)))

/-- The Presburger sentence `φ_fin` (`main.tex:624`): there exists `k : ℕ` such that every
vector `(i₀, v)` in `S` admits some `j₀ ≤ k` with `(j₀, v) ∈ S`. -/
@[expose] def semilinearFiniteTurnsSentence {m : ℕ} (S : SemilinearRep (m + 1)) :
    NatPresForm 0 :=
  NatPresForm.ex <|
    forAllLeft1 (m + 1) <|
      NatPresForm.imp
        (semilinearRepForm S fun i : Fin (m + 1) ↦ LinExpr.var i.castSucc)
        (NatPresForm.ex <|
          NatPresForm.and
            (NatPresForm.le LinExpr.var0 (LinExpr.var (Fin.last (m + 1)).succ))
            (semilinearRepForm S
              (Fin.cons LinExpr.var0 fun i : Fin m ↦ LinExpr.var i.succ.castSucc.succ)))

/-- Computable decision procedure for `φ_k` on an explicit semilinear set `S`. -/
@[expose] def decideSemilinearTurnBound {m : ℕ} (S : SemilinearRep (m + 1)) (k : ℕ) : Bool :=
  NatPresForm.decideSentence (semilinearTurnBoundSentence S k)

/-- Computable decision procedure for `φ_fin` on an explicit semilinear set `S`. -/
@[expose] def decideSemilinearFiniteTurns {m : ℕ} (S : SemilinearRep (m + 1)) : Bool :=
  NatPresForm.decideSentence (semilinearFiniteTurnsSentence S)

/-- Soundness and completeness of `decideSemilinearTurnBound` (`φ_k`). -/
theorem decideSemilinearTurnBound_eq_true_iff {m : ℕ} (S : SemilinearRep (m + 1)) (k : ℕ) :
    decideSemilinearTurnBound S k = true ↔
      ∀ v : Fin (m + 1) → ℕ, v ∈ evalSemilinearRep S →
        ∃ j₀ ≤ k, Fin.cons j₀ (fun i : Fin m ↦ v i.succ) ∈ evalSemilinearRep S := by
  unfold decideSemilinearTurnBound semilinearTurnBoundSentence
  rw [NatPresForm.decideSentence_eq_true_iff, NatPresForm.eval_forAllVec]
  refine forall_congr' fun v ↦ ?_
  rw [NatPresForm.eval_imp, eval_semilinearRepForm S _ v v (fun i ↦ by simp)]
  refine imp_congr_right fun _ ↦ ?_
  simp only [NatPresForm.eval, LinExpr.eval_constExpr]
  refine exists_congr fun j₀ ↦ ?_
  have hle : (LinExpr.var0.eval fun i : Fin (m + 2) ↦
      ((Fin.cons j₀ v : Fin (m + 2) → ℕ) i : ℤ)) ≤ (k : ℤ) ↔ j₀ ≤ k := by
    have hcons : (fun i : Fin (m + 2) ↦ ((Fin.cons j₀ v : Fin (m + 2) → ℕ) i : ℤ)) =
        Fin.cons (j₀ : ℤ) (fun i ↦ (v i : ℤ)) := by
      funext i; cases i using Fin.cases <;> simp
    rw [hcons, LinExpr.eval_var0]
    exact Int.ofNat_le
  rw [hle]
  refine and_congr_right fun _ ↦ ?_
  refine eval_semilinearRepForm S _ (Fin.cons j₀ v) (Fin.cons j₀ fun i ↦ v i.succ) ?_
  intro i
  cases i using Fin.cases with
  | zero => simp [LinExpr.var0]
  | succ r => simp

/-- Soundness and completeness of `decideSemilinearFiniteTurns` (`φ_fin`). -/
theorem decideSemilinearFiniteTurns_eq_true_iff {m : ℕ} (S : SemilinearRep (m + 1)) :
    decideSemilinearFiniteTurns S = true ↔
      ∃ k : ℕ, ∀ v : Fin (m + 1) → ℕ, v ∈ evalSemilinearRep S →
        ∃ j₀ ≤ k, Fin.cons j₀ (fun i : Fin m ↦ v i.succ) ∈ evalSemilinearRep S := by
  unfold decideSemilinearFiniteTurns semilinearFiniteTurnsSentence
  rw [NatPresForm.decideSentence_eq_true_iff]
  simp only [NatPresForm.eval]
  refine exists_congr fun k ↦ ?_
  have h1 : (Fin.cons k Fin.elim0 : Fin 1 → ℕ) = fun _ ↦ k := by
    funext i; rw [Fin.eq_zero i]; rfl
  rw [h1, eval_forAllLeft1]
  refine forall_congr' fun v ↦ ?_
  rw [NatPresForm.eval_imp]
  have hpre : (semilinearRepForm S fun i : Fin (m + 1) ↦ LinExpr.var i.castSucc).eval
      (Fin.snoc (α := fun _ ↦ ℕ) v k) ↔ v ∈ evalSemilinearRep S :=
    eval_semilinearRepForm S _ (Fin.snoc (α := fun _ ↦ ℕ) v k) v fun i ↦ by simp [Fin.snoc]
  rw [hpre]
  refine imp_congr_right fun _ ↦ ?_
  simp only [NatPresForm.eval]
  refine exists_congr fun j₀ ↦ ?_
  have hle : (LinExpr.var0.eval fun i ↦
      ((Fin.cons j₀ (Fin.snoc (α := fun _ ↦ ℕ) v k) : Fin (m + 3) → ℕ) i : ℤ)) ≤
      ((LinExpr.var (Fin.last (m + 1)).succ).eval fun i ↦
        ((Fin.cons j₀ (Fin.snoc (α := fun _ ↦ ℕ) v k) : Fin (m + 3) → ℕ) i : ℤ)) ↔
      j₀ ≤ k := by
    simp [LinExpr.var0, Fin.snoc]
  rw [hle]
  refine and_congr_right fun _ ↦ ?_
  refine eval_semilinearRepForm S _ (Fin.cons j₀ (Fin.snoc (α := fun _ ↦ ℕ) v k))
    (Fin.cons j₀ fun i ↦ v i.succ) ?_
  intro i
  cases i using Fin.cases with
  | zero => simp [LinExpr.var0]
  | succ r =>
    simp only [Fin.cons_succ, LinExpr.eval_var, Fin.snoc_castSucc]

end Papers.arxiv_2608_24259
