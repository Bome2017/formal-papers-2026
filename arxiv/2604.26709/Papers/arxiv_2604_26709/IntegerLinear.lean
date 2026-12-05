module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Isabel, Enric Rodríguez-Carbonell,
   Clara Rodríguez-Núñez, Albert Rubio, "An Effective Orchestral Approach to Satisfiability
   Modulo Prime Fields", arXiv:2604.26709, https://arxiv.org/abs/2604.26709. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2604_26709.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integer Linear Module (`arXiv:2604.26709`, §3.4)

Formalization of the integer-linear reasoning module from Section 3.4 (`main.tex:542-717`):
canonical lifting from `ZMod p` to `{0, …, p - 1} ⊆ ℤ`, non-overflowing linear constraints,
fresh-variable encodings of overflowing equations and disequations, interval bound arithmetic,
bound deduction rules (including the formal counterexample and sharp non-overflowing repair
for the second deduction rule at `main.tex:692-696`), proof-carrying LIA unsatisfiable-core
explanation translation (`main.tex:708-716`), and Example 5 on general `n`-bit binary
uniqueness (`main.tex:547-665`).

## Main definitions

- `IntLinExpr σ`: integer affine linear expression `const + ∑ cₓ x`.
- `canonicalLift`: maps a `ZMod p`-assignment `α` to `x ↦ (α x).val : ℤ`.
- `VarBounds σ`, `exprLower`, `exprUpper`, `IsNonOverflowing`: interval bounds and the
  non-overflowing test `-p + 1 ≤ L(E) ∧ U(E) ≤ p - 1` (`main.tex:672-706`).
- `IntLit σ`, `SatIntLit`, `BoundDeriv`: LIA constraints and proof-carrying bound derivations
  recording supporting `ZMod p`-literals (`main.tex:708-716`).

## Main results

- `nonOverflowing_eq_zero_iff`, `nonOverflowing_ne_zero_iff`: equivalence between modular
  and integer zero/nonzero evaluation on `{-p + 1, …, p - 1}` (`main.tex:667, 705`).
- `overflowing_eq_iff`, `overflowing_ne_iff`: exact integer encodings of overflowing modular
  equations `E = z * p` and disequations `E = z₁ * p + z₀ ∧ 0 < z₀ < p` (`main.tex:667-668`).
- `boundRule_roots_sound`: soundness of the root-product bound rule (`main.tex:682-686`).
- `boundRule_eq_unguarded_counterexample_zmod5`, `boundRule_eq_unguarded_counterexample`,
  `boundRule_eq_unguarded_underflow_zmod5`: counterexamples showing the unguarded literal
  rule `x - E = 0 ⊢ L(E) ≤ x ≤ U(E)` (`main.tex:692-696`) fails under modular wraparound.
- `boundRule_eq_nonOverflowing_sound`, `boundRule_eq_range_sound`: sharp repaired bound
  propagation rule requiring non-overflow of `x - E` (or `0 ≤ L(E) ∧ U(E) ≤ p - 1`).
- `boundDeriv_sound`, `lia_unsat_core_explanation_sound`: soundness of fixed-point bound
  inference and LIA unsatisfiable-core explanation extraction (`main.tex:703-716`).
- `binary_representation_unique`, `example5_unsat`: general `n`-bit binary uniqueness and
  verification of Example 5 for any prime `p > 2 ^ n - 1` (`main.tex:547-665`).
-/

public section

namespace Papers.arxiv_2604_26709

open MvPolynomial

section IntLinExpressions

variable {σ : Type*}

/-- An integer affine linear expression `const + ∑ x, coeffs x * x`. -/
@[ext]
public structure IntLinExpr (σ : Type*) where
  /-- Constant term. -/
  const : ℤ
  /-- Finitely supported linear variable coefficients. -/
  coeffs : σ →₀ ℤ

/-- Evaluate an integer linear expression at an integer assignment `β : σ → ℤ`. -/
public def IntLinExpr.evalInt (e : IntLinExpr σ) (β : σ → ℤ) : ℤ :=
  e.const + e.coeffs.sum fun x c ↦ c * β x

/-- Embed an integer linear expression into `MvPolynomial σ (ZMod p)`. -/
public noncomputable def IntLinExpr.toMvPoly (e : IntLinExpr σ) (p : ℕ) :
    MvPolynomial σ (ZMod p) :=
  MvPolynomial.C (e.const : ZMod p) +
    e.coeffs.sum fun x c ↦ MvPolynomial.C (c : ZMod p) * MvPolynomial.X x

/-- The single-variable linear expression `x`. -/
public noncomputable def IntLinExpr.var (x : σ) : IntLinExpr σ :=
  ⟨0, Finsupp.single x 1⟩

/-- Negation of an integer linear expression. -/
public noncomputable def IntLinExpr.neg (e : IntLinExpr σ) : IntLinExpr σ :=
  ⟨-e.const, -e.coeffs⟩

/-- Addition of two integer linear expressions. -/
public noncomputable def IntLinExpr.add (e₁ e₂ : IntLinExpr σ) : IntLinExpr σ :=
  ⟨e₁.const + e₂.const, e₁.coeffs + e₂.coeffs⟩

/-- Subtraction of two integer linear expressions (`e₁ - e₂`). -/
public noncomputable def IntLinExpr.sub (e₁ e₂ : IntLinExpr σ) : IntLinExpr σ :=
  ⟨e₁.const - e₂.const, e₁.coeffs - e₂.coeffs⟩

/-- Canonical lift of a `ZMod p`-assignment into `{0, …, p - 1} ⊆ ℤ` (`main.tex:614, 703`). -/
public def canonicalLift {p : ℕ} (α : σ → ZMod p) : σ → ℤ :=
  fun x ↦ ((α x).val : ℤ)

/-- Formula for `IntLinExpr.evalInt`. -/
public theorem IntLinExpr.evalInt_eq (e : IntLinExpr σ) (β : σ → ℤ) :
    e.evalInt β = e.const + e.coeffs.sum fun x c ↦ c * β x := by
  rfl

/-- Coordinate formula for `canonicalLift`. -/
public theorem canonicalLift_eq {p : ℕ} (α : σ → ZMod p) (x : σ) :
    canonicalLift α x = ((α x).val : ℤ) := by
  rfl

@[simp]
public theorem IntLinExpr.evalInt_var (x : σ) (β : σ → ℤ) :
    (IntLinExpr.var x).evalInt β = β x := by
  simp [IntLinExpr.evalInt, IntLinExpr.var]

@[simp]
public theorem IntLinExpr.toMvPoly_var (x : σ) (p : ℕ) :
    (IntLinExpr.var x).toMvPoly p = MvPolynomial.X x := by
  simp [IntLinExpr.toMvPoly, IntLinExpr.var]

/-- Integer evaluation of `e₁.sub e₂` equals `e₁.evalInt β - e₂.evalInt β`. -/
public theorem IntLinExpr.evalInt_sub (e₁ e₂ : IntLinExpr σ) (β : σ → ℤ) :
    (e₁.sub e₂).evalInt β = e₁.evalInt β - e₂.evalInt β := by
  classical
  simp only [IntLinExpr.evalInt, IntLinExpr.sub]
  have hsum : (e₁.coeffs - e₂.coeffs).sum (fun x c ↦ c * β x) =
      e₁.coeffs.sum (fun x c ↦ c * β x) - e₂.coeffs.sum (fun x c ↦ c * β x) := by
    rw [sub_eq_add_neg, Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
      Finsupp.sum_neg_index (fun _ ↦ zero_mul _)]
    simp only [neg_mul, Finsupp.sum_neg, sub_eq_add_neg]
  rw [hsum]
  ring

/-- Polynomial embedding of `e₁.sub e₂` equals `e₁.toMvPoly p - e₂.toMvPoly p`. -/
public theorem IntLinExpr.toMvPoly_sub (e₁ e₂ : IntLinExpr σ) (p : ℕ) :
    (e₁.sub e₂).toMvPoly p = e₁.toMvPoly p - e₂.toMvPoly p := by
  classical
  simp only [IntLinExpr.toMvPoly, IntLinExpr.sub, Int.cast_sub, map_sub]
  have hsum : (e₁.coeffs - e₂.coeffs).sum
      (fun x c ↦ MvPolynomial.C (c : ZMod p) * MvPolynomial.X x) =
      e₁.coeffs.sum (fun x c ↦ MvPolynomial.C (c : ZMod p) * MvPolynomial.X x) -
      e₂.coeffs.sum (fun x c ↦ MvPolynomial.C (c : ZMod p) * MvPolynomial.X x) := by
    rw [sub_eq_add_neg,
      Finsupp.sum_add_index'
        (fun _ ↦ by simp)
        (fun _ _ _ ↦ by simp [add_mul]),
      Finsupp.sum_neg_index (fun _ ↦ by simp)]
    simp only [Int.cast_neg, map_neg, neg_mul, Finsupp.sum_neg, sub_eq_add_neg]
  rw [hsum]
  ring

/-- Fundamental bridge between modular polynomial evaluation and lifted integer evaluation:
`eval α (e.toMvPoly p) = (e.evalInt (canonicalLift α) : ZMod p)`. -/
public theorem eval_toMvPoly_eq_cast_evalInt {p : ℕ} [NeZero p]
    (e : IntLinExpr σ) (α : σ → ZMod p) :
    MvPolynomial.eval α (e.toMvPoly p) = ((e.evalInt (canonicalLift α) : ℤ) : ZMod p) := by
  simp only [IntLinExpr.toMvPoly, IntLinExpr.evalInt, map_add, MvPolynomial.eval_C,
    Finsupp.sum, map_sum, map_mul, MvPolynomial.eval_X, Int.cast_add, Int.cast_sum, Int.cast_mul]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [canonicalLift]

end IntLinExpressions

section ModularNonOverflow

/-- Key non-overflowing equivalence (`main.tex:667, 705`):
if `z ∈ {-p + 1, …, p - 1}`, then `(z : ZMod p) = 0 ↔ z = 0`. -/
public theorem nonOverflowing_eq_zero_iff {p : ℕ} (hp : 0 < p) {z : ℤ}
    (hlo : -(p : ℤ) + 1 ≤ z) (hhi : z ≤ (p : ℤ) - 1) :
    (z : ZMod p) = 0 ↔ z = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨k, hk⟩
    have : (0 : ℤ) < p := by omega
    by_cases hk0 : k = 0
    · simp [hk, hk0]
    · rcases lt_or_gt_of_ne hk0 with hneg | hpos
      · have hle : (p : ℤ) * k ≤ -(p : ℤ) := by nlinarith
        omega
      · have hge : (p : ℤ) ≤ (p : ℤ) * k := by nlinarith
        omega
  · rintro rfl
    exact dvd_zero _

/-- Dual non-overflowing equivalence for disequations (`main.tex:667, 705`):
if `z ∈ {-p + 1, …, p - 1}`, then `(z : ZMod p) ≠ 0 ↔ z ≠ 0`. -/
public theorem nonOverflowing_ne_zero_iff {p : ℕ} (hp : 0 < p) {z : ℤ}
    (hlo : -(p : ℤ) + 1 ≤ z) (hhi : z ≤ (p : ℤ) - 1) :
    (z : ZMod p) ≠ 0 ↔ z ≠ 0 :=
  not_congr (nonOverflowing_eq_zero_iff hp hlo hhi)

/-- Exact integer encoding of an overflowing modular equation (`main.tex:667-668`):
`(z : ZMod p) = 0 ↔ ∃ k : ℤ, z = k * p`. -/
public theorem overflowing_eq_iff (p : ℕ) (z : ℤ) :
    (z : ZMod p) = 0 ↔ ∃ k : ℤ, z = k * p := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [hk, mul_comm]⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [hk, mul_comm]⟩

/-- Exact integer encoding of an overflowing modular disequation (`main.tex:667-668`):
for `p > 0`, `(z : ZMod p) ≠ 0 ↔ ∃ z₀ z₁ : ℤ, z = z₁ * p + z₀ ∧ 0 < z₀ ∧ z₀ < p`. -/
public theorem overflowing_ne_iff {p : ℕ} (hp : 0 < p) (z : ℤ) :
    (z : ZMod p) ≠ 0 ↔ ∃ z₀ z₁ : ℤ, z = z₁ * p + z₀ ∧ 0 < z₀ ∧ z₀ < p := by
  have hpz : (0 : ℤ) < p := by omega
  rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro hndvd
    refine ⟨z % p, z / p, ?_, ?_, Int.emod_lt_of_pos z hpz⟩
    · have hdiv := Int.mul_ediv_add_emod z (p : ℤ)
      linarith
    · have hge : 0 ≤ z % p := Int.emod_nonneg z (ne_of_gt hpz)
      have hne : z % p ≠ 0 := by
        intro h0
        exact hndvd (Int.dvd_of_emod_eq_zero h0)
      omega
  · rintro ⟨z₀, z₁, rfl, hpos, hlt⟩ ⟨k, hk⟩
    have hdiv : (p : ℤ) ∣ z₀ := by
      refine ⟨k - z₁, ?_⟩
      linarith
    rcases hdiv with ⟨m, hm⟩
    by_cases hm0 : m ≤ 0
    · have : (p : ℤ) * m ≤ 0 := by nlinarith
      omega
    · have : (p : ℤ) ≤ (p : ℤ) * m := by nlinarith
      omega

end ModularNonOverflow

section BoundsAndRules

variable {σ : Type*}

/-- Per-variable integer lower and upper bounds `L(x) ≤ x ≤ U(x)` (`main.tex:672`). -/
@[ext]
public structure VarBounds (σ : Type*) where
  /-- Lower bound `L(x)`. -/
  lo : σ → ℤ
  /-- Upper bound `U(x)`. -/
  hi : σ → ℤ

/-- An integer assignment `β` satisfies the variable bounds `B`. -/
public def SatisfiesBounds (B : VarBounds σ) (β : σ → ℤ) : Prop :=
  ∀ x : σ, B.lo x ≤ β x ∧ β x ≤ B.hi x

/-- Initial trivial prime-field variable bounds `0 ≤ x ≤ p - 1` (`main.tex:703`). -/
public def trivialBounds (p : ℕ) : VarBounds σ :=
  ⟨fun _ ↦ 0, fun _ ↦ (p : ℤ) - 1⟩

/-- The canonical lift of any `ZMod p`-assignment satisfies the trivial bounds `[0, p - 1]`. -/
public theorem canonicalLift_satisfies_trivialBounds {p : ℕ} [NeZero p] (α : σ → ZMod p) :
    SatisfiesBounds (trivialBounds p) (canonicalLift α) := by
  intro x
  have hlt : (α x).val < p := ZMod.val_lt (α x)
  simp only [trivialBounds, canonicalLift]
  omega

/-- Interval lower bound `L(E)` of an integer linear expression `E` (`main.tex:672`). -/
public def exprLower (B : VarBounds σ) (e : IntLinExpr σ) : ℤ :=
  e.const + e.coeffs.sum fun x c ↦ if 0 ≤ c then c * B.lo x else c * B.hi x

/-- Interval upper bound `U(E)` of an integer linear expression `E` (`main.tex:672`). -/
public def exprUpper (B : VarBounds σ) (e : IntLinExpr σ) : ℤ :=
  e.const + e.coeffs.sum fun x c ↦ if 0 ≤ c then c * B.hi x else c * B.lo x

/-- Soundness of interval arithmetic for `exprLower` and `exprUpper`. -/
public theorem evalInt_mem_exprBounds {B : VarBounds σ} {β : σ → ℤ}
    (hB : SatisfiesBounds B β) (e : IntLinExpr σ) :
    exprLower B e ≤ e.evalInt β ∧ e.evalInt β ≤ exprUpper B e := by
  simp only [exprLower, exprUpper, IntLinExpr.evalInt, Finsupp.sum]
  constructor
  · exact add_le_add_right (Finset.sum_le_sum fun x _ ↦ by
      have ⟨hlo, hhi⟩ := hB x
      split_ifs with hc
      · exact mul_le_mul_of_nonneg_left hlo hc
      · exact mul_le_mul_of_nonpos_left hhi (le_of_not_ge hc)) e.const
  · exact add_le_add_right (Finset.sum_le_sum fun x _ ↦ by
      have ⟨hlo, hhi⟩ := hB x
      split_ifs with hc
      · exact mul_le_mul_of_nonneg_left hhi hc
      · exact mul_le_mul_of_nonpos_left hlo (le_of_not_ge hc)) e.const

/-- Non-overflowing test `-p + 1 ≤ L(E) ∧ U(E) ≤ p - 1` (`main.tex:705`). -/
public def IsNonOverflowing (p : ℕ) (B : VarBounds σ) (e : IntLinExpr σ) : Prop :=
  -(p : ℤ) + 1 ≤ exprLower B e ∧ exprUpper B e ≤ (p : ℤ) - 1

/-- Characterization of `SatisfiesBounds`. -/
public theorem satisfiesBounds_iff (B : VarBounds σ) (β : σ → ℤ) :
    SatisfiesBounds B β ↔ ∀ x : σ, B.lo x ≤ β x ∧ β x ≤ B.hi x :=
  Iff.rfl

/-- Formula for `exprLower`. -/
public theorem exprLower_eq (B : VarBounds σ) (e : IntLinExpr σ) :
    exprLower B e = e.const + e.coeffs.sum fun x c ↦ if 0 ≤ c then c * B.lo x else c * B.hi x := by
  rfl

/-- Formula for `exprUpper`. -/
public theorem exprUpper_eq (B : VarBounds σ) (e : IntLinExpr σ) :
    exprUpper B e = e.const + e.coeffs.sum fun x c ↦ if 0 ≤ c then c * B.hi x else c * B.lo x := by
  rfl

/-- Characterization of `IsNonOverflowing`. -/
public theorem isNonOverflowing_iff (p : ℕ) (B : VarBounds σ) (e : IntLinExpr σ) :
    IsNonOverflowing p B e ↔ -(p : ℤ) + 1 ≤ exprLower B e ∧ exprUpper B e ≤ (p : ℤ) - 1 :=
  Iff.rfl

/-- If `e` passes the non-overflowing test under valid bounds `B`, then modular zero
evaluation of `e` is equivalent to integer zero evaluation (`main.tex:667, 705`). -/
public theorem evalInt_eq_zero_iff_of_nonOverflowing {p : ℕ} [NeZero p]
    {B : VarBounds σ} {e : IntLinExpr σ}
    (hno : IsNonOverflowing p B e) {α : σ → ZMod p}
    (hB : SatisfiesBounds B (canonicalLift α)) :
    MvPolynomial.eval α (e.toMvPoly p) = 0 ↔ e.evalInt (canonicalLift α) = 0 := by
  rw [eval_toMvPoly_eq_cast_evalInt]
  have ⟨hle1, hle2⟩ := evalInt_mem_exprBounds hB e
  exact nonOverflowing_eq_zero_iff (NeZero.pos p) (hno.1.trans hle1) (hle2.trans hno.2)

/-- Dual non-overflowing equivalence for linear disequations (`main.tex:667, 705`). -/
public theorem evalInt_ne_zero_iff_of_nonOverflowing {p : ℕ} [NeZero p]
    {B : VarBounds σ} {e : IntLinExpr σ}
    (hno : IsNonOverflowing p B e) {α : σ → ZMod p}
    (hB : SatisfiesBounds B (canonicalLift α)) :
    MvPolynomial.eval α (e.toMvPoly p) ≠ 0 ↔ e.evalInt (canonicalLift α) ≠ 0 :=
  not_congr (evalInt_eq_zero_iff_of_nonOverflowing hno hB)

/-- Bound Deduction Rule 1 (Root-product bound rule, `main.tex:682-686`):
from `(x - α₁) ⋯ (x - αₙ) = 0` over `ZMod p` with `α₁ ≤ … ≤ αₙ` in canonical `{0, …, p - 1}`
order (`n ≥ 1`), deduce `α₁ ≤ x ≤ αₙ`. -/
public theorem boundRule_roots_sound {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 0 < n)
    (roots : Fin n → ZMod p)
    (hmono : ∀ i j : Fin n, i ≤ j → (roots i).val ≤ (roots j).val)
    (x : σ) (α : σ → ZMod p)
    (hprod : MvPolynomial.eval α
      (∏ i : Fin n, (MvPolynomial.X x - MvPolynomial.C (roots i))) = 0) :
    ((roots ⟨0, hn⟩).val : ℤ) ≤ canonicalLift α x ∧
      canonicalLift α x ≤ ((roots ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).val : ℤ) := by
  rw [map_prod, Finset.prod_eq_zero_iff] at hprod
  rcases hprod with ⟨i, _, hi⟩
  rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at hi
  have hlo : (roots ⟨0, hn⟩).val ≤ (roots i).val := hmono ⟨0, hn⟩ i (Nat.zero_le _)
  have hhi : (roots i).val ≤ (roots ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).val :=
    hmono i ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ (Nat.le_sub_one_of_lt i.isLt)
  simp only [canonicalLift, hi]
  omega

/-- Concrete counterexample over `ZMod 5` showing that the unguarded literal second bound
deduction rule (`main.tex:692-696`), `x - E = 0 ⊢ L(E) ≤ x ≤ U(E)`, is unsound without a
non-overflowing guard on `x - E`: with `y₁, y₂ ∈ [3, 4]` and `E = y₁ + y₂`, we have
`L(E) = 6` and `U(E) = 8`, yet `(x, y₁, y₂) = (1, 3, 3)` satisfies all constraints in
`ZMod 5` with `canonicalLift α x = 1 < 6`. -/
public theorem boundRule_eq_unguarded_counterexample_zmod5 :
    ∃ (B : VarBounds (Fin 3)) (e : IntLinExpr (Fin 3)) (α : Fin 3 → ZMod 5),
      SatisfiesBounds B (canonicalLift α) ∧
      MvPolynomial.eval α ((MvPolynomial.X 1 - MvPolynomial.C 3) *
        (MvPolynomial.X 1 - MvPolynomial.C 4)) = 0 ∧
      MvPolynomial.eval α ((MvPolynomial.X 2 - MvPolynomial.C 3) *
        (MvPolynomial.X 2 - MvPolynomial.C 4)) = 0 ∧
      MvPolynomial.eval α (MvPolynomial.X 0 - e.toMvPoly 5) = 0 ∧
      ¬ (exprLower B e ≤ canonicalLift α 0 ∧ canonicalLift α 0 ≤ exprUpper B e) := by
  let B : VarBounds (Fin 3) :=
    ⟨fun i ↦ if i = 0 then 0 else 3, fun _ ↦ 4⟩
  let e : IntLinExpr (Fin 3) :=
    ⟨0, Finsupp.single 1 1 + Finsupp.single 2 1⟩
  let α : Fin 3 → ZMod 5 := ![1, 3, 3]
  have hsup : (Finsupp.single (1 : Fin 3) (1 : ℤ) + Finsupp.single 2 1).support = {1, 2} := by
    ext i; fin_cases i <;> simp
  refine ⟨B, e, α, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · simp [α]
  · simp [α]
  · have hev : MvPolynomial.eval α (e.toMvPoly 5) = ((e.evalInt (canonicalLift α) : ℤ) : ZMod 5) :=
      eval_toMvPoly_eq_cast_evalInt e α
    have heint : e.evalInt (canonicalLift α) = 6 := by
      simp only [e, IntLinExpr.evalInt, Finsupp.sum, hsup, zero_add]
      rw [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
      simp only [Finsupp.add_apply, Finsupp.single_apply]
      decide
    rw [map_sub, MvPolynomial.eval_X, hev, heint]
    decide
  · have hlo : exprLower B e = 6 := by
      simp only [e, exprLower, Finsupp.sum, hsup, zero_add]
      rw [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
      simp only [Finsupp.add_apply, Finsupp.single_apply]
      decide
    have hval : canonicalLift α 0 = 1 := by decide
    omega

/-- Negative-underflow counterexample over `ZMod 5` for the unguarded literal second bound
rule (`main.tex:692-696`): with `y ∈ [1, 2]` and `E = -y`, we have `U(E) = -1`, yet
`(x, y) = (4, 1)` satisfies `x - (-y) = 0` in `ZMod 5` with `canonicalLift α x = 4 > -1`. -/
public theorem boundRule_eq_unguarded_underflow_zmod5 :
    ∃ (B : VarBounds (Fin 2)) (e : IntLinExpr (Fin 2)) (α : Fin 2 → ZMod 5),
      SatisfiesBounds B (canonicalLift α) ∧
      MvPolynomial.eval α ((MvPolynomial.X 1 - MvPolynomial.C 1) *
        (MvPolynomial.X 1 - MvPolynomial.C 2)) = 0 ∧
      MvPolynomial.eval α (MvPolynomial.X 0 - e.toMvPoly 5) = 0 ∧
      ¬ (exprLower B e ≤ canonicalLift α 0 ∧ canonicalLift α 0 ≤ exprUpper B e) := by
  let B : VarBounds (Fin 2) :=
    ⟨fun i ↦ if i = 0 then 0 else 1, fun i ↦ if i = 0 then 4 else 2⟩
  let e : IntLinExpr (Fin 2) := ⟨0, Finsupp.single 1 (-1)⟩
  let α : Fin 2 → ZMod 5 := ![4, 1]
  have hsup : (Finsupp.single (1 : Fin 2) (-1 : ℤ)).support = {1} := by
    ext i; fin_cases i <;> simp
  refine ⟨B, e, α, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · simp [α]
  · have hev : MvPolynomial.eval α (e.toMvPoly 5) = ((e.evalInt (canonicalLift α) : ℤ) : ZMod 5) :=
      eval_toMvPoly_eq_cast_evalInt e α
    have heint : e.evalInt (canonicalLift α) = -1 := by
      simp only [e, IntLinExpr.evalInt, Finsupp.sum, hsup, Finset.sum_singleton, zero_add]
      simp only [Finsupp.single_apply]
      decide
    rw [map_sub, MvPolynomial.eval_X, hev, heint]
    decide
  · have hhi : exprUpper B e = -1 := by
      simp only [e, exprUpper, Finsupp.sum, hsup, Finset.sum_singleton, zero_add]
      simp only [Finsupp.single_apply]
      decide
    have hval : canonicalLift α 0 = 4 := by decide
    omega

/-- Universal counterexample over EVERY prime field `ZMod p` for the unguarded literal
second bound rule (`main.tex:692-696`): with `y₁ = y₂ = p - 1` and `E = y₁ + y₂`,
`L(E) = 2(p - 1)`, while `x = y₁ + y₂` has `canonicalLift α x = p - 2 < 2(p - 1)`. -/
public theorem boundRule_eq_unguarded_counterexample (p : ℕ) [Fact p.Prime] :
    ∃ (B : VarBounds (Fin 3)) (e : IntLinExpr (Fin 3)) (α : Fin 3 → ZMod p),
      SatisfiesBounds B (canonicalLift α) ∧
      MvPolynomial.eval α (MvPolynomial.X 1 - MvPolynomial.C ((p - 1 : ℕ) : ZMod p)) = 0 ∧
      MvPolynomial.eval α (MvPolynomial.X 2 - MvPolynomial.C ((p - 1 : ℕ) : ZMod p)) = 0 ∧
      MvPolynomial.eval α (MvPolynomial.X 0 - e.toMvPoly p) = 0 ∧
      ¬ (exprLower B e ≤ canonicalLift α 0 ∧ canonicalLift α 0 ≤ exprUpper B e) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  let B : VarBounds (Fin 3) :=
    ⟨fun i ↦ if i = 0 then 0 else (p : ℤ) - 1, fun _ ↦ (p : ℤ) - 1⟩
  let e : IntLinExpr (Fin 3) := ⟨0, Finsupp.single 1 1 + Finsupp.single 2 1⟩
  let α : Fin 3 → ZMod p := ![(p - 2 : ℕ), (p - 1 : ℕ), (p - 1 : ℕ)]
  have hα0 : α 0 = ((p - 2 : ℕ) : ZMod p) := rfl
  have hα1 : α 1 = ((p - 1 : ℕ) : ZMod p) := rfl
  have hα2 : α 2 = ((p - 1 : ℕ) : ZMod p) := rfl
  have hval0 : ((α 0).val : ℤ) = (p : ℤ) - 2 := by
    have hlt : p - 2 < p := by omega
    rw [hα0, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    omega
  have hval1 : ((α 1).val : ℤ) = (p : ℤ) - 1 := by
    have hlt : p - 1 < p := by omega
    rw [hα1, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    omega
  have hval2 : ((α 2).val : ℤ) = (p : ℤ) - 1 := by
    have hlt : p - 1 < p := by omega
    rw [hα2, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    omega
  have hsup : (Finsupp.single (1 : Fin 3) (1 : ℤ) + Finsupp.single 2 1).support = {1, 2} := by
    ext i; fin_cases i <;> simp
  refine ⟨B, e, α, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · change 0 ≤ ((α 0).val : ℤ) ∧ ((α 0).val : ℤ) ≤ (p : ℤ) - 1; omega
    · change (p : ℤ) - 1 ≤ ((α 1).val : ℤ) ∧ ((α 1).val : ℤ) ≤ (p : ℤ) - 1; omega
    · change (p : ℤ) - 1 ≤ ((α 2).val : ℤ) ∧ ((α 2).val : ℤ) ≤ (p : ℤ) - 1; omega
  · simp [hα1]
  · simp [hα2]
  · have hev := eval_toMvPoly_eq_cast_evalInt e α
    have heint : e.evalInt (canonicalLift α) = 2 * ((p : ℤ) - 1) := by
      simp only [e, IntLinExpr.evalInt, Finsupp.sum, hsup, zero_add]
      rw [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
      simp only [Finsupp.add_apply, Finsupp.single_apply, canonicalLift, hval1, hval2,
        ↓reduceIte, show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 1 by decide]
      ring
    rw [map_sub, MvPolynomial.eval_X, hev, heint, sub_eq_zero]
    have h1 : α 0 = (((p : ℤ) - 2 : ℤ) : ZMod p) := by
      rw [hα0]
      have hcast : ((p - 2 : ℕ) : ℤ) = (p : ℤ) - 2 := by omega
      rw [← hcast, Int.cast_natCast]
    rw [h1]
    have hp0 : ((p : ℤ) : ZMod p) = 0 := by
      rw [Int.cast_natCast, ZMod.natCast_self]
    rw [Int.cast_sub, Int.cast_mul, Int.cast_sub, Int.cast_ofNat, Int.cast_one, hp0]
    ring
  · have hlo : exprLower B e = 2 * ((p : ℤ) - 1) := by
      simp only [e, exprLower, Finsupp.sum, hsup, zero_add]
      rw [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
      simp [B]
      ring
    simp only [canonicalLift, hval0, hlo]
    omega

/-- Sharp repaired Bound Deduction Rule 2 (`main.tex:692-696`):
when `x - E` is non-overflowing under valid bounds `B` (specifically
`-p + 1 ≤ L(x) - U(E) ∧ U(x) - L(E) ≤ p - 1`), the modular equation `x - E = 0` in `ZMod p`
implies `L(E) ≤ canonicalLift α x ≤ U(E)`. -/
public theorem boundRule_eq_nonOverflowing_sound {p : ℕ} [NeZero p]
    {B : VarBounds σ} {x : σ} {e : IntLinExpr σ} {α : σ → ZMod p}
    (hB : SatisfiesBounds B (canonicalLift α))
    (hlo_no : -(p : ℤ) + 1 ≤ B.lo x - exprUpper B e)
    (hhi_no : B.hi x - exprLower B e ≤ (p : ℤ) - 1)
    (heq : MvPolynomial.eval α (MvPolynomial.X x - e.toMvPoly p) = 0) :
    exprLower B e ≤ canonicalLift α x ∧ canonicalLift α x ≤ exprUpper B e := by
  have hx_mem := hB x
  have he_mem := evalInt_mem_exprBounds hB e
  have hcast : ((canonicalLift α x - e.evalInt (canonicalLift α) : ℤ) : ZMod p) = 0 := by
    rw [Int.cast_sub, ← eval_toMvPoly_eq_cast_evalInt e α]
    simp only [canonicalLift, Int.cast_natCast, ZMod.natCast_zmod_val]
    simpa [map_sub, MvPolynomial.eval_X] using heq
  have hdiff_zero : canonicalLift α x - e.evalInt (canonicalLift α) = 0 :=
    (nonOverflowing_eq_zero_iff (NeZero.pos p) (by linarith) (by linarith)).mp hcast
  have hx_eq : canonicalLift α x = e.evalInt (canonicalLift α) := sub_eq_zero.mp hdiff_zero
  rw [hx_eq]
  exact he_mem

/-- Range-guard corollary of the repaired Bound Deduction Rule 2 (`main.tex:692-696`):
whenever `0 ≤ L(E)` and `U(E) ≤ p - 1`, `x - E = 0` in `ZMod p` implies
`L(E) ≤ canonicalLift α x ≤ U(E)` (with no tighter prior bounds on `x` required). -/
public theorem boundRule_eq_range_sound {p : ℕ} [NeZero p]
    {B : VarBounds σ} {x : σ} {e : IntLinExpr σ} {α : σ → ZMod p}
    (hB : SatisfiesBounds B (canonicalLift α))
    (h0 : 0 ≤ exprLower B e) (hp : exprUpper B e ≤ (p : ℤ) - 1)
    (heq : MvPolynomial.eval α (MvPolynomial.X x - e.toMvPoly p) = 0) :
    exprLower B e ≤ canonicalLift α x ∧ canonicalLift α x ≤ exprUpper B e := by
  have hx_triv := canonicalLift_satisfies_trivialBounds α x
  have he_mem := evalInt_mem_exprBounds hB e
  have hcast : ((canonicalLift α x - e.evalInt (canonicalLift α) : ℤ) : ZMod p) = 0 := by
    rw [Int.cast_sub, ← eval_toMvPoly_eq_cast_evalInt e α]
    simp only [canonicalLift, Int.cast_natCast, ZMod.natCast_zmod_val]
    simpa [map_sub, MvPolynomial.eval_X] using heq
  have hlo : -(p : ℤ) + 1 ≤ canonicalLift α x - e.evalInt (canonicalLift α) := by
    simp only [trivialBounds] at hx_triv; linarith
  have hhi : canonicalLift α x - e.evalInt (canonicalLift α) ≤ (p : ℤ) - 1 := by
    simp only [trivialBounds] at hx_triv; linarith
  have hdiff_zero : canonicalLift α x - e.evalInt (canonicalLift α) = 0 :=
    (nonOverflowing_eq_zero_iff (NeZero.pos p) hlo hhi).mp hcast
  rw [sub_eq_zero.mp hdiff_zero]
  exact he_mem

end BoundsAndRules

section ConflictExplanation

variable {σ : Type*} {p : ℕ}

/-- Linear Integer Arithmetic (LIA) constraints produced by the integer linear module
(`main.tex:708-716`): lower/upper variable bounds and non-overflowing linear equations
and disequations. -/
public inductive IntLit (σ : Type*) : Type _
  | bound (x : σ) (lo hi : ℤ)
  | linEq (e : IntLinExpr σ)
  | linNe (e : IntLinExpr σ)

/-- Satisfaction of a LIA literal under an integer assignment `β : σ → ℤ`. -/
public def SatIntLit (β : σ → ℤ) : IntLit σ → Prop
  | .bound x lo hi => lo ≤ β x ∧ β x ≤ hi
  | .linEq e => e.evalInt β = 0
  | .linNe e => e.evalInt β ≠ 0

/-- Constructor equation for `SatIntLit` on variable bounds. -/
@[simp]
public theorem satIntLit_bound (β : σ → ℤ) (x : σ) (lo hi : ℤ) :
    SatIntLit β (.bound x lo hi) ↔ lo ≤ β x ∧ β x ≤ hi := by rfl

/-- Constructor equation for `SatIntLit` on integer linear equations. -/
@[simp]
public theorem satIntLit_linEq (β : σ → ℤ) (e : IntLinExpr σ) :
    SatIntLit β (.linEq e) ↔ e.evalInt β = 0 := by rfl

/-- Constructor equation for `SatIntLit` on integer linear disequations. -/
@[simp]
public theorem satIntLit_linNe (β : σ → ℤ) (e : IntLinExpr σ) :
    SatIntLit β (.linNe e) ↔ e.evalInt β ≠ 0 := by rfl

/-- A `ZMod p`-explanation `J ⊆ A` soundly justifies a LIA literal `c` if every `ZMod p`-model
of `J` canonically lifts to an integer assignment satisfying `c` (`main.tex:711-716`). -/
public def IsIntLitExplanation (A J : List (PolyLit σ p)) (c : IntLit σ) : Prop :=
  (∀ ℓ ∈ J, ℓ ∈ A) ∧ ∀ α : σ → ZMod p, SatConj α J → SatIntLit (canonicalLift α) c

/-- Proof-carrying bound derivation tracking the supporting `ZMod p`-literals `J ⊆ A`
(`main.tex:678-716`), using the repaired non-overflowing Rule 2. -/
public inductive BoundDeriv (A : List (PolyLit σ p)) :
    σ → ℤ → ℤ → List (PolyLit σ p) → Prop
  | trivial (x : σ) : BoundDeriv A x 0 ((p : ℤ) - 1) []
  | roots {n : ℕ} (hn : 0 < n) (roots : Fin n → ZMod p)
      (hmono : ∀ i j : Fin n, i ≤ j → (roots i).val ≤ (roots j).val)
      (x : σ)
      (hmem : eqZeroLit (∏ i : Fin n, (MvPolynomial.X x - MvPolynomial.C (roots i))) ∈ A) :
      BoundDeriv A x ((roots ⟨0, hn⟩).val : ℤ)
        ((roots ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).val : ℤ)
        [eqZeroLit (∏ i : Fin n, (MvPolynomial.X x - MvPolynomial.C (roots i)))]
  | tighten {x : σ} {l₁ u₁ l₂ u₂ : ℤ} {J₁ J₂ : List (PolyLit σ p)}
      (h₁ : BoundDeriv A x l₁ u₁ J₁) (h₂ : BoundDeriv A x l₂ u₂ J₂) :
      BoundDeriv A x (max l₁ l₂) (min u₁ u₂) (J₁ ++ J₂)
  | eqProp {x : σ} (e : IntLinExpr σ) (B : VarBounds σ)
      (Jvar : σ → List (PolyLit σ p))
      (hvars : ∀ y ∈ e.coeffs.support, BoundDeriv A y (B.lo y) (B.hi y) (Jvar y))
      (h0 : 0 ≤ exprLower B e) (hp : exprUpper B e ≤ (p : ℤ) - 1)
      (heq : eqZeroLit (MvPolynomial.X x - e.toMvPoly p) ∈ A) :
      BoundDeriv A x (exprLower B e) (exprUpper B e)
        (eqZeroLit (MvPolynomial.X x - e.toMvPoly p) :: e.coeffs.support.toList.flatMap Jvar)

private lemma support_bounds_extend [Fact p.Prime] {A : List (PolyLit σ p)}
    (e : IntLinExpr σ) (B : VarBounds σ) (Jvar : σ → List (PolyLit σ p))
    (hvars : ∀ y ∈ e.coeffs.support, IsIntLitExplanation A (Jvar y) (.bound y (B.lo y) (B.hi y)))
    {α : σ → ZMod p} (hα : SatConj α (e.coeffs.support.toList.flatMap Jvar)) :
    ∃ B' : VarBounds σ,
      SatisfiesBounds B' (canonicalLift α) ∧
        exprLower B' e = exprLower B e ∧ exprUpper B' e = exprUpper B e := by
  classical
  refine ⟨⟨fun y ↦ if y ∈ e.coeffs.support then B.lo y else 0,
           fun y ↦ if y ∈ e.coeffs.support then B.hi y else (p : ℤ) - 1⟩, ?_, ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ e.coeffs.support
    · simp only [hy, ↓reduceIte]
      have hsub : SatConj α (Jvar y) := (satConj_iff _ _).mpr fun ℓ hℓ ↦
        (satConj_iff _ _).mp hα ℓ (List.mem_flatMap.mpr ⟨y, Finset.mem_toList.mpr hy, hℓ⟩)
      exact (hvars y hy).2 α hsub
    · simp only [hy, ↓reduceIte]
      exact canonicalLift_satisfies_trivialBounds α y
  · simp only [exprLower, Finsupp.sum]
    congr 1
    refine Finset.sum_congr rfl fun y hy ↦ by simp [hy]
  · simp only [exprUpper, Finsupp.sum]
    congr 1
    refine Finset.sum_congr rfl fun y hy ↦ by simp [hy]

/-- Soundness of proof-carrying bound derivations (`main.tex:703, 712`):
every derived bound `(x, lo, hi)` with explanation `J` satisfies `IsIntLitExplanation A J`. -/
public theorem boundDeriv_sound [Fact p.Prime] {A J : List (PolyLit σ p)} {x : σ} {lo hi : ℤ}
    (h : BoundDeriv A x lo hi J) :
    IsIntLitExplanation A J (.bound x lo hi) := by
  induction h with
  | trivial x =>
    refine ⟨fun _ hmem ↦ (nomatch hmem), fun α _ ↦ ?_⟩
    exact canonicalLift_satisfies_trivialBounds α x
  | roots hn roots hmono x hmem =>
    refine ⟨fun e he ↦ ?_, fun α hα ↦ ?_⟩
    · rw [List.mem_singleton] at he; subst he; exact hmem
    · have h0 := (satConj_iff _ _).mp hα _ (List.mem_singleton_self _)
      exact boundRule_roots_sound hn roots hmono x α ((satLit_eqZeroLit α _).mp h0)
  | tighten _ _ ih₁ ih₂ =>
    refine ⟨fun e he ↦ ?_, fun α hα ↦ ?_⟩
    · rcases List.mem_append.mp he with he | he
      · exact ih₁.1 e he
      · exact ih₂.1 e he
    · rw [satConj_append] at hα
      have ⟨h1l, h1u⟩ := ih₁.2 α hα.1
      have ⟨h2l, h2u⟩ := ih₂.2 α hα.2
      exact ⟨max_le h1l h2l, le_min h1u h2u⟩
  | @eqProp x₀ e B Jvar _ h0 hp heq ih =>
    refine ⟨?_, ?_⟩
    · intro ℓ hℓ
      rcases List.mem_cons.mp hℓ with rfl | hℓ
      · exact heq
      · rw [List.mem_flatMap] at hℓ
        rcases hℓ with ⟨y, hy, hℓy⟩
        exact (ih y (Finset.mem_toList.mp hy)).1 ℓ hℓy
    · intro α hα
      rw [satConj_cons] at hα
      have heq_sat : MvPolynomial.eval α (MvPolynomial.X x₀ - e.toMvPoly p) = 0 :=
        (satLit_eqZeroLit α _).mp hα.1
      rcases support_bounds_extend e B Jvar ih hα.2 with ⟨B', hB', hlo_eq, hhi_eq⟩
      rw [← hlo_eq, ← hhi_eq]
      exact boundRule_eq_range_sound hB' (hlo_eq ▸ h0) (hhi_eq ▸ hp) heq_sat

/-- Soundness of non-overflowing linear equation justification (`main.tex:713`):
combining the asserted equation `e = 0` with the explanations of the variable bounds on
`e.coeffs.support` justifies the integer equation `e.evalInt β = 0`. -/
public theorem nonOverflowing_linEq_explain [Fact p.Prime] {A : List (PolyLit σ p)}
    (e : IntLinExpr σ) (B : VarBounds σ) (Jvar : σ → List (PolyLit σ p))
    (hvars : ∀ y ∈ e.coeffs.support, IsIntLitExplanation A (Jvar y) (.bound y (B.lo y) (B.hi y)))
    (hno : IsNonOverflowing p B e)
    (heq : eqZeroLit (e.toMvPoly p) ∈ A) :
    IsIntLitExplanation A
      (eqZeroLit (e.toMvPoly p) :: e.coeffs.support.toList.flatMap Jvar) (.linEq e) := by
  refine ⟨?_, ?_⟩
  · intro ℓ hℓ
    rcases List.mem_cons.mp hℓ with rfl | hℓ
    · exact heq
    · rw [List.mem_flatMap] at hℓ
      rcases hℓ with ⟨y, hy, hℓy⟩
      exact (hvars y (Finset.mem_toList.mp hy)).1 ℓ hℓy
  · intro α hα
    rw [satConj_cons] at hα
    rcases support_bounds_extend e B Jvar hvars hα.2 with ⟨B', hB', hlo_eq, hhi_eq⟩
    have hno' : IsNonOverflowing p B' e := ⟨hlo_eq ▸ hno.1, hhi_eq ▸ hno.2⟩
    exact (evalInt_eq_zero_iff_of_nonOverflowing hno' hB').mp ((satLit_eqZeroLit α _).mp hα.1)

/-- Soundness of non-overflowing linear disequation justification (`main.tex:713`). -/
public theorem nonOverflowing_linNe_explain [Fact p.Prime] {A : List (PolyLit σ p)}
    (e : IntLinExpr σ) (B : VarBounds σ) (Jvar : σ → List (PolyLit σ p))
    (hvars : ∀ y ∈ e.coeffs.support, IsIntLitExplanation A (Jvar y) (.bound y (B.lo y) (B.hi y)))
    (hno : IsNonOverflowing p B e)
    (hne : neZeroLit (e.toMvPoly p) ∈ A) :
    IsIntLitExplanation A
      (neZeroLit (e.toMvPoly p) :: e.coeffs.support.toList.flatMap Jvar) (.linNe e) := by
  refine ⟨?_, ?_⟩
  · intro ℓ hℓ
    rcases List.mem_cons.mp hℓ with rfl | hℓ
    · exact hne
    · rw [List.mem_flatMap] at hℓ
      rcases hℓ with ⟨y, hy, hℓy⟩
      exact (hvars y (Finset.mem_toList.mp hy)).1 ℓ hℓy
  · intro α hα
    rw [satConj_cons] at hα
    rcases support_bounds_extend e B Jvar hvars hα.2 with ⟨B', hB', hlo_eq, hhi_eq⟩
    have hno' : IsNonOverflowing p B' e := ⟨hlo_eq ▸ hno.1, hhi_eq ▸ hno.2⟩
    exact (evalInt_ne_zero_iff_of_nonOverflowing hno' hB').mp ((satLit_neZeroLit α _).mp hα.1)

/-- LIA unsatisfiable-core explanation soundness (`main.tex:708-716`):
replacing every LIA literal in an unsatisfiable core `UC` by its recorded `ZMod p`-explanation
produces a sound conflict explanation `UC.flatMap explain ⊆ A` in `ZMod p`. -/
public theorem lia_unsat_core_explanation_sound {A : List (PolyLit σ p)}
    (UC : List (IntLit σ)) (explain : IntLit σ → List (PolyLit σ p))
    (hexp : ∀ c ∈ UC, IsIntLitExplanation A (explain c) c)
    (hunsat : ¬ ∃ β : σ → ℤ, ∀ c ∈ UC, SatIntLit β c) :
    IsConflictExplanation A (UC.flatMap explain) := by
  rw [isConflictExplanation_iff, conjSat_iff]
  refine ⟨?_, ?_⟩
  · intro ℓ hℓ
    rw [List.mem_flatMap] at hℓ
    rcases hℓ with ⟨c, hc, hℓc⟩
    exact (hexp c hc).1 ℓ hℓc
  · rintro ⟨α, hα⟩
    apply hunsat
    refine ⟨canonicalLift α, fun c hc ↦ ?_⟩
    have hsub : SatConj α (explain c) := (satConj_iff _ _).mpr fun ℓ hℓ ↦
      (satConj_iff _ _).mp hα ℓ (List.mem_flatMap.mpr ⟨c, hc, hℓ⟩)
    exact (hexp c hc).2 α hsub

end ConflictExplanation

section Example5

/-- Uniqueness of `n`-bit binary representation in `ℤ`: if `x, y : Fin n → ℤ` take values
in `{0, 1}` and have equal binary sums `∑ 2^j xⱼ = ∑ 2^j yⱼ`, then `x = y`. -/
public theorem binary_representation_unique :
    ∀ {n : ℕ} {x y : Fin n → ℤ},
      (∀ j : Fin n, 0 ≤ x j ∧ x j ≤ 1) →
      (∀ j : Fin n, 0 ≤ y j ∧ y j ≤ 1) →
      (∑ j : Fin n, (2 : ℤ) ^ j.val * x j = ∑ j : Fin n, (2 : ℤ) ^ j.val * y j) →
      x = y
  | 0, _, _, _, _, _ => funext fun j ↦ j.elim0
  | n + 1, x, y, hx, hy, hsum => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ', mul_assoc,
      ← Finset.mul_sum] at hsum
    have hx0 := hx 0
    have hy0 := hy 0
    have h0eq : x 0 = y 0 := by omega
    have htail_sum :
        ∑ j : Fin n, (2 : ℤ) ^ j.val * x j.succ = ∑ j : Fin n, (2 : ℤ) ^ j.val * y j.succ := by
      linarith
    have htail := binary_representation_unique
      (fun j ↦ hx j.succ) (fun j ↦ hy j.succ) htail_sum
    funext j
    refine Fin.cases h0eq (fun k ↦ congrFun htail k) j

/-- Bound on an `n`-bit binary sum: `0 ≤ ∑ 2^j xⱼ ≤ 2^n - 1` when `0 ≤ xⱼ ≤ 1`. -/
public theorem binary_sum_bounds :
    ∀ {n : ℕ} {x : Fin n → ℤ}, (∀ j : Fin n, 0 ≤ x j ∧ x j ≤ 1) →
      0 ≤ ∑ j : Fin n, (2 : ℤ) ^ j.val * x j ∧
      ∑ j : Fin n, (2 : ℤ) ^ j.val * x j ≤ (2 : ℤ) ^ n - 1
  | 0, _, _ => by simp
  | n + 1, x, hx => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ', mul_assoc,
      ← Finset.mul_sum]
    have hx0 := hx 0
    have htail := binary_sum_bounds (fun j : Fin n ↦ hx j.succ)
    have : (2 : ℤ) ^ (n + 1) = 2 * (2 : ℤ) ^ n := by ring
    constructor <;> linarith

/-- Variables of Example 5 (`main.tex:547-665`): `Sum.inl ()` is `in`,
`Sum.inr (Sum.inl j)` is `xⱼ`, and `Sum.inr (Sum.inr j)` is `yⱼ`. -/
public abbrev Ex5Var (n : ℕ) : Type := Unit ⊕ Fin n ⊕ Fin n

/-- Example 5 (`main.tex:547-665`): for any `n : ℕ`, prime `p > 2 ^ n - 1`, and index
`i : Fin n`, the literal assignment `xⱼ(xⱼ - 1) = 0`, `yⱼ(yⱼ - 1) = 0`,
`in = ∑ 2^j xⱼ`, `in = ∑ 2^j yⱼ`, `xᵢ ≠ yᵢ` is non-overflowing and unsatisfiable in `ZMod p`. -/
public theorem example5_unsat {n p : ℕ} [Fact p.Prime] (hp : 2 ^ n - 1 < p) (i : Fin n) :
    let vIn : Ex5Var n := Sum.inl ()
    let vX : Fin n → Ex5Var n := fun j ↦ Sum.inr (Sum.inl j)
    let vY : Fin n → Ex5Var n := fun j ↦ Sum.inr (Sum.inr j)
    ¬ ∃ α : Ex5Var n → ZMod p,
        (∀ j : Fin n, α (vX j) * (α (vX j) - 1) = 0) ∧
        (∀ j : Fin n, α (vY j) * (α (vY j) - 1) = 0) ∧
        α vIn = ∑ j : Fin n, ((2 : ZMod p) ^ j.val) * α (vX j) ∧
        α vIn = ∑ j : Fin n, ((2 : ZMod p) ^ j.val) * α (vY j) ∧
        α (vX i) ≠ α (vY i) := by
  intro vIn vX vY
  rintro ⟨α, hxb, hyb, hsumX, hsumY, hne⟩
  have hx_bound : ∀ j : Fin n, 0 ≤ canonicalLift α (vX j) ∧ canonicalLift α (vX j) ≤ 1 := by
    intro j
    rcases mul_eq_zero.mp (hxb j) with h0 | h1
    · simp [canonicalLift, h0]
    · have h1' : α (vX j) = 1 := sub_eq_zero.mp h1
      have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
      simp only [canonicalLift, h1', ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp1]
      omega
  have hy_bound : ∀ j : Fin n, 0 ≤ canonicalLift α (vY j) ∧ canonicalLift α (vY j) ≤ 1 := by
    intro j
    rcases mul_eq_zero.mp (hyb j) with h0 | h1
    · simp [canonicalLift, h0]
    · have h1' : α (vY j) = 1 := sub_eq_zero.mp h1
      have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
      simp only [canonicalLift, h1', ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp1]
      omega
  have hin_bound := canonicalLift_satisfies_trivialBounds α vIn
  have hbx := binary_sum_bounds hx_bound
  have hby := binary_sum_bounds hy_bound
  have h2n_lt : (2 : ℤ) ^ n - 1 < (p : ℤ) := by
    have hpow_pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hcast : ((2 ^ n : ℕ) : ℤ) = (2 : ℤ) ^ n := by push_cast; rfl
    omega
  -- Non-overflowing lift of `in - ∑ 2^j xⱼ = 0`.
  have hdiffX_cast :
      ((canonicalLift α vIn - ∑ j : Fin n, (2 : ℤ) ^ j.val * canonicalLift α (vX j) : ℤ) :
        ZMod p) = 0 := by
    push_cast
    simp only [canonicalLift, Int.cast_natCast, ZMod.natCast_zmod_val, hsumX, sub_self]
  have hdiffX_int :
      canonicalLift α vIn - ∑ j : Fin n, (2 : ℤ) ^ j.val * canonicalLift α (vX j) = 0 := by
    refine (nonOverflowing_eq_zero_iff (Fact.out : p.Prime).pos ?_ ?_).mp hdiffX_cast
    · simp only [trivialBounds] at hin_bound; linarith
    · simp only [trivialBounds] at hin_bound; linarith
  -- Non-overflowing lift of `in - ∑ 2^j yⱼ = 0`.
  have hdiffY_cast :
      ((canonicalLift α vIn - ∑ j : Fin n, (2 : ℤ) ^ j.val * canonicalLift α (vY j) : ℤ) :
        ZMod p) = 0 := by
    push_cast
    simp only [canonicalLift, Int.cast_natCast, ZMod.natCast_zmod_val, hsumY, sub_self]
  have hdiffY_int :
      canonicalLift α vIn - ∑ j : Fin n, (2 : ℤ) ^ j.val * canonicalLift α (vY j) = 0 := by
    refine (nonOverflowing_eq_zero_iff (Fact.out : p.Prime).pos ?_ ?_).mp hdiffY_cast
    · simp only [trivialBounds] at hin_bound; linarith
    · simp only [trivialBounds] at hin_bound; linarith
  have heq_sums :
      ∑ j : Fin n, (2 : ℤ) ^ j.val * canonicalLift α (vX j) =
      ∑ j : Fin n, (2 : ℤ) ^ j.val * canonicalLift α (vY j) := by linarith
  have heq_bits := binary_representation_unique hx_bound hy_bound heq_sums
  have hval_eq : (α (vX i)).val = (α (vY i)).val := by
    have := congrFun heq_bits i
    simp only [canonicalLift] at this
    omega
  exact hne ((ZMod.val_injective p) hval_eq)

end Example5

end Papers.arxiv_2604_26709

end
