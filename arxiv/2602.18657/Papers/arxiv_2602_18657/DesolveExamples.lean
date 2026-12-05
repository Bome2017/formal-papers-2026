module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tate Rowney, Riyaz Ahuja, Jeremy Avigad,
   Sean Welleck, "DSLean: A Framework for Type-Correct Interoperability Between Lean 4 and
   External DSLs", arXiv:2602.18657, https://arxiv.org/abs/2602.18657. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-!
# Section 5.2 Case Study: `desolve` Ordinary Differential Equation Examples

This module formalizes the `isODEsolution` general-solution predicate described in Section 5.2
(`main.tex:450`) and proves all three ordinary differential equation general-solution examples from
Section 5.2 (`main.tex:411-485`) of Tate Rowney, Riyaz Ahuja, Jeremy Avigad, and Sean Welleck,
*"DSLean: A Framework for Type-Correct Interoperability Between Lean 4 and External DSLs"*
(`arXiv:2602.18657`).

Unlike the paper's `desolve` tactic prototype—which treated SageMath as an oracle axiom
(`main.tex:483`)—all three ODE general-solution characterizations are proved here unconditionally
under standard Lean axioms using Mathlib's mean-value and exponential differentiation theorems.

## Main definitions

* `IsODESolution`: general-solution predicate for first-order ODEs over differentiable functions
  `ℝ → ℝ` modulo up to three integration constants (`main.tex:450`).
* `IsSecondOrderODESolution`: general-solution predicate for second-order ODEs over twice
  differentiable functions `ℝ → ℝ` modulo up to three integration constants (`main.tex:428, 450`).

## Main results

* `desolve_example_1` and `desolve_example_1_unconditional`: general solution `C + x` of
  `deriv y x = 1` (`main.tex:417-420`).
* `desolve_example_2`: general solution `(C + Real.exp x) * Real.exp (-x)` of
  `deriv y x + y x = 1` (`main.tex:422-425`).
* `desolve_example_3`: general solution `Real.exp (-x) * (K2 * x + K1)` of
  `deriv (deriv y) x + 2 * deriv y x + y x = 0` (`main.tex:428-435`).
* `desolve_example_3_goal_equiv`: algebraic equivalence of the SageMath output and target family
  (`main.tex:432-435`).
-/

public section

namespace Papers.arxiv_2602_18657

/-- General-solution predicate for a first-order ODE (`main.tex:450`): the differentiable
functions `y : ℝ → ℝ` satisfying `∀ x, eq x y` are precisely the family `sol C K1 K2` as the up
to three integration constants `C, K1, K2 : ℝ` vary. -/
def IsODESolution (eq : ℝ → (ℝ → ℝ) → Prop) (sol : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ y : ℝ → ℝ, (Differentiable ℝ y ∧ ∀ x : ℝ, eq x y) ↔ ∃ C K1 K2 : ℝ, y = sol C K1 K2

/-- General-solution predicate for a second-order ODE (`main.tex:428, 450`): the twice
differentiable functions `y : ℝ → ℝ` satisfying `∀ x, eq x y` are precisely the family `sol C K1 K2`
as the up to three integration constants `C, K1, K2 : ℝ` vary. -/
def IsSecondOrderODESolution (eq : ℝ → (ℝ → ℝ) → Prop) (sol : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ y : ℝ → ℝ,
    (Differentiable ℝ y ∧ Differentiable ℝ (deriv y) ∧ ∀ x : ℝ, eq x y) ↔
      ∃ C K1 K2 : ℝ, y = sol C K1 K2

/-- Characterization of `IsODESolution`. -/
theorem isODESolution_iff {eq : ℝ → (ℝ → ℝ) → Prop} {sol : ℝ → ℝ → ℝ → ℝ → ℝ} :
    IsODESolution eq sol ↔
      ∀ y : ℝ → ℝ, (Differentiable ℝ y ∧ ∀ x : ℝ, eq x y) ↔ ∃ C K1 K2 : ℝ, y = sol C K1 K2 :=
  Iff.rfl

/-- Characterization of `IsSecondOrderODESolution`. -/
theorem isSecondOrderODESolution_iff {eq : ℝ → (ℝ → ℝ) → Prop} {sol : ℝ → ℝ → ℝ → ℝ → ℝ} :
    IsSecondOrderODESolution eq sol ↔
      ∀ y : ℝ → ℝ,
        (Differentiable ℝ y ∧ Differentiable ℝ (deriv y) ∧ ∀ x : ℝ, eq x y) ↔
          ∃ C K1 K2 : ℝ, y = sol C K1 K2 :=
  Iff.rfl

/-- First `desolve` example (`main.tex:417-420`): the general solution of `deriv y x = 1` is
`fun C _ _ x ↦ C + x`. -/
theorem desolve_example_1 :
    IsODESolution (fun x y ↦ deriv y x = 1) (fun C _ _ x ↦ C + x) := by
  intro y
  constructor
  · rintro ⟨hy, hode⟩
    let g : ℝ → ℝ := fun x ↦ y x - x
    have hg : Differentiable ℝ g := hy.sub differentiable_id
    have hdg : ∀ x : ℝ, deriv g x = 0 := by
      intro x
      have hd : HasDerivAt g (deriv y x - 1) x := (hy x).hasDerivAt.sub (hasDerivAt_id x)
      rw [hd.deriv, hode x, sub_self]
    refine ⟨y 0, 0, 0, ?_⟩
    funext x
    have hconst : g x = g 0 := is_const_of_deriv_eq_zero hg hdg x 0
    simp only [g, sub_zero] at hconst
    linarith
  · rintro ⟨C, _, _, rfl⟩
    refine ⟨(differentiable_const C).add differentiable_id, fun x ↦ ?_⟩
    dsimp only
    have hd : HasDerivAt (fun t : ℝ ↦ C + t) (0 + 1) x :=
      (hasDerivAt_const x C).add (hasDerivAt_id x)
    rw [hd.deriv, zero_add]

/-- Strengthened hypothesis-free form of `desolve_example_1` (`main.tex:417-420`): because Mathlib's
`deriv` returns `0` at points of non-differentiability, `∀ x, deriv y x = 1` automatically forces
`Differentiable ℝ y`. -/
theorem desolve_example_1_unconditional (y : ℝ → ℝ) :
    (∀ x : ℝ, deriv y x = 1) ↔ ∃ C : ℝ, y = fun x ↦ C + x := by
  constructor
  · intro hode
    have hy : Differentiable ℝ y := by
      intro x
      by_contra hnd
      have h0 : deriv y x = 0 := deriv_zero_of_not_differentiableAt hnd
      rw [hode x] at h0
      exact one_ne_zero h0
    rcases (desolve_example_1 y).mp ⟨hy, hode⟩ with ⟨C, _, _, hEq⟩
    exact ⟨C, hEq⟩
  · rintro ⟨C, rfl⟩
    exact ((desolve_example_1 _).mpr ⟨C, 0, 0, rfl⟩).2

/-- Second `desolve` example (`main.tex:422-425`): the general solution of
`deriv y x + y x = 1` is `fun C _ _ x ↦ (C + Real.exp x) * Real.exp (-x)`. -/
theorem desolve_example_2 :
    IsODESolution (fun x y ↦ deriv y x + y x = 1)
      (fun C _ _ x ↦ (C + Real.exp x) * Real.exp (-x)) := by
  intro y
  constructor
  · rintro ⟨hy, hode⟩
    let g : ℝ → ℝ := fun x ↦ y x * Real.exp x - Real.exp x
    have hg : Differentiable ℝ g := (hy.mul Real.differentiable_exp).sub Real.differentiable_exp
    have hdg : ∀ x : ℝ, deriv g x = 0 := by
      intro x
      have hd1 : HasDerivAt (fun t : ℝ ↦ y t * Real.exp t)
          (deriv y x * Real.exp x + y x * Real.exp x) x :=
        (hy x).hasDerivAt.mul (Real.hasDerivAt_exp x)
      have hd : HasDerivAt g
          (deriv y x * Real.exp x + y x * Real.exp x - Real.exp x) x :=
        hd1.sub (Real.hasDerivAt_exp x)
      rw [hd.deriv]
      have hfactor : deriv y x * Real.exp x + y x * Real.exp x - Real.exp x =
          (deriv y x + y x - 1) * Real.exp x := by ring
      rw [hfactor, hode x, sub_self, zero_mul]
    refine ⟨y 0 - 1, 0, 0, ?_⟩
    funext x
    have hconst : g x = g 0 := is_const_of_deriv_eq_zero hg hdg x 0
    simp only [g, Real.exp_zero, mul_one] at hconst
    have hmul : y x * Real.exp x = (y 0 - 1) + Real.exp x := by linarith
    have hexp : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc
      y x = y x * (Real.exp x * Real.exp (-x)) := by rw [hexp, mul_one]
      _ = (y x * Real.exp x) * Real.exp (-x) := by rw [mul_assoc]
      _ = (y 0 - 1 + Real.exp x) * Real.exp (-x) := by rw [hmul]
  · rintro ⟨C, _, _, rfl⟩
    have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ (C + Real.exp t) * Real.exp (-t))
        (1 - (C + Real.exp x) * Real.exp (-x)) x := by
      intro x
      have h1 : HasDerivAt (fun t : ℝ ↦ C + Real.exp t) (0 + Real.exp x) x :=
        (hasDerivAt_const x C).add (Real.hasDerivAt_exp x)
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
        (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
      have hprod := h1.mul h2
      have hexp : Real.exp x * Real.exp (-x) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      convert hprod using 1
      calc
        1 - (C + Real.exp x) * Real.exp (-x)
            = Real.exp x * Real.exp (-x) - (C + Real.exp x) * Real.exp (-x) := by rw [hexp]
        _ = (0 + Real.exp x) * Real.exp (-x) + (C + Real.exp x) * (Real.exp (-x) * -1) := by ring
    refine ⟨fun x ↦ (hderiv x).differentiableAt, fun x ↦ ?_⟩
    dsimp only
    rw [(hderiv x).deriv]
    ring

/-- Third `desolve` example (`main.tex:428-435`): the general solution of the second-order linear
ODE `deriv (deriv y) x + 2 * deriv y x + y x = 0` is
`fun _ K1 K2 x ↦ Real.exp (-x) * (K2 * x + K1)`. -/
theorem desolve_example_3 :
    IsSecondOrderODESolution (fun x y ↦ deriv (deriv y) x + 2 * deriv y x + y x = 0)
      (fun _ K1 K2 x ↦ Real.exp (-x) * (K2 * x + K1)) := by
  intro y
  constructor
  · rintro ⟨hy, hdy, hode⟩
    let z : ℝ → ℝ := fun x ↦ Real.exp x * y x
    have hz_deriv : ∀ x : ℝ,
        HasDerivAt z (Real.exp x * (y x + deriv y x)) x := by
      intro x
      have hd := (Real.hasDerivAt_exp x).mul (hy x).hasDerivAt
      convert hd using 1
      ring
    have hz_diff : Differentiable ℝ z := fun x ↦ (hz_deriv x).differentiableAt
    have hdz_eq : deriv z = fun x ↦ Real.exp x * (y x + deriv y x) := by
      funext x
      exact (hz_deriv x).deriv
    have hdz_deriv : ∀ x : ℝ, HasDerivAt (deriv z) 0 x := by
      intro x
      rw [hdz_eq]
      have hd : HasDerivAt (fun t : ℝ ↦ Real.exp t * (y t + deriv y t))
          (Real.exp x * (y x + deriv y x) +
            Real.exp x * (deriv y x + deriv (deriv y) x)) x :=
        (Real.hasDerivAt_exp x).mul ((hy x).hasDerivAt.add (hdy x).hasDerivAt)
      convert hd using 1
      have hfactor : Real.exp x * (y x + deriv y x) +
          Real.exp x * (deriv y x + deriv (deriv y) x) =
          Real.exp x * (deriv (deriv y) x + 2 * deriv y x + y x) := by ring
      have hode_x : deriv (deriv y) x + 2 * deriv y x + y x = 0 := hode x
      rw [hfactor, hode_x, mul_zero]
    have hdz_diff : Differentiable ℝ (deriv z) := fun x ↦ (hdz_deriv x).differentiableAt
    have hddz : ∀ x : ℝ, deriv (deriv z) x = 0 := fun x ↦ (hdz_deriv x).deriv
    let K2 : ℝ := deriv z 0
    have hdz_const : ∀ x : ℝ, deriv z x = K2 :=
      fun x ↦ is_const_of_deriv_eq_zero hdz_diff hddz x 0
    let w : ℝ → ℝ := fun x ↦ z x - K2 * x
    have hw_diff : Differentiable ℝ w :=
      hz_diff.sub ((differentiable_const K2).mul differentiable_id)
    have hdw : ∀ x : ℝ, deriv w x = 0 := by
      intro x
      have hd_lin : HasDerivAt (fun t : ℝ ↦ K2 * t) (K2 * 1) x :=
        (hasDerivAt_id x).const_mul K2
      have hd : HasDerivAt w (deriv z x - K2 * 1) x := (hz_diff x).hasDerivAt.sub hd_lin
      rw [hd.deriv, mul_one, hdz_const x, sub_self]
    let K1 : ℝ := z 0
    refine ⟨0, K1, K2, ?_⟩
    funext x
    have hw_const : w x = w 0 := is_const_of_deriv_eq_zero hw_diff hdw x 0
    simp only [w, mul_zero, sub_zero] at hw_const
    have hz_val : Real.exp x * y x = K2 * x + K1 := by
      change z x = K2 * x + z 0
      linarith
    have hexp : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc
      y x = (Real.exp (-x) * Real.exp x) * y x := by rw [hexp, one_mul]
      _ = Real.exp (-x) * (Real.exp x * y x) := by rw [mul_assoc]
      _ = Real.exp (-x) * (K2 * x + K1) := by rw [hz_val]
  · rintro ⟨_, K1, K2, rfl⟩
    have h1 : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ Real.exp (-t) * (K2 * t + K1))
        (Real.exp (-x) * (K2 - (K2 * x + K1))) x := by
      intro x
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
        (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
      have hlin : HasDerivAt (fun t : ℝ ↦ K2 * t + K1) (K2 * 1 + 0) x :=
        ((hasDerivAt_id x).const_mul K2).add (hasDerivAt_const x K1)
      convert hexp.mul hlin using 1
      ring
    have hy_diff : Differentiable ℝ (fun t : ℝ ↦ Real.exp (-t) * (K2 * t + K1)) :=
      fun x ↦ (h1 x).differentiableAt
    have hdy_eq : deriv (fun t : ℝ ↦ Real.exp (-t) * (K2 * t + K1)) =
        fun x ↦ Real.exp (-x) * (K2 - (K2 * x + K1)) := by
      funext x
      exact (h1 x).deriv
    have h2 : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ Real.exp (-t) * (K2 - (K2 * t + K1)))
        (Real.exp (-x) * (K2 * x + K1 - 2 * K2)) x := by
      intro x
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
        (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
      have hlin : HasDerivAt (fun t : ℝ ↦ K2 - (K2 * t + K1)) (0 - (K2 * 1 + 0)) x :=
        (hasDerivAt_const x K2).sub (((hasDerivAt_id x).const_mul K2).add (hasDerivAt_const x K1))
      convert hexp.mul hlin using 1
      ring
    refine ⟨hy_diff, ?_, ?_⟩
    · rw [hdy_eq]
      exact fun x ↦ (h2 x).differentiableAt
    · intro x
      rw [hdy_eq, (h2 x).deriv]
      ring

/-- Remaining algebraic equivalence goal reported for the third `desolve` example
(`main.tex:432-435`). -/
theorem desolve_example_3_goal_equiv :
    (fun (_ K1 K2 x : ℝ) ↦ (K1 + K2 * x) * Real.exp (-x)) =
      fun (_ K1 K2 x : ℝ) ↦ Real.exp (-x) * (K2 * x + K1) := by
  funext _ K1 K2 x
  rw [mul_comm, add_comm]

end Papers.arxiv_2602_18657
