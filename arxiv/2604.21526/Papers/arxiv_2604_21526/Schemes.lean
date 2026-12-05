module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tugal Zhanlav, Lkhamsuren Altangerel,
   Khuder Otgondorj, "Adaptation and Development of Super Schemes for Unconstrained Optimization
   Problems", arXiv:2604.21526, https://arxiv.org/abs/2604.21526. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ExactLineSearch
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Super-Schemes SS1, SS2, and SS3 for Unconstrained Optimization

Core definitions and algebraic/variational properties of the one-step (`SS1`), two-step (`SS2`),
and three-step (`SS3`) iterative super-schemes for solving nonlinear unconstrained optimization
problems and gradient systems `g x = 0` on a real inner product space `H`.

## Main declarations

- **Step sizes & parameters**: `auxPoint`, `optStepBB1`, `optStepBB2`, `accelParamT`,
  `betaParam`, `gammaParam`, `quadModelObj`, `acoc`.
- **Iterative super-schemes & Algorithm 1**: `ss1Step`, `ss1Iter`, `ss2Step`, `ss2Iter`,
  `ss3Step`, `ss3Iter`, `ss2ScalarStep`, `ss3ScalarStep`, `ss2ScaledDirStep`,
  `ss3ScaledDirStep`, `ss1Run`.
- **Variational & algebraic properties**: `inner_grad_neg_grad_lt_zero`,
  `inner_diff_auxPoint_pos_of_strictMono`, `optStepBB1_pos_of_strictMono`,
  `optStepBB2_pos_of_strictMono`, `optStepBB1_le_optStepBB2`, `optStepBB1_eq_optStepBB2_of_smul`,
  `quadModelObj_eq`, `isExactLineSearchStep_quadModelObj`, `quadModelObj_optStepBB1`,
  `quadModelObj_optStepBB1_lt`, `ss2ScalarStep_eq_ss2ScaledDirStep`,
  `ss3ScalarStep_eq_ss3ScaledDirStep`, `ss1Run_eq_ss1Iter_of_forall_ge`,
  `norm_apply_ss1Run_lt_of_exists`.

## Source correspondence

Anchored to `UCONST20260423_last_updated.tex` (`arXiv:2604.21526`):
- `\eqref{UNCO-6}`–`\eqref{UNCO-8add}`, `\eqref{UNCOTk-20}`: `auxPoint`, `optStepBB1`,
  `optStepBB2`, `accelParamT`, `ss1Step`, `ss1Iter`, `ss2Step`, `ss2Iter`, `ss3Step`, `ss3Iter`.
- `\eqref{UNCO-8extra}`–`\eqref{UNCO-P2}`: `inner_diff_auxPoint_pos_of_strictMono`,
  `optStepBB1_pos_of_strictMono`, `quadModelObj`, `isExactLineSearchStep_quadModelObj`,
  `quadModelObj_optStepBB1`, `quadModelObj_optStepBB1_lt`.
- `\eqref{UNCO-32}`–`\eqref{UNCO-46}`: `betaParam`, `gammaParam`, `ss2ScalarStep`,
  `ss3ScalarStep`, `ss2ScaledDirStep`, `ss3ScaledDirStep`, and their exact equivalence.
- `Algorithm 1` (`\label{alg:UNCO}`, Section 2) and Eq. (31) (`\eqref{UNCOC1223}`, Section 3):
  `ss1Run` and `acoc`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2604_21526

section AuxPoint

variable {H : Type*} [AddZeroClass H]

/-- Auxiliary forward evaluation point `w(x) = x + g(x)` (`\eqref{UNCO-8add}`). -/
def auxPoint (g : H → H) (x : H) : H := x + g x

/-- Definitional unfolding of `auxPoint`. -/
theorem auxPoint_def (g : H → H) (x : H) : auxPoint g x = x + g x := rfl

@[simp]
theorem auxPoint_eq_self_of_eq_zero {g : H → H} {x : H} (hx : g x = 0) :
    auxPoint g x = x := by
  simp [auxPoint_def, hx]

end AuxPoint

section Acoc

variable {H : Type*} [NormedAddCommGroup H]

/-- Approximate computational order of convergence (ACOC) `\eqref{UNCOC1223}`:
`Real.log (‖g xNext‖ / ‖g xCurr‖) / Real.log (‖g xCurr‖ / ‖g xPrev‖)`. -/
noncomputable def acoc (g : H → H) (xPrev xCurr xNext : H) : ℝ :=
  Real.log (‖g xNext‖ / ‖g xCurr‖) / Real.log (‖g xCurr‖ / ‖g xPrev‖)

/-- Definitional unfolding of `acoc`. -/
theorem acoc_def (g : H → H) (xPrev xCurr xNext : H) :
    acoc g xPrev xCurr xNext =
      Real.log (‖g xNext‖ / ‖g xCurr‖) / Real.log (‖g xCurr‖ / ‖g xPrev‖) := rfl

end Acoc

section Definitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- First Barzilai–Borwein-type optimal step size `\eqref{UNCO-7}`:
`⟪g (w(x)) - g x, g x⟫_ℝ / ‖g (w(x)) - g x‖ ^ 2`. -/
noncomputable def optStepBB1 (g : H → H) (x : H) : ℝ :=
  ⟪g (auxPoint g x) - g x, g x⟫_ℝ / ‖g (auxPoint g x) - g x‖ ^ 2

/-- Definitional unfolding of `optStepBB1`. -/
theorem optStepBB1_def (g : H → H) (x : H) :
    optStepBB1 g x = ⟪g (auxPoint g x) - g x, g x⟫_ℝ / ‖g (auxPoint g x) - g x‖ ^ 2 := rfl

@[simp]
theorem optStepBB1_eq_zero_of_eq_zero {g : H → H} {x : H} (hx : g x = 0) :
    optStepBB1 g x = 0 := by
  simp [optStepBB1_def, hx]

/-- Second Barzilai–Borwein-type optimal step size `\eqref{UNCO-7new}`:
`‖g x‖ ^ 2 / ⟪g x, g (w(x)) - g x⟫_ℝ`. -/
noncomputable def optStepBB2 (g : H → H) (x : H) : ℝ :=
  ‖g x‖ ^ 2 / ⟪g x, g (auxPoint g x) - g x⟫_ℝ

/-- Definitional unfolding of `optStepBB2`. -/
theorem optStepBB2_def (g : H → H) (x : H) :
    optStepBB2 g x = ‖g x‖ ^ 2 / ⟪g x, g (auxPoint g x) - g x⟫_ℝ := rfl

@[simp]
theorem optStepBB2_eq_zero_of_eq_zero {g : H → H} {x : H} (hx : g x = 0) :
    optStepBB2 g x = 0 := by
  simp [optStepBB2_def, hx]

/-- Acceleration scalar parameter `T(g, x, y)` in `\eqref{UNCOTk-20}`:
`1 + ⟪g x, g y⟫_ℝ / ‖g x‖ ^ 2 + ⟪g (w(x)), g y⟫_ℝ / ‖g (w(x))‖ ^ 2`. -/
noncomputable def accelParamT (g : H → H) (x y : H) : ℝ :=
  1 + ⟪g x, g y⟫_ℝ / ‖g x‖ ^ 2 + ⟪g (auxPoint g x), g y⟫_ℝ / ‖g (auxPoint g x)‖ ^ 2

/-- Definitional unfolding of `accelParamT`. -/
theorem accelParamT_def (g : H → H) (x y : H) :
    accelParamT g x y =
      1 + ⟪g x, g y⟫_ℝ / ‖g x‖ ^ 2 + ⟪g (auxPoint g x), g y⟫_ℝ / ‖g (auxPoint g x)‖ ^ 2 := rfl

/-- One-step super-scheme `SS1` update `\eqref{UNCO-6}`: `x - optStepBB1 g x • g x`. -/
noncomputable def ss1Step (g : H → H) (x : H) : H :=
  Optimization.steepestDescentStep x (g x) (optStepBB1 g x)

/-- Definitional unfolding of `ss1Step`. -/
theorem ss1Step_def (g : H → H) (x : H) :
    ss1Step g x = Optimization.steepestDescentStep x (g x) (optStepBB1 g x) := rfl

@[simp]
theorem ss1Step_eq_self_of_eq_zero {g : H → H} {x : H} (hx : g x = 0) :
    ss1Step g x = x := by
  simp [ss1Step_def, hx]

/-- Sequence `{x_k}` generated by `SS1` (`\eqref{UNCO-6}`) from initial point `x₀`. -/
noncomputable def ss1Iter (g : H → H) (x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 => ss1Step g (ss1Iter g x₀ k)

@[simp]
theorem ss1Iter_zero (g : H → H) (x₀ : H) : ss1Iter g x₀ 0 = x₀ := rfl

@[simp]
theorem ss1Iter_succ (g : H → H) (x₀ : H) (k : ℕ) :
    ss1Iter g x₀ (k + 1) = ss1Step g (ss1Iter g x₀ k) := rfl

/-- Two-step super-scheme `SS2` update `\eqref{UNCO-20}`:
`y = ss1Step g x`, `x_{next} = y - (optStepBB1 g x * accelParamT g x y) • g y`. -/
noncomputable def ss2Step (g : H → H) (x : H) : H :=
  let y := ss1Step g x
  Optimization.steepestDescentStep y (g y) (optStepBB1 g x * accelParamT g x y)

/-- Definitional unfolding of `ss2Step`. -/
theorem ss2Step_def (g : H → H) (x : H) :
    ss2Step g x =
      Optimization.steepestDescentStep (ss1Step g x) (g (ss1Step g x))
        (optStepBB1 g x * accelParamT g x (ss1Step g x)) := rfl

@[simp]
theorem ss2Step_eq_self_of_eq_zero {g : H → H} {x : H} (hx : g x = 0) :
    ss2Step g x = x := by
  simp [ss2Step_def, hx]

/-- Sequence `{x_k}` generated by `SS2` (`\eqref{UNCO-20}`) from initial point `x₀`. -/
noncomputable def ss2Iter (g : H → H) (x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 => ss2Step g (ss2Iter g x₀ k)

@[simp]
theorem ss2Iter_zero (g : H → H) (x₀ : H) : ss2Iter g x₀ 0 = x₀ := rfl

@[simp]
theorem ss2Iter_succ (g : H → H) (x₀ : H) (k : ℕ) :
    ss2Iter g x₀ (k + 1) = ss2Step g (ss2Iter g x₀ k) := rfl

/-- Three-step super-scheme `SS3` update `\eqref{UNCO-30}`:
`y = ss1Step g x`, `z = ss2Step g x`,
`x_{next} = z - (optStepBB1 g x * accelParamT g x y) • g z`. -/
noncomputable def ss3Step (g : H → H) (x : H) : H :=
  let y := ss1Step g x
  let z := ss2Step g x
  Optimization.steepestDescentStep z (g z) (optStepBB1 g x * accelParamT g x y)

/-- Definitional unfolding of `ss3Step`. -/
theorem ss3Step_def (g : H → H) (x : H) :
    ss3Step g x =
      Optimization.steepestDescentStep (ss2Step g x) (g (ss2Step g x))
        (optStepBB1 g x * accelParamT g x (ss1Step g x)) := rfl

@[simp]
theorem ss3Step_eq_self_of_eq_zero {g : H → H} {x : H} (hx : g x = 0) :
    ss3Step g x = x := by
  simp [ss3Step_def, hx]

/-- Sequence `{x_k}` generated by `SS3` (`\eqref{UNCO-30}`) from initial point `x₀`. -/
noncomputable def ss3Iter (g : H → H) (x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 => ss3Step g (ss3Iter g x₀ k)

@[simp]
theorem ss3Iter_zero (g : H → H) (x₀ : H) : ss3Iter g x₀ 0 = x₀ := rfl

@[simp]
theorem ss3Iter_succ (g : H → H) (x₀ : H) (k : ℕ) :
    ss3Iter g x₀ (k + 1) = ss3Step g (ss3Iter g x₀ k) := rfl

/-- Scalar parameter `β_k` in `\eqref{UNCO-36}`. -/
noncomputable def betaParam (g : H → H) (x y : H) : ℝ :=
  ‖g y‖ ^ 2 *
    (1 / ⟪g y, g x⟫_ℝ + 1 / ‖g x‖ ^ 2 + 1 / ⟪g x, g (auxPoint g x)⟫_ℝ)

/-- Definitional unfolding of `betaParam`. -/
theorem betaParam_def (g : H → H) (x y : H) :
    betaParam g x y =
      ‖g y‖ ^ 2 *
        (1 / ⟪g y, g x⟫_ℝ + 1 / ‖g x‖ ^ 2 + 1 / ⟪g x, g (auxPoint g x)⟫_ℝ) := rfl

/-- Scalar parameter `γ_k` in `\eqref{UNCO-38}`. -/
noncomputable def gammaParam (g : H → H) (y z : H) : ℝ :=
  ‖g z‖ ^ 2 / ⟪g z, g y⟫_ℝ

/-- Definitional unfolding of `gammaParam`. -/
theorem gammaParam_def (g : H → H) (y z : H) :
    gammaParam g y z = ‖g z‖ ^ 2 / ⟪g z, g y⟫_ℝ := rfl

/-- Two-step scalar-coefficient update `\eqref{UNCO-32}` with `d = -g x` and
`α = optStepBB1 g x`. -/
noncomputable def ss2ScalarStep (g : H → H) (x : H) : H :=
  let α := optStepBB1 g x
  let d := -g x
  let y := x + α • d
  x + (α * (1 + betaParam g x y)) • d

/-- Definitional unfolding of `ss2ScalarStep`. -/
theorem ss2ScalarStep_def (g : H → H) (x : H) :
    ss2ScalarStep g x =
      x + (optStepBB1 g x * (1 + betaParam g x (x + optStepBB1 g x • (-g x)))) • (-g x) := rfl

/-- Three-step scalar-coefficient update `\eqref{UNCO-34}` with `d = -g x` and
`α = optStepBB1 g x`. -/
noncomputable def ss3ScalarStep (g : H → H) (x : H) : H :=
  let α := optStepBB1 g x
  let d := -g x
  let y := x + α • d
  let z := x + (α * (1 + betaParam g x y)) • d
  x + (α * (1 + betaParam g x y + gammaParam g y z * betaParam g x y)) • d

/-- Definitional unfolding of `ss3ScalarStep`. -/
theorem ss3ScalarStep_def (g : H → H) (x : H) :
    ss3ScalarStep g x =
      let α := optStepBB1 g x
      let d := -g x
      let y := x + α • d
      let z := x + (α * (1 + betaParam g x y)) • d
      x + (α * (1 + betaParam g x y + gammaParam g y z * betaParam g x y)) • d := rfl

/-- Rescaled-direction two-step scalar update `\eqref{UNCO-44}` with
`d = -(optStepBB1 g x • g x)`. -/
noncomputable def ss2ScaledDirStep (g : H → H) (x : H) : H :=
  let d := -(optStepBB1 g x • g x)
  let y := x + d
  x + (1 + betaParam g x y) • d

/-- Definitional unfolding of `ss2ScaledDirStep`. -/
theorem ss2ScaledDirStep_def (g : H → H) (x : H) :
    ss2ScaledDirStep g x =
      x + (1 + betaParam g x (x + (-(optStepBB1 g x • g x)))) • (-(optStepBB1 g x • g x)) := rfl

/-- Rescaled-direction three-step scalar update `\eqref{UNCO-46}` with
`d = -(optStepBB1 g x • g x)`. -/
noncomputable def ss3ScaledDirStep (g : H → H) (x : H) : H :=
  let d := -(optStepBB1 g x • g x)
  let y := x + d
  let z := x + (1 + betaParam g x y) • d
  x + (1 + betaParam g x y + betaParam g x y * gammaParam g y z) • d

/-- Definitional unfolding of `ss3ScaledDirStep`. -/
theorem ss3ScaledDirStep_def (g : H → H) (x : H) :
    ss3ScaledDirStep g x =
      let d := -(optStepBB1 g x • g x)
      let y := x + d
      let z := x + (1 + betaParam g x y) • d
      x + (1 + betaParam g x y + betaParam g x y * gammaParam g y z) • d := rfl

/-- One-dimensional quadratic residual model `\eqref{UNCO-12}`:
`α ↦ ‖g x - α • (g (w(x)) - g x)‖ ^ 2`. -/
def quadModelObj (g : H → H) (x : H) (α : ℝ) : ℝ :=
  ‖g x - α • (g (auxPoint g x) - g x)‖ ^ 2

/-- Definitional unfolding of `quadModelObj`. -/
theorem quadModelObj_def (g : H → H) (x : H) (α : ℝ) :
    quadModelObj g x α = ‖g x - α • (g (auxPoint g x) - g x)‖ ^ 2 := rfl

/-- Bounded-iteration execution of `Algorithm 1` (`Proposed SS1`, `\label{alg:UNCO}`):
iterates `ss1Step g` up to `maxIter` steps, terminating early once `‖g x‖ < eps`. -/
noncomputable def ss1Run (g : H → H) (eps : ℝ) : ℕ → H → H
  | 0, x => x
  | k + 1, x => if ‖g x‖ < eps then x else ss1Run g eps k (ss1Step g x)

@[simp]
theorem ss1Run_zero (g : H → H) (eps : ℝ) (x : H) : ss1Run g eps 0 x = x := rfl

theorem ss1Run_succ (g : H → H) (eps : ℝ) (k : ℕ) (x : H) :
    ss1Run g eps (k + 1) x = if ‖g x‖ < eps then x else ss1Run g eps k (ss1Step g x) := rfl

end Definitions

section Properties

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The negative gradient `d = -g x` satisfies the strict descent condition
`⟪g x, -g x⟫_ℝ < 0` (`\eqref{UNCO-8}`) whenever `g x ≠ 0`. -/
theorem inner_grad_neg_grad_lt_zero {g : H → H} {x : H} (hx : g x ≠ 0) :
    ⟪g x, -g x⟫_ℝ < 0 := by
  rw [inner_neg_right, real_inner_self_eq_norm_sq]
  exact neg_lt_zero.mpr (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))

/-- Strict monotonicity positivity `\eqref{UNCO-8extra}`: if `g` is strictly monotone on `H` and
`g x ≠ 0`, then `0 < ⟪g (auxPoint g x) - g x, g x⟫_ℝ`. -/
theorem inner_diff_auxPoint_pos_of_strictMono {g : H → H}
    (hmono : ∀ u v : H, u ≠ v → 0 < ⟪g u - g v, u - v⟫_ℝ) {x : H} (hx : g x ≠ 0) :
    0 < ⟪g (auxPoint g x) - g x, g x⟫_ℝ := by
  have hne : auxPoint g x ≠ x := by
    rw [auxPoint_def, ne_eq, add_eq_left]
    exact hx
  have hdiff : auxPoint g x - x = g x := by
    rw [auxPoint_def, add_sub_cancel_left]
  simpa only [hdiff] using hmono (auxPoint g x) x hne

/-- For strictly monotone `g`, the first optimal step size `\eqref{UNCO-7}` is strictly positive
whenever `g x ≠ 0`. -/
theorem optStepBB1_pos_of_strictMono {g : H → H}
    (hmono : ∀ u v : H, u ≠ v → 0 < ⟪g u - g v, u - v⟫_ℝ) {x : H} (hx : g x ≠ 0) :
    0 < optStepBB1 g x := by
  have hnum : 0 < ⟪g (auxPoint g x) - g x, g x⟫_ℝ :=
    inner_diff_auxPoint_pos_of_strictMono hmono hx
  have hv : g (auxPoint g x) - g x ≠ 0 := by
    intro hzero
    rw [hzero, inner_zero_left] at hnum
    exact lt_irrefl 0 hnum
  rw [optStepBB1_def]
  exact div_pos hnum (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv))

/-- For strictly monotone `g`, the second optimal step size `\eqref{UNCO-7new}` is strictly positive
whenever `g x ≠ 0`. -/
theorem optStepBB2_pos_of_strictMono {g : H → H}
    (hmono : ∀ u v : H, u ≠ v → 0 < ⟪g u - g v, u - v⟫_ℝ) {x : H} (hx : g x ≠ 0) :
    0 < optStepBB2 g x := by
  have hden : 0 < ⟪g x, g (auxPoint g x) - g x⟫_ℝ := by
    rw [real_inner_comm]
    exact inner_diff_auxPoint_pos_of_strictMono hmono hx
  rw [optStepBB2_def]
  exact div_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)) hden

/-- Cauchy–Schwarz ordering between the two optimal step sizes `\eqref{UNCO-7}` and
`\eqref{UNCO-7new}`: whenever `0 < ⟪g (auxPoint g x) - g x, g x⟫_ℝ`,
`optStepBB1 g x ≤ optStepBB2 g x`. -/
theorem optStepBB1_le_optStepBB2 {g : H → H} {x : H}
    (hpos : 0 < ⟪g (auxPoint g x) - g x, g x⟫_ℝ) :
    optStepBB1 g x ≤ optStepBB2 g x := by
  set v := g (auxPoint g x) - g x
  have hv : v ≠ 0 := by
    intro hzero
    rw [hzero, inner_zero_left] at hpos
    exact lt_irrefl 0 hpos
  have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv)
  have hpos' : 0 < ⟪g x, v⟫_ℝ := by rwa [real_inner_comm]
  rw [optStepBB1_def, optStepBB2_def, div_le_div_iff₀ hv_sq hpos']
  have hcs : ⟪v, g x⟫_ℝ ≤ ‖v‖ * ‖g x‖ := real_inner_le_norm v (g x)
  have hsq : ⟪v, g x⟫_ℝ ^ 2 ≤ (‖v‖ * ‖g x‖) ^ 2 :=
    pow_le_pow_left₀ hpos.le hcs 2
  rw [real_inner_comm v (g x)]
  calc
    ⟪v, g x⟫_ℝ * ⟪v, g x⟫_ℝ = ⟪v, g x⟫_ℝ ^ 2 := by ring
    _ ≤ (‖v‖ * ‖g x‖) ^ 2 := hsq
    _ = ‖g x‖ ^ 2 * ‖v‖ ^ 2 := by ring

/-- When `g (auxPoint g x) - g x = c • g x` with `c ≠ 0` and `g x ≠ 0` (for example in one
dimension or for isotropic maps), `\eqref{UNCO-7}` and `\eqref{UNCO-7new}` are identical and
equal `c⁻¹`. -/
theorem optStepBB1_eq_optStepBB2_of_smul {g : H → H} {x : H} {c : ℝ}
    (hc : c ≠ 0) (hx : g x ≠ 0) (hsmul : g (auxPoint g x) - g x = c • g x) :
    optStepBB1 g x = c⁻¹ ∧ optStepBB2 g x = c⁻¹ := by
  have hnorm : ‖g x‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))
  have h1 : optStepBB1 g x = c⁻¹ := by
    rw [optStepBB1_def, hsmul, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hc, hnorm]
  have h2 : optStepBB2 g x = c⁻¹ := by
    rw [optStepBB2_def, hsmul, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hc, hnorm]
  exact ⟨h1, h2⟩

/-- Quadratic expansion `\eqref{UNCO-P1}` of `quadModelObj g x α`. -/
theorem quadModelObj_eq (g : H → H) (x : H) (α : ℝ) :
    quadModelObj g x α =
      ‖g x‖ ^ 2 - 2 * α * ⟪g x, g (auxPoint g x) - g x⟫_ℝ +
        α ^ 2 * ‖g (auxPoint g x) - g x‖ ^ 2 := by
  rw [quadModelObj_def, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right]
  ring

/-- `optStepBB1 g x` is a global minimizer (`Optimization.IsExactLineSearchStep`) of the
1D quadratic residual objective `quadModelObj g x` (`\eqref{UNCO-12}` / `\eqref{UNCO-15}`)
whenever `g (auxPoint g x) - g x ≠ 0`. -/
theorem isExactLineSearchStep_quadModelObj {g : H → H} {x : H}
    (hv : g (auxPoint g x) - g x ≠ 0) :
    Optimization.IsExactLineSearchStep (quadModelObj g x) (optStepBB1 g x) := by
  intro α _
  set v := g (auxPoint g x) - g x
  have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv)
  have hdiff :
      quadModelObj g x α - quadModelObj g x (optStepBB1 g x) =
        ‖v‖ ^ 2 * (α - optStepBB1 g x) ^ 2 := by
    rw [quadModelObj_eq, quadModelObj_eq, optStepBB1_def, real_inner_comm v (g x)]
    change
      ‖g x‖ ^ 2 - 2 * α * ⟪v, g x⟫_ℝ + α ^ 2 * ‖v‖ ^ 2 -
        (‖g x‖ ^ 2 - 2 * (⟪v, g x⟫_ℝ / ‖v‖ ^ 2) * ⟪v, g x⟫_ℝ +
          (⟪v, g x⟫_ℝ / ‖v‖ ^ 2) ^ 2 * ‖v‖ ^ 2) =
      ‖v‖ ^ 2 * (α - ⟪v, g x⟫_ℝ / ‖v‖ ^ 2) ^ 2
    field_simp [ne_of_gt hv_sq]
    ring
  have hnonneg : 0 ≤ ‖v‖ ^ 2 * (α - optStepBB1 g x) ^ 2 :=
    mul_nonneg hv_sq.le (sq_nonneg (α - optStepBB1 g x))
  change quadModelObj g x (optStepBB1 g x) ≤ quadModelObj g x α
  linarith

/-- Exact optimal value `\eqref{UNCO-P2}` of `quadModelObj g x` at `α = optStepBB1 g x`. -/
theorem quadModelObj_optStepBB1 {g : H → H} {x : H} (hv : g (auxPoint g x) - g x ≠ 0) :
    quadModelObj g x (optStepBB1 g x) =
      ‖g x‖ ^ 2 - ⟪g (auxPoint g x) - g x, g x⟫_ℝ ^ 2 / ‖g (auxPoint g x) - g x‖ ^ 2 := by
  set v := g (auxPoint g x) - g x
  have hv_sq : ‖v‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv))
  rw [quadModelObj_eq, optStepBB1_def, real_inner_comm v (g x)]
  change
    ‖g x‖ ^ 2 - 2 * (⟪v, g x⟫_ℝ / ‖v‖ ^ 2) * ⟪v, g x⟫_ℝ +
      (⟪v, g x⟫_ℝ / ‖v‖ ^ 2) ^ 2 * ‖v‖ ^ 2 =
    ‖g x‖ ^ 2 - ⟪v, g x⟫_ℝ ^ 2 / ‖v‖ ^ 2
  field_simp [hv_sq]
  ring

/-- Whenever `⟪g (auxPoint g x) - g x, g x⟫_ℝ ≠ 0`, the optimal quadratic model value is
strictly smaller than `‖g x‖ ^ 2`. -/
theorem quadModelObj_optStepBB1_lt {g : H → H} {x : H}
    (hinner : ⟪g (auxPoint g x) - g x, g x⟫_ℝ ≠ 0) :
    quadModelObj g x (optStepBB1 g x) < ‖g x‖ ^ 2 := by
  have hv : g (auxPoint g x) - g x ≠ 0 := by
    intro hzero
    rw [hzero, inner_zero_left] at hinner
    exact hinner rfl
  rw [quadModelObj_optStepBB1 hv]
  have hpos :
      0 < ⟪g (auxPoint g x) - g x, g x⟫_ℝ ^ 2 / ‖g (auxPoint g x) - g x‖ ^ 2 :=
    div_pos (sq_pos_of_ne_zero hinner) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv))
  linarith

/-- Exact equivalence between the two-step scalar-coefficient formula `\eqref{UNCO-32}` and
its rescaled-direction form `\eqref{UNCO-44}`. -/
theorem ss2ScalarStep_eq_ss2ScaledDirStep (g : H → H) (x : H) :
    ss2ScalarStep g x = ss2ScaledDirStep g x := by
  rw [ss2ScalarStep_def, ss2ScaledDirStep_def]
  have hvec : optStepBB1 g x • (-g x) = -(optStepBB1 g x • g x) := smul_neg _ _
  rw [mul_comm (optStepBB1 g x), mul_smul, hvec]

/-- Exact equivalence between the three-step scalar-coefficient formula `\eqref{UNCO-34}` and
its rescaled-direction form `\eqref{UNCO-46}`. -/
theorem ss3ScalarStep_eq_ss3ScaledDirStep (g : H → H) (x : H) :
    ss3ScalarStep g x = ss3ScaledDirStep g x := by
  rw [ss3ScalarStep_def, ss3ScaledDirStep_def]
  dsimp only
  have hvec : optStepBB1 g x • (-g x) = -(optStepBB1 g x • g x) := smul_neg _ _
  have hy : x + optStepBB1 g x • (-g x) = x + (-(optStepBB1 g x • g x)) := by rw [hvec]
  rw [hy]
  set y := x + (-(optStepBB1 g x • g x))
  have hz :
      x + (optStepBB1 g x * (1 + betaParam g x y)) • (-g x) =
        x + (1 + betaParam g x y) • (-(optStepBB1 g x • g x)) := by
    rw [mul_comm (optStepBB1 g x), mul_smul, hvec]
  rw [hz, mul_comm (optStepBB1 g x), mul_smul, hvec,
    mul_comm (gammaParam _ _ _) (betaParam _ _ _)]

/-- Before `‖g (ss1Iter g x₀ j)‖ < eps` is reached for `j < k`, `ss1Run g eps k x₀` coincides
with the `k`-th iterate `ss1Iter g x₀ k` (`\label{alg:UNCO}`). -/
theorem ss1Run_eq_ss1Iter_of_forall_ge (g : H → H) (eps : ℝ) (x₀ : H) :
    ∀ k : ℕ, (∀ j < k, eps ≤ ‖g (ss1Iter g x₀ j)‖) → ss1Run g eps k x₀ = ss1Iter g x₀ k
  | 0, _ => rfl
  | k + 1, hge => by
    have h0 : ¬‖g x₀‖ < eps := not_lt.mpr (hge 0 (Nat.zero_lt_succ k))
    rw [ss1Run_succ]
    split_ifs
    have hshift : ∀ j, ss1Iter g (ss1Step g x₀) j = ss1Iter g x₀ (j + 1) := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => rw [ss1Iter_succ, ih, ← ss1Iter_succ]
    rw [ss1Run_eq_ss1Iter_of_forall_ge g eps (ss1Step g x₀) k
      (fun j hj ↦ by simpa only [hshift j] using hge (j + 1) (Nat.succ_lt_succ hj)), hshift k]

/-- If `0 < eps` and some iterate `j ≤ k` of `ss1Iter g x₀` satisfies `‖g (ss1Iter g x₀ j)‖ < eps`,
then `ss1Run g eps k x₀` terminates at a point `x_out` with `‖g x_out‖ < eps`
(`\label{alg:UNCO}`). -/
theorem norm_apply_ss1Run_lt_of_exists (g : H → H) {eps : ℝ} (x₀ : H) :
    ∀ k : ℕ, (∃ j ≤ k, ‖g (ss1Iter g x₀ j)‖ < eps) → ‖g (ss1Run g eps k x₀)‖ < eps
  | 0, ⟨j, hj0, hlt⟩ => by
    have hj : j = 0 := Nat.eq_zero_of_le_zero hj0
    subst hj
    simpa [ss1Run_zero] using hlt
  | k + 1, ⟨j, hjk, hlt⟩ => by
    rw [ss1Run_succ]
    split_ifs with h0
    · exact h0
    · have hj_ne : j ≠ 0 := by
        intro hj0
        subst hj0
        exact h0 hlt
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj_ne
      have hshift : ∀ i, ss1Iter g (ss1Step g x₀) i = ss1Iter g x₀ (i + 1) := by
        intro i
        induction i with
        | zero => rfl
        | succ i ih => rw [ss1Iter_succ, ih, ← ss1Iter_succ]
      exact norm_apply_ss1Run_lt_of_exists g (ss1Step g x₀) k
        ⟨m, Nat.le_of_succ_le_succ hjk, by simpa only [hshift m] using hlt⟩

end Properties

end Papers.arxiv_2604_21526
