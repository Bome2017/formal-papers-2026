module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serge Tabachnikov, "On continuous 2-frieze
   patterns", arXiv:2603.19872, https://arxiv.org/abs/2603.19872. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Topology.Connected.Clopen

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Continuous Frieze Patterns, Continuous 2-Friezes, and Continuous $\mathrm{SL}_3$-Tilings

This module develops the foundational multivariable calculus, mixed Wronskian determinants, discrete
motivating relations, and continuous frieze / 2-frieze / $\mathrm{SL}_3$-tiling definitions and
structural equivalences from Sections 2, 3, and the opening of Section 4 of Serge Tabachnikov's
*On continuous 2-frieze patterns* (`arXiv:2603.19872`). All results are proved unconditionally under
standard Lean axioms.

## Main declarations

* **Bivariate partial derivatives and mixed Wronskians**:
  * `partialX`, `partialY`, `iterPartial`: coordinate and iterated partial derivative operators on
    `ℝ × ℝ → ℝ`, with Fréchet-derivative bridges (`partialX_eq_fderiv`, `partialY_eq_fderiv`),
    linearity and Leibniz rules (`partialX_add`, `partialY_add`, `partialX_mul`, `partialY_mul`),
    smoothness preservation (`contDiff_partialX`, `contDiff_partialY`, `contDiff_iterPartial`),
    Schwarz symmetry (`partialX_partialY_eq_partialY_partialX`, `partialY_iterPartial`), and the
    diagonal chain rule (`deriv_diag`).
  * `wronskianMatrix`, `wronskianDet`: the $(n + 1) \times (n + 1)$ mixed Wronskian matrix
    $(\partial_x^i \partial_y^j F)_{0 \le j, i \le n}$ and its determinant $W_n(F)$.
* **Discrete motivating relations and continuous-limit Taylor asymptotics**:
  * `IsDiscreteFriezeDiamond`, `IsDiscreteTwoFriezeRelation`, `friezeDiamondDiff`,
    `twoFriezeDiamondDiff`, `deriv_deriv_friezeDiamondDiff_zero`,
    `deriv_deriv_twoFriezeDiamondDiff_zero`.
* **Continuous friezes, continuous 2-friezes, and continuous $\mathrm{SL}_3$-tilings**:
  * `IsContinuousFrieze`, `IsClosedContinuousFrieze`, `sineFrieze`, `isContinuousFrieze_sub`,
    `isClosedContinuousFrieze_sineFrieze`, `tan_affine_frieze_eq_sineFrieze`.
  * `twoFriezePartner`, `IsContinuousTwoFrieze`, `HasTwoFriezeBoundary`, `IsDoublyPeriodic`,
    `IsClosedContinuousTwoFrieze`, `IsPositiveClosedContinuousTwoFrieze`.
  * `IsContinuousSL3Tiling`, `IsTameContinuousSL3Tiling`, `cosineTwoFrieze`,
    `isPositiveClosedContinuousTwoFrieze_cosineTwoFrieze`,
    `isTameContinuousSL3Tiling_cosineTwoFrieze`.
* **Dodgson condensation, equivalence with $\mathrm{SL}_3$-tilings, and automatic tameness**:
  * `partialX_twoFriezePartner`, `partialY_twoFriezePartner`,
    `partialX_partialY_twoFriezePartner`, `twoFriezePartner_twoFriezePartner`.
  * `IsContinuousSL3Tiling.isContinuousTwoFrieze`,
    `IsPositiveClosedContinuousTwoFrieze.isContinuousSL3Tiling`, and the unconditional clopen
    theorem `IsClosedContinuousTwoFrieze.isContinuousSL3Tiling`.
  * `sl3TilingCoeffQ`, `sl3TilingCoeffR`, `partialY_sl3TilingCoeffQ_eq_zero`,
    `partialY_sl3TilingCoeffR_eq_zero`, `iterPartial_three_add_sl3TilingCoeff_eq_zero`,
    `exists_x_ode_of_isContinuousSL3Tiling`, and
    `IsContinuousSL3Tiling.isTameContinuousSL3Tiling`.

## Source correspondence

* `Draft5.tex`:
  * Section 2 (`\label{sect:mot}`, lines 100–146): `IsDiscreteFriezeDiamond`, `friezeDiamondDiff`,
    `deriv_deriv_friezeDiamondDiff_zero`.
  * Definition 1 (`\label{def:cfrieze}`, lines 148–159) and examples (lines 170–175):
    `IsContinuousFrieze`, `IsClosedContinuousFrieze`, `isContinuousFrieze_sub`, `sineFrieze`,
    `isClosedContinuousFrieze_sineFrieze`, `tan_affine_frieze_eq_sineFrieze`.
  * Section 3 (`\label{sect:c2f}`, eq. `\label{eq:twofr}`, lines 186–226):
    `IsDiscreteTwoFriezeRelation`, `twoFriezeDiamondDiff`,
    `deriv_deriv_twoFriezeDiamondDiff_zero`.
  * Definition 2 (`\label{def:cfr}`, eqs. `\label{eq:FtoG}` and `\label{eq:closed}`, lines 244–258):
    `twoFriezePartner`, `IsContinuousTwoFrieze`, `HasTwoFriezeBoundary`, `IsDoublyPeriodic`,
    `IsClosedContinuousTwoFrieze`, `IsPositiveClosedContinuousTwoFrieze`.
  * Definition 3 (`\label{def:csl}`, eq. `\label{eq:det1}`, lines 261–288): `wronskianMatrix`,
    `wronskianDet`, `IsContinuousSL3Tiling`, `IsTameContinuousSL3Tiling`, `cosineTwoFrieze`,
    `isPositiveClosedContinuousTwoFrieze_cosineTwoFrieze`,
    `isTameContinuousSL3Tiling_cosineTwoFrieze`.
  * Section 4 (`\label{sect:1stres}`), Lemma 4 (`\label{lm:til}`, lines 293–326), unconditional
    closed extension, third-order ODE (lines 578–613), and automatic tameness:
    `twoFriezePartner_twoFriezePartner`, `IsContinuousSL3Tiling.isContinuousTwoFrieze`,
    `IsPositiveClosedContinuousTwoFrieze.isContinuousSL3Tiling`,
    `IsClosedContinuousTwoFrieze.isContinuousSL3Tiling`, `sl3TilingCoeffQ`, `sl3TilingCoeffR`,
    `iterPartial_three_add_sl3TilingCoeff_eq_zero`,
    `IsContinuousSL3Tiling.isTameContinuousSL3Tiling`.
-/

public section

noncomputable section

open Filter Matrix Set
open scoped ContDiff Matrix Topology

namespace Papers.arxiv_2603_19872

/-! ### 1. Bivariate Partial Derivatives and Mixed Wronskian Matrices -/

/-- First-coordinate partial derivative $\partial_x F(x, y)$ of `F : ℝ × ℝ → ℝ` at `p`. -/
def partialX (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun x ↦ F (x, p.2)) p.1
/-- Second-coordinate partial derivative $\partial_y F(x, y)$ of `F : ℝ × ℝ → ℝ` at `p`. -/
def partialY (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun y ↦ F (p.1, y)) p.2
/-- Iterated partial derivative $\partial_x^i \partial_y^j F$ of `F : ℝ × ℝ → ℝ`. -/
def iterPartial (i j : ℕ) (F : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := partialX^[i] (partialY^[j] F)

/-- Definitional unfolding of `partialX`. -/
theorem partialX_def (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialX F p = deriv (fun x ↦ F (x, p.2)) p.1 := by rfl
/-- Definitional unfolding of `partialY`. -/
theorem partialY_def (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialY F p = deriv (fun y ↦ F (p.1, y)) p.2 := by rfl
/-- Definitional unfolding of `iterPartial`. -/
theorem iterPartial_def (i j : ℕ) (F : ℝ × ℝ → ℝ) :
    iterPartial i j F = partialX^[i] (partialY^[j] F) := by rfl

/-- Evaluation of `iterPartial` at `(0, 0)`. -/
@[simp, grind =]
theorem iterPartial_zero_zero (F : ℝ × ℝ → ℝ) : iterPartial 0 0 F = F := by rfl
/-- Stepping the $y$-order of `iterPartial` when the $x$-order is `0`. -/
@[simp, grind =]
theorem iterPartial_zero_succ (j : ℕ) (F : ℝ × ℝ → ℝ) :
    iterPartial 0 (j + 1) F = partialY (iterPartial 0 j F) :=
  Function.iterate_succ_apply' partialY j F
/-- Stepping the $x$-order of `iterPartial`. -/
@[simp, grind =]
theorem iterPartial_succ_left (i j : ℕ) (F : ℝ × ℝ → ℝ) :
    iterPartial (i + 1) j F = partialX (iterPartial i j F) :=
  Function.iterate_succ_apply' partialX i (partialY^[j] F)

/-- First-order $x$-derivative as `iterPartial 1 0`. -/
theorem iterPartial_one_zero (F : ℝ × ℝ → ℝ) : iterPartial 1 0 F = partialX F := by rfl
/-- First-order $y$-derivative as `iterPartial 0 1`. -/
theorem iterPartial_zero_one (F : ℝ × ℝ → ℝ) : iterPartial 0 1 F = partialY F := by rfl
/-- Applying `partialX` increments the first index of `iterPartial`. -/
theorem partialX_iterPartial (i j : ℕ) (F : ℝ × ℝ → ℝ) :
    partialX (iterPartial i j F) = iterPartial (i + 1) j F :=
  (iterPartial_succ_left i j F).symm

private lemma hasDerivAt_sliceX {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hF : DifferentiableAt ℝ F p) :
    HasDerivAt (fun x ↦ F (x, p.2)) (fderiv ℝ F p (1, 0)) p.1 := by
  have hline : HasDerivAt (fun x : ℝ ↦ (x, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hF' : HasFDerivAt F (fderiv ℝ F p) ((fun x : ℝ ↦ (x, p.2)) p.1) := hF.hasFDerivAt
  exact hF'.comp_hasDerivAt p.1 hline

private lemma hasDerivAt_sliceY {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hF : DifferentiableAt ℝ F p) :
    HasDerivAt (fun y ↦ F (p.1, y)) (fderiv ℝ F p (0, 1)) p.2 := by
  have hline : HasDerivAt (fun y : ℝ ↦ (p.1, y)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have hF' : HasFDerivAt F (fderiv ℝ F p) ((fun y : ℝ ↦ (p.1, y)) p.2) := hF.hasFDerivAt
  exact hF'.comp_hasDerivAt p.2 hline

/-- At a differentiable point, `partialX F p` equals `fderiv ℝ F p (1, 0)`. -/
theorem partialX_eq_fderiv {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hF : DifferentiableAt ℝ F p) :
    partialX F p = fderiv ℝ F p (1, 0) := (hasDerivAt_sliceX hF).deriv
/-- At a differentiable point, `partialY F p` equals `fderiv ℝ F p (0, 1)`. -/
theorem partialY_eq_fderiv {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hF : DifferentiableAt ℝ F p) :
    partialY F p = fderiv ℝ F p (0, 1) := (hasDerivAt_sliceY hF).deriv

/-- Coordinate expansion of `fderiv ℝ F p v` in terms of `partialX` and `partialY`. -/
theorem fderiv_eq_partialX_add_partialY {F : ℝ × ℝ → ℝ} {p v : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F p) :
    fderiv ℝ F p v = v.1 * partialX F p + v.2 * partialY F p := by
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← partialX_eq_fderiv hF, ← partialY_eq_fderiv hF]

/-- Chain rule along an affine line `s ↦ F (p.1 + a * s, p.2 + b * s)`. -/
theorem hasDerivAt_affineLine {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {a b t : ℝ}
    (hF : DifferentiableAt ℝ F (p.1 + a * t, p.2 + b * t)) :
    HasDerivAt (fun s : ℝ ↦ F (p.1 + a * s, p.2 + b * s))
      (a * partialX F (p.1 + a * t, p.2 + b * t) +
        b * partialY F (p.1 + a * t, p.2 + b * t)) t := by
  have hx : HasDerivAt (fun s : ℝ ↦ p.1 + a * s) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).const_add p.1
  have hy : HasDerivAt (fun s : ℝ ↦ p.2 + b * s) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_add p.2
  have hline : HasDerivAt (fun s : ℝ ↦ (p.1 + a * s, p.2 + b * s)) (a, b) t := hx.prodMk hy
  have hF' : HasFDerivAt F (fderiv ℝ F (p.1 + a * t, p.2 + b * t))
      ((fun s : ℝ ↦ (p.1 + a * s, p.2 + b * s)) t) := hF.hasFDerivAt
  have hcomp := hF'.comp_hasDerivAt t hline
  rwa [fderiv_eq_partialX_add_partialY hF] at hcomp

/-- Chain rule along the diagonal `x ↦ F (x, x)`. -/
theorem deriv_diag {F : ℝ × ℝ → ℝ} {x : ℝ} (hF : DifferentiableAt ℝ F (x, x)) :
    deriv (fun t ↦ F (t, t)) x = partialX F (x, x) + partialY F (x, x) := by
  have hF0 : DifferentiableAt ℝ F (((0, 0) : ℝ × ℝ).1 + 1 * x, ((0, 0) : ℝ × ℝ).2 + 1 * x) := by
    simpa using hF
  simpa using (hasDerivAt_affineLine (p := (0, 0)) (a := 1) (b := 1) (t := x) hF0).deriv

/-- `partialX` of a constant function vanishes. -/
@[simp] theorem partialX_const (c : ℝ) (p : ℝ × ℝ) : partialX (fun _ ↦ c) p = 0 :=
  deriv_const p.1 c
/-- `partialY` of a constant function vanishes. -/
@[simp] theorem partialY_const (c : ℝ) (p : ℝ × ℝ) : partialY (fun _ ↦ c) p = 0 :=
  deriv_const p.2 c
/-- `partialX` of the first projection is `1`. -/
@[simp, grind =] theorem partialX_fst (p : ℝ × ℝ) : partialX Prod.fst p = 1 := deriv_id p.1
/-- `partialX` of the second projection is `0`. -/
@[simp, grind =] theorem partialX_snd (p : ℝ × ℝ) : partialX Prod.snd p = 0 :=
  deriv_const p.1 p.2
/-- `partialY` of the first projection is `0`. -/
@[simp, grind =] theorem partialY_fst (p : ℝ × ℝ) : partialY Prod.fst p = 0 :=
  deriv_const p.2 p.1
/-- `partialY` of the second projection is `1`. -/
@[simp, grind =] theorem partialY_snd (p : ℝ × ℝ) : partialY Prod.snd p = 1 := deriv_id p.2

/-- Negation rule for `partialX`. -/
@[simp] theorem partialX_neg (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialX (fun q ↦ -F q) p = -partialX F p := by
  rw [partialX_def, deriv.fun_neg, ← partialX_def]
/-- Negation rule for `partialY`. -/
@[simp] theorem partialY_neg (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialY (fun q ↦ -F q) p = -partialY F p := by
  rw [partialY_def, deriv.fun_neg, ← partialY_def]

/-- Constant scalar multiplication rule for `partialX`. -/
theorem partialX_const_mul (c : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialX (fun q ↦ c * F q) p = c * partialX F p := by
  rw [partialX_def, deriv_const_mul_field, ← partialX_def]
/-- Constant scalar multiplication rule for `partialY`. -/
theorem partialY_const_mul (c : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialY (fun q ↦ c * F q) p = c * partialY F p := by
  rw [partialY_def, deriv_const_mul_field, ← partialY_def]

/-- Coordinate swap exchanges `partialX` and `partialY`. -/
theorem partialX_swap (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialX (fun q ↦ F q.swap) p = partialY F p.swap := by rfl
/-- Coordinate swap exchanges `partialY` and `partialX`. -/
theorem partialY_swap (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialY (fun q ↦ F q.swap) p = partialX F p.swap := by rfl

/-- Addition rule for `partialX` at a differentiable point. -/
theorem partialX_add {F G : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) :
    partialX (fun q ↦ F q + G q) p = partialX F p + partialX G p := by
  rw [partialX_eq_fderiv (hF.fun_add hG), fderiv_fun_add hF hG, add_apply,
    ← partialX_eq_fderiv hF, ← partialX_eq_fderiv hG]
/-- Addition rule for `partialY` at a differentiable point. -/
theorem partialY_add {F G : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) :
    partialY (fun q ↦ F q + G q) p = partialY F p + partialY G p := by
  rw [partialY_eq_fderiv (hF.fun_add hG), fderiv_fun_add hF hG, add_apply,
    ← partialY_eq_fderiv hF, ← partialY_eq_fderiv hG]

/-- Subtraction rule for `partialX` at a differentiable point. -/
theorem partialX_sub {F G : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) :
    partialX (fun q ↦ F q - G q) p = partialX F p - partialX G p := by
  rw [partialX_eq_fderiv (hF.fun_sub hG), fderiv_fun_sub hF hG, sub_apply,
    ← partialX_eq_fderiv hF, ← partialX_eq_fderiv hG]
/-- Subtraction rule for `partialY` at a differentiable point. -/
theorem partialY_sub {F G : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) :
    partialY (fun q ↦ F q - G q) p = partialY F p - partialY G p := by
  rw [partialY_eq_fderiv (hF.fun_sub hG), fderiv_fun_sub hF hG, sub_apply,
    ← partialY_eq_fderiv hF, ← partialY_eq_fderiv hG]

/-- Product rule for `partialX` at a differentiable point. -/
theorem partialX_mul {F G : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) :
    partialX (fun q ↦ F q * G q) p = partialX F p * G p + F p * partialX G p := by
  rw [partialX_eq_fderiv (hF.fun_mul hG), fderiv_fun_mul hF hG, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, ← partialX_eq_fderiv hF, ← partialX_eq_fderiv hG]
  ring
/-- Product rule for `partialY` at a differentiable point. -/
theorem partialY_mul {F G : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) :
    partialY (fun q ↦ F q * G q) p = partialY F p * G p + F p * partialY G p := by
  rw [partialY_eq_fderiv (hF.fun_mul hG), fderiv_fun_mul hF hG, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, ← partialY_eq_fderiv hF, ← partialY_eq_fderiv hG]
  ring

/-- `partialX` lowers `ContDiff` regularity by at most one order. -/
theorem contDiff_partialX_of_le {F : ℝ × ℝ → ℝ} {m n : WithTop ℕ∞}
    (hF : ContDiff ℝ n F) (hm : m + 1 ≤ n) : ContDiff ℝ m (partialX F) := by
  have hdiff := (hF.of_le (le_trans le_add_self hm)).differentiable one_ne_zero
  have heq : partialX F = fun p ↦ fderiv ℝ F p (1, 0) :=
    funext fun p ↦ partialX_eq_fderiv (hdiff p)
  rw [heq]; exact (hF.fderiv_right hm).clm_apply contDiff_const

/-- `partialY` lowers `ContDiff` regularity by at most one order. -/
theorem contDiff_partialY_of_le {F : ℝ × ℝ → ℝ} {m n : WithTop ℕ∞}
    (hF : ContDiff ℝ n F) (hm : m + 1 ≤ n) : ContDiff ℝ m (partialY F) := by
  have hdiff := (hF.of_le (le_trans le_add_self hm)).differentiable one_ne_zero
  have heq : partialY F = fun p ↦ fderiv ℝ F p (0, 1) :=
    funext fun p ↦ partialY_eq_fderiv (hdiff p)
  rw [heq]; exact (hF.fderiv_right hm).clm_apply contDiff_const

/-- `partialX` preserves `C^∞` smoothness on `ℝ × ℝ`. -/
theorem contDiff_partialX {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (partialX F) :=
  contDiff_partialX_of_le hF (by simp)
/-- `partialY` preserves `C^∞` smoothness on `ℝ × ℝ`. -/
theorem contDiff_partialY {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (partialY F) :=
  contDiff_partialY_of_le hF (by simp)

/-- `iterPartial i j` preserves `C^∞` smoothness on `ℝ × ℝ`. -/
theorem contDiff_iterPartial {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (i j : ℕ) :
    ContDiff ℝ ∞ (iterPartial i j F) := by
  induction i with
  | zero =>
    induction j with
    | zero => exact hF
    | succ j ih => rw [iterPartial_zero_succ]; exact contDiff_partialY ih
  | succ i ih => rw [iterPartial_succ_left]; exact contDiff_partialX ih

/-- Every `C^∞` bivariate function has differentiable iterated partials of all orders. -/
theorem differentiable_iterPartial {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (i j : ℕ) :
    Differentiable ℝ (iterPartial i j F) :=
  (contDiff_iterPartial hF i j).differentiable (by simp)

private lemma fderiv_fderiv_apply_eq {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) (p u v : ℝ × ℝ) :
    fderiv ℝ (fun q ↦ fderiv ℝ F q v) p u = fderiv ℝ (fderiv ℝ F) p u v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) p :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero p
  have hclm := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p hd.hasFDerivAt).fderiv
  exact DFunLike.congr_fun hclm u

/-- **Schwarz symmetry** for $C^2$ bivariate functions: $\partial_x \partial_y F =
\partial_y \partial_x F$. -/
theorem partialX_partialY_eq_partialY_partialX_of_contDiff_two {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) : partialX (partialY F) = partialY (partialX F) := by
  have hX1 : ContDiff ℝ 1 (partialX F) := contDiff_partialX_of_le hF (by norm_num)
  have hY1 : ContDiff ℝ 1 (partialY F) := contDiff_partialY_of_le hF (by norm_num)
  have hFdiff := (hF.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero
  have hXeq : partialX F = fun q ↦ fderiv ℝ F q (1, 0) :=
    funext fun q ↦ partialX_eq_fderiv (hFdiff q)
  have hYeq : partialY F = fun q ↦ fderiv ℝ F q (0, 1) :=
    funext fun q ↦ partialY_eq_fderiv (hFdiff q)
  funext p
  rw [partialX_eq_fderiv (hY1.differentiable one_ne_zero p),
    partialY_eq_fderiv (hX1.differentiable one_ne_zero p), hYeq, hXeq,
    fderiv_fderiv_apply_eq hF p (1, 0) (0, 1), fderiv_fderiv_apply_eq hF p (0, 1) (1, 0)]
  exact (hF.contDiffAt.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)

/-- **Schwarz symmetry** for smooth bivariate functions: $\partial_x \partial_y F =
\partial_y \partial_x F$. -/
theorem partialX_partialY_eq_partialY_partialX {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    partialX (partialY F) = partialY (partialX F) :=
  partialX_partialY_eq_partialY_partialX_of_contDiff_two (hF.of_le (by simp))

/-- Applying `partialY` to `iterPartial i j F` increments the second index for smooth `F`. -/
theorem partialY_iterPartial {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (i j : ℕ) :
    partialY (iterPartial i j F) = iterPartial i (j + 1) F := by
  induction i with
  | zero => exact (iterPartial_zero_succ j F).symm
  | succ i ih =>
    rw [iterPartial_succ_left,
      ← partialX_partialY_eq_partialY_partialX (contDiff_iterPartial hF i j),
      ih, iterPartial_succ_left]

/-- The $(n + 1) \times (n + 1)$ mixed Wronskian matrix of `F : ℝ × ℝ → ℝ` at `p`, whose row `j`
and column `i` entry is $\partial_x^i \partial_y^j F(p)$. -/
def wronskianMatrix (n : ℕ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun j i ↦ iterPartial i j F p

/-- The $(n + 1) \times (n + 1)$ mixed Wronskian determinant $W_n(F)(p)$. -/
def wronskianDet (n : ℕ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (wronskianMatrix n F p).det

/-- Definitional unfolding of `wronskianMatrix`. -/
theorem wronskianMatrix_def (n : ℕ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    wronskianMatrix n F p = Matrix.of fun (j i : Fin (n + 1)) ↦ iterPartial i j F p := by rfl
/-- Entry evaluation for `wronskianMatrix`: row `j` is $\partial_y^j$ and column `i` is
$\partial_x^i$. -/
@[simp, grind =]
theorem wronskianMatrix_apply (n : ℕ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (j i : Fin (n + 1)) :
    wronskianMatrix n F p j i = iterPartial i j F p := by rfl
/-- Definitional unfolding of `wronskianDet`. -/
theorem wronskianDet_def (n : ℕ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    wronskianDet n F p = (wronskianMatrix n F p).det := by rfl
/-- The $1 \times 1$ Wronskian determinant $W_0(F)$ equals $F$. -/
@[simp, grind =]
theorem wronskianDet_zero (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : wronskianDet 0 F p = F p := by
  simp [wronskianDet_def]

/-- Explicit expansion of the $3 \times 3$ Wronskian determinant $W_2(F)(p)$. -/
theorem wronskianDet_two_eq (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    wronskianDet 2 F p =
      F p * (iterPartial 1 1 F p * iterPartial 2 2 F p -
          iterPartial 2 1 F p * iterPartial 1 2 F p) -
        partialX F p * (partialY F p * iterPartial 2 2 F p -
          iterPartial 2 1 F p * iterPartial 0 2 F p) +
        iterPartial 2 0 F p * (partialY F p * iterPartial 1 2 F p -
          iterPartial 1 1 F p * iterPartial 0 2 F p) := by
  rw [wronskianDet_def, Matrix.det_fin_three]
  simp only [wronskianMatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    iterPartial_zero_zero, iterPartial_one_zero, iterPartial_zero_one]
  ring

private lemma contDiff_det_matrix {m : ℕ} {M : ℝ × ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ j i : Fin m, ContDiff ℝ ∞ (fun p ↦ M p j i)) :
    ContDiff ℝ ∞ (fun p ↦ (M p).det) := by
  have heq : (fun p ↦ (M p).det) = fun p ↦
      ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : Fin m, M p (σ j) j := by
    funext p; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun j _ ↦ hM (σ j) j)

/-- Smoothness of `wronskianDet n F` for smooth `F`. -/
theorem contDiff_wronskianDet {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (n : ℕ) :
    ContDiff ℝ ∞ (wronskianDet n F) :=
  contDiff_det_matrix fun j i ↦ contDiff_iterPartial hF i j

/-! ### 2. Discrete Motivating Relations and Continuous-Limit Asymptotics -/

/-- Discrete Coxeter–Conway diamond rule $E W - N S = 1$ on $\mathbb{Z} \times \mathbb{Z}$. -/
def IsDiscreteFriezeDiamond (v : ℤ → ℤ → ℝ) : Prop :=
  ∀ i j : ℤ, v (i + 1) j * v i (j - 1) - v i j * v (i + 1) (j - 1) = 1
/-- Unfolding equivalence for `IsDiscreteFriezeDiamond`. -/
theorem isDiscreteFriezeDiamond_iff (v : ℤ → ℤ → ℝ) :
    IsDiscreteFriezeDiamond v ↔
      ∀ i j : ℤ, v (i + 1) j * v i (j - 1) - v i j * v (i + 1) (j - 1) = 1 := Iff.rfl

/-- Discrete 2-frieze local diamond relation on $\mathbb{Z} \times \mathbb{Z}$. -/
def IsDiscreteTwoFriezeRelation (v : ℤ → ℤ → ℝ) : Prop :=
  ∀ i j : ℤ,
    v i j = v (i - 1) (j - 1) * v (i + 1) (j + 1) - v (i - 1) (j + 1) * v (i + 1) (j - 1)
/-- Unfolding equivalence for `IsDiscreteTwoFriezeRelation`. -/
theorem isDiscreteTwoFriezeRelation_iff (v : ℤ → ℤ → ℝ) :
    IsDiscreteTwoFriezeRelation v ↔ ∀ i j : ℤ,
      v i j = v (i - 1) (j - 1) * v (i + 1) (j + 1) - v (i - 1) (j + 1) * v (i + 1) (j - 1) :=
  Iff.rfl

/-- Infinitesimal Coxeter–Conway diamond expression
$H(x + \varepsilon, y + \varepsilon) H(x, y) - H(x, y + \varepsilon) H(x + \varepsilon, y)$. -/
def friezeDiamondDiff (H : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (ε : ℝ) : ℝ :=
  H (p.1 + ε, p.2 + ε) * H p - H (p.1, p.2 + ε) * H (p.1 + ε, p.2)
/-- Infinitesimal 2-frieze diamond expression
$F(x - \varepsilon, y - \varepsilon) F(x + \varepsilon, y + \varepsilon) -
F(x - \varepsilon, y + \varepsilon) F(x + \varepsilon, y - \varepsilon)$. -/
def twoFriezeDiamondDiff (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (ε : ℝ) : ℝ :=
  F (p.1 - ε, p.2 - ε) * F (p.1 + ε, p.2 + ε) -
    F (p.1 - ε, p.2 + ε) * F (p.1 + ε, p.2 - ε)

/-- Definitional unfolding of `friezeDiamondDiff`. -/
theorem friezeDiamondDiff_def (H : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (ε : ℝ) :
    friezeDiamondDiff H p ε =
      H (p.1 + ε, p.2 + ε) * H p - H (p.1, p.2 + ε) * H (p.1 + ε, p.2) := by rfl
/-- Definitional unfolding of `twoFriezeDiamondDiff`. -/
theorem twoFriezeDiamondDiff_def (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (ε : ℝ) :
    twoFriezeDiamondDiff F p ε =
      F (p.1 - ε, p.2 - ε) * F (p.1 + ε, p.2 + ε) -
        F (p.1 - ε, p.2 + ε) * F (p.1 + ε, p.2 - ε) := by rfl

private def affineSlice (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (a b t : ℝ) : ℝ :=
  F (p.1 + a * t, p.2 + b * t)

private lemma contDiff_affineSlice {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (p : ℝ × ℝ)
    (a b : ℝ) : ContDiff ℝ ∞ (affineSlice F p a b) :=
  hF.comp ((contDiff_const.add (contDiff_const.mul contDiff_id)).prodMk
    (contDiff_const.add (contDiff_const.mul contDiff_id)))

private lemma deriv_affineSlice {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (p : ℝ × ℝ) (a b : ℝ) :
    deriv (affineSlice F p a b) = fun t ↦
      a * affineSlice (partialX F) p a b t + b * affineSlice (partialY F) p a b t :=
  funext fun t ↦ (hasDerivAt_affineLine ((hF.differentiable (by simp)) _)).deriv

private lemma deriv_deriv_affineSlice_zero {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (p : ℝ × ℝ)
    (a b : ℝ) :
    deriv (deriv (affineSlice F p a b)) 0 =
      a ^ 2 * iterPartial 2 0 F p + 2 * a * b * iterPartial 1 1 F p +
        b ^ 2 * iterPartial 0 2 F p := by
  have dX := (contDiff_affineSlice (contDiff_partialX hF) p a b).differentiable (by simp) 0
  have dY := (contDiff_affineSlice (contDiff_partialY hF) p a b).differentiable (by simp) 0
  rw [deriv_affineSlice hF, deriv_fun_add (dX.const_mul a) (dY.const_mul b),
    deriv_const_mul a dX, deriv_const_mul b dY,
    deriv_affineSlice (contDiff_partialX hF), deriv_affineSlice (contDiff_partialY hF)]
  simp only [affineSlice, mul_zero, add_zero, Prod.mk.eta, iterPartial_succ_left,
    iterPartial_zero_succ, iterPartial_zero_zero, ← partialX_partialY_eq_partialY_partialX hF]
  ring

private lemma deriv_deriv_mul_zero {u v : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    deriv (deriv (fun t ↦ u t * v t)) 0 =
      deriv (deriv u) 0 * v 0 + 2 * deriv u 0 * deriv v 0 + u 0 * deriv (deriv v) 0 := by
  have hd1 : deriv (fun t ↦ u t * v t) = fun t ↦ deriv u t * v t + u t * deriv v t :=
    funext fun t ↦ deriv_fun_mul (hu.differentiable (by simp) t) (hv.differentiable (by simp) t)
  have du : DifferentiableAt ℝ u 0 := hu.differentiable (by simp) 0
  have dv : DifferentiableAt ℝ v 0 := hv.differentiable (by simp) 0
  have ddu : DifferentiableAt ℝ (deriv u) 0 :=
    (hu.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).differentiable_deriv_two 0
  have ddv : DifferentiableAt ℝ (deriv v) 0 :=
    (hv.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).differentiable_deriv_two 0
  rw [hd1, deriv_fun_add (ddu.fun_mul dv) (du.fun_mul ddv),
    deriv_fun_mul ddu dv, deriv_fun_mul du ddv]
  ring

/-- The infinitesimal frieze diamond vanishes at $\varepsilon = 0$. -/
@[simp, grind =]
theorem friezeDiamondDiff_zero (H : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    friezeDiamondDiff H p 0 = 0 := by simp [friezeDiamondDiff_def]

/-- The first $\varepsilon$-derivative of `friezeDiamondDiff H p` vanishes at $\varepsilon = 0$. -/
theorem deriv_friezeDiamondDiff_zero {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H) (p : ℝ × ℝ) :
    deriv (friezeDiamondDiff H p) 0 = 0 := by
  have heq : friezeDiamondDiff H p = fun t ↦
      affineSlice H p 1 1 t * affineSlice H p 0 0 t -
        affineSlice H p 0 1 t * affineSlice H p 1 0 t := by
    funext t; simp [friezeDiamondDiff_def, affineSlice]
  have d11 := (contDiff_affineSlice hH p 1 1).differentiable (by simp) 0
  have d00 := (contDiff_affineSlice hH p 0 0).differentiable (by simp) 0
  have d01 := (contDiff_affineSlice hH p 0 1).differentiable (by simp) 0
  have d10 := (contDiff_affineSlice hH p 1 0).differentiable (by simp) 0
  rw [heq, deriv_fun_sub (d11.fun_mul d00) (d01.fun_mul d10),
    deriv_fun_mul d11 d00, deriv_fun_mul d01 d10,
    deriv_affineSlice hH, deriv_affineSlice hH, deriv_affineSlice hH, deriv_affineSlice hH]
  simp only [affineSlice, mul_zero, add_zero, Prod.mk.eta]; ring

/-- Second-order Taylor coefficient of `friezeDiamondDiff H p` at $\varepsilon = 0$:
$\left.\frac{d^2}{d\varepsilon^2}\right|_{\varepsilon=0}
\mathrm{friezeDiamondDiff}(H, p)(\varepsilon) = 2 (H H_{xy} - H_x H_y)(p)$. -/
theorem deriv_deriv_friezeDiamondDiff_zero {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H) (p : ℝ × ℝ) :
    deriv (deriv (friezeDiamondDiff H p)) 0 =
      2 * (H p * partialX (partialY H) p - partialX H p * partialY H p) := by
  let u := fun t ↦ affineSlice H p 1 1 t * affineSlice H p 0 0 t
  let v := fun t ↦ affineSlice H p 0 1 t * affineSlice H p 1 0 t
  have hu : ContDiff ℝ ∞ u := (contDiff_affineSlice hH p 1 1).mul (contDiff_affineSlice hH p 0 0)
  have hv : ContDiff ℝ ∞ v := (contDiff_affineSlice hH p 0 1).mul (contDiff_affineSlice hH p 1 0)
  have heq : deriv (friezeDiamondDiff H p) = fun t ↦ deriv u t - deriv v t := by
    have hf : friezeDiamondDiff H p = fun t ↦ u t - v t := by
      funext t; simp [friezeDiamondDiff_def, u, v, affineSlice]
    funext t
    rw [hf, deriv_fun_sub (hu.differentiable (by simp) t) (hv.differentiable (by simp) t)]
  rw [heq, deriv_fun_sub ((hu.of_le (by simp)).differentiable_deriv_two 0)
      ((hv.of_le (by simp)).differentiable_deriv_two 0),
    deriv_deriv_mul_zero (contDiff_affineSlice hH p 1 1) (contDiff_affineSlice hH p 0 0),
    deriv_deriv_mul_zero (contDiff_affineSlice hH p 0 1) (contDiff_affineSlice hH p 1 0),
    deriv_deriv_affineSlice_zero hH, deriv_deriv_affineSlice_zero hH,
    deriv_deriv_affineSlice_zero hH, deriv_deriv_affineSlice_zero hH,
    deriv_affineSlice hH, deriv_affineSlice hH, deriv_affineSlice hH, deriv_affineSlice hH]
  simp only [affineSlice, mul_zero, add_zero, Prod.mk.eta, iterPartial_succ_left,
    iterPartial_zero_succ, iterPartial_zero_zero]; ring

/-- The infinitesimal 2-frieze diamond vanishes at $\varepsilon = 0$. -/
@[simp, grind =]
theorem twoFriezeDiamondDiff_zero (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    twoFriezeDiamondDiff F p 0 = 0 := by simp [twoFriezeDiamondDiff_def]

/-- The first $\varepsilon$-derivative of `twoFriezeDiamondDiff F p` vanishes at
$\varepsilon = 0$. -/
theorem deriv_twoFriezeDiamondDiff_zero {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (p : ℝ × ℝ) :
    deriv (twoFriezeDiamondDiff F p) 0 = 0 := by
  have heq : twoFriezeDiamondDiff F p = fun t ↦
      affineSlice F p (-1) (-1) t * affineSlice F p 1 1 t -
        affineSlice F p (-1) 1 t * affineSlice F p 1 (-1) t := by
    funext t; simp [twoFriezeDiamondDiff_def, affineSlice, sub_eq_add_neg]
  have dmm := (contDiff_affineSlice hF p (-1) (-1)).differentiable (by simp) 0
  have dpp := (contDiff_affineSlice hF p 1 1).differentiable (by simp) 0
  have dmp := (contDiff_affineSlice hF p (-1) 1).differentiable (by simp) 0
  have dpm := (contDiff_affineSlice hF p 1 (-1)).differentiable (by simp) 0
  rw [heq, deriv_fun_sub (dmm.fun_mul dpp) (dmp.fun_mul dpm),
    deriv_fun_mul dmm dpp, deriv_fun_mul dmp dpm,
    deriv_affineSlice hF, deriv_affineSlice hF, deriv_affineSlice hF, deriv_affineSlice hF]
  simp only [affineSlice, mul_zero, add_zero, Prod.mk.eta]; ring

/-- Second-order Taylor coefficient of `twoFriezeDiamondDiff F p` at $\varepsilon = 0$:
$\left.\frac{d^2}{d\varepsilon^2}\right|_{\varepsilon=0}
\mathrm{twoFriezeDiamondDiff}(F, p)(\varepsilon) = 8 (F F_{xy} - F_x F_y)(p)$. -/
theorem deriv_deriv_twoFriezeDiamondDiff_zero {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (p : ℝ × ℝ) :
    deriv (deriv (twoFriezeDiamondDiff F p)) 0 =
      8 * (F p * partialX (partialY F) p - partialX F p * partialY F p) := by
  let u := fun t ↦ affineSlice F p (-1) (-1) t * affineSlice F p 1 1 t
  let v := fun t ↦ affineSlice F p (-1) 1 t * affineSlice F p 1 (-1) t
  have hu : ContDiff ℝ ∞ u :=
    (contDiff_affineSlice hF p (-1) (-1)).mul (contDiff_affineSlice hF p 1 1)
  have hv : ContDiff ℝ ∞ v :=
    (contDiff_affineSlice hF p (-1) 1).mul (contDiff_affineSlice hF p 1 (-1))
  have heq : deriv (twoFriezeDiamondDiff F p) = fun t ↦ deriv u t - deriv v t := by
    have hf : twoFriezeDiamondDiff F p = fun t ↦ u t - v t := by
      funext t; simp [twoFriezeDiamondDiff_def, u, v, affineSlice, sub_eq_add_neg]
    funext t
    rw [hf, deriv_fun_sub (hu.differentiable (by simp) t) (hv.differentiable (by simp) t)]
  rw [heq, deriv_fun_sub ((hu.of_le (by simp)).differentiable_deriv_two 0)
      ((hv.of_le (by simp)).differentiable_deriv_two 0),
    deriv_deriv_mul_zero (contDiff_affineSlice hF p (-1) (-1)) (contDiff_affineSlice hF p 1 1),
    deriv_deriv_mul_zero (contDiff_affineSlice hF p (-1) 1) (contDiff_affineSlice hF p 1 (-1)),
    deriv_deriv_affineSlice_zero hF, deriv_deriv_affineSlice_zero hF,
    deriv_deriv_affineSlice_zero hF, deriv_deriv_affineSlice_zero hF,
    deriv_affineSlice hF, deriv_affineSlice hF, deriv_affineSlice hF, deriv_affineSlice hF]
  simp only [affineSlice, mul_zero, add_zero, Prod.mk.eta, iterPartial_succ_left,
    iterPartial_zero_succ, iterPartial_zero_zero]; ring

/-! ### 3. Continuous Frieze Patterns and Canonical Examples -/

/-- A local continuous frieze pattern on `ℝ × ℝ`: a smooth function $H(x, y)$ satisfying
$H H_{xy} - H_x H_y = 1$ and $H(x, x) = 0$, $H_y(x, x) = 1$, $H_x(x, x) = -1$. -/
def IsContinuousFrieze (H : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ H ∧
    (∀ x y, H (x, y) * partialX (partialY H) (x, y) - partialX H (x, y) * partialY H (x, y) = 1) ∧
    (∀ x, H (x, x) = 0 ∧ partialY H (x, x) = 1 ∧ partialX H (x, x) = -1)

/-- Unfolding equivalence for `IsContinuousFrieze`. -/
theorem isContinuousFrieze_iff (H : ℝ × ℝ → ℝ) :
    IsContinuousFrieze H ↔
      ContDiff ℝ ∞ H ∧
        (∀ x y,
          H (x, y) * partialX (partialY H) (x, y) - partialX H (x, y) * partialY H (x, y) = 1) ∧
        (∀ x, H (x, x) = 0 ∧ partialY H (x, x) = 1 ∧ partialX H (x, x) = -1) := Iff.rfl

/-- A closed continuous frieze pattern of period `T > 0`: a smooth function $H : \mathbb{R} \times
\mathbb{R} \to \mathbb{R}$ satisfying $H H_{xy} - H_x H_y = 1$, diagonal boundary values
$H(x, x) = 0$, $H_y(x, x) = 1$, $H_x(x, x) = -1$, positivity $H(x, y) > 0$ on $x < y < x + T$,
and antiperiodicity $H(x + T, y) = H(x, y + T) = -H(x, y)$. -/
def IsClosedContinuousFrieze (T : ℝ) (H : ℝ × ℝ → ℝ) : Prop :=
  0 < T ∧ ContDiff ℝ ∞ H ∧
    (∀ x y, H (x, y) * partialX (partialY H) (x, y) - partialX H (x, y) * partialY H (x, y) = 1) ∧
    (∀ x, H (x, x) = 0 ∧ partialY H (x, x) = 1 ∧ partialX H (x, x) = -1) ∧
    (∀ x y, x < y → y < x + T → 0 < H (x, y)) ∧
    (∀ x y, H (x + T, y) = -H (x, y) ∧ H (x, y + T) = -H (x, y))

/-- Unfolding equivalence for `IsClosedContinuousFrieze`. -/
theorem isClosedContinuousFrieze_iff (T : ℝ) (H : ℝ × ℝ → ℝ) :
    IsClosedContinuousFrieze T H ↔
      0 < T ∧ ContDiff ℝ ∞ H ∧
        (∀ x y,
          H (x, y) * partialX (partialY H) (x, y) - partialX H (x, y) * partialY H (x, y) = 1) ∧
        (∀ x, H (x, x) = 0 ∧ partialY H (x, x) = 1 ∧ partialX H (x, x) = -1) ∧
        (∀ x y, x < y → y < x + T → 0 < H (x, y)) ∧
        (∀ x y, H (x + T, y) = -H (x, y) ∧ H (x, y + T) = -H (x, y)) := Iff.rfl

/-- Every closed continuous frieze pattern is a local continuous frieze pattern. -/
theorem IsClosedContinuousFrieze.isContinuousFrieze {T : ℝ} {H : ℝ × ℝ → ℝ}
    (h : IsClosedContinuousFrieze T H) : IsContinuousFrieze H := ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩
/-- Period positivity of a closed continuous frieze. -/
theorem IsClosedContinuousFrieze.period_pos {T : ℝ} {H : ℝ × ℝ → ℝ}
    (h : IsClosedContinuousFrieze T H) : 0 < T := h.1
/-- Smoothness of a closed continuous frieze. -/
theorem IsClosedContinuousFrieze.contDiff {T : ℝ} {H : ℝ × ℝ → ℝ}
    (h : IsClosedContinuousFrieze T H) : ContDiff ℝ ∞ H := h.2.1

/-- The affine difference $H(x, y) = y - x$ (from $f(x) = x$) is a smooth continuous frieze. -/
theorem isContinuousFrieze_sub : IsContinuousFrieze (fun p : ℝ × ℝ ↦ p.2 - p.1) := by
  have hX : partialX (fun q : ℝ × ℝ ↦ q.2 - q.1) = fun _ ↦ -1 := by
    funext p
    rw [partialX_sub (differentiable_snd p) (differentiable_fst p), partialX_snd, partialX_fst]
    ring
  have hY : partialY (fun q : ℝ × ℝ ↦ q.2 - q.1) = fun _ ↦ 1 := by
    funext p
    rw [partialY_sub (differentiable_snd p) (differentiable_fst p), partialY_snd, partialY_fst]
    ring
  refine ⟨contDiff_snd.sub contDiff_fst, fun x y ↦ ?_, fun x ↦ by simp [hX, hY]⟩
  rw [hY, partialX_const, hX]; ring

private lemma partialX_comp_sub_snd_fst {g : ℝ → ℝ} (hg : Differentiable ℝ g) :
    partialX (fun q : ℝ × ℝ ↦ g (q.2 - q.1)) = fun q ↦ -deriv g (q.2 - q.1) := by
  funext p
  have hinner : HasDerivAt (fun x : ℝ ↦ p.2 - x) (0 - 1) p.1 :=
    (hasDerivAt_const p.1 p.2).sub (hasDerivAt_id p.1)
  rw [zero_sub] at hinner
  exact (HasDerivAt.comp p.1 (hg (p.2 - p.1)).hasDerivAt hinner).deriv.trans (by ring)

private lemma partialY_comp_sub_snd_fst {g : ℝ → ℝ} (hg : Differentiable ℝ g) :
    partialY (fun q : ℝ × ℝ ↦ g (q.2 - q.1)) = fun q ↦ deriv g (q.2 - q.1) := by
  funext p
  have hinner : HasDerivAt (fun y : ℝ ↦ y - p.1) 1 p.2 := by
    simpa using (hasDerivAt_id p.2).sub_const p.1
  exact (HasDerivAt.comp p.2 (hg (p.2 - p.1)).hasDerivAt hinner).deriv.trans (mul_one _)

/-- Canonical trigonometric continuous frieze $H(x, y) = \sin(y - x)$ of antiperiod $\pi$. -/
def sineFrieze (p : ℝ × ℝ) : ℝ := Real.sin (p.2 - p.1)
/-- Evaluation of `sineFrieze`. -/
@[simp, grind =]
theorem sineFrieze_apply (p : ℝ × ℝ) : sineFrieze p = Real.sin (p.2 - p.1) := by rfl

/-- `sineFrieze` ($H(x, y) = \sin(y - x)$) is a closed continuous frieze of antiperiod $\pi$. -/
theorem isClosedContinuousFrieze_sineFrieze :
    IsClosedContinuousFrieze Real.pi sineFrieze := by
  have hdef : sineFrieze = fun q : ℝ × ℝ ↦ Real.sin (q.2 - q.1) := funext sineFrieze_apply
  have hX : partialX sineFrieze = fun q ↦ -Real.cos (q.2 - q.1) := by
    rw [hdef, partialX_comp_sub_snd_fst Real.differentiable_sin]; simp [Real.deriv_sin]
  have hY : partialY sineFrieze = fun q ↦ Real.cos (q.2 - q.1) := by
    rw [hdef, partialY_comp_sub_snd_fst Real.differentiable_sin]; simp [Real.deriv_sin]
  have hXY : partialX (partialY sineFrieze) = fun q ↦ Real.sin (q.2 - q.1) := by
    rw [hY, partialX_comp_sub_snd_fst Real.differentiable_cos]; simp
  refine ⟨Real.pi_pos, Real.contDiff_sin.comp (contDiff_snd.sub contDiff_fst), ?_, ?_, ?_, ?_⟩
  · intro x y; rw [sineFrieze_apply, hXY, hX, hY]
    linear_combination Real.sin_sq_add_cos_sq (y - x)
  · intro x; simp [sineFrieze_apply, hX, hY]
  · intro x y hxy hyT; rw [sineFrieze_apply]
    exact Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hxy) (by linarith)
  · intro x y; simp only [sineFrieze_apply]
    exact ⟨by rw [show y - (x + Real.pi) = (y - x) - Real.pi by ring, Real.sin_sub_pi],
      by rw [show y + Real.pi - x = (y - x) + Real.pi by ring, Real.sin_add_pi]⟩

/-- Explicit affine formula $(f(y) - f(x)) / \sqrt{f'(x) f'(y)}$ specialized to $f(x) = \tan x$ on
an open branch where $\cos x > 0$ and $\cos y > 0$ recovers `sineFrieze (x, y) = sin (y - x)`. -/
theorem tan_affine_frieze_eq_sineFrieze {x y : ℝ} (hx : 0 < Real.cos x) (hy : 0 < Real.cos y) :
    (Real.tan y - Real.tan x) / Real.sqrt (deriv Real.tan x * deriv Real.tan y) =
      sineFrieze (x, y) := by
  have hprod : 1 / Real.cos x ^ 2 * (1 / Real.cos y ^ 2) = (1 / (Real.cos x * Real.cos y)) ^ 2 := by
    field_simp
  have hpos : 0 ≤ 1 / (Real.cos x * Real.cos y) := div_nonneg zero_le_one (mul_pos hx hy).le
  rw [Real.deriv_tan x, Real.deriv_tan y, hprod, Real.sqrt_sq hpos, sineFrieze_apply,
    Real.sin_sub, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
  have hcx : Real.cos x ≠ 0 := hx.ne'
  have hcy : Real.cos y ≠ 0 := hy.ne'
  field_simp

/-! ### 4. Continuous 2-Friezes, Continuous $\mathrm{SL}_3$-Tilings, and Benchmark Example -/

/-- The continuous 2-frieze partner operator $\mathcal{P}(F) = F F_{xy} - F_x F_y$. -/
def twoFriezePartner (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  F p * partialX (partialY F) p - partialX F p * partialY F p
/-- Definitional unfolding of `twoFriezePartner`. -/
theorem twoFriezePartner_def (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    twoFriezePartner F p = F p * partialX (partialY F) p - partialX F p * partialY F p := by rfl
/-- The $2 \times 2$ Wronskian determinant $W_1(F)$ agrees identically with `twoFriezePartner F`. -/
@[simp, grind =]
theorem wronskianDet_one (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    wronskianDet 1 F p = twoFriezePartner F p := by
  simp [wronskianDet_def, Matrix.det_fin_two, twoFriezePartner_def]

/-- `twoFriezePartner` preserves `C^∞` smoothness. -/
theorem contDiff_twoFriezePartner {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (twoFriezePartner F) :=
  (hF.mul (contDiff_partialX (contDiff_partialY hF))).sub
    ((contDiff_partialX hF).mul (contDiff_partialY hF))

/-- `twoFriezePartner` commutes with coordinate swap for smooth functions. -/
theorem twoFriezePartner_swap {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (p : ℝ × ℝ) :
    twoFriezePartner (fun q ↦ F q.swap) p = twoFriezePartner F p.swap := by
  have hYX : partialX (partialY (fun q ↦ F q.swap)) p = partialX (partialY F) p.swap := by
    rw [show partialY (fun q ↦ F q.swap) = fun q ↦ partialX F q.swap from
        funext (partialY_swap F),
      partialX_swap, ← partialX_partialY_eq_partialY_partialX hF]
  rw [twoFriezePartner_def, twoFriezePartner_def, hYX, partialX_swap, partialY_swap]; ring

/-- A continuous 2-frieze is a pair of smooth functions $F, G : \mathbb{R} \times \mathbb{R} \to
\mathbb{R}$ satisfying $G = F F_{xy} - F_x F_y$ and $F = G G_{xy} - G_x G_y$. -/
def IsContinuousTwoFrieze (F G : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ G ∧
    (∀ p, G p = twoFriezePartner F p) ∧ (∀ p, F p = twoFriezePartner G p)
/-- Unfolding equivalence for `IsContinuousTwoFrieze`. -/
theorem isContinuousTwoFrieze_iff (F G : ℝ × ℝ → ℝ) :
    IsContinuousTwoFrieze F G ↔
      ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ G ∧
        (∀ p, G p = twoFriezePartner F p) ∧ (∀ p, F p = twoFriezePartner G p) := Iff.rfl
/-- Symmetry of `IsContinuousTwoFrieze`. -/
theorem IsContinuousTwoFrieze.symm {F G : ℝ × ℝ → ℝ} (h : IsContinuousTwoFrieze F G) :
    IsContinuousTwoFrieze G F := ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
/-- Left smoothness projection of `IsContinuousTwoFrieze`. -/
theorem IsContinuousTwoFrieze.contDiff_left {F G : ℝ × ℝ → ℝ} (h : IsContinuousTwoFrieze F G) :
    ContDiff ℝ ∞ F := h.1
/-- Right smoothness projection of `IsContinuousTwoFrieze`. -/
theorem IsContinuousTwoFrieze.contDiff_right {F G : ℝ × ℝ → ℝ} (h : IsContinuousTwoFrieze F G) :
    ContDiff ℝ ∞ G := h.2.1

/-- Upper diagonal boundary condition for a continuous 2-frieze component:
$F(x, x) = F_x(x, x) = F_y(x, x) = 0$, $F_{xx}(x, x) = F_{yy}(x, x) = 1$, and
$F_{xy}(x, x) = -1$ for all $x \in \mathbb{R}$. -/
def HasTwoFriezeBoundary (F : ℝ × ℝ → ℝ) : Prop :=
  ∀ x : ℝ,
    F (x, x) = 0 ∧ partialX F (x, x) = 0 ∧ partialY F (x, x) = 0 ∧
      partialX (partialX F) (x, x) = 1 ∧ partialY (partialY F) (x, x) = 1 ∧
      partialX (partialY F) (x, x) = -1
/-- Unfolding equivalence for `HasTwoFriezeBoundary`. -/
theorem hasTwoFriezeBoundary_iff (F : ℝ × ℝ → ℝ) :
    HasTwoFriezeBoundary F ↔
      ∀ x : ℝ,
        F (x, x) = 0 ∧ partialX F (x, x) = 0 ∧ partialY F (x, x) = 0 ∧
          partialX (partialX F) (x, x) = 1 ∧ partialY (partialY F) (x, x) = 1 ∧
          partialX (partialY F) (x, x) = -1 := Iff.rfl

/-- Along the diagonal $y = x$, `HasTwoFriezeBoundary F` forces $W_2(F)(x, x) = 1$. -/
theorem HasTwoFriezeBoundary.wronskianDet_two_diag {F : ℝ × ℝ → ℝ}
    (hF : HasTwoFriezeBoundary F) (x : ℝ) : wronskianDet 2 F (x, x) = 1 := by
  obtain ⟨h0, hx, hy, hxx, hyy, hxy⟩ := hF x
  rw [wronskianDet_two_eq]
  simp only [iterPartial_succ_left, iterPartial_zero_succ, iterPartial_zero_zero]
  rw [h0, hx, hy, hxx, hyy, hxy]; ring

/-- Double periodicity $F(x + T, y) = F(x, y)$ and $F(x, y + T) = F(x, y)$ with period $T$. -/
def IsDoublyPeriodic (T : ℝ) (F : ℝ × ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, F (x + T, y) = F (x, y) ∧ F (x, y + T) = F (x, y)
/-- Unfolding equivalence for `IsDoublyPeriodic`. -/
theorem isDoublyPeriodic_iff (T : ℝ) (F : ℝ × ℝ → ℝ) :
    IsDoublyPeriodic T F ↔ ∀ x y : ℝ, F (x + T, y) = F (x, y) ∧ F (x, y + T) = F (x, y) :=
  Iff.rfl

/-- `partialX` preserves double periodicity. -/
theorem IsDoublyPeriodic.partialX {T : ℝ} {F : ℝ × ℝ → ℝ} (h : IsDoublyPeriodic T F) :
    IsDoublyPeriodic T (partialX F) := by
  intro x y; constructor
  · rw [partialX_def, partialX_def]; dsimp only
    rw [← deriv_comp_add_const (fun t ↦ F (t, y)) T x]
    congr 1; funext t; exact (h t y).1
  · rw [partialX_def, partialX_def]; dsimp only
    congr 1; funext t; exact (h t y).2

/-- `partialY` preserves double periodicity. -/
theorem IsDoublyPeriodic.partialY {T : ℝ} {F : ℝ × ℝ → ℝ} (h : IsDoublyPeriodic T F) :
    IsDoublyPeriodic T (partialY F) := by
  intro x y; constructor
  · rw [partialY_def, partialY_def]; dsimp only
    congr 1; funext t; exact (h x t).1
  · rw [partialY_def, partialY_def]; dsimp only
    rw [← deriv_comp_add_const (fun t ↦ F (x, t)) T y]
    congr 1; funext t; exact (h x t).2

/-- `iterPartial i j` preserves double periodicity. -/
theorem IsDoublyPeriodic.iterPartial {T : ℝ} {F : ℝ × ℝ → ℝ} (h : IsDoublyPeriodic T F)
    (i j : ℕ) : IsDoublyPeriodic T (iterPartial i j F) := by
  induction i with
  | zero =>
    induction j with
    | zero => exact h
    | succ j ih => rw [iterPartial_zero_succ]; exact ih.partialY
  | succ i ih => rw [iterPartial_succ_left]; exact ih.partialX

/-- A closed continuous 2-frieze of period `T > 0` is a continuous 2-frieze `(F, G)` whose
components satisfy the diagonal boundary conditions and double `T`-periodicity. -/
def IsClosedContinuousTwoFrieze (T : ℝ) (F G : ℝ × ℝ → ℝ) : Prop :=
  0 < T ∧ IsContinuousTwoFrieze F G ∧ HasTwoFriezeBoundary F ∧ HasTwoFriezeBoundary G ∧
    IsDoublyPeriodic T F ∧ IsDoublyPeriodic T G
/-- Unfolding equivalence for `IsClosedContinuousTwoFrieze`. -/
theorem isClosedContinuousTwoFrieze_iff (T : ℝ) (F G : ℝ × ℝ → ℝ) :
    IsClosedContinuousTwoFrieze T F G ↔
      0 < T ∧ IsContinuousTwoFrieze F G ∧ HasTwoFriezeBoundary F ∧ HasTwoFriezeBoundary G ∧
        IsDoublyPeriodic T F ∧ IsDoublyPeriodic T G := Iff.rfl
/-- Symmetry of `IsClosedContinuousTwoFrieze`. -/
theorem IsClosedContinuousTwoFrieze.symm {T : ℝ} {F G : ℝ × ℝ → ℝ}
    (h : IsClosedContinuousTwoFrieze T F G) : IsClosedContinuousTwoFrieze T G F :=
  ⟨h.1, h.2.1.symm, h.2.2.2.1, h.2.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩
/-- Period positivity of a closed continuous 2-frieze. -/
theorem IsClosedContinuousTwoFrieze.period_pos {T : ℝ} {F G : ℝ × ℝ → ℝ}
    (h : IsClosedContinuousTwoFrieze T F G) : 0 < T := h.1
/-- Underlying `IsContinuousTwoFrieze` of a closed continuous 2-frieze. -/
theorem IsClosedContinuousTwoFrieze.isContinuousTwoFrieze {T : ℝ} {F G : ℝ × ℝ → ℝ}
    (h : IsClosedContinuousTwoFrieze T F G) : IsContinuousTwoFrieze F G := h.2.1

/-- A positive closed continuous 2-frieze of period `T > 0` satisfies $F(x, y) > 0$ and
$G(x, y) > 0$ whenever $x < y < x + T$. -/
def IsPositiveClosedContinuousTwoFrieze (T : ℝ) (F G : ℝ × ℝ → ℝ) : Prop :=
  IsClosedContinuousTwoFrieze T F G ∧
    (∀ x y, x < y → y < x + T → 0 < F (x, y)) ∧ (∀ x y, x < y → y < x + T → 0 < G (x, y))
/-- Unfolding equivalence for `IsPositiveClosedContinuousTwoFrieze`. -/
theorem isPositiveClosedContinuousTwoFrieze_iff (T : ℝ) (F G : ℝ × ℝ → ℝ) :
    IsPositiveClosedContinuousTwoFrieze T F G ↔
      IsClosedContinuousTwoFrieze T F G ∧
        (∀ x y, x < y → y < x + T → 0 < F (x, y)) ∧
        (∀ x y, x < y → y < x + T → 0 < G (x, y)) := Iff.rfl
/-- Symmetry of `IsPositiveClosedContinuousTwoFrieze`. -/
theorem IsPositiveClosedContinuousTwoFrieze.symm {T : ℝ} {F G : ℝ × ℝ → ℝ}
    (h : IsPositiveClosedContinuousTwoFrieze T F G) :
    IsPositiveClosedContinuousTwoFrieze T G F := ⟨h.1.symm, h.2.2, h.2.1⟩
/-- Underlying `IsClosedContinuousTwoFrieze` of a positive closed continuous 2-frieze. -/
theorem IsPositiveClosedContinuousTwoFrieze.isClosedContinuousTwoFrieze {T : ℝ} {F G : ℝ × ℝ → ℝ}
    (h : IsPositiveClosedContinuousTwoFrieze T F G) : IsClosedContinuousTwoFrieze T F G := h.1

/-- A continuous $\mathrm{SL}_3$-tiling is a smooth function $F : \mathbb{R} \times \mathbb{R} \to
\mathbb{R}$ whose $3 \times 3$ mixed Wronskian determinant $W_2(F)$ is identically `1`. -/
def IsContinuousSL3Tiling (F : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ F ∧ ∀ p : ℝ × ℝ, wronskianDet 2 F p = 1
/-- Unfolding equivalence for `IsContinuousSL3Tiling`. -/
theorem isContinuousSL3Tiling_iff (F : ℝ × ℝ → ℝ) :
    IsContinuousSL3Tiling F ↔ ContDiff ℝ ∞ F ∧ ∀ p : ℝ × ℝ, wronskianDet 2 F p = 1 := Iff.rfl
/-- Smoothness of a continuous $\mathrm{SL}_3$-tiling. -/
theorem IsContinuousSL3Tiling.contDiff {F : ℝ × ℝ → ℝ} (h : IsContinuousSL3Tiling F) :
    ContDiff ℝ ∞ F := h.1
/-- Unit $3 \times 3$ Wronskian determinant of a continuous $\mathrm{SL}_3$-tiling. -/
theorem IsContinuousSL3Tiling.wronskianDet_two {F : ℝ × ℝ → ℝ} (h : IsContinuousSL3Tiling F)
    (p : ℝ × ℝ) : wronskianDet 2 F p = 1 := h.2 p

/-- A tame continuous $\mathrm{SL}_3$-tiling is a continuous $\mathrm{SL}_3$-tiling whose
$4 \times 4$ mixed Wronskian determinant $W_3(F)$ vanishes identically. -/
def IsTameContinuousSL3Tiling (F : ℝ × ℝ → ℝ) : Prop :=
  IsContinuousSL3Tiling F ∧ ∀ p : ℝ × ℝ, wronskianDet 3 F p = 0
/-- Unfolding equivalence for `IsTameContinuousSL3Tiling`. -/
theorem isTameContinuousSL3Tiling_iff (F : ℝ × ℝ → ℝ) :
    IsTameContinuousSL3Tiling F ↔
      IsContinuousSL3Tiling F ∧ ∀ p : ℝ × ℝ, wronskianDet 3 F p = 0 := Iff.rfl
/-- Underlying `IsContinuousSL3Tiling` of a tame continuous $\mathrm{SL}_3$-tiling. -/
theorem IsTameContinuousSL3Tiling.isContinuousSL3Tiling {F : ℝ × ℝ → ℝ}
    (h : IsTameContinuousSL3Tiling F) : IsContinuousSL3Tiling F := h.1
/-- Smoothness of a tame continuous $\mathrm{SL}_3$-tiling. -/
theorem IsTameContinuousSL3Tiling.contDiff {F : ℝ × ℝ → ℝ}
    (h : IsTameContinuousSL3Tiling F) : ContDiff ℝ ∞ F := h.1.1

/-- Canonical trigonometric 2-frieze benchmark $F(x, y) = 1 - \cos(x - y)$ of period $2\pi$. -/
def cosineTwoFrieze (p : ℝ × ℝ) : ℝ := 1 - Real.cos (p.1 - p.2)
/-- Evaluation of `cosineTwoFrieze`. -/
@[simp, grind =]
theorem cosineTwoFrieze_apply (p : ℝ × ℝ) :
    cosineTwoFrieze p = 1 - Real.cos (p.1 - p.2) := by rfl
/-- Smoothness of `cosineTwoFrieze`. -/
theorem contDiff_cosineTwoFrieze : ContDiff ℝ ∞ cosineTwoFrieze :=
  contDiff_const.sub (Real.contDiff_cos.comp (contDiff_fst.sub contDiff_snd))

private lemma partialX_comp_sub_fst_snd {g : ℝ → ℝ} (hg : Differentiable ℝ g) :
    partialX (fun q : ℝ × ℝ ↦ g (q.1 - q.2)) = fun q ↦ deriv g (q.1 - q.2) := by
  funext p
  have hinner : HasDerivAt (fun x : ℝ ↦ x - p.2) 1 p.1 := by
    simpa using (hasDerivAt_id p.1).sub_const p.2
  exact (HasDerivAt.comp p.1 (hg (p.1 - p.2)).hasDerivAt hinner).deriv.trans (mul_one _)

private lemma partialY_comp_sub_fst_snd {g : ℝ → ℝ} (hg : Differentiable ℝ g) :
    partialY (fun q : ℝ × ℝ ↦ g (q.1 - q.2)) = fun q ↦ -deriv g (q.1 - q.2) := by
  funext p
  have hinner : HasDerivAt (fun y : ℝ ↦ p.1 - y) (0 - 1) p.2 :=
    (hasDerivAt_const p.2 p.1).sub (hasDerivAt_id p.2)
  rw [zero_sub] at hinner
  exact (HasDerivAt.comp p.2 (hg (p.1 - p.2)).hasDerivAt hinner).deriv.trans (by ring)

private lemma cosineTwoFrieze_partials :
    partialX cosineTwoFrieze = (fun p ↦ Real.sin (p.1 - p.2)) ∧
      partialY cosineTwoFrieze = (fun p ↦ -Real.sin (p.1 - p.2)) ∧
      partialX (partialX cosineTwoFrieze) = (fun p ↦ Real.cos (p.1 - p.2)) ∧
      partialY (partialY cosineTwoFrieze) = (fun p ↦ Real.cos (p.1 - p.2)) ∧
      partialX (partialY cosineTwoFrieze) = (fun p ↦ -Real.cos (p.1 - p.2)) := by
  have hdef : cosineTwoFrieze = fun q : ℝ × ℝ ↦ (fun u ↦ 1 - Real.cos u) (q.1 - q.2) :=
    funext cosineTwoFrieze_apply
  have hg : Differentiable ℝ (fun u : ℝ ↦ 1 - Real.cos u) :=
    (differentiable_const 1).sub Real.differentiable_cos
  have hX : partialX cosineTwoFrieze = fun p ↦ Real.sin (p.1 - p.2) := by
    rw [hdef, partialX_comp_sub_fst_snd hg]; funext p; simp
  have hY : partialY cosineTwoFrieze = fun p ↦ -Real.sin (p.1 - p.2) := by
    rw [hdef, partialY_comp_sub_fst_snd hg]; funext p; simp
  have hXX : partialX (partialX cosineTwoFrieze) = fun p ↦ Real.cos (p.1 - p.2) := by
    rw [hX, partialX_comp_sub_fst_snd Real.differentiable_sin]; simp [Real.deriv_sin]
  have hYY : partialY (partialY cosineTwoFrieze) = fun p ↦ Real.cos (p.1 - p.2) := by
    have hYn : partialY cosineTwoFrieze = fun q ↦ (fun u ↦ -Real.sin u) (q.1 - q.2) := hY
    rw [hYn, partialY_comp_sub_fst_snd Real.differentiable_sin.fun_neg]
    funext p; simp [deriv.fun_neg, Real.deriv_sin]
  have hXY : partialX (partialY cosineTwoFrieze) = fun p ↦ -Real.cos (p.1 - p.2) := by
    have hYn : partialY cosineTwoFrieze = fun q ↦ (fun u ↦ -Real.sin u) (q.1 - q.2) := hY
    rw [hYn, partialX_comp_sub_fst_snd Real.differentiable_sin.fun_neg]
    funext p; simp [deriv.fun_neg, Real.deriv_sin]
  exact ⟨hX, hY, hXX, hYY, hXY⟩

/-- Self-duality of `cosineTwoFrieze` under `twoFriezePartner`. -/
theorem twoFriezePartner_cosineTwoFrieze (p : ℝ × ℝ) :
    twoFriezePartner cosineTwoFrieze p = cosineTwoFrieze p := by
  obtain ⟨hX, hY, -, -, hXY⟩ := cosineTwoFrieze_partials
  rw [twoFriezePartner_def, hXY, hX, hY, cosineTwoFrieze_apply]
  linear_combination Real.sin_sq_add_cos_sq (p.1 - p.2)

/-- `(cosineTwoFrieze, cosineTwoFrieze)` is a positive closed continuous 2-frieze of period
$2\pi$. -/
theorem isPositiveClosedContinuousTwoFrieze_cosineTwoFrieze :
    IsPositiveClosedContinuousTwoFrieze (2 * Real.pi) cosineTwoFrieze cosineTwoFrieze := by
  obtain ⟨hX, hY, hXX, hYY, hXY⟩ := cosineTwoFrieze_partials
  have htf : IsContinuousTwoFrieze cosineTwoFrieze cosineTwoFrieze :=
    ⟨contDiff_cosineTwoFrieze, contDiff_cosineTwoFrieze,
      fun p ↦ (twoFriezePartner_cosineTwoFrieze p).symm,
      fun p ↦ (twoFriezePartner_cosineTwoFrieze p).symm⟩
  have hbnd : HasTwoFriezeBoundary cosineTwoFrieze := fun x ↦ by
    rw [hXX, hYY, hXY, hX, hY, cosineTwoFrieze_apply]; simp
  have hper : IsDoublyPeriodic (2 * Real.pi) cosineTwoFrieze := fun x y ↦ by
    simp only [cosineTwoFrieze_apply]
    exact ⟨by rw [show x + 2 * Real.pi - y = (x - y) + 2 * Real.pi by ring, Real.cos_add_two_pi],
      by rw [show x - (y + 2 * Real.pi) = (x - y) - 2 * Real.pi by ring, Real.cos_sub_two_pi]⟩
  have hpos : ∀ x y, x < y → y < x + 2 * Real.pi → 0 < cosineTwoFrieze (x, y) := by
    intro x y hxy hyT
    rw [cosineTwoFrieze_apply, ← Real.cos_neg, neg_sub]
    have hcos : Real.cos (y - x) = 1 - 2 * Real.sin ((y - x) / 2) ^ 2 := by
      conv_lhs => rw [show y - x = 2 * ((y - x) / 2) by ring]
      rw [Real.cos_two_mul']
      linear_combination Real.sin_sq_add_cos_sq ((y - x) / 2)
    have hsin : 0 < Real.sin ((y - x) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [hcos]; nlinarith [sq_pos_of_pos hsin]
  exact ⟨⟨by positivity, htf, hbnd, hbnd, hper, hper⟩, hpos, hpos⟩

/-! ### 5. Dodgson Condensation, Equivalence with $\mathrm{SL}_3$-Tilings, and Automatic Tameness -/

/-- First $x$-derivative of `twoFriezePartner F` as a $2 \times 2$ minor of $W_2(F)$:
$G_x = F F_{xxy} - F_y F_{xx}$. -/
theorem partialX_twoFriezePartner {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (p : ℝ × ℝ) :
    partialX (twoFriezePartner F) p =
      F p * iterPartial 2 1 F p - partialY F p * iterPartial 2 0 F p := by
  have d00 := differentiable_iterPartial hF 0 0 p
  have d10 := differentiable_iterPartial hF 1 0 p
  have d01 := differentiable_iterPartial hF 0 1 p
  have d11 := differentiable_iterPartial hF 1 1 p
  have heq : twoFriezePartner F = fun q ↦
      iterPartial 0 0 F q * iterPartial 1 1 F q - iterPartial 1 0 F q * iterPartial 0 1 F q :=
    funext (twoFriezePartner_def F)
  rw [heq, partialX_sub (d00.fun_mul d11) (d10.fun_mul d01),
    partialX_mul d00 d11, partialX_mul d10 d01,
    partialX_iterPartial, partialX_iterPartial, partialX_iterPartial]
  simp only [iterPartial_succ_left, iterPartial_zero_succ, iterPartial_zero_zero]; ring

/-- First $y$-derivative of `twoFriezePartner F` as a $2 \times 2$ minor of $W_2(F)$:
$G_y = F F_{xyy} - F_x F_{yy}$. -/
theorem partialY_twoFriezePartner {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (p : ℝ × ℝ) :
    partialY (twoFriezePartner F) p =
      F p * iterPartial 1 2 F p - partialX F p * iterPartial 0 2 F p := by
  have d00 := differentiable_iterPartial hF 0 0 p
  have d10 := differentiable_iterPartial hF 1 0 p
  have d01 := differentiable_iterPartial hF 0 1 p
  have d11 := differentiable_iterPartial hF 1 1 p
  have heq : twoFriezePartner F = fun q ↦
      iterPartial 0 0 F q * iterPartial 1 1 F q - iterPartial 1 0 F q * iterPartial 0 1 F q :=
    funext (twoFriezePartner_def F)
  rw [heq, partialY_sub (d00.fun_mul d11) (d10.fun_mul d01),
    partialY_mul d00 d11, partialY_mul d10 d01,
    partialY_iterPartial hF, partialY_iterPartial hF, partialY_iterPartial hF]
  simp only [iterPartial_succ_left, iterPartial_zero_succ, iterPartial_zero_zero]; ring

/-- Mixed $xy$-derivative of `twoFriezePartner F` as the corner $2 \times 2$ minor of $W_2(F)$:
$G_{xy} = F F_{xxyy} - F_{xx} F_{yy}$. -/
theorem partialX_partialY_twoFriezePartner {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (p : ℝ × ℝ) :
    partialX (partialY (twoFriezePartner F)) p =
      F p * iterPartial 2 2 F p - iterPartial 2 0 F p * iterPartial 0 2 F p := by
  have hGY : partialY (twoFriezePartner F) = fun q ↦
      iterPartial 0 0 F q * iterPartial 1 2 F q - iterPartial 1 0 F q * iterPartial 0 2 F q :=
    funext (partialY_twoFriezePartner hF)
  have d00 := differentiable_iterPartial hF 0 0 p
  have d12 := differentiable_iterPartial hF 1 2 p
  have d10 := differentiable_iterPartial hF 1 0 p
  have d02 := differentiable_iterPartial hF 0 2 p
  rw [hGY, partialX_sub (d00.fun_mul d12) (d10.fun_mul d02),
    partialX_mul d00 d12, partialX_mul d10 d02,
    partialX_iterPartial, partialX_iterPartial, partialX_iterPartial]
  simp only [iterPartial_succ_left, iterPartial_zero_succ, iterPartial_zero_zero]; ring

/-- **Dodgson condensation identity**: for $G = F F_{xy} - F_x F_y$,
$G G_{xy} - G_x G_y = F \cdot W_2(F)$. -/
theorem twoFriezePartner_twoFriezePartner {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (p : ℝ × ℝ) :
    twoFriezePartner (twoFriezePartner F) p = F p * wronskianDet 2 F p := by
  rw [twoFriezePartner_def, partialX_partialY_twoFriezePartner hF,
    partialX_twoFriezePartner hF, partialY_twoFriezePartner hF,
    twoFriezePartner_def, wronskianDet_two_eq]
  simp only [iterPartial_succ_left, iterPartial_zero_succ, iterPartial_zero_zero]; ring

/-- Every continuous $\mathrm{SL}_3$-tiling $F$ forms a continuous 2-frieze together with its
partner $G = F F_{xy} - F_x F_y$. -/
theorem IsContinuousSL3Tiling.isContinuousTwoFrieze {F : ℝ × ℝ → ℝ}
    (hF : IsContinuousSL3Tiling F) :
    IsContinuousTwoFrieze F (twoFriezePartner F) := by
  refine ⟨hF.1, contDiff_twoFriezePartner hF.1, fun _ ↦ rfl, fun p ↦ ?_⟩
  rw [twoFriezePartner_twoFriezePartner hF.1 p, hF.2 p, mul_one]

private lemma partialX_eq_zero_of_eqOn_zero {H : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)}
    (hW : IsOpen W) (h0 : ∀ r ∈ W, H r = 0) {r : ℝ × ℝ} (hr : r ∈ W) : partialX H r = 0 := by
  have hmem : {x : ℝ | (x, r.2) ∈ W} ∈ 𝓝 r.1 :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hW.mem_nhds hr)
  have hev : (fun x ↦ H (x, r.2)) =ᶠ[𝓝 r.1] fun _ ↦ (0 : ℝ) :=
    eventually_of_mem hmem fun x hx ↦ h0 (x, r.2) hx
  rw [partialX_def, hev.deriv_eq, deriv_const]

private lemma partialY_eq_zero_of_eqOn_zero {H : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)}
    (hW : IsOpen W) (h0 : ∀ r ∈ W, H r = 0) {r : ℝ × ℝ} (hr : r ∈ W) : partialY H r = 0 := by
  have hmem : {y : ℝ | (r.1, y) ∈ W} ∈ 𝓝 r.2 :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hW.mem_nhds hr)
  have hev : (fun y ↦ H (r.1, y)) =ᶠ[𝓝 r.2] fun _ ↦ (0 : ℝ) :=
    eventually_of_mem hmem fun y hy ↦ h0 (r.1, y) hy
  rw [partialY_def, hev.deriv_eq, deriv_const]

private lemma wronskianDet_two_eq_zero_of_eqOn_zero {F : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)}
    (hW : IsOpen W) (h0 : ∀ r ∈ W, F r = 0) {q : ℝ × ℝ} (hq : q ∈ W) :
    wronskianDet 2 F q = 0 := by
  have h1 : ∀ r ∈ W, partialX F r = 0 := fun r hr ↦ partialX_eq_zero_of_eqOn_zero hW h0 hr
  have h2 : iterPartial 2 0 F q = 0 := by
    rw [iterPartial_succ_left, iterPartial_one_zero]
    exact partialX_eq_zero_of_eqOn_zero hW h1 hq
  rw [wronskianDet_two_eq, h0 q hq, h1 q hq, h2]; ring

/-- For any continuous 2-frieze `(F, G)`, $F(p) (W_2(F)(p) - 1) = 0$ everywhere. -/
theorem IsContinuousTwoFrieze.mul_wronskianDet_two_sub_one_eq_zero {F G : ℝ × ℝ → ℝ}
    (hFG : IsContinuousTwoFrieze F G) (p : ℝ × ℝ) :
    F p * (wronskianDet 2 F p - 1) = 0 := by
  have hFp : F p = F p * wronskianDet 2 F p := by
    calc F p = twoFriezePartner G p := hFG.2.2.2 p
      _ = twoFriezePartner (twoFriezePartner F) p := by rw [funext hFG.2.2.1]
      _ = F p * wronskianDet 2 F p := twoFriezePartner_twoFriezePartner hFG.1 p
  linear_combination -hFp

/-- For any continuous 2-frieze `(F, G)`, $\{p \in \mathbb{R}^2 \mid W_2(F)(p) = 1\}$ is clopen. -/
theorem IsContinuousTwoFrieze.isClopen_setOf_wronskianDet_two_eq_one {F G : ℝ × ℝ → ℝ}
    (hFG : IsContinuousTwoFrieze F G) :
    IsClopen {p : ℝ × ℝ | wronskianDet 2 F p = 1} := by
  let K : Set (ℝ × ℝ) := {p | wronskianDet 2 F p = 1}
  have hKclosed : IsClosed K :=
    isClosed_eq (contDiff_wronskianDet hFG.1 2).continuous continuous_const
  refine ⟨hKclosed, isOpen_iff_mem_nhds.mpr fun p hp ↦ ?_⟩
  let φ : ℝ × ℝ → ℝ := fun q ↦ F q ^ 2 + partialX F q ^ 2 + iterPartial 2 0 F q ^ 2
  have hφcont : Continuous φ :=
    ((hFG.1.continuous.pow 2).add ((contDiff_partialX hFG.1).continuous.pow 2)).add
      ((contDiff_iterPartial hFG.1 2 0).continuous.pow 2)
  have hφpos : 0 < φ p := by
    refine lt_of_le_of_ne (by positivity) fun hzero ↦ ?_
    have s1 := sq_nonneg (F p)
    have s2 := sq_nonneg (partialX F p)
    have s3 := sq_nonneg (iterPartial 2 0 F p)
    have hF0 : F p = 0 := by nlinarith
    have hFX0 : partialX F p = 0 := by nlinarith
    have hFXX0 : iterPartial 2 0 F p = 0 := by nlinarith
    have hdet0 : wronskianDet 2 F p = 0 := by rw [wronskianDet_two_eq, hF0, hFX0, hFXX0]; ring
    have hp1 : wronskianDet 2 F p = 1 := hp
    linarith
  let U : Set (ℝ × ℝ) := {q | 0 < φ q}
  have hUopen : IsOpen U := isOpen_lt continuous_const hφcont
  refine Filter.mem_of_superset (hUopen.mem_nhds hφpos) fun q hq ↦ ?_
  by_contra hqK
  let W : Set (ℝ × ℝ) := U ∩ Kᶜ
  have hWopen : IsOpen W := hUopen.inter hKclosed.isOpen_compl
  have hFzero : ∀ r ∈ W, F r = 0 := fun r hr ↦
    (mul_eq_zero.mp (hFG.mul_wronskianDet_two_sub_one_eq_zero r)).resolve_right
      (sub_ne_zero.mpr hr.2)
  have hFXzero : ∀ r ∈ W, partialX F r = 0 :=
    fun r hr ↦ partialX_eq_zero_of_eqOn_zero hWopen hFzero hr
  have hFXXzero : ∀ r ∈ W, iterPartial 2 0 F r = 0 := by
    intro r hr; rw [iterPartial_succ_left, iterPartial_one_zero]
    exact partialX_eq_zero_of_eqOn_zero hWopen hFXzero hr
  have hφq0 : φ q = 0 := by
    dsimp only [φ]
    rw [hFzero q ⟨hq, hqK⟩, hFXzero q ⟨hq, hqK⟩, hFXXzero q ⟨hq, hqK⟩]; ring
  have hφqpos : 0 < φ q := hq
  linarith

/-- If `(F, G)` is a continuous 2-frieze and $W_2(F)(p_0) = 1$ at some point $p_0$, then `F` is a
continuous $\mathrm{SL}_3$-tiling. -/
theorem IsContinuousTwoFrieze.isContinuousSL3Tiling_of_exists_wronskianDet_eq_one
    {F G : ℝ × ℝ → ℝ} (hFG : IsContinuousTwoFrieze F G)
    (hex : ∃ p₀ : ℝ × ℝ, wronskianDet 2 F p₀ = 1) : IsContinuousSL3Tiling F := by
  obtain ⟨p₀, hp₀⟩ := hex
  have huniv := hFG.isClopen_setOf_wronskianDet_two_eq_one.eq_univ ⟨p₀, hp₀⟩
  exact ⟨hFG.1, fun p ↦ Set.eq_univ_iff_forall.mp huniv p⟩

/-- If `(F, G)` is a continuous 2-frieze and $F(p_0) \ne 0$ at some point $p_0$, then `F` is a
continuous $\mathrm{SL}_3$-tiling. -/
theorem IsContinuousTwoFrieze.isContinuousSL3Tiling_of_exists_ne_zero
    {F G : ℝ × ℝ → ℝ} (hFG : IsContinuousTwoFrieze F G) (hex : ∃ p₀ : ℝ × ℝ, F p₀ ≠ 0) :
    IsContinuousSL3Tiling F := by
  obtain ⟨p₀, hp₀⟩ := hex
  refine hFG.isContinuousSL3Tiling_of_exists_wronskianDet_eq_one ⟨p₀, sub_eq_zero.mp ?_⟩
  exact (mul_eq_zero.mp (hFG.mul_wronskianDet_two_sub_one_eq_zero p₀)).resolve_left hp₀

/-- If `(F, G)` is a continuous 2-frieze and `HasTwoFriezeBoundary F`, then `F` is a continuous
$\mathrm{SL}_3$-tiling (without requiring periodicity or positivity). -/
theorem IsContinuousTwoFrieze.isContinuousSL3Tiling_of_boundary
    {F G : ℝ × ℝ → ℝ} (hFG : IsContinuousTwoFrieze F G) (hFb : HasTwoFriezeBoundary F) :
    IsContinuousSL3Tiling F :=
  hFG.isContinuousSL3Tiling_of_exists_wronskianDet_eq_one ⟨(0, 0), hFb.wronskianDet_two_diag 0⟩

/-- **Unconditional $\mathrm{SL}_3$-tiling property for closed continuous 2-friezes**: every closed
continuous 2-frieze `(F, G)` has both `F` and `G` as continuous $\mathrm{SL}_3$-tilings. -/
theorem IsClosedContinuousTwoFrieze.isContinuousSL3Tiling {T : ℝ} {F G : ℝ × ℝ → ℝ}
    (h : IsClosedContinuousTwoFrieze T F G) :
    IsContinuousSL3Tiling F ∧ IsContinuousSL3Tiling G :=
  ⟨h.2.1.isContinuousSL3Tiling_of_boundary h.2.2.1,
    h.2.1.symm.isContinuousSL3Tiling_of_boundary h.2.2.2.1⟩
/-- Left projection of `IsClosedContinuousTwoFrieze.isContinuousSL3Tiling`. -/
theorem IsClosedContinuousTwoFrieze.isContinuousSL3Tiling_left {T : ℝ} {F G : ℝ × ℝ → ℝ}
    (h : IsClosedContinuousTwoFrieze T F G) : IsContinuousSL3Tiling F := h.isContinuousSL3Tiling.1
/-- Right projection of `IsClosedContinuousTwoFrieze.isContinuousSL3Tiling`. -/
theorem IsClosedContinuousTwoFrieze.isContinuousSL3Tiling_right {T : ℝ} {F G : ℝ × ℝ → ℝ}
    (h : IsClosedContinuousTwoFrieze T F G) : IsContinuousSL3Tiling G := h.isContinuousSL3Tiling.2

/-- Every positive closed continuous 2-frieze `(F, G)` has both `F` and `G` as continuous
$\mathrm{SL}_3$-tilings. -/
theorem IsPositiveClosedContinuousTwoFrieze.isContinuousSL3Tiling {T : ℝ} {F G : ℝ × ℝ → ℝ}
    (h : IsPositiveClosedContinuousTwoFrieze T F G) :
    IsContinuousSL3Tiling F ∧ IsContinuousSL3Tiling G := h.1.isContinuousSL3Tiling

/-- First-order coefficient $q(x, y) = \det(V, V_{xx}, V_{xxx})$ in $F_{xxx} + q F_x + r F = 0$
for $V = (F, F_y, F_{yy})^T$. -/
def sl3TilingCoeffQ (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (Matrix.of fun (j i : Fin 3) ↦ iterPartial (![0, 2, 3] i) j F p).det
/-- Zeroth-order coefficient $r(x, y) = -\det(V_x, V_{xx}, V_{xxx})$ in
$F_{xxx} + q F_x + r F = 0$ for $V = (F, F_y, F_{yy})^T$. -/
def sl3TilingCoeffR (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(Matrix.of fun (j i : Fin 3) ↦ iterPartial (![1, 2, 3] i) j F p).det

/-- Definitional unfolding of `sl3TilingCoeffQ`. -/
theorem sl3TilingCoeffQ_def (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    sl3TilingCoeffQ F p =
      (Matrix.of fun (j i : Fin 3) ↦ iterPartial (![0, 2, 3] i) j F p).det := by rfl
/-- Definitional unfolding of `sl3TilingCoeffR`. -/
theorem sl3TilingCoeffR_def (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    sl3TilingCoeffR F p =
      -(Matrix.of fun (j i : Fin 3) ↦ iterPartial (![1, 2, 3] i) j F p).det := by rfl

/-- Smoothness of `sl3TilingCoeffQ F` for smooth `F`. -/
theorem contDiff_sl3TilingCoeffQ {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (sl3TilingCoeffQ F) :=
  contDiff_det_matrix fun j i ↦ contDiff_iterPartial hF (![0, 2, 3] i) j
/-- Smoothness of `sl3TilingCoeffR F` for smooth `F`. -/
theorem contDiff_sl3TilingCoeffR {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (sl3TilingCoeffR F) :=
  ContDiff.neg (contDiff_det_matrix fun j i ↦ contDiff_iterPartial hF (![1, 2, 3] i) j)

private lemma partialX_wronskianDet_two {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (p : ℝ × ℝ) :
    partialX (wronskianDet 2 F) p =
      (Matrix.of fun (j i : Fin 3) ↦ iterPartial (![0, 1, 3] i) j F p).det := by
  have hd : ∀ i j : ℕ, DifferentiableAt ℝ (iterPartial i j F) p :=
    fun i j ↦ differentiable_iterPartial hF i j p
  have hexp : wronskianDet 2 F = fun q ↦
      iterPartial 0 0 F q *
          (iterPartial 1 1 F q * iterPartial 2 2 F q -
            iterPartial 2 1 F q * iterPartial 1 2 F q) -
        iterPartial 1 0 F q *
          (iterPartial 0 1 F q * iterPartial 2 2 F q -
            iterPartial 2 1 F q * iterPartial 0 2 F q) +
        iterPartial 2 0 F q *
          (iterPartial 0 1 F q * iterPartial 1 2 F q -
            iterPartial 1 1 F q * iterPartial 0 2 F q) :=
    funext fun q ↦ by
      simpa [iterPartial_zero_zero, iterPartial_one_zero, iterPartial_zero_one] using
        wronskianDet_two_eq F q
  have dA := ((hd 1 1).fun_mul (hd 2 2)).fun_sub ((hd 2 1).fun_mul (hd 1 2))
  have dB := ((hd 0 1).fun_mul (hd 2 2)).fun_sub ((hd 2 1).fun_mul (hd 0 2))
  have dC := ((hd 0 1).fun_mul (hd 1 2)).fun_sub ((hd 1 1).fun_mul (hd 0 2))
  have dAB := ((hd 0 0).fun_mul dA).fun_sub ((hd 1 0).fun_mul dB)
  rw [hexp, partialX_add dAB ((hd 2 0).fun_mul dC),
    partialX_sub ((hd 0 0).fun_mul dA) ((hd 1 0).fun_mul dB),
    partialX_mul (hd 0 0) dA, partialX_mul (hd 1 0) dB, partialX_mul (hd 2 0) dC,
    partialX_sub ((hd 1 1).fun_mul (hd 2 2)) ((hd 2 1).fun_mul (hd 1 2)),
    partialX_sub ((hd 0 1).fun_mul (hd 2 2)) ((hd 2 1).fun_mul (hd 0 2)),
    partialX_sub ((hd 0 1).fun_mul (hd 1 2)) ((hd 1 1).fun_mul (hd 0 2)),
    partialX_mul (hd 1 1) (hd 2 2), partialX_mul (hd 2 1) (hd 1 2),
    partialX_mul (hd 0 1) (hd 2 2), partialX_mul (hd 2 1) (hd 0 2),
    partialX_mul (hd 0 1) (hd 1 2), partialX_mul (hd 1 1) (hd 0 2)]
  simp only [partialX_iterPartial, Nat.reduceAdd, Matrix.det_fin_three, Matrix.of_apply,
    Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  ring

private lemma iterPartial_three_fin3_eq_zero {F : ℝ × ℝ → ℝ} (hF : IsContinuousSL3Tiling F)
    (k : Fin 3) (p : ℝ × ℝ) :
    iterPartial 3 k F p + sl3TilingCoeffQ F p * iterPartial 1 k F p +
      sl3TilingCoeffR F p * iterPartial 0 k F p = 0 := by
  have hdet1 : wronskianDet 2 F p = 1 := hF.2 p
  have hdet0 : (Matrix.of fun (j i : Fin 3) ↦ iterPartial (![0, 1, 3] i) j F p).det = 0 := by
    rw [← partialX_wronskianDet_two hF.1 p, funext hF.2, partialX_const]
  have hplucker :
      wronskianDet 2 F p * iterPartial 3 k F p -
        (Matrix.of fun (j i : Fin 3) ↦ iterPartial (![0, 1, 3] i) j F p).det *
          iterPartial 2 k F p +
        sl3TilingCoeffQ F p * iterPartial 1 k F p +
        sl3TilingCoeffR F p * iterPartial 0 k F p = 0 := by
    fin_cases k <;>
      simp [wronskianDet_def, sl3TilingCoeffQ_def, sl3TilingCoeffR_def, Matrix.det_fin_three] <;>
      ring
  rw [hdet1, hdet0] at hplucker; linarith

private lemma not_eqOn_zero_twoFriezePartner_of_isOpen {F : ℝ × ℝ → ℝ}
    (hF : IsContinuousSL3Tiling F) {O : Set (ℝ × ℝ)} (hO : IsOpen O) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ O) (hzero : ∀ p ∈ O, twoFriezePartner F p = 0) : False := by
  let G := twoFriezePartner F
  have hGX : ∀ p ∈ O, partialX G p = 0 := fun p hp ↦ partialX_eq_zero_of_eqOn_zero hO hzero hp
  have hGY : ∀ p ∈ O, partialY G p = 0 := fun p hp ↦ partialY_eq_zero_of_eqOn_zero hO hzero hp
  have hGXY : ∀ p ∈ O, partialX (partialY G) p = 0 :=
    fun p hp ↦ partialX_eq_zero_of_eqOn_zero hO hGY hp
  have hFzero : ∀ p ∈ O, F p = 0 := by
    intro p hp
    have hG0 : G p = 0 := hzero p hp
    have hGG : twoFriezePartner G p = 0 := by
      rw [twoFriezePartner_def, hG0, hGX p hp, hGY p hp, hGXY p hp]; ring
    have hdodgson := twoFriezePartner_twoFriezePartner hF.1 p
    rw [hF.2 p, mul_one] at hdodgson
    exact hdodgson.symm.trans hGG
  have hdet0 := wronskianDet_two_eq_zero_of_eqOn_zero hO hFzero hp₀
  linarith [hF.2 p₀]

private lemma partialY_sl3TilingCoeff_aux {F : ℝ × ℝ → ℝ} (hF : IsContinuousSL3Tiling F)
    (p : ℝ × ℝ) :
    partialY (sl3TilingCoeffQ F) p * partialX F p +
        partialY (sl3TilingCoeffR F) p * F p = 0 ∧
      partialY (sl3TilingCoeffQ F) p * iterPartial 1 1 F p +
        partialY (sl3TilingCoeffR F) p * partialY F p = 0 := by
  let q := sl3TilingCoeffQ F
  let r := sl3TilingCoeffR F
  have dq : DifferentiableAt ℝ q p := (contDiff_sl3TilingCoeffQ hF.1).differentiable (by simp) p
  have dr : DifferentiableAt ℝ r p := (contDiff_sl3TilingCoeffR hF.1).differentiable (by simp) p
  have hd : ∀ i j : ℕ, DifferentiableAt ℝ (iterPartial i j F) p :=
    fun i j ↦ differentiable_iterPartial hF.1 i j p
  have hk0 : (fun s ↦ iterPartial 3 0 F s + q s * iterPartial 1 0 F s +
      r s * iterPartial 0 0 F s) = fun _ ↦ 0 :=
    funext fun s ↦ by simpa [q, r] using iterPartial_three_fin3_eq_zero hF 0 s
  have hk1 : (fun s ↦ iterPartial 3 1 F s + q s * iterPartial 1 1 F s +
      r s * iterPartial 0 1 F s) = fun _ ↦ 0 :=
    funext fun s ↦ by simpa [q, r] using iterPartial_three_fin3_eq_zero hF 1 s
  have hdiff0 : partialY (fun s ↦ iterPartial 3 0 F s + q s * iterPartial 1 0 F s +
      r s * iterPartial 0 0 F s) p = 0 := by rw [hk0, partialY_const]
  rw [partialY_add ((hd 3 0).fun_add (dq.fun_mul (hd 1 0))) (dr.fun_mul (hd 0 0)),
    partialY_add (hd 3 0) (dq.fun_mul (hd 1 0)),
    partialY_mul dq (hd 1 0), partialY_mul dr (hd 0 0),
    partialY_iterPartial hF.1, partialY_iterPartial hF.1, partialY_iterPartial hF.1] at hdiff0
  have heq1 := iterPartial_three_fin3_eq_zero hF 1 p
  simp only [Fin.val_one] at heq1
  have hdiff1 : partialY (fun s ↦ iterPartial 3 1 F s + q s * iterPartial 1 1 F s +
      r s * iterPartial 0 1 F s) p = 0 := by rw [hk1, partialY_const]
  rw [partialY_add ((hd 3 1).fun_add (dq.fun_mul (hd 1 1))) (dr.fun_mul (hd 0 1)),
    partialY_add (hd 3 1) (dq.fun_mul (hd 1 1)),
    partialY_mul dq (hd 1 1), partialY_mul dr (hd 0 1),
    partialY_iterPartial hF.1, partialY_iterPartial hF.1, partialY_iterPartial hF.1] at hdiff1
  have heq2 := iterPartial_three_fin3_eq_zero hF 2 p
  simp only [Fin.val_two] at heq2
  refine ⟨?_, ?_⟩
  · simp only [iterPartial_zero_zero, iterPartial_one_zero] at hdiff0 ⊢; linarith
  · simp only [iterPartial_zero_one] at hdiff1 ⊢; linarith

/-- For any continuous $\mathrm{SL}_3$-tiling `F`, $\partial_y q = 0$ everywhere. -/
theorem partialY_sl3TilingCoeffQ_eq_zero {F : ℝ × ℝ → ℝ} (hF : IsContinuousSL3Tiling F)
    (p₀ : ℝ × ℝ) : partialY (sl3TilingCoeffQ F) p₀ = 0 := by
  by_contra hne
  let O : Set (ℝ × ℝ) := {p | partialY (sl3TilingCoeffQ F) p ≠ 0}
  have hO : IsOpen O :=
    isOpen_ne_fun (contDiff_partialY (contDiff_sl3TilingCoeffQ hF.1)).continuous continuous_const
  refine not_eqOn_zero_twoFriezePartner_of_isOpen hF hO hne fun p hp ↦ ?_
  obtain ⟨h1, h2⟩ := partialY_sl3TilingCoeff_aux hF p
  have hmul : partialY (sl3TilingCoeffQ F) p * twoFriezePartner F p = 0 := by
    rw [twoFriezePartner_def]
    simp only [iterPartial_succ_left, iterPartial_zero_succ, iterPartial_zero_zero] at h2
    linear_combination F p * h2 - partialY F p * h1
  exact (mul_eq_zero.mp hmul).resolve_left hp

/-- For any continuous $\mathrm{SL}_3$-tiling `F`, $\partial_y r = 0$ everywhere. -/
theorem partialY_sl3TilingCoeffR_eq_zero {F : ℝ × ℝ → ℝ} (hF : IsContinuousSL3Tiling F)
    (p₀ : ℝ × ℝ) : partialY (sl3TilingCoeffR F) p₀ = 0 := by
  by_contra hne
  let O : Set (ℝ × ℝ) := {p | partialY (sl3TilingCoeffR F) p ≠ 0}
  have hO : IsOpen O :=
    isOpen_ne_fun (contDiff_partialY (contDiff_sl3TilingCoeffR hF.1)).continuous continuous_const
  refine not_eqOn_zero_twoFriezePartner_of_isOpen hF hO hne fun p hp ↦ ?_
  obtain ⟨h1, h2⟩ := partialY_sl3TilingCoeff_aux hF p
  have hmul : partialY (sl3TilingCoeffR F) p * twoFriezePartner F p = 0 := by
    rw [twoFriezePartner_def]
    simp only [iterPartial_succ_left, iterPartial_zero_succ, iterPartial_zero_zero] at h2
    linear_combination partialX (partialY F) p * h1 - partialX F p * h2
  exact (mul_eq_zero.mp hmul).resolve_left hp

/-- For a continuous $\mathrm{SL}_3$-tiling `F`, `sl3TilingCoeffQ F (x, y)` depends only on `x`. -/
theorem sl3TilingCoeffQ_eq_of_fst {F : ℝ × ℝ → ℝ} (hF : IsContinuousSL3Tiling F)
    (x y₁ y₂ : ℝ) : sl3TilingCoeffQ F (x, y₁) = sl3TilingCoeffQ F (x, y₂) := by
  have hdiff : Differentiable ℝ (fun y ↦ sl3TilingCoeffQ F (x, y)) :=
    ((contDiff_sl3TilingCoeffQ hF.1).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp)
  exact is_const_of_deriv_eq_zero hdiff (fun y ↦ partialY_sl3TilingCoeffQ_eq_zero hF (x, y)) y₁ y₂

/-- For a continuous $\mathrm{SL}_3$-tiling `F`, `sl3TilingCoeffR F (x, y)` depends only on `x`. -/
theorem sl3TilingCoeffR_eq_of_fst {F : ℝ × ℝ → ℝ} (hF : IsContinuousSL3Tiling F)
    (x y₁ y₂ : ℝ) : sl3TilingCoeffR F (x, y₁) = sl3TilingCoeffR F (x, y₂) := by
  have hdiff : Differentiable ℝ (fun y ↦ sl3TilingCoeffR F (x, y)) :=
    ((contDiff_sl3TilingCoeffR hF.1).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp)
  exact is_const_of_deriv_eq_zero hdiff (fun y ↦ partialY_sl3TilingCoeffR_eq_zero hF (x, y)) y₁ y₂

/-- Every $y$-derivative $\partial_y^j F$ of a continuous $\mathrm{SL}_3$-tiling satisfies
$\partial_x^3 \partial_y^j F + q \partial_x \partial_y^j F + r \partial_y^j F = 0$. -/
theorem iterPartial_three_add_sl3TilingCoeff_eq_zero {F : ℝ × ℝ → ℝ}
    (hF : IsContinuousSL3Tiling F) (j : ℕ) (p : ℝ × ℝ) :
    iterPartial 3 j F p + sl3TilingCoeffQ F p * iterPartial 1 j F p +
      sl3TilingCoeffR F p * iterPartial 0 j F p = 0 := by
  induction j generalizing p with
  | zero => exact iterPartial_three_fin3_eq_zero hF 0 p
  | succ j ih =>
    have dq : DifferentiableAt ℝ (sl3TilingCoeffQ F) p :=
      (contDiff_sl3TilingCoeffQ hF.1).differentiable (by simp) p
    have dr : DifferentiableAt ℝ (sl3TilingCoeffR F) p :=
      (contDiff_sl3TilingCoeffR hF.1).differentiable (by simp) p
    have hd : ∀ i : ℕ, DifferentiableAt ℝ (iterPartial i j F) p :=
      fun i ↦ differentiable_iterPartial hF.1 i j p
    have hY0 : partialY (fun s ↦ iterPartial 3 j F s +
        sl3TilingCoeffQ F s * iterPartial 1 j F s +
        sl3TilingCoeffR F s * iterPartial 0 j F s) p = 0 := by
      rw [funext ih, partialY_const]
    rw [partialY_add ((hd 3).fun_add (dq.fun_mul (hd 1))) (dr.fun_mul (hd 0)),
      partialY_add (hd 3) (dq.fun_mul (hd 1)),
      partialY_mul dq (hd 1), partialY_mul dr (hd 0),
      partialY_sl3TilingCoeffQ_eq_zero hF p, partialY_sl3TilingCoeffR_eq_zero hF p,
      partialY_iterPartial hF.1, partialY_iterPartial hF.1, partialY_iterPartial hF.1] at hY0
    linarith

/-- Division-free $2 \times 2$ determinant identity for `sl3TilingCoeffQ`:
$q \cdot (F F_{xy} - F_x F_y) = F_{xxx} F_y - F F_{xxxy}$. -/
theorem sl3TilingCoeffQ_mul_twoFriezePartner {F : ℝ × ℝ → ℝ} (hF : IsContinuousSL3Tiling F)
    (p : ℝ × ℝ) :
    sl3TilingCoeffQ F p * twoFriezePartner F p =
      iterPartial 3 0 F p * partialY F p - F p * iterPartial 3 1 F p := by
  have h0 := iterPartial_three_add_sl3TilingCoeff_eq_zero hF 0 p
  have h1 := iterPartial_three_add_sl3TilingCoeff_eq_zero hF 1 p
  simp only [twoFriezePartner_def, iterPartial_succ_left, iterPartial_zero_succ,
    iterPartial_zero_zero] at h0 h1 ⊢
  linear_combination F p * h1 - partialY F p * h0

/-- Packaging of the $y$-independent smooth third-order ODE
$F_{xxx}(x, y) + q(x) F_x(x, y) + r(x) F(x, y) = 0$ (and all its $y$-derivatives) satisfied by
every continuous $\mathrm{SL}_3$-tiling $F$. -/
theorem exists_x_ode_of_isContinuousSL3Tiling {F : ℝ × ℝ → ℝ} (hF : IsContinuousSL3Tiling F) :
    ∃ q r : ℝ → ℝ, ContDiff ℝ ∞ q ∧ ContDiff ℝ ∞ r ∧
      (∀ x y, q x = sl3TilingCoeffQ F (x, y) ∧ r x = sl3TilingCoeffR F (x, y)) ∧
      ∀ (j : ℕ) (x y : ℝ),
        iterPartial 3 j F (x, y) + q x * iterPartial 1 j F (x, y) +
          r x * iterPartial 0 j F (x, y) = 0 := by
  refine ⟨fun x ↦ sl3TilingCoeffQ F (x, 0), fun x ↦ sl3TilingCoeffR F (x, 0),
    (contDiff_sl3TilingCoeffQ hF.1).comp (contDiff_id.prodMk contDiff_const),
    (contDiff_sl3TilingCoeffR hF.1).comp (contDiff_id.prodMk contDiff_const),
    fun x y ↦ ⟨sl3TilingCoeffQ_eq_of_fst hF x 0 y, sl3TilingCoeffR_eq_of_fst hF x 0 y⟩,
    fun j x y ↦ ?_⟩
  dsimp only
  rw [sl3TilingCoeffQ_eq_of_fst hF x 0 y, sl3TilingCoeffR_eq_of_fst hF x 0 y]
  exact iterPartial_three_add_sl3TilingCoeff_eq_zero hF j (x, y)

/-- **Automatic tameness of smooth continuous $\mathrm{SL}_3$-tilings**: every smooth function
$F : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ with $W_2(F) \equiv 1$ automatically satisfies
$W_3(F) \equiv 0$. -/
theorem IsContinuousSL3Tiling.isTameContinuousSL3Tiling {F : ℝ × ℝ → ℝ}
    (hF : IsContinuousSL3Tiling F) : IsTameContinuousSL3Tiling F := by
  refine ⟨hF, fun p ↦ ?_⟩
  let M := wronskianMatrix 3 F p
  let q := sl3TilingCoeffQ F p
  let r := sl3TilingCoeffR F p
  have hcol : M = M.updateCol 3 ((-q) • M.col 1 + (-r) • M.col 0) := by
    ext j i
    by_cases hi : i = 3
    · subst hi
      simp only [Matrix.updateCol_self, Pi.add_apply, Pi.smul_apply, Matrix.col_apply,
        smul_eq_mul, M, wronskianMatrix_apply, Fin.val_zero, Fin.val_one]
      change iterPartial 3 j F p = -q * iterPartial 1 j F p + -r * iterPartial 0 j F p
      linarith [iterPartial_three_add_sl3TilingCoeff_eq_zero hF j p]
    · simp [Matrix.updateCol_ne hi]
  have hdet_eq : M.det = (M.updateCol 3 ((-q) • M.col 1 + (-r) • M.col 0)).det :=
    congrArg Matrix.det hcol
  rw [Matrix.det_updateCol_add, Matrix.det_updateCol_smul, Matrix.det_updateCol_smul] at hdet_eq
  have h31 : (M.updateCol 3 (M.col 1)).det = 0 :=
    Matrix.det_zero_of_column_eq (by decide : (3 : Fin 4) ≠ 1) fun j ↦ by simp
  have h30 : (M.updateCol 3 (M.col 0)).det = 0 :=
    Matrix.det_zero_of_column_eq (by decide : (3 : Fin 4) ≠ 0) fun j ↦ by simp
  rw [wronskianDet_def]
  change M.det = 0
  rw [h31, h30] at hdet_eq
  linarith

/-- `cosineTwoFrieze` ($1 - \cos(x - y)$) is a continuous $\mathrm{SL}_3$-tiling. -/
theorem isContinuousSL3Tiling_cosineTwoFrieze : IsContinuousSL3Tiling cosineTwoFrieze :=
  isPositiveClosedContinuousTwoFrieze_cosineTwoFrieze.isContinuousSL3Tiling.1
/-- `cosineTwoFrieze` ($1 - \cos(x - y)$) is a tame continuous $\mathrm{SL}_3$-tiling. -/
theorem isTameContinuousSL3Tiling_cosineTwoFrieze : IsTameContinuousSL3Tiling cosineTwoFrieze :=
  isContinuousSL3Tiling_cosineTwoFrieze.isTameContinuousSL3Tiling

end Papers.arxiv_2603_19872
