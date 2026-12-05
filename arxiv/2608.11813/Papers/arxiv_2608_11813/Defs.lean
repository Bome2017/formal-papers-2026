module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sung-Soo Byun, Yong-Woo Lee, Eui Yoo,
   "Confinement transitions in half-space constrained Riesz gases", arXiv:2608.11813 (v1),
   https://arxiv.org/abs/2608.11813. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Integral.SphereSlice
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Shared Definitions for Half-Space Constrained Riesz Gases

This module defines the mathematical objects of the paper
*Confinement transitions in half-space constrained Riesz gases* (`arXiv:2608.11813v1`):
the Riesz interaction kernel `g_s`, quadratic and half-space external potentials `V` and `V_a`,
the weighted Riesz energy functional `I_V[μ]`, equilibrium measures, explicit unconstrained and
wall-confined candidate measures, the incomplete beta function `B_z(p, q)`, the auxiliary function
`f`, and the wall potential function `F(\hat x, t)`.

## Main declarations

- `Papers.«arxiv-2608.11813».quadConst`: normalization constant `C_{d,s}` for quadratic potentials.
- `Papers.«arxiv-2608.11813».rieszAlpha`: exponent `α = (s - d + 3) / 2`.
- `Papers.«arxiv-2608.11813».unconstrainedRadius`: support radius `R` of the unconstrained
  equilibrium measure for `V(x) = C |x|^2`.
- `Papers.«arxiv-2608.11813».wallRadius`: support radius `R` of the wall equilibrium measure.
- `Papers.«arxiv-2608.11813».incompleteBeta`: incomplete beta integral `B_z(p, q)`.
- `Papers.«arxiv-2608.11813».auxFunc`, `Papers.«arxiv-2608.11813».auxFuncDeriv`: the auxiliary
  function `f` and its derivative expression.
- `Papers.«arxiv-2608.11813».rieszKernel`, `Papers.«arxiv-2608.11813».rieszKernelReal`: the Riesz
  interaction kernel `g_s` in `EReal` and its real-valued part.
- `Papers.«arxiv-2608.11813».erealIntegral`: canonical Lebesgue integral of an `EReal`-valued
  function via positive and negative parts.
- `Papers.«arxiv-2608.11813».quadPotential`, `Papers.«arxiv-2608.11813».halfSpacePotential`:
  quadratic and half-space-constrained external potentials `V` and `V_a`.
- `Papers.«arxiv-2608.11813».rieszEnergy`, `Papers.«arxiv-2608.11813».rieszPotential`,
  `Papers.«arxiv-2608.11813».IsRieszEquilibriumMeasure`: energy functional, potential, and
  equilibrium measure predicate.
- `Papers.«arxiv-2608.11813».unconstrainedMeasure`, `Papers.«arxiv-2608.11813».wallMeasure`,
  `Papers.«arxiv-2608.11813».confinedMeasure`: explicit unconstrained and wall-confined measures.
- `Papers.«arxiv-2608.11813».wallHyperplane`, `Papers.«arxiv-2608.11813».wallMass`,
  `Papers.«arxiv-2608.11813».wallPotentialF`: hyperplane, boundary mass, and off-wall potential `F`.

## Source correspondence

- `main.tex` (`arXiv:2608.11813v1`):
  Equations `def of interaction g`, `def of energy functional`,
  `def of quad potential no constraint`, `def of eq msr unconstraint`,
  `def of radius R unconstraint`, `def of Va constrained potential`, `def of incomplete beta`,
  `def of alpha`, `def of R`, `def of fully singular msr`, `def:f(x)`, `eq:f'(x)`,
  `eq: mu-hat-a confined ansatz`, `eq: ansatz measure nu`, and `eq: def F(x,t)`.
-/

public section

namespace Papers.arxiv_2608_11813

open MeasureTheory Set Filter
open scoped ENNReal

/-! ### Scalar constants and special-function helpers -/

/-- Normalization constant `C_{d,s} = Γ((d - s)/2) Γ(s/2 + 2) / Γ(d/2 + 1)` so that the
unconstrained equilibrium measure for `V(x) = C_{d,s} |x|^2` is supported on the unit ball. -/
noncomputable def quadConst (d : ℕ) (s : ℝ) : ℝ :=
  Real.Gamma (((d : ℝ) - s) / 2) * Real.Gamma (s / 2 + 2) / Real.Gamma ((d : ℝ) / 2 + 1)

/-- Definitional unfolding of `quadConst`. -/
theorem quadConst_def (d : ℕ) (s : ℝ) :
    quadConst d s =
      Real.Gamma (((d : ℝ) - s) / 2) * Real.Gamma (s / 2 + 2) / Real.Gamma ((d : ℝ) / 2 + 1) := by
  rfl

/-- Positivity of `quadConst d s` for `s ∈ (-2, d)`. -/
theorem quadConst_pos {d : ℕ} {s : ℝ} (hs_low : -2 < s) (hs_high : s < d) :
    0 < quadConst d s := by
  rw [quadConst_def]
  have h1 : 0 < Real.Gamma (((d : ℝ) - s) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Real.Gamma (s / 2 + 2) := Real.Gamma_pos_of_pos (by linarith)
  have h3 : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- Positivity of `quadConst d s` in the main interaction range `d ≥ 1`, `s ∈ (d - 3, d)`. -/
theorem quadConst_pos_of_range {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs_low : (d : ℝ) - 3 < s) (hs_high : s < d) : 0 < quadConst d s := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  exact quadConst_pos (by linarith) hs_high

/-- Value of `quadConst 0 s`. -/
@[simp]
theorem quadConst_zero (s : ℝ) :
    quadConst 0 s = Real.Gamma (-s / 2) * Real.Gamma (s / 2 + 2) := by
  simp [quadConst_def, Real.Gamma_one]

/-- Value of `quadConst d (d - 2)` in the Coulomb case: `C_{d, d-2} = 1`. -/
@[simp]
theorem quadConst_coulomb (d : ℕ) : quadConst d ((d : ℝ) - 2) = 1 := by
  rw [quadConst_def]
  have h1 : ((d : ℝ) - ((d : ℝ) - 2)) / 2 = 1 := by ring
  have h2 : ((d : ℝ) - 2) / 2 + 2 = (d : ℝ) / 2 + 1 := by ring
  rw [h1, h2, Real.Gamma_one, one_mul]
  exact div_self (Real.Gamma_pos_of_pos (by positivity)).ne'

/-- Auxiliary exponent `α = (s - d + 3) / 2`. -/
noncomputable def rieszAlpha (d : ℕ) (s : ℝ) : ℝ :=
  (s - (d : ℝ) + 3) / 2

/-- Definitional unfolding of `rieszAlpha`. -/
theorem rieszAlpha_def (d : ℕ) (s : ℝ) :
    rieszAlpha d s = (s - (d : ℝ) + 3) / 2 := by
  rfl

/-- `rieszAlpha d (d - 2) = 1 / 2`. -/
@[simp]
theorem rieszAlpha_coulomb (d : ℕ) : rieszAlpha d ((d : ℝ) - 2) = 1 / 2 := by
  rw [rieszAlpha_def]; ring

/-- Positivity of `rieszAlpha d s` when `d - 3 < s`. -/
theorem rieszAlpha_pos {d : ℕ} {s : ℝ} (hs : (d : ℝ) - 3 < s) : 0 < rieszAlpha d s := by
  rw [rieszAlpha_def]; linarith

/-- Upper bound `rieszAlpha d s < 1` when `s < d - 1`. -/
theorem rieszAlpha_lt_one {d : ℕ} {s : ℝ} (hs : s < (d : ℝ) - 1) : rieszAlpha d s < 1 := by
  rw [rieszAlpha_def]; linarith

/-- Bound `rieszAlpha d s < 1 / 2` when `s < d - 2`. -/
theorem rieszAlpha_lt_half {d : ℕ} {s : ℝ} (hs : s < (d : ℝ) - 2) : rieszAlpha d s < 1 / 2 := by
  rw [rieszAlpha_def]; linarith

/-- Identity `1 - rieszAlpha d s = (d - s - 1) / 2`. -/
theorem one_sub_rieszAlpha (d : ℕ) (s : ℝ) :
    1 - rieszAlpha d s = ((d : ℝ) - s - 1) / 2 := by
  rw [rieszAlpha_def]; ring

/-- Support radius `R = (C_{d,s} / C)^{1/(s+2)}` of the unconstrained equilibrium measure for
`V(x) = C |x|^2`. -/
noncomputable def unconstrainedRadius (d : ℕ) (s C : ℝ) : ℝ :=
  (quadConst d s / C) ^ (1 / (s + 2))

/-- Definitional unfolding of `unconstrainedRadius`. -/
theorem unconstrainedRadius_def (d : ℕ) (s C : ℝ) :
    unconstrainedRadius d s C = (quadConst d s / C) ^ (1 / (s + 2)) := by
  rfl

/-- Unconstrained radius equals `1` when `C = C_{d,s}` with `C_{d,s} > 0`. -/
theorem unconstrainedRadius_quadConst {d : ℕ} {s : ℝ} (hpos : 0 < quadConst d s) :
    unconstrainedRadius d s (quadConst d s) = 1 := by
  rw [unconstrainedRadius_def, div_self hpos.ne', Real.one_rpow]

/-- Positivity of `unconstrainedRadius d s C` for `C > 0` and `s ∈ (-2, d)`. -/
theorem unconstrainedRadius_pos {d : ℕ} {s C : ℝ} (hs_low : -2 < s) (hs_high : s < d)
    (hC : 0 < C) : 0 < unconstrainedRadius d s C := by
  rw [unconstrainedRadius_def]
  exact Real.rpow_pos_of_pos (div_pos (quadConst_pos hs_low hs_high) hC) _

/-- Scaling relation `R^{s + 2} * C = C_{d,s}` for the unconstrained radius. -/
theorem unconstrainedRadius_rpow_mul {d : ℕ} {s C : ℝ} (hs_low : -2 < s) (hs_high : s < d)
    (hC : 0 < C) : unconstrainedRadius d s C ^ (s + 2) * C = quadConst d s := by
  rw [unconstrainedRadius_def, ← Real.rpow_mul (div_pos (quadConst_pos hs_low hs_high) hC).le]
  have hs2 : s + 2 ≠ 0 := by linarith
  rw [one_div_mul_cancel hs2, Real.rpow_one, div_mul_cancel₀ _ hC.ne']

/-- Support radius `R = (C_{d-1,s} / C_{d,s})^{1/(s+2)}` of the fully confined wall measure. -/
noncomputable def wallRadius (d : ℕ) (s : ℝ) : ℝ :=
  (quadConst (d - 1) s / quadConst d s) ^ (1 / (s + 2))

/-- Definitional unfolding of `wallRadius`. -/
theorem wallRadius_def (d : ℕ) (s : ℝ) :
    wallRadius d s = (quadConst (d - 1) s / quadConst d s) ^ (1 / (s + 2)) := by
  rfl

/-- Positivity of `wallRadius d s` for `d ≥ 1` and `s ∈ (d - 3, d - 1)`. -/
theorem wallRadius_pos {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs_low : (d : ℝ) - 3 < s) (hs_high : s < (d : ℝ) - 1) : 0 < wallRadius d s := by
  rw [wallRadius_def]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hm : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd, Nat.cast_one]
  have hnum : 0 < quadConst (d - 1) s := quadConst_pos (by linarith) (by linarith)
  have hden : 0 < quadConst d s := quadConst_pos (by linarith) (by linarith)
  exact Real.rpow_pos_of_pos (div_pos hnum hden) _

/-- Gamma-ratio expression for `wallRadius d s` (Eq. `def of R`). -/
theorem wallRadius_eq_gamma_ratio {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs_low : -2 < s) :
    wallRadius d s =
      (Real.Gamma (((d : ℝ) - s - 1) / 2) * Real.Gamma ((d : ℝ) / 2 + 1) /
        (Real.Gamma (((d : ℝ) - s) / 2) * Real.Gamma (((d : ℝ) + 1) / 2))) ^ (1 / (s + 2)) := by
  rw [wallRadius_def, quadConst_def, quadConst_def]
  have hm : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd, Nat.cast_one]
  have hgs : Real.Gamma (s / 2 + 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  congr 1
  rw [hm]
  have ha : ((d : ℝ) - 1 - s) / 2 = ((d : ℝ) - s - 1) / 2 := by ring
  have hb : ((d : ℝ) - 1) / 2 + 1 = ((d : ℝ) + 1) / 2 := by ring
  rw [ha, hb]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  calc
    Real.Gamma (((d : ℝ) - s - 1) / 2) * Real.Gamma (s / 2 + 2) *
        (Real.Gamma (((d : ℝ) + 1) / 2))⁻¹ *
        ((Real.Gamma (((d : ℝ) - s) / 2))⁻¹ * (Real.Gamma (s / 2 + 2))⁻¹ *
          Real.Gamma ((d : ℝ) / 2 + 1))
      = Real.Gamma (((d : ℝ) - s - 1) / 2) * Real.Gamma ((d : ℝ) / 2 + 1) *
        ((Real.Gamma (((d : ℝ) - s) / 2))⁻¹ * (Real.Gamma (((d : ℝ) + 1) / 2))⁻¹) *
        (Real.Gamma (s / 2 + 2) * (Real.Gamma (s / 2 + 2))⁻¹) := by ring
    _ = Real.Gamma (((d : ℝ) - s - 1) / 2) * Real.Gamma ((d : ℝ) / 2 + 1) *
        ((Real.Gamma (((d : ℝ) - s) / 2))⁻¹ * (Real.Gamma (((d : ℝ) + 1) / 2))⁻¹) := by
        rw [mul_inv_cancel₀ hgs, mul_one]

/-- Power identity `wallRadius d s ^ (s + 2) = quadConst (d - 1) s / quadConst d s`. -/
theorem wallRadius_rpow_add_two {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs_low : (d : ℝ) - 3 < s) (hs_high : s < (d : ℝ) - 1) :
    wallRadius d s ^ (s + 2) = quadConst (d - 1) s / quadConst d s := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hm : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd, Nat.cast_one]
  have hpos : 0 < quadConst (d - 1) s / quadConst d s :=
    div_pos (quadConst_pos (by linarith) (by linarith)) (quadConst_pos (by linarith) (by linarith))
  have hs2 : s + 2 ≠ 0 := by linarith
  rw [wallRadius_def, ← Real.rpow_mul hpos.le, one_div_mul_cancel hs2, Real.rpow_one]

/-- Incomplete beta function `B_z(p, q) = ∫_0^z u^{p-1} (1 - u)^{q-1} du` for `p > 0` and
`z ∈ [0, 1)`. Unlike regularized incomplete beta, this converges for all real `q` when `z < 1`. -/
noncomputable def incompleteBeta (p q z : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..z, u ^ (p - 1) * (1 - u) ^ (q - 1)

/-- Definitional unfolding of `incompleteBeta`. -/
theorem incompleteBeta_def (p q z : ℝ) :
    incompleteBeta p q z = ∫ u in (0 : ℝ)..z, u ^ (p - 1) * (1 - u) ^ (q - 1) := by
  rfl

/-- `incompleteBeta p q 0 = 0`. -/
@[simp]
theorem incompleteBeta_zero (p q : ℝ) : incompleteBeta p q 0 = 0 := by
  simp [incompleteBeta_def]

/-- The auxiliary function `f(x)` from Eq. `def:f(x)`, extended by its right limit at `x = 0` in
the strongly long-ranged regime `s ∈ (d - 3, d - 2]` (`f(0) = 0` for `s < d - 2` and `f(0) = 2`
for `s = d - 2`). -/
noncomputable def auxFunc (d : ℕ) (s x : ℝ) : ℝ :=
  if x = 0 then
    if s = (d : ℝ) - 2 then 2 else 0
  else
    x ^ (1 - 2 * rieszAlpha d s) * (1 + x ^ 2) ^ (-(((d : ℝ) - 3) / 2)) +
      (s / 2 * x + rieszAlpha d s / x) *
        incompleteBeta (((d : ℝ) - s - 1) / 2) (s / 2) (x ^ 2 / (1 + x ^ 2)) -
      quadConst (d - 1) s * x

/-- Definitional unfolding of `auxFunc` for `x ≠ 0`. -/
theorem auxFunc_of_ne_zero (d : ℕ) (s : ℝ) {x : ℝ} (hx : x ≠ 0) :
    auxFunc d s x =
      x ^ (1 - 2 * rieszAlpha d s) * (1 + x ^ 2) ^ (-(((d : ℝ) - 3) / 2)) +
        (s / 2 * x + rieszAlpha d s / x) *
          incompleteBeta (((d : ℝ) - s - 1) / 2) (s / 2) (x ^ 2 / (1 + x ^ 2)) -
        quadConst (d - 1) s * x := by
  simp [auxFunc, hx]

/-- Value of `auxFunc` at `x = 0` when `s = d - 2`. -/
@[simp]
theorem auxFunc_zero_coulomb (d : ℕ) : auxFunc d ((d : ℝ) - 2) 0 = 2 := by
  simp [auxFunc]

/-- Value of `auxFunc` at `x = 0` when `s ≠ d - 2`. -/
theorem auxFunc_zero_of_ne (d : ℕ) {s : ℝ} (hs : s ≠ (d : ℝ) - 2) : auxFunc d s 0 = 0 := by
  simp [auxFunc, hs]

/-- Explicit expression for the derivative `f'(x)` on `(0, ∞)` from Eq. `eq:f'(x)`. -/
noncomputable def auxFuncDeriv (d : ℕ) (s x : ℝ) : ℝ :=
  x ^ (-2 * rieszAlpha d s) * (1 + x ^ 2) ^ (-(((d : ℝ) - 3) / 2)) +
    (s / 2 - rieszAlpha d s / x ^ 2) *
      incompleteBeta (((d : ℝ) - s - 1) / 2) (s / 2) (x ^ 2 / (1 + x ^ 2)) -
    quadConst (d - 1) s

/-- Definitional unfolding of `auxFuncDeriv`. -/
theorem auxFuncDeriv_def (d : ℕ) (s x : ℝ) :
    auxFuncDeriv d s x =
      x ^ (-2 * rieszAlpha d s) * (1 + x ^ 2) ^ (-(((d : ℝ) - 3) / 2)) +
        (s / 2 - rieszAlpha d s / x ^ 2) *
          incompleteBeta (((d : ℝ) - s - 1) / 2) (s / 2) (x ^ 2 / (1 + x ^ 2)) -
        quadConst (d - 1) s := by
  rfl

/-- Algebraic identity `f(x) - x * f'(x) = (2α / x) B_{x^2/(1+x^2)}((d - s - 1)/2, s/2)` for
`x > 0`. -/
theorem auxFunc_sub_mul_auxFuncDeriv (d : ℕ) (s : ℝ) {x : ℝ} (hx : 0 < x) :
    auxFunc d s x - x * auxFuncDeriv d s x =
      (2 * rieszAlpha d s / x) *
        incompleteBeta (((d : ℝ) - s - 1) / 2) (s / 2) (x ^ 2 / (1 + x ^ 2)) := by
  rw [auxFunc_of_ne_zero d s hx.ne', auxFuncDeriv_def]
  have hpow : x * x ^ (-2 * rieszAlpha d s) = x ^ (1 - 2 * rieszAlpha d s) := by
    calc
      x * x ^ (-2 * rieszAlpha d s) = x ^ (1 : ℝ) * x ^ (-2 * rieszAlpha d s) := by
        rw [Real.rpow_one]
      _ = x ^ (1 + (-2 * rieszAlpha d s)) := (Real.rpow_add hx _ _).symm
      _ = x ^ (1 - 2 * rieszAlpha d s) := by ring_nf
  have hmul : x * (x ^ (-2 * rieszAlpha d s) * (1 + x ^ 2) ^ (-(((d : ℝ) - 3) / 2))) =
      x ^ (1 - 2 * rieszAlpha d s) * (1 + x ^ 2) ^ (-(((d : ℝ) - 3) / 2)) := by
    rw [← mul_assoc, hpow]
  have hxne : x ≠ 0 := hx.ne'
  set B := incompleteBeta (((d : ℝ) - s - 1) / 2) (s / 2) (x ^ 2 / (1 + x ^ 2))
  set T := x ^ (1 - 2 * rieszAlpha d s) * (1 + x ^ 2) ^ (-(((d : ℝ) - 3) / 2))
  have : x * (x ^ (-2 * rieszAlpha d s) * (1 + x ^ 2) ^ (-(((d : ℝ) - 3) / 2)) +
      (s / 2 - rieszAlpha d s / x ^ 2) * B - quadConst (d - 1) s) =
      T + x * (s / 2 - rieszAlpha d s / x ^ 2) * B - x * quadConst (d - 1) s := by
    rw [mul_sub, mul_add, hmul, mul_assoc]
  rw [this]
  field_simp [hxne]
  ring

/-! ### Riesz interaction kernel, potentials, and energy functional -/

/-- The `EReal`-valued Riesz interaction kernel `g_s(x)` from Eq. `def of interaction g`:
`g_s(x) = s⁻¹ |x|^{-s}` for `s ≠ 0` (taking `+∞` at `x = 0` when `s > 0`, and `0` at `x = 0`
when `s < 0`), and `g_0(x) = -log |x|` (taking `+∞` at `x = 0`). -/
noncomputable def rieszKernel {d : ℕ} (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EReal :=
  if s = 0 then
    if x = 0 then ⊤ else ((-Real.log ‖x‖ : ℝ) : EReal)
  else if 0 < s then
    if x = 0 then ⊤ else (((1 / s) * ‖x‖ ^ (-s) : ℝ) : EReal)
  else
    (((1 / s) * ‖x‖ ^ (-s) : ℝ) : EReal)

/-- Real-valued part of the Riesz interaction kernel `g_s(x)` (matching `rieszKernel` away from
`x = 0` and everywhere when `s < 0`). -/
noncomputable def rieszKernelReal {d : ℕ} (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if s = 0 then -Real.log ‖x‖ else (1 / s) * ‖x‖ ^ (-s)

/-- Definitional unfolding of `rieszKernelReal`. -/
theorem rieszKernelReal_def {d : ℕ} (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rieszKernelReal s x = if s = 0 then -Real.log ‖x‖ else (1 / s) * ‖x‖ ^ (-s) := by
  rfl

/-- `rieszKernelReal` for `s ≠ 0`. -/
theorem rieszKernelReal_of_ne_zero {d : ℕ} {s : ℝ} (hs : s ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    rieszKernelReal s x = (1 / s) * ‖x‖ ^ (-s) := by
  simp [rieszKernelReal_def, hs]

/-- `rieszKernelReal` for `s = 0`. -/
@[simp]
theorem rieszKernelReal_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    rieszKernelReal 0 x = -Real.log ‖x‖ := by
  simp [rieszKernelReal_def]

/-- `rieszKernel` agrees with `rieszKernelReal` away from `0`. -/
theorem rieszKernel_of_ne_zero {d : ℕ} (s : ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    rieszKernel s x = ((rieszKernelReal s x : ℝ) : EReal) := by
  unfold rieszKernel rieszKernelReal
  split_ifs <;> rfl

/-- `rieszKernel` agrees with `rieszKernelReal` everywhere when `s < 0`. -/
theorem rieszKernel_of_neg {d : ℕ} {s : ℝ} (hs : s < 0) (x : EuclideanSpace ℝ (Fin d)) :
    rieszKernel s x = ((rieszKernelReal s x : ℝ) : EReal) := by
  have hs0 : s ≠ 0 := hs.ne
  have hspos : ¬ (0 < s) := not_lt.mpr hs.le
  simp [rieszKernel, rieszKernelReal, hs0, hspos]

/-- `rieszKernel` equals `⊤` at `0` when `0 ≤ s`. -/
theorem rieszKernel_zero_of_nonneg {d : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    rieszKernel (d := d) s 0 = ⊤ := by
  unfold rieszKernel
  rcases eq_or_lt_of_le hs with rfl | hpos
  · simp
  · simp [hpos.ne', hpos]

/-- Symmetry `g_s(-x) = g_s(x)`. -/
@[simp]
theorem rieszKernel_neg {d : ℕ} (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rieszKernel s (-x) = rieszKernel s x := by
  unfold rieszKernel
  simp [neg_eq_zero, norm_neg]

/-- Symmetry `rieszKernelReal s (-x) = rieszKernelReal s x`. -/
@[simp]
theorem rieszKernelReal_neg {d : ℕ} (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rieszKernelReal s (-x) = rieszKernelReal s x := by
  simp [rieszKernelReal_def, norm_neg]

/-- `rieszKernel s x` is never `⊥`. -/
theorem rieszKernel_ne_bot {d : ℕ} (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rieszKernel s x ≠ ⊥ := by
  unfold rieszKernel
  split_ifs
  · exact top_ne_bot
  · exact EReal.coe_ne_bot _
  · exact top_ne_bot
  · exact EReal.coe_ne_bot _
  · exact EReal.coe_ne_bot _

/-- Canonical Lebesgue integral of an `EReal`-valued function via positive and negative parts:
`∫ₑ f dμ = (∫⁻ f⁺ dμ : EReal) - (∫⁻ f⁻ dμ : EReal)`. -/
noncomputable def erealIntegral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → EReal) : EReal :=
  ((∫⁻ x, (f x).toENNReal ∂μ : ℝ≥0∞) : EReal) - ((∫⁻ x, (-f x).toENNReal ∂μ : ℝ≥0∞) : EReal)

/-- Definitional unfolding of `erealIntegral`. -/
theorem erealIntegral_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → EReal) :
    erealIntegral μ f =
      ((∫⁻ x, (f x).toENNReal ∂μ : ℝ≥0∞) : EReal) -
        ((∫⁻ x, (-f x).toENNReal ∂μ : ℝ≥0∞) : EReal) := by
  rfl

/-- Quadratic external potential `V(x) = C |x|^2` in `EReal`. -/
noncomputable def quadPotential {d : ℕ} (C : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EReal :=
  ((C * ‖x‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `quadPotential`. -/
theorem quadPotential_def {d : ℕ} (C : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    quadPotential C x = ((C * ‖x‖ ^ 2 : ℝ) : EReal) := by
  rfl

/-- Half-space constrained external potential `V_a` from Eq. `def of Va constrained potential` on
`ℝ^{m+1}`: equals `C_{m+1, s} |x|^2` when `x_{m+1} ≥ a` and `+∞` otherwise. -/
noncomputable def halfSpacePotential (m : ℕ) (s a : ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) : EReal :=
  if a ≤ x (Fin.last m) then ((quadConst (m + 1) s * ‖x‖ ^ 2 : ℝ) : EReal) else ⊤

/-- Definitional unfolding of `halfSpacePotential`. -/
theorem halfSpacePotential_def (m : ℕ) (s a : ℝ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    halfSpacePotential m s a x =
      if a ≤ x (Fin.last m) then ((quadConst (m + 1) s * ‖x‖ ^ 2 : ℝ) : EReal) else ⊤ := by
  rfl

/-- `halfSpacePotential` on the allowed half-space `{x_{m+1} ≥ a}`. -/
theorem halfSpacePotential_of_ge {m : ℕ} {s a : ℝ} {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : a ≤ x (Fin.last m)) :
    halfSpacePotential m s a x = ((quadConst (m + 1) s * ‖x‖ ^ 2 : ℝ) : EReal) := by
  simp [halfSpacePotential_def, hx]

/-- `halfSpacePotential` in the forbidden region `{x_{m+1} < a}`. -/
theorem halfSpacePotential_of_lt {m : ℕ} {s a : ℝ} {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : x (Fin.last m) < a) : halfSpacePotential m s a x = ⊤ := by
  simp [halfSpacePotential_def, not_le.mpr hx]

/-- Weighted Riesz energy functional `I_V[μ]` from Eq. `def of energy functional`, written via the
symmetrized kernel `g_s(x - y) + (V(x) + V(y)) / 2` so that it is lower-bounded and well-defined
for all `s > -2` without `∞ - ∞` indeterminacy. -/
noncomputable def rieszEnergy {d : ℕ} (s : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → EReal)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : EReal :=
  erealIntegral (μ.prod μ)
    (fun p ↦ rieszKernel s (p.1 - p.2) + ((1 / 2 : ℝ) : EReal) * (V p.1 + V p.2))

/-- Definitional unfolding of `rieszEnergy`. -/
theorem rieszEnergy_def {d : ℕ} (s : ℝ) (V : EuclideanSpace ℝ (Fin d) → EReal)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    rieszEnergy s V μ =
      erealIntegral (μ.prod μ)
        (fun p ↦ rieszKernel s (p.1 - p.2) + ((1 / 2 : ℝ) : EReal) * (V p.1 + V p.2)) := by
  rfl

/-- The Riesz potential `U_s^μ(y) = ∫ g_s(x - y) dμ(x)` in `EReal`. -/
noncomputable def rieszPotential {d : ℕ} (s : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) : EReal :=
  erealIntegral μ (fun x ↦ rieszKernel s (x - y))

/-- Definitional unfolding of `rieszPotential`. -/
theorem rieszPotential_def {d : ℕ} (s : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) :
    rieszPotential s μ y = erealIntegral μ (fun x ↦ rieszKernel s (x - y)) := by
  rfl

/-- Predicate stating that `μ` is an equilibrium measure for the Riesz energy `I_V`:
`μ` is a probability measure with finite energy minimizing `rieszEnergy s V` over all probability
measures on `EuclideanSpace ℝ (Fin d)`. -/
def IsRieszEquilibriumMeasure {d : ℕ} (s : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → EReal)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsProbabilityMeasure μ ∧
    rieszEnergy s V μ ≠ ⊤ ∧
    ∀ ν : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure ν →
      rieszEnergy s V μ ≤ rieszEnergy s V ν

/-- Definitional characterization of `IsRieszEquilibriumMeasure`. -/
theorem isRieszEquilibriumMeasure_iff {d : ℕ} (s : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → EReal) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    IsRieszEquilibriumMeasure s V μ ↔
      IsProbabilityMeasure μ ∧
        rieszEnergy s V μ ≠ ⊤ ∧
        ∀ ν : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure ν →
          rieszEnergy s V μ ≤ rieszEnergy s V ν := by
  rfl

/-! ### Explicit unconstrained and wall-confined candidate measures -/

/-- Density of the unconstrained equilibrium measure from Eq. `def of eq msr unconstraint`. -/
noncomputable def unconstrainedDensity (d : ℕ) (s C : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let R := unconstrainedRadius d s C
  if ‖x‖ ≤ R then
    (Real.Gamma (s / 2 + 2) /
      (Real.Gamma (2 - ((d : ℝ) - s) / 2) * (Real.sqrt Real.pi * R) ^ d)) *
      (1 - ‖x‖ ^ 2 / R ^ 2) ^ (1 - ((d : ℝ) - s) / 2)
  else 0

/-- Definitional unfolding of `unconstrainedDensity`. -/
theorem unconstrainedDensity_def (d : ℕ) (s C : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    unconstrainedDensity d s C x =
      if ‖x‖ ≤ unconstrainedRadius d s C then
        (Real.Gamma (s / 2 + 2) /
          (Real.Gamma (2 - ((d : ℝ) - s) / 2) *
            (Real.sqrt Real.pi * unconstrainedRadius d s C) ^ d)) *
          (1 - ‖x‖ ^ 2 / unconstrainedRadius d s C ^ 2) ^ (1 - ((d : ℝ) - s) / 2)
      else 0 := by
  rfl

/-- Nonnegativity of `unconstrainedDensity` for `s ∈ (d - 3, d)` and `C > 0`. -/
theorem unconstrainedDensity_nonneg {d : ℕ} (hd : 1 ≤ d) {s C : ℝ}
    (hs_low : (d : ℝ) - 3 < s) (hs_high : s < d) (hC : 0 < C)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ unconstrainedDensity d s C x := by
  rw [unconstrainedDensity_def]
  split_ifs with hx
  · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hR : 0 < unconstrainedRadius d s C := unconstrainedRadius_pos (by linarith) hs_high hC
    have hg1 : 0 < Real.Gamma (s / 2 + 2) := Real.Gamma_pos_of_pos (by linarith)
    have hg2 : 0 < Real.Gamma (2 - ((d : ℝ) - s) / 2) := Real.Gamma_pos_of_pos (by linarith)
    have hbase : 0 ≤ 1 - ‖x‖ ^ 2 / unconstrainedRadius d s C ^ 2 := by
      have hsq : ‖x‖ ^ 2 ≤ unconstrainedRadius d s C ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg x]) hx
      have : ‖x‖ ^ 2 / unconstrainedRadius d s C ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hR)).mpr hsq
      linarith
    have hpow : 0 ≤ (1 - ‖x‖ ^ 2 / unconstrainedRadius d s C ^ 2) ^ (1 - ((d : ℝ) - s) / 2) :=
      Real.rpow_nonneg hbase _
    positivity
  · exact le_rfl

/-- Explicit unconstrained equilibrium measure `μ_V` from Eq. `def of eq msr unconstraint`. -/
noncomputable def unconstrainedMeasure (d : ℕ) (s C : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (unconstrainedDensity d s C x))

/-- Definitional unfolding of `unconstrainedMeasure`. -/
theorem unconstrainedMeasure_def (d : ℕ) (s C : ℝ) :
    unconstrainedMeasure d s C =
      volume.withDensity (fun x ↦ ENNReal.ofReal (unconstrainedDensity d s C x)) := by
  rfl

/-- Hard-wall hyperplane `{x ∈ ℝ^{m+1} | x_{m+1} = a}`. -/
def wallHyperplane (m : ℕ) (a : ℝ) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  {x | x (Fin.last m) = a}

/-- Membership characterization for `wallHyperplane`. -/
@[simp]
theorem mem_wallHyperplane_iff (m : ℕ) (a : ℝ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    x ∈ wallHyperplane m a ↔ x (Fin.last m) = a := by
  rfl

/-- `wallHyperplane m a` is closed. -/
theorem isClosed_wallHyperplane (m : ℕ) (a : ℝ) : IsClosed (wallHyperplane m a) :=
  isClosed_eq ((EuclideanSpace.proj (Fin.last m)).continuous) continuous_const

/-- `wallHyperplane m a` is measurable. -/
theorem measurableSet_wallHyperplane (m : ℕ) (a : ℝ) : MeasurableSet (wallHyperplane m a) :=
  (isClosed_wallHyperplane m a).measurableSet

/-- Total mass `|ν_a| = μ({x_{m+1} = a})` of a measure `μ` carried by the hard wall. -/
noncomputable def wallMass (m : ℕ) (a : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin (m + 1)))) : ℝ :=
  μ.real (wallHyperplane m a)

/-- Definitional unfolding of `wallMass`. -/
theorem wallMass_def (m : ℕ) (a : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin (m + 1)))) :
    wallMass m a μ = μ.real (wallHyperplane m a) := by
  rfl

/-- Density of the `(d - 1)`-dimensional wall component `ν_a` from Eq. `def of fully singular msr`
on `ℝ^m` (where `d = m + 1`). When `m = 0` (`d = 1`), this simplifies identically to `1`, matching
the unit Dirac mass on `ℝ^0`. -/
noncomputable def wallDensity (m : ℕ) (s : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  let R := wallRadius (m + 1) s
  if ‖x‖ ≤ R then
    (Real.Gamma (2 + s / 2) /
      (Real.Gamma ((5 + s - ((m + 1 : ℕ) : ℝ)) / 2) * (Real.sqrt Real.pi * R) ^ m)) *
      (1 - ‖x‖ ^ 2 / R ^ 2) ^ rieszAlpha (m + 1) s
  else 0

/-- Definitional unfolding of `wallDensity`. -/
theorem wallDensity_def (m : ℕ) (s : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    wallDensity m s x =
      if ‖x‖ ≤ wallRadius (m + 1) s then
        (Real.Gamma (2 + s / 2) /
          (Real.Gamma ((5 + s - ((m + 1 : ℕ) : ℝ)) / 2) *
            (Real.sqrt Real.pi * wallRadius (m + 1) s) ^ m)) *
          (1 - ‖x‖ ^ 2 / wallRadius (m + 1) s ^ 2) ^ rieszAlpha (m + 1) s
      else 0 := by
  rfl

/-- When `m = 0` (`d = 1`), `wallDensity 0 s x = 1` for `s ∈ (-2, 0)`. -/
theorem wallDensity_zero_dim {s : ℝ} (hs_low : -2 < s) (hs_high : s < 0)
    (x : EuclideanSpace ℝ (Fin 0)) : wallDensity 0 s x = 1 := by
  rw [wallDensity_def]
  have hx0 : ‖x‖ = 0 := by simp [Subsingleton.elim x 0]
  have hR : 0 < wallRadius 1 s := wallRadius_pos (le_refl 1) (by push_cast; linarith)
    (by push_cast; linarith)
  have hle : ‖x‖ ≤ wallRadius (0 + 1) s := by simpa [hx0] using hR.le
  simp only [hle, ↓reduceIte]
  have harg : (5 + s - ((1 : ℕ) : ℝ)) / 2 = 2 + s / 2 := by push_cast; ring
  have hg : Real.Gamma (2 + s / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [show (0 + 1 : ℕ) = 1 from rfl, harg, pow_zero, mul_one, div_self hg, one_mul, hx0,
    zero_pow two_ne_zero, zero_div, sub_zero, Real.one_rpow]

/-- `wallDensity m s` coincides with `unconstrainedDensity m s (quadConst (m + 1) s)` for
all `m` and `s`. -/
theorem wallDensity_eq_unconstrainedDensity {m : ℕ} {s : ℝ}
    (x : EuclideanSpace ℝ (Fin m)) :
    wallDensity m s x = unconstrainedDensity m s (quadConst (m + 1) s) x := by
  rw [wallDensity_def, unconstrainedDensity_def]
  have hR : wallRadius (m + 1) s = unconstrainedRadius m s (quadConst (m + 1) s) := by
    rw [wallRadius_def, unconstrainedRadius_def, Nat.add_sub_cancel]
  rw [hR]
  have h1 : 2 + s / 2 = s / 2 + 2 := by ring
  have h2 : (5 + s - ((m + 1 : ℕ) : ℝ)) / 2 = 2 - ((m : ℝ) - s) / 2 := by push_cast; ring
  have h3 : rieszAlpha (m + 1) s = 1 - ((m : ℝ) - s) / 2 := by
    rw [rieszAlpha_def]; push_cast; ring
  rw [h1, h2, h3]

/-- The `(d - 1)`-dimensional wall measure `ν_a` on `ℝ^m` (`d = m + 1`) from
Eq. `def of fully singular msr`. -/
noncomputable def wallMeasure (m : ℕ) (s : ℝ) : Measure (EuclideanSpace ℝ (Fin m)) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (wallDensity m s x))

/-- Definitional unfolding of `wallMeasure`. -/
theorem wallMeasure_def (m : ℕ) (s : ℝ) :
    wallMeasure m s = volume.withDensity (fun x ↦ ENNReal.ofReal (wallDensity m s x)) := by
  rfl

/-- `wallMeasure m s` equals `unconstrainedMeasure m s (quadConst (m + 1) s)`. -/
theorem wallMeasure_eq_unconstrainedMeasure (m : ℕ) (s : ℝ) :
    wallMeasure m s = unconstrainedMeasure m s (quadConst (m + 1) s) := by
  rw [wallMeasure_def, unconstrainedMeasure_def]
  congr 1; funext x; rw [wallDensity_eq_unconstrainedDensity]

/-- Canonical embedding `ℝ^m × ℝ → ℝ^{m+1}` adjoining the last coordinate via
`(euclideanSpaceSuccEquiv m).symm`. -/
noncomputable def appendCoord (m : ℕ) (xhat : EuclideanSpace ℝ (Fin m)) (z : ℝ) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  (euclideanSpaceSuccEquiv m).symm (WithLp.toLp 2 (xhat, z))

/-- Definitional unfolding of `appendCoord`. -/
theorem appendCoord_def (m : ℕ) (xhat : EuclideanSpace ℝ (Fin m)) (z : ℝ) :
    appendCoord m xhat z = (euclideanSpaceSuccEquiv m).symm (WithLp.toLp 2 (xhat, z)) := by
  rfl

/-- Last coordinate of `appendCoord m xhat z` is `z`. -/
@[simp]
theorem appendCoord_last (m : ℕ) (xhat : EuclideanSpace ℝ (Fin m)) (z : ℝ) :
    appendCoord m xhat z (Fin.last m) = z := by
  rw [appendCoord_def, euclideanSpaceSuccEquiv_symm_apply_last]; rfl

/-- First `m` coordinates of `appendCoord m xhat z`. -/
@[simp]
theorem appendCoord_castSucc (m : ℕ) (xhat : EuclideanSpace ℝ (Fin m)) (z : ℝ) (i : Fin m) :
    appendCoord m xhat z i.castSucc = xhat i := by
  rw [appendCoord_def, euclideanSpaceSuccEquiv_symm_apply_castSucc]; rfl

/-- Squared Euclidean norm of `appendCoord m xhat z`. -/
@[simp]
theorem norm_sq_appendCoord (m : ℕ) (xhat : EuclideanSpace ℝ (Fin m)) (z : ℝ) :
    ‖appendCoord m xhat z‖ ^ 2 = ‖xhat‖ ^ 2 + z ^ 2 := by
  rw [appendCoord_def, LinearIsometryEquiv.norm_map, WithLp.prod_norm_sq_eq_of_L2]
  simp

/-- Difference of two `appendCoord` vectors. -/
theorem appendCoord_sub (m : ℕ) (x₁ x₂ : EuclideanSpace ℝ (Fin m)) (z₁ z₂ : ℝ) :
    appendCoord m x₁ z₁ - appendCoord m x₂ z₂ = appendCoord m (x₁ - x₂) (z₁ - z₂) := by
  rw [appendCoord_def, appendCoord_def, appendCoord_def, ← map_sub]
  rfl

/-- Continuity of `appendCoord m` in the product variable. -/
theorem continuous_appendCoord (m : ℕ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦ appendCoord m p.1 p.2) :=
  (euclideanSpaceSuccEquiv m).symm.continuous.comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m)) ℝ).symm.continuous

/-- Measurability of `appendCoord m` in the product variable. -/
theorem measurable_appendCoord (m : ℕ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦ appendCoord m p.1 p.2) :=
  (continuous_appendCoord m).measurable

/-- The candidate fully confined measure `ν_a ⊗ δ_a` on `ℝ^{m+1}` from
Eq. `eq: mu-hat-a confined ansatz`. For `m = 0` (`d = 1`), this equals the Dirac mass at `a`. -/
noncomputable def confinedMeasure (m : ℕ) (s a : ℝ) :
    Measure (EuclideanSpace ℝ (Fin (m + 1))) :=
  ((wallMeasure m s).prod (Measure.dirac a)).map (fun p ↦ appendCoord m p.1 p.2)

/-- Definitional unfolding of `confinedMeasure`. -/
theorem confinedMeasure_def (m : ℕ) (s a : ℝ) :
    confinedMeasure m s a =
      ((wallMeasure m s).prod (Measure.dirac a)).map (fun p ↦ appendCoord m p.1 p.2) := by
  rfl

/-- The off-wall potential function `F(\hat x, t)` from Eq. `eq: def F(x,t)` on `ℝ^m × [0, ∞)`.
For `m = 0` (`d = 1`), the integral over `wallMeasure 0 s` reduces to `2 g_s(t)`, matching the
piecewise formula in Eq. `eq: def F(x,t)`. -/
noncomputable def wallPotentialF (m : ℕ) (s a : ℝ)
    (xhat : EuclideanSpace ℝ (Fin m)) (t : ℝ) : ℝ :=
  2 * ∫ y : EuclideanSpace ℝ (Fin m),
      rieszKernelReal s (appendCoord m (xhat - y) t) ∂(wallMeasure m s) +
    quadConst (m + 1) s * (‖xhat‖ ^ 2 + (a + t) ^ 2)

/-- Definitional unfolding of `wallPotentialF`. -/
theorem wallPotentialF_def (m : ℕ) (s a : ℝ) (xhat : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    wallPotentialF m s a xhat t =
      2 * ∫ y : EuclideanSpace ℝ (Fin m),
          rieszKernelReal s (appendCoord m (xhat - y) t) ∂(wallMeasure m s) +
        quadConst (m + 1) s * (‖xhat‖ ^ 2 + (a + t) ^ 2) := by
  rfl

/-- Explicit `d = 1` (`m = 0`) formula for `wallPotentialF` when `s ∈ (-2, 0)` and `t ≥ 0`. -/
theorem wallPotentialF_zero_dim {s a : ℝ} (hs_low : -2 < s) (hs_high : s < 0)
    (xhat : EuclideanSpace ℝ (Fin 0)) {t : ℝ} (ht : 0 ≤ t) :
    wallPotentialF 0 s a xhat t = (2 / s) * t ^ (-s) + quadConst 1 s * (a + t) ^ 2 := by
  rw [wallPotentialF_def, wallMeasure_def]
  have hdens : (fun x : EuclideanSpace ℝ (Fin 0) ↦ ENNReal.ofReal (wallDensity 0 s x)) = 1 := by
    funext x; simp [wallDensity_zero_dim hs_low hs_high x]
  rw [hdens, withDensity_one]
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 0))) = Measure.dirac 0 := by
    have h1 : (volume : Measure (EuclideanSpace ℝ (Fin 0))) Set.univ = 1 := by
      have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 0)
      have hpre := hmp.measure_preimage_equiv (Set.univ : Set (Fin 0 → ℝ))
      rw [Set.preimage_univ] at hpre
      have hpi : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
        change Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1
        simp
      exact hpre.trans hpi
    ext s _
    by_cases h0 : (0 : EuclideanSpace ℝ (Fin 0)) ∈ s
    · have hs : s = Set.univ := Set.eq_univ_iff_forall.mpr fun y ↦ by
        rwa [Subsingleton.elim y 0]
      rw [hs, h1, Measure.dirac_apply_of_mem (Set.mem_univ _)]
    · have hs : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦
        h0 (by rwa [← Subsingleton.elim y 0])
      rw [hs, measure_empty, measure_empty]
  rw [hvol, integral_dirac, rieszKernelReal_of_ne_zero hs_high.ne]
  have hnorm : ‖appendCoord 0 (xhat - 0) t‖ = t := by
    have h0 : ‖xhat - 0‖ = 0 := by simp [Subsingleton.elim (xhat - 0) 0]
    have hsq : ‖appendCoord 0 (xhat - 0) t‖ ^ 2 = t ^ 2 := by
      rw [norm_sq_appendCoord, h0]; ring
    nlinarith [norm_nonneg (appendCoord 0 (xhat - 0) t)]
  have hx0 : ‖xhat‖ = 0 := by simp [Subsingleton.elim xhat 0]
  rw [hnorm, hx0, zero_pow two_ne_zero, zero_add]
  ring

end Papers.arxiv_2608_11813
