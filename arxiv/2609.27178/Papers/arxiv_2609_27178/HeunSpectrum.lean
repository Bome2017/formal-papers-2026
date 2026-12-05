module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mulyanto, Afif Jalu Pradipta, Ardian Nata
   Atmaja, Bobby Eka Gunara, "Heun Spectrum, Threshold Hierarchy, and One-Loop Quantum Mass of
   the Christ--Lee Kink", arXiv:2609.27178 (v1), https://arxiv.org/abs/2609.27178v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Wronskian
public import PaperLib.Analysis.SpecialFunctions.Heun
public import Papers.arxiv_2609_27178.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# General-Heun Reduction and Parity Continuum Fluctuation Modes

Exact reduction of the one-kink fluctuation eigenvalue equation of the `(1+1)`-dimensional
Christ–Lee scalar field theory to Heun's general Fuchsian differential equation via
`z = -sinh²(m x / 2)`, direct verification of the even and odd Frobenius factorizations, and
global construction of smooth definite-parity continuum modes on `ℝ` under standard Lean axioms.

## Main declarations

* Schrödinger form & pull-back: `fluctOp_eq_vacFreq_sq_iff`, `dimlessFluctOp_eq_one_add_sq_iff`,
  `heunZOp`, `schrodinger_comp_heunCoord_eq_heunZOp`, `heunPotentialR_num_at_singularity`,
  `heunPotentialR_double_pole_coeff`, `heunIndicial_eq_zero_iff`.
* Frobenius prefactors & canonical Heun verification: `evenHeunFactor`, `oddHeunFactor`,
  `rpow_div_heunDenom_eq_evenHeunFactor`, `deriv_evenHeunFactor_div`,
  `deriv_deriv_evenHeunFactor_div`, `evenHeunQ`, `evenHeunAlpha`, `evenHeunBeta`, `oddHeunQ`,
  `oddHeunAlpha`, `oddHeunBeta`, `eta_evenHeun`, `eta_oddHeun`, `validNegRay_even`,
  `validNegRay_odd`, `heunZOp_evenHeunFactor_div`, `heunZOp_oddHeunFactor_div`.
* Continuum parity modes & Cauchy basis: `evenContinuumMode`, `oddContinuumMode`,
  `ofReal_evenContinuumMode`, `ofReal_oddContinuumMode`, `contDiff_evenContinuumMode`,
  `contDiff_oddContinuumMode`, `evenContinuumMode_neg`, `evenContinuumMode_zero`,
  `deriv_evenContinuumMode_zero`, `oddContinuumMode_neg`, `oddContinuumMode_zero`,
  `deriv_oddContinuumMode_zero`, `evenContinuumMode_neg_k`, `oddContinuumMode_neg_k`,
  `deriv_deriv_evenContinuumMode_add`, `fluctOp_evenContinuumMode`,
  `deriv_deriv_oddContinuumMode_add`, `fluctOp_oddContinuumMode`,
  `scalarWronskian_evenContinuumMode_oddContinuumMode`, `eq_linear_comb_continuumModes`.

## Source correspondence

- `main.tex` (`arXiv:2609.27178v1`): Section 3.1–3.2
  (`\label{subsec:heun-reduction}`–`\label{eq:odd-origin}`) and Appendix A
  (`\label{app:verification}`–`\label{eq:appendix-odd-parameters}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_27178

open Filter Set
open scoped ContDiff Topology

/-! ### 1. Schrödinger Form of the Fluctuation Eigenvalue Equation -/

/-- Equivalence between `𝓚̂_ε g(x) = ω_k² g(x)` and `g''(x) + (k² + U_ε(x)) g(x) = 0`. -/
theorem fluctOp_eq_vacFreq_sq_iff {lam v : ℝ} (hlam : 0 ≤ lam) (hv : v ≠ 0) (eps k : ℝ)
    (g : ℝ → ℝ) (x : ℝ) : fluctOp lam v eps g x = vacFreq (vacuumMass lam v) k ^ 2 * g x ↔
      deriv (deriv g) x + (k ^ 2 + dimLocalizedWell lam v eps x) * g x = 0 := by
  rw [fluctOp_apply, iteratedDeriv_two_shiftedPotential_shiftedKink hlam hv, vacFreq_sq]
  constructor <;> intro h <;> linarith

/-- Dimensionless equivalence `𝓚_ε ψ(X) = (1 + ν²) ψ(X)` iff `ψ''(X) + (ν² + u_ε(X)) ψ(X) = 0`. -/
theorem dimlessFluctOp_eq_one_add_sq_iff (eps ν : ℝ) (ψ : ℝ → ℝ) (X : ℝ) :
    dimlessFluctOp eps ψ X = (1 + ν ^ 2) * ψ X ↔
      deriv (deriv ψ) X + (ν ^ 2 + localizedWell eps X) * ψ X = 0 := by
  rw [dimlessFluctOp_apply, hessianPotential_def]; constructor <;> intro h <;> linarith

/-- Even parity `U_ε(-x) = U_ε(x)` of the dimensional localized fluctuation well. -/
theorem dimLocalizedWell_neg (lam v eps x : ℝ) :
    dimLocalizedWell lam v eps (-x) = dimLocalizedWell lam v eps x := by
  rw [dimLocalizedWell_def, dimLocalizedWell_def, mul_neg, localizedWell_neg]

/-- Smoothness (`C^∞`) of the dimensional localized fluctuation well `x ↦ U_ε(x)`. -/
theorem contDiff_dimLocalizedWell (lam v eps : ℝ) : ContDiff ℝ ∞ (dimLocalizedWell lam v eps) := by
  have h : dimLocalizedWell lam v eps =
      fun x ↦ vacuumMass lam v ^ 2 * localizedWell eps (vacuumMass lam v * x) := by
    ext x; exact dimLocalizedWell_def lam v eps x
  rw [h]; exact contDiff_const.mul
    (((contDiff_localizedWell eps).of_le le_top).comp (contDiff_const.mul contDiff_id))

/-! ### 2. Coordinate Reduction to `z = -sinh²(m x / 2)` and Indicial Analysis -/

/-- Smoothness (`C^∞`) of `x ↦ heunCoord m x = -sinh²(m x / 2)`. -/
theorem contDiff_heunCoord (m : ℝ) : ContDiff ℝ ∞ (heunCoord m) := by
  have h : heunCoord m = fun x ↦ -Real.sinh (m * x / 2) ^ 2 := by ext x; exact heunCoord_def m x
  rw [h]; fun_prop

/-- Strict negativity `heunCoord m x < 0` when `m ≠ 0` and `x ≠ 0`. -/
theorem heunCoord_lt_zero {m x : ℝ} (hm : m ≠ 0) (hx : x ≠ 0) : heunCoord m x < 0 := by
  rw [heunCoord_def, Left.neg_neg_iff]
  exact sq_pos_of_ne_zero (Real.sinh_eq_zero.not.mpr (div_ne_zero (mul_ne_zero hm hx) two_ne_zero))

/-- For `0 ≤ m` and `0 ≤ x`, `√(-z(x)) = sinh(m x / 2)`. -/
theorem sqrt_neg_heunCoord_of_nonneg {m x : ℝ} (hm : 0 ≤ m) (hx : 0 ≤ x) :
    Real.sqrt (-heunCoord m x) = Real.sinh (m * x / 2) := by
  rw [heunCoord_def, neg_neg,
    Real.sqrt_sq (Real.sinh_nonneg_iff.mpr (div_nonneg (mul_nonneg hm hx) zero_le_two))]

private theorem hasDerivAt_heunCoord (m x : ℝ) :
    HasDerivAt (heunCoord m) (-m * Real.sinh (m * x / 2) * Real.cosh (m * x / 2)) x := by
  have h : heunCoord m = fun y ↦ -Real.sinh (m * y / 2) ^ 2 := by ext y; exact heunCoord_def m y
  have hlin : HasDerivAt (fun y : ℝ ↦ m * y / 2) (m / 2) x := by
    simpa [mul_one] using ((hasDerivAt_id x).const_mul m).div_const 2
  have hs : HasDerivAt (fun y ↦ Real.sinh (m * y / 2)) (Real.cosh (m * x / 2) * (m / 2)) x := by
    change HasDerivAt (Real.sinh ∘ fun y : ℝ ↦ m * y / 2) _ x
    exact (Real.hasDerivAt_sinh (m * x / 2)).comp x hlin
  rw [h]; convert (hs.pow 2).neg using 1; norm_num; ring

private theorem deriv_heunCoord_sq (m x : ℝ) :
    deriv (heunCoord m) x ^ 2 = m ^ 2 * heunCoord m x * (heunCoord m x - 1) := by
  rw [(hasDerivAt_heunCoord m x).deriv, heunCoord_def]
  linear_combination m ^ 2 * Real.sinh (m * x / 2) ^ 2 * Real.cosh_sq_sub_sinh_sq (m * x / 2)

private theorem deriv_deriv_heunCoord (m x : ℝ) :
    deriv (deriv (heunCoord m)) x = m ^ 2 * (2 * heunCoord m x - 1) / 2 := by
  have hd1 : deriv (heunCoord m) =
      fun y ↦ -m * (Real.sinh (m * y / 2) * Real.cosh (m * y / 2)) := by
    ext y; rw [(hasDerivAt_heunCoord m y).deriv, mul_assoc]
  have hlin : HasDerivAt (fun y : ℝ ↦ m * y / 2) (m / 2) x := by
    simpa [mul_one] using ((hasDerivAt_id x).const_mul m).div_const 2
  have hs : HasDerivAt (fun y ↦ Real.sinh (m * y / 2)) (Real.cosh (m * x / 2) * (m / 2)) x := by
    change HasDerivAt (Real.sinh ∘ fun y : ℝ ↦ m * y / 2) _ x
    exact (Real.hasDerivAt_sinh (m * x / 2)).comp x hlin
  have hc : HasDerivAt (fun y ↦ Real.cosh (m * y / 2)) (Real.sinh (m * x / 2) * (m / 2)) x := by
    change HasDerivAt (Real.cosh ∘ fun y : ℝ ↦ m * y / 2) _ x
    exact (Real.hasDerivAt_cosh (m * x / 2)).comp x hlin
  have hd2 : HasDerivAt (fun y ↦ -m * (Real.sinh (m * y / 2) * Real.cosh (m * y / 2)))
      (-m * (Real.cosh (m * x / 2) * (m / 2) * Real.cosh (m * x / 2) +
        Real.sinh (m * x / 2) * (Real.sinh (m * x / 2) * (m / 2)))) x := by
    convert (hs.mul hc).const_mul (-m) using 1
  rw [hd1, hd2.deriv, heunCoord_def]
  linear_combination -(m ^ 2 / 2) * Real.cosh_sq_sub_sinh_sq (m * x / 2)

@[simp] theorem heunDenom_zero (eps m : ℝ) : heunDenom eps m 0 = 1 + eps ^ 2 := by
  simp [heunDenom_def]

/-- Even parity `D_ε(-x) = D_ε(x)` of `heunDenom`. -/
theorem heunDenom_neg (eps m x : ℝ) : heunDenom eps m (-x) = heunDenom eps m x := by
  rw [heunDenom_def, heunDenom_def, mul_neg, neg_div, Real.cosh_neg]

/-- Smoothness (`C^∞`) of `x ↦ D_ε(x)`. -/
theorem contDiff_heunDenom (eps m : ℝ) : ContDiff ℝ ∞ (heunDenom eps m) := by
  have h : heunDenom eps m = fun x ↦ 1 + eps ^ 2 * Real.cosh (m * x / 2) ^ 2 := by
    ext x; exact heunDenom_def eps m x
  rw [h]; fun_prop

/-- Fluctuation differential operator `𝓛[G](z)` in the coordinate `z = -sinh²(m x / 2)`. -/
noncomputable def heunZOp (eps m : ℝ) (ν : ℂ) (G : ℝ → ℂ) (z : ℝ) : ℂ :=
  (m : ℂ) ^ 2 * ((z : ℂ) * ((z : ℂ) - 1) * deriv (deriv G) z +
    (2 * (z : ℂ) - 1) / 2 * deriv G z + (ν ^ 2 + heunPotentialR eps z) * G z)
theorem heunZOp_def (eps m : ℝ) (ν : ℂ) (G : ℝ → ℂ) (z : ℝ) : heunZOp eps m ν G z =
    (m : ℂ) ^ 2 * ((z : ℂ) * ((z : ℂ) - 1) * deriv (deriv G) z +
      (2 * (z : ℂ) - 1) / 2 * deriv G z + (ν ^ 2 + heunPotentialR eps z) * G z) := by rfl
@[simp] theorem heunZOp_apply (eps m : ℝ) (ν : ℂ) (G : ℝ → ℂ) (z : ℝ) : heunZOp eps m ν G z =
    (m : ℂ) ^ 2 * ((z : ℂ) * ((z : ℂ) - 1) * deriv (deriv G) z +
      (2 * (z : ℂ) - 1) / 2 * deriv G z + (ν ^ 2 + heunPotentialR eps z) * G z) := by rfl

/-- Exact chain-rule pull-back of `heunZOp` along `z(x) = heunCoord m x = -sinh²(m x / 2)`. -/
theorem schrodinger_comp_heunCoord_eq_heunZOp (eps m : ℝ) (ν : ℂ) {G : ℝ → ℂ} {x : ℝ}
    (hG : ContDiffAt ℝ 2 G (heunCoord m x)) :
    deriv (deriv (fun y ↦ G (heunCoord m y))) x +
      (((m : ℂ) * ν) ^ 2 + (m : ℂ) ^ 2 * localizedWell eps (m * x)) * G (heunCoord m x) =
        heunZOp eps m ν G (heunCoord m x) := by
  have hG_ev := (hG.eventually (by simp)).mono fun _ hw ↦ hw.differentiableAt (by norm_num)
  have hG' := (hG.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hz_diff := (contDiff_heunCoord m).differentiable (by simp)
  have hd1_ev : deriv (fun y ↦ G (heunCoord m y)) =ᶠ[𝓝 x]
      fun y ↦ Complex.ofReal (deriv (heunCoord m) y) * deriv G (heunCoord m y) := by
    filter_upwards [(contDiff_heunCoord m).continuous.continuousAt.eventually hG_ev] with y hy
    have hcomp := hy.hasDerivAt.scomp y (hz_diff y).hasDerivAt
    rw [Complex.real_smul] at hcomp; exact hcomp.deriv
  have hd_z' : HasDerivAt (fun y ↦ Complex.ofReal (deriv (heunCoord m) y))
      (Complex.ofReal (deriv (deriv (heunCoord m)) x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
      (((contDiff_heunCoord m).of_le (by simp)).differentiable_deriv_two x).hasDerivAt
  have hd_G' : HasDerivAt (fun y ↦ deriv G (heunCoord m y))
      (Complex.ofReal (deriv (heunCoord m) x) * deriv (deriv G) (heunCoord m x)) x := by
    have hcomp : HasDerivAt (fun y ↦ deriv G (heunCoord m y)) _ x :=
      hG'.hasDerivAt.scomp x (hz_diff x).hasDerivAt
    rwa [Complex.real_smul] at hcomp
  have hsq : Complex.ofReal (deriv (heunCoord m) x) ^ 2 =
      (m : ℂ) ^ 2 * (heunCoord m x : ℂ) * ((heunCoord m x : ℂ) - 1) := by
    exact_mod_cast deriv_heunCoord_sq m x
  have hz'' : Complex.ofReal (deriv (deriv (heunCoord m)) x) =
      (m : ℂ) ^ 2 * (2 * (heunCoord m x : ℂ) - 1) / 2 := by
    exact_mod_cast deriv_deriv_heunCoord m x
  rw [(hd1_ev.hasDerivAt_iff.mpr (hd_z'.mul hd_G')).deriv, localizedWell_eq_heunPotentialR,
    heunZOp_apply, hz'']
  linear_combination deriv (deriv G) (heunCoord m x) * hsq

private theorem heunPotentialR_eq_singularity {eps : ℝ} (heps : eps ≠ 0) (z : ℝ) :
    heunPotentialR eps z = 3 * (heunSingularity eps * (heunSingularity eps + 1) -
      2 * (3 * heunSingularity eps - 2) * z) / (4 * (z - heunSingularity eps) ^ 2) := by
  rw [heunPotentialR_def, heunSingularity_def, show 1 + eps ^ 2 - eps ^ 2 * z =
    -(eps ^ 2 * (z - (1 + eps ^ 2) / eps ^ 2)) by field_simp [heps]; ring]
  by_cases hza : z - (1 + eps ^ 2) / eps ^ 2 = 0
  · simp [hza]
  · field_simp [heps, hza]; ring

/-- Numerator evaluation at the fourth singular point `z = a = (1 + ε²) / ε²` (`eps ≠ 0`). -/
theorem heunPotentialR_num_at_singularity {eps : ℝ} (heps : eps ≠ 0) :
    (1 + eps ^ 2) * (1 + 2 * eps ^ 2) -
      2 * eps ^ 2 * (eps ^ 2 + 3) * heunSingularity eps = -5 * (1 + eps ^ 2) := by
  rw [heunSingularity_def]; field_simp [heps]; ring

/-- Double-pole coefficient `-15 / 4` of `R(z) / (z (z - 1))` at `z = a` (`eps ≠ 0`). -/
theorem heunPotentialR_double_pole_coeff {eps : ℝ} (heps : eps ≠ 0) :
    (3 / 4 * ((1 + eps ^ 2) * (1 + 2 * eps ^ 2) -
      2 * eps ^ 2 * (eps ^ 2 + 3) * heunSingularity eps) / eps ^ 4) /
        (heunSingularity eps * (heunSingularity eps - 1)) = -15 / 4 := by
  rw [heunPotentialR_num_at_singularity heps, heunSingularity_def]
  have hpos : (1 + eps ^ 2 : ℝ) ≠ 0 := by positivity
  rw [show (1 + eps ^ 2) / eps ^ 2 - 1 = 1 / eps ^ 2 by field_simp [heps]; ring]
  field_simp [heps, hpos]; ring

/-- Local Frobenius indicial equation `ρ (ρ - 1) - 15 / 4 = 0` at `z = a`. -/
theorem heunIndicial_eq_zero_iff (ρ : ℝ) :
    ρ * (ρ - 1) - 15 / 4 = 0 ↔ ρ = -3 / 2 ∨ ρ = 5 / 2 := by
  rw [show ρ * (ρ - 1) - 15 / 4 = (ρ - -3 / 2) * (ρ - 5 / 2) by ring,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-! ### 3. Frobenius Prefactors and Direct Canonical Heun Verification -/

/-- Even-sector Frobenius prefactor `P(z) = (a / (a - z))^{3/2}`. -/
noncomputable def evenHeunFactor (a z : ℝ) : ℝ := (a / (a - z)) ^ ((3 : ℝ) / 2)
theorem evenHeunFactor_def (a z : ℝ) : evenHeunFactor a z = (a / (a - z)) ^ ((3 : ℝ) / 2) := by rfl
@[simp] theorem evenHeunFactor_apply (a z : ℝ) :
    evenHeunFactor a z = (a / (a - z)) ^ ((3 : ℝ) / 2) := by rfl

/-- Spatial pull-back `((1 + ε²) / D_ε(x))^{3/2} = evenHeunFactor a (z(x))` (`eps ≠ 0`). -/
theorem rpow_div_heunDenom_eq_evenHeunFactor {eps : ℝ} (heps : eps ≠ 0) (m x : ℝ) :
    ((1 + eps ^ 2) / heunDenom eps m x) ^ ((3 : ℝ) / 2) =
      evenHeunFactor (heunSingularity eps) (heunCoord m x) := by
  rw [evenHeunFactor_apply, heunDenom_eq heps, heunSingularity_def]; congr 1; field_simp [heps]

private theorem evenHeunFactor_pos {a z : ℝ} (ha : 0 < a) (hz : z < a) : 0 < evenHeunFactor a z :=
  Real.rpow_pos_of_pos (div_pos ha (sub_pos.mpr hz)) _

private theorem contDiffAt_evenHeunFactor {a z : ℝ} (ha : 0 < a) (hz : z < a) :
    ContDiffAt ℝ ∞ (evenHeunFactor a) z :=
  (contDiffAt_const.div (contDiffAt_const.sub contDiffAt_id)
    (sub_pos.mpr hz).ne').rpow_const_of_ne (div_pos ha (sub_pos.mpr hz)).ne'

private theorem hasDerivAt_evenHeunFactor {a z : ℝ} (ha : 0 < a) (hz : z < a) :
    HasDerivAt (evenHeunFactor a) (evenHeunFactor a z * (-3 / (2 * (z - a)))) z := by
  have haz : 0 < a - z := sub_pos.mpr hz; have hquot : 0 < a / (a - z) := div_pos ha haz
  have hsub : HasDerivAt (fun w : ℝ ↦ a - w) (-1) z := by simpa using (hasDerivAt_id z).const_sub a
  have hdiv : HasDerivAt (fun w : ℝ ↦ a / (a - w)) (a / (a - z) ^ 2) z := by
    convert (hasDerivAt_const z a).div hsub haz.ne' using 1; ring
  have hfun : evenHeunFactor a = fun w ↦ (a / (a - w)) ^ ((3 : ℝ) / 2) := by ext w; rfl
  rw [hfun]; convert hdiv.rpow_const (p := (3 : ℝ) / 2) (Or.inl hquot.ne') using 1
  have hrp : (a / (a - z)) ^ ((3 : ℝ) / 2) =
      (a / (a - z)) ^ ((3 : ℝ) / 2 - 1) * (a / (a - z)) := by
    conv_lhs => rw [show ((3 : ℝ) / 2) = ((3 : ℝ) / 2 - 1) + 1 by ring]
    exact Real.rpow_add_one hquot.ne' _
  rw [← hfun, evenHeunFactor_apply, hrp]; have hza : z - a ≠ 0 := sub_ne_zero.mpr hz.ne
  field_simp [haz.ne', hza]; ring

/-- Logarithmic derivative `P'(z) / P(z) = -3 / (2 (z - a))` (`0 < a`, `z < a`). -/
theorem deriv_evenHeunFactor_div {a z : ℝ} (ha : 0 < a) (hz : z < a) :
    deriv (evenHeunFactor a) z / evenHeunFactor a z = -3 / (2 * (z - a)) := by
  rw [(hasDerivAt_evenHeunFactor ha hz).deriv,
    mul_div_cancel_left₀ _ (evenHeunFactor_pos ha hz).ne']

/-- Second logarithmic derivative `P''(z) / P(z) = 15 / (4 (z - a)²)` (`0 < a`, `z < a`). -/
theorem deriv_deriv_evenHeunFactor_div {a z : ℝ} (ha : 0 < a) (hz : z < a) :
    deriv (deriv (evenHeunFactor a)) z / evenHeunFactor a z = 15 / (4 * (z - a) ^ 2) := by
  have hev : deriv (evenHeunFactor a) =ᶠ[𝓝 z]
      fun w ↦ evenHeunFactor a w * (-3 / (2 * (w - a))) := by
    filter_upwards [isOpen_Iio.mem_nhds hz] with w hw; exact (hasDerivAt_evenHeunFactor ha hw).deriv
  have hza : z - a ≠ 0 := sub_ne_zero.mpr hz.ne
  have hlin : HasDerivAt (fun w : ℝ ↦ 2 * (w - a)) 2 z := by
    simpa [mul_one] using ((hasDerivAt_id z).sub_const a).const_mul 2
  have hrat : HasDerivAt (fun w : ℝ ↦ -3 / (2 * (w - a))) (3 / (2 * (z - a) ^ 2)) z := by
    convert (hasDerivAt_const z (-3 : ℝ)).div hlin (mul_ne_zero two_ne_zero hza) using 1
    field_simp [hza]; ring
  rw [(hev.hasDerivAt_iff.mpr ((hasDerivAt_evenHeunFactor ha hz).mul hrat)).deriv]
  have hPne : evenHeunFactor a z ≠ 0 := (evenHeunFactor_pos ha hz).ne'
  field_simp [hPne, hza]; ring

/-- Even-sector canonical Heun accessory parameter `q_e = a (ν² + 3 / 4)`. -/
noncomputable def evenHeunQ (a : ℝ) (ν : ℂ) : ℂ := a * (ν ^ 2 + 3 / 4)
theorem evenHeunQ_def (a : ℝ) (ν : ℂ) : evenHeunQ a ν = a * (ν ^ 2 + 3 / 4) := by rfl
@[simp] theorem evenHeunQ_apply (a : ℝ) (ν : ℂ) : evenHeunQ a ν = a * (ν ^ 2 + 3 / 4) := by rfl

/-- Even-sector canonical Heun exponent parameter `α_e = -3 / 2 + i ν`. -/
noncomputable def evenHeunAlpha (ν : ℂ) : ℂ := -3 / 2 + Complex.I * ν
theorem evenHeunAlpha_def (ν : ℂ) : evenHeunAlpha ν = -3 / 2 + Complex.I * ν := by rfl
@[simp] theorem evenHeunAlpha_apply (ν : ℂ) : evenHeunAlpha ν = -3 / 2 + Complex.I * ν := by rfl

/-- Even-sector canonical Heun exponent parameter `β_e = -3 / 2 - i ν`. -/
noncomputable def evenHeunBeta (ν : ℂ) : ℂ := -3 / 2 - Complex.I * ν
theorem evenHeunBeta_def (ν : ℂ) : evenHeunBeta ν = -3 / 2 - Complex.I * ν := by rfl
@[simp] theorem evenHeunBeta_apply (ν : ℂ) : evenHeunBeta ν = -3 / 2 - Complex.I * ν := by rfl

/-- Odd-sector canonical Heun accessory parameter `q_o = a (ν² + 1) - 3 / 2`. -/
noncomputable def oddHeunQ (a : ℝ) (ν : ℂ) : ℂ := a * (ν ^ 2 + 1) - 3 / 2
theorem oddHeunQ_def (a : ℝ) (ν : ℂ) : oddHeunQ a ν = a * (ν ^ 2 + 1) - 3 / 2 := by rfl
@[simp] theorem oddHeunQ_apply (a : ℝ) (ν : ℂ) : oddHeunQ a ν = a * (ν ^ 2 + 1) - 3 / 2 := by rfl

/-- Odd-sector canonical Heun exponent parameter `α_o = -1 + i ν`. -/
noncomputable def oddHeunAlpha (ν : ℂ) : ℂ := -1 + Complex.I * ν
theorem oddHeunAlpha_def (ν : ℂ) : oddHeunAlpha ν = -1 + Complex.I * ν := by rfl
@[simp] theorem oddHeunAlpha_apply (ν : ℂ) : oddHeunAlpha ν = -1 + Complex.I * ν := by rfl

/-- Odd-sector canonical Heun exponent parameter `β_o = -1 - i ν`. -/
noncomputable def oddHeunBeta (ν : ℂ) : ℂ := -1 - Complex.I * ν
theorem oddHeunBeta_def (ν : ℂ) : oddHeunBeta ν = -1 - Complex.I * ν := by rfl
@[simp] theorem oddHeunBeta_apply (ν : ℂ) : oddHeunBeta ν = -1 - Complex.I * ν := by rfl

/-- Fuchsian exponent `η = -3` for the even-sector Heun parameters. -/
theorem eta_evenHeun (ν : ℂ) :
    Heun.eta (evenHeunAlpha ν) (evenHeunBeta ν) (1 / 2) (1 / 2) = -3 := by
  simp only [Heun.eta_apply, evenHeunAlpha_apply, evenHeunBeta_apply]; ring

/-- Fuchsian exponent `η = -3` for the odd-sector Heun parameters. -/
theorem eta_oddHeun (ν : ℂ) :
    Heun.eta (oddHeunAlpha ν) (oddHeunBeta ν) (3 / 2) (1 / 2) = -3 := by
  simp only [Heun.eta_apply, oddHeunAlpha_apply, oddHeunBeta_apply]; ring

/-- Negative-ray admissibility `Heun.ValidNegRay a (1 / 2)` for `a = heunSingularity eps`. -/
theorem validNegRay_even {eps : ℝ} (heps : eps ≠ 0) :
    Heun.ValidNegRay (heunSingularity eps) (1 / 2) :=
  Heun.ValidNegRay.of_re_pos (by rw [Complex.ofReal_re]; linarith [one_lt_heunSingularity heps])
    (by norm_num)

/-- Negative-ray admissibility `Heun.ValidNegRay a (3 / 2)` for `a = heunSingularity eps`. -/
theorem validNegRay_odd {eps : ℝ} (heps : eps ≠ 0) :
    Heun.ValidNegRay (heunSingularity eps) (3 / 2) :=
  Heun.ValidNegRay.of_re_pos (by rw [Complex.ofReal_re]; linarith [one_lt_heunSingularity heps])
    (by norm_num)

private theorem deriv_mul_ofReal_twice {F : ℝ → ℝ} {H : ℝ → ℂ} {z : ℝ}
    (hF : ContDiffAt ℝ 2 F z) (hH : ContDiffAt ℝ 2 H z) :
    deriv (fun w ↦ (F w : ℂ) * H w) z =
        Complex.ofReal (deriv F z) * H z + Complex.ofReal (F z) * deriv H z ∧
      deriv (deriv (fun w ↦ (F w : ℂ) * H w)) z =
        Complex.ofReal (deriv (deriv F) z) * H z + 2 * Complex.ofReal (deriv F z) * deriv H z +
          Complex.ofReal (F z) * deriv (deriv H) z := by
  have hF_ev := (hF.eventually (by simp)).mono fun _ hw ↦ hw.differentiableAt (by norm_num)
  have hH_ev := (hH.eventually (by simp)).mono fun _ hw ↦ hw.differentiableAt (by norm_num)
  have hd1_ev : deriv (fun w ↦ (F w : ℂ) * H w) =ᶠ[𝓝 z]
      fun w ↦ Complex.ofReal (deriv F w) * H w + Complex.ofReal (F w) * deriv H w := by
    filter_upwards [hF_ev, hH_ev] with w hwF hwH
    exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt w
      hwF.hasDerivAt).mul hwH.hasDerivAt).deriv
  have hdF := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z
    (hF.differentiableAt (by norm_num)).hasDerivAt
  have hdF' := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z
    ((hF.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hdH := (hH.differentiableAt (by norm_num)).hasDerivAt
  have hdH' := ((hH.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  refine ⟨hd1_ev.self_of_nhds, ?_⟩
  rw [(hd1_ev.hasDerivAt_iff.mpr ((hdF'.mul hdH).add (hdF.mul hdH'))).deriv]
  simp only [Function.comp_apply, Complex.ofRealCLM_apply]; ring

/-- Direct verification that factoring out `evenHeunFactor` transforms `heunZOp` into the
canonical even-sector Heun operator `Heun.heunOp` for `z < 0` (`eps ≠ 0`, `m ≠ 0`). -/
theorem heunZOp_evenHeunFactor_div {eps m : ℝ} (heps : eps ≠ 0) (hm : m ≠ 0) (ν : ℂ)
    {H_e : ℝ → ℂ} {z : ℝ} (hz : z < 0) (hH : ContDiffAt ℝ 2 H_e z) :
    heunZOp eps m ν (fun w ↦ (evenHeunFactor (heunSingularity eps) w : ℂ) * H_e w) z /
      ((m : ℂ) ^ 2 * evenHeunFactor (heunSingularity eps) z * z * (z - 1)) =
        Heun.heunOp (heunSingularity eps) (evenHeunQ (heunSingularity eps) ν)
          (evenHeunAlpha ν) (evenHeunBeta ν) (1 / 2) (1 / 2) H_e z := by
  have ha0 : 0 < heunSingularity eps := lt_trans zero_lt_one (one_lt_heunSingularity heps)
  have hza : z < heunSingularity eps := lt_trans hz ha0
  obtain ⟨hd1, hd2⟩ :=
    deriv_mul_ofReal_twice ((contDiffAt_evenHeunFactor ha0 hza).of_le (by simp)) hH
  have hPne : evenHeunFactor (heunSingularity eps) z ≠ 0 := (evenHeunFactor_pos ha0 hza).ne'
  have hαβ : evenHeunAlpha ν * evenHeunBeta ν = ν ^ 2 + 9 / 4 := by
    rw [evenHeunAlpha_apply, evenHeunBeta_apply]; linear_combination -ν ^ 2 * Complex.I_sq
  rw [heunZOp_apply, hd1, hd2, (div_eq_iff hPne).mp (deriv_evenHeunFactor_div ha0 hza),
    (div_eq_iff hPne).mp (deriv_deriv_evenHeunFactor_div ha0 hza),
    heunPotentialR_eq_singularity heps, Heun.heunOp_apply, eta_evenHeun, hαβ, evenHeunQ_apply]
  have hm_c : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  have hP_c : (evenHeunFactor (heunSingularity eps) z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hPne
  have hz_c : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne
  have hz1_c : (z : ℂ) - 1 ≠ 0 := by exact_mod_cast (sub_neg.mpr (lt_trans hz zero_lt_one)).ne
  have hza_c : (z : ℂ) - heunSingularity eps ≠ 0 := by exact_mod_cast (sub_neg.mpr hza).ne
  push_cast; field_simp [hm_c, hP_c, hz_c, hz1_c, hza_c]; ring

/-- Odd-sector Frobenius prefactor `Q(z) = P(z) √(-z)` on `z < 0`. -/
noncomputable def oddHeunFactor (a z : ℝ) : ℝ := evenHeunFactor a z * Real.sqrt (-z)
theorem oddHeunFactor_def (a z : ℝ) :
    oddHeunFactor a z = evenHeunFactor a z * Real.sqrt (-z) := by rfl
@[simp] theorem oddHeunFactor_apply (a z : ℝ) :
    oddHeunFactor a z = evenHeunFactor a z * Real.sqrt (-z) := by rfl

private theorem oddHeunFactor_pos {a z : ℝ} (ha : 0 < a) (hz : z < 0) : 0 < oddHeunFactor a z :=
  mul_pos (evenHeunFactor_pos ha (lt_trans hz ha)) (Real.sqrt_pos.mpr (neg_pos.mpr hz))

private theorem contDiffAt_oddHeunFactor {a z : ℝ} (ha : 0 < a) (hz : z < 0) :
    ContDiffAt ℝ ∞ (oddHeunFactor a) z :=
  (contDiffAt_evenHeunFactor ha (lt_trans hz ha)).mul
    (contDiffAt_id.neg.sqrt (neg_pos.mpr hz).ne')

private theorem hasDerivAt_oddHeunFactor {a z : ℝ} (ha : 0 < a) (hz : z < 0) :
    HasDerivAt (oddHeunFactor a)
      (oddHeunFactor a z * (-3 / (2 * (z - a)) + 1 / (2 * z))) z := by
  have hza : z < a := lt_trans hz ha; have hneg : 0 < -z := neg_pos.mpr hz
  have hsq : HasDerivAt (fun w : ℝ ↦ Real.sqrt (-w)) (-1 / (2 * Real.sqrt (-z))) z := by
    convert (hasDerivAt_neg z).sqrt hneg.ne' using 1
  have hfun : oddHeunFactor a = fun w ↦ evenHeunFactor a w * Real.sqrt (-w) := by ext w; rfl
  rw [hfun]; convert (hasDerivAt_evenHeunFactor ha hza).mul hsq using 1
  rw [← hfun, oddHeunFactor_apply]
  have hs_ne : Real.sqrt (-z) ≠ 0 := (Real.sqrt_pos.mpr hneg).ne'
  have hza_ne : z - a ≠ 0 := (sub_neg.mpr hza).ne
  field_simp [hs_ne, hz.ne, hza_ne]; rw [Real.sq_sqrt hneg.le]; ring

private theorem deriv_deriv_oddHeunFactor_eq {a z : ℝ} (ha : 0 < a) (hz : z < 0) :
    deriv (deriv (oddHeunFactor a)) z =
      (15 / (4 * (z - a) ^ 2) - 3 / (2 * z * (z - a)) - 1 / (4 * z ^ 2)) * oddHeunFactor a z := by
  have hev : deriv (oddHeunFactor a) =ᶠ[𝓝 z]
      fun w ↦ oddHeunFactor a w * (-3 / (2 * (w - a)) + 1 / (2 * w)) := by
    filter_upwards [isOpen_Iio.mem_nhds hz] with w hw; exact (hasDerivAt_oddHeunFactor ha hw).deriv
  have hza : z - a ≠ 0 := (sub_neg.mpr (lt_trans hz ha)).ne
  have hlin1 : HasDerivAt (fun w : ℝ ↦ 2 * (w - a)) 2 z := by
    simpa [mul_one] using ((hasDerivAt_id z).sub_const a).const_mul 2
  have hrat1 : HasDerivAt (fun w : ℝ ↦ -3 / (2 * (w - a))) (3 / (2 * (z - a) ^ 2)) z := by
    convert (hasDerivAt_const z (-3 : ℝ)).div hlin1 (mul_ne_zero two_ne_zero hza) using 1
    field_simp [hza]; ring
  have hlin2 : HasDerivAt (fun w : ℝ ↦ 2 * w) 2 z := by
    simpa [mul_one] using (hasDerivAt_id z).const_mul 2
  have hrat2 : HasDerivAt (fun w : ℝ ↦ 1 / (2 * w)) (-1 / (2 * z ^ 2)) z := by
    convert (hasDerivAt_const z (1 : ℝ)).div hlin2 (mul_ne_zero two_ne_zero hz.ne) using 1
    field_simp [hz.ne]; ring
  rw [(hev.hasDerivAt_iff.mpr ((hasDerivAt_oddHeunFactor ha hz).mul (hrat1.add hrat2))).deriv]
  field_simp [hza, hz.ne]; ring

/-- Direct verification that factoring out `oddHeunFactor` transforms `heunZOp` into the canonical
odd-sector Heun operator `Heun.heunOp` for `z < 0` (`eps ≠ 0`, `m ≠ 0`). -/
theorem heunZOp_oddHeunFactor_div {eps m : ℝ} (heps : eps ≠ 0) (hm : m ≠ 0) (ν : ℂ)
    {H_o : ℝ → ℂ} {z : ℝ} (hz : z < 0) (hH : ContDiffAt ℝ 2 H_o z) :
    heunZOp eps m ν (fun w ↦ (oddHeunFactor (heunSingularity eps) w : ℂ) * H_o w) z /
      ((m : ℂ) ^ 2 * oddHeunFactor (heunSingularity eps) z * z * (z - 1)) =
        Heun.heunOp (heunSingularity eps) (oddHeunQ (heunSingularity eps) ν)
          (oddHeunAlpha ν) (oddHeunBeta ν) (3 / 2) (1 / 2) H_o z := by
  have ha0 : 0 < heunSingularity eps := lt_trans zero_lt_one (one_lt_heunSingularity heps)
  have hza : z < heunSingularity eps := lt_trans hz ha0
  obtain ⟨hd1, hd2⟩ :=
    deriv_mul_ofReal_twice ((contDiffAt_oddHeunFactor ha0 hz).of_le (by simp)) hH
  have hQne : oddHeunFactor (heunSingularity eps) z ≠ 0 := (oddHeunFactor_pos ha0 hz).ne'
  have hαβ : oddHeunAlpha ν * oddHeunBeta ν = ν ^ 2 + 1 := by
    rw [oddHeunAlpha_apply, oddHeunBeta_apply]; linear_combination -ν ^ 2 * Complex.I_sq
  rw [heunZOp_apply, hd1, hd2, (hasDerivAt_oddHeunFactor ha0 hz).deriv,
    deriv_deriv_oddHeunFactor_eq ha0 hz, heunPotentialR_eq_singularity heps,
    Heun.heunOp_apply, eta_oddHeun, hαβ, oddHeunQ_apply]
  have hm_c : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  have hQ_c : (oddHeunFactor (heunSingularity eps) z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQne
  have hz_c : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne
  have hz1_c : (z : ℂ) - 1 ≠ 0 := by exact_mod_cast (sub_neg.mpr (lt_trans hz zero_lt_one)).ne
  have hza_c : (z : ℂ) - heunSingularity eps ≠ 0 := by exact_mod_cast (sub_neg.mpr hza).ne
  push_cast; field_simp [hm_c, hQ_c, hz_c, hz1_c, hza_c]; ring

/-! ### 4. Exact Even and Odd Continuum Parity Modes on `ℝ` -/

/-- Exact even-parity continuum fluctuation mode `E_k(x)` (`E_k(0) = 1`, `E_k'(0) = 0`). -/
noncomputable def evenContinuumMode (lam v eps k x : ℝ) : ℝ :=
  ((1 + eps ^ 2) / heunDenom eps (vacuumMass lam v) x) ^ ((3 : ℝ) / 2) *
    (Heun.heunG (heunSingularity eps) (evenHeunQ (heunSingularity eps) (k / vacuumMass lam v : ℝ))
      (evenHeunAlpha (k / vacuumMass lam v : ℝ)) (evenHeunBeta (k / vacuumMass lam v : ℝ))
      (1 / 2) (1 / 2) (heunCoord (vacuumMass lam v) x)).re
theorem evenContinuumMode_def (lam v eps k x : ℝ) : evenContinuumMode lam v eps k x =
    ((1 + eps ^ 2) / heunDenom eps (vacuumMass lam v) x) ^ ((3 : ℝ) / 2) *
      (Heun.heunG (heunSingularity eps)
        (evenHeunQ (heunSingularity eps) (k / vacuumMass lam v : ℝ))
        (evenHeunAlpha (k / vacuumMass lam v : ℝ)) (evenHeunBeta (k / vacuumMass lam v : ℝ))
        (1 / 2) (1 / 2) (heunCoord (vacuumMass lam v) x)).re := by rfl
@[simp] theorem evenContinuumMode_apply (lam v eps k x : ℝ) : evenContinuumMode lam v eps k x =
    ((1 + eps ^ 2) / heunDenom eps (vacuumMass lam v) x) ^ ((3 : ℝ) / 2) *
      (Heun.heunG (heunSingularity eps)
        (evenHeunQ (heunSingularity eps) (k / vacuumMass lam v : ℝ))
        (evenHeunAlpha (k / vacuumMass lam v : ℝ)) (evenHeunBeta (k / vacuumMass lam v : ℝ))
        (1 / 2) (1 / 2) (heunCoord (vacuumMass lam v) x)).re := by rfl

/-- Exact odd-parity continuum fluctuation mode `O_k(x)` (`O_k(0) = 0`, `O_k'(0) = 1`). -/
noncomputable def oddContinuumMode (lam v eps k x : ℝ) : ℝ :=
  2 / vacuumMass lam v * ((1 + eps ^ 2) / heunDenom eps (vacuumMass lam v) x) ^ ((3 : ℝ) / 2) *
    Real.sinh (vacuumMass lam v * x / 2) *
    (Heun.heunG (heunSingularity eps) (oddHeunQ (heunSingularity eps) (k / vacuumMass lam v : ℝ))
      (oddHeunAlpha (k / vacuumMass lam v : ℝ)) (oddHeunBeta (k / vacuumMass lam v : ℝ))
      (3 / 2) (1 / 2) (heunCoord (vacuumMass lam v) x)).re
theorem oddContinuumMode_def (lam v eps k x : ℝ) : oddContinuumMode lam v eps k x =
    2 / vacuumMass lam v * ((1 + eps ^ 2) / heunDenom eps (vacuumMass lam v) x) ^ ((3 : ℝ) / 2) *
      Real.sinh (vacuumMass lam v * x / 2) *
      (Heun.heunG (heunSingularity eps) (oddHeunQ (heunSingularity eps) (k / vacuumMass lam v : ℝ))
        (oddHeunAlpha (k / vacuumMass lam v : ℝ)) (oddHeunBeta (k / vacuumMass lam v : ℝ))
        (3 / 2) (1 / 2) (heunCoord (vacuumMass lam v) x)).re := by rfl
@[simp] theorem oddContinuumMode_apply (lam v eps k x : ℝ) : oddContinuumMode lam v eps k x =
    2 / vacuumMass lam v * ((1 + eps ^ 2) / heunDenom eps (vacuumMass lam v) x) ^ ((3 : ℝ) / 2) *
      Real.sinh (vacuumMass lam v * x / 2) *
      (Heun.heunG (heunSingularity eps) (oddHeunQ (heunSingularity eps) (k / vacuumMass lam v : ℝ))
        (oddHeunAlpha (k / vacuumMass lam v : ℝ)) (oddHeunBeta (k / vacuumMass lam v : ℝ))
        (3 / 2) (1 / 2) (heunCoord (vacuumMass lam v) x)).re := by rfl

/-- Real-valuedness of the even-sector `Heun.heunG` factor along `z ≤ 0` (`eps ≠ 0`, `ν : ℝ`). -/
theorem im_heunG_evenContinuum {eps : ℝ} (heps : eps ≠ 0) (ν : ℝ) {z : ℝ} (hz : z ≤ 0) :
    (Heun.heunG (heunSingularity eps) (evenHeunQ (heunSingularity eps) ν)
      (evenHeunAlpha ν) (evenHeunBeta ν) (1 / 2) (1 / 2) z).im = 0 := by
  refine Heun.im_heunG_eq_zero_of_real (validNegRay_even heps) (Complex.ofReal_im _) ?_
    (by norm_num) (by norm_num) ?_ ?_ hz
  · rw [show evenHeunQ (heunSingularity eps) ν =
        ((heunSingularity eps * (ν ^ 2 + 3 / 4) : ℝ) : ℂ) by rw [evenHeunQ_apply]; push_cast; rfl]
    exact Complex.ofReal_im _
  · rw [show evenHeunAlpha ν + evenHeunBeta ν = (-3 : ℂ) by
      rw [evenHeunAlpha_apply, evenHeunBeta_apply]; ring]; norm_num
  · rw [show evenHeunAlpha ν * evenHeunBeta ν = ((ν ^ 2 + 9 / 4 : ℝ) : ℂ) by
      rw [evenHeunAlpha_apply, evenHeunBeta_apply]; push_cast
      linear_combination -(ν : ℂ) ^ 2 * Complex.I_sq]; exact Complex.ofReal_im _

/-- Real-valuedness of the odd-sector `Heun.heunG` factor along `z ≤ 0` (`eps ≠ 0`, `ν : ℝ`). -/
theorem im_heunG_oddContinuum {eps : ℝ} (heps : eps ≠ 0) (ν : ℝ) {z : ℝ} (hz : z ≤ 0) :
    (Heun.heunG (heunSingularity eps) (oddHeunQ (heunSingularity eps) ν)
      (oddHeunAlpha ν) (oddHeunBeta ν) (3 / 2) (1 / 2) z).im = 0 := by
  refine Heun.im_heunG_eq_zero_of_real (validNegRay_odd heps) (Complex.ofReal_im _) ?_
    (by norm_num) (by norm_num) ?_ ?_ hz
  · rw [show oddHeunQ (heunSingularity eps) ν =
        ((heunSingularity eps * (ν ^ 2 + 1) - 3 / 2 : ℝ) : ℂ) by
      rw [oddHeunQ_apply]; push_cast; rfl]; exact Complex.ofReal_im _
  · rw [show oddHeunAlpha ν + oddHeunBeta ν = (-2 : ℂ) by
      rw [oddHeunAlpha_apply, oddHeunBeta_apply]; ring]; norm_num
  · rw [show oddHeunAlpha ν * oddHeunBeta ν = ((ν ^ 2 + 1 : ℝ) : ℂ) by
      rw [oddHeunAlpha_apply, oddHeunBeta_apply]; push_cast
      linear_combination -(ν : ℂ) ^ 2 * Complex.I_sq]; exact Complex.ofReal_im _

/-- Exact complex coercion of `evenContinuumMode` without `.re` (`eps ≠ 0`). -/
theorem ofReal_evenContinuumMode {eps : ℝ} (heps : eps ≠ 0) (lam v k x : ℝ) :
    (evenContinuumMode lam v eps k x : ℂ) =
      (((1 + eps ^ 2) / heunDenom eps (vacuumMass lam v) x) ^ ((3 : ℝ) / 2) : ℝ) *
        Heun.heunG (heunSingularity eps)
          (evenHeunQ (heunSingularity eps) (k / vacuumMass lam v : ℝ))
          (evenHeunAlpha (k / vacuumMass lam v : ℝ)) (evenHeunBeta (k / vacuumMass lam v : ℝ))
          (1 / 2) (1 / 2) (heunCoord (vacuumMass lam v) x) := by
  rw [evenContinuumMode_apply, Complex.ofReal_mul]; congr 1
  exact Complex.ext rfl (im_heunG_evenContinuum heps _ (heunCoord_nonpos _ _)).symm

/-- Exact complex coercion of `oddContinuumMode` without `.re` (`eps ≠ 0`). -/
theorem ofReal_oddContinuumMode {eps : ℝ} (heps : eps ≠ 0) (lam v k x : ℝ) :
    (oddContinuumMode lam v eps k x : ℂ) =
      (2 / vacuumMass lam v *
        ((1 + eps ^ 2) / heunDenom eps (vacuumMass lam v) x) ^ ((3 : ℝ) / 2) *
        Real.sinh (vacuumMass lam v * x / 2) : ℝ) *
        Heun.heunG (heunSingularity eps)
          (oddHeunQ (heunSingularity eps) (k / vacuumMass lam v : ℝ))
          (oddHeunAlpha (k / vacuumMass lam v : ℝ)) (oddHeunBeta (k / vacuumMass lam v : ℝ))
          (3 / 2) (1 / 2) (heunCoord (vacuumMass lam v) x) := by
  rw [oddContinuumMode_apply, Complex.ofReal_mul]; congr 1
  exact Complex.ext rfl (im_heunG_oddContinuum heps _ (heunCoord_nonpos _ _)).symm

private theorem contDiff_rpow_heunDenom (eps m : ℝ) :
    ContDiff ℝ ∞ (fun x ↦ ((1 + eps ^ 2) / heunDenom eps m x) ^ ((3 : ℝ) / 2)) :=
  (contDiff_const.div (contDiff_heunDenom eps m) fun x ↦ (heunDenom_pos eps m x).ne')
    |>.rpow_const_of_ne fun x ↦ (div_pos (by positivity) (heunDenom_pos eps m x)).ne'

/-- Global `C^∞` smoothness of `evenContinuumMode lam v eps k` on `ℝ` (`eps ≠ 0`). -/
theorem contDiff_evenContinuumMode (lam v : ℝ) {eps : ℝ} (heps : eps ≠ 0) (k : ℝ) :
    ContDiff ℝ ∞ (evenContinuumMode lam v eps k) :=
  (contDiff_rpow_heunDenom eps (vacuumMass lam v)).mul <| Complex.reCLM.contDiff.comp <|
    (Heun.contDiffOn_heunG_Iio (validNegRay_even heps)).comp_contDiff
      (contDiff_heunCoord (vacuumMass lam v)) fun x ↦
        lt_of_le_of_lt (heunCoord_nonpos _ x) (Heun.localRadius_pos _ _ _ _ _ _)

/-- Global `C^∞` smoothness of `oddContinuumMode lam v eps k` on `ℝ` (`eps ≠ 0`). -/
theorem contDiff_oddContinuumMode (lam v : ℝ) {eps : ℝ} (heps : eps ≠ 0) (k : ℝ) :
    ContDiff ℝ ∞ (oddContinuumMode lam v eps k) :=
  ((contDiff_const.mul (contDiff_rpow_heunDenom eps (vacuumMass lam v))).mul (by fun_prop)).mul <|
    Complex.reCLM.contDiff.comp <|
      (Heun.contDiffOn_heunG_Iio (validNegRay_odd heps)).comp_contDiff
        (contDiff_heunCoord (vacuumMass lam v)) fun x ↦
          lt_of_le_of_lt (heunCoord_nonpos _ x) (Heun.localRadius_pos _ _ _ _ _ _)

private theorem deriv_comp_neg_apply (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun t ↦ f (-t)) x = -deriv f (-x) := by
  have h := deriv_comp_mul_left (-1 : ℝ) f x
  simp only [neg_one_mul, neg_smul, one_smul] at h; exact h

/-- Even spatial parity `E_k(-x) = E_k(x)` of `evenContinuumMode`. -/
theorem evenContinuumMode_neg (lam v eps k x : ℝ) :
    evenContinuumMode lam v eps k (-x) = evenContinuumMode lam v eps k x := by
  simp only [evenContinuumMode_apply, heunDenom_neg, heunCoord_neg]

/-- Origin value `E_k(0) = 1` of `evenContinuumMode`. -/
theorem evenContinuumMode_zero (lam v eps k : ℝ) : evenContinuumMode lam v eps k 0 = 1 := by
  rw [evenContinuumMode_apply, heunDenom_zero, div_self (by positivity), Real.one_rpow,
    heunCoord_zero, Heun.heunG_zero, Complex.one_re, mul_one]

/-- Vanishing origin slope `E_k'(0) = 0` of `evenContinuumMode`. -/
@[simp] theorem deriv_evenContinuumMode_zero (lam v eps k : ℝ) :
    deriv (evenContinuumMode lam v eps k) 0 = 0 := by
  have h := deriv_comp_neg_apply (evenContinuumMode lam v eps k) 0
  have heq : (fun t ↦ evenContinuumMode lam v eps k (-t)) = evenContinuumMode lam v eps k := by
    ext t; exact evenContinuumMode_neg lam v eps k t
  rw [heq, neg_zero] at h; linarith

/-- Odd spatial parity `O_k(-x) = -O_k(x)` of `oddContinuumMode`. -/
theorem oddContinuumMode_neg (lam v eps k x : ℝ) :
    oddContinuumMode lam v eps k (-x) = -oddContinuumMode lam v eps k x := by
  simp only [oddContinuumMode_apply, heunDenom_neg, heunCoord_neg, mul_neg, neg_div, Real.sinh_neg]
  ring

/-- Vanishing origin value `O_k(0) = 0` of `oddContinuumMode`. -/
theorem oddContinuumMode_zero (lam v eps k : ℝ) : oddContinuumMode lam v eps k 0 = 0 := by
  simp [oddContinuumMode_apply]

/-- Unit origin slope `O_k'(0) = 1` of `oddContinuumMode` (`0 < lam`, `v ≠ 0`). -/
theorem deriv_oddContinuumMode_zero {lam v : ℝ} (hlam : 0 < lam) (hv : v ≠ 0) (eps k : ℝ) :
    deriv (oddContinuumMode lam v eps k) 0 = 1 := by
  set m := vacuumMass lam v
  have hm : m ≠ 0 := by
    rw [show m = vacuumMass lam v from rfl, vacuumMass_def]
    exact mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' hv
  set φ : ℝ → ℝ := fun x ↦ 2 / m * ((1 + eps ^ 2) / heunDenom eps m x) ^ ((3 : ℝ) / 2) *
    (Heun.heunG (heunSingularity eps) (oddHeunQ (heunSingularity eps) (k / m : ℝ))
      (oddHeunAlpha (k / m : ℝ)) (oddHeunBeta (k / m : ℝ)) (3 / 2) (1 / 2) (heunCoord m x)).re
  have hfun : oddContinuumMode lam v eps k = fun x ↦ Real.sinh (m * x / 2) * φ x := by
    ext x; simp only [oddContinuumMode_apply, m, φ]; ring
  have hlin : HasDerivAt (fun x : ℝ ↦ m * x / 2) (m / 2) 0 := by
    simpa [mul_one] using ((hasDerivAt_id (0 : ℝ)).const_mul m).div_const 2
  have hs : HasDerivAt (fun x ↦ Real.sinh (m * x / 2)) (Real.cosh (m * 0 / 2) * (m / 2)) 0 := by
    change HasDerivAt (Real.sinh ∘ fun x : ℝ ↦ m * x / 2) _ 0
    exact (Real.hasDerivAt_sinh (m * 0 / 2)).comp (0 : ℝ) hlin
  have hH0 := Heun.hasDerivAt_heunG_zero (heunSingularity eps)
    (oddHeunQ (heunSingularity eps) (k / m : ℝ)) (oddHeunAlpha (k / m : ℝ))
    (oddHeunBeta (k / m : ℝ)) (3 / 2) (1 / 2)
  rw [← heunCoord_zero m] at hH0
  have hφ_diff : DifferentiableAt ℝ φ 0 :=
    ((differentiableAt_const (2 / m)).mul
      ((contDiff_rpow_heunDenom eps m).differentiable (by simp) 0)).mul
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
        (hH0.scomp 0 (hasDerivAt_heunCoord m 0))).differentiableAt
  have hφ0 : φ 0 = 2 / m := by
    simp only [φ, heunDenom_zero, div_self (by positivity : (1 + eps ^ 2 : ℝ) ≠ 0),
      Real.one_rpow, heunCoord_zero, Heun.heunG_zero, Complex.one_re, mul_one]
  refine (HasDerivAt.deriv ?_); rw [hfun]; convert hs.mul hφ_diff.hasDerivAt using 1
  simp only [mul_zero, zero_div, Real.cosh_zero, one_mul, Real.sinh_zero, zero_mul, add_zero, hφ0]
  field_simp [hm]

/-- Momentum reflection symmetry `E_{-k}(x) = E_k(x)` via `Heun.heunG_comm_alpha_beta`. -/
theorem evenContinuumMode_neg_k (lam v eps k x : ℝ) :
    evenContinuumMode lam v eps (-k) x = evenContinuumMode lam v eps k x := by
  simp only [evenContinuumMode_apply, neg_div]; set ν : ℝ := k / vacuumMass lam v
  rw [show evenHeunQ (heunSingularity eps) ((-ν : ℝ) : ℂ) = evenHeunQ (heunSingularity eps) ν by
      simp only [evenHeunQ_apply]; push_cast; ring,
    show evenHeunAlpha ((-ν : ℝ) : ℂ) = evenHeunBeta ν by
      simp only [evenHeunAlpha_apply, evenHeunBeta_apply]; push_cast; ring,
    show evenHeunBeta ((-ν : ℝ) : ℂ) = evenHeunAlpha ν by
      simp only [evenHeunAlpha_apply, evenHeunBeta_apply]; push_cast; ring,
    Heun.heunG_comm_alpha_beta]

/-- Momentum reflection symmetry `O_{-k}(x) = O_k(x)` via `Heun.heunG_comm_alpha_beta`. -/
theorem oddContinuumMode_neg_k (lam v eps k x : ℝ) :
    oddContinuumMode lam v eps (-k) x = oddContinuumMode lam v eps k x := by
  simp only [oddContinuumMode_apply, neg_div]; set ν : ℝ := k / vacuumMass lam v
  rw [show oddHeunQ (heunSingularity eps) ((-ν : ℝ) : ℂ) = oddHeunQ (heunSingularity eps) ν by
      simp only [oddHeunQ_apply]; push_cast; ring,
    show oddHeunAlpha ((-ν : ℝ) : ℂ) = oddHeunBeta ν by
      simp only [oddHeunAlpha_apply, oddHeunBeta_apply]; push_cast; ring,
    show oddHeunBeta ((-ν : ℝ) : ℂ) = oddHeunAlpha ν by
      simp only [oddHeunAlpha_apply, oddHeunBeta_apply]; push_cast; ring,
    Heun.heunG_comm_alpha_beta]

private theorem deriv_deriv_ofReal {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    deriv (deriv (fun y ↦ Complex.ofReal (f y))) x = Complex.ofReal (deriv (deriv f) x) := by
  have hd1 : deriv (fun y ↦ Complex.ofReal (f y)) = fun y ↦ Complex.ofReal (deriv f y) := by
    ext y; exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y
      ((hf.differentiable (by norm_num)) y).hasDerivAt).deriv
  rw [hd1]; exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
    (hf.differentiable_deriv_two x).hasDerivAt).deriv

private theorem mul_factor_z_ne_zero {m f z : ℝ} (hm : m ≠ 0) (hf : f ≠ 0) (hz : z < 0) :
    (m : ℂ) ^ 2 * f * z * (z - 1) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hm))
    (Complex.ofReal_ne_zero.mpr hf)) (Complex.ofReal_ne_zero.mpr hz.ne))
    (by exact_mod_cast (sub_neg.mpr (lt_trans hz zero_lt_one)).ne)

/-- Global Schrödinger equation `E_k''(x) + (k² + U_ε(x)) E_k(x) = 0` on all of `ℝ`. -/
theorem deriv_deriv_evenContinuumMode_add {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (heps : 0 < eps) (k x : ℝ) : deriv (deriv (evenContinuumMode lam v eps k)) x +
      (k ^ 2 + dimLocalizedWell lam v eps x) * evenContinuumMode lam v eps k x = 0 := by
  set E := evenContinuumMode lam v eps k
  set F : ℝ → ℝ := fun y ↦ deriv (deriv E) y + (k ^ 2 + dimLocalizedWell lam v eps y) * E y
  have hE_cd := contDiff_evenContinuumMode lam v heps.ne' k
  have hF_ne : ∀ y : ℝ, y ≠ 0 → F y = 0 := by
    intro y hy; set m := vacuumMass lam v; have hm : 0 < m := vacuumMass_pos hlam hv
    have ha0 : 0 < heunSingularity eps := lt_trans zero_lt_one (one_lt_heunSingularity heps.ne')
    set ν : ℝ := k / m
    set H_e := Heun.heunG (heunSingularity eps) (evenHeunQ (heunSingularity eps) ν)
      (evenHeunAlpha ν) (evenHeunBeta ν) (1 / 2) (1 / 2)
    have hEG : (fun t ↦ Complex.ofReal (E t)) = fun t ↦
        (evenHeunFactor (heunSingularity eps) (heunCoord m t) : ℂ) * H_e (heunCoord m t) := by
      ext t; exact (ofReal_evenContinuumMode heps.ne' lam v k t).trans
        (by rw [rpow_div_heunDenom_eq_evenHeunFactor heps.ne'])
    set z := heunCoord m y; have hz := heunCoord_lt_zero hm.ne' hy
    have hH_cd : ContDiffAt ℝ 2 H_e z :=
      ((Heun.contDiffOn_heunG_Iio (validNegRay_even heps.ne')).contDiffAt
        (isOpen_Iio.mem_nhds (lt_trans hz (Heun.localRadius_pos _ _ _ _ _ _)))).of_le (by simp)
    have hP_cd : ContDiffAt ℝ 2 (fun w ↦ (evenHeunFactor (heunSingularity eps) w : ℂ)) z :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z
        ((contDiffAt_evenHeunFactor ha0 (lt_trans hz ha0)).of_le (by simp))
    have hpull := schrodinger_comp_heunCoord_eq_heunZOp eps m ν (hP_cd.mul hH_cd) (x := y)
    have hEy : (evenHeunFactor (heunSingularity eps) (heunCoord m y) : ℂ) * H_e (heunCoord m y) =
        Complex.ofReal (E y) := (congr_fun hEG y).symm
    rw [← hEG, hEy, deriv_deriv_ofReal (hE_cd.of_le (by simp))] at hpull
    have hver := heunZOp_evenHeunFactor_div heps.ne' hm.ne' (ν : ℂ) hz hH_cd
    rw [Heun.heunOp_heunG_eq_zero (validNegRay_even heps.ne') hz] at hver
    rw [(div_eq_zero_iff.mp hver).resolve_right
      (mul_factor_z_ne_zero hm.ne' (evenHeunFactor_pos ha0 (lt_trans hz ha0)).ne' hz)] at hpull
    rw [show (m : ℂ) * (ν : ℂ) = (k : ℂ) by
      simp only [ν]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hm.ne']] at hpull
    dsimp only [F]; rw [dimLocalizedWell_def]; exact_mod_cast hpull
  by_cases hx : x = 0
  · subst hx
    have hF_cont : Continuous F :=
      (((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hE_cd).2).2).continuous).add
        ((continuous_const.add (contDiff_dimLocalizedWell lam v eps).continuous).mul
          hE_cd.continuous)
    have hseq : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact tendsto_nhds_unique (hF_cont.continuousAt.tendsto.comp hseq)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun _ ↦ (hF_ne _ (by positivity)).symm))
  · exact hF_ne x hx

/-- Global eigenvalue equation `𝓚̂_ε E_k(x) = ω_k² E_k(x)` for `evenContinuumMode` on `ℝ`. -/
theorem fluctOp_evenContinuumMode {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v) (heps : 0 < eps)
    (k x : ℝ) : fluctOp lam v eps (evenContinuumMode lam v eps k) x =
      vacFreq (vacuumMass lam v) k ^ 2 * evenContinuumMode lam v eps k x :=
  (fluctOp_eq_vacFreq_sq_iff hlam.le hv.ne' eps k _ x).mpr
    (deriv_deriv_evenContinuumMode_add hlam hv heps k x)

/-- Global Schrödinger equation `O_k''(x) + (k² + U_ε(x)) O_k(x) = 0` on all of `ℝ`. -/
theorem deriv_deriv_oddContinuumMode_add {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (heps : 0 < eps) (k x : ℝ) : deriv (deriv (oddContinuumMode lam v eps k)) x +
      (k ^ 2 + dimLocalizedWell lam v eps x) * oddContinuumMode lam v eps k x = 0 := by
  set O := oddContinuumMode lam v eps k
  set F : ℝ → ℝ := fun y ↦ deriv (deriv O) y + (k ^ 2 + dimLocalizedWell lam v eps y) * O y
  have hO_cd := contDiff_oddContinuumMode lam v heps.ne' k
  have hF_pos : ∀ y : ℝ, 0 < y → F y = 0 := by
    intro y hy; set m := vacuumMass lam v; have hm : 0 < m := vacuumMass_pos hlam hv
    have ha0 : 0 < heunSingularity eps := lt_trans zero_lt_one (one_lt_heunSingularity heps.ne')
    set ν : ℝ := k / m
    set H_o := Heun.heunG (heunSingularity eps) (oddHeunQ (heunSingularity eps) ν)
      (oddHeunAlpha ν) (oddHeunBeta ν) (3 / 2) (1 / 2)
    set G_o : ℝ → ℂ := fun w ↦ (oddHeunFactor (heunSingularity eps) w : ℂ) * H_o w
    have hOG : (fun t ↦ Complex.ofReal (O t)) =ᶠ[𝓝 y]
        fun t ↦ ((2 / m : ℂ)) • G_o (heunCoord m t) := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
      change (O t : ℂ) = (2 / m : ℂ) * G_o (heunCoord m t)
      rw [ofReal_oddContinuumMode heps.ne', rpow_div_heunDenom_eq_evenHeunFactor heps.ne',
        ← sqrt_neg_heunCoord_of_nonneg hm.le ht.le]
      simp only [G_o, oddHeunFactor_apply, m, ν, H_o]; push_cast; ring
    have hd2_eq : deriv (deriv (fun t ↦ Complex.ofReal (O t))) y =
        (2 / m : ℂ) * deriv (deriv (fun t ↦ G_o (heunCoord m t))) y := by
      have hd1_smul : deriv (fun t ↦ ((2 / m : ℂ)) • G_o (heunCoord m t)) =
          fun t ↦ ((2 / m : ℂ)) • deriv (fun s ↦ G_o (heunCoord m s)) t := by
        ext t; exact deriv_fun_const_smul_field (2 / m : ℂ) _
      rw [hOG.deriv.deriv.self_of_nhds, hd1_smul, deriv_fun_const_smul_field, smul_eq_mul]
    set z := heunCoord m y; have hz := heunCoord_lt_zero hm.ne' hy.ne'
    have hH_cd : ContDiffAt ℝ 2 H_o z :=
      ((Heun.contDiffOn_heunG_Iio (validNegRay_odd heps.ne')).contDiffAt
        (isOpen_Iio.mem_nhds (lt_trans hz (Heun.localRadius_pos _ _ _ _ _ _)))).of_le (by simp)
    have hQ_cd : ContDiffAt ℝ 2 (fun w ↦ (oddHeunFactor (heunSingularity eps) w : ℂ)) z :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z
        ((contDiffAt_oddHeunFactor ha0 hz).of_le (by simp))
    have hpull := schrodinger_comp_heunCoord_eq_heunZOp eps m ν (hQ_cd.mul hH_cd) (x := y)
    have hver := heunZOp_oddHeunFactor_div heps.ne' hm.ne' (ν : ℂ) hz hH_cd
    rw [Heun.heunOp_heunG_eq_zero (validNegRay_odd heps.ne') hz] at hver
    rw [(div_eq_zero_iff.mp hver).resolve_right
      (mul_factor_z_ne_zero hm.ne' (oddHeunFactor_pos ha0 hz).ne' hz)] at hpull
    have hmul := congr_arg ((2 / m : ℂ) * ·) hpull; simp only [mul_zero, mul_add] at hmul
    have hOy : Complex.ofReal (O y) = (2 / m : ℂ) * G_o z := by
      simpa only [smul_eq_mul] using hOG.self_of_nhds
    have hmν : (m : ℂ) * (ν : ℂ) = (k : ℂ) := by
      simp only [ν]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hm.ne']
    have hterm2 : (2 / m : ℂ) *
        ((((m : ℂ) * ν) ^ 2 + (m : ℂ) ^ 2 * localizedWell eps (m * y)) * G_o z) =
        ((k : ℂ) ^ 2 + dimLocalizedWell lam v eps y) * Complex.ofReal (O y) := by
      rw [hmν, dimLocalizedWell_def, hOy]; push_cast; ring
    rw [← hd2_eq, deriv_deriv_ofReal (hO_cd.of_le (by simp)), hterm2] at hmul
    dsimp only [F]; exact_mod_cast hmul
  have hd1_even : ∀ y, deriv O (-y) = deriv O y := by
    intro y; have h1 := deriv_comp_neg_apply O y
    have heq : (fun t ↦ O (-t)) = -O := by ext t; exact oddContinuumMode_neg lam v eps k t
    rw [heq, deriv.neg] at h1; linarith
  have hd2_odd : ∀ y, deriv (deriv O) (-y) = -deriv (deriv O) y := by
    intro y; have h1 := deriv_comp_neg_apply (deriv O) y
    have heq : (fun t ↦ deriv O (-t)) = deriv O := by ext t; exact hd1_even t
    rw [heq] at h1; linarith
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hpos := hF_pos (-x) (neg_pos.mpr hx); dsimp only [F] at hpos
    rw [hd2_odd x, dimLocalizedWell_neg,
      show O (-x) = -O x from oddContinuumMode_neg lam v eps k x] at hpos; linarith
  · have h0 := hd2_odd 0; rw [neg_zero] at h0
    rw [show deriv (deriv O) 0 = 0 by linarith,
      show O 0 = 0 from oddContinuumMode_zero lam v eps k, mul_zero, add_zero]
  · exact hF_pos x hx

/-- Global eigenvalue equation `𝓚̂_ε O_k(x) = ω_k² O_k(x)` for `oddContinuumMode` on `ℝ`. -/
theorem fluctOp_oddContinuumMode {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v) (heps : 0 < eps)
    (k x : ℝ) : fluctOp lam v eps (oddContinuumMode lam v eps k) x =
      vacFreq (vacuumMass lam v) k ^ 2 * oddContinuumMode lam v eps k x :=
  (fluctOp_eq_vacFreq_sq_iff hlam.le hv.ne' eps k _ x).mpr
    (deriv_deriv_oddContinuumMode_add hlam hv heps k x)

private theorem hasDerivAt_pair_of_schrodinger {lam v eps k : ℝ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g)
    (hsol : ∀ y, deriv (deriv g) y + (k ^ 2 + dimLocalizedWell lam v eps y) * g y = 0) :
    (∀ y, HasDerivAt g (deriv g y) y) ∧
      ∀ y, HasDerivAt (deriv g) (-(k ^ 2 + dimLocalizedWell lam v eps y) * g y) y :=
  ⟨fun y ↦ (hg.differentiable (by norm_num) y).hasDerivAt,
    fun y ↦ (hg.differentiable_deriv_two y).hasDerivAt.congr_deriv (by have := hsol y; linarith)⟩

/-- Constant unit Wronskian `W(E_k, O_k)(x) = 1` across all `x ∈ ℝ` (`0 < lam, v, eps`). -/
theorem scalarWronskian_evenContinuumMode_oddContinuumMode {lam v eps : ℝ} (hlam : 0 < lam)
    (hv : 0 < v) (heps : 0 < eps) (k x : ℝ) :
    TauCeti.scalarWronskian (evenContinuumMode lam v eps k)
      (deriv (evenContinuumMode lam v eps k)) (oddContinuumMode lam v eps k)
      (deriv (oddContinuumMode lam v eps k)) x = 1 := by
  obtain ⟨hE, hE'⟩ := hasDerivAt_pair_of_schrodinger
    ((contDiff_evenContinuumMode lam v heps.ne' k).of_le (by simp))
    (deriv_deriv_evenContinuumMode_add hlam hv heps k)
  obtain ⟨hO, hO'⟩ := hasDerivAt_pair_of_schrodinger
    ((contDiff_oddContinuumMode lam v heps.ne' k).of_le (by simp))
    (deriv_deriv_oddContinuumMode_add hlam hv heps k)
  rw [TauCeti.scalarWronskian_eq_of_hasDerivAt hO hO' hE hE' x 0,
    TauCeti.scalarWronskian_apply, evenContinuumMode_zero, deriv_evenContinuumMode_zero,
    oddContinuumMode_zero, deriv_oddContinuumMode_zero hlam hv.ne' eps k]; ring

/-- Global Cauchy basis decomposition for any `C^2` solution of
`g''(x) + (k² + U_ε(x)) g(x) = 0` (`0 < lam, v, eps`). -/
theorem eq_linear_comb_continuumModes_of_schrodinger {lam v eps : ℝ} (hlam : 0 < lam)
    (hv : 0 < v) (heps : 0 < eps) (k : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hsol : ∀ y, deriv (deriv g) y + (k ^ 2 + dimLocalizedWell lam v eps y) * g y = 0) (x : ℝ) :
    g x = g 0 * evenContinuumMode lam v eps k x + deriv g 0 * oddContinuumMode lam v eps k x := by
  obtain ⟨hE, hE'⟩ := hasDerivAt_pair_of_schrodinger
    ((contDiff_evenContinuumMode lam v heps.ne' k).of_le (by simp))
    (deriv_deriv_evenContinuumMode_add hlam hv heps k)
  obtain ⟨hO, hO'⟩ := hasDerivAt_pair_of_schrodinger
    ((contDiff_oddContinuumMode lam v heps.ne' k).of_le (by simp))
    (deriv_deriv_oddContinuumMode_add hlam hv heps k)
  obtain ⟨hg1, hg2⟩ := hasDerivAt_pair_of_schrodinger hg hsol
  have hW_EO := scalarWronskian_evenContinuumMode_oddContinuumMode hlam hv heps k x
  have hW_gO := TauCeti.scalarWronskian_eq_of_hasDerivAt hO hO' hg1 hg2 x 0
  have hW_Eg := TauCeti.scalarWronskian_eq_of_hasDerivAt hg1 hg2 hE hE' x 0
  rw [TauCeti.scalarWronskian_apply] at hW_EO
  rw [TauCeti.scalarWronskian_apply, TauCeti.scalarWronskian_apply,
    oddContinuumMode_zero, deriv_oddContinuumMode_zero hlam hv.ne' eps k] at hW_gO
  rw [TauCeti.scalarWronskian_apply, TauCeti.scalarWronskian_apply,
    evenContinuumMode_zero, deriv_evenContinuumMode_zero] at hW_Eg
  linear_combination evenContinuumMode lam v eps k x * hW_gO +
    oddContinuumMode lam v eps k x * hW_Eg - g x * hW_EO

/-- Global Cauchy basis decomposition `g(x) = g(0) E_k(x) + g'(0) O_k(x)` for any `C^2` solution
of `𝓚̂_ε g = ω_k² g` (`0 < lam, v, eps`). -/
theorem eq_linear_comb_continuumModes {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (heps : 0 < eps) (k : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hsol : ∀ y, fluctOp lam v eps g y = vacFreq (vacuumMass lam v) k ^ 2 * g y) (x : ℝ) :
    g x = g 0 * evenContinuumMode lam v eps k x + deriv g 0 * oddContinuumMode lam v eps k x :=
  eq_linear_comb_continuumModes_of_schrodinger hlam hv heps k hg
    (fun y ↦ (fluctOp_eq_vacFreq_sq_iff hlam.le hv.ne' eps k g y).mp (hsol y)) x

end Papers.arxiv_2609_27178
