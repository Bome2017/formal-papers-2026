module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Carbone, "Teleported free energy
   simulations", arXiv:2610.40428 (v1), https://arxiv.org/abs/2610.40428v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2610_40428.DiscreteProtocol

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Teleported Free Energy Simulations: Tilted Sun Double-Well Model

This module formalizes the continuous double-well benchmark built on Sun's quartic potential with
a linear tilt from `paper.tex` (Eqs. 22–27) and
`Supplemental.pdf` (Sections S3–S4):

1. **Tilted Sun double-well potential and barrier bound (`eq:sun`)**: `sunPotential`, `sunForce`,
   `sunCurvature`, spatial and parameter derivatives, localization of the left and right minima
   $q_\pm(\lambda)$, and the barrier height lower bound $V(0, \lambda) - V(q_\pm(\lambda), \lambda)
   > 55$ for $|h| \le 2$ (and $> 53$ for $|h| \le 3$).
2. **Implicit-function escort velocity and smooth tanh escort (`eq:sunescort`, `Eq. S3`)**:
   `sunWellVelocity`, `sunWellVelocity_eq_of_isMinimumCurve`, `sunSwitchFn`, `sunEscortField`,
   `sunDiscreteEscort`, `sunDiscreteJacobian`, positivity of the Jacobian for
   $|\delta_+ - \delta_-| < 2w$, and global bijectivity `sunDiscreteEscortEquiv : ℝ ≃ ℝ`.
3. **Harmonic-approximation teleport rates and Gaussian landing densities (`eq:sunrates`,
   `eq:sunkernel`, `eq:harmonic`)**: `sunHarmonicZ`, `sunHarmonicPiR`, `sunHarmonicPiL`,
   `sunFwdTeleportRate`, `sunRevTeleportRate`, `sunGaussianLanding`, and exact normalization
   `integral_sunGaussianLanding_eq_one`.
4. **Rare-basin systematic bias (`eq:ln2`)**: `rare_basin_freeEnergy_bias` and
   `rare_basin_freeEnergy_bias_half`, proving that when no trajectory starts in the rare right
   well ($\hat\pi_L = 1$), the Jarzynski estimator converges to $\Delta F - \beta^{-1}\ln\pi_L(1)
   = \Delta F + \beta^{-1}\ln 2$.

## Main declarations

* `Papers.arxiv_2610_40428.sunPotential`, `Papers.arxiv_2610_40428.sunForce`,
  `Papers.arxiv_2610_40428.sunCurvature`, `Papers.arxiv_2610_40428.sunCriticalPoint_mem_Icc`,
  `Papers.arxiv_2610_40428.sunBarrier_gt_55`.
* `Papers.arxiv_2610_40428.sunWellVelocity`,
  `Papers.arxiv_2610_40428.sunWellVelocity_eq_of_isMinimumCurve`,
  `Papers.arxiv_2610_40428.sunEscortField`, `Papers.arxiv_2610_40428.sunDiscreteEscort`,
  `Papers.arxiv_2610_40428.sunDiscreteJacobian_pos`,
  `Papers.arxiv_2610_40428.sunDiscreteEscort_bijective`.
* `Papers.arxiv_2610_40428.sunHarmonicZ`, `Papers.arxiv_2610_40428.sunHarmonicPiR`,
  `Papers.arxiv_2610_40428.sunFwdTeleportRate`, `Papers.arxiv_2610_40428.sunRevTeleportRate`,
  `Papers.arxiv_2610_40428.sunGaussianLanding`,
  `Papers.arxiv_2610_40428.integral_sunGaussianLanding_eq_one`.
* `Papers.arxiv_2610_40428.rare_basin_freeEnergy_bias`,
  `Papers.arxiv_2610_40428.rare_basin_freeEnergy_bias_half`.

## Source correspondence

* Source: `paper.tex` (`arXiv:2610.40428v1`, lines 174–224) and
  `Supplemental.pdf` (Sections S3–S4).
* `eq:sun`: `sunPotential`, `sunCriticalPoint_mem_Icc`, `sunBarrier_gt_55`.
* `eq:sunescort` and `Eq. S3`: `sunWellVelocity`, `sunWellVelocity_eq_of_isMinimumCurve`,
  `sunEscortField`, `sunDiscreteEscort`, `sunDiscreteJacobian_pos`,
  `sunDiscreteEscort_bijective`.
* `eq:sunrates`, `eq:sunkernel`, `eq:harmonic`: `sunHarmonicZ`, `sunHarmonicPiR`,
  `sunFwdTeleportRate`, `sunRevTeleportRate`, `sunGaussianLanding`,
  `integral_sunGaussianLanding_eq_one`.
* `eq:ln2`: `rare_basin_freeEnergy_bias`, `rare_basin_freeEnergy_bias_half`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_40428

open Filter MeasureTheory Set
open scoped ENNReal Topology NNReal

/-! ### 1. Tilted Sun Double-Well Potential and Barrier Height -/

section TiltedSunPotential

/-- Tilted Sun double-well potential `V(q, λ) = q^4 - 16 q^2 + (1 - λ) h q`. -/
def sunPotential (h q lam : ℝ) : ℝ :=
  q ^ 4 - 16 * q ^ 2 + (1 - lam) * h * q

/-- Definitional expansion of `sunPotential`. -/
theorem sunPotential_def (h q lam : ℝ) :
    sunPotential h q lam = q ^ 4 - 16 * q ^ 2 + (1 - lam) * h * q := rfl

/-- Evaluation of `sunPotential` at the barrier top `q = 0`. -/
@[simp]
theorem sunPotential_zero (h lam : ℝ) : sunPotential h 0 lam = 0 := by
  simp [sunPotential_def]

/-- First spatial derivative `∂_q V(q, λ) = 4 q^3 - 32 q + (1 - λ) h`. -/
def sunForce (h q lam : ℝ) : ℝ :=
  4 * q ^ 3 - 32 * q + (1 - lam) * h

/-- Definitional expansion of `sunForce`. -/
theorem sunForce_def (h q lam : ℝ) :
    sunForce h q lam = 4 * q ^ 3 - 32 * q + (1 - lam) * h := rfl

/-- Second spatial derivative `∂_q^2 V(q, λ) = 12 q^2 - 32`. -/
def sunCurvature (q : ℝ) : ℝ :=
  12 * q ^ 2 - 32

/-- Definitional expansion of `sunCurvature`. -/
theorem sunCurvature_def (q : ℝ) :
    sunCurvature q = 12 * q ^ 2 - 32 := rfl

/-- Spatial derivative of `sunPotential` with respect to `q`. -/
theorem hasDerivAt_sunPotential_space (h q lam : ℝ) :
    HasDerivAt (fun x ↦ sunPotential h x lam) (sunForce h q lam) q := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * q ^ 3) q := by
    simpa using (hasDerivAt_pow 4 q)
  have h2 : HasDerivAt (fun x : ℝ ↦ 16 * x ^ 2) (16 * (2 * q)) q := by
    simpa using ((hasDerivAt_pow 2 q).const_mul (16 : ℝ))
  have h3 : HasDerivAt (fun x : ℝ ↦ (1 - lam) * h * x) ((1 - lam) * h * 1) q :=
    (hasDerivAt_id q).const_mul ((1 - lam) * h)
  exact ((h1.sub h2).add h3).congr_deriv (by rw [sunForce_def]; ring)

/-- Spatial derivative of `sunForce` with respect to `q` equals `sunCurvature`. -/
theorem hasDerivAt_sunForce_space (h q lam : ℝ) :
    HasDerivAt (fun x ↦ sunForce h x lam) (sunCurvature q) q := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 4 * x ^ 3) (4 * (3 * q ^ 2)) q := by
    simpa using ((hasDerivAt_pow 3 q).const_mul (4 : ℝ))
  have h2 : HasDerivAt (fun x : ℝ ↦ 32 * x) (32 * 1) q :=
    (hasDerivAt_id q).const_mul (32 : ℝ)
  have h3 : HasDerivAt (fun _ : ℝ ↦ (1 - lam) * h) 0 q := hasDerivAt_const q _
  exact ((h1.sub h2).add h3).congr_deriv (by rw [sunCurvature_def]; ring)

/-- Protocol-parameter derivative `∂_λ V(q, λ) = -h q`. -/
theorem hasDerivAt_sunPotential_param (h q lam : ℝ) :
    HasDerivAt (fun l ↦ sunPotential h q l) (-h * q) lam := by
  have h1 : HasDerivAt (fun l : ℝ ↦ (1 - l) * h * q) (-1 * h * q) lam := by
    have hl : HasDerivAt (fun l : ℝ ↦ 1 - l) (-1) lam :=
      ((hasDerivAt_const lam (1 : ℝ)).sub (hasDerivAt_id lam)).congr_deriv (by ring)
    exact (hl.mul_const h).mul_const q
  have h0 : HasDerivAt (fun _ : ℝ ↦ q ^ 4 - 16 * q ^ 2) 0 lam := hasDerivAt_const lam _
  exact (h0.add h1).congr_deriv (by ring)

/-- Algebraic identity expressing `V(q, λ)` at any critical point `∂_q V(q, λ) = 0` as
`-8 q^2 + (3 / 4) (1 - λ) h q`. -/
theorem sunPotential_eq_of_sunForce_eq_zero {h q lam : ℝ} (hcrit : sunForce h q lam = 0) :
    sunPotential h q lam = -8 * q ^ 2 + (3 / 4 : ℝ) * (1 - lam) * h * q := by
  rw [sunForce_def] at hcrit
  rw [sunPotential_def]
  linear_combination (1 / 4 : ℝ) * q * hcrit

/-- Localization and strict convexity of the two outer wells: for `|(1 - λ) h| ≤ 3`, every
critical point `q` with `2 ≤ |q|` lies in `2.75 ≤ |q| ≤ 2.91` and has strictly positive
curvature `sunCurvature q > 0`. -/
theorem sunCriticalPoint_mem_Icc {h q lam : ℝ} (hc : |(1 - lam) * h| ≤ 3)
    (hcrit : sunForce h q lam = 0) (hq : 2 ≤ |q|) :
    (275 / 100 : ℝ) ≤ |q| ∧ |q| ≤ (291 / 100 : ℝ) ∧ 0 < sunCurvature q := by
  rw [sunForce_def] at hcrit
  have hc_bounds : -3 ≤ (1 - lam) * h ∧ (1 - lam) * h ≤ 3 := abs_le.mp hc
  have hq_cases := le_abs.mp hq
  have hq_sq_ge : (4 : ℝ) ≤ q ^ 2 := by nlinarith [sq_abs q]
  have hcurv : 0 < sunCurvature q := by
    rw [sunCurvature_def]
    linarith
  rcases hq_cases with hpos | hneg
  · have hlower : (275 / 100 : ℝ) ≤ q := by
      by_contra hlt
      push Not at hlt
      nlinarith [sq_nonneg q, sq_nonneg (q - 2)]
    have hupper : q ≤ (291 / 100 : ℝ) := by
      by_contra hgt
      push Not at hgt
      nlinarith [sq_nonneg q, sq_nonneg (q - 2)]
    rw [abs_of_pos (by linarith)]
    exact ⟨hlower, hupper, hcurv⟩
  · have hneg' : q ≤ -2 := by linarith
    have hlower : q ≤ -(275 / 100 : ℝ) := by
      by_contra hgt
      push Not at hgt
      nlinarith [sq_nonneg q, sq_nonneg (q + 2)]
    have hupper : -(291 / 100 : ℝ) ≤ q := by
      by_contra hlt
      push Not at hlt
      nlinarith [sq_nonneg q, sq_nonneg (q + 2)]
    rw [abs_of_neg (by linarith)]
    exact ⟨by linarith, by linarith, hcurv⟩

/-- Tighter localization of the outer wells when `|(1 - λ) h| ≤ 2`: `2.78 ≤ |q| ≤ 2.88`. -/
theorem sunCriticalPoint_mem_Icc_two {h q lam : ℝ} (hc : |(1 - lam) * h| ≤ 2)
    (hcrit : sunForce h q lam = 0) (hq : 2 ≤ |q|) :
    (278 / 100 : ℝ) ≤ |q| ∧ |q| ≤ (288 / 100 : ℝ) := by
  rw [sunForce_def] at hcrit
  have hc_bounds : -2 ≤ (1 - lam) * h ∧ (1 - lam) * h ≤ 2 := abs_le.mp hc
  rcases le_abs.mp hq with hpos | hneg
  · have hlower : (278 / 100 : ℝ) ≤ q := by
      by_contra hlt
      push Not at hlt
      nlinarith [sq_nonneg q, sq_nonneg (q - 2)]
    have hupper : q ≤ (288 / 100 : ℝ) := by
      by_contra hgt
      push Not at hgt
      nlinarith [sq_nonneg q, sq_nonneg (q - 2)]
    rw [abs_of_pos (by linarith)]
    exact ⟨hlower, hupper⟩
  · have hneg' : q ≤ -2 := by linarith
    have hlower : q ≤ -(278 / 100 : ℝ) := by
      by_contra hgt
      push Not at hgt
      nlinarith [sq_nonneg q, sq_nonneg (q + 2)]
    have hupper : -(288 / 100 : ℝ) ≤ q := by
      by_contra hlt
      push Not at hlt
      nlinarith [sq_nonneg q, sq_nonneg (q + 2)]
    rw [abs_of_neg (by linarith)]
    exact ⟨by linarith, by linarith⟩

/-- Barrier height bound (`> 55 k_B T`, `β = 1`): for `|h| ≤ 2` and `λ ∈ [0, 1]`, the barrier
`V(0, λ) - V(q_±(λ), λ)` strictly exceeds `55`. -/
theorem sunBarrier_gt_55 {h q lam : ℝ} (hh : |h| ≤ 2) (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hcrit : sunForce h q lam = 0) (hq : 2 ≤ |q|) :
    55 < sunPotential h 0 lam - sunPotential h q lam := by
  have h1lam : |1 - lam| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hlam.1, hlam.2]
  have hc : |(1 - lam) * h| ≤ 2 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (1 - lam), abs_nonneg h]
  obtain ⟨hlo, hhi⟩ := sunCriticalPoint_mem_Icc_two hc hcrit hq
  have hV : sunPotential h q lam = -8 * q ^ 2 + (3 / 4 : ℝ) * (1 - lam) * h * q :=
    sunPotential_eq_of_sunForce_eq_zero hcrit
  have hq_sq : (278 / 100 : ℝ) ^ 2 ≤ q ^ 2 := by
    have : (278 / 100 : ℝ) ^ 2 ≤ |q| ^ 2 := by nlinarith
    simpa [sq_abs] using this
  have hlin_abs : |(3 / 4 : ℝ) * ((1 - lam) * h) * q| ≤ (3 / 4 : ℝ) * 2 * (288 / 100 : ℝ) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
    nlinarith [abs_nonneg ((1 - lam) * h), abs_nonneg q]
  have hlin : (3 / 4 : ℝ) * (1 - lam) * h * q ≤ (3 / 4 : ℝ) * 2 * (288 / 100 : ℝ) := by
    have := (abs_le.mp hlin_abs).2
    linarith
  rw [sunPotential_zero, hV]
  linarith

end TiltedSunPotential

/-! ### 2. Implicit-Function Escort Velocity and Discrete Escort Bijection -/

section SunEscortAndBijection

/-- Well-tracking escort velocity `dq_± / dλ = h / V''(q_±)`. -/
def sunWellVelocity (h q_min : ℝ) : ℝ :=
  h / sunCurvature q_min

/-- Definitional expansion of `sunWellVelocity`. -/
theorem sunWellVelocity_def (h q_min : ℝ) :
    sunWellVelocity h q_min = h / sunCurvature q_min := rfl

/-- Implicit-function derivation of `dq_± / dλ = h / V''(q_±)`: differentiating the critical-point
equation `∂_q V(q_±(λ), λ) = 0` along a differentiable curve `q_±(λ)` yields
`V''(q_±) dq_±/dλ = h`. -/
theorem sunWellVelocity_eq_of_isMinimumCurve {h lam dq : ℝ} {q_min : ℝ → ℝ}
    (hq_deriv : HasDerivAt q_min dq lam)
    (hstat : ∀ l, sunForce h (q_min l) l = 0)
    (hcurv : sunCurvature (q_min lam) ≠ 0) :
    dq = sunWellVelocity h (q_min lam) := by
  have hcomp : HasDerivAt (fun l ↦ sunForce h (q_min l) l)
      (sunCurvature (q_min lam) * dq - h) lam := by
    have h1 : HasDerivAt (fun l ↦ 4 * (q_min l) ^ 3)
        (4 * (3 * (q_min lam) ^ 2 * dq)) lam := by
      simpa using (((hq_deriv.pow 3).const_mul (4 : ℝ)))
    have h2 : HasDerivAt (fun l ↦ 32 * q_min l) (32 * dq) lam :=
      hq_deriv.const_mul (32 : ℝ)
    have h3 : HasDerivAt (fun l ↦ (1 - l) * h) (-1 * h) lam :=
      (((hasDerivAt_const lam (1 : ℝ)).sub (hasDerivAt_id lam)).congr_deriv (by ring)).mul_const h
    have heq : (fun l ↦ sunForce h (q_min l) l) =
        fun l ↦ 4 * (q_min l) ^ 3 - 32 * q_min l + (1 - l) * h := by
      ext l
      rw [sunForce_def]
    rw [heq]
    exact ((h1.sub h2).add h3).congr_deriv (by rw [sunCurvature_def]; ring)
  have hzero : HasDerivAt (fun l ↦ sunForce h (q_min l) l) 0 lam := by
    have heq : (fun l ↦ sunForce h (q_min l) l) = fun _ ↦ 0 := funext hstat
    rw [heq]
    exact hasDerivAt_const lam 0
  have hrel : sunCurvature (q_min lam) * dq - h = 0 := hcomp.unique hzero
  rw [sunWellVelocity_def, eq_div_iff hcurv]
  linarith

/-- Smooth hyperbolic-tangent switching function `σ(q) = (1 + tanh(q / w)) / 2`. -/
def sunSwitchFn (w q : ℝ) : ℝ :=
  (1 + Real.tanh (q / w)) / 2

/-- Definitional expansion of `sunSwitchFn`. -/
theorem sunSwitchFn_def (w q : ℝ) :
    sunSwitchFn w q = (1 + Real.tanh (q / w)) / 2 := rfl

/-- Bounds `0 ≤ σ(q) ≤ 1` for the hyperbolic-tangent switching function. -/
theorem sunSwitchFn_mem_Icc (w q : ℝ) :
    0 ≤ sunSwitchFn w q ∧ sunSwitchFn w q ≤ 1 := by
  have h1 : -1 ≤ Real.tanh (q / w) := (Real.neg_one_lt_tanh (q / w)).le
  have h2 : Real.tanh (q / w) ≤ 1 := (Real.tanh_lt_one (q / w)).le
  rw [sunSwitchFn_def]
  constructor <;> linarith

/-- Derivative of `sunSwitchFn w` at `q`: `σ'(q) = 1 / (2 w cosh(q / w)^2)`. -/
theorem hasDerivAt_sunSwitchFn {w : ℝ} (hw : w ≠ 0) (q : ℝ) :
    HasDerivAt (sunSwitchFn w) (1 / (2 * w * Real.cosh (q / w) ^ 2)) q := by
  have hq : HasDerivAt (fun x : ℝ ↦ x / w) (1 / w) q := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id q).mul_const w⁻¹
  have ht : HasDerivAt (fun x : ℝ ↦ Real.tanh (x / w))
      ((1 / Real.cosh (q / w) ^ 2) * (1 / w)) q := by
    simpa [Function.comp_def] using (Real.hasDerivAt_tanh (q / w)).comp q hq
  have hfull : HasDerivAt (fun x : ℝ ↦ (1 + Real.tanh (x / w)) / 2)
      ((0 + (1 / Real.cosh (q / w) ^ 2) * (1 / w)) / 2) q :=
    ((hasDerivAt_const q (1 : ℝ)).add ht).div_const (2 : ℝ)
  exact hfull.congr_deriv (by field_simp [hw]; ring)

/-- Derivative bounds `0 ≤ σ'(q) ≤ 1 / (2 w)` when `0 < w`. -/
theorem sunSwitchFn_deriv_bounds {w : ℝ} (hw : 0 < w) (q : ℝ) :
    0 ≤ 1 / (2 * w * Real.cosh (q / w) ^ 2) ∧
      1 / (2 * w * Real.cosh (q / w) ^ 2) ≤ 1 / (2 * w) := by
  have hcosh1 : 1 ≤ Real.cosh (q / w) := Real.one_le_cosh (q / w)
  have hcosh_sq : 1 ≤ Real.cosh (q / w) ^ 2 := by nlinarith
  have hden_pos : 0 < 2 * w * Real.cosh (q / w) ^ 2 := by positivity
  refine ⟨by positivity, ?_⟩
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

/-- Smooth continuous-time escort field interpolating between well velocities `dq_minus` and
`dq_plus` across width `w` (`eq:sunescort`). -/
def sunEscortField (w dq_minus dq_plus q : ℝ) : ℝ :=
  dq_minus + (dq_plus - dq_minus) * sunSwitchFn w q

/-- Definitional expansion of `sunEscortField`. -/
theorem sunEscortField_def (w dq_minus dq_plus q : ℝ) :
    sunEscortField w dq_minus dq_plus q =
      dq_minus + (dq_plus - dq_minus) * sunSwitchFn w q := rfl

/-- Spatial derivative of `sunEscortField`: `∂_q u(q) = (dq_+ - dq_-) / (2 w cosh(q / w)^2)`. -/
theorem hasDerivAt_sunEscortField {w : ℝ} (hw : w ≠ 0) (dq_minus dq_plus q : ℝ) :
    HasDerivAt (sunEscortField w dq_minus dq_plus)
      ((dq_plus - dq_minus) / (2 * w * Real.cosh (q / w) ^ 2)) q := by
  have h1 := ((hasDerivAt_sunSwitchFn hw q).const_mul (dq_plus - dq_minus)).const_add dq_minus
  exact h1.congr_deriv (by ring)

/-- Discrete-time escort map `M_k(q) = q + δ_- + (δ_+ - δ_-) σ(q)` (`Eq. S3`). -/
def sunDiscreteEscort (w δ_minus δ_plus q : ℝ) : ℝ :=
  q + δ_minus + (δ_plus - δ_minus) * sunSwitchFn w q

/-- Definitional expansion of `sunDiscreteEscort`. -/
theorem sunDiscreteEscort_def (w δ_minus δ_plus q : ℝ) :
    sunDiscreteEscort w δ_minus δ_plus q =
      q + δ_minus + (δ_plus - δ_minus) * sunSwitchFn w q := rfl

/-- Jacobian `J_k(q) = 1 + (δ_+ - δ_-) σ'(q)` of the discrete escort map (`Eq. S3`). -/
def sunDiscreteJacobian (w δ_minus δ_plus q : ℝ) : ℝ :=
  1 + (δ_plus - δ_minus) / (2 * w * Real.cosh (q / w) ^ 2)

/-- Definitional expansion of `sunDiscreteJacobian`. -/
theorem sunDiscreteJacobian_def (w δ_minus δ_plus q : ℝ) :
    sunDiscreteJacobian w δ_minus δ_plus q =
      1 + (δ_plus - δ_minus) / (2 * w * Real.cosh (q / w) ^ 2) := rfl

/-- Derivative of `sunDiscreteEscort w δ_minus δ_plus` equals `sunDiscreteJacobian`. -/
theorem hasDerivAt_sunDiscreteEscort {w : ℝ} (hw : w ≠ 0) (δ_minus δ_plus q : ℝ) :
    HasDerivAt (sunDiscreteEscort w δ_minus δ_plus)
      (sunDiscreteJacobian w δ_minus δ_plus q) q := by
  have h1 := ((hasDerivAt_id q).add (hasDerivAt_const q δ_minus)).add
    ((hasDerivAt_sunSwitchFn hw q).const_mul (δ_plus - δ_minus))
  exact h1.congr_deriv (by rw [sunDiscreteJacobian_def]; ring)

/-- Strict positivity of the discrete escort Jacobian `J_k(q) > 0` for all `q ∈ ℝ` whenever
`w > 0` and `|δ_+ - δ_-| < 2 w` (`Supplemental.pdf`, Section S3). -/
theorem sunDiscreteJacobian_pos {w δ_minus δ_plus : ℝ} (hw : 0 < w)
    (hstep : |δ_plus - δ_minus| < 2 * w) (q : ℝ) :
    0 < sunDiscreteJacobian w δ_minus δ_plus q := by
  obtain ⟨hd_nonneg, hd_le⟩ := sunSwitchFn_deriv_bounds hw q
  have hdiff_bounds : -(2 * w) < δ_plus - δ_minus ∧ δ_plus - δ_minus < 2 * w := abs_lt.mp hstep
  have hprod : -1 < (δ_plus - δ_minus) * (1 / (2 * w * Real.cosh (q / w) ^ 2)) := by
    have h1 : -(2 * w) * (1 / (2 * w * Real.cosh (q / w) ^ 2)) <
        (δ_plus - δ_minus) * (1 / (2 * w * Real.cosh (q / w) ^ 2)) := by
      by_cases hd0 : 1 / (2 * w * Real.cosh (q / w) ^ 2) = 0
      · exfalso
        have : 0 < 1 / (2 * w * Real.cosh (q / w) ^ 2) := by positivity
        linarith
      · exact mul_lt_mul_of_pos_right hdiff_bounds.1
          (lt_of_le_of_ne hd_nonneg (Ne.symm hd0))
    have h2 : -(2 * w) * (1 / (2 * w)) ≤
        -(2 * w) * (1 / (2 * w * Real.cosh (q / w) ^ 2)) := by
      nlinarith
    have h3 : -(2 * w) * (1 / (2 * w)) = -1 := by field_simp [hw.ne']
    linarith
  rw [sunDiscreteJacobian_def, div_eq_mul_one_div]
  linarith

/-- Global bijectivity of the discrete escort map `sunDiscreteEscort w δ_minus δ_plus : ℝ → ℝ`
whenever `w > 0` and `|δ_+ - δ_-| < 2 w` (`Supplemental.pdf`, Section S3). -/
theorem sunDiscreteEscort_bijective {w δ_minus δ_plus : ℝ} (hw : 0 < w)
    (hstep : |δ_plus - δ_minus| < 2 * w) :
    Function.Bijective (sunDiscreteEscort w δ_minus δ_plus) := by
  have hderiv : ∀ q : ℝ, HasDerivAt (sunDiscreteEscort w δ_minus δ_plus)
      (sunDiscreteJacobian w δ_minus δ_plus q) q :=
    hasDerivAt_sunDiscreteEscort hw.ne' δ_minus δ_plus
  have hmono : StrictMono (sunDiscreteEscort w δ_minus δ_plus) :=
    strictMono_of_deriv_pos fun q ↦ by
      rw [(hderiv q).deriv]
      exact sunDiscreteJacobian_pos hw hstep q
  have hcont : Continuous (sunDiscreteEscort w δ_minus δ_plus) :=
    continuous_iff_continuousAt.mpr fun q ↦ (hderiv q).continuousAt
  refine ⟨hmono.injective, fun y ↦ ?_⟩
  let B := |δ_minus| + |δ_plus - δ_minus|
  let a := y - B - 1
  let b := y + B + 1
  have ha_le : sunDiscreteEscort w δ_minus δ_plus a ≤ y := by
    obtain ⟨hs0, hs1⟩ := sunSwitchFn_mem_Icc w a
    have h1 : δ_minus ≤ |δ_minus| := le_abs_self _
    have h2 : (δ_plus - δ_minus) * sunSwitchFn w a ≤ |δ_plus - δ_minus| := by
      calc (δ_plus - δ_minus) * sunSwitchFn w a
          ≤ |δ_plus - δ_minus| * sunSwitchFn w a :=
              mul_le_mul_of_nonneg_right (le_abs_self _) hs0
        _ ≤ |δ_plus - δ_minus| * 1 :=
              mul_le_mul_of_nonneg_left hs1 (abs_nonneg _)
        _ = |δ_plus - δ_minus| := mul_one _
    rw [sunDiscreteEscort_def]
    dsimp only [a, B]
    linarith
  have hy_le : y ≤ sunDiscreteEscort w δ_minus δ_plus b := by
    obtain ⟨hs0, hs1⟩ := sunSwitchFn_mem_Icc w b
    have h1 : -|δ_minus| ≤ δ_minus := neg_abs_le _
    have h2 : -|δ_plus - δ_minus| ≤ (δ_plus - δ_minus) * sunSwitchFn w b := by
      calc -|δ_plus - δ_minus|
          = -|δ_plus - δ_minus| * 1 := by ring
        _ ≤ -|δ_plus - δ_minus| * sunSwitchFn w b :=
              mul_le_mul_of_nonpos_left hs1 (by linarith [abs_nonneg (δ_plus - δ_minus)])
        _ ≤ (δ_plus - δ_minus) * sunSwitchFn w b :=
              mul_le_mul_of_nonneg_right (neg_abs_le _) hs0
    rw [sunDiscreteEscort_def]
    dsimp only [b, B]
    linarith
  have hab : a ≤ b := by
    dsimp only [a, b, B]
    linarith [abs_nonneg δ_minus, abs_nonneg (δ_plus - δ_minus)]
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨ha_le, hy_le⟩
  exact ⟨x, hx⟩

end SunEscortAndBijection

/-! ### 3. Harmonic-Approximation Teleport Rates and Gaussian Landing Densities -/

section HarmonicTeleportKernel

/-- Harmonic-approximation partition function of a well at minimum `V_min` with curvature
`V_curv`: `Z_±^h = exp(-β V_min) √(2 π / (β V_curv))` (`eq:harmonic`). -/
def sunHarmonicZ (β V_min V_curv : ℝ) : ℝ :=
  Real.exp (-β * V_min) * Real.sqrt (2 * Real.pi / (β * V_curv))

/-- Definitional expansion of `sunHarmonicZ`. -/
theorem sunHarmonicZ_def (β V_min V_curv : ℝ) :
    sunHarmonicZ β V_min V_curv =
      Real.exp (-β * V_min) * Real.sqrt (2 * Real.pi / (β * V_curv)) := rfl

/-- Positivity of `sunHarmonicZ` when `0 < β` and `0 < V_curv`. -/
theorem sunHarmonicZ_pos {β V_min V_curv : ℝ} (hβ : 0 < β) (hcurv : 0 < V_curv) :
    0 < sunHarmonicZ β V_min V_curv := by
  rw [sunHarmonicZ_def]
  exact mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity))

/-- Harmonic estimate of the right-well equilibrium weight `π_R^h = Z_+^h / (Z_-^h + Z_+^h)`
(`eq:harmonic`). -/
def sunHarmonicPiR (Z_minus Z_plus : ℝ) : ℝ :=
  Z_plus / (Z_minus + Z_plus)

/-- Harmonic estimate of the left-well equilibrium weight `π_L^h = Z_-^h / (Z_-^h + Z_+^h)`. -/
def sunHarmonicPiL (Z_minus Z_plus : ℝ) : ℝ :=
  Z_minus / (Z_minus + Z_plus)

/-- Harmonic basin weights sum to `1` whenever `Z_-^h + Z_+^h ≠ 0`. -/
theorem sunHarmonicPiL_add_piR {Z_minus Z_plus : ℝ} (hsum : Z_minus + Z_plus ≠ 0) :
    sunHarmonicPiL Z_minus Z_plus + sunHarmonicPiR Z_minus Z_plus = 1 := by
  rw [sunHarmonicPiL, sunHarmonicPiR, ← add_div, div_self hsum]

/-- Forward harmonic teleport rate `a_λ(q) = (dπ_R^h/dλ / π_L^h) 1_{q < 0}` (`eq:sunrates`). -/
def sunFwdTeleportRate (dπR_h πL_h q : ℝ) : ℝ :=
  if q < 0 then dπR_h / πL_h else 0

/-- Reverse harmonic teleport rate `\tilde{a}_λ(q) = (dπ_R^h/dλ / π_R^h) 1_{q > 0}`
(`eq:sunrates`). -/
def sunRevTeleportRate (dπR_h πR_h q : ℝ) : ℝ :=
  if 0 < q then dπR_h / πR_h else 0

/-- Harmonic Gaussian landing density `N(q_target, 1 / (β V_curv))` (`eq:sunkernel`). -/
def sunGaussianLanding {β V_curv : ℝ} (hβ : 0 < β) (hcurv : 0 < V_curv)
    (q_target q' : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal q_target ⟨1 / (β * V_curv), by positivity⟩ q'

/-- Every harmonic Gaussian landing density `sunGaussianLanding` integrates to `1` on `ℝ`. -/
theorem integral_sunGaussianLanding_eq_one {β V_curv : ℝ} (hβ : 0 < β) (hcurv : 0 < V_curv)
    (q_target : ℝ) :
    ∫ q' : ℝ, sunGaussianLanding hβ hcurv q_target q' ∂volume = 1 := by
  have hv : (⟨1 / (β * V_curv), by positivity⟩ : ℝ≥0) ≠ 0 := by
    intro h
    have hval : (1 / (β * V_curv) : ℝ) = 0 := congrArg NNReal.toReal h
    exact (ne_of_gt (by positivity : (0 : ℝ) < 1 / (β * V_curv))) hval
  exact ProbabilityTheory.integral_gaussianPDFReal_eq_one q_target hv

end HarmonicTeleportKernel

/-! ### 4. Rare-Basin Systematic Bias (`eq:ln2`) -/

section RareBasinBias

/-- Systematic bias of the Jarzynski estimator when no trajectory starts in the rare right well
(`hatPi_L = 1`, `eq:ln2`): from the basin relation `hatPi_L * 𝔼[e^{-β W} | L] = e^{-β ΔF} π_L(B)`,
the conditional estimator `-β⁻¹ ln 𝔼[e^{-β W} | L]` equals `ΔF - β⁻¹ ln π_L(B)`. -/
theorem rare_basin_freeEnergy_bias {β ΔF πL_B condExp : ℝ}
    (hβ : β ≠ 0) (hπL : 0 < πL_B) (hcond : condExp = Real.exp (-β * ΔF) * πL_B) :
    -β⁻¹ * Real.log condExp = ΔF - β⁻¹ * Real.log πL_B := by
  rw [hcond, Real.log_mul (Real.exp_ne_zero _) hπL.ne', Real.log_exp]
  field_simp [hβ]
  ring

/-- Symmetric final-basin specialization (`π_L(1) = 1 / 2`, `eq:ln2`): when the two wells have
equal final weight `π_L(1) = 1 / 2` and no trajectory samples the rare initial well, the
Jarzynski estimator converges to `ΔF + β⁻¹ ln 2`. -/
theorem rare_basin_freeEnergy_bias_half {β ΔF condExp : ℝ}
    (hβ : β ≠ 0) (hcond : condExp = Real.exp (-β * ΔF) * (1 / 2 : ℝ)) :
    -β⁻¹ * Real.log condExp = ΔF + β⁻¹ * Real.log 2 := by
  have h := rare_basin_freeEnergy_bias hβ (by norm_num : (0 : ℝ) < 1 / 2) hcond
  have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  rw [hlog] at h
  linarith

end RareBasinBias

/-! ### 5. Metropolis-Adjusted Langevin (MALA) Kernel for Sun's Potential (`Supplemental.pdf` S3) -/

section SunMalaKernel

/-- Gaussian MALA transition density `T(q' | q) = N(q - Δt ∂_q V(q, λ), 2 Δt)` lifted to `ℝ≥0∞`
for Sun's tilted double-well potential (`Supplemental.pdf`, Section S3). -/
def sunMalaProposalDensity {Δt : ℝ} (hΔt : 0 < Δt) (h lam q q' : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal
    (ProbabilityTheory.gaussianPDFReal (q - Δt * sunForce h q lam) ⟨2 * Δt, by positivity⟩ q')

/-- Metropolis-adjusted Langevin (MALA) transition kernel targeting `exp(-V(·, λ))` (`β = 1`)
with proposal `sunMalaProposalDensity` (`Supplemental.pdf`, Section S3). -/
def sunMalaKernel {Δt : ℝ} (hΔt : 0 < Δt) (h lam : ℝ) : ProbabilityTheory.Kernel ℝ ℝ :=
  ProbabilityTheory.mhKernel volume
    (boltzmannDensity 1 (fun q ↦ sunPotential h q lam)) (sunMalaProposalDensity hΔt h lam)

private lemma measurable_sunMalaProposalDensity {Δt : ℝ} (hΔt : 0 < Δt) (h lam : ℝ) :
    Measurable (Function.uncurry (sunMalaProposalDensity hΔt h lam)) := by
  have hmean : Measurable (fun q : ℝ ↦ q - Δt * sunForce h q lam) := by
    unfold sunForce
    fun_prop
  refine ENNReal.measurable_ofReal.comp ?_
  exact ProbabilityTheory.measurable_uncurry_gaussianPDFReal.comp
    ((hmean.comp measurable_fst).prodMk (measurable_const.prodMk measurable_snd))

private lemma sunMalaProposalDensity_lintegral_one {Δt : ℝ} (hΔt : 0 < Δt) (h lam q : ℝ) :
    ∫⁻ q' : ℝ, sunMalaProposalDensity hΔt h lam q q' = 1 := by
  have hv : (⟨2 * Δt, by positivity⟩ : ℝ≥0) ≠ 0 := by
    intro h0
    have hval : (2 * Δt : ℝ) = 0 := congrArg NNReal.toReal h0
    linarith
  exact ProbabilityTheory.lintegral_gaussianPDFReal_eq_one (q - Δt * sunForce h q lam) hv

/-- The MALA kernel `sunMalaKernel` is a Markov kernel for every finite step `Δt > 0`. -/
theorem sunMalaKernel_isMarkov {Δt : ℝ} (hΔt : 0 < Δt) (h lam : ℝ) :
    ProbabilityTheory.IsMarkovKernel (sunMalaKernel hΔt h lam) := by
  have hpot : Measurable (fun q : ℝ ↦ sunPotential h q lam) := by
    unfold sunPotential
    fun_prop
  exact ProbabilityTheory.isMarkovKernel_mhKernel volume
    (measurable_boltzmannDensity 1 hpot) (measurable_sunMalaProposalDensity hΔt h lam)
    (sunMalaProposalDensity_lintegral_one hΔt h lam)

/-- Exact detailed balance (`IsReversible`) of the MALA kernel `sunMalaKernel` with respect to
the unnormalized Boltzmann measure `boltzmannMeasure volume 1 (sunPotential h · lam)` at any
finite step size `Δt > 0` (`Supplemental.pdf`, Section S3). -/
theorem sunMalaKernel_isReversible {Δt : ℝ} (hΔt : 0 < Δt) (h lam : ℝ) :
    (sunMalaKernel hΔt h lam).IsReversible
      (boltzmannMeasure volume 1 (fun q ↦ sunPotential h q lam)) := by
  have hpot : Measurable (fun q : ℝ ↦ sunPotential h q lam) := by
    unfold sunPotential
    fun_prop
  exact ProbabilityTheory.isReversible_mhKernel volume
    (measurable_boltzmannDensity 1 hpot) (measurable_sunMalaProposalDensity hΔt h lam)
    (fun _ ↦ boltzmannDensity_ne_top _ _ _) (fun _ _ ↦ ENNReal.ofReal_ne_top)

/-- Stationarity (`Invariant`) of the MALA kernel `sunMalaKernel` for Sun's tilted double-well
Boltzmann measure at any finite step size `Δt > 0` (`Supplemental.pdf`, Section S3). -/
theorem sunMalaKernel_invariant {Δt : ℝ} (hΔt : 0 < Δt) (h lam : ℝ) :
    (sunMalaKernel hΔt h lam).Invariant
      (boltzmannMeasure volume 1 (fun q ↦ sunPotential h q lam)) := by
  have hpot : Measurable (fun q : ℝ ↦ sunPotential h q lam) := by
    unfold sunPotential
    fun_prop
  exact ProbabilityTheory.invariant_mhKernel volume
    (measurable_boltzmannDensity 1 hpot) (measurable_sunMalaProposalDensity hΔt h lam)
    (fun _ ↦ boltzmannDensity_ne_top _ _ _) (fun _ _ ↦ ENNReal.ofReal_ne_top)
    (sunMalaProposalDensity_lintegral_one hΔt h lam)

end SunMalaKernel

end Papers.arxiv_2610_40428

end
