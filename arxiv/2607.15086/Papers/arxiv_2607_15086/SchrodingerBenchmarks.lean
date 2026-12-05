module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eddy de Leon, Caroline Lasser,
   "Residual-Based Time Discretization on Nonlinear Approximation Manifolds: Analysis and
   Gaussian Applications", arXiv:2607.15086 (v1), https://arxiv.org/abs/2607.15086v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.HarmonicOscillator1D
public import Papers.arxiv_2607_15086.Defs
public import Papers.arxiv_2607_15086.GaussianInitialization

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Oscillator

/-!
# Qualitative Schrödinger Dynamics Benchmarks and Quantitative Validation Metrics

Formalization of the univariate Schrödinger benchmark problems and quantitative time-stepping
validation metrics on `L²(ℝ, ℂ)`: the harmonic oscillator with exact Hermite eigenfunctions,
ground-state energy `1 / 2`, invariant Gaussian Riccati/Hagedorn dynamics, explicit shifted
Gaussian breather (`a(0) = 1`, `κ(0) = 4`, energy `21 / 8 = 2.625`), and exact rigid-density
dynamics of shifted excited Hermite wave packets; the quartic double-well potential and its
critical-point structure; the hyperbolic cosine potential and its Taylor matching and fourth-order
departure from the harmonic oscillator; and step-wise norm, energy, and residual validation
metrics together with 10-node Gauss--Hermite exactness up to polynomial degree `19`.

## Main declarations

* **Harmonic oscillator benchmark (`V(x) = x² / 2`)**:
  `Papers.arxiv_2607_15086.harmonicPotential`,
  `Papers.arxiv_2607_15086.harmonicPotentialC`,
  `Papers.arxiv_2607_15086.harmonicOscillator_eigenfunction_eq`,
  `Papers.arxiv_2607_15086.harmonicOscillator_groundState_energy`,
  `Papers.arxiv_2607_15086.harmonicOscillator_actionFactor_eq`,
  `Papers.arxiv_2607_15086.schrodinger_paramGaussian_harmonic_ode`,
  `Papers.arxiv_2607_15086.harmonicBreatherA`,
  `Papers.arxiv_2607_15086.harmonicBreatherKappa`,
  `Papers.arxiv_2607_15086.harmonicBreatherA_re`,
  `Papers.arxiv_2607_15086.harmonicBreatherA_re_mem_Icc`,
  `Papers.arxiv_2607_15086.harmonicBreather_center_eq`,
  `Papers.arxiv_2607_15086.hasDerivAt_harmonicBreatherA`,
  `Papers.arxiv_2607_15086.hasDerivAt_harmonicBreatherKappa`,
  `Papers.arxiv_2607_15086.harmonicOscillator_shiftedGaussian_energy`,
  `Papers.arxiv_2607_15086.shiftedHermiteWavePacket`,
  `Papers.arxiv_2607_15086.shiftedHermiteWavePacket_zero`,
  `Papers.arxiv_2607_15086.norm_sq_shiftedHermiteWavePacket`,
  `Papers.arxiv_2607_15086.schrodinger_shiftedHermiteWavePacket_pde`,
  `Papers.arxiv_2607_15086.schrodinger_shiftedSecondExcited_pde`.
* **Double-well and hyperbolic cosine benchmarks**:
  `Papers.arxiv_2607_15086.doubleWellPotential`,
  `Papers.arxiv_2607_15086.stdDoubleWell`,
  `Papers.arxiv_2607_15086.stdDoubleWell_eq_sq_sub`,
  `Papers.arxiv_2607_15086.stdDoubleWell_ge`,
  `Papers.arxiv_2607_15086.deriv_stdDoubleWell_eq_zero_iff`,
  `Papers.arxiv_2607_15086.deriv2_stdDoubleWell_critical`,
  `Papers.arxiv_2607_15086.coshPotential`,
  `Papers.arxiv_2607_15086.coshPotential_nonneg`,
  `Papers.arxiv_2607_15086.coshPotential_eq_zero_iff`,
  `Papers.arxiv_2607_15086.coshPotential_taylor_matches_harmonic`.
* **Quantitative validation metrics and 10-point quadrature**:
  `Papers.arxiv_2607_15086.normDeviation`,
  `Papers.arxiv_2607_15086.energyDeviation`,
  `Papers.arxiv_2607_15086.maxStepMetric`,
  `Papers.arxiv_2607_15086.avgStepMetric`,
  `Papers.arxiv_2607_15086.avgStepMetric_le_maxStepMetric`,
  `Papers.arxiv_2607_15086.maxStepMetric_residualCost_eq_sq_maxResidualNorm`,
  `Papers.arxiv_2607_15086.sqrt_maxStepMetric_residualCost`,
  `Papers.arxiv_2607_15086.avgStepMetric_residualCost_le_sq_maxResidualNorm`,
  `Papers.arxiv_2607_15086.gaussHermite_ten_exact_of_natDegree_le_19`.

## Source correspondence

Corresponds to Sections 6 and 7 of `main.tex`
(`arXiv:2607.15086v1`), under standard Lean axioms:
* `\label{sec:Num_Experiments}` (Test 1, harmonic oscillator, lines 1202--1219):
  `harmonicPotential`, `harmonicPotentialC`, `harmonicOscillator_eigenfunction_eq`,
  `harmonicOscillator_groundState_energy`, `harmonicOscillator_actionFactor_eq`,
  `schrodinger_paramGaussian_harmonic_ode`, `harmonicBreatherA`, `harmonicBreatherKappa`,
  `harmonicBreatherA_re`, `harmonicBreatherA_re_mem_Icc`, `harmonicBreather_center_eq`,
  `hasDerivAt_harmonicBreatherA`, `hasDerivAt_harmonicBreatherKappa`,
  `harmonicOscillator_shiftedGaussian_energy`, `shiftedHermiteWavePacket`,
  `shiftedHermiteWavePacket_zero`, `norm_sq_shiftedHermiteWavePacket`,
  `schrodinger_shiftedHermiteWavePacket_pde`, `schrodinger_shiftedSecondExcited_pde`.
* `\label{sec:Num_Experiments}` (Tests 2 & 3, double-well and hyperbolic cosine potentials,
  lines 1228--1268): `doubleWellPotential`, `stdDoubleWell`, `stdDoubleWell_eq_sq_sub`,
  `stdDoubleWell_ge`, `deriv_stdDoubleWell_eq_zero_iff`, `deriv2_stdDoubleWell_critical`,
  `coshPotential`, `coshPotential_nonneg`, `coshPotential_eq_zero_iff`,
  `coshPotential_taylor_matches_harmonic`.
* `\label{sec:Num_Experiments_II}` and `\label{sec:int_quad}` (quantitative validation metrics,
  maximal/averaged residual cost `F_k(θ_{k+1}) = residualCost (r k) (θ (k + 1))`, and 10-point
  Gauss--Hermite quadrature exactness, lines 1295--1650): `normDeviation`, `energyDeviation`,
  `maxStepMetric`, `avgStepMetric`, `avgStepMetric_le_maxStepMetric`,
  `maxStepMetric_residualCost_eq_sq_maxResidualNorm`, `sqrt_maxStepMetric_residualCost`,
  `avgStepMetric_residualCost_le_sq_maxResidualNorm`,
  `gaussHermite_ten_exact_of_natDegree_le_19`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_15086

open Complex Filter MeasureTheory Polynomial
open scoped ComplexConjugate InnerProductSpace Matrix Topology

/-! ### 1. Harmonic Oscillator Benchmark: Gaussian Breather and Shifted Hermite Wave Packets -/

section HarmonicOscillator

/-- Standard 1D harmonic oscillator potential `V(x) = x² / 2`. -/
noncomputable def harmonicPotential (x : ℝ) : ℝ := (1 / 2 : ℝ) * x ^ 2

lemma harmonicPotential_def (x : ℝ) : harmonicPotential x = (1 / 2 : ℝ) * x ^ 2 := by rfl

@[simp, grind =] lemma harmonicPotential_zero : harmonicPotential 0 = 0 := by
  simp [harmonicPotential_def]

lemma harmonicPotential_nonneg (x : ℝ) : 0 ≤ harmonicPotential x := by
  rw [harmonicPotential_def]; positivity

/-- Complex-valued 1D harmonic oscillator potential `V(x) = (1 / 2 : ℂ) * x²`. -/
noncomputable def harmonicPotentialC (x : ℝ) : ℂ := ((1 / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2

lemma harmonicPotentialC_def (x : ℝ) :
    harmonicPotentialC x = ((1 / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2 := by rfl

lemma harmonicPotentialC_eq_ofReal (x : ℝ) :
    harmonicPotentialC x = (harmonicPotential x : ℂ) := by
  rw [harmonicPotentialC_def, harmonicPotential_def]; push_cast; rfl

/-- Every normalized Hermite function `TauCeti.hermiteFunction n` is an eigenfunction of
`-1 / 2 ∂ₓ² + 1 / 2 x²` with eigenvalue `n + 1 / 2`. -/
theorem harmonicOscillator_eigenfunction_eq (n : ℕ) (x : ℝ) :
    -(1 / 2 : ℝ) * deriv (deriv (TauCeti.hermiteFunction n)) x +
        harmonicPotential x * TauCeti.hermiteFunction n x =
      ((n : ℝ) + 1 / 2) * TauCeti.hermiteFunction n x := by
  have h := TauCeti.hermiteFunction_oscillator n x
  rw [harmonicPotential_def]
  linarith

/-- Ground-state energy `⟪ψ₀, (1 / 2) H ψ₀⟫_ℂ = 1 / 2` of the 1D harmonic oscillator in
`L²(ℝ, ℂ)`. -/
theorem harmonicOscillator_groundState_energy :
    ⟪TauCeti.hermiteFunctionLp ℂ 0,
      (1 / 2 : ℂ) • TauCeti.harmonicOscillator1D
        ⟨TauCeti.hermiteFunctionLp ℂ 0,
          TauCeti.hermiteFunctionLp_mem_harmonicOscillator1D_domain 0⟩⟫_ℂ = (1 / 2 : ℂ) := by
  simp [TauCeti.harmonicOscillator1D_hermiteFunctionLp, inner_smul_right]

/-- Quadratic-polynomial form of `mvSchrodingerActionFactor` in dimension `1` for the harmonic
potential `V(x) = x² / 2`. -/
theorem harmonicOscillator_actionFactor_eq (a κ : ℂ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    mvSchrodingerActionFactor (Matrix.of fun _ _ : Fin 1 ↦ a) (fun _ ↦ κ)
        (fun _ y ↦ harmonicPotentialC (y 0)) t x =
      -Complex.I * ((1 / 2 - 2 * a ^ 2) * (x 0 : ℂ) ^ 2 +
        2 * a * κ * (x 0 : ℂ) + (a - κ ^ 2 / 2)) := by
  rw [mvSchrodingerActionFactor_def, harmonicPotentialC_def]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_one, Matrix.of_apply, Matrix.mulVec,
    dotProduct, Fin.isValue]
  push_cast
  ring

private lemma hasDerivAt_paramGaussian_space (a κ γ : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.paramGaussian a κ γ y)
      ((-2 * a * (x : ℂ) + κ) * Complex.paramGaussian a κ γ x) x := by
  have hx : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have harg : HasDerivAt (fun y : ℝ ↦ -a * (y : ℂ) ^ 2 + κ * (y : ℂ) + γ)
      (-2 * a * (x : ℂ) + κ) x := by
    have h1 := ((hx.fun_pow 2).const_mul (-a)).add (hx.const_mul κ)
    exact (h1.add_const γ).congr_deriv (by ring)
  refine harg.cexp.congr_deriv ?_
  rw [Complex.paramGaussian_def]; ring

private lemma deriv_deriv_paramGaussian_space (a κ γ : ℂ) (x : ℝ) :
    deriv (deriv (fun y : ℝ ↦ Complex.paramGaussian a κ γ y)) x =
      (-2 * a + (-2 * a * (x : ℂ) + κ) ^ 2) * Complex.paramGaussian a κ γ x := by
  have h1 : deriv (fun y : ℝ ↦ Complex.paramGaussian a κ γ y) =
      fun y : ℝ ↦ (-2 * a * (y : ℂ) + κ) * Complex.paramGaussian a κ γ y :=
    funext fun y ↦ (hasDerivAt_paramGaussian_space a κ γ y).deriv
  have hx : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have hl : HasDerivAt (fun y : ℝ ↦ -2 * a * (y : ℂ) + κ) (-2 * a) x :=
    ((hx.const_mul (-2 * a)).add_const κ).congr_deriv (by ring)
  have hmul : HasDerivAt (fun y : ℝ ↦ (-2 * a * (y : ℂ) + κ) * Complex.paramGaussian a κ γ y)
      ((-2 * a) * Complex.paramGaussian a κ γ x + (-2 * a * (x : ℂ) + κ) *
        ((-2 * a * (x : ℂ) + κ) * Complex.paramGaussian a κ γ x)) x :=
    hl.mul (hasDerivAt_paramGaussian_space a κ γ x)
  rw [h1, hmul.deriv]; ring

/-- Exact invariance of the complex Gaussian family `Complex.paramGaussian` under the 1D
harmonic-oscillator Schrödinger equation whenever `(a, κ, γ)` solve the Riccati/Hagedorn parameter
ODE system. -/
theorem schrodinger_paramGaussian_harmonic_ode {a κ γ : ℝ → ℂ} {t : ℝ}
    (ha : HasDerivAt a (Complex.I * (1 / 2 - 2 * (a t) ^ 2)) t)
    (hκ : HasDerivAt κ (-2 * Complex.I * a t * κ t) t)
    (hγ : HasDerivAt γ (-Complex.I * (a t - (κ t) ^ 2 / 2)) t) (x : ℝ) :
    Complex.I * deriv (fun s : ℝ ↦ Complex.paramGaussian (a s) (κ s) (γ s) x) t =
      -(1 / 2 : ℂ) * deriv (deriv (fun y : ℝ ↦ Complex.paramGaussian (a t) (κ t) (γ t) y)) x +
        harmonicPotentialC x * Complex.paramGaussian (a t) (κ t) (γ t) x := by
  have harg : HasDerivAt (fun s : ℝ ↦ -a s * (x : ℂ) ^ 2 + κ s * (x : ℂ) + γ s)
      (-(Complex.I * (1 / 2 - 2 * (a t) ^ 2)) * (x : ℂ) ^ 2 +
        (-2 * Complex.I * a t * κ t) * (x : ℂ) + (-Complex.I * (a t - (κ t) ^ 2 / 2))) t :=
    ((ha.neg.mul_const ((x : ℂ) ^ 2)).add (hκ.mul_const (x : ℂ))).add hγ
  have ht := harg.cexp
  change HasDerivAt (fun s : ℝ ↦ Complex.paramGaussian (a s) (κ s) (γ s) x) _ t at ht
  rw [ht.deriv, ← Complex.paramGaussian_def, deriv_deriv_paramGaussian_space,
    harmonicPotentialC_def]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Analytical complex width trajectory `a(t)` of the harmonic-oscillator Gaussian breather with
initial width `a(0) = 1`. -/
noncomputable def harmonicBreatherA (t : ℝ) : ℂ :=
  (2 * Complex.cos t + Complex.I * Complex.sin t) /
    (2 * (Complex.cos t + 2 * Complex.I * Complex.sin t))

lemma harmonicBreatherA_def (t : ℝ) :
    harmonicBreatherA t =
      (2 * Complex.cos t + Complex.I * Complex.sin t) /
        (2 * (Complex.cos t + 2 * Complex.I * Complex.sin t)) := by rfl

/-- Analytical linear exponent coefficient `κ(t)` of the harmonic-oscillator Gaussian breather
with initial value `κ(0) = 4` (corresponding to initial center `ν(0) = 2`). -/
noncomputable def harmonicBreatherKappa (t : ℝ) : ℂ :=
  4 / (Complex.cos t + 2 * Complex.I * Complex.sin t)

lemma harmonicBreatherKappa_def (t : ℝ) :
    harmonicBreatherKappa t = 4 / (Complex.cos t + 2 * Complex.I * Complex.sin t) := by rfl

private lemma harmonicBreatherDenom_ne_zero (t : ℝ) :
    Complex.cos t + 2 * Complex.I * Complex.sin t ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.re_ofNat,
    Complex.im_ofNat, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
    Complex.cos_ofReal_im, Complex.zero_re, Complex.add_im, Complex.mul_im,
    Complex.zero_im] at hre him
  nlinarith [Real.sin_sq_add_cos_sq t]

private lemma harmonicBreatherDenom_normSq (t : ℝ) :
    Complex.normSq (Complex.cos t + 2 * Complex.I * Complex.sin t) = 1 + 3 * Real.sin t ^ 2 := by
  have hre : (Complex.cos t + 2 * Complex.I * Complex.sin t).re = Real.cos t := by
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have him : (Complex.cos t + 2 * Complex.I * Complex.sin t).im = 2 * Real.sin t := by
    simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  rw [Complex.normSq_apply, hre, him]
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- Exact real part `(harmonicBreatherA t).re = 1 / (1 + 3 sin² t)`. -/
theorem harmonicBreatherA_re (t : ℝ) :
    (harmonicBreatherA t).re = 1 / (1 + 3 * Real.sin t ^ 2) := by
  rw [harmonicBreatherA_def, Complex.div_re, show (2 : ℂ) * (Complex.cos t +
      2 * Complex.I * Complex.sin t) = ((2 * Real.cos t : ℝ) : ℂ) +
      ((4 * Real.sin t : ℝ) : ℂ) * Complex.I from by
      apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.cos_ofReal_im,
        Complex.sin_ofReal_re, Complex.sin_ofReal_im]; ring]
  have hnum_re : (2 * Complex.cos t + Complex.I * Complex.sin t).re = 2 * Real.cos t := by
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have hnum_im : (2 * Complex.cos t + Complex.I * Complex.sin t).im = Real.sin t := by
    simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  have hden_ns : Complex.normSq (((2 * Real.cos t : ℝ) : ℂ) +
      ((4 * Real.sin t : ℝ) : ℂ) * Complex.I) = 4 * (1 + 3 * Real.sin t ^ 2) := by
    rw [Complex.normSq_add_mul_I]; nlinarith [Real.sin_sq_add_cos_sq t]
  rw [hnum_re, hnum_im, hden_ns]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one,
    zero_add]
  have hpos : (0 : ℝ) < 1 + 3 * Real.sin t ^ 2 := by positivity
  field_simp [hpos.ne']
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- The real width `(harmonicBreatherA t).re` oscillates inside `[1 / 4, 1]` for all `t : ℝ`. -/
theorem harmonicBreatherA_re_mem_Icc (t : ℝ) :
    (harmonicBreatherA t).re ∈ Set.Icc (1 / 4 : ℝ) 1 := by
  rw [harmonicBreatherA_re]
  have hs0 : 0 ≤ Real.sin t ^ 2 := sq_nonneg _
  have hs1 : Real.sin t ^ 2 ≤ 1 := Real.sin_sq_le_one t
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ (by positivity : 0 < 1 + 3 * Real.sin t ^ 2)]; linarith
  · rw [div_le_one (by positivity : 0 < 1 + 3 * Real.sin t ^ 2)]; linarith

/-- Exact center trajectory `Re(κ(t)) / (2 Re(a(t))) = 2 cos t ∈ [-2, 2]` of the
harmonic-oscillator Gaussian breather. -/
theorem harmonicBreather_center_eq (t : ℝ) :
    (harmonicBreatherKappa t).re / (2 * (harmonicBreatherA t).re) = 2 * Real.cos t ∧
      (harmonicBreatherKappa t).re / (2 * (harmonicBreatherA t).re) ∈ Set.Icc (-2 : ℝ) 2 := by
  have hkre : (harmonicBreatherKappa t).re = 4 * Real.cos t / (1 + 3 * Real.sin t ^ 2) := by
    rw [harmonicBreatherKappa_def, Complex.div_re, harmonicBreatherDenom_normSq]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have hpos : (0 : ℝ) < 1 + 3 * Real.sin t ^ 2 := by positivity
  have hcenter :
      (harmonicBreatherKappa t).re / (2 * (harmonicBreatherA t).re) = 2 * Real.cos t := by
    rw [hkre, harmonicBreatherA_re]; field_simp [hpos.ne']; ring
  exact ⟨hcenter, by
    rw [hcenter]; constructor <;> nlinarith [Real.neg_one_le_cos t, Real.cos_le_one t]⟩

/-- `harmonicBreatherA` satisfies the Riccati ODE `a'(t) = i (1 / 2 - 2 a(t)²)` with
`a(0) = 1`. -/
theorem hasDerivAt_harmonicBreatherA (t : ℝ) :
    HasDerivAt harmonicBreatherA (Complex.I * (1 / 2 - 2 * (harmonicBreatherA t) ^ 2)) t ∧
      harmonicBreatherA 0 = 1 := by
  have hcos : HasDerivAt (fun s : ℝ ↦ Complex.cos s) (-Complex.sin t) t := by
    simpa using (Complex.hasDerivAt_cos (t : ℂ)).comp_ofReal
  have hsin : HasDerivAt (fun s : ℝ ↦ Complex.sin s) (Complex.cos t) t := by
    simpa using (Complex.hasDerivAt_sin (t : ℂ)).comp_ofReal
  have hnum : HasDerivAt (fun s : ℝ ↦ 2 * Complex.cos s + Complex.I * Complex.sin s)
      (2 * (-Complex.sin t) + Complex.I * Complex.cos t) t :=
    (hcos.const_mul 2).add (hsin.const_mul Complex.I)
  have hden : HasDerivAt (fun s : ℝ ↦ 2 * (Complex.cos s + 2 * Complex.I * Complex.sin s))
      (2 * (-Complex.sin t + 2 * Complex.I * Complex.cos t)) t :=
    (hcos.add (hsin.const_mul (2 * Complex.I))).const_mul 2
  have h2d_ne : 2 * (Complex.cos t + 2 * Complex.I * Complex.sin t) ≠ 0 :=
    mul_ne_zero two_ne_zero (harmonicBreatherDenom_ne_zero t)
  have hid : (2 * (-Complex.sin t) + Complex.I * Complex.cos t) *
        (2 * (Complex.cos t + 2 * Complex.I * Complex.sin t)) -
      (2 * Complex.cos t + Complex.I * Complex.sin t) *
        (2 * (-Complex.sin t + 2 * Complex.I * Complex.cos t)) =
      Complex.I * ((1 / 2 : ℂ) * (2 * (Complex.cos t + 2 * Complex.I * Complex.sin t)) ^ 2 -
        2 * (2 * Complex.cos t + Complex.I * Complex.sin t) ^ 2) := by
    ring_nf
    rw [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]
    ring
  have hdiv := hnum.div hden h2d_ne
  refine ⟨hdiv.congr_deriv ?_, by simp [harmonicBreatherA_def]⟩
  rw [harmonicBreatherA_def]
  have hquot : Complex.I * (1 / 2 - 2 * ((2 * Complex.cos t + Complex.I * Complex.sin t) /
        (2 * (Complex.cos t + 2 * Complex.I * Complex.sin t))) ^ 2) =
      (Complex.I * ((1 / 2 : ℂ) * (2 * (Complex.cos t + 2 * Complex.I * Complex.sin t)) ^ 2 -
        2 * (2 * Complex.cos t + Complex.I * Complex.sin t) ^ 2)) /
      (2 * (Complex.cos t + 2 * Complex.I * Complex.sin t)) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 h2d_ne)]
    calc Complex.I * (1 / 2 - 2 * ((2 * Complex.cos t + Complex.I * Complex.sin t) /
            (2 * (Complex.cos t + 2 * Complex.I * Complex.sin t))) ^ 2) *
          (2 * (Complex.cos t + 2 * Complex.I * Complex.sin t)) ^ 2
        = Complex.I * ((1 / 2 : ℂ) * (2 * (Complex.cos t + 2 * Complex.I * Complex.sin t)) ^ 2 -
            2 * (((2 * Complex.cos t + Complex.I * Complex.sin t) /
              (2 * (Complex.cos t + 2 * Complex.I * Complex.sin t))) *
              (2 * (Complex.cos t + 2 * Complex.I * Complex.sin t))) ^ 2) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ h2d_ne]
  rw [hquot, ← hid]

/-- `harmonicBreatherKappa` satisfies `κ'(t) = -2 i a(t) κ(t)` with `κ(0) = 4`. -/
theorem hasDerivAt_harmonicBreatherKappa (t : ℝ) :
    HasDerivAt harmonicBreatherKappa
        (-2 * Complex.I * harmonicBreatherA t * harmonicBreatherKappa t) t ∧
      harmonicBreatherKappa 0 = 4 := by
  have hcos : HasDerivAt (fun s : ℝ ↦ Complex.cos s) (-Complex.sin t) t := by
    simpa using (Complex.hasDerivAt_cos (t : ℂ)).comp_ofReal
  have hsin : HasDerivAt (fun s : ℝ ↦ Complex.sin s) (Complex.cos t) t := by
    simpa using (Complex.hasDerivAt_sin (t : ℂ)).comp_ofReal
  have hden : HasDerivAt (fun s : ℝ ↦ Complex.cos s + 2 * Complex.I * Complex.sin s)
      (-Complex.sin t + 2 * Complex.I * Complex.cos t) t :=
    hcos.add (hsin.const_mul (2 * Complex.I))
  have hdiv := (hasDerivAt_const t (4 : ℂ)).div hden (harmonicBreatherDenom_ne_zero t)
  refine ⟨hdiv.congr_deriv ?_, by simp [harmonicBreatherKappa_def]⟩
  have hid : 0 * (Complex.cos t + 2 * Complex.I * Complex.sin t) -
      4 * (-Complex.sin t + 2 * Complex.I * Complex.cos t) =
      -4 * Complex.I * (2 * Complex.cos t + Complex.I * Complex.sin t) := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [harmonicBreatherA_def, harmonicBreatherKappa_def]
  change (0 * (Complex.cos t + 2 * Complex.I * Complex.sin t) -
      4 * (-Complex.sin t + 2 * Complex.I * Complex.cos t)) /
      (Complex.cos t + 2 * Complex.I * Complex.sin t) ^ 2 = _
  rw [hid]; field_simp [harmonicBreatherDenom_ne_zero t]

/-- Exact harmonic-oscillator energy identity for the shifted Gaussian `C * exp (-(x - 2)²)`:
its expectation energy equals `21 / 8 = 2.625` times its squared `L²` norm. -/
theorem harmonicOscillator_shiftedGaussian_energy (C : ℂ) :
    ∫ x : ℝ, star (centerGaussian 1 2 C x) *
        (-(1 / 2 : ℂ) * deriv (deriv (centerGaussian 1 2 C)) x +
          harmonicPotentialC x * centerGaussian 1 2 C x) =
      ((21 / 8 : ℝ) : ℂ) * ∫ x : ℝ, star (centerGaussian 1 2 C x) * centerGaussian 1 2 C x := by
  by_cases hC : C = 0
  · subst hC; simp [centerGaussian_def]
  · have hcg : ∀ y : ℝ, centerGaussian 1 2 C y =
        Complex.paramGaussian 1 4 (-4 + Complex.log C) y := fun y ↦ by
      rw [← paramGaussian_centerToMomentParam 1 2 hC y, centerToMomentParam_def]; ring_nf
    have hfun_eq : centerGaussian 1 2 C =
        fun y : ℝ ↦ Complex.paramGaussian 1 4 (-4 + Complex.log C) y := funext hcg
    have hprod_eq (x : ℝ) : star (centerGaussian 1 2 C x) * centerGaussian 1 2 C x =
        Complex.paramGaussian 2 8 (-8 + star (Complex.log C) + Complex.log C) x := by
      rw [hcg x, Complex.star_paramGaussian, Complex.paramGaussian_mul_paramGaussian]
      congr 1 <;> simp <;> ring
    have hpt (x : ℝ) : star (centerGaussian 1 2 C x) *
        (-(1 / 2 : ℂ) * deriv (deriv (centerGaussian 1 2 C)) x +
          harmonicPotentialC x * centerGaussian 1 2 C x) =
        ((-3 / 2 : ℂ) * (x : ℂ) ^ 2 + 8 * (x : ℂ) - 7) *
          Complex.paramGaussian 2 8 (-8 + star (Complex.log C) + Complex.log C) x := by
      have hpt0 : star (Complex.paramGaussian 1 4 (-4 + Complex.log C) x) *
          (-(1 / 2 : ℂ) * ((-2 * 1 + (-2 * 1 * (x : ℂ) + 4) ^ 2) *
            Complex.paramGaussian 1 4 (-4 + Complex.log C) x) +
            ((1 / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2 *
              Complex.paramGaussian 1 4 (-4 + Complex.log C) x) =
          ((-3 / 2 : ℂ) * (x : ℂ) ^ 2 + 8 * (x : ℂ) - 7) *
            (star (Complex.paramGaussian 1 4 (-4 + Complex.log C) x) *
              Complex.paramGaussian 1 4 (-4 + Complex.log C) x) := by push_cast; ring
      have hss : star (Complex.paramGaussian 1 4 (-4 + Complex.log C) x) *
            Complex.paramGaussian 1 4 (-4 + Complex.log C) x =
          star (centerGaussian 1 2 C x) * centerGaussian 1 2 C x := by simp only [hcg x]
      rw [hfun_eq, deriv_deriv_paramGaussian_space, harmonicPotentialC_def]
      dsimp only; rw [hpt0, hss, hprod_eq x]
    simp_rw [hpt, hprod_eq]
    let γ₀ : ℂ := -8 + star (Complex.log C) + Complex.log C
    have ha2 : (0 : ℝ) < (2 : ℂ).re := by norm_num
    have hint0 : Integrable (fun x : ℝ ↦ (-7 : ℂ) * ((x : ℂ) ^ 0 *
        Complex.paramGaussian 2 8 γ₀ x)) volume :=
      (Complex.integrable_pow_mul_paramGaussian ha2 8 γ₀ 0).const_mul _
    have hint1 : Integrable (fun x : ℝ ↦ (8 : ℂ) * ((x : ℂ) ^ 1 *
        Complex.paramGaussian 2 8 γ₀ x)) volume :=
      (Complex.integrable_pow_mul_paramGaussian ha2 8 γ₀ 1).const_mul _
    have hint2 : Integrable (fun x : ℝ ↦ (-3 / 2 : ℂ) * ((x : ℂ) ^ 2 *
        Complex.paramGaussian 2 8 γ₀ x)) volume :=
      (Complex.integrable_pow_mul_paramGaussian ha2 8 γ₀ 2).const_mul _
    have hsplit : (fun x : ℝ ↦ ((-3 / 2 : ℂ) * (x : ℂ) ^ 2 + 8 * (x : ℂ) - 7) *
        Complex.paramGaussian 2 8 γ₀ x) = fun x : ℝ ↦
        ((-3 / 2 : ℂ) * ((x : ℂ) ^ 2 * Complex.paramGaussian 2 8 γ₀ x) +
          (8 : ℂ) * ((x : ℂ) ^ 1 * Complex.paramGaussian 2 8 γ₀ x)) +
        (-7 : ℂ) * ((x : ℂ) ^ 0 * Complex.paramGaussian 2 8 γ₀ x) := by ext x; ring
    have hint12 : Integrable (fun x : ℝ ↦
        (-3 / 2 : ℂ) * ((x : ℂ) ^ 2 * Complex.paramGaussian 2 8 γ₀ x) +
        (8 : ℂ) * ((x : ℂ) ^ 1 * Complex.paramGaussian 2 8 γ₀ x)) volume := hint2.add hint1
    have hadd1 : (∫ x : ℝ, ((-3 / 2 : ℂ) * ((x : ℂ) ^ 2 * Complex.paramGaussian 2 8 γ₀ x) +
        (8 : ℂ) * ((x : ℂ) ^ 1 * Complex.paramGaussian 2 8 γ₀ x)) +
        (-7 : ℂ) * ((x : ℂ) ^ 0 * Complex.paramGaussian 2 8 γ₀ x)) =
        (∫ x : ℝ, (-3 / 2 : ℂ) * ((x : ℂ) ^ 2 * Complex.paramGaussian 2 8 γ₀ x) +
          (8 : ℂ) * ((x : ℂ) ^ 1 * Complex.paramGaussian 2 8 γ₀ x)) +
        ∫ x : ℝ, (-7 : ℂ) * ((x : ℂ) ^ 0 * Complex.paramGaussian 2 8 γ₀ x) :=
      integral_add hint12 hint0
    have hadd2 : (∫ x : ℝ, (-3 / 2 : ℂ) * ((x : ℂ) ^ 2 * Complex.paramGaussian 2 8 γ₀ x) +
        (8 : ℂ) * ((x : ℂ) ^ 1 * Complex.paramGaussian 2 8 γ₀ x)) =
        (∫ x : ℝ, (-3 / 2 : ℂ) * ((x : ℂ) ^ 2 * Complex.paramGaussian 2 8 γ₀ x)) +
        ∫ x : ℝ, (8 : ℂ) * ((x : ℂ) ^ 1 * Complex.paramGaussian 2 8 γ₀ x) :=
      integral_add hint2 hint1
    rw [hsplit, hadd1, hadd2, integral_const_mul, integral_const_mul, integral_const_mul,
      ← Complex.gaussianMoment_def, ← Complex.gaussianMoment_def, ← Complex.gaussianMoment_def]
    have hg0 : Complex.gaussianMoment 0 2 8 γ₀ = ∫ x : ℝ, Complex.paramGaussian 2 8 γ₀ x := by
      rw [Complex.gaussianMoment_def]; simp
    have hsqrt2 : (2 : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := fun h ↦ by
      have := Complex.cpow_half_re_pos ha2
      rw [h, Complex.zero_re] at this; exact lt_irrefl 0 this
    have hs2 : ((2 : ℂ) ^ (1 / 2 : ℂ)) ^ 2 = 2 := by
      rw [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0), ← Complex.exp_nat_mul,
        show (2 : ℕ) * (Complex.log 2 * (1 / 2 : ℂ)) = Complex.log 2 by push_cast; ring,
        Complex.exp_log (by norm_num : (2 : ℂ) ≠ 0)]
    have hg1 : Complex.gaussianMoment 1 2 8 γ₀ = 2 * Complex.gaussianMoment 0 2 8 γ₀ := by
      rw [Complex.gaussianMoment_eq_complexScaledHermite ha2 8 γ₀ 1,
        Polynomial.complexScaledHermite_one]
      simp only [map_mul, map_ofNat, aeval_X, pow_one]
      field_simp [hsqrt2]; rw [hs2]; ring
    have hg2 : Complex.gaussianMoment 2 2 8 γ₀ =
        (17 / 4 : ℂ) * Complex.gaussianMoment 0 2 8 γ₀ := by
      rw [Complex.gaussianMoment_eq_complexScaledHermite ha2 8 γ₀ 2,
        Polynomial.complexScaledHermite_two]
      simp only [map_add, map_mul, map_ofNat, map_pow, aeval_X]
      field_simp [hsqrt2]
      rw [show ((2 : ℂ) ^ (1 / 2 : ℂ)) ^ 4 = (((2 : ℂ) ^ (1 / 2 : ℂ)) ^ 2) ^ 2 by ring, hs2]
      ring
    rw [hg1, hg2, hg0]; push_cast; ring

/-- Coherently shifted `n`-th Hermite wave packet evolving under the 1D harmonic oscillator with
classical center `X(t) = X₀ cos t` and momentum `-X₀ sin t`. -/
noncomputable def shiftedHermiteWavePacket (n : ℕ) (X₀ t x : ℝ) : ℂ :=
  (TauCeti.hermiteFunction n (x - X₀ * Real.cos t) : ℂ) *
    Complex.exp (-Complex.I *
      ((((n : ℝ) + 1 / 2) * t + X₀ * Real.sin t * x -
        (1 / 4 : ℝ) * X₀ ^ 2 * Real.sin (2 * t) : ℝ) : ℂ))

lemma shiftedHermiteWavePacket_def (n : ℕ) (X₀ t x : ℝ) :
    shiftedHermiteWavePacket n X₀ t x =
      (TauCeti.hermiteFunction n (x - X₀ * Real.cos t) : ℂ) *
        Complex.exp (-Complex.I *
          ((((n : ℝ) + 1 / 2) * t + X₀ * Real.sin t * x -
            (1 / 4 : ℝ) * X₀ ^ 2 * Real.sin (2 * t) : ℝ) : ℂ)) := by rfl

/-- Initial condition at `t = 0`: `shiftedHermiteWavePacket n X₀ 0 x` equals the shifted `n`-th
Hermite eigenstate `TauCeti.hermiteFunction n (x - X₀)`. -/
@[simp, grind =] theorem shiftedHermiteWavePacket_zero (n : ℕ) (X₀ x : ℝ) :
    shiftedHermiteWavePacket n X₀ 0 x = (TauCeti.hermiteFunction n (x - X₀) : ℂ) := by
  simp [shiftedHermiteWavePacket_def]

/-- Rigid-shift probability density identity for `shiftedHermiteWavePacket`: at every time `t`,
`‖shiftedHermiteWavePacket n X₀ t x‖ ^ 2` equals `(hermiteFunction n (x - X₀ cos t)) ^ 2` with
center displacement `X₀ cos t ∈ [-|X₀|, |X₀|]`. -/
theorem norm_sq_shiftedHermiteWavePacket (n : ℕ) (X₀ t x : ℝ) :
    ‖shiftedHermiteWavePacket n X₀ t x‖ ^ 2 =
        (TauCeti.hermiteFunction n (x - X₀ * Real.cos t)) ^ 2 ∧
      ‖shiftedHermiteWavePacket n X₀ t x‖ ^ 2 =
        ‖shiftedHermiteWavePacket n X₀ 0 (x - X₀ * Real.cos t + X₀)‖ ^ 2 ∧
      X₀ * Real.cos t ∈ Set.Icc (-|X₀|) |X₀| := by
  have hnorm_exp (r : ℝ) : ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
    rw [Complex.norm_exp, show (-Complex.I * (r : ℂ)).re = 0 by simp, Real.exp_zero]
  have hsq : ‖shiftedHermiteWavePacket n X₀ t x‖ ^ 2 =
      (TauCeti.hermiteFunction n (x - X₀ * Real.cos t)) ^ 2 := by
    rw [shiftedHermiteWavePacket_def, norm_mul, hnorm_exp, mul_one, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  have hsq0 : ‖shiftedHermiteWavePacket n X₀ 0 (x - X₀ * Real.cos t + X₀)‖ ^ 2 =
      (TauCeti.hermiteFunction n (x - X₀ * Real.cos t)) ^ 2 := by
    rw [shiftedHermiteWavePacket_zero, add_sub_cancel_right, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  have hmem : X₀ * Real.cos t ∈ Set.Icc (-|X₀|) |X₀| := by
    rw [Set.mem_Icc, ← abs_le, abs_mul]
    calc |X₀| * |Real.cos t| ≤ |X₀| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) (abs_nonneg X₀)
      _ = |X₀| := mul_one _
  exact ⟨hsq, hsq.trans hsq0.symm, hmem⟩

private noncomputable def shiftedHermitePhase (n : ℕ) (X₀ t x : ℝ) : ℝ :=
  ((n : ℝ) + 1 / 2) * t + X₀ * Real.sin t * x - (1 / 4 : ℝ) * X₀ ^ 2 * Real.sin (2 * t)

private lemma hasDerivAt_hermite_shift_space (n : ℕ) (X₀ t x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (TauCeti.hermiteFunction n (y - X₀ * Real.cos t) : ℂ))
      ((deriv (TauCeti.hermiteFunction n) (x - X₀ * Real.cos t) : ℝ) : ℂ) x := by
  have hu : HasDerivAt (fun y : ℝ ↦ y - X₀ * Real.cos t) 1 x :=
    (hasDerivAt_id x).sub_const (X₀ * Real.cos t)
  have hφR : HasDerivAt (fun y : ℝ ↦ TauCeti.hermiteFunction n (y - X₀ * Real.cos t))
      (deriv (TauCeti.hermiteFunction n) (x - X₀ * Real.cos t)) x :=
    (((TauCeti.hasDerivAt_hermiteFunction n
      (x - X₀ * Real.cos t)).differentiableAt.hasDerivAt).comp x hu).congr_deriv (mul_one _)
  exact hφR.ofReal_comp

private lemma hasDerivAt_exp_shiftedHermitePhase_space (n : ℕ) (X₀ t x : ℝ) :
    HasDerivAt
      (fun y : ℝ ↦ Complex.exp (-Complex.I * (shiftedHermitePhase n X₀ t y : ℂ)))
      ((-Complex.I * ((X₀ * Real.sin t : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (shiftedHermitePhase n X₀ t x : ℂ))) x := by
  have hθR : HasDerivAt (fun y : ℝ ↦ shiftedHermitePhase n X₀ t y) (X₀ * Real.sin t) x := by
    dsimp only [shiftedHermitePhase]
    exact ((((hasDerivAt_id x).const_mul (X₀ * Real.sin t)).const_add
      (((n : ℝ) + 1 / 2) * t)).sub_const
      ((1 / 4 : ℝ) * X₀ ^ 2 * Real.sin (2 * t))).congr_deriv (by ring)
  exact ((hθR.ofReal_comp.const_mul (-Complex.I)).cexp).congr_deriv (by push_cast; ring)

private lemma hasDerivAt_shiftedHermiteWavePacket_space (n : ℕ) (X₀ t x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ shiftedHermiteWavePacket n X₀ t y)
      ((((deriv (TauCeti.hermiteFunction n) (x - X₀ * Real.cos t) : ℝ) : ℂ) -
          Complex.I * ((X₀ * Real.sin t : ℝ) : ℂ) *
            (TauCeti.hermiteFunction n (x - X₀ * Real.cos t) : ℂ)) *
        Complex.exp (-Complex.I * (shiftedHermitePhase n X₀ t x : ℂ))) x :=
  ((hasDerivAt_hermite_shift_space n X₀ t x).mul
    (hasDerivAt_exp_shiftedHermitePhase_space n X₀ t x)).congr_deriv (by ring)

private lemma deriv_deriv_shiftedHermiteWavePacket_space (n : ℕ) (X₀ t x : ℝ) :
    deriv (deriv (fun y : ℝ ↦ shiftedHermiteWavePacket n X₀ t y)) x =
      (((((x - X₀ * Real.cos t) ^ 2 - (2 * (n : ℝ) + 1)) *
            TauCeti.hermiteFunction n (x - X₀ * Real.cos t) : ℝ) : ℂ) -
          2 * Complex.I * ((X₀ * Real.sin t : ℝ) : ℂ) *
            ((deriv (TauCeti.hermiteFunction n) (x - X₀ * Real.cos t) : ℝ) : ℂ) -
          ((X₀ * Real.sin t : ℝ) : ℂ) ^ 2 *
            (TauCeti.hermiteFunction n (x - X₀ * Real.cos t) : ℂ)) *
        Complex.exp (-Complex.I * (shiftedHermitePhase n X₀ t x : ℂ)) := by
  have hd1 : deriv (fun y : ℝ ↦ shiftedHermiteWavePacket n X₀ t y) = fun y : ℝ ↦
      ((((deriv (TauCeti.hermiteFunction n) (y - X₀ * Real.cos t) : ℝ) : ℂ) -
          Complex.I * ((X₀ * Real.sin t : ℝ) : ℂ) *
            (TauCeti.hermiteFunction n (y - X₀ * Real.cos t) : ℂ)) *
        Complex.exp (-Complex.I * (shiftedHermitePhase n X₀ t y : ℂ))) :=
    funext fun y ↦ (hasDerivAt_shiftedHermiteWavePacket_space n X₀ t y).deriv
  have hu : HasDerivAt (fun y : ℝ ↦ y - X₀ * Real.cos t) 1 x :=
    (hasDerivAt_id x).sub_const (X₀ * Real.cos t)
  have hφ2R : HasDerivAt (fun y : ℝ ↦ deriv (TauCeti.hermiteFunction n) (y - X₀ * Real.cos t))
      (((x - X₀ * Real.cos t) ^ 2 - (2 * (n : ℝ) + 1)) *
        TauCeti.hermiteFunction n (x - X₀ * Real.cos t)) x := by
    have h0 := (TauCeti.hasDerivAt_deriv_hermiteFunction n (x - X₀ * Real.cos t)).comp x hu
    exact h0.congr_deriv (mul_one _)
  have hpre := hφ2R.ofReal_comp.sub
    ((hasDerivAt_hermite_shift_space n X₀ t x).const_mul
      (Complex.I * ((X₀ * Real.sin t : ℝ) : ℂ)))
  have hprod := hpre.mul (hasDerivAt_exp_shiftedHermitePhase_space n X₀ t x)
  change HasDerivAt (fun y : ℝ ↦
    (((deriv (TauCeti.hermiteFunction n) (y - X₀ * Real.cos t) : ℝ) : ℂ) -
        Complex.I * ((X₀ * Real.sin t : ℝ) : ℂ) *
          (TauCeti.hermiteFunction n (y - X₀ * Real.cos t) : ℂ)) *
      Complex.exp (-Complex.I * (shiftedHermitePhase n X₀ t y : ℂ))) _ x at hprod
  rw [hd1, hprod.deriv]
  dsimp only [Pi.sub_apply]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Exact Schrödinger PDE satisfied by the coherently shifted `n`-th Hermite wave packet
`shiftedHermiteWavePacket n X₀` in the 1D harmonic oscillator potential `V(x) = x² / 2`. -/
theorem schrodinger_shiftedHermiteWavePacket_pde (n : ℕ) (X₀ t x : ℝ) :
    Complex.I * deriv (fun s ↦ shiftedHermiteWavePacket n X₀ s x) t =
      -(1 / 2 : ℂ) * deriv (deriv (fun y ↦ shiftedHermiteWavePacket n X₀ t y)) x +
        harmonicPotentialC x * shiftedHermiteWavePacket n X₀ t x := by
  have hu_t : HasDerivAt (fun s : ℝ ↦ x - X₀ * Real.cos s) (X₀ * Real.sin t) t :=
    ((hasDerivAt_const t x).sub ((Real.hasDerivAt_cos t).const_mul X₀)).congr_deriv (by ring)
  have hφ_tR : HasDerivAt (fun s : ℝ ↦ TauCeti.hermiteFunction n (x - X₀ * Real.cos s))
      (deriv (TauCeti.hermiteFunction n) (x - X₀ * Real.cos t) * (X₀ * Real.sin t)) t :=
    ((TauCeti.hasDerivAt_hermiteFunction n
      (x - X₀ * Real.cos t)).differentiableAt.hasDerivAt).comp t hu_t
  have hφ_tC : HasDerivAt (fun s : ℝ ↦ (TauCeti.hermiteFunction n (x - X₀ * Real.cos s) : ℂ))
      (((deriv (TauCeti.hermiteFunction n) (x - X₀ * Real.cos t) : ℝ) : ℂ) *
        ((X₀ * Real.sin t : ℝ) : ℂ)) t :=
    (hφ_tR.ofReal_comp).congr_deriv (Complex.ofReal_mul _ _)
  have hsin2 : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * s)) (Real.cos (2 * t) * 2) t :=
    (Real.hasDerivAt_sin (2 * t)).comp t
      (((hasDerivAt_id t).const_mul (2 : ℝ)).congr_deriv (mul_one (2 : ℝ)))
  have hθ_tR : HasDerivAt (fun s : ℝ ↦ shiftedHermitePhase n X₀ s x)
      (((n : ℝ) + 1 / 2) + X₀ * Real.cos t * x - (1 / 2 : ℝ) * X₀ ^ 2 * Real.cos (2 * t)) t := by
    dsimp only [shiftedHermitePhase]
    have h1 : HasDerivAt (fun s : ℝ ↦ ((n : ℝ) + 1 / 2) * s) ((n : ℝ) + 1 / 2) t :=
      ((hasDerivAt_id t).const_mul ((n : ℝ) + 1 / 2)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ X₀ * Real.sin s * x) (X₀ * Real.cos t * x) t :=
      (((Real.hasDerivAt_sin t).const_mul X₀).mul_const x).congr_deriv (by ring)
    have h3 : HasDerivAt (fun s : ℝ ↦ (1 / 4 : ℝ) * X₀ ^ 2 * Real.sin (2 * s))
        ((1 / 2 : ℝ) * X₀ ^ 2 * Real.cos (2 * t)) t :=
      (hsin2.const_mul ((1 / 4 : ℝ) * X₀ ^ 2)).congr_deriv (by ring)
    exact (h1.add h2).sub h3
  have hexp_t : HasDerivAt
      (fun s : ℝ ↦ Complex.exp (-Complex.I * (shiftedHermitePhase n X₀ s x : ℂ)))
      ((-Complex.I * ((((n : ℝ) + 1 / 2) + X₀ * Real.cos t * x -
          (1 / 2 : ℝ) * X₀ ^ 2 * Real.cos (2 * t) : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (shiftedHermitePhase n X₀ t x : ℂ))) t :=
    ((hθ_tR.ofReal_comp.const_mul (-Complex.I)).cexp).congr_deriv (by push_cast; ring)
  have hprod_t := hφ_tC.mul hexp_t
  change HasDerivAt (fun s : ℝ ↦ shiftedHermiteWavePacket n X₀ s x) _ t at hprod_t
  rw [hprod_t.deriv, deriv_deriv_shiftedHermiteWavePacket_space, harmonicPotentialC_def]
  change _ = _ + ((1 / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2 *
    ((TauCeti.hermiteFunction n (x - X₀ * Real.cos t) : ℂ) *
      Complex.exp (-Complex.I * (shiftedHermitePhase n X₀ t x : ℂ)))
  rw [Real.cos_two_mul']
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Specialization of `schrodinger_shiftedHermiteWavePacket_pde` to the shifted second excited
Hermite wave packet (`n = 2`, initial shift `X₀ = 1`). -/
theorem schrodinger_shiftedSecondExcited_pde (t x : ℝ) :
    Complex.I * deriv (fun s ↦ shiftedHermiteWavePacket 2 1 s x) t =
      -(1 / 2 : ℂ) * deriv (deriv (fun y ↦ shiftedHermiteWavePacket 2 1 t y)) x +
        harmonicPotentialC x * shiftedHermiteWavePacket 2 1 t x :=
  schrodinger_shiftedHermiteWavePacket_pde 2 1 t x

end HarmonicOscillator

/-! ### 2. Double-Well and Hyperbolic Cosine Benchmark Potentials -/

section DoubleWellAndCosh

/-- Quartic double-well potential `V(x) = α₄ x⁴ + α₂ x²`. -/
noncomputable def doubleWellPotential (α₂ α₄ x : ℝ) : ℝ := α₄ * x ^ 4 + α₂ * x ^ 2

lemma doubleWellPotential_def (α₂ α₄ x : ℝ) :
    doubleWellPotential α₂ α₄ x = α₄ * x ^ 4 + α₂ * x ^ 2 := by rfl

/-- Benchmark double-well potential `V(x) = (1 / 64) x⁴ - (1 / 8) x²` (`α₂ = -1 / 8`,
`α₄ = α₂² = 1 / 64`). -/
noncomputable def stdDoubleWell (x : ℝ) : ℝ := doubleWellPotential (-1 / 8) (1 / 64) x

lemma stdDoubleWell_def (x : ℝ) :
    stdDoubleWell x = (1 / 64 : ℝ) * x ^ 4 + (-1 / 8 : ℝ) * x ^ 2 := by rfl

/-- Completing-the-square identity `stdDoubleWell x = (1 / 64) (x² - 4)² - 1 / 4`. -/
theorem stdDoubleWell_eq_sq_sub (x : ℝ) :
    stdDoubleWell x = (1 / 64 : ℝ) * (x ^ 2 - 4) ^ 2 - 1 / 4 := by
  rw [stdDoubleWell_def]; ring

/-- Global lower bound `-1 / 4 ≤ stdDoubleWell x` attained at the well minima `x = ±2`, with local
barrier value `stdDoubleWell 0 = 0`. -/
theorem stdDoubleWell_ge (x : ℝ) :
    -1 / 4 ≤ stdDoubleWell x ∧ stdDoubleWell 2 = -1 / 4 ∧ stdDoubleWell (-2) = -1 / 4 ∧
      stdDoubleWell 0 = 0 := by
  rw [stdDoubleWell_eq_sq_sub]
  refine ⟨by nlinarith [sq_nonneg (x ^ 2 - 4)], by norm_num [stdDoubleWell_def],
    by norm_num [stdDoubleWell_def], by norm_num [stdDoubleWell_def]⟩

/-- The critical points of `stdDoubleWell` are precisely `0`, `2`, and `-2`. -/
theorem deriv_stdDoubleWell_eq_zero_iff (x : ℝ) :
    deriv stdDoubleWell x = 0 ↔ x = 0 ∨ x = 2 ∨ x = -2 := by
  have h1 : ∀ y : ℝ, deriv stdDoubleWell y = (1 / 16 : ℝ) * y * (y ^ 2 - 4) := fun y ↦ by
    have hx := hasDerivAt_id' y
    have hd := ((hx.fun_pow 4).const_mul (1 / 64 : ℝ)).add ((hx.fun_pow 2).const_mul (-1 / 8 : ℝ))
    exact hd.deriv.trans (by ring)
  rw [h1 x]
  constructor
  · intro h
    have hfac : x * (x - 2) * (x + 2) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h2
    · rcases mul_eq_zero.mp h0 with rfl | hsub
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (sub_eq_zero.mp hsub))
    · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h2))
  · rintro (rfl | rfl | rfl) <;> norm_num

/-- Second derivative values of `stdDoubleWell` at its critical points: `-1 / 4` at the central
barrier `0` and `1 / 2` at the symmetric minima `±2`. -/
theorem deriv2_stdDoubleWell_critical :
    deriv (deriv stdDoubleWell) 0 = -1 / 4 ∧
      deriv (deriv stdDoubleWell) 2 = 1 / 2 ∧ deriv (deriv stdDoubleWell) (-2) = 1 / 2 := by
  have h1 : deriv stdDoubleWell = fun y : ℝ ↦ (1 / 16 : ℝ) * y ^ 3 - (1 / 4 : ℝ) * y := by
    ext y
    have hx := hasDerivAt_id' y
    have hd := ((hx.fun_pow 4).const_mul (1 / 64 : ℝ)).add ((hx.fun_pow 2).const_mul (-1 / 8 : ℝ))
    exact hd.deriv.trans (by ring)
  have h2 (y : ℝ) : deriv (deriv stdDoubleWell) y = (3 / 16 : ℝ) * y ^ 2 - 1 / 4 := by
    rw [h1]
    have hx := hasDerivAt_id' y
    exact (((hx.fun_pow 3).const_mul (1 / 16 : ℝ)).sub (hx.const_mul (1 / 4 : ℝ))).deriv.trans
      (by ring)
  exact ⟨by rw [h2 0]; norm_num, by rw [h2 2]; norm_num, by rw [h2 (-2)]; norm_num⟩

/-- Non-polynomial hyperbolic cosine benchmark potential `V(x) = cosh x - 1`. -/
noncomputable def coshPotential (x : ℝ) : ℝ := Real.cosh x - 1

lemma coshPotential_def (x : ℝ) : coshPotential x = Real.cosh x - 1 := by rfl

/-- Nonnegativity of `coshPotential x = cosh x - 1` for all `x : ℝ`. -/
theorem coshPotential_nonneg (x : ℝ) : 0 ≤ coshPotential x := by
  rw [coshPotential_def]
  linarith [Real.one_le_cosh x]

/-- `coshPotential x` vanishes if and only if `x = 0`. -/
theorem coshPotential_eq_zero_iff (x : ℝ) : coshPotential x = 0 ↔ x = 0 := by
  rw [coshPotential_def, sub_eq_zero]
  constructor
  · intro h
    rw [Real.cosh_eq, show Real.exp (-x) = (Real.exp x)⁻¹ from Real.exp_neg x] at h
    have hexp_pos : 0 < Real.exp x := Real.exp_pos x
    have hsq : (Real.exp x - 1) ^ 2 = 0 := by field_simp [hexp_pos.ne'] at h; linarith
    have hexp1 : Real.exp x = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    rw [← Real.log_exp x, hexp1, Real.log_one]
  · rintro rfl; simp

/-- `coshPotential` agrees with `harmonicPotential` through third-order derivatives at `x = 0` and
departs at fourth order (`d⁴/dx⁴ coshPotential 0 = 1 ≠ 0 = d⁴/dx⁴ harmonicPotential 0`). -/
theorem coshPotential_taylor_matches_harmonic :
    coshPotential 0 = harmonicPotential 0 ∧
      deriv coshPotential 0 = deriv harmonicPotential 0 ∧
      iteratedDeriv 2 coshPotential 0 = iteratedDeriv 2 harmonicPotential 0 ∧
      iteratedDeriv 3 coshPotential 0 = iteratedDeriv 3 harmonicPotential 0 ∧
      iteratedDeriv 4 coshPotential 0 = 1 ∧ iteratedDeriv 4 harmonicPotential 0 = 0 := by
  have hd_cosh : deriv coshPotential = Real.sinh := funext fun y ↦ by
    rw [show coshPotential = fun z ↦ Real.cosh z - 1 from funext coshPotential_def]
    exact ((Real.hasDerivAt_cosh y).sub_const 1).deriv
  have hd2_cosh : deriv Real.sinh = Real.cosh := funext fun y ↦ (Real.hasDerivAt_sinh y).deriv
  have hd_harm : deriv harmonicPotential = fun y : ℝ ↦ y := funext fun y ↦ by
    rw [show harmonicPotential = fun z ↦ (1 / 2 : ℝ) * z ^ 2 from funext harmonicPotential_def]
    exact (((hasDerivAt_id' y).fun_pow 2).const_mul (1 / 2 : ℝ)).deriv.trans (by ring)
  have hd2_harm : deriv (fun y : ℝ ↦ y) = fun _ : ℝ ↦ (1 : ℝ) := deriv_id''
  refine ⟨by simp [coshPotential_def, harmonicPotential_def],
    by rw [hd_cosh, hd_harm]; simp,
    by simp only [iteratedDeriv_succ, iteratedDeriv_zero, hd_cosh, hd2_cosh, hd_harm, hd2_harm]
       simp,
    by simp only [iteratedDeriv_succ, iteratedDeriv_zero, hd_cosh, hd2_cosh, hd_harm, hd2_harm,
        deriv_const']; simp,
    by simp only [iteratedDeriv_succ, iteratedDeriv_zero, hd_cosh, hd2_cosh]; simp,
    by simp only [iteratedDeriv_succ, iteratedDeriv_zero, hd_harm, hd2_harm, deriv_const']⟩

end DoubleWellAndCosh

/-! ### 3. Quantitative Validation Metrics and 10-Point Gauss--Hermite Exactness -/

section QuantitativeMetrics

/-- Deviation `|‖u‖ - 1|` of the norm of a state `u` from unit normalization. -/
noncomputable def normDeviation {H : Type*} [SeminormedAddCommGroup H] (u : H) : ℝ := |‖u‖ - 1|

lemma normDeviation_def {H : Type*} [SeminormedAddCommGroup H] (u : H) :
    normDeviation u = |‖u‖ - 1| := by rfl

lemma normDeviation_nonneg {H : Type*} [SeminormedAddCommGroup H] (u : H) :
    0 ≤ normDeviation u := abs_nonneg _

@[simp, grind =] lemma normDeviation_eq_zero_iff {H : Type*} [SeminormedAddCommGroup H] (u : H) :
    normDeviation u = 0 ↔ ‖u‖ = 1 := by
  rw [normDeviation_def, abs_eq_zero, sub_eq_zero]

/-- Relative energy deviation `|E / E₀ - 1|` with respect to reference energy `E₀`. -/
noncomputable def energyDeviation (E₀ E : ℝ) : ℝ := |E / E₀ - 1|

lemma energyDeviation_def (E₀ E : ℝ) : energyDeviation E₀ E = |E / E₀ - 1| := by rfl

lemma energyDeviation_nonneg (E₀ E : ℝ) : 0 ≤ energyDeviation E₀ E := abs_nonneg _

lemma energyDeviation_eq_zero_iff {E₀ : ℝ} (hE₀ : E₀ ≠ 0) (E : ℝ) :
    energyDeviation E₀ E = 0 ↔ E = E₀ := by
  rw [energyDeviation_def, abs_eq_zero, sub_eq_zero, div_eq_one_iff_eq hE₀]

/-- Maximal value `max_{k : Fin N} m k` of a step-indexed validation metric over `N` steps
(defaulting to `0` when `N = 0`). -/
noncomputable def maxStepMetric (N : ℕ) (m : Fin N → ℝ) : ℝ :=
  if h : 0 < N then Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ m else 0

lemma maxStepMetric_def (N : ℕ) (m : Fin N → ℝ) :
    maxStepMetric N m =
      if h : 0 < N then Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ m else 0 := by rfl

@[simp, grind =] lemma maxStepMetric_zero (m : Fin 0 → ℝ) : maxStepMetric 0 m = 0 := by
  simp [maxStepMetric_def]

lemma le_maxStepMetric {N : ℕ} (m : Fin N → ℝ) (k : Fin N) : m k ≤ maxStepMetric N m := by
  have hN : 0 < N := Fin.pos k
  simp only [maxStepMetric_def, hN, ↓reduceDIte]
  exact Finset.le_sup' m (Finset.mem_univ k)

/-- Arithmetic mean `(1 / N) * ∑ k : Fin N, m k` of a step-indexed validation metric over `N`
time steps. -/
noncomputable def avgStepMetric (N : ℕ) (m : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ k : Fin N, m k

lemma avgStepMetric_def (N : ℕ) (m : Fin N → ℝ) :
    avgStepMetric N m = (1 / (N : ℝ)) * ∑ k : Fin N, m k := by rfl

@[simp, grind =] lemma avgStepMetric_zero (m : Fin 0 → ℝ) : avgStepMetric 0 m = 0 := by
  simp [avgStepMetric_def]

/-- For every `0 < N`, the step-averaged validation metric is bounded above by the step-maximal
validation metric. -/
theorem avgStepMetric_le_maxStepMetric {N : ℕ} (hN : 0 < N) (m : Fin N → ℝ) :
    avgStepMetric N m ≤ maxStepMetric N m := by
  rw [avgStepMetric_def]
  have hsum : ∑ k : Fin N, m k ≤ (N : ℝ) * maxStepMetric N m := by
    calc ∑ k : Fin N, m k ≤ ∑ _k : Fin N, maxStepMetric N m :=
          Finset.sum_le_sum fun k _ ↦ le_maxStepMetric m k
      _ = (N : ℝ) * maxStepMetric N m := by simp
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  calc (1 / (N : ℝ)) * ∑ k : Fin N, m k
      ≤ (1 / (N : ℝ)) * ((N : ℝ) * maxStepMetric N m) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = maxStepMetric N m := by field_simp [hN_pos.ne']

/-- Exact bridge between `maxStepMetric` applied to the squared step residual cost
`residualCost (r k) (θ (k + 1))` and the square of `maxResidualNorm r θ N`. -/
theorem maxStepMetric_residualCost_eq_sq_maxResidualNorm {P H : Type*} [SeminormedAddCommGroup H]
    (r : ℕ → P → H) (θ : ℕ → P) (N : ℕ) :
    maxStepMetric N (fun k : Fin N ↦ residualCost (r k) (θ (k + 1))) =
      (maxResidualNorm r θ N) ^ 2 := by
  rcases eq_or_lt_of_le (Nat.zero_le N) with rfl | hN
  · simp
  · apply le_antisymm
    · simp only [maxStepMetric_def, hN, ↓reduceDIte]
      refine Finset.sup'_le _ _ fun k _ ↦ ?_
      rw [residualCost_apply]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_maxResidualNorm r θ k.isLt) 2
    · rw [maxResidualNorm_of_ne_zero r θ hN.ne']
      have hsup_nonneg : 0 ≤ (Finset.range N).sup'
          (Finset.nonempty_range_iff.mpr hN.ne') (fun k ↦ ‖r k (θ (k + 1))‖) := by
        rw [← maxResidualNorm_of_ne_zero r θ hN.ne']
        exact maxResidualNorm_nonneg r θ N
      have hmax_nonneg :
          0 ≤ maxStepMetric N (fun k : Fin N ↦ residualCost (r k) (θ (k + 1))) :=
        (residualCost_nonneg (r 0) (θ 1)).trans
          (le_maxStepMetric (fun k : Fin N ↦ residualCost (r k) (θ (k + 1))) ⟨0, hN⟩)
      rw [← Real.le_sqrt hsup_nonneg hmax_nonneg]
      refine Finset.sup'_le _ _ fun k hk ↦ ?_
      have hklt : k < N := Finset.mem_range.mp hk
      have hle := le_maxStepMetric (fun j : Fin N ↦ residualCost (r j) (θ (j + 1))) ⟨k, hklt⟩
      simpa [residualCost_apply, Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hle

/-- The square root of the maximal step residual cost equals `maxResidualNorm r θ N`. -/
theorem sqrt_maxStepMetric_residualCost {P H : Type*} [SeminormedAddCommGroup H]
    (r : ℕ → P → H) (θ : ℕ → P) (N : ℕ) :
    Real.sqrt (maxStepMetric N (fun k : Fin N ↦ residualCost (r k) (θ (k + 1)))) =
      maxResidualNorm r θ N := by
  rw [maxStepMetric_residualCost_eq_sq_maxResidualNorm,
    Real.sqrt_sq (maxResidualNorm_nonneg r θ N)]

/-- The step-averaged squared residual cost is bounded above by `(maxResidualNorm r θ N) ^ 2` for
`0 < N`. -/
theorem avgStepMetric_residualCost_le_sq_maxResidualNorm {P H : Type*} [SeminormedAddCommGroup H]
    (r : ℕ → P → H) (θ : ℕ → P) {N : ℕ} (hN : 0 < N) :
    avgStepMetric N (fun k : Fin N ↦ residualCost (r k) (θ (k + 1))) ≤
      (maxResidualNorm r θ N) ^ 2 :=
  (avgStepMetric_le_maxStepMetric hN _).trans
    (maxStepMetric_residualCost_eq_sq_maxResidualNorm r θ N).le

/-- Exactness of `10`-node Gauss--Hermite quadrature (standard, real shifted/scaled, and complex
shifted/scaled) for polynomials of degree at most `19`. -/
theorem gaussHermite_ten_exact_of_natDegree_le_19 :
    (∀ {p : ℝ[X]}, p.natDegree ≤ 19 → Quadrature.physicistsGaussHermiteEval 10 (fun x ↦ p.eval x) =
      ∫ x : ℝ, p.eval x * Real.exp (-x ^ 2)) ∧
    (∀ {a : ℝ}, 0 < a → ∀ (κ γ : ℝ) {p : ℝ[X]}, p.natDegree ≤ 19 →
      Quadrature.physicistsGaussHermiteShiftedEval 10 a κ γ (fun x ↦ p.eval x) =
        ∫ x : ℝ, p.eval x * Real.exp (-a * x ^ 2 + κ * x + γ)) ∧
    (∀ {a : ℂ}, 0 < a.re → ∀ (κ γ : ℂ) {p : ℂ[X]}, p.natDegree ≤ 19 →
      gaussHermiteShiftedEvalC 10 a κ γ (fun z ↦ p.eval z) =
        gaussianIntegral a κ γ (fun x : ℝ ↦ p.eval (x : ℂ))) :=
  ⟨fun {_} hp ↦
      Quadrature.physicistsGaussHermiteEval_eq_integral_of_natDegree_le (by norm_num) (by omega),
   fun {_} ha κ γ {p} hp ↦
      Quadrature.physicistsGaussHermiteShiftedEval_eq_integral_of_degree_lt ha κ γ 10
        (lt_of_le_of_lt Polynomial.degree_le_natDegree
          (by exact_mod_cast (by omega : p.natDegree < 2 * 10))),
   fun {_} ha κ γ {p} hp ↦ gaussHermiteShiftedEvalC_eq_integral_of_degree_lt ha
     (lt_of_le_of_lt Polynomial.degree_le_natDegree
       (by exact_mod_cast (by omega : p.natDegree < 2 * 10)))⟩

end QuantitativeMetrics

end Papers.arxiv_2607_15086
