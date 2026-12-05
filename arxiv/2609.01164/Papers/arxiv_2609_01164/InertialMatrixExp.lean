module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Ditlevsen, Peter Ditlevsen, "Early
   Warning Signals Can Vanish or Amplify: Dimensionality in Complex Systems", arXiv:2609.01164,
   https://arxiv.org/abs/2609.01164. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.DampedOscillation
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Second-Order Langevin Invariant Density, Linearized Drift, and Matrix Exponential

Formalization of Section 3 Part I of Susanne Ditlevsen and Peter Ditlevsen, *Early Warning Signals
Can Vanish or Amplify: Dimensionality in Complex Systems* (`arXiv:2609.01164v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Gibbs–Boltzmann invariant density**: `gibbsBoltzmannDensity`, `kramersFPAdjoint`,
  `kramersFPAdjoint_gibbsBoltzmannDensity`, `velocityMarginalPDF_eq_gaussianPDFReal`,
  `gibbsBoltzmannDensity_eq_mul_gaussianPDFReal`, `indepFun_position_velocity`,
  `variance_velocity_prod`.
* **Linearized drift & spectrum**: `inertialDriftMat`, `inertialNoiseVec`,
  `inertialDiscriminant`, `charpoly_inertialDriftMat`, `inertialEigenvaluePlus`,
  `inertialEigenvalueMinus`, `inertialEigenvalues_re_neg_of_pos`, `focus_to_node_transition`,
  `tendsto_dampedRoot1_nhdsWithin_zero`, `tendsto_dampedRoot2_nhdsWithin_zero`.
* **Matrix exponential**: `exp_smul_eq_of_hasDerivAt`, `exp_inertialDriftMat_complex_of_vieta`,
  `exp_inertialDriftMat_complex_diag_of_vieta`, `exp_inertialDriftMat_complex`,
  `exp_inertialDriftMat_complex_apply`, `exp_inertialDriftMat_underdamped`,
  `exp_inertialDriftMat_underdamped_apply`, `exp_inertialDriftMat_overdamped`,
  `exp_inertialDriftMat_overdamped_apply`, `exp_inertialDriftMat_critical`,
  `exp_inertialDriftMat_critical_apply`, `exp_inertialDriftMat_zero_alpha`.

## Source correspondence

* `main.tex` lines 380–418: Gibbs–Boltzmann density, Kramers–Fokker–Planck
  stationarity, Gaussian velocity marginal, and coordinate independence.
* `main.tex` lines 421–444: drift
  matrix, characteristic polynomial, eigenvalues, focus-to-node transition, and tipping limits.
* `main.tex` lines 463–475 and 488–517: matrix diagonalization and exact closed-form matrix
  exponential across complex, underdamped, overdamped, and critically damped regimes.

## Formalization Notes

* In `main.tex` lines 510–511 (overdamped hyperbolic matrix exponential for $D > 0$), the two
  off-diagonal entries have swapped signs: $(1,2)$ prints $-\frac{2}{\sqrt{D}}\sinh(\dots)$ instead
  of $+\frac{2}{\sqrt{D}}\sinh(\dots)$, and $(2,1)$ prints $+\frac{2\alpha}{\sqrt{D}}\sinh(\dots)$
  instead of $-\frac{2\alpha}{\sqrt{D}}\sinh(\dots)$. `exp_inertialDriftMat_overdamped` proves the
  corrected signs matching $\left.\frac{d}{d\Delta}\right|_{\Delta=0} e^{A\Delta} = A$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_01164

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-! ### 1. Gibbs–Boltzmann Invariant Density and Kramers–Fokker–Planck Stationarity -/

section GibbsBoltzmann

/-- Unnormalized Gibbs–Boltzmann stationary density
$C \exp(-(2\eta / \sigma^2) U(x)) \exp(-(\eta / \sigma^2) v^2)$. -/
def gibbsBoltzmannDensity (U : ℝ → ℝ) (eta sigma C x v : ℝ) : ℝ :=
  C * Real.exp (-(2 * eta / sigma ^ 2) * U x) * Real.exp (-(eta / sigma ^ 2) * v ^ 2)

theorem gibbsBoltzmannDensity_def : gibbsBoltzmannDensity = fun U eta sigma C x v ↦
    C * Real.exp (-(2 * eta / sigma ^ 2) * U x) * Real.exp (-(eta / sigma ^ 2) * v ^ 2) := rfl

@[simp, grind =]
theorem gibbsBoltzmannDensity_apply (U : ℝ → ℝ) (eta sigma C x v : ℝ) :
    gibbsBoltzmannDensity U eta sigma C x v =
      C * Real.exp (-(2 * eta / sigma ^ 2) * U x) * Real.exp (-(eta / sigma ^ 2) * v ^ 2) := rfl

/-- Kramers–Fokker–Planck adjoint differential operator acting on a bivariate density `p(x, v)`. -/
def kramersFPAdjoint (U : ℝ → ℝ) (eta sigma : ℝ) (p : ℝ → ℝ → ℝ) (x v : ℝ) : ℝ :=
  -deriv (fun y ↦ v * p y v) x - deriv (fun w ↦ (-eta * w - deriv U x) * p x w) v +
    (1 / 2 : ℝ) * sigma ^ 2 * deriv (deriv (fun w ↦ p x w)) v

theorem kramersFPAdjoint_def : kramersFPAdjoint = fun U eta sigma p x v ↦
    -deriv (fun y ↦ v * p y v) x - deriv (fun w ↦ (-eta * w - deriv U x) * p x w) v +
      (1 / 2 : ℝ) * sigma ^ 2 * deriv (deriv (fun w ↦ p x w)) v := rfl

@[simp, grind =]
theorem kramersFPAdjoint_apply (U : ℝ → ℝ) (eta sigma : ℝ) (p : ℝ → ℝ → ℝ) (x v : ℝ) :
    kramersFPAdjoint U eta sigma p x v =
      -deriv (fun y ↦ v * p y v) x - deriv (fun w ↦ (-eta * w - deriv U x) * p x w) v +
        (1 / 2 : ℝ) * sigma ^ 2 * deriv (deriv (fun w ↦ p x w)) v := rfl

/-- Exact Kramers–Fokker–Planck stationarity for any differentiable potential `U` and
`sigma ≠ 0`. -/
theorem kramersFPAdjoint_gibbsBoltzmannDensity {U : ℝ → ℝ} (hU : Differentiable ℝ U)
    (eta sigma C x v : ℝ) (hsigma : sigma ≠ 0) :
    kramersFPAdjoint U eta sigma (gibbsBoltzmannDensity U eta sigma C) x v = 0 := by
  let a := -(2 * eta / sigma ^ 2); let b := -(eta / sigma ^ 2)
  let A := C * Real.exp (a * U x); let B : ℝ → ℝ := fun w ↦ Real.exp (b * w ^ 2)
  have hB (w : ℝ) : HasDerivAt B (2 * b * w * B w) w :=
    (((hasDerivAt_pow 2 w).const_mul b).exp).congr_deriv (by simp [B]; ring)
  have hdx : HasDerivAt (fun y ↦ v * gibbsBoltzmannDensity U eta sigma C y v)
      (a * v * deriv U x * (A * B v)) x :=
    (((((hU x).hasDerivAt.const_mul a).exp.const_mul C).mul_const (B v)).const_mul
      v).congr_deriv (by dsimp only [A, B, a]; ring)
  have hdv_p (w : ℝ) : HasDerivAt (fun u ↦ gibbsBoltzmannDensity U eta sigma C x u)
      (2 * b * A * (w * B w)) w := ((hB w).const_mul A).congr_deriv (by dsimp only [A]; ring)
  have hd2 : HasDerivAt (deriv (fun u ↦ gibbsBoltzmannDensity U eta sigma C x u))
      ((2 * b + 4 * b ^ 2 * v ^ 2) * (A * B v)) v := by
    rw [show deriv (fun u ↦ gibbsBoltzmannDensity U eta sigma C x u) =
        fun w ↦ 2 * b * A * (w * B w) from funext fun w ↦ (hdv_p w).deriv]
    exact (((hasDerivAt_id' v).fun_mul (hB v)).const_mul (2 * b * A)).congr_deriv (by ring)
  have hdv_flux : HasDerivAt
      (fun w ↦ (-eta * w - deriv U x) * gibbsBoltzmannDensity U eta sigma C x w)
      ((-eta + (-eta * v - deriv U x) * (2 * b * v)) * (A * B v)) v :=
    ((by simpa using ((hasDerivAt_id' v).const_mul (-eta)).sub_const (deriv U x) :
      HasDerivAt (fun w ↦ -eta * w - deriv U x) (-eta) v).fun_mul (hdv_p v)).congr_deriv
      (by dsimp only [A, B, gibbsBoltzmannDensity_apply]; ring)
  rw [kramersFPAdjoint_apply, hdx.deriv, hdv_flux.deriv, hd2.deriv]
  dsimp only [a, b, A, B]; field_simp [hsigma]; ring

/-- Normalized velocity marginal PDF equals the centered Gaussian PDF of variance
$\sigma^2 / (2\eta)$ for `0 < eta` and `sigma ≠ 0`. -/
theorem velocityMarginalPDF_eq_gaussianPDFReal {eta sigma : ℝ} (heta : 0 < eta)
    (hsigma : sigma ≠ 0) (v : ℝ) :
    Real.sqrt (eta / (Real.pi * sigma ^ 2)) * Real.exp (-(eta / sigma ^ 2) * v ^ 2) =
      gaussianPDFReal 0 (Real.toNNReal (sigma ^ 2 / (2 * eta))) v := by
  rw [gaussianPDFReal_def]; dsimp only; rw [sub_zero, Real.coe_toNNReal _ (by positivity)]
  congr 1
  · rw [← Real.sqrt_inv]; congr 1; field_simp [heta.ne', hsigma]
  · congr 1; field_simp [heta.ne', hsigma]

/-- Factorization of `gibbsBoltzmannDensity` into position weight and centered Gaussian velocity
PDF for `0 < eta` and `sigma ≠ 0`. -/
theorem gibbsBoltzmannDensity_eq_mul_gaussianPDFReal (U : ℝ → ℝ) {eta sigma : ℝ}
    (heta : 0 < eta) (hsigma : sigma ≠ 0) (C_X x v : ℝ) :
    gibbsBoltzmannDensity U eta sigma (C_X * Real.sqrt (eta / (Real.pi * sigma ^ 2))) x v =
      (C_X * Real.exp (-(2 * eta / sigma ^ 2) * U x)) *
        gaussianPDFReal 0 (Real.toNNReal (sigma ^ 2 / (2 * eta))) v := by
  rw [gibbsBoltzmannDensity_apply, ← velocityMarginalPDF_eq_gaussianPDFReal heta hsigma v]; ring

/-- Under the steady-state product probability measure, position `Prod.fst` and velocity
`Prod.snd` are independent. -/
theorem indepFun_position_velocity (μ_X : Measure ℝ) [IsProbabilityMeasure μ_X] (eta sigma : ℝ) :
    IndepFun Prod.fst Prod.snd
      (μ_X.prod (gaussianReal 0 (Real.toNNReal (sigma ^ 2 / (2 * eta))))) :=
  indepFun_prod measurable_id measurable_id

/-- Under the steady-state product probability measure, velocity `Prod.snd` has variance
$\sigma^2 / (2\eta)$ for `0 < eta`. -/
theorem variance_velocity_prod (μ_X : Measure ℝ) [IsProbabilityMeasure μ_X]
    {eta : ℝ} (heta : 0 < eta) (sigma : ℝ) :
    variance Prod.snd (μ_X.prod (gaussianReal 0 (Real.toNNReal (sigma ^ 2 / (2 * eta))))) =
      sigma ^ 2 / (2 * eta) := by
  rw [← variance_id_map measurable_snd.aemeasurable, Measure.map_snd_prod, measure_univ,
    one_smul, variance_id_gaussianReal, Real.coe_toNNReal _ (by positivity)]

end GibbsBoltzmann

/-! ### 2. Linearized Drift Matrix, Eigenvalues, and Focus-to-Node Transition -/

section LinearizedDrift

/-- Linearized $2 \times 2$ drift matrix
$\begin{bmatrix} 0 & 1 \\ -\alpha & -\eta \end{bmatrix}$. -/
def inertialDriftMat (alpha eta : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -alpha else -eta)

theorem inertialDriftMat_def : inertialDriftMat = fun alpha eta : ℝ ↦ Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -alpha else -eta) := rfl

@[simp, grind =]
theorem inertialDriftMat_apply (alpha eta : ℝ) (i j : Fin 2) : inertialDriftMat alpha eta i j =
    if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -alpha else -eta) := rfl

/-- Diffusion column vector $(0, \sigma)^\top$ of the linearized second-order Langevin system. -/
def inertialNoiseVec (sigma : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 0 else sigma

theorem inertialNoiseVec_def : inertialNoiseVec = fun sigma : ℝ ↦
    Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then 0 else sigma := rfl

@[simp, grind =]
theorem inertialNoiseVec_apply (sigma : ℝ) (i : Fin 2) (j : Fin 1) :
    inertialNoiseVec sigma i j = if i = 0 then 0 else sigma := rfl

/-- Discriminant $D = \eta^2 - 4\alpha$ governing the focus-to-node transition. -/
def inertialDiscriminant (alpha eta : ℝ) : ℝ := eta ^ 2 - 4 * alpha

theorem inertialDiscriminant_def :
    inertialDiscriminant = fun alpha eta : ℝ ↦ eta ^ 2 - 4 * alpha := rfl

@[simp, grind =]
theorem inertialDiscriminant_apply (alpha eta : ℝ) :
    inertialDiscriminant alpha eta = eta ^ 2 - 4 * alpha := rfl

/-- Link between `inertialDiscriminant alpha eta` and `ODE.dampedDiscriminant eta alpha`. -/
theorem inertialDiscriminant_eq_dampedDiscriminant (alpha eta : ℝ) :
    inertialDiscriminant alpha eta = ODE.dampedDiscriminant eta alpha := rfl

/-- Characteristic polynomial of `inertialDriftMat alpha eta`: $X^2 + \eta X + \alpha$. -/
theorem charpoly_inertialDriftMat (alpha eta : ℝ) :
    (inertialDriftMat alpha eta).charpoly =
      Polynomial.X ^ 2 + Polynomial.C eta * Polynomial.X + Polynomial.C alpha := by
  rw [Matrix.charpoly, Matrix.det_fin_two]; simp; ring

/-- First canonical complex eigenvalue $e_1$ of `inertialDriftMat alpha eta`. -/
def inertialEigenvaluePlus (alpha eta : ℝ) : ℂ :=
  if 0 ≤ inertialDiscriminant alpha eta then (ODE.dampedRoot1 eta alpha : ℂ)
  else ODE.dampedComplexRootPlus eta alpha

theorem inertialEigenvaluePlus_def : inertialEigenvaluePlus = fun alpha eta : ℝ ↦
    if 0 ≤ inertialDiscriminant alpha eta then (ODE.dampedRoot1 eta alpha : ℂ)
    else ODE.dampedComplexRootPlus eta alpha := rfl

/-- Second canonical complex eigenvalue $e_2$ of `inertialDriftMat alpha eta`. -/
def inertialEigenvalueMinus (alpha eta : ℝ) : ℂ :=
  if 0 ≤ inertialDiscriminant alpha eta then (ODE.dampedRoot2 eta alpha : ℂ)
  else ODE.dampedComplexRootMinus eta alpha

theorem inertialEigenvalueMinus_def : inertialEigenvalueMinus = fun alpha eta : ℝ ↦
    if 0 ≤ inertialDiscriminant alpha eta then (ODE.dampedRoot2 eta alpha : ℂ)
    else ODE.dampedComplexRootMinus eta alpha := rfl

private lemma eigPlus_nonneg {a c : ℝ} (h : 0 ≤ inertialDiscriminant a c) :
    inertialEigenvaluePlus a c = (ODE.dampedRoot1 c a : ℂ) := ite_eq_left h
private lemma eigMinus_nonneg {a c : ℝ} (h : 0 ≤ inertialDiscriminant a c) :
    inertialEigenvalueMinus a c = (ODE.dampedRoot2 c a : ℂ) := ite_eq_left h
private lemma eigPlus_neg {a c : ℝ} (h : inertialDiscriminant a c < 0) :
    inertialEigenvaluePlus a c = ODE.dampedComplexRootPlus c a := ite_eq_right (not_le_of_gt h)
private lemma eigMinus_neg {a c : ℝ} (h : inertialDiscriminant a c < 0) :
    inertialEigenvalueMinus a c = ODE.dampedComplexRootMinus c a := ite_eq_right (not_le_of_gt h)

/-- Vieta sum $e_1 + e_2 = -\eta$ for the canonical eigenvalues of `inertialDriftMat`. -/
theorem inertialEigenvaluePlus_add_minus (alpha eta : ℝ) :
    inertialEigenvaluePlus alpha eta + inertialEigenvalueMinus alpha eta = -(eta : ℂ) := by
  by_cases hD : 0 ≤ inertialDiscriminant alpha eta
  · rw [eigPlus_nonneg hD, eigMinus_nonneg hD, ← Complex.ofReal_add,
      ODE.dampedRoot1_add_dampedRoot2, Complex.ofReal_neg]
  · rw [eigPlus_neg (lt_of_not_ge hD), eigMinus_neg (lt_of_not_ge hD),
      ODE.dampedComplexRootPlus_add_minus]

/-- Vieta product $e_1 e_2 = \alpha$ for the canonical eigenvalues of `inertialDriftMat`. -/
theorem inertialEigenvaluePlus_mul_minus (alpha eta : ℝ) :
    inertialEigenvaluePlus alpha eta * inertialEigenvalueMinus alpha eta = (alpha : ℂ) := by
  by_cases hD : 0 ≤ inertialDiscriminant alpha eta
  · rw [eigPlus_nonneg hD, eigMinus_nonneg hD, ← Complex.ofReal_mul,
      ODE.dampedRoot1_mul_dampedRoot2 (by simpa [inertialDiscriminant_apply] using hD)]
  · rw [eigPlus_neg (lt_of_not_ge hD), eigMinus_neg (lt_of_not_ge hD),
      ODE.dampedComplexRootPlus_mul_minus
        (by simpa [inertialDiscriminant_apply] using (lt_of_not_ge hD).le)]

/-- Distinctness of the canonical eigenvalues whenever `inertialDiscriminant alpha eta ≠ 0`. -/
theorem inertialEigenvaluePlus_ne_minus {alpha eta : ℝ}
    (hD : inertialDiscriminant alpha eta ≠ 0) :
    inertialEigenvaluePlus alpha eta ≠ inertialEigenvalueMinus alpha eta := by
  rcases lt_or_gt_of_ne hD with hneg | hpos
  · rw [eigPlus_neg hneg, eigMinus_neg hneg]
    have hlt : eta ^ 2 < 4 * alpha := by simpa [inertialDiscriminant_apply] using hneg
    exact fun heq ↦ by linarith [congrArg Complex.im heq, ODE.dampedComplexRootPlus_im_pos hlt,
      ODE.dampedComplexRootMinus_im_neg hlt]
  · rw [eigPlus_nonneg hpos.le, eigMinus_nonneg hpos.le]
    have hlt : 4 * alpha < eta ^ 2 := by simpa [inertialDiscriminant_apply] using hpos
    exact fun heq ↦ (ODE.dampedRoot2_lt_dampedRoot1_of_gt hlt).ne' (Complex.ofReal_inj.mp heq)

/-- Both canonical eigenvalues annihilate the characteristic polynomial of `inertialDriftMat`. -/
theorem aeval_charpoly_inertialEigenvalues (alpha eta : ℝ) :
    Polynomial.aeval (inertialEigenvaluePlus alpha eta)
        (inertialDriftMat alpha eta).charpoly = 0 ∧
      Polynomial.aeval (inertialEigenvalueMinus alpha eta)
        (inertialDriftMat alpha eta).charpoly = 0 := by
  rw [charpoly_inertialDriftMat]
  simp only [map_add, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
    Complex.coe_algebraMap]
  have hfac (z : ℂ) : z ^ 2 + (eta : ℂ) * z + (alpha : ℂ) =
      (z - inertialEigenvaluePlus alpha eta) * (z - inertialEigenvalueMinus alpha eta) := by
    linear_combination z * inertialEigenvaluePlus_add_minus alpha eta -
      inertialEigenvaluePlus_mul_minus alpha eta
  constructor <;> rw [hfac] <;> simp

/-- Linear stability for `0 < eta` and `0 < alpha`: all eigenvalues have negative real part. -/
theorem inertialEigenvalues_re_neg_of_pos {alpha eta : ℝ} (halpha : 0 < alpha) (heta : 0 < eta) :
    (inertialEigenvaluePlus alpha eta).re < 0 ∧ (inertialEigenvalueMinus alpha eta).re < 0 ∧
      ODE.dampedRoot1 eta alpha < 0 ∧ ODE.dampedRoot2 eta alpha < 0 ∧
      (ODE.dampedComplexRootPlus eta alpha).re = -eta / 2 ∧
      (ODE.dampedComplexRootPlus eta alpha).re < 0 := by
  have hr1 := ODE.dampedRoot1_neg_of_pos heta halpha
  have hr2 := ODE.dampedRoot2_neg_of_pos heta alpha
  have hre : (ODE.dampedComplexRootPlus eta alpha).re = -eta / 2 := rfl
  have hre_neg : (ODE.dampedComplexRootPlus eta alpha).re < 0 := by linarith
  refine ⟨?_, ?_, hr1, hr2, hre, hre_neg⟩
  · by_cases hD : 0 ≤ inertialDiscriminant alpha eta
    · simpa [eigPlus_nonneg hD] using hr1
    · simpa [eigPlus_neg (lt_of_not_ge hD)] using hre_neg
  · by_cases hD : 0 ≤ inertialDiscriminant alpha eta
    · simpa [eigMinus_nonneg hD] using hr2
    · simpa [eigMinus_neg (lt_of_not_ge hD)] using hre_neg

/-- Focus-to-node spectral transition across `inertialDiscriminant alpha eta = 0`: complex
conjugate oscillatory roots for $D < 0$ vs. real node roots for $D \ge 0$. -/
theorem focus_to_node_transition (alpha eta : ℝ) :
    (inertialDiscriminant alpha eta < 0 →
      0 < (ODE.dampedComplexRootPlus eta alpha).im ∧
        (ODE.dampedComplexRootMinus eta alpha).im < 0 ∧
        starRingEnd ℂ (ODE.dampedComplexRootPlus eta alpha) =
          ODE.dampedComplexRootMinus eta alpha) ∧
    (0 ≤ inertialDiscriminant alpha eta →
      (inertialEigenvaluePlus alpha eta).im = 0 ∧
        (inertialEigenvalueMinus alpha eta).im = 0 ∧
        (inertialDriftMat alpha eta).charpoly =
          (Polynomial.X - Polynomial.C (ODE.dampedRoot1 eta alpha)) *
            (Polynomial.X - Polynomial.C (ODE.dampedRoot2 eta alpha))) := by
  refine ⟨fun hneg ↦ ?_, fun hnonneg ↦ ?_⟩
  · have hlt : eta ^ 2 < 4 * alpha := by simpa [inertialDiscriminant_apply] using hneg
    exact ⟨ODE.dampedComplexRootPlus_im_pos hlt, ODE.dampedComplexRootMinus_im_neg hlt,
      ODE.conj_dampedComplexRootPlus eta alpha⟩
  · have hle : 4 * alpha ≤ eta ^ 2 := by simpa [inertialDiscriminant_apply] using hnonneg
    refine ⟨by simp [eigPlus_nonneg hnonneg], by simp [eigMinus_nonneg hnonneg], ?_⟩
    rw [charpoly_inertialDriftMat]
    calc Polynomial.X ^ 2 + Polynomial.C eta * Polynomial.X + Polynomial.C alpha
        = Polynomial.X ^ 2 -
            Polynomial.C (ODE.dampedRoot1 eta alpha + ODE.dampedRoot2 eta alpha) * Polynomial.X +
            Polynomial.C (ODE.dampedRoot1 eta alpha * ODE.dampedRoot2 eta alpha) := by
          rw [ODE.dampedRoot1_add_dampedRoot2, ODE.dampedRoot1_mul_dampedRoot2 hle, map_neg,
            neg_mul, sub_neg_eq_add]
      _ = (Polynomial.X - Polynomial.C (ODE.dampedRoot1 eta alpha)) *
            (Polynomial.X - Polynomial.C (ODE.dampedRoot2 eta alpha)) := by
          simp only [map_add, map_mul]; ring

/-- Saddle-node bifurcation limit $\alpha \downarrow 0$: `ODE.dampedRoot1 eta alpha → 0` for
`0 < eta`. -/
theorem tendsto_dampedRoot1_nhdsWithin_zero {eta : ℝ} (heta : 0 < eta) :
    Tendsto (fun alpha ↦ ODE.dampedRoot1 eta alpha) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have hcont : Continuous (fun alpha : ℝ ↦ (-eta + Real.sqrt (eta ^ 2 - 4 * alpha)) / 2) :=
    (continuous_const.add
      ((continuous_const.sub (continuous_const.mul continuous_id)).sqrt)).div_const 2
  have h0 : (-eta + Real.sqrt (eta ^ 2 - 4 * 0)) / 2 = 0 := by
    rw [mul_zero, sub_zero, Real.sqrt_sq heta.le]; ring
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  rw [h0] at hlim
  simpa only [ODE.dampedRoot1_apply] using hlim

/-- Fast-mode limit at tipping: `ODE.dampedRoot2 eta alpha → -eta` as $\alpha \downarrow 0$
for `0 < eta`. -/
theorem tendsto_dampedRoot2_nhdsWithin_zero {eta : ℝ} (heta : 0 < eta) :
    Tendsto (fun alpha ↦ ODE.dampedRoot2 eta alpha) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (-eta)) := by
  have hcont : Continuous (fun alpha : ℝ ↦ (-eta - Real.sqrt (eta ^ 2 - 4 * alpha)) / 2) :=
    (continuous_const.sub
      ((continuous_const.sub (continuous_const.mul continuous_id)).sqrt)).div_const 2
  have h0 : (-eta - Real.sqrt (eta ^ 2 - 4 * 0)) / 2 = -eta := by
    rw [mul_zero, sub_zero, Real.sqrt_sq heta.le]; ring
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  rw [h0] at hlim
  simpa only [ODE.dampedRoot2_apply] using hlim

end LinearizedDrift

/-! ### 3. Matrix Exponential ODE Uniqueness and Exact Closed-Form Expressions -/

section MatrixExponential

private lemma fin2_one_ne_zero : ((1 : Fin 2) = 0) = False := by decide

private lemma forall_fin2_fin2 {P : Fin 2 → Fin 2 → Prop}
    (h00 : P 0 0) (h01 : P 0 1) (h10 : P 1 0) (h11 : P 1 1) : ∀ i j, P i j := by
  rw [Fin.forall_fin_two]
  exact ⟨Fin.forall_fin_two.2 ⟨h00, h01⟩, Fin.forall_fin_two.2 ⟨h10, h11⟩⟩

private lemma ext_fin2 {α : Type*} {A B : Matrix (Fin 2) (Fin 2) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j; exact forall_fin2_fin2 (P := fun i j ↦ A i j = B i j) h00 h01 h10 h11 i j

/-- Matrix ODE uniqueness on $2 \times 2$ matrices over `𝕜` (`ℝ` or `ℂ`): if `M 0 = 1` and
`M` solves $M'(t) = A M(t)$ entrywise, then `NormedSpace.exp (t • A) = M t` for all `t`. -/
theorem exp_smul_eq_of_hasDerivAt {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin 2) (Fin 2) 𝕜) (M : ℝ → Matrix (Fin 2) (Fin 2) 𝕜) (hM0 : M 0 = 1)
    (hM' : ∀ t i j, HasDerivAt (fun s ↦ M s i j) ((A * M t) i j) t) (t : ℝ) :
    NormedSpace.exp (t • A) = M t := by
  open scoped Matrix.Norms.Operator in
  let E (i j : Fin 2) : Matrix (Fin 2) (Fin 2) 𝕜 :=
    Matrix.of fun p q ↦ if p = i ∧ q = j then 1 else 0
  let mulE (i j : Fin 2) : 𝕜 →L[ℝ] Matrix (Fin 2) (Fin 2) 𝕜 :=
    { toFun := fun z ↦ z • E i j, map_add' := fun x y ↦ add_smul x y (E i j),
      map_smul' := fun r x ↦ smul_assoc r x (E i j), cont := continuous_id.smul continuous_const }
  have hM (s : ℝ) : HasDerivAt M (A * M s) s := by
    have hsum (u : ℝ) : M u = ∑ i : Fin 2, ∑ j : Fin 2, mulE i j (M u i j) := by
      ext p q; fin_cases p <;> fin_cases q <;> simp [mulE, E, Fin.sum_univ_two]
    have hsum' : A * M s = ∑ i : Fin 2, ∑ j : Fin 2, mulE i j ((A * M s) i j) := by
      ext p q; fin_cases p <;> fin_cases q <;> simp [mulE, E, Fin.sum_univ_two]
    rw [hsum']; nth_rw 1 [funext hsum]
    exact HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      (mulE i j).hasFDerivAt.comp_hasDerivAt s (hM' s i j)
  let G (s : ℝ) : Matrix (Fin 2) (Fin 2) 𝕜 := NormedSpace.exp ((-s) • A) * M s
  have hG (s : ℝ) : HasDerivAt G 0 s := by
    have hexp1 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • (-A)))
        (NormedSpace.exp (s • (-A)) * (-A)) s := by
      open scoped Matrix.Norms.Operator in
      exact hasDerivAt_exp_smul_const (𝕂 := ℝ) (-A) s
    have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-u) • A))
        (-(NormedSpace.exp ((-s) • A) * A)) s := by
      simpa only [neg_smul, smul_neg, Matrix.mul_neg] using hexp1
    exact (hexp.mul (hM s)).congr_deriv (by simp [Matrix.mul_assoc])
  have hGt : NormedSpace.exp ((-t) • A) * M t = 1 :=
    (is_const_of_deriv_eq_zero (fun s ↦ (hG s).differentiableAt)
      (fun s ↦ (hG s).deriv) t 0).trans (by simp [G, hM0, NormedSpace.exp_zero])
  have hinv : NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 := by simp [neg_smul]
  calc NormedSpace.exp (t • A) = NormedSpace.exp (t • A) * (NormedSpace.exp ((-t) • A) * M t) := by
        rw [hGt, Matrix.mul_one]
    _ = (NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A)) * M t :=
        (Matrix.mul_assoc _ _ _).symm
    _ = M t := by rw [hinv, Matrix.one_mul]

private lemma exp_smul_damped_eq_of_hasDerivAt {alpha eta : ℝ}
    (B B' : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (hB0 : B 0 = 1)
    (hB' : ∀ t i j, HasDerivAt (fun s ↦ B s i j) (B' t i j) t)
    (hode : ∀ t i j, (-eta / 2) * B t i j + B' t i j = (inertialDriftMat alpha eta * B t) i j)
    (Δ : ℝ) :
    NormedSpace.exp (Δ • inertialDriftMat alpha eta) = Real.exp (-eta * Δ / 2) • B Δ := by
  let M (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Real.exp (-eta * s / 2) • B s
  refine exp_smul_eq_of_hasDerivAt (inertialDriftMat alpha eta) M (by simp [M, hB0]) ?_ Δ
  intro t i j
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-eta * s / 2))
      ((-eta / 2) * Real.exp (-eta * t / 2)) t :=
    ((((hasDerivAt_id' t).const_mul (-eta)).div_const 2).exp).congr_deriv (by ring)
  refine (hexp.fun_mul (hB' t i j)).congr_deriv ?_
  simp only [M, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, ← hode t i j]; ring

/-- Complex matrix exponential formula for any distinct Vieta eigenvalues `e₁ ≠ e₂` with
$e_1 + e_2 = -\eta$ and $e_1 e_2 = \alpha$. -/
theorem exp_inertialDriftMat_complex_of_vieta {alpha eta : ℝ} {e₁ e₂ : ℂ}
    (hne : e₁ ≠ e₂) (hsum : e₁ + e₂ = -(eta : ℂ)) (hmul : e₁ * e₂ = (alpha : ℂ)) (Δ : ℝ) :
    NormedSpace.exp (Δ • (inertialDriftMat alpha eta).map (algebraMap ℝ ℂ)) =
      (1 / (e₂ - e₁)) • Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then e₂ * Complex.exp (e₁ * Δ) - e₁ * Complex.exp (e₂ * Δ)
          else Complex.exp (e₂ * Δ) - Complex.exp (e₁ * Δ))
        else (if j = 0 then e₁ * e₂ * (Complex.exp (e₁ * Δ) - Complex.exp (e₂ * Δ))
          else e₂ * Complex.exp (e₂ * Δ) - e₁ * Complex.exp (e₁ * Δ)) := by
  let c : ℂ := 1 / (e₂ - e₁)
  let M : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun s ↦ c • Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then e₂ * Complex.exp (e₁ * s) - e₁ * Complex.exp (e₂ * s)
      else Complex.exp (e₂ * s) - Complex.exp (e₁ * s))
    else (if j = 0 then e₁ * e₂ * (Complex.exp (e₁ * s) - Complex.exp (e₂ * s))
      else e₂ * Complex.exp (e₂ * s) - e₁ * Complex.exp (e₁ * s))
  have hsub : e₂ - e₁ ≠ 0 := sub_ne_zero.2 hne.symm
  have hd (e : ℂ) (t : ℝ) :
      HasDerivAt (fun s : ℝ ↦ Complex.exp (e * s)) (e * Complex.exp (e * t)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ e * (s : ℂ)) e t := by
      simpa [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul e
    exact hlin.cexp.congr_deriv (by simp [mul_comm])
  refine exp_smul_eq_of_hasDerivAt _ M ?_ (fun t ↦ forall_fin2_fin2 ?_ ?_ ?_ ?_) Δ
  · refine ext_fin2 ?_ ?_ ?_ ?_ <;>
      simp [M, c, one_div, inv_mul_cancel₀ hsub]
  · exact ((((hd e₁ t).const_mul e₂).fun_sub ((hd e₂ t).const_mul e₁)).const_mul c).congr_deriv
      (by simp only [M, c, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.map_apply,
        inertialDriftMat_apply, Complex.coe_algebraMap, Matrix.smul_apply, smul_eq_mul,
        ite_true, ite_false, fin2_one_ne_zero, Complex.ofReal_zero, Complex.ofReal_one]
          field_simp [hsub]; ring)
  · exact (((hd e₂ t).fun_sub (hd e₁ t)).const_mul c).congr_deriv
      (by simp only [M, c, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.map_apply,
        inertialDriftMat_apply, Complex.coe_algebraMap, Matrix.smul_apply, smul_eq_mul,
        ite_true, ite_false, fin2_one_ne_zero, Complex.ofReal_zero, Complex.ofReal_one]
          field_simp [hsub]; ring)
  · exact ((((hd e₁ t).fun_sub (hd e₂ t)).const_mul (e₁ * e₂)).const_mul c).congr_deriv
      (by simp only [M, c, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.map_apply,
        inertialDriftMat_apply, Complex.coe_algebraMap, Matrix.smul_apply, smul_eq_mul,
        ite_true, ite_false, fin2_one_ne_zero, Complex.ofReal_neg, ← hmul, ← hsum]
          field_simp [hsub]; ring)
  · exact ((((hd e₂ t).const_mul e₂).fun_sub ((hd e₁ t).const_mul e₁)).const_mul c).congr_deriv
      (by simp only [M, c, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.map_apply,
        inertialDriftMat_apply, Complex.coe_algebraMap, Matrix.smul_apply, smul_eq_mul,
        ite_true, ite_false, fin2_one_ne_zero, Complex.ofReal_neg, ← hmul, ← hsum]
          field_simp [hsub]; ring)

/-- Diagonalization factorization of `exp (Δ • A)` over `ℂ` for distinct Vieta eigenvalues. -/
theorem exp_inertialDriftMat_complex_diag_of_vieta {alpha eta : ℝ} {e₁ e₂ : ℂ}
    (hne : e₁ ≠ e₂) (hsum : e₁ + e₂ = -(eta : ℂ)) (hmul : e₁ * e₂ = (alpha : ℂ)) (Δ : ℝ) :
    NormedSpace.exp (Δ • (inertialDriftMat alpha eta).map (algebraMap ℝ ℂ)) =
      (1 / (e₂ - e₁)) •
        (Matrix.of (fun i j : Fin 2 ↦ if i = 0 then 1 else if j = 0 then e₁ else e₂) *
         Matrix.diagonal (fun i : Fin 2 ↦
           if i = 0 then Complex.exp (e₁ * Δ) else Complex.exp (e₂ * Δ)) *
         Matrix.of (fun i j : Fin 2 ↦
           if i = 0 then (if j = 0 then e₂ else -1) else (if j = 0 then -e₁ else 1))) := by
  rw [exp_inertialDriftMat_complex_of_vieta hne hsum hmul Δ]; congr 1
  refine ext_fin2 ?_ ?_ ?_ ?_ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply] <;> ring

/-- Entrywise evaluation of `exp_inertialDriftMat_complex_of_vieta`. -/
theorem exp_inertialDriftMat_complex_of_vieta_apply {alpha eta : ℝ} {e₁ e₂ : ℂ}
    (hne : e₁ ≠ e₂) (hsum : e₁ + e₂ = -(eta : ℂ)) (hmul : e₁ * e₂ = (alpha : ℂ))
    (Δ : ℝ) (i j : Fin 2) :
    NormedSpace.exp (Δ • (inertialDriftMat alpha eta).map (algebraMap ℝ ℂ)) i j =
      (1 / (e₂ - e₁)) *
        if i = 0 then (if j = 0 then e₂ * Complex.exp (e₁ * Δ) - e₁ * Complex.exp (e₂ * Δ)
          else Complex.exp (e₂ * Δ) - Complex.exp (e₁ * Δ))
        else (if j = 0 then e₁ * e₂ * (Complex.exp (e₁ * Δ) - Complex.exp (e₂ * Δ))
          else e₂ * Complex.exp (e₂ * Δ) - e₁ * Complex.exp (e₁ * Δ)) := by
  rw [exp_inertialDriftMat_complex_of_vieta hne hsum hmul Δ]; rfl

/-- Closed-form complex matrix exponential whenever `inertialDiscriminant alpha eta ≠ 0`. -/
theorem exp_inertialDriftMat_complex {alpha eta : ℝ}
    (hD : inertialDiscriminant alpha eta ≠ 0) (Δ : ℝ) :
    let e₁ := inertialEigenvaluePlus alpha eta; let e₂ := inertialEigenvalueMinus alpha eta
    NormedSpace.exp (Δ • (inertialDriftMat alpha eta).map (algebraMap ℝ ℂ)) =
      (1 / (e₂ - e₁)) • Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then e₂ * Complex.exp (e₁ * Δ) - e₁ * Complex.exp (e₂ * Δ)
          else Complex.exp (e₂ * Δ) - Complex.exp (e₁ * Δ))
        else (if j = 0 then e₁ * e₂ * (Complex.exp (e₁ * Δ) - Complex.exp (e₂ * Δ))
          else e₂ * Complex.exp (e₂ * Δ) - e₁ * Complex.exp (e₁ * Δ)) :=
  exp_inertialDriftMat_complex_of_vieta (inertialEigenvaluePlus_ne_minus hD)
    (inertialEigenvaluePlus_add_minus alpha eta) (inertialEigenvaluePlus_mul_minus alpha eta) Δ

/-- Entrywise evaluation of `exp_inertialDriftMat_complex`. -/
theorem exp_inertialDriftMat_complex_apply {alpha eta : ℝ}
    (hD : inertialDiscriminant alpha eta ≠ 0) (Δ : ℝ) (i j : Fin 2) :
    let e₁ := inertialEigenvaluePlus alpha eta; let e₂ := inertialEigenvalueMinus alpha eta
    NormedSpace.exp (Δ • (inertialDriftMat alpha eta).map (algebraMap ℝ ℂ)) i j =
      (1 / (e₂ - e₁)) *
        if i = 0 then (if j = 0 then e₂ * Complex.exp (e₁ * Δ) - e₁ * Complex.exp (e₂ * Δ)
          else Complex.exp (e₂ * Δ) - Complex.exp (e₁ * Δ))
        else (if j = 0 then e₁ * e₂ * (Complex.exp (e₁ * Δ) - Complex.exp (e₂ * Δ))
          else e₂ * Complex.exp (e₂ * Δ) - e₁ * Complex.exp (e₁ * Δ)) := by
  rw [exp_inertialDriftMat_complex hD Δ]; rfl

/-- Exact matrix exponential in the underdamped regime $D = \eta^2 - 4\alpha < 0$, with angular
frequency $\omega = \sqrt{-D} / 2$. -/
theorem exp_inertialDriftMat_underdamped {alpha eta : ℝ}
    (hD : inertialDiscriminant alpha eta < 0) (Δ : ℝ) :
    let D := inertialDiscriminant alpha eta; let ω := Real.sqrt (-D) / 2
    NormedSpace.exp (Δ • inertialDriftMat alpha eta) =
      Real.exp (-eta * Δ / 2) • Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then Real.cos (ω * Δ) + (eta / Real.sqrt (-D)) * Real.sin (ω * Δ)
          else (2 / Real.sqrt (-D)) * Real.sin (ω * Δ))
        else (if j = 0 then -(2 * alpha / Real.sqrt (-D)) * Real.sin (ω * Δ)
          else Real.cos (ω * Δ) - (eta / Real.sqrt (-D)) * Real.sin (ω * Δ)) := by
  set D := inertialDiscriminant alpha eta; set sD := Real.sqrt (-D); set ω := sD / 2
  have hsD_pos : 0 < sD := Real.sqrt_pos.2 (neg_pos.2 hD)
  have hneg : -D = 4 * alpha - eta ^ 2 := by simp only [D, inertialDiscriminant_apply]; ring
  have hsq : sD ^ 2 = 4 * alpha - eta ^ 2 := by rw [← hneg]; exact Real.sq_sqrt (neg_pos.2 hD).le
  have ha : alpha = (eta ^ 2 + sD ^ 2) / 4 := by linarith
  let B : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then Real.cos (ω * t) + (eta / sD) * Real.sin (ω * t)
      else (2 / sD) * Real.sin (ω * t))
    else (if j = 0 then -(2 * alpha / sD) * Real.sin (ω * t)
      else Real.cos (ω * t) - (eta / sD) * Real.sin (ω * t))
  let B' : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then -ω * Real.sin (ω * t) + (eta / sD) * ω * Real.cos (ω * t)
      else (2 / sD) * ω * Real.cos (ω * t))
    else (if j = 0 then -(2 * alpha / sD) * ω * Real.cos (ω * t)
      else -ω * Real.sin (ω * t) - (eta / sD) * ω * Real.cos (ω * t))
  have hcos (t : ℝ) : HasDerivAt (fun s ↦ Real.cos (ω * s)) (-ω * Real.sin (ω * t)) t :=
    (((hasDerivAt_id' t).const_mul ω).cos).congr_deriv (by ring)
  have hsin (t : ℝ) : HasDerivAt (fun s ↦ Real.sin (ω * s)) (ω * Real.cos (ω * t)) t :=
    (((hasDerivAt_id' t).const_mul ω).sin).congr_deriv (by ring)
  refine exp_smul_damped_eq_of_hasDerivAt B B' (ext_fin2 (by simp [B]) (by simp [B])
    (by simp [B]) (by simp [B]))
    (fun t ↦ forall_fin2_fin2 ?_ ?_ ?_ ?_) (fun t ↦ forall_fin2_fin2 ?_ ?_ ?_ ?_) Δ
  · simpa [B, B', mul_assoc] using (hcos t).fun_add ((hsin t).const_mul (eta / sD))
  · simpa [B, B', fin2_one_ne_zero, mul_assoc] using (hsin t).const_mul (2 / sD)
  · simpa [B, B', fin2_one_ne_zero, mul_assoc] using (hsin t).const_mul (-(2 * alpha / sD))
  · simpa [B, B', fin2_one_ne_zero, mul_assoc] using
      (hcos t).fun_sub ((hsin t).const_mul (eta / sD))
  all_goals
    simp only [B, B', ω, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      inertialDriftMat_apply, ite_true, ite_false, fin2_one_ne_zero]
    try rw [ha]
    field_simp [hsD_pos.ne']; ring

/-- Entrywise evaluation of `exp_inertialDriftMat_underdamped`. -/
theorem exp_inertialDriftMat_underdamped_apply {alpha eta : ℝ}
    (hD : inertialDiscriminant alpha eta < 0) (Δ : ℝ) (i j : Fin 2) :
    let D := inertialDiscriminant alpha eta; let ω := Real.sqrt (-D) / 2
    NormedSpace.exp (Δ • inertialDriftMat alpha eta) i j =
      Real.exp (-eta * Δ / 2) *
        if i = 0 then (if j = 0 then Real.cos (ω * Δ) + (eta / Real.sqrt (-D)) * Real.sin (ω * Δ)
          else (2 / Real.sqrt (-D)) * Real.sin (ω * Δ))
        else (if j = 0 then -(2 * alpha / Real.sqrt (-D)) * Real.sin (ω * Δ)
          else Real.cos (ω * Δ) - (eta / Real.sqrt (-D)) * Real.sin (ω * Δ)) := by
  rw [exp_inertialDriftMat_underdamped hD Δ]; rfl

/-- Exact matrix exponential in the overdamped regime $D = \eta^2 - 4\alpha > 0$, with rate
$\gamma = \sqrt{D} / 2$. -/
theorem exp_inertialDriftMat_overdamped {alpha eta : ℝ}
    (hD : 0 < inertialDiscriminant alpha eta) (Δ : ℝ) :
    let D := inertialDiscriminant alpha eta; let γ := Real.sqrt D / 2
    NormedSpace.exp (Δ • inertialDriftMat alpha eta) =
      Real.exp (-eta * Δ / 2) • Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then Real.cosh (γ * Δ) + (eta / Real.sqrt D) * Real.sinh (γ * Δ)
          else (2 / Real.sqrt D) * Real.sinh (γ * Δ))
        else (if j = 0 then -(2 * alpha / Real.sqrt D) * Real.sinh (γ * Δ)
          else Real.cosh (γ * Δ) - (eta / Real.sqrt D) * Real.sinh (γ * Δ)) := by
  set D := inertialDiscriminant alpha eta; set sD := Real.sqrt D; set γ := sD / 2
  have hsD_pos : 0 < sD := Real.sqrt_pos.2 hD
  have hD_eq : D = eta ^ 2 - 4 * alpha := rfl
  have hsq : sD ^ 2 = eta ^ 2 - 4 * alpha := hD_eq ▸ Real.sq_sqrt hD.le
  have ha : alpha = (eta ^ 2 - sD ^ 2) / 4 := by linarith
  let B : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then Real.cosh (γ * t) + (eta / sD) * Real.sinh (γ * t)
      else (2 / sD) * Real.sinh (γ * t))
    else (if j = 0 then -(2 * alpha / sD) * Real.sinh (γ * t)
      else Real.cosh (γ * t) - (eta / sD) * Real.sinh (γ * t))
  let B' : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then γ * Real.sinh (γ * t) + (eta / sD) * γ * Real.cosh (γ * t)
      else (2 / sD) * γ * Real.cosh (γ * t))
    else (if j = 0 then -(2 * alpha / sD) * γ * Real.cosh (γ * t)
      else γ * Real.sinh (γ * t) - (eta / sD) * γ * Real.cosh (γ * t))
  have hcosh (t : ℝ) : HasDerivAt (fun s ↦ Real.cosh (γ * s)) (γ * Real.sinh (γ * t)) t :=
    (((hasDerivAt_id' t).const_mul γ).cosh).congr_deriv (by ring)
  have hsinh (t : ℝ) : HasDerivAt (fun s ↦ Real.sinh (γ * s)) (γ * Real.cosh (γ * t)) t :=
    (((hasDerivAt_id' t).const_mul γ).sinh).congr_deriv (by ring)
  refine exp_smul_damped_eq_of_hasDerivAt B B' (ext_fin2 (by simp [B]) (by simp [B])
    (by simp [B]) (by simp [B]))
    (fun t ↦ forall_fin2_fin2 ?_ ?_ ?_ ?_) (fun t ↦ forall_fin2_fin2 ?_ ?_ ?_ ?_) Δ
  · simpa [B, B', mul_assoc] using (hcosh t).fun_add ((hsinh t).const_mul (eta / sD))
  · simpa [B, B', fin2_one_ne_zero, mul_assoc] using (hsinh t).const_mul (2 / sD)
  · simpa [B, B', fin2_one_ne_zero, mul_assoc] using (hsinh t).const_mul (-(2 * alpha / sD))
  · simpa [B, B', fin2_one_ne_zero, mul_assoc] using
      (hcosh t).fun_sub ((hsinh t).const_mul (eta / sD))
  all_goals
    simp only [B, B', γ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      inertialDriftMat_apply, ite_true, ite_false, fin2_one_ne_zero]
    try rw [ha]
    field_simp [hsD_pos.ne']; ring

/-- Entrywise evaluation of `exp_inertialDriftMat_overdamped`. -/
theorem exp_inertialDriftMat_overdamped_apply {alpha eta : ℝ}
    (hD : 0 < inertialDiscriminant alpha eta) (Δ : ℝ) (i j : Fin 2) :
    let D := inertialDiscriminant alpha eta; let γ := Real.sqrt D / 2
    NormedSpace.exp (Δ • inertialDriftMat alpha eta) i j =
      Real.exp (-eta * Δ / 2) *
        if i = 0 then (if j = 0 then Real.cosh (γ * Δ) + (eta / Real.sqrt D) * Real.sinh (γ * Δ)
          else (2 / Real.sqrt D) * Real.sinh (γ * Δ))
        else (if j = 0 then -(2 * alpha / Real.sqrt D) * Real.sinh (γ * Δ)
          else Real.cosh (γ * Δ) - (eta / Real.sqrt D) * Real.sinh (γ * Δ)) := by
  rw [exp_inertialDriftMat_overdamped hD Δ]; rfl

/-- Exact matrix exponential in the critically damped regime $D = \eta^2 - 4\alpha = 0$. -/
theorem exp_inertialDriftMat_critical {alpha eta : ℝ}
    (hD : inertialDiscriminant alpha eta = 0) (Δ : ℝ) :
    NormedSpace.exp (Δ • inertialDriftMat alpha eta) =
      Real.exp (-eta * Δ / 2) • Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 1 + (eta / 2) * Δ else Δ)
        else (if j = 0 then -alpha * Δ else 1 - (eta / 2) * Δ) := by
  have ha : alpha = eta ^ 2 / 4 := by have : eta ^ 2 - 4 * alpha = 0 := hD; linarith
  let B : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 1 + (eta / 2) * t else t)
    else (if j = 0 then -alpha * t else 1 - (eta / 2) * t)
  let B' : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then eta / 2 else 1) else (if j = 0 then -alpha else -(eta / 2))
  refine exp_smul_damped_eq_of_hasDerivAt B B' (ext_fin2 (by simp [B]) (by simp [B])
    (by simp [B]) (by simp [B]))
    (fun t ↦ forall_fin2_fin2 ?_ ?_ ?_ ?_) (fun t ↦ forall_fin2_fin2 ?_ ?_ ?_ ?_) Δ
  · simpa [B, B'] using
      (hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id' t).const_mul (eta / 2))
  · simpa [B, B', fin2_one_ne_zero] using hasDerivAt_id' t
  · simpa [B, B', fin2_one_ne_zero] using (hasDerivAt_id' t).const_mul (-alpha)
  · simpa [B, B', fin2_one_ne_zero] using
      (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id' t).const_mul (eta / 2))
  all_goals
    simp only [B, B', Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      inertialDriftMat_apply, ite_true, ite_false, fin2_one_ne_zero]
    try rw [ha]
    ring

/-- Entrywise evaluation of `exp_inertialDriftMat_critical`. -/
theorem exp_inertialDriftMat_critical_apply {alpha eta : ℝ}
    (hD : inertialDiscriminant alpha eta = 0) (Δ : ℝ) (i j : Fin 2) :
    NormedSpace.exp (Δ • inertialDriftMat alpha eta) i j =
      Real.exp (-eta * Δ / 2) *
        if i = 0 then (if j = 0 then 1 + (eta / 2) * Δ else Δ)
        else (if j = 0 then -alpha * Δ else 1 - (eta / 2) * Δ) := by
  rw [exp_inertialDriftMat_critical hD Δ]; rfl

/-- At the bifurcation point $\alpha = 0$ (for `0 < eta`), the $(0,0)$ entry of `exp (Δ • A)`
is `1` and the $(1,1)$ entry is `Real.exp (-eta * Δ)`. -/
theorem exp_inertialDriftMat_zero_alpha {eta : ℝ} (heta : 0 < eta) (Δ : ℝ) :
    NormedSpace.exp (Δ • inertialDriftMat 0 eta) 0 0 = 1 ∧
      NormedSpace.exp (Δ • inertialDriftMat 0 eta) 1 1 = Real.exp (-eta * Δ) := by
  have hD : 0 < inertialDiscriminant 0 eta := by
    simp [inertialDiscriminant_apply, sq_pos_of_pos heta]
  rw [exp_inertialDriftMat_overdamped_apply hD Δ 0 0,
    exp_inertialDriftMat_overdamped_apply hD Δ 1 1]
  simp only [Fin.isValue, ite_true, ite_false, fin2_one_ne_zero, inertialDiscriminant_apply,
    mul_zero, sub_zero, Real.sqrt_sq heta.le, div_self heta.ne', one_mul]
  rw [Real.cosh_add_sinh, Real.cosh_sub_sinh]
  constructor <;> rw [← Real.exp_add] <;>
    [exact (congrArg Real.exp (by ring)).trans Real.exp_zero; (congr 1; ring)]

end MatrixExponential

end Papers.arxiv_2609_01164

end
