module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guang Lin, Christian Moya, Di Qi, Xuda Ye,
   "Jeffreys Flow: Robust Boltzmann Generators for Rare Event Sampling via Parallel Tempering
   Distillation", arXiv:2604.05303 (v1), https://arxiv.org/abs/2604.05303. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Multi-Modal Benchmark Landscapes and Analytical Marginalization Properties

This module formalizes the explicit multi-modal benchmark potential landscapes studied in
Section VII of the Jeffreys Flow framework together with their analytical properties, including
global minima, periodicity, exact Boltzmann weight recovery for Gaussian mixture potentials, and
exact 14-dimensional Gaussian solvent bath marginalization for the 16D Solvated Periodic Grid.

## Main declarations

* `Papers.«arxiv-2604.05303».benchmarkThreeWellPotential`,
  `Papers.«arxiv-2604.05303».benchmarkHimmelblauPotential`,
  `Papers.«arxiv-2604.05303».benchmarkAnnulusPotential`,
  `Papers.«arxiv-2604.05303».benchmarkMultipleWellPotential`, and
  `Papers.«arxiv-2604.05303».benchmarkPeriodicWellPotential`: the 2D single-step transport
  benchmark potentials and their lower bounds, global minima, periodicity, and reflection symmetry.
* `Papers.«arxiv-2604.05303».benchmarkGaussianMixturePotential` and
  `Papers.«arxiv-2604.05303».exp_neg_benchmarkGaussianMixturePotential`: the general $K$-component
  $d$-dimensional anisotropic Gaussian mixture potential (covering the 3D six-mode octahedral GMM
  and 2D four-mode reSGLD GMM) and exact recovery of its unnormalized Boltzmann density.
* `Papers.«arxiv-2604.05303».benchmarkRosenbrock4DPotential`,
  `Papers.«arxiv-2604.05303».benchmarkNonlinearRastrigin8DPotential`, and
  `Papers.«arxiv-2604.05303».benchmarkSolvatedPeriodicGridPotential`: higher-dimensional multi-step
  Boltzmann generator benchmark potentials, together with
  `integral_exp_neg_solvatedBath_eq_sqrt` and `solvatedPeriodicGrid_bath_marginal_independent`
  proving exact 14-dimensional Gaussian solvent bath marginalization and strict independence of
  $(x_1, x_2)$.
* `Papers.«arxiv-2604.05303».benchmarkReSGLDNoisePotential`,
  `Papers.«arxiv-2604.05303».benchmarkScreenedPoissonSource`,
  `Papers.«arxiv-2604.05303».benchmarkScreenedPoissonMismatchPotential`, and
  `Papers.«arxiv-2604.05303».pimcAsymmetricDoubleWellPotential`: reSGLD noise, 2D Screened Poisson
  inverse-problem source and data-mismatch potentials, and the 1D PIMC asymmetric double-well
  potential.

## Source correspondence

* Section VII.A (`\label{subsection: single step transport}`): `benchmarkThreeWellPotential`,
  `benchmarkHimmelblauPotential`, `benchmarkAnnulusPotential`, `benchmarkMultipleWellPotential`,
  `benchmarkPeriodicWellPotential`.
* Section VII.B (Multi-Step Boltzmann Generator): `benchmarkGaussianMixturePotential`,
  `exp_neg_benchmarkGaussianMixturePotential`, `benchmarkRosenbrock4DPotential`,
  `benchmarkNonlinearRastrigin8DPotential`, `benchmarkSolvatedPeriodicGridPotential`,
  `solvatedPeriodicGrid_boltzmann_factors`, `integral_exp_neg_solvatedBath_eq_const`,
  `integral_exp_neg_solvatedBath_eq_sqrt`, `solvatedPeriodicGrid_singleBath_marginal_independent`,
  `solvatedPeriodicGrid_bath_marginal_independent`.
* Section VII.C (`\label{subsection: numerical reSGLD}`): `benchmarkGaussianMixturePotential`,
  `benchmarkReSGLDNoisePotential`, `benchmarkScreenedPoissonSource`,
  `benchmarkScreenedPoissonMismatchPotential`.
* Section VII.D (Applications in Path Integral Monte Carlo): `pimcAsymmetricDoubleWellPotential`.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2604_05303

/-! ### Section VII.A: Single-Step Transport Benchmark Potentials -/

/-- The 2D Three Well (TW) benchmark potential
$U_{\mathrm{TW}}(x_1, x_2) = 3(x_1 - 1)^2 + 3(x_2 - 1)^2 + 3\sin(x_1 + 2x_2)$. -/
noncomputable def benchmarkThreeWellPotential (x₁ x₂ : ℝ) : ℝ :=
  3 * (x₁ - 1) ^ 2 + 3 * (x₂ - 1) ^ 2 + 3 * Real.sin (x₁ + 2 * x₂)

@[simp, grind =]
theorem benchmarkThreeWellPotential_def (x₁ x₂ : ℝ) :
    benchmarkThreeWellPotential x₁ x₂ =
      3 * (x₁ - 1) ^ 2 + 3 * (x₂ - 1) ^ 2 + 3 * Real.sin (x₁ + 2 * x₂) := by rfl

/-- Quadratic lower bound on the Three Well potential: since $\sin(x_1 + 2x_2) \ge -1$,
$U_{\mathrm{TW}}(x_1, x_2) \ge 3(x_1 - 1)^2 + 3(x_2 - 1)^2 - 3$. -/
theorem benchmarkThreeWellPotential_ge_quadratic (x₁ x₂ : ℝ) :
    3 * (x₁ - 1) ^ 2 + 3 * (x₂ - 1) ^ 2 - 3 ≤ benchmarkThreeWellPotential x₁ x₂ := by
  dsimp [benchmarkThreeWellPotential]; linarith [Real.neg_one_le_sin (x₁ + 2 * x₂)]

/-- The 2D Himmelblau (HB) benchmark potential
$U_{\mathrm{HB}}(x_1, x_2) = \frac{1}{5}(x_1^2 + x_2 - 11)^2 + \frac{1}{5}(x_1 + x_2^2 - 7)^2$. -/
noncomputable def benchmarkHimmelblauPotential (x₁ x₂ : ℝ) : ℝ :=
  (1 / 5 : ℝ) * (x₁ ^ 2 + x₂ - 11) ^ 2 + (1 / 5 : ℝ) * (x₁ + x₂ ^ 2 - 7) ^ 2

theorem benchmarkHimmelblauPotential_def (x₁ x₂ : ℝ) :
    benchmarkHimmelblauPotential x₁ x₂ =
      (1 / 5 : ℝ) * (x₁ ^ 2 + x₂ - 11) ^ 2 + (1 / 5 : ℝ) * (x₁ + x₂ ^ 2 - 7) ^ 2 := by rfl

/-- The Himmelblau potential is non-negative everywhere on $\mathbb{R}^2$. -/
theorem benchmarkHimmelblauPotential_nonneg (x₁ x₂ : ℝ) :
    0 ≤ benchmarkHimmelblauPotential x₁ x₂ := by
  dsimp [benchmarkHimmelblauPotential]; positivity

/-- The point $(3, 2)$ is an exact global minimum of the Himmelblau potential with energy $0$. -/
@[simp, grind =]
theorem benchmarkHimmelblauPotential_three_two :
    benchmarkHimmelblauPotential 3 2 = 0 := by
  dsimp [benchmarkHimmelblauPotential]; norm_num

/-- The Himmelblau potential vanishes if and only if both polynomial constraints
$x_1^2 + x_2 = 11$ and $x_1 + x_2^2 = 7$ hold simultaneously. -/
theorem benchmarkHimmelblauPotential_eq_zero_iff (x₁ x₂ : ℝ) :
    benchmarkHimmelblauPotential x₁ x₂ = 0 ↔
      x₁ ^ 2 + x₂ = 11 ∧ x₁ + x₂ ^ 2 = 7 := by
  dsimp [benchmarkHimmelblauPotential]
  constructor
  · intro h
    have h1 : (x₁ ^ 2 + x₂ - 11) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x₁ ^ 2 + x₂ - 11), sq_nonneg (x₁ + x₂ ^ 2 - 7)]
    have h2 : (x₁ + x₂ ^ 2 - 7) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x₁ ^ 2 + x₂ - 11), sq_nonneg (x₁ + x₂ ^ 2 - 7)]
    exact ⟨by linarith [sq_eq_zero_iff.mp h1], by linarith [sq_eq_zero_iff.mp h2]⟩
  · rintro ⟨h1, h2⟩
    have h1' : x₁ ^ 2 + x₂ - 11 = 0 := by linarith
    have h2' : x₁ + x₂ ^ 2 - 7 = 0 := by linarith
    rw [h1', h2']; norm_num

/-- The inner radial polynomial
$r^6 - 8r^4 + 16r^2 + 1 = (x_1^2 + x_2^2)(x_1^2 + x_2^2 - 4)^2 + 1$ of the 2D Annulus benchmark
potential. -/
def benchmarkAnnulusRadialPoly (x₁ x₂ : ℝ) : ℝ :=
  (x₁ ^ 2 + x₂ ^ 2) ^ 3 - 8 * (x₁ ^ 2 + x₂ ^ 2) ^ 2 + 16 * (x₁ ^ 2 + x₂ ^ 2) + 1

/-- Sum-of-squares factorization of `benchmarkAnnulusRadialPoly`:
$r^6 - 8r^4 + 16r^2 + 1 = r^2 (r^2 - 4)^2 + 1 \ge 1$, achieving its minimum value $1$ on the
annular ring $x_1^2 + x_2^2 = 4$ ($r = 2$) and at the origin. -/
theorem benchmarkAnnulusRadialPoly_eq_factored (x₁ x₂ : ℝ) :
    benchmarkAnnulusRadialPoly x₁ x₂ =
      (x₁ ^ 2 + x₂ ^ 2) * (x₁ ^ 2 + x₂ ^ 2 - 4) ^ 2 + 1 := by
  dsimp [benchmarkAnnulusRadialPoly]; ring

/-- The inner radial polynomial of the Annulus potential is bounded below by $1$. -/
theorem one_le_benchmarkAnnulusRadialPoly (x₁ x₂ : ℝ) :
    1 ≤ benchmarkAnnulusRadialPoly x₁ x₂ := by
  rw [benchmarkAnnulusRadialPoly_eq_factored]
  have : 0 ≤ (x₁ ^ 2 + x₂ ^ 2) * (x₁ ^ 2 + x₂ ^ 2 - 4) ^ 2 := by positivity
  linarith

/-- The 2D Annulus (AN) benchmark potential
$U_{\mathrm{AN}}(x_1, x_2) = 10 (r^6 - 8r^4 + 16r^2 + 1)^{1/3}$ with $r^2 = x_1^2 + x_2^2$. -/
noncomputable def benchmarkAnnulusPotential (x₁ x₂ : ℝ) : ℝ :=
  10 * (benchmarkAnnulusRadialPoly x₁ x₂) ^ (1 / 3 : ℝ)

@[simp, grind =]
theorem benchmarkAnnulusPotential_def (x₁ x₂ : ℝ) :
    benchmarkAnnulusPotential x₁ x₂ =
      10 * (benchmarkAnnulusRadialPoly x₁ x₂) ^ (1 / 3 : ℝ) := by rfl

/-- At every point on the circle $x_1^2 + x_2^2 = 4$ ($r = 2$), the Annulus potential achieves its
global minimum value $10$. -/
theorem benchmarkAnnulusPotential_on_circle {x₁ x₂ : ℝ} (hc : x₁ ^ 2 + x₂ ^ 2 = 4) :
    benchmarkAnnulusPotential x₁ x₂ = 10 := by
  rw [benchmarkAnnulusPotential_def, benchmarkAnnulusRadialPoly_eq_factored, hc]; norm_num

/-- Global lower bound $10 \le U_{\mathrm{AN}}(x_1, x_2)$ on the Annulus potential. -/
theorem ten_le_benchmarkAnnulusPotential (x₁ x₂ : ℝ) :
    10 ≤ benchmarkAnnulusPotential x₁ x₂ := by
  rw [benchmarkAnnulusPotential_def]
  have h1 : (1 : ℝ) ≤ (benchmarkAnnulusRadialPoly x₁ x₂) ^ (1 / 3 : ℝ) :=
    Real.one_le_rpow (one_le_benchmarkAnnulusRadialPoly x₁ x₂) (by norm_num)
  linarith

/-- The 2D Multiple Well (MW) benchmark potential
$U_{\mathrm{MW}}(x_1, x_2) = \frac{1}{4} x_1^2 + \frac{1}{4} x_2^2 +
4 \sin(\frac{11}{10} x_1) \sin(x_2)$. -/
noncomputable def benchmarkMultipleWellPotential (x₁ x₂ : ℝ) : ℝ :=
  (1 / 4 : ℝ) * x₁ ^ 2 + (1 / 4 : ℝ) * x₂ ^ 2 +
    4 * Real.sin ((11 / 10 : ℝ) * x₁) * Real.sin x₂

@[simp, grind =]
theorem benchmarkMultipleWellPotential_def (x₁ x₂ : ℝ) :
    benchmarkMultipleWellPotential x₁ x₂ =
      (1 / 4 : ℝ) * x₁ ^ 2 + (1 / 4 : ℝ) * x₂ ^ 2 +
        4 * Real.sin ((11 / 10 : ℝ) * x₁) * Real.sin x₂ := by rfl

/-- The 2D Periodic Well (PW) benchmark potential
$U_{\mathrm{PW}}(x_1, x_2) = 4 \sin(2x_1)\, \mathrm{sgn}(\sin(2x_2))\, |\sin(2x_2)|^{7/5}$ on the
torus $[-\pi, \pi]^2$. -/
noncomputable def benchmarkPeriodicWellPotential (x₁ x₂ : ℝ) : ℝ :=
  4 * Real.sin (2 * x₁) *
    (if 0 < Real.sin (2 * x₂) then 1 else if Real.sin (2 * x₂) < 0 then -1 else 0) *
    |Real.sin (2 * x₂)| ^ (7 / 5 : ℝ)

@[simp, grind =]
theorem benchmarkPeriodicWellPotential_def (x₁ x₂ : ℝ) :
    benchmarkPeriodicWellPotential x₁ x₂ =
      4 * Real.sin (2 * x₁) *
        (if 0 < Real.sin (2 * x₂) then 1 else if Real.sin (2 * x₂) < 0 then -1 else 0) *
        |Real.sin (2 * x₂)| ^ (7 / 5 : ℝ) := by rfl

/-- The Periodic Well potential is $\pi$-periodic (and hence $2\pi$-periodic) in the first
coordinate $x_1$. -/
theorem benchmarkPeriodicWellPotential_periodic_left (x₁ x₂ : ℝ) :
    benchmarkPeriodicWellPotential (x₁ + Real.pi) x₂ =
      benchmarkPeriodicWellPotential x₁ x₂ := by
  dsimp [benchmarkPeriodicWellPotential]
  have h : 2 * (x₁ + Real.pi) = 2 * x₁ + 2 * Real.pi := by ring
  rw [h, Real.sin_add_two_pi]

/-- The Periodic Well potential is $\pi$-periodic (and hence $2\pi$-periodic) in the second
coordinate $x_2$. -/
theorem benchmarkPeriodicWellPotential_periodic_right (x₁ x₂ : ℝ) :
    benchmarkPeriodicWellPotential x₁ (x₂ + Real.pi) =
      benchmarkPeriodicWellPotential x₁ x₂ := by
  dsimp [benchmarkPeriodicWellPotential]
  have h : 2 * (x₂ + Real.pi) = 2 * x₂ + 2 * Real.pi := by ring
  rw [h, Real.sin_add_two_pi]

/-- Odd reflection symmetry of the Periodic Well potential in $x_1$:
$U_{\mathrm{PW}}(-x_1, x_2) = -U_{\mathrm{PW}}(x_1, x_2)$. -/
theorem benchmarkPeriodicWellPotential_neg_left (x₁ x₂ : ℝ) :
    benchmarkPeriodicWellPotential (-x₁) x₂ = -benchmarkPeriodicWellPotential x₁ x₂ := by
  dsimp [benchmarkPeriodicWellPotential]
  have h : 2 * (-x₁) = -(2 * x₁) := by ring
  rw [h, Real.sin_neg]; ring

/-! ### Section VII.B: Multi-Step Boltzmann Generator Benchmarks -/

/-- The $K$-component $d$-dimensional anisotropic Gaussian mixture benchmark potential
$U(x) = -\log\left(\sum_{k=1}^K w_k \exp\left(-\frac{1}{2}(x - \mu_k)^\top P_k
(x - \mu_k)\right)\right)$ with weights $w_k$, means $\mu_k$, and precision matrices
$P_k = \Sigma_k^{-1}$. Covers both the 3D six-component octahedral GMM ($K = 6, d = 3,
w_k = 1/6$) and the 2D four-component reSGLD GMM ($K = 4, d = 2$). -/
noncomputable def benchmarkGaussianMixturePotential {K d : ℕ}
    (w : Fin K → ℝ) (μ : Fin K → Fin d → ℝ) (P : Fin K → Matrix (Fin d) (Fin d) ℝ)
    (x : Fin d → ℝ) : ℝ :=
  -Real.log (∑ k : Fin K,
    w k * Real.exp (-(1 / 2 : ℝ) * dotProduct (x - μ k) ((P k).mulVec (x - μ k))))

@[simp, grind =]
theorem benchmarkGaussianMixturePotential_def {K d : ℕ}
    (w : Fin K → ℝ) (μ : Fin K → Fin d → ℝ) (P : Fin K → Matrix (Fin d) (Fin d) ℝ)
    (x : Fin d → ℝ) :
    benchmarkGaussianMixturePotential w μ P x =
      -Real.log (∑ k : Fin K,
        w k * Real.exp (-(1 / 2 : ℝ) * dotProduct (x - μ k) ((P k).mulVec (x - μ k)))) := by
  rfl

/-- Exact recovery of the unnormalized Gaussian mixture Boltzmann density
$\exp(-U(x)) = \sum_{k=1}^K w_k \exp(-\frac{1}{2}(x - \mu_k)^\top P_k (x - \mu_k))$ whenever
$K > 0$ and all mixture weights $w_k$ are strictly positive. -/
theorem exp_neg_benchmarkGaussianMixturePotential {K d : ℕ} (hK : 0 < K)
    {w : Fin K → ℝ} (hw : ∀ k : Fin K, 0 < w k)
    (μ : Fin K → Fin d → ℝ) (P : Fin K → Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    Real.exp (-benchmarkGaussianMixturePotential w μ P x) =
      ∑ k : Fin K,
        w k * Real.exp (-(1 / 2 : ℝ) * dotProduct (x - μ k) ((P k).mulVec (x - μ k))) := by
  dsimp [benchmarkGaussianMixturePotential]
  rw [neg_neg]
  refine Real.exp_log ?_
  exact Finset.sum_pos (fun k _ => mul_pos (hw k) (Real.exp_pos _))
    ⟨⟨0, hK⟩, Finset.mem_univ _⟩

/-- The 4D Rosenbrock benchmark potential
$U_{\mathrm{RB}}(x) = 6 \sum_{i=1}^3 [100(x_{i+1} - x_i^2)^2 + (1 - x_i)^2]$. -/
def benchmarkRosenbrock4DPotential (x : Fin 4 → ℝ) : ℝ :=
  6 * ∑ i : Fin 3, (100 * (x i.succ - (x i.castSucc) ^ 2) ^ 2 + (1 - x i.castSucc) ^ 2)

@[simp, grind =]
theorem benchmarkRosenbrock4DPotential_def (x : Fin 4 → ℝ) :
    benchmarkRosenbrock4DPotential x =
      6 * ∑ i : Fin 3, (100 * (x i.succ - (x i.castSucc) ^ 2) ^ 2 + (1 - x i.castSucc) ^ 2) := by
  rfl

/-- The 4D Rosenbrock potential is non-negative everywhere on $\mathbb{R}^4$. -/
theorem benchmarkRosenbrock4DPotential_nonneg (x : Fin 4 → ℝ) :
    0 ≤ benchmarkRosenbrock4DPotential x := by
  dsimp [benchmarkRosenbrock4DPotential]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => by positivity)

/-- The 4D Rosenbrock potential vanishes if and only if $x = (1, 1, 1, 1)$. -/
theorem benchmarkRosenbrock4DPotential_eq_zero_iff (x : Fin 4 → ℝ) :
    benchmarkRosenbrock4DPotential x = 0 ↔ ∀ i : Fin 4, x i = 1 := by
  dsimp [benchmarkRosenbrock4DPotential]
  rw [mul_eq_zero, or_iff_right (by norm_num)]
  have hnonneg :
      ∀ i ∈ (Finset.univ : Finset (Fin 3)),
        0 ≤ 100 * (x i.succ - (x i.castSucc) ^ 2) ^ 2 + (1 - x i.castSucc) ^ 2 :=
    fun _ _ => by positivity
  rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  constructor
  · intro h i
    have hcast : ∀ j : Fin 3, x j.castSucc = 1 := by
      intro j
      have hj := h j (Finset.mem_univ j)
      have hsq : (1 - x j.castSucc) ^ 2 = 0 := by
        nlinarith [sq_nonneg (x j.succ - (x j.castSucc) ^ 2), sq_nonneg (1 - x j.castSucc)]
      linarith [sq_eq_zero_iff.mp hsq]
    have hsucc : ∀ j : Fin 3, x j.succ = 1 := by
      intro j
      have hj := h j (Finset.mem_univ j)
      have hsq : (x j.succ - (x j.castSucc) ^ 2) ^ 2 = 0 := by
        nlinarith [sq_nonneg (x j.succ - (x j.castSucc) ^ 2), sq_nonneg (1 - x j.castSucc)]
      have hdiff := sq_eq_zero_iff.mp hsq
      have h1 := hcast j
      nlinarith
    fin_cases i
    · exact hcast 0
    · exact hcast 1
    · exact hcast 2
    · exact hsucc 2
  · intro hx i _
    rw [hx i.succ, hx i.castSucc]; norm_num

/-- The 8D Nonlinear Rastrigin benchmark potential
$U_{\mathrm{NR}}(x) = \sum_{i=1}^8 [\frac{1}{2} z_i^2 + 12 \cos(2z_i)]$ under the nonlinear
coordinate transformation $z_i = x_i + \delta \tanh((xQ)_i)$. -/
noncomputable def benchmarkNonlinearRastrigin8DPotential (δ : ℝ)
    (Q : Matrix (Fin 8) (Fin 8) ℝ) (x : Fin 8 → ℝ) : ℝ :=
  ∑ i : Fin 8,
    let z_i := x i + δ * Real.tanh (∑ j : Fin 8, x j * Q j i)
    (1 / 2 : ℝ) * z_i ^ 2 + 12 * Real.cos (2 * z_i)

@[simp, grind =]
theorem benchmarkNonlinearRastrigin8DPotential_def (δ : ℝ)
    (Q : Matrix (Fin 8) (Fin 8) ℝ) (x : Fin 8 → ℝ) :
    benchmarkNonlinearRastrigin8DPotential δ Q x =
      ∑ i : Fin 8,
        let z_i := x i + δ * Real.tanh (∑ j : Fin 8, x j * Q j i)
        (1 / 2 : ℝ) * z_i ^ 2 + 12 * Real.cos (2 * z_i) := by rfl

/-- The 16D Solvated Periodic Grid benchmark potential on $\mathbb{T}^2 \times \mathbb{R}^{14}$:
$U(x_1, x_2, x_{\mathrm{bath}}) = A (\cos(4x_1) + \cos(4x_2)) +
\frac{\kappa}{2} \sum_{k=1}^{14} (x_{\mathrm{bath}, k} - \alpha_k \sin x_1 \sin x_2)^2$. -/
noncomputable def benchmarkSolvatedPeriodicGridPotential (A κ : ℝ) (α_bath : Fin 14 → ℝ)
    (x₁ x₂ : ℝ) (x_bath : Fin 14 → ℝ) : ℝ :=
  A * (Real.cos (4 * x₁) + Real.cos (4 * x₂)) +
    (κ / 2) * ∑ k : Fin 14, (x_bath k - α_bath k * Real.sin x₁ * Real.sin x₂) ^ 2

@[simp, grind =]
theorem benchmarkSolvatedPeriodicGridPotential_def (A κ : ℝ) (α_bath : Fin 14 → ℝ)
    (x₁ x₂ : ℝ) (x_bath : Fin 14 → ℝ) :
    benchmarkSolvatedPeriodicGridPotential A κ α_bath x₁ x₂ x_bath =
      A * (Real.cos (4 * x₁) + Real.cos (4 * x₂)) +
        (κ / 2) * ∑ k : Fin 14, (x_bath k - α_bath k * Real.sin x₁ * Real.sin x₂) ^ 2 := by rfl

/-- Factorization of the unnormalized Boltzmann weight $\exp(-U(x_1, x_2, x_{\mathrm{bath}}))$ of
the 16D Solvated Periodic Grid into the independent periodic substrate factors
$\exp(-A \cos(4x_1)) \exp(-A \cos(4x_2))$ times the product of Gaussian solvent bath factors. -/
theorem solvatedPeriodicGrid_boltzmann_factors (A κ : ℝ) (α_bath : Fin 14 → ℝ)
    (x₁ x₂ : ℝ) (x_bath : Fin 14 → ℝ) :
    Real.exp (-benchmarkSolvatedPeriodicGridPotential A κ α_bath x₁ x₂ x_bath) =
      Real.exp (-A * Real.cos (4 * x₁)) *
        Real.exp (-A * Real.cos (4 * x₂)) *
        ∏ k : Fin 14,
          Real.exp (-(κ / 2) * (x_bath k - α_bath k * Real.sin x₁ * Real.sin x₂) ^ 2) := by
  dsimp [benchmarkSolvatedPeriodicGridPotential]
  rw [← Real.exp_sum, ← Real.exp_add, ← Real.exp_add, Finset.mul_sum]
  congr 1
  have hsum :
      (∑ x : Fin 14, -(κ / 2) * (x_bath x - α_bath x * Real.sin x₁ * Real.sin x₂) ^ 2) =
        -(∑ x : Fin 14, (κ / 2) * (x_bath x - α_bath x * Real.sin x₁ * Real.sin x₂) ^ 2) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsum]; ring

/-- Translation invariance of each solvent bath marginal integral: integrating out a solvent
coordinate $y = x_{\mathrm{bath}, k} \in \mathbb{R}$ eliminates the nonlinear coupling shift
$\alpha_k \sin x_1 \sin x_2$, rendering the marginal partition factor independent of
$(x_1, x_2)$. -/
theorem integral_exp_neg_solvatedBath_eq_const (κ α_k x₁ x₂ : ℝ) :
    (∫ y : ℝ, Real.exp (-(κ / 2) * (y - α_k * Real.sin x₁ * Real.sin x₂) ^ 2)) =
      ∫ y : ℝ, Real.exp (-(κ / 2) * y ^ 2) :=
  integral_sub_right_eq_self (fun y : ℝ => Real.exp (-(κ / 2) * y ^ 2))
    (α_k * Real.sin x₁ * Real.sin x₂)

/-- Exact Gaussian evaluation of each 1D solvent bath integral for stiffness $\kappa > 0$:
$\int_{\mathbb{R}} \exp(-\frac{\kappa}{2}(y - \alpha_k \sin x_1 \sin x_2)^2)\,dy =
\sqrt{2\pi / \kappa}$. -/
theorem integral_exp_neg_solvatedBath_eq_sqrt {κ : ℝ} (hκ : 0 < κ) (α_k x₁ x₂ : ℝ) :
    (∫ y : ℝ, Real.exp (-(κ / 2) * (y - α_k * Real.sin x₁ * Real.sin x₂) ^ 2)) =
      Real.sqrt (2 * Real.pi / κ) := by
  rw [integral_exp_neg_solvatedBath_eq_const]
  have hg := integral_gaussian (κ / 2)
  have hdiv : Real.pi / (κ / 2) = 2 * Real.pi / κ := by
    have hκ_ne : κ ≠ 0 := ne_of_gt hκ
    field_simp
  rw [← hdiv, ← hg]

/-- Integrating out a solvent bath coordinate from the joint Boltzmann factor leaves a marginal
density that factors as a function of $x_1$ alone times a function of $x_2$ alone, proving that
integrating out the harmonic solvent bath renders $x_1$ and $x_2$ strictly independent with 1D
Potential of Mean Force $A \cos(4x_1) + \mathrm{const}$. -/
theorem solvatedPeriodicGrid_singleBath_marginal_independent (A κ α_k x₁ x₂ : ℝ) :
    (∫ y : ℝ,
        Real.exp
          (-(A * (Real.cos (4 * x₁) + Real.cos (4 * x₂)) +
            (κ / 2) * (y - α_k * Real.sin x₁ * Real.sin x₂) ^ 2))) =
      Real.exp (-A * Real.cos (4 * x₁)) *
        Real.exp (-A * Real.cos (4 * x₂)) *
        (∫ y : ℝ, Real.exp (-(κ / 2) * y ^ 2)) := by
  have hsplit :
      (fun y : ℝ =>
        Real.exp
          (-(A * (Real.cos (4 * x₁) + Real.cos (4 * x₂)) +
            (κ / 2) * (y - α_k * Real.sin x₁ * Real.sin x₂) ^ 2))) =
        fun y : ℝ =>
          (Real.exp (-A * Real.cos (4 * x₁)) * Real.exp (-A * Real.cos (4 * x₂))) *
            Real.exp (-(κ / 2) * (y - α_k * Real.sin x₁ * Real.sin x₂) ^ 2) := by
    ext y; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [hsplit, integral_const_mul, integral_exp_neg_solvatedBath_eq_const]

/-- Exact 14-dimensional Gaussian solvent bath marginalization for the 16D Solvated Periodic Grid:
integrating out all 14 solvent variables $x_{\mathrm{bath}} \in \mathbb{R}^{14}$ against product
Lebesgue measure yields $\exp(-A \cos(4x_1)) \exp(-A \cos(4x_2)) (\sqrt{2\pi / \kappa})^{14}$,
establishing that $x_1$ and $x_2$ are strictly independent with 1D Potential of Mean Force
$A \cos(4x_1) + \mathrm{const}$. -/
theorem solvatedPeriodicGrid_bath_marginal_independent
    (A : ℝ) {κ : ℝ} (hκ : 0 < κ) (α_bath : Fin 14 → ℝ) (x₁ x₂ : ℝ) :
    (∫ x_bath : Fin 14 → ℝ,
        Real.exp (-benchmarkSolvatedPeriodicGridPotential A κ α_bath x₁ x₂ x_bath)
        ∂Measure.pi (fun _ : Fin 14 ↦ (volume : Measure ℝ))) =
      Real.exp (-A * Real.cos (4 * x₁)) *
        Real.exp (-A * Real.cos (4 * x₂)) *
        (Real.sqrt (2 * Real.pi / κ)) ^ 14 := by
  simp_rw [solvatedPeriodicGrid_boltzmann_factors]
  rw [integral_const_mul,
    MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun (k : Fin 14) (y : ℝ) =>
        Real.exp (-(κ / 2) * (y - α_bath k * Real.sin x₁ * Real.sin x₂) ^ 2))]
  have hprod :
      (∏ k : Fin 14,
        ∫ y : ℝ, Real.exp (-(κ / 2) * (y - α_bath k * Real.sin x₁ * Real.sin x₂) ^ 2)) =
        (Real.sqrt (2 * Real.pi / κ)) ^ 14 := by
    calc
      (∏ k : Fin 14,
          ∫ y : ℝ, Real.exp (-(κ / 2) * (y - α_bath k * Real.sin x₁ * Real.sin x₂) ^ 2))
        = ∏ _ : Fin 14, Real.sqrt (2 * Real.pi / κ) :=
            Finset.prod_congr rfl fun k _ =>
              integral_exp_neg_solvatedBath_eq_sqrt hκ (α_bath k) x₁ x₂
      _ = (Real.sqrt (2 * Real.pi / κ)) ^ 14 := by
            rw [Finset.prod_const, Finset.card_fin]
  rw [hprod]

/-! ### Section VII.C: Replica Exchange SGLD and Screened Poisson Benchmarks -/

/-- The auxiliary stochastic gradient noise potential
$\tilde{U}(x_1, x_2) = \tilde{i}_1 \cos(x_1) + \tilde{i}_2 \cos(x_2)$ injected in the 2D reSGLD
Gaussian mixture experiment. -/
noncomputable def benchmarkReSGLDNoisePotential (i₁ i₂ x₁ x₂ : ℝ) : ℝ :=
  i₁ * Real.cos x₁ + i₂ * Real.cos x₂

@[simp, grind =]
theorem benchmarkReSGLDNoisePotential_def (i₁ i₂ x₁ x₂ : ℝ) :
    benchmarkReSGLDNoisePotential i₁ i₂ x₁ x₂ = i₁ * Real.cos x₁ + i₂ * Real.cos x₂ := by rfl

/-- Symmetric zero-mean property of `benchmarkReSGLDNoisePotential`: negation of the random
amplitudes $(\tilde{i}_1, \tilde{i}_2) \mapsto (-\tilde{i}_1, -\tilde{i}_2)$ negates the injected
potential, so its expectation over any symmetric distribution on $\{-4, \dots, 4\}^2$ vanishes. -/
theorem benchmarkReSGLDNoisePotential_neg_add_self (i₁ i₂ x₁ x₂ : ℝ) :
    benchmarkReSGLDNoisePotential (-i₁) (-i₂) x₁ x₂ +
        benchmarkReSGLDNoisePotential i₁ i₂ x₁ x₂ = 0 := by
  dsimp [benchmarkReSGLDNoisePotential]; ring

/-- The four-peak Gaussian source field
$f(x; \Theta) = c \sum_{s=1}^4 \exp(-\|x - \theta_s\|^2 / (2\gamma^2))$ in the 2D Screened Poisson
inverse problem. -/
noncomputable def benchmarkScreenedPoissonSource (c γ : ℝ) (θ : Fin 4 → Fin 2 → ℝ)
    (x : Fin 2 → ℝ) : ℝ :=
  c * ∑ s : Fin 4,
    Real.exp (-((x 0 - θ s 0) ^ 2 + (x 1 - θ s 1) ^ 2) / (2 * γ ^ 2))

@[simp, grind =]
theorem benchmarkScreenedPoissonSource_def (c γ : ℝ) (θ : Fin 4 → Fin 2 → ℝ)
    (x : Fin 2 → ℝ) :
    benchmarkScreenedPoissonSource c γ θ x =
      c * ∑ s : Fin 4,
        Real.exp (-((x 0 - θ s 0) ^ 2 + (x 1 - θ s 1) ^ 2) / (2 * γ ^ 2)) := by rfl

/-- The posterior data-mismatch potential
$U(\Theta) = \frac{1}{2\sigma_{\mathrm{obs}}^2} \sum_{j=1}^{|\mathcal{O}|}
(u(x_j; \Theta) - d_j)^2$ for the 2D Screened Poisson inverse problem. -/
noncomputable def benchmarkScreenedPoissonMismatchPotential {M_obs : ℕ} (σ_obs : ℝ)
    (u_pred d_obs : Fin M_obs → ℝ) : ℝ :=
  (1 / (2 * σ_obs ^ 2)) * ∑ j : Fin M_obs, (u_pred j - d_obs j) ^ 2

@[simp, grind =]
theorem benchmarkScreenedPoissonMismatchPotential_def {M_obs : ℕ} (σ_obs : ℝ)
    (u_pred d_obs : Fin M_obs → ℝ) :
    benchmarkScreenedPoissonMismatchPotential σ_obs u_pred d_obs =
      (1 / (2 * σ_obs ^ 2)) * ∑ j : Fin M_obs, (u_pred j - d_obs j) ^ 2 := by rfl

/-- The Screened Poisson posterior data-mismatch potential is non-negative everywhere. -/
theorem benchmarkScreenedPoissonMismatchPotential_nonneg {M_obs : ℕ} (σ_obs : ℝ)
    (u_pred d_obs : Fin M_obs → ℝ) :
    0 ≤ benchmarkScreenedPoissonMismatchPotential σ_obs u_pred d_obs := by
  dsimp [benchmarkScreenedPoissonMismatchPotential]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- For $\sigma_{\mathrm{obs}} \ne 0$, the Screened Poisson data-mismatch potential vanishes if and
only if the predicted sensor observations match the measured data at every sensor. -/
theorem benchmarkScreenedPoissonMismatchPotential_eq_zero_iff {M_obs : ℕ} {σ_obs : ℝ}
    (hσ : σ_obs ≠ 0) (u_pred d_obs : Fin M_obs → ℝ) :
    benchmarkScreenedPoissonMismatchPotential σ_obs u_pred d_obs = 0 ↔
      u_pred = d_obs := by
  dsimp [benchmarkScreenedPoissonMismatchPotential]
  have hcoeff : 1 / (2 * σ_obs ^ 2) ≠ 0 := by positivity
  rw [mul_eq_zero, or_iff_right hcoeff,
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (u_pred j - d_obs j))]
  constructor
  · intro h; ext j; linarith [sq_eq_zero_iff.mp (h j (Finset.mem_univ j))]
  · rintro rfl _ _; simp

/-! ### Section VII.D: Path Integral Monte Carlo Double-Well Benchmark -/

/-- The 1D asymmetric quantum double-well potential
$V(x) = 20(x - 1)^2 (x + \frac{9}{10})(x + \frac{11}{10})$ used in the Path Integral Monte Carlo
quantum tunneling benchmark. -/
noncomputable def pimcAsymmetricDoubleWellPotential (x : ℝ) : ℝ :=
  20 * (x - 1) ^ 2 * (x + 9 / 10) * (x + 11 / 10)

theorem pimcAsymmetricDoubleWellPotential_def (x : ℝ) :
    pimcAsymmetricDoubleWellPotential x =
      20 * (x - 1) ^ 2 * (x + 9 / 10) * (x + 11 / 10) := by rfl

/-- The asymmetric double-well potential has roots at $x = 1$ (double root / shallow well) and
$x = -9/10, -11/10$ (bracketing the deep well near $x = -1$). -/
@[simp, grind =]
theorem pimcAsymmetricDoubleWellPotential_one :
    pimcAsymmetricDoubleWellPotential 1 = 0 := by
  dsimp [pimcAsymmetricDoubleWellPotential]; norm_num

/-- At $x = -1$, `pimcAsymmetricDoubleWellPotential` attains the strictly negative energy $-4/5$,
whereas the local minimum at $x = 1$ has energy $0$, creating the asymmetric quantum tunneling
landscape. -/
theorem pimcAsymmetricDoubleWellPotential_neg_one :
    pimcAsymmetricDoubleWellPotential (-1) = -4 / 5 := by
  dsimp [pimcAsymmetricDoubleWellPotential]; norm_num

/-- The deep well energy at $x = -1$ is strictly lower than the shallow well energy at $x = 1$. -/
theorem pimcAsymmetricDoubleWellPotential_neg_one_lt_one :
    pimcAsymmetricDoubleWellPotential (-1) < pimcAsymmetricDoubleWellPotential 1 := by
  rw [pimcAsymmetricDoubleWellPotential_neg_one, pimcAsymmetricDoubleWellPotential_one]; norm_num

end Papers.arxiv_2604_05303
