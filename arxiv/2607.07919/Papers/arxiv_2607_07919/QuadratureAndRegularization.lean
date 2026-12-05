module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun Wang, Chun Liu, Wenrui Hao, "Learning
   the Energy Landscapes of Dynamical Systems via Energetic Variational Optimal Transport under
   Data Quantity--Quality Trade-offs", arXiv:2607.07919, https://arxiv.org/abs/2607.07919.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2607_07919.EuclideanBox
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Tensor-Product Trapezoidal Quadrature, Discrete EVMDOT Loss, and KDE Regularization

This module formalizes the numerical discretization, training objective, algorithm step, kernel
density estimation, and variance regularization of `arXiv:2607.07919` (`v1`, Sections 2.3 and 3.3,
and Appendices A.3--A.4):

1. **Tensor-product composite trapezoidal quadrature** (`\label{eq:9}`, lines 273--286):
   one-dimensional weights `trapezoidalWeight1D`, bridge to `intervalIntegral.compositeTrapezoidal`,
   `d`-dimensional grid nodes `tensorTrapezoidalNode`, tensor-product weights
   `tensorTrapezoidalWeight`, quadrature functional `tensorTrapezoidalQuad`, nonnegativity,
   constant exactness, and exactness on coordinate-wise affine functions.
2. **Discrete EVMDOT loss, gradient update, and GeLU network activation** (`\label{eq:7}`, lines
287--312, 578--615): discrete trajectory free energy
   `discreteTrajectoryFreeEnergy`, discrete dissipation `discreteTrajectoryDissipation`,
   space-time trajectory loss `discreteTrajectoryLoss`, weighted total loss `discreteTotalLoss`,
   gradient descent update `evmdotGradientStep`, GeLU activation `geluActivation` with `C^∞`
   smoothness, and nonnegativity / zero-loss characterizations.
3. **2D Gaussian KDE, Scott's rule, and stationary variance regularization** (`\label{eq:14}`,
lines 433--455): bivariate Gaussian kernel density estimator `gaussianKDE2D`,
   Scott's bandwidth rule `scottsBandwidth1D`, strict positivity, `C^∞` smoothness, unit total
   integral normalization on `EuclideanSpace ℝ (Fin 2)`, the weighted variance identity
   `integral_mul_sub_weightedMean_sq`, and the exact sign analysis distinguishing the printed
   residual `Δ_m = ψ - ln ρ` in `\label{eq:15}` from the Gibbs-consistent residual
   `Δ_gibbs = ψ + ln ρ`, together with an explicit positive density witness on `[0, 1]^2`.

## Main declarations

* `Papers.arxiv_2607_07919.trapezoidalWeight1D`,
  `Papers.arxiv_2607_07919.sum_trapezoidalWeight1D_mul_eq_compositeTrapezoidal`,
  `Papers.arxiv_2607_07919.tensorTrapezoidalNode`,
  `Papers.arxiv_2607_07919.tensorTrapezoidalWeight`,
  `Papers.arxiv_2607_07919.tensorTrapezoidalQuad`,
  `Papers.arxiv_2607_07919.tensorTrapezoidalQuad_const`, and
  `Papers.arxiv_2607_07919.tensorTrapezoidalQuad_exact_affine`: tensor-product composite
  trapezoidal quadrature.
* `Papers.arxiv_2607_07919.discreteTrajectoryFreeEnergy`,
  `Papers.arxiv_2607_07919.discreteTrajectoryDissipation`,
  `Papers.arxiv_2607_07919.discreteTrajectoryLoss`,
  `Papers.arxiv_2607_07919.discreteTotalLoss`,
  `Papers.arxiv_2607_07919.evmdotGradientStep`,
  `Papers.arxiv_2607_07919.geluActivation`, and
  `Papers.arxiv_2607_07919.discreteTotalLoss_eq_zero_iff`: discrete EVMDOT objective,
  Algorithm 1 update, and GeLU activation.
* `Papers.arxiv_2607_07919.gaussianKDE2D`,
  `Papers.arxiv_2607_07919.scottsBandwidth1D`,
  `Papers.arxiv_2607_07919.integral_gaussianKDE2D_eq_one`,
  `Papers.arxiv_2607_07919.printedRegularizationTerm`,
  `Papers.arxiv_2607_07919.gibbsRegularizationTerm`,
  `Papers.arxiv_2607_07919.integral_mul_sub_weightedMean_sq`,
  `Papers.arxiv_2607_07919.gibbsRegularizationTerm_neg_log_add_const`,
  `Papers.arxiv_2607_07919.printedRegularizationTerm_neg_log_add_const`, and
  `Papers.arxiv_2607_07919.printedRegularizationTerm_witnessPositiveDensity2D_pos`: 2D Gaussian
  KDE, unit mass normalization, variance identity, and sign discrepancy analysis for
  `\label{eq:15}`.

## Source correspondence

* Tensor-product composite trapezoidal rule `\label{eq:9}` (`arXiv:2607.07919`, `ws-m3as.tex`,
  Section 2.3, lines 273--286): `trapezoidalWeight1D`,
  `sum_trapezoidalWeight1D_mul_eq_compositeTrapezoidal`, `tensorTrapezoidalNode`,
  `tensorTrapezoidalWeight`, `tensorTrapezoidalQuad`, `tensorTrapezoidalQuad_const`,
  `tensorTrapezoidalQuad_exact_affine`.
* Discrete free energy, dissipation, trajectory loss, total loss, Algorithm 1 update, and GeLU
  activation `\label{eq:7}`, `\label{alg:1}` (`arXiv:2607.07919`, `ws-m3as.tex`,
  Section 2.3, lines 287--312, and Appendices A.3--A.4, lines 578--615):
  `discreteTrajectoryFreeEnergy`, `discreteTrajectoryDissipation`, `discreteTrajectoryLoss`,
  `discreteTotalLoss`, `evmdotGradientStep`, `geluActivation`,
  `discreteTrajectoryDissipation_nonneg`, `discreteTrajectoryLoss_nonneg`,
  `discreteTotalLoss_nonneg`, `discreteTotalLoss_eq_zero_iff`.
* 2D Gaussian kernel density estimation `\label{eq:14}`, Scott's bandwidth rule, and variance
  regularization `\label{eq:15}` (`arXiv:2607.07919`, `ws-m3as.tex`, Section 3.3, lines 433--455):
  `gaussianKDE2D`, `scottsBandwidth1D`, `gaussianKDE2D_pos`, `contDiff_gaussianKDE2D`,
  `integral_gaussianKDE2D_eq_one`, `printedRegularizationTerm`, `gibbsRegularizationTerm`,
  `integral_mul_sub_weightedMean_sq`, `gibbsRegularizationTerm_neg_log_add_const`,
  `printedRegularizationTerm_neg_log_add_const`,
  `printedRegularizationTerm_witnessPositiveDensity2D_pos`.

## Formalization Notes

* In `ws-m3as.tex` Section 3.3 (`\label{eq:15}`, lines 450--455), the residual is printed with a
  minus sign as `\Delta_m = \psi_{nn}(\mathbf{x}; \theta_\psi) - \ln \rho(\mathbf{x}, t_m)`,
  followed by the statement that minimizing its density-weighted variance enforces
  `\psi_{nn}(\mathbf{x}; \theta_\psi) \approx -\ln \rho(\mathbf{x}, t_m) + \mathrm{const}` in
  agreement with the Gibbs stationary relation `\psi = -\ln \rho_{ss}`. Making `\psi - \ln \rho`
  constant enforces `\psi \approx +\ln \rho + \mathrm{const}` rather than
  `-\ln \rho + \mathrm{const}`; the Gibbs-consistent residual is
  `\Delta_{\mathrm{gibbs}} = \psi + \ln \rho`. Both `printedRegularizationTerm` and
  `gibbsRegularizationTerm` are formalized, and
  `printedRegularizationTerm_witnessPositiveDensity2D_pos` proves that on `[0, 1]^2` with the
  strictly positive density `\rho(x) = 1/2 + x_0` and exact Gibbs potential
  `\psi(x) = -\ln \rho(x) + c`, `gibbsRegularizationTerm` vanishes while
  `printedRegularizationTerm` equals `4 * Var_\rho(\ln \rho) > 0`.
-/

public section

namespace Papers.arxiv_2607_07919

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal

/-! ### 1. Tensor-Product Composite Trapezoidal Quadrature -/

section TensorTrapezoidal

/-- One-dimensional composite trapezoidal quadrature weight `w_{j, i}` on `[a, b]` with `N`
subintervals (`\label{eq:9}`, `ws-m3as.tex` lines 276--280): `(1 / 2) * h` at the endpoints `i = 0`
and `i = N`, and `h = (b - a) / N` at interior nodes `1 ≤ i ≤ N - 1`. -/
noncomputable def trapezoidalWeight1D (a b : ℝ) (N i : ℕ) : ℝ :=
  if i = 0 ∨ i = N then (1 / 2) * intervalIntegral.trapezoidalStep a b N
  else intervalIntegral.trapezoidalStep a b N

/-- Definitional expansion of `trapezoidalWeight1D`. -/
theorem trapezoidalWeight1D_def (a b : ℝ) (N i : ℕ) :
    trapezoidalWeight1D a b N i =
      if i = 0 ∨ i = N then (1 / 2) * intervalIntegral.trapezoidalStep a b N
      else intervalIntegral.trapezoidalStep a b N := by
  rfl

@[simp, grind =]
theorem trapezoidalWeight1D_zero (a b : ℝ) (N : ℕ) :
    trapezoidalWeight1D a b N 0 = (1 / 2) * intervalIntegral.trapezoidalStep a b N := by
  simp [trapezoidalWeight1D_def]

@[simp, grind =]
theorem trapezoidalWeight1D_last (a b : ℝ) (N : ℕ) :
    trapezoidalWeight1D a b N N = (1 / 2) * intervalIntegral.trapezoidalStep a b N := by
  simp [trapezoidalWeight1D_def]

/-- At an interior grid index `1 ≤ i ≤ N - 1` (with `0 < N`), the one-dimensional trapezoidal
weight equals the full mesh step `trapezoidalStep a b N`. -/
theorem trapezoidalWeight1D_interior (a b : ℝ) {N i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ N - 1) :
    trapezoidalWeight1D a b N i = intervalIntegral.trapezoidalStep a b N := by
  have hnot : ¬(i = 0 ∨ i = N) := by omega
  simp [trapezoidalWeight1D_def, hnot]

/-- Nonnegativity of `trapezoidalWeight1D` whenever `a ≤ b`. -/
theorem trapezoidalWeight1D_nonneg {a b : ℝ} (hab : a ≤ b) (N i : ℕ) :
    0 ≤ trapezoidalWeight1D a b N i := by
  rw [trapezoidalWeight1D_def]
  split_ifs
  · exact mul_nonneg (by norm_num) (intervalIntegral.trapezoidalStep_nonneg hab N)
  · exact intervalIntegral.trapezoidalStep_nonneg hab N

/-- **1D quadrature weight bridge**: for `0 < N`, summing `trapezoidalWeight1D a b N i * f (x_i)`
over `i : Fin (N + 1)` equals `intervalIntegral.compositeTrapezoidal f a b N`. -/
theorem sum_trapezoidalWeight1D_mul_eq_compositeTrapezoidal
    (f : ℝ → ℝ) (a b : ℝ) {N : ℕ} (hN : 0 < N) :
    ∑ i : Fin (N + 1),
        trapezoidalWeight1D a b N i * f (intervalIntegral.trapezoidalNode a b N i) =
      intervalIntegral.compositeTrapezoidal f a b N := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico f a b (Nat.succ_ne_zero m),
    Fin.sum_univ_eq_sum_range fun k ↦
      trapezoidalWeight1D a b (m + 1) k * f (intervalIntegral.trapezoidalNode a b (m + 1) k)]
  have hsplit1 := Finset.sum_range_succ'
    (fun k ↦ trapezoidalWeight1D a b (m + 1) k * f (intervalIntegral.trapezoidalNode a b (m + 1) k))
    (m + 1)
  have hsplit2 := Finset.sum_range_succ
    (fun k ↦ trapezoidalWeight1D a b (m + 1) (k + 1) *
      f (intervalIntegral.trapezoidalNode a b (m + 1) (k + 1))) m
  have hshift :
      ∑ k ∈ Finset.range m,
          trapezoidalWeight1D a b (m + 1) (k + 1) *
            f (intervalIntegral.trapezoidalNode a b (m + 1) (k + 1)) =
        ∑ k ∈ Finset.Ico 1 (m + 1),
          intervalIntegral.trapezoidalStep a b (m + 1) *
            f (intervalIntegral.trapezoidalNode a b (m + 1) k) := by
    refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      exact Finset.mem_Ico.mpr ⟨Nat.succ_le_succ (Nat.zero_le k),
        Nat.succ_lt_succ (Finset.mem_range.mp hk)⟩
    · intro _ _ _ _ h
      exact Nat.succ.inj h
    · intro k hk
      rcases Finset.mem_Ico.mp hk with ⟨hk1, hkm⟩
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk
      have hkm : k < m := Finset.mem_range.mp hk
      rw [trapezoidalWeight1D_interior a b (by omega) (by omega)]
  rw [hsplit1, hsplit2, hshift, trapezoidalWeight1D_zero, trapezoidalWeight1D_last,
    intervalIntegral.trapezoidalNode_zero,
    intervalIntegral.trapezoidalNode_self a b (Nat.succ_ne_zero m), ← Finset.mul_sum]
  ring

/-- Tensor-product grid node `x_{\mathbf{i}} = (x_{1, i_1}, …, x_{d, i_d})` in
`EuclideanSpace ℝ (Fin d)` (`\label{eq:9}`, `ws-m3as.tex` line 274). -/
noncomputable def tensorTrapezoidalNode {d : ℕ} (a b : Fin d → ℝ) (N : Fin d → ℕ)
    (idx : ∀ j, Fin (N j + 1)) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun j ↦
    intervalIntegral.trapezoidalNode (a j) (b j) (N j) (idx j)

/-- Definitional expansion of `tensorTrapezoidalNode`. -/
theorem tensorTrapezoidalNode_def {d : ℕ} (a b : Fin d → ℝ) (N : Fin d → ℕ)
    (idx : ∀ j, Fin (N j + 1)) :
    tensorTrapezoidalNode a b N idx =
      (EuclideanSpace.equiv (Fin d) ℝ).symm fun j ↦
        intervalIntegral.trapezoidalNode (a j) (b j) (N j) (idx j) := by
  rfl

@[simp, grind =]
theorem tensorTrapezoidalNode_apply {d : ℕ} (a b : Fin d → ℝ) (N : Fin d → ℕ)
    (idx : ∀ j, Fin (N j + 1)) (j : Fin d) :
    tensorTrapezoidalNode a b N idx j =
      intervalIntegral.trapezoidalNode (a j) (b j) (N j) (idx j) := by
  rfl

/-- Every tensor-product grid node lies inside `euclideanBox a b` whenever `a ≤ b` and
`∀ j, 0 < N j`. -/
theorem tensorTrapezoidalNode_mem_euclideanBox {d : ℕ} {a b : Fin d → ℝ} (hab : a ≤ b)
    {N : Fin d → ℕ} (hN : ∀ j, 0 < N j) (idx : ∀ j, Fin (N j + 1)) :
    tensorTrapezoidalNode a b N idx ∈ euclideanBox a b := by
  rw [mem_euclideanBox_iff]
  intro j
  rw [tensorTrapezoidalNode_apply]
  exact intervalIntegral.trapezoidalNode_mem_Icc (hab j) (hN j).ne' (Nat.lt_succ_iff.mp (idx j).2)

/-- Tensor-product composite trapezoidal weight `W_h = ∏_{j=1}^d w_{j, i_j}` (`\label{eq:9}`,
`ws-m3as.tex` line 282). -/
noncomputable def tensorTrapezoidalWeight {d : ℕ} (a b : Fin d → ℝ) (N : Fin d → ℕ)
    (idx : ∀ j, Fin (N j + 1)) : ℝ :=
  ∏ j : Fin d, trapezoidalWeight1D (a j) (b j) (N j) (idx j)

/-- Definitional expansion of `tensorTrapezoidalWeight`. -/
theorem tensorTrapezoidalWeight_def {d : ℕ} (a b : Fin d → ℝ) (N : Fin d → ℕ)
    (idx : ∀ j, Fin (N j + 1)) :
    tensorTrapezoidalWeight a b N idx =
      ∏ j : Fin d, trapezoidalWeight1D (a j) (b j) (N j) (idx j) := by
  rfl

/-- Nonnegativity of `tensorTrapezoidalWeight` whenever `a ≤ b`. -/
theorem tensorTrapezoidalWeight_nonneg {d : ℕ} {a b : Fin d → ℝ} (hab : a ≤ b)
    (N : Fin d → ℕ) (idx : ∀ j, Fin (N j + 1)) :
    0 ≤ tensorTrapezoidalWeight a b N idx := by
  rw [tensorTrapezoidalWeight_def]
  exact Finset.prod_nonneg fun j _ ↦ trapezoidalWeight1D_nonneg (hab j) (N j) (idx j)

/-- `d`-dimensional tensor-product composite trapezoidal quadrature rule
`∑_h W_h g(x_h)` approximating `∫_Ω g(x) dx` on `Ω = ∏_{j=1}^d [a_j, b_j]`
(`\label{eq:9}`, `ws-m3as.tex` lines 282--286). -/
noncomputable def tensorTrapezoidalQuad {d : ℕ} (a b : Fin d → ℝ) (N : Fin d → ℕ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ idx : (∀ j, Fin (N j + 1)),
    tensorTrapezoidalWeight a b N idx * g (tensorTrapezoidalNode a b N idx)

/-- Definitional expansion of `tensorTrapezoidalQuad`. -/
theorem tensorTrapezoidalQuad_def {d : ℕ} (a b : Fin d → ℝ) (N : Fin d → ℕ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    tensorTrapezoidalQuad a b N g =
      ∑ idx : (∀ j, Fin (N j + 1)),
        tensorTrapezoidalWeight a b N idx * g (tensorTrapezoidalNode a b N idx) := by
  rfl

@[simp, grind =]
theorem tensorTrapezoidalQuad_zero {d : ℕ} (a b : Fin d → ℝ) (N : Fin d → ℕ) :
    tensorTrapezoidalQuad a b N 0 = 0 := by
  simp [tensorTrapezoidalQuad_def]

@[simp]
theorem tensorTrapezoidalQuad_add {d : ℕ} (a b : Fin d → ℝ) (N : Fin d → ℕ)
    (g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ) :
    tensorTrapezoidalQuad a b N (fun x ↦ g₁ x + g₂ x) =
      tensorTrapezoidalQuad a b N g₁ + tensorTrapezoidalQuad a b N g₂ := by
  simp [tensorTrapezoidalQuad_def, mul_add, Finset.sum_add_distrib]

@[simp]
theorem tensorTrapezoidalQuad_smul {d : ℕ} (a b : Fin d → ℝ) (N : Fin d → ℕ)
    (c : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    tensorTrapezoidalQuad a b N (fun x ↦ c * g x) = c * tensorTrapezoidalQuad a b N g := by
  simp only [tensorTrapezoidalQuad_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  ring

/-- Nonnegativity of `tensorTrapezoidalQuad` whenever `a ≤ b`, `∀ j, 0 < N j`, and `g ≥ 0` on
`euclideanBox a b`. -/
theorem tensorTrapezoidalQuad_nonneg {d : ℕ} {a b : Fin d → ℝ} (hab : a ≤ b)
    {N : Fin d → ℕ} (hN : ∀ j, 0 < N j) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ∀ x ∈ euclideanBox a b, 0 ≤ g x) :
    0 ≤ tensorTrapezoidalQuad a b N g := by
  rw [tensorTrapezoidalQuad_def]
  refine Finset.sum_nonneg fun idx _ ↦ ?_
  exact mul_nonneg (tensorTrapezoidalWeight_nonneg hab N idx)
    (hg _ (tensorTrapezoidalNode_mem_euclideanBox hab hN idx))

/-- **Fubini factorization** of `tensorTrapezoidalQuad` on separable product integrands
`g(x) = ∏_{j=1}^d f_j(x_j)` into a product of 1D composite trapezoidal rules. -/
theorem tensorTrapezoidalQuad_prod {d : ℕ} (a b : Fin d → ℝ) (N : Fin d → ℕ)
    (hN : ∀ j, 0 < N j) (f : Fin d → ℝ → ℝ) :
    tensorTrapezoidalQuad a b N (fun x ↦ ∏ j : Fin d, f j (x j)) =
      ∏ j : Fin d, intervalIntegral.compositeTrapezoidal (f j) (a j) (b j) (N j) := by
  have h1d (j : Fin d) :
      intervalIntegral.compositeTrapezoidal (f j) (a j) (b j) (N j) =
        ∑ i : Fin (N j + 1),
          trapezoidalWeight1D (a j) (b j) (N j) i *
            f j (intervalIntegral.trapezoidalNode (a j) (b j) (N j) i) :=
    (sum_trapezoidalWeight1D_mul_eq_compositeTrapezoidal (f j) (a j) (b j) (hN j)).symm
  simp_rw [h1d]
  rw [Fintype.prod_sum, tensorTrapezoidalQuad_def]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [tensorTrapezoidalWeight_def, ← Finset.prod_mul_distrib]
  rfl

/-- **Exactness on constant functions**: for `∀ j, 0 < N j`,
`tensorTrapezoidalQuad a b N (fun _ ↦ c) = (∏ j, (b j - a j)) * c`. -/
theorem tensorTrapezoidalQuad_const {d : ℕ} (a b : Fin d → ℝ) (N : Fin d → ℕ)
    (hN : ∀ j, 0 < N j) (c : ℝ) :
    tensorTrapezoidalQuad a b N (fun _ ↦ c) = (∏ j : Fin d, (b j - a j)) * c := by
  have h1 : tensorTrapezoidalQuad a b N (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) =
      ∏ j : Fin d, (b j - a j) := by
    have hp := tensorTrapezoidalQuad_prod a b N hN (fun _ _ ↦ (1 : ℝ))
    simp only [Finset.prod_const_one] at hp
    rw [hp]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.compositeTrapezoidal_const 1 (a j) (b j) (hN j).ne', mul_one]
  have hsmul := tensorTrapezoidalQuad_smul a b N c (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))
  simp only [mul_one] at hsmul
  rw [hsmul, h1, mul_comm]

/-- Single-coordinate quadrature formula obtained by setting all other factors to `1` in
`tensorTrapezoidalQuad_prod`. -/
private lemma tensorTrapezoidalQuad_coord {d : ℕ} (a b : Fin d → ℝ) (N : Fin d → ℕ)
    (hN : ∀ j, 0 < N j) (k : Fin d) (φ : ℝ → ℝ) :
    tensorTrapezoidalQuad a b N (fun x ↦ φ (x k)) =
      (∏ j ∈ Finset.univ.erase k, (b j - a j)) *
        intervalIntegral.compositeTrapezoidal φ (a k) (b k) (N k) := by
  classical
  let f : ∀ j : Fin d, ℝ → ℝ := fun j t ↦ if j = k then φ t else 1
  have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦ φ (x k)) =
      fun x ↦ ∏ j : Fin d, f j (x j) := by
    ext x
    simp [f]
  rw [hfun, tensorTrapezoidalQuad_prod a b N hN f,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    have hfj : f j = fun _ ↦ 1 := by
      ext t
      simp [f, hjk]
    rw [hfj, intervalIntegral.compositeTrapezoidal_const 1 (a j) (b j) (hN j).ne', mul_one]
  · have hfk : f k = φ := by
      ext t
      simp [f]
    rw [hfk]

/-- **Exactness on coordinate-wise affine functions**: for `∀ j, 0 < N j`,
`tensorTrapezoidalQuad` integrates `g(x) = c₀ + ∑_{k=1}^d c_k x_k` exactly over
`∏_{j=1}^d [a_j, b_j]`. -/
theorem tensorTrapezoidalQuad_exact_affine {d : ℕ} (a b : Fin d → ℝ) (N : Fin d → ℕ)
    (hN : ∀ j, 0 < N j) (c₀ : ℝ) (c : Fin d → ℝ) :
    tensorTrapezoidalQuad a b N (fun x ↦ c₀ + ∑ k : Fin d, c k * x k) =
      (∏ j : Fin d, (b j - a j)) * c₀ +
        ∑ k : Fin d, (∏ j ∈ Finset.univ.erase k, (b j - a j)) *
          ∫ t in a k..b k, c k * t := by
  rw [tensorTrapezoidalQuad_add, tensorTrapezoidalQuad_const a b N hN c₀]
  congr 1
  have hsum :
      tensorTrapezoidalQuad a b N (fun x ↦ ∑ k : Fin d, c k * x k) =
        ∑ k : Fin d, tensorTrapezoidalQuad a b N (fun x ↦ c k * x k) := by
    simp only [tensorTrapezoidalQuad_def, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hsum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [tensorTrapezoidalQuad_coord a b N hN k (fun t ↦ c k * t)]
  congr 1
  simpa only [add_zero] using intervalIntegral.compositeTrapezoidal_affine (c k) 0 (a k) (b k)
    (hN k).ne'

end TensorTrapezoidal

/-! ### 2. Discrete EVMDOT Loss, Algorithm 1 Update, and GeLU Activation -/

section DiscreteEVMDOT

/-- Discrete trajectory Helmholtz free energy `ℱ^{(m)}(t_k)` evaluated via tensor-product
composite trapezoidal quadrature (`\label{eq:7}`, `ws-m3as.tex` lines 290--293):
`∑_h W_h ρ(x_h) (ln ρ(x_h) + ψ(x_h))`. -/
noncomputable def discreteTrajectoryFreeEnergy {d : ℕ} (a b : Fin d → ℝ) (N : Fin d → ℕ)
    (ρ ψ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  tensorTrapezoidalQuad a b N (fun x ↦ ρ x * (Real.log (ρ x) + ψ x))

/-- Definitional expansion of `discreteTrajectoryFreeEnergy`. -/
theorem discreteTrajectoryFreeEnergy_def {d : ℕ} (a b : Fin d → ℝ) (N : Fin d → ℕ)
    (ρ ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    discreteTrajectoryFreeEnergy a b N ρ ψ =
      tensorTrapezoidalQuad a b N (fun x ↦ ρ x * (Real.log (ρ x) + ψ x)) := by
  rfl

/-- Discrete trajectory dissipation functional `𝒟^{(m)}(t_k)` evaluated via tensor-product
composite trapezoidal quadrature (`\label{eq:7}`, `ws-m3as.tex` line 294):
`∑_h W_h ρ(x_h) ‖∇ ln ρ(x_h) + ∇ ψ(x_h)‖₂²`. -/
noncomputable def discreteTrajectoryDissipation {d : ℕ} (a b : Fin d → ℝ) (N : Fin d → ℕ)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradLogρ gradψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  tensorTrapezoidalQuad a b N (fun x ↦ ρ x * ‖gradLogρ x + gradψ x‖ ^ 2)

/-- Definitional expansion of `discreteTrajectoryDissipation`. -/
theorem discreteTrajectoryDissipation_def {d : ℕ} (a b : Fin d → ℝ) (N : Fin d → ℕ)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradLogρ gradψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    discreteTrajectoryDissipation a b N ρ gradLogρ gradψ =
      tensorTrapezoidalQuad a b N (fun x ↦ ρ x * ‖gradLogρ x + gradψ x‖ ^ 2) := by
  rfl

/-- Nonnegativity of `discreteTrajectoryDissipation` whenever `a ≤ b`, `∀ j, 0 < N j`, and
`ρ ≥ 0` on `euclideanBox a b`. -/
theorem discreteTrajectoryDissipation_nonneg {d : ℕ} {a b : Fin d → ℝ} (hab : a ≤ b)
    {N : Fin d → ℕ} (hN : ∀ j, 0 < N j) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : ∀ x ∈ euclideanBox a b, 0 ≤ ρ x)
    (gradLogρ gradψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    0 ≤ discreteTrajectoryDissipation a b N ρ gradLogρ gradψ := by
  rw [discreteTrajectoryDissipation_def]
  exact tensorTrapezoidalQuad_nonneg hab hN fun x hx ↦
    mul_nonneg (hρ x hx) (sq_nonneg _)

/-- Discrete energy-dissipation trajectory loss `ℒ^{(m)}` combining spatial and temporal
composite trapezoidal rules over `K + 1` time nodes `t_0, …, t_K` (`\label{eq:8}`,
`ws-m3as.tex` lines 303--307):
`(F(t_K) - F(t_0) + ∑_{k=0}^{K-1} (σ^2 / 4) (t_{k+1} - t_k) (D(t_k) + D(t_{k+1})))^2`. -/
noncomputable def discreteTrajectoryLoss {K : ℕ} (σ : ℝ) (t F_vals D_vals : Fin (K + 1) → ℝ) : ℝ :=
  (F_vals (Fin.last K) - F_vals 0 +
    ∑ k : Fin K, (σ ^ 2 / 4) * (t k.succ - t k.castSucc) *
      (D_vals k.castSucc + D_vals k.succ)) ^ 2

/-- Definitional expansion of `discreteTrajectoryLoss`. -/
theorem discreteTrajectoryLoss_def {K : ℕ} (σ : ℝ) (t F_vals D_vals : Fin (K + 1) → ℝ) :
    discreteTrajectoryLoss σ t F_vals D_vals =
      (F_vals (Fin.last K) - F_vals 0 +
        ∑ k : Fin K, (σ ^ 2 / 4) * (t k.succ - t k.castSucc) *
          (D_vals k.castSucc + D_vals k.succ)) ^ 2 := by
  rfl

/-- Nonnegativity of `discreteTrajectoryLoss`. -/
theorem discreteTrajectoryLoss_nonneg {K : ℕ} (σ : ℝ) (t F_vals D_vals : Fin (K + 1) → ℝ) :
    0 ≤ discreteTrajectoryLoss σ t F_vals D_vals :=
  sq_nonneg _

/-- Weighted total EVMDOT training loss `ℒ = ∑_{m=1}^M λ^{(m)} ℒ^{(m)}` (`ws-m3as.tex`
line 310 and Algorithm 1 line 605). -/
def discreteTotalLoss {M : ℕ} (weights losses : Fin M → ℝ) : ℝ :=
  ∑ m : Fin M, weights m * losses m

/-- Definitional expansion of `discreteTotalLoss`. -/
theorem discreteTotalLoss_def {M : ℕ} (weights losses : Fin M → ℝ) :
    discreteTotalLoss weights losses = ∑ m : Fin M, weights m * losses m := by
  rfl

/-- With uniform trajectory weights `λ^{(m)} ≡ 1` (Appendix A.4, `ws-m3as.tex` line 614),
`discreteTotalLoss` reduces to the unweighted sum of trajectory losses. -/
theorem discreteTotalLoss_uniformWeights {M : ℕ} (losses : Fin M → ℝ) :
    discreteTotalLoss (fun _ ↦ 1) losses = ∑ m : Fin M, losses m := by
  simp [discreteTotalLoss_def]

/-- Nonnegativity of `discreteTotalLoss` when all trajectory weights and losses are
nonnegative. -/
theorem discreteTotalLoss_nonneg {M : ℕ} {weights losses : Fin M → ℝ}
    (hw : ∀ m, 0 ≤ weights m) (hl : ∀ m, 0 ≤ losses m) :
    0 ≤ discreteTotalLoss weights losses := by
  rw [discreteTotalLoss_def]
  exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hw m) (hl m)

/-- **Zero-loss characterization**: for strictly positive trajectory weights `0 < λ^{(m)}` and
nonnegative trajectory losses `0 ≤ ℒ^{(m)}`, the total loss vanishes if and only if every
individual trajectory loss vanishes. -/
theorem discreteTotalLoss_eq_zero_iff {M : ℕ} {weights losses : Fin M → ℝ}
    (hw : ∀ m, 0 < weights m) (hl : ∀ m, 0 ≤ losses m) :
    discreteTotalLoss weights losses = 0 ↔ ∀ m, losses m = 0 := by
  rw [discreteTotalLoss_def,
    Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ mul_nonneg (hw m).le (hl m)]
  refine ⟨fun h m ↦ ?_, fun h m _ ↦ by rw [h m, mul_zero]⟩
  rcases mul_eq_zero.mp (h m (Finset.mem_univ m)) with hwm | hlm
  · exact absurd hwm (hw m).ne'
  · exact hlm

/-- One gradient descent parameter update step `θ_ψ ← θ_ψ - η ∇_{θ_ψ} ℒ` in Algorithm 1
(`\label{alg:1}`, `ws-m3as.tex` line 607). -/
def evmdotGradientStep {P : Type*} [Sub P] [SMul ℝ P] (θ : P) (η : ℝ) (gradL : P) : P :=
  θ - η • gradL

/-- Definitional expansion of `evmdotGradientStep`. -/
theorem evmdotGradientStep_def {P : Type*} [Sub P] [SMul ℝ P] (θ : P) (η : ℝ) (gradL : P) :
    evmdotGradientStep θ η gradL = θ - η • gradL := by
  rfl

/-- Gaussian Error Linear Unit (GeLU) activation `GeLU(x) = x (1 + erf(x / √2)) / 2` used in the
3-hidden-layer potential network (`ws-m3as.tex`, Appendix A.4, line 614). -/
noncomputable def geluActivation (x : ℝ) : ℝ :=
  x * (1 + TauCeti.Real.erf (x / Real.sqrt 2)) / 2

/-- Definitional expansion of `geluActivation`. -/
theorem geluActivation_def (x : ℝ) :
    geluActivation x = x * (1 + TauCeti.Real.erf (x / Real.sqrt 2)) / 2 := by
  rfl

@[simp, grind =]
theorem geluActivation_zero : geluActivation 0 = 0 := by
  simp [geluActivation_def]

/-- `geluActivation` is nonnegative for every `x ≥ 0`. -/
theorem geluActivation_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ geluActivation x := by
  rw [geluActivation_def]
  have harg : 0 ≤ x / Real.sqrt 2 := div_nonneg hx (Real.sqrt_nonneg 2)
  have herf : 0 ≤ TauCeti.Real.erf (x / Real.sqrt 2) := TauCeti.Real.erf_nonneg harg
  positivity

/-- Smoothness (`C^∞`) of the error function `TauCeti.Real.erf`. -/
private lemma contDiff_tauCeti_erf : ContDiff ℝ (⊤ : ℕ∞) TauCeti.Real.erf := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨TauCeti.Real.differentiable_erf, ?_⟩
  rw [TauCeti.Real.deriv_erf]
  fun_prop

/-- Smoothness (`C^∞`) of `geluActivation` on `ℝ`. -/
theorem contDiff_geluActivation : ContDiff ℝ (⊤ : ℕ∞) geluActivation := by
  have hfun : geluActivation =
      fun x : ℝ ↦ x * (1 + TauCeti.Real.erf (x / Real.sqrt 2)) / 2 :=
    funext geluActivation_def
  rw [hfun]
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ x / Real.sqrt 2) :=
    contDiff_id.div_const (Real.sqrt 2)
  have herf_comp : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ TauCeti.Real.erf (x / Real.sqrt 2)) :=
    contDiff_tauCeti_erf.comp hlin
  exact (contDiff_id.mul (contDiff_const.add herf_comp)).div_const 2

end DiscreteEVMDOT

/-! ### 3. 2D Gaussian Kernel Density Estimation and Variance Regularization -/

section KDERegularization

/-- Scott's rule bandwidth selector `h = s * N^(-1/6)` in `d = 2` dimensions
(`ws-m3as.tex`, Section 3.3, line 442). -/
noncomputable def scottsBandwidth1D (sampleStd : ℝ) (N : ℕ) : ℝ :=
  sampleStd * (N : ℝ) ^ (-(1 / 6 : ℝ))

/-- Definitional expansion of `scottsBandwidth1D`. -/
theorem scottsBandwidth1D_def (sampleStd : ℝ) (N : ℕ) :
    scottsBandwidth1D sampleStd N = sampleStd * (N : ℝ) ^ (-(1 / 6 : ℝ)) := by
  rfl

/-- Strict positivity of `scottsBandwidth1D` when `0 < sampleStd` and `0 < N`. -/
theorem scottsBandwidth1D_pos {sampleStd : ℝ} (hs : 0 < sampleStd) {N : ℕ} (hN : 0 < N) :
    0 < scottsBandwidth1D sampleStd N := by
  rw [scottsBandwidth1D_def]
  exact mul_pos hs (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _)

/-- Two-dimensional product-Gaussian kernel density estimator `\hat{ρ}(x)` (`\label{eq:14}`,
`ws-m3as.tex` lines 435--440):
`(1 / N) ∑_{i=1}^N (1 / (2 π h_1 h_2))
  exp(-(x_1 - x_1^{(i)})^2 / (2 h_1^2) - (x_2 - x_2^{(i)})^2 / (2 h_2^2))`. -/
noncomputable def gaussianKDE2D {N : ℕ} (samples : Fin N → EuclideanSpace ℝ (Fin 2))
    (h₁ h₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N,
    (1 / (2 * Real.pi * h₁ * h₂)) *
      Real.exp (-((x 0 - samples i 0) ^ 2 / (2 * h₁ ^ 2)) -
        (x 1 - samples i 1) ^ 2 / (2 * h₂ ^ 2))

/-- Definitional expansion of `gaussianKDE2D`. -/
theorem gaussianKDE2D_def {N : ℕ} (samples : Fin N → EuclideanSpace ℝ (Fin 2))
    (h₁ h₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gaussianKDE2D samples h₁ h₂ x =
      (1 / (N : ℝ)) * ∑ i : Fin N,
        (1 / (2 * Real.pi * h₁ * h₂)) *
          Real.exp (-((x 0 - samples i 0) ^ 2 / (2 * h₁ ^ 2)) -
            (x 1 - samples i 1) ^ 2 / (2 * h₂ ^ 2)) := by
  rfl

/-- Strict positivity of `gaussianKDE2D` everywhere on `ℝ²` whenever `0 < N`, `0 < h₁`, and
`0 < h₂`. -/
theorem gaussianKDE2D_pos {N : ℕ} (hN : 0 < N) (samples : Fin N → EuclideanSpace ℝ (Fin 2))
    {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (x : EuclideanSpace ℝ (Fin 2)) :
    0 < gaussianKDE2D samples h₁ h₂ x := by
  rw [gaussianKDE2D_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpref : 0 < 1 / (N : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hN)
  have hnorm : 0 < 1 / (2 * Real.pi * h₁ * h₂) := by positivity
  have hnonempty : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)
  refine mul_pos hpref (Finset.sum_pos (fun i _ ↦ ?_) hnonempty)
  exact mul_pos hnorm (Real.exp_pos _)

/-- Smoothness (`C^∞`) of `gaussianKDE2D` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_gaussianKDE2D {N : ℕ} (samples : Fin N → EuclideanSpace ℝ (Fin 2))
    (h₁ h₂ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (gaussianKDE2D samples h₁ h₂) := by
  have hfun : gaussianKDE2D samples h₁ h₂ =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        (1 / (N : ℝ)) * ∑ i : Fin N,
          (1 / (2 * Real.pi * h₁ * h₂)) *
            Real.exp (-((x 0 - samples i 0) ^ 2 / (2 * h₁ ^ 2)) -
              (x 1 - samples i 1) ^ 2 / (2 * h₂ ^ 2)) :=
    funext (gaussianKDE2D_def samples h₁ h₂)
  rw [hfun]
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  refine contDiff_const.mul (ContDiff.sum fun i _ ↦ contDiff_const.mul (Real.contDiff_exp.comp ?_))
  exact (((h0.sub contDiff_const).pow 2).div_const (2 * h₁ ^ 2)).neg.sub
    (((h1.sub contDiff_const).pow 2).div_const (2 * h₂ ^ 2))

/-- Shifted 1D Gaussian integrability on `ℝ`. -/
private lemma integrable_shifted_gaussian_1d (μ : ℝ) {h : ℝ} (hh : 0 < h) :
    Integrable (fun u : ℝ ↦ Real.exp (-((u - μ) ^ 2 / (2 * h ^ 2)))) volume := by
  have hb : 0 < 1 / (2 * h ^ 2) := by positivity
  have hint0 : Integrable (fun u : ℝ ↦ Real.exp (-(1 / (2 * h ^ 2)) * u ^ 2)) volume :=
    integrable_exp_neg_mul_sq hb
  have hint1 := hint0.comp_sub_right μ
  refine hint1.congr (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only [Function.comp_apply]
  ring_nf

/-- Shifted 1D Gaussian normalization `∫ u : ℝ, exp(-(u - μ)^2 / (2 h^2)) = √(2 π) * h`. -/
private lemma integral_shifted_gaussian_1d (μ : ℝ) {h : ℝ} (hh : 0 < h) :
    ∫ u : ℝ, Real.exp (-((u - μ) ^ 2 / (2 * h ^ 2))) = Real.sqrt (2 * Real.pi) * h := by
  have hshift :
      (∫ u : ℝ, Real.exp (-((u - μ) ^ 2 / (2 * h ^ 2)))) =
        ∫ u : ℝ, Real.exp (-(1 / (2 * h ^ 2)) * u ^ 2) := by
    have hs := MeasureTheory.integral_sub_right_eq_self (μ := volume)
      (fun u : ℝ ↦ Real.exp (-(1 / (2 * h ^ 2)) * u ^ 2)) μ
    refine Eq.trans ?_ hs
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    ring_nf
  have hdiv : Real.pi / (1 / (2 * h ^ 2)) = (2 * Real.pi) * h ^ 2 := by field_simp
  rw [hshift, integral_gaussian (1 / (2 * h ^ 2)), hdiv,
    Real.sqrt_mul (by positivity) (h ^ 2), Real.sqrt_sq hh.le]

/-- Single 2D Gaussian kernel component on `ℝ × ℝ` integrates to `1`. -/
private lemma integral_gaussianKernel2D_prod (μ₁ μ₂ : ℝ) {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    (Integrable (fun p : ℝ × ℝ ↦
        (1 / (2 * Real.pi * h₁ * h₂)) *
          Real.exp (-((p.1 - μ₁) ^ 2 / (2 * h₁ ^ 2)) - (p.2 - μ₂) ^ 2 / (2 * h₂ ^ 2)))
      volume) ∧
      (∫ p : ℝ × ℝ,
        (1 / (2 * Real.pi * h₁ * h₂)) *
          Real.exp (-((p.1 - μ₁) ^ 2 / (2 * h₁ ^ 2)) - (p.2 - μ₂) ^ 2 / (2 * h₂ ^ 2))) = 1 := by
  let f₁ : ℝ → ℝ := fun u ↦ (1 / (Real.sqrt (2 * Real.pi) * h₁)) *
    Real.exp (-((u - μ₁) ^ 2 / (2 * h₁ ^ 2)))
  let f₂ : ℝ → ℝ := fun v ↦ (1 / (Real.sqrt (2 * Real.pi) * h₂)) *
    Real.exp (-((v - μ₂) ^ 2 / (2 * h₂ ^ 2)))
  have hf₁_int : Integrable f₁ volume :=
    (integrable_shifted_gaussian_1d μ₁ hh₁).const_mul _
  have hf₂_int : Integrable f₂ volume :=
    (integrable_shifted_gaussian_1d μ₂ hh₂).const_mul _
  have hprod_eq :
      (fun p : ℝ × ℝ ↦
        (1 / (2 * Real.pi * h₁ * h₂)) *
          Real.exp (-((p.1 - μ₁) ^ 2 / (2 * h₁ ^ 2)) - (p.2 - μ₂) ^ 2 / (2 * h₂ ^ 2))) =
      fun p : ℝ × ℝ ↦ f₁ p.1 * f₂ p.2 := by
    ext ⟨u, v⟩
    simp only [f₁, f₂, sub_eq_add_neg, Real.exp_add]
    have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
      Real.mul_self_sqrt (by positivity)
    calc
      (1 / (2 * Real.pi * h₁ * h₂)) *
          (Real.exp (-((u - μ₁) ^ 2 / (2 * h₁ ^ 2))) *
            Real.exp (-((v - μ₂) ^ 2 / (2 * h₂ ^ 2))))
          = (1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) * h₁ * h₂)) *
              (Real.exp (-((u - μ₁) ^ 2 / (2 * h₁ ^ 2))) *
                Real.exp (-((v - μ₂) ^ 2 / (2 * h₂ ^ 2)))) := by
            rw [hsq]
      _ = ((1 / (Real.sqrt (2 * Real.pi) * h₁)) * Real.exp (-((u - μ₁) ^ 2 / (2 * h₁ ^ 2)))) *
            ((1 / (Real.sqrt (2 * Real.pi) * h₂)) * Real.exp (-((v - μ₂) ^ 2 / (2 * h₂ ^ 2)))) := by
            ring
  rw [hprod_eq]
  refine ⟨hf₁_int.mul_prod hf₂_int, ?_⟩
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_mul f₁ f₂]
  have hi₁ : ∫ u : ℝ, f₁ u = 1 := by
    simp only [f₁, integral_const_mul, integral_shifted_gaussian_1d μ₁ hh₁]
    have hne : Real.sqrt (2 * Real.pi) * h₁ ≠ 0 := by positivity
    field_simp
  have hi₂ : ∫ v : ℝ, f₂ v = 1 := by
    simp only [f₂, integral_const_mul, integral_shifted_gaussian_1d μ₂ hh₂]
    have hne : Real.sqrt (2 * Real.pi) * h₂ ≠ 0 := by positivity
    field_simp
  rw [hi₁, hi₂, mul_one]

/-- **Exact unit-mass normalization** of the 2D Gaussian kernel density estimator
`gaussianKDE2D`: for `0 < N`, `0 < h₁`, and `0 < h₂`,
`∫ x : EuclideanSpace ℝ (Fin 2), gaussianKDE2D samples h₁ h₂ x = 1`. -/
theorem integral_gaussianKDE2D_eq_one {N : ℕ} (hN : 0 < N)
    (samples : Fin N → EuclideanSpace ℝ (Fin 2)) {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    ∫ x : EuclideanSpace ℝ (Fin 2), gaussianKDE2D samples h₁ h₂ x = 1 := by
  let eL : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    eL.toHomeomorph.toMeasurableEquiv.trans MeasurableEquiv.finTwoArrow
  have he_mp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (MeasureTheory.volume_preserving_finTwoArrow ℝ)
  let K : Fin N → ℝ × ℝ → ℝ := fun i p ↦
    (1 / (2 * Real.pi * h₁ * h₂)) *
      Real.exp (-((p.1 - samples i 0) ^ 2 / (2 * h₁ ^ 2)) -
        (p.2 - samples i 1) ^ 2 / (2 * h₂ ^ 2))
  have hK_props (i : Fin N) : Integrable (K i) volume ∧ ∫ p : ℝ × ℝ, K i p = 1 :=
    integral_gaussianKernel2D_prod (samples i 0) (samples i 1) hh₁ hh₂
  have hcomp_eq :
      gaussianKDE2D samples h₁ h₂ = fun x ↦ (1 / (N : ℝ)) * ∑ i : Fin N, K i (e x) := by
    ext x
    simp only [gaussianKDE2D_def, K, e, eL, Homeomorph.toMeasurableEquiv_coe,
      ContinuousLinearEquiv.coe_toHomeomorph, MeasurableEquiv.trans_apply,
      MeasurableEquiv.finTwoArrow_apply]
    rfl
  have he_int : (∫ x : EuclideanSpace ℝ (Fin 2), ∑ i : Fin N, K i (e x)) =
      ∫ p : ℝ × ℝ, ∑ i : Fin N, K i p :=
    he_mp.integral_comp' (g := fun p : ℝ × ℝ ↦ ∑ i : Fin N, K i p)
  have hsum_int : (∫ p : ℝ × ℝ, ∑ i : Fin N, K i p) = ∑ i : Fin N, ∫ p : ℝ × ℝ, K i p := by
    suffices h : ∀ s : Finset (Fin N),
        (∫ p : ℝ × ℝ, ∑ i ∈ s, K i p) = ∑ i ∈ s, ∫ p : ℝ × ℝ, K i p from h Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have hs_int : Integrable (fun p : ℝ × ℝ ↦ ∑ i ∈ s, K i p) volume := by
        clear ha ih
        induction s using Finset.induction_on with
        | empty => simp
        | @insert b t hb iht =>
          have heq : (fun p : ℝ × ℝ ↦ ∑ i ∈ insert b t, K i p) =
              fun p : ℝ × ℝ ↦ K b p + ∑ i ∈ t, K i p := by
            ext p
            exact Finset.sum_insert hb
          rw [heq]
          exact (hK_props b).1.add iht
      rw [integral_add (hK_props a).1 hs_int, ih]
  rw [hcomp_eq, integral_const_mul, he_int, hsum_int]
  simp only [fun i ↦ (hK_props i).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  field_simp

/-- Density-weighted spatial expectation `𝔼_ρ[f] = ∫_Ω ρ(x) f(x) dx` (`\label{eq:15}`,
`ws-m3as.tex` line 452). -/
noncomputable def densityWeightedMean {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x in Ω, ρ x * f x

/-- Definitional expansion of `densityWeightedMean`. -/
theorem densityWeightedMean_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ f : EuclideanSpace ℝ (Fin d) → ℝ) :
    densityWeightedMean Ω ρ f = ∫ x in Ω, ρ x * f x := by
  rfl

/-- Density-weighted spatial variance `∫_Ω ρ(x) (f(x) - 𝔼_ρ[f])^2 dx` (`\label{eq:15}`,
`ws-m3as.tex` line 449). -/
noncomputable def densityWeightedVariance {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x in Ω, ρ x * (f x - densityWeightedMean Ω ρ f) ^ 2

/-- Definitional expansion of `densityWeightedVariance`. -/
theorem densityWeightedVariance_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ f : EuclideanSpace ℝ (Fin d) → ℝ) :
    densityWeightedVariance Ω ρ f =
      ∫ x in Ω, ρ x * (f x - densityWeightedMean Ω ρ f) ^ 2 := by
  rfl

/-- Nonnegativity of `densityWeightedVariance` whenever `Ω` is measurable and `ρ ≥ 0` on `Ω`. -/
theorem densityWeightedVariance_nonneg {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ∀ x ∈ Ω, 0 ≤ ρ x)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ densityWeightedVariance Ω ρ f := by
  rw [densityWeightedVariance_def]
  exact setIntegral_nonneg hΩ fun x hx ↦ mul_nonneg (hρ x hx) (sq_nonneg _)

/-- Printed variance regularization term in `\label{eq:15}` (`ws-m3as.tex` lines 449--452) with
`Δ_m(x) = ψ(x) - ln ρ(x)`. -/
noncomputable def printedRegularizationTerm {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ ψ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  densityWeightedVariance Ω ρ (fun x ↦ ψ x - Real.log (ρ x))

/-- Definitional expansion of `printedRegularizationTerm`. -/
theorem printedRegularizationTerm_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    printedRegularizationTerm Ω ρ ψ =
      ∫ x in Ω, ρ x * ((ψ x - Real.log (ρ x)) -
        ∫ y in Ω, ρ y * (ψ y - Real.log (ρ y))) ^ 2 := by
  rfl

/-- Nonnegativity of `printedRegularizationTerm` whenever `Ω` is measurable and `ρ ≥ 0` on `Ω`. -/
theorem printedRegularizationTerm_nonneg {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ∀ x ∈ Ω, 0 ≤ ρ x)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ printedRegularizationTerm Ω ρ ψ :=
  densityWeightedVariance_nonneg hΩ hρ _

/-- Gibbs-consistent variance regularization term with `Δ_gibbs(x) = ψ(x) + ln ρ(x)`, which
penalizes deviations from the stationary Boltzmann--Gibbs relation `ψ = -ln ρ + const`
(`ws-m3as.tex` line 454). -/
noncomputable def gibbsRegularizationTerm {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ ψ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  densityWeightedVariance Ω ρ (fun x ↦ ψ x + Real.log (ρ x))

/-- Definitional expansion of `gibbsRegularizationTerm`. -/
theorem gibbsRegularizationTerm_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    gibbsRegularizationTerm Ω ρ ψ =
      ∫ x in Ω, ρ x * ((ψ x + Real.log (ρ x)) -
        ∫ y in Ω, ρ y * (ψ y + Real.log (ρ y))) ^ 2 := by
  rfl

/-- Nonnegativity of `gibbsRegularizationTerm` whenever `Ω` is measurable and `ρ ≥ 0` on `Ω`. -/
theorem gibbsRegularizationTerm_nonneg {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ∀ x ∈ Ω, 0 ≤ ρ x)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ gibbsRegularizationTerm Ω ρ ψ :=
  densityWeightedVariance_nonneg hΩ hρ _

/-- **Weighted variance identity**: for a probability density `ρ` on `Ω`
(`∫_{x ∈ Ω} ρ(x) dx = 1`),
`∫_{x ∈ Ω} ρ(x) (f(x) - ∫_{y ∈ Ω} ρ(y) f(y))^2 =
  (∫_{x ∈ Ω} ρ(x) f(x)^2) - (∫_{y ∈ Ω} ρ(y) f(y))^2`. -/
theorem integral_mul_sub_weightedMean_sq {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {ρ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_mass : ∫ x in Ω, ρ x = 1)
    (hρ_int : IntegrableOn ρ Ω volume)
    (hρf_int : IntegrableOn (fun x ↦ ρ x * f x) Ω volume)
    (hρf2_int : IntegrableOn (fun x ↦ ρ x * f x ^ 2) Ω volume) :
    (∫ x in Ω, ρ x * (f x - ∫ y in Ω, ρ y * f y) ^ 2) =
      (∫ x in Ω, ρ x * f x ^ 2) - (∫ y in Ω, ρ y * f y) ^ 2 := by
  set μ : ℝ := ∫ y in Ω, ρ y * f y
  have hexp :
      (fun x ↦ ρ x * (f x - μ) ^ 2) =
        fun x ↦ (ρ x * f x ^ 2 - 2 * μ * (ρ x * f x)) + μ ^ 2 * ρ x := by
    ext x
    ring
  have h1 : Integrable (fun x ↦ ρ x * f x ^ 2 - 2 * μ * (ρ x * f x)) (volume.restrict Ω) :=
    hρf2_int.sub (hρf_int.const_mul (2 * μ))
  have h2 : Integrable (fun x ↦ μ ^ 2 * ρ x) (volume.restrict Ω) :=
    hρ_int.const_mul (μ ^ 2)
  rw [hexp, integral_add h1 h2, integral_sub hρf2_int (hρf_int.const_mul (2 * μ)),
    integral_const_mul, integral_const_mul, hρ_mass]
  change (∫ x in Ω, ρ x * f x ^ 2) - 2 * μ * μ + μ ^ 2 * 1 =
    (∫ x in Ω, ρ x * f x ^ 2) - μ ^ 2
  ring

/-- **Exact vanishing of `gibbsRegularizationTerm` on the Boltzmann--Gibbs potential**:
when `∫_{x ∈ Ω} ρ(x) dx = 1` and `ψ(x) = -ln ρ(x) + c`, `gibbsRegularizationTerm Ω ρ ψ = 0`. -/
theorem gibbsRegularizationTerm_neg_log_add_const {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_mass : ∫ x in Ω, ρ x = 1) (c : ℝ) :
    gibbsRegularizationTerm Ω ρ (fun x ↦ -Real.log (ρ x) + c) = 0 := by
  rw [gibbsRegularizationTerm_def]
  have hcancel : ∀ x, (-Real.log (ρ x) + c) + Real.log (ρ x) = c := fun x ↦ by ring
  have hconst_int : (∫ y in Ω, ρ y * c) = c := by
    have hcomm : (fun y ↦ ρ y * c) = fun y ↦ c * ρ y := funext fun y ↦ mul_comm _ _
    rw [hcomm, integral_const_mul, hρ_mass, mul_one]
  simp only [hcancel, hconst_int, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, integral_zero]

/-- **Exact non-vanishing formula for `printedRegularizationTerm` on the Boltzmann--Gibbs
potential**: when `∫_{x ∈ Ω} ρ(x) dx = 1` and `ψ(x) = -ln ρ(x) + c`, the printed functional in
`\label{eq:15}` equals `4 * Var_ρ(ln ρ)` rather than `0`. -/
theorem printedRegularizationTerm_neg_log_add_const {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_mass : ∫ x in Ω, ρ x = 1)
    (hρ_int : IntegrableOn ρ Ω volume)
    (hρlog_int : IntegrableOn (fun x ↦ ρ x * Real.log (ρ x)) Ω volume) (c : ℝ) :
    printedRegularizationTerm Ω ρ (fun x ↦ -Real.log (ρ x) + c) =
      4 * ∫ x in Ω, ρ x * (Real.log (ρ x) - ∫ y in Ω, ρ y * Real.log (ρ y)) ^ 2 := by
  rw [printedRegularizationTerm_def]
  have hdiff : ∀ x, (-Real.log (ρ x) + c) - Real.log (ρ x) = -2 * Real.log (ρ x) + c :=
    fun x ↦ by ring
  have hmean :
      (∫ y in Ω, ρ y * (-2 * Real.log (ρ y) + c)) =
        -2 * (∫ y in Ω, ρ y * Real.log (ρ y)) + c := by
    have hsplit :
        (fun y ↦ ρ y * (-2 * Real.log (ρ y) + c)) =
          fun y ↦ (-2) * (ρ y * Real.log (ρ y)) + c * ρ y := by
      ext y
      ring
    have h1 : Integrable (fun y ↦ (-2) * (ρ y * Real.log (ρ y))) (volume.restrict Ω) :=
      hρlog_int.const_mul (-2)
    have h2 : Integrable (fun y ↦ c * ρ y) (volume.restrict Ω) :=
      hρ_int.const_mul c
    rw [hsplit, integral_add h1 h2, integral_const_mul, integral_const_mul, hρ_mass]
    ring
  simp_rw [hdiff]
  rw [hmean, ← integral_const_mul (μ := volume.restrict Ω) 4]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  ring

/-- Explicit strictly positive density `ρ(x) = 1 / 2 + x_0` on the 2D unit box `[0, 1]^2`
demonstrating the sign discrepancy in `\label{eq:15}`. -/
noncomputable def witnessPositiveDensity2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 / 2 + x 0

/-- Definitional expansion of `witnessPositiveDensity2D`. -/
theorem witnessPositiveDensity2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    witnessPositiveDensity2D x = 1 / 2 + x 0 := by
  rfl

/-- `witnessPositiveDensity2D` is strictly positive on the unit box `[0, 1]^2`. -/
theorem witnessPositiveDensity2D_pos {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ euclideanBox (fun _ : Fin 2 ↦ 0) (fun _ : Fin 2 ↦ 1)) :
    0 < witnessPositiveDensity2D x := by
  have hx0 : 0 ≤ x 0 := ((mem_euclideanBox_iff.mp hx) 0).1
  rw [witnessPositiveDensity2D_def]
  linarith

/-- `witnessPositiveDensity2D` has total integral `1` on the unit box `[0, 1]^2`. -/
theorem integral_witnessPositiveDensity2D_unitBox :
    ∫ x in euclideanBox (fun _ : Fin 2 ↦ 0) (fun _ : Fin 2 ↦ 1),
      witnessPositiveDensity2D x = 1 := by
  let a : Fin 2 → ℝ := fun _ ↦ 0
  let b : Fin 2 → ℝ := fun _ ↦ 1
  let eL : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    eL.toHomeomorph.toMeasurableEquiv.trans MeasurableEquiv.finTwoArrow
  have he_mp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (MeasureTheory.volume_preserving_finTwoArrow ℝ)
  have hpre : e ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = euclideanBox a b := by
    ext x
    simp only [mem_preimage, Set.mem_prod, Set.mem_Icc, mem_euclideanBox_iff, a, b, e, eL,
      Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph,
      MeasurableEquiv.trans_apply, MeasurableEquiv.finTwoArrow_apply]
    constructor
    · rintro ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩ j
      fin_cases j
      · exact ⟨h0a, h0b⟩
      · exact ⟨h1a, h1b⟩
    · intro h
      exact ⟨h 0, h 1⟩
  have hfun : witnessPositiveDensity2D = fun x ↦ (1 / 2 + (e x).1) * (1 : ℝ) := by
    ext x
    simp only [witnessPositiveDensity2D_def, e, eL, Homeomorph.toMeasurableEquiv_coe,
      ContinuousLinearEquiv.coe_toHomeomorph, MeasurableEquiv.trans_apply,
      MeasurableEquiv.finTwoArrow_apply, mul_one]
    rfl
  rw [hfun, ← hpre]
  dsimp only
  rw [he_mp.setIntegral_preimage_emb e.measurableEmbedding
      (fun p : ℝ × ℝ ↦ (1 / 2 + p.1) * (1 : ℝ)) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1),
    Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod_mul (fun u : ℝ ↦ 1 / 2 + u) (fun _ : ℝ ↦ (1 : ℝ)),
    setIntegral_const, Measure.real, Real.volume_Icc,
    sub_zero, ENNReal.toReal_ofReal zero_le_one, one_smul, mul_one,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hid : IntervalIntegrable (fun x : ℝ ↦ x) volume 0 1 := continuous_id.intervalIntegrable 0 1
  rw [intervalIntegral.integral_add intervalIntegrable_const hid,
    intervalIntegral.integral_const, integral_id]
  norm_num

/-- **Strict positivity witness for the `\label{eq:15}` sign discrepancy**: on the unit box
`Ω = [0, 1]^2` with the positive normalized density `ρ(x) = 1 / 2 + x_0` and exact Gibbs
potential `ψ(x) = -ln ρ(x) + c`, `gibbsRegularizationTerm Ω ρ ψ = 0` while
`0 < printedRegularizationTerm Ω ρ ψ`. -/
theorem printedRegularizationTerm_witnessPositiveDensity2D_pos (c : ℝ) :
    gibbsRegularizationTerm (euclideanBox (fun _ : Fin 2 ↦ 0) (fun _ : Fin 2 ↦ 1))
        witnessPositiveDensity2D (fun x ↦ -Real.log (witnessPositiveDensity2D x) + c) = 0 ∧
      0 < printedRegularizationTerm (euclideanBox (fun _ : Fin 2 ↦ 0) (fun _ : Fin 2 ↦ 1))
        witnessPositiveDensity2D (fun x ↦ -Real.log (witnessPositiveDensity2D x) + c) := by
  let a : Fin 2 → ℝ := fun _ ↦ 0
  let b : Fin 2 → ℝ := fun _ ↦ 1
  let Ω := euclideanBox a b
  have hmass : ∫ x in Ω, witnessPositiveDensity2D x = 1 :=
    integral_witnessPositiveDensity2D_unitBox
  refine ⟨gibbsRegularizationTerm_neg_log_add_const hmass c, ?_⟩
  have hρ_cont : Continuous witnessPositiveDensity2D :=
    continuous_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)
  have hlog_contOn : ContinuousOn (fun x ↦ Real.log (witnessPositiveDensity2D x)) Ω :=
    fun x hx ↦ (Real.continuousAt_log (witnessPositiveDensity2D_pos hx).ne').continuousWithinAt.comp
      hρ_cont.continuousWithinAt (mapsTo_image _ _)
  have hρ_int : IntegrableOn witnessPositiveDensity2D Ω volume :=
    hρ_cont.continuousOn.integrableOn_compact (isCompact_euclideanBox a b)
  have hρlog_int : IntegrableOn (fun x ↦ witnessPositiveDensity2D x *
      Real.log (witnessPositiveDensity2D x)) Ω volume :=
    (hρ_cont.continuousOn.mul hlog_contOn).integrableOn_compact (isCompact_euclideanBox a b)
  rw [printedRegularizationTerm_neg_log_add_const hmass hρ_int hρlog_int c]
  set μ : ℝ := ∫ y in Ω, witnessPositiveDensity2D y * Real.log (witnessPositiveDensity2D y)
  let g : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ witnessPositiveDensity2D x * (Real.log (witnessPositiveDensity2D x) - μ) ^ 2
  have hg_contOn : ContinuousOn g Ω :=
    hρ_cont.continuousOn.mul ((hlog_contOn.sub continuousOn_const).pow 2)
  have hg_nn : ∀ x ∈ Ω, 0 ≤ g x := fun x hx ↦
    mul_nonneg (witnessPositiveDensity2D_pos hx).le (sq_nonneg _)
  have hg_int : IntegrableOn g Ω volume :=
    hg_contOn.integrableOn_compact (isCompact_euclideanBox a b)
  let x₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun _ ↦ 0)
  let x₁ : EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun j ↦ if j = 0 then 1 else 0)
  have hx₀_mem : x₀ ∈ Ω := by
    rw [mem_euclideanBox_iff]
    intro j
    change (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1
    norm_num
  have hx₁_mem : x₁ ∈ Ω := by
    rw [mem_euclideanBox_iff]
    intro j
    fin_cases j
    · change (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1
      norm_num
    · change (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1
      norm_num
  have hρ₀ : witnessPositiveDensity2D x₀ = 1 / 2 := by
    rw [witnessPositiveDensity2D_def]
    change 1 / 2 + (0 : ℝ) = 1 / 2
    ring
  have hρ₁ : witnessPositiveDensity2D x₁ = 3 / 2 := by
    rw [witnessPositiveDensity2D_def]
    change 1 / 2 + (1 : ℝ) = 3 / 2
    norm_num
  have hlog_ne : Real.log (1 / 2) ≠ Real.log (3 / 2) :=
    ne_of_lt (Real.log_lt_log (by norm_num) (by norm_num))
  have hex_pos : ∃ z ∈ Ω, 0 < g z := by
    by_cases hμ : Real.log (1 / 2) = μ
    · refine ⟨x₁, hx₁_mem, ?_⟩
      dsimp only [g]
      rw [hρ₁]
      have hne : Real.log (3 / 2) - μ ≠ 0 := sub_ne_zero.mpr (hμ ▸ hlog_ne.symm)
      positivity
    · refine ⟨x₀, hx₀_mem, ?_⟩
      dsimp only [g]
      rw [hρ₀]
      have hne : Real.log (1 / 2) - μ ≠ 0 := sub_ne_zero.mpr hμ
      positivity
  obtain ⟨z, hz_mem, hgz_pos⟩ := hex_pos
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousOn_iff.mp hg_contOn z hz_mem (g z / 2) (half_pos hgz_pos)
  let r : ℝ := min (δ / 4) (1 / 4)
  have hr_pos : 0 < r := lt_min (by linarith) (by norm_num)
  have hr_le : r ≤ 1 / 4 := min_le_right _ _
  let a' : Fin 2 → ℝ := fun j ↦ max 0 (z j - r)
  let b' : Fin 2 → ℝ := fun j ↦ min 1 (z j + r)
  have hab' : ∀ j : Fin 2, a' j < b' j := by
    intro j
    have hzj : 0 ≤ z j ∧ z j ≤ 1 := (mem_euclideanBox_iff.mp hz_mem) j
    dsimp only [a', b']
    by_cases hhalf : z j ≤ 1 / 2
    · have ha' : max 0 (z j - r) ≤ z j := max_le hzj.1 (by linarith)
      have hb' : min 1 (z j + r) = z j + r := min_eq_right (by linarith)
      linarith
    · have ha' : max 0 (z j - r) = z j - r := max_eq_right (by linarith)
      have hb' : z j ≤ min 1 (z j + r) := le_min hzj.2 (by linarith)
      linarith
  have hsub : euclideanBox a' b' ⊆ Ω := by
    intro y hy
    rw [mem_euclideanBox_iff] at hy ⊢
    intro j
    exact ⟨le_trans (le_max_left 0 _) (hy j).1, le_trans (hy j).2 (min_le_left 1 _)⟩
  have hball : ∀ y ∈ euclideanBox a' b', g z / 2 ≤ g y := by
    intro y hy
    have hy_box := mem_euclideanBox_iff.mp hy
    have hcoord (j : Fin 2) : |y j - z j| ≤ r := by
      rw [abs_le]
      have h1 : z j - r ≤ y j := le_trans (le_max_right 0 _) (hy_box j).1
      have h2 : y j ≤ z j + r := le_trans (hy_box j).2 (min_le_right 1 _)
      exact ⟨by linarith, by linarith⟩
    have hnorm_le : ‖y - z‖ ≤ |y 0 - z 0| + |y 1 - z 1| := by
      have hsq : ‖y - z‖ ^ 2 = (y 0 - z 0) ^ 2 + (y 1 - z 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (y - z), abs_nonneg (y 0 - z 0), abs_nonneg (y 1 - z 1),
        sq_abs (y 0 - z 0), sq_abs (y 1 - z 1)]
    have hdist : dist y z < δ := by
      calc
        dist y z = ‖y - z‖ := dist_eq_norm y z
        _ ≤ |y 0 - z 0| + |y 1 - z 1| := hnorm_le
        _ ≤ r + r := add_le_add (hcoord 0) (hcoord 1)
        _ ≤ δ / 4 + δ / 4 := add_le_add (min_le_left _ _) (min_le_left _ _)
        _ < δ := by linarith
    have hnear := hδ y (hsub hy) hdist
    rw [Real.dist_eq, abs_lt] at hnear
    linarith
  have hvol_pos : 0 < volume.real (euclideanBox a' b') := by
    rw [volume_real_euclideanBox (fun j ↦ (hab' j).le)]
    exact Finset.prod_pos fun j _ ↦ sub_pos.mpr (hab' j)
  have hvol_ne_top : volume (euclideanBox a' b') ≠ ⊤ := by
    rw [volume_euclideanBox]
    exact ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top
  have hlow : volume.real (euclideanBox a' b') * (g z / 2) ≤ ∫ y in euclideanBox a' b', g y := by
    have hconst : (∫ _ in euclideanBox a' b', (g z / 2)) =
        volume.real (euclideanBox a' b') * (g z / 2) := by
      rw [setIntegral_const, smul_eq_mul]
    rw [← hconst]
    exact setIntegral_mono_on (integrableOn_const hvol_ne_top) (hg_int.mono_set hsub)
      (measurableSet_euclideanBox a' b') hball
  have hup : ∫ y in euclideanBox a' b', g y ≤ ∫ x in Ω, g x :=
    setIntegral_mono_set hg_int
      (ae_restrict_of_forall_mem (measurableSet_euclideanBox a b) hg_nn)
      (Filter.Eventually.of_forall hsub)
  have hint_pos : 0 < ∫ x in Ω, g x :=
    lt_of_lt_of_le (mul_pos hvol_pos (half_pos hgz_pos)) (hlow.trans hup)
  exact mul_pos (by norm_num) hint_pos

end KDERegularization

end Papers.arxiv_2607_07919
