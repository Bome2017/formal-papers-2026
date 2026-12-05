module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Fabiano, Zouaoui Bekri, "A
   Restatement of Fixed Point Existence: From Banach to Singh Contractions", arXiv:2607.01261,
   https://arxiv.org/abs/2607.01261v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01261.GreenOperator
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Scalar Dirichlet BVP Existence via Banach and Singh Contractions

This module formalizes the scalar Dirichlet boundary value problem results from Nicola Fabiano and
Zouaoui Bekri, *A Restatement of Fixed Point Existence: From Banach to Singh Contractions*
(`arXiv:2607.01261v1`), namely:

* Theorem 13: existence and uniqueness of classical $C^2[\zeta, \eta]$ solutions
  to $\psi''(\tau) = -j(\tau, \psi(\tau))$, $\psi(\zeta) = \xi_1$, $\psi(\eta) = \xi_2$ when
  the scalar Green integral operator $T : C[\zeta, \eta] \to C[\zeta, \eta]$ is a Singh
  contraction of order $p \ge 1$.
* Theorem 2: classical Banach-contraction existence and uniqueness under a
  global $\psi$-Lipschitz bound $|j(\tau, u) - j(\tau, v)| \le \alpha |u - v|$ with
  $\alpha (\eta - \zeta)^2 / 8 < 1$.
* Corollary 14: sufficient condition
  $(K (\eta - \zeta)^2 / 8)^p < 1/3$ from a uniform $\psi$-derivative or Lipschitz bound $K > 0$.
* Example 12: local closed-ball analysis of $\psi'' = -\lambda \psi^3$, $\psi(0) = \psi(1) = 0$,
  together with the exact $p = 2$ threshold $|\lambda| R^2 < 8 / (3\sqrt{3})$ and a counterexample
  to the stated bound $\sqrt{8 / (9\sqrt{3})}$ at $\lambda = 1, R = 1$.
* Example 15: global analysis of $\psi'' = -\lambda \sin(\psi)$, $\psi(0) = 0$,
  $\psi(\pi / 2) = 1$, together with the exact $p = 3$ threshold
  $|\lambda| < 32 / (3^{1/3} \pi^2)$ and a counterexample at $\lambda = 235 / 100 < 238 / 100$.

All theorems are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_01261.existsUnique_isScalarBVPSolution_of_isSinghContraction`,
  `Papers.arxiv_2607_01261.existsUnique_isScalarBVPSolution_of_isSinghContraction'`:
  Theorem 13 (Singh-type existence and uniqueness for the scalar Dirichlet BVP).
* `Papers.arxiv_2607_01261.dist_scalarGreenOp_le`,
  `Papers.arxiv_2607_01261.contractingWith_scalarGreenOp_of_lipschitz`,
  `Papers.arxiv_2607_01261.existsUnique_isScalarBVPSolution_of_lipschitz`:
  Theorem 2 (scalar Banach contraction estimate and unique BVP solvability).
* `Papers.arxiv_2607_01261.isSinghContraction_scalarGreenOp_of_lipschitz_pow`,
  `Papers.arxiv_2607_01261.existsUnique_isScalarBVPSolution_of_lipschitz_pow`,
  `Papers.arxiv_2607_01261.isSinghContraction_scalarGreenOp_of_deriv_bound_pow`,
  `Papers.arxiv_2607_01261.existsUnique_isScalarBVPSolution_of_deriv_bound_pow`:
  Corollary 14 (sufficient condition $(K (\eta - \zeta)^2 / 8)^p < 1/3$).
* `Papers.arxiv_2607_01261.cubicNonlinearity`,
  `Papers.arxiv_2607_01261.cubicGreenOp`,
  `Papers.arxiv_2607_01261.dist_cubicGreenOp_le_on_closedBall`,
  `Papers.arxiv_2607_01261.mapsTo_cubicGreenOp_closedBall`,
  `Papers.arxiv_2607_01261.isSinghContractionOn_cubicGreenOp`,
  `Papers.arxiv_2607_01261.existsUnique_cubicBVPSolution_on_closedBall`,
  `Papers.arxiv_2607_01261.cubic_p2_threshold_iff`,
  `Papers.arxiv_2607_01261.cubic_p2_counterexample`,
  `Papers.arxiv_2607_01261.exists_pow_cubic_singh_of_lt`:
  Example 12 (cubic BVP on a closed ball, $p = 2$ threshold, and counterexample).
* `Papers.arxiv_2607_01261.sineNonlinearity`,
  `Papers.arxiv_2607_01261.sineGreenOp`,
  `Papers.arxiv_2607_01261.isSinghContraction_sineGreenOp`,
  `Papers.arxiv_2607_01261.existsUnique_sineBVPSolution`,
  `Papers.arxiv_2607_01261.sine_p3_threshold_iff`,
  `Papers.arxiv_2607_01261.sine_p3_counterexample`,
  `Papers.arxiv_2607_01261.exists_pow_sine_singh_of_lt`:
  Example 15 (nonlinear oscillator, $p = 3$ threshold, and numerical counterexample).
-/

public section

namespace Papers.arxiv_2607_01261

open Filter MeasureTheory Topology
open scoped NNReal

/-! ### 1. Theorem 13: Singh-Type Existence for the Scalar Dirichlet BVP -/

private theorem existsUnique_isScalarBVPSolution_of_existsUnique_isFixedPt {ζ η : ℝ}
    (hζη : ζ < η) (ξ₁ ξ₂ : ℝ) {j : Set.Icc ζ η × ℝ → ℝ} (hj : Continuous j)
    (huniq_fp : ∃! ψ : C(Set.Icc ζ η, ℝ),
      Function.IsFixedPt (scalarGreenOp ζ η hζη ξ₁ ξ₂ j hj) ψ) :
    ∃! ψ : Set.Icc ζ η → ℝ, IsScalarBVPSolution ζ η hζη ξ₁ ξ₂ j ψ := by
  rcases huniq_fp with ⟨ψ₀, hfp₀, huniq₀⟩
  refine ⟨ψ₀, isScalarBVPSolution_of_isFixedPt_scalarGreenOp hfp₀, fun φ hφ ↦ ?_⟩
  rcases exists_isFixedPt_scalarGreenOp_of_isScalarBVPSolution hj hφ with ⟨ψ, hψ_eq, hfp⟩
  exact hψ_eq.symm.trans (congrArg DFunLike.coe (huniq₀ ψ hfp))

/-- Theorem 13 (`FixedPoint.IsSinghContraction` form): if the scalar Green operator on
$C[\zeta, \eta]$ is a Singh contraction of order $p \ge 1$ and parameter $a \in [0, 1/2)$, then
the scalar Dirichlet BVP $\psi''(\tau) = -j(\tau, \psi(\tau))$, $\psi(\zeta) = \xi_1$,
$\psi(\eta) = \xi_2$ admits a unique classical $C^2[\zeta, \eta]$ solution. -/
theorem existsUnique_isScalarBVPSolution_of_isSinghContraction' {ζ η : ℝ} (hζη : ζ < η)
    (ξ₁ ξ₂ : ℝ) {j : Set.Icc ζ η × ℝ → ℝ} (hj : Continuous j) {p : ℕ} {a : ℝ}
    (hSingh : FixedPoint.IsSinghContraction p a (scalarGreenOp ζ η hζη ξ₁ ξ₂ j hj)) :
    ∃! ψ : Set.Icc ζ η → ℝ, IsScalarBVPSolution ζ η hζη ξ₁ ξ₂ j ψ :=
  existsUnique_isScalarBVPSolution_of_existsUnique_isFixedPt hζη ξ₁ ξ₂ hj
    hSingh.existsUnique_fixedPt

/-- Theorem 13: if there exist a positive integer $p$ and $a \in (0, 1/2)$ such
that the scalar Green operator $T : C[\zeta, \eta] \to C[\zeta, \eta]$ satisfies
$\|T^p \psi - T^p \phi\|_\infty \le a \bigl(\|\psi - T^p \psi\|_\infty +
\|\phi - T^p \phi\|_\infty\bigr)$ for all $\psi, \phi \in C[\zeta, \eta]$, then the scalar
Dirichlet BVP $\psi''(\tau) = -j(\tau, \psi(\tau))$, $\psi(\zeta) = \xi_1$,
$\psi(\eta) = \xi_2$ admits a unique classical $C^2[\zeta, \eta]$ solution. -/
theorem existsUnique_isScalarBVPSolution_of_isSinghContraction {ζ η : ℝ} (hζη : ζ < η)
    (ξ₁ ξ₂ : ℝ) {j : Set.Icc ζ η × ℝ → ℝ} (hj : Continuous j) {p : ℕ} {a : ℝ}
    (hp : 0 < p) (ha₀ : 0 < a) (ha₁ : a < 1 / 2)
    (hSingh : ∀ ψ φ : C(Set.Icc ζ η, ℝ),
      ‖(scalarGreenOp ζ η hζη ξ₁ ξ₂ j hj)^[p] ψ -
        (scalarGreenOp ζ η hζη ξ₁ ξ₂ j hj)^[p] φ‖ ≤
        a * (‖ψ - (scalarGreenOp ζ η hζη ξ₁ ξ₂ j hj)^[p] ψ‖ +
          ‖φ - (scalarGreenOp ζ η hζη ξ₁ ξ₂ j hj)^[p] φ‖)) :
    ∃! ψ : Set.Icc ζ η → ℝ, IsScalarBVPSolution ζ η hζη ξ₁ ξ₂ j ψ := by
  refine existsUnique_isScalarBVPSolution_of_isSinghContraction' hζη ξ₁ ξ₂ hj
    (FixedPoint.isSinghContraction_iff.mpr ⟨hp, ha₀.le, ha₁, fun ψ φ ↦ ?_⟩)
  simpa only [dist_eq_norm] using hSingh ψ φ

/-! ### 2. Theorem 2: Scalar Case via Banach Contraction -/

private theorem dist_scalarGreenOp_le_of_pointwise {ζ η : ℝ} (hζη : ζ < η) (ξ₁ ξ₂ : ℝ)
    {j : Set.Icc ζ η × ℝ → ℝ} (hj : Continuous j) {α : ℝ} (hα : 0 ≤ α)
    {ψ φ : C(Set.Icc ζ η, ℝ)}
    (hLip : ∀ τ : Set.Icc ζ η, |j (τ, ψ τ) - j (τ, φ τ)| ≤ α * |ψ τ - φ τ|) :
    dist (scalarGreenOp ζ η hζη ξ₁ ξ₂ j hj ψ) (scalarGreenOp ζ η hζη ξ₁ ξ₂ j hj φ) ≤
      (α * ((η - ζ) ^ 2 / 8)) * dist ψ φ := by
  have hηζ : 0 < η - ζ := sub_pos.mpr hζη
  rw [ContinuousMap.dist_le (mul_nonneg (mul_nonneg hα (by positivity)) dist_nonneg)]
  intro τ
  rw [Real.dist_eq, scalarGreenOp_apply, scalarGreenOp_apply]
  let fψ : ℝ → ℝ := fun s ↦
    greenKernel ζ η τ.1 s * j (Set.projIcc ζ η hζη.le s, ψ (Set.projIcc ζ η hζη.le s))
  let fφ : ℝ → ℝ := fun s ↦
    greenKernel ζ η τ.1 s * j (Set.projIcc ζ η hζη.le s, φ (Set.projIcc ζ η hζη.le s))
  have hfψ : Continuous fψ := (continuous_greenKernel_right ζ η τ.1).mul
    (hj.comp ((continuous_projIcc (h := hζη.le)).prodMk
      (ψ.continuous.comp (continuous_projIcc (h := hζη.le)))))
  have hfφ : Continuous fφ := (continuous_greenKernel_right ζ η τ.1).mul
    (hj.comp ((continuous_projIcc (h := hζη.le)).prodMk
      (φ.continuous.comp (continuous_projIcc (h := hζη.le)))))
  have hsub :
      (ξ₁ * ((η - τ.1) / (η - ζ)) + ξ₂ * ((τ.1 - ζ) / (η - ζ)) + ∫ s in ζ..η, fψ s) -
        (ξ₁ * ((η - τ.1) / (η - ζ)) + ξ₂ * ((τ.1 - ζ) / (η - ζ)) + ∫ s in ζ..η, fφ s) =
      ∫ s in ζ..η, (fψ s - fφ s) := by
    rw [add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (hfψ.intervalIntegrable ζ η) (hfφ.intervalIntegrable ζ η)]
  rw [hsub]
  have hint_mono :
      ∫ s in ζ..η, |fψ s - fφ s| ≤ ∫ s in ζ..η, |greenKernel ζ η τ.1 s| * (α * dist ψ φ) := by
    refine intervalIntegral.integral_mono_on hζη.le ((hfψ.sub hfφ).abs.intervalIntegrable ζ η)
      ((intervalIntegrable_abs_greenKernel ζ η τ.1 ζ η).mul_const _) fun s _ ↦ ?_
    dsimp only [fψ, fφ]
    rw [← mul_sub, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    let p : Set.Icc ζ η := Set.projIcc ζ η hζη.le s
    have hdist : |ψ p - φ p| ≤ dist ψ φ := by
      simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist p (f := ψ) (g := φ)
    exact (hLip p).trans (mul_le_mul_of_nonneg_left hdist hα)
  calc
    |∫ s in ζ..η, (fψ s - fφ s)|
        ≤ ∫ s in ζ..η, |fψ s - fφ s| := intervalIntegral.abs_integral_le_integral_abs hζη.le
    _ ≤ ∫ s in ζ..η, |greenKernel ζ η τ.1 s| * (α * dist ψ φ) := hint_mono
    _ = (∫ s in ζ..η, |greenKernel ζ η τ.1 s|) * (α * dist ψ φ) :=
          intervalIntegral.integral_mul_const _ _
    _ ≤ ((η - ζ) ^ 2 / 8) * (α * dist ψ φ) :=
          mul_le_mul_of_nonneg_right (integral_abs_greenKernel_le hζη τ.property)
            (mul_nonneg hα dist_nonneg)
    _ = (α * ((η - ζ) ^ 2 / 8)) * dist ψ φ := by ring

/-- Uniform distance bound for `scalarGreenOp` under a global $\psi$-Lipschitz estimate
$|j(\tau, u) - j(\tau, v)| \le \alpha |u - v|$. -/
theorem dist_scalarGreenOp_le {ζ η : ℝ} (hζη : ζ < η) (ξ₁ ξ₂ : ℝ)
    {j : Set.Icc ζ η × ℝ → ℝ} (hj : Continuous j) {α : ℝ} (hα : 0 ≤ α)
    (hLip : ∀ (τ : Set.Icc ζ η) (u v : ℝ), |j (τ, u) - j (τ, v)| ≤ α * |u - v|)
    (ψ φ : C(Set.Icc ζ η, ℝ)) :
    dist (scalarGreenOp ζ η hζη ξ₁ ξ₂ j hj ψ) (scalarGreenOp ζ η hζη ξ₁ ξ₂ j hj φ) ≤
      (α * ((η - ζ) ^ 2 / 8)) * dist ψ φ :=
  dist_scalarGreenOp_le_of_pointwise hζη ξ₁ ξ₂ hj hα fun τ ↦ hLip τ (ψ τ) (φ τ)

/-- Banach `ContractingWith` witness for `scalarGreenOp` under Theorem 2's smallness hypothesis
$\alpha \frac{(\eta - \zeta)^2}{8} < 1$. -/
theorem contractingWith_scalarGreenOp_of_lipschitz {ζ η : ℝ} (hζη : ζ < η) (ξ₁ ξ₂ : ℝ)
    {j : Set.Icc ζ η × ℝ → ℝ} (hj : Continuous j) {α : ℝ} (hα : 0 ≤ α)
    (hLip : ∀ (τ : Set.Icc ζ η) (u v : ℝ), |j (τ, u) - j (τ, v)| ≤ α * |u - v|)
    (hk : α * ((η - ζ) ^ 2 / 8) < 1) :
    ContractingWith
      (⟨α * ((η - ζ) ^ 2 / 8), by have := sub_pos.mpr hζη; positivity⟩ : ℝ≥0)
      (scalarGreenOp ζ η hζη ξ₁ ξ₂ j hj) :=
  ⟨NNReal.coe_lt_coe.mp hk,
    lipschitzWith_iff_dist_le_mul.mpr (dist_scalarGreenOp_le hζη ξ₁ ξ₂ hj hα hLip)⟩

/-- Theorem 2 (`\label{thm2}`, Scalar Case via Banach Contraction): if $j : [\zeta, \eta] \times
\mathbb{R} \to \mathbb{R}$ is continuous and satisfies $|j(\tau, u) - j(\tau, v)| \le \alpha |u -
v|$ with $\alpha > 0$ and $\alpha \frac{(\eta - \zeta)^2}{8} < 1$, then the scalar Dirichlet BVP
$\psi''(\tau) = -j(\tau, \psi(\tau))$, $\psi(\zeta) = \xi_1$, $\psi(\eta) = \xi_2$ has a unique
classical $C^2[\zeta, \eta]$ solution. -/
theorem existsUnique_isScalarBVPSolution_of_lipschitz {ζ η : ℝ} (hζη : ζ < η) (ξ₁ ξ₂ : ℝ)
    {j : Set.Icc ζ η × ℝ → ℝ} (hj : Continuous j) {α : ℝ} (hα : 0 < α)
    (hLip : ∀ (τ : Set.Icc ζ η) (u v : ℝ), |j (τ, u) - j (τ, v)| ≤ α * |u - v|)
    (hk : α * ((η - ζ) ^ 2 / 8) < 1) :
    ∃! ψ : Set.Icc ζ η → ℝ, IsScalarBVPSolution ζ η hζη ξ₁ ξ₂ j ψ := by
  obtain ⟨_, _, hSingh, _⟩ := FixedPoint.IsSinghContraction.exists_of_contractingWith
    (contractingWith_scalarGreenOp_of_lipschitz hζη ξ₁ ξ₂ hj hα.le hLip hk)
  exact existsUnique_isScalarBVPSolution_of_existsUnique_isFixedPt hζη ξ₁ ξ₂ hj
    hSingh.existsUnique_fixedPt

/-! ### 3. Corollary 14: Sufficient Condition $(K (\eta - \zeta)^2 / 8)^p < 1/3$ -/

/-- Corollary 14 (`\label{cor:singh-sufficient}`, Lipschitz form): if $j$ is globally
$K$-Lipschitz in $\psi$ with $K > 0$ and $\bigl(K \frac{(\eta - \zeta)^2}{8}\bigr)^p < \frac{1}{3}$
for an integer $p \ge 1$, then `scalarGreenOp` is a Singh contraction of order $p$ on
$C[\zeta, \eta]$ with parameter $a = \frac{\mu^p}{1 - \mu^p} \in (0, 1/2)$, where
$\mu = K \frac{(\eta - \zeta)^2}{8}$. -/
theorem isSinghContraction_scalarGreenOp_of_lipschitz_pow {ζ η : ℝ} (hζη : ζ < η) (ξ₁ ξ₂ : ℝ)
    {j : Set.Icc ζ η × ℝ → ℝ} (hj : Continuous j) {K : ℝ} (hK : 0 < K)
    (hLip : ∀ (τ : Set.Icc ζ η) (u v : ℝ), |j (τ, u) - j (τ, v)| ≤ K * |u - v|)
    {p : ℕ} (hp : 0 < p) (hKp : (K * ((η - ζ) ^ 2 / 8)) ^ p < 1 / 3) :
    FixedPoint.IsSinghContraction p
      ((K * ((η - ζ) ^ 2 / 8)) ^ p / (1 - (K * ((η - ζ) ^ 2 / 8)) ^ p))
      (scalarGreenOp ζ η hζη ξ₁ ξ₂ j hj) :=
  FixedPoint.IsSinghContraction.of_dist_le_mul hp (by have := sub_pos.mpr hζη; positivity) hKp
    (dist_scalarGreenOp_le hζη ξ₁ ξ₂ hj hK.le hLip)

/-- Corollary 14 (`\label{cor:singh-sufficient}`, Lipschitz existence form): under a global
$\psi$-Lipschitz constant $K > 0$ satisfying $\bigl(K \frac{(\eta - \zeta)^2}{8}\bigr)^p <
\frac{1}{3}$ for some $p \ge 1$, the scalar Dirichlet BVP admits a unique classical
$C^2[\zeta, \eta]$ solution. -/
theorem existsUnique_isScalarBVPSolution_of_lipschitz_pow {ζ η : ℝ} (hζη : ζ < η) (ξ₁ ξ₂ : ℝ)
    {j : Set.Icc ζ η × ℝ → ℝ} (hj : Continuous j) {K : ℝ} (hK : 0 < K)
    (hLip : ∀ (τ : Set.Icc ζ η) (u v : ℝ), |j (τ, u) - j (τ, v)| ≤ K * |u - v|)
    {p : ℕ} (hp : 0 < p) (hKp : (K * ((η - ζ) ^ 2 / 8)) ^ p < 1 / 3) :
    ∃! ψ : Set.Icc ζ η → ℝ, IsScalarBVPSolution ζ η hζη ξ₁ ξ₂ j ψ :=
  existsUnique_isScalarBVPSolution_of_isSinghContraction' hζη ξ₁ ξ₂ hj
    (isSinghContraction_scalarGreenOp_of_lipschitz_pow hζη ξ₁ ξ₂ hj hK hLip hp hKp)

private theorem lipschitz_of_abs_deriv_le {ζ η : ℝ} {j : Set.Icc ζ η × ℝ → ℝ} {K : ℝ}
    (hderiv : ∀ (τ : Set.Icc ζ η) (u : ℝ),
      DifferentiableAt ℝ (fun y : ℝ ↦ j (τ, y)) u ∧ |deriv (fun y : ℝ ↦ j (τ, y)) u| ≤ K)
    (τ : Set.Icc ζ η) (u v : ℝ) : |j (τ, u) - j (τ, v)| ≤ K * |u - v| := by
  simpa [Real.norm_eq_abs] using
    (convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun y _ ↦ (hderiv τ y).1)
      (fun y _ ↦ by simpa [Real.norm_eq_abs] using (hderiv τ y).2)
      (Set.mem_univ v) (Set.mem_univ u))

/-- Corollary 14 (`\label{cor:singh-sufficient}`, derivative-bound form): if $\frac{\partial j}
{\partial \psi}$ exists everywhere with $\bigl|\frac{\partial j}{\partial \psi}(\tau, u)\bigr|
\le K$ for some $K > 0$ and $\bigl(K \frac{(\eta - \zeta)^2}{8}\bigr)^p < \frac{1}{3}$ for an
integer $p \ge 1$, then `scalarGreenOp` is a Singh contraction of order $p$ on $C[\zeta, \eta]$. -/
theorem isSinghContraction_scalarGreenOp_of_deriv_bound_pow {ζ η : ℝ} (hζη : ζ < η) (ξ₁ ξ₂ : ℝ)
    {j : Set.Icc ζ η × ℝ → ℝ} (hj : Continuous j) {K : ℝ} (hK : 0 < K)
    (hderiv : ∀ (τ : Set.Icc ζ η) (u : ℝ),
      DifferentiableAt ℝ (fun y : ℝ ↦ j (τ, y)) u ∧ |deriv (fun y : ℝ ↦ j (τ, y)) u| ≤ K)
    {p : ℕ} (hp : 0 < p) (hKp : (K * ((η - ζ) ^ 2 / 8)) ^ p < 1 / 3) :
    FixedPoint.IsSinghContraction p
      ((K * ((η - ζ) ^ 2 / 8)) ^ p / (1 - (K * ((η - ζ) ^ 2 / 8)) ^ p))
      (scalarGreenOp ζ η hζη ξ₁ ξ₂ j hj) :=
  isSinghContraction_scalarGreenOp_of_lipschitz_pow hζη ξ₁ ξ₂ hj hK
    (lipschitz_of_abs_deriv_le hderiv) hp hKp

/-- Corollary 14 (`\label{cor:singh-sufficient}`, derivative-bound existence form): under a
uniform derivative bound $\bigl|\frac{\partial j}{\partial \psi}(\tau, u)\bigr| \le K$ with $K > 0$
and $\bigl(K \frac{(\eta - \zeta)^2}{8}\bigr)^p < \frac{1}{3}$ for some $p \ge 1$, the scalar
Dirichlet BVP admits a unique classical $C^2[\zeta, \eta]$ solution. -/
theorem existsUnique_isScalarBVPSolution_of_deriv_bound_pow {ζ η : ℝ} (hζη : ζ < η) (ξ₁ ξ₂ : ℝ)
    {j : Set.Icc ζ η × ℝ → ℝ} (hj : Continuous j) {K : ℝ} (hK : 0 < K)
    (hderiv : ∀ (τ : Set.Icc ζ η) (u : ℝ),
      DifferentiableAt ℝ (fun y : ℝ ↦ j (τ, y)) u ∧ |deriv (fun y : ℝ ↦ j (τ, y)) u| ≤ K)
    {p : ℕ} (hp : 0 < p) (hKp : (K * ((η - ζ) ^ 2 / 8)) ^ p < 1 / 3) :
    ∃! ψ : Set.Icc ζ η → ℝ, IsScalarBVPSolution ζ η hζη ξ₁ ξ₂ j ψ :=
  existsUnique_isScalarBVPSolution_of_isSinghContraction' hζη ξ₁ ξ₂ hj
    (isSinghContraction_scalarGreenOp_of_deriv_bound_pow hζη ξ₁ ξ₂ hj hK hderiv hp hKp)

/-! ### 4. Example 12: Cubic BVP $\psi'' = -\lambda \psi^3$ on a Closed Ball -/

/-- Nonlinearity $j(\tau, u) = \lambda u^3$ for Example 12. -/
def cubicNonlinearity (lam : ℝ) : Set.Icc (0 : ℝ) 1 × ℝ → ℝ :=
  fun p ↦ lam * p.2 ^ 3

/-- Definitional formula for `cubicNonlinearity`. -/
theorem cubicNonlinearity_def (lam : ℝ) :
    cubicNonlinearity lam = fun p : Set.Icc (0 : ℝ) 1 × ℝ ↦ lam * p.2 ^ 3 := by
  ext p; rw [cubicNonlinearity]

/-- Pointwise evaluation of `cubicNonlinearity`. -/
@[simp]
theorem cubicNonlinearity_apply (lam : ℝ) (p : Set.Icc (0 : ℝ) 1 × ℝ) :
    cubicNonlinearity lam p = lam * p.2 ^ 3 := by
  rw [cubicNonlinearity_def]

/-- Continuity of `cubicNonlinearity lam`. -/
theorem continuous_cubicNonlinearity (lam : ℝ) : Continuous (cubicNonlinearity lam) := by
  rw [cubicNonlinearity_def]; fun_prop

/-- Green integral operator $T : C[0, 1] \to C[0, 1]$ for the cubic Dirichlet BVP
$\psi''(\tau) = -\lambda \psi(\tau)^3$, $\psi(0) = 0$, $\psi(1) = 0$. -/
noncomputable def cubicGreenOp (lam : ℝ) : C(Set.Icc (0 : ℝ) 1, ℝ) → C(Set.Icc (0 : ℝ) 1, ℝ) :=
  scalarGreenOp 0 1 zero_lt_one 0 0 (cubicNonlinearity lam) (continuous_cubicNonlinearity lam)

/-- Definitional formula for `cubicGreenOp`. -/
theorem cubicGreenOp_def (lam : ℝ) :
    cubicGreenOp lam =
      scalarGreenOp 0 1 zero_lt_one 0 0 (cubicNonlinearity lam)
        (continuous_cubicNonlinearity lam) := by
  rw [cubicGreenOp]

/-- Pointwise integral formula for `cubicGreenOp`. -/
@[simp]
theorem cubicGreenOp_apply (lam : ℝ) (ψ : C(Set.Icc (0 : ℝ) 1, ℝ)) (τ : Set.Icc (0 : ℝ) 1) :
    cubicGreenOp lam ψ τ =
      ∫ s in (0 : ℝ)..1,
        greenKernel 0 1 τ.1 s * (lam * (ψ (Set.projIcc 0 1 zero_le_one s)) ^ 3) := by
  rw [cubicGreenOp_def, scalarGreenOp_apply]
  simp only [zero_mul, zero_add, cubicNonlinearity_apply]

/-- The zero function is a fixed point of `cubicGreenOp lam`. -/
theorem cubicGreenOp_zero (lam : ℝ) : cubicGreenOp lam 0 = 0 := by
  ext τ
  simp [cubicGreenOp_apply]

private theorem abs_apply_le_of_mem_closedBall_zero {a b R : ℝ}
    {ψ : C(Set.Icc a b, ℝ)} (hψ : ψ ∈ Metric.closedBall (0 : C(Set.Icc a b, ℝ)) R)
    (τ : Set.Icc a b) : |ψ τ| ≤ R := by
  have h1 : |ψ τ| ≤ dist ψ 0 := by
    simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist τ (f := ψ) (g := 0)
  exact h1.trans (Metric.mem_closedBall.mp hψ)

/-- Local Lipschitz bound $\frac{3 |\lambda| R^2}{8}$ for `cubicGreenOp lam` on the closed ball
$\overline{B}(0, R) \subseteq C[0, 1]$ (Example 12). -/
theorem dist_cubicGreenOp_le_on_closedBall {lam R : ℝ} (hR : 0 ≤ R)
    {ψ φ : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hψ : ψ ∈ Metric.closedBall (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) R)
    (hφ : φ ∈ Metric.closedBall (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) R) :
    dist (cubicGreenOp lam ψ) (cubicGreenOp lam φ) ≤ (3 * |lam| * R ^ 2 / 8) * dist ψ φ := by
  rw [cubicGreenOp_def]
  have hle := dist_scalarGreenOp_le_of_pointwise zero_lt_one 0 0
    (continuous_cubicNonlinearity lam) (by positivity : 0 ≤ 3 * |lam| * R ^ 2)
    (ψ := ψ) (φ := φ) fun τ ↦ ?_
  · refine hle.trans_eq ?_
    ring
  · have hψτ : |ψ τ| ≤ R := abs_apply_le_of_mem_closedBall_zero hψ τ
    have hφτ : |φ τ| ≤ R := abs_apply_le_of_mem_closedBall_zero hφ τ
    have hdiff : cubicNonlinearity lam (τ, ψ τ) - cubicNonlinearity lam (τ, φ τ) =
        lam * ((ψ τ) ^ 2 + ψ τ * φ τ + (φ τ) ^ 2) * (ψ τ - φ τ) := by
      simp only [cubicNonlinearity_apply]; ring
    have hquad : |(ψ τ) ^ 2 + ψ τ * φ τ + (φ τ) ^ 2| ≤ 3 * R ^ 2 := by
      calc
        |(ψ τ) ^ 2 + ψ τ * φ τ + (φ τ) ^ 2|
            ≤ |(ψ τ) ^ 2 + ψ τ * φ τ| + |(φ τ) ^ 2| := abs_add_le _ _
        _ ≤ (|(ψ τ) ^ 2| + |ψ τ * φ τ|) + |(φ τ) ^ 2| := by gcongr; exact abs_add_le _ _
        _ = |ψ τ| ^ 2 + |ψ τ| * |φ τ| + |φ τ| ^ 2 := by simp [abs_mul, sq]
        _ ≤ R ^ 2 + R * R + R ^ 2 := by gcongr
        _ = 3 * R ^ 2 := by ring
    calc
      |cubicNonlinearity lam (τ, ψ τ) - cubicNonlinearity lam (τ, φ τ)|
          = |lam| * |(ψ τ) ^ 2 + ψ τ * φ τ + (φ τ) ^ 2| * |ψ τ - φ τ| := by
              rw [hdiff, abs_mul, abs_mul]
      _ ≤ |lam| * (3 * R ^ 2) * |ψ τ - φ τ| := by gcongr
      _ = (3 * |lam| * R ^ 2) * |ψ τ - φ τ| := by ring

/-- Forward invariance of $\overline{B}(0, R) \subseteq C[0, 1]$ under `cubicGreenOp lam` when
$|\lambda| R^2 \le 8$. -/
theorem mapsTo_cubicGreenOp_closedBall {lam R : ℝ} (hR : 0 ≤ R) (hlam : |lam| * R ^ 2 ≤ 8) :
    Set.MapsTo (cubicGreenOp lam)
      (Metric.closedBall (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) R)
      (Metric.closedBall (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) R) := by
  intro ψ hψ
  rw [Metric.mem_closedBall, dist_zero_right, ContinuousMap.norm_le _ hR]
  intro τ
  rw [Real.norm_eq_abs, cubicGreenOp_apply]
  let g : ℝ → ℝ := fun s ↦
    greenKernel 0 1 τ.1 s * (lam * (ψ (Set.projIcc 0 1 zero_le_one s)) ^ 3)
  have hg_cont : Continuous g := (continuous_greenKernel_right 0 1 τ.1).mul
    (continuous_const.mul ((ψ.continuous.comp (continuous_projIcc (h := zero_le_one))).pow 3))
  have hint_mono :
      ∫ s in (0 : ℝ)..1, |g s| ≤ ∫ s in (0 : ℝ)..1, |greenKernel 0 1 τ.1 s| * (8 * R) := by
    refine intervalIntegral.integral_mono_on zero_le_one (hg_cont.abs.intervalIntegrable 0 1)
      ((intervalIntegrable_abs_greenKernel 0 1 τ.1 0 1).mul_const _) fun s _ ↦ ?_
    dsimp only [g]
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hs : |ψ (Set.projIcc 0 1 zero_le_one s)| ≤ R :=
      abs_apply_le_of_mem_closedBall_zero hψ (Set.projIcc 0 1 zero_le_one s)
    calc
      |lam * (ψ (Set.projIcc 0 1 zero_le_one s)) ^ 3|
          = |lam| * |ψ (Set.projIcc 0 1 zero_le_one s)| ^ 3 := by rw [abs_mul, abs_pow]
      _ ≤ |lam| * R ^ 3 := by gcongr
      _ = (|lam| * R ^ 2) * R := by ring
      _ ≤ 8 * R := mul_le_mul_of_nonneg_right hlam hR
  calc
    |∫ s in (0 : ℝ)..1, g s|
        ≤ ∫ s in (0 : ℝ)..1, |g s| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ s in (0 : ℝ)..1, |greenKernel 0 1 τ.1 s| * (8 * R) := hint_mono
    _ = (∫ s in (0 : ℝ)..1, |greenKernel 0 1 τ.1 s|) * (8 * R) :=
          intervalIntegral.integral_mul_const _ _
    _ ≤ ((1 - 0) ^ 2 / 8) * (8 * R) :=
          mul_le_mul_of_nonneg_right (integral_abs_greenKernel_le zero_lt_one τ.property)
            (by positivity)
    _ = R := by ring

/-- `cubicGreenOp lam` is a Singh contraction of order $p$ on $\overline{B}(0, R)$ whenever
$\bigl(\frac{3 |\lambda| R^2}{8}\bigr)^p < \frac{1}{3}$ (Example 12). -/
theorem isSinghContractionOn_cubicGreenOp {lam R : ℝ} (hR : 0 ≤ R) {p : ℕ} (hp : 0 < p)
    (hKp : (3 * |lam| * R ^ 2 / 8) ^ p < 1 / 3) :
    FixedPoint.IsSinghContractionOn
      (Metric.closedBall (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) R)
      p
      ((3 * |lam| * R ^ 2 / 8) ^ p / (1 - (3 * |lam| * R ^ 2 / 8) ^ p))
      (cubicGreenOp lam) := by
  have hμ_nonneg : 0 ≤ 3 * |lam| * R ^ 2 / 8 := by positivity
  have hμ_lt_one : 3 * |lam| * R ^ 2 / 8 < 1 := by
    by_contra hge
    push Not at hge
    have hpow : (1 : ℝ) ≤ (3 * |lam| * R ^ 2 / 8) ^ p := one_le_pow₀ hge
    linarith
  have hlam_le : |lam| * R ^ 2 ≤ 8 := by
    have : 0 ≤ |lam| * R ^ 2 := by positivity
    linarith
  exact FixedPoint.IsSinghContractionOn.of_dist_le_mul
    (mapsTo_cubicGreenOp_closedBall hR hlam_le) hp hμ_nonneg hKp
    (fun _ hψ _ hφ ↦ dist_cubicGreenOp_le_on_closedBall hR hψ hφ)

/-- Existence and uniqueness of a classical $C^2[0, 1]$ solution to $\psi'' = -\lambda \psi^3$,
$\psi(0) = 0$, $\psi(1) = 0$ within the closed ball $\|\psi\|_\infty \le R$ under
$\bigl(\frac{3 |\lambda| R^2}{8}\bigr)^p < \frac{1}{3}$ (Example 12). -/
theorem existsUnique_cubicBVPSolution_on_closedBall {lam R : ℝ} (hR : 0 < R) {p : ℕ}
    (hp : 0 < p) (hKp : (3 * |lam| * R ^ 2 / 8) ^ p < 1 / 3) :
    ∃! ψ : Set.Icc (0 : ℝ) 1 → ℝ,
      (∀ τ, |ψ τ| ≤ R) ∧
        IsScalarBVPSolution 0 1 zero_lt_one 0 0 (cubicNonlinearity lam) ψ := by
  have hμ_nonneg : 0 ≤ 3 * |lam| * R ^ 2 / 8 := by positivity
  have hμ_lt_one : 3 * |lam| * R ^ 2 / 8 < 1 := by
    by_contra hge
    push Not at hge
    have hpow : (1 : ℝ) ≤ (3 * |lam| * R ^ 2 / 8) ^ p := one_le_pow₀ hge
    linarith
  have hlam_le : |lam| * R ^ 2 ≤ 8 := by
    have : 0 ≤ |lam| * R ^ 2 := by positivity
    linarith
  obtain ⟨ψ₀, ⟨hψ₀_ball, hψ₀_fp⟩, huniq⟩ :=
    (isSinghContractionOn_cubicGreenOp hR.le hp hKp).existsUnique_fixedPt_of_isClosed
      Metric.isClosed_closedBall (Metric.nonempty_closedBall.mpr hR.le)
      (mapsTo_cubicGreenOp_closedBall hR.le hlam_le)
  refine ⟨ψ₀, ⟨fun τ ↦ abs_apply_le_of_mem_closedBall_zero hψ₀_ball τ,
    isScalarBVPSolution_of_isFixedPt_scalarGreenOp hψ₀_fp⟩, fun φ ⟨hφ_bnd, hφ_sol⟩ ↦ ?_⟩
  rcases exists_isFixedPt_scalarGreenOp_of_isScalarBVPSolution
    (continuous_cubicNonlinearity lam) hφ_sol with ⟨ψ₁, hψ₁_eq, hψ₁_fp⟩
  have hψ₁_ball : ψ₁ ∈ Metric.closedBall (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) R := by
    rw [Metric.mem_closedBall, dist_zero_right, ContinuousMap.norm_le _ hR.le]
    intro τ
    rw [Real.norm_eq_abs, hψ₁_eq]
    exact hφ_bnd τ
  exact hψ₁_eq.symm.trans (congrArg DFunLike.coe (huniq ψ₁ ⟨hψ₁_ball, hψ₁_fp⟩))

/-- The unique solution of Example 12 in the closed ball $\|\psi\|_\infty \le R$ is identically
zero. -/
theorem eq_zero_of_isScalarBVPSolution_cubicNonlinearity_on_closedBall {lam R : ℝ} (hR : 0 < R)
    {p : ℕ} (hp : 0 < p) (hKp : (3 * |lam| * R ^ 2 / 8) ^ p < 1 / 3)
    {ψ : Set.Icc (0 : ℝ) 1 → ℝ} (hψ_bnd : ∀ τ, |ψ τ| ≤ R)
    (hψ_sol : IsScalarBVPSolution 0 1 zero_lt_one 0 0 (cubicNonlinearity lam) ψ) :
    ψ = 0 := by
  obtain ⟨_, _, huniq⟩ := existsUnique_cubicBVPSolution_on_closedBall hR hp hKp
  have hzero_sol : IsScalarBVPSolution 0 1 zero_lt_one 0 0 (cubicNonlinearity lam) 0 :=
    isScalarBVPSolution_of_isFixedPt_scalarGreenOp (cubicGreenOp_zero lam)
  exact (huniq ψ ⟨hψ_bnd, hψ_sol⟩).trans (huniq 0 ⟨fun _ ↦ by simpa using hR.le, hzero_sol⟩).symm

/-- Exact $p = 2$ parameter threshold for Example 12:
$\bigl(\frac{3 |\lambda| R^2}{8}\bigr)^2 < \frac{1}{3} \iff |\lambda| R^2 < \frac{8}{3\sqrt{3}}$. -/
theorem cubic_p2_threshold_iff {lam R : ℝ} :
    (3 * |lam| * R ^ 2 / 8) ^ 2 < 1 / 3 ↔ |lam| * R ^ 2 < 8 / (3 * Real.sqrt 3) := by
  have hsqrt : (0 : ℝ) < 3 * Real.sqrt 3 := by positivity
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hx : 0 ≤ |lam| * R ^ 2 := by positivity
  have hid : (|lam| * R ^ 2 * (3 * Real.sqrt 3)) ^ 2 =
      192 * (3 * |lam| * R ^ 2 / 8) ^ 2 := by
    calc
      (|lam| * R ^ 2 * (3 * Real.sqrt 3)) ^ 2
          = 9 * Real.sqrt 3 ^ 2 * (|lam| * R ^ 2) ^ 2 := by ring
      _ = 9 * 3 * (|lam| * R ^ 2) ^ 2 := by rw [hsq3]
      _ = 192 * (3 * |lam| * R ^ 2 / 8) ^ 2 := by ring
  constructor
  · intro h
    rw [lt_div_iff₀ hsqrt]
    by_contra hge
    push Not at hge
    have hsq : 8 ^ 2 ≤ (|lam| * R ^ 2 * (3 * Real.sqrt 3)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hge 2
    linarith
  · intro h
    rw [lt_div_iff₀ hsqrt] at h
    have hsq : (|lam| * R ^ 2 * (3 * Real.sqrt 3)) ^ 2 < 8 ^ 2 :=
      pow_lt_pow_left₀ h (mul_nonneg hx hsqrt.le) (by decide)
    linarith

/-- Counterexample to the $p = 2$ bound $|\lambda| R^2 < \sqrt{8 / (9\sqrt{3})}$ stated in
Example 12: at $\lambda = 1$ and $R = 1$, $(3 |\lambda| R^2 / 8)^2 = 9/64 < 1/3$ holds, whereas
$1 < \sqrt{8 / (9\sqrt{3})}$ is false. -/
theorem cubic_p2_counterexample :
    (3 * |(1 : ℝ)| * (1 : ℝ) ^ 2 / 8) ^ 2 < 1 / 3 ∧
      ¬ ((1 : ℝ) < Real.sqrt (8 / (9 * Real.sqrt 3))) := by
  refine ⟨by norm_num, fun h ↦ ?_⟩
  have h1 : (1 : ℝ) ^ 2 < 8 / (9 * Real.sqrt 3) := (Real.lt_sqrt (by norm_num)).mp h
  have hden : (0 : ℝ) < 9 * Real.sqrt 3 := by positivity
  rw [one_pow, lt_div_iff₀ hden, one_mul] at h1
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : (9 * Real.sqrt 3) ^ 2 < 8 ^ 2 := pow_lt_pow_left₀ h1 hden.le (by decide)
  have hid : (9 * Real.sqrt 3) ^ 2 = 243 := by
    calc
      (9 * Real.sqrt 3) ^ 2 = 81 * Real.sqrt 3 ^ 2 := by ring
      _ = 81 * 3 := by rw [hsq3]
      _ = 243 := by norm_num
  linarith

/-- Iterative relaxation for Example 12: whenever $\frac{3 |\lambda| R^2}{8} < 1$, there exists
$p \ge 1$ with $\bigl(\frac{3 |\lambda| R^2}{8}\bigr)^p < \frac{1}{3}$. -/
theorem exists_pow_cubic_singh_of_lt {lam R : ℝ} (hlt : 3 * |lam| * R ^ 2 / 8 < 1) :
    ∃ p : ℕ, 0 < p ∧ (3 * |lam| * R ^ 2 / 8) ^ p < 1 / 3 := by
  have htend : Tendsto (fun n : ℕ ↦ (3 * |lam| * R ^ 2 / 8) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)))
  exact ⟨max N 1, Nat.lt_of_lt_of_le Nat.one_pos (le_max_right N 1), hN _ (le_max_left N 1)⟩

/-! ### 5. Example 15: Nonlinear Oscillator $\psi'' = -\lambda \sin(\psi)$ -/

/-- Nonlinearity $j(\tau, u) = \lambda \sin(u)$ for Example 15. -/
noncomputable def sineNonlinearity (lam : ℝ) : Set.Icc (0 : ℝ) (Real.pi / 2) × ℝ → ℝ :=
  fun p ↦ lam * Real.sin p.2

/-- Definitional formula for `sineNonlinearity`. -/
theorem sineNonlinearity_def (lam : ℝ) :
    sineNonlinearity lam = fun p : Set.Icc (0 : ℝ) (Real.pi / 2) × ℝ ↦ lam * Real.sin p.2 := by
  ext p; rw [sineNonlinearity]

/-- Pointwise evaluation of `sineNonlinearity`. -/
@[simp]
theorem sineNonlinearity_apply (lam : ℝ) (p : Set.Icc (0 : ℝ) (Real.pi / 2) × ℝ) :
    sineNonlinearity lam p = lam * Real.sin p.2 := by
  rw [sineNonlinearity_def]

/-- Continuity of `sineNonlinearity lam`. -/
theorem continuous_sineNonlinearity (lam : ℝ) : Continuous (sineNonlinearity lam) := by
  rw [sineNonlinearity_def]; fun_prop

/-- Green integral operator $T : C[0, \pi / 2] \to C[0, \pi / 2]$ for the nonlinear oscillator
BVP $\psi''(\tau) = -\lambda \sin(\psi(\tau))$, $\psi(0) = 0$, $\psi(\pi / 2) = 1$. -/
noncomputable def sineGreenOp (lam : ℝ) :
    C(Set.Icc (0 : ℝ) (Real.pi / 2), ℝ) → C(Set.Icc (0 : ℝ) (Real.pi / 2), ℝ) :=
  scalarGreenOp 0 (Real.pi / 2) Real.pi_div_two_pos 0 1 (sineNonlinearity lam)
    (continuous_sineNonlinearity lam)

/-- Definitional formula for `sineGreenOp`. -/
theorem sineGreenOp_def (lam : ℝ) :
    sineGreenOp lam =
      scalarGreenOp 0 (Real.pi / 2) Real.pi_div_two_pos 0 1 (sineNonlinearity lam)
        (continuous_sineNonlinearity lam) := by
  rw [sineGreenOp]

/-- Pointwise integral formula for `sineGreenOp`. -/
@[simp]
theorem sineGreenOp_apply (lam : ℝ) (ψ : C(Set.Icc (0 : ℝ) (Real.pi / 2), ℝ))
    (τ : Set.Icc (0 : ℝ) (Real.pi / 2)) :
    sineGreenOp lam ψ τ =
      (τ.1 - 0) / (Real.pi / 2 - 0) +
        ∫ s in (0 : ℝ)..(Real.pi / 2),
          greenKernel 0 (Real.pi / 2) τ.1 s *
            (lam * Real.sin (ψ (Set.projIcc 0 (Real.pi / 2) Real.pi_div_two_pos.le s))) := by
  rw [sineGreenOp_def, scalarGreenOp_apply]
  simp only [zero_mul, one_mul, zero_add, sineNonlinearity_apply]

private theorem dist_sineGreenOp_le (lam : ℝ)
    (ψ φ : C(Set.Icc (0 : ℝ) (Real.pi / 2), ℝ)) :
    dist (sineGreenOp lam ψ) (sineGreenOp lam φ) ≤
      (|lam| * (Real.pi ^ 2 / 32)) * dist ψ φ := by
  rw [sineGreenOp_def]
  have hle := dist_scalarGreenOp_le Real.pi_div_two_pos 0 1
    (continuous_sineNonlinearity lam) (abs_nonneg lam)
    (fun _ u v ↦ by
      simp only [sineNonlinearity_apply, ← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le u v) (abs_nonneg lam))
    ψ φ
  refine hle.trans_eq ?_
  ring

/-- `sineGreenOp lam` is a global Singh contraction of order $p$ on $C[0, \pi / 2]$ whenever
$\bigl(|\lambda| \frac{\pi^2}{32}\bigr)^p < \frac{1}{3}$ (Example 15). -/
theorem isSinghContraction_sineGreenOp {lam : ℝ} {p : ℕ} (hp : 0 < p)
    (hKp : (|lam| * (Real.pi ^ 2 / 32)) ^ p < 1 / 3) :
    FixedPoint.IsSinghContraction p
      ((|lam| * (Real.pi ^ 2 / 32)) ^ p / (1 - (|lam| * (Real.pi ^ 2 / 32)) ^ p))
      (sineGreenOp lam) :=
  FixedPoint.IsSinghContraction.of_dist_le_mul hp (by positivity) hKp (dist_sineGreenOp_le lam)

/-- Existence and uniqueness of a classical $C^2[0, \pi / 2]$ solution to
$\psi'' = -\lambda \sin(\psi)$, $\psi(0) = 0$, $\psi(\pi / 2) = 1$ whenever
$\bigl(|\lambda| \frac{\pi^2}{32}\bigr)^p < \frac{1}{3}$ for some $p \ge 1$ (Example 15). -/
theorem existsUnique_sineBVPSolution {lam : ℝ} {p : ℕ} (hp : 0 < p)
    (hKp : (|lam| * (Real.pi ^ 2 / 32)) ^ p < 1 / 3) :
    ∃! ψ : Set.Icc (0 : ℝ) (Real.pi / 2) → ℝ,
      IsScalarBVPSolution 0 (Real.pi / 2) Real.pi_div_two_pos 0 1 (sineNonlinearity lam) ψ :=
  existsUnique_isScalarBVPSolution_of_isSinghContraction' Real.pi_div_two_pos 0 1
    (continuous_sineNonlinearity lam) (isSinghContraction_sineGreenOp hp hKp)

/-- Exact $p = 3$ parameter threshold for Example 15:
$\bigl(|\lambda| \frac{\pi^2}{32}\bigr)^3 < \frac{1}{3} \iff
|\lambda| < \frac{32}{3^{1/3} \pi^2}$. -/
theorem sine_p3_threshold_iff {lam : ℝ} :
    (|lam| * (Real.pi ^ 2 / 32)) ^ 3 < 1 / 3 ↔
      |lam| < 32 / (Real.rpow 3 (1 / 3 : ℝ) * Real.pi ^ 2) := by
  set c : ℝ := Real.rpow 3 (1 / 3 : ℝ)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hc_cube : c ^ 3 = 3 := by
    have h1 : c ^ (3 : ℝ) = Real.rpow 3 ((1 / 3 : ℝ) * 3) := by
      simpa [c] using (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3) (1 / 3 : ℝ) 3).symm
    norm_num at h1
    simpa [Real.rpow_natCast] using h1
  have hpi_pos : 0 < Real.pi ^ 2 / 32 := by positivity [Real.pi_pos]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hrhs : ((32 / (c * Real.pi ^ 2)) * (Real.pi ^ 2 / 32)) ^ 3 = 1 / 3 := by
    have hcancel : (32 / (c * Real.pi ^ 2)) * (Real.pi ^ 2 / 32) = 1 / c := by
      field_simp [hc_pos.ne', hpi_ne]
    rw [hcancel, one_div, inv_pow, hc_cube, one_div]
  have hmono : StrictMono (fun x : ℝ ↦ x ^ 3) := Odd.strictMono_pow (by decide : Odd 3)
  rw [← hrhs, hmono.lt_iff_lt]
  exact mul_lt_mul_iff_left₀ hpi_pos

/-- Numerical counterexample for $p = 3$ in Example 15: at $\lambda = 235 / 100 = 2.35$, we have
$|\lambda| < 2.38$ yet $\bigl(|\lambda| \frac{\pi^2}{32}\bigr)^3 < \frac{1}{3}$ fails because
$\frac{32}{3^{1/3} \pi^2} \approx 2.248 < 2.35$. -/
theorem sine_p3_counterexample :
    |(235 / 100 : ℝ)| < 238 / 100 ∧
      ¬ ((|(235 / 100 : ℝ)| * (Real.pi ^ 2 / 32)) ^ 3 < 1 / 3) := by
  refine ⟨by norm_num, fun h ↦ ?_⟩
  have hpi : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hbase : (7 / 10 : ℝ) < |(235 / 100 : ℝ)| * (Real.pi ^ 2 / 32) := by
    have habs : |(235 / 100 : ℝ)| = 235 / 100 := by norm_num
    rw [habs]
    nlinarith [sq_nonneg (Real.pi - 314 / 100)]
  have hpow : ((7 / 10 : ℝ)) ^ 3 < (|(235 / 100 : ℝ)| * (Real.pi ^ 2 / 32)) ^ 3 :=
    pow_lt_pow_left₀ hbase (by norm_num) (by decide)
  norm_num at hpow
  linarith

/-- Iterative relaxation for Example 15: whenever $|\lambda| \frac{\pi^2}{32} < 1$, there exists
$p \ge 1$ with $\bigl(|\lambda| \frac{\pi^2}{32}\bigr)^p < \frac{1}{3}$. -/
theorem exists_pow_sine_singh_of_lt {lam : ℝ} (hlt : |lam| * (Real.pi ^ 2 / 32) < 1) :
    ∃ p : ℕ, 0 < p ∧ (|lam| * (Real.pi ^ 2 / 32)) ^ p < 1 / 3 := by
  have htend : Tendsto (fun n : ℕ ↦ (|lam| * (Real.pi ^ 2 / 32)) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)))
  exact ⟨max N 1, Nat.lt_of_lt_of_le Nat.one_pos (le_max_right N 1), hN _ (le_max_left N 1)⟩

end Papers.arxiv_2607_01261
