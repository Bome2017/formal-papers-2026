module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Cianchi, Reza Rahimi Baghbadorani,
   Anibal Sanjab, Sergio Grammatico, "Learning-Based Stackelberg Equilibrium Seeking with
   Application to Demand-Side Energy Management", arXiv:2605.00588,
   https://arxiv.org/abs/2605.00588. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00588.ZerothOrder

import PaperLib.Optimization.NonsmoothOptimization.RandomizedSmoothing
import PaperLib.Optimization.NonsmoothOptimization.VectorBallSmoothing
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Zeroth-Order Two-Point Estimators, Algorithm 1, Spherical Unbiasedness, and Erratum 2

This module formalizes Equations (7)–(9), Algorithm 1 (`main.tex`, lines 240–253), spherical
expectation and smoothing-bias identities, and the Note 2 counterexamples of Section III-A of
`arXiv:2605.00588` in Lean with standard Lean axioms:

1. **Two-point zeroth-order gradient estimators (Equations (7) & (9))**:
   repaired forward-difference estimator `zoTwoPointEst`, literal paper estimator
   `zoTwoPointEstPaper`, nonsmooth DSO estimators `zoActualGradEst` / `zoActualGradEstPaper`,
   and smoothed DSO estimators `zoSmoothGradEst` / `zoSmoothGradEstPaper`.
2. **Algorithm 1 (`main.tex`, lines 240–253)**:
   decaying step-size schedule `zoStepSize`, perturbation-radius schedule `zoPerturbRadius`,
   one-step update `zoStep`, multi-step trajectory `zoTrajectory`, and two-point dataset builder
   `zoCollectedDataset` of cardinality `2 * K`.
3. **Spherical expectation, ball-smoothing gradient identity, and bias bounds**:
   unbiasedness of `zoTwoPointEst` for `gradient (NonsmoothOptimization.ballSmoothedFun δ f)`
   (`integral_zoTwoPointEst_eq_gradient_ballSmoothedFun`), `L_grad * δ` smoothing bias bound
   (`norm_gradient_ballSmoothedFun_sub_le`), nonsmooth-to-smooth estimator discrepancy bound
   (`norm_zoTwoPointEst_sub_le`), and local Lipschitz second-moment bound
   (`norm_zoTwoPointEst_le_of_lipschitzOnWith`).
4. **Source-discrepancy counterexamples**:
   `erratum2_sign_ascent_counterexample` showing that literal Equation (7)/(8) produces gradient
   ascent on a linear minimization objective, and
   `erratum2_smoothLeaderObj_not_global_lipschitz_counterexample` showing that `smoothLeaderObj`
   is not globally Lipschitz on `ℝ^T` when `λ > 0`.

## Source correspondence

Anchored to `main.tex` (Section III-A lines 222–268):
- Equations (7)–(9) & Algorithm 1 (lines 224–253, 268): `zoTwoPointEst`,
  `zoTwoPointEstPaper`, `zoActualGradEst`, `zoSmoothGradEst`, `zoStepSize`, `zoPerturbRadius`,
  `zoStep`, `zoTrajectory`, `zoCollectedDataset`.
- Spherical expectation and estimator bounds for Theorem 1 (lines 255–264):
  `integral_zoTwoPointEst_eq_gradient_ballSmoothedFun`, `norm_gradient_ballSmoothedFun_sub_le`,
  `norm_zoTwoPointEst_sub_le`, `norm_zoTwoPointEst_le_of_lipschitzOnWith`.
- Counterexamples for Note 2 (lines 222, 226, 231, 236, 249–250):
  `erratum2_sign_ascent_counterexample`,
  `erratum2_smoothLeaderObj_not_global_lipschitz_counterexample`.

## Formalization notes

- In Equations (7)–(9) and Algorithm 1 (`main.tex`, lines 226, 231, 236, 249–250), pairing the
  backward difference `(T / δ_k) (J_0(y_k) - J_0(y_k + δ_k v_k)) v_k` with the minus-sign
  descent update `y_{k+1} = y_k - η_k \hat{g}_k` produces `-∇ \tilde{J}_{0,\delta_k}(y_k)` in
  expectation and performs gradient ascent (`erratum2_sign_ascent_counterexample`). Using the
  forward difference `zoTwoPointEst` restores descent.
- In Section III-A (`main.tex`, line 222), a global Lipschitz constant `\tilde{L}` on `ℝ^T` is
  invoked for `\tilde{J}_0`, which fails whenever `λ > 0` due to the quadratic penalty
  `λ ‖y‖^2` (`erratum2_smoothLeaderObj_not_global_lipschitz_counterexample`); Theorem 1 holds
  under local Lipschitzness along bounded trajectory segments.
-/

public section

open Filter Matrix MeasureTheory Metric Module ProbabilityTheory Set TauCeti TauCeti.Probability
  Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient

namespace Papers.arxiv_2605_00588

/-! ### Part 1: Two-Point Zeroth-Order Gradient Estimators (Equations (7) & (9)) -/

section Estimators
variable {T q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Repaired forward-difference two-point zeroth-order gradient estimator
`((T : ℝ) / δ) • ((f (y + δ • v) - f y) • v)` whose spherical expectation equals
`∇ \hat{f}_δ(y)`. -/
@[nolint defsWithUnderscore]
noncomputable def zoTwoPointEst (f : TariffSpace T → ℝ) (δ : ℝ) (y v : TariffSpace T) :
    TariffSpace T := ((T : ℝ) / δ) • ((f (y + δ • v) - f y) • v)
theorem zoTwoPointEst_def (f : TariffSpace T → ℝ) (δ : ℝ) (y v : TariffSpace T) :
    zoTwoPointEst f δ y v = ((T : ℝ) / δ) • ((f (y + δ • v) - f y) • v) := (rfl)

/-- Literal paper two-point gradient estimator
`((T : ℝ) / δ) • ((f y - f (y + δ • v)) • v)` from Equations (7) & (9). -/
@[nolint defsWithUnderscore]
noncomputable def zoTwoPointEstPaper (f : TariffSpace T → ℝ) (δ : ℝ) (y v : TariffSpace T) :
    TariffSpace T := ((T : ℝ) / δ) • ((f y - f (y + δ • v)) • v)
theorem zoTwoPointEstPaper_def (f : TariffSpace T → ℝ) (δ : ℝ) (y v : TariffSpace T) :
    zoTwoPointEstPaper f δ y v = ((T : ℝ) / δ) • ((f y - f (y + δ • v)) • v) := (rfl)

/-- The literal paper estimator `zoTwoPointEstPaper` is the exact negation of `zoTwoPointEst`. -/
@[simp] theorem zoTwoPointEstPaper_eq_neg (f : TariffSpace T → ℝ) (δ : ℝ) (y v : TariffSpace T) :
    zoTwoPointEstPaper f δ y v = -zoTwoPointEst f δ y v := by
  rw [zoTwoPointEstPaper_def, zoTwoPointEst_def, ← neg_sub (f (y + δ • v)) (f y), neg_smul,
    smul_neg]

/-- Repaired DSO zeroth-order gradient estimator `\hat{g}_k` evaluating `reducedLeaderObj`. -/
@[nolint defsWithUnderscore]
noncomputable def zoActualGradEst (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (hne : (polyhedron G h).Nonempty) (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ) (μ lam yBar δ : ℝ)
    (y v : TariffSpace T) : TariffSpace T :=
  zoTwoPointEst (reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar) δ y v
theorem zoActualGradEst_def (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (hne : (polyhedron G h).Nonempty) (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ) (μ lam yBar δ : ℝ)
    (y v : TariffSpace T) : zoActualGradEst G h hne Θ_A Θ_b A Λ μ lam yBar δ y v =
      zoTwoPointEst (reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar) δ y v := (rfl)

/-- Literal Equation (7) DSO gradient estimator evaluating `reducedLeaderObj`. -/
@[nolint defsWithUnderscore]
noncomputable def zoActualGradEstPaper (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (hne : (polyhedron G h).Nonempty) (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ) (μ lam yBar δ : ℝ)
    (y v : TariffSpace T) : TariffSpace T :=
  zoTwoPointEstPaper (reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar) δ y v
theorem zoActualGradEstPaper_def (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (hne : (polyhedron G h).Nonempty) (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ) (μ lam yBar δ : ℝ)
    (y v : TariffSpace T) : zoActualGradEstPaper G h hne Θ_A Θ_b A Λ μ lam yBar δ y v =
      zoTwoPointEstPaper (reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar) δ y v := (rfl)

/-- Repaired ideal smoothed gradient estimator `g_k` evaluating `smoothLeaderObj`. -/
@[nolint defsWithUnderscore]
noncomputable def zoSmoothGradEst (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) {β : ℝ} (hβ : 0 < β)
    (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ) (μ lam yBar δ : ℝ)
    (y v : TariffSpace T) : TariffSpace T :=
  zoTwoPointEst (smoothLeaderObj G h hβ Θ_A Θ_b A Λ μ lam yBar) δ y v
theorem zoSmoothGradEst_def (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) {β : ℝ} (hβ : 0 < β)
    (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ) (μ lam yBar δ : ℝ)
    (y v : TariffSpace T) : zoSmoothGradEst G h hβ Θ_A Θ_b A Λ μ lam yBar δ y v =
      zoTwoPointEst (smoothLeaderObj G h hβ Θ_A Θ_b A Λ μ lam yBar) δ y v := (rfl)

/-- Literal Equation (9) smoothed gradient estimator evaluating `smoothLeaderObj`. -/
@[nolint defsWithUnderscore]
noncomputable def zoSmoothGradEstPaper (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) {β : ℝ}
    (hβ : 0 < β) (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ) (μ lam yBar δ : ℝ)
    (y v : TariffSpace T) : TariffSpace T :=
  zoTwoPointEstPaper (smoothLeaderObj G h hβ Θ_A Θ_b A Λ μ lam yBar) δ y v
theorem zoSmoothGradEstPaper_def (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) {β : ℝ} (hβ : 0 < β)
    (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ) (μ lam yBar δ : ℝ)
    (y v : TariffSpace T) : zoSmoothGradEstPaper G h hβ Θ_A Θ_b A Λ μ lam yBar δ y v =
      zoTwoPointEstPaper (smoothLeaderObj G h hβ Θ_A Θ_b A Λ μ lam yBar) δ y v := (rfl)

end Estimators

/-! ### Part 2: Algorithm 1 Schedules, Trajectory Recursion, and Dataset Builder -/

section Algorithm1

/-- Step-size schedule `\eta_k = \bar{\eta} (k + 1)^{-1/2} T^{-1}` in Theorem 1. -/
@[nolint defsWithUnderscore] noncomputable def zoStepSize (T : ℕ) (etaBar : ℝ) (k : ℕ) : ℝ :=
  etaBar * ((k + 1 : ℝ) ^ (-(1 / 2 : ℝ))) * (T : ℝ)⁻¹
theorem zoStepSize_def (T : ℕ) (etaBar : ℝ) (k : ℕ) :
    zoStepSize T etaBar k = etaBar * ((k + 1 : ℝ) ^ (-(1 / 2 : ℝ))) * (T : ℝ)⁻¹ := (rfl)

/-- Perturbation-radius schedule `\delta_k = \bar{\delta} (k + 1)^{-1/4} T^{-1/2}` in Theorem 1. -/
@[nolint defsWithUnderscore] noncomputable def zoPerturbRadius (T : ℕ) (deltaBar : ℝ) (k : ℕ) : ℝ :=
  deltaBar * ((k + 1 : ℝ) ^ (-(1 / 4 : ℝ))) * ((T : ℝ)⁻¹ ^ (1 / 2 : ℝ))
theorem zoPerturbRadius_def (T : ℕ) (deltaBar : ℝ) (k : ℕ) : zoPerturbRadius T deltaBar k =
    deltaBar * ((k + 1 : ℝ) ^ (-(1 / 4 : ℝ))) * ((T : ℝ)⁻¹ ^ (1 / 2 : ℝ)) := (rfl)

/-- Positivity of `zoStepSize` when `1 ≤ T` and `0 < etaBar`. -/
theorem zoStepSize_pos {T : ℕ} (hT : 1 ≤ T) {etaBar : ℝ} (heta : 0 < etaBar) (k : ℕ) :
    0 < zoStepSize T etaBar k := by
  rw [zoStepSize_def]
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hT)
  have hkpos : (0 : ℝ) < k + 1 := by positivity
  positivity

/-- Positivity of `zoPerturbRadius` when `1 ≤ T` and `0 < deltaBar`. -/
theorem zoPerturbRadius_pos {T : ℕ} (hT : 1 ≤ T) {deltaBar : ℝ} (hdelta : 0 < deltaBar) (k : ℕ) :
    0 < zoPerturbRadius T deltaBar k := by
  rw [zoPerturbRadius_def]
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hT)
  have hkpos : (0 : ℝ) < k + 1 := by positivity
  positivity

/-- Square-root representation `zoStepSize T etaBar k = etaBar * (Real.sqrt (k + 1))⁻¹ * T⁻¹`. -/
theorem zoStepSize_eq_inv_sqrt (T : ℕ) (etaBar : ℝ) (k : ℕ) :
    zoStepSize T etaBar k = etaBar * (Real.sqrt (k + 1 : ℝ))⁻¹ * (T : ℝ)⁻¹ := by
  rw [zoStepSize_def, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]

/-- Squared step size `(zoStepSize T etaBar k) ^ 2 = etaBar ^ 2 * (k + 1)⁻¹ * (T⁻¹) ^ 2`. -/
theorem zoStepSize_sq (T : ℕ) (etaBar : ℝ) (k : ℕ) :
    (zoStepSize T etaBar k) ^ 2 = etaBar ^ 2 * ((k + 1 : ℝ))⁻¹ * (T : ℝ)⁻¹ ^ 2 := by
  rw [zoStepSize_eq_inv_sqrt]
  have hk : (0 : ℝ) ≤ k + 1 := by positivity
  calc (etaBar * (Real.sqrt (k + 1 : ℝ))⁻¹ * (T : ℝ)⁻¹) ^ 2
      = etaBar ^ 2 * ((Real.sqrt (k + 1 : ℝ)) ^ 2)⁻¹ * (T : ℝ)⁻¹ ^ 2 := by ring
    _ = etaBar ^ 2 * ((k + 1 : ℝ))⁻¹ * (T : ℝ)⁻¹ ^ 2 := by rw [Real.sq_sqrt hk]

/-- Upper bound `zoStepSize T etaBar k ≤ etaBar * (T : ℝ)⁻¹` for `0 ≤ etaBar`. -/
theorem zoStepSize_le (T : ℕ) {etaBar : ℝ} (heta : 0 ≤ etaBar) (k : ℕ) :
    zoStepSize T etaBar k ≤ etaBar * (T : ℝ)⁻¹ := by
  rw [zoStepSize_eq_inv_sqrt]
  have hinv : (Real.sqrt (k + 1 : ℝ))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  have hT : (0 : ℝ) ≤ (T : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg T)
  calc etaBar * (Real.sqrt (k + 1 : ℝ))⁻¹ * (T : ℝ)⁻¹ ≤ etaBar * 1 * (T : ℝ)⁻¹ := by gcongr
    _ = etaBar * (T : ℝ)⁻¹ := by ring

/-- Product identity `\eta_k \delta_k^2 = \bar{\eta} \bar{\delta}^2 T^{-2} (k + 1)^{-1}`. -/
theorem zoStepSize_mul_zoPerturbRadius_sq (T : ℕ) (etaBar deltaBar : ℝ) (k : ℕ) :
    zoStepSize T etaBar k * (zoPerturbRadius T deltaBar k) ^ 2 =
      etaBar * deltaBar ^ 2 * (T : ℝ)⁻¹ ^ 2 * ((k + 1 : ℝ))⁻¹ := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hT : (0 : ℝ) ≤ (T : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg T)
  have hpow_k : ((k + 1 : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 = (k + 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk.le]; norm_num
  have hpow_k2 : (k + 1 : ℝ) ^ (-(1 / 2 : ℝ)) * (k + 1 : ℝ) ^ (-(1 / 2 : ℝ)) =
      ((k + 1 : ℝ))⁻¹ := by rw [← Real.rpow_add hk]; norm_num [Real.rpow_neg_one]
  have hpow_T : ((T : ℝ)⁻¹ ^ (1 / 2 : ℝ)) ^ 2 = (T : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT]; norm_num
  rw [zoStepSize_def, zoPerturbRadius_def]
  calc etaBar * (k + 1 : ℝ) ^ (-(1 / 2 : ℝ)) * (T : ℝ)⁻¹ *
        (deltaBar * (k + 1 : ℝ) ^ (-(1 / 4 : ℝ)) * (T : ℝ)⁻¹ ^ (1 / 2 : ℝ)) ^ 2
      = etaBar * deltaBar ^ 2 * ((T : ℝ)⁻¹ * ((T : ℝ)⁻¹ ^ (1 / 2 : ℝ)) ^ 2) *
          ((k + 1 : ℝ) ^ (-(1 / 2 : ℝ)) * ((k + 1 : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2) := by ring
    _ = etaBar * deltaBar ^ 2 * (T : ℝ)⁻¹ ^ 2 * ((k + 1 : ℝ))⁻¹ := by
          rw [hpow_T, hpow_k, hpow_k2]; ring

/-- Ratio identity `\eta_k / \delta_k^2 = \bar{\eta} / \bar{\delta}^2` for `1 ≤ T` and
`deltaBar ≠ 0`. -/
theorem zoStepSize_div_zoPerturbRadius_sq {T : ℕ} (hT : 1 ≤ T) (etaBar : ℝ) {deltaBar : ℝ}
    (hdelta : deltaBar ≠ 0) (k : ℕ) :
    zoStepSize T etaBar k / (zoPerturbRadius T deltaBar k) ^ 2 = etaBar / deltaBar ^ 2 := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hT)
  have hTinv : (T : ℝ)⁻¹ ≠ 0 := inv_ne_zero hTpos.ne'
  have hpow_k : ((k + 1 : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 = (k + 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk.le]; norm_num
  have hpow_T : ((T : ℝ)⁻¹ ^ (1 / 2 : ℝ)) ^ 2 = (T : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hTpos.le)]; norm_num
  have hk_ne : (k + 1 : ℝ) ^ (-(1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hk _).ne'
  rw [zoStepSize_def, zoPerturbRadius_def]
  calc (etaBar * (k + 1 : ℝ) ^ (-(1 / 2 : ℝ)) * (T : ℝ)⁻¹) /
        (deltaBar * (k + 1 : ℝ) ^ (-(1 / 4 : ℝ)) * (T : ℝ)⁻¹ ^ (1 / 2 : ℝ)) ^ 2
      = (etaBar * (k + 1 : ℝ) ^ (-(1 / 2 : ℝ)) * (T : ℝ)⁻¹) /
          (deltaBar ^ 2 * (k + 1 : ℝ) ^ (-(1 / 2 : ℝ)) * (T : ℝ)⁻¹) := by
          rw [mul_pow, mul_pow, hpow_k, hpow_T]
    _ = etaBar / deltaBar ^ 2 := by field_simp [hdelta, hk_ne, hTinv]

/-- Single iteration `y_{k+1} = y_k - \eta_k \hat{g}_k` of Algorithm 1
(`main.tex`, lines 240–253). -/
@[nolint defsWithUnderscore]
noncomputable def zoStep {T : ℕ} (f : TariffSpace T → ℝ) (etaBar deltaBar : ℝ) (k : ℕ)
    (y : TariffSpace T) (u : Metric.sphere (0 : TariffSpace T) 1) : TariffSpace T :=
  y - zoStepSize T etaBar k • zoTwoPointEst f (zoPerturbRadius T deltaBar k) y (u : TariffSpace T)
theorem zoStep_def {T : ℕ} (f : TariffSpace T → ℝ) (etaBar deltaBar : ℝ) (k : ℕ)
    (y : TariffSpace T) (u : Metric.sphere (0 : TariffSpace T) 1) : zoStep f etaBar deltaBar k y u =
      y - zoStepSize T etaBar k •
        zoTwoPointEst f (zoPerturbRadius T deltaBar k) y (u : TariffSpace T) := (rfl)

/-- Multi-step trajectory `(y_k)_{k \ge 0}` generated by Algorithm 1 from initial tariff `y₀`
and unit-sphere direction sequence `v`. -/
@[nolint defsWithUnderscore]
noncomputable def zoTrajectory {T : ℕ} (f : TariffSpace T → ℝ) (etaBar deltaBar : ℝ)
    (y₀ : TariffSpace T) (v : ℕ → Metric.sphere (0 : TariffSpace T) 1) : ℕ → TariffSpace T
  | 0 => y₀
  | k + 1 => zoStep f etaBar deltaBar k (zoTrajectory f etaBar deltaBar y₀ v k) (v k)
@[simp] theorem zoTrajectory_zero {T : ℕ} (f : TariffSpace T → ℝ) (etaBar deltaBar : ℝ)
    (y₀ : TariffSpace T) (v : ℕ → Metric.sphere (0 : TariffSpace T) 1) :
    zoTrajectory f etaBar deltaBar y₀ v 0 = y₀ := (rfl)
@[simp] theorem zoTrajectory_succ {T : ℕ} (f : TariffSpace T → ℝ) (etaBar deltaBar : ℝ)
    (y₀ : TariffSpace T) (v : ℕ → Metric.sphere (0 : TariffSpace T) 1) (k : ℕ) :
    zoTrajectory f etaBar deltaBar y₀ v (k + 1) =
      zoStep f etaBar deltaBar k (zoTrajectory f etaBar deltaBar y₀ v k) (v k) := (rfl)

/-- Dataset `\mathcal{D} = \{(y_k, x_k)\}_{k=1}^{2K}` of `2 * K` tariff-response pairs
collected across `K` two-point queries of Algorithm 1 (line 268). -/
@[nolint defsWithUnderscore] noncomputable def zoCollectedDataset {T : ℕ} {ι : Type*}
    (y : ℕ → TariffSpace T) (δ : ℕ → ℝ) (v : ℕ → Metric.sphere (0 : TariffSpace T) 1)
    (xResp : TariffSpace T → EuclideanSpace ℝ ι) (K : ℕ) :
    Fin (2 * K) → TariffSpace T × EuclideanSpace ℝ ι := fun idx ↦
  let k := idx.1 / 2
  let queryPt := if idx.1 % 2 = 0 then y k else y k + δ k • (v k : TariffSpace T)
  (queryPt, xResp queryPt)
theorem zoCollectedDataset_def {T : ℕ} {ι : Type*}
    (y : ℕ → TariffSpace T) (δ : ℕ → ℝ) (v : ℕ → Metric.sphere (0 : TariffSpace T) 1)
    (xResp : TariffSpace T → EuclideanSpace ℝ ι) (K : ℕ) (idx : Fin (2 * K)) :
    zoCollectedDataset y δ v xResp K idx =
      let k := idx.1 / 2
      let queryPt := if idx.1 % 2 = 0 then y k else y k + δ k • (v k : TariffSpace T)
      (queryPt, xResp queryPt) := (rfl)

end Algorithm1

/-! ### Part 3: Spherical Expectation, Smoothing Bias, and Estimator Bounds -/

section SphericalExpectation

variable {T : ℕ}

private instance compactSpace_unitSphere (T : ℕ) :
    CompactSpace (Metric.sphere (0 : TariffSpace T) 1) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : TariffSpace T) 1)

private lemma nontrivial_tariffSpace {T : ℕ} (hT : 1 ≤ T) : Nontrivial (TariffSpace T) := by
  rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]
  exact Nat.succ_le_iff.mp hT

/-- Unbiasedness of `zoTwoPointEst`: for `1 ≤ T`, continuous `f`, and `0 < δ`, the uniform
spherical expectation of `zoTwoPointEst f δ y u` equals the gradient of the ball-smoothed
function `NonsmoothOptimization.ballSmoothedFun δ f` at `y`. -/
theorem integral_zoTwoPointEst_eq_gradient_ballSmoothedFun (hT : 1 ≤ T) {f : TariffSpace T → ℝ}
    (hf : Continuous f) {δ : ℝ} (hδ : 0 < δ) (y : TariffSpace T) :
    (∫ u : Metric.sphere (0 : TariffSpace T) 1,
        zoTwoPointEst f δ y (u : TariffSpace T)
          ∂TauCeti.Probability.uniformSphereMeasure (TariffSpace T)) =
      gradient (NonsmoothOptimization.ballSmoothedFun δ f) y := by
  let _ : Nontrivial (TariffSpace T) := nontrivial_tariffSpace hT
  have hcont1 : Continuous (fun u : Metric.sphere (0 : TariffSpace T) 1 ↦
      f (y + δ • (u : TariffSpace T)) • (u : TariffSpace T)) := by fun_prop
  have hcont2 : Continuous (fun u : Metric.sphere (0 : TariffSpace T) 1 ↦
      f y • (u : TariffSpace T)) := by fun_prop
  have hint1 : Integrable (fun u : Metric.sphere (0 : TariffSpace T) 1 ↦
      f (y + δ • (u : TariffSpace T)) • (u : TariffSpace T))
      (TauCeti.Probability.uniformSphereMeasure (TariffSpace T)) :=
    hcont1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun u : Metric.sphere (0 : TariffSpace T) 1 ↦
      f y • (u : TariffSpace T))
      (TauCeti.Probability.uniformSphereMeasure (TariffSpace T)) :=
    hcont2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrew : (fun u : Metric.sphere (0 : TariffSpace T) 1 ↦
      zoTwoPointEst f δ y (u : TariffSpace T)) =
      fun u : Metric.sphere (0 : TariffSpace T) 1 ↦
        ((T : ℝ) / δ) • (f (y + δ • (u : TariffSpace T)) • (u : TariffSpace T) -
          f y • (u : TariffSpace T)) := by
    ext u; rw [zoTwoPointEst_def, sub_smul]
  rw [hrew, integral_smul, integral_sub hint1 hint2, integral_smul,
    TauCeti.Probability.integral_coe_uniformSphereMeasure, smul_zero, sub_zero,
    NonsmoothOptimization.gradient_ballSmoothedFun_onePoint_of_continuous hf hδ y,
    finrank_euclideanSpace_fin]

/-- Ball-smoothing gradient bias bound: if `f` is differentiable everywhere with
`L_grad`-Lipschitz gradient and `0 < δ`, then
`‖gradient (NonsmoothOptimization.ballSmoothedFun δ f) y - gradient f y‖ ≤ L_grad * δ`. -/
theorem norm_gradient_ballSmoothedFun_sub_le {f : TariffSpace T → ℝ}
    (hf : Differentiable ℝ f) {L_grad : ℝ} (hL_grad : 0 ≤ L_grad)
    (hgrad_lip : ∀ y₁ y₂ : TariffSpace T, ‖gradient f y₁ - gradient f y₂‖ ≤ L_grad * ‖y₁ - y₂‖)
    {δ : ℝ} (hδ : 0 < δ) (y : TariffSpace T) :
    ‖gradient (NonsmoothOptimization.ballSmoothedFun δ f) y - gradient f y‖ ≤ L_grad * δ := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformBallMeasure (0 : TariffSpace T) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure zero_le_one
  have hcont_grad : Continuous (gradient f) :=
    (LipschitzWith.of_dist_le_mul (K := ⟨L_grad, hL_grad⟩) fun a b ↦ by
      rw [dist_eq_norm, dist_eq_norm]; exact hgrad_lip a b).continuous
  have hcont_f : Continuous f := hf.continuous
  let M : ℝ := ‖gradient f y‖ + L_grad * (1 + δ)
  have hbound_pt : ∀ x ∈ Metric.ball y 1, ∀ u ∈ Metric.closedBall (0 : TariffSpace T) 1,
      ‖InnerProductSpace.toDual ℝ (TariffSpace T) (gradient f (x + δ • u))‖ ≤ M := by
    intro x hx u hu
    rw [LinearIsometryEquiv.norm_map]
    rw [Metric.mem_ball, dist_eq_norm] at hx
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    have hdiff : ‖(x + δ • u) - y‖ ≤ 1 + δ := by
      have h1 : (x + δ • u) - y = (x - y) + δ • u := by abel
      rw [h1]
      calc ‖(x - y) + δ • u‖ ≤ ‖x - y‖ + ‖δ • u‖ := norm_add_le _ _
        _ = ‖x - y‖ + δ * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg hδ.le]
        _ ≤ 1 + δ * 1 := by gcongr
        _ = 1 + δ := by ring
    have hlip := hgrad_lip (x + δ • u) y
    have htri : ‖gradient f (x + δ • u)‖ ≤
        ‖gradient f y‖ + ‖gradient f (x + δ • u) - gradient f y‖ := by
      simpa [add_sub_cancel] using
        norm_add_le (gradient f y) (gradient f (x + δ • u) - gradient f y)
    nlinarith
  have hmeas_F : ∀ᶠ x in 𝓝 y,
      AEStronglyMeasurable (fun u : TariffSpace T ↦ f (x + δ • u))
        (TauCeti.Probability.uniformBallMeasure (0 : TariffSpace T) 1) :=
    Filter.Eventually.of_forall fun x ↦ by fun_prop
  have hint_y : Integrable (fun u : TariffSpace T ↦ f (y + δ • u))
      (TauCeti.Probability.uniformBallMeasure (0 : TariffSpace T) 1) := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : TariffSpace T) 1).exists_bound_of_continuousOn
      (by fun_prop : Continuous (fun u : TariffSpace T ↦ f (y + δ • u))).continuousOn
    refine Integrable.of_bound (by fun_prop) C ?_
    filter_upwards [TauCeti.Probability.ae_mem_closedBall_uniformBallMeasure
      (0 : TariffSpace T) 1] with u hu
    exact hC u hu
  have hmeas_F' : AEStronglyMeasurable
      (fun u : TariffSpace T ↦ InnerProductSpace.toDual ℝ (TariffSpace T) (gradient f (y + δ • u)))
      (TauCeti.Probability.uniformBallMeasure (0 : TariffSpace T) 1) := by fun_prop
  have hdom : ∀ᵐ u ∂TauCeti.Probability.uniformBallMeasure (0 : TariffSpace T) 1,
      ∀ x ∈ Metric.ball y 1,
        ‖InnerProductSpace.toDual ℝ (TariffSpace T) (gradient f (x + δ • u))‖ ≤ M := by
    filter_upwards [TauCeti.Probability.ae_mem_closedBall_uniformBallMeasure
      (0 : TariffSpace T) 1] with u hu x hx
    exact hbound_pt x hx u hu
  have hderiv_pt : ∀ᵐ u ∂TauCeti.Probability.uniformBallMeasure (0 : TariffSpace T) 1,
      ∀ x ∈ Metric.ball y 1,
        HasFDerivAt (fun z : TariffSpace T ↦ f (z + δ • u))
          (InnerProductSpace.toDual ℝ (TariffSpace T) (gradient f (x + δ • u))) x := by
    refine Filter.Eventually.of_forall fun u x _ ↦ ?_
    simpa [Function.comp_def] using
      (hf (x + δ • u)).hasGradientAt.hasFDerivAt.comp x ((hasFDerivAt_id x).add_const (δ • u))
  have hfderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds y zero_lt_one)
    hmeas_F hint_y hmeas_F' hdom (integrable_const M) hderiv_pt
  have hfderiv_smooth : HasFDerivAt (NonsmoothOptimization.ballSmoothedFun δ f)
      (∫ u : TariffSpace T, InnerProductSpace.toDual ℝ (TariffSpace T) (gradient f (y + δ • u))
        ∂TauCeti.Probability.uniformBallMeasure (0 : TariffSpace T) 1) y := by
    simpa only [funext (NonsmoothOptimization.ballSmoothedFun_def δ f)] using hfderiv
  have hint_grad : Integrable (fun u : TariffSpace T ↦ gradient f (y + δ • u))
      (TauCeti.Probability.uniformBallMeasure (0 : TariffSpace T) 1) := by
    refine Integrable.of_bound (by fun_prop) M ?_
    filter_upwards [TauCeti.Probability.ae_mem_closedBall_uniformBallMeasure
      (0 : TariffSpace T) 1] with u hu
    have hb := hbound_pt y (Metric.mem_ball_self zero_lt_one) u hu
    rwa [LinearIsometryEquiv.norm_map] at hb
  have hgrad_int : gradient (NonsmoothOptimization.ballSmoothedFun δ f) y =
      ∫ u : TariffSpace T, gradient f (y + δ • u)
        ∂TauCeti.Probability.uniformBallMeasure (0 : TariffSpace T) 1 := by
    have hgrad_eq : gradient (NonsmoothOptimization.ballSmoothedFun δ f) y =
        (InnerProductSpace.toDual ℝ (TariffSpace T)).symm
          (∫ u : TariffSpace T,
            InnerProductSpace.toDual ℝ (TariffSpace T) (gradient f (y + δ • u))
              ∂TauCeti.Probability.uniformBallMeasure (0 : TariffSpace T) 1) :=
      (hasGradientAt_iff_hasFDerivAt.mpr
        (hfderiv_smooth.congr_fderiv
          ((InnerProductSpace.toDual ℝ (TariffSpace T)).apply_symm_apply _).symm)).gradient
    have hint_dual : Integrable (fun u : TariffSpace T ↦
        InnerProductSpace.toDual ℝ (TariffSpace T) (gradient f (y + δ • u)))
        (TauCeti.Probability.uniformBallMeasure (0 : TariffSpace T) 1) :=
      (InnerProductSpace.toDual ℝ (TariffSpace T)).toContinuousLinearMap.integrable_comp hint_grad
    rw [hgrad_eq]
    exact (ContinuousLinearMap.integral_comp_comm
      (InnerProductSpace.toDual ℝ (TariffSpace T)).symm.toContinuousLinearMap hint_dual).symm.trans
      (integral_congr_ae (Filter.Eventually.of_forall fun u ↦
        (InnerProductSpace.toDual ℝ (TariffSpace T)).symm_apply_apply _))
  rw [hgrad_int,
    show gradient f y = ∫ _ : TariffSpace T, gradient f y
      ∂TauCeti.Probability.uniformBallMeasure (0 : TariffSpace T) 1 by simp,
    ← integral_sub hint_grad (integrable_const _)]
  refine (norm_integral_le_of_norm_le (integrable_const (L_grad * δ)) ?_).trans_eq (by simp)
  filter_upwards [TauCeti.Probability.ae_mem_closedBall_uniformBallMeasure
    (0 : TariffSpace T) 1] with u hu
  rw [Metric.mem_closedBall, dist_zero_right] at hu
  calc ‖gradient f (y + δ • u) - gradient f y‖
      ≤ L_grad * ‖(y + δ • u) - y‖ := hgrad_lip (y + δ • u) y
    _ = L_grad * (δ * ‖u‖) := by rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
    _ ≤ L_grad * (δ * 1) := by gcongr
    _ = L_grad * δ := by ring

/-- Nonsmooth-to-smooth two-point estimator discrepancy bound: if `1 ≤ T`, `0 < δ`, and
`|f₁ z - f₂ z| ≤ Δ` at `y` and `y + δ • v`, then
`‖zoTwoPointEst f₁ δ y v - zoTwoPointEst f₂ δ y v‖ ≤ (2 * (T : ℝ) * Δ / δ) * ‖v‖`. -/
theorem norm_zoTwoPointEst_sub_le (hT : 1 ≤ T) (f₁ f₂ : TariffSpace T → ℝ) {δ Δ : ℝ} (hδ : 0 < δ)
    (y v : TariffSpace T) (h_pert : |f₁ (y + δ • v) - f₂ (y + δ • v)| ≤ Δ)
    (h_base : |f₁ y - f₂ y| ≤ Δ) :
    ‖zoTwoPointEst f₁ δ y v - zoTwoPointEst f₂ δ y v‖ ≤ (2 * (T : ℝ) * Δ / δ) * ‖v‖ := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hT)
  have hdiff : zoTwoPointEst f₁ δ y v - zoTwoPointEst f₂ δ y v =
      ((T : ℝ) / δ) • (((f₁ (y + δ • v) - f₂ (y + δ • v)) - (f₁ y - f₂ y)) • v) := by
    rw [zoTwoPointEst_def, zoTwoPointEst_def, ← smul_sub, ← sub_smul]; congr 2; ring
  have hscalar : |(f₁ (y + δ • v) - f₂ (y + δ • v)) - (f₁ y - f₂ y)| ≤ 2 * Δ := by
    linarith [abs_sub (f₁ (y + δ • v) - f₂ (y + δ • v)) (f₁ y - f₂ y)]
  rw [hdiff, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (div_pos hTpos hδ)]
  calc ((T : ℝ) / δ) * (|(f₁ (y + δ • v) - f₂ (y + δ • v)) - (f₁ y - f₂ y)| * ‖v‖)
      ≤ ((T : ℝ) / δ) * ((2 * Δ) * ‖v‖) := by gcongr
    _ = (2 * (T : ℝ) * Δ / δ) * ‖v‖ := by ring

/-- Pointwise bound on `zoTwoPointEst` on the unit sphere when `f` has `L`-Lipschitz variation
along `y + δ • u`. -/
theorem norm_zoTwoPointEst_le_of_abs_sub_le (hT : 1 ≤ T) (f : TariffSpace T → ℝ) {δ L : ℝ}
    (hδ : 0 < δ) (y : TariffSpace T) (u : Metric.sphere (0 : TariffSpace T) 1)
    (hvar : |f (y + δ • (u : TariffSpace T)) - f y| ≤ L * δ) :
    ‖zoTwoPointEst f δ y (u : TariffSpace T)‖ ≤ (T : ℝ) * L := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hT)
  have hu_norm : ‖(u : TariffSpace T)‖ = 1 := by simp
  rw [zoTwoPointEst_def, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (div_pos hTpos hδ), hu_norm, mul_one]
  calc ((T : ℝ) / δ) * |f (y + δ • (u : TariffSpace T)) - f y|
      ≤ ((T : ℝ) / δ) * (L * δ) := by gcongr
    _ = (T : ℝ) * L := by field_simp [hδ.ne']

/-- Local Lipschitz bound on `zoTwoPointEst` on the unit sphere when
`LipschitzOnWith L f (closedBall y δ)`. -/
theorem norm_zoTwoPointEst_le_of_lipschitzOnWith (hT : 1 ≤ T) {f : TariffSpace T → ℝ} {L : ℝ≥0}
    {δ : ℝ} (hδ : 0 < δ) {y : TariffSpace T} (hf : LipschitzOnWith L f (Metric.closedBall y δ))
    (u : Metric.sphere (0 : TariffSpace T) 1) :
    ‖zoTwoPointEst f δ y (u : TariffSpace T)‖ ≤ (T : ℝ) * (L : ℝ) := by
  have hu_norm : ‖(u : TariffSpace T)‖ = 1 := by simp
  have hpert_mem : y + δ • (u : TariffSpace T) ∈ Metric.closedBall y δ := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hδ.le, hu_norm, mul_one]
  have hy_mem : y ∈ Metric.closedBall y δ := Metric.mem_closedBall_self hδ.le
  have hvar : |f (y + δ • (u : TariffSpace T)) - f y| ≤ (L : ℝ) * δ := by
    have hdist := hf.dist_le_mul (y + δ • (u : TariffSpace T)) hpert_mem y hy_mem
    rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le,
      hu_norm, mul_one] at hdist
    exact hdist
  exact norm_zoTwoPointEst_le_of_abs_sub_le hT f hδ y u hvar

end SphericalExpectation

/-! ### Part 4: Erratum 2 Counterexamples -/

section Erratum2Counterexamples

/-- **Erratum 2 Counterexample 1 (Sign Flip in Equations (7)–(9) and Algorithm 1)**:
On `T = 1` with the smooth linear minimization objective `f(y) = y 0`, the literal paper
estimator `zoTwoPointEstPaper f δ y u = ((1 : ℝ) / δ) • ((f y - f (y + δ • u)) • u)` equals
`-gradient f y` at every unit sphere direction `u` (and in expectation), so the literal update
`y - η • zoTwoPointEstPaper f δ y u` strictly increases `f` in every realization. -/
theorem erratum2_sign_ascent_counterexample :
    ∃ f : TariffSpace 1 → ℝ,
      (∀ y : TariffSpace 1, gradient f y = onesVec 1) ∧
      (∀ (δ : ℝ) (y : TariffSpace 1), 0 < δ →
        (∫ u : Metric.sphere (0 : TariffSpace 1) 1,
            zoTwoPointEstPaper f δ y (u : TariffSpace 1)
              ∂TauCeti.Probability.uniformSphereMeasure (TariffSpace 1)) =
          -gradient f y) ∧
      (∀ (η δ : ℝ) (y : TariffSpace 1) (u : Metric.sphere (0 : TariffSpace 1) 1),
        0 < η → 0 < δ →
        f y < f (y - η • zoTwoPointEstPaper f δ y (u : TariffSpace 1))) := by
  let f : TariffSpace 1 → ℝ := fun y ↦ y 0
  have hgrad : ∀ y : TariffSpace 1, gradient f y = onesVec 1 := by
    intro y
    have hlin : f = innerSL ℝ (onesVec 1) := by
      ext z; simp [f, inner_onesVec_left]
    rw [hlin, (hasGradientAt_iff_hasFDerivAt.mpr (innerSL ℝ (onesVec 1)).hasFDerivAt).gradient]
  have hpt : ∀ (δ : ℝ) (y : TariffSpace 1) (u : Metric.sphere (0 : TariffSpace 1) 1),
      0 < δ → zoTwoPointEstPaper f δ y (u : TariffSpace 1) = -onesVec 1 := by
    intro δ y u hδ
    have hu_sq : ((u : TariffSpace 1) 0) ^ 2 = 1 := by
      have hsq : ‖(u : TariffSpace 1)‖ ^ 2 = 1 := by simp
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    ext t; fin_cases t
    simp only [zoTwoPointEstPaper_def, f, Nat.cast_one, one_div, PiLp.smul_apply, PiLp.add_apply,
      smul_eq_mul, PiLp.neg_apply, onesVec_apply]
    have hsub : y 0 - (y 0 + δ * (u : TariffSpace 1) 0) = -(δ * (u : TariffSpace 1) 0) := by ring
    rw [hsub]
    calc δ⁻¹ * (-(δ * (u : TariffSpace 1) 0) * (u : TariffSpace 1) 0)
        = -(δ⁻¹ * δ) * ((u : TariffSpace 1) 0) ^ 2 := by ring
      _ = -1 := by rw [inv_mul_cancel₀ hδ.ne', hu_sq]; ring
  refine ⟨f, hgrad, ?_, ?_⟩
  · intro δ y hδ
    have hrew : (fun u : Metric.sphere (0 : TariffSpace 1) 1 ↦
        zoTwoPointEstPaper f δ y (u : TariffSpace 1)) = fun _ ↦ -onesVec 1 :=
      funext fun u ↦ hpt δ y u hδ
    rw [hrew, integral_const, probReal_univ, one_smul, hgrad y]
  · intro η δ y u hη hδ
    rw [hpt δ y u hδ]
    simp only [f, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, onesVec_apply, smul_eq_mul]
    linarith

/-- **Erratum 2 Counterexample 2 (Absence of Global Lipschitz Constant for `\tilde{J}_0`)**:
For `T = 1`, nonempty compact polyhedron `C = [-10, 10]`, `Λ = 0`, `μ = 0`, `lam = 1`, `yBar = 0`,
the smoothed Stackelberg objective `smoothLeaderObj` simplifies to `y ↦ ‖y‖ ^ 2`, which is not
globally `LipschitzWith L` on `TariffSpace 1` for any `L : ℝ≥0`. -/
theorem erratum2_smoothLeaderObj_not_global_lipschitz_counterexample :
    ∃ (G : Matrix (Fin 2) (Fin 1) ℝ) (h : Fin 2 → ℝ)
      (Θ_A : Matrix (Fin 1) (Fin 1) ℝ) (Θ_b : EuclideanSpace ℝ (Fin 1))
      (A : Matrix (Fin 1) (Fin 1) ℝ) (Λ : Matrix (Fin 1) (Fin 1) ℝ) (μ lam yBar : ℝ),
      (polyhedron G h).Nonempty ∧ IsCompact (polyhedron G h) ∧ 0 < lam ∧
      ∀ {β : ℝ} (hβ : 0 < β) (L : ℝ≥0),
        ¬ LipschitzWith L (smoothLeaderObj G h hβ Θ_A Θ_b A Λ μ lam yBar) := by
  let G : Matrix (Fin 2) (Fin 1) ℝ := fun r _ ↦ if r = 0 then 1 else -1
  let h : Fin 2 → ℝ := fun _ ↦ 10
  have hmem_iff (x : EuclideanSpace ℝ (Fin 1)) :
      x ∈ polyhedron G h ↔ -10 ≤ x 0 ∧ x 0 ≤ 10 := by
    rw [mem_polyhedron_iff]
    refine ⟨fun hall ↦ ?_, fun ⟨hlo, hhi⟩ r ↦ ?_⟩
    · have h0 := hall 0
      have h1 := hall 1
      simp only [G, h, Matrix.mulVec, dotProduct, Fin.sum_univ_one] at h0 h1
      norm_num at h0 h1
      exact ⟨by linarith, h0⟩
    · fin_cases r
      · simp only [G, h, Matrix.mulVec, dotProduct, Fin.sum_univ_one]; norm_num; exact hhi
      · simp only [G, h, Matrix.mulVec, dotProduct, Fin.sum_univ_one]; norm_num; linarith
  have hne : (polyhedron G h).Nonempty := ⟨0, by rw [hmem_iff]; norm_num⟩
  have hcomp : IsCompact (polyhedron G h) := by
    refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_polyhedron G h, ?_⟩
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 1))]
    refine ⟨10, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx' := (hmem_iff x).mp hx
    refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
    simp only [Real.norm_eq_abs, sq_abs]; nlinarith
  refine ⟨G, h, 0, 0, 0, 0, 0, 1, 0, hne, hcomp, zero_lt_one, fun {β} hβ L hlip ↦ ?_⟩
  let y₁ : TariffSpace 1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ (L : ℝ) + 1)
  have hdist := hlip.dist_le_mul y₁ 0
  have heval (y : TariffSpace 1) :
      smoothLeaderObj G h hβ (0 : Matrix (Fin 1) (Fin 1) ℝ) (0 : EuclideanSpace ℝ (Fin 1))
        (0 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 0 y = ‖y‖ ^ 2 := by
    rw [smoothLeaderObj_def, leaderObj_def]; simp
  rw [Real.dist_eq, dist_eq_norm, heval y₁, heval 0, norm_zero] at hdist
  have hsq_nonneg : 0 ≤ ‖y₁‖ ^ 2 := sq_nonneg ‖y₁‖
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    abs_of_nonneg hsq_nonneg] at hdist
  have hy₁_norm : ‖y₁‖ = (L : ℝ) + 1 := by
    have hpos : 0 ≤ (L : ℝ) + 1 := by positivity
    rw [EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, y₁,
      Real.norm_eq_abs, sq_abs]
    exact Real.sqrt_sq hpos
  rw [hy₁_norm] at hdist
  nlinarith [L.coe_nonneg]

end Erratum2Counterexamples

end Papers.arxiv_2605_00588
