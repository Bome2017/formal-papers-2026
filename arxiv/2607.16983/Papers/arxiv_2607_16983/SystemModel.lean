module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyan Ma, Shahryar Zehtabi, Yinan Zou,
   Taejoon Kim, Christopher G. Brinton, "Transmit Coefficients and Receive Combining Vector
   Design for OTA-FL with Imperfect CSI", arXiv:2607.16983 (v1),
   https://arxiv.org/abs/2607.16983. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_16983/README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.Integration

/-!
# System Model and Instantaneous MSE Identity for OTA-FL with Imperfect CSI

Formalization of the system model and exact instantaneous mean squared error (MSE) decomposition
for over-the-air federated learning (OTA-FL) with imperfect channel state information (CSI) from
Xiaoyan Ma, Shahryar Zehtabi, Yinan Zou, Taejoon Kim, and Christopher G. Brinton, "Transmit
Coefficients and Receive Combining Vector Design for OTA-FL with Imperfect CSI",
`arXiv:2607.16983v1`.

## Main declarations

* `localLoss`, `globalLoss`, `weightedGlobalLoss`, `weightedGlobalLoss_eq_globalLoss`,
  `IsGlobalMinimizer`, `avg_min_le_globalLoss`: empirical local and global risk objectives and
  global optimality predicate on `EuclideanSpace ℝ (Fin N)`.
* `localIterate`, `aggLocalGrad`, `avgAggGrad`, `coordMean`, `coordVar`, `globalCoordMean`,
  `globalCoordVar`, `normalizedSignal`, `sum_coordMean_sub_sq`, `sum_normalizedSignal_eq`:
  `I`-step local stochastic gradient descent trajectory, coordinate statistics, and normalized
  upload signals.
* `receivedSignal`, `combinedSignal`, `roundMSE`, `instMSEFormula`, `longTermMSE`,
  `IsPowerFeasible`, `instMSEFormula_eq_exact`, `exists_instMSEFormula_witness`: uplink OTA
  channel model, power constraints, exact probability-space instantaneous MSE identity, and
  concrete finite witness.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.16983v1`):
* Section II: `localLoss`, `weightedGlobalLoss`, `globalLoss`,
  `localIterate`, `aggLocalGrad`, `coordMean`,
  `coordVar`, `normalizedSignal`, `receivedSignal`, `combinedSignal`, `roundMSE`,
  `instMSEFormula`, `instMSEFormula_eq_exact`, and `IsPowerFeasible`.
* Section III-B:
  `longTermMSE` and `IsPowerFeasible`.

## Formalization Notes

None.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

open scoped BigOperators ComplexConjugate InnerProductSpace MeasureTheory ProbabilityTheory
open Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2607_16983

/-! ### 1. Empirical Risk Functions and Global Minimizers -/

section EmpiricalRisk

/-- Local empirical risk of device `k` at parameter vector `w : EuclideanSpace ℝ (Fin N)` over
`D` training samples with per-sample loss `f w i`. -/
noncomputable def localLoss {N D : ℕ} (f : EuclideanSpace ℝ (Fin N) → Fin D → ℝ)
    (w : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (D : ℝ)⁻¹ * ∑ i : Fin D, f w i

/-- Definitional unfolding of `localLoss`. -/
theorem localLoss_def {N D : ℕ} (f : EuclideanSpace ℝ (Fin N) → Fin D → ℝ)
    (w : EuclideanSpace ℝ (Fin N)) :
    localLoss f w = (D : ℝ)⁻¹ * ∑ i : Fin D, f w i :=
  rfl

/-- Unweighted global empirical risk across `K` devices with local loss functions `F k`. -/
noncomputable def globalLoss {K N : ℕ} (F : Fin K → EuclideanSpace ℝ (Fin N) → ℝ)
    (w : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k : Fin K, F k w

/-- Definitional unfolding of `globalLoss`. -/
theorem globalLoss_def {K N : ℕ} (F : Fin K → EuclideanSpace ℝ (Fin N) → ℝ)
    (w : EuclideanSpace ℝ (Fin N)) :
    globalLoss F w = (K : ℝ)⁻¹ * ∑ k : Fin K, F k w :=
  rfl

/-- Dataset-size-weighted global empirical risk across `K` devices where device `k` holds `D k`
training samples. -/
noncomputable def weightedGlobalLoss {K N : ℕ} (D : Fin K → ℕ)
    (F : Fin K → EuclideanSpace ℝ (Fin N) → ℝ) (w : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (∑ k : Fin K, (D k : ℝ))⁻¹ * ∑ k : Fin K, (D k : ℝ) * F k w

/-- Definitional unfolding of `weightedGlobalLoss`. -/
theorem weightedGlobalLoss_def {K N : ℕ} (D : Fin K → ℕ)
    (F : Fin K → EuclideanSpace ℝ (Fin N) → ℝ) (w : EuclideanSpace ℝ (Fin N)) :
    weightedGlobalLoss D F w = (∑ k : Fin K, (D k : ℝ))⁻¹ * ∑ k : Fin K, (D k : ℝ) * F k w :=
  rfl

/-- When `0 < K` and every device holds the same positive number `D₀` of samples, the weighted
global loss equals the unweighted `globalLoss`. -/
theorem weightedGlobalLoss_eq_globalLoss {K N D₀ : ℕ} (hK : 0 < K) (hD₀ : 0 < D₀)
    {D : Fin K → ℕ} (hD : ∀ k : Fin K, D k = D₀)
    (F : Fin K → EuclideanSpace ℝ (Fin N) → ℝ) (w : EuclideanSpace ℝ (Fin N)) :
    weightedGlobalLoss D F w = globalLoss F w := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hD₀_ne : (D₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD₀.ne'
  rw [weightedGlobalLoss_def, globalLoss_def]
  have hDen : ∑ k : Fin K, (D k : ℝ) = (K : ℝ) * (D₀ : ℝ) := by
    simp [hD, nsmul_eq_mul]
  have hNum : ∑ k : Fin K, (D k : ℝ) * F k w = (D₀ : ℝ) * ∑ k : Fin K, F k w := by
    simp [hD, Finset.mul_sum]
  rw [hDen, hNum]
  field_simp

/-- Global optimality predicate: `wStar` minimizes `F` over `EuclideanSpace ℝ (Fin N)`. -/
def IsGlobalMinimizer {N : ℕ} (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (wStar : EuclideanSpace ℝ (Fin N)) : Prop :=
  ∀ w, F wStar ≤ F w

/-- Characterization of `IsGlobalMinimizer`. -/
@[simp, grind =]
theorem isGlobalMinimizer_iff {N : ℕ} (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (wStar : EuclideanSpace ℝ (Fin N)) :
    IsGlobalMinimizer F wStar ↔ ∀ w, F wStar ≤ F w :=
  Iff.rfl

/-- If each local loss `F k` has minimizer `wStar k` and `0 < K`, the average optimal local loss
lower-bounds `globalLoss F w` for every `w`. -/
theorem avg_min_le_globalLoss {K N : ℕ} (hK : 0 < K)
    (F : Fin K → EuclideanSpace ℝ (Fin N) → ℝ)
    (wStar : Fin K → EuclideanSpace ℝ (Fin N))
    (hMin : ∀ k : Fin K, IsGlobalMinimizer (F k) (wStar k))
    (w : EuclideanSpace ℝ (Fin N)) :
    (K : ℝ)⁻¹ * ∑ k : Fin K, F k (wStar k) ≤ globalLoss F w := by
  have hK_nonneg : (0 : ℝ) ≤ (K : ℝ)⁻¹ := by positivity
  rw [globalLoss_def]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun k _ ↦ (isGlobalMinimizer_iff (F k) (wStar k)).mp (hMin k) w)
    hK_nonneg

end EmpiricalRisk

/-! ### 2. Local SGD Updates, Empirical Moments, and Signal Normalization -/

section LocalSGDAndNormalization

private lemma piLp_sum_apply {ι 𝕜 : Type*} [RCLike 𝕜]
    {α : Type*} (s : Finset α) (f : α → EuclideanSpace 𝕜 ι) (n : ι) :
    (∑ a ∈ s, f a) n = ∑ a ∈ s, f a n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- `i`-th local SGD iterate starting from `w₀` with learning rate `lam` and stochastic gradient
sequence `g`. -/
noncomputable def localIterate {N : ℕ} (w₀ : EuclideanSpace ℝ (Fin N))
    (g : ℕ → EuclideanSpace ℝ (Fin N)) (lam : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin N)
  | 0 => w₀
  | i + 1 => localIterate w₀ g lam i - lam • g i

/-- Initial condition of `localIterate`. -/
@[simp, grind =]
theorem localIterate_zero {N : ℕ} (w₀ : EuclideanSpace ℝ (Fin N))
    (g : ℕ → EuclideanSpace ℝ (Fin N)) (lam : ℝ) :
    localIterate w₀ g lam 0 = w₀ :=
  rfl

/-- One-step recurrence of `localIterate`. -/
@[simp, grind =]
theorem localIterate_succ {N : ℕ} (w₀ : EuclideanSpace ℝ (Fin N))
    (g : ℕ → EuclideanSpace ℝ (Fin N)) (lam : ℝ) (i : ℕ) :
    localIterate w₀ g lam (i + 1) = localIterate w₀ g lam i - lam • g i :=
  rfl

/-- Total parameter displacement `w₀ - localIterate w₀ g lam i` equals `lam` times the sum of
the first `i` stochastic gradients. -/
theorem localIterate_sub_eq {N : ℕ} (w₀ : EuclideanSpace ℝ (Fin N))
    (g : ℕ → EuclideanSpace ℝ (Fin N)) (lam : ℝ) (i : ℕ) :
    w₀ - localIterate w₀ g lam i = lam • ∑ q ∈ Finset.range i, g q := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [localIterate_succ, Finset.sum_range_succ, smul_add, ← ih]
    abel

/-- Coordinate evaluation of `localIterate` at index `n : Fin N`. -/
theorem localIterate_apply {N : ℕ} (w₀ : EuclideanSpace ℝ (Fin N))
    (g : ℕ → EuclideanSpace ℝ (Fin N)) (lam : ℝ) (i : ℕ) (n : Fin N) :
    localIterate w₀ g lam i n = w₀ n - lam * ∑ q ∈ Finset.range i, g q n := by
  have hSub := congr_arg (fun v : EuclideanSpace ℝ (Fin N) ↦ v n) (localIterate_sub_eq w₀ g lam i)
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, piLp_sum_apply] at hSub
  linarith

/-- Accumulated local gradient vector `∑ i ∈ Finset.range I, g i` over `I` local updates. -/
noncomputable def aggLocalGrad {N : ℕ} (I : ℕ) (g : ℕ → EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  ∑ i ∈ Finset.range I, g i

/-- Definitional unfolding of `aggLocalGrad`. -/
theorem aggLocalGrad_def {N : ℕ} (I : ℕ) (g : ℕ → EuclideanSpace ℝ (Fin N)) :
    aggLocalGrad I g = ∑ i ∈ Finset.range I, g i :=
  rfl

/-- Coordinate evaluation of `aggLocalGrad`. -/
@[simp, grind =]
theorem aggLocalGrad_apply {N : ℕ} (I : ℕ) (g : ℕ → EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    aggLocalGrad I g n = ∑ i ∈ Finset.range I, g i n := by
  rw [aggLocalGrad_def, piLp_sum_apply]

/-- For nonzero learning rate `lam ≠ 0`, `aggLocalGrad I g` equals `lam⁻¹ • (w₀ - w_I)`. -/
theorem aggLocalGrad_eq_inv_smul_sub {N : ℕ} (w₀ : EuclideanSpace ℝ (Fin N))
    (g : ℕ → EuclideanSpace ℝ (Fin N)) {lam : ℝ} (hlam : lam ≠ 0) (I : ℕ) :
    aggLocalGrad I g = lam⁻¹ • (w₀ - localIterate w₀ g lam I) := by
  rw [aggLocalGrad_def, localIterate_sub_eq, smul_smul, inv_mul_cancel₀ hlam, one_smul]

/-- Network-wide average of accumulated local gradients across `K` devices. -/
noncomputable def avgAggGrad {K N : ℕ} (theta : Fin K → EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  (K : ℝ)⁻¹ • ∑ k : Fin K, theta k

/-- Definitional unfolding of `avgAggGrad`. -/
theorem avgAggGrad_def {K N : ℕ} (theta : Fin K → EuclideanSpace ℝ (Fin N)) :
    avgAggGrad theta = (K : ℝ)⁻¹ • ∑ k : Fin K, theta k :=
  rfl

/-- Coordinate evaluation of `avgAggGrad`. -/
@[simp, grind =]
theorem avgAggGrad_apply {K N : ℕ} (theta : Fin K → EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    avgAggGrad theta n = (K : ℝ)⁻¹ * ∑ k : Fin K, theta k n := by
  rw [avgAggGrad_def, PiLp.smul_apply, smul_eq_mul, piLp_sum_apply]

/-- Empirical mean of the `N` coordinates of `v : EuclideanSpace ℝ (Fin N)`. -/
noncomputable def coordMean {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n : Fin N, v n

/-- Definitional unfolding of `coordMean`. -/
theorem coordMean_def {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    coordMean v = (N : ℝ)⁻¹ * ∑ n : Fin N, v n :=
  rfl

/-- Empirical variance of the `N` coordinates of `v : EuclideanSpace ℝ (Fin N)`. -/
noncomputable def coordVar {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n : Fin N, (v n - coordMean v) ^ 2

/-- Definitional unfolding of `coordVar`. -/
theorem coordVar_def {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    coordVar v = (N : ℝ)⁻¹ * ∑ n : Fin N, (v n - coordMean v) ^ 2 :=
  rfl

/-- Global empirical coordinate mean averaged across all `K` devices. -/
noncomputable def globalCoordMean {K N : ℕ} (theta : Fin K → EuclideanSpace ℝ (Fin N)) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k : Fin K, coordMean (theta k)

/-- Definitional unfolding of `globalCoordMean`. -/
theorem globalCoordMean_def {K N : ℕ} (theta : Fin K → EuclideanSpace ℝ (Fin N)) :
    globalCoordMean theta = (K : ℝ)⁻¹ * ∑ k : Fin K, coordMean (theta k) :=
  rfl

/-- Global empirical coordinate variance averaged across all `K` devices. -/
noncomputable def globalCoordVar {K N : ℕ} (theta : Fin K → EuclideanSpace ℝ (Fin N)) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k : Fin K, coordVar (theta k)

/-- Definitional unfolding of `globalCoordVar`. -/
theorem globalCoordVar_def {K N : ℕ} (theta : Fin K → EuclideanSpace ℝ (Fin N)) :
    globalCoordVar theta = (K : ℝ)⁻¹ * ∑ k : Fin K, coordVar (theta k) :=
  rfl

/-- Normalized transmit vector for device `k` obtained by centering `theta k` at
`globalCoordMean theta` and scaling by `(Real.sqrt (globalCoordVar theta))⁻¹`. -/
noncomputable def normalizedSignal {K N : ℕ} (theta : Fin K → EuclideanSpace ℝ (Fin N))
    (k : Fin K) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun n : Fin N ↦
    (theta k n - globalCoordMean theta) / Real.sqrt (globalCoordVar theta))

/-- Definitional unfolding of `normalizedSignal`. -/
theorem normalizedSignal_def {K N : ℕ} (theta : Fin K → EuclideanSpace ℝ (Fin N)) (k : Fin K) :
    normalizedSignal theta k =
      WithLp.toLp 2 (fun n : Fin N ↦
        (theta k n - globalCoordMean theta) / Real.sqrt (globalCoordVar theta)) :=
  rfl

/-- Coordinate evaluation of `normalizedSignal`. -/
@[simp, grind =]
theorem normalizedSignal_apply {K N : ℕ} (theta : Fin K → EuclideanSpace ℝ (Fin N))
    (k : Fin K) (n : Fin N) :
    normalizedSignal theta k n =
      (theta k n - globalCoordMean theta) / Real.sqrt (globalCoordVar theta) :=
  rfl

/-- Coordinate empirical variance `coordVar v` is always non-negative. -/
theorem coordVar_nonneg {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) : 0 ≤ coordVar v := by
  rw [coordVar_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ ↦ sq_nonneg _)

/-- Global coordinate empirical variance `globalCoordVar theta` is always non-negative. -/
theorem globalCoordVar_nonneg {K N : ℕ} (theta : Fin K → EuclideanSpace ℝ (Fin N)) :
    0 ≤ globalCoordVar theta := by
  rw [globalCoordVar_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ coordVar_nonneg (theta k))

/-- If every device's empirical variance `coordVar (theta k)` is bounded above by `Gamma` and
`0 < K`, then `globalCoordVar theta ≤ Gamma`. -/
theorem globalCoordVar_le_of_forall_le {K N : ℕ} (hK : 0 < K)
    (theta : Fin K → EuclideanSpace ℝ (Fin N)) {Gamma : ℝ}
    (hGamma : ∀ k : Fin K, coordVar (theta k) ≤ Gamma) :
    globalCoordVar theta ≤ Gamma := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [globalCoordVar_def]
  calc
    (K : ℝ)⁻¹ * ∑ k : Fin K, coordVar (theta k)
      ≤ (K : ℝ)⁻¹ * ∑ _k : Fin K, Gamma :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hGamma k) (by positivity)
    _ = Gamma := by simp [hK_ne]

/-- Parallel-axis identity for coordinate deviations around an arbitrary center `c : ℝ`. -/
theorem sum_coordMean_sub_sq {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) (c : ℝ) :
    ∑ n : Fin N, (v n - c) ^ 2 = (N : ℝ) * coordVar v + (N : ℝ) * (coordMean v - c) ^ 2 := by
  by_cases hN : N = 0
  · subst hN
    simp
  · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hSum : ∑ n : Fin N, v n = (N : ℝ) * coordMean v := by
      rw [coordMean_def, ← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul]
    have hVar : ∑ n : Fin N, (v n - coordMean v) ^ 2 = (N : ℝ) * coordVar v := by
      rw [coordVar_def, ← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul]
    have hDecomp : ∀ n : Fin N,
        (v n - c) ^ 2 = (v n - coordMean v) ^ 2 +
          2 * (coordMean v - c) * (v n - coordMean v) + (coordMean v - c) ^ 2 := by
      intro n
      ring
    simp_rw [hDecomp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hSum, hVar]
    ring

/-- The global coordinate mean equals the coordinate mean of the average accumulated gradient
`avgAggGrad theta`. -/
theorem globalCoordMean_eq_coordMean_avgAggGrad {K N : ℕ}
    (theta : Fin K → EuclideanSpace ℝ (Fin N)) :
    globalCoordMean theta = coordMean (avgAggGrad theta) := by
  rw [globalCoordMean_def, coordMean_def]
  simp only [coordMean_def, avgAggGrad_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Sum of normalized local signals across all `K` devices expressed in terms of `avgAggGrad`,
`globalCoordMean`, and `globalCoordVar`. -/
theorem sum_normalizedSignal_eq {K N : ℕ} (hK : 0 < K)
    (theta : Fin K → EuclideanSpace ℝ (Fin N)) (hVar : 0 < globalCoordVar theta) :
    ∑ k : Fin K, normalizedSignal theta k =
      ((K : ℝ) / Real.sqrt (globalCoordVar theta)) •
        (avgAggGrad theta - WithLp.toLp 2 (fun _ : Fin N ↦ globalCoordMean theta)) := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hSqrt_ne : Real.sqrt (globalCoordVar theta) ≠ 0 := Real.sqrt_ne_zero'.mpr hVar
  ext n
  rw [piLp_sum_apply]
  simp only [normalizedSignal_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply,
    avgAggGrad_apply]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

end LocalSGDAndNormalization

/-! ### 3. OTA Uplink Channel Model and Power Constraints -/

section OTAChannelModel

/-- Received uplink signal matrix `Y : Fin M → Fin N → ℂ` at the `M`-antenna parameter server
over `N` signal slots, given true channel vectors `hTrue k`, transmit coefficients `mu k`,
normalized real local signals `s k`, and additive receiver noise `Z`. -/
def receivedSignal {K M N : ℕ} (hTrue : Fin K → EuclideanSpace ℂ (Fin M))
    (mu : Fin K → ℂ) (s : Fin K → EuclideanSpace ℝ (Fin N)) (Z : Fin M → Fin N → ℂ)
    (m : Fin M) (n : Fin N) : ℂ :=
  ∑ k : Fin K, hTrue k m * mu k * (s k n : ℂ) + Z m n

/-- Definitional unfolding of `receivedSignal`. -/
theorem receivedSignal_def {K M N : ℕ} (hTrue : Fin K → EuclideanSpace ℂ (Fin M))
    (mu : Fin K → ℂ) (s : Fin K → EuclideanSpace ℝ (Fin N)) (Z : Fin M → Fin N → ℂ)
    (m : Fin M) (n : Fin N) :
    receivedSignal hTrue mu s Z m n = ∑ k : Fin K, hTrue k m * mu k * (s k n : ℂ) + Z m n :=
  rfl

/-- Linear receive-combined signal `bᴴ Y` at slot `n : Fin N`. -/
def combinedSignal {M N : ℕ} (b : EuclideanSpace ℂ (Fin M)) (Y : Fin M → Fin N → ℂ)
    (n : Fin N) : ℂ :=
  ∑ m : Fin M, star (b m) * Y m n

/-- Definitional unfolding of `combinedSignal`. -/
theorem combinedSignal_def {M N : ℕ} (b : EuclideanSpace ℂ (Fin M)) (Y : Fin M → Fin N → ℂ)
    (n : Fin N) :
    combinedSignal b Y n = ∑ m : Fin M, star (b m) * Y m n :=
  rfl

/-- Per-coordinate expected MSE factor for one communication round, decomposed into signal
misalignment, channel estimation error distortion, and receiver noise. -/
noncomputable def roundMSE {K M : ℕ} (b : EuclideanSpace ℂ (Fin M))
    (hHat : Fin K → EuclideanSpace ℂ (Fin M)) (mu : Fin K → ℂ)
    (sigmaH2 sigma02 : ℝ) : ℝ :=
  ∑ k : Fin K, ‖⟪b, hHat k⟫_ℂ * mu k - 1‖ ^ 2 +
    ∑ k : Fin K, ‖mu k‖ ^ 2 * sigmaH2 * ‖b‖ ^ 2 + ‖b‖ ^ 2 * sigma02

/-- Definitional unfolding of `roundMSE`. -/
theorem roundMSE_def {K M : ℕ} (b : EuclideanSpace ℂ (Fin M))
    (hHat : Fin K → EuclideanSpace ℂ (Fin M)) (mu : Fin K → ℂ)
    (sigmaH2 sigma02 : ℝ) :
    roundMSE b hHat mu sigmaH2 sigma02 =
      ∑ k : Fin K, ‖⟪b, hHat k⟫_ℂ * mu k - 1‖ ^ 2 +
        ∑ k : Fin K, ‖mu k‖ ^ 2 * sigmaH2 * ‖b‖ ^ 2 + ‖b‖ ^ 2 * sigma02 :=
  rfl

/-- Instantaneous MSE across all `N` coordinates for one communication round. -/
noncomputable def instMSEFormula {K M : ℕ} (N : ℕ) (b : EuclideanSpace ℂ (Fin M))
    (hHat : Fin K → EuclideanSpace ℂ (Fin M)) (mu : Fin K → ℂ)
    (sigmaH2 sigma02 : ℝ) : ℝ :=
  (N : ℝ) * roundMSE b hHat mu sigmaH2 sigma02

/-- Definitional unfolding of `instMSEFormula`. -/
theorem instMSEFormula_def {K M : ℕ} (N : ℕ) (b : EuclideanSpace ℂ (Fin M))
    (hHat : Fin K → EuclideanSpace ℂ (Fin M)) (mu : Fin K → ℂ)
    (sigmaH2 sigma02 : ℝ) :
    instMSEFormula N b hHat mu sigmaH2 sigma02 = (N : ℝ) * roundMSE b hHat mu sigmaH2 sigma02 :=
  rfl

/-- Cumulative time-averaged MSE objective across `T` communication rounds. -/
noncomputable def longTermMSE {T K M : ℕ} (b : Fin T → EuclideanSpace ℂ (Fin M))
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M)) (mu : Fin T → Fin K → ℂ)
    (sigmaH2 sigma02 : ℝ) : ℝ :=
  ∑ t : Fin T, roundMSE (b t) (hHat t) (mu t) sigmaH2 sigma02

/-- Definitional unfolding of `longTermMSE`. -/
theorem longTermMSE_def {T K M : ℕ} (b : Fin T → EuclideanSpace ℂ (Fin M))
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M)) (mu : Fin T → Fin K → ℂ)
    (sigmaH2 sigma02 : ℝ) :
    longTermMSE b hHat mu sigmaH2 sigma02 =
      ∑ t : Fin T, roundMSE (b t) (hHat t) (mu t) sigmaH2 sigma02 :=
  rfl

/-- Non-negativity of `roundMSE` when error variances `sigmaH2` and `sigma02` are non-negative. -/
theorem roundMSE_nonneg {K M : ℕ} (b : EuclideanSpace ℂ (Fin M))
    (hHat : Fin K → EuclideanSpace ℂ (Fin M)) (mu : Fin K → ℂ)
    {sigmaH2 sigma02 : ℝ} (hH : 0 ≤ sigmaH2) (h0 : 0 ≤ sigma02) :
    0 ≤ roundMSE b hHat mu sigmaH2 sigma02 := by
  rw [roundMSE_def]
  have h1 : 0 ≤ ∑ k : Fin K, ‖⟪b, hHat k⟫_ℂ * mu k - 1‖ ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∑ k : Fin K, ‖mu k‖ ^ 2 * sigmaH2 * ‖b‖ ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (sq_nonneg _) hH) (sq_nonneg _)
  have h3 : 0 ≤ ‖b‖ ^ 2 * sigma02 := mul_nonneg (sq_nonneg _) h0
  linarith

/-- Non-negativity of `instMSEFormula` when `0 ≤ sigmaH2` and `0 ≤ sigma02`. -/
theorem instMSEFormula_nonneg {K M : ℕ} (N : ℕ) (b : EuclideanSpace ℂ (Fin M))
    (hHat : Fin K → EuclideanSpace ℂ (Fin M)) (mu : Fin K → ℂ)
    {sigmaH2 sigma02 : ℝ} (hH : 0 ≤ sigmaH2) (h0 : 0 ≤ sigma02) :
    0 ≤ instMSEFormula N b hHat mu sigmaH2 sigma02 := by
  rw [instMSEFormula_def]
  exact mul_nonneg (Nat.cast_nonneg N) (roundMSE_nonneg b hHat mu hH h0)

/-- Non-negativity of `longTermMSE` when `0 ≤ sigmaH2` and `0 ≤ sigma02`. -/
theorem longTermMSE_nonneg {T K M : ℕ} (b : Fin T → EuclideanSpace ℂ (Fin M))
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M)) (mu : Fin T → Fin K → ℂ)
    {sigmaH2 sigma02 : ℝ} (hH : 0 ≤ sigmaH2) (h0 : 0 ≤ sigma02) :
    0 ≤ longTermMSE b hHat mu sigmaH2 sigma02 := by
  rw [longTermMSE_def]
  exact Finset.sum_nonneg fun t _ ↦ roundMSE_nonneg (b t) (hHat t) (mu t) hH h0

/-- Joint peak and long-term average transmit power feasibility for transmit coefficients
`mu : Fin T → Fin K → ℂ` subject to per-device limits `Pmax` and `Pave`. -/
def IsPowerFeasible {T K : ℕ} (Pmax Pave : Fin K → ℝ) (mu : Fin T → Fin K → ℂ) : Prop :=
  (∀ k t, ‖mu t k‖ ^ 2 ≤ Pmax k) ∧
    (∀ k, (T : ℝ)⁻¹ * ∑ t : Fin T, ‖mu t k‖ ^ 2 ≤ Pave k)

/-- Definitional unfolding of `IsPowerFeasible`. -/
theorem isPowerFeasible_def {T K : ℕ} (Pmax Pave : Fin K → ℝ) (mu : Fin T → Fin K → ℂ) :
    IsPowerFeasible Pmax Pave mu =
      ((∀ k t, ‖mu t k‖ ^ 2 ≤ Pmax k) ∧
        (∀ k, (T : ℝ)⁻¹ * ∑ t : Fin T, ‖mu t k‖ ^ 2 ≤ Pave k)) :=
  rfl

/-- Characterization of `IsPowerFeasible`. -/
@[simp, grind =]
theorem isPowerFeasible_iff {T K : ℕ} (Pmax Pave : Fin K → ℝ) (mu : Fin T → Fin K → ℂ) :
    IsPowerFeasible Pmax Pave mu ↔
      (∀ k t, ‖mu t k‖ ^ 2 ≤ Pmax k) ∧
        (∀ k, (T : ℝ)⁻¹ * ∑ t : Fin T, ‖mu t k‖ ^ 2 ≤ Pave k) :=
  Iff.rfl

/-- If `0 < T`, `Pave k ≤ Pmax k`, and every round satisfies the peak constraint
`‖mu t k‖ ^ 2 ≤ Pave k`, then `mu` is power-feasible. -/
theorem isPowerFeasible_of_forall_le {T K : ℕ} (hT : 0 < T) (Pmax Pave : Fin K → ℝ)
    (hBud : ∀ k, Pave k ≤ Pmax k) (mu : Fin T → Fin K → ℂ)
    (hPeak : ∀ k t, ‖mu t k‖ ^ 2 ≤ Pave k) :
    IsPowerFeasible Pmax Pave mu := by
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  refine ⟨fun k t ↦ (hPeak k t).trans (hBud k), fun k ↦ ?_⟩
  calc
    (T : ℝ)⁻¹ * ∑ t : Fin T, ‖mu t k‖ ^ 2
      ≤ (T : ℝ)⁻¹ * ∑ _t : Fin T, Pave k :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hPeak k t) (by positivity)
    _ = Pave k := by simp [hT_ne]

end OTAChannelModel

/-! ### 4. Exact Instantaneous MSE Identity -/

section InstantaneousMSE

@[fun_prop]
private lemma measurable_euclideanSpace_apply {𝕜 : Type*} {M : ℕ}
    [MeasurableSpace 𝕜] (m : Fin M) :
    Measurable (fun v : EuclideanSpace 𝕜 (Fin M) ↦ v m) :=
  (measurable_pi_apply m).comp (WithLp.measurable_ofLp 2 (Fin M → 𝕜))

private lemma integrable_star_mul {Ω 𝕜 : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [RCLike 𝕜] {f g : Ω → 𝕜} (hf : Integrable f μ) (hg : Integrable g μ)
    (hf2 : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ) (hg2 : Integrable (fun ω ↦ ‖g ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ star (f ω) * g ω) μ := by
  refine (hf2.add hg2).mono' (continuous_star.comp_aestronglyMeasurable hf.aestronglyMeasurable
    |>.mul hg.aestronglyMeasurable) (Filter.Eventually.of_forall fun ω ↦ ?_)
  have h2 : 2 * (‖f ω‖ * ‖g ω‖) ≤ ‖f ω‖ ^ 2 + ‖g ω‖ ^ 2 := by
    nlinarith [sq_nonneg (‖f ω‖ - ‖g ω‖)]
  have hNonneg : 0 ≤ ‖f ω‖ * ‖g ω‖ := by positivity
  simpa [norm_mul, norm_star] using (by linarith : ‖f ω‖ * ‖g ω‖ ≤ ‖f ω‖ ^ 2 + ‖g ω‖ ^ 2)

private lemma star_ofReal_complex (x : ℝ) : star (x : ℂ) = (x : ℂ) := by
  simp

private lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.ext_iff]
  simp [Complex.normSq_apply]
  ring

private lemma complex_norm_sq_eq_re_star_mul (z : ℂ) : ‖z‖ ^ 2 = (star z * z).re := by
  rw [star_mul_self_eq_norm_sq, Complex.ofReal_re]

private lemma inner_euclideanSpace_complex_eq_sum {M : ℕ}
    (x y : EuclideanSpace ℂ (Fin M)) :
    ⟪x, y⟫_ℂ = ∑ m : Fin M, star (x m) * y m := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, mul_comm]

private lemma norm_sq_euclideanSpace_complex_eq_sum {M : ℕ}
    (x : EuclideanSpace ℂ (Fin M)) :
    ‖x‖ ^ 2 = ∑ m : Fin M, ‖x m‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq]

private lemma combinedSignal_receivedSignal_sub {K M N : ℕ}
    (hHat : Fin K → EuclideanSpace ℂ (Fin M)) (b : EuclideanSpace ℂ (Fin M))
    (mu : Fin K → ℂ) (hErr : Fin K → EuclideanSpace ℂ (Fin M))
    (s : Fin K → EuclideanSpace ℝ (Fin N)) (Z : Fin M → Fin N → ℂ) (n : Fin N) :
    combinedSignal b (receivedSignal (fun k ↦ hHat k - hErr k) mu s Z) n -
        ∑ k : Fin K, (s k n : ℂ) =
      (∑ k : Fin K, (⟪b, hHat k⟫_ℂ * mu k - 1) * (s k n : ℂ)) -
        (∑ k : Fin K, ∑ m : Fin M, (star (b m) * mu k) * (hErr k m * (s k n : ℂ))) +
        (∑ m : Fin M, star (b m) * Z m n) := by
  rw [combinedSignal_def]
  simp_rw [receivedSignal_def, PiLp.sub_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have hSplit :
      (∑ m : Fin M, ∑ k : Fin K,
        star (b m) * ((hHat k m - hErr k m) * mu k * (s k n : ℂ))) =
        (∑ m : Fin M, ∑ k : Fin K, (star (b m) * hHat k m) * mu k * (s k n : ℂ)) -
          (∑ m : Fin M, ∑ k : Fin K, (star (b m) * mu k) * (hErr k m * (s k n : ℂ))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hSplit, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun m k ↦ (star (b m) * hHat k m) * mu k * (s k n : ℂ))]
  have hInner :
      (∑ k : Fin K, ∑ m : Fin M, (star (b m) * hHat k m) * mu k * (s k n : ℂ)) -
          ∑ k : Fin K, (s k n : ℂ) =
        ∑ k : Fin K, (⟪b, hHat k⟫_ℂ * mu k - 1) * (s k n : ℂ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← inner_euclideanSpace_complex_eq_sum]
    ring
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun m k ↦ (star (b m) * mu k) * (hErr k m * (s k n : ℂ)))]
  calc
    (∑ k : Fin K, ∑ m : Fin M, (star (b m) * hHat k m) * mu k * (s k n : ℂ)) -
        (∑ k : Fin K, ∑ m : Fin M, (star (b m) * mu k) * (hErr k m * (s k n : ℂ))) +
        (∑ m : Fin M, star (b m) * Z m n) - ∑ k : Fin K, (s k n : ℂ)
      = ((∑ k : Fin K, ∑ m : Fin M, (star (b m) * hHat k m) * mu k * (s k n : ℂ)) -
          ∑ k : Fin K, (s k n : ℂ)) -
          (∑ k : Fin K, ∑ m : Fin M, (star (b m) * mu k) * (hErr k m * (s k n : ℂ))) +
          (∑ m : Fin M, star (b m) * Z m n) := by ring
    _ = _ := by rw [hInner]

private lemma integrable_and_integral_ofReal_s_mul
    {Ω : Type*} [MeasureSpace Ω] {K N : ℕ}
    {s : Ω → Fin K → EuclideanSpace ℝ (Fin N)}
    (hs_int : ∀ k n, Integrable (fun ω ↦ s ω k n))
    (hs_sq : ∀ k n, Integrable (fun ω ↦ ‖s ω k n‖ ^ 2))
    (hs_cov : ∀ k j n, ∫ ω, s ω k n * s ω j n = if k = j then 1 else 0)
    (k j : Fin K) (n : Fin N) :
    Integrable (fun ω ↦ (s ω k n : ℂ) * (s ω j n : ℂ)) ∧
      ∫ ω, (s ω k n : ℂ) * (s ω j n : ℂ) = if k = j then (1 : ℂ) else 0 := by
  have hReal : Integrable (fun ω ↦ s ω k n * s ω j n) := by
    simpa using integrable_star_mul (hs_int k n) (hs_int j n) (hs_sq k n) (hs_sq j n)
  have hEq : (fun ω ↦ (s ω k n : ℂ) * (s ω j n : ℂ)) =
      (fun ω ↦ Complex.ofRealCLM (s ω k n * s ω j n)) := by
    ext ω
    simp
  rw [hEq]
  refine ⟨Complex.ofRealCLM.integrable_comp hReal, ?_⟩
  rw [Complex.ofRealCLM.integral_comp_comm hReal, hs_cov k j n]
  split_ifs <;> simp

private lemma cross_term12_spec
    {Ω : Type*} [MeasureSpace Ω] {K M N : ℕ}
    (a : Fin K → ℂ) (b : EuclideanSpace ℂ (Fin M)) (mu : Fin K → ℂ)
    (hErr : Ω → Fin K → EuclideanSpace ℂ (Fin M)) (s : Ω → Fin K → EuclideanSpace ℝ (Fin N))
    (hhErr_int : ∀ k m, Integrable (fun ω ↦ hErr ω k m))
    (hs_int : ∀ k n, Integrable (fun ω ↦ s ω k n))
    (hs_sq : ∀ k n, Integrable (fun ω ↦ ‖s ω k n‖ ^ 2))
    (hs_cov : ∀ k j n, ∫ ω, s ω k n * s ω j n = if k = j then 1 else 0)
    (hIndep : ProbabilityTheory.IndepFun hErr s)
    (hhErr_mean : ∀ k m, ∫ ω, hErr ω k m = 0)
    (n : Fin N) :
    Integrable (fun ω ↦
      star (∑ j : Fin K, a j * (s ω j n : ℂ)) *
        (∑ k : Fin K, ∑ m : Fin M, (star (b m) * mu k) * (hErr ω k m * (s ω k n : ℂ)))) ∧
      ∫ ω, star (∑ j : Fin K, a j * (s ω j n : ℂ)) *
        (∑ k : Fin K, ∑ m : Fin M, (star (b m) * mu k) * (hErr ω k m * (s ω k n : ℂ))) = 0 := by
  have hExpand : ∀ ω,
      star (∑ j : Fin K, a j * (s ω j n : ℂ)) *
        (∑ k : Fin K, ∑ m : Fin M, (star (b m) * mu k) * (hErr ω k m * (s ω k n : ℂ))) =
      ∑ j : Fin K, ∑ k : Fin K, ∑ m : Fin M,
        (star (a j) * (star (b m) * mu k)) *
          (hErr ω k m * ((s ω j n : ℂ) * (s ω k n : ℂ))) := by
    intro ω
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [star_mul, star_ofReal_complex]
    ring
  simp_rw [hExpand]
  have hTerm : ∀ j k : Fin K, ∀ m : Fin M,
      Integrable (fun ω ↦ hErr ω k m * ((s ω j n : ℂ) * (s ω k n : ℂ))) ∧
        ∫ ω, hErr ω k m * ((s ω j n : ℂ) * (s ω k n : ℂ)) = 0 := by
    intro j k m
    have hsProd := integrable_and_integral_ofReal_s_mul hs_int hs_sq hs_cov j k n
    have hφ : Measurable (fun f : Fin K → EuclideanSpace ℂ (Fin M) ↦ f k m) := by fun_prop
    have hψ : Measurable (fun x : Fin K → EuclideanSpace ℝ (Fin N) ↦
        (x j n : ℂ) * (x k n : ℂ)) := by fun_prop
    have hInd := hIndep.comp hφ hψ
    refine ⟨hInd.integrable_mul (hhErr_int k m) hsProd.1, ?_⟩
    have hIntEq := hInd.integral_fun_mul_eq_mul_integral (hhErr_int k m).aestronglyMeasurable
      hsProd.1.aestronglyMeasurable
    dsimp only [Function.comp_def] at hIntEq
    rw [hIntEq, hhErr_mean k m, zero_mul]
  refine ⟨integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
    integrable_finsetSum _ fun m _ ↦ (hTerm j k m).1.const_mul _, ?_⟩
  rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
    integrable_finsetSum _ fun m _ ↦ (hTerm j k m).1.const_mul _]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun m _ ↦
    (hTerm j k m).1.const_mul _]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [integral_finsetSum _ fun m _ ↦ (hTerm j k m).1.const_mul _]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [integral_const_mul, (hTerm j k m).2, mul_zero]

private lemma cross_term13_spec
    {Ω : Type*} [MeasureSpace Ω] {K M N : ℕ}
    (a : Fin K → ℂ) (b : EuclideanSpace ℂ (Fin M))
    (s : Ω → Fin K → EuclideanSpace ℝ (Fin N)) (Z : Ω → Fin M → Fin N → ℂ)
    (hs_int : ∀ k n, Integrable (fun ω ↦ s ω k n))
    (hZ_int : ∀ m n, Integrable (fun ω ↦ Z ω m n))
    (hIndep : ProbabilityTheory.IndepFun Z s)
    (hZ_mean : ∀ m n, ∫ ω, Z ω m n = 0)
    (n : Fin N) :
    Integrable (fun ω ↦
      star (∑ k : Fin K, a k * (s ω k n : ℂ)) * (∑ m : Fin M, star (b m) * Z ω m n)) ∧
      ∫ ω, star (∑ k : Fin K, a k * (s ω k n : ℂ)) *
        (∑ m : Fin M, star (b m) * Z ω m n) = 0 := by
  have hExpand : ∀ ω,
      star (∑ k : Fin K, a k * (s ω k n : ℂ)) * (∑ m : Fin M, star (b m) * Z ω m n) =
      ∑ k : Fin K, ∑ m : Fin M, (star (a k) * star (b m)) * (Z ω m n * (s ω k n : ℂ)) := by
    intro ω
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [star_mul, star_ofReal_complex]
    ring
  simp_rw [hExpand]
  have hTerm : ∀ k : Fin K, ∀ m : Fin M,
      Integrable (fun ω ↦ Z ω m n * (s ω k n : ℂ)) ∧
        ∫ ω, Z ω m n * (s ω k n : ℂ) = 0 := by
    intro k m
    have hsC : Integrable (fun ω ↦ (s ω k n : ℂ)) :=
      Complex.ofRealCLM.integrable_comp (hs_int k n)
    have hφ : Measurable (fun g : Fin M → Fin N → ℂ ↦ g m n) := by fun_prop
    have hψ : Measurable (fun x : Fin K → EuclideanSpace ℝ (Fin N) ↦ (x k n : ℂ)) := by fun_prop
    have hInd := hIndep.comp hφ hψ
    refine ⟨hInd.integrable_mul (hZ_int m n) hsC, ?_⟩
    have hIntEq := hInd.integral_fun_mul_eq_mul_integral (hZ_int m n).aestronglyMeasurable
      hsC.aestronglyMeasurable
    dsimp only [Function.comp_def] at hIntEq
    rw [hIntEq, hZ_mean m n, zero_mul]
  refine ⟨integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun m _ ↦
    (hTerm k m).1.const_mul _, ?_⟩
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun m _ ↦
    (hTerm k m).1.const_mul _]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [integral_finsetSum _ fun m _ ↦ (hTerm k m).1.const_mul _]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [integral_const_mul, (hTerm k m).2, mul_zero]

private lemma cross_term23_spec
    {Ω : Type*} [MeasureSpace Ω] {K M N : ℕ}
    (b : EuclideanSpace ℂ (Fin M)) (mu : Fin K → ℂ)
    (hErr : Ω → Fin K → EuclideanSpace ℂ (Fin M))
    (s : Ω → Fin K → EuclideanSpace ℝ (Fin N)) (Z : Ω → Fin M → Fin N → ℂ)
    (hhErr_int : ∀ k m, Integrable (fun ω ↦ hErr ω k m))
    (hs_int : ∀ k n, Integrable (fun ω ↦ s ω k n))
    (hZ_int : ∀ m n, Integrable (fun ω ↦ Z ω m n))
    (hIndep1 : ProbabilityTheory.IndepFun (fun ω ↦ (hErr ω, Z ω)) s)
    (hIndep2 : ProbabilityTheory.IndepFun hErr Z)
    (hs_mean : ∀ k n, ∫ ω, s ω k n = 0)
    (n : Fin N) :
    Integrable (fun ω ↦
      star (∑ k : Fin K, ∑ m : Fin M, (star (b m) * mu k) * (hErr ω k m * (s ω k n : ℂ))) *
        (∑ m' : Fin M, star (b m') * Z ω m' n)) ∧
      ∫ ω, star (∑ k : Fin K, ∑ m : Fin M, (star (b m) * mu k) * (hErr ω k m * (s ω k n : ℂ))) *
        (∑ m' : Fin M, star (b m') * Z ω m' n) = 0 := by
  have hExpand : ∀ ω,
      star (∑ k : Fin K, ∑ m : Fin M, (star (b m) * mu k) * (hErr ω k m * (s ω k n : ℂ))) *
        (∑ m' : Fin M, star (b m') * Z ω m' n) =
      ∑ k : Fin K, ∑ m : Fin M, ∑ m' : Fin M,
        ((b m * star (mu k)) * star (b m')) *
          ((star (hErr ω k m) * Z ω m' n) * (s ω k n : ℂ)) := by
    intro ω
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    simp only [star_mul, star_star, star_ofReal_complex]
    ring
  simp_rw [hExpand]
  have hTerm : ∀ k : Fin K, ∀ m m' : Fin M,
      Integrable (fun ω ↦ (star (hErr ω k m) * Z ω m' n) * (s ω k n : ℂ)) ∧
        ∫ ω, (star (hErr ω k m) * Z ω m' n) * (s ω k n : ℂ) = 0 := by
    intro k m m'
    have hHZ : Integrable (fun ω ↦ star (hErr ω k m) * Z ω m' n) := by
      have hφ2 : Measurable (fun f : Fin K → EuclideanSpace ℂ (Fin M) ↦ star (f k m)) := by
        fun_prop
      have hψ2 : Measurable (fun g : Fin M → Fin N → ℂ ↦ g m' n) := by fun_prop
      have hInd2 := hIndep2.comp hφ2 hψ2
      exact hInd2.integrable_mul
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp (hhErr_int k m)) (hZ_int m' n)
    have hsC : Integrable (fun ω ↦ (s ω k n : ℂ)) :=
      Complex.ofRealCLM.integrable_comp (hs_int k n)
    have hφ1 : Measurable
        (fun p : (Fin K → EuclideanSpace ℂ (Fin M)) × (Fin M → Fin N → ℂ) ↦
          star (p.1 k m) * p.2 m' n) := by fun_prop
    have hψ1 : Measurable (fun x : Fin K → EuclideanSpace ℝ (Fin N) ↦ (x k n : ℂ)) := by fun_prop
    have hInd := hIndep1.comp hφ1 hψ1
    refine ⟨hInd.integrable_mul hHZ hsC, ?_⟩
    have hIntEq := hInd.integral_fun_mul_eq_mul_integral
      hHZ.aestronglyMeasurable hsC.aestronglyMeasurable
    dsimp only [Function.comp_def] at hIntEq
    have hsZero : ∫ ω, (s ω k n : ℂ) = 0 := by
      change ∫ ω, Complex.ofRealCLM (s ω k n) = 0
      rw [Complex.ofRealCLM.integral_comp_comm (hs_int k n), hs_mean k n, map_zero]
    rw [hIntEq, hsZero, mul_zero]
  refine ⟨integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun m _ ↦
    integrable_finsetSum _ fun m' _ ↦ (hTerm k m m').1.const_mul _, ?_⟩
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun m _ ↦
    integrable_finsetSum _ fun m' _ ↦ (hTerm k m m').1.const_mul _]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun m' _ ↦
    (hTerm k m m').1.const_mul _]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [integral_finsetSum _ fun m' _ ↦ (hTerm k m m').1.const_mul _]
  refine Finset.sum_eq_zero fun m' _ ↦ ?_
  rw [integral_const_mul, (hTerm k m m').2, mul_zero]

private lemma diag_term11_spec
    {Ω : Type*} [MeasureSpace Ω] {K N : ℕ}
    (a : Fin K → ℂ) (s : Ω → Fin K → EuclideanSpace ℝ (Fin N))
    (hs_int : ∀ k n, Integrable (fun ω ↦ s ω k n))
    (hs_sq : ∀ k n, Integrable (fun ω ↦ ‖s ω k n‖ ^ 2))
    (hs_cov : ∀ k j n, ∫ ω, s ω k n * s ω j n = if k = j then 1 else 0)
    (n : Fin N) :
    Integrable (fun ω ↦
      star (∑ k : Fin K, a k * (s ω k n : ℂ)) * (∑ j : Fin K, a j * (s ω j n : ℂ))) ∧
      (∫ ω, star (∑ k : Fin K, a k * (s ω k n : ℂ)) *
        (∑ j : Fin K, a j * (s ω j n : ℂ))).re = ∑ k : Fin K, ‖a k‖ ^ 2 := by
  have hExpand : ∀ ω,
      star (∑ k : Fin K, a k * (s ω k n : ℂ)) * (∑ j : Fin K, a j * (s ω j n : ℂ)) =
      ∑ k : Fin K, ∑ j : Fin K, (star (a k) * a j) * ((s ω k n : ℂ) * (s ω j n : ℂ)) := by
    intro ω
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [star_mul, star_ofReal_complex]
    ring
  simp_rw [hExpand]
  have hTerm : ∀ k j : Fin K, Integrable (fun ω ↦ (s ω k n : ℂ) * (s ω j n : ℂ)) :=
    fun k j ↦ (integrable_and_integral_ofReal_s_mul hs_int hs_sq hs_cov k j n).1
  refine ⟨integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j _ ↦
    (hTerm k j).const_mul _, ?_⟩
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j _ ↦
    (hTerm k j).const_mul _]
  have hInt :
      (∑ k : Fin K, ∫ ω, ∑ j : Fin K, (star (a k) * a j) * ((s ω k n : ℂ) * (s ω j n : ℂ))) =
        ∑ k : Fin K, star (a k) * a k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hTerm k j).const_mul _]
    simp_rw [integral_const_mul,
      (integrable_and_integral_ofReal_s_mul hs_int hs_sq hs_cov k _ n).2, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, reduceIte]
  rw [hInt, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ (complex_norm_sq_eq_re_star_mul (a k)).symm

private lemma diag_term22_spec
    {Ω : Type*} [MeasureSpace Ω] {K M N : ℕ}
    (b : EuclideanSpace ℂ (Fin M)) (mu : Fin K → ℂ) (sigmaH2 : ℝ)
    (hErr : Ω → Fin K → EuclideanSpace ℂ (Fin M)) (s : Ω → Fin K → EuclideanSpace ℝ (Fin N))
    (hhErr_int : ∀ k m, Integrable (fun ω ↦ hErr ω k m))
    (hs_int : ∀ k n, Integrable (fun ω ↦ s ω k n))
    (hhErr_sq : ∀ k m, Integrable (fun ω ↦ ‖hErr ω k m‖ ^ 2))
    (hs_sq : ∀ k n, Integrable (fun ω ↦ ‖s ω k n‖ ^ 2))
    (hIndep : ProbabilityTheory.IndepFun hErr s)
    (hhErr_cov : ∀ k j m m',
      ∫ ω, star (hErr ω k m) * hErr ω j m' = if k = j ∧ m = m' then (sigmaH2 : ℂ) else 0)
    (hs_cov : ∀ k j n, ∫ ω, s ω k n * s ω j n = if k = j then 1 else 0)
    (n : Fin N) :
    Integrable (fun ω ↦
      star (∑ k : Fin K, ∑ m : Fin M, (star (b m) * mu k) * (hErr ω k m * (s ω k n : ℂ))) *
        (∑ j : Fin K, ∑ m' : Fin M, (star (b m') * mu j) * (hErr ω j m' * (s ω j n : ℂ)))) ∧
      (∫ ω,
        star (∑ k : Fin K, ∑ m : Fin M, (star (b m) * mu k) * (hErr ω k m * (s ω k n : ℂ))) *
          (∑ j : Fin K, ∑ m' : Fin M, (star (b m') * mu j) * (hErr ω j m' * (s ω j n : ℂ)))).re =
        ∑ k : Fin K, ‖mu k‖ ^ 2 * sigmaH2 * ‖b‖ ^ 2 := by
  have hExpand : ∀ ω,
      star (∑ k : Fin K, ∑ m : Fin M, (star (b m) * mu k) * (hErr ω k m * (s ω k n : ℂ))) *
        (∑ j : Fin K, ∑ m' : Fin M, (star (b m') * mu j) * (hErr ω j m' * (s ω j n : ℂ))) =
      ∑ k : Fin K, ∑ m : Fin M, ∑ j : Fin K, ∑ m' : Fin M,
        ((b m * star (mu k)) * (star (b m') * mu j)) *
          ((star (hErr ω k m) * hErr ω j m') * ((s ω k n : ℂ) * (s ω j n : ℂ))) := by
    intro ω
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    simp only [star_mul, star_star, star_ofReal_complex]
    ring
  simp_rw [hExpand]
  have hTerm : ∀ k j : Fin K, ∀ m m' : Fin M,
      Integrable (fun ω ↦ (star (hErr ω k m) * hErr ω j m') * ((s ω k n : ℂ) * (s ω j n : ℂ))) ∧
        ∫ ω, (star (hErr ω k m) * hErr ω j m') * ((s ω k n : ℂ) * (s ω j n : ℂ)) =
          if k = j ∧ m = m' then (sigmaH2 : ℂ) else 0 := by
    intro k j m m'
    have hH : Integrable (fun ω ↦ star (hErr ω k m) * hErr ω j m') :=
      integrable_star_mul (hhErr_int k m) (hhErr_int j m') (hhErr_sq k m) (hhErr_sq j m')
    have hsP := integrable_and_integral_ofReal_s_mul hs_int hs_sq hs_cov k j n
    have hφ : Measurable (fun f : Fin K → EuclideanSpace ℂ (Fin M) ↦ star (f k m) * f j m') := by
      fun_prop
    have hψ : Measurable (fun x : Fin K → EuclideanSpace ℝ (Fin N) ↦
        (x k n : ℂ) * (x j n : ℂ)) := by fun_prop
    have hInd := hIndep.comp hφ hψ
    refine ⟨hInd.integrable_mul hH hsP.1, ?_⟩
    have hIntEq := hInd.integral_fun_mul_eq_mul_integral
      hH.aestronglyMeasurable hsP.1.aestronglyMeasurable
    dsimp only [Function.comp_def] at hIntEq
    rw [hIntEq, hhErr_cov k j m m', hsP.2]
    split_ifs <;> simp_all
  refine ⟨integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun m _ ↦
    integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun m' _ ↦
      (hTerm k j m m').1.const_mul _, ?_⟩
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun m _ ↦
    integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun m' _ ↦
      (hTerm k j m m').1.const_mul _]
  have hInt :
      (∑ k : Fin K, ∫ ω, ∑ m : Fin M, ∑ j : Fin K, ∑ m' : Fin M,
        ((b m * star (mu k)) * (star (b m') * mu j)) *
          ((star (hErr ω k m) * hErr ω j m') * ((s ω k n : ℂ) * (s ω j n : ℂ)))) =
        ∑ k : Fin K, ∑ m : Fin M, (star (mu k) * mu k) * (star (b m) * b m) * (sigmaH2 : ℂ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun m' _ ↦ (hTerm k j m m').1.const_mul _]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun m' _ ↦
      (hTerm k j m m').1.const_mul _]
    have hStep : ∀ j : Fin K,
        (∫ ω, ∑ m' : Fin M, ((b m * star (mu k)) * (star (b m') * mu j)) *
          ((star (hErr ω k m) * hErr ω j m') * ((s ω k n : ℂ) * (s ω j n : ℂ)))) =
          if k = j then (star (mu k) * mu k) * (star (b m) * b m) * (sigmaH2 : ℂ) else 0 := by
      intro j
      rw [integral_finsetSum _ fun m' _ ↦ (hTerm k j m m').1.const_mul _]
      simp_rw [integral_const_mul, (hTerm k j m _).2]
      by_cases hkj : k = j
      · subst hkj
        simp only [true_and, mul_ite, mul_zero]
        rw [Finset.sum_ite_eq Finset.univ m]
        simp only [Finset.mem_univ, reduceIte]
        ring
      · simp [hkj]
    simp_rw [hStep]
    rw [Finset.sum_ite_eq Finset.univ k]
    simp
  rw [hInt, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.re_sum, norm_sq_euclideanSpace_complex_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [star_mul_self_eq_norm_sq, star_mul_self_eq_norm_sq,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

private lemma diag_term33_spec
    {Ω : Type*} [MeasureSpace Ω] {M N : ℕ}
    (b : EuclideanSpace ℂ (Fin M)) (sigma02 : ℝ) (Z : Ω → Fin M → Fin N → ℂ)
    (hZ_int : ∀ m n, Integrable (fun ω ↦ Z ω m n))
    (hZ_sq : ∀ m n, Integrable (fun ω ↦ ‖Z ω m n‖ ^ 2))
    (hZ_cov : ∀ m m' n, ∫ ω, star (Z ω m n) * Z ω m' n = if m = m' then (sigma02 : ℂ) else 0)
    (n : Fin N) :
    Integrable (fun ω ↦
      star (∑ m : Fin M, star (b m) * Z ω m n) * (∑ m' : Fin M, star (b m') * Z ω m' n)) ∧
      (∫ ω, star (∑ m : Fin M, star (b m) * Z ω m n) *
        (∑ m' : Fin M, star (b m') * Z ω m' n)).re = ‖b‖ ^ 2 * sigma02 := by
  have hExpand : ∀ ω,
      star (∑ m : Fin M, star (b m) * Z ω m n) * (∑ m' : Fin M, star (b m') * Z ω m' n) =
      ∑ m : Fin M, ∑ m' : Fin M, (b m * star (b m')) * (star (Z ω m n) * Z ω m' n) := by
    intro ω
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    simp only [star_mul, star_star]
    ring
  simp_rw [hExpand]
  have hTerm : ∀ m m' : Fin M, Integrable (fun ω ↦ star (Z ω m n) * Z ω m' n) :=
    fun m m' ↦ integrable_star_mul (hZ_int m n) (hZ_int m' n) (hZ_sq m n) (hZ_sq m' n)
  refine ⟨integrable_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun m' _ ↦
    (hTerm m m').const_mul _, ?_⟩
  rw [integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun m' _ ↦
    (hTerm m m').const_mul _]
  have hInt :
      (∑ m : Fin M, ∫ ω, ∑ m' : Fin M, (b m * star (b m')) * (star (Z ω m n) * Z ω m' n)) =
        ∑ m : Fin M, (star (b m) * b m) * (sigma02 : ℂ) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_finsetSum _ fun m' _ ↦ (hTerm m m').const_mul _]
    simp_rw [integral_const_mul, hZ_cov m _ n, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ m]
    simp only [Finset.mem_univ, reduceIte]
    ring
  rw [hInt, Complex.re_sum, norm_sq_euclideanSpace_complex_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [star_mul_self_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma conj_prod_spec
    {Ω : Type*} [MeasureSpace Ω] (f g : Ω → ℂ)
    (h : Integrable (fun ω ↦ star (f ω) * g ω) ∧ ∫ ω, star (f ω) * g ω = 0) :
    Integrable (fun ω ↦ star (g ω) * f ω) ∧ ∫ ω, star (g ω) * f ω = 0 := by
  have hEq : (fun ω ↦ star (g ω) * f ω) =
      (fun ω ↦ (Complex.conjCLE : ℂ →L[ℝ] ℂ) (star (f ω) * g ω)) := by
    ext ω
    simp [mul_comm]
  rw [hEq]
  refine ⟨(Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp h.1, ?_⟩
  rw [(Complex.conjCLE : ℂ →L[ℝ] ℂ).integral_comp_comm h.1, h.2, map_zero]

private lemma integrable_and_integral_round_err
    {Ω : Type*} [MeasureSpace Ω] {K M N : ℕ}
    (hHat : Fin K → EuclideanSpace ℂ (Fin M)) (b : EuclideanSpace ℂ (Fin M))
    (mu : Fin K → ℂ) (sigmaH2 sigma02 : ℝ)
    (hErr : Ω → Fin K → EuclideanSpace ℂ (Fin M))
    (s : Ω → Fin K → EuclideanSpace ℝ (Fin N)) (Z : Ω → Fin M → Fin N → ℂ)
    (hs_int : ∀ k n, Integrable (fun ω ↦ s ω k n))
    (hhErr_int : ∀ k m, Integrable (fun ω ↦ hErr ω k m))
    (hZ_int : ∀ m n, Integrable (fun ω ↦ Z ω m n))
    (hs_sq : ∀ k n, Integrable (fun ω ↦ ‖s ω k n‖ ^ 2))
    (hhErr_sq : ∀ k m, Integrable (fun ω ↦ ‖hErr ω k m‖ ^ 2))
    (hZ_sq : ∀ m n, Integrable (fun ω ↦ ‖Z ω m n‖ ^ 2))
    (hIndep1 : ProbabilityTheory.IndepFun (fun ω ↦ (hErr ω, Z ω)) s)
    (hIndep2 : ProbabilityTheory.IndepFun hErr Z)
    (hs_mean : ∀ k n, ∫ ω, s ω k n = 0)
    (hhErr_mean : ∀ k m, ∫ ω, hErr ω k m = 0)
    (hZ_mean : ∀ m n, ∫ ω, Z ω m n = 0)
    (hs_cov : ∀ k j n, ∫ ω, s ω k n * s ω j n = if k = j then 1 else 0)
    (hhErr_cov : ∀ k j m m',
      ∫ ω, star (hErr ω k m) * hErr ω j m' = if k = j ∧ m = m' then (sigmaH2 : ℂ) else 0)
    (hZ_cov : ∀ m m' n,
      ∫ ω, star (Z ω m n) * Z ω m' n = if m = m' then (sigma02 : ℂ) else 0)
    (n : Fin N) :
    Integrable (fun ω ↦
      ‖combinedSignal b (receivedSignal (fun k ↦ hHat k - hErr ω k) mu (s ω) (Z ω)) n -
        ∑ k : Fin K, (s ω k n : ℂ)‖ ^ 2) ∧
      ∫ ω,
        ‖combinedSignal b (receivedSignal (fun k ↦ hHat k - hErr ω k) mu (s ω) (Z ω)) n -
          ∑ k : Fin K, (s ω k n : ℂ)‖ ^ 2 =
        roundMSE b hHat mu sigmaH2 sigma02 := by
  let a : Fin K → ℂ := fun k ↦ ⟪b, hHat k⟫_ℂ * mu k - 1
  let T₁ : Ω → ℂ := fun ω ↦ ∑ k : Fin K, a k * (s ω k n : ℂ)
  let T₂ : Ω → ℂ := fun ω ↦
    ∑ k : Fin K, ∑ m : Fin M, (star (b m) * mu k) * (hErr ω k m * (s ω k n : ℂ))
  let T₃ : Ω → ℂ := fun ω ↦ ∑ m : Fin M, star (b m) * Z ω m n
  have hErrInd : hErr ⟂ᵢ[volume] s := hIndep1.comp measurable_fst measurable_id
  have hZInd : Z ⟂ᵢ[volume] s := hIndep1.comp measurable_snd measurable_id
  have h11 := diag_term11_spec a s hs_int hs_sq hs_cov n
  have h22 := diag_term22_spec b mu sigmaH2 hErr s hhErr_int hs_int hhErr_sq hs_sq hErrInd
    hhErr_cov hs_cov n
  have h33 := diag_term33_spec b sigma02 Z hZ_int hZ_sq hZ_cov n
  have h12 := cross_term12_spec a b mu hErr s hhErr_int hs_int hs_sq hs_cov hErrInd hhErr_mean n
  have h13 := cross_term13_spec a b s Z hs_int hZ_int hZInd hZ_mean n
  have h23 := cross_term23_spec b mu hErr s Z hhErr_int hs_int hZ_int hIndep1 hIndep2 hs_mean n
  have h21 := conj_prod_spec T₁ T₂ h12
  have h31 := conj_prod_spec T₁ T₃ h13
  have h32 := conj_prod_spec T₂ T₃ h23
  let A : Ω → ℂ := fun ω ↦ star (T₁ ω) * T₁ ω - star (T₁ ω) * T₂ ω + star (T₁ ω) * T₃ ω
  let B : Ω → ℂ := fun ω ↦ star (T₂ ω) * T₁ ω - star (T₂ ω) * T₂ ω + star (T₂ ω) * T₃ ω
  let C : Ω → ℂ := fun ω ↦ star (T₃ ω) * T₁ ω - star (T₃ ω) * T₂ ω + star (T₃ ω) * T₃ ω
  let Q : Ω → ℂ := fun ω ↦ A ω - B ω + C ω
  have hA : Integrable A := (h11.1.sub h12.1).add h13.1
  have hB : Integrable B := (h21.1.sub h22.1).add h23.1
  have hC : Integrable C := (h31.1.sub h32.1).add h33.1
  have hAB : Integrable (fun ω ↦ A ω - B ω) := hA.sub hB
  have hQInt : Integrable Q := hAB.add hC
  have hNormEq : (fun ω ↦
      ‖combinedSignal b (receivedSignal (fun k ↦ hHat k - hErr ω k) mu (s ω) (Z ω)) n -
        ∑ k : Fin K, (s ω k n : ℂ)‖ ^ 2) = (fun ω ↦ Complex.reCLM (Q ω)) := by
    ext ω
    rw [combinedSignal_receivedSignal_sub, complex_norm_sq_eq_re_star_mul]
    have hMul : star (T₁ ω - T₂ ω + T₃ ω) * (T₁ ω - T₂ ω + T₃ ω) = Q ω := by
      simp only [star_add, star_sub, Q, A, B, C]
      ring
    change (star (T₁ ω - T₂ ω + T₃ ω) * (T₁ ω - T₂ ω + T₃ ω)).re = (Q ω).re
    rw [hMul]
  rw [hNormEq]
  refine ⟨Complex.reCLM.integrable_comp hQInt, ?_⟩
  rw [Complex.reCLM.integral_comp_comm hQInt]
  have hQVal : ∫ ω, Q ω =
      (∫ ω, star (T₁ ω) * T₁ ω) + (∫ ω, star (T₂ ω) * T₂ ω) + (∫ ω, star (T₃ ω) * T₃ ω) := by
    have hIntA : ∫ ω, A ω = ∫ ω, star (T₁ ω) * T₁ ω := by
      have hSub : Integrable (fun ω ↦ star (T₁ ω) * T₁ ω - star (T₁ ω) * T₂ ω) := h11.1.sub h12.1
      change ∫ ω, (star (T₁ ω) * T₁ ω - star (T₁ ω) * T₂ ω) + star (T₁ ω) * T₃ ω = _
      rw [integral_add hSub h13.1, integral_sub h11.1 h12.1, h12.2, h13.2, sub_zero, add_zero]
    have hIntB : ∫ ω, B ω = -(∫ ω, star (T₂ ω) * T₂ ω) := by
      have hSub : Integrable (fun ω ↦ star (T₂ ω) * T₁ ω - star (T₂ ω) * T₂ ω) := h21.1.sub h22.1
      change ∫ ω, (star (T₂ ω) * T₁ ω - star (T₂ ω) * T₂ ω) + star (T₂ ω) * T₃ ω = _
      rw [integral_add hSub h23.1, integral_sub h21.1 h22.1, h21.2, h23.2, zero_sub, add_zero]
    have hIntC : ∫ ω, C ω = ∫ ω, star (T₃ ω) * T₃ ω := by
      have hSub : Integrable (fun ω ↦ star (T₃ ω) * T₁ ω - star (T₃ ω) * T₂ ω) := h31.1.sub h32.1
      change ∫ ω, (star (T₃ ω) * T₁ ω - star (T₃ ω) * T₂ ω) + star (T₃ ω) * T₃ ω = _
      rw [integral_add hSub h33.1, integral_sub h31.1 h32.1, h31.2, h32.2, sub_zero, zero_add]
    change ∫ ω, (A ω - B ω) + C ω = _
    rw [integral_add hAB hC, integral_sub hA hB, hIntA, hIntB, hIntC]
    ring
  rw [hQVal]
  simp only [Complex.reCLM_apply, Complex.add_re]
  rw [h11.2, h22.2, h33.2, roundMSE_def]

/-- Exact probability-space identity equating the expected squared error across `N` coordinates
in one OTA-FL communication round to `instMSEFormula N b hHat mu sigmaH2 sigma02`. -/
theorem instMSEFormula_eq_exact
    {Ω : Type*} [MeasureSpace Ω]
    {K M N : ℕ}
    (hHat : Fin K → EuclideanSpace ℂ (Fin M))
    (b : EuclideanSpace ℂ (Fin M))
    (mu : Fin K → ℂ)
    (sigmaH2 sigma02 : ℝ)
    (hErr : Ω → Fin K → EuclideanSpace ℂ (Fin M))
    (s : Ω → Fin K → EuclideanSpace ℝ (Fin N))
    (Z : Ω → Fin M → Fin N → ℂ)
    (hs_int : ∀ k n, Integrable (fun ω ↦ s ω k n))
    (hhErr_int : ∀ k m, Integrable (fun ω ↦ hErr ω k m))
    (hZ_int : ∀ m n, Integrable (fun ω ↦ Z ω m n))
    (hs_sq : ∀ k n, Integrable (fun ω ↦ ‖s ω k n‖ ^ 2))
    (hhErr_sq : ∀ k m, Integrable (fun ω ↦ ‖hErr ω k m‖ ^ 2))
    (hZ_sq : ∀ m n, Integrable (fun ω ↦ ‖Z ω m n‖ ^ 2))
    (hIndep1 : ProbabilityTheory.IndepFun (fun ω ↦ (hErr ω, Z ω)) s)
    (hIndep2 : ProbabilityTheory.IndepFun hErr Z)
    (hs_mean : ∀ k n, ∫ ω, s ω k n = 0)
    (hhErr_mean : ∀ k m, ∫ ω, hErr ω k m = 0)
    (hZ_mean : ∀ m n, ∫ ω, Z ω m n = 0)
    (hs_cov : ∀ k j n, ∫ ω, s ω k n * s ω j n = if k = j then 1 else 0)
    (hhErr_cov : ∀ k j m m',
      ∫ ω, star (hErr ω k m) * hErr ω j m' = if k = j ∧ m = m' then (sigmaH2 : ℂ) else 0)
    (hZ_cov : ∀ m m' n,
      ∫ ω, star (Z ω m n) * Z ω m' n = if m = m' then (sigma02 : ℂ) else 0) :
    ∫ ω, ∑ n : Fin N,
      ‖combinedSignal b (receivedSignal (fun k ↦ hHat k - hErr ω k) mu (s ω) (Z ω)) n -
        ∑ k : Fin K, (s ω k n : ℂ)‖ ^ 2 =
      instMSEFormula N b hHat mu sigmaH2 sigma02 := by
  have hRound := integrable_and_integral_round_err hHat b mu sigmaH2 sigma02 hErr s Z
    hs_int hhErr_int hZ_int hs_sq hhErr_sq hZ_sq hIndep1 hIndep2
    hs_mean hhErr_mean hZ_mean hs_cov hhErr_cov hZ_cov
  rw [integral_finsetSum Finset.univ fun n _ ↦ (hRound n).1]
  simp_rw [fun n ↦ (hRound n).2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, instMSEFormula_def]

end InstantaneousMSE

/-! ### 5. Concrete Non-Vacuity Witness -/

section NonVacuityWitness

private def walsh4Int (k : Fin 2) (w : Fin 4) : ℤ :=
  if k = 0 then (if w.val < 2 then 1 else -1)
  else (if w.val % 2 = 0 then 1 else -1)

private def walsh8Int (idx : Fin 4) (u : Fin 8) : ℤ :=
  if idx.val = 0 then (if u.val % 2 = 0 then 1 else -1)
  else if idx.val = 1 then (if (u.val / 2) % 2 = 0 then 1 else -1)
  else if idx.val = 2 then (if (u.val / 4) % 2 = 0 then 1 else -1)
  else (if (u.val % 2 == 0) == ((u.val / 2) % 2 == 0) then 1 else -1)

private lemma walsh4Int_sum (k : Fin 2) : ∑ w : Fin 4, walsh4Int k w = 0 := by
  fin_cases k <;> simp [walsh4Int, Fin.sum_univ_four]

private lemma walsh4Int_mul_sum (k j : Fin 2) :
    ∑ w : Fin 4, walsh4Int k w * walsh4Int j w = if k = j then 4 else 0 := by
  fin_cases k <;> fin_cases j <;> simp [walsh4Int, Fin.sum_univ_four]

private lemma walsh8Int_sum (idx : Fin 4) : ∑ u : Fin 8, walsh8Int idx u = 0 := by
  fin_cases idx <;> simp [walsh8Int, Fin.sum_univ_eight]

private lemma walsh8Int_mul_sum (idx₁ idx₂ : Fin 4) :
    ∑ u : Fin 8, walsh8Int idx₁ u * walsh8Int idx₂ u = if idx₁ = idx₂ then 8 else 0 := by
  fin_cases idx₁ <;> fin_cases idx₂ <;> simp [walsh8Int, Fin.sum_univ_eight]

private noncomputable def witnessHErr0 (u : Fin 8) (k : Fin 2) :
    EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 (fun m : Fin 2 ↦
    (((1 / 2 : ℝ) * (walsh8Int ⟨2 * k.val + m.val, by omega⟩ u : ℝ) : ℝ) : ℂ))

private noncomputable def witnessZ0 (v : Fin 4) (m : Fin 2) (_n : Fin 2) : ℂ :=
  (((1 / 3 : ℝ) * (walsh4Int m v : ℝ) : ℝ) : ℂ)

private noncomputable def witnessS0 (w : Fin 4) (k : Fin 2) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun _n : Fin 2 ↦ (walsh4Int k w : ℝ))

private noncomputable def uniformFin (n : ℕ) : Measure (Fin n) :=
  Measure.uniformOfFinset Finset.univ

private lemma isProbabilityMeasure_uniformFin (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (uniformFin n) := by
  rw [uniformFin]
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr (NeZero.ne n)) (ENNReal.natCast_ne_top n)

private structure WitnessOmega where
  toProd : (Fin 8 × Fin 4) × Fin 4

private instance : Fintype WitnessOmega :=
  Fintype.ofEquiv ((Fin 8 × Fin 4) × Fin 4)
    { toFun := WitnessOmega.mk
      invFun := WitnessOmega.toProd
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private instance : MeasurableSpace WitnessOmega := ⊤

private instance : MeasurableSingletonClass WitnessOmega := ⟨fun _ ↦ trivial⟩

private noncomputable def witnessBaseMeasure : Measure ((Fin 8 × Fin 4) × Fin 4) :=
  ((uniformFin 8).prod (uniformFin 4)).prod (uniformFin 4)

private lemma isProbabilityMeasure_witnessBase : IsProbabilityMeasure witnessBaseMeasure := by
  have h8 : IsProbabilityMeasure (uniformFin 8) := isProbabilityMeasure_uniformFin 8
  have h4 : IsProbabilityMeasure (uniformFin 4) := isProbabilityMeasure_uniformFin 4
  rw [witnessBaseMeasure]
  infer_instance

private noncomputable instance : MeasureSpace WitnessOmega where
  volume := witnessBaseMeasure.map WitnessOmega.mk

private instance : IsProbabilityMeasure (volume : Measure WitnessOmega) := by
  change IsProbabilityMeasure (witnessBaseMeasure.map WitnessOmega.mk)
  have hBase : IsProbabilityMeasure witnessBaseMeasure := isProbabilityMeasure_witnessBase
  exact ⟨by
    rw [Measure.map_apply (measurable_of_finite _) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩

private lemma integral_witnessOmega {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (f : WitnessOmega → E) :
    ∫ ω : WitnessOmega, f ω = ∫ z : (Fin 8 × Fin 4) × Fin 4, f ⟨z⟩ ∂witnessBaseMeasure := by
  change ∫ ω : WitnessOmega, f ω ∂(witnessBaseMeasure.map WitnessOmega.mk) = _
  exact integral_map (measurable_of_finite _).aemeasurable
    (measurable_of_finite f).aestronglyMeasurable

private lemma integral_uniformFin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (n : ℕ) [NeZero n] (f : Fin n → E) :
    ∫ u : Fin n, f u ∂uniformFin n = ∑ u : Fin n, ((n : ℝ)⁻¹) • f u := by
  have hn : IsProbabilityMeasure (uniformFin n) := isProbabilityMeasure_uniformFin n
  have hFin : IsFiniteMeasure (uniformFin n) := inferInstance
  rw [integral_fintype .of_finite]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp [uniformFin, Measure.real_def, Measure.uniformOfFinset_apply_singleton]

private lemma integral_prod_fst_of_finite {α β E : Type*} [Finite α] [Finite β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : α → E) :
    ∫ z : α × β, f z.1 ∂(μ.prod ν) = ∫ x : α, f x ∂μ := by
  rw [integral_prod _ .of_finite]
  simp only [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]

private lemma integral_prod_snd_of_finite {α β E : Type*} [Finite α] [Finite β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : β → E) :
    ∫ z : α × β, f z.2 ∂(μ.prod ν) = ∫ y : β, f y ∂ν := by
  rw [integral_prod_symm _ .of_finite]
  simp only [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]

private lemma integral_witness_fst_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (f : Fin 8 → E) :
    ∫ ω : WitnessOmega, f ω.toProd.1.1 = ∑ u : Fin 8, (1 / 8 : ℝ) • f u := by
  have h8 : IsProbabilityMeasure (uniformFin 8) := isProbabilityMeasure_uniformFin 8
  have h4 : IsProbabilityMeasure (uniformFin 4) := isProbabilityMeasure_uniformFin 4
  rw [integral_witnessOmega]
  change ∫ z : (Fin 8 × Fin 4) × Fin 4, f z.1.1
    ∂(((uniformFin 8).prod (uniformFin 4)).prod (uniformFin 4)) = _
  rw [integral_prod_fst_of_finite _ _ (fun p : Fin 8 × Fin 4 ↦ f p.1),
    integral_prod_fst_of_finite, integral_uniformFin]
  norm_num

private lemma integral_witness_fst_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (f : Fin 4 → E) :
    ∫ ω : WitnessOmega, f ω.toProd.1.2 = ∑ v : Fin 4, (1 / 4 : ℝ) • f v := by
  have h8 : IsProbabilityMeasure (uniformFin 8) := isProbabilityMeasure_uniformFin 8
  have h4 : IsProbabilityMeasure (uniformFin 4) := isProbabilityMeasure_uniformFin 4
  rw [integral_witnessOmega]
  change ∫ z : (Fin 8 × Fin 4) × Fin 4, f z.1.2
    ∂(((uniformFin 8).prod (uniformFin 4)).prod (uniformFin 4)) = _
  rw [integral_prod_fst_of_finite _ _ (fun p : Fin 8 × Fin 4 ↦ f p.2),
    integral_prod_snd_of_finite, integral_uniformFin]
  norm_num

private lemma integral_witness_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (f : Fin 4 → E) :
    ∫ ω : WitnessOmega, f ω.toProd.2 = ∑ w : Fin 4, (1 / 4 : ℝ) • f w := by
  have h8 : IsProbabilityMeasure (uniformFin 8) := isProbabilityMeasure_uniformFin 8
  have h4 : IsProbabilityMeasure (uniformFin 4) := isProbabilityMeasure_uniformFin 4
  rw [integral_witnessOmega]
  change ∫ z : (Fin 8 × Fin 4) × Fin 4, f z.2
    ∂(((uniformFin 8).prod (uniformFin 4)).prod (uniformFin 4)) = _
  rw [integral_prod_snd_of_finite, integral_uniformFin]
  norm_num

private lemma indepFun_map_comp {Ω₀ Ω₁ β γ : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace Ω₁] [MeasurableSpace β] [MeasurableSpace γ]
    {μ₀ : Measure Ω₀} {e : Ω₀ → Ω₁} (he : Measurable e)
    {f : Ω₁ → β} {g : Ω₁ → γ} (hf : Measurable f) (hg : Measurable g)
    (hfg : (f ∘ e) ⟂ᵢ[μ₀] (g ∘ e)) :
    f ⟂ᵢ[μ₀.map e] g := by
  rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul] at hfg ⊢
  intro s t hs ht
  have hInter : e ⁻¹' (f ⁻¹' s ∩ g ⁻¹' t) = (f ∘ e) ⁻¹' s ∩ (g ∘ e) ⁻¹' t := rfl
  rw [Measure.map_apply he ((hs.preimage hf).inter (ht.preimage hg)),
    Measure.map_apply he (hs.preimage hf), Measure.map_apply he (ht.preimage hg),
    hInter, hfg s t hs ht]
  rfl

private lemma indepFun_comp_fst {Ω₁ Ω₂ β γ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace β] [MeasurableSpace γ]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₂]
    {f : Ω₁ → β} {g : Ω₁ → γ} (hf : Measurable f) (hg : Measurable g) (hfg : f ⟂ᵢ[μ₁] g) :
    (fun ω : Ω₁ × Ω₂ ↦ f ω.1) ⟂ᵢ[μ₁.prod μ₂] (fun ω : Ω₁ × Ω₂ ↦ g ω.1) := by
  rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul] at hfg ⊢
  intro s t hs ht
  have hmp : MeasurePreserving Prod.fst (μ₁.prod μ₂) μ₁ := measurePreserving_fst
  have h1 : (fun ω : Ω₁ × Ω₂ ↦ f ω.1) ⁻¹' s ∩ (fun ω : Ω₁ × Ω₂ ↦ g ω.1) ⁻¹' t =
      Prod.fst ⁻¹' (f ⁻¹' s ∩ g ⁻¹' t) := rfl
  rw [h1, hmp.measure_preimage ((hs.preimage hf).inter (ht.preimage hg)).nullMeasurableSet,
    hfg s t hs ht, ← hmp.measure_preimage (hs.preimage hf).nullMeasurableSet,
    ← hmp.measure_preimage (ht.preimage hg).nullMeasurableSet]
  rfl

/-- Concrete finite probability space witness (`K = 2`, `M = 2`, `N = 2`, `sigmaH2 = 1 / 4`,
`sigma02 = 1 / 9`) demonstrating that all hypotheses of `instMSEFormula_eq_exact` are jointly
satisfiable and verifying the instantaneous MSE identity on the witness space. -/
theorem exists_instMSEFormula_witness :
    ∃ (Ω : Type) (_ : MeasureSpace Ω) (_ : Fintype Ω)
      (_ : IsProbabilityMeasure (volume : Measure Ω))
      (hErr : Ω → Fin 2 → EuclideanSpace ℂ (Fin 2))
      (s : Ω → Fin 2 → EuclideanSpace ℝ (Fin 2))
      (Z : Ω → Fin 2 → Fin 2 → ℂ),
      (∀ k n, Integrable (fun ω ↦ s ω k n)) ∧
      (∀ k m, Integrable (fun ω ↦ hErr ω k m)) ∧
      (∀ m n, Integrable (fun ω ↦ Z ω m n)) ∧
      (∀ k n, Integrable (fun ω ↦ ‖s ω k n‖ ^ 2)) ∧
      (∀ k m, Integrable (fun ω ↦ ‖hErr ω k m‖ ^ 2)) ∧
      (∀ m n, Integrable (fun ω ↦ ‖Z ω m n‖ ^ 2)) ∧
      ProbabilityTheory.IndepFun (fun ω ↦ (hErr ω, Z ω)) s ∧
      ProbabilityTheory.IndepFun hErr Z ∧
      (∀ k n, ∫ ω, s ω k n = 0) ∧
      (∀ k m, ∫ ω, hErr ω k m = 0) ∧
      (∀ m n, ∫ ω, Z ω m n = 0) ∧
      (∀ k j n, ∫ ω, s ω k n * s ω j n = if k = j then 1 else 0) ∧
      (∀ k j m m',
        ∫ ω, star (hErr ω k m) * hErr ω j m' =
          if k = j ∧ m = m' then ((1 / 4 : ℝ) : ℂ) else 0) ∧
      (∀ m m' n,
        ∫ ω, star (Z ω m n) * Z ω m' n =
          if m = m' then ((1 / 9 : ℝ) : ℂ) else 0) ∧
      (∀ (hHat : Fin 2 → EuclideanSpace ℂ (Fin 2))
        (b : EuclideanSpace ℂ (Fin 2)) (mu : Fin 2 → ℂ),
        ∫ ω, ∑ n : Fin 2,
          ‖combinedSignal b
            (receivedSignal (fun k ↦ hHat k - hErr ω k) mu (s ω) (Z ω)) n -
            ∑ k : Fin 2, (s ω k n : ℂ)‖ ^ 2 =
          instMSEFormula 2 b hHat mu (1 / 4) (1 / 9)) := by
  let hErr : WitnessOmega → Fin 2 → EuclideanSpace ℂ (Fin 2) := fun ω ↦ witnessHErr0 ω.toProd.1.1
  let s : WitnessOmega → Fin 2 → EuclideanSpace ℝ (Fin 2) := fun ω ↦ witnessS0 ω.toProd.2
  let Z : WitnessOmega → Fin 2 → Fin 2 → ℂ := fun ω ↦ witnessZ0 ω.toProd.1.2
  have hs_int : ∀ k n, Integrable (fun ω ↦ s ω k n) := fun _ _ ↦ .of_finite
  have hhErr_int : ∀ k m, Integrable (fun ω ↦ hErr ω k m) := fun _ _ ↦ .of_finite
  have hZ_int : ∀ m n, Integrable (fun ω ↦ Z ω m n) := fun _ _ ↦ .of_finite
  have hs_sq : ∀ k n, Integrable (fun ω ↦ ‖s ω k n‖ ^ 2) := fun _ _ ↦ .of_finite
  have hhErr_sq : ∀ k m, Integrable (fun ω ↦ ‖hErr ω k m‖ ^ 2) := fun _ _ ↦ .of_finite
  have hZ_sq : ∀ m n, Integrable (fun ω ↦ ‖Z ω m n‖ ^ 2) := fun _ _ ↦ .of_finite
  have h8 : IsProbabilityMeasure (uniformFin 8) := isProbabilityMeasure_uniformFin 8
  have h4 : IsProbabilityMeasure (uniformFin 4) := isProbabilityMeasure_uniformFin 4
  have h84 : IsProbabilityMeasure ((uniformFin 8).prod (uniformFin 4)) :=
    Measure.prod.instIsProbabilityMeasure (uniformFin 8) (uniformFin 4)
  have hIndep1 : ProbabilityTheory.IndepFun (fun ω ↦ (hErr ω, Z ω)) s := by
    refine indepFun_map_comp (measurable_of_finite _)
      (measurable_of_finite _) (measurable_of_finite _) ?_
    exact ProbabilityTheory.indepFun_prod
      (μ := (uniformFin 8).prod (uniformFin 4)) (ν := uniformFin 4)
      (X := fun p : Fin 8 × Fin 4 ↦ (witnessHErr0 p.1, witnessZ0 p.2))
      (Y := witnessS0) (measurable_of_finite _) (measurable_of_finite _)
  have hIndep2 : ProbabilityTheory.IndepFun hErr Z := by
    refine indepFun_map_comp (measurable_of_finite _)
      (measurable_of_finite _) (measurable_of_finite _) ?_
    have hBase : (fun p : Fin 8 × Fin 4 ↦ witnessHErr0 p.1)
        ⟂ᵢ[(uniformFin 8).prod (uniformFin 4)]
        (fun p : Fin 8 × Fin 4 ↦ witnessZ0 p.2) :=
      ProbabilityTheory.indepFun_prod (measurable_of_finite _) (measurable_of_finite _)
    exact indepFun_comp_fst (measurable_of_finite _) (measurable_of_finite _) hBase
  have hs_mean : ∀ k n, ∫ ω, s ω k n = 0 := by
    intro k n
    rw [integral_witness_snd (fun w ↦ witnessS0 w k n)]
    simp only [witnessS0, PiLp.toLp_apply, smul_eq_mul, ← Finset.mul_sum, ← Int.cast_sum,
      walsh4Int_sum, Int.cast_zero, mul_zero]
  have hhErr_mean : ∀ k m, ∫ ω, hErr ω k m = 0 := by
    intro k m
    rw [integral_witness_fst_fst (fun u ↦ witnessHErr0 u k m)]
    have hTerm : ∀ u : Fin 8,
        (1 / 8 : ℝ) • witnessHErr0 u k m =
          (((1 / 16 : ℝ) * (walsh8Int ⟨2 * k.val + m.val, by omega⟩ u : ℝ) : ℝ) : ℂ) := by
      intro u
      simp only [witnessHErr0, PiLp.toLp_apply, Complex.real_smul]
      push_cast
      ring
    simp_rw [hTerm, ← Complex.ofReal_sum, ← Finset.mul_sum, ← Int.cast_sum, walsh8Int_sum]
    simp
  have hZ_mean : ∀ m n, ∫ ω, Z ω m n = 0 := by
    intro m n
    rw [integral_witness_fst_snd (fun v ↦ witnessZ0 v m n)]
    have hTerm : ∀ v : Fin 4,
        (1 / 4 : ℝ) • witnessZ0 v m n =
          (((1 / 12 : ℝ) * (walsh4Int m v : ℝ) : ℝ) : ℂ) := by
      intro v
      simp only [witnessZ0, Complex.real_smul]
      push_cast
      ring
    simp_rw [hTerm, ← Complex.ofReal_sum, ← Finset.mul_sum, ← Int.cast_sum, walsh4Int_sum]
    simp
  have hs_cov : ∀ k j n, ∫ ω, s ω k n * s ω j n = if k = j then 1 else 0 := by
    intro k j n
    rw [integral_witness_snd (fun w ↦ witnessS0 w k n * witnessS0 w j n)]
    simp only [witnessS0, PiLp.toLp_apply, smul_eq_mul, ← Finset.mul_sum, ← Int.cast_mul,
      ← Int.cast_sum, walsh4Int_mul_sum]
    split_ifs <;> norm_num
  have hhErr_cov : ∀ k j m m',
      ∫ ω, star (hErr ω k m) * hErr ω j m' =
        if k = j ∧ m = m' then ((1 / 4 : ℝ) : ℂ) else 0 := by
    intro k j m m'
    rw [integral_witness_fst_fst (fun u ↦ star (witnessHErr0 u k m) * witnessHErr0 u j m')]
    have hProd : ∀ u : Fin 8,
        (1 / 8 : ℝ) • (star (witnessHErr0 u k m) * witnessHErr0 u j m') =
          (((1 / 32 : ℝ) *
            ((walsh8Int ⟨2 * k.val + m.val, by omega⟩ u *
              walsh8Int ⟨2 * j.val + m'.val, by omega⟩ u : ℤ) : ℝ) : ℝ) : ℂ) := by
      intro u
      simp only [witnessHErr0, PiLp.toLp_apply, Complex.star_def, Complex.conj_ofReal,
        Complex.real_smul]
      push_cast
      ring
    simp_rw [hProd, ← Complex.ofReal_sum, ← Finset.mul_sum, ← Int.cast_sum, walsh8Int_mul_sum]
    split_ifs with h1 h2 h3
    · norm_num
    · exfalso
      apply h2
      simp only [Fin.ext_iff] at h1 ⊢
      omega
    · exfalso
      apply h1
      rcases h3 with ⟨rfl, rfl⟩
      rfl
    · norm_num
  have hZ_cov : ∀ m m' n,
      ∫ ω, star (Z ω m n) * Z ω m' n =
        if m = m' then ((1 / 9 : ℝ) : ℂ) else 0 := by
    intro m m' n
    rw [integral_witness_fst_snd (fun v ↦ star (witnessZ0 v m n) * witnessZ0 v m' n)]
    have hProd : ∀ v : Fin 4,
        (1 / 4 : ℝ) • (star (witnessZ0 v m n) * witnessZ0 v m' n) =
          (((1 / 36 : ℝ) * ((walsh4Int m v * walsh4Int m' v : ℤ) : ℝ) : ℝ) : ℂ) := by
      intro v
      simp only [witnessZ0, Complex.star_def, Complex.conj_ofReal, Complex.real_smul]
      push_cast
      ring
    simp_rw [hProd, ← Complex.ofReal_sum, ← Finset.mul_sum, ← Int.cast_sum, walsh4Int_mul_sum]
    split_ifs <;> norm_num
  refine ⟨WitnessOmega, inferInstance, inferInstance, inferInstance, hErr, s, Z,
    hs_int, hhErr_int, hZ_int, hs_sq, hhErr_sq, hZ_sq,
    hIndep1, hIndep2, hs_mean, hhErr_mean, hZ_mean, hs_cov, hhErr_cov, hZ_cov, ?_⟩
  intro hHat b mu
  exact instMSEFormula_eq_exact hHat b mu (1 / 4) (1 / 9) hErr s Z
    hs_int hhErr_int hZ_int hs_sq hhErr_sq hZ_sq
    hIndep1 hIndep2 hs_mean hhErr_mean hZ_mean hs_cov hhErr_cov hZ_cov

end NonVacuityWitness

end Papers.arxiv_2607_16983
