module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Idil Gözel, "Learning Suffers More Than the Policy Class Under Partial Observability: A
Closed-Form Analysis", arXiv:2608.07228 (v1), https://arxiv.org/abs/2608.07228. Original paper
copyright (c) 2026 Idil Gözel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2608_07228.Model
public import Papers.arxiv_2608_07228.Mechanism
public import PaperLib.LinearAlgebra.Matrix.NeumannResolvent
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Tactic

/-!
# The Bootstrap Horizon: Exact LSTD(`λ`) and GAE(`λ`) Resolvent Closed Forms

This module formalizes Section 7 (`\label{sec:lambda}`) and Appendix D (`\label{app:lambda}`) of
Idil Gözel, *"Learning Suffers More Than the Policy Class Under Partial Observability: A
Closed-Form Analysis"* (`arXiv:2608.07228v1`), under standard Lean axioms.

In a stationary Gaussian closed loop with state-space transition matrix `F`, stationary state
covariance `S`, control input vector `G`, exploration variance `s_e`, per-step discount factor
`β`, and trace parameter `lam ∈ [0, 1]`, generalized advantage estimation GAE(`λ`) and LSTD(`λ`)
integrate temporal-difference errors with effective trace discount `b_λ = β * lam` over the
physical bootstrap horizon `h / (1 - β * lam)`.

Every lag moment in the LSTD(`λ`) normal equation (`\eqref{eq:lstdlam}`) and in the expected
GAE(`λ`) update is a Gaussian moment evaluated directly as a Bochner integral via Isserlis'
theorem (`PaperLib.Probability.Moments.Isserlis` via `Model.lean`). In the stationary linear
Gaussian state-space loop, these moments reduce to the lag covariances `x_j = e₀ᵀ F^j S e₀` and
exploration-observation cross moments `y_j = s_e e₀ᵀ F^{j-1} G` (`j ≥ 1`, `y_0 = 0`). Squared lag
moments `x_j^2` and cross products `x_j y_j` factor through powers of the Kronecker square
`F ⊗ₖ F`. Whenever the matrix geometric series converges entrywise, `1 - b_λ M` is invertible and
the series sums directly to the explicit matrix inverse `matrixResolvent b_λ M = (1 - b_λ M)⁻¹`
(recalled from `PaperLib.LinearAlgebra.Matrix.NeumannResolvent`), yielding exact closed-form
expressions in `(1 - b_λ F)⁻¹` and `(1 - b_λ (F ⊗ₖ F))⁻¹` for the LSTD(`λ`) curvature coefficient
`θ₂(λ)` (`\eqref{eq:theta2lam}`) and the expected GAE(`λ`) update `ĝ_λ(k)` (`Proposition 3`,
`\label{prop:lambda}`), together with exact reductions at `lam = 0` to `criticCurvature` and
`expectedActorUpdate` from `Mechanism.lean` and a concrete contractive coupled `2 × 2` non-vacuity
witness.

## Main declarations

- `Papers.«arxiv-2608.07228».traceDiscount`, `bootstrapPhysicalHorizon`,
  `bootstrapPhysicalHorizon_pos`, `le_bootstrapPhysicalHorizon`, `bootstrapPhysicalHorizon_mono`,
  `bootstrapPhysicalHorizon_strictMono`: trace discount `b_λ = β * lam` and physical bootstrap
  horizon `h / (1 - β * lam)`.
- `Papers.«arxiv-2608.07228».lagCovariance`, `noiseLagMoment`, `kronecker_pow_eq`,
  `kronecker_mulVec_tensor`, `lagCovariance_sq_eq_kronecker`,
  `lagCovariance_mul_noiseLagMoment_succ_eq_kronecker`,
  `lagCovariance_mul_noiseLagMoment_add_two_eq_kronecker`: lag covariances, noise-observation
  cross moments, and Kronecker factorizations.
- `Papers.«arxiv-2608.07228».matrixResolvent`, `geom_sum_mul_one_sub_smul_matrix`,
  `one_sub_smul_matrix_mul_geom_sum`, `matrix_resolvent_mul_one_sub`,
  `one_sub_mul_matrix_resolvent`, `isUnit_one_sub_smul_of_hasSum_matrix`,
  `det_one_sub_smul_ne_zero_of_hasSum_matrix`, `hasSum_matrix_eq_inv`,
  `hasSum_matrix_inv_of_summable`, `isUnit_one_sub_smul_of_summable`,
  `det_one_sub_smul_ne_zero_of_summable`, `tsum_lagCovariance_eq_inv`,
  `tsum_lagCovariance_sq_eq_kronecker_inv`, `tsum_lagCovariance_succ_sq_eq_kronecker_inv`,
  `tsum_lagCovariance_mul_noiseLagMoment_eq_kronecker_inv`,
  `tsum_lagCovariance_mul_noiseLagMoment_add_two_eq_kronecker_inv`: explicit `Matrix.inv`
  resolvent identities from entrywise geometric-series summability.
- `Papers.«arxiv-2608.07228».lstdLambda_lag_cost_integral_eq`,
  `lstdLambda_lag_td_integral_eq`, `lstdLambda_lag_firstOrder_integral_eq`,
  `lstdLambda_lag_firstOrder_integral_eq_zero`, `gaeLambda_tail_integral_eq`: Bochner-integral
  Gaussian Isserlis derivations of the lag-`j` LSTD(`λ`) normal-equation terms and GAE(`λ`)
  actor-update tail terms.
- `Papers.«arxiv-2608.07228».lstdCurvatureLambda`, `resolventCurvatureLambda`,
  `lstd_centered_normal_eq_iff_eq_lstdCurvatureLambda`,
  `lstdCurvatureLambda_eq_resolventCurvatureLambda`, `expectedUpdateLambda`,
  `resolventExpectedUpdateLambda`, `expectedUpdateLambda_eq_resolventExpectedUpdateLambda`,
  `lstdCurvatureLambda_zero_eq_criticCurvature`,
  `expectedUpdateLambda_zero_eq_expectedActorUpdate`,
  `resolventCurvatureLambda_zero_eq_criticCurvature`,
  `resolventExpectedUpdateLambda_zero_eq_expectedActorUpdate`: closed-form `θ₂(λ)` and `ĝ_λ(k)`
  in explicit Kronecker-resolvent form and their exact `lam = 0` reductions to `Mechanism.lean`.
- `Papers.«arxiv-2608.07228».nonvacuity_bootstrapHorizon_twoDim`: explicit contractive coupled
  `2 × 2` closed-loop witness establishing summability, invertibility, positive LSTD(`λ`)
  denominator, and exact resolvent evaluation.

## Source correspondence

- Section 7 (`\label{sec:lambda}`, `report.tex:768–800`): `traceDiscount`,
  `bootstrapPhysicalHorizon`, `bootstrapPhysicalHorizon_pos`, `le_bootstrapPhysicalHorizon`,
  `bootstrapPhysicalHorizon_mono`, `bootstrapPhysicalHorizon_strictMono`.
- Proposition 3 (`\label{prop:lambda}`, `\eqref{eq:lstdlam}`, `report.tex:783–800`):
  `lstdLambda_lag_cost_integral_eq`, `lstdLambda_lag_td_integral_eq`,
  `lstdLambda_lag_firstOrder_integral_eq`, `lstdLambda_lag_firstOrder_integral_eq_zero`,
  `gaeLambda_tail_integral_eq`, `expectedUpdateLambda_eq_resolventExpectedUpdateLambda`,
  `lstdCurvatureLambda_zero_eq_criticCurvature`,
  `expectedUpdateLambda_zero_eq_expectedActorUpdate`.
- Appendix D (`\label{app:lambda}`, `\eqref{eq:theta2lam}`, `report.tex:1480–1525`):
  `lagCovariance`, `noiseLagMoment`, `lagCovariance_sq_eq_kronecker`,
  `lagCovariance_mul_noiseLagMoment_succ_eq_kronecker`, `matrixResolvent`,
  `tsum_lagCovariance_eq_inv`, `tsum_lagCovariance_sq_eq_kronecker_inv`,
  `tsum_lagCovariance_succ_sq_eq_kronecker_inv`,
  `tsum_lagCovariance_mul_noiseLagMoment_eq_kronecker_inv`,
  `tsum_lagCovariance_mul_noiseLagMoment_add_two_eq_kronecker_inv`, `lstdCurvatureLambda`,
  `resolventCurvatureLambda`, `lstd_centered_normal_eq_iff_eq_lstdCurvatureLambda`,
  `lstdCurvatureLambda_eq_resolventCurvatureLambda`, `expectedUpdateLambda`,
  `resolventExpectedUpdateLambda`, `resolventCurvatureLambda_zero_eq_criticCurvature`,
  `resolventExpectedUpdateLambda_zero_eq_expectedActorUpdate`.

## Formalization notes

None.
-/

public section

open scoped Matrix Kronecker

namespace Papers.arxiv_2608_07228

open MeasureTheory ProbabilityTheory WithLp

/-! ### 1. Bootstrap Horizon Parameter and Stationary Lag Moments -/

/-- Effective per-lag discount factor `b_λ = β * lam` combining the per-step discount factor `β`
and the GAE/LSTD trace parameter `lam`. -/
def traceDiscount (β lam : ℝ) : ℝ := β * lam

/-- Definitional expansion of `traceDiscount`. -/
theorem traceDiscount_def (β lam : ℝ) : traceDiscount β lam = β * lam := by rfl

@[simp]
theorem traceDiscount_zero (β : ℝ) : traceDiscount β 0 = 0 := by
  rw [traceDiscount_def, mul_zero]

@[simp]
theorem traceDiscount_one (β : ℝ) : traceDiscount β 1 = β := by
  rw [traceDiscount_def, mul_one]

/-- For `0 ≤ β` and `0 ≤ lam`, the effective trace discount `b_λ = β * lam` is nonnegative. -/
theorem traceDiscount_nonneg {β lam : ℝ} (hβ : 0 ≤ β) (hlam : 0 ≤ lam) :
    0 ≤ traceDiscount β lam :=
  mul_nonneg hβ hlam

/-- For `0 ≤ β < 1` and `lam ≤ 1`, the effective trace discount satisfies
`b_λ = β * lam < 1`. -/
theorem traceDiscount_lt_one {β lam : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hlam₁ : lam ≤ 1) :
    traceDiscount β lam < 1 := by
  rw [traceDiscount_def]
  calc
    β * lam ≤ β * 1 := mul_le_mul_of_nonneg_left hlam₁ hβ₀
    _ = β := mul_one β
    _ < 1 := hβ₁

/-- For `0 ≤ β < 1` and `lam ≤ 1`, the denominator `1 - β * lam` of the bootstrap horizon is
strictly positive. -/
theorem one_sub_traceDiscount_pos {β lam : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hlam₁ : lam ≤ 1) :
    0 < 1 - β * lam :=
  sub_pos.mpr (traceDiscount_lt_one hβ₀ hβ₁ hlam₁)

/-- Expected physical bootstrap horizon `h / (1 - β * lam)` integrated by a `λ`-return at sampling
period `h`, per-step discount `β`, and trace parameter `lam`. -/
noncomputable def bootstrapPhysicalHorizon (h β lam : ℝ) : ℝ :=
  h / (1 - β * lam)

/-- Definitional expansion of `bootstrapPhysicalHorizon`. -/
theorem bootstrapPhysicalHorizon_def (h β lam : ℝ) :
    bootstrapPhysicalHorizon h β lam = h / (1 - β * lam) := by rfl

@[simp]
theorem bootstrapPhysicalHorizon_zero (h β : ℝ) :
    bootstrapPhysicalHorizon h β 0 = h := by
  rw [bootstrapPhysicalHorizon_def, mul_zero, sub_zero, div_one]

@[simp]
theorem bootstrapPhysicalHorizon_one (h β : ℝ) :
    bootstrapPhysicalHorizon h β 1 = h / (1 - β) := by
  rw [bootstrapPhysicalHorizon_def, mul_one]

/-- For positive sampling period `0 < h`, discount factor `0 ≤ β < 1`, and trace parameter
`lam ≤ 1`, the physical bootstrap horizon `h / (1 - β * lam)` is strictly positive. -/
theorem bootstrapPhysicalHorizon_pos {h β lam : ℝ} (hh : 0 < h)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hlam₁ : lam ≤ 1) :
    0 < bootstrapPhysicalHorizon h β lam :=
  div_pos hh (one_sub_traceDiscount_pos hβ₀ hβ₁ hlam₁)

/-- For `0 ≤ h`, `0 ≤ β < 1`, and `0 ≤ lam ≤ 1`, the physical bootstrap horizon is at least one
sampling period `h`. -/
theorem le_bootstrapPhysicalHorizon {h β lam : ℝ} (hh : 0 ≤ h)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) :
    h ≤ bootstrapPhysicalHorizon h β lam := by
  rw [bootstrapPhysicalHorizon_def]
  have hpos : 0 < 1 - β * lam := one_sub_traceDiscount_pos hβ₀ hβ₁ hlam₁
  have hle : 1 - β * lam ≤ 1 := sub_le_self 1 (mul_nonneg hβ₀ hlam₀)
  simpa using div_le_div_of_nonneg_left hh hpos hle

/-- The physical bootstrap horizon `h / (1 - β * lam)` is monotone nondecreasing in `lam ≤ 1`
for `0 ≤ h` and `0 ≤ β < 1`. -/
theorem bootstrapPhysicalHorizon_mono {h β lam₁ lam₂ : ℝ} (hh : 0 ≤ h)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hlam₁₂ : lam₁ ≤ lam₂) (hlam₂ : lam₂ ≤ 1) :
    bootstrapPhysicalHorizon h β lam₁ ≤ bootstrapPhysicalHorizon h β lam₂ := by
  rw [bootstrapPhysicalHorizon_def, bootstrapPhysicalHorizon_def]
  have hpos₂ : 0 < 1 - β * lam₂ := one_sub_traceDiscount_pos hβ₀ hβ₁ hlam₂
  have hsub : 1 - β * lam₂ ≤ 1 - β * lam₁ :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left hlam₁₂ hβ₀) 1
  exact div_le_div_of_nonneg_left hh hpos₂ hsub

/-- The physical bootstrap horizon `h / (1 - β * lam)` is strictly increasing in `lam ≤ 1`
for `0 < h` and `0 < β < 1`. -/
theorem bootstrapPhysicalHorizon_strictMono {h β lam₁ lam₂ : ℝ} (hh : 0 < h)
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hlam₁₂ : lam₁ < lam₂) (hlam₂ : lam₂ ≤ 1) :
    bootstrapPhysicalHorizon h β lam₁ < bootstrapPhysicalHorizon h β lam₂ := by
  rw [bootstrapPhysicalHorizon_def, bootstrapPhysicalHorizon_def]
  have hpos₂ : 0 < 1 - β * lam₂ := one_sub_traceDiscount_pos (le_of_lt hβ₀) hβ₁ hlam₂
  have hsub : 1 - β * lam₂ < 1 - β * lam₁ := sub_lt_sub_left (mul_lt_mul_of_pos_left hlam₁₂ hβ₀) 1
  exact div_lt_div_of_pos_left hh hpos₂ hsub

section LagMoments

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Stationary lag covariance sequence `x_j = (F^j S) i₀ i₀ = e₀ᵀ F^j S e₀` of the observed
coordinate `i₀` in the closed loop with transition matrix `F` and stationary state covariance
`S`. -/
def lagCovariance (F S : Matrix n n ℝ) (i₀ : n) (j : ℕ) : ℝ :=
  (F ^ j * S) i₀ i₀

/-- Definitional expansion of `lagCovariance`. -/
theorem lagCovariance_def (F S : Matrix n n ℝ) (i₀ : n) (j : ℕ) :
    lagCovariance F S i₀ j = (F ^ j * S) i₀ i₀ := by rfl

@[simp]
theorem lagCovariance_zero (F S : Matrix n n ℝ) (i₀ : n) :
    lagCovariance F S i₀ 0 = S i₀ i₀ := by
  rw [lagCovariance_def, pow_zero, Matrix.one_mul]

@[simp]
theorem lagCovariance_one (F S : Matrix n n ℝ) (i₀ : n) :
    lagCovariance F S i₀ 1 = (F * S) i₀ i₀ := by
  rw [lagCovariance_def, pow_one]

/-- Shift identity for lag covariances: `x_{j+1}` with covariance `S` equals `x_j` with shifted
covariance `F * S`. -/
theorem lagCovariance_succ (F S : Matrix n n ℝ) (i₀ : n) (j : ℕ) :
    lagCovariance F S i₀ (j + 1) = lagCovariance F (F * S) i₀ j := by
  rw [lagCovariance_def, lagCovariance_def, pow_succ, Matrix.mul_assoc]

/-- Quadratic-form representation `x_j = e₀ᵀ (F^j S) e₀` of `lagCovariance` using the standard
basis vector `e₀ = Pi.single i₀ 1`. -/
theorem lagCovariance_eq_dotProduct_single (F S : Matrix n n ℝ) (i₀ : n) (j : ℕ) :
    lagCovariance F S i₀ j =
      dotProduct (Pi.single i₀ 1) ((F ^ j * S).mulVec (Pi.single i₀ 1)) := by
  rw [lagCovariance_def]
  simp [Matrix.mulVec_single]

/-- Representation of `lagCovariance` as the `i₀`-th entry of `(F^j).mulVec (fun k ↦ S k i₀)`. -/
theorem lagCovariance_eq_mulVec (F S : Matrix n n ℝ) (i₀ : n) (j : ℕ) :
    lagCovariance F S i₀ j = (F ^ j).mulVec (fun k ↦ S k i₀) i₀ := by
  rfl

/-- Cross-moment sequence `y_j` between the exploration noise at step `t` and the observation at
step `t + j`, defined by `y_0 = 0` and `y_{j+1} = s_e e₀ᵀ F^j G`. -/
def noiseLagMoment (F : Matrix n n ℝ) (G : n → ℝ) (i₀ : n) (s_e : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => s_e * (F ^ j).mulVec G i₀

@[simp]
theorem noiseLagMoment_zero (F : Matrix n n ℝ) (G : n → ℝ) (i₀ : n) (s_e : ℝ) :
    noiseLagMoment F G i₀ s_e 0 = 0 := by rfl

@[simp]
theorem noiseLagMoment_succ (F : Matrix n n ℝ) (G : n → ℝ) (i₀ : n) (s_e : ℝ) (j : ℕ) :
    noiseLagMoment F G i₀ s_e (j + 1) = s_e * (F ^ j).mulVec G i₀ := by rfl

/-- Evaluation of the one-step exploration-observation cross moment `y_1 = s_e G i₀`. -/
theorem noiseLagMoment_one (F : Matrix n n ℝ) (G : n → ℝ) (i₀ : n) (s_e : ℝ) :
    noiseLagMoment F G i₀ s_e 1 = s_e * G i₀ := by
  rw [noiseLagMoment_succ, pow_zero, Matrix.one_mulVec]

/-- Bilinear representation `y_{j+1} = s_e e₀ᵀ (F^j G)` of `noiseLagMoment` using the standard
basis vector `e₀ = Pi.single i₀ 1`. -/
theorem noiseLagMoment_succ_eq_dotProduct_single (F : Matrix n n ℝ) (G : n → ℝ)
    (i₀ : n) (s_e : ℝ) (j : ℕ) :
    noiseLagMoment F G i₀ s_e (j + 1) =
      s_e * dotProduct (Pi.single i₀ 1) ((F ^ j).mulVec G) := by
  rw [noiseLagMoment_succ]
  simp

/-- The `j`-th power of the Kronecker square `A ⊗ₖ A` equals the Kronecker square of `A^j`. -/
theorem kronecker_pow_eq (A : Matrix n n ℝ) (j : ℕ) :
    (A ⊗ₖ A) ^ j = (A ^ j) ⊗ₖ (A ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ih, ← Matrix.mul_kronecker_mul, ← pow_succ]

end LagMoments

section KroneckerTensor

variable {n : Type*} [Fintype n]

/-- Action of a Kronecker product matrix `A ⊗ₖ B` on a pure tensor vector `p ↦ u p.1 * v p.2`. -/
theorem kronecker_mulVec_tensor (A B : Matrix n n ℝ) (u v : n → ℝ) (i₁ i₂ : n) :
    ((A ⊗ₖ B).mulVec (fun p : n × n ↦ u p.1 * v p.2)) (i₁, i₂) =
      A.mulVec u i₁ * B.mulVec v i₂ := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

end KroneckerTensor

section KroneckerLagIdentities

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Kronecker product factorization of squared lag covariances:
`x_j^2 = (e₀ ⊗ e₀)ᵀ (F ⊗ₖ F)^j (S e₀ ⊗ S e₀)`. -/
theorem lagCovariance_sq_eq_kronecker (F S : Matrix n n ℝ) (i₀ : n) (j : ℕ) :
    (lagCovariance F S i₀ j) ^ 2 =
      (((F ⊗ₖ F) ^ j).mulVec (fun p : n × n ↦ S p.1 i₀ * S p.2 i₀)) (i₀, i₀) := by
  rw [kronecker_pow_eq,
    kronecker_mulVec_tensor (F ^ j) (F ^ j) (fun k ↦ S k i₀) (fun k ↦ S k i₀) i₀ i₀,
    sq, lagCovariance_eq_mulVec]

/-- Kronecker product factorization of the cross lag-moment product `x_{j+1} y_{j+1}`. -/
theorem lagCovariance_mul_noiseLagMoment_succ_eq_kronecker
    (F S : Matrix n n ℝ) (G : n → ℝ) (i₀ : n) (s_e : ℝ) (j : ℕ) :
    lagCovariance F S i₀ (j + 1) * noiseLagMoment F G i₀ s_e (j + 1) =
      s_e * (((F ⊗ₖ F) ^ j).mulVec (fun p : n × n ↦ (F * S) p.1 i₀ * G p.2)) (i₀, i₀) := by
  rw [kronecker_pow_eq,
    kronecker_mulVec_tensor (F ^ j) (F ^ j) (fun k ↦ (F * S) k i₀) G i₀ i₀,
    lagCovariance_succ, lagCovariance_eq_mulVec, noiseLagMoment_succ]
  ring

/-- Kronecker product factorization of the shifted cross lag-moment product `x_{j+2} y_{j+2}`. -/
theorem lagCovariance_mul_noiseLagMoment_add_two_eq_kronecker
    (F S : Matrix n n ℝ) (G : n → ℝ) (i₀ : n) (s_e : ℝ) (j : ℕ) :
    lagCovariance F S i₀ (j + 2) * noiseLagMoment F G i₀ s_e (j + 2) =
      s_e * (((F ⊗ₖ F) ^ (j + 1)).mulVec (fun p : n × n ↦ (F * S) p.1 i₀ * G p.2)) (i₀, i₀) :=
  lagCovariance_mul_noiseLagMoment_succ_eq_kronecker F S G i₀ s_e (j + 1)

end KroneckerLagIdentities

/-! ### 2. Explicit `Matrix.inv` Resolvents from Geometric-Series Summability -/

section MatrixResolvent

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Explicit matrix resolvent `(1 - b • M)⁻¹` associated with a square matrix `M` and scalar
discount factor `b`. -/
noncomputable def matrixResolvent (b : ℝ) (M : Matrix m m ℝ) : Matrix m m ℝ :=
  _root_.Matrix.matrixResolvent b M

/-- Definitional expansion of `matrixResolvent`. -/
theorem matrixResolvent_def (b : ℝ) (M : Matrix m m ℝ) :
    matrixResolvent b M = (1 - b • M)⁻¹ :=
  _root_.Matrix.matrixResolvent_def b M

@[simp]
theorem matrixResolvent_zero (M : Matrix m m ℝ) :
    matrixResolvent 0 M = 1 :=
  _root_.Matrix.matrixResolvent_zero M

/-- Finite matrix geometric-series identity on the right:
`(∑_{j < N} (b • M)^j) * (1 - b • M) = 1 - (b • M)^N`. -/
theorem geom_sum_mul_one_sub_smul_matrix (M : Matrix m m ℝ) (b : ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range N, (b • M) ^ j) * (1 - b • M) = 1 - (b • M) ^ N :=
  _root_.Matrix.geom_sum_mul_one_sub_smul M b N

/-- Finite matrix geometric-series identity on the left:
`(1 - b • M) * (∑_{j < N} (b • M)^j) = 1 - (b • M)^N`. -/
theorem one_sub_smul_matrix_mul_geom_sum (M : Matrix m m ℝ) (b : ℝ) (N : ℕ) :
    (1 - b • M) * (∑ j ∈ Finset.range N, (b • M) ^ j) = 1 - (b • M) ^ N :=
  _root_.Matrix.one_sub_smul_mul_geom_sum M b N

/-- If `R` is the entrywise sum of the matrix geometric series `∑_{j ≥ 0} (b • M)^j`, then `R` is a
left inverse of `1 - b • M`, i.e., `R * (1 - b • M) = 1`. -/
theorem matrix_resolvent_mul_one_sub {M R : Matrix m m ℝ} {b : ℝ}
    (hR : ∀ i k : m, HasSum (fun j : ℕ ↦ ((b • M) ^ j) i k) (R i k)) :
    R * (1 - b • M) = 1 :=
  _root_.Matrix.matrix_resolvent_mul_one_sub hR

/-- If `R` is the entrywise sum of the matrix geometric series `∑_{j ≥ 0} (b • M)^j`, then `R` is a
right inverse of `1 - b • M`, i.e., `(1 - b • M) * R = 1`. -/
theorem one_sub_mul_matrix_resolvent {M R : Matrix m m ℝ} {b : ℝ}
    (hR : ∀ i k : m, HasSum (fun j : ℕ ↦ ((b • M) ^ j) i k) (R i k)) :
    (1 - b • M) * R = 1 :=
  _root_.Matrix.one_sub_mul_matrix_resolvent hR

/-- If `R` is the entrywise sum of `∑_{j ≥ 0} (b • M)^j`, then `1 - b • M` is a unit in the
matrix ring. -/
theorem isUnit_one_sub_smul_of_hasSum_matrix {M R : Matrix m m ℝ} {b : ℝ}
    (hR : ∀ i k : m, HasSum (fun j : ℕ ↦ ((b • M) ^ j) i k) (R i k)) :
    IsUnit (1 - b • M) :=
  _root_.Matrix.isUnit_one_sub_of_hasSum hR

/-- If `R` is the entrywise sum of `∑_{j ≥ 0} (b • M)^j`, then `det (1 - b • M) ≠ 0`. -/
theorem det_one_sub_smul_ne_zero_of_hasSum_matrix {M R : Matrix m m ℝ} {b : ℝ}
    (hR : ∀ i k : m, HasSum (fun j : ℕ ↦ ((b • M) ^ j) i k) (R i k)) :
    (1 - b • M).det ≠ 0 :=
  _root_.Matrix.det_one_sub_ne_zero_of_hasSum hR

/-- If `R` is the entrywise sum of `∑_{j ≥ 0} (b • M)^j`, then `R` equals the explicit matrix
inverse `(1 - b • M)⁻¹`. -/
theorem hasSum_matrix_eq_inv {M R : Matrix m m ℝ} {b : ℝ}
    (hR : ∀ i k : m, HasSum (fun j : ℕ ↦ ((b • M) ^ j) i k) (R i k)) :
    R = (1 - b • M)⁻¹ :=
  _root_.Matrix.hasSum_matrix_eq_inv hR

/-- Whenever `∑_{j ≥ 0} (b • M)^j` is entrywise summable, each `(i, k)` entry sums directly to the
`(i, k)` entry of the explicit matrix inverse `(1 - b • M)⁻¹`. -/
theorem hasSum_matrix_inv_of_summable {M : Matrix m m ℝ} {b : ℝ}
    (hsum : ∀ i k : m, Summable (fun j : ℕ ↦ ((b • M) ^ j) i k)) :
    ∀ i k : m, HasSum (fun j : ℕ ↦ ((b • M) ^ j) i k) ((1 - b • M)⁻¹ i k) :=
  _root_.Matrix.hasSum_matrix_inv_of_summable hsum

/-- Entrywise summability of `∑_{j ≥ 0} (b • M)^j` implies `1 - b • M` is a unit. -/
theorem isUnit_one_sub_smul_of_summable {M : Matrix m m ℝ} {b : ℝ}
    (hsum : ∀ i k : m, Summable (fun j : ℕ ↦ ((b • M) ^ j) i k)) :
    IsUnit (1 - b • M) :=
  _root_.Matrix.isUnit_one_sub_smul_of_summable hsum

/-- Entrywise summability of `∑_{j ≥ 0} (b • M)^j` implies `det (1 - b • M) ≠ 0`. -/
theorem det_one_sub_smul_ne_zero_of_summable {M : Matrix m m ℝ} {b : ℝ}
    (hsum : ∀ i k : m, Summable (fun j : ℕ ↦ ((b • M) ^ j) i k)) :
    (1 - b • M).det ≠ 0 :=
  _root_.Matrix.det_one_sub_smul_ne_zero_of_summable hsum

/-- Entrywise series convergence of `∑_{j ≥ 0} b^j (M^j v)_i` to `(R v)_i` when `R` is the
entrywise sum of `∑_{j ≥ 0} (b • M)^j`. -/
theorem hasSum_pow_mulVec_of_hasSum_matrix {M R : Matrix m m ℝ} {b : ℝ}
    (hR : ∀ i k : m, HasSum (fun j : ℕ ↦ ((b • M) ^ j) i k) (R i k))
    (v : m → ℝ) (i : m) :
    HasSum (fun j : ℕ ↦ b ^ j * (M ^ j).mulVec v i) (R.mulVec v i) :=
  _root_.Matrix.hasSum_pow_mulVec_of_hasSum hR v i

/-- Entrywise series convergence of the shifted series `∑_{j ≥ 0} b^j (M^{j+1} v)_i` to
`((R * M) v)_i` when `R` is the entrywise sum of `∑_{j ≥ 0} (b • M)^j`. -/
theorem hasSum_pow_succ_mulVec_of_hasSum_matrix {M R : Matrix m m ℝ} {b : ℝ}
    (hR : ∀ i k : m, HasSum (fun j : ℕ ↦ ((b • M) ^ j) i k) (R i k))
    (v : m → ℝ) (i : m) :
    HasSum (fun j : ℕ ↦ b ^ j * (M ^ (j + 1)).mulVec v i) ((R * M).mulVec v i) :=
  _root_.Matrix.hasSum_pow_succ_mulVec_of_hasSum hR v i

/-- Entrywise series convergence of `∑_{j ≥ 0} b^j (M^j v)_i` directly to `((1 - b • M)⁻¹ v)_i`
under entrywise summability of `∑_{j ≥ 0} (b • M)^j`. -/
theorem hasSum_pow_mulVec_inv_of_summable {M : Matrix m m ℝ} {b : ℝ}
    (hsum : ∀ i k : m, Summable (fun j : ℕ ↦ ((b • M) ^ j) i k))
    (v : m → ℝ) (i : m) :
    HasSum (fun j : ℕ ↦ b ^ j * (M ^ j).mulVec v i) (((1 - b • M)⁻¹).mulVec v i) :=
  _root_.Matrix.hasSum_pow_mulVec_inv_of_summable hsum v i

/-- Entrywise series convergence of `∑_{j ≥ 0} b^j (M^{j+1} v)_i` directly to
`(((1 - b • M)⁻¹ * M) v)_i` under entrywise summability of `∑_{j ≥ 0} (b • M)^j`. -/
theorem hasSum_pow_succ_mulVec_inv_of_summable {M : Matrix m m ℝ} {b : ℝ}
    (hsum : ∀ i k : m, Summable (fun j : ℕ ↦ ((b • M) ^ j) i k))
    (v : m → ℝ) (i : m) :
    HasSum (fun j : ℕ ↦ b ^ j * (M ^ (j + 1)).mulVec v i)
      (((1 - b • M)⁻¹ * M).mulVec v i) :=
  _root_.Matrix.hasSum_pow_succ_mulVec_inv_of_summable hsum v i

/-- Closed-form `tsum` evaluation `∑_{j ≥ 0} b^j (M^j v)_i = ((1 - b • M)⁻¹ v)_i`. -/
theorem tsum_pow_mulVec_inv_of_summable {M : Matrix m m ℝ} {b : ℝ}
    (hsum : ∀ i k : m, Summable (fun j : ℕ ↦ ((b • M) ^ j) i k))
    (v : m → ℝ) (i : m) :
    (∑' j : ℕ, b ^ j * (M ^ j).mulVec v i) = ((1 - b • M)⁻¹).mulVec v i :=
  _root_.Matrix.tsum_pow_mulVec_inv_of_summable hsum v i

/-- Closed-form `tsum` evaluation `∑_{j ≥ 0} b^j (M^{j+1} v)_i = (((1 - b • M)⁻¹ * M) v)_i`. -/
theorem tsum_pow_succ_mulVec_inv_of_summable {M : Matrix m m ℝ} {b : ℝ}
    (hsum : ∀ i k : m, Summable (fun j : ℕ ↦ ((b • M) ^ j) i k))
    (v : m → ℝ) (i : m) :
    (∑' j : ℕ, b ^ j * (M ^ (j + 1)).mulVec v i) = ((1 - b • M)⁻¹ * M).mulVec v i :=
  _root_.Matrix.tsum_pow_succ_mulVec_inv_of_summable hsum v i

end MatrixResolvent

section ResolventLagIdentities

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Linear lag-moment resolvent identity**:
whenever `∑_{j ≥ 0} (b • F)^j` is entrywise summable,
`∑_{j ≥ 0} b^j x_j = ((1 - b • F)⁻¹ * S) i₀ i₀`. -/
theorem tsum_lagCovariance_eq_inv {F S : Matrix n n ℝ} {b : ℝ} (i₀ : n)
    (hsum : ∀ i k : n, Summable (fun j : ℕ ↦ ((b • F) ^ j) i k)) :
    (∑' j : ℕ, b ^ j * lagCovariance F S i₀ j) = ((1 - b • F)⁻¹ * S) i₀ i₀ :=
  tsum_pow_mulVec_inv_of_summable hsum (fun k ↦ S k i₀) i₀

/-- **Squared lag-moment Kronecker resolvent identity**:
whenever `∑_{j ≥ 0} (b • (F ⊗ₖ F))^j` is entrywise summable,
`∑_{j ≥ 0} b^j x_j^2 = ((1 - b • (F ⊗ₖ F))⁻¹ (S e₀ ⊗ S e₀)) (i₀, i₀)`. -/
theorem tsum_lagCovariance_sq_eq_kronecker_inv {F S : Matrix n n ℝ} {b : ℝ} (i₀ : n)
    (hsum : ∀ p q : n × n, Summable (fun j : ℕ ↦ ((b • (F ⊗ₖ F)) ^ j) p q)) :
    (∑' j : ℕ, b ^ j * (lagCovariance F S i₀ j) ^ 2) =
      (((1 - b • (F ⊗ₖ F))⁻¹).mulVec (fun p : n × n ↦ S p.1 i₀ * S p.2 i₀)) (i₀, i₀) := by
  simp_rw [lagCovariance_sq_eq_kronecker]
  exact tsum_pow_mulVec_inv_of_summable hsum
    (fun p : n × n ↦ S p.1 i₀ * S p.2 i₀) (i₀, i₀)

/-- **Shifted squared lag-moment Kronecker resolvent identity**:
whenever `∑_{j ≥ 0} (b • (F ⊗ₖ F))^j` is entrywise summable,
`∑_{j ≥ 0} b^j x_{j+1}^2 = (((1 - b • (F ⊗ₖ F))⁻¹ * (F ⊗ₖ F)) (S e₀ ⊗ S e₀)) (i₀, i₀)`. -/
theorem tsum_lagCovariance_succ_sq_eq_kronecker_inv {F S : Matrix n n ℝ} {b : ℝ} (i₀ : n)
    (hsum : ∀ p q : n × n, Summable (fun j : ℕ ↦ ((b • (F ⊗ₖ F)) ^ j) p q)) :
    (∑' j : ℕ, b ^ j * (lagCovariance F S i₀ (j + 1)) ^ 2) =
      (((1 - b • (F ⊗ₖ F))⁻¹ * (F ⊗ₖ F)).mulVec
        (fun p : n × n ↦ S p.1 i₀ * S p.2 i₀)) (i₀, i₀) := by
  simp_rw [lagCovariance_sq_eq_kronecker]
  exact tsum_pow_succ_mulVec_inv_of_summable hsum
    (fun p : n × n ↦ S p.1 i₀ * S p.2 i₀) (i₀, i₀)

/-- **Cross lag-moment Kronecker resolvent identity**:
whenever `∑_{j ≥ 0} (b • (F ⊗ₖ F))^j` is entrywise summable,
`∑_{j ≥ 0} b^{j+1} (x_{j+1} y_{j+1}) = b s_e ((1 - b • (F ⊗ₖ F))⁻¹ ((F S) e₀ ⊗ G)) (i₀, i₀)`. -/
theorem tsum_lagCovariance_mul_noiseLagMoment_eq_kronecker_inv
    {F S : Matrix n n ℝ} {G : n → ℝ} {b s_e : ℝ} (i₀ : n)
    (hsum : ∀ p q : n × n, Summable (fun j : ℕ ↦ ((b • (F ⊗ₖ F)) ^ j) p q)) :
    (∑' j : ℕ, b ^ (j + 1) *
        (lagCovariance F S i₀ (j + 1) * noiseLagMoment F G i₀ s_e (j + 1))) =
      b * s_e * (((1 - b • (F ⊗ₖ F))⁻¹).mulVec
        (fun p : n × n ↦ (F * S) p.1 i₀ * G p.2)) (i₀, i₀) := by
  have hS :=
    (hasSum_pow_mulVec_inv_of_summable hsum
      (fun p : n × n ↦ (F * S) p.1 i₀ * G p.2) (i₀, i₀)).mul_left (b * s_e)
  refine (hS.congr_fun fun j ↦ ?_).tsum_eq
  rw [lagCovariance_mul_noiseLagMoment_succ_eq_kronecker, pow_succ]
  ring

/-- **Shifted cross lag-moment Kronecker resolvent identity**:
whenever `∑_{j ≥ 0} (b • (F ⊗ₖ F))^j` is entrywise summable,
`∑_{j ≥ 0} b^{j+1} (x_{j+2} y_{j+2}) =
b s_e (((1 - b • (F ⊗ₖ F))⁻¹ * (F ⊗ₖ F)) ((F S) e₀ ⊗ G)) (i₀, i₀)`. -/
theorem tsum_lagCovariance_mul_noiseLagMoment_add_two_eq_kronecker_inv
    {F S : Matrix n n ℝ} {G : n → ℝ} {b s_e : ℝ} (i₀ : n)
    (hsum : ∀ p q : n × n, Summable (fun j : ℕ ↦ ((b • (F ⊗ₖ F)) ^ j) p q)) :
    (∑' j : ℕ, b ^ (j + 1) *
        (lagCovariance F S i₀ (j + 2) * noiseLagMoment F G i₀ s_e (j + 2))) =
      b * s_e * (((1 - b • (F ⊗ₖ F))⁻¹ * (F ⊗ₖ F)).mulVec
        (fun p : n × n ↦ (F * S) p.1 i₀ * G p.2)) (i₀, i₀) := by
  have hS :=
    (hasSum_pow_succ_mulVec_inv_of_summable hsum
      (fun p : n × n ↦ (F * S) p.1 i₀ * G p.2) (i₀, i₀)).mul_left (b * s_e)
  refine (hS.congr_fun fun j ↦ ?_).tsum_eq
  rw [lagCovariance_mul_noiseLagMoment_add_two_eq_kronecker, pow_succ]
  ring

end ResolventLagIdentities

/-! ### 3. Gaussian Isserlis Derivations of Lag-`j` LSTD(`λ`) and GAE(`λ`) Terms -/

section GaussianLambdaMoments

private lemma integral_add_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f₁ f₂ f₃ f₄ : Ω → ℝ}
    (h₁ : Integrable f₁ P) (h₂ : Integrable f₂ P) (h₃ : Integrable f₃ P) (h₄ : Integrable f₄ P) :
    (∫ ω, (((f₁ ω + f₂ ω) + f₃ ω) + f₄ ω) ∂P) =
      (((∫ ω, f₁ ω ∂P) + ∫ ω, f₂ ω ∂P) + ∫ ω, f₃ ω ∂P) + ∫ ω, f₄ ω ∂P := by
  have h12 : Integrable (fun ω ↦ f₁ ω + f₂ ω) P := h₁.add h₂
  have h123 : Integrable (fun ω ↦ (f₁ ω + f₂ ω) + f₃ ω) P := h12.add h₃
  rw [integral_add h123 h₄, integral_add h12 h₃, integral_add h₁ h₂]

private lemma integral_add_seven {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : Ω → ℝ}
    (h₁ : Integrable f₁ P) (h₂ : Integrable f₂ P) (h₃ : Integrable f₃ P)
    (h₄ : Integrable f₄ P) (h₅ : Integrable f₅ P) (h₆ : Integrable f₆ P)
    (h₇ : Integrable f₇ P) :
    (∫ ω, ((((((f₁ ω + f₂ ω) + f₃ ω) + f₄ ω) + f₅ ω) + f₆ ω) + f₇ ω) ∂P) =
      ((((((∫ ω, f₁ ω ∂P) + ∫ ω, f₂ ω ∂P) + ∫ ω, f₃ ω ∂P) + ∫ ω, f₄ ω ∂P) +
        ∫ ω, f₅ ω ∂P) + ∫ ω, f₆ ω ∂P) + ∫ ω, f₇ ω ∂P := by
  have h12 : Integrable (fun ω ↦ f₁ ω + f₂ ω) P := h₁.add h₂
  have h123 : Integrable (fun ω ↦ (f₁ ω + f₂ ω) + f₃ ω) P := h12.add h₃
  have h1234 : Integrable (fun ω ↦ ((f₁ ω + f₂ ω) + f₃ ω) + f₄ ω) P := h123.add h₄
  have h12345 : Integrable (fun ω ↦ (((f₁ ω + f₂ ω) + f₃ ω) + f₄ ω) + f₅ ω) P := h1234.add h₅
  have h123456 : Integrable (fun ω ↦ ((((f₁ ω + f₂ ω) + f₃ ω) + f₄ ω) + f₅ ω) + f₆ ω) P :=
    h12345.add h₆
  rw [integral_add h123456 h₇, integral_add h12345 h₆, integral_add h1234 h₅,
    integral_add h123 h₄, integral_add h12 h₃, integral_add h₁ h₂]

private lemma gaussian_integrable_centered_sq {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℝ} {S : Matrix ι ι ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P) (i : ι) :
    Integrable (fun ω ↦ (X i ω) ^ 2 - S i i) P :=
  (gaussian_integrable_sq hX i).sub (integrable_const (S i i))

private lemma gaussian_integral_centered_sq_eq_zero {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℝ}
    {S : Matrix ι ι ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) (i : ι) :
    (∫ ω, ((X i ω) ^ 2 - S i i) ∂P) = 0 := by
  rw [integral_sub (gaussian_integrable_sq hX i) (integrable_const (S i i)),
    gaussian_integral_sq_eq hX hS i, integral_const, smul_eq_mul]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul, sub_self]

private lemma gaussian_integrable_centered_sq_mul_centered_sq {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℝ}
    {S : Matrix ι ι ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P) (i j : ι) :
    Integrable (fun ω ↦ ((X i ω) ^ 2 - S i i) * ((X j ω) ^ 2 - S j j)) P := by
  have hfun : (fun ω ↦ ((X i ω) ^ 2 - S i i) * ((X j ω) ^ 2 - S j j)) =
      fun ω ↦ (((X i ω * X i ω * X j ω * X j ω - S j j * (X i ω) ^ 2) -
        S i i * (X j ω) ^ 2) + S i i * S j j) := by
    ext ω; ring
  rw [hfun]
  exact (((gaussian_integrable_mul_four hX i i j j).sub
    ((gaussian_integrable_sq hX i).const_mul (S j j))).sub
    ((gaussian_integrable_sq hX j).const_mul (S i i))).add (integrable_const _)

private lemma gaussian_integrable_centered_sq_mul_coord {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℝ} {S : Matrix ι ι ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P) (i j : ι) :
    Integrable (fun ω ↦ ((X i ω) ^ 2 - S i i) * X j ω) P := by
  have hfun : (fun ω ↦ ((X i ω) ^ 2 - S i i) * X j ω) =
      fun ω ↦ X i ω * X i ω * X j ω - S i i * X j ω := by
    ext ω; ring
  rw [hfun]
  exact (gaussian_integrable_mul_three hX i i j).sub
    ((gaussian_integrable_coord hX j).const_mul (S i i))

private lemma gaussian_integral_centered_sq_mul_coord_eq_zero {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℝ} {S : Matrix ι ι ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) (i j : ι) :
    (∫ ω, ((X i ω) ^ 2 - S i i) * X j ω ∂P) = 0 := by
  have hfun : (fun ω ↦ ((X i ω) ^ 2 - S i i) * X j ω) =
      fun ω ↦ X i ω * X i ω * X j ω - S i i * X j ω := by
    ext ω; ring
  rw [hfun, integral_sub (gaussian_integrable_mul_three hX i i j)
      ((gaussian_integrable_coord hX j).const_mul (S i i)),
    integral_const_mul, gaussian_integral_mul_three_eq_zero hX hS i i j,
    gaussian_integral_eq_zero hX hS j]
  ring

private lemma gaussian_integrable_centered_sq_mul_pair {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℝ} {S : Matrix ι ι ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P) (i j k : ι) :
    Integrable (fun ω ↦ ((X i ω) ^ 2 - S i i) * (X j ω * X k ω)) P := by
  have hfun : (fun ω ↦ ((X i ω) ^ 2 - S i i) * (X j ω * X k ω)) =
      fun ω ↦ X i ω * X i ω * X j ω * X k ω - S i i * (X j ω * X k ω) := by
    ext ω; ring
  rw [hfun]
  exact (gaussian_integrable_mul_four hX i i j k).sub
    ((gaussian_integrable_mul hX j k).const_mul (S i i))

private lemma gaussian_integral_centered_sq_mul_pair_eq {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℝ} {S : Matrix ι ι ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) (i j k : ι) :
    (∫ ω, ((X i ω) ^ 2 - S i i) * (X j ω * X k ω) ∂P) = 2 * S i j * S i k := by
  have hfun : (fun ω ↦ ((X i ω) ^ 2 - S i i) * (X j ω * X k ω)) =
      fun ω ↦ X i ω * X i ω * X j ω * X k ω - S i i * (X j ω * X k ω) := by
    ext ω; ring
  rw [hfun, integral_sub (gaussian_integrable_mul_four hX i i j k)
      ((gaussian_integrable_mul hX j k).const_mul (S i i)),
    integral_const_mul, gaussian_integral_mul_four_eq hX hS i i j k,
    gaussian_integral_mul_eq hX hS j k]
  ring

/-- **Lag-`j` LSTD(`λ`) cost moment via Isserlis**:
for a centered jointly Gaussian quadruple `X = (v_{t-j}, v_t, v_{t+1}, η_t)` with positive
semidefinite covariance matrix `S`, variance `S 0 0 = m₂`, and exploration independence
`S 0 3 = 0`, the centered quadratic cost moment evaluates as a Bochner integral to
`2 * h * effectiveCostWeight q r k * (S 0 1)^2`. -/
theorem lstdLambda_lag_cost_integral_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Fin 4 → Ω → ℝ} {S : Matrix (Fin 4) (Fin 4) ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) {m₂ : ℝ} (hstat0 : S 0 0 = m₂) (horth03 : S 0 3 = 0)
    (h q r k : ℝ) :
    (∫ ω, ((X 0 ω) ^ 2 - m₂) * oneStepCost h q r k (X 1 ω) (X 3 ω) ∂P) =
      2 * h * effectiveCostWeight q r k * (S 0 1) ^ 2 := by
  subst hstat0
  set C₀ : ℝ := h * effectiveCostWeight q r k * S 1 1 + h * r * S 3 3
  have hfun : (fun ω ↦ ((X 0 ω) ^ 2 - S 0 0) * oneStepCost h q r k (X 1 ω) (X 3 ω)) =
      fun ω ↦
        (((h * effectiveCostWeight q r k) * (((X 0 ω) ^ 2 - S 0 0) * ((X 1 ω) ^ 2 - S 1 1)) +
          (h * r) * (((X 0 ω) ^ 2 - S 0 0) * ((X 3 ω) ^ 2 - S 3 3))) +
          (-2 * h * r * k) * (((X 0 ω) ^ 2 - S 0 0) * (X 1 ω * X 3 ω))) +
          C₀ * ((X 0 ω) ^ 2 - S 0 0) := by
    ext ω
    rw [oneStepCost_eq_expanded]
    dsimp only [C₀]
    ring
  have hi1 :=
    (gaussian_integrable_centered_sq_mul_centered_sq hX 0 1).const_mul
      (h * effectiveCostWeight q r k)
  have hi2 := (gaussian_integrable_centered_sq_mul_centered_sq hX 0 3).const_mul (h * r)
  have hi3 := (gaussian_integrable_centered_sq_mul_pair hX 0 1 3).const_mul (-2 * h * r * k)
  have hi4 := (gaussian_integrable_centered_sq hX 0).const_mul C₀
  rw [hfun, integral_add_four hi1 hi2 hi3 hi4,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    gaussian_cov_sq_eq_two_mul_sq hX hS 0 1,
    gaussian_cov_sq_eq_two_mul_sq hX hS 0 3,
    gaussian_integral_centered_sq_mul_pair_eq hX hS 0 1 3,
    gaussian_integral_centered_sq_eq_zero hX hS 0,
    horth03]
  ring

/-- **Lag-`j` LSTD(`λ`) centered `v²`-row TD moment via Isserlis**:
for a centered jointly Gaussian quadruple `X = (v_{t-j}, v_t, v_{t+1}, η_t)` with positive
semidefinite covariance matrix `S`, variance `S 0 0 = m₂`, and exploration independence
`S 0 3 = 0`, the lag-`j` centered quadratic TD-error moment evaluates directly as a Bochner
integral to `2 h q̃ (S 0 1)^2 + 2 β θ₂ (S 0 2)^2 - 2 θ₂ (S 0 1)^2` (for every `θ₀, θ₁, θ₂`). -/
theorem lstdLambda_lag_td_integral_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Fin 4 → Ω → ℝ} {S : Matrix (Fin 4) (Fin 4) ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) {m₂ : ℝ} (hstat0 : S 0 0 = m₂) (horth03 : S 0 3 = 0)
    (h q r k β θ₀ θ₁ θ₂ : ℝ) :
    (∫ ω, ((X 0 ω) ^ 2 - m₂) *
        tdError h q r k β θ₀ θ₁ θ₂ (X 1 ω) (X 2 ω) (X 3 ω) ∂P) =
      2 * h * effectiveCostWeight q r k * (S 0 1) ^ 2 +
        2 * β * θ₂ * (S 0 2) ^ 2 - 2 * θ₂ * (S 0 1) ^ 2 := by
  subst hstat0
  set C₀ : ℝ :=
    (h * effectiveCostWeight q r k - θ₂) * S 1 1 +
      h * r * S 3 3 + β * θ₂ * S 2 2 + (β - 1) * θ₀
  have hfun : (fun ω ↦ ((X 0 ω) ^ 2 - S 0 0) *
        tdError h q r k β θ₀ θ₁ θ₂ (X 1 ω) (X 2 ω) (X 3 ω)) =
      fun ω ↦
        ((((((h * effectiveCostWeight q r k - θ₂) *
            (((X 0 ω) ^ 2 - S 0 0) * ((X 1 ω) ^ 2 - S 1 1)) +
          (h * r) * (((X 0 ω) ^ 2 - S 0 0) * ((X 3 ω) ^ 2 - S 3 3))) +
          (β * θ₂) * (((X 0 ω) ^ 2 - S 0 0) * ((X 2 ω) ^ 2 - S 2 2))) +
          (-2 * h * r * k) * (((X 0 ω) ^ 2 - S 0 0) * (X 1 ω * X 3 ω))) +
          (β * θ₁) * (((X 0 ω) ^ 2 - S 0 0) * X 2 ω)) +
          (-θ₁) * (((X 0 ω) ^ 2 - S 0 0) * X 1 ω)) +
          C₀ * ((X 0 ω) ^ 2 - S 0 0) := by
    ext ω
    rw [tdError_eq_expanded]
    dsimp only [C₀]
    ring
  have hi1 := (gaussian_integrable_centered_sq_mul_centered_sq hX 0 1).const_mul
    (h * effectiveCostWeight q r k - θ₂)
  have hi2 := (gaussian_integrable_centered_sq_mul_centered_sq hX 0 3).const_mul (h * r)
  have hi3 := (gaussian_integrable_centered_sq_mul_centered_sq hX 0 2).const_mul (β * θ₂)
  have hi4 := (gaussian_integrable_centered_sq_mul_pair hX 0 1 3).const_mul (-2 * h * r * k)
  have hi5 := (gaussian_integrable_centered_sq_mul_coord hX 0 2).const_mul (β * θ₁)
  have hi6 := (gaussian_integrable_centered_sq_mul_coord hX 0 1).const_mul (-θ₁)
  have hi7 := (gaussian_integrable_centered_sq hX 0).const_mul C₀
  rw [hfun, integral_add_seven hi1 hi2 hi3 hi4 hi5 hi6 hi7,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul,
    gaussian_cov_sq_eq_two_mul_sq hX hS 0 1,
    gaussian_cov_sq_eq_two_mul_sq hX hS 0 3,
    gaussian_cov_sq_eq_two_mul_sq hX hS 0 2,
    gaussian_integral_centered_sq_mul_pair_eq hX hS 0 1 3,
    gaussian_integral_centered_sq_mul_coord_eq_zero hX hS 0 2,
    gaussian_integral_centered_sq_mul_coord_eq_zero hX hS 0 1,
    gaussian_integral_centered_sq_eq_zero hX hS 0,
    horth03]
  ring

/-- **Lag-`j` LSTD(`λ`) linear `v_{t-j}`-row moment via odd-moment parity**:
for a centered jointly Gaussian quadruple `X = (v_{t-j}, v_t, v_{t+1}, η_t)` with positive
semidefinite covariance matrix `S`, all odd moments vanish in `∫ v_{t-j} δ_t ∂P`, leaving
`-(S 0 1 - β S 0 2) θ₁`. -/
theorem lstdLambda_lag_firstOrder_integral_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin 4 → Ω → ℝ} {S : Matrix (Fin 4) (Fin 4) ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) (h q r k β θ₀ θ₁ θ₂ : ℝ) :
    (∫ ω, X 0 ω * tdError h q r k β θ₀ θ₁ θ₂ (X 1 ω) (X 2 ω) (X 3 ω) ∂P) =
      -(S 0 1 - β * S 0 2) * θ₁ := by
  have hfun : (fun ω ↦ X 0 ω * tdError h q r k β θ₀ θ₁ θ₂ (X 1 ω) (X 2 ω) (X 3 ω)) =
      fun ω ↦
        ((((((h * effectiveCostWeight q r k - θ₂) * (X 0 ω * X 1 ω * X 1 ω) +
          (-2 * h * r * k) * (X 0 ω * X 1 ω * X 3 ω)) +
          (h * r) * (X 0 ω * X 3 ω * X 3 ω)) +
          (β * θ₂) * (X 0 ω * X 2 ω * X 2 ω)) +
          (β * θ₁) * (X 0 ω * X 2 ω)) +
          (-θ₁) * (X 0 ω * X 1 ω)) +
          ((β - 1) * θ₀) * X 0 ω := by
    ext ω
    rw [tdError_eq_expanded]
    ring
  have hi1 :=
    (gaussian_integrable_mul_three hX 0 1 1).const_mul (h * effectiveCostWeight q r k - θ₂)
  have hi2 := (gaussian_integrable_mul_three hX 0 1 3).const_mul (-2 * h * r * k)
  have hi3 := (gaussian_integrable_mul_three hX 0 3 3).const_mul (h * r)
  have hi4 := (gaussian_integrable_mul_three hX 0 2 2).const_mul (β * θ₂)
  have hi5 := (gaussian_integrable_mul hX 0 2).const_mul (β * θ₁)
  have hi6 := (gaussian_integrable_mul hX 0 1).const_mul (-θ₁)
  have hi7 := (gaussian_integrable_coord hX 0).const_mul ((β - 1) * θ₀)
  rw [hfun, integral_add_seven hi1 hi2 hi3 hi4 hi5 hi6 hi7,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul,
    gaussian_integral_mul_three_eq_zero hX hS 0 1 1,
    gaussian_integral_mul_three_eq_zero hX hS 0 1 3,
    gaussian_integral_mul_three_eq_zero hX hS 0 3 3,
    gaussian_integral_mul_three_eq_zero hX hS 0 2 2,
    gaussian_integral_mul_eq hX hS 0 2,
    gaussian_integral_mul_eq hX hS 0 1,
    gaussian_integral_eq_zero hX hS 0]
  ring

/-- At `θ₁ = 0`, the lag-`j` linear row `∫ v_{t-j} δ_t ∂P` of the LSTD(`λ`) normal equation
vanishes identically by centered Gaussian odd-moment parity. -/
theorem lstdLambda_lag_firstOrder_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin 4 → Ω → ℝ} {S : Matrix (Fin 4) (Fin 4) ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) (h q r k β θ₀ θ₂ : ℝ) :
    (∫ ω, X 0 ω * tdError h q r k β θ₀ 0 θ₂ (X 1 ω) (X 2 ω) (X 3 ω) ∂P) = 0 := by
  rw [lstdLambda_lag_firstOrder_integral_eq hX hS h q r k β θ₀ 0 θ₂, mul_zero]

/-- **Lag-`j` (`j ≥ 1`) GAE(`λ`) actor-update tail moment via Isserlis**:
for a centered jointly Gaussian 5-tuple `X = (v_t, η_t, v_{t+j}, v_{t+j+1}, η_{t+j})` with
positive semidefinite covariance matrix `S`, current-step exploration orthogonality `S 0 1 = 0`,
and future-noise independence `S 0 4 = 0`, `S 1 4 = 0`, the Bochner integral of the score-weighted
lag-`j` TD error evaluates directly to
`-(S 1 1)⁻¹ * (2 h q̃ (S 0 2 * S 1 2) + θ₂ (2 β (S 0 3 * S 1 3) - 2 (S 0 2 * S 1 2)))`
(independently of `θ₀` and `θ₁`). -/
theorem gaeLambda_tail_integral_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin 5 → Ω → ℝ} {S : Matrix (Fin 5) (Fin 5) ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) (horth01 : S 0 1 = 0) (horth04 : S 0 4 = 0) (horth14 : S 1 4 = 0)
    (h q r k β θ₀ θ₁ θ₂ : ℝ) :
    (∫ ω, policyScore k (X 0 ω) (linearPolicy k (X 0 ω) (X 1 ω)) (S 1 1) *
        tdError h q r k β θ₀ θ₁ θ₂ (X 2 ω) (X 3 ω) (X 4 ω) ∂P) =
      -(S 1 1)⁻¹ *
        (2 * h * effectiveCostWeight q r k * (S 0 2 * S 1 2) +
          θ₂ * (2 * β * (S 0 3 * S 1 3) - 2 * (S 0 2 * S 1 2))) := by
  have hfun : (fun ω ↦ policyScore k (X 0 ω) (linearPolicy k (X 0 ω) (X 1 ω)) (S 1 1) *
        tdError h q r k β θ₀ θ₁ θ₂ (X 2 ω) (X 3 ω) (X 4 ω)) =
      fun ω ↦ -(S 1 1)⁻¹ *
        (((((((h * effectiveCostWeight q r k - θ₂) * (X 0 ω * X 1 ω * X 2 ω * X 2 ω) +
          (-2 * h * r * k) * (X 0 ω * X 1 ω * X 2 ω * X 4 ω)) +
          (h * r) * (X 0 ω * X 1 ω * X 4 ω * X 4 ω)) +
          (β * θ₂) * (X 0 ω * X 1 ω * X 3 ω * X 3 ω)) +
          (β * θ₁) * (X 0 ω * X 1 ω * X 3 ω)) +
          (-θ₁) * (X 0 ω * X 1 ω * X 2 ω)) +
          ((β - 1) * θ₀) * (X 0 ω * X 1 ω)) := by
    ext ω
    rw [policyScore_linearPolicy, tdError_eq_expanded]
    ring
  have hi1 :=
    (gaussian_integrable_mul_four hX 0 1 2 2).const_mul (h * effectiveCostWeight q r k - θ₂)
  have hi2 := (gaussian_integrable_mul_four hX 0 1 2 4).const_mul (-2 * h * r * k)
  have hi3 := (gaussian_integrable_mul_four hX 0 1 4 4).const_mul (h * r)
  have hi4 := (gaussian_integrable_mul_four hX 0 1 3 3).const_mul (β * θ₂)
  have hi5 := (gaussian_integrable_mul_three hX 0 1 3).const_mul (β * θ₁)
  have hi6 := (gaussian_integrable_mul_three hX 0 1 2).const_mul (-θ₁)
  have hi7 := (gaussian_integrable_mul hX 0 1).const_mul ((β - 1) * θ₀)
  rw [hfun, integral_const_mul, integral_add_seven hi1 hi2 hi3 hi4 hi5 hi6 hi7,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul,
    gaussian_integral_mul_four_eq hX hS 0 1 2 2,
    gaussian_integral_mul_four_eq hX hS 0 1 2 4,
    gaussian_integral_mul_four_eq hX hS 0 1 4 4,
    gaussian_integral_mul_four_eq hX hS 0 1 3 3,
    gaussian_integral_mul_three_eq_zero hX hS 0 1 3,
    gaussian_integral_mul_three_eq_zero hX hS 0 1 2,
    gaussian_integral_mul_eq hX hS 0 1,
    horth01, horth04, horth14]
  ring

end GaussianLambdaMoments

/-! ### 4. Closed-Form LSTD(`λ`) Curvature, Expected GAE(`λ`) Update, and Exact `λ = 0` Reduction -/

/-- LSTD(`λ`) critic curvature coefficient `θ₂(λ)`, defined in terms of the lag-covariance
sequence `x`. -/
noncomputable def lstdCurvatureLambda (h q_tilde β lam : ℝ) (x : ℕ → ℝ) : ℝ :=
  (h * q_tilde * ∑' j : ℕ, (β * lam) ^ j * (x j) ^ 2) /
    ((∑' j : ℕ, (β * lam) ^ j * (x j) ^ 2) - β * (∑' j : ℕ, (β * lam) ^ j * (x (j + 1)) ^ 2))

/-- Definitional expansion of `lstdCurvatureLambda`. -/
theorem lstdCurvatureLambda_def (h q_tilde β lam : ℝ) (x : ℕ → ℝ) :
    lstdCurvatureLambda h q_tilde β lam x =
      (h * q_tilde * ∑' j : ℕ, (β * lam) ^ j * (x j) ^ 2) /
        ((∑' j : ℕ, (β * lam) ^ j * (x j) ^ 2) -
          β * (∑' j : ℕ, (β * lam) ^ j * (x (j + 1)) ^ 2)) := by rfl

/-- The centered `v^2` row of the LSTD(`λ`) normal equation has unique solution
`θ₂ = lstdCurvatureLambda h q_tilde β lam x` whenever the denominator is nonzero. -/
theorem lstd_centered_normal_eq_iff_eq_lstdCurvatureLambda
    {h q_tilde β lam θ₂ : ℝ} {x : ℕ → ℝ}
    (hden :
      (∑' j : ℕ, (β * lam) ^ j * (x j) ^ 2) -
        β * (∑' j : ℕ, (β * lam) ^ j * (x (j + 1)) ^ 2) ≠ 0) :
    2 * h * q_tilde * (∑' j : ℕ, (β * lam) ^ j * (x j) ^ 2) +
        2 * β * θ₂ * (∑' j : ℕ, (β * lam) ^ j * (x (j + 1)) ^ 2) -
        2 * θ₂ * (∑' j : ℕ, (β * lam) ^ j * (x j) ^ 2) = 0 ↔
      θ₂ = lstdCurvatureLambda h q_tilde β lam x := by
  rw [lstdCurvatureLambda_def]
  set S₀ : ℝ := ∑' j : ℕ, (β * lam) ^ j * (x j) ^ 2
  set S₁ : ℝ := ∑' j : ℕ, (β * lam) ^ j * (x (j + 1)) ^ 2
  have hrew :
      2 * h * q_tilde * S₀ + 2 * β * θ₂ * S₁ - 2 * θ₂ * S₀ =
        2 * (h * q_tilde * S₀ - θ₂ * (S₀ - β * S₁)) := by
    ring
  rw [hrew, mul_eq_zero, or_iff_right two_ne_zero, sub_eq_zero, eq_comm, eq_div_iff hden]

/-- Closed-form algebraic expression for the LSTD(`λ`) critic curvature coefficient `θ₂(λ)` in
terms of the explicit Kronecker resolvent `matrixResolvent (β * lam) (F ⊗ₖ F) =
(1 - (β * lam) • (F ⊗ₖ F))⁻¹`. -/
noncomputable def resolventCurvatureLambda {n : Type*} [Fintype n] [DecidableEq n]
    (h q_tilde β lam : ℝ) (F S : Matrix n n ℝ) (i₀ : n) : ℝ :=
  let R₂ : Matrix (n × n) (n × n) ℝ := matrixResolvent (β * lam) (F ⊗ₖ F)
  let v : n × n → ℝ := fun p ↦ S p.1 i₀ * S p.2 i₀
  let S₀ : ℝ := R₂.mulVec v (i₀, i₀)
  let S₁ : ℝ := (R₂ * (F ⊗ₖ F)).mulVec v (i₀, i₀)
  (h * q_tilde * S₀) / (S₀ - β * S₁)

/-- Definitional expansion of `resolventCurvatureLambda`. -/
theorem resolventCurvatureLambda_def {n : Type*} [Fintype n] [DecidableEq n]
    (h q_tilde β lam : ℝ) (F S : Matrix n n ℝ) (i₀ : n) :
    resolventCurvatureLambda h q_tilde β lam F S i₀ =
      (h * q_tilde *
          ((matrixResolvent (β * lam) (F ⊗ₖ F)).mulVec
            (fun p : n × n ↦ S p.1 i₀ * S p.2 i₀) (i₀, i₀))) /
        (((matrixResolvent (β * lam) (F ⊗ₖ F)).mulVec
            (fun p : n × n ↦ S p.1 i₀ * S p.2 i₀) (i₀, i₀)) -
          β * (((matrixResolvent (β * lam) (F ⊗ₖ F)) * (F ⊗ₖ F)).mulVec
            (fun p : n × n ↦ S p.1 i₀ * S p.2 i₀) (i₀, i₀))) := by rfl

/-- Whenever `∑_{j ≥ 0} ((β * lam) • (F ⊗ₖ F))^j` is entrywise summable, the LSTD(`λ`) curvature
coefficient `lstdCurvatureLambda` evaluates to the explicit Kronecker-resolvent closed form
`resolventCurvatureLambda`. -/
theorem lstdCurvatureLambda_eq_resolventCurvatureLambda
    {n : Type*} [Fintype n] [DecidableEq n]
    (h q_tilde β lam : ℝ) (F S : Matrix n n ℝ) (i₀ : n)
    (hsum : ∀ p q : n × n, Summable (fun j : ℕ ↦ (((β * lam) • (F ⊗ₖ F)) ^ j) p q)) :
    lstdCurvatureLambda h q_tilde β lam (lagCovariance F S i₀) =
      resolventCurvatureLambda h q_tilde β lam F S i₀ := by
  rw [lstdCurvatureLambda_def, resolventCurvatureLambda_def, matrixResolvent_def,
    tsum_lagCovariance_sq_eq_kronecker_inv i₀ hsum,
    tsum_lagCovariance_succ_sq_eq_kronecker_inv i₀ hsum]

/-- Expected GAE(`λ`) actor update `ĝ_λ(k)`, combining the one-step TD(0) term
(`expectedActorUpdate`) with the infinite `λ`-return tail over lag covariances `x` and
exploration-observation cross moments `y`. -/
noncomputable def expectedUpdateLambda (h r k q_tilde β lam s_e : ℝ) (x y : ℕ → ℝ) : ℝ :=
  expectedActorUpdate h r k (x 0) β (lstdCurvatureLambda h q_tilde β lam x) (x 1) (y 1 / s_e) -
    s_e⁻¹ * ∑' j : ℕ, (β * lam) ^ (j + 1) *
      (2 * h * q_tilde * x (j + 1) * y (j + 1) +
        lstdCurvatureLambda h q_tilde β lam x *
          (2 * β * x (j + 2) * y (j + 2) - 2 * x (j + 1) * y (j + 1)))

/-- Definitional expansion of `expectedUpdateLambda`. -/
theorem expectedUpdateLambda_def (h r k q_tilde β lam s_e : ℝ) (x y : ℕ → ℝ) :
    expectedUpdateLambda h r k q_tilde β lam s_e x y =
      expectedActorUpdate h r k (x 0) β (lstdCurvatureLambda h q_tilde β lam x) (x 1) (y 1 / s_e) -
        s_e⁻¹ * ∑' j : ℕ, (β * lam) ^ (j + 1) *
          (2 * h * q_tilde * x (j + 1) * y (j + 1) +
            lstdCurvatureLambda h q_tilde β lam x *
              (2 * β * x (j + 2) * y (j + 2) - 2 * x (j + 1) * y (j + 1))) := by rfl

/-- Closed-form algebraic expression for the expected GAE(`λ`) actor update `ĝ_λ(k)` in terms of
the explicit Kronecker resolvent `matrixResolvent (β * lam) (F ⊗ₖ F) =
(1 - (β * lam) • (F ⊗ₖ F))⁻¹`. -/
noncomputable def resolventExpectedUpdateLambda {n : Type*} [Fintype n] [DecidableEq n]
    (h r k q_tilde β lam : ℝ) (F S : Matrix n n ℝ) (G : n → ℝ) (i₀ : n) : ℝ :=
  let R₂ : Matrix (n × n) (n × n) ℝ := matrixResolvent (β * lam) (F ⊗ₖ F)
  let θ₂ : ℝ := resolventCurvatureLambda h q_tilde β lam F S i₀
  let w : n × n → ℝ := fun p ↦ (F * S) p.1 i₀ * G p.2
  let C₁ : ℝ := R₂.mulVec w (i₀, i₀)
  let C₂ : ℝ := (R₂ * (F ⊗ₖ F)).mulVec w (i₀, i₀)
  expectedActorUpdate h r k (S i₀ i₀) β θ₂ ((F * S) i₀ i₀) (G i₀) -
    (β * lam) * (2 * h * q_tilde * C₁ + θ₂ * (2 * β * C₂ - 2 * C₁))

/-- Definitional expansion of `resolventExpectedUpdateLambda`. -/
theorem resolventExpectedUpdateLambda_def {n : Type*} [Fintype n] [DecidableEq n]
    (h r k q_tilde β lam : ℝ) (F S : Matrix n n ℝ) (G : n → ℝ) (i₀ : n) :
    resolventExpectedUpdateLambda h r k q_tilde β lam F S G i₀ =
      expectedActorUpdate h r k (S i₀ i₀) β
          (resolventCurvatureLambda h q_tilde β lam F S i₀) ((F * S) i₀ i₀) (G i₀) -
        (β * lam) *
          (2 * h * q_tilde *
              ((matrixResolvent (β * lam) (F ⊗ₖ F)).mulVec
                (fun p : n × n ↦ (F * S) p.1 i₀ * G p.2) (i₀, i₀)) +
            resolventCurvatureLambda h q_tilde β lam F S i₀ *
              (2 * β * (((matrixResolvent (β * lam) (F ⊗ₖ F)) * (F ⊗ₖ F)).mulVec
                  (fun p : n × n ↦ (F * S) p.1 i₀ * G p.2) (i₀, i₀)) -
                2 * ((matrixResolvent (β * lam) (F ⊗ₖ F)).mulVec
                  (fun p : n × n ↦ (F * S) p.1 i₀ * G p.2) (i₀, i₀)))) := by rfl

/-- In the stationary Gaussian closed loop with `s_e ≠ 0`, whenever
`∑_{j ≥ 0} ((β * lam) • (F ⊗ₖ F))^j` is entrywise summable, the expected GAE(`λ`) actor update
`expectedUpdateLambda` evaluates to the explicit algebraic Kronecker-resolvent expression
`resolventExpectedUpdateLambda`. -/
theorem expectedUpdateLambda_eq_resolventExpectedUpdateLambda
    {n : Type*} [Fintype n] [DecidableEq n]
    (h r k q_tilde β lam s_e : ℝ) (F S : Matrix n n ℝ) (G : n → ℝ)
    (i₀ : n) (hs : s_e ≠ 0)
    (hsum : ∀ p q : n × n, Summable (fun j : ℕ ↦ (((β * lam) • (F ⊗ₖ F)) ^ j) p q)) :
    expectedUpdateLambda h r k q_tilde β lam s_e
        (lagCovariance F S i₀) (noiseLagMoment F G i₀ s_e) =
      resolventExpectedUpdateLambda h r k q_tilde β lam F S G i₀ := by
  rw [expectedUpdateLambda_def, resolventExpectedUpdateLambda_def,
    lstdCurvatureLambda_eq_resolventCurvatureLambda h q_tilde β lam F S i₀ hsum,
    lagCovariance_zero, lagCovariance_one, noiseLagMoment_one,
    mul_div_cancel_left₀ (G i₀) hs, matrixResolvent_def]
  set R₂ : Matrix (n × n) (n × n) ℝ := (1 - (β * lam) • (F ⊗ₖ F))⁻¹
  set θ₂ : ℝ := resolventCurvatureLambda h q_tilde β lam F S i₀
  set w : n × n → ℝ := fun p ↦ (F * S) p.1 i₀ * G p.2
  have hC₁ :
      HasSum (fun j : ℕ ↦ (β * lam) ^ (j + 1) *
          (lagCovariance F S i₀ (j + 1) * noiseLagMoment F G i₀ s_e (j + 1)))
        ((β * lam) * s_e * R₂.mulVec w (i₀, i₀)) := by
    refine ((hasSum_pow_mulVec_inv_of_summable hsum w (i₀, i₀)).mul_left
      ((β * lam) * s_e)).congr_fun fun j ↦ ?_
    rw [lagCovariance_mul_noiseLagMoment_succ_eq_kronecker, pow_succ]
    ring
  have hC₂ :
      HasSum (fun j : ℕ ↦ (β * lam) ^ (j + 1) *
          (lagCovariance F S i₀ (j + 2) * noiseLagMoment F G i₀ s_e (j + 2)))
        ((β * lam) * s_e * (R₂ * (F ⊗ₖ F)).mulVec w (i₀, i₀)) := by
    refine ((hasSum_pow_succ_mulVec_inv_of_summable hsum w (i₀, i₀)).mul_left
      ((β * lam) * s_e)).congr_fun fun j ↦ ?_
    rw [lagCovariance_mul_noiseLagMoment_add_two_eq_kronecker, pow_succ]
    ring
  have hcomb :
      HasSum (fun j : ℕ ↦ (β * lam) ^ (j + 1) *
          (2 * h * q_tilde * lagCovariance F S i₀ (j + 1) * noiseLagMoment F G i₀ s_e (j + 1) +
            θ₂ * (2 * β * lagCovariance F S i₀ (j + 2) * noiseLagMoment F G i₀ s_e (j + 2) -
              2 * lagCovariance F S i₀ (j + 1) * noiseLagMoment F G i₀ s_e (j + 1))))
        ((2 * h * q_tilde - 2 * θ₂) * ((β * lam) * s_e * R₂.mulVec w (i₀, i₀)) +
          (2 * β * θ₂) * ((β * lam) * s_e * (R₂ * (F ⊗ₖ F)).mulVec w (i₀, i₀))) := by
    refine ((hC₁.mul_left (2 * h * q_tilde - 2 * θ₂)).add
      (hC₂.mul_left (2 * β * θ₂))).congr_fun fun j ↦ ?_
    ring
  rw [hcomb.tsum_eq]
  have hcancel :
      s_e⁻¹ * ((2 * h * q_tilde - 2 * θ₂) * ((β * lam) * s_e * R₂.mulVec w (i₀, i₀)) +
          (2 * β * θ₂) * ((β * lam) * s_e * (R₂ * (F ⊗ₖ F)).mulVec w (i₀, i₀))) =
        (β * lam) * (2 * h * q_tilde * R₂.mulVec w (i₀, i₀) +
          θ₂ * (2 * β * (R₂ * (F ⊗ₖ F)).mulVec w (i₀, i₀) - 2 * R₂.mulVec w (i₀, i₀))) := by
    calc
      s_e⁻¹ * ((2 * h * q_tilde - 2 * θ₂) * ((β * lam) * s_e * R₂.mulVec w (i₀, i₀)) +
          (2 * β * θ₂) * ((β * lam) * s_e * (R₂ * (F ⊗ₖ F)).mulVec w (i₀, i₀)))
        = (s_e⁻¹ * s_e) * ((β * lam) * (2 * h * q_tilde * R₂.mulVec w (i₀, i₀) +
            θ₂ * (2 * β * (R₂ * (F ⊗ₖ F)).mulVec w (i₀, i₀) - 2 * R₂.mulVec w (i₀, i₀)))) := by
          ring
      _ = (β * lam) * (2 * h * q_tilde * R₂.mulVec w (i₀, i₀) +
            θ₂ * (2 * β * (R₂ * (F ⊗ₖ F)).mulVec w (i₀, i₀) - 2 * R₂.mulVec w (i₀, i₀))) := by
          rw [inv_mul_cancel₀ hs, one_mul]
  rw [hcancel]

/-- At `lam = 0`, the LSTD(`λ`) critic curvature coefficient `θ₂(λ)` reduces identically to the
one-step TD(0) curvature `criticCurvature h q_tilde (x 0) β (x 1)`. -/
@[simp]
theorem lstdCurvatureLambda_zero_eq_criticCurvature (h q_tilde β : ℝ) (x : ℕ → ℝ) :
    lstdCurvatureLambda h q_tilde β 0 x = criticCurvature h q_tilde (x 0) β (x 1) := by
  rw [lstdCurvatureLambda_def, criticCurvature_def]
  have h₀ : (∑' j : ℕ, (β * 0) ^ j * (x j) ^ 2) = (x 0) ^ 2 := by
    rw [tsum_eq_single 0]
    · simp
    · intro j hj
      simp [zero_pow hj]
  have h₁ : (∑' j : ℕ, (β * 0) ^ j * (x (j + 1)) ^ 2) = (x 1) ^ 2 := by
    rw [tsum_eq_single 0]
    · simp
    · intro j hj
      simp [zero_pow hj]
  rw [h₀, h₁]

/-- Expanded form of `lstdCurvatureLambda` at `lam = 0`. -/
theorem lstdCurvatureLambda_zero (h q_tilde β : ℝ) (x : ℕ → ℝ) :
    lstdCurvatureLambda h q_tilde β 0 x =
      h * q_tilde * (x 0) ^ 2 / ((x 0) ^ 2 - β * (x 1) ^ 2) := by
  rw [lstdCurvatureLambda_zero_eq_criticCurvature, criticCurvature_def]

/-- At `lam = 0`, the expected GAE(`λ`) actor update `ĝ_λ(k)` reduces identically to the one-step
TD(0) expected update `expectedActorUpdate` evaluated at `criticCurvature`. -/
@[simp]
theorem expectedUpdateLambda_zero_eq_expectedActorUpdate
    (h r k q_tilde β s_e : ℝ) (x y : ℕ → ℝ) :
    expectedUpdateLambda h r k q_tilde β 0 s_e x y =
      expectedActorUpdate h r k (x 0) β
        (criticCurvature h q_tilde (x 0) β (x 1)) (x 1) (y 1 / s_e) := by
  rw [expectedUpdateLambda_def, lstdCurvatureLambda_zero_eq_criticCurvature]
  have htail :
      (∑' j : ℕ, (β * 0) ^ (j + 1) *
        (2 * h * q_tilde * x (j + 1) * y (j + 1) +
          criticCurvature h q_tilde (x 0) β (x 1) *
            (2 * β * x (j + 2) * y (j + 2) - 2 * x (j + 1) * y (j + 1)))) = 0 := by
    simp
  rw [htail, mul_zero, sub_zero]

/-- Expanded form of `expectedUpdateLambda` at `lam = 0`. -/
theorem expectedUpdateLambda_zero (h r k q_tilde β s_e : ℝ) (x y : ℕ → ℝ) :
    expectedUpdateLambda h r k q_tilde β 0 s_e x y =
      2 * h * r * k * x 0 -
        2 * β * (h * q_tilde * (x 0) ^ 2 / ((x 0) ^ 2 - β * (x 1) ^ 2)) * x 1 * (y 1 / s_e) := by
  rw [expectedUpdateLambda_zero_eq_expectedActorUpdate, expectedActorUpdate_def,
    criticCurvature_def]

/-- At `lam = 0`, the Kronecker-resolvent curvature `resolventCurvatureLambda` reduces identically
to `criticCurvature` evaluated at `(S i₀ i₀, (F * S) i₀ i₀)`. -/
@[simp]
theorem resolventCurvatureLambda_zero_eq_criticCurvature
    {n : Type*} [Fintype n] [DecidableEq n]
    (h q_tilde β : ℝ) (F S : Matrix n n ℝ) (i₀ : n) :
    resolventCurvatureLambda h q_tilde β 0 F S i₀ =
      criticCurvature h q_tilde (S i₀ i₀) β ((F * S) i₀ i₀) := by
  rw [resolventCurvatureLambda_def, criticCurvature_def, mul_zero, matrixResolvent_zero,
    Matrix.one_mulVec, Matrix.one_mul,
    kronecker_mulVec_tensor F F (fun k ↦ S k i₀) (fun k ↦ S k i₀) i₀ i₀]
  have hmul : F.mulVec (fun k ↦ S k i₀) i₀ = (F * S) i₀ i₀ := rfl
  rw [hmul, sq, sq]

/-- At `lam = 0`, the Kronecker-resolvent expected update `resolventExpectedUpdateLambda` reduces
identically to `expectedActorUpdate` evaluated at `criticCurvature`. -/
@[simp]
theorem resolventExpectedUpdateLambda_zero_eq_expectedActorUpdate
    {n : Type*} [Fintype n] [DecidableEq n]
    (h r k q_tilde β : ℝ) (F S : Matrix n n ℝ) (G : n → ℝ) (i₀ : n) :
    resolventExpectedUpdateLambda h r k q_tilde β 0 F S G i₀ =
      expectedActorUpdate h r k (S i₀ i₀) β
        (criticCurvature h q_tilde (S i₀ i₀) β ((F * S) i₀ i₀)) ((F * S) i₀ i₀) (G i₀) := by
  rw [resolventExpectedUpdateLambda_def, resolventCurvatureLambda_zero_eq_criticCurvature,
    mul_zero, zero_mul, sub_zero]

/-! ### 5. Concrete Contractive Coupled `2 × 2` Non-Vacuity Witness -/

section ConcreteWitness

private noncomputable def witnessF : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / 2, 1 / 4;
     0,     1 / 4]

private noncomputable def witnessS : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1,     1 / 4;
     1 / 4, 1]

private noncomputable def witnessG : Fin 2 → ℝ := ![1 / 2, 1 / 4]

private lemma witnessF_pow (j : ℕ) :
    witnessF ^ j =
      !![(1 / 2 : ℝ) ^ j, (1 / 2 : ℝ) ^ j - (1 / 4 : ℝ) ^ j;
         0,               (1 / 4 : ℝ) ^ j] := by
  induction j with
  | zero =>
    ext i k
    fin_cases i <;> fin_cases k <;> simp
  | succ j ih =>
    rw [pow_succ, ih]
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [witnessF, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
    ring

private lemma witnessF_pow_nonneg (j : ℕ) (i k : Fin 2) :
    0 ≤ (witnessF ^ j) i k := by
  rw [witnessF_pow]
  fin_cases i <;> fin_cases k <;> simp [sub_nonneg]
  simpa using pow_le_pow_left₀ (a := (1 / 4 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) j

private lemma witnessF_pow_le_half_pow (j : ℕ) (i k : Fin 2) :
    (witnessF ^ j) i k ≤ (1 / 2 : ℝ) ^ j := by
  rw [witnessF_pow]
  fin_cases i <;> fin_cases k <;> simp
  simpa using pow_le_pow_left₀ (a := (1 / 4 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) j

private lemma witnessS_posSemidef : witnessS.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessS]
  · intro u
    have hquad :
        star u ⬝ᵥ witnessS.mulVec u =
          (u 0 + (1 / 4 : ℝ) * u 1) ^ 2 + (15 / 16 : ℝ) * (u 1) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, witnessS]
      ring
    rw [hquad]
    positivity

private lemma witnessLyapunov_eq :
    witnessS - witnessF * witnessS * witnessFᵀ =
      !![(5 / 8 : ℝ), 5 / 32; 5 / 32, 15 / 16] := by
  ext i j
  rw [Matrix.sub_apply, Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [witnessS, witnessF, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma witnessLyapunov_posSemidef :
    (witnessS - witnessF * witnessS * witnessFᵀ).PosSemidef := by
  rw [witnessLyapunov_eq, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro u
    have hquad :
        star u ⬝ᵥ (!![(5 / 8 : ℝ), 5 / 32; 5 / 32, 15 / 16]).mulVec u =
          (5 / 8 : ℝ) * (u 0 + (1 / 4 : ℝ) * u 1) ^ 2 + (115 / 128 : ℝ) * (u 1) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hquad]
    positivity

private lemma witnessF_summable {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ∀ i k : Fin 2, Summable (fun j : ℕ ↦ ((b • witnessF) ^ j) i k) := by
  intro i k
  have hgeom : Summable (fun j : ℕ ↦ (b * (1 / 2 : ℝ)) ^ j) :=
    summable_geometric_of_lt_one (by positivity) (by linarith)
  refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_) hgeom
  · rw [smul_pow, Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (pow_nonneg hb0 j) (witnessF_pow_nonneg j i k)
  · rw [smul_pow, Matrix.smul_apply, smul_eq_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left (witnessF_pow_le_half_pow j i k) (pow_nonneg hb0 j)

private lemma witnessF_kronecker_summable {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ∀ p q : Fin 2 × Fin 2, Summable (fun j : ℕ ↦ ((b • (witnessF ⊗ₖ witnessF)) ^ j) p q) := by
  intro p q
  have hgeom : Summable (fun j : ℕ ↦ (b * (1 / 4 : ℝ)) ^ j) :=
    summable_geometric_of_lt_one (by positivity) (by linarith)
  refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_) hgeom
  · rw [smul_pow, kronecker_pow_eq, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply]
    exact mul_nonneg (pow_nonneg hb0 j)
      (mul_nonneg (witnessF_pow_nonneg j p.1 q.1) (witnessF_pow_nonneg j p.2 q.2))
  · rw [smul_pow, kronecker_pow_eq, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply]
    have h1 := witnessF_pow_le_half_pow j p.1 q.1
    have h2 := witnessF_pow_le_half_pow j p.2 q.2
    have hprod : (witnessF ^ j) p.1 q.1 * (witnessF ^ j) p.2 q.2 ≤ (1 / 4 : ℝ) ^ j := by
      have hmul := mul_le_mul h1 h2 (witnessF_pow_nonneg j p.2 q.2) (by positivity)
      have hpow : (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j = (1 / 4 : ℝ) ^ j := by
        rw [← mul_pow]; norm_num
      linarith
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hprod (pow_nonneg hb0 j)

private lemma witness_lagCovariance_eq (j : ℕ) :
    lagCovariance witnessF witnessS 0 j =
      (5 / 4 : ℝ) * (1 / 2 : ℝ) ^ j - (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ j := by
  rw [lagCovariance_def, witnessF_pow]
  simp [Matrix.mul_apply, Fin.sum_univ_two, witnessS]
  ring

private lemma witness_lagCovariance_sq_ge_succ_sq (j : ℕ) :
    (lagCovariance witnessF witnessS 0 (j + 1)) ^ 2 ≤
      (lagCovariance witnessF witnessS 0 j) ^ 2 := by
  rw [witness_lagCovariance_eq j, witness_lagCovariance_eq (j + 1)]
  have h4le2 : (1 / 4 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ j :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) j
  have h2pos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j := by positivity
  have h4pos : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ j := by positivity
  have hsucc_nonneg :
      0 ≤ (5 / 4 : ℝ) * (1 / 2 : ℝ) ^ (j + 1) - (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (j + 1) := by
    rw [pow_succ, pow_succ]
    linarith
  have hle :
      (5 / 4 : ℝ) * (1 / 2 : ℝ) ^ (j + 1) - (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (j + 1) ≤
        (5 / 4 : ℝ) * (1 / 2 : ℝ) ^ j - (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ j := by
    rw [pow_succ, pow_succ]
    linarith
  nlinarith

private lemma witness_lstd_denom_pos {β lam : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    0 < (∑' j : ℕ, (β * lam) ^ j * (lagCovariance witnessF witnessS 0 j) ^ 2) -
      β * (∑' j : ℕ, (β * lam) ^ j * (lagCovariance witnessF witnessS 0 (j + 1)) ^ 2) := by
  have hb0 : 0 ≤ β * lam := mul_nonneg hβ0 hlam0
  have hb1 : β * lam ≤ 1 := by nlinarith
  have hsumK := witnessF_kronecker_summable hb0 hb1
  have hs₀ : Summable (fun j : ℕ ↦ (β * lam) ^ j * (lagCovariance witnessF witnessS 0 j) ^ 2) := by
    simp_rw [lagCovariance_sq_eq_kronecker]
    exact (hasSum_pow_mulVec_inv_of_summable hsumK
      (fun p : Fin 2 × Fin 2 ↦ witnessS p.1 0 * witnessS p.2 0) (0, 0)).summable
  have hs₁ :
      Summable (fun j : ℕ ↦ (β * lam) ^ j * (lagCovariance witnessF witnessS 0 (j + 1)) ^ 2) := by
    simp_rw [lagCovariance_sq_eq_kronecker]
    exact (hasSum_pow_succ_mulVec_inv_of_summable hsumK
      (fun p : Fin 2 × Fin 2 ↦ witnessS p.1 0 * witnessS p.2 0) (0, 0)).summable
  have hsub :
      (∑' j : ℕ, (β * lam) ^ j * (lagCovariance witnessF witnessS 0 j) ^ 2) -
          β * (∑' j : ℕ, (β * lam) ^ j * (lagCovariance witnessF witnessS 0 (j + 1)) ^ 2) =
        ∑' j : ℕ, ((β * lam) ^ j * (lagCovariance witnessF witnessS 0 j) ^ 2 -
          β * ((β * lam) ^ j * (lagCovariance witnessF witnessS 0 (j + 1)) ^ 2)) := by
    rw [← tsum_mul_left, ← hs₀.tsum_sub (hs₁.mul_left β)]
  rw [hsub]
  have hterm_nonneg :
      ∀ j : ℕ, 0 ≤ (β * lam) ^ j * (lagCovariance witnessF witnessS 0 j) ^ 2 -
        β * ((β * lam) ^ j * (lagCovariance witnessF witnessS 0 (j + 1)) ^ 2) := by
    intro j
    have hpow : 0 ≤ (β * lam) ^ j := pow_nonneg hb0 j
    have hsq := witness_lagCovariance_sq_ge_succ_sq j
    have hβle : β * (lagCovariance witnessF witnessS 0 (j + 1)) ^ 2 ≤
        (lagCovariance witnessF witnessS 0 j) ^ 2 := by
      calc
        β * (lagCovariance witnessF witnessS 0 (j + 1)) ^ 2
          ≤ 1 * (lagCovariance witnessF witnessS 0 (j + 1)) ^ 2 :=
            mul_le_mul_of_nonneg_right hβ1 (sq_nonneg _)
        _ = (lagCovariance witnessF witnessS 0 (j + 1)) ^ 2 := one_mul _
        _ ≤ (lagCovariance witnessF witnessS 0 j) ^ 2 := hsq
    have hmul := mul_le_mul_of_nonneg_left hβle hpow
    linarith
  have h0 :
      (175 / 256 : ℝ) ≤
        (β * lam) ^ 0 * (lagCovariance witnessF witnessS 0 0) ^ 2 -
          β * ((β * lam) ^ 0 * (lagCovariance witnessF witnessS 0 1) ^ 2) := by
    rw [pow_zero, one_mul, one_mul, witness_lagCovariance_eq 0, witness_lagCovariance_eq 1]
    norm_num
    nlinarith
  have hle_tsum :
      (β * lam) ^ 0 * (lagCovariance witnessF witnessS 0 0) ^ 2 -
          β * ((β * lam) ^ 0 * (lagCovariance witnessF witnessS 0 1) ^ 2) ≤
        ∑' j : ℕ, ((β * lam) ^ j * (lagCovariance witnessF witnessS 0 j) ^ 2 -
          β * ((β * lam) ^ j * (lagCovariance witnessF witnessS 0 (j + 1)) ^ 2)) :=
    (hs₀.sub (hs₁.mul_left β)).le_tsum 0 (fun j _ ↦ hterm_nonneg j)
  linarith

/-- **Non-vacuity of the contractive `2 × 2` closed-loop resolvent hypotheses**:
the explicit coupled upper-triangular `2 × 2` system with `F = !![1/2, 1/4; 0, 1/4]`, stationary
covariance `S = !![1, 1/4; 1/4, 1]` (solving the discrete Lyapunov inequality `S - F S Fᵀ ≽ 0`),
input vector `G = ![1/2, 1/4]`, and exploration variance `s_e = 1/4` jointly satisfies, for every
`β, lam ∈ [0, 1]` and every `(h, r, k, q_tilde)`:
1. `S.PosSemidef` and `(S - F * S * Fᵀ).PosSemidef`,
2. entrywise summability of both `∑ ((β * lam) • F)^j` and `∑ ((β * lam) • (F ⊗ₖ F))^j`,
3. nonsingularity `(1 - (β * lam) • F).det ≠ 0` and `(1 - (β * lam) • (F ⊗ₖ F)).det ≠ 0`,
4. strict positivity (hence nonvanishing) of the LSTD(`λ`) curvature denominator, and
5. exact equality of `lstdCurvatureLambda` and `expectedUpdateLambda` with their explicit
   Kronecker-resolvent closed forms `resolventCurvatureLambda` and
   `resolventExpectedUpdateLambda`. -/
theorem nonvacuity_bootstrapHorizon_twoDim
    {β lam : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (h r k q_tilde : ℝ) :
    ∃ (F S : Matrix (Fin 2) (Fin 2) ℝ) (G : Fin 2 → ℝ) (s_e : ℝ),
      F 0 1 ≠ 0 ∧
      S.PosSemidef ∧
      (S - F * S * Fᵀ).PosSemidef ∧
      0 < s_e ∧
      (∀ i j : Fin 2, Summable (fun m : ℕ ↦ (((β * lam) • F) ^ m) i j)) ∧
      (∀ p q : Fin 2 × Fin 2, Summable (fun m : ℕ ↦ (((β * lam) • (F ⊗ₖ F)) ^ m) p q)) ∧
      (1 - (β * lam) • F).det ≠ 0 ∧
      (1 - (β * lam) • (F ⊗ₖ F)).det ≠ 0 ∧
      0 < (∑' j : ℕ, (β * lam) ^ j * (lagCovariance F S 0 j) ^ 2) -
        β * (∑' j : ℕ, (β * lam) ^ j * (lagCovariance F S 0 (j + 1)) ^ 2) ∧
      lstdCurvatureLambda h q_tilde β lam (lagCovariance F S 0) =
        resolventCurvatureLambda h q_tilde β lam F S 0 ∧
      expectedUpdateLambda h r k q_tilde β lam s_e
          (lagCovariance F S 0) (noiseLagMoment F G 0 s_e) =
        resolventExpectedUpdateLambda h r k q_tilde β lam F S G 0 := by
  have hb0 : 0 ≤ β * lam := mul_nonneg hβ0 hlam0
  have hb1 : β * lam ≤ 1 := by nlinarith
  have hsumF := witnessF_summable hb0 hb1
  have hsumK := witnessF_kronecker_summable hb0 hb1
  refine ⟨witnessF, witnessS, witnessG, 1 / 4, ?_, witnessS_posSemidef,
    witnessLyapunov_posSemidef, by norm_num, hsumF, hsumK,
    det_one_sub_smul_ne_zero_of_summable hsumF,
    det_one_sub_smul_ne_zero_of_summable hsumK,
    witness_lstd_denom_pos hβ0 hβ1 hlam0 hlam1,
    lstdCurvatureLambda_eq_resolventCurvatureLambda h q_tilde β lam witnessF witnessS 0 hsumK,
    expectedUpdateLambda_eq_resolventExpectedUpdateLambda h r k q_tilde β lam (1 / 4)
      witnessF witnessS witnessG 0 (by norm_num) hsumK⟩
  norm_num [witnessF]

end ConcreteWitness

end Papers.arxiv_2608_07228

end
