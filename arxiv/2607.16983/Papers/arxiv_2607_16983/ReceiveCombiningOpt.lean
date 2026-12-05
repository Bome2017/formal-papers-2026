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

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Receive Combining Vector Optimization for OTA-FL with Imperfect CSI

Formalization of the per-round receive combining vector optimization problem `(P2.1)` at the
multi-antenna parameter server (PS) in over-the-air federated learning (OTA-FL) under imperfect
channel state information (CSI), together with the closed-form optimal combining vector and its
global optimality and uniqueness guarantees.

## Main declarations

* `combiningRoundObj`, `effChannel`, `effNoiseVar`, `combiningRoundObj_eq_eff`,
  `combiningRoundObj_nonneg`, `effNoiseVar_nonneg`, `effNoiseVar_pos_of_pos`:
  per-round MSE objective `(P2.1)`, effective channel vectors `δ_k = μ_k ĥ_k`, effective
  noise-and-CSI regularization scalar `β = ∑ k, ‖μ_k‖² σ_h² + σ_0²`, and their reformulation.
* `rankOneHermitian`, `combiningMatrix`, `combiningRHS`, `dotProduct_rankOneHermitian_mulVec`,
  `isHermitian_combiningMatrix`, `posSemidef_combiningMatrix`, `posDef_combiningMatrix`,
  `isUnit_det_combiningMatrix`:
  rank-one outer products `δ_k δ_kᴴ`, Hermitian positive-(semi)definite system matrix
  `∑ k, δ_k δ_kᴴ + β I_M`, and nonsingularity under `β > 0`.
* `optimalCombiningVec`, `combiningMatrix_mulVec_optimalCombiningVec`:
  closed-form receive combining vector `b* = (∑ k, δ_k δ_kᴴ + β I_M)⁻¹ ∑ k, δ_k` and its
  normal-equation identity.
* `combiningRoundObj_sub_eq`, `theorem3_combiningVec_isMinOn_of_normalEq`,
  `theorem3_combiningVec_isMinOn`, `theorem3_combiningVec_unique`,
  `theorem3_combiningVec_strictMin`:
  exact completing-the-square identity, global optimality (including the `β = 0` normal-equation
  case), strict uniqueness, and strict optimality over non-optimal combining vectors.
* `exists_theorem3_witness`, `exists_theorem3_noiseless_witness`:
  explicit `M = 2, K = 2` complex channel witnesses establishing non-vacuity and strict optimality.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.16983v1`):
* Section II-B, Section III-B, and Section IV-B
  Problem `(P2.1)`: `combiningRoundObj`, `effChannel`, `effNoiseVar`, `combiningRoundObj_eq_eff`.
* Section IV-B, Theorem 3 and Appendix C:
  `rankOneHermitian`, `combiningMatrix`, `combiningRHS`, `dotProduct_rankOneHermitian_mulVec`,
  `isHermitian_combiningMatrix`, `posSemidef_combiningMatrix`, `posDef_combiningMatrix`,
  `isUnit_det_combiningMatrix`, `optimalCombiningVec`,
  `combiningMatrix_mulVec_optimalCombiningVec`, `combiningRoundObj_sub_eq`,
  `theorem3_combiningVec_isMinOn_of_normalEq`, `theorem3_combiningVec_isMinOn`,
  `theorem3_combiningVec_unique`, `theorem3_combiningVec_strictMin`, and
  `exists_theorem3_witness`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped ComplexOrder InnerProductSpace

namespace Papers.arxiv_2607_16983

/-! ### 1. Per-Round Receive Combining Objective -/

section Objective

/-- Per-round mean-squared-error objective for the receive combining vector `b` at the parameter
server: signal misalignment error plus CSI-estimation distortion and receiver thermal noise. -/
def combiningRoundObj {K M : ℕ} (hHat : Fin K → EuclideanSpace ℂ (Fin M))
    (mu : Fin K → ℂ) (sigmaH2 sigma02 : ℝ) (b : EuclideanSpace ℂ (Fin M)) : ℝ :=
  (∑ k : Fin K, ‖⟪b, hHat k⟫_ℂ * mu k - 1‖ ^ 2) +
    (∑ k : Fin K, ‖mu k‖ ^ 2 * sigmaH2 * ‖b‖ ^ 2) + ‖b‖ ^ 2 * sigma02

theorem combiningRoundObj_def {K M : ℕ} (hHat : Fin K → EuclideanSpace ℂ (Fin M))
    (mu : Fin K → ℂ) (sigmaH2 sigma02 : ℝ) :
    combiningRoundObj hHat mu sigmaH2 sigma02 = fun b ↦
      (∑ k : Fin K, ‖⟪b, hHat k⟫_ℂ * mu k - 1‖ ^ 2) +
        (∑ k : Fin K, ‖mu k‖ ^ 2 * sigmaH2 * ‖b‖ ^ 2) + ‖b‖ ^ 2 * sigma02 :=
  rfl

@[simp, grind =]
theorem combiningRoundObj_apply {K M : ℕ} (hHat : Fin K → EuclideanSpace ℂ (Fin M))
    (mu : Fin K → ℂ) (sigmaH2 sigma02 : ℝ) (b : EuclideanSpace ℂ (Fin M)) :
    combiningRoundObj hHat mu sigmaH2 sigma02 b =
      (∑ k : Fin K, ‖⟪b, hHat k⟫_ℂ * mu k - 1‖ ^ 2) +
        (∑ k : Fin K, ‖mu k‖ ^ 2 * sigmaH2 * ‖b‖ ^ 2) + ‖b‖ ^ 2 * sigma02 :=
  rfl

/-- Effective channel vector `δ_k = μ_k • ĥ_k` combining the transmit coefficient `μ_k` and
estimated channel vector `ĥ_k` for device `k`. -/
def effChannel {K M : ℕ} (hHat : Fin K → EuclideanSpace ℂ (Fin M))
    (mu : Fin K → ℂ) (k : Fin K) : EuclideanSpace ℂ (Fin M) :=
  mu k • hHat k

theorem effChannel_def {K M : ℕ} (hHat : Fin K → EuclideanSpace ℂ (Fin M))
    (mu : Fin K → ℂ) :
    effChannel hHat mu = fun k ↦ mu k • hHat k :=
  rfl

@[simp, grind =]
theorem effChannel_apply {K M : ℕ} (hHat : Fin K → EuclideanSpace ℂ (Fin M))
    (mu : Fin K → ℂ) (k : Fin K) :
    effChannel hHat mu k = mu k • hHat k :=
  rfl

/-- Effective regularization scalar `β = ∑ k, ‖μ_k‖² * σ_h² + σ_0²` aggregating imperfect-CSI
variance and receiver noise variance. -/
def effNoiseVar {K : ℕ} (mu : Fin K → ℂ) (sigmaH2 sigma02 : ℝ) : ℝ :=
  (∑ k : Fin K, ‖mu k‖ ^ 2 * sigmaH2) + sigma02

@[simp, grind =]
theorem effNoiseVar_def {K : ℕ} (mu : Fin K → ℂ) (sigmaH2 sigma02 : ℝ) :
    effNoiseVar mu sigmaH2 sigma02 = (∑ k : Fin K, ‖mu k‖ ^ 2 * sigmaH2) + sigma02 :=
  rfl

/-- Nonnegativity of the effective noise-and-CSI variance `β` when `σ_h² ≥ 0` and `σ_0² ≥ 0`. -/
theorem effNoiseVar_nonneg {K : ℕ} (mu : Fin K → ℂ) {sigmaH2 sigma02 : ℝ}
    (hsigmaH2 : 0 ≤ sigmaH2) (hsigma02 : 0 ≤ sigma02) :
    0 ≤ effNoiseVar mu sigmaH2 sigma02 := by
  rw [effNoiseVar_def]
  exact add_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) hsigmaH2) hsigma02

/-- Strict positivity of `β` when `σ_h² ≥ 0` and `σ_0² > 0`. -/
theorem effNoiseVar_pos_of_pos {K : ℕ} (mu : Fin K → ℂ) {sigmaH2 sigma02 : ℝ}
    (hsigmaH2 : 0 ≤ sigmaH2) (hsigma02 : 0 < sigma02) :
    0 < effNoiseVar mu sigmaH2 sigma02 := by
  rw [effNoiseVar_def]
  exact add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) hsigmaH2) hsigma02

/-- Nonnegativity of the per-round receive combining objective when `σ_h² ≥ 0` and `σ_0² ≥ 0`. -/
theorem combiningRoundObj_nonneg {K M : ℕ} (hHat : Fin K → EuclideanSpace ℂ (Fin M))
    (mu : Fin K → ℂ) {sigmaH2 sigma02 : ℝ} (hsigmaH2 : 0 ≤ sigmaH2)
    (hsigma02 : 0 ≤ sigma02) (b : EuclideanSpace ℂ (Fin M)) :
    0 ≤ combiningRoundObj hHat mu sigmaH2 sigma02 b := by
  rw [combiningRoundObj_apply]
  refine add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_) ?_
  · exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg (sq_nonneg _) hsigmaH2) (sq_nonneg _)
  · exact mul_nonneg (sq_nonneg _) hsigma02

/-- Reformulation of the per-round combining objective in terms of the effective channel vectors
`effChannel hHat mu` and effective noise-and-CSI variance `effNoiseVar mu sigmaH2 sigma02`. -/
theorem combiningRoundObj_eq_eff {K M : ℕ} (hHat : Fin K → EuclideanSpace ℂ (Fin M))
    (mu : Fin K → ℂ) (sigmaH2 sigma02 : ℝ) (b : EuclideanSpace ℂ (Fin M)) :
    combiningRoundObj hHat mu sigmaH2 sigma02 b =
      (∑ k : Fin K, ‖⟪b, effChannel hHat mu k⟫_ℂ - 1‖ ^ 2) +
        effNoiseVar mu sigmaH2 sigma02 * ‖b‖ ^ 2 := by
  rw [combiningRoundObj_apply, effNoiseVar_def]
  have h_inner :
      (∑ k : Fin K, ‖⟪b, hHat k⟫_ℂ * mu k - 1‖ ^ 2) =
        ∑ k : Fin K, ‖⟪b, effChannel hHat mu k⟫_ℂ - 1‖ ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [effChannel_apply, inner_smul_right, mul_comm]
  rw [h_inner, ← Finset.sum_mul, mul_comm (‖b‖ ^ 2) sigma02, add_assoc, ← add_mul]

end Objective

/-! ### 2. Hermitian Positive-Definite Matrix and Closed-Form Solution -/

section MatrixAndSolution

/-- Rank-one Hermitian outer product `v * vᴴ` in `Matrix (Fin M) (Fin M) ℂ`. -/
def rankOneHermitian {M : ℕ} (v : EuclideanSpace ℂ (Fin M)) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of (fun i j ↦ v i * star (v j))

theorem rankOneHermitian_def {M : ℕ} (v : EuclideanSpace ℂ (Fin M)) :
    rankOneHermitian v = Matrix.of (fun i j ↦ v i * star (v j)) :=
  rfl

@[simp, grind =]
theorem rankOneHermitian_apply {M : ℕ} (v : EuclideanSpace ℂ (Fin M)) (i j : Fin M) :
    rankOneHermitian v i j = v i * star (v j) :=
  rfl

/-- Hermitian system matrix `∑ k, δ_k * δ_kᴴ + β • I` governing the normal equations for receive
combining vector optimization. -/
def combiningMatrix {K M : ℕ} (delta : Fin K → EuclideanSpace ℂ (Fin M)) (beta : ℝ) :
    Matrix (Fin M) (Fin M) ℂ :=
  (∑ k : Fin K, rankOneHermitian (delta k)) + (beta : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)

theorem combiningMatrix_def {K M : ℕ} (delta : Fin K → EuclideanSpace ℂ (Fin M))
    (beta : ℝ) :
    combiningMatrix delta beta =
      (∑ k : Fin K, rankOneHermitian (delta k)) +
        (beta : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) :=
  rfl

@[simp, grind =]
theorem combiningMatrix_apply {K M : ℕ} (delta : Fin K → EuclideanSpace ℂ (Fin M))
    (beta : ℝ) (i j : Fin M) :
    combiningMatrix delta beta i j =
      (∑ k : Fin K, delta k i * star (delta k j)) + if i = j then (beta : ℂ) else 0 := by
  simp [combiningMatrix, Matrix.sum_apply, Matrix.one_apply]

/-- Right-hand side aggregate effective channel vector `∑ k, δ_k` of the normal equations. -/
def combiningRHS {K M : ℕ} (delta : Fin K → EuclideanSpace ℂ (Fin M)) :
    EuclideanSpace ℂ (Fin M) :=
  ∑ k : Fin K, delta k

theorem combiningRHS_def {K M : ℕ} (delta : Fin K → EuclideanSpace ℂ (Fin M)) :
    combiningRHS delta = ∑ k : Fin K, delta k :=
  rfl

@[simp, grind =]
theorem combiningRHS_apply {K M : ℕ} (delta : Fin K → EuclideanSpace ℂ (Fin M)) (i : Fin M) :
    combiningRHS delta i = ∑ k : Fin K, delta k i := by
  simp [combiningRHS]

private lemma complex_inner_eq_star_mul (a b : ℂ) : ⟪a, b⟫_ℂ = star a * b := by
  rw [RCLike.inner_apply, RCLike.star_def, mul_comm]

private lemma euclideanSpace_inner_eq_sum {M : ℕ} (x y : EuclideanSpace ℂ (Fin M)) :
    ⟪x, y⟫_ℂ = ∑ i : Fin M, star (x i) * y i := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ complex_inner_eq_star_mul (x i) (y i)

private lemma complex_mul_star_self_eq_norm_sq (z : ℂ) :
    z * star z = (‖z‖ ^ 2 : ℂ) := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Quadratic form identity for `rankOneHermitian v`: `xᴴ (v vᴴ) x = ‖⟪x, v⟫_ℂ‖²`. -/
theorem dotProduct_rankOneHermitian_mulVec {M : ℕ} (x v : EuclideanSpace ℂ (Fin M)) :
    star (WithLp.ofLp x) ⬝ᵥ (rankOneHermitian v) *ᵥ (WithLp.ofLp x) =
      (‖⟪x, v⟫_ℂ‖ ^ 2 : ℂ) := by
  simp only [dotProduct, Matrix.mulVec, rankOneHermitian_apply, Pi.star_apply]
  have h_rearrange :
      (∑ i : Fin M, star (x i) * ∑ j : Fin M, v i * star (v j) * x j) =
        (∑ i : Fin M, star (x i) * v i) * ∑ j : Fin M, star (v j) * x j := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have h_conj :
      (∑ j : Fin M, star (v j) * x j) = star (∑ j : Fin M, star (x j) * v j) := by
    rw [star_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [star_mul, star_star, mul_comm]
  rw [h_rearrange, h_conj, ← euclideanSpace_inner_eq_sum, complex_mul_star_self_eq_norm_sq]

/-- Every rank-one outer product `v * vᴴ` is Hermitian. -/
theorem isHermitian_rankOneHermitian {M : ℕ} (v : EuclideanSpace ℂ (Fin M)) :
    (rankOneHermitian v).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, rankOneHermitian_apply, mul_comm]

/-- Every rank-one outer product `v * vᴴ` is positive semidefinite. -/
theorem posSemidef_rankOneHermitian {M : ℕ} (v : EuclideanSpace ℂ (Fin M)) :
    (rankOneHermitian v).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_rankOneHermitian v) fun x ↦ ?_
  have hx := dotProduct_rankOneHermitian_mulVec (WithLp.toLp 2 x) v
  change star x ⬝ᵥ (rankOneHermitian v) *ᵥ x = _ at hx
  rw [hx, ← Complex.ofReal_pow]
  exact Complex.zero_le_real.mpr (sq_nonneg _)

/-- The combining matrix `∑ k, δ_k * δ_kᴴ + β • I` is Hermitian for every real `β`. -/
theorem isHermitian_combiningMatrix {K M : ℕ}
    (delta : Fin K → EuclideanSpace ℂ (Fin M)) (beta : ℝ) :
    (combiningMatrix delta beta).IsHermitian := by
  rw [combiningMatrix_def]
  refine Matrix.IsHermitian.add (isSelfAdjoint_sum Finset.univ fun k _ ↦
    isHermitian_rankOneHermitian (delta k)) ?_
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs with h1 h2 <;> simp_all [eq_comm]

/-- For `β ≥ 0`, the combining matrix `∑ k, δ_k * δ_kᴴ + β • I` is positive semidefinite. -/
theorem posSemidef_combiningMatrix {K M : ℕ}
    (delta : Fin K → EuclideanSpace ℂ (Fin M)) {beta : ℝ} (hbeta : 0 ≤ beta) :
    (combiningMatrix delta beta).PosSemidef := by
  rw [combiningMatrix_def]
  exact (Matrix.posSemidef_sum Finset.univ fun k _ ↦
    posSemidef_rankOneHermitian (delta k)).add
    (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hbeta))

/-- For `β > 0`, the combining matrix `∑ k, δ_k * δ_kᴴ + β • I` is positive definite. -/
theorem posDef_combiningMatrix {K M : ℕ}
    (delta : Fin K → EuclideanSpace ℂ (Fin M)) {beta : ℝ} (hbeta : 0 < beta) :
    (combiningMatrix delta beta).PosDef := by
  rw [combiningMatrix_def]
  exact Matrix.PosDef.posSemidef_add
    (Matrix.posSemidef_sum Finset.univ fun k _ ↦ posSemidef_rankOneHermitian (delta k))
    (Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr hbeta))

/-- For `β > 0`, the determinant of `combiningMatrix delta beta` is a unit in `ℂ`. -/
theorem isUnit_det_combiningMatrix {K M : ℕ}
    (delta : Fin K → EuclideanSpace ℂ (Fin M)) {beta : ℝ} (hbeta : 0 < beta) :
    IsUnit (combiningMatrix delta beta).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (posDef_combiningMatrix delta hbeta).isUnit

/-- Closed-form optimal receive combining vector
`b* = (∑ k, δ_k * δ_kᴴ + β • I)⁻¹ *ᵥ (∑ k, δ_k)`. -/
def optimalCombiningVec {K M : ℕ} (delta : Fin K → EuclideanSpace ℂ (Fin M)) (beta : ℝ) :
    EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 ((combiningMatrix delta beta)⁻¹ *ᵥ WithLp.ofLp (combiningRHS delta))

theorem optimalCombiningVec_def {K M : ℕ}
    (delta : Fin K → EuclideanSpace ℂ (Fin M)) (beta : ℝ) :
    optimalCombiningVec delta beta =
      WithLp.toLp 2 ((combiningMatrix delta beta)⁻¹ *ᵥ WithLp.ofLp (combiningRHS delta)) :=
  rfl

@[simp, grind =]
theorem ofLp_optimalCombiningVec {K M : ℕ}
    (delta : Fin K → EuclideanSpace ℂ (Fin M)) (beta : ℝ) :
    WithLp.ofLp (optimalCombiningVec delta beta) =
      (combiningMatrix delta beta)⁻¹ *ᵥ WithLp.ofLp (combiningRHS delta) :=
  rfl

/-- For `β > 0`, `optimalCombiningVec delta beta` satisfies the linear normal equation
`combiningMatrix delta beta *ᵥ b* = combiningRHS delta`. -/
theorem combiningMatrix_mulVec_optimalCombiningVec {K M : ℕ}
    (delta : Fin K → EuclideanSpace ℂ (Fin M)) {beta : ℝ} (hbeta : 0 < beta) :
    (combiningMatrix delta beta) *ᵥ WithLp.ofLp (optimalCombiningVec delta beta) =
      WithLp.ofLp (combiningRHS delta) := by
  rw [ofLp_optimalCombiningVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_det_combiningMatrix delta hbeta), Matrix.one_mulVec]

end MatrixAndSolution

/-! ### 3. Completing-the-Square Identity, Global Optimality, and Uniqueness -/

section OptimalityAndUniqueness

private lemma complex_norm_add_sq (u v : ℂ) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * (star u * v).re + ‖v‖ ^ 2 := by
  have h := norm_add_sq (𝕜 := ℂ) u v
  rwa [RCLike.re_to_complex, complex_inner_eq_star_mul] at h

private lemma euclideanSpace_norm_add_sq {M : ℕ} (x y : EuclideanSpace ℂ (Fin M)) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (⟪y, x⟫_ℂ).re + ‖y‖ ^ 2 := by
  have h := norm_add_sq (𝕜 := ℂ) x y
  have hre : (⟪x, y⟫_ℂ).re = (⟪y, x⟫_ℂ).re := by
    rw [← inner_conj_symm x y, Complex.conj_re]
  rwa [RCLike.re_to_complex, hre] at h

private lemma sum_star_inner_sub_one_mul_inner {K M : ℕ}
    (delta : Fin K → EuclideanSpace ℂ (Fin M)) (bStar d : EuclideanSpace ℂ (Fin M)) :
    (∑ k : Fin K, star (⟪bStar, delta k⟫_ℂ - 1) * ⟪d, delta k⟫_ℂ) =
      ∑ i : Fin M, star (d i) *
        (((∑ k : Fin K, rankOneHermitian (delta k)) *ᵥ WithLp.ofLp bStar) i -
          (combiningRHS delta) i) := by
  have h_term : ∀ k : Fin K,
      star (⟪bStar, delta k⟫_ℂ - 1) * ⟪d, delta k⟫_ℂ =
        ∑ i : Fin M, star (d i) *
          (((rankOneHermitian (delta k)) *ᵥ WithLp.ofLp bStar) i - delta k i) := by
    intro k
    rw [star_sub, star_one, ← inner_conj_symm bStar (delta k), ← RCLike.star_def, star_star,
      euclideanSpace_inner_eq_sum (delta k) bStar, euclideanSpace_inner_eq_sum d (delta k),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, rankOneHermitian_apply]
    rw [sub_mul, Finset.sum_mul, mul_sub]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    · ring
  simp_rw [h_term]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.sum_mulVec, Finset.sum_apply, combiningRHS_apply]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]

private lemma beta_mul_inner_eq_sum {M : ℕ} (beta : ℝ) (bStar d : EuclideanSpace ℂ (Fin M)) :
    (beta : ℂ) * ⟪d, bStar⟫_ℂ =
      ∑ i : Fin M, star (d i) *
        (((beta : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) *ᵥ WithLp.ofLp bStar) i := by
  rw [euclideanSpace_inner_eq_sum d bStar, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
  ring

private lemma cross_term_re_eq_zero_of_normalEq {K M : ℕ}
    (delta : Fin K → EuclideanSpace ℂ (Fin M)) (beta : ℝ)
    {bStar : EuclideanSpace ℂ (Fin M)}
    (hbStar :
      (combiningMatrix delta beta) *ᵥ WithLp.ofLp bStar =
        WithLp.ofLp (combiningRHS delta))
    (d : EuclideanSpace ℂ (Fin M)) :
    (∑ k : Fin K, 2 * (star (⟪bStar, delta k⟫_ℂ - 1) * ⟪d, delta k⟫_ℂ).re) +
      beta * (2 * (⟪d, bStar⟫_ℂ).re) = 0 := by
  have h_cpx :
      (∑ k : Fin K, star (⟪bStar, delta k⟫_ℂ - 1) * ⟪d, delta k⟫_ℂ) +
        (beta : ℂ) * ⟪d, bStar⟫_ℂ = 0 := by
    rw [sum_star_inner_sub_one_mul_inner, beta_mul_inner_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : ((combiningMatrix delta beta) *ᵥ WithLp.ofLp bStar) i =
        (combiningRHS delta) i :=
      congr_fun hbStar i
    rw [combiningMatrix_def, Matrix.add_mulVec, Pi.add_apply] at hi
    rw [← mul_add, sub_add_eq_add_sub, hi, sub_self, mul_zero]
  have h_re := congr_arg Complex.re h_cpx
  simp only [Complex.add_re, Complex.re_sum, Complex.re_ofReal_mul, Complex.zero_re] at h_re
  rw [← Finset.mul_sum]
  linarith

/-- Exact completing-the-square identity around any normal-equation solution `bStar`:
`combiningRoundObj hHat mu sigmaH2 sigma02 b - combiningRoundObj hHat mu sigmaH2 sigma02 bStar =`
`∑ k, ‖⟪effChannel hHat mu k, b - bStar⟫_ℂ‖² + effNoiseVar mu sigmaH2 sigma02 * ‖b - bStar‖²`. -/
theorem combiningRoundObj_sub_eq {K M : ℕ}
    (hHat : Fin K → EuclideanSpace ℂ (Fin M)) (mu : Fin K → ℂ)
    (sigmaH2 sigma02 : ℝ) (b bStar : EuclideanSpace ℂ (Fin M))
    (hbStar :
      (combiningMatrix (effChannel hHat mu) (effNoiseVar mu sigmaH2 sigma02)) *ᵥ
          WithLp.ofLp bStar =
        WithLp.ofLp (combiningRHS (effChannel hHat mu))) :
    combiningRoundObj hHat mu sigmaH2 sigma02 b -
      combiningRoundObj hHat mu sigmaH2 sigma02 bStar =
      (∑ k : Fin K, ‖⟪effChannel hHat mu k, b - bStar⟫_ℂ‖ ^ 2) +
        effNoiseVar mu sigmaH2 sigma02 * ‖b - bStar‖ ^ 2 := by
  set delta := effChannel hHat mu
  set beta := effNoiseVar mu sigmaH2 sigma02
  set d := b - bStar
  have hb_eq : b = bStar + d := (add_sub_cancel bStar b).symm
  rw [combiningRoundObj_eq_eff, combiningRoundObj_eq_eff, hb_eq]
  have h_sum1 :
      (∑ k : Fin K, ‖⟪bStar + d, delta k⟫_ℂ - 1‖ ^ 2) =
        (∑ k : Fin K, ‖⟪bStar, delta k⟫_ℂ - 1‖ ^ 2) +
          (∑ k : Fin K, 2 * (star (⟪bStar, delta k⟫_ℂ - 1) * ⟪d, delta k⟫_ℂ).re) +
          (∑ k : Fin K, ‖⟪delta k, d⟫_ℂ‖ ^ 2) := by
    have h_each : ∀ k : Fin K,
        ‖⟪bStar + d, delta k⟫_ℂ - 1‖ ^ 2 =
          ‖⟪bStar, delta k⟫_ℂ - 1‖ ^ 2 +
            2 * (star (⟪bStar, delta k⟫_ℂ - 1) * ⟪d, delta k⟫_ℂ).re +
            ‖⟪delta k, d⟫_ℂ‖ ^ 2 := by
      intro k
      have h_lin : ⟪bStar + d, delta k⟫_ℂ - 1 =
          (⟪bStar, delta k⟫_ℂ - 1) + ⟪d, delta k⟫_ℂ := by
        rw [inner_add_left]
        ring
      rw [h_lin, complex_norm_add_sq, norm_inner_symm d (delta k)]
    simp_rw [h_each, Finset.sum_add_distrib]
  have h_norm2 :
      beta * ‖bStar + d‖ ^ 2 =
        beta * ‖bStar‖ ^ 2 + beta * (2 * (⟪d, bStar⟫_ℂ).re) + beta * ‖d‖ ^ 2 := by
    rw [euclideanSpace_norm_add_sq]
    ring
  have h_cross := cross_term_re_eq_zero_of_normalEq delta beta hbStar d
  linarith

/-- Normal-equation global optimality (covering `β = 0` as well as `β > 0`): whenever `σ_h² ≥ 0`,
`σ_0² ≥ 0`, and `bStar` solves the normal equations, `bStar` globally minimizes
`combiningRoundObj hHat mu sigmaH2 sigma02`. -/
theorem theorem3_combiningVec_isMinOn_of_normalEq {K M : ℕ}
    (hHat : Fin K → EuclideanSpace ℂ (Fin M)) (mu : Fin K → ℂ)
    {sigmaH2 sigma02 : ℝ} (hsigmaH2 : 0 ≤ sigmaH2) (hsigma02 : 0 ≤ sigma02)
    {bStar : EuclideanSpace ℂ (Fin M)}
    (hbStar :
      (combiningMatrix (effChannel hHat mu) (effNoiseVar mu sigmaH2 sigma02)) *ᵥ
          WithLp.ofLp bStar =
        WithLp.ofLp (combiningRHS (effChannel hHat mu)))
    (b : EuclideanSpace ℂ (Fin M)) :
    combiningRoundObj hHat mu sigmaH2 sigma02 bStar ≤
      combiningRoundObj hHat mu sigmaH2 sigma02 b := by
  have hsub := combiningRoundObj_sub_eq hHat mu sigmaH2 sigma02 b bStar hbStar
  have hbeta : 0 ≤ effNoiseVar mu sigmaH2 sigma02 :=
    effNoiseVar_nonneg mu hsigmaH2 hsigma02
  have hpos :
      0 ≤ (∑ k : Fin K, ‖⟪effChannel hHat mu k, b - bStar⟫_ℂ‖ ^ 2) +
        effNoiseVar mu sigmaH2 sigma02 * ‖b - bStar‖ ^ 2 :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (mul_nonneg hbeta (sq_nonneg _))
  linarith

/-- Global optimality of the closed-form receive combining vector `optimalCombiningVec` when
`σ_h² ≥ 0`, `σ_0² ≥ 0`, and the effective noise-and-CSI variance `β` is strictly positive. -/
theorem theorem3_combiningVec_isMinOn {K M : ℕ}
    (hHat : Fin K → EuclideanSpace ℂ (Fin M)) (mu : Fin K → ℂ)
    {sigmaH2 sigma02 : ℝ} (hsigmaH2 : 0 ≤ sigmaH2) (hsigma02 : 0 ≤ sigma02)
    (hbeta : 0 < effNoiseVar mu sigmaH2 sigma02) (b : EuclideanSpace ℂ (Fin M)) :
    combiningRoundObj hHat mu sigmaH2 sigma02
        (optimalCombiningVec (effChannel hHat mu) (effNoiseVar mu sigmaH2 sigma02)) ≤
      combiningRoundObj hHat mu sigmaH2 sigma02 b :=
  theorem3_combiningVec_isMinOn_of_normalEq hHat mu hsigmaH2 hsigma02
    (combiningMatrix_mulVec_optimalCombiningVec (effChannel hHat mu) hbeta) b

/-- Uniqueness of the global minimizer when `β > 0`: a combining vector `b` attains the same
per-round objective value as `optimalCombiningVec` if and only if it equals
`optimalCombiningVec`. -/
theorem theorem3_combiningVec_unique {K M : ℕ}
    (hHat : Fin K → EuclideanSpace ℂ (Fin M)) (mu : Fin K → ℂ)
    {sigmaH2 sigma02 : ℝ} (hbeta : 0 < effNoiseVar mu sigmaH2 sigma02)
    (b : EuclideanSpace ℂ (Fin M)) :
    combiningRoundObj hHat mu sigmaH2 sigma02 b =
      combiningRoundObj hHat mu sigmaH2 sigma02
        (optimalCombiningVec (effChannel hHat mu) (effNoiseVar mu sigmaH2 sigma02)) ↔
      b = optimalCombiningVec (effChannel hHat mu) (effNoiseVar mu sigmaH2 sigma02) := by
  set bStar := optimalCombiningVec (effChannel hHat mu) (effNoiseVar mu sigmaH2 sigma02)
  refine ⟨fun h_eq ↦ ?_, fun h_eq ↦ h_eq ▸ rfl⟩
  have hsub := combiningRoundObj_sub_eq hHat mu sigmaH2 sigma02 b bStar
    (combiningMatrix_mulVec_optimalCombiningVec (effChannel hHat mu) hbeta)
  have hsum_nonneg : 0 ≤ ∑ k : Fin K, ‖⟪effChannel hHat mu k, b - bStar⟫_ℂ‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hreg_nonneg : 0 ≤ effNoiseVar mu sigmaH2 sigma02 * ‖b - bStar‖ ^ 2 :=
    mul_nonneg hbeta.le (sq_nonneg _)
  have hreg_zero : effNoiseVar mu sigmaH2 sigma02 * ‖b - bStar‖ ^ 2 = 0 := by linarith
  rcases mul_eq_zero.mp hreg_zero with hβ0 | hnorm0
  · exact absurd hβ0 hbeta.ne'
  · exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))

/-- Strict global optimality of `optimalCombiningVec` over every distinct combining vector `b`
whenever `σ_h² ≥ 0`, `σ_0² ≥ 0`, and `β > 0`. -/
theorem theorem3_combiningVec_strictMin {K M : ℕ}
    (hHat : Fin K → EuclideanSpace ℂ (Fin M)) (mu : Fin K → ℂ)
    {sigmaH2 sigma02 : ℝ} (hsigmaH2 : 0 ≤ sigmaH2) (hsigma02 : 0 ≤ sigma02)
    (hbeta : 0 < effNoiseVar mu sigmaH2 sigma02)
    {b : EuclideanSpace ℂ (Fin M)}
    (hb : b ≠ optimalCombiningVec (effChannel hHat mu) (effNoiseVar mu sigmaH2 sigma02)) :
    combiningRoundObj hHat mu sigmaH2 sigma02
        (optimalCombiningVec (effChannel hHat mu) (effNoiseVar mu sigmaH2 sigma02)) <
      combiningRoundObj hHat mu sigmaH2 sigma02 b :=
  lt_of_le_of_ne
    (theorem3_combiningVec_isMinOn hHat mu hsigmaH2 hsigma02 hbeta b)
    (fun h_eq ↦ hb ((theorem3_combiningVec_unique hHat mu hbeta b).mp h_eq.symm))

end OptimalityAndUniqueness

/-! ### 4. Concrete Complex Channel Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete `M = 2, K = 2` complex channel witness with `ĥ_0 = (1, i)`, `ĥ_1 = (1, -i)`,
`μ_0 = μ_1 = 1`, `σ_h² = 1 / 2`, and `σ_0² = 1`: `combiningMatrix` equals `4 • I₂`, the unique
optimal combining vector is `b* = (1 / 2, 0)` with objective value `1`, and every `b ≠ b*`
incurs strictly larger objective value. -/
theorem exists_theorem3_witness :
    ∃ (hHat : Fin 2 → EuclideanSpace ℂ (Fin 2)) (mu : Fin 2 → ℂ)
      (sigmaH2 sigma02 : ℝ) (bStar : EuclideanSpace ℂ (Fin 2)),
      0 ≤ sigmaH2 ∧ 0 < sigma02 ∧
      optimalCombiningVec (effChannel hHat mu) (effNoiseVar mu sigmaH2 sigma02) = bStar ∧
      bStar 0 = (1 / 2 : ℂ) ∧ bStar 1 = 0 ∧
      combiningRoundObj hHat mu sigmaH2 sigma02 bStar = 1 ∧
      ∀ b : EuclideanSpace ℂ (Fin 2), b ≠ bStar →
        combiningRoundObj hHat mu sigmaH2 sigma02 bStar <
          combiningRoundObj hHat mu sigmaH2 sigma02 b := by
  let hHat : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun k ↦
    WithLp.toLp 2 (fun i : Fin 2 ↦
      if k = 0 then (if i = 0 then 1 else Complex.I) else (if i = 0 then 1 else -Complex.I))
  let mu : Fin 2 → ℂ := fun _ ↦ 1
  let sigmaH2 : ℝ := 1 / 2
  let sigma02 : ℝ := 1
  let bStar : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 / 2 : ℂ) else 0)
  have hsigmaH2 : 0 ≤ sigmaH2 := by norm_num
  have hsigma02 : 0 < sigma02 := by norm_num
  have hbeta_eq : effNoiseVar mu sigmaH2 sigma02 = 2 := by
    simp [effNoiseVar, mu, sigmaH2, sigma02]
    norm_num
  have hbeta_pos : 0 < effNoiseVar mu sigmaH2 sigma02 := by linarith
  have h_normal :
      (combiningMatrix (effChannel hHat mu) (effNoiseVar mu sigmaH2 sigma02)) *ᵥ
          WithLp.ofLp bStar =
        WithLp.ofLp (combiningRHS (effChannel hHat mu)) := by
    rw [hbeta_eq]
    ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, combiningMatrix_apply, combiningRHS_apply,
        effChannel_apply, hHat, mu, bStar]
      norm_num
    · simp [Matrix.mulVec, dotProduct, combiningMatrix_apply, combiningRHS_apply,
        effChannel_apply, hHat, mu, bStar]
  have hbStar_eq :
      optimalCombiningVec (effChannel hHat mu) (effNoiseVar mu sigmaH2 sigma02) = bStar := by
    have h_opt := combiningMatrix_mulVec_optimalCombiningVec (effChannel hHat mu) hbeta_pos
    have h_inj := (posDef_combiningMatrix (effChannel hHat mu) hbeta_pos).mulVec_injective
    exact WithLp.ofLp_injective 2 (h_inj (h_opt.trans h_normal.symm))
  have hb0 : bStar 0 = (1 / 2 : ℂ) := rfl
  have hb1 : bStar 1 = 0 := rfl
  have hobj : combiningRoundObj hHat mu sigmaH2 sigma02 bStar = 1 := by
    rw [combiningRoundObj_eq_eff, hbeta_eq]
    have h0 : ⟪bStar, effChannel hHat mu 0⟫_ℂ = (1 / 2 : ℂ) := by
      rw [euclideanSpace_inner_eq_sum]
      apply Complex.ext <;> simp [bStar, effChannel_apply, hHat, mu]
    have h1 : ⟪bStar, effChannel hHat mu 1⟫_ℂ = (1 / 2 : ℂ) := by
      rw [euclideanSpace_inner_eq_sum]
      apply Complex.ext <;> simp [bStar, effChannel_apply, hHat, mu]
    have hbnorm : ‖bStar‖ ^ 2 = 1 / 4 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [bStar, Fin.sum_univ_two]
      norm_num
    rw [Fin.sum_univ_two, h0, h1, hbnorm]
    norm_num
  refine ⟨hHat, mu, sigmaH2, sigma02, bStar, hsigmaH2, hsigma02, hbStar_eq, hb0, hb1, hobj, ?_⟩
  intro b hb
  rw [← hbStar_eq]
  exact theorem3_combiningVec_strictMin hHat mu hsigmaH2 hsigma02.le hbeta_pos
    (hbStar_eq ▸ hb)

/-- Concrete `M = 2, K = 2` noiseless (`β = 0`) witness with orthogonal channels `ĥ_0 = (1, 0)`
and `ĥ_1 = (0, 1)`, verifying that `b* = (1, 1)` solves the `β = 0` normal equation and achieves
zero aggregation error globally. -/
theorem exists_theorem3_noiseless_witness :
    ∃ (hHat : Fin 2 → EuclideanSpace ℂ (Fin 2)) (mu : Fin 2 → ℂ)
      (bStar : EuclideanSpace ℂ (Fin 2)),
      (combiningMatrix (effChannel hHat mu) (effNoiseVar mu 0 0)) *ᵥ WithLp.ofLp bStar =
        WithLp.ofLp (combiningRHS (effChannel hHat mu)) ∧
      combiningRoundObj hHat mu 0 0 bStar = 0 ∧
      ∀ b : EuclideanSpace ℂ (Fin 2),
        combiningRoundObj hHat mu 0 0 bStar ≤ combiningRoundObj hHat mu 0 0 b := by
  let hHat : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun k ↦
    WithLp.toLp 2 (fun i : Fin 2 ↦ if k = i then (1 : ℂ) else 0)
  let mu : Fin 2 → ℂ := fun _ ↦ 1
  let bStar : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℂ))
  have hbeta : effNoiseVar mu 0 0 = 0 := by simp [effNoiseVar]
  have h_normal :
      (combiningMatrix (effChannel hHat mu) (effNoiseVar mu 0 0)) *ᵥ WithLp.ofLp bStar =
        WithLp.ofLp (combiningRHS (effChannel hHat mu)) := by
    rw [hbeta]
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, combiningMatrix_apply, combiningRHS_apply,
        effChannel_apply, hHat, mu, bStar]
  have hobj : combiningRoundObj hHat mu 0 0 bStar = 0 := by
    rw [combiningRoundObj_eq_eff, hbeta, zero_mul, add_zero]
    have h0 : ⟪bStar, effChannel hHat mu 0⟫_ℂ = 1 := by
      rw [euclideanSpace_inner_eq_sum]
      simp [bStar, effChannel_apply, hHat, mu]
    have h1 : ⟪bStar, effChannel hHat mu 1⟫_ℂ = 1 := by
      rw [euclideanSpace_inner_eq_sum]
      simp [bStar, effChannel_apply, hHat, mu]
    rw [Fin.sum_univ_two, h0, h1]
    norm_num
  exact ⟨hHat, mu, bStar, h_normal, hobj,
    theorem3_combiningVec_isMinOn_of_normalEq hHat mu le_rfl le_rfl h_normal⟩

end Witnesses

end Papers.arxiv_2607_16983
