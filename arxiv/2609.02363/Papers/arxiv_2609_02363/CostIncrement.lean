module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeongjun Jang, "On the Invariance of
   Risk-Sensitive LQR Gain Under Input Randomization", arXiv:2609.02363v2,
   https://arxiv.org/abs/2609.02363v2. Original paper copyright (c) 2026 Yeongjun Jang, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2609_02363.RandomizedLEQR
public import Papers.arxiv_2609_02363.StandardLEQR

import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Cost Increment and Strict Increase Under Input Randomization (`arXiv:2609.02363v2`)

Formalization of the closed-form optimal cost increment formula and strict cost increase result
($\bar{J}^* - J^* > 0$) for finite-horizon input-randomized risk-sensitive LQR (LEQR), covering
both the risk-averse ($\theta > 0$) and risk-seeking ($\theta < 0$) regimes via spectral
factorization of $\Sigma_t^{1/2} \widetilde{H}_t \Sigma_t^{1/2}$, from Yeongjun Jang,
*On the Invariance of Risk-Sensitive LQR Gain Under Input Randomization* (`arXiv:2609.02363v2`).

## Main declarations

* **Conjugated control-Hessian matrix**: `leqrRandCostMatrix`, `leqrRandCostMatrix_def`,
  `isHermitian_leqrRandCostMatrix`, `posSemidef_leqrRandCostMatrix`, `posDef_leqrRandCostMatrix`.
* **Spectral factorization & positivity (Eq. (15))**:
  `det_leqrRandXi_mul_sigma_pos`, `det_leqrRandXi_mul_sigma_eq_prod_eigenvalues`,
  `eigenvalues_leqrRandCostMatrix_pos`, `one_sub_two_mul_eigenvalue_pos`.
* **Closed-form cost increment (Eq. (14))**:
  `leqrRandCostToGo_sub_leqrCostToGo`, `leqrRandOptimalCost_sub_leqrOptimalCost`,
  `leqrRandOptimalCost_sub_leqrOptimalCost_eq_range`.
* **Strict cost increase**:
  `div_two_mul_log_det_leqrRandXi_mul_neg`, `leqrRandCostToGo_sub_leqrCostToGo_pos`,
  `leqrCostToGo_lt_leqrRandCostToGo`, `leqrRandOptimalCost_sub_leqrOptimalCost_pos`,
  `leqrOptimalCost_lt_leqrRandOptimalCost`, `leqrRandOptimalCost_sub_leqrOptimalCost_of_neg`,
  `leqrCostToGo_lt_leqrRandCostToGo_of_neg`, `leqrOptimalCost_lt_leqrRandOptimalCost_of_neg`,
  `leqrRandOptimalCost_sub_leqrOptimalCost_pos_of_neg`.

## Source correspondence

From `mainExtended.tex` (Section III.D):

* Eq. (14): `leqrRandCostToGo_sub_leqrCostToGo`,
  `leqrRandOptimalCost_sub_leqrOptimalCost`, `leqrRandOptimalCost_sub_leqrOptimalCost_eq_range`.
* Eq. (15): `leqrRandCostMatrix`, `isHermitian_leqrRandCostMatrix`,
  `posDef_leqrRandCostMatrix`, `det_leqrRandXi_mul_sigma_pos`,
  `det_leqrRandXi_mul_sigma_eq_prod_eigenvalues`, `eigenvalues_leqrRandCostMatrix_pos`,
  `one_sub_two_mul_eigenvalue_pos`.
* Proposition 1 ($\bar{J}^* - J^* > 0$): `div_two_mul_log_det_leqrRandXi_mul_neg`,
  `leqrRandCostToGo_sub_leqrCostToGo_pos`, `leqrCostToGo_lt_leqrRandCostToGo`,
  `leqrRandOptimalCost_sub_leqrOptimalCost_pos`, `leqrOptimalCost_lt_leqrRandOptimalCost`,
  `leqrRandOptimalCost_sub_leqrOptimalCost_of_neg`, `leqrCostToGo_lt_leqrRandCostToGo_of_neg`,
  `leqrOptimalCost_lt_leqrRandOptimalCost_of_neg`,
  `leqrRandOptimalCost_sub_leqrOptimalCost_pos_of_neg`.
-/

public section

noncomputable section

open scoped Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2609_02363

section CostMatrix

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The covariance-conjugated control-Hessian matrix
$M_t := \Sigma_t^{1/2} \widetilde{H}_t \Sigma_t^{1/2}$. -/
@[expose] def leqrRandCostMatrix (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (W : ℕ → Matrix n n ℝ)
    (SigmaE : ℕ → Matrix m m ℝ) (N : ℕ) (θ : ℝ) (t : ℕ) : Matrix m m ℝ :=
  CFC.sqrt (SigmaE t) * leqrRiccatiHtilde A B Q R W N θ t * CFC.sqrt (SigmaE t)

/-- Definitional expansion of `leqrRandCostMatrix`. -/
theorem leqrRandCostMatrix_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (W : ℕ → Matrix n n ℝ)
    (SigmaE : ℕ → Matrix m m ℝ) (N : ℕ) (θ : ℝ) (t : ℕ) :
    leqrRandCostMatrix A B Q R W SigmaE N θ t =
      CFC.sqrt (SigmaE t) * leqrRiccatiHtilde A B Q R W N θ t * CFC.sqrt (SigmaE t) := rfl

/-- When `leqrRiccatiHtilde A B Q R W N θ t` is Hermitian, `leqrRandCostMatrix` is Hermitian. -/
theorem isHermitian_leqrRandCostMatrix {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ}
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ}
    (SigmaE : ℕ → Matrix m m ℝ) {N : ℕ} {θ : ℝ} {t : ℕ}
    (hH : (leqrRiccatiHtilde A B Q R W N θ t).IsHermitian) :
    (leqrRandCostMatrix A B Q R W SigmaE N θ t).IsHermitian := by
  rw [leqrRandCostMatrix_def]
  exact Matrix.isHermitian_sqrt_mul_mul_sqrt (SigmaE t) hH

/-- When `leqrRiccatiHtilde A B Q R W N θ t` is positive semidefinite, `leqrRandCostMatrix` is
positive semidefinite. -/
theorem posSemidef_leqrRandCostMatrix {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ}
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ}
    (SigmaE : ℕ → Matrix m m ℝ) {N : ℕ} {θ : ℝ} {t : ℕ}
    (hH : (leqrRiccatiHtilde A B Q R W N θ t).PosSemidef) :
    (leqrRandCostMatrix A B Q R W SigmaE N θ t).PosSemidef := by
  rw [leqrRandCostMatrix_def]
  have hsqrt : (CFC.sqrt (SigmaE t))ᴴ = CFC.sqrt (SigmaE t) :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (SigmaE t))).isHermitian.eq
  simpa only [hsqrt] using hH.conjTranspose_mul_mul_same (CFC.sqrt (SigmaE t))

/-- When `SigmaE t` and `leqrRiccatiHtilde A B Q R W N θ t` are positive definite,
`leqrRandCostMatrix` is positive definite. -/
theorem posDef_leqrRandCostMatrix {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ}
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ}
    {SigmaE : ℕ → Matrix m m ℝ} {N : ℕ} {θ : ℝ} {t : ℕ}
    (hSigma : (SigmaE t).PosDef) (hH : (leqrRiccatiHtilde A B Q R W N θ t).PosDef) :
    (leqrRandCostMatrix A B Q R W SigmaE N θ t).PosDef := by
  rw [leqrRandCostMatrix_def]
  have hunit : IsUnit (CFC.sqrt (SigmaE t)) :=
    hSigma.isStrictlyPositive.isUnit_cfcSqrt (SigmaE t)
  have hstar : star (CFC.sqrt (SigmaE t)) = CFC.sqrt (SigmaE t) :=
    (CFC.sqrt_nonneg (SigmaE t)).star_eq
  rw [← hstar]
  nth_rewrite 2 [hstar]
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hunit).mpr hH

end CostMatrix

section SpectralFactorization

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Strict positivity $\det(\Xi_t \Sigma_t) > 0$ when $\Sigma_t \succ 0$ and $\Xi_t \succ 0$. -/
theorem det_leqrRandXi_mul_sigma_pos {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ}
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ}
    {SigmaE : ℕ → Matrix m m ℝ} {N : ℕ} {θ : ℝ} {t : ℕ}
    (hSigma : (SigmaE t).PosDef) (hXi : (leqrRandXi A B Q R W SigmaE N θ t).PosDef) :
    0 < (leqrRandXi A B Q R W SigmaE N θ t * SigmaE t).det := by
  rw [leqrRandXi_eq_leqrPrecisionPencil]
  exact det_leqrPrecisionPencil_mul_pos hSigma (by rwa [← leqrRandXi_eq_leqrPrecisionPencil])

/-- Spectral factorization: for positive-definite `SigmaE t` and Hermitian
`leqrRiccatiHtilde A B Q R W N θ t`, $\det(\Xi_t \Sigma_t) = \prod_i (1 - 2\theta \lambda_i(M_t))$.
-/
theorem det_leqrRandXi_mul_sigma_eq_prod_eigenvalues
    {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
    {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {SigmaE : ℕ → Matrix m m ℝ}
    {N : ℕ} {θ : ℝ} {t : ℕ}
    (hSigma : (SigmaE t).PosDef) (hH : (leqrRiccatiHtilde A B Q R W N θ t).IsHermitian) :
    (leqrRandXi A B Q R W SigmaE N θ t * SigmaE t).det =
      ∏ i : m, (1 - 2 * θ * (isHermitian_leqrRandCostMatrix SigmaE hH).eigenvalues i) := by
  have hdet : IsUnit (SigmaE t).det := (Matrix.isUnit_iff_isUnit_det _).mp hSigma.isUnit
  have hmul : leqrRandXi A B Q R W SigmaE N θ t * SigmaE t =
      1 - (2 * θ) • (leqrRiccatiHtilde A B Q R W N θ t * SigmaE t) := by
    rw [leqrRandXi_def, Matrix.sub_mul, Matrix.nonsing_inv_mul _ hdet, Matrix.smul_mul]
  rw [hmul, ← hSigma.posSemidef.det_one_sub_smul_sqrt_mul_mul_sqrt_eq_det_one_sub_smul_mul,
    ← leqrRandCostMatrix_def]
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using
    (isHermitian_leqrRandCostMatrix SigmaE hH).det_one_sub_smul (2 * θ)

/-- Strict positivity of every eigenvalue of `leqrRandCostMatrix` when `SigmaE t` and
`leqrRiccatiHtilde A B Q R W N θ t` are positive definite. -/
theorem eigenvalues_leqrRandCostMatrix_pos
    {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
    {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {SigmaE : ℕ → Matrix m m ℝ}
    {N : ℕ} {θ : ℝ} {t : ℕ}
    (hSigma : (SigmaE t).PosDef) (hH : (leqrRiccatiHtilde A B Q R W N θ t).PosDef) (i : m) :
    0 < (isHermitian_leqrRandCostMatrix SigmaE hH.isHermitian).eigenvalues i :=
  (posDef_leqrRandCostMatrix hSigma hH).eigenvalues_pos i

/-- Positive definiteness of $\Xi_t = \Sigma_t^{-1} - 2\theta \widetilde{H}_t$ implies every
spectral factor $1 - 2\theta \lambda_i(M_t)$ is strictly positive. -/
theorem one_sub_two_mul_eigenvalue_pos
    {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
    {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {SigmaE : ℕ → Matrix m m ℝ}
    {N : ℕ} {θ : ℝ} {t : ℕ}
    (hSigma : (SigmaE t).PosDef) (hH : (leqrRiccatiHtilde A B Q R W N θ t).IsHermitian)
    (hXi : (leqrRandXi A B Q R W SigmaE N θ t).PosDef) (i : m) :
    0 < 1 - 2 * θ * (isHermitian_leqrRandCostMatrix SigmaE hH).eigenvalues i := by
  rw [leqrRandXi_def, hSigma.posDef_inv_sub_smul_iff, ← leqrRandCostMatrix_def] at hXi
  have hlt :=
    ((isHermitian_leqrRandCostMatrix SigmaE hH).posDef_one_sub_smul_iff (2 * θ)).mp hXi i
  linarith

end SpectralFactorization

section CostDifference

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Closed-form cost-to-go increment: for any `t ≤ N`, nonzero `θ`, and
standing positivity and joint feasibility assumptions,
$\bar{V}_t(x) - V_t(x) = -\frac{1}{2\theta} \sum_{k=t}^{N-1} \log \det(\Xi_k \Sigma_k)$. -/
theorem leqrRandCostToGo_sub_leqrCostToGo
    {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
    {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {SigmaE : ℕ → Matrix m m ℝ}
    {N : ℕ} {θ : ℝ} (hθ : θ ≠ 0)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) (hSigma : ∀ k < N, (SigmaE k).PosDef)
    (hS : IsLEQRFeasible A B Q R W N θ) (hXi : IsRandLEQRFeasible A B Q R W SigmaE N θ)
    {t : ℕ} (ht : t ≤ N) (x : EuclideanSpace ℝ n) :
    leqrRandCostToGo A B Q R W SigmaE N θ t x - leqrCostToGo A B Q R W N θ t x =
      -(1 / (2 * θ)) *
        ∑ k ∈ Finset.Ico t N, Real.log ((leqrRandXi A B Q R W SigmaE N θ k * SigmaE k).det) := by
  have hWD := isLEQRWellDefined_and_posSemidef_of_isLEQRFeasible hQ hR hW hS
  rw [leqrRandCostToGo_eq hθ hQ hR hW hSigma hS hXi ht x, leqrCostToGo_eq hθ hQ hR hW hS ht x]
  have heta :
      (⟪x, (leqrRiccatiP A B Q R W N θ t).toEuclideanLin x⟫ +
          leqrRandEta A B Q R W SigmaE N θ t) -
        (⟪x, (leqrRiccatiP A B Q R W N θ t).toEuclideanLin x⟫ +
          leqrRiccatiEta A B Q R W N θ t) =
        leqrRandEta A B Q R W SigmaE N θ t - leqrRiccatiEta A B Q R W N θ t := by ring
  rw [heta]
  exact leqrRandEta_sub_leqrRiccatiEta A B Q R W SigmaE ht θ
    (fun k _ hkN ↦ (hWD.1 k hkN).2.2)
    (fun k _ hkN ↦ det_leqrRandXi_mul_sigma_pos (hSigma k hkN) (hXi k hkN))

/-- Closed-form optimal cost increment: for nonzero `θ` and standing
positivity and joint feasibility assumptions,
$\bar{J}^* - J^* = -\frac{1}{2\theta} \sum_{k=0}^{N-1} \log \det(\Xi_k \Sigma_k)$. -/
theorem leqrRandOptimalCost_sub_leqrOptimalCost
    {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
    {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {SigmaE : ℕ → Matrix m m ℝ}
    {N : ℕ} {θ : ℝ} (hθ : θ ≠ 0)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) (hSigma : ∀ k < N, (SigmaE k).PosDef)
    (hS : IsLEQRFeasible A B Q R W N θ) (hXi : IsRandLEQRFeasible A B Q R W SigmaE N θ)
    (x_ini : EuclideanSpace ℝ n) :
    leqrRandOptimalCost A B Q R W SigmaE N θ x_ini -
        leqrOptimalCost A B Q R W N θ x_ini =
      -(1 / (2 * θ)) *
        ∑ k ∈ Finset.Ico 0 N, Real.log ((leqrRandXi A B Q R W SigmaE N θ k * SigmaE k).det) := by
  rw [leqrRandOptimalCost_def, leqrOptimalCost_def]
  exact leqrRandCostToGo_sub_leqrCostToGo hθ hQ hR hW hSigma hS hXi (Nat.zero_le N) x_ini

/-- Range-sum form of `leqrRandOptimalCost_sub_leqrOptimalCost`. -/
theorem leqrRandOptimalCost_sub_leqrOptimalCost_eq_range
    {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
    {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {SigmaE : ℕ → Matrix m m ℝ}
    {N : ℕ} {θ : ℝ} (hθ : θ ≠ 0)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) (hSigma : ∀ k < N, (SigmaE k).PosDef)
    (hS : IsLEQRFeasible A B Q R W N θ) (hXi : IsRandLEQRFeasible A B Q R W SigmaE N θ)
    (x_ini : EuclideanSpace ℝ n) :
    leqrRandOptimalCost A B Q R W SigmaE N θ x_ini -
        leqrOptimalCost A B Q R W N θ x_ini =
      -(1 / (2 * θ)) *
        ∑ k ∈ Finset.range N, Real.log ((leqrRandXi A B Q R W SigmaE N θ k * SigmaE k).det) := by
  rw [← Nat.Ico_zero_eq_range]
  exact leqrRandOptimalCost_sub_leqrOptimalCost hθ hQ hR hW hSigma hS hXi x_ini

end CostDifference

section StrictIncrement

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Single-stage strict sign lemma: for `[Nonempty m]`, nonzero `θ`, positive-definite
`SigmaE t`, positive-definite `leqrRiccatiHtilde A B Q R W N θ t`, and positive-definite
`leqrRandXi A B Q R W SigmaE N θ t`, we have
$\frac{1}{2\theta} \log \det(\Xi_t \Sigma_t) < 0$. -/
theorem div_two_mul_log_det_leqrRandXi_mul_neg [Nonempty m]
    {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
    {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {SigmaE : ℕ → Matrix m m ℝ}
    {N : ℕ} {θ : ℝ} (hθ : θ ≠ 0) {t : ℕ}
    (hSigma : (SigmaE t).PosDef) (hH : (leqrRiccatiHtilde A B Q R W N θ t).PosDef)
    (hXi : (leqrRandXi A B Q R W SigmaE N θ t).PosDef) :
    (1 / (2 * θ)) * Real.log ((leqrRandXi A B Q R W SigmaE N θ t * SigmaE t).det) < 0 := by
  have hdet_eq := det_leqrRandXi_mul_sigma_eq_prod_eigenvalues hSigma hH.isHermitian
  have hdet_pos : 0 < (leqrRandXi A B Q R W SigmaE N θ t * SigmaE t).det :=
    det_leqrRandXi_mul_sigma_pos hSigma hXi
  have hlam_pos : ∀ i, 0 < (isHermitian_leqrRandCostMatrix SigmaE hH.isHermitian).eigenvalues i :=
    eigenvalues_leqrRandCostMatrix_pos hSigma hH
  have hfac_pos :
      ∀ i, 0 < 1 - 2 * θ * (isHermitian_leqrRandCostMatrix SigmaE hH.isHermitian).eigenvalues i :=
    one_sub_two_mul_eigenvalue_pos hSigma hH.isHermitian hXi
  rcases lt_or_gt_of_ne hθ with hθ_neg | hθ_pos
  · have hfac_gt : ∀ i,
        1 < 1 - 2 * θ * (isHermitian_leqrRandCostMatrix SigmaE hH.isHermitian).eigenvalues i :=
      fun i ↦ by nlinarith [hlam_pos i]
    have hone_lt : 1 < (leqrRandXi A B Q R W SigmaE N θ t * SigmaE t).det := by
      calc (1 : ℝ) = ∏ _i : m, (1 : ℝ) := by simp
        _ < ∏ i : m,
            (1 - 2 * θ * (isHermitian_leqrRandCostMatrix SigmaE hH.isHermitian).eigenvalues i) :=
          Finset.prod_lt_prod_of_nonempty₀ (fun _ _ ↦ zero_lt_one) (fun i _ ↦ hfac_gt i)
            Finset.univ_nonempty
        _ = (leqrRandXi A B Q R W SigmaE N θ t * SigmaE t).det := hdet_eq.symm
    have hlog_pos : 0 < Real.log ((leqrRandXi A B Q R W SigmaE N θ t * SigmaE t).det) :=
      Real.log_pos hone_lt
    have hcoef_neg : 1 / (2 * θ) < 0 := one_div_neg.mpr (by linarith)
    exact mul_neg_of_neg_of_pos hcoef_neg hlog_pos
  · have hfac_lt : ∀ i,
        1 - 2 * θ * (isHermitian_leqrRandCostMatrix SigmaE hH.isHermitian).eigenvalues i < 1 :=
      fun i ↦ by nlinarith [hlam_pos i]
    have hdet_lt : (leqrRandXi A B Q R W SigmaE N θ t * SigmaE t).det < 1 := by
      calc (leqrRandXi A B Q R W SigmaE N θ t * SigmaE t).det
          = ∏ i : m,
              (1 - 2 * θ * (isHermitian_leqrRandCostMatrix SigmaE hH.isHermitian).eigenvalues i) :=
            hdet_eq
        _ < ∏ _i : m, (1 : ℝ) :=
          Finset.prod_lt_prod_of_nonempty₀ (fun i _ ↦ hfac_pos i) (fun i _ ↦ hfac_lt i)
            Finset.univ_nonempty
        _ = 1 := by simp
    have hlog_neg : Real.log ((leqrRandXi A B Q R W SigmaE N θ t * SigmaE t).det) < 0 :=
      Real.log_neg hdet_pos hdet_lt
    have hcoef_pos : 0 < 1 / (2 * θ) := one_div_pos.mpr (by linarith)
    exact mul_neg_of_pos_of_neg hcoef_pos hlog_neg

/-- Strict cost-to-go increment: for `[Nonempty m]`, `t < N`, nonzero `θ`, and standing positivity
and joint feasibility assumptions, $0 < \bar{V}_t(x) - V_t(x)$. -/
theorem leqrRandCostToGo_sub_leqrCostToGo_pos [Nonempty m]
    {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
    {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {SigmaE : ℕ → Matrix m m ℝ}
    {N : ℕ} {θ : ℝ} (hθ : θ ≠ 0)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) (hSigma : ∀ k < N, (SigmaE k).PosDef)
    (hS : IsLEQRFeasible A B Q R W N θ) (hXi : IsRandLEQRFeasible A B Q R W SigmaE N θ)
    {t : ℕ} (ht : t < N) (x : EuclideanSpace ℝ n) :
    0 < leqrRandCostToGo A B Q R W SigmaE N θ t x - leqrCostToGo A B Q R W N θ t x := by
  have hH := (isLEQRWellDefined_and_posSemidef_of_isLEQRFeasible hQ hR hW hS).2.2.2
  rw [leqrRandCostToGo_sub_leqrCostToGo hθ hQ hR hW hSigma hS hXi ht.le x, Finset.mul_sum]
  refine Finset.sum_pos (fun k hk ↦ ?_) ⟨t, Finset.mem_Ico.mpr ⟨le_rfl, ht⟩⟩
  rw [Finset.mem_Ico] at hk
  have hk_neg :=
    div_two_mul_log_det_leqrRandXi_mul_neg hθ (hSigma k hk.2) (hH k hk.2) (hXi k hk.2)
  linarith

/-- Strict cost-to-go increase: input randomization strictly increases the optimal cost-to-go
at every stage `t < N` under `[Nonempty m]`, nonzero `θ`, standing positivity, and joint
feasibility. -/
theorem leqrCostToGo_lt_leqrRandCostToGo [Nonempty m]
    {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
    {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {SigmaE : ℕ → Matrix m m ℝ}
    {N : ℕ} {θ : ℝ} (hθ : θ ≠ 0)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) (hSigma : ∀ k < N, (SigmaE k).PosDef)
    (hS : IsLEQRFeasible A B Q R W N θ) (hXi : IsRandLEQRFeasible A B Q R W SigmaE N θ)
    {t : ℕ} (ht : t < N) (x : EuclideanSpace ℝ n) :
    leqrCostToGo A B Q R W N θ t x < leqrRandCostToGo A B Q R W SigmaE N θ t x :=
  sub_pos.mp (leqrRandCostToGo_sub_leqrCostToGo_pos hθ hQ hR hW hSigma hS hXi ht x)

/-- Strict optimal cost increment: for `[Nonempty m]`, `0 < N`, nonzero `θ`, and standing
positivity and joint feasibility assumptions, $0 < \bar{J}^* - J^*$. -/
theorem leqrRandOptimalCost_sub_leqrOptimalCost_pos [Nonempty m]
    {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
    {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {SigmaE : ℕ → Matrix m m ℝ}
    {N : ℕ} (hN : 0 < N) {θ : ℝ} (hθ : θ ≠ 0)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) (hSigma : ∀ k < N, (SigmaE k).PosDef)
    (hS : IsLEQRFeasible A B Q R W N θ) (hXi : IsRandLEQRFeasible A B Q R W SigmaE N θ)
    (x_ini : EuclideanSpace ℝ n) :
    0 < leqrRandOptimalCost A B Q R W SigmaE N θ x_ini -
      leqrOptimalCost A B Q R W N θ x_ini := by
  rw [leqrRandOptimalCost_def, leqrOptimalCost_def]
  exact leqrRandCostToGo_sub_leqrCostToGo_pos hθ hQ hR hW hSigma hS hXi hN x_ini

/-- Strict optimal cost increase: for `[Nonempty m]`, `0 < N`, nonzero `θ`, and standing
positivity and joint feasibility assumptions, $J^* < \bar{J}^*$. -/
theorem leqrOptimalCost_lt_leqrRandOptimalCost [Nonempty m]
    {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
    {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {SigmaE : ℕ → Matrix m m ℝ}
    {N : ℕ} (hN : 0 < N) {θ : ℝ} (hθ : θ ≠ 0)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) (hSigma : ∀ k < N, (SigmaE k).PosDef)
    (hS : IsLEQRFeasible A B Q R W N θ) (hXi : IsRandLEQRFeasible A B Q R W SigmaE N θ)
    (x_ini : EuclideanSpace ℝ n) :
    leqrOptimalCost A B Q R W N θ x_ini <
      leqrRandOptimalCost A B Q R W SigmaE N θ x_ini :=
  sub_pos.mp (leqrRandOptimalCost_sub_leqrOptimalCost_pos hN hθ hQ hR hW hSigma hS hXi x_ini)

/-- Unconditional risk-seeking (`θ < 0`) closed-form optimal cost increment without explicit
feasibility hypotheses. -/
theorem leqrRandOptimalCost_sub_leqrOptimalCost_of_neg
    {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
    {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {SigmaE : ℕ → Matrix m m ℝ}
    {N : ℕ} {θ : ℝ} (hθ : θ < 0)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) (hSigma : ∀ k < N, (SigmaE k).PosDef)
    (x_ini : EuclideanSpace ℝ n) :
    leqrRandOptimalCost A B Q R W SigmaE N θ x_ini -
        leqrOptimalCost A B Q R W N θ x_ini =
      -(1 / (2 * θ)) *
        ∑ k ∈ Finset.Ico 0 N, Real.log ((leqrRandXi A B Q R W SigmaE N θ k * SigmaE k).det) :=
  leqrRandOptimalCost_sub_leqrOptimalCost hθ.ne hQ hR hW hSigma
    (isLEQRFeasible_of_neg hQ hR hW hθ) (isRandLEQRFeasible_of_neg hQ hR hW hSigma hθ) x_ini

/-- Unconditional risk-seeking (`θ < 0`) strict cost-to-go increase for `[Nonempty m]` and
`t < N` without explicit feasibility hypotheses. -/
theorem leqrCostToGo_lt_leqrRandCostToGo_of_neg [Nonempty m]
    {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
    {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {SigmaE : ℕ → Matrix m m ℝ}
    {N : ℕ} {θ : ℝ} (hθ : θ < 0)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) (hSigma : ∀ k < N, (SigmaE k).PosDef)
    {t : ℕ} (ht : t < N) (x : EuclideanSpace ℝ n) :
    leqrCostToGo A B Q R W N θ t x < leqrRandCostToGo A B Q R W SigmaE N θ t x :=
  leqrCostToGo_lt_leqrRandCostToGo hθ.ne hQ hR hW hSigma
    (isLEQRFeasible_of_neg hQ hR hW hθ) (isRandLEQRFeasible_of_neg hQ hR hW hSigma hθ) ht x

/-- Unconditional risk-seeking (`θ < 0`) strict optimal cost increase for `[Nonempty m]` and
`0 < N` without explicit feasibility hypotheses. -/
theorem leqrOptimalCost_lt_leqrRandOptimalCost_of_neg [Nonempty m]
    {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
    {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {SigmaE : ℕ → Matrix m m ℝ}
    {N : ℕ} (hN : 0 < N) {θ : ℝ} (hθ : θ < 0)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) (hSigma : ∀ k < N, (SigmaE k).PosDef)
    (x_ini : EuclideanSpace ℝ n) :
    leqrOptimalCost A B Q R W N θ x_ini <
      leqrRandOptimalCost A B Q R W SigmaE N θ x_ini :=
  leqrOptimalCost_lt_leqrRandOptimalCost hN hθ.ne hQ hR hW hSigma
    (isLEQRFeasible_of_neg hQ hR hW hθ) (isRandLEQRFeasible_of_neg hQ hR hW hSigma hθ) x_ini

/-- Unconditional risk-seeking (`θ < 0`) strict optimal cost increment $0 < \bar{J}^* - J^*$ for
`[Nonempty m]` and `0 < N` without explicit feasibility hypotheses. -/
theorem leqrRandOptimalCost_sub_leqrOptimalCost_pos_of_neg [Nonempty m]
    {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
    {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {SigmaE : ℕ → Matrix m m ℝ}
    {N : ℕ} (hN : 0 < N) {θ : ℝ} (hθ : θ < 0)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) (hSigma : ∀ k < N, (SigmaE k).PosDef)
    (x_ini : EuclideanSpace ℝ n) :
    0 < leqrRandOptimalCost A B Q R W SigmaE N θ x_ini -
      leqrOptimalCost A B Q R W N θ x_ini :=
  leqrRandOptimalCost_sub_leqrOptimalCost_pos hN hθ.ne hQ hR hW hSigma
    (isLEQRFeasible_of_neg hQ hR hW hθ) (isRandLEQRFeasible_of_neg hQ hR hW hSigma hθ) x_ini

end StrictIncrement

end Papers.arxiv_2609_02363
