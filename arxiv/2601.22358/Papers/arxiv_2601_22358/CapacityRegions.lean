module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Bruno Clerckx, "Capacity of
   Two-User Wireless Systems Aided by Movable Signals", arXiv:2601.22358 (v2),
   https://arxiv.org/abs/2601.22358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_22358.SystemModel
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Capacity Regions of Two-User Movable-Signal MAC and BC Systems

This module formalizes the multiple access channel (MAC) and broadcast channel (BC) capacity
regions, Sylvester determinant bounds, matched-filtering and matched-beamforming achievability,
and sum-rate capacity characterizations of Nerini and Clerckx (`arXiv:2601.22358v2`, Sections 3
and 4).

## Main declarations

- `Papers.arxiv_2601_22358.awgnCapacity`: single-user AWGN capacity `\log_2(1 + P N / \sigma^2)`.
- `Papers.arxiv_2601_22358.simoDeterminant_eq` and
  `Papers.arxiv_2601_22358.simoUpperBound_eq_awgnCapacity`: single-user SIMO upper bound via
  Sylvester's determinant theorem.
- `Papers.arxiv_2601_22358.mimoCoopDeterminant_sylvester`,
  `Papers.arxiv_2601_22358.mimoCoopDeterminant_eq`, and
  `Papers.arxiv_2601_22358.mimoCoopSumBound_le_orthogonal`: two-user cooperative MIMO sum-rate
  upper bound and global optimality of channel orthogonalization.
- `Papers.arxiv_2601_22358.macCapacityRegion`,
  `Papers.arxiv_2601_22358.matchedFilter_interference_free`, and
  `Papers.arxiv_2601_22358.macSumRateCapacity`: two-user movable-signal MAC capacity region,
  interference-free matched filtering, and sum-rate capacity `C_{ul}`.
- `Papers.arxiv_2601_22358.bcCapacityRegion`,
  `Papers.arxiv_2601_22358.matchedBeamforming_interference_free`, and
  `Papers.arxiv_2601_22358.bcSumRateCapacity`: two-user movable-signal BC capacity region,
  interference-free matched beamforming, and symmetric sum-rate capacity `C_{dl}`.

## Source correspondence

- `main.tex`, Sections 3 and 4 (Eqs. (5)–(11) and (21)–(32))
  (`arXiv:2601.22358v2`).
-/

public section

namespace Papers.arxiv_2601_22358

open Complex Real Matrix Finset

/-! ### Single-User AWGN Capacity and SIMO Uplink Bound -/

/-- Single-user additive white Gaussian noise (AWGN) channel capacity
`\log_2(1 + P N / \sigma^2)` in bits per channel use for transmit power `P`, array gain `N`,
and noise variance `\sigma^2`. -/
noncomputable def awgnCapacity (N : ℕ) (P σSq : ℝ) : ℝ :=
  Real.logb 2 (1 + P * (N : ℝ) / σSq)

/-- Unapplied definitional equality for `awgnCapacity`. -/
theorem awgnCapacity_def :
    awgnCapacity = fun (N : ℕ) P σSq ↦ Real.logb 2 (1 + P * (N : ℝ) / σSq) := by
  unfold awgnCapacity
  rfl

/-- Evaluation lemma for `awgnCapacity`. -/
@[simp]
theorem awgnCapacity_apply (N : ℕ) (P σSq : ℝ) :
    awgnCapacity N P σSq = Real.logb 2 (1 + P * (N : ℝ) / σSq) := by
  unfold awgnCapacity
  rfl

/-- Nonnegativity of `awgnCapacity` for nonnegative power `P` and positive noise variance `σSq`. -/
theorem awgnCapacity_nonneg {N : ℕ} {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq) :
    0 ≤ awgnCapacity N P σSq := by
  rw [awgnCapacity_apply]
  refine Real.logb_nonneg one_lt_two ?_
  have hterm : 0 ≤ P * (N : ℝ) / σSq := div_nonneg (mul_nonneg hP (Nat.cast_nonneg N)) hσ.le
  linarith

/-- Sylvester's determinant identity applied to the single-user SIMO uplink covariance matrix:
`\det(\mathbf{I}_N + (P/\sigma^2)\mathbf{h}_{ul,k}\mathbf{h}_{ul,k}^H) = 1 + P N / \sigma^2`. -/
theorem simoDeterminant_eq (N : ℕ) (c f dA d θ P σSq : ℝ) :
    ((1 : Matrix (Fin N) (Fin N) ℂ) +
      ((P / σSq : ℝ) : ℂ) •
        (uplinkChannel N c f dA d θ * (uplinkChannel N c f dA d θ)ᴴ)).det =
      ((1 + P * (N : ℝ) / σSq : ℝ) : ℂ) := by
  let a : ℂ := ((P / σSq : ℝ) : ℂ)
  let h : Matrix (Fin N) (Fin 1) ℂ := uplinkChannel N c f dA d θ
  have h1 : a • (h * hᴴ) = (a • h) * hᴴ := (Matrix.smul_mul a h hᴴ).symm
  have h2 : hᴴ * (a • h) = a • (hᴴ * h) := Matrix.mul_smul hᴴ a h
  calc
    ((1 : Matrix (Fin N) (Fin N) ℂ) + a • (h * hᴴ)).det
      = ((1 : Matrix (Fin N) (Fin N) ℂ) + (a • h) * hᴴ).det := by rw [h1]
    _ = ((1 : Matrix (Fin 1) (Fin 1) ℂ) + hᴴ * (a • h)).det :=
      Matrix.det_one_add_mul_comm (a • h) hᴴ
    _ = ((1 : Matrix (Fin 1) (Fin 1) ℂ) + a • (hᴴ * h)).det := by rw [h2]
    _ = ((1 : Matrix (Fin 1) (Fin 1) ℂ) +
          a • ((N : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))).det := by
      rw [uplinkChannel_conjTranspose_mul_self]
    _ = ((1 + P * (N : ℝ) / σSq : ℝ) : ℂ) := by
      rw [Matrix.det_unique]
      simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one,
        Fin.default_eq_zero, a]
      push_cast
      ring

/-- Single-user SIMO rate upper bound equals the single-user AWGN capacity with array gain `N`. -/
theorem simoUpperBound_eq_awgnCapacity (N : ℕ) (c f dA d θ P σSq : ℝ) :
    Real.logb 2
      ((1 : Matrix (Fin N) (Fin N) ℂ) +
        ((P / σSq : ℝ) : ℂ) •
          (uplinkChannel N c f dA d θ * (uplinkChannel N c f dA d θ)ᴴ)).det.re =
      awgnCapacity N P σSq := by
  rw [simoDeterminant_eq, Complex.ofReal_re, awgnCapacity_apply]

/-! ### Two-User MAC Cooperative MIMO Upper Bound and Capacity Region -/

/-- Diagonal two-user uplink transmit covariance matrix `\mathbf{Q}_{ul} = \mathrm{diag}(P_1, P_2)`.
-/
noncomputable def macTransmitCov (P₁ P₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![((P₁ : ℝ) : ℂ), ((P₂ : ℝ) : ℂ)]

/-- Unapplied definitional equality for `macTransmitCov`. -/
theorem macTransmitCov_def :
    macTransmitCov = fun P₁ P₂ ↦ Matrix.diagonal ![((P₁ : ℝ) : ℂ), ((P₂ : ℝ) : ℂ)] := by
  unfold macTransmitCov
  rfl

/-- `(0, 0)` entry of `macTransmitCov`. -/
@[simp]
theorem macTransmitCov_apply_zero_zero (P₁ P₂ : ℝ) :
    macTransmitCov P₁ P₂ 0 0 = ((P₁ : ℝ) : ℂ) := by
  unfold macTransmitCov
  simp

/-- `(1, 1)` entry of `macTransmitCov`. -/
@[simp]
theorem macTransmitCov_apply_one_one (P₁ P₂ : ℝ) :
    macTransmitCov P₁ P₂ 1 1 = ((P₂ : ℝ) : ℂ) := by
  unfold macTransmitCov
  simp

/-- `(0, 1)` entry of `macTransmitCov`. -/
@[simp]
theorem macTransmitCov_apply_zero_one (P₁ P₂ : ℝ) :
    macTransmitCov P₁ P₂ 0 1 = 0 := by
  unfold macTransmitCov
  simp

/-- `(1, 0)` entry of `macTransmitCov`. -/
@[simp]
theorem macTransmitCov_apply_one_zero (P₁ P₂ : ℝ) :
    macTransmitCov P₁ P₂ 1 0 = 0 := by
  unfold macTransmitCov
  simp

/-- Sylvester's determinant identity for the two-user cooperative MIMO MAC sum-rate bound:
`\det(\mathbf{I}_N + \sigma^{-2} \mathbf{H}_{ul} \mathbf{Q}_{ul} \mathbf{H}_{ul}^H) =
\det(\mathbf{I}_2 + \sigma^{-2} \mathbf{Q}_{ul} \mathbf{H}_{ul}^H \mathbf{H}_{ul})`. -/
theorem mimoCoopDeterminant_sylvester (N : ℕ) (c f dA d₁ θ₁ d₂ θ₂ P₁ P₂ σSq : ℝ) :
    ((1 : Matrix (Fin N) (Fin N) ℂ) +
      ((1 / σSq : ℝ) : ℂ) •
        (uplinkChannelMatrix N c f dA d₁ θ₁ d₂ θ₂ * macTransmitCov P₁ P₂ *
          (uplinkChannelMatrix N c f dA d₁ θ₁ d₂ θ₂)ᴴ)).det =
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) +
      ((1 / σSq : ℝ) : ℂ) •
        (macTransmitCov P₁ P₂ *
          ((uplinkChannelMatrix N c f dA d₁ θ₁ d₂ θ₂)ᴴ *
            uplinkChannelMatrix N c f dA d₁ θ₁ d₂ θ₂))).det := by
  let a : ℂ := ((1 / σSq : ℝ) : ℂ)
  let H : Matrix (Fin N) (Fin 2) ℂ := uplinkChannelMatrix N c f dA d₁ θ₁ d₂ θ₂
  let Q : Matrix (Fin 2) (Fin 2) ℂ := macTransmitCov P₁ P₂
  have h1 : a • (H * Q * Hᴴ) = H * (a • (Q * Hᴴ)) := by
    rw [Matrix.mul_assoc H Q Hᴴ, Matrix.mul_smul H a (Q * Hᴴ)]
  have h2 : (a • (Q * Hᴴ)) * H = a • (Q * (Hᴴ * H)) := by
    rw [Matrix.smul_mul a (Q * Hᴴ) H, Matrix.mul_assoc Q Hᴴ H]
  calc
    ((1 : Matrix (Fin N) (Fin N) ℂ) + a • (H * Q * Hᴴ)).det
      = ((1 : Matrix (Fin N) (Fin N) ℂ) + H * (a • (Q * Hᴴ))).det := by rw [h1]
    _ = ((1 : Matrix (Fin 2) (Fin 2) ℂ) + (a • (Q * Hᴴ)) * H).det :=
      Matrix.det_one_add_mul_comm H (a • (Q * Hᴴ))
    _ = ((1 : Matrix (Fin 2) (Fin 2) ℂ) + a • (Q * (Hᴴ * H))).det := by rw [h2]

/-- Closed-form `2 × 2` determinant expansion of the cooperative MIMO MAC sum-rate bound in terms
of the cross-channel inner product `|\mathbf{h}_{ul,2}^H \mathbf{h}_{ul,1}|^2`. -/
theorem mimoCoopDeterminant_eq (N : ℕ) (c f dA d₁ θ₁ d₂ θ₂ P₁ P₂ σSq : ℝ) :
    ((1 : Matrix (Fin N) (Fin N) ℂ) +
      ((1 / σSq : ℝ) : ℂ) •
        (uplinkChannelMatrix N c f dA d₁ θ₁ d₂ θ₂ * macTransmitCov P₁ P₂ *
          (uplinkChannelMatrix N c f dA d₁ θ₁ d₂ θ₂)ᴴ)).det =
    ((1 + P₁ * (N : ℝ) / σSq : ℝ) : ℂ) * ((1 + P₂ * (N : ℝ) / σSq : ℝ) : ℂ) -
      ((P₁ * P₂ / σSq ^ 2 : ℝ) : ℂ) *
        (Complex.normSq (((uplinkChannel N c f dA d₂ θ₂)ᴴ *
          uplinkChannel N c f dA d₁ θ₁) 0 0) : ℂ) := by
  rw [mimoCoopDeterminant_sylvester]
  let H : Matrix (Fin N) (Fin 2) ℂ := uplinkChannelMatrix N c f dA d₁ θ₁ d₂ θ₂
  let Q : Matrix (Fin 2) (Fin 2) ℂ := macTransmitCov P₁ P₂
  let a : ℂ := ((1 / σSq : ℝ) : ℂ)
  let z : ℂ := ((uplinkChannel N c f dA d₂ θ₂)ᴴ * uplinkChannel N c f dA d₁ θ₁) 0 0
  have hG00 : (Hᴴ * H) 0 0 = (N : ℂ) := by
    have h := congrFun (congrFun (uplinkChannel_conjTranspose_mul_self N c f dA d₁ θ₁) 0) 0
    simpa [H, Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  have hG11 : (Hᴴ * H) 1 1 = (N : ℂ) := by
    have h := congrFun (congrFun (uplinkChannel_conjTranspose_mul_self N c f dA d₂ θ₂) 0) 0
    simpa [H, Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  have hG10 : (Hᴴ * H) 1 0 = z := by
    simp [H, z, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hG01 : (Hᴴ * H) 0 1 = star z := by
    simp only [H, z, Matrix.mul_apply, Matrix.conjTranspose_apply,
      uplinkChannelMatrix_apply_zero, uplinkChannelMatrix_apply_one, star_sum, star_mul',
      star_star]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  have hQG00 : (Q * (Hᴴ * H)) 0 0 = ((P₁ : ℝ) : ℂ) * (N : ℂ) := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Q, macTransmitCov_apply_zero_zero, macTransmitCov_apply_zero_one, zero_mul,
      add_zero, hG00]
  have hQG11 : (Q * (Hᴴ * H)) 1 1 = ((P₂ : ℝ) : ℂ) * (N : ℂ) := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Q, macTransmitCov_apply_one_zero, macTransmitCov_apply_one_one, zero_mul,
      zero_add, hG11]
  have hQG01 : (Q * (Hᴴ * H)) 0 1 = ((P₁ : ℝ) : ℂ) * star z := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Q, macTransmitCov_apply_zero_zero, macTransmitCov_apply_zero_one, zero_mul,
      add_zero, hG01]
  have hQG10 : (Q * (Hᴴ * H)) 1 0 = ((P₂ : ℝ) : ℂ) * z := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Q, macTransmitCov_apply_one_zero, macTransmitCov_apply_one_one, zero_mul,
      zero_add, hG10]
  rw [Matrix.det_fin_two]
  have h00 : ((1 : Matrix (Fin 2) (Fin 2) ℂ) + a • (Q * (Hᴴ * H))) 0 0 =
      ((1 + P₁ * (N : ℝ) / σSq : ℝ) : ℂ) := by
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, hQG00, a]
    push_cast
    ring
  have h11 : ((1 : Matrix (Fin 2) (Fin 2) ℂ) + a • (Q * (Hᴴ * H))) 1 1 =
      ((1 + P₂ * (N : ℝ) / σSq : ℝ) : ℂ) := by
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, hQG11, a]
    push_cast
    ring
  have h01 : ((1 : Matrix (Fin 2) (Fin 2) ℂ) + a • (Q * (Hᴴ * H))) 0 1 =
      a * ((P₁ : ℝ) : ℂ) * star z := by
    simp only [Matrix.add_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), zero_add,
      Matrix.smul_apply, smul_eq_mul, hQG01]
    ring
  have h10 : ((1 : Matrix (Fin 2) (Fin 2) ℂ) + a • (Q * (Hᴴ * H))) 1 0 =
      a * ((P₂ : ℝ) : ℂ) * z := by
    simp only [Matrix.add_apply, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), zero_add,
      Matrix.smul_apply, smul_eq_mul, hQG10]
    ring
  rw [h00, h11, h01, h10]
  have hnorm : star z * z = (Complex.normSq z : ℂ) := by
    rw [star_def, mul_comm, Complex.mul_conj]
  calc
    ((1 + P₁ * (N : ℝ) / σSq : ℝ) : ℂ) * ((1 + P₂ * (N : ℝ) / σSq : ℝ) : ℂ) -
        a * ((P₁ : ℝ) : ℂ) * star z * (a * ((P₂ : ℝ) : ℂ) * z)
      = ((1 + P₁ * (N : ℝ) / σSq : ℝ) : ℂ) * ((1 + P₂ * (N : ℝ) / σSq : ℝ) : ℂ) -
          (a ^ 2 * ((P₁ : ℝ) : ℂ) * ((P₂ : ℝ) : ℂ)) * (star z * z) := by ring
    _ = ((1 + P₁ * (N : ℝ) / σSq : ℝ) : ℂ) * ((1 + P₂ * (N : ℝ) / σSq : ℝ) : ℂ) -
          ((P₁ * P₂ / σSq ^ 2 : ℝ) : ℂ) * (Complex.normSq z : ℂ) := by
      rw [hnorm]
      congr 2
      dsimp only [a]
      push_cast
      ring

private theorem normSq_uplinkChannel_inner_le (N : ℕ) (c f dA d₁ θ₁ d₂ θ₂ : ℝ) :
    Complex.normSq
      (((uplinkChannel N c f dA d₂ θ₂)ᴴ * uplinkChannel N c f dA d₁ θ₁) 0 0) ≤
      (N : ℝ) ^ 2 := by
  let z : ℂ := ((uplinkChannel N c f dA d₂ θ₂)ᴴ * uplinkChannel N c f dA d₁ θ₁) 0 0
  have hnorm : ‖z‖ ≤ (N : ℝ) := by
    calc
      ‖z‖ = ‖∑ n : Fin N,
          star (uplinkChannel N c f dA d₂ θ₂ n 0) * uplinkChannel N c f dA d₁ θ₁ n 0‖ := by
        simp only [z, Matrix.mul_apply, Matrix.conjTranspose_apply]
      _ ≤ ∑ n : Fin N,
          ‖star (uplinkChannel N c f dA d₂ θ₂ n 0) * uplinkChannel N c f dA d₁ θ₁ n 0‖ :=
        norm_sum_le _ _
      _ = (N : ℝ) := by
        simp only [norm_mul, norm_star, norm_uplinkChannel_apply, mul_one, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Complex.normSq_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg z) hnorm 2

/-- Global optimality of channel orthogonalization for the cooperative MIMO MAC sum-rate upper
bound: `\log_2 \det(\mathbf{I}_N + \sigma^{-2} \mathbf{H}_{ul} \mathbf{Q}_{ul} \mathbf{H}_{ul}^H)
\le \log_2(1 + P_1 N / \sigma^2) + \log_2(1 + P_2 N / \sigma^2)`. -/
theorem mimoCoopSumBound_le_orthogonal
    {N : ℕ} {c f dA d₁ θ₁ d₂ θ₂ P₁ P₂ σSq : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hσ : 0 < σSq) :
    Real.logb 2
      ((1 : Matrix (Fin N) (Fin N) ℂ) +
        ((1 / σSq : ℝ) : ℂ) •
          (uplinkChannelMatrix N c f dA d₁ θ₁ d₂ θ₂ * macTransmitCov P₁ P₂ *
            (uplinkChannelMatrix N c f dA d₁ θ₁ d₂ θ₂)ᴴ)).det.re ≤
      awgnCapacity N P₁ σSq + awgnCapacity N P₂ σSq := by
  rw [mimoCoopDeterminant_eq]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, awgnCapacity_apply]
  let z : ℂ := ((uplinkChannel N c f dA d₂ θ₂)ᴴ * uplinkChannel N c f dA d₁ θ₁) 0 0
  let A : ℝ := 1 + P₁ * (N : ℝ) / σSq
  let B : ℝ := 1 + P₂ * (N : ℝ) / σSq
  let C : ℝ := P₁ * P₂ / σSq ^ 2
  have hA : 0 < A := by
    have : 0 ≤ P₁ * (N : ℝ) / σSq := div_nonneg (mul_nonneg hP₁ (Nat.cast_nonneg N)) hσ.le
    linarith
  have hB : 0 < B := by
    have : 0 ≤ P₂ * (N : ℝ) / σSq := div_nonneg (mul_nonneg hP₂ (Nat.cast_nonneg N)) hσ.le
    linarith
  have hC : 0 ≤ C := div_nonneg (mul_nonneg hP₁ hP₂) (sq_nonneg σSq)
  have hz_le : Complex.normSq z ≤ (N : ℝ) ^ 2 := normSq_uplinkChannel_inner_le N c f dA d₁ θ₁ d₂ θ₂
  have hdet_pos : 0 < A * B - C * Complex.normSq z := by
    have h1 : C * Complex.normSq z ≤ C * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hz_le hC
    have h2 : A * B - C * (N : ℝ) ^ 2 = 1 + (P₁ + P₂) * (N : ℝ) / σSq := by
      dsimp only [A, B, C]
      ring
    have h3 : 0 ≤ (P₁ + P₂) * (N : ℝ) / σSq :=
      div_nonneg (mul_nonneg (add_nonneg hP₁ hP₂) (Nat.cast_nonneg N)) hσ.le
    linarith
  have hdet_le : A * B - C * Complex.normSq z ≤ A * B := by
    have : 0 ≤ C * Complex.normSq z := mul_nonneg hC (Complex.normSq_nonneg z)
    linarith
  rw [← Real.logb_mul hA.ne' hB.ne']
  exact (Real.logb_le_logb one_lt_two hdet_pos (mul_pos hA hB)).mpr hdet_le

/-- When `\mathbf{h}_{ul,2}^H \mathbf{h}_{ul,1} = 0`, the cooperative MIMO MAC sum-rate bound
equals the sum of the two single-user AWGN capacities. -/
theorem mimoCoopSumBound_eq_orthogonal_of_inner_eq_zero
    {N : ℕ} {c f dA d₁ θ₁ d₂ θ₂ P₁ P₂ σSq : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hσ : 0 < σSq)
    (horth : ((uplinkChannel N c f dA d₂ θ₂)ᴴ * uplinkChannel N c f dA d₁ θ₁) 0 0 = 0) :
    Real.logb 2
      ((1 : Matrix (Fin N) (Fin N) ℂ) +
        ((1 / σSq : ℝ) : ℂ) •
          (uplinkChannelMatrix N c f dA d₁ θ₁ d₂ θ₂ * macTransmitCov P₁ P₂ *
            (uplinkChannelMatrix N c f dA d₁ θ₁ d₂ θ₂)ᴴ)).det.re =
      awgnCapacity N P₁ σSq + awgnCapacity N P₂ σSq := by
  rw [mimoCoopDeterminant_eq, horth]
  simp only [Complex.normSq_zero, Complex.ofReal_zero, mul_zero, sub_zero, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, awgnCapacity_apply]
  have hA : (1 + P₁ * (N : ℝ) / σSq) ≠ 0 := by
    have : 0 ≤ P₁ * (N : ℝ) / σSq := div_nonneg (mul_nonneg hP₁ (Nat.cast_nonneg N)) hσ.le
    linarith
  have hB : (1 + P₂ * (N : ℝ) / σSq) ≠ 0 := by
    have : 0 ≤ P₂ * (N : ℝ) / σSq := div_nonneg (mul_nonneg hP₂ (Nat.cast_nonneg N)) hσ.le
    linarith
  rw [← Real.logb_mul hA hB]

/-- For strictly positive user powers `P₁, P₂ > 0`, the cooperative MIMO MAC sum-rate upper bound
attains `\log_2(1 + P_1 N/\sigma^2) + \log_2(1 + P_2 N/\sigma^2)` if and only if the two uplink
channels are orthogonal (`\mathbf{h}_{ul,2}^H \mathbf{h}_{ul,1} = 0`). -/
theorem mimoCoopSumBound_eq_orthogonal_iff
    {N : ℕ} {c f dA d₁ θ₁ d₂ θ₂ P₁ P₂ σSq : ℝ}
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hσ : 0 < σSq) :
    Real.logb 2
      ((1 : Matrix (Fin N) (Fin N) ℂ) +
        ((1 / σSq : ℝ) : ℂ) •
          (uplinkChannelMatrix N c f dA d₁ θ₁ d₂ θ₂ * macTransmitCov P₁ P₂ *
            (uplinkChannelMatrix N c f dA d₁ θ₁ d₂ θ₂)ᴴ)).det.re =
      awgnCapacity N P₁ σSq + awgnCapacity N P₂ σSq ↔
    ((uplinkChannel N c f dA d₂ θ₂)ᴴ * uplinkChannel N c f dA d₁ θ₁) 0 0 = 0 := by
  refine ⟨fun heq ↦ ?_, mimoCoopSumBound_eq_orthogonal_of_inner_eq_zero hP₁.le hP₂.le hσ⟩
  rw [mimoCoopDeterminant_eq] at heq
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, awgnCapacity_apply] at heq
  let z : ℂ := ((uplinkChannel N c f dA d₂ θ₂)ᴴ * uplinkChannel N c f dA d₁ θ₁) 0 0
  let A : ℝ := 1 + P₁ * (N : ℝ) / σSq
  let B : ℝ := 1 + P₂ * (N : ℝ) / σSq
  let C : ℝ := P₁ * P₂ / σSq ^ 2
  have hA : 0 < A := by
    have : 0 ≤ P₁ * (N : ℝ) / σSq := div_nonneg (mul_nonneg hP₁.le (Nat.cast_nonneg N)) hσ.le
    linarith
  have hB : 0 < B := by
    have : 0 ≤ P₂ * (N : ℝ) / σSq := div_nonneg (mul_nonneg hP₂.le (Nat.cast_nonneg N)) hσ.le
    linarith
  have hC : 0 < C := div_pos (mul_pos hP₁ hP₂) (sq_pos_of_pos hσ)
  have hz_le : Complex.normSq z ≤ (N : ℝ) ^ 2 := normSq_uplinkChannel_inner_le N c f dA d₁ θ₁ d₂ θ₂
  have hdet_pos : 0 < A * B - C * Complex.normSq z := by
    have h1 : C * Complex.normSq z ≤ C * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hz_le hC.le
    have h2 : A * B - C * (N : ℝ) ^ 2 = 1 + (P₁ + P₂) * (N : ℝ) / σSq := by
      dsimp only [A, B, C]
      ring
    have h3 : 0 ≤ (P₁ + P₂) * (N : ℝ) / σSq :=
      div_nonneg (mul_nonneg (add_nonneg hP₁.le hP₂.le) (Nat.cast_nonneg N)) hσ.le
    linarith
  rw [← Real.logb_mul hA.ne' hB.ne'] at heq
  have harg : A * B - C * Complex.normSq z = A * B :=
    Real.logb_injOn_pos one_lt_two hdet_pos (mul_pos hA hB) heq
  have hmul_zero : C * Complex.normSq z = 0 := by linarith
  have hnormSq_zero : Complex.normSq z = 0 := (mul_eq_zero.mp hmul_zero).resolve_left hC.ne'
  exact Complex.normSq_eq_zero.mp hnormSq_zero

/-- Capacity region of the two-user multiple access channel (MAC) aided by movable signals,
characterized by the single-user rectangular bounds
`0 \le R_k \le \log_2(1 + P_k N / \sigma^2)` for `k = 1, 2`. -/
def macCapacityRegion (N : ℕ) (P₁ P₂ σSq : ℝ) : Set (ℝ × ℝ) :=
  {r | 0 ≤ r.1 ∧ r.1 ≤ awgnCapacity N P₁ σSq ∧ 0 ≤ r.2 ∧ r.2 ≤ awgnCapacity N P₂ σSq}

/-- Unapplied definitional equality for `macCapacityRegion`. -/
theorem macCapacityRegion_def :
    macCapacityRegion = fun N P₁ P₂ σSq ↦
      {r | 0 ≤ r.1 ∧ r.1 ≤ awgnCapacity N P₁ σSq ∧ 0 ≤ r.2 ∧ r.2 ≤ awgnCapacity N P₂ σSq} := by
  unfold macCapacityRegion
  rfl

/-- Membership characterization for `macCapacityRegion`. -/
@[simp]
theorem mem_macCapacityRegion_iff (N : ℕ) (P₁ P₂ σSq : ℝ) (r : ℝ × ℝ) :
    r ∈ macCapacityRegion N P₁ P₂ σSq ↔
      0 ≤ r.1 ∧ r.1 ≤ awgnCapacity N P₁ σSq ∧ 0 ≤ r.2 ∧ r.2 ≤ awgnCapacity N P₂ σSq := by
  unfold macCapacityRegion
  rfl

/-! ### MAC Matched Filtering Achievability and Sum-Rate Capacity -/

/-- Base station matched-filter output `\mathbf{z} = \mathbf{H}_{ul}^H \mathbf{y}_{ul} \in
\mathbb{C}^{2 \times 1}` for the two-user MAC. -/
noncomputable def matchedFilterOutput
    (N : ℕ) (c f dA d₁ θ₁ d₂ θ₂ : ℝ) (yVec : Matrix (Fin N) (Fin 1) ℂ) :
    Matrix (Fin 2) (Fin 1) ℂ :=
  (uplinkChannelMatrix N c f dA d₁ θ₁ d₂ θ₂)ᴴ * yVec

/-- Unapplied definitional equality for `matchedFilterOutput`. -/
theorem matchedFilterOutput_def :
    matchedFilterOutput = fun N c f dA d₁ θ₁ d₂ θ₂ yVec ↦
      (uplinkChannelMatrix N c f dA d₁ θ₁ d₂ θ₂)ᴴ * yVec := by
  unfold matchedFilterOutput
  rfl

/-- Evaluation lemma for `matchedFilterOutput`. -/
@[simp]
theorem matchedFilterOutput_apply
    (N : ℕ) (c f dA d₁ θ₁ d₂ θ₂ : ℝ) (yVec : Matrix (Fin N) (Fin 1) ℂ) :
    matchedFilterOutput N c f dA d₁ θ₁ d₂ θ₂ yVec =
      (uplinkChannelMatrix N c f dA d₁ θ₁ d₂ θ₂)ᴴ * yVec := by
  unfold matchedFilterOutput
  rfl

/-- Interference-free symbol recovery under uplink matched filtering: when
`\mathbf{h}_{ul,2}^H \mathbf{h}_{ul,1} = 0`, the matched-filter outputs decouple into
`z_1 = N x_{ul,1} + \mathbf{h}_{ul,1}^H \mathbf{n}_{ul}` and
`z_2 = N x_{ul,2} + \mathbf{h}_{ul,2}^H \mathbf{n}_{ul}`. -/
theorem matchedFilter_interference_free
    {N : ℕ} {c f dA d₁ θ₁ d₂ θ₂ : ℝ} (x₁ x₂ : ℂ) (nVec : Matrix (Fin N) (Fin 1) ℂ)
    (horth : ((uplinkChannel N c f dA d₂ θ₂)ᴴ * uplinkChannel N c f dA d₁ θ₁) 0 0 = 0) :
    matchedFilterOutput N c f dA d₁ θ₁ d₂ θ₂
        (uplinkReceivedSignal N c f dA d₁ θ₁ d₂ θ₂ x₁ x₂ nVec) 0 0 =
      (N : ℂ) * x₁ + ((uplinkChannel N c f dA d₁ θ₁)ᴴ * nVec) 0 0 ∧
    matchedFilterOutput N c f dA d₁ θ₁ d₂ θ₂
        (uplinkReceivedSignal N c f dA d₁ θ₁ d₂ θ₂ x₁ x₂ nVec) 1 0 =
      (N : ℂ) * x₂ + ((uplinkChannel N c f dA d₂ θ₂)ᴴ * nVec) 0 0 := by
  have h11 : ∑ n : Fin N,
      star (uplinkChannel N c f dA d₁ θ₁ n 0) * uplinkChannel N c f dA d₁ θ₁ n 0 = (N : ℂ) := by
    have h := congrFun (congrFun (uplinkChannel_conjTranspose_mul_self N c f dA d₁ θ₁) 0) 0
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  have h22 : ∑ n : Fin N,
      star (uplinkChannel N c f dA d₂ θ₂ n 0) * uplinkChannel N c f dA d₂ θ₂ n 0 = (N : ℂ) := by
    have h := congrFun (congrFun (uplinkChannel_conjTranspose_mul_self N c f dA d₂ θ₂) 0) 0
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  have h21 : ∑ n : Fin N,
      star (uplinkChannel N c f dA d₂ θ₂ n 0) * uplinkChannel N c f dA d₁ θ₁ n 0 = 0 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using horth
  have h12 : ∑ n : Fin N,
      star (uplinkChannel N c f dA d₁ θ₁ n 0) * uplinkChannel N c f dA d₂ θ₂ n 0 = 0 := by
    have hstar : star (∑ n : Fin N,
        star (uplinkChannel N c f dA d₂ θ₂ n 0) * uplinkChannel N c f dA d₁ θ₁ n 0) = 0 := by
      rw [h21, star_zero]
    rw [star_sum] at hstar
    have heq : (∑ n : Fin N,
        star (uplinkChannel N c f dA d₁ θ₁ n 0) * uplinkChannel N c f dA d₂ θ₂ n 0) =
        ∑ n : Fin N, star (star (uplinkChannel N c f dA d₂ θ₂ n 0) *
          uplinkChannel N c f dA d₁ θ₁ n 0) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [star_mul', star_star]
      ring
    rw [heq, hstar]
  constructor
  · rw [matchedFilterOutput_apply, uplinkReceivedSignal_def]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, uplinkChannelMatrix_apply_zero,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    have hs1 : (∑ n : Fin N,
        star (uplinkChannel N c f dA d₁ θ₁ n 0) * (x₁ * uplinkChannel N c f dA d₁ θ₁ n 0)) =
        (N : ℂ) * x₁ := by
      have : (∑ n : Fin N,
          star (uplinkChannel N c f dA d₁ θ₁ n 0) * (x₁ * uplinkChannel N c f dA d₁ θ₁ n 0)) =
          x₁ * ∑ n : Fin N,
            star (uplinkChannel N c f dA d₁ θ₁ n 0) * uplinkChannel N c f dA d₁ θ₁ n 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ by ring
      rw [this, h11]
      ring
    have hs2 : (∑ n : Fin N,
        star (uplinkChannel N c f dA d₁ θ₁ n 0) * (x₂ * uplinkChannel N c f dA d₂ θ₂ n 0)) = 0 := by
      have : (∑ n : Fin N,
          star (uplinkChannel N c f dA d₁ θ₁ n 0) * (x₂ * uplinkChannel N c f dA d₂ θ₂ n 0)) =
          x₂ * ∑ n : Fin N,
            star (uplinkChannel N c f dA d₁ θ₁ n 0) * uplinkChannel N c f dA d₂ θ₂ n 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ by ring
      rw [this, h12, mul_zero]
    rw [hs1, hs2, add_zero]
  · rw [matchedFilterOutput_apply, uplinkReceivedSignal_def]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, uplinkChannelMatrix_apply_one,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    have hs1 : (∑ n : Fin N,
        star (uplinkChannel N c f dA d₂ θ₂ n 0) * (x₁ * uplinkChannel N c f dA d₁ θ₁ n 0)) = 0 := by
      have : (∑ n : Fin N,
          star (uplinkChannel N c f dA d₂ θ₂ n 0) * (x₁ * uplinkChannel N c f dA d₁ θ₁ n 0)) =
          x₁ * ∑ n : Fin N,
            star (uplinkChannel N c f dA d₂ θ₂ n 0) * uplinkChannel N c f dA d₁ θ₁ n 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ by ring
      rw [this, h21, mul_zero]
    have hs2 : (∑ n : Fin N,
        star (uplinkChannel N c f dA d₂ θ₂ n 0) * (x₂ * uplinkChannel N c f dA d₂ θ₂ n 0)) =
        (N : ℂ) * x₂ := by
      have : (∑ n : Fin N,
          star (uplinkChannel N c f dA d₂ θ₂ n 0) * (x₂ * uplinkChannel N c f dA d₂ θ₂ n 0)) =
          x₂ * ∑ n : Fin N,
            star (uplinkChannel N c f dA d₂ θ₂ n 0) * uplinkChannel N c f dA d₂ θ₂ n 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ by ring
      rw [this, h22]
      ring
    rw [hs1, hs2, zero_add]

/-- Sum-rate capacity of the two-user movable-signal MAC:
`C_{ul} = \log_2(1 + P_1 N / \sigma^2) + \log_2(1 + P_2 N / \sigma^2)`. -/
noncomputable def macSumRateCapacity (N : ℕ) (P₁ P₂ σSq : ℝ) : ℝ :=
  awgnCapacity N P₁ σSq + awgnCapacity N P₂ σSq

/-- Unapplied definitional equality for `macSumRateCapacity`. -/
theorem macSumRateCapacity_def :
    macSumRateCapacity = fun N P₁ P₂ σSq ↦ awgnCapacity N P₁ σSq + awgnCapacity N P₂ σSq := by
  unfold macSumRateCapacity
  rfl

/-- Evaluation lemma for `macSumRateCapacity`. -/
@[simp]
theorem macSumRateCapacity_apply (N : ℕ) (P₁ P₂ σSq : ℝ) :
    macSumRateCapacity N P₁ P₂ σSq = awgnCapacity N P₁ σSq + awgnCapacity N P₂ σSq := by
  unfold macSumRateCapacity
  rfl

/-- Every rate pair in `macCapacityRegion` has sum rate bounded above by `macSumRateCapacity`. -/
theorem macSumRate_le_capacity {N : ℕ} {P₁ P₂ σSq : ℝ} {r : ℝ × ℝ}
    (hr : r ∈ macCapacityRegion N P₁ P₂ σSq) :
    r.1 + r.2 ≤ macSumRateCapacity N P₁ P₂ σSq := by
  rw [mem_macCapacityRegion_iff] at hr
  rw [macSumRateCapacity_apply]
  linarith [hr.2.1, hr.2.2.2]

/-- The simultaneous peak-rate corner point `(\log_2(1 + P_1 N / \sigma^2),
\log_2(1 + P_2 N / \sigma^2))` lies in `macCapacityRegion` and attains `macSumRateCapacity`. -/
theorem cornerPoint_mem_macCapacityRegion {N : ℕ} {P₁ P₂ σSq : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hσ : 0 < σSq) :
    (awgnCapacity N P₁ σSq, awgnCapacity N P₂ σSq) ∈ macCapacityRegion N P₁ P₂ σSq := by
  rw [mem_macCapacityRegion_iff]
  exact ⟨awgnCapacity_nonneg hP₁ hσ, le_rfl, awgnCapacity_nonneg hP₂ hσ, le_rfl⟩

/-! ### Two-User BC Capacity Region, Matched Beamforming, and Sum-Rate Capacity -/

/-- Single-user MISO downlink rate upper bound equals the single-user AWGN capacity with array
gain `N`. -/
theorem misoUpperBound_eq_awgnCapacity (N : ℕ) (c f dA d θ P σSq : ℝ) :
    Real.logb 2
      (1 + ((P / σSq : ℝ) : ℂ) *
        (downlinkChannel N c f dA d θ * (downlinkChannel N c f dA d θ)ᴴ) 0 0).re =
      awgnCapacity N P σSq := by
  rw [downlinkChannel_mul_conjTranspose_self]
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.add_re,
    Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re,
    Complex.natCast_im, mul_zero, sub_zero, awgnCapacity_apply]
  congr 1
  ring

/-- Capacity region of the two-user broadcast channel (BC) aided by movable signals,
parameterized by power splits `0 \le P_1 \le P` with `P_2 = P - P_1`:
`0 \le R_1 \le \log_2(1 + P_1 N / \sigma_1^2)` and
`0 \le R_2 \le \log_2(1 + (P - P_1) N / \sigma_2^2)`. -/
def bcCapacityRegion (N : ℕ) (P σ₁Sq σ₂Sq : ℝ) : Set (ℝ × ℝ) :=
  {r | ∃ P₁, 0 ≤ P₁ ∧ P₁ ≤ P ∧ 0 ≤ r.1 ∧ r.1 ≤ awgnCapacity N P₁ σ₁Sq ∧
    0 ≤ r.2 ∧ r.2 ≤ awgnCapacity N (P - P₁) σ₂Sq}

/-- Unapplied definitional equality for `bcCapacityRegion`. -/
theorem bcCapacityRegion_def :
    bcCapacityRegion = fun N P σ₁Sq σ₂Sq ↦
      {r | ∃ P₁, 0 ≤ P₁ ∧ P₁ ≤ P ∧ 0 ≤ r.1 ∧ r.1 ≤ awgnCapacity N P₁ σ₁Sq ∧
        0 ≤ r.2 ∧ r.2 ≤ awgnCapacity N (P - P₁) σ₂Sq} := by
  unfold bcCapacityRegion
  rfl

/-- Membership characterization for `bcCapacityRegion`. -/
@[simp]
theorem mem_bcCapacityRegion_iff (N : ℕ) (P σ₁Sq σ₂Sq : ℝ) (r : ℝ × ℝ) :
    r ∈ bcCapacityRegion N P σ₁Sq σ₂Sq ↔
      ∃ P₁, 0 ≤ P₁ ∧ P₁ ≤ P ∧ 0 ≤ r.1 ∧ r.1 ≤ awgnCapacity N P₁ σ₁Sq ∧
        0 ≤ r.2 ∧ r.2 ≤ awgnCapacity N (P - P₁) σ₂Sq := by
  unfold bcCapacityRegion
  rfl

/-- Downlink matched-beamforming transmit signal `\mathbf{x}_{dl} = \frac{1}{\sqrt{N}}
\mathbf{H}_{dl}^H \mathbf{s} \in \mathbb{C}^{N \times 1}`. -/
noncomputable def matchedBeamformingSignal
    (N : ℕ) (c f dA d₁ θ₁ d₂ θ₂ : ℝ) (sVec : Matrix (Fin 2) (Fin 1) ℂ) :
    Matrix (Fin N) (Fin 1) ℂ :=
  ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) •
    ((downlinkChannelMatrix N c f dA d₁ θ₁ d₂ θ₂)ᴴ * sVec)

/-- Unapplied definitional equality for `matchedBeamformingSignal`. -/
theorem matchedBeamformingSignal_def :
    matchedBeamformingSignal = fun (N : ℕ) c f dA d₁ θ₁ d₂ θ₂ sVec ↦
      ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) •
        ((downlinkChannelMatrix N c f dA d₁ θ₁ d₂ θ₂)ᴴ * sVec) := by
  unfold matchedBeamformingSignal
  rfl

/-- Evaluation lemma for `matchedBeamformingSignal`. -/
@[simp]
theorem matchedBeamformingSignal_apply
    (N : ℕ) (c f dA d₁ θ₁ d₂ θ₂ : ℝ) (sVec : Matrix (Fin 2) (Fin 1) ℂ) :
    matchedBeamformingSignal N c f dA d₁ θ₁ d₂ θ₂ sVec =
      ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) •
        ((downlinkChannelMatrix N c f dA d₁ θ₁ d₂ θ₂)ᴴ * sVec) := by
  unfold matchedBeamformingSignal
  rfl

/-- Interference-free downlink reception and transmit power preservation under matched beamforming:
when `1 \le N` and `\mathbf{h}_{ul,2}^H \mathbf{h}_{ul,1} = 0`, setting
`\mathbf{x}_{dl} = \frac{1}{\sqrt{N}} \mathbf{H}_{dl}^H \mathbf{s}` yields
`y_{dl,1} = \sqrt{N} s_1 + n_{dl,1}`, `y_{dl,2} = \sqrt{N} s_2 + n_{dl,2}`, and
`\mathbf{x}_{dl}^H \mathbf{x}_{dl} = |s_1|^2 + |s_2|^2`. -/
theorem matchedBeamforming_interference_free
    {N : ℕ} {c f dA d₁ θ₁ d₂ θ₂ : ℝ} (sVec : Matrix (Fin 2) (Fin 1) ℂ) (n₁ n₂ : ℂ)
    (hN : 1 ≤ N)
    (horth : ((uplinkChannel N c f dA d₂ θ₂)ᴴ * uplinkChannel N c f dA d₁ θ₁) 0 0 = 0) :
    let xVec := matchedBeamformingSignal N c f dA d₁ θ₁ d₂ θ₂ sVec
    downlinkReceivedSignal N c f dA d₁ θ₁ xVec n₁ =
      ((Real.sqrt (N : ℝ) : ℝ) : ℂ) * sVec 0 0 + n₁ ∧
    downlinkReceivedSignal N c f dA d₂ θ₂ xVec n₂ =
      ((Real.sqrt (N : ℝ) : ℝ) : ℂ) * sVec 1 0 + n₂ ∧
    (xVecᴴ * xVec) 0 0 =
      ((Complex.normSq (sVec 0 0) + Complex.normSq (sVec 1 0) : ℝ) : ℂ) := by
  dsimp only
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
  have hsqrt_sq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
  have h11 : ∑ n : Fin N,
      downlinkChannel N c f dA d₁ θ₁ 0 n * star (downlinkChannel N c f dA d₁ θ₁ 0 n) = (N : ℂ) := by
    have h := congrFun (congrFun (downlinkChannel_mul_conjTranspose_self N c f dA d₁ θ₁) 0) 0
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  have h22 : ∑ n : Fin N,
      downlinkChannel N c f dA d₂ θ₂ 0 n * star (downlinkChannel N c f dA d₂ θ₂ 0 n) = (N : ℂ) := by
    have h := congrFun (congrFun (downlinkChannel_mul_conjTranspose_self N c f dA d₂ θ₂) 0) 0
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  have h12 : ∑ n : Fin N,
      downlinkChannel N c f dA d₁ θ₁ 0 n * star (downlinkChannel N c f dA d₂ θ₂ 0 n) = 0 := by
    have hrec := congrFun (congrFun (downlinkChannel_mul_conjTranspose_eq N c f dA d₁ θ₁ d₂ θ₂) 0) 0
    rw [horth] at hrec
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using hrec
  have h21 : ∑ n : Fin N,
      downlinkChannel N c f dA d₂ θ₂ 0 n * star (downlinkChannel N c f dA d₁ θ₁ 0 n) = 0 := by
    have hstar : star (∑ n : Fin N,
        downlinkChannel N c f dA d₁ θ₁ 0 n * star (downlinkChannel N c f dA d₂ θ₂ 0 n)) = 0 := by
      rw [h12, star_zero]
    rw [star_sum] at hstar
    have heq : (∑ n : Fin N,
        downlinkChannel N c f dA d₂ θ₂ 0 n * star (downlinkChannel N c f dA d₁ θ₁ 0 n)) =
        ∑ n : Fin N, star (downlinkChannel N c f dA d₁ θ₁ 0 n *
          star (downlinkChannel N c f dA d₂ θ₂ 0 n)) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [star_mul', star_star]
      ring
    rw [heq, hstar]
  have hscale : ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) * (N : ℂ) =
      ((Real.sqrt (N : ℝ) : ℝ) : ℂ) := by
    have hr : (1 / Real.sqrt (N : ℝ)) * (N : ℝ) = Real.sqrt (N : ℝ) := by
      calc
        (1 / Real.sqrt (N : ℝ)) * (N : ℝ)
          = (1 / Real.sqrt (N : ℝ)) * (Real.sqrt (N : ℝ) ^ 2) := by rw [hsqrt_sq]
        _ = Real.sqrt (N : ℝ) := by field_simp [hsqrt_ne]
    exact_mod_cast hr
  have hscale_sq : ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) ^ 2 * (N : ℂ) = 1 := by
    have hr : (1 / Real.sqrt (N : ℝ)) ^ 2 * (N : ℝ) = 1 := by
      calc
        (1 / Real.sqrt (N : ℝ)) ^ 2 * (N : ℝ)
          = (1 / Real.sqrt (N : ℝ)) ^ 2 * (Real.sqrt (N : ℝ) ^ 2) := by rw [hsqrt_sq]
        _ = 1 := by field_simp [hsqrt_ne]
    exact_mod_cast hr
  refine ⟨?_, ?_, ?_⟩
  · rw [downlinkReceivedSignal_def, matchedBeamformingSignal_apply]
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.conjTranspose_apply, smul_eq_mul,
      Fin.sum_univ_two, downlinkChannelMatrix_apply_zero, downlinkChannelMatrix_apply_one,
      mul_add, Finset.sum_add_distrib]
    have ht1 : (∑ n : Fin N, downlinkChannel N c f dA d₁ θ₁ 0 n *
        (((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
          (star (downlinkChannel N c f dA d₁ θ₁ 0 n) * sVec 0 0))) =
        ((Real.sqrt (N : ℝ) : ℝ) : ℂ) * sVec 0 0 := by
      have : (∑ n : Fin N, downlinkChannel N c f dA d₁ θ₁ 0 n *
          (((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
            (star (downlinkChannel N c f dA d₁ θ₁ 0 n) * sVec 0 0))) =
          ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
            (∑ n : Fin N, downlinkChannel N c f dA d₁ θ₁ 0 n *
              star (downlinkChannel N c f dA d₁ θ₁ 0 n)) * sVec 0 0 := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ ↦ by ring
      rw [this, h11, hscale]
    have ht2 : (∑ n : Fin N, downlinkChannel N c f dA d₁ θ₁ 0 n *
        (((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
          (star (downlinkChannel N c f dA d₂ θ₂ 0 n) * sVec 1 0))) = 0 := by
      have : (∑ n : Fin N, downlinkChannel N c f dA d₁ θ₁ 0 n *
          (((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
            (star (downlinkChannel N c f dA d₂ θ₂ 0 n) * sVec 1 0))) =
          ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
            (∑ n : Fin N, downlinkChannel N c f dA d₁ θ₁ 0 n *
              star (downlinkChannel N c f dA d₂ θ₂ 0 n)) * sVec 1 0 := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ ↦ by ring
      rw [this, h12, mul_zero, zero_mul]
    rw [ht1, ht2, add_zero]
  · rw [downlinkReceivedSignal_def, matchedBeamformingSignal_apply]
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.conjTranspose_apply, smul_eq_mul,
      Fin.sum_univ_two, downlinkChannelMatrix_apply_zero, downlinkChannelMatrix_apply_one,
      mul_add, Finset.sum_add_distrib]
    have ht1 : (∑ n : Fin N, downlinkChannel N c f dA d₂ θ₂ 0 n *
        (((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
          (star (downlinkChannel N c f dA d₁ θ₁ 0 n) * sVec 0 0))) = 0 := by
      have : (∑ n : Fin N, downlinkChannel N c f dA d₂ θ₂ 0 n *
          (((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
            (star (downlinkChannel N c f dA d₁ θ₁ 0 n) * sVec 0 0))) =
          ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
            (∑ n : Fin N, downlinkChannel N c f dA d₂ θ₂ 0 n *
              star (downlinkChannel N c f dA d₁ θ₁ 0 n)) * sVec 0 0 := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ ↦ by ring
      rw [this, h21, mul_zero, zero_mul]
    have ht2 : (∑ n : Fin N, downlinkChannel N c f dA d₂ θ₂ 0 n *
        (((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
          (star (downlinkChannel N c f dA d₂ θ₂ 0 n) * sVec 1 0))) =
        ((Real.sqrt (N : ℝ) : ℝ) : ℂ) * sVec 1 0 := by
      have : (∑ n : Fin N, downlinkChannel N c f dA d₂ θ₂ 0 n *
          (((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
            (star (downlinkChannel N c f dA d₂ θ₂ 0 n) * sVec 1 0))) =
          ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
            (∑ n : Fin N, downlinkChannel N c f dA d₂ θ₂ 0 n *
              star (downlinkChannel N c f dA d₂ θ₂ 0 n)) * sVec 1 0 := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ ↦ by ring
      rw [this, h22, hscale]
    rw [ht1, ht2, zero_add]
  · rw [matchedBeamformingSignal_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, downlinkChannelMatrix_apply_zero, downlinkChannelMatrix_apply_one,
      star_mul', star_add, star_star]
    let c₀ : ℂ := ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ)
    have hc₀ : star c₀ = c₀ := by
      simp [c₀]
    have hexpand : (∑ n : Fin N,
        (c₀ * (downlinkChannel N c f dA d₁ θ₁ 0 n * star (sVec 0 0) +
          downlinkChannel N c f dA d₂ θ₂ 0 n * star (sVec 1 0))) *
        (c₀ * (star (downlinkChannel N c f dA d₁ θ₁ 0 n) * sVec 0 0 +
          star (downlinkChannel N c f dA d₂ θ₂ 0 n) * sVec 1 0))) =
        c₀ ^ 2 *
          ((∑ n : Fin N, downlinkChannel N c f dA d₁ θ₁ 0 n *
              star (downlinkChannel N c f dA d₁ θ₁ 0 n)) *
            (star (sVec 0 0) * sVec 0 0) +
           (∑ n : Fin N, downlinkChannel N c f dA d₁ θ₁ 0 n *
              star (downlinkChannel N c f dA d₂ θ₂ 0 n)) *
            (star (sVec 0 0) * sVec 1 0) +
           (∑ n : Fin N, downlinkChannel N c f dA d₂ θ₂ 0 n *
              star (downlinkChannel N c f dA d₁ θ₁ 0 n)) *
            (star (sVec 1 0) * sVec 0 0) +
           (∑ n : Fin N, downlinkChannel N c f dA d₂ θ₂ 0 n *
              star (downlinkChannel N c f dA d₂ θ₂ 0 n)) *
            (star (sVec 1 0) * sVec 1 0)) := by
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    change (∑ n : Fin N,
        (star c₀ * (downlinkChannel N c f dA d₁ θ₁ 0 n * star (sVec 0 0) +
          downlinkChannel N c f dA d₂ θ₂ 0 n * star (sVec 1 0))) *
        (c₀ * (star (downlinkChannel N c f dA d₁ θ₁ 0 n) * sVec 0 0 +
          star (downlinkChannel N c f dA d₂ θ₂ 0 n) * sVec 1 0))) = _
    simp only [hc₀]
    rw [hexpand, h11, h12, h21, h22]
    simp only [zero_mul, add_zero]
    have hns0 : star (sVec 0 0) * sVec 0 0 = (Complex.normSq (sVec 0 0) : ℂ) := by
      rw [star_def, mul_comm, Complex.mul_conj]
    have hns1 : star (sVec 1 0) * sVec 1 0 = (Complex.normSq (sVec 1 0) : ℂ) := by
      rw [star_def, mul_comm, Complex.mul_conj]
    rw [hns0, hns1]
    have h12_sum : (N : ℂ) * (Complex.normSq (sVec 0 0) : ℂ) +
        (N : ℂ) * (Complex.normSq (sVec 1 0) : ℂ) =
        (N : ℂ) * ((Complex.normSq (sVec 0 0) + Complex.normSq (sVec 1 0) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h12_sum, ← mul_assoc, hscale_sq, one_mul]

/-- Symmetric-noise broadcast channel sum-rate capacity:
`C_{dl} = 2 \log_2(1 + P N / (2 \sigma^2))`. -/
noncomputable def bcSumRateCapacity (N : ℕ) (P σSq : ℝ) : ℝ :=
  2 * awgnCapacity N (P / 2) σSq

/-- Unapplied definitional equality for `bcSumRateCapacity`. -/
theorem bcSumRateCapacity_def :
    bcSumRateCapacity = fun N P σSq ↦ 2 * awgnCapacity N (P / 2) σSq := by
  unfold bcSumRateCapacity
  rfl

/-- Evaluation lemma for `bcSumRateCapacity`. -/
@[simp]
theorem bcSumRateCapacity_apply (N : ℕ) (P σSq : ℝ) :
    bcSumRateCapacity N P σSq = 2 * awgnCapacity N (P / 2) σSq := by
  unfold bcSumRateCapacity
  rfl

/-- Product-argument identity for the symmetric-noise broadcast channel sum rate:
`\log_2(1 + P_1 N / \sigma^2) + \log_2(1 + (P - P_1) N / \sigma^2) =
\log_2(1 + P N / \sigma^2 + P_1 (P - P_1) N^2 / \sigma^4)`. -/
theorem bcSumRate_symmetric_rewrite {N : ℕ} {P P₁ σSq : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₁P : P₁ ≤ P) (hσ : 0 < σSq) :
    awgnCapacity N P₁ σSq + awgnCapacity N (P - P₁) σSq =
      Real.logb 2 (1 + P * (N : ℝ) / σSq + P₁ * (P - P₁) * (N : ℝ) ^ 2 / σSq ^ 2) := by
  simp only [awgnCapacity_apply]
  have h1 : (1 + P₁ * (N : ℝ) / σSq) ≠ 0 := by
    have : 0 ≤ P₁ * (N : ℝ) / σSq := div_nonneg (mul_nonneg hP₁ (Nat.cast_nonneg N)) hσ.le
    linarith
  have h2 : (1 + (P - P₁) * (N : ℝ) / σSq) ≠ 0 := by
    have : 0 ≤ (P - P₁) * (N : ℝ) / σSq :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hP₁P) (Nat.cast_nonneg N)) hσ.le
    linarith
  rw [← Real.logb_mul h1 h2]
  congr 1
  ring

/-- Global upper bound on the symmetric-noise broadcast channel sum rate over all feasible
power splits `0 \le P_1 \le P`:
`\log_2(1 + P_1 N / \sigma^2) + \log_2(1 + (P - P_1) N / \sigma^2) \le C_{dl}`. -/
theorem bcSumRate_le_capacity {N : ℕ} {P P₁ σSq : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₁P : P₁ ≤ P) (hσ : 0 < σSq) :
    awgnCapacity N P₁ σSq + awgnCapacity N (P - P₁) σSq ≤ bcSumRateCapacity N P σSq := by
  have hP : 0 ≤ P := le_trans hP₁ hP₁P
  have hhalf₁ : 0 ≤ P / 2 := div_nonneg hP (by norm_num)
  have hhalf₂ : P / 2 ≤ P := half_le_self hP
  rw [bcSumRate_symmetric_rewrite hP₁ hP₁P hσ]
  have hrhs : bcSumRateCapacity N P σSq =
      Real.logb 2
        (1 + P * (N : ℝ) / σSq + (P / 2) * (P - P / 2) * (N : ℝ) ^ 2 / σSq ^ 2) := by
    rw [bcSumRateCapacity_apply, ← bcSumRate_symmetric_rewrite hhalf₁ hhalf₂ hσ]
    have heq : P - P / 2 = P / 2 := by ring
    rw [heq]
    ring
  rw [hrhs]
  have hpos₁ : 0 < 1 + P * (N : ℝ) / σSq + P₁ * (P - P₁) * (N : ℝ) ^ 2 / σSq ^ 2 := by
    have ht1 : 0 ≤ P * (N : ℝ) / σSq := div_nonneg (mul_nonneg hP (Nat.cast_nonneg N)) hσ.le
    have ht2 : 0 ≤ P₁ * (P - P₁) * (N : ℝ) ^ 2 / σSq ^ 2 :=
      div_nonneg (mul_nonneg (mul_nonneg hP₁ (sub_nonneg.mpr hP₁P)) (sq_nonneg _)) (sq_nonneg σSq)
    linarith
  have hpos₂ : 0 < 1 + P * (N : ℝ) / σSq + (P / 2) * (P - P / 2) * (N : ℝ) ^ 2 / σSq ^ 2 := by
    have ht1 : 0 ≤ P * (N : ℝ) / σSq := div_nonneg (mul_nonneg hP (Nat.cast_nonneg N)) hσ.le
    have ht2 : 0 ≤ (P / 2) * (P - P / 2) * (N : ℝ) ^ 2 / σSq ^ 2 :=
      div_nonneg (mul_nonneg (mul_nonneg hhalf₁ (sub_nonneg.mpr hhalf₂)) (sq_nonneg _))
        (sq_nonneg σSq)
    linarith
  refine (Real.logb_le_logb one_lt_two hpos₁ hpos₂).mpr ?_
  have hquad : 0 ≤ (P₁ - P / 2) ^ 2 * ((N : ℝ) ^ 2 / σSq ^ 2) :=
    mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (sq_nonneg σSq))
  have hid : (1 + P * (N : ℝ) / σSq + (P / 2) * (P - P / 2) * (N : ℝ) ^ 2 / σSq ^ 2) -
      (1 + P * (N : ℝ) / σSq + P₁ * (P - P₁) * (N : ℝ) ^ 2 / σSq ^ 2) =
      (P₁ - P / 2) ^ 2 * ((N : ℝ) ^ 2 / σSq ^ 2) := by ring
  linarith

/-- For `1 \le N`, equality in the symmetric-noise broadcast channel sum-rate bound holds if and
only if equal power allocation `P_1 = P / 2` is used. -/
theorem bcSumRate_eq_capacity_iff {N : ℕ} {P P₁ σSq : ℝ}
    (hN : 1 ≤ N) (hP₁ : 0 ≤ P₁) (hP₁P : P₁ ≤ P) (hσ : 0 < σSq) :
    awgnCapacity N P₁ σSq + awgnCapacity N (P - P₁) σSq = bcSumRateCapacity N P σSq ↔
      P₁ = P / 2 := by
  have hP : 0 ≤ P := le_trans hP₁ hP₁P
  have hhalf₁ : 0 ≤ P / 2 := div_nonneg hP (by norm_num)
  have hhalf₂ : P / 2 ≤ P := half_le_self hP
  rw [bcSumRate_symmetric_rewrite hP₁ hP₁P hσ]
  have hrhs : bcSumRateCapacity N P σSq =
      Real.logb 2
        (1 + P * (N : ℝ) / σSq + (P / 2) * (P - P / 2) * (N : ℝ) ^ 2 / σSq ^ 2) := by
    rw [bcSumRateCapacity_apply, ← bcSumRate_symmetric_rewrite hhalf₁ hhalf₂ hσ]
    have heq : P - P / 2 = P / 2 := by ring
    rw [heq]
    ring
  rw [hrhs]
  have hpos₁ : 0 < 1 + P * (N : ℝ) / σSq + P₁ * (P - P₁) * (N : ℝ) ^ 2 / σSq ^ 2 := by
    have ht1 : 0 ≤ P * (N : ℝ) / σSq := div_nonneg (mul_nonneg hP (Nat.cast_nonneg N)) hσ.le
    have ht2 : 0 ≤ P₁ * (P - P₁) * (N : ℝ) ^ 2 / σSq ^ 2 :=
      div_nonneg (mul_nonneg (mul_nonneg hP₁ (sub_nonneg.mpr hP₁P)) (sq_nonneg _)) (sq_nonneg σSq)
    linarith
  have hpos₂ : 0 < 1 + P * (N : ℝ) / σSq + (P / 2) * (P - P / 2) * (N : ℝ) ^ 2 / σSq ^ 2 := by
    have ht1 : 0 ≤ P * (N : ℝ) / σSq := div_nonneg (mul_nonneg hP (Nat.cast_nonneg N)) hσ.le
    have ht2 : 0 ≤ (P / 2) * (P - P / 2) * (N : ℝ) ^ 2 / σSq ^ 2 :=
      div_nonneg (mul_nonneg (mul_nonneg hhalf₁ (sub_nonneg.mpr hhalf₂)) (sq_nonneg _))
        (sq_nonneg σSq)
    linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcoeff : 0 < (N : ℝ) ^ 2 / σSq ^ 2 := div_pos (sq_pos_of_pos hNpos) (sq_pos_of_pos hσ)
  have hid : (1 + P * (N : ℝ) / σSq + (P / 2) * (P - P / 2) * (N : ℝ) ^ 2 / σSq ^ 2) -
      (1 + P * (N : ℝ) / σSq + P₁ * (P - P₁) * (N : ℝ) ^ 2 / σSq ^ 2) =
      (P₁ - P / 2) ^ 2 * ((N : ℝ) ^ 2 / σSq ^ 2) := by ring
  constructor
  · intro heq
    have harg := Real.logb_injOn_pos one_lt_two hpos₁ hpos₂ heq
    have hzero : (P₁ - P / 2) ^ 2 * ((N : ℝ) ^ 2 / σSq ^ 2) = 0 := by linarith
    have hsq : (P₁ - P / 2) ^ 2 = 0 := (mul_eq_zero.mp hzero).resolve_right hcoeff.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro hp
    subst hp
    rfl

/-- Every power-split boundary pair `(\log_2(1 + P_1 N/\sigma_1^2),
\log_2(1 + (P - P_1) N/\sigma_2^2))` with `0 \le P_1 \le P` belongs to `bcCapacityRegion`. -/
theorem bcBoundaryPoint_mem_bcCapacityRegion {N : ℕ} {P P₁ σ₁Sq σ₂Sq : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₁P : P₁ ≤ P) (hσ₁ : 0 < σ₁Sq) (hσ₂ : 0 < σ₂Sq) :
    (awgnCapacity N P₁ σ₁Sq, awgnCapacity N (P - P₁) σ₂Sq) ∈
      bcCapacityRegion N P σ₁Sq σ₂Sq := by
  rw [mem_bcCapacityRegion_iff]
  exact ⟨P₁, hP₁, hP₁P, awgnCapacity_nonneg hP₁ hσ₁, le_rfl,
    awgnCapacity_nonneg (sub_nonneg.mpr hP₁P) hσ₂, le_rfl⟩

/-- Every rate pair in the symmetric-noise broadcast channel capacity region has sum rate bounded
above by `bcSumRateCapacity N P σSq`. -/
theorem bcSumRate_le_capacity_of_mem {N : ℕ} {P σSq : ℝ} {r : ℝ × ℝ}
    (hr : r ∈ bcCapacityRegion N P σSq σSq) (hσ : 0 < σSq) :
    r.1 + r.2 ≤ bcSumRateCapacity N P σSq := by
  rw [mem_bcCapacityRegion_iff] at hr
  rcases hr with ⟨P₁, hP₁, hP₁P, _, hr₁, _, hr₂⟩
  linarith [@bcSumRate_le_capacity N P P₁ σSq hP₁ hP₁P hσ]

end Papers.arxiv_2601_22358
