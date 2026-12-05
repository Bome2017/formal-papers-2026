module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Carlos Caravaca Gallego, Pini Gurfil, and Hector Rotstein, "Geometric Analysis of Doppler-Based
Navigation with Low Earth Orbit Satellites", arXiv:2609.11296 (v1),
https://arxiv.org/abs/2609.11296 (2026-09-10). Original paper copyright (c) 2026 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2609_11296.Coupling

import Mathlib.Tactic

/-!
# Schur Complement Decomposition, GDOP Inflation, and Collinearity Bounds

Formalization of Section 5 of Carlos Caravaca Gallego, Pini Gurfil, and Hector Rotstein,
*Geometric Analysis of Doppler-Based Navigation with Low Earth Orbit Satellites*
(`arXiv:2609.11296v1`):

1. **Block covariance structure and extra-state monotonicity**: exact block inverse `G_8 = M_8⁻¹`,
   rank-1 covariance inflation `G_8^(7) - G_7 = S⁻¹ • ξ ⊗ ξ ⪰ 0` (strict in directions not
   orthogonal to `ξ`), state-group decompositions for position (`3 × 3`), velocity (`3 × 3`), and
   clock drift (`1 × 1`), and exact GDOP inflation
   `GDOP_8^2 - GDOP_7^2 = (‖ξ‖² + 1) / S = (‖ξ‖² + 1) / (d * (1 - ζ²)) > 0`.
2. **Orthogonal projection interpretation**: `S = ‖P_{H_7^⊥} c‖²` via both the nonsingular Gram
   projector `1 - H_7 (H_7ᵀ H_7)⁻¹ H_7ᵀ` (`M_7 ≻ 0`) and the rank-independent orthogonal projector
   `orthComplementProjMatrix` / `Submodule.starProjection` onto `colSubspace C.jacobian7`
   (`orthSchurComplement`, `orthCollinearityCoeff`).
3. **Collinearity bounds and limiting cases**:
   - impossibility of perfect decorrelation (`0 < ζ²`, unconditionally via `orthCollinearityCoeff`
     and under `M_7 ≻ 0` via `collinearityCoeff`) whenever a satellite lies above the horizon;
   - single-shell collinearity ceiling (`c = c(z; β, χ) • 1`, `det(M_7) = 0`, `det(M_8) = 0`,
     `orthSchurComplement = 0`, and `orthCollinearityCoeff = 1` away from `z = 0, sin χ = 0`);
   - clock-bias variance lower bound `σ_{δ_R}^2 ≥ 1 / d` (with strict inequality when above
     horizon);
   - single-column velocity-`z` comparison `r_{c,z}^2 ≤ ζ²`;
   - sufficient condition `ζ² < 1 / 2` for the 7-state GDOP proxy bound.
4. **Constructive uniform-constellation witnesses**:
   `uniformConstellation_verified` (including horizontal velocity coupling vanishing
   `b_{v,x} = b_{v,y} = 0` from `main.tex:458`) and
   `uniformHorizonInPlaneConstellation_counterexample`.

## Main declarations

* `Constellation.cov8_eq_blockBorder`, `Constellation.cov8_leading7_sub_cov7_eq`,
  `Constellation.cov8_leading7_sub_cov7_posSemidef`, `Constellation.dotProduct_cov7_mulVec_le_cov8`,
  `Constellation.dotProduct_cov7_mulVec_lt_cov8`, `Constellation.gdopSq8_sub_gdopSq7`,
  `Constellation.gdopSq8_sub_gdopSq7_eq_collinearityCoeff`, `Constellation.gdop7_lt_gdop8`.
* `Constellation.posStateEmb`, `Constellation.velStateEmb`, `Constellation.driftStateIdx`,
  `Constellation.cov8_posBlock_sub_cov7`, `Constellation.cov8_posBlock_sub_cov7_posSemidef`,
  `Constellation.cov8_velBlock_sub_cov7`, `Constellation.cov8_velBlock_sub_cov7_posSemidef`,
  `Constellation.cov8_drift_sub_cov7`.
* `Constellation.schurComplement_eq_normSq_orthProj`,
  `Constellation.orthSchurComplement_eq_normSq_orthProj`,
  `Constellation.orthSchurComplement_eq_norm_sq_starProjection`,
  `Constellation.orthCollinearityCoeff_eq_norm_sq_starProjection_div`.
* `Constellation.collinearityCoeff_pos_of_above_horizon`,
  `Constellation.orthCollinearityCoeff_pos_of_above_horizon`.
* `Constellation.clockBiasCol_eq_smul_clockDriftCol_of_uniform`,
  `Constellation.gram7_det_eq_zero_of_uniform`, `Constellation.gram8_det_eq_zero_of_uniform`,
  `Constellation.schurComplement_eq_zero_of_uniform`,
  `Constellation.collinearityCoeff_eq_one_of_uniform`.
* `Constellation.inv_totalClockBiasSensitivity_le_clockBiasVariance`,
  `Constellation.inv_totalClockBiasSensitivity_lt_clockBiasVariance_of_above_horizon`,
  `Constellation.velZClockBiasCorr_sq_le_collinearityCoeff`,
  `Constellation.gdopSq8_sub_gdopSq7_lt_of_collinearityCoeff_lt_half`.
* `Papers.arxiv_2609_11296.uniformConstellation`,
  `Papers.arxiv_2609_11296.uniformConstellation_verified`,
  `Papers.arxiv_2609_11296.uniformHorizonInPlaneConstellation`,
  `Papers.arxiv_2609_11296.uniformHorizonInPlaneConstellation_counterexample`.

## Source correspondence

All references are to `main.tex` (`arXiv:2609.11296v1`):
* Section 5.1 (`\label{eq:G8_schur}`, `\label{thm:covariance_inflation}`,
  `\label{eq:gdop_increase}`):
  `Constellation.cov8_eq_blockBorder`, `Constellation.cov8_leading7_sub_cov7_eq`,
  `Constellation.cov8_leading7_sub_cov7_posSemidef`, `Constellation.gdopSq8_sub_gdopSq7`,
  `Constellation.gdop7_lt_gdop8`.
* Section 5.2 (`\label{thm:S_projection}`, `\label{eq:S_rho}`, `\label{eq:gdop_inflation_final}`,
  `\label{eq:dop_inflation_all}`):
  `Constellation.schurComplement_eq_normSq_orthProj`,
  `Constellation.orthSchurComplement_eq_normSq_orthProj`,
  `Constellation.schurComplement_eq_total_mul_one_sub_collinearityCoeff`,
  `Constellation.gdopSq8_sub_gdopSq7_eq_collinearityCoeff`,
  `Constellation.cov8_posBlock_sub_cov7_posSemidef`,
  `Constellation.cov8_velBlock_sub_cov7_posSemidef`, `Constellation.cov8_drift_sub_cov7`.
* Section 5.3 (`\label{cor:high_collinearity}`, `\label{prop:collinearity_ceiling}`,
  `\label{prop:clock_bias_bounds}`, `\label{eq:rcz_def}`, `\label{cor:proxy_sufficient}`) and
  Section 4.2 line 458:
  `Constellation.collinearityCoeff_pos_of_above_horizon`,
  `Constellation.orthCollinearityCoeff_pos_of_above_horizon`,
  `Constellation.gram7_det_eq_zero_of_uniform`, `Constellation.gram8_det_eq_zero_of_uniform`,
  `Constellation.schurComplement_eq_zero_of_uniform`,
  `Constellation.collinearityCoeff_eq_one_of_uniform`,
  `Constellation.inv_totalClockBiasSensitivity_le_clockBiasVariance`,
  `Constellation.inv_totalClockBiasSensitivity_lt_clockBiasVariance_of_above_horizon`,
  `Constellation.velZClockBiasCorr_sq_le_collinearityCoeff`,
  `Constellation.gdopSq8_sub_gdopSq7_lt_of_collinearityCoeff_lt_half`,
  `uniformConstellation_verified`.
* Formalization note on Proposition 2 (Section 5.3, lines 569–575 of `arXiv:2609.11296v1`):
  see `README.md#formalization-notes`. Specifically, `z^j = z` forces `A_{v,z} = z • A_d` and
  `det(M_7) = 0`, violating Section 5.1's standing assumption `rank(H_7) = 7`, and at `z = 0`,
  `sin χ = 0` (or `N = 0`) the clock-bias column vanishes (`c = 0`, `d = 0`), so `ζ² = 1` holds only
  under the rank-independent orthogonal projector (`orthCollinearityCoeff`) when `N ≥ 1` and
  `0 < z ∨ Real.sin χ ≠ 0`.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2609_11296

namespace Constellation

variable {N : ℕ} (C : Constellation N)

/-! ### 1. Covariance inflation, GDOP increase, and orthogonal projection -/

/-- Exact block Schur-complement inverse of the 8-state information matrix:
`G_8 = blockBorder (G_7 + S⁻¹ • vecMulVec ξ ξ) (-(S⁻¹ • ξ)) S⁻¹`, where `ξ = G_7 *ᵥ b`. -/
theorem cov8_eq_blockBorder (hM8 : C.gram8.PosDef) :
    C.cov8 =
      Matrix.blockBorder
        (C.cov7 + C.schurComplement⁻¹ • Matrix.vecMulVec C.lsCoeffs C.lsCoeffs)
        (-(C.schurComplement⁻¹ • C.lsCoeffs))
        C.schurComplement⁻¹ := by
  rw [C.gram8_def] at hM8
  rw [C.cov8_def, C.cov7_def, C.gram7_def, C.schurComplement_def, C.gram7_def,
    C.couplingVec_def, C.totalClockBiasSensitivity_def, C.lsCoeffs_def, C.gram8_def]
  exact Matrix.inv_borderedGram_eq hM8

/-- Exact rank-1 covariance inflation `G_8^(7) - G_7 = S⁻¹ • vecMulVec ξ ξ` on the 7-state
covariance block when the 8-state information matrix `M_8` is positive definite. -/
theorem cov8_leading7_sub_cov7_eq (hM8 : C.gram8.PosDef) :
    C.cov8.toBlocks₁₁ - C.cov7 =
      C.schurComplement⁻¹ • Matrix.vecMulVec C.lsCoeffs C.lsCoeffs := by
  rw [C.gram8_def] at hM8
  rw [C.cov8_def, C.cov7_def, C.gram7_def, C.schurComplement_def, C.gram7_def,
    C.couplingVec_def, C.totalClockBiasSensitivity_def, C.lsCoeffs_def, C.gram8_def]
  exact Matrix.toBlocks₁₁_inv_borderedGram_sub hM8

/-- **Theorem (Extra-State Monotonicity)**:
Adding the clock-bias column does not decrease the estimation covariance of any of the seven
original navigation states: `G_8^(7) - G_7 ⪰ 0` in the positive semidefinite Loewner order. -/
theorem cov8_leading7_sub_cov7_posSemidef (hM8 : C.gram8.PosDef) :
    (C.cov8.toBlocks₁₁ - C.cov7).PosSemidef := by
  rw [C.gram8_def] at hM8
  rw [C.cov8_def, C.cov7_def, C.gram7_def, C.gram8_def]
  exact Matrix.toBlocks₁₁_inv_borderedGram_sub_posSemidef hM8

/-- Quadratic-form version of Extra-State Monotonicity: for every 7-state direction
`x : State7 → ℝ`, `x ⬝ᵥ (G_7 *ᵥ x) ≤ x ⬝ᵥ (G_8^(7) *ᵥ x)`. -/
theorem dotProduct_cov7_mulVec_le_cov8 (hM8 : C.gram8.PosDef) (x : State7 → ℝ) :
    x ⬝ᵥ (C.cov7 *ᵥ x) ≤ x ⬝ᵥ (C.cov8.toBlocks₁₁ *ᵥ x) := by
  have hnonneg := (C.cov8_leading7_sub_cov7_posSemidef hM8).dotProduct_mulVec_nonneg x
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hnonneg
  exact hnonneg

/-- Strict quadratic-form inflation in any direction `x : State7 → ℝ` not orthogonal to
`ξ = G_7 *ᵥ b`. -/
theorem dotProduct_cov7_mulVec_lt_cov8 (hM8 : C.gram8.PosDef) {x : State7 → ℝ}
    (hx : C.lsCoeffs ⬝ᵥ x ≠ 0) :
    x ⬝ᵥ (C.cov7 *ᵥ x) < x ⬝ᵥ (C.cov8.toBlocks₁₁ *ᵥ x) := by
  have hM8' : (Matrix.borderedGram C.jacobian7 C.clockBiasCol).PosDef := by
    rwa [← C.gram8_def]
  have hS : 0 < C.schurComplement := by
    rw [C.schurComplement_def, C.gram7_def, C.couplingVec_def, C.totalClockBiasSensitivity_def]
    exact Matrix.schurComplement_colGram_pos_of_posDef hM8'
  have houter : (Matrix.vecMulVec C.lsCoeffs C.lsCoeffs) *ᵥ x =
      (C.lsCoeffs ⬝ᵥ x) • C.lsCoeffs := by
    ext i
    rw [Matrix.mulVec, dotProduct, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.vecMulVec_apply]
    ring
  have hdiff : x ⬝ᵥ ((C.cov8.toBlocks₁₁ - C.cov7) *ᵥ x) =
      C.schurComplement⁻¹ * (C.lsCoeffs ⬝ᵥ x) ^ 2 := by
    rw [C.cov8_leading7_sub_cov7_eq hM8, Matrix.smul_mulVec, houter, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm x C.lsCoeffs]
    ring
  have hpos : 0 < x ⬝ᵥ ((C.cov8.toBlocks₁₁ - C.cov7) *ᵥ x) := by
    rw [hdiff]
    exact mul_pos (inv_pos.mpr hS) (sq_pos_of_ne_zero hx)
  rw [Matrix.sub_mulVec, dotProduct_sub, sub_pos] at hpos
  exact hpos

/-- Position-block embedding `Fin 3 → State7` into the first three navigation states. -/
def posStateEmb : Fin 3 → State7 := fun k ↦ Sum.inl (Sum.inl k)

/-- Definitional equation for `Constellation.posStateEmb`. -/
theorem posStateEmb_def : posStateEmb = fun k : Fin 3 ↦ (Sum.inl (Sum.inl k) : State7) := by
  rfl

@[simp, grind =]
theorem posStateEmb_apply (k : Fin 3) : posStateEmb k = Sum.inl (Sum.inl k) := by rfl

/-- Velocity-block embedding `Fin 3 → State7` into states `4..6`. -/
def velStateEmb : Fin 3 → State7 := fun k ↦ Sum.inl (Sum.inr k)

/-- Definitional equation for `Constellation.velStateEmb`. -/
theorem velStateEmb_def : velStateEmb = fun k : Fin 3 ↦ (Sum.inl (Sum.inr k) : State7) := by
  rfl

@[simp, grind =]
theorem velStateEmb_apply (k : Fin 3) : velStateEmb k = Sum.inl (Sum.inr k) := by rfl

/-- Drift-state index `Sum.inr () : State7`. -/
def driftStateIdx : State7 := Sum.inr ()

/-- Definitional equation for `Constellation.driftStateIdx`. -/
@[simp, grind =]
theorem driftStateIdx_def : driftStateIdx = (Sum.inr () : State7) := by rfl

/-- Exact rank-1 covariance inflation on the `3 × 3` position block:
`[G_8]_{pp} - [G_7]_{pp} = S⁻¹ • vecMulVec ξ_p ξ_p`. -/
theorem cov8_posBlock_sub_cov7 (hM8 : C.gram8.PosDef) :
    C.cov8.toBlocks₁₁.submatrix posStateEmb posStateEmb -
        C.cov7.submatrix posStateEmb posStateEmb =
      C.schurComplement⁻¹ •
        Matrix.vecMulVec (C.lsCoeffs ∘ posStateEmb) (C.lsCoeffs ∘ posStateEmb) := by
  rw [C.gram8_def] at hM8
  rw [C.cov8_def, C.cov7_def, C.gram7_def, C.schurComplement_def, C.gram7_def,
    C.couplingVec_def, C.totalClockBiasSensitivity_def, C.lsCoeffs_def, C.gram8_def]
  exact Matrix.submatrix_toBlocks₁₁_inv_borderedGram_sub_eq hM8 posStateEmb

/-- Positive semidefiniteness of position covariance inflation `[G_8]_{pp} - [G_7]_{pp} ⪰ 0`. -/
theorem cov8_posBlock_sub_cov7_posSemidef (hM8 : C.gram8.PosDef) :
    (C.cov8.toBlocks₁₁.submatrix posStateEmb posStateEmb -
      C.cov7.submatrix posStateEmb posStateEmb).PosSemidef := by
  rw [C.gram8_def] at hM8
  rw [C.cov8_def, C.cov7_def, C.gram7_def, C.gram8_def]
  exact Matrix.submatrix_toBlocks₁₁_inv_borderedGram_sub_posSemidef hM8 posStateEmb

/-- Exact rank-1 covariance inflation on the `3 × 3` velocity block:
`[G_8]_{vv} - [G_7]_{vv} = S⁻¹ • vecMulVec ξ_v ξ_v`. -/
theorem cov8_velBlock_sub_cov7 (hM8 : C.gram8.PosDef) :
    C.cov8.toBlocks₁₁.submatrix velStateEmb velStateEmb -
        C.cov7.submatrix velStateEmb velStateEmb =
      C.schurComplement⁻¹ •
        Matrix.vecMulVec (C.lsCoeffs ∘ velStateEmb) (C.lsCoeffs ∘ velStateEmb) := by
  rw [C.gram8_def] at hM8
  rw [C.cov8_def, C.cov7_def, C.gram7_def, C.schurComplement_def, C.gram7_def,
    C.couplingVec_def, C.totalClockBiasSensitivity_def, C.lsCoeffs_def, C.gram8_def]
  exact Matrix.submatrix_toBlocks₁₁_inv_borderedGram_sub_eq hM8 velStateEmb

/-- Positive semidefiniteness of velocity covariance inflation `[G_8]_{vv} - [G_7]_{vv} ⪰ 0`. -/
theorem cov8_velBlock_sub_cov7_posSemidef (hM8 : C.gram8.PosDef) :
    (C.cov8.toBlocks₁₁.submatrix velStateEmb velStateEmb -
      C.cov7.submatrix velStateEmb velStateEmb).PosSemidef := by
  rw [C.gram8_def] at hM8
  rw [C.cov8_def, C.cov7_def, C.gram7_def, C.gram8_def]
  exact Matrix.submatrix_toBlocks₁₁_inv_borderedGram_sub_posSemidef hM8 velStateEmb

/-- Exact variance inflation `[G_8]_{dd} - [G_7]_{dd} = S⁻¹ * ξ_d ^ 2` for the clock-drift state.
-/
theorem cov8_drift_sub_cov7 (hM8 : C.gram8.PosDef) :
    C.cov8 (Sum.inl driftStateIdx) (Sum.inl driftStateIdx) -
        C.cov7 driftStateIdx driftStateIdx =
      C.schurComplement⁻¹ * C.lsCoeffs driftStateIdx ^ 2 := by
  have h := congrArg (fun M : Matrix State7 State7 ℝ ↦ M driftStateIdx driftStateIdx)
    (C.cov8_leading7_sub_cov7_eq hM8)
  change C.cov8.toBlocks₁₁ driftStateIdx driftStateIdx - C.cov7 driftStateIdx driftStateIdx =
    C.schurComplement⁻¹ * C.lsCoeffs driftStateIdx ^ 2
  simpa [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, sq] using h

/-- **Exact GDOP Inflation Identity (Schur Form)**:
`GDOP_8^2 - GDOP_7^2 = (ξ ⬝ᵥ ξ + 1) / S`. -/
theorem gdopSq8_sub_gdopSq7 (hM8 : C.gram8.PosDef) :
    C.gdopSq8 - C.gdopSq7 = (C.lsCoeffs ⬝ᵥ C.lsCoeffs + 1) / C.schurComplement := by
  rw [C.gram8_def] at hM8
  rw [C.gdopSq8_def, C.gdopSq7_def, C.cov8_def, C.cov7_def, C.gram7_def, C.gram8_def,
    C.lsCoeffs_def, C.schurComplement_def, C.gram7_def, C.couplingVec_def,
    C.totalClockBiasSensitivity_def]
  exact Matrix.trace_inv_borderedGram_sub hM8

/-- Strict inequality `GDOP_7 < GDOP_8` whenever the 8-state information matrix is positive
definite. -/
theorem gdop7_lt_gdop8 (hM8 : C.gram8.PosDef) :
    C.gdop7 < C.gdop8 := by
  rw [C.gram8_def] at hM8
  rw [C.gdop7_def, C.gdop8_def, C.gdopSq7_def, C.gdopSq8_def, C.cov7_def, C.cov8_def,
    C.gram7_def, C.gram8_def]
  exact Matrix.sqrt_trace_inv_colGram_lt hM8

/-- **Theorem (Projection Interpretation of the Schur Complement)**:
When `M_7` is positive definite, the Schur complement `S` equals both
`‖orthProjMatrix H_7 *ᵥ c‖²` (with `orthProjMatrix H_7 = 1 - H_7 (H_7ᵀ H_7)⁻¹ H_7ᵀ`) and
`‖c - H_7 *ᵥ ξ‖²`. -/
theorem schurComplement_eq_normSq_orthProj (hM7 : C.gram7.PosDef) :
    (Matrix.orthProjMatrix C.jacobian7 *ᵥ C.clockBiasCol) ⬝ᵥ
        (Matrix.orthProjMatrix C.jacobian7 *ᵥ C.clockBiasCol) = C.schurComplement ∧
      (C.clockBiasCol - C.jacobian7 *ᵥ C.lsCoeffs) ⬝ᵥ
        (C.clockBiasCol - C.jacobian7 *ᵥ C.lsCoeffs) = C.schurComplement := by
  rw [C.gram7_def] at hM7
  rw [C.schurComplement_def, C.gram7_def, C.couplingVec_def, C.totalClockBiasSensitivity_def,
    C.lsCoeffs_def]
  exact ⟨Matrix.dotProduct_orthProjMatrix_mulVec_self hM7 C.clockBiasCol,
    Matrix.dotProduct_orthProj_self hM7 C.clockBiasCol⟩

/-- **Theorem (Rank-Independent Orthogonal Projection Interpretation)**:
Regardless of the rank of `H_7`, the orthogonal-projector Schur complement `C.orthSchurComplement`
equals both `‖C.orthComplementProjMatrix *ᵥ c‖²` and `‖c - H_7 *ᵥ C.orthLsCoeffs‖²`. -/
theorem orthSchurComplement_eq_normSq_orthProj :
    (C.orthComplementProjMatrix *ᵥ C.clockBiasCol) ⬝ᵥ
        (C.orthComplementProjMatrix *ᵥ C.clockBiasCol) = C.orthSchurComplement ∧
      (C.clockBiasCol - C.jacobian7 *ᵥ C.orthLsCoeffs) ⬝ᵥ
        (C.clockBiasCol - C.jacobian7 *ᵥ C.orthLsCoeffs) = C.orthSchurComplement := by
  rw [C.orthComplementProjMatrix_def, C.orthLsCoeffs_def, C.orthSchurComplement_def]
  exact ⟨Matrix.orthSchurComplement_eq_dotProduct_orthComplementProj C.jacobian7 C.clockBiasCol,
    Matrix.orthSchurComplement_eq_dotProduct_residual C.jacobian7 C.clockBiasCol⟩

/-- Euclidean subspace norm identity
`‖(Matrix.colSubspace C.jacobian7)ᗮ.starProjection c‖² = C.orthSchurComplement`
for every constellation regardless of the rank of `H_7`. -/
theorem orthSchurComplement_eq_norm_sq_starProjection :
    ‖(Matrix.colSubspace C.jacobian7)ᗮ.starProjection (WithLp.toLp 2 C.clockBiasCol)‖ ^ 2 =
      C.orthSchurComplement := by
  rw [C.orthSchurComplement_def]
  exact Matrix.norm_sq_starProjection_colSubspace_orthogonal C.jacobian7 C.clockBiasCol

/-- Euclidean subspace norm quotient
`C.orthCollinearityCoeff = ‖(Matrix.colSubspace C.jacobian7).starProjection c‖² / ‖c‖²`
for every constellation regardless of the rank of `H_7`. -/
theorem orthCollinearityCoeff_eq_norm_sq_starProjection_div :
    C.orthCollinearityCoeff =
      ‖(Matrix.colSubspace C.jacobian7).starProjection (WithLp.toLp 2 C.clockBiasCol)‖ ^ 2 /
        ‖WithLp.toLp 2 C.clockBiasCol‖ ^ 2 := by
  rw [C.orthCollinearityCoeff_def]
  exact Matrix.orthCollinearityCoeff_eq_norm_sq_starProjection_div C.jacobian7 C.clockBiasCol

/-- Schur complement factorization `S = d * (1 - ζ²)` whenever `d ≠ 0`. -/
theorem schurComplement_eq_total_mul_one_sub_collinearityCoeff
    (hd : C.totalClockBiasSensitivity ≠ 0) :
    C.schurComplement = C.totalClockBiasSensitivity * (1 - C.collinearityCoeff) := by
  rw [C.totalClockBiasSensitivity_def] at hd
  rw [C.schurComplement_def, C.gram7_def, C.couplingVec_def, C.totalClockBiasSensitivity_def,
    C.collinearityCoeff_def]
  exact Matrix.schurComplement_eq_mul_one_sub_collinearityCoeff C.jacobian7 hd

/-- Unconditional orthogonal-projector Schur complement factorization
`C.orthSchurComplement = d * (1 - C.orthCollinearityCoeff)` whenever `d ≠ 0`. -/
theorem orthSchurComplement_eq_total_mul_one_sub_orthCollinearityCoeff
    (hd : C.totalClockBiasSensitivity ≠ 0) :
    C.orthSchurComplement = C.totalClockBiasSensitivity * (1 - C.orthCollinearityCoeff) := by
  rw [C.totalClockBiasSensitivity_def] at hd
  rw [C.orthSchurComplement_def, C.totalClockBiasSensitivity_def, C.orthCollinearityCoeff_def]
  exact Matrix.orthSchurComplement_eq_mul_one_sub_orthCollinearityCoeff C.jacobian7 hd

/-- **Exact GDOP Inflation Identity (Collinearity Form)**:
`GDOP_8^2 - GDOP_7^2 = (‖ξ‖² + 1) / (d * (1 - ζ²))`. -/
theorem gdopSq8_sub_gdopSq7_eq_collinearityCoeff (hM8 : C.gram8.PosDef) :
    C.gdopSq8 - C.gdopSq7 =
      (C.lsCoeffs ⬝ᵥ C.lsCoeffs + 1) /
        (C.totalClockBiasSensitivity * (1 - C.collinearityCoeff)) := by
  rw [C.gram8_def] at hM8
  rw [C.gdopSq8_def, C.gdopSq7_def, C.cov8_def, C.cov7_def, C.gram7_def, C.gram8_def,
    C.lsCoeffs_def, C.totalClockBiasSensitivity_def, C.collinearityCoeff_def]
  exact Matrix.trace_inv_borderedGram_sub_eq_collinearityCoeff hM8

/-! ### 2. Limiting cases, variance lower bound, and 7-state proxy bound -/

/-- Bounds `0 ≤ C.collinearityCoeff ≤ 1` whenever the 7-state information matrix is positive
definite. -/
theorem collinearityCoeff_mem_Icc (hM7 : C.gram7.PosDef) :
    0 ≤ C.collinearityCoeff ∧ C.collinearityCoeff ≤ 1 := by
  rw [C.gram7_def] at hM7
  rw [C.collinearityCoeff_def]
  exact ⟨Matrix.collinearityCoeff_nonneg hM7 C.clockBiasCol,
    Matrix.collinearityCoeff_le_one hM7 C.clockBiasCol⟩

/-- Unconditional bounds `0 ≤ C.orthCollinearityCoeff ≤ 1` for every constellation regardless of the
rank of `H_7`. -/
theorem orthCollinearityCoeff_mem_Icc :
    0 ≤ C.orthCollinearityCoeff ∧ C.orthCollinearityCoeff ≤ 1 := by
  rw [C.orthCollinearityCoeff_def]
  exact ⟨Matrix.orthCollinearityCoeff_nonneg C.jacobian7 C.clockBiasCol,
    Matrix.orthCollinearityCoeff_le_one C.jacobian7 C.clockBiasCol⟩

/-- **Corollary (Impossibility of Perfect Decorrelation — Full-Rank Form)**:
For any visible constellation with full-rank 7-state information matrix `M_7 ≻ 0` and at least one
satellite strictly above the horizon (`∃ j0 : Fin N, 0 < Real.sin (C.elev j0)`), the collinearity
coefficient satisfies `0 < ζ²` (in particular, `ζ² ≠ 0`). -/
theorem collinearityCoeff_pos_of_above_horizon (hM7 : C.gram7.PosDef)
    (hAbove : ∃ j0 : Fin N, 0 < Real.sin (C.elev j0)) :
    0 < C.collinearityCoeff := by
  have hb_ne : C.jacobian7ᵀ *ᵥ C.clockBiasCol ≠ 0 := by
    intro h0
    have hdrift : C.couplingDrift = 0 := by
      have h := congrFun h0 (Sum.inr ())
      rwa [← C.couplingVec_def, C.couplingVec_drift] at h
    exact (C.couplingDrift_neg hAbove).ne hdrift
  rw [C.gram7_def] at hM7
  rw [C.collinearityCoeff_def]
  exact Matrix.collinearityCoeff_pos_of_transpose_mulVec_ne_zero hM7 hb_ne

/-- **Corollary (Impossibility of Perfect Decorrelation — Unconditional Rank-Independent Form)**:
For every visible constellation containing at least one satellite strictly above the horizon
(`∃ j0 : Fin N, 0 < Real.sin (C.elev j0)`), the rank-independent orthogonal-projector collinearity
coefficient satisfies `0 < C.orthCollinearityCoeff` regardless of the rank of `H_7`. -/
theorem orthCollinearityCoeff_pos_of_above_horizon
    (hAbove : ∃ j0 : Fin N, 0 < Real.sin (C.elev j0)) :
    0 < C.orthCollinearityCoeff := by
  have hb_ne : C.jacobian7ᵀ *ᵥ C.clockBiasCol ≠ 0 := by
    intro h0
    have hdrift : C.couplingDrift = 0 := by
      have h := congrFun h0 (Sum.inr ())
      rwa [← C.couplingVec_def, C.couplingVec_drift] at h
    exact (C.couplingDrift_neg hAbove).ne hdrift
  rw [C.orthCollinearityCoeff_def]
  exact Matrix.orthCollinearityCoeff_pos_of_transpose_mulVec_ne_zero C.jacobian7 hb_ne

/-- **Proposition (Single-Shell Collinearity Ceiling — Part 1: Proportionality)**:
If every visible satellite shares a common elevation sine `z`, altitude ratio `β`, and aspect angle
`χ`, then the clock-bias column is a scalar multiple of the clock-drift column:
`c = clockBiasSensitivity z β χ • A_d`. -/
theorem clockBiasCol_eq_smul_clockDriftCol_of_uniform {z beta chi : ℝ}
    (hz : ∀ j : Fin N, C.elevSin j = z) (hβ : ∀ j : Fin N, C.beta j = beta)
    (hχ : ∀ j : Fin N, C.aspectAngle j = chi) :
    C.clockBiasCol = clockBiasSensitivity z beta chi • C.clockDriftCol := by
  ext j
  simp [C.clockBiasCol_def, hz j, hβ j, hχ j]

/-- **Singularity of the 7-State Information Matrix Under Uniform Elevation**:
If every visible satellite shares a common elevation sine `z`, then the vertical-velocity column
`A_{v,z}` equals `z • A_d`, so `C.gram7` is always singular (`C.gram7.det = 0`). -/
theorem gram7_det_eq_zero_of_uniform {z : ℝ} (hz : ∀ j : Fin N, C.elevSin j = z) :
    C.gram7.det = 0 := by
  let v : State7 → ℝ := Sum.elim (Sum.elim (fun _ ↦ (0 : ℝ)) ![0, 0, 1]) (fun _ ↦ -z)
  have hv_ne : v ≠ 0 := by
    intro h0
    have h1 : v (Sum.inl (Sum.inr 2)) = (0 : ℝ) := congrFun h0 (Sum.inl (Sum.inr 2))
    simp [v] at h1
  have hJ_mul : C.jacobian7 *ᵥ v = 0 := by
    ext j
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, v, losUnitVec_two]
    have hsin : Real.sin (C.elev j) = z := by
      simpa [Constellation.elevSin_def] using hz j
    linarith
  have hgram_mul : C.gram7 *ᵥ v = 0 := by
    rw [C.gram7_def, Matrix.colGram_def, ← Matrix.mulVec_mulVec, hJ_mul, Matrix.mulVec_zero]
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hgram_mul⟩

/-- Whenever every visible satellite shares a common elevation sine `z`, `C.gram7` fails positive
definiteness (`¬ C.gram7.PosDef`). -/
theorem not_gram7_posDef_of_uniform {z : ℝ} (hz : ∀ j : Fin N, C.elevSin j = z) :
    ¬ C.gram7.PosDef := by
  intro hM7
  have hdet := C.gram7_det_eq_zero_of_uniform hz
  linarith [hM7.det_pos]

/-- **Proposition (Single-Shell Collinearity Ceiling — Part 1b: Determinant Vanishing)**:
If every visible satellite shares `(z, β, χ)`, then the 8-state information matrix `M_8` is
singular: `C.gram8.det = 0`. -/
theorem gram8_det_eq_zero_of_uniform {z beta chi : ℝ}
    (hz : ∀ j : Fin N, C.elevSin j = z) (hβ : ∀ j : Fin N, C.beta j = beta)
    (hχ : ∀ j : Fin N, C.aspectAngle j = chi) :
    C.gram8.det = 0 := by
  set α : ℝ := clockBiasSensitivity z beta chi
  let v : State8 → ℝ :=
    Sum.elim (Sum.elim (Sum.elim (fun _ ↦ 0) (fun _ ↦ 0)) (fun _ ↦ -α)) (fun _ ↦ 1)
  have hv_ne : v ≠ 0 := by
    intro h0
    have h1 : v (Sum.inr ()) = (0 : ℝ) := congrFun h0 (Sum.inr ())
    simp [v] at h1
  have hJ_mul : C.jacobian8 *ᵥ v = 0 := by
    ext j
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type]
    have hdrift : C.jacobian8 j (Sum.inl (Sum.inr ())) = 1 := by
      rw [C.jacobian8_inl, C.jacobian7_inr, C.clockDriftCol_apply]
    have hbias : C.jacobian8 j (Sum.inr ()) = α := by
      rw [C.jacobian8_inr, C.clockBiasCol_def, hz j, hβ j, hχ j]
    simp [v, hdrift, hbias]
  have hgram_mul : C.gram8 *ᵥ v = 0 := by
    rw [C.gram8_eq_colGram, Matrix.colGram_def, ← Matrix.mulVec_mulVec, hJ_mul,
      Matrix.mulVec_zero]
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hgram_mul⟩

/-- **Proposition (Single-Shell Collinearity Ceiling — Part 2: Vanishing Orthogonal Schur
Complement and Singularity)**:
If every visible satellite shares `(z, β, χ)`, then the rank-independent orthogonal-projector
Schur complement vanishes (`C.orthSchurComplement = 0`), `M_8` is singular (`C.gram8.det = 0`), and
`M_8` fails positive definiteness (`¬ C.gram8.PosDef`). Unlike the Gram-inverse formula, this holds
unconditionally without requiring `M_7 ≻ 0`. -/
theorem schurComplement_eq_zero_of_uniform {z beta chi : ℝ}
    (hz : ∀ j : Fin N, C.elevSin j = z) (hβ : ∀ j : Fin N, C.beta j = beta)
    (hχ : ∀ j : Fin N, C.aspectAngle j = chi) :
    C.orthSchurComplement = 0 ∧ C.gram8.det = 0 ∧ ¬ C.gram8.PosDef := by
  have hcol : C.clockBiasCol =
      C.jacobian7 *ᵥ (clockBiasSensitivity z beta chi • Pi.single (Sum.inr () : State7) (1 : ℝ)) :=
    by
      have hsmul := C.clockBiasCol_eq_smul_clockDriftCol_of_uniform hz hβ hχ
      have had : C.clockDriftCol = fun i ↦ C.jacobian7 i (Sum.inr ()) := by
        ext i
        rw [C.jacobian7_inr]
      have hsingle : (fun i ↦ C.jacobian7 i (Sum.inr ())) =
          C.jacobian7 *ᵥ Pi.single (Sum.inr () : State7) (1 : ℝ) := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsmul, had, hsingle, Matrix.mulVec_smul]
  have hS0 : C.orthSchurComplement = 0 := by
    rw [C.orthSchurComplement_def, hcol]
    exact Matrix.orthSchurComplement_mulVec_eq_zero C.jacobian7 _
  have hdet8 : C.gram8.det = 0 := C.gram8_det_eq_zero_of_uniform hz hβ hχ
  refine ⟨hS0, hdet8, fun hM8 ↦ ?_⟩
  linarith [hM8.det_pos]

/-- **Proposition (Single-Shell Collinearity Ceiling — Part 3: Unit Collinearity)**:
If every visible satellite in a nonempty constellation shares `(z, β, χ)` above the horizon
(`z ∈ [0, 1]`, `β ∈ (0, 1)`) away from the zero-sensitivity all-horizon in-plane locus
(`0 < z ∨ Real.sin χ ≠ 0`), then the rank-independent orthogonal-projector collinearity
coefficient equals unity: `C.orthCollinearityCoeff = 1`. -/
theorem collinearityCoeff_eq_one_of_uniform [NeZero N] {z beta chi : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hβ0 : 0 < beta) (hβ1 : beta < 1)
    (hne : 0 < z ∨ Real.sin chi ≠ 0)
    (hz : ∀ j : Fin N, C.elevSin j = z) (hβ : ∀ j : Fin N, C.beta j = beta)
    (hχ : ∀ j : Fin N, C.aspectAngle j = chi) :
    C.orthCollinearityCoeff = 1 := by
  have hcne : clockBiasSensitivity z beta chi ≠ 0 :=
    clockBiasSensitivity_ne_zero hz0 hz1 hβ0 hβ1 hne
  have hdrift_ne : (fun i : Fin N ↦ C.jacobian7 i (Sum.inr ())) ≠ 0 := by
    intro h0
    have h1 : (fun i : Fin N ↦ C.jacobian7 i (Sum.inr ())) 0 = 0 := congrFun h0 0
    dsimp only at h1
    rw [C.jacobian7_inr, C.clockDriftCol_apply] at h1
    exact one_ne_zero h1
  have hcol : C.clockBiasCol =
      clockBiasSensitivity z beta chi • (fun i : Fin N ↦ C.jacobian7 i (Sum.inr ())) := by
    rw [C.clockBiasCol_eq_smul_clockDriftCol_of_uniform hz hβ hχ]
    ext i
    simp [C.jacobian7_inr]
  rw [C.orthCollinearityCoeff_def, hcol]
  exact Matrix.orthCollinearityCoeff_smul_col_eq_one
    C.jacobian7 (Sum.inr () : State7) hdrift_ne hcne

/-- **Proposition (Clock Bias Variance Lower Bound)**:
Whenever `M_8` is positive definite, the clock-bias estimation variance satisfies
`σ_{δ_R}^2 ≥ (∑ j : Fin N, (c^j)^2)⁻¹ = d⁻¹`. -/
theorem inv_totalClockBiasSensitivity_le_clockBiasVariance (hM8 : C.gram8.PosDef) :
    (∑ j : Fin N, C.clockBiasCol j ^ 2)⁻¹ ≤ C.clockBiasVariance := by
  rw [← C.totalClockBiasSensitivity_eq_sum_sq, C.clockBiasVariance_def, C.cov8_def,
    C.totalClockBiasSensitivity_def]
  rw [C.gram8_def] at hM8
  rw [C.gram8_def]
  exact Matrix.inv_borderedGram_last_ge_inv_dotProduct hM8

/-- **Strict Clock Bias Variance Lower Bound (`main.tex:587`)**:
Because `0 < ζ²` for every constellation with at least one satellite strictly above the horizon
(`Corollary cor:high_collinearity`), equality `σ_{δ_R}^2 = d⁻¹` is never achieved when `M_8 ≻ 0`:
`(∑ j : Fin N, (c^j)^2)⁻¹ < σ_{δ_R}^2`. -/
theorem inv_totalClockBiasSensitivity_lt_clockBiasVariance_of_above_horizon
    (hM8 : C.gram8.PosDef) (hAbove : ∃ j0 : Fin N, 0 < Real.sin (C.elev j0)) :
    (∑ j : Fin N, C.clockBiasCol j ^ 2)⁻¹ < C.clockBiasVariance := by
  have hM8' : (Matrix.borderedGram C.jacobian7 C.clockBiasCol).PosDef := by
    rwa [← C.gram8_def]
  have hM7 : C.gram7.PosDef := by
    rw [C.gram7_def]
    exact ((Matrix.borderedGram_posDef_iff C.jacobian7 C.clockBiasCol).mp hM8').1
  have hS : 0 < C.schurComplement := by
    rw [C.schurComplement_def, C.gram7_def, C.couplingVec_def, C.totalClockBiasSensitivity_def]
    exact Matrix.schurComplement_colGram_pos_of_posDef hM8'
  have hζ : 0 < C.collinearityCoeff := C.collinearityCoeff_pos_of_above_horizon hM7 hAbove
  have hd : 0 < C.totalClockBiasSensitivity := by
    obtain ⟨j0, hj0⟩ := hAbove
    have hj0' : 0 < C.elevSin j0 := by simpa [C.elevSin_def] using hj0
    have hc0 : C.clockBiasCol j0 < 0 := by
      rw [C.clockBiasCol_def]
      exact clockBiasSensitivity_neg_of_pos hj0' (C.elevSin_mem_Icc j0).2
        (C.beta_mem_Ioo j0).1 (C.beta_mem_Ioo j0).2 (C.aspectAngle j0)
    rw [C.totalClockBiasSensitivity_eq_sum_sq]
    exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _)
      ⟨j0, Finset.mem_univ j0, sq_pos_of_ne_zero hc0.ne⟩
  have hS_lt : C.schurComplement < C.totalClockBiasSensitivity := by
    rw [C.schurComplement_eq_total_mul_one_sub_collinearityCoeff hd.ne']
    nlinarith
  have hvar : C.clockBiasVariance = C.schurComplement⁻¹ := by
    rw [C.clockBiasVariance_def, C.cov8_eq_blockBorder hM8, Matrix.blockBorder_apply_inr_inr]
  rw [← C.totalClockBiasSensitivity_eq_sum_sq, hvar]
  exact inv_lt_inv₀ hd hS |>.mpr hS_lt

/-- **Diagnostic Bound `r_{c,z}^2 ≤ ζ²`**:
Whenever `M_7 ≻ 0`, the squared correlation between the clock-bias column and the vertical velocity
column is bounded above by the 7-state collinearity coefficient: `r_{c,z}^2 ≤ ζ²`. -/
theorem velZClockBiasCorr_sq_le_collinearityCoeff (hM7 : C.gram7.PosDef) :
    C.velZClockBiasCorr ^ 2 ≤ C.collinearityCoeff := by
  set zVec : Fin N → ℝ := fun j ↦ C.jacobian7 j (velStateEmb 2)
  have hz_eq : zVec = C.elevSin := by
    ext j
    exact C.jacobian7_vel_col_two j
  have hsq_div :
      (zVec ⬝ᵥ C.clockBiasCol) ^ 2 /
          ((zVec ⬝ᵥ zVec) * (C.clockBiasCol ⬝ᵥ C.clockBiasCol)) =
        C.velZClockBiasCorr ^ 2 := by
    rw [hz_eq, C.velZClockBiasCorr_def, C.totalClockBiasSensitivity_eq_sum_sq, div_pow, mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg (C.elevSin j)),
      Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg (C.clockBiasCol j))]
    simp [dotProduct, sq]
  rw [C.gram7_def] at hM7
  rw [C.collinearityCoeff_def, ← hsq_div]
  exact Matrix.sq_dotProduct_col_le_collinearityCoeff hM7 (velStateEmb 2) C.clockBiasCol

/-- **Corollary (Sufficient Condition for 7-State Proxy)**:
If `M_8 ≻ 0` and `ζ² < 1 / 2`, then
`GDOP_8^2 - GDOP_7^2 < 2 * (‖ξ‖² + 1) / d`. -/
theorem gdopSq8_sub_gdopSq7_lt_of_collinearityCoeff_lt_half (hM8 : C.gram8.PosDef)
    (hζ : C.collinearityCoeff < 1 / 2) :
    C.gdopSq8 - C.gdopSq7 < 2 * (C.lsCoeffs ⬝ᵥ C.lsCoeffs + 1) / C.totalClockBiasSensitivity := by
  rw [C.gram8_def] at hM8
  rw [C.collinearityCoeff_def] at hζ
  rw [C.gdopSq8_def, C.gdopSq7_def, C.cov8_def, C.cov7_def, C.gram7_def, C.gram8_def,
    C.lsCoeffs_def, C.totalClockBiasSensitivity_def]
  exact Matrix.trace_inv_borderedGram_sub_lt_of_collinearityCoeff_lt_half hM8 hζ

end Constellation

/-! ### 3. Constructive uniform-constellation non-vacuity and Proposition 2 witnesses -/

private def uniformOctagonConstellation (elev aspect : ℝ) (hsin : 0 ≤ Real.sin elev) :
    Constellation 8 where
  earthRadius := 6378
  earthRadius_pos := by norm_num
  orbitalRadius := fun _ ↦ (13 / 12 : ℝ) * 6378
  earthRadius_lt_orbitalRadius _ := by norm_num
  elev := fun _ ↦ elev
  azim := fun j ↦ (j : ℝ) * (Real.pi / 4)
  aspectAngle := fun _ ↦ aspect
  losRateUnit := fun j ↦
    ![-Real.cos ((j : ℝ) * (Real.pi / 4)), Real.sin ((j : ℝ) * (Real.pi / 4)), 0]
  sin_elev_nonneg _ := hsin
  losRateUnit_dot_self j := by
    rw [dotProduct, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination Real.cos_sq_add_sin_sq ((j : ℝ) * (Real.pi / 4))
  losRateUnit_dot_losUnit j := by
    rw [dotProduct, Fin.sum_univ_three]
    simp only [losUnitVec_zero, losUnitVec_one, losUnitVec_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring

/-- Constructive 8-satellite uniform single-shell LEO constellation sharing common elevation
`sin ε^j = 1 / 2`, altitude ratio `β^j = 12 / 13` (`a_orb = (13 / 12) * 6378` km), aspect angle
`χ^j = π / 4`, and uniform azimuths `α^j = j * π / 4`. -/
def uniformConstellation : Constellation 8 :=
  uniformOctagonConstellation (Real.arcsin (1 / 2)) (Real.pi / 4) <| by
    rw [Real.sin_arcsin (by norm_num) (by norm_num)]
    norm_num

private theorem sum_fin8_add_pi (f : ℝ → ℝ) (hf : ∀ x : ℝ, f (x + Real.pi) = -f x) :
    ∑ j : Fin 8, f ((j : ℝ) * (Real.pi / 4)) = 0 := by
  have hrange :
      ∑ j : Fin 8, f ((j : ℝ) * (Real.pi / 4)) =
        ∑ k ∈ Finset.range 8, f ((k : ℝ) * (Real.pi / 4)) := by
    simpa using (Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ f ((k : ℝ) * (Real.pi / 4))) 8)
  rw [hrange]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  push_cast
  have hstep : ∀ k : ℝ, f ((k + 4) * (Real.pi / 4)) = -f (k * (Real.pi / 4)) := fun k ↦ by
    rw [show (k + 4) * (Real.pi / 4) = k * (Real.pi / 4) + Real.pi by ring, hf]
  have h4 := hstep 0
  have h5 := hstep 1
  have h6 := hstep 2
  have h7 := hstep 3
  norm_num at h4 h5 h6 h7 ⊢
  linarith

/-- Symmetric azimuthal horizontal-velocity cancellation (`main.tex:458`): on the azimuthally
uniform constellation `uniformConstellation`, both horizontal velocity couplings vanish
(`b_{v,x} = 0` and `b_{v,y} = 0`) while the drift and vertical velocity couplings stay nonzero. -/
theorem uniformConstellation_couplingVel_horiz_eq_zero :
    uniformConstellation.couplingVel 0 = 0 ∧ uniformConstellation.couplingVel 1 = 0 := by
  have hz : ∀ j : Fin 8, uniformConstellation.elevSin j = 1 / 2 := fun j ↦ by
    simp only [Constellation.elevSin_def, uniformConstellation, uniformOctagonConstellation]
    exact Real.sin_arcsin (by norm_num) (by norm_num)
  have hβ : ∀ j : Fin 8, uniformConstellation.beta j = 12 / 13 := fun j ↦ by
    simp only [Constellation.beta_def, uniformConstellation, uniformOctagonConstellation]
    norm_num
  have hχ : ∀ j : Fin 8, uniformConstellation.aspectAngle j = Real.pi / 4 := fun _ ↦ rfl
  set α : ℝ := clockBiasSensitivity (1 / 2) (12 / 13) (Real.pi / 4)
  have hc : ∀ j : Fin 8, uniformConstellation.clockBiasCol j = α := fun j ↦ by
    rw [Constellation.clockBiasCol_def, hz j, hβ j, hχ j]
  have hsin : ∑ j : Fin 8, Real.sin ((j : ℝ) * (Real.pi / 4)) = 0 :=
    sum_fin8_add_pi Real.sin Real.sin_add_pi
  have hcos : ∑ j : Fin 8, Real.cos ((j : ℝ) * (Real.pi / 4)) = 0 :=
    sum_fin8_add_pi Real.cos Real.cos_add_pi
  have hx : uniformConstellation.couplingVel 0 = 0 := by
    rw [Constellation.couplingVel_eq_sum]
    have hterm : ∀ j : Fin 8,
        uniformConstellation.velBlock j 0 * uniformConstellation.clockBiasCol j =
          (Real.cos (Real.arcsin (1 / 2)) * α) * Real.sin ((j : ℝ) * (Real.pi / 4)) := fun j ↦ by
      rw [Constellation.velBlock_apply, losUnitVec_zero, hc j]
      dsimp only [uniformConstellation, uniformOctagonConstellation]
      ring
    simp_rw [hterm, ← Finset.mul_sum, hsin, mul_zero]
  have hy : uniformConstellation.couplingVel 1 = 0 := by
    rw [Constellation.couplingVel_eq_sum]
    have hterm : ∀ j : Fin 8,
        uniformConstellation.velBlock j 1 * uniformConstellation.clockBiasCol j =
          (Real.cos (Real.arcsin (1 / 2)) * α) * Real.cos ((j : ℝ) * (Real.pi / 4)) := fun j ↦ by
      rw [Constellation.velBlock_apply, losUnitVec_one, hc j]
      dsimp only [uniformConstellation, uniformOctagonConstellation]
      ring
    simp_rw [hterm, ← Finset.mul_sum, hcos, mul_zero]
  exact ⟨hx, hy⟩

/-- Joint non-vacuity and Proposition 2 verification on `uniformConstellation : Constellation 8`:
1. All 8 satellites satisfy `elevSin = 1 / 2`, `beta = 12 / 13`, and `aspectAngle = π / 4`.
2. `uniformConstellation.gram7.det = 0` and `¬ uniformConstellation.gram7.PosDef`, showing that the
   Section 5.1 full-rank standing assumption `rank(H_7) = 7` fails on every uniform constellation.
3. Under the rank-independent orthogonal projector, `uniformConstellation.orthSchurComplement = 0`,
   `uniformConstellation.orthCollinearityCoeff = 1`, `uniformConstellation.gram8.det = 0`, and
   `¬ uniformConstellation.gram8.PosDef`, whereas the unguarded Gram-inverse expression evaluates
   to `uniformConstellation.collinearityCoeff = 0` (`≠ 1`) under totalized matrix inversion.
4. Horizontal velocity couplings `couplingVel 0` and `couplingVel 1` vanish (`main.tex:458`). -/
theorem uniformConstellation_verified :
    (∀ j : Fin 8, uniformConstellation.elevSin j = 1 / 2) ∧
    (∀ j : Fin 8, uniformConstellation.beta j = 12 / 13) ∧
    (∀ j : Fin 8, uniformConstellation.aspectAngle j = Real.pi / 4) ∧
    uniformConstellation.gram7.det = 0 ∧
    ¬ uniformConstellation.gram7.PosDef ∧
    uniformConstellation.orthSchurComplement = 0 ∧
    uniformConstellation.orthCollinearityCoeff = 1 ∧
    uniformConstellation.gram8.det = 0 ∧
    ¬ uniformConstellation.gram8.PosDef ∧
    uniformConstellation.collinearityCoeff = 0 ∧
    uniformConstellation.couplingVel 0 = 0 ∧
    uniformConstellation.couplingVel 1 = 0 := by
  have hz : ∀ j : Fin 8, uniformConstellation.elevSin j = 1 / 2 := fun j ↦ by
    simp only [Constellation.elevSin_def, uniformConstellation, uniformOctagonConstellation]
    exact Real.sin_arcsin (by norm_num) (by norm_num)
  have hβ : ∀ j : Fin 8, uniformConstellation.beta j = 12 / 13 := fun j ↦ by
    simp only [Constellation.beta_def, uniformConstellation, uniformOctagonConstellation]
    norm_num
  have hχ : ∀ j : Fin 8, uniformConstellation.aspectAngle j = Real.pi / 4 := fun _ ↦ rfl
  have hdet7 : uniformConstellation.gram7.det = 0 :=
    uniformConstellation.gram7_det_eq_zero_of_uniform hz
  have hnot_pd7 : ¬ uniformConstellation.gram7.PosDef :=
    uniformConstellation.not_gram7_posDef_of_uniform hz
  obtain ⟨hS_orth, hdet8, hnot_pd8⟩ :=
    uniformConstellation.schurComplement_eq_zero_of_uniform hz hβ hχ
  have hζ_orth : uniformConstellation.orthCollinearityCoeff = 1 :=
    uniformConstellation.collinearityCoeff_eq_one_of_uniform (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (Or.inl (by norm_num)) hz hβ hχ
  have hζ_gram : uniformConstellation.collinearityCoeff = 0 := by
    have hnot_unit : ¬ IsUnit uniformConstellation.gram7 := fun hu ↦ by
      have hdet_u := (Matrix.isUnit_iff_isUnit_det _).mp hu
      rw [hdet7, isUnit_zero_iff] at hdet_u
      exact one_ne_zero hdet_u.symm
    have hinv : uniformConstellation.gram7⁻¹ = 0 := by
      rw [Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_non_unit _ hnot_unit]
    rw [Constellation.collinearityCoeff_def, Matrix.collinearityCoeff_def,
      Matrix.lsCoeffs_def, ← Constellation.gram7_def, hinv, Matrix.zero_mulVec, dotProduct_zero,
      zero_div]
  obtain ⟨hvx, hvy⟩ := uniformConstellation_couplingVel_horiz_eq_zero
  exact ⟨hz, hβ, hχ, hdet7, hnot_pd7, hS_orth, hζ_orth, hdet8, hnot_pd8, hζ_gram, hvx, hvy⟩

/-- Constructive 8-satellite uniform horizon in-plane LEO constellation (`z^j = 0`, `β^j = 12 / 13`,
`χ^j = 0`), witnessing the zero-sensitivity boundary case of Proposition 2 (`c = 0`, `d = 0`). -/
def uniformHorizonInPlaneConstellation : Constellation 8 :=
  uniformOctagonConstellation 0 0 (by simp)

/-- Boundary counterexample for Proposition 2 on
`uniformHorizonInPlaneConstellation : Constellation 8`: when every satellite lies on the horizon
in the orbital plane (`z^j = 0`, `β^j = 12 / 13`, `χ^j = 0`), the clock-bias column vanishes
identically (`c = 0`, `d = 0`), so even under the rank-independent orthogonal projector,
`orthCollinearityCoeff = 0 ≠ 1`. -/
theorem uniformHorizonInPlaneConstellation_counterexample :
    (∀ j : Fin 8, uniformHorizonInPlaneConstellation.elevSin j = 0) ∧
    (∀ j : Fin 8, uniformHorizonInPlaneConstellation.beta j = 12 / 13) ∧
    (∀ j : Fin 8, uniformHorizonInPlaneConstellation.aspectAngle j = 0) ∧
    uniformHorizonInPlaneConstellation.clockBiasCol = 0 ∧
    uniformHorizonInPlaneConstellation.totalClockBiasSensitivity = 0 ∧
    uniformHorizonInPlaneConstellation.orthCollinearityCoeff = 0 ∧
    uniformHorizonInPlaneConstellation.orthCollinearityCoeff ≠ 1 := by
  have hz : ∀ j : Fin 8, uniformHorizonInPlaneConstellation.elevSin j = 0 := fun j ↦ by
    simp [Constellation.elevSin_def, uniformHorizonInPlaneConstellation,
      uniformOctagonConstellation]
  have hβ : ∀ j : Fin 8, uniformHorizonInPlaneConstellation.beta j = 12 / 13 := fun j ↦ by
    simp only [Constellation.beta_def, uniformHorizonInPlaneConstellation,
      uniformOctagonConstellation]
    norm_num
  have hχ : ∀ j : Fin 8, uniformHorizonInPlaneConstellation.aspectAngle j = 0 := fun _ ↦ rfl
  have hc0 : uniformHorizonInPlaneConstellation.clockBiasCol = 0 := by
    ext j
    simp [Constellation.clockBiasCol_def, hz j, hβ j, hχ j,
      (clockBiasSensitivity_horizon (by norm_num : (0 : ℝ) < 12 / 13)
        (by norm_num : (12 / 13 : ℝ) < 1) 0).1]
  have hd0 : uniformHorizonInPlaneConstellation.totalClockBiasSensitivity = 0 := by
    rw [Constellation.totalClockBiasSensitivity_def, hc0, dotProduct_zero]
  have hζ0 : uniformHorizonInPlaneConstellation.orthCollinearityCoeff = 0 := by
    rw [Constellation.orthCollinearityCoeff_def, Matrix.orthCollinearityCoeff_def, hc0,
      dotProduct_zero, div_zero]
  exact ⟨hz, hβ, hχ, hc0, hd0, hζ0, by rw [hζ0]; exact zero_ne_one⟩

end Papers.arxiv_2609_11296
