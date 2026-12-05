module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fay, Oron Sabag, "Feedback Capacity
   of Stationary Gaussian Channels: An Optimal Schalkwijk-Kailath Scheme", arXiv:2609.12069
   (v1), https://arxiv.org/abs/2609.12069. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosSemidef.Block
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.SchurComplement

/-!
# State-Space Noise Models, Kalman Observer Form, and Convex Feedback-Capacity Optimization

This module formalizes Section II and Section IV-A of *Feedback Capacity of Stationary Gaussian
Channels: An Optimal Schalkwijk–Kailath Scheme* (David Fay and Oron Sabag, `arXiv:2609.12069v1`):

1. **State-space noise model and standing assumptions**:
   - Scalar $1 \times 1$ matrix wrapper `RMat`, joint disturbance covariance `noiseCovMatrix`,
     linear state-space dynamics `ssmStateStep`, noise output `ssmNoiseOutput`, and additive
     channel output `channelOutput`.
   - Schur stability characterization via spectral radius `< 1`
     (`isSchurStable_iff_spectralRadius_lt_one_of_pos`).
2. **Kalman filter, filtering DARE, and steady-state observer form**:
   - Steady-state innovation variance `kalmanPsi`, predictor Kalman gain `kalmanGainP`,
     filtering Riccati operator `filteringRiccatiStep`, and DARE predicate `IsFilteringDARE`.
   - Existence of a positive-semidefinite filtering DARE solution (`exists_isFilteringDARE`) under
     Schur stability of $F$, positive semidefiniteness of the joint noise covariance, and $R > 0$.
   - Steady-state observer state recursion `observerState`, output `observerOutput`, closed-form
     Markov-parameter rollout (`observerState_eq_sum`, `observerOutput_eq_sum`), and the equivalence
     between non-white observer dynamics `IsNonWhiteObserver` and existence of a nonzero Markov
     parameter $H F^k K_p \neq 0$ (`isNonWhiteObserver_iff_exists_markovParam_ne_zero`).
3. **Convex feedback-capacity optimization and Schur complements**:
   - Block decision matrix `decisionMatrix`, output innovation variance `psiY` (with block quadratic
     form `psiY_eq_fromCols_mul` and positivity `psiY_ge_psi_of_posSemidef`, `psiY_pos`), decoder
     gain `gainY`, Riccati LMI `riccatiLMI`, and block LMI matrices `lmiMatrixA`, `lmiMatrixB`,
     `lmiMatrixC` (`riccatiLMI_eq_lmiMatrices`).
   - Feasibility and optimality predicates `IsFeasibleQ`, `IsFeasiblePair`, `capacityObj`,
     `IsOptimalQ`, `IsOptimalPair`, zero-pair feasibility `isFeasiblePair_zero`, power tightness
     `isOptimalQ_imp_p_eq`, and equivalence `isOptimalPair_iff_isOptimalQ`.
   - Generalized Schur complements `schurLMI`, `schurQ`, `feedbackIndepVar`, Albert Schur
     characterizations `posSemidef_decisionMatrix_iff` and
     `posSemidef_riccatiLMI_iff_posSemidef_schurLMI`, stationary input law `stationaryInputLaw`,
     decoder estimate recursion `decoderEstimateStep`, and estimation-error difference dynamics
     `observerState_sub_decoderEstimateStep_of_m_zero`.
4. **Rational power spectral densities and ARMA(1,1) realization**:
   - Spectral factor transfer function `spectralFactorTransfer`, zero-covariance DARE solution for
     white-innovation spectral-factor realizations (`isFilteringDARE_zero_of_psd_realization`), and
     the $\mathrm{ARMA}(1,1)$ benchmark example (`arma11F`, `arma11G`, `arma11H`,
     `isSchurStable_arma11F`, `isNonWhiteObserver_arma11`, `spectralFactorTransfer_arma11`).

## Main declarations

- `Papers.arxiv_2609_12069.RMat`, `Papers.arxiv_2609_12069.noiseCovMatrix`,
  `Papers.arxiv_2609_12069.ssmStateStep`, `Papers.arxiv_2609_12069.ssmNoiseOutput`,
  `Papers.arxiv_2609_12069.channelOutput`.
- `Papers.arxiv_2609_12069.kalmanPsi`, `Papers.arxiv_2609_12069.kalmanGainP`,
  `Papers.arxiv_2609_12069.filteringRiccatiStep`, `Papers.arxiv_2609_12069.IsFilteringDARE`,
  `Papers.arxiv_2609_12069.exists_isFilteringDARE`.
- `Papers.arxiv_2609_12069.observerState`, `Papers.arxiv_2609_12069.observerOutput`,
  `Papers.arxiv_2609_12069.observerOutput_eq_sum`,
  `Papers.arxiv_2609_12069.IsAsymptoticallyWhiteObserver`,
  `Papers.arxiv_2609_12069.IsNonWhiteObserver`,
  `Papers.arxiv_2609_12069.isNonWhiteObserver_iff_exists_markovParam_ne_zero`.
- `Papers.arxiv_2609_12069.decisionMatrix`, `Papers.arxiv_2609_12069.psiY`,
  `Papers.arxiv_2609_12069.gainY`, `Papers.arxiv_2609_12069.riccatiLMI`,
  `Papers.arxiv_2609_12069.lmiMatrixA`, `Papers.arxiv_2609_12069.lmiMatrixB`,
  `Papers.arxiv_2609_12069.lmiMatrixC`, `Papers.arxiv_2609_12069.riccatiLMI_eq_lmiMatrices`.
- `Papers.arxiv_2609_12069.IsFeasibleQ`, `Papers.arxiv_2609_12069.IsFeasiblePair`,
  `Papers.arxiv_2609_12069.capacityObj`, `Papers.arxiv_2609_12069.IsOptimalQ`,
  `Papers.arxiv_2609_12069.IsOptimalPair`, `Papers.arxiv_2609_12069.isOptimalQ_imp_p_eq`,
  `Papers.arxiv_2609_12069.isOptimalPair_iff_isOptimalQ`.
- `Papers.arxiv_2609_12069.schurLMI`, `Papers.arxiv_2609_12069.schurQ`,
  `Papers.arxiv_2609_12069.feedbackIndepVar`,
  `Papers.arxiv_2609_12069.posSemidef_decisionMatrix_iff`,
  `Papers.arxiv_2609_12069.posSemidef_riccatiLMI_iff_posSemidef_schurLMI`,
  `Papers.arxiv_2609_12069.stationaryInputLaw`, `Papers.arxiv_2609_12069.decoderEstimateStep`,
  `Papers.arxiv_2609_12069.observerState_sub_decoderEstimateStep_of_m_zero`.
- `Papers.arxiv_2609_12069.spectralFactorTransfer`,
  `Papers.arxiv_2609_12069.isFilteringDARE_zero_of_psd_realization`,
  `Papers.arxiv_2609_12069.arma11F`, `Papers.arxiv_2609_12069.arma11G`,
  `Papers.arxiv_2609_12069.arma11H`, `Papers.arxiv_2609_12069.isSchurStable_arma11F`,
  `Papers.arxiv_2609_12069.isNonWhiteObserver_arma11`,
  `Papers.arxiv_2609_12069.spectralFactorTransfer_arma11`.

## Source correspondence

- Section I, `\eqref{eq:channel}`: `channelOutput`.
- Section II-A, `\eqref{eq:ss_output}`, Assumption 1, Assumption 2: `RMat`, `noiseCovMatrix`,
  `ssmStateStep`, `ssmNoiseOutput`,
  `isSchurStable_iff_spectralRadius_lt_one_of_pos`, `IsAsymptoticallyWhiteObserver`,
  `IsNonWhiteObserver`.
- Section II-B, `\eqref{eq:shat_recursion}`, `\eqref{eq:Ricatti equation}`, `\eqref{eq:obs_form}`,
  and Section IV-C: `kalmanPsi`, `kalmanGainP`, `filteringRiccatiStep`, `IsFilteringDARE`,
  `exists_isFilteringDARE`, `observerState`, `observerOutput`, `observerOutput_eq_sum`,
  `isNonWhiteObserver_iff_exists_markovParam_ne_zero`.
- Section II-C, `\eqref{eq:SKH_scalar}`, `\eqref{eq:SKH_policy}`, `\eqref{eq:shathat_recursion}`,
  `\eqref{eq:noise_driven_difference}`, and Section IV-A (`\eqref{eq:def_Riccati_shat}`,
  `\eqref{eq:def_schur}`): `decisionMatrix`, `psiY`, `psiY_eq_fromCols_mul`, `gainY`, `riccatiLMI`,
  `lmiMatrixA`, `lmiMatrixB`, `lmiMatrixC`, `riccatiLMI_eq_lmiMatrices`, `IsFeasibleQ`,
  `IsFeasiblePair`, `capacityObj`, `IsOptimalQ`, `IsOptimalPair`, `isFeasiblePair_zero`,
  `isOptimalQ_imp_p_eq`, `isOptimalPair_iff_isOptimalQ`, `schurLMI`, `schurQ`, `feedbackIndepVar`,
  `posSemidef_decisionMatrix_iff`, `posSemidef_riccatiLMI_iff_posSemidef_schurLMI`,
  `stationaryInputLaw`, `decoderEstimateStep`, `observerState_sub_decoderEstimateStep_of_m_zero`.
- Section II-D, `\eqref{eq:factor_realization}`, `\eqref{eq:psd_output}`, and Example 1:
  `spectralFactorTransfer`, `isFilteringDARE_zero_of_psd_realization`, `arma11F`, `arma11G`,
  `arma11H`, `isSchurStable_arma11F`, `isNonWhiteObserver_arma11`, `spectralFactorTransfer_arma11`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix
open scoped Topology Matrix MatrixOrder

namespace Papers.arxiv_2609_12069

/-! ### Section II-A: State-space noise model and `Fin 1` matrix helpers -/

/-- The $1 \times 1$ real matrix with single entry `R`. -/
def RMat (R : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ R

/-- Definitional formula for `RMat`. -/
theorem RMat_def (R : ℝ) : RMat R = Matrix.of fun _ _ ↦ R := rfl

/-- Entrywise evaluation of `RMat`. -/
@[simp, grind =]
theorem RMat_apply (R : ℝ) (i j : Fin 1) : RMat R i j = R := rfl

/-- Every $1 \times 1$ real matrix equals `RMat` of its `(0, 0)` entry. -/
theorem eq_RMat (M : Matrix (Fin 1) (Fin 1) ℝ) : M = RMat (M 0 0) := by
  ext i j; rw [Fin.eq_zero i, Fin.eq_zero j, RMat_apply]

@[simp] theorem RMat_zero : RMat 0 = 0 := by ext i j; rfl
@[simp] theorem RMat_one : RMat 1 = 1 := by ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; rfl
@[simp] theorem RMat_add (a b : ℝ) : RMat (a + b) = RMat a + RMat b := by ext i j; rfl
@[simp] theorem RMat_sub (a b : ℝ) : RMat (a - b) = RMat a - RMat b := by ext i j; rfl
@[simp] theorem RMat_neg (a : ℝ) : RMat (-a) = -RMat a := by ext i j; rfl
@[simp] theorem RMat_smul (c a : ℝ) : RMat (c * a) = c • RMat a := by ext i j; rfl
@[simp] theorem RMat_mul_RMat (a b : ℝ) : RMat a * RMat b = RMat (a * b) := by
  ext i j; simp [Matrix.mul_apply]
@[simp] theorem transpose_RMat (R : ℝ) : (RMat R)ᵀ = RMat R := by ext i j; rfl

/-- Symmetry of the $1 \times 1$ real matrix `RMat R`. -/
theorem isSymm_RMat (R : ℝ) : (RMat R).IsSymm := transpose_RMat R

/-- Hermiticity of the $1 \times 1$ real matrix `RMat R`. -/
theorem isHermitian_RMat (R : ℝ) : (RMat R).IsHermitian := by
  rw [isHermitian_iff_isSymm]; exact isSymm_RMat R

/-- Right multiplication of a column vector matrix `M : Matrix n (Fin 1) ℝ` by `RMat R` is scalar
multiplication by `R`. -/
theorem mul_RMat {n : Type*} (M : Matrix n (Fin 1) ℝ) (R : ℝ) : M * RMat R = R • M := by
  ext i j; rw [Fin.eq_zero j]; simp [Matrix.mul_apply, mul_comm]

/-- Left multiplication of a row vector matrix `M : Matrix (Fin 1) n ℝ` by `RMat R` is scalar
multiplication by `R`. -/
theorem RMat_mul {n : Type*} (R : ℝ) (M : Matrix (Fin 1) n ℝ) : RMat R * M = R • M := by
  ext i j; rw [Fin.eq_zero i]; simp [Matrix.mul_apply]

/-- Nonsingular inverse of `RMat R` equals `RMat R⁻¹`. -/
theorem RMat_inv (R : ℝ) : (RMat R)⁻¹ = RMat R⁻¹ := by
  ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp

/-- Positive semidefiniteness of `RMat R` is equivalent to `0 ≤ R`. -/
theorem posSemidef_RMat_iff {R : ℝ} : (RMat R).PosSemidef ↔ 0 ≤ R := by
  refine ⟨fun h ↦ by simpa using h.diag_nonneg (i := 0), fun h ↦ ?_⟩
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_RMat R) fun x ↦ ?_
  have hx : star x ⬝ᵥ (RMat R *ᵥ x) = R * (x 0 * x 0) := by simp [dotProduct, mulVec]; ring
  rw [hx]; exact mul_nonneg h (mul_self_nonneg (x 0))

/-- Positive definiteness of `RMat R` is equivalent to `0 < R`. -/
theorem posDef_RMat_iff {R : ℝ} : (RMat R).PosDef ↔ 0 < R := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := h.dotProduct_mulVec_pos (x := fun _ ↦ 1) (fun h0 ↦ one_ne_zero (congrFun h0 0))
    simpa [dotProduct, mulVec] using h1
  · refine PosDef.of_dotProduct_mulVec_pos (isHermitian_RMat R) fun x hx ↦ ?_
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by rw [Fin.eq_zero i]; exact h0)
    have hval : star x ⬝ᵥ (RMat R *ᵥ x) = R * (x 0 * x 0) := by simp [dotProduct, mulVec]; ring
    rw [hval]; exact mul_pos h (mul_self_pos.mpr hx0)

/-- Hermitian pseudoinverse of `RMat R` when `0 < R`. -/
theorem hermitianPseudoInverse_RMat_of_pos {R : ℝ} (hR : 0 < R) :
    (RMat R).hermitianPseudoInverse = RMat R⁻¹ := by
  rw [hermitianPseudoInverse_of_posDef (posDef_RMat_iff.mpr hR), RMat_inv]

/-- Joint covariance matrix $\begin{pmatrix} U & L \\ L^\top & R \end{pmatrix}$ of the state-space
disturbance pair $(u_i, r_i) \in \mathbb{R}^q \times \mathbb{R}$. -/
def noiseCovMatrix {q : ℕ} (U : Matrix (Fin q) (Fin q) ℝ) (L : Matrix (Fin q) (Fin 1) ℝ)
    (R : ℝ) : Matrix (Fin q ⊕ Fin 1) (Fin q ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks U L Lᵀ (RMat R)

/-- Definitional formula for `noiseCovMatrix`. -/
theorem noiseCovMatrix_def {q : ℕ} (U : Matrix (Fin q) (Fin q) ℝ) (L : Matrix (Fin q) (Fin 1) ℝ)
    (R : ℝ) : noiseCovMatrix U L R = Matrix.fromBlocks U L Lᵀ (RMat R) := rfl

/-- Linear state-space transition step $s_{i+1} = F s_i + G u_i$. -/
def ssmStateStep {d q : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (G : Matrix (Fin d) (Fin q) ℝ)
    (s : Fin d → ℝ) (u : Fin q → ℝ) : Fin d → ℝ :=
  F *ᵥ s + G *ᵥ u

/-- Definitional formula for `ssmStateStep`. -/
theorem ssmStateStep_def {d q : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (G : Matrix (Fin d) (Fin q) ℝ)
    (s : Fin d → ℝ) (u : Fin q → ℝ) : ssmStateStep F G s u = F *ᵥ s + G *ᵥ u := rfl

/-- Entrywise evaluation of `ssmStateStep`. -/
@[simp, grind =]
theorem ssmStateStep_apply {d q : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (G : Matrix (Fin d) (Fin q) ℝ)
    (s : Fin d → ℝ) (u : Fin q → ℝ) (j : Fin d) :
    ssmStateStep F G s u j = (F *ᵥ s) j + (G *ᵥ u) j := rfl

/-- Linear state-space noise output $z_i = H s_i + r_i$. -/
def ssmNoiseOutput {d : ℕ} (H : Matrix (Fin 1) (Fin d) ℝ) (s : Fin d → ℝ) (r : ℝ) : ℝ :=
  (H *ᵥ s) 0 + r

/-- Definitional formula for `ssmNoiseOutput`. -/
@[simp, grind =]
theorem ssmNoiseOutput_def {d : ℕ} (H : Matrix (Fin 1) (Fin d) ℝ) (s : Fin d → ℝ) (r : ℝ) :
    ssmNoiseOutput H s r = (H *ᵥ s) 0 + r := rfl

/-- Additive scalar channel output $y_i = x_i + z_i$. -/
def channelOutput (x z : ℝ) : ℝ := x + z

/-- Definitional formula for `channelOutput`. -/
@[simp, grind =]
theorem channelOutput_def (x z : ℝ) : channelOutput x z = x + z := rfl

/-- For positive state dimension $d > 0$, a real state transition matrix `F` is Schur stable if and
only if its complex spectral radius is strictly less than $1$. -/
theorem isSchurStable_iff_spectralRadius_lt_one_of_pos {d : ℕ} (hd : 0 < d)
    {F : Matrix (Fin d) (Fin d) ℝ} :
    F.IsSchurStable ↔ spectralRadius ℂ (F.map Complex.ofRealHom) < 1 := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  exact Matrix.isSchurStable_iff_spectralRadius_lt_one

/-! ### Section II-B: Kalman filter, filtering DARE, and steady-state observer form -/

private lemma posSemidef_mul_transpose_self {m n : Type*} [Fintype n] [Finite m]
    (M : Matrix m n ℝ) {S : Matrix n n ℝ} (hS : S.PosSemidef) :
    (M * S * Mᵀ).PosSemidef := by
  have h := hS.conjTranspose_mul_mul_same Mᵀ
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using h

private lemma mul_posSemidef_transpose_apply_nonneg {n : Type*} [Fintype n]
    (M : Matrix (Fin 1) n ℝ) {S : Matrix n n ℝ} (hS : S.PosSemidef) :
    0 ≤ (M * S * Mᵀ) 0 0 :=
  (posSemidef_mul_transpose_self M hS).diag_nonneg

/-- Steady-state Kalman innovation variance $\Psi = H \Sigma H^\top + R$. -/
def kalmanPsi {d : ℕ} (H : Matrix (Fin 1) (Fin d) ℝ) (R : ℝ)
    («Σ» : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (H * «Σ» * Hᵀ) 0 0 + R

/-- Definitional formula for `kalmanPsi`. -/
@[simp, grind =]
theorem kalmanPsi_def {d : ℕ} (H : Matrix (Fin 1) (Fin d) ℝ) (R : ℝ)
    («Σ» : Matrix (Fin d) (Fin d) ℝ) :
    kalmanPsi H R «Σ» = (H * «Σ» * Hᵀ) 0 0 + R := rfl

/-- When the state error covariance $\Sigma$ is positive semidefinite, $\Psi \ge R$. -/
theorem kalmanPsi_ge_of_posSemidef {d : ℕ} (H : Matrix (Fin 1) (Fin d) ℝ) (R : ℝ)
    {«Σ» : Matrix (Fin d) (Fin d) ℝ} (hSigma : «Σ».PosSemidef) :
    R ≤ kalmanPsi H R «Σ» := by
  rw [kalmanPsi_def]; linarith [mul_posSemidef_transpose_apply_nonneg H hSigma]

/-- When $\Sigma \succeq 0$ and $R > 0$, the innovation variance $\Psi$ is strictly positive. -/
theorem kalmanPsi_pos {d : ℕ} (H : Matrix (Fin 1) (Fin d) ℝ) {R : ℝ}
    {«Σ» : Matrix (Fin d) (Fin d) ℝ} (hSigma : «Σ».PosSemidef) (hR : 0 < R) :
    0 < kalmanPsi H R «Σ» :=
  hR.trans_le (kalmanPsi_ge_of_posSemidef H R hSigma)

/-- Predictor Kalman gain $K_p = (F \Sigma H^\top + G L) \Psi^{-1}$. -/
noncomputable def kalmanGainP {d q : ℕ} (F : Matrix (Fin d) (Fin d) ℝ)
    (G : Matrix (Fin d) (Fin q) ℝ) (H : Matrix (Fin 1) (Fin d) ℝ)
    (L : Matrix (Fin q) (Fin 1) ℝ) (R : ℝ) («Σ» : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin 1) ℝ :=
  (kalmanPsi H R «Σ»)⁻¹ • (F * «Σ» * Hᵀ + G * L)

/-- Definitional formula for `kalmanGainP`. -/
theorem kalmanGainP_def {d q : ℕ} (F : Matrix (Fin d) (Fin d) ℝ)
    (G : Matrix (Fin d) (Fin q) ℝ) (H : Matrix (Fin 1) (Fin d) ℝ)
    (L : Matrix (Fin q) (Fin 1) ℝ) (R : ℝ) («Σ» : Matrix (Fin d) (Fin d) ℝ) :
    kalmanGainP F G H L R «Σ» = (kalmanPsi H R «Σ»)⁻¹ • (F * «Σ» * Hᵀ + G * L) := rfl

/-- Entrywise evaluation of `kalmanGainP`. -/
@[simp, grind =]
theorem kalmanGainP_apply {d q : ℕ} (F : Matrix (Fin d) (Fin d) ℝ)
    (G : Matrix (Fin d) (Fin q) ℝ) (H : Matrix (Fin 1) (Fin d) ℝ)
    (L : Matrix (Fin q) (Fin 1) ℝ) (R : ℝ) («Σ» : Matrix (Fin d) (Fin d) ℝ)
    (i : Fin d) (j : Fin 1) :
    kalmanGainP F G H L R «Σ» i j = (kalmanPsi H R «Σ»)⁻¹ * (F * «Σ» * Hᵀ + G * L) i j := rfl

/-- One-step filtering discrete-time Riccati operator
$F \Sigma F^\top + G U G^\top - \Psi K_p K_p^\top$. -/
noncomputable def filteringRiccatiStep {d q : ℕ} (F : Matrix (Fin d) (Fin d) ℝ)
    (G : Matrix (Fin d) (Fin q) ℝ) (H : Matrix (Fin 1) (Fin d) ℝ)
    (U : Matrix (Fin q) (Fin q) ℝ) (L : Matrix (Fin q) (Fin 1) ℝ) (R : ℝ)
    («Σ» : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  F * «Σ» * Fᵀ + G * U * Gᵀ -
    kalmanPsi H R «Σ» • (kalmanGainP F G H L R «Σ» * (kalmanGainP F G H L R «Σ»)ᵀ)

/-- Definitional formula for `filteringRiccatiStep`. -/
theorem filteringRiccatiStep_def {d q : ℕ} (F : Matrix (Fin d) (Fin d) ℝ)
    (G : Matrix (Fin d) (Fin q) ℝ) (H : Matrix (Fin 1) (Fin d) ℝ)
    (U : Matrix (Fin q) (Fin q) ℝ) (L : Matrix (Fin q) (Fin 1) ℝ) (R : ℝ)
    («Σ» : Matrix (Fin d) (Fin d) ℝ) :
    filteringRiccatiStep F G H U L R «Σ» =
      F * «Σ» * Fᵀ + G * U * Gᵀ -
        kalmanPsi H R «Σ» • (kalmanGainP F G H L R «Σ» * (kalmanGainP F G H L R «Σ»)ᵀ) := rfl

/-- Predicate stating that $\Sigma \succeq 0$ is a positive-semidefinite solution to the filtering
discrete algebraic Riccati equation $\Sigma = F \Sigma F^\top + G U G^\top - K_p \Psi K_p^\top$. -/
def IsFilteringDARE {d q : ℕ} (F : Matrix (Fin d) (Fin d) ℝ)
    (G : Matrix (Fin d) (Fin q) ℝ) (H : Matrix (Fin 1) (Fin d) ℝ)
    (U : Matrix (Fin q) (Fin q) ℝ) (L : Matrix (Fin q) (Fin 1) ℝ) (R : ℝ)
    («Σ» : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  «Σ».PosSemidef ∧ filteringRiccatiStep F G H U L R «Σ» = «Σ»

/-- Definitional formula for `IsFilteringDARE`. -/
theorem isFilteringDARE_def {d q : ℕ} (F : Matrix (Fin d) (Fin d) ℝ)
    (G : Matrix (Fin d) (Fin q) ℝ) (H : Matrix (Fin 1) (Fin d) ℝ)
    (U : Matrix (Fin q) (Fin q) ℝ) (L : Matrix (Fin q) (Fin 1) ℝ) (R : ℝ)
    («Σ» : Matrix (Fin d) (Fin d) ℝ) :
    IsFilteringDARE F G H U L R «Σ» =
      («Σ».PosSemidef ∧ filteringRiccatiStep F G H U L R «Σ» = «Σ») := rfl

/-- Characterization of `IsFilteringDARE`. -/
@[simp, grind =]
theorem isFilteringDARE_iff {d q : ℕ} {F : Matrix (Fin d) (Fin d) ℝ}
    {G : Matrix (Fin d) (Fin q) ℝ} {H : Matrix (Fin 1) (Fin d) ℝ}
    {U : Matrix (Fin q) (Fin q) ℝ} {L : Matrix (Fin q) (Fin 1) ℝ} {R : ℝ}
    {«Σ» : Matrix (Fin d) (Fin d) ℝ} :
    IsFilteringDARE F G H U L R «Σ» ↔
      «Σ».PosSemidef ∧ filteringRiccatiStep F G H U L R «Σ» = «Σ» := Iff.rfl

private lemma filteringRiccatiStep_eq_riccatiStep {d q : ℕ} (F : Matrix (Fin d) (Fin d) ℝ)
    (G : Matrix (Fin d) (Fin q) ℝ) (H : Matrix (Fin 1) (Fin d) ℝ)
    (U : Matrix (Fin q) (Fin q) ℝ) (L : Matrix (Fin q) (Fin 1) ℝ) {R : ℝ}
    {«Σ» : Matrix (Fin d) (Fin d) ℝ} (hR : R ≠ 0) (hΨ : kalmanPsi H R «Σ» ≠ 0)
    (hSigma : «Σ».IsSymm) :
    filteringRiccatiStep F G H U L R «Σ» =
      Matrix.riccatiStep (F - R⁻¹ • (G * L * H))ᵀ Hᵀ
        (G * (U - R⁻¹ • (L * Lᵀ)) * Gᵀ) (RMat R) «Σ» := by
  set S : ℝ := (H * «Σ» * Hᵀ) 0 0
  set Ψ : ℝ := kalmanPsi H R «Σ»
  set J : Matrix (Fin d) (Fin 1) ℝ := G * L
  set Kraw : Matrix (Fin d) (Fin 1) ℝ := F * «Σ» * Hᵀ
  have hΨ_eq : Ψ = S + R := rfl
  have hHSH : H * «Σ» * Hᵀ = RMat S := eq_RMat (H * «Σ» * Hᵀ)
  have hHKraw : (F * «Σ» * Hᵀ)ᵀ = H * «Σ» * Fᵀ := by
    rw [transpose_mul, transpose_mul, transpose_transpose, hSigma.eq, Matrix.mul_assoc]
  have hHess : lqrControlHessian Hᵀ (RMat R) «Σ» = RMat Ψ := by
    rw [lqrControlHessian_def, transpose_transpose, hHSH, ← RMat_add, add_comm R S, ← hΨ_eq]
  have hAt : ((F - R⁻¹ • (G * L * H))ᵀ)ᵀ = F - R⁻¹ • (J * H) := by simp [J, Matrix.mul_assoc]
  have hA : (F - R⁻¹ • (G * L * H))ᵀ = Fᵀ - R⁻¹ • (Hᵀ * Jᵀ) := by
    rw [transpose_sub, transpose_smul, transpose_mul, transpose_mul]
  have hAtSB : ((F - R⁻¹ • (G * L * H))ᵀ)ᵀ * «Σ» * Hᵀ = Kraw - (R⁻¹ * S) • J := by
    rw [hAt, Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul]
    have h1 : J * H * «Σ» * Hᵀ = S • J := by
      calc J * H * «Σ» * Hᵀ = J * (H * «Σ» * Hᵀ) := by simp only [Matrix.mul_assoc]
        _ = J * RMat S := by rw [hHSH]
        _ = S • J := mul_RMat J S
    rw [h1, smul_smul]
  have hBSA : (Hᵀ)ᵀ * «Σ» * (F - R⁻¹ • (G * L * H))ᵀ = Krawᵀ - (R⁻¹ * S) • Jᵀ := by
    have htr := congrArg Matrix.transpose hAtSB
    simpa only [transpose_mul, transpose_sub, transpose_smul, transpose_transpose, hSigma.eq,
      Matrix.mul_assoc] using htr
  have hAtSA : ((F - R⁻¹ • (G * L * H))ᵀ)ᵀ * «Σ» * (F - R⁻¹ • (G * L * H))ᵀ =
      F * «Σ» * Fᵀ - R⁻¹ • (Kraw * Jᵀ + J * Krawᵀ) + (R⁻¹ * R⁻¹ * S) • (J * Jᵀ) := by
    rw [hAt, hA, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul]
    have h1 : F * «Σ» * (Hᵀ * Jᵀ) = Kraw * Jᵀ := by simp [Kraw, Matrix.mul_assoc]
    have h2 : J * H * «Σ» * Fᵀ = J * Krawᵀ := by rw [hHKraw]; simp [Matrix.mul_assoc]
    have h3 : R⁻¹ • (R⁻¹ • (J * H * «Σ») * (Hᵀ * Jᵀ)) = (R⁻¹ * R⁻¹ * S) • (J * Jᵀ) := by
      rw [Matrix.smul_mul, smul_smul]
      calc (R⁻¹ * R⁻¹) • (J * H * «Σ» * (Hᵀ * Jᵀ))
          = (R⁻¹ * R⁻¹) • (J * (H * «Σ» * Hᵀ) * Jᵀ) := by simp only [Matrix.mul_assoc]
        _ = (R⁻¹ * R⁻¹) • (J * RMat S * Jᵀ) := by rw [hHSH]
        _ = (R⁻¹ * R⁻¹) • ((S • J) * Jᵀ) := by rw [mul_RMat]
        _ = (R⁻¹ * R⁻¹ * S) • (J * Jᵀ) := by rw [Matrix.smul_mul, smul_smul]
    rw [h1, h2, h3]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hQ : G * (U - R⁻¹ • (L * Lᵀ)) * Gᵀ = G * U * Gᵀ - R⁻¹ • (J * Jᵀ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hJJ : G * (L * Lᵀ) * Gᵀ = J * Jᵀ := by simp [J, transpose_mul, Matrix.mul_assoc]
    rw [hJJ]
  have hgain_term :
      kalmanPsi H R «Σ» • (kalmanGainP F G H L R «Σ» * (kalmanGainP F G H L R «Σ»)ᵀ) =
        Ψ⁻¹ • (Kraw * Krawᵀ) + Ψ⁻¹ • (Kraw * Jᵀ + J * Krawᵀ) + Ψ⁻¹ • (J * Jᵀ) := by
    rw [kalmanGainP_def]
    change Ψ • ((Ψ⁻¹ • (Kraw + J)) * (Ψ⁻¹ • (Kraw + J))ᵀ) = _
    rw [transpose_smul, transpose_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hΨ]; ring
  have hricc_term :
      ((F - R⁻¹ • (G * L * H))ᵀ)ᵀ * «Σ» * Hᵀ * (lqrControlHessian Hᵀ (RMat R) «Σ»)⁻¹ *
          ((Hᵀ)ᵀ * «Σ» * (F - R⁻¹ • (G * L * H))ᵀ) =
        Ψ⁻¹ • (Kraw * Krawᵀ) - (Ψ⁻¹ * (R⁻¹ * S)) • (Kraw * Jᵀ + J * Krawᵀ) +
          (Ψ⁻¹ * ((R⁻¹ * S) * (R⁻¹ * S))) • (J * Jᵀ) := by
    rw [hHess, RMat_inv, hAtSB, hBSA, mul_RMat, Matrix.smul_mul,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.smul_mul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [filteringRiccatiStep_def, riccatiStep_def, hQ, hAtSA, hgain_term, hricc_term]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hΨ_ne : S + R ≠ 0 := hΨ_eq ▸ hΨ
  rw [hΨ_eq]
  field_simp [hR, hΨ_ne]; ring

/-- Existence of a positive-semidefinite solution to the filtering discrete algebraic Riccati
equation whenever $F$ is Schur stable, the joint disturbance covariance is positive semidefinite,
and $R > 0$. -/
theorem exists_isFilteringDARE {d q : ℕ} {F : Matrix (Fin d) (Fin d) ℝ}
    {G : Matrix (Fin d) (Fin q) ℝ} {H : Matrix (Fin 1) (Fin d) ℝ}
    {U : Matrix (Fin q) (Fin q) ℝ} {L : Matrix (Fin q) (Fin 1) ℝ} {R : ℝ}
    (hF : F.IsSchurStable) (hcov : (noiseCovMatrix U L R).PosSemidef) (hR : 0 < R) :
    ∃ «Σ» : Matrix (Fin d) (Fin d) ℝ, IsFilteringDARE F G H U L R «Σ» := by
  let A : Matrix (Fin d) (Fin d) ℝ := (F - R⁻¹ • (G * L * H))ᵀ
  let B : Matrix (Fin d) (Fin 1) ℝ := Hᵀ
  let Q : Matrix (Fin d) (Fin d) ℝ := G * (U - R⁻¹ • (L * Lᵀ)) * Gᵀ
  have hR_posDef : (RMat R).PosDef := posDef_RMat_iff.mpr hR
  have hU_schur : (U - R⁻¹ • (L * Lᵀ)).PosSemidef := by
    have h1 := (posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₂₂.mp hcov).2.2
    rwa [hermitianPseudoInverse_RMat_of_pos hR, mul_RMat, Matrix.smul_mul] at h1
  have hQ_psd : Q.PosSemidef := posSemidef_mul_transpose_self G hU_schur
  have hstab : IsStabilizable A B := by
    rw [isStabilizable_iff]
    refine ⟨-(R⁻¹ • (G * L)ᵀ), ?_⟩
    have hcl : A - B * -(R⁻¹ • (G * L)ᵀ) = Fᵀ := by
      dsimp only [A, B]
      rw [transpose_sub, transpose_smul, Matrix.mul_neg, sub_neg_eq_add, Matrix.mul_smul,
        transpose_mul (G * L) H, sub_add_cancel]
    rw [hcl]; exact hF.transpose
  obtain ⟨hSigma_psd, hdare⟩ := riccatiStep_loewnerLim_riccatiIter hQ_psd hR_posDef hstab
  set Sigmastar := loewnerLim (riccatiIter A B Q (RMat R) 0)
  refine ⟨Sigmastar, isFilteringDARE_iff.mpr ⟨hSigma_psd, ?_⟩⟩
  rw [filteringRiccatiStep_eq_riccatiStep F G H U L hR.ne'
    (kalmanPsi_pos H hSigma_psd hR).ne' hSigma_psd.isHermitian.isSymm]
  exact hdare

/-- Steady-state Kalman observer state trajectory $\hat{s}_i$ initialized at $\hat{s}_0 = s_1$
and driven by the scalar innovation sequence $e : \mathbb{N} \to \mathbb{R}$ via
$\hat{s}_{i+1} = F \hat{s}_i + K_p e_i$. -/
def observerState {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (Kp : Matrix (Fin d) (Fin 1) ℝ)
    (s₁ : Fin d → ℝ) (e : ℕ → ℝ) : ℕ → Fin d → ℝ
  | 0 => s₁
  | i + 1 => F *ᵥ observerState F Kp s₁ e i + e i • fun j ↦ Kp j 0

/-- Initial state of `observerState` at time $0$. -/
@[simp, grind =]
theorem observerState_zero {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (Kp : Matrix (Fin d) (Fin 1) ℝ)
    (s₁ : Fin d → ℝ) (e : ℕ → ℝ) : observerState F Kp s₁ e 0 = s₁ := rfl

/-- One-step recursion for `observerState`. -/
@[simp, grind =]
theorem observerState_succ {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (Kp : Matrix (Fin d) (Fin 1) ℝ)
    (s₁ : Fin d → ℝ) (e : ℕ → ℝ) (i : ℕ) :
    observerState F Kp s₁ e (i + 1) =
      F *ᵥ observerState F Kp s₁ e i + e i • fun j ↦ Kp j 0 := rfl

/-- Closed-form rollout of the steady-state observer state $\hat{s}_i$:
$\hat{s}_i = F^i s_1 + \sum_{k=0}^{i-1} e_{i-1-k} F^k K_p$. -/
theorem observerState_eq_sum {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ)
    (Kp : Matrix (Fin d) (Fin 1) ℝ) (s₁ : Fin d → ℝ) (e : ℕ → ℝ) (i : ℕ) :
    observerState F Kp s₁ e i =
      (F ^ i) *ᵥ s₁ + ∑ k ∈ Finset.range i, e (i - 1 - k) • ((F ^ k) *ᵥ fun j ↦ Kp j 0) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [observerState_succ, ih, mulVec_add, mulVec_mulVec, ← pow_succ', mulVec_sum]
    have hsum :
        (∑ x ∈ Finset.range i, F *ᵥ (e (i - 1 - x) • ((F ^ x) *ᵥ fun j ↦ Kp j 0))) +
            (e i • fun j ↦ Kp j 0) =
          ∑ k ∈ Finset.range (i + 1), e (i - k) • ((F ^ k) *ᵥ fun j ↦ Kp j 0) := by
      rw [Finset.sum_range_succ', pow_zero, one_mulVec, Nat.sub_zero]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mulVec_smul, mulVec_mulVec, ← pow_succ', show i - 1 - k = i - (k + 1) by omega]
    rw [add_assoc, hsum]
    simp only [Nat.add_sub_cancel]

/-- Steady-state observer output $z_i = H \hat{s}_i + e_i$. -/
def observerOutput {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (H : Matrix (Fin 1) (Fin d) ℝ)
    (Kp : Matrix (Fin d) (Fin 1) ℝ) (s₁ : Fin d → ℝ) (e : ℕ → ℝ) (i : ℕ) : ℝ :=
  (H *ᵥ observerState F Kp s₁ e i) 0 + e i

/-- Definitional formula for `observerOutput`. -/
@[simp, grind =]
theorem observerOutput_def {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (H : Matrix (Fin 1) (Fin d) ℝ)
    (Kp : Matrix (Fin d) (Fin 1) ℝ) (s₁ : Fin d → ℝ) (e : ℕ → ℝ) (i : ℕ) :
    observerOutput F H Kp s₁ e i = (H *ᵥ observerState F Kp s₁ e i) 0 + e i := rfl

/-- Closed-form Markov-parameter rollout of the steady-state observer output:
$z_i = H F^i s_1 + e_i + \sum_{k=0}^{i-1} (H F^k K_p)_{0,0}\, e_{i-1-k}$. -/
theorem observerOutput_eq_sum {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ)
    (H : Matrix (Fin 1) (Fin d) ℝ) (Kp : Matrix (Fin d) (Fin 1) ℝ)
    (s₁ : Fin d → ℝ) (e : ℕ → ℝ) (i : ℕ) :
    observerOutput F H Kp s₁ e i =
      ((H * (F ^ i)) *ᵥ s₁) 0 + e i +
        ∑ k ∈ Finset.range i, (H * (F ^ k) * Kp) 0 0 * e (i - 1 - k) := by
  rw [observerOutput_def, observerState_eq_sum, mulVec_add, mulVec_mulVec, Pi.add_apply,
    mulVec_sum, Finset.sum_apply]
  have hsum :
      (∑ k ∈ Finset.range i, (H *ᵥ (e (i - 1 - k) • ((F ^ k) *ᵥ fun j ↦ Kp j 0))) 0) =
        ∑ k ∈ Finset.range i, (H * (F ^ k) * Kp) 0 0 * e (i - 1 - k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mulVec_smul, mulVec_mulVec, Pi.smul_apply, smul_eq_mul, mul_comm]
    congr 1
  rw [hsum]; ring

/-- The steady-state observer realization $(F, H, K_p)$ is **asymptotically white** if for every
initial state $s_1$ and innovation sequence $e$, the predictable component $z_i - e_i$ converges to
$0$ as $i \to \infty$. -/
def IsAsymptoticallyWhiteObserver {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ)
    (H : Matrix (Fin 1) (Fin d) ℝ) (Kp : Matrix (Fin d) (Fin 1) ℝ) : Prop :=
  ∀ (s₁ : Fin d → ℝ) (e : ℕ → ℝ),
    Tendsto (fun i ↦ observerOutput F H Kp s₁ e i - e i) atTop (𝓝 0)

/-- Definitional formula for `IsAsymptoticallyWhiteObserver`. -/
theorem isAsymptoticallyWhiteObserver_def {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ)
    (H : Matrix (Fin 1) (Fin d) ℝ) (Kp : Matrix (Fin d) (Fin 1) ℝ) :
    IsAsymptoticallyWhiteObserver F H Kp =
      ∀ (s₁ : Fin d → ℝ) (e : ℕ → ℝ),
        Tendsto (fun i ↦ observerOutput F H Kp s₁ e i - e i) atTop (𝓝 0) := rfl

/-- The steady-state observer realization $(F, H, K_p)$ is **non-white** if it is not
asymptotically white. -/
def IsNonWhiteObserver {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (H : Matrix (Fin 1) (Fin d) ℝ)
    (Kp : Matrix (Fin d) (Fin 1) ℝ) : Prop :=
  ¬ IsAsymptoticallyWhiteObserver F H Kp

/-- Definitional formula for `IsNonWhiteObserver`. -/
@[simp, grind =]
theorem isNonWhiteObserver_iff {d : ℕ} {F : Matrix (Fin d) (Fin d) ℝ}
    {H : Matrix (Fin 1) (Fin d) ℝ} {Kp : Matrix (Fin d) (Fin 1) ℝ} :
    IsNonWhiteObserver F H Kp ↔ ¬ IsAsymptoticallyWhiteObserver F H Kp := Iff.rfl

/-- If $F$ is Schur stable and all Markov parameters $(H F^k K_p)_{0,0}$ vanish, then the
observer output is asymptotically white. -/
theorem isAsymptoticallyWhiteObserver_of_forall_markovParam_eq_zero {d : ℕ}
    {F : Matrix (Fin d) (Fin d) ℝ} {H : Matrix (Fin 1) (Fin d) ℝ}
    {Kp : Matrix (Fin d) (Fin 1) ℝ} (hF : F.IsSchurStable)
    (hM : ∀ k : ℕ, (H * (F ^ k) * Kp) 0 0 = 0) :
    IsAsymptoticallyWhiteObserver F H Kp := by
  intro s₁ e
  have hcont : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ ((H * M) *ᵥ s₁) 0) := by fun_prop
  have hlim : Tendsto (fun i : ℕ ↦ ((H * (F ^ i)) *ᵥ s₁) 0) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Matrix.mul_zero, zero_mulVec, Pi.zero_apply] using
      (hcont.tendsto 0).comp (isSchurStable_iff.mp hF)
  refine hlim.congr fun i ↦ ?_
  rw [observerOutput_eq_sum]; simp [hM]

/-- If $F$ is Schur stable and $(F, H, K_p)$ is non-white, then at least one Markov parameter
$(H F^k K_p)_{0,0}$ is nonzero. -/
theorem exists_markovParam_ne_zero_of_isNonWhiteObserver {d : ℕ}
    {F : Matrix (Fin d) (Fin d) ℝ} {H : Matrix (Fin 1) (Fin d) ℝ}
    {Kp : Matrix (Fin d) (Fin 1) ℝ} (hF : F.IsSchurStable)
    (hnw : IsNonWhiteObserver F H Kp) :
    ∃ k : ℕ, (H * (F ^ k) * Kp) 0 0 ≠ 0 := by
  by_contra! hzero
  exact hnw (isAsymptoticallyWhiteObserver_of_forall_markovParam_eq_zero hF hzero)

private noncomputable def markovCancelSeqAux (a : ℕ → ℝ) (k₀ : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | N + 1, m =>
    if m < N then markovCancelSeqAux a k₀ N m
    else (a k₀)⁻¹ * (1 - ∑ j ∈ Finset.range N, a (N + k₀ - j) * markovCancelSeqAux a k₀ N j)

private lemma markovCancelSeqAux_eq_of_lt (a : ℕ → ℝ) (k₀ : ℕ) {n N : ℕ} (h : n < N) :
    markovCancelSeqAux a k₀ N n = markovCancelSeqAux a k₀ (n + 1) n := by
  induction N, h using Nat.le_induction with
  | base => rfl
  | succ N hle ih =>
    rw [markovCancelSeqAux]
    split_ifs with hlt
    · exact ih
    · omega

/-- Conversely, if some Markov parameter $(H F^k K_p)_{0,0}$ is nonzero, then $(F, H, K_p)$ is a
non-white observer. -/
theorem isNonWhiteObserver_of_exists_markovParam_ne_zero {d : ℕ}
    {F : Matrix (Fin d) (Fin d) ℝ} {H : Matrix (Fin 1) (Fin d) ℝ}
    {Kp : Matrix (Fin d) (Fin 1) ℝ} (hex : ∃ k : ℕ, (H * (F ^ k) * Kp) 0 0 ≠ 0) :
    IsNonWhiteObserver F H Kp := by
  classical
  intro hwhite
  let a : ℕ → ℝ := fun k ↦ (H * (F ^ k) * Kp) 0 0
  have hex_a : ∃ k : ℕ, a k ≠ 0 := hex
  let k₀ : ℕ := Nat.find hex_a
  have hk₀_ne : a k₀ ≠ 0 := Nat.find_spec hex_a
  have hk₀_min : ∀ k < k₀, a k = 0 := fun k hk ↦ Decidable.not_not.mp (Nat.find_min hex_a hk)
  let eRec : ℕ → ℝ := fun n ↦ markovCancelSeqAux a k₀ (n + 1) n
  have heRec_eq : ∀ n : ℕ,
      eRec n = (a k₀)⁻¹ * (1 - ∑ j ∈ Finset.range n, a (n + k₀ - j) * eRec j) := fun n ↦ by
    dsimp only [eRec]
    rw [markovCancelSeqAux]
    split_ifs with hlt
    · omega
    · congr 2
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [markovCancelSeqAux_eq_of_lt a k₀ (Finset.mem_range.mp hj)]
  have hconst : ∀ n : ℕ,
      observerOutput F H Kp 0 eRec (n + k₀ + 1) - eRec (n + k₀ + 1) = 1 := fun n ↦ by
    rw [observerOutput_eq_sum]
    simp only [mulVec_zero, Pi.zero_apply, zero_add, add_sub_cancel_left, Nat.add_sub_cancel]
    change (∑ k ∈ Finset.range (n + k₀ + 1), a k * eRec (n + k₀ - k)) = 1
    have hrefl := Finset.sum_range_reflect (fun j ↦ a (n + k₀ - j) * eRec j) (n + k₀ + 1)
    simp only [Nat.add_sub_cancel] at hrefl
    have hsub_idx : ∀ k ∈ Finset.range (n + k₀ + 1), n + k₀ - (n + k₀ - k) = k := fun k hk ↦
      Nat.sub_sub_self (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    have hrefl' :
        (∑ k ∈ Finset.range (n + k₀ + 1), a k * eRec (n + k₀ - k)) =
          ∑ j ∈ Finset.range (n + k₀ + 1), a (n + k₀ - j) * eRec j := by
      rw [← hrefl]; refine Finset.sum_congr rfl fun k hk ↦ by rw [hsub_idx k hk]
    rw [hrefl']
    have htrunc :
        (∑ j ∈ Finset.range (n + k₀ + 1), a (n + k₀ - j) * eRec j) =
          ∑ j ∈ Finset.range (n + 1), a (n + k₀ - j) * eRec j := by
      refine (Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hnot ↦ ?_).symm
      have hlt : n + k₀ - j < k₀ := by
        have h1 : n + 1 ≤ j := Nat.le_of_not_lt (Finset.mem_range.not.mp hnot)
        have h2 : j < n + k₀ + 1 := Finset.mem_range.mp hj
        omega
      rw [hk₀_min _ hlt, zero_mul]
    rw [htrunc, Finset.sum_range_succ, Nat.add_sub_cancel_left, heRec_eq n,
      mul_inv_cancel_left₀ hk₀_ne, add_sub_cancel]
  have hlim := (hwhite 0 eRec).comp (tendsto_add_atTop_nat (k₀ + 1))
  have hlim1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) :=
    hlim.congr fun n ↦ by simpa [Function.comp_def, add_assoc] using hconst n
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim1)

/-- Under Schur stability of $F$, the steady-state observer $(F, H, K_p)$ is non-white if and only
if at least one Markov parameter $(H F^k K_p)_{0,0}$ is nonzero. -/
theorem isNonWhiteObserver_iff_exists_markovParam_ne_zero {d : ℕ}
    {F : Matrix (Fin d) (Fin d) ℝ} {H : Matrix (Fin 1) (Fin d) ℝ}
    {Kp : Matrix (Fin d) (Fin 1) ℝ} (hF : F.IsSchurStable) :
    IsNonWhiteObserver F H Kp ↔ ∃ k : ℕ, (H * (F ^ k) * Kp) 0 0 ≠ 0 :=
  ⟨exists_markovParam_ne_zero_of_isNonWhiteObserver hF,
    isNonWhiteObserver_of_exists_markovParam_ne_zero⟩

/-! ### Section II-C & Section IV-A: Convex capacity optimization and Schur complements -/

/-- Block decision matrix $Q = \begin{pmatrix} p & \Gamma \\ \Gamma^\top & \widehat{\Sigma}
\end{pmatrix} \in \mathbb{R}^{(1+d) \times (1+d)}$. -/
def decisionMatrix {d : ℕ} (p : ℝ) (Γ : Matrix (Fin 1) (Fin d) ℝ)
    (Sigmahat : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ :=
  Matrix.fromBlocks (RMat p) Γ Γᵀ Sigmahat

/-- Definitional formula for `decisionMatrix`. -/
theorem decisionMatrix_def {d : ℕ} (p : ℝ) (Γ : Matrix (Fin 1) (Fin d) ℝ)
    (Sigmahat : Matrix (Fin d) (Fin d) ℝ) :
    decisionMatrix p Γ Sigmahat = Matrix.fromBlocks (RMat p) Γ Γᵀ Sigmahat := rfl

/-- Steady-state channel output innovation variance
$\Psi_Y = p + H \widehat{\Sigma} H^\top + \Gamma H^\top + H \Gamma^\top + \Psi$. -/
def psiY {d : ℕ} (H : Matrix (Fin 1) (Fin d) ℝ) (Ψ p : ℝ) (Γ : Matrix (Fin 1) (Fin d) ℝ)
    (Sigmahat : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  p + (H * Sigmahat * Hᵀ) 0 0 + (Γ * Hᵀ) 0 0 + (H * Γᵀ) 0 0 + Ψ

/-- Definitional formula for `psiY`. -/
@[simp, grind =]
theorem psiY_def {d : ℕ} (H : Matrix (Fin 1) (Fin d) ℝ) (Ψ p : ℝ)
    (Γ : Matrix (Fin 1) (Fin d) ℝ) (Sigmahat : Matrix (Fin d) (Fin d) ℝ) :
    psiY H Ψ p Γ Sigmahat = p + (H * Sigmahat * Hᵀ) 0 0 + (Γ * Hᵀ) 0 0 + (H * Γᵀ) 0 0 + Ψ := rfl

/-- Block quadratic representation $\Psi_Y(Q) = \begin{pmatrix} 1 & H \end{pmatrix} Q
\begin{pmatrix} 1 & H \end{pmatrix}^\top + \Psi$. -/
theorem psiY_eq_fromCols_mul {d : ℕ} (H : Matrix (Fin 1) (Fin d) ℝ) (Ψ p : ℝ)
    (Γ : Matrix (Fin 1) (Fin d) ℝ) (Sigmahat : Matrix (Fin d) (Fin d) ℝ) :
    psiY H Ψ p Γ Sigmahat =
      ((Matrix.fromCols (1 : Matrix (Fin 1) (Fin 1) ℝ) H) * decisionMatrix p Γ Sigmahat *
        (Matrix.fromCols (1 : Matrix (Fin 1) (Fin 1) ℝ) H)ᵀ) 0 0 + Ψ := by
  rw [decisionMatrix_def, fromCols_mul_fromBlocks, transpose_fromCols, fromCols_mul_fromRows]
  simp only [Matrix.one_mul, transpose_one, Matrix.mul_one, Matrix.add_mul,
    Matrix.add_apply, RMat_apply, psiY_def, Matrix.mul_assoc]
  ring

/-- When $Q = \begin{pmatrix} p & \Gamma \\ \Gamma^\top & \widehat{\Sigma} \end{pmatrix} \succeq 0$,
the output innovation variance satisfies $\Psi \le \Psi_Y$. -/
theorem psiY_ge_psi_of_posSemidef {d : ℕ} (H : Matrix (Fin 1) (Fin d) ℝ) (Ψ : ℝ) {p : ℝ}
    {Γ : Matrix (Fin 1) (Fin d) ℝ} {Sigmahat : Matrix (Fin d) (Fin d) ℝ}
    (hQ : (decisionMatrix p Γ Sigmahat).PosSemidef) :
    Ψ ≤ psiY H Ψ p Γ Sigmahat := by
  rw [psiY_eq_fromCols_mul]
  linarith [mul_posSemidef_transpose_apply_nonneg
    (Matrix.fromCols (1 : Matrix (Fin 1) (Fin 1) ℝ) H) hQ]

/-- When $Q \succeq 0$ and $\Psi > 0$, the output innovation variance $\Psi_Y$ is strictly
positive. -/
theorem psiY_pos {d : ℕ} (H : Matrix (Fin 1) (Fin d) ℝ) {Ψ p : ℝ}
    {Γ : Matrix (Fin 1) (Fin d) ℝ} {Sigmahat : Matrix (Fin d) (Fin d) ℝ}
    (hQ : (decisionMatrix p Γ Sigmahat).PosSemidef) (hΨ : 0 < Ψ) :
    0 < psiY H Ψ p Γ Sigmahat :=
  hΨ.trans_le (psiY_ge_psi_of_posSemidef H Ψ hQ)

/-- Decoder Kalman gain
$K_Y = (F \Gamma^\top + F \widehat{\Sigma} H^\top + K_p \Psi) \Psi_Y^{-1}$. -/
noncomputable def gainY {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (H : Matrix (Fin 1) (Fin d) ℝ)
    (Kp : Matrix (Fin d) (Fin 1) ℝ) (Ψ p : ℝ) (Γ : Matrix (Fin 1) (Fin d) ℝ)
    (Sigmahat : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin 1) ℝ :=
  (psiY H Ψ p Γ Sigmahat)⁻¹ • (F * Γᵀ + F * Sigmahat * Hᵀ + Ψ • Kp)

/-- Definitional formula for `gainY`. -/
theorem gainY_def {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (H : Matrix (Fin 1) (Fin d) ℝ)
    (Kp : Matrix (Fin d) (Fin 1) ℝ) (Ψ p : ℝ) (Γ : Matrix (Fin 1) (Fin d) ℝ)
    (Sigmahat : Matrix (Fin d) (Fin d) ℝ) :
    gainY F H Kp Ψ p Γ Sigmahat =
      (psiY H Ψ p Γ Sigmahat)⁻¹ • (F * Γᵀ + F * Sigmahat * Hᵀ + Ψ • Kp) := rfl

/-- Entrywise evaluation of `gainY`. -/
@[simp, grind =]
theorem gainY_apply {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (H : Matrix (Fin 1) (Fin d) ℝ)
    (Kp : Matrix (Fin d) (Fin 1) ℝ) (Ψ p : ℝ) (Γ : Matrix (Fin 1) (Fin d) ℝ)
    (Sigmahat : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (j : Fin 1) :
    gainY F H Kp Ψ p Γ Sigmahat i j =
      (psiY H Ψ p Γ Sigmahat)⁻¹ * (F * Γᵀ + F * Sigmahat * Hᵀ + Ψ • Kp) i j := rfl

/-- The Riccati linear matrix inequality (LMI) block matrix $\mathcal{L}(Q)$. -/
def riccatiLMI {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (H : Matrix (Fin 1) (Fin d) ℝ)
    (Kp : Matrix (Fin d) (Fin 1) ℝ) (Ψ p : ℝ) (Γ : Matrix (Fin 1) (Fin d) ℝ)
    (Sigmahat : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d ⊕ Fin 1) (Fin d ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks
    (F * Sigmahat * Fᵀ + Ψ • (Kp * Kpᵀ) - Sigmahat)
    (F * Γᵀ + F * Sigmahat * Hᵀ + Ψ • Kp)
    (Γ * Fᵀ + H * Sigmahat * Fᵀ + Ψ • Kpᵀ)
    (RMat (psiY H Ψ p Γ Sigmahat))

/-- Definitional formula for `riccatiLMI`. -/
theorem riccatiLMI_def {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (H : Matrix (Fin 1) (Fin d) ℝ)
    (Kp : Matrix (Fin d) (Fin 1) ℝ) (Ψ p : ℝ) (Γ : Matrix (Fin 1) (Fin d) ℝ)
    (Sigmahat : Matrix (Fin d) (Fin d) ℝ) :
    riccatiLMI F H Kp Ψ p Γ Sigmahat =
      Matrix.fromBlocks
        (F * Sigmahat * Fᵀ + Ψ • (Kp * Kpᵀ) - Sigmahat)
        (F * Γᵀ + F * Sigmahat * Hᵀ + Ψ • Kp)
        (Γ * Fᵀ + H * Sigmahat * Fᵀ + Ψ • Kpᵀ)
        (RMat (psiY H Ψ p Γ Sigmahat)) := rfl

/-- Auxiliary block coefficient matrix $A = \begin{pmatrix} 0 & F \\ 1 & H \end{pmatrix}$ for the
affine representation of $\mathcal{L}(Q)$. -/
def lmiMatrixA {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (H : Matrix (Fin 1) (Fin d) ℝ) :
    Matrix (Fin d ⊕ Fin 1) (Fin 1 ⊕ Fin d) ℝ :=
  Matrix.fromBlocks 0 F 1 H

/-- Definitional formula for `lmiMatrixA`. -/
theorem lmiMatrixA_def {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (H : Matrix (Fin 1) (Fin d) ℝ) :
    lmiMatrixA F H = Matrix.fromBlocks 0 F 1 H := rfl

/-- Auxiliary block projection matrix $B = \begin{pmatrix} 0 & I \\ 0 & 0 \end{pmatrix}$ for the
affine representation of $\mathcal{L}(Q)$. -/
def lmiMatrixB {d : ℕ} : Matrix (Fin d ⊕ Fin 1) (Fin 1 ⊕ Fin d) ℝ :=
  Matrix.fromBlocks 0 1 0 0

/-- Definitional formula for `lmiMatrixB`. -/
theorem lmiMatrixB_def {d : ℕ} : (lmiMatrixB : Matrix (Fin d ⊕ Fin 1) (Fin 1 ⊕ Fin d) ℝ) =
    Matrix.fromBlocks 0 1 0 0 := rfl

/-- Auxiliary block column matrix $C = \begin{pmatrix} K_p \\ 1 \end{pmatrix}$ for the affine
representation of $\mathcal{L}(Q)$. -/
def lmiMatrixC {d : ℕ} (Kp : Matrix (Fin d) (Fin 1) ℝ) : Matrix (Fin d ⊕ Fin 1) (Fin 1) ℝ :=
  Matrix.fromRows Kp 1

/-- Definitional formula for `lmiMatrixC`. -/
theorem lmiMatrixC_def {d : ℕ} (Kp : Matrix (Fin d) (Fin 1) ℝ) :
    lmiMatrixC Kp = Matrix.fromRows Kp 1 := rfl

/-- Affine congruence representation of the Riccati LMI:
$\mathcal{L}(Q) = A Q A^\top - B Q B^\top + \Psi C C^\top$. -/
theorem riccatiLMI_eq_lmiMatrices {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ)
    (H : Matrix (Fin 1) (Fin d) ℝ) (Kp : Matrix (Fin d) (Fin 1) ℝ) (Ψ p : ℝ)
    (Γ : Matrix (Fin 1) (Fin d) ℝ) (Sigmahat : Matrix (Fin d) (Fin d) ℝ) :
    riccatiLMI F H Kp Ψ p Γ Sigmahat =
      lmiMatrixA F H * decisionMatrix p Γ Sigmahat * (lmiMatrixA F H)ᵀ -
        lmiMatrixB * decisionMatrix p Γ Sigmahat * (lmiMatrixB (d := d))ᵀ +
        Ψ • (lmiMatrixC Kp * (lmiMatrixC Kp)ᵀ) := by
  have hCC : lmiMatrixC Kp * (lmiMatrixC Kp)ᵀ =
      Matrix.fromBlocks (Kp * Kpᵀ) Kp Kpᵀ (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [lmiMatrixC_def, transpose_fromRows, fromRows_mul_fromCols]; simp
  rw [riccatiLMI_def, lmiMatrixA_def, lmiMatrixB_def, decisionMatrix_def, hCC]
  simp only [fromBlocks_transpose, transpose_zero, transpose_one, fromBlocks_multiply,
    Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, zero_add, add_zero,
    Matrix.add_mul, fromBlocks_smul]
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp only [fromBlocks_apply₁₁, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]
    abel_nf
  · simp only [fromBlocks_apply₁₂, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.zero_apply, sub_zero]
  · simp only [fromBlocks_apply₂₁, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.zero_apply, sub_zero]
  · rw [Fin.eq_zero i, Fin.eq_zero j]
    simp only [fromBlocks_apply₂₂, RMat_apply, psiY_def, Matrix.add_apply, Matrix.sub_apply,
      Matrix.zero_apply, sub_zero, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one,
      Matrix.mul_assoc]
    ring

/-- Feasibility of a decision triple $(p, \Gamma, \widehat{\Sigma})$ for the relaxed single-matrix
capacity program with power budget $P$: $Q \succeq 0$, $p \le P$, and $\mathcal{L}(Q) \succeq 0$. -/
def IsFeasibleQ {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (H : Matrix (Fin 1) (Fin d) ℝ)
    (Kp : Matrix (Fin d) (Fin 1) ℝ) (Ψ P p : ℝ) (Γ : Matrix (Fin 1) (Fin d) ℝ)
    (Sigmahat : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (decisionMatrix p Γ Sigmahat).PosSemidef ∧ p ≤ P ∧ (riccatiLMI F H Kp Ψ p Γ Sigmahat).PosSemidef

/-- Definitional formula for `IsFeasibleQ`. -/
@[simp, grind =]
theorem isFeasibleQ_iff {d : ℕ} {F : Matrix (Fin d) (Fin d) ℝ} {H : Matrix (Fin 1) (Fin d) ℝ}
    {Kp : Matrix (Fin d) (Fin 1) ℝ} {Ψ P p : ℝ} {Γ : Matrix (Fin 1) (Fin d) ℝ}
    {Sigmahat : Matrix (Fin d) (Fin d) ℝ} :
    IsFeasibleQ F H Kp Ψ P p Γ Sigmahat ↔
      (decisionMatrix p Γ Sigmahat).PosSemidef ∧ p ≤ P ∧
        (riccatiLMI F H Kp Ψ p Γ Sigmahat).PosSemidef := Iff.rfl

/-- Feasibility of a pair $(\Gamma, \widehat{\Sigma})$ for the fixed-power feedback-capacity convex
program at power $P$: $\begin{pmatrix} P & \Gamma \\ \Gamma^\top & \widehat{\Sigma} \end{pmatrix}
\succeq 0$ and $\mathcal{L}(P, \Gamma, \widehat{\Sigma}) \succeq 0$. -/
def IsFeasiblePair {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (H : Matrix (Fin 1) (Fin d) ℝ)
    (Kp : Matrix (Fin d) (Fin 1) ℝ) (Ψ P : ℝ) (Γ : Matrix (Fin 1) (Fin d) ℝ)
    (Sigmahat : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (decisionMatrix P Γ Sigmahat).PosSemidef ∧ (riccatiLMI F H Kp Ψ P Γ Sigmahat).PosSemidef

/-- Definitional formula for `IsFeasiblePair`. -/
@[simp, grind =]
theorem isFeasiblePair_iff {d : ℕ} {F : Matrix (Fin d) (Fin d) ℝ} {H : Matrix (Fin 1) (Fin d) ℝ}
    {Kp : Matrix (Fin d) (Fin 1) ℝ} {Ψ P : ℝ} {Γ : Matrix (Fin 1) (Fin d) ℝ}
    {Sigmahat : Matrix (Fin d) (Fin d) ℝ} :
    IsFeasiblePair F H Kp Ψ P Γ Sigmahat ↔
      (decisionMatrix P Γ Sigmahat).PosSemidef ∧
        (riccatiLMI F H Kp Ψ P Γ Sigmahat).PosSemidef := Iff.rfl

/-- `IsFeasiblePair` is equivalent to `IsFeasibleQ` with $p = P$. -/
theorem isFeasiblePair_iff_isFeasibleQ {d : ℕ} {F : Matrix (Fin d) (Fin d) ℝ}
    {H : Matrix (Fin 1) (Fin d) ℝ} {Kp : Matrix (Fin d) (Fin 1) ℝ} {Ψ P : ℝ}
    {Γ : Matrix (Fin 1) (Fin d) ℝ} {Sigmahat : Matrix (Fin d) (Fin d) ℝ} :
    IsFeasiblePair F H Kp Ψ P Γ Sigmahat ↔ IsFeasibleQ F H Kp Ψ P P Γ Sigmahat := by
  simp [IsFeasiblePair, IsFeasibleQ]

/-- Feedback-capacity objective function $\frac{1}{2} \log(\Psi_Y / \Psi)$. -/
noncomputable def capacityObj {d : ℕ} (H : Matrix (Fin 1) (Fin d) ℝ) (Ψ p : ℝ)
    (Γ : Matrix (Fin 1) (Fin d) ℝ) (Sigmahat : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (psiY H Ψ p Γ Sigmahat / Ψ)

/-- Definitional formula for `capacityObj`. -/
@[simp, grind =]
theorem capacityObj_def {d : ℕ} (H : Matrix (Fin 1) (Fin d) ℝ) (Ψ p : ℝ)
    (Γ : Matrix (Fin 1) (Fin d) ℝ) (Sigmahat : Matrix (Fin d) (Fin d) ℝ) :
    capacityObj H Ψ p Γ Sigmahat = (1 / 2 : ℝ) * Real.log (psiY H Ψ p Γ Sigmahat / Ψ) := rfl

/-- Optimality of $(p, \Gamma, \widehat{\Sigma})$ for the single-matrix capacity optimization over
all feasible triples $(p', \Gamma', \widehat{\Sigma}')$ with $p' \le P$. -/
def IsOptimalQ {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (H : Matrix (Fin 1) (Fin d) ℝ)
    (Kp : Matrix (Fin d) (Fin 1) ℝ) (Ψ P p : ℝ) (Γ : Matrix (Fin 1) (Fin d) ℝ)
    (Sigmahat : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  IsFeasibleQ F H Kp Ψ P p Γ Sigmahat ∧
    ∀ (p' : ℝ) (Γ' : Matrix (Fin 1) (Fin d) ℝ) (Sigmahat' : Matrix (Fin d) (Fin d) ℝ),
      IsFeasibleQ F H Kp Ψ P p' Γ' Sigmahat' → psiY H Ψ p' Γ' Sigmahat' ≤ psiY H Ψ p Γ Sigmahat

/-- Definitional formula for `IsOptimalQ`. -/
theorem isOptimalQ_def {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (H : Matrix (Fin 1) (Fin d) ℝ)
    (Kp : Matrix (Fin d) (Fin 1) ℝ) (Ψ P p : ℝ) (Γ : Matrix (Fin 1) (Fin d) ℝ)
    (Sigmahat : Matrix (Fin d) (Fin d) ℝ) :
    IsOptimalQ F H Kp Ψ P p Γ Sigmahat =
      (IsFeasibleQ F H Kp Ψ P p Γ Sigmahat ∧
        ∀ (p' : ℝ) (Γ' : Matrix (Fin 1) (Fin d) ℝ) (Sigmahat' : Matrix (Fin d) (Fin d) ℝ),
          IsFeasibleQ F H Kp Ψ P p' Γ' Sigmahat' →
            psiY H Ψ p' Γ' Sigmahat' ≤ psiY H Ψ p Γ Sigmahat) := rfl

/-- Optimality of $(\Gamma, \widehat{\Sigma})$ for the fixed-power capacity optimization at power
$P$. -/
def IsOptimalPair {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (H : Matrix (Fin 1) (Fin d) ℝ)
    (Kp : Matrix (Fin d) (Fin 1) ℝ) (Ψ P : ℝ) (Γ : Matrix (Fin 1) (Fin d) ℝ)
    (Sigmahat : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  IsFeasiblePair F H Kp Ψ P Γ Sigmahat ∧
    ∀ (Γ' : Matrix (Fin 1) (Fin d) ℝ) (Sigmahat' : Matrix (Fin d) (Fin d) ℝ),
      IsFeasiblePair F H Kp Ψ P Γ' Sigmahat' → psiY H Ψ P Γ' Sigmahat' ≤ psiY H Ψ P Γ Sigmahat

/-- Definitional formula for `IsOptimalPair`. -/
theorem isOptimalPair_def {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (H : Matrix (Fin 1) (Fin d) ℝ)
    (Kp : Matrix (Fin d) (Fin 1) ℝ) (Ψ P : ℝ) (Γ : Matrix (Fin 1) (Fin d) ℝ)
    (Sigmahat : Matrix (Fin d) (Fin d) ℝ) :
    IsOptimalPair F H Kp Ψ P Γ Sigmahat =
      (IsFeasiblePair F H Kp Ψ P Γ Sigmahat ∧
        ∀ (Γ' : Matrix (Fin 1) (Fin d) ℝ) (Sigmahat' : Matrix (Fin d) (Fin d) ℝ),
          IsFeasiblePair F H Kp Ψ P Γ' Sigmahat' →
            psiY H Ψ P Γ' Sigmahat' ≤ psiY H Ψ P Γ Sigmahat) := rfl

/-- For any $\Psi \ge 0$ and $P \ge 0$, the zero pair $(\Gamma, \widehat{\Sigma}) = (0, 0)$ is
feasible for the feedback-capacity convex program. -/
theorem isFeasiblePair_zero {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ)
    (H : Matrix (Fin 1) (Fin d) ℝ) (Kp : Matrix (Fin d) (Fin 1) ℝ)
    {Ψ P : ℝ} (hΨ : 0 ≤ Ψ) (hP : 0 ≤ P) :
    IsFeasiblePair F H Kp Ψ P 0 0 := by
  have hQ : (decisionMatrix P (0 : Matrix (Fin 1) (Fin d) ℝ) 0).PosSemidef := by
    rw [decisionMatrix_def, transpose_zero, posSemidef_fromBlocks_zero_iff]
    exact ⟨posSemidef_RMat_iff.mpr hP, PosSemidef.zero⟩
  refine ⟨hQ, ?_⟩
  rw [riccatiLMI_eq_lmiMatrices]
  have hB :
      (lmiMatrixB (d := d)) * decisionMatrix P (0 : Matrix (Fin 1) (Fin d) ℝ) 0 *
        (lmiMatrixB (d := d))ᵀ = 0 := by
    simp [lmiMatrixB_def, decisionMatrix_def, fromBlocks_transpose, fromBlocks_multiply]
  have hC : (lmiMatrixC Kp * (lmiMatrixC Kp)ᵀ).PosSemidef := by
    simpa only [Matrix.mul_one] using
      posSemidef_mul_transpose_self (lmiMatrixC Kp) PosDef.one.posSemidef
  rw [hB, sub_zero]
  exact (posSemidef_mul_transpose_self (lmiMatrixA F H) hQ).add (hC.smul hΨ)

/-- Increasing $p \le p' \le P$ while holding $(\Gamma, \widehat{\Sigma})$ fixed preserves
feasibility in `IsFeasibleQ`. -/
theorem isFeasibleQ_of_le {d : ℕ} {F : Matrix (Fin d) (Fin d) ℝ}
    {H : Matrix (Fin 1) (Fin d) ℝ} {Kp : Matrix (Fin d) (Fin 1) ℝ}
    {Ψ P p p' : ℝ} {Γ : Matrix (Fin 1) (Fin d) ℝ} {Sigmahat : Matrix (Fin d) (Fin d) ℝ}
    (hfeas : IsFeasibleQ F H Kp Ψ P p Γ Sigmahat) (hpp' : p ≤ p') (hp'P : p' ≤ P) :
    IsFeasibleQ F H Kp Ψ P p' Γ Sigmahat := by
  obtain ⟨hQ, -, hLMI⟩ := hfeas
  have hdiff : 0 ≤ p' - p := sub_nonneg.mpr hpp'
  have hQ' : decisionMatrix p' Γ Sigmahat =
      decisionMatrix p Γ Sigmahat + Matrix.fromBlocks (RMat (p' - p)) 0 0 0 := by
    simp [decisionMatrix_def, fromBlocks_add]
  have hLMI' : riccatiLMI F H Kp Ψ p' Γ Sigmahat =
      riccatiLMI F H Kp Ψ p Γ Sigmahat + Matrix.fromBlocks 0 0 0 (RMat (p' - p)) := by
    rw [riccatiLMI_def, riccatiLMI_def, fromBlocks_add]
    simp only [add_zero, ← RMat_add, psiY_def]; congr 2; ring
  refine ⟨hQ' ▸ hQ.add (posSemidef_fromBlocks_zero_iff.mpr
      ⟨posSemidef_RMat_iff.mpr hdiff, PosSemidef.zero⟩),
    hp'P,
    hLMI' ▸ hLMI.add (posSemidef_fromBlocks_zero_iff.mpr
      ⟨PosSemidef.zero, posSemidef_RMat_iff.mpr hdiff⟩)⟩

/-- Any feasible triple $(p, \Gamma, \widehat{\Sigma})$ for `IsFeasibleQ` yields a feasible pair
$(\Gamma, \widehat{\Sigma})$ at full power $P$. -/
theorem isFeasiblePair_of_isFeasibleQ {d : ℕ} {F : Matrix (Fin d) (Fin d) ℝ}
    {H : Matrix (Fin 1) (Fin d) ℝ} {Kp : Matrix (Fin d) (Fin 1) ℝ}
    {Ψ P p : ℝ} {Γ : Matrix (Fin 1) (Fin d) ℝ} {Sigmahat : Matrix (Fin d) (Fin d) ℝ}
    (hfeas : IsFeasibleQ F H Kp Ψ P p Γ Sigmahat) :
    IsFeasiblePair F H Kp Ψ P Γ Sigmahat :=
  isFeasiblePair_iff_isFeasibleQ.mpr (isFeasibleQ_of_le hfeas hfeas.2.1 le_rfl)

/-- Every optimal triple $(p, \Gamma, \widehat{\Sigma})$ of `IsOptimalQ` saturates the power
constraint $p = P$. -/
theorem isOptimalQ_imp_p_eq {d : ℕ} {F : Matrix (Fin d) (Fin d) ℝ}
    {H : Matrix (Fin 1) (Fin d) ℝ} {Kp : Matrix (Fin d) (Fin 1) ℝ}
    {Ψ P p : ℝ} {Γ : Matrix (Fin 1) (Fin d) ℝ} {Sigmahat : Matrix (Fin d) (Fin d) ℝ}
    (hopt : IsOptimalQ F H Kp Ψ P p Γ Sigmahat) :
    p = P := by
  obtain ⟨hfeas, hmax⟩ := hopt
  have hle := hmax P Γ Sigmahat (isFeasibleQ_of_le hfeas hfeas.2.1 le_rfl)
  simp only [psiY_def] at hle; linarith [hfeas.2.1]

/-- Equivalence between fixed-power pair optimality `IsOptimalPair` and relaxed decision-matrix
optimality `IsOptimalQ` at $p = P$. -/
theorem isOptimalPair_iff_isOptimalQ {d : ℕ} {F : Matrix (Fin d) (Fin d) ℝ}
    {H : Matrix (Fin 1) (Fin d) ℝ} {Kp : Matrix (Fin d) (Fin 1) ℝ}
    {Ψ P : ℝ} {Γ : Matrix (Fin 1) (Fin d) ℝ} {Sigmahat : Matrix (Fin d) (Fin d) ℝ} :
    IsOptimalPair F H Kp Ψ P Γ Sigmahat ↔ IsOptimalQ F H Kp Ψ P P Γ Sigmahat := by
  refine ⟨fun ⟨hfeas, hmax⟩ ↦ ⟨isFeasiblePair_iff_isFeasibleQ.mp hfeas, ?_⟩,
    fun ⟨hfeas, hmax⟩ ↦ ⟨isFeasiblePair_iff_isFeasibleQ.mpr hfeas, fun Γ' Sigmahat' h' ↦
      hmax P Γ' Sigmahat' (isFeasiblePair_iff_isFeasibleQ.mp h')⟩⟩
  intro p' Γ' Sigmahat' hfeas'
  have hmono : psiY H Ψ p' Γ' Sigmahat' ≤ psiY H Ψ P Γ' Sigmahat' := by
    simp only [psiY_def]; linarith [hfeas'.2.1]
  exact hmono.trans (hmax Γ' Sigmahat' (isFeasiblePair_of_isFeasibleQ hfeas'))

/-- Schur complement of the Riccati LMI $\mathcal{L}(Q)$ with respect to its $(2,2)$ block $\Psi_Y$:
$\mathrm{Schur}(\mathcal{L}(Q)) =
F \widehat{\Sigma} F^\top + \Psi K_p K_p^\top - \widehat{\Sigma} - \Psi_Y K_Y K_Y^\top$. -/
noncomputable def schurLMI {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (H : Matrix (Fin 1) (Fin d) ℝ)
    (Kp : Matrix (Fin d) (Fin 1) ℝ) (Ψ p : ℝ) (Γ : Matrix (Fin 1) (Fin d) ℝ)
    (Sigmahat : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  F * Sigmahat * Fᵀ + Ψ • (Kp * Kpᵀ) - Sigmahat -
    psiY H Ψ p Γ Sigmahat • (gainY F H Kp Ψ p Γ Sigmahat * (gainY F H Kp Ψ p Γ Sigmahat)ᵀ)

/-- Definitional formula for `schurLMI`. -/
theorem schurLMI_def {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (H : Matrix (Fin 1) (Fin d) ℝ)
    (Kp : Matrix (Fin d) (Fin 1) ℝ) (Ψ p : ℝ) (Γ : Matrix (Fin 1) (Fin d) ℝ)
    (Sigmahat : Matrix (Fin d) (Fin d) ℝ) :
    schurLMI F H Kp Ψ p Γ Sigmahat =
      F * Sigmahat * Fᵀ + Ψ • (Kp * Kpᵀ) - Sigmahat -
        psiY H Ψ p Γ Sigmahat •
          (gainY F H Kp Ψ p Γ Sigmahat * (gainY F H Kp Ψ p Γ Sigmahat)ᵀ) := rfl

/-- Generalized Schur complement of the decision matrix $Q$ with respect to $\widehat{\Sigma}$:
$\mathrm{Schur}(Q) = p - \Gamma \widehat{\Sigma}^\dagger \Gamma^\top$. -/
noncomputable def schurQ {d : ℕ} (p : ℝ) (Γ : Matrix (Fin 1) (Fin d) ℝ)
    (Sigmahat : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  p - (Γ * Sigmahat.hermitianPseudoInverse * Γᵀ) 0 0

/-- Definitional formula for `schurQ`. -/
@[simp, grind =]
theorem schurQ_def {d : ℕ} (p : ℝ) (Γ : Matrix (Fin 1) (Fin d) ℝ)
    (Sigmahat : Matrix (Fin d) (Fin d) ℝ) :
    schurQ p Γ Sigmahat = p - (Γ * Sigmahat.hermitianPseudoInverse * Γᵀ) 0 0 := rfl

/-- Feedback-independent Gaussian input variance $M = P - \Gamma \widehat{\Sigma}^\dagger
\Gamma^\top = \mathrm{Schur}(Q)$ at $p = P$. -/
noncomputable def feedbackIndepVar {d : ℕ} (P : ℝ) (Γ : Matrix (Fin 1) (Fin d) ℝ)
    (Sigmahat : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  schurQ P Γ Sigmahat

/-- Definitional formula for `feedbackIndepVar`. -/
@[simp, grind =]
theorem feedbackIndepVar_def {d : ℕ} (P : ℝ) (Γ : Matrix (Fin 1) (Fin d) ℝ)
    (Sigmahat : Matrix (Fin d) (Fin d) ℝ) :
    feedbackIndepVar P Γ Sigmahat = schurQ P Γ Sigmahat := rfl

/-- Albert's generalized Schur complement characterization for the decision matrix
$Q = \begin{pmatrix} p & \Gamma \\ \Gamma^\top & \widehat{\Sigma} \end{pmatrix}$:
$Q \succeq 0$ if and only if $\widehat{\Sigma} \succeq 0$,
$\Gamma \widehat{\Sigma} \widehat{\Sigma}^\dagger = \Gamma$, and $\mathrm{Schur}(Q) \ge 0$. -/
theorem posSemidef_decisionMatrix_iff {d : ℕ} {p : ℝ} {Γ : Matrix (Fin 1) (Fin d) ℝ}
    {Sigmahat : Matrix (Fin d) (Fin d) ℝ} :
    (decisionMatrix p Γ Sigmahat).PosSemidef ↔
      Sigmahat.PosSemidef ∧ Γ * (1 - Sigmahat * Sigmahat.hermitianPseudoInverse) = 0 ∧
        0 ≤ schurQ p Γ Sigmahat := by
  rw [decisionMatrix_def, posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₂₂]
  have hschur :
      RMat p - Γ * Sigmahat.hermitianPseudoInverse * Γᵀ = RMat (schurQ p Γ Sigmahat) := by
    rw [eq_RMat (Γ * Sigmahat.hermitianPseudoInverse * Γᵀ), ← RMat_sub, schurQ_def]
  rw [hschur, posSemidef_RMat_iff]

/-- If $Q = \begin{pmatrix} p & \Gamma \\ \Gamma^\top & \widehat{\Sigma} \end{pmatrix} \succeq 0$,
then $\Gamma \widehat{\Sigma} \widehat{\Sigma}^\dagger = \Gamma$. -/
theorem mul_hermitianPseudoInverse_eq_of_posSemidef_decisionMatrix {d : ℕ} {p : ℝ}
    {Γ : Matrix (Fin 1) (Fin d) ℝ} {Sigmahat : Matrix (Fin d) (Fin d) ℝ}
    (hQ : (decisionMatrix p Γ Sigmahat).PosSemidef) :
    Γ * Sigmahat * Sigmahat.hermitianPseudoInverse = Γ := by
  have hker := (posSemidef_decisionMatrix_iff.mp hQ).2.1
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero, ← Matrix.mul_assoc] at hker
  exact hker.symm

/-- When $\widehat{\Sigma}$ is symmetric and $\Psi_Y > 0$, positive semidefiniteness of the Riccati
LMI $\mathcal{L}(Q)$ is equivalent to positive semidefiniteness of its Schur complement
$\mathrm{Schur}(\mathcal{L}(Q))$. -/
theorem posSemidef_riccatiLMI_iff_posSemidef_schurLMI {d : ℕ}
    {F : Matrix (Fin d) (Fin d) ℝ} {H : Matrix (Fin 1) (Fin d) ℝ}
    {Kp : Matrix (Fin d) (Fin 1) ℝ} {Ψ p : ℝ}
    {Γ : Matrix (Fin 1) (Fin d) ℝ} {Sigmahat : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : Sigmahat.IsSymm) (hΨY : 0 < psiY H Ψ p Γ Sigmahat) :
    (riccatiLMI F H Kp Ψ p Γ Sigmahat).PosSemidef ↔
      (schurLMI F H Kp Ψ p Γ Sigmahat).PosSemidef := by
  set B : Matrix (Fin d) (Fin 1) ℝ := F * Γᵀ + F * Sigmahat * Hᵀ + Ψ • Kp
  set ΨY : ℝ := psiY H Ψ p Γ Sigmahat
  have hBtr : Γ * Fᵀ + H * Sigmahat * Fᵀ + Ψ • Kpᵀ = Bᵀ := by
    dsimp only [B]
    rw [transpose_add, transpose_add, transpose_mul, transpose_transpose, transpose_mul,
      transpose_mul, transpose_transpose, hSigma.eq, transpose_smul, Matrix.mul_assoc]
  rw [riccatiLMI_def, hBtr, posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₂₂]
  have hD_pos : (RMat ΨY).PosDef := posDef_RMat_iff.mpr hΨY
  have hker : B * (1 - RMat ΨY * (RMat ΨY).hermitianPseudoInverse) = 0 := by
    rw [one_sub_mul_hermitianPseudoInverse_of_posDef hD_pos, Matrix.mul_zero]
  have hschur_eq :
      F * Sigmahat * Fᵀ + Ψ • (Kp * Kpᵀ) - Sigmahat -
          B * (RMat ΨY).hermitianPseudoInverse * Bᵀ =
        schurLMI F H Kp Ψ p Γ Sigmahat := by
    rw [hermitianPseudoInverse_RMat_of_pos hΨY, mul_RMat, Matrix.smul_mul, schurLMI_def, gainY_def]
    congr 1
    change ΨY⁻¹ • (B * Bᵀ) = ΨY • ((ΨY⁻¹ • B) * (ΨY⁻¹ • B)ᵀ)
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      show ΨY * ΨY⁻¹ * ΨY⁻¹ = ΨY⁻¹ by field_simp [hΨY.ne']]
  rw [hschur_eq]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hD_pos.posSemidef, hker, h⟩⟩

/-- Stationary capacity-achieving channel input law
$x_i = \Gamma \widehat{\Sigma}^\dagger (\hat{s}_i - \hat{\hat{s}}_i) + m_i$. -/
noncomputable def stationaryInputLaw {d : ℕ} (Γ : Matrix (Fin 1) (Fin d) ℝ)
    (Sigmahat : Matrix (Fin d) (Fin d) ℝ) (shat shathat : Fin d → ℝ) (m : ℝ) : ℝ :=
  ((Γ * Sigmahat.hermitianPseudoInverse) *ᵥ (shat - shathat)) 0 + m

/-- Definitional formula for `stationaryInputLaw`. -/
@[simp, grind =]
theorem stationaryInputLaw_def {d : ℕ} (Γ : Matrix (Fin 1) (Fin d) ℝ)
    (Sigmahat : Matrix (Fin d) (Fin d) ℝ) (shat shathat : Fin d → ℝ) (m : ℝ) :
    stationaryInputLaw Γ Sigmahat shat shathat m =
      ((Γ * Sigmahat.hermitianPseudoInverse) *ᵥ (shat - shathat)) 0 + m := rfl

/-- Decoder MMSE state-estimate recursion step
$\hat{\hat{s}}_{i+1} = F \hat{\hat{s}}_i + K_Y (y_i - H \hat{\hat{s}}_i)$. -/
def decoderEstimateStep {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (H : Matrix (Fin 1) (Fin d) ℝ)
    (KY : Matrix (Fin d) (Fin 1) ℝ) (shathat : Fin d → ℝ) (y : ℝ) : Fin d → ℝ :=
  F *ᵥ shathat + (y - (H *ᵥ shathat) 0) • fun j ↦ KY j 0

/-- Definitional formula for `decoderEstimateStep`. -/
theorem decoderEstimateStep_def {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ)
    (H : Matrix (Fin 1) (Fin d) ℝ) (KY : Matrix (Fin d) (Fin 1) ℝ)
    (shathat : Fin d → ℝ) (y : ℝ) :
    decoderEstimateStep F H KY shathat y =
      F *ᵥ shathat + (y - (H *ᵥ shathat) 0) • fun j ↦ KY j 0 := rfl

/-- Entrywise evaluation of `decoderEstimateStep`. -/
@[simp, grind =]
theorem decoderEstimateStep_apply {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ)
    (H : Matrix (Fin 1) (Fin d) ℝ) (KY : Matrix (Fin d) (Fin 1) ℝ)
    (shathat : Fin d → ℝ) (y : ℝ) (j : Fin d) :
    decoderEstimateStep F H KY shathat y j =
      (F *ᵥ shathat) j + (y - (H *ᵥ shathat) 0) * KY j 0 := rfl

/-- Noise-driven estimation-error difference dynamics when the feedback-independent Gaussian input
component vanishes ($m_i = 0$):
$\hat{s}_{i+1} - \hat{\hat{s}}_{i+1} = [F - K_Y (H + \Gamma \widehat{\Sigma}^\dagger)]
(\hat{s}_i - \hat{\hat{s}}_i) + (K_p - K_Y) e_i$. -/
theorem observerState_sub_decoderEstimateStep_of_m_zero {d : ℕ}
    (F : Matrix (Fin d) (Fin d) ℝ) (H : Matrix (Fin 1) (Fin d) ℝ)
    (Kp KY : Matrix (Fin d) (Fin 1) ℝ) (Γ : Matrix (Fin 1) (Fin d) ℝ)
    (Sigmahat : Matrix (Fin d) (Fin d) ℝ) (s₁ : Fin d → ℝ) (e : ℕ → ℝ) (shathat : Fin d → ℝ)
    (i : ℕ) :
    let shat := observerState F Kp s₁ e i
    let x := stationaryInputLaw Γ Sigmahat shat shathat 0
    let z := observerOutput F H Kp s₁ e i
    let y := channelOutput x z
    observerState F Kp s₁ e (i + 1) - decoderEstimateStep F H KY shathat y =
      (F - KY * (H + Γ * Sigmahat.hermitianPseudoInverse)) *ᵥ (shat - shathat) +
        e i • fun j ↦ (Kp - KY) j 0 := by
  intro shat x z y
  have hKY_mulVec : ∀ (M : Matrix (Fin 1) (Fin d) ℝ) (v : Fin d → ℝ),
      (KY * M) *ᵥ v = (M *ᵥ v) 0 • fun j ↦ KY j 0 := fun M v ↦ by
    ext j
    simp only [mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hy : y - (H *ᵥ shathat) 0 =
      ((H + Γ * Sigmahat.hermitianPseudoInverse) *ᵥ (shat - shathat)) 0 + e i := by
    dsimp only [y, x, z, shat]
    rw [channelOutput_def, stationaryInputLaw_def, observerOutput_def, add_mulVec, mulVec_sub,
      mulVec_sub, Pi.add_apply, Pi.sub_apply, Pi.sub_apply]
    ring
  ext j
  simp only [shat, observerState_succ, decoderEstimateStep_def, hy, sub_mulVec, mulVec_sub,
    Matrix.mul_add, add_mulVec, hKY_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    Matrix.sub_apply, smul_eq_mul]
  ring

/-! ### Section II-D: Rational spectra as SSM and Example 1 (ARMA(1,1)) -/

/-- Complex spectral-factor transfer function $\Phi(z) = 1 + H (z I - F)^{-1} G$. -/
noncomputable def spectralFactorTransfer {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ)
    (G : Matrix (Fin d) (Fin 1) ℝ) (H : Matrix (Fin 1) (Fin d) ℝ) (z : ℂ) : ℂ :=
  1 + ((H.map Complex.ofRealHom) *
    (z • (1 : Matrix (Fin d) (Fin d) ℂ) - F.map Complex.ofRealHom)⁻¹ *
    (G.map Complex.ofRealHom)) 0 0

/-- Definitional formula for `spectralFactorTransfer`. -/
theorem spectralFactorTransfer_def {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ)
    (G : Matrix (Fin d) (Fin 1) ℝ) (H : Matrix (Fin 1) (Fin d) ℝ) (z : ℂ) :
    spectralFactorTransfer F G H z =
      1 + ((H.map Complex.ofRealHom) *
        (z • (1 : Matrix (Fin d) (Fin d) ℂ) - F.map Complex.ofRealHom)⁻¹ *
        (G.map Complex.ofRealHom)) 0 0 := rfl

/-- At $\Sigma = 0$, the Kalman innovation variance equals $R$. -/
@[grind =]
theorem kalmanPsi_zero {d : ℕ} (H : Matrix (Fin 1) (Fin d) ℝ) (R : ℝ) :
    kalmanPsi H R 0 = R := by simp [kalmanPsi_def]

/-- For the rational spectral-factor realization ($q = 1$, $L = \Psi$, $R = \Psi \neq 0$), the
predictor Kalman gain at $\Sigma = 0$ is $K_p = G$. -/
@[simp]
theorem kalmanGainP_zero_of_psd_realization {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ)
    (G : Matrix (Fin d) (Fin 1) ℝ) (H : Matrix (Fin 1) (Fin d) ℝ) {Ψ : ℝ} (hΨ : Ψ ≠ 0) :
    kalmanGainP F G H (RMat Ψ) Ψ 0 = G := by
  rw [kalmanGainP_def, kalmanPsi_zero, Matrix.mul_zero, Matrix.zero_mul, zero_add, mul_RMat,
    smul_smul, inv_mul_cancel₀ hΨ, one_smul]

/-- For the rational spectral-factor realization ($q = 1$, $U = L = R = \Psi \neq 0$), $\Sigma = 0$
is a fixed point of `filteringRiccatiStep`. -/
@[simp]
theorem filteringRiccatiStep_zero_of_psd_realization {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ)
    (G : Matrix (Fin d) (Fin 1) ℝ) (H : Matrix (Fin 1) (Fin d) ℝ) {Ψ : ℝ} (hΨ : Ψ ≠ 0) :
    filteringRiccatiStep F G H (RMat Ψ) (RMat Ψ) Ψ 0 = 0 := by
  rw [filteringRiccatiStep_def, kalmanPsi_zero, kalmanGainP_zero_of_psd_realization F G H hΨ,
    Matrix.mul_zero, Matrix.zero_mul, zero_add, mul_RMat, Matrix.smul_mul, sub_self]

/-- For the rational spectral-factor realization ($q = 1$, $U = L = R = \Psi \neq 0$), $\Sigma = 0$
satisfies `IsFilteringDARE`. -/
theorem isFilteringDARE_zero_of_psd_realization {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ)
    (G : Matrix (Fin d) (Fin 1) ℝ) (H : Matrix (Fin 1) (Fin d) ℝ) {Ψ : ℝ} (hΨ : Ψ ≠ 0) :
    IsFilteringDARE F G H (RMat Ψ) (RMat Ψ) Ψ 0 :=
  ⟨PosSemidef.zero, filteringRiccatiStep_zero_of_psd_realization F G H hΨ⟩

/-- For $\Psi \ge 0$, the joint disturbance covariance of the rational spectral-factor realization
($U = L = R = \Psi$) is positive semidefinite. -/
theorem posSemidef_noiseCovMatrix_of_psd_realization {Ψ : ℝ} (hΨ : 0 ≤ Ψ) :
    (noiseCovMatrix (RMat Ψ) (RMat Ψ) Ψ).PosSemidef := by
  let C : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ :=
    Matrix.fromRows (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hfac : noiseCovMatrix (RMat Ψ) (RMat Ψ) Ψ = Ψ • (C * Cᵀ) := by
    dsimp only [C]
    rw [noiseCovMatrix_def, transpose_fromRows, fromRows_mul_fromCols]
    simp [fromBlocks_smul, ← RMat_smul, ← RMat_one]
  have h1 : (C * Cᵀ).PosSemidef := by
    simpa only [Matrix.mul_one] using posSemidef_mul_transpose_self C PosDef.one.posSemidef
  rw [hfac]; exact h1.smul hΨ

/-- State transition matrix $F = (-\beta)$ for the $\mathrm{ARMA}(1,1)$ noise model. -/
def arma11F (β : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -β

/-- Definitional formula for `arma11F`. -/
theorem arma11F_def (β : ℝ) : arma11F β = Matrix.of fun _ _ ↦ -β := rfl

/-- Entrywise evaluation of `arma11F`. -/
@[simp, grind =]
theorem arma11F_apply (β : ℝ) (i j : Fin 1) : arma11F β i j = -β := rfl

/-- Input noise matrix $G = (1)$ for the $\mathrm{ARMA}(1,1)$ noise model. -/
def arma11G : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1

/-- Definitional formula for `arma11G`. -/
theorem arma11G_def : arma11G = Matrix.of fun _ _ ↦ 1 := rfl

/-- Entrywise evaluation of `arma11G`. -/
@[simp, grind =]
theorem arma11G_apply (i j : Fin 1) : arma11G i j = 1 := rfl

/-- Output matrix $H = (\alpha - \beta)$ for the $\mathrm{ARMA}(1,1)$ noise model. -/
def arma11H (α β : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ α - β

/-- Definitional formula for `arma11H`. -/
theorem arma11H_def (α β : ℝ) : arma11H α β = Matrix.of fun _ _ ↦ α - β := rfl

/-- Entrywise evaluation of `arma11H`. -/
@[simp, grind =]
theorem arma11H_apply (α β : ℝ) (i j : Fin 1) : arma11H α β i j = α - β := rfl

/-- For $|\beta| < 1$, the $\mathrm{ARMA}(1,1)$ state matrix `arma11F β` is Schur stable. -/
theorem isSchurStable_arma11F {β : ℝ} (hβ : |β| < 1) : (arma11F β).IsSchurStable := by
  have heq : arma11F β = (-β) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp
  rw [heq]; exact isSchurStable_smul_one (by simpa only [abs_neg] using hβ)

/-- For $\alpha \neq \beta$, the $\mathrm{ARMA}(1,1)$ realization
`(arma11F β, arma11H α β, arma11G)` satisfies `IsNonWhiteObserver`. -/
theorem isNonWhiteObserver_arma11 {α β : ℝ} (hαβ : α ≠ β) :
    IsNonWhiteObserver (arma11F β) (arma11H α β) arma11G := by
  refine isNonWhiteObserver_of_exists_markovParam_ne_zero ⟨0, ?_⟩
  simp [Matrix.mul_apply, sub_ne_zero.mpr hαβ]

/-- For $z + \beta \neq 0$ and $z \neq 0$, the spectral-factor transfer function of the
$\mathrm{ARMA}(1,1)$ realization equals $\frac{1 + \alpha z^{-1}}{1 + \beta z^{-1}}$. -/
theorem spectralFactorTransfer_arma11 (α β : ℝ) {z : ℂ}
    (hzβ : z + (β : ℂ) ≠ 0) (hz : z ≠ 0) :
    spectralFactorTransfer (arma11F β) arma11G (arma11H α β) z =
      (1 + (α : ℂ) * z⁻¹) / (1 + (β : ℂ) * z⁻¹) := by
  let M : Matrix (Fin 1) (Fin 1) ℂ :=
    z • (1 : Matrix (Fin 1) (Fin 1) ℂ) - (arma11F β).map Complex.ofRealHom
  have hM00 : M 0 0 = z + (β : ℂ) := by simp [M, sub_neg_eq_add]
  have hMinv : M⁻¹ 0 0 = (z + (β : ℂ))⁻¹ := by simp [hM00]
  rw [spectralFactorTransfer_def]
  change 1 + ((arma11H α β).map Complex.ofRealHom * M⁻¹ * arma11G.map Complex.ofRealHom) 0 0 = _
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    arma11H_apply, arma11G_apply, Complex.ofReal_sub, Complex.ofReal_one, mul_one, hMinv]
  have hden : 1 + (β : ℂ) * z⁻¹ ≠ 0 := by
    intro h0; apply hzβ
    have h1 := congrArg (· * z) h0
    simp only [add_mul, one_mul, zero_mul, inv_mul_cancel_right₀ hz] at h1
    exact h1
  field_simp [hzβ, hz, hden]; ring

end Papers.arxiv_2609_12069
