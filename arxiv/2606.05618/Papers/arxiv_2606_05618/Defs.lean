module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Zolman, Sajeda Mokbel, Samuel E.
   Otto, Steven L. Brunton, "Uncovering Extreme Event Mechanisms for Prediction and Control with
   Sensitivity-Balanced Projections", arXiv:2606.05618 (v1), https://arxiv.org/abs/2606.05618v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.ModelReduction.WeightedProj

/-!
# Linear POD, BPOD, and Sensitivity-Balanced Projections (CoBRAS)

This module formalizes the core matrix constructions, biorthogonal oblique projectors, compact SVD
covariance balancing theorems, Proper Orthogonal Decomposition (POD) specializations, and sampled
quantity-of-interest (QoI) trajectory maps from `arXiv:2606.05618v1` (Sections 1.1–1.3, Section 2,
and Supplementary Section S-6).

## Main declarations

- `Papers.arxiv_2606_05618.normalizedSnapshots`, `stateCovariance`, `gradientCovariance`,
  `balancedInnerProduct`: normalized snapshot matrices, empirical state/gradient covariances, and
  the balanced inner-product matrix `Yᵀ * X` (plus surrogate perturbation bound
  `balancedInnerProduct_sub_left`).
- `Papers.arxiv_2606_05618.invSqrtDiag`, `cobrasPhi`, `cobrasPsi`, `cobrasProject`,
  `cobrasReconstruct`, `podModes`: CoBRAS and POD mode matrices, reduced projection and
  reconstruction maps, biorthogonality `cobras_isBiorthogonalPair`, and oblique projector
  idempotence `cobras_obliqueProj_mul_self`.
- `Papers.arxiv_2606_05618.truncLeft`, `truncRight`, `truncValues`,
  `cobras_balances_covariances`, `cobras_balances_covariances_canonicalThinSVD`,
  `truncLeft_eq_truncRight_of_isCompactSVD_gram`, `podModes_transpose_mul_self_of_compactSVD`,
  `podModes_balances_covariance_of_compactSVD`: truncated compact SVD extraction, simultaneous
  diagonalization of empirical state and gradient covariances, and orthonormal POD specialization.
- `Papers.arxiv_2606_05618.qoiTrajectory`, `surrogateQoiRollout`: continuous-flow sampled QoI
  horizon map and discrete-step surrogate rollout QoI map.

## Source correspondence

- `arXiv:2606.05618v1`, Section 1.1 (`main.tex:254-264`): `normalizedSnapshots`, `stateCovariance`,
  `podModes`, `podModes_eq_cobrasPsi`, `podModes_isOrthonormalCols`,
  `truncLeft_eq_truncRight_of_isCompactSVD_gram`, `podModes_transpose_mul_self_of_compactSVD`,
  `podModes_balances_covariance_of_compactSVD`.
- `arXiv:2606.05618v1`, Sections 1.2–1.3 (`main.tex:289-328`, Eqs. (1)–(2), (4)):
  `gradientCovariance`, `balancedInnerProduct`, `cobrasPhi`, `cobrasPsi`, `cobrasProject`,
  `cobrasReconstruct`, `cobras_isBiorthogonalPair`, `cobras_obliqueProj_mul_self`,
  `cobras_balances_covariances`, `cobras_balances_covariances_canonicalThinSVD`.
- `arXiv:2606.05618v1`, Section 2 (`main.tex:336-343`) and Section S-6 (`app.tex:637-646`):
  `qoiTrajectory`, `surrogateQoiRollout`, `balancedInnerProduct_sub_left`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2606_05618

/-! ### 1. Snapshot, Gradient, and Empirical Covariance Matrices -/

section Covariances

/-- Normalized snapshot matrix `((Real.sqrt n_x)⁻¹ : ℝ) • X_raw` formed by scaling `n_x` state
snapshots in `ℝ^m` by `1 / √n_x`. -/
noncomputable def normalizedSnapshots {m n_x : ℕ} (X_raw : Matrix (Fin m) (Fin n_x) ℝ) :
    Matrix (Fin m) (Fin n_x) ℝ :=
  ((Real.sqrt n_x)⁻¹ : ℝ) • X_raw

/-- Definitional expansion of `normalizedSnapshots`. -/
theorem normalizedSnapshots_def {m n_x : ℕ} (X_raw : Matrix (Fin m) (Fin n_x) ℝ) :
    normalizedSnapshots X_raw = ((Real.sqrt n_x)⁻¹ : ℝ) • X_raw := rfl

@[simp, grind =]
theorem normalizedSnapshots_apply {m n_x : ℕ} (X_raw : Matrix (Fin m) (Fin n_x) ℝ)
    (i : Fin m) (j : Fin n_x) :
    normalizedSnapshots X_raw i j = (Real.sqrt n_x)⁻¹ * X_raw i j := rfl

/-- Empirical state covariance matrix `X * Xᵀ` of a normalized snapshot matrix `X`. -/
def stateCovariance {m n_x : ℕ} (X : Matrix (Fin m) (Fin n_x) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  X * Xᵀ

/-- Definitional expansion of `stateCovariance`. -/
theorem stateCovariance_def {m n_x : ℕ} (X : Matrix (Fin m) (Fin n_x) ℝ) :
    stateCovariance X = X * Xᵀ := rfl

@[simp, grind =]
theorem stateCovariance_apply {m n_x : ℕ} (X : Matrix (Fin m) (Fin n_x) ℝ) (i j : Fin m) :
    stateCovariance X i j = ∑ k : Fin n_x, X i k * X j k := by
  rw [stateCovariance_def, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.transpose_apply]

/-- Symmetry of the empirical state covariance matrix `stateCovariance X`. -/
theorem stateCovariance_isSymm {m n_x : ℕ} (X : Matrix (Fin m) (Fin n_x) ℝ) :
    (stateCovariance X).IsSymm := by
  rw [Matrix.IsSymm, stateCovariance_def, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Positive semidefiniteness of the empirical state covariance matrix `stateCovariance X`. -/
theorem stateCovariance_posSemidef {m n_x : ℕ} (X : Matrix (Fin m) (Fin n_x) ℝ) :
    (stateCovariance X).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (stateCovariance_isSymm X), fun v ↦ ?_⟩
  have hquad : star v ⬝ᵥ (stateCovariance X) *ᵥ v = (Xᵀ *ᵥ v) ⬝ᵥ (Xᵀ *ᵥ v) := by
    rw [stateCovariance_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, star_trivial,
      Matrix.mulVec_transpose]
  rw [hquad]
  exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg ((Xᵀ *ᵥ v) k)

/-- The state covariance of `normalizedSnapshots X_raw` equals `(n_x : ℝ)⁻¹ • (X_raw * X_rawᵀ)`. -/
theorem stateCovariance_normalizedSnapshots {m n_x : ℕ} (X_raw : Matrix (Fin m) (Fin n_x) ℝ) :
    stateCovariance (normalizedSnapshots X_raw) = (n_x : ℝ)⁻¹ • (X_raw * X_rawᵀ) := by
  rw [stateCovariance_def, normalizedSnapshots_def, Matrix.transpose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  congr 1
  rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n_x)]

/-- Empirical gradient covariance matrix `Y * Yᵀ` of a normalized gradient matrix `Y`. -/
def gradientCovariance {m n_g : ℕ} (Y : Matrix (Fin m) (Fin n_g) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Y * Yᵀ

/-- Definitional expansion of `gradientCovariance`. -/
theorem gradientCovariance_def {m n_g : ℕ} (Y : Matrix (Fin m) (Fin n_g) ℝ) :
    gradientCovariance Y = Y * Yᵀ := rfl

@[simp, grind =]
theorem gradientCovariance_apply {m n_g : ℕ} (Y : Matrix (Fin m) (Fin n_g) ℝ) (i j : Fin m) :
    gradientCovariance Y i j = ∑ k : Fin n_g, Y i k * Y j k :=
  stateCovariance_apply Y i j

/-- Symmetry of the empirical gradient covariance matrix `gradientCovariance Y`. -/
theorem gradientCovariance_isSymm {m n_g : ℕ} (Y : Matrix (Fin m) (Fin n_g) ℝ) :
    (gradientCovariance Y).IsSymm :=
  stateCovariance_isSymm Y

/-- Positive semidefiniteness of `gradientCovariance Y`. -/
theorem gradientCovariance_posSemidef {m n_g : ℕ} (Y : Matrix (Fin m) (Fin n_g) ℝ) :
    (gradientCovariance Y).PosSemidef :=
  stateCovariance_posSemidef Y

/-- Balanced inner-product matrix `Yᵀ * X` between gradient snapshots `Y` and state
snapshots `X`. -/
def balancedInnerProduct {m n_g n_x : ℕ}
    (Y : Matrix (Fin m) (Fin n_g) ℝ) (X : Matrix (Fin m) (Fin n_x) ℝ) :
    Matrix (Fin n_g) (Fin n_x) ℝ :=
  Yᵀ * X

/-- Definitional expansion of `balancedInnerProduct`. -/
theorem balancedInnerProduct_def {m n_g n_x : ℕ}
    (Y : Matrix (Fin m) (Fin n_g) ℝ) (X : Matrix (Fin m) (Fin n_x) ℝ) :
    balancedInnerProduct Y X = Yᵀ * X := rfl

@[simp, grind =]
theorem balancedInnerProduct_apply {m n_g n_x : ℕ}
    (Y : Matrix (Fin m) (Fin n_g) ℝ) (X : Matrix (Fin m) (Fin n_x) ℝ)
    (i : Fin n_g) (j : Fin n_x) :
    balancedInnerProduct Y X i j = ∑ k : Fin m, Y k i * X k j := by
  rw [balancedInnerProduct_def, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.transpose_apply]

/-- Transposing the balanced inner-product matrix swaps gradient and state snapshot arguments. -/
theorem balancedInnerProduct_transpose {m n_g n_x : ℕ}
    (Y : Matrix (Fin m) (Fin n_g) ℝ) (X : Matrix (Fin m) (Fin n_x) ℝ) :
    (balancedInnerProduct Y X)ᵀ = balancedInnerProduct X Y := by
  rw [balancedInnerProduct_def, balancedInnerProduct_def, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- Bilinear perturbation identity for replacing true gradients `Y` by surrogate gradients `Ỹ` in
`balancedInnerProduct`. -/
theorem balancedInnerProduct_sub_left {m n_g n_x : ℕ}
    (Y_tilde Y : Matrix (Fin m) (Fin n_g) ℝ) (X : Matrix (Fin m) (Fin n_x) ℝ) :
    balancedInnerProduct Y_tilde X - balancedInnerProduct Y X = (Y_tilde - Y)ᵀ * X := by
  rw [balancedInnerProduct_def, balancedInnerProduct_def, ← Matrix.sub_mul, Matrix.transpose_sub]

/-- Spectral perturbation bound for surrogate CoBRAS singular values: if `D_tilde` and `D` are
ordered thin SVDs of `Ỹᵀ * X` and `Yᵀ * X`, each singular value differs by at most the Euclidean
operator norm `‖((Ỹ - Y)ᵀ * X).toEuclideanLin‖`. -/
theorem singularValues_sub_le_of_surrogate {m n_g n_x : ℕ}
    (Y_tilde Y : Matrix (Fin m) (Fin n_g) ℝ) (X : Matrix (Fin m) (Fin n_x) ℝ)
    {D_tilde D : Matrix.CompactSVD n_g n_x (min n_g n_x)}
    (hDt : D_tilde.IsOrderedThinSVD (balancedInnerProduct Y_tilde X))
    (hD : D.IsOrderedThinSVD (balancedInnerProduct Y X)) (i : Fin (min n_g n_x)) :
    |D_tilde.s i - D.s i| ≤
      ‖((Y_tilde - Y)ᵀ * X).toEuclideanLin.toContinuousLinearMap‖ := by
  simpa only [balancedInnerProduct_sub_left] using hDt.abs_sub_le_l2_opNorm hD i

end Covariances

/-! ### 2. CoBRAS and POD Mode Matrices, Biorthogonality, and Projectors -/

section ModesAndProjectors

/-- Diagonal matrix with entries `(Real.sqrt (σ k))⁻¹` for scaling CoBRAS and POD modes. -/
noncomputable def invSqrtDiag {r : ℕ} (σ : Fin r → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.diagonal (fun k ↦ (Real.sqrt (σ k))⁻¹)

/-- Definitional expansion of `invSqrtDiag`. -/
theorem invSqrtDiag_def {r : ℕ} (σ : Fin r → ℝ) :
    invSqrtDiag σ = Matrix.diagonal (fun k ↦ (Real.sqrt (σ k))⁻¹) := rfl

@[simp, grind =]
theorem invSqrtDiag_apply {r : ℕ} (σ : Fin r → ℝ) (i j : Fin r) :
    invSqrtDiag σ i j = if i = j then (Real.sqrt (σ i))⁻¹ else 0 := rfl

/-- `invSqrtDiag σ` is symmetric. -/
theorem invSqrtDiag_transpose {r : ℕ} (σ : Fin r → ℝ) : (invSqrtDiag σ)ᵀ = invSqrtDiag σ :=
  Matrix.diagonal_transpose _

/-- Squaring `invSqrtDiag σ` yields `Matrix.diagonal (fun k ↦ (σ k)⁻¹)` when `∀ k, 0 ≤ σ k`. -/
theorem invSqrtDiag_mul_invSqrtDiag {r : ℕ} (σ : Fin r → ℝ) (hσ : ∀ k, 0 ≤ σ k) :
    invSqrtDiag σ * invSqrtDiag σ = Matrix.diagonal (fun k ↦ (σ k)⁻¹) := by
  rw [invSqrtDiag_def, Matrix.diagonal_mul_diagonal]
  congr 1
  funext k
  rw [← mul_inv, Real.mul_self_sqrt (hσ k)]

/-- Normalization identity `invSqrtDiag σ * Matrix.diagonal σ * invSqrtDiag σ = 1` for strictly
positive singular values `∀ k, 0 < σ k`. -/
theorem invSqrtDiag_mul_diagonal_mul_invSqrtDiag {r : ℕ} (σ : Fin r → ℝ) (hσ : ∀ k, 0 < σ k) :
    invSqrtDiag σ * Matrix.diagonal σ * invSqrtDiag σ = 1 := by
  rw [invSqrtDiag_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  funext k
  have hs : Real.sqrt (σ k) ≠ 0 := (Real.sqrt_pos.mpr (hσ k)).ne'
  calc (Real.sqrt (σ k))⁻¹ * σ k * (Real.sqrt (σ k))⁻¹
      = (Real.sqrt (σ k))⁻¹ * (Real.sqrt (σ k) * Real.sqrt (σ k)) * (Real.sqrt (σ k))⁻¹ := by
          rw [Real.mul_self_sqrt (hσ k).le]
    _ = 1 := by field_simp [hs]

private lemma invSqrtDiag_mul_diagonal {r : ℕ} (σ : Fin r → ℝ) (hσ : ∀ k, 0 ≤ σ k) :
    invSqrtDiag σ * Matrix.diagonal σ = Matrix.diagonal (fun k ↦ Real.sqrt (σ k)) := by
  rw [invSqrtDiag_def, Matrix.diagonal_mul_diagonal]
  congr 1
  funext k
  by_cases hk : σ k = 0
  · simp [hk]
  · have hpos : 0 < σ k := lt_of_le_of_ne (hσ k) (Ne.symm hk)
    have hs : Real.sqrt (σ k) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    calc (Real.sqrt (σ k))⁻¹ * σ k
        = (Real.sqrt (σ k))⁻¹ * (Real.sqrt (σ k) * Real.sqrt (σ k)) := by
            rw [Real.mul_self_sqrt (hσ k)]
      _ = Real.sqrt (σ k) := by field_simp [hs]

private lemma diagonal_mul_invSqrtDiag {r : ℕ} (σ : Fin r → ℝ) (hσ : ∀ k, 0 ≤ σ k) :
    Matrix.diagonal σ * invSqrtDiag σ = Matrix.diagonal (fun k ↦ Real.sqrt (σ k)) := by
  have hcomm : Matrix.diagonal σ * invSqrtDiag σ = invSqrtDiag σ * Matrix.diagonal σ := by
    rw [invSqrtDiag_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext k
    exact mul_comm _ _
  rw [hcomm, invSqrtDiag_mul_diagonal σ hσ]

/-- CoBRAS reconstruction mode matrix `Φ = X * V_r * invSqrtDiag σ`. -/
noncomputable def cobrasPhi {m n_x r : ℕ}
    (X : Matrix (Fin m) (Fin n_x) ℝ) (V_r : Matrix (Fin n_x) (Fin r) ℝ) (σ : Fin r → ℝ) :
    Matrix (Fin m) (Fin r) ℝ :=
  X * V_r * invSqrtDiag σ

/-- Definitional expansion of `cobrasPhi`. -/
theorem cobrasPhi_def {m n_x r : ℕ}
    (X : Matrix (Fin m) (Fin n_x) ℝ) (V_r : Matrix (Fin n_x) (Fin r) ℝ) (σ : Fin r → ℝ) :
    cobrasPhi X V_r σ = X * V_r * invSqrtDiag σ := rfl

@[simp, grind =]
theorem cobrasPhi_apply {m n_x r : ℕ}
    (X : Matrix (Fin m) (Fin n_x) ℝ) (V_r : Matrix (Fin n_x) (Fin r) ℝ) (σ : Fin r → ℝ)
    (i : Fin m) (k : Fin r) :
    cobrasPhi X V_r σ i k = (∑ j : Fin n_x, X i j * V_r j k) * (Real.sqrt (σ k))⁻¹ := by
  rw [cobrasPhi_def, invSqrtDiag_def, Matrix.mul_diagonal, Matrix.mul_apply]

/-- CoBRAS sensitivity projection mode matrix `Ψ = Y * U_r * invSqrtDiag σ`. -/
noncomputable def cobrasPsi {m n_g r : ℕ}
    (Y : Matrix (Fin m) (Fin n_g) ℝ) (U_r : Matrix (Fin n_g) (Fin r) ℝ) (σ : Fin r → ℝ) :
    Matrix (Fin m) (Fin r) ℝ :=
  Y * U_r * invSqrtDiag σ

/-- Definitional expansion of `cobrasPsi`. -/
theorem cobrasPsi_def {m n_g r : ℕ}
    (Y : Matrix (Fin m) (Fin n_g) ℝ) (U_r : Matrix (Fin n_g) (Fin r) ℝ) (σ : Fin r → ℝ) :
    cobrasPsi Y U_r σ = Y * U_r * invSqrtDiag σ := rfl

@[simp, grind =]
theorem cobrasPsi_apply {m n_g r : ℕ}
    (Y : Matrix (Fin m) (Fin n_g) ℝ) (U_r : Matrix (Fin n_g) (Fin r) ℝ) (σ : Fin r → ℝ)
    (i : Fin m) (k : Fin r) :
    cobrasPsi Y U_r σ i k = (∑ j : Fin n_g, Y i j * U_r j k) * (Real.sqrt (σ k))⁻¹ := by
  rw [cobrasPsi_def, invSqrtDiag_def, Matrix.mul_diagonal, Matrix.mul_apply]

/-- CoBRAS projection of a full state vector `x : Fin m → ℝ` onto reduced coordinates `Ψᵀ *ᵥ x`. -/
def cobrasProject {m r : ℕ} (Ψ : Matrix (Fin m) (Fin r) ℝ) (x : Fin m → ℝ) : Fin r → ℝ :=
  Ψᵀ *ᵥ x

/-- Definitional expansion of `cobrasProject`. -/
theorem cobrasProject_def {m r : ℕ} (Ψ : Matrix (Fin m) (Fin r) ℝ) (x : Fin m → ℝ) :
    cobrasProject Ψ x = Ψᵀ *ᵥ x := rfl

@[simp, grind =]
theorem cobrasProject_apply {m r : ℕ} (Ψ : Matrix (Fin m) (Fin r) ℝ) (x : Fin m → ℝ)
    (k : Fin r) :
    cobrasProject Ψ x k = ∑ i : Fin m, Ψ i k * x i := by
  rw [cobrasProject_def, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_apply]

/-- CoBRAS reconstruction `Φ *ᵥ z` of a full state vector from reduced coordinates
`z : Fin r → ℝ`. -/
def cobrasReconstruct {m r : ℕ} (Φ : Matrix (Fin m) (Fin r) ℝ) (z : Fin r → ℝ) : Fin m → ℝ :=
  Φ *ᵥ z

/-- Definitional expansion of `cobrasReconstruct`. -/
theorem cobrasReconstruct_def {m r : ℕ} (Φ : Matrix (Fin m) (Fin r) ℝ) (z : Fin r → ℝ) :
    cobrasReconstruct Φ z = Φ *ᵥ z := rfl

@[simp, grind =]
theorem cobrasReconstruct_apply {m r : ℕ} (Φ : Matrix (Fin m) (Fin r) ℝ) (z : Fin r → ℝ)
    (i : Fin m) :
    cobrasReconstruct Φ z i = ∑ k : Fin r, Φ i k * z k := rfl

/-- POD mode matrix `X * U_r * invSqrtDiag σ` constructed via the method of snapshots. -/
noncomputable def podModes {m n_x r : ℕ}
    (X : Matrix (Fin m) (Fin n_x) ℝ) (U_r : Matrix (Fin n_x) (Fin r) ℝ) (σ : Fin r → ℝ) :
    Matrix (Fin m) (Fin r) ℝ :=
  cobrasPhi X U_r σ

/-- Definitional expansion of `podModes`. -/
theorem podModes_def {m n_x r : ℕ}
    (X : Matrix (Fin m) (Fin n_x) ℝ) (U_r : Matrix (Fin n_x) (Fin r) ℝ) (σ : Fin r → ℝ) :
    podModes X U_r σ = cobrasPhi X U_r σ := rfl

@[simp, grind =]
theorem podModes_apply {m n_x r : ℕ}
    (X : Matrix (Fin m) (Fin n_x) ℝ) (U_r : Matrix (Fin n_x) (Fin r) ℝ) (σ : Fin r → ℝ)
    (i : Fin m) (k : Fin r) :
    podModes X U_r σ i k = (∑ j : Fin n_x, X i j * U_r j k) * (Real.sqrt (σ k))⁻¹ :=
  cobrasPhi_apply X U_r σ i k

/-- Biorthogonality relation `(cobrasPsi Y U_r σ)ᵀ * (cobrasPhi X V_r σ) = 1` whenever
`U_rᵀ * (Yᵀ * X) * V_r = Matrix.diagonal σ` with strictly positive diagonal entries `σ`. -/
theorem cobrasPsi_transpose_mul_cobrasPhi {m n_x n_g r : ℕ}
    (X : Matrix (Fin m) (Fin n_x) ℝ) (Y : Matrix (Fin m) (Fin n_g) ℝ)
    (U_r : Matrix (Fin n_g) (Fin r) ℝ) (V_r : Matrix (Fin n_x) (Fin r) ℝ) (σ : Fin r → ℝ)
    (hUV : U_rᵀ * (Yᵀ * X) * V_r = Matrix.diagonal σ) (hσ : ∀ k, 0 < σ k) :
    (cobrasPsi Y U_r σ)ᵀ * (cobrasPhi X V_r σ) = 1 := by
  rw [cobrasPsi_def, cobrasPhi_def, Matrix.transpose_mul, Matrix.transpose_mul,
    invSqrtDiag_transpose]
  calc invSqrtDiag σ * (U_rᵀ * Yᵀ) * (X * V_r * invSqrtDiag σ)
      = invSqrtDiag σ * (U_rᵀ * (Yᵀ * X) * V_r) * invSqrtDiag σ := by
          simp only [Matrix.mul_assoc]
    _ = invSqrtDiag σ * Matrix.diagonal σ * invSqrtDiag σ := by rw [hUV]
    _ = 1 := invSqrtDiag_mul_diagonal_mul_invSqrtDiag σ hσ

/-- The CoBRAS trial and test mode matrices `(cobrasPhi X V_r σ, cobrasPsi Y U_r σ)` form a
`Matrix.IsBiorthogonalPair` whenever `U_rᵀ * (Yᵀ * X) * V_r = Matrix.diagonal σ` and `0 < σ`. -/
theorem cobras_isBiorthogonalPair {m n_x n_g r : ℕ}
    (X : Matrix (Fin m) (Fin n_x) ℝ) (Y : Matrix (Fin m) (Fin n_g) ℝ)
    (U_r : Matrix (Fin n_g) (Fin r) ℝ) (V_r : Matrix (Fin n_x) (Fin r) ℝ) (σ : Fin r → ℝ)
    (hUV : U_rᵀ * (Yᵀ * X) * V_r = Matrix.diagonal σ) (hσ : ∀ k, 0 < σ k) :
    Matrix.IsBiorthogonalPair (cobrasPhi X V_r σ) (cobrasPsi Y U_r σ) :=
  (Matrix.isBiorthogonalPair_real_iff).mpr
    (cobrasPsi_transpose_mul_cobrasPhi X Y U_r V_r σ hUV hσ)

/-- Left-inverse property `cobrasProject Ψ (cobrasReconstruct Φ z) = z` whenever `Ψᵀ * Φ = 1`. -/
theorem cobrasProject_cobrasReconstruct {m r : ℕ}
    (Φ Ψ : Matrix (Fin m) (Fin r) ℝ) (h : Ψᵀ * Φ = 1) (z : Fin r → ℝ) :
    cobrasProject Ψ (cobrasReconstruct Φ z) = z := by
  rw [cobrasProject_def, cobrasReconstruct_def, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

/-- Left-inverse property `cobrasProject Ψ (cobrasReconstruct Φ z) = z` for any biorthogonal
pair `(Φ, Ψ)`. -/
theorem cobrasProject_cobrasReconstruct_of_isBiorthogonalPair {m r : ℕ}
    (Φ Ψ : Matrix (Fin m) (Fin r) ℝ) (h : Matrix.IsBiorthogonalPair Φ Ψ) (z : Fin r → ℝ) :
    cobrasProject Ψ (cobrasReconstruct Φ z) = z :=
  cobrasProject_cobrasReconstruct Φ Ψ ((Matrix.isBiorthogonalPair_real_iff).mp h) z

/-- Reconstructing a projected state coincides with applying the oblique projector
`Matrix.obliqueProj Φ Ψ = Φ * Ψᵀ`. -/
theorem cobrasReconstruct_cobrasProject_eq_obliqueProj {m r : ℕ}
    (Φ Ψ : Matrix (Fin m) (Fin r) ℝ) (x : Fin m → ℝ) :
    cobrasReconstruct Φ (cobrasProject Ψ x) = Matrix.obliqueProj Φ Ψ *ᵥ x := by
  rw [cobrasReconstruct_def, cobrasProject_def, Matrix.obliqueProj_def, Matrix.mulVec_mulVec]

/-- Idempotence of the CoBRAS oblique projector `Matrix.obliqueProj Φ Ψ`. -/
theorem cobras_obliqueProj_mul_self {m n_x n_g r : ℕ}
    (X : Matrix (Fin m) (Fin n_x) ℝ) (Y : Matrix (Fin m) (Fin n_g) ℝ)
    (U_r : Matrix (Fin n_g) (Fin r) ℝ) (V_r : Matrix (Fin n_x) (Fin r) ℝ) (σ : Fin r → ℝ)
    (hUV : U_rᵀ * (Yᵀ * X) * V_r = Matrix.diagonal σ) (hσ : ∀ k, 0 < σ k) :
    Matrix.obliqueProj (cobrasPhi X V_r σ) (cobrasPsi Y U_r σ) *
        Matrix.obliqueProj (cobrasPhi X V_r σ) (cobrasPsi Y U_r σ) =
      Matrix.obliqueProj (cobrasPhi X V_r σ) (cobrasPsi Y U_r σ) :=
  Matrix.obliqueProj_mul_self (cobras_isBiorthogonalPair X Y U_r V_r σ hUV hσ)

/-- Bridge relating `cobrasProject` to the Euclidean operator action of `Ψᵀ` on
`EuclideanSpace ℝ (Fin m)`. -/
theorem cobrasProject_euclidean {m r : ℕ}
    (Ψ : Matrix (Fin m) (Fin r) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    WithLp.toLp 2 (cobrasProject Ψ x.ofLp) = Ψᵀ.toEuclideanLin x := rfl

/-- Bridge relating `cobrasReconstruct` to the Euclidean operator action of `Φ` on
`EuclideanSpace ℝ (Fin r)`. -/
theorem cobrasReconstruct_euclidean {m r : ℕ}
    (Φ : Matrix (Fin m) (Fin r) ℝ) (z : EuclideanSpace ℝ (Fin r)) :
    WithLp.toLp 2 (cobrasReconstruct Φ z.ofLp) = Φ.toEuclideanLin z := rfl

end ModesAndProjectors

/-! ### 3. Truncated Compact SVD Extraction, Covariance Balancing, and POD Specialization -/

section SVDBalancingAndPOD

/-- Leading `r` left singular vectors extracted from a rank-`k` compact SVD (`r ≤ k`). -/
def truncLeft {m n k r : ℕ} (D : Matrix.CompactSVD m n k) (hr : r ≤ k) :
    Matrix (Fin m) (Fin r) ℝ :=
  D.U.submatrix id (Fin.castLE hr)

/-- Definitional expansion of `truncLeft`. -/
theorem truncLeft_def {m n k r : ℕ} (D : Matrix.CompactSVD m n k) (hr : r ≤ k) :
    truncLeft D hr = D.U.submatrix id (Fin.castLE hr) := rfl

@[simp, grind =]
theorem truncLeft_apply {m n k r : ℕ} (D : Matrix.CompactSVD m n k) (hr : r ≤ k)
    (i : Fin m) (j : Fin r) :
    truncLeft D hr i j = D.U i (Fin.castLE hr j) := rfl

/-- Leading `r` right singular vectors extracted from a rank-`k` compact SVD (`r ≤ k`). -/
def truncRight {m n k r : ℕ} (D : Matrix.CompactSVD m n k) (hr : r ≤ k) :
    Matrix (Fin n) (Fin r) ℝ :=
  D.V.submatrix id (Fin.castLE hr)

/-- Definitional expansion of `truncRight`. -/
theorem truncRight_def {m n k r : ℕ} (D : Matrix.CompactSVD m n k) (hr : r ≤ k) :
    truncRight D hr = D.V.submatrix id (Fin.castLE hr) := rfl

@[simp, grind =]
theorem truncRight_apply {m n k r : ℕ} (D : Matrix.CompactSVD m n k) (hr : r ≤ k)
    (i : Fin n) (j : Fin r) :
    truncRight D hr i j = D.V i (Fin.castLE hr j) := rfl

/-- Leading `r` singular values extracted from a rank-`k` compact SVD (`r ≤ k`). -/
def truncValues {m n k r : ℕ} (D : Matrix.CompactSVD m n k) (hr : r ≤ k) : Fin r → ℝ :=
  D.s ∘ Fin.castLE hr

/-- Definitional expansion of `truncValues`. -/
theorem truncValues_def {m n k r : ℕ} (D : Matrix.CompactSVD m n k) (hr : r ≤ k) :
    truncValues D hr = D.s ∘ Fin.castLE hr := rfl

@[simp, grind =]
theorem truncValues_apply {m n k r : ℕ} (D : Matrix.CompactSVD m n k) (hr : r ≤ k) (j : Fin r) :
    truncValues D hr j = D.s (Fin.castLE hr j) := rfl

private lemma truncLeft_transpose_mul_self {m n k r : ℕ} {D : Matrix.CompactSVD m n k}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD A) (hr : r ≤ k) :
    (truncLeft D hr)ᵀ * truncLeft D hr = 1 := by
  have hU : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp hD.1
  ext a b
  have hab := congrFun (congrFun hU (Fin.castLE hr a)) (Fin.castLE hr b)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, truncLeft_apply, Matrix.one_apply]
    at hab ⊢
  simpa only [(Fin.castLE_injective hr).eq_iff] using hab

private lemma truncRight_transpose_mul_self {m n k r : ℕ} {D : Matrix.CompactSVD m n k}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD A) (hr : r ≤ k) :
    (truncRight D hr)ᵀ * truncRight D hr = 1 :=
  truncLeft_transpose_mul_self hD.transpose hr

private lemma mul_truncRight_of_isCompactSVD {m n k r : ℕ} {D : Matrix.CompactSVD m n k}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD A) (hr : r ≤ k) :
    A * truncRight D hr = truncLeft D hr * Matrix.diagonal (truncValues D hr) := by
  ext i j
  rw [Matrix.mul_diagonal]
  have hcol := congrFun (hD.mulVec_col_V (Fin.castLE hr j)) i
  simp only [Matrix.mul_apply, truncRight_apply, truncLeft_apply, truncValues_apply]
  simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_comm (D.s _)] using hcol

private lemma truncLeft_transpose_mul_of_isCompactSVD {m n k r : ℕ} {D : Matrix.CompactSVD m n k}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD A) (hr : r ≤ k) :
    (truncLeft D hr)ᵀ * A = Matrix.diagonal (truncValues D hr) * (truncRight D hr)ᵀ := by
  have ht := congrArg Matrix.transpose (mul_truncRight_of_isCompactSVD hD.transpose hr)
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
    truncLeft_def, truncRight_def, truncValues_def, Matrix.CompactSVD.transpose_U,
    Matrix.CompactSVD.transpose_V, Matrix.CompactSVD.transpose_s] using ht

/-- Given a compact SVD `D` of `Yᵀ * X` and truncation rank `r ≤ k` with positive singular values,
the truncated CoBRAS mode pair `(cobrasPhi X V_r σ_r, cobrasPsi Y U_r σ_r)` is biorthogonal. -/
theorem cobras_isBiorthogonalPair_of_compactSVD {m n_x n_g k r : ℕ}
    (X : Matrix (Fin m) (Fin n_x) ℝ) (Y : Matrix (Fin m) (Fin n_g) ℝ)
    (D : Matrix.CompactSVD n_g n_x k) (hD : D.IsCompactSVD (Yᵀ * X))
    (hr : r ≤ k) (hpos : ∀ i : Fin r, 0 < D.s (Fin.castLE hr i)) :
    Matrix.IsBiorthogonalPair
      (cobrasPhi X (truncRight D hr) (truncValues D hr))
      (cobrasPsi Y (truncLeft D hr) (truncValues D hr)) := by
  refine cobras_isBiorthogonalPair X Y (truncLeft D hr) (truncRight D hr) (truncValues D hr) ?_
    hpos
  rw [Matrix.mul_assoc, mul_truncRight_of_isCompactSVD hD hr, ← Matrix.mul_assoc,
    truncLeft_transpose_mul_self hD hr, Matrix.one_mul]

/-- **Empirical covariance balancing**: given a compact SVD `D` of `Yᵀ * X` and truncation rank
`r ≤ k` with positive singular values, `cobrasPsi` simultaneously diagonalizes `X * Xᵀ` and
`cobrasPhi` simultaneously diagonalizes `Y * Yᵀ` to `Matrix.diagonal σ_r`. -/
theorem cobras_balances_covariances {m n_x n_g k r : ℕ}
    (X : Matrix (Fin m) (Fin n_x) ℝ) (Y : Matrix (Fin m) (Fin n_g) ℝ)
    (D : Matrix.CompactSVD n_g n_x k) (hD : D.IsCompactSVD (Yᵀ * X))
    (hr : r ≤ k) (hpos : ∀ i : Fin r, 0 < D.s (Fin.castLE hr i)) :
    (cobrasPsi Y (truncLeft D hr) (truncValues D hr))ᵀ * (X * Xᵀ) *
        cobrasPsi Y (truncLeft D hr) (truncValues D hr) =
      Matrix.diagonal (truncValues D hr) ∧
    (cobrasPhi X (truncRight D hr) (truncValues D hr))ᵀ * (Y * Yᵀ) *
        cobrasPhi X (truncRight D hr) (truncValues D hr) =
      Matrix.diagonal (truncValues D hr) := by
  set U_r := truncLeft D hr
  set V_r := truncRight D hr
  set σ_r := truncValues D hr
  have hnonneg : ∀ i, 0 ≤ σ_r i := fun i ↦ (hpos i).le
  have hL : U_rᵀ * (Yᵀ * X) = Matrix.diagonal σ_r * V_rᵀ :=
    truncLeft_transpose_mul_of_isCompactSVD hD hr
  have hR : (Xᵀ * Y) * U_r = V_r * Matrix.diagonal σ_r := by
    have ht := congrArg Matrix.transpose hL
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose] using ht
  have hV_gram : V_rᵀ * V_r = 1 := truncRight_transpose_mul_self hD hr
  have hU_gram : U_rᵀ * U_r = 1 := truncLeft_transpose_mul_self hD hr
  have hdiag_sq :
      (invSqrtDiag σ_r * Matrix.diagonal σ_r) * (Matrix.diagonal σ_r * invSqrtDiag σ_r) =
        Matrix.diagonal σ_r := by
    rw [invSqrtDiag_mul_diagonal σ_r hnonneg, diagonal_mul_invSqrtDiag σ_r hnonneg,
      Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hnonneg i)
  refine ⟨?_, ?_⟩
  · rw [cobrasPsi_def, Matrix.transpose_mul, Matrix.transpose_mul, invSqrtDiag_transpose]
    calc invSqrtDiag σ_r * (U_rᵀ * Yᵀ) * (X * Xᵀ) * (Y * U_r * invSqrtDiag σ_r)
        = invSqrtDiag σ_r * (U_rᵀ * (Yᵀ * X)) * ((Xᵀ * Y) * U_r) * invSqrtDiag σ_r := by
            simp only [Matrix.mul_assoc]
      _ = invSqrtDiag σ_r * (Matrix.diagonal σ_r * V_rᵀ) * (V_r * Matrix.diagonal σ_r) *
            invSqrtDiag σ_r := by rw [hL, hR]
      _ = invSqrtDiag σ_r * Matrix.diagonal σ_r * (V_rᵀ * V_r) * Matrix.diagonal σ_r *
            invSqrtDiag σ_r := by simp only [Matrix.mul_assoc]
      _ = (invSqrtDiag σ_r * Matrix.diagonal σ_r) * (Matrix.diagonal σ_r * invSqrtDiag σ_r) := by
            rw [hV_gram, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal σ_r := hdiag_sq
  · have hL' : V_rᵀ * (Xᵀ * Y) = Matrix.diagonal σ_r * U_rᵀ := by
      have ht := congrArg Matrix.transpose (mul_truncRight_of_isCompactSVD hD hr)
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
        using ht
    have hR' : (Yᵀ * X) * V_r = U_r * Matrix.diagonal σ_r :=
      mul_truncRight_of_isCompactSVD hD hr
    rw [cobrasPhi_def, Matrix.transpose_mul, Matrix.transpose_mul, invSqrtDiag_transpose]
    calc invSqrtDiag σ_r * (V_rᵀ * Xᵀ) * (Y * Yᵀ) * (X * V_r * invSqrtDiag σ_r)
        = invSqrtDiag σ_r * (V_rᵀ * (Xᵀ * Y)) * ((Yᵀ * X) * V_r) * invSqrtDiag σ_r := by
            simp only [Matrix.mul_assoc]
      _ = invSqrtDiag σ_r * (Matrix.diagonal σ_r * U_rᵀ) * (U_r * Matrix.diagonal σ_r) *
            invSqrtDiag σ_r := by rw [hL', hR']
      _ = invSqrtDiag σ_r * Matrix.diagonal σ_r * (U_rᵀ * U_r) * Matrix.diagonal σ_r *
            invSqrtDiag σ_r := by simp only [Matrix.mul_assoc]
      _ = (invSqrtDiag σ_r * Matrix.diagonal σ_r) * (Matrix.diagonal σ_r * invSqrtDiag σ_r) := by
            rw [hU_gram, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal σ_r := hdiag_sq

/-- Canonical instantiation of `cobras_balances_covariances` on `Matrix.canonicalThinSVD (Yᵀ * X)`
whenever `r ≤ (Yᵀ * X).rank`. -/
theorem cobras_balances_covariances_canonicalThinSVD {m n_x n_g r : ℕ}
    (X : Matrix (Fin m) (Fin n_x) ℝ) (Y : Matrix (Fin m) (Fin n_g) ℝ)
    (hr_min : r ≤ min n_g n_x) (hr_rank : r ≤ (Yᵀ * X).rank) :
    let D := Matrix.canonicalThinSVD (Yᵀ * X)
    Matrix.IsBiorthogonalPair
      (cobrasPhi X (truncRight D hr_min) (truncValues D hr_min))
      (cobrasPsi Y (truncLeft D hr_min) (truncValues D hr_min)) ∧
    (cobrasPsi Y (truncLeft D hr_min) (truncValues D hr_min))ᵀ * stateCovariance X *
        cobrasPsi Y (truncLeft D hr_min) (truncValues D hr_min) =
      Matrix.diagonal (truncValues D hr_min) ∧
    (cobrasPhi X (truncRight D hr_min) (truncValues D hr_min))ᵀ * gradientCovariance Y *
        cobrasPhi X (truncRight D hr_min) (truncValues D hr_min) =
      Matrix.diagonal (truncValues D hr_min) := by
  intro D
  have hOrd : D.IsOrderedThinSVD (Yᵀ * X) := Matrix.isOrderedThinSVD_canonicalThinSVD (Yᵀ * X)
  have hComp : D.IsCompactSVD (Yᵀ * X) := (Matrix.CompactSVD.isOrderedThinSVD_iff D _).mp hOrd |>.1
  have hpos : ∀ i : Fin r, 0 < D.s (Fin.castLE hr_min i) := fun i ↦
    (hOrd.singularValues_pos_iff_lt_rank (Fin.castLE hr_min i)).mpr (lt_of_lt_of_le i.isLt hr_rank)
  exact ⟨cobras_isBiorthogonalPair_of_compactSVD X Y D hComp hr_min hpos,
    cobras_balances_covariances X Y D hComp hr_min hpos⟩

/-- For POD (`Y = X`), `cobrasPhi` and `cobrasPsi` coincide with `podModes`. -/
theorem podModes_eq_cobrasPsi {m n_x r : ℕ}
    (X : Matrix (Fin m) (Fin n_x) ℝ) (U_r : Matrix (Fin n_x) (Fin r) ℝ) (σ : Fin r → ℝ) :
    cobrasPhi X U_r σ = cobrasPsi X U_r σ := rfl

/-- Orthonormality `(podModes X U_r σ)ᵀ * (podModes X U_r σ) = 1` when
`U_rᵀ * (Xᵀ * X) * U_r = Matrix.diagonal σ` and `∀ k, 0 < σ k`. -/
theorem podModes_transpose_mul_self {m n_x r : ℕ}
    (X : Matrix (Fin m) (Fin n_x) ℝ) (U_r : Matrix (Fin n_x) (Fin r) ℝ) (σ : Fin r → ℝ)
    (hU : U_rᵀ * (Xᵀ * X) * U_r = Matrix.diagonal σ) (hσ : ∀ k, 0 < σ k) :
    (podModes X U_r σ)ᵀ * (podModes X U_r σ) = 1 := by
  rw [podModes_def]
  exact cobrasPsi_transpose_mul_cobrasPhi X X U_r U_r σ hU hσ

/-- Column orthonormality of `podModes X U_r σ` under `U_rᵀ * (Xᵀ * X) * U_r = Matrix.diagonal σ`
and `∀ k, 0 < σ k`. -/
theorem podModes_isOrthonormalCols {m n_x r : ℕ}
    (X : Matrix (Fin m) (Fin n_x) ℝ) (U_r : Matrix (Fin n_x) (Fin r) ℝ) (σ : Fin r → ℝ)
    (hU : U_rᵀ * (Xᵀ * X) * U_r = Matrix.diagonal σ) (hσ : ∀ k, 0 < σ k) :
    (podModes X U_r σ).IsOrthonormalCols :=
  (Matrix.isOrthonormalCols_iff).mpr (podModes_transpose_mul_self X U_r σ hU hσ)

/-- For any compact SVD `D` of the symmetric positive-semidefinite Gram matrix `Xᵀ * X`, the left
and right singular vectors coincide on all strictly positive singular values. -/
theorem truncLeft_eq_truncRight_of_isCompactSVD_gram {m n_x k r : ℕ}
    (X : Matrix (Fin m) (Fin n_x) ℝ) (D : Matrix.CompactSVD n_x n_x k)
    (hD : D.IsCompactSVD (Xᵀ * X)) (hr : r ≤ k)
    (hpos : ∀ i : Fin r, 0 < D.s (Fin.castLE hr i)) :
    truncLeft D hr = truncRight D hr := by
  ext j i
  set u : Fin n_x → ℝ := fun a ↦ D.U a (Fin.castLE hr i)
  set v : Fin n_x → ℝ := fun a ↦ D.V a (Fin.castLE hr i)
  set s : ℝ := D.s (Fin.castLE hr i)
  have hs_pos : 0 < s := hpos i
  have hv_act : (Xᵀ * X) *ᵥ v = s • u := hD.mulVec_col_V (Fin.castLE hr i)
  have hu_act : (Xᵀ * X) *ᵥ u = s • v := by
    have htr : (Xᵀ * X)ᵀ = Xᵀ * X := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    simpa only [htr] using hD.transpose_mulVec_col_U (Fin.castLE hr i)
  have hdiff_act : (Xᵀ * X) *ᵥ (u - v) = -(s • (u - v)) := by
    rw [Matrix.mulVec_sub, hu_act, hv_act, smul_sub]
    ext a
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hquad_nonneg : 0 ≤ dotProduct (u - v) ((Xᵀ * X) *ᵥ (u - v)) := by
    have hgram : dotProduct (u - v) ((Xᵀ * X) *ᵥ (u - v)) =
        dotProduct (X *ᵥ (u - v)) (X *ᵥ (u - v)) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hgram]
    exact Finset.sum_nonneg fun a _ ↦ mul_self_nonneg ((X *ᵥ (u - v)) a)
  have hquad_neg : dotProduct (u - v) ((Xᵀ * X) *ᵥ (u - v)) =
      -(s * dotProduct (u - v) (u - v)) := by
    rw [hdiff_act, dotProduct_neg, dotProduct_smul, smul_eq_mul]
  have hdot_nonneg : 0 ≤ dotProduct (u - v) (u - v) :=
    Finset.sum_nonneg fun a _ ↦ mul_self_nonneg ((u - v) a)
  have hdot_zero : dotProduct (u - v) (u - v) = 0 := by
    by_contra hne
    have hpos_dot : 0 < dotProduct (u - v) (u - v) := lt_of_le_of_ne hdot_nonneg (Ne.symm hne)
    have hmul_pos : 0 < s * dotProduct (u - v) (u - v) := mul_pos hs_pos hpos_dot
    linarith
  have hj_sq : (u - v) j * (u - v) j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ mul_self_nonneg ((u - v) a)).mp
      hdot_zero j (Finset.mem_univ j)
  exact sub_eq_zero.mp (mul_self_eq_zero.mp hj_sq)

/-- POD specialization via compact SVD of `Xᵀ * X`: the truncated POD modes have orthonormal
columns `(podModes X U_r σ_r)ᵀ * (podModes X U_r σ_r) = 1`. -/
theorem podModes_transpose_mul_self_of_compactSVD {m n_x k r : ℕ}
    (X : Matrix (Fin m) (Fin n_x) ℝ) (D : Matrix.CompactSVD n_x n_x k)
    (hD : D.IsCompactSVD (Xᵀ * X)) (hr : r ≤ k)
    (hpos : ∀ i : Fin r, 0 < D.s (Fin.castLE hr i)) :
    (podModes X (truncLeft D hr) (truncValues D hr))ᵀ *
        podModes X (truncLeft D hr) (truncValues D hr) = 1 := by
  have hUV : truncLeft D hr = truncRight D hr :=
    truncLeft_eq_truncRight_of_isCompactSVD_gram X D hD hr hpos
  have hbio := cobras_isBiorthogonalPair_of_compactSVD X X D hD hr hpos
  rw [← hUV] at hbio
  exact (Matrix.isBiorthogonalPair_real_iff).mp hbio

/-- POD covariance decorrelation via compact SVD of `Xᵀ * X`:
`(podModes X U_r σ_r)ᵀ * (X * Xᵀ) * (podModes X U_r σ_r) = Matrix.diagonal σ_r`. -/
theorem podModes_balances_covariance_of_compactSVD {m n_x k r : ℕ}
    (X : Matrix (Fin m) (Fin n_x) ℝ) (D : Matrix.CompactSVD n_x n_x k)
    (hD : D.IsCompactSVD (Xᵀ * X)) (hr : r ≤ k)
    (hpos : ∀ i : Fin r, 0 < D.s (Fin.castLE hr i)) :
    (podModes X (truncLeft D hr) (truncValues D hr))ᵀ * (X * Xᵀ) *
        podModes X (truncLeft D hr) (truncValues D hr) =
      Matrix.diagonal (truncValues D hr) :=
  (cobras_balances_covariances X X D hD hr hpos).1

end SVDBalancingAndPOD

/-! ### 4. Sampled QoI Trajectories and Surrogate Rollouts -/

section QoITrajectories

/-- Sampled quantity-of-interest (QoI) trajectory vector `j ↦ q (Φ (j * Δt) x)` over `n` uniform
time steps of size `Δt`. -/
def qoiTrajectory {m : ℕ} (Φ : ℝ → (Fin m → ℝ) → (Fin m → ℝ))
    (q : (Fin m → ℝ) → ℝ) (Δt : ℝ) (n : ℕ) (x : Fin m → ℝ) : Fin n → ℝ :=
  fun j ↦ q (Φ ((j.val : ℝ) * Δt) x)

/-- Definitional expansion of `qoiTrajectory`. -/
theorem qoiTrajectory_def {m : ℕ} (Φ : ℝ → (Fin m → ℝ) → (Fin m → ℝ))
    (q : (Fin m → ℝ) → ℝ) (Δt : ℝ) (n : ℕ) (x : Fin m → ℝ) :
    qoiTrajectory Φ q Δt n x = fun j : Fin n ↦ q (Φ ((j.val : ℝ) * Δt) x) := rfl

@[simp, grind =]
theorem qoiTrajectory_apply {m : ℕ} (Φ : ℝ → (Fin m → ℝ) → (Fin m → ℝ))
    (q : (Fin m → ℝ) → ℝ) (Δt : ℝ) (n : ℕ) (x : Fin m → ℝ) (j : Fin n) :
    qoiTrajectory Φ q Δt n x j = q (Φ ((j.val : ℝ) * Δt) x) := rfl

/-- Initial sample `j = 0` of `qoiTrajectory` when `Φ 0 x = x`. -/
theorem qoiTrajectory_zero {m : ℕ} (Φ : ℝ → (Fin m → ℝ) → (Fin m → ℝ))
    (hΦ0 : ∀ x, Φ 0 x = x) (q : (Fin m → ℝ) → ℝ) (Δt : ℝ) {n : ℕ} (hn : 0 < n)
    (x : Fin m → ℝ) :
    qoiTrajectory Φ q Δt n x ⟨0, hn⟩ = q x := by
  simp [hΦ0]

/-- Discrete-step surrogate rollout QoI map `j ↦ q (F^[j + 1] x₀)` corresponding to `n`-step
composition of a learned one-step operator `F`. -/
def surrogateQoiRollout {m : ℕ} (F : (Fin m → ℝ) → (Fin m → ℝ))
    (q : (Fin m → ℝ) → ℝ) (n : ℕ) (x₀ : Fin m → ℝ) : Fin n → ℝ :=
  fun j ↦ q (F^[j.val + 1] x₀)

/-- Definitional expansion of `surrogateQoiRollout`. -/
theorem surrogateQoiRollout_def {m : ℕ} (F : (Fin m → ℝ) → (Fin m → ℝ))
    (q : (Fin m → ℝ) → ℝ) (n : ℕ) (x₀ : Fin m → ℝ) :
    surrogateQoiRollout F q n x₀ = fun j : Fin n ↦ q (F^[j.val + 1] x₀) := rfl

@[simp, grind =]
theorem surrogateQoiRollout_apply {m : ℕ} (F : (Fin m → ℝ) → (Fin m → ℝ))
    (q : (Fin m → ℝ) → ℝ) (n : ℕ) (x₀ : Fin m → ℝ) (j : Fin n) :
    surrogateQoiRollout F q n x₀ j = q (F^[j.val + 1] x₀) := rfl

end QoITrajectories

/-! ### 5. Non-Degenerate Oblique CoBRAS Witness -/

section Witness

/-- Non-degenerate rank-1 truncation (`Fin 2 → Fin 1`) witness for CoBRAS biorthogonality,
covariance balancing, and oblique projector idempotence with genuinely distinct snapshot matrices
(`X ≠ Y`) and a genuinely oblique non-symmetric projector (`(Φ * Ψᵀ)ᵀ ≠ Φ * Ψᵀ`). -/
theorem cobras_oblique_witness_fin_two :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, -1], ![0, 1]]
    let Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![2, 1]]
    let U₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let V₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let σ₁ : Fin 1 → ℝ := ![4]
    let Φ := cobrasPhi X V₁ σ₁
    let Ψ := cobrasPsi Y U₁ σ₁
    X ≠ Y ∧
      Matrix.IsBiorthogonalPair Φ Ψ ∧
      Matrix.obliqueProj Φ Ψ * Matrix.obliqueProj Φ Ψ = Matrix.obliqueProj Φ Ψ ∧
      (Matrix.obliqueProj Φ Ψ)ᵀ ≠ Matrix.obliqueProj Φ Ψ := by
  intro X Y U₁ V₁ σ₁ Φ Ψ
  have hneXY : X ≠ Y := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    norm_num [X, Y] at h01
  have hUV : U₁ᵀ * (Yᵀ * X) * V₁ = Matrix.diagonal σ₁ := by
    ext i j
    fin_cases i; fin_cases j
    norm_num [X, Y, U₁, V₁, σ₁, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one]
  have hσ : ∀ k : Fin 1, 0 < σ₁ k := by
    intro k
    fin_cases k
    norm_num [σ₁]
  have hnsym : (Matrix.obliqueProj Φ Ψ)ᵀ ≠ Matrix.obliqueProj Φ Ψ := by
    intro hsym
    have h10 := congrFun (congrFun hsym 1) 0
    have hsq4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hcalc : (Matrix.obliqueProj Φ Ψ) 0 1 = 1 ∧ (Matrix.obliqueProj Φ Ψ) 1 0 = 0 := by
      constructor <;>
      · simp only [Matrix.obliqueProj_def, Φ, Ψ, cobrasPhi_def, cobrasPsi_def, invSqrtDiag_def,
          Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
          Fin.sum_univ_two, Fin.sum_univ_one, X, Y, U₁, V₁, σ₁, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hsq4]
        norm_num
    rw [Matrix.transpose_apply, hcalc.1, hcalc.2] at h10
    norm_num at h10
  exact ⟨hneXY, cobras_isBiorthogonalPair X Y U₁ V₁ σ₁ hUV hσ,
    cobras_obliqueProj_mul_self X Y U₁ V₁ σ₁ hUV hσ, hnsym⟩

end Witness

end Papers.arxiv_2606_05618
