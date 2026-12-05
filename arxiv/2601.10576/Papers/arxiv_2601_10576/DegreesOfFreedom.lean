module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaohua Yue, Siyu Miao, Shuhao Zeng,
   Fenghan Lin, Boya Di, "Achievable Degrees of Freedom Analysis and Optimization in Massive
   MIMO via Characteristic Mode Analysis", arXiv:2601.10576 (v1),
   https://arxiv.org/abs/2601.10576. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10576.SystemModel

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Achievable Degrees of Freedom Analysis Based on CMA Theory

This module formalizes the degrees of freedom (DoF) definitions and rank-theoretic bounds for
Characteristic Mode Analysis (CMA)-modeled MIMO communication systems from Sections III-A and III-B
and Appendices B and C of `arXiv:2601.10576v1`.

## Main declarations

- `channelDoF`, `channelDoF_def`, `channelDoF_eq_rank`: wireless channel degrees of freedom
  `DoF_G = rank(G * Gᴴ) = rank(G)`.
- `achievableDoF`, `achievableDoF_def`, `achievableDoF_eq_rank`: CMA-modeled MIMO achievable
  degrees of freedom `DoF_H = rank(H̃ * H̃ᴴ) = rank(H̃)`.
- `prop1_modeCoupling_extract`, `prop1_cmaEquivalentChannel_eq`, `prop1_achievableDoF_eq_rank`:
  simplification of the equivalent channel `H̃` and achievable DoF under characteristic mode
  decomposition `G = Ē_R * Γ * J̄_Tᵀ` with left-invertible `Ē_R` and transpose-orthonormal `J̄_T`,
  together with full-column-rank corollaries (`*_of_mulVec_injective`).
- `remark1_achievableDoF_le_min`: upper bound `DoF_H ≤ min(min L_T L_R, min n_T n_R)` by the
  numbers of transmit/receive ports and characteristic modes.
- `prop2_achievableDoF_le_channelDoF`: channel upper bound `DoF_H ≤ DoF_G`.
- `prop2_achievableDoF_ge_rank_sub`, `prop2_achievableDoF_ge_rank_sub_nat`: Frobenius–Sylvester
  lower bound `rank(V_R) + rank(V_T) + rank(Γ) - n_R - n_T ≤ DoF_H`.
- `nonvacuity_cmaDoFSystem`: explicit non-degenerate 2-port, 2-mode CMA MIMO system verifying
  joint satisfiability and sharp attainment `DoF_H = DoF_G = 2`.

## Source correspondence

- Section III-A (Eq. (18)): `channelDoF`, `channelDoF_def`,
  `channelDoF_eq_rank`.
- Section III-B-1 & Appendix B (`\label{subsec::adof}`, Eqs. (19)–(22)):
  `achievableDoF`, `achievableDoF_def`, `achievableDoF_eq_rank`, `prop1_modeCoupling_extract`,
  `prop1_cmaEquivalentChannel_eq`, `prop1_achievableDoF_eq_rank`.
- Section III-B-2 (`\label{rmk::gamma}`, Eq. (23)): `remark1_achievableDoF_le_min`.
- Section III-B-2 & Appendix C (`\label{prop::dofrelation}`,
  Eqs. (24)–(25)): `prop2_achievableDoF_le_channelDoF`, `prop2_achievableDoF_ge_rank_sub`,
  `prop2_achievableDoF_ge_rank_sub_nat`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_10576

open Matrix
open scoped ComplexOrder

/-! ### Channel DoF and Achievable DoF -/

/-- Wireless channel degrees of freedom `DoF_G = rank(G * Gᴴ)` of the discrete channel matrix
`G : Matrix (Fin (3 * N_R)) (Fin (3 * N_T)) ℂ`. -/
noncomputable def channelDoF {N_T N_R : ℕ}
    (G : Matrix (Fin (3 * N_R)) (Fin (3 * N_T)) ℂ) : ℕ :=
  (G * Gᴴ).rank

/-- Definitional unfolding of `channelDoF`. -/
theorem channelDoF_def {N_T N_R : ℕ}
    (G : Matrix (Fin (3 * N_R)) (Fin (3 * N_T)) ℂ) :
    channelDoF G = (G * Gᴴ).rank := by
  rfl

/-- The wireless channel degrees of freedom `rank(G * Gᴴ)` equal the matrix rank `G.rank`. -/
@[simp]
theorem channelDoF_eq_rank {N_T N_R : ℕ}
    (G : Matrix (Fin (3 * N_R)) (Fin (3 * N_T)) ℂ) :
    channelDoF G = G.rank :=
  Matrix.rank_self_mul_conjTranspose G

/-- Achievable degrees of freedom `DoF_H = rank(H̃ * H̃ᴴ)` of an equivalent MIMO channel matrix
`H̃ : Matrix (Fin L_R) (Fin L_T) ℂ`. -/
noncomputable def achievableDoF {L_T L_R : ℕ}
    (H_tilde : Matrix (Fin L_R) (Fin L_T) ℂ) : ℕ :=
  (H_tilde * H_tildeᴴ).rank

/-- Definitional unfolding of `achievableDoF`. -/
theorem achievableDoF_def {L_T L_R : ℕ}
    (H_tilde : Matrix (Fin L_R) (Fin L_T) ℂ) :
    achievableDoF H_tilde = (H_tilde * H_tildeᴴ).rank := by
  rfl

/-- The achievable degrees of freedom `rank(H̃ * H̃ᴴ)` equal the matrix rank `H̃.rank`. -/
@[simp]
theorem achievableDoF_eq_rank {L_T L_R : ℕ}
    (H_tilde : Matrix (Fin L_R) (Fin L_T) ℂ) :
    achievableDoF H_tilde = H_tilde.rank :=
  Matrix.rank_self_mul_conjTranspose H_tilde

/-! ### Proposition 1: Modal Decomposition Simplification of `H̃` and `DoF_H` -/

/-- If `A : Matrix m n ℂ` has full column rank (`Function.Injective A.mulVec`), then its
Moore–Penrose pseudoinverse is a left inverse: `A.pinv * A = 1`. -/
theorem pinv_mul_self_of_mulVec_injective {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℂ} (hA : Function.Injective A.mulVec) :
    A.pinv * A = 1 := by
  have hunit : IsUnit (Aᴴ * A) :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective A).mpr hA
  have hdet : IsUnit (Aᴴ * A).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [Matrix.pinv_eq_of_mulVec_injective hA, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet]

/-- Extraction of the modal coupling matrix `Γ` from `G = Ē_R * Γ * J̄_Tᵀ` via
`Ē_R.pinv * G * J̄_T` when `Ē_R.pinv * Ē_R = 1` and `J̄_Tᵀ * J̄_T = 1`. -/
theorem prop1_modeCoupling_extract {N_T N_R n_T n_R : ℕ}
    {G : Matrix (Fin (3 * N_R)) (Fin (3 * N_T)) ℂ}
    {J_T : Matrix (Fin (3 * N_T)) (Fin n_T) ℂ}
    {E_R : Matrix (Fin (3 * N_R)) (Fin n_R) ℂ}
    {Gamma : Matrix (Fin n_R) (Fin n_T) ℂ}
    (hG : G = E_R * Gamma * J_Tᵀ)
    (hE : E_R.pinv * E_R = 1)
    (hJ : IsTransposeOrthonormalModes J_T) :
    E_R.pinv * G * J_T = Gamma := by
  have hJ' : J_Tᵀ * J_T = 1 := (isTransposeOrthonormalModes_iff J_T).mp hJ
  calc
    E_R.pinv * G * J_T
        = E_R.pinv * (E_R * Gamma * J_Tᵀ) * J_T := by rw [hG]
    _ = (E_R.pinv * E_R) * Gamma * (J_Tᵀ * J_T) := by simp only [Matrix.mul_assoc]
    _ = (1 : Matrix (Fin n_R) (Fin n_R) ℂ) * Gamma * (1 : Matrix (Fin n_T) (Fin n_T) ℂ) := by
          rw [hE, hJ']
    _ = Gamma := by rw [Matrix.one_mul, Matrix.mul_one]

/-- **Proposition 1 (Equivalent channel simplification)**: under the characteristic mode
decomposition `G = Ē_R * Γ * J̄_Tᵀ` with `Ē_R.pinv * Ē_R = 1` and `J̄_Tᵀ * J̄_T = 1`, the
equivalent MIMO channel simplifies to `V_R.pinv * (diagonal m_R)⁻¹ * Γ * diagonal m_T * V_T`. -/
theorem prop1_cmaEquivalentChannel_eq {N_T N_R n_T n_R L_T L_R : ℕ}
    {G : Matrix (Fin (3 * N_R)) (Fin (3 * N_T)) ℂ}
    {J_T : Matrix (Fin (3 * N_T)) (Fin n_T) ℂ}
    (lam_T : Fin n_T → ℝ)
    (V_T : Matrix (Fin n_T) (Fin L_T) ℂ)
    {E_R : Matrix (Fin (3 * N_R)) (Fin n_R) ℂ}
    (lam_R : Fin n_R → ℝ)
    (V_R : Matrix (Fin n_R) (Fin L_R) ℂ)
    {Gamma : Matrix (Fin n_R) (Fin n_T) ℂ}
    (hG : G = E_R * Gamma * J_Tᵀ)
    (hE : E_R.pinv * E_R = 1)
    (hJ : IsTransposeOrthonormalModes J_T) :
    cmaEquivalentChannel G J_T lam_T V_T E_R lam_R V_R =
      V_R.pinv * (Matrix.diagonal (modalSignificanceVec lam_R))⁻¹ * Gamma *
        Matrix.diagonal (modalSignificanceVec lam_T) * V_T := by
  have hGamma : E_R.pinv * G * J_T = Gamma := prop1_modeCoupling_extract hG hE hJ
  calc
    cmaEquivalentChannel G J_T lam_T V_T E_R lam_R V_R
        = (V_R.pinv * (Matrix.diagonal (modalSignificanceVec lam_R))⁻¹ * E_R.pinv) * G *
            (J_T * Matrix.diagonal (modalSignificanceVec lam_T) * V_T) := by
          rw [cmaEquivalentChannel_def, rxMapping_def, txMapping_def]
    _ = V_R.pinv * (Matrix.diagonal (modalSignificanceVec lam_R))⁻¹ *
          (E_R.pinv * G * J_T) * Matrix.diagonal (modalSignificanceVec lam_T) * V_T := by
          simp only [Matrix.mul_assoc]
    _ = V_R.pinv * (Matrix.diagonal (modalSignificanceVec lam_R))⁻¹ * Gamma *
          Matrix.diagonal (modalSignificanceVec lam_T) * V_T := by
          rw [hGamma]

/-- **Proposition 1 (Achievable DoF simplification)**: under `G = Ē_R * Γ * J̄_Tᵀ`,
`Ē_R.pinv * Ē_R = 1`, and `J̄_Tᵀ * J̄_T = 1`, the achievable degrees of freedom equal
`rank(V_R.pinv * (diagonal m_R)⁻¹ * Γ * diagonal m_T * V_T)`. -/
theorem prop1_achievableDoF_eq_rank {N_T N_R n_T n_R L_T L_R : ℕ}
    {G : Matrix (Fin (3 * N_R)) (Fin (3 * N_T)) ℂ}
    {J_T : Matrix (Fin (3 * N_T)) (Fin n_T) ℂ}
    (lam_T : Fin n_T → ℝ)
    (V_T : Matrix (Fin n_T) (Fin L_T) ℂ)
    {E_R : Matrix (Fin (3 * N_R)) (Fin n_R) ℂ}
    (lam_R : Fin n_R → ℝ)
    (V_R : Matrix (Fin n_R) (Fin L_R) ℂ)
    {Gamma : Matrix (Fin n_R) (Fin n_T) ℂ}
    (hG : G = E_R * Gamma * J_Tᵀ)
    (hE : E_R.pinv * E_R = 1)
    (hJ : IsTransposeOrthonormalModes J_T) :
    achievableDoF (cmaEquivalentChannel G J_T lam_T V_T E_R lam_R V_R) =
      (V_R.pinv * (Matrix.diagonal (modalSignificanceVec lam_R))⁻¹ * Gamma *
        Matrix.diagonal (modalSignificanceVec lam_T) * V_T).rank := by
  rw [achievableDoF_eq_rank, prop1_cmaEquivalentChannel_eq lam_T V_T lam_R V_R hG hE hJ]

/-- Full-column-rank corollary of `prop1_modeCoupling_extract` assuming
`Function.Injective E_R.mulVec`. -/
theorem prop1_modeCoupling_extract_of_mulVec_injective {N_T N_R n_T n_R : ℕ}
    {G : Matrix (Fin (3 * N_R)) (Fin (3 * N_T)) ℂ}
    {J_T : Matrix (Fin (3 * N_T)) (Fin n_T) ℂ}
    {E_R : Matrix (Fin (3 * N_R)) (Fin n_R) ℂ}
    {Gamma : Matrix (Fin n_R) (Fin n_T) ℂ}
    (hG : G = E_R * Gamma * J_Tᵀ)
    (hE : Function.Injective E_R.mulVec)
    (hJ : IsTransposeOrthonormalModes J_T) :
    E_R.pinv * G * J_T = Gamma :=
  prop1_modeCoupling_extract hG (pinv_mul_self_of_mulVec_injective hE) hJ

/-- Full-column-rank corollary of `prop1_cmaEquivalentChannel_eq` assuming
`Function.Injective E_R.mulVec`. -/
theorem prop1_cmaEquivalentChannel_eq_of_mulVec_injective {N_T N_R n_T n_R L_T L_R : ℕ}
    {G : Matrix (Fin (3 * N_R)) (Fin (3 * N_T)) ℂ}
    {J_T : Matrix (Fin (3 * N_T)) (Fin n_T) ℂ}
    (lam_T : Fin n_T → ℝ)
    (V_T : Matrix (Fin n_T) (Fin L_T) ℂ)
    {E_R : Matrix (Fin (3 * N_R)) (Fin n_R) ℂ}
    (lam_R : Fin n_R → ℝ)
    (V_R : Matrix (Fin n_R) (Fin L_R) ℂ)
    {Gamma : Matrix (Fin n_R) (Fin n_T) ℂ}
    (hG : G = E_R * Gamma * J_Tᵀ)
    (hE : Function.Injective E_R.mulVec)
    (hJ : IsTransposeOrthonormalModes J_T) :
    cmaEquivalentChannel G J_T lam_T V_T E_R lam_R V_R =
      V_R.pinv * (Matrix.diagonal (modalSignificanceVec lam_R))⁻¹ * Gamma *
        Matrix.diagonal (modalSignificanceVec lam_T) * V_T :=
  prop1_cmaEquivalentChannel_eq lam_T V_T lam_R V_R hG
    (pinv_mul_self_of_mulVec_injective hE) hJ

/-- Full-column-rank corollary of `prop1_achievableDoF_eq_rank` assuming
`Function.Injective E_R.mulVec`. -/
theorem prop1_achievableDoF_eq_rank_of_mulVec_injective {N_T N_R n_T n_R L_T L_R : ℕ}
    {G : Matrix (Fin (3 * N_R)) (Fin (3 * N_T)) ℂ}
    {J_T : Matrix (Fin (3 * N_T)) (Fin n_T) ℂ}
    (lam_T : Fin n_T → ℝ)
    (V_T : Matrix (Fin n_T) (Fin L_T) ℂ)
    {E_R : Matrix (Fin (3 * N_R)) (Fin n_R) ℂ}
    (lam_R : Fin n_R → ℝ)
    (V_R : Matrix (Fin n_R) (Fin L_R) ℂ)
    {Gamma : Matrix (Fin n_R) (Fin n_T) ℂ}
    (hG : G = E_R * Gamma * J_Tᵀ)
    (hE : Function.Injective E_R.mulVec)
    (hJ : IsTransposeOrthonormalModes J_T) :
    achievableDoF (cmaEquivalentChannel G J_T lam_T V_T E_R lam_R V_R) =
      (V_R.pinv * (Matrix.diagonal (modalSignificanceVec lam_R))⁻¹ * Gamma *
        Matrix.diagonal (modalSignificanceVec lam_T) * V_T).rank :=
  prop1_achievableDoF_eq_rank lam_T V_T lam_R V_R hG
    (pinv_mul_self_of_mulVec_injective hE) hJ

/-! ### Remark 1 and Proposition 2: Upper and Lower Bounds on Achievable DoF -/

/-- **Remark 1**: unconditionally, the achievable degrees of freedom of the CMA-modeled MIMO
system are bounded above by `min(min L_T L_R, min n_T n_R)`, i.e., by the numbers of transmit
and receive ports and characteristic modes. -/
theorem remark1_achievableDoF_le_min {N_T N_R n_T n_R L_T L_R : ℕ}
    (G : Matrix (Fin (3 * N_R)) (Fin (3 * N_T)) ℂ)
    (J_T : Matrix (Fin (3 * N_T)) (Fin n_T) ℂ)
    (lam_T : Fin n_T → ℝ)
    (V_T : Matrix (Fin n_T) (Fin L_T) ℂ)
    (E_R : Matrix (Fin (3 * N_R)) (Fin n_R) ℂ)
    (lam_R : Fin n_R → ℝ)
    (V_R : Matrix (Fin n_R) (Fin L_R) ℂ) :
    achievableDoF (cmaEquivalentChannel G J_T lam_T V_T E_R lam_R V_R) ≤
      min (min L_T L_R) (min n_T n_R) := by
  set H_tilde := cmaEquivalentChannel G J_T lam_T V_T E_R lam_R V_R
  rw [achievableDoF_eq_rank]
  have hLR : H_tilde.rank ≤ L_R := Matrix.rank_le_height H_tilde
  have hLT : H_tilde.rank ≤ L_T := Matrix.rank_le_width H_tilde
  have hnR : H_tilde.rank ≤ n_R := by
    have hfact :
        H_tilde =
          V_R.pinv *
            ((Matrix.diagonal (modalSignificanceVec lam_R))⁻¹ * E_R.pinv * G *
              txMapping J_T lam_T V_T) := by
      simp only [H_tilde, cmaEquivalentChannel_def, rxMapping_def, Matrix.mul_assoc]
    rw [hfact]
    exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_le_width V_R.pinv)
  have hnT : H_tilde.rank ≤ n_T := by
    have hfact :
        H_tilde =
          (rxMapping E_R lam_R V_R * G * J_T *
            Matrix.diagonal (modalSignificanceVec lam_T)) * V_T := by
      simp only [H_tilde, cmaEquivalentChannel_def, txMapping_def, Matrix.mul_assoc]
    rw [hfact]
    exact le_trans (Matrix.rank_mul_le_right _ _) (Matrix.rank_le_height V_T)
  omega

/-- **Proposition 2 (Channel upper bound)**: unconditionally, the achievable degrees of freedom
of the CMA-modeled MIMO system cannot exceed the wireless channel degrees of freedom `DoF_G`. -/
theorem prop2_achievableDoF_le_channelDoF {N_T N_R n_T n_R L_T L_R : ℕ}
    (G : Matrix (Fin (3 * N_R)) (Fin (3 * N_T)) ℂ)
    (J_T : Matrix (Fin (3 * N_T)) (Fin n_T) ℂ)
    (lam_T : Fin n_T → ℝ)
    (V_T : Matrix (Fin n_T) (Fin L_T) ℂ)
    (E_R : Matrix (Fin (3 * N_R)) (Fin n_R) ℂ)
    (lam_R : Fin n_R → ℝ)
    (V_R : Matrix (Fin n_R) (Fin L_R) ℂ) :
    achievableDoF (cmaEquivalentChannel G J_T lam_T V_T E_R lam_R V_R) ≤ channelDoF G := by
  rw [achievableDoF_eq_rank, channelDoF_eq_rank, cmaEquivalentChannel_def]
  exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)

/-- **Proposition 2 (Frobenius–Sylvester lower bound, `ℕ` form)**: under the characteristic mode
decomposition `G = Ē_R * Γ * J̄_Tᵀ` with `Ē_R.pinv * Ē_R = 1` and `J̄_Tᵀ * J̄_T = 1`, one has
`rank(V_R) + rank(V_T) + rank(Γ) ≤ DoF_H + n_R + n_T`. -/
theorem prop2_achievableDoF_ge_rank_sub_nat {N_T N_R n_T n_R L_T L_R : ℕ}
    {G : Matrix (Fin (3 * N_R)) (Fin (3 * N_T)) ℂ}
    {J_T : Matrix (Fin (3 * N_T)) (Fin n_T) ℂ}
    (lam_T : Fin n_T → ℝ)
    (V_T : Matrix (Fin n_T) (Fin L_T) ℂ)
    {E_R : Matrix (Fin (3 * N_R)) (Fin n_R) ℂ}
    (lam_R : Fin n_R → ℝ)
    (V_R : Matrix (Fin n_R) (Fin L_R) ℂ)
    {Gamma : Matrix (Fin n_R) (Fin n_T) ℂ}
    (hG : G = E_R * Gamma * J_Tᵀ)
    (hE : E_R.pinv * E_R = 1)
    (hJ : IsTransposeOrthonormalModes J_T) :
    V_R.rank + V_T.rank + Gamma.rank ≤
      achievableDoF (cmaEquivalentChannel G J_T lam_T V_T E_R lam_R V_R) + n_R + n_T := by
  set D_R : Matrix (Fin n_R) (Fin n_R) ℂ :=
    (Matrix.diagonal (modalSignificanceVec lam_R))⁻¹
  set D_T : Matrix (Fin n_T) (Fin n_T) ℂ :=
    Matrix.diagonal (modalSignificanceVec lam_T)
  set A : Matrix (Fin L_R) (Fin n_R) ℂ := V_R.pinv * D_R
  set C : Matrix (Fin n_T) (Fin L_T) ℂ := D_T * V_T
  have hprop1 :
      achievableDoF (cmaEquivalentChannel G J_T lam_T V_T E_R lam_R V_R) =
        (A * Gamma * C).rank := by
    rw [prop1_achievableDoF_eq_rank lam_T V_T lam_R V_R hG hE hJ]
    simp only [A, C, D_R, D_T, Matrix.mul_assoc]
  have hfrob :
      (A * Gamma).rank + (Gamma * C).rank ≤ Gamma.rank + (A * Gamma * C).rank :=
    Matrix.rank_mul_add_rank_mul_le A Gamma C
  have hsylvR : A.rank + Gamma.rank ≤ n_R + (A * Gamma).rank := by
    simpa only [Fintype.card_fin] using Matrix.rank_add_rank_le_card_add_rank_mul A Gamma
  have hsylvT : Gamma.rank + C.rank ≤ n_T + (Gamma * C).rank := by
    simpa only [Fintype.card_fin] using Matrix.rank_add_rank_le_card_add_rank_mul Gamma C
  have hmulR : D_R * Matrix.diagonal (modalSignificanceVec lam_R) = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_det_diagonal_modalSignificanceVec lam_R)
  have hdetR_mul : D_R.det * (Matrix.diagonal (modalSignificanceVec lam_R)).det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det hmulR
  have hdetR : IsUnit D_R.det := IsUnit.of_mul_eq_one _ hdetR_mul
  have hdetT : IsUnit D_T.det := isUnit_det_diagonal_modalSignificanceVec lam_T
  have hrankA : A.rank = V_R.rank := by
    rw [show A = V_R.pinv * D_R from rfl,
      Matrix.rank_mul_eq_left_of_isUnit_det D_R V_R.pinv hdetR, Matrix.rank_pinv]
  have hrankC : C.rank = V_T.rank :=
    Matrix.rank_mul_eq_right_of_isUnit_det D_T V_T hdetT
  rw [hprop1]
  rw [hrankA] at hsylvR
  rw [hrankC] at hsylvT
  omega

/-- **Proposition 2 (Frobenius–Sylvester lower bound, signed `ℤ` form)**: under the characteristic
mode decomposition `G = Ē_R * Γ * J̄_Tᵀ` with `Ē_R.pinv * Ē_R = 1` and `J̄_Tᵀ * J̄_T = 1`,
`(rank(V_R) : ℤ) + rank(V_T) + rank(Γ) - n_R - n_T ≤ DoF_H`. -/
theorem prop2_achievableDoF_ge_rank_sub {N_T N_R n_T n_R L_T L_R : ℕ}
    {G : Matrix (Fin (3 * N_R)) (Fin (3 * N_T)) ℂ}
    {J_T : Matrix (Fin (3 * N_T)) (Fin n_T) ℂ}
    (lam_T : Fin n_T → ℝ)
    (V_T : Matrix (Fin n_T) (Fin L_T) ℂ)
    {E_R : Matrix (Fin (3 * N_R)) (Fin n_R) ℂ}
    (lam_R : Fin n_R → ℝ)
    (V_R : Matrix (Fin n_R) (Fin L_R) ℂ)
    {Gamma : Matrix (Fin n_R) (Fin n_T) ℂ}
    (hG : G = E_R * Gamma * J_Tᵀ)
    (hE : E_R.pinv * E_R = 1)
    (hJ : IsTransposeOrthonormalModes J_T) :
    (V_R.rank : ℤ) + (V_T.rank : ℤ) + (Gamma.rank : ℤ) - (n_R : ℤ) - (n_T : ℤ) ≤
      (achievableDoF (cmaEquivalentChannel G J_T lam_T V_T E_R lam_R V_R) : ℤ) := by
  have hnat := prop2_achievableDoF_ge_rank_sub_nat lam_T V_T lam_R V_R hG hE hJ
  omega

/-- Full-column-rank corollary of `prop2_achievableDoF_ge_rank_sub` assuming
`Function.Injective E_R.mulVec`. -/
theorem prop2_achievableDoF_ge_rank_sub_of_mulVec_injective {N_T N_R n_T n_R L_T L_R : ℕ}
    {G : Matrix (Fin (3 * N_R)) (Fin (3 * N_T)) ℂ}
    {J_T : Matrix (Fin (3 * N_T)) (Fin n_T) ℂ}
    (lam_T : Fin n_T → ℝ)
    (V_T : Matrix (Fin n_T) (Fin L_T) ℂ)
    {E_R : Matrix (Fin (3 * N_R)) (Fin n_R) ℂ}
    (lam_R : Fin n_R → ℝ)
    (V_R : Matrix (Fin n_R) (Fin L_R) ℂ)
    {Gamma : Matrix (Fin n_R) (Fin n_T) ℂ}
    (hG : G = E_R * Gamma * J_Tᵀ)
    (hE : Function.Injective E_R.mulVec)
    (hJ : IsTransposeOrthonormalModes J_T) :
    (V_R.rank : ℤ) + (V_T.rank : ℤ) + (Gamma.rank : ℤ) - (n_R : ℤ) - (n_T : ℤ) ≤
      (achievableDoF (cmaEquivalentChannel G J_T lam_T V_T E_R lam_R V_R) : ℤ) :=
  prop2_achievableDoF_ge_rank_sub lam_T V_T lam_R V_R hG
    (pinv_mul_self_of_mulVec_injective hE) hJ

/-! ### Non-Vacuity: Explicit Non-Degenerate 2-Port, 2-Mode CMA MIMO System -/

/-- Explicit non-degenerate 2-port, 2-mode CMA MIMO system (`N_T = 1`, `N_R = 1`, `n_T = 2`,
`n_R = 2`, `L_T = 2`, `L_R = 2`) with distinct eigenvalues `λ_T = ![0, 1]`, `λ_R = ![0, 2]`,
impedance matrices `R_T = R_R = 1`, `X_T = diag(0, 1, 0)`, `X_R = diag(0, 2, 0)` satisfying
`IsCharacteristicMode`, orthonormal mode matrices `J̄_T`, `Ē_R`, full-rank excitation matrices
`V_T`, `V_R`, and rank-2 mode coupling `Γ`, jointly satisfying all hypotheses of Propositions 1
and 2 with `DoF_H = 2` and `DoF_G = 2`. -/
theorem nonvacuity_cmaDoFSystem :
    let R_T : Matrix (Fin (3 * 1)) (Fin (3 * 1)) ℂ := 1
    let X_T : Matrix (Fin (3 * 1)) (Fin (3 * 1)) ℂ := Matrix.diagonal ![0, 1, 0]
    let R_R : Matrix (Fin (3 * 1)) (Fin (3 * 1)) ℂ := 1
    let X_R : Matrix (Fin (3 * 1)) (Fin (3 * 1)) ℂ := Matrix.diagonal ![0, 2, 0]
    let J_T : Matrix (Fin (3 * 1)) (Fin 2) ℂ :=
      Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
    let E_R : Matrix (Fin (3 * 1)) (Fin 2) ℂ :=
      Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
    let lam_T : Fin 2 → ℝ := ![0, 1]
    let lam_R : Fin 2 → ℝ := ![0, 2]
    let V_T : Matrix (Fin 2) (Fin 2) ℂ := 1
    let V_R : Matrix (Fin 2) (Fin 2) ℂ := 1
    let Gamma : Matrix (Fin 2) (Fin 2) ℂ := 1
    let G : Matrix (Fin (3 * 1)) (Fin (3 * 1)) ℂ := E_R * Gamma * J_Tᵀ
    (∀ i : Fin 2, IsCharacteristicMode R_T X_T (lam_T i) (fun k ↦ J_T k i)) ∧
      (∀ i : Fin 2, IsCharacteristicMode R_R X_R (lam_R i) (fun k ↦ E_R k i)) ∧
      IsTransposeOrthonormalModes J_T ∧
      Function.Injective E_R.mulVec ∧
      E_R.pinv * E_R = 1 ∧
      V_T.rank = 2 ∧
      V_R.rank = 2 ∧
      Gamma.rank = 2 ∧
      achievableDoF (cmaEquivalentChannel G J_T lam_T V_T E_R lam_R V_R) = 2 ∧
      channelDoF G = 2 := by
  intro R_T X_T R_R X_R J_T E_R lam_T lam_R V_T V_R Gamma G
  have hmodeT : ∀ i : Fin 2, IsCharacteristicMode R_T X_T (lam_T i) (fun k ↦ J_T k i) := by
    intro i
    rw [isCharacteristicMode_iff]
    ext k
    fin_cases i <;> fin_cases k <;>
      simp [R_T, X_T, J_T, lam_T, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hmodeR : ∀ i : Fin 2, IsCharacteristicMode R_R X_R (lam_R i) (fun k ↦ E_R k i) := by
    intro i
    rw [isCharacteristicMode_iff]
    ext k
    fin_cases i <;> fin_cases k <;>
      simp [R_R, X_R, E_R, lam_R, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hJ : IsTransposeOrthonormalModes J_T := by
    rw [isTransposeOrthonormalModes_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J_T, Matrix.mul_apply, Fin.sum_univ_three]
  have hE_inj : Function.Injective E_R.mulVec := by
    intro x y hxy
    ext i
    fin_cases i
    · have h0 := congrFun hxy 0
      simpa [E_R, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    · have h1 := congrFun hxy 1
      simpa [E_R, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
  have hE_pinv : E_R.pinv * E_R = 1 := pinv_mul_self_of_mulVec_injective hE_inj
  have hVT : V_T.rank = 2 := by simp [V_T]
  have hVR : V_R.rank = 2 := by simp [V_R]
  have hGamma : Gamma.rank = 2 := by simp [Gamma]
  have hDoFH : achievableDoF (cmaEquivalentChannel G J_T lam_T V_T E_R lam_R V_R) = 2 := by
    rw [prop1_achievableDoF_eq_rank lam_T V_T lam_R V_R rfl hE_pinv hJ]
    have hVR_pinv : V_R.pinv = 1 := by simp [V_R]
    rw [hVR_pinv]
    simp only [Gamma, V_T, Matrix.one_mul, Matrix.mul_one]
    have hdetT : IsUnit (Matrix.diagonal (modalSignificanceVec lam_T)).det :=
      isUnit_det_diagonal_modalSignificanceVec lam_T
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hdetT]
    have hmulR :
        (Matrix.diagonal (modalSignificanceVec lam_R))⁻¹ *
          Matrix.diagonal (modalSignificanceVec lam_R) = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_det_diagonal_modalSignificanceVec lam_R)
    have hrank_inv :
        (Matrix.diagonal (modalSignificanceVec lam_R))⁻¹.rank =
          (1 : Matrix (Fin 2) (Fin 2) ℂ).rank := by
      rw [← Matrix.rank_mul_eq_left_of_isUnit_det
        (Matrix.diagonal (modalSignificanceVec lam_R))
        (Matrix.diagonal (modalSignificanceVec lam_R))⁻¹
        (isUnit_det_diagonal_modalSignificanceVec lam_R), hmulR]
    rw [hrank_inv]
    simp
  have hDoFG : channelDoF G = 2 := by
    rw [channelDoF_eq_rank]
    refine le_antisymm ?_ ?_
    · calc
        G.rank = (E_R * Gamma * J_Tᵀ).rank := rfl
        _ ≤ (E_R * Gamma).rank := Matrix.rank_mul_le_left _ _
        _ ≤ Gamma.rank := Matrix.rank_mul_le_right _ _
        _ = 2 := hGamma
    · have hextract : E_R.pinv * G * J_T = Gamma :=
        prop1_modeCoupling_extract rfl hE_pinv hJ
      calc
        2 = Gamma.rank := hGamma.symm
        _ = (E_R.pinv * G * J_T).rank := by rw [hextract]
        _ ≤ (E_R.pinv * G).rank := Matrix.rank_mul_le_left _ _
        _ ≤ G.rank := Matrix.rank_mul_le_right _ _
  exact ⟨hmodeT, hmodeR, hJ, hE_inj, hE_pinv, hVT, hVR, hGamma, hDoFH, hDoFG⟩

end Papers.arxiv_2601_10576
