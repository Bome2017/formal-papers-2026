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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# CMA-Based MIMO System Model

This module formalizes the Characteristic Mode Analysis (CMA) transmit and receive antenna
models, the free-space dyadic Green's function channel model, the end-to-end CMA-modeled MIMO
signal equation, and Lemma 1 (the receive modal superposition coefficient formula) from Section II
and Appendix A of `arXiv:2601.10576v1`.

## Main declarations

- `IsCharacteristicMode`: weighted characteristic mode eigenvalue equation
  `X_T *ᵥ j = λ • (R_T *ᵥ j)`.
- `IsTransposeOrthonormalModes`: characteristic mode normalization and orthogonality `Jᵀ * J = 1`.
- `modalSignificance`, `modalSignificanceVec`: modal significance coefficient `1 / (1 + I * λ)` and
  its magnitude properties (`0 < ‖m‖ ≤ 1`, `‖m‖ = 1 ↔ λ = 0`, invertibility of `diagonal m`).
- `dyadicGreenTensor`: free-space line-of-sight dyadic Green's tensor on `EuclideanSpace ℝ (Fin 3)`,
  with symmetry and reciprocity theorems.
- `txMapping`, `rxMapping`, `cmaEquivalentChannel`, `cmaSignalModel`: CMA transmit mapping,
  receive mapping, equivalent channel matrix `H̃`, and full MIMO input-output signal relation.
- `lemma1_rxSuperpositionCoeff`, `lemma1_rxSuperpositionCoeff_pinv`: derivation of the receive
  modal superposition vector `β_R` via orthogonal projection and Moore–Penrose pseudoinverse.
- `eq12_counterexample`: concrete counterexample demonstrating the extraneous left factor `E_R` in
  display equation (12) relative to Appendix A equation (24).

## Source correspondence

- Section II-B (`\label{sec::sys_mod}`, Eqs. (2)–(7)): `IsCharacteristicMode`,
  `IsTransposeOrthonormalModes`, `isTransposeOrthonormalModes_iff_dotProduct`,
  `modalSignificance`, `modalSignificanceVec`, `txMapping`, `txMapping_mulVec_apply`.
- Section II-C (Eqs. (8)–(10)):
  `wavenumber`, `dyadicTransverseProj`, `dyadicNearFieldProj`, `dyadicGreenTensor`,
  `dyadicGreenTensor_transpose`, `dyadicGreenTensor_symm`.
- Section II-D & Appendix A: `rxMapping`, `cmaEquivalentChannel`,
  `cmaSignalModel`, `rxFieldExpansion_apply`, `lemma1_rxOrthogonalProjection`,
  `lemma1_rxSuperpositionCoeff`, `lemma1_rxSuperpositionCoeff_pinv`,
  `rxMapping_mulVec_of_modalExcitation`.
- Section V-A (modal significance magnitude bounds): `norm_modalSignificance`,
  `norm_modalSignificance_pos`, `norm_modalSignificance_le_one`,
  `norm_modalSignificance_eq_one_iff`.

## Formalization Notes

- Display equation (12) in Section II-D prints an extraneous left factor
  `\overline{\mathbf{E}}_R` between `\mathrm{diag}\{\bm{m}_R\}^{-1}` and
  `(\overline{\mathbf{E}}_R^H \overline{\mathbf{E}}_R)^{-1}\overline{\mathbf{E}}_R^H\bm{e}_R`,
  which is dimensionally conformable only when `3 * N_R = n_R` and false even then; Appendix A
  equation (24) gives the exact formula formalized in `lemma1_rxSuperpositionCoeff`, and
  `eq12_counterexample` refutes the unedited expression from equation (12).
-/

public section

namespace Papers.arxiv_2601_10576

open Matrix
open scoped ComplexOrder

/-! ### Characteristic modes and modal significance -/

/-- The weighted characteristic mode eigenvalue equation `X_mat *ᵥ j = λ • (R_mat *ᵥ j)`
relating the stored-field reactance matrix `X_mat` and radiated-field resistance matrix `R_mat`
(Eq. (2)). -/
def IsCharacteristicMode {M : ℕ} (R_mat X_mat : Matrix (Fin M) (Fin M) ℂ)
    (lam : ℝ) (j : Fin M → ℂ) : Prop :=
  X_mat *ᵥ j = (lam : ℂ) • (R_mat *ᵥ j)

/-- Definitional characterization of `IsCharacteristicMode`. -/
@[simp, grind =]
theorem isCharacteristicMode_iff {M : ℕ} (R_mat X_mat : Matrix (Fin M) (Fin M) ℂ)
    (lam : ℝ) (j : Fin M → ℂ) :
    IsCharacteristicMode R_mat X_mat lam j ↔ X_mat *ᵥ j = (lam : ℂ) • (R_mat *ᵥ j) :=
  Iff.rfl

/-- Transpose orthonormality `Jᵀ * J = 1` of normalized characteristic mode current columns
(Eqs. (3) and (26)). -/
def IsTransposeOrthonormalModes {M n : ℕ} (J : Matrix (Fin M) (Fin n) ℂ) : Prop :=
  Jᵀ * J = 1

/-- Definitional characterization of `IsTransposeOrthonormalModes`. -/
@[simp, grind =]
theorem isTransposeOrthonormalModes_iff {M n : ℕ} (J : Matrix (Fin M) (Fin n) ℂ) :
    IsTransposeOrthonormalModes J ↔ Jᵀ * J = 1 :=
  Iff.rfl

/-- Columnwise dot-product form `j_lᵀ j_i = δ_{l,i}` of `IsTransposeOrthonormalModes`
(Eq. (3)). -/
theorem isTransposeOrthonormalModes_iff_dotProduct {M n : ℕ} (J : Matrix (Fin M) (Fin n) ℂ) :
    IsTransposeOrthonormalModes J ↔
      ∀ l i : Fin n, (fun k ↦ J k l) ⬝ᵥ (fun k ↦ J k i) = if l = i then 1 else 0 := by
  rw [isTransposeOrthonormalModes_iff]
  constructor
  · intro h l i
    have hli := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ ↦ A l i) h
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, dotProduct] using hli
  · intro h
    ext l i
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, dotProduct] using h l i

/-- The complex modal significance coefficient `m_i = 1 / (1 + j λ_i)` associated with a real
characteristic eigenvalue `λ_i` (Eq. (6)). -/
noncomputable def modalSignificance (lam : ℝ) : ℂ :=
  1 / (1 + Complex.I * (lam : ℂ))

/-- Definitional unfolding of `modalSignificance`. -/
theorem modalSignificance_def (lam : ℝ) :
    modalSignificance lam = 1 / (1 + Complex.I * (lam : ℂ)) := by
  rfl

/-- Vector of modal significance coefficients `i ↦ 1 / (1 + j λ_i)` for `n` characteristic
modes. -/
noncomputable def modalSignificanceVec {n : ℕ} (lam : Fin n → ℝ) : Fin n → ℂ :=
  fun i ↦ modalSignificance (lam i)

/-- Entrywise evaluation of `modalSignificanceVec`. -/
@[simp, grind =]
theorem modalSignificanceVec_apply {n : ℕ} (lam : Fin n → ℝ) (i : Fin n) :
    modalSignificanceVec lam i = modalSignificance (lam i) := by
  rfl

/-- For every real eigenvalue `λ`, `1 + I * λ` has real part `1` and is therefore nonzero. -/
theorem one_add_I_mul_ofReal_ne_zero (lam : ℝ) : 1 + Complex.I * (lam : ℂ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp at hre

/-- Every modal significance coefficient `1 / (1 + I * λ)` with `λ : ℝ` is nonzero. -/
theorem modalSignificance_ne_zero (lam : ℝ) : modalSignificance lam ≠ 0 := by
  rw [modalSignificance_def, one_div]
  exact inv_ne_zero (one_add_I_mul_ofReal_ne_zero lam)

/-- The diagonal matrix `diagonal (modalSignificanceVec lam)` has nonzero determinant and is
therefore invertible for every real eigenvalue vector `lam`. -/
theorem isUnit_det_diagonal_modalSignificanceVec {n : ℕ} (lam : Fin n → ℝ) :
    IsUnit (Matrix.diagonal (modalSignificanceVec lam)).det := by
  rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro i _
  exact modalSignificance_ne_zero (lam i)

/-- The norm-squared of `1 + I * λ` for real `λ` equals `1 + λ ^ 2`. -/
private theorem normSq_one_add_I_mul_ofReal (lam : ℝ) :
    Complex.normSq (1 + Complex.I * (lam : ℂ)) = 1 + lam ^ 2 := by
  rw [Complex.normSq_apply]
  simp [sq]

/-- The magnitude of the modal significance coefficient is `|m(λ)| = 1 / √(1 + λ²)`
(Section V-A). -/
theorem norm_modalSignificance (lam : ℝ) :
    ‖modalSignificance lam‖ = 1 / Real.sqrt (1 + lam ^ 2) := by
  rw [modalSignificance_def, one_div, norm_inv, Complex.norm_def,
    normSq_one_add_I_mul_ofReal, one_div]

/-- The magnitude of every modal significance coefficient is strictly positive. -/
theorem norm_modalSignificance_pos (lam : ℝ) : 0 < ‖modalSignificance lam‖ := by
  rw [norm_modalSignificance, one_div, inv_pos]
  exact Real.sqrt_pos.mpr (by positivity)

/-- The magnitude of every modal significance coefficient is bounded above by `1`. -/
theorem norm_modalSignificance_le_one (lam : ℝ) : ‖modalSignificance lam‖ ≤ 1 := by
  rw [norm_modalSignificance, div_le_one (Real.sqrt_pos.mpr (by positivity))]
  exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg lam])

/-- A characteristic mode attains unit modal significance `‖m(λ)‖ = 1` if and only if it is
resonant (`λ = 0`). -/
theorem norm_modalSignificance_eq_one_iff (lam : ℝ) :
    ‖modalSignificance lam‖ = 1 ↔ lam = 0 := by
  rw [norm_modalSignificance, div_eq_one_iff_eq (Real.sqrt_ne_zero'.mpr (by positivity)),
    eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity) zero_le_one]
  constructor
  · intro h
    have hsq : lam ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hsq
  · intro h
    subst h
    norm_num

/-! ### Free-space dyadic Green's function -/

/-- Free-space wavenumber `k₀ = 2π / λ` for wavelength `λ` (Eq. (9)). -/
noncomputable def wavenumber (wavelength : ℝ) : ℝ :=
  2 * Real.pi / wavelength

/-- Definitional unfolding of `wavenumber`. -/
theorem wavenumber_def (wavelength : ℝ) : wavenumber wavelength = 2 * Real.pi / wavelength := by
  rfl

/-- Transverse dyadic operator `I₃ - d̂ d̂ᵀ` for a unit direction vector
`d̂ : EuclideanSpace ℝ (Fin 3)` (Eq. (9)). -/
def dyadicTransverseProj (u : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℂ :=
  1 - Matrix.of fun i j ↦ ((u i * u j : ℝ) : ℂ)

/-- Near-field dyadic operator `I₃ - 3 d̂ d̂ᵀ` for a unit direction vector
`d̂ : EuclideanSpace ℝ (Fin 3)` (Eq. (9)). -/
def dyadicNearFieldProj (u : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℂ :=
  1 - (3 : ℂ) • Matrix.of fun i j ↦ ((u i * u j : ℝ) : ℂ)

/-- Entrywise evaluation of `dyadicTransverseProj`. -/
@[simp, grind =]
theorem dyadicTransverseProj_apply (u : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    dyadicTransverseProj u i j = (if i = j then 1 else 0) - ((u i * u j : ℝ) : ℂ) := by
  simp [dyadicTransverseProj, Matrix.one_apply]

/-- Entrywise evaluation of `dyadicNearFieldProj`. -/
@[simp, grind =]
theorem dyadicNearFieldProj_apply (u : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    dyadicNearFieldProj u i j = (if i = j then 1 else 0) - (3 : ℂ) * ((u i * u j : ℝ) : ℂ) := by
  simp [dyadicNearFieldProj, Matrix.one_apply]

/-- The transverse dyadic operator is symmetric: `(I₃ - u uᵀ)ᵀ = I₃ - u uᵀ`. -/
theorem dyadicTransverseProj_transpose (u : EuclideanSpace ℝ (Fin 3)) :
    (dyadicTransverseProj u)ᵀ = dyadicTransverseProj u := by
  ext i j
  simp [mul_comm, eq_comm]

/-- The near-field dyadic operator is symmetric: `(I₃ - 3 u uᵀ)ᵀ = I₃ - 3 u uᵀ`. -/
theorem dyadicNearFieldProj_transpose (u : EuclideanSpace ℝ (Fin 3)) :
    (dyadicNearFieldProj u)ᵀ = dyadicNearFieldProj u := by
  ext i j
  simp [mul_comm, eq_comm]

/-- Negating the direction vector leaves `dyadicTransverseProj` invariant. -/
theorem dyadicTransverseProj_neg (u : EuclideanSpace ℝ (Fin 3)) :
    dyadicTransverseProj (-u) = dyadicTransverseProj u := by
  ext i j
  simp

/-- Negating the direction vector leaves `dyadicNearFieldProj` invariant. -/
theorem dyadicNearFieldProj_neg (u : EuclideanSpace ℝ (Fin 3)) :
    dyadicNearFieldProj (-u) = dyadicNearFieldProj u := by
  ext i j
  simp

/-- Any unit vector `u : EuclideanSpace ℝ (Fin 3)` (`‖u‖ = 1`) lies in the kernel of the
transverse dyadic projector `I₃ - u uᵀ`. -/
theorem dyadicTransverseProj_mulVec_self {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    dyadicTransverseProj u *ᵥ (fun i ↦ (u i : ℂ)) = 0 := by
  have hu_sq : ∑ j : Fin 3, u j ^ 2 = 1 := by
    have hnorm := EuclideanSpace.norm_eq u
    rw [hu] at hnorm
    have hsq := congrArg (· ^ 2) hnorm
    have hnonneg : 0 ≤ ∑ j : Fin 3, ‖u j‖ ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    rw [one_pow, Real.sq_sqrt hnonneg] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq.symm
  ext i
  simp only [Matrix.mulVec, dotProduct, dyadicTransverseProj_apply, sub_mul, ite_mul, one_mul,
    zero_mul, Finset.sum_sub_distrib, Pi.zero_apply]
  have hdiag : (∑ j : Fin 3, if i = j then (u j : ℂ) else 0) = (u i : ℂ) := by
    simp
  have hsum : (∑ j : Fin 3, ((u i * u j : ℝ) : ℂ) * (u j : ℂ)) = (u i : ℂ) := by
    have h1 : ∀ j : Fin 3, ((u i * u j : ℝ) : ℂ) * (u j : ℂ) = (u i : ℂ) * ((u j ^ 2 : ℝ) : ℂ) := by
      intro j
      push_cast
      ring
    simp_rw [h1, ← Finset.mul_sum]
    have h2 : (∑ j : Fin 3, ((u j ^ 2 : ℝ) : ℂ)) = ((∑ j : Fin 3, u j ^ 2 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [h2, hu_sq, Complex.ofReal_one, mul_one]
  rw [hdiag, hsum, sub_self]

/-- Free-space line-of-sight dyadic Green's tensor `Ḡ̄(r, r')` on `EuclideanSpace ℝ (Fin 3)` with
free-space impedance `η` and wavelength `λ` (Eq. (9)), returning `0` on the singular diagonal
`r = r'` or degenerate `λ = 0`. -/
noncomputable def dyadicGreenTensor (eta wavelength : ℝ)
    (r r' : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℂ :=
  let d := dist r r'
  if d = 0 ∨ wavelength = 0 then 0
  else
    let u : EuclideanSpace ℝ (Fin 3) := d⁻¹ • (r - r')
    let k0 := wavenumber wavelength
    let prefactor : ℂ :=
      -(Complex.I * (eta : ℂ) * Complex.exp (-Complex.I * ((k0 * d : ℝ) : ℂ))) /
        ((2 * wavelength * d : ℝ) : ℂ)
    let c1 : ℂ := (Complex.I * (wavelength : ℂ)) / ((2 * Real.pi * d : ℝ) : ℂ)
    let c2 : ℂ := ((wavelength ^ 2 / (2 * Real.pi * d) ^ 2 : ℝ) : ℂ)
    prefactor • (dyadicTransverseProj u + c1 • dyadicNearFieldProj u - c2 • dyadicNearFieldProj u)

/-- Definitional unfolding of `dyadicGreenTensor`. -/
theorem dyadicGreenTensor_def (eta wavelength : ℝ) (r r' : EuclideanSpace ℝ (Fin 3)) :
    dyadicGreenTensor eta wavelength r r' =
      let d := dist r r'
      if d = 0 ∨ wavelength = 0 then 0
      else
        let u : EuclideanSpace ℝ (Fin 3) := d⁻¹ • (r - r')
        let k0 := wavenumber wavelength
        let prefactor : ℂ :=
          -(Complex.I * (eta : ℂ) * Complex.exp (-Complex.I * ((k0 * d : ℝ) : ℂ))) /
            ((2 * wavelength * d : ℝ) : ℂ)
        let c1 : ℂ := (Complex.I * (wavelength : ℂ)) / ((2 * Real.pi * d : ℝ) : ℂ)
        let c2 : ℂ := ((wavelength ^ 2 / (2 * Real.pi * d) ^ 2 : ℝ) : ℂ)
        prefactor •
          (dyadicTransverseProj u + c1 • dyadicNearFieldProj u - c2 • dyadicNearFieldProj u) := by
  rfl

/-- The free-space dyadic Green's tensor is matrix-symmetric: `Ḡ̄(r, r')ᵀ = Ḡ̄(r, r')`. -/
theorem dyadicGreenTensor_transpose (eta wavelength : ℝ)
    (r r' : EuclideanSpace ℝ (Fin 3)) :
    (dyadicGreenTensor eta wavelength r r')ᵀ = dyadicGreenTensor eta wavelength r r' := by
  dsimp only [dyadicGreenTensor]
  split_ifs with h
  · simp
  · simp only [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_add,
      dyadicTransverseProj_transpose, dyadicNearFieldProj_transpose]

/-- Electromagnetic reciprocity of the free-space dyadic Green's tensor:
`Ḡ̄(r', r) = Ḡ̄(r, r')`. -/
theorem dyadicGreenTensor_symm (eta wavelength : ℝ)
    (r r' : EuclideanSpace ℝ (Fin 3)) :
    dyadicGreenTensor eta wavelength r' r = dyadicGreenTensor eta wavelength r r' := by
  dsimp only [dyadicGreenTensor]
  have hd : dist r' r = dist r r' := dist_comm r' r
  simp only [hd]
  split_ifs with h
  · rfl
  · have hu : (dist r r')⁻¹ • (r' - r) = -((dist r r')⁻¹ • (r - r')) := by
      rw [← smul_neg, neg_sub]
    rw [hu, dyadicTransverseProj_neg, dyadicNearFieldProj_neg]

/-! ### CMA transmit mapping, receive mapping, and MIMO signal model -/

/-- CMA transmit mapping matrix `U_T = J̄_T * diagonal (m_T) * V_T` transforming input port
signals `s_T` into surface current `j_T = U_T *ᵥ s_T` (Eq. (7)). -/
noncomputable def txMapping {N_T n_T L_T : ℕ}
    (J_T : Matrix (Fin (3 * N_T)) (Fin n_T) ℂ)
    (lam_T : Fin n_T → ℝ)
    (V_T : Matrix (Fin n_T) (Fin L_T) ℂ) :
    Matrix (Fin (3 * N_T)) (Fin L_T) ℂ :=
  J_T * Matrix.diagonal (modalSignificanceVec lam_T) * V_T

/-- Definitional unfolding of `txMapping`. -/
theorem txMapping_def {N_T n_T L_T : ℕ}
    (J_T : Matrix (Fin (3 * N_T)) (Fin n_T) ℂ)
    (lam_T : Fin n_T → ℝ)
    (V_T : Matrix (Fin n_T) (Fin L_T) ℂ) :
    txMapping J_T lam_T V_T = J_T * Matrix.diagonal (modalSignificanceVec lam_T) * V_T := by
  rfl

/-- Expansion of the transmitted surface current `j_T = txMapping J_T lam_T V_T *ᵥ s_T` as the
double sum `∑ i, ∑ l, m_{T,i} V_{T,i,l} s_{T,l} j_{T,i,k}` (Eqs. (4), (5), and (7)). -/
theorem txMapping_mulVec_apply {N_T n_T L_T : ℕ}
    (J_T : Matrix (Fin (3 * N_T)) (Fin n_T) ℂ)
    (lam_T : Fin n_T → ℝ)
    (V_T : Matrix (Fin n_T) (Fin L_T) ℂ)
    (s_T : Fin L_T → ℂ) (k : Fin (3 * N_T)) :
    (txMapping J_T lam_T V_T *ᵥ s_T) k =
      ∑ i : Fin n_T, ∑ l : Fin L_T,
        modalSignificance (lam_T i) * V_T i l * s_T l * J_T k i := by
  rw [txMapping_def, Matrix.mulVec, dotProduct]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [modalSignificanceVec_apply]
  ring

/-- CMA receive mapping matrix `U_R = V_R.pinv * (diagonal (m_R))⁻¹ * Ē_R.pinv` transforming
impinged electric field `e_R` into output port signals (Eq. (14)). -/
noncomputable def rxMapping {N_R n_R L_R : ℕ}
    (E_R : Matrix (Fin (3 * N_R)) (Fin n_R) ℂ)
    (lam_R : Fin n_R → ℝ)
    (V_R : Matrix (Fin n_R) (Fin L_R) ℂ) :
    Matrix (Fin L_R) (Fin (3 * N_R)) ℂ :=
  V_R.pinv * (Matrix.diagonal (modalSignificanceVec lam_R))⁻¹ * E_R.pinv

/-- Definitional unfolding of `rxMapping`. -/
theorem rxMapping_def {N_R n_R L_R : ℕ}
    (E_R : Matrix (Fin (3 * N_R)) (Fin n_R) ℂ)
    (lam_R : Fin n_R → ℝ)
    (V_R : Matrix (Fin n_R) (Fin L_R) ℂ) :
    rxMapping E_R lam_R V_R =
      V_R.pinv * (Matrix.diagonal (modalSignificanceVec lam_R))⁻¹ * E_R.pinv := by
  rfl

/-- Equivalent MIMO channel matrix `H̃ = U_R * G * U_T` coupling transmit and receive ports
through the CMA antenna models and discrete channel `G` (Eqs. (15) and (19)). -/
noncomputable def cmaEquivalentChannel {N_T N_R n_T n_R L_T L_R : ℕ}
    (G : Matrix (Fin (3 * N_R)) (Fin (3 * N_T)) ℂ)
    (J_T : Matrix (Fin (3 * N_T)) (Fin n_T) ℂ)
    (lam_T : Fin n_T → ℝ)
    (V_T : Matrix (Fin n_T) (Fin L_T) ℂ)
    (E_R : Matrix (Fin (3 * N_R)) (Fin n_R) ℂ)
    (lam_R : Fin n_R → ℝ)
    (V_R : Matrix (Fin n_R) (Fin L_R) ℂ) :
    Matrix (Fin L_R) (Fin L_T) ℂ :=
  rxMapping E_R lam_R V_R * G * txMapping J_T lam_T V_T

/-- Definitional unfolding of `cmaEquivalentChannel`. -/
theorem cmaEquivalentChannel_def {N_T N_R n_T n_R L_T L_R : ℕ}
    (G : Matrix (Fin (3 * N_R)) (Fin (3 * N_T)) ℂ)
    (J_T : Matrix (Fin (3 * N_T)) (Fin n_T) ℂ)
    (lam_T : Fin n_T → ℝ)
    (V_T : Matrix (Fin n_T) (Fin L_T) ℂ)
    (E_R : Matrix (Fin (3 * N_R)) (Fin n_R) ℂ)
    (lam_R : Fin n_R → ℝ)
    (V_R : Matrix (Fin n_R) (Fin L_R) ℂ) :
    cmaEquivalentChannel G J_T lam_T V_T E_R lam_R V_R =
      rxMapping E_R lam_R V_R * G * txMapping J_T lam_T V_T := by
  rfl

/-- End-to-end CMA-modeled MIMO input-output signal model `s_R = H̃ *ᵥ s_T + n`
(Eqs. (1) and (15)). -/
noncomputable def cmaSignalModel {N_T N_R n_T n_R L_T L_R : ℕ}
    (G : Matrix (Fin (3 * N_R)) (Fin (3 * N_T)) ℂ)
    (J_T : Matrix (Fin (3 * N_T)) (Fin n_T) ℂ)
    (lam_T : Fin n_T → ℝ)
    (V_T : Matrix (Fin n_T) (Fin L_T) ℂ)
    (E_R : Matrix (Fin (3 * N_R)) (Fin n_R) ℂ)
    (lam_R : Fin n_R → ℝ)
    (V_R : Matrix (Fin n_R) (Fin L_R) ℂ)
    (s_T : Fin L_T → ℂ) (n : Fin L_R → ℂ) :
    Fin L_R → ℂ :=
  cmaEquivalentChannel G J_T lam_T V_T E_R lam_R V_R *ᵥ s_T + n

/-- Definitional unfolding of `cmaSignalModel`. -/
theorem cmaSignalModel_def {N_T N_R n_T n_R L_T L_R : ℕ}
    (G : Matrix (Fin (3 * N_R)) (Fin (3 * N_T)) ℂ)
    (J_T : Matrix (Fin (3 * N_T)) (Fin n_T) ℂ)
    (lam_T : Fin n_T → ℝ)
    (V_T : Matrix (Fin n_T) (Fin L_T) ℂ)
    (E_R : Matrix (Fin (3 * N_R)) (Fin n_R) ℂ)
    (lam_R : Fin n_R → ℝ)
    (V_R : Matrix (Fin n_R) (Fin L_R) ℂ)
    (s_T : Fin L_T → ℂ) (n : Fin L_R → ℂ) :
    cmaSignalModel G J_T lam_T V_T E_R lam_R V_R s_T n =
      cmaEquivalentChannel G J_T lam_T V_T E_R lam_R V_R *ᵥ s_T + n := by
  rfl

/-- Sequential composition of the transmit current mapping (Eq. (7)), discrete channel propagation
(Eq. (10)), and receive port mapping (Eq. (14)) yields `cmaSignalModel` (Eq. (15)). -/
theorem cmaSignalModel_eq_rxMapping_channel_txMapping {N_T N_R n_T n_R L_T L_R : ℕ}
    (G : Matrix (Fin (3 * N_R)) (Fin (3 * N_T)) ℂ)
    (J_T : Matrix (Fin (3 * N_T)) (Fin n_T) ℂ)
    (lam_T : Fin n_T → ℝ)
    (V_T : Matrix (Fin n_T) (Fin L_T) ℂ)
    (E_R : Matrix (Fin (3 * N_R)) (Fin n_R) ℂ)
    (lam_R : Fin n_R → ℝ)
    (V_R : Matrix (Fin n_R) (Fin L_R) ℂ)
    (s_T : Fin L_T → ℂ) (n : Fin L_R → ℂ) :
    cmaSignalModel G J_T lam_T V_T E_R lam_R V_R s_T n =
      rxMapping E_R lam_R V_R *ᵥ (G *ᵥ (txMapping J_T lam_T V_T *ᵥ s_T)) + n := by
  simp only [cmaSignalModel_def, cmaEquivalentChannel_def, Matrix.mul_assoc, Matrix.mulVec_mulVec]

/-! ### Lemma 1: Receive modal superposition coefficients -/

/-- Entrywise expansion of the projected receive electric field
`Ē_R *ᵥ (diag(m_R) *ᵥ β_R)` as `∑ i, β_{R,i} m_{R,i} e_{R,i}` (Eq. (11) and Appendix A
Eq. (23)). -/
theorem rxFieldExpansion_apply {N_R n_R : ℕ}
    (E_R : Matrix (Fin (3 * N_R)) (Fin n_R) ℂ)
    (lam_R : Fin n_R → ℝ)
    (beta_R : Fin n_R → ℂ)
    (k : Fin (3 * N_R)) :
    (E_R *ᵥ (Matrix.diagonal (modalSignificanceVec lam_R) *ᵥ beta_R)) k =
      ∑ i : Fin n_R, beta_R i * modalSignificance (lam_R i) * E_R k i := by
  have hdiag :
      Matrix.diagonal (modalSignificanceVec lam_R) *ᵥ beta_R =
        fun i ↦ modalSignificance (lam_R i) * beta_R i := by
    ext i
    simp [Matrix.mulVec_diagonal]
  rw [hdiag]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Orthogonal projection of the impinged electric field `e_R = Ē_R *ᵥ (diag(m_R) *ᵥ β_R) + e_res`
onto the column space of `Ē_R` when `Ē_Rᴴ *ᵥ e_res = 0` and `Ē_R` has full column rank
(Appendix A, Eqs. (22)–(23)). -/
theorem lemma1_rxOrthogonalProjection {N_R n_R : ℕ}
    (E_R : Matrix (Fin (3 * N_R)) (Fin n_R) ℂ)
    (lam_R : Fin n_R → ℝ)
    (beta_R : Fin n_R → ℂ)
    (e_R e_res : Fin (3 * N_R) → ℂ)
    (hE : Function.Injective E_R.mulVec)
    (hdecomp : e_R = E_R *ᵥ (Matrix.diagonal (modalSignificanceVec lam_R) *ᵥ beta_R) + e_res)
    (horth : E_Rᴴ *ᵥ e_res = 0) :
    (E_R * (E_Rᴴ * E_R)⁻¹ * E_Rᴴ) *ᵥ e_R =
      E_R *ᵥ (Matrix.diagonal (modalSignificanceVec lam_R) *ᵥ beta_R) := by
  have hunit : IsUnit (E_Rᴴ * E_R) :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective E_R).mpr hE
  have hinv : (E_Rᴴ * E_R)⁻¹ * (E_Rᴴ * E_R) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  set x : Fin n_R → ℂ := Matrix.diagonal (modalSignificanceVec lam_R) *ᵥ beta_R
  have hEh_e : E_Rᴴ *ᵥ e_R = (E_Rᴴ * E_R) *ᵥ x := by
    rw [hdecomp, Matrix.mulVec_add, horth, add_zero, Matrix.mulVec_mulVec]
  calc
    (E_R * (E_Rᴴ * E_R)⁻¹ * E_Rᴴ) *ᵥ e_R
        = (E_R * (E_Rᴴ * E_R)⁻¹) *ᵥ (E_Rᴴ *ᵥ e_R) := by
          rw [← Matrix.mulVec_mulVec]
    _ = (E_R * (E_Rᴴ * E_R)⁻¹) *ᵥ ((E_Rᴴ * E_R) *ᵥ x) := by
          rw [hEh_e]
    _ = (E_R * ((E_Rᴴ * E_R)⁻¹ * (E_Rᴴ * E_R))) *ᵥ x := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = E_R *ᵥ x := by
          rw [hinv, Matrix.mul_one]

/-- **Lemma 1** (`\label{prop::rx}`, Appendix A Eq. (24)): given the orthogonal decomposition
`e_R = Ē_R *ᵥ (diag(m_R) *ᵥ β_R) + e_res` with `Ē_Rᴴ *ᵥ e_res = 0` and full column rank `Ē_R`,
the receive modal superposition vector satisfies
`β_R = (diag(m_R))⁻¹ *ᵥ (((Ē_Rᴴ * Ē_R)⁻¹ * Ē_Rᴴ) *ᵥ e_R)`. -/
theorem lemma1_rxSuperpositionCoeff {N_R n_R : ℕ}
    (E_R : Matrix (Fin (3 * N_R)) (Fin n_R) ℂ)
    (lam_R : Fin n_R → ℝ)
    (beta_R : Fin n_R → ℂ)
    (e_R e_res : Fin (3 * N_R) → ℂ)
    (hE : Function.Injective E_R.mulVec)
    (hdecomp : e_R = E_R *ᵥ (Matrix.diagonal (modalSignificanceVec lam_R) *ᵥ beta_R) + e_res)
    (horth : E_Rᴴ *ᵥ e_res = 0) :
    beta_R =
      (Matrix.diagonal (modalSignificanceVec lam_R))⁻¹ *ᵥ
        (((E_Rᴴ * E_R)⁻¹ * E_Rᴴ) *ᵥ e_R) := by
  have hproj := lemma1_rxOrthogonalProjection E_R lam_R beta_R e_R e_res hE hdecomp horth
  have hdetM : IsUnit (Matrix.diagonal (modalSignificanceVec lam_R)).det :=
    isUnit_det_diagonal_modalSignificanceVec lam_R
  have hinvM :
      (Matrix.diagonal (modalSignificanceVec lam_R))⁻¹ *
        Matrix.diagonal (modalSignificanceVec lam_R) = 1 :=
    Matrix.nonsing_inv_mul _ hdetM
  have hproj' :
      E_R *ᵥ (((E_Rᴴ * E_R)⁻¹ * E_Rᴴ) *ᵥ e_R) =
        E_R *ᵥ (Matrix.diagonal (modalSignificanceVec lam_R) *ᵥ beta_R) := by
    calc
      E_R *ᵥ (((E_Rᴴ * E_R)⁻¹ * E_Rᴴ) *ᵥ e_R)
          = (E_R * ((E_Rᴴ * E_R)⁻¹ * E_Rᴴ)) *ᵥ e_R := by
            rw [Matrix.mulVec_mulVec]
      _ = (E_R * (E_Rᴴ * E_R)⁻¹ * E_Rᴴ) *ᵥ e_R := by
            rw [Matrix.mul_assoc]
      _ = E_R *ᵥ (Matrix.diagonal (modalSignificanceVec lam_R) *ᵥ beta_R) := hproj
  have hstep :
      ((E_Rᴴ * E_R)⁻¹ * E_Rᴴ) *ᵥ e_R =
        Matrix.diagonal (modalSignificanceVec lam_R) *ᵥ beta_R :=
    hE hproj'
  rw [hstep, Matrix.mulVec_mulVec, hinvM, Matrix.one_mulVec]

/-- Pseudoinverse form of Lemma 1: `β_R = (diag(m_R))⁻¹ *ᵥ (Ē_R.pinv *ᵥ e_R)` when `Ē_R` has
full column rank. -/
theorem lemma1_rxSuperpositionCoeff_pinv {N_R n_R : ℕ}
    (E_R : Matrix (Fin (3 * N_R)) (Fin n_R) ℂ)
    (lam_R : Fin n_R → ℝ)
    (beta_R : Fin n_R → ℂ)
    (e_R e_res : Fin (3 * N_R) → ℂ)
    (hE : Function.Injective E_R.mulVec)
    (hdecomp : e_R = E_R *ᵥ (Matrix.diagonal (modalSignificanceVec lam_R) *ᵥ beta_R) + e_res)
    (horth : E_Rᴴ *ᵥ e_res = 0) :
    beta_R = (Matrix.diagonal (modalSignificanceVec lam_R))⁻¹ *ᵥ (E_R.pinv *ᵥ e_R) := by
  rw [Matrix.pinv_eq_of_mulVec_injective hE]
  exact lemma1_rxSuperpositionCoeff E_R lam_R beta_R e_R e_res hE hdecomp horth

/-- Recovering the clean receive port signal `s_R` from `e_R` via `rxMapping` when
`β_R = V_R *ᵥ s_R` and both `Ē_R` and `V_R` have full column rank (Eqs. (13)–(14)). -/
theorem rxMapping_mulVec_of_modalExcitation {N_R n_R L_R : ℕ}
    (E_R : Matrix (Fin (3 * N_R)) (Fin n_R) ℂ)
    (lam_R : Fin n_R → ℝ)
    (V_R : Matrix (Fin n_R) (Fin L_R) ℂ)
    (s_R : Fin L_R → ℂ)
    (e_R e_res : Fin (3 * N_R) → ℂ)
    (hE : Function.Injective E_R.mulVec)
    (hV : Function.Injective V_R.mulVec)
    (hdecomp : e_R = E_R *ᵥ (Matrix.diagonal (modalSignificanceVec lam_R) *ᵥ (V_R *ᵥ s_R)) + e_res)
    (horth : E_Rᴴ *ᵥ e_res = 0) :
    rxMapping E_R lam_R V_R *ᵥ e_R = s_R := by
  have hbeta :=
    lemma1_rxSuperpositionCoeff_pinv E_R lam_R (V_R *ᵥ s_R) e_R e_res hE hdecomp horth
  have hunitV : IsUnit (V_Rᴴ * V_R) :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective V_R).mpr hV
  have hinvV : (V_Rᴴ * V_R)⁻¹ * (V_Rᴴ * V_R) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunitV)
  rw [rxMapping_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hbeta,
    Matrix.pinv_eq_of_mulVec_injective hV, Matrix.mulVec_mulVec, Matrix.mul_assoc, hinvV,
    Matrix.one_mulVec]

/-- Counterexample to the unedited expression in Eq. (12): with `N_R = 1`,
`n_R = 3`, `Ē_R = 2 • 1`, `λ_R = 0` (`m_R = 1`), `e_res = 0`, and `β_R = 1` (`e_R = 2`), all
hypotheses of Lemma 1 hold, yet inserting an extra factor `Ē_R` after `diag(m_R)⁻¹` yields
`2 ≠ 1`. -/
theorem eq12_counterexample :
    let E_R : Matrix (Fin 3) (Fin 3) ℂ := (2 : ℂ) • 1
    let lam_R : Fin 3 → ℝ := fun _ ↦ 0
    let beta_R : Fin 3 → ℂ := fun _ ↦ 1
    let e_R : Fin 3 → ℂ := fun _ ↦ 2
    let e_res : Fin 3 → ℂ := 0
    Function.Injective E_R.mulVec ∧
      e_R = E_R *ᵥ (Matrix.diagonal (modalSignificanceVec lam_R) *ᵥ beta_R) + e_res ∧
      E_Rᴴ *ᵥ e_res = 0 ∧
      ((Matrix.diagonal (modalSignificanceVec lam_R))⁻¹ * E_R *
        (E_Rᴴ * E_R)⁻¹ * E_Rᴴ) *ᵥ e_R ≠ beta_R := by
  intro E_R lam_R beta_R e_R e_res
  have hE : Function.Injective E_R.mulVec := by
    intro x y hxy
    ext i
    have hi := congrFun hxy i
    simp only [E_R, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at hi
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hi
  have hm : modalSignificanceVec lam_R = fun _ ↦ 1 := by
    ext i
    simp [lam_R, modalSignificance]
  have hdecomp : e_R = E_R *ᵥ (Matrix.diagonal (modalSignificanceVec lam_R) *ᵥ beta_R) + e_res := by
    ext i
    simp [E_R, e_R, e_res, hm, beta_R, Matrix.smul_mulVec, Matrix.one_mulVec]
  have horth : E_Rᴴ *ᵥ e_res = 0 := by
    simp [e_res]
  refine ⟨hE, hdecomp, horth, ?_⟩
  have hproj : (E_R * (E_Rᴴ * E_R)⁻¹ * E_Rᴴ) *ᵥ e_R = e_R := by
    have hp :=
      lemma1_rxOrthogonalProjection (N_R := 1) (n_R := 3) E_R lam_R beta_R e_R e_res
        hE hdecomp horth
    simpa [hdecomp, e_res] using hp
  intro hbad
  have hdiag1 : (Matrix.diagonal (modalSignificanceVec lam_R))⁻¹ = 1 := by
    rw [hm, Matrix.diagonal_one, inv_one]
  have hval :
      ((Matrix.diagonal (modalSignificanceVec lam_R))⁻¹ * E_R * (E_Rᴴ * E_R)⁻¹ * E_Rᴴ) *ᵥ e_R =
        e_R := by
    rw [hdiag1, Matrix.one_mul]
    exact hproj
  rw [hval] at hbad
  have h0 := congrFun hbad 0
  simp [e_R, beta_R] at h0

end Papers.arxiv_2601_10576
