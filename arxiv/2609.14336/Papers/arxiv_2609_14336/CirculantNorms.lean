module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kang Tong, Christian Grussler, Michelle S.
   Chong, "Periodic fixed-points and their algebraic characteristics in discrete-time Lur'e
   feedback systems", arXiv:2609.14336v1, https://arxiv.org/abs/2609.14336v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Matrix.Hermitian
public import Papers.arxiv_2609_14336.Defs

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.InfiniteSum.Group
import TauCeti.Analysis.InnerProductSpace.MoorePenrose
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Circulant Matrix Spectral Decomposition, Induced Norms, and Pseudoinverse Bounds

Formalization of Section IV (`\label{sec:circ_mat_alge}`, lines 254–372) and the periodic
convolution circulant representation (Section II, lines 220–232) of Tong, Grussler, and Chong,
*Periodic fixed-points and their algebraic characteristics in discrete-time Lur'e feedback
systems* (`arXiv:2609.14336v1`).

## Main declarations

- DFT unitarity & circulant spectral decomposition: `unitaryDftMatrix`, `circulantDftEigenvalues`,
  `unitaryDftMatrix_conjTranspose_mul_self`, `unitaryDftMatrix_mul_conjTranspose`,
  `circulant_eq_unitaryDft_conj`, `isStarNormal_circulant`, `isStarNormal_circulant_real`,
  `freqCirculantVec_eigenvalues`, `circulant_freqCirculantVec_eq_unitaryDft_conj`,
  `freqCirculantVec_im_eq_zero`, `truncVec_convOp_eq_circulant_mulVec`,
  `periodicSum_eq_freqCirculantVec_neg`, `freqCirculantVec_transferFun_eq_periodicSum_neg`.
- Extreme singular values & unit-circle limits (`\label{prope:transfer_fun_to_singular_value}`):
  `maxSingularValue_eq_sup_of_unitary_diag`, `minPosSingularValue_le_of_unitary_diag`,
  `exists_minPosSingularValue_eq_of_unitary_diag`, `maxSingularValue_circulant_freqCirculantVec`,
  `tendsto_maxSingularValue_circulant_freqCirculantVec`,
  `tendsto_minPosSingularValue_circulant_freqCirculantVec`.
- Induced matrix norms (`\label{prope:induced_norm_circ_mat}`):
  `circulant_inducedL2Norm_eq_maxSingularValue`, `circulant_inducedLinftyNorm_eq_vecL1Norm`,
  `one_div_sqrt_mul_inducedLinftyNorm_le_inducedL2Norm`,
  `inducedL2Norm_le_sqrt_mul_inducedLinftyNorm`, `maxSingularValue_circulant_le_inducedLpNorm`.
- Circulant pseudoinverse & range bounds (`\label{prope:kernel_space_pinv}`,
  `\label{prope:norm_bound_pinv}`): `circulant_pinv_eq_circulant_pinvVec`,
  `maxSingularValue_circulant_pinv`, `minPosSingularValue_circulant_pinv`,
  `mulVec_pinv_eq_zero_iff_of_mem_range`, `one_div_maxSingularValue_mul_vecL2Norm_le_pinv`,
  `vecL2Norm_pinv_mulVec_le_one_div_minPosSingularValue`.

## Source correspondence

`main.tex` (`arXiv:2609.14336v1`):
- Section II (lines 220–232, `\eqref{eq:circul_mat_eq}`–`\eqref{eq:cal_g_P}`):
  `truncVec_convOp_eq_circulant_mulVec`, `periodicSum_eq_freqCirculantVec_neg`,
  `freqCirculantVec_transferFun_eq_periodicSum_neg`.
- Section IV (`\label{sec:circ_mat_alge}`, lines 260–372):
  - `\eqref{eq:lamda_def}`: `unitaryDftMatrix`, `circulantDftEigenvalues`,
    `circulant_eq_unitaryDft_conj`, `isStarNormal_circulant`, `freqCirculantVec_eigenvalues`.
  - `\label{prope:induced_norm_circ_mat}` (items 1–4):
    `circulant_inducedL2Norm_eq_maxSingularValue`, `circulant_inducedLinftyNorm_eq_vecL1Norm`,
    `one_div_sqrt_mul_inducedLinftyNorm_le_inducedL2Norm`,
    `inducedL2Norm_le_sqrt_mul_inducedLinftyNorm`, `maxSingularValue_circulant_le_inducedLpNorm`.
  - `\label{prope:transfer_fun_to_singular_value}` & `\eqref{eq:max_G}`–`\eqref{eq:min_G}`:
    `maxSingularValue_circulant_freqCirculantVec`,
    `minPosSingularValue_circulant_freqCirculantVec_le`,
    `exists_minPosSingularValue_circulant_freqCirculantVec_eq`,
    `tendsto_maxSingularValue_circulant_freqCirculantVec`,
    `tendsto_minPosSingularValue_circulant_freqCirculantVec`.
  - `\eqref{eq:cal_g_P_pinv}`–`\eqref{eq:singular_relationship}`:
    `circulant_pinv_eq_circulant_pinvVec`, `maxSingularValue_circulant_pinv`,
    `minPosSingularValue_circulant_pinv`.
  - `\label{prope:kernel_space_pinv}` & `\label{prope:norm_bound_pinv}`:
    `mulVec_pinv_eq_zero_iff_of_mem_range`, `one_div_maxSingularValue_mul_vecL2Norm_le_pinv`,
    `vecL2Norm_pinv_mulVec_le_one_div_minPosSingularValue`.
-/

public section

open scoped ENNReal NNReal ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2609_14336

/-! ### DFT Unitarity and Circulant Spectral Decomposition -/

/-- The unitary discrete Fourier transform matrix `U_P = P⁻¹ᐟ² F_P`. -/
@[expose] noncomputable def unitaryDftMatrix (P : ℕ) : Matrix (Fin P) (Fin P) ℂ :=
  ((1 / Real.sqrt (P : ℝ) : ℝ) : ℂ) • dftMatrix P

theorem unitaryDftMatrix_def (P : ℕ) :
    unitaryDftMatrix P = ((1 / Real.sqrt (P : ℝ) : ℝ) : ℂ) • dftMatrix P := rfl

@[simp]
theorem unitaryDftMatrix_apply (P : ℕ) (k n : Fin P) :
    unitaryDftMatrix P k n =
      ((1 / Real.sqrt (P : ℝ) : ℝ) : ℂ) * dftRoot P k.val n.val := rfl

/-- The DFT eigenvalues `λ_k(v) = ∑_{m=0}^{P-1} v_m e^{-2π i k m / P}` of a circulant matrix
`Matrix.circulant v`. -/
@[expose] noncomputable def circulantDftEigenvalues {P : ℕ} (v : Fin P → ℂ) (k : Fin P) : ℂ :=
  ∑ m : Fin P, v m * dftRoot P k.val m.val

theorem circulantDftEigenvalues_def {P : ℕ} (v : Fin P → ℂ) (k : Fin P) :
    circulantDftEigenvalues v k = ∑ m : Fin P, v m * dftRoot P k.val m.val := rfl

@[simp]
theorem circulantDftEigenvalues_apply {P : ℕ} (v : Fin P → ℂ) (k : Fin P) :
    circulantDftEigenvalues v k = ∑ m : Fin P, v m * dftRoot P k.val m.val := rfl

private lemma dftRoot_zero_left (P n : ℕ) : dftRoot P 0 n = 1 := by simp [dftRoot_def]

private lemma dftRoot_zero_right (P k : ℕ) : dftRoot P k 0 = 1 := by simp [dftRoot_def]

private lemma star_dftRoot (P k n : ℕ) :
    star (dftRoot P k n) =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) / (P : ℂ)) := by
  rw [dftRoot_def, RCLike.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_natCast]
  ring

private lemma dftRoot_mul_dftRoot_left (P k₁ k₂ n : ℕ) :
    dftRoot P k₁ n * dftRoot P k₂ n = dftRoot P (k₁ + k₂) n := by
  simp only [dftRoot_def, ← Complex.exp_add, Nat.cast_add]; congr 1; ring

private lemma dftRoot_mul_dftRoot_right (P k n₁ n₂ : ℕ) :
    dftRoot P k n₁ * dftRoot P k n₂ = dftRoot P k (n₁ + n₂) := by
  simp only [dftRoot_def, ← Complex.exp_add, Nat.cast_add]; congr 1; ring

private lemma dftRoot_pow_right (P k n : ℕ) : dftRoot P k n = (dftRoot P k 1) ^ n := by
  induction n with
  | zero => simp [dftRoot_zero_right]
  | succ m ih => rw [pow_succ, ← ih, dftRoot_mul_dftRoot_right]

private lemma dftRoot_add_mul_left (P k q n : ℕ) (hP : 0 < P) :
    dftRoot P (k + q * P) n = dftRoot P k n := by
  have hP0 : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  rw [← dftRoot_mul_dftRoot_left]
  suffices h : dftRoot P (q * P) n = 1 by rw [h, mul_one]
  rw [dftRoot_def]
  have harg : -2 * (Real.pi : ℂ) * Complex.I * ((q * P : ℕ) : ℂ) * (n : ℂ) / (P : ℂ) =
      (-(q * n : ℕ) : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp
  rw [harg, Complex.exp_int_mul_two_pi_mul_I]

private lemma dftRoot_mod_left (P k n : ℕ) (hP : 0 < P) : dftRoot P (k % P) n = dftRoot P k n := by
  conv_rhs => rw [← Nat.mod_add_div' k P]
  exact (dftRoot_add_mul_left P (k % P) (k / P) n hP).symm

private lemma dftRoot_mod_right (P k n : ℕ) (hP : 0 < P) : dftRoot P k (n % P) = dftRoot P k n := by
  have hcomm : ∀ a b, dftRoot P a b = dftRoot P b a := fun a b ↦ by
    simp only [dftRoot_def]; congr 1; ring
  rw [hcomm, dftRoot_mod_left P n k hP, hcomm]

private lemma star_dftRoot_mul_dftRoot_eq_sub {P : ℕ} (hP : 0 < P) (a b : Fin P) (k : ℕ) :
    star (dftRoot P a.val k) * dftRoot P b.val k = dftRoot P (b - a).val k := by
  let _ : NeZero P := ⟨hP.ne'⟩
  have hmod : ((b - a : Fin P).val + a.val) % P = b.val := by
    have h1 : ((b - a) + a : Fin P).val = b.val := congrArg Fin.val (sub_add_cancel b a)
    rwa [Fin.val_add] at h1
  rw [← hmod, dftRoot_mod_left P ((b - a).val + a.val) k hP,
    ← dftRoot_mul_dftRoot_left, mul_left_comm]
  suffices h : star (dftRoot P a.val k) * dftRoot P a.val k = 1 by rw [h, mul_one]
  rw [star_dftRoot, dftRoot_def, ← Complex.exp_add]
  have hzero : 2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) * (k : ℂ) / (P : ℂ) +
      -2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) * (k : ℂ) / (P : ℂ) = 0 := by ring
  rw [hzero, Complex.exp_zero]

private lemma dftRoot_ne_one_of_ne_zero {P : ℕ} (hP : 0 < P) {c : Fin P} (hc : c.val ≠ 0) :
    dftRoot P c.val 1 ≠ 1 := by
  intro h1
  rw [dftRoot_def, Complex.exp_eq_one_iff] at h1
  obtain ⟨m, hm⟩ := h1
  have hP0 : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  have hmul : -(c.val : ℂ) = (m : ℂ) * (P : ℂ) := by
    field_simp [hP0] at hm
    linear_combination hm
  have hcC : ((-(c.val : ℤ) : ℤ) : ℂ) = ((m * (P : ℤ) : ℤ) : ℂ) := by push_cast; exact hmul
  have hint : -(c.val : ℤ) = m * (P : ℤ) := Int.cast_injective hcC
  have hdvd : P ∣ c.val := Int.natCast_dvd_natCast.mp ⟨-m, by linarith⟩
  exact hc (Nat.eq_zero_of_dvd_of_lt hdvd c.isLt)

private lemma sum_dftRoot_eq_ite {P : ℕ} (hP : 0 < P) (c : Fin P) :
    ∑ k : Fin P, dftRoot P c.val k.val = if c.val = 0 then (P : ℂ) else 0 := by
  rcases eq_or_ne c.val 0 with hc0 | hc0
  · simp [hc0, dftRoot_zero_left]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc0)]
    have hsum : ∑ k : Fin P, dftRoot P c.val k.val =
        ∑ k ∈ Finset.range P, (dftRoot P c.val 1) ^ k := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ ↦ dftRoot_pow_right P c.val k.val
    rw [hsum, geom_sum_eq (dftRoot_ne_one_of_ne_zero hP hc0) P, ← dftRoot_pow_right,
      ← dftRoot_mod_right P c.val P hP, Nat.mod_self, dftRoot_zero_right, sub_self, zero_div]

private lemma sum_star_dftRoot_mul_dftRoot {P : ℕ} (hP : 0 < P) (a b : Fin P) :
    ∑ k : Fin P, star (dftRoot P a.val k.val) * dftRoot P b.val k.val =
      if a = b then (P : ℂ) else 0 := by
  let _ : NeZero P := ⟨hP.ne'⟩
  have hcongr : ∑ k : Fin P, star (dftRoot P a.val k.val) * dftRoot P b.val k.val =
      ∑ k : Fin P, dftRoot P (b - a).val k.val :=
    Finset.sum_congr rfl fun k _ ↦ star_dftRoot_mul_dftRoot_eq_sub hP a b k.val
  have hiff : (b - a).val = 0 ↔ a = b := by
    rw [← Fin.val_zero (n := P), ← Fin.ext_iff, sub_eq_zero, eq_comm]
  rw [hcongr, sum_dftRoot_eq_ite hP (b - a)]
  simp only [hiff]

/-- Left unitarity `U_Pᴴ U_P = I_P` of the normalized DFT matrix for `P ≥ 1`. -/
theorem unitaryDftMatrix_conjTranspose_mul_self {P : ℕ} (hP : 0 < P) :
    (unitaryDftMatrix P)ᴴ * unitaryDftMatrix P = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, unitaryDftMatrix_apply,
    Matrix.one_apply]
  have hpull : ∑ k : Fin P,
      star (((1 / Real.sqrt (P : ℝ) : ℝ) : ℂ) * dftRoot P k.val i.val) *
        (((1 / Real.sqrt (P : ℝ) : ℝ) : ℂ) * dftRoot P k.val j.val) =
      (((1 / Real.sqrt (P : ℝ)) ^ 2 : ℝ) : ℂ) *
        ∑ k : Fin P, star (dftRoot P i.val k.val) * dftRoot P j.val k.val := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : dftRoot P k.val i.val = dftRoot P i.val k.val := by
      simp only [dftRoot_def]; congr 1; ring
    have h2 : dftRoot P k.val j.val = dftRoot P j.val k.val := by
      simp only [dftRoot_def]; congr 1; ring
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, h1, h2, sq]
    push_cast; ring
  rw [hpull, sum_star_dftRoot_mul_dftRoot hP i j]
  have hsq : ((1 / Real.sqrt (P : ℝ)) ^ 2 : ℝ) = (P : ℝ)⁻¹ := by
    rw [one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg P)]
  rw [hsq]
  split_ifs with hij
  · push_cast; exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hP.ne')
  · simp

/-- Right unitarity `U_P U_Pᴴ = I_P` of the normalized DFT matrix for `P ≥ 1`. -/
theorem unitaryDftMatrix_mul_conjTranspose {P : ℕ} (hP : 0 < P) :
    unitaryDftMatrix P * (unitaryDftMatrix P)ᴴ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, unitaryDftMatrix_apply,
    Matrix.one_apply]
  have hpull : ∑ k : Fin P,
      ((1 / Real.sqrt (P : ℝ) : ℝ) : ℂ) * dftRoot P i.val k.val *
        star (((1 / Real.sqrt (P : ℝ) : ℝ) : ℂ) * dftRoot P j.val k.val) =
      (((1 / Real.sqrt (P : ℝ)) ^ 2 : ℝ) : ℂ) *
        ∑ k : Fin P, star (dftRoot P j.val k.val) * dftRoot P i.val k.val := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, sq]
    push_cast; ring
  rw [hpull, sum_star_dftRoot_mul_dftRoot hP j i]
  simp only [eq_comm (a := j) (b := i)]
  have hsq : ((1 / Real.sqrt (P : ℝ)) ^ 2 : ℝ) = (P : ℝ)⁻¹ := by
    rw [one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg P)]
  rw [hsq]
  split_ifs with hij
  · push_cast; exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hP.ne')
  · simp

/-- Unitary spectral decomposition `C(v) = U_Pᴴ diag(λ(v)) U_P` of a complex circulant matrix
(`Gray 2005, Theorem 3.1`; `\eqref{eq:circul_mat_eq}`). -/
theorem circulant_eq_unitaryDft_conj {P : ℕ} (hP : 0 < P) (v : Fin P → ℂ) :
    Matrix.circulant v =
      (unitaryDftMatrix P)ᴴ * Matrix.diagonal (circulantDftEigenvalues v) *
        unitaryDftMatrix P := by
  ext i j
  rw [Matrix.circulant_apply, Matrix.mul_apply]
  have hsq : (((1 / Real.sqrt (P : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (P : ℝ) : ℝ) : ℂ)) =
      ((P : ℂ))⁻¹ := by
    rw [← Complex.ofReal_mul, one_div, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg P),
      Complex.ofReal_inv, Complex.ofReal_natCast]
  have hterm : ∀ k : Fin P,
      ((unitaryDftMatrix P)ᴴ * Matrix.diagonal (circulantDftEigenvalues v)) i k *
        unitaryDftMatrix P k j =
      ∑ m : Fin P, v m * (((P : ℂ))⁻¹ *
        (star (dftRoot P (i - j).val k.val) * dftRoot P m.val k.val)) := by
    intro k
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply, unitaryDftMatrix_apply,
      circulantDftEigenvalues_apply, RCLike.star_def, map_mul, Complex.conj_ofReal,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hcomm : ∀ a b, dftRoot P a b = dftRoot P b a := fun a b ↦ by
      simp only [dftRoot_def]; congr 1; ring
    have hmul : star (dftRoot P j.val k.val) * dftRoot P i.val k.val =
        dftRoot P (i - j).val k.val := star_dftRoot_mul_dftRoot_eq_sub hP j i k.val
    have h1 : star (dftRoot P k.val i.val) * dftRoot P k.val j.val =
        star (dftRoot P (i - j).val k.val) := by
      rw [hcomm k.val i.val, hcomm k.val j.val, ← star_star (dftRoot P j.val k.val),
        ← star_mul, hmul]
    calc ((1 / Real.sqrt (P : ℝ) : ℝ) : ℂ) * star (dftRoot P k.val i.val) *
          (v m * dftRoot P k.val m.val) *
          (((1 / Real.sqrt (P : ℝ) : ℝ) : ℂ) * dftRoot P k.val j.val)
        = v m * ((((1 / Real.sqrt (P : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (P : ℝ) : ℝ) : ℂ)) *
            ((star (dftRoot P k.val i.val) * dftRoot P k.val j.val) * dftRoot P k.val m.val)) := by
          ring
      _ = v m * ((P : ℂ)⁻¹ * (star (dftRoot P (i - j).val k.val) * dftRoot P m.val k.val)) := by
          rw [hsq, h1, hcomm k.val m.val]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hinner : ∀ m : Fin P,
      ∑ k : Fin P, v m * ((P : ℂ)⁻¹ *
        (star (dftRoot P (i - j).val k.val) * dftRoot P m.val k.val)) =
      if i - j = m then v m else 0 := by
    intro m
    rw [← Finset.mul_sum, ← Finset.mul_sum, sum_star_dftRoot_mul_dftRoot hP (i - j) m]
    split_ifs with hm
    · rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hP.ne'), mul_one]
    · simp
  simp_rw [hinner]
  simp

/-- Every complex circulant matrix is normal (`Cᴴ * C = C * Cᴴ`). -/
theorem isStarNormal_circulant {P : ℕ} (v : Fin P → ℂ) :
    IsStarNormal (Matrix.circulant v) where
  star_comm_self := by
    change (Matrix.circulant v)ᴴ * Matrix.circulant v = Matrix.circulant v * (Matrix.circulant v)ᴴ
    rw [Matrix.Fin.conjTranspose_circulant, Matrix.Fin.circulant_mul_comm]

/-- Every real circulant matrix embedded in `ℂ` is normal. -/
theorem isStarNormal_circulant_real {P : ℕ} (v : Fin P → ℝ) :
    IsStarNormal ((Matrix.circulant v).map Complex.ofReal) := by
  rw [Matrix.map_circulant]
  exact isStarNormal_circulant _

/-- The DFT eigenvalues of `freqCirculantVec G P` coincide with the frequency samples
`G(e^{-2π i k / P})` (`\eqref{eq:lamda_def}`). -/
theorem freqCirculantVec_eigenvalues {P : ℕ} (hP : 0 < P) (G : ℂ → ℂ) (k : Fin P) :
    circulantDftEigenvalues (freqCirculantVec G P) k = G (dftRoot P k.val 1) := by
  simp only [circulantDftEigenvalues_apply, freqCirculantVec_def, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hP0 : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  have hinner : ∀ r : Fin P,
      ∑ m : Fin P, (1 / (P : ℂ)) *
        (Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) * (r.val : ℂ) / (P : ℂ)) *
          G (dftRoot P r.val 1)) * dftRoot P k.val m.val =
      if r = k then G (dftRoot P k.val 1) else 0 := by
    intro r
    have hterm : ∀ m : Fin P,
        (1 / (P : ℂ)) *
          (Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) * (r.val : ℂ) / (P : ℂ)) *
            G (dftRoot P r.val 1)) * dftRoot P k.val m.val =
        ((1 / (P : ℂ)) * G (dftRoot P r.val 1)) *
          (star (dftRoot P r.val m.val) * dftRoot P k.val m.val) := by
      intro m
      rw [star_dftRoot]
      have hexp : Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) * (r.val : ℂ) / (P : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) * (m.val : ℂ) / (P : ℂ)) := by
        congr 1; ring
      rw [hexp]; ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, sum_star_dftRoot_mul_dftRoot hP r k]
    split_ifs with hrk
    · subst hrk
      rw [one_div, mul_right_comm, inv_mul_cancel₀ hP0, one_mul]
    · simp
  simp_rw [hinner]
  simp

/-- Unitary spectral decomposition `C(ḡ^P) = U_Pᴴ Λ_G^P U_P` (`\eqref{eq:circul_mat_eq}`). -/
theorem circulant_freqCirculantVec_eq_unitaryDft_conj {P : ℕ} (hP : 0 < P) (G : ℂ → ℂ) :
    Matrix.circulant (freqCirculantVec G P) =
      (unitaryDftMatrix P)ᴴ * freqRespDiag G P * unitaryDftMatrix P := by
  rw [circulant_eq_unitaryDft_conj hP, freqRespDiag_def]
  congr 3
  ext k
  exact freqCirculantVec_eigenvalues hP G k

private lemma dftRoot_neg_left {P : ℕ} (hP : 0 < P) (k : Fin P) (n : ℕ) :
    dftRoot P (-k).val n = star (dftRoot P k.val n) := by
  let _ : NeZero P := ⟨hP.ne'⟩
  apply mul_right_cancel₀ (b := dftRoot P k.val n) (Complex.exp_ne_zero _)
  have hmod : ((-k).val + k.val) % P = 0 := by
    have h1 : (-k + k : Fin P).val = 0 := by simp
    rwa [Fin.val_add] at h1
  rw [dftRoot_mul_dftRoot_left, ← dftRoot_mod_left P _ n hP, hmod, dftRoot_zero_left,
    star_dftRoot, dftRoot_def, ← Complex.exp_add]
  have hzero : 2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (n : ℂ) / (P : ℂ) +
      -2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (n : ℂ) / (P : ℂ) = 0 := by ring
  rw [hzero, Complex.exp_zero]

private lemma conj_exp_two_pi_mul_eq {P : ℕ} (hP : 0 < P) (a b : Fin P) :
    (starRingEnd ℂ)
        (Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) * (b.val : ℂ) / (P : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * ((-a).val : ℂ) * (b.val : ℂ) / (P : ℂ)) := by
  have hs1 : Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) * (b.val : ℂ) / (P : ℂ)) =
      (starRingEnd ℂ) (dftRoot P a.val b.val) := by
    rw [← RCLike.star_def, star_dftRoot]
  have hs2 : Complex.exp (2 * Real.pi * Complex.I * ((-a).val : ℂ) * (b.val : ℂ) / (P : ℂ)) =
      (starRingEnd ℂ) (dftRoot P (-a).val b.val) := by
    rw [← RCLike.star_def, star_dftRoot]
  rw [hs1, hs2, starRingEnd_self_apply, ← RCLike.star_def, dftRoot_neg_left hP a b.val, star_star]

/-- When `G` is conjugate-symmetric (`G(z̄) = \overline{G(z)}`), `freqCirculantVec G P` is
real-valued. -/
theorem freqCirculantVec_im_eq_zero {P : ℕ} (G : ℂ → ℂ)
    (hG : ∀ z : ℂ, G (star z) = star (G z)) (m : Fin P) :
    (freqCirculantVec G P m).im = 0 := by
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · exact Fin.elim0 m
  rw [← Complex.conj_eq_iff_im]
  simp only [freqCirculantVec_def, map_mul, map_div₀, map_one, map_natCast, map_sum]
  congr 1
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.neg (Fin P)) (fun k : Fin P ↦
    Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) * (k.val : ℂ) / (P : ℂ)) *
      G (dftRoot P k.val 1)))
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Equiv.neg_apply]
  have hexp : ∀ a : Fin P,
      Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) * (a.val : ℂ) / (P : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) * (m.val : ℂ) / (P : ℂ)) :=
    fun a ↦ by congr 1; ring
  rw [hexp k, hexp (-k), conj_exp_two_pi_mul_eq hP k m, ← RCLike.star_def,
    dftRoot_neg_left hP k 1, hG]

/-- The transfer function of a real impulse response satisfies `G(z̄) = \overline{G(z)}`. -/
theorem transferFun_star (g : ℤ → ℝ) (z : ℂ) :
    transferFun g (star z) = star (transferFun g z) := by
  simp only [transferFun_def, RCLike.star_def]
  have hterm : ∀ t : ℕ,
      (g (t : ℤ) : ℂ) * (starRingEnd ℂ z) ^ (-(t : ℤ)) =
        Complex.conjCLE ((g (t : ℤ) : ℂ) * z ^ (-(t : ℤ))) := by
    intro t
    rw [Complex.conjCLE_apply, map_mul, Complex.conj_ofReal, ← RCLike.star_def, star_zpow₀]
  simp_rw [hterm]
  rw [← Complex.conjCLE.map_tsum]
  rfl

/-- For a real impulse response `g : ℤ → ℝ`, `freqCirculantVec (transferFun g) P` is real. -/
theorem freqCirculantVec_transferFun_im_eq_zero (g : ℤ → ℝ) (P : ℕ) (m : Fin P) :
    (freqCirculantVec (transferFun g) P m).im = 0 :=
  freqCirculantVec_im_eq_zero (transferFun g) (transferFun_star g) m

private lemma IsPeriodicSeq.shift_mul {P : ℕ} {u : ℤ → ℝ} (hu : IsPeriodicSeq P u)
    (q s : ℤ) : u (s + q * (P : ℤ)) = u s := by
  induction q using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have heq : s + ((n : ℤ) + 1) * (P : ℤ) = (s + (n : ℤ) * (P : ℤ)) + (P : ℤ) := by ring
    rw [heq, hu, ih]
  | pred n ih =>
    have heq : s + (-(n : ℤ)) * (P : ℤ) = (s + (-(n : ℤ) - 1) * (P : ℤ)) + (P : ℤ) := by ring
    have h := hu (s + (-(n : ℤ) - 1) * (P : ℤ))
    rw [← heq] at h; rw [← h, ih]

private def finProdIntEquiv (P : ℕ) (hP : 0 < P) : Fin P × ℤ ≃ ℤ where
  toFun p := (p.1.val : ℤ) + p.2 * (P : ℤ)
  invFun τ := (⟨Int.natMod τ P, Int.natMod_lt hP.ne'⟩, τ / (P : ℤ))
  left_inv p := by
    have hP0 : (P : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
    ext
    · simp only [Int.natMod, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr p.1.isLt), Int.toNat_natCast]
    · simp only [Int.add_mul_ediv_right _ _ hP0,
        Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr p.1.isLt), zero_add]
  right_inv τ := by
    have hPpos : (0 : ℤ) < P := Nat.cast_pos.mpr hP
    have hmod : ((Int.natMod τ P : ℕ) : ℤ) = τ % (P : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg τ hPpos.ne')
    simp only [hmod]; rw [mul_comm]; exact Int.emod_add_mul_ediv τ P

/-- Periodic convolution equivalence `(C_g u)^P = H_{\bar g^P} u^P` (`\eqref{eq:circul_mat_eq}`). -/
theorem truncVec_convOp_eq_circulant_mulVec {P : ℕ} (hP : 0 < P) {g u : ℤ → ℝ}
    (hg : Summable g) (hu : IsPeriodicSeq P u) :
    truncVec P (convOp g u) =
      (Matrix.circulant (periodicSum g P)).mulVec (truncVec P u) := by
  let _ : NeZero P := ⟨hP.ne'⟩
  ext i
  simp only [truncVec_apply, convOp_def, Matrix.mulVec, dotProduct, Matrix.circulant_apply,
    periodicSum_def]
  have hPpos : (0 : ℤ) < P := Nat.cast_pos.mpr hP
  have hubdd : ∀ t : ℤ, |u t| ≤ ∑ k : Fin P, |u (k.val : ℤ)| := by
    intro t
    have hmod : ((Int.natMod t P : ℕ) : ℤ) = t % (P : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg t hPpos.ne')
    have ht : u t = u ((⟨Int.natMod t P, Int.natMod_lt hP.ne'⟩ : Fin P).val : ℤ) := by
      simp only [hmod]; conv_lhs => rw [← Int.emod_add_mul_ediv t P, mul_comm]
      exact hu.shift_mul (t / (P : ℤ)) (t % (P : ℤ))
    rw [ht]
    exact Finset.single_le_sum (fun (k : Fin P) _ ↦ abs_nonneg (u (k.val : ℤ))) (Finset.mem_univ _)
  set B : ℝ := ∑ k : Fin P, |u (k.val : ℤ)|
  have hsumm : Summable fun τ : ℤ ↦ g τ * u ((i.val : ℤ) - τ) := by
    refine Summable.of_norm_bounded (hg.norm.mul_left B) fun τ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hubdd _) (abs_nonneg _)
  let e : Fin P × ℤ ≃ ℤ :=
    ((Equiv.subLeft i).prodCongr (Equiv.refl ℤ)).trans (finProdIntEquiv P hP)
  have hsumm_prod : Summable fun c : Fin P × ℤ ↦ g (e c) * u ((i.val : ℤ) - e c) :=
    (e.summable_iff).mpr hsumm
  rw [← e.tsum_eq (fun τ ↦ g τ * u ((i.val : ℤ) - τ)), hsumm_prod.tsum_prod]
  simp only [tsum_fintype]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm : ∀ m : ℤ,
      g (e (j, m)) * u ((i.val : ℤ) - e (j, m)) =
        g (((i - j : Fin P).val : ℤ) + m * (P : ℤ)) * u (j.val : ℤ) := by
    intro m
    change g (((i - j : Fin P).val : ℤ) + m * (P : ℤ)) *
      u ((i.val : ℤ) - (((i - j : Fin P).val : ℤ) + m * (P : ℤ))) = _
    congr 1
    set s : ℤ := ((i - j : Fin P).val : ℤ) + (j.val : ℤ)
    have hmod_eq : s % (P : ℤ) = (i.val : ℤ) := by
      have h1 : ((i - j) + j : Fin P).val = i.val := by simp
      have h2 : (((i - j : Fin P).val + j.val) % P : ℕ) = i.val := by rwa [Fin.val_add] at h1
      simpa [s, Nat.cast_add] using congrArg (fun n : ℕ ↦ (n : ℤ)) h2
    have hs : s % (P : ℤ) + s / (P : ℤ) * (P : ℤ) = s := by
      rw [mul_comm]; exact Int.emod_add_mul_ediv s P
    have hdiff : (i.val : ℤ) - (((i - j : Fin P).val : ℤ) + m * (P : ℤ)) =
        (j.val : ℤ) + (-(s / (P : ℤ)) - m) * (P : ℤ) := by
      have hsp : (i.val : ℤ) = s - s / (P : ℤ) * (P : ℤ) := by linarith
      rw [hsp]; dsimp [s]; ring
    rw [hdiff]; exact hu.shift_mul _ _
  simp_rw [hterm]
  rw [tsum_mul_right]

/-- For a causal summable real impulse response `g`, the periodic summation `periodicSum g P r`
equals `freqCirculantVec (transferFun g) P (-r)` (Section II, line 232, under the
`e^{+2π i m k / P}` inverse-DFT sign convention of `freqCirculantVec`). -/
theorem periodicSum_eq_freqCirculantVec_neg {P : ℕ} (hP : 0 < P) {g : ℤ → ℝ}
    (hg : Summable g) (hg_causal : ∀ τ : ℤ, τ < 0 → g τ = 0) (r : Fin P) :
    (periodicSum g P r : ℂ) = freqCirculantVec (transferFun g) P (-r) := by
  let _ : NeZero P := ⟨hP.ne'⟩
  have hP0 : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  have hPpos : (0 : ℤ) < P := Nat.cast_pos.mpr hP
  symm
  simp only [freqCirculantVec_def, transferFun_def, Finset.mul_sum]
  have hsumm_nat : Summable fun t : ℕ ↦ (g (t : ℤ) : ℂ) :=
    Complex.summable_ofReal.mpr (hg.comp_injective Nat.cast_injective)
  have hsumm_base : ∀ k : Fin P, Summable fun t : ℕ ↦
      (g (t : ℤ) : ℂ) * (dftRoot P k.val 1) ^ (-(t : ℤ)) := by
    intro k
    refine Summable.of_norm_bounded hsumm_nat.norm fun t ↦ ?_
    have hexp2 : ‖(dftRoot P k.val 1) ^ (-(t : ℤ))‖ = 1 := by
      rw [norm_zpow]; simp only [dftRoot_def, Nat.cast_one, mul_one]
      have harg : -2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) / (P : ℂ) =
          ((-2 * Real.pi * (k.val : ℝ) / (P : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I, one_zpow]
    rw [norm_mul, hexp2, mul_one]
  have hsumm_k : ∀ k : Fin P, Summable fun t : ℕ ↦
      (1 / (P : ℂ)) *
        (Complex.exp (2 * Real.pi * Complex.I * ((-r).val : ℂ) * (k.val : ℂ) / (P : ℂ)) *
          ((g (t : ℤ) : ℂ) * (dftRoot P k.val 1) ^ (-(t : ℤ)))) := by
    intro k
    simpa only [mul_assoc] using (hsumm_base k).mul_left
      ((1 / (P : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((-r).val : ℂ) * (k.val : ℂ) / (P : ℂ)))
  have hpush : ∑ k : Fin P,
      (1 / (P : ℂ)) *
        (Complex.exp (2 * Real.pi * Complex.I * ((-r).val : ℂ) * (k.val : ℂ) / (P : ℂ)) *
          ∑' t : ℕ, (g (t : ℤ) : ℂ) * (dftRoot P k.val 1) ^ (-(t : ℤ))) =
      ∑ k : Fin P, ∑' t : ℕ, (1 / (P : ℂ)) *
        (Complex.exp (2 * Real.pi * Complex.I * ((-r).val : ℂ) * (k.val : ℂ) / (P : ℂ)) *
          ((g (t : ℤ) : ℂ) * (dftRoot P k.val 1) ^ (-(t : ℤ)))) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, ← (hsumm_base k).tsum_mul_left]
    simp only [mul_assoc]
  rw [hpush, ← Summable.tsum_finsetSum (fun k _ ↦ hsumm_k k)]
  have hterm : ∀ t : ℕ,
      ∑ k : Fin P, (1 / (P : ℂ)) *
        (Complex.exp (2 * Real.pi * Complex.I * ((-r).val : ℂ) * (k.val : ℂ) / (P : ℂ)) *
          ((g (t : ℤ) : ℂ) * (dftRoot P k.val 1) ^ (-(t : ℤ)))) =
      if P ∣ ((-r).val + t) then (g (t : ℤ) : ℂ) else 0 := by
    intro t
    let c : Fin P := ⟨((-r).val + t) % P, Nat.mod_lt _ hP⟩
    have hpull : ∑ k : Fin P, (1 / (P : ℂ)) *
        (Complex.exp (2 * Real.pi * Complex.I * ((-r).val : ℂ) * (k.val : ℂ) / (P : ℂ)) *
          ((g (t : ℤ) : ℂ) * (dftRoot P k.val 1) ^ (-(t : ℤ)))) =
        ((1 / (P : ℂ)) * (g (t : ℤ) : ℂ)) *
          ∑ k : Fin P, star (dftRoot P c.val k.val) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hpow : (dftRoot P k.val 1) ^ (-(t : ℤ)) =
          Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (k.val : ℂ) / (P : ℂ)) := by
        rw [zpow_neg, zpow_natCast, ← dftRoot_pow_right, dftRoot_def, ← Complex.exp_neg]
        congr 1; ring
      have hstar : star (dftRoot P c.val k.val) =
          Complex.exp (2 * Real.pi * Complex.I * ((-r).val : ℂ) * (k.val : ℂ) / (P : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (k.val : ℂ) / (P : ℂ)) := by
        rw [dftRoot_mod_left P ((-r).val + t) k.val hP, star_dftRoot, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hpow, hstar]; ring
    rw [hpull]
    have hsum_c : ∑ k : Fin P, star (dftRoot P c.val k.val) =
        if c.val = 0 then (P : ℂ) else 0 := by
      have h1 := congrArg star (sum_dftRoot_eq_ite hP c)
      rw [RCLike.star_def, map_sum] at h1
      simp only [← RCLike.star_def] at h1
      rw [h1]; split_ifs <;> simp
    rw [hsum_c]
    have hc0 : c.val = 0 ↔ P ∣ ((-r).val + t) := by
      simp only [c, Nat.dvd_iff_mod_eq_zero]
    by_cases hdvd : P ∣ ((-r).val + t)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hc0.mpr hdvd) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hdvd h), one_div, mul_comm ((P : ℂ)⁻¹),
        mul_assoc, inv_mul_cancel₀ hP0, mul_one]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hc0.mp h) hdvd),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hdvd), mul_zero]
  simp_rw [hterm]
  let emb : ℕ ↪ ℕ :=
    ⟨fun m ↦ r.val + m * P, fun m₁ m₂ h ↦ Nat.mul_right_cancel hP (Nat.add_left_cancel h)⟩
  have hrange : ∀ t : ℕ, (if P ∣ ((-r).val + t) then (g (t : ℤ) : ℂ) else 0) ≠ 0 →
      t ∈ Set.range emb := by
    intro t ht
    have hdvd : P ∣ ((-r).val + t) := by
      by_contra h
      rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)] at ht
      exact ht rfl
    have hmod_r : ((-r).val + r.val) % P = 0 := by
      have h1 : (-r + r : Fin P).val = 0 := by simp
      rwa [Fin.val_add] at h1
    have ht_mod : t % P = r.val := by
      have h1 : ((-r).val + t) % P = ((-r).val + r.val) % P := by
        rw [Nat.mod_eq_zero_of_dvd hdvd, hmod_r]
      have h2 : t % P = r.val % P := Nat.ModEq.add_left_cancel' (-r).val h1
      rwa [Nat.mod_eq_of_lt r.isLt] at h2
    refine ⟨t / P, ?_⟩
    change r.val + (t / P) * P = t
    rw [← ht_mod, mul_comm, Nat.mod_add_div]
  rw [← tsum_subtype_eq_of_support_subset (s := Set.range emb) fun t ht ↦ hrange t ht,
    ← (Equiv.ofInjective emb emb.injective).tsum_eq]
  have hemb_term : ∀ m : ℕ,
      (if P ∣ ((-r).val + emb m) then (g (emb m : ℤ) : ℂ) else 0) =
        (g ((r.val : ℤ) + (m : ℤ) * (P : ℤ)) : ℂ) := by
    intro m
    have hdvd : P ∣ ((-r).val + emb m) := by
      have h1 : (-r + r : Fin P).val = 0 := by simp
      rw [Fin.val_add] at h1
      have h3 : (-r).val + emb m = ((-r).val + r.val) + m * P := by
        change (-r).val + (r.val + m * P) = ((-r).val + r.val) + m * P
        ring
      rw [h3]; exact dvd_add (Nat.dvd_of_mod_eq_zero h1) (dvd_mul_left P m)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdvd h)]
    change (g ((r.val + m * P : ℕ) : ℤ) : ℂ) = _
    push_cast
    rfl
  rw [periodicSum_def, Complex.ofReal_tsum]
  let embZ : ℕ ↪ ℤ := ⟨Nat.cast, Nat.cast_injective⟩
  have hrhs : (∑' m : ℤ, (g ((r.val : ℤ) + m * (P : ℤ)) : ℂ)) =
      ∑' m : ℕ, (g ((r.val : ℤ) + (m : ℤ) * (P : ℤ)) : ℂ) := by
    rw [← tsum_subtype_eq_of_support_subset (s := Set.range embZ) fun m hm ↦ ?_,
      ← (Equiv.ofInjective embZ embZ.injective).tsum_eq]
    · rfl
    · by_contra hnot
      have hm_neg : m < 0 := by
        by_contra hge; push Not at hge; lift m to ℕ using hge; exact hnot ⟨m, rfl⟩
      have hlt : (r.val : ℤ) + m * (P : ℤ) < 0 := by
        have hm1 : m ≤ -1 := by omega
        have hmul : m * (P : ℤ) ≤ (-1) * (P : ℤ) := mul_le_mul_of_nonneg_right hm1 hPpos.le
        have hrlt : (r.val : ℤ) < P := Nat.cast_lt.mpr r.isLt
        linarith
      rw [Function.mem_support, hg_causal _ hlt, Complex.ofReal_zero] at hm; exact hm rfl
  rw [hrhs]
  congr 1
  ext m
  exact hemb_term m

/-- Equivalent form of `periodicSum_eq_freqCirculantVec_neg`: `freqCirculantVec (transferFun g) P r`
equals the periodic sum at `-r` in `Fin P`. -/
theorem freqCirculantVec_transferFun_eq_periodicSum_neg {P : ℕ} (hP : 0 < P) {g : ℤ → ℝ}
    (hg : Summable g) (hg_causal : ∀ τ : ℤ, τ < 0 → g τ = 0) (r : Fin P) :
    freqCirculantVec (transferFun g) P r = (periodicSum g P (-r) : ℂ) := by
  let _ : NeZero P := ⟨hP.ne'⟩
  have h := (periodicSum_eq_freqCirculantVec_neg hP hg hg_causal (-r)).symm
  rwa [neg_neg] at h

/-! ### Extreme Singular Values and Unit-Circle Limits -/

private lemma toEuclideanLin_eq_comp_unitary_diag {P : ℕ} {M U : Matrix (Fin P) (Fin P) ℂ}
    {d : Fin P → ℂ} (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1)
    (hM : M = Uᴴ * Matrix.diagonal d * U) :
    ∃ eU eUstar : EuclideanSpace ℂ (Fin P) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin P),
      M.toEuclideanLin =
        (eUstar : EuclideanSpace ℂ (Fin P) →ₗ[ℂ] EuclideanSpace ℂ (Fin P)) ∘ₗ
          ((Matrix.diagonal d).toEuclideanLin ∘ₗ
            (eU : EuclideanSpace ℂ (Fin P) →ₗ[ℂ] EuclideanSpace ℂ (Fin P))) := by
  have hmemU : U ∈ Matrix.unitaryGroup (Fin P) ℂ := ⟨hU₁, hU₂⟩
  have hmemUstar : Uᴴ ∈ Matrix.unitaryGroup (Fin P) ℂ := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]; exact hU₂
    · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]; exact hU₁
  refine ⟨Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨U, hmemU⟩,
    Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨Uᴴ, hmemUstar⟩, ?_⟩
  ext x i
  simp [hM, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.mulVec_mulVec]

private lemma singularValues_eq_of_unitary_diag {P : ℕ} {M U : Matrix (Fin P) (Fin P) ℂ}
    {d : Fin P → ℂ} (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1)
    (hM : M = Uᴴ * Matrix.diagonal d * U) :
    M.toEuclideanLin.singularValues = (Matrix.diagonal d).toEuclideanLin.singularValues := by
  obtain ⟨eU, eUstar, hlin⟩ := toEuclideanLin_eq_comp_unitary_diag hU₁ hU₂ hM
  rw [hlin, LinearMap.singularValues_linearIsometryEquiv_comp,
    LinearMap.singularValues_comp_linearIsometryEquiv]

private lemma rank_eq_card_nonzero_of_unitary_diag {P : ℕ} {M U : Matrix (Fin P) (Fin P) ℂ}
    {d : Fin P → ℂ} (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1)
    (hM : M = Uᴴ * Matrix.diagonal d * U) :
    M.rank = Fintype.card {k : Fin P // d k ≠ 0} := by
  obtain ⟨eU, eUstar, hlin⟩ := toEuclideanLin_eq_comp_unitary_diag hU₁ hU₂ hM
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin, hlin,
    LinearMap.range_comp, LinearMap.range_comp,
    ← (Submodule.equivMapOfInjective
      (eUstar : EuclideanSpace ℂ (Fin P) →ₗ[ℂ] EuclideanSpace ℂ (Fin P))
      eUstar.injective _).finrank_eq,
    show (eU : EuclideanSpace ℂ (Fin P) →ₗ[ℂ] EuclideanSpace ℂ (Fin P)).range = ⊤ from
      eU.toLinearEquiv.range,
    Submodule.map_top, ← Matrix.rank_eq_finrank_range_toEuclideanLin, Matrix.rank_diagonal]

/-- For a unitarily diagonalized matrix `M = Uᴴ diag(d) U`, the maximum singular value equals
`max_k ‖d k‖`. -/
theorem maxSingularValue_eq_sup_of_unitary_diag {P : ℕ} {M U : Matrix (Fin P) (Fin P) ℂ}
    {d : Fin P → ℂ} (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1)
    (hM : M = Uᴴ * Matrix.diagonal d * U) :
    maxSingularValue M = ((Finset.univ.sup fun k : Fin P ↦ ‖d k‖₊ : ℝ≥0) : ℝ) := by
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · simp [maxSingularValue_def, singularValueAt_def, LinearMap.singularValues_of_finrank_le]
  let _ : NeZero P := ⟨hP.ne'⟩
  let π : Equiv.Perm (Fin P) := Tuple.sortDesc (fun k : Fin P ↦ ‖d k‖)
  have hπ : Antitone fun k : Fin P ↦ ‖d (π k)‖ :=
    Tuple.antitone_sortDesc (fun k : Fin P ↦ ‖d k‖)
  have hsv : ∀ k : Fin P, singularValueAt M k.val = ‖d (π k)‖ := by
    intro k
    rw [singularValueAt_def, singularValues_eq_of_unitary_diag hU₁ hU₂ hM,
      Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin P) ℂ) d π hπ k
  rw [maxSingularValue_def, hsv ⟨0, hP⟩]
  refine le_antisymm ?_ ?_
  · rw [← coe_nnNorm]
    exact NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := fun k : Fin P ↦ ‖d k‖₊) (Finset.mem_univ (π ⟨0, hP⟩)))
  · have hnn : (Finset.univ.sup fun k : Fin P ↦ ‖d k‖₊ : ℝ≥0) ≤ ‖d (π ⟨0, hP⟩)‖₊ := by
      rw [Finset.sup_le_iff]
      intro k _
      rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]
      simpa using hπ (Fin.zero_le (π.symm k))
    simpa [coe_nnNorm] using NNReal.coe_le_coe.mpr hnn

/-- For a unitarily diagonalized matrix `M = Uᴴ diag(d) U`, the minimum positive singular
value `σ_r(M)` (`r = rank M`) is bounded above by `‖d k‖` for every nonzero eigenvalue `d k`. -/
theorem minPosSingularValue_le_of_unitary_diag {P : ℕ} {M U : Matrix (Fin P) (Fin P) ℂ}
    {d : Fin P → ℂ} (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1)
    (hM : M = Uᴴ * Matrix.diagonal d * U)
    (k : Fin P) (hk : d k ≠ 0) :
    minPosSingularValue M ≤ ‖d k‖ := by
  let π : Equiv.Perm (Fin P) := Tuple.sortDesc (fun j : Fin P ↦ ‖d j‖)
  have hπ : Antitone fun j : Fin P ↦ ‖d (π j)‖ :=
    Tuple.antitone_sortDesc (fun j : Fin P ↦ ‖d j‖)
  have hsv : ∀ j : Fin P, singularValueAt M j.val = ‖d (π j)‖ := by
    intro j
    rw [singularValueAt_def, singularValues_eq_of_unitary_diag hU₁ hU₂ hM,
      Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin P) ℂ) d π hπ j
  have hpos : 0 < M.toEuclideanLin.singularValues (π.symm k).val := by
    rw [← singularValueAt_def, hsv (π.symm k), Equiv.apply_symm_apply]
    exact norm_pos_iff.mpr hk
  have hj_lt : (π.symm k).val < M.rank := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
    rwa [LinearMap.singularValues_pos_iff_lt_finrank_range] at hpos
  rw [minPosSingularValue_def]
  calc singularValueAt M (M.rank - 1)
      ≤ singularValueAt M (π.symm k).val :=
        M.toEuclideanLin.singularValues_antitone (Nat.le_pred_of_lt hj_lt)
    _ = ‖d k‖ := by rw [hsv (π.symm k), Equiv.apply_symm_apply]

/-- For a nonzero unitarily diagonalized matrix `M = Uᴴ diag(d) U`, the minimum positive singular
value `σ_r(M)` equals `‖d k‖` for some index `k` with `d k ≠ 0`. -/
theorem exists_minPosSingularValue_eq_of_unitary_diag {P : ℕ} {M U : Matrix (Fin P) (Fin P) ℂ}
    {d : Fin P → ℂ} (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1)
    (hM : M = Uᴴ * Matrix.diagonal d * U) (hr : 0 < M.rank) :
    ∃ k : Fin P, d k ≠ 0 ∧ minPosSingularValue M = ‖d k‖ := by
  have hrP : M.rank ≤ P := by simpa using M.rank_le_card_height
  let π : Equiv.Perm (Fin P) := Tuple.sortDesc (fun j : Fin P ↦ ‖d j‖)
  have hπ : Antitone fun j : Fin P ↦ ‖d (π j)‖ :=
    Tuple.antitone_sortDesc (fun j : Fin P ↦ ‖d j‖)
  let kr : Fin P := ⟨M.rank - 1, lt_of_lt_of_le (Nat.sub_lt hr Nat.one_pos) hrP⟩
  have hsv : singularValueAt M kr.val = ‖d (π kr)‖ := by
    rw [singularValueAt_def, singularValues_eq_of_unitary_diag hU₁ hU₂ hM,
      Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin P) ℂ) d π hπ kr
  have hpos : 0 < minPosSingularValue M := by
    rw [minPosSingularValue_def, singularValueAt_def,
      LinearMap.singularValues_pos_iff_lt_finrank_range,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact Nat.sub_lt hr Nat.one_pos
  refine ⟨π kr, fun hd0 ↦ ?_, hsv⟩
  rw [minPosSingularValue_def, hsv, hd0, norm_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Property 2 (`\label{prope:transfer_fun_to_singular_value}`, `\eqref{eq:sigma_1_P}`):
`σ₁(H_{\bar g^P}) = max_{0 ≤ k < P} |G(e^{-2π i k / P})|`. -/
theorem maxSingularValue_circulant_freqCirculantVec {P : ℕ} (hP : 0 < P) (G : ℂ → ℂ) :
    maxSingularValue (Matrix.circulant (freqCirculantVec G P)) =
      ((Finset.univ.sup fun k : Fin P ↦ ‖G (dftRoot P k.val 1)‖₊ : ℝ≥0) : ℝ) :=
  maxSingularValue_eq_sup_of_unitary_diag
    (unitaryDftMatrix_conjTranspose_mul_self hP)
    (unitaryDftMatrix_mul_conjTranspose hP)
    (circulant_freqCirculantVec_eq_unitaryDft_conj hP G)

/-- Property 2 (`\label{prope:transfer_fun_to_singular_value}`, `\eqref{eq:sigma_r_P}`), upper
bound: `σ_r(H_{\bar g^P}) ≤ |G(e^{-2π i k / P})|` whenever `G(e^{-2π i k / P}) ≠ 0`. -/
theorem minPosSingularValue_circulant_freqCirculantVec_le {P : ℕ} (hP : 0 < P) (G : ℂ → ℂ)
    (k : Fin P) (hk : G (dftRoot P k.val 1) ≠ 0) :
    minPosSingularValue (Matrix.circulant (freqCirculantVec G P)) ≤
      ‖G (dftRoot P k.val 1)‖ :=
  minPosSingularValue_le_of_unitary_diag
    (unitaryDftMatrix_conjTranspose_mul_self hP)
    (unitaryDftMatrix_mul_conjTranspose hP)
    (circulant_freqCirculantVec_eq_unitaryDft_conj hP G) k hk

/-- Property 2 (`\label{prope:transfer_fun_to_singular_value}`, `\eqref{eq:sigma_r_P}`),
attainment: `σ_r(H_{\bar g^P}) = |G(e^{-2π i k / P})|` for some `k` with
`G(e^{-2π i k / P}) ≠ 0`. -/
theorem exists_minPosSingularValue_circulant_freqCirculantVec_eq {P : ℕ} (hP : 0 < P)
    (G : ℂ → ℂ) (hr : 0 < (Matrix.circulant (freqCirculantVec G P)).rank) :
    ∃ k : Fin P, G (dftRoot P k.val 1) ≠ 0 ∧
      minPosSingularValue (Matrix.circulant (freqCirculantVec G P)) =
        ‖G (dftRoot P k.val 1)‖ :=
  exists_minPosSingularValue_eq_of_unitary_diag
    (unitaryDftMatrix_conjTranspose_mul_self hP)
    (unitaryDftMatrix_mul_conjTranspose hP)
    (circulant_freqCirculantVec_eq_unitaryDft_conj hP G) hr

private lemma dftRoot_one_eq_exp_neg_I_mul {P : ℕ} (_hP : 0 < P) (k : Fin P) :
    dftRoot P k.val 1 =
      Complex.exp (-Complex.I * ((2 * Real.pi * (k.val : ℝ) / (P : ℝ) : ℝ) : ℂ)) := by
  rw [dftRoot_def]; congr 1; push_cast; ring

private lemma sampleFreq_mem_Icc {P : ℕ} (hP : 0 < P) (k : Fin P) :
    2 * Real.pi * (k.val : ℝ) / (P : ℝ) ∈ Set.Icc 0 (2 * Real.pi) := by
  have hPpos : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hPpos]
  have hk : (k.val : ℝ) ≤ P := (Nat.cast_lt.mpr k.isLt).le
  nlinarith [Real.pi_pos]

private lemma exists_sampleFreq_within_delta {ω₀ : ℝ} (hω₀ : ω₀ ∈ Set.Icc 0 (2 * Real.pi))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ P : ℕ, N ≤ P →
      0 < P ∧ ∃ k : Fin P, dist (2 * Real.pi * (k.val : ℝ) / (P : ℝ)) ω₀ < δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * Real.pi / δ)
  refine ⟨max N 1, fun P hP ↦ ?_⟩
  have hPpos : 0 < P := Nat.lt_of_lt_of_le Nat.one_pos ((le_max_right N 1).trans hP)
  have hP' : (0 : ℝ) < P := Nat.cast_pos.mpr hPpos
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hP_gt : 2 * Real.pi / δ < (P : ℝ) :=
    lt_of_lt_of_le hN (Nat.cast_le.mpr ((le_max_left N 1).trans hP))
  have hstep_lt : 2 * Real.pi / (P : ℝ) < δ := by
    rw [div_lt_iff₀ hδ] at hP_gt; rw [div_lt_iff₀ hP']; linarith
  let idx : ℕ := min (Nat.floor (ω₀ * (P : ℝ) / (2 * Real.pi))) (P - 1)
  have hidx_lt : idx < P := Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hPpos Nat.one_pos)
  refine ⟨hPpos, ⟨idx, hidx_lt⟩, ?_⟩
  have hfl_nonneg : 0 ≤ ω₀ * (P : ℝ) / (2 * Real.pi) := by have := hω₀.1; positivity
  have hidx_le_fl : (idx : ℝ) ≤ ω₀ * (P : ℝ) / (2 * Real.pi) :=
    (Nat.cast_le.mpr (Nat.min_le_left _ _)).trans (Nat.floor_le hfl_nonneg)
  have hω_le_idx1 : ω₀ * (P : ℝ) / (2 * Real.pi) ≤ (idx : ℝ) + 1 := by
    by_cases hmin : Nat.floor (ω₀ * (P : ℝ) / (2 * Real.pi)) ≤ P - 1
    · rw [show idx = Nat.floor (ω₀ * (P : ℝ) / (2 * Real.pi)) from Nat.min_eq_left hmin]
      exact (Nat.lt_floor_add_one _).le
    · rw [show idx = P - 1 from Nat.min_eq_right (le_of_not_ge hmin),
        Nat.cast_sub (Nat.succ_le_of_lt hPpos), Nat.cast_one, sub_add_cancel, div_le_iff₀ h2pi]
      nlinarith [hω₀.2]
  have hstep_nonneg : 0 ≤ 2 * Real.pi / (P : ℝ) := by positivity
  rw [Real.dist_eq, abs_lt]
  dsimp only
  have h1 : ω₀ - 2 * Real.pi / (P : ℝ) ≤ 2 * Real.pi * (idx : ℝ) / (P : ℝ) := by
    rw [le_div_iff₀ hP', sub_mul, div_mul_cancel₀ _ hP'.ne']
    rw [div_le_iff₀ h2pi] at hω_le_idx1; nlinarith
  have h2 : 2 * Real.pi * (idx : ℝ) / (P : ℝ) ≤ ω₀ := by
    rw [div_le_iff₀ hP']; rw [le_div_iff₀ h2pi] at hidx_le_fl; nlinarith
  exact ⟨by linarith, by linarith⟩

/-- Unit-circle upper singular value limit (`\eqref{eq:max_G}`):
`lim_{P → ∞} σ₁(H_{\bar g^P}) = sup_{ω ∈ [0, 2π]} |G(e^{-i ω})|`. -/
theorem tendsto_maxSingularValue_circulant_freqCirculantVec (G : ℂ → ℂ)
    (hcont : ContinuousOn (fun ω : ℝ ↦ G (Complex.exp (-Complex.I * (ω : ℂ))))
      (Set.Icc 0 (2 * Real.pi))) :
    Filter.Tendsto
      (fun P : ℕ ↦ maxSingularValue (Matrix.circulant (freqCirculantVec G P)))
      Filter.atTop
      (nhds (sSup ((fun ω : ℝ ↦ ‖G (Complex.exp (-Complex.I * (ω : ℂ)))‖) ''
        Set.Icc 0 (2 * Real.pi)))) := by
  let φ : ℝ → ℝ := fun ω ↦ ‖G (Complex.exp (-Complex.I * (ω : ℂ)))‖
  have hcomp : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi)) := isCompact_Icc
  have hne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty := ⟨0, ⟨le_rfl, by positivity⟩⟩
  obtain ⟨ω₀, hω₀_mem, hω₀_max⟩ := hcomp.exists_isMaxOn hne hcont.norm
  have hsup_eq : sSup (φ '' Set.Icc 0 (2 * Real.pi)) = φ ω₀ :=
    le_antisymm (csSup_le (hne.image φ) (Set.forall_mem_image.mpr hω₀_max))
      (le_csSup (hcomp.image_of_continuousOn hcont.norm).bddAbove ⟨ω₀, hω₀_mem, rfl⟩)
  rw [hsup_eq, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_prop⟩ := (Metric.continuousOn_iff.mp hcont.norm) ω₀ hω₀_mem ε hε
  obtain ⟨N, hN⟩ := exists_sampleFreq_within_delta hω₀_mem hδ
  refine ⟨N, fun P hP ↦ ?_⟩
  obtain ⟨hPpos, k₀, hk₀⟩ := hN P hP
  have hupper : maxSingularValue (Matrix.circulant (freqCirculantVec G P)) ≤ φ ω₀ := by
    rw [maxSingularValue_circulant_freqCirculantVec hPpos G]
    have hnn : (Finset.univ.sup fun k : Fin P ↦ ‖G (dftRoot P k.val 1)‖₊ : ℝ≥0) ≤
        ‖G (Complex.exp (-Complex.I * (ω₀ : ℂ)))‖₊ := by
      rw [Finset.sup_le_iff]
      intro k _
      rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm, dftRoot_one_eq_exp_neg_I_mul hPpos k]
      exact hω₀_max (sampleFreq_mem_Icc hPpos k)
    simpa [φ, coe_nnNorm] using NNReal.coe_le_coe.mpr hnn
  have hφ_close := hδ_prop _ (sampleFreq_mem_Icc hPpos k₀) hk₀
  rw [Real.dist_eq, abs_lt] at hφ_close
  have hlower : φ (2 * Real.pi * (k₀.val : ℝ) / (P : ℝ)) ≤
      maxSingularValue (Matrix.circulant (freqCirculantVec G P)) := by
    rw [maxSingularValue_circulant_freqCirculantVec hPpos G]
    have hle : ‖G (dftRoot P k₀.val 1)‖₊ ≤
        (Finset.univ.sup fun k : Fin P ↦ ‖G (dftRoot P k.val 1)‖₊ : ℝ≥0) :=
      Finset.le_sup (f := fun k : Fin P ↦ ‖G (dftRoot P k.val 1)‖₊) (Finset.mem_univ k₀)
    have hcoe := NNReal.coe_le_coe.mpr hle
    rwa [coe_nnNorm, dftRoot_one_eq_exp_neg_I_mul hPpos k₀] at hcoe
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Unit-circle lower singular value limit (`\eqref{eq:min_G}`):
`lim_{P → ∞} σ_r(H_{\bar g^P}) = inf_{ω ∈ [0, 2π]} |G(e^{-i ω})|` when `G` has no unit-circle
zeros. -/
theorem tendsto_minPosSingularValue_circulant_freqCirculantVec (G : ℂ → ℂ)
    (hcont : ContinuousOn (fun ω : ℝ ↦ G (Complex.exp (-Complex.I * (ω : ℂ))))
      (Set.Icc 0 (2 * Real.pi)))
    (hne_zero : ∀ ω ∈ Set.Icc 0 (2 * Real.pi),
      G (Complex.exp (-Complex.I * (ω : ℂ))) ≠ 0) :
    Filter.Tendsto
      (fun P : ℕ ↦ minPosSingularValue (Matrix.circulant (freqCirculantVec G P)))
      Filter.atTop
      (nhds (sInf ((fun ω : ℝ ↦ ‖G (Complex.exp (-Complex.I * (ω : ℂ)))‖) ''
        Set.Icc 0 (2 * Real.pi)))) := by
  let φ : ℝ → ℝ := fun ω ↦ ‖G (Complex.exp (-Complex.I * (ω : ℂ)))‖
  have hcomp : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi)) := isCompact_Icc
  have hne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty := ⟨0, ⟨le_rfl, by positivity⟩⟩
  obtain ⟨ω₀, hω₀_mem, hω₀_min⟩ := hcomp.exists_isMinOn hne hcont.norm
  have hinf_eq : sInf (φ '' Set.Icc 0 (2 * Real.pi)) = φ ω₀ :=
    le_antisymm (csInf_le (hcomp.image_of_continuousOn hcont.norm).bddBelow ⟨ω₀, hω₀_mem, rfl⟩)
      (le_csInf (hne.image φ) (Set.forall_mem_image.mpr hω₀_min))
  rw [hinf_eq, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_prop⟩ := (Metric.continuousOn_iff.mp hcont.norm) ω₀ hω₀_mem ε hε
  obtain ⟨N, hN⟩ := exists_sampleFreq_within_delta hω₀_mem hδ
  refine ⟨N, fun P hP ↦ ?_⟩
  obtain ⟨hPpos, k₀, hk₀⟩ := hN P hP
  have hsample_ne : ∀ k : Fin P, G (dftRoot P k.val 1) ≠ 0 := fun k ↦ by
    rw [dftRoot_one_eq_exp_neg_I_mul hPpos k]; exact hne_zero _ (sampleFreq_mem_Icc hPpos k)
  have hrank : 0 < (Matrix.circulant (freqCirculantVec G P)).rank := by
    rw [rank_eq_card_nonzero_of_unitary_diag
      (unitaryDftMatrix_conjTranspose_mul_self hPpos)
      (unitaryDftMatrix_mul_conjTranspose hPpos)
      (circulant_freqCirculantVec_eq_unitaryDft_conj hPpos G)]
    exact Fintype.card_pos_iff.mpr ⟨⟨⟨0, hPpos⟩, hsample_ne ⟨0, hPpos⟩⟩⟩
  obtain ⟨k_att, _, hk_att⟩ :=
    exists_minPosSingularValue_circulant_freqCirculantVec_eq hPpos G hrank
  have hlower : φ ω₀ ≤ minPosSingularValue (Matrix.circulant (freqCirculantVec G P)) := by
    rw [hk_att, dftRoot_one_eq_exp_neg_I_mul hPpos k_att]
    exact hω₀_min (sampleFreq_mem_Icc hPpos k_att)
  have hφ_close := hδ_prop _ (sampleFreq_mem_Icc hPpos k₀) hk₀
  rw [Real.dist_eq, abs_lt] at hφ_close
  have hupper : minPosSingularValue (Matrix.circulant (freqCirculantVec G P)) ≤
      φ (2 * Real.pi * (k₀.val : ℝ) / (P : ℝ)) := by
    have hle :=
      minPosSingularValue_circulant_freqCirculantVec_le hPpos G k₀ (hsample_ne k₀)
    rwa [dftRoot_one_eq_exp_neg_I_mul hPpos k₀] at hle
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-! ### Induced Matrix Norms (`\label{prope:induced_norm_circ_mat}`) -/

/-- The induced matrix `2`-norm equals the maximum singular value `σ₁(M)`. -/
theorem inducedL2Norm_eq_maxSingularValue {P : ℕ} (M : Matrix (Fin P) (Fin P) ℂ) :
    inducedL2Norm M = maxSingularValue M := by
  rw [inducedL2Norm_def, maxSingularValue_def, singularValueAt_def]
  exact LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero M.toEuclideanLin

/-- Property 1, Item 1 (`\label{prop:induce_norm_1}`): `‖C(v)‖₂ = σ₁(C(v))`. -/
theorem circulant_inducedL2Norm_eq_maxSingularValue {P : ℕ} (v : Fin P → ℂ) :
    inducedL2Norm (Matrix.circulant v) = maxSingularValue (Matrix.circulant v) :=
  inducedL2Norm_eq_maxSingularValue (Matrix.circulant v)

/-- Property 1, Item 2 (`\label{prop:induce_norm_2}`): `‖C(v)‖_∞ = ‖v‖₁`. -/
theorem circulant_inducedLinftyNorm_eq_vecL1Norm {P : ℕ} (v : Fin P → ℂ) :
    inducedLinftyNorm (Matrix.circulant v) = vecL1Norm v := by
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · simp [inducedLinftyNorm_def, vecL1Norm_def]
  let _ : NeZero P := ⟨hP.ne'⟩
  have hrow : ∀ i : Fin P,
      (∑ j : Fin P, ‖Matrix.circulant v i j‖₊) = ∑ m : Fin P, ‖v m‖₊ := fun i ↦ by
    simp only [Matrix.circulant_apply]
    exact Equiv.sum_comp (Equiv.subLeft i) (fun m : Fin P ↦ ‖v m‖₊)
  rw [inducedLinftyNorm_def, vecL1Norm_def]
  simp_rw [hrow]
  rw [Finset.sup_const ⟨⟨0, hP⟩, Finset.mem_univ _⟩]
  simp [coe_nnNorm]

/-- Property 1, Item 3 (`\label{prop:induce_norm_3}`), lower bound: `P⁻¹ᐟ² ‖M‖_∞ ≤ ‖M‖₂`. -/
theorem one_div_sqrt_mul_inducedLinftyNorm_le_inducedL2Norm {P : ℕ} (hP : 0 < P)
    (M : Matrix (Fin P) (Fin P) ℂ) :
    (1 / Real.sqrt (P : ℝ)) * inducedLinftyNorm M ≤ inducedL2Norm M := by
  have hsqrt_pos : 0 < Real.sqrt (P : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hP)
  rw [one_div, inv_mul_le_iff₀ hsqrt_pos]
  have hrow : ∀ i : Fin P, ∑ j : Fin P, ‖M i j‖ ≤ Real.sqrt (P : ℝ) * inducedL2Norm M := by
    intro i
    let x : Fin P → ℂ := fun j ↦ if M i j = 0 then 0 else star (M i j) / (‖M i j‖ : ℂ)
    let x₂ : EuclideanSpace ℂ (Fin P) := WithLp.toLp 2 x
    have hx_norm : ‖x₂‖ ≤ Real.sqrt (P : ℝ) := by
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      calc ∑ j : Fin P, ‖x₂.ofLp j‖ ^ 2
          ≤ ∑ _ : Fin P, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
            dsimp [x₂, x]; split_ifs with h0
            · simp
            · have hn0 : (‖M i j‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr h0
              rw [norm_div, Complex.norm_conj, Complex.norm_real,
                Real.norm_of_nonneg (norm_nonneg _), div_self hn0, one_pow]
        _ = (P : ℝ) := by simp
    have hMx_entry : (M *ᵥ x) i = ((∑ j : Fin P, ‖M i j‖ : ℝ) : ℂ) := by
      simp only [Matrix.mulVec_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [x]; split_ifs with h0
      · simp [h0]
      · have hn0 : (‖M i j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
        rw [mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq,
          mul_div_cancel_right₀ _ hn0]
    have hMx_norm : ∑ j : Fin P, ‖M i j‖ ≤ ‖M.toEuclideanLin x₂‖ := by
      have h1 : ∑ j : Fin P, ‖M i j‖ = ‖(M.toEuclideanLin x₂).ofLp i‖ := by
        change ∑ j : Fin P, ‖M i j‖ = ‖(M *ᵥ x) i‖
        rw [hMx_entry, Complex.norm_real,
          Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
      rw [h1]
      exact PiLp.norm_apply_le (M.toEuclideanLin x₂) i
    calc ∑ j : Fin P, ‖M i j‖
        ≤ ‖M.toEuclideanLin x₂‖ := hMx_norm
      _ ≤ inducedL2Norm M * ‖x₂‖ := (M.toEuclideanLin.toContinuousLinearMap).le_opNorm x₂
      _ ≤ inducedL2Norm M * Real.sqrt (P : ℝ) :=
          mul_le_mul_of_nonneg_left hx_norm (inducedL2Norm_nonneg M)
      _ = Real.sqrt (P : ℝ) * inducedL2Norm M := mul_comm _ _
  have hnonneg : 0 ≤ Real.sqrt (P : ℝ) * inducedL2Norm M :=
    mul_nonneg hsqrt_pos.le (inducedL2Norm_nonneg M)
  rw [inducedLinftyNorm_def]
  set c : ℝ≥0 := ⟨Real.sqrt (P : ℝ) * inducedL2Norm M, hnonneg⟩
  change ((Finset.univ.sup fun i : Fin P ↦ ∑ j : Fin P, ‖M i j‖₊ : ℝ≥0) : ℝ) ≤ (c : ℝ)
  rw [NNReal.coe_le_coe, Finset.sup_le_iff]
  intro i _
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]
  simp only [coe_nnNorm]
  exact hrow i

/-- Property 1, Item 3 (`\label{prop:induce_norm_3}`), upper bound: `‖M‖₂ ≤ P¹ᐟ² ‖M‖_∞`. -/
theorem inducedL2Norm_le_sqrt_mul_inducedLinftyNorm {P : ℕ} (M : Matrix (Fin P) (Fin P) ℂ) :
    inducedL2Norm M ≤ Real.sqrt (P : ℝ) * inducedLinftyNorm M := by
  rw [inducedL2Norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Real.sqrt_nonneg _) (inducedLinftyNorm_nonneg M)) fun x₂ ↦ ?_
  have hrow_sum : ∀ i : Fin P, ∑ j : Fin P, ‖M i j‖ ≤ inducedLinftyNorm M := fun i ↦ by
    have hle : (∑ j : Fin P, ‖M i j‖₊) ≤
        (Finset.univ.sup fun r : Fin P ↦ ∑ j : Fin P, ‖M r j‖₊ : ℝ≥0) :=
      Finset.le_sup (f := fun r : Fin P ↦ ∑ j : Fin P, ‖M r j‖₊) (Finset.mem_univ i)
    simpa [inducedLinftyNorm_def, coe_nnNorm] using NNReal.coe_le_coe.mpr hle
  have hcomp : ∀ i : Fin P, ‖(M.toEuclideanLin x₂).ofLp i‖ ≤ inducedLinftyNorm M * ‖x₂‖ := fun i ↦
    calc ‖(M.toEuclideanLin x₂).ofLp i‖
        = ‖∑ j : Fin P, M i j * x₂.ofLp j‖ := rfl
      _ ≤ ∑ j : Fin P, ‖M i j * x₂.ofLp j‖ := norm_sum_le _ _
      _ = ∑ j : Fin P, ‖M i j‖ * ‖x₂.ofLp j‖ := by simp
      _ ≤ ∑ j : Fin P, ‖M i j‖ * ‖x₂‖ :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x₂ j)
            (norm_nonneg _)
      _ = (∑ j : Fin P, ‖M i j‖) * ‖x₂‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ inducedLinftyNorm M * ‖x₂‖ :=
          mul_le_mul_of_nonneg_right (hrow_sum i) (norm_nonneg _)
  have hsq : ‖M.toEuclideanLin x₂‖ ^ 2 ≤
      (Real.sqrt (P : ℝ) * inducedLinftyNorm M * ‖x₂‖) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    calc ∑ i : Fin P, ‖(M.toEuclideanLin x₂).ofLp i‖ ^ 2
        ≤ ∑ _ : Fin P, (inducedLinftyNorm M * ‖x₂‖) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcomp i) 2
      _ = (P : ℝ) * (inducedLinftyNorm M * ‖x₂‖) ^ 2 := by simp
      _ = (Real.sqrt (P : ℝ) * inducedLinftyNorm M * ‖x₂‖) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg P)]; ring
  rw [LinearMap.coe_toContinuousLinearMap']
  nlinarith [norm_nonneg (M.toEuclideanLin x₂),
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg (P : ℝ)) (inducedLinftyNorm_nonneg M))
      (norm_nonneg x₂)]

/-- Property 1, Item 4 (`\label{prop:induce_norm_4}`): for `0 < P` and `1 ≤ p < ∞`,
`σ₁(C(v)) ≤ ‖C(v)‖_p`. -/
theorem maxSingularValue_circulant_le_inducedLpNorm {P : ℕ} (hP : 0 < P) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (_hp : p ≠ ⊤) (v : Fin P → ℂ) :
    maxSingularValue (Matrix.circulant v) ≤ inducedLpNorm p (Matrix.circulant v) := by
  let _ : NeZero P := ⟨hP.ne'⟩
  rw [maxSingularValue_eq_sup_of_unitary_diag
    (unitaryDftMatrix_conjTranspose_mul_self hP)
    (unitaryDftMatrix_mul_conjTranspose hP)
    (circulant_eq_unitaryDft_conj hP v)]
  have hbound : ∀ k : Fin P,
      ‖circulantDftEigenvalues v k‖ ≤ inducedLpNorm p (Matrix.circulant v) := by
    intro k
    let w : Fin P → ℂ := fun n ↦ star (dftRoot P k.val n.val)
    let x : PiLp p (fun _ : Fin P ↦ ℂ) := WithLp.toLp p w
    have hwnorm : ∀ n : Fin P, ‖w n‖ = 1 := fun n ↦ by
      dsimp [w]
      rw [← Complex.norm_conj, ← RCLike.star_def, star_star, dftRoot_def]
      have harg : -2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (n.val : ℂ) / (P : ℂ) =
          ((-2 * Real.pi * (k.val : ℝ) * (n.val : ℝ) / (P : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have hx_ne : x ≠ 0 := fun hx0 ↦ by
      have h0 : w ⟨0, hP⟩ = 0 := by
        simpa [x] using congrArg (fun y : PiLp p (fun _ : Fin P ↦ ℂ) ↦ y.ofLp ⟨0, hP⟩) hx0
      have hnorm0 := hwnorm ⟨0, hP⟩
      rw [h0, norm_zero] at hnorm0
      exact zero_ne_one hnorm0
    have heig : piLpMulVecLin p (Matrix.circulant v) x = circulantDftEigenvalues v k • x := by
      ext i
      change ((Matrix.circulant v).mulVec x.ofLp) i = (circulantDftEigenvalues v k • x).ofLp i
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_apply, dotProduct,
        circulantDftEigenvalues_apply, Finset.sum_mul]
      refine Eq.trans ?_ (Equiv.sum_comp (Equiv.subLeft i) (fun m : Fin P ↦
        v m * dftRoot P k.val m.val * w i))
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [x, w]
      simp only [Equiv.subLeft_apply, ← RCLike.star_def]
      have hroot : star (dftRoot P k.val j.val) =
          dftRoot P k.val (i - j).val * star (dftRoot P k.val i.val) := by
        have h1 : dftRoot P k.val (i - j).val * dftRoot P k.val j.val = dftRoot P k.val i.val := by
          rw [dftRoot_mul_dftRoot_right, ← dftRoot_mod_right P k.val _ hP]
          have hadd : ((i - j) + j : Fin P).val = i.val := by simp
          rw [Fin.val_add] at hadd
          rw [hadd]
        have hunit : dftRoot P k.val (i - j).val * star (dftRoot P k.val (i - j).val) = 1 := by
          rw [star_dftRoot, dftRoot_def, ← Complex.exp_add]
          have hzero : -2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) *
              ((i - j).val : ℂ) / (P : ℂ) +
              2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) *
              ((i - j).val : ℂ) / (P : ℂ) = 0 := by ring
          rw [hzero, Complex.exp_zero]
        calc star (dftRoot P k.val j.val)
            = star (dftRoot P k.val j.val) *
                (dftRoot P k.val (i - j).val * star (dftRoot P k.val (i - j).val)) := by
              rw [hunit, mul_one]
          _ = dftRoot P k.val (i - j).val *
                star (dftRoot P k.val (i - j).val * dftRoot P k.val j.val) := by
              rw [star_mul]; ring
          _ = dftRoot P k.val (i - j).val * star (dftRoot P k.val i.val) := by rw [h1]
      rw [hroot]; ring
    have hop := (piLpMulVecLin p (Matrix.circulant v)).toContinuousLinearMap.le_opNorm x
    rw [LinearMap.coe_toContinuousLinearMap', heig, norm_smul, ← inducedLpNorm_def] at hop
    exact le_of_mul_le_mul_right hop (norm_pos_iff.mpr hx_ne)
  have hnonneg : 0 ≤ inducedLpNorm p (Matrix.circulant v) := norm_nonneg _
  set c : ℝ≥0 := ⟨inducedLpNorm p (Matrix.circulant v), hnonneg⟩
  change ((Finset.univ.sup fun k : Fin P ↦ ‖circulantDftEigenvalues v k‖₊ : ℝ≥0) : ℝ) ≤ (c : ℝ)
  rw [NNReal.coe_le_coe, Finset.sup_le_iff]
  intro k _
  rw [← NNReal.coe_le_coe]
  exact hbound k

/-! ### Circulant Pseudoinverse, Kernel, and Range Norm Bounds -/

private lemma pinv_eq_unitary_diag_inv {P : ℕ} {M U : Matrix (Fin P) (Fin P) ℂ}
    {d : Fin P → ℂ} (hU₂ : U * Uᴴ = 1)
    (hM : M = Uᴴ * Matrix.diagonal d * U) :
    M.pinv = Uᴴ * Matrix.diagonal (fun k ↦ (d k)⁻¹) * U := by
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff, hM]
  set D := Matrix.diagonal d
  set D' := Matrix.diagonal (fun k ↦ (d k)⁻¹)
  have hDD'D : D * D' * D = D := by
    ext i j; simp only [D, D', Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij; by_cases hdi : d i = 0 <;> simp [hdi, mul_inv_cancel₀]
    · rfl
  have hD'DD' : D' * D * D' = D' := by
    ext i j; simp only [D, D', Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij; by_cases hdi : d i = 0 <;> simp [hdi, inv_mul_cancel₀]
    · rfl
  have hconj : ∀ A : Matrix (Fin P) (Fin P) ℂ, A.IsHermitian → (Uᴴ * A * U).IsHermitian := by
    intro A hA
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]
  have hDD'_herm : (D * D').IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hdi : d i = 0 <;>
        simp [D, D', Matrix.diagonal_mul_diagonal, hdi, mul_inv_cancel₀]
    · have hji : j ≠ i := Ne.symm hij
      simp [D, D', Matrix.diagonal_mul_diagonal, hij, hji]
  have hD'D_herm : (D' * D).IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hdi : d i = 0 <;>
        simp [D, D', Matrix.diagonal_mul_diagonal, hdi, inv_mul_cancel₀]
    · have hji : j ≠ i := Ne.symm hij
      simp [D, D', Matrix.diagonal_mul_diagonal, hij, hji]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (Uᴴ * D * U) * (Uᴴ * D' * U) * (Uᴴ * D * U)
        = Uᴴ * D * (U * Uᴴ) * D' * (U * Uᴴ) * D * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (D * D' * D) * U := by rw [hU₂]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = Uᴴ * D * U := by rw [hDD'D]
  · calc (Uᴴ * D' * U) * (Uᴴ * D * U) * (Uᴴ * D' * U)
        = Uᴴ * D' * (U * Uᴴ) * D * (U * Uᴴ) * D' * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (D' * D * D') * U := by rw [hU₂]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = Uᴴ * D' * U := by rw [hD'DD']
  · have hprod : (Uᴴ * D * U) * (Uᴴ * D' * U) = Uᴴ * (D * D') * U := by
      calc (Uᴴ * D * U) * (Uᴴ * D' * U)
          = Uᴴ * D * (U * Uᴴ) * D' * U := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * (D * D') * U := by rw [hU₂]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [hprod]; exact hconj (D * D') hDD'_herm
  · have hprod : (Uᴴ * D' * U) * (Uᴴ * D * U) = Uᴴ * (D' * D) * U := by
      calc (Uᴴ * D' * U) * (Uᴴ * D * U)
          = Uᴴ * D' * (U * Uᴴ) * D * U := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * (D' * D) * U := by rw [hU₂]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [hprod]; exact hconj (D' * D) hD'D_herm

/-- The Moore–Penrose pseudoinverse of `H_{\bar g^P}` is the circulant matrix
`H_{\tilde g^P}` (`\eqref{eq:cal_g_P_pinv}`). -/
theorem circulant_pinv_eq_circulant_pinvVec {P : ℕ} (hP : 0 < P) (G : ℂ → ℂ) :
    (Matrix.circulant (freqCirculantVec G P)).pinv =
      Matrix.circulant (pinvCirculantVec G P) := by
  rw [pinv_eq_unitary_diag_inv
    (unitaryDftMatrix_mul_conjTranspose hP)
    (circulant_freqCirculantVec_eq_unitaryDft_conj hP G)]
  have hpinv : pinvCirculantVec G P = freqCirculantVec (fun z ↦ (G z)⁻¹) P := rfl
  rw [hpinv, circulant_freqCirculantVec_eq_unitaryDft_conj hP]
  rfl

/-- Reciprocal singular value identity `σ₁(H†) = σ_r(H)⁻¹` (`\eqref{eq:singular_relationship}`). -/
theorem maxSingularValue_circulant_pinv {P : ℕ} (hP : 0 < P) (v : Fin P → ℂ)
    (hr : 0 < (Matrix.circulant v).rank) :
    maxSingularValue (Matrix.circulant v).pinv =
      (minPosSingularValue (Matrix.circulant v))⁻¹ := by
  let U := unitaryDftMatrix P
  let d := circulantDftEigenvalues v
  have hU₁ := unitaryDftMatrix_conjTranspose_mul_self hP
  have hU₂ := unitaryDftMatrix_mul_conjTranspose hP
  have hM := circulant_eq_unitaryDft_conj hP v
  have hMpinv : (Matrix.circulant v).pinv = Uᴴ * Matrix.diagonal (fun k ↦ (d k)⁻¹) * U :=
    pinv_eq_unitary_diag_inv hU₂ hM
  have hmin_pos : 0 < minPosSingularValue (Matrix.circulant v) := by
    rw [minPosSingularValue_def, singularValueAt_def,
      LinearMap.singularValues_pos_iff_lt_finrank_range,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact Nat.sub_lt hr Nat.one_pos
  rw [maxSingularValue_eq_sup_of_unitary_diag hU₁ hU₂ hMpinv]
  refine le_antisymm ?_ ?_
  · set c : ℝ≥0 := ⟨(minPosSingularValue (Matrix.circulant v))⁻¹, inv_nonneg.mpr hmin_pos.le⟩
    change ((Finset.univ.sup fun k : Fin P ↦ ‖(d k)⁻¹‖₊ : ℝ≥0) : ℝ) ≤ (c : ℝ)
    rw [NNReal.coe_le_coe, Finset.sup_le_iff]
    intro k _
    rw [← NNReal.coe_le_coe, coe_nnNorm, norm_inv]
    by_cases hdk : d k = 0
    · simp [hdk]
    · exact inv_anti₀ hmin_pos (minPosSingularValue_le_of_unitary_diag hU₁ hU₂ hM k hdk)
  · obtain ⟨k₀, _, hk₀⟩ := exists_minPosSingularValue_eq_of_unitary_diag hU₁ hU₂ hM hr
    have hle : ‖(d k₀)⁻¹‖₊ ≤ (Finset.univ.sup fun k : Fin P ↦ ‖(d k)⁻¹‖₊ : ℝ≥0) :=
      Finset.le_sup (f := fun k : Fin P ↦ ‖(d k)⁻¹‖₊) (Finset.mem_univ k₀)
    have hcoe := NNReal.coe_le_coe.mpr hle
    rw [coe_nnNorm, norm_inv, ← hk₀] at hcoe
    exact hcoe

/-- Reciprocal singular value identity `σ_r(H†) = σ₁(H)⁻¹` (`\eqref{eq:singular_relationship}`). -/
theorem minPosSingularValue_circulant_pinv {P : ℕ} (hP : 0 < P) (v : Fin P → ℂ)
    (hr : 0 < (Matrix.circulant v).rank) :
    minPosSingularValue (Matrix.circulant v).pinv =
      (maxSingularValue (Matrix.circulant v))⁻¹ := by
  let U := unitaryDftMatrix P
  let d := circulantDftEigenvalues v
  have hU₁ := unitaryDftMatrix_conjTranspose_mul_self hP
  have hU₂ := unitaryDftMatrix_mul_conjTranspose hP
  have hM := circulant_eq_unitaryDft_conj hP v
  have hMpinv : (Matrix.circulant v).pinv = Uᴴ * Matrix.diagonal (fun k ↦ (d k)⁻¹) * U :=
    pinv_eq_unitary_diag_inv hU₂ hM
  have hrank_pinv : 0 < (Matrix.circulant v).pinv.rank := by rwa [Matrix.rank_pinv]
  have hmax_pos : 0 < maxSingularValue (Matrix.circulant v) := by
    rw [maxSingularValue_def, singularValueAt_def,
      LinearMap.singularValues_pos_iff_lt_finrank_range,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact hr
  refine le_antisymm ?_ ?_
  · obtain ⟨k₀, _, hk₀_max⟩ := Finset.exists_max_image Finset.univ
      (fun k : Fin P ↦ ‖d k‖) ⟨⟨0, hP⟩, Finset.mem_univ _⟩
    have hmax_eq : maxSingularValue (Matrix.circulant v) = ‖d k₀‖ := by
      rw [maxSingularValue_eq_sup_of_unitary_diag hU₁ hU₂ hM]
      dsimp [d]
      refine le_antisymm ?_ ?_
      · set c : ℝ≥0 := ⟨‖circulantDftEigenvalues v k₀‖, norm_nonneg _⟩
        change ((Finset.univ.sup fun k : Fin P ↦ ‖circulantDftEigenvalues v k‖₊ : ℝ≥0) : ℝ) ≤
          (c : ℝ)
        rw [NNReal.coe_le_coe, Finset.sup_le_iff]
        intro k _
        rw [← NNReal.coe_le_coe]
        exact hk₀_max k (Finset.mem_univ k)
      · have hle : ‖circulantDftEigenvalues v k₀‖₊ ≤
            (Finset.univ.sup fun k : Fin P ↦ ‖circulantDftEigenvalues v k‖₊ : ℝ≥0) :=
          Finset.le_sup (f := fun k : Fin P ↦ ‖circulantDftEigenvalues v k‖₊)
            (Finset.mem_univ k₀)
        simpa [coe_nnNorm] using NNReal.coe_le_coe.mpr hle
    have hdk₀_ne : (d k₀)⁻¹ ≠ 0 := by
      apply inv_ne_zero
      intro h0; rw [hmax_eq, h0, norm_zero] at hmax_pos; exact lt_irrefl 0 hmax_pos
    calc minPosSingularValue (Matrix.circulant v).pinv
        ≤ ‖(d k₀)⁻¹‖ :=
          minPosSingularValue_le_of_unitary_diag hU₁ hU₂ hMpinv k₀ hdk₀_ne
      _ = (maxSingularValue (Matrix.circulant v))⁻¹ := by rw [norm_inv, hmax_eq]
  · obtain ⟨k₁, hdk₁_inv, hk₁⟩ :=
      exists_minPosSingularValue_eq_of_unitary_diag hU₁ hU₂ hMpinv hrank_pinv
    have hdk₁_ne : d k₁ ≠ 0 := fun h0 ↦ hdk₁_inv (by simp [h0])
    have hdk₁_le : ‖d k₁‖ ≤ maxSingularValue (Matrix.circulant v) := by
      rw [maxSingularValue_eq_sup_of_unitary_diag hU₁ hU₂ hM]
      dsimp [d]
      have hle : ‖circulantDftEigenvalues v k₁‖₊ ≤
          (Finset.univ.sup fun k : Fin P ↦ ‖circulantDftEigenvalues v k‖₊ : ℝ≥0) :=
        Finset.le_sup (f := fun k : Fin P ↦ ‖circulantDftEigenvalues v k‖₊) (Finset.mem_univ k₁)
      simpa [coe_nnNorm] using NNReal.coe_le_coe.mpr hle
    rw [hk₁, norm_inv]
    exact inv_anti₀ (norm_pos_iff.mpr hdk₁_ne) hdk₁_le

/-- Property 3 (`\label{prope:kernel_space_pinv}`): for `u ∈ range M`, `M† u = 0 ↔ u = 0`. -/
theorem mulVec_pinv_eq_zero_iff_of_mem_range {P : ℕ} (M : Matrix (Fin P) (Fin P) ℂ)
    {u : Fin P → ℂ} (hu : u ∈ LinearMap.range M.mulVecLin) :
    M.pinv.mulVec u = 0 ↔ u = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0]⟩
  obtain ⟨x, rfl⟩ := hu
  change M.pinv.mulVec (M.mulVec x) = 0 at h0
  change M.mulVec x = 0
  calc M.mulVec x
      = (M * M.pinv * M).mulVec x := by rw [Matrix.mul_pinv_mul_self]
    _ = M.mulVec (M.pinv.mulVec (M.mulVec x)) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = M.mulVec 0 := by rw [h0]
    _ = 0 := Matrix.mulVec_zero _

private lemma vecL2Norm_eq_norm_toLp {P : ℕ} (w : Fin P → ℂ) :
    vecL2Norm w = ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin P))‖ := by
  rw [vecL2Norm_def, EuclideanSpace.norm_eq]

/-- Property 4 (`\label{prope:norm_bound_pinv}`, `\eqref{eq:singular_range_pinv}`), lower bound:
`(1 / σ₁(H)) ‖u‖₂ ≤ ‖H† u‖₂` for `u ∈ range H`. -/
theorem one_div_maxSingularValue_mul_vecL2Norm_le_pinv {P : ℕ} (v : Fin P → ℂ)
    (hr : 0 < (Matrix.circulant v).rank) {u : Fin P → ℂ}
    (hu : u ∈ LinearMap.range (Matrix.circulant v).mulVecLin) :
    (1 / maxSingularValue (Matrix.circulant v)) * vecL2Norm u ≤
      vecL2Norm ((Matrix.circulant v).pinv.mulVec u) := by
  let M := Matrix.circulant v
  have hmax_pos : 0 < maxSingularValue M := by
    rw [maxSingularValue_def, singularValueAt_def,
      LinearMap.singularValues_pos_iff_lt_finrank_range,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact hr
  obtain ⟨x, rfl⟩ := hu
  have hreproj : M.mulVec (M.pinv.mulVec (M.mulVec x)) = M.mulVec x := by
    calc M.mulVec (M.pinv.mulVec (M.mulVec x))
        = (M * M.pinv * M).mulVec x := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = M.mulVec x := by rw [Matrix.mul_pinv_mul_self]
  have hop := M.toEuclideanLin.toContinuousLinearMap.le_opNorm
    (WithLp.toLp 2 (M.pinv.mulVec (M.mulVec x)))
  rw [LinearMap.coe_toContinuousLinearMap', ← inducedL2Norm_def,
    inducedL2Norm_eq_maxSingularValue] at hop
  have hleft : ‖M.toEuclideanLin (WithLp.toLp 2 (M.pinv.mulVec (M.mulVec x)))‖ =
      vecL2Norm (M.mulVec x) := by
    rw [← vecL2Norm_eq_norm_toLp]
    change vecL2Norm (M.mulVec (M.pinv.mulVec (M.mulVec x))) = vecL2Norm (M.mulVec x)
    rw [hreproj]
  rw [hleft, ← vecL2Norm_eq_norm_toLp] at hop
  rw [one_div, inv_mul_le_iff₀ hmax_pos]
  exact hop

/-- Property 4 (`\label{prope:norm_bound_pinv}`, `\eqref{eq:singular_range_pinv}`), upper bound:
`‖H† u‖₂ ≤ (1 / σ_r(H)) ‖u‖₂` for `u ∈ range H`. -/
theorem vecL2Norm_pinv_mulVec_le_one_div_minPosSingularValue {P : ℕ} (hP : 0 < P) (v : Fin P → ℂ)
    (hr : 0 < (Matrix.circulant v).rank) {u : Fin P → ℂ}
    (_hu : u ∈ LinearMap.range (Matrix.circulant v).mulVecLin) :
    vecL2Norm ((Matrix.circulant v).pinv.mulVec u) ≤
      (1 / minPosSingularValue (Matrix.circulant v)) * vecL2Norm u := by
  let M := Matrix.circulant v
  have hop := M.pinv.toEuclideanLin.toContinuousLinearMap.le_opNorm (WithLp.toLp 2 u)
  rw [LinearMap.coe_toContinuousLinearMap', ← inducedL2Norm_def,
    inducedL2Norm_eq_maxSingularValue, maxSingularValue_circulant_pinv hP v hr,
    ← one_div] at hop
  have hleft : ‖M.pinv.toEuclideanLin (WithLp.toLp 2 u)‖ = vecL2Norm (M.pinv.mulVec u) := by
    rw [← vecL2Norm_eq_norm_toLp]; rfl
  rwa [hleft, ← vecL2Norm_eq_norm_toLp] at hop

end Papers.arxiv_2609_14336
