module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lusine Poghosyan, Anna Manucharyan,
   Mikayel Aramyan, Naira Hovakimyan, and Tigran Bakaryan, "Distributed MPC For Coordinated
   Path-Following", arXiv:2603.24748 (v1, DistributedMPCForCoordinated.tex),
   https://arxiv.org/abs/2603.24748v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2603_24748.MPCFormulation
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Spectral Radius Contraction of 2 × 2 Modes and Gelfand Power Bounds

This module formalizes the spectral radius analysis of the decoupled `2 × 2` modal transition
matrices `Q_i^h` associated with positive eigenvalues `λ_i > 0` of the random-walk normalized
Laplacian, together with geometric power bounds derived from Gelfand's spectral radius formula.

## Main declarations

- **Spectral radius of real `2 × 2` matrices and complexification**:
  `mat2SpectralRadius`, `mat2SpectralRadius_def`, `mat2SpectralRadius_nonneg`,
  `mem_spectrum_complexifyMat2_iff`, `mat2SpectralRadius_lt_one_of_trace_det`.
- **Trace, determinant, discriminant, and Lemma 1**:
  `modeMatrix_trace`, `modeMatrix_det`, `modeMatrix_det_eq_div`, `modeMatrix_discriminant`,
  `modeMatrix_spectralRadius_lt_one`, `exists_step_bound_modeMatrix_spectralRadius_lt_one`.
- **Gelfand's formula geometric matrix-power decay**:
  `exists_const_linfty_opNorm_pow_le`, `exists_uniform_const_modeMatrix_pow_le`.

## Source correspondence

Corresponds to Lemma 1 (`\label{lemma:rho}`, lines 709–814) and the Gelfand power-decay step of
Theorem 1 (lines 862–883) of `DistributedMPCForCoordinated.tex`
(`arXiv:2603.24748v1`):
- Characteristic polynomial, trace, determinant `\label{det_formula_lemma}`, discriminant
  `\label{discriminant_lemma}`, and two-case root modulus bound:
  `mem_spectrum_complexifyMat2_iff`, `mat2SpectralRadius_lt_one_of_trace_det`,
  `modeMatrix_trace`, `modeMatrix_det`, `modeMatrix_det_eq_div`, `modeMatrix_discriminant`,
  `modeMatrix_spectralRadius_lt_one`, `exists_step_bound_modeMatrix_spectralRadius_lt_one`.
- Gelfand's formula `lim_{k → ∞} ‖(Q_i^h)^k‖_∞^{1/k} = ρ(Q_i^h) < r_h` and uniform modal power
  bound `‖(Q_i^h)^k‖_∞ ≤ C_∞^h r_h^k` (lines 862–883):
  `exists_const_linfty_opNorm_pow_le`, `exists_uniform_const_modeMatrix_pow_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_24748

open Finset Filter Matrix SimpleGraph
open scoped Matrix.Norms.Operator NNReal Topology

/-! ### 1. Spectral Radius of Real 2 × 2 Matrices via Complex Spectrum -/

section Mat2SpectralRadius

/-- Spectral radius `ρ(M)` of a real `2 × 2` matrix `M`, defined via Gelfand's spectral radius
and coinciding with the maximum modulus of its complex eigenvalues. -/
noncomputable def mat2SpectralRadius (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  gelfandRadius M

/-- Definitional expansion of `mat2SpectralRadius`. -/
theorem mat2SpectralRadius_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    mat2SpectralRadius M = gelfandRadius M :=
  rfl

/-- Nonnegativity of `mat2SpectralRadius`. -/
theorem mat2SpectralRadius_nonneg (M : Matrix (Fin 2) (Fin 2) ℝ) :
    0 ≤ mat2SpectralRadius M :=
  gelfandRadius_nonneg M

private noncomputable def complexifyMat2 (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  M.map Complex.ofRealHom

private lemma linfty_opNorm_complexifyMat2 (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖complexifyMat2 M‖ = ‖M‖ := by
  simp only [Matrix.linfty_opNorm_def, complexifyMat2, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Complex.nnNorm_real]

private lemma isometry_complexifyMat2 :
    Isometry (complexifyMat2 : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℂ) := by
  refine Isometry.of_dist_eq fun A B ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : complexifyMat2 A - complexifyMat2 B = complexifyMat2 (A - B) := by
    ext i j
    simp [complexifyMat2]
  rw [hsub, linfty_opNorm_complexifyMat2]

private lemma gelfandRadius_complexifyMat2 (M : Matrix (Fin 2) (Fin 2) ℝ) :
    gelfandRadius (complexifyMat2 M) = mat2SpectralRadius M := by
  let f : Matrix (Fin 2) (Fin 2) ℝ →+* Matrix (Fin 2) (Fin 2) ℂ :=
    RingHom.mapMatrix Complex.ofRealHom
  have hf : (f : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℂ) = complexifyMat2 := rfl
  exact (hf ▸ isometry_complexifyMat2).gelfandRadius_map (f := f) M

/-- A complex number `z` lies in the spectrum of `M.map Complex.ofReal` if and only if it is a
root of the characteristic polynomial `z² - tr(M) z + det(M) = 0`. -/
theorem mem_spectrum_complexifyMat2_iff (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    z ∈ spectrum ℂ (M.map Complex.ofReal) ↔
      z ^ 2 - (M.trace : ℂ) * z + (M.det : ℂ) = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_ne_iff]
  have hdet :
      (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z - M.map Complex.ofReal).det =
        z ^ 2 - (M.trace : ℂ) * z + (M.det : ℂ) := by
    simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.algebraMap_eq_diagonal,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), Pi.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, Matrix.map_apply,
      Matrix.trace_fin_two, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  rw [hdet]

private lemma complex_quad_root_norm_lt_one {T D : ℝ}
    (hT : 0 < T) (hD0 : 0 < D) (hD1 : D < 1) (hTD : T < 1 + D)
    {z : ℂ} (hz : z ^ 2 - (T : ℂ) * z + (D : ℂ) = 0) :
    ‖z‖ < 1 := by
  by_cases hdisc : T ^ 2 - 4 * D < 0
  · have hre : z.re ^ 2 - z.im ^ 2 - T * z.re + D = 0 := by
      have h0 := congrArg Complex.re hz
      simp only [sq, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at h0
      linarith
    have him : (2 * z.re - T) * z.im = 0 := by
      have h0 := congrArg Complex.im hz
      simp only [sq, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im] at h0
      linarith
    have hy_ne : z.im ≠ 0 := by
      intro hy0
      rw [hy0] at hre
      nlinarith [sq_nonneg (2 * z.re - T)]
    have hx : 2 * z.re - T = 0 := (mul_eq_zero.mp him).resolve_right hy_ne
    have hnorm_sq : ‖z‖ ^ 2 = D := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith
    have hnorm_lt : ‖z‖ ^ 2 < 1 ^ 2 := by linarith
    nlinarith [norm_nonneg z]
  · push Not at hdisc
    set s : ℝ := Real.sqrt (T ^ 2 - 4 * D)
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
    have hs_sq : s ^ 2 = T ^ 2 - 4 * D := Real.sq_sqrt hdisc
    have hfactor :
        (z - (((T + s) / 2 : ℝ) : ℂ)) * (z - (((T - s) / 2 : ℝ) : ℂ)) = 0 := by
      have hid :
          (z - (((T + s) / 2 : ℝ) : ℂ)) * (z - (((T - s) / 2 : ℝ) : ℂ)) =
            z ^ 2 - (T : ℂ) * z + (((T ^ 2 - s ^ 2) / 4 : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hid, hs_sq]
      have hD_eq : (T ^ 2 - (T ^ 2 - 4 * D)) / 4 = D := by ring
      rw [hD_eq]
      exact hz
    have hT_lt_two : T < 2 := by linarith
    have hs_lt_T : s < T := by
      have : s ^ 2 < T ^ 2 := by linarith
      nlinarith
    have hs_lt_sub : s < 2 - T := by
      have : s ^ 2 < (2 - T) ^ 2 := by nlinarith
      nlinarith
    rcases mul_eq_zero.mp hfactor with hplus | hminus
    · have hz_eq : z = (((T + s) / 2 : ℝ) : ℂ) := sub_eq_zero.mp hplus
      rw [hz_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    · have hz_eq : z = (((T - s) / 2 : ℝ) : ℂ) := sub_eq_zero.mp hminus
      rw [hz_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith

/-- If a real `2 × 2` matrix `M` satisfies `0 < tr(M)`, `0 < det(M) < 1`, and `tr(M) < 1 + det(M)`,
then its spectral radius satisfies `mat2SpectralRadius M < 1`. -/
theorem mat2SpectralRadius_lt_one_of_trace_det (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hT : 0 < M.trace) (hD0 : 0 < M.det) (hD1 : M.det < 1) (hTD : M.trace < 1 + M.det) :
    mat2SpectralRadius M < 1 := by
  have hall : ∀ z ∈ spectrum ℂ (complexifyMat2 M), ‖z‖₊ < (1 : ℝ≥0) := by
    intro z hz
    change z ∈ spectrum ℂ (M.map Complex.ofReal) at hz
    rw [mem_spectrum_complexifyMat2_iff] at hz
    exact complex_quad_root_norm_lt_one hT hD0 hD1 hTD hz
  have hspec : spectralRadius ℂ (complexifyMat2 M) < (1 : ℝ≥0) :=
    spectrum.spectralRadius_lt_of_forall_lt (complexifyMat2 M) hall
  rw [spectrum.spectralRadius_eq_gelfandRadius, gelfandRadius_complexifyMat2] at hspec
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp (by simpa using hspec)

end Mat2SpectralRadius

/-! ### 2. Trace, Determinant, Discriminant, and Lemma 1 -/

section ModeMatrixContraction

/-- Trace formula `tr(Q_i^h) = 2 - h b^h - (h²/2) a^h λ_i`. -/
theorem modeMatrix_trace (w₁ w₂ w₃ lam h : ℝ) :
    (modeMatrix w₁ w₂ w₃ lam h).trace =
      2 - h * gainB w₁ w₂ w₃ h - (h ^ 2 / 2) * gainA w₁ w₂ w₃ h * lam := by
  simp only [Matrix.trace_fin_two, modeMatrix_apply_zero_zero, modeMatrix_apply_one_one]
  ring

/-- Determinant formula `det(Q_i^h) = 1 - h b^h + (h²/2) a^h λ_i`. -/
theorem modeMatrix_det (w₁ w₂ w₃ lam h : ℝ) :
    (modeMatrix w₁ w₂ w₃ lam h).det =
      1 - h * gainB w₁ w₂ w₃ h + (h ^ 2 / 2) * gainA w₁ w₂ w₃ h * lam := by
  simp only [Matrix.det_fin_two, modeMatrix_apply_zero_zero, modeMatrix_apply_zero_one,
    modeMatrix_apply_one_zero, modeMatrix_apply_one_one]
  ring

/-- Rational determinant formula `\label{det_formula_lemma}`:
`det(Q_i^h) = (w₃ + (w₁ h⁴ / 4)(λ_i - 1)) / (w₃ + w₂ h² + w₁ h⁴ / 4)`. -/
theorem modeMatrix_det_eq_div {w₁ w₂ w₃ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) (lam h : ℝ) :
    (modeMatrix w₁ w₂ w₃ lam h).det =
      (w₃ + w₁ * (h ^ 4 / 4) * (lam - 1)) / quadDenom w₁ w₂ w₃ h := by
  have hden := (quadDenom_pos hw₁ hw₂ hw₃ h).ne'
  rw [modeMatrix_det, gainA_def, gainB_def]
  simp only [quadDenom_def] at hden ⊢
  field_simp [hden]
  ring

/-- Characteristic polynomial discriminant formula `\label{discriminant_lemma}`:
`tr(Q_i^h)² - 4 det(Q_i^h) = (h b^h + (h²/2) a^h λ_i)² - 4 h² a^h λ_i`. -/
theorem modeMatrix_discriminant (w₁ w₂ w₃ lam h : ℝ) :
    (modeMatrix w₁ w₂ w₃ lam h).trace ^ 2 - 4 * (modeMatrix w₁ w₂ w₃ lam h).det =
      (h * gainB w₁ w₂ w₃ h + (h ^ 2 / 2) * gainA w₁ w₂ w₃ h * lam) ^ 2 -
        4 * h ^ 2 * gainA w₁ w₂ w₃ h * lam := by
  rw [modeMatrix_trace, modeMatrix_det]
  ring

/-- For `w₁, w₂, w₃ > 0`, `λ ∈ (0, 2]`, and any time step `h > 0` satisfying `w₁ h⁴ < 4 w₃`,
the spectral radius of `modeMatrix w₁ w₂ w₃ λ h` is strictly less than `1`. -/
theorem modeMatrix_spectralRadius_lt_one {w₁ w₂ w₃ lam h : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃)
    (hlam0 : 0 < lam) (hlam2 : lam ≤ 2) (hh0 : 0 < h) (hh4 : w₁ * h ^ 4 < 4 * w₃) :
    mat2SpectralRadius (modeMatrix w₁ w₂ w₃ lam h) < 1 := by
  have hden_pos := quadDenom_pos hw₁ hw₂ hw₃ h
  have hden_ne := hden_pos.ne'
  have ha_pos := gainA_pos hw₁ hw₂ hw₃ hh0.ne'
  have hh2_pos : 0 < h ^ 2 := sq_pos_of_ne_zero hh0.ne'
  have hh4_pos : 0 < h ^ 4 := pow_pos hh0 4
  have hw1h4_pos : 0 < w₁ * h ^ 4 := mul_pos hw₁ hh4_pos
  have hw2h2_pos : 0 < w₂ * h ^ 2 := mul_pos hw₂ hh2_pos
  have hD0 : 0 < (modeMatrix w₁ w₂ w₃ lam h).det := by
    rw [modeMatrix_det_eq_div hw₁ hw₂ hw₃]
    refine div_pos ?_ hden_pos
    have : 0 < w₁ * h ^ 4 * lam := mul_pos hw1h4_pos hlam0
    linarith
  have hD1 : (modeMatrix w₁ w₂ w₃ lam h).det < 1 := by
    rw [modeMatrix_det_eq_div hw₁ hw₂ hw₃, div_lt_one hden_pos, quadDenom_def]
    have : w₁ * h ^ 4 * lam ≤ w₁ * h ^ 4 * 2 := mul_le_mul_of_nonneg_left hlam2 hw1h4_pos.le
    linarith
  have hT : 0 < (modeMatrix w₁ w₂ w₃ lam h).trace := by
    rw [modeMatrix_trace, gainA_def, gainB_def]
    have hnum :
        2 - h * ((w₂ * h + w₁ * (h ^ 3 / 2)) / quadDenom w₁ w₂ w₃ h) -
          h ^ 2 / 2 * (w₁ * h ^ 2 / (2 * quadDenom w₁ w₂ w₃ h)) * lam =
        (2 * w₃ + w₂ * h ^ 2 - w₁ * (h ^ 4 / 4) * lam) / quadDenom w₁ w₂ w₃ h := by
      simp only [quadDenom_def] at hden_ne ⊢
      field_simp [hden_ne]
      ring
    rw [hnum]
    refine div_pos ?_ hden_pos
    have : w₁ * h ^ 4 * lam ≤ w₁ * h ^ 4 * 2 := mul_le_mul_of_nonneg_left hlam2 hw1h4_pos.le
    linarith
  have hTD : (modeMatrix w₁ w₂ w₃ lam h).trace < 1 + (modeMatrix w₁ w₂ w₃ lam h).det := by
    rw [modeMatrix_trace, modeMatrix_det]
    have : 0 < h ^ 2 * gainA w₁ w₂ w₃ h * lam := mul_pos (mul_pos hh2_pos ha_pos) hlam0
    linarith
  exact mat2SpectralRadius_lt_one_of_trace_det _ hT hD0 hD1 hTD

/-- **Lemma 1**: For every positive eigenvalue `λ_i > 0` (`λ_i ≤ 2`) of
`D⁻¹ L`, there exists `h_i > 0` such that for all `h ∈ (0, h_i)`, `ρ(Q_i^h) < 1`. -/
theorem exists_step_bound_modeMatrix_spectralRadius_lt_one {w₁ w₂ w₃ lam : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) (hlam0 : 0 < lam) (hlam2 : lam ≤ 2) :
    ∃ h₀ > 0, ∀ h : ℝ, 0 < h → h < h₀ →
      mat2SpectralRadius (modeMatrix w₁ w₂ w₃ lam h) < 1 := by
  refine ⟨min 1 (w₃ / (w₁ + 1)), lt_min zero_lt_one (div_pos hw₃ (by linarith)),
    fun h hh0 hhlt ↦ ?_⟩
  have hh_lt_one : h < 1 := lt_of_lt_of_le hhlt (min_le_left _ _)
  have hh_lt_ratio : h < w₃ / (w₁ + 1) := lt_of_lt_of_le hhlt (min_le_right _ _)
  have hh4_le_h : h ^ 4 ≤ h := by
    have hh2 : h ^ 2 ≤ h := by nlinarith
    have hh3 : h ^ 3 ≤ h := by nlinarith
    nlinarith
  have hh4 : w₁ * h ^ 4 < 4 * w₃ := by
    have h1 : h * (w₁ + 1) < w₃ := (lt_div_iff₀ (by linarith)).mp hh_lt_ratio
    nlinarith
  exact modeMatrix_spectralRadius_lt_one hw₁ hw₂ hw₃ hlam0 hlam2 hh0 hh4

end ModeMatrixContraction

/-! ### 3. Gelfand's Formula Geometric Matrix-Power Decay -/

section GelfandPowerBounds

/-- **Gelfand's formula geometric power bound**: If `mat2SpectralRadius M < r` with `0 < r`, then
there exists `C > 0` such that `‖M ^ k‖ ≤ C * r ^ k` for all `k : ℕ` in the `ℓ^∞` operator norm. -/
theorem exists_const_linfty_opNorm_pow_le (M : Matrix (Fin 2) (Fin 2) ℝ) {r : ℝ}
    (hr : 0 < r) (hspec : mat2SpectralRadius M < r) :
    ∃ C > 0, ∀ k : ℕ, ‖M ^ k‖ ≤ C * r ^ k := by
  have htend : Tendsto (fun k : ℕ ↦ ‖M ^ k‖ ^ (k : ℝ)⁻¹) atTop (𝓝 (mat2SpectralRadius M)) :=
    tendsto_gelfandRadius M
  have hev : ∀ᶠ k : ℕ in atTop, ‖M ^ k‖ ^ (k : ℝ)⁻¹ < r :=
    (tendsto_order.mp htend).2 r hspec
  rw [eventually_atTop] at hev
  obtain ⟨K₀, hK₀⟩ := hev
  let S : Finset ℝ := (Finset.range (K₀ + 1)).image fun k ↦ ‖M ^ k‖ / r ^ k
  have hS_ne : S.Nonempty := ⟨‖M ^ 0‖ / r ^ 0, Finset.mem_image.mpr ⟨0, by simp, rfl⟩⟩
  let C : ℝ := 1 + S.max' hS_ne
  have hS_nonneg : 0 ≤ S.max' hS_ne :=
    le_trans (div_nonneg (norm_nonneg _) (pow_nonneg hr.le 0))
      (Finset.le_max' S _ (Finset.mem_image.mpr ⟨0, by simp, rfl⟩))
  refine ⟨C, by linarith, fun k ↦ ?_⟩
  by_cases hk : k ≤ K₀
  · have hmem : ‖M ^ k‖ / r ^ k ∈ S :=
      Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
    have hle : ‖M ^ k‖ / r ^ k ≤ S.max' hS_ne := Finset.le_max' S _ hmem
    have hdiv : ‖M ^ k‖ / r ^ k ≤ C := by linarith
    exact (div_le_iff₀ (pow_pos hr k)).mp hdiv
  · push Not at hk
    have hk_pos : 0 < k := by omega
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    have hlt : ‖M ^ k‖ ^ (k : ℝ)⁻¹ < r := hK₀ k (by omega)
    have hpow : (‖M ^ k‖ ^ (k : ℝ)⁻¹) ^ (k : ℝ) ≤ r ^ (k : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hlt.le (Nat.cast_nonneg k)
    rw [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ hk_ne, Real.rpow_one,
      Real.rpow_natCast] at hpow
    have hrk_pos : 0 < r ^ k := pow_pos hr k
    have h1le : 1 ≤ C := by linarith
    nlinarith

/-- Uniform geometric matrix-power bound across all non-consensus modes `s : Fin N` (`s.val ≠ 0`):
when `mat2SpectralRadius (Q_s^h) < r` for every `s.val ≠ 0` and `0 < r`, there exists a single
constant `C > 0` such that `‖(Q_s^h)^k‖ ≤ C * r ^ k` for all `k : ℕ` and all `s.val ≠ 0`. -/
theorem exists_uniform_const_modeMatrix_pow_le {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (w₁ w₂ w₃ h r : ℝ) (hr : 0 < r)
    (hspec : ∀ s : Fin N, s.val ≠ 0 →
      mat2SpectralRadius (modeMatrix w₁ w₂ w₃ (randomWalkEigenvalues G s) h) < r) :
    ∃ C > 0, ∀ s : Fin N, s.val ≠ 0 → ∀ k : ℕ,
      ‖modeMatrix w₁ w₂ w₃ (randomWalkEigenvalues G s) h ^ k‖ ≤ C * r ^ k := by
  choose C_s hC_pos hC_bound using fun s (hs : s.val ≠ 0) ↦
    exists_const_linfty_opNorm_pow_le
      (modeMatrix w₁ w₂ w₃ (randomWalkEigenvalues G s) h) hr (hspec s hs)
  let nonZeroModes : Finset (Fin N) := Finset.univ.filter fun s : Fin N ↦ s.val ≠ 0
  by_cases hne : nonZeroModes.Nonempty
  · let C_max : ℝ := nonZeroModes.sup' hne fun s ↦
      if hs : s.val ≠ 0 then C_s s hs else 0
    obtain ⟨s₀, hs₀_mem⟩ := hne
    have hs₀ : s₀.val ≠ 0 := (Finset.mem_filter.mp hs₀_mem).2
    have hC_max_pos : 0 < C_max := by
      have hle : (if hs : s₀.val ≠ 0 then C_s s₀ hs else 0) ≤ C_max :=
        Finset.le_sup' (fun s : Fin N ↦ if hs : s.val ≠ 0 then C_s s hs else 0) hs₀_mem
      split_ifs at hle
      exact lt_of_lt_of_le (hC_pos s₀ hs₀) hle
    refine ⟨C_max, hC_max_pos, fun s hs k ↦ ?_⟩
    have hmem : s ∈ nonZeroModes := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩
    have hle : C_s s hs ≤ C_max := by
      have hsup := Finset.le_sup' (fun s' : Fin N ↦ if hs' : s'.val ≠ 0 then C_s s' hs' else 0) hmem
      split_ifs at hsup
      exact hsup
    exact (hC_bound s hs k).trans (mul_le_mul_of_nonneg_right hle (pow_nonneg hr.le k))
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, zero_lt_one, fun s hs _ ↦ ?_⟩
    have hmem : s ∈ nonZeroModes := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩
    rw [hne] at hmem
    exact absurd hmem (Finset.notMem_empty s)

end GelfandPowerBounds

end Papers.arxiv_2603_24748
