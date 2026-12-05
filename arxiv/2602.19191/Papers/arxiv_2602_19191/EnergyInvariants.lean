module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaorong Zou, "An attractive analytic
   solution of the Maxwell's equation", arXiv:2602.19191, https://arxiv.org/abs/2602.19191.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2602_19191.EigenDecomposition

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Energy Conservation, Stationarity, Orthogonality, and Poynting Bound

This module formalizes Proposition `\ref{prop:property_maxwell_1}`, its Appendix A proof
(`\ref{app:property_maxwell_1}`), Corollary `\ref{cor:2}`, and the Poynting power-flow
maximization bound of
`MAXWELL_CloseFormSolution_vacuum.tex` (`arXiv:2602.19191v2`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Eigenbasis bilinear identities: `dotProduct_curlEigVec_zero_zero`,
  `dotProduct_curlEigVec_one_one`, `dotProduct_curlEigVec_two_two`,
  `dotProduct_curlEigVec_one_two`, `dotProduct_curlEigVec_zero_transverse`.
* Appendix A single-mode identities: `complexVecNormSq_modeSingleEvolution`,
  `dotProduct_self_modeSingleEvolution`, `normSqR_modeUnscaledE_eq`,
  `normSqR_modeUnscaledH_eq`, `dotProduct_modeUnscaledE_modeUnscaledH_eq`.
* Proposition `\ref{prop:property_maxwell_1}`: `energy_modeUnscaled_const`,
  `energy_modePhysical_const`, `euclidNormR_modeUnscaledE_stationary`,
  `euclidNormR_modeUnscaledH_stationary`, `dotProduct_modeUnscaled_stationary`,
  `modePhysical_stationary`.
* Corollary `\ref{cor:2}`: `modeUnscaled_ortho_of_initial_ortho`, `modeUnscaled_ortho_iff`,
  `modeUnscaled_transverse_ortho_iff`, `modePhysical_ortho_iff`,
  `modePhysical_transverse_ortho_iff`.
* Poynting bound and saturation: `normSqR_cross_eq`, `euclidNormR_cross_le_half_sum_sq`,
  `euclidNormR_cross_eq_half_energy_of_transverse_ortho`,
  `euclidNormR_cross_modePhysical_le`, `euclidNormR_cross_modePhysical_eq_of_transverse_ortho`.

## Source notes

The bilinear identities `dotProduct_curlEigVec_one_one`, `dotProduct_curlEigVec_two_two`,
`dotProduct_curlEigVec_one_two`, and Corollary `\ref{cor:2}` require the nonzero wave-vector
hypothesis `w ≠ 0` from Lemma `\ref{lem-eigenvalues}` (at `w = 0`, `curlEigVec 0 d` defaults to
real coordinate basis vectors), whereas total energy conservation and temporal stationarity hold
for all `w : Vec3R`. Physical field statements use the medium scaling
$(\varepsilon^{-1/2}\mathbf{E}_{\mathrm{unscaled}},
\mu^{-1/2}\mathbf{H}_{\mathrm{unscaled}})$ from `EigenDecomposition.lean`.
-/

public section

namespace Papers.arxiv_2602_19191

open Electromagnetism Matrix

/-! ### Appendix A: Bilinear Curl-Eigenbasis and Single-Mode Identities -/

section AppendixA

private lemma hermitianDot_curlEigVec (w : Vec3R) (d₁ d₂ : Fin 3) :
    hermitianDot (curlEigVec w d₁) (curlEigVec w d₂) = if d₁ = d₂ then 1 else 0 := by
  have h := congr_fun (congr_fun (conjTranspose_mul_curlEigMat w) d₁) d₂
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, curlEigMat_def, hermitianDot_def,
    Matrix.one_apply] using h

private lemma star_curlEigVec_zero (w : Vec3R) : star (curlEigVec w 0) = curlEigVec w 0 := by
  ext i; exact Complex.conj_eq_iff_im.mpr (curlEigVec_zero_im w i)

private lemma star_dotProduct_eq_hermitianDot (u v : Vec3C) :
    star u ⬝ᵥ v = hermitianDot u v := rfl

/-- Complex bilinear self-dot product $v_{0,w} \cdot v_{0,w} = 1$. -/
theorem dotProduct_curlEigVec_zero_zero (w : Vec3R) :
    curlEigVec w 0 ⬝ᵥ curlEigVec w 0 = 1 := by
  nth_rw 1 [← star_curlEigVec_zero w]
  rw [star_dotProduct_eq_hermitianDot, hermitianDot_curlEigVec]; simp

/-- Complex bilinear orthogonality $v_{0,w} \cdot v_{d,w} = 0$ for transverse modes $d \neq 0$. -/
theorem dotProduct_curlEigVec_zero_transverse (w : Vec3R) {d : Fin 3} (hd : d ≠ 0) :
    curlEigVec w 0 ⬝ᵥ curlEigVec w d = 0 := by
  rw [← star_curlEigVec_zero w, star_dotProduct_eq_hermitianDot, hermitianDot_curlEigVec]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hd

/-- Complex bilinear self-dot product $v_{1,w} \cdot v_{1,w} = 0$ for $w \neq 0$. -/
theorem dotProduct_curlEigVec_one_one {w : Vec3R} (hw : w ≠ 0) :
    curlEigVec w 1 ⬝ᵥ curlEigVec w 1 = 0 := by
  have h21 : curlEigVec w 2 = star (curlEigVec w 1) := funext (curlEigVec_two_eq_conj hw)
  have h12 : curlEigVec w 1 = star (curlEigVec w 2) := by rw [h21, star_star]
  nth_rw 1 [h12]; rw [star_dotProduct_eq_hermitianDot, hermitianDot_curlEigVec]; simp

/-- Complex bilinear self-dot product $v_{2,w} \cdot v_{2,w} = 0$ for $w \neq 0$. -/
theorem dotProduct_curlEigVec_two_two {w : Vec3R} (hw : w ≠ 0) :
    curlEigVec w 2 ⬝ᵥ curlEigVec w 2 = 0 := by
  have h21 : curlEigVec w 2 = star (curlEigVec w 1) := funext (curlEigVec_two_eq_conj hw)
  nth_rw 1 [h21]; rw [star_dotProduct_eq_hermitianDot, hermitianDot_curlEigVec]; simp

/-- Complex bilinear pairing $v_{1,w} \cdot v_{2,w} = 1$ for $w \neq 0$. -/
theorem dotProduct_curlEigVec_one_two {w : Vec3R} (hw : w ≠ 0) :
    curlEigVec w 1 ⬝ᵥ curlEigVec w 2 = 1 := by
  have h21 : curlEigVec w 2 = star (curlEigVec w 1) := funext (curlEigVec_two_eq_conj hw)
  have h12 : curlEigVec w 1 = star (curlEigVec w 2) := by rw [h21, star_star]
  rw [h12, star_dotProduct_eq_hermitianDot, hermitianDot_curlEigVec]; simp

private noncomputable def modeTimeFactor (μ ε : ℝ) (w : Vec3R) (t : ℝ) (d : Fin 3) : ℂ :=
  Complex.exp (-Complex.I * ((t : ℂ) * (curlEigVal w d : ℂ) / (Real.sqrt (μ * ε) : ℂ)))

private lemma norm_modeTimeFactor (μ ε : ℝ) (w : Vec3R) (t : ℝ) (d : Fin 3) :
    ‖modeTimeFactor μ ε w t d‖ = 1 := by
  have hexp :
      -Complex.I * ((t : ℂ) * (curlEigVal w d : ℂ) / (Real.sqrt (μ * ε) : ℂ)) =
        ((-(t * curlEigVal w d / Real.sqrt (μ * ε)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [modeTimeFactor, hexp]; exact Complex.norm_exp_ofReal_mul_I _

private lemma norm_modePlaneWave (w x : Vec3R) : ‖modePlaneWave w x‖ = 1 := by
  rw [modePlaneWave_apply, mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

private lemma modeTimeFactor_zero (μ ε : ℝ) (w : Vec3R) (t : ℝ) :
    modeTimeFactor μ ε w t 0 = 1 := by
  simp [modeTimeFactor, curlEigVal_zero]

private lemma modeTimeFactor_one_mul_two (μ ε : ℝ) (w : Vec3R) (t : ℝ) :
    modeTimeFactor μ ε w t 1 * modeTimeFactor μ ε w t 2 = 1 := by
  rw [modeTimeFactor, modeTimeFactor, ← Complex.exp_add, curlEigVal_one, curlEigVal_two,
    Complex.ofReal_neg]
  have hsum :
      -Complex.I * ((t : ℂ) * -(euclidNormR w : ℂ) / (Real.sqrt (μ * ε) : ℂ)) +
          -Complex.I * ((t : ℂ) * (euclidNormR w : ℂ) / (Real.sqrt (μ * ε) : ℂ)) = 0 := by
    ring
  rw [hsum, Complex.exp_zero]

private lemma modeTimeFactor_zero_vec (μ ε : ℝ) (t : ℝ) (d : Fin 3) :
    modeTimeFactor μ ε 0 t d = 1 := by
  simp [modeTimeFactor, curlEigVal_zero_vec]

private lemma modeSingleEvolution_eq_sum_smul (μ ε : ℝ) (w : Vec3R) (a : Vec3C)
    (t : ℝ) (x : Vec3R) :
    modeSingleEvolution μ ε w a t x =
      ∑ d : Fin 3,
        (modeTimeFactor μ ε w t d * modeCoeff w a d * modePlaneWave w x) •
          curlEigVec w d := by
  rw [modeSingleEvolution_def]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [modeTimeFactor, smul_smul, smul_smul, mul_assoc]

private lemma modeCoeff_sum_smul_curlEigVec (w : Vec3R) (c : Fin 3 → ℂ) :
    modeCoeff w (∑ d : Fin 3, c d • curlEigVec w d) = c := by
  have hM : ∑ d : Fin 3, c d • curlEigVec w d = curlEigMat w *ᵥ c := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      curlEigMat_def, Matrix.of_apply]
    exact Finset.sum_congr rfl fun d _ ↦ mul_comm _ _
  rw [modeCoeff_def, hM, Matrix.mulVec_mulVec, conjTranspose_mul_curlEigMat, Matrix.one_mulVec]

/-- Pointwise $\ell^2$ norm of `modeSingleEvolution` equals the modal Parseval sum for all
wave vectors $w \in \mathbb{R}^3$. -/
theorem complexVecNormSq_modeSingleEvolution (μ ε : ℝ) (w : Vec3R) (a : Vec3C)
    (t : ℝ) (x : Vec3R) :
    complexVecNormSq (modeSingleEvolution μ ε w a t x) = ∑ d : Fin 3, ‖modeCoeff w a d‖ ^ 2 := by
  rw [modeSingleEvolution_eq_sum_smul, ← sum_normSq_modeCoeff w _,
    modeCoeff_sum_smul_curlEigVec]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [norm_mul, norm_modeTimeFactor, norm_modePlaneWave, one_mul, mul_one]

/-- Complex bilinear self-dot product of `modeSingleEvolution` for $w \neq 0$ (Appendix A):
$F \cdot F = e^{2 i x \cdot w} (\alpha_{1,w}^2 + 2 \alpha_{2,w} \alpha_{3,w})$. -/
theorem dotProduct_self_modeSingleEvolution {w : Vec3R} (hw : w ≠ 0) (μ ε : ℝ) (a : Vec3C)
    (t : ℝ) (x : Vec3R) :
    modeSingleEvolution μ ε w a t x ⬝ᵥ modeSingleEvolution μ ε w a t x =
      modePlaneWave w x ^ 2 *
        (modeCoeff w a 0 ^ 2 + 2 * modeCoeff w a 1 * modeCoeff w a 2) := by
  have h01 : curlEigVec w 0 ⬝ᵥ curlEigVec w 1 = 0 :=
    dotProduct_curlEigVec_zero_transverse w (by decide)
  have h02 : curlEigVec w 0 ⬝ᵥ curlEigVec w 2 = 0 :=
    dotProduct_curlEigVec_zero_transverse w (by decide)
  have h10 : curlEigVec w 1 ⬝ᵥ curlEigVec w 0 = 0 := by rw [dotProduct_comm, h01]
  have h20 : curlEigVec w 2 ⬝ᵥ curlEigVec w 0 = 0 := by rw [dotProduct_comm, h02]
  have h21 : curlEigVec w 2 ⬝ᵥ curlEigVec w 1 = 1 := by
    rw [dotProduct_comm, dotProduct_curlEigVec_one_two hw]
  rw [modeSingleEvolution_eq_sum_smul]
  simp only [Fin.sum_univ_three, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, dotProduct_curlEigVec_zero_zero,
    dotProduct_curlEigVec_one_one hw, dotProduct_curlEigVec_two_two hw,
    dotProduct_curlEigVec_one_two hw, h01, h02, h10, h20, h21, mul_zero, add_zero, zero_add,
    mul_one]
  rw [modeTimeFactor_zero, one_mul]
  calc
    _ = (modeCoeff w a 0 * modePlaneWave w x) ^ 2 +
          2 * (modeTimeFactor μ ε w t 1 * modeTimeFactor μ ε w t 2) *
            modeCoeff w a 1 * modeCoeff w a 2 * modePlaneWave w x ^ 2 := by ring
    _ = modePlaneWave w x ^ 2 *
          (modeCoeff w a 0 ^ 2 + 2 * modeCoeff w a 1 * modeCoeff w a 2) := by
      rw [modeTimeFactor_one_mul_two]; ring

private lemma normSqR_complexFieldRe_add_normSqR_complexFieldIm (F : Vec3C) :
    normSqR (complexFieldRe F) + normSqR (complexFieldIm F) = complexVecNormSq F := by
  simp only [normSqR_eq_sum_sq, complexFieldRe_apply, complexFieldIm_apply, complexVecNormSq_def,
    Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma four_mul_normSqR_complexFieldRe (F : Vec3C) :
    4 * normSqR (complexFieldRe F) = 2 * complexVecNormSq F + 2 * (F ⬝ᵥ F).re := by
  simp only [normSqR_eq_sum_sq, complexFieldRe_apply, complexVecNormSq_def, dotProduct,
    Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.mul_re]
  ring

private lemma four_mul_normSqR_complexFieldIm (F : Vec3C) :
    4 * normSqR (complexFieldIm F) = 2 * complexVecNormSq F - 2 * (F ⬝ᵥ F).re := by
  simp only [normSqR_eq_sum_sq, complexFieldIm_apply, complexVecNormSq_def, dotProduct,
    Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.mul_re]
  ring

private lemma two_mul_dotProduct_complexFieldRe_complexFieldIm (F : Vec3C) :
    2 * (complexFieldRe F ⬝ᵥ complexFieldIm F) = (F ⬝ᵥ F).im := by
  simp only [dotProduct, Fin.sum_univ_three, complexFieldRe_apply, complexFieldIm_apply,
    Complex.add_im, Complex.mul_im]
  ring

/-- Appendix A identity for $4 |E_{\alpha_w, w}(t, x)|^2$ ($w \neq 0$). -/
theorem normSqR_modeUnscaledE_eq {w : Vec3R} (hw : w ≠ 0) (μ ε : ℝ) (a : Vec3C)
    (t : ℝ) (x : Vec3R) :
    4 * normSqR (modeUnscaledE μ ε w a t x) =
      2 * (∑ d : Fin 3, ‖modeCoeff w a d‖ ^ 2) +
        2 * ((modeCoeff w a 0 ^ 2 + 2 * modeCoeff w a 1 * modeCoeff w a 2) *
          modePlaneWave w x ^ 2).re := by
  rw [modeUnscaledE_def, four_mul_normSqR_complexFieldRe, complexVecNormSq_modeSingleEvolution,
    dotProduct_self_modeSingleEvolution hw, mul_comm (modePlaneWave w x ^ 2)]

/-- Appendix A identity for $4 |H_{\alpha_w, w}(t, x)|^2$ ($w \neq 0$). -/
theorem normSqR_modeUnscaledH_eq {w : Vec3R} (hw : w ≠ 0) (μ ε : ℝ) (a : Vec3C)
    (t : ℝ) (x : Vec3R) :
    4 * normSqR (modeUnscaledH μ ε w a t x) =
      2 * (∑ d : Fin 3, ‖modeCoeff w a d‖ ^ 2) -
        2 * ((modeCoeff w a 0 ^ 2 + 2 * modeCoeff w a 1 * modeCoeff w a 2) *
          modePlaneWave w x ^ 2).re := by
  rw [modeUnscaledH_def, four_mul_normSqR_complexFieldIm, complexVecNormSq_modeSingleEvolution,
    dotProduct_self_modeSingleEvolution hw, mul_comm (modePlaneWave w x ^ 2)]

/-- Appendix A identity for $2 (E_{\alpha_w, w}(t, x) \cdot H_{\alpha_w, w}(t, x))$
($w \neq 0$). -/
theorem dotProduct_modeUnscaledE_modeUnscaledH_eq {w : Vec3R} (hw : w ≠ 0) (μ ε : ℝ) (a : Vec3C)
    (t : ℝ) (x : Vec3R) :
    2 * (modeUnscaledE μ ε w a t x ⬝ᵥ modeUnscaledH μ ε w a t x) =
      ((modeCoeff w a 0 ^ 2 + 2 * modeCoeff w a 1 * modeCoeff w a 2) *
        modePlaneWave w x ^ 2).im := by
  rw [modeUnscaledE_def, modeUnscaledH_def, two_mul_dotProduct_complexFieldRe_complexFieldIm,
    dotProduct_self_modeSingleEvolution hw, mul_comm (modePlaneWave w x ^ 2)]

end AppendixA

/-! ### Proposition `\ref{prop:property_maxwell_1}`: Energy Conservation and Stationarity -/

section EnergyAndStationarity

/-- Total unscaled energy $|E|^2 + |H|^2$ is constant in $(t, x)$ and equals the modal Parseval
sum $\sum_d |\alpha_{d,w}|^2$ (Proposition `\ref{prop:property_maxwell_1}`, item 1). -/
theorem energy_modeUnscaled_const (μ ε : ℝ) (w : Vec3R) (a : Vec3C) (t : ℝ) (x : Vec3R) :
    normSqR (modeUnscaledE μ ε w a t x) + normSqR (modeUnscaledH μ ε w a t x) =
      ∑ d : Fin 3, ‖modeCoeff w a d‖ ^ 2 := by
  rw [modeUnscaledE_def, modeUnscaledH_def, normSqR_complexFieldRe_add_normSqR_complexFieldIm,
    complexVecNormSq_modeSingleEvolution]

/-- Total physical electromagnetic energy $\varepsilon |E_{\mathrm{phys}}|^2 +
\mu |H_{\mathrm{phys}}|^2$ is constant in $(t, x)$ for $\mu, \varepsilon > 0$. -/
theorem energy_modePhysical_const {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) (w : Vec3R) (a : Vec3C)
    (t : ℝ) (x : Vec3R) :
    ε * normSqR ((Real.sqrt ε)⁻¹ • modeUnscaledE μ ε w a t x) +
        μ * normSqR ((Real.sqrt μ)⁻¹ • modeUnscaledH μ ε w a t x) =
      ∑ d : Fin 3, ‖modeCoeff w a d‖ ^ 2 := by
  rw [normSqR_smul, normSqR_smul, inv_pow, inv_pow, Real.sq_sqrt hε.le, Real.sq_sqrt hμ.le,
    mul_inv_cancel_left₀ hε.ne', mul_inv_cancel_left₀ hμ.ne', energy_modeUnscaled_const]

private lemma modeSingleEvolution_zero_waveVec (μ ε : ℝ) (a : Vec3C) (t : ℝ) (x : Vec3R) :
    modeSingleEvolution μ ε 0 a t x = a := by
  rw [modeSingleEvolution_eq_sum_smul]
  simp_rw [modeTimeFactor_zero_vec, modePlaneWave_zero_vec, one_mul, mul_one]
  exact sum_modeCoeff_smul_curlEigVec 0 a

/-- Temporal stationarity of $|E_{\alpha_w, w}(t, x)|^2$ for all $w \in \mathbb{R}^3$. -/
theorem normSqR_modeUnscaledE_stationary (μ ε : ℝ) (w : Vec3R) (a : Vec3C)
    (t₁ t₂ : ℝ) (x : Vec3R) :
    normSqR (modeUnscaledE μ ε w a t₁ x) = normSqR (modeUnscaledE μ ε w a t₂ x) := by
  by_cases hw : w = 0
  · subst hw; simp only [modeUnscaledE_def, modeSingleEvolution_zero_waveVec]
  · linarith [normSqR_modeUnscaledE_eq hw μ ε a t₁ x, normSqR_modeUnscaledE_eq hw μ ε a t₂ x]

/-- Temporal stationarity of $|E_{\alpha_w, w}(t, x)|$ (Proposition `\ref{prop:property_maxwell_1}`,
item 2). -/
theorem euclidNormR_modeUnscaledE_stationary (μ ε : ℝ) (w : Vec3R) (a : Vec3C)
    (t₁ t₂ : ℝ) (x : Vec3R) :
    euclidNormR (modeUnscaledE μ ε w a t₁ x) = euclidNormR (modeUnscaledE μ ε w a t₂ x) := by
  rw [euclidNormR_def, normSqR_modeUnscaledE_stationary μ ε w a t₁ t₂ x, ← euclidNormR_def]

/-- Temporal stationarity of $|H_{\alpha_w, w}(t, x)|^2$ for all $w \in \mathbb{R}^3$. -/
theorem normSqR_modeUnscaledH_stationary (μ ε : ℝ) (w : Vec3R) (a : Vec3C)
    (t₁ t₂ : ℝ) (x : Vec3R) :
    normSqR (modeUnscaledH μ ε w a t₁ x) = normSqR (modeUnscaledH μ ε w a t₂ x) := by
  by_cases hw : w = 0
  · subst hw; simp only [modeUnscaledH_def, modeSingleEvolution_zero_waveVec]
  · linarith [normSqR_modeUnscaledH_eq hw μ ε a t₁ x, normSqR_modeUnscaledH_eq hw μ ε a t₂ x]

/-- Temporal stationarity of $|H_{\alpha_w, w}(t, x)|$ (Proposition `\ref{prop:property_maxwell_1}`,
item 2). -/
theorem euclidNormR_modeUnscaledH_stationary (μ ε : ℝ) (w : Vec3R) (a : Vec3C)
    (t₁ t₂ : ℝ) (x : Vec3R) :
    euclidNormR (modeUnscaledH μ ε w a t₁ x) = euclidNormR (modeUnscaledH μ ε w a t₂ x) := by
  rw [euclidNormR_def, normSqR_modeUnscaledH_stationary μ ε w a t₁ t₂ x, ← euclidNormR_def]

/-- Temporal stationarity of $E_{\alpha_w, w}(t, x) \cdot H_{\alpha_w, w}(t, x)$
(Proposition `\ref{prop:property_maxwell_1}`, item 2). -/
theorem dotProduct_modeUnscaled_stationary (μ ε : ℝ) (w : Vec3R) (a : Vec3C)
    (t₁ t₂ : ℝ) (x : Vec3R) :
    modeUnscaledE μ ε w a t₁ x ⬝ᵥ modeUnscaledH μ ε w a t₁ x =
      modeUnscaledE μ ε w a t₂ x ⬝ᵥ modeUnscaledH μ ε w a t₂ x := by
  by_cases hw : w = 0
  · subst hw; simp only [modeUnscaledE_def, modeUnscaledH_def, modeSingleEvolution_zero_waveVec]
  · linarith [dotProduct_modeUnscaledE_modeUnscaledH_eq hw μ ε a t₁ x,
      dotProduct_modeUnscaledE_modeUnscaledH_eq hw μ ε a t₂ x]

/-- Temporal stationarity of the physical field norms and inner product. -/
theorem modePhysical_stationary (μ ε : ℝ) (w : Vec3R) (a : Vec3C) (t₁ t₂ : ℝ) (x : Vec3R) :
    euclidNormR ((Real.sqrt ε)⁻¹ • modeUnscaledE μ ε w a t₁ x) =
        euclidNormR ((Real.sqrt ε)⁻¹ • modeUnscaledE μ ε w a t₂ x) ∧
      euclidNormR ((Real.sqrt μ)⁻¹ • modeUnscaledH μ ε w a t₁ x) =
        euclidNormR ((Real.sqrt μ)⁻¹ • modeUnscaledH μ ε w a t₂ x) ∧
      ((Real.sqrt ε)⁻¹ • modeUnscaledE μ ε w a t₁ x) ⬝ᵥ
          ((Real.sqrt μ)⁻¹ • modeUnscaledH μ ε w a t₁ x) =
        ((Real.sqrt ε)⁻¹ • modeUnscaledE μ ε w a t₂ x) ⬝ᵥ
          ((Real.sqrt μ)⁻¹ • modeUnscaledH μ ε w a t₂ x) := by
  simp only [euclidNormR_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    euclidNormR_modeUnscaledE_stationary μ ε w a t₁ t₂ x,
    euclidNormR_modeUnscaledH_stationary μ ε w a t₁ t₂ x,
    dotProduct_modeUnscaled_stationary μ ε w a t₁ t₂ x, and_self]

end EnergyAndStationarity

/-! ### Corollary `\ref{cor:2}`: Orthogonality and Transversality Characterizations -/

section OrthogonalityCorollary

/-- Initial orthogonality propagates to all times (Corollary `\ref{cor:2}`). -/
theorem modeUnscaled_ortho_of_initial_ortho (μ ε : ℝ) (w : Vec3R) (a : Vec3C)
    (h0 : ∀ x, modeUnscaledE μ ε w a 0 x ⬝ᵥ modeUnscaledH μ ε w a 0 x = 0) :
    ∀ t x, modeUnscaledE μ ε w a t x ⬝ᵥ modeUnscaledH μ ε w a t x = 0 := by
  intro t x; rw [dotProduct_modeUnscaled_stationary μ ε w a t 0 x, h0 x]

private lemma modePlaneWave_sq_at_quarter_wave {w : Vec3R} (hw : w ≠ 0) :
    modePlaneWave w ((Real.pi / (4 * normSqR w)) • w) ^ 2 = Complex.I := by
  have hnw : normSqR w ≠ 0 := (normSqR_pos hw).ne'
  have hdot : w ⬝ᵥ ((Real.pi / (4 * normSqR w)) • w) = Real.pi / 4 := by
    rw [dotProduct_smul, smul_eq_mul, ← normSqR_def]; field_simp [hnw]
  rw [modePlaneWave_apply, hdot, ← Complex.exp_nat_mul]
  have harg : ((2 : ℕ) : ℂ) * (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- Orthogonality characterization `E ⬝ᵥ H = 0 ↔ α_0^2 + 2 α_1 α_2 = 0` for $w \neq 0$
(Corollary `\ref{cor:2}`). -/
theorem modeUnscaled_ortho_iff {w : Vec3R} (hw : w ≠ 0) (μ ε : ℝ) (a : Vec3C) :
    (∀ t x, modeUnscaledE μ ε w a t x ⬝ᵥ modeUnscaledH μ ε w a t x = 0) ↔
      modeCoeff w a 0 ^ 2 + 2 * modeCoeff w a 1 * modeCoeff w a 2 = 0 := by
  constructor
  · intro h
    let I_coeff : ℂ := modeCoeff w a 0 ^ 2 + 2 * modeCoeff w a 1 * modeCoeff w a 2
    have h0 := dotProduct_modeUnscaledE_modeUnscaledH_eq hw μ ε a 0 0
    rw [h 0 0, mul_zero, modePlaneWave_zero_point, one_pow, mul_one] at h0
    have him : I_coeff.im = 0 := h0.symm
    let x_q : Vec3R := (Real.pi / (4 * normSqR w)) • w
    have hq := dotProduct_modeUnscaledE_modeUnscaledH_eq hw μ ε a 0 x_q
    rw [h 0 x_q, mul_zero, modePlaneWave_sq_at_quarter_wave hw] at hq
    have hre : I_coeff.re = 0 := by
      have hq' : (I_coeff * Complex.I).im = 0 := hq.symm
      simpa [Complex.mul_im] using hq'
    exact Complex.ext hre him
  · intro hI t x
    have hdot := dotProduct_modeUnscaledE_modeUnscaledH_eq hw μ ε a t x
    rw [hI, zero_mul, Complex.zero_im] at hdot
    linarith

private lemma modeCoeff_zero_eq_zero_of_transverse {w : Vec3R} (hw : w ≠ 0) (μ ε : ℝ)
    (a : Vec3C) (htransE : ∀ x, w ⬝ᵥ modeUnscaledE μ ε w a 0 x = 0)
    (htransH : ∀ x, w ⬝ᵥ modeUnscaledH μ ε w a 0 x = 0) :
    modeCoeff w a 0 = 0 := by
  have hE0 : w ⬝ᵥ complexFieldRe a = 0 := by
    simpa [modeUnscaledE_def, modeSingleEvolution_zero_time, modePlaneWave_zero_point] using
      htransE 0
  have hH0 : w ⬝ᵥ complexFieldIm a = 0 := by
    simpa [modeUnscaledH_def, modeSingleEvolution_zero_time, modePlaneWave_zero_point] using
      htransH 0
  have hwa : realToComplexVec w ⬝ᵥ a = 0 := by
    rw [← realToComplexVec_re_add_I_smul_im a, dotProduct_add, dotProduct_smul,
      realToComplexVec_dotProduct, realToComplexVec_dotProduct, hE0, hH0]
    simp
  rw [modeCoeff_eq_hermitianDot, ← star_dotProduct_eq_hermitianDot, star_curlEigVec_zero]
  have hv0 : curlEigVec w 0 = (((euclidNormR w)⁻¹ : ℝ) : ℂ) • realToComplexVec w := by
    simp [curlEigVec, hw, curlEigVec1_def]
  rw [hv0, smul_dotProduct, hwa, smul_zero]

/-- Transverse orthogonality characterization (Corollary `\ref{cor:2}`): if `E` and `H` are
initially perpendicular to `w`, then `α_0 = 0` and `E ⬝ᵥ H = 0 ↔ α_1 * α_2 = 0`. -/
theorem modeUnscaled_transverse_ortho_iff {w : Vec3R} (hw : w ≠ 0) (μ ε : ℝ) (a : Vec3C)
    (htrans : (∀ x, w ⬝ᵥ modeUnscaledE μ ε w a 0 x = 0) ∧
      (∀ x, w ⬝ᵥ modeUnscaledH μ ε w a 0 x = 0)) :
    modeCoeff w a 0 = 0 ∧
      ((∀ t x, modeUnscaledE μ ε w a t x ⬝ᵥ modeUnscaledH μ ε w a t x = 0) ↔
        modeCoeff w a 1 * modeCoeff w a 2 = 0) := by
  have h0 : modeCoeff w a 0 = 0 :=
    modeCoeff_zero_eq_zero_of_transverse hw μ ε a htrans.1 htrans.2
  refine ⟨h0, ?_⟩
  rw [modeUnscaled_ortho_iff hw μ ε a, h0, sq, zero_mul, zero_add]
  constructor
  · intro hmul
    exact mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) (by simpa [mul_assoc] using hmul)
  · intro h12; rw [mul_assoc, h12, mul_zero]

/-- Physical field orthogonality characterization for $\mu, \varepsilon > 0$ and $w \neq 0$. -/
theorem modePhysical_ortho_iff {w : Vec3R} (hw : w ≠ 0) {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε)
    (a : Vec3C) :
    (∀ t x, ((Real.sqrt ε)⁻¹ • modeUnscaledE μ ε w a t x) ⬝ᵥ
        ((Real.sqrt μ)⁻¹ • modeUnscaledH μ ε w a t x) = 0) ↔
      modeCoeff w a 0 ^ 2 + 2 * modeCoeff w a 1 * modeCoeff w a 2 = 0 := by
  have hsε : (Real.sqrt ε)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hε).ne'
  have hsμ : (Real.sqrt μ)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hμ).ne'
  have heq :
      (∀ t x, ((Real.sqrt ε)⁻¹ • modeUnscaledE μ ε w a t x) ⬝ᵥ
          ((Real.sqrt μ)⁻¹ • modeUnscaledH μ ε w a t x) = 0) ↔
        (∀ t x, modeUnscaledE μ ε w a t x ⬝ᵥ modeUnscaledH μ ε w a t x = 0) := by
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, mul_eq_zero, hsε, hsμ, false_or]
  exact heq.trans (modeUnscaled_ortho_iff hw μ ε a)

/-- Physical field transverse orthogonality characterization for $\mu, \varepsilon > 0$ and
$w \neq 0$. -/
theorem modePhysical_transverse_ortho_iff {w : Vec3R} (hw : w ≠ 0) {μ ε : ℝ}
    (hμ : 0 < μ) (hε : 0 < ε) (a : Vec3C)
    (htrans : (∀ x, w ⬝ᵥ ((Real.sqrt ε)⁻¹ • modeUnscaledE μ ε w a 0 x) = 0) ∧
      (∀ x, w ⬝ᵥ ((Real.sqrt μ)⁻¹ • modeUnscaledH μ ε w a 0 x) = 0)) :
    modeCoeff w a 0 = 0 ∧
      ((∀ t x, ((Real.sqrt ε)⁻¹ • modeUnscaledE μ ε w a t x) ⬝ᵥ
          ((Real.sqrt μ)⁻¹ • modeUnscaledH μ ε w a t x) = 0) ↔
        modeCoeff w a 1 * modeCoeff w a 2 = 0) := by
  have hsε : (Real.sqrt ε)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hε).ne'
  have hsμ : (Real.sqrt μ)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hμ).ne'
  have htrans' : (∀ x, w ⬝ᵥ modeUnscaledE μ ε w a 0 x = 0) ∧
      (∀ x, w ⬝ᵥ modeUnscaledH μ ε w a 0 x = 0) := by
    simpa [dotProduct_smul, smul_eq_mul, mul_eq_zero, hsε, hsμ] using htrans
  obtain ⟨h0, hiff⟩ := modeUnscaled_transverse_ortho_iff hw μ ε a htrans'
  refine ⟨h0, ?_⟩
  rw [modePhysical_ortho_iff hw hμ hε a, ← modeUnscaled_ortho_iff hw μ ε a]
  exact hiff

end OrthogonalityCorollary

/-! ### Poynting Vector Power-Flow Bound and Maximization -/

section PoyntingPowerFlow

private lemma cross_smul_left (c : ℝ) (u v : Vec3R) : (c • u) ⨯₃ v = c • (u ⨯₃ v) := by
  ext i; fin_cases i <;> simp [cross_apply]

private lemma cross_smul_right (c : ℝ) (u v : Vec3R) : u ⨯₃ (c • v) = c • (u ⨯₃ v) :=
  (crossProduct u).map_smul c v

/-- Lagrange's three-dimensional cross-product norm identity:
$|E \times H|^2 = |E|^2 |H|^2 - (E \cdot H)^2$. -/
theorem normSqR_cross_eq (E H : Vec3R) :
    normSqR (E ⨯₃ H) = normSqR E * normSqR H - (E ⬝ᵥ H) ^ 2 := by
  simp only [normSqR_eq_sum_sq, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, dotProduct, Fin.sum_univ_three]
  ring

/-- Poynting power-flow energy bound $|E \times H| \le \frac{1}{2}(|E|^2 + |H|^2)$. -/
theorem euclidNormR_cross_le_half_sum_sq (E H : Vec3R) :
    euclidNormR (E ⨯₃ H) ≤ (1 / 2) * (normSqR E + normSqR H) := by
  have hsq : normSqR (E ⨯₃ H) ≤ ((1 / 2) * (normSqR E + normSqR H)) ^ 2 := by
    rw [normSqR_cross_eq]
    nlinarith [sq_nonneg (normSqR E - normSqR H), sq_nonneg (E ⬝ᵥ H)]
  have hnonneg : 0 ≤ (1 / 2) * (normSqR E + normSqR H) :=
    mul_nonneg (by norm_num) (add_nonneg (normSqR_nonneg E) (normSqR_nonneg H))
  rw [euclidNormR_def]; exact (Real.sqrt_le_iff).mpr ⟨hnonneg, hsq⟩

/-- Saturation of the Poynting bound $|E \times H| = \frac{1}{2} \sum_d |\alpha_{d,w}|^2$
under the transverse orthogonality conditions $\alpha_{0,w} = 0$ and $\alpha_{1,w} \alpha_{2,w} = 0$
(`L232`, `L513`). -/
theorem euclidNormR_cross_eq_half_energy_of_transverse_ortho {w : Vec3R} (hw : w ≠ 0)
    (μ ε : ℝ) (a : Vec3C) (h0 : modeCoeff w a 0 = 0)
    (h12 : modeCoeff w a 1 * modeCoeff w a 2 = 0) (t : ℝ) (x : Vec3R) :
    euclidNormR (modeUnscaledE μ ε w a t x ⨯₃ modeUnscaledH μ ε w a t x) =
      (1 / 2) * ∑ d : Fin 3, ‖modeCoeff w a d‖ ^ 2 := by
  have hI : modeCoeff w a 0 ^ 2 + 2 * modeCoeff w a 1 * modeCoeff w a 2 = 0 := by
    rw [h0, sq, zero_mul, zero_add, mul_assoc, h12, mul_zero]
  have hE : normSqR (modeUnscaledE μ ε w a t x) = (1 / 2) * ∑ d : Fin 3, ‖modeCoeff w a d‖ ^ 2 := by
    have he := normSqR_modeUnscaledE_eq hw μ ε a t x
    rw [hI, zero_mul, Complex.zero_re, mul_zero, add_zero] at he; linarith
  have hH : normSqR (modeUnscaledH μ ε w a t x) = (1 / 2) * ∑ d : Fin 3, ‖modeCoeff w a d‖ ^ 2 := by
    have hh := normSqR_modeUnscaledH_eq hw μ ε a t x
    rw [hI, zero_mul, Complex.zero_re, mul_zero, sub_zero] at hh; linarith
  have hEH : modeUnscaledE μ ε w a t x ⬝ᵥ modeUnscaledH μ ε w a t x = 0 := by
    have hd := dotProduct_modeUnscaledE_modeUnscaledH_eq hw μ ε a t x
    rw [hI, zero_mul, Complex.zero_im] at hd; linarith
  have hnonneg : 0 ≤ (1 / 2) * ∑ d : Fin 3, ‖modeCoeff w a d‖ ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun d _ ↦ sq_nonneg _)
  rw [euclidNormR_def, normSqR_cross_eq, hE, hH, hEH, sq, mul_zero, sub_zero, ← sq,
    Real.sqrt_sq hnonneg]

/-- Physical Poynting power-flow bound
$|E_{\mathrm{phys}} \times H_{\mathrm{phys}}| \le \frac{1}{2\sqrt{\mu\varepsilon}}
(\varepsilon |E_{\mathrm{phys}}|^2 + \mu |H_{\mathrm{phys}}|^2)$ for $\mu, \varepsilon > 0$. -/
theorem euclidNormR_cross_modePhysical_le {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) (E H : Vec3R) :
    euclidNormR (E ⨯₃ H) ≤
      (2 * Real.sqrt (μ * ε))⁻¹ * (ε * normSqR E + μ * normSqR H) := by
  have hsqrt : Real.sqrt (μ * ε) = Real.sqrt μ * Real.sqrt ε := Real.sqrt_mul hμ.le ε
  have hsmul : (Real.sqrt ε • E) ⨯₃ (Real.sqrt μ • H) = Real.sqrt (μ * ε) • (E ⨯₃ H) := by
    rw [cross_smul_left, cross_smul_right, smul_smul, hsqrt, mul_comm (Real.sqrt μ)]
  have hbound := euclidNormR_cross_le_half_sum_sq (Real.sqrt ε • E) (Real.sqrt μ • H)
  rw [hsmul, euclidNormR_smul_nonneg (Real.sqrt_nonneg (μ * ε)), normSqR_smul, normSqR_smul,
    Real.sq_sqrt hε.le, Real.sq_sqrt hμ.le] at hbound
  have hspos : 0 < Real.sqrt (μ * ε) := Real.sqrt_pos.mpr (mul_pos hμ hε)
  refine ((le_inv_mul_iff₀ hspos).mpr hbound).trans_eq ?_
  rw [mul_inv, mul_comm (Real.sqrt (μ * ε))⁻¹]; ring

/-- Saturation of the physical Poynting bound for orthogonal transverse single modes. -/
theorem euclidNormR_cross_modePhysical_eq_of_transverse_ortho {w : Vec3R} (hw : w ≠ 0)
    {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) (a : Vec3C) (h0 : modeCoeff w a 0 = 0)
    (h12 : modeCoeff w a 1 * modeCoeff w a 2 = 0) (t : ℝ) (x : Vec3R) :
    euclidNormR (((Real.sqrt ε)⁻¹ • modeUnscaledE μ ε w a t x) ⨯₃
        ((Real.sqrt μ)⁻¹ • modeUnscaledH μ ε w a t x)) =
      (2 * Real.sqrt (μ * ε))⁻¹ * ∑ d : Fin 3, ‖modeCoeff w a d‖ ^ 2 := by
  have hsqrt : Real.sqrt (μ * ε) = Real.sqrt μ * Real.sqrt ε := Real.sqrt_mul hμ.le ε
  have hspos : 0 < Real.sqrt (μ * ε) := Real.sqrt_pos.mpr (mul_pos hμ hε)
  rw [cross_smul_left, cross_smul_right, smul_smul, ← mul_inv, mul_comm (Real.sqrt ε), ← hsqrt,
    euclidNormR_smul_nonneg (inv_nonneg.mpr hspos.le),
    euclidNormR_cross_eq_half_energy_of_transverse_ortho hw μ ε a h0 h12 t x, mul_inv]
  ring

end PoyntingPowerFlow

end Papers.arxiv_2602_19191
