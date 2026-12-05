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

public import «Papers».arxiv_2602_19191.ComplexForm
public import «Papers».arxiv_2602_19191.CurlEigenmodes

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Unitary Eigenmode Decomposition and Single-Mode Evolution

This module formalizes Proposition 1 (`\eqref{eq:formula_3}`, `\eqref{eq:alpha}`,
`\eqref{eq:E_H_simple}`, `\eqref{eq:a_represent_2}`) of
`MAXWELL_CloseFormSolution_vacuum.tex` (`arXiv:2602.19191v2`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using the unified
unitary eigenbasis `curlEigMat` from `CurlEigenmodes.lean`.

## Main declarations

* `Papers.«arxiv-2602.19191».modeCoeff`: unitary expansion coefficients
  $\alpha_{\mathbf{w}} = V_{\mathbf{w}}^{\dagger} \mathbf{a}$ (`\eqref{eq:alpha}`), together with
  linearity and `-w` conjugate-symmetry (`modeCoeff_neg_vec_zero`, `modeCoeff_neg_vec_one`,
  `modeCoeff_neg_vec_two`).
* `Papers.«arxiv-2602.19191».sum_modeCoeff_smul_curlEigVec`,
  `Papers.«arxiv-2602.19191».sum_normSq_modeCoeff`,
  `Papers.«arxiv-2602.19191».norm_modeCoeff_smul_curlEigVec_le`: exact basis reconstruction
  (`\eqref{eq:a_represent_2}`), Parseval identity, and uniform mode norm bound.
* `Papers.«arxiv-2602.19191».modeSingleEvolution`,
  `Papers.«arxiv-2602.19191».modeSingleEvolution_solves`: single-mode closed-form solution
  (`\eqref{eq:formula_3}`) of the complex Maxwell evolution problem.
* `Papers.«arxiv-2602.19191».modeUnscaledE`, `Papers.«arxiv-2602.19191».modeUnscaledH`,
  `Papers.«arxiv-2602.19191».modeUnscaledE_eq_half_add_conj`,
  `Papers.«arxiv-2602.19191».modeUnscaledH_eq_I_half_conj_sub`,
  `Papers.«arxiv-2602.19191».modePhysicalSolution_solves`,
  `Papers.«arxiv-2602.19191».modeUnscaledFields_not_isRealMaxwellSolution`:
  real and imaginary parts (`\eqref{eq:E_H_simple}`), medium-scaled physical Maxwell solution,
  and non-vacuum failure witness for the unscaled fields.

## Source notes

In `\eqref{eq:E_H_simple}` (line 481 of `MAXWELL_CloseFormSolution_vacuum.tex`), the second
formula repeats $E_{\alpha_{\mathbf{w}}, \mathbf{w}}$ in place of
$H_{\alpha_{\mathbf{w}}, \mathbf{w}}$ and omits the medium factors $\varepsilon^{-1/2}$ and
$\mu^{-1/2}$ present in `\eqref{maxwell_complex}`. We prove `\eqref{eq:E_H_simple}` for the
unscaled components `modeUnscaledE` and `modeUnscaledH`, prove the sharp scaled solution
`modePhysicalSolution_solves` for all $\mu, \varepsilon > 0$, and verify at $(\mu, \varepsilon) =
(1, 4)$ that the unscaled pair fails `IsRealMaxwellSolution 1 4`.
-/

@[expose] public section

namespace Papers.arxiv_2602_19191

open Electromagnetism Matrix
open scoped Matrix

/-! ### Unitary Eigenmode Expansion Coefficients (`\eqref{eq:alpha}`, `\eqref{eq:a_represent_2}`) -/

section ModeCoefficients

/-- Eigenmode expansion coefficients $\alpha_{\mathbf{w}} = V_{\mathbf{w}}^{\dagger}\mathbf{a}$
in the unitary curl eigenbasis (`\eqref{eq:alpha}`). -/
noncomputable def modeCoeff (w : Vec3R) (a : Vec3C) (d : Fin 3) : ℂ :=
  ((curlEigMat w)ᴴ *ᵥ a) d

lemma modeCoeff_def (w : Vec3R) (a : Vec3C) : modeCoeff w a = (curlEigMat w)ᴴ *ᵥ a := rfl

@[simp, grind =] lemma modeCoeff_apply (w : Vec3R) (a : Vec3C) (d : Fin 3) :
    modeCoeff w a d = ((curlEigMat w)ᴴ *ᵥ a) d := rfl

lemma modeCoeff_eq_hermitianDot (w : Vec3R) (a : Vec3C) (d : Fin 3) :
    modeCoeff w a d = hermitianDot (curlEigVec w d) a := by
  rw [modeCoeff_apply, Matrix.mulVec, dotProduct, hermitianDot_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.conjTranspose_apply, curlEigMat_def, Matrix.of_apply]

@[simp] lemma modeCoeff_zero_vec (w : Vec3R) : modeCoeff w 0 = 0 := by
  rw [modeCoeff_def, Matrix.mulVec_zero]

lemma modeCoeff_add (w : Vec3R) (a b : Vec3C) :
    modeCoeff w (a + b) = modeCoeff w a + modeCoeff w b := by
  rw [modeCoeff_def, Matrix.mulVec_add]; rfl

lemma modeCoeff_smul (w : Vec3R) (c : ℂ) (a : Vec3C) :
    modeCoeff w (c • a) = c • modeCoeff w a := by
  rw [modeCoeff_def, Matrix.mulVec_smul]; rfl

/-- Sign-flip conjugate symmetry $\alpha_{1,-\mathbf{w}}(\bar{\mathbf{a}}) =
-\overline{\alpha_{1,\mathbf{w}}(\mathbf{a})}$ for $\mathbf{w} \neq 0$. -/
theorem modeCoeff_neg_vec_zero {w : Vec3R} (hw : w ≠ 0) (a : Vec3C) :
    modeCoeff (-w) (star a) 0 = -star (modeCoeff w a 0) := by
  rw [modeCoeff_eq_hermitianDot, modeCoeff_eq_hermitianDot, curlEigVec_zero_neg_vec hw]
  simp only [hermitianDot_def, Pi.neg_apply, Pi.star_apply, star_neg, neg_mul,
    Finset.sum_neg_distrib, star_sum, star_mul', star_star]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hstar : star (curlEigVec w 0 i) = curlEigVec w 0 i :=
    Complex.conj_eq_iff_im.mpr (curlEigVec_zero_im w i)
  rw [hstar, mul_comm]

/-- Sign-flip conjugate symmetry $\alpha_{2,-\mathbf{w}}(\bar{\mathbf{a}}) =
\overline{\alpha_{2,\mathbf{w}}(\mathbf{a})}$ for $\mathbf{w} \neq 0$. -/
theorem modeCoeff_neg_vec_one {w : Vec3R} (hw : w ≠ 0) (a : Vec3C) :
    modeCoeff (-w) (star a) 1 = star (modeCoeff w a 1) := by
  rw [modeCoeff_eq_hermitianDot, modeCoeff_eq_hermitianDot, curlEigVec_one_neg_vec hw]
  simp only [hermitianDot_def, Pi.star_apply, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [curlEigVec_two_eq_conj hw i, star_star, mul_comm]

/-- Sign-flip conjugate symmetry $\alpha_{3,-\mathbf{w}}(\bar{\mathbf{a}}) =
\overline{\alpha_{3,\mathbf{w}}(\mathbf{a})}$ for $\mathbf{w} \neq 0$. -/
theorem modeCoeff_neg_vec_two {w : Vec3R} (hw : w ≠ 0) (a : Vec3C) :
    modeCoeff (-w) (star a) 2 = star (modeCoeff w a 2) := by
  rw [modeCoeff_eq_hermitianDot, modeCoeff_eq_hermitianDot, curlEigVec_two_neg_vec hw]
  simp only [hermitianDot_def, Pi.star_apply, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [curlEigVec_two_eq_conj hw i, mul_comm]

/-- Exact eigenbasis reconstruction $\mathbf{a} = \sum_{d=0}^2 \alpha_{d,\mathbf{w}}
\mathbf{v}_{d,\mathbf{w}}$ (`\eqref{eq:a_represent_2}`). -/
theorem sum_modeCoeff_smul_curlEigVec (w : Vec3R) (a : Vec3C) :
    ∑ d : Fin 3, modeCoeff w a d • curlEigVec w d = a := by
  ext i
  have hmul : (curlEigMat w *ᵥ modeCoeff w a) i =
      (∑ d : Fin 3, modeCoeff w a d • curlEigVec w d) i := by
    simp only [Matrix.mulVec, dotProduct, curlEigMat_def, Matrix.of_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun d _ ↦ mul_comm _ _
  rw [← hmul, modeCoeff_def, Matrix.mulVec_mulVec, curlEigMat_mul_conjTranspose w,
    Matrix.one_mulVec]

/-- Parseval identity $\sum_{d=0}^2 |\alpha_{d,\mathbf{w}}|^2 = \|\mathbf{a}\|_2^2$. -/
theorem sum_normSq_modeCoeff (w : Vec3R) (a : Vec3C) :
    ∑ d : Fin 3, ‖modeCoeff w a d‖ ^ 2 = complexVecNormSq a := by
  have hdot : hermitianDot (modeCoeff w a) (modeCoeff w a) = hermitianDot a a := by
    calc hermitianDot (modeCoeff w a) (modeCoeff w a)
        = star (modeCoeff w a) ⬝ᵥ modeCoeff w a := by simp [hermitianDot_def, dotProduct]
      _ = (star a ᵥ* ((curlEigMat w)ᴴ)ᴴ) ⬝ᵥ ((curlEigMat w)ᴴ *ᵥ a) := by
          rw [modeCoeff_def, Matrix.star_mulVec]
      _ = star a ⬝ᵥ (curlEigMat w *ᵥ ((curlEigMat w)ᴴ *ᵥ a)) := by
          rw [Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec]
      _ = star a ⬝ᵥ ((curlEigMat w * (curlEigMat w)ᴴ) *ᵥ a) := by rw [Matrix.mulVec_mulVec]
      _ = hermitianDot a a := by
          rw [curlEigMat_mul_conjTranspose w, Matrix.one_mulVec]
          simp [hermitianDot_def, dotProduct]
  rw [hermitianDot_self, hermitianDot_self] at hdot
  have hre := congrArg Complex.re hdot
  rw [Complex.ofReal_re, Complex.ofReal_re] at hre
  simpa [complexVecNormSq_def] using hre

/-- Unit sup-norm bound $\|\mathbf{v}_{d,\mathbf{w}}\|_{\infty} \le 1$ for every normalized
eigenvector. -/
theorem norm_curlEigVec_le_one (w : Vec3R) (d : Fin 3) : ‖curlEigVec w d‖ ≤ 1 := by
  have h1 : complexVecNormSq (curlEigVec w d) = 1 := by
    have hU := congr_fun (congr_fun (conjTranspose_mul_curlEigMat w) d) d
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, curlEigMat_def, Matrix.of_apply,
      Matrix.one_apply_eq] at hU
    have hre := congrArg Complex.re hU
    rw [← hermitianDot_def, hermitianDot_self, Complex.ofReal_re, Complex.one_re] at hre
    exact hre
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have hi : ‖curlEigVec w d i‖ ^ 2 ≤ 1 ^ 2 := by
    calc ‖curlEigVec w d i‖ ^ 2
        ≤ ∑ j : Fin 3, ‖curlEigVec w d j‖ ^ 2 :=
          Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖curlEigVec w d j‖) (Finset.mem_univ i)
      _ = 1 ^ 2 := by rw [← complexVecNormSq_def, h1]; norm_num
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hi

/-- Uniform wave-vector-independent modal norm bound
$\|\alpha_{d,\mathbf{w}} \mathbf{v}_{d,\mathbf{w}}\| \le 3 \|\mathbf{a}\|$. -/
theorem norm_modeCoeff_smul_curlEigVec_le (w : Vec3R) (a : Vec3C) (d : Fin 3) :
    ‖modeCoeff w a d • curlEigVec w d‖ ≤ 3 * ‖a‖ := by
  have hca : ‖modeCoeff w a d‖ ≤ 3 * ‖a‖ := by
    have hsq : ‖modeCoeff w a d‖ ^ 2 ≤ complexVecNormSq a := by
      calc ‖modeCoeff w a d‖ ^ 2
          ≤ ∑ k : Fin 3, ‖modeCoeff w a k‖ ^ 2 :=
            Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖modeCoeff w a k‖) (Finset.mem_univ d)
        _ = complexVecNormSq a := sum_normSq_modeCoeff w a
    have h0 : ‖a 0‖ ^ 2 ≤ ‖a‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_le_pi_norm a 0)
    have h1 : ‖a 1‖ ^ 2 ≤ ‖a‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_le_pi_norm a 1)
    have h2 : ‖a 2‖ ^ 2 ≤ ‖a‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_le_pi_norm a 2)
    have hnorm : complexVecNormSq a ≤ (3 * ‖a‖) ^ 2 := by
      rw [complexVecNormSq_def, Fin.sum_univ_three]
      linarith [sq_nonneg ‖a‖]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hsq.trans hnorm)
  calc ‖modeCoeff w a d • curlEigVec w d‖
      = ‖modeCoeff w a d‖ * ‖curlEigVec w d‖ := norm_smul _ _
    _ ≤ (3 * ‖a‖) * 1 := mul_le_mul hca (norm_curlEigVec_le_one w d) (norm_nonneg _) (by positivity)
    _ = 3 * ‖a‖ := mul_one _

end ModeCoefficients

/-! ### Single-Mode Complex Solution (`\eqref{eq:formula_3}`) and Real Recovery -/

section SingleModeEvolution

/-- Closed-form single-mode complex Maxwell solution $F_{\alpha_{\mathbf{w}},\mathbf{w}}(t, x)$
(`Proposition 1`, `\eqref{eq:formula_3}`). -/
noncomputable def modeSingleEvolution (μ ε : ℝ) (w : Vec3R) (a : Vec3C)
    (t : ℝ) (x : Vec3R) : Vec3C :=
  ∑ d : Fin 3,
    Complex.exp (-Complex.I * ((t : ℂ) * (curlEigVal w d : ℂ) / (Real.sqrt (μ * ε) : ℂ))) •
      (modeCoeff w a d • (modePlaneWave w x • curlEigVec w d))

lemma modeSingleEvolution_def (μ ε : ℝ) (w : Vec3R) (a : Vec3C) (t : ℝ) (x : Vec3R) :
    modeSingleEvolution μ ε w a t x =
      ∑ d : Fin 3,
        Complex.exp (-Complex.I * ((t : ℂ) * (curlEigVal w d : ℂ) / (Real.sqrt (μ * ε) : ℂ))) •
          (modeCoeff w a d • (modePlaneWave w x • curlEigVec w d)) := rfl

/-- Initial value `modeSingleEvolution μ ε w a 0 x = modePlaneWave w x • a`. -/
@[simp] theorem modeSingleEvolution_zero_time (μ ε : ℝ) (w : Vec3R) (a : Vec3C) (x : Vec3R) :
    modeSingleEvolution μ ε w a 0 x = modePlaneWave w x • a := by
  simp only [modeSingleEvolution_def, Complex.ofReal_zero, zero_mul, zero_div, mul_zero,
    Complex.exp_zero, one_smul]
  simp_rw [smul_comm (modeCoeff w a _) (modePlaneWave w x)]
  rw [← Finset.smul_sum, sum_modeCoeff_smul_curlEigVec]

/-- Single-mode evolution solves `IsComplexMaxwellSolution` (`\eqref{maxwell_complex}`,
Proposition 1). -/
theorem modeSingleEvolution_solves {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε)
    (w : Vec3R) (a : Vec3C) :
    IsComplexMaxwellSolution μ ε (modeSingleEvolution μ ε w a) (fun x ↦ modePlaneWave w x • a) := by
  have hsqrt_ne : (Real.sqrt (μ * ε) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos hμ hε)).ne'
  rw [isComplexMaxwellSolution_def]
  have hterm_deriv : ∀ (t : ℝ) (x : Vec3R) (d : Fin 3),
      HasDerivAt
        (fun s : ℝ ↦
          Complex.exp (-Complex.I * ((s : ℂ) * (curlEigVal w d : ℂ) / (Real.sqrt (μ * ε) : ℂ))) •
            (modeCoeff w a d • (modePlaneWave w x • curlEigVec w d)))
        ((-Complex.I * ((curlEigVal w d : ℂ) / (Real.sqrt (μ * ε) : ℂ)) *
            Complex.exp
              (-Complex.I * ((t : ℂ) * (curlEigVal w d : ℂ) / (Real.sqrt (μ * ε) : ℂ)))) •
          (modeCoeff w a d • (modePlaneWave w x • curlEigVec w d))) t := by
    intro t x d
    have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
    have harg : HasDerivAt
        (fun s : ℝ ↦ -Complex.I * ((s : ℂ) * (curlEigVal w d : ℂ) / (Real.sqrt (μ * ε) : ℂ)))
        (-Complex.I * ((curlEigVal w d : ℂ) / (Real.sqrt (μ * ε) : ℂ))) t := by
      have h1 := (((hlin.mul_const (curlEigVal w d : ℂ)).div_const
        (Real.sqrt (μ * ε) : ℂ)).const_mul (-Complex.I))
      convert h1 using 1
      simp only [one_mul]
    have hexp := (Complex.hasDerivAt_exp _).comp t harg
    simpa [mul_comm] using hexp.smul_const (modeCoeff w a d • (modePlaneWave w x • curlEigVec w d))
  have hdiff : ∀ (t : ℝ) (x : Vec3R) (d : Fin 3), DifferentiableAt ℝ
      (fun y ↦
        Complex.exp (-Complex.I * ((t : ℂ) * (curlEigVal w d : ℂ) / (Real.sqrt (μ * ε) : ℂ))) •
          (modeCoeff w a d • (modePlaneWave w y • curlEigVec w d))) x := by
    intro t x d
    have hp : DifferentiableAt ℝ (fun y ↦ modePlaneWave w y • curlEigVec w d) x := by
      have hpeq : (fun y ↦ modePlaneWave w y • curlEigVec w d) =
          fun y ↦ planeWavePhase 1 w y • curlEigVec w d := by
        ext y; rw [modePlaneWave_def]
      rw [hpeq]
      exact (differentiableAt_planeWavePhase 1 w x).smul_const (curlEigVec w d)
    have h1 : DifferentiableAt ℝ
        (fun y ↦ modeCoeff w a d • (modePlaneWave w y • curlEigVec w d)) x :=
      hp.const_smul (modeCoeff w a d)
    exact h1.const_smul
      (Complex.exp (-Complex.I * ((t : ℂ) * (curlEigVal w d : ℂ) / (Real.sqrt (μ * ε) : ℂ))))
  refine ⟨fun t x ↦ ?_, fun t x ↦ ?_, fun t x ↦ ?_, fun x ↦ modeSingleEvolution_zero_time μ ε w a x⟩
  · let f : Fin 3 → Vec3R → Vec3C := fun d y ↦
      Complex.exp (-Complex.I * ((t : ℂ) * (curlEigVal w d : ℂ) / (Real.sqrt (μ * ε) : ℂ))) •
        (modeCoeff w a d • (modePlaneWave w y • curlEigVec w d))
    have hdiff' : ∀ d : Fin 3, DifferentiableAt ℝ (f d) x := fun d ↦ hdiff t x d
    have h12 : DifferentiableAt ℝ (fun y ↦ f 1 y + f 2 y) x := (hdiff' 1).add (hdiff' 2)
    have hfun : modeSingleEvolution μ ε w a t = fun y ↦ f 0 y + (f 1 y + f 2 y) := by
      funext y
      simp only [modeSingleEvolution_def, Fin.sum_univ_three, add_assoc, f]
    rw [hfun]
    exact (hdiff' 0).add h12
  · have hsum_deriv : HasDerivAt (fun s ↦ modeSingleEvolution μ ε w a s x)
        (∑ d : Fin 3,
          (-Complex.I * ((curlEigVal w d : ℂ) / (Real.sqrt (μ * ε) : ℂ)) *
              Complex.exp
                (-Complex.I * ((t : ℂ) * (curlEigVal w d : ℂ) / (Real.sqrt (μ * ε) : ℂ)))) •
            (modeCoeff w a d • (modePlaneWave w x • curlEigVec w d))) t := by
      simpa only [modeSingleEvolution_def] using HasDerivAt.fun_sum fun d _ ↦ hterm_deriv t x d
    exact hsum_deriv.differentiableAt
  · have hsum_deriv : HasDerivAt (fun s ↦ modeSingleEvolution μ ε w a s x)
        (∑ d : Fin 3,
          (-Complex.I * ((curlEigVal w d : ℂ) / (Real.sqrt (μ * ε) : ℂ)) *
              Complex.exp
                (-Complex.I * ((t : ℂ) * (curlEigVal w d : ℂ) / (Real.sqrt (μ * ε) : ℂ)))) •
            (modeCoeff w a d • (modePlaneWave w x • curlEigVec w d))) t := by
      simpa only [modeSingleEvolution_def] using HasDerivAt.fun_sum fun d _ ↦ hterm_deriv t x d
    let f : Fin 3 → Vec3R → Vec3C := fun d y ↦
      Complex.exp (-Complex.I * ((t : ℂ) * (curlEigVal w d : ℂ) / (Real.sqrt (μ * ε) : ℂ))) •
        (modeCoeff w a d • (modePlaneWave w y • curlEigVec w d))
    have hdiff' : ∀ d : Fin 3, DifferentiableAt ℝ (f d) x := fun d ↦ hdiff t x d
    have h12 : DifferentiableAt ℝ (fun y ↦ f 1 y + f 2 y) x := (hdiff' 1).add (hdiff' 2)
    have hfun : modeSingleEvolution μ ε w a t = fun y ↦ f 0 y + (f 1 y + f 2 y) := by
      funext y
      simp only [modeSingleEvolution_def, Fin.sum_univ_three, add_assoc, f]
    have hcurl_sum : curl3DC (modeSingleEvolution μ ε w a t) x =
        ∑ d : Fin 3,
          Complex.exp (-Complex.I * ((t : ℂ) * (curlEigVal w d : ℂ) / (Real.sqrt (μ * ε) : ℂ))) •
            (modeCoeff w a d •
              curl3DC (fun y ↦ modePlaneWave w y • curlEigVec w d) x) := by
      rw [hfun, curl3DC_add (hdiff' 0) h12,
        curl3DC_add (hdiff' 1) (hdiff' 2), Fin.sum_univ_three, add_assoc]
      have hc : ∀ d : Fin 3,
          curl3DC (f d) x =
            Complex.exp
                (-Complex.I * ((t : ℂ) * (curlEigVal w d : ℂ) / (Real.sqrt (μ * ε) : ℂ))) •
              (modeCoeff w a d •
                curl3DC (fun y ↦ modePlaneWave w y • curlEigVec w d) x) := by
        intro d
        have hp : DifferentiableAt ℝ (fun y ↦ modePlaneWave w y • curlEigVec w d) x := by
          have hpeq : (fun y ↦ modePlaneWave w y • curlEigVec w d) =
              fun y ↦ planeWavePhase 1 w y • curlEigVec w d := by
            ext y; rw [modePlaneWave_def]
          rw [hpeq]
          exact (differentiableAt_planeWavePhase 1 w x).smul_const (curlEigVec w d)
        have hp' : DifferentiableAt ℝ
            (fun y ↦ modeCoeff w a d • (modePlaneWave w y • curlEigVec w d)) x :=
          hp.const_smul (modeCoeff w a d)
        dsimp only [f]
        rw [curl3DC_smul _ hp', curl3DC_smul _ hp]
      rw [hc 0, hc 1, hc 2]
    rw [timeDerivC_def, hsum_deriv.deriv, maxwellOpA_def, hcurl_sum, Finset.smul_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [curl3DC_curlEigVec_modePlaneWave w d x]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_inv]
    field_simp [hsqrt_ne]

/-- Unscaled real part $\mathrm{Re}\,F_{\alpha_{\mathbf{w}}, \mathbf{w}}$
(`\eqref{eq:E_H_simple}`). -/
noncomputable def modeUnscaledE (μ ε : ℝ) (w : Vec3R) (a : Vec3C)
    (t : ℝ) (x : Vec3R) : Vec3R :=
  complexFieldRe (modeSingleEvolution μ ε w a t x)

lemma modeUnscaledE_def (μ ε : ℝ) (w : Vec3R) (a : Vec3C) (t : ℝ) (x : Vec3R) :
    modeUnscaledE μ ε w a t x = complexFieldRe (modeSingleEvolution μ ε w a t x) := rfl

@[simp, grind =] lemma modeUnscaledE_apply (μ ε : ℝ) (w : Vec3R) (a : Vec3C)
    (t : ℝ) (x : Vec3R) (i : Fin 3) :
    modeUnscaledE μ ε w a t x i = (modeSingleEvolution μ ε w a t x i).re := rfl

/-- Unscaled imaginary part $\mathrm{Im}\,F_{\alpha_{\mathbf{w}}, \mathbf{w}}$
(`\eqref{eq:E_H_simple}`). -/
noncomputable def modeUnscaledH (μ ε : ℝ) (w : Vec3R) (a : Vec3C)
    (t : ℝ) (x : Vec3R) : Vec3R :=
  complexFieldIm (modeSingleEvolution μ ε w a t x)

lemma modeUnscaledH_def (μ ε : ℝ) (w : Vec3R) (a : Vec3C) (t : ℝ) (x : Vec3R) :
    modeUnscaledH μ ε w a t x = complexFieldIm (modeSingleEvolution μ ε w a t x) := rfl

@[simp, grind =] lemma modeUnscaledH_apply (μ ε : ℝ) (w : Vec3R) (a : Vec3C)
    (t : ℝ) (x : Vec3R) (i : Fin 3) :
    modeUnscaledH μ ε w a t x i = (modeSingleEvolution μ ε w a t x i).im := rfl

/-- Formula `\eqref{eq:E_H_simple}` for the real part:
$\mathrm{Re}\,F = \frac{1}{2}(F + \bar{F})$. -/
theorem modeUnscaledE_eq_half_add_conj (μ ε : ℝ) (w : Vec3R) (a : Vec3C) (t : ℝ) (x : Vec3R) :
    realToComplexVec (modeUnscaledE μ ε w a t x) =
      (1 / 2 : ℂ) •
        (modeSingleEvolution μ ε w a t x + star (modeSingleEvolution μ ε w a t x)) := by
  ext i
  apply Complex.ext <;> simp [modeUnscaledE_def]; ring

/-- Formula `\eqref{eq:E_H_simple}` for the imaginary part:
$\mathrm{Im}\,F = \frac{i}{2}(\bar{F} - F)$. -/
theorem modeUnscaledH_eq_I_half_conj_sub (μ ε : ℝ) (w : Vec3R) (a : Vec3C) (t : ℝ) (x : Vec3R) :
    realToComplexVec (modeUnscaledH μ ε w a t x) =
      (Complex.I / 2) •
        (star (modeSingleEvolution μ ε w a t x) - modeSingleEvolution μ ε w a t x) := by
  ext i
  apply Complex.ext <;> simp [modeUnscaledH_def]; ring

/-- Sharp medium-scaled single-mode solution of `IsRealMaxwellSolution μ ε` for all
$\mu, \varepsilon > 0$ (repairing `\eqref{eq:E_H_simple}`). -/
theorem modePhysicalSolution_solves {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε)
    (w : Vec3R) (a : Vec3C) :
    IsRealMaxwellSolution μ ε
      (fun t x ↦ (Real.sqrt μ)⁻¹ • modeUnscaledH μ ε w a t x)
      (fun t x ↦ (Real.sqrt ε)⁻¹ • modeUnscaledE μ ε w a t x)
      (fun x ↦ (Real.sqrt μ)⁻¹ • modeUnscaledH μ ε w a 0 x)
      (fun x ↦ (Real.sqrt ε)⁻¹ • modeUnscaledE μ ε w a 0 x) := by
  have hμ_ne : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  have hε_ne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have hF := modeSingleEvolution_solves hμ hε w a
  have hinit : (fun x ↦ modePlaneWave w x • a) =
      maxwellComplexField μ ε
        (fun _ x ↦ (Real.sqrt μ)⁻¹ • modeUnscaledH μ ε w a 0 x)
        (fun _ x ↦ (Real.sqrt ε)⁻¹ • modeUnscaledE μ ε w a 0 x) 0 := by
    ext x i
    rw [← modeSingleEvolution_zero_time μ ε w a x, maxwellComplexField_def]
    simp only [Pi.add_apply, Pi.smul_apply, realToComplexVec_apply, modeUnscaledE_apply,
      modeUnscaledH_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv]
    have hμC : (Real.sqrt μ : ℂ) * ((Real.sqrt μ)⁻¹ : ℂ) = 1 := by
      exact_mod_cast mul_inv_cancel₀ hμ_ne
    have hεC : (Real.sqrt ε : ℂ) * ((Real.sqrt ε)⁻¹ : ℂ) = 1 := by
      exact_mod_cast mul_inv_cancel₀ hε_ne
    rw [← mul_assoc (Real.sqrt ε : ℂ), hεC, one_mul, ← mul_assoc (Real.sqrt μ : ℂ), hμC,
      one_mul, mul_comm Complex.I]
    exact (Complex.re_add_im (modeSingleEvolution μ ε w a 0 x i)).symm
  rw [hinit] at hF
  simpa only [modeUnscaledH_def, modeUnscaledE_def] using
    isRealMaxwellSolution_of_isComplexMaxwellSolution hμ hε hF

/-- Case-1 counterexample for `\eqref{eq:E_H_simple}`: when $(\mu, \varepsilon) = (1, 4)$, the
unscaled `(modeUnscaledH, modeUnscaledE)` fails `IsRealMaxwellSolution 1 4`. -/
theorem modeUnscaledFields_not_isRealMaxwellSolution (H₀ E₀ : Vec3R → Vec3R) :
    ¬ IsRealMaxwellSolution 1 4
      (modeUnscaledH 1 4 ![1, 0, 0] ![0, 1, Complex.I])
      (modeUnscaledE 1 4 ![1, 0, 0] ![0, 1, Complex.I]) H₀ E₀ := by
  let w : Vec3R := ![1, 0, 0]
  let a : Vec3C := ![0, 1, Complex.I]
  let F := modeSingleEvolution 1 4 w a
  rintro hsol
  obtain ⟨_, hE_space, _, _, hH_eq, _, _, _⟩ := (isRealMaxwellSolution_def _ _ _ _ _ _).mp hsol
  have hphys := modePhysicalSolution_solves (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 4) w a
  obtain ⟨_, _, _, _, hHp_eq, _, _, _⟩ := (isRealMaxwellSolution_def _ _ _ _ _ _).mp hphys
  obtain ⟨_, hF_time, hF_eq, _⟩ := (isComplexMaxwellSolution_def _ _ _ _).mp
    (modeSingleEvolution_solves (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 4) w a)
  have hF0 : modeSingleEvolution 1 4 w a 0 = fun y ↦ modePlaneWave w y • a :=
    funext fun y ↦ modeSingleEvolution_zero_time 1 4 w a y
  have hdt := hF_eq 0 0
  rw [maxwellOpA_def, hF0, curl3DC_smul_modePlaneWave w a 0, modePlaneWave_zero_point] at hdt
  have hdt1 := congr_arg Complex.im (congr_fun hdt 1)
  have hsqrt4 : Real.sqrt (1 * 4) = 2 := by
    rw [one_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [Pi.smul_apply, smul_eq_mul, hsqrt4, cross_apply, realToComplexVec_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, w, a] at hdt1
  norm_num [Complex.I_sq] at hdt1
  have hdecomp := congr_arg Complex.im (congr_fun
    (timeDerivC_eq_re_add_I_smul_im (hF_time 0 0)) 1)
  simp only [Pi.add_apply, Pi.smul_apply, realToComplexVec_apply, smul_eq_mul, Complex.add_im,
    Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    zero_mul, one_mul, zero_add] at hdecomp
  have hdtH : timeDerivR (modeUnscaledH 1 4 w a) 0 0 1 = -1 / 2 := by
    change timeDerivR (fun s y ↦ complexFieldIm (F s y)) 0 0 1 = -1 / 2
    linarith
  have hsqrt1 : Real.sqrt 1 = 1 := Real.sqrt_one
  have hsqrt4' : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hHp0 := congr_fun (hHp_eq 0 0) 1
  simp only [hsqrt1, hsqrt4', inv_one, one_smul, Pi.smul_apply, smul_eq_mul] at hHp0
  have hE_diff : DifferentiableAt ℝ (fun y ↦ realToComplexVec (modeUnscaledE 1 4 w a 0 y)) 0 :=
    differentiableAt_pi.mpr fun i ↦
      Complex.ofRealCLM.differentiableAt.comp 0 (differentiableAt_pi.mp (hE_space 0 0) i)
  have hcurl_smul : realCurl3D (fun x ↦ (2 : ℝ)⁻¹ • modeUnscaledE 1 4 w a 0 x) 0 =
      (2 : ℝ)⁻¹ • realCurl3D (modeUnscaledE 1 4 w a 0) 0 := by
    ext i
    rw [realCurl3D_def, realCurl3D_def]
    simp_rw [realToComplexVec_smul]
    rw [curl3DC_smul _ hE_diff]
    simp [complexFieldRe_apply]
  rw [hcurl_smul, Pi.smul_apply, smul_eq_mul] at hHp0
  have hH0 := congr_fun (hH_eq 0 0) 1
  simp only [inv_one, Pi.smul_apply, smul_eq_mul] at hH0
  linarith

end SingleModeEvolution

end Papers.arxiv_2602_19191
