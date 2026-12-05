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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Demonstrative Analytic Solutions of the Time-Domain Maxwell Equations

This module formalizes the two closed-form analytic solutions of the three-dimensional time-domain
Maxwell curl equations in vacuum ($\mu = 1, \varepsilon = 1$) in Section 4 of
`MAXWELL_CloseFormSolution_vacuum.tex` (`arXiv:2602.19191v2`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Diagonal regime ($r_w = 0$, Subsection 4.1)**: two-mode plane-wave decomposition for
   $w = \pm 2\pi(1, 1, 1)^T$, expansion coefficients, single-mode evolutions $\mathbf{F}_1$ and
   $\mathbf{F}_2$, recovery of $(\mathbf{H}, \mathbf{E})$, and Maxwell verification.
2. **Non-diagonal regime ($r_w \neq 0$, Subsection 4.2)**: spectral invariants, normalized
   eigenvectors $v_{1,w}, v_{2,w}, v_{3,w}$, expansion coefficients, closed-form solution
   $\mathbf{F}(t, x)$ and its trigonometric form, real fields $(\mathbf{H}, \mathbf{E})$, spatial
   curl identities, and Maxwell verification.

## Main declarations

* Subsection 4.1: `example1E₀`, `example1H₀`, `example1F₀`, `example1WaveVec`, `example1ModeCoeff`,
  `example1_curlEigVal`, `example1_modeCoeff_pos`, `example1_modeCoeff_neg`,
  `example1_modeSingleEvolution_pos`, `example1_modeSingleEvolution_neg`, `example1E`, `example1H`,
  `example1_modeSingleEvolution_sum`, `example1_complexSol_solves`,
  `example1_isRealMaxwellSolution`.
* Subsection 4.2: `example2WaveVec`, `example2ModeCoeff`, `example2E₀`, `example2H₀`, `example2F₀`,
  `example2_invariants`, `example2_curlEigVec`, `example2_modeCoeff`, `example2ComplexSol`,
  `example2ComplexSol_eq_formula`, `example2ComplexSol_eq_trig`, `example2E`, `example2H`,
  `example2ComplexSol_re_im`, `example2ComplexSol_solves`, `example2_realCurl3D_identities`,
  `example2_isRealMaxwellSolution`.

## Source correspondence

Corresponds to `MAXWELL_CloseFormSolution_vacuum.tex`
(`arXiv:2602.19191v2`), Section 4 (`\label{sec:example}`): Subsection 4.1
(`\eqref{eq:sample_1_E}`, `\eqref{eq:sample_1_H}`, lines 605–714) and Subsection 4.2 (L715–827).

## Source notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_19191

open Electromagnetism
open scoped Matrix

/-! ### Trigonometric and Differential Calculus Helpers -/

section Helpers

private lemma exp_I_mul_ofReal (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
  rw [mul_comm Complex.I, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring

private lemma exp_neg_I_mul_ofReal (θ : ℝ) :
    Complex.exp (-Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
  have h : -Complex.I * (θ : ℂ) = Complex.I * ((-θ : ℝ) : ℂ) := by push_cast; ring
  rw [h, exp_I_mul_ofReal, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]; ring

private lemma exp_I_add_exp_neg_I (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-Complex.I * (θ : ℂ)) =
      2 * (Real.cos θ : ℂ) := by
  rw [exp_I_mul_ofReal, exp_neg_I_mul_ofReal]; ring

private lemma hasFDerivAt_dotProduct_const (w x : Vec3R) :
    HasFDerivAt (fun y : Vec3R ↦ w ⬝ᵥ y)
      (∑ j : Fin 3,
        (w j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) x := by
  have hfun : (fun y : Vec3R ↦ w ⬝ᵥ y) = fun y ↦ ∑ j : Fin 3, w j * y j := by
    ext y; simp [dotProduct]
  rw [hfun]
  simpa using HasFDerivAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).hasFDerivAt.const_smul (w j)

private lemma realCurl3D_cos_and_sin_smul (w v x : Vec3R) :
    realCurl3D (fun y ↦ Real.cos (w ⬝ᵥ y) • v) x = (-Real.sin (w ⬝ᵥ x)) • (w ⨯₃ v) ∧
      realCurl3D (fun y ↦ Real.sin (w ⬝ᵥ y) • v) x = Real.cos (w ⬝ᵥ x) • (w ⨯₃ v) := by
  let u : Vec3R → Vec3R := fun y ↦ Real.cos (w ⬝ᵥ y) • v
  let z : Vec3R → Vec3R := fun y ↦ Real.sin (w ⬝ᵥ y) • v
  have hdot := (hasFDerivAt_dotProduct_const w x).differentiableAt
  have hu : DifferentiableAt ℝ u x := ((Real.differentiable_cos _).comp x hdot).smul_const v
  have hz : DifferentiableAt ℝ z x := ((Real.differentiable_sin _).comp x hdot).smul_const v
  have huc : DifferentiableAt ℝ (fun y ↦ realToComplexVec (u y)) x :=
    differentiableAt_pi.mpr fun i ↦
      Complex.ofRealCLM.differentiableAt.comp x (differentiableAt_pi.mp hu i)
  have hzc : DifferentiableAt ℝ (fun y ↦ realToComplexVec (z y)) x :=
    differentiableAt_pi.mpr fun i ↦
      Complex.ofRealCLM.differentiableAt.comp x (differentiableAt_pi.mp hz i)
  have hmode : (fun y ↦ modePlaneWave w y • realToComplexVec v) =
      fun y ↦ realToComplexVec (u y) + Complex.I • realToComplexVec (z y) := by
    ext y i
    simp only [Pi.smul_apply, Pi.add_apply, modePlaneWave_apply, exp_I_mul_ofReal,
      realToComplexVec_apply, smul_eq_mul, u, z, Complex.ofReal_mul]; ring
  have hcu : curl3DC (fun y ↦ realToComplexVec (u y) + Complex.I • realToComplexVec (z y)) x =
      curl3DC (fun y ↦ realToComplexVec (u y)) x +
        Complex.I • curl3DC (fun y ↦ realToComplexVec (z y)) x :=
    (curl3DC_add huc (hzc.const_smul Complex.I)).trans
      (congr_arg _ (curl3DC_smul Complex.I hzc))
  have hcurl := curl3DC_smul_modePlaneWave w (realToComplexVec v) x
  rw [hmode, hcu, curl3DC_realToComplexVec hu, curl3DC_realToComplexVec hz,
    ← realToComplexVec_crossProduct, modePlaneWave_apply, exp_I_mul_ofReal] at hcurl
  have hre := congr_arg complexFieldRe hcurl
  have him := congr_arg complexFieldIm hcurl
  simp only [complexFieldRe_add, complexFieldIm_add, complexFieldRe_realToComplexVec,
    complexFieldIm_realToComplexVec, complexFieldRe_I_mul_realToComplexVec,
    complexFieldIm_I_mul_realToComplexVec, add_zero, zero_add] at hre him
  refine ⟨?_, ?_⟩ <;> ext i
  · have hi := congr_fun hre i
    simp only [complexFieldRe_apply, Pi.smul_apply, realToComplexVec_apply, smul_eq_mul,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im] at hi ⊢; linarith
  · have hi := congr_fun him i
    simp only [complexFieldIm_apply, Pi.smul_apply, realToComplexVec_apply, smul_eq_mul,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im] at hi ⊢; linarith

private lemma isComplexMaxwellSolution_add {μ ε : ℝ}
    {F₁ F₂ : ℝ → Vec3R → Vec3C} {F₀₁ F₀₂ : Vec3R → Vec3C}
    (h1 : IsComplexMaxwellSolution μ ε F₁ F₀₁) (h2 : IsComplexMaxwellSolution μ ε F₂ F₀₂) :
    IsComplexMaxwellSolution μ ε (fun t x ↦ F₁ t x + F₂ t x) (fun x ↦ F₀₁ x + F₀₂ x) := by
  obtain ⟨h1s, h1t, h1eq, h10⟩ := (isComplexMaxwellSolution_def _ _ _ _).mp h1
  obtain ⟨h2s, h2t, h2eq, h20⟩ := (isComplexMaxwellSolution_def _ _ _ _).mp h2
  refine (isComplexMaxwellSolution_def _ _ _ _).mpr
    ⟨fun t x ↦ (h1s t x).add (h2s t x), fun t x ↦ (h1t t x).add (h2t t x), fun t x ↦ ?_, ?_⟩
  · rw [timeDerivC_def, deriv_fun_add (h1t t x) (h2t t x), ← timeDerivC_def, ← timeDerivC_def,
      h1eq t x, h2eq t x, maxwellOpA_def, maxwellOpA_def, maxwellOpA_def,
      curl3DC_add (h1s t x) (h2s t x), smul_add, smul_add]
  · intro x; simp [h10 x, h20 x]

end Helpers

/-! ### Subsection 4.1: Diagonal Eigenvector Basis Example ($r_w = 0$) -/

section Example1

/-- Initial electric field $\mathbf{E}(\mathbf{x}, 0)$ in Subsection 4.1. -/
noncomputable def example1E₀ (x : Vec3R) : Vec3R :=
  Real.cos (2 * Real.pi * (x 0 + x 1 + x 2)) • ![1, -2, 1]
lemma example1E₀_def (x : Vec3R) :
    example1E₀ x = Real.cos (2 * Real.pi * (x 0 + x 1 + x 2)) • ![1, -2, 1] := rfl

/-- Initial magnetic field $\mathbf{H}(\mathbf{x}, 0)$ in Subsection 4.1. -/
noncomputable def example1H₀ (x : Vec3R) : Vec3R :=
  Real.cos (2 * Real.pi * (x 0 + x 1 + x 2)) • ![Real.sqrt 3, 0, -Real.sqrt 3]
lemma example1H₀_def (x : Vec3R) : example1H₀ x =
    Real.cos (2 * Real.pi * (x 0 + x 1 + x 2)) • ![Real.sqrt 3, 0, -Real.sqrt 3] := rfl

/-- Initial complex field $\mathbf{F}(\mathbf{x}, 0) = \mathbf{E}_0(\mathbf{x}) +
i\mathbf{H}_0(\mathbf{x})$ in Subsection 4.1 ($\mu = 1, \varepsilon = 1$). -/
noncomputable def example1F₀ (x : Vec3R) : Vec3C :=
  maxwellComplexField 1 1 (fun _ ↦ example1H₀) (fun _ ↦ example1E₀) 0 x
lemma example1F₀_def (x : Vec3R) :
    example1F₀ x = maxwellComplexField 1 1 (fun _ ↦ example1H₀) (fun _ ↦ example1E₀) 0 x := rfl
lemma example1F₀_eq (x : Vec3R) : example1F₀ x =
    realToComplexVec (example1E₀ x) + Complex.I • realToComplexVec (example1H₀ x) := by
  simp [example1F₀_def, maxwellComplexField_def]

/-- Wave vector $\mathbf{w} = 2\pi(1, 1, 1)^T$ in Subsection 4.1. -/
noncomputable def example1WaveVec : Vec3R := ![2 * Real.pi, 2 * Real.pi, 2 * Real.pi]
lemma example1WaveVec_def : example1WaveVec = ![2 * Real.pi, 2 * Real.pi, 2 * Real.pi] := rfl

/-- Fourier modal amplitude $\mathbf{a} = (\frac{1 + i\sqrt{3}}{2}, -1, \frac{1 - i\sqrt{3}}{2})^T$
in Subsection 4.1. -/
noncomputable def example1ModeCoeff : Vec3C :=
  ![(1 + Complex.I * Real.sqrt 3) / 2, -1, (1 - Complex.I * Real.sqrt 3) / 2]
lemma example1ModeCoeff_def : example1ModeCoeff =
    ![(1 + Complex.I * Real.sqrt 3) / 2, -1, (1 - Complex.I * Real.sqrt 3) / 2] := rfl

/-- The wave vector $\mathbf{w} = 2\pi(1, 1, 1)^T$ is nonzero. -/
theorem example1WaveVec_ne_zero : example1WaveVec ≠ 0 := by
  intro h0
  have h := congr_fun h0 0
  simp only [example1WaveVec, Matrix.cons_val_zero, Pi.zero_apply] at h
  linarith [Real.pi_pos]

/-- The wave vector $\mathbf{w} = 2\pi(1, 1, 1)^T$ lies in the diagonal regime
$\mathbf{r}_{\mathbf{w}} = 0$. -/
theorem example1_diffVecR : diffVecR example1WaveVec = 0 := by
  ext i; fin_cases i <;> simp [example1WaveVec, diffVecR]

/-- Euclidean norm $|\mathbf{w}| = 2\pi\sqrt{3}$ in Subsection 4.1. -/
theorem example1_euclidNormR : euclidNormR example1WaveVec = 2 * Real.pi * Real.sqrt 3 := by
  rw [euclidNormR_def, normSqR_eq_sum_sq]
  have hsum : example1WaveVec 0 ^ 2 + example1WaveVec 1 ^ 2 + example1WaveVec 2 ^ 2 =
      3 * (2 * Real.pi) ^ 2 := by
    simp only [example1WaveVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  rw [hsum, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity), mul_comm]

/-- Curl eigenvalues $\mu_{1,\mathbf{w}} = 0$, $\mu_{2,\mathbf{w}} = -2\pi\sqrt{3}$,
and $\mu_{3,\mathbf{w}} = 2\pi\sqrt{3}$ in Subsection 4.1. -/
theorem example1_curlEigVal :
    curlEigVal example1WaveVec 0 = 0 ∧
      curlEigVal example1WaveVec 1 = -(2 * Real.pi * Real.sqrt 3) ∧
      curlEigVal example1WaveVec 2 = 2 * Real.pi * Real.sqrt 3 :=
  ⟨curlEigVal_zero _, by rw [curlEigVal_one, example1_euclidNormR],
    by rw [curlEigVal_two, example1_euclidNormR]⟩

private lemma example1WaveVec_dotProduct (x : Vec3R) :
    example1WaveVec ⬝ᵥ x = 2 * Real.pi * (x 0 + x 1 + x 2) := by
  simp only [example1WaveVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring

/-- Two-mode Fourier decomposition $\mathbf{F}(\mathbf{x}, 0) = \mathbf{a} e^{i \mathbf{x} \cdot
\mathbf{w}} + \mathbf{a} e^{-i \mathbf{x} \cdot \mathbf{w}}$ in Subsection 4.1. -/
theorem example1F₀_eq_two_modes (x : Vec3R) :
    example1F₀ x =
      modePlaneWave example1WaveVec x • example1ModeCoeff +
        modePlaneWave (-example1WaveVec) x • example1ModeCoeff := by
  have hdot := example1WaveVec_dotProduct x
  have hdot_neg : (-example1WaveVec) ⬝ᵥ x = -(2 * Real.pi * (x 0 + x 1 + x 2)) := by
    rw [neg_dotProduct, hdot]
  rw [← add_smul, modePlaneWave_apply, modePlaneWave_apply, hdot, hdot_neg, Complex.ofReal_neg,
    mul_neg, ← neg_mul, exp_I_add_exp_neg_I]
  ext i; fin_cases i <;>
    simp [example1F₀, maxwellComplexField, example1H₀, example1E₀, example1ModeCoeff] <;> ring

private lemma example1_curlEigVec (d : Fin 3) :
    curlEigVec example1WaveVec d = diagUnitEigVec d := by
  have hw := example1WaveVec_ne_zero
  have hr := example1_diffVecR
  have hw0 : 0 ≤ example1WaveVec 0 := by
    simp only [example1WaveVec, Matrix.cons_val_zero]; positivity
  fin_cases d
  · simp only [curlEigVec, hw, ↓reduceIte, curlEigVec1_def, example1_euclidNormR]
    ext i; fin_cases i <;>
      simp [example1WaveVec, diagUnitEigVec_zero, Complex.ofReal_inv, Complex.ofReal_mul] <;>
      field_simp [Real.pi_pos.ne']
  · simp [curlEigVec, hw, hr, hw0]
  · simp [curlEigVec, hw, hr, hw0]

/-- Eigenmode expansion coefficients
$\alpha_{\mathbf{w}} = \sqrt{3}(0, 0, \frac{-1 + i\sqrt{3}}{2})^T$ for $\mathbf{w} = 2\pi(1,1,1)^T$
in Subsection 4.1. -/
theorem example1_modeCoeff_pos :
    modeCoeff example1WaveVec example1ModeCoeff 0 = 0 ∧
      modeCoeff example1WaveVec example1ModeCoeff 1 = 0 ∧
      modeCoeff example1WaveVec example1ModeCoeff 2 =
        (Real.sqrt 3 : ℂ) * (-1 + Complex.I * Real.sqrt 3) / 2 := by
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hcube3 : (Real.sqrt 3 : ℂ) ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hsq3]
  have hne3 : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · rw [modeCoeff_eq_hermitianDot, example1_curlEigVec, hermitianDot_def, Fin.sum_univ_three]
    simp [diagUnitEigVec_zero, example1ModeCoeff]; ring
  · rw [modeCoeff_eq_hermitianDot, example1_curlEigVec, hermitianDot_def, Fin.sum_univ_three]
    simp [diagUnitEigVec_one, example1ModeCoeff, Complex.ofReal_inv]
    field_simp [hne3]; ring_nf; simp [hsq3, Complex.I_sq]
  · rw [modeCoeff_eq_hermitianDot, example1_curlEigVec, hermitianDot_def, Fin.sum_univ_three]
    simp [diagUnitEigVec_two, example1ModeCoeff, Complex.ofReal_inv]
    field_simp [hne3]; ring_nf; simp [hsq3, hcube3, Complex.I_sq]; ring

/-- Eigenmode expansion coefficients
$\alpha_{-\mathbf{w}} = \sqrt{3}(0, \frac{-1 + i\sqrt{3}}{2}, 0)^T$ for
$-\mathbf{w} = -2\pi(1, 1, 1)^T$ in Subsection 4.1. -/
theorem example1_modeCoeff_neg :
    modeCoeff (-example1WaveVec) example1ModeCoeff 0 = 0 ∧
      modeCoeff (-example1WaveVec) example1ModeCoeff 1 =
        (Real.sqrt 3 : ℂ) * (-1 + Complex.I * Real.sqrt 3) / 2 ∧
      modeCoeff (-example1WaveVec) example1ModeCoeff 2 = 0 := by
  obtain ⟨h0, h1, h2⟩ := example1_modeCoeff_pos
  refine ⟨?_, ?_, ?_⟩
  · rw [modeCoeff_eq_hermitianDot, curlEigVec_zero_neg_vec example1WaveVec_ne_zero,
      hermitianDot_def]
    simp_rw [Pi.neg_apply, star_neg, neg_mul]
    rw [Finset.sum_neg_distrib, ← hermitianDot_def, ← modeCoeff_eq_hermitianDot, h0, neg_zero]
  · rw [modeCoeff_eq_hermitianDot, curlEigVec_one_neg_vec example1WaveVec_ne_zero,
      ← modeCoeff_eq_hermitianDot, h2]
  · rw [modeCoeff_eq_hermitianDot, curlEigVec_two_neg_vec example1WaveVec_ne_zero,
      ← modeCoeff_eq_hermitianDot, h1]

private lemma example1_coeff_smul_curlEigVec :
    ((Real.sqrt 3 : ℂ) * (-1 + Complex.I * Real.sqrt 3) / 2) • curlEigVec example1WaveVec 2 =
      example1ModeCoeff := by
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hne3 : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [example1_curlEigVec]; ext i; fin_cases i <;>
    simp [diagUnitEigVec_two, example1ModeCoeff, Complex.ofReal_inv] <;>
    field_simp [hne3] <;> ring_nf <;> simp [hsq3, Complex.I_sq] <;> ring

/-- Closed-form evolution of the first plane-wave mode $\mathbf{F}_1(\mathbf{x}, t)$ in
Subsection 4.1. -/
theorem example1_modeSingleEvolution_pos (t : ℝ) (x : Vec3R) :
    modeSingleEvolution 1 1 example1WaveVec example1ModeCoeff t x =
      Complex.exp (Complex.I *
        ((2 * Real.pi * (x 0 + x 1 + x 2) - 2 * Real.sqrt 3 * Real.pi * t : ℝ) : ℂ)) •
        example1ModeCoeff := by
  obtain ⟨hc0, hc1, hc2⟩ := example1_modeCoeff_pos
  obtain ⟨_, _, hmu2⟩ := example1_curlEigVal
  rw [modeSingleEvolution_def, Fin.sum_univ_three, hc0, hc1, hc2, hmu2]
  simp only [zero_smul, smul_zero, zero_add, mul_one, Real.sqrt_one, Complex.ofReal_one, div_one]
  rw [smul_comm (((Real.sqrt 3 : ℂ) * (-1 + Complex.I * Real.sqrt 3) / 2)),
    example1_coeff_smul_curlEigVec, smul_smul, modePlaneWave_apply, example1WaveVec_dotProduct,
    ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Closed-form evolution of the second plane-wave mode $\mathbf{F}_2(\mathbf{x}, t)$ in
Subsection 4.1. -/
theorem example1_modeSingleEvolution_neg (t : ℝ) (x : Vec3R) :
    modeSingleEvolution 1 1 (-example1WaveVec) example1ModeCoeff t x =
      Complex.exp (-Complex.I *
        ((2 * Real.pi * (x 0 + x 1 + x 2) - 2 * Real.sqrt 3 * Real.pi * t : ℝ) : ℂ)) •
        example1ModeCoeff := by
  obtain ⟨hc0, hc1, hc2⟩ := example1_modeCoeff_neg
  obtain ⟨_, hmu1, _⟩ := example1_curlEigVal
  have hdot : (-example1WaveVec) ⬝ᵥ x = -(2 * Real.pi * (x 0 + x 1 + x 2)) := by
    rw [neg_dotProduct, example1WaveVec_dotProduct]
  rw [modeSingleEvolution_def, Fin.sum_univ_three, hc0, hc1, hc2]
  simp_rw [curlEigVal_neg_vec]
  rw [hmu1, curlEigVec_one_neg_vec example1WaveVec_ne_zero]
  simp only [zero_smul, smul_zero, zero_add, add_zero, mul_one, Real.sqrt_one,
    Complex.ofReal_one, div_one]
  rw [smul_comm (((Real.sqrt 3 : ℂ) * (-1 + Complex.I * Real.sqrt 3) / 2)),
    example1_coeff_smul_curlEigVec, smul_smul, modePlaneWave_apply, hdot, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Exact electric field $\mathbf{E}(\mathbf{x}, t)$ in Subsection 4.1 (`\eqref{eq:sample_1_E}`). -/
noncomputable def example1E (t : ℝ) (x : Vec3R) : Vec3R :=
  Real.cos (2 * Real.pi * (x 0 + x 1 + x 2) - 2 * Real.sqrt 3 * Real.pi * t) • ![1, -2, 1]
lemma example1E_def (t : ℝ) (x : Vec3R) : example1E t x =
    Real.cos (2 * Real.pi * (x 0 + x 1 + x 2) - 2 * Real.sqrt 3 * Real.pi * t) • ![1, -2, 1] :=
  rfl

/-- Exact magnetic field $\mathbf{H}(\mathbf{x}, t)$ in Subsection 4.1 (`\eqref{eq:sample_1_H}`). -/
noncomputable def example1H (t : ℝ) (x : Vec3R) : Vec3R :=
  Real.cos (2 * Real.pi * (x 0 + x 1 + x 2) - 2 * Real.sqrt 3 * Real.pi * t) •
    ![Real.sqrt 3, 0, -Real.sqrt 3]
lemma example1H_def (t : ℝ) (x : Vec3R) : example1H t x =
    Real.cos (2 * Real.pi * (x 0 + x 1 + x 2) - 2 * Real.sqrt 3 * Real.pi * t) •
      ![Real.sqrt 3, 0, -Real.sqrt 3] := rfl

/-- Summing $\mathbf{F}_1(\mathbf{x}, t)$ and $\mathbf{F}_2(\mathbf{x}, t)$ recovers
$\mathbf{E}(\mathbf{x}, t) + i\mathbf{H}(\mathbf{x}, t)$ of
`\eqref{eq:sample_1_E}`–`\eqref{eq:sample_1_H}`. -/
theorem example1_modeSingleEvolution_sum (t : ℝ) (x : Vec3R) :
    modeSingleEvolution 1 1 example1WaveVec example1ModeCoeff t x +
        modeSingleEvolution 1 1 (-example1WaveVec) example1ModeCoeff t x =
      maxwellComplexField 1 1 example1H example1E t x := by
  rw [example1_modeSingleEvolution_pos, example1_modeSingleEvolution_neg, ← add_smul,
    exp_I_add_exp_neg_I]
  ext i; fin_cases i <;>
    simp [maxwellComplexField, example1H, example1E, example1ModeCoeff] <;> ring

/-- The complex field of Subsection 4.1 solves $\partial_t \mathbf{F} = -i A \mathbf{F}$ with
initial value `example1F₀`. -/
theorem example1_complexSol_solves :
    IsComplexMaxwellSolution 1 1 (maxwellComplexField 1 1 example1H example1E) example1F₀ := by
  have hsum := isComplexMaxwellSolution_add
    (modeSingleEvolution_solves zero_lt_one zero_lt_one example1WaveVec example1ModeCoeff)
    (modeSingleEvolution_solves zero_lt_one zero_lt_one (-example1WaveVec) example1ModeCoeff)
  have hF : (fun t x ↦ modeSingleEvolution 1 1 example1WaveVec example1ModeCoeff t x +
      modeSingleEvolution 1 1 (-example1WaveVec) example1ModeCoeff t x) =
      maxwellComplexField 1 1 example1H example1E :=
    funext fun t ↦ funext fun x ↦ example1_modeSingleEvolution_sum t x
  have hF0 : (fun x ↦ modePlaneWave example1WaveVec x • example1ModeCoeff +
      modePlaneWave (-example1WaveVec) x • example1ModeCoeff) = example1F₀ :=
    funext fun x ↦ (example1F₀_eq_two_modes x).symm
  rwa [hF, hF0] at hsum

/-- Main theorem of Subsection 4.1: `(example1H, example1E)` solves the time-domain Maxwell curl
equations for $\mu = 1, \varepsilon = 1$ with initial data `(example1H₀, example1E₀)`. -/
theorem example1_isRealMaxwellSolution :
    IsRealMaxwellSolution 1 1 example1H example1E example1H₀ example1E₀ :=
  (isRealMaxwellSolution_iff_isComplexMaxwellSolution zero_lt_one zero_lt_one).mpr
    example1_complexSol_solves

end Example1

/-! ### Subsection 4.2: Non-Diagonal Eigenvector Basis Example ($r_w \neq 0$) -/

section Example2

/-- Wave vector $\mathbf{w} = (\pi, 2\pi, -3\pi)^T$ in Subsection 4.2. -/
noncomputable def example2WaveVec : Vec3R := ![Real.pi, 2 * Real.pi, -3 * Real.pi]
lemma example2WaveVec_def : example2WaveVec = ![Real.pi, 2 * Real.pi, -3 * Real.pi] := rfl

/-- Fourier amplitude $\mathbf{a} = (1, 1, 1)^T$ in Subsection 4.2. -/
def example2ModeCoeff : Vec3C := ![1, 1, 1]
lemma example2ModeCoeff_def : example2ModeCoeff = ![1, 1, 1] := rfl

/-- Initial real electric field $\mathbf{E}_0(\mathbf{x}) = \cos(\mathbf{w} \cdot \mathbf{x})
(1, 1, 1)^T$ in Subsection 4.2. -/
noncomputable def example2E₀ (x : Vec3R) : Vec3R :=
  Real.cos (example2WaveVec ⬝ᵥ x) • ![1, 1, 1]
lemma example2E₀_def (x : Vec3R) : example2E₀ x = Real.cos (example2WaveVec ⬝ᵥ x) • ![1, 1, 1] :=
  rfl

/-- Initial real magnetic field $\mathbf{H}_0(\mathbf{x}) = \sin(\mathbf{w} \cdot \mathbf{x})
(1, 1, 1)^T$ in Subsection 4.2. -/
noncomputable def example2H₀ (x : Vec3R) : Vec3R :=
  Real.sin (example2WaveVec ⬝ᵥ x) • ![1, 1, 1]
lemma example2H₀_def (x : Vec3R) : example2H₀ x = Real.sin (example2WaveVec ⬝ᵥ x) • ![1, 1, 1] :=
  rfl

/-- Initial complex field $\mathbf{F}_0(\mathbf{x}) = (1, 1, 1)^T e^{i \mathbf{w} \cdot
\mathbf{x}}$ in Subsection 4.2. -/
noncomputable def example2F₀ (x : Vec3R) : Vec3C :=
  modePlaneWave example2WaveVec x • example2ModeCoeff
lemma example2F₀_def (x : Vec3R) :
    example2F₀ x = modePlaneWave example2WaveVec x • example2ModeCoeff := rfl

/-- Identification $\mathbf{E}_0 + i\mathbf{H}_0 = \mathbf{F}_0$ in Subsection 4.2. -/
theorem example2F₀_eq_maxwellComplexField (x : Vec3R) :
    maxwellComplexField 1 1 (fun _ ↦ example2H₀) (fun _ ↦ example2E₀) 0 x = example2F₀ x := by
  rw [example2F₀, modePlaneWave_apply, exp_I_mul_ofReal]
  ext i; fin_cases i <;>
    simp [maxwellComplexField, example2H₀, example2E₀, example2ModeCoeff]

/-- Euclidean norm $|\mathbf{w}| = \pi\sqrt{14}$ in Subsection 4.2. -/
theorem example2_euclidNormR : euclidNormR example2WaveVec = Real.pi * Real.sqrt 14 := by
  rw [euclidNormR_def, normSqR_eq_sum_sq]
  have hsum : example2WaveVec 0 ^ 2 + example2WaveVec 1 ^ 2 + example2WaveVec 2 ^ 2 =
      14 * Real.pi ^ 2 := by simp [example2WaveVec]; ring
  rw [hsum, Real.sqrt_mul (by norm_num), Real.sqrt_sq Real.pi_pos.le, mul_comm]

/-- Spectral parameters and invariants in Subsection 4.2: $\mu_{1,\mathbf{w}} = 0$,
$\mu_{2,\mathbf{w}} = -\pi\sqrt{14}$, $\mu_{3,\mathbf{w}} = \pi\sqrt{14}$,
$\nu_{\mathbf{w}} = \sqrt{6}$, $\gamma_{\mathbf{w}} = \pi\sqrt{42}$,
$\mathbf{r}_{\mathbf{w}} = \pi(5, -4, -1)^T$, $s_{\mathbf{w}} = 0$, $s_{\mathbf{a}} = 3$,
$\mathbf{w} \cdot \mathbf{a} = 0$, and $\mathbf{r}_{\mathbf{w}} \cdot \mathbf{a} = 0$. -/
theorem example2_invariants :
    curlEigVal example2WaveVec 0 = 0 ∧
      curlEigVal example2WaveVec 1 = -(Real.pi * Real.sqrt 14) ∧
      curlEigVal example2WaveVec 2 = Real.pi * Real.sqrt 14 ∧
      eigScaleNu example2WaveVec = Real.sqrt 6 ∧
      diffNormR example2WaveVec = Real.pi * Real.sqrt 42 ∧
      diffVecR example2WaveVec = ![5 * Real.pi, -4 * Real.pi, -Real.pi] ∧
      coordSumR example2WaveVec = 0 ∧ coordSumC example2ModeCoeff = 3 ∧
      realToComplexVec example2WaveVec ⬝ᵥ example2ModeCoeff = 0 ∧
      realToComplexVec (diffVecR example2WaveVec) ⬝ᵥ example2ModeCoeff = 0 := by
  have hrw : diffVecR example2WaveVec = ![5 * Real.pi, -4 * Real.pi, -Real.pi] := by
    ext i; fin_cases i <;> simp [diffVecR, example2WaveVec] <;> ring
  have hgw : diffNormR example2WaveVec = Real.pi * Real.sqrt 42 := by
    rw [diffNormR_def, hrw, euclidNormR_def, normSqR_eq_sum_sq]
    have hsum : (5 * Real.pi) ^ 2 + (-4 * Real.pi) ^ 2 + (-Real.pi) ^ 2 = 42 * Real.pi ^ 2 := by
      ring
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [hsum, Real.sqrt_mul (by norm_num), Real.sqrt_sq Real.pi_pos.le, mul_comm]
  have hnu : eigScaleNu example2WaveVec = Real.sqrt 6 := by
    rw [eigScaleNu_def, hgw, example2_euclidNormR]
    have h42 : Real.sqrt 42 = Real.sqrt 3 * Real.sqrt 14 := by
      rw [show (42 : ℝ) = 3 * 14 by norm_num, Real.sqrt_mul (by norm_num)]
    have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
    rw [h42, h6]
    have h14 : Real.sqrt 14 ≠ 0 := by positivity
    field_simp [Real.pi_pos.ne', h14]
  have hsw : coordSumR example2WaveVec = 0 := by simp [coordSumR, example2WaveVec]; ring
  have hsa : coordSumC example2ModeCoeff = 3 := by simp [coordSumC, example2ModeCoeff]; norm_num
  have hwa : realToComplexVec example2WaveVec ⬝ᵥ example2ModeCoeff = 0 := by
    simp [dotProduct, Fin.sum_univ_three, example2WaveVec, example2ModeCoeff]; ring
  have hra : realToComplexVec (diffVecR example2WaveVec) ⬝ᵥ example2ModeCoeff = 0 := by
    rw [hrw]; simp [dotProduct, Fin.sum_univ_three, example2ModeCoeff]; ring
  exact ⟨curlEigVal_zero _, by rw [curlEigVal_one, example2_euclidNormR],
    by rw [curlEigVal_two, example2_euclidNormR], hnu, hgw, hrw, hsw, hsa, hwa, hra⟩

/-- In Subsection 4.2, $\mathbf{r}_{\mathbf{w}} \neq 0$. -/
theorem example2_diffVecR_ne_zero : diffVecR example2WaveVec ≠ 0 := by
  intro h0
  obtain ⟨_, _, _, _, _, hrw, _, _, _, _⟩ := example2_invariants
  rw [hrw] at h0
  have h := congr_fun h0 0
  simp only [Matrix.cons_val_zero, Pi.zero_apply] at h
  linarith [Real.pi_pos]

/-- Explicit normalized curl eigenvectors $v_{1,\mathbf{w}}, v_{2,\mathbf{w}}, v_{3,\mathbf{w}}$
in Subsection 4.2. -/
theorem example2_curlEigVec :
    curlEigVec example2WaveVec 0 =
        ![1 / (Real.sqrt 14 : ℂ), 2 / (Real.sqrt 14 : ℂ), -3 / (Real.sqrt 14 : ℂ)] ∧
      curlEigVec example2WaveVec 1 = ((Real.sqrt 6 : ℂ)⁻¹) •
        ![-1 + 5 * Complex.I / Real.sqrt 14, -1 - 4 * Complex.I / Real.sqrt 14,
          -1 - Complex.I / Real.sqrt 14] ∧
      curlEigVec example2WaveVec 2 = ((Real.sqrt 6 : ℂ)⁻¹) •
        ![-1 - 5 * Complex.I / Real.sqrt 14, -1 + 4 * Complex.I / Real.sqrt 14,
          -1 + Complex.I / Real.sqrt 14] := by
  have hw := ne_zero_of_diffVecR_ne_zero example2_diffVecR_ne_zero
  have hr := example2_diffVecR_ne_zero
  obtain ⟨_, hmu1, _, hnu, _, hrw, hsw, _, _, _⟩ := example2_invariants
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have h14 : (Real.sqrt 14 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hsq14 : (14 : ℂ) = (Real.sqrt 14 : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hnormSq : (normSqR example2WaveVec : ℂ) = 14 * (Real.pi : ℂ) ^ 2 := by
    rw [← euclidNormR_sq, example2_euclidNormR, Complex.ofReal_pow, Complex.ofReal_mul, mul_pow,
      ← hsq14]; ring
  have h1 : curlEigVec example2WaveVec 1 = ((Real.sqrt 6 : ℂ)⁻¹) •
      ![-1 + 5 * Complex.I / Real.sqrt 14, -1 - 4 * Complex.I / Real.sqrt 14,
        -1 - Complex.I / Real.sqrt 14] := by
    have hvec : realToComplexVec ![5 * Real.pi, -4 * Real.pi, -Real.pi] =
        ![5 * (Real.pi : ℂ), -4 * (Real.pi : ℂ), -(Real.pi : ℂ)] := by
      ext i; fin_cases i <;> simp
    rw [curlEigVec, ite_eq_right_iff.mpr (fun h ↦ absurd h hw),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hr), curlEigVecNonDiag_def]
    simp only [hnu, hsw, hmu1, hrw, hvec, Complex.ofReal_inv, Complex.ofReal_div,
      Complex.ofReal_zero, zero_div, zero_smul, zero_sub]
    rw [hnormSq]
    ext i; fin_cases i <;>
      simp [Complex.ofReal_neg, Complex.ofReal_mul] <;>
      field_simp [hpi, h14] <;> rw [hsq14] <;> ring
  refine ⟨?_, h1, ?_⟩
  · simp only [curlEigVec, hw, ↓reduceIte, curlEigVec1_def, example2_euclidNormR]
    ext i; fin_cases i <;>
      simp [example2WaveVec, Complex.ofReal_inv, Complex.ofReal_mul] <;>
      field_simp [Real.pi_pos.ne']
  · ext i; rw [curlEigVec_two_eq_conj hw i, h1]; fin_cases i <;> simp <;> ring

private lemma three_div_sqrt_six : (3 : ℝ) / Real.sqrt 6 = Real.sqrt (3 / 2) := by
  have h1 : 0 ≤ (3 : ℝ) / Real.sqrt 6 := by positivity
  rw [← Real.sqrt_sq h1, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- Unitary eigenmode expansion coefficients $\alpha_1 = 0$, $\alpha_2 = -\sqrt{3/2}$,
$\alpha_3 = -\sqrt{3/2}$ in Subsection 4.2. -/
theorem example2_modeCoeff :
    modeCoeff example2WaveVec example2ModeCoeff 0 = 0 ∧
      modeCoeff example2WaveVec example2ModeCoeff 1 = -(Real.sqrt (3 / 2) : ℂ) ∧
      modeCoeff example2WaveVec example2ModeCoeff 2 = -(Real.sqrt (3 / 2) : ℂ) := by
  obtain ⟨hv0, hv1, hv2⟩ := example2_curlEigVec
  have h36 : -(3 : ℂ) * (Real.sqrt 6 : ℂ)⁻¹ = -((Real.sqrt 3 : ℂ) / (Real.sqrt 2 : ℂ)) := by
    exact_mod_cast (by
      rw [neg_mul, neg_inj, ← div_eq_mul_inv, three_div_sqrt_six, Real.sqrt_div (by norm_num)] :
      -(3 : ℝ) * (Real.sqrt 6)⁻¹ = -(Real.sqrt 3 / Real.sqrt 2))
  refine ⟨?_, ?_, ?_⟩
  · rw [modeCoeff_eq_hermitianDot, hv0, hermitianDot_def, Fin.sum_univ_three]
    simp [example2ModeCoeff]; ring
  · rw [modeCoeff_eq_hermitianDot, hv1, hermitianDot_def, Fin.sum_univ_three]
    simp [example2ModeCoeff]; linear_combination h36
  · rw [modeCoeff_eq_hermitianDot, hv2, hermitianDot_def, Fin.sum_univ_three]
    simp [example2ModeCoeff]; linear_combination h36

/-- Closed-form single-mode complex solution $\mathbf{F}(\mathbf{x}, t)$ in Subsection 4.2. -/
noncomputable def example2ComplexSol (t : ℝ) (x : Vec3R) : Vec3C :=
  modeSingleEvolution 1 1 example2WaveVec example2ModeCoeff t x
lemma example2ComplexSol_def (t : ℝ) (x : Vec3R) :
    example2ComplexSol t x = modeSingleEvolution 1 1 example2WaveVec example2ModeCoeff t x := rfl

/-- Eigenmode series form of `example2ComplexSol` in Subsection 4.2. -/
theorem example2ComplexSol_eq_formula (t : ℝ) (x : Vec3R) :
    example2ComplexSol t x =
      (-(Real.sqrt (3 / 2) : ℂ) * Complex.exp (Complex.I *
          ((example2WaveVec ⬝ᵥ x - curlEigVal example2WaveVec 1 * t : ℝ) : ℂ))) •
          curlEigVec example2WaveVec 1 +
        (-(Real.sqrt (3 / 2) : ℂ) * Complex.exp (Complex.I *
          ((example2WaveVec ⬝ᵥ x - curlEigVal example2WaveVec 2 * t : ℝ) : ℂ))) •
          curlEigVec example2WaveVec 2 := by
  obtain ⟨ha0, ha1, ha2⟩ := example2_modeCoeff
  rw [example2ComplexSol_def, modeSingleEvolution_def, Fin.sum_univ_three, ha0, ha1, ha2]
  simp only [zero_smul, smul_zero, zero_add, mul_one, Real.sqrt_one, Complex.ofReal_one, div_one]
  congr 1 <;>
    · rw [smul_smul, smul_smul, mul_comm _ (-(Real.sqrt (3 / 2) : ℂ)), mul_assoc,
        modePlaneWave_apply, ← Complex.exp_add]
      congr 3; push_cast; ring

/-- Trigonometric closed form of `example2ComplexSol` in Subsection 4.2. -/
theorem example2ComplexSol_eq_trig (t : ℝ) (x : Vec3R) :
    example2ComplexSol t x =
      modePlaneWave example2WaveVec x •
        ((Real.cos (Real.sqrt 14 * Real.pi * t) : ℂ) • (![1, 1, 1] : Vec3C) +
          (((Real.sqrt 14)⁻¹ * Real.sin (Real.sqrt 14 * Real.pi * t) : ℝ) : ℂ) •
            (![5, -4, -1] : Vec3C)) := by
  obtain ⟨_, hmu1, hmu2, _, _, _, _, _, _, _⟩ := example2_invariants
  obtain ⟨_, hv1, hv2⟩ := example2_curlEigVec
  have hhalf : (Real.sqrt (3 / 2) : ℂ) * ((Real.sqrt 6 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    rw [← three_div_sqrt_six]; push_cast
    have h6 : (Real.sqrt 6 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hsq6 : (Real.sqrt 6 : ℂ) ^ 2 = 6 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    field_simp [h6]; rw [hsq6]; norm_num
  have hmul (c : ℂ) : -(Real.sqrt (3 / 2) : ℂ) * c * ((Real.sqrt 6 : ℂ)⁻¹) = -(1 / 2 : ℂ) * c := by
    calc -(Real.sqrt (3 / 2) : ℂ) * c * ((Real.sqrt 6 : ℂ)⁻¹)
        = -(((Real.sqrt (3 / 2) : ℂ) * ((Real.sqrt 6 : ℂ)⁻¹)) * c) := by ring
      _ = -(1 / 2 : ℂ) * c := by rw [hhalf]; ring
  have hexp1 : Complex.exp (Complex.I *
      ((example2WaveVec ⬝ᵥ x - curlEigVal example2WaveVec 1 * t : ℝ) : ℂ)) =
      modePlaneWave example2WaveVec x *
        Complex.exp (Complex.I * ((Real.sqrt 14 * Real.pi * t : ℝ) : ℂ)) := by
    rw [hmu1, modePlaneWave_apply, ← Complex.exp_add]; congr 1; push_cast; ring
  have hexp2 : Complex.exp (Complex.I *
      ((example2WaveVec ⬝ᵥ x - curlEigVal example2WaveVec 2 * t : ℝ) : ℂ)) =
      modePlaneWave example2WaveVec x *
        Complex.exp (-Complex.I * ((Real.sqrt 14 * Real.pi * t : ℝ) : ℂ)) := by
    rw [hmu2, modePlaneWave_apply, ← Complex.exp_add]; congr 1; push_cast; ring
  have h14 : (Real.sqrt 14 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [example2ComplexSol_eq_formula, hexp1, hexp2, hv1, hv2, exp_I_mul_ofReal,
    exp_neg_I_mul_ofReal, smul_smul, smul_smul, hmul, hmul]
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.add_apply, Pi.smul_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv] <;>
    field_simp [h14] <;> ring_nf <;> rw [Complex.I_sq] <;> ring

/-- Exact real electric field $\mathbf{E}(\mathbf{x}, t) = \mathrm{Re}\,\mathbf{F}(\mathbf{x}, t)$
in Subsection 4.2. -/
noncomputable def example2E (t : ℝ) (x : Vec3R) : Vec3R :=
  (Real.cos (example2WaveVec ⬝ᵥ x) * Real.cos (Real.sqrt 14 * Real.pi * t)) • ![1, 1, 1] +
    ((Real.sqrt 14)⁻¹ * Real.cos (example2WaveVec ⬝ᵥ x) *
      Real.sin (Real.sqrt 14 * Real.pi * t)) • ![5, -4, -1]
lemma example2E_def (t : ℝ) (x : Vec3R) : example2E t x =
    (Real.cos (example2WaveVec ⬝ᵥ x) * Real.cos (Real.sqrt 14 * Real.pi * t)) • ![1, 1, 1] +
      ((Real.sqrt 14)⁻¹ * Real.cos (example2WaveVec ⬝ᵥ x) *
        Real.sin (Real.sqrt 14 * Real.pi * t)) • ![5, -4, -1] := rfl

/-- Exact real magnetic field $\mathbf{H}(\mathbf{x}, t) = \mathrm{Im}\,\mathbf{F}(\mathbf{x}, t)$
in Subsection 4.2. -/
noncomputable def example2H (t : ℝ) (x : Vec3R) : Vec3R :=
  (Real.sin (example2WaveVec ⬝ᵥ x) * Real.cos (Real.sqrt 14 * Real.pi * t)) • ![1, 1, 1] +
    ((Real.sqrt 14)⁻¹ * Real.sin (example2WaveVec ⬝ᵥ x) *
      Real.sin (Real.sqrt 14 * Real.pi * t)) • ![5, -4, -1]
lemma example2H_def (t : ℝ) (x : Vec3R) : example2H t x =
    (Real.sin (example2WaveVec ⬝ᵥ x) * Real.cos (Real.sqrt 14 * Real.pi * t)) • ![1, 1, 1] +
      ((Real.sqrt 14)⁻¹ * Real.sin (example2WaveVec ⬝ᵥ x) *
        Real.sin (Real.sqrt 14 * Real.pi * t)) • ![5, -4, -1] := rfl

/-- Extraction of the real electric and magnetic components of `example2ComplexSol`. -/
theorem example2ComplexSol_re_im (t : ℝ) (x : Vec3R) :
    complexFieldRe (example2ComplexSol t x) = example2E t x ∧
      complexFieldIm (example2ComplexSol t x) = example2H t x := by
  have hre_im : (1 : ℂ).re = 1 ∧ (1 : ℂ).im = 0 ∧ (4 : ℂ).re = 4 ∧ (4 : ℂ).im = 0 ∧
      (5 : ℂ).re = 5 ∧ (5 : ℂ).im = 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [example2ComplexSol_eq_trig, modePlaneWave_apply, exp_I_mul_ofReal]
  constructor <;> ext i <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, complexFieldRe_apply,
      complexFieldIm_apply, example2E, example2H, Pi.add_apply, Pi.smul_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, smul_eq_mul, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.neg_re, Complex.neg_im, hre_im] <;> ring

/-- `example2ComplexSol` solves $\partial_t \mathbf{F} = -i A \mathbf{F}$ with `example2F₀`. -/
theorem example2ComplexSol_solves :
    IsComplexMaxwellSolution 1 1 example2ComplexSol example2F₀ :=
  modeSingleEvolution_solves zero_lt_one zero_lt_one example2WaveVec example2ModeCoeff

/-- Explicit spatial curl identities for `example2WaveVec` used in Subsection 4.2. -/
theorem example2_realCurl3D_identities (x : Vec3R) :
    realCurl3D (fun y ↦ Real.cos (example2WaveVec ⬝ᵥ y) • ![5, -4, -1]) x =
        (14 * Real.pi * Real.sin (example2WaveVec ⬝ᵥ x)) • ![1, 1, 1] ∧
      realCurl3D (fun y ↦ Real.sin (example2WaveVec ⬝ᵥ y) • ![5, -4, -1]) x =
        (-14 * Real.pi * Real.cos (example2WaveVec ⬝ᵥ x)) • ![1, 1, 1] ∧
      realCurl3D (fun y ↦ Real.cos (example2WaveVec ⬝ᵥ y) • ![1, 1, 1]) x =
        (-Real.pi * Real.sin (example2WaveVec ⬝ᵥ x)) • ![5, -4, -1] ∧
      realCurl3D (fun y ↦ Real.sin (example2WaveVec ⬝ᵥ y) • ![1, 1, 1]) x =
        (Real.pi * Real.cos (example2WaveVec ⬝ᵥ x)) • ![5, -4, -1] := by
  have h1 := realCurl3D_cos_and_sin_smul example2WaveVec ![5, -4, -1] x
  have h2 := realCurl3D_cos_and_sin_smul example2WaveVec ![1, 1, 1] x
  have hc1 : example2WaveVec ⨯₃ (![5, -4, -1] : Vec3R) = (-14 * Real.pi) • ![1, 1, 1] := by
    ext i; fin_cases i <;> simp [cross_apply, example2WaveVec] <;> ring
  have hc2 : example2WaveVec ⨯₃ (![1, 1, 1] : Vec3R) = Real.pi • ![5, -4, -1] := by
    ext i; fin_cases i <;> simp [cross_apply, example2WaveVec] <;> ring
  exact ⟨by rw [h1.1, hc1, smul_smul]; congr 1; ring,
    by rw [h1.2, hc1, smul_smul]; congr 1; ring,
    by rw [h2.1, hc2, smul_smul]; congr 1; ring,
    by rw [h2.2, hc2, smul_smul]; congr 1; ring⟩

/-- Main theorem of Subsection 4.2: `(example2H, example2E)` solves the time-domain Maxwell curl
equations for $\mu = 1, \varepsilon = 1$ with initial data `(example2H₀, example2E₀)`. -/
theorem example2_isRealMaxwellSolution :
    IsRealMaxwellSolution 1 1 example2H example2E example2H₀ example2E₀ := by
  have hF : maxwellComplexField 1 1 example2H example2E = example2ComplexSol := by
    funext t x
    obtain ⟨hre, him⟩ := example2ComplexSol_re_im t x
    rw [← realToComplexVec_re_add_I_smul_im (example2ComplexSol t x), hre, him]
    simp [maxwellComplexField]
  have hF0 : maxwellComplexField 1 1 (fun _ ↦ example2H₀) (fun _ ↦ example2E₀) 0 =
      example2F₀ := funext fun x ↦ example2F₀_eq_maxwellComplexField x
  rw [isRealMaxwellSolution_iff_isComplexMaxwellSolution zero_lt_one zero_lt_one, hF, hF0]
  exact example2ComplexSol_solves

end Example2

end Papers.arxiv_2602_19191
