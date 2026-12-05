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

public import PaperLib.Analysis.Electromagnetism.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Complex Formulation of Time-Domain Maxwell Equations

This module formalizes the complex field representation of the three-dimensional time-domain
Maxwell curl equations in an isotropic, homogeneous, lossless medium with constant permeability
$\mu > 0$ and permittivity $\varepsilon > 0$.

## Main declarations

* `complexFieldRe`, `complexFieldIm`, `realCurl3D`, `timeDerivR`, `timeDerivC`: projections,
  three-dimensional real curl, and time derivatives.
* `maxwellComplexField`, `maxwellOpA`, `maxwellBlockOpC`: Riemann--Silberstein field
  $\mathbf{F} = \sqrt{\varepsilon}\,\mathbf{E} + i\sqrt{\mu}\,\mathbf{H}$, scaled curl $A$,
  and block operator $\mathcal{C}$.
* `IsRealMaxwellSolution`, `IsComplexMaxwellSolution`, `IsRealMaxwellSolutionWithCurrent`:
  classical differentiable PDE solution predicates without and with imposed current $\mathbf{J}$.
* `isRealMaxwellSolution_iff_isComplexMaxwellSolution`,
  `isRealMaxwellSolution_of_isComplexMaxwellSolution`,
  `isRealMaxwellSolutionWithCurrent_zero_iff`: equivalence with
  $\partial_t\mathbf{F} = -iA\mathbf{F}$ and zero-current specialization.
* `exists_isRealMaxwellSolution_nontrivial`, `exists_not_isRealMaxwellSolution`,
  `exists_isComplexMaxwellSolution_nontrivial`, `exists_not_isComplexMaxwellSolution`,
  `exists_isRealMaxwellSolutionWithCurrent_nontrivial`,
  `exists_not_isRealMaxwellSolutionWithCurrent`: non-vacuity and non-tautology witnesses.

## Source correspondence

Corresponds to `MAXWELL_CloseFormSolution_vacuum.tex`
(`arXiv:2602.19191v2`), Section 1 (`\eqref{maxsys}`, `\eqref{maxsys a}`, `\eqref{IV}`,
`\eqref{assumption:jg}`), Section 2 (`\eqref{eq:acp}`, `\eqref{maxwell_complex}`, reduction to
$-i A \mathbf{F}$), and Section 3 (`\eqref{maxsys a-2}`, `\eqref{IV-2}`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_19191

open Electromagnetism

/-! ### Real and Imaginary Projections on $\mathbb{C}^3$ -/

section Projections

/-- Componentwise real part $\mathrm{Re}\,u \in \mathbb{R}^3$ of $u \in \mathbb{C}^3$. -/
def complexFieldRe (u : Vec3C) : Vec3R := fun i ↦ (u i).re
lemma complexFieldRe_def (u : Vec3C) : complexFieldRe u = fun i ↦ (u i).re := rfl
@[simp, grind =] lemma complexFieldRe_apply (u : Vec3C) (i : Fin 3) :
    complexFieldRe u i = (u i).re := rfl

/-- Componentwise imaginary part $\mathrm{Im}\,u \in \mathbb{R}^3$ of $u \in \mathbb{C}^3$. -/
def complexFieldIm (u : Vec3C) : Vec3R := fun i ↦ (u i).im
lemma complexFieldIm_def (u : Vec3C) : complexFieldIm u = fun i ↦ (u i).im := rfl
@[simp, grind =] lemma complexFieldIm_apply (u : Vec3C) (i : Fin 3) :
    complexFieldIm u i = (u i).im := rfl

@[simp] lemma complexFieldRe_zero : complexFieldRe 0 = 0 := by ext i; simp
@[simp] lemma complexFieldIm_zero : complexFieldIm 0 = 0 := by ext i; simp
@[simp] lemma complexFieldRe_add (u v : Vec3C) :
    complexFieldRe (u + v) = complexFieldRe u + complexFieldRe v := by ext i; simp
@[simp] lemma complexFieldIm_add (u v : Vec3C) :
    complexFieldIm (u + v) = complexFieldIm u + complexFieldIm v := by ext i; simp
@[simp] lemma complexFieldRe_sub (u v : Vec3C) :
    complexFieldRe (u - v) = complexFieldRe u - complexFieldRe v := by ext i; simp
@[simp] lemma complexFieldIm_sub (u v : Vec3C) :
    complexFieldIm (u - v) = complexFieldIm u - complexFieldIm v := by ext i; simp
@[simp] lemma complexFieldRe_neg (u : Vec3C) :
    complexFieldRe (-u) = -complexFieldRe u := by ext i; simp
@[simp] lemma complexFieldIm_neg (u : Vec3C) :
    complexFieldIm (-u) = -complexFieldIm u := by ext i; simp
@[simp] lemma complexFieldRe_realSmul (c : ℝ) (u : Vec3C) :
    complexFieldRe (c • u) = c • complexFieldRe u := by ext i; simp
@[simp] lemma complexFieldIm_realSmul (c : ℝ) (u : Vec3C) :
    complexFieldIm (c • u) = c • complexFieldIm u := by ext i; simp
@[simp] lemma complexFieldRe_realToComplexVec (v : Vec3R) :
    complexFieldRe (realToComplexVec v) = v := by ext i; simp
@[simp] lemma complexFieldIm_realToComplexVec (v : Vec3R) :
    complexFieldIm (realToComplexVec v) = 0 := by ext i; simp
@[simp] lemma complexFieldRe_I_mul_realToComplexVec (v : Vec3R) :
    complexFieldRe (Complex.I • realToComplexVec v) = 0 := by ext i; simp
@[simp] lemma complexFieldIm_I_mul_realToComplexVec (v : Vec3R) :
    complexFieldIm (Complex.I • realToComplexVec v) = v := by ext i; simp

/-- Decomposition $u = \mathrm{Re}\,u + i\,\mathrm{Im}\,u$ in $\mathbb{C}^3$. -/
theorem realToComplexVec_re_add_I_smul_im (u : Vec3C) :
    realToComplexVec (complexFieldRe u) + Complex.I • realToComplexVec (complexFieldIm u) = u := by
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, realToComplexVec_apply, complexFieldRe_apply,
    complexFieldIm_apply, smul_eq_mul]
  rw [mul_comm Complex.I]
  exact Complex.re_add_im (u i)

/-- Equality in $\mathbb{C}^3$ holds iff both real and imaginary parts agree. -/
theorem vec3C_eq_iff_re_and_im (u v : Vec3C) :
    u = v ↔ complexFieldRe u = complexFieldRe v ∧ complexFieldIm u = complexFieldIm v := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨hre, him⟩
    rw [← realToComplexVec_re_add_I_smul_im u, ← realToComplexVec_re_add_I_smul_im v, hre, him]

end Projections

/-! ### Three-Dimensional Real Curl and Time Derivatives -/

section Derivatives

/-- Classical three-dimensional curl $\mathbf{curl}\,u \in \mathbb{R}^3$ of a real vector field. -/
noncomputable def realCurl3D (u : Vec3R → Vec3R) (x : Vec3R) : Vec3R :=
  complexFieldRe (curl3DC (fun y ↦ realToComplexVec (u y)) x)
lemma realCurl3D_def (u : Vec3R → Vec3R) (x : Vec3R) :
    realCurl3D u x = complexFieldRe (curl3DC (fun y ↦ realToComplexVec (u y)) x) := rfl

private lemma differentiableAt_realToComplexVec {u : Vec3R → Vec3R} {x : Vec3R}
    (hu : DifferentiableAt ℝ u x) :
    DifferentiableAt ℝ (fun y ↦ realToComplexVec (u y)) x :=
  differentiableAt_pi.mpr fun i ↦
    Complex.ofRealCLM.differentiableAt.comp x (differentiableAt_pi.mp hu i)

private lemma partialDerivC_ofReal {f : Vec3R → ℝ} {x : Vec3R}
    (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    partialDerivC i (fun y ↦ (f y : ℂ)) x = ((fderiv ℝ f x (stdBasisR i) : ℝ) : ℂ) := by
  have hcomp : HasFDerivAt (fun y ↦ (f y : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ f x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt
  rw [partialDerivC_def, hcomp.fderiv]; rfl

/-- For a differentiable real vector field $u$, `curl3DC (realToComplexVec ∘ u)` has zero
imaginary part and equals `realToComplexVec (realCurl3D u x)`. -/
theorem curl3DC_realToComplexVec {u : Vec3R → Vec3R} {x : Vec3R}
    (hu : DifferentiableAt ℝ u x) :
    curl3DC (fun y ↦ realToComplexVec (u y)) x = realToComplexVec (realCurl3D u x) := by
  have hi : ∀ j : Fin 3, DifferentiableAt ℝ (fun y ↦ u y j) x := differentiableAt_pi.mp hu
  have him : complexFieldIm (curl3DC (fun y ↦ realToComplexVec (u y)) x) = 0 := by
    ext k
    fin_cases k <;>
      simp [curl3DC_apply_zero, curl3DC_apply_one, curl3DC_apply_two,
        partialDerivC_ofReal (hi _)]
  rw [← realToComplexVec_re_add_I_smul_im (curl3DC (fun y ↦ realToComplexVec (u y)) x), him]
  simp [realCurl3D_def]

/-- Time derivative $\partial_t u(t, x)$ of a time-dependent real vector field. -/
noncomputable def timeDerivR (u : ℝ → Vec3R → Vec3R) (t : ℝ) (x : Vec3R) : Vec3R :=
  deriv (fun s ↦ u s x) t
lemma timeDerivR_def (u : ℝ → Vec3R → Vec3R) (t : ℝ) (x : Vec3R) :
    timeDerivR u t x = deriv (fun s ↦ u s x) t := rfl

/-- Time derivative $\partial_t F(t, x)$ of a time-dependent complex vector field. -/
noncomputable def timeDerivC (F : ℝ → Vec3R → Vec3C) (t : ℝ) (x : Vec3R) : Vec3C :=
  deriv (fun s ↦ F s x) t
lemma timeDerivC_def (F : ℝ → Vec3R → Vec3C) (t : ℝ) (x : Vec3R) :
    timeDerivC F t x = deriv (fun s ↦ F s x) t := rfl

/-- Embedding $\mathbb{R}^3 \hookrightarrow \mathbb{C}^3$ commutes with `timeDerivR`. -/
theorem timeDerivC_realToComplexVec {u : ℝ → Vec3R → Vec3R} {t : ℝ} {x : Vec3R}
    (hu : DifferentiableAt ℝ (fun s ↦ u s x) t) :
    timeDerivC (fun s y ↦ realToComplexVec (u s y)) t x =
      realToComplexVec (timeDerivR u t x) := by
  let L : Vec3R →L[ℝ] Vec3C :=
    ContinuousLinearMap.pi fun i ↦
      Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i)
  have hfun : (fun s ↦ realToComplexVec (u s x)) = fun s ↦ L (u s x) := rfl
  have hd : HasDerivAt (fun s ↦ L (u s x)) (L (deriv (fun s ↦ u s x) t)) t :=
    L.hasFDerivAt.comp_hasDerivAt t hu.hasDerivAt
  rw [timeDerivC_def, hfun, hd.deriv]; rfl

/-- Real and imaginary parts of `timeDerivC F` for a differentiable complex vector field. -/
theorem timeDerivC_eq_re_add_I_smul_im {F : ℝ → Vec3R → Vec3C} {t : ℝ} {x : Vec3R}
    (hF : DifferentiableAt ℝ (fun s ↦ F s x) t) :
    timeDerivC F t x =
      realToComplexVec (timeDerivR (fun s y ↦ complexFieldRe (F s y)) t x) +
        Complex.I • realToComplexVec (timeDerivR (fun s y ↦ complexFieldIm (F s y)) t x) := by
  let Lre : Vec3C →L[ℝ] Vec3R :=
    ContinuousLinearMap.pi fun i ↦
      Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) i)
  let Lim : Vec3C →L[ℝ] Vec3R :=
    ContinuousLinearMap.pi fun i ↦
      Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) i)
  have hdre : HasDerivAt (fun s ↦ complexFieldRe (F s x))
      (Lre (deriv (fun s ↦ F s x) t)) t :=
    Lre.hasFDerivAt.comp_hasDerivAt t hF.hasDerivAt
  have hdim : HasDerivAt (fun s ↦ complexFieldIm (F s x))
      (Lim (deriv (fun s ↦ F s x) t)) t :=
    Lim.hasFDerivAt.comp_hasDerivAt t hF.hasDerivAt
  rw [timeDerivR_def, hdre.deriv, timeDerivR_def, hdim.deriv,
    ← realToComplexVec_re_add_I_smul_im (timeDerivC F t x)]; rfl

end Derivatives

/-! ### Complex Maxwell Field, Operators $A$ and $\mathcal{C}$, and Equivalence Lemma -/

section MaxwellSystem

/-- Complex electromagnetic field $\mathbf{F}(t,x) = \sqrt{\varepsilon}\,\mathbf{E}(t,x) +
i\sqrt{\mu}\,\mathbf{H}(t,x)$. -/
noncomputable def maxwellComplexField (μ ε : ℝ)
    (H E : ℝ → Vec3R → Vec3R) (t : ℝ) (x : Vec3R) : Vec3C :=
  (Real.sqrt ε : ℂ) • realToComplexVec (E t x) +
    Complex.I • ((Real.sqrt μ : ℂ) • realToComplexVec (H t x))
lemma maxwellComplexField_def (μ ε : ℝ)
    (H E : ℝ → Vec3R → Vec3R) (t : ℝ) (x : Vec3R) :
    maxwellComplexField μ ε H E t x =
      (Real.sqrt ε : ℂ) • realToComplexVec (E t x) +
        Complex.I • ((Real.sqrt μ : ℂ) • realToComplexVec (H t x)) := rfl
@[simp] lemma complexFieldRe_maxwellComplexField (μ ε : ℝ)
    (H E : ℝ → Vec3R → Vec3R) (t : ℝ) (x : Vec3R) :
    complexFieldRe (maxwellComplexField μ ε H E t x) = Real.sqrt ε • E t x := by
  ext i; simp [maxwellComplexField]
@[simp] lemma complexFieldIm_maxwellComplexField (μ ε : ℝ)
    (H E : ℝ → Vec3R → Vec3R) (t : ℝ) (x : Vec3R) :
    complexFieldIm (maxwellComplexField μ ε H E t x) = Real.sqrt μ • H t x := by
  ext i; simp [maxwellComplexField]

/-- Scaled spatial curl operator $A \mathbf{F} = \frac{1}{\sqrt{\mu\varepsilon}}\mathbf{curl}\,
\mathbf{F}$. -/
noncomputable def maxwellOpA (μ ε : ℝ) (F : Vec3R → Vec3C) (x : Vec3R) : Vec3C :=
  (((Real.sqrt (μ * ε))⁻¹ : ℝ) : ℂ) • curl3DC F x
lemma maxwellOpA_def (μ ε : ℝ) (F : Vec3R → Vec3C) (x : Vec3R) :
    maxwellOpA μ ε F x = (((Real.sqrt (μ * ε))⁻¹ : ℝ) : ℂ) • curl3DC F x := rfl

/-- Block Maxwell operator $\mathcal{C}\begin{pmatrix} U \\ V \end{pmatrix} =
\begin{pmatrix} A V \\ -A U \end{pmatrix}$ in `\eqref{eq:acp}`. -/
noncomputable def maxwellBlockOpC (μ ε : ℝ)
    (U V : Vec3R → Vec3C) (x : Vec3R) : Vec3C × Vec3C :=
  (maxwellOpA μ ε V x, -maxwellOpA μ ε U x)
lemma maxwellBlockOpC_def (μ ε : ℝ) (U V : Vec3R → Vec3C) (x : Vec3R) :
    maxwellBlockOpC μ ε U V x = (maxwellOpA μ ε V x, -maxwellOpA μ ε U x) := rfl

/-- Action of $\mathcal{C}$ on $(\sqrt{\varepsilon}\,\mathbf{E}, \sqrt{\mu}\,\mathbf{H})$ for
$\mu, \varepsilon > 0$. -/
theorem maxwellBlockOpC_scaled {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε)
    {H E : Vec3R → Vec3R} {x : Vec3R}
    (hH : DifferentiableAt ℝ H x) (hE : DifferentiableAt ℝ E x) :
    maxwellBlockOpC μ ε
        (fun y ↦ (Real.sqrt ε : ℂ) • realToComplexVec (E y))
        (fun y ↦ (Real.sqrt μ : ℂ) • realToComplexVec (H y)) x =
      ((((Real.sqrt ε)⁻¹ : ℝ) : ℂ) • realToComplexVec (realCurl3D H x),
        -(((Real.sqrt μ)⁻¹ : ℝ) : ℂ) • realToComplexVec (realCurl3D E x)) := by
  have hHc : DifferentiableAt ℝ (fun y ↦ realToComplexVec (H y)) x :=
    differentiableAt_realToComplexVec hH
  have hEc : DifferentiableAt ℝ (fun y ↦ realToComplexVec (E y)) x :=
    differentiableAt_realToComplexVec hE
  have hsμ : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  have hsε : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have hsqrt : Real.sqrt (μ * ε) = Real.sqrt μ * Real.sqrt ε := Real.sqrt_mul hμ.le ε
  rw [maxwellBlockOpC_def, maxwellOpA_def, maxwellOpA_def,
    curl3DC_smul (Real.sqrt μ : ℂ) hHc, curl3DC_smul (Real.sqrt ε : ℂ) hEc,
    curl3DC_realToComplexVec hH, curl3DC_realToComplexVec hE, hsqrt]
  ext i <;> fin_cases i <;> simp <;> field_simp [hsμ, hsε]

/-- Evaluation of $-i A \mathbf{F}$ on $\mathbf{F} = \sqrt{\varepsilon}\,\mathbf{E} +
i\sqrt{\mu}\,\mathbf{H}$ for $\mu, \varepsilon > 0$. -/
theorem neg_I_smul_maxwellOpA_maxwellComplexField {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε)
    {H E : ℝ → Vec3R → Vec3R} {t : ℝ} {x : Vec3R}
    (hH : DifferentiableAt ℝ (H t) x) (hE : DifferentiableAt ℝ (E t) x) :
    (-Complex.I) • maxwellOpA μ ε (maxwellComplexField μ ε H E t) x =
      (((Real.sqrt ε)⁻¹ : ℝ) : ℂ) • realToComplexVec (realCurl3D (H t) x) +
        Complex.I • (-(((Real.sqrt μ)⁻¹ : ℝ) : ℂ) • realToComplexVec (realCurl3D (E t) x)) := by
  have hEc : DifferentiableAt ℝ (fun y ↦ (Real.sqrt ε : ℂ) • realToComplexVec (E t y)) x := by
    simpa using (differentiableAt_realToComplexVec hE).const_smul (Real.sqrt ε : ℂ)
  have hHc : DifferentiableAt ℝ
      (fun y ↦ Complex.I • ((Real.sqrt μ : ℂ) • realToComplexVec (H t y))) x := by
    simpa using ((differentiableAt_realToComplexVec hH).const_smul (Real.sqrt μ : ℂ)).const_smul
      Complex.I
  have hblock := maxwellBlockOpC_scaled hμ hε hH hE
  have h1 := congr_arg Prod.fst hblock; have h2 := congr_arg Prod.snd hblock
  simp only [maxwellBlockOpC_def] at h1 h2
  rw [maxwellOpA_def]
  change (-Complex.I) • (((Real.sqrt (μ * ε))⁻¹ : ℝ) : ℂ) •
      curl3DC (fun y ↦ (Real.sqrt ε : ℂ) • realToComplexVec (E t y) +
        Complex.I • ((Real.sqrt μ : ℂ) • realToComplexVec (H t y))) x = _
  have hHc_curl :
      curl3DC (fun y ↦ Complex.I • ((Real.sqrt μ : ℂ) • realToComplexVec (H t y))) x =
        Complex.I • curl3DC (fun y ↦ (Real.sqrt μ : ℂ) • realToComplexVec (H t y)) x :=
    curl3DC_smul Complex.I ((differentiableAt_realToComplexVec hH).const_smul (Real.sqrt μ : ℂ))
  rw [curl3DC_add hEc hHc, smul_add, hHc_curl]
  have hA1 : (((Real.sqrt (μ * ε))⁻¹ : ℝ) : ℂ) •
      curl3DC (fun y ↦ (Real.sqrt ε : ℂ) • realToComplexVec (E t y)) x =
      maxwellOpA μ ε (fun y ↦ (Real.sqrt ε : ℂ) • realToComplexVec (E t y)) x := rfl
  have hA2 : (((Real.sqrt (μ * ε))⁻¹ : ℝ) : ℂ) •
      (Complex.I • curl3DC (fun y ↦ (Real.sqrt μ : ℂ) • realToComplexVec (H t y)) x) =
      Complex.I • maxwellOpA μ ε (fun y ↦ (Real.sqrt μ : ℂ) • realToComplexVec (H t y)) x := by
    rw [maxwellOpA_def, smul_comm]
  have hneg :
      (-Complex.I) • maxwellOpA μ ε (fun y ↦ (Real.sqrt ε : ℂ) • realToComplexVec (E t y)) x =
        Complex.I • (-maxwellOpA μ ε (fun y ↦ (Real.sqrt ε : ℂ) • realToComplexVec (E t y)) x) := by
    rw [neg_smul, smul_neg]
  rw [hA1, hA2, smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul,
    hneg, h1, h2, add_comm]

/-- Classical time-domain Maxwell curl system (`\eqref{maxsys}`, `\eqref{maxsys a}`, `\eqref{IV}`):
$\partial_t \mathbf{H} = -\mu^{-1}\mathbf{curl}\,\mathbf{E}$,
$\partial_t \mathbf{E} = \varepsilon^{-1}\mathbf{curl}\,\mathbf{H}$,
with spatial/temporal differentiability and initial data $(\mathbf{H}_0, \mathbf{E}_0)$. -/
def IsRealMaxwellSolution (μ ε : ℝ)
    (H E : ℝ → Vec3R → Vec3R) (H₀ E₀ : Vec3R → Vec3R) : Prop :=
  (∀ t x, DifferentiableAt ℝ (H t) x) ∧ (∀ t x, DifferentiableAt ℝ (E t) x) ∧
    (∀ t x, DifferentiableAt ℝ (fun s ↦ H s x) t) ∧
    (∀ t x, DifferentiableAt ℝ (fun s ↦ E s x) t) ∧
    (∀ t x, timeDerivR H t x = (-μ⁻¹) • realCurl3D (E t) x) ∧
    (∀ t x, timeDerivR E t x = ε⁻¹ • realCurl3D (H t) x) ∧
    (∀ x, H 0 x = H₀ x) ∧ (∀ x, E 0 x = E₀ x)

lemma isRealMaxwellSolution_def (μ ε : ℝ)
    (H E : ℝ → Vec3R → Vec3R) (H₀ E₀ : Vec3R → Vec3R) :
    IsRealMaxwellSolution μ ε H E H₀ E₀ ↔
      (∀ t x, DifferentiableAt ℝ (H t) x) ∧ (∀ t x, DifferentiableAt ℝ (E t) x) ∧
        (∀ t x, DifferentiableAt ℝ (fun s ↦ H s x) t) ∧
        (∀ t x, DifferentiableAt ℝ (fun s ↦ E s x) t) ∧
        (∀ t x, timeDerivR H t x = (-μ⁻¹) • realCurl3D (E t) x) ∧
        (∀ t x, timeDerivR E t x = ε⁻¹ • realCurl3D (H t) x) ∧
        (∀ x, H 0 x = H₀ x) ∧ (∀ x, E 0 x = E₀ x) := Iff.rfl

/-- Complex first-order Maxwell evolution problem (`\eqref{maxwell_complex}`):
$\partial_t \mathbf{F} = -i A \mathbf{F}$ with spatial/temporal differentiability and initial
value $\mathbf{F}(0, x) = \mathbf{F}_0(x)$. -/
def IsComplexMaxwellSolution (μ ε : ℝ)
    (F : ℝ → Vec3R → Vec3C) (F₀ : Vec3R → Vec3C) : Prop :=
  (∀ t x, DifferentiableAt ℝ (F t) x) ∧ (∀ t x, DifferentiableAt ℝ (fun s ↦ F s x) t) ∧
    (∀ t x, timeDerivC F t x = (-Complex.I) • maxwellOpA μ ε (F t) x) ∧ (∀ x, F 0 x = F₀ x)

lemma isComplexMaxwellSolution_def (μ ε : ℝ)
    (F : ℝ → Vec3R → Vec3C) (F₀ : Vec3R → Vec3C) :
    IsComplexMaxwellSolution μ ε F F₀ ↔
      (∀ t x, DifferentiableAt ℝ (F t) x) ∧ (∀ t x, DifferentiableAt ℝ (fun s ↦ F s x) t) ∧
        (∀ t x, timeDerivC F t x = (-Complex.I) • maxwellOpA μ ε (F t) x) ∧
        (∀ x, F 0 x = F₀ x) := Iff.rfl

/-- Classical time-domain Maxwell curl system with imposed current density $\mathbf{J}$
(`\eqref{assumption:jg}`, `\eqref{maxsys a-2}`, `\eqref{IV-2}`):
$\partial_t \mathbf{H} = -\mu^{-1}\mathbf{curl}\,\mathbf{E}$,
$\partial_t \mathbf{E} = \varepsilon^{-1}\mathbf{curl}\,\mathbf{H} - \mathbf{J}$,
with spatial/temporal differentiability and initial data $(\mathbf{H}_0, \mathbf{E}_0)$. -/
def IsRealMaxwellSolutionWithCurrent (μ ε : ℝ) (J : ℝ → Vec3R → Vec3R)
    (H E : ℝ → Vec3R → Vec3R) (H₀ E₀ : Vec3R → Vec3R) : Prop :=
  (∀ t x, DifferentiableAt ℝ (H t) x) ∧ (∀ t x, DifferentiableAt ℝ (E t) x) ∧
    (∀ t x, DifferentiableAt ℝ (fun s ↦ H s x) t) ∧
    (∀ t x, DifferentiableAt ℝ (fun s ↦ E s x) t) ∧
    (∀ t x, timeDerivR H t x = (-μ⁻¹) • realCurl3D (E t) x) ∧
    (∀ t x, timeDerivR E t x = ε⁻¹ • realCurl3D (H t) x - J t x) ∧
    (∀ x, H 0 x = H₀ x) ∧ (∀ x, E 0 x = E₀ x)

lemma isRealMaxwellSolutionWithCurrent_def (μ ε : ℝ) (J : ℝ → Vec3R → Vec3R)
    (H E : ℝ → Vec3R → Vec3R) (H₀ E₀ : Vec3R → Vec3R) :
    IsRealMaxwellSolutionWithCurrent μ ε J H E H₀ E₀ ↔
      (∀ t x, DifferentiableAt ℝ (H t) x) ∧ (∀ t x, DifferentiableAt ℝ (E t) x) ∧
        (∀ t x, DifferentiableAt ℝ (fun s ↦ H s x) t) ∧
        (∀ t x, DifferentiableAt ℝ (fun s ↦ E s x) t) ∧
        (∀ t x, timeDerivR H t x = (-μ⁻¹) • realCurl3D (E t) x) ∧
        (∀ t x, timeDerivR E t x = ε⁻¹ • realCurl3D (H t) x - J t x) ∧
        (∀ x, H 0 x = H₀ x) ∧ (∀ x, E 0 x = E₀ x) := Iff.rfl

/-- When the imposed current vanishes ($\mathbf{J} = 0$), `IsRealMaxwellSolutionWithCurrent` reduces
to `IsRealMaxwellSolution`. -/
theorem isRealMaxwellSolutionWithCurrent_zero_iff (μ ε : ℝ)
    (H E : ℝ → Vec3R → Vec3R) (H₀ E₀ : Vec3R → Vec3R) :
    IsRealMaxwellSolutionWithCurrent μ ε 0 H E H₀ E₀ ↔
      IsRealMaxwellSolution μ ε H E H₀ E₀ := by
  simp [isRealMaxwellSolutionWithCurrent_def, isRealMaxwellSolution_def]

private lemma differentiableAt_realToComplexVec_time {u : ℝ → Vec3R → Vec3R} {t : ℝ} {x : Vec3R}
    (hu : DifferentiableAt ℝ (fun s ↦ u s x) t) :
    DifferentiableAt ℝ (fun s ↦ realToComplexVec (u s x)) t :=
  differentiableAt_pi.mpr fun i ↦
    Complex.ofRealCLM.differentiableAt.comp t (differentiableAt_pi.mp hu i)

private lemma hasDerivAt_maxwellComplexField {μ ε : ℝ}
    {H E : ℝ → Vec3R → Vec3R} {t : ℝ} {x : Vec3R}
    (hH_time : DifferentiableAt ℝ (fun s ↦ H s x) t)
    (hE_time : DifferentiableAt ℝ (fun s ↦ E s x) t) :
    HasDerivAt (fun s ↦ maxwellComplexField μ ε H E s x)
      ((Real.sqrt ε : ℂ) • realToComplexVec (timeDerivR E t x) +
        Complex.I • ((Real.sqrt μ : ℂ) • realToComplexVec (timeDerivR H t x))) t := by
  have hdE : HasDerivAt (fun s ↦ (Real.sqrt ε : ℂ) • realToComplexVec (E s x))
      ((Real.sqrt ε : ℂ) • realToComplexVec (timeDerivR E t x)) t := by
    have h := (differentiableAt_realToComplexVec_time hE_time).hasDerivAt.const_smul
      (Real.sqrt ε : ℂ)
    change HasDerivAt (fun s ↦ (Real.sqrt ε : ℂ) • realToComplexVec (E s x))
      ((Real.sqrt ε : ℂ) • timeDerivC (fun s y ↦ realToComplexVec (E s y)) t x) t at h
    rwa [timeDerivC_realToComplexVec hE_time] at h
  have hdH : HasDerivAt (fun s ↦ Complex.I • ((Real.sqrt μ : ℂ) • realToComplexVec (H s x)))
      (Complex.I • ((Real.sqrt μ : ℂ) • realToComplexVec (timeDerivR H t x))) t := by
    have h := ((differentiableAt_realToComplexVec_time hH_time).hasDerivAt.const_smul
      (Real.sqrt μ : ℂ)).const_smul Complex.I
    change HasDerivAt (fun s ↦ Complex.I • ((Real.sqrt μ : ℂ) • realToComplexVec (H s x)))
      (Complex.I • ((Real.sqrt μ : ℂ) • timeDerivC (fun s y ↦ realToComplexVec (H s y)) t x))
      t at h
    rwa [timeDerivC_realToComplexVec hH_time] at h
  exact hdE.add hdH

private lemma differentiableAt_scale_proj {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {F : α → Vec3C} {x : α} (hF : DifferentiableAt ℝ F x) (c : ℝ) (proj : ℂ →L[ℝ] ℝ) :
    DifferentiableAt ℝ (fun y ↦ c • (fun i ↦ proj (F y i))) x :=
  (differentiableAt_pi.mpr fun i ↦
    proj.differentiableAt.comp x (differentiableAt_pi.mp hF i)).const_smul c

/-- Equivalence between the real time-domain Maxwell curl system (`\eqref{maxsys}`) and the
complex evolution equation (`\eqref{maxwell_complex}`) for $\mu, \varepsilon > 0$. -/
theorem isRealMaxwellSolution_iff_isComplexMaxwellSolution {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε)
    {H E : ℝ → Vec3R → Vec3R} {H₀ E₀ : Vec3R → Vec3R} :
    IsRealMaxwellSolution μ ε H E H₀ E₀ ↔
      IsComplexMaxwellSolution μ ε (maxwellComplexField μ ε H E)
        (maxwellComplexField μ ε (fun _ ↦ H₀) (fun _ ↦ E₀) 0) := by
  have hsμ : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  have hsε : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  constructor
  · rintro ⟨hH_space, hE_space, hH_time, hE_time, hH, hE, hH0, hE0⟩
    refine ⟨fun t x ↦ ?_, fun t x ↦ ?_, fun t x ↦ ?_, fun x ↦ ?_⟩
    · exact ((differentiableAt_realToComplexVec (hE_space t x)).const_smul (Real.sqrt ε : ℂ)).add
        (((differentiableAt_realToComplexVec (hH_space t x)).const_smul
          (Real.sqrt μ : ℂ)).const_smul Complex.I)
    · exact (hasDerivAt_maxwellComplexField (hH_time t x) (hE_time t x)).differentiableAt
    · rw [timeDerivC_def, (hasDerivAt_maxwellComplexField (hH_time t x) (hE_time t x)).deriv,
        hH t x, hE t x,
        neg_I_smul_maxwellOpA_maxwellComplexField hμ hε (hH_space t x) (hE_space t x)]
      have hεsqC : (Real.sqrt ε : ℂ) * (ε : ℂ)⁻¹ = ((Real.sqrt ε)⁻¹ : ℂ) := by
        exact_mod_cast (by field_simp [hε.ne', hsε]; exact Real.sq_sqrt hε.le :
          Real.sqrt ε * ε⁻¹ = (Real.sqrt ε)⁻¹)
      have hμsqC : (Real.sqrt μ : ℂ) * (μ : ℂ)⁻¹ = ((Real.sqrt μ)⁻¹ : ℂ) := by
        exact_mod_cast (by field_simp [hμ.ne', hsμ]; exact Real.sq_sqrt hμ.le :
          Real.sqrt μ * μ⁻¹ = (Real.sqrt μ)⁻¹)
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, realToComplexVec_apply, smul_eq_mul,
        Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_inv]
      rw [← mul_assoc (Real.sqrt ε : ℂ), hεsqC, neg_mul, mul_neg,
        ← mul_assoc (Real.sqrt μ : ℂ), hμsqC, neg_mul]
    · simp [maxwellComplexField, hH0 x, hE0 x]
  · rintro ⟨hF_space, hF_time, hF, hF0⟩
    have hH_eq : ∀ t,
        H t = fun y ↦ (Real.sqrt μ)⁻¹ • complexFieldIm (maxwellComplexField μ ε H E t y) :=
      fun t ↦ funext fun y ↦ by
        rw [complexFieldIm_maxwellComplexField, smul_smul, inv_mul_cancel₀ hsμ, one_smul]
    have hE_eq : ∀ t,
        E t = fun y ↦ (Real.sqrt ε)⁻¹ • complexFieldRe (maxwellComplexField μ ε H E t y) :=
      fun t ↦ funext fun y ↦ by
        rw [complexFieldRe_maxwellComplexField, smul_smul, inv_mul_cancel₀ hsε, one_smul]
    have hH_space : ∀ t x, DifferentiableAt ℝ (H t) x := fun t x ↦ by
      rw [hH_eq t]; exact differentiableAt_scale_proj (hF_space t x) (Real.sqrt μ)⁻¹ Complex.imCLM
    have hE_space : ∀ t x, DifferentiableAt ℝ (E t) x := fun t x ↦ by
      rw [hE_eq t]; exact differentiableAt_scale_proj (hF_space t x) (Real.sqrt ε)⁻¹ Complex.reCLM
    have hH_time : ∀ t x, DifferentiableAt ℝ (fun s ↦ H s x) t := fun t x ↦ by
      rw [show (fun s ↦ H s x) = fun s ↦ (Real.sqrt μ)⁻¹ •
          (fun i ↦ Complex.imCLM (maxwellComplexField μ ε H E s x i)) from
        funext fun s ↦ congr_fun (hH_eq s) x]
      exact differentiableAt_scale_proj (hF_time t x) (Real.sqrt μ)⁻¹ Complex.imCLM
    have hE_time : ∀ t x, DifferentiableAt ℝ (fun s ↦ E s x) t := fun t x ↦ by
      rw [show (fun s ↦ E s x) = fun s ↦ (Real.sqrt ε)⁻¹ •
          (fun i ↦ Complex.reCLM (maxwellComplexField μ ε H E s x i)) from
        funext fun s ↦ congr_fun (hE_eq s) x]
      exact differentiableAt_scale_proj (hF_time t x) (Real.sqrt ε)⁻¹ Complex.reCLM
    refine ⟨hH_space, hE_space, hH_time, hE_time, fun t x ↦ ?_, fun t x ↦ ?_, fun x ↦ ?_,
      fun x ↦ ?_⟩
    · have h1 := hF t x
      rw [timeDerivC_def, (hasDerivAt_maxwellComplexField (hH_time t x) (hE_time t x)).deriv,
        neg_I_smul_maxwellOpA_maxwellComplexField hμ hε (hH_space t x) (hE_space t x)] at h1
      ext i
      have hi := congr_arg Complex.im (congr_fun h1 i)
      simp only [Pi.add_apply, Pi.smul_apply, realToComplexVec_apply, smul_eq_mul,
        Complex.add_im, Complex.neg_im, Complex.neg_re, Complex.mul_im, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, add_zero,
        zero_mul, one_mul, neg_zero, sub_zero] at hi
      have hμsq : (Real.sqrt μ)⁻¹ * (Real.sqrt μ)⁻¹ = μ⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hμ.le]
      have hi' : Real.sqrt μ * timeDerivR H t x i = -((Real.sqrt μ)⁻¹ * realCurl3D (E t) x i) := by
        linarith
      calc timeDerivR H t x i
          = (Real.sqrt μ)⁻¹ * (Real.sqrt μ * timeDerivR H t x i) := by
            rw [← mul_assoc, inv_mul_cancel₀ hsμ, one_mul]
        _ = -μ⁻¹ * realCurl3D (E t) x i := by rw [hi', mul_neg, ← mul_assoc, hμsq]; ring
    · have h1 := hF t x
      rw [timeDerivC_def, (hasDerivAt_maxwellComplexField (hH_time t x) (hE_time t x)).deriv,
        neg_I_smul_maxwellOpA_maxwellComplexField hμ hε (hH_space t x) (hE_space t x)] at h1
      ext i
      have hi := congr_arg Complex.re (congr_fun h1 i)
      simp only [Pi.add_apply, Pi.smul_apply, realToComplexVec_apply, smul_eq_mul,
        Complex.add_re, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul,
        Complex.mul_im, add_zero, neg_zero] at hi
      have hεsq : (Real.sqrt ε)⁻¹ * (Real.sqrt ε)⁻¹ = ε⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hε.le]
      have hi' : Real.sqrt ε * timeDerivR E t x i = (Real.sqrt ε)⁻¹ * realCurl3D (H t) x i := by
        linarith
      calc timeDerivR E t x i
          = (Real.sqrt ε)⁻¹ * (Real.sqrt ε * timeDerivR E t x i) := by
            rw [← mul_assoc, inv_mul_cancel₀ hsε, one_mul]
        _ = ε⁻¹ * realCurl3D (H t) x i := by rw [hi', ← mul_assoc, hεsq]
    · have h0 := congr_arg complexFieldIm (hF0 x)
      simp only [complexFieldIm_maxwellComplexField μ ε] at h0
      simpa [smul_smul, inv_mul_cancel₀ hsμ] using
        congr_arg (fun v : Vec3R ↦ (Real.sqrt μ)⁻¹ • v) h0
    · have h0 := congr_arg complexFieldRe (hF0 x)
      simp only [complexFieldRe_maxwellComplexField μ ε] at h0
      simpa [smul_smul, inv_mul_cancel₀ hsε] using
        congr_arg (fun v : Vec3R ↦ (Real.sqrt ε)⁻¹ • v) h0

/-- Extraction of a real Maxwell solution $(\mathbf{H}, \mathbf{E})$ from a complex solution
$\mathbf{F}$ with initial data $\sqrt{\varepsilon}\,\mathbf{E}_0 + i\sqrt{\mu}\,\mathbf{H}_0$. -/
theorem isRealMaxwellSolution_of_isComplexMaxwellSolution {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε)
    {F : ℝ → Vec3R → Vec3C} {H₀ E₀ : Vec3R → Vec3R}
    (hF : IsComplexMaxwellSolution μ ε F
      (maxwellComplexField μ ε (fun _ ↦ H₀) (fun _ ↦ E₀) 0)) :
    IsRealMaxwellSolution μ ε
      (fun t x ↦ (Real.sqrt μ)⁻¹ • complexFieldIm (F t x))
      (fun t x ↦ (Real.sqrt ε)⁻¹ • complexFieldRe (F t x)) H₀ E₀ := by
  have hsμ : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  have hsε : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have hsμC : (Real.sqrt μ : ℂ) * ((Real.sqrt μ)⁻¹ : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ hsμ
  have hsεC : (Real.sqrt ε : ℂ) * ((Real.sqrt ε)⁻¹ : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ hsε
  have hdecomp : maxwellComplexField μ ε
      (fun t x ↦ (Real.sqrt μ)⁻¹ • complexFieldIm (F t x))
      (fun t x ↦ (Real.sqrt ε)⁻¹ • complexFieldRe (F t x)) = F := by
    ext t x i
    simp only [maxwellComplexField, Pi.add_apply, Pi.smul_apply, realToComplexVec_apply,
      complexFieldIm_apply, complexFieldRe_apply, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_inv]
    rw [← mul_assoc (Real.sqrt ε : ℂ), hsεC, one_mul, ← mul_assoc (Real.sqrt μ : ℂ), hsμC,
      one_mul, mul_comm Complex.I]
    exact Complex.re_add_im (F t x i)
  rw [isRealMaxwellSolution_iff_isComplexMaxwellSolution hμ hε, hdecomp]
  exact hF

private noncomputable def witnessH (t : ℝ) (x : Vec3R) : Vec3R :=
    (-Real.cos (x 0 - t)) • stdBasisR 1

private noncomputable def witnessE (t : ℝ) (x : Vec3R) : Vec3R := Real.cos (x 0 - t) • stdBasisR 2

private lemma hasDerivAt_cos_sub (x₀ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (x₀ - s)) (Real.sin (x₀ - t)) t := by
  have hc := (Real.hasDerivAt_cos (x₀ - t)).comp t ((hasDerivAt_id t).const_sub x₀)
  exact (by ring : -Real.sin (x₀ - t) * -1 = Real.sin (x₀ - t)) ▸ hc

private lemma hasFDerivAt_cos_coord0 (t : ℝ) (x : Vec3R) :
    HasFDerivAt (fun y : Vec3R ↦ Real.cos (y 0 - t))
      ((-Real.sin (x 0 - t)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0) x := by
  let L₀ : Vec3R →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0
  exact (Real.hasDerivAt_cos (x 0 - t)).comp_hasFDerivAt x (L₀.hasFDerivAt.sub_const t)

private lemma partialDerivC_cos_coord0 (t : ℝ) (x : Vec3R) (i : Fin 3) :
    partialDerivC i (fun y : Vec3R ↦ (Real.cos (y 0 - t) : ℂ)) x =
      if i = 0 then ((-Real.sin (x 0 - t) : ℝ) : ℂ) else 0 := by
  have hcomp : HasFDerivAt (fun y : Vec3R ↦ (Real.cos (y 0 - t) : ℂ))
      (Complex.ofRealCLM.comp
        ((-Real.sin (x 0 - t)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (hasFDerivAt_cos_coord0 t x)
  rw [partialDerivC_def, hcomp.fderiv]
  fin_cases i <;> simp [stdBasisR_apply]

private lemma realCurl3D_witnessE (t : ℝ) (x : Vec3R) :
    realCurl3D (witnessE t) x = Real.sin (x 0 - t) • stdBasisR 1 := by
  have hE0 : (fun y ↦ (witnessE t y 0 : ℂ)) = 0 := by ext y; simp [witnessE]
  have hE1 : (fun y ↦ (witnessE t y 1 : ℂ)) = 0 := by ext y; simp [witnessE]
  have hE2 : (fun y ↦ (witnessE t y 2 : ℂ)) =
      fun y ↦ (Real.cos (y 0 - t) : ℂ) := by ext y; simp [witnessE]
  ext k; rw [realCurl3D_def, complexFieldRe_apply]
  fin_cases k
  · dsimp; rw [hE1, hE2, partialDerivC_zero, partialDerivC_cos_coord0]; simp
  · dsimp; rw [hE0, hE2, partialDerivC_zero, partialDerivC_cos_coord0]; simp [-Complex.ofReal_sin]
  · dsimp; rw [hE0, hE1, partialDerivC_zero]; simp

private lemma realCurl3D_witnessH (t : ℝ) (x : Vec3R) :
    realCurl3D (witnessH t) x = Real.sin (x 0 - t) • stdBasisR 2 := by
  have hH0 : (fun y ↦ (witnessH t y 0 : ℂ)) = 0 := by ext y; simp [witnessH]
  have hH1 : (fun y ↦ (witnessH t y 1 : ℂ)) =
      fun y ↦ -(Real.cos (y 0 - t) : ℂ) := by ext y; simp [witnessH]
  have hH2 : (fun y ↦ (witnessH t y 2 : ℂ)) = 0 := by ext y; simp [witnessH]
  ext k; rw [realCurl3D_def, complexFieldRe_apply]
  fin_cases k
  · dsimp; rw [hH1, hH2, partialDerivC_zero, partialDerivC_neg, partialDerivC_cos_coord0]; simp
  · dsimp; rw [hH0, hH2, partialDerivC_zero]; simp
  · dsimp; rw [hH0, hH1, partialDerivC_zero, partialDerivC_neg, partialDerivC_cos_coord0]
    simp [-Complex.ofReal_sin]

private lemma witnessH_isRealMaxwellSolution :
    IsRealMaxwellSolution 1 1 witnessH witnessE (witnessH 0) (witnessE 0) := by
  refine ⟨fun t x ↦ (hasFDerivAt_cos_coord0 t x).neg.differentiableAt.smul_const (stdBasisR 1),
    fun t x ↦ (hasFDerivAt_cos_coord0 t x).differentiableAt.smul_const (stdBasisR 2),
    fun t x ↦ (hasDerivAt_cos_sub (x 0) t).neg.differentiableAt.smul_const (stdBasisR 1),
    fun t x ↦ (hasDerivAt_cos_sub (x 0) t).differentiableAt.smul_const (stdBasisR 2),
    fun t x ↦ ?_, fun t x ↦ ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · have ht : HasDerivAt (fun s : ℝ ↦ witnessH s x) ((-Real.sin (x 0 - t)) • stdBasisR 1) t :=
      (hasDerivAt_cos_sub (x 0) t).neg.smul_const (stdBasisR 1)
    rw [timeDerivR_def, ht.deriv, realCurl3D_witnessE, smul_smul]; simp
  · have ht : HasDerivAt (fun s : ℝ ↦ witnessE s x) (Real.sin (x 0 - t) • stdBasisR 2) t :=
      (hasDerivAt_cos_sub (x 0) t).smul_const (stdBasisR 2)
    rw [timeDerivR_def, ht.deriv, realCurl3D_witnessH]; simp

/-- Non-vacuity witness for `IsRealMaxwellSolution`: a nontrivial plane wave in vacuum
($\mu = 1, \varepsilon = 1$) with nonzero initial data $(\mathbf{H}_0, \mathbf{E}_0)$. -/
theorem exists_isRealMaxwellSolution_nontrivial :
    ∃ (μ ε : ℝ) (H E : ℝ → Vec3R → Vec3R) (H₀ E₀ : Vec3R → Vec3R),
      0 < μ ∧ 0 < ε ∧ H₀ ≠ 0 ∧ E₀ ≠ 0 ∧ IsRealMaxwellSolution μ ε H E H₀ E₀ := by
  refine ⟨1, 1, witnessH, witnessE, witnessH 0, witnessE 0, one_pos, one_pos, ?_, ?_,
    witnessH_isRealMaxwellSolution⟩
  · intro h; have h1 := congr_fun (congr_fun h 0) 1; simp [witnessH] at h1
  · intro h; have h2 := congr_fun (congr_fun h 0) 2; simp [witnessE] at h2

/-- Non-tautology witness for `IsRealMaxwellSolution`: matching initial data need not satisfy the
time-domain Maxwell curl system. -/
theorem exists_not_isRealMaxwellSolution :
    ∃ (μ ε : ℝ) (H E : ℝ → Vec3R → Vec3R) (H₀ E₀ : Vec3R → Vec3R),
      0 < μ ∧ 0 < ε ∧ ¬ IsRealMaxwellSolution μ ε H E H₀ E₀ := by
  refine ⟨1, 1, fun t _ ↦ t • stdBasisR 0, 0, 0, 0, one_pos, one_pos, ?_⟩
  rintro ⟨_, _, _, _, hH, _⟩
  have h00 := congr_fun (hH 0 0) 0
  have ht : HasDerivAt (fun s : ℝ ↦ s • stdBasisR 0) ((1 : ℝ) • stdBasisR 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).smul_const (stdBasisR 0)
  rw [timeDerivR_def, ht.deriv] at h00; simp [realCurl3D_def] at h00

/-- Non-vacuity witness for `IsComplexMaxwellSolution` with $\mu = 1, \varepsilon = 1$ and
nonzero initial complex field $\mathbf{F}_0$. -/
theorem exists_isComplexMaxwellSolution_nontrivial :
    ∃ (μ ε : ℝ) (F : ℝ → Vec3R → Vec3C) (F₀ : Vec3R → Vec3C),
      0 < μ ∧ 0 < ε ∧ F₀ ≠ 0 ∧ IsComplexMaxwellSolution μ ε F F₀ := by
  refine ⟨1, 1, maxwellComplexField 1 1 witnessH witnessE,
    maxwellComplexField 1 1 (fun _ ↦ witnessH 0) (fun _ ↦ witnessE 0) 0,
    one_pos, one_pos, ?_, ?_⟩
  · intro h
    have h0 := congr_arg complexFieldRe (congr_fun h 0)
    rw [complexFieldRe_maxwellComplexField] at h0
    have h2 := congr_fun h0 2; simp [witnessE] at h2
  · exact (isRealMaxwellSolution_iff_isComplexMaxwellSolution one_pos one_pos).mp
      witnessH_isRealMaxwellSolution

/-- Non-tautology witness for `IsComplexMaxwellSolution`. -/
theorem exists_not_isComplexMaxwellSolution :
    ∃ (μ ε : ℝ) (F : ℝ → Vec3R → Vec3C) (F₀ : Vec3R → Vec3C),
      0 < μ ∧ 0 < ε ∧ ¬ IsComplexMaxwellSolution μ ε F F₀ := by
  refine ⟨1, 1, fun t _ ↦ (t : ℂ) • realToComplexVec (stdBasisR 0), 0, one_pos, one_pos, ?_⟩
  rintro ⟨_, _, hF, _⟩
  have h00 := congr_fun (hF 0 0) 0
  have ht : HasDerivAt (fun s : ℝ ↦ (s : ℂ) • realToComplexVec (stdBasisR 0))
      ((1 : ℂ) • realToComplexVec (stdBasisR 0)) 0 := by
    simpa using Complex.ofRealCLM.hasDerivAt.smul_const (realToComplexVec (stdBasisR 0))
  rw [timeDerivC_def, ht.deriv] at h00; simp [maxwellOpA_def] at h00

/-- Non-vacuity witness for `IsRealMaxwellSolutionWithCurrent`: a constant magnetic field,
linear-in-time electric field, and nonzero imposed current $\mathbf{J}$ in vacuum
($\mu = 1, \varepsilon = 1$). -/
theorem exists_isRealMaxwellSolutionWithCurrent_nontrivial :
    ∃ (μ ε : ℝ) (J : ℝ → Vec3R → Vec3R) (H E : ℝ → Vec3R → Vec3R) (H₀ E₀ : Vec3R → Vec3R),
      0 < μ ∧ 0 < ε ∧ J ≠ 0 ∧ H₀ ≠ 0 ∧ E₀ ≠ 0 ∧
        IsRealMaxwellSolutionWithCurrent μ ε J H E H₀ E₀ := by
  let H : ℝ → Vec3R → Vec3R := fun _ _ ↦ stdBasisR 1
  let E : ℝ → Vec3R → Vec3R := fun t _ ↦ (1 - t) • stdBasisR 2
  let J : ℝ → Vec3R → Vec3R := fun _ _ ↦ stdBasisR 2
  have ht : ∀ t, HasDerivAt (fun s : ℝ ↦ (1 - s) • stdBasisR 2) ((-1 : ℝ) • stdBasisR 2) t :=
    fun t ↦ ((hasDerivAt_id t).const_sub 1).smul_const (stdBasisR 2)
  refine ⟨1, 1, J, H, E, H 0, E 0, one_pos, one_pos, ?_, ?_, ?_, ?_⟩
  · intro h; have h0 := congr_fun (congr_fun (congr_fun h 0) 0) 2; simp [J] at h0
  · intro h; have h0 := congr_fun (congr_fun h 0) 1; simp [H] at h0
  · intro h; have h0 := congr_fun (congr_fun h 0) 2; simp [E] at h0
  · refine ⟨fun _ _ ↦ differentiableAt_const _, fun _ _ ↦ differentiableAt_const _,
      fun _ _ ↦ differentiableAt_const _, fun t _ ↦ (ht t).differentiableAt,
      fun t x ↦ ?_, fun t x ↦ ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
    · simp [timeDerivR_def, realCurl3D_def, H, E]
    · rw [timeDerivR_def]; change deriv (fun s : ℝ ↦ (1 - s) • stdBasisR 2) t = _
      rw [(ht t).deriv]; ext i
      simp only [realCurl3D_def, H, J, curl3DC_const, complexFieldRe_zero, smul_zero, zero_sub,
        Pi.neg_apply, Pi.smul_apply, smul_eq_mul, stdBasisR_apply]
      by_cases hi : i = 2 <;> simp [hi]

/-- Non-tautology witness for `IsRealMaxwellSolutionWithCurrent`. -/
theorem exists_not_isRealMaxwellSolutionWithCurrent :
    ∃ (μ ε : ℝ) (J : ℝ → Vec3R → Vec3R) (H E : ℝ → Vec3R → Vec3R) (H₀ E₀ : Vec3R → Vec3R),
      0 < μ ∧ 0 < ε ∧ ¬ IsRealMaxwellSolutionWithCurrent μ ε J H E H₀ E₀ := by
  refine ⟨1, 1, fun _ _ ↦ stdBasisR 0, 0, 0, 0, 0, one_pos, one_pos, ?_⟩
  rintro ⟨_, _, _, _, _, hE, _, _⟩
  have h00 := congr_fun (hE 0 0) 0; simp [timeDerivR_def, realCurl3D_def] at h00

end MaxwellSystem

end Papers.arxiv_2602_19191
