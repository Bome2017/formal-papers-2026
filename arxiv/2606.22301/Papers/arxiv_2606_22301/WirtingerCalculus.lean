module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadashi Wadayama, Siqi Na, "Differentiable
   Conditional Mutual Information for Multi-Terminal Linear Gaussian Wireless Networks",
   arXiv:2606.22301 (v1), https://arxiv.org/abs/2606.22301v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Wirtinger
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2606_22301.ConditionalMI
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Analysis.Matrix.Frobenius
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# Matrix Wirtinger Calculus and Log-Determinant Derivatives

Formalization of Section III-B (`sec:wirtinger`, Footnote 1) matrix Wirtinger calculus, bridges to
`TauCeti.conjWirtingerDeriv` and `PaperLib`'s `Matrix.conjWirtingerGrad`, real Frobenius inner
product differential recovery, Wirtinger algebraic rules, and real/complex Fréchet derivatives of
determinant, matrix inverse, and `logDetHPD` for Wadayama and Na (`arXiv:2606.22301v1`), proved
under standard Lean axioms.

## Source correspondence
- Section III-B (`sec:wirtinger`, Footnote 1): `wirtingerConjPartial`, `wirtingerHolPartial`,
  `wirtingerConjJacobian`, `wirtingerHolJacobian`, `wirtingerConjDeriv`,
  `fderiv_apply_eq_two_re_inner_wirtingerConjDeriv`,
  `fderiv_apply_eq_two_re_trace_wirtingerConjDeriv`, `fderiv_apply_wirtingerConjDeriv`,
  `fderiv_apply_neg_wirtingerConjDeriv`, `hasFDerivAt_det_frobenius`, `hasFDerivAt_inv_frobenius`,
  `hasFDerivAt_logDetHPD`, and `wirtingerConjDeriv_logDetHPD`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2606_22301

open TauCeti
open scoped Matrix ComplexOrder Matrix.Norms.Frobenius InnerProductSpace Topology

section WirtingerCalculus

section Pointwise

variable {p q : Type*} [DecidableEq p] [DecidableEq q]

/-- Entrywise conjugate Wirtinger partial `(∂f/∂Θ*)_{ij} = (1/2)(∂_{x_{ij}} f + i ∂_{y_{ij}} f)`
in `Matrix p q ℂ` (matching `Matrix.conjWirtingerGrad` and `(1/2)` of PyTorch `.grad`). -/
noncomputable def wirtingerConjPartial (f : Matrix p q ℂ → ℝ) (Θ : Matrix p q ℂ) :
    Matrix p q ℂ :=
  fun i j => (1 / 2 : ℂ) * ((fderiv ℝ f Θ (Matrix.single i j 1) : ℂ) +
    Complex.I * (fderiv ℝ f Θ (Matrix.single i j Complex.I) : ℂ))

theorem wirtingerConjPartial_def (f : Matrix p q ℂ → ℝ) (Θ : Matrix p q ℂ) :
    wirtingerConjPartial f Θ = fun i j => (1 / 2 : ℂ) *
      ((fderiv ℝ f Θ (Matrix.single i j 1) : ℂ) +
        Complex.I * (fderiv ℝ f Θ (Matrix.single i j Complex.I) : ℂ)) := (rfl)

@[simp] theorem wirtingerConjPartial_apply (f : Matrix p q ℂ → ℝ) (Θ : Matrix p q ℂ)
    (i : p) (j : q) : wirtingerConjPartial f Θ i j = (1 / 2 : ℂ) *
      ((fderiv ℝ f Θ (Matrix.single i j 1) : ℂ) +
        Complex.I * (fderiv ℝ f Θ (Matrix.single i j Complex.I) : ℂ)) := (rfl)

/-- Entrywise holomorphic Wirtinger partial
`(∂f/∂Θ)_{ij} = (1/2)(∂_{x_{ij}} f - i ∂_{y_{ij}} f)` in `Matrix p q ℂ`. -/
noncomputable def wirtingerHolPartial (f : Matrix p q ℂ → ℝ) (Θ : Matrix p q ℂ) :
    Matrix p q ℂ :=
  fun i j => (1 / 2 : ℂ) * ((fderiv ℝ f Θ (Matrix.single i j 1) : ℂ) -
    Complex.I * (fderiv ℝ f Θ (Matrix.single i j Complex.I) : ℂ))

theorem wirtingerHolPartial_def (f : Matrix p q ℂ → ℝ) (Θ : Matrix p q ℂ) :
    wirtingerHolPartial f Θ = fun i j => (1 / 2 : ℂ) *
      ((fderiv ℝ f Θ (Matrix.single i j 1) : ℂ) -
        Complex.I * (fderiv ℝ f Θ (Matrix.single i j Complex.I) : ℂ)) := (rfl)

@[simp] theorem wirtingerHolPartial_apply (f : Matrix p q ℂ → ℝ) (Θ : Matrix p q ℂ)
    (i : p) (j : q) : wirtingerHolPartial f Θ i j = (1 / 2 : ℂ) *
      ((fderiv ℝ f Θ (Matrix.single i j 1) : ℂ) -
        Complex.I * (fderiv ℝ f Θ (Matrix.single i j Complex.I) : ℂ)) := (rfl)

/-- Numerator-layout conjugate Wirtinger Jacobian `∂f/∂Θ* ∈ ℂ^{q × p}` with
`(j, i)` entry `∂f/∂(Θ_{ij}*)` (Palomar--Verdú / Schreier--Scharf convention). -/
noncomputable def wirtingerConjJacobian (f : Matrix p q ℂ → ℝ) (Θ : Matrix p q ℂ) :
    Matrix q p ℂ :=
  (wirtingerConjPartial f Θ)ᵀ

theorem wirtingerConjJacobian_def (f : Matrix p q ℂ → ℝ) (Θ : Matrix p q ℂ) :
    wirtingerConjJacobian f Θ = (wirtingerConjPartial f Θ)ᵀ := (rfl)

/-- Numerator-layout holomorphic Wirtinger Jacobian `∂f/∂Θ ∈ ℂ^{q × p}` with
`(j, i)` entry `∂f/∂Θ_{ij}`. -/
noncomputable def wirtingerHolJacobian (f : Matrix p q ℂ → ℝ) (Θ : Matrix p q ℂ) :
    Matrix q p ℂ :=
  (wirtingerHolPartial f Θ)ᵀ

theorem wirtingerHolJacobian_def (f : Matrix p q ℂ → ℝ) (Θ : Matrix p q ℂ) :
    wirtingerHolJacobian f Θ = (wirtingerHolPartial f Θ)ᵀ := (rfl)

/-- Conjugate-side Wirtinger gradient `∇_{Θ*} f ≜ (∂f/∂Θ*)ᵀ ∈ ℂ^{p × q}` (Section III-B). -/
noncomputable def wirtingerConjDeriv (f : Matrix p q ℂ → ℝ) (Θ : Matrix p q ℂ) :
    Matrix p q ℂ :=
  (wirtingerConjJacobian f Θ)ᵀ

theorem wirtingerConjDeriv_def (f : Matrix p q ℂ → ℝ) (Θ : Matrix p q ℂ) :
    wirtingerConjDeriv f Θ = (wirtingerConjJacobian f Θ)ᵀ := (rfl)

@[simp] theorem wirtingerConjDeriv_eq_wirtingerConjPartial (f : Matrix p q ℂ → ℝ)
    (Θ : Matrix p q ℂ) : wirtingerConjDeriv f Θ = wirtingerConjPartial f Θ := by
  rw [wirtingerConjDeriv_def, wirtingerConjJacobian_def, Matrix.transpose_transpose]

@[simp] theorem wirtingerConjDeriv_apply (f : Matrix p q ℂ → ℝ) (Θ : Matrix p q ℂ)
    (i : p) (j : q) : wirtingerConjDeriv f Θ i j = wirtingerConjPartial f Θ i j := by
  rw [wirtingerConjDeriv_eq_wirtingerConjPartial]

/-- Entrywise conjugate symmetry `∂f/∂Θ_{ij} = (∂f/∂Θ_{ij}*)*` for real-valued `f`. -/
theorem wirtingerHolPartial_apply_eq_star (f : Matrix p q ℂ → ℝ) (Θ : Matrix p q ℂ)
    (i : p) (j : q) : wirtingerHolPartial f Θ i j = star (wirtingerConjPartial f Θ i j) := by
  simp only [wirtingerHolPartial_apply, wirtingerConjPartial_apply, star_mul, star_add,
    Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  rw [show (starRingEnd ℂ) (1 / 2) = 1 / 2 by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]]; ring

/-- Matrix-level entrywise conjugate symmetry `∂f/∂Θ = (∂f/∂Θ*)*` (Section III-B). -/
theorem wirtingerHolPartial_eq_star_wirtingerConjPartial (f : Matrix p q ℂ → ℝ)
    (Θ : Matrix p q ℂ) : wirtingerHolPartial f Θ = (wirtingerConjPartial f Θ).map star := by
  ext i j; exact wirtingerHolPartial_apply_eq_star f Θ i j

/-- Numerator-layout conjugate symmetry `∂f/∂Θ = (∂f/∂Θ*)*` (Section III-B). -/
theorem wirtingerHolJacobian_eq_star_wirtingerConjJacobian (f : Matrix p q ℂ → ℝ)
    (Θ : Matrix p q ℂ) : wirtingerHolJacobian f Θ = (wirtingerConjJacobian f Θ).map star := by
  ext j i; exact wirtingerHolPartial_apply_eq_star f Θ i j

end Pointwise

section TauCetiAndPaperLibBridges

/-- Isometric `ℝ`-linear equivalence flattening `p × q → ℂ` to `Matrix p q ℂ`. -/
@[expose] noncomputable def matrixCurryCLE (p q : Type*) :
    (p × q → ℂ) ≃L[ℝ] Matrix p q ℂ where
  toFun v i j := v (i, j)
  invFun M u := M u.1 u.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun i => continuous_pi fun j => continuous_apply (i, j)
  continuous_invFun := continuous_pi fun u => (continuous_apply u.2).comp (continuous_apply u.1)

@[simp] theorem matrixCurryCLE_apply (p q : Type*) (v : p × q → ℂ) (i : p) (j : q) :
    matrixCurryCLE p q v i j = v (i, j) := (rfl)

@[simp] theorem matrixCurryCLE_symm_apply (p q : Type*) (M : Matrix p q ℂ) (u : p × q) :
    (matrixCurryCLE p q).symm M u = M u.1 u.2 := (rfl)

private theorem fderiv_ofReal_comp_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x : E) :
    fderiv ℝ (fun y => (f y : ℂ)) x = Complex.ofRealCLM.comp (fderiv ℝ f x) := by
  by_cases hf : DifferentiableAt ℝ f x
  · exact (Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  · have hfc : ¬ DifferentiableAt ℝ (fun y => (f y : ℂ)) x := fun hc =>
      hf (Complex.reCLM.hasFDerivAt.comp x hc.hasFDerivAt).differentiableAt
    rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hfc,
      ContinuousLinearMap.comp_zero]

private theorem conjWirtingerDeriv_ofReal_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (f : E → ℝ) (x v : E) :
    TauCeti.conjWirtingerDeriv (fun y => (f y : ℂ)) x v = (1 / 2 : ℂ) *
      (((fderiv ℝ f x v : ℝ) : ℂ) + Complex.I * ((fderiv ℝ f x (Complex.I • v) : ℝ) : ℂ)) := by
  rw [TauCeti.conjWirtingerDeriv_apply, fderiv_ofReal_comp_eq]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  norm_num

private theorem wirtingerDeriv_ofReal_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (f : E → ℝ) (x v : E) :
    TauCeti.wirtingerDeriv (fun y => (f y : ℂ)) x v = (1 / 2 : ℂ) *
      (((fderiv ℝ f x v : ℝ) : ℂ) - Complex.I * ((fderiv ℝ f x (Complex.I • v) : ℝ) : ℂ)) := by
  rw [TauCeti.wirtingerDeriv_apply, fderiv_ofReal_comp_eq]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  norm_num

variable {p q : Type*} [Fintype p] [Fintype q]

/-- Bridge from `wirtingerConjPartial` to `TauCeti.conjWirtingerDeriv` on `Matrix p q ℂ`. -/
theorem wirtingerConjPartial_apply_eq_conjWirtingerDeriv [DecidableEq p] [DecidableEq q]
    (f : Matrix p q ℂ → ℝ) (Θ : Matrix p q ℂ) (i : p) (j : q) :
    wirtingerConjPartial f Θ i j =
      TauCeti.conjWirtingerDeriv (fun X => (f X : ℂ)) Θ (Matrix.single i j 1) := by
  rw [conjWirtingerDeriv_ofReal_eq, wirtingerConjPartial_apply]
  have hsingle : (Complex.I : ℂ) • Matrix.single i j (1 : ℂ) = Matrix.single i j Complex.I := by
    ext a b; simp [Matrix.single_apply, mul_ite]
  rw [← hsingle]; rfl

/-- Bridge from `wirtingerHolPartial` to `TauCeti.wirtingerDeriv` on `Matrix p q ℂ`. -/
theorem wirtingerHolPartial_apply_eq_wirtingerDeriv [DecidableEq p] [DecidableEq q]
    (f : Matrix p q ℂ → ℝ) (Θ : Matrix p q ℂ) (i : p) (j : q) :
    wirtingerHolPartial f Θ i j =
      TauCeti.wirtingerDeriv (fun X => (f X : ℂ)) Θ (Matrix.single i j 1) := by
  rw [wirtingerDeriv_ofReal_eq, wirtingerHolPartial_apply]
  have hsingle : (Complex.I : ℂ) • Matrix.single i j (1 : ℂ) = Matrix.single i j Complex.I := by
    ext a b; simp [Matrix.single_apply, mul_ite]
  rw [← hsingle]; rfl

/-- Bridge from `wirtingerConjPartial` to `PaperLib`'s `Matrix.conjWirtingerGrad`. -/
theorem wirtingerConjPartial_apply_eq_conjWirtingerGrad [DecidableEq p] [DecidableEq q]
    (f : Matrix p q ℂ → ℝ) (Θ : Matrix p q ℂ) (i : p) (j : q) :
    wirtingerConjPartial f Θ i j =
      Matrix.conjWirtingerGrad (fun v => f (matrixCurryCLE p q v))
        ((matrixCurryCLE p q).symm Θ) (i, j) := by
  have hsingle : matrixCurryCLE p q (Pi.single (i, j) (1 : ℂ)) = Matrix.single i j 1 := by
    ext a b
    simp only [matrixCurryCLE_apply, Pi.single_apply, Matrix.single_apply, Prod.mk.injEq]
    by_cases h : a = i ∧ b = j <;> simp [h, eq_comm]
  have hsingleI :
      matrixCurryCLE p q ((Complex.I : ℂ) • Pi.single (i, j) (1 : ℂ)) =
        Matrix.single i j Complex.I := by
    ext a b
    simp only [matrixCurryCLE_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      Matrix.single_apply, Prod.mk.injEq]
    by_cases h : a = i ∧ b = j <;> simp [h, eq_comm]
  rw [Matrix.conjWirtingerGrad_apply, conjWirtingerDeriv_ofReal_eq]
  erw [(matrixCurryCLE p q).comp_right_fderiv (f := f) (x := (matrixCurryCLE p q).symm Θ)]
  simp only [ContinuousLinearMap.comp_apply]
  erw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, hsingle, hsingleI]
  rw [wirtingerConjPartial_apply]; rfl

/-- Bridge from `wirtingerHolPartial` to `PaperLib`'s `Matrix.wirtingerGrad`. -/
theorem wirtingerHolPartial_apply_eq_wirtingerGrad [DecidableEq p] [DecidableEq q]
    (f : Matrix p q ℂ → ℝ) (Θ : Matrix p q ℂ) (i : p) (j : q) :
    wirtingerHolPartial f Θ i j =
      Matrix.wirtingerGrad (fun v => f (matrixCurryCLE p q v))
        ((matrixCurryCLE p q).symm Θ) (i, j) := by
  rw [Matrix.wirtingerGrad_eq_star_conjWirtingerGrad,
    ← wirtingerConjPartial_apply_eq_conjWirtingerGrad,
    ← wirtingerHolPartial_apply_eq_star]

/-- Real Frobenius inner product as trace: `⟪A, B⟫_ℝ = Re tr(Aᴴ B)`. -/
theorem frobenius_real_inner_eq_re_trace_conjTranspose_mul
    (A B : Matrix p q ℂ) : ⟪A, B⟫_ℝ = (Aᴴ * B).trace.re := by
  simp only [Matrix.frobenius_inner_def, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.inner, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, mul_comm]

/-- Real Fréchet differential recovery in `Matrix.frobeniusInnerProductSpace`:
`df(Θ)[Δ] = 2 ⟪∇_{Θ*} f, Δ⟫_ℝ` (Section III-B). -/
theorem fderiv_apply_eq_two_re_inner_wirtingerConjDeriv [DecidableEq p] [DecidableEq q]
    (f : Matrix p q ℂ → ℝ) (Θ Δ : Matrix p q ℂ) :
    fderiv ℝ f Θ Δ = 2 * ⟪wirtingerConjDeriv f Θ, Δ⟫_ℝ := by
  have hdecomp :
      Δ = ∑ i : p, ∑ j : q,
        ((Δ i j).re • Matrix.single i j (1 : ℂ) + (Δ i j).im • Matrix.single i j Complex.I) := by
    ext a b; simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply,
      Complex.real_smul]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp [Complex.re_add_im]
      · intro j _ hjb; simp [hjb]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro i _ hia; exact Finset.sum_eq_zero fun j _ => by simp [hia]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hf := congrArg (fderiv ℝ f Θ) hdecomp
  rw [map_sum (fderiv ℝ f Θ)] at hf
  have hlin : ∀ i : p, fderiv ℝ f Θ (∑ j : q, ((Δ i j).re • Matrix.single i j (1 : ℂ) +
      (Δ i j).im • Matrix.single i j Complex.I)) =
      ∑ j : q, ((Δ i j).re * fderiv ℝ f Θ (Matrix.single i j 1) +
        (Δ i j).im * fderiv ℝ f Θ (Matrix.single i j Complex.I)) := fun i => by
    rw [map_sum (fderiv ℝ f Θ)]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  simp_rw [hlin] at hf; rw [hf]
  rw [Matrix.frobenius_inner_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [wirtingerConjDeriv_apply, wirtingerConjPartial_apply, Complex.inner]
  have h12 : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
  have h12_im : ((1 / 2 : ℂ)).im = 0 := by norm_num
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    h12, h12_im]
  ring

/-- Trace form of the differential: `df(Θ)[Δ] = 2 Re tr((∇_{Θ*} f)ᴴ Δ)`. -/
theorem fderiv_apply_eq_two_re_trace_wirtingerConjDeriv [DecidableEq p] [DecidableEq q]
    (f : Matrix p q ℂ → ℝ) (Θ Δ : Matrix p q ℂ) :
    fderiv ℝ f Θ Δ = 2 * ((wirtingerConjDeriv f Θ)ᴴ * Δ).trace.re := by
  rw [fderiv_apply_eq_two_re_inner_wirtingerConjDeriv,
    frobenius_real_inner_eq_re_trace_conjTranspose_mul]

/-- Steepest ascent property (Section III-B): moving along `∇_{Θ*} f` gives nonnegative
directional derivative `2 ‖∇_{Θ*} f‖_F^2 ≥ 0`. -/
theorem fderiv_apply_wirtingerConjDeriv [DecidableEq p] [DecidableEq q]
    (f : Matrix p q ℂ → ℝ) (Θ : Matrix p q ℂ) :
    fderiv ℝ f Θ (wirtingerConjDeriv f Θ) = 2 * ‖wirtingerConjDeriv f Θ‖ ^ 2 ∧
      0 ≤ fderiv ℝ f Θ (wirtingerConjDeriv f Θ) := by
  have heq : fderiv ℝ f Θ (wirtingerConjDeriv f Θ) = 2 * ‖wirtingerConjDeriv f Θ‖ ^ 2 := by
    rw [fderiv_apply_eq_two_re_inner_wirtingerConjDeriv, real_inner_self_eq_norm_sq]
  exact ⟨heq, heq ▸ by positivity⟩

/-- Steepest descent property (Section III-B): moving along `-∇_{Θ*} f` gives nonpositive
directional derivative `-(2 ‖∇_{Θ*} f‖_F^2) ≤ 0`. -/
theorem fderiv_apply_neg_wirtingerConjDeriv [DecidableEq p] [DecidableEq q]
    (f : Matrix p q ℂ → ℝ) (Θ : Matrix p q ℂ) :
    fderiv ℝ f Θ (-wirtingerConjDeriv f Θ) = -(2 * ‖wirtingerConjDeriv f Θ‖ ^ 2) ∧
      fderiv ℝ f Θ (-wirtingerConjDeriv f Θ) ≤ 0 := by
  have heq : fderiv ℝ f Θ (-wirtingerConjDeriv f Θ) = -(2 * ‖wirtingerConjDeriv f Θ‖ ^ 2) := by
    rw [map_neg, (fderiv_apply_wirtingerConjDeriv f Θ).1]
  exact ⟨heq, by rw [heq]; linarith [sq_nonneg ‖wirtingerConjDeriv f Θ‖]⟩

/-- Uniqueness of the Riesz Wirtinger representative: if `HasFDerivAt f L Θ` and
`∀ Δ, L Δ = 2 ⟪G, Δ⟫_ℝ`, then `∇_{Θ*} f = G`. -/
theorem wirtingerConjDeriv_eq_of_two_inner [DecidableEq p] [DecidableEq q]
    {f : Matrix p q ℂ → ℝ} {L : Matrix p q ℂ →L[ℝ] ℝ} {Θ G : Matrix p q ℂ}
    (hf : HasFDerivAt f L Θ) (hL : ∀ Δ, L Δ = 2 * ⟪G, Δ⟫_ℝ) :
    wirtingerConjDeriv f Θ = G := by
  have hdiff : ∀ Δ : Matrix p q ℂ, ⟪wirtingerConjDeriv f Θ - G, Δ⟫_ℝ = 0 := fun Δ => by
    have h1 := fderiv_apply_eq_two_re_inner_wirtingerConjDeriv f Θ Δ
    erw [hf.fderiv, hL Δ] at h1
    rw [inner_sub_left]; linarith
  have h0 := hdiff (wirtingerConjDeriv f Θ - G)
  rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h0
  exact h0

end TauCetiAndPaperLibBridges

section WirtingerAlgebra

/-- Identifying `wirtingerConjPartial` from an explicit `HasFDerivAt` witness. -/
theorem wirtingerConjPartial_eq_of_hasFDerivAt {p q : Type*}
    [DecidableEq p] [DecidableEq q]
    {f : Matrix p q ℂ → ℝ} {L : Matrix p q ℂ →L[ℝ] ℝ} {Θ : Matrix p q ℂ}
    (hf : HasFDerivAt f L Θ) :
    wirtingerConjPartial f Θ = fun i j => (1 / 2 : ℂ) *
      ((L (Matrix.single i j 1) : ℂ) + Complex.I * (L (Matrix.single i j Complex.I) : ℂ)) := by
  have hfd : ∀ v, fderiv ℝ f Θ v = L v := fun v => by erw [hf.fderiv]
  ext i j; simp only [wirtingerConjPartial_apply, hfd]

/-- Identifying `wirtingerConjDeriv` from an explicit `HasFDerivAt` witness. -/
theorem wirtingerConjDeriv_eq_of_hasFDerivAt {p q : Type*}
    [DecidableEq p] [DecidableEq q]
    {f : Matrix p q ℂ → ℝ} {L : Matrix p q ℂ →L[ℝ] ℝ} {Θ : Matrix p q ℂ}
    (hf : HasFDerivAt f L Θ) :
    wirtingerConjDeriv f Θ = fun i j => (1 / 2 : ℂ) *
      ((L (Matrix.single i j 1) : ℂ) + Complex.I * (L (Matrix.single i j Complex.I) : ℂ)) := by
  rw [wirtingerConjDeriv_eq_wirtingerConjPartial]; exact wirtingerConjPartial_eq_of_hasFDerivAt hf

theorem wirtingerConjDeriv_add_const {p q : Type*} [Finite p] [Finite q]
    [DecidableEq p] [DecidableEq q]
    (f : Matrix p q ℂ → ℝ) (c : ℝ) (Θ : Matrix p q ℂ) :
    wirtingerConjDeriv (fun X => f X + c) Θ = wirtingerConjDeriv f Θ := by
  have := Fintype.ofFinite p; have := Fintype.ofFinite q
  have h : ∀ v, fderiv ℝ (fun X => f X + c) Θ v = fderiv ℝ f Θ v := fun v => by
    have heq : fderiv ℝ (fun X => f X + c) Θ = fderiv ℝ f Θ := by
      convert fderiv_add_const (𝕜 := ℝ) (E := Matrix p q ℂ) (F := ℝ) (f := f) (x := Θ) c <;> rfl
    exact congrArg (fun L => L v) heq
  ext i j; simp only [wirtingerConjDeriv_apply, wirtingerConjPartial_apply, h]

theorem wirtingerConjDeriv_add {p q : Type*} [Finite p] [Finite q]
    [DecidableEq p] [DecidableEq q]
    {f g : Matrix p q ℂ → ℝ} {Θ : Matrix p q ℂ}
    (hf : DifferentiableAt ℝ f Θ) (hg : DifferentiableAt ℝ g Θ) :
    wirtingerConjDeriv (fun X => f X + g X) Θ =
      wirtingerConjDeriv f Θ + wirtingerConjDeriv g Θ := by
  have := Fintype.ofFinite p; have := Fintype.ofFinite q
  have hadd : ∀ v, fderiv ℝ (fun X => f X + g X) Θ v = fderiv ℝ f Θ v + fderiv ℝ g Θ v :=
    fun v => congrArg (fun L => L v) (fderiv_add hf hg)
  ext i j
  simp only [wirtingerConjDeriv_apply, wirtingerConjPartial_apply, Matrix.add_apply, hadd,
    Complex.ofReal_add]
  ring

theorem wirtingerConjDeriv_sub {p q : Type*} [Finite p] [Finite q]
    [DecidableEq p] [DecidableEq q]
    {f g : Matrix p q ℂ → ℝ} {Θ : Matrix p q ℂ}
    (hf : DifferentiableAt ℝ f Θ) (hg : DifferentiableAt ℝ g Θ) :
    wirtingerConjDeriv (fun X => f X - g X) Θ =
      wirtingerConjDeriv f Θ - wirtingerConjDeriv g Θ := by
  have := Fintype.ofFinite p; have := Fintype.ofFinite q
  have hsub : ∀ v, fderiv ℝ (fun X => f X - g X) Θ v = fderiv ℝ f Θ v - fderiv ℝ g Θ v :=
    fun v => congrArg (fun L => L v) (fderiv_sub hf hg)
  ext i j
  simp only [wirtingerConjDeriv_apply, wirtingerConjPartial_apply, Matrix.sub_apply, hsub,
    Complex.ofReal_sub]
  ring

theorem wirtingerConjDeriv_const_smul {p q : Type*} [Finite p] [Finite q]
    [DecidableEq p] [DecidableEq q]
    (c : ℝ) {f : Matrix p q ℂ → ℝ} {Θ : Matrix p q ℂ} (hf : DifferentiableAt ℝ f Θ) :
    wirtingerConjDeriv (fun X => c * f X) Θ = (c : ℂ) • wirtingerConjDeriv f Θ := by
  have := Fintype.ofFinite p; have := Fintype.ofFinite q
  have hsmul : ∀ v, fderiv ℝ (fun X => c * f X) Θ v = c * fderiv ℝ f Θ v :=
    fun v => congrArg (fun L => L v) (fderiv_const_smul hf c)
  ext i j
  simp only [wirtingerConjDeriv_apply, wirtingerConjPartial_apply, Matrix.smul_apply, smul_eq_mul,
    hsmul, Complex.ofReal_mul]
  ring

theorem wirtingerConjDeriv_sum {p q : Type*} [Finite p] [Finite q]
    [DecidableEq p] [DecidableEq q] {κ : Type*}
    (s : Finset κ) {f : κ → Matrix p q ℂ → ℝ} {Θ : Matrix p q ℂ}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) Θ) :
    wirtingerConjDeriv (fun X => ∑ k ∈ s, f k X) Θ =
      ∑ k ∈ s, wirtingerConjDeriv (f k) Θ := by
  classical
  have := Fintype.ofFinite p; have := Fintype.ofFinite q
  induction s using Finset.induction_on with
  | empty => ext i j; simp [wirtingerConjDeriv_apply, wirtingerConjPartial_apply]
  | @insert a s ha ih =>
    have hfa : DifferentiableAt ℝ (f a) Θ := hf a (Finset.mem_insert_self a s)
    have hfs : DifferentiableAt ℝ (fun X => ∑ k ∈ s, f k X) Θ :=
      DifferentiableAt.fun_sum fun k hk => hf k (Finset.mem_insert_of_mem hk)
    simp_rw [Finset.sum_insert ha]
    rw [wirtingerConjDeriv_add hfa hfs, ih fun k hk => hf k (Finset.mem_insert_of_mem hk)]

end WirtingerAlgebra

section DeterminantAndInverse

private theorem continuous_finset_sum_local {X ι E : Type*} [TopologicalSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset ι) (f : ι → X → E) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private noncomputable def detCML (n : Type*) [Fintype n] [DecidableEq n] :
    ContinuousMultilinearMap ℂ (fun _ : n => (n → ℂ)) ℂ where
  toMultilinearMap := Matrix.detRowAlternating.toMultilinearMap
  cont := by
    change Continuous fun v : n → (n → ℂ) => (Matrix.of v).det
    exact Continuous.matrix_det continuous_id

private noncomputable def matRowsCLM (n : Type*) :
    Matrix n n ℂ →L[ℂ] (n → (n → ℂ)) where
  toFun A i j := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply j).comp (continuous_apply i)

/-- Continuous `ℂ`-linear functional `H ↦ c * (B * H).trace` on `Matrix n n ℂ`. -/
noncomputable def mulTraceCLM {n : Type*} [Fintype n]
    (c : ℂ) (B : Matrix n n ℂ) : Matrix n n ℂ →L[ℂ] ℂ where
  toFun H := c * (B * H).trace
  map_add' H₁ H₂ := by rw [Matrix.mul_add, Matrix.trace_add, mul_add]
  map_smul' a H := by
    simp only [RingHom.id_apply, smul_eq_mul, Matrix.mul_smul, Matrix.trace_smul]; ring
  cont := by
    refine continuous_const.mul (continuous_finset_sum_local Finset.univ
      (fun i (H : Matrix n n ℂ) => (B * H) i i) fun i _ => ?_)
    simp_rw [Matrix.mul_apply]
    exact continuous_finset_sum_local Finset.univ (fun k (H : Matrix n n ℂ) => B i k * H k i)
      fun k _ => continuous_const.mul ((continuous_apply i).comp (continuous_apply k))

@[simp] theorem mulTraceCLM_apply {n : Type*} [Fintype n]
    (c : ℂ) (B H : Matrix n n ℂ) :
    mulTraceCLM c B H = c * (B * H).trace := (rfl)

/-- Continuous `ℝ`-linear trace functional `Δ ↦ Re (B * Δ).trace` on `Matrix n n ℂ`. -/
noncomputable def reMulTraceCLM {n : Type*} [Fintype n]
    (B : Matrix n n ℂ) : Matrix n n ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp ((mulTraceCLM 1 B).restrictScalars ℝ)

@[simp] theorem reMulTraceCLM_apply {n : Type*} [Fintype n]
    (B Δ : Matrix n n ℂ) : reMulTraceCLM B Δ = (B * Δ).trace.re := by
  simp [reMulTraceCLM]

/-- Real/complex Fréchet derivative of `Matrix.det` under `Matrix.Norms.Frobenius` at an
invertible matrix `A`. -/
theorem hasFDerivAt_det_frobenius {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsUnit A) :
    HasFDerivAt (Matrix.det : Matrix n n ℂ → ℂ) (mulTraceCLM A.det A⁻¹) A := by
  have hcomp :
      HasFDerivAt (fun X : Matrix n n ℂ => detCML n (matRowsCLM n X))
        ((detCML n |>.linearDeriv (matRowsCLM n A)).comp (matRowsCLM n)) A :=
    ((detCML n).hasFDerivAt (matRowsCLM n A)).comp A (matRowsCLM n).hasFDerivAt
  have hfun : (fun X : Matrix n n ℂ => detCML n (matRowsCLM n X)) = Matrix.det := rfl
  rw [hfun] at hcomp
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun H => ?_)
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdetA
  have hadj : A.adjugate = A.det • A⁻¹ := Matrix.adjugate_eq_det_smul_of_mul_eq_one hmul
  rw [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.linearDeriv_apply,
    mulTraceCLM_apply]
  change (∑ i : n, detCML n (Function.update (matRowsCLM n A) i (matRowsCLM n H i))) =
    A.det * (A⁻¹ * H).trace
  have hsum :
      (∑ i : n, detCML n (Function.update (matRowsCLM n A) i (matRowsCLM n H i))) =
        ∑ i : n, (A.updateRow i (H i)).det := by
    refine Finset.sum_congr rfl fun i _ => ?_
    change (Matrix.of (Function.update A i (H i))).det = (A.updateRow i (H i)).det
    rfl
  rw [hsum, Matrix.sum_det_updateRow_eq_trace_adjugate_mul, hadj, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul]

/-- Fréchet derivative of `X ↦ X⁻¹` under `Matrix.Norms.Frobenius` at an invertible matrix `A`. -/
theorem hasFDerivAt_inv_frobenius {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsUnit A) :
    HasFDerivAt (Inv.inv : Matrix n n ℂ → Matrix n n ℂ)
      (-ContinuousLinearMap.mulLeftRight ℂ (Matrix n n ℂ) A⁻¹ A⁻¹) A := by
  let uA : (Matrix n n ℂ)ˣ := hA.unit
  have hring :
      HasFDerivAt Ring.inverse
        (-ContinuousLinearMap.mulLeftRight ℂ (Matrix n n ℂ) (uA⁻¹ : (Matrix n n ℂ)ˣ)
          (uA⁻¹ : (Matrix n n ℂ)ˣ)) (uA : Matrix n n ℂ) :=
    hasFDerivAt_ringInverse (𝕜 := ℂ) uA
  have huA_inv : (↑uA⁻¹ : Matrix n n ℂ) = A⁻¹ := by
    have hmul : A * (↑uA⁻¹ : Matrix n n ℂ) = 1 := uA.mul_inv
    exact (Matrix.inv_eq_right_inv hmul).symm
  rw [huA_inv] at hring
  have hev : (fun X : Matrix n n ℂ => X⁻¹) =ᶠ[𝓝 A] Ring.inverse := by
    have hset :
        {X : Matrix n n ℂ | IsUnit X} = (Matrix.det : Matrix n n ℂ → ℂ) ⁻¹' {y | y ≠ 0} := by
      ext X; simp [Matrix.isUnit_iff_isUnit_det]
    have hopen : IsOpen {X : Matrix n n ℂ | IsUnit X} := by
      rw [hset]; exact (isOpen_ne (x := (0 : ℂ))).preimage continuous_id.matrix_det
    filter_upwards [hopen.mem_nhds hA] with X hX
    have hdetX : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX
    have hmul : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv X hdetX
    have hmul' : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul X hdetX
    have hu_eq : hX.unit⁻¹ = ⟨X⁻¹, X, hmul', hmul⟩ := by
      ext1; exact (Matrix.inv_eq_right_inv hX.unit.mul_inv).symm
    change X⁻¹ = Ring.inverse X
    rw [Ring.inverse_of_isUnit hX]
    exact congrArg Units.val hu_eq.symm
  exact hring.congr_of_eventuallyEq hev

theorem differentiableAt_inv_frobenius {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsUnit A) :
    DifferentiableAt ℝ (Inv.inv : Matrix n n ℂ → Matrix n n ℂ) A :=
  ((hasFDerivAt_inv_frobenius hA).restrictScalars ℝ).differentiableAt

/-- Real Fréchet derivative of `logDetHPD` at any Hermitian positive-definite matrix `S`:
`d(log det S)[Δ] = Re tr(S⁻¹ Δ)`. -/
theorem hasFDerivAt_logDetHPD {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℂ} (hS : S.PosDef) :
    HasFDerivAt (logDetHPD : Matrix n n ℂ → ℝ) (reMulTraceCLM S⁻¹) S := by
  have hre_pos : 0 < S.det.re := re_det_pos_of_posDef hS
  have hdet := (hasFDerivAt_det_frobenius hS.isUnit).restrictScalars ℝ
  have hre : HasFDerivAt (fun X : Matrix n n ℂ => X.det.re)
      ((Complex.reCLM).comp ((mulTraceCLM S.det S⁻¹).restrictScalars ℝ)) S :=
    Complex.reCLM.hasFDerivAt.comp S hdet
  have hlog : HasFDerivAt Real.log ((S.det.re)⁻¹ • (ContinuousLinearMap.id ℝ ℝ)) S.det.re :=
    (Real.hasDerivAt_log hre_pos.ne').hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun x => by simp [smul_eq_mul, mul_comm])
  have hcomp := hlog.comp S hre
  have hfun : (Real.log ∘ fun X : Matrix n n ℂ => X.det.re) = (logDetHPD : Matrix n n ℂ → ℝ) := by
    funext X; exact (logDetHPD_def X).symm
  rw [hfun] at hcomp
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun Δ => ?_)
  erw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, Complex.reCLM_apply, ContinuousLinearMap.coe_restrictScalars',
    mulTraceCLM_apply, reMulTraceCLM_apply, smul_eq_mul]
  rw [← ofReal_re_det_of_posDef hS, Complex.re_ofReal_mul, Complex.ofReal_re, ← mul_assoc,
    inv_mul_cancel₀ hre_pos.ne', one_mul]

theorem differentiableAt_logDetHPD {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℂ} (hS : S.PosDef) :
    DifferentiableAt ℝ (logDetHPD : Matrix n n ℂ → ℝ) S :=
  (hasFDerivAt_logDetHPD hS).differentiableAt

theorem fderiv_logDetHPD_apply {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℂ} (hS : S.PosDef) (Δ : Matrix n n ℂ) :
    fderiv ℝ (logDetHPD : Matrix n n ℂ → ℝ) S Δ = (S⁻¹ * Δ).trace.re := by
  erw [(hasFDerivAt_logDetHPD hS).fderiv]; simp

/-- Conjugate-side Wirtinger gradient of `logDetHPD` at Hermitian positive-definite `S`:
`∇_{S*} log det S = (1/2) S⁻¹`. -/
theorem wirtingerConjDeriv_logDetHPD {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℂ} (hS : S.PosDef) :
    wirtingerConjDeriv (logDetHPD : Matrix n n ℂ → ℝ) S = (1 / 2 : ℂ) • S⁻¹ := by
  refine wirtingerConjDeriv_eq_of_two_inner (hasFDerivAt_logDetHPD hS) fun Δ => ?_
  have hinv_herm : (S⁻¹)ᴴ = S⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, hS.isHermitian.eq]
  rw [reMulTraceCLM_apply, frobenius_real_inner_eq_re_trace_conjTranspose_mul,
    Matrix.conjTranspose_smul, hinv_herm, Matrix.smul_mul, Matrix.trace_smul]
  have hconj : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.star_def, Complex.conj_ofReal]
  rw [hconj, smul_eq_mul, show (1 / 2 : ℂ) * (S⁻¹ * Δ).trace =
    (((1 / 2 : ℝ) : ℂ) * (S⁻¹ * Δ).trace) by push_cast; rfl, Complex.re_ofReal_mul]
  ring

end DeterminantAndInverse

end WirtingerCalculus

end Papers.arxiv_2606_22301
