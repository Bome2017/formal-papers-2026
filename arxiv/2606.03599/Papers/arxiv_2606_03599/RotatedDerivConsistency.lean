module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingkai Zhang, Xing-Long Lyu, Tiexiang Li,
   Wen-Wei Lin, "An Efficient Parity-Blocked Method for Band-Structure Computation of 3D
   Anisotropic Phononic Crystals", arXiv:2606.03599v1, https://arxiv.org/abs/2606.03599. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2606_03599.ContinuumElasticity
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rotated Body-Diagonal Derivative Reconstruction and Symbol Consistency

Rotated body-diagonal directional derivative reconstruction of the reduced-coordinate basis
vectors and partial derivatives, together with closed trigonometric Fourier symbol formulas and
first-order consistency error bounds under quasi-uniform mesh spacing.

## Main declarations

- `Papers.arxiv_2606_03599.reconLinearComb`,
  `Papers.arxiv_2606_03599.reconLinearComb_zero`,
  `Papers.arxiv_2606_03599.reconLinearComb_one`,
  `Papers.arxiv_2606_03599.reconLinearComb_two`,
  `Papers.arxiv_2606_03599.recon_bodyDiagDir_eq_basis`,
  `Papers.arxiv_2606_03599.recon_directionalDeriv_eq_partial`.
- `Papers.arxiv_2606_03599.bodyDiagSymbol`,
  `Papers.arxiv_2606_03599.bodyDiagSymbol_def`,
  `Papers.arxiv_2606_03599.reconSymbol`,
  `Papers.arxiv_2606_03599.reconSymbol_def`,
  `Papers.arxiv_2606_03599.reconSymbol_zero`,
  `Papers.arxiv_2606_03599.reconSymbol_one`,
  `Papers.arxiv_2606_03599.reconSymbol_two`,
  `Papers.arxiv_2606_03599.norm_reconSymbol_sub_I_mul_le`.

## Source correspondence

- `main.tex` (`arXiv:2606.03599v1`), Section 3.2
  (`\label{eq:d_tilde_3d_main}`–`\label{eq:ci_recon_main}`) and Remark 3.1.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_03599

open Complex

/-! ### 1. Rotated Body-Diagonal Directional Derivative Reconstruction -/

section RotatedDirectionalReconstruction

/-- Reconstructed lattice-coordinate linear combination of four body-diagonal quantities. -/
noncomputable def reconLinearComb {M : Type*} [AddCommGroup M] [Module ℝ M]
    (h : Fin 3 → ℝ) (s : Fin 3) (v : Fin 4 → M) : M :=
  match s with
  | 0 => reconCoeff h 0 • (v 0 + v 1 + v 2 + v 3)
  | 1 => reconCoeff h 1 • (v 0 + v 1 - v 2 - v 3)
  | 2 => reconCoeff h 2 • (v 0 - v 1 + v 2 - v 3)

/-- Evaluation of `reconLinearComb` in direction `0`. -/
@[simp]
lemma reconLinearComb_zero {M : Type*} [AddCommGroup M] [Module ℝ M]
    (h : Fin 3 → ℝ) (v : Fin 4 → M) :
    reconLinearComb h 0 v = reconCoeff h 0 • (v 0 + v 1 + v 2 + v 3) := by rfl

/-- Evaluation of `reconLinearComb` in direction `1`. -/
@[simp]
lemma reconLinearComb_one {M : Type*} [AddCommGroup M] [Module ℝ M]
    (h : Fin 3 → ℝ) (v : Fin 4 → M) :
    reconLinearComb h 1 v = reconCoeff h 1 • (v 0 + v 1 - v 2 - v 3) := by rfl

/-- Evaluation of `reconLinearComb` in direction `2`. -/
@[simp]
lemma reconLinearComb_two {M : Type*} [AddCommGroup M] [Module ℝ M]
    (h : Fin 3 → ℝ) (v : Fin 4 → M) :
    reconLinearComb h 2 v = reconCoeff h 2 • (v 0 - v 1 + v 2 - v 3) := by rfl

private lemma bodyDiagLength_pos {h : Fin 3 → ℝ} (hh : ∀ j, 0 < h j) :
    0 < bodyDiagLength h := by
  rw [bodyDiagLength_def]
  exact Real.sqrt_pos.mpr (by positivity [hh 0, hh 1, hh 2])

/-- Exact vector reconstruction of the reduced lattice basis vector `e_s` from the four unit
body-diagonal directions `d̃_ℓ`. -/
theorem recon_bodyDiagDir_eq_basis {h : Fin 3 → ℝ} (hh : ∀ j, 0 < h j) (s : Fin 3) :
    reconLinearComb h s (bodyDiagDir h) = Pi.single s 1 := by
  have hd_ne : bodyDiagLength h ≠ 0 := (bodyDiagLength_pos hh).ne'
  have hs_ne : ∀ j : Fin 3, h j ≠ 0 := fun j ↦ (hh j).ne'
  rcases s with ⟨_ | _ | _ | k, hk⟩ <;> (try omega) <;> ext j <;>
    rcases j with ⟨_ | _ | _ | m, hm⟩ <;> (try omega) <;>
    simp [reconLinearComb, bodyDiagDir_def, reconCoeff_def] <;>
    ring_nf <;>
    simp [hd_ne, hs_ne 0, hs_ne 1, hs_ne 2]

/-- Reconstruction of the partial derivative `∂_{r_s} f(x)` from the four body-diagonal
directional derivatives. -/
theorem recon_directionalDeriv_eq_partial {h : Fin 3 → ℝ} (hh : ∀ j, 0 < h j)
    {f : (Fin 3 → ℝ) → ℂ} {x : Fin 3 → ℝ} (hf : DifferentiableAt ℝ f x) (s : Fin 3) :
    reconLinearComb h s (fun ℓ ↦ deriv (fun t : ℝ ↦ f (x + t • bodyDiagDir h ℓ)) 0) =
      partialDeriv f x s := by
  have hdir : ∀ ℓ : Fin 4,
      deriv (fun t : ℝ ↦ f (x + t • bodyDiagDir h ℓ)) 0 = fderiv ℝ f x (bodyDiagDir h ℓ) :=
    fun ℓ ↦ by
      have hline : HasDerivAt (fun t : ℝ ↦ x + t • bodyDiagDir h ℓ) (bodyDiagDir h ℓ) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (bodyDiagDir h ℓ)).const_add x
      have hf0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • bodyDiagDir h ℓ) := by
        simpa using hf.hasFDerivAt
      exact (hf0.comp_hasDerivAt 0 hline).deriv
  simp_rw [hdir]
  have hlin : reconLinearComb h s (fun ℓ ↦ fderiv ℝ f x (bodyDiagDir h ℓ)) =
      fderiv ℝ f x (reconLinearComb h s (bodyDiagDir h)) := by
    fin_cases s <;> simp [reconLinearComb, map_smul, map_add, map_sub]
  rw [hlin, recon_bodyDiagDir_eq_basis hh s, partialDeriv_def]

end RotatedDirectionalReconstruction

/-! ### 2. Symbol Consistency of the Rotated Derivative Reconstruction -/

section SymbolConsistency

/-- Body-diagonal difference Fourier factor `exp(i θ_ℓ) - 1` for direction `ℓ : Fin 4`. -/
noncomputable def bodyDiagSymbol (θ : Fin 3 → ℝ) (ℓ : Fin 4) : ℂ :=
  match ℓ with
  | 0 => Complex.exp (Complex.I * ((θ 0 + θ 1 + θ 2 : ℝ) : ℂ)) - 1
  | 1 => Complex.exp (Complex.I * ((θ 0 + θ 1 - θ 2 : ℝ) : ℂ)) - 1
  | 2 => Complex.exp (Complex.I * ((θ 0 - θ 1 + θ 2 : ℝ) : ℂ)) - 1
  | 3 => Complex.exp (Complex.I * ((θ 0 - θ 1 - θ 2 : ℝ) : ℂ)) - 1

lemma bodyDiagSymbol_def (θ : Fin 3 → ℝ) (ℓ : Fin 4) :
    bodyDiagSymbol θ ℓ =
      match ℓ with
      | 0 => Complex.exp (Complex.I * ((θ 0 + θ 1 + θ 2 : ℝ) : ℂ)) - 1
      | 1 => Complex.exp (Complex.I * ((θ 0 + θ 1 - θ 2 : ℝ) : ℂ)) - 1
      | 2 => Complex.exp (Complex.I * ((θ 0 - θ 1 + θ 2 : ℝ) : ℂ)) - 1
      | 3 => Complex.exp (Complex.I * ((θ 0 - θ 1 - θ 2 : ℝ) : ℂ)) - 1 := by
  rfl

/-- Fourier symbol `δ_s(θ)` of the reconstructed lattice-coordinate derivative `D̃_s`
at phase `θ = (h₁ ξ₁, h₂ ξ₂, h₃ ξ₃)`. -/
noncomputable def reconSymbol (h θ : Fin 3 → ℝ) (s : Fin 3) : ℂ :=
  let d := bodyDiagSymbol θ
  ((1 / (4 * h s) : ℝ) : ℂ) *
    match s with
    | 0 => d 0 + d 1 + d 2 + d 3
    | 1 => d 0 + d 1 - d 2 - d 3
    | 2 => d 0 - d 1 + d 2 - d 3

lemma reconSymbol_def (h θ : Fin 3 → ℝ) (s : Fin 3) :
    reconSymbol h θ s =
      ((1 / (4 * h s) : ℝ) : ℂ) *
        match s with
        | 0 => bodyDiagSymbol θ 0 + bodyDiagSymbol θ 1 +
            bodyDiagSymbol θ 2 + bodyDiagSymbol θ 3
        | 1 => bodyDiagSymbol θ 0 + bodyDiagSymbol θ 1 -
            bodyDiagSymbol θ 2 - bodyDiagSymbol θ 3
        | 2 => bodyDiagSymbol θ 0 - bodyDiagSymbol θ 1 +
            bodyDiagSymbol θ 2 - bodyDiagSymbol θ 3 := by
  rfl

private lemma exp_add_exp_neg_eq_two_cos (t : ℝ) :
    Complex.exp (Complex.I * t) + Complex.exp (-(Complex.I * t)) =
      2 * (Real.cos t : ℂ) := by
  rw [Complex.ofReal_cos, Complex.cos]
  simp only [mul_comm _ Complex.I]
  ring

private lemma exp_sub_exp_neg_eq_two_I_sin (t : ℝ) :
    Complex.exp (Complex.I * t) - Complex.exp (-(Complex.I * t)) =
      2 * Complex.I * (Real.sin t : ℂ) := by
  rw [Complex.ofReal_sin, Complex.sin]
  simp only [mul_comm _ Complex.I]
  field_simp
  rw [Complex.I_sq]
  ring

/-- Closed trigonometric formula for `δ₀(θ)`. -/
theorem reconSymbol_zero (h θ : Fin 3 → ℝ) :
    reconSymbol h θ 0 =
      (Complex.exp (Complex.I * θ 0) * ((Real.cos (θ 1) * Real.cos (θ 2) : ℝ) : ℂ) - 1) /
        (h 0 : ℂ) := by
  rw [reconSymbol_def]
  simp only [bodyDiagSymbol_def]
  have hexp :
      (Complex.exp (Complex.I * ((θ 0 + θ 1 + θ 2 : ℝ) : ℂ)) - 1) +
        (Complex.exp (Complex.I * ((θ 0 + θ 1 - θ 2 : ℝ) : ℂ)) - 1) +
        (Complex.exp (Complex.I * ((θ 0 - θ 1 + θ 2 : ℝ) : ℂ)) - 1) +
        (Complex.exp (Complex.I * ((θ 0 - θ 1 - θ 2 : ℝ) : ℂ)) - 1) =
        Complex.exp (Complex.I * θ 0) *
          (Complex.exp (Complex.I * θ 1) + Complex.exp (-(Complex.I * θ 1))) *
          (Complex.exp (Complex.I * θ 2) + Complex.exp (-(Complex.I * θ 2))) - 4 := by
    simp only [Complex.ofReal_add, Complex.ofReal_sub, mul_add, mul_sub, Complex.exp_add,
      Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg]
    ring
  rw [hexp, exp_add_exp_neg_eq_two_cos, exp_add_exp_neg_eq_two_cos]
  push_cast
  ring

/-- Closed trigonometric formula for `δ₁(θ)`. -/
theorem reconSymbol_one (h θ : Fin 3 → ℝ) :
    reconSymbol h θ 1 =
      (Complex.I * Complex.exp (Complex.I * θ 0) *
        ((Real.sin (θ 1) * Real.cos (θ 2) : ℝ) : ℂ)) / (h 1 : ℂ) := by
  rw [reconSymbol_def]
  simp only [bodyDiagSymbol_def]
  have hexp :
      (Complex.exp (Complex.I * ((θ 0 + θ 1 + θ 2 : ℝ) : ℂ)) - 1) +
        (Complex.exp (Complex.I * ((θ 0 + θ 1 - θ 2 : ℝ) : ℂ)) - 1) -
        (Complex.exp (Complex.I * ((θ 0 - θ 1 + θ 2 : ℝ) : ℂ)) - 1) -
        (Complex.exp (Complex.I * ((θ 0 - θ 1 - θ 2 : ℝ) : ℂ)) - 1) =
        Complex.exp (Complex.I * θ 0) *
          (Complex.exp (Complex.I * θ 1) - Complex.exp (-(Complex.I * θ 1))) *
          (Complex.exp (Complex.I * θ 2) + Complex.exp (-(Complex.I * θ 2))) := by
    simp only [Complex.ofReal_add, Complex.ofReal_sub, mul_add, mul_sub, Complex.exp_add,
      Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg]
    ring
  rw [hexp, exp_sub_exp_neg_eq_two_I_sin, exp_add_exp_neg_eq_two_cos]
  push_cast
  ring

/-- Closed trigonometric formula for `δ₂(θ)`. -/
theorem reconSymbol_two (h θ : Fin 3 → ℝ) :
    reconSymbol h θ 2 =
      (Complex.I * Complex.exp (Complex.I * θ 0) *
        ((Real.cos (θ 1) * Real.sin (θ 2) : ℝ) : ℂ)) / (h 2 : ℂ) := by
  rw [reconSymbol_def]
  simp only [bodyDiagSymbol_def]
  have hexp :
      (Complex.exp (Complex.I * ((θ 0 + θ 1 + θ 2 : ℝ) : ℂ)) - 1) -
        (Complex.exp (Complex.I * ((θ 0 + θ 1 - θ 2 : ℝ) : ℂ)) - 1) +
        (Complex.exp (Complex.I * ((θ 0 - θ 1 + θ 2 : ℝ) : ℂ)) - 1) -
        (Complex.exp (Complex.I * ((θ 0 - θ 1 - θ 2 : ℝ) : ℂ)) - 1) =
        Complex.exp (Complex.I * θ 0) *
          (Complex.exp (Complex.I * θ 1) + Complex.exp (-(Complex.I * θ 1))) *
          (Complex.exp (Complex.I * θ 2) - Complex.exp (-(Complex.I * θ 2))) := by
    simp only [Complex.ofReal_add, Complex.ofReal_sub, mul_add, mul_sub, Complex.exp_add,
      Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg]
    ring
  rw [hexp, exp_add_exp_neg_eq_two_cos, exp_sub_exp_neg_eq_two_I_sin]
  push_cast
  ring

private lemma hasDerivAt_I_mul_ofReal (u : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Complex.I * (τ : ℂ)) Complex.I u := by
  simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt).const_mul Complex.I

private lemma norm_exp_I_sub_one_le (u : ℝ) :
    ‖Complex.exp (Complex.I * (u : ℂ)) - 1‖ ≤ |u| := by
  have hderiv : ∀ s : ℝ,
      HasDerivAt (fun τ : ℝ ↦ Complex.exp (Complex.I * (τ : ℂ)) - 1)
        (Complex.I * Complex.exp (Complex.I * (s : ℂ))) s := fun s ↦ by
    simpa [mul_comm] using
      ((Complex.hasDerivAt_exp _).comp s (hasDerivAt_I_mul_ofReal s)).sub_const 1
  have hcongr : ∀ s, deriv (fun τ : ℝ ↦ Complex.exp (Complex.I * (τ : ℂ)) - 1) s =
      Complex.I * Complex.exp (Complex.I * (s : ℂ)) := fun s ↦ (hderiv s).deriv
  have hint : IntervalIntegrable
      (deriv (fun τ : ℝ ↦ Complex.exp (Complex.I * (τ : ℂ)) - 1)) MeasureTheory.volume 0 u := by
    rw [funext hcongr]
    exact (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 u
  have hftc := intervalIntegral.integral_deriv_eq_sub
    (fun s _ ↦ (hderiv s).differentiableAt) hint
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, sub_zero] at hftc
  rw [← hftc]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ)) fun s _ ↦ ?_).trans
    (by simp)
  rw [hcongr, norm_mul, Complex.norm_I, one_mul, mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_I_sub_one_sub_I_le_nonneg {t : ℝ} (ht : 0 ≤ t) :
    ‖Complex.exp (Complex.I * (t : ℂ)) - 1 - Complex.I * (t : ℂ)‖ ≤ t ^ 2 := by
  have hderiv : ∀ u : ℝ,
      HasDerivAt (fun τ : ℝ ↦ Complex.exp (Complex.I * (τ : ℂ)) - 1 - Complex.I * (τ : ℂ))
        (Complex.I * (Complex.exp (Complex.I * (u : ℂ)) - 1)) u := fun u ↦ by
    have h1 := ((Complex.hasDerivAt_exp _).comp u (hasDerivAt_I_mul_ofReal u)).sub_const 1
    exact (h1.fun_sub (hasDerivAt_I_mul_ofReal u)).congr_deriv (by ring)
  have hcongr : ∀ u,
      deriv (fun τ : ℝ ↦ Complex.exp (Complex.I * (τ : ℂ)) - 1 - Complex.I * (τ : ℂ)) u =
        Complex.I * (Complex.exp (Complex.I * (u : ℂ)) - 1) := fun u ↦ (hderiv u).deriv
  have hint : IntervalIntegrable
      (deriv (fun τ : ℝ ↦ Complex.exp (Complex.I * (τ : ℂ)) - 1 - Complex.I * (τ : ℂ)))
      MeasureTheory.volume 0 t := by
    rw [funext hcongr]
    exact (continuous_const.mul ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).sub continuous_const)).intervalIntegrable
      0 t
  have hftc := intervalIntegral.integral_deriv_eq_sub
    (fun u _ ↦ (hderiv u).differentiableAt) hint
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, sub_zero] at hftc
  rw [← hftc]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := t) fun u hu ↦ ?_).trans
    (by simp [abs_of_nonneg ht, sq])
  rw [Set.uIoc_of_le ht] at hu
  rw [hcongr, norm_mul, Complex.norm_I, one_mul]
  exact (norm_exp_I_sub_one_le u).trans (by rw [abs_of_pos hu.1]; exact hu.2)

private lemma norm_exp_I_sub_one_sub_I_le (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ)) - 1 - Complex.I * (t : ℂ)‖ ≤ t ^ 2 := by
  by_cases ht : 0 ≤ t
  · exact norm_exp_I_sub_one_sub_I_le_nonneg ht
  · have hstar :
        star (Complex.exp (Complex.I * (t : ℂ)) - 1 - Complex.I * (t : ℂ)) =
          Complex.exp (Complex.I * ((-t : ℝ) : ℂ)) - 1 - Complex.I * ((-t : ℝ) : ℂ) := by
      simp only [star_sub, star_one, star_mul, Complex.star_def, ← Complex.exp_conj,
        map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
      ring_nf
    calc
      ‖Complex.exp (Complex.I * (t : ℂ)) - 1 - Complex.I * (t : ℂ)‖
          = ‖star (Complex.exp (Complex.I * (t : ℂ)) - 1 - Complex.I * (t : ℂ))‖ :=
            (norm_star _).symm
      _ = ‖Complex.exp (Complex.I * ((-t : ℝ) : ℂ)) - 1 - Complex.I * ((-t : ℝ) : ℂ)‖ := by
            rw [hstar]
      _ ≤ (-t) ^ 2 := norm_exp_I_sub_one_sub_I_le_nonneg (by linarith)
      _ = t ^ 2 := by ring

/-- First-order consistency bound `‖δ_s(θ) - i ξ_s‖ ≤ (1 / c₀) * hmax * ∑ j, ξ_j²` under
uniform mesh quasi-uniformity `c₀ * hmax ≤ h_j ≤ hmax`. -/
theorem norm_reconSymbol_sub_I_mul_le {c₀ hmax : ℝ} (hc₀ : 0 < c₀) (hhmax : 0 < hmax)
    {h ξ : Fin 3 → ℝ} (hh : ∀ j, c₀ * hmax ≤ h j ∧ h j ≤ hmax) (s : Fin 3) :
    ‖reconSymbol h (fun j ↦ h j * ξ j) s - Complex.I * (ξ s : ℂ)‖ ≤
      (1 / c₀) * hmax * (∑ j : Fin 3, ξ j ^ 2) := by
  let θ : Fin 3 → ℝ := fun j ↦ h j * ξ j
  let t0 : ℝ := θ 0 + θ 1 + θ 2
  let t1 : ℝ := θ 0 + θ 1 - θ 2
  let t2 : ℝ := θ 0 - θ 1 + θ 2
  let t3 : ℝ := θ 0 - θ 1 - θ 2
  let R : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (t : ℂ)) - 1 - Complex.I * (t : ℂ)
  have hhs_pos : 0 < h s := lt_of_lt_of_le (mul_pos hc₀ hhmax) (hh s).1
  have hrem_eq : ∀ s' : Fin 3,
      reconSymbol h θ s' - Complex.I * (ξ s' : ℂ) =
        ((1 / (4 * h s') : ℝ) : ℂ) *
          match s' with
          | 0 => R t0 + R t1 + R t2 + R t3
          | 1 => R t0 + R t1 - R t2 - R t3
          | 2 => R t0 - R t1 + R t2 - R t3 := by
    intro s'
    rcases s' with ⟨_ | _ | _ | k, hk⟩
    · change reconSymbol h θ 0 - Complex.I * (ξ 0 : ℂ) =
        ((1 / (4 * h 0) : ℝ) : ℂ) * (R t0 + R t1 + R t2 + R t3)
      have hh0 : (h 0 : ℂ) ≠ 0 :=
        (Complex.ofReal_ne_zero).mpr (lt_of_lt_of_le (mul_pos hc₀ hhmax) (hh 0).1).ne'
      rw [reconSymbol_def]
      simp only [bodyDiagSymbol_def, R, t0, t1, t2, t3, θ, Complex.ofReal_add,
        Complex.ofReal_sub, Complex.ofReal_mul]
      push_cast
      field_simp [hh0]
      ring
    · change reconSymbol h θ 1 - Complex.I * (ξ 1 : ℂ) =
        ((1 / (4 * h 1) : ℝ) : ℂ) * (R t0 + R t1 - R t2 - R t3)
      have hh1 : (h 1 : ℂ) ≠ 0 :=
        (Complex.ofReal_ne_zero).mpr (lt_of_lt_of_le (mul_pos hc₀ hhmax) (hh 1).1).ne'
      rw [reconSymbol_def]
      simp only [bodyDiagSymbol_def, R, t0, t1, t2, t3, θ, Complex.ofReal_add,
        Complex.ofReal_sub, Complex.ofReal_mul]
      push_cast
      field_simp [hh1]
      ring
    · change reconSymbol h θ 2 - Complex.I * (ξ 2 : ℂ) =
        ((1 / (4 * h 2) : ℝ) : ℂ) * (R t0 - R t1 + R t2 - R t3)
      have hh2 : (h 2 : ℂ) ≠ 0 :=
        (Complex.ofReal_ne_zero).mpr (lt_of_lt_of_le (mul_pos hc₀ hhmax) (hh 2).1).ne'
      rw [reconSymbol_def]
      simp only [bodyDiagSymbol_def, R, t0, t1, t2, t3, θ, Complex.ofReal_add,
        Complex.ofReal_sub, Complex.ofReal_mul]
      push_cast
      field_simp [hh2]
      ring
    · omega
  have htri : ‖reconSymbol h θ s - Complex.I * (ξ s : ℂ)‖ ≤
      (1 / (4 * h s)) * (‖R t0‖ + ‖R t1‖ + ‖R t2‖ + ‖R t3‖) := by
    rw [hrem_eq s, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    fin_cases s
    · exact (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    · exact (norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    · exact (norm_sub_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
  have hsum_sq : ‖R t0‖ + ‖R t1‖ + ‖R t2‖ + ‖R t3‖ ≤
      4 * (θ 0 ^ 2 + θ 1 ^ 2 + θ 2 ^ 2) := by
    calc
      ‖R t0‖ + ‖R t1‖ + ‖R t2‖ + ‖R t3‖
          ≤ t0 ^ 2 + t1 ^ 2 + t2 ^ 2 + t3 ^ 2 := by
            gcongr <;> exact norm_exp_I_sub_one_sub_I_le _
      _ = 4 * (θ 0 ^ 2 + θ 1 ^ 2 + θ 2 ^ 2) := by simp only [t0, t1, t2, t3]; ring
  have hθj : ∀ j : Fin 3, θ j ^ 2 ≤ hmax ^ 2 * ξ j ^ 2 := fun j ↦ by
    dsimp only [θ]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (lt_of_lt_of_le (mul_pos hc₀ hhmax) (hh j).1).le (hh j).2 2)
      (sq_nonneg _)
  have hθ_le : θ 0 ^ 2 + θ 1 ^ 2 + θ 2 ^ 2 ≤ hmax ^ 2 * ∑ j : Fin 3, ξ j ^ 2 := by
    rw [Fin.sum_univ_three]
    linarith [hθj 0, hθj 1, hθj 2]
  have hinv_le : 1 / h s ≤ 1 / (c₀ * hmax) :=
    one_div_le_one_div_of_le (mul_pos hc₀ hhmax) (hh s).1
  calc
    ‖reconSymbol h θ s - Complex.I * (ξ s : ℂ)‖
        ≤ (1 / (4 * h s)) * (‖R t0‖ + ‖R t1‖ + ‖R t2‖ + ‖R t3‖) := htri
    _ ≤ (1 / (4 * h s)) * (4 * (θ 0 ^ 2 + θ 1 ^ 2 + θ 2 ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_sq (by positivity)
    _ = (1 / h s) * (θ 0 ^ 2 + θ 1 ^ 2 + θ 2 ^ 2) := by
          have : h s ≠ 0 := hhs_pos.ne'
          field_simp
    _ ≤ (1 / (c₀ * hmax)) * (hmax ^ 2 * ∑ j : Fin 3, ξ j ^ 2) :=
          mul_le_mul hinv_le hθ_le (by positivity) (by positivity)
    _ = (1 / c₀) * hmax * ∑ j : Fin 3, ξ j ^ 2 := by
          have hc₀_ne : c₀ ≠ 0 := hc₀.ne'
          have hhmax_ne : hmax ≠ 0 := hhmax.ne'
          field_simp

end SymbolConsistency

end Papers.arxiv_2606_03599
