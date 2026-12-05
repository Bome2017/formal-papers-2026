module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Ulanovskii, Ilya Zlotnikov,
   "Periodic Non-uniqueness Sets for Shift-invariant Spaces and Parity-Based Obstructions to the
   Frame Property for Gabor Systems", arXiv:2606.31450, https://arxiv.org/abs/2606.31450v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Papers.arxiv_2606_31450.SingleGenerator
public import Papers.arxiv_2606_31450.MultiGenerator

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Decay

/-!
# Sharpness of the Gröchenig–Lyubarskii Frame Region for Gaussian-Weighted Polynomials

Formalizes Corollary 3.7 (`\label{cor:sharp_hermite}`, `arxiv.tex:323-355`) of Alexander Ulanovskii
and Ilya Zlotnikov, *"Periodic Non-uniqueness Sets for Shift-invariant Spaces and Parity-Based
Obstructions to the Frame Property for Gabor Systems"* (`arXiv:2606.31450v1`), under standard Lean
axioms.

## Main declarations

- Gaussian-weighted monomials and polynomial windows (`Papers.arxiv_2606_31450`):
  `gaussianMonomial`, `gaussianPolyWindow`, `isContWiener_gaussianMonomial`,
  `fourier_gaussianMonomial_zero`, `exists_fourier_poly_gaussianMonomial`,
  `areMutuallyIndependent_gaussianMonomials`.
- Corollary 3.7 (`\label{cor:sharp_hermite}`, `arxiv.tex:323-355`) for all `N : ℕ`:
  `cor_sharp_hermite`.
- Concrete non-vacuity witnesses for `N = 0, 1, 2, 3`:
  `witness_cor_sharp_hermite_zero`, `witness_cor_sharp_hermite_one`,
  `witness_cor_sharp_hermite_two`, `witness_cor_sharp_hermite_three`.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace

namespace Papers.arxiv_2606_31450

/-! ### 1. Gaussian-weighted monomials, Wiener membership, and Fourier transforms -/

/-- The Gaussian-weighted monomial `x ↦ x ^ d * exp (-a * x ^ 2)`. -/
def gaussianMonomial (a : ℝ) (d : ℕ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ d * Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)

/-- Definitional equation for `gaussianMonomial`. -/
theorem gaussianMonomial_def (a : ℝ) (d : ℕ) :
    gaussianMonomial a d = fun x : ℝ ↦ (x : ℂ) ^ d * Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2) := by
  rfl

/-- Evaluation formula for `gaussianMonomial`. -/
@[simp, grind =]
theorem gaussianMonomial_apply (a : ℝ) (d : ℕ) (x : ℝ) :
    gaussianMonomial a d x = (x : ℂ) ^ d * Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2) := by rfl

/-- The Gaussian-weighted polynomial window `x ↦ p(x) * exp (-a * x ^ 2)`. -/
def gaussianPolyWindow (a : ℝ) (p : Polynomial ℂ) (x : ℝ) : ℂ :=
  p.eval (x : ℂ) * Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)

/-- Definitional equation for `gaussianPolyWindow`. -/
theorem gaussianPolyWindow_def (a : ℝ) (p : Polynomial ℂ) :
    gaussianPolyWindow a p =
      fun x : ℝ ↦ p.eval (x : ℂ) * Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2) := by rfl

/-- Evaluation formula for `gaussianPolyWindow`. -/
@[simp, grind =]
theorem gaussianPolyWindow_apply (a : ℝ) (p : Polynomial ℂ) (x : ℝ) :
    gaussianPolyWindow a p x = p.eval (x : ℂ) * Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2) := by rfl

/-- Parity of `gaussianMonomial`: even for even `d`. -/
theorem even_gaussianMonomial (a : ℝ) {d : ℕ} (hd : Even d) :
    Function.Even (gaussianMonomial a d) := fun x ↦ by
  simp only [gaussianMonomial_apply, Complex.ofReal_neg, hd.neg_pow, neg_sq]

/-- Parity of `gaussianMonomial`: odd for odd `d`. -/
theorem odd_gaussianMonomial (a : ℝ) {d : ℕ} (hd : Odd d) :
    Function.Odd (gaussianMonomial a d) := fun x ↦ by
  simp only [gaussianMonomial_apply, Complex.ofReal_neg, hd.neg_pow, neg_sq, neg_mul]

/-- Every Gaussian-weighted monomial `x ^ d * exp (-a * x ^ 2)` (`a > 0`) belongs to `W₀`. -/
theorem isContWiener_gaussianMonomial {a : ℝ} (ha : 0 < a) (d : ℕ) :
    Gabor.IsContWiener (gaussianMonomial a d) := by
  have hcont : Continuous (gaussianMonomial a d) := by
    rw [gaussianMonomial_def]
    exact (Complex.continuous_ofReal.pow d).mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.pow 2)))
  set c : ℝ := a / 2
  have hc : 0 < c := by positivity
  let C : ℝ := (1 + (Nat.factorial d : ℝ) / c ^ d) * Real.exp (1 / (4 * c))
  refine Gabor.isContWiener_iff.mpr ⟨hcont, Gabor.memWienerShiftSpace_of_exp_decay
    hcont.aestronglyMeasurable one_pos (C := C) (by positivity) fun x ↦ ?_⟩
  rw [gaussianMonomial_apply, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    show -(a : ℂ) * (x : ℂ) ^ 2 = ((-(a * x ^ 2) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), neg_one_mul]
  have hsplit : Real.exp (-(a * x ^ 2)) = Real.exp (-(c * x ^ 2)) * Real.exp (-(c * x ^ 2)) := by
    rw [← Real.exp_add]; congr 1; simp only [c]; ring
  have h1 : |x| ^ d ≤ (1 + (Nat.factorial d : ℝ) / c ^ d) * Real.exp (c * x ^ 2) := by
    have hpow_le : |x| ^ d ≤ 1 + (x ^ 2) ^ d := by
      by_cases hx1 : |x| ≤ 1
      · linarith [pow_le_one₀ (abs_nonneg x) hx1 (n := d), pow_nonneg (sq_nonneg x) d]
      · push Not at hx1
        have hsq : |x| ≤ x ^ 2 := by nlinarith [sq_abs x]
        linarith [pow_le_pow_left₀ (abs_nonneg x) hsq d]
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp (c * x ^ 2) := Real.one_le_exp (by positivity)
    have hfact := Real.pow_div_factorial_le_exp (c * x ^ 2) (by positivity) d
    have hcd_pos : (0 : ℝ) < c ^ d := pow_pos hc d
    have hfact' : (x ^ 2) ^ d ≤ ((Nat.factorial d : ℝ) / c ^ d) * Real.exp (c * x ^ 2) := by
      rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos d))] at hfact
      rw [div_mul_eq_mul_div, le_div_iff₀ hcd_pos]
      linarith
    nlinarith [Real.exp_pos (c * x ^ 2)]
  have h2 : |x| ^ d * Real.exp (-(c * x ^ 2)) ≤ 1 + (Nat.factorial d : ℝ) / c ^ d := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact h1
  have h3 : Real.exp (-(c * x ^ 2)) ≤ Real.exp (1 / (4 * c)) * Real.exp (-|x|) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h4c : 0 < 4 * c := by positivity
    have hsq : 0 ≤ (2 * c * |x| - 1) ^ 2 := sq_nonneg _
    have hexp : 4 * c * (c * x ^ 2 - |x| + 1 / (4 * c)) = (2 * c * |x| - 1) ^ 2 := by
      rw [← sq_abs x]; field_simp [hc.ne']; ring
    have hnonneg : 0 ≤ c * x ^ 2 - |x| + 1 / (4 * c) :=
      nonneg_of_mul_nonneg_right (by linarith) h4c
    linarith
  rw [hsplit, ← mul_assoc]
  calc |x| ^ d * Real.exp (-(c * x ^ 2)) * Real.exp (-(c * x ^ 2))
      ≤ (1 + (Nat.factorial d : ℝ) / c ^ d) * (Real.exp (1 / (4 * c)) * Real.exp (-|x|)) :=
        mul_le_mul h2 h3 (Real.exp_nonneg _) (by positivity)
    _ = C * Real.exp (-|x|) := by simp only [C]; ring

private lemma fourier_const_mul (z : ℂ) (f : ℝ → ℂ) (η : ℝ) :
    𝓕 (fun x : ℝ ↦ z * f x) η = z * 𝓕 f η := by
  simp only [Real.fourier_eq]; rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x ↦ by
    change (Real.fourierChar (-⟪x, η⟫_ℝ) : ℂ) * (z * f x) =
      z * ((Real.fourierChar (-⟪x, η⟫_ℝ) : ℂ) * f x); ring)

private lemma poly_eval_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (z : ℂ) :
    (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z :=
  map_sum (Polynomial.evalRingHom z) f s

private lemma poly_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (Polynomial.lcoeff ℂ n) f s

/-- Fourier transform of the unnormalized Gaussian `x ↦ exp (-a * x ^ 2)` (`a > 0`). -/
theorem fourier_gaussianMonomial_zero {a : ℝ} (ha : 0 < a) (η : ℝ) :
    𝓕 (gaussianMonomial a 0) η =
      ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) *
        Complex.exp (-((Real.pi ^ 2 / a : ℝ) : ℂ) * (η : ℂ) ^ 2) := by
  set s : ℝ := Real.sqrt (a / Real.pi)
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos ha Real.pi_pos)
  set c2 : ℂ := (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)
  have hc2 : c2 ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos zero_lt_two _).ne'
  have hrel : (fun x : ℝ ↦ Gabor.gaussianWindow (s * x)) =
      fun x : ℝ ↦ c2 * gaussianMonomial a 0 x := by
    funext x
    rw [Gabor.gaussianWindow_apply, gaussianMonomial_apply, pow_zero, one_mul]
    congr 2
    have hs2 : s ^ 2 = a / Real.pi := Real.sq_sqrt (div_nonneg ha.le Real.pi_pos.le)
    have hreal : Real.pi * (s * x) ^ 2 = a * x ^ 2 := by
      rw [mul_pow, hs2]; field_simp [Real.pi_ne_zero]
    rw [hreal]; push_cast; ring
  have hft := TauCeti.fourier_comp_smul Gabor.gaussianWindow s η
  simp only [smul_eq_mul, Module.finrank_self, pow_one, abs_of_pos hs, Complex.real_smul,
    Complex.ofReal_inv, inv_mul_eq_div] at hft
  rw [hrel, fourier_const_mul, Gabor.fourier_gaussianWindow, Gabor.gaussianWindow_apply] at hft
  have hsinv : (s : ℝ)⁻¹ = Real.sqrt (Real.pi / a) := by
    simp only [s, ← Real.sqrt_inv, inv_div]
  have hexp_eq :
      -((Real.pi * (η / s) ^ 2 : ℝ) : ℂ) = -((Real.pi ^ 2 / a : ℝ) : ℂ) * (η : ℂ) ^ 2 := by
    have hs2 : s ^ 2 = a / Real.pi := Real.sq_sqrt (div_nonneg ha.le Real.pi_pos.le)
    have hreal : Real.pi * (η / s) ^ 2 = (Real.pi ^ 2 / a) * η ^ 2 := by
      rw [div_pow, hs2]; field_simp [ha.ne', Real.pi_ne_zero]
    rw [hreal]; push_cast; ring
  rw [hexp_eq] at hft
  have hft' : c2 * 𝓕 (gaussianMonomial a 0) η =
      c2 * (((Real.sqrt (Real.pi / a) : ℝ) : ℂ) *
        Complex.exp (-((Real.pi ^ 2 / a : ℝ) : ℂ) * (η : ℂ) ^ 2)) := by
    rw [hft, ← hsinv]
    simp only [c2, Complex.ofReal_inv]
    ring
  exact mul_left_cancel₀ hc2 hft'

private lemma hasDerivAt_gaussianMonomial_zero (a : ℝ) (x : ℝ) :
    HasDerivAt (gaussianMonomial a 0) ((-2 * (a : ℂ)) * gaussianMonomial a 1 x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -(a : ℂ) * (t : ℂ) ^ 2)
      (-2 * (a : ℂ) * (x : ℂ)) x :=
    (((Complex.ofRealCLM.hasDerivAt (x := x)).pow 2).const_mul (-(a : ℂ))).congr_deriv
      (by simp only [Complex.ofRealCLM_apply]; push_cast; ring)
  have h2 := h1.cexp
  have hfun : (fun t : ℝ ↦ Complex.exp (-(a : ℂ) * (t : ℂ) ^ 2)) = gaussianMonomial a 0 :=
    funext fun t ↦ by simp [gaussianMonomial_apply]
  rw [hfun] at h2
  exact h2.congr_deriv (by simp [gaussianMonomial_apply]; ring)

private lemma hasDerivAt_gaussianMonomial_succ (a : ℝ) (d : ℕ) (x : ℝ) :
    HasDerivAt (gaussianMonomial a (d + 1))
      ((((d : ℂ) + 1) * gaussianMonomial a d x) -
        (2 * (a : ℂ)) * gaussianMonomial a (d + 2) x) x := by
  have hp : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (d + 1)) (((d + 1 : ℕ) : ℂ) * (x : ℂ) ^ d) x :=
    ((Complex.ofRealCLM.hasDerivAt (x := x)).pow (d + 1)).congr_deriv (by simp)
  have he : HasDerivAt (fun t : ℝ ↦ Complex.exp (-(a : ℂ) * (t : ℂ) ^ 2))
      ((-2 * (a : ℂ) * (x : ℂ)) * Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)) x := by
    have h := hasDerivAt_gaussianMonomial_zero a x
    rw [show gaussianMonomial a 0 = fun t : ℝ ↦ Complex.exp (-(a : ℂ) * (t : ℂ) ^ 2) from
      funext fun t ↦ by simp [gaussianMonomial_apply]] at h
    exact h.congr_deriv (by simp [gaussianMonomial_apply]; ring)
  exact (hp.mul he).congr_deriv (by simp only [gaussianMonomial_apply]; push_cast; ring)

/-- For every `a > 0` and `d : ℕ`, the Fourier transform of `x ^ d * exp (-a * x ^ 2)` is
`Q(η) * exp (-π² / a * η²)` for a nonzero polynomial `Q : Polynomial ℂ` of exact degree `d`. -/
theorem exists_fourier_poly_gaussianMonomial {a : ℝ} (ha : 0 < a) (d : ℕ) :
    ∃ Q : Polynomial ℂ, Q ≠ 0 ∧ Q.natDegree = d ∧
      ∀ η : ℝ, 𝓕 (gaussianMonomial a d) η =
        Q.eval (η : ℂ) * Complex.exp (-((Real.pi ^ 2 / a : ℝ) : ℂ) * (η : ℂ) ^ 2) := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have h2aC : (2 * (a : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero haC
  have hpiI : -((Real.pi : ℂ) * Complex.I / (a : ℂ)) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      Complex.I_ne_zero) haC)
  induction d using Nat.strongRecOn with
  | ind d ih =>
    match d with
    | 0 =>
      refine ⟨Polynomial.C ((Real.sqrt (Real.pi / a) : ℝ) : ℂ), ?_,
        Polynomial.natDegree_C _, fun η ↦ ?_⟩
      · exact Polynomial.C_ne_zero.mpr
          (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos Real.pi_pos ha)).ne')
      · simp [Polynomial.eval_C, fourier_gaussianMonomial_zero ha η]
    | 1 =>
      obtain ⟨Q₀, hQ₀_ne, hQ₀_deg, hQ₀_eq⟩ := ih 0 (by omega)
      have hfd_val : ∀ x : ℝ, fderiv ℝ (gaussianMonomial a 0) x 1 =
          (-2 * (a : ℂ)) * gaussianMonomial a 1 x := fun x ↦ by
        rw [(hasDerivAt_gaussianMonomial_zero a x).hasFDerivAt.fderiv]; simp
      have hdiff : Differentiable ℝ (gaussianMonomial a 0) :=
        fun x ↦ (hasDerivAt_gaussianMonomial_zero a x).differentiableAt
      have hint_fd : Integrable (fderiv ℝ (gaussianMonomial a 0)) volume := by
        have hint1 : Integrable (fun x : ℝ ↦ (-2 * (a : ℂ)) * gaussianMonomial a 1 x) volume :=
          ((isContWiener_gaussianMonomial ha 1).memWienerShiftSpace.integrable).const_mul _
        have heq : fderiv ℝ (gaussianMonomial a 0) =
            fun x ↦ (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
              ((-2 * (a : ℂ)) * gaussianMonomial a 1 x)) := by
          funext x; ext; simp [hfd_val x]
        rw [heq]
        exact (ContinuousLinearMap.smulRightL ℝ ℝ ℂ (1 : ℝ →L[ℝ] ℝ)).integrable_comp hint1
      have hrec : ∀ η : ℝ, 𝓕 (gaussianMonomial a 1) η =
          (-((Real.pi : ℂ) * Complex.I / (a : ℂ)) * (η : ℂ)) * 𝓕 (gaussianMonomial a 0) η :=
        fun η ↦ by
          have hft := TauCeti.fourier_fderiv_apply
            (isContWiener_gaussianMonomial ha 0).memWienerShiftSpace.integrable hdiff hint_fd 1 η
          simp only [hfd_val, RCLike.inner_apply, conj_trivial, one_mul, smul_eq_mul] at hft
          rw [fourier_const_mul] at hft
          exact mul_left_cancel₀ (neg_ne_zero.mpr h2aC)
            (by rw [show -(2 * (a : ℂ)) = -2 * (a : ℂ) by ring, hft]; field_simp [haC])
      let Q₁ : Polynomial ℂ :=
        Polynomial.C (-((Real.pi : ℂ) * Complex.I / (a : ℂ))) * Polynomial.X * Q₀
      have hCX_ne : Polynomial.C (-((Real.pi : ℂ) * Complex.I / (a : ℂ))) * Polynomial.X ≠ 0 :=
        mul_ne_zero (Polynomial.C_ne_zero.mpr hpiI) Polynomial.X_ne_zero
      have hQ₁_ne : Q₁ ≠ 0 := mul_ne_zero hCX_ne hQ₀_ne
      have hQ₁_deg : Q₁.natDegree = 1 := by
        dsimp only [Q₁]
        rw [Polynomial.natDegree_mul hCX_ne hQ₀_ne,
          Polynomial.natDegree_C_mul_X _ hpiI, hQ₀_deg]
      refine ⟨Q₁, hQ₁_ne, hQ₁_deg, fun η ↦ ?_⟩
      rw [hrec η, hQ₀_eq η]
      simp only [Q₁, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      ring
    | d + 2 =>
      obtain ⟨Qd, hQd_ne, hQd_deg, hQd_eq⟩ := ih d (by omega)
      obtain ⟨Qd1, hQd1_ne, hQd1_deg, hQd1_eq⟩ := ih (d + 1) (by omega)
      have hfd_val : ∀ x : ℝ, fderiv ℝ (gaussianMonomial a (d + 1)) x 1 =
          (((d : ℂ) + 1) * gaussianMonomial a d x) -
            (2 * (a : ℂ)) * gaussianMonomial a (d + 2) x := fun x ↦ by
        rw [(hasDerivAt_gaussianMonomial_succ a d x).hasFDerivAt.fderiv]; simp
      have hdiff : Differentiable ℝ (gaussianMonomial a (d + 1)) :=
        fun x ↦ (hasDerivAt_gaussianMonomial_succ a d x).differentiableAt
      have hint_d : Integrable (fun x : ℝ ↦ ((d : ℂ) + 1) * gaussianMonomial a d x) volume :=
        ((isContWiener_gaussianMonomial ha d).memWienerShiftSpace.integrable).const_mul _
      have hint_d2 : Integrable (fun x : ℝ ↦ (2 * (a : ℂ)) * gaussianMonomial a (d + 2) x) volume :=
        ((isContWiener_gaussianMonomial ha (d + 2)).memWienerShiftSpace.integrable).const_mul _
      have hint_fd : Integrable (fderiv ℝ (gaussianMonomial a (d + 1))) volume := by
        have heq : fderiv ℝ (gaussianMonomial a (d + 1)) =
            fun x ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
              ((((d : ℂ) + 1) * gaussianMonomial a d x) -
                (2 * (a : ℂ)) * gaussianMonomial a (d + 2) x) := by
          funext x; ext; simp [hfd_val x]
        rw [heq]
        exact (ContinuousLinearMap.smulRightL ℝ ℝ ℂ (1 : ℝ →L[ℝ] ℝ)).integrable_comp
          (hint_d.sub hint_d2)
      have hrec : ∀ η : ℝ, 𝓕 (gaussianMonomial a (d + 2)) η =
          (((d : ℂ) + 1) / (2 * (a : ℂ))) * 𝓕 (gaussianMonomial a d) η +
            (-((Real.pi : ℂ) * Complex.I / (a : ℂ)) * (η : ℂ)) *
              𝓕 (gaussianMonomial a (d + 1)) η := fun η ↦ by
        have hft := TauCeti.fourier_fderiv_apply
          (isContWiener_gaussianMonomial ha (d + 1)).memWienerShiftSpace.integrable
          hdiff hint_fd 1 η
        simp only [hfd_val, RCLike.inner_apply, conj_trivial, one_mul, smul_eq_mul] at hft
        have hsub : 𝓕 (fun x : ℝ ↦ (((d : ℂ) + 1) * gaussianMonomial a d x) -
            (2 * (a : ℂ)) * gaussianMonomial a (d + 2) x) η =
            ((d : ℂ) + 1) * 𝓕 (gaussianMonomial a d) η -
              (2 * (a : ℂ)) * 𝓕 (gaussianMonomial a (d + 2)) η := by
          have := hint_d.fourier_sub hint_d2
          have h := congrFun this η
          simp only [Pi.sub_apply] at h
          rw [← fourier_const_mul, ← fourier_const_mul]; exact h
        rw [hsub] at hft
        exact mul_left_cancel₀ h2aC (by
          have hsol : (2 * (a : ℂ)) * 𝓕 (gaussianMonomial a (d + 2)) η =
              ((d : ℂ) + 1) * 𝓕 (gaussianMonomial a d) η -
                2 * (Real.pi : ℂ) * Complex.I * (η : ℂ) * 𝓕 (gaussianMonomial a (d + 1)) η := by
            linear_combination -hft
          rw [hsol]; field_simp [haC]; ring)
      let P_lo : Polynomial ℂ := Polynomial.C (((d : ℂ) + 1) / (2 * (a : ℂ))) * Qd
      let P_hi : Polynomial ℂ :=
        Polynomial.C (-((Real.pi : ℂ) * Complex.I / (a : ℂ))) * Polynomial.X * Qd1
      let Q₂ : Polynomial ℂ := P_lo + P_hi
      have hCX_ne : Polynomial.C (-((Real.pi : ℂ) * Complex.I / (a : ℂ))) * Polynomial.X ≠ 0 :=
        mul_ne_zero (Polynomial.C_ne_zero.mpr hpiI) Polynomial.X_ne_zero
      have hPhi_deg : P_hi.natDegree = d + 2 := by
        dsimp only [P_hi]
        rw [Polynomial.natDegree_mul hCX_ne hQd1_ne,
          Polynomial.natDegree_C_mul_X _ hpiI, hQd1_deg]; omega
      have hPlo_lt : P_lo.natDegree < P_hi.natDegree := by
        have hle : P_lo.natDegree ≤ d := by
          dsimp only [P_lo]
          exact (Polynomial.natDegree_C_mul_le _ _).trans hQd_deg.le
        omega
      have hQ₂_deg : Q₂.natDegree = d + 2 := by
        dsimp only [Q₂]
        rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hPlo_lt, hPhi_deg]
      have hQ₂_ne : Q₂ ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hQ₂_deg; omega
      refine ⟨Q₂, hQ₂_ne, hQ₂_deg, fun η ↦ ?_⟩
      rw [hrec η, hQd_eq η, hQd1_eq η]
      simp only [Q₂, P_lo, P_hi, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      ring

/-- Any finite collection of Gaussian-weighted monomials `x ^ (deg k) * exp (-a * x ^ 2)` (`a > 0`)
with pairwise distinct exponents `deg : Fin M → ℕ` satisfies the mutual independence condition
(Lemma 2.2 applied to polynomial-Gaussian Fourier transforms). -/
theorem areMutuallyIndependent_gaussianMonomials {a : ℝ} (ha : 0 < a) {M : ℕ}
    (deg : Fin M → ℕ) (hdeg : Function.Injective deg) :
    Gabor.AreMutuallyIndependent (fun k : Fin M ↦ gaussianMonomial a (deg k)) := by
  refine lem_mutual_stable (fun k ↦ isContWiener_gaussianMonomial ha (deg k)) fun ξ _ ↦ ?_
  have hex : ∀ k : Fin M, ∃ Q : Polynomial ℂ, Q ≠ 0 ∧ Q.natDegree = deg k ∧
      ∀ η : ℝ, 𝓕 (gaussianMonomial a (deg k)) η =
        Q.eval (η : ℂ) * Complex.exp (-((Real.pi ^ 2 / a : ℝ) : ℂ) * (η : ℂ) ^ 2) :=
    fun k ↦ exists_fourier_poly_gaussianMonomial ha (deg k)
  choose Q hQ_ne hQ_deg hQ_eq using hex
  rw [Fintype.linearIndependent_iff]; intro c hc
  let P : Polynomial ℂ := ∑ k : Fin M, Polynomial.C (c k) * Q k
  have hP_root : ∀ m : ℤ, P.eval ((ξ + (m : ℝ) : ℝ) : ℂ) = 0 := fun m ↦ by
    have hm := congrFun hc m
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hm
    have hev : P.eval ((ξ + (m : ℝ) : ℝ) : ℂ) *
        Complex.exp (-((Real.pi ^ 2 / a : ℝ) : ℂ) * (((ξ + (m : ℝ) : ℝ) : ℂ)) ^ 2) = 0 := by
      simp only [P, poly_eval_sum, Polynomial.eval_mul, Polynomial.eval_C, Finset.sum_mul]
      simpa only [hQ_eq, mul_assoc] using hm
    exact (mul_eq_zero.mp hev).resolve_right (Complex.exp_ne_zero _)
  have hP_zero : P = 0 := by
    by_contra hP_ne
    let pts : Finset ℂ := (Finset.range (P.natDegree + 1)).image
      (fun n : ℕ ↦ ((ξ + (n : ℝ) : ℝ) : ℂ))
    have hinj : Function.Injective (fun n : ℕ ↦ ((ξ + (n : ℝ) : ℝ) : ℂ)) := fun n₁ n₂ h ↦ by
      have h' : ξ + (n₁ : ℝ) = ξ + (n₂ : ℝ) := Complex.ofReal_injective h
      exact Nat.cast_injective (add_left_cancel h')
    have hcard : pts.card = P.natDegree + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    have hsub : pts ⊆ P.roots.toFinset := by
      intro z hz
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
      simpa only [Polynomial.IsRoot, Int.cast_natCast] using hP_root (n : ℤ)
    have hle1 : pts.card ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    have hle2 : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
    have hle3 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
    omega
  by_contra hall; push Not at hall
  classical
  let S : Finset (Fin M) := Finset.univ.filter (fun k ↦ c k ≠ 0)
  have hS_ne : S.Nonempty := by
    obtain ⟨k, hk⟩ := hall; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  obtain ⟨k₀, hk₀S, hk₀_max⟩ := Finset.exists_max_image S deg hS_ne
  have hck₀ : c k₀ ≠ 0 := (Finset.mem_filter.mp hk₀S).2
  have hcoeff : P.coeff (deg k₀) = 0 := by rw [hP_zero, Polynomial.coeff_zero]
  have hsum_coeff : P.coeff (deg k₀) = c k₀ * (Q k₀).coeff (deg k₀) := by
    simp only [P, poly_coeff_sum, Polynomial.coeff_C_mul]
    rw [Finset.sum_eq_single k₀]
    · intro k _ hk_ne
      by_cases hck : c k = 0
      · simp [hck]
      · have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hck⟩
        have hlt : (Q k).natDegree < deg k₀ := by
          rw [hQ_deg k]
          exact lt_of_le_of_ne (hk₀_max k hkS) (fun h ↦ hk_ne (hdeg h))
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
    · intro hk0; exact absurd (Finset.mem_univ k₀) hk0
  rw [hsum_coeff, ← hQ_deg k₀] at hcoeff
  have hlc : (Q k₀).coeff (Q k₀).natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (hQ_ne k₀)
  exact mul_ne_zero hck₀ hlc hcoeff

/-! ### 2. Corollary 3.7: Sharpness of the Gröchenig–Lyubarskii region -/

private lemma polynomial_sum_natDegree_le {M N : ℕ} (c : Fin M → ℂ) (β : ℝ) (deg : Fin M → ℕ)
    (hdeg_le : ∀ k : Fin M, deg k ≤ N) :
    (∑ k : Fin M, Polynomial.C (c k) * (Polynomial.C (β : ℂ) * Polynomial.X) ^ deg k).natDegree ≤
      N := by
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun k _ ↦ ?_⟩
  change (Polynomial.C (c k) * (Polynomial.C (β : ℂ) * Polynomial.X) ^ deg k).natDegree ≤ N
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_pow_le).trans ?_
  have h1 : (Polynomial.C (β : ℂ) * Polynomial.X).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    simp [Polynomial.natDegree_X]
  calc deg k * (Polynomial.C (β : ℂ) * Polynomial.X).natDegree
      ≤ deg k * 1 := Nat.mul_le_mul_left _ h1
    _ = deg k := mul_one _
    _ ≤ N := hdeg_le k

private lemma polynomial_sum_ne_zero {M : ℕ} {c : Fin M → ℂ} (hc : c ≠ 0) {β : ℝ} (hβ : 0 < β)
    {deg : Fin M → ℕ} (hdeg : Function.Injective deg) :
    (∑ k : Fin M, Polynomial.C (c k) * (Polynomial.C (β : ℂ) * Polynomial.X) ^ deg k) ≠ 0 := by
  have ⟨k₀, hck₀⟩ : ∃ k : Fin M, c k ≠ 0 := by
    by_contra h; push Not at h; exact hc (funext h)
  intro hzero
  have hcoeff := congrArg (fun p : Polynomial ℂ ↦ p.coeff (deg k₀)) hzero
  rw [Polynomial.coeff_zero, poly_coeff_sum] at hcoeff
  have hterm : ∀ k : Fin M,
      (Polynomial.C (c k) * (Polynomial.C (β : ℂ) * Polynomial.X) ^ deg k).coeff (deg k₀) =
        if deg k₀ = deg k then c k * (β : ℂ) ^ deg k else 0 := fun k ↦ by
    rw [mul_pow, ← mul_assoc, ← Polynomial.C_pow, ← Polynomial.C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    split_ifs <;> simp
  simp_rw [hterm] at hcoeff
  rw [Finset.sum_eq_single k₀] at hcoeff
  · simp only [↓reduceIte] at hcoeff
    exact mul_ne_zero hck₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hβ.ne')) hcoeff
  · intro k _ hk_ne
    exact ite_eq_right_iff.mpr fun h ↦ absurd (hdeg h.symm) hk_ne
  · intro hk0; exact absurd (Finset.mem_univ k₀) hk0

private lemma polynomial_sum_eval_div {M : ℕ} (c : Fin M → ℂ) {β : ℝ} (hβ : β ≠ 0)
    (deg : Fin M → ℕ) (x : ℝ) :
    (∑ k : Fin M, Polynomial.C (c k) * (Polynomial.C (β : ℂ) * Polynomial.X) ^ deg k).eval
        ((x / β : ℝ) : ℂ) =
      ∑ k : Fin M, c k * (x : ℂ) ^ deg k := by
  simp only [poly_eval_sum, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Complex.ofReal_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hβ)]

/-- **Corollary 3.7 (`\label{cor:sharp_hermite}`, `arxiv.tex:323-355`)**:
for every `a, α, β > 0` and every `N : ℕ` with `α * β = 1 / (N + 1)`, there exists a nonzero
polynomial `p : Polynomial ℂ` of degree at most `N`, even when `N` is even and odd when `N` is odd,
such that the Gabor system `G(p(x) * exp (-a * x²), αℤ × βℤ)` fails to form a frame in `L²(ℝ)`. -/
theorem cor_sharp_hermite {a α β : ℝ} (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β) (N : ℕ)
    (hab : α * β = 1 / ((N : ℝ) + 1)) :
    ∃ p : Polynomial ℂ,
      p ≠ 0 ∧
      p.natDegree ≤ N ∧
      (Even N → Function.Even (fun x : ℝ ↦ p.eval (x : ℂ))) ∧
      (Odd N → Function.Odd (fun x : ℝ ↦ p.eval (x : ℂ))) ∧
      ¬ Gabor.IsGaborFrame
        (fun x : ℝ ↦ p.eval (x : ℂ) * Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)) α β := by
  have hab_pos : 0 < α * β := mul_pos hα hβ
  match N with
  | 0 =>
    refine ⟨1, one_ne_zero, by simp, fun _ _ ↦ by simp, fun h ↦ absurd h (by simp), ?_⟩
    rw [Gabor.isGaborFrame_comp_div_iff hβ, ← Gabor.isGeneralGaborFrame_range_int_iff hab_pos.ne',
      hab]
    norm_num only [Nat.cast_zero, zero_add, div_one]
    set a' : ℝ := a / β ^ 2
    have ha' : 0 < a' := div_pos ha (sq_pos_of_pos hβ)
    have hfun : (fun x : ℝ ↦ (1 : Polynomial ℂ).eval ((x / β : ℝ) : ℂ) *
        Complex.exp (-(a : ℂ) * ((x / β : ℝ) : ℂ) ^ 2)) = gaussianMonomial a' 0 := by
      funext x
      simp only [Polynomial.eval_one, one_mul, gaussianMonomial_apply, pow_zero, a',
        Complex.ofReal_div, Complex.ofReal_pow]
      congr 1; field_simp [Complex.ofReal_ne_zero.mpr hβ.ne']
    rw [hfun]
    have hcw := isContWiener_gaussianMonomial ha' 0
    have heven := even_gaussianMonomial a' Even.zero
    have hstab : Gabor.HasStableIntegerShifts (gaussianMonomial a' 0) := by
      have hmi := areMutuallyIndependent_gaussianMonomials ha' (M := 1) (fun _ ↦ 0)
        (fun i j _ ↦ Subsingleton.elim i j)
      exact (Gabor.areMutuallyIndependent_iff.mp hmi).1 0
    refine lem_gabor_frames_uniqueness_sets_of_parity hcw (.inl heven) (x := 1 / 2) ?_
    have hset : (fun lam : ℝ ↦ lam + 1 / 2) '' Set.range (fun n : ℤ ↦ (1 : ℝ) * (n : ℝ)) =
        periodicSetGamma 1 Fin.elim0 := by
      ext t; simp only [Set.mem_image, Set.mem_range, mem_periodicSetGamma_iff, one_mul]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
        exact ⟨1 / 2, .inr (by norm_num), m, by push_cast; ring⟩
      · rintro ⟨s, ((⟨i, _⟩ | ⟨i, _⟩) | rfl), m, rfl⟩
        · exact Fin.elim0 i
        · exact Fin.elim0 i
        · exact ⟨(m : ℝ), ⟨m, rfl⟩, by push_cast; ring⟩
    rw [hset]
    exact thm_non_uniq_approx_lattice_even_odd hcw hstab odd_one heven Fin.elim0
  | 1 =>
    refine ⟨Polynomial.X, Polynomial.X_ne_zero, by simp, fun h ↦ absurd h (by decide),
      fun _ x ↦ by simp, ?_⟩
    have hfun : (fun x : ℝ ↦ Polynomial.X.eval (x : ℂ) *
        Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)) = gaussianMonomial a 1 := by
      funext x; simp [gaussianMonomial_apply]
    rw [hfun]
    exact cor_lyub_nes hβ (isContWiener_gaussianMonomial ha 1) (odd_gaussianMonomial a odd_one)
      one_pos (by norm_num [hab])
  | N + 2 =>
    set a' : ℝ := a / β ^ 2
    have ha' : 0 < a' := div_pos ha (sq_pos_of_pos hβ)
    rcases Nat.even_or_odd (N + 2) with hevenN | hoddN
    · set M : ℕ := (N + 2) / 2 + 1
      have hM : 1 ≤ M := by omega
      have h2M1 : 2 * M - 1 = N + 3 := by obtain ⟨r, hr⟩ := hevenN; omega
      let deg : Fin M → ℕ := fun k ↦ 2 * k.1
      have hdeg_inj : Function.Injective deg := fun i j h ↦ Fin.ext (by dsimp [deg] at h; omega)
      have hdeg_le : ∀ k : Fin M, deg k ≤ N + 2 := fun k ↦ by
        dsimp [deg]; obtain ⟨r, hr⟩ := hevenN; have := k.2; omega
      let g : Fin M → ℝ → ℂ := fun k ↦ gaussianMonomial a' (deg k)
      obtain ⟨c, hc_ne, _, _, hw_cw, hw_even, hnot_us, _⟩ :=
        cor_multiSetB_span_window hM (fun k ↦ isContWiener_gaussianMonomial ha' (deg k))
          (areMutuallyIndependent_gaussianMonomials ha' deg hdeg_inj)
          (fun k ↦ even_gaussianMonomial a' (even_two_mul k.1)) (latticeNodesB M)
      let p : Polynomial ℂ :=
        ∑ k : Fin M, Polynomial.C (c k) * (Polynomial.C (β : ℂ) * Polynomial.X) ^ deg k
      refine ⟨p, polynomial_sum_ne_zero hc_ne hβ hdeg_inj,
        polynomial_sum_natDegree_le c β deg hdeg_le,
        fun _ x ↦ by
          simp only [p, poly_eval_sum, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_C, Polynomial.eval_X, Complex.ofReal_neg, mul_neg]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [(even_two_mul k.1).neg_pow],
        fun hodd ↦ absurd hodd (Nat.not_odd_iff_even.mpr hevenN), ?_⟩
      rw [Gabor.isGaborFrame_comp_div_iff hβ, ← Gabor.isGeneralGaborFrame_range_int_iff hab_pos.ne',
        hab]
      have hden_ne : ((N + 2 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      have hfun : (fun x : ℝ ↦ p.eval ((x / β : ℝ) : ℂ) *
          Complex.exp (-(a : ℂ) * ((x / β : ℝ) : ℂ) ^ 2)) =
          fun x : ℝ ↦ ∑ k : Fin M, c k * g k x := by
        funext x
        rw [polynomial_sum_eval_div c hβ.ne' deg x, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [g, gaussianMonomial_apply, a', Complex.ofReal_div, Complex.ofReal_pow]
        rw [mul_assoc]; congr 2; field_simp [Complex.ofReal_ne_zero.mpr hβ.ne']
      rw [hfun]
      refine lem_gabor_frames_uniqueness_sets_of_parity hw_cw (.inl hw_even)
        (x := 1 / (2 * (((N + 2 : ℕ) : ℝ) + 1))) ?_
      have hset : (fun lam : ℝ ↦ lam + 1 / (2 * (((N + 2 : ℕ) : ℝ) + 1))) ''
          Set.range (fun m : ℤ ↦ 1 / (((N + 2 : ℕ) : ℝ) + 1) * (m : ℝ)) =
          multiSetB M (latticeNodesB M) := by
        rw [multiSetB_latticeNodesB hM]
        have hden_eq : 2 * (M : ℝ) - 1 = ((N + 2 : ℕ) : ℝ) + 1 := by
          have hcast : ((2 * M - 1 : ℕ) : ℝ) = ((N + 3 : ℕ) : ℝ) := by exact_mod_cast h2M1
          rw [Nat.cast_sub (by omega)] at hcast
          push_cast at hcast ⊢; linarith
        ext t; simp only [Set.mem_image, Set.mem_range]
        refine ⟨?_, ?_⟩
        · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
          exact ⟨m, by rw [hden_eq]; field_simp [hden_ne]⟩
        · rintro ⟨m, rfl⟩
          exact ⟨1 / (((N + 2 : ℕ) : ℝ) + 1) * (m : ℝ), ⟨m, rfl⟩,
            by rw [hden_eq]; field_simp [hden_ne]⟩
      rwa [hset]
    · set M : ℕ := (N + 3) / 2
      have hM : 1 ≤ M := by omega
      have h2M : 2 * M = N + 3 := by obtain ⟨r, hr⟩ := hoddN; omega
      let deg : Fin M → ℕ := fun k ↦ 2 * k.1 + 1
      have hdeg_inj : Function.Injective deg := fun i j h ↦ Fin.ext (by dsimp [deg] at h; omega)
      have hdeg_le : ∀ k : Fin M, deg k ≤ N + 2 := fun k ↦ by
        dsimp [deg]; obtain ⟨r, hr⟩ := hoddN; have := k.2; omega
      let g : Fin M → ℝ → ℂ := fun k ↦ gaussianMonomial a' (deg k)
      obtain ⟨c, hc_ne, _, _, _, _, _, hnot_frame⟩ :=
        cor_multiSetA_span_window hM (fun k ↦ isContWiener_gaussianMonomial ha' (deg k))
          (areMutuallyIndependent_gaussianMonomials ha' deg hdeg_inj)
          (fun k ↦ odd_gaussianMonomial a' (odd_two_mul_add_one k.1)) (latticeNodesA M)
      let p : Polynomial ℂ :=
        ∑ k : Fin M, Polynomial.C (c k) * (Polynomial.C (β : ℂ) * Polynomial.X) ^ deg k
      refine ⟨p, polynomial_sum_ne_zero hc_ne hβ hdeg_inj,
        polynomial_sum_natDegree_le c β deg hdeg_le,
        fun hev ↦ absurd hev (Nat.not_even_iff_odd.mpr hoddN),
        fun _ x ↦ by
          simp only [p, poly_eval_sum, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_C, Polynomial.eval_X, Complex.ofReal_neg, mul_neg]
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by
            rw [(odd_two_mul_add_one k.1).neg_pow, mul_neg], ?_⟩
      rw [Gabor.isGaborFrame_comp_div_iff hβ, ← Gabor.isGeneralGaborFrame_range_int_iff hab_pos.ne',
        hab]
      have hfun : (fun x : ℝ ↦ p.eval ((x / β : ℝ) : ℂ) *
          Complex.exp (-(a : ℂ) * ((x / β : ℝ) : ℂ) ^ 2)) =
          fun x : ℝ ↦ ∑ k : Fin M, c k * g k x := by
        funext x
        rw [polynomial_sum_eval_div c hβ.ne' deg x, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [g, gaussianMonomial_apply, a', Complex.ofReal_div, Complex.ofReal_pow]
        rw [mul_assoc]; congr 2; field_simp [Complex.ofReal_ne_zero.mpr hβ.ne']
      have hset : Set.range (fun m : ℤ ↦ 1 / (((N + 2 : ℕ) : ℝ) + 1) * (m : ℝ)) =
          multiSetA M (latticeNodesA M) := by
        rw [multiSetA_latticeNodesA hM]
        have hden_eq : 2 * (M : ℝ) = ((N + 2 : ℕ) : ℝ) + 1 := by
          have hcast : ((2 * M : ℕ) : ℝ) = ((N + 3 : ℕ) : ℝ) := by exact_mod_cast h2M
          push_cast at hcast ⊢; linarith
        ext t; simp only [Set.mem_range]
        exact exists_congr fun m ↦ by rw [hden_eq]; ring_nf
      rw [hfun, hset]
      exact hnot_frame

/-! ### 3. Concrete non-vacuity witnesses (`N = 0, 1, 2, 3`) -/

/-- Non-vacuity witness for Corollary 3.7 at `N = 0` (`a = π`, `α = 1`, `β = 1`, even). -/
theorem witness_cor_sharp_hermite_zero :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ p.natDegree ≤ 0 ∧
      Function.Even (fun x : ℝ ↦ p.eval (x : ℂ)) ∧
      ¬ Gabor.IsGaborFrame
        (fun x : ℝ ↦ p.eval (x : ℂ) * Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2)) 1 1 := by
  obtain ⟨p, hp_ne, hp_deg, hp_even, _, hnf⟩ :=
    cor_sharp_hermite Real.pi_pos one_pos one_pos 0 (by norm_num)
  exact ⟨p, hp_ne, hp_deg, hp_even Even.zero, hnf⟩

/-- Non-vacuity witness for Corollary 3.7 at `N = 1` (`a = π`, `α = 1/2`, `β = 1`, odd). -/
theorem witness_cor_sharp_hermite_one :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ p.natDegree ≤ 1 ∧
      Function.Odd (fun x : ℝ ↦ p.eval (x : ℂ)) ∧
      ¬ Gabor.IsGaborFrame
        (fun x : ℝ ↦ p.eval (x : ℂ) * Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2)) (1 / 2) 1 := by
  obtain ⟨p, hp_ne, hp_deg, _, hp_odd, hnf⟩ :=
    cor_sharp_hermite (α := 1 / 2) Real.pi_pos (by norm_num) one_pos 1 (by norm_num)
  exact ⟨p, hp_ne, hp_deg, hp_odd odd_one, hnf⟩

/-- Non-vacuity witness for Corollary 3.7 at `N = 2` (`a = π`, `α = 1/3`, `β = 1`, even). -/
theorem witness_cor_sharp_hermite_two :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ p.natDegree ≤ 2 ∧
      Function.Even (fun x : ℝ ↦ p.eval (x : ℂ)) ∧
      ¬ Gabor.IsGaborFrame
        (fun x : ℝ ↦ p.eval (x : ℂ) * Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2)) (1 / 3) 1 := by
  obtain ⟨p, hp_ne, hp_deg, hp_even, _, hnf⟩ :=
    cor_sharp_hermite (α := 1 / 3) Real.pi_pos (by norm_num) one_pos 2 (by norm_num)
  exact ⟨p, hp_ne, hp_deg, hp_even even_two, hnf⟩

/-- Non-vacuity witness for Corollary 3.7 at `N = 3` (`a = π`, `α = 1/4`, `β = 1`, odd). -/
theorem witness_cor_sharp_hermite_three :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ p.natDegree ≤ 3 ∧
      Function.Odd (fun x : ℝ ↦ p.eval (x : ℂ)) ∧
      ¬ Gabor.IsGaborFrame
        (fun x : ℝ ↦ p.eval (x : ℂ) * Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2)) (1 / 4) 1 := by
  obtain ⟨p, hp_ne, hp_deg, _, hp_odd, hnf⟩ :=
    cor_sharp_hermite (α := 1 / 4) Real.pi_pos (by norm_num) one_pos 3 (by norm_num)
  exact ⟨p, hp_ne, hp_deg, hp_odd (by decide), hnf⟩

end Papers.arxiv_2606_31450
