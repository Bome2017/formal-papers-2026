module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eddy de Leon, Caroline Lasser,
   "Residual-Based Time Discretization on Nonlinear Approximation Manifolds: Analysis and
   Gaussian Applications", arXiv:2607.15086 (v1), https://arxiv.org/abs/2607.15086v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.PhysicistsGaussHermite
public import Papers.arxiv_2607_15086.GaussianIntegrals

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Complex Gauss--Hermite Quadrature, Center-Amplitude Initialization, and Envelope Polynomials

Formalization of the complex shifted and scaled Gauss--Hermite quadrature rule with polynomial
exactness and classical remainder formulas, the geometric center-amplitude Gaussian
parametrization and mixture initialization collocation / Hermite-root refinement constructions,
and the recursive polynomial hierarchy for higher derivatives of Gaussian-envelope polynomials.

## Main declarations

* **Complex shifted/scaled Gauss--Hermite quadrature & remainder formulas**:
  `Papers.arxiv_2607_15086.gaussHermiteShiftedEvalC`,
  `Papers.arxiv_2607_15086.gaussHermiteShiftedEvalC_def`,
  `Papers.arxiv_2607_15086.gaussHermiteShiftedEvalC_ofReal`,
  `Papers.arxiv_2607_15086.gaussHermiteShiftedEvalC_eq_integral_of_degree_lt`,
  `Papers.arxiv_2607_15086.gaussHermiteWeight_formula`,
  `Papers.arxiv_2607_15086.gaussHermite_error_exists`,
  `Papers.arxiv_2607_15086.gaussHermiteShifted_error_exists`,
  `Papers.arxiv_2607_15086.gaussHermiteShiftedEvalC_error_exists`.
* **Center-amplitude Gaussian parametrization & mixture initialization**:
  `Papers.arxiv_2607_15086.centerGaussian`,
  `Papers.arxiv_2607_15086.centerGaussian_def`,
  `Papers.arxiv_2607_15086.centerGaussian_ne_zero`,
  `Papers.arxiv_2607_15086.continuous_centerGaussian`,
  `Papers.arxiv_2607_15086.centerToMomentParam`,
  `Papers.arxiv_2607_15086.centerToMomentParam_def`,
  `Papers.arxiv_2607_15086.paramGaussian_centerToMomentParam`,
  `Papers.arxiv_2607_15086.memLp_centerGaussian`,
  `Papers.arxiv_2607_15086.centerGaussianLp`,
  `Papers.arxiv_2607_15086.coeFn_centerGaussianLp_ae`,
  `Papers.arxiv_2607_15086.norm_sq_centerGaussianLp`,
  `Papers.arxiv_2607_15086.integral_norm_sq_centerGaussian`,
  `Papers.arxiv_2607_15086.IsCenterCollocation`,
  `Papers.arxiv_2607_15086.isCenterCollocation_iff`,
  `Papers.arxiv_2607_15086.isCenterCollocation_iff_mulVec`,
  `Papers.arxiv_2607_15086.refinedHermiteCenter`,
  `Papers.arxiv_2607_15086.refinedHermiteCenter_def`,
  `Papers.arxiv_2607_15086.strictMono_refinedHermiteCenter`,
  `Papers.arxiv_2607_15086.iteratedDeriv_centerGaussian_refinedHermiteCenter`.
* **Gaussian-envelope polynomial recursion**:
  `Papers.arxiv_2607_15086.gaussianEnvPolyIter`,
  `Papers.arxiv_2607_15086.gaussianEnvPolyIter_def`,
  `Papers.arxiv_2607_15086.gaussianEnvPolyIter_zero`,
  `Papers.arxiv_2607_15086.gaussianEnvPolyIter_succ`,
  `Papers.arxiv_2607_15086.iteratedDeriv_eval_mul_centerGaussian`,
  `Papers.arxiv_2607_15086.iteratedDeriv_eval_mul_centerGaussian_eq_zero_iff`,
  `Papers.arxiv_2607_15086.gaussianEnvPolyIter_one_eq_physicistsHermite`,
  `Papers.arxiv_2607_15086.eval_gaussianEnvPolyIter_one_eq_zero_iff`,
  `Papers.arxiv_2607_15086.iteratedDeriv_centerGaussian_hermiteZero`.

## Source correspondence

Corresponds to Sections 5.2--5.3 and Appendix C.2 of `main.tex`
(`arXiv:2607.15086v1`), under standard Lean axioms:
* `\label{eq:GH_quadrature}`, and `\label{app:Gauss}` (Section 5.2,
  lines 992--1012, and Appendix C.2, lines 1781--1791): `gaussHermiteShiftedEvalC`,
  `gaussHermiteShiftedEvalC_ofReal`, `gaussHermiteShiftedEvalC_eq_integral_of_degree_lt`,
  `gaussHermiteWeight_formula`, `gaussHermite_error_exists`, `gaussHermiteShifted_error_exists`,
  `gaussHermiteShiftedEvalC_error_exists`.
* `\label{sec:init_Gauss}`, and `\label{sec:refine}` (Section 5.3,
  lines 1015--1090): `centerGaussian`, `centerToMomentParam`, `paramGaussian_centerToMomentParam`,
  `memLp_centerGaussian`, `centerGaussianLp`, `norm_sq_centerGaussianLp`,
  `integral_norm_sq_centerGaussian`, `IsCenterCollocation`, `isCenterCollocation_iff_mulVec`,
  `refinedHermiteCenter`, `strictMono_refinedHermiteCenter`,
  `iteratedDeriv_centerGaussian_refinedHermiteCenter`.
* `\label{sec:init_poly}` (Section 5.3, lines 1092--1131): `gaussianEnvPolyIter`,
  `iteratedDeriv_eval_mul_centerGaussian`, `iteratedDeriv_eval_mul_centerGaussian_eq_zero_iff`,
  `gaussianEnvPolyIter_one_eq_physicistsHermite`, `eval_gaussianEnvPolyIter_one_eq_zero_iff`,
  `iteratedDeriv_centerGaussian_hermiteZero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_15086

open Complex Filter MeasureTheory PaperLib.Polynomial Polynomial
open scoped ComplexConjugate InnerProductSpace Matrix Topology

/-! ### 1. Complex Shifted/Scaled Gauss--Hermite Quadrature and Remainder Formulas -/

section ComplexGaussHermite

/-- Complex shifted and scaled `n`-point Gauss--Hermite quadrature rule
`exp (κ² / (4 a) + γ) / a ^ (1 / 2) * ∑ j, w_j * φ (x_j / a ^ (1 / 2) + κ / (2 a))`
approximating Gaussian-weighted integrals with complex exponent parameters `(a, κ, γ)`. -/
noncomputable def gaussHermiteShiftedEvalC (n : ℕ) (a κ γ : ℂ) (φ : ℂ → ℂ) : ℂ :=
  (Complex.exp (κ ^ 2 / (4 * a) + γ) / a ^ (1 / 2 : ℂ)) *
    ∑ j : Fin n, (Quadrature.physicistsGaussHermiteWeight n j : ℂ) *
      φ ((Quadrature.physicistsGaussHermiteNode n j : ℂ) / a ^ (1 / 2 : ℂ) + κ / (2 * a))

lemma gaussHermiteShiftedEvalC_def (n : ℕ) (a κ γ : ℂ) (φ : ℂ → ℂ) :
    gaussHermiteShiftedEvalC n a κ γ φ =
      (Complex.exp (κ ^ 2 / (4 * a) + γ) / a ^ (1 / 2 : ℂ)) *
        ∑ j : Fin n, (Quadrature.physicistsGaussHermiteWeight n j : ℂ) *
          φ ((Quadrature.physicistsGaussHermiteNode n j : ℂ) /
            a ^ (1 / 2 : ℂ) + κ / (2 * a)) := by rfl

@[simp, grind =] lemma gaussHermiteShiftedEvalC_zero_nodes (a κ γ : ℂ) (φ : ℂ → ℂ) :
    gaussHermiteShiftedEvalC 0 a κ γ φ = 0 := by
  simp [gaussHermiteShiftedEvalC_def]

@[simp, grind =] lemma gaussHermiteShiftedEvalC_zero (n : ℕ) (a κ γ : ℂ) :
    gaussHermiteShiftedEvalC n a κ γ 0 = 0 := by
  simp [gaussHermiteShiftedEvalC_def]

/-- For real parameters `0 < a` and `κ, γ : ℝ`, `gaussHermiteShiftedEvalC` agrees with the real
shifted Gauss--Hermite rule `Quadrature.physicistsGaussHermiteShiftedEval` whenever `φ` extends
`f` on `ℝ`. -/
theorem gaussHermiteShiftedEvalC_ofReal (n : ℕ) {a : ℝ} (ha : 0 < a) (κ γ : ℝ)
    {φ : ℂ → ℂ} {f : ℝ → ℝ} (hφ : ∀ x : ℝ, φ (x : ℂ) = (f x : ℂ)) :
    gaussHermiteShiftedEvalC n (a : ℂ) (κ : ℂ) (γ : ℂ) φ =
      (Quadrature.physicistsGaussHermiteShiftedEval n a κ γ f : ℂ) := by
  have hsqrt : ((a : ℂ) ^ (1 / 2 : ℂ)) = (Real.sqrt a : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ha.le]; norm_num
  have hexp : Complex.exp ((κ : ℂ) ^ 2 / (4 * (a : ℂ)) + (γ : ℂ)) =
      ((Real.exp (κ ^ 2 / (4 * a) + γ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; push_cast; rfl
  rw [gaussHermiteShiftedEvalC_def, Quadrature.physicistsGaussHermiteShiftedEval_def,
    Quadrature.physicistsGaussHermiteEval_def, hsqrt, hexp]
  push_cast; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [show (Quadrature.physicistsGaussHermiteNode n j : ℂ) / (Real.sqrt a : ℂ) +
          (κ : ℂ) / (2 * (a : ℂ)) =
        ((Quadrature.physicistsGaussHermiteNode n j / Real.sqrt a + κ / (2 * a) : ℝ) : ℂ) by
          push_cast; rfl, hφ]

private lemma poly_eq_of_pos_real_eval (p q : ℂ[X])
    (h : ∀ x : ℝ, 0 < x → p.eval (x : ℂ) = q.eval (x : ℂ)) : p = q := by
  refine Polynomial.eq_of_infinite_eval_eq p q
    ((Set.infinite_range_of_injective (fun m₁ m₂ hm ↦ by
      have hc := congrArg Complex.re hm
      simp only [Complex.ofReal_re, Nat.cast_inj] at hc
      omega : Function.Injective (fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) : ℂ)))).mono ?_)
  rintro _ ⟨m, rfl⟩
  simpa using h ((m : ℝ) + 1) (by positivity)

private lemma gaussHermite_monomial_poly_identity (n k : ℕ) (hk : k < 2 * n) (u v : ℂ) :
    ∑ j : Fin n, (Quadrature.physicistsGaussHermiteWeight n j : ℂ) *
        ((Quadrature.physicistsGaussHermiteNode n j : ℂ) * u + v) ^ k =
      (Real.pi : ℂ) ^ (1 / 2 : ℂ) * (2 : ℂ)⁻¹ ^ k * ∑ r ∈ Finset.range (k + 1),
        ((complexScaledHermite k).coeff r : ℂ) * v ^ r * u ^ (k - r) := by
  have hreal_id (u₀ v₀ : ℝ) (hu₀ : 0 < u₀) :
      ∑ j : Fin n, (Quadrature.physicistsGaussHermiteWeight n j : ℂ) *
          ((Quadrature.physicistsGaussHermiteNode n j : ℂ) * (u₀ : ℂ) + (v₀ : ℂ)) ^ k =
        (Real.pi : ℂ) ^ (1 / 2 : ℂ) * (2 : ℂ)⁻¹ ^ k * ∑ r ∈ Finset.range (k + 1),
          ((complexScaledHermite k).coeff r : ℂ) * (v₀ : ℂ) ^ r * (u₀ : ℂ) ^ (k - r) := by
    let a₀ : ℝ := u₀⁻¹ ^ 2
    let κ₀ : ℝ := 2 * a₀ * v₀
    have ha₀ : 0 < a₀ := sq_pos_of_ne_zero (inv_ne_zero hu₀.ne')
    have h_eq_C := congrArg (fun r : ℝ ↦ (r : ℂ))
      (Quadrature.physicistsGaussHermiteShiftedEval_eq_integral_of_degree_lt ha₀ κ₀ 0 n
        (p := (Polynomial.X : ℝ[X]) ^ k) (by
          simpa [Polynomial.degree_X_pow] using (by exact_mod_cast hk : (k : WithBot ℕ) < 2 * n)))
    have h_lhs : (Quadrature.physicistsGaussHermiteShiftedEval n a₀ κ₀ 0
        (fun x ↦ (Polynomial.X ^ k : ℝ[X]).eval x) : ℂ) =
        gaussHermiteShiftedEvalC n (a₀ : ℂ) (κ₀ : ℂ) 0 (fun z ↦ z ^ k) :=
      (gaussHermiteShiftedEvalC_ofReal n ha₀ κ₀ 0 fun x ↦ by simp).symm
    have h_rhs : ((∫ x : ℝ, (Polynomial.X ^ k : ℝ[X]).eval x *
        Real.exp (-a₀ * x ^ 2 + κ₀ * x + 0) : ℝ) : ℂ) =
        Complex.gaussianMoment k (a₀ : ℂ) (κ₀ : ℂ) 0 := by
      have hof : ((∫ x : ℝ, (Polynomial.X ^ k : ℝ[X]).eval x *
          Real.exp (-a₀ * x ^ 2 + κ₀ * x + 0) : ℝ) : ℂ) = ∫ x : ℝ,
          (((Polynomial.X ^ k : ℝ[X]).eval x *
            Real.exp (-a₀ * x ^ 2 + κ₀ * x + 0) : ℝ) : ℂ) :=
        (integral_ofReal (𝕜 := ℂ) (f := fun x : ℝ ↦
          (Polynomial.X ^ k : ℝ[X]).eval x * Real.exp (-a₀ * x ^ 2 + κ₀ * x + 0))).symm
      rw [hof, Complex.gaussianMoment_def]
      exact integral_congr_ae
        (Filter.Eventually.of_forall fun x ↦ by simp [Complex.paramGaussian_def])
    rw [h_lhs, h_rhs, gaussHermiteShiftedEvalC_def,
      Complex.gaussianMoment_eq_complexScaledHermite (by simpa using ha₀) (κ₀ : ℂ) 0 k,
      Complex.gaussianMoment_zero (by simpa using ha₀) (κ₀ : ℂ) 0,
      Complex.ofReal_pi_div_cpow_half (by simpa using ha₀), aeval_eq_sum_range' (n := k + 1)
        (by rw [Polynomial.natDegree_complexScaledHermite]; exact Nat.lt_succ_self k),
      show ((a₀ : ℂ) ^ (1 / 2 : ℂ)) = ((u₀⁻¹ : ℝ) : ℂ) from by
        have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
        rw [h12, ← Complex.ofReal_cpow ha₀.le, ← Real.sqrt_eq_rpow,
          Real.sqrt_sq (inv_nonneg.mpr hu₀.le)]] at h_eq_C
    simp_rw [show (κ₀ : ℂ) / (2 * ((u₀⁻¹ : ℝ) : ℂ)) = (v₀ : ℂ) / (u₀ : ℂ) by
        dsimp only [κ₀, a₀]; push_cast; field_simp [hu₀.ne'],
      show (κ₀ : ℂ) / (2 * (a₀ : ℂ)) = (v₀ : ℂ) by
        dsimp only [κ₀]; push_cast; field_simp [ha₀.ne'],
      Complex.ofReal_inv, zsmul_eq_mul, div_inv_eq_mul] at h_eq_C
    have hsum_eq : (2 * (u₀ : ℂ)⁻¹)⁻¹ ^ k * (∑ r ∈ Finset.range (k + 1),
        ((complexScaledHermite k).coeff r : ℂ) * ((v₀ : ℂ) / (u₀ : ℂ)) ^ r) =
        (2 : ℂ)⁻¹ ^ k * ∑ r ∈ Finset.range (k + 1),
          ((complexScaledHermite k).coeff r : ℂ) * (v₀ : ℂ) ^ r * (u₀ : ℂ) ^ (k - r) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hpow_u : (u₀ : ℂ) ^ k * ((v₀ : ℂ) / (u₀ : ℂ)) ^ r =
          (v₀ : ℂ) ^ r * (u₀ : ℂ) ^ (k - r) := by
        rw [div_pow]; field_simp [hu₀.ne']
        rw [mul_assoc, ← pow_add,
          Nat.add_sub_cancel' (Nat.le_of_lt_succ (Finset.mem_range.mp hr))]
        ring
      rw [show (2 * (u₀ : ℂ)⁻¹)⁻¹ = (2 : ℂ)⁻¹ * (u₀ : ℂ) by rw [mul_inv, inv_inv, mul_comm],
        mul_pow, mul_assoc, mul_left_comm ((u₀ : ℂ) ^ k),
        mul_assoc ((complexScaledHermite k).coeff r : ℂ), hpow_u]
    have h_eq_C2 : (Complex.exp ((κ₀ : ℂ) ^ 2 / (4 * (a₀ : ℂ)) + 0) * (u₀ : ℂ)) *
        (∑ j : Fin n, (Quadrature.physicistsGaussHermiteWeight n j : ℂ) *
          ((Quadrature.physicistsGaussHermiteNode n j : ℂ) * (u₀ : ℂ) + (v₀ : ℂ)) ^ k) =
        (Complex.exp ((κ₀ : ℂ) ^ 2 / (4 * (a₀ : ℂ)) + 0) * (u₀ : ℂ)) *
          ((Real.pi : ℂ) ^ (1 / 2 : ℂ) * ((2 * (u₀ : ℂ)⁻¹)⁻¹ ^ k * ∑ r ∈ Finset.range (k + 1),
            ((complexScaledHermite k).coeff r : ℂ) * ((v₀ : ℂ) / (u₀ : ℂ)) ^ r)) := by
      rw [h_eq_C]; ring
    rw [hsum_eq] at h_eq_C2
    exact mul_left_cancel₀ (mul_ne_zero (Complex.exp_ne_zero _)
      (Complex.ofReal_ne_zero.mpr hu₀.ne')) (by simpa [← mul_assoc] using h_eq_C2)
  have hreal_u (u₀ : ℝ) (hu₀ : 0 < u₀) (v' : ℂ) :
      ∑ j : Fin n, (Quadrature.physicistsGaussHermiteWeight n j : ℂ) *
          ((Quadrature.physicistsGaussHermiteNode n j : ℂ) * (u₀ : ℂ) + v') ^ k =
        (Real.pi : ℂ) ^ (1 / 2 : ℂ) * (2 : ℂ)⁻¹ ^ k * ∑ r ∈ Finset.range (k + 1),
          ((complexScaledHermite k).coeff r : ℂ) * v' ^ r * (u₀ : ℂ) ^ (k - r) := by
    let P₁ : ℂ[X] := ∑ j : Fin n, C (Quadrature.physicistsGaussHermiteWeight n j : ℂ) *
      (C ((Quadrature.physicistsGaussHermiteNode n j : ℂ) * (u₀ : ℂ)) + X) ^ k
    let P₂ : ℂ[X] := C ((Real.pi : ℂ) ^ (1 / 2 : ℂ) * (2 : ℂ)⁻¹ ^ k) *
      ∑ r ∈ Finset.range (k + 1),
        C (((complexScaledHermite k).coeff r : ℂ) * (u₀ : ℂ) ^ (k - r)) * X ^ r
    have hP : P₁ = P₂ := poly_eq_of_pos_real_eval P₁ P₂ fun v₀ _ ↦ by
      simpa [P₁, P₂, eval_finsetSum, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] using
        hreal_id u₀ v₀ hu₀
    simpa [P₁, P₂, eval_finsetSum, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] using
      congrArg (eval v') hP
  let Q₁ : ℂ[X] := ∑ j : Fin n, C (Quadrature.physicistsGaussHermiteWeight n j : ℂ) *
    (C (Quadrature.physicistsGaussHermiteNode n j : ℂ) * X + C v) ^ k
  let Q₂ : ℂ[X] := C ((Real.pi : ℂ) ^ (1 / 2 : ℂ) * (2 : ℂ)⁻¹ ^ k) *
    ∑ r ∈ Finset.range (k + 1), C (((complexScaledHermite k).coeff r : ℂ) * v ^ r) * X ^ (k - r)
  have hQ : Q₁ = Q₂ := poly_eq_of_pos_real_eval Q₁ Q₂ fun u₀ hu₀ ↦ by
    simpa [Q₁, Q₂, eval_finsetSum, Finset.mul_sum, mul_assoc] using hreal_u u₀ hu₀ v
  simpa [Q₁, Q₂, eval_finsetSum, Finset.mul_sum, mul_assoc] using congrArg (eval u) hQ

/-- Exactness of complex shifted and scaled Gauss--Hermite quadrature for every complex polynomial
`p : ℂ[X]` of degree strictly less than `2 * n` and every `(a, κ, γ)` with `0 < a.re`. -/
theorem gaussHermiteShiftedEvalC_eq_integral_of_degree_lt {n : ℕ} {a κ γ : ℂ} (ha : 0 < a.re)
    {p : ℂ[X]} (hp : p.degree < 2 * n) :
    gaussHermiteShiftedEvalC n a κ γ (fun z ↦ p.eval z) =
      gaussianIntegral a κ γ (fun x : ℝ ↦ p.eval (x : ℂ)) := by
  by_cases hp0 : p = 0
  · simp [hp0, gaussHermiteShiftedEvalC_def, gaussianIntegral_def]
  · have hnat : p.natDegree < 2 * n := by
      rw [Polynomial.degree_eq_natDegree hp0] at hp
      exact WithBot.coe_lt_coe.mp hp
    rw [gaussHermiteShiftedEvalC_def, gaussianIntegral_def]
    have hlhs : (∑ j : Fin n, (Quadrature.physicistsGaussHermiteWeight n j : ℂ) *
        p.eval ((Quadrature.physicistsGaussHermiteNode n j : ℂ) / a ^ (1 / 2 : ℂ) +
          κ / (2 * a))) =
        ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * ∑ j : Fin n,
          (Quadrature.physicistsGaussHermiteWeight n j : ℂ) *
            ((Quadrature.physicistsGaussHermiteNode n j : ℂ) * (a ^ (1 / 2 : ℂ))⁻¹ +
              κ / (2 * a)) ^ k := by
      simp_rw [eval_eq_sum_range, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [div_eq_mul_inv]; ring
    have hrhs : (∫ x : ℝ, p.eval (x : ℂ) * Complex.paramGaussian a κ γ x) =
        ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * Complex.gaussianMoment k a κ γ := by
      rw [show (fun x : ℝ ↦ p.eval (x : ℂ) * Complex.paramGaussian a κ γ x) = fun x : ℝ ↦
          ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * ((x : ℂ) ^ k *
            Complex.paramGaussian a κ γ x) from funext fun x ↦ by
          rw [eval_eq_sum_range, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by ring,
        integral_finsetSum _ fun k _ ↦
          (Complex.integrable_pow_mul_paramGaussian ha κ γ k).const_mul _]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul, Complex.gaussianMoment_def]
    rw [hlhs, hrhs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha
    have hs_ne : a ^ (1 / 2 : ℂ) ≠ 0 := fun h ↦ by
      have hre := Complex.cpow_half_re_pos ha
      rw [h, Complex.zero_re] at hre
      exact lt_irrefl 0 hre
    have hs2 : (a ^ (1 / 2 : ℂ)) ^ 2 = a := by
      rw [Complex.cpow_def_of_ne_zero ha0, ← Complex.exp_nat_mul,
        show (2 : ℕ) * (Complex.log a * (1 / 2 : ℂ)) = Complex.log a by push_cast; ring,
        Complex.exp_log ha0]
    rw [gaussHermite_monomial_poly_identity n k ((Finset.mem_range.mp hk).trans_le hnat)
        (a ^ (1 / 2 : ℂ))⁻¹ (κ / (2 * a)),
      Complex.gaussianMoment_eq_complexScaledHermite ha κ γ k, Complex.gaussianMoment_zero ha κ γ,
      Complex.ofReal_pi_div_cpow_half ha, aeval_eq_sum_range' (n := k + 1)
        (by rw [Polynomial.natDegree_complexScaledHermite]; exact Nat.lt_succ_self k)]
    simp_rw [show κ / (2 * a ^ (1 / 2 : ℂ)) = (κ / (2 * a)) * a ^ (1 / 2 : ℂ) by
      calc κ / (2 * a ^ (1 / 2 : ℂ))
          = (κ / (2 * (a ^ (1 / 2 : ℂ)) ^ 2)) * a ^ (1 / 2 : ℂ) := by field_simp [hs_ne]
        _ = (κ / (2 * a)) * a ^ (1 / 2 : ℂ) := by rw [hs2], zsmul_eq_mul, mul_pow]
    have hsum_pow : (∑ r ∈ Finset.range (k + 1), ((complexScaledHermite k).coeff r : ℂ) *
          (κ / (2 * a)) ^ r * ((a ^ (1 / 2 : ℂ))⁻¹) ^ (k - r)) = ((a ^ (1 / 2 : ℂ))⁻¹) ^ k *
        ∑ r ∈ Finset.range (k + 1), ((complexScaledHermite k).coeff r : ℂ) *
          ((κ / (2 * a)) ^ r * (a ^ (1 / 2 : ℂ)) ^ r) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [show ((a ^ (1 / 2 : ℂ))⁻¹) ^ (k - r) =
          ((a ^ (1 / 2 : ℂ))⁻¹) ^ k * (a ^ (1 / 2 : ℂ)) ^ r by
        calc ((a ^ (1 / 2 : ℂ))⁻¹) ^ (k - r)
            = ((a ^ (1 / 2 : ℂ))⁻¹) ^ (k - r) *
                (((a ^ (1 / 2 : ℂ))⁻¹) ^ r * (a ^ (1 / 2 : ℂ)) ^ r) := by
              rw [← mul_pow, inv_mul_cancel₀ hs_ne, one_pow, mul_one]
          _ = ((a ^ (1 / 2 : ℂ))⁻¹) ^ k * (a ^ (1 / 2 : ℂ)) ^ r := by
              rw [← mul_assoc, ← pow_add,
                Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hr))]]
      ring
    rw [hsum_pow, show (2 * a ^ (1 / 2 : ℂ))⁻¹ ^ k = (2 : ℂ)⁻¹ ^ k * ((a ^ (1 / 2 : ℂ))⁻¹) ^ k by
      rw [mul_inv, mul_pow]]
    ring

/-- Closed-form Christoffel weight formula `w_j = 2^{n + 1} n! √π / [H_{n + 1}(x_j)]²` for the
`n`-point Gauss--Hermite quadrature rule. -/
theorem gaussHermiteWeight_formula {n : ℕ} (j : Fin n) :
    Quadrature.physicistsGaussHermiteWeight n j =
      (2 ^ (n + 1) * (n.factorial : ℝ) * Real.sqrt Real.pi) /
        ((Polynomial.physicistsHermiteR (n + 1)).eval
          (Quadrature.physicistsGaussHermiteNode n j)) ^ 2 :=
  Quadrature.physicistsGaussHermiteWeight_eq_div_sq j

/-- Classical `C^{2n}` remainder representation for standard `n`-point Gauss--Hermite quadrature
against `exp (-x²)`. -/
theorem gaussHermite_error_exists (n : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ (2 * n) f)
    (hf_int : Integrable (fun x : ℝ ↦ f x * Real.exp (-x ^ 2))) :
    ∃ ξ : ℝ, ∫ x : ℝ, f x * Real.exp (-x ^ 2) =
      Quadrature.physicistsGaussHermiteEval n f +
        ((n.factorial : ℝ) * Real.sqrt Real.pi / (2 ^ n * ((2 * n).factorial : ℝ))) *
          iteratedDeriv (2 * n) f ξ :=
  Quadrature.integral_mul_exp_neg_sq_eq_physicistsGaussHermiteEval_add n hf hf_int

/-- Classical `C^{2n}` remainder representation for real shifted and scaled `n`-point
Gauss--Hermite quadrature against `exp (-a x² + κ x + γ)` for `0 < a`. -/
theorem gaussHermiteShifted_error_exists {a : ℝ} (ha : 0 < a) (κ γ : ℝ) (n : ℕ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (2 * n) f)
    (hf_int : Integrable (fun x : ℝ ↦ f x * Real.exp (-a * x ^ 2 + κ * x + γ))) :
    ∃ ξ : ℝ, ∫ x : ℝ, f x * Real.exp (-a * x ^ 2 + κ * x + γ) =
      Quadrature.physicistsGaussHermiteShiftedEval n a κ γ f +
        ((n.factorial : ℝ) * Real.sqrt Real.pi / (2 ^ n * ((2 * n).factorial : ℝ))) *
          (Real.exp (κ ^ 2 / (4 * a) + γ) / (a ^ n * Real.sqrt a)) *
          iteratedDeriv (2 * n) f ξ :=
  Quadrature.integral_mul_exp_quadratic_eq_physicistsGaussHermiteShiftedEval_add ha κ γ n hf hf_int

/-- Complex-valued `C^{2n}` remainder formula relating `gaussianIntegral` and
`gaussHermiteShiftedEvalC` for real exponent parameters `0 < a`, `κ, γ : ℝ` and a `C^{2n}` real
integrand `f` extended to `ℂ` by `φ`. -/
theorem gaussHermiteShiftedEvalC_error_exists {a : ℝ} (ha : 0 < a) (κ γ : ℝ) (n : ℕ)
    {φ : ℂ → ℂ} {f : ℝ → ℝ} (hφ : ∀ x : ℝ, φ (x : ℂ) = (f x : ℂ))
    (hf : ContDiff ℝ (2 * n) f)
    (hf_int : Integrable (fun x : ℝ ↦ f x * Real.exp (-a * x ^ 2 + κ * x + γ))) :
    ∃ ξ : ℝ, gaussianIntegral (a : ℂ) (κ : ℂ) (γ : ℂ) (fun x : ℝ ↦ (f x : ℂ)) =
      gaussHermiteShiftedEvalC n (a : ℂ) (κ : ℂ) (γ : ℂ) φ +
        ((((n.factorial : ℝ) * Real.sqrt Real.pi / (2 ^ n * ((2 * n).factorial : ℝ))) *
          (Real.exp (κ ^ 2 / (4 * a) + γ) / (a ^ n * Real.sqrt a)) *
          iteratedDeriv (2 * n) f ξ : ℝ) : ℂ) := by
  obtain ⟨ξ, hξ⟩ := gaussHermiteShifted_error_exists ha κ γ n hf hf_int
  refine ⟨ξ, ?_⟩
  have hof : ((∫ x : ℝ, f x * Real.exp (-a * x ^ 2 + κ * x + γ) : ℝ) : ℂ) =
      ∫ x : ℝ, ((f x * Real.exp (-a * x ^ 2 + κ * x + γ) : ℝ) : ℂ) :=
    (integral_ofReal (𝕜 := ℂ)
      (f := fun x : ℝ ↦ f x * Real.exp (-a * x ^ 2 + κ * x + γ))).symm
  have hint : gaussianIntegral (a : ℂ) (κ : ℂ) (γ : ℂ) (fun x : ℝ ↦ (f x : ℂ)) =
      ((∫ x : ℝ, f x * Real.exp (-a * x ^ 2 + κ * x + γ) : ℝ) : ℂ) := by
    rw [gaussianIntegral_def, hof]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      simp [Complex.paramGaussian_def])
  rw [hint, hξ, Complex.ofReal_add, gaussHermiteShiftedEvalC_ofReal n ha κ γ hφ]

end ComplexGaussHermite

/-! ### 2. Center-Amplitude Gaussian Parametrization and Mixture Initialization -/

section CenterAmplitudeAndInitialization

/-- Center-amplitude parametrization `C * exp (-a (x - ν)²)` of a univariate complex Gaussian with
width parameter `a`, complex center `ν`, and complex amplitude `C`. -/
noncomputable def centerGaussian (a ν C : ℂ) (x : ℝ) : ℂ :=
  C * Complex.exp (-a * ((x : ℂ) - ν) ^ 2)

lemma centerGaussian_def (a ν C : ℂ) (x : ℝ) :
    centerGaussian a ν C x = C * Complex.exp (-a * ((x : ℂ) - ν) ^ 2) := by rfl

@[simp, grind =] lemma centerGaussian_zero_amp (a ν : ℂ) (x : ℝ) :
    centerGaussian a ν 0 x = 0 := by
  simp [centerGaussian_def]

@[simp, grind =] lemma centerGaussian_self (a : ℂ) (ν : ℝ) (C : ℂ) :
    centerGaussian a (ν : ℂ) C ν = C := by
  simp [centerGaussian_def]

/-- Every center-amplitude Gaussian with nonzero amplitude `C ≠ 0` is everywhere nonvanishing. -/
theorem centerGaussian_ne_zero (a ν : ℂ) {C : ℂ} (hC : C ≠ 0) (x : ℝ) :
    centerGaussian a ν C x ≠ 0 := by
  rw [centerGaussian_def]
  exact mul_ne_zero hC (Complex.exp_ne_zero _)

/-- Continuity of `centerGaussian a ν C` on `ℝ`. -/
theorem continuous_centerGaussian (a ν C : ℂ) : Continuous (centerGaussian a ν C) := by
  rw [show centerGaussian a ν C = fun x : ℝ ↦ C * Complex.exp (-a * ((x : ℂ) - ν) ^ 2) from
    funext (centerGaussian_def a ν C)]
  fun_prop

/-- Coordinate map `(a, ν, C) ↦ (a, 2 a ν, -a ν² + log C)` from geometric center-amplitude
Gaussian parameters to polynomial-exponent parameters `(a, κ, γ)`. -/
noncomputable def centerToMomentParam (a ν C : ℂ) : ℂ × ℂ × ℂ :=
  (a, 2 * a * ν, -a * ν ^ 2 + Complex.log C)

lemma centerToMomentParam_def (a ν C : ℂ) :
    centerToMomentParam a ν C = (a, 2 * a * ν, -a * ν ^ 2 + Complex.log C) := by rfl

@[simp, grind =] lemma centerToMomentParam_fst (a ν C : ℂ) :
    (centerToMomentParam a ν C).1 = a := by rfl

@[simp, grind =] lemma centerToMomentParam_snd_fst (a ν C : ℂ) :
    (centerToMomentParam a ν C).2.1 = 2 * a * ν := by rfl

@[simp, grind =] lemma centerToMomentParam_snd_snd (a ν C : ℂ) :
    (centerToMomentParam a ν C).2.2 = -a * ν ^ 2 + Complex.log C := by rfl

/-- Pointwise equivalence between `Complex.paramGaussian` under `centerToMomentParam` and
`centerGaussian` for nonzero amplitude `C ≠ 0`. -/
theorem paramGaussian_centerToMomentParam (a ν : ℂ) {C : ℂ} (hC : C ≠ 0) (x : ℝ) :
    Complex.paramGaussian (centerToMomentParam a ν C).1 (centerToMomentParam a ν C).2.1
        (centerToMomentParam a ν C).2.2 x = centerGaussian a ν C x := by
  rw [centerToMomentParam_def, Complex.paramGaussian_def, centerGaussian_def]
  rw [show -a * (x : ℂ) ^ 2 + 2 * a * ν * (x : ℂ) + (-a * ν ^ 2 + Complex.log C) =
    Complex.log C + -a * ((x : ℂ) - ν) ^ 2 by ring, Complex.exp_add, Complex.exp_log hC]

/-- For `0 < a.re`, `centerGaussian a ν C` belongs to `L²(ℝ, ℂ)`. -/
theorem memLp_centerGaussian {a : ℂ} (ha : 0 < a.re) (ν C : ℂ) :
    MemLp (centerGaussian a ν C) 2 volume := by
  by_cases hC : C = 0
  · subst hC
    exact (MemLp.zero (p := 2) (μ := (volume : Measure ℝ))).ae_eq
      (Filter.Eventually.of_forall fun x ↦ by rw [centerGaussian_def, zero_mul]; rfl)
  · rw [show centerGaussian a ν C = fun x : ℝ ↦
        Complex.paramGaussian (centerToMomentParam a ν C).1
          (centerToMomentParam a ν C).2.1 (centerToMomentParam a ν C).2.2 x from
      funext fun x ↦ (paramGaussian_centerToMomentParam a ν hC x).symm]
    exact Complex.memLp_paramGaussian ha _ _

/-- Canonical `L²(ℝ, ℂ)` element associated to `centerGaussian a ν C` when `0 < a.re`. -/
noncomputable def centerGaussianLp (a ν C : ℂ) (ha : 0 < a.re) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_centerGaussian ha ν C).toLp (centerGaussian a ν C)

lemma centerGaussianLp_def (a ν C : ℂ) (ha : 0 < a.re) :
    centerGaussianLp a ν C ha = (memLp_centerGaussian ha ν C).toLp (centerGaussian a ν C) := by
  rfl

/-- Almost-everywhere evaluation of `centerGaussianLp a ν C ha` as `centerGaussian a ν C`. -/
@[simp] theorem coeFn_centerGaussianLp_ae (a ν C : ℂ) (ha : 0 < a.re) :
    (centerGaussianLp a ν C ha : ℝ → ℂ) =ᵐ[volume] centerGaussian a ν C :=
  (memLp_centerGaussian ha ν C).coeFn_toLp

@[simp, grind =] lemma centerGaussianLp_zero_amp (a ν : ℂ) (ha : 0 < a.re) :
    centerGaussianLp a ν 0 ha = 0 := by
  apply Lp.ext
  filter_upwards [coeFn_centerGaussianLp_ae a ν 0 ha, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)]
    with x hx hz
  rw [hx, hz, Pi.zero_apply, centerGaussian_zero_amp]

/-- Squared `L²(ℝ, ℂ)` norm of `centerGaussianLp (a : ℂ) (ν : ℂ) C` for real width `0 < a` and
real center `ν`. -/
theorem norm_sq_centerGaussianLp {a : ℝ} (ha : 0 < a) (ν : ℝ) (C : ℂ) :
    ‖centerGaussianLp (a : ℂ) (ν : ℂ) C (by simpa using ha)‖ ^ 2 =
      ‖C‖ ^ 2 * Real.sqrt (Real.pi / (2 * a)) := by
  have haC : 0 < (a : ℂ).re := by simpa using ha
  by_cases hC : C = 0
  · subst hC; simp
  · have haM : 0 < (centerToMomentParam (a : ℂ) (ν : ℂ) C).1.re := haC
    have heq : centerGaussianLp (a : ℂ) (ν : ℂ) C haC =
        Complex.paramGaussianLp (centerToMomentParam (a : ℂ) (ν : ℂ) C).1
          (centerToMomentParam (a : ℂ) (ν : ℂ) C).2.1
          (centerToMomentParam (a : ℂ) (ν : ℂ) C).2.2 haM := Lp.ext <| by
      filter_upwards [coeFn_centerGaussianLp_ae (a : ℂ) (ν : ℂ) C haC,
        Complex.coeFn_paramGaussianLp_ae _ _ _ haM] with x h1 h2
      rw [h1, h2, paramGaussian_centerToMomentParam (a : ℂ) (ν : ℂ) hC x]
    have hr1 : (centerToMomentParam (a : ℂ) (ν : ℂ) C).1.re = a := by simp
    have hr2 : (centerToMomentParam (a : ℂ) (ν : ℂ) C).2.1.re = 2 * a * ν := by
      rw [centerToMomentParam_snd_fst,
        show (2 : ℂ) * (a : ℂ) * (ν : ℂ) = ((2 * a * ν : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_re]
    have hr3 : (centerToMomentParam (a : ℂ) (ν : ℂ) C).2.2.re = -a * ν ^ 2 + Real.log ‖C‖ := by
      rw [centerToMomentParam_snd_snd, Complex.add_re, Complex.log_re,
        show -(a : ℂ) * (ν : ℂ) ^ 2 = ((-a * ν ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    rw [heq, norm_sq_paramGaussianLp haM, hr1, hr2, hr3,
      show (2 * (2 * a * ν)) ^ 2 / (8 * a) + 2 * (-a * ν ^ 2 + Real.log ‖C‖) =
        Real.log (‖C‖ ^ 2) by rw [Real.log_pow]; field_simp [ha.ne']; ring,
      Real.exp_log (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hC)), mul_comm]

/-- Integral of `‖centerGaussian (a : ℂ) (ν : ℂ) C x‖ ^ 2` over `ℝ` for `0 < a` and real `ν`. -/
theorem integral_norm_sq_centerGaussian {a : ℝ} (ha : 0 < a) (ν : ℝ) (C : ℂ) :
    ∫ x : ℝ, ‖centerGaussian (a : ℂ) (ν : ℂ) C x‖ ^ 2 =
      ‖C‖ ^ 2 * Real.sqrt (Real.pi / (2 * a)) := by
  have haC : 0 < (a : ℂ).re := by simpa using ha
  let gLp := centerGaussianLp (a : ℂ) (ν : ℂ) C haC
  have hinner : ⟪gLp, gLp⟫_ℂ =
      ((∫ x : ℝ, ‖centerGaussian (a : ℂ) (ν : ℂ) C x‖ ^ 2 : ℝ) : ℂ) := by
    rw [MeasureTheory.L2.inner_def]
    have hcongr : (∫ x : ℝ, ⟪gLp x, gLp x⟫_ℂ) =
        ∫ x : ℝ, ((‖centerGaussian (a : ℂ) (ν : ℂ) C x‖ ^ 2 : ℝ) : ℂ) :=
      integral_congr_ae ((coeFn_centerGaussianLp_ae (a : ℂ) (ν : ℂ) C haC).mono fun x hx ↦ by
        dsimp only
        rw [RCLike.inner_apply, hx, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow])
    rw [hcongr]
    exact integral_ofReal (𝕜 := ℂ)
  have hnorm : ∫ x : ℝ, ‖centerGaussian (a : ℂ) (ν : ℂ) C x‖ ^ 2 = ‖gLp‖ ^ 2 := by
    have hi := congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) gLp)
    rw [hinner, Complex.ofReal_re] at hi
    norm_cast at hi
  rw [hnorm]
  exact norm_sq_centerGaussianLp ha ν C

/-- Pointwise collocation condition at centers `ν : Fin L → ℝ` for initializing the amplitudes
`C : Fin L → ℂ` of an `L`-component center-amplitude Gaussian mixture against target data `ψ₀`. -/
def IsCenterCollocation {L : ℕ} (ψ₀ : ℝ → ℂ) (a : Fin L → ℂ) (ν : Fin L → ℝ)
    (C : Fin L → ℂ) : Prop :=
  ∀ l : Fin L, ψ₀ (ν l) - ∑ j : Fin L, centerGaussian (a j) (ν j : ℂ) (C j) (ν l) = 0

lemma isCenterCollocation_def {L : ℕ} (ψ₀ : ℝ → ℂ) (a : Fin L → ℂ) (ν : Fin L → ℝ)
    (C : Fin L → ℂ) :
    IsCenterCollocation ψ₀ a ν C ↔
      ∀ l : Fin L, ψ₀ (ν l) - ∑ j : Fin L, centerGaussian (a j) (ν j : ℂ) (C j) (ν l) = 0 :=
  Iff.rfl

/-- Unfolded characterization of `IsCenterCollocation` as pointwise interpolation at each center
`ν l`. -/
@[simp, grind =] theorem isCenterCollocation_iff {L : ℕ} (ψ₀ : ℝ → ℂ) (a : Fin L → ℂ)
    (ν : Fin L → ℝ) (C : Fin L → ℂ) :
    IsCenterCollocation ψ₀ a ν C ↔
      ∀ l : Fin L, ∑ j : Fin L, centerGaussian (a j) (ν j : ℂ) (C j) (ν l) = ψ₀ (ν l) := by
  rw [isCenterCollocation_def]
  exact forall_congr' fun l ↦ sub_eq_zero.trans eq_comm

/-- Equivalent `L × L` complex linear system `M *ᵥ C = fun l ↦ ψ₀ (ν l)` characterizing the
center-collocation equations for the Gaussian mixture amplitudes `C`. -/
theorem isCenterCollocation_iff_mulVec {L : ℕ} (ψ₀ : ℝ → ℂ) (a : Fin L → ℂ) (ν : Fin L → ℝ)
    (C : Fin L → ℂ) :
    IsCenterCollocation ψ₀ a ν C ↔
      (Matrix.of fun l j : Fin L ↦
        Complex.exp (-a j * ((ν l : ℂ) - (ν j : ℂ)) ^ 2)).mulVec C = fun l ↦ ψ₀ (ν l) := by
  rw [isCenterCollocation_iff, funext_iff]
  refine forall_congr' fun l ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, centerGaussian_def]
  rw [show (∑ j : Fin L, Complex.exp (-a j * ((ν l : ℂ) - (ν j : ℂ)) ^ 2) * C j) =
      ∑ j : Fin L, C j * Complex.exp (-a j * ((ν l : ℂ) - (ν j : ℂ)) ^ 2) from
    Finset.sum_congr rfl fun j _ ↦ mul_comm _ _]

/-- Refined sub-component center `ν + x_l / √a` obtained by shifting a parent center `ν` by the
`l`-th root of the `m`-th physicists' Hermite polynomial scaled by `√a`. -/
noncomputable def refinedHermiteCenter (a ν : ℝ) (m : ℕ) (l : Fin m) : ℝ :=
  ν + Polynomial.hermiteZero m l / Real.sqrt a

lemma refinedHermiteCenter_def (a ν : ℝ) (m : ℕ) (l : Fin m) :
    refinedHermiteCenter a ν m l = ν + Polynomial.hermiteZero m l / Real.sqrt a := by rfl

/-- For odd sub-component count `2 * k + 1`, the middle refined center coincides with the parent
center `ν`. -/
@[simp, grind =] theorem refinedHermiteCenter_mid_odd (a ν : ℝ) (k : ℕ) :
    refinedHermiteCenter a ν (2 * k + 1) ⟨k, by omega⟩ = ν := by
  rw [refinedHermiteCenter_def, ← Quadrature.physicistsGaussHermiteNode_def,
    Quadrature.physicistsGaussHermiteNode_mid_odd, zero_div, add_zero]

/-- Reflection symmetry of `refinedHermiteCenter` around the parent center `ν`. -/
theorem refinedHermiteCenter_rev (a ν : ℝ) (m : ℕ) (l : Fin m) :
    refinedHermiteCenter a ν m (Fin.rev l) = 2 * ν - refinedHermiteCenter a ν m l := by
  rw [refinedHermiteCenter_def, refinedHermiteCenter_def,
    ← Quadrature.physicistsGaussHermiteNode_def, ← Quadrature.physicistsGaussHermiteNode_def,
    Quadrature.physicistsGaussHermiteNode_rev, neg_div]
  ring

/-- For positive width `0 < a`, the refined Hermite sub-component centers are strictly increasing
with respect to the root index `l : Fin m`. -/
theorem strictMono_refinedHermiteCenter {a : ℝ} (ha : 0 < a) (ν : ℝ) (m : ℕ) :
    StrictMono (refinedHermiteCenter a ν m) := fun _ _ hij ↦ by
  rw [refinedHermiteCenter_def, refinedHermiteCenter_def]
  linarith [div_lt_div_of_pos_right (Polynomial.strictMono_hermiteZero m hij)
    (Real.sqrt_pos.mpr ha)]

end CenterAmplitudeAndInitialization

/-! ### 3. Gaussian-Envelope Polynomial Recursion -/

section GaussianEnvelopePolynomials

/-- Recursive polynomial sequence `P_{m + 1}(X) = 2 a (X - ν) P_m(X) - P_m'(X)` governing repeated
spatial differentiation of a polynomial `P₀` multiplied by a complex Gaussian envelope. -/
noncomputable def gaussianEnvPolyIter (a ν : ℂ) (P₀ : ℂ[X]) : ℕ → ℂ[X]
  | 0 => P₀
  | m + 1 =>
      2 * Polynomial.C a * (Polynomial.X - Polynomial.C ν) * gaussianEnvPolyIter a ν P₀ m -
        Polynomial.derivative (gaussianEnvPolyIter a ν P₀ m)

lemma gaussianEnvPolyIter_def (a ν : ℂ) (P₀ : ℂ[X]) (m : ℕ) :
    gaussianEnvPolyIter a ν P₀ m =
      match m with
      | 0 => P₀
      | k + 1 =>
          2 * Polynomial.C a * (Polynomial.X - Polynomial.C ν) * gaussianEnvPolyIter a ν P₀ k -
            Polynomial.derivative (gaussianEnvPolyIter a ν P₀ k) := by
  cases m <;> rfl

@[simp, grind =] lemma gaussianEnvPolyIter_zero (a ν : ℂ) (P₀ : ℂ[X]) :
    gaussianEnvPolyIter a ν P₀ 0 = P₀ := by rfl

@[simp, grind =] lemma gaussianEnvPolyIter_succ (a ν : ℂ) (P₀ : ℂ[X]) (m : ℕ) :
    gaussianEnvPolyIter a ν P₀ (m + 1) =
      2 * Polynomial.C a * (Polynomial.X - Polynomial.C ν) * gaussianEnvPolyIter a ν P₀ m -
        Polynomial.derivative (gaussianEnvPolyIter a ν P₀ m) := by rfl

private lemma hasDerivAt_eval_mul_centerGaussian (a ν C : ℂ) (Q : ℂ[X]) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Q.eval (x : ℂ) * centerGaussian a ν C x)
      ((Q.derivative.eval (t : ℂ) - 2 * a * ((t : ℂ) - ν) * Q.eval (t : ℂ)) *
        centerGaussian a ν C t) t := by
  have hx : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have hQ : HasDerivAt (fun x : ℝ ↦ Q.eval (x : ℂ)) (Q.derivative.eval (t : ℂ)) t := by
    simpa [Function.comp_def] using (Q.hasDerivAt (t : ℂ)).scomp t hx
  have hG : HasDerivAt (fun x : ℝ ↦ centerGaussian a ν C x)
      (-2 * a * ((t : ℂ) - ν) * centerGaussian a ν C t) t := by
    have hlin : HasDerivAt (fun x : ℝ ↦ ((x : ℂ) - ν) ^ 2) (2 * ((t : ℂ) - ν)) t := by
      simpa using (hx.sub_const ν).fun_pow 2
    have hsq : HasDerivAt (fun x : ℝ ↦ -a * ((x : ℂ) - ν) ^ 2) (-2 * a * ((t : ℂ) - ν)) t :=
      (hlin.const_mul (-a)).congr_deriv (by ring)
    refine (hsq.cexp.const_mul C).congr_deriv ?_
    rw [centerGaussian_def]; ring
  exact (hQ.mul hG).congr_deriv (by ring)

/-- Exact `j`-th spatial derivative identity for a Gaussian-envelope polynomial:
`d^j/dx^j [P₀(x) centerGaussian a ν C x] = (-1)^j P_j(x) centerGaussian a ν C x`. -/
theorem iteratedDeriv_eval_mul_centerGaussian (a ν C : ℂ) (P₀ : ℂ[X]) (j : ℕ) (t : ℝ) :
    iteratedDeriv j (fun x : ℝ ↦ P₀.eval (x : ℂ) * centerGaussian a ν C x) t =
      (-1 : ℂ) ^ j * (gaussianEnvPolyIter a ν P₀ j).eval (t : ℂ) * centerGaussian a ν C t := by
  induction j generalizing t with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv j (fun x : ℝ ↦ P₀.eval (x : ℂ) *
        centerGaussian a ν C x) = fun x : ℝ ↦ (-1 : ℂ) ^ j * ((gaussianEnvPolyIter a ν P₀ j).eval
        (x : ℂ) * centerGaussian a ν C x) from funext fun x ↦ by rw [ih x]; ring,
      deriv_const_mul_field']
    dsimp only
    rw [(hasDerivAt_eval_mul_centerGaussian a ν C (gaussianEnvPolyIter a ν P₀ j) t).deriv,
      gaussianEnvPolyIter_succ]
    simp only [eval_sub, eval_mul, eval_ofNat, eval_C, eval_X, pow_succ]
    ring

/-- For nonzero amplitude `C ≠ 0`, the real zeros of the `j`-th derivative of
`x ↦ P₀.eval (x : ℂ) * centerGaussian a ν C x` coincide with the real zeros of
`gaussianEnvPolyIter a ν P₀ j`. -/
theorem iteratedDeriv_eval_mul_centerGaussian_eq_zero_iff (a ν : ℂ) {C : ℂ} (hC : C ≠ 0)
    (P₀ : ℂ[X]) (j : ℕ) (t : ℝ) :
    iteratedDeriv j (fun x : ℝ ↦ P₀.eval (x : ℂ) * centerGaussian a ν C x) t = 0 ↔
      (gaussianEnvPolyIter a ν P₀ j).eval (t : ℂ) = 0 := by
  rw [iteratedDeriv_eval_mul_centerGaussian]
  simp [mul_eq_zero, pow_ne_zero j (neg_ne_zero.mpr (one_ne_zero : (1 : ℂ) ≠ 0)),
    centerGaussian_ne_zero a ν hC t]

/-- Pure-Gaussian specialization `P₀ = 1`: `gaussianEnvPolyIter (s ^ 2) ν 1 m` equals the scaled
and shifted physicists' Hermite polynomial `s^m H_m(s (X - ν))`. -/
theorem gaussianEnvPolyIter_one_eq_physicistsHermite (s ν : ℂ) (m : ℕ) :
    gaussianEnvPolyIter (s ^ 2) ν 1 m = Polynomial.C (s ^ m) *
      ((physicistsHermite m).map (Int.castRingHom ℂ)).comp
        (Polynomial.C s * (Polynomial.X - Polynomial.C ν)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [gaussianEnvPolyIter_succ, ih, derivative_mul, derivative_C, zero_mul, zero_add]
    have hder : (((physicistsHermite m).map (Int.castRingHom ℂ)).comp
        (Polynomial.C s * (Polynomial.X - Polynomial.C ν))).derivative = Polynomial.C s *
        ((((physicistsHermite m).derivative).map (Int.castRingHom ℂ)).comp
          (Polynomial.C s * (Polynomial.X - Polynomial.C ν))) := by
      rw [derivative_comp, derivative_mul, derivative_C, zero_mul, zero_add, derivative_sub,
        derivative_X, derivative_C, sub_zero, mul_one, ← Polynomial.derivative_map, mul_comm]
    rw [hder, physicistsHermite_succ_eq_two_mul_X_sub_derivative m]
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_ofNat, map_X,
      sub_comp, mul_comp, ofNat_comp, X_comp, pow_succ, Polynomial.C_mul, Polynomial.C_pow]
    ring

/-- Real-root equivalence for the pure-Gaussian envelope recursion (`0 < a`, `ν : ℝ`):
`gaussianEnvPolyIter (a : ℂ) (ν : ℂ) 1 m` vanishes at `x` iff `H_m(√a (x - ν)) = 0`. -/
theorem eval_gaussianEnvPolyIter_one_eq_zero_iff {a : ℝ} (ha : 0 < a) (ν : ℝ) (m : ℕ) (x : ℝ) :
    (gaussianEnvPolyIter (a : ℂ) (ν : ℂ) 1 m).eval (x : ℂ) = 0 ↔
      (Polynomial.physicistsHermiteR m).eval (Real.sqrt a * (x - ν)) = 0 := by
  have hs2 : ((Real.sqrt a : ℂ) ^ 2) = (a : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt ha.le]
  have hs_ne : (Real.sqrt a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha).ne'
  rw [← hs2, gaussianEnvPolyIter_one_eq_physicistsHermite (Real.sqrt a : ℂ) (ν : ℂ) m]
  simp only [eval_mul, eval_C, eval_comp, eval_sub, eval_X, mul_eq_zero, pow_eq_zero_iff',
    hs_ne, false_and, false_or]
  have hcast : (((physicistsHermite m).map (Int.castRingHom ℂ)).eval
      ((Real.sqrt a : ℂ) * ((x : ℂ) - (ν : ℂ)))) =
      (((Polynomial.physicistsHermiteR m).eval (Real.sqrt a * (x - ν)) : ℝ) : ℂ) := by
    rw [Polynomial.eval_physicistsHermiteR, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
      Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    change (((physicistsHermite m).map (Int.castRingHom ℂ)).eval
        (Complex.ofRealHom (Real.sqrt a * (x - ν)))) = Complex.ofRealHom
      (((physicistsHermite m).map (Int.castRingHom ℝ)).eval (Real.sqrt a * (x - ν)))
    rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂]; rfl
  rw [hcast, Complex.ofReal_eq_zero]

/-- For `0 < a` and `C ≠ 0`, the `m`-th derivative of `centerGaussian (a : ℂ) (ν : ℂ) C` vanishes
at every shifted/scaled Hermite zero `ν + Polynomial.hermiteZero m l / Real.sqrt a`. -/
theorem iteratedDeriv_centerGaussian_hermiteZero {a : ℝ} (ha : 0 < a) (ν : ℝ) {C : ℂ} (hC : C ≠ 0)
    (m : ℕ) (l : Fin m) :
    iteratedDeriv m (centerGaussian (a : ℂ) (ν : ℂ) C)
        (ν + Polynomial.hermiteZero m l / Real.sqrt a) = 0 := by
  rw [show centerGaussian (a : ℂ) (ν : ℂ) C = fun x : ℝ ↦ (1 : ℂ[X]).eval (x : ℂ) *
      centerGaussian (a : ℂ) (ν : ℂ) C x from funext fun x ↦ by simp,
    iteratedDeriv_eval_mul_centerGaussian_eq_zero_iff (a : ℂ) (ν : ℂ) hC 1 m,
    eval_gaussianEnvPolyIter_one_eq_zero_iff ha ν m,
    show Real.sqrt a * (ν + Polynomial.hermiteZero m l / Real.sqrt a - ν) =
      Polynomial.hermiteZero m l by field_simp [(Real.sqrt_pos.mpr ha).ne']; ring]
  exact Polynomial.eval_hermiteZero m l

/-- For `0 < a` and `C ≠ 0`, the `m`-th derivative of `centerGaussian (a : ℂ) (ν : ℂ) C` vanishes
at every refined Hermite sub-component center `refinedHermiteCenter a ν m l`. -/
theorem iteratedDeriv_centerGaussian_refinedHermiteCenter {a : ℝ} (ha : 0 < a) (ν : ℝ)
    {C : ℂ} (hC : C ≠ 0) (m : ℕ) (l : Fin m) :
    iteratedDeriv m (centerGaussian (a : ℂ) (ν : ℂ) C) (refinedHermiteCenter a ν m l) = 0 := by
  rw [refinedHermiteCenter_def]
  exact iteratedDeriv_centerGaussian_hermiteZero ha ν hC m l

end GaussianEnvelopePolynomials

end Papers.arxiv_2607_15086
