module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiran Adhikari, "Certified Fidelity
   Susceptibility from Classical Shadows", arXiv:2608.24732, https://arxiv.org/abs/2608.24732.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2608_24732.Krylov
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Residual Representation and Geometric Convergence of the Krylov Hierarchy

This module formalizes Section 3.1 and Appendix B (`sec:convergence`) of Kiran Adhikari,
*Certified Fidelity Susceptibility from Classical Shadows* (`arXiv:2608.24732`).

## Main definitions

* `admissibleResidualPolys`: the class `Q_{n+1} = {q ∈ ℝ[x] | deg q ≤ n + 1, q(0) = 1, q'(0) = 0}`
  (Eq. (B4)).
* `convergenceTheta`, `convergenceRho`: the hyperbolic Chebyshev rate parameters
  `θ_φ = ln((√κ_φ + 1) / (√κ_φ - 1)) = 2 artanh(κ_φ^{-1/2})` and
  `ρ_φ = e^{-θ_φ} = (√κ_φ - 1) / (√κ_φ + 1)` (Eq. (B10)).
* `krylovDepthBudget`: the explicit worst-case Krylov depth
  `n_ε = ⌈(√κ_φ / 2) ln(16 κ_φ² / (e² ε))⌉` (Eq. (B23)).

## Main results

* `isLeast_residual_integral`, `chiF_sub_chiFApprox_eq_sInf_residual_integral`:
  Lemma 3 (`lem:residual`, Eq. (B5)), proving
  `χ_F - χ_F^{(n)} = min_{q ∈ Q_{n+1}} ∫_{Δ_φ}^{Λ_φ} x⁻² q(x)² dμ(x)`.
* `geometric_convergence_cosh`, `geometric_convergence`:
  Theorem 4 (`thm:geometric-convergence-main` and `thm:geometric-convergence`, Eqs. (17), (B11)),
  proving `(χ_F - χ_F^{(n)}) / χ_F ≤ (1 + n √κ_φ)² / cosh²(n θ_φ) ≤ 4 (1 + n √κ_φ)² ρ_φ^{2n}`.
* `relative_error_le_of_krylovDepthBudget`, `krylovDepthBudget_le_linear_log`,
  `hankelMatrix_max_moment_index`:
  Corollary 5 (`cor:krylov-depth-main` and `cor:moment-budget`, Eqs. (18), (B23)–(B24)).
-/

public section

namespace Papers.arxiv_2608_24732

open Matrix Polynomial MeasureTheory
open scoped InnerProductSpace BigOperators

section AdmissiblePolys

/-- The class of admissible residual polynomials (Eq. (B4)):
`Q_{n+1} = {q ∈ ℝ[x] | deg q ≤ n + 1, q(0) = 1, q'(0) = 0}`. -/
def admissibleResidualPolys (n : ℕ) : Set (Polynomial ℝ) :=
  {q | q.natDegree ≤ n + 1 ∧ q.eval 0 = 1 ∧ q.derivative.eval 0 = 0}

/-- Membership characterization of `admissibleResidualPolys` in terms of coefficients. -/
theorem mem_admissibleResidualPolys_iff {n : ℕ} {q : Polynomial ℝ} :
    q ∈ admissibleResidualPolys n ↔ q.natDegree ≤ n + 1 ∧ q.coeff 0 = 1 ∧ q.coeff 1 = 0 := by
  unfold admissibleResidualPolys
  simp only [Set.mem_ofPred_eq, ← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_derivative, zero_add, Nat.cast_zero, mul_one]

/-- The Chebyshev convergence rate `θ(κ) = ln((√κ + 1) / (√κ - 1))` (Eq. (B10)). -/
noncomputable def convergenceTheta (κ : ℝ) : ℝ :=
  Real.log ((Real.sqrt κ + 1) / (Real.sqrt κ - 1))

/-- The geometric contraction factor `ρ(κ) = (√κ - 1) / (√κ + 1)` (Eq. (B10)). -/
noncomputable def convergenceRho (κ : ℝ) : ℝ :=
  (Real.sqrt κ - 1) / (Real.sqrt κ + 1)

/-- The worst-case sufficient Krylov-depth budget
`n_ε = ⌈(√κ / 2) ln(16 κ² / (e² ε))⌉` (Eq. (B23)). -/
noncomputable def krylovDepthBudget (κ ε : ℝ) : ℕ :=
  Nat.ceil ((Real.sqrt κ / 2) * Real.log (16 * κ ^ 2 / (Real.exp 1 ^ 2 * ε)))

/-- `θ(κ) = 2 artanh(κ^{-1/2})` for `κ > 1` (Eq. (B10)). -/
theorem convergenceTheta_eq_two_mul_artanh {κ : ℝ} (hκ : 1 < κ) :
    convergenceTheta κ = 2 * Real.artanh (Real.sqrt κ)⁻¹ := by
  have hs : 1 < Real.sqrt κ := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hκ
  have hs0 : 0 < Real.sqrt κ := lt_trans zero_lt_one hs
  have hu : (Real.sqrt κ)⁻¹ ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor
    · linarith [inv_pos.mpr hs0]
    · exact inv_le_one_of_one_le₀ hs.le
  rw [Real.artanh_eq_half_log hu]
  unfold convergenceTheta
  have hfrac : (1 + (Real.sqrt κ)⁻¹) / (1 - (Real.sqrt κ)⁻¹) =
      (Real.sqrt κ + 1) / (Real.sqrt κ - 1) := by
    have hsne : Real.sqrt κ ≠ 0 := hs0.ne'
    have hsubne : Real.sqrt κ - 1 ≠ 0 := sub_ne_zero.mpr hs.ne'
    have h1sub : 1 - (Real.sqrt κ)⁻¹ ≠ 0 := by
      intro h
      have h1 : (Real.sqrt κ)⁻¹ = 1 := by linarith
      have h2 : Real.sqrt κ = 1 := inv_eq_one.mp h1
      linarith
    field_simp [hsne, hsubne, h1sub]
  rw [hfrac]
  ring

/-- `θ(κ) > 0` for `κ > 1`. -/
theorem convergenceTheta_pos {κ : ℝ} (hκ : 1 < κ) : 0 < convergenceTheta κ := by
  have hs : 1 < Real.sqrt κ := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hκ
  unfold convergenceTheta
  apply Real.log_pos
  rw [one_lt_div (by linarith)]
  linarith

private lemma one_lt_sqrt_of_one_lt {κ : ℝ} (hκ : 1 < κ) : 1 < Real.sqrt κ := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one hκ

private lemma exp_convergenceTheta {κ : ℝ} (hκ : 1 < κ) :
    Real.exp (convergenceTheta κ) = (Real.sqrt κ + 1) / (Real.sqrt κ - 1) := by
  have hs := one_lt_sqrt_of_one_lt hκ
  unfold convergenceTheta
  exact Real.exp_log (div_pos (by linarith) (by linarith))

/-- `e^{-θ(κ)} = ρ(κ)` for `κ > 1` (Eq. (B10)). -/
theorem exp_neg_convergenceTheta {κ : ℝ} (hκ : 1 < κ) :
    Real.exp (-convergenceTheta κ) = convergenceRho κ := by
  rw [Real.exp_neg, exp_convergenceTheta hκ, inv_div]
  rfl

/-- `cosh(θ(κ)) = (κ + 1) / (κ - 1)` for `κ > 1` (Eq. (B13)). -/
theorem cosh_convergenceTheta {κ : ℝ} (hκ : 1 < κ) :
    Real.cosh (convergenceTheta κ) = (κ + 1) / (κ - 1) := by
  have hs := one_lt_sqrt_of_one_lt hκ
  have hsq : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt (le_trans zero_le_one hκ.le)
  rw [Real.cosh_eq, exp_convergenceTheta hκ, exp_neg_convergenceTheta hκ]
  unfold convergenceRho
  have h1 : Real.sqrt κ - 1 ≠ 0 := by linarith
  have h2 : Real.sqrt κ + 1 ≠ 0 := by linarith
  have h3 : κ - 1 ≠ 0 := by linarith
  field_simp [h1, h2, h3]
  nlinarith [hsq]

/-- `sinh(θ(κ)) = 2 √κ / (κ - 1)` for `κ > 1`. -/
theorem sinh_convergenceTheta {κ : ℝ} (hκ : 1 < κ) :
    Real.sinh (convergenceTheta κ) = 2 * Real.sqrt κ / (κ - 1) := by
  have hs := one_lt_sqrt_of_one_lt hκ
  have hsq : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt (le_trans zero_le_one hκ.le)
  rw [Real.sinh_eq, exp_convergenceTheta hκ, exp_neg_convergenceTheta hκ]
  unfold convergenceRho
  have h1 : Real.sqrt κ - 1 ≠ 0 := by linarith
  have h2 : Real.sqrt κ + 1 ≠ 0 := by linarith
  have h3 : κ - 1 ≠ 0 := by linarith
  field_simp [h1, h2, h3]
  nlinarith [hsq]

/-- Lower bound `2 / √κ ≤ θ(κ)` for `κ > 1` (from `artanh u ≥ u` on `[0, 1)`). -/
theorem two_div_sqrt_le_convergenceTheta {κ : ℝ} (hκ : 1 < κ) :
    2 / Real.sqrt κ ≤ convergenceTheta κ := by
  have hs : 1 < Real.sqrt κ := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hκ
  have hs0 : 0 < Real.sqrt κ := lt_trans zero_lt_one hs
  set u : ℝ := (Real.sqrt κ)⁻¹
  have hu0 : 0 < u := inv_pos.mpr hs0
  have hu1 : u < 1 := inv_lt_one_of_one_lt₀ hs
  have hartanh : u ≤ Real.artanh u := by
    let g : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - 2 * t
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) u,
        HasDerivAt g (2 * t ^ 2 / (1 - t ^ 2)) t := by
      intro t ht
      have h1p : 0 < 1 + t := by linarith [ht.1]
      have h1m : 0 < 1 - t := by linarith [ht.2, hu1]
      have hd1 : HasDerivAt (fun x => 1 + x) 1 t := (hasDerivAt_id' t).const_add 1
      have hd2 : HasDerivAt (fun x => 1 - x) (-1) t := by
        simpa only [zero_sub] using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
      have hq : HasDerivAt (fun x => (1 + x) / (1 - x))
          ((1 * (1 - t) - (1 + t) * -1) / (1 - t) ^ 2) t :=
        hd1.fun_div hd2 h1m.ne'
      have hlog : HasDerivAt (fun x => Real.log ((1 + x) / (1 - x)))
          (((1 * (1 - t) - (1 + t) * -1) / (1 - t) ^ 2) / ((1 + t) / (1 - t))) t :=
        hq.log (div_pos h1p h1m).ne'
      have hlin : HasDerivAt (fun x => 2 * x) 2 t := by
        simpa only [mul_one] using (hasDerivAt_id' t).const_mul (2 : ℝ)
      have hsub := hlog.fun_sub hlin
      have hval : (1 * (1 - t) - (1 + t) * -1) / (1 - t) ^ 2 / ((1 + t) / (1 - t)) - 2 =
          2 * t ^ 2 / (1 - t ^ 2) := by
        have h1m2 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2, hu1]
        field_simp [h1p.ne', h1m.ne', h1m2]
        ring
      simpa only [g, hval] using hsub
    have hmono : MonotoneOn g (Set.Icc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
      · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : t ∈ Set.Icc 0 u := interior_subset ht
        rw [(hderiv t ht').deriv]
        have h1m2 : 0 < 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2, hu1]
        exact div_nonneg (by positivity) h1m2.le
    have hge := hmono ⟨le_refl 0, hu0.le⟩ ⟨hu0.le, le_refl u⟩ hu0.le
    have hg0 : g 0 = 0 := by simp only [g, add_zero, sub_zero, div_one, Real.log_one, mul_zero,
      sub_self]
    rw [hg0] at hge
    rw [Real.artanh_eq_half_log ⟨by linarith, hu1.le⟩]
    dsimp only [g] at hge
    linarith
  rw [convergenceTheta_eq_two_mul_artanh hκ, div_eq_mul_inv]
  linarith

/-- Uniform Chebyshev bound `|T_n(u)| ≤ 1` for `u ∈ [-1, 1]`. -/
theorem abs_chebyshevT_eval_le_one (n : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.Chebyshev.T ℝ (n : ℤ)).eval u| ≤ 1 := by
  have hcos : Real.cos (Real.arccos u) = u := Real.cos_arccos hu.1 hu.2
  rw [← hcos, Polynomial.Chebyshev.T_real_cos]
  exact Real.abs_cos_le_one _

/-- Hyperbolic derivative identity for Chebyshev polynomials:
`T_n'(cosh θ) = n sinh(n θ) / sinh θ` for `θ ≠ 0`. -/
theorem deriv_chebyshevT_cosh (n : ℕ) {θ : ℝ} (hθ : θ ≠ 0) :
    (Polynomial.Chebyshev.T ℝ (n : ℤ)).derivative.eval (Real.cosh θ) =
      (n : ℝ) * Real.sinh ((n : ℝ) * θ) / Real.sinh θ := by
  have heq : ∀ t : ℝ, (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (Real.cosh t) =
      Real.cosh ((n : ℝ) * t) := by
    intro t
    simpa only [Int.cast_natCast] using Polynomial.Chebyshev.T_real_cosh (n := (n : ℤ)) (θ := t)
  have hL : HasDerivAt (fun t => (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (Real.cosh t))
      ((Polynomial.Chebyshev.T ℝ (n : ℤ)).derivative.eval (Real.cosh θ) * Real.sinh θ) θ :=
    (Polynomial.hasDerivAt _ _).comp θ (Real.hasDerivAt_cosh θ)
  have hR : HasDerivAt (fun t => Real.cosh ((n : ℝ) * t))
      (Real.sinh ((n : ℝ) * θ) * (n : ℝ)) θ := by
    have hmul : HasDerivAt (fun t : ℝ => (n : ℝ) * t) (n : ℝ) θ := by
      simpa only [mul_one] using (hasDerivAt_id' θ).const_mul (n : ℝ)
    exact (Real.hasDerivAt_cosh _).comp θ hmul
  have huniq := hL.unique (hR.congr_of_eventuallyEq (Filter.Eventually.of_forall heq))
  have hsinh : Real.sinh θ ≠ 0 := by
    have h := Real.sinh_strictMono.injective.ne hθ
    rwa [Real.sinh_zero] at h
  rw [eq_div_iff hsinh]
  linarith

end AdmissiblePolys

section Convergence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Helper evaluating a polynomial-weighted residual vector in the eigenbasis. -/
private lemma norm_sq_sub_lincomb_eq_spectral_sum {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (j₀ : ι) (H_I : Matrix ι ι ℂ) (hgap : ∀ j ≠ j₀, groundEnergy hH j₀ < hH.eigenvalues j)
    {n : ℕ} (c : Fin n → ℂ) :
    ‖invResponseVec hH j₀ H_I - ∑ k : Fin n, c k • krylovVec hH j₀ H_I k.val‖ ^ 2 =
      ∑ j ∈ Finset.univ.erase j₀,
        ‖⟪hH.eigenvectorBasis j, toEuclideanCLM (𝕜 := ℂ) H_I (groundState hH j₀)⟫_ℂ‖ ^ 2 /
          (hH.eigenvalues j - groundEnergy hH j₀) ^ 2 *
          ‖(1 : ℂ) - ∑ k : Fin n,
            c k * ((hH.eigenvalues j - groundEnergy hH j₀ : ℝ) : ℂ) ^ (k.val + 2)‖ ^ 2 := by
  let v : EuclideanSpace ℂ ι :=
    invResponseVec hH j₀ H_I - ∑ k : Fin n, c k • krylovVec hH j₀ H_I k.val
  rw [← hH.eigenvectorBasis.sum_sq_norm_inner_right v,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  have h0 : ⟪hH.eigenvectorBasis j₀, v⟫_ℂ = 0 := by
    simp only [v, inner_sub_right, inner_sum, inner_smul_right, ← groundState_eq_eigenvectorBasis,
      inner_groundState_invResponseVec, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [inner_groundState_krylovVec, mul_zero]
  rw [h0, norm_zero, sq, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
  let e : ℝ := hH.eigenvalues j - groundEnergy hH j₀
  have he_ne : (e : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (hgap j hjne).ne'
  have hkj : ∀ k : Fin n, ⟪hH.eigenvectorBasis j, krylovVec hH j₀ H_I k.val⟫_ℂ =
      ((e ^ (k.val + 1) : ℝ) : ℂ) *
        ⟪hH.eigenvectorBasis j, toEuclideanCLM (𝕜 := ℂ) H_I (groundState hH j₀)⟫_ℂ := fun k =>
    inner_eigenvectorBasis_krylovVec hH j₀ H_I hjne k.val
  have hvj : ⟪hH.eigenvectorBasis j, v⟫_ℂ =
      (((e⁻¹ : ℝ) : ℂ) *
        ⟪hH.eigenvectorBasis j, toEuclideanCLM (𝕜 := ℂ) H_I (groundState hH j₀)⟫_ℂ) *
        ((1 : ℂ) - ∑ k : Fin n, c k * (e : ℂ) ^ (k.val + 2)) := by
    simp only [v, inner_sub_right, inner_sum, inner_smul_right,
      inner_eigenvectorBasis_invResponseVec hH j₀ H_I hjne, hkj]
    rw [mul_sub, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.ofReal_inv, Complex.ofReal_pow]
    have hpow : (e : ℂ)⁻¹ * (e : ℂ) ^ (k.val + 2) = (e : ℂ) ^ (k.val + 1) := by
      rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ he_ne, one_mul]
    calc c k * ((e : ℂ) ^ (k.val + 1) *
            ⟪hH.eigenvectorBasis j, toEuclideanCLM (𝕜 := ℂ) H_I (groundState hH j₀)⟫_ℂ)
        = ((e : ℂ)⁻¹ * (e : ℂ) ^ (k.val + 2)) * (c k *
            ⟪hH.eigenvectorBasis j, toEuclideanCLM (𝕜 := ℂ) H_I (groundState hH j₀)⟫_ℂ) := by
          rw [hpow]; ring
      _ = (e : ℂ)⁻¹ *
            ⟪hH.eigenvectorBasis j, toEuclideanCLM (𝕜 := ℂ) H_I (groundState hH j₀)⟫_ℂ *
            (c k * (e : ℂ) ^ (k.val + 2)) := by ring
  rw [hvj, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow,
    sq_abs, inv_pow, inv_mul_eq_div]

/-- **Lemma 3 (`lem:residual`, Eq. (B5))**:
the order-`n` Krylov truncation error equals the attained minimum of
`∫_{Δ_φ}^{Λ_φ} x⁻² q(x)² dμ(x)` over all admissible residual polynomials `q ∈ Q_{n+1}`. -/
theorem isLeast_residual_integral {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (hgap : ∀ j ≠ j₀, groundEnergy hH j₀ < hH.eigenvalues j)
    (hact : (activeExcited hH j₀ H_I).Nonempty) (n : ℕ) :
    IsLeast
      ((fun q : Polynomial ℝ =>
          ∫ x in Set.Icc (responseMinGap hH j₀ H_I hact) (responseMaxGap hH j₀ H_I hact),
            x⁻¹ ^ 2 * q.eval x ^ 2 ∂(responseMeasure hH j₀ H_I)) '' admissibleResidualPolys n)
      (fidelitySusceptibility hH j₀ H_I - chiFApprox hH j₀ H_I n) := by
  -- Helper evaluating the integral of x⁻² q(x)² for any real polynomial q
  have hint_eq : ∀ q : Polynomial ℝ,
      ∫ x in Set.Icc (responseMinGap hH j₀ H_I hact) (responseMaxGap hH j₀ H_I hact),
          x⁻¹ ^ 2 * q.eval x ^ 2 ∂(responseMeasure hH j₀ H_I) =
        ∑ j ∈ Finset.univ.erase j₀,
          ‖⟪hH.eigenvectorBasis j, toEuclideanCLM (𝕜 := ℂ) H_I (groundState hH j₀)⟫_ℂ‖ ^ 2 /
            (hH.eigenvalues j - groundEnergy hH j₀) ^ 2 *
            q.eval (hH.eigenvalues j - groundEnergy hH j₀) ^ 2 := by
    intro q
    rw [setIntegral_Icc_responseMeasure hH j₀ H_I hact]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inv_pow, div_eq_mul_inv]
    ring
  -- Helper converting any q ∈ Q_{n+1} to its coefficient vector c_k = -q.coeff (k + 2)
  have hpoly_val : ∀ (q : Polynomial ℝ), q ∈ admissibleResidualPolys n → ∀ x : ℝ,
      q.eval x = 1 - ∑ k : Fin n, (-q.coeff (k.val + 2)) * x ^ (k.val + 2) := by
    intro q hq x
    obtain ⟨hdeg, hc0, hc1⟩ := mem_admissibleResidualPolys_iff.mp hq
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg),
      Finset.sum_range_succ', Finset.sum_range_succ', hc0, hc1]
    simp only [pow_zero, mul_one, pow_one, zero_mul, add_zero, zero_add]
    rw [← Fin.sum_univ_eq_sum_range (fun k => q.coeff (k + 2) * x ^ (k + 2))]
    simp only [neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add, add_comm]
  have hlower : ∀ q ∈ admissibleResidualPolys n,
      fidelitySusceptibility hH j₀ H_I - chiFApprox hH j₀ H_I n ≤
        ∫ x in Set.Icc (responseMinGap hH j₀ H_I hact) (responseMaxGap hH j₀ H_I hact),
          x⁻¹ ^ 2 * q.eval x ^ 2 ∂(responseMeasure hH j₀ H_I) := by
    intro q hq
    let c : Fin n → ℂ := fun k => ((-q.coeff (k.val + 2) : ℝ) : ℂ)
    let v : EuclideanSpace ℂ ι := ∑ k : Fin n, c k • krylovVec hH j₀ H_I k.val
    have hv_mem : v ∈ krylovSubspace hH j₀ H_I n :=
      Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ (krylovVec_mem_krylovSubspace hH j₀ H_I k.isLt)
    have hmin := (isLeast_norm_sub_sq_krylovSubspace hH j₀ H_I n).2 ⟨v, hv_mem, rfl⟩
    rw [chiF_sub_chiFApprox_eq_norm_sq hH j₀ H_I n, hint_eq q]
    refine hmin.trans (le_of_eq ?_)
    dsimp only [v]
    rw [norm_sq_sub_lincomb_eq_spectral_sum hH j₀ H_I hgap c]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    let e := hH.eigenvalues j - groundEnergy hH j₀
    have heval : ((q.eval e : ℝ) : ℂ) = (1 : ℂ) - ∑ k : Fin n, c k * (e : ℂ) ^ (k.val + 2) := by
      rw [hpoly_val q hq e]
      push_cast [c]
      rfl
    rw [← heval, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  -- Attainment: express P_n |y⟩ as ∑ z_k |v_k⟩ and take real parts c_k = Re(z_k)
  have hmem : krylovProj hH j₀ H_I n (invResponseVec hH j₀ H_I) ∈
      krylovSubspace hH j₀ H_I n := krylovProj_mem hH j₀ H_I n _
  obtain ⟨z, hz_eq⟩ := (mem_krylovSubspace_iff_exists_fun hH j₀ H_I).mp hmem
  have hz : krylovProj hH j₀ H_I n (invResponseVec hH j₀ H_I) =
      ∑ k : Fin n, z k • krylovVec hH j₀ H_I k.val := hz_eq.symm
  let qR : Polynomial ℝ := 1 - ∑ k : Fin n, Polynomial.C (z k).re * Polynomial.X ^ (k.val + 2)
  have hqR_mem : qR ∈ admissibleResidualPolys n := by
    rw [mem_admissibleResidualPolys_iff]
    refine ⟨?_, ?_, ?_⟩
    · refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · simp only [Polynomial.natDegree_one, Nat.zero_le]
      · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
        refine le_trans (Polynomial.natDegree_mul_le) ?_
        simp only [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]
        omega
    · have hsum0 :
          (∑ k : Fin n, Polynomial.C (z k).re * Polynomial.X ^ (k.val + 2)).coeff 0 = 0 := by
        change Polynomial.lcoeff ℝ 0 _ = 0
        rw [map_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        change (Polynomial.C (z k).re * Polynomial.X ^ (k.val + 2)).coeff 0 = 0
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr (by omega)]
      simp only [qR, Polynomial.coeff_sub, Polynomial.coeff_one, ↓reduceIte, hsum0, sub_zero]
    · have hsum1 :
          (∑ k : Fin n, Polynomial.C (z k).re * Polynomial.X ^ (k.val + 2)).coeff 1 = 0 := by
        change Polynomial.lcoeff ℝ 1 _ = 0
        rw [map_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        change (Polynomial.C (z k).re * Polynomial.X ^ (k.val + 2)).coeff 1 = 0
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr (by omega)]
      simp only [qR, Polynomial.coeff_sub, Polynomial.coeff_one, Nat.one_ne_zero, ↓reduceIte,
        hsum1, sub_zero]
  have hqR_le : ∫ x in Set.Icc (responseMinGap hH j₀ H_I hact) (responseMaxGap hH j₀ H_I hact),
        x⁻¹ ^ 2 * qR.eval x ^ 2 ∂(responseMeasure hH j₀ H_I) ≤
      fidelitySusceptibility hH j₀ H_I - chiFApprox hH j₀ H_I n := by
    rw [hint_eq qR, chiF_sub_chiFApprox_eq_norm_sq hH j₀ H_I n, hz,
      norm_sq_sub_lincomb_eq_spectral_sum hH j₀ H_I hgap z]
    refine Finset.sum_le_sum fun j _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (sq_nonneg _) (sq_nonneg _))
    let e := hH.eigenvalues j - groundEnergy hH j₀
    have hre : ((1 : ℂ) - ∑ k : Fin n, z k * (e : ℂ) ^ (k.val + 2)).re = qR.eval e := by
      have heval_sum :
          (∑ k : Fin n, Polynomial.C (z k).re * Polynomial.X ^ (k.val + 2)).eval e =
            ∑ k : Fin n, (z k).re * e ^ (k.val + 2) := by
        change Polynomial.evalRingHom e _ = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
      rw [Polynomial.eval_sub, Polynomial.eval_one, heval_sum, Complex.sub_re, Complex.one_re,
        Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Complex.ofReal_pow, mul_comm, Complex.re_ofReal_mul, mul_comm]
    rw [← hre, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [sq_nonneg ((1 : ℂ) - ∑ k : Fin n, z k * (e : ℂ) ^ (k.val + 2)).im]
  have hqR_eq : ∫ x in Set.Icc (responseMinGap hH j₀ H_I hact) (responseMaxGap hH j₀ H_I hact),
        x⁻¹ ^ 2 * qR.eval x ^ 2 ∂(responseMeasure hH j₀ H_I) =
      fidelitySusceptibility hH j₀ H_I - chiFApprox hH j₀ H_I n :=
    le_antisymm hqR_le (hlower qR hqR_mem)
  refine ⟨⟨qR, hqR_mem, hqR_eq⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact hlower q hq

/-- `sInf` form of Lemma 3 (`lem:residual`, Eq. (B5)). -/
theorem chiF_sub_chiFApprox_eq_sInf_residual_integral {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (j₀ : ι) (H_I : Matrix ι ι ℂ) (hgap : ∀ j ≠ j₀, groundEnergy hH j₀ < hH.eigenvalues j)
    (hact : (activeExcited hH j₀ H_I).Nonempty) (n : ℕ) :
    fidelitySusceptibility hH j₀ H_I - chiFApprox hH j₀ H_I n =
      sInf ((fun q : Polynomial ℝ =>
          ∫ x in Set.Icc (responseMinGap hH j₀ H_I hact) (responseMaxGap hH j₀ H_I hact),
            x⁻¹ ^ 2 * q.eval x ^ 2 ∂(responseMeasure hH j₀ H_I)) '' admissibleResidualPolys n) :=
  (isLeast_residual_integral hH j₀ H_I hgap hact n).csInf_eq.symm

/-- **Theorem 4 (Sharp hyperbolic form, `thm:geometric-convergence`, Eq. (B11))**:
for `κ_φ > 1` and every `n : ℕ` (in particular every `n ≥ 1`),
`(χ_F - χ_F^{(n)}) / χ_F ≤ (1 + n √κ_φ)² / cosh²(n θ_φ)`. -/
theorem geometric_convergence_cosh {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (hgap : ∀ j ≠ j₀, groundEnergy hH j₀ < hH.eigenvalues j)
    (hact : (activeExcited hH j₀ H_I).Nonempty)
    (hκ : 1 < responseCondNum hH j₀ H_I hact) (n : ℕ) :
    (fidelitySusceptibility hH j₀ H_I - chiFApprox hH j₀ H_I n) /
        fidelitySusceptibility hH j₀ H_I ≤
      (1 + (n : ℝ) * Real.sqrt (responseCondNum hH j₀ H_I hact)) ^ 2 /
        Real.cosh ((n : ℝ) * convergenceTheta (responseCondNum hH j₀ H_I hact)) ^ 2 := by
  let Δ := responseMinGap hH j₀ H_I hact
  let Λ := responseMaxGap hH j₀ H_I hact
  let κ := responseCondNum hH j₀ H_I hact
  let θ := convergenceTheta κ
  have hΔpos : 0 < Δ := responseMinGap_pos hH j₀ H_I hgap hact
  have hκ_eq : κ = Λ / Δ := responseCondNum_eq_div hH j₀ H_I hact
  have hΛgt : Δ < Λ := by
    have h1 : 1 < Λ / Δ := hκ_eq ▸ hκ
    exact (one_lt_div hΔpos).mp h1
  have hdiff_pos : 0 < Λ - Δ := sub_pos.mpr hΛgt
  have hdiff_eq : Λ - Δ = Δ * (κ - 1) := by
    rw [hκ_eq]
    field_simp [hΔpos.ne']
  have hθ_pos : 0 < θ := convergenceTheta_pos hκ
  have hcosh_pos : 0 < Real.cosh ((n : ℝ) * θ) := Real.cosh_pos _
  -- Step 1: Construct affine map w(x) = (Λ + Δ - 2x) / (Λ - Δ) and normalized Chebyshev φ_n
  let w : Polynomial ℝ :=
    Polynomial.C ((Λ + Δ) / (Λ - Δ)) - Polynomial.C (2 / (Λ - Δ)) * Polynomial.X
  let z : ℝ := (Λ + Δ) / (Λ - Δ)
  have hz_eq : z = (κ + 1) / (κ - 1) := by
    dsimp only [z]
    rw [hκ_eq]
    have hκne : Λ / Δ - 1 ≠ 0 := by
      have : 1 < Λ / Δ := hκ_eq ▸ hκ
      linarith
    field_simp [hΔpos.ne', hdiff_pos.ne', hκne]
  have hz_cosh : z = Real.cosh θ := by
    rw [hz_eq, cosh_convergenceTheta hκ]
  have hw0 : w.eval 0 = z := by
    simp only [w, z, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, mul_zero, sub_zero]
  have hw_Icc : ∀ x ∈ Set.Icc Δ Λ, w.eval x ∈ Set.Icc (-1 : ℝ) 1 := by
    intro x hx
    simp only [w, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
    have hmul : 2 / (Λ - Δ) * x = (2 * x) / (Λ - Δ) := by ring
    rw [hmul, ← sub_div]
    constructor
    · rw [le_div_iff₀ hdiff_pos]
      linarith [hx.2]
    · rw [div_le_iff₀ hdiff_pos]
      linarith [hx.1]
  have hTn_z : (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval z = Real.cosh ((n : ℝ) * θ) := by
    rw [hz_cosh]
    simpa only [Int.cast_natCast] using Polynomial.Chebyshev.T_real_cosh (n := (n : ℤ)) (θ := θ)
  let φ : Polynomial ℝ :=
    Polynomial.C ((Real.cosh ((n : ℝ) * θ))⁻¹) * (Polynomial.Chebyshev.T ℝ (n : ℤ)).comp w
  let α : ℝ := -(φ.derivative.eval 0)
  let q : Polynomial ℝ := φ * (1 + Polynomial.C α * Polynomial.X)
  -- Step 2: Verify q ∈ Q_{n+1}
  have hφ0 : φ.eval 0 = 1 := by
    simp only [φ, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, hw0, hTn_z,
      inv_mul_cancel₀ hcosh_pos.ne']
  have hdeg_w : w.natDegree ≤ 1 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · simp only [Polynomial.natDegree_C, Nat.zero_le]
    · refine le_trans Polynomial.natDegree_mul_le ?_
      simp only [Polynomial.natDegree_C, Polynomial.natDegree_X, zero_add, le_refl]
  have hdeg_T : (Polynomial.Chebyshev.T ℝ (n : ℤ)).natDegree ≤ n := by
    rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
  have hdeg_φ : φ.natDegree ≤ n := by
    refine le_trans Polynomial.natDegree_mul_le ?_
    simp only [Polynomial.natDegree_C, zero_add]
    refine le_trans Polynomial.natDegree_comp_le ?_
    simpa only [mul_one] using Nat.mul_le_mul hdeg_T hdeg_w
  have hq_mem : q ∈ admissibleResidualPolys n := by
    refine ⟨?_, ?_, ?_⟩
    · refine le_trans Polynomial.natDegree_mul_le ?_
      have hlin : (1 + Polynomial.C α * Polynomial.X).natDegree ≤ 1 := by
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · simp only [Polynomial.natDegree_one, Nat.zero_le]
        · refine le_trans Polynomial.natDegree_mul_le ?_
          simp only [Polynomial.natDegree_C, Polynomial.natDegree_X, zero_add, le_refl]
      omega
    · simp only [q, Polynomial.eval_mul, hφ0, Polynomial.eval_add, Polynomial.eval_one,
        Polynomial.eval_C, Polynomial.eval_X, mul_zero, add_zero, mul_one]
    · simp only [q, Polynomial.derivative_mul, Polynomial.derivative_add,
        Polynomial.derivative_one, Polynomial.derivative_X,
        zero_add, mul_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
        Polynomial.eval_C, Polynomial.eval_X, mul_zero, add_zero, hφ0, α]
      ring
  -- Step 3: Bound 0 ≤ α and α * Λ ≤ n * √κ
  have hw_deriv : w.derivative.eval 0 = -(2 / (Λ - Δ)) := by
    simp only [w, Polynomial.derivative_sub, Polynomial.derivative_C,
      Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one, zero_sub,
      Polynomial.eval_neg, Polynomial.eval_C]
  have hα_eq : α = (2 / (Λ - Δ)) *
      ((Polynomial.Chebyshev.T ℝ (n : ℤ)).derivative.eval z / Real.cosh ((n : ℝ) * θ)) := by
    dsimp only [α, φ]
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_comp, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_comp, hw0, hw_deriv]
    ring
  have hderiv_ratio :
      0 ≤ (Polynomial.Chebyshev.T ℝ (n : ℤ)).derivative.eval z / Real.cosh ((n : ℝ) * θ) ∧
      (Polynomial.Chebyshev.T ℝ (n : ℤ)).derivative.eval z / Real.cosh ((n : ℝ) * θ) ≤
        (n : ℝ) * (κ - 1) / (2 * Real.sqrt κ) := by
    rw [hz_cosh, deriv_chebyshevT_cosh n hθ_pos.ne', sinh_convergenceTheta hκ]
    have hsinh_nonneg : 0 ≤ Real.sinh ((n : ℝ) * θ) :=
      Real.sinh_nonneg_iff.mpr (by positivity)
    have hsinh_le : Real.sinh ((n : ℝ) * θ) ≤ Real.cosh ((n : ℝ) * θ) :=
      (Real.sinh_lt_cosh _).le
    have hsqpos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr (lt_trans zero_lt_one hκ)
    have hκ1 : 0 < κ - 1 := sub_pos.mpr hκ
    constructor
    · positivity
    · have hdiv : (n : ℝ) * Real.sinh ((n : ℝ) * θ) / (2 * Real.sqrt κ / (κ - 1)) /
          Real.cosh ((n : ℝ) * θ) =
          (Real.sinh ((n : ℝ) * θ) / Real.cosh ((n : ℝ) * θ)) *
            ((n : ℝ) * (κ - 1) / (2 * Real.sqrt κ)) := by
        field_simp [hsqpos.ne', hκ1.ne', hcosh_pos.ne']
      rw [hdiv]
      have htanh : Real.sinh ((n : ℝ) * θ) / Real.cosh ((n : ℝ) * θ) ≤ 1 :=
        (div_le_one hcosh_pos).mpr hsinh_le
      have hrhs_nn : 0 ≤ (n : ℝ) * (κ - 1) / (2 * Real.sqrt κ) := by positivity
      calc (Real.sinh ((n : ℝ) * θ) / Real.cosh ((n : ℝ) * θ)) *
            ((n : ℝ) * (κ - 1) / (2 * Real.sqrt κ))
          ≤ 1 * ((n : ℝ) * (κ - 1) / (2 * Real.sqrt κ)) :=
            mul_le_mul_of_nonneg_right htanh hrhs_nn
        _ = (n : ℝ) * (κ - 1) / (2 * Real.sqrt κ) := one_mul _
  have hα_nonneg : 0 ≤ α := by
    rw [hα_eq]
    exact mul_nonneg (by positivity) hderiv_ratio.1
  have hαΛ_le : α * Λ ≤ (n : ℝ) * Real.sqrt κ := by
    have hα_le : α ≤ (n : ℝ) / (Δ * Real.sqrt κ) := by
      rw [hα_eq]
      have h1 : (2 / (Λ - Δ)) *
          ((Polynomial.Chebyshev.T ℝ (n : ℤ)).derivative.eval z / Real.cosh ((n : ℝ) * θ)) ≤
          (2 / (Λ - Δ)) * ((n : ℝ) * (κ - 1) / (2 * Real.sqrt κ)) :=
        mul_le_mul_of_nonneg_left hderiv_ratio.2 (by positivity)
      refine h1.trans (le_of_eq ?_)
      rw [hdiff_eq]
      have hκ1 : κ - 1 ≠ 0 := sub_ne_zero.mpr hκ.ne'
      have hsq : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.mpr (lt_trans zero_lt_one hκ)).ne'
      field_simp [hΔpos.ne', hκ1, hsq]
    have hΛpos : 0 ≤ Λ := (lt_trans hΔpos hΛgt).le
    have hmul : α * Λ ≤ (n : ℝ) / (Δ * Real.sqrt κ) * Λ :=
      mul_le_mul_of_nonneg_right hα_le hΛpos
    refine hmul.trans (le_of_eq ?_)
    have hsq : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.mpr (lt_trans zero_lt_one hκ)).ne'
    have hsq2 : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt (lt_trans zero_lt_one hκ).le
    have hΛeq : Λ = κ * Δ := by
      rw [hκ_eq, div_mul_cancel₀ _ hΔpos.ne']
    rw [hΛeq]
    field_simp [hΔpos.ne', hsq]
    nlinarith [hsq2]
  -- Step 4: Uniform bound on |q(x)| over [Δ, Λ]
  have hq_bound : ∀ x ∈ Set.Icc Δ Λ,
      |q.eval x| ≤ (1 + (n : ℝ) * Real.sqrt κ) / Real.cosh ((n : ℝ) * θ) := by
    intro x hx
    have hφ_le : |φ.eval x| ≤ (Real.cosh ((n : ℝ) * θ))⁻¹ := by
      simp only [φ, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, abs_mul,
        abs_of_pos (inv_pos.mpr hcosh_pos)]
      have hT := abs_chebyshevT_eval_le_one n (hw_Icc x hx)
      calc (Real.cosh ((n : ℝ) * θ))⁻¹ * |(Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (w.eval x)|
          ≤ (Real.cosh ((n : ℝ) * θ))⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hT (inv_nonneg.mpr hcosh_pos.le)
        _ = (Real.cosh ((n : ℝ) * θ))⁻¹ := mul_one _
    have hfac_pos : 0 ≤ 1 + α * x := by
      have hx0 : 0 ≤ x := le_trans hΔpos.le hx.1
      nlinarith
    have hfac_le : 1 + α * x ≤ 1 + (n : ℝ) * Real.sqrt κ := by
      have h1 : α * x ≤ α * Λ := mul_le_mul_of_nonneg_left hx.2 hα_nonneg
      linarith
    simp only [q, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_X, abs_mul, abs_of_nonneg hfac_pos]
    rw [div_eq_inv_mul]
    exact mul_le_mul hφ_le hfac_le hfac_pos (inv_nonneg.mpr hcosh_pos.le)
  -- Step 5: Plug q into Lemma 3 and divide by χ_F > 0
  have hchi_pos : 0 < fidelitySusceptibility hH j₀ H_I :=
    fidelitySusceptibility_pos hH j₀ H_I hgap hact
  have hres := (isLeast_residual_integral hH j₀ H_I hgap hact n).2 ⟨q, hq_mem, rfl⟩
  dsimp only at hres
  rw [setIntegral_Icc_responseMeasure hH j₀ H_I hact] at hres
  have hnum_le : fidelitySusceptibility hH j₀ H_I - chiFApprox hH j₀ H_I n ≤
      ((1 + (n : ℝ) * Real.sqrt κ) / Real.cosh ((n : ℝ) * θ)) ^ 2 *
        fidelitySusceptibility hH j₀ H_I := by
    refine hres.trans ?_
    rw [fidelitySusceptibility_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    by_cases hzero : ⟪hH.eigenvectorBasis j, toEuclideanCLM (𝕜 := ℂ) H_I (groundState hH j₀)⟫_ℂ = 0
    · simp only [hzero, norm_zero, sq, mul_zero, zero_mul, zero_div, le_refl]
    · have hjact : j ∈ activeExcited hH j₀ H_I :=
        (mem_activeExcited_iff hH j₀ H_I).mpr ⟨(Finset.mem_erase.mp hj).1, hzero⟩
      have hmem := excitation_mem_Icc_responseGap hH j₀ H_I hact hjact
      have hqb := hq_bound _ hmem
      have hsq : q.eval (hH.eigenvalues j - groundEnergy hH j₀) ^ 2 ≤
          ((1 + (n : ℝ) * Real.sqrt κ) / Real.cosh ((n : ℝ) * θ)) ^ 2 := by
        rw [← sq_abs (q.eval _)]
        exact pow_le_pow_left₀ (abs_nonneg _) hqb 2
      have hwt : 0 ≤ ‖⟪hH.eigenvectorBasis j,
          toEuclideanCLM (𝕜 := ℂ) H_I (groundState hH j₀)⟫_ℂ‖ ^ 2 /
          (hH.eigenvalues j - groundEnergy hH j₀) ^ 2 :=
        div_nonneg (sq_nonneg _) (sq_nonneg _)
      calc ‖⟪hH.eigenvectorBasis j, toEuclideanCLM (𝕜 := ℂ) H_I (groundState hH j₀)⟫_ℂ‖ ^ 2 *
            ((hH.eigenvalues j - groundEnergy hH j₀)⁻¹ ^ 2 *
              q.eval (hH.eigenvalues j - groundEnergy hH j₀) ^ 2)
          = (‖⟪hH.eigenvectorBasis j, toEuclideanCLM (𝕜 := ℂ) H_I (groundState hH j₀)⟫_ℂ‖ ^ 2 /
              (hH.eigenvalues j - groundEnergy hH j₀) ^ 2) *
              q.eval (hH.eigenvalues j - groundEnergy hH j₀) ^ 2 := by
            rw [inv_pow, div_eq_mul_inv]; ring
        _ ≤ (‖⟪hH.eigenvectorBasis j, toEuclideanCLM (𝕜 := ℂ) H_I (groundState hH j₀)⟫_ℂ‖ ^ 2 /
              (hH.eigenvalues j - groundEnergy hH j₀) ^ 2) *
              ((1 + (n : ℝ) * Real.sqrt κ) / Real.cosh ((n : ℝ) * θ)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq hwt
        _ = _ := mul_comm _ _
  rw [div_le_iff₀ hchi_pos, ← div_pow]
  exact hnum_le

/-- **Theorem 4 (Geometric rate form, `thm:geometric-convergence-main` Eq. (17) and
`thm:geometric-convergence` Eq. (B11))**:
for `κ_φ > 1` and every `n : ℕ` (in particular every `n ≥ 1`),
`(χ_F - χ_F^{(n)}) / χ_F ≤ 4 (1 + n √κ_φ)² ρ_φ^{2n}`. -/
theorem geometric_convergence {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (hgap : ∀ j ≠ j₀, groundEnergy hH j₀ < hH.eigenvalues j)
    (hact : (activeExcited hH j₀ H_I).Nonempty)
    (hκ : 1 < responseCondNum hH j₀ H_I hact) (n : ℕ) :
    (fidelitySusceptibility hH j₀ H_I - chiFApprox hH j₀ H_I n) /
        fidelitySusceptibility hH j₀ H_I ≤
      4 * (1 + (n : ℝ) * Real.sqrt (responseCondNum hH j₀ H_I hact)) ^ 2 *
        convergenceRho (responseCondNum hH j₀ H_I hact) ^ (2 * n) := by
  let κ := responseCondNum hH j₀ H_I hact
  let θ := convergenceTheta κ
  have h1 := geometric_convergence_cosh hH j₀ H_I hgap hact hκ n
  refine h1.trans ?_
  have hcosh_ge : (1 / 2 : ℝ) * Real.exp ((n : ℝ) * θ) ≤ Real.cosh ((n : ℝ) * θ) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-((n : ℝ) * θ))]
  have hexp_pos : 0 < (1 / 2 : ℝ) * Real.exp ((n : ℝ) * θ) := by positivity
  have hcosh_sq : (1 / 4 : ℝ) * Real.exp ((n : ℝ) * θ) ^ 2 ≤ Real.cosh ((n : ℝ) * θ) ^ 2 := by
    have hsq := pow_le_pow_left₀ hexp_pos.le hcosh_ge 2
    linarith [show ((1 / 2 : ℝ) * Real.exp ((n : ℝ) * θ)) ^ 2 =
      (1 / 4 : ℝ) * Real.exp ((n : ℝ) * θ) ^ 2 by ring]
  have hinv_le : (Real.cosh ((n : ℝ) * θ) ^ 2)⁻¹ ≤ 4 * Real.exp (-θ) ^ (2 * n) := by
    have hpos_lhs : 0 < (1 / 4 : ℝ) * Real.exp ((n : ℝ) * θ) ^ 2 := by positivity
    have hinv := inv_anti₀ hpos_lhs hcosh_sq
    refine hinv.trans (le_of_eq ?_)
    have hexp_eq : Real.exp ((n : ℝ) * θ) ^ 2 = Real.exp (2 * (n : ℝ) * θ) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hrhs_eq : Real.exp (-θ) ^ (2 * n) = (Real.exp (2 * (n : ℝ) * θ))⁻¹ := by
      rw [Real.exp_neg, inv_pow, ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    rw [hexp_eq, hrhs_eq]
    have hne : Real.exp (2 * (n : ℝ) * θ) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hne]
  rw [← exp_neg_convergenceTheta hκ, div_eq_mul_inv]
  have hfac := mul_le_mul_of_nonneg_left hinv_le
    (sq_nonneg (1 + (n : ℝ) * Real.sqrt κ))
  linarith

/-- **Corollary 5 (Part 1, `cor:moment-budget`, Eq. (B23))**:
for `ε ∈ (0, 1)` and `κ_φ > 1`, every Krylov order `n ≥ n_ε = krylovDepthBudget κ_φ ε`
guarantees `(χ_F - χ_F^{(n)}) / χ_F ≤ ε`. -/
theorem relative_error_le_of_krylovDepthBudget {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (hgap : ∀ j ≠ j₀, groundEnergy hH j₀ < hH.eigenvalues j)
    (hact : (activeExcited hH j₀ H_I).Nonempty)
    (hκ : 1 < responseCondNum hH j₀ H_I hact) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {n : ℕ} (hn : krylovDepthBudget (responseCondNum hH j₀ H_I hact) ε ≤ n) :
    (fidelitySusceptibility hH j₀ H_I - chiFApprox hH j₀ H_I n) /
        fidelitySusceptibility hH j₀ H_I ≤ ε := by
  let κ := responseCondNum hH j₀ H_I hact
  let θ := convergenceTheta κ
  have hθ_pos : 0 < θ := convergenceTheta_pos hκ
  have hsq_gt : 1 < Real.sqrt κ := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hκ
  have hsq_pos : 0 < Real.sqrt κ := lt_trans zero_lt_one hsq_gt
  have he_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have harg_gt : 1 < 16 * κ ^ 2 / (Real.exp 1 ^ 2 * ε) := by
    rw [one_lt_div (by positivity)]
    have he2 : Real.exp 1 ^ 2 < 9 := by nlinarith [Real.exp_pos 1]
    have hκ2 : 1 < κ ^ 2 := by nlinarith
    nlinarith
  have hlog_pos : 0 < Real.log (16 * κ ^ 2 / (Real.exp 1 ^ 2 * ε)) := Real.log_pos harg_gt
  have hn_real : (Real.sqrt κ / 2) * Real.log (16 * κ ^ 2 / (Real.exp 1 ^ 2 * ε)) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn_real
  have hn1 : 1 ≤ n := by
    have : (0 : ℕ) < n := Nat.cast_pos.mp hn_pos_real
    omega
  -- Step 1: 4 (1 + n √κ)² ρ^{2n} ≤ 16 κ n² e^{-2nθ}
  have hgeom := geometric_convergence hH j₀ H_I hgap hact hκ n
  rw [← exp_neg_convergenceTheta hκ] at hgeom
  have h1n : 1 + (n : ℝ) * Real.sqrt κ ≤ 2 * (n : ℝ) * Real.sqrt κ := by
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    nlinarith
  have hstep1 : 4 * (1 + (n : ℝ) * Real.sqrt κ) ^ 2 * Real.exp (-θ) ^ (2 * n) ≤
      16 * κ * ((n : ℝ) * Real.exp (-((n : ℝ) * θ / 2))) ^ 2 * Real.exp (-((n : ℝ) * θ)) := by
    have hsq_le : (1 + (n : ℝ) * Real.sqrt κ) ^ 2 ≤ (2 * (n : ℝ) * Real.sqrt κ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1n 2
    have hmul : 4 * (1 + (n : ℝ) * Real.sqrt κ) ^ 2 * Real.exp (-θ) ^ (2 * n) ≤
        4 * (2 * (n : ℝ) * Real.sqrt κ) ^ 2 * Real.exp (-θ) ^ (2 * n) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq_le (by norm_num : (0 : ℝ) ≤ 4))
        (pow_nonneg (Real.exp_pos (-θ)).le (2 * n))
    refine hmul.trans (le_of_eq ?_)
    have hexp_eq : Real.exp (-θ) ^ (2 * n) =
        Real.exp (-((n : ℝ) * θ / 2)) ^ 2 * Real.exp (-((n : ℝ) * θ)) := by
      rw [← Real.exp_nat_mul, sq, ← Real.exp_add, ← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp_eq, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (lt_trans zero_lt_one hκ).le]
    ring
  -- Step 2: n e^{-nθ/2} ≤ 2 / (e θ) via e^u ≥ e * u (from u - 1 + 1 ≤ e^{u - 1})
  have hmax : (n : ℝ) * Real.exp (-((n : ℝ) * θ / 2)) ≤ 2 / (Real.exp 1 * θ) := by
    have hadd := Real.add_one_le_exp ((n : ℝ) * θ / 2 - 1)
    have hsimp : (n : ℝ) * θ / 2 - 1 + 1 = (n : ℝ) * θ / 2 := by ring
    rw [hsimp, Real.exp_sub] at hadd
    have hmul : (n : ℝ) * θ / 2 * Real.exp 1 ≤ Real.exp ((n : ℝ) * θ / 2) :=
      (le_div_iff₀ (Real.exp_pos 1)).mp hadd
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    nlinarith
  have hstep2 : 16 * κ * ((n : ℝ) * Real.exp (-((n : ℝ) * θ / 2))) ^ 2 *
        Real.exp (-((n : ℝ) * θ)) ≤
      (64 * κ / (Real.exp 1 ^ 2 * θ ^ 2)) * Real.exp (-((n : ℝ) * θ)) := by
    have hsq := pow_le_pow_left₀ (by positivity) hmax 2
    have hmul : 16 * κ * ((n : ℝ) * Real.exp (-((n : ℝ) * θ / 2))) ^ 2 *
          Real.exp (-((n : ℝ) * θ)) ≤
        16 * κ * (2 / (Real.exp 1 * θ)) ^ 2 * Real.exp (-((n : ℝ) * θ)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 16 * κ))
        (Real.exp_pos (-((n : ℝ) * θ))).le
    refine hmul.trans (le_of_eq ?_)
    have hene : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    field_simp [hene, hθ_pos.ne']
    ring
  -- Step 3: θ ≥ 2 / √κ implies θ⁻² ≤ κ / 4 and n θ ≥ ln(16 κ² / (e² ε))
  have hθ_ge : 2 / Real.sqrt κ ≤ θ := two_div_sqrt_le_convergenceTheta hκ
  have hθ2_le : 64 * κ / (Real.exp 1 ^ 2 * θ ^ 2) ≤ 16 * κ ^ 2 / Real.exp 1 ^ 2 := by
    have hsq_ge : (2 / Real.sqrt κ) ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ (by positivity) hθ_ge 2
    have hκpos : 0 < κ := lt_trans zero_lt_one hκ
    have h4div : (2 / Real.sqrt κ) ^ 2 = 4 / κ := by
      rw [div_pow, Real.sq_sqrt hκpos.le]; norm_num
    rw [h4div] at hsq_ge
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : 4 ≤ θ ^ 2 * κ := (div_le_iff₀ hκpos).mp hsq_ge
    calc 64 * κ * Real.exp 1 ^ 2
        = 16 * κ * Real.exp 1 ^ 2 * 4 := by ring
      _ ≤ 16 * κ * Real.exp 1 ^ 2 * (θ ^ 2 * κ) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = 16 * κ ^ 2 * (Real.exp 1 ^ 2 * θ ^ 2) := by ring
  have hnθ : Real.log (16 * κ ^ 2 / (Real.exp 1 ^ 2 * ε)) ≤ (n : ℝ) * θ := by
    have h1 : (Real.sqrt κ / 2) * Real.log (16 * κ ^ 2 / (Real.exp 1 ^ 2 * ε)) * (2 / Real.sqrt κ) ≤
        (n : ℝ) * θ :=
      mul_le_mul hn_real hθ_ge (by positivity) (by positivity)
    refine le_trans (le_of_eq ?_) h1
    field_simp [hsq_pos.ne']
  have hexp_le : Real.exp (-((n : ℝ) * θ)) ≤ Real.exp 1 ^ 2 * ε / (16 * κ ^ 2) := by
    have hneg : -((n : ℝ) * θ) ≤ -Real.log (16 * κ ^ 2 / (Real.exp 1 ^ 2 * ε)) :=
      neg_le_neg hnθ
    calc Real.exp (-((n : ℝ) * θ))
        ≤ Real.exp (-Real.log (16 * κ ^ 2 / (Real.exp 1 ^ 2 * ε))) := Real.exp_le_exp.mpr hneg
      _ = (Real.exp (Real.log (16 * κ ^ 2 / (Real.exp 1 ^ 2 * ε))))⁻¹ := Real.exp_neg _
      _ = Real.exp 1 ^ 2 * ε / (16 * κ ^ 2) := by rw [Real.exp_log (by positivity), inv_div]
  calc (fidelitySusceptibility hH j₀ H_I - chiFApprox hH j₀ H_I n) /
          fidelitySusceptibility hH j₀ H_I
      ≤ (64 * κ / (Real.exp 1 ^ 2 * θ ^ 2)) * Real.exp (-((n : ℝ) * θ)) :=
        hgeom.trans (hstep1.trans hstep2)
    _ ≤ (16 * κ ^ 2 / Real.exp 1 ^ 2) * Real.exp (-((n : ℝ) * θ)) :=
        mul_le_mul_of_nonneg_right hθ2_le (Real.exp_pos _).le
    _ ≤ (16 * κ ^ 2 / Real.exp 1 ^ 2) * (Real.exp 1 ^ 2 * ε / (16 * κ ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = ε := by
        have he2 : Real.exp 1 ^ 2 ≠ 0 := pow_ne_zero 2 (Real.exp_pos 1).ne'
        have hκ0 : κ ≠ 0 := (lt_trans zero_lt_one hκ).ne'
        have hκ2 : 16 * κ ^ 2 ≠ 0 := by positivity
        field_simp [he2, hκ0, hκ2]

/-- **Corollary 5 (Asymptotic scaling, `cor:krylov-depth-main` & `cor:moment-budget`)**:
explicit `O(√κ (ln κ + ln ε⁻¹))` upper bound on `n_ε`. -/
theorem krylovDepthBudget_le_linear_log {κ ε : ℝ} (hκ : 1 < κ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (krylovDepthBudget κ ε : ℝ) ≤
      Real.sqrt κ * (Real.log κ + (1 / 2 : ℝ) * Real.log ε⁻¹ + 1) + 1 := by
  unfold krylovDepthBudget
  have hsq_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr (lt_trans zero_lt_one hκ)
  have harg_pos : 0 < 16 * κ ^ 2 / (Real.exp 1 ^ 2 * ε) := by positivity
  have hlt : (Nat.ceil ((Real.sqrt κ / 2) *
        Real.log (16 * κ ^ 2 / (Real.exp 1 ^ 2 * ε))) : ℝ) ≤
      (Real.sqrt κ / 2) * Real.log (16 * κ ^ 2 / (Real.exp 1 ^ 2 * ε)) + 1 := by
    have hnn : 0 ≤ (Real.sqrt κ / 2) * Real.log (16 * κ ^ 2 / (Real.exp 1 ^ 2 * ε)) := by
      have he_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have harg_gt : 1 < 16 * κ ^ 2 / (Real.exp 1 ^ 2 * ε) := by
        rw [one_lt_div (by positivity)]
        have he2 : Real.exp 1 ^ 2 < 9 := by nlinarith [Real.exp_pos 1]
        have hκ2 : 1 < κ ^ 2 := by nlinarith
        nlinarith
      exact mul_nonneg (by positivity) (Real.log_pos harg_gt).le
    exact (Nat.ceil_lt_add_one hnn).le
  refine hlt.trans ?_
  have hlog_split : Real.log (16 * κ ^ 2 / (Real.exp 1 ^ 2 * ε)) =
      Real.log (16 / Real.exp 1 ^ 2) + 2 * Real.log κ + Real.log ε⁻¹ := by
    have heq : 16 * κ ^ 2 / (Real.exp 1 ^ 2 * ε) = (16 / Real.exp 1 ^ 2) * κ ^ 2 * ε⁻¹ := by
      have he2 : Real.exp 1 ^ 2 ≠ 0 := pow_ne_zero 2 (Real.exp_pos 1).ne'
      field_simp [he2, hε0.ne']
    rw [heq, Real.log_mul (by positivity) (inv_pos.mpr hε0).ne',
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat]
  have hconst_le : Real.log (16 / Real.exp 1 ^ 2) ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ (by positivity)]
    have he4 : 16 ≤ Real.exp 2 * Real.exp 1 ^ 2 := by
      have he2 : (2 : ℝ) < Real.exp 1 := by
        have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
        linarith
      rw [show Real.exp 2 = Real.exp 1 ^ 2 by rw [sq, ← Real.exp_add]; norm_num]
      have he2_sq : (4 : ℝ) < Real.exp 1 ^ 2 := by nlinarith [Real.exp_pos 1]
      nlinarith
    exact he4
  rw [hlog_split]
  nlinarith

/-- **Corollary 5 (Part 2, `cor:moment-budget`, Eq. (B24))**:
the order-`n` Hankel matrix `Γ_n` and moment vector `m_n` require moments only up to
`k_max = 2n`, attained at `i = j = n - 1` for `n ≥ 1`. -/
theorem hankelMatrix_max_moment_index {n : ℕ} (hn : 1 ≤ n) :
    (∀ i j : Fin n, i.val + j.val + 2 ≤ 2 * n) ∧
      (∀ i : Fin n, i.val ≤ 2 * n) ∧
      ∃ i j : Fin n, i.val + j.val + 2 = 2 * n := by
  refine ⟨fun i j => by omega, fun i => by omega, ?_⟩
  refine ⟨⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩, ?_⟩
  dsimp only
  omega

end Convergence

end Papers.arxiv_2608_24732
