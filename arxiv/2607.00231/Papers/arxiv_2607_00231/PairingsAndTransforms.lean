module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roozbeh Gharakhloo, Nicholas S. Witte, "The
   $2j-k$ and $j-2k$ Bi-orthogonal Polynomials on the Unit Circle: Further Properties and
   Riemann-Hilbert Characterizations", arXiv:2607.00231, https://arxiv.org/abs/2607.00231.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.CircleCauchyTransform
public import Papers.arxiv_2607_00231.Polynomials

import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Slanted Pairings, Circle Moments, Reproducing Kernels, and Cauchy Transforms

Algebraic and unit-circle slanted pairings, moment calculus (`circleMoment`), reproducing kernels
(`reproducingKernel`), mixed moment integrals (`mixedMomentIntegral`), and associated
Cauchy-type transforms (`assocG`, `assocH`, `uCoeff`, `hHatCoeff`), following Gharakhloo and
Witte (`arXiv:2607.00231v1`).

## Main declarations

* `slantedPairingPQ`, `slantedPairingRS`: algebraic slanted bilinear pairings over a commutative
  ring and their index-reversal duality.
* `circleMoment`, `circleSlantedPairingPQ`, `circleSlantedPairingRS`: unit-circle moments via
  `Complex.circleFourierCoeff` and integral pairings agreeing with `slantedPairingPQ`/`RS`.
* `reproducingKernel`, `mixedMomentIntegral`: $2j-k$ reproducing kernel $K_n(z, w_0; r)$ and
  mixed moment integral $\mathscr{I}_{n,m}^{(k)}(r)$.
* `assocG`, `assocH`, `uCoeff`, `hHatCoeff`: associated transforms $G_n(z; r)$, $H_n(z; s)$ and
  their expansion coefficients $\mathfrak{u}_n^{(s)}$, $\widehat{H}_n(s)$.

## Source correspondence

* Section 1 Eqs. (6)–(7): `slantedPairingPQ`, `slantedPairingRS`,
  `circleSlantedPairingPQ`, `circleSlantedPairingRS`.
* Section 1 Eqs. (21)–(22), (50): `assocG`, `assocH`, `reproducingKernel`.
* Section 3 Eq. (103), Section 7: `mixedMomentIntegral`, `uCoeff`, `hHatCoeff`.
-/

public section

open MeasureTheory Metric Set

namespace Papers.arxiv_2607_00231

/-! ### Algebraic Slanted Pairings -/

section AlgebraicPairings

variable {R : Type*} [CommRing R]

/-- The algebraic $2j-k$ slanted bilinear pairing
$\langle f, g \rangle_r^{(2j-k)} = \sum_{k,j} f_k g_j w_{2j - k + r}$. -/
noncomputable def slantedPairingPQ (w : ℤ → R) (r : ℤ) (f g : Polynomial R) : R :=
  f.sum fun k a ↦ g.sum fun j b ↦ a * b * w (2 * (j : ℤ) - (k : ℤ) + r)

/-- Definitional formula for `slantedPairingPQ`. -/
theorem slantedPairingPQ_def (w : ℤ → R) (r : ℤ) (f g : Polynomial R) :
    slantedPairingPQ w r f g =
      f.sum fun k a ↦ g.sum fun j b ↦ a * b * w (2 * (j : ℤ) - (k : ℤ) + r) := by
  unfold slantedPairingPQ; rfl

@[simp, grind =] theorem slantedPairingPQ_zero_left (w : ℤ → R) (r : ℤ) (g : Polynomial R) :
    slantedPairingPQ w r 0 g = 0 := by
  simp [slantedPairingPQ_def]

@[simp, grind =] theorem slantedPairingPQ_zero_right (w : ℤ → R) (r : ℤ) (f : Polynomial R) :
    slantedPairingPQ w r f 0 = 0 := by
  simp [slantedPairingPQ_def, Polynomial.sum]

theorem slantedPairingPQ_add_left (w : ℤ → R) (r : ℤ) (f₁ f₂ g : Polynomial R) :
    slantedPairingPQ w r (f₁ + f₂) g =
      slantedPairingPQ w r f₁ g + slantedPairingPQ w r f₂ g := by
  simp only [slantedPairingPQ_def]
  rw [Polynomial.sum_add_index _ _ _ (fun _ ↦ by simp [Polynomial.sum]) (fun k a b ↦ by
    simp only [Polynomial.sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring)]

theorem slantedPairingPQ_add_right (w : ℤ → R) (r : ℤ) (f g₁ g₂ : Polynomial R) :
    slantedPairingPQ w r f (g₁ + g₂) =
      slantedPairingPQ w r f g₁ + slantedPairingPQ w r f g₂ := by
  simp only [slantedPairingPQ_def]
  have h1 : ∀ k a, (g₁ + g₂).sum (fun j b ↦ a * b * w (2 * (j : ℤ) - (k : ℤ) + r)) =
      g₁.sum (fun j b ↦ a * b * w (2 * (j : ℤ) - (k : ℤ) + r)) +
        g₂.sum (fun j b ↦ a * b * w (2 * (j : ℤ) - (k : ℤ) + r)) := fun k a ↦
    Polynomial.sum_add_index _ _ _ (fun _ ↦ by simp) (fun j b₁ b₂ ↦ by ring)
  simp_rw [h1]
  exact Finset.sum_add_distrib

theorem slantedPairingPQ_smul_left (w : ℤ → R) (r : ℤ) (c : R) (f g : Polynomial R) :
    slantedPairingPQ w r (c • f) g = c * slantedPairingPQ w r f g := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [smul_add, slantedPairingPQ_add_left, slantedPairingPQ_add_left, ihp, ihq, mul_add]
  | monomial k a =>
    simp only [slantedPairingPQ_def, Polynomial.smul_monomial, smul_eq_mul]
    rw [Polynomial.sum_monomial_index _ _ (by simp [Polynomial.sum]),
      Polynomial.sum_monomial_index _ _ (by simp [Polynomial.sum])]
    simp only [Polynomial.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring

theorem slantedPairingPQ_smul_right (w : ℤ → R) (r : ℤ) (c : R) (f g : Polynomial R) :
    slantedPairingPQ w r f (c • g) = c * slantedPairingPQ w r f g := by
  induction g using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [smul_add, slantedPairingPQ_add_right, slantedPairingPQ_add_right, ihp, ihq, mul_add]
  | monomial j b =>
    simp only [slantedPairingPQ_def, Polynomial.smul_monomial, smul_eq_mul]
    have hL : ∀ k a, ((Polynomial.monomial j) (c * b)).sum
        (fun j_1 b_1 ↦ a * b_1 * w (2 * (j_1 : ℤ) - (k : ℤ) + r)) =
        c * (a * b * w (2 * (j : ℤ) - (k : ℤ) + r)) := fun k a ↦ by
      rw [Polynomial.sum_monomial_index _ _ (by simp)]
      ring
    have hR : ∀ k a, ((Polynomial.monomial j) b).sum
        (fun j_1 b_1 ↦ a * b_1 * w (2 * (j_1 : ℤ) - (k : ℤ) + r)) =
        a * b * w (2 * (j : ℤ) - (k : ℤ) + r) := fun k a ↦
      Polynomial.sum_monomial_index _ _ (by simp)
    simp_rw [hL, hR, Polynomial.sum, Finset.mul_sum]

@[simp, grind =] theorem slantedPairingPQ_X_pow (w : ℤ → R) (r : ℤ) (k j : ℕ) :
    slantedPairingPQ w r (Polynomial.X ^ k) (Polynomial.X ^ j) =
      w (2 * (j : ℤ) - (k : ℤ) + r) := by
  rw [slantedPairingPQ_def, ← Polynomial.monomial_one_right_eq_X_pow,
    ← Polynomial.monomial_one_right_eq_X_pow,
    Polynomial.sum_monomial_index _ _ (by simp [Polynomial.sum]),
    Polynomial.sum_monomial_index _ _ (by simp), one_mul, one_mul]

/-- Explicit sum representation of `slantedPairingPQ` over `Finset.range`. -/
theorem slantedPairingPQ_eq_sum_eval (w : ℤ → R) (r : ℤ) (f g : Polynomial R) :
    slantedPairingPQ w r f g =
      ∑ k ∈ Finset.range (f.natDegree + 1), ∑ j ∈ Finset.range (g.natDegree + 1),
        f.coeff k * g.coeff j * w (2 * (j : ℤ) - (k : ℤ) + r) := by
  have hsub : ∀ p : Polynomial R, p.support ⊆ Finset.range (p.natDegree + 1) :=
    fun p k hk ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hk)))
  rw [slantedPairingPQ_def]
  simp only [Polynomial.sum]
  rw [Finset.sum_subset (hsub f)]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_subset (hsub g)]
    intro j _ hj
    rw [Polynomial.notMem_support_iff.mp hj, mul_zero, zero_mul]
  · intro k _ hk
    rw [Polynomial.notMem_support_iff.mp hk]
    simp

/-- The algebraic $j-2k$ slanted bilinear pairing
$\langle f, g \rangle_s^{(j-2k)} = \sum_{k,j} f_k g_j w_{j - 2k + s}$. -/
noncomputable def slantedPairingRS (w : ℤ → R) (s : ℤ) (f g : Polynomial R) : R :=
  f.sum fun k a ↦ g.sum fun j b ↦ a * b * w ((j : ℤ) - 2 * (k : ℤ) + s)

/-- Definitional formula for `slantedPairingRS`. -/
theorem slantedPairingRS_def (w : ℤ → R) (s : ℤ) (f g : Polynomial R) :
    slantedPairingRS w s f g =
      f.sum fun k a ↦ g.sum fun j b ↦ a * b * w ((j : ℤ) - 2 * (k : ℤ) + s) := by
  unfold slantedPairingRS; rfl

/-- Duality between `slantedPairingRS` and `slantedPairingPQ`. -/
theorem slantedPairingRS_eq_slantedPairingPQ_neg (w : ℤ → R) (s : ℤ) (f g : Polynomial R) :
    slantedPairingRS w s f g = slantedPairingPQ (fun k ↦ w (-k)) (-s) g f := by
  rw [slantedPairingRS_def, slantedPairingPQ_def]
  simp only [Polynomial.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow : -(2 * (j : ℤ) - (k : ℤ) + -s) = (k : ℤ) - 2 * (j : ℤ) + s := by ring
  rw [hpow]; ring

@[simp, grind =] theorem slantedPairingRS_zero_left (w : ℤ → R) (s : ℤ) (g : Polynomial R) :
    slantedPairingRS w s 0 g = 0 := by
  rw [slantedPairingRS_eq_slantedPairingPQ_neg, slantedPairingPQ_zero_right]

@[simp, grind =] theorem slantedPairingRS_zero_right (w : ℤ → R) (s : ℤ) (f : Polynomial R) :
    slantedPairingRS w s f 0 = 0 := by
  rw [slantedPairingRS_eq_slantedPairingPQ_neg, slantedPairingPQ_zero_left]

theorem slantedPairingRS_add_left (w : ℤ → R) (s : ℤ) (f₁ f₂ g : Polynomial R) :
    slantedPairingRS w s (f₁ + f₂) g =
      slantedPairingRS w s f₁ g + slantedPairingRS w s f₂ g := by
  simp only [slantedPairingRS_eq_slantedPairingPQ_neg, slantedPairingPQ_add_right]

theorem slantedPairingRS_add_right (w : ℤ → R) (s : ℤ) (f g₁ g₂ : Polynomial R) :
    slantedPairingRS w s f (g₁ + g₂) =
      slantedPairingRS w s f g₁ + slantedPairingRS w s f g₂ := by
  simp only [slantedPairingRS_eq_slantedPairingPQ_neg, slantedPairingPQ_add_left]

theorem slantedPairingRS_smul_left (w : ℤ → R) (s : ℤ) (c : R) (f g : Polynomial R) :
    slantedPairingRS w s (c • f) g = c * slantedPairingRS w s f g := by
  simp only [slantedPairingRS_eq_slantedPairingPQ_neg, slantedPairingPQ_smul_right]

theorem slantedPairingRS_smul_right (w : ℤ → R) (s : ℤ) (c : R) (f g : Polynomial R) :
    slantedPairingRS w s f (c • g) = c * slantedPairingRS w s f g := by
  simp only [slantedPairingRS_eq_slantedPairingPQ_neg, slantedPairingPQ_smul_left]

@[simp, grind =] theorem slantedPairingRS_X_pow (w : ℤ → R) (s : ℤ) (k j : ℕ) :
    slantedPairingRS w s (Polynomial.X ^ k) (Polynomial.X ^ j) =
      w ((j : ℤ) - 2 * (k : ℤ) + s) := by
  rw [slantedPairingRS_eq_slantedPairingPQ_neg, slantedPairingPQ_X_pow]
  congr 1; ring

end AlgebraicPairings

/-! ### Circle Moments and Integral Slanted Pairings -/

section CircleMoments

private lemma circleMap_zero_one_eq_exp' (θ : ℝ) :
    circleMap (0 : ℂ) 1 θ = Complex.exp (Complex.I * θ) := by
  simp [circleMap, mul_comm]

private lemma exp_I_mul_ne_zero' (θ : ℝ) : Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 :=
  Complex.exp_ne_zero _

private lemma exp_I_mul_mem_sphere' (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) ∈ Metric.sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma continuous_exp_I_mul' :
    Continuous (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma intervalIntegrable_circle_zpow {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1) (m : ℤ) :
    IntervalIntegrable (fun θ : ℝ ↦
      w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ m)
      volume 0 (2 * Real.pi) := by
  have hw' : IntervalIntegrable (fun θ : ℝ ↦ w (Complex.exp (Complex.I * θ)))
      volume 0 (2 * Real.pi) :=
    (circleIntegrable_def w 0 1).mp hw |>.congr fun θ _ ↦ by rw [circleMap_zero_one_eq_exp']
  exact hw'.mul_continuousOn
    (continuous_exp_I_mul'.zpow₀ m fun θ ↦ Or.inl (exp_I_mul_ne_zero' θ)).continuousOn

/-- The $\ell$-th unit-circle moment $w_\ell = (2\pi)^{-1} \int_0^{2\pi} w(e^{i\theta})
e^{-i\ell\theta} \, d\theta$. -/
noncomputable def circleMoment (w : ℂ → ℂ) (ℓ : ℤ) : ℂ :=
  Complex.circleFourierCoeff w ℓ

/-- Definitional formula for `circleMoment`. -/
theorem circleMoment_def (w : ℂ → ℂ) (ℓ : ℤ) :
    circleMoment w ℓ = Complex.circleFourierCoeff w ℓ := by
  unfold circleMoment; rfl

/-- Sphere congruence for `circleMoment`. -/
theorem circleMoment_congr_sphere {w₁ w₂ : ℂ → ℂ} (h : Set.EqOn w₁ w₂ (Metric.sphere (0 : ℂ) 1))
    (ℓ : ℤ) :
    circleMoment w₁ ℓ = circleMoment w₂ ℓ := by
  simp only [circleMoment_def, Complex.circleFourierCoeff_def]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [h (exp_I_mul_mem_sphere' θ)]

/-- Additivity of `circleMoment` for circle-integrable weights. -/
theorem circleMoment_add {w₁ w₂ : ℂ → ℂ} (h₁ : CircleIntegrable w₁ 0 1)
    (h₂ : CircleIntegrable w₂ 0 1) (ℓ : ℤ) :
    circleMoment (fun ζ ↦ w₁ ζ + w₂ ζ) ℓ = circleMoment w₁ ℓ + circleMoment w₂ ℓ := by
  simp only [circleMoment_def, Complex.circleFourierCoeff_def, add_mul]
  rw [intervalIntegral.integral_add (intervalIntegrable_circle_zpow h₁ (-ℓ))
    (intervalIntegrable_circle_zpow h₂ (-ℓ)), mul_add]

/-- Scalar homogeneity of `circleMoment`. -/
theorem circleMoment_smul (c : ℂ) (w : ℂ → ℂ) (ℓ : ℤ) :
    circleMoment (fun ζ ↦ c * w ζ) ℓ = c * circleMoment w ℓ := by
  simp only [circleMoment_def, Complex.circleFourierCoeff_def, mul_assoc,
    intervalIntegral.integral_const_mul]
  ring

/-- Constant-weight evaluation of `circleMoment`. -/
theorem circleMoment_const (c : ℂ) (ℓ : ℤ) :
    circleMoment (fun _ ↦ c) ℓ = if ℓ = 0 then c else 0 := by
  rw [circleMoment_def, Complex.circleFourierCoeff_def, intervalIntegral.integral_const_mul,
    Complex.integral_exp_I_mul_zpow]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  by_cases hℓ : ℓ = 0
  · subst hℓ; simp only [neg_zero, ↓reduceIte]; field_simp [h2pi]
  · simp [hℓ, neg_ne_zero.mpr hℓ]

/-- Moment shift under multiplication by `ζ ^ m`. -/
theorem circleMoment_mul_zpow (w : ℂ → ℂ) (m ℓ : ℤ) :
    circleMoment (fun ζ ↦ w ζ * ζ ^ m) ℓ = circleMoment w (ℓ - m) := by
  simp only [circleMoment_def, Complex.circleFourierCoeff_def]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [mul_assoc, ← zpow_add₀ (exp_I_mul_ne_zero' θ), show m + -ℓ = -(ℓ - m) by ring]

/-- Sign-flip formula `circleMoment (fun ζ ↦ w (-ζ)) ℓ = (-1) ^ ℓ * circleMoment w ℓ`. -/
theorem circleMoment_comp_neg (w : ℂ → ℂ) (ℓ : ℤ) :
    circleMoment (fun ζ ↦ w (-ζ)) ℓ = (-1 : ℂ) ^ ℓ * circleMoment w ℓ := by
  simp only [circleMoment_def, Complex.circleFourierCoeff_def]
  let g : ℝ → ℂ := fun θ ↦ w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (-ℓ)
  have hper : Function.Periodic g (2 * Real.pi) :=
    (Complex.periodic_exp_I_mul_comp w).mul
      (Complex.periodic_exp_I_mul_comp fun ζ : ℂ ↦ ζ ^ (-ℓ))
  have hshift := hper.intervalIntegral_add_eq 0 Real.pi
  simp only [zero_add] at hshift
  have hcongr : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      w (-Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (-ℓ) =
      (-1 : ℂ) ^ ℓ * ∫ θ in Real.pi..(Real.pi + 2 * Real.pi), g θ := by
    have hi := intervalIntegral.integral_comp_add_right g Real.pi (a := 0) (b := 2 * Real.pi)
    simp only [zero_add, add_comm (2 * Real.pi) Real.pi] at hi
    rw [← hi, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hexp : Complex.exp (Complex.I * ((θ + Real.pi : ℝ) : ℂ)) =
        -Complex.exp (Complex.I * θ) := by
      rw [Complex.ofReal_add, mul_add, Complex.exp_add,
        show Complex.I * (Real.pi : ℂ) = Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]
      ring
    dsimp only [g]
    rw [hexp, neg_eq_neg_one_mul (Complex.exp (Complex.I * θ)), mul_zpow]
    have hneg : (-1 : ℂ) ^ ℓ * (-1 : ℂ) ^ (-ℓ) = 1 := by
      rw [← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
    linear_combination -w (-1 * Complex.exp (Complex.I * θ)) *
      (Complex.exp (Complex.I * θ)) ^ (-ℓ) * hneg
  rw [hcongr, hshift]
  ring

/-- Inversion formula `circleMoment (fun ζ ↦ w ζ⁻¹) ℓ = circleMoment w (-ℓ)`. -/
theorem circleMoment_comp_inv (w : ℂ → ℂ) (ℓ : ℤ) :
    circleMoment (fun ζ ↦ w ζ⁻¹) ℓ = circleMoment w (-ℓ) := by
  simp only [circleMoment_def, Complex.circleFourierCoeff_def, neg_neg]
  congr 1
  have hcongr : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      w (Complex.exp (Complex.I * θ))⁻¹ * (Complex.exp (Complex.I * θ)) ^ (-ℓ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        w (Complex.exp (Complex.I * ↑(2 * Real.pi - θ))) *
          (Complex.exp (Complex.I * ↑(2 * Real.pi - θ))) ^ ℓ := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hexp : Complex.exp (Complex.I * ((2 * Real.pi - θ : ℝ) : ℂ)) =
        (Complex.exp (Complex.I * θ))⁻¹ := by
      rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_sub, Complex.exp_sub,
        show Complex.I * (2 * (Real.pi : ℂ)) = 2 * Real.pi * Complex.I by ring,
        Complex.exp_two_pi_mul_I, one_div]
    rw [hexp, inv_zpow, ← zpow_neg]
  rw [hcongr]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun θ : ℝ ↦ w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ ℓ)
    (2 * Real.pi) (a := 0) (b := 2 * Real.pi)
  rw [sub_self, sub_zero] at hsub
  exact hsub

/-- The unit-circle $2j-k$ slanted pairing
$(2\pi)^{-1} \int_0^{2\pi} f(e^{i\theta}) g(e^{-2i\theta}) w(e^{i\theta}) e^{-ir\theta}\,d\theta$.
-/
noncomputable def circleSlantedPairingPQ (w : ℂ → ℂ) (r : ℤ) (f g : Polynomial ℂ) : ℂ :=
  Complex.circleFourierCoeff (fun ζ ↦ f.eval ζ * g.eval (ζ ^ (-2 : ℤ)) * w ζ * ζ ^ (-r)) 0

/-- Definitional formula for `circleSlantedPairingPQ`. -/
theorem circleSlantedPairingPQ_def (w : ℂ → ℂ) (r : ℤ) (f g : Polynomial ℂ) :
    circleSlantedPairingPQ w r f g =
      Complex.circleFourierCoeff
        (fun ζ ↦ f.eval ζ * g.eval (ζ ^ (-2 : ℤ)) * w ζ * ζ ^ (-r)) 0 := by
  unfold circleSlantedPairingPQ; rfl

/-- Agreement between `circleSlantedPairingPQ` and `slantedPairingPQ (circleMoment w)` for
circle-integrable weights. -/
theorem circleSlantedPairingPQ_eq_slantedPairingPQ {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    (r : ℤ) (f g : Polynomial ℂ) :
    circleSlantedPairingPQ w r f g = slantedPairingPQ (circleMoment w) r f g := by
  simp only [circleSlantedPairingPQ_def, Complex.circleFourierCoeff_def, neg_zero, zpow_zero,
    mul_one, slantedPairingPQ_def, Polynomial.sum]
  have hfun : (fun θ : ℝ ↦ f.eval (Complex.exp (Complex.I * θ)) *
      g.eval ((Complex.exp (Complex.I * θ)) ^ (-2 : ℤ)) *
      w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (-r)) =
      fun θ : ℝ ↦ ∑ k ∈ f.support, ∑ j ∈ g.support, f.coeff k * g.coeff j *
        (w (Complex.exp (Complex.I * θ)) *
          (Complex.exp (Complex.I * θ)) ^ (-(2 * (j : ℤ) - (k : ℤ) + r))) := by
    ext θ
    have hζ : Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := exp_I_mul_ne_zero' θ
    rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
    simp only [Polynomial.sum]
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← zpow_natCast ((Complex.exp (Complex.I * θ)) ^ (-2 : ℤ)), ← zpow_mul,
      ← zpow_natCast (Complex.exp (Complex.I * θ))]
    have hpow : (Complex.exp (Complex.I * θ)) ^ (k : ℤ) *
        (Complex.exp (Complex.I * θ)) ^ (-2 * (j : ℤ)) *
        (Complex.exp (Complex.I * θ)) ^ (-r) =
        (Complex.exp (Complex.I * θ)) ^ (-(2 * (j : ℤ) - (k : ℤ) + r)) := by
      rw [← zpow_add₀ hζ, ← zpow_add₀ hζ]; congr 1; ring
    linear_combination f.coeff k * g.coeff j * w (Complex.exp (Complex.I * θ)) * hpow
  rw [hfun]
  have hint : ∀ k ∈ f.support, ∀ j ∈ g.support, IntervalIntegrable (fun θ : ℝ ↦
      f.coeff k * g.coeff j * (w (Complex.exp (Complex.I * θ)) *
        (Complex.exp (Complex.I * θ)) ^ (-(2 * (j : ℤ) - (k : ℤ) + r))))
      volume 0 (2 * Real.pi) := fun k _ j _ ↦
    (intervalIntegrable_circle_zpow hw _).const_mul _
  have hint1 : ∀ k ∈ f.support, IntervalIntegrable (fun θ : ℝ ↦ ∑ j ∈ g.support,
      f.coeff k * g.coeff j * (w (Complex.exp (Complex.I * θ)) *
        (Complex.exp (Complex.I * θ)) ^ (-(2 * (j : ℤ) - (k : ℤ) + r))))
      volume 0 (2 * Real.pi) := fun k hk ↦
    (IntervalIntegrable.sum g.support fun j hj ↦ hint k hk j hj).congr fun θ _ ↦
      Finset.sum_apply θ _ _
  rw [intervalIntegral.integral_finsetSum hint1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [intervalIntegral.integral_finsetSum (fun j hj ↦ hint k hk j hj), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, circleMoment_def, Complex.circleFourierCoeff_def]
  ring

/-- The unit-circle $j-2k$ slanted pairing
$(2\pi)^{-1} \int_0^{2\pi} f(e^{2i\theta}) g(e^{-i\theta}) w(e^{i\theta}) e^{-is\theta}\,d\theta$.
-/
noncomputable def circleSlantedPairingRS (w : ℂ → ℂ) (s : ℤ) (f g : Polynomial ℂ) : ℂ :=
  Complex.circleFourierCoeff (fun ζ ↦ f.eval (ζ ^ 2) * g.eval ζ⁻¹ * w ζ * ζ ^ (-s)) 0

/-- Definitional formula for `circleSlantedPairingRS`. -/
theorem circleSlantedPairingRS_def (w : ℂ → ℂ) (s : ℤ) (f g : Polynomial ℂ) :
    circleSlantedPairingRS w s f g =
      Complex.circleFourierCoeff (fun ζ ↦ f.eval (ζ ^ 2) * g.eval ζ⁻¹ * w ζ * ζ ^ (-s)) 0 := by
  unfold circleSlantedPairingRS; rfl

/-- Agreement between `circleSlantedPairingRS` and `slantedPairingRS (circleMoment w)` for
circle-integrable weights. -/
theorem circleSlantedPairingRS_eq_slantedPairingRS {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    (s : ℤ) (f g : Polynomial ℂ) :
    circleSlantedPairingRS w s f g = slantedPairingRS (circleMoment w) s f g := by
  simp only [circleSlantedPairingRS_def, Complex.circleFourierCoeff_def, neg_zero, zpow_zero,
    mul_one, slantedPairingRS_def, Polynomial.sum]
  have hfun : (fun θ : ℝ ↦ f.eval ((Complex.exp (Complex.I * θ)) ^ 2) *
      g.eval (Complex.exp (Complex.I * θ))⁻¹ *
      w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (-s)) =
      fun θ : ℝ ↦ ∑ k ∈ f.support, ∑ j ∈ g.support, f.coeff k * g.coeff j *
        (w (Complex.exp (Complex.I * θ)) *
          (Complex.exp (Complex.I * θ)) ^ (-((j : ℤ) - 2 * (k : ℤ) + s))) := by
    ext θ
    have hζ : Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := exp_I_mul_ne_zero' θ
    rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
    simp only [Polynomial.sum]
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← pow_mul, ← zpow_natCast (Complex.exp (Complex.I * θ)), Nat.cast_mul, Nat.cast_ofNat,
      inv_pow, ← zpow_natCast (Complex.exp (Complex.I * θ)), ← zpow_neg]
    have hpow : (Complex.exp (Complex.I * θ)) ^ (2 * (k : ℤ)) *
        (Complex.exp (Complex.I * θ)) ^ (-(j : ℤ)) *
        (Complex.exp (Complex.I * θ)) ^ (-s) =
        (Complex.exp (Complex.I * θ)) ^ (-((j : ℤ) - 2 * (k : ℤ) + s)) := by
      rw [← zpow_add₀ hζ, ← zpow_add₀ hζ]; congr 1; ring
    linear_combination f.coeff k * g.coeff j * w (Complex.exp (Complex.I * θ)) * hpow
  rw [hfun]
  have hint : ∀ k ∈ f.support, ∀ j ∈ g.support, IntervalIntegrable (fun θ : ℝ ↦
      f.coeff k * g.coeff j * (w (Complex.exp (Complex.I * θ)) *
        (Complex.exp (Complex.I * θ)) ^ (-((j : ℤ) - 2 * (k : ℤ) + s))))
      volume 0 (2 * Real.pi) := fun k _ j _ ↦
    (intervalIntegrable_circle_zpow hw _).const_mul _
  have hint1 : ∀ k ∈ f.support, IntervalIntegrable (fun θ : ℝ ↦ ∑ j ∈ g.support,
      f.coeff k * g.coeff j * (w (Complex.exp (Complex.I * θ)) *
        (Complex.exp (Complex.I * θ)) ^ (-((j : ℤ) - 2 * (k : ℤ) + s))))
      volume 0 (2 * Real.pi) := fun k hk ↦
    (IntervalIntegrable.sum g.support fun j hj ↦ hint k hk j hj).congr fun θ _ ↦
      Finset.sum_apply θ _ _
  rw [intervalIntegral.integral_finsetSum hint1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [intervalIntegral.integral_finsetSum (fun j hj ↦ hint k hk j hj), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, circleMoment_def, Complex.circleFourierCoeff_def]
  ring

end CircleMoments

/-! ### Reproducing Kernels and Associated Cauchy Transforms -/

section KernelsAndAssoc

/-- The $2j-k$ reproducing kernel $K_n(z, w_0; r) = \sum_{j=0}^n (h_j^{(r)})^{-1} Q_j(z; r)
P_j(w_0; r)$. -/
noncomputable def reproducingKernel {K : Type*} [Field K] (w : ℤ → K) (r : ℤ) (n : ℕ)
    (z w0 : K) : K :=
  ∑ j ∈ Finset.range (n + 1), (normH w r j)⁻¹ * (polyQ w r j).eval z * (polyP w r j).eval w0

/-- Definitional formula for `reproducingKernel`. -/
theorem reproducingKernel_def {K : Type*} [Field K] (w : ℤ → K) (r : ℤ) (n : ℕ) (z w0 : K) :
    reproducingKernel w r n z w0 =
      ∑ j ∈ Finset.range (n + 1),
        (normH w r j)⁻¹ * (polyQ w r j).eval z * (polyP w r j).eval w0 := by
  unfold reproducingKernel; rfl

@[simp, grind =] theorem reproducingKernel_zero {K : Type*} [Field K] (w : ℤ → K) (r : ℤ)
    (z w0 : K) :
    reproducingKernel w r 0 z w0 = (w r)⁻¹ := by
  simp [reproducingKernel_def]

theorem reproducingKernel_succ {K : Type*} [Field K] (w : ℤ → K) (r : ℤ) (n : ℕ) (z w0 : K) :
    reproducingKernel w r (n + 1) z w0 =
      reproducingKernel w r n z w0 +
        (normH w r (n + 1))⁻¹ * (polyQ w r (n + 1)).eval z * (polyP w r (n + 1)).eval w0 := by
  simp only [reproducingKernel_def, Finset.sum_range_succ]

/-- The mixed moment integral $\mathscr{I}_{n,m}^{(k)}(r) = (2\pi)^{-1} \int_0^{2\pi}
w(e^{i\theta}) P_n(e^{i\theta}; r) Q_m(e^{-2i\theta}; r) e^{i(k-r)\theta}\,d\theta$. -/
noncomputable def mixedMomentIntegral (w : ℂ → ℂ) (r k : ℤ) (n m : ℕ) : ℂ :=
  Complex.circleFourierCoeff (fun ζ ↦
    (polyP (circleMoment w) r n).eval ζ * (polyQ (circleMoment w) r m).eval (ζ ^ (-2 : ℤ)) *
      w ζ * ζ ^ (k - r)) 0

/-- Definitional formula for `mixedMomentIntegral`. -/
theorem mixedMomentIntegral_def (w : ℂ → ℂ) (r k : ℤ) (n m : ℕ) :
    mixedMomentIntegral w r k n m = Complex.circleFourierCoeff (fun ζ ↦
      (polyP (circleMoment w) r n).eval ζ * (polyQ (circleMoment w) r m).eval (ζ ^ (-2 : ℤ)) *
        w ζ * ζ ^ (k - r)) 0 := by
  unfold mixedMomentIntegral; rfl

/-- Representation of `mixedMomentIntegral` as a shifted `circleSlantedPairingPQ`. -/
theorem mixedMomentIntegral_eq_circleSlantedPairingPQ (w : ℂ → ℂ) (r k : ℤ) (n m : ℕ) :
    mixedMomentIntegral w r k n m =
      circleSlantedPairingPQ w (r - k)
        (polyP (circleMoment w) r n) (polyQ (circleMoment w) r m) := by
  simp only [mixedMomentIntegral_def, circleSlantedPairingPQ_def, neg_sub]

/-- The associated Cauchy-type transform $G_n(z; r)$ for the $2j-k$ polynomial $P_n(z; r)$,
extended continuously at $z = 0$ by $2 \int_{\mathbb{T}} P_n(\zeta; r) w(\zeta)
\zeta^{-r-2n} \frac{d\zeta}{2\pi i \zeta}$. -/
noncomputable def assocG (w : ℂ → ℂ) (r : ℤ) (n : ℕ) (z : ℂ) : ℂ :=
  if z = 0 then
    2 * Complex.circleFourierCoeff
      (fun ζ ↦ (polyP (circleMoment w) r n).eval ζ * w ζ * ζ ^ (-(r + 2 * (n : ℤ)))) 0
  else
    2 * z ^ (-2 * (n : ℤ)) * ((2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (polyP (circleMoment w) r n).eval (Complex.exp (Complex.I * θ)) *
        w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (-r) *
        ((Complex.exp (Complex.I * θ)) ^ 2 / ((Complex.exp (Complex.I * θ)) ^ 2 - z ^ 2)))

/-- Definitional formula for `assocG`. -/
theorem assocG_def (w : ℂ → ℂ) (r : ℤ) (n : ℕ) (z : ℂ) :
    assocG w r n z = if z = 0 then
      2 * Complex.circleFourierCoeff
        (fun ζ ↦ (polyP (circleMoment w) r n).eval ζ * w ζ * ζ ^ (-(r + 2 * (n : ℤ)))) 0
    else
      2 * z ^ (-2 * (n : ℤ)) * ((2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (polyP (circleMoment w) r n).eval (Complex.exp (Complex.I * θ)) *
          w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (-r) *
          ((Complex.exp (Complex.I * θ)) ^ 2 / ((Complex.exp (Complex.I * θ)) ^ 2 - z ^ 2))) := by
  unfold assocG; rfl

@[simp, grind =] theorem assocG_eval_zero (w : ℂ → ℂ) (r : ℤ) (n : ℕ) :
    assocG w r n 0 = 2 * Complex.circleFourierCoeff
      (fun ζ ↦ (polyP (circleMoment w) r n).eval ζ * w ζ * ζ ^ (-(r + 2 * (n : ℤ)))) 0 := by
  rw [assocG_def, ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn rfl))]

theorem assocG_of_ne_zero (w : ℂ → ℂ) (r : ℤ) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    assocG w r n z = 2 * z ^ (-2 * (n : ℤ)) * ((2 * Real.pi : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (polyP (circleMoment w) r n).eval (Complex.exp (Complex.I * θ)) *
          w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (-r) *
          ((Complex.exp (Complex.I * θ)) ^ 2 / ((Complex.exp (Complex.I * θ)) ^ 2 - z ^ 2))) := by
  rw [assocG_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hz h))]

/-- The associated Cauchy-type transform $H_n(z; s)$ for the $j-2k$ polynomial $S_n(z; s)$. -/
noncomputable def assocH (w : ℂ → ℂ) (s : ℤ) (n : ℕ) (z : ℂ) : ℂ :=
  2 * ((2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
    (polyS (circleMoment w) s n).eval (Complex.exp (Complex.I * θ))⁻¹ *
      w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (-s) *
      (1 / ((Complex.exp (Complex.I * θ)) ^ 2 - z ^ 2)))

/-- Definitional formula for `assocH`. -/
theorem assocH_def (w : ℂ → ℂ) (s : ℤ) (n : ℕ) (z : ℂ) :
    assocH w s n z = 2 * ((2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (polyS (circleMoment w) s n).eval (Complex.exp (Complex.I * θ))⁻¹ *
        w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (-s) *
        (1 / ((Complex.exp (Complex.I * θ)) ^ 2 - z ^ 2))) := by
  unfold assocH; rfl

/-- Evaluation of `assocH` at `z = 0`. -/
theorem assocH_eval_zero (w : ℂ → ℂ) (s : ℤ) (n : ℕ) :
    assocH w s n 0 = 2 * Complex.circleFourierCoeff
      (fun ζ ↦ (polyS (circleMoment w) s n).eval ζ⁻¹ * w ζ * ζ ^ (-s - 2)) 0 := by
  simp only [assocH_def, Complex.circleFourierCoeff_def, neg_zero, zpow_zero, mul_one]
  congr 2
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hζ : Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := exp_I_mul_ne_zero' θ
  have hpow : (Complex.exp (Complex.I * θ)) ^ (-s) * ((Complex.exp (Complex.I * θ)) ^ 2)⁻¹ =
      (Complex.exp (Complex.I * θ)) ^ (-s - 2) := by
    rw [← zpow_natCast, ← zpow_neg, ← zpow_add₀ hζ, Nat.cast_ofNat, sub_eq_add_neg]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, one_div]
  linear_combination ((polyS (circleMoment w) s n).eval (Complex.exp (Complex.I * θ))⁻¹ *
    w (Complex.exp (Complex.I * θ))) * hpow

/-- Subleading large-$z$ coefficient $\mathfrak{u}_n^{(s)} = -2 \int_{\mathbb{T}}
S_n(\zeta^{-1}; s) w(\zeta) \zeta^{2n+2-s} \frac{d\zeta}{2\pi i\zeta}$ of $H_n(z; s)$. -/
noncomputable def uCoeff (w : ℂ → ℂ) (s : ℤ) (n : ℕ) : ℂ :=
  -2 * Complex.circleFourierCoeff (fun ζ ↦
    (polyS (circleMoment w) s n).eval ζ⁻¹ * w ζ * ζ ^ (2 * (n : ℤ) + 2 - s)) 0

/-- Definitional formula for `uCoeff`. -/
theorem uCoeff_def (w : ℂ → ℂ) (s : ℤ) (n : ℕ) :
    uCoeff w s n = -2 * Complex.circleFourierCoeff (fun ζ ↦
      (polyS (circleMoment w) s n).eval ζ⁻¹ * w ζ * ζ ^ (2 * (n : ℤ) + 2 - s)) 0 := by
  unfold uCoeff; rfl

/-- Constant term $\widehat{H}_n(s) = 2 \int_{\mathbb{T}} S_n(\zeta^{-1}; s) w(\zeta)
\zeta^{-s-2} \frac{d\zeta}{2\pi i\zeta}$ of $H_n(z; s)$ at $z = 0$. -/
noncomputable def hHatCoeff (w : ℂ → ℂ) (s : ℤ) (n : ℕ) : ℂ :=
  2 * Complex.circleFourierCoeff (fun ζ ↦
    (polyS (circleMoment w) s n).eval ζ⁻¹ * w ζ * ζ ^ (-s - 2)) 0

/-- Definitional formula for `hHatCoeff`. -/
theorem hHatCoeff_def (w : ℂ → ℂ) (s : ℤ) (n : ℕ) :
    hHatCoeff w s n = 2 * Complex.circleFourierCoeff (fun ζ ↦
      (polyS (circleMoment w) s n).eval ζ⁻¹ * w ζ * ζ ^ (-s - 2)) 0 := by
  unfold hHatCoeff; rfl

/-- Identification `hHatCoeff w s n = assocH w s n 0`. -/
theorem hHatCoeff_eq_assocH_zero (w : ℂ → ℂ) (s : ℤ) (n : ℕ) :
    hHatCoeff w s n = assocH w s n 0 := by
  rw [hHatCoeff_def, assocH_eval_zero]

end KernelsAndAssoc

end Papers.arxiv_2607_00231
