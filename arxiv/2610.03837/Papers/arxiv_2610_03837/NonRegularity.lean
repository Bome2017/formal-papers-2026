module

public import PaperLib.Computability.RegularSequence.ModularReduction
public import Papers.arxiv_2610_03837.ComplexityFormula
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.NumberTheory.Real.Irrational

import PaperLib.NumberTheory.Equidistribution.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Niven
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectral Formula, Irrationality, Equidistribution, and Non-Regularity (`arXiv:2610.03837v1`)

This module formalizes Section 4, Figure 1, and Theorem `thm:main` of Allouche, Rampersad, Rigo,
Shallit, and Stipulanti, *"An example of an automatic sequence with non-regular abelian complexity"*
(`arXiv:2610.03837v1`):
- the third root of unity $\omega = e^{2\pi i / 3}$, complex eigenvalue
  $\lambda = 3 + \omega = \sqrt{7} e^{i\theta}$ with $\theta = \arctan(\sqrt{3}/5)$, and its
  polar power identity,
- the unweighted and $\omega$-weighted letter-count sums:
  $$\sum_{a=0}^2 N_m(a) = 4^m \quad\text{and}\quad \sum_{a=0}^2 \omega^a N_m(a) = \lambda^m,$$
- the exact cosine formula:
  $$N_m(a) = \frac{4^m + 2 \cdot 7^{m/2} \cos\left(m\theta - \frac{2\pi}{3} a\right)}{3},$$
- irrationality of $\theta / \pi$ via $\cos(2\theta) = 11/14$ and
  Niven's theorem,
- the parity characterization: for all $n \ge 1$,
  $g(3n) \equiv 0 \pmod{2} \iff |\cos(3n\theta)| < 1/2$, together with exact evaluations for
  $|\cos(3n\theta)|$ at $n = 1, 2$ corresponding to Figure 1,
- non-eventual-periodicity of $(\rho_{\mathbf{b}}^{\mathrm{ab}}(4^m) \bmod 2)_{m \ge 0}$ via
  Kronecker--Weyl equidistribution modulo $1$,
- the main theorem: $\mathbf{b}$ is $2$-automatic while
  $\rho_{\mathbf{b}}^{\mathrm{ab}}$ is neither $(\mathbb{Q}, 2)$-regular nor
  $(\mathbb{Z}, 2)$-regular.

## Main declarations

- `Papers.arxiv_2610_03837.omega`, `Papers.arxiv_2610_03837.lambdaEig`,
  `Papers.arxiv_2610_03837.thetaAngle`: primitive cube root of unity $\omega$, eigenvalue
  $\lambda = 3 + \omega$, and angle $\theta = \arctan(\sqrt{3}/5)$.
- `Papers.arxiv_2610_03837.sum_countN_eq_pow_four`,
  `Papers.arxiv_2610_03837.sum_omega_pow_mul_countN_eq_lambda_pow`:
  unweighted and $\omega$-weighted Parikh count identities.
- `Papers.arxiv_2610_03837.countN_eq_cos`: closed-form trigonometric formula for $N_m(a)$.
- `Papers.arxiv_2610_03837.cos_two_mul_thetaAngle`,
  `Papers.arxiv_2610_03837.irrational_thetaAngle_div_pi`: rational cosine $\cos(2\theta) = 11/14$
  and irrationality $\theta / \pi \notin \mathbb{Q}$.
- `Papers.arxiv_2610_03837.even_countRange_three_mul_iff_abs_cos_lt_half`,
  `Papers.arxiv_2610_03837.half_lt_abs_cos_three_mul_thetaAngle`,
  `Papers.arxiv_2610_03837.abs_cos_six_mul_thetaAngle_lt_half`: parity equivalence
  $g(3n) \equiv 0 \pmod{2} \iff |\cos(3n\theta)| < 1/2$ and
  initial Figure 1 bounds.
- `Papers.arxiv_2610_03837.not_isEventuallyPeriodicSeq_abelianComplexityPowFour_mod_two`:
  non-eventual-periodicity of $(\rho_{\mathbf{b}}^{\mathrm{ab}}(4^m) \bmod 2)_{m \ge 0}$.
- `Papers.arxiv_2610_03837.abelianComplexity_seqB_not_isKRegular_rat`,
  `Papers.arxiv_2610_03837.abelianComplexity_seqB_not_isKRegular_int`,
  `Papers.arxiv_2610_03837.seqB_isAutomatic_and_abelianComplexity_not_isRegular`: main theorem.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.03837v1`):
- Section 4 (`\omega`, `\lambda`, `\theta`): `omega`, `lambdaEig`, `thetaAngle`.
- : `sum_countN_eq_pow_four`,
  `sum_omega_pow_mul_countN_eq_lambda_pow`.
- : `countN_eq_cos`.
- : `cos_two_mul_thetaAngle`, `irrational_thetaAngle_div_pi`.
- , :
  `even_countRange_three_mul_iff_abs_cos_lt_half`, `half_lt_abs_cos_three_mul_thetaAngle`,
  `abs_cos_six_mul_thetaAngle_lt_half`.
- :
  `not_isEventuallyPeriodicSeq_abelianComplexityPowFour_mod_two`.
- : `abelianComplexity_seqB_not_isKRegular_rat`,
  `abelianComplexity_seqB_not_isKRegular_int`,
  `seqB_isAutomatic_and_abelianComplexity_not_isRegular`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_03837

open InfiniteWord TauCeti PaperLib.Computability

/-! ### 1. Eigenvalue, Root of Unity, and Polar Representation -/

section SpectralParameters

private lemma real_cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]
  ring

private lemma real_sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_three]

/-- Primitive third root of unity `ω = exp(2πi / 3) = -1/2 + i√3/2`. -/
noncomputable def omega : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 3)

/-- Definitional unfolding of `omega`. -/
theorem omega_def : omega = Complex.exp (2 * Real.pi * Complex.I / 3) :=
  rfl

/-- Cartesian form `ω = -1/2 + (√3 / 2) * I`. -/
theorem omega_eq_cartesian :
    omega = ((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [omega_def, show 2 * Real.pi * Complex.I / 3 =
    (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, real_cos_two_pi_div_three,
    real_sin_two_pi_div_three]

private lemma omega_sq : omega ^ 2 = -omega - 1 := by
  rw [omega_eq_cartesian]
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  calc
    (((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) ^ 2
      = (1 / 4 : ℂ) + (((Real.sqrt 3 : ℝ) : ℂ) ^ 2 / 4) * Complex.I ^ 2 -
          ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
    _ = -(((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) - 1 := by
        rw [h3, Complex.I_sq]
        push_cast
        ring

private lemma omega_cube : omega ^ 3 = 1 := by
  calc
    omega ^ 3 = omega * omega ^ 2 := by ring
    _ = omega * (-omega - 1) := by rw [omega_sq]
    _ = -omega ^ 2 - omega := by ring
    _ = -(-omega - 1) - omega := by rw [omega_sq]
    _ = 1 := by ring

/-- Complex eigenvalue `λ = 3 + ω = (5 + i√3) / 2` of `sigmaMatrix`. -/
noncomputable def lambdaEig : ℂ :=
  3 + omega

/-- Definitional unfolding of `lambdaEig`. -/
theorem lambdaEig_def : lambdaEig = 3 + omega :=
  rfl

/-- Cartesian form `λ = 5/2 + (√3 / 2) * I`. -/
theorem lambdaEig_eq_cartesian :
    lambdaEig = ((5 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [lambdaEig_def, omega_eq_cartesian]
  push_cast
  ring

/-- Polar angle `θ = arctan(√3 / 5)` of `λ = √7 * exp(iθ)`. -/
noncomputable def thetaAngle : ℝ :=
  Real.arctan (Real.sqrt 3 / 5)

/-- Definitional unfolding of `thetaAngle`. -/
theorem thetaAngle_def : thetaAngle = Real.arctan (Real.sqrt 3 / 5) :=
  rfl

/-- Polar factorization `λ = √7 * exp(iθ)`. -/
theorem lambdaEig_eq_sqrt_seven_mul_exp :
    lambdaEig = (Real.sqrt 7 : ℂ) * Complex.exp ((thetaAngle : ℂ) * Complex.I) := by
  have hsqrt_rad : Real.sqrt (1 + (Real.sqrt 3 / 5) ^ 2) = Real.sqrt 7 * (2 / 5) := by
    have h1 : 1 + (Real.sqrt 3 / 5) ^ 2 = 7 * (2 / 5) ^ 2 := by
      have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      linarith
    rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hcos : Real.sqrt 7 * Real.cos thetaAngle = 5 / 2 := by
    rw [thetaAngle_def, Real.cos_arctan, hsqrt_rad]
    have hs7 : Real.sqrt 7 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp
  have hsin : Real.sqrt 7 * Real.sin thetaAngle = Real.sqrt 3 / 2 := by
    rw [thetaAngle_def, Real.sin_arctan, hsqrt_rad]
    have hs7 : Real.sqrt 7 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_add, ← mul_assoc,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, hcos, hsin, lambdaEig_eq_cartesian]

/-- Polar power identity `λ^m = (√7)^m * exp(i m θ)` for all `m : ℕ`. -/
theorem lambdaEig_pow_eq (m : ℕ) :
    lambdaEig ^ m =
      Complex.ofReal (Real.sqrt 7 ^ m) * Complex.exp (((m : ℝ) * thetaAngle : ℝ) * Complex.I) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [pow_succ, ih, lambdaEig_eq_sqrt_seven_mul_exp]
    have hexp : Complex.exp (((m : ℝ) * thetaAngle : ℝ) * Complex.I) *
        Complex.exp ((thetaAngle : ℂ) * Complex.I) =
        Complex.exp ((((m + 1 : ℕ) : ℝ) * thetaAngle : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      Complex.ofReal (Real.sqrt 7 ^ m) * Complex.exp (((m : ℝ) * thetaAngle : ℝ) * Complex.I) *
          ((Real.sqrt 7 : ℂ) * Complex.exp ((thetaAngle : ℂ) * Complex.I))
        = Complex.ofReal (Real.sqrt 7 ^ m) * Complex.ofReal (Real.sqrt 7) *
            (Complex.exp (((m : ℝ) * thetaAngle : ℝ) * Complex.I) *
              Complex.exp ((thetaAngle : ℂ) * Complex.I)) := by ring
      _ = Complex.ofReal (Real.sqrt 7 ^ (m + 1)) *
            Complex.exp ((((m + 1 : ℕ) : ℝ) * thetaAngle : ℝ) * Complex.I) := by
          rw [hexp, ← Complex.ofReal_mul, ← pow_succ]

private lemma re_ofReal_mul_cos_add_sin_I (r c s : ℝ) :
    (Complex.ofReal r * (Complex.ofReal c + Complex.ofReal s * Complex.I)).re = r * c := by
  rw [mul_add, ← Complex.ofReal_mul, ← mul_assoc, ← Complex.ofReal_mul]
  simp

private lemma im_ofReal_mul_cos_add_sin_I (r c s : ℝ) :
    (Complex.ofReal r * (Complex.ofReal c + Complex.ofReal s * Complex.I)).im = r * s := by
  rw [mul_add, ← Complex.ofReal_mul, ← mul_assoc, ← Complex.ofReal_mul]
  simp

private lemma re_lambdaEig_pow (m : ℕ) :
    (lambdaEig ^ m).re = Real.sqrt 7 ^ m * Real.cos ((m : ℝ) * thetaAngle) := by
  rw [lambdaEig_pow_eq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  exact re_ofReal_mul_cos_add_sin_I _ _ _

private lemma im_lambdaEig_pow (m : ℕ) :
    (lambdaEig ^ m).im = Real.sqrt 7 ^ m * Real.sin ((m : ℝ) * thetaAngle) := by
  rw [lambdaEig_pow_eq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  exact im_ofReal_mul_cos_add_sin_I _ _ _

end SpectralParameters

/-! ### 2. Unweighted and Weighted Letter-Count Identities -/

section WeightedSums

/-- **Unweighted letter-count sum**:
`N_m(0) + N_m(1) + N_m(2) = 4^m`. -/
theorem sum_countN_eq_pow_four (m : ℕ) :
    countN m 0 + countN m 1 + countN m 2 = 4 ^ m := by
  have hs := sum_countN m
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton] at hs
  omega

/-- **`ω`-weighted letter-count sum**:
`N_m(0) + ω * N_m(1) + ω^2 * N_m(2) = λ^m`. -/
theorem sum_omega_pow_mul_countN_eq_lambda_pow (m : ℕ) :
    (countN m 0 : ℂ) + omega * (countN m 1 : ℂ) + omega ^ 2 * (countN m 2 : ℂ) =
      lambdaEig ^ m := by
  induction m with
  | zero =>
    have h00 : countN 0 0 = 1 := by simp
    have h01 : countN 0 1 = 0 := by
      rw [countN_zero, ite_eq_right (by decide : (1 : ZMod 3) ≠ 0)]
    have h02 : countN 0 2 = 0 := by
      rw [countN_zero, ite_eq_right (by decide : (2 : ZMod 3) ≠ 0)]
    rw [h00, h01, h02]
    simp
  | succ m ih =>
    have hs0 : countN (m + 1) 0 = 3 * countN m 0 + countN m 2 := by
      rw [countN_succ, show (0 : ZMod 3) - 1 = 2 by decide]
    have hs1 : countN (m + 1) 1 = 3 * countN m 1 + countN m 0 := by
      rw [countN_succ, show (1 : ZMod 3) - 1 = 0 by decide]
    have hs2 : countN (m + 1) 2 = 3 * countN m 2 + countN m 1 := by
      rw [countN_succ, show (2 : ZMod 3) - 1 = 1 by decide]
    rw [hs0, hs1, hs2]
    push_cast
    calc
      (3 * (countN m 0 : ℂ) + (countN m 2 : ℂ)) +
          omega * (3 * (countN m 1 : ℂ) + (countN m 0 : ℂ)) +
          omega ^ 2 * (3 * (countN m 2 : ℂ) + (countN m 1 : ℂ))
        = (3 + omega) * ((countN m 0 : ℂ) + omega * (countN m 1 : ℂ) +
            omega ^ 2 * (countN m 2 : ℂ)) +
          (1 - omega ^ 3) * (countN m 2 : ℂ) := by ring
      _ = lambdaEig * lambdaEig ^ m + (1 - 1) * (countN m 2 : ℂ) := by
          nth_rw 1 [← lambdaEig_def]
          rw [ih, omega_cube]
      _ = lambdaEig ^ (m + 1) := by ring

end WeightedSums

/-! ### 3. Closed-Form Cosine Formula -/

section CosineFormula

private lemma real_system_countN (m : ℕ) :
    ((countN m 0 : ℝ) + (countN m 1 : ℝ) + (countN m 2 : ℝ) = (4 : ℝ) ^ m) ∧
      ((countN m 0 : ℝ) - (1 / 2) * (countN m 1 : ℝ) - (1 / 2) * (countN m 2 : ℝ) =
        Real.sqrt 7 ^ m * Real.cos ((m : ℝ) * thetaAngle)) ∧
      ((Real.sqrt 3 / 2) * (countN m 1 : ℝ) - (Real.sqrt 3 / 2) * (countN m 2 : ℝ) =
        Real.sqrt 7 ^ m * Real.sin ((m : ℝ) * thetaAngle)) := by
  have hsumR : (countN m 0 : ℝ) + (countN m 1 : ℝ) + (countN m 2 : ℝ) = (4 : ℝ) ^ m := by
    exact_mod_cast sum_countN_eq_pow_four m
  have hw := sum_omega_pow_mul_countN_eq_lambda_pow m
  have homega2 : omega ^ 2 =
      ((-1 / 2 : ℝ) : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [omega_sq, omega_eq_cartesian]
    push_cast
    ring
  have him1 : omega.im = Real.sqrt 3 / 2 := by
    rw [omega_eq_cartesian]
    simp
  have him2 : (omega ^ 2).im = -(Real.sqrt 3 / 2) := by
    rw [homega2]
    simp
  have hre : (countN m 0 : ℝ) - (1 / 2) * (countN m 1 : ℝ) - (1 / 2) * (countN m 2 : ℝ) =
      Real.sqrt 7 ^ m * Real.cos ((m : ℝ) * thetaAngle) := by
    have h := congrArg Complex.re hw
    rw [re_lambdaEig_pow] at h
    have hre1 : omega.re = -1 / 2 := by
      rw [omega_eq_cartesian]
      simp
    have hre2 : (omega ^ 2).re = -1 / 2 := by
      rw [homega2]
      simp
    simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      mul_zero, sub_zero] at h
    rw [hre1, hre2] at h
    linarith
  have him : (Real.sqrt 3 / 2) * (countN m 1 : ℝ) - (Real.sqrt 3 / 2) * (countN m 2 : ℝ) =
      Real.sqrt 7 ^ m * Real.sin ((m : ℝ) * thetaAngle) := by
    have h := congrArg Complex.im hw
    rw [im_lambdaEig_pow] at h
    simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im] at h
    rw [him1, him2] at h
    linarith
  exact ⟨hsumR, hre, him⟩

private lemma three_half_countN_sub (m : ℕ) :
    (3 / 2 : ℝ) * (countN m 1 : ℝ) - (3 / 2 : ℝ) * (countN m 2 : ℝ) =
      Real.sqrt 3 * Real.sqrt 7 ^ m * Real.sin ((m : ℝ) * thetaAngle) := by
  obtain ⟨_, _, h3⟩ := real_system_countN m
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc
    (3 / 2 : ℝ) * (countN m 1 : ℝ) - (3 / 2 : ℝ) * (countN m 2 : ℝ)
      = (Real.sqrt 3 ^ 2 / 2) * (countN m 1 : ℝ) -
          (Real.sqrt 3 ^ 2 / 2) * (countN m 2 : ℝ) := by rw [hs3]
    _ = Real.sqrt 3 *
          ((Real.sqrt 3 / 2) * (countN m 1 : ℝ) - (Real.sqrt 3 / 2) * (countN m 2 : ℝ)) := by
        ring
    _ = Real.sqrt 3 * Real.sqrt 7 ^ m * Real.sin ((m : ℝ) * thetaAngle) := by
        rw [h3]
        ring

/-- Formula `3 * N_m(0) = 4^m + 2 * (√7)^m * cos(mθ)`. -/
theorem three_mul_countN_zero (m : ℕ) :
    3 * (countN m 0 : ℝ) =
      (4 : ℝ) ^ m + 2 * Real.sqrt 7 ^ m * Real.cos ((m : ℝ) * thetaAngle) := by
  obtain ⟨h1, h2, _⟩ := real_system_countN m
  linarith

/-- Formula `3 * N_m(1) = 4^m - (√7)^m * cos(mθ) + √3 * (√7)^m * sin(mθ)`. -/
theorem three_mul_countN_one (m : ℕ) :
    3 * (countN m 1 : ℝ) =
      (4 : ℝ) ^ m - Real.sqrt 7 ^ m * Real.cos ((m : ℝ) * thetaAngle) +
        Real.sqrt 3 * Real.sqrt 7 ^ m * Real.sin ((m : ℝ) * thetaAngle) := by
  obtain ⟨h1, h2, _⟩ := real_system_countN m
  linarith [three_half_countN_sub m]

/-- Formula `3 * N_m(2) = 4^m - (√7)^m * cos(mθ) - √3 * (√7)^m * sin(mθ)`. -/
theorem three_mul_countN_two (m : ℕ) :
    3 * (countN m 2 : ℝ) =
      (4 : ℝ) ^ m - Real.sqrt 7 ^ m * Real.cos ((m : ℝ) * thetaAngle) -
        Real.sqrt 3 * Real.sqrt 7 ^ m * Real.sin ((m : ℝ) * thetaAngle) := by
  obtain ⟨h1, h2, _⟩ := real_system_countN m
  linarith [three_half_countN_sub m]

private lemma eq_zero_or_one_or_two (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  have ha : a.val < 3 := ZMod.val_lt a
  have hval : (a.val : ZMod 3) = a := ZMod.natCast_zmod_val a
  rcases (show a.val = 0 ∨ a.val = 1 ∨ a.val = 2 by omega) with h | h | h
  · left; rw [← hval, h, Nat.cast_zero]
  · right; left; rw [← hval, h, Nat.cast_one]
  · right; right; rw [← hval, h]; rfl

private lemma sqrt_seven_pow_eq_rpow (m : ℕ) :
    Real.sqrt 7 ^ m = (7 : ℝ) ^ ((m : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((7 : ℝ) ^ (1 / 2 : ℝ)) m,
    ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

/-- **Trigonometric closed formula for `N_m(a)`**:
for every `m : ℕ` and letter `a : ZMod 3`,
`N_m(a) = (4^m + 2 * 7^(m/2) * cos(mθ - 2π a / 3)) / 3`. -/
theorem countN_eq_cos (m : ℕ) (a : ZMod 3) :
    (countN m a : ℝ) =
      ((4 : ℝ) ^ m + 2 * (7 : ℝ) ^ ((m : ℝ) / 2) *
        Real.cos ((m : ℝ) * thetaAngle - 2 * Real.pi / 3 * (a.val : ℝ))) / 3 := by
  rw [← sqrt_seven_pow_eq_rpow]
  rcases eq_zero_or_one_or_two a with rfl | rfl | rfl
  · have hval : ((0 : ZMod 3).val : ℝ) = 0 := by simp
    rw [hval, mul_zero, sub_zero]
    linarith [three_mul_countN_zero m]
  · have hval : ((1 : ZMod 3).val : ℝ) = 1 := by
      have hv : (1 : ZMod 3).val = 1 := by decide
      rw [hv, Nat.cast_one]
    rw [hval, mul_one, Real.cos_sub, real_cos_two_pi_div_three, real_sin_two_pi_div_three]
    linarith [three_mul_countN_one m]
  · have hval : ((2 : ZMod 3).val : ℝ) = 2 := by
      have hv : (2 : ZMod 3).val = 2 := by decide
      rw [hv]
      exact Nat.cast_ofNat
    rw [hval]
    have hcos : Real.cos ((m : ℝ) * thetaAngle - 2 * Real.pi / 3 * 2) =
        Real.cos ((m : ℝ) * thetaAngle) * (-1 / 2) -
          Real.sin ((m : ℝ) * thetaAngle) * (Real.sqrt 3 / 2) := by
      rw [show (m : ℝ) * thetaAngle - 2 * Real.pi / 3 * 2 =
        ((m : ℝ) * thetaAngle + 2 * Real.pi / 3) - 2 * Real.pi by ring,
        Real.cos_sub_two_pi, Real.cos_add, real_cos_two_pi_div_three,
        real_sin_two_pi_div_three]
    rw [hcos]
    linarith [three_mul_countN_two m]

end CosineFormula

/-! ### 4. Irrationality of `θ / π` -/

section Irrationality

/-- Exact evaluation `cos(2θ) = 11 / 14`. -/
theorem cos_two_mul_thetaAngle : Real.cos (2 * thetaAngle) = 11 / 14 := by
  have hcos := countN_eq_cos 2 0
  have h20 : countN 2 0 = 9 := countN_one_and_two.2.1
  have hval : ((0 : ZMod 3).val : ℝ) = 0 := by simp
  have h7 : (7 : ℝ) ^ (((2 : ℕ) : ℝ) / 2) = 7 := by
    rw [show (((2 : ℕ) : ℝ) / 2) = (1 : ℝ) by norm_num, Real.rpow_one]
  rw [h20, hval, mul_zero, sub_zero, h7] at hcos
  push_cast at hcos
  linarith

/-- **Irrationality of `θ / π`**, proved via `cos(2θ) = 11 / 14`
and Niven's theorem. -/
theorem irrational_thetaAngle_div_pi : Irrational (thetaAngle / Real.pi) := by
  intro hrat
  obtain ⟨q, hq⟩ := hrat
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have htheta : 2 * thetaAngle = ((2 * q : ℚ) : ℝ) * Real.pi := by
    have hq' : (q : ℝ) = thetaAngle / Real.pi := hq
    push_cast
    field_simp [hpi] at hq' ⊢
    linarith
  have hniven := niven ⟨2 * q, htheta⟩ ⟨11 / 14, by push_cast; exact cos_two_mul_thetaAngle⟩
  rw [cos_two_mul_thetaAngle] at hniven
  norm_num at hniven

end Irrationality

/-! ### 5. Parity Characterization for `g(3n)` and Figure 1 Values -/

section ParityCharacterization

private lemma countN_three_mul_add_cycle (k : ℕ) :
    (countN (3 * k + 1) 0 % 2 = 1 ∧ countN (3 * k + 1) 1 % 2 = 1 ∧
      countN (3 * k + 1) 2 % 2 = 0) ∧
    (countN (3 * k + 2) 0 % 2 = 1 ∧ countN (3 * k + 2) 1 % 2 = 0 ∧
      countN (3 * k + 2) 2 % 2 = 1) ∧
    (countN (3 * k + 3) 0 % 2 = 0 ∧ countN (3 * k + 3) 1 % 2 = 1 ∧
      countN (3 * k + 3) 2 % 2 = 1) := by
  have hstep : ∀ a b c : ℕ, a % 2 = 1 → b % 2 = 1 → c % 2 = 0 →
      (3 * a + c) % 2 = 1 ∧ (3 * b + a) % 2 = 0 ∧ (3 * c + b) % 2 = 1 := by
    intro a b c ha hb hc
    omega
  have hs0 : (0 : ZMod 3) - 1 = 2 := by decide
  have hs1 : (1 : ZMod 3) - 1 = 0 := by decide
  have hs2 : (2 : ZMod 3) - 1 = 1 := by decide
  induction k with
  | zero =>
    have h10 : countN 1 0 % 2 = 1 := by rw [countN_one_and_two.1.1]
    have h11 : countN 1 1 % 2 = 1 := by rw [countN_one_and_two.1.2.1]
    have h12 : countN 1 2 % 2 = 0 := by rw [countN_one_and_two.1.2.2]
    have h2 : countN 2 0 % 2 = 1 ∧ countN 2 1 % 2 = 0 ∧ countN 2 2 % 2 = 1 := by
      rw [countN_succ 1 0, countN_succ 1 1, countN_succ 1 2, hs0, hs1, hs2]
      exact hstep _ _ _ h10 h11 h12
    have h3 : countN 3 0 % 2 = 0 ∧ countN 3 1 % 2 = 1 ∧ countN 3 2 % 2 = 1 := by
      rw [countN_succ 2 0, countN_succ 2 1, countN_succ 2 2, hs0, hs1, hs2]
      have hs := hstep _ _ _ h2.2.2 h2.1 h2.2.1
      exact ⟨hs.2.1, hs.2.2, hs.1⟩
    exact ⟨⟨h10, h11, h12⟩, h2, h3⟩
  | succ k ih =>
    have hk1 : 3 * (k + 1) + 1 = (3 * k + 3) + 1 := by omega
    have hk2 : 3 * (k + 1) + 2 = (3 * (k + 1) + 1) + 1 := by omega
    have hk3 : 3 * (k + 1) + 3 = (3 * (k + 1) + 2) + 1 := by omega
    have h1 : countN (3 * (k + 1) + 1) 0 % 2 = 1 ∧ countN (3 * (k + 1) + 1) 1 % 2 = 1 ∧
        countN (3 * (k + 1) + 1) 2 % 2 = 0 := by
      rw [hk1, countN_succ (3 * k + 3) 0, countN_succ (3 * k + 3) 1, countN_succ (3 * k + 3) 2,
        hs0, hs1, hs2]
      have hs := hstep _ _ _ ih.2.2.2.1 ih.2.2.2.2 ih.2.2.1
      exact ⟨hs.2.2, hs.1, hs.2.1⟩
    have h2 : countN (3 * (k + 1) + 2) 0 % 2 = 1 ∧ countN (3 * (k + 1) + 2) 1 % 2 = 0 ∧
        countN (3 * (k + 1) + 2) 2 % 2 = 1 := by
      rw [hk2, countN_succ (3 * (k + 1) + 1) 0, countN_succ (3 * (k + 1) + 1) 1,
        countN_succ (3 * (k + 1) + 1) 2, hs0, hs1, hs2]
      exact hstep _ _ _ h1.1 h1.2.1 h1.2.2
    have h3 : countN (3 * (k + 1) + 3) 0 % 2 = 0 ∧ countN (3 * (k + 1) + 3) 1 % 2 = 1 ∧
        countN (3 * (k + 1) + 3) 2 % 2 = 1 := by
      rw [hk3, countN_succ (3 * (k + 1) + 2) 0, countN_succ (3 * (k + 1) + 2) 1,
        countN_succ (3 * (k + 1) + 2) 2, hs0, hs1, hs2]
      have hs := hstep _ _ _ h2.2.2 h2.1 h2.2.1
      exact ⟨hs.2.1, hs.2.2, hs.1⟩
    exact ⟨h1, h2, h3⟩

private lemma countN_three_mul_mod_two {n : ℕ} (hn : 0 < n) :
    countN (3 * n) 0 % 2 = 0 ∧ countN (3 * n) 1 % 2 = 1 ∧ countN (3 * n) 2 % 2 = 1 := by
  have hn1 : 3 * n = 3 * (n - 1) + 3 := by omega
  rw [hn1]
  exact (countN_three_mul_add_cycle (n - 1)).2.2

private lemma sup_zmod3_eq (f : ZMod 3 → ℕ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (max (f 0) (f 1)) (f 2) := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun a _ ↦ ?_
    rcases eq_zero_or_one_or_two a with rfl | rfl | rfl <;> omega
  · have h0 : f 0 ≤ Finset.univ.sup' Finset.univ_nonempty f :=
      Finset.le_sup' f (Finset.mem_univ (0 : ZMod 3))
    have h1 : f 1 ≤ Finset.univ.sup' Finset.univ_nonempty f :=
      Finset.le_sup' f (Finset.mem_univ (1 : ZMod 3))
    have h2 : f 2 ≤ Finset.univ.sup' Finset.univ_nonempty f :=
      Finset.le_sup' f (Finset.mem_univ (2 : ZMod 3))
    omega

private lemma inf_zmod3_eq (f : ZMod 3 → ℕ) :
    Finset.univ.inf' Finset.univ_nonempty f = min (min (f 0) (f 1)) (f 2) := by
  apply le_antisymm
  · have h0 : Finset.univ.inf' Finset.univ_nonempty f ≤ f 0 :=
      Finset.inf'_le f (Finset.mem_univ (0 : ZMod 3))
    have h1 : Finset.univ.inf' Finset.univ_nonempty f ≤ f 1 :=
      Finset.inf'_le f (Finset.mem_univ (1 : ZMod 3))
    have h2 : Finset.univ.inf' Finset.univ_nonempty f ≤ f 2 :=
      Finset.inf'_le f (Finset.mem_univ (2 : ZMod 3))
    omega
  · refine Finset.le_inf' _ _ fun a _ ↦ ?_
    rcases eq_zero_or_one_or_two a with rfl | rfl | rfl <;> omega

private lemma nat_range_three_mod_two_eq_zero_iff {x y z : ℕ}
    (hx : x % 2 = 0) (hy : y % 2 = 1) (hz : z % 2 = 1) :
    (max (max x y) z - min (min x y) z) % 2 = 0 ↔ (y < x ∧ x < z) ∨ (z < x ∧ x < y) := by
  rcases le_total x y with hxy | hyx <;> rcases le_total y z with hyz | hzy <;>
    rcases le_total x z with hxz | hzx <;>
    simp only [Nat.max_eq_left, Nat.max_eq_right, Nat.min_eq_left, Nat.min_eq_right, *] <;>
    omega

private lemma real_strictly_between_iff {x y z : ℝ} :
    (y < x ∧ x < z) ∨ (z < x ∧ x < y) ↔ (x - y) * (x - z) < 0 := by
  rw [mul_neg_iff]
  constructor
  · rintro (⟨hyx, hxz⟩ | ⟨hzx, hxy⟩)
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩

private lemma countN_diff_prod (m : ℕ) :
    ((countN m 0 : ℝ) - (countN m 1 : ℝ)) * ((countN m 0 : ℝ) - (countN m 2 : ℝ)) =
      ((Real.sqrt 7 ^ m) ^ 2 / 3) * (4 * Real.cos ((m : ℝ) * thetaAngle) ^ 2 - 1) := by
  have h01 : 3 * ((countN m 0 : ℝ) - (countN m 1 : ℝ)) =
      Real.sqrt 7 ^ m *
        (3 * Real.cos ((m : ℝ) * thetaAngle) - Real.sqrt 3 * Real.sin ((m : ℝ) * thetaAngle)) := by
    linarith [three_mul_countN_zero m, three_mul_countN_one m]
  have h02 : 3 * ((countN m 0 : ℝ) - (countN m 2 : ℝ)) =
      Real.sqrt 7 ^ m *
        (3 * Real.cos ((m : ℝ) * thetaAngle) + Real.sqrt 3 * Real.sin ((m : ℝ) * thetaAngle)) := by
    linarith [three_mul_countN_zero m, three_mul_countN_two m]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsin : Real.sin ((m : ℝ) * thetaAngle) ^ 2 =
      1 - Real.cos ((m : ℝ) * thetaAngle) ^ 2 := Real.sin_sq _
  calc
    ((countN m 0 : ℝ) - (countN m 1 : ℝ)) * ((countN m 0 : ℝ) - (countN m 2 : ℝ))
      = (3 * ((countN m 0 : ℝ) - (countN m 1 : ℝ))) *
          (3 * ((countN m 0 : ℝ) - (countN m 2 : ℝ))) / 9 := by ring
    _ = (Real.sqrt 7 ^ m) ^ 2 *
          (9 * Real.cos ((m : ℝ) * thetaAngle) ^ 2 -
            Real.sqrt 3 ^ 2 * Real.sin ((m : ℝ) * thetaAngle) ^ 2) / 9 := by
        rw [h01, h02]
        ring
    _ = ((Real.sqrt 7 ^ m) ^ 2 / 3) * (4 * Real.cos ((m : ℝ) * thetaAngle) ^ 2 - 1) := by
        rw [hs3, hsin]
        ring

private lemma four_mul_sq_sub_one_lt_zero_iff (u : ℝ) :
    4 * u ^ 2 - 1 < 0 ↔ |u| < 1 / 2 := by
  have hfac : 4 * u ^ 2 - 1 = (2 * |u| - 1) * (2 * |u| + 1) := by
    rw [← sq_abs u]
    ring
  have hpos : 0 < 2 * |u| + 1 := by positivity
  rw [hfac, mul_neg_iff]
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · linarith
    · linarith
  · intro hlt
    exact Or.inr ⟨by linarith, hpos⟩

/-- **Parity equivalence for `g(3n)`**:
for all `n ≥ 1`, `countRange (3 * n)` is even if and only if `|cos(3 * n * θ)| < 1 / 2`. -/
theorem even_countRange_three_mul_iff_abs_cos_lt_half {n : ℕ} (hn : 0 < n) :
    Even (countRange (3 * n)) ↔ |Real.cos (((3 * n : ℕ) : ℝ) * thetaAngle)| < 1 / 2 := by
  obtain ⟨h0, h1, h2⟩ := countN_three_mul_mod_two hn
  have hrng : countRange (3 * n) =
      max (max (countN (3 * n) 0) (countN (3 * n) 1)) (countN (3 * n) 2) -
        min (min (countN (3 * n) 0) (countN (3 * n) 1)) (countN (3 * n) 2) := by
    rw [countRange_def, sup_zmod3_eq, inf_zmod3_eq]
  rw [Nat.even_iff, hrng, nat_range_three_mod_two_eq_zero_iff h0 h1 h2]
  have hcast_iff :
      (countN (3 * n) 1 < countN (3 * n) 0 ∧ countN (3 * n) 0 < countN (3 * n) 2) ∨
        (countN (3 * n) 2 < countN (3 * n) 0 ∧ countN (3 * n) 0 < countN (3 * n) 1) ↔
      ((countN (3 * n) 0 : ℝ) - (countN (3 * n) 1 : ℝ)) *
        ((countN (3 * n) 0 : ℝ) - (countN (3 * n) 2 : ℝ)) < 0 := by
    rw [← real_strictly_between_iff]
    exact_mod_cast Iff.rfl
  rw [hcast_iff, countN_diff_prod]
  have hpos : 0 < (Real.sqrt 7 ^ (3 * n)) ^ 2 / 3 := by positivity
  rw [mul_neg_iff]
  have hnot : ¬ (Real.sqrt 7 ^ (3 * n)) ^ 2 / 3 < 0 := not_lt.mpr hpos.le
  simp only [hpos, true_and, hnot, false_and, or_false]
  exact four_mul_sq_sub_one_lt_zero_iff _

/-- Modulo-`2` remainder form of `even_countRange_three_mul_iff_abs_cos_lt_half`:
for all `n ≥ 1`, `countRange (3 * n) % 2 = 0 ↔ |cos(3 * n * θ)| < 1 / 2`. -/
theorem countRange_three_mul_mod_two_eq_zero_iff {n : ℕ} (hn : 0 < n) :
    countRange (3 * n) % 2 = 0 ↔ |Real.cos (((3 * n : ℕ) : ℝ) * thetaAngle)| < 1 / 2 :=
  (Nat.even_iff).symm.trans (even_countRange_three_mul_iff_abs_cos_lt_half hn)

private lemma cos_three_mul_thetaAngle_eq :
    Real.cos (3 * thetaAngle) = 10 / (7 * Real.sqrt 7) := by
  have h1 := three_mul_countN_zero 1
  have h10 : countN 1 0 = 3 := countN_one_and_two.1.1
  rw [h10] at h1
  simp only [Nat.cast_ofNat, pow_one, Nat.cast_one, one_mul] at h1
  have hs7 : Real.sqrt 7 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hcos1 : Real.cos thetaAngle = 5 / (2 * Real.sqrt 7) := by
    field_simp [hs7]
    linarith
  rw [Real.cos_three_mul, hcos1]
  have hs7sq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  field_simp [hs7]
  nlinarith [hs7sq]

/-- Figure 1 verification at `n = 1`:
`1 / 2 < |cos(3 * 1 * θ)|` (matching `|cos(3θ)| = 10 / (7√7) ≈ 0.5399 > 1 / 2`). -/
theorem half_lt_abs_cos_three_mul_thetaAngle :
    1 / 2 < |Real.cos (((3 * 1 : ℕ) : ℝ) * thetaAngle)| := by
  have h3eq : ((3 * 1 : ℕ) : ℝ) * thetaAngle = 3 * thetaAngle := by norm_num
  rw [h3eq, cos_three_mul_thetaAngle_eq]
  have hpos : (0 : ℝ) < 10 / (7 * Real.sqrt 7) := by positivity
  rw [abs_of_pos hpos, lt_div_iff₀ (by positivity)]
  have hs7sq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hsq : (7 * Real.sqrt 7) ^ 2 < 20 ^ 2 := by nlinarith [hs7sq]
  have hlt : 7 * Real.sqrt 7 < 20 := by nlinarith
  linarith

/-- Figure 1 verification at `n = 2`:
`|cos(3 * 2 * θ)| < 1 / 2` (matching `|cos(6θ)| = 143 / 343 ≈ 0.4169 < 1 / 2`). -/
theorem abs_cos_six_mul_thetaAngle_lt_half :
    |Real.cos (((3 * 2 : ℕ) : ℝ) * thetaAngle)| < 1 / 2 := by
  have hcos6 : Real.cos (((3 * 2 : ℕ) : ℝ) * thetaAngle) = -143 / 343 := by
    have h6eq : ((3 * 2 : ℕ) : ℝ) * thetaAngle = 2 * (3 * thetaAngle) := by ring
    rw [h6eq, Real.cos_two_mul, cos_three_mul_thetaAngle_eq]
    have hs7sq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    have hs7 : Real.sqrt 7 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hs7]
    nlinarith [hs7sq]
  rw [hcos6]
  norm_num

end ParityCharacterization

/-! ### 6. Non-Eventual-Periodicity and Main Theorem -/

section NonRegularity

private lemma exists_ge_fract_mem_Icc_of_isEquidistributedModOne {s : ℕ → ℝ}
    (hs : Real.IsEquidistributedModOne s) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (N₀ : ℕ) :
    ∃ n ≥ N₀, a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b := by
  have htend := (Real.isEquidistributedModOne_iff s).mp hs a b ha hab hb
  have hhalf_pos : 0 < (b - a) / 2 := by linarith
  have hhalf_lt : (b - a) / 2 < b - a := by linarith
  obtain ⟨M, hM⟩ := exists_nat_gt ((N₀ : ℝ) / ((b - a) / 2))
  have hM_mul : (N₀ : ℝ) < (M : ℝ) * ((b - a) / 2) := (div_lt_iff₀ hhalf_pos).mp hM
  have hev : ∀ᶠ N : ℕ in Filter.atTop,
      (b - a) / 2 <
        (((Finset.Icc 1 N).filter fun n ↦
          a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b).card : ℝ) / (N : ℝ) :=
    htend.eventually (eventually_gt_nhds hhalf_lt)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
  set N := max K (max M 1)
  have hNK : K ≤ N := le_max_left _ _
  have hNM : M ≤ N := (le_max_left M 1).trans (le_max_right _ _)
  have hN1 : 1 ≤ N := (le_max_right M 1).trans (le_max_right _ _)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hdiv := hK N hNK
  set F := (Finset.Icc 1 N).filter fun n ↦ a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b
  have hcard_gt : N₀ < F.card := by
    have h1 : (N₀ : ℝ) < (N : ℝ) * ((b - a) / 2) := by
      have hMN : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hNM
      nlinarith
    have h2 : (N : ℝ) * ((b - a) / 2) < (F.card : ℝ) := (lt_div_iff₀' hN_pos).mp hdiv
    exact Nat.cast_lt.mp (h1.trans h2)
  by_contra hnot
  push Not at hnot
  have hsub : F ⊆ Finset.Icc 1 N₀ := by
    intro n hn
    rw [Finset.mem_Icc]
    have hn_mem := (Finset.mem_filter.mp hn).1
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn_mem).1
    have hn_prop := (Finset.mem_filter.mp hn).2
    have hn_le : n ≤ N₀ := by
      by_contra hgt
      exact absurd hn_prop.2 (not_le.mpr (hnot n (by omega) hn_prop.1))
    exact ⟨hn1, hn_le⟩
  have hcard_le : F.card ≤ N₀ := by
    simpa [Nat.card_Icc] using Finset.card_le_card hsub
  omega

private lemma abs_cos_add_nat_mul_pi (x : ℝ) (n : ℕ) :
    |Real.cos (x + (n : ℝ) * Real.pi)| = |Real.cos x| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, show x + ((n : ℝ) + 1) * Real.pi = (x + (n : ℝ) * Real.pi) + Real.pi
      by ring, Real.cos_add_pi, abs_neg, ih]

private lemma abs_cos_add_int_mul_pi (x : ℝ) (k : ℤ) :
    |Real.cos (x + (k : ℝ) * Real.pi)| = |Real.cos x| := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · push_cast
    exact abs_cos_add_nat_mul_pi x n
  · rw [← Real.cos_neg (x + ((-n : ℤ) : ℝ) * Real.pi)]
    push_cast
    rw [show -(x + -(n : ℝ) * Real.pi) = -x + (n : ℝ) * Real.pi by ring,
      abs_cos_add_nat_mul_pi, Real.cos_neg]

private lemma abs_cos_eq_abs_cos_fract_mul_pi (x : ℝ) :
    |Real.cos x| = |Real.cos (Int.fract (x / Real.pi) * Real.pi)| := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hx : x = Int.fract (x / Real.pi) * Real.pi + (⌊x / Real.pi⌋ : ℝ) * Real.pi := by
    have hf : Int.fract (x / Real.pi) = x / Real.pi - (⌊x / Real.pi⌋ : ℝ) := rfl
    rw [hf]
    field_simp [hpi]
    ring
  conv_lhs => rw [hx]
  exact abs_cos_add_int_mul_pi _ _

private lemma abs_cos_mul_pi_gt_half {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 6) :
    1 / 2 < |Real.cos (u * Real.pi)| := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmem1 : u * Real.pi ∈ Set.Icc 0 Real.pi := ⟨by positivity, by nlinarith⟩
  have hmem2 : Real.pi / 3 ∈ Set.Icc 0 Real.pi := ⟨by positivity, by linarith⟩
  have hlt : u * Real.pi < Real.pi / 3 := by nlinarith
  have hcos : 1 / 2 < Real.cos (u * Real.pi) := by
    simpa [Real.cos_pi_div_three] using Real.strictAntiOn_cos hmem1 hmem2 hlt
  exact hcos.trans_le (le_abs_self _)

private lemma abs_cos_mul_pi_lt_half {u : ℝ} (hu0 : 5 / 12 ≤ u) (hu1 : u ≤ 1 / 2) :
    |Real.cos (u * Real.pi)| < 1 / 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmem1 : Real.pi / 3 ∈ Set.Icc 0 Real.pi := ⟨by positivity, by linarith⟩
  have hmem2 : u * Real.pi ∈ Set.Icc 0 Real.pi := ⟨by positivity, by nlinarith⟩
  have hmem3 : Real.pi / 2 ∈ Set.Icc 0 Real.pi := ⟨by positivity, by linarith⟩
  have hlt1 : Real.pi / 3 < u * Real.pi := by nlinarith
  have hle2 : u * Real.pi ≤ Real.pi / 2 := by nlinarith
  have hcos_lt : Real.cos (u * Real.pi) < 1 / 2 := by
    simpa [Real.cos_pi_div_three] using Real.strictAntiOn_cos hmem1 hmem2 hlt1
  have hcos_nonneg : 0 ≤ Real.cos (u * Real.pi) := by
    simpa [Real.cos_pi_div_two] using
      Real.cos_le_cos_of_nonneg_of_le_pi hmem2.1 hmem3.2 hle2
  rwa [abs_of_nonneg hcos_nonneg]

private lemma not_isEventuallyPeriodicSeq_countRange_mod_two :
    ¬ Function.IsEventuallyPeriodicSeq fun m : ℕ ↦ countRange m % 2 := by
  rintro ⟨N, p, hp, hper⟩
  set α : ℝ := ((3 * p : ℕ) : ℝ) * (thetaAngle / Real.pi)
  have hirr : Irrational α := irrational_thetaAngle_div_pi.natCast_mul (by omega)
  have heq : Real.IsEquidistributedModOne fun n : ℕ ↦ (n : ℝ) * α :=
    (Real.isEquidistributedModOne_nat_mul_iff α).mpr hirr
  set M := max N 1
  obtain ⟨n₁, hn₁_ge, hn₁_lo, hn₁_hi⟩ := exists_ge_fract_mem_Icc_of_isEquidistributedModOne
    heq (by norm_num) (by norm_num : (0 : ℝ) < 1 / 6) (by norm_num) M
  obtain ⟨n₂, hn₂_ge, hn₂_lo, hn₂_hi⟩ := exists_ge_fract_mem_Icc_of_isEquidistributedModOne
    heq (by norm_num : (0 : ℝ) ≤ 5 / 12) (by norm_num : (5 / 12 : ℝ) < 1 / 2) (by norm_num) M
  have hn₁_pos : 0 < p * n₁ := Nat.mul_pos hp (lt_of_lt_of_le (by omega) hn₁_ge)
  have hn₂_pos : 0 < p * n₂ := Nat.mul_pos hp (lt_of_lt_of_le (by omega) hn₂_ge)
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hs_eq : ∀ n : ℕ, (n : ℝ) * α = (((3 * (p * n) : ℕ) : ℝ) * thetaAngle) / Real.pi := by
    intro n
    dsimp only [α]
    push_cast
    field_simp [hpi]
  have hgt1 : 1 / 2 < |Real.cos (((3 * (p * n₁) : ℕ) : ℝ) * thetaAngle)| := by
    rw [abs_cos_eq_abs_cos_fract_mul_pi, ← hs_eq n₁]
    exact abs_cos_mul_pi_gt_half hn₁_lo hn₁_hi
  have hlt2 : |Real.cos (((3 * (p * n₂) : ℕ) : ℝ) * thetaAngle)| < 1 / 2 := by
    rw [abs_cos_eq_abs_cos_fract_mul_pi, ← hs_eq n₂]
    exact abs_cos_mul_pi_lt_half hn₂_lo hn₂_hi
  have hg1 : countRange (3 * (p * n₁)) % 2 ≠ 0 := by
    intro h
    rw [countRange_three_mul_mod_two_eq_zero_iff hn₁_pos] at h
    linarith
  have hg2 : countRange (3 * (p * n₂)) % 2 = 0 :=
    (countRange_three_mul_mod_two_eq_zero_iff hn₂_pos).mpr hlt2
  have hconst : ∀ n : ℕ, N ≤ n → countRange (n + 3 * p) % 2 = countRange n % 2 := by
    intro n hn
    have h1 : countRange (n + p) % 2 = countRange n % 2 := hper n hn
    have h2 : countRange ((n + p) + p) % 2 = countRange (n + p) % 2 := hper (n + p) (by omega)
    have h3 : countRange ((n + 2 * p) + p) % 2 = countRange (n + 2 * p) % 2 :=
      hper (n + 2 * p) (by omega)
    rw [show n + 3 * p = (n + 2 * p) + p by omega, h3,
      show n + 2 * p = (n + p) + p by omega, h2, h1]
  have hconst_ge_M : ∀ n : ℕ, M ≤ n →
      countRange (3 * (p * n)) % 2 = countRange (3 * (p * M)) % 2 := by
    intro n hnM
    induction n, hnM using Nat.le_induction with
    | base => rfl
    | succ n hnM ih =>
      have hgeN : N ≤ 3 * (p * n) := by
        have hMN : N ≤ M := le_max_left N 1
        have hmul1 : n ≤ p * n := Nat.le_mul_of_pos_left n hp
        omega
      have hadd : 3 * (p * (n + 1)) = 3 * (p * n) + 3 * p := by ring
      rw [hadd, hconst (3 * (p * n)) hgeN, ih]
  have heq12 : countRange (3 * (p * n₁)) % 2 = countRange (3 * (p * n₂)) % 2 :=
    (hconst_ge_M n₁ hn₁_ge).trans (hconst_ge_M n₂ hn₂_ge).symm
  omega

private lemma mod_two_step_periodic {a g : ℕ → ℕ}
    (hstep : ∀ k : ℕ, a (k + 1) = a k + 3 * g k)
    {N p : ℕ} (hper : ∀ m ≥ N, a (m + p) % 2 = a m % 2)
    {m : ℕ} (hm : N ≤ m) :
    g (m + p) % 2 = g m % 2 := by
  have h1 := hstep m
  have h2 := hstep (m + p)
  have hp1 := hper m hm
  have hp2 := hper (m + 1) (by omega)
  rw [show (m + 1) + p = (m + p) + 1 by omega] at hp2
  omega

/-- **Non-eventual-periodicity of `(ρ_b^{ab}(4^m) mod 2)_{m ≥ 0}`**. -/
theorem not_isEventuallyPeriodicSeq_abelianComplexityPowFour_mod_two :
    ¬ Function.IsEventuallyPeriodicSeq fun m : ℕ ↦
      oneSidedAbelianComplexity seqB (4 ^ m) % 2 := by
  rintro ⟨N, p, hp, hper⟩
  exact not_isEventuallyPeriodicSeq_countRange_mod_two
    ⟨N, p, hp, fun m hm ↦ mod_two_step_periodic
      (a := fun k ↦ oneSidedAbelianComplexity seqB (4 ^ k)) (g := countRange)
      abelianComplexityPowFour_succ hper hm⟩

private theorem not_isAutomatic_two_abelianComplexity_seqB_mod_two :
    ¬ IsAutomatic 2 fun n : ℕ ↦ oneSidedAbelianComplexity seqB n % 2 := by
  intro ha
  have hper : Function.IsEventuallyPeriodicSeq fun m : ℕ ↦
      oneSidedAbelianComplexity seqB ((2 ^ 2) ^ m) % 2 :=
    IsAutomatic.isEventuallyPeriodicSeq_pow (by norm_num) (by norm_num) ha
  rw [show (2 ^ 2 : ℕ) = 4 by norm_num] at hper
  exact not_isEventuallyPeriodicSeq_abelianComplexityPowFour_mod_two hper

/-- **Non-`(ℚ, 2)`-regularity of the abelian complexity of `seqB`**:
the rational-valued abelian complexity sequence `n ↦ (oneSidedAbelianComplexity seqB n : ℚ)` is
not `(ℚ, 2)`-regular. -/
theorem abelianComplexity_seqB_not_isKRegular_rat :
    ¬ IsKRegular ℚ 2 fun n : ℕ ↦ (oneSidedAbelianComplexity seqB n : ℚ) :=
  not_isKRegular_rat_of_not_isAutomatic_natMod (by norm_num) (by norm_num)
    not_isAutomatic_two_abelianComplexity_seqB_mod_two

/-- **Non-`(ℤ, 2)`-regularity of the abelian complexity of `seqB`**:
the integer-valued abelian complexity sequence `n ↦ (oneSidedAbelianComplexity seqB n : ℤ)` is
not `(ℤ, 2)`-regular. -/
theorem abelianComplexity_seqB_not_isKRegular_int :
    ¬ IsKRegular ℤ 2 fun n : ℕ ↦ (oneSidedAbelianComplexity seqB n : ℤ) :=
  not_isKRegular_int_of_not_isAutomatic_natMod (by norm_num) (by norm_num)
    not_isAutomatic_two_abelianComplexity_seqB_mod_two

/-- **Main theorem**: the binary sequence `seqB` is `2`-automatic while its
abelian complexity `oneSidedAbelianComplexity seqB` is not `(ℚ, 2)`-regular. -/
theorem seqB_isAutomatic_and_abelianComplexity_not_isRegular :
    IsAutomatic 2 seqB ∧
      ¬ IsKRegular ℚ 2 fun n : ℕ ↦ (oneSidedAbelianComplexity seqB n : ℚ) :=
  ⟨isAutomatic_two_seqB, abelianComplexity_seqB_not_isKRegular_rat⟩

/-- **Main theorem (integral form)**: the binary sequence `seqB` is
`2`-automatic while its abelian complexity `oneSidedAbelianComplexity seqB` is not
`(ℤ, 2)`-regular. -/
theorem seqB_isAutomatic_and_abelianComplexity_not_isKRegular_int :
    IsAutomatic 2 seqB ∧
      ¬ IsKRegular ℤ 2 fun n : ℕ ↦ (oneSidedAbelianComplexity seqB n : ℤ) :=
  ⟨isAutomatic_two_seqB, abelianComplexity_seqB_not_isKRegular_int⟩

end NonRegularity

end Papers.arxiv_2610_03837

end
