module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Warda, "Weakly nonlinear dynamics
   of follower-force-induced oscillations in Cosserat rods", arXiv:2605.14702 (v2),
   https://arxiv.org/abs/2605.14702v2, DOI: https://doi.org/10.1103/h38f-7zr1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14702.SpectralBasis

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Spectral Root Branches and Affine Enclosures for the Benchmark Cosserat Hopf Threshold

This module establishes the fifth-degree complex exponential Taylor bound, algebraic
right-half-plane square-root branches for the fourth-order transverse Cosserat characteristic
polynomial at $\kappa = 20$ and $\tilde{\gamma}_3 = 1/20$, and first-order affine enclosures for
the characteristic determinant and spectral roots on the benchmark neighborhood around
$(\tilde{\mathcal{F}}_{c,0}, \omega_{c,0}) = (17945/1000, 70243/1000)$ from `arXiv:2605.14702v2`
(`manuscript.tex`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_14702.taylorExpSix`, `Papers.arxiv_2605_14702.norm_exp_sub_taylorExpSix`:
  fifth-degree Taylor polynomial for `Complex.exp` with explicit sixth-order remainder bound.
* `Papers.arxiv_2605_14702.rhpSqrt`, `Papers.arxiv_2605_14702.sqrtDisc`,
  `Papers.arxiv_2605_14702.hopfSpectralSum`, `Papers.arxiv_2605_14702.hopfRootR1`,
  `Papers.arxiv_2605_14702.hopfRootR2`: algebraic right-half-plane complex square root and
  benchmark spectral root branches.
* `Papers.arxiv_2605_14702.hopfFcCenter`, `Papers.arxiv_2605_14702.hopfWcCenter`,
  `Papers.arxiv_2605_14702.hopfBallRho`,
  `Papers.arxiv_2605_14702.benchmark_newton_matrix_injective`,
  `Papers.arxiv_2605_14702.benchmark_hopf_aff_enclosures`: refined rational center, radius,
  Newton preconditioner injectivity, slit-plane positivity, Newton contraction bound, and rational
  enclosures on the benchmark square.

## Source correspondence

* `arXiv:2605.14702v2` (`manuscript.tex`), Section III and
  Appendix B.4: critical primal and adjoint boundary-value
  problems (`eq:linearization`, `eq:primal_eigenproblem`, `eq:adjoint_eigenproblem`) and benchmark
  Hopf threshold computation.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_14702

/-! ### Section 1: Exponential Remainder Bound and Right-Half-Plane Spectral Root Branches -/

/-- Fifth-degree Taylor polynomial $\sum_{m=0}^5 z^m / m!$ for `Complex.exp`. -/
noncomputable def taylorExpSix (z : ℂ) : ℂ :=
  1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120

theorem taylorExpSix_def (z : ℂ) :
    taylorExpSix z = 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120 := by rfl

/-- Explicit remainder bound $|\exp(z) - \sum_{m=0}^5 z^m/m!| \le \|z\|^6 / 360$ for
$\|z\| \le 7/2$. -/
theorem norm_exp_sub_taylorExpSix {z : ℂ} (hz : ‖z‖ ≤ 7 / 2) :
    ‖Complex.exp z - taylorExpSix z‖ ≤ ‖z‖ ^ 6 * (1 / 360) := by
  have hcond : ‖z‖ / ((6 : ℕ).succ : ℝ) ≤ 1 / 2 := by norm_num; linarith
  have hb := Complex.exp_bound' (x := z) (n := 6) hcond
  have hsum : (∑ m ∈ Finset.range 6, z ^ m / (m.factorial : ℂ)) = taylorExpSix z := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reduceMul, taylorExpSix]; ring
  have hfac : ((6 : ℕ).factorial : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [hsum, hfac] at hb; linarith

private theorem norm_exp_sub_one_add_le {δ : ℂ} (hδ : ‖δ‖ ≤ 1 / 2) :
    ‖Complex.exp δ - (1 + δ)‖ ≤ ‖δ‖ ^ 2 := by
  have hc : ‖δ‖ / ((2 : ℕ).succ : ℝ) ≤ 1 / 2 := by norm_num; linarith
  have hb := Complex.exp_bound' (x := δ) (n := 2) hc
  have hs : (∑ m ∈ Finset.range 2, δ ^ m / (m.factorial : ℂ)) = 1 + δ := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reduceMul]; ring
  have hfac : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [hs, hfac] at hb; linarith

private theorem norm_cosh_sub_one_le {δ : ℂ} (hδ : ‖δ‖ ≤ 1 / 2) :
    ‖Complex.cosh δ - 1‖ ≤ ‖δ‖ ^ 2 := by
  have hb1 := norm_exp_sub_one_add_le hδ
  have hb2 : ‖Complex.exp (-δ) - (1 - δ)‖ ≤ ‖δ‖ ^ 2 := by
    have h := norm_exp_sub_one_add_le (δ := -δ) (by rwa [norm_neg])
    rwa [norm_neg, ← sub_eq_add_neg] at h
  have heq : Complex.cosh δ - 1 =
      ((Complex.exp δ - (1 + δ)) + (Complex.exp (-δ) - (1 - δ))) / 2 := by
    rw [Complex.cosh]; ring
  rw [heq, norm_div, Complex.norm_ofNat]
  linarith [(norm_add_le _ _).trans (add_le_add hb1 hb2)]

private theorem norm_sinh_sub_self_le {δ : ℂ} (hδ : ‖δ‖ ≤ 1 / 2) :
    ‖Complex.sinh δ - δ‖ ≤ ‖δ‖ ^ 2 := by
  have hb1 := norm_exp_sub_one_add_le hδ
  have hb2 : ‖Complex.exp (-δ) - (1 - δ)‖ ≤ ‖δ‖ ^ 2 := by
    have h := norm_exp_sub_one_add_le (δ := -δ) (by rwa [norm_neg])
    rwa [norm_neg, ← sub_eq_add_neg] at h
  have heq : Complex.sinh δ - δ =
      ((Complex.exp δ - (1 + δ)) - (Complex.exp (-δ) - (1 - δ))) / 2 := by
    rw [Complex.sinh]; ring
  rw [heq, norm_div, Complex.norm_ofNat]
  linarith [(norm_sub_le _ _).trans (add_le_add hb1 hb2)]

/-- Algebraic right-half-plane square root of $z \in \mathbb{C} \setminus (-\infty, 0]$ via
$u = \sqrt{(\|z\| + \mathrm{Re}\,z)/2}$ and $u + i\,\mathrm{Im}\,z / (2u)$. -/
noncomputable def rhpSqrt (z : ℂ) : ℂ :=
  let u := Real.sqrt ((‖z‖ + z.re) / 2)
  (u : ℂ) + Complex.I * ((z.im / (2 * u) : ℝ) : ℂ)

theorem rhpSqrt_def (z : ℂ) :
    rhpSqrt z =
      (Real.sqrt ((‖z‖ + z.re) / 2) : ℂ) +
        Complex.I * ((z.im / (2 * Real.sqrt ((‖z‖ + z.re) / 2)) : ℝ) : ℂ) := by rfl

/-- Positive real part of `rhpSqrt z` outside the nonpositive real ray. -/
theorem rhpSqrt_re_pos {z : ℂ} (hz : 0 < ‖z‖ + z.re) : 0 < (rhpSqrt z).re := by
  have hre : (rhpSqrt z).re = Real.sqrt ((‖z‖ + z.re) / 2) := by
    rw [rhpSqrt_def, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [hre]; exact Real.sqrt_pos.mpr (by linarith)

/-- Exact squaring identity `(rhpSqrt z) ^ 2 = z` for all $z$ with $\|z\| + \mathrm{Re}\,z > 0$. -/
theorem rhpSqrt_sq {z : ℂ} (hz : 0 < ‖z‖ + z.re) : (rhpSqrt z) ^ 2 = z := by
  set u := Real.sqrt ((‖z‖ + z.re) / 2)
  have hu_ne : u ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hu_sq : u ^ 2 = (‖z‖ + z.re) / 2 := Real.sq_sqrt (by linarith)
  have hnorm_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have him_sq : z.im ^ 2 = (‖z‖ - z.re) * (‖z‖ + z.re) := by linear_combination -hnorm_sq
  have hre : u ^ 2 - (z.im / (2 * u)) ^ 2 = z.re := by
    have h4u : 4 * u ^ 2 = 2 * (‖z‖ + z.re) := by linarith
    have hne : ‖z‖ + z.re ≠ 0 := hz.ne'
    have hdiv : (z.im / (2 * u)) ^ 2 = (‖z‖ - z.re) / 2 := by
      calc (z.im / (2 * u)) ^ 2
        _ = z.im ^ 2 / (4 * u ^ 2) := by ring
        _ = (‖z‖ - z.re) * (‖z‖ + z.re) / (2 * (‖z‖ + z.re)) := by rw [him_sq, h4u]
        _ = (‖z‖ - z.re) / 2 := by field_simp [hne]
    linarith
  have him : 2 * u * (z.im / (2 * u)) = z.im := by field_simp [hu_ne]
  have hsq : (rhpSqrt z) ^ 2 =
      ((u ^ 2 - (z.im / (2 * u)) ^ 2 : ℝ) : ℂ) +
        Complex.I * ((2 * u * (z.im / (2 * u)) : ℝ) : ℂ) := by
    change ((u : ℂ) + Complex.I * ((z.im / (2 * u) : ℝ) : ℂ)) ^ 2 = _
    push_cast; linear_combination ((z.im / (2 * u) : ℂ) ^ 2) * Complex.I_sq
  rw [hsq, hre, him, mul_comm Complex.I, Complex.re_add_im]

/-- Right-half-plane square root of the benchmark quadratic discriminant
$\tilde{\mathcal{F}}_c^2 - 4 i \omega_c$ at $\kappa = 20$, $\tilde{\gamma}_3 = 1/20$. -/
noncomputable def sqrtDisc (Fc ωc : ℝ) : ℂ :=
  rhpSqrt (((Fc ^ 2 : ℝ) : ℂ) - 4 * Complex.I * (ωc : ℂ))

theorem sqrtDisc_def (Fc ωc : ℝ) :
    sqrtDisc Fc ωc = rhpSqrt (((Fc ^ 2 : ℝ) : ℂ) - 4 * Complex.I * (ωc : ℂ)) := by rfl

/-- Sum $r_1^2 + r_2^2 = -\tilde{\mathcal{F}}_c + i \omega_c / 10$ at $\kappa = 20$,
$\tilde{\gamma}_3 = 1/20$. -/
noncomputable def hopfSpectralSum (Fc ωc : ℝ) : ℂ :=
  ((-Fc : ℝ) : ℂ) + Complex.I * ((ωc / 10 : ℝ) : ℂ)

theorem hopfSpectralSum_def (Fc ωc : ℝ) :
    hopfSpectralSum Fc ωc = ((-Fc : ℝ) : ℂ) + Complex.I * ((ωc / 10 : ℝ) : ℂ) := by rfl

/-- First right-half-plane characteristic root $r_1(\tilde{\mathcal{F}}_c, \omega_c)$ at
$\kappa = 20$, $\tilde{\gamma}_3 = 1/20$. -/
noncomputable def hopfRootR1 (Fc ωc : ℝ) : ℂ :=
  rhpSqrt ((hopfSpectralSum Fc ωc + sqrtDisc Fc ωc) / 2)

theorem hopfRootR1_def (Fc ωc : ℝ) :
    hopfRootR1 Fc ωc = rhpSqrt ((hopfSpectralSum Fc ωc + sqrtDisc Fc ωc) / 2) := by rfl

/-- Second right-half-plane characteristic root $r_2(\tilde{\mathcal{F}}_c, \omega_c)$ at
$\kappa = 20$, $\tilde{\gamma}_3 = 1/20$. -/
noncomputable def hopfRootR2 (Fc ωc : ℝ) : ℂ :=
  rhpSqrt ((hopfSpectralSum Fc ωc - sqrtDisc Fc ωc) / 2)

theorem hopfRootR2_def (Fc ωc : ℝ) :
    hopfRootR2 Fc ωc = rhpSqrt ((hopfSpectralSum Fc ωc - sqrtDisc Fc ωc) / 2) := by rfl

/-! ### Section 2: Rational $\ell^1$ Norm and Affine-Enclosure Combinators -/

/-- Rational center $\tilde{\mathcal{F}}_{c,1} = 179449781 / 10^7$ for the refined Brouwer
neighborhood. -/
noncomputable def hopfFcCenter : ℝ := 179449781 / 10000000

theorem hopfFcCenter_def : hopfFcCenter = 179449781 / 10000000 := by rfl

/-- Rational center $\omega_{c,1} = 702431884 / 10^7$ for the refined Brouwer neighborhood. -/
noncomputable def hopfWcCenter : ℝ := 702431884 / 10000000

theorem hopfWcCenter_def : hopfWcCenter = 702431884 / 10000000 := by rfl

/-- Half-width $\rho = 10^{-6}$ of the refined Brouwer square around `hopfFcCenter` and
`hopfWcCenter`. -/
noncomputable def hopfBallRho : ℝ := 1 / 1000000

theorem hopfBallRho_def : hopfBallRho = 1 / 1000000 := by rfl

noncomputable section

private def cLit (a b : ℝ) : ℂ := (a : ℂ) + Complex.I * (b : ℂ)
private def l1Norm (z : ℂ) : ℝ := |z.re| + |z.im|

@[simp] private theorem cLit_re (a b : ℝ) : (cLit a b).re = a := by simp [cLit]
@[simp] private theorem cLit_im (a b : ℝ) : (cLit a b).im = b := by simp [cLit]
@[simp] private theorem l1Norm_cLit (a b : ℝ) : l1Norm (cLit a b) = |a| + |b| := by simp [l1Norm]
@[simp] private theorem l1Norm_zero : l1Norm 0 = 0 := by simp [l1Norm]
@[simp] private theorem normSq_cLit (a b : ℝ) : Complex.normSq (cLit a b) = a ^ 2 + b ^ 2 := by
  rw [Complex.normSq_apply]; simp; ring
@[simp] private theorem cLit_add (a b c d : ℝ) :
    cLit a b + cLit c d = cLit (a + c) (b + d) := by simp only [cLit]; push_cast; ring
@[simp] private theorem cLit_sub (a b c d : ℝ) :
    cLit a b - cLit c d = cLit (a - c) (b - d) := by simp only [cLit]; push_cast; ring
@[simp] private theorem cLit_neg (a b : ℝ) : -cLit a b = cLit (-a) (-b) := by
  simp only [cLit]; push_cast; ring
@[simp] private theorem cLit_star (a b : ℝ) : star (cLit a b) = cLit a (-b) := by
  simp only [cLit, Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring
@[simp] private theorem cLit_mul (a b c d : ℝ) :
    cLit a b * cLit c d = cLit (a * c - b * d) (a * d + b * c) := by
  simp only [cLit]; push_cast; linear_combination ((b : ℂ) * (d : ℂ)) * Complex.I_sq
@[simp] private theorem cLit_sq (a b : ℝ) :
    cLit a b ^ 2 = cLit (a ^ 2 - b ^ 2) (2 * a * b) := by rw [sq, cLit_mul]; congr 1 <;> ring
@[simp] private theorem cLit_inv (a b : ℝ) :
    (cLit a b)⁻¹ = cLit (a / (a ^ 2 + b ^ 2)) (-b / (a ^ 2 + b ^ 2)) := by
  rw [Complex.inv_def, normSq_cLit, ← Complex.star_def, cLit_star]
  simp only [cLit]; push_cast; ring
@[simp] private theorem cLit_div (a b c d : ℝ) :
    cLit a b / cLit c d =
      cLit ((a * c + b * d) / (c ^ 2 + d ^ 2)) ((b * c - a * d) / (c ^ 2 + d ^ 2)) := by
  rw [div_eq_mul_inv, cLit_inv, cLit_mul]; congr 1 <;> ring

private theorem two_mul_cLit (a b : ℝ) : 2 * cLit a b = cLit (2 * a) (2 * b) := by
  simp only [cLit]; push_cast; ring
private theorem cLit_div_two (a b : ℝ) : cLit a b / 2 = cLit (a / 2) (b / 2) := by
  simp only [cLit]; push_cast; ring
private theorem taylorExpSix_cLit (a b : ℝ) :
    taylorExpSix (cLit a b) =
      cLit 1 0 + cLit a b + cLit a b ^ 2 * cLit (1 / 2) 0 +
        (cLit a b ^ 2 * cLit a b) * cLit (1 / 6) 0 +
        (cLit a b ^ 2) ^ 2 * cLit (1 / 24) 0 +
        ((cLit a b ^ 2) ^ 2 * cLit a b) * cLit (1 / 120) 0 := by
  simp only [taylorExpSix, cLit]; push_cast; ring

private theorem l1Norm_nonneg (z : ℂ) : 0 ≤ l1Norm z := add_nonneg (abs_nonneg _) (abs_nonneg _)
private theorem norm_le_l1Norm (z : ℂ) : ‖z‖ ≤ l1Norm z := Complex.norm_le_abs_re_add_abs_im z
private theorem l1Norm_le_two_norm (z : ℂ) : l1Norm z ≤ 2 * ‖z‖ := by
  unfold l1Norm; linarith [Complex.abs_re_le_norm z, Complex.abs_im_le_norm z]
private theorem abs_re_le_l1Norm (z : ℂ) : |z.re| ≤ l1Norm z := by
  unfold l1Norm; linarith [abs_nonneg z.im]
private theorem abs_im_le_l1Norm (z : ℂ) : |z.im| ≤ l1Norm z := by
  unfold l1Norm; linarith [abs_nonneg z.re]
private theorem l1Norm_add (z w : ℂ) : l1Norm (z + w) ≤ l1Norm z + l1Norm w := by
  simp only [l1Norm, Complex.add_re, Complex.add_im]
  linarith [abs_add_le z.re w.re, abs_add_le z.im w.im]
private theorem l1Norm_sub (z w : ℂ) : l1Norm (z - w) ≤ l1Norm z + l1Norm w := by
  simp only [l1Norm, Complex.sub_re, Complex.sub_im]
  linarith [abs_sub z.re w.re, abs_sub z.im w.im]
private theorem l1Norm_neg (z : ℂ) : l1Norm (-z) = l1Norm z := by simp [l1Norm]
private theorem l1Norm_ofReal (r : ℝ) : l1Norm (r : ℂ) = |r| := by simp [l1Norm]

private theorem l1Norm_mul (z w : ℂ) : l1Norm (z * w) ≤ l1Norm z * l1Norm w := by
  simp only [l1Norm, Complex.mul_re, Complex.mul_im]
  have h1 : |z.re * w.re - z.im * w.im| ≤ |z.re| * |w.re| + |z.im| * |w.im| := by
    simpa [abs_mul] using abs_sub (z.re * w.re) (z.im * w.im)
  have h2 : |z.re * w.im + z.im * w.re| ≤ |z.re| * |w.im| + |z.im| * |w.re| := by
    simpa [abs_mul] using abs_add_le (z.re * w.im) (z.im * w.re)
  linarith [show |z.re| * |w.re| + |z.im| * |w.im| + (|z.re| * |w.im| + |z.im| * |w.re|) =
    (|z.re| + |z.im|) * (|w.re| + |w.im|) by ring]

private theorem norm_ge_of_sq_le_normSq {z : ℂ} {L : ℝ} (hsq : L ^ 2 ≤ Complex.normSq z) :
    L ≤ ‖z‖ := by rw [Complex.normSq_eq_norm_sq] at hsq; nlinarith [norm_nonneg z]

private theorem l1Norm_inv_sub_inv_le {y vy : ℂ} {ey L : ℝ}
    (hy : l1Norm (y - vy) ≤ ey) (hL_sq : L ^ 2 ≤ Complex.normSq vy) (hL_gt : ey < L) :
    l1Norm (y⁻¹ - vy⁻¹) ≤ 2 * ey / (L * (L - ey)) := by
  have hey0 : 0 ≤ ey := (l1Norm_nonneg _).trans hy
  have hvy_norm : L ≤ ‖vy‖ := norm_ge_of_sq_le_normSq hL_sq
  have hvy_ne : vy ≠ 0 := by intro h0; rw [h0, norm_zero] at hvy_norm; linarith
  have hy_norm : L - ey ≤ ‖y‖ := by
    have hn : ‖y - vy‖ ≤ ey := (norm_le_l1Norm _).trans hy
    have htri := norm_sub_le y (y - vy)
    rw [show y - (y - vy) = vy by ring] at htri; linarith
  have hy_ne : y ≠ 0 := by intro h0; rw [h0, norm_zero] at hy_norm; linarith
  have hdiff : y⁻¹ - vy⁻¹ = (vy - y) / (y * vy) := by field_simp [hy_ne, hvy_ne]
  have hn_div : ‖y⁻¹ - vy⁻¹‖ ≤ ey / (L * (L - ey)) := by
    rw [hdiff, norm_div, norm_mul, norm_sub_rev]
    exact div_le_div₀ hey0 ((norm_le_l1Norm _).trans hy)
      (mul_pos (by linarith) (by linarith)) (by nlinarith)
  rw [mul_div_assoc]
  exact (l1Norm_le_two_norm _).trans (mul_le_mul_of_nonneg_left hn_div zero_le_two)

private theorem exp_base_u (u c : ℂ) (B ε : ℝ)
    (h : l1Norm u ≤ B ∧ B ≤ 7 / 2 ∧ 2 * B ^ 6 * (1 / 360) + l1Norm (taylorExpSix u - c) ≤ ε) :
    l1Norm (Complex.exp u - c) ≤ ε := by
  rcases h with ⟨hB, hB_half, herr⟩
  have hnorm : ‖u‖ ≤ B := (norm_le_l1Norm _).trans hB
  have hpow : ‖u‖ ^ 6 ≤ B ^ 6 := pow_le_pow_left₀ (norm_nonneg _) hnorm 6
  have ht := norm_exp_sub_taylorExpSix (hnorm.trans hB_half)
  have h2 := l1Norm_le_two_norm (Complex.exp u - taylorExpSix u)
  have htri : l1Norm (Complex.exp u - c) ≤
      l1Norm (Complex.exp u - taylorExpSix u) + l1Norm (taylorExpSix u - c) := by
    simpa [sub_add_sub_cancel] using
      l1Norm_add (Complex.exp u - taylorExpSix u) (taylorExpSix u - c)
  linarith

private theorem exp_sq_step_l1 {z c : ℂ} {ε : ℝ} (h : l1Norm (Complex.exp z - c) ≤ ε)
    (nxt : ℂ) (ε' : ℝ) (herr : ε * (2 * l1Norm c + ε) + l1Norm (c ^ 2 - nxt) ≤ ε') :
    l1Norm (Complex.exp (2 * z) - nxt) ≤ ε' := by
  have he : Complex.exp (2 * z) = Complex.exp z ^ 2 := by rw [two_mul, Complex.exp_add, sq]
  rw [he]
  set d := Complex.exp z - c
  rw [show Complex.exp z ^ 2 - nxt = d * (2 * c + d) + (c ^ 2 - nxt) by simp only [d]; ring]
  have h2c : l1Norm (2 * c + d) ≤ 2 * l1Norm c + ε := by
    have h2 : l1Norm (2 * c) ≤ 2 * l1Norm c := by rw [two_mul]; linarith [l1Norm_add c c]
    exact (l1Norm_add _ _).trans (by linarith)
  have hmul : l1Norm (d * (2 * c + d)) ≤ ε * (2 * l1Norm c + ε) :=
    (l1Norm_mul _ _).trans (mul_le_mul h h2c (l1Norm_nonneg _) ((l1Norm_nonneg d).trans h))
  exact (l1Norm_add _ _).trans (by linarith)

private theorem exp_cosh_sinh_from_exp {w cur : ℂ} {ε : ℝ}
    (hexp : l1Norm (Complex.exp w - cur) ≤ ε)
    (L : ℝ) (invc ch sh : ℂ) (εinv εch εsh : ℝ)
    (h : L ^ 2 ≤ Complex.normSq cur ∧ ε < L ∧
      2 * ε / (L * (L - ε)) + l1Norm (cur⁻¹ - invc) ≤ εinv ∧
      (ε + εinv) / 2 + l1Norm ((cur + invc) / 2 - ch) ≤ εch ∧
      (ε + εinv) / 2 + l1Norm ((cur - invc) / 2 - sh) ≤ εsh) :
    l1Norm (Complex.cosh w - ch) ≤ εch ∧ l1Norm (Complex.sinh w - sh) ≤ εsh := by
  rcases h with ⟨hL_sq, hL_gt, hinv, hch, hsh⟩
  have hexp_neg : l1Norm (Complex.exp (-w) - invc) ≤ εinv := by
    rw [Complex.exp_neg]
    have hl1_div := l1Norm_inv_sub_inv_le hexp hL_sq hL_gt
    have htri : l1Norm ((Complex.exp w)⁻¹ - invc) ≤
        l1Norm ((Complex.exp w)⁻¹ - cur⁻¹) + l1Norm (cur⁻¹ - invc) := by
      simpa [sub_add_sub_cancel] using l1Norm_add ((Complex.exp w)⁻¹ - cur⁻¹) (cur⁻¹ - invc)
    linarith
  have hhalf_l1 : ∀ z : ℂ, l1Norm (z / 2) = l1Norm z / 2 := fun z ↦ by
    have hre : (z / 2).re = z.re * (1 / 2) := by simp [div_eq_mul_inv]
    have him : (z / 2).im = z.im * (1 / 2) := by simp [div_eq_mul_inv]
    simp only [l1Norm, hre, him, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
  constructor
  · rw [show Complex.cosh w - ch =
        ((Complex.exp w - cur) + (Complex.exp (-w) - invc)) / 2 + ((cur + invc) / 2 - ch) by
      rw [Complex.cosh]; ring]
    have h1 := l1Norm_add (((Complex.exp w - cur) + (Complex.exp (-w) - invc)) / 2)
      ((cur + invc) / 2 - ch)
    rw [hhalf_l1] at h1
    linarith [l1Norm_add (Complex.exp w - cur) (Complex.exp (-w) - invc)]
  · rw [show Complex.sinh w - sh =
        ((Complex.exp w - cur) - (Complex.exp (-w) - invc)) / 2 + ((cur - invc) / 2 - sh) by
      rw [Complex.sinh]; ring]
    have h1 := l1Norm_add (((Complex.exp w - cur) - (Complex.exp (-w) - invc)) / 2)
      ((cur - invc) / 2 - sh)
    rw [hhalf_l1] at h1
    linarith [l1Norm_sub (Complex.exp w - cur) (Complex.exp (-w) - invc)]

private theorem l1Norm_lin_le (cF cW : ℂ) {dF dW : ℝ}
    (hdF : |dF| ≤ hopfBallRho) (hdW : |dW| ≤ hopfBallRho) :
    l1Norm (cF * (dF : ℂ) + cW * (dW : ℂ)) ≤ (l1Norm cF + l1Norm cW) * hopfBallRho := by
  have h1 : l1Norm (cF * (dF : ℂ)) ≤ l1Norm cF * hopfBallRho := by
    have hm := l1Norm_mul cF (dF : ℂ); rw [l1Norm_ofReal] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left hdF (l1Norm_nonneg _))
  have h2 : l1Norm (cW * (dW : ℂ)) ≤ l1Norm cW * hopfBallRho := by
    have hm := l1Norm_mul cW (dW : ℂ); rw [l1Norm_ofReal] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left hdW (l1Norm_nonneg _))
  linarith [l1Norm_add (cF * (dF : ℂ)) (cW * (dW : ℂ))]

private def AffApprox (f : ℝ → ℝ → ℂ) (c0 cF cW : ℂ) (ε : ℝ) : Prop :=
  ∀ dF dW : ℝ, |dF| ≤ hopfBallRho → |dW| ≤ hopfBallRho →
    l1Norm (f dF dW - (c0 + cF * (dF : ℂ) + cW * (dW : ℂ))) ≤ ε

private theorem AffApprox.of_eq {f : ℝ → ℝ → ℂ} {c0 cF cW : ℂ}
    (h : ∀ dF dW : ℝ, f dF dW = c0 + cF * (dF : ℂ) + cW * (dW : ℂ)) :
    AffApprox f c0 cF cW 0 := fun dF dW _ _ ↦ by rw [h dF dW, sub_self, l1Norm_zero]

private theorem AffApprox.add {f g : ℝ → ℝ → ℂ} {a0 aF aW b0 bF bW : ℂ} {εa εb : ℝ}
    (hf : AffApprox f a0 aF aW εa) (hg : AffApprox g b0 bF bW εb) :
    AffApprox (fun dF dW ↦ f dF dW + g dF dW) (a0 + b0) (aF + bF) (aW + bW) (εa + εb) := by
  intro dF dW hdF hdW
  rw [show f dF dW + g dF dW - ((a0 + b0) + (aF + bF) * (dF : ℂ) + (aW + bW) * (dW : ℂ)) =
      (f dF dW - (a0 + aF * (dF : ℂ) + aW * (dW : ℂ))) +
        (g dF dW - (b0 + bF * (dF : ℂ) + bW * (dW : ℂ))) by ring]
  exact (l1Norm_add _ _).trans (add_le_add (hf dF dW hdF hdW) (hg dF dW hdF hdW))

private theorem AffApprox.sub {f g : ℝ → ℝ → ℂ} {a0 aF aW b0 bF bW : ℂ} {εa εb : ℝ}
    (hf : AffApprox f a0 aF aW εa) (hg : AffApprox g b0 bF bW εb) :
    AffApprox (fun dF dW ↦ f dF dW - g dF dW) (a0 - b0) (aF - bF) (aW - bW) (εa + εb) := by
  intro dF dW hdF hdW
  rw [show f dF dW - g dF dW - ((a0 - b0) + (aF - bF) * (dF : ℂ) + (aW - bW) * (dW : ℂ)) =
      (f dF dW - (a0 + aF * (dF : ℂ) + aW * (dW : ℂ))) -
        (g dF dW - (b0 + bF * (dF : ℂ) + bW * (dW : ℂ))) by ring]
  exact (l1Norm_sub _ _).trans (add_le_add (hf dF dW hdF hdW) (hg dF dW hdF hdW))

private theorem AffApprox.const_mul (k : ℂ) {f : ℝ → ℝ → ℂ} {a0 aF aW : ℂ} {εa : ℝ}
    (hf : AffApprox f a0 aF aW εa) :
    AffApprox (fun dF dW ↦ k * f dF dW) (k * a0) (k * aF) (k * aW) (l1Norm k * εa) := by
  intro dF dW hdF hdW
  rw [show k * f dF dW - (k * a0 + k * aF * (dF : ℂ) + k * aW * (dW : ℂ)) =
      k * (f dF dW - (a0 + aF * (dF : ℂ) + aW * (dW : ℂ))) by ring]
  exact (l1Norm_mul _ _).trans (mul_le_mul_of_nonneg_left (hf dF dW hdF hdW) (l1Norm_nonneg k))

private theorem AffApprox.round {f : ℝ → ℝ → ℂ} {a0 aF aW n0 nF nW : ℂ} {ε ε' : ℝ}
    (hf : AffApprox f a0 aF aW ε)
    (hb : ε + l1Norm (a0 - n0) + (l1Norm (aF - nF) + l1Norm (aW - nW)) * hopfBallRho ≤ ε') :
    AffApprox f n0 nF nW ε' := by
  intro dF dW hdF hdW
  rw [show f dF dW - (n0 + nF * (dF : ℂ) + nW * (dW : ℂ)) =
      (f dF dW - (a0 + aF * (dF : ℂ) + aW * (dW : ℂ))) +
        ((a0 - n0) + ((aF - nF) * (dF : ℂ) + (aW - nW) * (dW : ℂ))) by ring]
  linarith [hf dF dW hdF hdW, l1Norm_lin_le (aF - nF) (aW - nW) hdF hdW,
    l1Norm_add (f dF dW - (a0 + aF * (dF : ℂ) + aW * (dW : ℂ)))
      ((a0 - n0) + ((aF - nF) * (dF : ℂ) + (aW - nW) * (dW : ℂ))),
    l1Norm_add (a0 - n0) ((aF - nF) * (dF : ℂ) + (aW - nW) * (dW : ℂ))]

private theorem AffApprox.congr_round {f : ℝ → ℝ → ℂ} {a0 aF aW : ℂ} {ε : ℝ}
    (hf : AffApprox f a0 aF aW ε) (g : ℝ → ℝ → ℂ) (n0 nF nW : ℂ) (ε' : ℝ)
    (heq : ∀ dF dW, |dF| ≤ hopfBallRho → |dW| ≤ hopfBallRho → g dF dW = f dF dW)
    (hb : ε + l1Norm (a0 - n0) + (l1Norm (aF - nF) + l1Norm (aW - nW)) * hopfBallRho ≤ ε') :
    AffApprox g n0 nF nW ε' :=
  AffApprox.round (fun dF dW hdF hdW ↦ by rw [heq dF dW hdF hdW]; exact hf dF dW hdF hdW) hb

private theorem AffApprox.shift_sub {f : ℝ → ℝ → ℂ} {a0 aF aW : ℂ} {ε : ℝ}
    (hf : AffApprox f a0 aF aW ε) (w : ℂ) (dmax : ℝ)
    (hd : l1Norm (a0 - w) + (l1Norm aF + l1Norm aW) * hopfBallRho + ε ≤ dmax)
    {dF dW : ℝ} (hdF : |dF| ≤ hopfBallRho) (hdW : |dW| ≤ hopfBallRho) :
    l1Norm (f dF dW - w) ≤ dmax := by
  rw [show f dF dW - w = (a0 - w) + (aF * (dF : ℂ) + aW * (dW : ℂ)) +
      (f dF dW - (a0 + aF * (dF : ℂ) + aW * (dW : ℂ))) by ring]
  linarith [hf dF dW hdF hdW, l1Norm_lin_le aF aW hdF hdW,
    l1Norm_add ((a0 - w) + (aF * (dF : ℂ) + aW * (dW : ℂ)))
      (f dF dW - (a0 + aF * (dF : ℂ) + aW * (dW : ℂ))),
    l1Norm_add (a0 - w) (aF * (dF : ℂ) + aW * (dW : ℂ))]

private theorem AffApprox.re_im_sub {f : ℝ → ℝ → ℂ} {a0 aF aW : ℂ} {ε : ℝ}
    (hf : AffApprox f a0 aF aW ε) (a b dmax : ℝ)
    (hd : l1Norm (a0 - cLit a b) + (l1Norm aF + l1Norm aW) * hopfBallRho + ε ≤ dmax)
    {dF dW : ℝ} (hdF : |dF| ≤ hopfBallRho) (hdW : |dW| ≤ hopfBallRho) :
    |(f dF dW).re - a| + |(f dF dW).im - b| ≤ dmax := by
  simpa [l1Norm, cLit] using hf.shift_sub (cLit a b) dmax hd hdF hdW

private theorem AffApprox.mul_round {f g : ℝ → ℝ → ℂ} {a0 aF aW b0 bF bW : ℂ} {εa εb : ℝ}
    (hf : AffApprox f a0 aF aW εa) (hg : AffApprox g b0 bF bW εb)
    (n0 nF nW : ℂ) (ε' : ℝ)
    (hb : (l1Norm aF + l1Norm aW) * (l1Norm bF + l1Norm bW) * hopfBallRho ^ 2 +
        (l1Norm a0 + (l1Norm aF + l1Norm aW) * hopfBallRho) * εb +
        εa * (l1Norm b0 + (l1Norm bF + l1Norm bW) * hopfBallRho + εb) +
        l1Norm (a0 * b0 - n0) +
        (l1Norm (a0 * bF + aF * b0 - nF) + l1Norm (a0 * bW + aW * b0 - nW)) * hopfBallRho ≤ ε') :
    AffApprox (fun dF dW ↦ f dF dW * g dF dW) n0 nF nW ε' := by
  refine AffApprox.round ?_ hb
  intro dF dW hdF hdW
  have hρ0 : 0 ≤ hopfBallRho := by rw [hopfBallRho_def]; norm_num
  set la := aF * (dF : ℂ) + aW * (dW : ℂ)
  set lb := bF * (dF : ℂ) + bW * (dW : ℂ)
  set ra := f dF dW - (a0 + la)
  set rb := g dF dW - (b0 + lb)
  have hra : l1Norm ra ≤ εa := by simpa [ra, la, add_assoc] using hf dF dW hdF hdW
  have hrb : l1Norm rb ≤ εb := by simpa [rb, lb, add_assoc] using hg dF dW hdF hdW
  have hεa0 : 0 ≤ εa := (l1Norm_nonneg _).trans hra
  have hla := l1Norm_lin_le aF aW hdF hdW
  have hlb := l1Norm_lin_le bF bW hdF hdW
  have heq : f dF dW * g dF dW -
      (a0 * b0 + (a0 * bF + aF * b0) * (dF : ℂ) + (a0 * bW + aW * b0) * (dW : ℂ)) =
      la * lb + (a0 + la) * rb + ra * (b0 + lb + rb) := by
    rw [show f dF dW = a0 + la + ra by simp [ra], show g dF dW = b0 + lb + rb by simp [rb]]
    simp only [la, lb]; ring
  rw [heq]
  have ht1 : l1Norm (la * lb) ≤
      (l1Norm aF + l1Norm aW) * (l1Norm bF + l1Norm bW) * hopfBallRho ^ 2 := by
    have hm := (l1Norm_mul la lb).trans (mul_le_mul hla hlb (l1Norm_nonneg _)
      (mul_nonneg (add_nonneg (l1Norm_nonneg _) (l1Norm_nonneg _)) hρ0))
    linarith [show ((l1Norm aF + l1Norm aW) * hopfBallRho) *
      ((l1Norm bF + l1Norm bW) * hopfBallRho) =
      (l1Norm aF + l1Norm aW) * (l1Norm bF + l1Norm bW) * hopfBallRho ^ 2 by ring]
  have ht2 : l1Norm ((a0 + la) * rb) ≤ (l1Norm a0 + (l1Norm aF + l1Norm aW) * hopfBallRho) * εb :=
    (l1Norm_mul _ _).trans (mul_le_mul ((l1Norm_add _ _).trans (by linarith)) hrb
      (l1Norm_nonneg _) (add_nonneg (l1Norm_nonneg a0) ((l1Norm_nonneg la).trans hla)))
  have ht3 : l1Norm (ra * (b0 + lb + rb)) ≤
      εa * (l1Norm b0 + (l1Norm bF + l1Norm bW) * hopfBallRho + εb) := by
    have hb_sum : l1Norm (b0 + lb + rb) ≤
        l1Norm b0 + (l1Norm bF + l1Norm bW) * hopfBallRho + εb := by
      linarith [l1Norm_add (b0 + lb) rb, l1Norm_add b0 lb]
    exact (l1Norm_mul _ _).trans (mul_le_mul hra hb_sum (l1Norm_nonneg _) hεa0)
  linarith [l1Norm_add (la * lb + (a0 + la) * rb) (ra * (b0 + lb + rb)),
    l1Norm_add (la * lb) ((a0 + la) * rb)]

private theorem AffApprox.inv_round {f : ℝ → ℝ → ℂ} {a0 aF aW : ℂ} {εa : ℝ}
    (hf : AffApprox f a0 aF aW εa) (n0 nF nW : ℂ) (dmax L ε' : ℝ)
    (h : (l1Norm aF + l1Norm aW) * hopfBallRho + εa ≤ dmax ∧
      L ^ 2 ≤ Complex.normSq a0 ∧ dmax < L ∧
      2 * εa / Complex.normSq a0 +
        2 * dmax ^ 2 / (Complex.normSq a0 * (L - dmax)) +
        l1Norm (a0⁻¹ - n0) +
        (l1Norm (-(aF / a0 ^ 2) - nF) + l1Norm (-(aW / a0 ^ 2) - nW)) * hopfBallRho ≤ ε') :
    AffApprox (fun dF dW ↦ (f dF dW)⁻¹) n0 nF nW ε' := by
  rcases h with ⟨hdmax, hL_sq, hL_gt, hb⟩
  refine AffApprox.round ?_ hb
  intro dF dW hdF hdW
  have hra := hf dF dW hdF hdW
  set la := aF * (dF : ℂ) + aW * (dW : ℂ)
  set ra := f dF dW - (a0 + la)
  have hdf : l1Norm (f dF dW - a0) ≤ dmax := hf.shift_sub a0 dmax (by simpa using hdmax) hdF hdW
  have ha0_norm : L ≤ ‖a0‖ := norm_ge_of_sq_le_normSq hL_sq
  have ha0_ne : a0 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at ha0_norm; linarith [(l1Norm_nonneg _).trans hdf]
  have hnsq_pos : 0 < Complex.normSq a0 := by nlinarith [(l1Norm_nonneg _).trans hdf]
  have hf_norm : L - dmax ≤ ‖f dF dW‖ := by
    have hn : ‖f dF dW - a0‖ ≤ dmax := (norm_le_l1Norm _).trans hdf
    have htri := norm_sub_le (f dF dW) (f dF dW - a0)
    rw [show f dF dW - (f dF dW - a0) = a0 by ring] at htri; linarith
  have hf_ne : f dF dW ≠ 0 := by intro h0; rw [h0, norm_zero] at hf_norm; linarith
  have heq : (f dF dW)⁻¹ - (a0⁻¹ + -(aF / a0 ^ 2) * (dF : ℂ) + -(aW / a0 ^ 2) * (dW : ℂ)) =
      -(ra / a0 ^ 2) + (f dF dW - a0) ^ 2 / (a0 ^ 2 * f dF dW) := by
    rw [show ra = f dF dW - a0 - la by simp [ra]; ring]; simp only [la]
    field_simp [ha0_ne, hf_ne]; ring
  rw [heq]
  have hnsq_eq : ‖a0 ^ 2‖ = Complex.normSq a0 := by rw [norm_pow, Complex.normSq_eq_norm_sq]
  have ht1 : l1Norm (-(ra / a0 ^ 2)) ≤ 2 * εa / Complex.normSq a0 := by
    rw [l1Norm_neg, mul_div_assoc]
    have h2 := l1Norm_le_two_norm (ra / a0 ^ 2); rw [norm_div, hnsq_eq] at h2
    have hn : ‖ra‖ ≤ εa := (norm_le_l1Norm _).trans (by simpa [ra, la, add_assoc] using hra)
    exact h2.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hn hnsq_pos.le)
      zero_le_two)
  have ht2 : l1Norm ((f dF dW - a0) ^ 2 / (a0 ^ 2 * f dF dW)) ≤
      2 * dmax ^ 2 / (Complex.normSq a0 * (L - dmax)) := by
    rw [mul_div_assoc]
    have h2 := l1Norm_le_two_norm ((f dF dW - a0) ^ 2 / (a0 ^ 2 * f dF dW))
    rw [norm_div, norm_pow, norm_mul, hnsq_eq] at h2
    have hnum : ‖f dF dW - a0‖ ^ 2 ≤ dmax ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((norm_le_l1Norm _).trans hdf) 2
    have hdiv := div_le_div₀ (sq_nonneg dmax) hnum
      (mul_pos hnsq_pos (by linarith)) (mul_le_mul_of_nonneg_left hf_norm hnsq_pos.le)
    exact h2.trans (mul_le_mul_of_nonneg_left hdiv zero_le_two)
  exact (l1Norm_add _ _).trans (add_le_add ht1 ht2)

private theorem AffApprox.sqrt_round {z : ℝ → ℝ → ℂ} {z0 zF zW : ℂ} {εz : ℝ}
    (hz : AffApprox z z0 zF zW εz) (w n0 nF nW : ℂ) (dz dr L ε' : ℝ)
    (h : 0 < w.re ∧
      l1Norm (z0 - w ^ 2) + (l1Norm zF + l1Norm zW) * hopfBallRho + εz ≤ dz ∧
      dz / w.re ≤ dr ∧ dz < w.re ^ 2 ∧ L ^ 2 ≤ Complex.normSq w ∧ 0 < L ∧
      (εz + dr ^ 2) / L +
        l1Norm ((w + (z0 - w ^ 2) / (2 * w)) - n0) +
        (l1Norm (zF / (2 * w) - nF) + l1Norm (zW / (2 * w) - nW)) * hopfBallRho ≤ ε') :
    (∀ dF dW : ℝ, |dF| ≤ hopfBallRho → |dW| ≤ hopfBallRho →
      0 < ‖z dF dW‖ + (z dF dW).re) ∧
    AffApprox (fun dF dW ↦ rhpSqrt (z dF dW)) n0 nF nW ε' := by
  rcases h with ⟨hw_re, hdz, hdr, hd_lt, hL_sq, hL_pos, hb⟩
  have hslit : ∀ dF dW : ℝ, |dF| ≤ hopfBallRho → |dW| ≤ hopfBallRho →
      0 < ‖z dF dW‖ + (z dF dW).re := by
    intro dF dW hdF hdW
    have hbz := hz.shift_sub (w ^ 2) dz hdz hdF hdW
    have hzw : ‖z dF dW - w ^ 2‖ ≤ dz := (norm_le_l1Norm _).trans hbz
    have hw2_slit : ‖w ^ 2‖ + (w ^ 2).re = 2 * w.re ^ 2 := by
      have hn : ‖w ^ 2‖ = w.re ^ 2 + w.im ^ 2 := by
        rw [norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hr : (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by rw [sq, Complex.mul_re]; ring
      linarith
    have hnorm_ge : ‖w ^ 2‖ - dz ≤ ‖z dF dW‖ := by
      have htri := norm_sub_le (z dF dW) (z dF dW - w ^ 2)
      rw [show z dF dW - (z dF dW - w ^ 2) = w ^ 2 by ring] at htri; linarith
    have hre_ge : (w ^ 2).re - dz ≤ (z dF dW).re := by
      have hre_diff : |(z dF dW - w ^ 2).re| ≤ dz := (abs_re_le_l1Norm _).trans hbz
      rw [Complex.sub_re] at hre_diff
      linarith [abs_sub_comm (z dF dW).re (w ^ 2).re, le_abs_self ((w ^ 2).re - (z dF dW).re)]
    linarith
  refine ⟨hslit, AffApprox.round ?_ hb⟩
  intro dF dW hdF hdW
  set r := rhpSqrt (z dF dW)
  have hr_sq : r ^ 2 = z dF dW := rhpSqrt_sq (hslit dF dW hdF hdW)
  have hr_re : 0 < r.re := rhpSqrt_re_pos (hslit dF dW hdF hdW)
  have hw_norm : L ≤ ‖w‖ := norm_ge_of_sq_le_normSq hL_sq
  have hw_ne : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hw_norm; linarith
  have h2w_ne : 2 * w ≠ 0 := mul_ne_zero two_ne_zero hw_ne
  have hrw_re : w.re ≤ ‖r + w‖ := by
    have hre : w.re ≤ (r + w).re := by rw [Complex.add_re]; linarith
    exact hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm (r + w)))
  have hrw_ne : r + w ≠ 0 := by intro h0; rw [h0, norm_zero] at hrw_re; linarith
  have hdr_norm : ‖r - w‖ ≤ dr := by
    rw [show r - w = (z dF dW - w ^ 2) / (r + w) by field_simp [hrw_ne]; linear_combination hr_sq,
      norm_div]
    have hnum : ‖z dF dW - w ^ 2‖ ≤ dz :=
      (norm_le_l1Norm _).trans (hz.shift_sub (w ^ 2) dz hdz hdF hdW)
    exact (div_le_div₀ ((norm_nonneg _).trans hnum) hnum hw_re hrw_re).trans hdr
  set rz := z dF dW - (z0 + zF * (dF : ℂ) + zW * (dW : ℂ))
  have hrz : ‖rz‖ ≤ εz := (norm_le_l1Norm _).trans (hz dF dW hdF hdW)
  rw [show r - ((w + (z0 - w ^ 2) / (2 * w)) + zF / (2 * w) * (dF : ℂ) +
      zW / (2 * w) * (dW : ℂ)) = (rz - (r - w) ^ 2) / (2 * w) by
    simp only [rz]; field_simp [h2w_ne]; linear_combination hr_sq]
  have h2 := l1Norm_le_two_norm ((rz - (r - w) ^ 2) / (2 * w))
  rw [norm_div, norm_mul, Complex.norm_ofNat] at h2
  have hnum : ‖rz - (r - w) ^ 2‖ ≤ εz + dr ^ 2 :=
    (norm_sub_le _ _).trans (add_le_add hrz
      (by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hdr_norm 2))
  rw [show 2 * (‖rz - (r - w) ^ 2‖ / (2 * ‖w‖)) = ‖rz - (r - w) ^ 2‖ / ‖w‖ by ring] at h2
  exact h2.trans (div_le_div₀ ((norm_nonneg _).trans hnum) hnum hL_pos hw_norm)

private theorem l1Norm_trig_step {f0 f1 g0 g1 δ rr : ℂ} {ε0 ε1 dmax εr : ℝ}
    (hf : l1Norm (f0 - f1) ≤ ε0) (hg : l1Norm (g0 - g1) ≤ ε1)
    (hδ : l1Norm δ ≤ dmax) (hd_half : dmax ≤ 1 / 2) (hrr : l1Norm rr ≤ εr) :
    l1Norm ((f0 - f1) + (g0 - g1) * δ + g1 * rr +
      (f0 * (Complex.cosh δ - 1) + g0 * (Complex.sinh δ - δ))) ≤
      ε0 + ε1 * dmax + l1Norm g1 * εr + 2 * (l1Norm f1 + ε0 + (l1Norm g1 + ε1)) * dmax ^ 2 := by
  have hf_l1 : l1Norm f0 ≤ l1Norm f1 + ε0 := by
    simpa [add_sub_cancel] using (l1Norm_add f1 (f0 - f1)).trans (by linarith)
  have hg_l1 : l1Norm g0 ≤ l1Norm g1 + ε1 := by
    simpa [add_sub_cancel] using (l1Norm_add g1 (g0 - g1)).trans (by linarith)
  have hδn : ‖δ‖ ≤ dmax := (norm_le_l1Norm _).trans hδ
  have hδ2 : ‖δ‖ ^ 2 ≤ dmax ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hδn 2
  have hc : l1Norm (Complex.cosh δ - 1) ≤ 2 * dmax ^ 2 := by
    linarith [norm_cosh_sub_one_le (hδn.trans hd_half), l1Norm_le_two_norm (Complex.cosh δ - 1)]
  have hs : l1Norm (Complex.sinh δ - δ) ≤ 2 * dmax ^ 2 := by
    linarith [norm_sinh_sub_self_le (hδn.trans hd_half), l1Norm_le_two_norm (Complex.sinh δ - δ)]
  have t2 := (l1Norm_mul (g0 - g1) δ).trans
    (mul_le_mul hg hδ (l1Norm_nonneg _) ((l1Norm_nonneg _).trans hg))
  have t3 := (l1Norm_mul g1 rr).trans (mul_le_mul_of_nonneg_left hrr (l1Norm_nonneg g1))
  have t4 := (l1Norm_mul f0 (Complex.cosh δ - 1)).trans
    (mul_le_mul hf_l1 hc (l1Norm_nonneg _) ((l1Norm_nonneg _).trans hf_l1))
  have t5 := (l1Norm_mul g0 (Complex.sinh δ - δ)).trans
    (mul_le_mul hg_l1 hs (l1Norm_nonneg _) ((l1Norm_nonneg _).trans hg_l1))
  linarith [l1Norm_add ((f0 - f1) + (g0 - g1) * δ + g1 * rr)
      (f0 * (Complex.cosh δ - 1) + g0 * (Complex.sinh δ - δ)),
    l1Norm_add ((f0 - f1) + (g0 - g1) * δ) (g1 * rr),
    l1Norm_add (f0 - f1) ((g0 - g1) * δ),
    l1Norm_add (f0 * (Complex.cosh δ - 1)) (g0 * (Complex.sinh δ - δ))]

private theorem AffApprox.cosh_sinh_round {r : ℝ → ℝ → ℂ} {r0 rF rW w ch sh : ℂ}
    {εr εch εsh : ℝ} (hr : AffApprox r r0 rF rW εr)
    (hch_w : l1Norm (Complex.cosh w - ch) ≤ εch) (hsh_w : l1Norm (Complex.sinh w - sh) ≤ εsh)
    (c0 cF cW s0 sF sW : ℂ) (dmax εc' εs' : ℝ)
    (h : l1Norm (r0 - w) + (l1Norm rF + l1Norm rW) * hopfBallRho + εr ≤ dmax ∧
      dmax ≤ 1 / 2 ∧
      εch + εsh * dmax + l1Norm sh * εr +
        2 * (l1Norm ch + εch + (l1Norm sh + εsh)) * dmax ^ 2 +
        l1Norm ((ch + sh * (r0 - w)) - c0) +
        (l1Norm (sh * rF - cF) + l1Norm (sh * rW - cW)) * hopfBallRho ≤ εc' ∧
      εsh + εch * dmax + l1Norm ch * εr +
        2 * (l1Norm ch + εch + (l1Norm sh + εsh)) * dmax ^ 2 +
        l1Norm ((sh + ch * (r0 - w)) - s0) +
        (l1Norm (ch * rF - sF) + l1Norm (ch * rW - sW)) * hopfBallRho ≤ εs') :
    AffApprox (fun dF dW ↦ Complex.cosh (r dF dW)) c0 cF cW εc' ∧
    AffApprox (fun dF dW ↦ Complex.sinh (r dF dW)) s0 sF sW εs' := by
  rcases h with ⟨hdmax, hd_half, hbc, hbs⟩
  refine ⟨AffApprox.round ?_ hbc, AffApprox.round ?_ hbs⟩
  · intro dF dW hdF hdW
    set δ := r dF dW - w
    set rr := r dF dW - (r0 + rF * (dF : ℂ) + rW * (dW : ℂ))
    rw [show Complex.cosh (r dF dW) -
        ((ch + sh * (r0 - w)) + (sh * rF) * (dF : ℂ) + (sh * rW) * (dW : ℂ)) =
        (Complex.cosh w - ch) + (Complex.sinh w - sh) * δ + sh * rr +
          (Complex.cosh w * (Complex.cosh δ - 1) + Complex.sinh w * (Complex.sinh δ - δ)) by
      rw [show r dF dW = w + δ by simp [δ], Complex.cosh_add]; simp only [δ, rr]; ring]
    exact l1Norm_trig_step hch_w hsh_w (hr.shift_sub w dmax hdmax hdF hdW) hd_half
      (hr dF dW hdF hdW)
  · intro dF dW hdF hdW
    set δ := r dF dW - w
    set rr := r dF dW - (r0 + rF * (dF : ℂ) + rW * (dW : ℂ))
    rw [show Complex.sinh (r dF dW) -
        ((sh + ch * (r0 - w)) + (ch * rF) * (dF : ℂ) + (ch * rW) * (dW : ℂ)) =
        (Complex.sinh w - sh) + (Complex.cosh w - ch) * δ + ch * rr +
          (Complex.sinh w * (Complex.cosh δ - 1) + Complex.cosh w * (Complex.sinh δ - δ)) by
      rw [show r dF dW = w + δ by simp [δ], Complex.sinh_add]; simp only [δ, rr]; ring]
    exact (l1Norm_trig_step hsh_w hch_w (hr.shift_sub w dmax hdmax hdF hdW)
      hd_half (hr dF dW hdF hdW)).trans (by linarith)

/-! ### Section 3: Benchmark Hyperbolic and Characteristic-Determinant Enclosures -/

private theorem exp_r1_enclosure :
    l1Norm (Complex.cosh (cLit (32933727 / 39062500) (-675616 / 9765625)) -
        cLit (27473516471 / 20000000000) (-32718132077 / 500000000000)) ≤
      (16323 / 50000000000000) ∧
    l1Norm (Complex.sinh (cLit (32933727 / 39062500) (-675616 / 9765625)) -
        cLit (47216626711 / 50000000000) (-95187035069 / 1000000000000)) ≤
      (16323 / 50000000000000) := by
  have hs0 := exp_base_u (cLit (32933727 / 10000000000) (-21113 / 78125000))
    (cLit (1003298765173 / 1000000000000) (-135568943 / 500000000000)) (35636191 / 10000000000)
    (13 / 50000000000000) (by simp [taylorExpSix_cLit]; norm_num)
  have hs1 := exp_sq_step_l1 hs0
    (cLit (503304169341 / 500000000000) (-136016153 / 250000000000)) (13 / 12500000000000)
    (by simp; norm_num)
  have hs2 := exp_sq_step_l1 hs1 (cLit (506630025749 / 500000000000) (-21906399 / 20000000000))
    (271 / 100000000000000) (by simp; norm_num)
  have hs3 := exp_sq_step_l1 hs2
    (cLit (256673683059 / 250000000000) (-1109843949 / 500000000000)) (71 / 12500000000000)
    (by simp; norm_num)
  have hs4 := exp_sq_step_l1 hs3
    (cLit (1054097146187 / 1000000000000) (-142433867 / 31250000000)) (151 / 12500000000000)
    (by simp; norm_num)
  have hs5 := exp_sq_step_l1 hs4
    (cLit (222220003859 / 200000000000) (-4804452247 / 500000000000)) (1317 / 50000000000000)
    (by simp; norm_num)
  have hs6 := exp_sq_step_l1 hs5
    (cLit (154306365229 / 125000000000) (-21352907937 / 1000000000000)) (1491 / 25000000000000)
    (by simp; norm_num)
  have hs7 := exp_sq_step_l1 hs6
    (cLit (304682626347 / 200000000000) (-52718233773 / 1000000000000)) (7527 / 50000000000000)
    (by simp; norm_num)
  have hs8 := exp_sq_step_l1 hs7
    (cLit (231800835777 / 100000000000) (-160623299223 / 1000000000000))
    (47537 / 100000000000000) (by simp; norm_num)
  have hw : (2 : ℂ) * (2 * (2 * (2 * (2 * (2 * (2 * (2 *
      (cLit (32933727 / 10000000000) (-21113 / 78125000))))))))) =
      cLit (32933727 / 39062500) (-675616 / 9765625) := by simp only [cLit]; push_cast; ring
  rw [hw] at hs8
  exact exp_cosh_sinh_from_exp hs8 (58089 / 25000)
    (cLit (429343289331 / 1000000000000) (5950154183 / 200000000000))
    (cLit (27473516471 / 20000000000) (-32718132077 / 500000000000))
    (cLit (47216626711 / 50000000000) (-95187035069 / 1000000000000)) (3531 / 20000000000000)
    (16323 / 50000000000000) (16323 / 50000000000000) (by simp [cLit_div_two]; norm_num)

private theorem exp_r2_enclosure :
    l1Norm (Complex.cosh (cLit (31738273 / 39062500) (42914529 / 9765625)) -
        cLit (-210800401489 / 500000000000) (-859541127871 / 1000000000000)) ≤
      (85121 / 50000000000000) ∧
    l1Norm (Complex.sinh (cLit (31738273 / 39062500) (42914529 / 9765625)) -
        cLit (-70720052079 / 250000000000) (-1281048369769 / 1000000000000)) ≤
      (85121 / 50000000000000) := by
  have hs0 := exp_base_u (cLit (31738273 / 10000000000) (42914529 / 2500000000))
    (cLit (1003031071957 / 1000000000000) (688781351 / 40000000000)) (203396389 / 10000000000)
    (29 / 50000000000000) (by simp [taylorExpSix_cLit]; norm_num)
  have hs1 := exp_sq_step_l1 hs0
    (cLit (125721852371 / 125000000000) (17271727421 / 500000000000)) (153 / 100000000000000)
    (by simp; norm_num)
  have hs2 := exp_sq_step_l1 hs1 (cLit (505194868099 / 500000000000) (434286713 / 6250000000))
    (199 / 50000000000000) (by simp; norm_num)
  have hs3 := exp_sq_step_l1 hs2
    (cLit (508029566159 / 500000000000) (70207813981 / 500000000000)) (117 / 12500000000000)
    (by simp; norm_num)
  have hs4 := exp_sq_step_l1 hs3
    (cLit (1012659611791 / 1000000000000) (142670581111 / 500000000000)) (219 / 10000000000000)
    (by simp; norm_num)
  have hs5 := exp_sq_step_l1 hs4
    (cLit (472029955247 / 500000000000) (577906941127 / 1000000000000)) (289 / 5000000000000)
    (by simp; norm_num)
  have hs6 := exp_sq_step_l1 hs5
    (cLit (557272681999 / 1000000000000) (272789387557 / 250000000000)) (3531 / 20000000000000)
    (by simp; norm_num)
  have hs7 := exp_sq_step_l1 hs6
    (cLit (-880071957317 / 1000000000000) (608072294499 / 500000000000))
    (58231 / 100000000000000) (by simp; norm_num)
  have hs8 := exp_sq_step_l1 hs7
    (cLit (-704481011293 / 1000000000000) (-53514737441 / 25000000000))
    (122087 / 50000000000000) (by simp; norm_num)
  have hw : (2 : ℂ) * (2 * (2 * (2 * (2 * (2 * (2 * (2 *
      (cLit (31738273 / 10000000000) (42914529 / 2500000000))))))))) =
      cLit (31738273 / 39062500) (42914529 / 9765625) := by simp only [cLit]; push_cast; ring
  rw [hw] at hs8
  exact exp_cosh_sinh_from_exp hs8 (225353 / 100000)
    (cLit (-69360297331 / 500000000000) (210753620949 / 500000000000))
    (cLit (-210800401489 / 500000000000) (-859541127871 / 1000000000000))
    (cLit (-70720052079 / 250000000000) (-1281048369769 / 1000000000000))
    (96209 / 100000000000000) (85121 / 50000000000000) (85121 / 50000000000000)
    (by simp [cLit_div_two]; norm_num)

/-- Invertibility of the rational $2 \times 2$ approximate inverse Jacobian used to precondition
`primalCharacteristicDet` at the benchmark Hopf point. -/
theorem benchmark_newton_matrix_injective {z : ℂ}
    (h0 : (-159 / 50000000) * z.re + (-1352853 / 100000000) * z.im = 0)
    (h1 : (-495649 / 6250000) * z.re + (-2177333 / 50000000) * z.im = 0) : z = 0 := by
  apply Complex.ext <;> simp <;> linarith

/-- Slit-plane positivity, Newton contraction bound, root separation, and rational componentwise
enclosures across the refined benchmark square $|\delta F| \le 10^{-6}$,
$|\delta\omega| \le 10^{-6}$. -/
theorem benchmark_hopf_aff_enclosures {dF dW : ℝ}
    (hdF : |dF| ≤ hopfBallRho) (hdW : |dW| ≤ hopfBallRho) :
    let Fc := hopfFcCenter + dF; let ωc := hopfWcCenter + dW; let nu := 1 - Fc / 20
    let r1 := hopfRootR1 Fc ωc; let r2 := hopfRootR2 Fc ωc
    let ch1 := Complex.cosh r1; let sh1 := Complex.sinh r1
    let ch2 := Complex.cosh r2; let sh2 := Complex.sinh r2
    let det := primalCharacteristicDet 20 (1 / 20) nu Fc ωc r1 r2
    (0 < ‖(((Fc ^ 2 : ℝ) : ℂ) - 4 * Complex.I * (ωc : ℂ))‖ +
      (((Fc ^ 2 : ℝ) : ℂ) - 4 * Complex.I * (ωc : ℂ)).re) ∧
    (0 < ‖(hopfSpectralSum Fc ωc + sqrtDisc Fc ωc) / 2‖ +
      ((hopfSpectralSum Fc ωc + sqrtDisc Fc ωc) / 2).re) ∧
    (0 < ‖(hopfSpectralSum Fc ωc - sqrtDisc Fc ωc) / 2‖ +
      ((hopfSpectralSum Fc ωc - sqrtDisc Fc ωc) / 2).re) ∧
    |dF - ((-159 / 50000000) * det.re + (-1352853 / 100000000) * det.im)| < hopfBallRho ∧
    |dW - ((-495649 / 6250000) * det.re + (-2177333 / 50000000) * det.im)| < hopfBallRho ∧
    0 < r1.re ∧ 0 < r2.re ∧ r1 ≠ 0 ∧ r2 ≠ 0 ∧ r1 ^ 2 ≠ r2 ^ 2 ∧
    |r1.re - (4215517 / 5000000)| + |r1.im - (-691831 / 10000000)| ≤ (11 / 50000000) ∧
    |r2.re - (4062499 / 5000000)| + |r2.im - (21972239 / 5000000)| ≤ (1 / 5000000) ∧
    |ch1.re - (6868379 / 5000000)| + |ch1.im - (-654363 / 10000000)| ≤ (23 / 100000000) ∧
    |sh1.re - (377733 / 400000)| + |sh1.im - (-95187 / 1000000)| ≤ (3 / 10000000) ∧
    |ch2.re - (-527001 / 1250000)| + |ch2.im - (-8595411 / 10000000)| ≤ (23 / 100000000) ∧
    |sh2.re - (-1414401 / 5000000)| + |sh2.im - (-3202621 / 2500000)| ≤ (9 / 50000000) := by
  intro Fc ωc nu r1 r2 ch1 sh1 ch2 sh2 det
  have hdisc_aff : AffApprox (fun dF dW ↦
      ((((hopfFcCenter + dF) ^ 2 : ℝ) : ℂ) -
        4 * Complex.I * ((hopfWcCenter + dW : ℝ) : ℂ)))
      (cLit (32202223900947961 / 100000000000000) (-175607971 / 625000))
      (cLit (179449781 / 5000000) 0) (cLit 0 (-4))
      (1 / 1000000000000) := fun dF dW hdF _ ↦ by
    have heq : ((((hopfFcCenter + dF) ^ 2 : ℝ) : ℂ) -
          4 * Complex.I * ((hopfWcCenter + dW : ℝ) : ℂ)) -
        (cLit (32202223900947961 / 100000000000000) (-175607971 / 625000) +
          cLit (179449781 / 5000000) 0 * (dF : ℂ) +
          cLit 0 (-4) * (dW : ℂ)) = ((dF ^ 2 : ℝ) : ℂ) := by
      rw [hopfFcCenter_def, hopfWcCenter_def]; simp only [cLit]; push_cast; ring
    rw [heq, l1Norm_ofReal, abs_of_nonneg (sq_nonneg dF)]
    have hsq : dF ^ 2 ≤ hopfBallRho ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg dF) hdF 2
    exact hsq.trans (by rw [hopfBallRho_def]; norm_num)
  obtain ⟨hd_slit, hsdisc_aff⟩ := hdisc_aff.sqrt_round
    (cLit (19357052265157 / 1000000000000) (-3628816383703 / 500000000000))
    (cLit (19357052265157 / 1000000000000) (-3628816383703 / 500000000000))
    (cLit (812792032451 / 1000000000000) (304744028533 / 1000000000000))
    (cLit (4245533581 / 125000000000) (-90587130051 / 1000000000000))
    (199449921 / 5000000000000) (20607469 / 10000000000000) (2067289 / 100000)
    (9 / 10000000000000) (by rw [hopfBallRho_def]; simp [two_mul_cLit]; norm_num)
  have hssum_aff : AffApprox (fun dF dW ↦
      hopfSpectralSum (hopfFcCenter + dF) (hopfWcCenter + dW))
      (cLit (-179449781 / 10000000) (175607971 / 25000000))
      (cLit (-1) 0) (cLit 0 (1 / 10)) 0 :=
    AffApprox.of_eq fun dF dW ↦ by
      rw [hopfSpectralSum_def, hopfFcCenter_def, hopfWcCenter_def]
      simp only [cLit]; push_cast; ring
  have hz1_aff := ((hssum_aff.add hsdisc_aff).const_mul (cLit (1 / 2) 0)).congr_round
    (fun dF dW ↦ (hopfSpectralSum (hopfFcCenter + dF) (hopfWcCenter + dW) +
    sqrtDisc (hopfFcCenter + dF) (hopfWcCenter + dW)) / 2)
    (cLit (1412074165157 / 2000000000000) (-116656963703 / 1000000000000))
    (cLit (-187207967549 / 2000000000000) (304744028533 / 2000000000000))
    (cLit (4245533581 / 250000000000) (9412869949 / 2000000000000)) (9 / 20000000000000)
    (fun dF dW _ _ ↦ by simp only [sqrtDisc_def, cLit]; push_cast; ring)
    (by rw [hopfBallRho_def]; simp; norm_num)
  have hz2_aff := ((hssum_aff.sub hsdisc_aff).const_mul (cLit (1 / 2) 0)).congr_round
    (fun dF dW ↦ (hopfSpectralSum (hopfFcCenter + dF) (hopfWcCenter + dW) -
    sqrtDisc (hopfFcCenter + dF) (hopfWcCenter + dW)) / 2)
    (cLit (-37302030365157 / 2000000000000) (7140975803703 / 1000000000000))
    (cLit (-1812792032451 / 2000000000000) (-304744028533 / 2000000000000))
    (cLit (-4245533581 / 250000000000) (190587130051 / 2000000000000)) (9 / 20000000000000)
    (fun dF dW _ _ ↦ by simp only [sqrtDisc_def, cLit]; push_cast; ring)
    (by rw [hopfBallRho_def]; simp; norm_num)
  obtain ⟨hz1_slit, hr1_aff⟩ := hz1_aff.sqrt_round
    (cLit (843103421627 / 1000000000000) (-17295767149 / 250000000000))
    (cLit (843103421627 / 1000000000000) (-13836613719 / 200000000000))
    (cLit (-15626431113 / 250000000000) (8523470249 / 100000000000))
    (cLit (305510689 / 31250000000) (898340213 / 250000000000)) (1338331 / 5000000000000)
    (1587387 / 5000000000000) (84593 / 100000) (7 / 5000000000000)
    (by rw [hopfBallRho_def]; simp [two_mul_cLit]; norm_num)
  obtain ⟨hz2_slit, hr2_aff⟩ := hz2_aff.sqrt_round
    (cLit (812499794821 / 1000000000000) (1098611939539 / 250000000000))
    (cLit (812499794821 / 1000000000000) (1098611939539 / 250000000000))
    (cLit (-7040280461 / 200000000000) (48310606853 / 500000000000))
    (cLit (5069325291 / 500000000000) (1903392599 / 500000000000)) (11710483 / 10000000000000)
    (7206453 / 5000000000000) (111723 / 25000) (11 / 10000000000000)
    (by rw [hopfBallRho_def]; simp [two_mul_cLit]; norm_num)
  obtain ⟨hch1_w, hsh1_w⟩ := exp_r1_enclosure
  obtain ⟨hch1_aff, hsh1_aff⟩ := hr1_aff.cosh_sinh_round hch1_w hsh1_w
    (cLit (137367583433 / 100000000000) (-65436255887 / 1000000000000))
    (cLit (-318205941 / 6250000000) (86439637191 / 1000000000000))
    (cLit (9574159227 / 1000000000000) (1231373273 / 500000000000))
    (cLit (188866509837 / 200000000000) (-47593511141 / 500000000000))
    (cLit (-40142581003 / 500000000000) (60587495617 / 500000000000))
    (cLit (1708082603 / 125000000000) (4296385627 / 1000000000000)) (453359 / 2500000000000)
    (1643 / 5000000000000) (823 / 2500000000000) (by rw [hopfBallRho_def]; simp; norm_num)
  obtain ⟨hch2_w, hsh2_w⟩ := exp_r2_enclosure
  obtain ⟨hch2_aff, hsh2_aff⟩ := hr2_aff.cosh_sinh_round hch2_w hsh2_w
    (cLit (-210800409671 / 500000000000) (-859541132347 / 1000000000000))
    (cLit (835838927 / 6250000000) (2220308747 / 125000000000))
    (cLit (2008652383 / 1000000000000) (-1406496599 / 100000000000))
    (cLit (-282880220691 / 1000000000000) (-1281048370119 / 1000000000000))
    (cLit (97890846483 / 1000000000000) (-10478528243 / 1000000000000))
    (cLit (-7831053 / 7812500000) (-10319530853 / 1000000000000)) (816171 / 5000000000000)
    (17049 / 10000000000000) (8523 / 5000000000000) (by rw [hopfBallRho_def]; simp; norm_num)
  have hZm20_aff : AffApprox (fun dF dW ↦
      ((-(hopfFcCenter + dF) : ℝ) : ℂ) + Complex.I * (((hopfWcCenter + dW) / 20 : ℝ) : ℂ))
      (cLit (-179449781 / 10000000) (175607971 / 50000000))
      (cLit (-1) 0) (cLit 0 (1 / 20)) 0 :=
    AffApprox.of_eq fun dF dW ↦ by
      rw [hopfFcCenter_def, hopfWcCenter_def]; simp only [cLit]; push_cast; ring
  have hIwc20_aff : AffApprox (fun _ dW ↦ Complex.I * (((hopfWcCenter + dW) / 20 : ℝ) : ℂ))
      (cLit 0 (175607971 / 50000000)) (cLit 0 0) (cLit 0 (1 / 20)) 0 :=
    AffApprox.of_eq fun _ dW ↦ by
      rw [hopfWcCenter_def]; simp only [cLit]; push_cast; ring
  have hb1_aff := (hZm20_aff.sub hz1_aff).congr_round
    (fun dF dW ↦ primalSpectralB1 20 (1 / 20) (1 - (hopfFcCenter + dF) / 20)
      (hopfFcCenter + dF) (hopfWcCenter + dW)
      (hopfRootR1 (hopfFcCenter + dF) (hopfWcCenter + dW)))
    (cLit (-37302030365157 / 2000000000000) (3628816383703 / 1000000000000))
    (cLit (-1812792032451 / 2000000000000) (-304744028533 / 2000000000000))
    (cLit (-4245533581 / 250000000000) (90587130051 / 2000000000000)) (9 / 20000000000000)
    (fun dF dW hdF hdW ↦ by
      simp only [primalSpectralB1_def, primalSpectralZ_def, anisoMu_def, hopfRootR1_def]
      rw [rhpSqrt_sq (hz1_slit dF dW hdF hdW)]; push_cast; ring)
    (by rw [hopfBallRho_def]; simp; norm_num)
  have hb2_aff := (hZm20_aff.sub hz2_aff).congr_round
    (fun dF dW ↦ primalSpectralB2 20 (1 / 20) (1 - (hopfFcCenter + dF) / 20)
      (hopfFcCenter + dF) (hopfWcCenter + dW)
      (hopfRootR2 (hopfFcCenter + dF) (hopfWcCenter + dW)))
    (cLit (1412074165157 / 2000000000000) (-3628816383703 / 1000000000000))
    (cLit (-187207967549 / 2000000000000) (304744028533 / 2000000000000))
    (cLit (4245533581 / 250000000000) (-90587130051 / 2000000000000)) (9 / 20000000000000)
    (fun dF dW hdF hdW ↦ by
      simp only [primalSpectralB2_def, primalSpectralZ_def, anisoMu_def, hopfRootR2_def]
      rw [rhpSqrt_sq (hz2_slit dF dW hdF hdW)]; push_cast; ring)
    (by rw [hopfBallRho_def]; simp; norm_num)
  have hq1_aff := (hIwc20_aff.sub hz1_aff).congr_round
    (fun dF dW ↦ primalSpectralQ1 (1 / 20) (hopfWcCenter + dW)
      (hopfRootR1 (hopfFcCenter + dF) (hopfWcCenter + dW)))
    (cLit (-1412074165157 / 2000000000000) (3628816383703 / 1000000000000))
    (cLit (187207967549 / 2000000000000) (-304744028533 / 2000000000000))
    (cLit (-4245533581 / 250000000000) (90587130051 / 2000000000000)) (9 / 20000000000000)
    (fun dF dW hdF hdW ↦ by
      simp only [primalSpectralQ1_def, hopfRootR1_def]
      rw [rhpSqrt_sq (hz1_slit dF dW hdF hdW)]; push_cast; ring)
    (by rw [hopfBallRho_def]; simp; norm_num)
  have hq2_aff := (hIwc20_aff.sub hz2_aff).congr_round
    (fun dF dW ↦ primalSpectralQ2 (1 / 20) (hopfWcCenter + dW)
      (hopfRootR2 (hopfFcCenter + dF) (hopfWcCenter + dW)))
    (cLit (37302030365157 / 2000000000000) (-3628816383703 / 1000000000000))
    (cLit (1812792032451 / 2000000000000) (304744028533 / 2000000000000))
    (cLit (4245533581 / 250000000000) (-90587130051 / 2000000000000)) (9 / 20000000000000)
    (fun dF dW hdF hdW ↦ by
      simp only [primalSpectralQ2_def, hopfRootR2_def]
      rw [rhpSqrt_sq (hz2_slit dF dW hdF hdW)]; push_cast; ring)
    (by rw [hopfBallRho_def]; simp; norm_num)
  have hr1_inv_aff := hr1_aff.inv_round
    (cLit (1178161013283 / 1000000000000) (24169275117 / 250000000000))
    (cLit (52797183781 / 500000000000) (-25818893223 / 250000000000))
    (cLit (-2532046391 / 200000000000) (-57450411 / 8000000000)) (402779 / 2500000000000)
    (84593 / 100000) (49 / 10000000000000) (by rw [hopfBallRho_def]; simp; norm_num)
  have hr2_inv_aff := hr2_aff.inv_round
    (cLit (2542707209 / 62500000000) (-220037844991 / 1000000000000))
    (cLit (-1687976009 / 500000000000) (777583647 / 200000000000))
    (cLit (202971519 / 500000000000) (359530811 / 1000000000000)) (364423 / 2500000000000)
    (111723 / 25000) (3 / 10000000000000) (by rw [hopfBallRho_def]; simp; norm_num)
  have hsh1_r1_aff := hsh1_aff.mul_round hr1_inv_aff
    (cLit (56088909917 / 50000000000) (-2085030589 / 100000000000))
    (cLit (-16417990581 / 1000000000000) (6856053837 / 250000000000))
    (cLit (380596591 / 125000000000) (403223489 / 500000000000)) (133 / 312500000000)
    (by rw [hopfBallRho_def]; simp; norm_num)
  have hsh2_r2_aff := hsh2_aff.mul_round hr2_inv_aff
    (cLit (-293387627913 / 1000000000000) (10127059339 / 1000000000000))
    (cLit (7612452773 / 1000000000000) (-18741049511 / 1000000000000))
    (cLit (-491431039 / 250000000000) (-821009163 / 1000000000000)) (1113 / 2500000000000)
    (by rw [hopfBallRho_def]; simp; norm_num)
  have hr1_sh1 := hr1_aff.mul_round hsh1_aff
    (cLit (19739616827 / 25000000000) (-145584327707 / 1000000000000))
    (cLit (-6888649353 / 62500000000) (194157061263 / 1000000000000))
    (cLit (4278423753 / 200000000000) (5139680981 / 1000000000000)) (3023 / 10000000000000)
    (by rw [hopfBallRho_def]; simp; norm_num)
  have hr2_sh2 := hr2_aff.mul_round hsh2_aff
    (cLit (674957502111 / 125000000000) (-28549423619 / 12500000000))
    (cLit (129658933209 / 500000000000) (27464054851 / 62500000000))
    (cLit (1861714487 / 40000000000) (-26854466363 / 1000000000000)) (88783 / 10000000000000)
    (by rw [hopfBallRho_def]; simp; norm_num)
  have hm11_aff := hr1_sh1.sub hr2_sh2
  have hb2_ch1 := hb2_aff.mul_round hch1_aff
    (cLit (183102480257 / 250000000000) (-1006203559343 / 200000000000))
    (cLit (159116264169 / 1000000000000) (461218186457 / 1000000000000))
    (cLit (36060672689 / 1000000000000) (-9633399849 / 100000000000)) (14253 / 10000000000000)
    (by rw [hopfBallRho_def]; simp; norm_num)
  have hb1_ch2 := hb1_aff.mul_round hch2_aff
    (cLit (10982400226063 / 1000000000000) (3625350687211 / 250000000000))
    (cLit (-1153784287741 / 500000000000) (249333421447 / 250000000000))
    (cLit (14916784211 / 250000000000) (265115963739 / 1000000000000)) (379863 / 10000000000000)
    (by rw [hopfBallRho_def]; simp; norm_num)
  have hm12_aff := hb2_ch1.sub hb1_ch2
  have hq1_ch1 := hq1_aff.mul_round hch1_aff
    (cLit (-183102480257 / 250000000000) (1006203559343 / 200000000000))
    (cLit (-159116264169 / 1000000000000) (-461218186457 / 1000000000000))
    (cLit (-36060672689 / 1000000000000) (9633399849 / 100000000000)) (14253 / 10000000000000)
    (by rw [hopfBallRho_def]; simp; norm_num)
  have hq2_ch2 := hq2_aff.mul_round hch2_aff
    (cLit (-10982400226063 / 1000000000000) (-3625350687211 / 250000000000))
    (cLit (1153784287741 / 500000000000) (-249333421447 / 250000000000))
    (cLit (-14916784211 / 250000000000) (-265115963739 / 1000000000000))
    (379863 / 10000000000000) (by rw [hopfBallRho_def]; simp; norm_num)
  have hm21_aff := hq1_ch1.sub hq2_ch2
  have hb2_q1 := hb2_aff.mul_round hq1_aff
    (cLit (2533963996931 / 200000000000) (204966314621 / 40000000000))
    (cLit (-243421089083 / 250000000000) (-5590649529 / 6250000000))
    (cLit (152372014267 / 500000000000) (187207967551 / 1000000000000)) (49 / 10000000000000)
    (by rw [hopfBallRho_def]; simp; norm_num)
  have hb2_q1_s1 := hb2_q1.mul_round hsh1_r1_aff
    (cLit (14319568094603 / 1000000000000) (5483998956147 / 1000000000000))
    (cLit (-1459447557399 / 1000000000000) (-719801888213 / 1000000000000))
    (cLit (76040582281 / 200000000000) (229471244503 / 1000000000000)) (4737 / 625000000000)
    (by rw [hopfBallRho_def]; simp; norm_num)
  have hb1_q2 := hb1_aff.mul_round hq2_aff
    (cLit (-167346029497071 / 500000000000) (135362218934469 / 1000000000000))
    (cLit (-34916271843677 / 1000000000000) (178900784927 / 200000000000))
    (cLit (-304744028537 / 1000000000000) (906396016229 / 500000000000)) (111 / 5000000000000)
    (by rw [hopfBallRho_def]; simp; norm_num)
  have hb1_q2_s2 := hb1_q2.mul_round hsh2_r2_aff
    (cLit (96823688046201 / 1000000000000) (-862060933279 / 20000000000))
    (cLit (10223946031837 / 1000000000000) (668688340597 / 100000000000))
    (cLit (840095762427 / 1000000000000) (-263118225757 / 500000000000))
    (523191 / 2500000000000) (by rw [hopfBallRho_def]; simp; norm_num)
  have hm22_aff := hb2_q1_s1.sub hb1_q2_s2
  have hm11_m22 := hm11_aff.mul_round hm22_aff
    (cLit (55290629939801 / 200000000000) (-8008284797407 / 20000000000))
    (cLit (112104657283969 / 1000000000000) (11442894433051 / 1000000000000))
    (cLit (1024697213091 / 1000000000000) (-4164469789257 / 500000000000))
    (13334743 / 5000000000000) (by rw [hopfBallRho_def]; simp; norm_num)
  have hm12_m21 := hm12_aff.mul_round hm21_aff
    (cLit (134986890193 / 488281250) (-100103560612923 / 250000000000))
    (cLit (1430205163437 / 20000000000) (85370293941793 / 1000000000000))
    (cLit (13636053279417 / 1000000000000) (-8331899988143 / 1000000000000))
    (23475573 / 10000000000000) (by rw [hopfBallRho_def]; simp; norm_num)
  have hdet_aff := (hm11_m22.sub hm12_m21).congr_round
    (fun dF dW ↦ primalCharacteristicDet 20 (1 / 20) (1 - (hopfFcCenter + dF) / 20)
      (hopfFcCenter + dF) (hopfWcCenter + dW)
      (hopfRootR1 (hopfFcCenter + dF) (hopfWcCenter + dW))
      (hopfRootR2 (hopfFcCenter + dF) (hopfWcCenter + dW)))
    (cLit (-1416259 / 1000000000000) (1290671 / 500000000000))
    (cLit (40594399112119 / 1000000000000) (-36963699754371 / 500000000000))
    (cLit (-6305678033163 / 500000000000) (2960409629 / 1000000000000))
    (50145059 / 10000000000000)
    (fun dF dW _ _ ↦ by
      simp only [primalCharacteristicDet_def, primalMatrix11_def, primalMatrix12_def,
        primalMatrix21_def, primalMatrix22_def, hopfRootR1_def, hopfRootR2_def]
      ring) (by rw [hopfBallRho_def]; simp; norm_num)
  set lin := cLit (-1416259 / 1000000000000) (1290671 / 500000000000) +
    cLit (40594399112119 / 1000000000000) (-36963699754371 / 500000000000) * (dF : ℂ) +
      cLit (-6305678033163 / 500000000000) (2960409629 / 1000000000000) * (dW : ℂ)
  set rem := det - lin
  have hrem : l1Norm rem ≤ (50145059 / 10000000000000) := hdet_aff dF dW hdF hdW
  have hrem_re : |rem.re| ≤ (50145059 / 10000000000000) := (abs_re_le_l1Norm rem).trans hrem
  have hrem_im : |rem.im| ≤ (50145059 / 10000000000000) := (abs_im_le_l1Norm rem).trans hrem
  have hdet_re : det.re = (-1416259 / 1000000000000) +
      (40594399112119 / 1000000000000) * dF + (-6305678033163 / 500000000000) * dW + rem.re := by
    simpa [lin, cLit] using congrArg Complex.re (show det = lin + rem by simp [rem])
  have hdet_im : det.im = (1290671 / 500000000000) +
      (-36963699754371 / 500000000000) * dF + (2960409629 / 1000000000000) * dW + rem.im := by
    simpa [lin, cLit] using congrArg Complex.im (show det = lin + rem by simp [rem])
  have hphi0 :
      |dF - ((-159 / 50000000) * det.re + (-1352853 / 100000000) * det.im)| < hopfBallRho := by
    rw [hdet_re, hdet_im, abs_lt]
    have hf := abs_le.mp hdF; have hw := abs_le.mp hdW
    have hr := abs_le.mp hrem_re; have hi := abs_le.mp hrem_im
    rw [hopfBallRho_def] at *; constructor <;> linarith
  have hphi1 :
      |dW - ((-495649 / 6250000) * det.re + (-2177333 / 50000000) * det.im)| < hopfBallRho := by
    rw [hdet_re, hdet_im, abs_lt]
    have hf := abs_le.mp hdF; have hw := abs_le.mp hdW
    have hr := abs_le.mp hrem_re; have hi := abs_le.mp hrem_im
    rw [hopfBallRho_def] at *; constructor <;> linarith
  have hr1_re : 0 < r1.re := rhpSqrt_re_pos (hz1_slit dF dW hdF hdW)
  have hr2_re : 0 < r2.re := rhpSqrt_re_pos (hz2_slit dF dW hdF hdW)
  have hr1_ne : r1 ≠ 0 := by intro h0; simp [h0] at hr1_re
  have hr2_ne : r2 ≠ 0 := by intro h0; simp [h0] at hr2_re
  have hr12_sq : r1 ^ 2 ≠ r2 ^ 2 := by
    intro hsq
    have h1 : r1 ^ 2 = (hopfSpectralSum Fc ωc + sqrtDisc Fc ωc) / 2 :=
      rhpSqrt_sq (hz1_slit dF dW hdF hdW)
    have h2 : r2 ^ 2 = (hopfSpectralSum Fc ωc - sqrtDisc Fc ωc) / 2 :=
      rhpSqrt_sq (hz2_slit dF dW hdF hdW)
    have hsd0 : sqrtDisc Fc ωc = 0 := by linear_combination h1.symm + hsq - h2.symm
    have hsd_pos : 0 < (sqrtDisc Fc ωc).re := rhpSqrt_re_pos (hd_slit dF dW hdF hdW)
    simp [hsd0] at hsd_pos
  have h_r1 := hr1_aff.re_im_sub (4215517 / 5000000) (-691831 / 10000000) (11 / 50000000)
    (by rw [hopfBallRho_def]; simp; norm_num) hdF hdW
  have h_r2 := hr2_aff.re_im_sub (4062499 / 5000000) (21972239 / 5000000) (1 / 5000000)
    (by rw [hopfBallRho_def]; simp; norm_num) hdF hdW
  have h_ch1 := hch1_aff.re_im_sub (6868379 / 5000000) (-654363 / 10000000) (23 / 100000000)
    (by rw [hopfBallRho_def]; simp; norm_num) hdF hdW
  have h_sh1 := hsh1_aff.re_im_sub (377733 / 400000) (-95187 / 1000000) (3 / 10000000)
    (by rw [hopfBallRho_def]; simp; norm_num) hdF hdW
  have h_ch2 := hch2_aff.re_im_sub (-527001 / 1250000) (-8595411 / 10000000) (23 / 100000000)
    (by rw [hopfBallRho_def]; simp; norm_num) hdF hdW
  have h_sh2 := hsh2_aff.re_im_sub (-1414401 / 5000000) (-3202621 / 2500000) (9 / 50000000)
    (by rw [hopfBallRho_def]; simp; norm_num) hdF hdW
  exact ⟨hd_slit dF dW hdF hdW, hz1_slit dF dW hdF hdW, hz2_slit dF dW hdF hdW,
    hphi0, hphi1, hr1_re, hr2_re, hr1_ne, hr2_ne, hr12_sq,
    h_r1, h_r2, h_ch1, h_sh1, h_ch2, h_sh2⟩

end

end Papers.arxiv_2605_14702
