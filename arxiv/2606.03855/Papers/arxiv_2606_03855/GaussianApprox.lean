module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerlind Plonka, Yannick Riebe, Annie Cuyt,
   "Approximation by short exponential sums with geometric error decay based on Gauss
   quadrature", arXiv:2606.03855 (v2), https://arxiv.org/abs/2606.03855. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03855.GaussHermite

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.RingTheory.Polynomial.Hermite.GeneratingFunction

/-!
# Short Exponential Sum Approximation of the Gaussian Function

Formalizes the Fourier cosine integral representation of the Gaussian kernel `exp (-x^2 / (2 * σ))`,
the `N`-point Gauss–Hermite cosine sum approximation and its folded `(N / 2)`-term form for even
`N`, the uniform Stirling–Peano error estimate, the Hermite polynomial series expansion of the
quadrature remainder, interval-adapted piecewise exponential sum approximations with uniform
geometric error decay `ρ^(-2N)` and interval-independent relative error bounds, and the general
base-interval rescaling principle on `[j * b, (j + 1) * b]`.

## Main declarations

* `Papers.arxiv_2606_03855.exp_neg_sq_div_two_sigma_eq_integral_cos`:
  Fourier cosine integral identity `exp (-x^2 / (2 * σ)) = (1 / √π) ∫ exp (-u^2) cos (...) du`.
* `Papers.arxiv_2606_03855.hermiteCosSum`,
  `Papers.arxiv_2606_03855.hermiteCosSum_two_mul_eq_half`:
  `N`-point Gauss–Hermite cosine sum and its symmetric folding to `M` upper-half terms for
  `N = 2 * M`.
* `Papers.arxiv_2606_03855.exp_neg_sq_div_two_sigma_eq_hermiteCosSum_add_remainder`,
  `Papers.arxiv_2606_03855.abs_gaussHermiteRemainder_cos_le`,
  `Papers.arxiv_2606_03855.gaussHermiteRemainder_cos_eq_tsum`:
  quadrature decomposition, Stirling–Peano error bound, and Hermite series representation of the
  Gauss–Hermite cosine remainder.
* `Papers.arxiv_2606_03855.gaussGridNode`,
  `Papers.arxiv_2606_03855.gaussianShiftedExpSum`,
  `Papers.arxiv_2606_03855.gaussianExpSum`,
  `Papers.arxiv_2606_03855.abs_gaussian_sub_shiftedExpSum_le`,
  `Papers.arxiv_2606_03855.abs_gaussian_sub_gaussianExpSum_le`:
  interval-adapted exponential sum approximation of `exp (-x^2 / (2 * σ))` and two-stage error
  bounds on `|x| ∈ [j * b, (j + 1) * b]`.
* `Papers.arxiv_2606_03855.gaussianExpSum_eq_scaled`,
  `Papers.arxiv_2606_03855.relError_gaussian_eq_scaled`,
  `Papers.arxiv_2606_03855.abs_relError_gaussian_le`:
  interval-invariant rescaled parameterization, `j`-independent relative error formula, and uniform
  relative error bound.
* `Papers.arxiv_2606_03855.rescaled_gaussian_expSum_approx_of_base`,
  `Papers.arxiv_2606_03855.rescaled_gaussian_expSum_approx_of_base_lt`,
  `Papers.arxiv_2606_03855.rescaled_gaussian_expSum_boundary_witness`:
  general base-interval rescaling on `[j * b, (j + 1) * b]`, strict interior variant for
  `1 ≤ j` and `j * b < x`, and boundary equality witness at `x = b_j` and `j = 0`.

## Source correspondence (`arXiv:2606.03855v2`, `Exponential_quadrature_revisedb.tex`)

* Section 1, Eq. (1.2): `exp_neg_sq_div_two_sigma_eq_integral_cos`.
* Section 3.1, lines 914–1044: Eqs. (3.3)–(3.6), Remark 3.1, and Theorem 3.2.
* Section 3.2, lines 1046–1124: Theorem 3.3 and Remark 3.4.

## Formalization notes

* In `arXiv:2606.03855v2` Remark 3.4 (lines 1116–1123), the second strict inequality
  `exp (-(b_j^2 + 2 * b_j * x') / (2 * σ)) * ε < exp (-b_j^2 / (2 * σ)) * ε` requires `1 ≤ j`
  and `x > b_j` (`x' > 0`); at the left endpoint `x = b_j` (`x' = 0`) or when `j = 0` (`b_0 = 0`),
  both sides equal `exp (-b_j^2 / (2 * σ)) * ε`.
  `rescaled_gaussian_expSum_approx_of_base` proves the non-strict inequalities on `[b_j, b_{j+1}]`,
  `rescaled_gaussian_expSum_approx_of_base_lt` proves the strict inequalities for `1 ≤ j` and
  `x ∈ (b_j, b_{j+1}]`, and `rescaled_gaussian_expSum_boundary_witness` checks the boundary
  equality at `x = b_j` and `j = 0`.
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial
open scoped Nat

namespace Papers.arxiv_2606_03855

/-- **Fourier cosine integral representation of the Gaussian function**:
for `0 < σ` and `x : ℝ`,
`exp (-x ^ 2 / (2 * σ)) = (1 / √π) * ∫ u : ℝ, exp (-u ^ 2) * cos (x / √σ * √2 * u)`. -/
theorem exp_neg_sq_div_two_sigma_eq_integral_cos {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    Real.exp (-x ^ 2 / (2 * σ)) =
      (1 / Real.sqrt Real.pi) *
        ∫ u : ℝ, Real.exp (-u ^ 2) * Real.cos (x / Real.sqrt σ * Real.sqrt 2 * u) := by
  set α : ℝ := x / Real.sqrt σ * Real.sqrt 2
  have hfg := fourierIntegral_gaussian (b := (1 : ℂ)) (by simp) (t := (α : ℂ))
  have hint_c : Integrable (fun u : ℝ ↦
      Complex.exp (Complex.I * (α : ℂ) * (u : ℂ)) * Complex.exp (-(1 : ℂ) * (u : ℂ) ^ 2)) := by
    refine (integrable_cexp_quadratic (b := (1 : ℂ)) (by simp) (Complex.I * (α : ℂ)) 0).congr ?_
    filter_upwards with u
    rw [← Complex.exp_add]
    congr 1
    ring
  have hre :
      (∫ u : ℝ, (Complex.exp (Complex.I * (α : ℂ) * (u : ℂ)) *
        Complex.exp (-(1 : ℂ) * (u : ℂ) ^ 2)).re) =
      (((Real.pi : ℂ) / (1 : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (-(α : ℂ) ^ 2 / (4 * (1 : ℂ)))).re := by
    have h1 := congrArg Complex.re hfg
    rw [← RCLike.re_to_complex, ← integral_re hint_c] at h1
    simpa only [RCLike.re_to_complex] using h1
  have hlhs_fn : (fun u : ℝ ↦
      (Complex.exp (Complex.I * (α : ℂ) * (u : ℂ)) *
        Complex.exp (-(1 : ℂ) * (u : ℂ) ^ 2)).re) =
      fun u : ℝ ↦ Real.exp (-u ^ 2) * Real.cos (α * u) := by
    ext u
    have h1 : -(1 : ℂ) * (u : ℂ) ^ 2 = ((-u ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have h2 : Complex.I * (α : ℂ) * (u : ℂ) = ((α * u : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, h2, ← Complex.ofReal_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re]
    ring
  have hrhs_val :
      (((Real.pi : ℂ) / (1 : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (-(α : ℂ) ^ 2 / (4 * (1 : ℂ)))).re =
        Real.sqrt Real.pi * Real.exp (-x ^ 2 / (2 * σ)) := by
    have hpi : ((Real.pi : ℂ) / (1 : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt Real.pi : ℝ) : ℂ) := by
      rw [div_one, ← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
        ← Complex.ofReal_cpow Real.pi_pos.le, Real.sqrt_eq_rpow]
    have hexp : -(α : ℂ) ^ 2 / (4 * (1 : ℂ)) = ((-x ^ 2 / (2 * σ) : ℝ) : ℂ) := by
      dsimp only [α]
      rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_ofNat, ← Complex.ofReal_one,
        ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_inj, mul_pow, div_pow,
        Real.sq_sqrt hσ.le, Real.sq_sqrt zero_le_two]
      field_simp [hσ.ne']
      ring
    rw [hpi, hexp, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hlhs_fn, hrhs_val] at hre
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := by positivity
  rw [hre]
  field_simp [hpi_ne]

/-- The `N`-point Gauss–Hermite cosine sum approximating `exp (-x ^ 2 / (2 * σ))`:
`∑ k : Fin N, (w_{N,k}^{(H)} / √π) * cos (√(2 / σ) * t_{N,k}^{(H)} * x)`. -/
@[expose] def hermiteCosSum (N : ℕ) (σ x : ℝ) : ℝ :=
  ∑ k : Fin N,
    (hermiteWeight N k / Real.sqrt Real.pi) *
      Real.cos (Real.sqrt (2 / σ) * hermiteNode N k * x)

/-- Definitional expansion of `hermiteCosSum`. -/
theorem hermiteCosSum_def (N : ℕ) (σ x : ℝ) :
    hermiteCosSum N σ x =
      ∑ k : Fin N,
        (hermiteWeight N k / Real.sqrt Real.pi) *
          Real.cos (Real.sqrt (2 / σ) * hermiteNode N k * x) :=
  rfl

/-- For even node count `N = 2 * M`, node and weight reflection symmetry folds the `2 * M`-term
Gauss–Hermite cosine sum into the `M`-term upper-half cosine sum. -/
theorem hermiteCosSum_two_mul_eq_half (M : ℕ) (σ x : ℝ) :
    hermiteCosSum (2 * M) σ x =
      ∑ k : Fin M,
        (2 * hermiteWeight (2 * M) (Fin.cast (by omega) (Fin.natAdd M k)) / Real.sqrt Real.pi) *
          Real.cos (Real.sqrt (2 / σ) *
            hermiteNode (2 * M) (Fin.cast (by omega) (Fin.natAdd M k)) * x) := by
  have heq : 2 * M = M + M := by omega
  have hsplit : hermiteCosSum (2 * M) σ x =
      ∑ j : Fin (M + M),
        (hermiteWeight (2 * M) ((finCongr heq).symm j) / Real.sqrt Real.pi) *
          Real.cos (Real.sqrt (2 / σ) * hermiteNode (2 * M) ((finCongr heq).symm j) * x) := by
    rw [hermiteCosSum_def]
    exact Finset.sum_equiv (finCongr heq) (by simp) fun i _ ↦ by simp
  rw [hsplit, Fin.sum_univ_add,
    ← Fintype.sum_equiv Fin.revPerm _ _ (fun _ ↦ rfl), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hM : 1 ≤ 2 * M := by have := k.isLt; omega
  let idx : Fin (2 * M) := Fin.cast (by omega) (Fin.natAdd M k)
  have hrev_idx : (finCongr heq).symm (Fin.castAdd M (Fin.rev k)) = Fin.rev idx := by
    ext
    simp only [idx, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_rev,
      Fin.val_natAdd]
    omega
  have hnat_idx : (finCongr heq).symm (Fin.natAdd M k) = idx := by
    ext
    simp only [idx, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
  change (hermiteWeight (2 * M) ((finCongr heq).symm (Fin.castAdd M (Fin.rev k))) /
        Real.sqrt Real.pi) *
      Real.cos (Real.sqrt (2 / σ) *
        hermiteNode (2 * M) ((finCongr heq).symm (Fin.castAdd M (Fin.rev k))) * x) +
    (hermiteWeight (2 * M) ((finCongr heq).symm (Fin.natAdd M k)) / Real.sqrt Real.pi) *
      Real.cos (Real.sqrt (2 / σ) *
        hermiteNode (2 * M) ((finCongr heq).symm (Fin.natAdd M k)) * x) =
    (2 * hermiteWeight (2 * M) idx / Real.sqrt Real.pi) *
      Real.cos (Real.sqrt (2 / σ) * hermiteNode (2 * M) idx * x)
  rw [hrev_idx, hnat_idx, hermiteWeight_rev hM idx, hermiteNode_rev (2 * M) idx]
  have hcos : Real.cos (Real.sqrt (2 / σ) * -hermiteNode (2 * M) idx * x) =
      Real.cos (Real.sqrt (2 / σ) * hermiteNode (2 * M) idx * x) := by
    rw [show Real.sqrt (2 / σ) * -hermiteNode (2 * M) idx * x =
      -(Real.sqrt (2 / σ) * hermiteNode (2 * M) idx * x) by ring, Real.cos_neg]
  rw [hcos]
  ring

/-- **Gauss–Hermite quadrature identity for the Gaussian function**:
for `0 < σ`, `exp (-x ^ 2 / (2 * σ))` decomposes as `hermiteCosSum N σ x` plus the `N`-point
Gauss–Hermite remainder of `u ↦ (1 / √π) * cos (√(2 / σ) * u * x)`. -/
theorem exp_neg_sq_div_two_sigma_eq_hermiteCosSum_add_remainder (N : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (x : ℝ) :
    Real.exp (-x ^ 2 / (2 * σ)) =
      hermiteCosSum N σ x +
        gaussHermiteRemainder N
          (fun u ↦ (1 / Real.sqrt Real.pi) * Real.cos (Real.sqrt (2 / σ) * u * x)) := by
  rw [gaussHermiteRemainder_def, hermiteCosSum_def,
    exp_neg_sq_div_two_sigma_eq_integral_cos hσ x]
  have harg : ∀ u : ℝ,
      Real.sqrt (2 / σ) * u * x = x / Real.sqrt σ * Real.sqrt 2 * u := fun u ↦ by
    rw [Real.sqrt_div two_pos.le]
    ring
  have hint :
      (∫ u : ℝ, ((1 / Real.sqrt Real.pi) * Real.cos (Real.sqrt (2 / σ) * u * x)) *
        Real.exp (-u ^ 2)) =
      (1 / Real.sqrt Real.pi) *
        ∫ u : ℝ, Real.exp (-u ^ 2) * Real.cos (x / Real.sqrt σ * Real.sqrt 2 * u) := by
    have hfn : (fun u : ℝ ↦
        ((1 / Real.sqrt Real.pi) * Real.cos (Real.sqrt (2 / σ) * u * x)) *
          Real.exp (-u ^ 2)) =
        fun u : ℝ ↦ (1 / Real.sqrt Real.pi) *
          (Real.exp (-u ^ 2) * Real.cos (x / Real.sqrt σ * Real.sqrt 2 * u)) := by
      ext u; rw [harg u]; ring
    rw [hfn, integral_const_mul]
  have hsum :
      (∑ k : Fin N, hermiteWeight N k *
        ((1 / Real.sqrt Real.pi) * Real.cos (Real.sqrt (2 / σ) * hermiteNode N k * x))) =
      ∑ k : Fin N, (hermiteWeight N k / Real.sqrt Real.pi) *
        Real.cos (Real.sqrt (2 / σ) * hermiteNode N k * x) :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hint, hsum]
  ring

private lemma iteratedDeriv_cos_const_mul (n : ℕ) (c s : ℝ) :
    iteratedDeriv n (fun u : ℝ ↦ Real.cos (c * u)) s =
      c ^ n * iteratedDeriv n Real.cos (c * s) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, funext ih]
    have hlin : HasDerivAt (fun y : ℝ ↦ c * y) c s := by
      simpa using (hasDerivAt_id' s).const_mul c
    have h1 : HasDerivAt (fun u : ℝ ↦ iteratedDeriv n Real.cos (c * u))
        (deriv (iteratedDeriv n Real.cos) (c * s) * c) s :=
      (Real.differentiable_iteratedDeriv_cos n (c * s)).hasDerivAt.comp s hlin
    have hd : HasDerivAt (fun u : ℝ ↦ c ^ n * iteratedDeriv n Real.cos (c * u))
        (c ^ (n + 1) * deriv (iteratedDeriv n Real.cos) (c * s)) s := by
      refine (h1.const_mul (c ^ n)).congr_deriv ?_
      rw [pow_succ]
      ring
    exact hd.deriv

/-- **Uniform Stirling–Peano error bound for Gauss–Hermite approximation of the Gaussian**:
for `1 ≤ N`, `0 < σ`, and `x : ℝ`,
`|R_N^{(H)}(g_x)| ≤ √((2N + 1) / (4N)) * (x ^ 2 * e / (4 * N * σ)) ^ N`. -/
theorem abs_gaussHermiteRemainder_cos_le {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    |gaussHermiteRemainder N
        (fun u ↦ (1 / Real.sqrt Real.pi) * Real.cos (Real.sqrt (2 / σ) * u * x))| ≤
      Real.sqrt ((2 * (N : ℝ) + 1) / (4 * (N : ℝ))) *
        (x ^ 2 * Real.exp 1 / (4 * (N : ℝ) * σ)) ^ N := by
  set c : ℝ := Real.sqrt (2 / σ) * x
  let g : ℝ → ℝ := fun u ↦ (1 / Real.sqrt Real.pi) * Real.cos (c * u)
  have hg_eq :
      (fun u : ℝ ↦ (1 / Real.sqrt Real.pi) * Real.cos (Real.sqrt (2 / σ) * u * x)) = g := by
    ext u; dsimp only [g, c]; congr 2; ring
  rw [hg_eq]
  have hg_cd : ContDiff ℝ (2 * N) g := by
    dsimp only [g]
    exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  have hg_int : Integrable (fun s : ℝ ↦ g s * Real.exp (-s ^ 2)) := by
    have hdom : Integrable (fun s : ℝ ↦ (1 / Real.sqrt Real.pi) * Real.exp (-s ^ 2)) := by
      simpa using (integrable_exp_neg_mul_sq (b := 1) one_pos).const_mul (1 / Real.sqrt Real.pi)
    refine hdom.mono' (by dsimp only [g]; fun_prop) (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity),
      abs_of_pos (Real.exp_pos _)]
    calc (1 / Real.sqrt Real.pi) * |Real.cos (c * s)| * Real.exp (-s ^ 2)
        ≤ (1 / Real.sqrt Real.pi) * 1 * Real.exp (-s ^ 2) := by
          gcongr
          exact Real.abs_cos_le_one _
      _ = (1 / Real.sqrt Real.pi) * Real.exp (-s ^ 2) := by ring
  have hderiv_bd : ∀ s : ℝ,
      |iteratedDeriv (2 * N) g s| ≤ (1 / Real.sqrt Real.pi) * (2 * x ^ 2 / σ) ^ N := by
    intro s
    have hd_s : iteratedDeriv (2 * N) g s =
        (1 / Real.sqrt Real.pi) * iteratedDeriv (2 * N) (fun t : ℝ ↦ Real.cos (c * t)) s :=
      iteratedDeriv_const_mul_field (1 / Real.sqrt Real.pi) (fun t : ℝ ↦ Real.cos (c * t))
    rw [hd_s, iteratedDeriv_cos_const_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity)]
    have hc_pow : |c ^ (2 * N)| = (2 * x ^ 2 / σ) ^ N := by
      rw [abs_pow, pow_mul, sq_abs]
      congr 1
      dsimp only [c]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    rw [hc_pow]
    calc (1 / Real.sqrt Real.pi) * ((2 * x ^ 2 / σ) ^ N * |iteratedDeriv (2 * N) Real.cos (c * s)|)
        ≤ (1 / Real.sqrt Real.pi) * ((2 * x ^ 2 / σ) ^ N * 1) := by
          gcongr
          exact Real.abs_iteratedDeriv_cos_le_one (2 * N) (c * s)
      _ = (1 / Real.sqrt Real.pi) * (2 * x ^ 2 / σ) ^ N := by ring
  have hpeano := abs_gaussHermiteRemainder_le hN hg_cd hg_int hderiv_bd
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := by positivity
  have h2_ne : (2 : ℝ) ^ N ≠ 0 := pow_ne_zero N two_ne_zero
  have hsimp :
      ((N.factorial : ℝ) * Real.sqrt Real.pi / (2 ^ N * ((2 * N).factorial : ℝ))) *
          ((1 / Real.sqrt Real.pi) * (2 * x ^ 2 / σ) ^ N) =
        ((N.factorial : ℝ) / ((2 * N).factorial : ℝ)) * (x ^ 2 / σ) ^ N := by
    rw [show 2 * x ^ 2 / σ = 2 * (x ^ 2 / σ) by ring, mul_pow, mul_div_mul_comm]
    field_simp [hpi_ne, h2_ne]
  rw [hsimp] at hpeano
  have hN_ne : (N : ℝ) ≠ 0 := by positivity
  have hst' :
      ((N.factorial : ℝ) / ((2 * N).factorial : ℝ)) * (x ^ 2 / σ) ^ N ≤
        Real.sqrt ((2 * (N : ℝ) + 1) / (4 * (N : ℝ))) *
          (x ^ 2 * Real.exp 1 / (4 * (N : ℝ) * σ)) ^ N := by
    refine (mul_le_mul_of_nonneg_right (factorial_div_two_mul_factorial_le hN)
      (pow_nonneg (by positivity) N)).trans_eq ?_
    rw [mul_assoc, ← mul_pow]
    congr 2
    field_simp [hN_ne, hσ.ne']
  exact hpeano.trans hst'

private lemma cexp_hermite_gen_re {σ : ℝ} (hσ : 0 < σ) (x s : ℝ) :
    (Complex.exp (((Real.sqrt 2 * s : ℝ) : ℂ) * (((x / Real.sqrt σ : ℝ) : ℂ) * Complex.I) -
        (((x / Real.sqrt σ : ℝ) : ℂ) * Complex.I) ^ 2 / 2)).re =
      Real.exp (x ^ 2 / (2 * σ)) * Real.cos (Real.sqrt (2 / σ) * s * x) := by
  have harg :
      ((Real.sqrt 2 * s : ℝ) : ℂ) * (((x / Real.sqrt σ : ℝ) : ℂ) * Complex.I) -
          (((x / Real.sqrt σ : ℝ) : ℂ) * Complex.I) ^ 2 / 2 =
        ((x ^ 2 / (2 * σ) : ℝ) : ℂ) +
          ((Real.sqrt (2 / σ) * s * x : ℝ) : ℂ) * Complex.I := by
    have hsq : ((x / Real.sqrt σ : ℝ) : ℂ) ^ 2 = ((x ^ 2 / σ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, div_pow, Real.sq_sqrt hσ.le]
    have hrt : ((Real.sqrt 2 * s : ℝ) : ℂ) * ((x / Real.sqrt σ : ℝ) : ℂ) =
        ((Real.sqrt (2 / σ) * s * x : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.sqrt_div two_pos.le]
      congr 1
      ring
    calc ((Real.sqrt 2 * s : ℝ) : ℂ) * (((x / Real.sqrt σ : ℝ) : ℂ) * Complex.I) -
            (((x / Real.sqrt σ : ℝ) : ℂ) * Complex.I) ^ 2 / 2
        = (((Real.sqrt 2 * s : ℝ) : ℂ) * ((x / Real.sqrt σ : ℝ) : ℂ)) * Complex.I -
            ((x / Real.sqrt σ : ℝ) : ℂ) ^ 2 * Complex.I ^ 2 / 2 := by ring
      _ = ((Real.sqrt (2 / σ) * s * x : ℝ) : ℂ) * Complex.I -
            ((x ^ 2 / σ : ℝ) : ℂ) * (-1) / 2 := by rw [hrt, hsq, Complex.I_sq]
      _ = ((x ^ 2 / (2 * σ) : ℝ) : ℂ) +
            ((Real.sqrt (2 / σ) * s * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_ofReal_mul_I]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.I_re, Complex.I_im]
  ring

private lemma hermite_gen_term_even_re {σ : ℝ} (hσ : 0 < σ) (x s : ℝ) (m : ℕ) :
    (aeval ((Real.sqrt 2 * s : ℝ) : ℂ) (Polynomial.hermite (2 * m)) *
        (((x / Real.sqrt σ : ℝ) : ℂ) * Complex.I) ^ (2 * m) /
        ((2 * m).factorial : ℂ)).re =
      ((-x ^ 2 / (2 * σ)) ^ m / ((2 * m).factorial : ℝ)) *
        (Polynomial.physicistsHermiteR (2 * m)).eval s := by
  have haeval : aeval ((Real.sqrt 2 * s : ℝ) : ℂ) (Polynomial.hermite (2 * m)) =
      (((TauCeti.hermiteℝ (2 * m)).eval (Real.sqrt 2 * s) : ℝ) : ℂ) := by
    rw [TauCeti.eval_hermiteℝ]
    exact aeval_algHom_apply (Complex.ofRealAm.restrictScalars ℤ) (Real.sqrt 2 * s)
      (Polynomial.hermite (2 * m))
  have ht_pow : (((x / Real.sqrt σ : ℝ) : ℂ) * Complex.I) ^ (2 * m) =
      (((-x ^ 2 / σ) ^ m : ℝ) : ℂ) := by
    rw [mul_pow, show Complex.I ^ (2 * m) = (Complex.I ^ 2) ^ m by rw [pow_mul],
      Complex.I_sq, ← Complex.ofReal_pow, pow_mul, div_pow, Real.sq_sqrt hσ.le]
    push_cast
    ring
  rw [haeval, ht_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_div,
    Complex.ofReal_re, eval_physicistsHermiteR_eq_eval_hermiteℝ]
  have h2m : (Real.sqrt 2) ^ (2 * m) = (2 : ℝ) ^ m := by
    rw [pow_mul, Real.sq_sqrt zero_le_two]
  have hdiv2 : (-x ^ 2 / (2 * σ)) ^ m = (-x ^ 2 / σ) ^ m * (2 : ℝ)⁻¹ ^ m := by
    rw [← mul_pow]
    congr 1
    ring
  rw [h2m, hdiv2]
  have hcancel2 : (2 : ℝ)⁻¹ ^ m * (2 : ℝ) ^ m = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
  calc (TauCeti.hermiteℝ (2 * m)).eval (Real.sqrt 2 * s) * (-x ^ 2 / σ) ^ m /
          ((2 * m).factorial : ℝ)
      = (TauCeti.hermiteℝ (2 * m)).eval (Real.sqrt 2 * s) * (-x ^ 2 / σ) ^ m /
          ((2 * m).factorial : ℝ) * ((2 : ℝ)⁻¹ ^ m * (2 : ℝ) ^ m) := by rw [hcancel2, mul_one]
    _ = (-x ^ 2 / σ) ^ m * (2 : ℝ)⁻¹ ^ m / ((2 * m).factorial : ℝ) *
          ((2 : ℝ) ^ m * (TauCeti.hermiteℝ (2 * m)).eval (Real.sqrt 2 * s)) := by ring

private lemma hermite_gen_term_odd_re (σ x s : ℝ) (m : ℕ) :
    (aeval ((Real.sqrt 2 * s : ℝ) : ℂ) (Polynomial.hermite (2 * m + 1)) *
        (((x / Real.sqrt σ : ℝ) : ℂ) * Complex.I) ^ (2 * m + 1) /
        ((2 * m + 1).factorial : ℂ)).re = 0 := by
  have haeval : aeval ((Real.sqrt 2 * s : ℝ) : ℂ) (Polynomial.hermite (2 * m + 1)) =
      (((TauCeti.hermiteℝ (2 * m + 1)).eval (Real.sqrt 2 * s) : ℝ) : ℂ) := by
    rw [TauCeti.eval_hermiteℝ]
    exact aeval_algHom_apply (Complex.ofRealAm.restrictScalars ℤ) (Real.sqrt 2 * s)
      (Polynomial.hermite (2 * m + 1))
  have ht_pow : (((x / Real.sqrt σ : ℝ) : ℂ) * Complex.I) ^ (2 * m + 1) =
      (((x / Real.sqrt σ) ^ (2 * m + 1) * (-1 : ℝ) ^ m : ℝ) : ℂ) * Complex.I := by
    rw [mul_pow, pow_succ Complex.I,
      show Complex.I ^ (2 * m) = (Complex.I ^ 2) ^ m by rw [pow_mul],
      Complex.I_sq, ← Complex.ofReal_pow]
    push_cast
    ring
  rw [haeval, ht_pow, ← Complex.ofReal_natCast]
  simp only [Complex.div_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma hasSum_cos_eq_hermite_series {σ : ℝ} (hσ : 0 < σ) (x s : ℝ) :
    HasSum
      (fun m : ℕ ↦
        (Real.exp (-x ^ 2 / (2 * σ)) / Real.sqrt Real.pi) *
          ((-x ^ 2 / (2 * σ)) ^ m / ((2 * m).factorial : ℝ)) *
          (Polynomial.physicistsHermiteR (2 * m)).eval s)
      ((1 / Real.sqrt Real.pi) * Real.cos (Real.sqrt (2 / σ) * s * x)) := by
  let term : ℕ → ℝ := fun k ↦
    (aeval ((Real.sqrt 2 * s : ℝ) : ℂ) (Polynomial.hermite k) *
      (((x / Real.sqrt σ : ℝ) : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)).re
  have hgen : HasSum term (Real.exp (x ^ 2 / (2 * σ)) * Real.cos (Real.sqrt (2 / σ) * s * x)) := by
    rw [← cexp_hermite_gen_re hσ x s]
    exact Complex.reCLM.hasSum
      (Polynomial.hasSum_hermite_generating_function
        ((Real.sqrt 2 * s : ℝ) : ℂ) (((x / Real.sqrt σ : ℝ) : ℂ) * Complex.I))
  have hodd_sum : HasSum (fun m : ℕ ↦ term (2 * m + 1)) 0 := by
    simpa only [term, hermite_gen_term_odd_re σ x s] using
      (hasSum_zero : HasSum (fun _ : ℕ ↦ (0 : ℝ)) 0)
  have heven_summable : Summable (fun m : ℕ ↦ term (2 * m)) :=
    hgen.summable.comp_injective fun a b h ↦ by omega
  have heven_odd : HasSum (fun m : ℕ ↦ term (2 * m))
      (Real.exp (x ^ 2 / (2 * σ)) * Real.cos (Real.sqrt (2 / σ) * s * x)) := by
    have hcomb := heven_summable.hasSum.even_add_odd hodd_sum
    rw [add_zero] at hcomb
    exact (hcomb.unique hgen) ▸ heven_summable.hasSum
  have hsplit : HasSum
      (fun m : ℕ ↦
        ((-x ^ 2 / (2 * σ)) ^ m / ((2 * m).factorial : ℝ)) *
          (Polynomial.physicistsHermiteR (2 * m)).eval s)
      (Real.exp (x ^ 2 / (2 * σ)) * Real.cos (Real.sqrt (2 / σ) * s * x)) :=
    heven_odd.congr_fun fun m ↦ (hermite_gen_term_even_re hσ x s m).symm
  have hscale := hsplit.mul_left (Real.exp (-x ^ 2 / (2 * σ)) / Real.sqrt Real.pi)
  have hlim :
      (Real.exp (-x ^ 2 / (2 * σ)) / Real.sqrt Real.pi) *
          (Real.exp (x ^ 2 / (2 * σ)) * Real.cos (Real.sqrt (2 / σ) * s * x)) =
        (1 / Real.sqrt Real.pi) * Real.cos (Real.sqrt (2 / σ) * s * x) := by
    rw [← mul_assoc, div_mul_eq_mul_div, mul_comm (Real.exp (-x ^ 2 / (2 * σ))), mul_assoc,
      ← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero]
  rw [hlim] at hscale
  exact hscale.congr_fun fun m ↦ by ring

/-- **Hermite polynomial series representation of the Gauss–Hermite cosine remainder**:
for `1 ≤ N`, `0 < σ`, and `x : ℝ`,
`R_N^{(H)}(g_x) = (-exp (-x ^ 2 / (2 * σ)) / √π) * (-x ^ 2 / (2 * σ)) ^ N * ∑' n, ...`. -/
theorem gaussHermiteRemainder_cos_eq_tsum {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    gaussHermiteRemainder N
        (fun u ↦ (1 / Real.sqrt Real.pi) * Real.cos (Real.sqrt (2 / σ) * u * x)) =
      (-Real.exp (-x ^ 2 / (2 * σ)) / Real.sqrt Real.pi) * (-x ^ 2 / (2 * σ)) ^ N *
        ∑' n : ℕ, (1 / (((2 * n + 2 * N).factorial : ℝ))) * (-x ^ 2 / (2 * σ)) ^ n *
          ∑ k : Fin N, hermiteWeight N k *
            (Polynomial.physicistsHermiteR (2 * n + 2 * N)).eval (hermiteNode N k) := by
  let f : ℕ → ℝ := fun m ↦
    (Real.exp (-x ^ 2 / (2 * σ)) / Real.sqrt Real.pi) *
      ((-x ^ 2 / (2 * σ)) ^ m / ((2 * m).factorial : ℝ)) *
      ∑ k : Fin N, hermiteWeight N k *
        (Polynomial.physicistsHermiteR (2 * m)).eval (hermiteNode N k)
  let S : ℝ := ∑ k : Fin N, hermiteWeight N k *
    ((1 / Real.sqrt Real.pi) * Real.cos (Real.sqrt (2 / σ) * hermiteNode N k * x))
  have hquad_hasSum : HasSum f S := by
    have hsum := hasSum_sum fun k (_ : k ∈ Finset.univ) ↦
      (hasSum_cos_eq_hermite_series hσ x (hermiteNode N k)).mul_left (hermiteWeight N k)
    refine hsum.congr_fun fun m ↦ ?_
    dsimp only [f]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hquad_hasSum' :
      HasSum f ((S - ∑ m ∈ Finset.range N, f m) + ∑ m ∈ Finset.range N, f m) := by
    simpa only [sub_add_cancel] using hquad_hasSum
  have hshift := (hasSum_nat_add_iff N).mpr hquad_hasSum'
  have hinit : (∑ m ∈ Finset.range N, f m) = Real.exp (-x ^ 2 / (2 * σ)) := by
    rw [Finset.sum_eq_single 0]
    · have hpi_ne : Real.sqrt Real.pi ≠ 0 := by positivity
      dsimp only [f]
      simp only [pow_zero, Nat.mul_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
        Polynomial.physicistsHermiteR_zero, Polynomial.eval_one]
      rw [sum_hermiteWeight_eq_sqrt_pi hN]
      field_simp [hpi_ne]
    · intro m hm hm0
      rw [Finset.mem_range] at hm
      dsimp only [f]
      have hdeg : (Polynomial.physicistsHermiteR (2 * m)).natDegree ≤ 2 * N - 1 := by
        rw [Polynomial.natDegree_physicistsHermiteR]
        omega
      rw [← integral_poly_mul_exp_neg_sq_eq_sum_hermiteWeight hN hdeg]
      have horth :
          (∫ s : ℝ, (Polynomial.physicistsHermiteR (2 * m)).eval s * Real.exp (-s ^ 2)) = 0 := by
        have hfn :
            (fun s : ℝ ↦ (Polynomial.physicistsHermiteR (2 * m)).eval s * Real.exp (-s ^ 2)) =
            fun s : ℝ ↦ (Polynomial.physicistsHermiteR (2 * m)).eval s *
              (Polynomial.physicistsHermiteR 0).eval s * Real.exp (-s ^ 2) := by
          ext s; simp
        rw [hfn, Polynomial.integral_physicistsHermiteR_mul_exp_neg_sq (2 * m) 0,
          ite_eq_right (by omega)]
      rw [horth, mul_zero]
    · intro h0
      exfalso
      exact h0 (Finset.mem_range.mpr (by omega))
  rw [hinit] at hshift
  rw [gaussHermiteRemainder_def]
  have hint_eq :
      (∫ u : ℝ, ((1 / Real.sqrt Real.pi) * Real.cos (Real.sqrt (2 / σ) * u * x)) *
        Real.exp (-u ^ 2)) = Real.exp (-x ^ 2 / (2 * σ)) := by
    rw [exp_neg_sq_div_two_sigma_eq_hermiteCosSum_add_remainder N hσ x,
      gaussHermiteRemainder_def, hermiteCosSum_def]
    have hsum :
        (∑ k : Fin N, (hermiteWeight N k / Real.sqrt Real.pi) *
          Real.cos (Real.sqrt (2 / σ) * hermiteNode N k * x)) = S :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum]
    ring
  have hneg_rhs :
      (-Real.exp (-x ^ 2 / (2 * σ)) / Real.sqrt Real.pi) * (-x ^ 2 / (2 * σ)) ^ N *
        ∑' n : ℕ, (1 / (((2 * n + 2 * N).factorial : ℝ))) * (-x ^ 2 / (2 * σ)) ^ n *
          ∑ k : Fin N, hermiteWeight N k *
            (Polynomial.physicistsHermiteR (2 * n + 2 * N)).eval (hermiteNode N k) =
      -((Real.exp (-x ^ 2 / (2 * σ)) / Real.sqrt Real.pi) * (-x ^ 2 / (2 * σ)) ^ N *
        ∑' n : ℕ, (1 / (((2 * n + 2 * N).factorial : ℝ))) * (-x ^ 2 / (2 * σ)) ^ n *
          ∑ k : Fin N, hermiteWeight N k *
            (Polynomial.physicistsHermiteR (2 * n + 2 * N)).eval (hermiteNode N k)) := by
    ring
  have htsum :
      (Real.exp (-x ^ 2 / (2 * σ)) / Real.sqrt Real.pi) * (-x ^ 2 / (2 * σ)) ^ N *
        ∑' n : ℕ, (1 / (((2 * n + 2 * N).factorial : ℝ))) * (-x ^ 2 / (2 * σ)) ^ n *
          ∑ k : Fin N, hermiteWeight N k *
            (Polynomial.physicistsHermiteR (2 * n + 2 * N)).eval (hermiteNode N k) =
      ∑' n : ℕ, f (n + N) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    dsimp only [f]
    have h2n : 2 * (n + N) = 2 * n + 2 * N := by omega
    rw [h2n, pow_add]
    ring
  rw [hint_eq, ← neg_sub, ← hshift.tsum_eq, hneg_rhs, neg_inj, htsum]

/-- The interval breakpoint `b_j := (2 * j / ρ) * √(N * σ / e)` for piecewise Gaussian
approximation (`b_0 = 0`). -/
@[expose] def gaussGridNode (N : ℕ) (ρ σ : ℝ) (j : ℕ) : ℝ :=
  (2 * (j : ℝ) / ρ) * Real.sqrt ((N : ℝ) * σ / Real.exp 1)

/-- Definitional expansion of `gaussGridNode`. -/
theorem gaussGridNode_def (N : ℕ) (ρ σ : ℝ) (j : ℕ) :
    gaussGridNode N ρ σ j = (2 * (j : ℝ) / ρ) * Real.sqrt ((N : ℝ) * σ / Real.exp 1) :=
  rfl

/-- The zeroth grid node `gaussGridNode N ρ σ 0` vanishes. -/
@[simp]
theorem gaussGridNode_zero (N : ℕ) (ρ σ : ℝ) : gaussGridNode N ρ σ 0 = 0 := by
  simp [gaussGridNode_def]

/-- Each grid node `gaussGridNode N ρ σ j` is `j * gaussGridNode N ρ σ 1`. -/
theorem gaussGridNode_eq_mul_one (N : ℕ) (ρ σ : ℝ) (j : ℕ) :
    gaussGridNode N ρ σ j = (j : ℝ) * gaussGridNode N ρ σ 1 := by
  simp only [gaussGridNode_def, Nat.cast_one]
  ring

/-- Consecutive grid nodes differ by `gaussGridNode N ρ σ 1`. -/
theorem gaussGridNode_succ_sub (N : ℕ) (ρ σ : ℝ) (j : ℕ) :
    gaussGridNode N ρ σ (j + 1) - gaussGridNode N ρ σ j = gaussGridNode N ρ σ 1 := by
  rw [gaussGridNode_eq_mul_one N ρ σ (j + 1), gaussGridNode_eq_mul_one N ρ σ j, Nat.cast_add_one]
  ring

/-- The shifted `(N / 2)`-term Gauss–Hermite cosine sum with breakpoint shift `b_j` approximating
`exp (-x ^ 2 / (2 * σ))`:
`(2 / √π) * exp (b_j ^ 2 / (2 * σ) - b_j * |x| / σ) *
  ∑ k : Fin (N / 2), w_{N, N/2 + k}^{(H)} * cos (√(2 / σ) * t_{N, N/2 + k}^{(H)} * (|x| - b_j))`. -/
@[expose] def gaussianShiftedExpSum (N : ℕ) (σ b_j x : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * Real.exp (b_j ^ 2 / (2 * σ) - b_j * |x| / σ) *
    ∑ k : Fin (N / 2),
      hermiteWeight N ⟨N / 2 + k.val, by omega⟩ *
        Real.cos (Real.sqrt (2 / σ) *
          hermiteNode N ⟨N / 2 + k.val, by omega⟩ * (|x| - b_j))

/-- Definitional expansion of `gaussianShiftedExpSum`. -/
theorem gaussianShiftedExpSum_def (N : ℕ) (σ b_j x : ℝ) :
    gaussianShiftedExpSum N σ b_j x =
      (2 / Real.sqrt Real.pi) * Real.exp (b_j ^ 2 / (2 * σ) - b_j * |x| / σ) *
        ∑ k : Fin (N / 2),
          hermiteWeight N ⟨N / 2 + k.val, by omega⟩ *
            Real.cos (Real.sqrt (2 / σ) *
              hermiteNode N ⟨N / 2 + k.val, by omega⟩ * (|x| - b_j)) :=
  rfl

/-- For even `N`, `gaussianShiftedExpSum N σ b_j x` equals
`exp (b_j ^ 2 / (2 * σ) - b_j * |x| / σ) * hermiteCosSum N σ (|x| - b_j)`. -/
theorem gaussianShiftedExpSum_eq_exp_mul_hermiteCosSum {N : ℕ} (hNeven : Even N)
    (σ b_j x : ℝ) :
    gaussianShiftedExpSum N σ b_j x =
      Real.exp (b_j ^ 2 / (2 * σ) - b_j * |x| / σ) * hermiteCosSum N σ (|x| - b_j) := by
  obtain ⟨M, rfl⟩ := hNeven
  rw [show M + M = 2 * M by omega, hermiteCosSum_two_mul_eq_half, gaussianShiftedExpSum_def]
  let e : Fin ((2 * M) / 2) ≃ Fin M := finCongr (by omega)
  have hsum :
      (∑ k : Fin ((2 * M) / 2),
        hermiteWeight (2 * M) ⟨(2 * M) / 2 + k.val, by omega⟩ *
          Real.cos (Real.sqrt (2 / σ) *
            hermiteNode (2 * M) ⟨(2 * M) / 2 + k.val, by omega⟩ * (|x| - b_j))) =
      ∑ k : Fin M,
        hermiteWeight (2 * M) (Fin.cast (by omega) (Fin.natAdd M k)) *
          Real.cos (Real.sqrt (2 / σ) *
            hermiteNode (2 * M) (Fin.cast (by omega) (Fin.natAdd M k)) * (|x| - b_j)) := by
    refine Finset.sum_equiv e (by simp) fun k _ ↦ ?_
    have hidx : (⟨(2 * M) / 2 + k.val, by omega⟩ : Fin (2 * M)) =
        Fin.cast (by omega) (Fin.natAdd M (e k)) := by
      ext
      change (2 * M) / 2 + k.val = M + k.val
      omega
    rw [hidx]
  rw [hsum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- The interval-adapted `(N / 2)`-term Gauss–Hermite exponential sum on `[b_j, b_{j+1}]`,
defined as `gaussianShiftedExpSum N σ (gaussGridNode N ρ σ j) x`. -/
@[expose] def gaussianExpSum (N : ℕ) (ρ σ : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  gaussianShiftedExpSum N σ (gaussGridNode N ρ σ j) x

/-- Definitional expansion of `gaussianExpSum`. -/
theorem gaussianExpSum_def (N : ℕ) (ρ σ : ℝ) (j : ℕ) (x : ℝ) :
    gaussianExpSum N ρ σ j x = gaussianShiftedExpSum N σ (gaussGridNode N ρ σ j) x :=
  rfl

/-- **Error estimate for shifted Gauss–Hermite exponential sum approximation on arbitrary step
`0 ≤ b ≤ b_1`**: for `2 ≤ N` even, `0 < ρ`, `0 < σ`, `0 ≤ b ≤ gaussGridNode N ρ σ 1`, and
`|x| ∈ [j * b, (j + 1) * b]`, both the local `(|x| - j * b)^(2N)` bound and the uniform
`exp (-(j * b)^2 / (2 * σ)) * ρ^(-2N)` bound hold. -/
theorem abs_gaussian_sub_shiftedExpSum_le {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {ρ : ℝ} (hρ : 0 < ρ) {σ : ℝ} (hσ : 0 < σ) (j : ℕ)
    {b x : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ gaussGridNode N ρ σ 1)
    (hx : |x| ∈ Set.Icc ((j : ℝ) * b) (((j + 1 : ℕ) : ℝ) * b)) :
    |Real.exp (-x ^ 2 / (2 * σ)) - gaussianShiftedExpSum N σ ((j : ℝ) * b) x| ≤
        Real.sqrt ((2 * (N : ℝ) + 1) / (4 * (N : ℝ))) *
          ((|x| - (j : ℝ) * b) ^ 2 * Real.exp 1 / (4 * (N : ℝ) * σ)) ^ N *
          Real.exp (-((j : ℝ) * b) * (2 * |x| - (j : ℝ) * b) / (2 * σ)) ∧
      Real.sqrt ((2 * (N : ℝ) + 1) / (4 * (N : ℝ))) *
          ((|x| - (j : ℝ) * b) ^ 2 * Real.exp 1 / (4 * (N : ℝ) * σ)) ^ N *
          Real.exp (-((j : ℝ) * b) * (2 * |x| - (j : ℝ) * b) / (2 * σ)) ≤
        Real.sqrt ((2 * (N : ℝ) + 1) / (4 * (N : ℝ))) *
          Real.exp (-((j : ℝ) * b) ^ 2 / (2 * σ)) * ρ⁻¹ ^ (2 * N) := by
  set bj : ℝ := (j : ℝ) * b
  set x' : ℝ := |x| - bj
  have hx'_nn : 0 ≤ x' := sub_nonneg.mpr hx.1
  have hx'_le_b : x' ≤ b := by
    have h1 := hx.2
    rw [Nat.cast_add_one] at h1
    dsimp only [x', bj]
    linarith
  have hfac_eq :
      Real.exp (-x ^ 2 / (2 * σ)) =
        Real.exp (-bj * (2 * |x| - bj) / (2 * σ)) * Real.exp (-x' ^ 2 / (2 * σ)) := by
    rw [← Real.exp_add]
    congr 1
    dsimp only [x']
    rw [← sq_abs x]
    field_simp [hσ.ne']
    ring
  have hexp_shift :
      bj ^ 2 / (2 * σ) - bj * |x| / σ = -bj * (2 * |x| - bj) / (2 * σ) := by
    field_simp [hσ.ne']
    ring
  rw [hfac_eq, gaussianShiftedExpSum_eq_exp_mul_hermiteCosSum hNeven, hexp_shift,
    exp_neg_sq_div_two_sigma_eq_hermiteCosSum_add_remainder N hσ x', mul_add, add_sub_cancel_left,
    abs_mul, abs_of_pos (Real.exp_pos _)]
  have hrem := abs_gaussHermiteRemainder_cos_le (by omega : 1 ≤ N) hσ x'
  have h1 :
      Real.exp (-bj * (2 * |x| - bj) / (2 * σ)) *
          |gaussHermiteRemainder N
            (fun u ↦ (1 / Real.sqrt Real.pi) * Real.cos (Real.sqrt (2 / σ) * u * x'))| ≤
        Real.sqrt ((2 * (N : ℝ) + 1) / (4 * (N : ℝ))) *
          (x' ^ 2 * Real.exp 1 / (4 * (N : ℝ) * σ)) ^ N *
          Real.exp (-bj * (2 * |x| - bj) / (2 * σ)) := by
    refine (mul_le_mul_of_nonneg_left hrem (Real.exp_pos _).le).trans_eq ?_
    ring
  refine ⟨h1, ?_⟩
  have hx'_le_b1 : x' ≤ gaussGridNode N ρ σ 1 := hx'_le_b.trans hb1
  have hpow_le :
      (x' ^ 2 * Real.exp 1 / (4 * (N : ℝ) * σ)) ^ N ≤ ρ⁻¹ ^ (2 * N) := by
    have hbase : x' ^ 2 * Real.exp 1 / (4 * (N : ℝ) * σ) ≤ ρ⁻¹ ^ 2 := by
      have hsq : x' ^ 2 ≤ (gaussGridNode N ρ σ 1) ^ 2 := by nlinarith
      have hb1_sq : (gaussGridNode N ρ σ 1) ^ 2 =
          4 * (N : ℝ) * σ / (Real.exp 1 * ρ ^ 2) := by
        rw [gaussGridNode_def, Nat.cast_one, mul_pow, Real.sq_sqrt (by positivity)]
        field_simp [hρ.ne', Real.exp_ne_zero]
        ring
      calc x' ^ 2 * Real.exp 1 / (4 * (N : ℝ) * σ)
          ≤ (gaussGridNode N ρ σ 1) ^ 2 * Real.exp 1 / (4 * (N : ℝ) * σ) := by gcongr
        _ = (4 * (N : ℝ) * σ / (Real.exp 1 * ρ ^ 2)) * Real.exp 1 / (4 * (N : ℝ) * σ) := by
            rw [hb1_sq]
        _ = ρ⁻¹ ^ 2 := by
            have hN_ne : (N : ℝ) ≠ 0 := by positivity
            field_simp [hN_ne, hσ.ne', Real.exp_ne_zero, hρ.ne']
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hbase N
  have hexp_le :
      Real.exp (-bj * (2 * |x| - bj) / (2 * σ)) ≤ Real.exp (-bj ^ 2 / (2 * σ)) := by
    apply Real.exp_le_exp.mpr
    have hbj_nn : 0 ≤ bj := mul_nonneg (Nat.cast_nonneg j) hb0
    have h2x : bj ≤ 2 * |x| - bj := by linarith [hx.1]
    have hmul : bj ^ 2 ≤ bj * (2 * |x| - bj) := by nlinarith
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  calc Real.sqrt ((2 * (N : ℝ) + 1) / (4 * (N : ℝ))) *
          (x' ^ 2 * Real.exp 1 / (4 * (N : ℝ) * σ)) ^ N *
          Real.exp (-bj * (2 * |x| - bj) / (2 * σ))
      ≤ Real.sqrt ((2 * (N : ℝ) + 1) / (4 * (N : ℝ))) *
          ρ⁻¹ ^ (2 * N) * Real.exp (-bj ^ 2 / (2 * σ)) := by
        gcongr
    _ = Real.sqrt ((2 * (N : ℝ) + 1) / (4 * (N : ℝ))) *
          Real.exp (-bj ^ 2 / (2 * σ)) * ρ⁻¹ ^ (2 * N) := by ring

/-- **Piecewise exponential sum error estimate for `exp (-x ^ 2 / (2 * σ))`**:
for `2 ≤ N` even, `0 < ρ`, `0 < σ`, `j : ℕ`, and `|x| ∈ [b_j, b_{j+1}]`,
`|exp (-x ^ 2 / (2 * σ)) - gaussianExpSum N ρ σ j x|` satisfies both the sharp local bound and
the uniform bound `√((2N + 1) / (4N)) * exp (-b_j ^ 2 / (2 * σ)) * ρ ^ (-2N)`. -/
theorem abs_gaussian_sub_gaussianExpSum_le {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {ρ : ℝ} (hρ : 0 < ρ) {σ : ℝ} (hσ : 0 < σ) (j : ℕ) {x : ℝ}
    (hx : |x| ∈ Set.Icc (gaussGridNode N ρ σ j) (gaussGridNode N ρ σ (j + 1))) :
    |Real.exp (-x ^ 2 / (2 * σ)) - gaussianExpSum N ρ σ j x| ≤
        Real.sqrt ((2 * (N : ℝ) + 1) / (4 * (N : ℝ))) *
          ((|x| - gaussGridNode N ρ σ j) ^ 2 * Real.exp 1 / (4 * (N : ℝ) * σ)) ^ N *
          Real.exp (-gaussGridNode N ρ σ j * (2 * |x| - gaussGridNode N ρ σ j) / (2 * σ)) ∧
      Real.sqrt ((2 * (N : ℝ) + 1) / (4 * (N : ℝ))) *
          ((|x| - gaussGridNode N ρ σ j) ^ 2 * Real.exp 1 / (4 * (N : ℝ) * σ)) ^ N *
          Real.exp (-gaussGridNode N ρ σ j * (2 * |x| - gaussGridNode N ρ σ j) / (2 * σ)) ≤
        Real.sqrt ((2 * (N : ℝ) + 1) / (4 * (N : ℝ))) *
          Real.exp (-gaussGridNode N ρ σ j ^ 2 / (2 * σ)) * ρ⁻¹ ^ (2 * N) := by
  have hb0 : 0 ≤ gaussGridNode N ρ σ 1 := by
    rw [gaussGridNode_def]
    positivity
  have hx' : |x| ∈ Set.Icc ((j : ℝ) * gaussGridNode N ρ σ 1)
      (((j + 1 : ℕ) : ℝ) * gaussGridNode N ρ σ 1) := by
    simpa only [← gaussGridNode_eq_mul_one] using hx
  simpa only [gaussianExpSum_def, ← gaussGridNode_eq_mul_one] using
    abs_gaussian_sub_shiftedExpSum_le hN hNeven hρ hσ j hb0 le_rfl hx'

/-- **Interval-rescaled representation of `gaussianExpSum`**:
writing `x̃ := (|x| - b_j) / (b_{j+1} - b_j)` for `1 ≤ N`, `0 < ρ`, and `0 < σ`,
`gaussianExpSum N ρ σ j x` uses the shared `j`-independent frequencies and weights up to an
interval-dependent scalar prefactor. -/
theorem gaussianExpSum_eq_scaled {N : ℕ} (hN : 1 ≤ N) {ρ : ℝ} (hρ : 0 < ρ)
    {σ : ℝ} (hσ : 0 < σ) (j : ℕ) (x : ℝ) :
    let xTilde := (|x| - gaussGridNode N ρ σ j) /
      (gaussGridNode N ρ σ (j + 1) - gaussGridNode N ρ σ j)
    gaussianExpSum N ρ σ j x =
      (2 * Real.exp (-gaussGridNode N ρ σ j / (2 * σ) *
          (gaussGridNode N ρ σ j + 2 * gaussGridNode N ρ σ 1 * xTilde)) / Real.sqrt Real.pi) *
        ∑ k : Fin (N / 2),
          hermiteWeight N ⟨N / 2 + k.val, by omega⟩ *
            Real.cos (Real.sqrt (2 / σ) *
              hermiteNode N ⟨N / 2 + k.val, by omega⟩ * (gaussGridNode N ρ σ 1 * xTilde)) := by
  intro xTilde
  have hb1_ne : gaussGridNode N ρ σ 1 ≠ 0 := by
    rw [gaussGridNode_def]
    positivity
  have hdx : |x| - gaussGridNode N ρ σ j = gaussGridNode N ρ σ 1 * xTilde := by
    dsimp only [xTilde]
    rw [gaussGridNode_succ_sub]
    field_simp [hb1_ne]
  rw [gaussianExpSum_def, gaussianShiftedExpSum_def, hdx]
  have hexp :
      gaussGridNode N ρ σ j ^ 2 / (2 * σ) -
          gaussGridNode N ρ σ j * (gaussGridNode N ρ σ j + gaussGridNode N ρ σ 1 * xTilde) / σ =
        -gaussGridNode N ρ σ j / (2 * σ) *
          (gaussGridNode N ρ σ j + 2 * gaussGridNode N ρ σ 1 * xTilde) := by
    field_simp [hσ.ne']
    ring
  have habs_x : |x| = gaussGridNode N ρ σ j + gaussGridNode N ρ σ 1 * xTilde := by linarith
  rw [habs_x, hexp]
  ring

/-- **Interval-independence of the relative error**:
in terms of the normalized coordinate `x̃ := (|x| - b_j) / (b_{j+1} - b_j)`, the relative error
`(exp (-x ^ 2 / (2 * σ)) - gaussianExpSum N ρ σ j x) / exp (-x ^ 2 / (2 * σ))` does not depend on
the interval index `j`. -/
theorem relError_gaussian_eq_scaled {N : ℕ} (hN : 1 ≤ N) {ρ : ℝ} (hρ : 0 < ρ)
    {σ : ℝ} (hσ : 0 < σ) (j : ℕ) (x : ℝ) :
    let xTilde := (|x| - gaussGridNode N ρ σ j) /
      (gaussGridNode N ρ σ (j + 1) - gaussGridNode N ρ σ j)
    (Real.exp (-x ^ 2 / (2 * σ)) - gaussianExpSum N ρ σ j x) / Real.exp (-x ^ 2 / (2 * σ)) =
      1 - (2 / Real.sqrt Real.pi) *
        Real.exp (2 * (N : ℝ) * xTilde ^ 2 / (Real.exp 1 * ρ ^ 2)) *
        ∑ k : Fin (N / 2),
          hermiteWeight N ⟨N / 2 + k.val, by omega⟩ *
            Real.cos (Real.sqrt (2 / σ) *
              hermiteNode N ⟨N / 2 + k.val, by omega⟩ * (gaussGridNode N ρ σ 1 * xTilde)) := by
  intro xTilde
  have hb1_ne : gaussGridNode N ρ σ 1 ≠ 0 := by
    rw [gaussGridNode_def]
    positivity
  have hdx : |x| - gaussGridNode N ρ σ j = gaussGridNode N ρ σ 1 * xTilde := by
    dsimp only [xTilde]
    rw [gaussGridNode_succ_sub]
    field_simp [hb1_ne]
  have hexp_ne : Real.exp (-x ^ 2 / (2 * σ)) ≠ 0 := Real.exp_ne_zero _
  rw [sub_div, div_self hexp_ne, gaussianExpSum_eq_scaled hN hρ hσ j x]
  have hquad :
      -gaussGridNode N ρ σ j / (2 * σ) *
          (gaussGridNode N ρ σ j + 2 * gaussGridNode N ρ σ 1 * xTilde) -
        (-x ^ 2 / (2 * σ)) =
      2 * (N : ℝ) * xTilde ^ 2 / (Real.exp 1 * ρ ^ 2) := by
    have hsq_abs : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    have habs_x : |x| = gaussGridNode N ρ σ j + gaussGridNode N ρ σ 1 * xTilde := by linarith
    have hb1_sq : (gaussGridNode N ρ σ 1) ^ 2 / (2 * σ) =
        2 * (N : ℝ) / (Real.exp 1 * ρ ^ 2) := by
      rw [gaussGridNode_def, Nat.cast_one, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hρ.ne', Real.exp_ne_zero, hσ.ne']
    calc -gaussGridNode N ρ σ j / (2 * σ) *
            (gaussGridNode N ρ σ j + 2 * gaussGridNode N ρ σ 1 * xTilde) -
          (-x ^ 2 / (2 * σ))
        = (gaussGridNode N ρ σ 1 * xTilde) ^ 2 / (2 * σ) := by
          rw [hsq_abs, habs_x]
          field_simp [hσ.ne']
          ring
      _ = ((gaussGridNode N ρ σ 1) ^ 2 / (2 * σ)) * xTilde ^ 2 := by ring
      _ = 2 * (N : ℝ) * xTilde ^ 2 / (Real.exp 1 * ρ ^ 2) := by
          rw [hb1_sq]
          ring
  have hprod :
      Real.exp (-gaussGridNode N ρ σ j / (2 * σ) *
          (gaussGridNode N ρ σ j + 2 * gaussGridNode N ρ σ 1 * xTilde)) /
        Real.exp (-x ^ 2 / (2 * σ)) =
      Real.exp (2 * (N : ℝ) * xTilde ^ 2 / (Real.exp 1 * ρ ^ 2)) := by
    rw [← Real.exp_sub, hquad]
  calc 1 - (2 * Real.exp (-gaussGridNode N ρ σ j / (2 * σ) *
          (gaussGridNode N ρ σ j + 2 * gaussGridNode N ρ σ 1 * xTilde)) / Real.sqrt Real.pi) *
        (∑ k : Fin (N / 2),
          hermiteWeight N ⟨N / 2 + k.val, by omega⟩ *
            Real.cos (Real.sqrt (2 / σ) *
              hermiteNode N ⟨N / 2 + k.val, by omega⟩ * (gaussGridNode N ρ σ 1 * xTilde))) /
        Real.exp (-x ^ 2 / (2 * σ))
      = 1 - (2 / Real.sqrt Real.pi) *
          (Real.exp (-gaussGridNode N ρ σ j / (2 * σ) *
            (gaussGridNode N ρ σ j + 2 * gaussGridNode N ρ σ 1 * xTilde)) /
            Real.exp (-x ^ 2 / (2 * σ))) *
          ∑ k : Fin (N / 2),
            hermiteWeight N ⟨N / 2 + k.val, by omega⟩ *
              Real.cos (Real.sqrt (2 / σ) *
                hermiteNode N ⟨N / 2 + k.val, by omega⟩ * (gaussGridNode N ρ σ 1 * xTilde)) := by
          ring
    _ = 1 - (2 / Real.sqrt Real.pi) *
          Real.exp (2 * (N : ℝ) * xTilde ^ 2 / (Real.exp 1 * ρ ^ 2)) *
          ∑ k : Fin (N / 2),
            hermiteWeight N ⟨N / 2 + k.val, by omega⟩ *
              Real.cos (Real.sqrt (2 / σ) *
                hermiteNode N ⟨N / 2 + k.val, by omega⟩ * (gaussGridNode N ρ σ 1 * xTilde)) := by
          rw [hprod]

/-- **Uniform relative error bound across all intervals**:
for `2 ≤ N` even, `0 < ρ`, `0 < σ`, `j : ℕ`, and `|x| ∈ [b_j, b_{j+1}]`,
`|(exp (-x ^ 2 / (2 * σ)) - gaussianExpSum N ρ σ j x) / exp (-x ^ 2 / (2 * σ))| ≤
  √((2N + 1) / (4N)) * exp (b_1 ^ 2 / (2 * σ)) * ρ ^ (-2N)`. -/
theorem abs_relError_gaussian_le {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {ρ : ℝ} (hρ : 0 < ρ) {σ : ℝ} (hσ : 0 < σ) (j : ℕ) {x : ℝ}
    (hx : |x| ∈ Set.Icc (gaussGridNode N ρ σ j) (gaussGridNode N ρ σ (j + 1))) :
    |(Real.exp (-x ^ 2 / (2 * σ)) - gaussianExpSum N ρ σ j x) /
        Real.exp (-x ^ 2 / (2 * σ))| ≤
      Real.sqrt ((2 * (N : ℝ) + 1) / (4 * (N : ℝ))) *
        Real.exp (gaussGridNode N ρ σ 1 ^ 2 / (2 * σ)) * ρ⁻¹ ^ (2 * N) := by
  have herr := (abs_gaussian_sub_gaussianExpSum_le hN hNeven hρ hσ j hx).1
  rw [abs_div, abs_of_pos (Real.exp_pos _), div_le_iff₀ (Real.exp_pos _)]
  have hdx_nn : 0 ≤ |x| - gaussGridNode N ρ σ j := sub_nonneg.mpr hx.1
  have hdx_le : |x| - gaussGridNode N ρ σ j ≤ gaussGridNode N ρ σ 1 := by
    have h2 := hx.2
    rw [gaussGridNode_eq_mul_one N ρ σ (j + 1), Nat.cast_add_one] at h2
    rw [gaussGridNode_eq_mul_one N ρ σ j]
    linarith
  have hpow_le :
      ((|x| - gaussGridNode N ρ σ j) ^ 2 * Real.exp 1 / (4 * (N : ℝ) * σ)) ^ N ≤
        ρ⁻¹ ^ (2 * N) := by
    have hbase :
        (|x| - gaussGridNode N ρ σ j) ^ 2 * Real.exp 1 / (4 * (N : ℝ) * σ) ≤ ρ⁻¹ ^ 2 := by
      have hsq : (|x| - gaussGridNode N ρ σ j) ^ 2 ≤ (gaussGridNode N ρ σ 1) ^ 2 := by nlinarith
      have hb1_sq : (gaussGridNode N ρ σ 1) ^ 2 =
          4 * (N : ℝ) * σ / (Real.exp 1 * ρ ^ 2) := by
        rw [gaussGridNode_def, Nat.cast_one, mul_pow, Real.sq_sqrt (by positivity)]
        field_simp [hρ.ne', Real.exp_ne_zero]
        ring
      calc (|x| - gaussGridNode N ρ σ j) ^ 2 * Real.exp 1 / (4 * (N : ℝ) * σ)
          ≤ (gaussGridNode N ρ σ 1) ^ 2 * Real.exp 1 / (4 * (N : ℝ) * σ) := by gcongr
        _ = (4 * (N : ℝ) * σ / (Real.exp 1 * ρ ^ 2)) * Real.exp 1 / (4 * (N : ℝ) * σ) := by
            rw [hb1_sq]
        _ = ρ⁻¹ ^ 2 := by
            have hN_ne : (N : ℝ) ≠ 0 := by positivity
            field_simp [hN_ne, hσ.ne', Real.exp_ne_zero, hρ.ne']
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hbase N
  have hexp_le :
      Real.exp (-gaussGridNode N ρ σ j * (2 * |x| - gaussGridNode N ρ σ j) / (2 * σ)) ≤
        Real.exp (gaussGridNode N ρ σ 1 ^ 2 / (2 * σ)) * Real.exp (-x ^ 2 / (2 * σ)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq_abs : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    have hdx_sq : (|x| - gaussGridNode N ρ σ j) ^ 2 ≤ gaussGridNode N ρ σ 1 ^ 2 := by nlinarith
    have hid : -gaussGridNode N ρ σ j * (2 * |x| - gaussGridNode N ρ σ j) =
        (|x| - gaussGridNode N ρ σ j) ^ 2 + -x ^ 2 := by
      rw [hsq_abs]
      ring
    rw [← add_div, hid]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity : 0 ≤ 2 * σ)
  calc |Real.exp (-x ^ 2 / (2 * σ)) - gaussianExpSum N ρ σ j x|
      ≤ Real.sqrt ((2 * (N : ℝ) + 1) / (4 * (N : ℝ))) *
          ((|x| - gaussGridNode N ρ σ j) ^ 2 * Real.exp 1 / (4 * (N : ℝ) * σ)) ^ N *
          Real.exp (-gaussGridNode N ρ σ j * (2 * |x| - gaussGridNode N ρ σ j) / (2 * σ)) := herr
    _ ≤ Real.sqrt ((2 * (N : ℝ) + 1) / (4 * (N : ℝ))) *
          ρ⁻¹ ^ (2 * N) *
          (Real.exp (gaussGridNode N ρ σ 1 ^ 2 / (2 * σ)) * Real.exp (-x ^ 2 / (2 * σ))) := by
        gcongr
    _ = Real.sqrt ((2 * (N : ℝ) + 1) / (4 * (N : ℝ))) *
          Real.exp (gaussGridNode N ρ σ 1 ^ 2 / (2 * σ)) * ρ⁻¹ ^ (2 * N) *
          Real.exp (-x ^ 2 / (2 * σ)) := by ring

/-! ### General Base-Interval Rescaling Principle (Remark 3.4) -/

private lemma norm_gaussian_sub_rescaled_eq {σ : ℝ} (hσ : 0 < σ)
    {N : ℕ} (c T : Fin N → ℂ) (b_j x : ℝ) :
    let x' := x - b_j
    ‖(Real.exp (-x ^ 2 / (2 * σ)) : ℂ) -
        Complex.exp (-(b_j ^ 2 + 2 * b_j * x') / (2 * σ)) *
          ∑ k : Fin N, c k * Complex.exp (-T k * x')‖ =
      Real.exp (-(b_j ^ 2 + 2 * b_j * x') / (2 * σ)) *
        ‖(Real.exp (-x' ^ 2 / (2 * σ)) : ℂ) -
          ∑ k : Fin N, c k * Complex.exp (-T k * x')‖ := by
  intro x'
  have hexp_real :
      Real.exp (-x ^ 2 / (2 * σ)) =
        Real.exp (-(b_j ^ 2 + 2 * b_j * x') / (2 * σ)) * Real.exp (-x' ^ 2 / (2 * σ)) := by
    rw [← Real.exp_add]
    congr 1
    dsimp only [x']
    field_simp [hσ.ne']
    ring
  have hexp_cexp :
      Complex.exp (-(b_j ^ 2 + 2 * b_j * x') / (2 * σ)) =
        (Real.exp (-(b_j ^ 2 + 2 * b_j * x') / (2 * σ)) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hexp_real, Complex.ofReal_mul, ← hexp_cexp, ← mul_sub, norm_mul, hexp_cexp,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- **Rescaling of arbitrary base-interval exponential sum approximations for the Gaussian**
(Remark 3.4): given an exponential sum approximation `∑ k : Fin N, c k * exp (-T k * y)` of
`exp (-y ^ 2 / (2 * σ))` on `[0, b]` with error `≤ ε`, for any `j : ℕ` and
`x ∈ [j * b, (j + 1) * b]`, setting `b_j := j * b` and `x' := x - b_j`, the shifted complex
exponential sum `exp (-(b_j ^ 2 + 2 * b_j * x') / (2 * σ)) * ∑ k : Fin N, c k * exp (-T k * x')`
approximates `exp (-x ^ 2 / (2 * σ))` with error at most
`exp (-(b_j ^ 2 + 2 * b_j * x') / (2 * σ)) * ε ≤ exp (-b_j ^ 2 / (2 * σ)) * ε`. -/
theorem rescaled_gaussian_expSum_approx_of_base {b σ ε : ℝ} (hb : 0 < b) (hσ : 0 < σ)
    {N : ℕ} {c T : Fin N → ℂ}
    (hbase : ∀ y ∈ Set.Icc (0 : ℝ) b,
      ‖(Real.exp (-y ^ 2 / (2 * σ)) : ℂ) -
        ∑ k : Fin N, c k * Complex.exp (-T k * y)‖ ≤ ε)
    (j : ℕ) {x : ℝ} (hx : x ∈ Set.Icc ((j : ℝ) * b) (((j + 1 : ℕ) : ℝ) * b)) :
    let b_j := (j : ℝ) * b
    let x' := x - b_j
    ‖(Real.exp (-x ^ 2 / (2 * σ)) : ℂ) -
        Complex.exp (-(b_j ^ 2 + 2 * b_j * x') / (2 * σ)) *
          ∑ k : Fin N, c k * Complex.exp (-T k * x')‖ ≤
        Real.exp (-(b_j ^ 2 + 2 * b_j * x') / (2 * σ)) * ε ∧
      Real.exp (-(b_j ^ 2 + 2 * b_j * x') / (2 * σ)) * ε ≤
        Real.exp (-b_j ^ 2 / (2 * σ)) * ε := by
  intro b_j x'
  have hx'_mem : x' ∈ Set.Icc (0 : ℝ) b := by
    refine ⟨sub_nonneg.mpr hx.1, ?_⟩
    have h2 : x ≤ ((j + 1 : ℕ) : ℝ) * b := hx.2
    rw [Nat.cast_add_one] at h2
    dsimp only [x', b_j]
    linarith
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hbase 0 ⟨le_rfl, hb.le⟩)
  rw [norm_gaussian_sub_rescaled_eq hσ c T b_j x]
  refine ⟨mul_le_mul_of_nonneg_left (hbase x' hx'_mem) (Real.exp_pos _).le, ?_⟩
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hε
  have hbj_nn : 0 ≤ b_j := mul_nonneg (Nat.cast_nonneg j) hb.le
  have h2bx_nn : 0 ≤ 2 * b_j * x' := mul_nonneg (mul_nonneg zero_le_two hbj_nn) hx'_mem.1
  exact div_le_div_of_nonneg_right (by linarith) (by positivity : 0 ≤ 2 * σ)

/-- **Strict interior variant of `rescaled_gaussian_expSum_approx_of_base`** (Remark 3.4):
when the base-interval bound on `[0, b]` is strict (`< ε`), `1 ≤ j`, and `j * b < x ≤ (j + 1) * b`,
both inequalities in the shifted Gaussian exponential sum estimate are strict. -/
theorem rescaled_gaussian_expSum_approx_of_base_lt {b σ ε : ℝ} (hb : 0 < b) (hσ : 0 < σ)
    {N : ℕ} {c T : Fin N → ℂ}
    (hbase : ∀ y ∈ Set.Icc (0 : ℝ) b,
      ‖(Real.exp (-y ^ 2 / (2 * σ)) : ℂ) -
        ∑ k : Fin N, c k * Complex.exp (-T k * y)‖ < ε)
    {j : ℕ} (hj : 1 ≤ j) {x : ℝ}
    (hx : x ∈ Set.Ioc ((j : ℝ) * b) (((j + 1 : ℕ) : ℝ) * b)) :
    let b_j := (j : ℝ) * b
    let x' := x - b_j
    ‖(Real.exp (-x ^ 2 / (2 * σ)) : ℂ) -
        Complex.exp (-(b_j ^ 2 + 2 * b_j * x') / (2 * σ)) *
          ∑ k : Fin N, c k * Complex.exp (-T k * x')‖ <
        Real.exp (-(b_j ^ 2 + 2 * b_j * x') / (2 * σ)) * ε ∧
      Real.exp (-(b_j ^ 2 + 2 * b_j * x') / (2 * σ)) * ε <
        Real.exp (-b_j ^ 2 / (2 * σ)) * ε := by
  intro b_j x'
  have hx'_pos : 0 < x' := sub_pos.mpr hx.1
  have hx'_mem : x' ∈ Set.Icc (0 : ℝ) b := by
    refine ⟨hx'_pos.le, ?_⟩
    have h2 : x ≤ ((j + 1 : ℕ) : ℝ) * b := hx.2
    rw [Nat.cast_add_one] at h2
    dsimp only [x', b_j]
    linarith
  have hε : 0 < ε := (norm_nonneg _).trans_lt (hbase 0 ⟨le_rfl, hb.le⟩)
  rw [norm_gaussian_sub_rescaled_eq hσ c T b_j x]
  refine ⟨mul_lt_mul_of_pos_left (hbase x' hx'_mem) (Real.exp_pos _), ?_⟩
  refine mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr ?_) hε
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hbj_pos : 0 < b_j := mul_pos hj_pos hb
  have h2bx_pos : 0 < 2 * b_j * x' := by positivity
  exact div_lt_div_of_pos_right (by linarith) (by positivity : 0 < 2 * σ)

/-- **Boundary equality witness for Remark 3.4** (`x = b_j`, `x' = 0`, and `j = 0`):
at `b = 1, σ = 1, ε = 1`, the constant sum `1` satisfies the strict base bound `< 1` on `[0, 1]`,
yet at `j = 1, x = b_1 = 1` (`x' = 0`) and at `j = 0, x = 1 / 2` (`b_0 = 0 < x`),
`exp (-(b_j ^ 2 + 2 * b_j * x') / (2 * σ)) * ε = exp (-b_j ^ 2 / (2 * σ)) * ε`, showing that the
second strict `<` requires both `1 ≤ j` and `b_j < x`. -/
theorem rescaled_gaussian_expSum_boundary_witness :
    let b : ℝ := 1
    let σ : ℝ := 1
    let ε : ℝ := 1
    let c : Fin 1 → ℂ := fun _ ↦ 1
    let T : Fin 1 → ℂ := fun _ ↦ 0
    (∀ y ∈ Set.Icc (0 : ℝ) b,
      ‖(Real.exp (-y ^ 2 / (2 * σ)) : ℂ) - ∑ k : Fin 1, c k * Complex.exp (-T k * y)‖ < ε) ∧
    (let b_1 : ℝ := (1 : ℕ) * b
     let x : ℝ := b_1
     let x' : ℝ := x - b_1
     x ∈ Set.Icc b_1 (((1 + 1 : ℕ) : ℝ) * b) ∧ x' = 0 ∧
       Real.exp (-(b_1 ^ 2 + 2 * b_1 * x') / (2 * σ)) * ε =
         Real.exp (-b_1 ^ 2 / (2 * σ)) * ε ∧
       ¬ Real.exp (-(b_1 ^ 2 + 2 * b_1 * x') / (2 * σ)) * ε <
         Real.exp (-b_1 ^ 2 / (2 * σ)) * ε) ∧
    (let b_0 : ℝ := (0 : ℕ) * b
     let x : ℝ := 1 / 2
     let x' : ℝ := x - b_0
     x ∈ Set.Ioc b_0 (((0 + 1 : ℕ) : ℝ) * b) ∧
       Real.exp (-(b_0 ^ 2 + 2 * b_0 * x') / (2 * σ)) * ε =
         Real.exp (-b_0 ^ 2 / (2 * σ)) * ε ∧
       ¬ Real.exp (-(b_0 ^ 2 + 2 * b_0 * x') / (2 * σ)) * ε <
         Real.exp (-b_0 ^ 2 / (2 * σ)) * ε) := by
  intro b σ ε c T
  refine ⟨?_, ?_, ?_⟩
  · intro y _
    have hsum : (∑ k : Fin 1, c k * Complex.exp (-T k * y)) = (1 : ℂ) := by
      simp [c, T]
    have hdiff :
        (Real.exp (-y ^ 2 / (2 * σ)) : ℂ) - ∑ k : Fin 1, c k * Complex.exp (-T k * y) =
          ((Real.exp (-y ^ 2 / (2 * σ)) - 1 : ℝ) : ℂ) := by
      rw [hsum]
      push_cast
      ring
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs]
    have hexp_pos : 0 < Real.exp (-y ^ 2 / (2 * σ)) := Real.exp_pos _
    have hexp_le : Real.exp (-y ^ 2 / (2 * σ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      dsimp only [σ]
      nlinarith [sq_nonneg y]
    rw [abs_of_nonpos (sub_nonpos.mpr hexp_le), neg_sub]
    dsimp only [ε]
    linarith
  · have heq :
        Real.exp (-((((1 : ℕ) : ℝ) * b) ^ 2 +
            2 * (((1 : ℕ) : ℝ) * b) * (((1 : ℕ) : ℝ) * b - ((1 : ℕ) : ℝ) * b)) /
            (2 * σ)) * ε =
          Real.exp (-(((1 : ℕ) : ℝ) * b) ^ 2 / (2 * σ)) * ε := by
      congr 2
      ring
    refine ⟨⟨le_rfl, by norm_num⟩, by ring, heq, ?_⟩
    rw [heq]
    exact lt_irrefl _
  · have heq :
        Real.exp (-((((0 : ℕ) : ℝ) * b) ^ 2 +
            2 * (((0 : ℕ) : ℝ) * b) * (1 / 2 - ((0 : ℕ) : ℝ) * b)) / (2 * σ)) * ε =
          Real.exp (-(((0 : ℕ) : ℝ) * b) ^ 2 / (2 * σ)) * ε := by
      congr 2
      ring
    refine ⟨⟨by norm_num, by norm_num⟩, heq, ?_⟩
    rw [heq]
    exact lt_irrefl _

end Papers.arxiv_2606_03855
