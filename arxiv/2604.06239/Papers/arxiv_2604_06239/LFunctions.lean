module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "The Domb Ap'ery-limit and a
   proof of the Ramanujan Machine conjecture Z2", arXiv:2604.06239,
   https://arxiv.org/abs/2604.06239. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.MellinInversion
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.LSeries.Convergence
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.Analysis.Complex.VerticalStrip.Growth

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Linearity
import TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Growth
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical
import TauCeti.NumberTheory.LSeries.MellinGrowth

/-!
# L-Functions of the Domb Weight-4 Eisenstein Series and Alternating Twist

Formalizes the L-function theory of the weight-4 level-6 Eisenstein combination `g` and its
alternating twist `L*` in Alex Shvets's paper *"The Domb Apéry-limit and a proof of the
Ramanujan Machine conjecture Z2"* (`arXiv:2604.06239`), plus vertical-strip rapid decay bounds:

1. **Eisenstein coefficients (`dombEisensteinCoeff`)**: `a_n = σ₃(n) - σ₃(n/2) - 9 σ₃(n/3) +
   9 σ₃(n/6)`, initial values, `a_{2k} = 8 a_k`, `a_{2^r m} = 8^r a_m`, and `‖a_n‖ ≤ 20 n^4`.
2. **Dirichlet series & continuations (`dombGLFunction`, `dombLStar`)**: convergence on
   `Re s > 4`, `ζ(s) ζ(s - 3)` factorizations, meromorphic `L(g, s)`, entire `L*(s)`, values at
   `0..4`.
3. **Functional equation & Mellin integrand (`dombCompletedLStar`)**: invariance under `s ↦ -s - 2`
   off `ℤ`, meromorphy, analyticity off `-ℕ`, removable singularity at `-1`, residues at `0, -2`.
4. **Vertical-strip growth & decay**: `HasVerticalStripGrowth` for `riemannZeta` and `dombLStar`,
   super-polynomial decay and vertical integrability of `dombCompletedLStar`, vanishing
   horizontal contour integrals.

## Source correspondence

- `\eqref{eq:a-n-def}`: `dombEisensteinCoeff`, `dombEisensteinCoeff_two_mul`,
  `dombEisensteinCoeff_two_pow_mul`.
- `\label{prop:Lfunctions}`, `\eqref{eq:Lg-factor}`, `\eqref{eq:Lg3}`:
  `LSeriesSummable_dombEisensteinCoeff`, `dombGLFunction`, `dombGLFunction_eq_zeta_mul`,
  `LSeries_dombEisensteinCoeff_eq`, `dombGLFunction_three`.
- `\label{prop:Lfunctions}`, `\eqref{eq:Lstar-def}`..`\eqref{eq:Lstar-fe}`:
  `LSeriesSummable_alt_dombEisensteinCoeff`, `dombLStar`, `differentiable_dombLStar`,
  `dombLStar_eq_zeta_mul`, `LSeries_alt_dombEisensteinCoeff_eq`, `dombLStar_three`,
  `dombLStar_two`, `dombLStar_one`, `dombLStar_funcEq`, `dombCompletedLStar_funcEq`.
- `\label{prop:E-transform}`: `exists_norm_dombCompletedLStar_le_mul_inv_one_add_sq_pow`,
  `verticalIntegrable_dombCompletedLStar`, `verticalIntegrable_cpow_neg_mul_dombCompletedLStar`,
  `tendsto_integral_dombCompletedLStar_horiz`, `tendsto_self_mul_dombCompletedLStar_zero`,
  `tendsto_add_one_mul_dombCompletedLStar_neg_one`,
  `tendsto_add_two_mul_dombCompletedLStar_neg_two`.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2604_06239

open Complex Real Filter Set MeasureTheory
open scoped Topology

/-! ### 1. Eisenstein Fourier Coefficients and Scaling Laws -/

/-- The Fourier coefficients `a_n = σ₃(n) - σ₃(n/2) - 9 σ₃(n/3) + 9 σ₃(n/6)` of the weight-4
Eisenstein combination `g`, taking `σ₃(n/d) = 0` when `d ∤ n` (in particular `a_0 = 0`). -/
@[expose] def dombEisensteinCoeff (n : ℕ) : ℂ :=
  ((ArithmeticFunction.sigma 3 n : ℤ) -
    (if 2 ∣ n then (ArithmeticFunction.sigma 3 (n / 2) : ℤ) else 0) -
    9 * (if 3 ∣ n then (ArithmeticFunction.sigma 3 (n / 3) : ℤ) else 0) +
    9 * (if 6 ∣ n then (ArithmeticFunction.sigma 3 (n / 6) : ℤ) else 0) : ℤ)

/-- Definitional unfolding of `dombEisensteinCoeff`. -/
theorem dombEisensteinCoeff_def (n : ℕ) :
    dombEisensteinCoeff n =
      ((ArithmeticFunction.sigma 3 n : ℤ) -
        (if 2 ∣ n then (ArithmeticFunction.sigma 3 (n / 2) : ℤ) else 0) -
        9 * (if 3 ∣ n then (ArithmeticFunction.sigma 3 (n / 3) : ℤ) else 0) +
        9 * (if 6 ∣ n then (ArithmeticFunction.sigma 3 (n / 6) : ℤ) else 0) : ℤ) :=
  rfl

@[simp] theorem dombEisensteinCoeff_zero : dombEisensteinCoeff 0 = 0 := by
  simp [dombEisensteinCoeff]

@[simp] theorem dombEisensteinCoeff_one : dombEisensteinCoeff 1 = 1 := by
  simp [dombEisensteinCoeff]

private lemma sigma_three_two : ArithmeticFunction.sigma 3 2 = 9 := by
  have h := ArithmeticFunction.sigma_apply_prime_pow (k := 3) (i := 1) Nat.prime_two
  norm_num [Finset.sum_range_succ] at h; exact h

private lemma sigma_three_three : ArithmeticFunction.sigma 3 3 = 28 := by
  have h := ArithmeticFunction.sigma_apply_prime_pow (k := 3) (i := 1) (by decide : Nat.Prime 3)
  norm_num [Finset.sum_range_succ] at h; exact h

private lemma sigma_three_four : ArithmeticFunction.sigma 3 4 = 73 := by
  have h := ArithmeticFunction.sigma_apply_prime_pow (k := 3) (i := 2) Nat.prime_two
  norm_num [Finset.sum_range_succ] at h; exact h

@[simp] theorem dombEisensteinCoeff_two : dombEisensteinCoeff 2 = 8 := by
  simp [dombEisensteinCoeff, sigma_three_two]

@[simp] theorem dombEisensteinCoeff_three : dombEisensteinCoeff 3 = 19 := by
  simp [dombEisensteinCoeff, sigma_three_three]

@[simp] theorem dombEisensteinCoeff_four : dombEisensteinCoeff 4 = 64 := by
  simp [dombEisensteinCoeff, sigma_three_four, sigma_three_two]

private def sigmaThreeSubTwo (n : ℕ) : ℤ :=
  (ArithmeticFunction.sigma 3 n : ℤ) -
    if 2 ∣ n then (ArithmeticFunction.sigma 3 (n / 2) : ℤ) else 0

private lemma sigma_three_two_pow_succ_sub (k : ℕ) :
    (ArithmeticFunction.sigma 3 (2 ^ (k + 1)) : ℤ) -
      (ArithmeticFunction.sigma 3 (2 ^ k) : ℤ) = (8 : ℤ) ^ (k + 1) := by
  have h1 := ArithmeticFunction.sigma_apply_prime_pow (k := 3) (i := k + 1) Nat.prime_two
  have h0 := ArithmeticFunction.sigma_apply_prime_pow (k := 3) (i := k) Nat.prime_two
  rw [Finset.sum_range_succ, ← h0, show (2 : ℕ) ^ ((k + 1) * 3) = 8 ^ (k + 1) by
    rw [mul_comm, pow_mul]; norm_num] at h1
  have h1z : (ArithmeticFunction.sigma 3 (2 ^ (k + 1)) : ℤ) =
      (ArithmeticFunction.sigma 3 (2 ^ k) : ℤ) + (8 : ℤ) ^ (k + 1) := by exact_mod_cast h1
  linarith

private lemma sigmaThreeSubTwo_two_mul (n : ℕ) :
    sigmaThreeSubTwo (2 * n) = 8 * sigmaThreeSubTwo n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [sigmaThreeSubTwo]
  set r := n.factorization 2
  set m := n / 2 ^ r
  have hm_eq : 2 ^ r * m = n := by simpa [r, m] using Nat.ordProj_mul_ordCompl_eq_self n 2
  have hm_ndvd : ¬ 2 ∣ m := by simpa [m] using Nat.not_dvd_ordCompl Nat.prime_two hn
  have hmul (k : ℕ) : ArithmeticFunction.sigma 3 (2 ^ k * m) =
      ArithmeticFunction.sigma 3 (2 ^ k) * ArithmeticFunction.sigma 3 m :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hm_ndvd |>.pow_left k)
  have hLHS : sigmaThreeSubTwo (2 * n) =
      (8 : ℤ) ^ (r + 1) * (ArithmeticFunction.sigma 3 m : ℤ) := by
    simp only [sigmaThreeSubTwo, dvd_mul_right, ↓reduceIte, Nat.mul_div_right n two_pos]
    nth_rw 1 [show 2 * n = 2 ^ (r + 1) * m by rw [← hm_eq, pow_succ']; ring]
    rw [← hm_eq, hmul (r + 1), hmul r, Nat.cast_mul, Nat.cast_mul, ← sub_mul,
      sigma_three_two_pow_succ_sub]
  rcases eq_or_ne r 0 with hr | hr
  · have hndvd : ¬ 2 ∣ n := by rwa [← hm_eq, hr, pow_zero, one_mul]
    have hRHS : sigmaThreeSubTwo n = (ArithmeticFunction.sigma 3 m : ℤ) := by
      simp only [sigmaThreeSubTwo, hndvd, ↓reduceIte, sub_zero]
      rw [← hm_eq, hr, pow_zero, one_mul]
    rw [hLHS, hRHS, hr, zero_add, pow_one]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hr
    have hdvd : 2 ∣ n := by rw [← hm_eq, hk, pow_succ']; exact ⟨2 ^ k * m, by ring⟩
    have hn_div : n / 2 = 2 ^ k * m := by
      rw [← hm_eq, hk, pow_succ', mul_assoc, Nat.mul_div_right _ two_pos]
    have hRHS : sigmaThreeSubTwo n =
        (8 : ℤ) ^ (k + 1) * (ArithmeticFunction.sigma 3 m : ℤ) := by
      simp only [sigmaThreeSubTwo, hdvd, ↓reduceIte, hn_div]
      nth_rw 1 [← hm_eq]
      rw [hk, hmul (k + 1), hmul k, Nat.cast_mul, Nat.cast_mul, ← sub_mul,
        sigma_three_two_pow_succ_sub]
    rw [hLHS, hRHS, hk, pow_succ']; ring

private lemma dombEisensteinCoeff_eq_sigmaThreeSubTwo (n : ℕ) :
    dombEisensteinCoeff n =
      ((sigmaThreeSubTwo n -
        9 * (if 3 ∣ n then sigmaThreeSubTwo (n / 3) else 0) : ℤ) : ℂ) := by
  have hdvd : 6 ∣ n ↔ 3 ∣ n ∧ 2 ∣ (n / 3) := by
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨⟨2 * k, by rw [hk]; ring⟩, ?_⟩, fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨b, ?_⟩⟩
    · rw [hk, show 6 * k = 3 * (2 * k) by ring, Nat.mul_div_right _ (by decide)]; exact ⟨k, rfl⟩
    · rw [ha, Nat.mul_div_right _ (by decide)] at hb; rw [ha, hb]; ring
  rw [dombEisensteinCoeff_def]; congr 1
  by_cases h3 : 3 ∣ n
  · have h6 : 6 ∣ n ↔ 2 ∣ (n / 3) := by rw [hdvd]; simp [h3]
    simp only [sigmaThreeSubTwo, h3, ↓reduceIte, h6, Nat.div_div_eq_div_mul]; split_ifs <;> ring
  · have h6 : ¬ 6 ∣ n := fun h ↦ h3 (hdvd.mp h).1
    simp only [sigmaThreeSubTwo, h3, h6, ↓reduceIte]; ring

/-- Doubling the index multiplies `dombEisensteinCoeff` by `8` for every `k : ℕ`. -/
theorem dombEisensteinCoeff_two_mul (k : ℕ) :
    dombEisensteinCoeff (2 * k) = 8 * dombEisensteinCoeff k := by
  have h3 : 3 ∣ 2 * k ↔ 3 ∣ k :=
    ⟨fun h ↦ (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp h |>.resolve_left (by decide),
      fun h ↦ h.mul_left 2⟩
  rw [dombEisensteinCoeff_eq_sigmaThreeSubTwo, dombEisensteinCoeff_eq_sigmaThreeSubTwo]
  have hdiv : ∀ hk : 3 ∣ k, (2 * k) / 3 = 2 * (k / 3) := fun ⟨m, hm⟩ ↦ by
    rw [hm, show 2 * (3 * m) = 3 * (2 * m) by ring, Nat.mul_div_right _ (by decide),
      Nat.mul_div_right _ (by decide)]
  by_cases hk : 3 ∣ k
  · simp only [h3.mpr hk, hk, ↓reduceIte, hdiv hk, sigmaThreeSubTwo_two_mul]; push_cast; ring
  · simp only [mt h3.mp hk, hk, ↓reduceIte, sigmaThreeSubTwo_two_mul]; push_cast; ring

/-- Scaling by a power of `2` multiplies `dombEisensteinCoeff` by the corresponding power of `8`. -/
theorem dombEisensteinCoeff_two_pow_mul (r m : ℕ) :
    dombEisensteinCoeff (2 ^ r * m) = 8 ^ r * dombEisensteinCoeff m := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ', mul_assoc, dombEisensteinCoeff_two_mul, ih, pow_succ']; ring

/-- Polynomial upper bound `‖a_n‖ ≤ 20 n^4` on the Fourier coefficients of `g`. -/
theorem norm_dombEisensteinCoeff_le (n : ℕ) :
    ‖dombEisensteinCoeff n‖ ≤ 20 * (n : ℝ) ^ 4 := by
  have hσ (k : ℕ) (hk : k ≤ n) : ‖((ArithmeticFunction.sigma 3 k : ℤ) : ℂ)‖ ≤ (n : ℝ) ^ 4 := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (ArithmeticFunction.sigma_le_pow_succ 3 k).trans (Nat.pow_le_pow_left hk 4)
  have h_ite (d : ℕ) :
      ‖if d ∣ n then ((ArithmeticFunction.sigma 3 (n / d) : ℤ) : ℂ) else 0‖ ≤ (n : ℝ) ^ 4 := by
    split_ifs
    · exact hσ (n / d) (Nat.div_le_self n d)
    · rw [norm_zero]; positivity
  rw [dombEisensteinCoeff_def]; push_cast
  have htri : ∀ a b c d : ℂ, ‖a - b - 9 * c + 9 * d‖ ≤ ‖a‖ + ‖b‖ + 9 * ‖c‖ + 9 * ‖d‖ :=
    fun a b c d ↦ (norm_add_le _ _).trans <| by
      gcongr
      · exact (norm_sub_le _ _).trans <| by
          gcongr <;> [exact norm_sub_le _ _; rw [norm_mul, Complex.norm_ofNat]]
      · rw [norm_mul, Complex.norm_ofNat]
  refine (htri _ _ _ _).trans ?_
  calc _ ≤ (n : ℝ) ^ 4 + (n : ℝ) ^ 4 + 9 * (n : ℝ) ^ 4 + 9 * (n : ℝ) ^ 4 := by
        gcongr; exacts [hσ n le_rfl, h_ite 2, h_ite 3, h_ite 6]
    _ = 20 * (n : ℝ) ^ 4 := by ring

/-! ### 2. Dirichlet Series Convergence and Factorizations -/

private lemma term_pow_three (s : ℂ) (n : ℕ) :
    LSeries.term (fun m : ℕ ↦ (m : ℂ) ^ 3) s n = LSeries.term 1 (s - 3) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [LSeries.term_of_ne_zero hn, Pi.one_apply]
    rw [← Complex.cpow_natCast (n : ℂ) 3, Complex.cpow_sub _ _ (Nat.cast_ne_zero.mpr hn)]
    simp [div_div_eq_mul_div]

private lemma LSeriesSummable_pow_three {s : ℂ} (hs : 4 < s.re) :
    LSeriesSummable (fun n : ℕ ↦ (n : ℂ) ^ 3) s := by
  have hs' : 1 < (s - 3).re := by simp only [Complex.sub_re, Complex.re_ofNat]; linarith
  exact (LSeriesSummable_one_iff.mpr hs').congr fun n ↦ (term_pow_three s n).symm

private lemma sigma_three_eq_convolution (n : ℕ) :
    LSeries.convolution 1 (fun m : ℕ ↦ (m : ℂ) ^ 3) n = (ArithmeticFunction.sigma 3 n : ℂ) := by
  simp only [LSeries.convolution_def, ArithmeticFunction.sigma_apply, Pi.one_apply, one_mul]
  push_cast; exact Nat.sum_divisorsAntidiagonal' (fun _ b : ℕ ↦ (b : ℂ) ^ 3)

/-- The Dirichlet series of `σ₃` converges absolutely on `Re s > 4`. -/
theorem LSeriesSummable_sigma_three {s : ℂ} (hs : 4 < s.re) :
    LSeriesSummable (fun n : ℕ ↦ (ArithmeticFunction.sigma 3 n : ℂ)) s :=
  ((LSeriesSummable_one_iff.mpr (by linarith)).convolution (LSeriesSummable_pow_three hs)).congr
    fun n ↦ LSeries.term_congr (fun {_} _ ↦ sigma_three_eq_convolution _) s n

/-- On `Re s > 4`, `∑ σ₃(n) n^(-s) = ζ(s) ζ(s - 3)`. -/
theorem LSeries_sigma_three {s : ℂ} (hs : 4 < s.re) :
    LSeries (fun n : ℕ ↦ (ArithmeticFunction.sigma 3 n : ℂ)) s =
      riemannZeta s * riemannZeta (s - 3) := by
  have hs1 : 1 < s.re := by linarith
  have hs' : 1 < (s - 3).re := by simp only [Complex.sub_re, Complex.re_ofNat]; linarith
  rw [LSeries_congr (fun {_} _ ↦ (sigma_three_eq_convolution _).symm) s,
    LSeries_convolution' (LSeriesSummable_one_iff.mpr hs1) (LSeriesSummable_pow_three hs),
    LSeries_one_eq_riemannZeta hs1, ← LSeries_one_eq_riemannZeta hs']
  exact congr_arg _ (tsum_congr (term_pow_three s))

private lemma term_ite_dvd_div (a : ℕ → ℂ) {d : ℕ} (hd : d ≠ 0) (s : ℂ) (m : ℕ) :
    LSeries.term (fun n ↦ if d ∣ n then a (n / d) else 0) s (d * m) =
      (d : ℂ) ^ (-s) * LSeries.term a s m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hdm : d * m ≠ 0 := mul_ne_zero hd hm
    simp only [LSeries.term_of_ne_zero hdm, LSeries.term_of_ne_zero hm, dvd_mul_right,
      ↓reduceIte, Nat.mul_div_right m (Nat.pos_of_ne_zero hd)]
    rw [show ((d * m : ℕ) : ℂ) = (d : ℂ) * (m : ℂ) by push_cast; rfl,
      ← Complex.ofReal_natCast d, ← Complex.ofReal_natCast m,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg m), Complex.cpow_neg]
    ring

private lemma LSeriesSummable_ite_dvd_div {a : ℕ → ℂ} {d : ℕ} (hd : d ≠ 0) {s : ℂ}
    (ha : LSeriesSummable a s) :
    LSeriesSummable (fun n ↦ if d ∣ n then a (n / d) else 0) s := by
  have hmul := (ha.const_smul ((d : ℂ) ^ (-s))).congr fun m ↦ (term_ite_dvd_div a hd s m).symm
  refine (mul_right_injective₀ hd).summable_iff (fun n hn ↦ ?_) |>.mp hmul
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hdn : ¬ d ∣ n := fun ⟨m, hm⟩ ↦ hn ⟨m, hm.symm⟩
    simp [LSeries.term_of_ne_zero hn0, hdn]

private lemma LSeries_ite_dvd_div (a : ℕ → ℂ) {d : ℕ} (hd : d ≠ 0) (s : ℂ) :
    LSeries (fun n ↦ if d ∣ n then a (n / d) else 0) s = (d : ℂ) ^ (-s) * LSeries a s := by
  rw [LSeries, LSeries, ← tsum_mul_left]
  refine ((mul_right_injective₀ hd).tsum_eq ?_).symm.trans (tsum_congr (term_ite_dvd_div a hd s))
  intro n hn; simp only [Function.mem_support, ne_eq] at hn
  by_cases hdn : d ∣ n
  · obtain ⟨m, rfl⟩ := hdn; exact ⟨m, rfl⟩
  · exfalso; rcases eq_or_ne n 0 with rfl | hn0 <;> simp [LSeries.term, *] at hn

private lemma dombEisensteinCoeff_eq_fn :
    dombEisensteinCoeff =
      (fun n : ℕ ↦ (ArithmeticFunction.sigma 3 n : ℂ)) -
        (fun n ↦ if 2 ∣ n then (ArithmeticFunction.sigma 3 (n / 2) : ℂ) else 0) -
        (9 : ℂ) • (fun n ↦ if 3 ∣ n then (ArithmeticFunction.sigma 3 (n / 3) : ℂ) else 0) +
        (9 : ℂ) • (fun n ↦ if 6 ∣ n then (ArithmeticFunction.sigma 3 (n / 6) : ℂ) else 0) := by
  ext n; simp only [dombEisensteinCoeff_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]; push_cast; split_ifs <;> ring

/-- The Dirichlet series `L(g, s) = ∑ a_n n^(-s)` converges absolutely on `Re s > 4`. -/
theorem LSeriesSummable_dombEisensteinCoeff {s : ℂ} (hs : 4 < s.re) :
    LSeriesSummable dombEisensteinCoeff s := by
  rw [dombEisensteinCoeff_eq_fn]
  have hσ := LSeriesSummable_sigma_three hs
  exact ((hσ.sub (LSeriesSummable_ite_dvd_div two_ne_zero hσ)).sub
    ((LSeriesSummable_ite_dvd_div (by decide : 3 ≠ 0) hσ).smul 9)).add
    ((LSeriesSummable_ite_dvd_div (by decide : 6 ≠ 0) hσ).smul 9)

/-- On `Re s > 4`, `L(g, s)` equals `ζ(s) ζ(s - 3) (1 - 2^(-s)) (1 - 3^(2 - s))`. -/
theorem LSeries_dombEisensteinCoeff_eq_factor {s : ℂ} (hs : 4 < s.re) :
    LSeries dombEisensteinCoeff s =
      riemannZeta s * riemannZeta (s - 3) * (1 - (2 : ℂ) ^ (-s)) * (1 - (3 : ℂ) ^ (2 - s)) := by
  let fσ : ℕ → ℂ := fun n ↦ (ArithmeticFunction.sigma 3 n : ℂ)
  have hσ := LSeriesSummable_sigma_three hs
  have h2 := LSeriesSummable_ite_dvd_div two_ne_zero hσ
  have h3 := LSeriesSummable_ite_dvd_div (by decide : 3 ≠ 0) hσ
  have h6 := LSeriesSummable_ite_dvd_div (by decide : 6 ≠ 0) hσ
  rw [dombEisensteinCoeff_eq_fn, LSeries_add ((hσ.sub h2).sub (h3.smul 9)) (h6.smul 9),
    LSeries_sub (hσ.sub h2) (h3.smul 9), LSeries_sub hσ h2, LSeries_smul, LSeries_smul,
    LSeries_ite_dvd_div fσ two_ne_zero s, LSeries_ite_dvd_div fσ (by decide : 3 ≠ 0) s,
    LSeries_ite_dvd_div fσ (by decide : 6 ≠ 0) s, LSeries_sigma_three hs]
  have h6pow : ((6 : ℕ) : ℂ) ^ (-s) = ((2 : ℕ) : ℂ) ^ (-s) * ((3 : ℕ) : ℂ) ^ (-s) := by
    rw [show ((6 : ℕ) : ℂ) = ((2 : ℝ) : ℂ) * ((3 : ℝ) : ℂ) by norm_num,
      Complex.mul_cpow_ofReal_nonneg zero_le_two (by norm_num)]; norm_num
  have h3pow : (3 : ℂ) ^ (2 - s) = 9 * ((3 : ℕ) : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_two]; norm_num
  rw [h6pow, h3pow]; norm_num [Nat.cast_ofNat]; ring

/-- The alternating Dirichlet series `L*(s) = ∑ (-1)^n a_n n^(-s)` converges absolutely on
`Re s > 4`. -/
theorem LSeriesSummable_alt_dombEisensteinCoeff {s : ℂ} (hs : 4 < s.re) :
    LSeriesSummable (fun n ↦ (-1 : ℂ) ^ n * dombEisensteinCoeff n) s := by
  refine (LSeriesSummable_dombEisensteinCoeff hs).norm.of_norm_bounded fun n ↦ ?_
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]; split_ifs <;> simp

private lemma alt_dombEisensteinCoeff_eq_fn :
    (fun n ↦ (-1 : ℂ) ^ n * dombEisensteinCoeff n) =
      (2 : ℂ) • (fun n ↦ if 2 ∣ n then dombEisensteinCoeff n else 0) - dombEisensteinCoeff := by
  ext n; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h2 : 2 ∣ n
  · obtain ⟨k, rfl⟩ := h2; simp only [dvd_mul_right, ↓reduceIte, pow_mul]; norm_num; ring
  · have hneg : (-1 : ℂ) ^ n = -1 :=
      Odd.neg_one_pow (Nat.not_even_iff_odd.mp (even_iff_two_dvd.not.mpr h2))
    simp only [h2, ↓reduceIte, hneg]; ring

/-- On `Re s > 4`, `∑ (-1)^n a_n n^(-s) = -ζ(s) ζ(s - 3) (1 - 2^(-s)) (1 - 2^(4 - s))
(1 - 3^(2 - s))`. -/
theorem LSeries_alt_dombEisensteinCoeff_eq_factor {s : ℂ} (hs : 4 < s.re) :
    LSeries (fun n ↦ (-1 : ℂ) ^ n * dombEisensteinCoeff n) s =
      -riemannZeta s * riemannZeta (s - 3) * (1 - (2 : ℂ) ^ (-s)) *
        (1 - (2 : ℂ) ^ (4 - s)) * (1 - (3 : ℂ) ^ (2 - s)) := by
  have ha := LSeriesSummable_dombEisensteinCoeff hs
  have h2a := LSeriesSummable_ite_dvd_div two_ne_zero ha
  have h2eq : (fun n ↦ if 2 ∣ n then dombEisensteinCoeff n else 0) =
      (8 : ℂ) • (fun n ↦ if 2 ∣ n then dombEisensteinCoeff (n / 2) else 0) := by
    ext n; simp only [Pi.smul_apply, smul_eq_mul]
    by_cases h2 : 2 ∣ n
    · obtain ⟨k, rfl⟩ := h2
      simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_right k two_pos,
        dombEisensteinCoeff_two_mul]
    · simp [h2]
  have h2sum : LSeriesSummable (fun n ↦ if 2 ∣ n then dombEisensteinCoeff n else 0) s := by
    rw [h2eq]; exact h2a.smul 8
  rw [alt_dombEisensteinCoeff_eq_fn, LSeries_sub (h2sum.smul 2) ha, LSeries_smul, h2eq,
    LSeries_smul, LSeries_ite_dvd_div dombEisensteinCoeff two_ne_zero s,
    LSeries_dombEisensteinCoeff_eq_factor hs]
  have h2pow : (2 : ℂ) ^ (4 - s) = 16 * (2 : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ two_ne_zero]; norm_num
  rw [h2pow]; norm_num [Nat.cast_ofNat]; ring

/-! ### 3. Analytic Continuations `dombGLFunction` and `dombLStar` -/

private lemma pi_div_sqrt_three_ne_zero : (Real.pi : ℂ) / Real.sqrt 3 ≠ 0 :=
  div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))

private lemma pi_div_sqrt_three_mem_slitPlane : (Real.pi : ℂ) / Real.sqrt 3 ∈ slitPlane := by
  have h : (Real.pi : ℂ) / Real.sqrt 3 = ((Real.pi / Real.sqrt 3 : ℝ) : ℂ) := by push_cast; rfl
  rw [h]
  exact Complex.ofReal_mem_slitPlane.mpr (div_pos Real.pi_pos (Real.sqrt_pos.mpr (by norm_num)))

private lemma cpow_ofReal_pos_eq_exp {a : ℝ} (ha : 0 < a) (z : ℂ) :
    (a : ℂ) ^ z = Complex.exp ((Real.log a : ℂ) * z) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'), ← Complex.ofReal_log ha.le]

/-- Entire holomorphic factor representing `(4 - s) * ζ(s) * ζ(s - 3)` everywhere on `ℂ`. -/
private def zetaProdAux (s : ℂ) : ℂ :=
  (1 / 4 : ℂ) * riemannZeta₁ s * (Real.pi : ℂ) ^ ((s - 3) / 2) *
    (Complex.Gamma ((s + 1) / 2))⁻¹ * ((s - 3) * (4 - s) * completedRiemannZeta₀ (s - 3) - 1)

private lemma differentiable_zetaProdAux : Differentiable ℂ zetaProdAux := by
  unfold zetaProdAux
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  refine (((((differentiable_const _).mul differentiable_riemannZeta₁).mul
    (((differentiable_id.sub_const 3).div_const 2).const_cpow (Or.inl hpi))).mul
    (Complex.differentiable_one_div_Gamma.comp
      ((differentiable_id.add_const 1).div_const 2))).mul ?_)
  exact (((differentiable_id.sub_const 3).mul (differentiable_const 4 |>.sub differentiable_id)).mul
    (differentiable_completedZeta₀.comp (differentiable_id.sub_const 3))).sub_const 1

private lemma zetaProdAux_eq {s : ℂ} (hs1 : s ≠ 1) (hs4 : s ≠ 4) :
    zetaProdAux s = (4 - s) * riemannZeta s * riemannZeta (s - 3) := by
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hs4' : 4 - s ≠ 0 := sub_ne_zero.mpr hs4.symm
  have hζ₁ : riemannZeta s = (s - 1)⁻¹ * riemannZeta₁ s := riemannZeta_eq_inv_sub_mul hs1
  have hζ3 := riemannZeta_eq_mul_completedRiemannZeta₀ (s - 3)
  rw [show 1 - (s - 3) = 4 - s by ring] at hζ3
  have hΓ : (Complex.Gamma ((s - 3) / 2 + 1))⁻¹ =
      ((s - 1) / 2) * (Complex.Gamma ((s + 1) / 2))⁻¹ := by
    rw [show (s - 3) / 2 + 1 = (s - 1) / 2 by ring, show (s + 1) / 2 = (s - 1) / 2 + 1 by ring]
    exact Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one _
  have hpi_inv : ((Real.pi : ℂ) ^ (-(s - 3) / 2))⁻¹ = (Real.pi : ℂ) ^ ((s - 3) / 2) := by
    rw [← Complex.cpow_neg, neg_div, neg_neg]
  have hnum : (4 - s) * ((s - 3) * completedRiemannZeta₀ (s - 3) - 1 - (s - 3) / (4 - s)) =
      (s - 3) * (4 - s) * completedRiemannZeta₀ (s - 3) - 1 := by field_simp [hs4']; ring
  have hζ3' : riemannZeta (s - 3) =
      ((s - 3) * completedRiemannZeta₀ (s - 3) - 1 - (s - 3) / (4 - s)) *
        ((Complex.Gamma ((s - 3) / 2 + 1))⁻¹ * (Real.pi : ℂ) ^ ((s - 3) / 2) * 2⁻¹) := by
    rw [hζ3, div_eq_mul_inv ((s - 3) * _ - _ - _), mul_inv, mul_inv, hpi_inv]; ring
  rw [zetaProdAux, hζ₁, hζ3', hΓ]
  calc 1 / 4 * riemannZeta₁ s * (Real.pi : ℂ) ^ ((s - 3) / 2) *
        (Complex.Gamma ((s + 1) / 2))⁻¹ * ((s - 3) * (4 - s) * completedRiemannZeta₀ (s - 3) - 1)
      = ((s - 1)⁻¹ * riemannZeta₁ s) *
          ((4 - s) * ((s - 3) * completedRiemannZeta₀ (s - 3) - 1 - (s - 3) / (4 - s))) *
          ((s - 1) / 2 * (Complex.Gamma ((s + 1) / 2))⁻¹ *
            (Real.pi : ℂ) ^ ((s - 3) / 2) * 2⁻¹) := by rw [hnum]; field_simp [hs1']; ring
    _ = (4 - s) * ((s - 1)⁻¹ * riemannZeta₁ s) *
          (((s - 3) * completedRiemannZeta₀ (s - 3) - 1 - (s - 3) / (4 - s)) *
            ((s - 1) / 2 * (Complex.Gamma ((s + 1) / 2))⁻¹ *
              (Real.pi : ℂ) ^ ((s - 3) / 2) * 2⁻¹)) := by ring

private lemma twoPowSubOneDiv_differentiable :
    Differentiable ℂ (dslope (fun w : ℂ ↦ (2 : ℂ) ^ w) 0) := fun z ↦
  ((Complex.analyticOnNhd_univ_iff_differentiable.mpr
    (fun _ ↦ differentiableAt_id.const_cpow (Or.inl two_ne_zero)) z (Set.mem_univ z)).dslope 0)
    |>.differentiableAt

private lemma deriv_two_cpow_zero :
    deriv (fun w : ℂ ↦ (2 : ℂ) ^ w) 0 = (Real.log 2 : ℂ) := by
  have hd : HasDerivAt (fun w : ℂ ↦ (2 : ℂ) ^ w) ((2 : ℂ) ^ (0 : ℂ) * Complex.log 2) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_cpow (Or.inl two_ne_zero)
  rw [hd.deriv, Complex.cpow_zero, one_mul, ← Complex.ofReal_ofNat, Complex.ofReal_log zero_le_two]

private lemma twoPowSubOneDiv_ne {z : ℂ} (hz : z ≠ 0) :
    dslope (fun w : ℂ ↦ (2 : ℂ) ^ w) 0 z = z⁻¹ * ((2 : ℂ) ^ z - 1) := by
  rw [dslope_of_ne _ hz, slope_def_module, sub_zero, Complex.cpow_zero, smul_eq_mul]

/-- The meromorphic continuation of `L(g, s)` to `ℂ`, analytic away from its simple pole at
`s = 4`. -/
def dombGLFunction (s : ℂ) : ℂ :=
  (4 - s)⁻¹ * zetaProdAux s * (1 - (2 : ℂ) ^ (-s)) * (1 - (3 : ℂ) ^ (2 - s))

/-- Factorization of `L(g, s)` in terms of `riemannZeta` away from `s = 1` and `s = 4`. -/
theorem dombGLFunction_eq_zeta_mul {s : ℂ} (hs1 : s ≠ 1) (hs4 : s ≠ 4) :
    dombGLFunction s =
      riemannZeta s * riemannZeta (s - 3) * (1 - (2 : ℂ) ^ (-s)) * (1 - (3 : ℂ) ^ (2 - s)) := by
  have hs4' : 4 - s ≠ 0 := sub_ne_zero.mpr hs4.symm
  rw [dombGLFunction, zetaProdAux_eq hs1 hs4]; field_simp [hs4']

/-- On `Re s > 4`, `LSeries dombEisensteinCoeff s` equals `dombGLFunction s`. -/
theorem LSeries_dombEisensteinCoeff_eq {s : ℂ} (hs : 4 < s.re) :
    LSeries dombEisensteinCoeff s = dombGLFunction s := by
  rw [LSeries_dombEisensteinCoeff_eq_factor hs,
    dombGLFunction_eq_zeta_mul (fun h ↦ by simp [h] at hs) (fun h ↦ by simp [h] at hs)]

/-- `dombGLFunction` is analytic on `ℂ \ {4}`. -/
theorem analyticOnNhd_dombGLFunction : AnalyticOnNhd ℂ dombGLFunction {4}ᶜ := by
  refine DifferentiableOn.analyticOnNhd (fun s hs ↦ ?_) isOpen_compl_singleton
  have hs4 : 4 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm (Set.mem_compl_singleton_iff.mp hs))
  refine (((((differentiableAt_const (4 : ℂ)).sub differentiableAt_id).inv hs4).mul
    (differentiable_zetaProdAux s)).mul
    ((differentiableAt_const 1).sub (differentiableAt_id.neg.const_cpow (Or.inl two_ne_zero)))).mul
    ((differentiableAt_const 1).sub
      (((differentiableAt_const 2).sub differentiableAt_id).const_cpow
        (Or.inl (by norm_num)))) |>.differentiableWithinAt

/-- `dombGLFunction` is meromorphic on `ℂ`. -/
theorem meromorphic_dombGLFunction : Meromorphic dombGLFunction := fun s ↦ by
  unfold dombGLFunction
  have h1 : AnalyticAt ℂ (fun z ↦ 4 - z) s := by fun_prop
  have h2 : AnalyticAt ℂ zetaProdAux s :=
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr differentiable_zetaProdAux)
      s (Set.mem_univ s)
  have h3 : AnalyticAt ℂ (fun z ↦ 1 - (2 : ℂ) ^ (-z)) s :=
    analyticAt_const.sub (analyticAt_const.cpow analyticAt_id.neg
      (Complex.ofReal_mem_slitPlane.mpr zero_lt_two))
  have h4 : AnalyticAt ℂ (fun z ↦ 1 - (3 : ℂ) ^ (2 - z)) s :=
    analyticAt_const.sub (analyticAt_const.cpow (analyticAt_const.sub analyticAt_id)
      (Complex.ofReal_mem_slitPlane.mpr (by norm_num)))
  exact (((h1.meromorphicAt.inv).mul h2.meromorphicAt).mul h3.meromorphicAt).mul h4.meromorphicAt

/-- Special value `L(g, 3) = -(7/24) ζ(3)`. -/
@[simp] theorem dombGLFunction_three : dombGLFunction 3 = -(7 / 24 : ℂ) * riemannZeta 3 := by
  rw [dombGLFunction_eq_zeta_mul (by norm_num) (by norm_num)]
  norm_num [riemannZeta_zero]
  have h2 : (2 : ℂ) ^ (-(3 : ℂ)) = 1 / 8 := by
    rw [Complex.cpow_neg, show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; norm_num
  rw [h2, Complex.cpow_neg_one]; ring

/-- The entire analytic continuation of the alternating twist `L*(s) = ∑ (-1)^n a_n n^(-s)`. -/
def dombLStar (s : ℂ) : ℂ :=
  zetaProdAux s * dslope (fun w : ℂ ↦ (2 : ℂ) ^ w) 0 (4 - s) *
    (1 - (2 : ℂ) ^ (-s)) * (1 - (3 : ℂ) ^ (2 - s))

/-- `dombLStar` is entire on `ℂ`. -/
theorem differentiable_dombLStar : Differentiable ℂ dombLStar := by
  unfold dombLStar
  refine (((differentiable_zetaProdAux.mul
    (twoPowSubOneDiv_differentiable.comp (differentiable_const 4 |>.sub differentiable_id))).mul
    (differentiable_const 1 |>.sub (differentiable_neg.const_cpow (Or.inl two_ne_zero)))).mul
    (differentiable_const 1 |>.sub
      ((differentiable_const 2 |>.sub differentiable_id).const_cpow (Or.inl (by norm_num)))))

/-- `dombLStar` is analytic everywhere on `ℂ`. -/
theorem analyticOnNhd_dombLStar : AnalyticOnNhd ℂ dombLStar Set.univ :=
  Complex.analyticOnNhd_univ_iff_differentiable.mpr differentiable_dombLStar

/-- Factorization of `L*(s)` in terms of `riemannZeta` away from `s = 1` and `s = 4`. -/
theorem dombLStar_eq_zeta_mul {s : ℂ} (hs1 : s ≠ 1) (hs4 : s ≠ 4) :
    dombLStar s =
      -riemannZeta s * riemannZeta (s - 3) * (1 - (2 : ℂ) ^ (-s)) *
        (1 - (2 : ℂ) ^ (4 - s)) * (1 - (3 : ℂ) ^ (2 - s)) := by
  have hs4' : 4 - s ≠ 0 := sub_ne_zero.mpr hs4.symm
  rw [dombLStar, zetaProdAux_eq hs1 hs4, twoPowSubOneDiv_ne hs4']; field_simp [hs4']; ring

/-- On `Re s > 4`, the alternating Dirichlet series equals `dombLStar s`. -/
theorem LSeries_alt_dombEisensteinCoeff_eq {s : ℂ} (hs : 4 < s.re) :
    LSeries (fun n ↦ (-1 : ℂ) ^ n * dombEisensteinCoeff n) s = dombLStar s := by
  rw [LSeries_alt_dombEisensteinCoeff_eq_factor hs,
    dombLStar_eq_zeta_mul (fun h ↦ by simp [h] at hs) (fun h ↦ by simp [h] at hs)]

/-- Special value `L*(3) = -(7/24) ζ(3)`. -/
@[simp] theorem dombLStar_three : dombLStar 3 = -(7 / 24 : ℂ) * riemannZeta 3 := by
  rw [dombLStar_eq_zeta_mul (by norm_num) (by norm_num)]
  norm_num [riemannZeta_zero]
  have h2 : (2 : ℂ) ^ (-(3 : ℂ)) = 1 / 8 := by
    rw [Complex.cpow_neg, show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; norm_num
  rw [h2, Complex.cpow_neg_one]; ring

/-- Special value `L*(2) = 0`. -/
@[simp] theorem dombLStar_two : dombLStar 2 = 0 := by
  rw [dombLStar_eq_zeta_mul (by norm_num) (by norm_num)]; simp

/-- Special value `L*(0) = 0`. -/
@[simp] theorem dombLStar_zero : dombLStar 0 = 0 := by
  rw [dombLStar_eq_zeta_mul (by norm_num) (by norm_num)]; simp

private lemma pi_cpow_half_eq_sqrt : (Real.pi : ℂ) ^ (1 / 2 : ℂ) = Real.sqrt Real.pi := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat]

/-- Special value `L*(1) = 7 ζ(3) / (4 π^2)`. -/
@[simp] theorem dombLStar_one : dombLStar 1 = 7 / (4 * (Real.pi : ℂ) ^ 2) * riemannZeta 3 := by
  have hΛ : completedRiemannZeta₀ (-2) = completedRiemannZeta (-2) - 1 / 6 := by
    have h := completedRiemannZeta_eq (-2)
    rw [show (1 : ℂ) - (-2) = 3 by norm_num] at h; linear_combination -h
  have hΛ3 : completedRiemannZeta (-2) = riemannZeta 3 / (2 * Real.pi) := by
    have hζ3 : completedRiemannZeta 3 = riemannZeta 3 * Complex.Gammaℝ 3 := by
      rw [riemannZeta_def_of_ne_zero (by norm_num : (3 : ℂ) ≠ 0),
        div_mul_cancel₀ _ (Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num))]
    have hΓ32 : Complex.Gamma (3 / 2 : ℂ) = Real.sqrt Real.pi / 2 := by
      rw [show (3 / 2 : ℂ) = (1 / 2 : ℂ) + 1 by norm_num,
        Complex.Gamma_add_one (1 / 2) (by norm_num), Complex.Gamma_one_half_eq,
        pi_cpow_half_eq_sqrt]; ring
    have hpi : (Real.pi : ℂ) ^ (-(3 : ℂ) / 2) * Real.sqrt Real.pi = (Real.pi : ℂ)⁻¹ := by
      rw [← pi_cpow_half_eq_sqrt,
        ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
        show -(3 : ℂ) / 2 + 1 / 2 = -1 by norm_num, Complex.cpow_neg_one]
    rw [← completedRiemannZeta_one_sub (-2), show (1 : ℂ) - (-2) = 3 by norm_num, hζ3,
      Complex.Gammaℝ_def, hΓ32]
    calc riemannZeta 3 * ((Real.pi : ℂ) ^ (-(3 : ℂ) / 2) * (Real.sqrt Real.pi / 2))
        = riemannZeta 3 * (((Real.pi : ℂ) ^ (-(3 : ℂ) / 2) * Real.sqrt Real.pi) / 2) := by ring
      _ = riemannZeta 3 / (2 * Real.pi) := by rw [hpi]; ring
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hz : zetaProdAux 1 = -3 * riemannZeta 3 / (4 * (Real.pi : ℂ) ^ 2) := by
    rw [zetaProdAux, show (1 - 3 : ℂ) / 2 = -1 by norm_num, show ((1 : ℂ) + 1) / 2 = 1 by norm_num,
      show (1 : ℂ) - 3 = -2 by norm_num, Complex.cpow_neg_one, Complex.Gamma_one,
      riemannZeta₁_one, hΛ, hΛ3]
    field_simp [hpi]; ring
  have hd : dslope (fun w : ℂ ↦ (2 : ℂ) ^ w) 0 (4 - 1) = 7 / 3 := by
    rw [show (4 - 1 : ℂ) = 3 by norm_num, twoPowSubOneDiv_ne (by norm_num)]; norm_num
  rw [dombLStar, hz, hd, show -(1 : ℂ) = -1 by rfl, Complex.cpow_neg_one,
    show (2 : ℂ) - 1 = 1 by norm_num, Complex.cpow_one]
  field_simp [hpi]; ring

/-- Special value of `L*(s)` at the apparent pole `s = 4`. -/
theorem dombLStar_four :
    dombLStar 4 = -riemannZeta 4 * (1 - (2 : ℂ) ^ (-(4 : ℂ))) *
      (1 - (3 : ℂ) ^ (-2 : ℂ)) * (Real.log 2 : ℂ) := by
  have hΓ52 : Complex.Gamma (5 / 2 : ℂ) = 3 / 4 * Real.sqrt Real.pi := by
    rw [show (5 / 2 : ℂ) = (3 / 2 : ℂ) + 1 by norm_num,
      Complex.Gamma_add_one (3 / 2) (by norm_num), show (3 / 2 : ℂ) = (1 / 2 : ℂ) + 1 by norm_num,
      Complex.Gamma_add_one (1 / 2) (by norm_num), Complex.Gamma_one_half_eq,
      pi_cpow_half_eq_sqrt]; ring
  have hζ₁ : riemannZeta₁ 4 = 3 * riemannZeta 4 := by
    rw [riemannZeta_eq_inv_sub_mul (by norm_num : (4 : ℂ) ≠ 1)]; norm_num; ring
  have hsqrt : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have hz : zetaProdAux 4 = -riemannZeta 4 := by
    rw [zetaProdAux, show ((4 : ℂ) - 3) / 2 = 1 / 2 by norm_num,
      show ((4 : ℂ) + 1) / 2 = 5 / 2 by norm_num, hζ₁, hΓ52, pi_cpow_half_eq_sqrt]
    norm_num; field_simp [hsqrt]
  rw [dombLStar, sub_self, dslope_same, deriv_two_cpow_zero, hz]; norm_num; ring

/-! ### 4. Functional Equation and Completed Mellin Integrand -/

/-- The completed Mellin integrand `Γ(s) (π / √3)^(-s) L*(s + 3)`. -/
@[expose] def dombCompletedLStar (s : ℂ) : ℂ :=
  Complex.Gamma s * ((Real.pi : ℂ) / Real.sqrt 3) ^ (-s) * dombLStar (s + 3)

/-- Definitional unfolding of `dombCompletedLStar`. -/
theorem dombCompletedLStar_def (s : ℂ) :
    dombCompletedLStar s =
      Complex.Gamma s * ((Real.pi : ℂ) / Real.sqrt 3) ^ (-s) * dombLStar (s + 3) :=
  rfl

private lemma Gamma_add_three_eq {s : ℂ} (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) (hs2 : s + 2 ≠ 0) :
    Complex.Gamma (s + 3) = (s + 2) * (s + 1) * s * Complex.Gamma s := by
  rw [show s + 3 = s + 2 + 1 by ring, Complex.Gamma_add_one _ hs2,
    show s + 2 = s + 1 + 1 by ring, Complex.Gamma_add_one _ hs1, Complex.Gamma_add_one _ hs0]; ring

/-- Functional equation of `L*(s)` for every non-integer `s : ℂ`. -/
theorem dombLStar_funcEq {s : ℂ} (hs : ∀ m : ℤ, s ≠ m) :
    Complex.Gamma s * ((Real.pi : ℂ) / Real.sqrt 3) ^ (-s) * dombLStar (s + 3) =
      Complex.Gamma (-s - 2) * ((Real.pi : ℂ) / Real.sqrt 3) ^ (s + 2) * dombLStar (1 - s) := by
  have hs_nat : ∀ n : ℕ, s ≠ -(n : ℂ) := fun n ↦ by simpa using hs (-n)
  have hs3_nat : ∀ n : ℕ, s + 3 ≠ -(n : ℂ) := fun n h ↦
    hs (-(n : ℤ) - 3) (by push_cast; linear_combination h)
  have hs0 : s ≠ 0 := by simpa using hs 0
  have hs1 : s ≠ 1 := by simpa using hs 1
  have hs3_1 : s + 3 ≠ 1 := fun h ↦ hs (-2) (by push_cast; linear_combination h)
  have hs3_4 : s + 3 ≠ 4 := fun h ↦ hs 1 (by push_cast; linear_combination h)
  have h1s_1 : 1 - s ≠ 1 := fun h ↦ hs 0 (by push_cast; linear_combination -h)
  have h1s_4 : 1 - s ≠ 4 := fun h ↦ hs (-3) (by push_cast; linear_combination -h)
  have hs_neg1 : s + 1 ≠ 0 := fun h ↦ hs (-1) (by push_cast; linear_combination h)
  have hs_neg2 : s + 2 ≠ 0 := fun h ↦ hs (-2) (by push_cast; linear_combination h)
  have hms1 : -s - 1 ≠ 0 := fun h ↦ hs (-1) (by push_cast; linear_combination -h)
  have hms2 : -s - 2 ≠ 0 := fun h ↦ hs (-2) (by push_cast; linear_combination -h)
  have hΓ_plus3 := Gamma_add_three_eq hs0 hs_neg1 hs_neg2
  have hΓ_one_sub : Complex.Gamma (1 - s) = -(s * (s + 1) * (s + 2)) * Complex.Gamma (-s - 2) := by
    rw [show 1 - s = (-s - 2) + 3 by ring, Gamma_add_three_eq hms2
      (by rw [show -s - 2 + 1 = -s - 1 by ring]; exact hms1)
      (by rw [show -s - 2 + 2 = -s by ring]; exact neg_ne_zero.mpr hs0)]; ring
  have hsin_ne : Complex.sin (Real.pi * s) ≠ 0 := by
    intro hsin; obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hsin
    exact hs k (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      (by rw [hk, mul_comm]))
  have hΓ_neg2_mul :
      Complex.Gamma (-s - 2) * Complex.Gamma (s + 3) =
        -(Real.pi : ℂ) / Complex.sin (Real.pi * s) := by
    calc Complex.Gamma (-s - 2) * Complex.Gamma (s + 3)
        = (s * (s + 1) * (s + 2) * Complex.Gamma (-s - 2)) * Complex.Gamma s := by
          rw [hΓ_plus3]; ring
      _ = -(Complex.Gamma s * Complex.Gamma (1 - s)) := by rw [hΓ_one_sub]; ring
      _ = -(Real.pi : ℂ) / Complex.sin (Real.pi * s) := by
          rw [Complex.Gamma_mul_Gamma_one_sub s]; ring
  have hζ1 := riemannZeta_one_sub hs_nat hs1
  have hζ2 := riemannZeta_one_sub hs3_nat hs3_1
  rw [show 1 - (s + 3) = -s - 2 by ring, show -(s + 3) = -s - 3 by ring] at hζ2
  have hcos : Complex.cos (Real.pi * (s + 3) / 2) = Complex.sin (Real.pi * s / 2) := by
    rw [show (Real.pi : ℂ) * (s + 3) / 2 = (Real.pi * s / 2 + Real.pi / 2) + Real.pi by ring,
      Complex.cos_add_pi, Complex.cos_add_pi_div_two, neg_neg]
  have hsin2 : Complex.sin (Real.pi * s) =
      2 * Complex.sin (Real.pi * s / 2) * Complex.cos (Real.pi * s / 2) := by
    simpa [mul_div_cancel₀ _ (two_ne_zero' ℂ)] using Complex.sin_two_mul (Real.pi * s / 2)
  have hL1 := dombLStar_eq_zeta_mul hs3_1 hs3_4
  have hL2 := dombLStar_eq_zeta_mul h1s_1 h1s_4
  rw [show s + 3 - 3 = s by ring, show 4 - (s + 3) = 1 - s by ring,
    show 2 - (s + 3) = -1 - s by ring, show -(s + 3) = -s - 3 by ring] at hL1
  rw [show 1 - s - 3 = -s - 2 by ring, show 4 - (1 - s) = s + 3 by ring,
    show 2 - (1 - s) = s + 1 by ring, show -(1 - s) = s - 1 by ring] at hL2
  rw [hL1, hL2, hζ1, hζ2, hcos]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hpi3_pos : (0 : ℝ) < Real.pi / Real.sqrt 3 :=
    div_pos Real.pi_pos (Real.sqrt_pos.mpr (by norm_num))
  have hpow_identity :
      (2 * (Real.pi : ℂ)) ^ (-s) * (2 * (Real.pi : ℂ)) ^ (-s - 3) *
        ((Real.pi : ℂ) / Real.sqrt 3) ^ (s + 2) *
        (2 : ℂ) ^ (s - 1) * (2 : ℂ) ^ (s + 3) * (3 : ℂ) ^ (s + 1) =
      (2 * (Real.pi : ℂ))⁻¹ * ((Real.pi : ℂ) / Real.sqrt 3) ^ (-s) := by
    rw [show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      show (Real.pi : ℂ) / Real.sqrt 3 = ((Real.pi / Real.sqrt 3 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_ofNat 2, ← Complex.ofReal_ofNat 3,
      cpow_ofReal_pos_eq_exp h2pi_pos, cpow_ofReal_pos_eq_exp h2pi_pos,
      cpow_ofReal_pos_eq_exp hpi3_pos, cpow_ofReal_pos_eq_exp hpi3_pos,
      cpow_ofReal_pos_eq_exp zero_lt_two, cpow_ofReal_pos_eq_exp zero_lt_two,
      cpow_ofReal_pos_eq_exp (by norm_num : (0 : ℝ) < 3),
      Real.log_mul two_ne_zero Real.pi_ne_zero,
      Real.log_div Real.pi_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)),
      Real.sqrt_eq_rpow, Real.log_rpow (by norm_num)]
    push_cast
    rw [show (2 * (Real.pi : ℂ))⁻¹ = Complex.exp (-((Real.log 2 : ℂ) + (Real.log Real.pi : ℂ))) by
      rw [Complex.exp_neg, Complex.exp_add, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
        Real.exp_log two_pos, Real.exp_log Real.pi_pos]; norm_num]
    repeat rw [← Complex.exp_add]
    congr 1; ring
  have h2a : 1 - (2 : ℂ) ^ (s - 1) = -(2 : ℂ) ^ (s - 1) * (1 - (2 : ℂ) ^ (1 - s)) := by
    rw [neg_mul, mul_sub, mul_one, ← Complex.cpow_add _ _ two_ne_zero,
      show s - 1 + (1 - s) = 0 by ring, Complex.cpow_zero]; ring
  have h2b : 1 - (2 : ℂ) ^ (s + 3) = -(2 : ℂ) ^ (s + 3) * (1 - (2 : ℂ) ^ (-s - 3)) := by
    rw [neg_mul, mul_sub, mul_one, ← Complex.cpow_add _ _ two_ne_zero,
      show s + 3 + (-s - 3) = 0 by ring, Complex.cpow_zero]; ring
  have h3a : 1 - (3 : ℂ) ^ (s + 1) = -(3 : ℂ) ^ (s + 1) * (1 - (3 : ℂ) ^ (-1 - s)) := by
    rw [neg_mul, mul_sub, mul_one, ← Complex.cpow_add _ _ (by norm_num : (3 : ℂ) ≠ 0),
      show s + 1 + (-1 - s) = 0 by ring, Complex.cpow_zero]; ring
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcancel : (-(Real.pi : ℂ) / Complex.sin (Real.pi * s)) *
      (4 * (Complex.sin (Real.pi * s / 2) * Complex.cos (Real.pi * s / 2))) *
      (2 * (Real.pi : ℂ))⁻¹ = -1 := by
    rw [show 4 * (Complex.sin (Real.pi * s / 2) * Complex.cos (Real.pi * s / 2)) =
        2 * Complex.sin (Real.pi * s) by rw [hsin2]; ring, div_eq_mul_inv]
    calc -(Real.pi : ℂ) * (Complex.sin (Real.pi * s))⁻¹ * (2 * Complex.sin (Real.pi * s)) *
          (2 * (Real.pi : ℂ))⁻¹
        = -((Complex.sin (Real.pi * s))⁻¹ * Complex.sin (Real.pi * s)) *
            ((2 * (Real.pi : ℂ)) * (2 * (Real.pi : ℂ))⁻¹) := by ring
      _ = -1 := by
          rw [inv_mul_cancel₀ hsin_ne, mul_inv_cancel₀ (mul_ne_zero two_ne_zero hpi)]; ring
  rw [h2a, h2b, h3a]
  calc Complex.Gamma s * ((Real.pi : ℂ) / Real.sqrt 3) ^ (-s) *
        (-riemannZeta (s + 3) * riemannZeta s * (1 - (2 : ℂ) ^ (-s - 3)) *
          (1 - (2 : ℂ) ^ (1 - s)) * (1 - (3 : ℂ) ^ (-1 - s)))
      = -1 * (Complex.Gamma s * riemannZeta s * riemannZeta (s + 3) *
          (1 - (2 : ℂ) ^ (-s - 3)) * (1 - (2 : ℂ) ^ (1 - s)) * (1 - (3 : ℂ) ^ (-1 - s)) *
          ((Real.pi : ℂ) / Real.sqrt 3) ^ (-s)) := by ring
    _ = (-(Real.pi : ℂ) / Complex.sin (Real.pi * s)) *
          (4 * (Complex.sin (Real.pi * s / 2) * Complex.cos (Real.pi * s / 2))) *
          (2 * (Real.pi : ℂ))⁻¹ *
          (Complex.Gamma s * riemannZeta s * riemannZeta (s + 3) *
            (1 - (2 : ℂ) ^ (-s - 3)) * (1 - (2 : ℂ) ^ (1 - s)) * (1 - (3 : ℂ) ^ (-1 - s)) *
            ((Real.pi : ℂ) / Real.sqrt 3) ^ (-s)) := by rw [hcancel]
    _ = Complex.Gamma (-s - 2) * ((Real.pi : ℂ) / Real.sqrt 3) ^ (s + 2) *
          (-(2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * Complex.cos (Real.pi * s / 2) *
            riemannZeta s) *
            (2 * (2 * (Real.pi : ℂ)) ^ (-s - 3) * Complex.Gamma (s + 3) *
              Complex.sin (Real.pi * s / 2) * riemannZeta (s + 3)) *
            (-(2 : ℂ) ^ (s - 1) * (1 - (2 : ℂ) ^ (1 - s))) *
            (-(2 : ℂ) ^ (s + 3) * (1 - (2 : ℂ) ^ (-s - 3))) *
            (-(3 : ℂ) ^ (s + 1) * (1 - (3 : ℂ) ^ (-1 - s)))) := by
        rw [← hΓ_neg2_mul]
        calc (Complex.Gamma (-s - 2) * Complex.Gamma (s + 3)) *
              (4 * (Complex.sin (Real.pi * s / 2) * Complex.cos (Real.pi * s / 2))) *
              (2 * (Real.pi : ℂ))⁻¹ *
              (Complex.Gamma s * riemannZeta s * riemannZeta (s + 3) *
                (1 - (2 : ℂ) ^ (-s - 3)) * (1 - (2 : ℂ) ^ (1 - s)) * (1 - (3 : ℂ) ^ (-1 - s)) *
                ((Real.pi : ℂ) / Real.sqrt 3) ^ (-s))
            = Complex.Gamma (-s - 2) * Complex.Gamma (s + 3) * Complex.Gamma s *
                riemannZeta s * riemannZeta (s + 3) *
                (4 * Complex.sin (Real.pi * s / 2) * Complex.cos (Real.pi * s / 2)) *
                (1 - (2 : ℂ) ^ (-s - 3)) * (1 - (2 : ℂ) ^ (1 - s)) * (1 - (3 : ℂ) ^ (-1 - s)) *
                ((2 * (Real.pi : ℂ))⁻¹ * ((Real.pi : ℂ) / Real.sqrt 3) ^ (-s)) := by ring
          _ = _ := by rw [← hpow_identity]; ring

/-- Symmetry of the completed Mellin integrand under `s ↦ -s - 2`. -/
theorem dombCompletedLStar_funcEq {s : ℂ} (hs : ∀ m : ℤ, s ≠ m) :
    dombCompletedLStar s = dombCompletedLStar (-s - 2) := by
  rw [dombCompletedLStar, dombCompletedLStar, show -(-s - 2) = s + 2 by ring,
    show -s - 2 + 3 = 1 - s by ring]
  exact dombLStar_funcEq hs

/-- `dombCompletedLStar` is analytic away from the nonpositive integers. -/
theorem analyticAt_dombCompletedLStar {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) :
    AnalyticAt ℂ dombCompletedLStar s := by
  have hpow : AnalyticAt ℂ (fun z : ℂ ↦ ((Real.pi : ℂ) / Real.sqrt 3) ^ (-z)) s :=
    analyticAt_const.cpow analyticAt_id.neg pi_div_sqrt_three_mem_slitPlane
  have hL : AnalyticAt ℂ (fun z : ℂ ↦ dombLStar (z + 3)) s :=
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr
      (differentiable_dombLStar.comp (differentiable_id.add_const 3))) s (Set.mem_univ s)
  exact ((Complex.analyticAt_Gamma hs).mul hpow).mul hL

/-- `dombCompletedLStar` is meromorphic on `ℂ`. -/
theorem meromorphic_dombCompletedLStar : Meromorphic dombCompletedLStar := by
  intro s
  have hΓ : MeromorphicAt Complex.Gamma s := by
    have hinv : AnalyticAt ℂ (fun z ↦ (Complex.Gamma z)⁻¹) s :=
      (Complex.analyticOnNhd_univ_iff_differentiable.mpr Complex.differentiable_one_div_Gamma)
        s (Set.mem_univ s)
    convert hinv.meromorphicAt.inv using 1
    ext z; simp
  have hpow : AnalyticAt ℂ (fun z : ℂ ↦ ((Real.pi : ℂ) / Real.sqrt 3) ^ (-z)) s :=
    analyticAt_const.cpow analyticAt_id.neg pi_div_sqrt_three_mem_slitPlane
  have hL : AnalyticAt ℂ (fun z : ℂ ↦ dombLStar (z + 3)) s :=
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr
      (differentiable_dombLStar.comp (differentiable_id.add_const 3))) s (Set.mem_univ s)
  exact (hΓ.mul hpow.meromorphicAt).mul hL.meromorphicAt

/-- Residue of `dombCompletedLStar` at `s = 0` is `-(7/24) ζ(3)`. -/
theorem tendsto_self_mul_dombCompletedLStar_zero :
    Tendsto (fun s ↦ s * dombCompletedLStar s) (𝓝[≠] 0) (𝓝 (-(7 / 24 : ℂ) * riemannZeta 3)) := by
  have h1 := Complex.tendsto_self_mul_Gamma_nhds_zero
  have h2 : Tendsto (fun s : ℂ ↦ ((Real.pi : ℂ) / Real.sqrt 3) ^ (-s)) (𝓝[≠] 0) (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds <| by
      simpa using (continuousAt_id.neg.const_cpow (Or.inl pi_div_sqrt_three_ne_zero)).tendsto
        (x := (0 : ℂ))
  have h3 : Tendsto (fun s : ℂ ↦ dombLStar (s + 3)) (𝓝[≠] 0)
      (𝓝 (-(7 / 24 : ℂ) * riemannZeta 3)) := tendsto_nhdsWithin_of_tendsto_nhds <| by
    have hc : Continuous (fun s : ℂ ↦ dombLStar (s + 3)) :=
      differentiable_dombLStar.continuous.comp (continuous_id.add continuous_const)
    simpa [dombLStar_three] using hc.tendsto 0
  simpa only [mul_assoc, one_mul, dombCompletedLStar] using (h1.mul (h2.mul h3))

/-- Because `L*(2) = 0`, `dombCompletedLStar` has a finite limit at `s = -1`. -/
theorem tendsto_dombCompletedLStar_neg_one :
    ∃ L : ℂ, Tendsto dombCompletedLStar (𝓝[≠] (-1)) (𝓝 L) := by
  let F : ℂ → ℂ := fun s ↦ Complex.Gamma (s + 2) / s *
    ((Real.pi : ℂ) / Real.sqrt 3) ^ (-s) * dslope (fun z ↦ dombLStar (z + 3)) (-1) s
  have hF_cont : ContinuousAt F (-1) := by
    have hΓ : ContinuousAt (fun s : ℂ ↦ Complex.Gamma (s + 2)) (-1) :=
      (Complex.differentiableAt_Gamma _ fun n h ↦ by
        have := congr_arg Complex.re h
        simp only [Complex.add_re, Complex.neg_re, Complex.one_re, Complex.re_ofNat,
          Complex.natCast_re] at this
        linarith [Nat.cast_nonneg (α := ℝ) n]).continuousAt.comp (by fun_prop)
    have hd : ContinuousAt (dslope (fun z : ℂ ↦ dombLStar (z + 3)) (-1)) (-1) :=
      continuousAt_dslope_same.mpr
        (differentiable_dombLStar.comp (differentiable_id.add_const 3) (-1))
    exact (((hΓ.div continuousAt_id (by norm_num)).mul
      (continuousAt_id.neg.const_cpow (Or.inl pi_div_sqrt_three_ne_zero))).mul hd)
  refine ⟨F (-1), (hF_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0))] with s hs1 hs0
  have hs1_ne : s ≠ -1 := Set.mem_compl_singleton_iff.mp hs1
  have hs1' : s + 1 ≠ 0 := fun h ↦ hs1_ne (by linear_combination h)
  have hΓ : Complex.Gamma s = Complex.Gamma (s + 2) / (s * (s + 1)) := by
    rw [show s + 2 = s + 1 + 1 by ring, Complex.Gamma_add_one _ hs1', Complex.Gamma_add_one _ hs0]
    field_simp [hs0, hs1']
  have hds : dslope (fun z : ℂ ↦ dombLStar (z + 3)) (-1) s = dombLStar (s + 3) / (s + 1) := by
    rw [dslope_of_ne _ hs1_ne, slope_def_field, show (-1 : ℂ) + 3 = 2 by norm_num, dombLStar_two,
      sub_zero, sub_neg_eq_add]
  simp only [F, dombCompletedLStar, hΓ, hds]
  field_simp [hs0, hs1']

/-- Residue of `dombCompletedLStar` at `s = -1` is `0`. -/
theorem tendsto_add_one_mul_dombCompletedLStar_neg_one :
    Tendsto (fun s ↦ (s + 1) * dombCompletedLStar s) (𝓝[≠] (-1)) (𝓝 0) := by
  obtain ⟨L, hL⟩ := tendsto_dombCompletedLStar_neg_one
  have h0 : Tendsto (fun s : ℂ ↦ s + 1) (𝓝[≠] (-1)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds <| by
      have hc : Continuous (fun s : ℂ ↦ s + 1) := continuous_id.add continuous_const
      simpa using hc.tendsto (-1)
  simpa using h0.mul hL

/-- Residue of `dombCompletedLStar` at `s = -2` is `(7/24) ζ(3)`. -/
theorem tendsto_add_two_mul_dombCompletedLStar_neg_two :
    Tendsto (fun s ↦ (s + 2) * dombCompletedLStar s) (𝓝[≠] (-2))
      (𝓝 ((7 / 24 : ℂ) * riemannZeta 3)) := by
  let F : ℂ → ℂ := fun s ↦ Complex.Gamma (s + 3) / (s * (s + 1)) *
    ((Real.pi : ℂ) / Real.sqrt 3) ^ (-s) * dombLStar (s + 3)
  have hF_tend : Tendsto F (𝓝 (-2)) (𝓝 ((7 / 24 : ℂ) * riemannZeta 3)) := by
    have hΓ : ContinuousAt (fun s : ℂ ↦ Complex.Gamma (s + 3)) (-2) :=
      (Complex.differentiableAt_Gamma _ fun n h ↦ by
        have := congr_arg Complex.re h
        simp only [Complex.add_re, Complex.neg_re, Complex.re_ofNat, Complex.natCast_re] at this
        linarith [Nat.cast_nonneg (α := ℝ) n]).continuousAt.comp (by fun_prop)
    have hcont : ContinuousAt F (-2) :=
      ((hΓ.div (by fun_prop) (by norm_num)).mul
        (continuousAt_id.neg.const_cpow (Or.inl pi_div_sqrt_three_ne_zero))).mul
        (differentiable_dombLStar.continuous.comp (continuous_id.add continuous_const)).continuousAt
    have hsqrt3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hval : F (-2) = (7 / 24 : ℂ) * riemannZeta 3 := by
      simp only [F, show (-2 : ℂ) + 3 = 1 by norm_num, Complex.Gamma_one, dombLStar_one, neg_neg]
      rw [show ((Real.pi : ℂ) / Real.sqrt 3) ^ (2 : ℂ) = (Real.pi : ℂ) ^ 2 / 3 by
        rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast, div_pow, hsqrt3]]
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]; ring
    simpa [hval] using hcont.tendsto
  refine (hF_tend.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (eventually_ne_nhds (by norm_num : (-2 : ℂ) ≠ 0)),
    nhdsWithin_le_nhds (eventually_ne_nhds (by norm_num : (-2 : ℂ) ≠ -1))] with s hs2 hs0 hs1
  have hs1' : s + 1 ≠ 0 := fun h ↦ hs1 (by linear_combination h)
  have hs2' : s + 2 ≠ 0 := fun h ↦ Set.mem_compl_singleton_iff.mp hs2 (by linear_combination h)
  simp only [F, dombCompletedLStar, Gamma_add_three_eq hs0 hs1' hs2']
  field_simp [hs0, hs1']

/-! ### 5. Vertical-Strip Bounds for `riemannZeta`, `dombLStar`, and `dombCompletedLStar` -/

private lemma exists_norm_evenKernel_zero_sub_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ p : ℝ, 0 < p ∧
      ∀ u ∈ Ioi (1 : ℝ), ‖HurwitzZeta.evenKernel 0 u - 1‖ ≤ C * Real.exp (-p * u ^ (1 : ℝ)) := by
  obtain ⟨p, hp, hO⟩ := HurwitzZeta.isBigO_atTop_evenKernel_sub 0
  simp only [↓reduceIte] at hO
  obtain ⟨C₀, hC₀⟩ := Asymptotics.isBigO_iff.mp hO
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hC₀
  set R := max R₀ 1
  have hcont : ContinuousOn (fun u : ℝ ↦ ‖HurwitzZeta.evenKernel 0 u - 1‖) (Icc 1 R) :=
    ((HurwitzZeta.continuousOn_evenKernel 0).mono (fun _ (hx : _ ∈ Icc 1 R) ↦
      lt_of_lt_of_le zero_lt_one hx.1) |>.sub continuousOn_const).norm
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max (max C₀ 0) (M * Real.exp (p * R)), by positivity, p, hp, fun u (hu : 1 < u) ↦ ?_⟩
  rw [Real.rpow_one]
  by_cases huR : R ≤ u
  · have hbound := hR₀ u ((le_max_left R₀ 1).trans huR)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_right
      ((le_max_left C₀ 0).trans (le_max_left _ _)) (Real.exp_pos _).le)
  · have huIcc : u ∈ Icc 1 R := ⟨hu.le, (not_le.mp huR).le⟩
    have hM' : ‖HurwitzZeta.evenKernel 0 u - 1‖ ≤ M :=
      (le_abs_self _).trans (by simpa using hM u huIcc)
    have h1 : (1 : ℝ) ≤ Real.exp (p * R) * Real.exp (-p * u) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [huIcc.2])
    calc ‖HurwitzZeta.evenKernel 0 u - 1‖ ≤ M * 1 := by simpa using hM'
      _ ≤ M * (Real.exp (p * R) * Real.exp (-p * u)) :=
          mul_le_mul_of_nonneg_left h1 ((norm_nonneg _).trans hM')
      _ ≤ max (max C₀ 0) (M * Real.exp (p * R)) * Real.exp (-p * u) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private lemma orderLE_completedRiemannZeta₀ : TauCeti.OrderLE completedRiemannZeta₀ 1 := by
  obtain ⟨C, hC, p, hp, hf⟩ := exists_norm_evenKernel_zero_sub_le
  have hf' : ∀ u ∈ Ioi (1 : ℝ),
      ‖(HurwitzZeta.evenKernel 0 u : ℂ) - 1‖ ≤ C * Real.exp (-p * u ^ (1 : ℝ)) := by
    intro u hu
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
    exact hf u hu
  have hP := (HurwitzZeta.hurwitzEvenFEPair 0).orderLE_Λ₀_of_norm_sub_le_exp_neg_mul_rpow
    hC hp zero_lt_one hC hp zero_lt_one
    (fun u hu ↦ by simpa [HurwitzZeta.hurwitzEvenFEPair] using hf' u hu)
    (fun u hu ↦ by
      simpa [HurwitzZeta.hurwitzEvenFEPair, HurwitzZeta.evenKernel_eq_cosKernel_of_zero] using
        hf' u hu)
  have heq : completedRiemannZeta₀ =
      fun s : ℂ ↦ (1 / 2 : ℂ) * (HurwitzZeta.hurwitzEvenFEPair 0).Λ₀ ((1 / 2 : ℂ) * s + 0) := by
    ext s; rw [completedRiemannZeta₀, HurwitzZeta.completedHurwitzZetaEven₀]; ring_nf
  rw [heq]
  exact (hP.comp_mul_add (1 / 2) 0).const_mul (1 / 2)

private lemma orderLE_riemannZeta₁ : TauCeti.OrderLE riemannZeta₁ 1 := by
  have hΛ : TauCeti.OrderLE
      (fun w : ℂ ↦ ((w - 1) * w * completedRiemannZeta₀ w + 1) * (Real.pi : ℂ) ^ (w / 2)) 1 := by
    have hp1 : TauCeti.OrderLE (fun w : ℂ ↦ (w - 1) * w) 1 := by
      convert (Polynomial.orderLE_eval ((Polynomial.X - 1) * Polynomial.X)).mono zero_le_one using 1
      ext w; simp
    have hpi : TauCeti.OrderLE (fun w : ℂ ↦ (Real.pi : ℂ) ^ (w / 2)) 1 := by
      have heq : (fun w : ℂ ↦ (Real.pi : ℂ) ^ (w / 2)) =
          fun w ↦ Complex.exp ((Real.log Real.pi / 2 : ℂ) * w) := by
        ext w; rw [cpow_ofReal_pos_eq_exp Real.pi_pos]; congr 1; ring
      rw [heq]; exact TauCeti.orderLE_cexp_mul _
    exact (((hp1.mul orderLE_completedRiemannZeta₀).add (TauCeti.orderLE_const 1 1)).mul hpi)
  have hΓ : TauCeti.OrderLE (fun w : ℂ ↦ (Complex.Gamma (w / 2 + 1))⁻¹) 1 := by
    have h0 := TauCeti.orderLE_one_of_norm_le_exp_mul_log Complex.norm_inv_Gamma_le_exp_mul_log
    simpa [div_eq_mul_inv, mul_comm] using h0.comp_mul_add (1 / 2) 1
  refine (Asymptotics.IsBigO.of_bound 1 ?_).orderLE ((hΛ.mul hΓ).const_mul (1 / 2 : ℂ))
  filter_upwards [eventually_cobounded_le_norm (2 : ℝ)] with w hw
  have hw1 : w ≠ 1 := fun h ↦ by rw [h, norm_one] at hw; linarith
  have hw1' : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
  have hζ := riemannZeta_eq_mul_completedRiemannZeta₀ w
  have hζ₁ : riemannZeta₁ w = (w - 1) * riemannZeta w := by
    rw [riemannZeta_eq_inv_sub_mul hw1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hw1), one_mul]
  have hpi_inv : ((Real.pi : ℂ) ^ (-w / 2))⁻¹ = (Real.pi : ℂ) ^ (w / 2) := by
    rw [← Complex.cpow_neg, neg_div, neg_neg]
  have hnum : (w - 1) * (w * completedRiemannZeta₀ w - 1 - w / (1 - w)) =
      (w - 1) * w * completedRiemannZeta₀ w + 1 := by field_simp [hw1']; ring
  rw [hζ₁, hζ, div_eq_mul_inv, mul_inv, mul_inv, ← mul_assoc, ← hnum, hpi_inv]
  refine le_of_eq ?_; simp only [one_mul]; congr 1; ring

private lemma norm_riemannZeta_le_of_three_half_le_re {s : ℂ} (hs : (3 / 2 : ℝ) ≤ s.re) :
    ‖riemannZeta s‖ ≤ (riemannZeta (3 / 2 : ℝ)).re := by
  have hs1 : 1 < s.re := by linarith
  have h32 : 1 < ((3 / 2 : ℝ) : ℂ).re := by norm_num
  rw [zeta_eq_tsum_one_div_nat_cpow hs1]
  have hsum32 : Summable fun n : ℕ ↦ ‖1 / (n : ℂ) ^ ((3 / 2 : ℝ) : ℂ)‖ :=
    ((Complex.summable_one_div_nat_cpow).mpr h32).norm
  have hbound : ‖∑' n : ℕ, 1 / (n : ℂ) ^ s‖ ≤
      ∑' n : ℕ, ‖1 / (n : ℂ) ^ ((3 / 2 : ℝ) : ℂ)‖ := by
    refine (norm_tsum_le_tsum_norm (((Complex.summable_one_div_nat_cpow).mpr hs1).norm)).trans ?_
    refine Summable.tsum_le_tsum (fun n ↦ ?_)
      (((Complex.summable_one_div_nat_cpow).mpr hs1).norm) hsum32
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Complex.zero_cpow (Complex.ne_zero_of_one_lt_re hs1)]
    · have hn0 : 0 < n := Nat.pos_of_ne_zero hn
      rw [norm_div, norm_one, norm_div, norm_one, Complex.norm_natCast_cpow_of_pos hn0,
        Complex.norm_natCast_cpow_of_pos hn0, Complex.ofReal_re]
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn0) _)
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn0) hs)
  refine hbound.trans_eq ?_
  rw [zeta_eq_tsum_one_div_nat_cpow h32,
    Complex.re_tsum ((Complex.summable_one_div_nat_cpow).mpr h32)]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn0 : 0 < n := Nat.pos_of_ne_zero hn
    rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos hn0, Complex.ofReal_re,
      ← Complex.ofReal_one, ← Complex.ofReal_natCast,
      ← Complex.ofReal_cpow (Nat.cast_nonneg n), ← Complex.ofReal_div, Complex.ofReal_re]

private lemma norm_sin_le_exp_abs_im (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin]
  have h1 : ‖Complex.exp (z * I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, Complex.mul_I_re]; exact Real.exp_le_exp.mpr (neg_le_abs z.im)
  have h2 : ‖Complex.exp (-z * I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, neg_mul, Complex.neg_re, Complex.mul_I_re, neg_neg]
    exact Real.exp_le_exp.mpr (le_abs_self z.im)
  calc ‖(Complex.exp (-z * I) - Complex.exp (z * I)) * I / 2‖
      = ‖Complex.exp (-z * I) - Complex.exp (z * I)‖ / 2 := by
        rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
    _ ≤ (‖Complex.exp (-z * I)‖ + ‖Complex.exp (z * I)‖) / 2 := by gcongr; exact norm_sub_le _ _
    _ ≤ (Real.exp |z.im| + Real.exp |z.im|) / 2 := by gcongr
    _ = Real.exp |z.im| := by ring

private lemma neg_im_mul_arg_add_le_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    -w.im * w.arg + (Real.pi / 2) * |w.im| ≤ (Real.pi / 2) * w.re := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have harg_abs : |w.arg| ≤ Real.pi / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr hw.le
  have him_arg : w.im * w.arg = |w.im| * |w.arg| := by
    rcases le_or_gt 0 w.im with him | him
    · rw [abs_of_nonneg him, abs_of_nonneg (Complex.arg_nonneg_iff.mpr him)]
    · rw [abs_of_neg him, abs_of_neg (Complex.arg_neg_iff.mpr him)]; ring
  have hsin := Real.mul_le_sin (sub_nonneg.mpr harg_abs) (sub_le_self _ (abs_nonneg _))
  rw [Real.sin_pi_div_two_sub, Real.cos_abs, Complex.cos_arg hw0] at hsin
  have hmul : Real.pi / 2 - |w.arg| ≤ (Real.pi / 2) * (w.re / ‖w‖) :=
    calc Real.pi / 2 - |w.arg|
        = (Real.pi / 2) * (2 / Real.pi * (Real.pi / 2 - |w.arg|)) := by field_simp [Real.pi_ne_zero]
      _ ≤ (Real.pi / 2) * (w.re / ‖w‖) := mul_le_mul_of_nonneg_left hsin Real.pi_div_two_pos.le
  calc -w.im * w.arg + (Real.pi / 2) * |w.im|
      = |w.im| * (Real.pi / 2 - |w.arg|) := by rw [neg_mul, him_arg]; ring
    _ ≤ |w.im| * ((Real.pi / 2) * (w.re / ‖w‖)) := mul_le_mul_of_nonneg_left hmul (abs_nonneg _)
    _ = (Real.pi / 2) * w.re * (|w.im| / ‖w‖) := by ring
    _ ≤ (Real.pi / 2) * w.re * 1 := mul_le_mul_of_nonneg_left
        ((div_le_one (norm_pos_iff.mpr hw0)).mpr (Complex.abs_im_le_norm w))
        (mul_nonneg Real.pi_div_two_pos.le hw.le)
    _ = (Real.pi / 2) * w.re := mul_one _

private lemma hasVerticalStripGrowth_riemannZeta_left {a : ℝ} (ha : a ≤ -1 / 2) :
    ∃ C > 0, ∀ s : ℂ, s.re ∈ Set.Icc a (-1 / 2) → 1 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ C * (1 + |s.im|) ^ (1 / 2 - a) := by
  set K : ℝ := 2 / (1 - Real.cos (Real.pi / 2)) ^ 3
  have hK : 0 ≤ K := by norm_num [K, Real.cos_pi_div_two]
  set CΓ : ℝ := Real.exp (-(3 / 2) + Real.log (2 * Real.pi) / 2 + K +
    Real.pi / 2 * (1 - a)) * (2 + |1 - a|) ^ (1 / 2 - a)
  set Cz : ℝ := |(riemannZeta (3 / 2 : ℝ)).re| + 1
  set C2pi : ℝ := 2 * max ((2 * Real.pi) ^ (a - 1)) ((2 * Real.pi) ^ (-(3 / 2 : ℝ)))
  refine ⟨C2pi * CΓ * Cz, by positivity, fun s hs hsim ↦ ?_⟩
  have him_ne : s.im ≠ 0 := fun h ↦ by simp [h] at hsim; linarith
  have h1s_nat : ∀ n : ℕ, 1 - s ≠ -(n : ℂ) :=
    fun n h ↦ him_ne (by simpa using congr_arg Complex.im h)
  have h1s_ne_one : 1 - s ≠ 1 :=
    fun h ↦ him_ne (by simpa using congr_arg Complex.im h)
  have hfe := riemannZeta_one_sub h1s_nat h1s_ne_one
  rw [sub_sub_cancel] at hfe
  set w : ℂ := 1 - s
  have hw_re : 3 / 2 ≤ w.re ∧ w.re ≤ 1 - a := by
    simp only [w, Complex.sub_re, Complex.one_re]; constructor <;> linarith [hs.1, hs.2]
  have hw_pos : 0 < w.re := by linarith [hw_re.1]
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw_pos
  have hw_norm1 : 1 ≤ ‖w‖ := le_trans (by norm_num) (hw_re.1.trans (Complex.re_le_norm w))
  have hw_im : |w.im| = |s.im| := by simp [w]
  have hlog_bound := (abs_le.mp (TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := w)
    (δ := Real.pi / 2) Real.pi_div_two_pos (by linarith [Real.pi_pos])
    (by have := Complex.abs_arg_le_pi_div_two_iff.mpr hw_pos.le; linarith) hw0)).2
  have harg_bound := neg_im_mul_arg_add_le_of_re_pos hw_pos
  rw [hw_im] at harg_bound
  have hw_norm_le : ‖w‖ ≤ (2 + |1 - a|) * (1 + |s.im|) := by
    have h1 := Complex.norm_le_abs_re_add_abs_im w; rw [hw_im] at h1
    have hre_abs : |w.re| ≤ |1 - a| := abs_le.mpr
      ⟨by linarith [hw_pos, abs_nonneg (1 - a)], by linarith [hw_re.2, le_abs_self (1 - a)]⟩
    nlinarith [abs_nonneg (1 - a), abs_nonneg s.im]
  have hmain_log : Real.log ‖Complex.Gamma w‖ + Real.pi / 2 * |s.im| ≤
      (1 / 2 - a) * Real.log ((2 + |1 - a|) * (1 + |s.im|)) +
        (-(3 / 2) + Real.log (2 * Real.pi) / 2 + K + Real.pi / 2 * (1 - a)) := by
    have hK' : 2 / ((1 - Real.cos (Real.pi / 2)) ^ 3 * ‖w‖) ≤ K := by
      rw [← div_div]; exact div_le_self hK hw_norm1
    have h2 : (w.re - 1 / 2) * Real.log ‖w‖ ≤
        (1 / 2 - a) * Real.log ((2 + |1 - a|) * (1 + |s.im|)) :=
      mul_le_mul (by linarith [hw_re.2]) (Real.log_le_log (by linarith) hw_norm_le)
        (Real.log_nonneg hw_norm1) (by linarith)
    have hpi_re : Real.pi / 2 * w.re - w.re ≤ Real.pi / 2 * (1 - a) - 3 / 2 := by
      nlinarith [hw_re.1, hw_re.2, Real.two_le_pi]
    linarith
  have hΓ_bound : ‖Complex.Gamma w‖ * Real.exp (Real.pi / 2 * |s.im|) ≤
      CΓ * (1 + |s.im|) ^ (1 / 2 - a) := by
    have hexp := Real.exp_le_exp.mpr hmain_log
    rw [Real.exp_add, Real.exp_log (norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hw_pos)),
      Real.exp_add, mul_comm (1 / 2 - a), ← Real.rpow_def_of_pos (by positivity),
      Real.mul_rpow (by positivity) (by positivity)] at hexp
    refine hexp.trans_eq ?_; dsimp only [CΓ]; ring
  have hζ_right : ‖riemannZeta w‖ ≤ Cz :=
    (norm_riemannZeta_le_of_three_half_le_re hw_re.1).trans ((le_abs_self _).trans (by linarith))
  have h2pi_pow : ‖(2 : ℂ) * (2 * Real.pi : ℂ) ^ (-w)‖ ≤ C2pi := by
    rw [norm_mul, Complex.norm_two, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos (mul_pos two_pos Real.pi_pos)]
    have hre : (-w).re = s.re - 1 := by simp [w]
    rw [hre]
    exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le
      (by linarith [Real.two_le_pi]) (by linarith [hs.2])).trans (le_max_right _ _)) zero_le_two
  have hcos : ‖Complex.cos (Real.pi * w / 2)‖ ≤ Real.exp (Real.pi / 2 * |s.im|) := by
    rw [show (Real.pi : ℂ) * w / 2 = Real.pi / 2 - Real.pi * s / 2 by simp [w]; ring,
      Complex.cos_pi_div_two_sub]
    refine (norm_sin_le_exp_abs_im _).trans_eq ?_
    rw [show (Real.pi : ℂ) * s / 2 = ((Real.pi / 2 : ℝ) : ℂ) * s by push_cast; ring,
      Complex.im_ofReal_mul, abs_mul, abs_of_pos Real.pi_div_two_pos]
  rw [hfe]
  calc ‖2 * (2 * Real.pi : ℂ) ^ (-w) * Complex.Gamma w * Complex.cos (Real.pi * w / 2) *
        riemannZeta w‖
      = ‖2 * (2 * Real.pi : ℂ) ^ (-w)‖ *
          (‖Complex.Gamma w‖ * ‖Complex.cos (Real.pi * w / 2)‖) * ‖riemannZeta w‖ := by
        simp only [norm_mul]; ring
    _ ≤ C2pi * (‖Complex.Gamma w‖ * Real.exp (Real.pi / 2 * |s.im|)) * Cz := by gcongr
    _ ≤ C2pi * (CΓ * (1 + |s.im|) ^ (1 / 2 - a)) * Cz := by gcongr
    _ = C2pi * CΓ * Cz * (1 + |s.im|) ^ (1 / 2 - a) := by ring

private lemma norm_add_two_cube_inv_le {w : ℂ} (hw : w.re ∈ Set.Icc (-1 / 2 : ℝ) (3 / 2)) :
    ‖((w + 2) ^ 3)⁻¹‖ ≤ 8 / (1 + |w.im|) ^ 3 := by
  have hre : 3 / 2 ≤ w.re + 2 := by linarith [hw.1]
  have hsq : (1 / 2 * (1 + |w.im|)) ^ 2 ≤ ‖w + 2‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.re_ofNat, Complex.add_im, Complex.im_ofNat, add_zero]
    have h1 : (3 / 2 : ℝ) ^ 2 ≤ (w.re + 2) ^ 2 := by nlinarith
    have h2 : (1 / 4 : ℝ) * (1 + |w.im|) ^ 2 ≤ (3 / 2) ^ 2 + w.im ^ 2 := by
      have : |w.im| ^ 2 = w.im ^ 2 := sq_abs w.im; nlinarith [sq_nonneg (|w.im| - 1 / 3)]
    nlinarith
  have hpow : (1 / 8 : ℝ) * (1 + |w.im|) ^ 3 ≤ ‖w + 2‖ ^ 3 :=
    calc (1 / 8 : ℝ) * (1 + |w.im|) ^ 3 = (1 / 2 * (1 + |w.im|)) ^ 3 := by ring
      _ ≤ ‖w + 2‖ ^ 3 := pow_le_pow_left₀ (by positivity)
          (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq) 3
  rw [norm_inv, norm_pow]
  exact (inv_anti₀ (by positivity) hpow).trans_eq (by field_simp)

private lemma hasVerticalStripGrowth_riemannZeta_critical :
    ∃ C > 0, ∀ s : ℂ, s.re ∈ Set.Icc (-1 / 2 : ℝ) (3 / 2) → 1 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ C * (1 + |s.im|) ^ (2 : ℝ) := by
  let f : ℂ → ℂ := fun w ↦ riemannZeta₁ w * ((w + 2) ^ 3)⁻¹
  have hdiff_open : DifferentiableOn ℂ f {w : ℂ | (-1 : ℝ) < w.re} := fun w (hw : -1 < w.re) ↦ by
    have hw2 : (w + 2) ^ 3 ≠ 0 := pow_ne_zero 3 fun h ↦ by
      have hre := congr_arg Complex.re h
      simp only [Complex.add_re, Complex.re_ofNat, Complex.zero_re] at hre; linarith
    exact ((differentiable_riemannZeta₁ w).mul
      (((differentiableAt_id.add_const 2).pow 3).inv hw2)).differentiableWithinAt
  have hcl_sub : closure (Complex.re ⁻¹' Ioo (-1 / 2 : ℝ) (3 / 2)) ⊆ {w : ℂ | (-1 : ℝ) < w.re} :=
    ((isClosed_Icc (a := (-1 / 2 : ℝ)) (b := 3 / 2)).preimage
      Complex.continuous_re).closure_subset_iff.mpr (fun _ (hw : _ ∈ Complex.re ⁻¹' Ioo _ _) ↦
        ⟨hw.1.le, hw.2.le⟩) |>.trans fun (w : ℂ) (hw : w.re ∈ Icc _ _) ↦ by
          change -1 < w.re; linarith [hw.1]
  have hd : DiffContOnCl ℂ f (Complex.re ⁻¹' Ioo (-1 / 2 : ℝ) (3 / 2)) :=
    ⟨hdiff_open.mono fun _ hw ↦ hcl_sub (subset_closure hw), hdiff_open.continuousOn.mono hcl_sub⟩
  have hfin : TauCeti.IsFiniteOrder f := by
    refine orderLE_riemannZeta₁.isFiniteOrder.of_isBigO (Asymptotics.IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_cobounded_le_norm (3 : ℝ)] with w hw
    have hw2 : 1 ≤ ‖w + 2‖ := by
      have htri := norm_sub_le (w + 2) 2; rw [add_sub_cancel_right] at htri
      linarith [show ‖(2 : ℂ)‖ = 2 by simp]
    simpa [f, norm_mul] using
      mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ hw2))
  have hcomp_line : ∀ r : ℝ, -1 < r →
      ∃ C : ℝ, ∀ w : ℂ, w.re = r → |w.im| ≤ 1 → ‖f w‖ ≤ C := fun r hr ↦ by
    have hK : IsCompact ((fun t : ℝ ↦ (r : ℂ) + t * I) '' Icc (-1 : ℝ) 1) :=
      isCompact_Icc.image (by fun_prop)
    have hf_cont : ContinuousOn f ((fun t : ℝ ↦ (r : ℂ) + t * I) '' Icc (-1 : ℝ) 1) :=
      hdiff_open.continuousOn.mono (by
        rintro _ ⟨t, _, rfl⟩; change -1 < ((r : ℂ) + t * I).re; simpa using hr)
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf_cont
    exact ⟨C, fun w hre him ↦ hC w ⟨w.im, abs_le.mp him, by apply Complex.ext <;> simp [hre]⟩⟩
  obtain ⟨C₁s, hC₁s⟩ := hcomp_line (-1 / 2) (by norm_num)
  obtain ⟨C₂s, hC₂s⟩ := hcomp_line (3 / 2) (by norm_num)
  obtain ⟨CL, _, hL⟩ := hasVerticalStripGrowth_riemannZeta_left (a := -1 / 2) le_rfl
  set CR : ℝ := |(riemannZeta (3 / 2 : ℝ)).re| + 1
  set ML : ℝ := max (max C₁s 0) (16 * CL)
  set MR : ℝ := max (max C₂s 0) (8 * CR)
  set M : ℝ := max ML MR + 1
  have hM_pos : 0 < M := by positivity
  have hζ₁_eq (w : ℂ) (hw1 : w ≠ 1) : riemannZeta₁ w = (w - 1) * riemannZeta w := by
    rw [riemannZeta_eq_inv_sub_mul hw1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hw1), one_mul]
  have hL_edge : ∀ w : ℂ, w.re = -1 / 2 → ‖f w‖ ≤ M := fun w hw ↦ by
    rcases le_or_gt |w.im| 1 with him | him
    · exact (hC₁s w hw him).trans <| by
        dsimp only [M, ML]
        linarith [le_max_left C₁s 0, le_max_left (max C₁s 0) (16 * CL), le_max_left ML MR]
    · have hw_norm : ‖w - 1‖ ≤ 2 * (1 + |w.im|) := by
        have := Complex.norm_le_abs_re_add_abs_im (w - 1)
        have hre : |(w - 1).re| = 3 / 2 := by simp [hw]; norm_num
        simp only [Complex.sub_im, Complex.one_im, sub_zero] at this; linarith [abs_nonneg w.im]
      have hζ := hL w ⟨hw.ge, hw.le⟩ him.le
      rw [show (1 / 2 : ℝ) - (-1 / 2) = 1 by norm_num, Real.rpow_one] at hζ
      have hζ₁ : ‖riemannZeta₁ w‖ ≤ 2 * CL * (1 + |w.im|) ^ 2 := by
        rw [hζ₁_eq w (fun h ↦ by simp [h] at hw; norm_num at hw), norm_mul]
        calc ‖w - 1‖ * ‖riemannZeta w‖ ≤ (2 * (1 + |w.im|)) * (CL * (1 + |w.im|)) := by gcongr
          _ = 2 * CL * (1 + |w.im|) ^ 2 := by ring
      have hinv := norm_add_two_cube_inv_le ⟨hw.ge, by linarith⟩
      calc ‖f w‖ = ‖riemannZeta₁ w‖ * ‖((w + 2) ^ 3)⁻¹‖ := norm_mul _ _
        _ ≤ (2 * CL * (1 + |w.im|) ^ 2) * (8 / (1 + |w.im|) ^ 3) := by gcongr
        _ = 16 * CL / (1 + |w.im|) := by field_simp; ring
        _ ≤ 16 * CL := div_le_self (by positivity) (by linarith [abs_nonneg w.im])
        _ ≤ M := by
          dsimp only [M, ML]; linarith [le_max_right (max C₁s 0) (16 * CL), le_max_left ML MR]
  have hR_edge : ∀ w : ℂ, w.re = 3 / 2 → ‖f w‖ ≤ M := fun w hw ↦ by
    rcases le_or_gt |w.im| 1 with him | him
    · exact (hC₂s w hw him).trans <| by
        dsimp only [M, MR]
        linarith [le_max_left C₂s 0, le_max_left (max C₂s 0) (8 * CR), le_max_right ML MR]
    · have hw_norm : ‖w - 1‖ ≤ 1 + |w.im| := by
        have := Complex.norm_le_abs_re_add_abs_im (w - 1)
        have hre : |(w - 1).re| = 1 / 2 := by simp [hw]; norm_num
        simp only [Complex.sub_im, Complex.one_im, sub_zero] at this; linarith
      have hζ := (norm_riemannZeta_le_of_three_half_le_re hw.ge).trans
        ((le_abs_self _).trans (by linarith : |(riemannZeta (3 / 2 : ℝ)).re| ≤ CR))
      have hζ₁ : ‖riemannZeta₁ w‖ ≤ CR * (1 + |w.im|) := by
        rw [hζ₁_eq w (fun h ↦ by simp [h] at hw; norm_num at hw), norm_mul]
        exact (mul_le_mul hw_norm hζ (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have hinv := norm_add_two_cube_inv_le (w := w) ⟨by linarith [hw], hw.le⟩
      calc ‖f w‖ = ‖riemannZeta₁ w‖ * ‖((w + 2) ^ 3)⁻¹‖ := norm_mul _ _
        _ ≤ (CR * (1 + |w.im|)) * (8 / (1 + |w.im|) ^ 3) := by gcongr
        _ = 8 * CR / (1 + |w.im|) ^ 2 := by field_simp
        _ ≤ 8 * CR := div_le_self (by positivity) (by nlinarith [abs_nonneg w.im])
        _ ≤ M := by
          dsimp only [M, MR]; linarith [le_max_right (max C₂s 0) (8 * CR), le_max_right ML MR]
  refine ⟨128 * M, by positivity, fun s hs hsim ↦ ?_⟩
  have hf_bound := TauCeti.PhragmenLindelof.vertical_strip_of_isFiniteOrder
    (by norm_num : (-1 / 2 : ℝ) < 3 / 2) hd hfin hL_edge hR_edge hs
  have hs_ne1 : s ≠ 1 := fun h ↦ by simp [h] at hsim; linarith
  have hs_im_le : 1 / 2 * (1 + |s.im|) ≤ ‖s - 1‖ := by
    have := Complex.abs_im_le_norm (s - 1)
    simp only [Complex.sub_im, Complex.one_im, sub_zero] at this; linarith
  have hs_add2_le : ‖s + 2‖ ≤ 4 * (1 + |s.im|) := by
    have := Complex.norm_le_abs_re_add_abs_im (s + 2)
    have hre : |(s + 2).re| ≤ 7 / 2 :=
      abs_le.mpr ⟨by simp; linarith [hs.1], by simp; linarith [hs.2]⟩
    simp only [Complex.add_im, Complex.im_ofNat, add_zero] at this; linarith [abs_nonneg s.im]
  have hs_add2_ne : (s + 2) ^ 3 ≠ 0 := pow_ne_zero 3 fun h ↦ by
    have := congr_arg Complex.re h
    simp only [Complex.add_re, Complex.re_ofNat, Complex.zero_re] at this; linarith [hs.1]
  have hζ₁_bound : ‖riemannZeta₁ s‖ ≤ 64 * M * (1 + |s.im|) ^ 3 := by
    have heq : riemannZeta₁ s = f s * (s + 2) ^ 3 := by simp [f, inv_mul_cancel_right₀ hs_add2_ne]
    rw [heq, norm_mul, norm_pow]
    calc ‖f s‖ * ‖s + 2‖ ^ 3 ≤ M * (4 * (1 + |s.im|)) ^ 3 := by gcongr
      _ = 64 * M * (1 + |s.im|) ^ 3 := by ring
  rw [riemannZeta_eq_inv_sub_mul hs_ne1, inv_mul_eq_div, norm_div]
  calc ‖riemannZeta₁ s‖ / ‖s - 1‖
      ≤ (64 * M * (1 + |s.im|) ^ 3) / (1 / 2 * (1 + |s.im|)) := by gcongr
    _ = 128 * M * (1 + |s.im|) ^ (2 : ℝ) := by rw [Real.rpow_two]; field_simp; ring

/-- The Riemann zeta function has polynomial vertical-strip growth on every vertical strip. -/
theorem hasVerticalStripGrowth_riemannZeta : TauCeti.HasVerticalStripGrowth riemannZeta := by
  rw [TauCeti.hasVerticalStripGrowth_iff]; intro a b _
  obtain ⟨CL, _, hL⟩ :=
    hasVerticalStripGrowth_riemannZeta_left (a := min a (-1 / 2)) (min_le_right _ _)
  obtain ⟨CC, _, hC⟩ := hasVerticalStripGrowth_riemannZeta_critical
  set CR : ℝ := |(riemannZeta (3 / 2 : ℝ)).re| + 1
  refine ⟨max (max CL CC) CR, by positivity, max (1 / 2 - min a (-1 / 2)) 2, by positivity,
    1, zero_le_one, fun s hs hsim ↦ ?_⟩
  have hbase : 1 ≤ 1 + |s.im| := le_add_of_nonneg_right (abs_nonneg _)
  rcases le_or_gt s.re (-1 / 2) with hs1 | hs1
  · exact (hL s ⟨(min_le_left _ _).trans hs.1, hs1⟩ hsim).trans
      (mul_le_mul (le_trans (le_max_left _ _) (le_max_left _ _))
        (Real.rpow_le_rpow_of_exponent_le hbase (le_max_left _ _)) (by positivity) (by positivity))
  · rcases le_or_gt s.re (3 / 2) with hs2 | hs2
    · exact (hC s ⟨hs1.le, hs2⟩ hsim).trans
        (mul_le_mul (le_trans (le_max_right _ _) (le_max_left _ _))
          (Real.rpow_le_rpow_of_exponent_le hbase (le_max_right _ _)) (by positivity)
          (by positivity))
    · exact (norm_riemannZeta_le_of_three_half_le_re hs2.le).trans
        (((le_abs_self _).trans (by linarith : |(riemannZeta (3 / 2 : ℝ)).re| ≤ CR)).trans
          ((le_max_right (max CL CC) CR).trans
            (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hbase (by positivity)))))

private lemma hasVerticalStripGrowth_comp_add {f : ℂ → ℂ} (hf : TauCeti.HasVerticalStripGrowth f)
    (c : ℝ) : TauCeti.HasVerticalStripGrowth (fun s ↦ f (s + c)) := by
  rw [TauCeti.hasVerticalStripGrowth_iff]; intro a b _
  obtain ⟨C, hC, A, hA, T₀, hT₀, hbound⟩ := hf.exists_bound (a := a + c) (b := b + c) (by linarith)
  exact ⟨C, hC, A, hA, T₀, hT₀, fun s hs ht ↦ by
    simpa [Complex.add_im] using hbound (s + c) ⟨by simpa using by linarith [hs.1],
      by simpa using by linarith [hs.2]⟩ (by simpa using ht)⟩

private lemma hasVerticalStripGrowth_cpow_affine {a : ℝ} (ha : 0 < a) (c : ℂ) (k : ℝ) :
    TauCeti.HasVerticalStripGrowth (fun s : ℂ ↦ (a : ℂ) ^ (c + k * s)) := by
  have heq : (fun s : ℂ ↦ (a : ℂ) ^ (c + k * s)) =
      fun s ↦ (a : ℂ) ^ c * Complex.exp (((k * Real.log a : ℝ) : ℂ) * s) := by
    ext s; rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ha.ne'),
      cpow_ofReal_pos_eq_exp ha ((k : ℂ) * s), Complex.ofReal_mul]; congr 2; ring
  rw [heq]; exact (TauCeti.hasVerticalStripGrowth_cexp_ofReal_mul (r := k * Real.log a)).const_mul _

/-- `dombLStar` has polynomial vertical-strip growth on every vertical strip. -/
theorem hasVerticalStripGrowth_dombLStar : TauCeti.HasVerticalStripGrowth dombLStar := by
  have hz3 : TauCeti.HasVerticalStripGrowth (fun s ↦ riemannZeta (s - 3)) := by
    simpa [sub_eq_add_neg] using
      hasVerticalStripGrowth_comp_add hasVerticalStripGrowth_riemannZeta (-3)
  have hf1 := TauCeti.hasVerticalStripGrowth_const (c := 1) |>.sub
    (by simpa using hasVerticalStripGrowth_cpow_affine zero_lt_two 0 (-1))
  have hf2 := TauCeti.hasVerticalStripGrowth_const (c := 1) |>.sub
    (by simpa [sub_eq_add_neg] using hasVerticalStripGrowth_cpow_affine zero_lt_two 4 (-1))
  have hf3 := TauCeti.hasVerticalStripGrowth_const (c := 1) |>.sub (by
    simpa [sub_eq_add_neg] using
      hasVerticalStripGrowth_cpow_affine (by norm_num : (0 : ℝ) < 3) 2 (-1))
  have hprod := (((hasVerticalStripGrowth_riemannZeta.neg.mul hz3).mul hf1).mul hf2).mul hf3
  rw [TauCeti.hasVerticalStripGrowth_iff]; intro a b hab
  obtain ⟨C, hC, A, hA, T₀, _, hbound⟩ := hprod.exists_bound hab.le
  refine ⟨C, hC, A, hA, max T₀ 1, by positivity, fun s hs hsim ↦ ?_⟩
  have h1 : 1 ≤ |s.im| := (le_max_right _ _).trans hsim
  rw [dombLStar_eq_zeta_mul (fun h ↦ by simp [h] at h1; linarith)
    (fun h ↦ by simp [h] at h1; linarith)]
  exact hbound s hs ((le_max_left _ _).trans hsim)

private lemma exists_norm_Gamma_le_mul_inv_one_add_sq_pow_strip {a b : ℝ} (m : ℕ) :
    ∃ C > 0, ∀ s : ℂ, s.re ∈ Set.Icc a b → 1 ≤ |s.im| →
      ‖Complex.Gamma s‖ ≤ C * ((1 + s.im ^ 2) ^ m)⁻¹ := by
  set n : ℕ := Nat.ceil (max (1 - a) 0) + 2 * m
  have hn1 : 1 - a ≤ n :=
    (le_max_left _ _).trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ (2 * m)))
  have hcont : ContinuousOn Real.Gamma (Icc 1 (b + n)) := fun x hx ↦ by
    have hdiff := (Complex.differentiableAt_Gamma (x : ℂ) fun k hk ↦ by
      have := congr_arg Complex.re hk; simp only [Complex.ofReal_re, Complex.neg_re,
        Complex.natCast_re] at this; linarith [hx.1, Nat.cast_nonneg (α := ℝ) k]).continuousAt
    exact (Complex.continuous_re.continuousAt.comp
      (hdiff.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨2 ^ m * max M 0 + 1, by positivity, fun s hs hsim ↦ ?_⟩
  have hΓ := Complex.norm_Gamma_mul_prod_norm_le (s := s) (n := n) (by linarith [hs.1, hn1])
  have hM' : Real.Gamma (s.re + n) ≤ max M 0 :=
    (le_abs_self _).trans ((hM (s.re + n) ⟨by linarith [hs.1, hn1], by linarith [hs.2]⟩).trans
      (le_max_left _ _))
  have hprod_ge : |s.im| ^ (2 * m) ≤ ∏ k ∈ Finset.range n, ‖s + k‖ := by
    have h1 : ∏ _ ∈ Finset.range n, |s.im| ≤ ∏ k ∈ Finset.range n, ‖s + k‖ :=
      Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ by
        simpa using Complex.abs_im_le_norm (s + k)
    rw [Finset.prod_const, Finset.card_range] at h1
    exact (pow_le_pow_right₀ hsim (Nat.le_add_left (2 * m) _)).trans h1
  have hsq : (1 + s.im ^ 2) ^ m ≤ 2 ^ m * ∏ k ∈ Finset.range n, ‖s + k‖ := by
    have h1im : 1 ≤ s.im ^ 2 := by simpa [sq_abs] using one_le_pow₀ (n := 2) hsim
    have h12 : 1 + s.im ^ 2 ≤ 2 * |s.im| ^ 2 := by rw [sq_abs]; linarith
    calc (1 + s.im ^ 2) ^ m ≤ (2 * |s.im| ^ 2) ^ m := pow_le_pow_left₀ (by positivity) h12 m
      _ = 2 ^ m * |s.im| ^ (2 * m) := by rw [mul_pow, ← pow_mul]
      _ ≤ 2 ^ m * ∏ k ∈ Finset.range n, ‖s + k‖ := by gcongr
  have hmul : ‖Complex.Gamma s‖ * (1 + s.im ^ 2) ^ m ≤ (2 ^ m * max M 0 + 1) := by
    calc ‖Complex.Gamma s‖ * (1 + s.im ^ 2) ^ m
        ≤ ‖Complex.Gamma s‖ * (2 ^ m * ∏ k ∈ Finset.range n, ‖s + k‖) := by gcongr
      _ = 2 ^ m * (‖Complex.Gamma s‖ * ∏ k ∈ Finset.range n, ‖s + k‖) := by ring
      _ ≤ 2 ^ m * max M 0 := by gcongr; exact hΓ.trans hM'
      _ ≤ 2 ^ m * max M 0 + 1 := by linarith
  rwa [← div_eq_mul_inv, le_div_iff₀ (by positivity)]

/-- Super-polynomial decay of `dombCompletedLStar` on every closed vertical strip `a ≤ Re s ≤ b`
for sufficiently large `|Im s|`. -/
theorem exists_norm_dombCompletedLStar_le_mul_inv_one_add_sq_pow {a b : ℝ} (hab : a ≤ b) (m : ℕ) :
    ∃ C > 0, ∃ T₀ ≥ (1 : ℝ), ∀ s : ℂ, s.re ∈ Set.Icc a b → T₀ ≤ |s.im| →
      ‖dombCompletedLStar s‖ ≤ C * ((1 + s.im ^ 2) ^ m)⁻¹ := by
  obtain ⟨C₁, hC₁, A₁, hA₁, T₁, _, hL⟩ :=
    (hasVerticalStripGrowth_comp_add hasVerticalStripGrowth_dombLStar 3).exists_bound hab
  set k : ℕ := Nat.ceil A₁
  obtain ⟨C₂, hC₂, hΓ⟩ :=
    exists_norm_Gamma_le_mul_inv_one_add_sq_pow_strip (a := a) (b := b) (m + k)
  have hpi3_pos : 0 < Real.pi / Real.sqrt 3 :=
    div_pos Real.pi_pos (Real.sqrt_pos.mpr (by norm_num))
  set C₃ : ℝ := max ((Real.pi / Real.sqrt 3) ^ (-a)) ((Real.pi / Real.sqrt 3) ^ (-b))
  refine ⟨C₁ * C₂ * C₃, by positivity, max T₁ 1, le_max_right _ _, fun s hs hsim ↦ ?_⟩
  have h1 : 1 ≤ |s.im| := (le_max_right _ _).trans hsim
  have hL_s : ‖dombLStar (s + 3)‖ ≤ C₁ * (1 + s.im ^ 2) ^ k := by
    have h0 := hL s hs ((le_max_left _ _).trans hsim)
    have h12 : 1 + |s.im| ≤ 1 + s.im ^ 2 := by
      simpa [sq_abs] using add_le_add_right (le_self_pow₀ h1 (by decide : 2 ≠ 0)) 1
    have hr1 : (1 + |s.im|) ^ A₁ ≤ (1 + s.im ^ 2) ^ k :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg s.im]) (Nat.le_ceil A₁)).trans
        (by rw [Real.rpow_natCast]; exact pow_le_pow_left₀ (by positivity) h12 k)
    exact h0.trans (mul_le_mul_of_nonneg_left hr1 hC₁.le)
  have hpow_s : ‖((Real.pi : ℂ) / Real.sqrt 3) ^ (-s)‖ ≤ C₃ := by
    rw [show (Real.pi : ℂ) / Real.sqrt 3 = ((Real.pi / Real.sqrt 3 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hpi3_pos, Complex.neg_re]
    rcases le_or_gt 1 (Real.pi / Real.sqrt 3) with h13 | h13
    · exact (Real.rpow_le_rpow_of_exponent_le h13 (by linarith [hs.1])).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_exponent_ge hpi3_pos h13.le (by linarith [hs.2])).trans
        (le_max_right _ _)
  have hΓ_s := hΓ s hs h1
  rw [dombCompletedLStar, norm_mul, norm_mul]
  calc ‖Complex.Gamma s‖ * ‖((Real.pi : ℂ) / Real.sqrt 3) ^ (-s)‖ * ‖dombLStar (s + 3)‖
      ≤ (C₂ * ((1 + s.im ^ 2) ^ (m + k))⁻¹) * C₃ * (C₁ * (1 + s.im ^ 2) ^ k) := by gcongr
    _ = C₁ * C₂ * C₃ * ((1 + s.im ^ 2) ^ m)⁻¹ := by rw [pow_add, mul_inv]; field_simp

private lemma continuous_dombCompletedLStar_vertical {r : ℝ} (hr : ∀ n : ℕ, r ≠ -n) :
    Continuous (fun y : ℝ ↦ dombCompletedLStar (r + y * I)) := by
  rw [continuous_iff_continuousAt]
  intro y
  refine (analyticAt_dombCompletedLStar fun n h ↦ ?_).continuousAt.comp (by fun_prop)
  have him : y = 0 := by simpa using congr_arg Complex.im h
  have hre : r = -(n : ℝ) := by simpa [him] using congr_arg Complex.re h
  exact hr n hre

/-- `dombCompletedLStar` is vertically integrable on `Re s = r` avoiding `-ℕ`. -/
theorem verticalIntegrable_dombCompletedLStar {r : ℝ} (hr : ∀ n : ℕ, r ≠ -n) :
    Complex.VerticalIntegrable dombCompletedLStar r := by
  obtain ⟨C, _, T₀, hT₀, hbound⟩ :=
    exists_norm_dombCompletedLStar_le_mul_inv_one_add_sq_pow (a := r) (b := r) le_rfl 1
  have hcont := continuous_dombCompletedLStar_vertical hr
  have hcontOn : ContinuousOn (fun y : ℝ ↦ ‖dombCompletedLStar (r + y * I)‖) (Icc (-T₀) T₀) :=
    hcont.norm.continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontOn
  refine (integrable_inv_one_add_sq.const_mul (max C (M * (1 + T₀ ^ 2)))).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
  by_cases hy : T₀ ≤ |y|
  · have h := hbound (r + y * I) ⟨by simp, by simp⟩ (by simpa using hy)
    rw [pow_one] at h
    simpa using h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hyIcc : y ∈ Icc (-T₀) T₀ := abs_le.mp (not_le.mp hy).le
    have hM' : ‖dombCompletedLStar (r + y * I)‖ ≤ M :=
      (le_abs_self _).trans (by simpa using hM y hyIcc)
    have hy2 : 1 + y ^ 2 ≤ 1 + T₀ ^ 2 := by
      have hsq : |y| ^ 2 ≤ T₀ ^ 2 := by
        have habs : |y| ≤ T₀ := abs_le.mpr hyIcc
        nlinarith [abs_nonneg y]
      simpa [sq_abs] using add_le_add_right hsq 1
    calc ‖dombCompletedLStar (r + y * I)‖
        ≤ (M * (1 + T₀ ^ 2)) * (1 + y ^ 2)⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
          exact (mul_le_mul_of_nonneg_left hy2 ((norm_nonneg _).trans hM')).trans'
            (mul_le_mul_of_nonneg_right hM' (by positivity))
      _ ≤ max C (M * (1 + T₀ ^ 2)) * (1 + y ^ 2)⁻¹ := by gcongr; exact le_max_right _ _

/-- For `y > 0` and `r ∉ -ℕ`, `s ↦ y^(-s) * dombCompletedLStar s` is vertically integrable on
`Re s = r`. -/
theorem verticalIntegrable_cpow_neg_mul_dombCompletedLStar {r : ℝ} (hr : ∀ n : ℕ, r ≠ -n)
    {y : ℝ} (hy : 0 < y) :
    Complex.VerticalIntegrable (fun s ↦ (y : ℂ) ^ (-s) * dombCompletedLStar s) r := by
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ (y : ℂ) ^ (-(r + t * I)) * dombCompletedLStar (r + t * I)) volume := by
    refine Continuous.aestronglyMeasurable
      (Continuous.mul ?_ (continuous_dombCompletedLStar_vertical hr))
    rw [continuous_iff_continuousAt]
    exact fun _ ↦ ContinuousAt.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))
  refine ((verticalIntegrable_dombCompletedLStar hr).norm.const_mul (y ^ (-r))).mono' hmeas
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]
  simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im]
  norm_num

/-- Horizontal contour integrals of `dombCompletedLStar s * y^(-s)` along `r ∈ [a, b]` vanish as
`|Im s| → ∞`. -/
theorem tendsto_integral_dombCompletedLStar_horiz {a b : ℝ} (hab : a ≤ b) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun T : ℝ ↦ ∫ r in a..b,
      dombCompletedLStar (r + T * I) * (y : ℂ) ^ (-(r + T * I)))
      (Bornology.cobounded ℝ) (𝓝 0) := by
  obtain ⟨C, hC, T₀, _, hbound⟩ := exists_norm_dombCompletedLStar_le_mul_inv_one_add_sq_pow hab 1
  set Cy : ℝ := max (y ^ (-a)) (y ^ (-b))
  have hCy : 0 ≤ Cy := le_max_of_le_left (Real.rpow_pos_of_pos hy _).le
  have hlim : Tendsto (fun T : ℝ ↦ (C * Cy * (b - a)) * (1 + T ^ 2)⁻¹)
      (Bornology.cobounded ℝ) (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply, Real.norm_eq_abs, sq_abs] using
      Tendsto.const_mul (C * Cy * (b - a)) (tendsto_inv_atTop_zero.comp
        ((tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop (α := ℝ) two_ne_zero)).comp
          (tendsto_norm_cobounded_atTop (E := ℝ))))
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [eventually_cobounded_le_norm T₀] with T hT
  rw [Real.norm_eq_abs] at hT
  have hnorm_le : ∀ r ∈ Set.uIcc a b,
      ‖dombCompletedLStar (r + T * I) * (y : ℂ) ^ (-(r + T * I))‖ ≤ C * Cy * (1 + T ^ 2)⁻¹ := by
    intro r hr
    rw [Set.uIcc_of_le hab] at hr
    have hL := hbound (r + T * I) ⟨by simpa using hr.1, by simpa using hr.2⟩ (by simpa using hT)
    rw [pow_one] at hL
    have hy_bd : ‖(y : ℂ) ^ (-(r + T * I))‖ ≤ Cy := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
      simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
        Complex.ofReal_im]
      rcases le_or_gt 1 y with hy1 | hy1
      · exact (Real.rpow_le_rpow_of_exponent_le hy1 (by linarith [hr.1])).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow_of_exponent_ge hy hy1.le (by linarith [hr.2])).trans
          (le_max_right _ _)
    rw [norm_mul]
    calc ‖dombCompletedLStar (r + T * I)‖ * ‖(y : ℂ) ^ (-(r + T * I))‖
        ≤ (C * (1 + (r + T * I).im ^ 2)⁻¹) * Cy := by gcongr
      _ = C * Cy * (1 + T ^ 2)⁻¹ := by simp; ring
  calc ‖∫ r in a..b, dombCompletedLStar (r + T * I) * (y : ℂ) ^ (-(r + T * I))‖
      ≤ (C * Cy * (1 + T ^ 2)⁻¹) * |b - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ by
          rw [Set.uIoc_of_le hab] at hr
          exact hnorm_le r (by rw [Set.uIcc_of_le hab]; exact Set.Ioc_subset_Icc_self hr)
    _ = C * Cy * (b - a) * (1 + T ^ 2)⁻¹ := by rw [abs_of_nonneg (sub_nonneg.mpr hab)]; ring

end Papers.arxiv_2604_06239

end
