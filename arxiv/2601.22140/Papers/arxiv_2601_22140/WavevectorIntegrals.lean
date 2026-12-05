module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Jain, "Quantum fluctuations in
   hydrodynamics and quantum long-time tails", arXiv:2601.22140 (v1),
   https://arxiv.org/abs/2601.22140, DOI: https://doi.org/10.21468/SciPostPhys.21.4.083.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2601_22140.Defs
public import Papers.arxiv_2601_22140.WavevectorPolynomials
public import Papers.arxiv_2601_22140.WavevectorInvolution

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Wavevector Integrals and Algebraic Bridge to Quantum Long-Time Tails

Formalizes the Gamma reflection identities, convergent $d = 1$ Lebesgue base-case integrals,
dimensional-regularized reduction to $\mathcal{P}_{d,n+1}$, and the repaired algebraic bridge
`eq (1943–1951)` -> `eq (277–296)` of `arXiv:2601.22140v1` (building on `WavevectorPolynomials`
and `WavevectorInvolution`).

## Main declarations

* `gamma_reflection_ratio`, `gamma_reflection_ratio_eq_sin`: Euler Gamma reflection identity
  (`eq (1936–1939)`).
* `integral_d1_m0_unit`, `integral_d1_m0_eq_dimreg`, `integral_d1_m0_shift`,
  `classical_d1_n0_bridge`: genuine convergent Lebesgue `MeasureTheory.integral` base cases in
  $d = 1$.
* `dimreg_calA_sum_eq_polyP`, `eq1949_printed_ne_repaired`, `eq1949_printed_ne_repaired_real`,
  `eq1943_repaired_to_eq277_partial`, `summable_eq1943_series`, `summable_eq277_series`,
  `eq1943_repaired_to_eq277`: repaired `eq (1943–1951)` -> `eq (277–296)` algebraic bridge with
  $D$ in the numerator and convergence-disk summability proofs.

## Source correspondence

* `main.tex`:
  - `Overview of results` (`eq (277–296)`, lines 275–312): `eq1943_repaired_to_eq277`.
  - `\label{sec:one-loop}` (`eq (1868–1972)`, lines 1864–2070): Gamma reflection, $d = 1$ base
    integrals, and dimensional-regularization reduction.

## Formalization notes

* `main.tex:1949` prints $(\hbar\beta\mathcal{M}/(8\pi D))^{n+1}$ with $D$ in the denominator
  instead of $(\hbar\beta D\mathcal{M}/(8\pi))^{n+1}$ (`eq1949_printed_ne_repaired`). Placing $D$
  in the numerator yields `eq (290–291)` (`eq1943_repaired_to_eq277`).
* See `WavevectorInvolution` for the Table 2 (`main.tex:1858`) row label discrepancy.
-/

namespace Papers.arxiv_2601_22140

open Complex MeasureTheory Polynomial
open scoped BigOperators Nat

public section

/-! ### 1. Gamma Reflection and Convergent $d = 1$ Base Integrals (`eq (1868–1947)`) -/

private lemma sin_add_nat_mul_pi_complex (z : ℂ) (n : ℕ) :
    Complex.sin (z + (n : ℂ) * Real.pi) = (-1 : ℂ) ^ n * Complex.sin z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Complex.sin_add_pi, ih, pow_succ']; ring

private lemma gamma_ne_zero_of_not_int {z : ℂ} (hz : ∀ k : ℤ, z ≠ k) : Complex.Gamma z ≠ 0 :=
  Complex.Gamma_ne_zero fun m h ↦ hz (-(m : ℤ)) (by simpa using h)

/-- Gamma reflection ratio `eq (1936–1939)` expressed in terms of sines. -/
theorem gamma_reflection_ratio_eq_sin {d : ℂ} (hd : ∀ k : ℤ, d / 2 ≠ k) (m : ℕ) :
    Complex.Gamma (-d / 2 - m) * Complex.Gamma (d / 2 + m + 1) /
        (Complex.Gamma (1 - d / 2) * Complex.Gamma (d / 2)) =
      Complex.sin (Real.pi * (d / 2)) / Complex.sin (Real.pi * (d / 2 + m + 1)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs1 : Complex.sin (Real.pi * (d / 2)) ≠ 0 :=
    Complex.sin_ne_zero_iff.mpr fun k hk ↦
      hd k <| mul_left_cancel₀ hpi (by simpa [mul_comm] using hk)
  have hs2 : Complex.sin (Real.pi * (d / 2 + m + 1)) ≠ 0 :=
    Complex.sin_ne_zero_iff.mpr fun k hk ↦ hd (k - m - 1) <| by
      have h' := mul_left_cancel₀ hpi
        (by simpa [mul_comm] using hk : Real.pi * (d / 2 + m + 1) = Real.pi * k)
      push_cast; linear_combination h'
  have href1 := Complex.Gamma_mul_Gamma_one_sub (-d / 2 - m)
  rw [show 1 - (-d / 2 - (m : ℂ)) = d / 2 + m + 1 by ring,
    show (Real.pi : ℂ) * (-d / 2 - m) = Real.pi - Real.pi * (d / 2 + m + 1) by ring,
    Complex.sin_pi_sub] at href1
  rw [href1, mul_comm (Complex.Gamma (1 - d / 2)), Complex.Gamma_mul_Gamma_one_sub (d / 2)]
  field_simp [hpi, hs1, hs2]

/-- Gamma reflection ratio `eq (1936–1939)` equals $(-1)^{m+1}$ for $d/2 \notin \mathbb{Z}$. -/
theorem gamma_reflection_ratio {d : ℂ} (hd : ∀ k : ℤ, d / 2 ≠ k) (m : ℕ) :
    Complex.Gamma (-d / 2 - m) * Complex.Gamma (d / 2 + m + 1) /
        (Complex.Gamma (1 - d / 2) * Complex.Gamma (d / 2)) =
      (-1 : ℂ) ^ (m + 1) := by
  rw [gamma_reflection_ratio_eq_sin hd m]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs1 : Complex.sin (Real.pi * (d / 2)) ≠ 0 :=
    Complex.sin_ne_zero_iff.mpr fun k hk ↦
      hd k <| mul_left_cancel₀ hpi (by simpa [mul_comm] using hk)
  rw [show (Real.pi : ℂ) * (d / 2 + m + 1) =
        (Real.pi : ℂ) * (d / 2) + ((m + 1 : ℕ) : ℂ) * Real.pi by push_cast; ring,
    sin_add_nat_mul_pi_complex]
  have hpow : (-1 : ℂ) ^ (m + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hs1, hpow]
  rw [show (Real.pi : ℂ) * d / 2 = Real.pi * (d / 2) by ring, div_self hs1,
    ← pow_mul, mul_comm (m + 1) 2, pow_mul, neg_one_sq, one_pow]

/-- Genuine $d = 1$, $m = 0$ unit Lebesgue integral base case:
$\int_{\mathbb{R}} \frac{dq}{2\pi (q^2 + 1)} = \frac{1}{2}$. -/
theorem integral_d1_m0_unit :
    ∫ q : ℝ, (2 * Real.pi * (q ^ 2 + 1))⁻¹ = 1 / 2 := by
  have hfun : (fun q : ℝ ↦ (2 * Real.pi * (q ^ 2 + 1))⁻¹) =
      fun q : ℝ ↦ (2 * Real.pi)⁻¹ * (1 + q ^ 2)⁻¹ := by
    ext q; rw [mul_inv, add_comm 1 (q ^ 2)]
  rw [hfun, integral_const_mul, integral_univ_inv_one_add_sq]
  field_simp [Real.pi_ne_zero]

/-- Matching the $d = 1$, $m = 0$ Lebesgue integral to the Gamma prefactor and $\mathcal{J}_{1,0}$
in `eq (1868)`. -/
theorem integral_d1_m0_eq_dimreg (x : ℂ) :
    ((Real.Gamma (1 - 1 / 2) * Real.Gamma (1 / 2) /
        ((4 * Real.pi) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2)) : ℝ) : ℂ) *
        (polyJ 1 0).eval x =
      ((∫ q : ℝ, (2 * Real.pi * (q ^ 2 + 1))⁻¹ : ℝ) : ℂ) := by
  have hJ : (polyJ 1 0).eval x = 1 := by simp [table1_entries.1.1]
  have hg : Real.Gamma (1 - 1 / 2) * Real.Gamma (1 / 2) /
      ((4 * Real.pi) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2)) = 1 / 2 := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.Gamma_one_half_eq,
      ← Real.sqrt_eq_rpow, show (4 * Real.pi : ℝ) = 2 ^ 2 * Real.pi by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have hsqrt_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hsqrt_pi]
  rw [hJ, mul_one, hg, integral_d1_m0_unit]

/-- Genuine $d = 1$, $m = 0$ shifted Lebesgue integral (`eq (1943)` classical $n=0$ piece in
$d = 1$): $\int_{\mathbb{R}} \frac{1}{q^2 + M/4}\frac{dq}{2\pi} = \frac{1}{\sqrt{M}}$ for
$M > 0$. -/
theorem integral_d1_m0_shift {M : ℝ} (hM : 0 < M) :
    ∫ q : ℝ, (q ^ 2 + M / 4)⁻¹ / (2 * Real.pi) = (Real.sqrt M)⁻¹ := by
  have hsqrt : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have hfun : (fun q : ℝ ↦ (q ^ 2 + M / 4)⁻¹ / (2 * Real.pi)) =
      fun q : ℝ ↦ ((M / 4)⁻¹ / (2 * Real.pi)) * (1 + ((2 / Real.sqrt M) * q) ^ 2)⁻¹ := by
    ext q; rw [mul_pow, div_pow, Real.sq_sqrt hM.le]; field_simp [hM.ne']; ring
  rw [hfun, integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_of_pos (by positivity)]
  have hsq : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM.le
  field_simp [hM.ne', Real.pi_ne_zero, hsqrt.ne']
  nlinarith [hsq]

/-- Exact match in $d = 1$ between the $n = 0$ prefactor of `eq (1944–1947)` and the genuine
Lebesgue integral `integral_d1_m0_shift`. -/
theorem classical_d1_n0_bridge {M : ℝ} (hM : 0 < M) {D : ℂ} (hD : D ≠ 0) (ω : ℂ) :
    (2 * Complex.I * ω / D) *
        (((M : ℂ) ^ ((1 : ℂ) / 2 - 1) / ((16 * Real.pi : ℝ) : ℂ) ^ ((1 : ℂ) / 2))) *
        Complex.Gamma (1 - 1 / 2) =
      (Complex.I * ω / (2 * D)) *
        ((∫ q : ℝ, (q ^ 2 + M / 4)⁻¹ / (2 * Real.pi) : ℝ) : ℂ) := by
  rw [integral_d1_m0_shift hM]
  have hsqrtM : (M : ℂ) ^ ((1 : ℂ) / 2 - 1) = ((Real.sqrt M)⁻¹ : ℝ) := by
    rw [show (1 : ℂ) / 2 - 1 = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hM.le, Real.rpow_neg hM.le, Real.sqrt_eq_rpow]
  have h16pi : ((16 * Real.pi : ℝ) : ℂ) ^ ((1 : ℂ) / 2) =
      ((4 * Real.sqrt Real.pi : ℝ) : ℂ) := by
    rw [show (1 : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
      show (16 * Real.pi : ℝ) = 4 ^ 2 * Real.pi by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hG : Complex.Gamma (1 - 1 / 2 : ℂ) = ((Real.sqrt Real.pi : ℝ) : ℂ) := by
    rw [show (1 : ℂ) - 1 / 2 = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal,
      Real.Gamma_one_half_eq]
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [hsqrtM, h16pi, hG]
  push_cast; field_simp [hD, hpi]; ring

/-! ### 2. Dimensional-Regularized Integral Reduction and `eq (1943–1951)` -> `eq (277–296)` -/

/-- Term-by-term dimensional-regularized evaluation of the $n$-th `calA` sum (`eq (1801)` +
`eq (1886–1890)` + `eq (1936–1939)`) yielding $\mathcal{P}_{d, n+1}(z)$ (`eq (1955–1962)`). -/
theorem dimreg_calA_sum_eq_polyP {d_dim : ℕ} {d : ℂ} (hd : ∀ k : ℤ, d / 2 ≠ k)
    {n : ℕ} (hn : 1 ≤ n) {D ω : ℂ} (hD : D ≠ 0) (k : EuclideanSpace ℝ (Fin d_dim))
    (hM : calM D ω k ≠ 0) :
    let M : ℂ := calM D ω k
    let z : ℂ := (‖k‖ ^ 2 : ℂ) / M
    ((-1 : ℂ) ^ n * ((4 * Real.pi : ℝ) : ℂ) ^ (d / 2) / Complex.Gamma (1 - d / 2)) *
        (M / 4) ^ (-(d / 2) - n) *
        ∑ m ∈ Finset.range (n + 1),
          (coeffC n m : ℂ) * (-Complex.I * ω / D) ^ (n - m) *
            ((M / 4) ^ (d / 2 + m) *
              (Complex.Gamma (-d / 2 - m) * Complex.Gamma (d / 2 + m + 1) /
                (((4 * Real.pi : ℝ) : ℂ) ^ (d / 2) * Complex.Gamma (d / 2))) *
              (polyJ d (m + 1)).eval z) =
      (polyP d n).eval z := by
  intro M z
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [polyP_succ_def, Polynomial.eval_neg, Polynomial.eval_finsetSum, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  have hpi4 : ((4 * Real.pi : ℝ) : ℂ) ^ (d / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))]
    exact Complex.exp_ne_zero _
  have hM4 : M / 4 ≠ 0 := div_ne_zero hM (by norm_num)
  have hG1 : Complex.Gamma (1 - d / 2) ≠ 0 :=
    gamma_ne_zero_of_not_int fun k h ↦ hd (1 - k) (by push_cast; linear_combination -h)
  have hz1 : -Complex.I * ω / D = -(M / 2) * (z - 1) := by
    have hM' : M ≠ 0 := hM
    have hMz : -(M / 2) * (z - 1) = -((‖k‖ ^ 2 : ℂ) - M) / 2 := by
      dsimp only [z]; field_simp [hM']
    rw [hMz]
    dsimp only [M]
    rw [calM_def]
    field_simp [hD]; ring
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmle : m ≤ r + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hgam : Complex.Gamma (-d / 2 - m) * Complex.Gamma (d / 2 + m + 1) /
      (((4 * Real.pi : ℝ) : ℂ) ^ (d / 2) * Complex.Gamma (d / 2)) =
      (-1 : ℂ) ^ (m + 1) * Complex.Gamma (1 - d / 2) / ((4 * Real.pi : ℝ) : ℂ) ^ (d / 2) := by
    have href := gamma_reflection_ratio hd m
    have href' : Complex.Gamma (-d / 2 - m) * Complex.Gamma (d / 2 + m + 1) /
        Complex.Gamma (d / 2) = (-1 : ℂ) ^ (m + 1) * Complex.Gamma (1 - d / 2) := by
      rw [← href, mul_comm (Complex.Gamma (1 - d / 2)) _, div_mul_eq_div_div,
        div_mul_cancel₀ _ hG1]
    rw [div_mul_eq_div_div_swap, href']
  have hpowM : (M / 4) ^ (-(d / 2) - ((r + 1 : ℕ) : ℂ)) * (M / 4) ^ (d / 2 + m) =
      (M / 4) ^ ((m : ℂ) - ((r + 1 : ℕ) : ℂ)) := by rw [← Complex.cpow_add _ _ hM4]; congr 1; ring
  have hMsub : (M / 4) ^ ((m : ℂ) - ((r + 1 : ℕ) : ℂ)) * (-M / 2) ^ (r + 1 - m) =
      (-1 : ℂ) ^ (r + 1 - m) * 2 ^ (r + 1 - m) := by
    rw [show (m : ℂ) - ((r + 1 : ℕ) : ℂ) = -(((r + 1 - m : ℕ) : ℂ)) by
        rw [Nat.cast_sub hmle]; ring,
      Complex.cpow_neg, Complex.cpow_natCast, show (-M / 2 : ℂ) = -1 * (M / 2) by ring, mul_pow,
      show M / 4 = (1 / 2) * (M / 2) by ring, mul_pow]
    have hM2 : M / 2 ≠ 0 := div_ne_zero hM (by norm_num)
    field_simp [pow_ne_zero _ hM2]
    rw [← mul_pow, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_pow]
  have hsgn : (-1 : ℂ) ^ (r + 1) * (-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ (r + 1 - m) = -1 := by
    rw [← pow_add, ← pow_add, show r + 1 + (m + 1) + (r + 1 - m) = 2 * (r + 1) + 1 by omega,
      pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  have hcancel : (((4 * Real.pi : ℝ) : ℂ) ^ (d / 2) / Complex.Gamma (1 - d / 2)) *
      (Complex.Gamma (1 - d / 2) / ((4 * Real.pi : ℝ) : ℂ) ^ (d / 2)) = 1 := by
    rw [div_eq_mul_inv _ (Complex.Gamma _), div_eq_mul_inv (Complex.Gamma _), mul_assoc,
      inv_mul_cancel_left₀ hG1, mul_inv_cancel₀ hpi4]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_ofNat,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
  rw [hgam]
  calc
    (-1 : ℂ) ^ (r + 1) * ((4 * Real.pi : ℝ) : ℂ) ^ (d / 2) / Complex.Gamma (1 - d / 2) *
        (M / 4) ^ (-(d / 2) - ↑(r + 1)) *
        ((coeffC (r + 1) m : ℂ) * (-Complex.I * ω / D) ^ (r + 1 - m) *
          ((M / 4) ^ (d / 2 + ↑m) *
            ((-1 : ℂ) ^ (m + 1) * Complex.Gamma (1 - d / 2) / ((4 * Real.pi : ℝ) : ℂ) ^ (d / 2)) *
            (polyJ d (m + 1)).eval z))
      = (-1 : ℂ) ^ (r + 1) * (-1 : ℂ) ^ (m + 1) * (coeffC (r + 1) m : ℂ) *
          ((M / 4) ^ ((m : ℂ) - ↑(r + 1)) * (-M / 2) ^ (r + 1 - m)) *
          (z - 1) ^ (r + 1 - m) * (polyJ d (m + 1)).eval z := by
        rw [hz1, show -(M / 2) * (z - 1) = (-M / 2) * (z - 1) by ring, mul_pow]
        calc
          (-1 : ℂ) ^ (r + 1) * ((4 * Real.pi : ℝ) : ℂ) ^ (d / 2) / Complex.Gamma (1 - d / 2) *
              (M / 4) ^ (-(d / 2) - ↑(r + 1)) *
              ((coeffC (r + 1) m : ℂ) * ((-M / 2) ^ (r + 1 - m) * (z - 1) ^ (r + 1 - m)) *
                ((M / 4) ^ (d / 2 + ↑m) *
                  ((-1 : ℂ) ^ (m + 1) * Complex.Gamma (1 - d / 2) /
                    ((4 * Real.pi : ℝ) : ℂ) ^ (d / 2)) *
                  (polyJ d (m + 1)).eval z))
            = ((((4 * Real.pi : ℝ) : ℂ) ^ (d / 2) / Complex.Gamma (1 - d / 2)) *
                  (Complex.Gamma (1 - d / 2) / ((4 * Real.pi : ℝ) : ℂ) ^ (d / 2))) *
                ((-1 : ℂ) ^ (r + 1) * (-1 : ℂ) ^ (m + 1) * (coeffC (r + 1) m : ℂ) *
                  (((M / 4) ^ (-(d / 2) - ↑(r + 1)) * (M / 4) ^ (d / 2 + ↑m)) *
                    (-M / 2) ^ (r + 1 - m)) *
                  (z - 1) ^ (r + 1 - m) * (polyJ d (m + 1)).eval z) := by ring
          _ = _ := by rw [hcancel, one_mul, hpowM]
    _ = _ := by
        rw [hMsub, mul_pow]
        linear_combination
          ((coeffC (r + 1) m : ℂ) * 2 ^ (r + 1 - m) * (z - 1) ^ (r + 1 - m) *
            (polyJ d (m + 1)).eval z) * hsgn

/-- Discrepancy in `main.tex:1949` (`arXiv:2601.22140v1`): the printed denominator-$D$ factor
$(\hbar\beta\mathcal{M}/(8\pi D))^{n+1}$ differs from the repaired numerator-$D$ factor
$(\hbar\beta D\mathcal{M}/(8\pi))^{n+1}$ whenever $\hbar\beta, \mathcal{M}, D \ne 0$ and
$D^{2(n+1)} \ne 1$. -/
theorem eq1949_printed_ne_repaired {hb D M : ℂ} (hhb : hb ≠ 0) (hD : D ≠ 0) (hM : M ≠ 0)
    (n : ℕ) (hDpow : D ^ (2 * (n + 1)) ≠ 1) :
    (hb * M / (8 * Real.pi * D)) ^ (n + 1) ≠ (hb * D * M / (8 * Real.pi)) ^ (n + 1) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  intro h
  have hbase : hb * M / (8 * Real.pi) ≠ 0 := div_ne_zero (mul_ne_zero hhb hM) (by simp [hpi])
  rw [show hb * M / (8 * Real.pi * D) = (hb * M / (8 * Real.pi)) * D⁻¹ by
        field_simp [hpi, hD],
      show hb * D * M / (8 * Real.pi) = (hb * M / (8 * Real.pi)) * D by ring,
      mul_pow, mul_pow] at h
  have hinv : (D⁻¹) ^ (n + 1) = D ^ (n + 1) := mul_left_cancel₀ (pow_ne_zero _ hbase) h
  apply hDpow
  have hDn : D ^ (n + 1) ≠ 0 := pow_ne_zero _ hD
  rw [inv_pow] at hinv
  field_simp [hDn] at hinv
  rw [← pow_mul, mul_comm (n + 1) 2] at hinv
  exact hinv.symm

/-- For any positive real diffusivity $D \neq 1$, the printed `eq (1949)` factor differs from the
repaired numerator-$D$ factor at every order $n + 1 \ge 1$. -/
theorem eq1949_printed_ne_repaired_real {hb M : ℂ} (hhb : hb ≠ 0) (hM : M ≠ 0)
    {D : ℝ} (hDpos : 0 < D) (hD1 : D ≠ 1) (n : ℕ) :
    (hb * M / (8 * Real.pi * (D : ℂ))) ^ (n + 1) ≠
      (hb * (D : ℂ) * M / (8 * Real.pi)) ^ (n + 1) := by
  refine eq1949_printed_ne_repaired hhb (Complex.ofReal_ne_zero.mpr hDpos.ne') hM n ?_
  intro h
  have hR : D ^ (2 * (n + 1)) = 1 := by exact_mod_cast h
  rcases pow_eq_one_iff_cases.mp hR with h0 | h1 | ⟨_, _⟩
  · omega
  · exact hD1 h1
  · linarith

private lemma hd_nat_of_int {d : ℂ} (hd : ∀ k : ℤ, d / 2 ≠ k) :
    ∀ k : ℕ, d ≠ -(2 * k : ℂ) :=
  fun k h ↦ hd (-(k : ℤ)) (by push_cast; linear_combination h / 2)

/-- Repaired `eq (1943–1951)` -> `eq (277–296)` finite partial-sum bridge: substituting $D$ in
the numerator $\frac{\hbar\beta D\mathcal{M}}{8\pi} =
\frac{\hbar\beta(D\mathbf{k}^2 - 2i\omega)}{8\pi}$ and dropping odd-index
$\mathcal{P}_{d,2k+1} = 0$ reproduces `eq (277–296)`. -/
theorem eq1943_repaired_to_eq277_partial {d_dim : ℕ} {d : ℂ} (hd : ∀ k : ℤ, d / 2 ≠ k)
    {D : ℂ} (hD : D ≠ 0) (ω : ℝ) (k : EuclideanSpace ℝ (Fin d_dim))
    (hb σ χ lam β : ℂ) (hβ : β ≠ 0) (hdelta : diffusiveDenom D (ω, k) ≠ 0)
    (_hM : calM D (ω : ℂ) k ≠ 0) (N : ℕ) :
    let k2 : ℂ := (‖k‖ ^ 2 : ℂ)
    let M : ℂ := calM D (ω : ℂ) k
    let z : ℂ := k2 / M
    let delta : ℂ := diffusiveDenom D (ω, k)
    let loopI : ℂ :=
      (2 * Complex.I * (ω : ℂ) / D) * (M ^ (d / 2 - 1) / ((16 * Real.pi : ℝ) : ℂ) ^ (d / 2)) *
        Complex.Gamma (1 - d / 2) *
        (1 - 2 * ∑ m ∈ Finset.range (2 * N),
          riemannZeta (m + 2) * (hb * D * M / (8 * Real.pi)) ^ (m + 2) *
            (polyP d (m + 1)).eval z)
    k2 * σ / delta + (k2 ^ 2 * χ ^ 2 * lam ^ 2 / (2 * β * delta ^ 2)) * loopI =
      k2 * σ / (D * k2 - Complex.I * (ω : ℂ)) +
        (Complex.I * (ω : ℂ) * k2 ^ 2 / (D * k2 - Complex.I * (ω : ℂ)) ^ 2) *
          (χ ^ 2 * lam ^ 2 / (β * D)) *
          (Complex.Gamma (1 - d / 2) / ((16 * Real.pi : ℝ) : ℂ) ^ (d / 2)) *
          (k2 - 2 * Complex.I * (ω : ℂ) / D) ^ (d / 2 - 1) *
          (1 - 2 * ∑ j ∈ Finset.range N,
            riemannZeta (2 * (j + 1)) * (hb / (8 * Real.pi)) ^ (2 * (j + 1)) *
              (D * k2 - 2 * Complex.I * (ω : ℂ)) ^ (2 * (j + 1)) *
              (polyP d (2 * j + 1)).eval z) := by
  intro k2 M z delta loopI
  have hDM : D * M = D * k2 - 2 * Complex.I * (ω : ℂ) := by
    dsimp only [M, k2]; rw [calM_def]; field_simp [hD]
  have hd_nat : ∀ j : ℕ, d ≠ -(2 * j : ℂ) := hd_nat_of_int hd
  have hsum :
      ∑ m ∈ Finset.range (2 * N),
          riemannZeta (m + 2) * (hb * D * M / (8 * Real.pi)) ^ (m + 2) *
            (polyP d (m + 1)).eval z =
        ∑ j ∈ Finset.range N,
          riemannZeta (2 * (j + 1)) * (hb / (8 * Real.pi)) ^ (2 * (j + 1)) *
            (D * k2 - 2 * Complex.I * (ω : ℂ)) ^ (2 * (j + 1)) *
            (polyP d (2 * j + 1)).eval z := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, ih]
      have hodd : polyP d (2 * N + 1 + 1) = 0 := by
        simpa [show 2 * N + 1 + 1 = 2 * (N + 1) by omega] using polyP_even_eq_zero hd_nat (N + 1)
      rw [hodd, Polynomial.eval_zero, mul_zero, add_zero]
      congr 1
      have hpow : (hb * D * M / (8 * Real.pi)) ^ (2 * N + 2) =
          (hb / (8 * Real.pi)) ^ (2 * (N + 1)) *
            (D * k2 - 2 * Complex.I * (ω : ℂ)) ^ (2 * (N + 1)) := by
        rw [show hb * D * M / (8 * Real.pi) = (hb / (8 * Real.pi)) * (D * M) by ring,
          hDM, mul_pow, show 2 * N + 2 = 2 * (N + 1) by omega]
      rw [hpow, show ((2 * N : ℕ) : ℂ) + 2 = 2 * ((N : ℂ) + 1) by push_cast; ring]; ring
  have hdelta_eq : delta = D * k2 - Complex.I * (ω : ℂ) := diffusiveDenom_def D (ω, k)
  have hdelta_ne : delta ≠ 0 := hdelta
  have hpref (S : ℂ) :
      (k2 ^ 2 * χ ^ 2 * lam ^ 2 / (2 * β * delta ^ 2)) *
          ((2 * Complex.I * (ω : ℂ) / D) * (M ^ (d / 2 - 1) / ((16 * Real.pi : ℝ) : ℂ) ^ (d / 2)) *
            Complex.Gamma (1 - d / 2) * S) =
        (Complex.I * (ω : ℂ) * k2 ^ 2 / delta ^ 2) * (χ ^ 2 * lam ^ 2 / (β * D)) *
          (Complex.Gamma (1 - d / 2) / ((16 * Real.pi : ℝ) : ℂ) ^ (d / 2)) *
          M ^ (d / 2 - 1) * S := by
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hβ hD) (pow_ne_zero 2 hdelta_ne))
    field_simp [hβ, hD, hdelta_ne]
  dsimp only [loopI]
  rw [hsum, hpref, hdelta_eq]
  rfl

private lemma norm_riemannZeta_nat_add_two_le (n : ℕ) :
    ‖riemannZeta ((n : ℂ) + 2)‖ ≤ ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 := by
  have hsum2 : Summable fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2 :=
    ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ))).comp_injective
      Nat.succ_injective).congr fun k ↦ by simp [Nat.cast_succ]
  have hz : riemannZeta ((n : ℂ) + 2) = ∑' k : ℕ, (1 : ℂ) / ((k : ℂ) + 1) ^ (n + 2) := by
    rw [show (n : ℂ) + 2 = (((n + 2 : ℕ) : ℂ)) by push_cast; rfl,
      zeta_eq_tsum_one_div_nat_add_one_cpow (by simp; linarith [Nat.cast_nonneg (α := ℝ) n])]
    exact tsum_congr fun k ↦ by rw [Complex.cpow_natCast]
  have hnorm_term (k : ℕ) :
      ‖(1 : ℂ) / ((k : ℂ) + 1) ^ (n + 2)‖ = (1 : ℝ) / ((k : ℝ) + 1) ^ (n + 2) := by
    rw [norm_div, norm_one, norm_pow,
      show (k : ℂ) + 1 = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hle_term (k : ℕ) :
      ‖(1 : ℂ) / ((k : ℂ) + 1) ^ (n + 2)‖ ≤ (1 : ℝ) / ((k : ℝ) + 1) ^ 2 := by
    rw [hnorm_term]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by omega))
  have hs_norm : Summable fun k : ℕ ↦ ‖(1 : ℂ) / ((k : ℂ) + 1) ^ (n + 2)‖ :=
    hsum2.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_term
  rw [hz]
  exact (norm_tsum_le_tsum_norm hs_norm).trans (hs_norm.tsum_le_tsum hle_term hsum2)

private lemma ascPochhammer_eval_ne_zero' {d : ℂ} (hd : ∀ k : ℕ, d ≠ -(2 * k : ℂ)) (j : ℕ) :
    (ascPochhammer ℂ j).eval (d / 2) ≠ 0 := by
  intro h
  rw [ascPochhammer_eval_eq_zero_iff] at h
  obtain ⟨k, _, hk⟩ := h
  exact hd k (by rw [show d = -2 * (-(d / 2)) by ring, ← hk]; ring)

private lemma factorial_div_norm_ascPochhammer_le {d : ℂ} (hd : ∀ k : ℤ, d / 2 ≠ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, (k ! : ℝ) / ‖(ascPochhammer ℂ k).eval (d / 2)‖ ≤ C * 2 ^ k := by
  have hd_nat : ∀ k : ℕ, d ≠ -(2 * k : ℂ) := hd_nat_of_int hd
  let a : ℕ → ℝ := fun k ↦ (k ! : ℝ) / (‖(ascPochhammer ℂ k).eval (d / 2)‖ * 2 ^ k)
  let r₀ : ℕ := Nat.ceil (2 * ‖d / 2‖) + 1
  have hr₀_ge : 2 * ‖d / 2‖ + 1 ≤ (r₀ : ℝ) := by
    dsimp [r₀]; push_cast; linarith [Nat.le_ceil (2 * ‖d / 2‖)]
  have hstep (k : ℕ) (hk : r₀ ≤ k) : a (k + 1) ≤ a k := by
    have hkr : (r₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hne_k : ‖(ascPochhammer ℂ k).eval (d / 2)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (ascPochhammer_eval_ne_zero' hd_nat k)
    have hnorm_ge : ((k : ℝ) + 1) ≤ 2 * ‖d / 2 + (k : ℂ)‖ := by
      have htri : (k : ℝ) = ‖(k : ℂ)‖ := by
        rw [Complex.norm_natCast]
      have hsub : ‖(k : ℂ)‖ ≤ ‖d / 2 + (k : ℂ)‖ + ‖d / 2‖ := by
        simpa [add_sub_cancel_left] using norm_sub_le (d / 2 + (k : ℂ)) (d / 2)
      linarith
    have hden_pos : 0 < 2 * ‖d / 2 + (k : ℂ)‖ := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hratio : ((k : ℝ) + 1) / (2 * ‖d / 2 + (k : ℂ)‖) ≤ 1 :=
      (div_le_one hden_pos).mpr hnorm_ge
    have heq : a (k + 1) = (((k : ℝ) + 1) / (2 * ‖d / 2 + (k : ℂ)‖)) * a k := by
      dsimp only [a]
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, ascPochhammer_succ_eval, norm_mul,
        pow_succ']
      field_simp [hne_k, (by positivity : (2 : ℝ) ^ k ≠ 0), hden_pos.ne']
    rw [heq]
    exact mul_le_of_le_one_left (by dsimp [a]; positivity) hratio
  have htail (t : ℕ) : a (r₀ + t) ≤ a r₀ := by
    induction t with
    | zero => simp
    | succ t ih => exact (hstep (r₀ + t) (Nat.le_add_right r₀ t)).trans ih
  let C : ℝ := 1 + ∑ j ∈ Finset.range (r₀ + 1), a j
  have ha_nn (k : ℕ) : 0 ≤ a k := by dsimp [a]; positivity
  have hC_pos : 0 < C := by
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (r₀ + 1), a j := Finset.sum_nonneg fun j _ ↦ ha_nn j
    dsimp [C]; linarith
  refine ⟨C, hC_pos, fun k ↦ ?_⟩
  have ha_le : a k ≤ C := by
    by_cases hk : k ≤ r₀
    · have hle : a k ≤ ∑ j ∈ Finset.range (r₀ + 1), a j :=
        Finset.single_le_sum (fun j _ ↦ ha_nn j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      dsimp [C]; linarith
    · push Not at hk
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk.le
      have h0 : a r₀ ≤ ∑ j ∈ Finset.range (r₀ + 1), a j :=
        Finset.single_le_sum (fun j _ ↦ ha_nn j) (Finset.mem_range.mpr (Nat.lt_succ_self r₀))
      exact (htail t).trans (by dsimp [C]; linarith)
  have h2pos : (0 : ℝ) < 2 ^ k := by positivity
  rw [div_le_iff₀ (norm_pos_iff.mpr (ascPochhammer_eval_ne_zero' hd_nat k))]
  have ha_eq : (k ! : ℝ) = a k * (‖(ascPochhammer ℂ k).eval (d / 2)‖ * 2 ^ k) := by
    have hne : ‖(ascPochhammer ℂ k).eval (d / 2)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (ascPochhammer_eval_ne_zero' hd_nat k)
    dsimp only [a]
    field_simp [hne, h2pos.ne']
  rw [ha_eq]
  calc a k * (‖(ascPochhammer ℂ k).eval (d / 2)‖ * 2 ^ k)
      ≤ C * (‖(ascPochhammer ℂ k).eval (d / 2)‖ * 2 ^ k) :=
        mul_le_mul_of_nonneg_right ha_le (by positivity)
    _ = C * 2 ^ k * ‖(ascPochhammer ℂ k).eval (d / 2)‖ := by ring

private lemma norm_polyJ_eval_le {d : ℂ} (hd : ∀ k : ℤ, d / 2 ≠ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (z : ℂ),
      ‖(polyJ d m).eval z‖ ≤ C * (Real.sqrt (8 * ‖z‖) + ‖z - 1‖) ^ m := by
  obtain ⟨C, hC_pos, hC⟩ := factorial_div_norm_ascPochhammer_le hd
  refine ⟨C, hC_pos, fun m z ↦ ?_⟩
  rw [polyJ_eq_binom_sum (hd_nat_of_int hd) m, Polynomial.eval_finsetSum]
  let g : ℕ → ℝ := fun j ↦ (m.choose j : ℝ) * (Real.sqrt (8 * ‖z‖)) ^ j * ‖z - 1‖ ^ (m - j)
  have hg_nn (j : ℕ) : 0 ≤ g j := by dsimp [g]; positivity
  have hterm (k : ℕ) :
      ‖(if 2 * k ≤ m then
          Polynomial.C (((m.choose (2 * k) * (2 * k).choose k * k ! : ℕ) : ℂ) /
            (ascPochhammer ℂ k).eval (d / 2)) * ((-Polynomial.X) ^ k * (1 - Polynomial.X) ^ (m -
              2 * k))
        else 0).eval z‖ ≤ if 2 * k ≤ m then C * g (2 * k) else 0 := by
    split_ifs with h2k
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_neg,
        Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
      rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_pow, norm_sub_rev 1 z]
      have hchoose : ((2 * k).choose k : ℝ) ≤ 4 ^ k := by
        have hle : (2 * k).choose k ≤ ∑ j ∈ Finset.range (2 * k + 1), (2 * k).choose j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_range.mpr (by omega))
        rw [Nat.sum_range_choose] at hle
        have hR : ((2 * k).choose k : ℝ) ≤ ((2 ^ (2 * k) : ℕ) : ℝ) := by exact_mod_cast hle
        simpa [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num] using hR
      have hsq : (8 * ‖z‖) ^ k = (Real.sqrt (8 * ‖z‖)) ^ (2 * k) := by
        rw [pow_mul, Real.sq_sqrt (by positivity)]
      have hfac := hC k
      rw [Nat.cast_mul, Nat.cast_mul, norm_mul, norm_mul, Complex.norm_natCast,
        Complex.norm_natCast, Complex.norm_natCast]
      calc (m.choose (2 * k) : ℝ) * ((2 * k).choose k : ℝ) * (k ! : ℝ) /
              ‖(ascPochhammer ℂ k).eval (d / 2)‖ * (‖z‖ ^ k * ‖z - 1‖ ^ (m - 2 * k))
          = (m.choose (2 * k) : ℝ) * ((2 * k).choose k : ℝ) *
              ((k ! : ℝ) / ‖(ascPochhammer ℂ k).eval (d / 2)‖) *
              (‖z‖ ^ k * ‖z - 1‖ ^ (m - 2 * k)) := by ring
        _ ≤ (m.choose (2 * k) : ℝ) * 4 ^ k * (C * 2 ^ k) *
              (‖z‖ ^ k * ‖z - 1‖ ^ (m - 2 * k)) := by gcongr
        _ = C * ((m.choose (2 * k) : ℝ) * (8 * ‖z‖) ^ k * ‖z - 1‖ ^ (m - 2 * k)) := by
              rw [show (8 * ‖z‖ : ℝ) ^ k = (4 : ℝ) ^ k * (2 : ℝ) ^ k * ‖z‖ ^ k by
                rw [← mul_pow, ← mul_pow]; norm_num]; ring
        _ = C * g (2 * k) := by rw [hsq]
    · simp
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ hterm k).trans ?_)
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun a b h ↦ by dsimp at h; omega
  let S₀ : Finset ℕ := (Finset.range (m + 1)).filter (fun k ↦ 2 * k ≤ m)
  have hsum_eq :
      ∑ k ∈ Finset.range (m + 1), (if 2 * k ≤ m then C * g (2 * k) else 0) =
        C * ∑ j ∈ S₀.image (fun k ↦ 2 * k), g j := by
    rw [← Finset.sum_filter, ← Finset.mul_sum, Finset.sum_image (fun a _ b _ h ↦ hinj h)]
  have hsub : S₀.image (fun k ↦ 2 * k) ⊆ Finset.range (m + 1) := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
    rw [Finset.mem_filter] at hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk.2)
  rw [hsum_eq]
  refine mul_le_mul_of_nonneg_left
    ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hg_nn j).trans_eq ?_) hC_pos.le
  rw [add_pow]
  exact Finset.sum_congr rfl fun j _ ↦ by dsimp [g]; ring

private lemma choose_succ_le_succ_mul_choose (k r : ℕ) (hr : r ≤ k) :
    (k + 1).choose r ≤ (k + 1) * k.choose r := by
  have hmul : (k + 1) * k.choose r = (k + 1).choose r * (k + 1 - r) := by
    have h1 := Nat.add_one_mul_choose_eq k (k - r)
    rw [Nat.choose_symm hr, show k - r + 1 = k + 1 - r by omega,
      Nat.choose_symm (by omega : r ≤ k + 1)] at h1
    exact h1
  rw [hmul]
  exact Nat.le_mul_of_pos_right _ (by omega)

private lemma norm_polyP_eval_le {d : ℂ} (hd : ∀ k : ℤ, d / 2 ≠ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (z : ℂ),
      ‖(polyP d (k + 1)).eval z‖ ≤
        C * (Real.sqrt (8 * ‖z‖) + ‖z - 1‖) * ((k + 2 : ℝ)) *
          (3 * ‖z - 1‖ + Real.sqrt (8 * ‖z‖)) ^ (k + 1) := by
  obtain ⟨C, hC_pos, hJ⟩ := norm_polyJ_eval_le hd
  refine ⟨C, hC_pos, fun k z ↦ ?_⟩
  let A : ℝ := Real.sqrt (8 * ‖z‖) + ‖z - 1‖
  let S : ℝ := 3 * ‖z - 1‖ + Real.sqrt (8 * ‖z‖)
  have hS_eq : S = 2 * ‖z - 1‖ + A := by dsimp [S, A]; ring
  have hA_le_S : A ≤ S := by rw [hS_eq]; linarith [norm_nonneg (z - 1)]
  rw [polyP_eq_binom_poly d (by omega : 1 ≤ k + 1), Polynomial.eval_neg, norm_neg,
    Polynomial.eval_finsetSum]
  have hrew :
      (∑ m ∈ Finset.Icc 1 (k + 1),
        (Polynomial.C ((k + 1).choose (m - 1) : ℂ) *
          (((2 : Polynomial ℂ) * (Polynomial.X - 1)) ^ (k + 1 + 1 - m) * polyJ d m +
            ((2 : Polynomial ℂ) * (Polynomial.X - 1)) ^ (k + 1 - m) *
              polyJ d (m + 1))).eval z) =
        ∑ r ∈ Finset.range (k + 1),
          ((k + 1).choose r : ℂ) *
            ((2 * (z - 1)) ^ (k + 1 - r) * (polyJ d (r + 1)).eval z +
              (2 * (z - 1)) ^ (k - r) * (polyJ d (r + 2)).eval z) :=
    Finset.sum_bij (fun m _ ↦ m - 1)
      (fun m hm ↦ by rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega)
      (fun m₁ hm₁ m₂ hm₂ _ ↦ by rw [Finset.mem_Icc] at hm₁ hm₂; omega)
      (fun r hr ↦ by
        rw [Finset.mem_range] at hr
        exact ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      fun m hm ↦ by
        rw [Finset.mem_Icc] at hm
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
          Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_one]
        rw [show k + 1 + 1 - m = k + 1 - (m - 1) by omega,
          show k + 1 - m = k - (m - 1) by omega, show m - 1 + 1 = m by omega,
          show m - 1 + 2 = m + 1 by omega]
  rw [hrew]
  have hterm (r : ℕ) (hr : r ∈ Finset.range (k + 1)) :
      ‖((k + 1).choose r : ℂ) *
          ((2 * (z - 1)) ^ (k + 1 - r) * (polyJ d (r + 1)).eval z +
            (2 * (z - 1)) ^ (k - r) * (polyJ d (r + 2)).eval z)‖ ≤
        C * A * (((k + 1).choose r : ℝ) * (2 * ‖z - 1‖) ^ (k + 1 - r) * A ^ r) +
          C * A ^ 2 * ((k + 1 : ℝ)) * ((k.choose r : ℝ) * (2 * ‖z - 1‖) ^ (k - r) * A ^ r) := by
    have hr_le : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hch : ((k + 1).choose r : ℝ) ≤ ((k + 1 : ℝ)) * (k.choose r : ℝ) := by
      exact_mod_cast choose_succ_le_succ_mul_choose k r hr_le
    have h2n : ‖(2 : ℂ) * (z - 1)‖ = 2 * ‖z - 1‖ := by
      rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    rw [norm_mul, norm_natCast]
    have hadd := norm_add_le
      ((2 * (z - 1)) ^ (k + 1 - r) * (polyJ d (r + 1)).eval z)
      ((2 * (z - 1)) ^ (k - r) * (polyJ d (r + 2)).eval z)
    rw [norm_mul, norm_pow, h2n, norm_mul, norm_pow, h2n] at hadd
    have hj1 : ‖(polyJ d (r + 1)).eval z‖ ≤ C * A ^ (r + 1) := hJ (r + 1) z
    have hj2 : ‖(polyJ d (r + 2)).eval z‖ ≤ C * A ^ (r + 2) := hJ (r + 2) z
    have hpart1 : ((k + 1).choose r : ℝ) * ((2 * ‖z - 1‖) ^ (k + 1 - r) *
        ‖(polyJ d (r + 1)).eval z‖) ≤
        C * A * (((k + 1).choose r : ℝ) * (2 * ‖z - 1‖) ^ (k + 1 - r) * A ^ r) := by
      calc ((k + 1).choose r : ℝ) * ((2 * ‖z - 1‖) ^ (k + 1 - r) *
              ‖(polyJ d (r + 1)).eval z‖)
          ≤ ((k + 1).choose r : ℝ) * ((2 * ‖z - 1‖) ^ (k + 1 - r) * (C * A ^ (r + 1))) := by
            gcongr
        _ = C * A * (((k + 1).choose r : ℝ) * (2 * ‖z - 1‖) ^ (k + 1 - r) * A ^ r) := by
            rw [pow_succ]; ring
    have hpart2 : ((k + 1).choose r : ℝ) * ((2 * ‖z - 1‖) ^ (k - r) *
        ‖(polyJ d (r + 2)).eval z‖) ≤
        C * A ^ 2 * ((k + 1 : ℝ)) * ((k.choose r : ℝ) * (2 * ‖z - 1‖) ^ (k - r) * A ^ r) := by
      calc ((k + 1).choose r : ℝ) * ((2 * ‖z - 1‖) ^ (k - r) *
              ‖(polyJ d (r + 2)).eval z‖)
          ≤ ((k + 1 : ℝ) * (k.choose r : ℝ)) *
              ((2 * ‖z - 1‖) ^ (k - r) * (C * A ^ (r + 2))) := by gcongr
        _ = C * A ^ 2 * ((k + 1 : ℝ)) *
              ((k.choose r : ℝ) * (2 * ‖z - 1‖) ^ (k - r) * A ^ r) := by
            rw [pow_add]; ring
    calc ((k + 1).choose r : ℝ) *
            ‖(2 * (z - 1)) ^ (k + 1 - r) * (polyJ d (r + 1)).eval z +
              (2 * (z - 1)) ^ (k - r) * (polyJ d (r + 2)).eval z‖
        ≤ ((k + 1).choose r : ℝ) *
            ((2 * ‖z - 1‖) ^ (k + 1 - r) * ‖(polyJ d (r + 1)).eval z‖ +
              (2 * ‖z - 1‖) ^ (k - r) * ‖(polyJ d (r + 2)).eval z‖) := by gcongr
      _ = ((k + 1).choose r : ℝ) * ((2 * ‖z - 1‖) ^ (k + 1 - r) *
              ‖(polyJ d (r + 1)).eval z‖) +
            ((k + 1).choose r : ℝ) * ((2 * ‖z - 1‖) ^ (k - r) *
              ‖(polyJ d (r + 2)).eval z‖) := by ring
      _ ≤ _ := add_le_add hpart1 hpart2
  have hs1 :
      ∑ r ∈ Finset.range (k + 1),
          C * A * (((k + 1).choose r : ℝ) * (2 * ‖z - 1‖) ^ (k + 1 - r) * A ^ r) ≤
        C * A * S ^ (k + 1) := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun r ↦ ((k + 1).choose r : ℝ) * (2 * ‖z - 1‖) ^ (k + 1 - r) * A ^ r)
      (Finset.range_mono (Nat.le_succ (k + 1))) (fun _ _ _ ↦ by positivity)
    refine hsub.trans_eq ?_
    rw [hS_eq, add_comm (2 * ‖z - 1‖) A, add_pow]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hs2 :
      ∑ r ∈ Finset.range (k + 1),
          C * A ^ 2 * ((k + 1 : ℝ)) * ((k.choose r : ℝ) * (2 * ‖z - 1‖) ^ (k - r) * A ^ r) ≤
        C * A * ((k + 1 : ℝ)) * S ^ (k + 1) := by
    rw [← Finset.mul_sum]
    have hbin : ∑ r ∈ Finset.range (k + 1),
        (k.choose r : ℝ) * (2 * ‖z - 1‖) ^ (k - r) * A ^ r = S ^ k := by
      rw [hS_eq, add_comm (2 * ‖z - 1‖) A, add_pow]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hbin]
    calc C * A ^ 2 * ((k + 1 : ℝ)) * S ^ k
        = C * A * ((k + 1 : ℝ)) * (A * S ^ k) := by ring
      _ ≤ C * A * ((k + 1 : ℝ)) * (S * S ^ k) := by gcongr
      _ = C * A * ((k + 1 : ℝ)) * S ^ (k + 1) := by rw [← pow_succ']
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_add_distrib]
  calc (∑ r ∈ Finset.range (k + 1),
          C * A * (((k + 1).choose r : ℝ) * (2 * ‖z - 1‖) ^ (k + 1 - r) * A ^ r)) +
        ∑ r ∈ Finset.range (k + 1),
          C * A ^ 2 * ((k + 1 : ℝ)) * ((k.choose r : ℝ) * (2 * ‖z - 1‖) ^ (k - r) * A ^ r)
      ≤ C * A * S ^ (k + 1) + C * A * ((k + 1 : ℝ)) * S ^ (k + 1) := add_le_add hs1 hs2
    _ = C * A * ((k + 2 : ℝ)) * S ^ (k + 1) := by ring

private lemma summable_nat_add_two_mul_pow_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun m : ℕ ↦ ((m + 2 : ℝ)) * r ^ (m + 1) := by
  have hr : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have hs1 : Summable fun m : ℕ ↦ (m : ℝ) ^ 1 * r ^ m :=
    summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have hs0 : Summable fun m : ℕ ↦ (m : ℝ) ^ 0 * r ^ m :=
    summable_pow_mul_geometric_of_norm_lt_one 0 hr
  exact ((hs1.add (hs0.mul_left 2)).mul_right r).congr fun m ↦ by
    simp [pow_succ]; ring

/-- Inside the convergence disk, the full `eq (1943–1951)` infinite series is `Summable`. -/
theorem summable_eq1943_series {d_dim : ℕ} {d : ℂ} (hd : ∀ k : ℤ, d / 2 ≠ k)
    {D : ℂ} (_hD : D ≠ 0) (ω : ℝ) (k : EuclideanSpace ℝ (Fin d_dim))
    (_hM : calM D (ω : ℂ) k ≠ 0) (hb : ℂ)
    (hconv : ‖hb * D * calM D (ω : ℂ) k / (8 * Real.pi)‖ *
      (3 * ‖(‖k‖ ^ 2 : ℂ) / calM D (ω : ℂ) k - 1‖ +
        Real.sqrt (8 * ‖(‖k‖ ^ 2 : ℂ) / calM D (ω : ℂ) k‖)) < 1) :
    let k2 : ℂ := (‖k‖ ^ 2 : ℂ)
    let M : ℂ := calM D (ω : ℂ) k
    let z : ℂ := k2 / M
    Summable fun m : ℕ ↦
      riemannZeta (m + 2) * (hb * D * M / (8 * Real.pi)) ^ (m + 2) *
        (polyP d (m + 1)).eval z := by
  intro k2 M z
  let w : ℂ := hb * D * M / (8 * Real.pi)
  let A : ℝ := Real.sqrt (8 * ‖z‖) + ‖z - 1‖
  let S : ℝ := 3 * ‖z - 1‖ + Real.sqrt (8 * ‖z‖)
  obtain ⟨C, _, hP⟩ := norm_polyP_eval_le hd
  let Bz : ℝ := ∑' j : ℕ, (1 : ℝ) / ((j : ℝ) + 1) ^ 2
  have hr0 : 0 ≤ ‖w‖ * S := mul_nonneg (norm_nonneg w) (by dsimp [S]; positivity)
  have hhs := (summable_nat_add_two_mul_pow_of_lt_one hr0 hconv).mul_left (Bz * C * A * ‖w‖)
  refine Summable.of_norm_bounded hhs fun m ↦ ?_
  have hz_bd : ‖riemannZeta ((m : ℂ) + 2)‖ ≤ Bz := norm_riemannZeta_nat_add_two_le m
  have hp_bd : ‖(polyP d (m + 1)).eval z‖ ≤ C * A * ((m + 2 : ℝ)) * S ^ (m + 1) := hP m z
  rw [norm_mul, norm_mul, norm_pow]
  calc ‖riemannZeta ((m : ℂ) + 2)‖ * ‖w‖ ^ (m + 2) * ‖(polyP d (m + 1)).eval z‖
      ≤ Bz * ‖w‖ ^ (m + 2) * (C * A * ((m + 2 : ℝ)) * S ^ (m + 1)) := by
        gcongr
    _ = Bz * C * A * ‖w‖ * (((m + 2 : ℝ)) * (‖w‖ * S) ^ (m + 1)) := by
        rw [pow_succ', mul_pow]; ring

/-- Inside the convergence disk, the even-indexed `eq (277–296)` infinite series is `Summable`. -/
theorem summable_eq277_series {d_dim : ℕ} {d : ℂ} (hd : ∀ k : ℤ, d / 2 ≠ k)
    {D : ℂ} (hD : D ≠ 0) (ω : ℝ) (k : EuclideanSpace ℝ (Fin d_dim))
    (hM : calM D (ω : ℂ) k ≠ 0) (hb : ℂ)
    (hconv : ‖hb * D * calM D (ω : ℂ) k / (8 * Real.pi)‖ *
      (3 * ‖(‖k‖ ^ 2 : ℂ) / calM D (ω : ℂ) k - 1‖ +
        Real.sqrt (8 * ‖(‖k‖ ^ 2 : ℂ) / calM D (ω : ℂ) k‖)) < 1) :
    let k2 : ℂ := (‖k‖ ^ 2 : ℂ)
    let M : ℂ := calM D (ω : ℂ) k
    let z : ℂ := k2 / M
    Summable fun j : ℕ ↦
      riemannZeta (2 * (j + 1)) * (hb / (8 * Real.pi)) ^ (2 * (j + 1)) *
        (D * k2 - 2 * Complex.I * (ω : ℂ)) ^ (2 * (j + 1)) *
        (polyP d (2 * j + 1)).eval z := by
  intro k2 M z
  have hDM : D * M = D * k2 - 2 * Complex.I * (ω : ℂ) := by
    dsimp only [M, k2]; rw [calM_def]; field_simp [hD]
  have hs := (summable_eq1943_series hd hD ω k hM hb hconv).comp_injective
    (fun a b (h : 2 * a = 2 * b) ↦ by omega)
  refine hs.congr fun j ↦ ?_
  dsimp only [Function.comp_def]
  have hpow : (hb * D * M / (8 * Real.pi)) ^ (2 * j + 2) =
      (hb / (8 * Real.pi)) ^ (2 * (j + 1)) *
        (D * k2 - 2 * Complex.I * (ω : ℂ)) ^ (2 * (j + 1)) := by
    rw [show hb * D * M / (8 * Real.pi) = (hb / (8 * Real.pi)) * (D * M) by ring,
      hDM, mul_pow, show 2 * j + 2 = 2 * (j + 1) by omega]
  rw [hpow, show ((2 * j : ℕ) : ℂ) + 2 = 2 * ((j : ℂ) + 1) by push_cast; ring]; ring

/-- Repaired `eq (1943–1951)` -> `eq (277–296)` infinite-series bridge (`tsum`): inside the
convergence disk, both series are `Summable` and dropping all vanishing odd-index terms
$\mathcal{P}_{d,2k+1} = 0$ reproduces `eq (277–296)`. -/
theorem eq1943_repaired_to_eq277 {d_dim : ℕ} {d : ℂ} (hd : ∀ k : ℤ, d / 2 ≠ k)
    {D : ℂ} (hD : D ≠ 0) (ω : ℝ) (k : EuclideanSpace ℝ (Fin d_dim))
    (hb σ χ lam β : ℂ) (hβ : β ≠ 0) (hdelta : diffusiveDenom D (ω, k) ≠ 0)
    (hM : calM D (ω : ℂ) k ≠ 0)
    (hconv : ‖hb * D * calM D (ω : ℂ) k / (8 * Real.pi)‖ *
      (3 * ‖(‖k‖ ^ 2 : ℂ) / calM D (ω : ℂ) k - 1‖ +
        Real.sqrt (8 * ‖(‖k‖ ^ 2 : ℂ) / calM D (ω : ℂ) k‖)) < 1) :
    let k2 : ℂ := (‖k‖ ^ 2 : ℂ)
    let M : ℂ := calM D (ω : ℂ) k
    let z : ℂ := k2 / M
    let delta : ℂ := diffusiveDenom D (ω, k)
    let loopI : ℂ :=
      (2 * Complex.I * (ω : ℂ) / D) * (M ^ (d / 2 - 1) / ((16 * Real.pi : ℝ) : ℂ) ^ (d / 2)) *
        Complex.Gamma (1 - d / 2) *
        (1 - 2 * ∑' m : ℕ,
          riemannZeta (m + 2) * (hb * D * M / (8 * Real.pi)) ^ (m + 2) *
            (polyP d (m + 1)).eval z)
    k2 * σ / delta + (k2 ^ 2 * χ ^ 2 * lam ^ 2 / (2 * β * delta ^ 2)) * loopI =
      k2 * σ / (D * k2 - Complex.I * (ω : ℂ)) +
        (Complex.I * (ω : ℂ) * k2 ^ 2 / (D * k2 - Complex.I * (ω : ℂ)) ^ 2) *
          (χ ^ 2 * lam ^ 2 / (β * D)) *
          (Complex.Gamma (1 - d / 2) / ((16 * Real.pi : ℝ) : ℂ) ^ (d / 2)) *
          (k2 - 2 * Complex.I * (ω : ℂ) / D) ^ (d / 2 - 1) *
          (1 - 2 * ∑' j : ℕ,
            riemannZeta (2 * (j + 1)) * (hb / (8 * Real.pi)) ^ (2 * (j + 1)) *
              (D * k2 - 2 * Complex.I * (ω : ℂ)) ^ (2 * (j + 1)) *
              (polyP d (2 * j + 1)).eval z) := by
  intro k2 M z delta loopI
  have hDM : D * M = D * k2 - 2 * Complex.I * (ω : ℂ) := by
    dsimp only [M, k2]; rw [calM_def]; field_simp [hD]
  have hd_nat : ∀ j : ℕ, d ≠ -(2 * j : ℂ) := hd_nat_of_int hd
  let f : ℕ → ℂ := fun m ↦
    riemannZeta (m + 2) * (hb * D * M / (8 * Real.pi)) ^ (m + 2) * (polyP d (m + 1)).eval z
  let g : ℕ → ℂ := fun j ↦
    riemannZeta (2 * (j + 1)) * (hb / (8 * Real.pi)) ^ (2 * (j + 1)) *
      (D * k2 - 2 * Complex.I * (ω : ℂ)) ^ (2 * (j + 1)) * (polyP d (2 * j + 1)).eval z
  have hsR : Summable g := summable_eq277_series hd hD ω k hM hb hconv
  have heven : (fun j : ℕ ↦ f (2 * j)) = g := by
    ext j
    dsimp only [f, g]
    have hpow : (hb * D * M / (8 * Real.pi)) ^ (2 * j + 2) =
        (hb / (8 * Real.pi)) ^ (2 * (j + 1)) *
          (D * k2 - 2 * Complex.I * (ω : ℂ)) ^ (2 * (j + 1)) := by
      rw [show hb * D * M / (8 * Real.pi) = (hb / (8 * Real.pi)) * (D * M) by ring,
        hDM, mul_pow, show 2 * j + 2 = 2 * (j + 1) by omega]
    rw [hpow, show ((2 * j : ℕ) : ℂ) + 2 = 2 * ((j : ℂ) + 1) by push_cast; ring]; ring
  have hodd_fun : ∀ j : ℕ, f (2 * j + 1) = 0 := by
    intro j
    dsimp only [f]
    have hodd : polyP d (2 * j + 1 + 1) = 0 := by
      simpa [show 2 * j + 1 + 1 = 2 * (j + 1) by omega] using polyP_even_eq_zero hd_nat (j + 1)
    simp [hodd]
  have htsum : ∑' m : ℕ, f m = ∑' j : ℕ, g j := by
    have he := tsum_even_add_odd (f := f) (by rw [heven]; exact hsR)
      (by simp_rw [hodd_fun]; exact summable_zero)
    simp only [heven, hodd_fun, tsum_zero, add_zero] at he
    exact he.symm
  have hdelta_eq : delta = D * k2 - Complex.I * (ω : ℂ) := diffusiveDenom_def D (ω, k)
  have hdelta_ne : delta ≠ 0 := hdelta
  have hpref (S : ℂ) :
      (k2 ^ 2 * χ ^ 2 * lam ^ 2 / (2 * β * delta ^ 2)) *
          ((2 * Complex.I * (ω : ℂ) / D) * (M ^ (d / 2 - 1) / ((16 * Real.pi : ℝ) : ℂ) ^ (d / 2)) *
            Complex.Gamma (1 - d / 2) * S) =
        (Complex.I * (ω : ℂ) * k2 ^ 2 / delta ^ 2) * (χ ^ 2 * lam ^ 2 / (β * D)) *
          (Complex.Gamma (1 - d / 2) / ((16 * Real.pi : ℝ) : ℂ) ^ (d / 2)) *
          M ^ (d / 2 - 1) * S := by
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hβ hD) (pow_ne_zero 2 hdelta_ne))
    field_simp [hβ, hD, hdelta_ne]
  dsimp only [loopI]
  change k2 * σ / delta + (k2 ^ 2 * χ ^ 2 * lam ^ 2 / (2 * β * delta ^ 2)) *
      ((2 * Complex.I * (ω : ℂ) / D) *
        (M ^ (d / 2 - 1) / ((16 * Real.pi : ℝ) : ℂ) ^ (d / 2)) *
        Complex.Gamma (1 - d / 2) * (1 - 2 * ∑' m : ℕ, f m)) = _
  rw [htsum, hpref, hdelta_eq]
  rfl

end

end Papers.arxiv_2601_22140
