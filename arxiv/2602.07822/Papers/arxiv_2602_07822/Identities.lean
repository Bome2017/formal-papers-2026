module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kruchinin, Vladimir Kruchinin, "A
   Family of Generating Functions for Reciprocal Binomial Coefficients and Its Applications",
   arXiv:2602.07822, https://arxiv.org/abs/2602.07822. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07822.ParityAndIntegralSums

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.MvPowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Log
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Combinatorial Identities from Generating Functions for Reciprocal Binomials

Formalization of Section 4.2 (lines 871--1052) of Dmitry Kruchinin and Vladimir Kruchinin, *"A
Family of Generating Functions for Reciprocal Binomial Coefficients and Its Applications"*
(`arXiv:2602.07822`, `ReciprecalBinomial_26_AAM_v3_engl.tex`), covering:
1. Harmonic-number identity `\eqref{iden7}` (lines 877--904) via $S_9(x)$ and the harmonic
   generating series $H(x)$;
2. Diagonal Fibonacci identity `\eqref{iden6}` (lines 910--942) via $S_{10}(x)$ and the
   alternating shifted Fibonacci series, together with a formal disproof of the sign error on the
   first logarithmic term in line 929 (Erratum 9);
3. Repaired alternating sum representation `\eqref{iden5}` (lines 948--972) via
   $I(x, y) = x \cdot \frac{\log(1 + u(x, y))}{u(x, y)}$, together with Erratum 10 counterexamples
   refuting the printed upper limit $k \le n$ at $(n, m) = (1, 0)$ and $(2, 1)$;
4. Difference identity `\eqref{iden_diff}` (lines 976--1007) via $(1 - x) J(x, y)$;
5. Inverse binomial identity `\eqref{IdenPascal}` (lines 1011--1025) via
   $\partial_x I\bigl(x, \frac{y}{1 - x}\bigr) = \frac{1}{1 - x - xy}$;
6. Dilogarithm-binomial identity `\eqref{iden_Li}` (lines 1031--1049) via
   $J\bigl(x, \frac{y}{1 - x}\bigr)$.

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Harmonic and Fibonacci identities (Section 4.2)**:
  `Papers.arxiv_2602_07822.iden7`, `Papers.arxiv_2602_07822.iden6`,
  `Papers.arxiv_2602_07822.erratum_iden6_proof_sign_ne`.
- **Alternating sums and difference identities (Section 4.2)**:
  `Papers.arxiv_2602_07822.genFunI_eq_X_zero_mul_subst`,
  `Papers.arxiv_2602_07822.iden5`, `Papers.arxiv_2602_07822.erratum_iden5_printed_ne`,
  `Papers.arxiv_2602_07822.one_sub_X_zero_mul_genFunJ`,
  `Papers.arxiv_2602_07822.iden_diff`.
- **Composition identities (Section 4.2)**:
  `Papers.arxiv_2602_07822.genFunI_subst_div_one_sub_X_zero`,
  `Papers.arxiv_2602_07822.pderiv_zero_genFunI_subst_div_one_sub_X_zero`,
  `Papers.arxiv_2602_07822.idenPascal`, `Papers.arxiv_2602_07822.idenPascal_pos`,
  `Papers.arxiv_2602_07822.genFunJ_subst_div_one_sub_X_zero`,
  `Papers.arxiv_2602_07822.idenLi`.

## Source correspondence

Corresponds to `ReciprecalBinomial_26_AAM_v3_engl.tex`,
Section 4.2 (lines 871--1052):
- `\eqref{iden7}` (lines 877--904): `iden7`;
- `\eqref{iden6}` (lines 910--942): `iden6`, `erratum_iden6_proof_sign_ne`;
- `\eqref{iden5}` (lines 948--972): `genFunI_eq_X_zero_mul_subst`, `iden5`,
  `erratum_iden5_printed_ne`;
- `\eqref{iden_diff}` (lines 976--1007): `one_sub_X_zero_mul_genFunJ`, `iden_diff`;
- `\eqref{IdenPascal}` (lines 1011--1025): `pderiv_zero_genFunI_subst_div_one_sub_X_zero`,
  `idenPascal`, `idenPascal_pos`;
- `\eqref{iden_Li}` (lines 1031--1049): `genFunJ_subst_div_one_sub_X_zero`, `idenLi`.

## Formalization Notes

- Line 929 (Erratum 9, `\eqref{iden6}` proof): the displayed formula writes
  $+\frac{2\log(1-x)}{1+x-x^2} - \frac{\log(1+x)}{1+x-x^2}$ instead of
  $-\frac{2\log(1-x)}{1+x-x^2} - \frac{\log(1+x)}{1+x-x^2}$, giving $[x^1] = -3 \ne 1$
  (`erratum_iden6_proof_sign_ne`).
- Lines 948--972 (Erratum 10, `\eqref{iden5}`): the proof omits the prefactor $x$ in
  $I(x, y) = x \frac{\log(1+u)}{u}$ and the printed sum runs up to $k = n$ instead of $k = n - 1$;
  disproved at $(n, m) = (1, 0)$ ($1 \ne 1/2$) and $(2, 1)$ ($1/2 \ne 1/6$) by
  `erratum_iden5_printed_ne`.
-/

public section

open scoped PowerSeries

namespace Papers.arxiv_2602_07822

/-! ### Harmonic and Fibonacci Identities (`\eqref{iden7}`, `\eqref{iden6}`) -/

section HarmonicAndFibonacciIdentities

/-- **Theorem `\eqref{iden7}`** (lines 877--883): for every `n ≥ 1`,
$\frac{1}{n} \sum_{m=0}^{n-1} \binom{n-1}{m}^{-1} = H_n -
\sum_{k=1}^{n-1} \frac{H_{n-k}}{2^k}$. -/
theorem iden7 {n : ℕ} (hn : 1 ≤ n) :
    (n : ℚ)⁻¹ * ∑ m ∈ Finset.range n, recipBinom (n - 1) m =
      harmonic n - ∑ k ∈ Finset.Icc 1 (n - 1), harmonic (n - k) / (2 : ℚ) ^ k := by
  let X : PowerSeries ℚ := PowerSeries.X
  let inv2subX : PowerSeries ℚ := PowerSeries.mk fun k ↦ (2 : ℚ)⁻¹ ^ (k + 1)
  have hu2 : IsUnit (2 - X : PowerSeries ℚ) :=
    isUnit_ps_of_constantCoeff_ne_zero (by simp [X, map_ofNat])
  have hmul2 : (2 - X) * inv2subX = 1 := by
    ext k
    cases k with
    | zero =>
      simp only [sub_mul, map_sub, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_ofNat,
        PowerSeries.constantCoeff_X, zero_mul, sub_zero, map_one, inv2subX, X]
      rw [PowerSeries.constantCoeff_mk]
      norm_num
    | succ r =>
      rw [sub_mul, map_sub, show (2 : PowerSeries ℚ) * inv2subX = (2 : ℚ) • inv2subX by
          rw [Algebra.smul_def, PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
            RingHom.id_apply, map_ofNat],
        PowerSeries.coeff_smul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk, PowerSeries.coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero r)), smul_eq_mul, pow_succ']
      ring
  have hinv2 : Ring.inverse (2 - X) = inv2subX :=
    hu2.mul_left_cancel ((Ring.mul_inverse_cancel _ hu2).trans hmul2.symm)
  have h2sub1 : 2 * (1 - X) * inv2subX = 1 - X * inv2subX := by
    have hsplit : 2 * (1 - X) = (2 - X) - X := by ring
    rw [hsplit, sub_mul, hmul2]
  have hS9_eq : sumS₉ = harmonicSeries - (X * inv2subX) * harmonicSeries := by
    calc
      sumS₉ = -(2 * PowerSeries.logOf (1 - X)) * Ring.inverse (2 - X) := sumS₉_eq
      _ = 2 * (-PowerSeries.logOf (1 - X)) * inv2subX := by rw [hinv2]; ring
      _ = 2 * ((1 - X) * harmonicSeries) * inv2subX := by rw [one_sub_X_mul_harmonicSeries]
      _ = (2 * (1 - X) * inv2subX) * harmonicSeries := by ring
      _ = (1 - X * inv2subX) * harmonicSeries := by rw [h2sub1]
      _ = harmonicSeries - (X * inv2subX) * harmonicSeries := by ring
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have hcoeff := congrArg (PowerSeries.coeff (m + 1)) hS9_eq
  rw [coeff_sumS₉, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)),
    ← Finset.mul_sum] at hcoeff
  rw [hcoeff, map_sub, coeff_harmonicSeries, mul_assoc, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  congr 1
  have hlast : inv2subX.coeff m * harmonicSeries.coeff (m - m) = 0 := by
    rw [tsub_self, coeff_harmonicSeries, harmonic_zero, mul_zero]
  have hrange :
      (∑ j ∈ Finset.range (m + 1),
          PowerSeries.coeff j inv2subX * PowerSeries.coeff (m - j) harmonicSeries) =
        ∑ j ∈ Finset.range m,
          PowerSeries.coeff j inv2subX * PowerSeries.coeff (m - j) harmonicSeries := by
    rw [Finset.sum_range_succ, hlast, add_zero]
  rw [hrange, show m + 1 - 1 = m by omega]
  refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_range] at hj
    simp only [Finset.mem_Icc]
    omega
  · intro _ _ _ _ h; omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j _
    rw [PowerSeries.coeff_mk, coeff_harmonicSeries,
      show m + 1 - (j + 1) = m - j by omega, div_eq_mul_inv, inv_pow]
    ring

/-- **Theorem `\eqref{iden6}`** (lines 910--917): for every `n ≥ 1`,
$\sum_{m=0}^{\lfloor (n-1)/2 \rfloor} \frac{1}{(n-m)\binom{n-m-1}{m}} =
\sum_{i=1}^n \frac{F_i((-1)^n + 2(-1)^{i-1})}{n - i + 1}$. -/
theorem iden6 {n : ℕ} (hn : 1 ≤ n) :
    ∑ m ∈ Finset.range ((n - 1) / 2 + 1),
        ((n - m : ℚ)⁻¹ * recipBinom (n - m - 1) m) =
      ∑ i ∈ Finset.Icc 1 n,
        (Nat.fib i : ℚ) * ((-1 : ℚ) ^ n + 2 * (-1 : ℚ) ^ (i - 1)) / (n - i + 1 : ℚ) := by
  let X : PowerSeries ℚ := PowerSeries.X
  have hu : IsUnit (1 + X - X ^ 2 : PowerSeries ℚ) :=
    isUnit_ps_of_constantCoeff_ne_zero (by simp [X])
  have hinv_fib : Ring.inverse (1 + X - X ^ 2) = altShiftedFibonacciSeries :=
    hu.mul_left_cancel
      ((Ring.mul_inverse_cancel _ hu).trans one_add_X_sub_X_sq_mul_altShiftedFibonacciSeries.symm)
  have hfac : ((1 - X) * (1 - X ^ 2) : PowerSeries ℚ) = (1 - X) ^ 2 * (1 + X) := by ring
  have hlog :
      PowerSeries.logOf ((1 - X) * (1 - X ^ 2)) =
        2 * PowerSeries.logOf (1 - X) + PowerSeries.logOf (1 + X) := by
    rw [hfac, PowerSeries.logOf_mul (by simp [X]) (by simp [X]), logOf_ps_sq (by simp [X])]
  let L : PowerSeries ℚ := -(2 * PowerSeries.logOf (1 - X) + PowerSeries.logOf (1 + X))
  have hS10_eq : sumS₁₀ = L * altShiftedFibonacciSeries := by
    rw [sumS₁₀_eq_factored]
    change -PowerSeries.logOf ((1 - X) * (1 - X ^ 2)) * Ring.inverse (1 + X - X ^ 2) =
      L * altShiftedFibonacciSeries
    rw [hlog, hinv_fib]
  have hL0 : PowerSeries.coeff 0 L = 0 := by simp [L, X, PowerSeries.constantCoeff_logOf]
  have hLj : ∀ j : ℕ, 1 ≤ j →
      PowerSeries.coeff j L = (2 + (-1 : ℚ) ^ j) / (j : ℚ) := by
    intro j hj
    have hlog_sub :
        PowerSeries.logOf (1 - X : PowerSeries ℚ) =
          PowerSeries.mk fun k ↦ (k : ℚ)⁻¹ • (-1 : ℚ) := by
      have h := PowerSeries.logOf_one_sub_C_mul_X (1 : ℚ)
      simpa [X] using h
    have hc_sub : PowerSeries.coeff j (PowerSeries.logOf (1 - X)) = -(j : ℚ)⁻¹ := by
      rw [hlog_sub, PowerSeries.coeff_mk, smul_eq_mul]
      ring
    have hc_add : PowerSeries.coeff j (PowerSeries.logOf (1 + X)) = (-1 : ℚ) ^ (j - 1) / j := by
      rw [coeff_logOf_one_add_X, ite_eq_right_iff.mpr (by omega),
        Algebra.algebraMap_self, RingHom.id_apply]
    have h2mul : PowerSeries.coeff j (2 * PowerSeries.logOf (1 - X)) =
        2 * PowerSeries.coeff j (PowerSeries.logOf (1 - X)) := by
      rw [← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul]
    dsimp only [L]
    rw [map_neg, map_add, h2mul, hc_sub, hc_add]
    have hpow : -(-1 : ℚ) ^ (j - 1) = (-1 : ℚ) ^ j := by
      rw [← neg_one_mul ((-1 : ℚ) ^ (j - 1)), ← pow_succ', Nat.sub_add_cancel hj]
    rw [div_eq_mul_inv, add_div, div_eq_mul_inv, div_eq_mul_inv]
    linear_combination (j : ℚ)⁻¹ * hpow
  have hcoeff := congrArg (PowerSeries.coeff n) hS10_eq
  rw [coeff_sumS₁₀, ite_eq_right_iff.mpr (by omega)] at hcoeff
  rw [hcoeff, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.range_eq_Ico]
  have hsplit : Finset.Ico 0 (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp), hL0, zero_mul, zero_add]
  refine Finset.sum_bij (fun j _ ↦ n - j + 1) ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
  · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
  · intro i hi; simp only [Finset.mem_Icc] at hi
    exact ⟨n - i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    rw [hLj j hj.1, coeff_altShiftedFibonacciSeries,
      show n - j + 1 - 1 = n - j by omega,
      show (n : ℚ) - (n - j + 1 : ℕ) + 1 = (j : ℚ) by
        rw [Nat.cast_add, Nat.cast_sub hj.2, Nat.cast_one]; ring]
    have hpow_n : (-1 : ℚ) ^ j * (-1 : ℚ) ^ (n - j) = (-1 : ℚ) ^ n := by
      rw [← pow_add, Nat.add_sub_cancel' hj.2]
    calc
      (2 + (-1 : ℚ) ^ j) / (j : ℚ) * ((-1 : ℚ) ^ (n - j) * (Nat.fib (n - j + 1) : ℚ))
        = (Nat.fib (n - j + 1) : ℚ) *
            ((-1 : ℚ) ^ j * (-1 : ℚ) ^ (n - j) + 2 * (-1 : ℚ) ^ (n - j)) / (j : ℚ) := by ring
      _ = (Nat.fib (n - j + 1) : ℚ) *
            ((-1 : ℚ) ^ n + 2 * (-1 : ℚ) ^ (n - j)) / (j : ℚ) := by rw [hpow_n]

/-- **Erratum 9 (`\eqref{iden6}` proof, line 929)**: the sign-flipped expression
$\frac{2\log(1-x)}{1+x-x^2} - \frac{\log(1+x)}{1+x-x^2}$ in the proof of `\eqref{iden6}` differs
from $S_{10}(x)$ already at $[x^1]$ ($-3 \ne 1$). -/
theorem erratum_iden6_proof_sign_ne :
    (2 * PowerSeries.logOf (1 - PowerSeries.X)) *
          Ring.inverse (1 + PowerSeries.X - PowerSeries.X ^ 2) -
        PowerSeries.logOf (1 + PowerSeries.X) *
          Ring.inverse (1 + PowerSeries.X - PowerSeries.X ^ 2) ≠
      sumS₁₀ := by
  intro h
  let X : PowerSeries ℚ := PowerSeries.X
  have hu : IsUnit (1 + X - X ^ 2 : PowerSeries ℚ) :=
    isUnit_ps_of_constantCoeff_ne_zero (by simp [X])
  have hinv_fib : Ring.inverse (1 + X - X ^ 2) = altShiftedFibonacciSeries :=
    hu.mul_left_cancel
      ((Ring.mul_inverse_cancel _ hu).trans one_add_X_sub_X_sq_mul_altShiftedFibonacciSeries.symm)
  have hc1 := congrArg (PowerSeries.coeff 1) h
  rw [← sub_mul] at hc1
  change PowerSeries.coeff 1
      ((2 * PowerSeries.logOf (1 - X) - PowerSeries.logOf (1 + X)) *
        Ring.inverse (1 + X - X ^ 2)) = PowerSeries.coeff 1 sumS₁₀ at hc1
  have h2mul : PowerSeries.coeff 1 (2 * PowerSeries.logOf (1 - X)) =
      2 * PowerSeries.coeff 1 (PowerSeries.logOf (1 - X)) := by
    rw [← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul]
  have h2cc : PowerSeries.constantCoeff (2 * PowerSeries.logOf (1 - X)) = 0 := by
    rw [map_mul, PowerSeries.constantCoeff_logOf (by simp [X]), mul_zero]
  rw [hinv_fib, PowerSeries.coeff_one_mul, map_sub, h2mul, map_sub, h2cc,
    PowerSeries.constantCoeff_logOf (by simp [X]), sub_zero, mul_zero, add_zero] at hc1
  have hlog_sub1 : PowerSeries.coeff 1 (PowerSeries.logOf (1 - X)) = -1 := by
    have hlog := PowerSeries.logOf_one_sub_C_mul_X (1 : ℚ)
    simp only [map_one, one_mul] at hlog
    rw [show X = PowerSeries.X from rfl, hlog, PowerSeries.coeff_mk]
    simp
  have hlog_add1 : PowerSeries.coeff 1 (PowerSeries.logOf (1 + X)) = 1 := by
    rw [show X = PowerSeries.X from rfl, coeff_logOf_one_add_X]
    simp
  rw [hlog_sub1, hlog_add1, ← PowerSeries.coeff_zero_eq_constantCoeff,
    coeff_altShiftedFibonacciSeries, coeff_sumS₁₀] at hc1
  simp [recipBinom_def] at hc1
  norm_num at hc1

end HarmonicAndFibonacciIdentities

/-! ### Alternating Sums and Difference Identities (`\eqref{iden5}`, `\eqref{iden_diff}`) -/

section AlternatingAndDifferenceIdentities

private lemma bivCoeff_X_zero_pow_mul_one_add_one_sub_mul_pow (r m k : ℕ) :
    bivCoeff r m
        ((MvPowerSeries.X 0 * (1 + (1 - MvPowerSeries.X 0) * MvPowerSeries.X 1) :
          MvPowerSeries (Fin 2) ℚ) ^ k) =
      if k ≤ r then (-1 : ℚ) ^ (r - k) * (k.choose m : ℚ) * (m.choose (r - k) : ℚ) else 0 := by
  let x : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 0
  let y : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 1
  have hpow : (x * (1 + (1 - x) * y)) ^ k =
      x ^ k * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℚ) • ((1 - x) ^ j * y ^ j) := by
    rw [mul_pow, add_comm 1 ((1 - x) * y), add_pow]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, mul_pow, mul_comm _ (k.choose j : MvPowerSeries (Fin 2) ℚ),
      ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul (R := ℚ)]
  change bivCoeff r m ((x * (1 + (1 - x) * y)) ^ k) = _
  rw [hpow, bivCoeff_X_zero_pow_mul]
  split_ifs with hkr
  · rw [bivCoeff_def, map_sum]
    simp_rw [← bivCoeff_def]
    have h1x_pow (j : ℕ) : (1 - x) ^ j =
        ∑ t ∈ Finset.range (j + 1), (j.choose t : ℚ) • ((-1 : ℚ) ^ t • x ^ t) := by
      rw [sub_eq_add_neg, add_comm 1 (-x), add_pow]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [one_pow, mul_one, neg_pow, mul_comm _ (j.choose t : MvPowerSeries (Fin 2) ℚ),
        ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul (R := ℚ)]
      congr 1
      rw [Algebra.smul_def, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply, map_pow, map_neg, map_one]
    have hterm (j : ℕ) :
        bivCoeff (r - k) m ((k.choose j : ℚ) • ((1 - x) ^ j * y ^ j)) =
          if j = m then (-1 : ℚ) ^ (r - k) * (k.choose m : ℚ) * (m.choose (r - k) : ℚ)
          else 0 := by
      rw [bivCoeff_smul, mul_comm ((1 - x) ^ j) (y ^ j), bivCoeff_X_one_pow_mul]
      by_cases hjm : j = m
      · subst hjm
        rw [ite_eq_left_iff.mpr (by omega), tsub_self, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          h1x_pow j, bivCoeff_def, map_sum]
        simp_rw [← bivCoeff_def]
        have hsub : ∀ t ∈ Finset.range (j + 1),
            bivCoeff (r - k) 0 ((j.choose t : ℚ) • ((-1 : ℚ) ^ t • x ^ t)) =
              if t = r - k then (-1 : ℚ) ^ (r - k) * (j.choose (r - k) : ℚ) else 0 := by
          intro t _
          rw [bivCoeff_smul, bivCoeff_smul, ← mul_one (x ^ t),
            ← pow_zero (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ),
            bivCoeff_X_zero_pow_mul_X_one_pow]
          split_ifs with h1 h2 h2
          · subst h2; ring
          · exact absurd h1.1.symm h2
          · exact absurd ⟨h2.symm, rfl⟩ h1
          · ring
        rw [Finset.sum_congr rfl hsub]
        by_cases hle : r - k ≤ j
        · rw [Finset.sum_eq_single (r - k)]
          · simp; ring
          · intro t _ ht; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ht)]
          · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hmem
        · have hlt : j < r - k := Nat.lt_of_not_ge hle
          rw [Finset.sum_eq_zero, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, mul_zero]
          intro t ht; have ht' := Finset.mem_range.mp ht; rw [ite_eq_right_iff.mpr (by omega)]
      · split_ifs with hle
        · have hsub_ne : m - j ≠ 0 := by omega
          rw [h1x_pow j, bivCoeff_def, map_sum]
          simp_rw [← bivCoeff_def]
          rw [Finset.sum_eq_zero, mul_zero]
          intro t _
          rw [bivCoeff_smul, bivCoeff_smul, ← mul_one (x ^ t),
            ← pow_zero (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ),
            bivCoeff_X_zero_pow_mul_X_one_pow,
            ite_eq_right_iff.mpr (fun ⟨_, h⟩ ↦ absurd h hsub_ne), mul_zero, mul_zero]
        · rw [mul_zero]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
    by_cases hmk : m ≤ k
    · rw [Finset.sum_eq_single m]
      · simp
      · intro j _ hjm; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjm)]
      · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hmk)) hmem
    · have hkm : k < m := Nat.lt_of_not_ge hmk
      rw [Finset.sum_eq_zero, Nat.choose_eq_zero_of_lt hkm, Nat.cast_zero, mul_zero, zero_mul]
      intro j hj; have hj' := Finset.mem_range.mp hj; rw [ite_eq_right_iff.mpr (by omega)]
  · rfl

/-- Generating-function identity for `\eqref{iden5}`:
$I(x, y) = x \sum_{k \ge 0} \frac{(-1)^k}{k + 1} u(x, y)^k$ where $u(x, y) = -x(1 + (1 - x)y)$. -/
theorem genFunI_eq_X_zero_mul_subst :
    genFunI =
      MvPowerSeries.X 0 *
        (PowerSeries.mk fun k ↦ (-1 : ℚ) ^ k / (k + 1 : ℚ)).subst
          (-MvPowerSeries.X 0 * (1 + (1 - MvPowerSeries.X 0) * MvPowerSeries.X 1)) := by
  let x : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 0
  let y : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 1
  let w : MvPowerSeries (Fin 2) ℚ := 1 + (1 - x) * y
  let u : MvPowerSeries (Fin 2) ℚ := -x * w
  let q : PowerSeries ℚ := PowerSeries.mk fun k ↦ (-1 : ℚ) ^ k / (k + 1 : ℚ)
  have hlog : PowerSeries.X * q = PowerSeries.log ℚ := by
    ext k
    cases k with
    | zero => simp [PowerSeries.coeff_log]
    | succ r =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_log,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero r)), Algebra.algebraMap_self,
        RingHom.id_apply, Nat.cast_add, Nat.cast_one, show r + 1 + 1 = r + 2 by omega, pow_add,
        neg_one_sq, mul_one]
  have hu0 : MvPowerSeries.constantCoeff u = 0 := by simp [u, x, y, w]
  have hsu : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero hu0
  have hsub := congrArg (PowerSeries.substAlgHom hsu) hlog
  simp only [PowerSeries.coe_substAlgHom, map_mul, PowerSeries.subst_X hsu] at hsub
  have hu_log : (PowerSeries.log ℚ).subst u =
      MvPowerSeries.formalLog ((1 - x) * (1 - x * y)) := by
    rw [MvPowerSeries.formalLog_def]
    congr 1
    dsimp only [u, w]
    ring
  rw [hu_log] at hsub
  have hmul : (1 + y - x * y) * genFunI = (1 + y - x * y) * (x * q.subst u) := by
    have hu3 : IsUnit (1 + y - x * y) := isUnit_one_add_X_one_sub_mul
    rw [genFunI_eq_neg_div]
    calc
      (1 + y - x * y) *
          (-MvPowerSeries.formalLog ((1 - x) * (1 - x * y)) * Ring.inverse (1 + y - x * y))
        = -MvPowerSeries.formalLog ((1 - x) * (1 - x * y)) *
            ((1 + y - x * y) * Ring.inverse (1 + y - x * y)) := by ring
      _ = -MvPowerSeries.formalLog ((1 - x) * (1 - x * y)) := by
          rw [Ring.mul_inverse_cancel _ hu3, mul_one]
      _ = -(u * q.subst u) := by rw [← hsub]
      _ = (1 + y - x * y) * (x * q.subst u) := by
          dsimp only [u, w]
          ring
  exact isUnit_one_add_X_one_sub_mul.mul_left_cancel hmul

/-- **Repaired Theorem `\eqref{iden5}`** (lines 948--954): for all `1 ≤ n` and `m : ℕ`,
$\frac{1}{n\binom{n-1}{m}} =
\sum_{k=0}^{n-1} (-1)^{n-1-k} \binom{k}{m}\binom{m}{n-1-k}\frac{1}{k+1}$. -/
theorem iden5 {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (n : ℚ)⁻¹ * recipBinom (n - 1) m =
      ∑ k ∈ Finset.range n,
        (-1 : ℚ) ^ (n - 1 - k) * (k.choose m : ℚ) * (m.choose (n - 1 - k) : ℚ) / (k + 1 : ℚ) := by
  let x : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 0
  let y : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 1
  let w : MvPowerSeries (Fin 2) ℚ := x * (1 + (1 - x) * y)
  let u : MvPowerSeries (Fin 2) ℚ := -w
  let q : PowerSeries ℚ := PowerSeries.mk fun k ↦ (-1 : ℚ) ^ k / (k + 1 : ℚ)
  have hpred : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  have hxu : u = -x * (1 + (1 - x) * y) := by dsimp only [u, w]; ring
  have hbc : bivCoeff n m (x * q.subst (-x * (1 + (1 - x) * y))) =
      bivCoeff (n - 1) m (q.subst u) := by
    nth_rw 1 [hpred]
    rw [← hxu, bivCoeff_X_zero_mul]
  have hcoeff := congrArg (bivCoeff n m) genFunI_eq_X_zero_mul_subst
  rw [bivCoeff_genFunI, ite_eq_right_iff.mpr (by omega)] at hcoeff
  change _ = bivCoeff n m (x * q.subst (-x * (1 + (1 - x) * y))) at hcoeff
  rw [hbc] at hcoeff
  have hu0 : MvPowerSeries.constantCoeff u = 0 := by simp [u, w, x, y]
  rw [bivCoeff_subst_powerSeries q hu0 (n - 1) m] at hcoeff
  have hpow_u (k : ℕ) : u ^ k = (-1 : ℚ) ^ k • w ^ k := by
    dsimp only [u]
    rw [neg_pow, Algebra.smul_def, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, map_pow, map_neg, map_one]
  have hterm (k : ℕ) :
      PowerSeries.coeff k q * bivCoeff (n - 1) m (u ^ k) =
        if k ≤ n - 1 then
          (-1 : ℚ) ^ (n - 1 - k) * (k.choose m : ℚ) * (m.choose (n - 1 - k) : ℚ) / (k + 1 : ℚ)
        else 0 := by
    rw [hpow_u, bivCoeff_smul, PowerSeries.coeff_mk,
      bivCoeff_X_zero_pow_mul_one_add_one_sub_mul_pow (n - 1) m k]
    split_ifs with hkn
    · have hsign : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      calc
        (-1 : ℚ) ^ k / (k + 1 : ℚ) *
            ((-1 : ℚ) ^ k *
              ((-1 : ℚ) ^ (n - 1 - k) * (k.choose m : ℚ) * (m.choose (n - 1 - k) : ℚ)))
          = ((-1 : ℚ) ^ k * (-1 : ℚ) ^ k) *
              ((-1 : ℚ) ^ (n - 1 - k) * (k.choose m : ℚ) * (m.choose (n - 1 - k) : ℚ)) /
              (k + 1 : ℚ) := by ring
        _ = (-1 : ℚ) ^ (n - 1 - k) * (k.choose m : ℚ) * (m.choose (n - 1 - k) : ℚ) /
              (k + 1 : ℚ) := by rw [hsign, one_mul]
    · simp
  simp_rw [hterm] at hcoeff
  have hsub : Finset.range n ⊆ Finset.range (n - 1 + m + 1) :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub] at hcoeff
  · rw [hcoeff]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    rw [ite_eq_left_iff.mpr (by omega)]
  · intro k _ hk_not
    simp only [Finset.mem_range, not_lt] at hk_not
    rw [ite_eq_right_iff.mpr (by omega)]

/-- **Erratum 10 (`\eqref{iden5}`, lines 948--954)**: the printed summation upper bound $k \le n$
fails at `(n, m) = (1, 0)` (`1 ≠ 1 / 2`) and `(n, m) = (2, 1)` (`1 / 2 ≠ 1 / 6`). -/
theorem erratum_iden5_printed_ne :
    ((1 : ℚ)⁻¹ * recipBinom (1 - 1) 0 ≠
        ∑ k ∈ Finset.range (1 + 1),
          (-1 : ℚ) ^ (1 - k) * (k.choose 0 : ℚ) * ((0 : ℕ).choose (1 - k) : ℚ) /
            (k + 1 : ℚ)) ∧
      ((2 : ℚ)⁻¹ * recipBinom (2 - 1) 1 ≠
        ∑ k ∈ Finset.range (2 + 1),
          (-1 : ℚ) ^ (2 - k) * (k.choose 1 : ℚ) * ((1 : ℕ).choose (2 - k) : ℚ) /
            (k + 1 : ℚ)) := by
  constructor
  · simp [Finset.sum_range_succ]
  · simp [Finset.sum_range_succ]
    norm_num

/-- Cleared-denominator generating-function identity for `\eqref{iden_diff}`:
$(1 - x) J(x, y) = \mathrm{Li}_2(x(1 + (1 - x)y)) - \mathrm{Li}_2(x)$. -/
theorem one_sub_X_zero_mul_genFunJ :
    (1 - MvPowerSeries.X 0) * genFunJ =
      (dilogSeries ℚ).subst
          (MvPowerSeries.X 0 * (1 + (1 - MvPowerSeries.X 0) * MvPowerSeries.X 1)) -
        (dilogSeries ℚ).subst (MvPowerSeries.X 0) := by
  let x : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 0
  let y : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 1
  rw [genFunJ_def]
  change (1 - x) * (((dilogSeries ℚ).subst (x * (1 + (1 - x) * y)) -
      (dilogSeries ℚ).subst x) * Ring.inverse (1 - x)) = _
  calc
    (1 - x) *
        (((dilogSeries ℚ).subst (x * (1 + (1 - x) * y)) - (dilogSeries ℚ).subst x) *
          Ring.inverse (1 - x))
      = ((dilogSeries ℚ).subst (x * (1 + (1 - x) * y)) - (dilogSeries ℚ).subst x) *
          ((1 - x) * Ring.inverse (1 - x)) := by ring
    _ = _ := by rw [Ring.mul_inverse_cancel _ isUnit_one_sub_X_zero, mul_one]

private lemma inv_mul_recipBinom_pred_eq {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (n * m : ℚ)⁻¹ * recipBinom (n - 1) (m - 1) = ((m : ℚ) ^ 2)⁻¹ * recipBinom n m := by
  have hchoose : m * n.choose m = n * (n - 1).choose (m - 1) := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (m - 1)
    rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel hm] at h
    linarith
  have hchoose_q : (m : ℚ) * (n.choose m : ℚ) = (n : ℚ) * ((n - 1).choose (m - 1) : ℚ) := by
    exact_mod_cast hchoose
  rw [recipBinom_def, recipBinom_def]
  by_cases hmn : m ≤ n
  · have hcm : (n.choose m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hmn).ne'
    have hcm' : ((n - 1).choose (m - 1) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.sub_le_sub_right hmn 1)).ne'
    have hn0 : (n : ℚ) ≠ 0 := by positivity
    have hm0 : (m : ℚ) ≠ 0 := by positivity
    field_simp [hn0, hm0, hcm, hcm']
    exact hchoose_q
  · have hlt : n < m := Nat.lt_of_not_ge hmn
    have hlt' : n - 1 < m - 1 := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt hlt']
    simp

private lemma bivCoeff_subst_X_zero_of_pos {r m : ℕ} (hm : 1 ≤ m) (f : PowerSeries ℚ) :
    bivCoeff r m (f.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ)) = 0 := by
  have hx0 : MvPowerSeries.constantCoeff (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) = 0 := by
    simp
  rw [bivCoeff_subst_powerSeries _ hx0 r m]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [← mul_one ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ k),
    ← pow_zero (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ),
    bivCoeff_X_zero_pow_mul_X_one_pow,
    ite_eq_right_iff.mpr (fun ⟨_, h⟩ ↦ by omega), mul_zero]

/-- **Theorem `\eqref{iden_diff}`** (lines 976--982): for all `1 ≤ m` and `m ≤ n`,
$\frac{1}{m^2}\left(\frac{1}{\binom{n}{m}} - \frac{1}{\binom{n-1}{m}}\right) =
\sum_{k=1}^n (-1)^{n-k} \binom{k}{m}\binom{m}{n-k}\frac{1}{k^2}$. -/
theorem iden_diff {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ((m : ℚ) ^ 2)⁻¹ * (recipBinom n m - recipBinom (n - 1) m) =
      ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℚ) ^ (n - k) * (k.choose m : ℚ) * (m.choose (n - k) : ℚ) / (k : ℚ) ^ 2 := by
  let x : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 0
  let y : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 1
  let w : MvPowerSeries (Fin 2) ℚ := x * (1 + (1 - x) * y)
  have hn : 1 ≤ n := le_trans hm hmn
  have hcoeff := congrArg (bivCoeff n m) one_sub_X_zero_mul_genFunJ
  have hlhs :
      bivCoeff n m ((1 - x) * genFunJ) =
        ((m : ℚ) ^ 2)⁻¹ * (recipBinom n m - recipBinom (n - 1) m) := by
    rw [sub_mul, one_mul, bivCoeff_sub, bivCoeff_genFunJ]
    split_ifs with hnm
    · omega
    · rw [inv_mul_recipBinom_pred_eq hn hm]
      have hpred : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
      have hsecond :
          bivCoeff n m (x * genFunJ) = ((m : ℚ) ^ 2)⁻¹ * recipBinom (n - 1) m := by
        nth_rw 1 [hpred]
        rw [show x * genFunJ = MvPowerSeries.X 0 * genFunJ from rfl, bivCoeff_X_zero_mul,
          bivCoeff_genFunJ]
        split_ifs with hn1
        · rcases hn1 with h0 | hm0
          · rw [h0, recipBinom_of_lt (by omega), mul_zero]
          · omega
        · exact inv_mul_recipBinom_pred_eq (by omega) hm
      rw [hsecond]
      ring
  have hw0 : MvPowerSeries.constantCoeff w = 0 := by simp [w, x, y]
  change bivCoeff n m ((1 - x) * genFunJ) =
    bivCoeff n m ((dilogSeries ℚ).subst w - (dilogSeries ℚ).subst x) at hcoeff
  rw [hlhs, bivCoeff_sub, bivCoeff_subst_X_zero_of_pos hm, sub_zero,
    bivCoeff_subst_powerSeries _ hw0 n m] at hcoeff
  have hterm (k : ℕ) :
      PowerSeries.coeff k (dilogSeries ℚ) * bivCoeff n m (w ^ k) =
        if 1 ≤ k ∧ k ≤ n then
          (-1 : ℚ) ^ (n - k) * (k.choose m : ℚ) * (m.choose (n - k) : ℚ) / (k : ℚ) ^ 2
        else 0 := by
    rw [coeff_dilogSeries, bivCoeff_X_zero_pow_mul_one_add_one_sub_mul_pow n m k]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hkn : k ≤ n
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk0),
          ite_eq_left_iff.mpr (fun h ↦ absurd hkn h),
          ite_eq_left_iff.mpr (fun h ↦ absurd ⟨Nat.pos_of_ne_zero hk0, hkn⟩ h),
          Algebra.algebraMap_self, RingHom.id_apply]
        ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hkn),
          ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hkn), mul_zero]
  simp_rw [hterm] at hcoeff
  have hsub : Finset.Icc 1 n ⊆ Finset.range (n + m + 1) := by
    intro k hk; simp only [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_subset hsub] at hcoeff
  · rw [hcoeff]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_Icc.mp hk
    split_ifs with h
    · rfl
    · exact absurd hk' h
  · intro k _ hk_not
    simp only [Finset.mem_Icc] at hk_not
    split_ifs with h
    · exact absurd h hk_not
    · rfl

end AlternatingAndDifferenceIdentities

/-! ### Inverse Binomial and Dilogarithm Composition Identities (`\eqref{IdenPascal}`,
`\eqref{iden_Li}`) -/

section CompositionIdentities

private lemma ringInverse_one_sub_X_zero_eq :
    Ring.inverse (1 - MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) =
      (PowerSeries.mk (1 : ℕ → ℚ)).toMvPowerSeries (0 : Fin 2) := by
  have h1 := congrArg (PowerSeries.toMvPowerSeries (0 : Fin 2) : PowerSeries ℚ →ₐ[ℚ] _)
    (PowerSeries.mk_one_mul_one_sub_eq_one ℚ)
  simp only [map_mul, map_sub, map_one, PowerSeries.toMvPowerSeries_X, mul_comm] at h1
  exact isUnit_one_sub_X_zero.mul_left_cancel
    ((Ring.mul_inverse_cancel _ isUnit_one_sub_X_zero).trans h1.symm)

private lemma pderiv_ringInverse_one_add_X_one :
    MvPowerSeries.pderiv 0
        (Ring.inverse (1 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ)) = 0 := by
  have hu : IsUnit (1 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ) :=
    isUnit_of_constantCoeff_eq_one (by simp)
  have hmul :
      (1 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ) * Ring.inverse (1 + MvPowerSeries.X 1) =
        1 :=
    Ring.mul_inverse_cancel _ hu
  have hpd := congrArg (MvPowerSeries.pderiv 0) hmul
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, MvPowerSeries.pderiv_one,
    MvPowerSeries.pderiv_X_of_ne (by decide), add_zero, mul_zero, add_zero] at hpd
  exact hu.mul_left_cancel (hpd.trans (mul_zero _).symm)

/-- Substitution identity
$I\bigl(x, \frac{y}{1 - x}\bigr) = -\frac{\log(1 - x(1 + y))}{1 + y}$. -/
theorem genFunI_subst_div_one_sub_X_zero :
    genFunI.subst
        ![MvPowerSeries.X 0,
          MvPowerSeries.X 1 *
            Ring.inverse ((1 : MvPowerSeries (Fin 2) ℚ) - MvPowerSeries.X 0)] =
      -MvPowerSeries.formalLog
          ((1 : MvPowerSeries (Fin 2) ℚ) -
            MvPowerSeries.X 0 * ((1 : MvPowerSeries (Fin 2) ℚ) + MvPowerSeries.X 1)) *
        Ring.inverse ((1 : MvPowerSeries (Fin 2) ℚ) + MvPowerSeries.X 1) := by
  let x : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 0
  let y : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 1
  let v : MvPowerSeries (Fin 2) ℚ := y * Ring.inverse (1 - x)
  have hs : MvPowerSeries.HasSubst (σ := Fin 2) ![x, v] :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by
      fin_cases s <;> simp [x, y, v]
  have h1x : (1 - x) * Ring.inverse (1 - x) = 1 :=
    Ring.mul_inverse_cancel _ isUnit_one_sub_X_zero
  have hxv : (1 - x) * (1 - x * v) = 1 - x * (1 + y) := by
    dsimp only [v]
    calc
      (1 - x) * (1 - x * (y * Ring.inverse (1 - x)))
        = 1 - x - x * y * ((1 - x) * Ring.inverse (1 - x)) := by ring
      _ = 1 - x * (1 + y) := by rw [h1x, mul_one]; ring
  have hden : 1 + v - x * v = 1 + y := by
    dsimp only [v]
    calc
      1 + y * Ring.inverse (1 - x) - x * (y * Ring.inverse (1 - x))
        = 1 + y * ((1 - x) * Ring.inverse (1 - x)) := by ring
      _ = 1 + y := by rw [h1x, mul_one]
  have hlog :
      (MvPowerSeries.formalLog ((1 - x) * (1 - x * y))).subst ![x, v] =
        MvPowerSeries.formalLog (1 - x * (1 + y)) := by
    rw [MvPowerSeries.subst_formalLog hs (by simp [x, y]), ← MvPowerSeries.coe_substAlgHom hs,
      map_mul, map_sub, map_sub, map_one, map_mul, MvPowerSeries.coe_substAlgHom hs,
      MvPowerSeries.subst_X hs, MvPowerSeries.subst_X hs]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact congrArg MvPowerSeries.formalLog hxv
  have hinv :
      (Ring.inverse (1 + y - x * y)).subst ![x, v] = Ring.inverse (1 + y) := by
    rw [subst_ringInverse_of_isUnit hs isUnit_one_add_X_one_sub_mul,
      ← MvPowerSeries.coe_substAlgHom hs, map_sub, map_add, map_one, map_mul,
      MvPowerSeries.coe_substAlgHom hs, MvPowerSeries.subst_X hs, MvPowerSeries.subst_X hs]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hden]
  rw [genFunI_eq_neg_div]
  change (-MvPowerSeries.formalLog ((1 - x) * (1 - x * y)) *
      Ring.inverse (1 + y - x * y)).subst ![x, v] =
    -MvPowerSeries.formalLog (1 - x * (1 + y)) * Ring.inverse (1 + y)
  rw [← MvPowerSeries.coe_substAlgHom hs, map_mul, map_neg, MvPowerSeries.coe_substAlgHom hs,
    hlog, hinv]

/-- Differential identity for `\eqref{IdenPascal}`:
$\partial_x I\bigl(x, \frac{y}{1 - x}\bigr) = \frac{1}{1 - x(1 + y)}$. -/
theorem pderiv_zero_genFunI_subst_div_one_sub_X_zero :
    MvPowerSeries.pderiv 0
        (genFunI.subst
          ![MvPowerSeries.X 0,
            MvPowerSeries.X 1 *
              Ring.inverse ((1 : MvPowerSeries (Fin 2) ℚ) - MvPowerSeries.X 0)]) =
      Ring.inverse
        ((1 : MvPowerSeries (Fin 2) ℚ) -
          MvPowerSeries.X 0 * ((1 : MvPowerSeries (Fin 2) ℚ) + MvPowerSeries.X 1)) := by
  let x : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 0
  let y : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 1
  let d : MvPowerSeries (Fin 2) ℚ := 1 - x * (1 + y)
  have hud : IsUnit d := isUnit_of_constantCoeff_eq_one (by simp [d, x, y])
  have hu1y : IsUnit (1 + y) := isUnit_of_constantCoeff_eq_one (by simp [y])
  have hd_log : d * MvPowerSeries.pderiv 0 (MvPowerSeries.formalLog d) = -(1 + y) := by
    rw [MvPowerSeries.mul_pderiv_formalLog (by simp [d, x, y])]
    have hpy : MvPowerSeries.pderiv 0 (1 + y) = 0 := by
      rw [map_add, MvPowerSeries.pderiv_one, MvPowerSeries.pderiv_X_of_ne (by decide), add_zero]
    change MvPowerSeries.pderiv 0 ((1 : MvPowerSeries (Fin 2) ℚ) - x * (1 + y)) = _
    rw [map_sub, MvPowerSeries.pderiv_one, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      MvPowerSeries.pderiv_X_self, hpy]
    ring
  rw [genFunI_subst_div_one_sub_X_zero]
  refine hud.mul_left_cancel ?_
  calc
    d * MvPowerSeries.pderiv 0 (-MvPowerSeries.formalLog d * Ring.inverse (1 + y))
      = d * (MvPowerSeries.pderiv 0 (-MvPowerSeries.formalLog d) * Ring.inverse (1 + y) +
          -MvPowerSeries.formalLog d * MvPowerSeries.pderiv 0 (Ring.inverse (1 + y))) := by
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (Ring.inverse (1 + y)),
            add_comm]
    _ = -(d * MvPowerSeries.pderiv 0 (MvPowerSeries.formalLog d)) * Ring.inverse (1 + y) := by
        rw [pderiv_ringInverse_one_add_X_one, mul_zero, add_zero, map_neg]
        ring
    _ = (1 + y) * Ring.inverse (1 + y) := by rw [hd_log, neg_neg]
    _ = 1 := Ring.mul_inverse_cancel _ hu1y
    _ = d * Ring.inverse d := (Ring.mul_inverse_cancel _ hud).symm

private lemma bivCoeff_ringInverse_one_sub_X_zero_mul_one_add_X_one (n m : ℕ) :
    bivCoeff n m
        (Ring.inverse (1 - MvPowerSeries.X 0 * (1 + MvPowerSeries.X 1) :
          MvPowerSeries (Fin 2) ℚ)) =
      (n.choose m : ℚ) := by
  let P : MvPowerSeries (Fin 2) ℚ := mkBiv fun a b ↦ (a.choose b : ℚ)
  have hu : IsUnit (1 - MvPowerSeries.X 0 * (1 + MvPowerSeries.X 1) : MvPowerSeries (Fin 2) ℚ) :=
    isUnit_of_constantCoeff_eq_one (by simp)
  have hmul :
      (1 - MvPowerSeries.X 0 * (1 + MvPowerSeries.X 1) : MvPowerSeries (Fin 2) ℚ) * P = 1 := by
    refine bivExt fun a b ↦ ?_
    have hsplit :
        (1 - MvPowerSeries.X 0 * (1 + MvPowerSeries.X 1) : MvPowerSeries (Fin 2) ℚ) * P =
          P - MvPowerSeries.X 0 * P - MvPowerSeries.X 0 * (MvPowerSeries.X 1 * P) := by ring
    rw [hsplit, bivCoeff_sub, bivCoeff_sub, bivCoeff_one]
    cases a with
    | zero =>
      rw [bivCoeff_zero_X_zero_mul, bivCoeff_zero_X_zero_mul, sub_zero, sub_zero, bivCoeff_mkBiv]
      cases b <;> simp
    | succ k =>
      rw [bivCoeff_X_zero_mul, bivCoeff_X_zero_mul, ite_eq_right_iff.mpr (by omega)]
      cases b with
      | zero =>
        rw [bivCoeff_zero_X_one_mul, sub_zero, bivCoeff_mkBiv, bivCoeff_mkBiv]
        simp
      | succ r =>
        rw [bivCoeff_X_one_mul, bivCoeff_mkBiv, bivCoeff_mkBiv, bivCoeff_mkBiv,
          Nat.choose_succ_succ]
        push_cast
        ring
  have hinv : Ring.inverse
      (1 - MvPowerSeries.X 0 * (1 + MvPowerSeries.X 1) : MvPowerSeries (Fin 2) ℚ) = P :=
    hu.mul_left_cancel ((Ring.mul_inverse_cancel _ hu).trans hmul.symm)
  rw [hinv, bivCoeff_mkBiv]

private lemma coeff_pow_mk_one (t b : ℕ) (hb : 1 ≤ b) :
    PowerSeries.coeff t ((PowerSeries.mk (1 : ℕ → ℚ)) ^ b) =
      ((t + b - 1).choose t : ℚ) := by
  obtain ⟨r, rfl⟩ : ∃ r, b = r + 1 := ⟨b - 1, (Nat.sub_add_cancel hb).symm⟩
  clear hb
  induction r generalizing t with
  | zero => simp [pow_one]
  | succ r ih =>
    rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsum :
        (∑ i ∈ Finset.range (t + 1),
            PowerSeries.coeff i ((PowerSeries.mk (1 : ℕ → ℚ)) ^ (r + 1)) *
              PowerSeries.coeff (t - i) (PowerSeries.mk (1 : ℕ → ℚ))) =
          ((∑ i ∈ Finset.range (t + 1), (i + r).choose r : ℕ) : ℚ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ih i, PowerSeries.coeff_mk, Pi.one_apply, mul_one,
        show i + (r + 1) - 1 = i + r by omega, ← Nat.choose_symm (by omega : r ≤ i + r),
        show i + r - r = i by omega]
    rw [hsum, Nat.sum_range_add_choose]
    have hchoose : (t + r + 1).choose (r + 1) = (t + (r + 1 + 1) - 1).choose t := by
      rw [show t + (r + 1 + 1) - 1 = t + r + 1 by omega,
        ← Nat.choose_symm (by omega : r + 1 ≤ t + r + 1),
        show t + r + 1 - (r + 1) = t by omega]
    rw [hchoose]

private lemma bivCoeff_subst_X_one_div_one_sub_X_zero (F : MvPowerSeries (Fin 2) ℚ)
    (N m : ℕ) :
    bivCoeff N m
        (F.subst
          ![MvPowerSeries.X 0, MvPowerSeries.X 1 * Ring.inverse (1 - MvPowerSeries.X 0)]) =
      ∑ a ∈ Finset.range (N + 1),
        bivCoeff a m F * PowerSeries.coeff (N - a) ((PowerSeries.mk (1 : ℕ → ℚ)) ^ m) := by
  let x : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 0
  let y : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 1
  let v : MvPowerSeries (Fin 2) ℚ := y * Ring.inverse (1 - x)
  have hv0 : MvPowerSeries.constantCoeff v = 0 := by simp [v, x, y]
  change bivCoeff N m (F.subst ![x, v]) = _
  rw [bivCoeff_subst_finTwo_trunc (by simp [x]) hv0 F (N := N + m) le_rfl]
  have hmon (a b : ℕ) :
      bivCoeff N m (x ^ a * v ^ b) =
        if a ≤ N ∧ b = m then PowerSeries.coeff (N - a) ((PowerSeries.mk (1 : ℕ → ℚ)) ^ m)
        else 0 := by
    have hpow : x ^ a * v ^ b =
        x ^ a * y ^ b * ((PowerSeries.mk (1 : ℕ → ℚ)) ^ b).toMvPowerSeries (0 : Fin 2) := by
      dsimp only [v]
      rw [mul_pow, ringInverse_one_sub_X_zero_eq, ← map_pow]
      ring
    rw [hpow, mul_assoc, bivCoeff_X_zero_pow_mul]
    by_cases haN : a ≤ N <;> by_cases hbm : b = m
    · subst hbm
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd haN h),
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨haN, rfl⟩ h), bivCoeff_X_one_pow_mul,
        ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), tsub_self,
        bivCoeff_toMvPowerSeries_zero, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd haN h),
        ite_eq_right_iff.mpr (fun ⟨_, h⟩ ↦ absurd h hbm), bivCoeff_X_one_pow_mul]
      split_ifs with hble
      · rw [bivCoeff_toMvPowerSeries_zero, ite_eq_right_iff.mpr (by omega)]
      · rfl
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h haN),
        ite_eq_right_iff.mpr (fun ⟨h, _⟩ ↦ absurd h haN)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h haN),
        ite_eq_right_iff.mpr (fun ⟨h, _⟩ ↦ absurd h haN)]
  have hsum_b : ∀ a ∈ Finset.range (N + m + 1),
      (∑ b ∈ Finset.range (N + m + 1), bivCoeff a b F * bivCoeff N m (x ^ a * v ^ b)) =
        if a ≤ N then
          bivCoeff a m F * PowerSeries.coeff (N - a) ((PowerSeries.mk (1 : ℕ → ℚ)) ^ m)
        else 0 := by
    intro a _
    rw [Finset.sum_eq_single m]
    · rw [hmon a m]
      by_cases haN : a ≤ N
      · simp [haN]
      · simp [haN]
    · intro b _ hbm
      rw [hmon a b, ite_eq_right_iff.mpr (fun ⟨_, h⟩ ↦ absurd h hbm), mul_zero]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  rw [Finset.sum_congr rfl hsum_b,
    ← Finset.sum_subset (Finset.range_mono (by omega : N + 1 ≤ N + m + 1))]
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha' := Finset.mem_range.mp ha
    rw [ite_eq_left_iff.mpr (by omega)]
  · intro a _ ha_not
    simp only [Finset.mem_range, not_lt] at ha_not
    rw [ite_eq_right_iff.mpr (by omega)]

/-- **Theorem `\eqref{IdenPascal}`** (lines 1011--1017): for all `m ≤ n`,
$\binom{n}{m} = \frac{n + 1}{m + 1} \sum_{k=0}^{n-m} \binom{n - k - 1}{n - m - k}
\binom{m + k + 1}{k}^{-1}$.
At `m = 0, k = n`, `(n - k - 1).choose (n - m - k)` evaluates to `(0 : ℕ).choose 0 = 1`,
agreeing with the generalized binomial coefficient $\binom{-1}{0} = 1$. -/
theorem idenPascal {n m : ℕ} (hmn : m ≤ n) :
    (n.choose m : ℚ) =
      ((n + 1 : ℚ) / (m + 1 : ℚ)) *
        ∑ k ∈ Finset.range (n - m + 1),
          ((n - k - 1).choose (n - m - k) : ℚ) * recipBinom (m + k + 1) k := by
  have hcoeff := congrArg (bivCoeff n m) pderiv_zero_genFunI_subst_div_one_sub_X_zero
  rw [bivCoeff_ringInverse_one_sub_X_zero_mul_one_add_X_one, bivCoeff_pderiv_zero,
    bivCoeff_subst_X_one_div_one_sub_X_zero] at hcoeff
  have hterm (a : ℕ) (ha : a ∈ Finset.range (n + 1 + 1)) :
      bivCoeff a m genFunI *
          PowerSeries.coeff (n + 1 - a) ((PowerSeries.mk (1 : ℕ → ℚ)) ^ m) =
        if m + 1 ≤ a then
          (m + 1 : ℚ)⁻¹ *
            (((n - (a - (m + 1)) - 1).choose (n - m - (a - (m + 1))) : ℚ) *
              recipBinom (m + (a - (m + 1)) + 1) (a - (m + 1)))
        else 0 := by
    have ha' := Finset.mem_range.mp ha
    rw [bivCoeff_genFunI]
    by_cases ha0 : a = 0
    · subst ha0
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_mul, ite_eq_right_iff.mpr (by omega)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha0)]
      by_cases hma : m + 1 ≤ a
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hma h)]
        have hchoose_id : (m + 1) * a.choose (m + 1) = a * (a - 1).choose m := by
          have h := Nat.add_one_mul_choose_eq (a - 1) m
          rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero ha0)] at h
          linarith
        have hchoose_symm : a.choose (m + 1) = a.choose (a - (m + 1)) :=
          (Nat.choose_symm hma).symm
        have hrecip :
            (a : ℚ)⁻¹ * recipBinom (a - 1) m =
              (m + 1 : ℚ)⁻¹ * recipBinom (m + (a - (m + 1)) + 1) (a - (m + 1)) := by
          rw [show m + (a - (m + 1)) + 1 = a by omega, recipBinom_def, recipBinom_def,
            ← hchoose_symm]
          have ha_q : (a : ℚ) ≠ 0 := by positivity
          have hm1_q : (m : ℚ) + 1 ≠ 0 := by positivity
          have hca_q : (a.choose (m + 1) : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.choose_pos hma).ne'
          have hca1_q : ((a - 1).choose m : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
          have hcq : ((m : ℚ) + 1) * (a.choose (m + 1) : ℚ) =
              (a : ℚ) * ((a - 1).choose m : ℚ) := by
            exact_mod_cast hchoose_id
          field_simp [ha_q, hm1_q, hca_q, hca1_q]
          exact hcq
        rw [hrecip]
        have hbin :
            PowerSeries.coeff (n + 1 - a) ((PowerSeries.mk (1 : ℕ → ℚ)) ^ m) =
              ((n - (a - (m + 1)) - 1).choose (n - m - (a - (m + 1))) : ℚ) := by
          cases m with
          | zero =>
            rw [pow_zero, PowerSeries.coeff_one, Nat.sub_zero]
            by_cases han : a = n + 1
            · subst han; simp
            · rw [ite_eq_right_iff.mpr (by omega),
                Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
          | succ m' =>
            rw [coeff_pow_mk_one _ (m' + 1) (by omega),
              show n + 1 - a + (m' + 1) - 1 = n - (a - (m' + 1 + 1)) - 1 by omega,
              show n + 1 - a = n - (m' + 1) - (a - (m' + 1 + 1)) by omega]
        rw [hbin]
        ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hma), recipBinom_of_lt (by omega),
          mul_zero, zero_mul]
  rw [Finset.sum_congr rfl hterm] at hcoeff
  have hbij :
      (∑ a ∈ Finset.range (n + 1 + 1),
          if m + 1 ≤ a then
            (m + 1 : ℚ)⁻¹ *
              (((n - (a - (m + 1)) - 1).choose (n - m - (a - (m + 1))) : ℚ) *
                recipBinom (m + (a - (m + 1)) + 1) (a - (m + 1)))
          else 0) =
        (m + 1 : ℚ)⁻¹ *
          ∑ k ∈ Finset.range (n - m + 1),
            ((n - k - 1).choose (n - m - k) : ℚ) * recipBinom (m + k + 1) k := by
    have hsub : Finset.Icc (m + 1) (n + 1) ⊆ Finset.range (n + 1 + 1) := by
      intro a ha; simp only [Finset.mem_Icc] at ha; exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_subset hsub]
    · rw [Finset.mul_sum]
      refine Finset.sum_bij (fun a _ ↦ a - (m + 1)) ?_ ?_ ?_ ?_
      · intro a ha; simp only [Finset.mem_Icc] at ha; exact Finset.mem_range.mpr (by omega)
      · intro a₁ ha₁ a₂ ha₂ h; simp only [Finset.mem_Icc] at ha₁ ha₂; omega
      · intro k hk; simp only [Finset.mem_range] at hk
        exact ⟨k + (m + 1), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro a ha; simp only [Finset.mem_Icc] at ha; rw [ite_eq_left_iff.mpr (by omega)]
    · intro a ha ha_not
      simp only [Finset.mem_range] at ha; simp only [Finset.mem_Icc] at ha_not
      rw [ite_eq_right_iff.mpr (by omega)]
  rw [hbij] at hcoeff
  rw [← hcoeff]
  ring

/-- Clean `m ≥ 1` specialization of `\eqref{IdenPascal}`, where `n - k - 1` never underflows in
`ℕ` (`k + 1 ≤ n`) and `(n - k - 1).choose (n - m - k) = (n - k - 1).choose (m - 1)`. -/
theorem idenPascal_pos {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (n.choose m : ℚ) =
      ((n + 1 : ℚ) / (m + 1 : ℚ)) *
        ∑ k ∈ Finset.range (n - m + 1),
          ((n - k - 1).choose (m - 1) : ℚ) * recipBinom (m + k + 1) k := by
  rw [idenPascal hmn]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' := Finset.mem_range.mp hk
  have hle : n - m - k ≤ n - k - 1 := by omega
  have hsub : n - k - 1 - (n - m - k) = m - 1 := by omega
  rw [← Nat.choose_symm hle, hsub]

/-- Substitution identity for `\eqref{iden_Li}`:
$J\bigl(x, \frac{y}{1 - x}\bigr) = \frac{\mathrm{Li}_2(x(1 + y)) - \mathrm{Li}_2(x)}{1 - x}$. -/
theorem genFunJ_subst_div_one_sub_X_zero :
    genFunJ.subst
        ![MvPowerSeries.X 0,
          MvPowerSeries.X 1 * Ring.inverse ((1 : MvPowerSeries (Fin 2) ℚ) - MvPowerSeries.X 0)] =
      ((dilogSeries ℚ).subst
            (MvPowerSeries.X 0 * ((1 : MvPowerSeries (Fin 2) ℚ) + MvPowerSeries.X 1)) -
          (dilogSeries ℚ).subst (MvPowerSeries.X 0)) *
        Ring.inverse ((1 : MvPowerSeries (Fin 2) ℚ) - MvPowerSeries.X 0) := by
  let x : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 0
  let y : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 1
  let v : MvPowerSeries (Fin 2) ℚ := y * Ring.inverse (1 - x)
  have hs : MvPowerSeries.HasSubst (σ := Fin 2) ![x, v] :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by
      fin_cases s <;> simp [x, y, v]
  have h1x : (1 - x) * Ring.inverse (1 - x) = 1 :=
    Ring.mul_inverse_cancel _ isUnit_one_sub_X_zero
  have hw_sub : (x * (1 + (1 - x) * y)).subst ![x, v] = x * (1 + y) := by
    rw [← MvPowerSeries.coe_substAlgHom hs, map_mul, map_add, map_one, map_mul, map_sub, map_one,
      MvPowerSeries.coe_substAlgHom hs, MvPowerSeries.subst_X hs, MvPowerSeries.subst_X hs]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp only [v]
    calc
      x * (1 + (1 - x) * (y * Ring.inverse (1 - x)))
        = x * (1 + y * ((1 - x) * Ring.inverse (1 - x))) := by ring
      _ = x * (1 + y) := by rw [h1x, mul_one]
  have hsub_dilog1 :
      ((dilogSeries ℚ).subst (x * (1 + (1 - x) * y))).subst ![x, v] =
        (dilogSeries ℚ).subst (x * (1 + y)) := by
    rw [MvPowerSeries.subst_powerSeriesSubst hs
      (PowerSeries.HasSubst.of_constantCoeff_zero (by simp [x, y])), hw_sub]
  have hsub_dilog0 : ((dilogSeries ℚ).subst x).subst ![x, v] = (dilogSeries ℚ).subst x := by
    rw [MvPowerSeries.subst_powerSeriesSubst hs (PowerSeries.HasSubst.X 0),
      MvPowerSeries.subst_X hs]
    rfl
  have hinv : (Ring.inverse (1 - x)).subst ![x, v] = Ring.inverse (1 - x) := by
    rw [subst_ringInverse_of_isUnit hs isUnit_one_sub_X_zero, ← MvPowerSeries.coe_substAlgHom hs,
      map_sub, map_one, MvPowerSeries.coe_substAlgHom hs, MvPowerSeries.subst_X hs]
    rfl
  rw [genFunJ_def]
  change (((dilogSeries ℚ).subst (x * (1 + (1 - x) * y)) - (dilogSeries ℚ).subst x) *
      Ring.inverse (1 - x)).subst ![x, v] =
    ((dilogSeries ℚ).subst (x * (1 + y)) - (dilogSeries ℚ).subst x) * Ring.inverse (1 - x)
  rw [← MvPowerSeries.coe_substAlgHom hs, map_mul, map_sub, MvPowerSeries.coe_substAlgHom hs,
    hsub_dilog1, hsub_dilog0, hinv]

/-- **Theorem `\eqref{iden_Li}`** (lines 1031--1037): for all `1 ≤ m` and `m ≤ n`,
$\frac{1}{m^2} \sum_{k=0}^{n-m} \binom{n - k - 1}{n - m - k} \binom{k + m}{m}^{-1} =
\sum_{k=0}^{n-m} \frac{\binom{k + m}{m}}{(k + m)^2}$.
(The upper bound `Finset.range (n - m + 1)` accurately represents the vanishing of the generalized
binomial coefficient $\binom{n - k - 1}{n - m - k}$ for `k > n - m` and guarantees that neither
`n - k - 1` nor `n - m - k` underflows in `ℕ`.) -/
theorem idenLi {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ((m : ℚ) ^ 2)⁻¹ *
        ∑ k ∈ Finset.range (n - m + 1),
          ((n - k - 1).choose (n - m - k) : ℚ) * recipBinom (k + m) m =
      ∑ k ∈ Finset.range (n - m + 1), ((k + m).choose m : ℚ) / ((k + m : ℚ) ^ 2) := by
  let x : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 0
  let y : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 1
  have hcoeff := congrArg (bivCoeff n m) genFunJ_subst_div_one_sub_X_zero
  rw [bivCoeff_subst_X_one_div_one_sub_X_zero] at hcoeff
  have hlhs_term (a : ℕ) (ha : a ∈ Finset.range (n + 1)) :
      bivCoeff a m genFunJ * PowerSeries.coeff (n - a) ((PowerSeries.mk (1 : ℕ → ℚ)) ^ m) =
        if m ≤ a then
          ((m : ℚ) ^ 2)⁻¹ *
            (((n - (a - m) - 1).choose (n - m - (a - m)) : ℚ) * recipBinom a m)
        else 0 := by
    have ha' := Finset.mem_range.mp ha
    rw [bivCoeff_genFunJ]
    by_cases ha0 : a = 0
    · subst ha0
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl rfl) h), zero_mul,
        ite_eq_right_iff.mpr (by omega)]
    · rw [ite_eq_right_iff.mpr (by omega)]
      by_cases hma : m ≤ a
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hma h),
          inv_mul_recipBinom_pred_eq (Nat.pos_of_ne_zero ha0) hm,
          coeff_pow_mk_one (n - a) m hm,
          show n - a + m - 1 = n - (a - m) - 1 by omega,
          show n - a = n - m - (a - m) by omega]
        ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hma),
          inv_mul_recipBinom_pred_eq (Nat.pos_of_ne_zero ha0) hm,
          recipBinom_of_lt (Nat.lt_of_not_ge hma), mul_zero, zero_mul]
  have hlhs :
      (∑ a ∈ Finset.range (n + 1),
          bivCoeff a m genFunJ * PowerSeries.coeff (n - a) ((PowerSeries.mk (1 : ℕ → ℚ)) ^ m)) =
        ((m : ℚ) ^ 2)⁻¹ *
          ∑ k ∈ Finset.range (n - m + 1),
            ((n - k - 1).choose (n - m - k) : ℚ) * recipBinom (k + m) m := by
    rw [Finset.sum_congr rfl hlhs_term]
    have hsub : Finset.Icc m n ⊆ Finset.range (n + 1) := by
      intro a ha; simp only [Finset.mem_Icc] at ha; exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_subset hsub]
    · rw [Finset.mul_sum]
      refine Finset.sum_bij (fun a _ ↦ a - m) ?_ ?_ ?_ ?_
      · intro a ha; simp only [Finset.mem_Icc] at ha; exact Finset.mem_range.mpr (by omega)
      · intro a₁ ha₁ a₂ ha₂ h; simp only [Finset.mem_Icc] at ha₁ ha₂; omega
      · intro k hk; simp only [Finset.mem_range] at hk
        exact ⟨k + m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro a ha; simp only [Finset.mem_Icc] at ha
        rw [ite_eq_left_iff.mpr (by omega), Nat.sub_add_cancel ha.1]
    · intro a ha ha_not
      simp only [Finset.mem_range] at ha; simp only [Finset.mem_Icc] at ha_not
      rw [ite_eq_right_iff.mpr (by omega)]
  have hxy_pow (k r : ℕ) :
      bivCoeff r m ((x * (1 + y)) ^ k) = if k = r then (r.choose m : ℚ) else 0 := by
    have hpow : (x * (1 + y)) ^ k =
        x ^ k * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℚ) • y ^ j := by
      rw [mul_pow, add_comm 1 y, add_pow]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [one_pow, mul_one, mul_comm _ (k.choose j : MvPowerSeries (Fin 2) ℚ),
        ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul (R := ℚ)]
    rw [hpow, bivCoeff_X_zero_pow_mul]
    by_cases hkr : k = r
    · subst hkr
      rw [ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega), tsub_self,
        bivCoeff_def, map_sum]
      simp_rw [← bivCoeff_def]
      have hterm (j : ℕ) :
          bivCoeff 0 m ((k.choose j : ℚ) • y ^ j) =
            if j = m then (k.choose m : ℚ) else 0 := by
        rw [bivCoeff_smul, ← one_mul (y ^ j),
          ← pow_zero (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ),
          bivCoeff_X_zero_pow_mul_X_one_pow]
        split_ifs with h1 h2 h2
        · subst h2; ring
        · exact absurd h1.2.symm h2
        · exact absurd ⟨rfl, h2.symm⟩ h1
        · ring
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
      by_cases hmk : m ≤ k
      · rw [Finset.sum_eq_single m]
        · rw [ite_eq_left_iff.mpr (by omega)]
        · intro j _ hjm; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjm)]
        · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hmk)) hmem
      · rw [Finset.sum_eq_zero, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hmk), Nat.cast_zero]
        intro j hj; have hj' := Finset.mem_range.mp hj; rw [ite_eq_right_iff.mpr (by omega)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkr)]
      split_ifs with hle
      · rw [bivCoeff_def, map_sum]
        simp_rw [← bivCoeff_def]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [bivCoeff_smul, ← one_mul (y ^ j),
          ← pow_zero (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ),
          bivCoeff_X_zero_pow_mul_X_one_pow,
          ite_eq_right_iff.mpr (fun ⟨h, _⟩ ↦ by omega), mul_zero]
      · rfl
  have hrhs_num (r : ℕ) :
      bivCoeff r m ((dilogSeries ℚ).subst (x * (1 + y)) - (dilogSeries ℚ).subst x) =
        if m ≤ r then (r.choose m : ℚ) / (r : ℚ) ^ 2 else 0 := by
    have hxy0 : MvPowerSeries.constantCoeff (x * (1 + y)) = 0 := by simp [x, y]
    rw [bivCoeff_sub, bivCoeff_subst_X_zero_of_pos hm, sub_zero,
      bivCoeff_subst_powerSeries _ hxy0 r m]
    simp_rw [hxy_pow]
    rw [Finset.sum_eq_single r]
    · by_cases hmr : m ≤ r
      · have hr0 : r ≠ 0 := by omega
        rw [ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega), coeff_dilogSeries,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hr0), Algebra.algebraMap_self, RingHom.id_apply]
        ring
      · rw [ite_eq_left_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
          Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hmr), Nat.cast_zero, mul_zero]
    · intro k _ hkr; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkr), mul_zero]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  have hrhs :
      bivCoeff n m (((dilogSeries ℚ).subst (x * (1 + y)) - (dilogSeries ℚ).subst x) *
          Ring.inverse (1 - x)) =
        ∑ k ∈ Finset.range (n - m + 1), ((k + m).choose m : ℚ) / ((k + m : ℚ) ^ 2) := by
    rw [bivCoeff_mul, ringInverse_one_sub_X_zero_eq]
    have hterm_r (r : ℕ) :
        (∑ j ∈ Finset.range (m + 1),
            bivCoeff r j ((dilogSeries ℚ).subst (x * (1 + y)) - (dilogSeries ℚ).subst x) *
              bivCoeff (n - r) (m - j)
                ((PowerSeries.mk (1 : ℕ → ℚ)).toMvPowerSeries (0 : Fin 2))) =
          if m ≤ r then (r.choose m : ℚ) / (r : ℚ) ^ 2 else 0 := by
      rw [Finset.sum_eq_single m]
      · rw [tsub_self, bivCoeff_toMvPowerSeries_zero, ite_eq_left_iff.mpr (by omega),
          PowerSeries.coeff_mk, Pi.one_apply, mul_one, hrhs_num]
      · intro j hj _
        have hj' := Finset.mem_range.mp hj
        rw [bivCoeff_toMvPowerSeries_zero, ite_eq_right_iff.mpr (by omega), mul_zero]
      · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hmem
    simp_rw [hterm_r]
    have hsub : Finset.Icc m n ⊆ Finset.range (n + 1) := by
      intro r hr; simp only [Finset.mem_Icc] at hr; exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_bij (fun r _ ↦ r - m) ?_ ?_ ?_ ?_
      · intro r hr; simp only [Finset.mem_Icc] at hr; exact Finset.mem_range.mpr (by omega)
      · intro r₁ hr₁ r₂ hr₂ h; simp only [Finset.mem_Icc] at hr₁ hr₂; omega
      · intro k hk; simp only [Finset.mem_range] at hk
        exact ⟨k + m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r hr
        simp only [Finset.mem_Icc] at hr
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr.1 h), ← Nat.cast_add, Nat.sub_add_cancel hr.1]
    · intro r hr hr_not
      simp only [Finset.mem_range] at hr; simp only [Finset.mem_Icc] at hr_not
      rw [ite_eq_right_iff.mpr (by omega)]
  change (∑ a ∈ Finset.range (n + 1),
      bivCoeff a m genFunJ * PowerSeries.coeff (n - a) ((PowerSeries.mk (1 : ℕ → ℚ)) ^ m)) =
    bivCoeff n m (((dilogSeries ℚ).subst (x * (1 + y)) - (dilogSeries ℚ).subst x) *
      Ring.inverse (1 - x)) at hcoeff
  rw [hlhs, hrhs] at hcoeff
  exact hcoeff

end CompositionIdentities

end Papers.arxiv_2602_07822
