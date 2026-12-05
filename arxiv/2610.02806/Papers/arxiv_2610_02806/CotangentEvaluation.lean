module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Octavio A. Agustín-Aquino, "The
   Wang--Sun Sum over Affine Derangements", arXiv:2610.02806, https://arxiv.org/abs/2610.02806.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.02806/README.md.
-/

public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.FieldTheory.Separable
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Papers.arxiv_2610_02806.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Evaluation of the Cotangent Summation

This module formalizes Section 6 of Agustín-Aquino's paper on the Wang--Sun sum over affine
derangements: reducing the alternating cotangent sum `cotSum (2 * m)` to unsigned cotangent power
sums `cotPowSum (2 * m) q`, identifying the Cvijović--Klinowski polynomial `ckPoly q` whose simple
roots are `\cot(\pi r / q)` (`1 \le r < q`), deriving the Newton--Girard recurrence via Vieta's
formulas and `MvPolynomial.psum_eq_mul_esymm_sub_sum`, obtaining closed formulas for
`cotPowSum 2 q` and `cotPowSum 4 q`, and providing a computable rational evaluator `cotPowSumRat`
/ `cotSumRat` together with a kernel-reducible integer-pair evaluator `cotSumPair`.

## Main declarations

- `cotPowSum`, `cotSumReal_two_mul`, `cotSum_two_mul`: unsigned cotangent power sums and the
  even-index splitting `C_{2m} = (-1)^m (2 P_{2m}(m) - P_{2m}(2m))`.
- `ckPoly`, `natDegree_ckPoly`, `leadingCoeff_ckPoly`, `strictAntiOn_cot_Ioo`,
  `ckPoly_eval_cot_eq_zero`, `ckPoly_map_eq_C_mul_prod`, `ckPoly_rootMultiplicity_cot_eq_one`,
  `ckPoly_separable`: the Cvijović--Klinowski polynomial, strict anti-monotonicity of `\cot` on
  `(0, \pi)`, explicit factorization over `ℝ`, and simplicity of all roots.
- `ckCoeff`, `esymm_cot_eq_ckCoeff`, `aeval_esymm_cot_eq_ckCoeff`: normalized monic coefficients
  and Vieta identities for `\cot(\pi r / q)`.
- `cotPowSum_two_mul_add_one_eq_zero`, `cotPowSum_two_mul_eq_newtonGirard_full`,
  `cotPowSum_two_mul_eq_newtonGirard`: vanishing of odd cotangent power sums and the
  Newton--Girard recurrences.
- `cotPowSum_two_eq`, `cotPowSum_four_eq`: explicit polynomial formulas for `P_2(q)` and `P_4(q)`.
- `cotPowSumRat`, `cotSumRat`, `cotPowSum_eq_cotPowSumRat`, `cotSumReal_eq_cotSumRat`,
  `cotSum_eq_cotSumRat`, `cotPowSumRat_two_eq`, `cotPowSumRat_four_eq`, `cotSumPair`,
  `cotSumRat_eq_div`: computable rational arithmetic evaluation and bridges to `ℝ` and `ℂ`.

## Source correspondence

Formalizes Section 6 (lines 445--507) of Octavio A. Agustín-Aquino, *The Wang--Sun Sum over
Affine Derangements* (`arXiv:2610.02806`) under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2610_02806

open Polynomial

/-! ### Cotangent power sums and even splitting -/

/-- The unsigned cotangent power sum
`P_k(q) = \sum_{r=1}^{q-1} \cot^k(\pi r / q)`. -/
noncomputable def cotPowSum (k q : ℕ) : ℝ :=
  ∑ r ∈ Finset.Ico 1 q, (Real.cot (Real.pi * r / q)) ^ k

/-- Definitional unfolding of `cotPowSum`. -/
theorem cotPowSum_def (k q : ℕ) :
    cotPowSum k q = ∑ r ∈ Finset.Ico 1 q, (Real.cot (Real.pi * r / q)) ^ k := rfl

/-- The `0`-th cotangent power sum `P_0(q)` equals `q - 1`. -/
theorem cotPowSum_zero (q : ℕ) : cotPowSum 0 q = ((q - 1 : ℕ) : ℝ) := by
  rw [cotPowSum_def]
  simp

/-- Splitting `cotSumReal (2 * m)` into even and odd indices expresses it in terms of
`cotPowSum (2 * m) m` and `cotPowSum (2 * m) (2 * m)`. -/
theorem cotSumReal_two_mul (m : ℕ) :
    cotSumReal (2 * m) =
      (-1 : ℝ) ^ m * (2 * cotPowSum (2 * m) m - cotPowSum (2 * m) (2 * m)) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [cotSumReal_def, cotPowSum_def]
  rw [cotSumReal_def, cotPowSum_def, cotPowSum_def]
  have hhalf : 2 * m / 2 = m := Nat.mul_div_right m zero_lt_two
  rw [hhalf]
  congr 1
  let f : ℕ → ℝ := fun r ↦ (Real.cot (Real.pi * r / ↑(2 * m))) ^ (2 * m)
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 (2 * m)) Even
    (fun r ↦ (-1 : ℝ) ^ r * f r)
  have hsplit_f := Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 (2 * m)) Even f
  have heven_sum : (∑ r ∈ (Finset.Ico 1 (2 * m)).filter Even, (-1 : ℝ) ^ r * f r) =
      ∑ r ∈ (Finset.Ico 1 (2 * m)).filter Even, f r := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [(Finset.mem_filter.mp hr).2.neg_one_pow, one_mul]
  have hodd_sum : (∑ r ∈ (Finset.Ico 1 (2 * m)).filter (fun r ↦ ¬ Even r),
      (-1 : ℝ) ^ r * f r) =
      -∑ r ∈ (Finset.Ico 1 (2 * m)).filter (fun r ↦ ¬ Even r), f r := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hodd : Odd r := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hr).2
    rw [hodd.neg_one_pow, neg_one_mul]
  have heven_bij : (∑ r ∈ Finset.Ico 1 m, (Real.cot (Real.pi * r / m)) ^ (2 * m)) =
      ∑ r ∈ (Finset.Ico 1 (2 * m)).filter Even, f r := by
    refine Finset.sum_nbij' (fun s ↦ 2 * s) (fun r ↦ r / 2) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_Ico] at hs
      rw [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, by omega⟩, even_two_mul s⟩
    · intro r hr
      rw [Finset.mem_filter, Finset.mem_Ico] at hr
      obtain ⟨s, rfl⟩ := hr.2
      rw [Finset.mem_Ico]
      omega
    · intro s _
      exact Nat.mul_div_right s zero_lt_two
    · intro r hr
      rw [Finset.mem_filter] at hr
      exact Nat.two_mul_div_two_of_even hr.2
    · intro s _
      dsimp [f]
      congr 2
      push_cast
      field_simp
  change (∑ r ∈ Finset.Ico 1 (2 * m), (-1 : ℝ) ^ r * f r) =
    2 * (∑ r ∈ Finset.Ico 1 m, (Real.cot (Real.pi * r / m)) ^ (2 * m)) -
      ∑ r ∈ Finset.Ico 1 (2 * m), f r
  linarith [hsplit, hsplit_f, heven_sum, hodd_sum, heven_bij]

/-- Complex version of the even-index splitting:
`cotSum (2 * m) = (-1)^m * (2 * cotPowSum (2 * m) m - cotPowSum (2 * m) (2 * m))`. -/
theorem cotSum_two_mul (m : ℕ) :
    cotSum (2 * m) =
      (-1 : ℂ) ^ m * (2 * (cotPowSum (2 * m) m : ℂ) - (cotPowSum (2 * m) (2 * m) : ℂ)) := by
  rw [cotSum_eq_cotSumReal (even_two_mul m), cotSumReal_two_mul]
  push_cast
  rfl

/-! ### The Cvijović--Klinowski polynomial and its roots -/

/-- The Cvijović--Klinowski polynomial
`p_q(x) = \sum_{r=0}^{\lfloor (q-1)/2 \rfloor} (-1)^r \binom{q}{2r+1} x^{q-2r-1}` over `ℚ`. -/
noncomputable def ckPoly (q : ℕ) : ℚ[X] :=
  ∑ r ∈ Finset.range ((q + 1) / 2),
    Polynomial.monomial (q - 2 * r - 1) ((-1 : ℚ) ^ r * (q.choose (2 * r + 1) : ℚ))

/-- Definitional unfolding of `ckPoly`. -/
theorem ckPoly_def (q : ℕ) :
    ckPoly q = ∑ r ∈ Finset.range ((q + 1) / 2),
      Polynomial.monomial (q - 2 * r - 1) ((-1 : ℚ) ^ r * (q.choose (2 * r + 1) : ℚ)) := rfl

/-- At `q = 0`, `ckPoly 0 = 0`. -/
@[simp]
theorem ckPoly_zero : ckPoly 0 = 0 := by
  simp [ckPoly_def]

/-- All coefficients of `ckPoly q` above degree `q - 1` vanish when `1 ≤ q`. -/
theorem coeff_ckPoly_eq_zero_of_lt {q k : ℕ} (hq : 1 ≤ q) (hk : q - 1 < k) :
    (ckPoly q).coeff k = 0 := by
  rw [ckPoly_def, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  split_ifs with h
  · exfalso
    omega
  · rfl

/-- Coefficient of `ckPoly q` at degree `q - 1 - j` for `1 ≤ q` and `j ≤ q - 1`. -/
theorem coeff_ckPoly_sub {q j : ℕ} (hq : 1 ≤ q) (hj : j ≤ q - 1) :
    (ckPoly q).coeff (q - 1 - j) =
      if Even j then (-1 : ℚ) ^ (j / 2) * (q.choose (j + 1) : ℚ) else 0 := by
  rw [ckPoly_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  split_ifs with hj_even
  · let r₀ := j / 2
    have hr₀_eq : 2 * r₀ = j := Nat.two_mul_div_two_of_even hj_even
    have hr₀_mem : r₀ ∈ Finset.range ((q + 1) / 2) := by
      rw [Finset.mem_range]
      omega
    rw [Finset.sum_eq_single_of_mem r₀ hr₀_mem]
    · have hdeg : q - 2 * r₀ - 1 = q - 1 - j := by omega
      split_ifs
      rw [hr₀_eq]
    · intro r hr hne
      rw [Finset.mem_range] at hr
      split_ifs with hdeg
      · exfalso
        omega
      · rfl
  · refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    split_ifs with hdeg
    · exfalso
      have heq : j = 2 * r := by omega
      exact hj_even ⟨r, by omega⟩
    · rfl

/-- For `1 ≤ q`, `(ckPoly q).natDegree = q - 1`. -/
theorem natDegree_ckPoly {q : ℕ} (hq : 1 ≤ q) : (ckPoly q).natDegree = q - 1 := by
  have htop : (ckPoly q).coeff (q - 1) = (q : ℚ) := by
    have h := coeff_ckPoly_sub hq (Nat.zero_le (q - 1))
    simpa [Nat.sub_zero] using h
  have htop_ne : (ckPoly q).coeff (q - 1) ≠ 0 := by
    rw [htop]
    exact Nat.cast_ne_zero.mpr (by omega)
  exact le_antisymm
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ coeff_ckPoly_eq_zero_of_lt hq hk)
    (Polynomial.le_natDegree_of_ne_zero htop_ne)

/-- For `1 ≤ q`, `(ckPoly q).leadingCoeff = q`. -/
theorem leadingCoeff_ckPoly {q : ℕ} (hq : 1 ≤ q) : (ckPoly q).leadingCoeff = (q : ℚ) := by
  rw [Polynomial.leadingCoeff, natDegree_ckPoly hq]
  have h := coeff_ckPoly_sub hq (Nat.zero_le (q - 1))
  simpa [Nat.sub_zero] using h

/-- For `1 ≤ q`, `ckPoly q ≠ 0`. -/
theorem ckPoly_ne_zero {q : ℕ} (hq : 1 ≤ q) : ckPoly q ≠ 0 := by
  intro h0
  have hlc := leadingCoeff_ckPoly hq
  rw [h0, Polynomial.leadingCoeff_zero] at hlc
  exact (Nat.cast_ne_zero.mpr (by omega) : (q : ℚ) ≠ 0) hlc.symm

/-- Difference of cotangents identity:
`\cot x - \cot y = \sin(y - x) / (\sin x \cdot \sin y)`. -/
theorem cot_sub_cot {x y : ℝ} (hx : Real.sin x ≠ 0) (hy : Real.sin y ≠ 0) :
    Real.cot x - Real.cot y = Real.sin (y - x) / (Real.sin x * Real.sin y) := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.sin_sub]
  field_simp [hx, hy]

/-- `Real.cot` is strictly decreasing on `(0, \pi)`. -/
theorem strictAntiOn_cot_Ioo : StrictAntiOn Real.cot (Set.Ioo 0 Real.pi) := by
  intro x hx y hy hxy
  have hsx : 0 < Real.sin x := Real.sin_pos_of_mem_Ioo hx
  have hsy : 0 < Real.sin y := Real.sin_pos_of_mem_Ioo hy
  have hsyx : 0 < Real.sin (y - x) :=
    Real.sin_pos_of_mem_Ioo ⟨sub_pos.mpr hxy, by linarith [hx.1, hy.2]⟩
  have hpos : 0 < Real.cot x - Real.cot y := by
    rw [cot_sub_cot hsx.ne' hsy.ne']
    positivity
  linarith

/-- Complex polynomial identity `(X + I)^q - (X - I)^q = 2 * I * ckPoly q`. -/
theorem X_add_I_pow_sub_X_sub_I_pow (q : ℕ) :
    (Polynomial.X + Polynomial.C Complex.I) ^ q -
        (Polynomial.X - Polynomial.C Complex.I) ^ q =
      Polynomial.C (2 * Complex.I) * (ckPoly q).map (algebraMap ℚ ℂ) := by
  have hadd : Polynomial.X + Polynomial.C Complex.I = Polynomial.C Complex.I + Polynomial.X :=
    add_comm _ _
  have hsub : Polynomial.X - Polynomial.C Complex.I = Polynomial.C (-Complex.I) + Polynomial.X := by
    rw [sub_eq_add_neg, ← Polynomial.C_neg, add_comm]
  rw [hadd, hsub, add_pow, add_pow, ← Finset.sum_sub_distrib]
  have hterm :
      (∑ k ∈ Finset.range (q + 1),
        ((Polynomial.C Complex.I) ^ k * Polynomial.X ^ (q - k) * (q.choose k : ℂ[X]) -
         (Polynomial.C (-Complex.I)) ^ k * Polynomial.X ^ (q - k) * (q.choose k : ℂ[X]))) =
      ∑ k ∈ Finset.range (q + 1),
        Polynomial.C (Complex.I ^ k - (-Complex.I) ^ k) *
          (Polynomial.C (q.choose k : ℂ) * Polynomial.X ^ (q - k)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← sub_mul, ← sub_mul, ← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_sub,
      ← Polynomial.C_eq_natCast]
    ring
  rw [hterm, ← Finset.sum_filter_add_sum_filter_not (Finset.range (q + 1)) Odd]
  have heven_zero :
      (∑ k ∈ (Finset.range (q + 1)).filter (fun k ↦ ¬ Odd k),
        Polynomial.C (Complex.I ^ k - (-Complex.I) ^ k) *
          (Polynomial.C (q.choose k : ℂ) * Polynomial.X ^ (q - k))) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have heven : Even k := Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hk).2
    rw [heven.neg_pow, sub_self, Polynomial.C_0, zero_mul]
  rw [heven_zero, add_zero, ckPoly_def, Polynomial.map_sum, Finset.mul_sum]
  refine Finset.sum_nbij' (fun k ↦ (k - 1) / 2) (fun r ↦ 2 * r + 1) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨r, rfl⟩ := hk.2
    rw [Finset.mem_range]
    omega
  · intro r hr
    rw [Finset.mem_range] at hr
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, odd_two_mul_add_one r⟩
  · intro k hk
    rw [Finset.mem_filter] at hk
    obtain ⟨r, rfl⟩ := hk.2
    omega
  · intro r _
    omega
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_range] at hr
    obtain ⟨s, rfl⟩ := hr.2
    have hpow : Complex.I ^ (2 * s + 1) - (-Complex.I) ^ (2 * s + 1) =
        2 * Complex.I * (-1 : ℂ) ^ s := by
      have hneg : (-Complex.I) ^ (2 * s + 1) = -(Complex.I ^ (2 * s + 1)) :=
        (odd_two_mul_add_one s).neg_pow Complex.I
      have hi : Complex.I ^ (2 * s + 1) = Complex.I * (-1 : ℂ) ^ s := by
        rw [pow_add, pow_one, pow_mul, Complex.I_sq, mul_comm]
      rw [hneg, sub_neg_eq_add, hi]
      ring
    have hs_eq : (2 * s + 1 - 1) / 2 = s := by omega
    have hexp : q - (2 * s + 1) = q - 2 * s - 1 := by omega
    rw [hs_eq, hpow, hexp, Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      eq_ratCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast]
    simp only [Polynomial.C_mul]
    ring

/-- Every `cot(\pi r / q)` (`1 \le r < q`) is a root of `ckPoly q`. -/
theorem ckPoly_eval_cot_eq_zero {q r : ℕ} (hq : 1 ≤ q) (hr : r ∈ Finset.Ico 1 q) :
    (ckPoly q).aeval (Real.cot (Real.pi * r / q)) = 0 := by
  rw [Finset.mem_Ico] at hr
  let θ : ℝ := Real.pi * r / q
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hθ_pos : 0 < θ := by
    dsimp [θ]
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr.1
    exact div_pos (mul_pos Real.pi_pos hr_pos) hqR
  have hθ_lt : θ < Real.pi := by
    dsimp [θ]
    rw [div_lt_iff₀ hqR]
    have hr_lt : (r : ℝ) < q := by exact_mod_cast hr.2
    nlinarith [Real.pi_pos]
  have hsin_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_mem_Ioo ⟨hθ_pos, hθ_lt⟩).ne'
  have hsinC_ne : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_ne
  let x : ℝ := Real.cot θ
  have hx_add : (x : ℂ) + Complex.I = Complex.exp ((θ : ℂ) * Complex.I) / (Real.sin θ : ℂ) := by
    dsimp [x]
    rw [Real.cot_eq_cos_div_sin, Complex.exp_ofReal_mul_I, Complex.ofReal_div]
    field_simp [hsinC_ne]
  have hx_sub : (x : ℂ) - Complex.I =
      Complex.exp (-((θ : ℂ) * Complex.I)) / (Real.sin θ : ℂ) := by
    dsimp [x]
    rw [Real.cot_eq_cos_div_sin,
      show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Complex.ofReal_div, Complex.ofReal_neg]
    field_simp [hsinC_ne]
    ring
  have hq_neC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg_pos : (q : ℂ) * ((θ : ℂ) * Complex.I) = (r : ℂ) * (Real.pi * Complex.I) := by
    dsimp [θ]
    push_cast
    field_simp [hq_neC]
  have harg_neg : (q : ℂ) * (-((θ : ℂ) * Complex.I)) = (r : ℂ) * (-(Real.pi * Complex.I)) := by
    rw [mul_neg, harg_pos, mul_neg]
  have hpows_eq : ((x : ℂ) + Complex.I) ^ q - ((x : ℂ) - Complex.I) ^ q = 0 := by
    rw [hx_add, hx_sub, div_pow, div_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      harg_pos, harg_neg, Complex.exp_nat_mul, Complex.exp_nat_mul,
      Complex.exp_pi_mul_I, Complex.exp_neg_pi_mul_I, sub_self]
  have hevalC := congrArg (Polynomial.eval (x : ℂ)) (X_add_I_pow_sub_X_sub_I_pow q)
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul] at hevalC
  rw [hpows_eq] at hevalC
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hmap_eval : ((ckPoly q).map (algebraMap ℚ ℂ)).eval (x : ℂ) = 0 :=
    (mul_eq_zero.mp hevalC.symm).resolve_left h2I
  rw [Polynomial.eval_map_algebraMap] at hmap_eval
  have htower : ((ckPoly q).aeval x : ℂ) = (ckPoly q).aeval (x : ℂ) := by
    simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℚ ℝ ℂ) x (ckPoly q)).symm
  rw [← htower, Complex.ofReal_eq_zero] at hmap_eval
  exact hmap_eval

/-- Injectivity of `r \mapsto \cot(\pi r / q)` on `Finset.Ico 1 q`. -/
private theorem injOn_cot_Ico {q : ℕ} (hq : 1 ≤ q) :
    Set.InjOn (fun r : ℕ ↦ Real.cot (Real.pi * r / q)) (Finset.Ico 1 q : Set ℕ) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  intro r₁ hr₁ r₂ hr₂ heq
  rw [Finset.mem_coe, Finset.mem_Ico] at hr₁ hr₂
  have hmem₁ : Real.pi * r₁ / q ∈ Set.Ioo 0 Real.pi := by
    refine ⟨div_pos (mul_pos Real.pi_pos (by exact_mod_cast hr₁.1)) hqR, ?_⟩
    rw [div_lt_iff₀ hqR]
    have hr₁_lt : (r₁ : ℝ) < q := by exact_mod_cast hr₁.2
    nlinarith [Real.pi_pos]
  have hmem₂ : Real.pi * r₂ / q ∈ Set.Ioo 0 Real.pi := by
    refine ⟨div_pos (mul_pos Real.pi_pos (by exact_mod_cast hr₂.1)) hqR, ?_⟩
    rw [div_lt_iff₀ hqR]
    have hr₂_lt : (r₂ : ℝ) < q := by exact_mod_cast hr₂.2
    nlinarith [Real.pi_pos]
  have harg_eq := strictAntiOn_cot_Ioo.injOn hmem₁ hmem₂ heq
  have hcast_eq : (r₁ : ℝ) = (r₂ : ℝ) := by
    have hmul := congrArg (· * (q : ℝ)) harg_eq
    rw [div_mul_cancel₀ _ hqR.ne', div_mul_cancel₀ _ hqR.ne'] at hmul
    exact mul_left_cancel₀ Real.pi_ne_zero hmul
  exact_mod_cast hcast_eq

/-- Explicit real linear factorization of `ckPoly q` for `1 ≤ q`. -/
theorem ckPoly_map_eq_C_mul_prod {q : ℕ} (hq : 1 ≤ q) :
    (ckPoly q).map (algebraMap ℚ ℝ) =
      Polynomial.C (q : ℝ) *
        ∏ r ∈ Finset.Ico 1 q, (Polynomial.X - Polynomial.C (Real.cot (Real.pi * r / q))) := by
  let P : ℝ[X] := (ckPoly q).map (algebraMap ℚ ℝ)
  have hP_ne : P ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective).mpr
    (ckPoly_ne_zero hq)
  have hP_deg : P.natDegree = q - 1 := by
    dsimp [P]
    rw [Polynomial.natDegree_map, natDegree_ckPoly hq]
  have hP_lc : P.leadingCoeff = (q : ℝ) := by
    dsimp [P]
    rw [Polynomial.leadingCoeff_map, leadingCoeff_ckPoly hq, eq_ratCast, Rat.cast_natCast]
  let f : ℕ → ℝ := fun r ↦ Real.cot (Real.pi * r / q)
  let S : Finset ℝ := (Finset.Ico 1 q).image f
  have hS_card : S.card = q - 1 := by
    rw [Finset.card_image_of_injOn (injOn_cot_Ico hq), Nat.card_Ico]
  have hS_roots : ∀ x ∈ S, P.eval x = 0 := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    dsimp [P, f]
    rw [Polynomial.eval_map_algebraMap]
    exact ckPoly_eval_cot_eq_zero hq hr
  have hP_roots : P.roots = S.val :=
    Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero hS_roots
      (by rw [hP_deg, hS_card]) hP_ne
  have hroots_card : P.roots.card = P.natDegree := by
    rw [hP_roots, Finset.card_val, hS_card, hP_deg]
  have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hroots_card
  rw [hP_lc, hP_roots] at hfac
  have hprod_eq :
      (S.val.map fun a ↦ Polynomial.X - Polynomial.C a).prod =
        ∏ r ∈ Finset.Ico 1 q, (Polynomial.X - Polynomial.C (f r)) := by
    rw [← Finset.prod_eq_multiset_prod, Finset.prod_image]
    intro r₁ hr₁ r₂ hr₂ h
    exact injOn_cot_Ico hq hr₁ hr₂ h
  change P = Polynomial.C (q : ℝ) * ∏ r ∈ Finset.Ico 1 q, (Polynomial.X - Polynomial.C (f r))
  rw [← hprod_eq]
  exact hfac.symm

/-- Over `ℝ`, `ckPoly q` is separable for `1 ≤ q`. -/
theorem ckPoly_map_separable {q : ℕ} (hq : 1 ≤ q) :
    ((ckPoly q).map (algebraMap ℚ ℝ)).Separable := by
  rw [ckPoly_map_eq_C_mul_prod hq]
  refine Polynomial.Separable.unit_mul (Polynomial.isUnit_C.mpr ?_) ?_
  · exact Ne.isUnit (Nat.cast_ne_zero.mpr (by omega))
  · rw [Polynomial.separable_prod_X_sub_C_iff']
    intro r₁ hr₁ r₂ hr₂ h
    exact injOn_cot_Ico hq hr₁ hr₂ h

/-- Over `ℚ`, `ckPoly q` is separable for `1 ≤ q`. -/
theorem ckPoly_separable {q : ℕ} (hq : 1 ≤ q) : (ckPoly q).Separable :=
  (Polynomial.separable_map (algebraMap ℚ ℝ)).mp (ckPoly_map_separable hq)

/-- Every `\cot(\pi r / q)` (`1 \le r < q`) is a simple root of `ckPoly q` over `ℝ`. -/
theorem ckPoly_rootMultiplicity_cot_eq_one {q r : ℕ} (hq : 1 ≤ q) (hr : r ∈ Finset.Ico 1 q) :
    ((ckPoly q).map (algebraMap ℚ ℝ)).rootMultiplicity (Real.cot (Real.pi * r / q)) = 1 := by
  let P : ℝ[X] := (ckPoly q).map (algebraMap ℚ ℝ)
  have hP_ne : P ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective).mpr
    (ckPoly_ne_zero hq)
  have hle : P.rootMultiplicity (Real.cot (Real.pi * r / q)) ≤ 1 :=
    Polynomial.rootMultiplicity_le_one_of_separable (ckPoly_map_separable hq) _
  have hpos : 0 < P.rootMultiplicity (Real.cot (Real.pi * r / q)) := by
    rw [Polynomial.rootMultiplicity_pos hP_ne, Polynomial.IsRoot.def,
      Polynomial.eval_map_algebraMap]
    exact ckPoly_eval_cot_eq_zero hq hr
  change P.rootMultiplicity (Real.cot (Real.pi * r / q)) = 1
  omega

/-! ### Monic coefficients and Vieta identities -/

/-- The normalized monic coefficients
`\sigma_j = [2 \mid j] (-1)^{j/2} \frac{1}{q} \binom{q}{j + 1}` of `ckPoly q`. -/
def ckCoeff (q j : ℕ) : ℚ :=
  if Even j then (-1 : ℚ) ^ (j / 2) * ((q.choose (j + 1) : ℚ) / q) else 0

/-- Definitional unfolding of `ckCoeff`. -/
theorem ckCoeff_def (q j : ℕ) :
    ckCoeff q j =
      if Even j then (-1 : ℚ) ^ (j / 2) * ((q.choose (j + 1) : ℚ) / q) else 0 := rfl

/-- Odd-indexed `ckCoeff q j` vanish. -/
theorem ckCoeff_of_odd (q : ℕ) {j : ℕ} (hj : Odd j) : ckCoeff q j = 0 := by
  rw [ckCoeff_def]
  split_ifs with h
  · exact absurd h (Nat.not_even_iff_odd.mpr hj)
  · rfl

/-- If `j` is not even, `ckCoeff q j = 0`. -/
theorem ckCoeff_of_not_even (q : ℕ) {j : ℕ} (hj : ¬ Even j) : ckCoeff q j = 0 := by
  rw [ckCoeff_def]
  split_ifs
  rfl

/-- For `1 ≤ q`, `ckCoeff q 0 = 1`. -/
@[simp]
theorem ckCoeff_zero {q : ℕ} (hq : 1 ≤ q) : ckCoeff q 0 = 1 := by
  rw [ckCoeff_def]
  simp [Nat.cast_ne_zero.mpr (by omega : q ≠ 0)]

/-- At `q = 0`, `ckCoeff 0 j = 0`. -/
@[simp]
theorem ckCoeff_zero_left (j : ℕ) : ckCoeff 0 j = 0 := by
  rw [ckCoeff_def]
  split_ifs <;> simp

/-- For `q ≤ j`, `ckCoeff q j = 0`. -/
theorem ckCoeff_eq_zero_of_le {q j : ℕ} (hj : q ≤ j) : ckCoeff q j = 0 := by
  rw [ckCoeff_def]
  split_ifs
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  · rfl

/-- Explicit formula for `ckCoeff q (2 * k)`. -/
theorem ckCoeff_two_mul (q k : ℕ) :
    ckCoeff q (2 * k) = (-1 : ℚ) ^ k * ((q.choose (2 * k + 1) : ℚ) / q) := by
  rw [ckCoeff_def]
  split_ifs with h
  · rw [Nat.mul_div_right k zero_lt_two]
  · exact absurd (even_two_mul k) h

/-- Relation between coefficients of `ckPoly q` and `ckCoeff q`. -/
theorem coeff_ckPoly_eq_mul_ckCoeff {q j : ℕ} (hq : 1 ≤ q) (hj : j ≤ q - 1) :
    (ckPoly q).coeff (q - 1 - j) = (q : ℚ) * ckCoeff q j := by
  rw [coeff_ckPoly_sub hq hj, ckCoeff_def]
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  split_ifs
  · field_simp [hq0]
  · rw [mul_zero]

/-- Signed Vieta relation between `ckCoeff q j` and the elementary symmetric functions of
`{\cot(\pi r / q) | 1 \le r < q}`. -/
theorem neg_one_pow_mul_esymm_cot_eq_ckCoeff {q : ℕ} (hq : 1 ≤ q) (j : ℕ) :
    (-1 : ℝ) ^ j *
        ((Finset.Ico 1 q).val.map (fun r : ℕ ↦ Real.cot (Real.pi * r / q))).esymm j =
      (ckCoeff q j : ℝ) := by
  let s : Multiset ℝ := (Finset.Ico 1 q).val.map (fun r : ℕ ↦ Real.cot (Real.pi * r / q))
  have hs_card : s.card = q - 1 := by
    simp [s]
  rcases le_or_gt q j with hqj | hjq
  · have hlt : s.card < j := by omega
    rw [Multiset.esymm_of_card_lt hlt, mul_zero, ckCoeff_eq_zero_of_le hqj, Rat.cast_zero]
  · have hj_le : j ≤ q - 1 := by omega
    have hfac := ckPoly_map_eq_C_mul_prod hq
    have hprod_eq :
        (∏ r ∈ Finset.Ico 1 q, (Polynomial.X - Polynomial.C (Real.cot (Real.pi * r / q)))) =
          (s.map fun t ↦ Polynomial.X - Polynomial.C t).prod := by
      rw [Finset.prod_eq_multiset_prod]
      dsimp [s]
      rw [Multiset.map_map]
      rfl
    rw [hprod_eq, Multiset.prod_X_sub_X_eq_sum_esymm s, hs_card] at hfac
    have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff (q - 1 - j)) hfac
    have hq_succ : q - 1 + 1 = q := by omega
    rw [hq_succ] at hcoeff
    have hlhs : ((ckPoly q).map (algebraMap ℚ ℝ)).coeff (q - 1 - j) =
        (q : ℝ) * (ckCoeff q j : ℝ) := by
      rw [Polynomial.coeff_map, coeff_ckPoly_eq_mul_ckCoeff hq hj_le]
      push_cast
      rfl
    have hrhs :
        (Polynomial.C (q : ℝ) *
          ∑ k ∈ Finset.range q,
            (-1 : ℝ[X]) ^ k * (Polynomial.C (s.esymm k) * Polynomial.X ^ (q - 1 - k))).coeff
            (q - 1 - j) =
          (q : ℝ) * ((-1 : ℝ) ^ j * s.esymm j) := by
      rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
      congr 1
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hjq)]
      · have hneg : (-1 : ℝ[X]) ^ j = Polynomial.C ((-1 : ℝ) ^ j) := by simp
        rw [hneg, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
        split_ifs with hdeg
        · rfl
        · exact absurd rfl hdeg
      · intro k hk hkj
        rw [Finset.mem_range] at hk
        have hneg : (-1 : ℝ[X]) ^ k = Polynomial.C ((-1 : ℝ) ^ k) := by simp
        rw [hneg, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
        split_ifs with hdeg
        · exfalso
          omega
        · rfl
    rw [hlhs, hrhs] at hcoeff
    have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_left_cancel₀ hqR hcoeff.symm

/-- Unsigned Vieta relation: the `j`-th elementary symmetric function of
`{\cot(\pi r / q) | 1 \le r < q}` equals `ckCoeff q j` (for all `j`, since odd `ckCoeff` vanish).
-/
theorem esymm_cot_eq_ckCoeff {q : ℕ} (hq : 1 ≤ q) (j : ℕ) :
    ((Finset.Ico 1 q).val.map (fun r : ℕ ↦ Real.cot (Real.pi * r / q))).esymm j =
      (ckCoeff q j : ℝ) := by
  have h := neg_one_pow_mul_esymm_cot_eq_ckCoeff hq j
  by_cases hj : Even j
  · rwa [hj.neg_one_pow, one_mul] at h
  · have hodd : Odd j := Nat.not_even_iff_odd.mp hj
    rw [hodd.neg_one_pow, neg_one_mul, ckCoeff_of_odd q hodd, Rat.cast_zero, neg_eq_zero] at h
    rw [h, ckCoeff_of_odd q hodd, Rat.cast_zero]

/-- `MvPolynomial.esymm` evaluation of `\cot(\pi r / q)` over `Finset.Ico 1 q` equals `ckCoeff`. -/
theorem aeval_esymm_cot_eq_ckCoeff {q : ℕ} (hq : 1 ≤ q) (j : ℕ) :
    MvPolynomial.aeval (fun r : ↥(Finset.Ico 1 q) ↦ Real.cot (Real.pi * r.1 / q))
        (MvPolynomial.esymm ↥(Finset.Ico 1 q) ℝ j) =
      (ckCoeff q j : ℝ) := by
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
  have hmap :
      ((Finset.univ : Finset ↥(Finset.Ico 1 q)).val.map
          (fun r : ↥(Finset.Ico 1 q) ↦ Real.cot (Real.pi * r.1 / q))) =
        (Finset.Ico 1 q).val.map (fun r : ℕ ↦ Real.cot (Real.pi * r / q)) := by
    have huniv :
        (Finset.univ : Finset ↥(Finset.Ico 1 q)).map ⟨Subtype.val, Subtype.val_injective⟩ =
          Finset.Ico 1 q := by
      ext r
      simp
    have hval := congrArg Finset.val huniv
    rw [Finset.map_val, Function.Embedding.coeFn_mk] at hval
    rw [← hval, Multiset.map_map]
    rfl
  rw [hmap]
  exact esymm_cot_eq_ckCoeff hq j

/-- Finset-powerset form of Vieta's relation for `\cot(\pi r / q)`. -/
theorem finset_sum_powersetCard_cot_eq_ckCoeff {q : ℕ} (hq : 1 ≤ q) (j : ℕ) :
    (∑ t ∈ (Finset.Ico 1 q).powersetCard j, ∏ r ∈ t, Real.cot (Real.pi * r / q)) =
      (ckCoeff q j : ℝ) := by
  rw [← Finset.esymm_map_val]
  exact esymm_cot_eq_ckCoeff hq j

/-! ### Newton--Girard recurrences for `cotPowSum` -/

/-- Odd cotangent power sums vanish identically via `\cot(\pi - \theta) = -\cot \theta`. -/
theorem cotPowSum_odd_eq_zero {k : ℕ} (hk : Odd k) (q : ℕ) : cotPowSum k q = 0 := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [cotPowSum_def]
  rw [cotPowSum_def]
  have hneg :
      (∑ r ∈ Finset.Ico 1 q, (Real.cot (Real.pi * r / q)) ^ k) =
        -∑ r ∈ Finset.Ico 1 q, (Real.cot (Real.pi * r / q)) ^ k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun r ↦ q - r) (fun r ↦ q - r) ?_ ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_Ico] at hr
      rw [Finset.mem_Ico]
      omega
    · intro s hs
      rw [Finset.mem_Ico] at hs
      rw [Finset.mem_Ico]
      omega
    · intro r hr
      rw [Finset.mem_Ico] at hr
      omega
    · intro s hs
      rw [Finset.mem_Ico] at hs
      omega
    · intro r hr
      rw [Finset.mem_Ico] at hr
      have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
      have hsub : Real.pi * ((q - r : ℕ) : ℝ) / q = Real.pi - Real.pi * r / q := by
        rw [Nat.cast_sub (by omega : r ≤ q)]
        field_simp [hqR]
      have hcot : Real.cot (Real.pi - Real.pi * r / q) = -Real.cot (Real.pi * r / q) := by
        rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub,
          neg_div]
      rw [hsub, hcot, hk.neg_pow, neg_neg]
  linarith

/-- All odd-degree cotangent power sums `cotPowSum (2 * j + 1) q` vanish. -/
theorem cotPowSum_two_mul_add_one_eq_zero (j q : ℕ) : cotPowSum (2 * j + 1) q = 0 :=
  cotPowSum_odd_eq_zero (odd_two_mul_add_one j) q

/-- Full Newton--Girard recurrence for `cotPowSum (2 * m) q` deduced from
`MvPolynomial.psum_eq_mul_esymm_sub_sum`. -/
theorem cotPowSum_two_mul_eq_newtonGirard_full {q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) :
    cotPowSum (2 * m) q =
      -(2 * m : ℝ) * (ckCoeff q (2 * m) : ℝ) -
        ∑ i ∈ Finset.Ico 1 (2 * m),
          (-1 : ℝ) ^ i * (ckCoeff q (2 * m - i) : ℝ) * cotPowSum i q := by
  let f : ↥(Finset.Ico 1 q) → ℝ := fun r ↦ Real.cot (Real.pi * r.1 / q)
  have hng := congrArg (MvPolynomial.aeval f)
    (MvPolynomial.psum_eq_mul_esymm_sub_sum ↥(Finset.Ico 1 q) ℝ (2 * m) (by omega))
  have hpsum : ∀ t : ℕ, MvPolynomial.aeval f (MvPolynomial.psum ↥(Finset.Ico 1 q) ℝ t) =
      cotPowSum t q := by
    intro t
    rw [MvPolynomial.psum, map_sum]
    simp_rw [map_pow, MvPolynomial.aeval_X]
    rw [cotPowSum_def]
    exact Finset.sum_coe_sort (Finset.Ico 1 q) (fun r ↦ (Real.cot (Real.pi * r / q)) ^ t)
  simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_natCast, map_sum, hpsum] at hng
  dsimp only [f] at hng
  simp_rw [aeval_esymm_cot_eq_ckCoeff hq] at hng
  have hlead : (-1 : ℝ) ^ (2 * m + 1) * ↑(2 * m) * (ckCoeff q (2 * m) : ℝ) =
      -(2 * m : ℝ) * (ckCoeff q (2 * m) : ℝ) := by
    rw [(odd_two_mul_add_one m).neg_one_pow]
    push_cast
    ring
  have hsum_eq :
      (∑ a ∈ (Finset.antidiagonal (2 * m)).filter (fun a ↦ a.1 ∈ Set.Ioo 0 (2 * m)),
        (-1 : ℝ) ^ a.1 * (ckCoeff q a.1 : ℝ) * cotPowSum a.2 q) =
      ∑ i ∈ Finset.Ico 1 (2 * m),
        (-1 : ℝ) ^ i * (ckCoeff q (2 * m - i) : ℝ) * cotPowSum i q := by
    refine Finset.sum_nbij' (fun a ↦ a.2) (fun i ↦ (2 * m - i, i)) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_antidiagonal, Set.mem_Ioo] at ha
      rw [Finset.mem_Ico]
      omega
    · intro i hi
      rw [Finset.mem_Ico] at hi
      rw [Finset.mem_filter, Finset.mem_antidiagonal, Set.mem_Ioo]
      exact ⟨by omega, ⟨by omega, by omega⟩⟩
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at ha
      ext <;> omega
    · intro i _
      rfl
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_antidiagonal, Set.mem_Ioo] at ha
      have ha1 : a.1 = 2 * m - a.2 := by omega
      have hsign : (-1 : ℝ) ^ (2 * m - a.2) = (-1 : ℝ) ^ a.2 := by
        have hadd : (2 * m - a.2) + a.2 = 2 * m := by omega
        calc
          (-1 : ℝ) ^ (2 * m - a.2)
              = (-1 : ℝ) ^ (2 * m - a.2) * ((-1 : ℝ) ^ a.2 * (-1 : ℝ) ^ a.2) := by
            rw [← pow_add, ← two_mul, (even_two_mul a.2).neg_one_pow, mul_one]
          _ = (-1 : ℝ) ^ (2 * m - a.2 + a.2) * (-1 : ℝ) ^ a.2 := by
            rw [← mul_assoc, ← pow_add]
          _ = (-1 : ℝ) ^ a.2 := by
            rw [hadd, (even_two_mul m).neg_one_pow, one_mul]
      rw [ha1, hsign]
  rw [hlead, hsum_eq] at hng
  exact hng

/-- Even-index Newton--Girard recurrence for `cotPowSum (2 * m) q`:
`P_{2m}(q) = -2m \sigma_{2m} - \sum_{j=1}^{m-1} \sigma_{2m-2j} P_{2j}(q)`. -/
theorem cotPowSum_two_mul_eq_newtonGirard {q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) :
    cotPowSum (2 * m) q =
      -(2 * m : ℝ) * (ckCoeff q (2 * m) : ℝ) -
        ∑ j ∈ Finset.Ico 1 m, (ckCoeff q (2 * m - 2 * j) : ℝ) * cotPowSum (2 * j) q := by
  rw [cotPowSum_two_mul_eq_newtonGirard_full hq hm]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 (2 * m)) Even]
  have hodd_zero :
      (∑ i ∈ (Finset.Ico 1 (2 * m)).filter (fun i ↦ ¬ Even i),
        (-1 : ℝ) ^ i * (ckCoeff q (2 * m - i) : ℝ) * cotPowSum i q) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hodd : Odd i := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hi).2
    rw [cotPowSum_odd_eq_zero hodd q, mul_zero]
  rw [hodd_zero, add_zero]
  refine Finset.sum_nbij' (fun i ↦ i / 2) (fun j ↦ 2 * j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter, Finset.mem_Ico] at hi
    obtain ⟨j, rfl⟩ := hi.2
    rw [Finset.mem_Ico]
    omega
  · intro j hj
    rw [Finset.mem_Ico] at hj
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, even_two_mul j⟩
  · intro i hi
    have heven := (Finset.mem_filter.mp hi).2
    exact Nat.two_mul_div_two_of_even heven
  · intro j _
    exact Nat.mul_div_right j zero_lt_two
  · intro i hi
    have heven := (Finset.mem_filter.mp hi).2
    rw [heven.neg_one_pow, one_mul, Nat.two_mul_div_two_of_even heven]

/-! ### Closed forms for `P_2(q)` and `P_4(q)` -/

/-- Exact rational formula for `(q.choose 3 : ℚ)`. -/
private theorem cast_choose_three (q : ℕ) :
    (q.choose 3 : ℚ) = (q : ℚ) * (q - 1) * (q - 2) / 6 := by
  rcases q with _ | _ | _ | q
  · norm_num
  · norm_num [Nat.choose_eq_zero_of_lt]
  · norm_num [Nat.choose_eq_zero_of_lt]
  · have hq3 : q + 1 + 1 + 1 = q + 3 := by omega
    rw [hq3]
    have hdesc : (q + 3).descFactorial 3 = (q + 1) * (q + 2) * (q + 3) := by
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]
      have h1 : q + 3 - 2 = q + 1 := by omega
      have h2 : q + 3 - 1 = q + 2 := by omega
      rw [h1, h2]
      ring
    have hch : 6 * (q + 3).choose 3 = (q + 1) * (q + 2) * (q + 3) := by
      have h := Nat.descFactorial_eq_factorial_mul_choose (q + 3) 3
      rw [show Nat.factorial 3 = 6 by decide, hdesc] at h
      exact h.symm
    have hmQ : (6 : ℚ) * ((q + 3).choose 3 : ℚ) = ((q + 1 : ℕ) : ℚ) * (q + 2) * (q + 3) := by
      exact_mod_cast hch
    rw [eq_div_iff (by norm_num), mul_comm, hmQ]
    push_cast
    ring

/-- Exact rational formula for `(q.choose 5 : ℚ)`. -/
private theorem cast_choose_five (q : ℕ) :
    (q.choose 5 : ℚ) = (q : ℚ) * (q - 1) * (q - 2) * (q - 3) * (q - 4) / 120 := by
  rcases q with _ | _ | _ | _ | _ | q
  · norm_num
  · norm_num [Nat.choose_eq_zero_of_lt]
  · norm_num [Nat.choose_eq_zero_of_lt]
  · norm_num [Nat.choose_eq_zero_of_lt]
  · norm_num [Nat.choose_eq_zero_of_lt]
  · have hq5 : q + 1 + 1 + 1 + 1 + 1 = q + 5 := by omega
    rw [hq5]
    have hdesc : (q + 5).descFactorial 5 =
        (q + 1) * (q + 2) * (q + 3) * (q + 4) * (q + 5) := by
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
        Nat.descFactorial_succ, Nat.descFactorial_one]
      have h1 : q + 5 - 4 = q + 1 := by omega
      have h2 : q + 5 - 3 = q + 2 := by omega
      have h3 : q + 5 - 2 = q + 3 := by omega
      have h4 : q + 5 - 1 = q + 4 := by omega
      rw [h1, h2, h3, h4]
      ring
    have hch : 120 * (q + 5).choose 5 =
        (q + 1) * (q + 2) * (q + 3) * (q + 4) * (q + 5) := by
      have h := Nat.descFactorial_eq_factorial_mul_choose (q + 5) 5
      rw [show Nat.factorial 5 = 120 by decide, hdesc] at h
      exact h.symm
    have hmQ : (120 : ℚ) * ((q + 5).choose 5 : ℚ) =
        ((q + 1 : ℕ) : ℚ) * (q + 2) * (q + 3) * (q + 4) * (q + 5) := by
      exact_mod_cast hch
    rw [eq_div_iff (by norm_num), mul_comm, hmQ]
    push_cast
    ring

/-- Explicit formula for `ckCoeff q 2` when `1 ≤ q`. -/
theorem ckCoeff_two {q : ℕ} (hq : 1 ≤ q) :
    ckCoeff q 2 = -((q : ℚ) - 1) * (q - 2) / 6 := by
  rw [ckCoeff_two_mul q 1, show 2 * 1 + 1 = 3 by rfl, cast_choose_three]
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hq0]

/-- Explicit formula for `ckCoeff q 4` when `1 ≤ q`. -/
theorem ckCoeff_four {q : ℕ} (hq : 1 ≤ q) :
    ckCoeff q 4 = ((q : ℚ) - 1) * (q - 2) * (q - 3) * (q - 4) / 120 := by
  rw [ckCoeff_two_mul q 2, show 2 * 2 + 1 = 5 by rfl, cast_choose_five]
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hq0]

/-- Closed formula `P_2(q) = \frac{1}{3} q^2 - q + \frac{2}{3}` for `1 ≤ q`. -/
theorem cotPowSum_two_eq {q : ℕ} (hq : 1 ≤ q) :
    cotPowSum 2 q = (1 / 3 : ℝ) * q ^ 2 - q + 2 / 3 := by
  have hng := cotPowSum_two_mul_eq_newtonGirard hq (by omega : 1 ≤ 1)
  simp only [mul_one, show Finset.Ico 1 1 = ∅ by decide, Finset.sum_empty, sub_zero] at hng
  rw [hng, ckCoeff_two hq]
  push_cast
  ring

/-- Closed formula `P_4(q) = \frac{1}{45} q^4 - \frac{4}{9} q^2 + q - \frac{26}{45}` for `1 ≤ q`.
-/
theorem cotPowSum_four_eq {q : ℕ} (hq : 1 ≤ q) :
    cotPowSum 4 q = (1 / 45 : ℝ) * q ^ 4 - (4 / 9 : ℝ) * q ^ 2 + q - 26 / 45 := by
  have hng := cotPowSum_two_mul_eq_newtonGirard hq (by omega : 1 ≤ 2)
  have hIco : Finset.Ico 1 2 = {1} := by decide
  rw [show 2 * 2 = 4 by rfl, hIco, Finset.sum_singleton] at hng
  rw [hng, show 4 - 2 * 1 = 2 by rfl, show 2 * 1 = 2 by rfl, ckCoeff_four hq, ckCoeff_two hq,
    cotPowSum_two_eq hq]
  push_cast
  ring

/-! ### Computable rational evaluator -/

/-- Computable rational-arithmetic evaluator for `P_k(q)` via the Newton--Girard recursion. -/
def cotPowSumRat (k q : ℕ) : ℚ :=
  if k = 0 then ((q - 1 : ℕ) : ℚ)
  else if Even k then
    -(k : ℚ) * ckCoeff q k -
      ∑ j ∈ (Finset.Ico 1 (k / 2)).attach,
        ckCoeff q (k - 2 * j.1) * cotPowSumRat (2 * j.1) q
  else 0
termination_by k
decreasing_by
  have hj := (Finset.mem_Ico.mp j.2).2
  omega

/-- Value of `cotPowSumRat 0 q`. -/
@[simp]
theorem cotPowSumRat_zero (q : ℕ) : cotPowSumRat 0 q = ((q - 1 : ℕ) : ℚ) := by
  rw [cotPowSumRat]
  simp

/-- Odd-index `cotPowSumRat` values vanish. -/
theorem cotPowSumRat_of_odd {k : ℕ} (hk : Odd k) (q : ℕ) : cotPowSumRat k q = 0 := by
  rw [cotPowSumRat]
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0] at hk
    exact (Nat.not_odd_zero) hk
  have hnot : ¬ Even k := Nat.not_even_iff_odd.mpr hk
  simp [hk0, hnot]

/-- All odd-degree `cotPowSumRat (2 * j + 1) q` vanish. -/
@[simp]
theorem cotPowSumRat_two_mul_add_one (j q : ℕ) : cotPowSumRat (2 * j + 1) q = 0 :=
  cotPowSumRat_of_odd (odd_two_mul_add_one j) q

/-- Unfolding equation for `cotPowSumRat (2 * m) q` when `1 ≤ m`. -/
theorem cotPowSumRat_two_mul {m : ℕ} (hm : 1 ≤ m) (q : ℕ) :
    cotPowSumRat (2 * m) q =
      -(2 * m : ℚ) * ckCoeff q (2 * m) -
        ∑ j ∈ Finset.Ico 1 m, ckCoeff q (2 * m - 2 * j) * cotPowSumRat (2 * j) q := by
  rw [cotPowSumRat]
  have h1 : 2 * m ≠ 0 := by omega
  have h2 : Even (2 * m) := even_two_mul m
  split_ifs with h0
  · exact absurd h0 h1
  · have hdiv : 2 * m / 2 = m := Nat.mul_div_right m zero_lt_two
    have hsum :
        (∑ j ∈ (Finset.Ico 1 (2 * m / 2)).attach,
          ckCoeff q (2 * m - 2 * j.1) * cotPowSumRat (2 * j.1) q) =
        ∑ j ∈ Finset.Ico 1 m, ckCoeff q (2 * m - 2 * j) * cotPowSumRat (2 * j) q := by
      rw [hdiv]
      exact Finset.sum_attach (Finset.Ico 1 m)
        (fun j ↦ ckCoeff q (2 * m - 2 * j) * cotPowSumRat (2 * j) q)
    rw [hsum]
    push_cast
    rfl

/-- Computable rational evaluator for `C_\sigma` at even `\sigma`. -/
def cotSumRat (σ : ℕ) : ℚ :=
  (-1 : ℚ) ^ (σ / 2) * (2 * cotPowSumRat σ (σ / 2) - cotPowSumRat σ σ)

/-- Definitional unfolding of `cotSumRat`. -/
theorem cotSumRat_def (σ : ℕ) :
    cotSumRat σ = (-1 : ℚ) ^ (σ / 2) * (2 * cotPowSumRat σ (σ / 2) - cotPowSumRat σ σ) := rfl

/-- At `q = 0`, `cotPowSumRat k 0 = 0` for all `k`. -/
@[simp]
theorem cotPowSumRat_zero_right (k : ℕ) : cotPowSumRat k 0 = 0 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · by_cases hk : Even k
    · obtain ⟨m, hm⟩ := hk
      have hm1 : 1 ≤ m := by omega
      rw [show k = 2 * m by omega, cotPowSumRat_two_mul hm1 0]
      simp
    · exact cotPowSumRat_of_odd (Nat.not_even_iff_odd.mp hk) 0

/-- Exact bridge `cotPowSum k q = (cotPowSumRat k q : ℝ)` for `1 ≤ q`. -/
theorem cotPowSum_eq_cotPowSumRat (k : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    cotPowSum k q = (cotPowSumRat k q : ℝ) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [cotPowSum_zero, cotPowSumRat_zero]
      norm_cast
    · by_cases hk : Even k
      · obtain ⟨m, hm⟩ := hk
        have hm1 : 1 ≤ m := by omega
        have hk_eq : k = 2 * m := by omega
        rw [hk_eq, cotPowSum_two_mul_eq_newtonGirard hq hm1, cotPowSumRat_two_mul hm1 q]
        push_cast
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Ico] at hj
        rw [ih (2 * j) (by omega)]
      · have hodd : Odd k := Nat.not_even_iff_odd.mp hk
        rw [cotPowSum_odd_eq_zero hodd q, cotPowSumRat_of_odd hodd q, Rat.cast_zero]

/-- Exact rational bridge for `cotSumReal` at any even `σ`. -/
theorem cotSumReal_eq_cotSumRat {σ : ℕ} (hσ : Even σ) :
    cotSumReal σ = (cotSumRat σ : ℝ) := by
  obtain ⟨m, hm⟩ := hσ
  have hσ_eq : σ = 2 * m := by omega
  rw [hσ_eq, cotSumReal_two_mul, cotSumRat_def, Nat.mul_div_right m zero_lt_two]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [cotPowSum_def]
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    rw [cotPowSum_eq_cotPowSumRat (2 * m) hm1,
      cotPowSum_eq_cotPowSumRat (2 * m) (by omega : 1 ≤ 2 * m)]
    push_cast
    rfl

/-- Exact rational bridge for `cotSum` at any even `σ`. -/
theorem cotSum_eq_cotSumRat {σ : ℕ} (hσ : Even σ) :
    cotSum σ = (cotSumRat σ : ℂ) := by
  rw [cotSum_eq_cotSumReal hσ, cotSumReal_eq_cotSumRat hσ]
  norm_cast

/-- Rational closed formula `cotPowSumRat 2 q = (1/3) q^2 - q + 2/3` for `1 ≤ q`. -/
theorem cotPowSumRat_two_eq {q : ℕ} (hq : 1 ≤ q) :
    cotPowSumRat 2 q = (1 / 3 : ℚ) * q ^ 2 - q + 2 / 3 := by
  apply Rat.cast_injective (α := ℝ)
  rw [← cotPowSum_eq_cotPowSumRat 2 hq, cotPowSum_two_eq hq]
  push_cast
  ring

/-- Rational closed formula `cotPowSumRat 4 q = (1/45) q^4 - (4/9) q^2 + q - 26/45` for `1 ≤ q`.
-/
theorem cotPowSumRat_four_eq {q : ℕ} (hq : 1 ≤ q) :
    cotPowSumRat 4 q = (1 / 45 : ℚ) * q ^ 4 - (4 / 9 : ℚ) * q ^ 2 + q - 26 / 45 := by
  apply Rat.cast_injective (α := ℝ)
  rw [← cotPowSum_eq_cotPowSumRat 4 hq, cotPowSum_four_eq hq]
  push_cast
  ring

/-! ### Fast kernel-reducible integer-pair evaluator for `decide` -/

/-- Normalize an integer-natural fraction `(n, d)` by dividing by `gcd(|n|, d)`. -/
def cotPairNorm (n : ℤ) (d : ℕ) : ℤ × ℕ :=
  if d = 0 then (0, 1)
  else
    let g := Int.gcd n d
    (n / g, d / g)

private theorem cotPairNorm_snd_ne_zero (n : ℤ) (d : ℕ) : (cotPairNorm n d).2 ≠ 0 := by
  rw [cotPairNorm]
  split_ifs with hd
  · decide
  · have hdZ : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd
    have hg_pos : 0 < Int.gcd n (d : ℤ) := Int.gcd_pos_of_ne_zero_right n hdZ
    have hgdvd : Int.gcd n (d : ℤ) ∣ d := Int.ofNat_dvd.mp (Int.gcd_dvd_right n (d : ℤ))
    have hg_le : Int.gcd n (d : ℤ) ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hgdvd
    exact (Nat.div_pos hg_le hg_pos).ne'

private theorem cotPairNorm_eq {n : ℤ} {d : ℕ} (hd : d ≠ 0) :
    ((cotPairNorm n d).1 : ℚ) / ((cotPairNorm n d).2 : ℚ) = (n : ℚ) / (d : ℚ) := by
  rw [cotPairNorm]
  split_ifs with hd0
  · exact absurd hd0 hd
  dsimp only
  set g : ℕ := Int.gcd n d
  have hdZ : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd
  have hg_pos : 0 < g := Int.gcd_pos_of_ne_zero_right n hdZ
  have hg_neQ : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  have hgdvd_n : (g : ℤ) ∣ n := Int.gcd_dvd_left n (d : ℤ)
  have hgdvd_d : g ∣ d := Int.ofNat_dvd.mp (Int.gcd_dvd_right n (d : ℤ))
  have hn_eq : n / (g : ℤ) * (g : ℤ) = n := Int.ediv_mul_cancel hgdvd_n
  have hd_eq : d / g * g = d := Nat.div_mul_cancel hgdvd_d
  have hnQ : ((n / (g : ℤ) : ℤ) : ℚ) * (g : ℚ) = (n : ℚ) := by exact_mod_cast hn_eq
  have hdQ : ((d / g : ℕ) : ℚ) * (g : ℚ) = (d : ℚ) := by exact_mod_cast hd_eq
  have hdgQ : ((d / g : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hgdvd_d) hg_pos).ne'
  calc
    ((n / (g : ℤ) : ℤ) : ℚ) / ((d / g : ℕ) : ℚ)
        = (((n / (g : ℤ) : ℤ) : ℚ) * g) / (((d / g : ℕ) : ℚ) * g) := by
      field_simp [hg_neQ, hdgQ]
    _ = (n : ℚ) / (d : ℚ) := by rw [hnQ, hdQ]

/-- Exact rational pair addition `(a.1 / a.2) + (b.1 / b.2)`. -/
def cotPairAdd (a b : ℤ × ℕ) : ℤ × ℕ :=
  cotPairNorm (a.1 * b.2 + b.1 * a.2) (a.2 * b.2)

/-- Exact rational pair subtraction `(a.1 / a.2) - (b.1 / b.2)`. -/
def cotPairSub (a b : ℤ × ℕ) : ℤ × ℕ :=
  cotPairNorm (a.1 * b.2 - b.1 * a.2) (a.2 * b.2)

/-- Exact rational pair multiplication `(a.1 / a.2) * (b.1 / b.2)`. -/
def cotPairMul (a b : ℤ × ℕ) : ℤ × ℕ :=
  cotPairNorm (a.1 * b.1) (a.2 * b.2)

private theorem cotPairAdd_snd_ne_zero (a b : ℤ × ℕ) : (cotPairAdd a b).2 ≠ 0 :=
  cotPairNorm_snd_ne_zero _ _

private theorem cotPairSub_snd_ne_zero (a b : ℤ × ℕ) : (cotPairSub a b).2 ≠ 0 :=
  cotPairNorm_snd_ne_zero _ _

private theorem cotPairMul_snd_ne_zero (a b : ℤ × ℕ) : (cotPairMul a b).2 ≠ 0 :=
  cotPairNorm_snd_ne_zero _ _

private theorem cotPairAdd_eq {a b : ℤ × ℕ} (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) :
    ((cotPairAdd a b).1 : ℚ) / (cotPairAdd a b).2 =
      (a.1 : ℚ) / a.2 + (b.1 : ℚ) / b.2 := by
  rw [cotPairAdd, cotPairNorm_eq (Nat.mul_ne_zero ha hb)]
  have haQ : (a.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha
  have hbQ : (b.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  push_cast
  field_simp [haQ, hbQ]

private theorem cotPairSub_eq {a b : ℤ × ℕ} (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) :
    ((cotPairSub a b).1 : ℚ) / (cotPairSub a b).2 =
      (a.1 : ℚ) / a.2 - (b.1 : ℚ) / b.2 := by
  rw [cotPairSub, cotPairNorm_eq (Nat.mul_ne_zero ha hb)]
  have haQ : (a.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha
  have hbQ : (b.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  push_cast
  field_simp [haQ, hbQ]

private theorem cotPairMul_eq {a b : ℤ × ℕ} (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) :
    ((cotPairMul a b).1 : ℚ) / (cotPairMul a b).2 =
      ((a.1 : ℚ) / a.2) * ((b.1 : ℚ) / b.2) := by
  rw [cotPairMul, cotPairNorm_eq (Nat.mul_ne_zero ha hb)]
  have haQ : (a.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha
  have hbQ : (b.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  push_cast
  field_simp [haQ, hbQ]

/-- Kernel-reducible `(num, den)` representation of `ckCoeff q j`. -/
def ckCoeffPair (q j : ℕ) : ℤ × ℕ :=
  if q = 0 then (0, 1)
  else if j % 2 = 0 then
    let c : ℕ := Nat.fast_choose q (j + 1)
    let num : ℤ := if (j / 2) % 2 = 0 then (c : ℤ) else -(c : ℤ)
    cotPairNorm num q
  else (0, 1)

private theorem ckCoeffPair_snd_ne_zero (q j : ℕ) : (ckCoeffPair q j).2 ≠ 0 := by
  rw [ckCoeffPair]
  split_ifs
  · dsimp; decide
  · exact cotPairNorm_snd_ne_zero _ _
  · exact cotPairNorm_snd_ne_zero _ _
  · dsimp; decide

private theorem ckCoeffPair_eq (q j : ℕ) :
    ((ckCoeffPair q j).1 : ℚ) / (ckCoeffPair q j).2 = ckCoeff q j := by
  rw [ckCoeffPair]
  split_ifs with hq0 hj2 hdiv2
  · subst hq0
    simp
  · rw [cotPairNorm_eq hq0]
    have hev : Even j := Nat.even_iff.mpr hj2
    have hdiv_ev : Even (j / 2) := Nat.even_iff.mpr hdiv2
    rw [ckCoeff_def]
    split_ifs
    rw [hdiv_ev.neg_one_pow, one_mul, Nat.fast_choose,
      ← Nat.choose_eq_descFactorial_div_factorial]
    push_cast
    rfl
  · rw [cotPairNorm_eq hq0]
    have hev : Even j := Nat.even_iff.mpr hj2
    have hdiv_odd : Odd (j / 2) := Nat.not_even_iff_odd.mp (by rw [Nat.even_iff]; exact hdiv2)
    rw [ckCoeff_def]
    split_ifs
    rw [hdiv_odd.neg_one_pow, neg_one_mul, Nat.fast_choose,
      ← Nat.choose_eq_descFactorial_div_factorial]
    push_cast
    ring
  · have hodd : ¬ Even j := by rw [Nat.even_iff]; exact hj2
    rw [ckCoeff_of_not_even q hodd]
    simp

/-- Dynamic-programming list of `(num, den)` pairs for `cotPowSumRat (2 * (i + 1)) q`
(`0 ≤ i < m`). -/
def cotPowSumPairDP (m q : ℕ) : List (ℤ × ℕ) :=
  Nat.rec [] (fun i acc ↦
    let k := 2 * (i + 1)
    let lead := cotPairMul (-(k : ℤ), 1) (ckCoeffPair q k)
    let sum := (acc.zipIdx 1).foldl
      (fun s (pj, j) ↦ cotPairAdd s (cotPairMul (ckCoeffPair q (k - 2 * j)) pj)) (0, 1)
    acc ++ [cotPairSub lead sum]) m

private theorem foldl_cotPairAdd_spec (f : ℕ → ℤ × ℕ) (hf : ∀ j, (f j).2 ≠ 0) :
    ∀ (l : List (ℤ × ℕ)) (a₀ : ℕ) (init : ℤ × ℕ),
      (∀ p ∈ l, p.2 ≠ 0) → init.2 ≠ 0 →
        let res := (l.zipIdx a₀).foldl (fun s (pj, j) ↦ cotPairAdd s (cotPairMul (f j) pj)) init
        res.2 ≠ 0 ∧
        (res.1 : ℚ) / res.2 = (init.1 : ℚ) / init.2 +
          ∑ t ∈ Finset.range l.length,
            ((f (a₀ + t)).1 : ℚ) / (f (a₀ + t)).2 *
              ((l.getD t (0, 1)).1 : ℚ) / (l.getD t (0, 1)).2
  | [], a₀, init, _, hinit => by simp [hinit]
  | p :: ps, a₀, init, hl, hinit => by
    have hp : p.2 ≠ 0 := hl p (by simp)
    have hps : ∀ q ∈ ps, q.2 ≠ 0 := fun q hq ↦ hl q (by simp [hq])
    let next := cotPairAdd init (cotPairMul (f a₀) p)
    have hnext_ne : next.2 ≠ 0 := cotPairAdd_snd_ne_zero _ _
    have ih := foldl_cotPairAdd_spec f hf ps (a₀ + 1) next hps hnext_ne
    simp only [List.zipIdx_cons, List.foldl_cons, List.length_cons]
    refine ⟨ih.1, ?_⟩
    rw [ih.2, Finset.sum_range_succ']
    have hnext_eq : (next.1 : ℚ) / next.2 =
        (init.1 : ℚ) / init.2 + ((f a₀).1 : ℚ) / (f a₀).2 * (p.1 : ℚ) / p.2 := by
      dsimp [next]
      rw [cotPairAdd_eq hinit (cotPairMul_snd_ne_zero _ _), cotPairMul_eq (hf a₀) hp]
      ring
    have hcomm (t : ℕ) : a₀ + 1 + t = a₀ + (t + 1) := by omega
    rw [hnext_eq]
    simp only [hcomm, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero]
    ring

private theorem cotPowSumPairDP_spec (m q : ℕ) :
    (cotPowSumPairDP m q).length = m ∧
    (∀ p ∈ cotPowSumPairDP m q, p.2 ≠ 0) ∧
    (∀ i < m,
      (((cotPowSumPairDP m q).getD i (0, 1)).1 : ℚ) / ((cotPowSumPairDP m q).getD i (0, 1)).2 =
        cotPowSumRat (2 * (i + 1)) q) := by
  induction m with
  | zero =>
    simp [cotPowSumPairDP]
  | succ m ih =>
    rcases ih with ⟨hlen, hnz, hval⟩
    let k := 2 * (m + 1)
    let lead := cotPairMul (-(k : ℤ), 1) (ckCoeffPair q k)
    let sum := ((cotPowSumPairDP m q).zipIdx 1).foldl
      (fun s (pj, j) ↦ cotPairAdd s (cotPairMul (ckCoeffPair q (k - 2 * j)) pj)) (0, 1)
    let last := cotPairSub lead sum
    have hdp_eq : cotPowSumPairDP (m + 1) q = cotPowSumPairDP m q ++ [last] := rfl
    have hlead_ne : lead.2 ≠ 0 := cotPairMul_snd_ne_zero _ _
    have hfold := foldl_cotPairAdd_spec (fun j ↦ ckCoeffPair q (k - 2 * j))
      (fun j ↦ ckCoeffPair_snd_ne_zero q _) (cotPowSumPairDP m q) 1 (0, 1) hnz (by decide)
    have hsum_ne : sum.2 ≠ 0 := hfold.1
    have hlast_ne : last.2 ≠ 0 := cotPairSub_snd_ne_zero _ _
    refine ⟨?_, ?_, ?_⟩
    · rw [hdp_eq, List.length_append, hlen, List.length_singleton]
    · intro p hp
      rw [hdp_eq, List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact hnz p hp
      · exact hlast_ne
    · intro i hi
      rw [hdp_eq]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with him | hieq
      · have him' : i < (cotPowSumPairDP m q).length := by rw [hlen]; exact him
        have hget : (cotPowSumPairDP m q ++ [last]).getD i (0, 1) =
            (cotPowSumPairDP m q).getD i (0, 1) := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_left him']
        rw [hget]
        exact hval i him
      · have hle : (cotPowSumPairDP m q).length ≤ m := by rw [hlen]
        have hget : (cotPowSumPairDP m q ++ [last]).getD m (0, 1) = last := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hle, hlen, Nat.sub_self]
          rfl
        rw [hieq, hget]
        have hlast_eq : (last.1 : ℚ) / last.2 = (lead.1 : ℚ) / lead.2 - (sum.1 : ℚ) / sum.2 :=
          cotPairSub_eq hlead_ne hsum_ne
        have hlead_eq : (lead.1 : ℚ) / lead.2 = -(k : ℚ) * ckCoeff q k := by
          dsimp [lead]
          rw [cotPairMul_eq (by simp) (ckCoeffPair_snd_ne_zero q k), ckCoeffPair_eq]
          simp
        have hsum_eq : (sum.1 : ℚ) / sum.2 =
            ∑ j ∈ Finset.Ico 1 (m + 1), ckCoeff q (k - 2 * j) * cotPowSumRat (2 * j) q := by
          have h1 := hfold.2
          dsimp only at h1
          rw [hlen] at h1
          change (sum.1 : ℚ) / sum.2 = _ at h1
          rw [h1, show ((0 : ℤ) : ℚ) / ((1 : ℕ) : ℚ) = 0 by simp, zero_add]
          refine Finset.sum_nbij' (fun t ↦ t + 1) (fun j ↦ j - 1) ?_ ?_ ?_ ?_ ?_
          · intro t ht
            rw [Finset.mem_range] at ht
            rw [Finset.mem_Ico]
            omega
          · intro j hj
            rw [Finset.mem_Ico] at hj
            rw [Finset.mem_range]
            omega
          · intro _ _; omega
          · intro j hj
            rw [Finset.mem_Ico] at hj
            omega
          · intro t ht
            rw [Finset.mem_range] at ht
            rw [show 1 + t = t + 1 by omega, mul_div_assoc, ckCoeffPair_eq, hval t ht]
        rw [hlast_eq, hlead_eq, hsum_eq, cotPowSumRat_two_mul (by omega : 1 ≤ m + 1) q]
        dsimp [k]
        push_cast
        rfl

/-- Kernel-reducible `(num, den)` evaluator for `cotPowSumRat k q`. -/
def cotPowSumPair (k q : ℕ) : ℤ × ℕ :=
  if k = 0 then (((q - 1 : ℕ) : ℤ), 1)
  else if k % 2 = 0 then (cotPowSumPairDP (k / 2) q).getD (k / 2 - 1) (0, 1)
  else (0, 1)

/-- Kernel-reducible `(num, den)` evaluator for `cotSumRat σ`. -/
def cotSumPair (σ : ℕ) : ℤ × ℕ :=
  let sgn : ℤ := if (σ / 2) % 2 = 0 then 1 else -1
  cotPairMul (sgn, 1)
    (cotPairSub (cotPairMul (2, 1) (cotPowSumPair σ (σ / 2))) (cotPowSumPair σ σ))

private theorem cotPowSumPair_snd_ne_zero (k q : ℕ) : (cotPowSumPair k q).2 ≠ 0 := by
  rw [cotPowSumPair]
  split_ifs with hk0 hk2
  · dsimp; decide
  · have hspec := cotPowSumPairDP_spec (k / 2) q
    have hk_pos : 0 < k / 2 := by omega
    have hlt : k / 2 - 1 < (cotPowSumPairDP (k / 2) q).length := by omega
    have hmem :
        (cotPowSumPairDP (k / 2) q).getD (k / 2 - 1) (0, 1) ∈ cotPowSumPairDP (k / 2) q := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      exact List.getElem_mem hlt
    exact hspec.2.1 _ hmem
  · dsimp; decide

/-- Exact agreement between `cotPowSumRat` and `cotPowSumPair`. -/
theorem cotPowSumRat_eq_div (k q : ℕ) :
    cotPowSumRat k q = ((cotPowSumPair k q).1 : ℚ) / ((cotPowSumPair k q).2 : ℚ) := by
  rw [cotPowSumPair]
  split_ifs with hk0 hk2
  · subst hk0
    simp
  · have hev : Even k := Nat.even_iff.mpr hk2
    have hm_pos : 0 < k / 2 := by omega
    have hspec := (cotPowSumPairDP_spec (k / 2) q).2.2 (k / 2 - 1) (by omega)
    rw [show 2 * (k / 2 - 1 + 1) = k by omega] at hspec
    exact hspec.symm
  · have hodd : Odd k := Nat.not_even_iff_odd.mp (by rw [Nat.even_iff]; exact hk2)
    rw [cotPowSumRat_of_odd hodd q]
    simp

/-- Exact agreement between `cotSumRat` and `cotSumPair`, allowing `decide` + `norm_num`
evaluation of `cotSumRat σ`. -/
theorem cotSumRat_eq_div (σ : ℕ) :
    cotSumRat σ = ((cotSumPair σ).1 : ℚ) / ((cotSumPair σ).2 : ℚ) := by
  rw [cotSumPair]
  let sgn : ℤ := if (σ / 2) % 2 = 0 then 1 else -1
  have h1 := cotPowSumPair_snd_ne_zero σ (σ / 2)
  have h2 := cotPowSumPair_snd_ne_zero σ σ
  have hm := cotPairMul_eq (a := (2, 1)) (by simp) h1
  have hs := cotPairSub_eq (cotPairMul_snd_ne_zero (2, 1) (cotPowSumPair σ (σ / 2))) h2
  have htot := cotPairMul_eq (a := (sgn, 1)) (by simp)
    (cotPairSub_snd_ne_zero (cotPairMul (2, 1) (cotPowSumPair σ (σ / 2))) (cotPowSumPair σ σ))
  rw [htot, hs, hm, ← cotPowSumRat_eq_div σ (σ / 2), ← cotPowSumRat_eq_div σ σ, cotSumRat_def]
  dsimp only [sgn]
  simp only [Int.cast_ite, Int.cast_one, Int.cast_neg, Nat.cast_one, div_one, Int.cast_ofNat]
  split_ifs with h
  · have hev : Even (σ / 2) := Nat.even_iff.mpr h
    rw [hev.neg_one_pow]
  · have hodd : Odd (σ / 2) := Nat.not_even_iff_odd.mp (by rw [Nat.even_iff]; exact h)
    rw [hodd.neg_one_pow]

end Papers.arxiv_2610_02806
