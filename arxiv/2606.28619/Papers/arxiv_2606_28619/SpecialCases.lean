module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Axel Schulze-Halberg, "Derivative of the
   Jacobi polynomials with respect to their order and applications to indefinite integration",
   arXiv:2606.28619 (v1), https://arxiv.org/abs/2606.28619. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2606_28619.Defs
public import Papers.arxiv_2606_28619.OrderDerivative

import PaperLib.Analysis.OrthogonalPolynomials.JacobiShift
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerParamDeriv
import PaperLib.Analysis.SpecialFunctions.InverseBinomialArcsin
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Special Cases and Orthogonal Polynomial Extensions for `arXiv:2606.28619v1`

Proves the polynomial reduction of `jacobiOrderExt` at nonnegative integer order, the finite
Pochhammer sum representation of Jacobi polynomials, the three elementary `n = 0` specializations
of `jacobiOrderDeriv`, the alternative hypergeometric representation `jacobiOrderExtAlt` for
non-integer `b`, and the integer-order evaluations and order derivatives of the Gegenbauer,
Legendre, and Chebyshev extensions.

## Main declarations

- `Papers.arxiv_2606_28619.jacobiOrderExt_natCast_eq_jacobiPoly`: agreement of
  `jacobiOrderExt a b n x` with `(Polynomial.jacobiPoly ℝ a b n).eval x`.
- `Papers.arxiv_2606_28619.jacobiPoly_eval_eq_paper_sum`: finite Pochhammer expansion of
  `(Polynomial.jacobiPoly ℝ a b n).eval x`.
- `Papers.arxiv_2606_28619.jacobiOrderDeriv_zero_neg_sub_three`,
  `Papers.arxiv_2606_28619.jacobiOrderDeriv_zero_one_one`,
  `Papers.arxiv_2606_28619.jacobiOrderDeriv_zero_neg_half_half`: elementary `n = 0` formulas.
- `Papers.arxiv_2606_28619.jacobiOrderExtAlt_natCast_eq`: agreement of `jacobiOrderExtAlt` with
  `jacobiOrderExt` at nonnegative integer order for non-integer `b`.
- `Papers.arxiv_2606_28619.gegenbauerOrderExt_natCast_eq`,
  `Papers.arxiv_2606_28619.hasDerivAt_gegenbauerOrderExt_natCast`,
  `Papers.arxiv_2606_28619.legendreOrderExt_natCast_eq`,
  `Papers.arxiv_2606_28619.hasDerivAt_legendreOrderExt_natCast`,
  `Papers.arxiv_2606_28619.chebyshevTOrderExt_natCast_eq`,
  `Papers.arxiv_2606_28619.hasDerivAt_chebyshevTOrderExt_natCast`,
  `Papers.arxiv_2606_28619.chebyshevUOrderExt_natCast_eq`,
  `Papers.arxiv_2606_28619.hasDerivAt_chebyshevUOrderExt_natCast`: Section 4 polynomial
  reductions and order derivatives.

## Source correspondence

- `jac_par.tex` (`arXiv:2606.28619v1`):
  - Section 2, lines 93, 98 (finite Pochhammer sum and hypergeometric extension).
  - Section 2, lines 226, 231–232, 237–238 (elementary `n = 0` specializations).
  - Section 4, lines 358, 365, 369–372, 378, 382–383, 388, 392–395, 400, 404–409.

## Formalization Notes

- In `jac_par.tex` (Section 2, line 232), the logarithm in `jacobiOrderDeriv_zero_one_one` is
  printed as `\log((1-x)/2)` instead of `\log((1+x)/2)` (which is positive on `(-1, 3)` and
  agrees with lines 337–338).
- In `jac_par.tex` (Section 4, line 358), the single-term hypergeometric
  representation around `(1 + x)/2` holds at nonnegative integer orders `\mu = n \in \mathbb{N}`
  rather than general non-integer real orders `\mu`.
- In `jac_par.tex` (Section 4, lines 392 and 405), the Chebyshev order-derivative formulas place
  `P_n^{(±1/2, ±1/2)}(x)` instead of `P_n^{(±1/2, ±1/2)}(1)` in the denominator.
-/

public section

namespace Papers.arxiv_2606_28619

open scoped BigOperators Nat Topology
open Finset Real Hypergeometric Polynomial Filter

/-! ### 1. Polynomial Bridges at Nonnegative Integer Order -/

private lemma ascPochhammer_eval_eq_factorial_mul_choose (y : ℝ) (k : ℕ) :
    (ascPochhammer ℝ k).eval y = (k ! : ℝ) * Ring.choose (y + k - 1) k := by
  have h1 : (k ! : ℝ) * Ring.multichoose y k = (ascPochhammer ℕ k).smeval y := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer y k
  rw [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1
  exact h1.symm

private lemma gamma_add_one_natCast_div_eq_choose {a : ℝ}
    (ha : ∀ m : ℕ, a + 1 ≠ -(m : ℝ)) (n : ℕ) :
    Real.Gamma (a + n + 1) / (Real.Gamma (n + 1) * Real.Gamma (a + 1)) =
      Ring.choose (a + n) n := by
  have hgam_n : Real.Gamma ((n : ℝ) + 1) = (n ! : ℝ) := Real.Gamma_nat_eq_factorial n
  have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpoch := gamma_add_natCast_div_eq_ascPochhammer ha n
  rw [show a + 1 + (n : ℝ) = a + (n : ℝ) + 1 by ring] at hpoch
  rw [div_mul_eq_div_div_swap, hpoch, hgam_n, ascPochhammer_eval_eq_factorial_mul_choose,
    show a + 1 + (n : ℝ) - 1 = a + (n : ℝ) by ring, mul_div_cancel_left₀ _ hn_ne]

/-- At nonnegative integer order `n`, `jacobiOrderExt a b n x` evaluates the classical Jacobi
polynomial `(Polynomial.jacobiPoly ℝ a b n).eval x` whenever `a + 1 ∉ {0, -1, -2, ...}`. -/
theorem jacobiOrderExt_natCast_eq_jacobiPoly (a b : ℝ) (n : ℕ)
    (ha : ∀ m : ℕ, a + 1 ≠ -(m : ℝ)) (x : ℝ) :
    jacobiOrderExt a b n x = (Polynomial.jacobiPoly ℝ a b n).eval x := by
  have hα : ∀ k < n, a + 1 + (k : ℝ) ≠ 0 := fun k _ hk ↦
    ha k (by linear_combination hk)
  rw [jacobiOrderExt_def, Polynomial.jacobiPoly_eval_eq_ordinaryHypergeometric a b n hα x,
    gamma_add_one_natCast_div_eq_choose ha n,
    show (n : ℝ) + a + b + 1 = a + b + (n : ℝ) + 1 by ring]

/-- Explicit finite Pochhammer sum formula for `(Polynomial.jacobiPoly ℝ a b n).eval x`. -/
theorem jacobiPoly_eval_eq_paper_sum (a b : ℝ) (n : ℕ) (x : ℝ) :
    (Polynomial.jacobiPoly ℝ a b n).eval x =
      (n ! : ℝ)⁻¹ * ∑ k ∈ range (n + 1),
        ((ascPochhammer ℝ k).eval (-(n : ℝ)) *
          (ascPochhammer ℝ k).eval (a + b + n + 1) *
          (ascPochhammer ℝ (n - k)).eval (a + k + 1) / (k ! : ℝ)) *
          ((1 - x) / 2) ^ k := by
  rw [Polynomial.jacobiPoly_eq_sum_sub_one, eval_finsetSum, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hneg : (ascPochhammer ℝ k).eval (-(n : ℝ)) =
      (-1 : ℝ) ^ k * (n.descFactorial k : ℝ) := by
    rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial]
  have hdesc : (n.descFactorial k : ℝ) * ((n - k)! : ℝ) = (n ! : ℝ) := by
    exact_mod_cast (by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (k !),
        Nat.choose_mul_factorial_mul_factorial hkn] : n.descFactorial k * (n - k)! = n !)
  have hb_poch : (ascPochhammer ℝ k).eval (a + b + (n : ℝ) + 1) =
      (k ! : ℝ) * Ring.choose ((n : ℝ) + a + b + k) k := by
    rw [ascPochhammer_eval_eq_factorial_mul_choose]
    congr 2; ring
  have ha_poch : (ascPochhammer ℝ (n - k)).eval (a + (k : ℝ) + 1) =
      ((n - k)! : ℝ) * Ring.choose (a + (n : ℝ)) (n - k) := by
    rw [ascPochhammer_eval_eq_factorial_mul_choose, Nat.cast_sub hkn]
    congr 2; ring
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one]
  rw [show (2 : ℝ)⁻¹ * (x - 1) = -((1 - x) / 2) by ring, neg_pow, hneg, hb_poch, ha_poch]
  have hscalar : Ring.choose (a + (n : ℝ)) (n - k) * Ring.choose ((n : ℝ) + a + b + k) k *
      (-1 : ℝ) ^ k =
      (n ! : ℝ)⁻¹ * (((-1 : ℝ) ^ k * (n.descFactorial k : ℝ)) *
        ((k ! : ℝ) * Ring.choose ((n : ℝ) + a + b + k) k) *
        (((n - k)! : ℝ) * Ring.choose (a + (n : ℝ)) (n - k)) / (k ! : ℝ)) := by
    have h1 : (((-1 : ℝ) ^ k * (n.descFactorial k : ℝ)) *
        ((k ! : ℝ) * Ring.choose ((n : ℝ) + a + b + k) k) *
        (((n - k)! : ℝ) * Ring.choose (a + (n : ℝ)) (n - k))) =
        (k ! : ℝ) * (((n.descFactorial k : ℝ) * ((n - k)! : ℝ)) *
          (Ring.choose (a + (n : ℝ)) (n - k) * Ring.choose ((n : ℝ) + a + b + k) k *
            (-1 : ℝ) ^ k)) := by ring
    rw [h1, hdesc, mul_div_cancel_left₀ _ hk_ne, ← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]
  linear_combination (((1 - x) / 2) ^ k) * hscalar

/-! ### 2. Section 2 Elementary Special Cases at `n = 0` -/

private lemma ordinaryHypergeometric_zero_left (b c z : ℝ) :
    ordinaryHypergeometric 0 b c z = 1 := by
  simp only [ordinaryHypergeometric_eq_tsum]
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    have h0 : (ascPochhammer ℝ k).eval (0 : ℝ) = 0 := by
      simpa using ascPochhammer_eval_neg_natCast_of_lt (R := ℝ) (Nat.pos_of_ne_zero hk)
    simp [h0]

private lemma jacobiOrderDeriv_zero_eq {a b : ℝ}
    (ha : ∀ m : ℕ, a + 1 ≠ -(m : ℝ)) (x : ℝ) :
    jacobiOrderDeriv a b 0 x =
      Real.digamma (a + 1) + Real.eulerMascheroniConstant -
        (a + b + 1) * (1 - x) / (2 * (a + 1)) *
          generalized ![1, 1, a + b + 2] ![2, a + 2] ((1 - x) / 2) := by
  have hgam : Real.Gamma (a + 1) ≠ 0 := Real.Gamma_ne_zero ha
  rw [jacobiOrderDeriv_def]
  dsimp only
  simp only [Nat.cast_zero, add_zero, zero_add, Real.Gamma_one, mul_one, div_self hgam,
    one_mul, Real.digamma_one, sub_neg_eq_add, Icc_eq_empty (by omega : ¬ 1 ≤ 0), sum_empty,
    zero_sub, ascPochhammer_zero, eval_one, ascPochhammer_one, eval_X, pow_one,
    Nat.factorial_one, Nat.cast_one, mul_zero, neg_zero]
  rw [show 1 + a = a + 1 by ring, ordinaryHypergeometric_zero_left, mul_one,
    show 2 + a + b = a + b + 2 by ring, div_self hgam]
  ring

/-- Section 2 polynomial-plus-digamma specialization at `n = 0, a = -b - 3`. -/
theorem jacobiOrderDeriv_zero_neg_sub_three (b : ℝ)
    (hb : ∀ m : ℕ, -b - 2 ≠ -(m : ℝ)) (x : ℝ) :
    jacobiOrderDeriv (-b - 3) b 0 x =
      (x - 1) * (5 + 4 * b - x) / (4 * (b + 1) * (b + 2)) +
        Real.eulerMascheroniConstant + Real.digamma (-b - 2) := by
  have ha : ∀ m : ℕ, (-b - 3) + 1 ≠ -(m : ℝ) := fun m h ↦
    hb m (by linear_combination h)
  have hb1 : b + 1 ≠ 0 := fun h ↦ hb 1 (by push_cast; linarith)
  have hb2 : b + 2 ≠ 0 := fun h ↦ hb 0 (by push_cast; linarith)
  rw [jacobiOrderDeriv_zero_eq ha x]
  have hpar1 : (-b - 3) + 1 = -b - 2 := by ring
  have hpar2 : (-b - 3) + b + 1 = -2 := by ring
  have hpar3 : (-b - 3) + b + 2 = -(1 : ℕ) := by push_cast; ring
  have hpar4 : (-b - 3) + 2 = -b - 1 := by ring
  rw [hpar1, hpar2, hpar3, hpar4,
    ← terminatingGeneralized_eq_generalized (m := 1) (i₀ := 2) _ _ (by simp),
    terminatingGeneralized_def, sum_range_succ, sum_range_one, generalizedCoeff_zero,
    generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Nat.cast_one, ascPochhammer_one, eval_X, pow_one, mul_one,
    Nat.factorial_one, one_mul]
  have hden1 : -b - 1 = -(b + 1) := by ring
  have hden2 : -b - 2 = -(b + 2) := by ring
  rw [hden1, hden2]
  field_simp [hb1, hb2]
  ring

private lemma ascPochhammer_two_eq (k : ℕ) :
    (ascPochhammer ℝ k).eval (2 : ℝ) = ((k : ℝ) + 1) * (k ! : ℝ) := by
  induction k with
  | zero => simp
  | succ m ih => rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]; push_cast; ring

private lemma ascPochhammer_three_eq (k : ℕ) :
    (ascPochhammer ℝ k).eval (3 : ℝ) = ((k : ℝ) + 1) * ((k : ℝ) + 2) / 2 * (k ! : ℝ) := by
  induction k with
  | zero => simp
  | succ m ih => rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]; push_cast; ring

private lemma ascPochhammer_four_eq (k : ℕ) :
    (ascPochhammer ℝ k).eval (4 : ℝ) =
      ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) / 6 * (k ! : ℝ) := by
  induction k with
  | zero => simp; norm_num
  | succ m ih => rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]; push_cast; ring

private lemma generalized_one_one_four_eq {z : ℝ} (hz : |z| < 1) (hz0 : z ≠ 0) :
    generalized ![1, 1, 4] ![2, 3] z =
      (1 / 3 : ℝ) * (1 - z)⁻¹ + (2 / 3 : ℝ) * (-Real.log (1 - z) / z) := by
  have hcoeff : ∀ k : ℕ, generalizedCoeff ![1, 1, 4] ![2, 3] z k =
      (1 / 3 : ℝ) * z ^ k + (2 / 3 : ℝ) * (z ^ (k + 1) / ((k : ℝ) + 1)) / z := by
    intro k
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
    have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, ascPochhammer_eval_one, ascPochhammer_two_eq, ascPochhammer_three_eq,
      ascPochhammer_four_eq, pow_succ]
    field_simp [hfac, hk1, hk2, hz0]
    ring
  rw [generalized_def]
  simp_rw [hcoeff]
  have hs1 := (summable_geometric_of_abs_lt_one hz).mul_left (1 / 3 : ℝ)
  have hs2 : Summable (fun k : ℕ ↦ (2 / 3 : ℝ) * (z ^ (k + 1) / ((k : ℝ) + 1)) / z) := by
    simpa [mul_div_assoc] using
      ((Real.hasSum_pow_div_log_of_abs_lt_one hz).summable.mul_left (2 / 3 : ℝ)).div_const z
  rw [hs1.tsum_add hs2, tsum_mul_left, tsum_geometric_of_abs_lt_one hz, tsum_div_const,
    tsum_mul_left, (Real.hasSum_pow_div_log_of_abs_lt_one hz).tsum_eq]
  ring

/-- Section 2 logarithmic specialization at `n = 0, a = b = 1` on `(-1, 3)` (with the corrected
logarithm argument `(1 + x) / 2` in place of the misprinted `(1 - x) / 2` on line 232). -/
theorem jacobiOrderDeriv_zero_one_one {x : ℝ} (hx : x ∈ Set.Ioo (-1) 3) :
    jacobiOrderDeriv 1 1 0 x = (1 + 3 * x) / (2 * (x + 1)) + Real.log ((1 + x) / 2) := by
  have ha : ∀ m : ℕ, (1 : ℝ) + 1 ≠ -(m : ℝ) := fun m h ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [jacobiOrderDeriv_zero_eq ha x]
  have hdig2 : Real.digamma ((1 : ℝ) + 1) = -Real.eulerMascheroniConstant + 1 := by
    rw [Real.digamma_apply_add_one (fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]),
      Real.digamma_one, div_one]
  rw [hdig2, show -Real.eulerMascheroniConstant + 1 + Real.eulerMascheroniConstant = 1 by ring,
    show (1 : ℝ) + 1 + 1 = 3 by norm_num, show (1 : ℝ) + 1 + 2 = 4 by norm_num,
    show (1 : ℝ) + 2 = 3 by norm_num, show (2 : ℝ) * ((1 : ℝ) + 1) = 4 by norm_num]
  set z : ℝ := (1 - x) / 2
  have hz : |z| < 1 := by
    rw [abs_lt]
    dsimp only [z]
    constructor <;> linarith [hx.1, hx.2]
  have hx1 : 1 + x ≠ 0 := by linarith [hx.1]
  by_cases hz0 : z = 0
  · have hx_eq : x = 1 := by dsimp only [z] at hz0; linarith
    rw [hz0, generalized_zero, hx_eq]
    norm_num
  · rw [generalized_one_one_four_eq hz hz0]
    have hx1' : 1 - x ≠ 0 := fun h ↦ hz0 (by dsimp only [z]; linarith)
    have h1z : 1 - z = (1 + x) / 2 := by dsimp only [z]; ring
    have h34 : (3 : ℝ) * (1 - x) / 4 = (3 / 2 : ℝ) * z := by dsimp only [z]; ring
    rw [h34, h1z]
    dsimp only [z]
    field_simp [hx1, hx1']
    linear_combination -(3 * x + 1) * mul_inv_cancel₀ hx1

private lemma digamma_one_half_eq :
    Real.digamma (1 / 2) = -2 * Real.log 2 - Real.eulerMascheroniConstant := by
  apply Complex.ofReal_injective
  rw [← Complex.digamma_ofReal]
  push_cast
  rw [Complex.digamma_one_half, Complex.ofReal_log (by norm_num)]
  push_cast
  rfl

private lemma ascPochhammer_three_halves_mul_eq (k : ℕ) :
    (2 : ℝ) ^ (2 * k) * (k ! : ℝ) * (ascPochhammer ℝ k).eval (3 / 2 : ℝ) =
      ((2 * k + 1)! : ℝ) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, show 2 * (m + 1) = 2 * m + 2 by omega,
      pow_add, Nat.factorial_succ (2 * m + 1 + 1), Nat.factorial_succ (2 * m + 1),
      Nat.factorial_succ m]
    push_cast
    have hstep : (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ 2 *
        (((m : ℝ) + 1) * (m ! : ℝ)) * ((ascPochhammer ℝ m).eval (3 / 2 : ℝ) * (3 / 2 + (m : ℝ))) =
        (((2 * m + 1 : ℕ) : ℝ) + 1 + 1) * (((2 * m + 1 : ℕ) : ℝ) + 1) *
          ((2 : ℝ) ^ (2 * m) * (m ! : ℝ) * (ascPochhammer ℝ m).eval (3 / 2 : ℝ)) := by
      push_cast; ring
    rw [hstep, ih]
    push_cast; ring

private lemma four_pow_le_mul_centralBinom (m : ℕ) :
    (4 : ℝ) ^ m ≤ (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) := by
  have hsum : ∑ j ∈ range (2 * m + 1), (2 * m).choose j = 2 ^ (2 * m) :=
    Nat.sum_range_choose (2 * m)
  have hle : 2 ^ (2 * m) ≤ (2 * m + 1) * (2 * m).choose m := by
    calc 2 ^ (2 * m) = ∑ j ∈ range (2 * m + 1), (2 * m).choose j := hsum.symm
      _ ≤ ∑ _j ∈ range (2 * m + 1), (2 * m).choose m :=
          sum_le_sum fun j _ ↦ by
            simpa [Nat.mul_div_right m (by norm_num : 0 < 2)] using Nat.choose_le_middle j (2 * m)
      _ = (2 * m + 1) * (2 * m).choose m := by simp
  have hreal : ((2 : ℝ) ^ (2 * m)) ≤ (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) := by
    exact_mod_cast hle
  rwa [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num] at hreal

private lemma tsum_pow_div_mul_centralBinom_eq {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    (∑' k : ℕ, (4 * z) ^ (k + 1) / (((k : ℝ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℝ))) =
      2 * Real.sqrt z / Real.sqrt (1 - z) * Real.arcsin (Real.sqrt z) := by
  set r : ℝ := (z + 1) / 2
  have hz0 : 0 ≤ z := hz.1.le
  have hr_pos : 0 < r := by dsimp only [r]; linarith [hz.1]
  have hr_lt : r < 1 := by dsimp only [r]; linarith [hz.2]
  have hz_mem : z ∈ Set.Ioo (0 : ℝ) r := ⟨hz.1, by dsimp only [r]; linarith [hz.2]⟩
  let f : ℕ → ℝ → ℝ := fun k t ↦
    (4 * t) ^ (k + 1) / (((k + 1 : ℝ) ^ 2) * ((2 * (k + 1)).choose (k + 1) : ℝ))
  let f' : ℕ → ℝ → ℝ := fun k t ↦
    4 * (4 * t) ^ k / (((k : ℝ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℝ))
  let maj : ℕ → ℝ := fun k ↦ 3 * r ^ k
  have hmaj : Summable maj := (summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left 3
  have hf_deriv : ∀ k : ℕ, ∀ t ∈ Set.Ioo (0 : ℝ) r, HasDerivAt (f k) (f' k t) t := by
    intro k t _
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hcho : ((2 * (k + 1)).choose (k + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hpow : HasDerivAt (fun u : ℝ ↦ (4 * u) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (4 * t) ^ k * 4) t :=
      (hasDerivAt_pow (k + 1) (4 * t)).comp t
        ((hasDerivAt_id t).const_mul 4 |>.congr_deriv (by ring))
    refine (hpow.div_const (((k + 1 : ℝ) ^ 2) * ((2 * (k + 1)).choose (k + 1) : ℝ))).congr_deriv ?_
    dsimp only [f']
    push_cast
    field_simp [hk1, hcho]
  have hf_bound : ∀ k : ℕ, ∀ t ∈ Set.Ioo (0 : ℝ) r, ‖f' k t‖ ≤ maj k := by
    intro k t ht
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hcho_pos : (0 : ℝ) < ((2 * (k + 1)).choose (k + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h4le := four_pow_le_mul_centralBinom (k + 1)
    have hrat : (4 : ℝ) ^ (k + 1) / (((k : ℝ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℝ)) ≤ 3 := by
      rw [div_le_iff₀ (mul_pos hk1_pos hcho_pos)]
      have h2k3 : 2 * ((k + 1 : ℕ) : ℝ) + 1 ≤ 3 * ((k : ℝ) + 1) := by push_cast; linarith
      calc (4 : ℝ) ^ (k + 1) ≤ (2 * ((k + 1 : ℕ) : ℝ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℝ) :=
            h4le
        _ ≤ 3 * ((k : ℝ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℝ) :=
            mul_le_mul_of_nonneg_right h2k3 hcho_pos.le
        _ = 3 * (((k : ℝ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℝ)) := by ring
    rw [Real.norm_of_nonneg (by
      dsimp only [f']
      exact div_nonneg (mul_nonneg (by norm_num) (pow_nonneg (mul_nonneg (by norm_num) ht.1.le) k))
        (mul_pos hk1_pos hcho_pos).le)]
    dsimp only [f', maj]
    calc 4 * (4 * t) ^ k / (((k : ℝ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℝ))
        = ((4 : ℝ) ^ (k + 1) / (((k : ℝ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℝ))) * t ^ k := by
          rw [mul_pow, pow_succ']; ring
      _ ≤ 3 * r ^ k :=
          mul_le_mul hrat (pow_le_pow_left₀ ht.1.le ht.2.le k) (pow_nonneg ht.1.le k) (by norm_num)
  have hf_sum0 : Summable (fun k : ℕ ↦ f k z) := by
    refine hmaj.of_nonneg_of_le (fun k ↦ by dsimp only [f]; positivity) fun k ↦ ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hden_pos : (0 : ℝ) < ((k : ℝ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℝ) :=
      mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
    have h1 : f k z ≤ z * f' k z := by
      dsimp only [f, f']
      have hpos : 0 ≤ (4 * z) ^ (k + 1) /
          (((k : ℝ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℝ)) :=
        div_nonneg (pow_nonneg (by linarith) (k + 1)) hden_pos.le
      calc (4 * z) ^ (k + 1) / (((k + 1 : ℝ) ^ 2) * ((2 * (k + 1)).choose (k + 1) : ℝ))
          = ((4 * z) ^ (k + 1) / (((k : ℝ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℝ))) /
              ((k : ℝ) + 1) := by field_simp [hden_pos.ne']
        _ ≤ ((4 * z) ^ (k + 1) / (((k : ℝ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℝ))) / 1 :=
            div_le_div_of_nonneg_left hpos (by norm_num) hk1
        _ = z * (4 * (4 * z) ^ k / (((k : ℝ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℝ))) := by
            rw [pow_succ']; ring
    have hb := hf_bound k z hz_mem
    have hf'_nn : 0 ≤ f' k z := by
      dsimp only [f']; exact div_nonneg (by positivity) hden_pos.le
    rw [Real.norm_of_nonneg hf'_nn] at hb
    calc f k z ≤ z * f' k z := h1
      _ ≤ 1 * maj k := mul_le_mul hz.2.le hb hf'_nn zero_le_one
      _ = maj k := one_mul _
  have htsum := hasDerivAt_tsum_of_isPreconnected hmaj isOpen_Ioo isPreconnected_Ioo
    hf_deriv hf_bound hz_mem hf_sum0 hz_mem
  have heq_on : Set.EqOn (fun t : ℝ ↦ ∑' k : ℕ, f k t)
      (fun t : ℝ ↦ 2 * (Real.arcsin (Real.sqrt t)) ^ 2) (Set.Ioo (0 : ℝ) r) := by
    intro t ht
    have ht_lt : t < 1 := lt_trans ht.2 hr_lt
    have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht.1
    have hsq_lt : Real.sqrt t < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt ht.1.le ht_lt
    have hasin_pos : 0 < Real.arcsin (Real.sqrt t) := Real.arcsin_pos.mpr hsq_pos
    have hasin_lt : Real.arcsin (Real.sqrt t) < Real.pi / 2 :=
      Real.arcsin_lt_pi_div_two.mpr hsq_lt
    have hsin : 4 * Real.sin ((2 * Real.arcsin (Real.sqrt t)) / 2) ^ 2 = 4 * t := by
      rw [mul_div_cancel_left₀ _ (by norm_num),
        Real.sin_arcsin (by linarith) hsq_lt.le, Real.sq_sqrt ht.1.le]
    have hs := Real.tsum_pow_div_sq_mul_centralBinom_eq
      (θ := 2 * Real.arcsin (Real.sqrt t)) ⟨by linarith, by linarith⟩
    rw [hsin] at hs
    calc ∑' k : ℕ, f k t = (2 * Real.arcsin (Real.sqrt t)) ^ 2 / 2 := hs
      _ = 2 * (Real.arcsin (Real.sqrt t)) ^ 2 := by ring
  have hrhs_deriv : HasDerivAt (fun t : ℝ ↦ 2 * (Real.arcsin (Real.sqrt t)) ^ 2)
      (2 * Real.arcsin (Real.sqrt z) / (Real.sqrt z * Real.sqrt (1 - z))) z := by
    have hsq_d : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt z)) z := by
      have h := Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (x := z) (Or.inl hz.1.ne')
      simp_rw [← Real.sqrt_eq_rpow] at h
      refine h.congr_deriv ?_
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hz0,
        ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, div_div]
    have hsq_lt : Real.sqrt z < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hz0 hz.2
    have hsq_pos : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz.1
    have hasin_d : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - (Real.sqrt z) ^ 2)) (Real.sqrt z) :=
      Real.hasDerivAt_arcsin (by linarith) hsq_lt.ne
    have hcomp : HasDerivAt (fun t : ℝ ↦ Real.arcsin (Real.sqrt t))
        (1 / Real.sqrt (1 - z) * (1 / (2 * Real.sqrt z))) z := by
      simpa [Function.comp_def, Real.sq_sqrt hz0] using hasin_d.comp z hsq_d
    have hpow2 : HasDerivAt (fun t : ℝ ↦ 2 * (Real.arcsin (Real.sqrt t)) ^ 2)
        (2 * (2 * (Real.arcsin (Real.sqrt z)) ^ 1 *
          (1 / Real.sqrt (1 - z) * (1 / (2 * Real.sqrt z))))) z :=
      (hcomp.pow 2).const_mul 2
    refine hpow2.congr_deriv ?_
    have hsz_ne : Real.sqrt z ≠ 0 := hsq_pos.ne'
    have hs1z_ne : Real.sqrt (1 - z) ≠ 0 := (Real.sqrt_pos.mpr (by linarith [hz.2])).ne'
    simp only [pow_one]
    field_simp [hsz_ne, hs1z_ne]
  have huniq := htsum.unique
    (hrhs_deriv.congr_of_eventuallyEq (heq_on.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hz_mem)))
  have hmul_z := congrArg (fun v : ℝ ↦ z * v) huniq
  rw [← tsum_mul_left] at hmul_z
  have hterm_z : ∀ k : ℕ, z * f' k z =
      (4 * z) ^ (k + 1) / (((k : ℝ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℝ)) := by
    intro k; dsimp only [f']; rw [pow_succ']; ring
  simp_rw [hterm_z] at hmul_z
  rw [hmul_z]
  have hsz_ne : Real.sqrt z ≠ 0 := (Real.sqrt_pos.mpr hz.1).ne'
  have hs1z_ne : Real.sqrt (1 - z) ≠ 0 := (Real.sqrt_pos.mpr (by linarith [hz.2])).ne'
  calc z * (2 * Real.arcsin (Real.sqrt z) / (Real.sqrt z * Real.sqrt (1 - z)))
      = (Real.sqrt z) ^ 2 *
          (2 * Real.arcsin (Real.sqrt z) / (Real.sqrt z * Real.sqrt (1 - z))) := by
        rw [Real.sq_sqrt hz0]
    _ = 2 * Real.sqrt z / Real.sqrt (1 - z) * Real.arcsin (Real.sqrt z) := by
        field_simp [hsz_ne, hs1z_ne]

/-- Section 2 inverse-trigonometric specialization at `n = 0, a = -1/2, b = 1/2` on `(-1, 1)`. -/
theorem jacobiOrderDeriv_zero_neg_half_half {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    jacobiOrderDeriv (-(1 / 2)) (1 / 2) 0 x =
      2 * (x - 1) / Real.sqrt (1 - x ^ 2) * Real.arcsin (Real.sqrt ((1 - x) / 2)) - Real.log 4 := by
  have ha : ∀ m : ℕ, -(1 / 2 : ℝ) + 1 ≠ -(m : ℝ) := fun m h ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [jacobiOrderDeriv_zero_eq ha x]
  have hpar : -(1 / 2 : ℝ) + 1 = 1 / 2 ∧ -(1 / 2 : ℝ) + 1 / 2 + 1 = 1 ∧
      -(1 / 2 : ℝ) + 1 / 2 + 2 = 2 ∧ -(1 / 2 : ℝ) + 2 = 3 / 2 := by
    norm_num
  rw [hpar.1, hpar.2.1, hpar.2.2.1, hpar.2.2.2, digamma_one_half_eq]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  set z : ℝ := (1 - x) / 2
  have hz_mem : z ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp only [z]; linarith [hx.2],
    by dsimp only [z]; linarith [hx.1]⟩
  have hterm : ∀ k : ℕ,
      (1 * (1 - x) / (2 * (1 / 2 : ℝ))) * generalizedCoeff ![1, 1, 2] ![2, 3 / 2] z k =
        (4 * z) ^ (k + 1) / (((k : ℝ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℝ)) := by
    intro k
    have h2 : (ascPochhammer ℝ k).eval (2 : ℝ) = ((k + 1)! : ℝ) := by
      rw [ascPochhammer_two_eq, Nat.factorial_succ]; push_cast; ring
    have hcho : ((2 * (k + 1)).choose (k + 1) : ℝ) * (((k + 1)! : ℝ) ^ 2) =
        ((2 * (k + 1))! : ℝ) := by
      have hsub : 2 * (k + 1) - (k + 1) = k + 1 := by omega
      have hnat := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 2 * (k + 1) by omega)
      rw [hsub, mul_assoc, ← sq] at hnat
      exact_mod_cast hnat
    have hpoch_ne : (ascPochhammer ℝ k).eval (3 / 2 : ℝ) ≠ 0 :=
      ne_of_gt (ascPochhammer_pos (S := ℝ) k (3 / 2) (by norm_num))
    have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1_ne : ((k + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
    have hcho_ne : ((2 * (k + 1)).choose (k + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have h4pow : (4 * z) ^ (k + 1) = (2 : ℝ) ^ (2 * k) * 4 * z ^ (k + 1) := by
      rw [mul_pow, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul,
        show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
    have h2kfac : ((2 * (k + 1))! : ℝ) = (2 * ((k : ℝ) + 1)) * ((2 * k + 1)! : ℝ) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hk1fac : ((k + 1)! : ℝ) = ((k : ℝ) + 1) * (k ! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, ascPochhammer_eval_one, h2]
    rw [show 1 * (1 - x) / (2 * (1 / 2 : ℝ)) = 2 * z by dsimp only [z]; ring, h4pow]
    field_simp [hpoch_ne, hk_ne, hk1_ne, hcho_ne]
    calc 2 * z * (k ! : ℝ) * z ^ k * ((k : ℝ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℝ)
        = (2 * z ^ (k + 1) *
            (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1)! : ℝ) ^ 2)) /
            ((k + 1)! : ℝ) := by rw [pow_succ', hk1fac]; field_simp [hk1_ne]
      _ = (ascPochhammer ℝ k).eval (3 / 2 : ℝ) * (2 : ℝ) ^ (2 * k) * 4 * z ^ (k + 1) := by
          rw [hcho, h2kfac, ← ascPochhammer_three_halves_mul_eq k, hk1fac]
          field_simp [hk1_ne]; ring
  simp only [generalized_def, ← tsum_mul_left]
  simp_rw [hterm]
  rw [tsum_pow_div_mul_centralBinom_eq hz_mem, hlog4]
  have h1x2 : Real.sqrt (1 - x ^ 2) = 2 * Real.sqrt z * Real.sqrt (1 - z) := by
    have harg : 1 - x ^ 2 = (2 * Real.sqrt z * Real.sqrt (1 - z)) ^ 2 := by
      calc 1 - x ^ 2 = 4 * z * (1 - z) := by dsimp only [z]; ring
        _ = 4 * (Real.sqrt z) ^ 2 * (Real.sqrt (1 - z)) ^ 2 := by
            rw [Real.sq_sqrt hz_mem.1.le, Real.sq_sqrt (by linarith [hz_mem.2])]
        _ = (2 * Real.sqrt z * Real.sqrt (1 - z)) ^ 2 := by ring
    rw [harg, Real.sqrt_sq (by positivity)]
  have hsz_ne : Real.sqrt z ≠ 0 := (Real.sqrt_pos.mpr hz_mem.1).ne'
  have hs1z_ne : Real.sqrt (1 - z) ≠ 0 := (Real.sqrt_pos.mpr (by linarith [hz_mem.2])).ne'
  rw [h1x2, show 2 * (x - 1) = -4 * z by dsimp only [z]; ring]
  have hpref_eq : -4 * z / (2 * Real.sqrt z * Real.sqrt (1 - z)) =
      -(2 * Real.sqrt z / Real.sqrt (1 - z)) := by
    calc -4 * z / (2 * Real.sqrt z * Real.sqrt (1 - z))
        = -4 * (Real.sqrt z) ^ 2 / (2 * Real.sqrt z * Real.sqrt (1 - z)) := by
          rw [Real.sq_sqrt hz_mem.1.le]
      _ = -(2 * Real.sqrt z / Real.sqrt (1 - z)) := by field_simp [hsz_ne, hs1z_ne]; ring
  rw [hpref_eq]; ring

/-! ### 3. Section 4 Alternative Representation for Non-Integer `b` -/

private lemma gamma_neg_div_eq_neg_one_pow_mul_choose {b : ℝ}
    (hb : ∀ k : ℤ, b ≠ k) (n : ℕ) :
    Real.Gamma (-b) / (Real.Gamma (n + 1) * Real.Gamma (-n - b)) =
      (-1 : ℝ) ^ n * Ring.choose (b + n) n := by
  have hnb_reg : ∀ m : ℕ, -n - b ≠ -(m : ℝ) := fun m h ↦
    hb ((m : ℤ) - (n : ℤ)) (by push_cast; linarith)
  have hgam_nb : Real.Gamma (-n - b) ≠ 0 := Real.Gamma_ne_zero hnb_reg
  have hgam_n : Real.Gamma ((n : ℝ) + 1) = (n ! : ℝ) := Real.Gamma_nat_eq_factorial n
  have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpoch := gamma_add_natCast_div_eq_ascPochhammer hnb_reg n
  rw [show -n - b + (n : ℝ) = -b by ring] at hpoch
  have hneg_poch : (ascPochhammer ℝ n).eval (-n - b) =
      (-1 : ℝ) ^ n * (ascPochhammer ℝ n).eval (b + 1) := by
    cases n with
    | zero => simp
    | succ m =>
      rw [show -((m + 1 : ℕ) : ℝ) - b = -(b + 1 + (m : ℝ)) by push_cast; ring,
        ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_ascPochhammer]
      congr 2; push_cast; ring
  rw [div_mul_eq_div_div_swap, hpoch, hneg_poch, hgam_n,
    ascPochhammer_eval_eq_factorial_mul_choose, show b + 1 + (n : ℝ) - 1 = b + (n : ℝ) by ring]
  field_simp [hn_ne]

/-- At nonnegative integer order `n`, `jacobiOrderExtAlt a b n x` equals
`(Polynomial.jacobiPoly ℝ a b n).eval x` whenever `b ∉ ℤ` (including at negative integers `a`). -/
theorem jacobiOrderExtAlt_natCast_eq_jacobiPoly (a b : ℝ) (n : ℕ)
    (hb : ∀ k : ℤ, b ≠ k) (x : ℝ) :
    jacobiOrderExtAlt a b n x = (Polynomial.jacobiPoly ℝ a b n).eval x := by
  have hβ : ∀ k < n, b + 1 + (k : ℝ) ≠ 0 := fun k _ hk ↦
    hb (-1 - (k : ℤ)) (by push_cast; linarith)
  rw [jacobiOrderExtAlt_def, gamma_neg_div_eq_neg_one_pow_mul_choose hb n,
    show (1 + x) / 2 = (1 - -x) / 2 by ring,
    show a + b + (n : ℝ) + 1 = (n : ℝ) + b + a + 1 by ring, mul_assoc,
    ← Polynomial.jacobiPoly_eval_eq_ordinaryHypergeometric b a n hβ (-x),
    Polynomial.jacobiPoly_eval_neg, ← mul_assoc, ← pow_add,
    show n + n = 2 * n by omega, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Agreement of the alternative hypergeometric representation `jacobiOrderExtAlt` with
`jacobiOrderExt` at nonnegative integer order `n` when `a + 1 ∉ {0, -1, ...}` and `b ∉ ℤ`. -/
theorem jacobiOrderExtAlt_natCast_eq (a b : ℝ) (n : ℕ)
    (ha : ∀ m : ℕ, a + 1 ≠ -(m : ℝ)) (hb : ∀ k : ℤ, b ≠ k) (x : ℝ) :
    jacobiOrderExtAlt a b n x = jacobiOrderExt a b n x := by
  rw [jacobiOrderExtAlt_natCast_eq_jacobiPoly a b n hb x,
    jacobiOrderExt_natCast_eq_jacobiPoly a b n ha x]

/-! ### 4. Order Derivatives of `jacobiOrderExt` and Section 4 Orthogonal Polynomials -/

private lemma choose_add_sub_one_ne_zero {r : ℝ} (hr : 0 < r) (n : ℕ) :
    Ring.choose (r + (n : ℝ) - 1) n ≠ 0 := by
  have hpos := ascPochhammer_pos (S := ℝ) n r hr
  rw [ascPochhammer_eval_eq_factorial_mul_choose] at hpos
  exact (pos_of_mul_pos_right hpos (Nat.cast_nonneg _)).ne'

private lemma gamma_gegenbauer_ratio_eq {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Real.Gamma (2 * a + (n : ℝ)) * Real.Gamma (a + 1 / 2) /
        (Real.Gamma (2 * a) * Real.Gamma (a + (n : ℝ) + 1 / 2)) =
      (ascPochhammer ℝ n).eval (2 * a) / (ascPochhammer ℝ n).eval (a + 1 / 2) := by
  have h2a : ∀ m : ℕ, 2 * a ≠ -(m : ℝ) := fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have ha12 : ∀ m : ℕ, a + 1 / 2 ≠ -(m : ℝ) := fun m h ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hgam1 := gamma_add_natCast_div_eq_ascPochhammer h2a n
  have hgam2 := gamma_add_natCast_div_eq_ascPochhammer ha12 n
  rw [show a + 1 / 2 + (n : ℝ) = a + (n : ℝ) + 1 / 2 by ring] at hgam2
  have hden1 : Real.Gamma (2 * a) ≠ 0 := Real.Gamma_ne_zero h2a
  have hden2 : Real.Gamma (a + 1 / 2) ≠ 0 := Real.Gamma_ne_zero ha12
  have hden3 : Real.Gamma (a + (n : ℝ) + 1 / 2) ≠ 0 := Real.Gamma_ne_zero fun m h ↦
    ha12 (m + n) (by push_cast; linarith)
  rw [← hgam1, ← hgam2]
  field_simp [hden1, hden2, hden3]

/-- At nonnegative integer order `n`, `gegenbauerOrderExt a n x` evaluates the classical
Gegenbauer polynomial `(Polynomial.gegenbauerPoly ℝ a n).eval x` for `0 < a`. -/
theorem gegenbauerOrderExt_natCast_eq {a : ℝ} (ha : 0 < a) (n : ℕ) (x : ℝ) :
    gegenbauerOrderExt a n x = (Polynomial.gegenbauerPoly ℝ a n).eval x := by
  have ha' : ∀ m : ℕ, (a - 1 / 2) + 1 ≠ -(m : ℝ) := fun m h ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [gegenbauerOrderExt_def, jacobiOrderExt_natCast_eq_jacobiPoly _ _ n ha' x,
    Polynomial.gegenbauerPoly_eq_C_mul_jacobiPoly ha n, eval_mul, eval_C]
  congr 1
  rw [show a + (n : ℝ) + 1 / 2 = a + (n : ℝ) + 1 / 2 by rfl, gamma_gegenbauer_ratio_eq ha n,
    ascPochhammer_eval_eq_factorial_mul_choose, ascPochhammer_eval_eq_factorial_mul_choose]
  have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hcho_ne : Ring.choose ((n : ℝ) + a - 1 / 2) n ≠ 0 := by
    rw [show (n : ℝ) + a - 1 / 2 = a + 1 / 2 + (n : ℝ) - 1 by ring]
    exact choose_add_sub_one_ne_zero (by linarith) n
  rw [show 2 * a + (n : ℝ) - 1 = (n : ℝ) + 2 * a - 1 by ring,
    show a + 1 / 2 + (n : ℝ) - 1 = (n : ℝ) + a - 1 / 2 by ring]
  field_simp [hn_ne, hcho_ne]

/-- Section 4 order derivative of the Gegenbauer extension `gegenbauerOrderExt a μ x` at
nonnegative integer order `n` for `0 < a` and `x ∈ (-1, 1)`. -/
theorem hasDerivAt_gegenbauerOrderExt_natCast {a : ℝ} (ha : 0 < a) (n : ℕ)
    {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    HasDerivAt (fun μ ↦ gegenbauerOrderExt a μ x)
      (((ascPochhammer ℝ n).eval (2 * a) *
          (Real.digamma (2 * a + n) - Real.digamma (a + n + 1 / 2)) /
          (ascPochhammer ℝ n).eval (a + 1 / 2)) *
        (Polynomial.jacobiPoly ℝ (a - 1 / 2) (a - 1 / 2) n).eval x +
        ((ascPochhammer ℝ n).eval (2 * a) / (ascPochhammer ℝ n).eval (a + 1 / 2)) *
          jacobiOrderDeriv (a - 1 / 2) (a - 1 / 2) n x) n := by
  have ha' : ∀ m : ℕ, (a - 1 / 2) + 1 ≠ -(m : ℝ) := fun m h ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hpref : HasDerivAt
      (fun μ : ℝ ↦ Real.Gamma (2 * a + μ) * Real.Gamma (a + 1 / 2) /
        (Real.Gamma (2 * a) * Real.Gamma (a + μ + 1 / 2)))
      ((ascPochhammer ℝ n).eval (2 * a) *
        (Real.digamma (2 * a + n) - Real.digamma (a + n + 1 / 2)) /
        (ascPochhammer ℝ n).eval (a + 1 / 2)) n := by
    have h1 := ((Real.hasDerivAt_Gamma_div_Gamma_add (x := 2 * a + (n : ℝ)) (c := 1 / 2 - a)
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (by linarith [Nat.cast_nonneg (α := ℝ) n])).comp (n : ℝ)
      ((hasDerivAt_id (n : ℝ)).const_add (2 * a))).mul_const
      (Real.Gamma (a + 1 / 2) / Real.Gamma (2 * a))
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun μ ↦ ?_)).congr_deriv ?_
    · dsimp only [Function.comp_apply, id]
      rw [show 2 * a + μ + (1 / 2 - a) = a + μ + 1 / 2 by ring]; ring
    · simp only [mul_one, show 2 * a + (n : ℝ) + (1 / 2 - a) = a + (n : ℝ) + 1 / 2 by ring]
      have hp2_ne : (ascPochhammer ℝ n).eval (a + 1 / 2) ≠ 0 :=
        (ascPochhammer_pos n (a + 1 / 2) (by linarith)).ne'
      calc Real.Gamma (2 * a + (n : ℝ)) / Real.Gamma (a + (n : ℝ) + 1 / 2) *
            (Real.digamma (2 * a + (n : ℝ)) - Real.digamma (a + (n : ℝ) + 1 / 2)) *
            (Real.Gamma (a + 1 / 2) / Real.Gamma (2 * a))
          = (Real.Gamma (2 * a + (n : ℝ)) * Real.Gamma (a + 1 / 2) /
              (Real.Gamma (2 * a) * Real.Gamma (a + (n : ℝ) + 1 / 2))) *
              (Real.digamma (2 * a + (n : ℝ)) - Real.digamma (a + (n : ℝ) + 1 / 2)) := by ring
        _ = (ascPochhammer ℝ n).eval (2 * a) / (ascPochhammer ℝ n).eval (a + 1 / 2) *
              (Real.digamma (2 * a + (n : ℝ)) - Real.digamma (a + (n : ℝ) + 1 / 2)) := by
            rw [gamma_gegenbauer_ratio_eq ha n]
        _ = _ := by field_simp [hp2_ne]
  have hjac := hasDerivAt_jacobiOrderExt_natCast (a := a - 1 / 2) (b := a - 1 / 2)
    ⟨hx.1, by linarith [hx.2]⟩ ha' n
    (fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) j])
  refine ((hpref.mul hjac).congr_of_eventuallyEq (Eventually.of_forall fun μ ↦ ?_)).congr_deriv ?_
  · dsimp only [Pi.mul_apply]; rw [gegenbauerOrderExt_def]
  · rw [gamma_gegenbauer_ratio_eq ha n, jacobiOrderExt_natCast_eq_jacobiPoly _ _ n ha' x]

private lemma legendre_eq_jacobiPoly_zero_zero (n : ℕ) :
    Polynomial.legendre n = Polynomial.jacobiPoly ℝ 0 0 n := by
  have hreg : ∀ k < n, (k : ℝ) + (n : ℝ) + 0 + 0 + 1 ≠ 0 := fun k _ ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) n]
  have hode : (1 - X ^ 2) * (Polynomial.legendre n).derivative.derivative +
      (C ((0 : ℝ) - 0) - C ((0 : ℝ) + 0 + 2) * X) * (Polynomial.legendre n).derivative +
      C ((n : ℝ) * ((n : ℝ) + 0 + 0 + 1)) * Polynomial.legendre n = 0 := by
    have hleg := Polynomial.legendre_ode n
    rw [Function.iterate_succ_apply', Function.iterate_one] at hleg
    rw [sub_self, map_zero, zero_sub, show (0 : ℝ) + 0 + 2 = 2 by norm_num,
      show (n : ℝ) + 0 + 0 + 1 = (n : ℝ) + 1 by ring]
    linear_combination hleg
  have huniq := Polynomial.eq_C_mul_jacobiPoly_of_ode (K := ℝ) 0 0 n hreg
    (Polynomial.natDegree_legendre n).le hode
  have hev := congrArg (eval (1 : ℝ)) huniq
  simp only [Polynomial.legendre_eval_one, eval_mul, eval_C, Polynomial.eval_one_jacobiPoly,
    zero_add, Ring.choose_natCast, Nat.choose_self, Nat.cast_one, mul_one] at hev
  rw [huniq, ← hev, map_one, one_mul]

/-- At nonnegative integer order `n`, `legendreOrderExt n x` evaluates the classical Legendre
polynomial `(Polynomial.legendre n).eval x`. -/
theorem legendreOrderExt_natCast_eq (n : ℕ) (x : ℝ) :
    legendreOrderExt n x = (Polynomial.legendre n).eval x := by
  rw [legendreOrderExt_def,
    jacobiOrderExt_natCast_eq_jacobiPoly 0 0 n
      (fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]) x,
    legendre_eq_jacobiPoly_zero_zero n]

/-- Section 4 order derivative of the Legendre extension `legendreOrderExt μ x` at nonnegative
integer order `n` for `x ∈ (-1, 1)`. -/
theorem hasDerivAt_legendreOrderExt_natCast (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    HasDerivAt (fun μ ↦ legendreOrderExt μ x) (jacobiOrderDeriv 0 0 n x) n := by
  have hjac := hasDerivAt_jacobiOrderExt_natCast (a := 0) (b := 0) ⟨hx.1, by linarith [hx.2]⟩
    (fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]) n
    (fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) j])
  simpa only [legendreOrderExt_def] using hjac

/-- At nonnegative integer order `n`, `chebyshevTOrderExt n x` evaluates the Chebyshev polynomial
of the first kind `(Polynomial.Chebyshev.T ℝ n).eval x`. -/
theorem chebyshevTOrderExt_natCast_eq (n : ℕ) (x : ℝ) :
    chebyshevTOrderExt n x = (Polynomial.Chebyshev.T ℝ n).eval x := by
  have ha : ∀ m : ℕ, -(1 / 2 : ℝ) + 1 ≠ -(m : ℝ) := fun m h ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [chebyshevTOrderExt_def, jacobiOrderExt_natCast_eq_jacobiPoly _ _ n ha x,
    jacobiOrderExt_natCast_eq_jacobiPoly _ _ n ha 1, Polynomial.eval_one_jacobiPoly,
    Polynomial.Chebyshev.T_eq_C_inv_choose_mul_jacobiPoly ℝ n, eval_mul, eval_C, div_eq_inv_mul]

/-- Section 4 order derivative of the first-kind Chebyshev extension `chebyshevTOrderExt μ x`
at nonnegative integer order `n` for `x ∈ (-1, 1)` (repaired with `jacobiOrderExt (-1/2) (-1/2) n 1`
in the denominator of the first term). -/
theorem hasDerivAt_chebyshevTOrderExt_natCast (n : ℕ) (x : ℝ) (hx : x ∈ Set.Ioo (-1) 1) :
    HasDerivAt (fun μ ↦ chebyshevTOrderExt μ x)
      (jacobiOrderDeriv (-(1 / 2)) (-(1 / 2)) n x /
          jacobiOrderExt (-(1 / 2)) (-(1 / 2)) n 1 -
        jacobiOrderExt (-(1 / 2)) (-(1 / 2)) n x /
          (jacobiOrderExt (-(1 / 2)) (-(1 / 2)) n 1) ^ 2 *
          jacobiOrderDeriv (-(1 / 2)) (-(1 / 2)) n 1) n := by
  have ha : ∀ m : ℕ, -(1 / 2 : ℝ) + 1 ≠ -(m : ℝ) := fun m h ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hab : ∀ j < n, -(1 / 2 : ℝ) + -(1 / 2 : ℝ) + (n : ℝ) + 1 + j ≠ 0 := fun j hj ↦ by
    have hjn : (j : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hj
    linarith
  have hf := hasDerivAt_jacobiOrderExt_natCast (a := -(1 / 2)) (b := -(1 / 2))
    ⟨hx.1, by linarith [hx.2]⟩ ha n hab
  have hg := hasDerivAt_jacobiOrderExt_natCast (a := -(1 / 2)) (b := -(1 / 2)) (x := 1)
    ⟨by norm_num, by norm_num⟩ ha n hab
  have hg_ne : jacobiOrderExt (-(1 / 2)) (-(1 / 2)) n 1 ≠ 0 := by
    rw [jacobiOrderExt_natCast_eq_jacobiPoly _ _ n ha 1, Polynomial.eval_one_jacobiPoly,
      show -(1 / 2 : ℝ) + (n : ℝ) = 1 / 2 + (n : ℝ) - 1 by ring]
    exact choose_add_sub_one_ne_zero (by norm_num) n
  refine ((hf.div hg hg_ne).congr_of_eventuallyEq (Eventually.of_forall fun μ ↦ ?_)).congr_deriv ?_
  · dsimp only [Pi.div_apply]
    rw [chebyshevTOrderExt_def]
  · field_simp [hg_ne]

private lemma chebyshevU_eq_C_mul_jacobiPoly (n : ℕ) :
    Polynomial.Chebyshev.U ℝ (n : ℤ) =
      C (((n : ℝ) + 1) * (Ring.choose ((n : ℝ) + 1 / 2) n)⁻¹) *
        Polynomial.jacobiPoly ℝ (1 / 2) (1 / 2) n := by
  rw [← Polynomial.gegenbauerPoly_one_eq_chebyshevU,
    Polynomial.gegenbauerPoly_eq_C_mul_jacobiPoly zero_lt_one n]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    show (n : ℝ) + 2 * 1 - 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
    Ring.choose_natCast, Nat.choose_succ_self_right,
    show (n : ℝ) + 1 - 1 / 2 = (n : ℝ) + 1 / 2 by ring, div_eq_mul_inv]
  push_cast
  rfl

/-- At nonnegative integer order `n`, `chebyshevUOrderExt n x` evaluates the Chebyshev polynomial
of the second kind `(Polynomial.Chebyshev.U ℝ n).eval x`. -/
theorem chebyshevUOrderExt_natCast_eq (n : ℕ) (x : ℝ) :
    chebyshevUOrderExt n x = (Polynomial.Chebyshev.U ℝ n).eval x := by
  have ha : ∀ m : ℕ, (1 / 2 : ℝ) + 1 ≠ -(m : ℝ) := fun m h ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hne : Ring.choose ((n : ℝ) + 1 / 2) n ≠ 0 := by
    rw [show (n : ℝ) + 1 / 2 = 3 / 2 + (n : ℝ) - 1 by ring]
    exact choose_add_sub_one_ne_zero (by norm_num) n
  rw [chebyshevUOrderExt_def, jacobiOrderExt_natCast_eq_jacobiPoly _ _ n ha x,
    jacobiOrderExt_natCast_eq_jacobiPoly _ _ n ha 1, Polynomial.eval_one_jacobiPoly,
    chebyshevU_eq_C_mul_jacobiPoly n, eval_mul, eval_C,
    show (1 / 2 : ℝ) + (n : ℝ) = (n : ℝ) + 1 / 2 by ring]
  field_simp [hne]

/-- Section 4 order derivative of the second-kind Chebyshev extension `chebyshevUOrderExt μ x`
at nonnegative integer order `n` for `x ∈ (-1, 1)` (repaired with `jacobiOrderExt (1/2) (1/2) n 1`
in the denominator of the second term). -/
theorem hasDerivAt_chebyshevUOrderExt_natCast (n : ℕ) (x : ℝ) (hx : x ∈ Set.Ioo (-1) 1) :
    HasDerivAt (fun μ ↦ chebyshevUOrderExt μ x)
      (jacobiOrderExt (1 / 2) (1 / 2) n x /
          jacobiOrderExt (1 / 2) (1 / 2) n 1 +
        ((n : ℝ) + 1) / jacobiOrderExt (1 / 2) (1 / 2) n 1 *
          jacobiOrderDeriv (1 / 2) (1 / 2) n x -
        ((n : ℝ) + 1) * jacobiOrderExt (1 / 2) (1 / 2) n x /
          (jacobiOrderExt (1 / 2) (1 / 2) n 1) ^ 2 *
          jacobiOrderDeriv (1 / 2) (1 / 2) n 1) n := by
  have ha : ∀ m : ℕ, (1 / 2 : ℝ) + 1 ≠ -(m : ℝ) := fun m h ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hab : ∀ j < n, (1 / 2 : ℝ) + 1 / 2 + (n : ℝ) + 1 + j ≠ 0 := fun j _ ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) j]
  have hf := hasDerivAt_jacobiOrderExt_natCast (a := 1 / 2) (b := 1 / 2)
    ⟨hx.1, by linarith [hx.2]⟩ ha n hab
  have hg := hasDerivAt_jacobiOrderExt_natCast (a := 1 / 2) (b := 1 / 2) (x := 1)
    ⟨by norm_num, by norm_num⟩ ha n hab
  have hg_ne : jacobiOrderExt (1 / 2) (1 / 2) n 1 ≠ 0 := by
    rw [jacobiOrderExt_natCast_eq_jacobiPoly _ _ n ha 1, Polynomial.eval_one_jacobiPoly,
      show 1 / 2 + (n : ℝ) = 3 / 2 + (n : ℝ) - 1 by ring]
    exact choose_add_sub_one_ne_zero (by norm_num) n
  have hnum := ((hasDerivAt_id (n : ℝ)).add_const 1).mul hf
  refine ((hnum.div hg hg_ne).congr_of_eventuallyEq
    (Eventually.of_forall fun μ ↦ ?_)).congr_deriv ?_
  · dsimp only [Pi.div_apply, Pi.mul_apply, id]
    rw [chebyshevUOrderExt_def]
  · dsimp only [Pi.mul_apply, id]
    field_simp [hg_ne]

end Papers.arxiv_2606_28619
