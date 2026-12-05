module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. A. Garmanova, I. A. Sheipak, "On Sharp
   Estimates of Derivatives of Even Order", arXiv:2606.22646, https://arxiv.org/abs/2606.22646.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.OneDimensionalZero.Calculus
public import PaperLib.Analysis.Sobolev.OneDimensionalZero.Constructor
public import PaperLib.Analysis.Sobolev.OneDimensionalZero.Ladder

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Explicit Extremal Splines in `W^{n,2}_0(0, 1)` and Reproducing Property

Formalizes Section 7 of T. A. Garmanova and I. A. Sheipak, *On Sharp Estimates of Derivatives of
Even Order in Sobolev Spaces* (`arXiv:2606.22646`): the explicit polynomials `h_{n,k}(x, a)` and
piecewise-polynomial extremal splines `g_{n,k}(x, a)` (`\eqref{eq:g}`), their exact jump identity
across `x = a`, their lifting into the zero-boundary Sobolev space `W^{n,2}_0(0, 1)`, the
reproducing-kernel identity `∫₀¹ T_n(u)(s) T_n(G_{n,k,a})(s) ds = R_k(u)(a)`, and the reflection
symmetry `g_{n,k}(1 - x, 1/2) = g_{n,k}(x, 1/2)` for even `k` versus non-symmetry for odd `k`.

## Main declarations

* `Papers.arxiv_2606_22646.extremalSplinePoly`,
  `Papers.arxiv_2606_22646.extremalSplineRightPoly`,
  `Papers.arxiv_2606_22646.extremalSplineLeftPoly`,
  `Papers.arxiv_2606_22646.extremalSpline`,
  `Papers.arxiv_2606_22646.extremalSplineDeriv`.
* `Papers.arxiv_2606_22646.extremalSplineRightPoly_sub_leftPoly`,
  `Papers.arxiv_2606_22646.extremalSpline_symm_half`,
  `Papers.arxiv_2606_22646.extremalSpline_antisymm_half`,
  `Papers.arxiv_2606_22646.extremalSpline_not_symm_of_ne_half`.
* `Papers.arxiv_2606_22646.extremalSobolev`,
  `Papers.arxiv_2606_22646.intervalDerivRepL_extremalSobolev`,
  `Papers.arxiv_2606_22646.intervalTopDerivL_extremalSobolev_ae_eq`,
  `Papers.arxiv_2606_22646.integral_intervalTopDerivL_mul_extremalSobolev_eq`,
  `Papers.arxiv_2606_22646.norm_intervalTopDerivL_extremalSobolev_sq_eq`.

## Source correspondence

* `glob_max_1-ENG.tex` (`arXiv:2606.22646`):
  - Section 7 (`\eqref{eq:g}`, lines 1148–1161): `extremalSplinePoly`,
    `extremalSplineRightPoly`, `extremalSplineLeftPoly`, `extremalSpline`, `extremalSobolev`.
  - Section 7 symmetry statements (lines 1163–1173): `extremalSpline_symm_half`,
    `extremalSpline_antisymm_half`, `extremalSpline_not_symm_of_ne_half`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Set intervalIntegral
open scoped ENNReal Nat Topology

namespace Papers.arxiv_2606_22646

section SplinePolynomials

/-- Auxiliary polynomial factor `h_{n,k}(x, a)` entering the piecewise extremal spline of order
`(n, k)` on `[0, 1]`. -/
def extremalSplinePoly (n k : ℕ) (a : ℝ) : ℝ[X] :=
  ∑ l ∈ Finset.range n,
    C ((-1 : ℝ) ^ (n - 1 - l) * ((2 * n - 1 - k).choose (n - 1 - l) : ℝ) * a ^ l) *
      X ^ (n - 1 - l) *
      ∑ m ∈ Finset.range (l + 1), C (((n - 1 + m).choose m : ℝ)) * X ^ m

/-- Definitional expansion of `extremalSplinePoly`. -/
theorem extremalSplinePoly_def (n k : ℕ) (a : ℝ) :
    extremalSplinePoly n k a =
      ∑ l ∈ Finset.range n,
        C ((-1 : ℝ) ^ (n - 1 - l) * ((2 * n - 1 - k).choose (n - 1 - l) : ℝ) * a ^ l) *
          X ^ (n - 1 - l) *
          ∑ m ∈ Finset.range (l + 1), C (((n - 1 + m).choose m : ℝ)) * X ^ m := by rfl

/-- Right-hand polynomial branch of the extremal spline `g_{n,k}(x, a)` on `[a, 1]`. -/
def extremalSplineRightPoly (n k : ℕ) (a : ℝ) : ℝ[X] :=
  C ((-1 : ℝ) ^ (n - 1) / ((2 * n - k - 1)! : ℝ) * a ^ (n - k)) *
    (1 - X) ^ n * extremalSplinePoly n k a

/-- Definitional expansion of `extremalSplineRightPoly`. -/
theorem extremalSplineRightPoly_def (n k : ℕ) (a : ℝ) :
    extremalSplineRightPoly n k a =
      C ((-1 : ℝ) ^ (n - 1) / ((2 * n - k - 1)! : ℝ) * a ^ (n - k)) *
        (1 - X) ^ n * extremalSplinePoly n k a := by rfl

/-- Left-hand polynomial branch of the extremal spline `g_{n,k}(x, a)` on `[0, a]`. -/
def extremalSplineLeftPoly (n k : ℕ) (a : ℝ) : ℝ[X] :=
  C ((-1 : ℝ) ^ (n - k - 1) / ((2 * n - k - 1)! : ℝ) * (1 - a) ^ (n - k)) *
    X ^ n * (extremalSplinePoly n k (1 - a)).comp (1 - X)

/-- Definitional expansion of `extremalSplineLeftPoly`. -/
theorem extremalSplineLeftPoly_def (n k : ℕ) (a : ℝ) :
    extremalSplineLeftPoly n k a =
      C ((-1 : ℝ) ^ (n - k - 1) / ((2 * n - k - 1)! : ℝ) * (1 - a) ^ (n - k)) *
        X ^ n * (extremalSplinePoly n k (1 - a)).comp (1 - X) := by rfl

/-- Pointwise extremal spline `g_{n,k}(x, a)` on `[0, 1]` with knot at `a`. -/
def extremalSpline (n k : ℕ) (a x : ℝ) : ℝ :=
  if x ≤ a then (extremalSplineLeftPoly n k a).eval x
  else (extremalSplineRightPoly n k a).eval x

/-- Definitional expansion of `extremalSpline`. -/
theorem extremalSpline_def (n k : ℕ) (a x : ℝ) :
    extremalSpline n k a x =
      if x ≤ a then (extremalSplineLeftPoly n k a).eval x
      else (extremalSplineRightPoly n k a).eval x := by rfl

/-- Piecewise `j`-th derivative of `extremalSpline n k a`. -/
def extremalSplineDeriv (n k j : ℕ) (a x : ℝ) : ℝ :=
  if x ≤ a then (derivative^[j] (extremalSplineLeftPoly n k a)).eval x
  else (derivative^[j] (extremalSplineRightPoly n k a)).eval x

/-- Definitional expansion of `extremalSplineDeriv`. -/
theorem extremalSplineDeriv_def (n k j : ℕ) (a x : ℝ) :
    extremalSplineDeriv n k j a x =
      if x ≤ a then (derivative^[j] (extremalSplineLeftPoly n k a)).eval x
      else (derivative^[j] (extremalSplineRightPoly n k a)).eval x := by rfl

/-- Zero-order derivative of `extremalSpline` coincides with `extremalSpline`. -/
@[simp]
theorem extremalSplineDeriv_zero (n k : ℕ) (a x : ℝ) :
    extremalSplineDeriv n k 0 a x = extremalSpline n k a x := by
  simp only [extremalSplineDeriv_def, extremalSpline_def, Function.iterate_zero_apply]

private lemma finset_sum_coeff' {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  simp [← lcoeff_apply]

private lemma iterate_derivative_X_sub_C_pow_self (a : ℝ) :
    ∀ m : ℕ, derivative^[m] ((X - C a : ℝ[X]) ^ m) = C (m ! : ℝ)
  | 0 => by simp
  | m + 1 => by
    rw [Function.iterate_succ_apply, derivative_pow_succ, derivative_sub, derivative_X,
      derivative_C, sub_zero, mul_one, iterate_derivative_C_mul,
      iterate_derivative_X_sub_C_pow_self a m, ← C_mul, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]

private lemma one_sub_X_pow_mul_trunc_neg_binom_coeff (n : ℕ) (hn : 1 ≤ n) (l j : ℕ) (hjl : j ≤ l) :
    ((1 - X : ℝ[X]) ^ n *
        ∑ m ∈ Finset.range (l + 1), C (((n - 1 + m).choose m : ℝ)) * X ^ m).coeff j =
      if j = 0 then 1 else 0 := by
  induction n, hn using Nat.le_induction generalizing j with
  | base =>
    rw [pow_one, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsum : ∀ N : ℕ, N ≤ l →
        (∑ k ∈ Finset.range (N + 1),
          (1 - X : ℝ[X]).coeff k *
            (∑ m ∈ Finset.range (l + 1), C (((0 + m).choose m : ℝ)) * X ^ m).coeff (N - k)) =
          if N = 0 then 1 else 0 := by
      intro N hNl
      cases N with
      | zero => simp
      | succ d =>
        rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.zero_lt_succ (d + 1)))]
        have hmem1 : 1 ∈ (Finset.range (d + 1 + 1)).erase 0 :=
          Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_range.mpr (by omega)⟩
        rw [← Finset.add_sum_erase _ _ hmem1]
        have hrest : ∑ x ∈ ((Finset.range (d + 1 + 1)).erase 0).erase 1,
            (1 - X : ℝ[X]).coeff x *
              (∑ m ∈ Finset.range (l + 1), C (((0 + m).choose m : ℝ)) * X ^ m).coeff
                (d + 1 - x) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          simp only [Finset.mem_erase, Finset.mem_range] at hk
          simp only [coeff_sub, coeff_one, coeff_X, show k ≠ 0 by omega, show 1 ≠ k by omega,
            ↓reduceIte, sub_self, zero_mul]
        rw [hrest, add_zero]
        simp only [coeff_sub, coeff_X_zero, sub_zero, finset_sum_coeff',
          coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
          Finset.mem_range, show d + 1 - 0 < l + 1 by omega, ↓reduceIte, zero_add, Nat.choose_self,
          Nat.cast_one, coeff_one, one_ne_zero, coeff_X_one, zero_sub,
          show d + 1 - 1 < l + 1 by omega, add_neg_cancel, Nat.succ_ne_zero]
    exact hsum j hjl
  | succ m hm ih =>
    have hsplit : (1 - X : ℝ[X]) ^ (m + 1) *
        ∑ r ∈ Finset.range (l + 1), C (((m + r).choose r : ℝ)) * X ^ r =
      (1 - X : ℝ[X]) ^ m *
        ((1 - X : ℝ[X]) *
          ∑ r ∈ Finset.range (l + 1), C (((m + r).choose r : ℝ)) * X ^ r) := by
      rw [pow_succ, mul_assoc]
    have hstep : ∀ d : ℕ, ((1 - X : ℝ[X]) *
          ∑ r ∈ Finset.range (l + 1), C (((m + r).choose r : ℝ)) * X ^ r).coeff d =
        if d ≤ l then ((m - 1 + d).choose d : ℝ) else
          if d = l + 1 then -((m + l).choose l : ℝ) else 0 := by
      intro d
      rw [sub_mul, one_mul, Finset.mul_sum, coeff_sub, finset_sum_coeff', finset_sum_coeff']
      simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_range]
      have hXsum : (∑ x ∈ Finset.range (l + 1),
            (X * (C (((m + x).choose x : ℝ)) * X ^ x)).coeff d) =
          ∑ r ∈ Finset.range (l + 1), if d = r + 1 then ((m + r).choose r : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [show X * (C (((m + r).choose r : ℝ)) * X ^ r) =
            C (((m + r).choose r : ℝ)) * X ^ (r + 1) by rw [pow_succ']; ring,
          coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [hXsum]
      by_cases hdl : d ≤ l
      · simp only [show d < l + 1 by omega, ↓reduceIte, hdl]
        cases d with
        | zero => simp
        | succ d' =>
          have hmem : d' ∈ Finset.range (l + 1) := Finset.mem_range.mpr (by omega)
          rw [Finset.sum_eq_single d'
            (fun r _ hr ↦ by simp only [show d' + 1 ≠ r + 1 by omega, ↓reduceIte])
            (fun h ↦ absurd hmem h)]
          simp only [↓reduceIte]
          have hpas : (m + (d' + 1)).choose (d' + 1) =
              (m + d').choose d' + (m - 1 + (d' + 1)).choose (d' + 1) := by
            have h1 := Nat.choose_succ_succ (m + d') d'
            rw [show (m + d').succ = m + (d' + 1) by omega,
              show d'.succ = d' + 1 by rfl] at h1
            have h2 : (m + d').choose (d' + 1) = (m - 1 + (d' + 1)).choose (d' + 1) := by
              congr 1; omega
            rw [← h2]; exact h1
          have hpasR : ((m + (d' + 1)).choose (d' + 1) : ℝ) =
              ((m + d').choose d' : ℝ) + ((m - 1 + (d' + 1)).choose (d' + 1) : ℝ) := by
            exact_mod_cast hpas
          linarith
      · simp only [show ¬ d < l + 1 by omega, ↓reduceIte, hdl, zero_sub]
        by_cases hdl1 : d = l + 1
        · subst hdl1
          have hmem : l ∈ Finset.range (l + 1) := Finset.mem_range.mpr (Nat.lt_succ_self l)
          rw [Finset.sum_eq_single l
            (fun r _ hr ↦ by simp only [show l + 1 ≠ r + 1 by omega, ↓reduceIte])
            (fun h ↦ absurd hmem h)]
          simp only [↓reduceIte]
        · rw [Finset.sum_eq_zero (fun r hr ↦ by
            simp only [Finset.mem_range] at hr
            simp only [show d ≠ r + 1 by omega, ↓reduceIte]), neg_zero]
          simp only [hdl1, ↓reduceIte]
    simp only [Nat.add_sub_cancel]
    rw [hsplit, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hcongr : ∑ k ∈ Finset.range (j + 1),
        ((1 - X : ℝ[X]) ^ m).coeff k *
          ((1 - X : ℝ[X]) *
            ∑ r ∈ Finset.range (l + 1), C (((m + r).choose r : ℝ)) * X ^ r).coeff (j - k) =
      ∑ k ∈ Finset.range (j + 1),
        ((1 - X : ℝ[X]) ^ m).coeff k *
          (∑ r ∈ Finset.range (l + 1), C (((m - 1 + r).choose r : ℝ)) * X ^ r).coeff (j - k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_range] at hk
      rw [hstep, finset_sum_coeff']
      simp only [show j - k ≤ l by omega, ↓reduceIte, coeff_C_mul, coeff_X_pow, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_range, show j - k < l + 1 by omega]
    have hih := ih j hjl
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hih
    exact hcongr.trans hih

private lemma X_pow_dvd_rightPoly_sub_target {n k : ℕ} (hk : k < n) (a : ℝ) :
    X ^ n ∣ (extremalSplineRightPoly n k a -
      C ((-1 : ℝ) ^ (n - k) / ((2 * n - 1 - k)! : ℝ)) * (X - C a) ^ (2 * n - 1 - k)) := by
  rw [X_pow_dvd_iff]
  intro r hr
  rw [coeff_sub, extremalSplineRightPoly, extremalSplinePoly, mul_assoc, coeff_C_mul,
    Finset.mul_sum, finset_sum_coeff']
  have hterm : ∀ l ∈ Finset.range n,
      ((1 - X : ℝ[X]) ^ n *
        (C ((-1 : ℝ) ^ (n - 1 - l) * ((2 * n - 1 - k).choose (n - 1 - l) : ℝ) * a ^ l) *
          X ^ (n - 1 - l) *
          ∑ m ∈ Finset.range (l + 1), C (((n - 1 + m).choose m : ℝ)) * X ^ m)).coeff r =
      if l = n - 1 - r then
        (-1 : ℝ) ^ r * ((2 * n - 1 - k).choose r : ℝ) * a ^ (n - 1 - r) else 0 := by
    intro l hl
    simp only [Finset.mem_range] at hl
    rw [show (1 - X : ℝ[X]) ^ n *
          (C ((-1 : ℝ) ^ (n - 1 - l) * ((2 * n - 1 - k).choose (n - 1 - l) : ℝ) * a ^ l) *
            X ^ (n - 1 - l) *
            ∑ m ∈ Finset.range (l + 1), C (((n - 1 + m).choose m : ℝ)) * X ^ m) =
        C ((-1 : ℝ) ^ (n - 1 - l) * ((2 * n - 1 - k).choose (n - 1 - l) : ℝ) * a ^ l) *
          (X ^ (n - 1 - l) *
            ((1 - X : ℝ[X]) ^ n *
              ∑ m ∈ Finset.range (l + 1), C (((n - 1 + m).choose m : ℝ)) * X ^ m)) by ring,
      coeff_C_mul, coeff_X_pow_mul']
    split_ifs with hlr hleq hleq2
    · have hl_eq : l = n - 1 - r := by omega
      subst hl_eq
      rw [show r - (n - 1 - (n - 1 - r)) = 0 by omega,
        one_sub_X_pow_mul_trunc_neg_binom_coeff n (by omega) _ 0 (Nat.zero_le _)]
      simp only [↓reduceIte, mul_one, show n - 1 - (n - 1 - r) = r by omega]
    · rw [one_sub_X_pow_mul_trunc_neg_binom_coeff n (by omega) l (r - (n - 1 - l)) (by omega)]
      simp only [show r - (n - 1 - l) ≠ 0 by omega, ↓reduceIte, mul_zero]
    · omega
    · rw [mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp only [Finset.mem_range, show n - 1 - r < n by omega, ↓reduceIte]
  rw [coeff_C_mul, sub_eq_add_neg X (C a), add_pow, finset_sum_coeff']
  have hterm2 : ∀ m ∈ Finset.range (2 * n - 1 - k + 1),
      (X ^ m * (-C a) ^ (2 * n - 1 - k - m) *
        (((2 * n - 1 - k).choose m : ℕ) : ℝ[X])).coeff r =
        if r = m then (-a) ^ (2 * n - 1 - k - m) * ((2 * n - 1 - k).choose m : ℝ) else 0 := by
    intro m _
    rw [show X ^ m * (-C a) ^ (2 * n - 1 - k - m) * (((2 * n - 1 - k).choose m : ℕ) : ℝ[X]) =
        C ((-a) ^ (2 * n - 1 - k - m) * ((2 * n - 1 - k).choose m : ℝ)) * X ^ m by
      simp only [map_mul, map_pow, map_neg, C_eq_natCast]; ring,
      coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_congr rfl hterm2, Finset.sum_ite_eq]
  simp only [Finset.mem_range, show r < 2 * n - 1 - k + 1 by omega, ↓reduceIte]
  rw [show 2 * n - k - 1 = 2 * n - 1 - k by omega,
    show 2 * n - 1 - k - r = (n - k) + (n - 1 - r) by omega,
    show (-a : ℝ) = (-1 : ℝ) * a by ring, mul_pow, pow_add, pow_add,
    show (-1 : ℝ) ^ (n - 1) / ((2 * n - 1 - k)! : ℝ) * a ^ (n - k) *
        ((-1 : ℝ) ^ r * ((2 * n - 1 - k).choose r : ℝ) * a ^ (n - 1 - r)) -
      (-1 : ℝ) ^ (n - k) / ((2 * n - 1 - k)! : ℝ) *
        ((-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ (n - 1 - r) * (a ^ (n - k) * a ^ (n - 1 - r)) *
          ((2 * n - 1 - k).choose r : ℝ)) =
      (((2 * n - 1 - k).choose r : ℝ) / ((2 * n - 1 - k)! : ℝ)) *
        (a ^ (n - k) * a ^ (n - 1 - r)) *
        ((-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ r -
          (-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ (n - 1 - r)) by ring]
  have hsign : (-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ r -
      (-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ (n - 1 - r) = 0 := by
    rw [← pow_add, ← pow_add, ← pow_add,
      show (n - k) + (n - k) + (n - 1 - r) = 2 * (n - k) + (n - 1 - r) by omega,
      pow_add (-1 : ℝ) (2 * (n - k)) (n - 1 - r), pow_mul, neg_one_sq, one_pow, one_mul]
    have heq_pow : (-1 : ℝ) ^ (n - 1 + r) = (-1 : ℝ) ^ (n - 1 - r) := by
      rw [show n - 1 + r = (n - 1 - r) + 2 * r by omega, pow_add, pow_mul, neg_one_sq, one_pow,
        mul_one]
    rw [heq_pow, sub_self]
  rw [hsign, mul_zero]

/-- Reflection relation linking the left and right extremal spline polynomials (`k < n`). -/
theorem extremalSplineLeftPoly_eq_comp {n k : ℕ} (hk : k < n) (a : ℝ) :
    extremalSplineLeftPoly n k a =
      C ((-1 : ℝ) ^ k) * (extremalSplineRightPoly n k (1 - a)).comp (1 - X) := by
  rw [extremalSplineLeftPoly, extremalSplineRightPoly, mul_comp, mul_comp, C_comp, pow_comp,
    sub_comp, one_comp, X_comp, sub_sub_cancel, ← mul_assoc, ← mul_assoc, ← C_mul]
  congr 2
  rw [show (-1 : ℝ) ^ k * ((-1 : ℝ) ^ (n - 1) / ((2 * n - k - 1)! : ℝ) * (1 - a) ^ (n - k)) =
      ((-1 : ℝ) ^ k * (-1 : ℝ) ^ (n - 1)) / ((2 * n - k - 1)! : ℝ) * (1 - a) ^ (n - k) by ring,
    ← pow_add,
    show k + (n - 1) = (n - k - 1) + 2 * k by omega,
    pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

private lemma natDegree_extremalSplineRightPoly_le (n k : ℕ) (a : ℝ) :
    (extremalSplineRightPoly n k a).natDegree ≤ 2 * n - 1 := by
  have hdeg_poly : (extremalSplinePoly n k a).natDegree ≤ n - 1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun l hl ↦ ?_
    simp only [Finset.mem_range] at hl
    refine (natDegree_mul_le).trans ?_
    have h1 : (C ((-1 : ℝ) ^ (n - 1 - l) * ((2 * n - 1 - k).choose (n - 1 - l) : ℝ) * a ^ l) *
        X ^ (n - 1 - l)).natDegree ≤ n - 1 - l :=
      (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)
    have h2 : (∑ m ∈ Finset.range (l + 1), C (((n - 1 + m).choose m : ℝ)) * X ^ m).natDegree ≤ l :=
      natDegree_sum_le_of_forall_le _ _ fun m hm ↦ by
        simp only [Finset.mem_range] at hm
        exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (by omega))
    omega
  rw [extremalSplineRightPoly, mul_assoc]
  refine (natDegree_C_mul_le _ _).trans ((natDegree_mul_le).trans ?_)
  have h1 : ((1 - X : ℝ[X]) ^ n).natDegree ≤ n :=
    (natDegree_pow_le).trans (by
      have : (1 - X : ℝ[X]).natDegree ≤ 1 :=
        (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
      have := Nat.mul_le_mul_left n this
      omega)
  omega

private lemma natDegree_extremalSplineLeftPoly_le {n k : ℕ} (hk : k < n) (a : ℝ) :
    (extremalSplineLeftPoly n k a).natDegree ≤ 2 * n - 1 := by
  rw [extremalSplineLeftPoly_eq_comp hk a]
  refine (natDegree_C_mul_le _ _).trans ((natDegree_comp_le).trans ?_)
  have h1 : (1 - X : ℝ[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  have h2 := natDegree_extremalSplineRightPoly_le n k (1 - a)
  have h3 := Nat.mul_le_mul h2 h1
  omega

/-- **Exact jump identity** across `x = a` for the extremal spline polynomials (`k < n`):
`R_{n,k}(X, a) - L_{n,k}(X, a) = ((-1)^{n - k} / (2n - 1 - k)!) (X - a)^{2n - 1 - k}`. -/
theorem extremalSplineRightPoly_sub_leftPoly {n k : ℕ} (hk : k < n) (a : ℝ) :
    extremalSplineRightPoly n k a - extremalSplineLeftPoly n k a =
      C ((-1 : ℝ) ^ (n - k) / ((2 * n - 1 - k)! : ℝ)) * (X - C a) ^ (2 * n - 1 - k) := by
  let Q : ℝ[X] := extremalSplineRightPoly n k a - extremalSplineLeftPoly n k a -
    C ((-1 : ℝ) ^ (n - k) / ((2 * n - 1 - k)! : ℝ)) * (X - C a) ^ (2 * n - 1 - k)
  suffices hQ : Q = 0 by exact sub_eq_zero.mp hQ
  have hdvd1 : X ^ n ∣ Q := by
    have hL : X ^ n ∣ extremalSplineLeftPoly n k a := by
      rw [extremalSplineLeftPoly, mul_assoc]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have hR := X_pow_dvd_rightPoly_sub_target hk a
    have heq : Q = (extremalSplineRightPoly n k a -
        C ((-1 : ℝ) ^ (n - k) / ((2 * n - 1 - k)! : ℝ)) * (X - C a) ^ (2 * n - 1 - k)) -
        extremalSplineLeftPoly n k a := by dsimp only [Q]; ring
    rw [heq]; exact dvd_sub hR hL
  have hdvd2 : (1 - X : ℝ[X]) ^ n ∣ Q := by
    rcases X_pow_dvd_rightPoly_sub_target hk (1 - a) with ⟨q, hq⟩
    have hcomp : ((X ^ n : ℝ[X]).comp (1 - X)) ∣
        ((extremalSplineRightPoly n k (1 - a) -
          C ((-1 : ℝ) ^ (n - k) / ((2 * n - 1 - k)! : ℝ)) *
            (X - C (1 - a)) ^ (2 * n - 1 - k)).comp (1 - X)) :=
      ⟨q.comp (1 - X), by rw [← mul_comp, ← hq]⟩
    rw [pow_comp, X_comp, sub_comp, mul_comp, C_comp, pow_comp, sub_comp, X_comp, C_comp,
      show (1 - X - C (1 - a) : ℝ[X]) = -(X - C a) by
        rw [map_sub, map_one]; ring,
      neg_pow (X - C a) (2 * n - 1 - k),
      show (-1 : ℝ[X]) ^ (2 * n - 1 - k) = C ((-1 : ℝ) ^ (2 * n - 1 - k)) by simp,
      mul_left_comm (C ((-1 : ℝ) ^ (n - k) / ((2 * n - 1 - k)! : ℝ))), ← mul_assoc, ← C_mul]
      at hcomp
    have hsign : (-1 : ℝ) ^ (2 * n - 1 - k) * ((-1 : ℝ) ^ (n - k) / ((2 * n - 1 - k)! : ℝ)) =
        -((-1 : ℝ) ^ k * ((-1 : ℝ) ^ (n - k) / ((2 * n - 1 - k)! : ℝ))) := by
      have hodd : (-1 : ℝ) ^ (2 * n - 1 - k) = -((-1 : ℝ) ^ k) := by
        rw [show 2 * n - 1 - k = k + 2 * (n - 1 - k) + 1 by omega,
          pow_add, pow_add, pow_mul, neg_one_sq, one_pow, mul_one, pow_one]; ring
      rw [hodd]; ring
    rw [hsign, map_neg, neg_mul, sub_neg_eq_add] at hcomp
    have hLcomp : (1 - X : ℝ[X]) ^ n ∣
        (extremalSplineLeftPoly n k a +
          C ((-1 : ℝ) ^ (n - k) / ((2 * n - 1 - k)! : ℝ)) * (X - C a) ^ (2 * n - 1 - k)) := by
      have hmul := dvd_mul_of_dvd_right hcomp (C ((-1 : ℝ) ^ k))
      rwa [mul_add, ← extremalSplineLeftPoly_eq_comp hk a, ← mul_assoc, ← C_mul,
        ← mul_assoc ((-1 : ℝ) ^ k), ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
        one_mul] at hmul
    have hR2 : (1 - X : ℝ[X]) ^ n ∣ extremalSplineRightPoly n k a := by
      rw [extremalSplineRightPoly, mul_assoc]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have heq2 : Q = extremalSplineRightPoly n k a -
        (extremalSplineLeftPoly n k a +
          C ((-1 : ℝ) ^ (n - k) / ((2 * n - 1 - k)! : ℝ)) * (X - C a) ^ (2 * n - 1 - k)) := by
      dsimp only [Q]; ring
    rw [heq2]; exact dvd_sub hR2 hLcomp
  have hcop0 : IsCoprime (X : ℝ[X]) (1 - X) := ⟨1, 1, by simp⟩
  have hcop : IsCoprime (X ^ n : ℝ[X]) ((1 - X) ^ n) := hcop0.pow
  have hdvd_prod : (X ^ n * (1 - X) ^ n : ℝ[X]) ∣ Q := hcop.mul_dvd hdvd1 hdvd2
  by_contra hQ0
  have hdegT : (C ((-1 : ℝ) ^ (n - k) / ((2 * n - 1 - k)! : ℝ)) *
      (X - C a) ^ (2 * n - 1 - k)).natDegree ≤ 2 * n - 1 := by
    refine (natDegree_C_mul_le _ _).trans ((natDegree_pow_le).trans ?_)
    have h1 : (X - C a : ℝ[X]).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    have h2 := Nat.mul_le_mul_left (2 * n - 1 - k) h1
    omega
  have hdegQ : Q.natDegree ≤ 2 * n - 1 :=
    (natDegree_sub_le _ _).trans (max_le
      ((natDegree_sub_le _ _).trans
        (max_le (natDegree_extremalSplineRightPoly_le n k a)
          (natDegree_extremalSplineLeftPoly_le hk a))) hdegT)
  have hdeg_prod : (X ^ n * (1 - X) ^ n : ℝ[X]).natDegree = 2 * n := by
    have h1X : (1 - X : ℝ[X]).natDegree = 1 := by
      have heq : (1 - X : ℝ[X]) = C (-1 : ℝ) * X + C 1 := by simp [sub_eq_add_neg, add_comm]
      rw [heq, natDegree_add_eq_left_of_natDegree_lt]
      · exact natDegree_C_mul_X (-1 : ℝ) (by norm_num)
      · rw [natDegree_C, natDegree_C_mul_X (-1 : ℝ) (by norm_num)]; omega
    rw [natDegree_mul (pow_ne_zero n X_ne_zero)
          (pow_ne_zero n fun h0 ↦ by have := congrArg (eval 0) h0; simp at this),
      natDegree_X_pow, natDegree_pow, h1X, mul_one, two_mul]
  have hle := natDegree_le_of_dvd hdvd_prod hQ0
  omega

/-- General reflection identity `g_{n,k}(1 - x, a) = (-1)^k g_{n,k}(x, 1 - a)` for `k < n`. -/
theorem extremalSpline_eval_one_sub {n k : ℕ} (hk : k < n) (a x : ℝ) :
    extremalSpline n k a (1 - x) = (-1 : ℝ) ^ k * extremalSpline n k (1 - a) x := by
  by_cases hxa : x = 1 - a
  · subst hxa
    have hev1 := congrArg (eval (1 - a)) (extremalSplineRightPoly_sub_leftPoly hk (1 - a))
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C, sub_self,
      zero_pow (by omega : 2 * n - 1 - k ≠ 0), mul_zero, sub_eq_zero] at hev1
    simp only [extremalSpline, sub_sub_cancel, le_refl, ↓reduceIte]
    rw [extremalSplineLeftPoly_eq_comp hk a, eval_mul, eval_C, eval_comp, eval_sub, eval_one,
      eval_X, hev1]
  · rw [extremalSpline, extremalSpline]
    split_ifs with h1 h2 h3
    · exfalso; exact hxa (by linarith)
    · rw [extremalSplineLeftPoly_eq_comp hk a, eval_mul, eval_C, eval_comp, eval_sub, eval_one,
        eval_X, sub_sub_cancel]
    · rw [extremalSplineLeftPoly_eq_comp hk (1 - a), sub_sub_cancel, eval_mul, eval_C, eval_comp,
        eval_sub, eval_one, eval_X, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
        one_pow, one_mul]
    · exfalso; linarith

/-- **Symmetry at `a = 1 / 2` for even `k`**: `g_{n,k}(1 - x, 1/2) = g_{n,k}(x, 1/2)`. -/
theorem extremalSpline_symm_half {n k : ℕ} (hk : k < n) (heven : Even k) (x : ℝ) :
    extremalSpline n k (1 / 2) (1 - x) = extremalSpline n k (1 / 2) x := by
  rw [extremalSpline_eval_one_sub hk (1 / 2) x, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    heven.neg_one_pow, one_mul]

/-- **Antisymmetry at `a = 1 / 2` for odd `k`**: `g_{n,k}(1 - x, 1/2) = -g_{n,k}(x, 1/2)`. -/
theorem extremalSpline_antisymm_half {n k : ℕ} (hk : k < n) (hodd : Odd k) (x : ℝ) :
    extremalSpline n k (1 / 2) (1 - x) = -extremalSpline n k (1 / 2) x := by
  rw [extremalSpline_eval_one_sub hk (1 / 2) x, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    hodd.neg_one_pow, neg_one_mul]

private lemma polynomial_eq_of_eventuallyEq_nhdsLT {P Q : ℝ[X]} {a : ℝ}
    (h : (fun x ↦ P.eval x) =ᶠ[𝓝[<] a] fun x ↦ Q.eval x) : P = Q := by
  refine eq_of_infinite_eval_eq P Q fun hfin ↦ ?_
  have hopen : IsOpen ({x : ℝ | P.eval x = Q.eval x} \ {a})ᶜ :=
    (hfin.subset Set.sdiff_subset).isClosed.isOpen_compl
  have hmem : a ∈ ({x : ℝ | P.eval x = Q.eval x} \ {a})ᶜ := by simp
  have hev : ∀ᶠ x in 𝓝[<] a, P.eval x ≠ Q.eval x := by
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem), self_mem_nhdsWithin] with x hx hlt
    intro heq
    exact hx ⟨heq, ne_of_lt hlt⟩
  exact (h.and hev).exists.elim fun _ hpair ↦ hpair.2 hpair.1

private lemma polynomial_eq_of_eventuallyEq_nhdsGT {P Q : ℝ[X]} {a : ℝ}
    (h : (fun x ↦ P.eval x) =ᶠ[𝓝[>] a] fun x ↦ Q.eval x) : P = Q := by
  refine eq_of_infinite_eval_eq P Q fun hfin ↦ ?_
  have hopen : IsOpen ({x : ℝ | P.eval x = Q.eval x} \ {a})ᶜ :=
    (hfin.subset Set.sdiff_subset).isClosed.isOpen_compl
  have hmem : a ∈ ({x : ℝ | P.eval x = Q.eval x} \ {a})ᶜ := by simp
  have hev : ∀ᶠ x in 𝓝[>] a, P.eval x ≠ Q.eval x := by
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem), self_mem_nhdsWithin] with x hx hgt
    intro heq
    exact hx ⟨heq, ne_of_gt hgt⟩
  exact (h.and hev).exists.elim fun _ hpair ↦ hpair.2 hpair.1

/-- **Non-symmetry of `g_{n,k}(\cdot, a)` whenever `a ∈ (0, 1)` and `a ≠ 1 / 2`**:
if `g_{n,k}(1 - x, a) = g_{n,k}(x, a)` on `(0, 1)`, the smooth branch at `1 - a ≠ a` would force
the left and right polynomial pieces at `x = a` to coincide, contradicting the nonzero jump. -/
theorem extremalSpline_not_symm_of_ne_half {n k : ℕ} (hk : k < n) {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hne : a ≠ 1 / 2) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, extremalSpline n k a (1 - x) ≠ extremalSpline n k a x := by
  by_contra hall
  push Not at hall
  have h1a_ne : 1 - a ≠ a := fun h ↦ hne (by linarith)
  have hsym_nb : (fun x ↦ extremalSpline n k a (1 - x)) =ᶠ[𝓝 a]
      fun x ↦ extremalSpline n k a x := by
    filter_upwards [(eventually_gt_nhds ha.1).and (eventually_lt_nhds ha.2)] with x hx
    exact hall x hx
  have hwithinL : (fun x ↦ extremalSpline n k a x) =ᶠ[𝓝[<] a]
      fun x ↦ (extremalSplineLeftPoly n k a).eval x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [extremalSpline, le_of_lt hx, ↓reduceIte]
  have hwithinR : (fun x ↦ extremalSpline n k a x) =ᶠ[𝓝[>] a]
      fun x ↦ (extremalSplineRightPoly n k a).eval x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [extremalSpline, not_le.mpr hx, ↓reduceIte]
  have hpoly_eq : extremalSplineRightPoly n k a = extremalSplineLeftPoly n k a := by
    rcases lt_or_gt_of_ne h1a_ne with hlt | hgt
    · have hrefL : (fun x ↦ extremalSpline n k a (1 - x)) =ᶠ[𝓝 a]
          fun x ↦ ((extremalSplineLeftPoly n k a).comp (1 - X)).eval x := by
        filter_upwards [eventually_gt_nhds (show 1 - a < a from hlt)] with x hx
        have hle : 1 - x ≤ a := by linarith
        simp only [extremalSpline, hle, ↓reduceIte, eval_comp, eval_sub, eval_one, eval_X]
      have h1 := polynomial_eq_of_eventuallyEq_nhdsLT
        (((hrefL.symm.trans hsym_nb).filter_mono nhdsWithin_le_nhds).trans hwithinL)
      have h2 := polynomial_eq_of_eventuallyEq_nhdsGT
        (((hrefL.symm.trans hsym_nb).filter_mono nhdsWithin_le_nhds).trans hwithinR)
      exact h2.symm.trans h1
    · have hrefR : (fun x ↦ extremalSpline n k a (1 - x)) =ᶠ[𝓝 a]
          fun x ↦ ((extremalSplineRightPoly n k a).comp (1 - X)).eval x := by
        filter_upwards [eventually_lt_nhds (show a < 1 - a from hgt)] with x hx
        have hnotle : ¬ (1 - x ≤ a) := by linarith
        simp only [extremalSpline, hnotle, ↓reduceIte, eval_comp, eval_sub, eval_one, eval_X]
      have h1 := polynomial_eq_of_eventuallyEq_nhdsLT
        (((hrefR.symm.trans hsym_nb).filter_mono nhdsWithin_le_nhds).trans hwithinL)
      have h2 := polynomial_eq_of_eventuallyEq_nhdsGT
        (((hrefR.symm.trans hsym_nb).filter_mono nhdsWithin_le_nhds).trans hwithinR)
      exact h2.symm.trans h1
  have hsub := extremalSplineRightPoly_sub_leftPoly hk a
  rw [hpoly_eq, sub_self] at hsub
  have hev := congrArg (fun p : ℝ[X] ↦ (derivative^[2 * n - 1 - k] p).eval a) hsub
  have hder0 : derivative^[2 * n - 1 - k] (0 : ℝ[X]) = 0 :=
    Function.iterate_fixed (map_zero derivative) _
  rw [hder0, eval_zero, iterate_derivative_C_mul, iterate_derivative_X_sub_C_pow_self, eval_mul,
    eval_C, eval_C, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (2 * n - 1 - k).factorial_ne_zero)]
    at hev
  exact pow_ne_zero (n - k) (by norm_num : (-1 : ℝ) ≠ 0) hev.symm

end SplinePolynomials

section SobolevLiftingAndReproducing

private lemma pow_sub_dvd_iterate_derivative_pow_mul (p : ℝ[X]) :
    ∀ (j n : ℕ) (q : ℝ[X]), p ^ (n - j) ∣ derivative^[j] (p ^ n * q)
  | 0, n, q => by simp
  | j + 1, 0, q => by simp
  | j + 1, n + 1, q => by
    rw [Function.iterate_succ_apply, derivative_mul, derivative_pow_succ, Nat.succ_sub_succ]
    have hEq : C ((n : ℝ) + 1) * p ^ n * derivative p * q + p ^ (n + 1) * derivative q =
        p ^ n * (C ((n : ℝ) + 1) * derivative p * q + p * derivative q) := by
      rw [pow_succ]; ring
    rw [hEq]
    exact pow_sub_dvd_iterate_derivative_pow_mul p j n _

private lemma continuous_eval_poly (P : ℝ[X]) : Continuous (fun x : ℝ ↦ P.eval x) := P.continuous

private lemma extremalSplineDeriv_cont_at_split {n k j : ℕ} (hk : k < n) (hj : j < n) (a : ℝ) :
    (derivative^[j] (extremalSplineRightPoly n k a)).eval a =
      (derivative^[j] (extremalSplineLeftPoly n k a)).eval a := by
  have hd := congrArg (fun p : ℝ[X] ↦ (derivative^[j] p).eval a)
    (extremalSplineRightPoly_sub_leftPoly hk a)
  rw [iterate_map_sub, eval_sub, iterate_derivative_C_mul, eval_mul, eval_C] at hd
  have hpow : ∃ m : ℕ, 2 * n - 1 - k = j + (m + 1) := ⟨2 * n - 2 - k - j, by omega⟩
  rcases hpow with ⟨m, hm⟩
  rw [hm] at hd
  rcases pow_sub_dvd_iterate_derivative_pow (X - C a : ℝ[X]) (j + (m + 1)) j with ⟨q, hq⟩
  rw [Nat.add_sub_cancel_left] at hq
  have hev_zero : (derivative^[j] ((X - C a : ℝ[X]) ^ (j + (m + 1)))).eval a = 0 := by
    rw [hq, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self,
      zero_pow (Nat.succ_ne_zero m), zero_mul]
  rw [hev_zero, mul_zero, sub_eq_zero] at hd
  exact hd

private lemma extremalSplineDeriv_continuousOn {n k j : ℕ} (hk : k < n) (hj : j < n) (a : ℝ) :
    ContinuousOn (extremalSplineDeriv n k j a) (Set.Icc (0 : ℝ) 1) := by
  have hcont : Continuous (extremalSplineDeriv n k j a) := by
    have heq : extremalSplineDeriv n k j a = fun x ↦
        if x ≤ a then (derivative^[j] (extremalSplineLeftPoly n k a)).eval x
        else (derivative^[j] (extremalSplineRightPoly n k a)).eval x := rfl
    rw [heq]
    exact Continuous.if_le (continuous_eval_poly (derivative^[j] (extremalSplineLeftPoly n k a)))
      (continuous_eval_poly (derivative^[j] (extremalSplineRightPoly n k a)))
      continuous_id continuous_const
      (fun x hx ↦ hx ▸ (extremalSplineDeriv_cont_at_split hk hj a).symm)
  exact hcont.continuousOn

private lemma extremalSplineDeriv_zero_eq_zero {n k j : ℕ} (hj : j < n) {a : ℝ} (ha0 : 0 < a) :
    extremalSplineDeriv n k j a 0 = 0 := by
  simp only [extremalSplineDeriv, ha0.le, ↓reduceIte]
  have hL : extremalSplineLeftPoly n k a =
      X ^ n * (C ((-1 : ℝ) ^ (n - k - 1) / ((2 * n - k - 1)! : ℝ) * (1 - a) ^ (n - k)) *
        (extremalSplinePoly n k (1 - a)).comp (1 - X)) := by
    rw [extremalSplineLeftPoly]; ring
  rw [hL]
  rcases pow_sub_dvd_iterate_derivative_pow_mul (X : ℝ[X]) j n _ with ⟨r, hr⟩
  rw [hr, eval_mul, eval_pow, eval_X, zero_pow (by omega : n - j ≠ 0), zero_mul]

private lemma extremalSplineDeriv_one_eq_zero {n k j : ℕ} (hj : j < n) {a : ℝ} (ha1 : a < 1) :
    extremalSplineDeriv n k j a 1 = 0 := by
  simp only [extremalSplineDeriv, not_le.mpr ha1, ↓reduceIte]
  have hR : extremalSplineRightPoly n k a =
      (1 - X : ℝ[X]) ^ n *
        (C ((-1 : ℝ) ^ (n - 1) / ((2 * n - k - 1)! : ℝ) * a ^ (n - k)) *
          extremalSplinePoly n k a) := by
    rw [extremalSplineRightPoly]; ring
  rw [hR]
  rcases pow_sub_dvd_iterate_derivative_pow_mul (1 - X : ℝ[X]) j n _ with ⟨r, hr⟩
  rw [hr, eval_mul, eval_pow, eval_sub, eval_one, eval_X, sub_self,
    zero_pow (by omega : n - j ≠ 0), zero_mul]

private lemma poly_memLp_Ioo (P : ℝ[X]) :
    MemLp (fun x ↦ P.eval x) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn P.continuous.continuousOn
  refine MemLp.of_bound P.continuous.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hC x (Ioo_subset_Icc_self hx)

private lemma extremalSplineDeriv_memLp (n k j : ℕ) (a : ℝ) :
    MemLp (extremalSplineDeriv n k j a) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have hEq : extremalSplineDeriv n k j a =
      (Set.Iic a).indicator (fun x ↦ (derivative^[j] (extremalSplineLeftPoly n k a)).eval x) +
        (Set.Iic a)ᶜ.indicator
          (fun x ↦ (derivative^[j] (extremalSplineRightPoly n k a)).eval x) := by
    ext x
    by_cases hxa : x ≤ a
    · simp only [extremalSplineDeriv, hxa, ↓reduceIte, Pi.add_apply,
        Set.indicator_of_mem (Set.mem_Iic.mpr hxa),
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (Set.mem_Iic.mpr hxa)), add_zero]
    · simp only [extremalSplineDeriv, hxa, ↓reduceIte, Pi.add_apply,
        Set.indicator_of_notMem (show x ∉ Set.Iic a from hxa),
        Set.indicator_of_mem (Set.mem_compl (show x ∉ Set.Iic a from hxa)), zero_add]
  rw [hEq]
  exact ((poly_memLp_Ioo _).indicator measurableSet_Iic.nullMeasurableSet).add
    ((poly_memLp_Ioo _).indicator measurableSet_Iic.compl.nullMeasurableSet)

private lemma extremalSplineDeriv_hasWeakLineDerivOn {n k j : ℕ} (hk : k < n) (hj : j < n)
    {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      (extremalSplineDeriv n k j a) (extremalSplineDeriv n k (j + 1) a) 1 := by
  refine TauCeti.HasWeakLineDerivOn.of_continuousOn_split_Ioo ha.1.le ha.2.le
    (extremalSplineDeriv_continuousOn hk hj a) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    ((extremalSplineDeriv_memLp n k (j + 1) a).integrable (by norm_num))
  · have hnb : (fun t ↦ (derivative^[j] (extremalSplineLeftPoly n k a)).eval t) =ᶠ[𝓝 x]
        extremalSplineDeriv n k j a := by
      filter_upwards [eventually_lt_nhds hx.2] with t ht
      simp only [extremalSplineDeriv, ht.le, ↓reduceIte]
    have hd : HasDerivAt (fun t ↦ (derivative^[j] (extremalSplineLeftPoly n k a)).eval t)
        ((derivative^[j + 1] (extremalSplineLeftPoly n k a)).eval x) x := by
      rw [Function.iterate_succ_apply']
      exact (derivative^[j] (extremalSplineLeftPoly n k a)).hasDerivAt x
    simp only [extremalSplineDeriv, hx.2.le, ↓reduceIte]
    exact hd.congr_of_eventuallyEq hnb.symm
  · have hnb : (fun t ↦ (derivative^[j] (extremalSplineRightPoly n k a)).eval t) =ᶠ[𝓝 x]
        extremalSplineDeriv n k j a := by
      filter_upwards [eventually_gt_nhds hx.1] with t ht
      simp only [extremalSplineDeriv, not_le.mpr ht, ↓reduceIte]
    have hd : HasDerivAt (fun t ↦ (derivative^[j] (extremalSplineRightPoly n k a)).eval t)
        ((derivative^[j + 1] (extremalSplineRightPoly n k a)).eval x) x := by
      rw [Function.iterate_succ_apply']
      exact (derivative^[j] (extremalSplineRightPoly n k a)).hasDerivAt x
    simp only [extremalSplineDeriv, not_le.mpr hx.1, ↓reduceIte]
    exact hd.congr_of_eventuallyEq hnb.symm

private theorem exists_extremalSobolev {n k : ℕ} (hk : k < n) {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ G : TauCeti.Wkp0 volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n,
      (∀ (j : ℕ) (hj : j < n) (t : Set.Icc (0 : ℝ) 1),
        TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) j hj
          (G : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n) t =
          extremalSplineDeriv n k j a t) ∧
      (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n G : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
        extremalSplineDeriv n k n a :=
  TauCeti.Wkp0.exists_of_hasWeakLineDerivOn (by norm_num : (0 : ℝ) < 1) (by norm_num)
    (by omega : 1 ≤ n)
    (fun j hj ↦ extremalSplineDeriv_continuousOn hk hj a)
    (fun j hj ↦ extremalSplineDeriv_zero_eq_zero hj ha.1)
    (fun j hj ↦ extremalSplineDeriv_one_eq_zero hj ha.2)
    (fun j hj ↦ extremalSplineDeriv_hasWeakLineDerivOn hk (by omega) ha)
    (by
      have hsub : n - 1 + 1 = n := by omega
      have h := extremalSplineDeriv_hasWeakLineDerivOn hk (j := n - 1) (by omega) ha
      rwa [hsub] at h)
    (extremalSplineDeriv_memLp n k n a)

/-- Canonical Sobolev lift `G_{n,k,a} ∈ W^{n,2}_0(0, 1)` of the extremal spline `g_{n,k}(\cdot, a)`
for `k < n` and `a ∈ (0, 1)`. -/
def extremalSobolev (n k : ℕ) (hk : k < n) (a : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    TauCeti.Wkp0 volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n :=
  Classical.choose (exists_extremalSobolev hk ha)

/-- Continuous derivative representatives of `extremalSobolev` on `[0, 1]`. -/
@[simp]
theorem intervalDerivRepL_extremalSobolev {n k j : ℕ} (hk : k < n) (hj : j < n) {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (t : Set.Icc (0 : ℝ) 1) :
    TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) j hj
        (extremalSobolev n k hk a ha : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n) t =
      extremalSplineDeriv n k j a t :=
  (Classical.choose_spec (exists_extremalSobolev hk ha)).1 j hj t

/-- Top weak derivative of `extremalSobolev` almost everywhere on `(0, 1)`. -/
theorem intervalTopDerivL_extremalSobolev_ae_eq {n k : ℕ} (hk : k < n) {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n (extremalSobolev n k hk a ha) : ℝ → ℝ)
      =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] extremalSplineDeriv n k n a :=
  (Classical.choose_spec (exists_extremalSobolev hk ha)).2

private lemma ibp_iteratedDeriv_poly (n : ℕ)
    (u : TauCeti.Wkp0 volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)
    {c d : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (hd : d ∈ Set.Icc (0 : ℝ) 1) (hcd : c ≤ d) :
    ∀ (m : ℕ) (hm : m ≤ n) (P : ℝ[X]),
      ∫ x in c..d, (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n u : ℝ → ℝ) x * P.eval x =
        (∑ j : Fin m,
          (-1 : ℝ) ^ j.val *
            (TauCeti.Wkp.intervalDerivRepL (n := n) (by norm_num : (0 : ℝ) < 1) (n - 1 - j.val)
                (by have := j.isLt; omega)
                (u : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n) ⟨d, hd⟩ *
                (derivative^[j.val] P).eval d -
              TauCeti.Wkp.intervalDerivRepL (n := n) (by norm_num : (0 : ℝ) < 1) (n - 1 - j.val)
                (by have := j.isLt; omega)
                (u : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n) ⟨c, hc⟩ *
                (derivative^[j.val] P).eval c)) +
        (-1 : ℝ) ^ m *
          ∫ x in c..d,
            (TauCeti.Wkp.intervalTopDerivL 0 1 2 (n - m)
              (TauCeti.Wkp.intervalLowerOrderL 0 1 2 (n := n) (Nat.sub_le n m)
                (u : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)) : ℝ → ℝ) x *
              (derivative^[m] P).eval x
  | 0, _, P => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, pow_zero, one_mul,
      Function.iterate_zero_apply, Nat.sub_zero, TauCeti.Wkp.intervalLowerOrderL_self,
      TauCeti.Wkp0.intervalTopDerivL_apply]
  | m + 1, hm, P => by
    have ih := ibp_iteratedDeriv_poly n u hc hd hcd m (by omega) P
    have hstep := TauCeti.Wkp0.integral_intervalDerivRepL_mul_deriv_eq (by norm_num : (0 : ℝ) < 1)
      hc hd hcd (k := n - 1 - m) (by omega) u
      (v := fun x ↦ (derivative^[m] P).eval x)
      (v' := fun x ↦ (derivative^[m + 1] P).eval x)
      (fun x _ ↦ by rw [Function.iterate_succ_apply']; exact (derivative^[m] P).hasDerivAt x)
      (continuous_eval_poly (derivative^[m + 1] P)).continuousOn
    have htop_eq : ∀ {k₁ k₂ : ℕ} (h1 : k₁ ≤ n) (h2 : k₂ ≤ n), k₁ = k₂ →
        (TauCeti.Wkp.intervalTopDerivL 0 1 2 k₁
          (TauCeti.Wkp.intervalLowerOrderL 0 1 2 (n := n) h1
            (u : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)) : ℝ → ℝ) =
        (TauCeti.Wkp.intervalTopDerivL 0 1 2 k₂
          (TauCeti.Wkp.intervalLowerOrderL 0 1 2 (n := n) h2
            (u : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)) : ℝ → ℝ) := by
      rintro k₁ _ h1 h2 rfl; rfl
    have hcongr : ∫ x in c..d,
          TauCeti.Wkp.intervalDerivRepL (n := n) (by norm_num : (0 : ℝ) < 1) (n - 1 - m) (by omega)
            (u : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)
            (Set.projIcc 0 1 zero_le_one x) * (derivative^[m + 1] P).eval x =
        ∫ x in c..d,
          (TauCeti.Wkp.intervalTopDerivL 0 1 2 (n - (m + 1))
            (TauCeti.Wkp.intervalLowerOrderL 0 1 2 (n := n) (Nat.sub_le n (m + 1))
              (u : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)) : ℝ → ℝ) x *
            (derivative^[m + 1] P).eval x := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae := (ae_restrict_iff' measurableSet_Ioo).1
        (TauCeti.Wkp.value_ae_eq_intervalDerivRepL (n := n) (by norm_num : (0 : ℝ) < 1)
          (n - 1 - m) (by omega) (u : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n))
      filter_upwards [hae, volume.ae_ne d] with x hx hxd hmem
      rw [uIoc_of_le hcd] at hmem
      have hIoo : x ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_lt hc.1 hmem.1, lt_of_lt_of_le (lt_of_le_of_ne hmem.2 hxd) hd.2⟩
      rw [(hx hIoo).symm,
        congrFun (htop_eq (by omega : n - 1 - m ≤ n) (Nat.sub_le n (m + 1)) (by omega)) x]
    have hcongr2 : ∫ x in c..d,
          (TauCeti.Wkp.intervalTopDerivL 0 1 2 (n - 1 - m + 1)
            (TauCeti.Wkp.intervalLowerOrderL 0 1 2 (j := n - 1 - m + 1) (n := n) (by omega)
              (u : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)) : ℝ → ℝ) x *
            (derivative^[m] P).eval x =
        ∫ x in c..d,
          (TauCeti.Wkp.intervalTopDerivL 0 1 2 (n - m)
            (TauCeti.Wkp.intervalLowerOrderL 0 1 2 (n := n) (Nat.sub_le n m)
              (u : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)) : ℝ → ℝ) x *
            (derivative^[m] P).eval x := by
      rw [htop_eq (by omega : n - 1 - m + 1 ≤ n) (Nat.sub_le n m) (by omega)]
    rw [hcongr, hcongr2] at hstep
    rw [ih, Fin.sum_univ_castSucc, pow_succ]
    simp only [Fin.val_last, Fin.val_castSucc]
    linear_combination ((-1 : ℝ) ^ m) * hstep

/-- **Reproducing-kernel property of `extremalSobolev`** for `k < n` and `a ∈ (0, 1)`:
`∫₀¹ T_n(u)(x) T_n(G_{n,k,a})(x) dx = R_k(u)(a)` for every `u ∈ W^{n,2}_0(0, 1)`. -/
theorem integral_intervalTopDerivL_mul_extremalSobolev_eq {n k : ℕ} (hk : k < n) {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (u : TauCeti.Wkp0 volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n) :
    ∫ x in (0 : ℝ)..1,
      (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n u : ℝ → ℝ) x *
        (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n (extremalSobolev n k hk a ha) : ℝ → ℝ) x =
      TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) k hk
        (u : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)
        ⟨a, Ioo_subset_Icc_self ha⟩ := by
  have hae := (ae_restrict_iff' measurableSet_Ioo).1 (intervalTopDerivL_extremalSobolev_ae_eq hk ha)
  have hcongr : ∫ x in (0 : ℝ)..1,
        (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n u : ℝ → ℝ) x *
          (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n (extremalSobolev n k hk a ha) : ℝ → ℝ) x =
      ∫ x in (0 : ℝ)..1,
        (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n u : ℝ → ℝ) x * extremalSplineDeriv n k n a x := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae, volume.ae_ne 1] with x hx hx1 hmem
    rw [uIoc_of_le zero_le_one] at hmem
    rw [hx ⟨hmem.1, lt_of_le_of_ne hmem.2 hx1⟩]
  have hint_poly : ∀ (c d : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) (hd : d ∈ Set.Icc (0 : ℝ) 1)
      (hcd : c ≤ d) (P : ℝ[X]),
      IntervalIntegrable
        (fun x ↦ (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n u : ℝ → ℝ) x * P.eval x) volume c d := by
    intro c d hc hd hcd P
    have hu_int : IntegrableOn (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n u : ℝ → ℝ)
        (Set.Ioo 0 1) volume :=
      (Lp.memLp (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n u)).integrable (by norm_num)
    have hu_Ioc : IntegrableOn (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n u : ℝ → ℝ)
        (Set.Ioc c d) volume :=
      (hu_int.congr_set_ae Ioo_ae_eq_Ioc.symm).mono_set
        (fun x hx ↦ ⟨lt_of_le_of_lt hc.1 hx.1, hx.2.trans hd.2⟩)
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).2 hu_Ioc).mul_continuousOn
      (continuous_eval_poly P).continuousOn
  have hintL : IntervalIntegrable
      (fun x ↦ (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n u : ℝ → ℝ) x *
        extremalSplineDeriv n k n a x) volume 0 a := by
    refine (hint_poly 0 a (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self ha) ha.1.le
      (derivative^[n] (extremalSplineLeftPoly n k a))).congr_ae ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun x hx ↦ ?_)
    rw [uIoc_of_le ha.1.le] at hx
    simp only [extremalSplineDeriv, hx.2, ↓reduceIte]
  have hintR : IntervalIntegrable
      (fun x ↦ (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n u : ℝ → ℝ) x *
        extremalSplineDeriv n k n a x) volume a 1 := by
    refine (hint_poly a 1 (Ioo_subset_Icc_self ha) (right_mem_Icc.2 zero_le_one) ha.2.le
      (derivative^[n] (extremalSplineRightPoly n k a))).congr_ae ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun x hx ↦ ?_)
    rw [uIoc_of_le ha.2.le] at hx
    simp only [extremalSplineDeriv, not_le.mpr hx.1, ↓reduceIte]
  have hsplit : ∫ x in (0 : ℝ)..1,
        (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n u : ℝ → ℝ) x * extremalSplineDeriv n k n a x =
      (∫ x in (0 : ℝ)..a,
        (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n u : ℝ → ℝ) x *
          (derivative^[n] (extremalSplineLeftPoly n k a)).eval x) +
      (∫ x in a..1,
        (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n u : ℝ → ℝ) x *
          (derivative^[n] (extremalSplineRightPoly n k a)).eval x) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hintL hintR]
    congr 1
    · refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le ha.1.le] at hx
      simp only [extremalSplineDeriv, hx.2, ↓reduceIte]
    · refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with x hx
      rw [uIoc_of_le ha.2.le] at hx
      simp only [extremalSplineDeriv, not_le.mpr hx.1, ↓reduceIte]
  have hibpL := ibp_iteratedDeriv_poly n u (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self ha)
    ha.1.le n (le_refl n) (derivative^[n] (extremalSplineLeftPoly n k a))
  have hibpR := ibp_iteratedDeriv_poly n u (Ioo_subset_Icc_self ha) (right_mem_Icc.2 zero_le_one)
    ha.2.le n (le_refl n) (derivative^[n] (extremalSplineRightPoly n k a))
  rw [← Function.iterate_add_apply, ← two_mul] at hibpL hibpR
  have hzeroL : derivative^[2 * n] (extremalSplineLeftPoly n k a) = 0 :=
    iterate_derivative_eq_zero
      (Nat.lt_succ_of_le (natDegree_extremalSplineLeftPoly_le hk a) |>.trans_eq
        (by omega : 2 * n - 1 + 1 = 2 * n))
  have hzeroR : derivative^[2 * n] (extremalSplineRightPoly n k a) = 0 :=
    iterate_derivative_eq_zero
      (Nat.lt_succ_of_le (natDegree_extremalSplineRightPoly_le n k a) |>.trans_eq
        (by omega : 2 * n - 1 + 1 = 2 * n))
  simp only [hzeroL, eval_zero, mul_zero, intervalIntegral.integral_zero, add_zero] at hibpL
  simp only [hzeroR, eval_zero, mul_zero, intervalIntegral.integral_zero, add_zero] at hibpR
  rw [hcongr, hsplit, hibpL, hibpR, ← Finset.sum_add_distrib]
  let j0 : Fin n := ⟨n - 1 - k, by omega⟩
  have hterm : ∀ j : Fin n,
      (-1 : ℝ) ^ j.val *
          (TauCeti.Wkp.intervalDerivRepL (n := n) (by norm_num : (0 : ℝ) < 1) (n - 1 - j.val)
              (by have := j.isLt; omega)
              (u : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)
              ⟨a, Ioo_subset_Icc_self ha⟩ *
              (derivative^[j.val] (derivative^[n] (extremalSplineLeftPoly n k a))).eval a -
            TauCeti.Wkp.intervalDerivRepL (n := n) (by norm_num : (0 : ℝ) < 1) (n - 1 - j.val)
              (by have := j.isLt; omega)
              (u : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)
              ⟨0, left_mem_Icc.2 zero_le_one⟩ *
              (derivative^[j.val] (derivative^[n] (extremalSplineLeftPoly n k a))).eval 0) +
        (-1 : ℝ) ^ j.val *
          (TauCeti.Wkp.intervalDerivRepL (n := n) (by norm_num : (0 : ℝ) < 1) (n - 1 - j.val)
              (by have := j.isLt; omega)
              (u : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)
              ⟨1, right_mem_Icc.2 zero_le_one⟩ *
              (derivative^[j.val] (derivative^[n] (extremalSplineRightPoly n k a))).eval 1 -
            TauCeti.Wkp.intervalDerivRepL (n := n) (by norm_num : (0 : ℝ) < 1) (n - 1 - j.val)
              (by have := j.isLt; omega)
              (u : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)
              ⟨a, Ioo_subset_Icc_self ha⟩ *
              (derivative^[j.val] (derivative^[n] (extremalSplineRightPoly n k a))).eval a) =
      if j = j0 then
        TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) k hk
          (u : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)
          ⟨a, Ioo_subset_Icc_self ha⟩
      else 0 := by
    intro j
    have hj := j.isLt
    rw [TauCeti.Wkp0.intervalDerivRepL_left_eq_zero (by norm_num : (0 : ℝ) < 1)
          (n - 1 - j.val) (by omega) u,
      TauCeti.Wkp0.intervalDerivRepL_right_eq_zero (by norm_num : (0 : ℝ) < 1)
          (n - 1 - j.val) (by omega) u,
      zero_mul, sub_zero, zero_mul, zero_sub]
    simp only [← Function.iterate_add_apply, add_comm j.val n]
    have hdiff_eval : (derivative^[n + j.val] (extremalSplineLeftPoly n k a)).eval a -
        (derivative^[n + j.val] (extremalSplineRightPoly n k a)).eval a =
        if j = j0 then -((-1 : ℝ) ^ (n - k)) else 0 := by
      have hd := congrArg (fun p : ℝ[X] ↦ (derivative^[n + j.val] p).eval a)
        (extremalSplineRightPoly_sub_leftPoly hk a)
      rw [iterate_map_sub, eval_sub, iterate_derivative_C_mul, eval_mul, eval_C] at hd
      have hfactor : (derivative^[n + j.val] ((X - C a : ℝ[X]) ^ (2 * n - 1 - k))).eval a =
          if j = j0 then ((2 * n - 1 - k)! : ℝ) else 0 := by
        split_ifs with hjk
        · have hv : j.val = n - 1 - k := congrArg Fin.val hjk
          rw [show n + j.val = 2 * n - 1 - k by omega, iterate_derivative_X_sub_C_pow_self, eval_C]
        · have hv : j.val ≠ n - 1 - k := fun h ↦ hjk (Fin.ext h)
          rcases lt_or_gt_of_ne (show n + j.val ≠ 2 * n - 1 - k by omega) with hlt | hgt
          · obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * n - 1 - k = (n + j.val) + (m + 1) :=
              ⟨2 * n - 2 - k - (n + j.val), by omega⟩
            rw [hm]
            rcases pow_sub_dvd_iterate_derivative_pow (X - C a : ℝ[X]) ((n + j.val) + (m + 1))
                (n + j.val) with ⟨q, hq⟩
            rw [Nat.add_sub_cancel_left] at hq
            rw [hq, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self,
              zero_pow (Nat.succ_ne_zero m), zero_mul]
          · rw [iterate_derivative_eq_zero]
            · simp
            · have h1 : (X - C a : ℝ[X]).natDegree ≤ 1 :=
                (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
              have hdegp := (natDegree_pow_le (p := X - C a) (n := 2 * n - 1 - k)).trans
                (by have := Nat.mul_le_mul_left (2 * n - 1 - k) h1; omega)
              omega
      rw [hfactor] at hd
      split_ifs at hd ⊢
      · rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (2 * n - 1 - k).factorial_ne_zero)] at hd
        linarith
      · rw [mul_zero, sub_eq_zero] at hd
        linarith
    have halg : (-1 : ℝ) ^ j.val *
          (TauCeti.Wkp.intervalDerivRepL (n := n) (by norm_num : (0 : ℝ) < 1) (n - 1 - j.val)
              (by omega) (u : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)
              ⟨a, Ioo_subset_Icc_self ha⟩ *
            (derivative^[n + j.val] (extremalSplineLeftPoly n k a)).eval a) +
          (-1 : ℝ) ^ j.val *
            -(TauCeti.Wkp.intervalDerivRepL (n := n) (by norm_num : (0 : ℝ) < 1) (n - 1 - j.val)
                (by omega) (u : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)
                ⟨a, Ioo_subset_Icc_self ha⟩ *
              (derivative^[n + j.val] (extremalSplineRightPoly n k a)).eval a) =
        (-1 : ℝ) ^ j.val *
          TauCeti.Wkp.intervalDerivRepL (n := n) (by norm_num : (0 : ℝ) < 1) (n - 1 - j.val)
            (by omega) (u : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)
            ⟨a, Ioo_subset_Icc_self ha⟩ *
          ((derivative^[n + j.val] (extremalSplineLeftPoly n k a)).eval a -
            (derivative^[n + j.val] (extremalSplineRightPoly n k a)).eval a) := by ring
    rw [halg, hdiff_eval]
    split_ifs with hjk
    · subst hjk
      have hrep_eq :
          TauCeti.Wkp.intervalDerivRepL (n := n) (by norm_num : (0 : ℝ) < 1) (n - 1 - j0.val)
              (by omega) (u : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)
              ⟨a, Ioo_subset_Icc_self ha⟩ =
          TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) k hk
              (u : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)
              ⟨a, Ioo_subset_Icc_self ha⟩ := by
        have hk_eq : n - 1 - j0.val = k := by dsimp only [j0]; omega
        have hcongr_k : ∀ {k₁ k₂ : ℕ} (h1 : k₁ < n) (h2 : k₂ < n), k₁ = k₂ →
            TauCeti.Wkp.intervalDerivRepL (n := n) (by norm_num : (0 : ℝ) < 1) k₁ h1
              (u : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)
              ⟨a, Ioo_subset_Icc_self ha⟩ =
            TauCeti.Wkp.intervalDerivRepL (n := n) (by norm_num : (0 : ℝ) < 1) k₂ h2
              (u : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)
              ⟨a, Ioo_subset_Icc_self ha⟩ := by
          rintro k₁ _ h1 h2 rfl; rfl
        exact hcongr_k _ hk hk_eq
      rw [hrep_eq,
        show (-1 : ℝ) ^ j0.val *
            TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) k hk
              (u : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)
              ⟨a, Ioo_subset_Icc_self ha⟩ *
            -((-1 : ℝ) ^ (n - k)) =
          ((-1 : ℝ) ^ (n - 1 - k) * (-1 : ℝ) ^ (n - k)) * (-1 : ℝ) *
            TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) k hk
              (u : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)
              ⟨a, Ioo_subset_Icc_self ha⟩ by dsimp only [j0]; ring,
        ← pow_add,
        show n - 1 - k + (n - k) = 2 * (n - 1 - k) + 1 by omega,
        pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
      ring
    · simp
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]

/-- **Exact squared `L^2(0, 1)` energy of `extremalSobolev`**:
`‖T_n(G_{n,k,a})‖_{L^2(0, 1)}^2 = R_k(G_{n,k,a})(a)` for `k < n` and `a ∈ (0, 1)`. -/
theorem norm_intervalTopDerivL_extremalSobolev_sq_eq {n k : ℕ} (hk : k < n) {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    ‖TauCeti.Wkp0.intervalTopDerivL 0 1 2 n (extremalSobolev n k hk a ha)‖ ^ 2 =
      TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) k hk
        (extremalSobolev n k hk a ha : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)
        ⟨a, Ioo_subset_Icc_self ha⟩ := by
  let g := TauCeti.Wkp0.intervalTopDerivL 0 1 2 n (extremalSobolev n k hk a ha)
  have hnorm : ‖g‖ ^ 2 = ∫ x in (0 : ℝ)..1, (g : ℝ → ℝ) x * (g : ℝ → ℝ) x := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  rw [hnorm]
  exact integral_intervalTopDerivL_mul_extremalSobolev_eq hk ha (extremalSobolev n k hk a ha)

end SobolevLiftingAndReproducing

end Papers.arxiv_2606_22646
