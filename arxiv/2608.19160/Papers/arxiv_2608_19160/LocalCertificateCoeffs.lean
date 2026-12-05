module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Planat, Patrick Solé, "Second-Level
   Concavity of the Riemann Ξ Kernel", arXiv:2608.19160, https://arxiv.org/abs/2608.19160.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Papers.arxiv_2608_19160.Defs

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Complex.ParameterSeries

/-!
# Taylor Coefficient Formulas and Cauchy Tail Bounds near the Modular Point

This module provides the analytic ingredients for the local certificate on $[0, 0.022]$:

1. **Integer polynomial recurrence and Taylor coefficients**: defines `taylorPolyP` satisfying
   $P_0(x) = 2x - 3$ and $P_{n+1}(x) = (5 - 4x) P_n(x) + 4x P_n'(x)$, proves the coefficient-sum
   bound $A_{n+1} \le (9 + 4(n + 1)) A_n$, the exact derivative formula for each theta summand,
   termwise differentiation at $r = 0$, and the Taylor coefficient identity `sFun_taylor_coeff`.
2. **Complex Cauchy remainder and disk bounds**: proves the general Cauchy remainder estimate
   `cauchy_taylor_tail_bound`, bounds `sFunComplex` on $|z| \le 9 / 100$, and derives degree-$41$
   Cauchy remainder bounds for `laguerreF` and `curvatureC` on $[0, 0.022]$.
3. **Rescaled Taylor recurrences and theta tail bound**: expresses the rescaled Taylor
   coefficients of `laguerreF` and `curvatureC` via Cauchy products of the rescaled coefficients
   of `sFun` and proves an explicit bound on the omitted $m \ge 7$ theta-series tail.

All proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2608_19160

open Filter Metric Polynomial Set Topology
open scoped NNReal ENNReal

/-! ### 1. Integer Polynomial Recurrence and Taylor Coefficients -/

/-- Integer polynomial sequence defined by $P_0(x) = 2x - 3$ and
$P_{n+1}(x) = (5 - 4x) P_n(x) + 4x P_n'(x)$. -/
noncomputable def taylorPolyP : ℕ → Polynomial ℤ
  | 0 => 2 * Polynomial.X - 3
  | n + 1 =>
    (5 - 4 * Polynomial.X) * taylorPolyP n +
      4 * Polynomial.X * Polynomial.derivative (taylorPolyP n)

/-- Base case $P_0(x) = 2x - 3$ of `taylorPolyP`. -/
@[simp] theorem taylorPolyP_zero : taylorPolyP 0 = 2 * Polynomial.X - 3 := by rfl

/-- Recurrence step $P_{n+1}(x) = (5 - 4x) P_n(x) + 4x P_n'(x)$ of `taylorPolyP`. -/
@[simp] theorem taylorPolyP_succ (n : ℕ) :
    taylorPolyP (n + 1) =
      (5 - 4 * Polynomial.X) * taylorPolyP n +
        4 * Polynomial.X * Polynomial.derivative (taylorPolyP n) := by rfl

/-- Coefficient recurrence for `taylorPolyP`. -/
theorem coeff_taylorPolyP_succ (n i : ℕ) :
    (taylorPolyP (n + 1)).coeff i =
      (5 + 4 * (i : ℤ)) * (taylorPolyP n).coeff i -
        if i = 0 then 0 else 4 * (taylorPolyP n).coeff (i - 1) := by
  rw [taylorPolyP_succ, Polynomial.coeff_add, sub_mul, Polynomial.coeff_sub,
    show (5 : Polynomial ℤ) = Polynomial.C 5 from rfl,
    show (4 : Polynomial ℤ) * Polynomial.X = Polynomial.C 4 * Polynomial.X from rfl,
    Polynomial.coeff_C_mul, mul_assoc, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  cases i with
  | zero => simp
  | succ j =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Polynomial.coeff_X_mul,
      Polynomial.coeff_derivative]
    push_cast; ring

/-- Degree bound $\deg P_n \le n + 1$. -/
theorem natDegree_taylorPolyP_le (n : ℕ) : (taylorPolyP n).natDegree ≤ n + 1 := by
  induction n with
  | zero =>
    rw [taylorPolyP_zero]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    exact Polynomial.natDegree_mul_le.trans (by simp)
  | succ n ih =>
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_taylorPolyP_succ]
    have h1 : (taylorPolyP n).coeff i = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have h2 : (taylorPolyP n).coeff (i - 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    split_ifs <;> simp [h1, h2]

/-- Sum $A_n = \sum_{i=0}^{n+1} |[x^i] P_n(x)|$ of absolute coefficients of `taylorPolyP n`. -/
noncomputable def taylorPolyPCoeffSum (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 2), ((taylorPolyP n).coeff i).natAbs

/-- Definitional expansion of `taylorPolyPCoeffSum`. -/
theorem taylorPolyPCoeffSum_def (n : ℕ) :
    taylorPolyPCoeffSum n = ∑ i ∈ Finset.range (n + 2), ((taylorPolyP n).coeff i).natAbs := by rfl

/-- Base value $A_0 = 5$. -/
@[simp] theorem taylorPolyPCoeffSum_zero : taylorPolyPCoeffSum 0 = 5 := by
  rw [taylorPolyPCoeffSum_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp [taylorPolyP_zero, Polynomial.coeff_X]

/-- Coefficient-sum growth bound $A_{n+1} \le (9 + 4(n + 1)) A_n$. -/
theorem taylorPolyPCoeffSum_succ_le (n : ℕ) :
    taylorPolyPCoeffSum (n + 1) ≤ (9 + 4 * (n + 1)) * taylorPolyPCoeffSum n := by
  have hzero : (taylorPolyP n).coeff (n + 2) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (natDegree_taylorPolyP_le n) (by omega))
  have hstep : ∀ i ∈ Finset.range (n + 3),
      ((taylorPolyP (n + 1)).coeff i).natAbs ≤
        (5 + 4 * (n + 1)) * ((taylorPolyP n).coeff i).natAbs +
          if i = 0 then 0 else 4 * ((taylorPolyP n).coeff (i - 1)).natAbs := fun i hi ↦ by
    rw [coeff_taylorPolyP_succ]
    refine (Int.natAbs_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [Int.natAbs_mul]
      have hpos : ((5 + 4 * (i : ℤ)) : ℤ).natAbs = 5 + 4 * i := by omega
      rw [hpos]
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) with hlt | rfl
      · exact Nat.mul_le_mul_right _ (by omega)
      · simp [hzero]
    · split_ifs
      · simp
      · rw [Int.natAbs_mul]; simp
  calc taylorPolyPCoeffSum (n + 1)
      ≤ ∑ i ∈ Finset.range (n + 3),
          ((5 + 4 * (n + 1)) * ((taylorPolyP n).coeff i).natAbs +
            if i = 0 then 0 else 4 * ((taylorPolyP n).coeff (i - 1)).natAbs) :=
        Finset.sum_le_sum hstep
    _ = (5 + 4 * (n + 1)) * (∑ i ∈ Finset.range (n + 3), ((taylorPolyP n).coeff i).natAbs) +
          ∑ i ∈ Finset.range (n + 3),
            (if i = 0 then 0 else 4 * ((taylorPolyP n).coeff (i - 1)).natAbs) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = (5 + 4 * (n + 1)) * taylorPolyPCoeffSum n + 4 * taylorPolyPCoeffSum n := by
        rw [Finset.sum_range_succ, hzero, Int.natAbs_zero, add_zero, ← taylorPolyPCoeffSum_def,
          Finset.sum_range_succ']
        simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel, ← Finset.mul_sum,
          ← taylorPolyPCoeffSum_def]
    _ = (9 + 4 * (n + 1)) * taylorPolyPCoeffSum n := by ring

/-- Exact $n$-th derivative formula for the $(m + 1)$-th theta-kernel summand:
$$\phi_{m+1}^{(n)}(r) = q e^{5r - q e^{4r}} P_n(q e^{4r}), \qquad q = \pi (m + 1)^2.$$ -/
theorem iteratedDeriv_riemannThetaKernelTerm (m n : ℕ) (r : ℝ) :
    iteratedDeriv n (riemannThetaKernelTerm m) r =
      let q := Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2
      q * Real.exp (5 * r - q * Real.exp (4 * r)) *
        Polynomial.aeval (q * Real.exp (4 * r)) (taylorPolyP n) := by
  set q : ℝ := Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2
  induction n generalizing r with
  | zero =>
    rw [iteratedDeriv_zero, riemannThetaKernelTerm_def, taylorPolyP_zero]
    simp only [map_sub, map_mul, map_ofNat, aeval_X]; ring
  | succ n ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv n (riemannThetaKernelTerm m) = fun x : ℝ ↦
        q * Real.exp (5 * x - q * Real.exp (4 * x)) *
          Polynomial.aeval (q * Real.exp (4 * x)) (taylorPolyP n) from funext ih]
    have hu : HasDerivAt (fun x : ℝ ↦ q * Real.exp (4 * x)) (4 * (q * Real.exp (4 * r))) r := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 4 * x) 4 r := by
        simpa using (hasDerivAt_id r).const_mul (4 : ℝ)
      exact ((h1.exp).const_mul q).congr_deriv (by ring)
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (5 * x - q * Real.exp (4 * x)))
        (Real.exp (5 * r - q * Real.exp (4 * r)) * (5 - 4 * (q * Real.exp (4 * r)))) r := by
      have h5 : HasDerivAt (fun x : ℝ ↦ 5 * x) 5 r := by
        simpa using (hasDerivAt_id r).const_mul (5 : ℝ)
      exact (h5.sub hu).exp
    have hpoly : HasDerivAt (fun x : ℝ ↦ Polynomial.aeval (q * Real.exp (4 * x)) (taylorPolyP n))
        (Polynomial.aeval (q * Real.exp (4 * r)) (Polynomial.derivative (taylorPolyP n)) *
          (4 * (q * Real.exp (4 * r)))) r := by
      simpa only [Function.comp_def] using
        (Polynomial.hasDerivAt_aeval (q := taylorPolyP n) (q * Real.exp (4 * r))).comp r hu
    have hmul := (hexp.const_mul q).fun_mul hpoly
    rw [hmul.deriv, taylorPolyP_succ]
    simp only [map_add, map_sub, map_mul, map_ofNat, aeval_X]; ring

private lemma norm_thetaTerm_le {m : ℕ} {r : ℂ} {δ M4 M5 : ℝ}
    (hδ : δ ≤ (Complex.exp (4 * r)).re) (hM4 : ‖Complex.exp (4 * r)‖ ≤ M4)
    (hM5 : ‖Complex.exp (5 * r)‖ ≤ M5) :
    ‖riemannThetaKernelComplexTerm m r‖ ≤
      (2 * Real.pi ^ 2 * M4 * M5) *
        (((m + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * δ)) +
      (3 * Real.pi * M5) *
        (((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * δ)) := by
  have hM4_nn : 0 ≤ M4 := (norm_nonneg _).trans hM4
  have hM5_nn : 0 ≤ M5 := (norm_nonneg _).trans hM5
  set q : ℝ := Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2
  have hq_nn : 0 ≤ q := by positivity
  rw [riemannThetaKernelComplexTerm_def, mul_assoc (2 : ℂ),
    show (Real.pi : ℂ) * ((m + 1 : ℕ) : ℂ) ^ 2 = (q : ℂ) by simp [q], norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hq_nn]
  have hlin : ‖2 * (q : ℂ) * Complex.exp (4 * r) - 3‖ ≤ 2 * q * M4 + 3 :=
    (norm_sub_le _ _).trans <| by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hq_nn,
        Complex.norm_ofNat]; gcongr
  have hexp : ‖Complex.exp (5 * r - (q : ℂ) * Complex.exp (4 * r))‖ ≤ M5 * Real.exp (-q * δ) := by
    rw [Complex.exp_sub, norm_div, Complex.norm_exp, Complex.norm_exp, Complex.re_ofReal_mul,
      div_eq_mul_inv, ← Real.exp_neg]
    exact mul_le_mul (by simpa [Complex.norm_exp] using hM5)
      (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le hM5_nn
  calc q * ‖2 * (q : ℂ) * Complex.exp (4 * r) - 3‖ *
        ‖Complex.exp (5 * r - (q : ℂ) * Complex.exp (4 * r))‖
      ≤ q * (2 * q * M4 + 3) * (M5 * Real.exp (-q * δ)) := by gcongr
    _ = _ := by
      dsimp only [q]
      rw [show -(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2) * δ =
        -Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * δ by ring]; ring

private lemma sq_div_two_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 2 / 2 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma exp_pow_le_of_le {x b : ℝ} {k : ℕ} (hk : 0 < k) (hb : 0 ≤ b)
    (h : Real.exp ((k : ℝ) * x) ≤ b ^ k) : Real.exp x ≤ b := by
  have h1 : (Real.exp x) ^ k ≤ b ^ k := by rw [← Real.exp_nat_mul]; exact h
  exact le_of_pow_le_pow_left₀ hk.ne' hb h1

private lemma exp_two_thirds_le_two : Real.exp (2 / 3 : ℝ) ≤ 2 := by
  refine exp_pow_le_of_le (k := 3) (by positivity) (by norm_num) ?_
  rw [show ((3 : ℕ) : ℝ) * (2 / 3 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
  have he := Real.exp_one_lt_d9
  nlinarith [Real.exp_pos 1]

private lemma exp_five_sixths_le_three : Real.exp (5 / 6 : ℝ) ≤ 3 := by
  refine exp_pow_le_of_le (k := 6) (by positivity) (by norm_num) ?_
  rw [show ((6 : ℕ) : ℝ) * (5 / 6 : ℝ) = (5 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
  have he : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
  calc (Real.exp 1) ^ 5 ≤ (272 / 100 : ℝ) ^ 5 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le he 5
    _ ≤ 3 ^ 6 := by norm_num

private lemma norm_thetaTerm_le_on_sixth {m : ℕ} {r : ℂ}
    (hr : r ∈ Metric.closedBall (0 : ℂ) (1 / 6)) :
    ‖riemannThetaKernelComplexTerm m r‖ ≤
      25000 * Real.exp (-(11 / 10 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2) := by
  have hrn : ‖r‖ ≤ 1 / 6 := by simpa [Metric.mem_closedBall, dist_zero_right] using hr
  have hre : |r.re| ≤ 1 / 6 := (Complex.abs_re_le_norm r).trans hrn
  have him : |r.im| ≤ 1 / 6 := (Complex.abs_im_le_norm r).trans hrn
  have h4re_hi : 4 * r.re ≤ 2 / 3 := by linarith [(abs_le.mp hre).2]
  have h4re_lo : -(2 / 3 : ℝ) ≤ 4 * r.re := by linarith [(abs_le.mp hre).1]
  have h5re_hi : 5 * r.re ≤ 5 / 6 := by linarith [(abs_le.mp hre).2]
  have hM4 : ‖Complex.exp (4 * r)‖ ≤ 2 := by
    rw [Complex.norm_exp, show (4 * r).re = 4 * r.re by simp]
    exact (Real.exp_le_exp.mpr h4re_hi).trans exp_two_thirds_le_two
  have hM5 : ‖Complex.exp (5 * r)‖ ≤ 3 := by
    rw [Complex.norm_exp, show (5 * r).re = 5 * r.re by simp]
    exact (Real.exp_le_exp.mpr h5re_hi).trans exp_five_sixths_le_three
  have hexp_lo : (1 / 2 : ℝ) ≤ Real.exp (4 * r.re) := by
    have hinv : (1 / 2 : ℝ) ≤ (Real.exp (2 / 3))⁻¹ := by
      rw [one_div]; exact inv_anti₀ (Real.exp_pos _) exp_two_thirds_le_two
    exact hinv.trans (by rw [← Real.exp_neg]; exact Real.exp_le_exp.mpr h4re_lo)
  have hcos_lo : (7 / 9 : ℝ) ≤ Real.cos (4 * r.im) := by
    have hsq : (4 * r.im) ^ 2 ≤ (2 / 3 : ℝ) ^ 2 := by
      rw [← sq_abs (4 * r.im)]
      have habs : |4 * r.im| ≤ 2 / 3 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    linarith [Real.one_sub_sq_div_two_le_cos (x := 4 * r.im)]
  have hδ : (7 / 18 : ℝ) ≤ (Complex.exp (4 * r)).re := by
    rw [Complex.exp_re, show (4 * r).re = 4 * r.re by simp, show (4 * r).im = 4 * r.im by simp]
    nlinarith
  have hbase := norm_thetaTerm_le (m := m) hδ hM4 hM5
  set x : ℝ := ((m + 1 : ℕ) : ℝ) ^ 2
  have hx0 : 0 ≤ x := sq_nonneg _
  have hpi_gt : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hpi_lt : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
  have hexp_split : Real.exp (-Real.pi * x * (7 / 18)) ≤
      Real.exp (-(1 / 10 : ℝ) * x) * Real.exp (-(11 / 10 : ℝ) * x) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hx4 : x ^ 2 * Real.exp (-(1 / 10 : ℝ) * x) ≤ 200 := by
    have hq := sq_div_two_le_exp (x := (1 / 10 : ℝ) * x) (by positivity)
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    nlinarith
  have hx2 : x * Real.exp (-(1 / 10 : ℝ) * x) ≤ 10 := by
    have hl := Real.add_one_le_exp ((1 / 10 : ℝ) * x)
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    nlinarith
  have h1 : (2 * Real.pi ^ 2 * 2 * 3) ≤ 120 := by nlinarith
  have h2 : (3 * Real.pi * 3) ≤ 30 := by nlinarith
  have hpow4 : ((m + 1 : ℕ) : ℝ) ^ 4 = x ^ 2 := by dsimp [x]; ring
  calc ‖riemannThetaKernelComplexTerm m r‖
      ≤ (2 * Real.pi ^ 2 * 2 * 3) * (x ^ 2 * Real.exp (-Real.pi * x * (7 / 18))) +
        (3 * Real.pi * 3) * (x * Real.exp (-Real.pi * x * (7 / 18))) := by
          simpa only [hpow4, x] using hbase
    _ ≤ 120 * (x ^ 2 * (Real.exp (-(1 / 10 : ℝ) * x) * Real.exp (-(11 / 10 : ℝ) * x))) +
        30 * (x * (Real.exp (-(1 / 10 : ℝ) * x) * Real.exp (-(11 / 10 : ℝ) * x))) := by
          gcongr
    _ = (120 * (x ^ 2 * Real.exp (-(1 / 10 : ℝ) * x)) +
         30 * (x * Real.exp (-(1 / 10 : ℝ) * x))) * Real.exp (-(11 / 10 : ℝ) * x) := by ring
    _ ≤ (120 * 200 + 30 * 10) * Real.exp (-(11 / 10 : ℝ) * x) := by gcongr
    _ ≤ 25000 * Real.exp (-(11 / 10 : ℝ) * x) := by gcongr; norm_num

private lemma summable_exp_neg_sq {c : ℝ} (hc : 0 < c) :
    Summable fun m : ℕ ↦ Real.exp (-c * ((m + 1 : ℕ) : ℝ) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun m ↦ ?_)
    (summable_geometric_of_lt_one (Real.exp_pos (-c)).le (Real.exp_lt_one_iff.mpr (by linarith)))
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.mpr ?_
  have hsq : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
  nlinarith

private lemma norm_iteratedDeriv_thetaTerm_zero_le (m n : ℕ) :
    ‖iteratedDeriv n (riemannThetaKernelComplexTerm m) 0‖ ≤
      (n.factorial : ℝ) * (25000 * Real.exp (-(11 / 10 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2)) /
        (1 / 6 : ℝ) ^ n := by
  have hdiff : Differentiable ℂ (riemannThetaKernelComplexTerm m) := by
    change Differentiable ℂ (fun r : ℂ ↦ riemannThetaKernelComplexTerm m r)
    simp only [riemannThetaKernelComplexTerm_def]; fun_prop
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
    (by positivity : (0 : ℝ) < 1 / 6) hdiff.differentiableOn.diffContOnCl fun z hz ↦
      norm_thetaTerm_le_on_sixth (Metric.sphere_subset_closedBall hz)

private lemma tendstoLocallyUniformlyOn_iteratedDeriv {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hF : ∀ N, DifferentiableOn ℂ (F N) U)
    (htend : TendstoLocallyUniformlyOn F f atTop U) (n : ℕ) :
    (∀ N, DifferentiableOn ℂ (iteratedDeriv n (F N)) U) ∧
      TendstoLocallyUniformlyOn (fun N z ↦ iteratedDeriv n (F N) z)
        (iteratedDeriv n f) atTop U := by
  induction n with
  | zero =>
    exact ⟨fun N ↦ by simpa only [iteratedDeriv_zero] using hF N,
      by simpa only [iteratedDeriv_zero] using htend⟩
  | succ n ih =>
    refine ⟨fun N ↦ ?_, ?_⟩
    · have hcd : ContDiffOn ℂ ⊤ (iteratedDeriv n (F N)) U := (ih.1 N).contDiffOn hU
      have hd : ContDiffOn ℂ ⊤ (deriv (iteratedDeriv n (F N))) U := hcd.deriv_of_isOpen hU (by simp)
      have hdiff := hd.differentiableOn (by simp)
      simpa only [iteratedDeriv_succ] using hdiff
    · have hder := ih.2.deriv (Eventually.of_forall ih.1) hU
      simpa only [Function.comp_def, iteratedDeriv_succ] using hder

private lemma ofReal_iteratedDeriv_thetaTerm (m n : ℕ) :
    ContDiff ℝ ⊤ (iteratedDeriv n (riemannThetaKernelTerm m)) ∧
      Differentiable ℂ (iteratedDeriv n (riemannThetaKernelComplexTerm m)) ∧
      ∀ r : ℝ, ((iteratedDeriv n (riemannThetaKernelTerm m) r : ℝ) : ℂ) =
        iteratedDeriv n (riemannThetaKernelComplexTerm m) (r : ℂ) := by
  have hdiffC : Differentiable ℂ (riemannThetaKernelComplexTerm m) := by
    change Differentiable ℂ (fun z : ℂ ↦ riemannThetaKernelComplexTerm m z)
    simp only [riemannThetaKernelComplexTerm_def]; fun_prop
  have hcdR : ContDiff ℝ ⊤ (riemannThetaKernelTerm m) := by
    change ContDiff ℝ ⊤ (fun x : ℝ ↦ riemannThetaKernelTerm m x)
    simp only [riemannThetaKernelTerm_def]; fun_prop
  induction n with
  | zero =>
    exact ⟨by simpa only [iteratedDeriv_zero] using hcdR,
      by simpa only [iteratedDeriv_zero] using hdiffC,
      fun r ↦ by simp [riemannThetaKernelComplexTerm_ofReal]⟩
  | succ n ih =>
    rcases ih with ⟨hcdRn, hdiffCn, heq⟩
    have hcdR' : ContDiff ℝ ⊤ (deriv (iteratedDeriv n (riemannThetaKernelTerm m))) := hcdRn.deriv'
    have hcdCn : ContDiff ℂ ⊤ (iteratedDeriv n (riemannThetaKernelComplexTerm m)) :=
      hdiffCn.contDiff
    have hcdC' : ContDiff ℂ ⊤ (deriv (iteratedDeriv n (riemannThetaKernelComplexTerm m))) :=
      hcdCn.deriv'
    have hdiffC' : Differentiable ℂ (deriv (iteratedDeriv n (riemannThetaKernelComplexTerm m))) :=
      hcdC'.differentiable (by simp)
    refine ⟨by simpa only [iteratedDeriv_succ] using hcdR',
      by simpa only [iteratedDeriv_succ] using hdiffC', fun r ↦ ?_⟩
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hr := (hcdRn.differentiable (by simp) r).hasDerivAt.ofReal_comp
    have hc := (hdiffCn (r : ℂ)).hasDerivAt.comp_ofReal
    have hfun : (fun x : ℝ ↦ ((iteratedDeriv n (riemannThetaKernelTerm m) x : ℝ) : ℂ)) =
        fun x : ℝ ↦ iteratedDeriv n (riemannThetaKernelComplexTerm m) (x : ℂ) := funext heq
    exact (hfun ▸ hr).unique hc

/-- Termwise `HasSum` expansion of the $n$-th derivative of `riemannThetaKernel` at $r = 0$. -/
theorem hasSum_iteratedDeriv_riemannThetaKernel_zero (n : ℕ) :
    HasSum
      (fun m : ℕ ↦
        let q := Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2
        q * Real.exp (-q) * Polynomial.aeval q (taylorPolyP n))
      (iteratedDeriv n riemannThetaKernel 0) := by
  have hU_open : IsOpen (Metric.ball (0 : ℂ) (1 / 6)) := Metric.isOpen_ball
  have hF_diff : ∀ N : ℕ, DifferentiableOn ℂ
      (fun z ↦ ∑ m ∈ Finset.range N, riemannThetaKernelComplexTerm m z)
      (Metric.ball (0 : ℂ) (1 / 6)) := fun N ↦
    (Differentiable.fun_sum fun m _ ↦ by
      change Differentiable ℂ (fun z : ℂ ↦ riemannThetaKernelComplexTerm m z)
      simp only [riemannThetaKernelComplexTerm_def]; fun_prop).differentiableOn
  have hu : Summable fun m : ℕ ↦
      25000 * Real.exp (-(11 / 10 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_exp_neg_sq (by positivity)).mul_left 25000
  have htend_unif : TendstoUniformlyOn
      (fun N z ↦ ∑ m ∈ Finset.range N, riemannThetaKernelComplexTerm m z)
      riemannThetaKernelComplex atTop (Metric.ball (0 : ℂ) (1 / 6)) := by
    rw [show riemannThetaKernelComplex = fun z ↦ ∑' m, riemannThetaKernelComplexTerm m z from
      funext riemannThetaKernelComplex_def]
    exact tendstoUniformlyOn_tsum_nat hu fun m _ hz ↦
      norm_thetaTerm_le_on_sixth (Metric.ball_subset_closedBall hz)
  have htend_n := (tendstoLocallyUniformlyOn_iteratedDeriv hU_open hF_diff
    htend_unif.tendstoLocallyUniformlyOn n).2
  have hpt : Tendsto
      (fun N ↦ iteratedDeriv n (fun z ↦ ∑ m ∈ Finset.range N, riemannThetaKernelComplexTerm m z) 0)
      atTop (𝓝 (iteratedDeriv n riemannThetaKernelComplex 0)) :=
    htend_n.tendsto_at (Metric.mem_ball_self (by positivity))
  have hsum_eq : ∀ N : ℕ,
      iteratedDeriv n (fun z ↦ ∑ m ∈ Finset.range N, riemannThetaKernelComplexTerm m z) 0 =
        ∑ m ∈ Finset.range N, iteratedDeriv n (riemannThetaKernelComplexTerm m) 0 := fun N ↦ by
    have hcd : ∀ m ∈ Finset.range N,
        ContDiffAt ℂ (n : WithTop ℕ∞) (riemannThetaKernelComplexTerm m) 0 := by
      intro m _
      have hd : Differentiable ℂ (riemannThetaKernelComplexTerm m) := by
        change Differentiable ℂ (fun z : ℂ ↦ riemannThetaKernelComplexTerm m z)
        simp only [riemannThetaKernelComplexTerm_def]; fun_prop
      exact (hd.contDiff (n := (n : WithTop ℕ∞))).contDiffAt
    simpa using iteratedDeriv_fun_sum (I := Finset.range N) hcd
  have htend_C : Tendsto
      (fun N ↦ ∑ m ∈ Finset.range N, iteratedDeriv n (riemannThetaKernelComplexTerm m) 0)
      atTop (𝓝 (iteratedDeriv n riemannThetaKernelComplex 0)) := by
    simpa only [hsum_eq] using hpt
  have hsum_norm : Summable fun m : ℕ ↦ ‖iteratedDeriv n (riemannThetaKernelComplexTerm m) 0‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun m ↦ norm_iteratedDeriv_thetaTerm_zero_le m n)
      ((hu.mul_left (n.factorial : ℝ)).div_const ((1 / 6 : ℝ) ^ n))
  have hhasSum_C : HasSum (fun m ↦ iteratedDeriv n (riemannThetaKernelComplexTerm m) 0)
      (iteratedDeriv n riemannThetaKernelComplex 0) :=
    (hasSum_iff_tendsto_nat_of_summable_norm hsum_norm).mpr htend_C
  have hhasSum_R : HasSum (fun m ↦ iteratedDeriv n (riemannThetaKernelTerm m) 0)
      (iteratedDeriv n riemannThetaKernel 0) := by
    have hre := Complex.reCLM.hasSum hhasSum_C
    refine (hre.congr_fun fun m ↦ ?_).trans_eq ?_
    · rw [Complex.reCLM_apply, ← Complex.ofReal_zero,
        ← (ofReal_iteratedDeriv_thetaTerm m n).2.2 0, Complex.ofReal_re]
    · rw [Complex.reCLM_apply, ← Complex.ofReal_zero, ← ofReal_iteratedDeriv_riemannThetaKernel 0 n,
        Complex.ofReal_re]
  refine hhasSum_R.congr_fun fun m ↦ ?_
  have h := iteratedDeriv_riemannThetaKernelTerm m n 0
  simp only [mul_zero, Real.exp_zero, mul_one, zero_sub] at h
  exact h.symm

/-- Series expansion of the $n$-th derivative of `riemannThetaKernel` at $r = 0$. -/
theorem iteratedDeriv_riemannThetaKernel_zero (n : ℕ) :
    iteratedDeriv n riemannThetaKernel 0 =
      ∑' m : ℕ,
        let q := Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2
        q * Real.exp (-q) * Polynomial.aeval q (taylorPolyP n) :=
  (hasSum_iteratedDeriv_riemannThetaKernel_zero n).tsum_eq.symm

/-- Exact Taylor coefficient formula for $s(t) = \Phi(\sqrt{t})$ at $t = 0$:
$$[t^k] s(t) = \frac{1}{(2k)!} \sum_{m \ge 1} q e^{-q} P_{2k}(q), \qquad q = \pi m^2.$$ -/
theorem sFun_taylor_coeff (k : ℕ) :
    iteratedDeriv k sFun 0 / (k.factorial : ℝ) =
      (1 / ((2 * k).factorial : ℝ)) *
        ∑' m : ℕ,
          let q := Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2
          q * Real.exp (-q) * Polynomial.aeval q (taylorPolyP (2 * k)) := by
  rw [iteratedDeriv_sFun_zero_div_factorial, iteratedDeriv_riemannThetaKernel_zero, one_div,
    inv_mul_eq_div]

/-! ### 2. General Cauchy Remainder Theorem and Holomorphic Disk Bounds -/

/-- General Cauchy Taylor remainder bound: if $h$ is holomorphic on $|z| < R$, continuous on
$|z| \le R$, and bounded by $M$ on $|z| \le R$, then for every $|z| \le r < R$,
$$\left|h(z) - \sum_{n=0}^{N} \frac{h^{(n)}(0)}{n!} z^n\right|
  \le M \frac{(r / R)^{N + 1}}{1 - r / R}.$$ -/
theorem cauchy_taylor_tail_bound {h : ℂ → ℂ} {R r M : ℝ} {N : ℕ}
    (hR : 0 < R) (hr0 : 0 ≤ r) (hrR : r < R) (hM : 0 ≤ M)
    (hdiff : DiffContOnCl ℂ h (Metric.ball (0 : ℂ) R))
    (hbound : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖h z‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖h z - ∑ n ∈ Finset.range (N + 1),
        (iteratedDeriv n h 0 / (n.factorial : ℂ)) * z ^ n‖ ≤
      M * (r / R) ^ (N + 1) / (1 - r / R) := by
  let Rnn : ℝ≥0 := ⟨R, hR.le⟩
  have hcl : closure (Metric.ball (0 : ℂ) R) = Metric.closedBall (0 : ℂ) R :=
    closure_ball 0 hR.ne'
  have hint : CircleIntegrable h 0 R :=
    ((hcl ▸ hdiff.continuousOn).mono Metric.sphere_subset_closedBall).circleIntegrable hR.le
  have hz_cb : z ∈ Metric.closedBall (0 : ℂ) r := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hz_ball : z ∈ Metric.ball (0 : ℂ) R := by
    simpa [Metric.mem_ball, dist_zero_right] using lt_of_le_of_lt hz hrR
  have hci : ((2 * Real.pi * Complex.I : ℂ)⁻¹ •
      ∮ w in C(0, R), (w - z)⁻¹ • h w) = h z :=
    hdiff.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hz_ball
  have hp : HasFPowerSeriesOnBall h (cauchyPowerSeries h 0 Rnn) 0 (Rnn : ℝ≥0∞) :=
    hdiff.hasFPowerSeriesOnBall hR
  have hterm : ∀ n : ℕ, cauchyPowerSeries h 0 R n (fun _ ↦ z - 0) =
      (iteratedDeriv n h 0 / (n.factorial : ℂ)) * z ^ n := fun n ↦ by
    have hfac := hp.factorial_smul (y := (1 : ℂ)) n
    rw [nsmul_eq_mul, ← iteratedDeriv_eq_iteratedFDeriv] at hfac
    have hdiag : cauchyPowerSeries h 0 R n (fun _ ↦ z - 0) =
        z ^ n * cauchyPowerSeries h 0 R n (fun _ ↦ 1) := by
      have hsm := (cauchyPowerSeries h 0 R n).map_smul_univ
        (fun _ : Fin n ↦ z) (fun _ : Fin n ↦ (1 : ℂ))
      simp only [sub_zero, smul_eq_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        mul_one] at hsm ⊢
      exact hsm
    have hc : cauchyPowerSeries h 0 R n (fun _ ↦ 1) =
        iteratedDeriv n h 0 / (n.factorial : ℂ) := by
      rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), mul_comm]
      exact hfac
    rw [hdiag, hc, mul_comm]
  have hmain := TauCeti.norm_cauchyPowerSeries_partialSum_sub_integral_le hrR hint
    (fun w hw ↦ hbound w (Metric.sphere_subset_closedBall hw)) hz_cb (N + 1)
  rw [hci, norm_sub_rev] at hmain
  have hnn : 0 ≤ M * (r / R) ^ (N + 1) / (1 - r / R) :=
    div_nonneg (mul_nonneg hM (pow_nonneg (div_nonneg hr0 hR.le) (N + 1)))
      (sub_nonneg.mpr ((div_le_one hR).mpr hrR.le))
  exact (by simpa only [hterm] using hmain : _ ≤ _).trans (le_max_left _ 0 |>.trans_eq
    (max_eq_left hnn))

private lemma exp_six_fifths_le : Real.exp (6 / 5 : ℝ) ≤ 7 / 2 := by
  refine exp_pow_le_of_le (k := 5) (by positivity) (by norm_num) ?_
  rw [show ((5 : ℕ) : ℝ) * (6 / 5 : ℝ) = (6 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
  have he : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
  calc (Real.exp 1) ^ 6 ≤ (272 / 100 : ℝ) ^ 6 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le he 6
    _ ≤ (7 / 2 : ℝ) ^ 5 := by norm_num

private lemma exp_three_halves_le : Real.exp (3 / 2 : ℝ) ≤ 9 / 2 := by
  refine exp_pow_le_of_le (k := 2) (by positivity) (by norm_num) ?_
  rw [show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
  have he : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
  calc (Real.exp 1) ^ 3 ≤ (272 / 100 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le he 3
    _ ≤ (9 / 2 : ℝ) ^ 2 := by norm_num

private lemma exp_neg_two_le : Real.exp (-2 : ℝ) ≤ 1 / 7 := by
  rw [Real.exp_neg, one_div]
  refine inv_anti₀ (by norm_num) ?_
  rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
  have he : (271 / 100 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  nlinarith

private lemma exp_neg_five_halves_le : Real.exp (-(5 / 2 : ℝ)) ≤ 1 / 10 := by
  rw [Real.exp_neg, one_div]
  refine inv_anti₀ (by norm_num) ?_
  have hsq : (10 : ℝ) ^ 2 ≤ (Real.exp (5 / 2 : ℝ)) ^ 2 := by
    rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (5 / 2 : ℝ) = (5 : ℕ) * (1 : ℝ) by norm_num,
      Real.exp_nat_mul]
    have he : (271 / 100 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (10 : ℝ) ^ 2 ≤ (271 / 100 : ℝ) ^ 5 := by norm_num
      _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) he 5
  exact le_of_pow_le_pow_left₀ (by norm_num) (Real.exp_pos _).le hsq

/-- Uniform complex disk bound $|s_{\mathbb{C}}(z)| \le 1000$ on $|z| \le 9 / 100$. -/
theorem norm_sFunComplex_le {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) (9 / 100)) :
    ‖sFunComplex z‖ ≤ 1000 := by
  have hz_norm : ‖z‖ ≤ 9 / 100 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  set w0 : ℂ := z ^ ((1 : ℂ) / 2)
  have hw0_sq : w0 ^ 2 = z := by
    by_cases h0 : z = 0
    · subst h0; rw [show w0 = 0 by simp [w0, Complex.zero_cpow]]; norm_num
    · dsimp [w0]
      rw [Complex.cpow_def_of_ne_zero h0, ← Complex.exp_nat_mul,
        show (2 : ℕ) * (Complex.log z * ((1 : ℂ) / 2)) = Complex.log z by push_cast; ring,
        Complex.exp_log h0]
  have hw0_norm : ‖w0‖ ≤ 3 / 10 := by
    have hsq : ‖w0‖ ^ 2 ≤ (3 / 10 : ℝ) ^ 2 := by rw [← norm_pow, hw0_sq]; linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hsq
  set w : ℂ := if 0 ≤ w0.re then w0 else -w0
  have hw_sq : w ^ 2 = z := by dsimp [w]; split_ifs <;> simp [hw0_sq]
  have hw_re : 0 ≤ w.re := by
    dsimp [w]; split_ifs with h
    · exact h
    · simp only [Complex.neg_re]; linarith
  have hw_norm : ‖w‖ ≤ 3 / 10 := by
    dsimp [w]; split_ifs <;> simpa [norm_neg] using hw0_norm
  have hw_im : |w.im| < Real.pi / 8 :=
    (Complex.abs_im_le_norm w).trans_lt (by linarith [Real.pi_gt_d2])
  rw [← hw_sq, sFunComplex_sq hw_im, riemannThetaKernelComplex_def]
  have hw_re_hi : w.re ≤ 3 / 10 := (abs_le.mp ((Complex.abs_re_le_norm w).trans hw_norm)).2
  have hM4 : ‖Complex.exp (4 * w)‖ ≤ 7 / 2 := by
    rw [Complex.norm_exp, show (4 * w).re = 4 * w.re by simp]
    exact (Real.exp_le_exp.mpr (by linarith)).trans exp_six_fifths_le
  have hM5 : ‖Complex.exp (5 * w)‖ ≤ 9 / 2 := by
    rw [Complex.norm_exp, show (5 * w).re = 5 * w.re by simp]
    exact (Real.exp_le_exp.mpr (by linarith)).trans exp_three_halves_le
  have hcos_lo : (7 / 25 : ℝ) ≤ Real.cos (4 * w.im) := by
    have habs : |4 * w.im| ≤ 6 / 5 := by
      rw [abs_mul, abs_of_pos (by norm_num)]
      linarith [(Complex.abs_im_le_norm w).trans hw_norm]
    have hsq : (4 * w.im) ^ 2 ≤ (6 / 5 : ℝ) ^ 2 := by
      rw [← sq_abs (4 * w.im)]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    linarith [Real.one_sub_sq_div_two_le_cos (x := 4 * w.im)]
  have hδ : (7 / 25 : ℝ) ≤ (Complex.exp (4 * w)).re := by
    rw [Complex.exp_re, show (4 * w).re = 4 * w.re by simp, show (4 * w).im = 4 * w.im by simp]
    have hexp1 : (1 : ℝ) ≤ Real.exp (4 * w.re) := Real.one_le_exp (by linarith)
    nlinarith
  have hpi_gt : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hpi_lt : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
  have hterm_all : ∀ m : ℕ, ‖riemannThetaKernelComplexTerm m w‖ ≤
      (320 * ((m + 1 : ℕ) : ℝ) ^ 4 + 45 * ((m + 1 : ℕ) : ℝ) ^ 2) *
        Real.exp (-(7 / 8 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2) := fun m ↦ by
    have hbase := norm_thetaTerm_le (m := m) hδ hM4 hM5
    set x : ℝ := ((m + 1 : ℕ) : ℝ) ^ 2
    have hx0 : 0 ≤ x := sq_nonneg _
    have hexp_le : Real.exp (-Real.pi * x * (7 / 25)) ≤ Real.exp (-(7 / 8 : ℝ) * x) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h1 : 2 * Real.pi ^ 2 * (7 / 2) * (9 / 2) ≤ 320 := by nlinarith
    have h2 : 3 * Real.pi * (9 / 2) ≤ 45 := by nlinarith
    have hpow4 : ((m + 1 : ℕ) : ℝ) ^ 4 = x ^ 2 := by dsimp [x]; ring
    calc ‖riemannThetaKernelComplexTerm m w‖
        ≤ (2 * Real.pi ^ 2 * (7 / 2) * (9 / 2)) * (x ^ 2 * Real.exp (-Real.pi * x * (7 / 25))) +
          (3 * Real.pi * (9 / 2)) * (x * Real.exp (-Real.pi * x * (7 / 25))) := by
            simpa only [hpow4, x] using hbase
      _ ≤ 320 * (x ^ 2 * Real.exp (-(7 / 8 : ℝ) * x)) +
          45 * (x * Real.exp (-(7 / 8 : ℝ) * x)) := by gcongr
      _ = (320 * ((m + 1 : ℕ) : ℝ) ^ 4 + 45 * ((m + 1 : ℕ) : ℝ) ^ 2) *
          Real.exp (-(7 / 8 : ℝ) * x) := by rw [hpow4]; ring
  have hterm_succ : ∀ j : ℕ, ‖riemannThetaKernelComplexTerm (j + 1) w‖ ≤
      4935 * Real.exp (-2 : ℝ) * (Real.exp (-(5 / 2 : ℝ))) ^ j := fun j ↦ by
    set x : ℝ := ((j + 2 : ℕ) : ℝ) ^ 2
    have hx0 : 0 ≤ x := sq_nonneg _
    have hx_lb : 4 + 5 * (j : ℝ) ≤ x := by
      dsimp [x]
      cases j with
      | zero => norm_num
      | succ j' => push_cast; nlinarith
    have hx4 : x ^ 2 * Real.exp (-(3 / 8 : ℝ) * x) ≤ 15 := by
      have hq := sq_div_two_le_exp (x := (3 / 8 : ℝ) * x) (by positivity)
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      nlinarith
    have hx2 : x * Real.exp (-(3 / 8 : ℝ) * x) ≤ 3 := by
      have hl := Real.add_one_le_exp ((3 / 8 : ℝ) * x)
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      nlinarith
    have hexp_split : Real.exp (-(7 / 8 : ℝ) * x) ≤
        Real.exp (-(3 / 8 : ℝ) * x) * (Real.exp (-2 : ℝ) * (Real.exp (-(5 / 2 : ℝ))) ^ j) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hpow4 : ((j + 1 + 1 : ℕ) : ℝ) ^ 4 = x ^ 2 := by dsimp [x]; ring
    calc ‖riemannThetaKernelComplexTerm (j + 1) w‖
        ≤ (320 * x ^ 2 + 45 * x) * Real.exp (-(7 / 8 : ℝ) * x) := by
          simpa only [hpow4, x] using hterm_all (j + 1)
      _ ≤ (320 * x ^ 2 + 45 * x) *
            (Real.exp (-(3 / 8 : ℝ) * x) * (Real.exp (-2 : ℝ) * (Real.exp (-(5 / 2 : ℝ))) ^ j)) :=
          mul_le_mul_of_nonneg_left hexp_split (by positivity)
      _ = (320 * (x ^ 2 * Real.exp (-(3 / 8 : ℝ) * x)) +
           45 * (x * Real.exp (-(3 / 8 : ℝ) * x))) *
            (Real.exp (-2 : ℝ) * (Real.exp (-(5 / 2 : ℝ))) ^ j) := by ring
      _ ≤ (320 * 15 + 45 * 3) * (Real.exp (-2 : ℝ) * (Real.exp (-(5 / 2 : ℝ))) ^ j) := by gcongr
      _ = 4935 * Real.exp (-2 : ℝ) * (Real.exp (-(5 / 2 : ℝ))) ^ j := by ring
  have hgeom : Summable fun j : ℕ ↦ 4935 * Real.exp (-2 : ℝ) * (Real.exp (-(5 / 2 : ℝ))) ^ j :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left _
  have hsum_succ : Summable fun j : ℕ ↦ ‖riemannThetaKernelComplexTerm (j + 1) w‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_succ hgeom
  have hsum_norm : Summable fun m : ℕ ↦ ‖riemannThetaKernelComplexTerm m w‖ :=
    (summable_nat_add_iff 1).mp hsum_succ
  have hm0 : ‖riemannThetaKernelComplexTerm 0 w‖ ≤ 185 := by
    have h0 := hterm_all 0
    simp only [zero_add, Nat.cast_one, one_pow, mul_one] at h0
    have hexp78 : Real.exp (-(7 / 8 : ℝ)) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      refine inv_anti₀ (by norm_num) ?_
      have hq := Real.sum_le_exp_of_nonneg (x := (7 / 8 : ℝ)) (by norm_num) 3
      simp [Finset.sum_range_succ, Nat.factorial] at hq
      linarith
    linarith
  have htail : ∑' j : ℕ, ‖riemannThetaKernelComplexTerm (j + 1) w‖ ≤ 785 := by
    calc ∑' j : ℕ, ‖riemannThetaKernelComplexTerm (j + 1) w‖
        ≤ ∑' j : ℕ, 4935 * Real.exp (-2 : ℝ) * (Real.exp (-(5 / 2 : ℝ))) ^ j :=
          hsum_succ.tsum_le_tsum hterm_succ hgeom
      _ = 4935 * Real.exp (-2 : ℝ) * (1 - Real.exp (-(5 / 2 : ℝ)))⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le
            (Real.exp_lt_one_iff.mpr (by norm_num))]
      _ ≤ 4935 * (1 / 7) * (1 - (1 / 10 : ℝ))⁻¹ := by
          have h1 : 0 < 1 - (1 / 10 : ℝ) := by norm_num
          have h2 : 1 - (1 / 10 : ℝ) ≤ 1 - Real.exp (-(5 / 2 : ℝ)) := by
            linarith [exp_neg_five_halves_le]
          exact mul_le_mul (mul_le_mul_of_nonneg_left exp_neg_two_le (by norm_num))
            (inv_anti₀ h1 h2) (inv_nonneg.mpr (by linarith)) (by norm_num)
      _ ≤ 785 := by norm_num
  calc ‖∑' m : ℕ, riemannThetaKernelComplexTerm m w‖
      ≤ ∑' m : ℕ, ‖riemannThetaKernelComplexTerm m w‖ := norm_tsum_le_tsum_norm hsum_norm
    _ = ‖riemannThetaKernelComplexTerm 0 w‖ +
          ∑' j : ℕ, ‖riemannThetaKernelComplexTerm (j + 1) w‖ := hsum_norm.tsum_eq_zero_add
    _ ≤ 185 + 785 := add_le_add hm0 htail
    _ ≤ 1000 := by norm_num

/-- Complex analytic extension $f_{\mathbb{C}}(z) = s_{\mathbb{C}}'(z)^2 -
s_{\mathbb{C}}(z) s_{\mathbb{C}}''(z)$ of `laguerreF`. -/
noncomputable def laguerreFComplex (z : ℂ) : ℂ :=
  (deriv sFunComplex z) ^ 2 - sFunComplex z * deriv (deriv sFunComplex) z

/-- Definitional expansion of `laguerreFComplex`. -/
theorem laguerreFComplex_def (z : ℂ) :
    laguerreFComplex z =
      (deriv sFunComplex z) ^ 2 - sFunComplex z * deriv (deriv sFunComplex) z := by rfl

/-- Complex analytic extension $\mathcal{C}_{\mathbb{C}}(z) =
f_{\mathbb{C}}(z) f_{\mathbb{C}}''(z) - f_{\mathbb{C}}'(z)^2$ of `curvatureC`. -/
noncomputable def curvatureCComplex (z : ℂ) : ℂ :=
  laguerreFComplex z * deriv (deriv laguerreFComplex) z - (deriv laguerreFComplex z) ^ 2

/-- Definitional expansion of `curvatureCComplex`. -/
theorem curvatureCComplex_def (z : ℂ) :
    curvatureCComplex z =
      laguerreFComplex z * deriv (deriv laguerreFComplex) z -
        (deriv laguerreFComplex z) ^ 2 := by rfl

private lemma differentiableOn_laguerreFComplex :
    DifferentiableOn ℂ laguerreFComplex (Metric.ball (0 : ℂ) ((Real.pi / 8) ^ 2)) := by
  have hcd : ContDiffOn ℂ ⊤ sFunComplex (Metric.ball (0 : ℂ) ((Real.pi / 8) ^ 2)) :=
    differentiableOn_sFunComplex.contDiffOn Metric.isOpen_ball
  have hd1 : ContDiffOn ℂ ⊤ (deriv sFunComplex) (Metric.ball (0 : ℂ) ((Real.pi / 8) ^ 2)) :=
    hcd.deriv_of_isOpen Metric.isOpen_ball (by simp)
  have hd2 : ContDiffOn ℂ ⊤ (deriv (deriv sFunComplex))
      (Metric.ball (0 : ℂ) ((Real.pi / 8) ^ 2)) :=
    hd1.deriv_of_isOpen Metric.isOpen_ball (by simp)
  rw [show laguerreFComplex =
      fun z ↦ (deriv sFunComplex z) ^ 2 - sFunComplex z * deriv (deriv sFunComplex) z from
    funext laguerreFComplex_def]
  exact ((hd1.differentiableOn (by simp)).pow 2).sub
    (differentiableOn_sFunComplex.mul (hd2.differentiableOn (by simp)))

private lemma differentiableOn_curvatureCComplex :
    DifferentiableOn ℂ curvatureCComplex (Metric.ball (0 : ℂ) ((Real.pi / 8) ^ 2)) := by
  have hcd : ContDiffOn ℂ ⊤ laguerreFComplex (Metric.ball (0 : ℂ) ((Real.pi / 8) ^ 2)) :=
    differentiableOn_laguerreFComplex.contDiffOn Metric.isOpen_ball
  have hd1 : ContDiffOn ℂ ⊤ (deriv laguerreFComplex)
      (Metric.ball (0 : ℂ) ((Real.pi / 8) ^ 2)) :=
    hcd.deriv_of_isOpen Metric.isOpen_ball (by simp)
  have hd2 : ContDiffOn ℂ ⊤ (deriv (deriv laguerreFComplex))
      (Metric.ball (0 : ℂ) ((Real.pi / 8) ^ 2)) :=
    hd1.deriv_of_isOpen Metric.isOpen_ball (by simp)
  rw [show curvatureCComplex =
      fun z ↦ laguerreFComplex z * deriv (deriv laguerreFComplex) z -
        (deriv laguerreFComplex z) ^ 2 from funext curvatureCComplex_def]
  exact (differentiableOn_laguerreFComplex.mul (hd2.differentiableOn (by simp))).sub
    ((hd1.differentiableOn (by simp)).pow 2)

private lemma ofReal_laguerreF_eq {t : ℝ} (ht : |t| < (Real.pi / 8) ^ 2) :
    (laguerreF t : ℂ) = laguerreFComplex (t : ℂ) := by
  rw [laguerreF_def, laguerreFComplex_def]; push_cast
  have h0 := ofReal_sFun_eq_sFunComplex ht
  have h1 := ofReal_iteratedDeriv_sFun ht 1
  have h2 := ofReal_iteratedDeriv_sFun ht 2
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h1 h2
  rw [h0, h1, h2]

private lemma ofReal_iteratedDeriv_on_ball {f : ℝ → ℝ} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) ((Real.pi / 8) ^ 2)))
    (hf : ContDiffOn ℝ ⊤ f (Set.Ioo (-((Real.pi / 8) ^ 2)) ((Real.pi / 8) ^ 2)))
    (heq : ∀ x ∈ Set.Ioo (-((Real.pi / 8) ^ 2)) ((Real.pi / 8) ^ 2), (f x : ℂ) = F (x : ℂ))
    (n : ℕ) :
    ∀ x ∈ Set.Ioo (-((Real.pi / 8) ^ 2)) ((Real.pi / 8) ^ 2),
      ((iteratedDeriv n f x : ℝ) : ℂ) = iteratedDeriv n F (x : ℂ) := by
  induction n generalizing f F with
  | zero => intro x hx; simpa using heq x hx
  | succ n ih =>
    intro x hx
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hFcd : ContDiffOn ℂ ⊤ F (Metric.ball (0 : ℂ) ((Real.pi / 8) ^ 2)) :=
      hF.contDiffOn Metric.isOpen_ball
    have hF' : DifferentiableOn ℂ (deriv F) (Metric.ball (0 : ℂ) ((Real.pi / 8) ^ 2)) :=
      (hFcd.deriv_of_isOpen (m := ⊤) Metric.isOpen_ball (by simp)).differentiableOn (by simp)
    have hf' : ContDiffOn ℝ ⊤ (deriv f) (Set.Ioo (-((Real.pi / 8) ^ 2)) ((Real.pi / 8) ^ 2)) :=
      hf.deriv_of_isOpen (m := ⊤) isOpen_Ioo (by simp)
    refine ih hF' hf' (fun y hy ↦ ?_) x hx
    have hy_ball : (y : ℂ) ∈ Metric.ball (0 : ℂ) ((Real.pi / 8) ^ 2) := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hy
    have hc := (hF.differentiableAt (Metric.isOpen_ball.mem_nhds hy_ball)).hasDerivAt.comp_ofReal
    have hr := ((hf.differentiableOn (by simp)).differentiableAt
      (isOpen_Ioo.mem_nhds hy)).hasDerivAt.ofReal_comp
    have hloc : (fun z : ℝ ↦ (f z : ℂ)) =ᶠ[𝓝 y] fun z : ℝ ↦ F (z : ℂ) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy) fun z hz ↦ heq z hz
    exact (hr.congr_of_eventuallyEq hloc.symm).unique hc

private lemma ofReal_curvatureC_eq {t : ℝ} (ht : |t| < (Real.pi / 8) ^ 2) :
    (curvatureC t : ℂ) = curvatureCComplex (t : ℂ) := by
  have hmem : t ∈ Set.Ioo (-((Real.pi / 8) ^ 2)) ((Real.pi / 8) ^ 2) := abs_lt.mp ht
  have hf_cd : ContDiffOn ℝ ⊤ laguerreF (Set.Ioo (-((Real.pi / 8) ^ 2)) ((Real.pi / 8) ^ 2)) :=
    contDiffOn_laguerreF_Ioi_neg.mono fun _ hx ↦ hx.1
  have h1 := ofReal_iteratedDeriv_on_ball differentiableOn_laguerreFComplex hf_cd
    (fun x hx ↦ ofReal_laguerreF_eq (abs_lt.mpr hx)) 1 t hmem
  have h2 := ofReal_iteratedDeriv_on_ball differentiableOn_laguerreFComplex hf_cd
    (fun x hx ↦ ofReal_laguerreF_eq (abs_lt.mpr hx)) 2 t hmem
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h1 h2
  rw [curvatureC_def, curvatureCComplex_def]; push_cast
  rw [ofReal_laguerreF_eq ht, h1, h2]

private lemma contDiffOn_iteratedDeriv_sFunComplex (k : ℕ) :
    ContDiffOn ℂ ⊤ (iteratedDeriv k sFunComplex) (Metric.ball (0 : ℂ) ((Real.pi / 8) ^ 2)) := by
  induction k with
  | zero =>
    simpa only [iteratedDeriv_zero] using
      (differentiableOn_sFunComplex.contDiffOn Metric.isOpen_ball : ContDiffOn ℂ ⊤ _ _)
  | succ k ih =>
    simpa only [iteratedDeriv_succ] using ih.deriv_of_isOpen (m := ⊤) Metric.isOpen_ball (by simp)

private lemma deriv_laguerreFComplex_eq {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) ((Real.pi / 8) ^ 2)) :
    deriv laguerreFComplex z =
      deriv sFunComplex z * iteratedDeriv 2 sFunComplex z -
        sFunComplex z * iteratedDeriv 3 sFunComplex z := by
  have hdk : ∀ k : ℕ, DifferentiableAt ℂ (iteratedDeriv k sFunComplex) z := fun k ↦
    ((contDiffOn_iteratedDeriv_sFunComplex k).differentiableOn (by simp)).differentiableAt
      (Metric.isOpen_ball.mem_nhds hz)
  have hd0 : HasDerivAt sFunComplex (deriv sFunComplex z) z := by
    simpa only [iteratedDeriv_zero] using (hdk 0).hasDerivAt
  have hd1 : HasDerivAt (deriv sFunComplex) (deriv (deriv sFunComplex) z) z := by
    simpa only [iteratedDeriv_one] using (hdk 1).hasDerivAt
  have hd2 : HasDerivAt (deriv (deriv sFunComplex)) (deriv (deriv (deriv sFunComplex)) z) z := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using (hdk 2).hasDerivAt
  rw [show laguerreFComplex =
      fun w ↦ (deriv sFunComplex w) ^ 2 - sFunComplex w * deriv (deriv sFunComplex) w from
    funext laguerreFComplex_def]
  rw [((hd1.fun_pow 2).fun_sub (hd0.fun_mul hd2)).deriv]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]; ring

private lemma deriv_deriv_laguerreFComplex_eq {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) ((Real.pi / 8) ^ 2)) :
    deriv (deriv laguerreFComplex) z =
      (iteratedDeriv 2 sFunComplex z) ^ 2 -
        sFunComplex z * iteratedDeriv 4 sFunComplex z := by
  have hloc : deriv laguerreFComplex =ᶠ[𝓝 z]
      fun w ↦ deriv sFunComplex w * iteratedDeriv 2 sFunComplex w -
        sFunComplex w * iteratedDeriv 3 sFunComplex w :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun _ hw ↦
      deriv_laguerreFComplex_eq hw
  rw [hloc.deriv_eq]
  have hdk : ∀ k : ℕ, DifferentiableAt ℂ (iteratedDeriv k sFunComplex) z := fun k ↦
    ((contDiffOn_iteratedDeriv_sFunComplex k).differentiableOn (by simp)).differentiableAt
      (Metric.isOpen_ball.mem_nhds hz)
  have hd0 : HasDerivAt sFunComplex (deriv sFunComplex z) z := by
    simpa only [iteratedDeriv_zero] using (hdk 0).hasDerivAt
  have hd1 : HasDerivAt (deriv sFunComplex) (iteratedDeriv 2 sFunComplex z) z := by
    have h := (hdk 1).hasDerivAt
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using h
  have hd2 : HasDerivAt (iteratedDeriv 2 sFunComplex) (iteratedDeriv 3 sFunComplex z) z :=
    (hdk 2).hasDerivAt.congr_deriv (by rw [← iteratedDeriv_succ])
  have hd3 : HasDerivAt (iteratedDeriv 3 sFunComplex) (iteratedDeriv 4 sFunComplex z) z :=
    (hdk 3).hasDerivAt.congr_deriv (by rw [← iteratedDeriv_succ])
  rw [((hd1.fun_mul hd2).fun_sub (hd0.fun_mul hd3)).deriv]
  ring

private lemma nine_hundredths_lt_pi_div_eight_sq : (9 / 100 : ℝ) < (Real.pi / 8) ^ 2 := by
  have hpi := Real.pi_gt_d2
  nlinarith

private lemma norm_iteratedDeriv_sFunComplex_le {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) (74 / 1000)) (k : ℕ) :
    ‖iteratedDeriv k sFunComplex z‖ ≤ (k.factorial : ℝ) * 1000 / (16 / 1000 : ℝ) ^ k := by
  have hsub : Metric.closedBall z (16 / 1000) ⊆ Metric.closedBall (0 : ℂ) (9 / 100) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ 16 / 1000 + 74 / 1000 := add_le_add hw hz
      _ = 9 / 100 := by norm_num
  have hball : Metric.closedBall (0 : ℂ) (9 / 100) ⊆ Metric.ball (0 : ℂ) ((Real.pi / 8) ^ 2) :=
    Metric.closedBall_subset_ball nine_hundredths_lt_pi_div_eight_sq
  have hcl : closure (Metric.ball z (16 / 1000)) = Metric.closedBall z (16 / 1000) :=
    closure_ball z (by norm_num)
  have hdiff : DiffContOnCl ℂ sFunComplex (Metric.ball z (16 / 1000)) :=
    (hcl ▸ differentiableOn_sFunComplex.mono (hsub.trans hball)).diffContOnCl
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (by positivity) hdiff
    fun w hw ↦ norm_sFunComplex_le (hsub (Metric.sphere_subset_closedBall hw))

private lemma norm_laguerreFComplex_le {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) (74 / 1000)) :
    ‖laguerreFComplex z‖ ≤ 3 * 1000 ^ 2 / (16 / 1000 : ℝ) ^ 2 := by
  have h0 : ‖sFunComplex z‖ ≤ 1000 := by
    simpa [iteratedDeriv_zero] using norm_iteratedDeriv_sFunComplex_le hz 0
  have h1 : ‖deriv sFunComplex z‖ ≤ 1000 / (16 / 1000 : ℝ) := by
    simpa [iteratedDeriv_one] using norm_iteratedDeriv_sFunComplex_le hz 1
  have h2 : ‖deriv (deriv sFunComplex) z‖ ≤ 2 * 1000 / (16 / 1000 : ℝ) ^ 2 := by
    have h := norm_iteratedDeriv_sFunComplex_le hz 2
    rw [iteratedDeriv_succ, iteratedDeriv_one] at h
    norm_num [Nat.factorial] at h ⊢; linarith
  rw [laguerreFComplex_def]
  calc ‖(deriv sFunComplex z) ^ 2 - sFunComplex z * deriv (deriv sFunComplex) z‖
      ≤ ‖deriv sFunComplex z‖ ^ 2 + ‖sFunComplex z‖ * ‖deriv (deriv sFunComplex) z‖ :=
        (norm_sub_le _ _).trans_eq (by rw [norm_pow, norm_mul])
    _ ≤ (1000 / (16 / 1000 : ℝ)) ^ 2 + 1000 * (2 * 1000 / (16 / 1000 : ℝ) ^ 2) := by gcongr
    _ = 3 * 1000 ^ 2 / (16 / 1000 : ℝ) ^ 2 := by ring

private lemma norm_curvatureCComplex_le {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) (74 / 1000)) :
    ‖curvatureCComplex z‖ ≤ 148 * 1000 ^ 4 / (16 / 1000 : ℝ) ^ 6 := by
  have hz_ball : z ∈ Metric.ball (0 : ℂ) ((Real.pi / 8) ^ 2) :=
    Metric.closedBall_subset_ball (by linarith [nine_hundredths_lt_pi_div_eight_sq]) hz
  have h0 : ‖sFunComplex z‖ ≤ 1000 := by
    simpa [iteratedDeriv_zero] using norm_iteratedDeriv_sFunComplex_le hz 0
  have h1 : ‖deriv sFunComplex z‖ ≤ 1000 / (16 / 1000 : ℝ) := by
    simpa [iteratedDeriv_one] using norm_iteratedDeriv_sFunComplex_le hz 1
  have h2 : ‖iteratedDeriv 2 sFunComplex z‖ ≤ 2 * 1000 / (16 / 1000 : ℝ) ^ 2 := by
    have h := norm_iteratedDeriv_sFunComplex_le hz 2
    norm_num [Nat.factorial] at h ⊢; linarith
  have h3 : ‖iteratedDeriv 3 sFunComplex z‖ ≤ 6 * 1000 / (16 / 1000 : ℝ) ^ 3 := by
    have h := norm_iteratedDeriv_sFunComplex_le hz 3
    norm_num [Nat.factorial] at h ⊢; linarith
  have h4 : ‖iteratedDeriv 4 sFunComplex z‖ ≤ 24 * 1000 / (16 / 1000 : ℝ) ^ 4 := by
    have h := norm_iteratedDeriv_sFunComplex_le hz 4
    norm_num [Nat.factorial] at h ⊢; linarith
  have hf0 := norm_laguerreFComplex_le hz
  have hf1 : ‖deriv laguerreFComplex z‖ ≤ 8 * 1000 ^ 2 / (16 / 1000 : ℝ) ^ 3 := by
    rw [deriv_laguerreFComplex_eq hz_ball]
    calc ‖deriv sFunComplex z * iteratedDeriv 2 sFunComplex z -
            sFunComplex z * iteratedDeriv 3 sFunComplex z‖
        ≤ ‖deriv sFunComplex z‖ * ‖iteratedDeriv 2 sFunComplex z‖ +
            ‖sFunComplex z‖ * ‖iteratedDeriv 3 sFunComplex z‖ :=
          (norm_sub_le _ _).trans_eq (by rw [norm_mul, norm_mul])
      _ ≤ (1000 / (16 / 1000 : ℝ)) * (2 * 1000 / (16 / 1000 : ℝ) ^ 2) +
            1000 * (6 * 1000 / (16 / 1000 : ℝ) ^ 3) := by gcongr
      _ = 8 * 1000 ^ 2 / (16 / 1000 : ℝ) ^ 3 := by ring
  have hf2 : ‖deriv (deriv laguerreFComplex) z‖ ≤ 28 * 1000 ^ 2 / (16 / 1000 : ℝ) ^ 4 := by
    rw [deriv_deriv_laguerreFComplex_eq hz_ball]
    calc ‖(iteratedDeriv 2 sFunComplex z) ^ 2 -
            sFunComplex z * iteratedDeriv 4 sFunComplex z‖
        ≤ ‖iteratedDeriv 2 sFunComplex z‖ ^ 2 +
            ‖sFunComplex z‖ * ‖iteratedDeriv 4 sFunComplex z‖ :=
          (norm_sub_le _ _).trans_eq (by rw [norm_pow, norm_mul])
      _ ≤ (2 * 1000 / (16 / 1000 : ℝ) ^ 2) ^ 2 +
            1000 * (24 * 1000 / (16 / 1000 : ℝ) ^ 4) := by gcongr
      _ = 28 * 1000 ^ 2 / (16 / 1000 : ℝ) ^ 4 := by ring
  rw [curvatureCComplex_def]
  calc ‖laguerreFComplex z * deriv (deriv laguerreFComplex) z - (deriv laguerreFComplex z) ^ 2‖
      ≤ ‖laguerreFComplex z‖ * ‖deriv (deriv laguerreFComplex) z‖ +
          ‖deriv laguerreFComplex z‖ ^ 2 :=
        (norm_sub_le _ _).trans_eq (by rw [norm_mul, norm_pow])
    _ ≤ (3 * 1000 ^ 2 / (16 / 1000 : ℝ) ^ 2) * (28 * 1000 ^ 2 / (16 / 1000 : ℝ) ^ 4) +
          (8 * 1000 ^ 2 / (16 / 1000 : ℝ) ^ 3) ^ 2 := by gcongr
    _ = 148 * 1000 ^ 4 / (16 / 1000 : ℝ) ^ 6 := by ring

/-- Degree-$41$ Cauchy remainder bound for `laguerreF` on $[0, 0.022]$. -/
theorem abs_laguerreF_sub_taylor_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 22 / 1000) :
    |laguerreF t - ∑ n ∈ Finset.range 42,
        (iteratedDeriv n laguerreF 0 / (n.factorial : ℝ)) * t ^ n| ≤ 1 := by
  have hsub : Metric.closedBall (0 : ℂ) (74 / 1000) ⊆ Metric.ball (0 : ℂ) ((Real.pi / 8) ^ 2) :=
    Metric.closedBall_subset_ball (by linarith [nine_hundredths_lt_pi_div_eight_sq])
  have hcl : closure (Metric.ball (0 : ℂ) (74 / 1000)) = Metric.closedBall (0 : ℂ) (74 / 1000) :=
    closure_ball 0 (by norm_num)
  have hdiff : DiffContOnCl ℂ laguerreFComplex (Metric.ball (0 : ℂ) (74 / 1000)) :=
    (hcl ▸ differentiableOn_laguerreFComplex.mono hsub).diffContOnCl
  have ht_abs : |t| < (Real.pi / 8) ^ 2 := by
    rw [abs_of_nonneg ht0]; linarith [nine_hundredths_lt_pi_div_eight_sq]
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-((Real.pi / 8) ^ 2)) ((Real.pi / 8) ^ 2) := by
    constructor <;> linarith [nine_hundredths_lt_pi_div_eight_sq]
  have hf_cd : ContDiffOn ℝ ⊤ laguerreF (Set.Ioo (-((Real.pi / 8) ^ 2)) ((Real.pi / 8) ^ 2)) :=
    contDiffOn_laguerreF_Ioi_neg.mono fun _ hx ↦ hx.1
  have hcoeff : ∀ n : ℕ,
      iteratedDeriv n laguerreFComplex 0 = ((iteratedDeriv n laguerreF 0 : ℝ) : ℂ) := fun n ↦ by
    simpa only [Complex.ofReal_zero] using (ofReal_iteratedDeriv_on_ball
      differentiableOn_laguerreFComplex hf_cd
      (fun x hx ↦ ofReal_laguerreF_eq (abs_lt.mpr hx)) n 0 h0_mem).symm
  have htail := cauchy_taylor_tail_bound (h := laguerreFComplex) (R := 74 / 1000)
    (r := 22 / 1000) (M := 3 * 1000 ^ 2 / (16 / 1000 : ℝ) ^ 2) (N := 41)
    (by norm_num) (by norm_num) (by norm_num) (by positivity) hdiff
    (fun z hz ↦ norm_laguerreFComplex_le hz) (z := (t : ℂ))
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]; exact ht1)
  have hcast : ((laguerreF t - ∑ n ∈ Finset.range 42,
      (iteratedDeriv n laguerreF 0 / (n.factorial : ℝ)) * t ^ n : ℝ) : ℂ) =
      laguerreFComplex (t : ℂ) - ∑ n ∈ Finset.range 42,
        (iteratedDeriv n laguerreFComplex 0 / (n.factorial : ℂ)) * (t : ℂ) ^ n := by
    rw [← ofReal_laguerreF_eq ht_abs]
    push_cast
    congr 1
    exact Finset.sum_congr rfl fun n _ ↦ by rw [hcoeff n]
  calc |laguerreF t - ∑ n ∈ Finset.range 42,
          (iteratedDeriv n laguerreF 0 / (n.factorial : ℝ)) * t ^ n|
      = ‖((laguerreF t - ∑ n ∈ Finset.range 42,
          (iteratedDeriv n laguerreF 0 / (n.factorial : ℝ)) * t ^ n : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (3 * 1000 ^ 2 / (16 / 1000 : ℝ) ^ 2) *
          ((22 / 1000 : ℝ) / (74 / 1000 : ℝ)) ^ 42 /
            (1 - (22 / 1000 : ℝ) / (74 / 1000 : ℝ)) := hcast ▸ htail
    _ ≤ 1 := by norm_num

/-- Degree-$41$ Cauchy remainder bound for `curvatureC` on $[0, 0.022]$. -/
theorem abs_curvatureC_sub_taylor_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 22 / 1000) :
    |curvatureC t - ∑ n ∈ Finset.range 42,
        (iteratedDeriv n curvatureC 0 / (n.factorial : ℝ)) * t ^ n| ≤ 1000 := by
  have hsub : Metric.closedBall (0 : ℂ) (74 / 1000) ⊆ Metric.ball (0 : ℂ) ((Real.pi / 8) ^ 2) :=
    Metric.closedBall_subset_ball (by linarith [nine_hundredths_lt_pi_div_eight_sq])
  have hcl : closure (Metric.ball (0 : ℂ) (74 / 1000)) = Metric.closedBall (0 : ℂ) (74 / 1000) :=
    closure_ball 0 (by norm_num)
  have hdiff : DiffContOnCl ℂ curvatureCComplex (Metric.ball (0 : ℂ) (74 / 1000)) :=
    (hcl ▸ differentiableOn_curvatureCComplex.mono hsub).diffContOnCl
  have ht_abs : |t| < (Real.pi / 8) ^ 2 := by
    rw [abs_of_nonneg ht0]; linarith [nine_hundredths_lt_pi_div_eight_sq]
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-((Real.pi / 8) ^ 2)) ((Real.pi / 8) ^ 2) := by
    constructor <;> linarith [nine_hundredths_lt_pi_div_eight_sq]
  have hc_cd : ContDiffOn ℝ ⊤ curvatureC (Set.Ioo (-((Real.pi / 8) ^ 2)) ((Real.pi / 8) ^ 2)) :=
    contDiffOn_curvatureC_Ioi_neg.mono fun _ hx ↦ hx.1
  have hcoeff : ∀ n : ℕ,
      iteratedDeriv n curvatureCComplex 0 = ((iteratedDeriv n curvatureC 0 : ℝ) : ℂ) := fun n ↦ by
    simpa only [Complex.ofReal_zero] using (ofReal_iteratedDeriv_on_ball
      differentiableOn_curvatureCComplex hc_cd
      (fun x hx ↦ ofReal_curvatureC_eq (abs_lt.mpr hx)) n 0 h0_mem).symm
  have htail := cauchy_taylor_tail_bound (h := curvatureCComplex) (R := 74 / 1000)
    (r := 22 / 1000) (M := 148 * 1000 ^ 4 / (16 / 1000 : ℝ) ^ 6) (N := 41)
    (by norm_num) (by norm_num) (by norm_num) (by positivity) hdiff
    (fun z hz ↦ norm_curvatureCComplex_le hz) (z := (t : ℂ))
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]; exact ht1)
  have hcast : ((curvatureC t - ∑ n ∈ Finset.range 42,
      (iteratedDeriv n curvatureC 0 / (n.factorial : ℝ)) * t ^ n : ℝ) : ℂ) =
      curvatureCComplex (t : ℂ) - ∑ n ∈ Finset.range 42,
        (iteratedDeriv n curvatureCComplex 0 / (n.factorial : ℂ)) * (t : ℂ) ^ n := by
    rw [← ofReal_curvatureC_eq ht_abs]
    push_cast
    congr 1
    exact Finset.sum_congr rfl fun n _ ↦ by rw [hcoeff n]
  calc |curvatureC t - ∑ n ∈ Finset.range 42,
          (iteratedDeriv n curvatureC 0 / (n.factorial : ℝ)) * t ^ n|
      = ‖((curvatureC t - ∑ n ∈ Finset.range 42,
          (iteratedDeriv n curvatureC 0 / (n.factorial : ℝ)) * t ^ n : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (148 * 1000 ^ 4 / (16 / 1000 : ℝ) ^ 6) *
          ((22 / 1000 : ℝ) / (74 / 1000 : ℝ)) ^ 42 /
            (1 - (22 / 1000 : ℝ) / (74 / 1000 : ℝ)) := hcast ▸ htail
    _ ≤ 1000 := by norm_num

/-! ### 3. Scaled Taylor Recurrences and Omitted-Index Tail Bound -/

/-- Rescaled $k$-th Taylor coefficient $[u^k] s(u / 45)$ of `sFun`. -/
noncomputable def scaledA (k : ℕ) : ℝ :=
  (iteratedDeriv k sFun 0 / (k.factorial : ℝ)) / (45 : ℝ) ^ k

/-- Definitional expansion of `scaledA`. -/
theorem scaledA_def (k : ℕ) :
    scaledA k = (iteratedDeriv k sFun 0 / (k.factorial : ℝ)) / (45 : ℝ) ^ k := by rfl

/-- Rescaled $n$-th Taylor coefficient $45^{-2} [u^n] f(u / 45)$ of `laguerreF`. -/
noncomputable def scaledF (n : ℕ) : ℝ :=
  (iteratedDeriv n laguerreF 0 / (n.factorial : ℝ)) / ((45 : ℝ) ^ 2 * (45 : ℝ) ^ n)

/-- Definitional expansion of `scaledF`. -/
theorem scaledF_def (n : ℕ) :
    scaledF n =
      (iteratedDeriv n laguerreF 0 / (n.factorial : ℝ)) / ((45 : ℝ) ^ 2 * (45 : ℝ) ^ n) := by rfl

/-- Rescaled $n$-th Taylor coefficient $45^{-6} [u^n] \mathcal{C}(u / 45)$ of `curvatureC`. -/
noncomputable def scaledC (n : ℕ) : ℝ :=
  (iteratedDeriv n curvatureC 0 / (n.factorial : ℝ)) / ((45 : ℝ) ^ 6 * (45 : ℝ) ^ n)

/-- Definitional expansion of `scaledC`. -/
theorem scaledC_def (n : ℕ) :
    scaledC n =
      (iteratedDeriv n curvatureC 0 / (n.factorial : ℝ)) / ((45 : ℝ) ^ 6 * (45 : ℝ) ^ n) := by rfl

private lemma iteratedDeriv_mul_div_factorial {g h : ℝ → ℝ} (n : ℕ)
    (hg : ContDiffAt ℝ ⊤ g 0) (hh : ContDiffAt ℝ ⊤ h 0) :
    iteratedDeriv n (fun x ↦ g x * h x) 0 / (n.factorial : ℝ) =
      ∑ i ∈ Finset.range (n + 1),
        (iteratedDeriv i g 0 / (i.factorial : ℝ)) *
          (iteratedDeriv (n - i) h 0 / ((n - i).factorial : ℝ)) := by
  change iteratedDeriv n (g * h) 0 / (n.factorial : ℝ) = _
  rw [iteratedDeriv_mul (hg.of_le le_top) (hh.of_le le_top), Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hch :
      (n.choose i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hif : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hjf : ((n - i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  field_simp [hnf, hif, hjf]
  linear_combination hch * (iteratedDeriv i g 0 * iteratedDeriv (n - i) h 0)

private lemma iteratedDeriv_deriv_div_factorial (g : ℝ → ℝ) (i : ℕ) :
    iteratedDeriv i (deriv g) 0 / (i.factorial : ℝ) =
      ((i + 1 : ℕ) : ℝ) * (iteratedDeriv (i + 1) g 0 / ((i + 1).factorial : ℝ)) := by
  rw [← iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul]
  have h1 : ((i + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
  have h2 : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  field_simp [h1, h2]

private lemma iteratedDeriv_deriv2_div_factorial (g : ℝ → ℝ) (j : ℕ) :
    iteratedDeriv j (deriv (deriv g)) 0 / (j.factorial : ℝ) =
      (((j + 1) * (j + 2) : ℕ) : ℝ) * (iteratedDeriv (j + 2) g 0 / ((j + 2).factorial : ℝ)) := by
  rw [← iteratedDeriv_succ', ← iteratedDeriv_succ', Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have h1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  have h2 : ((j + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (j + 1))
  have h3 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp [h1, h2, h3]; ring

/-- Cauchy-product formula for the rescaled Taylor coefficients of `laguerreF`. -/
theorem scaledF_eq_sum (n : ℕ) :
    scaledF n =
      ∑ i ∈ Finset.range (n + 1),
        ((((i + 1) * (n - i + 1) : ℕ) : ℝ) * (scaledA (i + 1) * scaledA (n - i + 1)) -
         (((n - i + 1) * (n - i + 2) : ℕ) : ℝ) * (scaledA i * scaledA (n - i + 2))) := by
  have h0 : (0 : ℝ) ∈ Set.Ioi (-((Real.pi / 8) ^ 2)) :=
    neg_lt_zero.mpr (sq_pos_of_pos (by positivity))
  have hs0 : ContDiffAt ℝ ⊤ sFun 0 := contDiffOn_sFun_Ioi_neg.contDiffAt (isOpen_Ioi.mem_nhds h0)
  have hd1 : ContDiffOn ℝ ⊤ (deriv sFun) (Set.Ioi (-((Real.pi / 8) ^ 2))) :=
    contDiffOn_sFun_Ioi_neg.deriv_of_isOpen (m := ⊤) isOpen_Ioi (by simp)
  have hs1 : ContDiffAt ℝ ⊤ (deriv sFun) 0 := hd1.contDiffAt (isOpen_Ioi.mem_nhds h0)
  have hd2 : ContDiffOn ℝ ⊤ (deriv (deriv sFun)) (Set.Ioi (-((Real.pi / 8) ^ 2))) :=
    hd1.deriv_of_isOpen (m := ⊤) isOpen_Ioi (by simp)
  have hs2 : ContDiffAt ℝ ⊤ (deriv (deriv sFun)) 0 := hd2.contDiffAt (isOpen_Ioi.mem_nhds h0)
  have hfn : laguerreF = fun x ↦ (deriv sFun x * deriv sFun x) - sFun x * deriv (deriv sFun) x :=
    funext fun x ↦ by rw [laguerreF_def, sq]
  rw [scaledF_def, hfn, iteratedDeriv_fun_sub ((hs1.mul hs1).of_le le_top)
      ((hs0.mul hs2).of_le le_top), sub_div, iteratedDeriv_mul_div_factorial n hs1 hs1,
    iteratedDeriv_mul_div_factorial n hs0 hs2, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [iteratedDeriv_deriv_div_factorial sFun i, iteratedDeriv_deriv_div_factorial sFun (n - i),
    iteratedDeriv_deriv2_div_factorial sFun (n - i)]
  have hpow1 : (45 : ℝ) ^ (i + 1) * (45 : ℝ) ^ (n - i + 1) = (45 : ℝ) ^ 2 * (45 : ℝ) ^ n := by
    rw [← pow_add, show i + 1 + (n - i + 1) = 2 + n by omega, pow_add]
  have hpow2 : (45 : ℝ) ^ i * (45 : ℝ) ^ (n - i + 2) = (45 : ℝ) ^ 2 * (45 : ℝ) ^ n := by
    rw [← pow_add, show i + (n - i + 2) = 2 + n by omega, pow_add]
  simp only [scaledA_def, div_mul_div_comm]
  rw [hpow1, hpow2]
  push_cast
  field_simp [show (45 : ℝ) ^ 2 * (45 : ℝ) ^ n ≠ 0 by positivity]

/-- Cauchy-product formula for the rescaled Taylor coefficients of `curvatureC`. -/
theorem scaledC_eq_sum (n : ℕ) :
    scaledC n =
      ∑ i ∈ Finset.range (n + 1),
        ((((n - i + 1) * (n - i + 2) : ℕ) : ℝ) * (scaledF i * scaledF (n - i + 2)) -
         (((i + 1) * (n - i + 1) : ℕ) : ℝ) * (scaledF (i + 1) * scaledF (n - i + 1))) := by
  have h0 : (0 : ℝ) ∈ Set.Ioi (-((Real.pi / 8) ^ 2)) :=
    neg_lt_zero.mpr (sq_pos_of_pos (by positivity))
  have hf0 : ContDiffAt ℝ ⊤ laguerreF 0 :=
    contDiffOn_laguerreF_Ioi_neg.contDiffAt (isOpen_Ioi.mem_nhds h0)
  have hd1 : ContDiffOn ℝ ⊤ (deriv laguerreF) (Set.Ioi (-((Real.pi / 8) ^ 2))) :=
    contDiffOn_laguerreF_Ioi_neg.deriv_of_isOpen (m := ⊤) isOpen_Ioi (by simp)
  have hf1 : ContDiffAt ℝ ⊤ (deriv laguerreF) 0 := hd1.contDiffAt (isOpen_Ioi.mem_nhds h0)
  have hd2 : ContDiffOn ℝ ⊤ (deriv (deriv laguerreF)) (Set.Ioi (-((Real.pi / 8) ^ 2))) :=
    hd1.deriv_of_isOpen (m := ⊤) isOpen_Ioi (by simp)
  have hf2 : ContDiffAt ℝ ⊤ (deriv (deriv laguerreF)) 0 := hd2.contDiffAt (isOpen_Ioi.mem_nhds h0)
  have hfn : curvatureC =
      fun x ↦ laguerreF x * deriv (deriv laguerreF) x - (deriv laguerreF x * deriv laguerreF x) :=
    funext fun x ↦ by rw [curvatureC_def, sq]
  rw [scaledC_def, hfn, iteratedDeriv_fun_sub ((hf0.mul hf2).of_le le_top)
      ((hf1.mul hf1).of_le le_top), sub_div, iteratedDeriv_mul_div_factorial n hf0 hf2,
    iteratedDeriv_mul_div_factorial n hf1 hf1, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [iteratedDeriv_deriv_div_factorial laguerreF i,
    iteratedDeriv_deriv_div_factorial laguerreF (n - i),
    iteratedDeriv_deriv2_div_factorial laguerreF (n - i)]
  have hpow1 : ((45 : ℝ) ^ 2 * (45 : ℝ) ^ i) * ((45 : ℝ) ^ 2 * (45 : ℝ) ^ (n - i + 2)) =
      (45 : ℝ) ^ 6 * (45 : ℝ) ^ n := by
    rw [show ((45 : ℝ) ^ 2 * (45 : ℝ) ^ i) * ((45 : ℝ) ^ 2 * (45 : ℝ) ^ (n - i + 2)) =
      (45 : ℝ) ^ (2 + i + 2 + (n - i + 2)) by simp only [pow_add]; ring,
      show 2 + i + 2 + (n - i + 2) = 6 + n by omega, pow_add]
  have hpow2 : ((45 : ℝ) ^ 2 * (45 : ℝ) ^ (i + 1)) * ((45 : ℝ) ^ 2 * (45 : ℝ) ^ (n - i + 1)) =
      (45 : ℝ) ^ 6 * (45 : ℝ) ^ n := by
    rw [show ((45 : ℝ) ^ 2 * (45 : ℝ) ^ (i + 1)) * ((45 : ℝ) ^ 2 * (45 : ℝ) ^ (n - i + 1)) =
      (45 : ℝ) ^ (2 + (i + 1) + 2 + (n - i + 1)) by simp only [pow_add]; ring,
      show 2 + (i + 1) + 2 + (n - i + 1) = 6 + n by omega, pow_add]
  simp only [scaledF_def, div_mul_div_comm]
  rw [hpow1, hpow2]
  push_cast
  field_simp [show (45 : ℝ) ^ 6 * (45 : ℝ) ^ n ≠ 0 by positivity]

/-- Cauchy tail bound on the omitted $m \ge 7$ theta terms in `scaledA k`. -/
theorem abs_scaledA_sub_partial_le (k : ℕ) :
    |scaledA k - ∑ m ∈ Finset.range 6,
        let q := Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2
        q * (100 * Real.exp (-Real.pi)) ^ ((m + 1) ^ 2) *
          Polynomial.aeval q (taylorPolyP (2 * k)) /
            (((2 * k).factorial * 45 ^ k * 100 ^ ((m + 1) ^ 2) : ℕ) : ℝ)| ≤
      (1 / (10 : ℝ) ^ 18) * (4 / 5 : ℝ) ^ k := by
  let term : ℕ → ℝ := fun m ↦
    let q := Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2
    q * Real.exp (-q) * Polynomial.aeval q (taylorPolyP (2 * k)) /
      (((2 * k).factorial : ℝ) * (45 : ℝ) ^ k)
  have hhas : HasSum term (scaledA k) := by
    have h0 := (hasSum_iteratedDeriv_riemannThetaKernel_zero (2 * k)).div_const
      (((2 * k).factorial : ℝ) * (45 : ℝ) ^ k)
    refine h0.trans_eq ?_
    rw [scaledA_def, iteratedDeriv_sFun_zero_div_factorial, div_div]
  have hpart : ∀ m ∈ Finset.range 6,
      term m =
        let q := Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2
        q * (100 * Real.exp (-Real.pi)) ^ ((m + 1) ^ 2) *
          Polynomial.aeval q (taylorPolyP (2 * k)) /
            (((2 * k).factorial * 45 ^ k * 100 ^ ((m + 1) ^ 2) : ℕ) : ℝ) := fun m _ ↦ by
    dsimp only [term]
    have hexp : Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2)) =
        (Real.exp (-Real.pi)) ^ ((m + 1) ^ 2) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hexp, mul_pow]
    push_cast
    have h100 : (100 : ℝ) ^ ((m + 1) ^ 2) ≠ 0 := by positivity
    have hfac : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h45 : (45 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [h100, hfac, h45]
  have hterm_bd : ∀ m : ℕ, |term m| ≤
      25000 * Real.exp (-(11 / 10 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2) * (4 / 5 : ℝ) ^ k := fun m ↦ by
    have heq : term m = iteratedDeriv (2 * k) (riemannThetaKernelTerm m) 0 /
        (((2 * k).factorial : ℝ) * (45 : ℝ) ^ k) := by
      dsimp only [term]
      have h := iteratedDeriv_riemannThetaKernelTerm m (2 * k) 0
      simp only [mul_zero, Real.exp_zero, mul_one, zero_sub] at h
      rw [h]
    have hnorm := norm_iteratedDeriv_thetaTerm_zero_le m (2 * k)
    rw [← Complex.ofReal_zero, ← (ofReal_iteratedDeriv_thetaTerm m (2 * k)).2.2 0,
      Complex.norm_real, Real.norm_eq_abs] at hnorm
    rw [heq, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < ((2 * k).factorial : ℝ) * (45 : ℝ) ^ k),
      div_le_iff₀ (by positivity)]
    have hpow : (1 / 6 : ℝ) ^ (2 * k) = (1 / 36 : ℝ) ^ k := by rw [pow_mul]; norm_num
    rw [hpow] at hnorm
    have h36 : (4 / 5 : ℝ) ^ k * (45 : ℝ) ^ k = ((1 / 36 : ℝ) ^ k)⁻¹ := by
      rw [← mul_pow, show (4 / 5 : ℝ) * 45 = 36 by norm_num, one_div, inv_pow, inv_inv]
    calc |iteratedDeriv (2 * k) (riemannThetaKernelTerm m) 0|
        ≤ ((2 * k).factorial : ℝ) *
            (25000 * Real.exp (-(11 / 10 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2)) / (1 / 36 : ℝ) ^ k := hnorm
      _ = 25000 * Real.exp (-(11 / 10 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2) * (4 / 5 : ℝ) ^ k *
            (((2 * k).factorial : ℝ) * (45 : ℝ) ^ k) := by
          rw [div_eq_mul_inv, ← h36]; ring
  have htail_has : HasSum (fun j : ℕ ↦ term (j + 6))
      (scaledA k - ∑ m ∈ Finset.range 6, term m) := by
    have hshift := (hasSum_nat_add_iff' 6 (f := term)).mpr hhas
    simpa [add_comm] using hshift
  have hgeom_bd : ∀ j : ℕ, |term (j + 6)| ≤
      25000 * Real.exp (-(539 / 10 : ℝ)) * (4 / 5 : ℝ) ^ k * (1 / 2 : ℝ) ^ j := fun j ↦ by
    have h1 := hterm_bd (j + 6)
    have hsq : (49 : ℝ) + 14 * (j : ℝ) ≤ ((j + 6 + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith
    have hexp1 : Real.exp (-(11 / 10 : ℝ) * ((j + 6 + 1 : ℕ) : ℝ) ^ 2) ≤
        Real.exp (-(539 / 10 : ℝ)) * (Real.exp (-1 : ℝ)) ^ j := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hexp_half : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have hpow_half : (Real.exp (-1 : ℝ)) ^ j ≤ (1 / 2 : ℝ) ^ j :=
      pow_le_pow_left₀ (Real.exp_pos _).le hexp_half j
    calc |term (j + 6)|
        ≤ 25000 * (Real.exp (-(539 / 10 : ℝ)) * (Real.exp (-1 : ℝ)) ^ j) * (4 / 5 : ℝ) ^ k :=
          h1.trans (by gcongr)
      _ ≤ 25000 * (Real.exp (-(539 / 10 : ℝ)) * (1 / 2 : ℝ) ^ j) * (4 / 5 : ℝ) ^ k := by gcongr
      _ = 25000 * Real.exp (-(539 / 10 : ℝ)) * (4 / 5 : ℝ) ^ k * (1 / 2 : ℝ) ^ j := by ring
  have hgeom_sum : Summable fun j : ℕ ↦
      25000 * Real.exp (-(539 / 10 : ℝ)) * (4 / 5 : ℝ) ^ k * (1 / 2 : ℝ) ^ j :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htail_abs_sum : Summable fun j : ℕ ↦ |term (j + 6)| :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hgeom_bd hgeom_sum
  have htail_norm_sum : Summable fun j : ℕ ↦ ‖term (j + 6)‖ := by
    simpa only [Real.norm_eq_abs] using htail_abs_sum
  have hexp539 : 50000 * Real.exp (-(539 / 10 : ℝ)) ≤ 1 / (10 : ℝ) ^ 18 := by
    have he : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he5 : (140 : ℝ) ≤ Real.exp 5 := by
      calc (140 : ℝ) ≤ (27 / 10 : ℝ) ^ 5 := by norm_num
        _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) he 5
        _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
    have he3 : (19 : ℝ) ≤ Real.exp 3 := by
      calc (19 : ℝ) ≤ (27 / 10 : ℝ) ^ 3 := by norm_num
        _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he 3
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    have h53 : (50000 : ℝ) * (10 : ℝ) ^ 18 ≤ Real.exp (539 / 10 : ℝ) := by
      calc (50000 : ℝ) * (10 : ℝ) ^ 18 ≤ (140 : ℝ) ^ 10 * 19 := by norm_num
        _ ≤ (Real.exp 5) ^ 10 * Real.exp 3 := by gcongr
        _ = Real.exp 53 := by rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
        _ ≤ Real.exp (539 / 10 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    linarith
  rw [← Finset.sum_congr rfl hpart, ← htail_has.tsum_eq]
  calc |∑' j : ℕ, term (j + 6)|
      ≤ ∑' j : ℕ, |term (j + 6)| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm htail_norm_sum
    _ ≤ ∑' j : ℕ, 25000 * Real.exp (-(539 / 10 : ℝ)) * (4 / 5 : ℝ) ^ k * (1 / 2 : ℝ) ^ j :=
        htail_abs_sum.tsum_le_tsum hgeom_bd hgeom_sum
    _ = 50000 * Real.exp (-(539 / 10 : ℝ)) * (4 / 5 : ℝ) ^ k := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
    _ ≤ (1 / (10 : ℝ) ^ 18) * (4 / 5 : ℝ) ^ k := by gcongr

end Papers.arxiv_2608_19160
