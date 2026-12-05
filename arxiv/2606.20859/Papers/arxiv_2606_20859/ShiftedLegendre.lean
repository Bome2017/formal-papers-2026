module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Hallberg Szabadváry, "Betting on
   Moments: Legendre Jumper Martingales for Online Exchangeability Testing", arXiv:2606.20859
   (v2), https://arxiv.org/abs/2606.20859. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Orthogonality
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Shifted Legendre Polynomials and Unit-Interval Extrema

Formalizes Section 3 (`\label{sec:legendre-polynomials}`), the extrema bounds of Section 4 and
Section 7 (`\label{sec:slj}`, `\label{sec:state-space}`), and the unit-interval uniqueness remark
of Hallberg Szabadváry (`arXiv:2606.20859v2`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2606.20859».paperShiftedLegendrePoly`,
  `Papers.«arxiv-2606.20859».paperShiftedLegendre`: shifted Legendre polynomials
  $\widetilde{P}_n(x) = P_n(2x - 1)$ on $[0, 1]$, with bridges to Mathlib's
  `Polynomial.shiftedLegendre`.
* `Papers.«arxiv-2606.20859».legendre_unique_of_orthogonal`,
  `Papers.«arxiv-2606.20859».paperShiftedLegendre_unique_of_orthogonal`,
  `Papers.«arxiv-2606.20859».two_pow_mul_factorial_mul_legendre`,
  `Papers.«arxiv-2606.20859».legendre_rodrigues`,
  `Papers.«arxiv-2606.20859».legendre_parity`: uniqueness of $P_n$ on $[-1, 1]$ and
  $\widetilde{P}_n$ on $[0, 1]$ from $L^2$ orthogonality and normalization at $1$, the Rodrigues
  formula, and definite parity $P_n(-x) = (-1)^n P_n(x)$.
* `Papers.«arxiv-2606.20859».integral_paperShiftedLegendre_mul`,
  `Papers.«arxiv-2606.20859».integral_sqrt_mul_paperShiftedLegendre_mul`,
  `Papers.«arxiv-2606.20859».integral_paperShiftedLegendre_eq_zero`: orthogonality on $[0, 1]$,
  orthonormality of Neyman's normalized shifted Legendre basis, and vanishing integral for
  $k \ge 1$, together with low-degree closed forms for $n = 0, \dots, 4$.
* `Papers.«arxiv-2606.20859».abs_legendre_eval_lt_one_of_mem_Ioo`,
  `Papers.«arxiv-2606.20859».abs_paperShiftedLegendre_lt_one_of_mem_Ioo`,
  `Papers.«arxiv-2606.20859».shiftedLegendreMax`, `Papers.«arxiv-2606.20859».shiftedLegendreMin`,
  `Papers.«arxiv-2606.20859».shiftedLegendreMax_eq_one`,
  `Papers.«arxiv-2606.20859».shiftedLegendreMin_eq_neg_one_iff`: Sturm–Liouville strict interior
  bound $|P_k(t)| < 1$ on $(-1, 1)$ for $k \ge 1$, global maximum $M_k = 1$, and global minimum
  $m_k \in [-1, 0)$ attaining $-1$ if and only if $k$ is odd.
-/

public section

noncomputable section

open scoped Nat Real Topology
open Polynomial MeasureTheory

namespace Papers.arxiv_2606_20859

-- ## 1. Shifted Legendre polynomials and bridges

/-- The degree-$n$ shifted Legendre polynomial $\widetilde{P}_n(X) = P_n(2X - 1) \in \mathbb{R}[X]$
with sign convention $\widetilde{P}_n(1) = 1$. -/
def paperShiftedLegendrePoly (n : ℕ) : ℝ[X] :=
  (legendre n).comp (2 * X - 1)

/-- Definitional unfolding of `paperShiftedLegendrePoly`. -/
theorem paperShiftedLegendrePoly_def (n : ℕ) :
    paperShiftedLegendrePoly n = (legendre n).comp (2 * X - 1) := by
  unfold paperShiftedLegendrePoly; rfl

/-- Real-valued degree-$n$ shifted Legendre polynomial $\widetilde{P}_n(x) = P_n(2x - 1)$. -/
def paperShiftedLegendre (n : ℕ) (x : ℝ) : ℝ :=
  (legendre n).eval (2 * x - 1)

/-- Definitional unfolding of `paperShiftedLegendre`. -/
theorem paperShiftedLegendre_def (n : ℕ) :
    paperShiftedLegendre n = fun x ↦ (legendre n).eval (2 * x - 1) := by
  unfold paperShiftedLegendre; rfl

/-- Evaluation formula for `paperShiftedLegendre`. -/
@[simp]
theorem paperShiftedLegendre_apply (n : ℕ) (x : ℝ) :
    paperShiftedLegendre n x = (legendre n).eval (2 * x - 1) := by
  unfold paperShiftedLegendre; rfl

/-- Evaluating `paperShiftedLegendrePoly n` at `x` yields `paperShiftedLegendre n x`. -/
@[simp]
theorem eval_paperShiftedLegendrePoly (n : ℕ) (x : ℝ) :
    (paperShiftedLegendrePoly n).eval x = paperShiftedLegendre n x := by
  rw [paperShiftedLegendrePoly_def, eval_comp]
  simp only [eval_sub, eval_mul, eval_ofNat, eval_X, eval_one, paperShiftedLegendre_apply]

private lemma natDegree_two_mul_X_sub_one : ((2 : ℝ[X]) * X - 1).natDegree = 1 := by
  have h : (2 : ℝ[X]) * X - 1 = C (2 : ℝ) * X + C (-1 : ℝ) := by
    rw [C_neg, C_1, C_ofNat, sub_eq_add_neg]
  rw [h, natDegree_add_C, natDegree_C_mul_X _ (by norm_num)]

/-- The natural degree of `paperShiftedLegendrePoly n` is `n`. -/
@[simp]
theorem natDegree_paperShiftedLegendrePoly (n : ℕ) :
    (paperShiftedLegendrePoly n).natDegree = n := by
  rw [paperShiftedLegendrePoly_def, natDegree_comp, natDegree_legendre,
    natDegree_two_mul_X_sub_one, mul_one]

/-- Every shifted Legendre polynomial `paperShiftedLegendrePoly n` is nonzero. -/
theorem paperShiftedLegendrePoly_ne_zero (n : ℕ) : paperShiftedLegendrePoly n ≠ 0 := by
  intro h
  have h1 := congr_arg (eval (1 : ℝ)) h
  rw [eval_paperShiftedLegendrePoly, eval_zero, paperShiftedLegendre_apply,
    show (2 : ℝ) * 1 - 1 = 1 by ring, legendre_eval_one] at h1
  norm_num at h1

/-- The degree of `paperShiftedLegendrePoly n` is `(n : WithBot ℕ)`. -/
@[simp]
theorem degree_paperShiftedLegendrePoly (n : ℕ) :
    (paperShiftedLegendrePoly n).degree = n := by
  rw [degree_eq_natDegree (paperShiftedLegendrePoly_ne_zero n),
    natDegree_paperShiftedLegendrePoly]

/-- Continuity of `paperShiftedLegendre n`. -/
@[fun_prop]
theorem continuous_paperShiftedLegendre (n : ℕ) : Continuous (paperShiftedLegendre n) := by
  rw [paperShiftedLegendre_def]
  exact (legendre n).continuous.comp (by fun_prop)

/-- Measurability of `paperShiftedLegendre n`. -/
@[fun_prop]
theorem measurable_paperShiftedLegendre (n : ℕ) : Measurable (paperShiftedLegendre n) :=
  (continuous_paperShiftedLegendre n).measurable

/-- Bridge to Mathlib's `Polynomial.shiftedLegendre`:
$\widetilde{P}_n(x) = (-1)^n \mathrm{shiftedLegendre}_n(x)$. -/
theorem paperShiftedLegendre_eq_neg_one_pow_mul_aeval (n : ℕ) (x : ℝ) :
    paperShiftedLegendre n x = (-1 : ℝ) ^ n * aeval x (shiftedLegendre n) := by
  rw [paperShiftedLegendre_apply, legendre_eval_eq_neg_one_pow_mul_aeval_add_one_div_two,
    show ((2 * x - 1) + 1) / 2 = x by ring]

/-- Bridge to Mathlib's `Polynomial.shiftedLegendre` via $x \mapsto 1 - x$:
$\widetilde{P}_n(x) = \mathrm{shiftedLegendre}_n(1 - x)$. -/
theorem paperShiftedLegendre_eq_aeval_one_sub (n : ℕ) (x : ℝ) :
    paperShiftedLegendre n x = aeval (1 - x) (shiftedLegendre n) := by
  rw [paperShiftedLegendre_apply, legendre_eval, show (1 - (2 * x - 1)) / 2 = 1 - x by ring]

/-- Reflection symmetry around $1/2$: $\widetilde{P}_n(1 - x) = (-1)^n \widetilde{P}_n(x)$. -/
theorem paperShiftedLegendre_symm (n : ℕ) (x : ℝ) :
    paperShiftedLegendre n (1 - x) = (-1 : ℝ) ^ n * paperShiftedLegendre n x := by
  rw [paperShiftedLegendre_apply, paperShiftedLegendre_apply,
    show 2 * (1 - x) - 1 = -(2 * x - 1) by ring, legendre_eval_neg]

/-- Boundary evaluation $\widetilde{P}_n(1) = 1$. -/
theorem paperShiftedLegendre_eval_one (n : ℕ) : paperShiftedLegendre n 1 = 1 := by
  rw [paperShiftedLegendre_apply, show (2 : ℝ) * 1 - 1 = 1 by ring, legendre_eval_one]

/-- Boundary evaluation $\widetilde{P}_n(0) = (-1)^n$. -/
theorem paperShiftedLegendre_eval_zero (n : ℕ) : paperShiftedLegendre n 0 = (-1 : ℝ) ^ n := by
  rw [paperShiftedLegendre_apply, show (2 : ℝ) * 0 - 1 = -1 by ring, legendre_eval_neg_one]

-- ## 2. Uniqueness of classical Legendre polynomials and Rodrigues formula

private lemma integral_legendre_mul_legendre (m n : ℕ) :
    ∫ x in (-1 : ℝ)..1, (legendre m).eval x * (legendre n).eval x =
      if m = n then 2 / (2 * (n : ℝ) + 1) else 0 := by
  simp_rw [← Real.assocLegendre_zero_right]
  split_ifs with hmn
  · subst hmn
    rw [SphericalHarmonic.integral_assocLegendre_mul_assocLegendre_self (by simp)]
    have hfac : ((m.factorial : ℝ) / (m.factorial : ℝ)) = 1 :=
      div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
    simp [hfac]
  · exact SphericalHarmonic.integral_assocLegendre_mul_assocLegendre_eq_zero_of_ne 0 hmn

private lemma exists_eq_sum_legendre {n : ℕ} {P : ℝ[X]} (hdeg : P.degree < (n : WithBot ℕ)) :
    ∃ c : ℕ → ℝ, P = ∑ k ∈ Finset.range n, C (c k) * legendre k := by
  induction n generalizing P with
  | zero =>
    have hP : P = 0 := by
      by_contra hne; rw [degree_eq_natDegree hne] at hdeg
      exact absurd (WithBot.coe_lt_coe.mp hdeg) (Nat.not_lt_zero _)
    exact ⟨fun _ ↦ 0, by rw [Finset.range_zero, Finset.sum_empty, hP]⟩
  | succ n ih =>
    have hlc : (legendre n).coeff n ≠ 0 := by
      have h := leadingCoeff_ne_zero.mpr (legendre_ne_zero n)
      rwa [leadingCoeff, natDegree_legendre] at h
    let a : ℝ := P.coeff n / (legendre n).coeff n
    let Q : ℝ[X] := P - C a * legendre n
    have hQ_deg : Q.degree < (n : WithBot ℕ) := by
      by_cases hQ0 : Q = 0
      · simp [hQ0]
      · have hCmul : (C a * legendre n).degree ≤ (n : WithBot ℕ) := by
          rcases eq_or_ne a 0 with ha | ha
          · simp [ha]
          · rw [degree_C_mul ha, degree_legendre]
        have hle : Q.degree ≤ (n : WithBot ℕ) :=
          le_trans (degree_sub_le _ _) (max_le (Order.le_of_lt_succ hdeg) hCmul)
        have hnat_ne : Q.natDegree ≠ n := fun heq ↦ by
          have hne := leadingCoeff_ne_zero.mpr hQ0; rw [leadingCoeff, heq] at hne
          exact hne (by dsimp [Q, a]; rw [coeff_C_mul, div_mul_cancel₀ _ hlc, sub_self])
        rw [degree_eq_natDegree hQ0] at hle ⊢
        exact WithBot.coe_lt_coe.mpr (Nat.lt_of_le_of_ne (WithBot.coe_le_coe.mp hle) hnat_ne)
    obtain ⟨c', hc'⟩ := ih hQ_deg
    refine ⟨fun k ↦ if k = n then a else c' k, ?_⟩
    rw [Finset.sum_range_succ]
    dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      Finset.sum_congr rfl fun k hk ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt (Finset.mem_range.mp hk))], ← hc']
    dsimp [Q]; ring

/-- Uniqueness of the degree-$n$ Legendre polynomial on $[-1, 1]$ from orthogonality to lower
degrees and the normalization $P(1) = 1$. -/
theorem legendre_unique_of_orthogonal {n : ℕ} {P : ℝ[X]} (hdeg : P.natDegree ≤ n)
    (hone : P.eval 1 = 1)
    (horth : ∀ m < n, ∫ x in (-1 : ℝ)..1, (legendre m).eval x * P.eval x = 0) :
    P = legendre n := by
  have hdeg_lt : P.degree < ((n + 1 : ℕ) : WithBot ℕ) :=
    lt_of_le_of_lt (natDegree_le_iff_degree_le.mp hdeg)
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n))
  obtain ⟨c, hc⟩ := exists_eq_sum_legendre hdeg_lt
  have hc_zero : ∀ m < n, c m = 0 := by
    intro m hm
    have h0 := horth m hm
    have heval (x : ℝ) :
        (legendre m).eval x * P.eval x =
          ∑ k ∈ Finset.range (n + 1), c k * ((legendre m).eval x * (legendre k).eval x) := by
      rw [hc, ← coe_evalRingHom, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [coe_evalRingHom, eval_mul, eval_C]
      ring
    simp_rw [heval] at h0
    rw [intervalIntegral.integral_finsetSum] at h0
    · simp_rw [intervalIntegral.integral_const_mul, integral_legendre_mul_legendre] at h0
      rw [Finset.sum_eq_single m] at h0
      · simp only [↓reduceIte] at h0
        have hpos : (0 : ℝ) < 2 / (2 * (m : ℝ) + 1) := by positivity
        exact (mul_eq_zero.mp h0).resolve_right hpos.ne'
      · intro k _ hkm
        simp [Ne.symm hkm]
      · intro hm_not
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_lt hm)) hm_not
    · intro k _
      exact ((continuous_const.mul ((legendre m).continuous.mul (legendre k).continuous))
        ).intervalIntegrable _ _
  have hP_eq : P = C (c n) * legendre n := by
    rw [hc, Finset.sum_eq_single n]
    · intro k hk hkn
      have hlt : k < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkn
      simp [hc_zero k hlt]
    · intro hn_not
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn_not
  have hcn : c n = 1 := by
    have h1 := congr_arg (eval (1 : ℝ)) hP_eq
    rw [hone, eval_mul, eval_C, legendre_eval_one, mul_one] at h1
    exact h1.symm
  rw [hP_eq, hcn, C_1, one_mul]

/-- Polynomial-form uniqueness of `Polynomial.legendre n` from orthogonality to all polynomials of
degree `< n` and normalization $P(1) = 1$. -/
theorem legendre_unique_of_orthogonal_poly {n : ℕ} {P : ℝ[X]}
    (hdeg : P.degree ≤ (n : WithBot ℕ)) (hone : P.eval 1 = 1)
    (horth : ∀ Q : ℝ[X], Q.degree < (n : WithBot ℕ) →
      ∫ x in (-1 : ℝ)..1, Q.eval x * P.eval x = 0) :
    P = legendre n := by
  refine legendre_unique_of_orthogonal (natDegree_le_of_degree_le hdeg) hone fun m hm ↦ ?_
  refine horth (legendre m) ?_
  rw [degree_legendre]
  exact WithBot.coe_lt_coe.mpr hm

private lemma iterate_derivative_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (p : R[X]) (k : ℕ) : (derivative^[k] p).map f = derivative^[k] (p.map f) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih (derivative p), derivative_map]

private lemma iterate_derivative_comp_half_one_sub_X (p : ℝ[X]) (k : ℕ) :
    (derivative^[k] p).comp (C (1 / 2 : ℝ) * (1 - X)) =
      C ((-2 : ℝ) ^ k) * derivative^[k] (p.comp (C (1 / 2 : ℝ) * (1 - X))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hd := congr_arg derivative ih
    have hq_deriv : derivative (C (1 / 2 : ℝ) * (1 - X)) = C (-1 / 2 : ℝ) := by
      rw [derivative_C_mul, derivative_sub, derivative_one, derivative_X, zero_sub,
        ← C_1, ← C_neg, ← C_mul]
      congr 1
      norm_num
    rw [derivative_comp, hq_deriv, derivative_C_mul] at hd
    calc
      (derivative^[k + 1] p).comp (C (1 / 2 : ℝ) * (1 - X))
        = C (-2 : ℝ) *
            (((derivative (derivative^[k] p)).comp (C (1 / 2 : ℝ) * (1 - X))) *
              C (-1 / 2 : ℝ)) := by
          rw [Function.iterate_succ_apply' derivative k, mul_comm _ (C (-1 / 2 : ℝ)),
            ← mul_assoc, ← C_mul]
          norm_num
      _ = C ((-2 : ℝ) ^ (k + 1)) *
            derivative^[k + 1] (p.comp (C (1 / 2 : ℝ) * (1 - X))) := by
          rw [mul_comm _ (C (-1 / 2 : ℝ)), hd, Function.iterate_succ_apply' derivative k (p.comp _),
            pow_succ', C_mul, mul_assoc]

private lemma shifted_base_comp_half_one_sub_X (n : ℕ) :
    ((X : ℝ[X]) ^ n * (1 - X) ^ n).comp (C (1 / 2 : ℝ) * (1 - X)) =
      C ((-1 / 4 : ℝ) ^ n) * (X ^ 2 - 1) ^ n := by
  rw [mul_comp, pow_comp, pow_comp, sub_comp, one_comp, X_comp, ← mul_pow]
  have hlin : (C (1 / 2 : ℝ) * (1 - X)) * (1 - C (1 / 2 : ℝ) * (1 - X)) =
      C (-1 / 4 : ℝ) * (X ^ 2 - 1) := by
    apply Polynomial.funext
    intro t
    simp only [eval_mul, eval_C, eval_sub, eval_one, eval_X, eval_pow]
    ring
  rw [hlin, mul_pow, ← C_pow]

/-- Polynomial form of Rodrigues' formula:
$2^n n!\, P_n(X) = \frac{d^n}{dX^n}(X^2 - 1)^n$. -/
theorem two_pow_mul_factorial_mul_legendre (n : ℕ) :
    C ((2 : ℝ) ^ n * (n.factorial : ℝ)) * legendre n =
      derivative^[n] ((X ^ 2 - 1) ^ n) := by
  have hshifted : C (n.factorial : ℝ) * (shiftedLegendre n).map (algebraMap ℤ ℝ) =
      derivative^[n] ((X : ℝ[X]) ^ n * (1 - X) ^ n) := by
    have hz := congr_arg (Polynomial.map (algebraMap ℤ ℝ)) (factorial_mul_shiftedLegendre_eq n)
    rw [Polynomial.map_mul, iterate_derivative_map] at hz
    simpa [Polynomial.map_sub, Polynomial.map_pow] using hz
  have hcomp := congr_arg (fun p : ℝ[X] ↦ p.comp (C (1 / 2 : ℝ) * (1 - X))) hshifted
  simp only [mul_comp, C_comp] at hcomp
  rw [← legendre_def, iterate_derivative_comp_half_one_sub_X,
    shifted_base_comp_half_one_sub_X, iterate_derivative_C_mul] at hcomp
  calc
    C ((2 : ℝ) ^ n * (n.factorial : ℝ)) * legendre n
      = C ((2 : ℝ) ^ n) * (C (n.factorial : ℝ) * legendre n) := by rw [C_mul, mul_assoc]
    _ = C ((2 : ℝ) ^ n) *
          (C ((-2 : ℝ) ^ n) * (C ((-1 / 4 : ℝ) ^ n) * derivative^[n] ((X ^ 2 - 1) ^ n))) := by
        rw [hcomp]
    _ = C (((2 : ℝ) * (-2) * (-1 / 4)) ^ n) * derivative^[n] ((X ^ 2 - 1) ^ n) := by
        rw [← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul, mul_pow, mul_pow]
    _ = derivative^[n] ((X ^ 2 - 1) ^ n) := by
        norm_num

private lemma iteratedDeriv_eval_polynomial (p : ℝ[X]) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ p.eval t) x = (derivative^[k] p).eval x := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ' (f := fun t : ℝ ↦ p.eval t), Function.iterate_succ_apply]
    have hderiv : (deriv fun t : ℝ ↦ p.eval t) = fun t : ℝ ↦ p.derivative.eval t := by
      ext t
      exact p.deriv
    rw [hderiv, ih p.derivative]

/-- Analytic Rodrigues formula (`main.tex` line 183):
$P_n(x) = \frac{1}{2^n n!} \frac{d^n}{dx^n}(x^2 - 1)^n$. -/
theorem legendre_rodrigues (n : ℕ) (x : ℝ) :
    (legendre n).eval x =
      (1 / ((2 : ℝ) ^ n * (n.factorial : ℝ))) *
        iteratedDeriv n (fun t : ℝ ↦ (t ^ 2 - 1) ^ n) x := by
  have hfun : (fun t : ℝ ↦ (t ^ 2 - 1) ^ n) =
      fun t : ℝ ↦ (((X : ℝ[X]) ^ 2 - 1) ^ n).eval t := by
    ext t
    simp
  rw [hfun, iteratedDeriv_eval_polynomial, ← two_pow_mul_factorial_mul_legendre,
    eval_mul, eval_C]
  have hne : (2 : ℝ) ^ n * (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hne]

/-- Definite parity of the classical Legendre polynomials (`\label{eq:parity}`,
`main.tex` lines 186–188): $P_n(-x) = (-1)^n P_n(x)$. -/
theorem legendre_parity (n : ℕ) (x : ℝ) :
    (legendre n).eval (-x) = (-1 : ℝ) ^ n * (legendre n).eval x :=
  legendre_eval_neg n x

/-- Uniqueness of the shifted Legendre polynomials with respect to the uniform measure on
$[0, 1]$ (`main.tex` line 785): if $\deg P \le n$, $P(1) = 1$, and
$\int_0^1 \widetilde{P}_m(x) P(x)\,dx = 0$ for all $m < n$, then $P = \widetilde{P}_n$. -/
theorem paperShiftedLegendre_unique_of_orthogonal {n : ℕ} {P : ℝ[X]} (hdeg : P.natDegree ≤ n)
    (hone : P.eval 1 = 1)
    (horth : ∀ m < n, ∫ x in (0 : ℝ)..1, paperShiftedLegendre m x * P.eval x = 0) :
    P = paperShiftedLegendrePoly n := by
  let Q : ℝ[X] := P.comp (C (1 / 2 : ℝ) * (X + 1))
  have hQ_eval (t : ℝ) : Q.eval t = P.eval ((t + 1) / 2) := by
    simp only [Q, eval_comp, eval_mul, eval_C, eval_add, eval_X, eval_one]
    ring_nf
  have hlin_deg : (C (1 / 2 : ℝ) * (X + 1)).natDegree ≤ 1 := by
    have h : C (1 / 2 : ℝ) * (X + 1) = C (1 / 2 : ℝ) * X + C (1 / 2 : ℝ) := by ring
    rw [h, natDegree_add_C, natDegree_C_mul_X _ (by norm_num)]
  have hQ_deg : Q.natDegree ≤ n := by
    calc Q.natDegree ≤ P.natDegree * (C (1 / 2 : ℝ) * (X + 1)).natDegree := natDegree_comp_le
      _ ≤ n * 1 := Nat.mul_le_mul hdeg hlin_deg
      _ = n := mul_one n
  have hQ_one : Q.eval 1 = 1 := by
    rw [hQ_eval, show (1 + 1 : ℝ) / 2 = 1 by ring, hone]
  have hQ_orth : ∀ m < n, ∫ t in (-1 : ℝ)..1, (legendre m).eval t * Q.eval t = 0 := by
    intro m hm
    have hsub := intervalIntegral.integral_comp_mul_sub (a := (0 : ℝ)) (b := 1)
      (fun t ↦ (legendre m).eval t * Q.eval t) (by norm_num : (2 : ℝ) ≠ 0) 1
    simp only [mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by ring, smul_eq_mul] at hsub
    have heq : (fun x : ℝ ↦ (legendre m).eval (2 * x - 1) * Q.eval (2 * x - 1)) =
        fun x ↦ paperShiftedLegendre m x * P.eval x := by
      ext x
      rw [paperShiftedLegendre_apply, hQ_eval, show (2 * x - 1 + 1) / 2 = x by ring]
    rw [heq, horth m hm] at hsub
    exact (mul_eq_zero.mp hsub.symm).resolve_left (by norm_num)
  have hQ_eq : Q = legendre n := legendre_unique_of_orthogonal hQ_deg hQ_one hQ_orth
  apply Polynomial.funext
  intro x
  have hx := congr_arg (eval (2 * x - 1)) hQ_eq
  rw [hQ_eval, show (2 * x - 1 + 1) / 2 = x by ring] at hx
  rw [hx, eval_paperShiftedLegendrePoly, paperShiftedLegendre_apply]

-- ## 3. Orthogonality on [0, 1], Table 1, and zero unit-interval integral

/-- Orthogonality and $L^2([0, 1])$ norm of shifted Legendre polynomials
(`main.tex` line 195):
$\int_0^1 \widetilde{P}_m(x) \widetilde{P}_n(x)\,dx = \frac{1}{2n + 1}\delta_{mn}$. -/
theorem integral_paperShiftedLegendre_mul (m n : ℕ) :
    ∫ x in (0 : ℝ)..1, paperShiftedLegendre m x * paperShiftedLegendre n x =
      if m = n then 1 / (2 * (n : ℝ) + 1) else 0 := by
  have hsub := intervalIntegral.integral_comp_mul_sub (a := (0 : ℝ)) (b := 1)
    (fun t ↦ (legendre m).eval t * (legendre n).eval t) (by norm_num : (2 : ℝ) ≠ 0) 1
  simp only [mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by ring, smul_eq_mul] at hsub
  simp_rw [paperShiftedLegendre_apply]
  rw [hsub, integral_legendre_mul_legendre]
  split_ifs with hmn
  · subst hmn
    ring
  · simp

/-- Orthonormality on $[0, 1]$ of Neyman's normalized shifted Legendre basis
$\sqrt{2n + 1}\,\widetilde{P}_n(x)$ (`main.tex` line 220). -/
theorem integral_sqrt_mul_paperShiftedLegendre_mul (m n : ℕ) :
    ∫ x in (0 : ℝ)..1,
      (Real.sqrt (2 * (m : ℝ) + 1) * paperShiftedLegendre m x) *
        (Real.sqrt (2 * (n : ℝ) + 1) * paperShiftedLegendre n x) =
      if m = n then 1 else 0 := by
  have hmul :
      (fun x ↦ (Real.sqrt (2 * (m : ℝ) + 1) * paperShiftedLegendre m x) *
          (Real.sqrt (2 * (n : ℝ) + 1) * paperShiftedLegendre n x)) =
        fun x ↦ (Real.sqrt (2 * (m : ℝ) + 1) * Real.sqrt (2 * (n : ℝ) + 1)) *
          (paperShiftedLegendre m x * paperShiftedLegendre n x) := by
    ext x
    ring
  rw [hmul, intervalIntegral.integral_const_mul, integral_paperShiftedLegendre_mul]
  split_ifs with hmn
  · subst hmn
    rw [Real.mul_self_sqrt (by positivity)]
    have hpos : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hpos]
  · simp

/-- Zero unit-interval integral for $k \ge 1$ (`\label{eq:integral-Legendre}`, `main.tex` line 216):
$\int_0^1 \widetilde{P}_k(x)\,dx = 0$. -/
theorem integral_paperShiftedLegendre_eq_zero {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..1, paperShiftedLegendre k x = 0 := by
  have h := integral_paperShiftedLegendre_mul 0 k
  have hne : (0 : ℕ) ≠ k := by omega
  simp only [paperShiftedLegendre_apply, legendre_zero, eval_one, one_mul, hne, ↓reduceIte] at h
  exact h

/-- Table 1 (`\label{tab:shifted-LP}`, $n = 0$): $\widetilde{P}_0(x) = 1$. -/
theorem paperShiftedLegendre_zero (x : ℝ) : paperShiftedLegendre 0 x = 1 := by
  simp [paperShiftedLegendre_apply]

/-- Table 1 (`\label{tab:shifted-LP}`, $n = 1$): $\widetilde{P}_1(x) = 2x - 1$. -/
theorem paperShiftedLegendre_one (x : ℝ) : paperShiftedLegendre 1 x = 2 * x - 1 := by
  simp [paperShiftedLegendre_apply]

/-- Table 1 (`\label{tab:shifted-LP}`, $n = 2$): $\widetilde{P}_2(x) = 6x^2 - 6x + 1$. -/
theorem paperShiftedLegendre_two (x : ℝ) :
    paperShiftedLegendre 2 x = 6 * x ^ 2 - 6 * x + 1 := by
  rw [paperShiftedLegendre_eq_neg_one_pow_mul_aeval, shiftedLegendre, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [aeval_def, eval₂_eq_eval_map]
  simp; norm_num [Nat.choose]; ring

/-- Table 1 (`\label{tab:shifted-LP}`, $n = 3$):
$\widetilde{P}_3(x) = 20x^3 - 30x^2 + 12x - 1$. -/
theorem paperShiftedLegendre_three (x : ℝ) :
    paperShiftedLegendre 3 x = 20 * x ^ 3 - 30 * x ^ 2 + 12 * x - 1 := by
  rw [paperShiftedLegendre_eq_neg_one_pow_mul_aeval, shiftedLegendre, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [aeval_def, eval₂_eq_eval_map]
  simp; norm_num [Nat.choose]; ring

/-- Table 1 (`\label{tab:shifted-LP}`, $n = 4$):
$\widetilde{P}_4(x) = 70x^4 - 140x^3 + 90x^2 - 20x + 1$. -/
theorem paperShiftedLegendre_four (x : ℝ) :
    paperShiftedLegendre 4 x = 70 * x ^ 4 - 140 * x ^ 3 + 90 * x ^ 2 - 20 * x + 1 := by
  rw [paperShiftedLegendre_eq_neg_one_pow_mul_aeval, shiftedLegendre, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [aeval_def, eval₂_eq_eval_map]
  simp; norm_num [Nat.choose]; ring

/-- Polynomial form of Table 1 ($n = 0$): $\widetilde{P}_0 = 1$. -/
@[simp]
theorem paperShiftedLegendrePoly_zero : paperShiftedLegendrePoly 0 = 1 :=
  Polynomial.funext fun x ↦ by simp

/-- Polynomial form of Table 1 ($n = 1$): $\widetilde{P}_1 = 2X - 1$. -/
theorem paperShiftedLegendrePoly_one : paperShiftedLegendrePoly 1 = 2 * X - 1 :=
  Polynomial.funext fun x ↦ by simp

/-- Polynomial form of Table 1 ($n = 2$): $\widetilde{P}_2 = 6X^2 - 6X + 1$. -/
theorem paperShiftedLegendrePoly_two :
    paperShiftedLegendrePoly 2 = 6 * X ^ 2 - 6 * X + 1 :=
  Polynomial.funext fun x ↦ by rw [eval_paperShiftedLegendrePoly, paperShiftedLegendre_two]; simp

/-- Polynomial form of Table 1 ($n = 3$): $\widetilde{P}_3 = 20X^3 - 30X^2 + 12X - 1$. -/
theorem paperShiftedLegendrePoly_three :
    paperShiftedLegendrePoly 3 = 20 * X ^ 3 - 30 * X ^ 2 + 12 * X - 1 :=
  Polynomial.funext fun x ↦ by
    rw [eval_paperShiftedLegendrePoly, paperShiftedLegendre_three]; simp

/-- Polynomial form of Table 1 ($n = 4$):
$\widetilde{P}_4 = 70X^4 - 140X^3 + 90X^2 - 20X + 1$. -/
theorem paperShiftedLegendrePoly_four :
    paperShiftedLegendrePoly 4 = 70 * X ^ 4 - 140 * X ^ 3 + 90 * X ^ 2 - 20 * X + 1 :=
  Polynomial.funext fun x ↦ by rw [eval_paperShiftedLegendrePoly, paperShiftedLegendre_four]; simp

-- ## 4. Extrema of shifted Legendre polynomials on [0, 1]

private def legendreEnergy (k : ℕ) (x : ℝ) : ℝ :=
  (1 - x ^ 2) * ((derivative (legendre k)).eval x) ^ 2 +
    (k : ℝ) * (k + 1) * ((legendre k).eval x) ^ 2

private lemma hasDerivAt_legendreEnergy (k : ℕ) (x : ℝ) :
    HasDerivAt (legendreEnergy k) (2 * x * ((derivative (legendre k)).eval x) ^ 2) x := by
  let P := legendre k
  let P' := derivative P
  refine (((((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_pow 2 x)).congr_deriv
    (show (0 : ℝ) - 2 * x ^ (2 - 1) = -2 * x by ring)).mul ((P'.hasDerivAt x).pow 2)).add
    (((P.hasDerivAt x).pow 2).const_mul ((k : ℝ) * (k + 1)))).congr_deriv ?_
  have hode := congr_arg (eval x) (legendre_ode k)
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_X, eval_C, eval_zero,
    Function.iterate_succ_apply', Function.iterate_zero, id_eq] at hode
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply]
  linear_combination 2 * P'.eval x * hode

private lemma monotoneOn_legendreEnergy (k : ℕ) : MonotoneOn (legendreEnergy k) (Set.Icc 0 1) :=
  monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun x _ ↦ (hasDerivAt_legendreEnergy k x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hasDerivAt_legendreEnergy k x).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      rw [(hasDerivAt_legendreEnergy k x).deriv, interior_Icc] at *
      have := hx.1
      positivity)

private lemma legendreEnergy_one (k : ℕ) : legendreEnergy k 1 = (k : ℝ) * (k + 1) := by
  unfold legendreEnergy
  rw [legendre_eval_one]
  ring

private lemma abs_legendre_eval_le_one (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |(legendre k).eval t| ≤ 1 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have hc_pos : (0 : ℝ) < (k : ℝ) * (k + 1) := by positivity
  have hnonneg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ((legendre k).eval s) ^ 2 ≤ 1 := by
    intro s hs
    have hE_le : legendreEnergy k s ≤ (k : ℝ) * (k + 1) := by
      rw [← legendreEnergy_one k]
      exact monotoneOn_legendreEnergy k hs ⟨zero_le_one, le_rfl⟩ hs.2
    have h1s : 0 ≤ (1 - s ^ 2) * ((derivative (legendre k)).eval s) ^ 2 :=
      mul_nonneg (by nlinarith [hs.1, hs.2]) (sq_nonneg _)
    have hmul : (k : ℝ) * (k + 1) * ((legendre k).eval s) ^ 2 ≤ (k : ℝ) * (k + 1) * 1 := by
      unfold legendreEnergy at hE_le
      linarith
    exact le_of_mul_le_mul_left hmul hc_pos
  have hsq : ((legendre k).eval t) ^ 2 ≤ 1 := by
    rcases le_total 0 t with ht0 | ht0
    · exact hnonneg t ⟨ht0, ht.2⟩
    · have h := hnonneg (-t) ⟨neg_nonneg.mpr ht0, by linarith [ht.1]⟩
      rw [legendre_eval_neg, mul_pow, ← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow,
        one_mul] at h
      exact h
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg ((legendre k).eval t + 1)],
    by nlinarith [sq_nonneg ((legendre k).eval t - 1)]⟩

/-- Pointwise bound $|\widetilde{P}_k(p)| \le 1$ for $p \in [0, 1]$. -/
theorem abs_paperShiftedLegendre_le_one (k : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    |paperShiftedLegendre k p| ≤ 1 := by
  rw [paperShiftedLegendre_apply]
  exact abs_legendre_eval_le_one k ⟨by linarith [hp.1], by linarith [hp.2]⟩

private lemma legendre_eval_sq_lt_one_of_mem_Ico {k : ℕ} (hk : 1 ≤ k) {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) 1) : ((legendre k).eval t) ^ 2 < 1 := by
  have hle : ((legendre k).eval t) ^ 2 ≤ 1 := by
    have habs := abs_legendre_eval_le_one k ⟨by linarith [ht.1], ht.2.le⟩
    rw [← sq_abs]
    nlinarith [abs_nonneg ((legendre k).eval t)]
  by_contra hnot
  have hsq1 : ((legendre k).eval t) ^ 2 = 1 := le_antisymm hle (not_lt.mp hnot)
  let c : ℝ := (k : ℝ) * (k + 1)
  have hmono := monotoneOn_legendreEnergy k
  have hEt : legendreEnergy k t = c := by
    refine le_antisymm ((hmono ⟨ht.1, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ ht.2.le).trans_eq
      (legendreEnergy_one k)) ?_
    unfold legendreEnergy
    have h1t : 0 ≤ (1 - t ^ 2) * ((derivative (legendre k)).eval t) ^ 2 :=
      mul_nonneg (by nlinarith [ht.1, ht.2]) (sq_nonneg _)
    rw [hsq1, mul_one]
    linarith
  have hE_const : ∀ s ∈ Set.Ioo t 1, legendreEnergy k s = c := fun s hs ↦
    le_antisymm
      ((hmono ⟨by linarith [ht.1, hs.1], hs.2.le⟩ ⟨zero_le_one, le_rfl⟩ hs.2.le).trans_eq
        (legendreEnergy_one k))
      (hEt.symm.trans_le (hmono ⟨ht.1, ht.2.le⟩ ⟨by linarith [ht.1, hs.1], hs.2.le⟩ hs.1.le))
  have hP'_eq_zero : derivative (legendre k) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.Ioo_infinite ht.2).mono fun s hs ↦ ?_
    have hev : legendreEnergy k =ᶠ[𝓝 s] fun _ ↦ c :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2) hE_const
    have hd0 : deriv (legendreEnergy k) s = 0 := by rw [hev.deriv_eq, deriv_const]
    rw [(hasDerivAt_legendreEnergy k s).deriv] at hd0
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hd0).resolve_left (by linarith [ht.1, hs.1]))
  have hcoeff : (derivative (legendre k)).coeff (k - 1) ≠ 0 := by
    rw [coeff_derivative, show k - 1 + 1 = k by omega]
    have hlc : (legendre k).coeff k ≠ 0 := by
      have h := leadingCoeff_ne_zero.mpr (legendre_ne_zero k)
      rwa [leadingCoeff, natDegree_legendre] at h
    exact mul_ne_zero hlc (by positivity)
  rw [hP'_eq_zero, coeff_zero] at hcoeff
  exact hcoeff rfl

/-- Strict interior bound $|P_k(t)| < 1$ on $(-1, 1)$ for every degree $k \ge 1$. -/
theorem abs_legendre_eval_lt_one_of_mem_Ioo {k : ℕ} (hk : 1 ≤ k) {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) : |(legendre k).eval t| < 1 := by
  have hsq_lt : ((legendre k).eval t) ^ 2 < 1 := by
    rcases le_total 0 t with ht0 | ht0
    · exact legendre_eval_sq_lt_one_of_mem_Ico hk ⟨ht0, ht.2⟩
    · have hneg := legendre_eval_sq_lt_one_of_mem_Ico hk
        ⟨neg_nonneg.mpr ht0, neg_lt.mpr ht.1⟩
      rw [legendre_eval_neg, mul_pow, ← pow_mul, mul_comm k 2, pow_mul,
        neg_one_sq, one_pow, one_mul] at hneg
      exact hneg
  rw [← sq_lt_one_iff_abs_lt_one]
  exact hsq_lt

/-- Strict interior bound $|\widetilde{P}_k(p)| < 1$ on $(0, 1)$ for every degree $k \ge 1$. -/
theorem abs_paperShiftedLegendre_lt_one_of_mem_Ioo {k : ℕ} (hk : 1 ≤ k) {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) : |paperShiftedLegendre k p| < 1 := by
  rw [paperShiftedLegendre_apply]
  exact abs_legendre_eval_lt_one_of_mem_Ioo hk ⟨by linarith [hp.1], by linarith [hp.2]⟩

/-- Global maximum $M_k = \max_{p \in [0, 1]} \widetilde{P}_k(p)$ (`main.tex` line 232). -/
def shiftedLegendreMax (k : ℕ) : ℝ :=
  sSup (paperShiftedLegendre k '' Set.Icc (0 : ℝ) 1)

/-- Definitional unfolding of `shiftedLegendreMax`. -/
theorem shiftedLegendreMax_def (k : ℕ) :
    shiftedLegendreMax k = sSup (paperShiftedLegendre k '' Set.Icc (0 : ℝ) 1) := by
  unfold shiftedLegendreMax
  rfl

/-- Global minimum $m_k = \min_{p \in [0, 1]} \widetilde{P}_k(p)$ (`main.tex` line 232). -/
def shiftedLegendreMin (k : ℕ) : ℝ :=
  sInf (paperShiftedLegendre k '' Set.Icc (0 : ℝ) 1)

/-- Definitional unfolding of `shiftedLegendreMin`. -/
theorem shiftedLegendreMin_def (k : ℕ) :
    shiftedLegendreMin k = sInf (paperShiftedLegendre k '' Set.Icc (0 : ℝ) 1) := by
  unfold shiftedLegendreMin
  rfl

private lemma bddAbove_image_paperShiftedLegendre (k : ℕ) :
    BddAbove (paperShiftedLegendre k '' Set.Icc (0 : ℝ) 1) :=
  (isCompact_Icc.image (continuous_paperShiftedLegendre k)).bddAbove

private lemma bddBelow_image_paperShiftedLegendre (k : ℕ) :
    BddBelow (paperShiftedLegendre k '' Set.Icc (0 : ℝ) 1) :=
  (isCompact_Icc.image (continuous_paperShiftedLegendre k)).bddBelow

/-- Every value on $[0, 1]$ is bounded below by `shiftedLegendreMin k`. -/
theorem shiftedLegendreMin_le_paperShiftedLegendre (k : ℕ) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) : shiftedLegendreMin k ≤ paperShiftedLegendre k p :=
  csInf_le (bddBelow_image_paperShiftedLegendre k) ⟨p, hp, rfl⟩

/-- Every value on $[0, 1]$ is bounded above by `shiftedLegendreMax k`. -/
theorem paperShiftedLegendre_le_shiftedLegendreMax (k : ℕ) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) : paperShiftedLegendre k p ≤ shiftedLegendreMax k :=
  le_csSup (bddAbove_image_paperShiftedLegendre k) ⟨p, hp, rfl⟩

/-- Compactness attainment of the global minimum `shiftedLegendreMin k` on $[0, 1]$. -/
theorem exists_mem_Icc_eq_shiftedLegendreMin (k : ℕ) :
    ∃ p ∈ Set.Icc (0 : ℝ) 1, paperShiftedLegendre k p = shiftedLegendreMin k := by
  have hmem := (isCompact_Icc.image (continuous_paperShiftedLegendre k)).sInf_mem
    ((Set.nonempty_Icc.mpr zero_le_one).image _)
  rcases hmem with ⟨p, hp, hpeq⟩
  exact ⟨p, hp, hpeq⟩

/-- Compactness attainment of the global maximum `shiftedLegendreMax k` on $[0, 1]$. -/
theorem exists_mem_Icc_eq_shiftedLegendreMax (k : ℕ) :
    ∃ p ∈ Set.Icc (0 : ℝ) 1, paperShiftedLegendre k p = shiftedLegendreMax k := by
  have hmem := (isCompact_Icc.image (continuous_paperShiftedLegendre k)).sSup_mem
    ((Set.nonempty_Icc.mpr zero_le_one).image _)
  rcases hmem with ⟨p, hp, hpeq⟩
  exact ⟨p, hp, hpeq⟩

/-- Global maximum on $[0, 1]$ (`main.tex` line 613): $M_k = \widetilde{P}_k(1) = 1$. -/
@[simp]
theorem shiftedLegendreMax_eq_one (k : ℕ) : shiftedLegendreMax k = 1 := by
  apply le_antisymm
  · obtain ⟨p, hp, hpeq⟩ := exists_mem_Icc_eq_shiftedLegendreMax k
    rw [← hpeq]
    exact (abs_le.mp (abs_paperShiftedLegendre_le_one k hp)).2
  · rw [← paperShiftedLegendre_eval_one k]
    exact paperShiftedLegendre_le_shiftedLegendreMax k ⟨zero_le_one, le_rfl⟩

/-- Universal lower bound on the global minimum (`main.tex` line 613): $m_k \ge -1$. -/
theorem neg_one_le_shiftedLegendreMin (k : ℕ) : -1 ≤ shiftedLegendreMin k := by
  obtain ⟨p, hp, hpeq⟩ := exists_mem_Icc_eq_shiftedLegendreMin k
  rw [← hpeq]
  exact (abs_le.mp (abs_paperShiftedLegendre_le_one k hp)).1

/-- Strict negativity of the global minimum for $k \ge 1$: $m_k < 0$. -/
theorem shiftedLegendreMin_lt_zero {k : ℕ} (hk : 1 ≤ k) : shiftedLegendreMin k < 0 := by
  by_contra hnot
  have hnn : ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ paperShiftedLegendre k p := fun p hp ↦
    (not_lt.mp hnot).trans (shiftedLegendreMin_le_paperShiftedLegendre k hp)
  let f : ℝ → ℝ := fun x ↦ max 0 (paperShiftedLegendre k x)
  have hint_f : ∫ x in (0 : ℝ)..1, f x = 0 := by
    rw [intervalIntegral.integral_congr (g := paperShiftedLegendre k) (fun x hx ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hx; exact max_eq_right (hnn x hx)),
      integral_paperShiftedLegendre_eq_zero hk]
  have hpos_f : 0 < ∫ x in (0 : ℝ)..1, f x := by
    rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun x ↦ le_max_left 0 _)
      ((continuous_const.max (continuous_paperShiftedLegendre k)).intervalIntegrable _ _)]
    refine ⟨zero_lt_one, ?_⟩
    have hopen : IsOpen {x : ℝ | x ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < paperShiftedLegendre k x} :=
      isOpen_Ioo.inter (isOpen_lt continuous_const (continuous_paperShiftedLegendre k))
    have h1_mem : (1 : ℝ) ∈ {x : ℝ | 0 < paperShiftedLegendre k x} := by
      change 0 < paperShiftedLegendre k 1; rw [paperShiftedLegendre_eval_one]; norm_num
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp
      ((isOpen_lt continuous_const (continuous_paperShiftedLegendre k)).mem_nhds h1_mem)
    let x₀ : ℝ := 1 - min (1 / 2) (δ / 2)
    have hmin_pos : 0 < min (1 / 2 : ℝ) (δ / 2) := lt_min (by norm_num) (by linarith)
    have hx₀_mem : x₀ ∈ {x : ℝ | x ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < paperShiftedLegendre k x} := by
      refine ⟨⟨by dsimp [x₀]; linarith [min_le_left (1 / 2 : ℝ) (δ / 2)],
        by dsimp [x₀]; linarith⟩, hδ_sub ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_pos (by dsimp [x₀]; linarith)]
      dsimp [x₀]; linarith [min_le_right (1 / 2 : ℝ) (δ / 2)]
    refine lt_of_lt_of_le (hopen.measure_pos volume ⟨x₀, hx₀_mem⟩) (measure_mono fun x hx ↦ ?_)
    refine ⟨?_, Set.Ioo_subset_Ioc_self hx.1⟩
    change f x ≠ 0; rw [show f x = paperShiftedLegendre k x from max_eq_right hx.2.le]
    exact hx.2.ne'
  linarith

/-- Exact characterization of when $m_k = -1$ (`main.tex` line 613):
$\min_{p \in [0, 1]} \widetilde{P}_k(p) = -1 \iff k \text{ is odd}$ (attained at $p = 0$). -/
theorem shiftedLegendreMin_eq_neg_one_iff (k : ℕ) : shiftedLegendreMin k = -1 ↔ Odd k := by
  constructor
  · intro hmin
    obtain ⟨p, hp, hpeq⟩ := exists_mem_Icc_eq_shiftedLegendreMin k
    rw [hmin] at hpeq
    have hk1 : 1 ≤ k := by
      by_contra hk0
      have hk_eq : k = 0 := by omega
      subst hk_eq; rw [paperShiftedLegendre_zero] at hpeq; norm_num at hpeq
    have hp0 : p = 0 := by
      rcases eq_or_lt_of_le hp.1 with rfl | hp_pos
      · rfl
      · rcases eq_or_lt_of_le hp.2 with rfl | hp_lt1
        · rw [paperShiftedLegendre_eval_one] at hpeq; norm_num at hpeq
        · have hlt := abs_paperShiftedLegendre_lt_one_of_mem_Ioo hk1 ⟨hp_pos, hp_lt1⟩
          rw [hpeq, abs_neg, abs_one] at hlt; exact absurd hlt (lt_irrefl 1)
    subst hp0; rw [paperShiftedLegendre_eval_zero] at hpeq
    rcases Nat.even_or_odd k with heven | hodd
    · rw [heven.neg_one_pow] at hpeq; norm_num at hpeq
    · exact hodd
  · intro hodd
    refine le_antisymm ?_ (neg_one_le_shiftedLegendreMin k)
    calc shiftedLegendreMin k ≤ paperShiftedLegendre k 0 :=
          shiftedLegendreMin_le_paperShiftedLegendre k ⟨le_rfl, zero_le_one⟩
      _ = (-1 : ℝ) ^ k := paperShiftedLegendre_eval_zero k
      _ = -1 := hodd.neg_one_pow

/-- Strict lower bound $-1 < m_k$ for even degree $k$. -/
theorem neg_one_lt_shiftedLegendreMin_of_even {k : ℕ} (hk : Even k) :
    -1 < shiftedLegendreMin k :=
  lt_of_le_of_ne (neg_one_le_shiftedLegendreMin k) fun h ↦
    (Nat.not_odd_iff_even.mpr hk) ((shiftedLegendreMin_eq_neg_one_iff k).mp h.symm)

/-- Explicit global minimum for $k = 1$: $m_1 = -1$. -/
theorem shiftedLegendreMin_one : shiftedLegendreMin 1 = -1 :=
  (shiftedLegendreMin_eq_neg_one_iff 1).mpr odd_one

/-- Explicit global minimum for $k = 2$: $m_2 = -1/2$. -/
theorem shiftedLegendreMin_two : shiftedLegendreMin 2 = -1 / 2 := by
  apply le_antisymm
  · calc shiftedLegendreMin 2 ≤ paperShiftedLegendre 2 (1 / 2) :=
          shiftedLegendreMin_le_paperShiftedLegendre 2 ⟨by norm_num, by norm_num⟩
      _ = -1 / 2 := by rw [paperShiftedLegendre_two]; norm_num
  · obtain ⟨p, _, hpeq⟩ := exists_mem_Icc_eq_shiftedLegendreMin 2
    rw [← hpeq, paperShiftedLegendre_two]; nlinarith [sq_nonneg (p - 1 / 2)]

end Papers.arxiv_2606_20859
