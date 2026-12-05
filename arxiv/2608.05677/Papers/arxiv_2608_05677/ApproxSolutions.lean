module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quansen Jiu, Yuhan Cao, "Periodic Solutions
   to the Steady Viscous Burgers Equation: A Constructive Example", arXiv:2608.05677,
   https://arxiv.org/abs/2608.05677. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2608_05677.FourierSeries

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2608_05677.FourierApprox

/-!
# Constructive Approximate Solutions `u_k` and Section 2 Induction

Constructive approximate solutions `u_k` for the steady viscous Burgers equation with base profile
`u₀(x) = -(2 + cos x)` and forcing `f(x) = u₀(x) u₀'(x)` from Section 1–2 of Jiu and Cao,
*Periodic Solutions to the Steady Viscous Burgers Equation: A Constructive Example*
(`arXiv:2608.05677`):

1. **Base profile and recurrence relation**: `approxBase`, `approxForcing`, recursive construction
   `approxSol : ℕ → ℝ → ℝ`, satisfying the integrated recurrence `\eqref{2.2}`
   `u₀ u_k = u'_{k-1} - (1/2) ∑_{i+j=k, 1 ≤ i, j} u_i u_j` and the differentiated recurrence
   `\eqref{22.2}` `∑_{i+j=k} u_i u'_j = u''_{k-1}` (with zero constant term at `k = 0`).
2. **Smoothness, periodicity, parity, and Section 2 polynomial-Fourier structure**: every
   `approxSol k` is `ContDiff ℝ ∞`, `2π`-periodic, even for even `k` and odd for odd `k`, and for
   all `m ≥ 1` has the polynomial-weighted `cosFourierSeries` / `sinFourierSeries` representation of
   degree `≤ 2 * m - 2` (`theorem_0_1` / `theorem_3_1`).
3. **Explicit formulas and errata counterexamples**: closed-form Fourier expansions `u₁`
   (`\eqref{2.3}`–`\eqref{2.6}`) and `u₂` (`\eqref{2.7}`–`\eqref{2.11}`), together with the
   counterexample showing the literal constant term `-√3/18` in lines 143 and 562 (vs `-√3/36`) and
   the missing `a_{k,0}/2` normalization in literal `\eqref{0.1}`/`\eqref{3.1}` do not satisfy
   `u₀ u₂ = u₁' - u₁^2 / 2`.

## Main declarations

* `Papers.arxiv_2608_05677.approxBase`, `Papers.arxiv_2608_05677.approxForcing`,
  `Papers.arxiv_2608_05677.approxSol`
* `Papers.arxiv_2608_05677.approxSol_zero`, `Papers.arxiv_2608_05677.approxSol_rec`,
  `Papers.arxiv_2608_05677.approxSol_deriv_rec`
* `Papers.arxiv_2608_05677.contDiff_approxSol`, `Papers.arxiv_2608_05677.periodic_approxSol`,
  `Papers.arxiv_2608_05677.approxSol_even`, `Papers.arxiv_2608_05677.approxSol_odd`
* `Papers.arxiv_2608_05677.approxSol_one_eq`, `Papers.arxiv_2608_05677.approxSol_two_eq`
* `Papers.arxiv_2608_05677.lemma_2_1`, `Papers.arxiv_2608_05677.approxSol_structure_succ`,
  `Papers.arxiv_2608_05677.theorem_0_1`
* `Papers.arxiv_2608_05677.not_literal_u2_const_eq`,
  `Papers.arxiv_2608_05677.not_literal_eq_0_1_u2_eq`

## Source correspondence

* Section 1 and Section 2 (`\label{22.2}`–`\label{th-2.1}`–`\label{th-3.1}`).

## Formalization Notes

* Line 143 and Section 2.2 table line 562 write the constant term of `u₂` as `-√3/18` instead of
  `a_{2,0}/2 = -√3/36`, and `\eqref{0.1}`/`\eqref{3.1}` omit the `1/2` factor on the `n = 0` cosine
  term (`not_literal_u2_const_eq`, `not_literal_eq_0_1_u2_eq`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_05677

open Filter Polynomial Set
open scoped BigOperators ContDiff Real

/-! ### Base profile and forcing -/

/-- Base inviscid profile `u₀(x) = -(2 + cos x)` in Section 1 and Section 2. -/
def approxBase (x : ℝ) : ℝ := -(2 + Real.cos x)

/-- Steady forcing `f(x) = u₀(x) u₀'(x) = (-(2 + cos x)) * sin x` in `\eqref{1.1}`. -/
def approxForcing (x : ℝ) : ℝ := approxBase x * deriv approxBase x

theorem approxBase_def : approxBase = fun x ↦ -(2 + Real.cos x) := rfl

@[simp, grind =]
theorem approxBase_apply (x : ℝ) : approxBase x = -(2 + Real.cos x) := rfl

theorem approxForcing_def : approxForcing = fun x ↦ approxBase x * deriv approxBase x := rfl

@[simp, grind =]
theorem approxForcing_apply (x : ℝ) : approxForcing x = approxBase x * deriv approxBase x := rfl

theorem contDiff_approxBase : ContDiff ℝ ∞ approxBase :=
  (contDiff_const.add Real.contDiff_cos).neg

theorem periodic_approxBase : Function.Periodic approxBase (2 * π) := fun x ↦ by
  simp [approxBase_apply, Real.cos_add_two_pi]

theorem approxBase_even (x : ℝ) : approxBase (-x) = approxBase x := by
  simp [approxBase_apply, Real.cos_neg]

theorem approxBase_neg_pos (x : ℝ) : 0 < -approxBase x := by
  have h : -1 ≤ Real.cos x := Real.neg_one_le_cos x
  rw [approxBase_apply]
  linarith

theorem approxBase_ne_zero (x : ℝ) : approxBase x ≠ 0 := by
  linarith [approxBase_neg_pos x]

theorem hasDerivAt_approxBase (x : ℝ) : HasDerivAt approxBase (Real.sin x) x :=
  ((Real.hasDerivAt_cos x).const_add 2).neg.congr_deriv (by ring)

theorem deriv_approxBase_eq : deriv approxBase = Real.sin :=
  funext fun x ↦ (hasDerivAt_approxBase x).deriv

theorem approxForcing_eq_sin (x : ℝ) :
    approxForcing x = -(2 + Real.cos x) * Real.sin x := by
  rw [approxForcing_apply, approxBase_apply, deriv_approxBase_eq]

theorem contDiff_approxForcing : ContDiff ℝ ∞ approxForcing := by
  have heq : approxForcing = fun x ↦ -(2 + Real.cos x) * Real.sin x :=
    funext approxForcing_eq_sin
  rw [heq]
  exact ((contDiff_const.add Real.contDiff_cos).neg).mul Real.contDiff_sin

theorem periodic_approxForcing : Function.Periodic approxForcing (2 * π) := fun x ↦ by
  rw [approxForcing_eq_sin, approxForcing_eq_sin, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-! ### Recursive definition of `approxSol` -/

/-- Recursive approximate solutions `u_k` satisfying `\eqref{2.2}` with base `u₀ = approxBase`:
`u_k(x) = (u'_{k-1}(x) - (1/2) ∑_{i ∈ Icc 1 (k-1)} u_i(x) u_{k-i}(x)) / u₀(x)`. -/
def approxSol : ℕ → ℝ → ℝ
  | 0 => approxBase
  | k + 1 => fun x ↦
      (deriv (approxSol k) x -
        (1 / 2 : ℝ) * ∑ i ∈ (Finset.Icc 1 k).attach,
          approxSol i.1 x * approxSol (k + 1 - i.1) x) /
      approxBase x
termination_by k => k
decreasing_by
  · exact Nat.lt_succ_self k
  · exact Nat.lt_succ_of_le (Finset.mem_Icc.mp i.2).2
  · have hi1 : 1 ≤ i.1 := (Finset.mem_Icc.mp i.2).1
    omega

theorem approxSol_zero : approxSol 0 = approxBase := by
  simp [approxSol]

@[simp]
theorem approxSol_zero_apply (x : ℝ) : approxSol 0 x = approxBase x := by
  simp [approxSol]

theorem approxSol_succ_apply (k : ℕ) (x : ℝ) :
    approxSol (k + 1) x =
      (deriv (approxSol k) x -
        (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 1 k, approxSol i x * approxSol (k + 1 - i) x) /
      approxBase x := by
  rw [approxSol]
  simp only [Finset.sum_attach (Finset.Icc 1 k) (fun i ↦ approxSol i x * approxSol (k + 1 - i) x)]

theorem approxSol_rec {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    approxBase x * approxSol k x =
      deriv (approxSol (k - 1)) x -
        (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 1 (k - 1), approxSol i x * approxSol (k - i) x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel, approxSol_succ_apply, mul_div_cancel₀ _ (approxBase_ne_zero x)]

theorem approxSol_one_rhs (x : ℝ) :
    approxBase x * approxSol 1 x = Real.sin x := by
  have h := approxSol_rec (k := 1) le_rfl x
  simpa [approxSol_zero, deriv_approxBase_eq] using h

theorem contDiff_approxSol (k : ℕ) : ContDiff ℝ ∞ (approxSol k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | m
    · rw [approxSol_zero]; exact contDiff_approxBase
    · have hnum : ContDiff ℝ ∞ (fun x ↦
          deriv (approxSol m) x -
            (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 1 m, approxSol i x * approxSol (m + 1 - i) x) := by
        have hd : ContDiff ℝ ∞ (deriv (approxSol m)) :=
          (contDiff_infty_iff_deriv.mp (ih m (Nat.lt_succ_self m))).2
        have hsum : ContDiff ℝ ∞ (fun x ↦
            ∑ i ∈ Finset.Icc 1 m, approxSol i x * approxSol (m + 1 - i) x) := by
          refine ContDiff.sum fun i hi ↦ ?_
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
          have him : i ≤ m := (Finset.mem_Icc.mp hi).2
          exact (ih i (by omega)).mul (ih (m + 1 - i) (by omega))
        exact hd.sub (contDiff_const.mul hsum)
      have hden : ContDiff ℝ ∞ approxBase := contDiff_approxBase
      have heq : approxSol (m + 1) =
          (fun x ↦ (deriv (approxSol m) x -
            (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 1 m, approxSol i x * approxSol (m + 1 - i) x) /
            approxBase x) :=
        funext (approxSol_succ_apply m)
      rw [heq]
      exact hnum.div hden approxBase_ne_zero

theorem periodic_approxSol (k : ℕ) : Function.Periodic (approxSol k) (2 * π) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | m
    · rw [approxSol_zero]; exact periodic_approxBase
    · intro x
      rw [approxSol_succ_apply, approxSol_succ_apply]
      have hderiv : deriv (approxSol m) (x + 2 * π) = deriv (approxSol m) x := by
        have hper_m : (fun y ↦ approxSol m (y + 2 * π)) = approxSol m :=
          funext (ih m (Nat.lt_succ_self m))
        simpa [hper_m] using (deriv_comp_add_const (approxSol m) (2 * π) x).symm
      have hbase : approxBase (x + 2 * π) = approxBase x := periodic_approxBase x
      have hsum : (∑ i ∈ Finset.Icc 1 m,
            approxSol i (x + 2 * π) * approxSol (m + 1 - i) (x + 2 * π)) =
          ∑ i ∈ Finset.Icc 1 m, approxSol i x * approxSol (m + 1 - i) x := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have him : i ≤ m := (Finset.mem_Icc.mp hi).2
        rw [ih i (by omega) x, ih (m + 1 - i) (by omega) x]
      rw [hderiv, hbase, hsum]

theorem approxSol_parity (k : ℕ) (x : ℝ) :
    approxSol k (-x) = (-1 : ℝ) ^ k * approxSol k x := by
  induction k using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    rcases k with _ | m
    · rw [approxSol_zero, approxBase_even x, pow_zero, one_mul]
    · rw [approxSol_succ_apply, approxSol_succ_apply, approxBase_even x]
      have hdm : deriv (approxSol m) (-x) = (-1 : ℝ) ^ (m + 1) * deriv (approxSol m) x := by
        have hm_d : Differentiable ℝ (approxSol m) :=
          (contDiff_approxSol m).differentiable (by simp)
        have hcomp : HasDerivAt (fun y ↦ approxSol m (-y)) (-deriv (approxSol m) (-x)) x := by
          refine ((hm_d (-x)).hasDerivAt.comp x ((hasDerivAt_id x).neg)).congr_deriv ?_
          ring
        have hfun : (fun y ↦ approxSol m (-y)) = fun y ↦ (-1 : ℝ) ^ m * approxSol m y :=
          funext (ih m (Nat.lt_succ_self m))
        have hmul : HasDerivAt (fun y ↦ (-1 : ℝ) ^ m * approxSol m y)
            ((-1 : ℝ) ^ m * deriv (approxSol m) x) x :=
          (hm_d x).hasDerivAt.const_mul ((-1 : ℝ) ^ m)
        rw [hfun] at hcomp
        have heq := hmul.unique hcomp
        rw [pow_succ']
        linarith
      have hsum : (∑ i ∈ Finset.Icc 1 m, approxSol i (-x) * approxSol (m + 1 - i) (-x)) =
          (-1 : ℝ) ^ (m + 1) *
            ∑ i ∈ Finset.Icc 1 m, approxSol i x * approxSol (m + 1 - i) x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have him : i ≤ m := (Finset.mem_Icc.mp hi).2
        rw [ih i (by omega) x, ih (m + 1 - i) (by omega) x]
        have hpow : (-1 : ℝ) ^ i * (-1 : ℝ) ^ (m + 1 - i) = (-1 : ℝ) ^ (m + 1) := by
          rw [← pow_add, show i + (m + 1 - i) = m + 1 by omega]
        calc ((-1 : ℝ) ^ i * approxSol i x) * ((-1 : ℝ) ^ (m + 1 - i) * approxSol (m + 1 - i) x)
            = ((-1 : ℝ) ^ i * (-1 : ℝ) ^ (m + 1 - i)) *
                (approxSol i x * approxSol (m + 1 - i) x) := by ring
          _ = (-1 : ℝ) ^ (m + 1) * (approxSol i x * approxSol (m + 1 - i) x) := by rw [hpow]
      rw [hdm, hsum]
      ring

theorem approxSol_even {k : ℕ} (hk : Even k) (x : ℝ) :
    approxSol k (-x) = approxSol k x := by
  rw [approxSol_parity k x, hk.neg_one_pow, one_mul]

theorem approxSol_odd {k : ℕ} (hk : Odd k) (x : ℝ) :
    approxSol k (-x) = -approxSol k x := by
  rw [approxSol_parity k x, hk.neg_one_pow, neg_one_mul]

/-- Differentiated recurrence `\eqref{22.2}` for `k ≥ 1`:
`∑ i ∈ range (k + 1), approxSol i x * deriv (approxSol (k - i)) x =
deriv (deriv (approxSol (k - 1))) x`. -/
theorem approxSol_deriv_rec {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    ∑ i ∈ Finset.range (k + 1), approxSol i x * deriv (approxSol (k - i)) x =
      deriv (deriv (approxSol (k - 1))) x := by
  have hd : ∀ n : ℕ, Differentiable ℝ (approxSol n) := fun n ↦
    (contDiff_approxSol n).differentiable (by simp)
  have hdd : Differentiable ℝ (deriv (approxSol (k - 1))) :=
    (contDiff_infty_iff_deriv.mp (contDiff_approxSol (k - 1))).2.differentiable (by simp)
  have hrec_fun : (fun y ↦ approxSol 0 y * approxSol k y) =
      fun y ↦ deriv (approxSol (k - 1)) y -
        (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 1 (k - 1), approxSol i y * approxSol (k - i) y :=
    funext fun y ↦ by rw [approxSol_zero_apply]; exact approxSol_rec hk y
  have hlhs_d : HasDerivAt (fun y ↦ approxSol 0 y * approxSol k y)
      (deriv (approxSol 0) x * approxSol k x + approxSol 0 x * deriv (approxSol k) x) x :=
    ((hd 0 x).hasDerivAt).mul ((hd k x).hasDerivAt)
  have hrhs_d : HasDerivAt (fun y ↦ deriv (approxSol (k - 1)) y -
      (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 1 (k - 1), approxSol i y * approxSol (k - i) y)
      (deriv (deriv (approxSol (k - 1))) x -
        (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 1 (k - 1),
          (deriv (approxSol i) x * approxSol (k - i) x +
            approxSol i x * deriv (approxSol (k - i)) x)) x := by
    refine (hdd x).hasDerivAt.sub ?_
    refine HasDerivAt.const_mul (1 / 2 : ℝ) ?_
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    exact ((hd i x).hasDerivAt).mul ((hd (k - i) x).hasDerivAt)
  rw [hrec_fun] at hlhs_d
  have heq := hlhs_d.unique hrhs_d
  have hsum_symm : (∑ i ∈ Finset.Icc 1 (k - 1),
        deriv (approxSol i) x * approxSol (k - i) x) =
      ∑ i ∈ Finset.Icc 1 (k - 1), approxSol i x * deriv (approxSol (k - i)) x := by
    refine Finset.sum_bij (fun i _ ↦ k - i) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
      (fun j hj ↦ ?_) (fun i hi ↦ ?_)
    · rw [Finset.mem_Icc] at hi ⊢; omega
    · rw [Finset.mem_Icc] at hi₁ hi₂; omega
    · rw [Finset.mem_Icc] at hj
      refine ⟨k - j, Finset.mem_Icc.mpr (by omega), by omega⟩
    · rw [Finset.mem_Icc] at hi
      rw [show k - (k - i) = i by omega, mul_comm]
  rw [Finset.sum_add_distrib, hsum_symm] at heq
  have hsplit : (∑ i ∈ Finset.range (k + 1), approxSol i x * deriv (approxSol (k - i)) x) =
      approxSol 0 x * deriv (approxSol k) x + approxSol k x * deriv (approxSol 0) x +
        ∑ i ∈ Finset.Icc 1 (k - 1), approxSol i x * deriv (approxSol (k - i)) x := by
    rw [Finset.sum_range_succ, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hk]
    have hIco : Finset.Ico 1 k = Finset.Icc 1 (k - 1) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hIco, Nat.sub_zero, Nat.sub_self]
    ring
  rw [hsplit]
  linarith

/-! ### Fourier series linear operations and `Theorem 0-1` / `Theorem 3.1` -/

private lemma cosFourierSeries_add_gen {t : ℝ} (ht : |t| < 1) (c₀ d₀ : ℝ)
    (P Q : Polynomial ℝ) (x : ℝ) :
    cosFourierSeries t c₀ P x + cosFourierSeries t d₀ Q x =
      cosFourierSeries t (c₀ + d₀) (P + Q) x := by
  have hs1 := summable_cos_term ht P x
  have hs2 := summable_cos_term ht Q x
  simp only [cosFourierSeries_apply]
  have hts : (∑' n : ℕ, t ^ (n + 1) * P.eval ((n + 1 : ℕ) : ℝ) *
        Real.cos (((n + 1 : ℕ) : ℝ) * x)) +
      (∑' n : ℕ, t ^ (n + 1) * Q.eval ((n + 1 : ℕ) : ℝ) *
        Real.cos (((n + 1 : ℕ) : ℝ) * x)) =
      ∑' n : ℕ, t ^ (n + 1) * (P + Q).eval ((n + 1 : ℕ) : ℝ) *
        Real.cos (((n + 1 : ℕ) : ℝ) * x) := by
    rw [← hs1.tsum_add hs2]
    refine tsum_congr fun n ↦ ?_
    simp only [Polynomial.eval_add]
    ring
  linarith

private lemma cosFourierSeries_smul_gen {t : ℝ} (ht : |t| < 1) (a c₀ : ℝ)
    (P : Polynomial ℝ) (x : ℝ) :
    a * cosFourierSeries t c₀ P x = cosFourierSeries t (a * c₀) (a • P) x := by
  have hs := summable_cos_term ht P x
  simp only [cosFourierSeries_apply]
  rw [mul_add, ← hs.tsum_mul_left]
  have hts : (∑' n : ℕ, a * (t ^ (n + 1) * P.eval ((n + 1 : ℕ) : ℝ) *
        Real.cos (((n + 1 : ℕ) : ℝ) * x))) =
      ∑' n : ℕ, t ^ (n + 1) * (a • P).eval ((n + 1 : ℕ) : ℝ) *
        Real.cos (((n + 1 : ℕ) : ℝ) * x) := by
    refine tsum_congr fun n ↦ ?_
    simp only [Polynomial.eval_smul, smul_eq_mul]
    ring
  rw [hts]
  ring

private lemma sinFourierSeries_add_gen {t : ℝ} (ht : |t| < 1)
    (P Q : Polynomial ℝ) (x : ℝ) :
    sinFourierSeries t P x + sinFourierSeries t Q x =
      sinFourierSeries t (P + Q) x := by
  have hs1 := summable_sin_term ht P x
  have hs2 := summable_sin_term ht Q x
  simp only [sinFourierSeries_apply]
  rw [← hs1.tsum_add hs2]
  refine tsum_congr fun n ↦ ?_
  simp only [Polynomial.eval_add]
  ring

private lemma sinFourierSeries_smul_gen {t : ℝ} (ht : |t| < 1) (a : ℝ)
    (P : Polynomial ℝ) (x : ℝ) :
    a * sinFourierSeries t P x = sinFourierSeries t (a • P) x := by
  have hs := summable_sin_term ht P x
  simp only [sinFourierSeries_apply, ← hs.tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp only [Polynomial.eval_smul, smul_eq_mul]
  ring

private lemma sum_cosFourierSeries {ι : Type*} (s : Finset ι) {t : ℝ} (ht : |t| < 1)
    (c : ι → ℝ) (P : ι → Polynomial ℝ) (x : ℝ) :
    (∑ i ∈ s, cosFourierSeries t (c i) (P i) x) =
      cosFourierSeries t (∑ i ∈ s, c i) (∑ i ∈ s, P i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cosFourierSeries_apply]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ih,
      cosFourierSeries_add_gen ht]

private lemma sum_sinFourierSeries {ι : Type*} (s : Finset ι) {t : ℝ} (ht : |t| < 1)
    (P : ι → Polynomial ℝ) (x : ℝ) :
    (∑ i ∈ s, sinFourierSeries t (P i) x) = sinFourierSeries t (∑ i ∈ s, P i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sinFourierSeries_apply]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, sinFourierSeries_add_gen ht]

/-- Inductive Fourier-series invariant matching Section 2 (`\eqref{0.1}` / `\eqref{3.1}`, with
the normalized `c_{k,0} / 2` constant term for even `k ≥ 2`): for every `k ≥ 1`, `u_k` equals a
`cosFourierSeries` (even `k`) or `sinFourierSeries` (odd `k`) with decay factor `tRoot = -2 + √3`
and polynomial weight `P` of degree `≤ 2 * k - 2` (and constant weight `P(0)` when `k` is even). -/
def HasFourierForm (k : ℕ) (u : ℝ → ℝ) : Prop :=
  1 ≤ k ∧
    if Even k then
      ∃ P : Polynomial ℝ, P.natDegree ≤ 2 * k - 2 ∧
        u = cosFourierSeries tRoot (P.eval 0) P
    else
      ∃ P : Polynomial ℝ, P.natDegree ≤ 2 * k - 2 ∧
        u = sinFourierSeries tRoot P

/-- Canonical `u₁` polynomial `C 2` (`b_{1,n} = 2 t^n`). -/
def approxPoly1 : Polynomial ℝ := Polynomial.C 2

/-- Constant coefficient `a_{2,0} = -√3 / 18` of `u₂`
(so the constant term of `u₂` is `-√3 / 36`). -/
def approxConst2 : ℝ := -Real.sqrt 3 / 18

/-- Canonical `u₂` polynomial `-(√3/2 X² + 1/3 X + √3/18)`. -/
def approxPoly2 : Polynomial ℝ :=
  -(Polynomial.C (Real.sqrt 3 / 2) * Polynomial.X ^ 2 +
      Polynomial.C (1 / 3 : ℝ) * Polynomial.X + Polynomial.C (Real.sqrt 3 / 18))

private lemma tridiag_sin_eval {b : ℕ → ℝ} (hsum : Summable fun n ↦ |b (n + 1)|)
    (hrec : ∀ n : ℕ, -2 * b (n + 1) - (if n = 0 then (0 : ℝ) else b n) / 2 - b (n + 2) / 2 =
      if n = 0 then 1 else 0) (x : ℝ) :
    -(2 + Real.cos x) * (∑' n : ℕ, b (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * x)) =
      Real.sin x := by
  have hs : Summable fun n : ℕ ↦ b (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * x) :=
    .of_norm_bounded hsum fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have hp : Summable fun n : ℕ ↦ (b (n + 1) / 2) * Real.sin (((n + 2 : ℕ) : ℝ) * x) :=
    .of_norm_bounded (hsum.mul_left (1 / 2)) fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact (mul_le_of_le_one_right (div_nonneg (abs_nonneg _) (by norm_num))
        (Real.abs_sin_le_one _)).trans_eq (by ring)
  have hm : Summable fun n : ℕ ↦ (b (n + 1) / 2) * Real.sin ((n : ℝ) * x) :=
    .of_norm_bounded (hsum.mul_left (1 / 2)) fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact (mul_le_of_le_one_right (div_nonneg (abs_nonneg _) (by norm_num))
        (Real.abs_sin_le_one _)).trans_eq (by ring)
  have hprod : Real.cos x * (∑' n : ℕ, b (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * x)) =
      (∑' n : ℕ, (b (n + 1) / 2) * Real.sin (((n + 2 : ℕ) : ℝ) * x)) +
        ∑' n : ℕ, (b (n + 1) / 2) * Real.sin ((n : ℝ) * x) := by
    rw [← hs.tsum_mul_left, ← hp.tsum_add hm]
    refine tsum_congr fun n ↦ ?_
    have h1 : ((n + 2 : ℕ) : ℝ) * x = ((n + 1 : ℕ) : ℝ) * x + x := by push_cast; ring
    have h2 : (n : ℝ) * x = ((n + 1 : ℕ) : ℝ) * x - x := by push_cast; ring
    have hid : Real.cos x * Real.sin (((n + 1 : ℕ) : ℝ) * x) =
        (Real.sin (((n + 2 : ℕ) : ℝ) * x) + Real.sin ((n : ℝ) * x)) / 2 := by
      rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
    rw [mul_left_comm, hid]; ring
  have hs_p : Summable fun m : ℕ ↦
      ((if m = 0 then (0 : ℝ) else b m) / 2) * Real.sin (((m + 1 : ℕ) : ℝ) * x) := by
    rw [← summable_nat_add_iff 1]
    refine hp.congr fun n ↦ ?_
    simp [show ((n + 1 + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) by push_cast; ring]
  have hp_sh : (∑' n : ℕ, (b (n + 1) / 2) * Real.sin (((n + 2 : ℕ) : ℝ) * x)) =
      ∑' m : ℕ, ((if m = 0 then (0 : ℝ) else b m) / 2) * Real.sin (((m + 1 : ℕ) : ℝ) * x) := by
    rw [hs_p.tsum_eq_zero_add]
    simp [show ∀ n : ℕ, ((n + 1 + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) from fun n ↦ by push_cast; ring]
  have hm_sh : (∑' n : ℕ, (b (n + 1) / 2) * Real.sin ((n : ℝ) * x)) =
      ∑' m : ℕ, (b (m + 2) / 2) * Real.sin (((m + 1 : ℕ) : ℝ) * x) := by
    rw [hm.tsum_eq_zero_add]; simp
  have hs_m : Summable fun m : ℕ ↦ (b (m + 2) / 2) * Real.sin (((m + 1 : ℕ) : ℝ) * x) :=
    (summable_nat_add_iff 1).mpr hm
  have hs_two : Summable fun m : ℕ ↦ (-2 * b (m + 1)) * Real.sin (((m + 1 : ℕ) : ℝ) * x) :=
    (hs.mul_left (-2)).congr fun m ↦ by ring
  calc -(2 + Real.cos x) * (∑' n : ℕ, b (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * x))
      = (∑' m : ℕ, (-2 * b (m + 1)) * Real.sin (((m + 1 : ℕ) : ℝ) * x)) -
          ((∑' m : ℕ, ((if m = 0 then (0 : ℝ) else b m) / 2) *
              Real.sin (((m + 1 : ℕ) : ℝ) * x)) +
            ∑' m : ℕ, (b (m + 2) / 2) * Real.sin (((m + 1 : ℕ) : ℝ) * x)) := by
          rw [show -(2 + Real.cos x) * (∑' n : ℕ, b (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * x)) =
            (-2) * (∑' n : ℕ, b (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * x)) -
              Real.cos x * (∑' n : ℕ, b (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * x)) by ring]
          rw [hprod, hp_sh, hm_sh, ← hs.tsum_mul_left]
          congr 1
          exact tsum_congr fun m ↦ by ring
    _ = ∑' m : ℕ, (-2 * b (m + 1) - (if m = 0 then (0 : ℝ) else b m) / 2 - b (m + 2) / 2) *
          Real.sin (((m + 1 : ℕ) : ℝ) * x) := by
          rw [← hs_p.tsum_add hs_m, ← hs_two.tsum_sub (hs_p.add hs_m)]
          refine tsum_congr fun m ↦ by ring
    _ = ∑' m : ℕ, (if m = 0 then (1 : ℝ) else 0) * Real.sin (((m + 1 : ℕ) : ℝ) * x) := by
          refine tsum_congr fun m ↦ by rw [hrec m]
    _ = Real.sin x := by
          rw [tsum_eq_single (0 : ℕ) (fun m hm ↦ by simp [hm])]
          simp

private lemma tridiag_cos_eval {a rhs : ℕ → ℝ} (hsum : Summable fun n ↦ |a (n + 1)|)
    (h0 : -a 0 - a 1 / 2 = rhs 0)
    (hrec : ∀ n : ℕ, -2 * a (n + 1) - (a n + a (n + 2)) / 2 = rhs (n + 1)) (x : ℝ) :
    -(2 + Real.cos x) *
        (a 0 / 2 + ∑' n : ℕ, a (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x)) =
      rhs 0 + ∑' n : ℕ, rhs (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x) := by
  have hs : Summable fun n : ℕ ↦ a (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x) :=
    .of_norm_bounded hsum fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hp : Summable fun n : ℕ ↦ (a (n + 1) / 2) * Real.cos (((n + 2 : ℕ) : ℝ) * x) :=
    .of_norm_bounded (hsum.mul_left (1 / 2)) fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact (mul_le_of_le_one_right (div_nonneg (abs_nonneg _) (by norm_num))
        (Real.abs_cos_le_one _)).trans_eq (by ring)
  have hm : Summable fun n : ℕ ↦ (a (n + 1) / 2) * Real.cos ((n : ℝ) * x) :=
    .of_norm_bounded (hsum.mul_left (1 / 2)) fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact (mul_le_of_le_one_right (div_nonneg (abs_nonneg _) (by norm_num))
        (Real.abs_cos_le_one _)).trans_eq (by ring)
  have hprod : Real.cos x * (∑' n : ℕ, a (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x)) =
      (∑' n : ℕ, (a (n + 1) / 2) * Real.cos (((n + 2 : ℕ) : ℝ) * x)) +
        ∑' n : ℕ, (a (n + 1) / 2) * Real.cos ((n : ℝ) * x) := by
    rw [← hs.tsum_mul_left, ← hp.tsum_add hm]
    refine tsum_congr fun n ↦ ?_
    have h1 : ((n + 2 : ℕ) : ℝ) * x = ((n + 1 : ℕ) : ℝ) * x + x := by push_cast; ring
    have h2 : (n : ℝ) * x = ((n + 1 : ℕ) : ℝ) * x - x := by push_cast; ring
    have hid : Real.cos x * Real.cos (((n + 1 : ℕ) : ℝ) * x) =
        (Real.cos (((n + 2 : ℕ) : ℝ) * x) + Real.cos ((n : ℝ) * x)) / 2 := by
      rw [h1, h2, Real.cos_add, Real.cos_sub]; ring
    rw [mul_left_comm, hid]; ring
  have hs_p : Summable fun m : ℕ ↦
      (if m = 0 then (0 : ℝ) else a m / 2) * Real.cos (((m + 1 : ℕ) : ℝ) * x) := by
    rw [← summable_nat_add_iff 1]
    refine hp.congr fun n ↦ ?_
    have hcast : ((n + 1 + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hcast]
  have hp_sh : (∑' n : ℕ, (a (n + 1) / 2) * Real.cos (((n + 2 : ℕ) : ℝ) * x)) =
      ∑' m : ℕ, (if m = 0 then (0 : ℝ) else a m / 2) * Real.cos (((m + 1 : ℕ) : ℝ) * x) := by
    rw [hs_p.tsum_eq_zero_add]
    simp [show ∀ n : ℕ, ((n + 1 + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) from fun n ↦ by push_cast; ring]
  have hm_sh : (∑' n : ℕ, (a (n + 1) / 2) * Real.cos ((n : ℝ) * x)) =
      a 1 / 2 + ∑' m : ℕ, (a (m + 2) / 2) * Real.cos (((m + 1 : ℕ) : ℝ) * x) := by
    rw [hm.tsum_eq_zero_add]; simp
  have hs_m : Summable fun m : ℕ ↦ (a (m + 2) / 2) * Real.cos (((m + 1 : ℕ) : ℝ) * x) :=
    (summable_nat_add_iff 1).mpr hm
  have hs_two : Summable fun m : ℕ ↦ (-2 * a (m + 1)) * Real.cos (((m + 1 : ℕ) : ℝ) * x) :=
    (hs.mul_left (-2)).congr fun m ↦ by ring
  have ha0_s : Summable fun m : ℕ ↦
      (if m = 0 then a 0 / 2 else 0) * Real.cos (((m + 1 : ℕ) : ℝ) * x) :=
    summable_of_ne_finset_zero (s := {0}) fun m hm' ↦ by
      have hm0 : m ≠ 0 := by simpa using hm'
      simp [hm0]
  have ha0_tsum :
      (∑' m : ℕ, (if m = 0 then a 0 / 2 else 0) * Real.cos (((m + 1 : ℕ) : ℝ) * x)) =
        (a 0 / 2) * Real.cos x := by
    rw [tsum_eq_single (0 : ℕ) (fun m hm' ↦ by simp [hm'])]
    simp
  calc -(2 + Real.cos x) *
        (a 0 / 2 + ∑' n : ℕ, a (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x))
      = -a 0 - (a 0 / 2) * Real.cos x +
          (-2) * (∑' n : ℕ, a (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x)) -
          Real.cos x * (∑' n : ℕ, a (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x)) := by ring
    _ = -a 0 - (a 0 / 2) * Real.cos x +
          (∑' m : ℕ, (-2 * a (m + 1)) * Real.cos (((m + 1 : ℕ) : ℝ) * x)) -
          ((∑' m : ℕ, (if m = 0 then (0 : ℝ) else a m / 2) *
              Real.cos (((m + 1 : ℕ) : ℝ) * x)) +
            (a 1 / 2 + ∑' m : ℕ, (a (m + 2) / 2) * Real.cos (((m + 1 : ℕ) : ℝ) * x))) := by
          rw [hprod, hp_sh, hm_sh, ← hs.tsum_mul_left]
          congr 1; congr 1
          exact tsum_congr fun m ↦ by ring
    _ = (-a 0 - a 1 / 2) +
          ((∑' m : ℕ, (-2 * a (m + 1)) * Real.cos (((m + 1 : ℕ) : ℝ) * x)) -
            (∑' m : ℕ, (if m = 0 then a 0 / 2 else 0) * Real.cos (((m + 1 : ℕ) : ℝ) * x)) -
            (∑' m : ℕ, (if m = 0 then (0 : ℝ) else a m / 2) *
              Real.cos (((m + 1 : ℕ) : ℝ) * x)) -
            (∑' m : ℕ, (a (m + 2) / 2) * Real.cos (((m + 1 : ℕ) : ℝ) * x))) := by
          rw [← ha0_tsum]; ring
    _ = rhs 0 + ∑' m : ℕ, rhs (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * x) := by
          rw [h0, ← hs_two.tsum_sub ha0_s, ← (hs_two.sub ha0_s).tsum_sub hs_p,
            ← ((hs_two.sub ha0_s).sub hs_p).tsum_sub hs_m]
          congr 1
          refine tsum_congr fun m ↦ ?_
          rcases eq_or_ne m 0 with rfl | hm'
          · have hm0 := hrec 0
            simp only [↓reduceIte]
            calc (-2 * a (0 + 1)) * Real.cos (((0 + 1 : ℕ) : ℝ) * x) -
                  (a 0 / 2) * Real.cos (((0 + 1 : ℕ) : ℝ) * x) -
                  0 * Real.cos (((0 + 1 : ℕ) : ℝ) * x) -
                  (a (0 + 2) / 2) * Real.cos (((0 + 1 : ℕ) : ℝ) * x)
                = (-2 * a (0 + 1) - (a 0 + a (0 + 2)) / 2) *
                    Real.cos (((0 + 1 : ℕ) : ℝ) * x) := by ring
              _ = rhs 1 * Real.cos (((0 + 1 : ℕ) : ℝ) * x) := by rw [hm0]
          · have hmm := hrec m
            simp only [hm', ↓reduceIte]
            calc (-2 * a (m + 1)) * Real.cos (((m + 1 : ℕ) : ℝ) * x) -
                  0 * Real.cos (((m + 1 : ℕ) : ℝ) * x) -
                  (a m / 2) * Real.cos (((m + 1 : ℕ) : ℝ) * x) -
                  (a (m + 2) / 2) * Real.cos (((m + 1 : ℕ) : ℝ) * x)
                = (-2 * a (m + 1) - (a m + a (m + 2)) / 2) *
                    Real.cos (((m + 1 : ℕ) : ℝ) * x) := by ring
              _ = rhs (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * x) := by rw [hmm]

/-- Closed-form Fourier expansion of `u₁` (`\eqref{2.3}`–`\eqref{2.6}`):
`u₁(x) = ∑' n, 2 * (-2 + √3)^(n+1) * sin ((n+1) x)`. -/
theorem approxSol_one_eq : approxSol 1 = sinFourierSeries tRoot approxPoly1 := by
  ext x
  have h1 := approxSol_one_rhs x
  have hs : Summable fun n : ℕ ↦
      |tRoot ^ (n + 1) * approxPoly1.eval ((n + 1 : ℕ) : ℝ)| :=
    summable_cosFourierSeries_coeff tRoot_abs_lt_one approxPoly1
  have hb : ∀ n : ℕ, tRoot ^ (n + 1) * approxPoly1.eval ((n + 1 : ℕ) : ℝ) =
      2 * tRoot ^ (n + 1) := fun n ↦ by
    simp [approxPoly1]; ring
  have hs' : Summable fun n : ℕ ↦ |(fun k ↦ 2 * tRoot ^ k) (n + 1)| :=
    hs.congr fun n ↦ by simp only [hb]
  have hrec : ∀ n : ℕ, -2 * (2 * tRoot ^ (n + 1)) -
      (if n = 0 then (0 : ℝ) else 2 * tRoot ^ n) / 2 - (2 * tRoot ^ (n + 2)) / 2 =
      if n = 0 then 1 else 0 := fun n ↦ by
    have ht := tRoot_sq_add_four_mul_add_one
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [↓reduceIte]
      nlinarith [ht]
    · simp only [hn, ↓reduceIte]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_iff_ne_zero.mpr hn)
      have h1' : m + 1 + 1 = m + 2 := rfl
      have h2' : m + 1 + 2 = m + 3 := rfl
      rw [h1', h2', show m + 2 = m + 1 + 1 by omega, show m + 3 = m + 1 + 2 by omega]
      rw [pow_succ _ (m + 1), pow_add _ (m + 1) 2]
      calc -2 * (2 * (tRoot ^ (m + 1) * tRoot)) - 2 * tRoot ^ (m + 1) / 2 -
            2 * (tRoot ^ (m + 1) * tRoot ^ 2) / 2
          = -tRoot ^ (m + 1) * (tRoot ^ 2 + 4 * tRoot + 1) := by ring
        _ = 0 := by rw [ht, mul_zero]
  have hsol : approxBase x * sinFourierSeries tRoot approxPoly1 x = Real.sin x := by
    rw [approxBase_apply, sinFourierSeries_apply]
    simpa only [hb] using tridiag_sin_eval (b := fun k ↦ 2 * tRoot ^ k) hs' hrec x
  exact mul_left_cancel₀ (approxBase_ne_zero x) (h1.trans hsol.symm)

theorem hasFourierForm_one : HasFourierForm 1 (approxSol 1) := by
  refine ⟨le_rfl, ?_⟩
  simp only [Nat.not_even_one, ↓reduceIte]
  exact ⟨approxPoly1, by simp [approxPoly1], approxSol_one_eq⟩

private lemma hasFourierForm_even_elim {k : ℕ} {u : ℝ → ℝ} (hk : Even k)
    (h : HasFourierForm k u) :
    1 ≤ k ∧ ∃ P : Polynomial ℝ, P.natDegree ≤ 2 * k - 2 ∧
      u = cosFourierSeries tRoot (P.eval 0) P :=
  ⟨h.1, by simpa [hk] using h.2⟩

private lemma hasFourierForm_odd_elim {k : ℕ} {u : ℝ → ℝ} (hk : ¬ Even k)
    (h : HasFourierForm k u) :
    1 ≤ k ∧ ∃ P : Polynomial ℝ, P.natDegree ≤ 2 * k - 2 ∧
      u = sinFourierSeries tRoot P :=
  ⟨h.1, by simpa [hk] using h.2⟩

private lemma mul_hasFourierForm_even_even {k₁ k₂ : ℕ} {u₁ u₂ : ℝ → ℝ}
    (hk₁ : Even k₁) (hk₂ : Even k₂)
    (h₁ : HasFourierForm k₁ u₁) (h₂ : HasFourierForm k₂ u₂) :
    ∃ r₀ : ℝ, ∃ R : Polynomial ℝ,
      R.natDegree ≤ 2 * (k₁ + k₂) - 3 ∧
      ∀ x : ℝ, u₁ x * u₂ x = cosFourierSeries tRoot r₀ R x := by
  obtain ⟨hk₁1, P, hP_deg, rfl⟩ := hasFourierForm_even_elim hk₁ h₁
  obtain ⟨hk₂1, Q, hQ_deg, rfl⟩ := hasFourierForm_even_elim hk₂ h₂
  obtain ⟨r₀, R, hR_deg, hprod⟩ :=
    cosFourierSeries_mul_cosFourierSeries tRoot_abs_lt_one (P.eval 0) (Q.eval 0) P Q
  exact ⟨r₀, R, by omega, hprod⟩

private lemma mul_hasFourierForm_odd_odd {k₁ k₂ : ℕ} {u₁ u₂ : ℝ → ℝ}
    (hk₁ : ¬ Even k₁) (hk₂ : ¬ Even k₂)
    (h₁ : HasFourierForm k₁ u₁) (h₂ : HasFourierForm k₂ u₂) :
    ∃ r₀ : ℝ, ∃ R : Polynomial ℝ,
      R.natDegree ≤ 2 * (k₁ + k₂) - 3 ∧
      ∀ x : ℝ, u₁ x * u₂ x = cosFourierSeries tRoot r₀ R x := by
  obtain ⟨hk₁1, P, hP_deg, rfl⟩ := hasFourierForm_odd_elim hk₁ h₁
  obtain ⟨hk₂1, Q, hQ_deg, rfl⟩ := hasFourierForm_odd_elim hk₂ h₂
  obtain ⟨r₀, R, hR_deg, hprod⟩ := sinFourierSeries_mul_sinFourierSeries tRoot_abs_lt_one P Q
  exact ⟨r₀, R, by omega, hprod⟩

private lemma mul_hasFourierForm_odd_even {k₁ k₂ : ℕ} {u₁ u₂ : ℝ → ℝ}
    (hk₁ : ¬ Even k₁) (hk₂ : Even k₂)
    (h₁ : HasFourierForm k₁ u₁) (h₂ : HasFourierForm k₂ u₂) :
    ∃ R : Polynomial ℝ,
      R.natDegree ≤ 2 * (k₁ + k₂) - 3 ∧
      ∀ x : ℝ, u₁ x * u₂ x = sinFourierSeries tRoot R x := by
  obtain ⟨hk₁1, P, hP_deg, rfl⟩ := hasFourierForm_odd_elim hk₁ h₁
  obtain ⟨hk₂1, Q, hQ_deg, rfl⟩ := hasFourierForm_even_elim hk₂ h₂
  obtain ⟨R, hR_deg, hprod⟩ :=
    sinFourierSeries_mul_cosFourierSeries tRoot_abs_lt_one P Q (Q.eval 0)
  exact ⟨R, by omega, hprod⟩

/-- **`Lemma 2.1`:** for every positive integer `k ≥ 1`, the power sum
`∑ i ∈ Icc 1 n, (i : ℝ) ^ k` equals a degree-`(k + 1)` polynomial in `n`
(`∑ j ∈ range (k + 2), C_j * n ^ j`). -/
theorem lemma_2_1 {k : ℕ} (hk : 1 ≤ k) :
    ∃ P : Polynomial ℝ,
      P.natDegree = k + 1 ∧
      (∀ n : ℕ, (∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ k) = P.eval (n : ℝ)) ∧
      (∀ n : ℕ, (∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ k) =
        ∑ j ∈ Finset.range (k + 2), P.coeff j * (n : ℝ) ^ j) := by
  refine ⟨powIccPoly k, powIccPoly_natDegree k, fun n ↦ (powIccPoly_eval hk n).symm, fun n ↦ ?_⟩
  rw [← powIccPoly_eval hk n, Polynomial.eval_eq_sum_range, powIccPoly_natDegree k]

/-- Helper: inductive step for `Theorem 0-1` / `Theorem 3.1`:
if `u_k` satisfies `HasFourierForm k u_k` for all `1 ≤ k ≤ m - 1` (`m ≥ 2`), then
`u_m` satisfies `HasFourierForm m u_m`. -/
theorem approxSol_structure_succ {m : ℕ} (hm : 2 ≤ m)
    (ih : ∀ k : ℕ, 1 ≤ k → k ≤ m - 1 → HasFourierForm k (approxSol k)) :
    HasFourierForm m (approxSol m) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
  have hp1 : 1 ≤ p := by omega
  by_cases hm_even : Even (p + 1)
  · have hp_odd : ¬ Even p := fun h ↦ by
      rw [Nat.even_add_one] at hm_even
      exact hm_even h
    have hprev := ih p hp1 le_rfl
    have hprev_f := hprev.2
    simp only [hp_odd, ↓reduceIte] at hprev_f
    obtain ⟨Pm, hPm_deg, hPm_eq⟩ := hprev_f
    have hderiv : deriv (approxSol p) = cosFourierSeries tRoot 0 (Polynomial.X * Pm) := by
      rw [hPm_eq, deriv_sinFourierSeries tRoot_abs_lt_one Pm]
    have hderiv_deg : (Polynomial.X * Pm).natDegree ≤ 2 * (p + 1) - 3 := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_X]
      omega
    have hterm : ∀ i : ℕ, ∃ (s₀ : ℝ) (S : Polynomial ℝ),
        i ∈ Finset.Icc 1 p →
          S.natDegree ≤ 2 * (p + 1) - 3 ∧
          ∀ x : ℝ, approxSol i x * approxSol (p + 1 - i) x = cosFourierSeries tRoot s₀ S x := by
      intro i
      by_cases hi : i ∈ Finset.Icc 1 p
      · have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have hip : i ≤ p := (Finset.mem_Icc.mp hi).2
        have hj1 : 1 ≤ p + 1 - i := by omega
        have hjp : p + 1 - i ≤ p := by omega
        have hFi := ih i hi1 hip
        have hFj := ih (p + 1 - i) hj1 hjp
        by_cases hie : Even i
        · have hje : Even (p + 1 - i) := by
            rcases hm_even with ⟨a, ha⟩
            rcases hie with ⟨b, hb⟩
            exact ⟨a - b, by omega⟩
          obtain ⟨r₀, R, hR_deg, hR_eq⟩ := mul_hasFourierForm_even_even hie hje hFi hFj
          exact ⟨r₀, R, fun _ ↦ ⟨by omega, hR_eq⟩⟩
        · have hjo : ¬ Even (p + 1 - i) := by
            intro hje
            rcases hm_even with ⟨a, ha⟩
            rcases hje with ⟨b, hb⟩
            exact hie ⟨a - b, by omega⟩
          obtain ⟨r₀, R, hR_deg, hR_eq⟩ := mul_hasFourierForm_odd_odd hie hjo hFi hFj
          exact ⟨r₀, R, fun _ ↦ ⟨by omega, hR_eq⟩⟩
      · exact ⟨0, 0, fun hbad ↦ False.elim (hi hbad)⟩
    choose s₀ S hS using hterm
    let s₀_sum : ℝ := ∑ i ∈ Finset.Icc 1 p, s₀ i
    let S_sum : Polynomial ℝ := ∑ i ∈ Finset.Icc 1 p, S i
    have hS_deg : S_sum.natDegree ≤ 2 * (p + 1) - 3 :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ (hS i hi).1
    let D : Polynomial ℝ := Polynomial.X * Pm + (-(1 / 2 : ℝ)) • S_sum
    let R₀ : ℝ := (-(1 / 2 : ℝ) * s₀_sum) / 2
    have hD_deg : D.natDegree ≤ 2 * (p + 1) - 3 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le hderiv_deg ?_)
      exact (Polynomial.natDegree_smul_le _ _).trans hS_deg
    obtain ⟨P, hP_deg, hP_sol⟩ := solve_tridiag_cosFourierSeries R₀ D
    refine ⟨le_add_self, ?_⟩
    simp only [hm_even, ↓reduceIte]
    refine ⟨P, by omega, funext fun x ↦ ?_⟩
    have hconv : (∑ i ∈ Finset.Icc 1 p, approxSol i x * approxSol (p + 1 - i) x) =
        cosFourierSeries tRoot s₀_sum S_sum x := by
      rw [← sum_cosFourierSeries (Finset.Icc 1 p) tRoot_abs_lt_one s₀ S x]
      exact Finset.sum_congr rfl fun i hi ↦ (hS i hi).2 x
    have hrhs : deriv (approxSol p) x -
        (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 1 p, approxSol i x * approxSol (p + 1 - i) x =
        cosFourierSeries tRoot (2 * R₀) D x := by
      rw [hderiv, hconv, sub_eq_add_neg, ← neg_mul,
        cosFourierSeries_smul_gen tRoot_abs_lt_one (-(1 / 2 : ℝ)) s₀_sum S_sum x,
        cosFourierSeries_add_gen tRoot_abs_lt_one 0 (-(1 / 2 : ℝ) * s₀_sum)
          (Polynomial.X * Pm) ((-(1 / 2 : ℝ)) • S_sum) x]
      have hc : (0 : ℝ) + -(1 / 2 : ℝ) * s₀_sum = 2 * R₀ := by dsimp [R₀]; ring
      rw [hc]
    have heq : approxBase x * approxSol (p + 1) x =
        approxBase x * cosFourierSeries tRoot (P.eval 0) P x := by
      rw [approxSol_rec (k := p + 1) (by omega) x, Nat.add_sub_cancel]
      have hsol := hP_sol x
      rw [← approxBase_apply] at hsol
      exact hrhs.trans hsol.symm
    exact mul_left_cancel₀ (approxBase_ne_zero x) heq
  · have hp_even : Even p := by
      rw [Nat.even_add_one] at hm_even
      simpa using hm_even
    have hprev := ih p hp1 le_rfl
    have hprev_f := hprev.2
    simp only [hp_even, ↓reduceIte] at hprev_f
    obtain ⟨Pm, hPm_deg, hPm_eq⟩ := hprev_f
    have hderiv : deriv (approxSol p) = sinFourierSeries tRoot (-Polynomial.X * Pm) := by
      rw [hPm_eq, deriv_cosFourierSeries tRoot_abs_lt_one (Pm.eval 0) Pm]
    have hderiv_deg : (-Polynomial.X * Pm).natDegree ≤ 2 * (p + 1) - 3 := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_neg, Polynomial.natDegree_X]
      omega
    have hterm : ∀ i : ℕ, ∃ S : Polynomial ℝ,
        i ∈ Finset.Icc 1 p →
          S.natDegree ≤ 2 * (p + 1) - 3 ∧
          ∀ x : ℝ, approxSol i x * approxSol (p + 1 - i) x = sinFourierSeries tRoot S x := by
      intro i
      by_cases hi : i ∈ Finset.Icc 1 p
      · have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have hip : i ≤ p := (Finset.mem_Icc.mp hi).2
        have hj1 : 1 ≤ p + 1 - i := by omega
        have hjp : p + 1 - i ≤ p := by omega
        have hFi := ih i hi1 hip
        have hFj := ih (p + 1 - i) hj1 hjp
        by_cases hie : Even i
        · have hjo : ¬ Even (p + 1 - i) := by
            intro hje
            rcases hie with ⟨a, ha⟩
            rcases hje with ⟨b, hb⟩
            exact hm_even ⟨a + b, by omega⟩
          obtain ⟨R, hR_deg, hR_eq⟩ := mul_hasFourierForm_odd_even hjo hie hFj hFi
          exact ⟨R, fun _ ↦ ⟨by omega, fun x ↦ by rw [mul_comm]; exact hR_eq x⟩⟩
        · have hje : Even (p + 1 - i) := by
            rcases hp_even with ⟨a, ha⟩
            by_contra hjo
            rw [Nat.not_even_iff_odd] at hie hjo
            rcases hie with ⟨b, hb⟩
            rcases hjo with ⟨c, hc⟩
            omega
          obtain ⟨R, hR_deg, hR_eq⟩ := mul_hasFourierForm_odd_even hie hje hFi hFj
          exact ⟨R, fun _ ↦ ⟨by omega, hR_eq⟩⟩
      · exact ⟨0, fun hbad ↦ False.elim (hi hbad)⟩
    choose S hS using hterm
    let S_sum : Polynomial ℝ := ∑ i ∈ Finset.Icc 1 p, S i
    have hS_deg : S_sum.natDegree ≤ 2 * (p + 1) - 3 :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ (hS i hi).1
    let D : Polynomial ℝ := -Polynomial.X * Pm + (-(1 / 2 : ℝ)) • S_sum
    have hD_deg : D.natDegree ≤ 2 * (p + 1) - 3 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le hderiv_deg ?_)
      exact (Polynomial.natDegree_smul_le _ _).trans hS_deg
    obtain ⟨P, hP_deg, hP_sol⟩ := solve_tridiag_sinFourierSeries D
    refine ⟨le_add_self, ?_⟩
    simp only [hm_even, ↓reduceIte]
    refine ⟨P, by omega, funext fun x ↦ ?_⟩
    have hconv : (∑ i ∈ Finset.Icc 1 p, approxSol i x * approxSol (p + 1 - i) x) =
        sinFourierSeries tRoot S_sum x := by
      rw [← sum_sinFourierSeries (Finset.Icc 1 p) tRoot_abs_lt_one S x]
      exact Finset.sum_congr rfl fun i hi ↦ (hS i hi).2 x
    have hrhs : deriv (approxSol p) x -
        (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 1 p, approxSol i x * approxSol (p + 1 - i) x =
        sinFourierSeries tRoot D x := by
      rw [hderiv, hconv, sub_eq_add_neg, ← neg_mul,
        sinFourierSeries_smul_gen tRoot_abs_lt_one (-(1 / 2 : ℝ)) S_sum x,
        sinFourierSeries_add_gen tRoot_abs_lt_one (-Polynomial.X * Pm) ((-(1 / 2 : ℝ)) • S_sum) x]
    have heq : approxBase x * approxSol (p + 1) x =
        approxBase x * sinFourierSeries tRoot P x := by
      rw [approxSol_rec (k := p + 1) (by omega) x, Nat.add_sub_cancel]
      have hsol := hP_sol x
      rw [← approxBase_apply] at hsol
      exact hrhs.trans hsol.symm
    exact mul_left_cancel₀ (approxBase_ne_zero x) heq

/-- Full Section 2 polynomial-Fourier structural representation: for every `k ≥ 1`, `approxSol k`
satisfies `HasFourierForm k (approxSol k)`. -/
theorem hasFourierForm_approxSol : ∀ k : ℕ, 1 ≤ k → HasFourierForm k (approxSol k) := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases eq_or_lt_of_le hk with rfl | hk2
    · exact hasFourierForm_one
    · exact approxSol_structure_succ hk2 fun j hj1 hjk ↦ ih j (by omega) hj1

/-- **`Theorem 0-1` / `Theorem 3.1`:**
for any positive integer `m ≥ 1`, if `HasFourierForm k (approxSol k)` holds for every
`1 ≤ k ≤ m - 1`, then `HasFourierForm m (approxSol m)` holds. -/
theorem theorem_0_1 {m : ℕ} (hm : 1 ≤ m)
    (hprev : ∀ k : ℕ, 1 ≤ k → k ≤ m - 1 → HasFourierForm k (approxSol k)) :
    HasFourierForm m (approxSol m) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · exact hasFourierForm_one
  · exact approxSol_structure_succ hm2 hprev

/-! ### Explicit formula for `u₂` and literal errata counterexamples -/

private lemma approxBase_mul_geomCos (x : ℝ) :
    approxBase x * cosFourierSeries tRoot 0 (Polynomial.C 1) x =
      -tRoot / 2 + (1 / 2 : ℝ) * Real.cos x := by
  let a : ℕ → ℝ := fun n ↦ if n = 0 then 0 else tRoot ^ n
  let rhs : ℕ → ℝ := fun n ↦ if n = 0 then -tRoot / 2 else if n = 1 then (1 / 2 : ℝ) else 0
  have ha_sum : Summable fun n : ℕ ↦ |a (n + 1)| := by
    simpa [a] using summable_cosFourierSeries_coeff tRoot_abs_lt_one (Polynomial.C 1)
  have h0 : -a 0 - a 1 / 2 = rhs 0 := by
    simp only [a, rhs, ↓reduceIte, Nat.one_ne_zero, pow_one]
    ring
  have hrec : ∀ n : ℕ, -2 * a (n + 1) - (a n + a (n + 2)) / 2 = rhs (n + 1) := fun n ↦ by
    have ht := tRoot_sq_add_four_mul_add_one
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [a, rhs, ↓reduceIte, zero_add, one_ne_zero, OfNat.ofNat_ne_zero]
      have hcalc : -2 * tRoot ^ 1 - (0 + tRoot ^ 2) / 2 - (1 / 2 : ℝ) =
          -(tRoot ^ 2 + 4 * tRoot + 1) / 2 := by ring
      linarith [ht, hcalc]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_iff_ne_zero.mpr hn)
      simp only [a, rhs, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        show m + 1 + 1 ≠ 1 by omega]
      rw [show m + 1 + 1 = (m + 1) + 1 by omega, show m + 1 + 2 = (m + 1) + 2 by omega,
        pow_succ _ (m + 1), pow_add _ (m + 1) 2]
      calc -2 * (tRoot ^ (m + 1) * tRoot) - (tRoot ^ (m + 1) + tRoot ^ (m + 1) * tRoot ^ 2) / 2
          = -(tRoot ^ (m + 1) / 2) * (tRoot ^ 2 + 4 * tRoot + 1) := by ring
        _ = 0 := by rw [ht, mul_zero]
  have htri := tridiag_cos_eval ha_sum h0 hrec x
  have hlhs : a 0 / 2 + ∑' n : ℕ, a (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x) =
      cosFourierSeries tRoot 0 (Polynomial.C 1) x := by
    rw [cosFourierSeries_apply]
    simp only [a, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, zero_div,
      Polynomial.eval_C, mul_one]
  have hrhs : rhs 0 + ∑' n : ℕ, rhs (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x) =
      -tRoot / 2 + (1 / 2 : ℝ) * Real.cos x := by
    have hts : (∑' n : ℕ, rhs (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x)) =
        (1 / 2 : ℝ) * Real.cos x := by
      rw [tsum_eq_single (0 : ℕ) (fun m hm ↦ by simp [rhs, hm])]
      simp [rhs]
    rw [hts]
    simp [rhs]
  rw [hlhs, hrhs] at htri
  simpa [approxBase_apply] using htri

private lemma approxBase_mul_linCos (x : ℝ) :
    approxBase x * cosFourierSeries tRoot 0 Polynomial.X x =
      -tRoot / 2 - Real.sqrt 3 * cosFourierSeries tRoot 0 (Polynomial.C 1) x := by
  let a : ℕ → ℝ := fun n ↦ (n : ℝ) * tRoot ^ n
  let rhs : ℕ → ℝ := fun n ↦ if n = 0 then -tRoot / 2 else -Real.sqrt 3 * tRoot ^ n
  have ha_sum : Summable fun n : ℕ ↦ |a (n + 1)| := by
    have hs := summable_cosFourierSeries_coeff tRoot_abs_lt_one Polynomial.X
    simpa [a, Polynomial.eval_X, mul_comm] using hs
  have h0 : -a 0 - a 1 / 2 = rhs 0 := by
    simp only [a, rhs, ↓reduceIte, Nat.cast_zero, zero_mul, neg_zero, zero_sub,
      Nat.cast_one, one_mul, pow_one]
    ring
  have hrec : ∀ n : ℕ, -2 * a (n + 1) - (a n + a (n + 2)) / 2 = rhs (n + 1) := fun n ↦ by
    have ht := tRoot_sq_add_four_mul_add_one
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have ht' : tRoot ^ 2 - 1 = 2 * Real.sqrt 3 * tRoot := by
      rw [tRoot_def]
      nlinarith [hsq]
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [a, rhs, zero_add, one_ne_zero, ↓reduceIte, Nat.cast_zero, zero_mul,
        Nat.cast_one, one_mul, pow_one, Nat.cast_ofNat]
      have h2t : 2 + tRoot = Real.sqrt 3 := two_add_tRoot_eq_sqrt_three
      nlinarith [ht, h2t]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_iff_ne_zero.mpr hn)
      simp only [a, rhs, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rw [show m + 1 + 1 = (m + 1) + 1 by omega, show m + 1 + 2 = (m + 1) + 2 by omega]
      push_cast
      rw [pow_succ _ (m + 1), pow_add _ (m + 1) 2]
      calc -2 * (((m : ℝ) + 1 + 1) * (tRoot ^ (m + 1) * tRoot)) -
            (((m : ℝ) + 1) * tRoot ^ (m + 1) +
              ((m : ℝ) + 1 + 2) * (tRoot ^ (m + 1) * tRoot ^ 2)) / 2
          = -((m : ℝ) + 1 + 1) * (tRoot ^ (m + 1) / 2) * (tRoot ^ 2 + 4 * tRoot + 1) -
              (tRoot ^ (m + 1) / 2) * (tRoot ^ 2 - 1) := by ring
        _ = -(tRoot ^ (m + 1) / 2 * (2 * Real.sqrt 3 * tRoot)) := by
            rw [ht, ht', mul_zero, zero_sub]
        _ = -Real.sqrt 3 * (tRoot ^ (m + 1) * tRoot) := by ring
  have htri := tridiag_cos_eval ha_sum h0 hrec x
  have hlhs : a 0 / 2 + ∑' n : ℕ, a (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x) =
      cosFourierSeries tRoot 0 Polynomial.X x := by
    rw [cosFourierSeries_apply]
    simp only [a, Nat.cast_zero, zero_mul, pow_zero, zero_div, Polynomial.eval_X, zero_add]
    have hts : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * tRoot ^ (n + 1) *
          Real.cos (((n + 1 : ℕ) : ℝ) * x)) =
        ∑' n : ℕ, tRoot ^ (n + 1) * ((n + 1 : ℕ) : ℝ) * Real.cos (((n + 1 : ℕ) : ℝ) * x) :=
      tsum_congr fun n ↦ by ring
    rw [hts]
  have hrhs : rhs 0 + ∑' n : ℕ, rhs (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x) =
      -tRoot / 2 - Real.sqrt 3 * cosFourierSeries tRoot 0 (Polynomial.C 1) x := by
    have hts : (∑' n : ℕ, rhs (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x)) =
        -Real.sqrt 3 * cosFourierSeries tRoot 0 (Polynomial.C 1) x := by
      have hs := summable_cos_term tRoot_abs_lt_one (Polynomial.C 1) x
      rw [cosFourierSeries_apply, zero_div, zero_add, ← hs.tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      simp only [rhs, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Polynomial.eval_C,
        mul_one]
      ring
    rw [hts]
    simp only [rhs, ↓reduceIte]
    ring
  rw [hlhs, hrhs] at htri
  simpa [approxBase_apply] using htri

private lemma approxBase_mul_approxPoly2 (x : ℝ) :
    approxBase x * cosFourierSeries tRoot approxConst2 approxPoly2 x =
      cosFourierSeries tRoot (-2 * Real.sqrt 3 / 3 + 1)
        (3 * Polynomial.X - Polynomial.C (2 * Real.sqrt 3 / 3)) x := by
  let a : ℕ → ℝ := fun n ↦ tRoot ^ n * approxPoly2.eval (n : ℝ)
  let R : Polynomial ℝ := 3 * Polynomial.X - Polynomial.C (2 * Real.sqrt 3 / 3)
  let r₀ : ℝ := -2 * Real.sqrt 3 / 3 + 1
  let rhs : ℕ → ℝ := fun n ↦ if n = 0 then r₀ / 2 else tRoot ^ n * R.eval (n : ℝ)
  have ha_sum : Summable fun n : ℕ ↦ |a (n + 1)| :=
    summable_cosFourierSeries_coeff tRoot_abs_lt_one approxPoly2
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ht := tRoot_sq_add_four_mul_add_one
  have hP : ∀ z : ℝ, approxPoly2.eval z =
      -(Real.sqrt 3 / 2 * z ^ 2 + 1 / 3 * z + Real.sqrt 3 / 18) := fun z ↦ by
    simp [approxPoly2]
  have hR : ∀ z : ℝ, R.eval z = 3 * z - 2 * Real.sqrt 3 / 3 := fun z ↦ by
    simp [R]
  have h0 : -a 0 - a 1 / 2 = rhs 0 := by
    have ha0 : a 0 = -Real.sqrt 3 / 18 := by
      simp only [a, pow_zero, one_mul, hP]; ring
    have ha1 : a 1 = tRoot * -(5 * Real.sqrt 3 / 9 + 1 / 3) := by
      simp only [a, pow_one, hP]; push_cast; ring
    have hr0 : rhs 0 = -Real.sqrt 3 / 3 + 1 / 2 := by
      simp only [rhs, ↓reduceIte, r₀]; ring
    rw [ha0, ha1, hr0, tRoot_def]
    linarith [hsq]
  have hrec : ∀ n : ℕ, -2 * a (n + 1) - (a n + a (n + 2)) / 2 = rhs (n + 1) := fun n ↦ by
    simp only [rhs, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hcube : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
      rw [pow_succ, hsq]
    have hmain : ∀ z : ℝ,
        -2 * (tRoot * -(Real.sqrt 3 / 2 * (z + 1) ^ 2 + 1 / 3 * (z + 1) + Real.sqrt 3 / 18)) -
          (-(Real.sqrt 3 / 2 * z ^ 2 + 1 / 3 * z + Real.sqrt 3 / 18) +
            tRoot ^ 2 * -(Real.sqrt 3 / 2 * (z + 2) ^ 2 + 1 / 3 * (z + 2) +
              Real.sqrt 3 / 18)) / 2 -
          tRoot * (3 * (z + 1) - 2 * Real.sqrt 3 / 3) = 0 := fun z ↦ by
      rw [tRoot_def]
      ring_nf
      rw [hsq, hcube]
      ring
    have ha_k : ∀ k : ℕ, a k = tRoot ^ k * approxPoly2.eval (k : ℝ) := fun _ ↦ rfl
    have hsum : -2 * a (n + 1) - (a n + a (n + 2)) / 2 -
          tRoot ^ (n + 1) * R.eval ((n + 1 : ℕ) : ℝ) =
        tRoot ^ n *
          (-2 * (tRoot * -(Real.sqrt 3 / 2 * ((n : ℝ) + 1) ^ 2 + 1 / 3 * ((n : ℝ) + 1) +
              Real.sqrt 3 / 18)) -
            (-(Real.sqrt 3 / 2 * (n : ℝ) ^ 2 + 1 / 3 * (n : ℝ) + Real.sqrt 3 / 18) +
              tRoot ^ 2 * -(Real.sqrt 3 / 2 * ((n : ℝ) + 2) ^ 2 + 1 / 3 * ((n : ℝ) + 2) +
                Real.sqrt 3 / 18)) / 2 -
            tRoot * (3 * ((n : ℝ) + 1) - 2 * Real.sqrt 3 / 3)) := by
      simp only [ha_k, hP, hR]
      push_cast
      rw [pow_succ _ n, pow_add _ n 2]
      ring
    have hm := hmain (n : ℝ)
    rw [hm, mul_zero] at hsum
    linarith [hsum]
  have htri := tridiag_cos_eval ha_sum h0 hrec x
  have hlhs : a 0 / 2 + ∑' n : ℕ, a (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x) =
      cosFourierSeries tRoot approxConst2 approxPoly2 x := by
    rw [cosFourierSeries_apply]
    have ha0 : a 0 = approxConst2 := by
      simp only [a, pow_zero, one_mul, approxPoly2, Polynomial.eval_neg, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_add, approxConst2]
      ring
    rw [ha0]
  have hrhs : rhs 0 + ∑' n : ℕ, rhs (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x) =
      cosFourierSeries tRoot r₀ R x := by
    rw [cosFourierSeries_apply]
    simp [rhs]
  rw [hlhs, hrhs] at htri
  have htri' : approxBase x * cosFourierSeries tRoot approxConst2 approxPoly2 x =
      cosFourierSeries tRoot r₀ R x := by
    simpa [approxBase_apply] using htri
  simpa only [r₀, R, neg_mul] using htri'

/-- Closed-form Fourier expansion of `u₂` (`\eqref{2.7}`–`\eqref{2.11}`):
`u₂(x) = -√3 / 36 - ∑' n, (-2 + √3)^(n+1) * ((√3/2)*(n+1)^2 + (n+1)/3 + √3/18) * cos ((n+1) x)`. -/
theorem approxSol_two_eq :
    approxSol 2 = cosFourierSeries tRoot approxConst2 approxPoly2 := by
  ext x
  have hrec2 : approxBase x * approxSol 2 x =
      deriv (approxSol 1) x - (1 / 2 : ℝ) * approxSol 1 x ^ 2 := by
    have h := approxSol_rec (k := 2) (by norm_num) x
    simpa [Finset.Icc_self, sq] using h
  have hderiv1 : deriv (approxSol 1) x =
      2 * cosFourierSeries tRoot 0 Polynomial.X x := by
    rw [approxSol_one_eq, deriv_sinFourierSeries tRoot_abs_lt_one approxPoly1]
    have heq : Polynomial.X * approxPoly1 = (2 : ℝ) • Polynomial.X := by
      ext k
      simp only [approxPoly1, Polynomial.coeff_mul_C,
        AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
      ring
    rw [heq]
    have hsm := cosFourierSeries_smul_gen tRoot_abs_lt_one 2 0 Polynomial.X x
    rw [mul_zero] at hsm
    exact hsm.symm
  let g : ℝ := (-Real.sqrt 3 / 3 + 1 / 2) +
    cosFourierSeries tRoot 0 Polynomial.X x -
    (2 * Real.sqrt 3 / 3) * cosFourierSeries tRoot 0 (Polynomial.C 1) x
  have hlhs_g : approxBase x * cosFourierSeries tRoot approxConst2 approxPoly2 x -
      deriv (approxSol 1) x = g := by
    rw [approxBase_mul_approxPoly2 x, hderiv1]
    have hpoly : 3 * Polynomial.X - Polynomial.C (2 * Real.sqrt 3 / 3) =
        (3 : ℝ) • Polynomial.X + (-(2 * Real.sqrt 3 / 3) : ℝ) • Polynomial.C 1 := by
      ext k
      simp only [Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul, Polynomial.coeff_C,
        Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero]
      split_ifs <;> ring
    have hadd := cosFourierSeries_add_gen tRoot_abs_lt_one 0 0
      ((3 : ℝ) • Polynomial.X) ((-(2 * Real.sqrt 3 / 3) : ℝ) • Polynomial.C 1) x
    have hsm1 := cosFourierSeries_smul_gen tRoot_abs_lt_one 3 0 Polynomial.X x
    have hsm2 := cosFourierSeries_smul_gen tRoot_abs_lt_one (-(2 * Real.sqrt 3 / 3)) 0
      (Polynomial.C 1) x
    simp only [mul_zero, zero_add] at hadd hsm1 hsm2
    rw [hpoly]
    have heq_const : cosFourierSeries tRoot (-2 * Real.sqrt 3 / 3 + 1)
          ((3 : ℝ) • Polynomial.X + (-(2 * Real.sqrt 3 / 3) : ℝ) • Polynomial.C 1) x =
        (-Real.sqrt 3 / 3 + 1 / 2) +
          cosFourierSeries tRoot 0
            ((3 : ℝ) • Polynomial.X + (-(2 * Real.sqrt 3 / 3) : ℝ) • Polynomial.C 1) x := by
      simp only [cosFourierSeries_apply, zero_div, zero_add]
      ring
    rw [heq_const, ← hadd, ← hsm1, ← hsm2]
    dsimp only [g]
    ring
  have hBg : approxBase x ^ 2 * g = -(1 / 2 : ℝ) * Real.sin x ^ 2 := by
    have hH := approxBase_mul_geomCos x
    have hK := approxBase_mul_linCos x
    have hB1 : approxBase x * g = (-Real.sqrt 3 / 3 + 1 / 2) * approxBase x +
        (-tRoot / 2 - Real.sqrt 3 * cosFourierSeries tRoot 0 (Polynomial.C 1) x) -
        (2 * Real.sqrt 3 / 3) * (-tRoot / 2 + (1 / 2 : ℝ) * Real.cos x) := by
      calc approxBase x * g
          = (-Real.sqrt 3 / 3 + 1 / 2) * approxBase x +
              approxBase x * cosFourierSeries tRoot 0 Polynomial.X x -
              (2 * Real.sqrt 3 / 3) *
                (approxBase x * cosFourierSeries tRoot 0 (Polynomial.C 1) x) := by
            dsimp only [g]; ring
        _ = _ := by rw [hH, hK]
    have hB2 : approxBase x ^ 2 * g =
        (-Real.sqrt 3 / 3 + 1 / 2) * approxBase x ^ 2 +
          (-tRoot / 2) * approxBase x -
          Real.sqrt 3 * (-tRoot / 2 + (1 / 2 : ℝ) * Real.cos x) -
          (2 * Real.sqrt 3 / 3) * ((-tRoot / 2 + (1 / 2 : ℝ) * Real.cos x) * approxBase x) := by
      calc approxBase x ^ 2 * g = approxBase x * (approxBase x * g) := by ring
        _ = (-Real.sqrt 3 / 3 + 1 / 2) * approxBase x ^ 2 + (-tRoot / 2) * approxBase x -
              Real.sqrt 3 * (approxBase x * cosFourierSeries tRoot 0 (Polynomial.C 1) x) -
              (2 * Real.sqrt 3 / 3) *
                ((-tRoot / 2 + (1 / 2 : ℝ) * Real.cos x) * approxBase x) := by
            rw [hB1]; ring
        _ = _ := by rw [hH]
    rw [hB2, approxBase_apply, tRoot_def]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have htrig : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
    nlinarith [hsq, htrig]
  have hrhs_g : approxBase x ^ 2 * (-(1 / 2 : ℝ) * approxSol 1 x ^ 2) =
      -(1 / 2 : ℝ) * Real.sin x ^ 2 := by
    have h1 := approxSol_one_rhs x
    calc approxBase x ^ 2 * (-(1 / 2 : ℝ) * approxSol 1 x ^ 2)
        = -(1 / 2 : ℝ) * (approxBase x * approxSol 1 x) ^ 2 := by ring
      _ = -(1 / 2 : ℝ) * Real.sin x ^ 2 := by rw [h1]
  have hg_eq : g = -(1 / 2 : ℝ) * approxSol 1 x ^ 2 :=
    mul_left_cancel₀ (pow_ne_zero 2 (approxBase_ne_zero x)) (hBg.trans hrhs_g.symm)
  have hu2 : approxBase x * approxSol 2 x =
      approxBase x * cosFourierSeries tRoot approxConst2 approxPoly2 x := by
    linarith [hrec2, hlhs_g, hg_eq]
  exact mul_left_cancel₀ (approxBase_ne_zero x) hu2

/-! ### Literal Section 1–2 errata counterexamples -/

/-- Counterexample showing the literal `u₂` formula at lines 143 and 562 of
`Periodic-example0806.tex` (which omits `1/2` on the `n = 0` term, giving constant term
`-√3 / 18` rather than `-√3 / 36`) does not equal `approxSol 2` and fails `\eqref{2.7}` at `0`. -/
theorem not_literal_u2_const_eq :
    let u2Lit : ℝ → ℝ := fun x ↦
      ∑' n : ℕ, tRoot ^ n * approxPoly2.eval (n : ℝ) * Real.cos ((n : ℝ) * x)
    u2Lit ≠ approxSol 2 ∧
      approxBase 0 * u2Lit 0 ≠ deriv (approxSol 1) 0 - (1 / 2 : ℝ) * approxSol 1 0 ^ 2 := by
  intro u2Lit
  have hsumm : Summable fun n : ℕ ↦ tRoot ^ n * approxPoly2.eval (n : ℝ) * Real.cos ((n : ℝ) * 0) :=
    (summable_nat_add_iff 1).mp (by simpa using summable_cos_term tRoot_abs_lt_one approxPoly2 0)
  have hu2lit0 : u2Lit 0 = -Real.sqrt 3 / 18 +
      ∑' n : ℕ, tRoot ^ (n + 1) * approxPoly2.eval ((n + 1 : ℕ) : ℝ) *
        Real.cos (((n + 1 : ℕ) : ℝ) * 0) := by
    dsimp [u2Lit]
    rw [hsumm.tsum_eq_zero_add]
    simp only [pow_zero, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, one_mul]
    simp only [approxPoly2, Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_add]
    ring
  have hu20 : approxSol 2 0 = -Real.sqrt 3 / 36 +
      ∑' n : ℕ, tRoot ^ (n + 1) * approxPoly2.eval ((n + 1 : ℕ) : ℝ) *
        Real.cos (((n + 1 : ℕ) : ℝ) * 0) := by
    rw [approxSol_two_eq, cosFourierSeries_apply, approxConst2]
    ring
  have hdiff : u2Lit 0 - approxSol 2 0 = -Real.sqrt 3 / 36 := by
    rw [hu2lit0, hu20]
    ring
  have hsq_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hne0 : u2Lit 0 ≠ approxSol 2 0 := by linarith
  have hrec := approxSol_rec (k := 2) (by norm_num) 0
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.reduceSub, ← sq] at hrec
  refine ⟨fun h ↦ hne0 (congrFun h 0), ?_⟩
  intro heq
  have hmul : approxBase 0 * u2Lit 0 = approxBase 0 * approxSol 2 0 :=
    heq.trans hrec.symm
  exact hne0 (mul_left_cancel₀ (approxBase_ne_zero 0) hmul)

/-- Counterexample showing literal `\eqref{0.1}` / `\eqref{3.1}` (omitting `1/2` on `n = 0`)
fails for `k = 2`: no degree-`2` polynomial `Q` satisfies
`approxSol 2 x = ∑' n, tRoot ^ n * Q(n) * cos (n * x)` everywhere. -/
theorem not_literal_eq_0_1_u2_eq :
    ¬ ∃ Q : Polynomial ℝ, Q.natDegree ≤ 2 ∧
      ∀ x : ℝ, approxSol 2 x =
        ∑' n : ℕ, tRoot ^ n * Q.eval (n : ℝ) * Real.cos ((n : ℝ) * x) := by
  rintro ⟨Q, hQ_deg, hQ_eq⟩
  let a : ℕ → ℝ := fun n ↦
    if n = 0 then approxConst2 / 2 else tRoot ^ n * approxPoly2.eval (n : ℝ)
  let b : ℕ → ℝ := fun n ↦ tRoot ^ n * Q.eval (n : ℝ)
  have ha_abs : Summable fun n : ℕ ↦ |a n| := by
    rw [← summable_nat_add_iff 1]
    simpa [a] using summable_cosFourierSeries_coeff tRoot_abs_lt_one approxPoly2
  have hb_abs : Summable fun n : ℕ ↦ |b n| := by
    rw [← summable_nat_add_iff 1]
    simpa [b] using summable_cosFourierSeries_coeff tRoot_abs_lt_one Q
  have hts_eq : ∀ x : ℝ, (∑' n : ℕ, a n * Real.cos ((n : ℝ) * x)) =
      ∑' n : ℕ, b n * Real.cos ((n : ℝ) * x) := fun x ↦ by
    have ha_s : Summable fun n : ℕ ↦ a n * Real.cos ((n : ℝ) * x) :=
      .of_norm_bounded ha_abs fun n ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    rw [ha_s.tsum_eq_zero_add]
    have h1 : (∑' n : ℕ, a (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x)) =
        ∑' n : ℕ, tRoot ^ (n + 1) * approxPoly2.eval ((n + 1 : ℕ) : ℝ) *
          Real.cos (((n + 1 : ℕ) : ℝ) * x) :=
      tsum_congr fun n ↦ by simp [a]
    rw [h1]
    simp only [a, ↓reduceIte, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
    rw [← cosFourierSeries_apply tRoot approxConst2 approxPoly2 x, ← approxSol_two_eq]
    exact hQ_eq x
  have hcoeff := cos_tsum_eq_imp ha_abs hb_abs hts_eq
  have h0 : approxConst2 / 2 = Q.eval 0 := by
    simpa [a, b] using hcoeff 0
  have hpos : ∀ n : ℕ, 1 ≤ n → Q.eval (n : ℝ) = approxPoly2.eval (n : ℝ) := fun n hn ↦ by
    have hc := hcoeff n
    have hn0 : n ≠ 0 := by omega
    simp only [a, b, hn0, ↓reduceIte] at hc
    exact mul_left_cancel₀ (pow_ne_zero n tRoot_ne_zero) hc.symm
  have hroots : (Q - approxPoly2).eval 1 = 0 ∧ (Q - approxPoly2).eval 2 = 0 ∧
      (Q - approxPoly2).eval 3 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Polynomial.eval_sub, sub_eq_zero]
    · exact_mod_cast hpos 1 (by norm_num)
    · exact_mod_cast hpos 2 (by norm_num)
    · exact_mod_cast hpos 3 (by norm_num)
  have hdeg_diff : (Q - approxPoly2).natDegree ≤ 2 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le hQ_deg ?_)
    dsimp [approxPoly2]
    refine (Polynomial.natDegree_neg _).le.trans ?_
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hzero : Q - approxPoly2 = 0 := by
    by_contra hne
    have hcard : ({(1 : ℝ), 2, 3} : Finset ℝ).card ≤ (Q - approxPoly2).roots.toFinset.card := by
      refine Finset.card_le_card fun z hz ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Multiset.mem_toFinset]
      refine (Polynomial.mem_roots hne).mpr ?_
      rcases hz with rfl | rfl | rfl <;> tauto
    have hcard_roots : (Q - approxPoly2).roots.toFinset.card ≤ (Q - approxPoly2).natDegree :=
      (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
    have hthree : ({(1 : ℝ), 2, 3} : Finset ℝ).card = 3 := by norm_num
    omega
  have hev0 := congrArg (fun P : Polynomial ℝ ↦ P.eval 0) hzero
  simp only [Polynomial.eval_sub, Polynomial.eval_zero, sub_eq_zero] at hev0
  have hp0 : approxPoly2.eval 0 = approxConst2 := by
    simp only [approxPoly2, Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_add, approxConst2]
    ring
  have hbad : approxConst2 / 2 = approxConst2 := h0.trans (hev0.trans hp0)
  have hsq_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [approxConst2] at hbad
  linarith

end Papers.arxiv_2608_05677

end
