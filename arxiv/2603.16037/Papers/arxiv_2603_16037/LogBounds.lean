module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stathis Chadjiconstantinidis, Apostolos
   Bozikas, "On the cumulative residual interval entropy of doubly truncated random variables",
   arXiv:2603.16037, https://arxiv.org/abs/2603.16037. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Certified Rational Bounds for `Real.exp` and `Real.negMulLog`

Formalizes a kernel-reducible, standard-axiom integer rational enclosure framework for
`Real.exp (p / q)` (`expTaylorLo`, `expTaylorHi`, `expTaylorDen`) and `Real.negMulLog (num / D)`
(`nmlBounds`) using a 65-point lookup table on `[1 / 2, 1]` and depth-5 binary range reduction.

## Main declarations

- `expTaylorDen`, `expTaylorLo`, `expTaylorHi`, `exp_taylor_bounds_of_nat`: certified Taylor
  enclosures for `Real.exp (p / q)` on `[0, 1]`.
- `logTableList`, `logTable`, `nmlStep`, `nmlLift`, `nmlBounds`, `negMulLog_bounds_of_nat`:
  certified 65-point `Real.negMulLog` table on `[1 / 2, 1]` with binary-lift range reduction to
  `(0, 1]`.
- `negMulLog_le_exp_neg_one`, `monotoneOn_negMulLog_left`, `antitoneOn_negMulLog_right`:
  unimodal bounds for `Real.negMulLog` split at `Real.exp (-1)`.

## Source correspondence

- Numerical quadrature support for Example 1 / Table 1 (`ArXiv.tex` L456–491) of
  Chadjiconstantinidis and Bozikas (`arXiv:2603.16037`).
-/

public section

open Filter Function Real Set

namespace Papers.arxiv_2603_16037

section NegMulLogTable

/-- Lookup table of `⌊10^6 * log (128 / (64 + j))⌋` for `j = 0..64`. -/
@[expose] def logTableList : List ℕ :=
  [693147, 677642, 662375, 647337, 632522, 617923, 603535, 589350, 575364, 561570,
   547965, 534542, 521296, 508224, 495321, 482582, 470003, 457581, 445311, 433189,
   421213, 409379, 397682, 386122, 374693, 363393, 352220, 341170, 330241, 319430,
   308735, 298153, 287682, 277319, 267062, 256910, 246860, 236909, 227057, 217301,
   207639, 198069, 188591, 179201, 169899, 160682, 151549, 142500, 133531, 124642,
   115831, 107098, 98440, 89856, 81345, 72906, 64538, 56239, 48009, 39845,
   31748, 23716, 15748, 7843, 0]

/-- Entry `j` of `logTableList` (`0` out of range). -/
@[expose] def logTable (j : ℕ) : ℕ := logTableList.getD j 0

/-- Common denominator `q ^ n * n! * n` for rational Taylor enclosures of `Real.exp (p / q)`. -/
@[expose] def expTaylorDen (q n : ℕ) : ℕ := q ^ n * Nat.factorial n * n

/-- Lower Taylor numerator for `Real.exp (p / q)` at order `n`. -/
@[expose] def expTaylorLo (p q n : ℕ) : ℕ :=
  (Finset.range n).sum fun k ↦ p ^ k * q ^ (n - k) * (Nat.factorial n / Nat.factorial k) * n

/-- Upper Taylor numerator for `Real.exp (p / q)` at order `n`. -/
@[expose] def expTaylorHi (p q n : ℕ) : ℕ := expTaylorLo p q n + p ^ n * (n + 1)

/-- Definitional expansion of `expTaylorDen`. -/
theorem expTaylorDen_def (q n : ℕ) :
    expTaylorDen q n = q ^ n * Nat.factorial n * n := by rfl

/-- Definitional expansion of `expTaylorLo`. -/
theorem expTaylorLo_def (p q n : ℕ) :
    expTaylorLo p q n = (Finset.range n).sum
      fun k ↦ p ^ k * q ^ (n - k) * (Nat.factorial n / Nat.factorial k) * n := by rfl

/-- Definitional expansion of `expTaylorHi`. -/
theorem expTaylorHi_def (p q n : ℕ) :
    expTaylorHi p q n = expTaylorLo p q n + p ^ n * (n + 1) := by rfl

/-- Positivity of `expTaylorDen q n` when `0 < q` and `0 < n`. -/
theorem expTaylorDen_pos {q n : ℕ} (hq : 0 < q) (hn : 0 < n) : 0 < expTaylorDen q n := by
  rw [expTaylorDen_def]
  exact mul_pos (mul_pos (pow_pos hq n) (Nat.factorial_pos n)) hn

/-- Positivity of `expTaylorLo p q n` when `0 < q` and `0 < n`. -/
theorem expTaylorLo_pos (p : ℕ) {q n : ℕ} (hq : 0 < q) (hn : 0 < n) :
    0 < expTaylorLo p q n := by
  rw [expTaylorLo_def]
  have hk0 : 0 ∈ Finset.range n := Finset.mem_range.mpr hn
  have hge := Finset.single_le_sum (f := fun k ↦ p ^ k * q ^ (n - k) *
    (Nat.factorial n / Nat.factorial k) * n) (fun _ _ ↦ Nat.zero_le _) hk0
  have h0 : 0 < p ^ 0 * q ^ (n - 0) * (Nat.factorial n / Nat.factorial 0) * n := by
    simp only [pow_zero, Nat.sub_zero, one_mul, Nat.factorial_zero, Nat.div_one]
    exact mul_pos (mul_pos (pow_pos hq n) (Nat.factorial_pos n)) hn
  exact lt_of_lt_of_le h0 hge

/-- Positivity of `expTaylorHi p q n` when `0 < q` and `0 < n`. -/
theorem expTaylorHi_pos (p : ℕ) {q n : ℕ} (hq : 0 < q) (hn : 0 < n) :
    0 < expTaylorHi p q n := by
  rw [expTaylorHi_def]
  exact lt_of_lt_of_le (expTaylorLo_pos p hq hn) (Nat.le_add_right _ _)

private def checkLogTableEntry (j : ℕ) : Bool :=
  let l := logTable j
  let den := expTaylorDen 1000000 10
  expTaylorHi l 1000000 10 * (64 + j) ≤ 128 * den &&
    128 * den ≤ expTaylorLo (l + 1) 1000000 10 * (64 + j) &&
    l + 1 ≤ 1000000

private lemma checkLogTable_all : (List.finRange 65).all (fun j ↦ checkLogTableEntry j.1) = true :=
  by decide

/-- Certified rational Taylor bounds for `Real.exp (p / q)` when `0 < q`, `p ≤ q`, and `0 < n`. -/
theorem exp_taylor_bounds_of_nat {p q n : ℕ} (hq : 0 < q) (hpq : p ≤ q) (hn : 0 < n) :
    (expTaylorLo p q n : ℝ) / expTaylorDen q n ≤ Real.exp ((p : ℝ) / q) ∧
      Real.exp ((p : ℝ) / q) ≤ (expTaylorHi p q n : ℝ) / expTaylorDen q n := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden : (0 : ℝ) < expTaylorDen q n := by
    dsimp [expTaylorDen]; positivity
  have hx0 : 0 ≤ (p : ℝ) / q := by positivity
  have hx1 : (p : ℝ) / q ≤ 1 := (div_le_one hqR).mpr (Nat.cast_le.mpr hpq)
  have hsum : ((expTaylorLo p q n : ℝ) / expTaylorDen q n) =
      ∑ k ∈ Finset.range n, ((p : ℝ) / q) ^ k / Nat.factorial k := by
    dsimp [expTaylorLo, expTaylorDen]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hdvd : Nat.factorial k ∣ Nat.factorial n := Nat.factorial_dvd_factorial hk_lt.le
    rw [Nat.cast_div hdvd (by positivity)]
    have hqpow : (q : ℝ) ^ k * (q : ℝ) ^ (n - k) = (q : ℝ) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hk_lt.le]
    have hfk : (Nat.factorial k : ℝ) ≠ 0 := by positivity
    have hfn : (Nat.factorial n : ℝ) ≠ 0 := by positivity
    rw [div_pow]
    field_simp [hqR.ne', hnR.ne', hfk, hfn]
    rw [mul_assoc ((p : ℝ) ^ k), mul_comm ((q : ℝ) ^ (n - k)), hqpow]
  have hhi : (expTaylorHi p q n : ℝ) / expTaylorDen q n =
      (∑ k ∈ Finset.range n, ((p : ℝ) / q) ^ k / Nat.factorial k) +
        ((p : ℝ) / q) ^ n * (n + 1) / (Nat.factorial n * n) := by
    dsimp [expTaylorHi]
    push_cast
    rw [add_div, hsum]
    congr 1
    dsimp [expTaylorDen]
    push_cast
    rw [div_pow]
    have hfn : (Nat.factorial n : ℝ) ≠ 0 := by positivity
    field_simp [hqR.ne', hnR.ne', hfn]
  refine ⟨hsum ▸ Real.sum_le_exp_of_nonneg hx0 n,
    hhi ▸ Real.exp_bound' hx0 hx1 hn⟩

private lemma logTable_spec (j : Fin 65) :
    (logTable j.1 : ℝ) / 1000000 ≤ Real.log (128 / (64 + j.1 : ℝ)) ∧
      Real.log (128 / (64 + j.1 : ℝ)) ≤ ((logTable j.1 + 1 : ℕ) : ℝ) / 1000000 := by
  have hck := (List.all_eq_true.mp checkLogTable_all) j (List.mem_finRange j)
  simp only [checkLogTableEntry, Bool.and_eq_true, decide_eq_true_eq] at hck
  rcases hck with ⟨⟨hle1, hle2⟩, hle3⟩
  let l := logTable j.1
  have h1 := exp_taylor_bounds_of_nat (p := l) (q := 1000000) (n := 10)
    (by decide) (by omega) (by decide)
  have h2 := exp_taylor_bounds_of_nat (p := l + 1) (q := 1000000) (n := 10)
    (by decide) hle3 (by decide)
  have hden : (0 : ℝ) < expTaylorDen 1000000 10 := by
    dsimp [expTaylorDen]; positivity
  have hjpos : (0 : ℝ) < 64 + (j.1 : ℝ) := by positivity
  have hle1R : (expTaylorHi l 1000000 10 : ℝ) / expTaylorDen 1000000 10 ≤
      128 / (64 + j.1 : ℝ) := by
    rw [div_le_div_iff₀ hden hjpos]
    exact_mod_cast hle1
  have hle2R : (128 : ℝ) / (64 + j.1 : ℝ) ≤
      (expTaylorLo (l + 1) 1000000 10 : ℝ) / expTaylorDen 1000000 10 := by
    rw [div_le_div_iff₀ hjpos hden]
    exact_mod_cast hle2
  have hexp1 : Real.exp ((l : ℝ) / 1000000) ≤ 128 / (64 + j.1 : ℝ) :=
    h1.2.trans hle1R
  have hexp2 : (128 : ℝ) / (64 + j.1 : ℝ) ≤ Real.exp (((l + 1 : ℕ) : ℝ) / 1000000) :=
    hle2R.trans h2.1
  exact ⟨(Real.le_log_iff_exp_le (by positivity)).mpr hexp1,
    (Real.log_le_iff_le_exp (by positivity)).mpr hexp2⟩

/-- Global upper bound `Real.negMulLog u ≤ Real.exp (-1)` for `0 ≤ u`. -/
theorem negMulLog_le_exp_neg_one {u : ℝ} (hu0 : 0 ≤ u) :
    Real.negMulLog u ≤ Real.exp (-1) := by
  rcases hu0.eq_or_lt with rfl | hu
  · simpa [Real.negMulLog_zero] using (Real.exp_pos (-1)).le
  · have h := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (-1)) hu)
    rw [Real.log_div (Real.exp_pos _).ne' hu.ne', Real.log_exp] at h
    have hmul := mul_le_mul_of_nonneg_left (by linarith : -Real.log u ≤ Real.exp (-1) / u) hu.le
    rw [mul_div_cancel₀ _ hu.ne'] at hmul
    rw [Real.negMulLog_def]
    linarith

private lemma hasDerivAt_negMulLog {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt Real.negMulLog (-Real.log x - 1) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ -(t * Real.log t)) (-(1 * Real.log x + x * x⁻¹)) x :=
    ((hasDerivAt_id' x).mul (Real.hasDerivAt_log hx)).neg
  have heq : (fun t : ℝ ↦ -(t * Real.log t)) = Real.negMulLog := by
    ext t; simp [Real.negMulLog_def]
  rw [heq] at hd
  exact hd.congr_deriv (by rw [mul_inv_cancel₀ hx]; ring)

/-- `Real.negMulLog` is monotone on `[0, Real.exp (-1)]`. -/
theorem monotoneOn_negMulLog_left :
    MonotoneOn Real.negMulLog (Set.Icc 0 (Real.exp (-1))) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.exp (-1)))
    Real.continuous_negMulLog.continuousOn ?_ ?_
  · rw [interior_Icc]
    exact fun x hx ↦ (hasDerivAt_negMulLog hx.1.ne').differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    rw [(hasDerivAt_negMulLog hx.1.ne').deriv]
    have hlog : Real.log x ≤ -1 := by
      simpa [Real.log_exp] using (Real.log_le_log hx.1 hx.2.le)
    linarith

/-- `Real.negMulLog` is antitone on `[Real.exp (-1), ∞)`. -/
theorem antitoneOn_negMulLog_right :
    AntitoneOn Real.negMulLog (Set.Ici (Real.exp (-1))) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici (Real.exp (-1)))
    Real.continuous_negMulLog.continuousOn ?_ ?_
  · rw [interior_Ici]
    exact fun x hx ↦
      (hasDerivAt_negMulLog (lt_trans (Real.exp_pos _) hx).ne').differentiableAt
        |>.differentiableWithinAt
  · rw [interior_Ici]
    intro x hx
    have hx0 : 0 < x := lt_trans (Real.exp_pos _) hx
    rw [(hasDerivAt_negMulLog hx0.ne').deriv]
    have hlog : -1 ≤ Real.log x := by
      simpa [Real.log_exp] using (Real.log_le_log (Real.exp_pos _) hx.le)
    linarith

private lemma convexOn_negMulLog_add_sq :
    ConvexOn ℝ (Set.Icc (1 / 2 : ℝ) 1) (fun x ↦ Real.negMulLog x + x ^ 2) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc (1 / 2) 1)
    (Real.continuous_negMulLog.add (continuous_pow 2)).continuousOn
    (f' := fun x ↦ 2 * x - Real.log x - 1) (f'' := fun x ↦ 2 - x⁻¹) ?_ ?_ ?_
  · rw [interior_Icc]
    intro x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    exact ((hasDerivAt_negMulLog hx0).add (hasDerivAt_pow 2 x)).congr_deriv
      (by simp; ring) |>.hasDerivWithinAt
  · rw [interior_Icc]
    intro x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    exact (((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id' x)).sub
      (Real.hasDerivAt_log hx0) |>.sub_const _).congr_deriv (by simp) |>.hasDerivWithinAt
  · rw [interior_Icc]
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hinv : x⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ hx0]; linarith [hx.1]
    linarith

/-- One binary-doubling step for `nmlLift`. -/
@[expose] def nmlStep (D r : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  let m := p.2 * 2 ^ r
  if m ≤ D then (p.1 + r, m) else p

/-- Depth-5 binary lift finding `k < 20` and `s = num * 2^k` with `s ≤ D < 2 * s`. -/
@[expose] def nmlLift (num D : ℕ) : ℕ × ℕ :=
  nmlStep D 1 (nmlStep D 2 (nmlStep D 4 (nmlStep D 8 (nmlStep D 16 (0, num)))))

private lemma nmlStep_spec {num D r : ℕ} {p : ℕ × ℕ} (hs : p.2 = num * 2 ^ p.1)
    (hsD : p.2 ≤ D) (hup : D < p.2 * 2 ^ (2 * r)) :
    (nmlStep D r p).2 = num * 2 ^ (nmlStep D r p).1 ∧
      (nmlStep D r p).2 ≤ D ∧ D < (nmlStep D r p).2 * 2 ^ r := by
  dsimp only [nmlStep]
  split_ifs with h
  · refine ⟨?_, h, ?_⟩
    · rw [hs, mul_assoc, ← pow_add]
    · rwa [mul_assoc, ← pow_add, ← two_mul]
  · exact ⟨hs, hsD, not_le.mp h⟩

private lemma nmlLift_spec {num D : ℕ} (hnumD : num ≤ D) (hlt : D < num * 1048576) :
    (nmlLift num D).2 = num * 2 ^ (nmlLift num D).1 ∧
      (nmlLift num D).2 ≤ D ∧ D < 2 * (nmlLift num D).2 ∧ (nmlLift num D).1 < 20 := by
  have h0 : D < num * 2 ^ (2 * 16) := by
    have : (1048576 : ℕ) ≤ 2 ^ (2 * 16) := by decide
    exact lt_of_lt_of_le hlt (Nat.mul_le_mul_left num this)
  have h1 := nmlStep_spec (num := num) (D := D) (r := 16) (p := (0, num)) (by simp) hnumD h0
  have h2 := nmlStep_spec (num := num) (D := D) (r := 8) h1.1 h1.2.1 (by
    simpa only [show 2 * 8 = 16 by decide] using h1.2.2)
  have h3 := nmlStep_spec (num := num) (D := D) (r := 4) h2.1 h2.2.1 (by
    simpa only [show 2 * 4 = 8 by decide] using h2.2.2)
  have h4 := nmlStep_spec (num := num) (D := D) (r := 2) h3.1 h3.2.1 (by
    simpa only [show 2 * 2 = 4 by decide] using h3.2.2)
  have h5 := nmlStep_spec (num := num) (D := D) (r := 1) h4.1 h4.2.1 (by
    simpa only [show 2 * 1 = 2 by decide] using h4.2.2)
  change (nmlLift num D).2 = num * 2 ^ (nmlLift num D).1 ∧ (nmlLift num D).2 ≤ D ∧
    D < (nmlLift num D).2 * 2 ^ 1 at h5
  refine ⟨h5.1, h5.2.1, by rw [pow_one] at h5; linarith [h5.2.2], ?_⟩
  by_contra hk
  have h20 : 2 ^ 20 ≤ 2 ^ (nmlLift num D).1 := Nat.pow_le_pow_right (by decide) (not_lt.mp hk)
  have hmul : num * 1048576 ≤ (nmlLift num D).2 := by
    rw [h5.1]; exact Nat.mul_le_mul_left num (by simpa [show 2 ^ 20 = 1048576 by decide] using h20)
  omega

/-- Pure-`Nat` rational bounds `(lo, hi)` at scale `10^8` for `Real.negMulLog (num / D)`. -/
@[expose] def nmlBounds (num D : ℕ) : ℕ × ℕ :=
  if num == 0 || D ≤ num then (0, 0)
  else if num * 1048576 ≤ D then
    let den := 1000000 * 1048576
    (0, (100000000 * 20 * 693148 + den - 1) / den)
  else
    let p := nmlLift num D
    let k := p.1
    let s := p.2
    let idx := (128 * s) / D - 64
    if 64 ≤ idx then
      let den := 1000000 * (2 ^ k)
      ((100000000 * k * 693147) / den,
       (100000000 * k * 693148 + den - 1) / den)
    else
      let a := 128 * s - (64 + idx) * D
      let b := D - a
      let den := D * 128 * 1000000 * (2 ^ k)
      let l0 := logTable idx
      let l1 := logTable (idx + 1)
      let loExpr := s * k * 693147 * 128 + b * (64 + idx) * l0 + a * (65 + idx) * l1
      let hiExpr := s * k * 693148 * 128 + b * (64 + idx) * (l0 + 1) + a * (65 + idx) * (l1 + 1)
      ((100000000 * loExpr) / den,
       (100000000 * (hiExpr * 8 + 15625 * D) + den * 8 - 1) / (den * 8))

private lemma nat_div_le_real {P Q : ℕ} (hQ : 0 < Q) : ((P / Q : ℕ) : ℝ) ≤ (P : ℝ) / Q := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hQ)]
  exact_mod_cast Nat.div_mul_le_self P Q

private lemma real_le_nat_ceil_div {P Q : ℕ} (hQ : 0 < Q) :
    (P : ℝ) / Q ≤ (((P + Q - 1) / Q : ℕ) : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hQ)]
  have hlt := Nat.lt_div_mul_add (a := P + Q - 1) hQ
  have hle : P ≤ ((P + Q - 1) / Q) * Q := by omega
  exact_mod_cast hle

private lemma negMulLog_div_pow_two {m : ℝ} (hm : 0 ≤ m) (k : ℕ) :
    Real.negMulLog (m / (2 : ℝ) ^ k) =
      (m * (k : ℝ) * Real.log 2 + Real.negMulLog m) / (2 : ℝ) ^ k := by
  rcases hm.eq_or_lt with rfl | hm_pos
  · simp [Real.negMulLog_zero]
  · have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    simp only [Real.negMulLog_def]
    rw [Real.log_div hm_pos.ne' h2k.ne', Real.log_pow]
    ring

/-- Correctness of `nmlBounds`: for `0 < D` and `num ≤ D`,
`((nmlBounds num D).1 : ℝ) / 10^8 ≤ Real.negMulLog (num / D) ≤ ((nmlBounds num D).2 : ℝ) / 10^8`. -/
theorem negMulLog_bounds_of_nat (num D : ℕ) (hD : 0 < D) (hnum : num ≤ D) :
    ((nmlBounds num D).1 : ℝ) / 100000000 ≤ Real.negMulLog ((num : ℝ) / D) ∧
      Real.negMulLog ((num : ℝ) / D) ≤ ((nmlBounds num D).2 : ℝ) / 100000000 := by
  have hD_R : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  by_cases hz : (num == 0 || D ≤ num) = true
  · have hor : num = 0 ∨ D ≤ num := by simpa [Bool.or_eq_true, beq_iff_eq] using hz
    have heq : nmlBounds num D = (0, 0) := by
      rw [nmlBounds, ite_eq_left hz]
    rw [heq]
    rcases hor with rfl | hle
    · simp [Real.negMulLog_zero]
    · have hnd : num = D := le_antisymm hnum hle
      subst hnd
      simp [div_self hD_R.ne', Real.negMulLog_one]
  · have hz' : ¬(num = 0 ∨ D ≤ num) := by simpa [Bool.or_eq_true, beq_iff_eq] using hz
    obtain ⟨hnum0, hltD⟩ := not_or.mp hz'
    have hnum_lt : num < D := lt_of_not_ge hltD
    by_cases hsmall : num * 1048576 ≤ D
    · have heq : nmlBounds num D =
          (0, (100000000 * 20 * 693148 + 1000000 * 1048576 - 1) / (1000000 * 1048576)) := by
        unfold nmlBounds
        split_ifs
        rfl
      rw [heq]
      dsimp only
      have hu0 : 0 ≤ (num : ℝ) / D := by positivity
      have hu1 : (num : ℝ) / D ≤ 1 := (div_le_one hD_R).mpr (Nat.cast_le.mpr hnum)
      have hsmall_R : (num : ℝ) / D ≤ ((2 : ℝ) ^ (20 : ℕ))⁻¹ := by
        rw [div_le_iff₀ hD_R, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        exact_mod_cast (show num * 2 ^ 20 ≤ D by simpa [show (2 ^ 20 : ℕ) = 1048576 by decide])
      have hexp : ((2 : ℝ) ^ (20 : ℕ))⁻¹ ≤ Real.exp (-1) := by
        rw [Real.exp_neg, inv_le_inv₀ (by positivity) (Real.exp_pos 1)]
        linarith [Real.exp_one_lt_d9]
      have hmono := monotoneOn_negMulLog_left ⟨hu0, hsmall_R.trans hexp⟩
        ⟨by positivity, hexp⟩ hsmall_R
      have hnml20 : Real.negMulLog ((2 : ℝ) ^ (20 : ℕ))⁻¹ ≤
          ((20 * 693148 : ℕ) : ℝ) / (1000000 * 1048576) := by
        rw [Real.negMulLog_def]
        dsimp only
        rw [Real.log_inv, Real.log_pow]
        have hlog2 : Real.log 2 ≤ 693148 / 1000000 := by linarith [Real.log_two_lt_d9]
        push_cast
        nlinarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ (20 : ℕ))⁻¹ by positivity]
      have hceil := real_le_nat_ceil_div (P := 100000000 * 20 * 693148)
        (Q := 1000000 * 1048576) (by decide)
      refine ⟨?_, ?_⟩
      · simp only [Nat.cast_zero, zero_div]; exact Real.negMulLog_nonneg hu0 hu1
      · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 100000000)]
        have h1 : Real.negMulLog ((num : ℝ) / D) * 100000000 ≤
            ((100000000 * 20 * 693148 : ℕ) : ℝ) / ((1000000 * 1048576 : ℕ) : ℝ) := by
          push_cast; linarith only [mul_le_mul_of_nonneg_right (hmono.trans hnml20)
            (by norm_num : (0 : ℝ) ≤ 100000000)]
        exact h1.trans hceil
    · have hspec := nmlLift_spec hnum (not_le.mp hsmall)
      rcases hlift : nmlLift num D with ⟨k, s⟩
      rw [hlift] at hspec
      obtain ⟨hs, hsD, hDs, hk20⟩ := hspec
      dsimp only at hs hsD hDs hk20
      let idx := (128 * s) / D - 64
      have hm_def : (num : ℝ) / D = ((s : ℝ) / D) / (2 : ℝ) ^ k := by
        rw [hs]; push_cast; rw [mul_div_right_comm, mul_div_cancel_right₀ _ (by positivity)]
      have hm_lo : (1 / 2 : ℝ) ≤ (s : ℝ) / D := by
        rw [le_div_iff₀ hD_R, one_div, inv_mul_eq_div, div_le_iff₀ (by norm_num)]
        exact_mod_cast (by linarith only [hDs] : D ≤ s * 2)
      have hm_hi : (s : ℝ) / D ≤ 1 := (div_le_one hD_R).mpr (Nat.cast_le.mpr hsD)
      have hm0 : (0 : ℝ) ≤ (s : ℝ) / D := by linarith only [hm_lo]
      have hid64 : 64 ≤ (128 * s) / D :=
        Nat.le_div_iff_mul_le hD |>.mpr (by linarith only [hDs])
      have hid128 : (128 * s) / D ≤ 128 :=
        Nat.div_le_of_le_mul (by nlinarith only [hsD])
      have hlog2_lo : (693147 : ℝ) / 1000000 ≤ Real.log 2 := by
        linarith only [Real.log_two_gt_d9]
      have hlog2_hi : Real.log 2 ≤ (693148 : ℝ) / 1000000 := by
        linarith only [Real.log_two_lt_d9]
      rw [hm_def, negMulLog_div_pow_two hm0 k]
      by_cases hidx64 : 64 ≤ idx
      · have heq : nmlBounds num D =
            ((100000000 * k * 693147) / (1000000 * 2 ^ k),
             (100000000 * k * 693148 + 1000000 * 2 ^ k - 1) / (1000000 * 2 ^ k)) := by
          unfold nmlBounds
          dsimp only
          rw [hlift]
          dsimp only
          split_ifs
          rfl
        rw [heq]
        dsimp only
        have hs_eq_D : s = D := by
          have h128 : (128 * s) / D = 128 := by omega
          have hge := Nat.div_mul_le_self (128 * s) D
          rw [h128] at hge
          omega
        have hm1 : (s : ℝ) / D = 1 := by rw [hs_eq_D, div_self hD_R.ne']
        rw [hm1, Real.negMulLog_one, add_zero, one_mul]
        have hden : 0 < 1000000 * 2 ^ k := by positivity
        have hfl := nat_div_le_real (P := 100000000 * k * 693147) hden
        have hcl := real_le_nat_ceil_div (P := 100000000 * k * 693148) hden
        push_cast at hfl hcl
        refine ⟨?_, ?_⟩
        · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 100000000)]
          have h1 : (100000000 : ℝ) * (k : ℝ) * 693147 / ((1000000 : ℝ) * 2 ^ k) ≤
              (k : ℝ) * Real.log 2 / (2 : ℝ) ^ k * 100000000 := by
            have hmul : (100000000 : ℝ) * (k : ℝ) * 693147 / ((1000000 : ℝ) * 2 ^ k) =
                ((k : ℝ) * ((693147 : ℝ) / 1000000) / (2 : ℝ) ^ k) * 100000000 := by ring
            rw [hmul]
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlog2_lo (Nat.cast_nonneg k)) (by positivity))
              (by norm_num)
          exact hfl.trans h1
        · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 100000000)]
          have h1 : (k : ℝ) * Real.log 2 / (2 : ℝ) ^ k * 100000000 ≤
              (100000000 : ℝ) * (k : ℝ) * 693148 / ((1000000 : ℝ) * 2 ^ k) := by
            have hmul : (100000000 : ℝ) * (k : ℝ) * 693148 / ((1000000 : ℝ) * 2 ^ k) =
                ((k : ℝ) * ((693148 : ℝ) / 1000000) / (2 : ℝ) ^ k) * 100000000 := by ring
            rw [hmul]
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlog2_hi (Nat.cast_nonneg k)) (by positivity))
              (by norm_num)
          exact h1.trans hcl
      · have hidx_lt : idx < 64 := not_le.mp hidx64
        have heq : nmlBounds num D =
            let a := 128 * s - (64 + idx) * D
            let b := D - a
            let den := D * 128 * 1000000 * (2 ^ k)
            let l0 := logTable idx
            let l1 := logTable (idx + 1)
            let loExpr := s * k * 693147 * 128 + b * (64 + idx) * l0 + a * (65 + idx) * l1
            let hiExpr := s * k * 693148 * 128 + b * (64 + idx) * (l0 + 1) +
              a * (65 + idx) * (l1 + 1)
            ((100000000 * loExpr) / den,
             (100000000 * (hiExpr * 8 + 15625 * D) + den * 8 - 1) / (den * 8)) := by
          unfold nmlBounds
          dsimp only
          rw [hlift]
          dsimp only
          split_ifs
          rfl
        rw [heq]
        dsimp only
        have hlo_div : (64 + idx) * D ≤ 128 * s := by
          have := Nat.div_mul_le_self (128 * s) D
          have hadd : 64 + idx = (128 * s) / D := by omega
          rwa [hadd]
        have hhi_div : 128 * s < (65 + idx) * D := by
          have hlt := Nat.lt_div_mul_add (a := 128 * s) hD
          have hadd : (128 * s) / D + 1 = 65 + idx := by omega
          have hmul : ((128 * s) / D) * D + D = (65 + idx) * D := by
            rw [← hadd, Nat.add_mul, one_mul]
          linarith only [hlt, hmul]
        let a := 128 * s - (64 + idx) * D
        let b := D - a
        have ha_lt : a < D := by
          have hsub : (65 + idx) * D = (64 + idx) * D + D := by ring
          dsimp [a]; omega
        have hab : a + b = D := by dsimp [b]; omega
        let t : ℝ := (a : ℝ) / D
        let m0 : ℝ := ((64 + idx : ℕ) : ℝ) / 128
        let m1 : ℝ := ((65 + idx : ℕ) : ℝ) / 128
        have ht0 : 0 ≤ t := by positivity
        have ht1 : t ≤ 1 := (div_le_one hD_R).mpr (by exact_mod_cast ha_lt.le)
        have h1mt : 1 - t = (b : ℝ) / D := by
          dsimp [t]; rw [sub_div' hD_R.ne', one_mul]; congr 1
          have : (a : ℝ) + b = D := by exact_mod_cast hab
          linarith only [this]
        have hm_comb : (1 - t) * m0 + t * m1 = (s : ℝ) / D := by
          rw [h1mt]
          dsimp [t, m0, m1]
          have h_nat : b * (64 + idx) + a * (65 + idx) = 128 * s := by
            have : (64 + idx) * D + a = 128 * s := by dsimp [a]; omega
            nlinarith only [hab, this]
          have h_R : ((b : ℝ) * ((64 + idx : ℕ) : ℝ) + (a : ℝ) * ((65 + idx : ℕ) : ℝ)) =
              128 * (s : ℝ) := by exact_mod_cast h_nat
          field_simp [hD_R.ne']
          linarith only [h_R]
        have hm0_mem : m0 ∈ Set.Icc (1 / 2 : ℝ) 1 := by
          dsimp [m0]
          refine ⟨?_, (div_le_one (by norm_num)).mpr
            (by exact_mod_cast (by omega : 64 + idx ≤ 128))⟩
          rw [show (1 / 2 : ℝ) = ((64 : ℕ) : ℝ) / 128 by norm_num]
          exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 64 ≤ 64 + idx))
            (by norm_num)
        have hm1_mem : m1 ∈ Set.Icc (1 / 2 : ℝ) 1 := by
          dsimp [m1]
          refine ⟨?_, (div_le_one (by norm_num)).mpr
            (by exact_mod_cast (by omega : 65 + idx ≤ 128))⟩
          rw [show (1 / 2 : ℝ) = ((64 : ℕ) : ℝ) / 128 by norm_num]
          exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 64 ≤ 65 + idx))
            (by norm_num)
        have hm0_pos : 0 ≤ m0 := by linarith only [hm0_mem.1]
        have hm1_pos : 0 ≤ m1 := by linarith only [hm1_mem.1]
        have hlt0 := logTable_spec ⟨idx, by omega⟩
        have hlt1 := logTable_spec ⟨idx + 1, by omega⟩
        have hg0_eq : Real.negMulLog m0 = m0 * Real.log (128 / (64 + idx : ℝ)) := by
          dsimp [m0]
          simp only [Real.negMulLog_def]
          rw [neg_mul, neg_mul_eq_mul_neg, ← Real.log_inv, inv_div]
          push_cast; ring
        have hg1_eq : Real.negMulLog m1 = m1 * Real.log (128 / (64 + (idx + 1 : ℕ) : ℝ)) := by
          dsimp [m1]
          simp only [Real.negMulLog_def]
          rw [neg_mul, neg_mul_eq_mul_neg, ← Real.log_inv, inv_div]
          push_cast; ring
        have hg_lo : (1 - t) * (m0 * (logTable idx : ℝ) / 1000000) +
            t * (m1 * (logTable (idx + 1) : ℝ) / 1000000) ≤ Real.negMulLog ((s : ℝ) / D) := by
          have hconc := Real.concaveOn_negMulLog.2 hm0_pos hm1_pos (sub_nonneg.mpr ht1) ht0
            (by ring)
          simp only [smul_eq_mul] at hconc
          rw [hm_comb] at hconc
          have h0 : m0 * (logTable idx : ℝ) / 1000000 ≤ Real.negMulLog m0 := by
            rw [hg0_eq, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hlt0.1 hm0_pos
          have h1 : m1 * (logTable (idx + 1) : ℝ) / 1000000 ≤ Real.negMulLog m1 := by
            rw [hg1_eq, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hlt1.1 hm1_pos
          have h0' := mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr ht1)
          have h1' := mul_le_mul_of_nonneg_left h1 ht0
          linarith only [hconc, h0', h1']
        have hg_hi : Real.negMulLog ((s : ℝ) / D) ≤
            (1 - t) * (m0 * ((logTable idx + 1 : ℕ) : ℝ) / 1000000) +
              t * (m1 * ((logTable (idx + 1) + 1 : ℕ) : ℝ) / 1000000) + 1 / 65536 := by
          have hcv := convexOn_negMulLog_add_sq.2 hm0_mem hm1_mem (sub_nonneg.mpr ht1) ht0
            (by ring)
          simp only [smul_eq_mul] at hcv
          rw [hm_comb] at hcv
          have hdiff : (1 - t) * m0 ^ 2 + t * m1 ^ 2 - ((s : ℝ) / D) ^ 2 =
              t * (1 - t) * (m1 - m0) ^ 2 := by
            rw [← hm_comb]; ring
          have hm10 : m1 - m0 = 1 / 128 := by
            dsimp [m0, m1]; push_cast; ring
          have hsq0 : 0 ≤ (t - 1 / 2) ^ 2 := sq_nonneg (t - 1 / 2)
          have hsq_id : t * (1 - t) = 1 / 4 - (t - 1 / 2) ^ 2 := by ring
          have ht1t : t * (1 - t) ≤ 1 / 4 := by linarith only [hsq0, hsq_id]
          have hsq : (1 - t) * m0 ^ 2 + t * m1 ^ 2 - ((s : ℝ) / D) ^ 2 ≤ 1 / 65536 := by
            rw [hdiff, hm10]
            have hmul := mul_le_mul_of_nonneg_right ht1t
              (by norm_num : (0 : ℝ) ≤ (1 / 128 : ℝ) ^ 2)
            linarith only [hmul]
          have h0 : Real.negMulLog m0 ≤ m0 * ((logTable idx + 1 : ℕ) : ℝ) / 1000000 := by
            rw [hg0_eq, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hlt0.2 hm0_pos
          have h1 : Real.negMulLog m1 ≤ m1 * ((logTable (idx + 1) + 1 : ℕ) : ℝ) / 1000000 := by
            rw [hg1_eq, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hlt1.2 hm1_pos
          have h0' := mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr ht1)
          have h1' := mul_le_mul_of_nonneg_left h1 ht0
          linarith only [hcv, hsq, h0', h1']
        let den := D * 128 * 1000000 * 2 ^ k
        let l0 := logTable idx
        let l1 := logTable (idx + 1)
        let loExpr := s * k * 693147 * 128 + b * (64 + idx) * l0 + a * (65 + idx) * l1
        let hiExpr := s * k * 693148 * 128 + b * (64 + idx) * (l0 + 1) +
          a * (65 + idx) * (l1 + 1)
        have hden_pos : 0 < den := by dsimp [den]; positivity
        have hlo_alg : ((loExpr : ℕ) : ℝ) / (den : ℝ) ≤
            ((s : ℝ) / D * (k : ℝ) * Real.log 2 + Real.negMulLog ((s : ℝ) / D)) / (2 : ℝ) ^ k := by
          have hlog_part : ((s : ℝ) / D * (k : ℝ) * 693147 / 1000000) ≤
              (s : ℝ) / D * (k : ℝ) * Real.log 2 := by
            have : (0 : ℝ) ≤ (s : ℝ) / D * (k : ℝ) := by positivity
            linarith only [mul_le_mul_of_nonneg_left hlog2_lo this]
          have halg : ((loExpr : ℕ) : ℝ) / (den : ℝ) =
              ((s : ℝ) / D * (k : ℝ) * 693147 / 1000000 +
                ((1 - t) * (m0 * (l0 : ℝ) / 1000000) +
                  t * (m1 * (l1 : ℝ) / 1000000))) / (2 : ℝ) ^ k := by
            rw [h1mt]
            dsimp [loExpr, den, t, m0, m1]
            push_cast
            field_simp [hD_R.ne']
            ring
          rw [halg]
          exact div_le_div_of_nonneg_right (add_le_add hlog_part hg_lo) (by positivity)
        have hhi_alg : ((s : ℝ) / D * (k : ℝ) * Real.log 2 + Real.negMulLog ((s : ℝ) / D)) /
            (2 : ℝ) ^ k ≤ (((hiExpr * 8 + 15625 * D : ℕ) : ℝ)) / ((den * 8 : ℕ) : ℝ) := by
          have hlog_part : (s : ℝ) / D * (k : ℝ) * Real.log 2 ≤
              (s : ℝ) / D * (k : ℝ) * 693148 / 1000000 := by
            have : (0 : ℝ) ≤ (s : ℝ) / D * (k : ℝ) := by positivity
            linarith only [mul_le_mul_of_nonneg_left hlog2_hi this]
          have halg : (((hiExpr * 8 + 15625 * D : ℕ) : ℝ)) / ((den * 8 : ℕ) : ℝ) =
              ((s : ℝ) / D * (k : ℝ) * 693148 / 1000000 +
                ((1 - t) * (m0 * ((l0 + 1 : ℕ) : ℝ) / 1000000) +
                  t * (m1 * ((l1 + 1 : ℕ) : ℝ) / 1000000) + 1 / 65536)) / (2 : ℝ) ^ k := by
            rw [h1mt]
            dsimp [hiExpr, den, t, m0, m1]
            push_cast
            field_simp [hD_R.ne']
            ring
          rw [halg]
          exact div_le_div_of_nonneg_right (add_le_add hlog_part hg_hi) (by positivity)
        refine ⟨?_, ?_⟩
        · have hfl := nat_div_le_real (P := 100000000 * loExpr) hden_pos
          rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 100000000)]
          have h1 : ((100000000 * loExpr : ℕ) : ℝ) / (den : ℝ) =
              ((loExpr : ℕ) : ℝ) / (den : ℝ) * 100000000 := by push_cast; ring
          exact hfl.trans (h1 ▸ mul_le_mul_of_nonneg_right hlo_alg (by norm_num))
        · have hcl := real_le_nat_ceil_div (P := 100000000 * (hiExpr * 8 + 15625 * D))
            (Q := den * 8) (by positivity)
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 100000000)]
          have h1 : (((100000000 * (hiExpr * 8 + 15625 * D) : ℕ) : ℝ)) / ((den * 8 : ℕ) : ℝ) =
              (((hiExpr * 8 + 15625 * D : ℕ) : ℝ)) / ((den * 8 : ℕ) : ℝ) * 100000000 := by
            push_cast; ring
          exact (mul_le_mul_of_nonneg_right hhi_alg (by norm_num)).trans (h1 ▸ hcl)

end NegMulLogTable

end Papers.arxiv_2603_16037
