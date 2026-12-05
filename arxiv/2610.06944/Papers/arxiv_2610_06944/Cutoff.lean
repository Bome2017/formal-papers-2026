module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alper Ferudun, "Equilibria of
   Inverse-Square Repulsion on the Line Are Arithmetic Progressions", arXiv:2610.06944 (v1),
   https://arxiv.org/abs/2610.06944. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06944.Gaps
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Cutoff Functions and Quantitative Near/Far Pair Sums (`prop:energy` Steps 1–4)

This module defines the piecewise linear cutoff $\varphi_R$, its evaluation
$f_R(n) = \varphi_R(a_n)$ on an increasing configuration $a : \mathbb{Z} \to \mathbb{R}$, integral
comparison estimates, and quantitative near-pair and far-pair double-sum bounds used in the proof
of `prop:energy`, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.06944».cutoffFn`, `Papers.«arxiv-2610.06944».cutoffSeq`: the piecewise
  linear cutoff $\varphi_R(x) = \min\{1, \max\{0, 2 - |x| / R\}\}$ and sequence $f_R(n) =
  \varphi_R(a_n)$.
* `Papers.«arxiv-2610.06944».cutoffSeq_ne_loc`, `Papers.«arxiv-2610.06944».cutoffSeq_ne_near_loc`:
  support localization for pairs $(n, j)$ with $f_R(n) \ne f_R(j)$.
* `Papers.«arxiv-2610.06944».gap_mul_dist_rpow_le_integral_right`,
  `Papers.«arxiv-2610.06944».gap_mul_dist_rpow_le_integral_left`: integral comparison bounds
  (`eq:int1`, `eq:int2`).
* `Papers.«arxiv-2610.06944».near_sum_le_of_ratio_bound_lt_two`,
  `Papers.«arxiv-2610.06944».near_sum_le_of_ratio_bound_two`,
  `Papers.«arxiv-2610.06944».far_sum_le_of_ratio_bound`: quantitative bounds for $S_1$ and $S_2$.

## Source correspondence

* `prop:energy` Step 1 (`sec:energy`): `cutoffFn`, `cutoffSeq`, `abs_cutoffFn_sub_le`,
  `cutoffSeq_finite_support_of_locallyFinite`, `cutoffSeq_ne_loc`, `cutoffSeq_ne_near_loc`.
* `prop:energy` Step 2 (`eq:int1`, `eq:int2`): `gap_mul_dist_rpow_le_integral_right`,
  `gap_mul_dist_rpow_le_integral_left`.
* `prop:energy` Steps 3–4 (`eq:S1`, `eq:inner`, `eq:S1-s`, `eq:S1-2`, `eq:S2`):
  `near_sum_le_of_ratio_bound_lt_two`, `near_sum_le_of_ratio_bound_two`,
  `far_sum_le_of_ratio_bound`.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace Papers.arxiv_2610_06944

/-! ### Cutoff function $\varphi_R$ and sequence $f_R$ -/

/-- Piecewise linear cutoff $\varphi_R(x) = \min\{1, \max\{0, 2 - |x| / R\}\}$. -/
noncomputable def cutoffFn (R x : ℝ) : ℝ :=
  min 1 (max 0 (2 - |x| / R))

/-- Unfolding characterization of `cutoffFn`. -/
theorem cutoffFn_def (R x : ℝ) :
    cutoffFn R x = min 1 (max 0 (2 - |x| / R)) :=
  rfl

@[simp, grind =]
theorem cutoffFn_apply (R x : ℝ) :
    cutoffFn R x = min 1 (max 0 (2 - |x| / R)) :=
  rfl

/-- Sequence $f_R(n) = \varphi_R(a_n)$ on $\mathbb{Z}$. -/
noncomputable def cutoffSeq (a : ℤ → ℝ) (R : ℝ) (n : ℤ) : ℝ :=
  cutoffFn R (a n)

/-- Unfolding characterization of `cutoffSeq`. -/
theorem cutoffSeq_def (a : ℤ → ℝ) (R : ℝ) (n : ℤ) :
    cutoffSeq a R n = cutoffFn R (a n) :=
  rfl

@[simp, grind =]
theorem cutoffSeq_apply (a : ℤ → ℝ) (R : ℝ) (n : ℤ) :
    cutoffSeq a R n = cutoffFn R (a n) :=
  rfl

/-- Nonnegativity $0 \le \varphi_R(x)$ of the cutoff function. -/
theorem cutoffFn_nonneg (R x : ℝ) : 0 ≤ cutoffFn R x :=
  le_min zero_le_one (le_max_left 0 _)

/-- Upper bound $\varphi_R(x) \le 1$ of the cutoff function. -/
theorem cutoffFn_le_one (R x : ℝ) : cutoffFn R x ≤ 1 :=
  min_le_left 1 _

/-- For $R > 0$ and $|x| \le R$, the cutoff function takes the value $\varphi_R(x) = 1$. -/
theorem cutoffFn_eq_one_of_abs_le {R x : ℝ} (hR : 0 < R) (hx : |x| ≤ R) :
    cutoffFn R x = 1 := by
  have h1 : 1 ≤ 2 - |x| / R := by
    have : |x| / R ≤ 1 := (div_le_one hR).mpr hx
    linarith
  rw [cutoffFn_apply, max_eq_right (zero_le_one.trans h1), min_eq_left h1]

/-- For $R > 0$ and $|x| \ge 2 R$, the cutoff function vanishes. -/
theorem cutoffFn_eq_zero_of_two_mul_le_abs {R x : ℝ} (hR : 0 < R) (hx : 2 * R ≤ |x|) :
    cutoffFn R x = 0 := by
  have h0 : 2 - |x| / R ≤ 0 := by
    have : 2 ≤ |x| / R := (le_div_iff₀ hR).mpr hx
    linarith
  rw [cutoffFn_apply, max_eq_left h0, min_eq_right zero_le_one]

/-- Lipschitz bound $|\varphi_R(x) - \varphi_R(y)| \le |x - y| / R$ for $R > 0$. -/
theorem abs_cutoffFn_sub_le {R : ℝ} (hR : 0 < R) (x y : ℝ) :
    |cutoffFn R x - cutoffFn R y| ≤ |x - y| / R := by
  have hmax : ∀ u v : ℝ, |max 0 u - max 0 v| ≤ |u - v| := by
    intro u v
    rw [abs_sub_le_iff]
    constructor
    · by_cases hu : 0 ≤ u
      · rw [max_eq_right hu]; linarith [le_max_right 0 v, le_abs_self (u - v)]
      · rw [max_eq_left (le_of_not_ge hu), zero_sub]; linarith [le_max_left 0 v, abs_nonneg (u - v)]
    · by_cases hv : 0 ≤ v
      · rw [max_eq_right hv]; linarith [le_max_right 0 u, neg_le_abs (u - v)]
      · rw [max_eq_left (le_of_not_ge hv), zero_sub]; linarith [le_max_left 0 u, abs_nonneg (u - v)]
  have hmin : ∀ u v : ℝ, |min 1 u - min 1 v| ≤ |u - v| := by
    intro u v
    rw [abs_sub_le_iff]
    constructor
    · by_cases hv : v ≤ 1
      · rw [min_eq_right hv]; linarith [min_le_right 1 u, le_abs_self (u - v)]
      · rw [min_eq_left (le_of_not_ge hv)]; linarith [min_le_left 1 u, abs_nonneg (u - v)]
    · by_cases hu : u ≤ 1
      · rw [min_eq_right hu]; linarith [min_le_right 1 v, neg_le_abs (u - v)]
      · rw [min_eq_left (le_of_not_ge hu)]; linarith [min_le_left 1 v, abs_nonneg (u - v)]
  calc
    |cutoffFn R x - cutoffFn R y| ≤ |max 0 (2 - |x| / R) - max 0 (2 - |y| / R)| :=
      hmin _ _
    _ ≤ |(2 - |x| / R) - (2 - |y| / R)| := hmax _ _
    _ = |(|y| - |x|)| / R := by
      rw [show (2 - |x| / R) - (2 - |y| / R) = (|y| - |x|) / R by ring, abs_div,
        abs_of_pos hR]
    _ ≤ |x - y| / R := by
      refine div_le_div_of_nonneg_right ?_ hR.le
      rw [abs_sub_comm (|y|) (|x|)]
      exact abs_abs_sub_abs_le_abs_sub x y

/-- Uniform oscillation bound $(f_R(n) - f_R(j))^2 \le 1$. -/
theorem sq_cutoffSeq_sub_le_one (a : ℤ → ℝ) (R : ℝ) (n j : ℤ) :
    (cutoffSeq a R n - cutoffSeq a R j) ^ 2 ≤ 1 := by
  have h1 : |cutoffSeq a R n - cutoffSeq a R j| ≤ 1 := by
    rw [abs_le]
    have hna : 0 ≤ cutoffFn R (a n) := cutoffFn_nonneg R (a n)
    have hnb : cutoffFn R (a n) ≤ 1 := cutoffFn_le_one R (a n)
    have hja : 0 ≤ cutoffFn R (a j) := cutoffFn_nonneg R (a j)
    have hjb : cutoffFn R (a j) ≤ 1 := cutoffFn_le_one R (a j)
    rw [cutoffSeq_apply, cutoffSeq_apply]
    constructor <;> linarith
  nlinarith [abs_nonneg (cutoffSeq a R n - cutoffSeq a R j),
    sq_abs (cutoffSeq a R n - cutoffSeq a R j)]

/-- Quadratic Lipschitz bound $(f_R(n) - f_R(j))^2 \le (a_j - a_n)^2 / R^2$ for $R > 0$. -/
theorem sq_cutoffSeq_sub_le_div_sq {R : ℝ} (hR : 0 < R) (a : ℤ → ℝ) (n j : ℤ) :
    (cutoffSeq a R n - cutoffSeq a R j) ^ 2 ≤ (a j - a n) ^ 2 / R ^ 2 := by
  have h1 := abs_cutoffFn_sub_le hR (a n) (a j)
  have hsq : |cutoffFn R (a n) - cutoffFn R (a j)| ^ 2 ≤ (|a n - a j| / R) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs, div_pow, sq_abs] at hsq
  simpa only [cutoffSeq_apply, sub_sq_comm (a n) (a j)] using hsq

/-- Whenever $R > 0$ and $|a_0| \le R$, the cutoff sequence satisfies $f_R(0) = 1$. -/
theorem cutoffSeq_zero_eq_one {a : ℤ → ℝ} {R : ℝ} (hR : 0 < R) (ha0 : |a 0| ≤ R) :
    cutoffSeq a R 0 = 1 :=
  cutoffFn_eq_one_of_abs_le hR ha0

/-- Whenever $R > 0$ and $|a_n| \ge 2 R$, the cutoff sequence satisfies $f_R(n) = 0$. -/
theorem cutoffSeq_eq_zero_of_two_mul_le_abs {a : ℤ → ℝ} {R : ℝ} (hR : 0 < R) {n : ℤ}
    (hn : 2 * R ≤ |a n|) :
    cutoffSeq a R n = 0 :=
  cutoffFn_eq_zero_of_two_mul_le_abs hR hn

/-- On any locally finite set $X \subseteq \mathbb{R}$ enumerated by $a : \mathbb{Z} \to
\mathbb{R}$, the cutoff sequence $f_R$ has finite support for every $R > 0$. -/
theorem cutoffSeq_finite_support_of_locallyFinite {X : Set ℝ} {a : ℤ → ℝ}
    (hloc : IsLocallyFiniteSet X) (ha : IsIncreasingEnumeration X a) {R : ℝ} (hR : 0 < R) :
    (Function.support (cutoffSeq a R)).Finite := by
  have hI : (X ∩ Set.Icc (-2 * R) (2 * R)).Finite := hloc (-2 * R) (2 * R)
  have hinj : Function.Injective a := ha.strictMono.injective
  have hpre : (a ⁻¹' (X ∩ Set.Icc (-2 * R) (2 * R))).Finite :=
    hI.preimage (hinj.injOn)
  refine hpre.subset fun n hn ↦ ?_
  have hlt : |a n| < 2 * R := by
    by_contra! hge
    exact hn (cutoffSeq_eq_zero_of_two_mul_le_abs hR hge)
  rw [abs_lt] at hlt
  exact ⟨ha.mem n, by linarith, by linarith⟩

/-! ### Step 1: Support localization for nonzero differences $f_R(n) \ne f_R(j)$ -/

/-- If $n < j$ and $f_R(n) \ne f_R(j)$ ($R > 0$), then at least one of $a_n, a_j$ lies in
$(-2 R, 2 R)$. -/
theorem cutoffSeq_ne_loc {a : ℤ → ℝ} (ha : StrictMono a) {R : ℝ} (hR : 0 < R)
    {n j : ℤ} (hnj : n < j) (hne : cutoffSeq a R n ≠ cutoffSeq a R j) :
    |a n| < 2 * R ∨ |a j| < 2 * R := by
  by_contra! hboth
  rcases hboth with ⟨hn_ge, hj_ge⟩
  rcases le_or_gt (a n) (-2 * R) with han_neg | han_pos
  · rcases le_or_gt (a j) (-2 * R) with haj_neg | haj_pos
    · have han' : 2 * R ≤ |a n| := by rw [abs_of_nonpos (by linarith)]; linarith
      have haj' : 2 * R ≤ |a j| := by rw [abs_of_nonpos (by linarith)]; linarith
      exact hne (by rw [cutoffSeq_eq_zero_of_two_mul_le_abs hR han',
        cutoffSeq_eq_zero_of_two_mul_le_abs hR haj'])
    · have haj' : 2 * R ≤ a j := by
        rcases le_or_gt 0 (a j) with h0 | h0
        · rwa [abs_of_nonneg h0] at hj_ge
        · rw [abs_of_neg h0] at hj_ge; linarith
      have han' : 2 * R ≤ |a n| := by rw [abs_of_nonpos (by linarith)]; linarith
      have haj'' : 2 * R ≤ |a j| := by rw [abs_of_nonneg (by linarith)]; linarith
      exact hne (by rw [cutoffSeq_eq_zero_of_two_mul_le_abs hR han',
        cutoffSeq_eq_zero_of_two_mul_le_abs hR haj''])
  · have han' : 2 * R ≤ a n := by
      rcases le_or_gt 0 (a n) with h0 | h0
      · rwa [abs_of_nonneg h0] at hn_ge
      · rw [abs_of_neg h0] at hn_ge; linarith
    have haj' : 2 * R ≤ a j := han'.trans (ha hnj).le
    have han'' : 2 * R ≤ |a n| := by rw [abs_of_nonneg (by linarith)]; linarith
    have haj'' : 2 * R ≤ |a j| := by rw [abs_of_nonneg (by linarith)]; linarith
    exact hne (by rw [cutoffSeq_eq_zero_of_two_mul_le_abs hR han'',
      cutoffSeq_eq_zero_of_two_mul_le_abs hR haj''])

/-- If $n < j$, $f_R(n) \ne f_R(j)$, and $a_j - a_n \le R$ ($R > 0$), then $|a_n| < 3 R$. -/
theorem cutoffSeq_ne_near_loc {a : ℤ → ℝ} (ha : StrictMono a) {R : ℝ} (hR : 0 < R)
    {n j : ℤ} (hnj : n < j) (hne : cutoffSeq a R n ≠ cutoffSeq a R j) (hd : a j - a n ≤ R) :
    |a n| < 3 * R := by
  rcases cutoffSeq_ne_loc ha hR hnj hne with hn | hj
  · exact hn.trans (by linarith)
  · have hpos : a n < a j := ha hnj
    rw [abs_lt] at hj ⊢
    constructor <;> linarith

/-! ### Step 2: Integral comparison lemmas (`eq:int1`, `eq:int2`) -/

private lemma integral_sub_left_rpow_neg {p x y z : ℝ} (hp : 0 < p) (hxy : x < y) (hyz : y ≤ z) :
    (z - y) * (z - x) ^ (-p) ≤ ∫ t in y..z, (t - x) ^ (-p) := by
  have hy_pos : 0 < y - x := sub_pos.mpr hxy
  have hcont : ContinuousOn (fun t : ℝ ↦ (t - x) ^ (-p)) (Set.uIcc y z) :=
    ContinuousOn.rpow_const (continuousOn_id.sub continuousOn_const) fun t ht ↦ by
      rw [Set.uIcc_of_le hyz] at ht
      exact Or.inl (lt_of_lt_of_le hy_pos (sub_le_sub_right ht.1 x)).ne'
  have hint : IntervalIntegrable (fun t : ℝ ↦ (t - x) ^ (-p)) MeasureTheory.volume y z :=
    hcont.intervalIntegrable
  have hle : ∀ t ∈ Set.Icc y z, (z - x) ^ (-p) ≤ (t - x) ^ (-p) := fun t ht ↦ by
    have htx : 0 < t - x := lt_of_lt_of_le hy_pos (sub_le_sub_right ht.1 x)
    have hzx : 0 < z - x := lt_of_lt_of_le htx (sub_le_sub_right ht.2 x)
    rw [Real.rpow_neg hzx.le, Real.rpow_neg htx.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos htx p)
      (Real.rpow_le_rpow htx.le (sub_le_sub_right ht.2 x) hp.le)
  have hconst := intervalIntegral.integral_mono_on hyz intervalIntegrable_const hint hle
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using hconst

private lemma integral_right_sub_rpow_neg {p x y z : ℝ} (hp : 0 < p) (hxy : x ≤ y) (hyz : y < z) :
    (y - x) * (z - x) ^ (-p) ≤ ∫ t in x..y, (z - t) ^ (-p) := by
  have hyz_pos : 0 < z - y := sub_pos.mpr hyz
  have hcont : ContinuousOn (fun t : ℝ ↦ (z - t) ^ (-p)) (Set.uIcc x y) :=
    ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun t ht ↦ by
      rw [Set.uIcc_of_le hxy] at ht
      exact Or.inl (lt_of_lt_of_le hyz_pos (sub_le_sub_left ht.2 z)).ne'
  have hint : IntervalIntegrable (fun t : ℝ ↦ (z - t) ^ (-p)) MeasureTheory.volume x y :=
    hcont.intervalIntegrable
  have hle : ∀ t ∈ Set.Icc x y, (z - x) ^ (-p) ≤ (z - t) ^ (-p) := fun t ht ↦ by
    have hzt : 0 < z - t := lt_of_lt_of_le hyz_pos (sub_le_sub_left ht.2 z)
    have hzx : 0 < z - x := lt_of_lt_of_le hzt (sub_le_sub_left ht.1 z)
    rw [Real.rpow_neg hzx.le, Real.rpow_neg hzt.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hzt p)
      (Real.rpow_le_rpow hzt.le (sub_le_sub_left ht.1 z) hp.le)
  have hconst := intervalIntegral.integral_mono_on hxy intervalIntegrable_const hint hle
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using hconst

/-- Right-interval integral comparison $g_j (a_j - a_n)^{-p} \le (1 + r)^p \int_{a_j}^{a_{j+1}}
(t - a_n)^{-p}\,dt$ for any strictly increasing sequence satisfying $g_k \le r g_{k-1}$. -/
theorem gap_mul_dist_rpow_le_integral_right {a : ℤ → ℝ} {r p : ℝ}
    (ha : StrictMono a) (hr_pos : 0 < r) (hp : 0 < p)
    (hratio : ∀ k : ℤ, gapSeq a k ≤ r * gapSeq a (k - 1))
    {n j : ℤ} (hnj : n < j) :
    gapSeq a j * (a j - a n) ^ (-p) ≤
      (1 + r) ^ p * ∫ t in a j..a (j + 1), (t - a n) ^ (-p) := by
  have hgj_le_prev : gapSeq a j ≤ r * gapSeq a (j - 1) := hratio j
  have hgj1_le_diff : gapSeq a (j - 1) ≤ a j - a n := by
    have hle : a n ≤ a (j - 1) := ha.monotone (by omega)
    rw [gapSeq_apply, show j - 1 + 1 = j by omega]
    linarith
  have hgj_le_diff : gapSeq a j ≤ r * (a j - a n) :=
    hgj_le_prev.trans (mul_le_mul_of_nonneg_left hgj1_le_diff hr_pos.le)
  have hdiff_pos : 0 < a j - a n := sub_pos.mpr (ha hnj)
  have hnext_le : a (j + 1) - a n ≤ (1 + r) * (a j - a n) := by
    have : a (j + 1) - a n = (a j - a n) + gapSeq a j := by rw [gapSeq_apply]; ring
    linarith
  have h1r_pos : 0 < 1 + r := by linarith
  have hnext_pos : 0 < a (j + 1) - a n := sub_pos.mpr (ha (lt_trans hnj (lt_add_one j)))
  have hpow_le : (a j - a n) ^ (-p) ≤ (1 + r) ^ p * (a (j + 1) - a n) ^ (-p) := by
    have hinv : ((1 + r) * (a j - a n)) ^ (-p) ≤ (a (j + 1) - a n) ^ (-p) := by
      rw [Real.rpow_neg (mul_pos h1r_pos hdiff_pos).le, Real.rpow_neg hnext_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hnext_pos p)
        (Real.rpow_le_rpow hnext_pos.le hnext_le hp.le)
    rw [Real.mul_rpow h1r_pos.le hdiff_pos.le] at hinv
    have hmul := mul_le_mul_of_nonneg_left hinv (Real.rpow_pos_of_pos h1r_pos p).le
    have hcancel : (1 + r) ^ p * ((1 + r) ^ (-p) * (a j - a n) ^ (-p)) = (a j - a n) ^ (-p) := by
      rw [← mul_assoc, ← Real.rpow_add h1r_pos, add_neg_cancel, Real.rpow_zero, one_mul]
    rw [hcancel] at hmul
    exact hmul
  have hint := integral_sub_left_rpow_neg hp (ha hnj) (ha (lt_add_one j)).le
  calc
    gapSeq a j * (a j - a n) ^ (-p)
        ≤ gapSeq a j * ((1 + r) ^ p * (a (j + 1) - a n) ^ (-p)) :=
          mul_le_mul_of_nonneg_left hpow_le (gapSeq_nonneg ha j)
    _ = (1 + r) ^ p * ((a (j + 1) - a j) * (a (j + 1) - a n) ^ (-p)) := by
          rw [gapSeq_apply]; ring
    _ ≤ (1 + r) ^ p * ∫ t in a j..a (j + 1), (t - a n) ^ (-p) :=
          mul_le_mul_of_nonneg_left hint (Real.rpow_pos_of_pos h1r_pos p).le

/-- Left-interval integral comparison $g_n (a_j - a_n)^{-p} \le r (1 + r)^p \int_{a_{n-1}}^{a_n}
(a_j - t)^{-p}\,dt$ for any strictly increasing sequence satisfying
$r^{-1} g_{k-1} \le g_k \le r g_{k-1}$. -/
theorem gap_mul_dist_rpow_le_integral_left {a : ℤ → ℝ} {r p : ℝ}
    (ha : StrictMono a) (hr_pos : 0 < r) (hp : 0 < p)
    (hratio : ∀ k : ℤ, r⁻¹ * gapSeq a (k - 1) ≤ gapSeq a k ∧ gapSeq a k ≤ r * gapSeq a (k - 1))
    {n j : ℤ} (hnj : n < j) :
    gapSeq a n * (a j - a n) ^ (-p) ≤
      r * (1 + r) ^ p * ∫ t in a (n - 1)..a n, (a j - t) ^ (-p) := by
  have hgn_le : gapSeq a n ≤ r * gapSeq a (n - 1) := (hratio n).2
  have hgprev_le : gapSeq a (n - 1) ≤ r * gapSeq a n :=
    (inv_mul_le_iff₀ hr_pos).mp (hratio n).1
  have hgn_le_diff : gapSeq a n ≤ a j - a n := by
    have : a (n + 1) ≤ a j := ha.monotone (by omega)
    rw [gapSeq_apply]; linarith
  have hgprev_le_diff : gapSeq a (n - 1) ≤ r * (a j - a n) :=
    hgprev_le.trans (mul_le_mul_of_nonneg_left hgn_le_diff hr_pos.le)
  have hdiff_pos : 0 < a j - a n := sub_pos.mpr (ha hnj)
  have hprev_le : a j - a (n - 1) ≤ (1 + r) * (a j - a n) := by
    have : a j - a (n - 1) = (a j - a n) + gapSeq a (n - 1) := by
      rw [gapSeq_apply, show n - 1 + 1 = n by omega]; ring
    linarith
  have h1r_pos : 0 < 1 + r := by linarith
  have hprev_pos : 0 < a j - a (n - 1) := sub_pos.mpr (ha (lt_trans (sub_one_lt n) hnj))
  have hpow_le : (a j - a n) ^ (-p) ≤ (1 + r) ^ p * (a j - a (n - 1)) ^ (-p) := by
    have hinv : ((1 + r) * (a j - a n)) ^ (-p) ≤ (a j - a (n - 1)) ^ (-p) := by
      rw [Real.rpow_neg (mul_pos h1r_pos hdiff_pos).le, Real.rpow_neg hprev_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hprev_pos p)
        (Real.rpow_le_rpow hprev_pos.le hprev_le hp.le)
    rw [Real.mul_rpow h1r_pos.le hdiff_pos.le] at hinv
    have hmul := mul_le_mul_of_nonneg_left hinv (Real.rpow_pos_of_pos h1r_pos p).le
    have hcancel : (1 + r) ^ p * ((1 + r) ^ (-p) * (a j - a n) ^ (-p)) = (a j - a n) ^ (-p) := by
      rw [← mul_assoc, ← Real.rpow_add h1r_pos, add_neg_cancel, Real.rpow_zero, one_mul]
    rw [hcancel] at hmul
    exact hmul
  have hint := integral_right_sub_rpow_neg hp (ha (sub_one_lt n)).le (ha hnj)
  have hgprev_int : gapSeq a (n - 1) * (a j - a n) ^ (-p) ≤
      (1 + r) ^ p * ∫ t in a (n - 1)..a n, (a j - t) ^ (-p) := by
    calc
      gapSeq a (n - 1) * (a j - a n) ^ (-p)
          ≤ gapSeq a (n - 1) * ((1 + r) ^ p * (a j - a (n - 1)) ^ (-p)) :=
            mul_le_mul_of_nonneg_left hpow_le (gapSeq_nonneg ha (n - 1))
      _ = (1 + r) ^ p * ((a n - a (n - 1)) * (a j - a (n - 1)) ^ (-p)) := by
            rw [gapSeq_apply, show n - 1 + 1 = n by omega]; ring
      _ ≤ (1 + r) ^ p * ∫ t in a (n - 1)..a n, (a j - t) ^ (-p) :=
            mul_le_mul_of_nonneg_left hint (Real.rpow_pos_of_pos h1r_pos p).le
  calc
    gapSeq a n * (a j - a n) ^ (-p)
        ≤ (r * gapSeq a (n - 1)) * (a j - a n) ^ (-p) :=
          mul_le_mul_of_nonneg_right hgn_le (Real.rpow_nonneg hdiff_pos.le _)
    _ = r * (gapSeq a (n - 1) * (a j - a n) ^ (-p)) := by ring
    _ ≤ r * ((1 + r) ^ p * ∫ t in a (n - 1)..a n, (a j - t) ^ (-p)) :=
          mul_le_mul_of_nonneg_left hgprev_int hr_pos.le
    _ = r * (1 + r) ^ p * ∫ t in a (n - 1)..a n, (a j - t) ^ (-p) := by ring

/-! ### Integral tiling helpers for finite intervals -/

private lemma integral_sub_left_rpow_eq {p c u v : ℝ} (hp1 : p ≠ 1) (hcu : c < u) (huv : u ≤ v) :
    ∫ t in u..v, (t - c) ^ (-p) =
      ((v - c) ^ (1 - p) - (u - c) ^ (1 - p)) / (1 - p) := by
  have hcomp : ∫ t in u..v, (t - c) ^ (-p) = ∫ τ in (u - c)..(v - c), τ ^ (-p) :=
    intervalIntegral.integral_comp_sub_right (fun τ : ℝ ↦ τ ^ (-p)) c
  rw [hcomp, integral_rpow (Or.inr ⟨by intro h; exact hp1 (by linarith), fun h0 ↦ by
    rw [Set.uIcc_of_le (sub_le_sub_right huv c)] at h0
    linarith [h0.1, sub_pos.mpr hcu]⟩)]
  simp [show -p + 1 = 1 - p by ring]

private lemma integral_right_sub_rpow_eq {p c u v : ℝ} (hp1 : p ≠ 1) (huv : u ≤ v) (hvc : v < c) :
    ∫ t in u..v, (c - t) ^ (-p) =
      ((c - u) ^ (1 - p) - (c - v) ^ (1 - p)) / (1 - p) := by
  have hcomp : ∫ t in u..v, (c - t) ^ (-p) = ∫ τ in (c - v)..(c - u), τ ^ (-p) :=
    intervalIntegral.integral_comp_sub_left (fun τ : ℝ ↦ τ ^ (-p)) c
  rw [hcomp, integral_rpow (Or.inr ⟨by intro h; exact hp1 (by linarith), fun h0 ↦ by
    rw [Set.uIcc_of_le (sub_le_sub_left huv c)] at h0
    linarith [h0.1, sub_pos.mpr hvc]⟩)]
  simp [show -p + 1 = 1 - p by ring]

private lemma sum_interval_integral_subset_le {a : ℤ → ℝ} (ha : StrictMono a)
    {F : Finset ℤ} {f : ℝ → ℝ} {A B : ℝ} (hAB : A ≤ B)
    (hf_int : ∀ u v : ℝ, A ≤ u → u ≤ v → v ≤ B →
      IntervalIntegrable f MeasureTheory.volume u v)
    (hf_nonneg : ∀ t ∈ Set.Icc A B, 0 ≤ f t)
    (hF_left : ∀ j ∈ F, A ≤ a j) (hF_right : ∀ j ∈ F, a (j + 1) ≤ B) :
    ∑ j ∈ F, ∫ t in a j..a (j + 1), f t ≤ ∫ t in A..B, f t := by
  classical
  have hgen : ∀ (k : ℕ) (B' : ℝ) (G : Finset ℤ), G.card = k → A ≤ B' → B' ≤ B →
      (∀ j ∈ G, A ≤ a j) → (∀ j ∈ G, a (j + 1) ≤ B') →
      ∑ j ∈ G, ∫ t in a j..a (j + 1), f t ≤ ∫ t in A..B', f t := by
    intro k
    induction k with
    | zero =>
      intro B' G hG hAB' hB'B _ _
      rw [Finset.card_eq_zero.mp hG, Finset.sum_empty]
      exact intervalIntegral.integral_nonneg hAB' fun t ht ↦
        hf_nonneg t ⟨ht.1, ht.2.trans hB'B⟩
    | succ k ih =>
      intro B' G hG hAB' hB'B hG_left hG_right
      have hG_ne : G.Nonempty := Finset.card_pos.mp (by omega)
      let j₀ := G.max' hG_ne
      have hj₀_mem : j₀ ∈ G := Finset.max'_mem G hG_ne
      let G' := G.erase j₀
      have hG'_card : G'.card = k := by rw [Finset.card_erase_of_mem hj₀_mem, hG]; omega
      have ha_left : A ≤ a j₀ := hG_left j₀ hj₀_mem
      have ha_mid : a j₀ ≤ a (j₀ + 1) := (ha (lt_add_one j₀)).le
      have ha_right : a (j₀ + 1) ≤ B' := hG_right j₀ hj₀_mem
      have hG'_left : ∀ j ∈ G', A ≤ a j := fun j hj ↦ hG_left j (Finset.erase_subset _ _ hj)
      have hG'_right : ∀ j ∈ G', a (j + 1) ≤ a j₀ := fun j hj ↦ by
        have hlt : j < j₀ := lt_of_le_of_ne
          (Finset.le_max' G j (Finset.erase_subset _ _ hj)) (Finset.ne_of_mem_erase hj)
        exact ha.monotone (by omega)
      have ih_bound := ih (a j₀) G' hG'_card ha_left ((ha_mid.trans ha_right).trans hB'B)
        hG'_left hG'_right
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hf_int A (a j₀) le_rfl ha_left ((ha_mid.trans ha_right).trans hB'B))
        (hf_int (a j₀) (a (j₀ + 1)) ha_left ha_mid (ha_right.trans hB'B))
      have htail : 0 ≤ ∫ t in a (j₀ + 1)..B', f t :=
        intervalIntegral.integral_nonneg ha_right fun t ht ↦
          hf_nonneg t ⟨(ha_left.trans ha_mid).trans ht.1, ht.2.trans hB'B⟩
      have hadd2 := intervalIntegral.integral_add_adjacent_intervals
        (hf_int A (a (j₀ + 1)) le_rfl (ha_left.trans ha_mid) (ha_right.trans hB'B))
        (hf_int (a (j₀ + 1)) B' (ha_left.trans ha_mid) ha_right hB'B)
      rw [← Finset.add_sum_erase G (fun j ↦ ∫ t in a j..a (j + 1), f t) hj₀_mem]
      linarith
  exact hgen F.card B F rfl hAB le_rfl hF_left hF_right

private lemma sum_interval_integral_prev_subset_le {a : ℤ → ℝ} (ha : StrictMono a)
    {F : Finset ℤ} {f : ℝ → ℝ} {A B : ℝ} (hAB : A ≤ B)
    (hf_int : ∀ u v : ℝ, A ≤ u → u ≤ v → v ≤ B →
      IntervalIntegrable f MeasureTheory.volume u v)
    (hf_nonneg : ∀ t ∈ Set.Icc A B, 0 ≤ f t)
    (hF_left : ∀ n ∈ F, A ≤ a (n - 1)) (hF_right : ∀ n ∈ F, a n ≤ B) :
    ∑ n ∈ F, ∫ t in a (n - 1)..a n, f t ≤ ∫ t in A..B, f t := by
  let b : ℤ → ℝ := fun k ↦ a (k - 1)
  have hb : StrictMono b := fun i j hij ↦ ha (by omega)
  have hsum_eq : ∑ n ∈ F, ∫ t in a (n - 1)..a n, f t =
      ∑ n ∈ F, ∫ t in b n..b (n + 1), f t := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [b]
  rw [hsum_eq]
  exact sum_interval_integral_subset_le hb hAB hf_int hf_nonneg hF_left
    (fun n hn ↦ by simpa [b] using hF_right n hn)

/-! ### Concavity / Jensen bound for $s = 2$ (`eq:S1-2`) -/

private lemma sum_neg_mul_log_le {I : Finset ℤ} (hI : I.Nonempty)
    {g : ℤ → ℝ} (hg_pos : ∀ n ∈ I, 0 < g n) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∑ n ∈ I, g n * Real.log (Λ / g n) ≤
      (∑ n ∈ I, g n) * Real.log (Λ * (I.card : ℝ) / ∑ n ∈ I, g n) := by
  let N : ℝ := (I.card : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Finset.card_pos.mpr hI)
  let Ssum : ℝ := ∑ n ∈ I, g n
  have hSsum_pos : 0 < Ssum := Finset.sum_pos hg_pos hI
  have hjensen := Real.concaveOn_negMulLog.le_map_sum (t := I) (w := fun _ ↦ N⁻¹) (p := g)
    (fun _ _ ↦ inv_nonneg.mpr hN_pos.le) (by simp [N, hN_pos.ne'])
    (fun n hn ↦ (hg_pos n hn).le)
  have h_lhs : (∑ n ∈ I, N⁻¹ • Real.negMulLog (g n)) =
      N⁻¹ * ∑ n ∈ I, -(g n * Real.log (g n)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [Real.negMulLog, smul_eq_mul]
  have h_rhs : Real.negMulLog (∑ n ∈ I, N⁻¹ • g n) = -(Ssum / N * Real.log (Ssum / N)) := by
    have hsum : (∑ n ∈ I, N⁻¹ • g n) = Ssum / N := by
      rw [← Finset.smul_sum]
      simp only [Ssum, smul_eq_mul, div_eq_mul_inv, mul_comm]
    rw [hsum, Real.negMulLog]; ring
  rw [h_lhs, h_rhs] at hjensen
  have hsum_neglog : ∑ n ∈ I, -(g n * Real.log (g n)) ≤ -(Ssum * Real.log (Ssum / N)) := by
    have h1 := mul_le_mul_of_nonneg_left hjensen hN_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul] at h1
    have h2 : N * -(Ssum / N * Real.log (Ssum / N)) = -(Ssum * Real.log (Ssum / N)) := by
      field_simp [hN_pos.ne']
    rwa [h2] at h1
  have hdecomp : ∑ n ∈ I, g n * Real.log (Λ / g n) =
      Ssum * Real.log Λ + ∑ n ∈ I, -(g n * Real.log (g n)) := by
    have hSlog : Ssum * Real.log Λ = ∑ n ∈ I, g n * Real.log Λ := by
      simp [Ssum, Finset.sum_mul]
    rw [hSlog, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Real.log_div hΛ.ne' (hg_pos n hn).ne']
    ring
  have hlog : Real.log (Λ * N / Ssum) = Real.log Λ - Real.log (Ssum / N) := by
    rw [Real.log_div (mul_pos hΛ hN_pos).ne' hSsum_pos.ne', Real.log_mul hΛ.ne' hN_pos.ne',
      Real.log_div hSsum_pos.ne' hN_pos.ne']
    ring
  rw [hdecomp, hlog]
  linarith

private lemma sum_mul_log_div_le_seven_R {I : Finset ℤ} (hI : I.Nonempty)
    {g : ℤ → ℝ} (hg_pos : ∀ n ∈ I, 0 < g n)
    {r R : ℝ} (hr_pos : 0 < r) (hR_pos : 0 < R)
    (hsum_le : ∑ n ∈ I, g n ≤ 7 * R) :
    ∑ n ∈ I, g n * Real.log ((1 + r) * R / g n) ≤
      7 * R * max 1 (Real.log ((1 + r) * (I.card : ℝ) / 7)) := by
  let N : ℝ := (I.card : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Finset.card_pos.mpr hI)
  let Ssum : ℝ := ∑ n ∈ I, g n
  have hSsum_pos : 0 < Ssum := Finset.sum_pos hg_pos hI
  have h1r_pos : 0 < 1 + r := by linarith
  let Λ : ℝ := (1 + r) * R
  have hΛ_pos : 0 < Λ := mul_pos h1r_pos hR_pos
  have hjensen := sum_neg_mul_log_le hI hg_pos hΛ_pos
  change ∑ n ∈ I, g n * Real.log (Λ / g n) ≤ Ssum * Real.log (Λ * N / Ssum) at hjensen
  let Λ' : ℝ := Λ * N
  have hΛ'_pos : 0 < Λ' := mul_pos hΛ_pos hN_pos
  have hbound : Ssum * Real.log (Λ' / Ssum) ≤
      7 * R * max 1 (Real.log ((1 + r) * N / 7)) := by
    rcases le_or_gt (7 * R) (Λ' / Real.exp 1) with h7_le | hlt_7
    · have hmono : Ssum * Real.log (Λ' / Ssum) ≤ 7 * R * Real.log (Λ' / (7 * R)) := by
        have hsub : 1 ≤ Real.log (Λ' / (7 * R)) := by
          have h1 : Real.exp 1 ≤ Λ' / (7 * R) :=
            (le_div_iff₀ (by positivity : (0 : ℝ) < 7 * R)).mpr
              (by linarith [(le_div_iff₀ (Real.exp_pos 1)).mp h7_le])
          have h2 := Real.log_le_log (Real.exp_pos 1) h1
          rwa [Real.log_exp] at h2
        have hlog_bound : Real.log (7 * R / Ssum) ≤ 7 * R / Ssum - 1 :=
          Real.log_le_sub_one_of_pos (div_pos (by positivity) hSsum_pos)
        have hdiff : 7 * R * Real.log (Λ' / (7 * R)) - Ssum * Real.log (Λ' / Ssum) =
            (7 * R - Ssum) * Real.log (Λ' / (7 * R)) - Ssum * Real.log (7 * R / Ssum) := by
          rw [Real.log_div hΛ'_pos.ne' (by positivity), Real.log_div hΛ'_pos.ne' hSsum_pos.ne',
            Real.log_div (by positivity) hSsum_pos.ne']
          ring
        have hA : (7 * R - Ssum) * 1 ≤ (7 * R - Ssum) * Real.log (Λ' / (7 * R)) :=
          mul_le_mul_of_nonneg_left hsub (sub_nonneg.mpr hsum_le)
        have hB : Ssum * Real.log (7 * R / Ssum) ≤ Ssum * (7 * R / Ssum - 1) :=
          mul_le_mul_of_nonneg_left hlog_bound hSsum_pos.le
        have hzero : (7 * R - Ssum) * 1 - Ssum * (7 * R / Ssum - 1) = 0 := by
          field_simp [hSsum_pos.ne']; ring
        linarith
      have hΛ_eq : Λ' / (7 * R) = (1 + r) * N / 7 := by
        dsimp [Λ', Λ]; field_simp [hR_pos.ne']
      rw [hΛ_eq] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
    · have hstep : Ssum * Real.log (Λ' / Ssum) ≤ Λ' / Real.exp 1 := by
        have h4 : Real.log (Λ' / (Real.exp 1 * Ssum)) ≤ Λ' / (Real.exp 1 * Ssum) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hΛ'_pos (mul_pos (Real.exp_pos 1) hSsum_pos))
        have h5 : Real.log (Λ' / (Real.exp 1 * Ssum)) = Real.log (Λ' / Ssum) - 1 := by
          rw [Real.log_div hΛ'_pos.ne' (mul_pos (Real.exp_pos 1) hSsum_pos).ne',
            Real.log_mul (Real.exp_pos 1).ne' hSsum_pos.ne', Real.log_exp,
            Real.log_div hΛ'_pos.ne' hSsum_pos.ne']
          ring
        rw [h5] at h4
        calc
          Ssum * Real.log (Λ' / Ssum) ≤ Ssum * (Λ' / (Real.exp 1 * Ssum)) :=
            mul_le_mul_of_nonneg_left (by linarith) hSsum_pos.le
          _ = Λ' / Real.exp 1 := by field_simp [hSsum_pos.ne']
      calc
        Ssum * Real.log (Λ' / Ssum) ≤ Λ' / Real.exp 1 := hstep
        _ ≤ 7 * R := hlt_7.le
        _ = 7 * R * 1 := (mul_one _).symm
        _ ≤ 7 * R * max 1 (Real.log ((1 + r) * N / 7)) :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  exact hjensen.trans hbound

/-! ### Near-pair and far-pair energy bounds (`eq:S1-s`, `eq:S1-2`, `eq:S2`) -/

private lemma sum_gaps_of_abs_lt_three_R {a : ℤ → ℝ} (ha : StrictMono a) {R : ℝ} (hR : 0 < R)
    {I : Finset ℤ} (hI : ∀ n ∈ I, |a n| < 3 * R ∧ gapSeq a n ≤ R) :
    ∑ n ∈ I, gapSeq a n ≤ 7 * R := by
  classical
  by_cases hIne : I.Nonempty
  · let m := I.min' hIne
    let M := I.max' hIne
    have hmI : m ∈ I := Finset.min'_mem I hIne
    have hMI : M ∈ I := Finset.max'_mem I hIne
    have hm_gt : -3 * R < a m := by linarith [(abs_lt.mp (hI m hmI).1).1]
    have hM_lt : a M < 3 * R := (abs_lt.mp (hI M hMI).1).2
    have hgM : gapSeq a M ≤ R := (hI M hMI).2
    have hsum_le_Icc : ∑ n ∈ I, gapSeq a n ≤ ∑ n ∈ Finset.Icc m M, gapSeq a n := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ gapSeq_nonneg ha _)
      intro n hn
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le I n hn, Finset.le_max' I n hn⟩
    have htel : ∑ n ∈ Finset.Icc m M, gapSeq a n = a (M + 1) - a m := by
      have hmn : m ≤ M := Finset.min'_le I M hMI
      let k : ℕ := Int.toNat (M + 1 - m)
      have hk : (m + k : ℤ) = M + 1 := by omega
      have hIcc_eq : Finset.Icc m M = (Finset.range k).image (fun i : ℕ ↦ m + i) := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨Int.toNat (n - m), by omega, by omega⟩,
          fun ⟨i, hi, heq⟩ ↦ by subst heq; constructor <;> omega⟩
      rw [hIcc_eq, Finset.sum_image (fun x _ y _ hxy ↦ by omega)]
      have hsum_range : ∑ i ∈ Finset.range k, gapSeq a (m + i) = a (m + k) - a m := by
        induction k with
        | zero => simp
        | succ t ih =>
          rw [Finset.sum_range_succ, ih, gapSeq_apply,
            show (m + (t : ℤ) + 1 : ℤ) = m + ((t + 1 : ℕ) : ℤ) by push_cast; ring]
          ring
      rw [hsum_range, hk]
    have hM1_lt : a (M + 1) < 4 * R := by rw [gapSeq_apply] at hgM; linarith
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hIne, Finset.sum_empty]
    linarith

private lemma near_inner_sum_le {a : ℤ → ℝ} {s r R : ℝ}
    (ha : StrictMono a) (hs1 : 1 < s) (hr_pos : 0 < r) (hR_pos : 0 < R)
    (hratio : ∀ k : ℤ, gapSeq a k ≤ r * gapSeq a (k - 1))
    {n : ℤ} (hgn : gapSeq a n ≤ R) {J : Finset ℤ}
    (hJ : ∀ j ∈ J, n < j ∧ a j - a n ≤ R) :
    ∑ j ∈ J, gapSeq a j * (a j - a n) ^ (1 - s) ≤
      (1 + r) ^ (s - 1) * ∫ τ in (gapSeq a n)..((1 + r) * R), τ ^ (1 - s) := by
  have hp : 0 < s - 1 := sub_pos.mpr hs1
  have hterm : ∀ j ∈ J,
      gapSeq a j * (a j - a n) ^ (1 - s) ≤
        (1 + r) ^ (s - 1) * ∫ t in a j..a (j + 1), (t - a n) ^ (-(s - 1)) := fun j hj ↦ by
    have hcmp := gap_mul_dist_rpow_le_integral_right ha hr_pos hp hratio (hJ j hj).1
    simpa only [show -(s - 1) = 1 - s by ring] using hcmp
  have hsum1 : ∑ j ∈ J, gapSeq a j * (a j - a n) ^ (1 - s) ≤
      (1 + r) ^ (s - 1) * ∑ j ∈ J, ∫ t in a j..a (j + 1), (t - a n) ^ (-(s - 1)) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
  have haM : a (n + 1) ≤ a n + (1 + r) * R := by
    rw [gapSeq_apply] at hgn
    have : (0 : ℝ) ≤ r * R := by positivity
    linarith
  have hf_int : ∀ u v : ℝ, a (n + 1) ≤ u → u ≤ v → v ≤ a n + (1 + r) * R →
      IntervalIntegrable (fun t : ℝ ↦ (t - a n) ^ (-(s - 1))) MeasureTheory.volume u v :=
    fun u v hau huv _ ↦
      (ContinuousOn.rpow_const (continuousOn_id.sub continuousOn_const) fun t ht ↦ by
        rw [Set.uIcc_of_le huv] at ht
        exact Or.inl
          (sub_pos.mpr ((ha (lt_add_one n)).trans_le (hau.trans ht.1))).ne').intervalIntegrable
  have hnonneg : ∀ t ∈ Set.Icc (a (n + 1)) (a n + (1 + r) * R),
      0 ≤ (t - a n) ^ (-(s - 1)) := fun t ht ↦
    Real.rpow_nonneg (sub_pos.mpr ((ha (lt_add_one n)).trans_le ht.1)).le _
  have hJ_left : ∀ j ∈ J, a (n + 1) ≤ a j := fun j hj ↦ ha.monotone (by have := (hJ j hj).1; omega)
  have hJ_right : ∀ j ∈ J, a (j + 1) ≤ a n + (1 + r) * R := fun j hj ↦ by
    have hgj_le : gapSeq a j ≤ r * gapSeq a (j - 1) := hratio j
    have hgj1_le : gapSeq a (j - 1) ≤ a j - a n := by
      have : a n ≤ a (j - 1) := ha.monotone (by have := (hJ j hj).1; omega)
      rw [gapSeq_apply, show j - 1 + 1 = j by omega]; linarith
    have hgj_le_R : gapSeq a j ≤ r * R :=
      hgj_le.trans (mul_le_mul_of_nonneg_left (hgj1_le.trans (hJ j hj).2) hr_pos.le)
    rw [gapSeq_apply] at hgj_le_R
    linarith [(hJ j hj).2]
  have hsum2 := sum_interval_integral_subset_le ha haM hf_int hnonneg hJ_left hJ_right
  have hshift : ∫ t in a (n + 1)..(a n + (1 + r) * R), (t - a n) ^ (-(s - 1)) =
      ∫ τ in (gapSeq a n)..((1 + r) * R), τ ^ (1 - s) := by
    have h1 := intervalIntegral.integral_comp_sub_right
      (fun τ : ℝ ↦ τ ^ (1 - s)) (a n) (a := a (n + 1)) (b := a n + (1 + r) * R)
    simp only [show a (n + 1) - a n = gapSeq a n from rfl,
      show a n + (1 + r) * R - a n = (1 + r) * R by ring,
      show -(s - 1) = 1 - s by ring] at h1 ⊢
    exact h1
  exact hsum1.trans (mul_le_mul_of_nonneg_left (hsum2.trans_eq hshift) (by positivity))

private lemma finset_sum_union_le {α : Type*} [DecidableEq α] (s₁ s₂ : Finset α)
    (f : α → ℝ) (hf : ∀ x ∈ s₁ ∪ s₂, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ ∑ x ∈ s₁, f x + ∑ x ∈ s₂, f x := by
  have hdisj : Disjoint s₁ (s₂ \ s₁) := disjoint_sdiff_self_right
  rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union hdisj]
  refine add_le_add le_rfl ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun x hx _ ↦ ?_
  exact hf x (Finset.mem_union_right s₁ hx)

private lemma sum_pair_fst_le (P : Finset (ℤ × ℤ)) (f : ℤ × ℤ → ℝ)
    (hf : ∀ p : ℤ × ℤ, 0 ≤ f p) :
    ∑ p ∈ P, f p ≤
      ∑ n ∈ P.image Prod.fst, ∑ j ∈ (P.filter fun p ↦ p.1 = n).image Prod.snd, f (n, j) := by
  classical
  let I := P.image Prod.fst
  let J : ℤ → Finset ℤ := fun n ↦ (P.filter fun p ↦ p.1 = n).image Prod.snd
  have hsub : P ⊆ (I.sigma J).image (fun q : (Σ _ : ℤ, ℤ) ↦ (q.1, q.2)) := by
    rintro ⟨n, j⟩ hp
    refine Finset.mem_image.mpr ⟨⟨n, j⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨(n, j), hp, rfl⟩
    · exact Finset.mem_image.mpr ⟨(n, j), Finset.mem_filter.mpr ⟨hp, rfl⟩, rfl⟩
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ ↦ hf p)
  rw [Finset.sum_image (fun x _ y _ hxy ↦ by
    cases x; cases y; simp only [Prod.mk.injEq] at hxy; cases hxy.1; cases hxy.2; rfl)] at h1
  simpa only [Finset.sum_sigma] using h1

private lemma sum_pair_snd_le (P : Finset (ℤ × ℤ)) (f : ℤ × ℤ → ℝ)
    (hf : ∀ p : ℤ × ℤ, 0 ≤ f p) :
    ∑ p ∈ P, f p ≤
      ∑ j ∈ P.image Prod.snd, ∑ n ∈ (P.filter fun p ↦ p.2 = j).image Prod.fst, f (n, j) := by
  classical
  let J := P.image Prod.snd
  let I : ℤ → Finset ℤ := fun j ↦ (P.filter fun p ↦ p.2 = j).image Prod.fst
  have hsub : P ⊆ (J.sigma I).image (fun q : (Σ _ : ℤ, ℤ) ↦ (q.2, q.1)) := by
    rintro ⟨n, j⟩ hp
    refine Finset.mem_image.mpr ⟨⟨j, n⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨(n, j), hp, rfl⟩
    · exact Finset.mem_image.mpr ⟨(n, j), Finset.mem_filter.mpr ⟨hp, rfl⟩, rfl⟩
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ ↦ hf p)
  rw [Finset.sum_image (fun x _ y _ hxy ↦ by
    cases x; cases y; simp only [Prod.mk.injEq] at hxy; cases hxy.1; cases hxy.2; rfl)] at h1
  simpa only [Finset.sum_sigma] using h1

private lemma integral_rpow_one_sub_le_lt_two {s r R g : ℝ}
    (hs2 : s < 2) (hr_pos : 0 < r) (hR_pos : 0 < R) (hg_pos : 0 < g) :
    (1 + r) ^ (s - 1) * ∫ τ in g..((1 + r) * R), τ ^ (1 - s) ≤
      (1 + r) / (2 - s) * R ^ (2 - s) := by
  have h2s_pos : 0 < 2 - s := sub_pos.mpr hs2
  have h1r_pos : 0 < 1 + r := by linarith
  have hint_eq : ∫ τ in g..((1 + r) * R), τ ^ (1 - s) =
      (((1 + r) * R) ^ (2 - s) - g ^ (2 - s)) / (2 - s) := by
    rw [integral_rpow (Or.inl (by linarith))]
    simp only [show 1 - s + 1 = 2 - s by ring]
  have hbound : (((1 + r) * R) ^ (2 - s) - g ^ (2 - s)) / (2 - s) ≤
      ((1 + r) * R) ^ (2 - s) / (2 - s) := by
    gcongr; linarith [Real.rpow_pos_of_pos hg_pos (2 - s)]
  calc
    (1 + r) ^ (s - 1) * ∫ τ in g..((1 + r) * R), τ ^ (1 - s)
        ≤ (1 + r) ^ (s - 1) * (((1 + r) * R) ^ (2 - s) / (2 - s)) := by
          rw [hint_eq]; exact mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = ((1 + r) ^ (s - 1) * (1 + r) ^ (2 - s)) * R ^ (2 - s) / (2 - s) := by
          rw [Real.mul_rpow h1r_pos.le hR_pos.le]; ring
    _ = (1 + r) / (2 - s) * R ^ (2 - s) := by
          rw [← Real.rpow_add h1r_pos, show (s - 1) + (2 - s) = 1 by ring, Real.rpow_one]
          ring

private lemma integral_rpow_one_sub_eq_two {r R g : ℝ}
    (hr_pos : 0 < r) (hR_pos : 0 < R) (hg_pos : 0 < g) :
    (1 + r) ^ ((2 : ℝ) - 1) * ∫ τ in g..((1 + r) * R), τ ^ (1 - (2 : ℝ)) =
      (1 + r) * Real.log ((1 + r) * R / g) := by
  have h1r_pos : 0 < 1 + r := by linarith
  have hpow : (1 + r) ^ ((2 : ℝ) - 1) = 1 + r := by norm_num
  have hint_eq : ∫ τ in g..((1 + r) * R), τ ^ (1 - (2 : ℝ)) = Real.log (((1 + r) * R) / g) := by
    have hcongr : ∫ τ in g..((1 + r) * R), τ ^ (1 - (2 : ℝ)) =
        ∫ τ in g..((1 + r) * R), τ⁻¹ := by
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [show (1 - (2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
    rw [hcongr, integral_inv_of_pos hg_pos (mul_pos h1r_pos hR_pos)]
  rw [hpow, hint_eq]

/-- Near-pair quantitative double-sum bound for $1 < s < 2$. -/
theorem near_sum_le_of_ratio_bound_lt_two {a : ℤ → ℝ} {s r R : ℝ}
    (ha : StrictMono a) (hs1 : 1 < s) (hs2 : s < 2) (hr_pos : 0 < r) (hR_pos : 0 < R)
    (hratio : ∀ k : ℤ, gapSeq a k ≤ r * gapSeq a (k - 1))
    {P : Finset (ℤ × ℤ)}
    (hP : ∀ p ∈ P, p.1 < p.2 ∧ a p.2 - a p.1 ≤ R ∧
      cutoffSeq a R p.1 ≠ cutoffSeq a R p.2) :
    ∑ p ∈ P, gapSeq a p.1 * gapSeq a p.2 *
        (cutoffSeq a R p.1 - cutoffSeq a R p.2) ^ 2 * |a p.2 - a p.1| ^ (-s - 1) ≤
      7 * (1 + r) / (2 - s) * R ^ (1 - s) := by
  classical
  let I : Finset ℤ := P.image Prod.fst
  let J : ℤ → Finset ℤ := fun n ↦ (P.filter fun p ↦ p.1 = n).image Prod.snd
  have hI_prop : ∀ n ∈ I, |a n| < 3 * R ∧ gapSeq a n ≤ R := by
    intro n hn
    obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨h12, hdiff, hne⟩ := hP p hpP
    refine ⟨cutoffSeq_ne_near_loc ha hR_pos h12 hne hdiff, ?_⟩
    have : a (p.1 + 1) ≤ a p.2 := ha.monotone (by omega)
    rw [gapSeq_apply]; linarith
  have hterm_nonneg : ∀ p : ℤ × ℤ, 0 ≤ gapSeq a p.1 * gapSeq a p.2 *
      (cutoffSeq a R p.1 - cutoffSeq a R p.2) ^ 2 * |a p.2 - a p.1| ^ (-s - 1) := fun p ↦
    mul_nonneg (mul_nonneg (mul_nonneg (gapSeq_nonneg ha p.1) (gapSeq_nonneg ha p.2))
      (sq_nonneg _)) (Real.rpow_nonneg (abs_nonneg _) _)
  have hsum_sigma := sum_pair_fst_le P (fun p ↦ gapSeq a p.1 * gapSeq a p.2 *
      (cutoffSeq a R p.1 - cutoffSeq a R p.2) ^ 2 * |a p.2 - a p.1| ^ (-s - 1)) hterm_nonneg
  have hinner : ∀ n ∈ I,
      ∑ j ∈ J n, gapSeq a n * gapSeq a j *
          (cutoffSeq a R n - cutoffSeq a R j) ^ 2 * |a j - a n| ^ (-s - 1) ≤
        R ^ (-2 : ℝ) * gapSeq a n * ((1 + r) / (2 - s) * R ^ (2 - s)) := by
    intro n hnI
    have hJ : ∀ j ∈ J n, n < j ∧ a j - a n ≤ R := fun j hj ↦ by
      obtain ⟨p, hp_filt, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hpP, hfst⟩ := Finset.mem_filter.mp hp_filt
      subst hfst
      exact ⟨(hP p hpP).1, (hP p hpP).2.1⟩
    have hterm_le : ∀ j ∈ J n,
        gapSeq a n * gapSeq a j * (cutoffSeq a R n - cutoffSeq a R j) ^ 2 *
            |a j - a n| ^ (-s - 1) ≤
          R ^ (-2 : ℝ) * gapSeq a n * (gapSeq a j * (a j - a n) ^ (1 - s)) := fun j hj ↦ by
      obtain ⟨hnj, _⟩ := hJ j hj
      have hdiff_pos : 0 < a j - a n := sub_pos.mpr (ha hnj)
      have habs : |a j - a n| = a j - a n := abs_of_pos hdiff_pos
      have hsq := sq_cutoffSeq_sub_le_div_sq hR_pos a n j
      have hfac_nonneg : 0 ≤ gapSeq a n * gapSeq a j * |a j - a n| ^ (-s - 1) :=
        mul_nonneg (mul_nonneg (gapSeq_nonneg ha n) (gapSeq_nonneg ha j))
          (Real.rpow_nonneg (abs_nonneg _) _)
      have hmul := mul_le_mul_of_nonneg_left hsq hfac_nonneg
      have hrpow_id : (a j - a n) ^ 2 / R ^ 2 * (a j - a n) ^ (-s - 1) =
          R ^ (-2 : ℝ) * (a j - a n) ^ (1 - s) := by
        rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hR_pos.le, Real.rpow_natCast,
          show (a j - a n) ^ 2 = (a j - a n) ^ (2 : ℝ) by norm_cast,
          div_eq_mul_inv, mul_comm ((a j - a n) ^ (2 : ℝ)) (R ^ 2)⁻¹,
          mul_assoc, ← Real.rpow_add hdiff_pos, show (2 : ℝ) + (-s - 1) = 1 - s by ring]
      calc
        gapSeq a n * gapSeq a j * (cutoffSeq a R n - cutoffSeq a R j) ^ 2 *
            |a j - a n| ^ (-s - 1)
            = gapSeq a n * gapSeq a j * |a j - a n| ^ (-s - 1) *
                (cutoffSeq a R n - cutoffSeq a R j) ^ 2 := by ring
        _ ≤ gapSeq a n * gapSeq a j * |a j - a n| ^ (-s - 1) * ((a j - a n) ^ 2 / R ^ 2) := hmul
        _ = gapSeq a n * gapSeq a j * ((a j - a n) ^ 2 / R ^ 2 * (a j - a n) ^ (-s - 1)) := by
              rw [habs]; ring
        _ = R ^ (-2 : ℝ) * gapSeq a n * (gapSeq a j * (a j - a n) ^ (1 - s)) := by
              rw [hrpow_id]; ring
    have hsum_j := (Finset.sum_le_sum hterm_le).trans_eq (Finset.mul_sum (J n) _ _).symm
    have hinner1 := near_inner_sum_le ha hs1 hr_pos hR_pos hratio (hI_prop n hnI).2 hJ
    have hinner2 := integral_rpow_one_sub_le_lt_two hs2 hr_pos hR_pos (gapSeq_pos ha n)
    have hcoeff_nonneg : 0 ≤ R ^ (-2 : ℝ) * gapSeq a n :=
      mul_nonneg (Real.rpow_nonneg hR_pos.le _) (gapSeq_nonneg ha n)
    exact hsum_j.trans (mul_le_mul_of_nonneg_left (hinner1.trans hinner2) hcoeff_nonneg)
  have houter := hsum_sigma.trans (Finset.sum_le_sum fun n hnI ↦ hinner n hnI)
  have hfactor_sum : ∑ n ∈ I, R ^ (-2 : ℝ) * gapSeq a n * ((1 + r) / (2 - s) * R ^ (2 - s)) =
      (R ^ (-2 : ℝ) * ((1 + r) / (2 - s) * R ^ (2 - s))) * ∑ n ∈ I, gapSeq a n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  rw [hfactor_sum] at houter
  have hgaps := sum_gaps_of_abs_lt_three_R ha hR_pos hI_prop
  have h2s_pos : 0 < 2 - s := sub_pos.mpr hs2
  have h1r_pos : 0 < 1 + r := by linarith
  have hcoeff2_nonneg : 0 ≤ R ^ (-2 : ℝ) * ((1 + r) / (2 - s) * R ^ (2 - s)) := by positivity
  have hfinal := houter.trans (mul_le_mul_of_nonneg_left hgaps hcoeff2_nonneg)
  have heq_final : R ^ (-2 : ℝ) * ((1 + r) / (2 - s) * R ^ (2 - s)) * (7 * R) =
      7 * (1 + r) / (2 - s) * R ^ (1 - s) := by
    have hR1 : R = R ^ (1 : ℝ) := (Real.rpow_one R).symm
    calc
      R ^ (-2 : ℝ) * ((1 + r) / (2 - s) * R ^ (2 - s)) * (7 * R)
          = 7 * (1 + r) / (2 - s) * (R ^ (-2 : ℝ) * R ^ (2 - s) * R) := by ring
      _ = 7 * (1 + r) / (2 - s) * (R ^ (-2 : ℝ) * R ^ (2 - s) * R ^ (1 : ℝ)) := by
            conv_lhs => rhs; rhs; rw [hR1]
      _ = 7 * (1 + r) / (2 - s) * R ^ (1 - s) := by
            rw [← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos,
              show (-2 : ℝ) + (2 - s) + 1 = 1 - s by ring]
  exact hfinal.trans_eq heq_final

/-- Near-pair quantitative double-sum bound for $s = 2$. -/
theorem near_sum_le_of_ratio_bound_two {a : ℤ → ℝ} {r R : ℝ}
    (ha : StrictMono a) (hr_pos : 0 < r) (hR_pos : 0 < R)
    (hratio : ∀ k : ℤ, gapSeq a k ≤ r * gapSeq a (k - 1))
    {P : Finset (ℤ × ℤ)}
    (hP : ∀ p ∈ P, p.1 < p.2 ∧ a p.2 - a p.1 ≤ R ∧
      cutoffSeq a R p.1 ≠ cutoffSeq a R p.2)
    {N_bound : ℝ} (hN_bound : ((P.image Prod.fst).card : ℝ) ≤ N_bound) :
    ∑ p ∈ P, gapSeq a p.1 * gapSeq a p.2 *
        (cutoffSeq a R p.1 - cutoffSeq a R p.2) ^ 2 * |a p.2 - a p.1| ^ (-2 - 1 : ℝ) ≤
      7 * (1 + r) / R * max 1 (Real.log ((1 + r) * N_bound / 7)) := by
  classical
  let I : Finset ℤ := P.image Prod.fst
  let J : ℤ → Finset ℤ := fun n ↦ (P.filter fun p ↦ p.1 = n).image Prod.snd
  have hI_prop : ∀ n ∈ I, |a n| < 3 * R ∧ gapSeq a n ≤ R := by
    intro n hn
    obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨h12, hdiff, hne⟩ := hP p hpP
    refine ⟨cutoffSeq_ne_near_loc ha hR_pos h12 hne hdiff, ?_⟩
    have : a (p.1 + 1) ≤ a p.2 := ha.monotone (by omega)
    rw [gapSeq_apply]; linarith
  by_cases hIne : I.Nonempty
  · have hterm_nonneg : ∀ p : ℤ × ℤ, 0 ≤ gapSeq a p.1 * gapSeq a p.2 *
        (cutoffSeq a R p.1 - cutoffSeq a R p.2) ^ 2 * |a p.2 - a p.1| ^ (-2 - 1 : ℝ) := fun p ↦
      mul_nonneg (mul_nonneg (mul_nonneg (gapSeq_nonneg ha p.1) (gapSeq_nonneg ha p.2))
        (sq_nonneg _)) (Real.rpow_nonneg (abs_nonneg _) _)
    have hsum_sigma := sum_pair_fst_le P (fun p ↦ gapSeq a p.1 * gapSeq a p.2 *
        (cutoffSeq a R p.1 - cutoffSeq a R p.2) ^ 2 * |a p.2 - a p.1| ^ (-2 - 1 : ℝ)) hterm_nonneg
    have hinner : ∀ n ∈ I,
        ∑ j ∈ J n, gapSeq a n * gapSeq a j *
            (cutoffSeq a R n - cutoffSeq a R j) ^ 2 * |a j - a n| ^ (-2 - 1 : ℝ) ≤
          R ^ (-2 : ℝ) * (1 + r) * (gapSeq a n * Real.log ((1 + r) * R / gapSeq a n)) := by
      intro n hnI
      have hJ : ∀ j ∈ J n, n < j ∧ a j - a n ≤ R := fun j hj ↦ by
        obtain ⟨p, hp_filt, rfl⟩ := Finset.mem_image.mp hj
        obtain ⟨hpP, hfst⟩ := Finset.mem_filter.mp hp_filt
        subst hfst
        exact ⟨(hP p hpP).1, (hP p hpP).2.1⟩
      have hterm_le : ∀ j ∈ J n,
          gapSeq a n * gapSeq a j * (cutoffSeq a R n - cutoffSeq a R j) ^ 2 *
              |a j - a n| ^ (-2 - 1 : ℝ) ≤
            R ^ (-2 : ℝ) * gapSeq a n * (gapSeq a j * (a j - a n) ^ (1 - (2 : ℝ))) := fun j hj ↦ by
        obtain ⟨hnj, _⟩ := hJ j hj
        have hdiff_pos : 0 < a j - a n := sub_pos.mpr (ha hnj)
        have habs : |a j - a n| = a j - a n := abs_of_pos hdiff_pos
        have hsq := sq_cutoffSeq_sub_le_div_sq hR_pos a n j
        have hfac_nonneg : 0 ≤ gapSeq a n * gapSeq a j * |a j - a n| ^ (-2 - 1 : ℝ) :=
          mul_nonneg (mul_nonneg (gapSeq_nonneg ha n) (gapSeq_nonneg ha j))
            (Real.rpow_nonneg (abs_nonneg _) _)
        have hmul := mul_le_mul_of_nonneg_left hsq hfac_nonneg
        have hrpow_id : (a j - a n) ^ 2 / R ^ 2 * (a j - a n) ^ (-2 - 1 : ℝ) =
            R ^ (-2 : ℝ) * (a j - a n) ^ (1 - (2 : ℝ)) := by
          rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hR_pos.le, Real.rpow_natCast,
            show (a j - a n) ^ 2 = (a j - a n) ^ (2 : ℝ) by norm_cast,
            div_eq_mul_inv, mul_comm ((a j - a n) ^ (2 : ℝ)) (R ^ 2)⁻¹,
            mul_assoc, ← Real.rpow_add hdiff_pos]
          congr 2; ring
        calc
          gapSeq a n * gapSeq a j * (cutoffSeq a R n - cutoffSeq a R j) ^ 2 *
              |a j - a n| ^ (-2 - 1 : ℝ)
              = gapSeq a n * gapSeq a j * |a j - a n| ^ (-2 - 1 : ℝ) *
                  (cutoffSeq a R n - cutoffSeq a R j) ^ 2 := by ring
          _ ≤ gapSeq a n * gapSeq a j * |a j - a n| ^ (-2 - 1 : ℝ) * ((a j - a n) ^ 2 / R ^ 2) :=
                hmul
          _ = gapSeq a n * gapSeq a j *
                ((a j - a n) ^ 2 / R ^ 2 * (a j - a n) ^ (-2 - 1 : ℝ)) := by
                rw [habs]; ring
          _ = R ^ (-2 : ℝ) * gapSeq a n * (gapSeq a j * (a j - a n) ^ (1 - (2 : ℝ))) := by
                rw [hrpow_id]; ring
      have hsum_j := (Finset.sum_le_sum hterm_le).trans_eq (Finset.mul_sum (J n) _ _).symm
      have hinner1 := near_inner_sum_le ha one_lt_two hr_pos hR_pos hratio (hI_prop n hnI).2 hJ
      have hinner2 := integral_rpow_one_sub_eq_two hr_pos hR_pos (gapSeq_pos ha n)
      have hcoeff_nonneg : 0 ≤ R ^ (-2 : ℝ) * gapSeq a n :=
        mul_nonneg (Real.rpow_nonneg hR_pos.le _) (gapSeq_nonneg ha n)
      have hstep := hsum_j.trans
        (mul_le_mul_of_nonneg_left (hinner1.trans_eq hinner2) hcoeff_nonneg)
      exact hstep.trans_eq (by ring)
    have houter := hsum_sigma.trans (Finset.sum_le_sum fun n hnI ↦ hinner n hnI)
    rw [← Finset.mul_sum] at houter
    have hlog_sum := sum_mul_log_div_le_seven_R hIne (fun n _ ↦ gapSeq_pos ha n) hr_pos hR_pos
      (sum_gaps_of_abs_lt_three_R ha hR_pos hI_prop)
    have h1r_pos : 0 < 1 + r := by linarith
    have hI_card_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hIne)
    have hlog_mono : max 1 (Real.log ((1 + r) * (I.card : ℝ) / 7)) ≤
        max 1 (Real.log ((1 + r) * N_bound / 7)) :=
      max_le_max_left 1 (Real.log_le_log (by positivity) (by gcongr))
    have hcoeff_nonneg : 0 ≤ R ^ (-2 : ℝ) * (1 + r) := by positivity
    have hfinal := houter.trans
      (mul_le_mul_of_nonneg_left (hlog_sum.trans (mul_le_mul_of_nonneg_left hlog_mono
        (by positivity))) hcoeff_nonneg)
    have heq_final : R ^ (-2 : ℝ) * (1 + r) *
          (7 * R * max 1 (Real.log ((1 + r) * N_bound / 7))) =
        7 * (1 + r) / R * max 1 (Real.log ((1 + r) * N_bound / 7)) := by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hR_pos.le, Real.rpow_natCast]
      field_simp [hR_pos.ne']
    exact hfinal.trans_eq heq_final
  · have hIempty : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hIne
    have hPempty : P = ∅ := Finset.image_eq_empty.mp hIempty
    rw [hPempty, Finset.sum_empty]
    have hmax_nonneg : 0 ≤ max 1 (Real.log ((1 + r) * N_bound / 7)) := le_max_of_le_left zero_le_one
    have h1r_pos : 0 ≤ 1 + r := by linarith
    positivity

private lemma far_right_inner_sum_le {a : ℤ → ℝ} {s r R : ℝ}
    (ha : StrictMono a) (hs : 1 < s) (hr_pos : 0 < r) (hR_pos : 0 < R)
    (hratio : ∀ k : ℤ, gapSeq a k ≤ r * gapSeq a (k - 1))
    (n : ℤ) {J : Finset ℤ} (hJ : ∀ j ∈ J, n < j ∧ R < a j - a n) :
    ∑ j ∈ J, gapSeq a j * (a j - a n) ^ (-s - 1) ≤ (1 + r) ^ (s + 1) * R ^ (-s) / s := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hp : 0 < s + 1 := by linarith
  have h1r_pos : 0 < 1 + r := by linarith
  by_cases hJne : J.Nonempty
  · let M_idx := J.max' hJne
    have hM_mem : M_idx ∈ J := Finset.max'_mem J hJne
    let M : ℝ := a (M_idx + 1)
    have hM_bound : ∀ j ∈ J, a (j + 1) ≤ M := fun j hj ↦
      ha.monotone (by have := Finset.le_max' J j hj; omega)
    let j₁ := J.min' hJne
    have hj₁_mem : j₁ ∈ J := Finset.min'_mem J hJne
    have hj_ge_R : ∀ j ∈ J, a n + R ≤ a j := fun j hj ↦ by linarith [(hJ j hj).2]
    have ha_R_M : a n + R ≤ M := (hj_ge_R j₁ hj₁_mem).trans
      ((ha (lt_add_one j₁)).le.trans (hM_bound j₁ hj₁_mem))
    have hf_int : ∀ u v : ℝ, a n + R ≤ u → u ≤ v → v ≤ M →
        IntervalIntegrable (fun t : ℝ ↦ (t - a n) ^ (-(s + 1))) MeasureTheory.volume u v :=
      fun u v hau huv _ ↦
        (ContinuousOn.rpow_const (continuousOn_id.sub continuousOn_const) fun t ht ↦ by
          rw [Set.uIcc_of_le huv] at ht
          exact Or.inl (by linarith [hau, ht.1] : t - a n ≠ 0)).intervalIntegrable
    have hnonneg : ∀ t ∈ Set.Icc (a n + R) M, 0 ≤ (t - a n) ^ (-(s + 1)) := fun t ht ↦
      Real.rpow_nonneg (by linarith [ht.1]) _
    have hsum1 : ∑ j ∈ J, gapSeq a j * (a j - a n) ^ (-s - 1) ≤
        (1 + r) ^ (s + 1) * ∑ j ∈ J, ∫ t in a j..a (j + 1), (t - a n) ^ (-(s + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hcmp := gap_mul_dist_rpow_le_integral_right ha hr_pos hp hratio (hJ j hj).1
      simpa only [show -(s + 1) = -s - 1 by ring] using hcmp
    have hsum_int := sum_interval_integral_subset_le ha ha_R_M hf_int hnonneg hj_ge_R hM_bound
    have hint_val : ∫ t in (a n + R)..M, (t - a n) ^ (-(s + 1)) =
        ((M - a n) ^ (1 - (s + 1)) - ((a n + R) - a n) ^ (1 - (s + 1))) / (1 - (s + 1)) :=
      integral_sub_left_rpow_eq (by linarith) (by linarith) ha_R_M
    have h_int_le : ∫ t in (a n + R)..M, (t - a n) ^ (-(s + 1)) ≤ R ^ (-s) / s := by
      rw [hint_val, show (a n + R) - a n = R by ring, show 1 - (s + 1) = -s by ring]
      have hMn : 0 < M - a n := by linarith
      have hpow_pos : 0 ≤ (M - a n) ^ (-s) := Real.rpow_nonneg hMn.le _
      have hdiv_eq : ((M - a n) ^ (-s) - R ^ (-s)) / (-s) = (R ^ (-s) - (M - a n) ^ (-s)) / s := by
        field_simp [hs0.ne']; ring
      rw [hdiv_eq]
      exact div_le_div_of_nonneg_right (by linarith) hs0.le
    calc
      ∑ j ∈ J, gapSeq a j * (a j - a n) ^ (-s - 1)
          ≤ (1 + r) ^ (s + 1) * ∑ j ∈ J, ∫ t in a j..a (j + 1), (t - a n) ^ (-(s + 1)) := hsum1
      _ ≤ (1 + r) ^ (s + 1) * ∫ t in (a n + R)..M, (t - a n) ^ (-(s + 1)) :=
            mul_le_mul_of_nonneg_left hsum_int (by positivity)
      _ ≤ (1 + r) ^ (s + 1) * (R ^ (-s) / s) := mul_le_mul_of_nonneg_left h_int_le (by positivity)
      _ = (1 + r) ^ (s + 1) * R ^ (-s) / s := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hJne, Finset.sum_empty]; positivity

private lemma far_left_inner_sum_le {a : ℤ → ℝ} {s r R : ℝ}
    (ha : StrictMono a) (hs : 1 < s) (hr_pos : 0 < r) (hR_pos : 0 < R)
    (hratio : ∀ k : ℤ, r⁻¹ * gapSeq a (k - 1) ≤ gapSeq a k ∧ gapSeq a k ≤ r * gapSeq a (k - 1))
    (j : ℤ) {I : Finset ℤ} (hI : ∀ n ∈ I, n < j ∧ R < a j - a n) :
    ∑ n ∈ I, gapSeq a n * (a j - a n) ^ (-s - 1) ≤
      r * (1 + r) ^ (s + 1) * R ^ (-s) / s := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hp : 0 < s + 1 := by linarith
  have h1r_pos : 0 < 1 + r := by linarith
  by_cases hIne : I.Nonempty
  · let m_idx := I.min' hIne
    have hm_mem : m_idx ∈ I := Finset.min'_mem I hIne
    let L : ℝ := a (m_idx - 1)
    have hL_bound : ∀ n ∈ I, L ≤ a (n - 1) := fun n hn ↦
      ha.monotone (by have := Finset.min'_le I n hn; omega)
    let n₁ := I.max' hIne
    have hn₁_mem : n₁ ∈ I := Finset.max'_mem I hIne
    have hn_le_R : ∀ n ∈ I, a n ≤ a j - R := fun n hn ↦ by linarith [(hI n hn).2]
    have hL_R : L ≤ a j - R := (hL_bound n₁ hn₁_mem).trans
      ((ha (sub_one_lt n₁)).le.trans (hn_le_R n₁ hn₁_mem))
    have hf_int : ∀ u v : ℝ, L ≤ u → u ≤ v → v ≤ a j - R →
        IntervalIntegrable (fun t : ℝ ↦ (a j - t) ^ (-(s + 1))) MeasureTheory.volume u v :=
      fun u v _ huv hvR ↦
        (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun t ht ↦ by
          rw [Set.uIcc_of_le huv] at ht
          exact Or.inl (by linarith [hvR, ht.2] : a j - t ≠ 0)).intervalIntegrable
    have hnonneg : ∀ t ∈ Set.Icc L (a j - R), 0 ≤ (a j - t) ^ (-(s + 1)) := fun t ht ↦
      Real.rpow_nonneg (by linarith [ht.2]) _
    have hsum1 : ∑ n ∈ I, gapSeq a n * (a j - a n) ^ (-s - 1) ≤
        r * (1 + r) ^ (s + 1) * ∑ n ∈ I, ∫ t in a (n - 1)..a n, (a j - t) ^ (-(s + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hcmp := gap_mul_dist_rpow_le_integral_left ha hr_pos hp hratio (hI n hn).1
      simpa only [show -(s + 1) = -s - 1 by ring] using hcmp
    have hsum_int := sum_interval_integral_prev_subset_le ha hL_R hf_int hnonneg hL_bound hn_le_R
    have hint_val : ∫ t in L..(a j - R), (a j - t) ^ (-(s + 1)) =
        ((a j - L) ^ (1 - (s + 1)) - (a j - (a j - R)) ^ (1 - (s + 1))) / (1 - (s + 1)) :=
      integral_right_sub_rpow_eq (by linarith) hL_R (by linarith)
    have h_int_le : ∫ t in L..(a j - R), (a j - t) ^ (-(s + 1)) ≤ R ^ (-s) / s := by
      rw [hint_val, show a j - (a j - R) = R by ring, show 1 - (s + 1) = -s by ring]
      have hLj : 0 < a j - L := by linarith
      have hpow_pos : 0 ≤ (a j - L) ^ (-s) := Real.rpow_nonneg hLj.le _
      have hdiv_eq : ((a j - L) ^ (-s) - R ^ (-s)) / (-s) = (R ^ (-s) - (a j - L) ^ (-s)) / s := by
        field_simp [hs0.ne']; ring
      rw [hdiv_eq]
      exact div_le_div_of_nonneg_right (by linarith) hs0.le
    calc
      ∑ n ∈ I, gapSeq a n * (a j - a n) ^ (-s - 1)
          ≤ r * (1 + r) ^ (s + 1) * ∑ n ∈ I, ∫ t in a (n - 1)..a n, (a j - t) ^ (-(s + 1)) := hsum1
      _ ≤ r * (1 + r) ^ (s + 1) * ∫ t in L..(a j - R), (a j - t) ^ (-(s + 1)) :=
            mul_le_mul_of_nonneg_left hsum_int (by positivity)
      _ ≤ r * (1 + r) ^ (s + 1) * (R ^ (-s) / s) :=
            mul_le_mul_of_nonneg_left h_int_le (by positivity)
      _ = r * (1 + r) ^ (s + 1) * R ^ (-s) / s := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hIne, Finset.sum_empty]; positivity

private lemma sum_gaps_of_abs_lt_two_R {a : ℤ → ℝ} (ha : StrictMono a) {r R : ℝ}
    (hr_pos : 0 < r) (hratio : ∀ k : ℤ, gapSeq a k ≤ r * gapSeq a (k - 1))
    {I S : Finset ℤ} (hIS : I ⊆ S) (hS : ∀ n ∈ S, |a n| < 2 * R) (hS_card : 2 ≤ S.card) :
    ∑ n ∈ I, gapSeq a n ≤ 4 * (1 + r) * R := by
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  let m := S.min' hS_ne
  let M := S.max' hS_ne
  have hmS : m ∈ S := Finset.min'_mem S hS_ne
  have hMS : M ∈ S := Finset.max'_mem S hS_ne
  have hm_lt_M : m < M := by
    have hle : m ≤ M := Finset.min'_le S M hMS
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hcard1 : S.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by
      have hx1 : m ≤ x := Finset.min'_le S x hx
      have hx2 : x ≤ M := Finset.le_max' S x hx
      have hy1 : m ≤ y := Finset.min'_le S y hy
      have hy2 : y ≤ M := Finset.le_max' S y hy
      omega
    omega
  have hsum_sub : ∑ n ∈ I, gapSeq a n ≤ ∑ n ∈ Finset.Icc m M, gapSeq a n :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun n hn ↦ Finset.mem_Icc.mpr ⟨Finset.min'_le S n (hIS hn), Finset.le_max' S n (hIS hn)⟩)
      (fun _ _ _ ↦ gapSeq_nonneg ha _)
  have htel : ∑ n ∈ Finset.Icc m M, gapSeq a n = a (M + 1) - a m := by
    let k : ℕ := Int.toNat (M + 1 - m)
    have hk : (m + k : ℤ) = M + 1 := by omega
    have hIcc_eq : Finset.Icc m M = (Finset.range k).image (fun i : ℕ ↦ m + i) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨Int.toNat (n - m), by omega, by omega⟩,
        fun ⟨i, hi, heq⟩ ↦ by subst heq; constructor <;> omega⟩
    rw [hIcc_eq, Finset.sum_image (fun x _ y _ hxy ↦ by omega)]
    have hsum_range : ∑ i ∈ Finset.range k, gapSeq a (m + i) = a (m + k) - a m := by
      induction k with
      | zero => simp
      | succ t ih =>
        rw [Finset.sum_range_succ, ih, gapSeq_apply,
          show (m + (t : ℤ) + 1 : ℤ) = m + ((t + 1 : ℕ) : ℤ) by push_cast; ring]
        ring
    rw [hsum_range, hk]
  have hm_gt : -2 * R < a m := by linarith [(abs_lt.mp (hS m hmS)).1]
  have hM_lt : a M < 2 * R := (abs_lt.mp (hS M hMS)).2
  have hdiff : a M - a m < 4 * R := by linarith
  have hgM1_le : gapSeq a (M - 1) ≤ a M - a m := by
    have : a m ≤ a (M - 1) := ha.monotone (by omega)
    rw [gapSeq_apply, show M - 1 + 1 = M by omega]; linarith
  have hgM_le : gapSeq a M ≤ r * (a M - a m) :=
    (hratio M).trans (mul_le_mul_of_nonneg_left hgM1_le hr_pos.le)
  have hgM_lt : gapSeq a M ≤ 4 * r * R := by
    calc
      gapSeq a M ≤ r * (a M - a m) := hgM_le
      _ ≤ r * (4 * R) := mul_le_mul_of_nonneg_left hdiff.le hr_pos.le
      _ = 4 * r * R := by ring
  have hfinal : a (M + 1) - a m = (a M - a m) + gapSeq a M := by rw [gapSeq_apply]; ring
  linarith

/-- Far-pair quantitative double-sum bound for $s > 1$. -/
theorem far_sum_le_of_ratio_bound {a : ℤ → ℝ} {s r R : ℝ}
    (ha : StrictMono a) (hs : 1 < s) (hr_pos : 0 < r) (hR_pos : 0 < R)
    (hratio : ∀ k : ℤ, r⁻¹ * gapSeq a (k - 1) ≤ gapSeq a k ∧ gapSeq a k ≤ r * gapSeq a (k - 1))
    {S : Finset ℤ} (hS : ∀ n ∈ S, |a n| < 2 * R) (hS_card : 2 ≤ S.card)
    {P : Finset (ℤ × ℤ)}
    (hP : ∀ p ∈ P, p.1 < p.2 ∧ R < a p.2 - a p.1 ∧
      cutoffSeq a R p.1 ≠ cutoffSeq a R p.2)
    (hP_loc : ∀ p ∈ P, p.1 ∈ S ∨ p.2 ∈ S) :
    ∑ p ∈ P, gapSeq a p.1 * gapSeq a p.2 *
        (cutoffSeq a R p.1 - cutoffSeq a R p.2) ^ 2 * |a p.2 - a p.1| ^ (-s - 1) ≤
      4 * (1 + r) ^ (s + 3) / s * R ^ (1 - s) := by
  classical
  let P₁ := P.filter fun p ↦ p.1 ∈ S
  let P₂ := P.filter fun p ↦ p.2 ∈ S
  have hP_sub : P ⊆ P₁ ∪ P₂ := fun p hp ↦ by
    rcases hP_loc p hp with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h2⟩)
  have hterm_nonneg : ∀ p : ℤ × ℤ, 0 ≤ gapSeq a p.1 * gapSeq a p.2 *
      (cutoffSeq a R p.1 - cutoffSeq a R p.2) ^ 2 * |a p.2 - a p.1| ^ (-s - 1) := fun p ↦
    mul_nonneg (mul_nonneg (mul_nonneg (gapSeq_nonneg ha p.1) (gapSeq_nonneg ha p.2))
      (sq_nonneg _)) (Real.rpow_nonneg (abs_nonneg _) _)
  have hsplit : ∑ p ∈ P, gapSeq a p.1 * gapSeq a p.2 *
        (cutoffSeq a R p.1 - cutoffSeq a R p.2) ^ 2 * |a p.2 - a p.1| ^ (-s - 1) ≤
      (∑ p ∈ P₁, gapSeq a p.1 * gapSeq a p.2 *
          (cutoffSeq a R p.1 - cutoffSeq a R p.2) ^ 2 * |a p.2 - a p.1| ^ (-s - 1)) +
        (∑ p ∈ P₂, gapSeq a p.1 * gapSeq a p.2 *
          (cutoffSeq a R p.1 - cutoffSeq a R p.2) ^ 2 * |a p.2 - a p.1| ^ (-s - 1)) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hP_sub (fun p _ _ ↦ hterm_nonneg p)).trans
      (finset_sum_union_le P₁ P₂ _ (fun p _ ↦ hterm_nonneg p))
  -- First sum: group by `n = p.1 ∈ S`
  let I₁ := P₁.image Prod.fst
  let J₁ : ℤ → Finset ℤ := fun n ↦ (P₁.filter fun p ↦ p.1 = n).image Prod.snd
  have hI₁_sub : I₁ ⊆ S := fun n hn ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
    exact (Finset.mem_filter.mp hp).2
  have hS₁_le : ∑ p ∈ P₁, gapSeq a p.1 * gapSeq a p.2 *
        (cutoffSeq a R p.1 - cutoffSeq a R p.2) ^ 2 * |a p.2 - a p.1| ^ (-s - 1) ≤
      (4 * (1 + r) * R) * ((1 + r) ^ (s + 1) * R ^ (-s) / s) := by
    have hsig := sum_pair_fst_le P₁ (fun p ↦ gapSeq a p.1 * gapSeq a p.2 *
        (cutoffSeq a R p.1 - cutoffSeq a R p.2) ^ 2 * |a p.2 - a p.1| ^ (-s - 1)) hterm_nonneg
    have hinner : ∀ n ∈ I₁,
        ∑ j ∈ J₁ n, gapSeq a n * gapSeq a j *
            (cutoffSeq a R n - cutoffSeq a R j) ^ 2 * |a j - a n| ^ (-s - 1) ≤
          gapSeq a n * ((1 + r) ^ (s + 1) * R ^ (-s) / s) := fun n _ ↦ by
      have hJ : ∀ j ∈ J₁ n, n < j ∧ R < a j - a n := fun j hj ↦ by
        obtain ⟨p, hp_f, rfl⟩ := Finset.mem_image.mp hj
        obtain ⟨hp1, hfst⟩ := Finset.mem_filter.mp hp_f
        have hpP := (Finset.mem_filter.mp hp1).1
        subst hfst
        exact ⟨(hP p hpP).1, (hP p hpP).2.1⟩
      have hterm_le : ∀ j ∈ J₁ n,
          gapSeq a n * gapSeq a j * (cutoffSeq a R n - cutoffSeq a R j) ^ 2 *
              |a j - a n| ^ (-s - 1) ≤
            gapSeq a n * (gapSeq a j * (a j - a n) ^ (-s - 1)) := fun j hj ↦ by
        obtain ⟨hnj, _⟩ := hJ j hj
        have habs : |a j - a n| = a j - a n := abs_of_pos (sub_pos.mpr (ha hnj))
        have hsq := sq_cutoffSeq_sub_le_one a R n j
        have hfac : 0 ≤ gapSeq a n * gapSeq a j * |a j - a n| ^ (-s - 1) :=
          mul_nonneg (mul_nonneg (gapSeq_nonneg ha n) (gapSeq_nonneg ha j))
            (Real.rpow_nonneg (abs_nonneg _) _)
        calc
          gapSeq a n * gapSeq a j * (cutoffSeq a R n - cutoffSeq a R j) ^ 2 *
              |a j - a n| ^ (-s - 1)
              = gapSeq a n * gapSeq a j * |a j - a n| ^ (-s - 1) *
                  (cutoffSeq a R n - cutoffSeq a R j) ^ 2 := by ring
          _ ≤ gapSeq a n * gapSeq a j * |a j - a n| ^ (-s - 1) * 1 :=
                mul_le_mul_of_nonneg_left hsq hfac
          _ = gapSeq a n * (gapSeq a j * (a j - a n) ^ (-s - 1)) := by rw [habs]; ring
      have hsum_j := (Finset.sum_le_sum hterm_le).trans_eq (Finset.mul_sum (J₁ n) _ _).symm
      exact hsum_j.trans (mul_le_mul_of_nonneg_left
        (far_right_inner_sum_le ha hs hr_pos hR_pos (fun k ↦ (hratio k).2) n hJ)
        (gapSeq_nonneg ha n))
    have houter := hsig.trans (Finset.sum_le_sum fun n hn ↦ hinner n hn)
    rw [← Finset.sum_mul] at houter
    have hgaps := sum_gaps_of_abs_lt_two_R ha hr_pos (fun k ↦ (hratio k).2) hI₁_sub
      hS hS_card
    have hs0 : 0 < s := zero_lt_one.trans hs
    exact houter.trans (mul_le_mul_of_nonneg_right hgaps (by positivity))
  -- Second sum: group by `j = p.2 ∈ S`
  let J₂ := P₂.image Prod.snd
  let I₂ : ℤ → Finset ℤ := fun j ↦ (P₂.filter fun p ↦ p.2 = j).image Prod.fst
  have hJ₂_sub : J₂ ⊆ S := fun j hj ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
    exact (Finset.mem_filter.mp hp).2
  have hS₂_le : ∑ p ∈ P₂, gapSeq a p.1 * gapSeq a p.2 *
        (cutoffSeq a R p.1 - cutoffSeq a R p.2) ^ 2 * |a p.2 - a p.1| ^ (-s - 1) ≤
      (4 * (1 + r) * R) * (r * (1 + r) ^ (s + 1) * R ^ (-s) / s) := by
    have hmap := sum_pair_snd_le P₂ (fun p ↦ gapSeq a p.1 * gapSeq a p.2 *
        (cutoffSeq a R p.1 - cutoffSeq a R p.2) ^ 2 * |a p.2 - a p.1| ^ (-s - 1)) hterm_nonneg
    have hinner : ∀ j ∈ J₂,
        ∑ n ∈ I₂ j, gapSeq a n * gapSeq a j *
            (cutoffSeq a R n - cutoffSeq a R j) ^ 2 * |a j - a n| ^ (-s - 1) ≤
          gapSeq a j * (r * (1 + r) ^ (s + 1) * R ^ (-s) / s) := fun j _ ↦ by
      have hI : ∀ n ∈ I₂ j, n < j ∧ R < a j - a n := fun n hn ↦ by
        obtain ⟨p, hp_f, rfl⟩ := Finset.mem_image.mp hn
        obtain ⟨hp2, hsnd⟩ := Finset.mem_filter.mp hp_f
        have hpP := (Finset.mem_filter.mp hp2).1
        subst hsnd
        exact ⟨(hP p hpP).1, (hP p hpP).2.1⟩
      have hterm_le : ∀ n ∈ I₂ j,
          gapSeq a n * gapSeq a j * (cutoffSeq a R n - cutoffSeq a R j) ^ 2 *
              |a j - a n| ^ (-s - 1) ≤
            gapSeq a j * (gapSeq a n * (a j - a n) ^ (-s - 1)) := fun n hn ↦ by
        obtain ⟨hnj, _⟩ := hI n hn
        have habs : |a j - a n| = a j - a n := abs_of_pos (sub_pos.mpr (ha hnj))
        have hsq := sq_cutoffSeq_sub_le_one a R n j
        have hfac : 0 ≤ gapSeq a n * gapSeq a j * |a j - a n| ^ (-s - 1) :=
          mul_nonneg (mul_nonneg (gapSeq_nonneg ha n) (gapSeq_nonneg ha j))
            (Real.rpow_nonneg (abs_nonneg _) _)
        calc
          gapSeq a n * gapSeq a j * (cutoffSeq a R n - cutoffSeq a R j) ^ 2 *
              |a j - a n| ^ (-s - 1)
              = gapSeq a n * gapSeq a j * |a j - a n| ^ (-s - 1) *
                  (cutoffSeq a R n - cutoffSeq a R j) ^ 2 := by ring
          _ ≤ gapSeq a n * gapSeq a j * |a j - a n| ^ (-s - 1) * 1 :=
                mul_le_mul_of_nonneg_left hsq hfac
          _ = gapSeq a j * (gapSeq a n * (a j - a n) ^ (-s - 1)) := by rw [habs]; ring
      have hsum_n := (Finset.sum_le_sum hterm_le).trans_eq (Finset.mul_sum (I₂ j) _ _).symm
      exact hsum_n.trans (mul_le_mul_of_nonneg_left
        (far_left_inner_sum_le ha hs hr_pos hR_pos hratio j hI) (gapSeq_nonneg ha j))
    have houter := hmap.trans (Finset.sum_le_sum fun j hj ↦ hinner j hj)
    rw [← Finset.sum_mul] at houter
    have hgaps := sum_gaps_of_abs_lt_two_R ha hr_pos (fun k ↦ (hratio k).2) hJ₂_sub
      hS hS_card
    have hs0 : 0 < s := zero_lt_one.trans hs
    exact houter.trans (mul_le_mul_of_nonneg_right hgaps (by positivity))
  have hs0 : 0 < s := zero_lt_one.trans hs
  have h1r_pos : 0 < 1 + r := by linarith
  have hcombine : (4 * (1 + r) * R) * ((1 + r) ^ (s + 1) * R ^ (-s) / s) +
        (4 * (1 + r) * R) * (r * (1 + r) ^ (s + 1) * R ^ (-s) / s) =
      4 * (1 + r) ^ (s + 3) / s * R ^ (1 - s) := by
    have h1 : (1 + r) * (1 + r) ^ (s + 1) * (1 + r) = (1 + r) ^ (s + 3) := by
      have hp1 : 1 + r = (1 + r) ^ (1 : ℝ) := (Real.rpow_one _).symm
      calc
        (1 + r) * (1 + r) ^ (s + 1) * (1 + r)
            = (1 + r) ^ (1 : ℝ) * ((1 + r) ^ (s + 1) * (1 + r)) := by
              rw [mul_assoc]; conv_lhs => lhs; rw [hp1]
        _ = (1 + r) ^ (1 : ℝ) * ((1 + r) ^ (s + 1) * (1 + r) ^ (1 : ℝ)) := by
              conv_lhs => rhs; rhs; rw [hp1]
        _ = (1 + r) ^ (s + 3) := by
              rw [← mul_assoc, ← Real.rpow_add h1r_pos, ← Real.rpow_add h1r_pos,
                show (1 : ℝ) + (s + 1) + 1 = s + 3 by ring]
    have h2 : R * R ^ (-s) = R ^ (1 - s) := by
      have hpR : R = R ^ (1 : ℝ) := (Real.rpow_one _).symm
      calc
        R * R ^ (-s) = R ^ (1 : ℝ) * R ^ (-s) := by conv_lhs => lhs; rw [hpR]
        _ = R ^ (1 - s) := by rw [← Real.rpow_add hR_pos, show (1 : ℝ) + (-s) = 1 - s by ring]
    calc
      (4 * (1 + r) * R) * ((1 + r) ^ (s + 1) * R ^ (-s) / s) +
          (4 * (1 + r) * R) * (r * (1 + r) ^ (s + 1) * R ^ (-s) / s)
          = 4 * ((1 + r) * (1 + r) ^ (s + 1) * (1 + r)) / s * (R * R ^ (-s)) := by ring
      _ = 4 * (1 + r) ^ (s + 3) / s * R ^ (1 - s) := by rw [h1, h2]
  exact hsplit.trans ((add_le_add hS₁_le hS₂_le).trans_eq hcombine)

end Papers.arxiv_2610_06944
