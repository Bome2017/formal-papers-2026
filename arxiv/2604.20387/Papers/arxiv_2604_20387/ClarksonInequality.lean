module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Meyer, "A sharp $p$-subadditive bound
   for the $l_p$ Hausdorff distance from convex hull", arXiv:2604.20387 (v2),
   https://arxiv.org/abs/2604.20387v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2604_20387.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Analysis.InnerProductSpace.Clarkson

/-!
# Clarkson's Inequality on $\mathbb{R}$, $\ell_p$, and $\mathbb{R}^n$

Scalar, sequence-space $\ell_p$, and finite-dimensional `lpNorm` formulations of Clarkson's
inequality for $1 \le p < \infty$ under standard Lean axioms for Mark Meyer, *A sharp
$p$-subadditive bound for the $\ell_p$ Hausdorff distance from convex hull* (`arXiv:2604.20387v2`):

1. **Scalar Clarkson inequality (`clarkson_inequality_real`,
   `clarkson_inequality_real_unscaled`)**: for $1 \le p < \infty$ and $a, b \in \mathbb{R}$,
   $|(a + b)/2|^p + |(a - b)/2|^p \le \max\{2^{1-p}, 2^{-1}\} (|a|^p + |b|^p)$ and
   $|a + b|^p + |a - b|^p \le \max\{2, 2^{p-1}\} (|a|^p + |b|^p)$.
2. **Sequence-space $\ell_p$ Clarkson inequality (`clarkson_inequality_lp`,
   `clarkson_inequality_lp_inv_two`, `clarkson_inequality_lp_unscaled`)**: for any index type
   $\iota$, $1 \le p < \infty$, and $u, v \in \ell_p(\iota, \mathbb{R})$,
   $\|(u + v)/2\|_p^p + \|(u - v)/2\|_p^p \le \max\{2^{1-p}, 2^{-1}\} (\|u\|_p^p + \|v\|_p^p)$.
3. **Finite-dimensional `lpNorm` Clarkson inequality (`clarkson_inequality_lpNorm`,
   `clarkson_inequality_lpNorm_one_div_two`, `clarkson_inequality_lpNorm_unscaled`)**: both the
   midpoint-scaled and unscaled $\ell_p$ Clarkson bounds on `EuclideanSpace ℝ (Fin n)`.

## Main declarations

- `Papers.arxiv_2604_20387.clarkson_inequality_real`
- `Papers.arxiv_2604_20387.clarkson_inequality_real_unscaled`
- `Papers.arxiv_2604_20387.clarkson_inequality_lp`
- `Papers.arxiv_2604_20387.clarkson_inequality_lp_inv_two`
- `Papers.arxiv_2604_20387.clarkson_inequality_lp_unscaled`
- `Papers.arxiv_2604_20387.clarkson_inequality_lpNorm`
- `Papers.arxiv_2604_20387.clarkson_inequality_lpNorm_one_div_two`
- `Papers.arxiv_2604_20387.clarkson_inequality_lpNorm_unscaled`

## Source correspondence

Source file: `generalized_measure/v2_main.tex`.

- Section 2, proof of Lemma 2.5 `\label{lemma:triangle_lemma}` (lines 294–298, citing Clarkson's
  inequality): `clarkson_inequality_real`, `clarkson_inequality_real_unscaled`,
  `clarkson_inequality_lp`, `clarkson_inequality_lp_inv_two`, `clarkson_inequality_lp_unscaled`,
  `clarkson_inequality_lpNorm`, `clarkson_inequality_lpNorm_one_div_two`,
  `clarkson_inequality_lpNorm_unscaled`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2604_20387

open Set Finset
open scoped ENNReal

/-! ### 1. Scalar Clarkson inequality -/

private lemma rpow_add_le_add_rpow_of_le_one {r x y : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : (x + y) ^ r ≤ x ^ r + y ^ r := by
  by_cases hxy : x + y = 0
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    subst hx0 hy0
    simp [Real.zero_rpow hr0.ne']
  · have hpos : 0 < x + y := lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm hxy)
    have hunit : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → t ≤ t ^ r := by
      intro t ht0 ht1
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · simp [Real.zero_rpow hr0.ne']
      · calc t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
          _ ≤ t ^ r := Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 hr1
    have ht1 : x / (x + y) ≤ (x / (x + y)) ^ r :=
      hunit (div_nonneg hx hpos.le) ((div_le_one hpos).mpr (by linarith))
    have ht2 : y / (x + y) ≤ (y / (x + y)) ^ r :=
      hunit (div_nonneg hy hpos.le) ((div_le_one hpos).mpr (by linarith))
    have hsum1 : x / (x + y) + y / (x + y) = 1 := by
      rw [← add_div, div_self hpos.ne']
    have hmul := mul_le_mul_of_nonneg_right (add_le_add ht1 ht2) (Real.rpow_nonneg hpos.le r)
    rw [hsum1, one_mul, add_mul, Real.div_rpow hx hpos.le, Real.div_rpow hy hpos.le,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hpos r).ne',
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hpos r).ne'] at hmul
    exact hmul

private lemma sq_rpow_half_eq_abs_rpow (x p : ℝ) : (x ^ 2) ^ (p / 2) = |x| ^ p := by
  calc (x ^ 2) ^ (p / 2) = (|x| ^ (2 : ℝ)) ^ (p / 2) := by
        rw [← sq_abs, Real.rpow_two]
    _ = |x| ^ ((2 : ℝ) * (p / 2)) := (Real.rpow_mul (abs_nonneg x) 2 (p / 2)).symm
    _ = |x| ^ p := by ring_nf

private lemma max_two_rpow_div_two_rpow (p : ℝ) :
    max 2 ((2 : ℝ) ^ (p - 1)) / (2 : ℝ) ^ p = max ((2 : ℝ) ^ (1 - p)) ((2 : ℝ)⁻¹) := by
  have h2p_pos : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos two_pos p
  have hdiv1 : (2 : ℝ) / (2 : ℝ) ^ p = (2 : ℝ) ^ (1 - p) := by
    rw [show (1 - p : ℝ) = 1 + (-p) by ring, Real.rpow_add two_pos, Real.rpow_one,
      Real.rpow_neg two_pos.le, div_eq_mul_inv]
  have hdiv2 : (2 : ℝ) ^ (p - 1) / (2 : ℝ) ^ p = (2 : ℝ)⁻¹ := by
    rw [div_eq_mul_inv, ← Real.rpow_neg two_pos.le, ← Real.rpow_add two_pos,
      show p - 1 + -p = (-1 : ℝ) by ring, Real.rpow_neg_one]
  rcases le_total (2 : ℝ) ((2 : ℝ) ^ (p - 1)) with hle | hle
  · have hdiv_le : (2 : ℝ) / (2 : ℝ) ^ p ≤ (2 : ℝ) ^ (p - 1) / (2 : ℝ) ^ p :=
      div_le_div_of_nonneg_right hle h2p_pos.le
    rw [max_eq_right hle, hdiv2, max_eq_right (by rwa [← hdiv1, ← hdiv2])]
  · have hdiv_le : (2 : ℝ) ^ (p - 1) / (2 : ℝ) ^ p ≤ (2 : ℝ) / (2 : ℝ) ^ p :=
      div_le_div_of_nonneg_right hle h2p_pos.le
    rw [max_eq_left hle, hdiv1, max_eq_left (by rwa [← hdiv1, ← hdiv2])]

/-- **Unscaled scalar Clarkson inequality**: for $1 \le p < \infty$ and $a, b \in \mathbb{R}$,
$|a + b|^p + |a - b|^p \le \max\{2, 2^{p - 1}\} (|a|^p + |b|^p)$. -/
theorem clarkson_inequality_real_unscaled {p : ℝ} (hp : 1 ≤ p) (a b : ℝ) :
    |a + b| ^ p + |a - b| ^ p ≤ max 2 ((2 : ℝ) ^ (p - 1)) * (|a| ^ p + |b| ^ p) := by
  rcases le_or_gt 2 p with hp2 | hp2
  · have htau := TauCeti.norm_add_rpow_add_norm_sub_rpow_le (E := ℝ) hp2 a b
    simp only [Real.norm_eq_abs] at htau
    have hmax : max 2 ((2 : ℝ) ^ (p - 1)) = (2 : ℝ) ^ (p - 1) := by
      apply max_eq_right
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ (p - 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rwa [hmax]
  · set r : ℝ := p / 2
    have hr0 : 0 < r := by positivity
    have hr1 : r ≤ 1 := by dsimp [r]; linarith
    have hconc := (Real.concaveOn_rpow hr0.le hr1).2
      (show (a + b) ^ 2 ∈ Set.Ici (0 : ℝ) from sq_nonneg _)
      (show (a - b) ^ 2 ∈ Set.Ici (0 : ℝ) from sq_nonneg _)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hconc
    have hpar : (1 / 2 : ℝ) * (a + b) ^ 2 + (1 / 2 : ℝ) * (a - b) ^ 2 = a ^ 2 + b ^ 2 := by ring
    rw [hpar] at hconc
    have hsub := rpow_add_le_add_rpow_of_le_one hr0 hr1 (sq_nonneg a) (sq_nonneg b)
    have hcomb : (1 / 2 : ℝ) * ((a + b) ^ 2) ^ r + (1 / 2 : ℝ) * ((a - b) ^ 2) ^ r ≤
        (a ^ 2) ^ r + (b ^ 2) ^ r := hconc.trans hsub
    dsimp only [r] at hcomb
    rw [sq_rpow_half_eq_abs_rpow (a + b) p, sq_rpow_half_eq_abs_rpow (a - b) p,
      sq_rpow_half_eq_abs_rpow a p, sq_rpow_half_eq_abs_rpow b p] at hcomb
    have hmax : max 2 ((2 : ℝ) ^ (p - 1)) = 2 := by
      apply max_eq_left
      calc (2 : ℝ) ^ (p - 1) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    rw [hmax]
    linarith

/-- **Scalar Clarkson inequality**: for $1 \le p < \infty$ and $a, b \in \mathbb{R}$,
$|(a + b) / 2|^p + |(a - b) / 2|^p \le \max\{2^{1 - p}, 2^{-1}\} (|a|^p + |b|^p)$. -/
theorem clarkson_inequality_real {p : ℝ} (hp : 1 ≤ p) (a b : ℝ) :
    |(a + b) / 2| ^ p + |(a - b) / 2| ^ p ≤
      max ((2 : ℝ) ^ (1 - p)) ((2 : ℝ)⁻¹) * (|a| ^ p + |b| ^ p) := by
  have h2p_pos : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos two_pos p
  have hdiv_term : ∀ x : ℝ, |x / 2| ^ p = |x| ^ p / (2 : ℝ) ^ p := fun x ↦ by
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num, Real.div_rpow (abs_nonneg x) two_pos.le]
  rw [hdiv_term (a + b), hdiv_term (a - b), ← add_div, ← max_two_rpow_div_two_rpow p,
    div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (clarkson_inequality_real_unscaled hp a b) h2p_pos.le

/-! ### 2. Sequence-space $\ell_p$ Clarkson inequality -/

private lemma lp_norm_rpow_ofReal {ι : Type*} {p : ℝ} (hp : 1 ≤ p)
    (x : lp (fun _ : ι ↦ ℝ) (ENNReal.ofReal p)) :
    ‖x‖ ^ p = ∑' i : ι, |x i| ^ p := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have h := lp.norm_rpow_eq_tsum (p := ENNReal.ofReal p) (by rw [htoReal]; exact hp_pos) x
  rwa [htoReal] at h

private lemma lp_summable_abs_rpow {ι : Type*} {p : ℝ} (hp : 1 ≤ p)
    (x : lp (fun _ : ι ↦ ℝ) (ENNReal.ofReal p)) :
    Summable (fun i : ι ↦ |x i| ^ p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  simpa [htoReal, Real.norm_eq_abs] using x.2.summable (by rw [htoReal]; exact hp_pos)

/-- **Unscaled $\ell_p$ Clarkson inequality**: for any index type $\iota$, $1 \le p < \infty$,
and $u, v \in \ell_p$, $\|u + v\|_p^p + \|u - v\|_p^p \le \max\{2, 2^{p - 1}\} (\|u\|_p^p +
\|v\|_p^p)$. -/
theorem clarkson_inequality_lp_unscaled {ι : Type*} {p : ℝ} (hp : 1 ≤ p)
    (u v : lp (fun _ : ι ↦ ℝ) (ENNReal.ofReal p)) :
    ‖u + v‖ ^ p + ‖u - v‖ ^ p ≤ max 2 ((2 : ℝ) ^ (p - 1)) * (‖u‖ ^ p + ‖v‖ ^ p) := by
  rw [lp_norm_rpow_ofReal hp (u + v), lp_norm_rpow_ofReal hp (u - v),
    lp_norm_rpow_ofReal hp u, lp_norm_rpow_ofReal hp v,
    ← (lp_summable_abs_rpow hp (u + v)).tsum_add (lp_summable_abs_rpow hp (u - v)),
    ← (lp_summable_abs_rpow hp u).tsum_add (lp_summable_abs_rpow hp v),
    ← tsum_mul_left]
  refine ((lp_summable_abs_rpow hp (u + v)).add (lp_summable_abs_rpow hp (u - v))).tsum_le_tsum
    (fun i ↦ ?_)
    (((lp_summable_abs_rpow hp u).add (lp_summable_abs_rpow hp v)).mul_left _)
  simpa [lp.coeFn_add, lp.coeFn_sub, Pi.add_apply, Pi.sub_apply] using
    clarkson_inequality_real_unscaled hp (u i) (v i)

/-- **Sequence-space $\ell_p$ Clarkson inequality** (used in the proof of Lemma 2.5
`\label{lemma:triangle_lemma}`, `v2_main.tex:294-298`, `arXiv:2604.20387v2`): for any index type
$\iota$, $1 \le p < \infty$, and $u, v \in \ell_p$,
$\|(u + v) / 2\|_p^p + \|(u - v) / 2\|_p^p \le \max\{2^{1 - p}, 2^{-1}\} (\|u\|_p^p + \|v\|_p^p)$.
-/
theorem clarkson_inequality_lp {ι : Type*} {p : ℝ} (hp : 1 ≤ p)
    (u v : lp (fun _ : ι ↦ ℝ) (ENNReal.ofReal p)) :
    ‖(1 / 2 : ℝ) • (u + v)‖ ^ p + ‖(1 / 2 : ℝ) • (u - v)‖ ^ p ≤
      max ((2 : ℝ) ^ (1 - p)) ((2 : ℝ)⁻¹) * (‖u‖ ^ p + ‖v‖ ^ p) := by
  rw [lp_norm_rpow_ofReal hp ((1 / 2 : ℝ) • (u + v)),
    lp_norm_rpow_ofReal hp ((1 / 2 : ℝ) • (u - v)),
    lp_norm_rpow_ofReal hp u, lp_norm_rpow_ofReal hp v,
    ← (lp_summable_abs_rpow hp ((1 / 2 : ℝ) • (u + v))).tsum_add
      (lp_summable_abs_rpow hp ((1 / 2 : ℝ) • (u - v))),
    ← (lp_summable_abs_rpow hp u).tsum_add (lp_summable_abs_rpow hp v),
    ← tsum_mul_left]
  refine ((lp_summable_abs_rpow hp ((1 / 2 : ℝ) • (u + v))).add
      (lp_summable_abs_rpow hp ((1 / 2 : ℝ) • (u - v)))).tsum_le_tsum
    (fun i ↦ ?_)
    (((lp_summable_abs_rpow hp u).add (lp_summable_abs_rpow hp v)).mul_left _)
  have h1 : (((1 / 2 : ℝ) • (u + v)) i) = (u i + v i) / 2 := by
    simp only [lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  have h2 : (((1 / 2 : ℝ) • (u - v)) i) = (u i - v i) / 2 := by
    simp only [lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  rw [h1, h2]
  exact clarkson_inequality_real hp (u i) (v i)

/-- Variant of `clarkson_inequality_lp` written with scalar factor `(2 : ℝ)⁻¹`. -/
theorem clarkson_inequality_lp_inv_two {ι : Type*} {p : ℝ} (hp : 1 ≤ p)
    (u v : lp (fun _ : ι ↦ ℝ) (ENNReal.ofReal p)) :
    ‖(2 : ℝ)⁻¹ • (u + v)‖ ^ p + ‖(2 : ℝ)⁻¹ • (u - v)‖ ^ p ≤
      max ((2 : ℝ) ^ (1 - p)) ((2 : ℝ)⁻¹) * (‖u‖ ^ p + ‖v‖ ^ p) := by
  simpa only [one_div] using clarkson_inequality_lp hp u v

/-! ### 3. Finite-dimensional `lpNorm` Clarkson inequality -/

/-- **Finite-dimensional `lpNorm` Clarkson inequality** in midpoint form: for $n \in \mathbb{N}$,
$1 \le p < \infty$, and $u, v \in \mathbb{R}^n$,
$\|(u + v)/2\|_p^p + \|(u - v)/2\|_p^p \le \max\{2^{1-p}, 2^{-1}\} (\|u\|_p^p + \|v\|_p^p)$. -/
theorem clarkson_inequality_lpNorm {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (u v : EuclideanSpace ℝ (Fin n)) :
    (lpNorm (ENNReal.ofReal p) ((2 : ℝ)⁻¹ • (u + v))) ^ p +
        (lpNorm (ENNReal.ofReal p) ((2 : ℝ)⁻¹ • (u - v))) ^ p ≤
      max ((2 : ℝ) ^ (1 - p)) ((2 : ℝ)⁻¹) *
        ((lpNorm (ENNReal.ofReal p) u) ^ p + (lpNorm (ENNReal.ofReal p) v) ^ p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rw [lpNorm_ofReal_rpow hp_pos, lpNorm_ofReal_rpow hp_pos,
    lpNorm_ofReal_rpow hp_pos u, lpNorm_ofReal_rpow hp_pos v,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 : (((2 : ℝ)⁻¹ • (u + v)) i) = (u i + v i) / 2 := by
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
  have h2 : (((2 : ℝ)⁻¹ • (u - v)) i) = (u i - v i) / 2 := by
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  rw [h1, h2]
  exact clarkson_inequality_real hp (u i) (v i)

/-- Variant of `clarkson_inequality_lpNorm` written with `(1 / 2 : ℝ) • (u ± v)`. -/
theorem clarkson_inequality_lpNorm_one_div_two {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (u v : EuclideanSpace ℝ (Fin n)) :
    (lpNorm (ENNReal.ofReal p) ((1 / 2 : ℝ) • (u + v))) ^ p +
        (lpNorm (ENNReal.ofReal p) ((1 / 2 : ℝ) • (u - v))) ^ p ≤
      max ((2 : ℝ) ^ (1 - p)) ((2 : ℝ)⁻¹) *
        ((lpNorm (ENNReal.ofReal p) u) ^ p + (lpNorm (ENNReal.ofReal p) v) ^ p) := by
  simpa only [one_div] using clarkson_inequality_lpNorm hp u v

/-- **Unscaled finite-dimensional `lpNorm` Clarkson inequality** (unscaled equivalent of the
Clarkson bound in Lemma 2.5 `\label{lemma:triangle_lemma}`, `v2_main.tex:294-298`,
`arXiv:2604.20387v2`): for $n \in \mathbb{N}$, $1 \le p < \infty$, and $u, v \in \mathbb{R}^n$,
$\|u + v\|_p^p + \|u - v\|_p^p \le \max\{2, 2^{p - 1}\} (\|u\|_p^p + \|v\|_p^p)$. -/
theorem clarkson_inequality_lpNorm_unscaled {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (u v : EuclideanSpace ℝ (Fin n)) :
    (lpNorm (ENNReal.ofReal p) (u + v)) ^ p + (lpNorm (ENNReal.ofReal p) (u - v)) ^ p ≤
      max 2 ((2 : ℝ) ^ (p - 1)) *
        ((lpNorm (ENNReal.ofReal p) u) ^ p + (lpNorm (ENNReal.ofReal p) v) ^ p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rw [lpNorm_ofReal_rpow hp_pos, lpNorm_ofReal_rpow hp_pos,
    lpNorm_ofReal_rpow hp_pos u, lpNorm_ofReal_rpow hp_pos v,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa [PiLp.add_apply, PiLp.sub_apply] using clarkson_inequality_real_unscaled hp (u i) (v i)

end Papers.arxiv_2604_20387
