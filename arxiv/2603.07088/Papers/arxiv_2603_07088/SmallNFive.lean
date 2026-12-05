module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Arne Decadt, Yanni Dong, Tao
   Hu, Quanyu Tang, "On the maximum product of distances of diameter $2$ point sets",
   arXiv:2603.07088, https://arxiv.org/abs/2603.07088. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.ReinhardtPerimeter
public import Papers.arxiv_2603_07088.Defs
public import Papers.arxiv_2603_07088.DiameterGraph

import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Regular Pentagon Optimality for `n = 5` (`prop:n5`)

This module formalizes Proposition `prop:n5` of `arXiv:2603.07088` under standard Lean axioms,
proving that for $n = 5$:
$$\overline{\Delta}_{\max}(5) = \left(\frac{4}{5}\right)^5 (\sqrt{5} - 1)^{10},$$
and that the diameter-$2$ regular pentagon `regularOddDiamTwo 5` is a maximizer and the unique
maximizer up to direct Euclidean congruence and vertex permutation (`IsCongruent`).

## Main declarations

- `Papers.arxiv_2603_07088.sin_pi_div_ten_eq`: $\sin(\pi/10) = (\sqrt{5} - 1)/4$.
- `Papers.arxiv_2603_07088.normalizedDiscProd_regularOddDiamTwo_five`: exact value of
  $\overline{\Delta}$ on `regularOddDiamTwo 5`.
- `Papers.arxiv_2603_07088.exists_perm_isStrictlyPosConvex_of_isMaximizer`: cyclic convex
  reordering of any maximizer into a strictly positively convex `Polygon ℂ n` for $n \ge 3$.
- `Papers.arxiv_2603_07088.prod_fin_five_le_sum_div_five_pow` and
  `Papers.arxiv_2603_07088.eq_of_prod_fin_five_eq_sum_div_five_pow`: 5-term AM–GM inequality
  and its equality characterization.
- `Papers.arxiv_2603_07088.normalizedDeltaMax_five`,
  `Papers.arxiv_2603_07088.isMaximizer_regularOddDiamTwo_five`, and
  `Papers.arxiv_2603_07088.isCongruent_regularOddDiamTwo_five_of_isMaximizer`: Proposition
  `prop:n5`.

## Source correspondence

- `paper.tex`, `arXiv:2603.07088`:
  - Proposition: `normalizedDeltaMax_five`,
    `isMaximizer_regularOddDiamTwo_five`, `isCongruent_regularOddDiamTwo_five_of_isMaximizer`.

## Formalization Notes

None.
-/

public section

open Filter Set Finset Complex Real
open scoped BigOperators

namespace Papers.arxiv_2603_07088

/-! ### 1. Trigonometric Identities and Regular Pentagon Discriminant -/

/-- Exact value $\sin(\pi/10) = (\sqrt{5} - 1)/4$. -/
theorem sin_pi_div_ten_eq : Real.sin (Real.pi / 10) = (Real.sqrt 5 - 1) / 4 := by
  have hcos : Real.cos (Real.pi / 5) = 1 - 2 * Real.sin (Real.pi / 10) ^ 2 := by
    rw [show Real.pi / 5 = 2 * (Real.pi / 10) by ring, Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi / 10)]
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsin_sq : Real.sin (Real.pi / 10) ^ 2 = ((Real.sqrt 5 - 1) / 4) ^ 2 := by
    rw [Real.cos_pi_div_five] at hcos
    nlinarith
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi / 10) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have hrhs_nonneg : 0 ≤ (Real.sqrt 5 - 1) / 4 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 5 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  exact (sq_eq_sq₀ hsin_nonneg hrhs_nonneg).mp hsin_sq

private theorem cos_two_pi_div_five_eq : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  rw [show 2 * Real.pi / 5 = Real.pi / 2 - Real.pi / 10 by ring, Real.cos_pi_div_two_sub,
    sin_pi_div_ten_eq]

private theorem sin_two_pi_div_five_pos : 0 < Real.sin (2 * Real.pi / 5) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

private theorem cos_pi_div_ten_pos : 0 < Real.cos (Real.pi / 10) := by
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> linarith [Real.pi_pos]

/-- Exact normalized discriminant of the diameter-$2$ regular pentagon:
$\overline{\Delta}(\mathbf{z}_{\mathrm{reg},5}) = (4/5)^5 (\sqrt{5} - 1)^{10}$. -/
theorem normalizedDiscProd_regularOddDiamTwo_five :
    normalizedDiscProd (regularOddDiamTwo 5) = (4 / 5 : ℝ) ^ 5 * (Real.sqrt 5 - 1) ^ 10 := by
  rw [normalizedDiscProd_regularOddDiamTwo (by norm_num : 3 ≤ 5)]
  have hcos_sq : Real.cos (Real.pi / (2 * (5 : ℕ))) ^ 2 = (5 + Real.sqrt 5) / 8 := by
    have h1 : Real.cos (Real.pi / 10) ^ 2 = 1 - Real.sin (Real.pi / 10) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (Real.pi / 10)]
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    rw [show Real.pi / (2 * (5 : ℕ)) = Real.pi / 10 by norm_num, h1, sin_pi_div_ten_eq]
    nlinarith
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hcos_four : Real.cos (Real.pi / (2 * (5 : ℕ))) ^ 4 * (Real.sqrt 5 - 1) ^ 2 = 5 / 4 := by
    have hpow : Real.cos (Real.pi / (2 * (5 : ℕ))) ^ 4 =
        (Real.cos (Real.pi / (2 * (5 : ℕ))) ^ 2) ^ 2 := by ring
    rw [hpow, hcos_sq]
    nlinarith
  have hprod : Real.cos (Real.pi / (2 * (5 : ℕ))) ^ (5 * (5 - 1)) *
      ((4 / 5 : ℝ) ^ 5 * (Real.sqrt 5 - 1) ^ 10) = 1 := by
    have h20 : Real.cos (Real.pi / (2 * (5 : ℕ))) ^ (5 * (5 - 1)) *
        ((4 / 5 : ℝ) ^ 5 * (Real.sqrt 5 - 1) ^ 10) =
        (Real.cos (Real.pi / (2 * (5 : ℕ))) ^ 4 * (Real.sqrt 5 - 1) ^ 2 * (4 / 5)) ^ 5 := by
      rw [show 5 * (5 - 1) = 20 by norm_num]; ring
    rw [h20, hcos_four]
    norm_num
  have hcos_ne : Real.cos (Real.pi / (2 * (5 : ℕ))) ^ (5 * (5 - 1)) ≠ 0 := by
    have hp : 0 < Real.cos (Real.pi / (2 * (5 : ℕ))) := by
      rw [show Real.pi / (2 * (5 : ℕ)) = Real.pi / 10 by norm_num]
      exact cos_pi_div_ten_pos
    exact pow_ne_zero _ hp.ne'
  exact inv_eq_of_mul_eq_one_right hprod

/-! ### 2. Five-Term AM–GM Inequality and Equality Characterization -/

/-- Five-term AM–GM inequality for nonnegative reals:
$\prod_{k=0}^4 a_k \le \left(\frac{1}{5} \sum_{k=0}^4 a_k\right)^5$. -/
theorem prod_fin_five_le_sum_div_five_pow {a : Fin 5 → ℝ} (ha : ∀ k : Fin 5, 0 ≤ a k) :
    (∏ k : Fin 5, a k) ≤ ((∑ k : Fin 5, a k) / 5) ^ 5 := by
  have ham := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin 5))
    (fun _ ↦ (1 / 5 : ℝ)) a (fun _ _ ↦ by norm_num) (by norm_num) (fun i _ ↦ ha i)
  have hpow := pow_le_pow_left₀ (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (ha i) _) ham 5
  have hLHS : (∏ i : Fin 5, a i ^ (1 / 5 : ℝ)) ^ 5 = ∏ i : Fin 5, a i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (ha i)]
    norm_num
  have hRHS : (∑ i : Fin 5, (1 / 5 : ℝ) * a i) = (∑ i : Fin 5, a i) / 5 := by
    rw [← Finset.mul_sum]; ring
  rw [hLHS, hRHS] at hpow
  exact hpow

/-- Equality characterization in the five-term AM–GM inequality: if
$\prod_{k=0}^4 a_k = \left(\frac{1}{5} \sum_{k=0}^4 a_k\right)^5$ with $a_k \ge 0$, then all
$a_k$ are equal. -/
theorem eq_of_prod_fin_five_eq_sum_div_five_pow {a : Fin 5 → ℝ} (ha : ∀ k : Fin 5, 0 ≤ a k)
    (heq : (∏ k : Fin 5, a k) = ((∑ k : Fin 5, a k) / 5) ^ 5) :
    ∀ i j : Fin 5, a i = a j := by
  have hLHS : (∏ i : Fin 5, a i ^ (1 / 5 : ℝ)) ^ 5 = ∏ i : Fin 5, a i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (ha i)]
    norm_num
  have hRHS : (∑ i : Fin 5, (1 / 5 : ℝ) * a i) = (∑ i : Fin 5, a i) / 5 := by
    rw [← Finset.mul_sum]; ring
  have hpow_eq : (∏ i : Fin 5, a i ^ (1 / 5 : ℝ)) ^ 5 =
      (∑ i : Fin 5, (1 / 5 : ℝ) * a i) ^ 5 := by
    rw [hLHS, hRHS, heq]
  have hmean_eq : ∏ i : Fin 5, a i ^ (1 / 5 : ℝ) = ∑ i : Fin 5, (1 / 5 : ℝ) * a i :=
    pow_left_inj₀ (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (ha i) _)
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (by norm_num) (ha i)) (by norm_num) |>.mp hpow_eq
  have hiff := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos (Finset.univ : Finset (Fin 5))
    (fun _ ↦ (1 / 5 : ℝ)) a (fun _ _ ↦ by norm_num) (by norm_num) (fun i _ ↦ ha i)).mp hmean_eq
  intro i j
  exact hiff i (Finset.mem_univ i) j (Finset.mem_univ j)

/-! ### 3. Cyclic Convex Reordering of a Maximizer -/

private def complexDet (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

private theorem complexDet_swap (u v : ℂ) : complexDet v u = -complexDet u v := by
  dsimp [complexDet]; ring

private theorem norm_sq_complex_eq (u : ℂ) : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]

private theorem slopeKey_lt_iff_complexDet_pos {u v : ℂ}
    (hu : 0 < u.re ∨ (u.re = 0 ∧ 0 < u.im)) (hv : 0 < v.re ∨ (v.re = 0 ∧ 0 < v.im)) :
    u.im / ‖u‖ < v.im / ‖v‖ ↔ 0 < complexDet u v := by
  have hu_ne : u ≠ 0 := by
    intro h0; subst h0
    rcases hu with h | ⟨_, h2⟩
    · simp at h
    · simp at h2
  have hv_ne : v ≠ 0 := by
    intro h0; subst h0
    rcases hv with h | ⟨_, h2⟩
    · simp at h
    · simp at h2
  have hu_norm : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hu_re : 0 ≤ u.re := hu.elim le_of_lt (fun h ↦ h.1.symm.le)
  have hv_re : 0 ≤ v.re := hv.elim le_of_lt (fun h ↦ h.1.symm.le)
  rw [div_lt_div_iff₀ hu_norm hv_norm, complexDet]
  have hsq_u : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := norm_sq_complex_eq u
  have hsq_v : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := norm_sq_complex_eq v
  rcases le_or_gt 0 u.im with hu_im | hu_im <;> rcases le_or_gt 0 v.im with hv_im | hv_im
  · have hmul_sq : u.im * ‖v‖ < v.im * ‖u‖ ↔ (u.im * ‖v‖) ^ 2 < (v.im * ‖u‖) ^ 2 := by
      constructor
      · intro h
        exact pow_lt_pow_left₀ h (mul_nonneg hu_im hv_norm.le) (by norm_num)
      · intro h
        by_contra hle; push Not at hle
        exact absurd h (not_lt.mpr (pow_le_pow_left₀ (mul_nonneg hv_im hu_norm.le) hle 2))
    have hmul_sq' : (u.im * ‖v‖) ^ 2 < (v.im * ‖u‖) ^ 2 ↔
        (u.im * v.re) ^ 2 < (v.im * u.re) ^ 2 := by
      have hid : (v.im * ‖u‖) ^ 2 - (u.im * ‖v‖) ^ 2 =
          (v.im * u.re) ^ 2 - (u.im * v.re) ^ 2 := by
        calc (v.im * ‖u‖) ^ 2 - (u.im * ‖v‖) ^ 2
            = v.im ^ 2 * ‖u‖ ^ 2 - u.im ^ 2 * ‖v‖ ^ 2 := by ring
          _ = v.im ^ 2 * (u.re ^ 2 + u.im ^ 2) - u.im ^ 2 * (v.re ^ 2 + v.im ^ 2) := by
              rw [hsq_u, hsq_v]
          _ = (v.im * u.re) ^ 2 - (u.im * v.re) ^ 2 := by ring
      constructor <;> intro h <;> linarith
    have hcross : (u.im * v.re) ^ 2 < (v.im * u.re) ^ 2 ↔ u.im * v.re < v.im * u.re := by
      constructor
      · intro h
        by_contra hle; push Not at hle
        exact absurd h (not_lt.mpr (pow_le_pow_left₀ (mul_nonneg hv_im hu_re) hle 2))
      · intro h
        exact pow_lt_pow_left₀ h (mul_nonneg hu_im hv_re) (by norm_num)
    rw [hmul_sq, hmul_sq', hcross]
    constructor <;> intro h <;> linarith
  · have hv_re_pos : 0 < v.re := hv.elim id (fun h ↦ absurd hv_im (not_lt.mpr h.2.le))
    constructor
    · intro h
      have hnonneg : 0 ≤ u.im * ‖v‖ := mul_nonneg hu_im hv_norm.le
      have hneg : v.im * ‖u‖ < 0 := mul_neg_of_neg_of_pos hv_im hu_norm
      linarith
    · intro h
      have hle0 : u.re * v.im ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu_re hv_im.le
      have hge0 : 0 ≤ u.im * v.re := mul_nonneg hu_im hv_re
      linarith
  · have hu_re_pos : 0 < u.re := hu.elim id (fun h ↦ absurd hu_im (not_lt.mpr h.2.le))
    have h1 : u.im * ‖v‖ < 0 := mul_neg_of_neg_of_pos hu_im hv_norm
    have h2 : 0 ≤ v.im * ‖u‖ := mul_nonneg hv_im hu_norm.le
    have h3 : 0 < u.re * v.im - u.im * v.re := by
      rcases eq_or_lt_of_le hv_im with hv0 | hvpos
      · have hv_re_pos : 0 < v.re := hv.elim id (fun h ↦ absurd hv0 (ne_of_lt h.2))
        rw [← hv0, mul_zero, zero_sub, ← neg_mul]
        exact mul_pos (neg_pos.mpr hu_im) hv_re_pos
      · nlinarith [mul_nonpos_of_nonpos_of_nonneg hu_im.le hv_re, mul_pos hu_re_pos hvpos]
    exact ⟨fun _ ↦ h3, fun _ ↦ h1.trans_le h2⟩
  · have hmul_sq : u.im * ‖v‖ < v.im * ‖u‖ ↔ (-v.im * ‖u‖) ^ 2 < (-u.im * ‖v‖) ^ 2 := by
      constructor
      · intro h
        exact pow_lt_pow_left₀ (by linarith)
          (mul_nonneg (neg_nonneg.mpr hv_im.le) hu_norm.le) (by norm_num)
      · intro h
        by_contra hle; push Not at hle
        exact absurd h (not_lt.mpr
          (pow_le_pow_left₀ (mul_nonneg (neg_nonneg.mpr hu_im.le) hv_norm.le) (by linarith) 2))
    have hmul_sq' : (-v.im * ‖u‖) ^ 2 < (-u.im * ‖v‖) ^ 2 ↔
        (-v.im * u.re) ^ 2 < (-u.im * v.re) ^ 2 := by
      have hid : (-u.im * ‖v‖) ^ 2 - (-v.im * ‖u‖) ^ 2 =
          (-u.im * v.re) ^ 2 - (-v.im * u.re) ^ 2 := by
        calc (-u.im * ‖v‖) ^ 2 - (-v.im * ‖u‖) ^ 2
            = u.im ^ 2 * ‖v‖ ^ 2 - v.im ^ 2 * ‖u‖ ^ 2 := by ring
          _ = u.im ^ 2 * (v.re ^ 2 + v.im ^ 2) - v.im ^ 2 * (u.re ^ 2 + u.im ^ 2) := by
              rw [hsq_v, hsq_u]
          _ = (-u.im * v.re) ^ 2 - (-v.im * u.re) ^ 2 := by ring
      constructor <;> intro h <;> linarith
    have hcross : (-v.im * u.re) ^ 2 < (-u.im * v.re) ^ 2 ↔ -v.im * u.re < -u.im * v.re := by
      constructor
      · intro h
        by_contra hle; push Not at hle
        exact absurd h (not_lt.mpr
          (pow_le_pow_left₀ (mul_nonneg (neg_nonneg.mpr hu_im.le) hv_re) hle 2))
      · intro h
        exact pow_lt_pow_left₀ h (mul_nonneg (neg_nonneg.mpr hv_im.le) hu_re) (by norm_num)
    rw [hmul_sq, hmul_sq', hcross]
    constructor <;> intro h <;> linarith

private theorem cramer_complexDet (a b c : ℂ) :
    complexDet a c • b = complexDet b c • a + complexDet a b • c := by
  apply Complex.ext
  · simp only [complexDet, Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
    ring
  · simp only [complexDet, Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul]
    ring

private theorem complexDet_triple_pos_of_extreme {n : ℕ} {z : Fin n → ℂ} (hz : IsMaximizer z)
    {k₀ a b c : Fin n} (hb0 : b ≠ k₀)
    (hab : 0 < complexDet (z a - z k₀) (z b - z k₀))
    (hbc : 0 < complexDet (z b - z k₀) (z c - z k₀))
    (hca : 0 < complexDet (z a - z k₀) (z c - z k₀)) :
    0 < complexDet (z a - z k₀) (z b - z k₀) +
      complexDet (z b - z k₀) (z c - z k₀) - complexDet (z a - z k₀) (z c - z k₀) := by
  by_contra hle
  push Not at hle
  let D : ℝ := complexDet (z a - z k₀) (z c - z k₀)
  let A : ℝ := complexDet (z b - z k₀) (z c - z k₀)
  let B : ℝ := complexDet (z a - z k₀) (z b - z k₀)
  let α : ℝ := A / D
  let β : ℝ := B / D
  have hα : 0 < α := div_pos hbc hca
  have hβ : 0 < β := div_pos hab hca
  have hαβ : α + β ≤ 1 := by
    dsimp [α, β]
    rw [← add_div, div_le_one hca]
    linarith
  have hcr := cramer_complexDet (z a - z k₀) (z b - z k₀) (z c - z k₀)
  have hwb : z b - z k₀ = α • (z a - z k₀) + β • (z c - z k₀) := by
    have hmul : D • (z b - z k₀) = D • (α • (z a - z k₀) + β • (z c - z k₀)) := by
      simp only [α, β, smul_add, smul_smul]
      rw [mul_div_cancel₀ _ hca.ne', mul_div_cancel₀ _ hca.ne']
      exact hcr
    have hsub : D • ((z b - z k₀) - (α • (z a - z k₀) + β • (z c - z k₀))) = 0 := by
      rw [smul_sub, hmul, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left hca.ne')
  have hzb : z b = (1 - (α + β)) • z k₀ + α • z a + β • z c := by
    have hdiff : z b - ((1 - (α + β)) • z k₀ + α • z a + β • z c) = 0 := by
      have h0 : z b - z k₀ - (α • (z a - z k₀) + β • (z c - z k₀)) = 0 := sub_eq_zero.mpr hwb
      simp only [smul_sub, sub_smul, one_smul, add_smul] at h0 ⊢
      linear_combination h0
    exact sub_eq_zero.mp hdiff
  have hext_b := mem_extremePoints_convexHull_of_isMaximizer hz b
  have ha_hull : z a ∈ convexHull ℝ (Set.range z) :=
    subset_convexHull ℝ (Set.range z) (Set.mem_range_self a)
  have hc_hull : z c ∈ convexHull ℝ (Set.range z) :=
    subset_convexHull ℝ (Set.range z) (Set.mem_range_self c)
  have hk_hull : z k₀ ∈ convexHull ℝ (Set.range z) :=
    subset_convexHull ℝ (Set.range z) (Set.mem_range_self k₀)
  have hab_ne : a ≠ b := by
    intro h; subst h; dsimp [complexDet] at hab; linarith
  rcases eq_or_lt_of_le hαβ with hsum1 | hsum_lt
  · have hmem : z b ∈ openSegment ℝ (z a) (z c) := by
      refine ⟨α, β, hα, hβ, hsum1, ?_⟩
      rw [hzb, hsum1, sub_self, zero_smul, zero_add]
    exact hab_ne (hz.injective (hext_b.2 ha_hull hc_hull hmem))
  · let γ : ℝ := α + β
    have hγ : 0 < γ := add_pos hα hβ
    let q : ℂ := (α / γ) • z a + (β / γ) • z c
    have hq_hull : q ∈ convexHull ℝ (Set.range z) :=
      (convex_convexHull ℝ (Set.range z)).segment_subset ha_hull hc_hull
        ⟨α / γ, β / γ, div_nonneg hα.le hγ.le, div_nonneg hβ.le hγ.le,
          by dsimp [γ]; field_simp [hγ.ne'], rfl⟩
    have hmem : z b ∈ openSegment ℝ (z k₀) q := by
      refine ⟨1 - γ, γ, sub_pos.mpr hsum_lt, hγ, by ring, ?_⟩
      simp only [γ, q, smul_add, smul_smul, mul_div_cancel₀ _ hγ.ne']
      rw [hzb, add_assoc]
    exact hb0 (hz.injective (hext_b.2 hk_hull hq_hull hmem)).symm

/-- For every `n ≥ 3` and every maximizer `z : Fin n → ℂ`, there exists a vertex permutation
`σ : Equiv.Perm (Fin n)` such that `⟨z ∘ σ⟩ : Polygon ℂ n` is strictly positively convex. -/
theorem exists_perm_isStrictlyPosConvex_of_isMaximizer {n : ℕ} (hn : 3 ≤ n) {z : Fin n → ℂ}
    (hz : IsMaximizer z) :
    ∃ σ : Equiv.Perm (Fin n),
      @Polygon.IsStrictlyPosConvex ℂ ℂ n _ _ ⟨Complex.finrank_real_complex⟩ _
        Complex.orientation ⟨z ∘ σ⟩ := by
  classical
  let : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
  have harea_eq : ∀ u v : ℂ, Complex.orientation.areaForm u v = complexDet u v := by
    intro u v
    rw [Complex.areaForm]
    simp only [complexDet, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rcases n with _ | m
  · omega
  obtain ⟨i_re, _, hi_re_min⟩ :=
    Finset.exists_min_image Finset.univ (fun i : Fin (m + 1) ↦ (z i).re) Finset.univ_nonempty
  let S_re : Finset (Fin (m + 1)) := Finset.univ.filter fun i ↦ (z i).re = (z i_re).re
  have hS_ne : S_re.Nonempty := ⟨i_re, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := Finset.exists_min_image S_re (fun i ↦ (z i).im) hS_ne
  have hi₀_re : (z i₀).re = (z i_re).re := (Finset.mem_filter.mp hi₀_mem).2
  let v : Fin (m + 1) → ℂ := fun j ↦ z j - z i₀
  have hv_half : ∀ j : Fin (m + 1), j ≠ i₀ →
      0 < (v j).re ∨ ((v j).re = 0 ∧ 0 < (v j).im) := by
    intro j hj
    have hre_ge : (z i₀).re ≤ (z j).re := hi₀_re.symm ▸ hi_re_min j (Finset.mem_univ j)
    have hvre : 0 ≤ (v j).re := sub_nonneg.mpr hre_ge
    rcases eq_or_lt_of_le hvre with h0 | hpos
    · right
      have hzeq : (z j).re = (z i_re).re := by
        have : (z j).re - (z i₀).re = 0 := by simpa [v] using h0.symm
        linarith
      have hj_mem : j ∈ S_re := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hzeq⟩
      have him_ge : 0 ≤ (v j).im := sub_nonneg.mpr (hi₀_min j hj_mem)
      have hv_ne : v j ≠ 0 := sub_ne_zero.mpr (hz.injective.ne hj)
      have him_ne : (v j).im ≠ 0 := fun him0 ↦
        hv_ne (Complex.ext (by simpa [v] using h0.symm) (by simpa [v] using him0))
      exact ⟨h0.symm, lt_of_le_of_ne him_ge him_ne.symm⟩
    · exact Or.inl hpos
  let slopeKey : Fin (m + 1) → ℝ := fun j ↦ (v j).im / ‖v j‖
  have hslope_inj : ∀ j₁ j₂ : Fin (m + 1), j₁ ≠ i₀ → j₂ ≠ i₀ →
      slopeKey j₁ = slopeKey j₂ → j₁ = j₂ := by
    intro j₁ j₂ hj₁ hj₂ heq
    by_contra hne
    have hdet0 : complexDet (v j₁) (v j₂) = 0 := by
      have hnot_pos : ¬ 0 < complexDet (v j₁) (v j₂) := by
        rw [← slopeKey_lt_iff_complexDet_pos (hv_half j₁ hj₁) (hv_half j₂ hj₂)]
        simp [slopeKey, heq]
      have hnot_neg : ¬ 0 < complexDet (v j₂) (v j₁) := by
        rw [← slopeKey_lt_iff_complexDet_pos (hv_half j₂ hj₂) (hv_half j₁ hj₁)]
        simp [slopeKey, heq]
      rw [complexDet_swap] at hnot_neg
      linarith
    have harea0 : Complex.orientation.areaForm (v j₁) (v j₂) = 0 := by
      rw [harea_eq, hdet0]
    have hcol : Collinear ℝ ({z i₀, z j₁, z j₂} : Set ℂ) := by
      have hv1_ne : v j₁ ≠ 0 := sub_ne_zero.mpr (hz.injective.ne hj₁)
      have hdep : ¬ LinearIndependent ℝ ![v j₁, v j₂] :=
        mt Complex.orientation.areaForm_ne_zero_iff_linearIndependent.mpr
          (not_not.mpr harea0)
      rw [Fintype.linearIndependent_iff] at hdep
      push Not at hdep
      obtain ⟨g, hsum, i, hi⟩ := hdep
      rw [Fin.sum_univ_two] at hsum
      change g 0 • v j₁ + g 1 • v j₂ = 0 at hsum
      have hg1 : g 1 ≠ 0 := by
        intro hg10
        rw [hg10, zero_smul, add_zero] at hsum
        have hg0 := (smul_eq_zero.mp hsum).resolve_right hv1_ne
        fin_cases i <;> exact hi (by assumption)
      have hv2_eq : v j₂ = (-(g 0 / g 1)) • v j₁ := by
        have hv : g 1 • v j₂ = -(g 0 • v j₁) := eq_neg_of_add_eq_zero_right hsum
        calc v j₂ = (g 1)⁻¹ • (g 1 • v j₂) := (inv_smul_smul₀ hg1 _).symm
          _ = (g 1)⁻¹ • (-(g 0 • v j₁)) := by rw [hv]
          _ = (-(g 0 / g 1)) • v j₁ := by rw [smul_neg, smul_smul, ← neg_smul, div_eq_inv_mul]
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨z i₀, v j₁, fun x hx ↦ ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp [v]⟩
      · exact ⟨-(g 0 / g 1), by simp [← hv2_eq, v]⟩
    exact no_three_collinear_of_isMaximizer hz hj₁.symm hj₂.symm hne hcol
  let f : Fin m → Fin (m + 1) := i₀.succAbove
  let α : Fin m → ℝ := fun k ↦ slopeKey (f k)
  let τ : Equiv.Perm (Fin m) := Tuple.sort α
  have hα_strict : StrictMono (α ∘ τ) := by
    intro a b hab
    refine lt_of_le_of_ne (Tuple.monotone_sort α hab.le) fun heq ↦ hab.ne ?_
    have hfa := hslope_inj (f (τ a)) (f (τ b)) (Fin.succAbove_ne i₀ _) (Fin.succAbove_ne i₀ _) heq
    exact τ.injective (i₀.succAbove_right_injective hfa)
  let σFun : Fin (m + 1) → Fin (m + 1) := Fin.cases i₀ (fun k ↦ f (τ k))
  have hσ_inj : Function.Injective σFun := by
    intro a b hab
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => rfl
      | succ b =>
        exfalso
        exact Fin.succAbove_ne i₀ (τ b) (by simpa [σFun, f] using hab.symm)
    | succ a =>
      induction b using Fin.cases with
      | zero =>
        exfalso
        exact Fin.succAbove_ne i₀ (τ a) (by simp [σFun, f] at hab)
      | succ b =>
        simp only [σFun, Fin.cases_succ, f] at hab
        rw [τ.injective (i₀.succAbove_right_injective hab)]
  let σ : Equiv.Perm (Fin (m + 1)) :=
    Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσ_inj)
  refine ⟨σ, hn, fun i k hki hkr ↦ ?_⟩
  let poly : Polygon ℂ (m + 1) := ⟨z ∘ σ⟩
  change poly k ∈ poly.openEdgeHalfPlane Complex.orientation i
  rw [Polygon.mem_openEdgeHalfPlane_iff]
  have hσ_succ : ∀ t : Fin m, σ t.succ = f (τ t) := fun _ ↦ rfl
  have hσ_ne0 : ∀ x : Fin (m + 1), 0 < x → σ x ≠ i₀ := by
    intro x hx
    obtain ⟨t, rfl⟩ := Fin.exists_succ_eq.mpr hx.ne'
    rw [hσ_succ]
    exact Fin.succAbove_ne i₀ (τ t)
  have harea_order : ∀ a b : Fin (m + 1), 0 < a → a < b →
      0 < complexDet (poly a - poly 0) (poly b - poly 0) := by
    intro a b ha hab
    obtain ⟨ta, rfl⟩ := Fin.exists_succ_eq.mpr ha.ne'
    obtain ⟨tb, rfl⟩ := Fin.exists_succ_eq.mpr (ha.trans hab).ne'
    have htab : ta < tb := Fin.succ_lt_succ_iff.mp hab
    have hpa : poly ta.succ - poly 0 = v (f (τ ta)) := rfl
    have hpb : poly tb.succ - poly 0 = v (f (τ tb)) := rfl
    rw [hpa, hpb, ← slopeKey_lt_iff_complexDet_pos (hv_half _ (Fin.succAbove_ne i₀ _))
      (hv_half _ (Fin.succAbove_ne i₀ _))]
    exact hα_strict htab
  have hrot : ∀ x : Fin (m + 1), finRotate (m + 1) x = x + 1 := finRotate_apply
  rw [Polygon.edgeVec_def, vsub_eq_sub, harea_eq]
  let j : Fin (m + 1) := finRotate (m + 1) i
  change 0 < complexDet (poly j - poly i) (poly k - poly i)
  by_cases hi0 : i = 0
  · subst hi0
    have hj1 : j = 1 := finRotate_apply_zero
    have h1lt : (1 : Fin (m + 1)).val = 1 := by
      rw [Fin.val_one']
      exact Nat.mod_eq_of_lt (by omega)
    have hk_gt : (1 : Fin (m + 1)) < k := by
      have hk1 : k ≠ 1 := hj1 ▸ hkr
      have hk0 : k ≠ 0 := hki
      rw [Fin.lt_def, h1lt]
      have hk0v : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
      have hk1v : k.val ≠ 1 := fun h ↦ hk1 (Fin.ext (h.trans h1lt.symm))
      omega
    rw [hj1]
    exact harea_order 1 k (Fin.lt_def.mpr (by rw [Fin.val_zero, h1lt]; omega)) hk_gt
  · have hi_pos : 0 < i := Fin.pos_of_ne_zero hi0
    by_cases hj0 : j = 0
    · have hk_pos : 0 < k := Fin.pos_of_ne_zero (hj0 ▸ hkr)
      have hki_lt : k < i := by
        have hij : (i + 1 : Fin (m + 1)) = 0 := by simpa [j, hrot] using hj0
        have hi_val : i.val = m := by
          have hval := congrArg Fin.val hij
          simp only [Fin.val_add, Fin.val_one', Fin.val_zero] at hval
          have _ := i.isLt
          rw [Nat.mod_eq_of_lt (show 1 < m + 1 by omega)] at hval
          by_cases hlt : i.val + 1 < m + 1
          · rw [Nat.mod_eq_of_lt hlt] at hval; omega
          · omega
        exact Fin.lt_def.mpr (by have := k.isLt; omega)
      have hrew : complexDet (poly j - poly i) (poly k - poly i) =
          complexDet (poly k - poly 0) (poly i - poly 0) := by
        rw [hj0]
        simp only [complexDet, Complex.sub_re, Complex.sub_im]
        ring
      rw [hrew]
      exact harea_order k i hk_pos hki_lt
    · have hj_pos : 0 < j := Fin.pos_of_ne_zero hj0
      have hij_val : j.val = i.val + 1 := by
        have hlt : i.val < m := by
          by_contra hge
          have him : i.val = m := by have := i.isLt; omega
          apply hj0
          ext
          simp only [j, hrot, Fin.val_add, Fin.val_one', him, Fin.val_zero]
          rw [Nat.mod_eq_of_lt (show 1 < m + 1 by omega)]
          simp
        have hval := congrArg Fin.val (hrot i)
        change j.val = (i.val + 1 % (m + 1)) % (m + 1) at hval
        rw [Nat.mod_eq_of_lt (show 1 < m + 1 by omega), Nat.mod_eq_of_lt (by omega)] at hval
        exact hval
      have hij_lt : i < j := Fin.lt_def.mpr (by omega)
      by_cases hk0 : k = 0
      · have hrew : complexDet (poly j - poly i) (poly k - poly i) =
            complexDet (poly i - poly 0) (poly j - poly 0) := by
          rw [hk0]
          simp only [complexDet, Complex.sub_re, Complex.sub_im]
          ring
        rw [hrew]
        exact harea_order i j hi_pos hij_lt
      · have hk_pos : 0 < k := Fin.pos_of_ne_zero hk0
        have hbase_id : ∀ x y w : Fin (m + 1),
            complexDet (poly y - poly x) (poly w - poly x) =
              complexDet (poly x - poly 0) (poly y - poly 0) +
              complexDet (poly y - poly 0) (poly w - poly 0) -
              complexDet (poly x - poly 0) (poly w - poly 0) := by
          intro x y w
          simp only [complexDet, Complex.sub_re, Complex.sub_im]
          ring
        have hki_ne : k.val ≠ i.val := fun h ↦ hki (Fin.ext h)
        rcases lt_or_gt_of_ne hki_ne with hki_val | hik_val
        · have hki_lt : k < i := Fin.lt_def.mpr hki_val
          have hrew : complexDet (poly j - poly i) (poly k - poly i) =
              complexDet (poly k - poly 0) (poly i - poly 0) +
              complexDet (poly i - poly 0) (poly j - poly 0) -
              complexDet (poly k - poly 0) (poly j - poly 0) := by
            rw [hbase_id, complexDet_swap (poly i - poly 0) (poly k - poly 0),
              complexDet_swap (poly j - poly 0) (poly k - poly 0)]
            ring
          rw [hrew]
          exact complexDet_triple_pos_of_extreme hz (hσ_ne0 i hi_pos)
            (harea_order k i hk_pos hki_lt) (harea_order i j hi_pos hij_lt)
            (harea_order k j hk_pos (hki_lt.trans hij_lt))
        · have hjk_lt : j < k := Fin.lt_def.mpr (by omega)
          rw [hbase_id]
          exact complexDet_triple_pos_of_extreme hz (hσ_ne0 j hj_pos)
            (harea_order i j hi_pos hij_lt) (harea_order j k hj_pos hjk_lt)
            (harea_order i k hi_pos (hij_lt.trans hjk_lt))

/-! ### 4. Five-Point Discriminant Factorization, Upper Bound, and Rigidity (`prop:n5`) -/

/-- For any five-point configuration `w : Fin 5 → ℂ`, $\Delta(\mathbf{w})$ factors into the
squared product of the five cyclic edge lengths times the squared product of the five diagonals. -/
theorem discProd_fin_five (w : Fin 5 → ℂ) :
    discProd w =
      (∏ k : Fin 5, ‖w (k + 1) - w k‖) ^ 2 * (∏ k : Fin 5, ‖w (k + 2) - w k‖) ^ 2 := by
  rw [discProd_eq_prod_lt_sq]
  have hfilt : Finset.univ.filter (fun p : Fin 5 × Fin 5 ↦ p.1 < p.2) =
      {(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)} := by
    decide
  rw [hfilt]
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton, Fin.prod_univ_five, Fin.prod_univ_five]
  have h10 : ‖w (4 + 1) - w 4‖ = ‖w 0 - w 4‖ := by
    rw [show (4 + 1 : Fin 5) = 0 by decide]
  have h20 : ‖w (3 + 2) - w 3‖ = ‖w 0 - w 3‖ := by
    rw [show (3 + 2 : Fin 5) = 0 by decide]
  have h21 : ‖w (4 + 2) - w 4‖ = ‖w 1 - w 4‖ := by
    rw [show (4 + 2 : Fin 5) = 1 by decide]
  have hn01 : ‖w (0 + 1) - w 0‖ = ‖w 0 - w 1‖ := by rw [zero_add, norm_sub_rev]
  have hn12 : ‖w (1 + 1) - w 1‖ = ‖w 1 - w 2‖ := by
    rw [show (1 + 1 : Fin 5) = 2 by decide, norm_sub_rev]
  have hn23 : ‖w (2 + 1) - w 2‖ = ‖w 2 - w 3‖ := by
    rw [show (2 + 1 : Fin 5) = 3 by decide, norm_sub_rev]
  have hn34 : ‖w (3 + 1) - w 3‖ = ‖w 3 - w 4‖ := by
    rw [show (3 + 1 : Fin 5) = 4 by decide, norm_sub_rev]
  have hn02 : ‖w (0 + 2) - w 0‖ = ‖w 0 - w 2‖ := by rw [zero_add, norm_sub_rev]
  have hn13 : ‖w (1 + 2) - w 1‖ = ‖w 1 - w 3‖ := by
    rw [show (1 + 2 : Fin 5) = 3 by decide, norm_sub_rev]
  have hn24 : ‖w (2 + 2) - w 2‖ = ‖w 2 - w 4‖ := by
    rw [show (2 + 2 : Fin 5) = 4 by decide, norm_sub_rev]
  rw [hn01, hn12, hn23, hn34, h10, hn02, hn13, hn24, h20, h21]
  ring

private theorem pentagon_side_and_diag_bounds {z : Fin 5 → ℂ} (hz : IsMaximizer z)
    {σ : Equiv.Perm (Fin 5)}
    (hconv : @Polygon.IsStrictlyPosConvex ℂ ℂ 5 _ _ ⟨Complex.finrank_real_complex⟩ _
      Complex.orientation ⟨z ∘ σ⟩) :
    (∑ k : Fin 5, ‖z (σ (k + 1)) - z (σ k)‖ ≤ 5 * (Real.sqrt 5 - 1)) ∧
    (∏ k : Fin 5, ‖z (σ (k + 1)) - z (σ k)‖ ≤ (Real.sqrt 5 - 1) ^ 5) ∧
    (∏ k : Fin 5, ‖z (σ (k + 2)) - z (σ k)‖ ≤ 2 ^ 5) := by
  let poly : Polygon ℂ 5 := ⟨z ∘ σ⟩
  have hdiam : ∀ i j : Fin 5, dist (poly i) (poly j) ≤ 2 := fun i j ↦ by
    simpa [poly, dist_eq_norm] using (isDiamTwoFeasible_iff z).mp hz.feasible (σ i) (σ j)
  have hper_le : poly.perimeter ≤ 5 * (Real.sqrt 5 - 1) := by
    have hre := Polygon.IsStrictlyPosConvex.perimeter_le_two_mul_natCast_mul_diam_mul_sin_complex
      hconv hdiam
    rw [Nat.cast_ofNat, show Real.pi / (2 * (5 : ℝ)) = Real.pi / 10 by ring,
      sin_pi_div_ten_eq] at hre
    linarith
  have hper_eq : poly.perimeter = ∑ k : Fin 5, ‖z (σ (k + 1)) - z (σ k)‖ := by
    rw [Polygon.perimeter_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polygon.edgeLength_def, dist_eq_norm, finRotate_apply]
    exact norm_sub_rev (z (σ k)) (z (σ (k + 1)))
  have hsum_le : ∑ k : Fin 5, ‖z (σ (k + 1)) - z (σ k)‖ ≤ 5 * (Real.sqrt 5 - 1) :=
    hper_eq ▸ hper_le
  have hside_prod : ∏ k : Fin 5, ‖z (σ (k + 1)) - z (σ k)‖ ≤ (Real.sqrt 5 - 1) ^ 5 := by
    have ham := prod_fin_five_le_sum_div_five_pow (a := fun k : Fin 5 ↦ ‖z (σ (k + 1)) - z (σ k)‖)
      (fun _ ↦ norm_nonneg _)
    have hdiv : (∑ k : Fin 5, ‖z (σ (k + 1)) - z (σ k)‖) / 5 ≤ Real.sqrt 5 - 1 := by linarith
    have hsum_nonneg : 0 ≤ (∑ k : Fin 5, ‖z (σ (k + 1)) - z (σ k)‖) / 5 :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by norm_num)
    exact ham.trans (pow_le_pow_left₀ hsum_nonneg hdiv 5)
  have hdiag_prod : ∏ k : Fin 5, ‖z (σ (k + 2)) - z (σ k)‖ ≤ 2 ^ 5 := by
    calc ∏ k : Fin 5, ‖z (σ (k + 2)) - z (σ k)‖
        ≤ ∏ _k : Fin 5, (2 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦
            (isDiamTwoFeasible_iff z).mp hz.feasible (σ (k + 2)) (σ k)
      _ = 2 ^ 5 := by simp
  exact ⟨hsum_le, hside_prod, hdiag_prod⟩

/-- Upper bound for any maximizer at $n = 5$:
$\overline{\Delta}(\mathbf{z}) \le (4/5)^5 (\sqrt{5} - 1)^{10}$. -/
theorem normalizedDiscProd_le_of_isMaximizer {z : Fin 5 → ℂ} (hz : IsMaximizer z) :
    normalizedDiscProd z ≤ (4 / 5 : ℝ) ^ 5 * (Real.sqrt 5 - 1) ^ 10 := by
  obtain ⟨σ, hconv⟩ := exists_perm_isStrictlyPosConvex_of_isMaximizer (by norm_num : 3 ≤ 5) hz
  obtain ⟨_, hside, hdiag⟩ := pentagon_side_and_diag_bounds hz hconv
  have hdisc : discProd z ≤ 2 ^ 10 * (Real.sqrt 5 - 1) ^ 10 := by
    rw [← discProd_comp_equiv z σ, discProd_fin_five (z ∘ σ)]
    have hs_nn : 0 ≤ ∏ k : Fin 5, ‖z (σ (k + 1)) - z (σ k)‖ :=
      Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
    have hd_nn : 0 ≤ ∏ k : Fin 5, ‖z (σ (k + 2)) - z (σ k)‖ :=
      Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
    have hs2 := pow_le_pow_left₀ hs_nn hside 2
    have hd2 := pow_le_pow_left₀ hd_nn hdiag 2
    calc (∏ k : Fin 5, ‖z (σ (k + 1)) - z (σ k)‖) ^ 2 *
            (∏ k : Fin 5, ‖z (σ (k + 2)) - z (σ k)‖) ^ 2
        ≤ ((Real.sqrt 5 - 1) ^ 5) ^ 2 * (2 ^ 5) ^ 2 :=
          mul_le_mul hs2 hd2 (by positivity) (by positivity)
      _ = 2 ^ 10 * (Real.sqrt 5 - 1) ^ 10 := by ring
  rw [normalizedDiscProd_def, Nat.cast_ofNat]
  calc discProd z / (5 : ℝ) ^ 5
      ≤ (2 ^ 10 * (Real.sqrt 5 - 1) ^ 10) / (5 : ℝ) ^ 5 :=
        div_le_div_of_nonneg_right hdisc (by positivity)
    _ = (4 / 5 : ℝ) ^ 5 * (Real.sqrt 5 - 1) ^ 10 := by ring

/-- Exact extremal value for $n = 5$:
$\overline{\Delta}_{\max}(5) = (4/5)^5 (\sqrt{5} - 1)^{10}$. -/
theorem normalizedDeltaMax_five :
    normalizedDeltaMax 5 = (4 / 5 : ℝ) ^ 5 * (Real.sqrt 5 - 1) ^ 10 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨z, hz⟩ := exists_isMaximizer 5
    have hmax : normalizedDeltaMax 5 = normalizedDiscProd z := by
      rw [normalizedDeltaMax_def, normalizedDiscProd_def, hz.discProd_eq]
    rw [hmax]
    exact normalizedDiscProd_le_of_isMaximizer hz
  · rw [← normalizedDiscProd_regularOddDiamTwo_five]
    exact normalizedDiscProd_le_normalizedDeltaMax
      (isDiamTwoFeasible_regularOddDiamTwo (by decide : Odd 5) (by norm_num : 3 ≤ 5))

/-- Every diameter-$2$ feasible configuration of five points satisfies
$\overline{\Delta}(\mathbf{z}) \le (4/5)^5 (\sqrt{5} - 1)^{10}$. -/
theorem normalizedDiscProd_le_five {z : Fin 5 → ℂ} (hfeas : IsDiamTwoFeasible z) :
    normalizedDiscProd z ≤ (4 / 5 : ℝ) ^ 5 * (Real.sqrt 5 - 1) ^ 10 :=
  (normalizedDiscProd_le_normalizedDeltaMax hfeas).trans_eq normalizedDeltaMax_five

/-- The diameter-$2$ regular pentagon `regularOddDiamTwo 5` is a maximizer. -/
theorem isMaximizer_regularOddDiamTwo_five : IsMaximizer (regularOddDiamTwo 5) := by
  rw [isMaximizer_iff]
  refine ⟨isDiamTwoFeasible_regularOddDiamTwo (by decide : Odd 5) (by norm_num : 3 ≤ 5), ?_⟩
  have hnorm : normalizedDiscProd (regularOddDiamTwo 5) = normalizedDeltaMax 5 := by
    rw [normalizedDiscProd_regularOddDiamTwo_five, normalizedDeltaMax_five]
  have hne : ((5 : ℕ) : ℝ) ^ 5 ≠ 0 := by positivity
  calc discProd (regularOddDiamTwo 5)
      = normalizedDiscProd (regularOddDiamTwo 5) * ((5 : ℕ) : ℝ) ^ 5 := by
        rw [normalizedDiscProd_def, div_mul_cancel₀ _ hne]
    _ = normalizedDeltaMax 5 * ((5 : ℕ) : ℝ) ^ 5 := by rw [hnorm]
    _ = deltaMax 5 := by rw [normalizedDeltaMax_def, div_mul_cancel₀ _ hne]

private lemma congruent_regularOddDiamTwo_five_of_edge_rot (z : Fin 5 → ℂ) (σ : Equiv.Perm (Fin 5))
    (hw_eq : ∀ k : Fin 5, z (σ (k + 1 + 1)) - z (σ (k + 1)) =
      rootsOfUnity 5 1 * (z (σ (k + 1)) - z (σ k)))
    (hnorm0 : ‖z (σ 1) - z (σ 0)‖ = Real.sqrt 5 - 1) :
    IsCongruent z (regularOddDiamTwo 5) := by
  let w : Fin 5 → ℂ := fun k ↦ z (σ k)
  let s : ℝ := Real.sqrt 5 - 1
  have hs_pos : 0 < s := by
    have h1 : (1 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  let ζ : ℂ := rootsOfUnity 5 1
  have hζ_ne1 : ζ ≠ 1 := by
    have h0 : rootsOfUnity 5 0 = 1 := by simp [rootsOfUnity_def]
    rw [← h0]
    exact (rootsOfUnity_injective 5).ne (by decide)
  let r : ℝ := (Real.cos (Real.pi / 10))⁻¹
  have hr_pos : 0 < r := inv_pos.mpr cos_pi_div_ten_pos
  have hnorm_zeta_sub1 : ‖ζ - 1‖ = s * Real.cos (Real.pi / 10) := by
    have h0 : rootsOfUnity 5 0 = 1 := by simp [rootsOfUnity_def]
    rw [show ζ - 1 = rootsOfUnity 5 1 - rootsOfUnity 5 0 from by rw [h0], norm_sub_rootsOfUnity]
    have harg : Real.pi * (((1 : Fin 5) : ℕ) - ((0 : Fin 5) : ℕ) : ℝ) / (5 : ℕ) =
        Real.pi / 5 := by norm_num
    rw [harg, show Real.pi / 5 = 2 * (Real.pi / 10) by ring, Real.sin_two_mul,
      abs_of_pos (mul_pos (mul_pos zero_lt_two (by rw [sin_pi_div_ten_eq]; positivity))
        cos_pi_div_ten_pos), sin_pi_div_ten_eq]
    dsimp [s]; ring
  let a : ℂ := (w 1 - w 0) / (ζ - 1)
  have ha_norm : ‖a‖ = r := by
    rw [norm_div, show w 1 - w 0 = z (σ 1) - z (σ 0) from rfl, hnorm0, hnorm_zeta_sub1]
    have hcos_ne : Real.cos (Real.pi / 10) ≠ 0 := cos_pi_div_ten_pos.ne'
    dsimp [r, s] at hs_pos ⊢
    field_simp [hs_pos.ne', hcos_ne]
  let u : ℂ := a / (r : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, ha_norm, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_self hr_pos.ne']
  let c : ℂ := w 0 - a
  rw [isCongruent_def]
  refine ⟨σ, u, c, hu_norm, fun k ↦ ?_⟩
  have hzeta_pow : rootsOfUnity 5 k = ζ ^ (k : ℕ) := by
    dsimp [ζ]
    rw [rootsOfUnity_def, rootsOfUnity_def, ← Complex.exp_nat_mul]
    congr 1; simp; ring
  have hreg_cos : Real.cos (Real.pi / (2 * ((5 : ℕ) : ℝ))) = Real.cos (Real.pi / 10) := by
    congr 1; norm_num
  have hreg : u * regularOddDiamTwo 5 k + c = a * (ζ ^ (k : ℕ) - 1) + w 0 := by
    rw [regularOddDiamTwo_def, hzeta_pow, hreg_cos]
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    change (a / (r : ℂ)) * ((r : ℂ) * ζ ^ (k : ℕ)) + (w 0 - a) = _
    field_simp [hr_ne]; ring
  rw [hreg]
  change w k = a * (ζ ^ (k : ℕ) - 1) + w 0
  have ha_eq : a * (ζ - 1) = w 1 - w 0 := div_mul_cancel₀ _ (sub_ne_zero.mpr hζ_ne1)
  have hstep_nat : ∀ (m : ℕ) (hm : m < 4),
      w ⟨m + 1, by omega⟩ - w ⟨m, by omega⟩ = ζ ^ m * (w 1 - w 0) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hm4 : m < 4 := by omega
      have h1 : (⟨m, by omega⟩ : Fin 5) + 1 = ⟨m + 1, by omega⟩ := by
        ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : m + 1 < 5)]
      have h2 : (⟨m + 1, by omega⟩ : Fin 5) + 1 = ⟨m + 1 + 1, by omega⟩ := by
        ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : m + 1 + 1 < 5)]
      have hrot := hw_eq ⟨m, by omega⟩
      change w ((⟨m, by omega⟩ : Fin 5) + 1 + 1) - w ((⟨m, by omega⟩ : Fin 5) + 1) =
        ζ * (w ((⟨m, by omega⟩ : Fin 5) + 1) - w ⟨m, by omega⟩) at hrot
      rw [h1, h2] at hrot
      rw [hrot, ih hm4, pow_succ', mul_assoc]
  have hw_nat : ∀ (m : ℕ) (hm : m < 5), w ⟨m, hm⟩ = a * (ζ ^ m - 1) + w 0 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hst := hstep_nat m (by omega)
      calc w ⟨m + 1, hm⟩ = (w ⟨m + 1, hm⟩ - w ⟨m, by omega⟩) + w ⟨m, by omega⟩ := by ring
        _ = ζ ^ m * (w 1 - w 0) + (a * (ζ ^ m - 1) + w 0) := by rw [hst, ih (by omega)]
        _ = ζ ^ m * (a * (ζ - 1)) + (a * (ζ ^ m - 1) + w 0) := by rw [ha_eq]
        _ = a * (ζ ^ (m + 1) - 1) + w 0 := by ring
  simpa [Fin.eta] using hw_nat k.val k.isLt

/-- Uniqueness of the regular pentagon maximizer: every maximizer for $n = 5$
is congruent (`IsCongruent`) to `regularOddDiamTwo 5`. -/
theorem isCongruent_regularOddDiamTwo_five_of_isMaximizer :
    ∀ z : Fin 5 → ℂ, IsMaximizer z → IsCongruent z (regularOddDiamTwo 5) := by
  intro z hz
  obtain ⟨σ, hconv⟩ := exists_perm_isStrictlyPosConvex_of_isMaximizer (by norm_num : 3 ≤ 5) hz
  obtain ⟨hsum_le, hside_le, hdiag_le⟩ := pentagon_side_and_diag_bounds hz hconv
  let poly : Polygon ℂ 5 := ⟨z ∘ σ⟩
  set s : ℝ := Real.sqrt 5 - 1
  have hs_pos : 0 < s := by
    have h1 : (1 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hdelta5 : deltaMax 5 = 2 ^ 10 * s ^ 10 := by
    have h := normalizedDeltaMax_five
    rw [normalizedDeltaMax_def, Nat.cast_ofNat] at h
    calc deltaMax 5 = (deltaMax 5 / (5 : ℝ) ^ 5) * (5 : ℝ) ^ 5 := by ring
      _ = ((4 / 5 : ℝ) ^ 5 * s ^ 10) * (5 : ℝ) ^ 5 := by rw [h]
      _ = 2 ^ 10 * s ^ 10 := by ring
  let S : ℝ := ∏ k : Fin 5, ‖poly (k + 1) - poly k‖
  let D : ℝ := ∏ k : Fin 5, ‖poly (k + 2) - poly k‖
  have hS_nn : 0 ≤ S := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  have hD_nn : 0 ≤ D := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  have hdisc_poly : discProd poly = 2 ^ 10 * s ^ 10 := by
    have hcomp := discProd_comp_equiv z σ
    change discProd poly = discProd z at hcomp
    rw [hcomp, hz.discProd_eq, hdelta5]
  have hSD_eq : S ^ 2 * D ^ 2 = (s ^ 5) ^ 2 * (2 ^ 5) ^ 2 := by
    rw [← discProd_fin_five poly, hdisc_poly]
    ring
  have hS2_le : S ^ 2 ≤ (s ^ 5) ^ 2 := pow_le_pow_left₀ hS_nn hside_le 2
  have hD2_le : D ^ 2 ≤ (2 ^ 5) ^ 2 := pow_le_pow_left₀ hD_nn hdiag_le 2
  have hS_pos : 0 < S := by
    by_contra hle
    have hS0 : S = 0 := le_antisymm (not_lt.mp hle) hS_nn
    rw [hS0, zero_pow (by norm_num), zero_mul] at hSD_eq
    have : 0 < (s ^ 5) ^ 2 * (2 ^ 5) ^ 2 := by positivity
    linarith
  have hS_eq : S = s ^ 5 := by
    have hS2_eq : S ^ 2 = (s ^ 5) ^ 2 := by nlinarith
    exact (sq_eq_sq₀ hS_nn (by positivity)).mp hS2_eq
  have hD_eq : D = 2 ^ 5 := by
    have hD2_eq : D ^ 2 = (2 ^ 5) ^ 2 := by nlinarith [sq_pos_of_pos hS_pos]
    exact (sq_eq_sq₀ hD_nn (by positivity)).mp hD2_eq
  have hdiag_all : ∀ k : Fin 5, ‖poly (k + 2) - poly k‖ = 2 := by
    intro k
    by_contra hne
    have hlt : ‖poly (k + 2) - poly k‖ < 2 :=
      lt_of_le_of_ne ((isDiamTwoFeasible_iff z).mp hz.feasible (σ (k + 2)) (σ k)) hne
    have hrest : ∏ j ∈ Finset.univ.erase k, ‖poly (j + 2) - poly j‖ ≤ 2 ^ 4 := by
      calc ∏ j ∈ Finset.univ.erase k, ‖poly (j + 2) - poly j‖
          ≤ ∏ _j ∈ Finset.univ.erase k, (2 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦
              (isDiamTwoFeasible_iff z).mp hz.feasible (σ (j + 2)) (σ j)
        _ = 2 ^ 4 := by simp [Finset.card_erase_of_mem (Finset.mem_univ k)]
    have hD_lt : D < 2 ^ 5 := by
      dsimp [D]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      calc ‖poly (k + 2) - poly k‖ * ∏ j ∈ Finset.univ.erase k, ‖poly (j + 2) - poly j‖
          ≤ ‖poly (k + 2) - poly k‖ * 2 ^ 4 := mul_le_mul_of_nonneg_left hrest (norm_nonneg _)
        _ < 2 * 2 ^ 4 := mul_lt_mul_of_pos_right hlt (by positivity)
        _ = 2 ^ 5 := by ring
    linarith
  have hsum_le' : ∑ k : Fin 5, ‖poly (k + 1) - poly k‖ ≤ 5 * s := hsum_le
  have hsum_eq : ∑ k : Fin 5, ‖poly (k + 1) - poly k‖ = 5 * s := by
    have ham := prod_fin_five_le_sum_div_five_pow
      (a := fun k : Fin 5 ↦ ‖poly (k + 1) - poly k‖) (fun _ ↦ norm_nonneg _)
    have hge : s ^ 5 ≤ ((∑ k : Fin 5, ‖poly (k + 1) - poly k‖) / 5) ^ 5 := by
      simpa [S, hS_eq] using ham
    have hge_base : s ≤ (∑ k : Fin 5, ‖poly (k + 1) - poly k‖) / 5 := by
      by_contra hlt; push Not at hlt
      have hdiv_nn : 0 ≤ (∑ k : Fin 5, ‖poly (k + 1) - poly k‖) / 5 :=
        div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by norm_num)
      exact absurd hge (not_le.mpr (pow_lt_pow_left₀ hlt hdiv_nn (by norm_num)))
    linarith
  have hside_const : ∀ i j : Fin 5, ‖poly (i + 1) - poly i‖ = ‖poly (j + 1) - poly j‖ :=
    eq_of_prod_fin_five_eq_sum_div_five_pow (fun _ ↦ norm_nonneg _) (by
      change S = ((∑ k : Fin 5, ‖poly (k + 1) - poly k‖) / 5) ^ 5
      rw [hS_eq, hsum_eq]
      ring)
  have hside_all : ∀ k : Fin 5, ‖poly (k + 1) - poly k‖ = s := by
    intro k
    have hsum5 : ∑ j : Fin 5, ‖poly (j + 1) - poly j‖ = 5 * ‖poly (k + 1) - poly k‖ := by
      rw [Finset.sum_congr rfl fun j _ ↦ hside_const j k, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, Nat.cast_ofNat]
    linarith
  let e : Fin 5 → ℂ := fun k ↦ poly (k + 1) - poly k
  have he_norm : ∀ k : Fin 5, ‖e k‖ = s := hside_all
  have he_ne : ∀ k : Fin 5, e k ≠ 0 :=
    fun k ↦ norm_ne_zero_iff.mp (by rw [he_norm k]; exact hs_pos.ne')
  let ζ : ℂ := rootsOfUnity 5 1
  have hζ_re_im : ζ = ((Real.cos (2 * Real.pi / 5) : ℝ) : ℂ) +
      ((Real.sin (2 * Real.pi / 5) : ℝ) : ℂ) * Complex.I := by
    have harg : (2 * (Real.pi : ℂ) * Complex.I * (((1 : Fin 5) : ℕ) : ℂ) / ((5 : ℕ) : ℂ)) =
        ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
      simp only [Fin.val_one, Nat.cast_one, Nat.cast_ofNat, Complex.ofReal_div, Complex.ofReal_mul,
        Complex.ofReal_ofNat]
      ring
    dsimp [ζ]
    rw [rootsOfUnity_def, harg, Complex.exp_ofReal_mul_I]
  have hw_eq : ∀ k : Fin 5, e (k + 1) = ζ * e k := by
    intro k
    let w : ℂ := e (k + 1) / e k
    have hw_norm : ‖w‖ = 1 := by rw [norm_div, he_norm (k + 1), he_norm k, div_self hs_pos.ne']
    have hw_sq : w.re ^ 2 + w.im ^ 2 = 1 := by
      simpa [hw_norm] using (norm_sq_complex_eq w).symm
    have hw_add1 : ‖w + 1‖ = 2 / s := by
      have heq : w + 1 = (poly (k + 2) - poly k) / e k := by
        have h1 : e (k + 1) + e k = poly (k + 2) - poly k := by
          dsimp [e]; rw [add_assoc, show (1 + 1 : Fin 5) = 2 by decide]; ring
        rw [show w = e (k + 1) / e k from rfl, ← div_self (he_ne k), ← add_div, h1]
      rw [heq, norm_div, hdiag_all k, he_norm k]
    have hw_add1_sq : (w.re + 1) ^ 2 + w.im ^ 2 = 4 / s ^ 2 := by
      have h := norm_sq_complex_eq (w + 1)
      rw [hw_add1, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero] at h
      rw [← h, div_pow]; norm_num
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hre_eq : w.re = Real.cos (2 * Real.pi / 5) := by
      rw [cos_two_pi_div_five_eq]
      have hs2_ne : s ^ 2 ≠ 0 := (sq_pos_of_pos hs_pos).ne'
      have h4 : (2 + 2 * w.re) * s ^ 2 = 4 := by
        have h22 : 2 + 2 * w.re = 4 / s ^ 2 := by linarith
        calc (2 + 2 * w.re) * s ^ 2 = (4 / s ^ 2) * s ^ 2 := by rw [h22]
          _ = 4 := div_mul_cancel₀ 4 hs2_ne
      have hs_eq : s ^ 2 = 6 - 2 * Real.sqrt 5 := by dsimp [s]; nlinarith
      have hmul : ((2 + 2 * w.re) - (2 + 2 * ((Real.sqrt 5 - 1) / 4))) * s ^ 2 = 0 := by
        rw [sub_mul, h4, hs_eq]; nlinarith
      have hzero : 2 + 2 * w.re - (2 + 2 * ((Real.sqrt 5 - 1) / 4)) = 0 :=
        (mul_eq_zero.mp hmul).resolve_right hs2_ne
      linarith
    have hw_im_pos : 0 < w.im := by
      let : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
      have harea : 0 < Complex.orientation.areaForm (e k) (e (k + 1)) := by
        have hk := hconv.areaForm_edgeVec_pos k
        change 0 < Complex.orientation.areaForm (poly.edgeVec k) (poly.edgeVec (finRotate 5 k))
          at hk
        rw [Polygon.edgeVec_def, Polygon.edgeVec_def, finRotate_apply, finRotate_apply,
          vsub_eq_sub, vsub_eq_sub] at hk
        exact hk
      have hconj : e k * starRingEnd ℂ (e k) = ((s ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, he_norm k, Complex.ofReal_pow]
      have hstar_ne : starRingEnd ℂ (e k) ≠ 0 := by
        intro h0; apply he_ne k; simpa using congrArg (starRingEnd ℂ) h0
      have hw_rot : w = (starRingEnd ℂ (e k) * e (k + 1)) / ((s ^ 2 : ℝ) : ℂ) := by
        dsimp [w]
        rw [← hconj, mul_comm (e k) (starRingEnd ℂ (e k)), mul_div_mul_left _ _ hstar_ne]
      rw [hw_rot, Complex.div_ofReal_im, ← Complex.areaForm]
      exact div_pos harea (sq_pos_of_pos hs_pos)
    have him_eq : w.im = Real.sin (2 * Real.pi / 5) := by
      have him_sq : w.im ^ 2 = Real.sin (2 * Real.pi / 5) ^ 2 := by
        rw [hre_eq] at hw_sq
        linarith [Real.sin_sq_add_cos_sq (2 * Real.pi / 5)]
      exact (sq_eq_sq₀ hw_im_pos.le sin_two_pi_div_five_pos.le).mp him_sq
    have hw_zeta : w = ζ := by
      rw [hζ_re_im]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, hre_eq]
        ring
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, Complex.I_re, him_eq]
        ring
    rw [← hw_zeta]
    dsimp [w]
    exact (div_mul_cancel₀ (e (k + 1)) (he_ne k)).symm
  exact congruent_regularOddDiamTwo_five_of_edge_rot z σ (fun k ↦ hw_eq k) (he_norm 0)

end Papers.arxiv_2603_07088
