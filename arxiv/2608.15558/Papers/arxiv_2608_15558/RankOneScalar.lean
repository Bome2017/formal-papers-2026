module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zeng, Houde Liu, Kurunathan
   Ratnavelu, "A Counterexample to the Tang Zhang Schatten Norm Conjecture and Sharp Positive
   Results", arXiv:2608.15558, https://arxiv.org/abs/2608.15558. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15558.Defs

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Scalar Profile Optimization and Power-Sum Inequalities for arXiv:2608.15558

This module formalizes the scalar reduction profile `F_{p,m}(y)`, its unimodal maximization and
unique maximizer at `tangZhangRoot p m` for `2 ≤ p` and `2 ≤ m`, and the finite power-sum and
convexity denominator inequalities with exact equality characterization under standard Lean
axioms.

## Main declarations

- **Rank-one scalar profile `F_{p,m}`**: `Papers.arxiv_2608_15558.rankOneProfile` (`_def`,
  `_apply`, `rankOneProfile_pos`, `rankOneProfile_tangZhangRoot`).
- **Characteristic polynomial and profile monotonicity**:
  `Papers.arxiv_2608_15558.strictMonoOn_tangZhangPoly_of_two_le`,
  `Papers.arxiv_2608_15558.hasDerivAt_log_rankOneProfile`,
  `Papers.arxiv_2608_15558.strictMonoOn_log_rankOneProfile`,
  `Papers.arxiv_2608_15558.strictAntiOn_log_rankOneProfile`,
  `Papers.arxiv_2608_15558.rankOneProfile_lt_tangZhangConst_of_ne`,
  `Papers.arxiv_2608_15558.rankOneProfile_le_tangZhangConst`,
  `Papers.arxiv_2608_15558.rankOneProfile_eq_tangZhangConst_iff`.
- **Power-sum and convexity denominator inequalities**:
  `Papers.arxiv_2608_15558.sum_rpow_le_rpow_sum`,
  `Papers.arxiv_2608_15558.rpow_sum_div_le_sum_rpow`,
  `Papers.arxiv_2608_15558.rpow_sum_div_eq_sum_rpow_iff`.

## Source correspondence

Corresponds to the scalar steps of Section 3 of `paper.tex`
(`arXiv:2608.15558`):
- Trace-power inequality: `sum_rpow_le_rpow_sum`.
- Denominator convexity and equality characterization: `rpow_sum_div_le_sum_rpow`,
  `rpow_sum_div_eq_sum_rpow_iff`.
- Profile function `\label{eq:scalar-reduction}` and its maximization on `[1, ∞)`:
  `rankOneProfile`, `strictMonoOn_tangZhangPoly_of_two_le`, `rankOneProfile_le_tangZhangConst`,
  `rankOneProfile_eq_tangZhangConst_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_15558

open Filter Set Topology

/-! ### Rank-One Scalar Profile Function -/

section RankOneProfile

/-- The **scalar rank-one profile function**
`F_{p,m}(y) = √(y * (y + m - 1)) / (y ^ p + m - 1) ^ (1 / p)`. -/
def rankOneProfile (p : ℝ) (m : ℕ) (y : ℝ) : ℝ :=
  √(y * (y + (m : ℝ) - 1)) / (y ^ p + (m : ℝ) - 1) ^ (1 / p)

/-- Definitional expansion of `rankOneProfile`. -/
theorem rankOneProfile_def :
    rankOneProfile = fun (p : ℝ) (m : ℕ) (y : ℝ) ↦
      √(y * (y + (m : ℝ) - 1)) / (y ^ p + (m : ℝ) - 1) ^ (1 / p) := by
  delta rankOneProfile; rfl

/-- Pointwise evaluation formula for `rankOneProfile`. -/
@[simp, grind =]
theorem rankOneProfile_apply (p : ℝ) (m : ℕ) (y : ℝ) :
    rankOneProfile p m y = √(y * (y + (m : ℝ) - 1)) / (y ^ p + (m : ℝ) - 1) ^ (1 / p) := by
  rw [rankOneProfile_def]

/-- For `0 < p`, `2 ≤ m`, and `0 < y`, the profile value `rankOneProfile p m y` is strictly
positive. -/
theorem rankOneProfile_pos {p : ℝ} {m : ℕ} {y : ℝ} (_hp : 0 < p) (hm : 2 ≤ m) (hy : 0 < y) :
    0 < rankOneProfile p m y := by
  rw [rankOneProfile_apply]
  have hm_cast : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
  have hnum : 0 < y * (y + (m : ℝ) - 1) := mul_pos hy (by linarith)
  have hden : 0 < y ^ p + (m : ℝ) - 1 := by
    have hyp : 0 < y ^ p := Real.rpow_pos_of_pos hy p
    linarith
  exact div_pos (Real.sqrt_pos.mpr hnum) (Real.rpow_pos_of_pos hden (1 / p))

/-- At `tangZhangRoot p m`, the scalar profile equals `tangZhangConst p m` (`1 < p`, `1 ≤ m`). -/
theorem rankOneProfile_tangZhangRoot {p : ℝ} {m : ℕ} (_hp : 1 < p) (_hm : 1 ≤ m) :
    rankOneProfile p m (tangZhangRoot p m) = tangZhangConst p m := by
  rw [rankOneProfile_apply, tangZhangConst_def]

end RankOneProfile

/-! ### Unimodal Maximization of `rankOneProfile` on `[1, ∞)` -/

section ProfileOptimization

/-- For `2 ≤ p`, the characteristic polynomial `y ↦ y ^ p - 2 * y - (m - 1)` is strictly
increasing on `[1, ∞)` (even at `p = 2`, where its derivative vanishes only at `y = 1`). -/
theorem strictMonoOn_tangZhangPoly_of_two_le {p : ℝ} {m : ℕ} (hp : 2 ≤ p) :
    StrictMonoOn (fun y : ℝ ↦ y ^ p - 2 * y - ((m : ℝ) - 1)) (Ici 1) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun y ↦ p * y ^ (p - 1) - 2)
    (convex_Ici 1) ?_ ?_ ?_
  · intro y hy
    have hy0 : (0 : ℝ) < y := zero_lt_one.trans_le hy
    exact (((Real.continuousAt_rpow_const y p (Or.inl hy0.ne')).sub
      (continuousAt_const.mul continuousAt_id)).sub continuousAt_const).continuousWithinAt
  · intro y hy
    rw [interior_Ici] at hy
    have hy0 : (0 : ℝ) < y := zero_lt_one.trans hy
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ p - 2 * t - ((m : ℝ) - 1))
        (p * y ^ (p - 1) - 2) y := by
      refine (((Real.hasDerivAt_rpow_const (p := p) (Or.inl hy0.ne')).sub
        ((hasDerivAt_id y).const_mul 2)).sub (hasDerivAt_const y ((m : ℝ) - 1))).congr_deriv ?_
      ring
    exact hd.hasDerivWithinAt
  · intro y hy
    rw [interior_Ici] at hy
    have hp1 : 0 < p - 1 := by linarith
    have hrpow : 1 < y ^ (p - 1) := Real.one_lt_rpow hy hp1
    have hmul : 2 < p * y ^ (p - 1) := by nlinarith
    linarith

/-- Logarithmic derivative of `rankOneProfile p m` on `(0, ∞)` for `0 < p` and `2 ≤ m`. -/
theorem hasDerivAt_log_rankOneProfile {p : ℝ} {m : ℕ} {y : ℝ}
    (hp : 0 < p) (hm : 2 ≤ m) (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ Real.log (rankOneProfile p m t))
      (((m : ℝ) - 1) * (2 * y + ((m : ℝ) - 1) - y ^ p) /
        (2 * y * (y + (m : ℝ) - 1) * (y ^ p + (m : ℝ) - 1))) y := by
  let μ : ℝ := (m : ℝ) - 1
  have hm_cast : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
  have hμ : 0 < μ := by dsimp only [μ]; linarith
  have hev : (fun t : ℝ ↦ Real.log (rankOneProfile p m t)) =ᶠ[𝓝 y]
      (fun t : ℝ ↦ Real.log (t * (t + μ)) / 2 - Real.log (t ^ p + μ) / p) := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
    have ht_pos : 0 < t := ht
    have hnum : 0 < t * (t + μ) := mul_pos ht_pos (add_pos ht_pos hμ)
    have hden : 0 < t ^ p + μ := add_pos (Real.rpow_pos_of_pos ht_pos p) hμ
    have h1 : t + (m : ℝ) - 1 = t + μ := by dsimp only [μ]; ring
    have h2 : t ^ p + (m : ℝ) - 1 = t ^ p + μ := by dsimp only [μ]; ring
    rw [rankOneProfile_apply, h1, h2,
      Real.log_div (Real.sqrt_pos.mpr hnum).ne' (Real.rpow_pos_of_pos hden (1 / p)).ne',
      Real.log_sqrt hnum.le, Real.log_rpow hden]
    ring
  have hyμ : 0 < y + μ := add_pos hy hμ
  have hypμ : 0 < y ^ p + μ := add_pos (Real.rpow_pos_of_pos hy p) hμ
  have hd1 : HasDerivAt (fun t ↦ Real.log (t * (t + μ)) / 2)
      ((1 * (y + μ) + y * (1 + 0)) / (y * (y + μ)) / 2) y :=
    (((hasDerivAt_id y).mul ((hasDerivAt_id y).add (hasDerivAt_const y μ))).log
      (mul_pos hy hyμ).ne').div_const 2
  have hd2 : HasDerivAt (fun t ↦ Real.log (t ^ p + μ) / p)
      ((p * y ^ (p - 1) + 0) / (y ^ p + μ) / p) y :=
    (((Real.hasDerivAt_rpow_const (p := p) (Or.inl hy.ne')).add
      (hasDerivAt_const y μ)).log hypμ.ne').div_const p
  have hy_rpow : y * y ^ (p - 1) = y ^ p := by
    calc y * y ^ (p - 1)
        = y ^ (1 : ℝ) * y ^ (p - 1) := by rw [Real.rpow_one]
      _ = y ^ (1 + (p - 1)) := (Real.rpow_add hy 1 (p - 1)).symm
      _ = y ^ p := by ring_nf
  have hd : HasDerivAt (fun t ↦ Real.log (t * (t + μ)) / 2 - Real.log (t ^ p + μ) / p)
      (μ * (2 * y + μ - y ^ p) / (2 * y * (y + μ) * (y ^ p + μ))) y := by
    refine (hd1.sub hd2).congr_deriv ?_
    have hp_ne : p ≠ 0 := hp.ne'
    have hy_ne : y ≠ 0 := hy.ne'
    have hyμ_ne : y + μ ≠ 0 := hyμ.ne'
    have hypμ_ne : y ^ p + μ ≠ 0 := hypμ.ne'
    field_simp
    linear_combination -2 * (y + μ) * p * hy_rpow
  have h1 : y + (m : ℝ) - 1 = y + μ := by dsimp only [μ]; ring
  have h2 : y ^ p + (m : ℝ) - 1 = y ^ p + μ := by dsimp only [μ]; ring
  rw [h1, h2]
  exact hd.congr_of_eventuallyEq hev

/-- For `2 ≤ p` and `2 ≤ m`, `Real.log ∘ rankOneProfile p m` is strictly increasing on
`[1, tangZhangRoot p m]`. -/
theorem strictMonoOn_log_rankOneProfile {p : ℝ} {m : ℕ} (hp : 2 ≤ p) (hm : 2 ≤ m) :
    StrictMonoOn (fun y : ℝ ↦ Real.log (rankOneProfile p m y)) (Icc 1 (tangZhangRoot p m)) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hm1 : 1 ≤ m := by omega
  have hm_cast : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
  have hμ : 0 < (m : ℝ) - 1 := by linarith
  let f' : ℝ → ℝ := fun y ↦
    ((m : ℝ) - 1) * (2 * y + ((m : ℝ) - 1) - y ^ p) /
      (2 * y * (y + (m : ℝ) - 1) * (y ^ p + (m : ℝ) - 1))
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := f')
    (convex_Icc 1 (tangZhangRoot p m)) ?_ ?_ ?_
  · intro y hy
    have hy0 : 0 < y := zero_lt_one.trans_le hy.1
    exact (hasDerivAt_log_rankOneProfile hp0 hm hy0).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    have hy0 : 0 < y := zero_lt_one.trans hy.1
    exact (hasDerivAt_log_rankOneProfile hp0 hm hy0).hasDerivWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    have hy0 : 0 < y := zero_lt_one.trans hy.1
    have hx₀_ge : (1 : ℝ) ≤ tangZhangRoot p m := (one_lt_tangZhangRoot hp1 hm1).le
    have hpoly_lt :
        y ^ p - 2 * y - ((m : ℝ) - 1) <
          (tangZhangRoot p m) ^ p - 2 * tangZhangRoot p m - ((m : ℝ) - 1) :=
      strictMonoOn_tangZhangPoly_of_two_le hp hy.1.le hx₀_ge hy.2
    rw [tangZhangRoot_sub_eq_zero hp1 hm1] at hpoly_lt
    have hnum : 0 < ((m : ℝ) - 1) * (2 * y + ((m : ℝ) - 1) - y ^ p) :=
      mul_pos hμ (by linarith)
    have hden : 0 < 2 * y * (y + (m : ℝ) - 1) * (y ^ p + (m : ℝ) - 1) := by
      have h1 : 0 < y + (m : ℝ) - 1 := by linarith
      have h2 : 0 < y ^ p + (m : ℝ) - 1 := by
        have hyp : 0 < y ^ p := Real.rpow_pos_of_pos hy0 p
        linarith
      positivity
    exact div_pos hnum hden

/-- For `2 ≤ p` and `2 ≤ m`, `Real.log ∘ rankOneProfile p m` is strictly decreasing on
`[tangZhangRoot p m, ∞)`. -/
theorem strictAntiOn_log_rankOneProfile {p : ℝ} {m : ℕ} (hp : 2 ≤ p) (hm : 2 ≤ m) :
    StrictAntiOn (fun y : ℝ ↦ Real.log (rankOneProfile p m y)) (Ici (tangZhangRoot p m)) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hm1 : 1 ≤ m := by omega
  have hm_cast : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
  have hμ : 0 < (m : ℝ) - 1 := by linarith
  have hx₀_gt : 1 < tangZhangRoot p m := one_lt_tangZhangRoot hp1 hm1
  let f' : ℝ → ℝ := fun y ↦
    ((m : ℝ) - 1) * (2 * y + ((m : ℝ) - 1) - y ^ p) /
      (2 * y * (y + (m : ℝ) - 1) * (y ^ p + (m : ℝ) - 1))
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := f') (convex_Ici (tangZhangRoot p m)) ?_ ?_ ?_
  · intro y hy
    have hy0 : 0 < y := zero_lt_one.trans (hx₀_gt.trans_le hy)
    exact (hasDerivAt_log_rankOneProfile hp0 hm hy0).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Ici] at hy
    have hy0 : 0 < y := zero_lt_one.trans (hx₀_gt.trans hy)
    exact (hasDerivAt_log_rankOneProfile hp0 hm hy0).hasDerivWithinAt
  · intro y hy
    rw [interior_Ici] at hy
    have hy_gt1 : 1 < y := hx₀_gt.trans hy
    have hy0 : 0 < y := zero_lt_one.trans hy_gt1
    have hpoly_lt :
        (tangZhangRoot p m) ^ p - 2 * tangZhangRoot p m - ((m : ℝ) - 1) <
          y ^ p - 2 * y - ((m : ℝ) - 1) :=
      strictMonoOn_tangZhangPoly_of_two_le hp hx₀_gt.le hy_gt1.le hy
    rw [tangZhangRoot_sub_eq_zero hp1 hm1] at hpoly_lt
    have hnum : ((m : ℝ) - 1) * (2 * y + ((m : ℝ) - 1) - y ^ p) < 0 :=
      mul_neg_of_pos_of_neg hμ (by linarith)
    have hden : 0 < 2 * y * (y + (m : ℝ) - 1) * (y ^ p + (m : ℝ) - 1) := by
      have h1 : 0 < y + (m : ℝ) - 1 := by linarith
      have h2 : 0 < y ^ p + (m : ℝ) - 1 := by
        have hyp : 0 < y ^ p := Real.rpow_pos_of_pos hy0 p
        linarith
      positivity
    exact div_neg_of_neg_of_pos hnum hden

/-- Strict scalar upper bound away from the root: for `2 ≤ p`, `2 ≤ m`, and `1 ≤ y` with
`y ≠ tangZhangRoot p m`, `rankOneProfile p m y < tangZhangConst p m`. -/
theorem rankOneProfile_lt_tangZhangConst_of_ne {p : ℝ} {m : ℕ} (hp : 2 ≤ p) (hm : 2 ≤ m)
    {y : ℝ} (hy : 1 ≤ y) (hne : y ≠ tangZhangRoot p m) :
    rankOneProfile p m y < tangZhangConst p m := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hm1 : 1 ≤ m := by omega
  have hx₀_gt : 1 < tangZhangRoot p m := one_lt_tangZhangRoot hp1 hm1
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have hx₀0 : 0 < tangZhangRoot p m := zero_lt_one.trans hx₀_gt
  have hlog_lt : Real.log (rankOneProfile p m y) <
      Real.log (rankOneProfile p m (tangZhangRoot p m)) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact strictMonoOn_log_rankOneProfile hp hm ⟨hy, hlt.le⟩ ⟨hx₀_gt.le, le_rfl⟩ hlt
    · exact strictAntiOn_log_rankOneProfile hp hm self_mem_Ici hgt.le hgt
  rw [← rankOneProfile_tangZhangRoot hp1 hm1]
  exact (Real.log_lt_log_iff (rankOneProfile_pos hp0 hm hy0)
    (rankOneProfile_pos hp0 hm hx₀0)).mp hlog_lt

/-- Scalar profile maximization bound: for `2 ≤ p`, `2 ≤ m`, and `1 ≤ y`,
`rankOneProfile p m y ≤ tangZhangConst p m`. -/
theorem rankOneProfile_le_tangZhangConst {p : ℝ} {m : ℕ} (hp : 2 ≤ p) (hm : 2 ≤ m)
    {y : ℝ} (hy : 1 ≤ y) :
    rankOneProfile p m y ≤ tangZhangConst p m := by
  by_cases hne : y = tangZhangRoot p m
  · subst hne
    exact (rankOneProfile_tangZhangRoot (by linarith) (by omega)).le
  · exact (rankOneProfile_lt_tangZhangConst_of_ne hp hm hy hne).le

/-- Uniqueness of the scalar profile maximizer on `[1, ∞)`: for `2 ≤ p`, `2 ≤ m`, and `1 ≤ y`,
`rankOneProfile p m y = tangZhangConst p m ↔ y = tangZhangRoot p m`. -/
theorem rankOneProfile_eq_tangZhangConst_iff {p : ℝ} {m : ℕ} (hp : 2 ≤ p) (hm : 2 ≤ m)
    {y : ℝ} (hy : 1 ≤ y) :
    rankOneProfile p m y = tangZhangConst p m ↔ y = tangZhangRoot p m := by
  refine ⟨fun heq ↦ ?_, fun hy_eq ↦ ?_⟩
  · by_contra hne
    exact (rankOneProfile_lt_tangZhangConst_of_ne hp hm hy hne).ne heq
  · rw [hy_eq]
    exact rankOneProfile_tangZhangRoot (by linarith) (by omega)

end ProfileOptimization

/-! ### Power-Sum and Convexity Denominator Inequalities -/

section PowerSumInequalities

/-- Subadditivity of `q`-th powers (`1 ≤ q`) for finite sums of nonnegative reals:
`∑ i ∈ s, a i ^ q ≤ (∑ i ∈ s, a i) ^ q`. -/
theorem sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) {q : ℝ} (hq : 1 ≤ q)
    {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, a i ^ q ≤ (∑ i ∈ s, a i) ^ q := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hS_nonneg : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg ha
  rcases hS_nonneg.eq_or_lt with hS0 | hS_pos
  · have hzero : ∀ i ∈ s, a i = 0 := (Finset.sum_eq_zero_iff_of_nonneg ha).mp hS0.symm
    have hsum0 : ∑ i ∈ s, a i ^ q = 0 := Finset.sum_eq_zero fun i hi ↦ by
      rw [hzero i hi, Real.zero_rpow hq0.ne']
    rw [hsum0, ← hS0, Real.zero_rpow hq0.ne']
  · have hSq_pos : 0 < (∑ i ∈ s, a i) ^ q := Real.rpow_pos_of_pos hS_pos q
    have hdiv_le : ∑ i ∈ s, a i ^ q / (∑ j ∈ s, a j) ^ q ≤ 1 := by
      calc ∑ i ∈ s, a i ^ q / (∑ j ∈ s, a j) ^ q
          = ∑ i ∈ s, (a i / ∑ j ∈ s, a j) ^ q := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [Real.div_rpow (ha i hi) hS_pos.le]
        _ ≤ ∑ i ∈ s, a i / ∑ j ∈ s, a j := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hle1 : a i / ∑ j ∈ s, a j ≤ 1 :=
              (div_le_one hS_pos).mpr (Finset.single_le_sum ha hi)
            have hnonneg : 0 ≤ a i / ∑ j ∈ s, a j := div_nonneg (ha i hi) hS_pos.le
            exact Real.rpow_le_self_of_le_one hnonneg hle1 hq
        _ = (∑ i ∈ s, a i) / ∑ j ∈ s, a j := (Finset.sum_div s a (∑ j ∈ s, a j)).symm
        _ = 1 := div_self hS_pos.ne'
    rw [← Finset.sum_div] at hdiv_le
    exact (div_le_one hSq_pos).mp hdiv_le

/-- Convexity lower bound for `p`-th power sums (`1 < p`) over a nonempty finite set:
`(∑ i ∈ s, a i) ^ p / (#s) ^ (p - 1) ≤ ∑ i ∈ s, a i ^ p`. -/
theorem rpow_sum_div_le_sum_rpow {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {p : ℝ} (hp : 1 < p) {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, a i) ^ p / ((s.card : ℝ) ^ (p - 1)) ≤ ∑ i ∈ s, a i ^ p := by
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hden_pos : 0 < (s.card : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos hcard_pos (p - 1)
  exact (div_le_iff₀' hden_pos).mpr
    (Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg s hp.le ha)

private lemma bregman_rpow_nonneg_and_pos_of_ne {p c x : ℝ} (hp : 1 < p)
    (hc : 0 ≤ c) (hx : 0 ≤ x) :
    0 ≤ x ^ p - c ^ p - p * c ^ (p - 1) * (x - c) ∧
      (x ≠ c → 0 < x ^ p - c ^ p - p * c ^ (p - 1) * (x - c)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hcont : Continuous (fun t : ℝ ↦ t ^ p) :=
    continuous_id.rpow_const fun _ ↦ Or.inr hp0.le
  have hd : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ u ^ p) (p * t ^ (p - 1)) t :=
    fun t ↦ Real.hasDerivAt_rpow_const (Or.inr hp.le)
  have hstrict : ∀ {u v : ℝ}, 0 ≤ u → u < v → p * u ^ (p - 1) < p * v ^ (p - 1) :=
    fun hu huv ↦ mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hu huv hp1) hp0
  have hpos_of_ne : ∀ hne : x ≠ c, 0 < x ^ p - c ^ p - p * c ^ (p - 1) * (x - c) := by
    intro hne
    rcases lt_or_gt_of_ne hne with hxc | hcx
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
        (fun t : ℝ ↦ p * t ^ (p - 1)) hxc hcont.continuousOn (fun t _ ↦ hd t)
      have hderiv_lt : p * ξ ^ (p - 1) < p * c ^ (p - 1) :=
        hstrict (hx.trans hξ.1.le) hξ.2
      rw [hslope] at hderiv_lt
      have hmul : c ^ p - x ^ p < p * c ^ (p - 1) * (c - x) :=
        (div_lt_iff₀ (sub_pos.mpr hxc)).mp hderiv_lt
      linarith
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
        (fun t : ℝ ↦ p * t ^ (p - 1)) hcx hcont.continuousOn (fun t _ ↦ hd t)
      have hderiv_lt : p * c ^ (p - 1) < p * ξ ^ (p - 1) :=
        hstrict hc hξ.1
      rw [hslope] at hderiv_lt
      have hmul : p * c ^ (p - 1) * (x - c) < x ^ p - c ^ p :=
        (lt_div_iff₀ (sub_pos.mpr hcx)).mp hderiv_lt
      linarith
  refine ⟨?_, hpos_of_ne⟩
  by_cases hne : x = c
  · subst hne; ring_nf; exact le_rfl
  · exact (hpos_of_ne hne).le

/-- Exact equality characterization for the convexity denominator inequality (`1 < p`):
equality holds if and only if all terms on `s` equal their common mean. -/
theorem rpow_sum_div_eq_sum_rpow_iff {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {p : ℝ} (hp : 1 < p) {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, a i) ^ p / ((s.card : ℝ) ^ (p - 1)) = ∑ i ∈ s, a i ^ p ↔
      ∀ i ∈ s, a i = (∑ j ∈ s, a j) / s.card := by
  set n : ℝ := (s.card : ℝ)
  set S : ℝ := ∑ j ∈ s, a j
  set c : ℝ := S / n
  have hn_pos : 0 < n := Nat.cast_pos.mpr hs.card_pos
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg ha
  have hc_nonneg : 0 ≤ c := div_nonneg hS_nonneg hn_pos.le
  have hsum_c : ∑ _i ∈ s, c = S := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    change n * c = S
    dsimp only [c]
    exact mul_div_cancel₀ S hn_ne
  have hnrpow : n ^ p = n * n ^ (p - 1) := by
    calc n ^ p
        = n ^ (1 + (p - 1)) := by ring_nf
      _ = n ^ (1 : ℝ) * n ^ (p - 1) := Real.rpow_add hn_pos 1 (p - 1)
      _ = n * n ^ (p - 1) := by rw [Real.rpow_one]
  have hn_cp : n * c ^ p = S ^ p / n ^ (p - 1) := by
    have hden_ne : n ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hn_pos (p - 1)).ne'
    dsimp only [c]
    rw [Real.div_rpow hS_nonneg hn_pos.le, hnrpow]
    field_simp
  let b : ι → ℝ := fun i ↦ a i ^ p - c ^ p - p * c ^ (p - 1) * (a i - c)
  have hb_sum : ∑ i ∈ s, b i = (∑ i ∈ s, a i ^ p) - S ^ p / n ^ (p - 1) := by
    calc ∑ i ∈ s, b i
        = (∑ i ∈ s, a i ^ p) - (∑ _i ∈ s, c ^ p) -
            ∑ i ∈ s, p * c ^ (p - 1) * (a i - c) := by
          simp only [b, Finset.sum_sub_distrib]
      _ = (∑ i ∈ s, a i ^ p) - (∑ _i ∈ s, c ^ p) -
            p * c ^ (p - 1) * ∑ i ∈ s, (a i - c) := by
          rw [Finset.mul_sum]
      _ = (∑ i ∈ s, a i ^ p) - n * c ^ p - p * c ^ (p - 1) * (S - S) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_sub_distrib, hsum_c]
      _ = (∑ i ∈ s, a i ^ p) - S ^ p / n ^ (p - 1) := by
          rw [hn_cp]; ring
  have hb_nonneg : ∀ i ∈ s, 0 ≤ b i := fun i hi ↦
    (bregman_rpow_nonneg_and_pos_of_ne hp hc_nonneg (ha i hi)).1
  constructor
  · intro heq i hi
    have hb0 : ∑ j ∈ s, b j = 0 := by rw [hb_sum, ← heq, sub_self]
    have hbi : b i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hb_nonneg).mp hb0 i hi
    by_contra hne
    exact ((bregman_rpow_nonneg_and_pos_of_ne hp hc_nonneg (ha i hi)).2 hne).ne' hbi
  · intro hconst
    have hb0 : ∑ i ∈ s, b i = 0 := Finset.sum_eq_zero fun i hi ↦ by
      dsimp only [b]
      rw [hconst i hi]
      ring
    rw [hb_sum, sub_eq_zero] at hb0
    exact hb0.symm

end PowerSumInequalities

end Papers.arxiv_2608_15558
