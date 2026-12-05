module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chanatip Sujsuntinukul, Christophe
   Chesneau, "Variants of the Damascus inequality", arXiv:2601.00916 (v4),
   https://arxiv.org/abs/2601.00916, DOI: https://doi.org/10.1007/s11139-026-01345-1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00916.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.List.Sort
import Mathlib.Tactic.LinearCombination

/-!
# Linear Damascus Inequality for Five and Four Variables

This module formalizes Theorem 4.3 (`\label{m=5n=1}`) and its `(m, n) = (4, 1)` corollary from
Section 4 of Sujsuntinukul and Chesneau (`arXiv:2601.00916v4`), proving that `S_1^5 ≤ 0` on the
multiplicative constraint hypersurface `H_5` with equality if and only if all five coordinates
equal `1`, and deducing the corresponding inequality and equality characterization for `(4, 1)`.

## Main declarations

- `Papers.«arxiv-2601.00916».damascusSum_five_one_le_zero`
- `Papers.«arxiv-2601.00916».eq_ones_of_damascusSum_five_one_eq_zero`
- `Papers.«arxiv-2601.00916».damascusSum_four_one_le_zero`
- `Papers.«arxiv-2601.00916».eq_ones_of_damascusSum_four_one_eq_zero`

## Source correspondence

- `main.tex` (`arXiv:2601.00916v4`), Section 4:
  - Theorem 4.3 (`\label{m=5n=1}`): `damascusSum_five_one_le_zero`,
    `eq_ones_of_damascusSum_five_one_eq_zero`.
  - `(m, n) = (4, 1)` corollary (preceding Theorem 4.3 `\label{m=5n=1}`):
    `damascusSum_four_one_le_zero`, `eq_ones_of_damascusSum_four_one_eq_zero`.
-/

public section

namespace Papers.arxiv_2601_00916

open scoped BigOperators

/-! ### Elementary identities, monotonicity, and global maximum for `damascusTerm 1` -/

private lemma damascusTerm_one_eq (x : ℝ) :
    damascusTerm 1 x = (x - 1) / (x ^ 2 + 1) := by
  rw [damascusTerm_def]
  norm_num

private lemma sqrt_two_gt_one : (1 : ℝ) < Real.sqrt 2 := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_two_lt_bound : Real.sqrt 2 < 283 / 200 := by
  have hsq : Real.sqrt 2 < Real.sqrt ((283 / 200) ^ 2) :=
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rwa [Real.sqrt_sq (by norm_num)] at hsq

private lemma damascusTerm_one_le_max (x : ℝ) :
    damascusTerm 1 x ≤ (Real.sqrt 2 - 1) / 2 := by
  rw [damascusTerm_one_eq]
  have hd : 0 < x ^ 2 + 1 := by positivity
  rw [div_le_div_iff₀ hd (by norm_num)]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 - 1 := sub_pos.2 sqrt_two_gt_one
  have hid : (Real.sqrt 2 - 1) * (x ^ 2 + 1) - (x - 1) * 2 =
      (Real.sqrt 2 - 1) * (x - (Real.sqrt 2 + 1)) ^ 2 := by
    linear_combination (2 * x - Real.sqrt 2 - 1) * hsq
  have hnonneg : 0 ≤ (Real.sqrt 2 - 1) * (x - (Real.sqrt 2 + 1)) ^ 2 := by positivity
  linarith

private lemma damascusTerm_one_mono_Icc_two {x y : ℝ}
    (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy2 : y ≤ 2) :
    damascusTerm 1 x ≤ damascusTerm 1 y := by
  rw [damascusTerm_one_eq, damascusTerm_one_eq]
  have hdx : 0 < x ^ 2 + 1 := by positivity
  have hdy : 0 < y ^ 2 + 1 := by positivity
  rw [div_le_div_iff₀ hdx hdy]
  have hid : (y - 1) * (x ^ 2 + 1) - (x - 1) * (y ^ 2 + 1) =
      (y - x) * (2 - (x - 1) * (y - 1)) := by ring
  have hfac : (x - 1) * (y - 1) ≤ 1 := by nlinarith
  have hnonneg : 0 ≤ (y - x) * (2 - (x - 1) * (y - 1)) :=
    mul_nonneg (sub_nonneg.2 hxy) (by linarith)
  linarith

/-! ### Part A: Auxiliary logarithmic comparison function `f1` on `[117 / 500, ∞)` -/

private noncomputable def f1 (x : ℝ) : ℝ :=
  damascusTerm 1 x - (1 / 2) * Real.log x

private lemma f1_eq (x : ℝ) :
    f1 x = (x - 1) / (x ^ 2 + 1) - (1 / 2) * Real.log x := by
  rw [f1, damascusTerm_one_eq]

private lemma f1_one : f1 1 = 0 := by
  simp [f1_eq]

private lemma continuousOn_f1 : ContinuousOn f1 (Set.Ioi 0) := by
  have hfun : ContinuousOn (fun x : ℝ ↦ (x - 1) / (x ^ 2 + 1) - (1 / 2) * Real.log x)
      (Set.Ioi 0) := by
    refine (ContinuousOn.div (by fun_prop) (by fun_prop) fun x _ ↦ ?_).sub
      (continuousOn_const.mul (Real.continuousOn_log.mono fun x hx ↦ ne_of_gt hx))
    positivity
  exact hfun.congr fun x _ ↦ f1_eq x

private lemma hasDerivAt_f1 {x : ℝ} (hx : 0 < x) :
    HasDerivAt f1
      (-(x - 1) * (x + 1) * (x ^ 2 + 2 * x - 1) / (2 * x * (x ^ 2 + 1) ^ 2)) x := by
  have hden : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * x) x :=
    ((hasDerivAt_pow 2 x).add_const 1).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one])
  have h1 : HasDerivAt (fun t : ℝ ↦ (t - 1) / (t ^ 2 + 1))
      ((1 * (x ^ 2 + 1) - (x - 1) * (2 * x)) / (x ^ 2 + 1) ^ 2) x :=
    ((hasDerivAt_id x).sub_const 1).div hden (by positivity)
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log t) ((1 / 2) * x⁻¹) x :=
    (Real.hasDerivAt_log hx.ne').const_mul (1 / 2)
  have heq : f1 = fun t : ℝ ↦ (t - 1) / (t ^ 2 + 1) - (1 / 2) * Real.log t := by
    ext t
    exact f1_eq t
  rw [heq]
  refine (h1.sub h2).congr_deriv ?_
  have hden1 : x ^ 2 + 1 ≠ 0 := by positivity
  have hden2 : 2 * x * (x ^ 2 + 1) ^ 2 ≠ 0 := by positivity
  field_simp [hx.ne', hden1, hden2]
  ring

private lemma deriv_f1_eq {x : ℝ} (hx : 0 < x) :
    deriv f1 x = -(x - 1) * (x + 1) * (x ^ 2 + 2 * x - 1) / (2 * x * (x ^ 2 + 1) ^ 2) :=
  (hasDerivAt_f1 hx).deriv

private lemma deriv_f1_neg_of_lt_sqrt_sub {x : ℝ} (hx0 : 0 < x) (hxr : x < Real.sqrt 2 - 1) :
    deriv f1 x < 0 := by
  rw [deriv_f1_eq hx0]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr_pos : 0 < Real.sqrt 2 - 1 := sub_pos.2 sqrt_two_gt_one
  have hr_lt_one : Real.sqrt 2 - 1 < 1 := by linarith [sqrt_two_lt_bound]
  have hquad_eq : x ^ 2 + 2 * x - 1 =
      (x - (Real.sqrt 2 - 1)) * (x + (Real.sqrt 2 + 1)) := by
    linear_combination hsq
  have hquad_neg : x ^ 2 + 2 * x - 1 < 0 := by
    rw [hquad_eq]
    exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have hnum_neg : -(x - 1) * (x + 1) * (x ^ 2 + 2 * x - 1) < 0 := by
    have h1 : 0 < -(x - 1) * (x + 1) := mul_pos (by linarith) (by linarith)
    exact mul_neg_of_pos_of_neg h1 hquad_neg
  exact div_neg_of_neg_of_pos hnum_neg (by positivity)

private lemma deriv_f1_pos_of_between {x : ℝ}
    (hxr : Real.sqrt 2 - 1 < x) (hx1 : x < 1) :
    0 < deriv f1 x := by
  have hr_pos : 0 < Real.sqrt 2 - 1 := sub_pos.2 sqrt_two_gt_one
  have hx0 : 0 < x := by linarith
  rw [deriv_f1_eq hx0]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hquad_eq : x ^ 2 + 2 * x - 1 =
      (x - (Real.sqrt 2 - 1)) * (x + (Real.sqrt 2 + 1)) := by
    linear_combination hsq
  have hquad_pos : 0 < x ^ 2 + 2 * x - 1 := by
    rw [hquad_eq]
    exact mul_pos (by linarith) (by linarith)
  have hnum_pos : 0 < -(x - 1) * (x + 1) * (x ^ 2 + 2 * x - 1) := by
    have h1 : 0 < -(x - 1) * (x + 1) := mul_pos (by linarith) (by linarith)
    exact mul_pos h1 hquad_pos
  exact div_pos hnum_pos (by positivity)

private lemma deriv_f1_neg_of_one_lt {x : ℝ} (hx1 : 1 < x) :
    deriv f1 x < 0 := by
  have hx0 : 0 < x := by linarith
  rw [deriv_f1_eq hx0]
  have hquad_pos : 0 < x ^ 2 + 2 * x - 1 := by nlinarith
  have hnum_neg : -(x - 1) * (x + 1) * (x ^ 2 + 2 * x - 1) < 0 := by
    have h1 : -(x - 1) * (x + 1) < 0 := by nlinarith
    exact mul_neg_of_neg_of_pos h1 hquad_pos
  exact div_neg_of_neg_of_pos hnum_neg (by positivity)

private lemma strictAntiOn_f1_Ioc :
    StrictAntiOn f1 (Set.Ioc 0 (Real.sqrt 2 - 1)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (Real.sqrt 2 - 1))
    (continuousOn_f1.mono fun x hx ↦ hx.1) ?_
  rw [interior_Ioc]
  intro x hx
  exact deriv_f1_neg_of_lt_sqrt_sub hx.1 hx.2

private lemma strictMonoOn_f1_Icc :
    StrictMonoOn f1 (Set.Icc (Real.sqrt 2 - 1) 1) := by
  have hr_pos : 0 < Real.sqrt 2 - 1 := sub_pos.2 sqrt_two_gt_one
  refine strictMonoOn_of_deriv_pos (convex_Icc (Real.sqrt 2 - 1) 1)
    (continuousOn_f1.mono fun x hx ↦ lt_of_lt_of_le hr_pos hx.1) ?_
  rw [interior_Icc]
  intro x hx
  exact deriv_f1_pos_of_between hx.1 hx.2

private lemma strictAntiOn_f1_Ici :
    StrictAntiOn f1 (Set.Ici 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 1)
    (continuousOn_f1.mono fun x hx ↦ lt_of_lt_of_le zero_lt_one hx) ?_
  rw [interior_Ici]
  intro x hx
  exact deriv_f1_neg_of_one_lt hx

private lemma f1_anchor_lt_zero : f1 (117 / 500) < 0 := by
  rw [f1_eq]
  have hrat : ((117 / 500 : ℝ) - 1) / ((117 / 500 : ℝ) ^ 2 + 1) = -191500 / 263689 := by
    norm_num
  rw [hrat]
  have hexp_bound : (500 / 117 : ℝ) < Real.exp (383000 / 263689) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 383000 / 263689) 9
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    linarith [show (500 / 117 : ℝ) < 0 +
      (383000 / 263689 : ℝ) ^ 0 / (1 : ℕ) +
      (383000 / 263689 : ℝ) ^ 1 / (1 : ℕ) +
      (383000 / 263689 : ℝ) ^ 2 / (2 * 1 : ℕ) +
      (383000 / 263689 : ℝ) ^ 3 / (3 * (2 * 1) : ℕ) +
      (383000 / 263689 : ℝ) ^ 4 / (4 * (3 * (2 * 1)) : ℕ) +
      (383000 / 263689 : ℝ) ^ 5 / (5 * (4 * (3 * (2 * 1))) : ℕ) +
      (383000 / 263689 : ℝ) ^ 6 / (6 * (5 * (4 * (3 * (2 * 1)))) : ℕ) +
      (383000 / 263689 : ℝ) ^ 7 / (7 * (6 * (5 * (4 * (3 * (2 * 1))))) : ℕ) +
      (383000 / 263689 : ℝ) ^ 8 / (8 * (7 * (6 * (5 * (4 * (3 * (2 * 1)))))) : ℕ) by
        norm_num]
  have hlog : -383000 / 263689 < Real.log (117 / 500) := by
    rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
    have hinv : Real.exp (-383000 / 263689) = (Real.exp (383000 / 263689))⁻¹ := by
      rw [show (-383000 / 263689 : ℝ) = -(383000 / 263689) by ring, Real.exp_neg]
    rw [hinv, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    simpa using hexp_bound
  linarith

private lemma anchor_lt_sqrt_sub : (117 / 500 : ℝ) < Real.sqrt 2 - 1 := by
  have h : Real.sqrt ((617 / 500) ^ 2) < Real.sqrt 2 :=
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [Real.sqrt_sq (by norm_num)] at h
  linarith

private lemma sqrt_sub_le_one : Real.sqrt 2 - 1 ≤ 1 := by
  linarith [sqrt_two_lt_bound]

private lemma f1_nonpos_of_ge {x : ℝ} (hx : 117 / 500 ≤ x) : f1 x ≤ 0 := by
  rcases le_or_gt x (Real.sqrt 2 - 1) with h1 | h1
  · have hle : f1 x ≤ f1 (117 / 500) :=
      strictAntiOn_f1_Ioc.antitoneOn ⟨by norm_num, anchor_lt_sqrt_sub.le⟩
        ⟨by linarith, h1⟩ hx
    exact (hle.trans_lt f1_anchor_lt_zero).le
  · rcases le_or_gt x 1 with h2 | h2
    · have hle : f1 x ≤ f1 1 :=
        strictMonoOn_f1_Icc.monotoneOn ⟨h1.le, h2⟩ ⟨sqrt_sub_le_one, le_rfl⟩ h2
      rwa [f1_one] at hle
    · have hle : f1 x ≤ f1 1 :=
        strictAntiOn_f1_Ici.antitoneOn le_rfl h2.le h2.le
      rwa [f1_one] at hle

private lemma f1_eq_zero_iff_of_ge {x : ℝ} (hx : 117 / 500 ≤ x) :
    f1 x = 0 ↔ x = 1 := by
  constructor
  · intro heq
    rcases le_or_gt x (Real.sqrt 2 - 1) with h1 | h1
    · have hle : f1 x ≤ f1 (117 / 500) :=
        strictAntiOn_f1_Ioc.antitoneOn ⟨by norm_num, anchor_lt_sqrt_sub.le⟩
          ⟨by linarith, h1⟩ hx
      linarith [f1_anchor_lt_zero]
    · rcases lt_trichotomy x 1 with hlt | rfl | hgt
      · have hlt' : f1 x < f1 1 :=
          strictMonoOn_f1_Icc ⟨h1.le, hlt.le⟩ ⟨sqrt_sub_le_one, le_rfl⟩ hlt
        rw [f1_one] at hlt'
        linarith
      · rfl
      · have hlt' : f1 x < f1 1 :=
          strictAntiOn_f1_Ici le_rfl hgt.le hgt
        rw [f1_one] at hlt'
        linarith
  · rintro rfl
    exact f1_one

private lemma damascusSum_five_one_le_zero_of_all_ge {x : Fin 5 → ℝ}
    (hx : x ∈ constraintHypersurface 5) (hall : ∀ j, 117 / 500 ≤ x j) :
    damascusSum 5 1 x ≤ 0 := by
  rcases mem_constraintHypersurface_iff.mp hx with ⟨hxpos, hprod⟩
  have hlog_sum : ∑ j : Fin 5, Real.log (x j) = 0 := by
    rw [← Real.log_prod fun j _ ↦ (hxpos j).ne', hprod, Real.log_one]
  have hsum_eq : damascusSum 5 1 x = ∑ j : Fin 5, f1 (x j) := by
    rw [damascusSum_def]
    simp only [f1, Finset.sum_sub_distrib, ← Finset.mul_sum, hlog_sum, mul_zero, sub_zero]
  rw [hsum_eq]
  exact Finset.sum_nonpos fun j _ ↦ f1_nonpos_of_ge (hall j)

private lemma eq_ones_of_damascusSum_five_one_eq_zero_of_all_ge {x : Fin 5 → ℝ}
    (hx : x ∈ constraintHypersurface 5) (hall : ∀ j, 117 / 500 ≤ x j)
    (heq : damascusSum 5 1 x = 0) :
    x = fun _ ↦ 1 := by
  rcases mem_constraintHypersurface_iff.mp hx with ⟨hxpos, hprod⟩
  have hlog_sum : ∑ j : Fin 5, Real.log (x j) = 0 := by
    rw [← Real.log_prod fun j _ ↦ (hxpos j).ne', hprod, Real.log_one]
  have hsum_eq : ∑ j ∈ (Finset.univ : Finset (Fin 5)), f1 (x j) = 0 := by
    simp only [f1, Finset.sum_sub_distrib, ← Finset.mul_sum, hlog_sum, mul_zero, sub_zero]
    rw [← damascusSum_def]
    exact heq
  have hzero := (Finset.sum_eq_zero_iff_of_nonpos fun j _ ↦ f1_nonpos_of_ge (hall j)).mp hsum_eq
  ext j
  exact (f1_eq_zero_iff_of_ge (hall j)).mp (hzero j (Finset.mem_univ j))

/-! ### Part B: GA-concavity and subcase analysis when some coordinate is `< 117 / 500` -/

private lemma hasDerivAt_damascusTerm_one (w : ℝ) :
    HasDerivAt (damascusTerm 1) ((-w ^ 2 + 2 * w + 1) / (w ^ 2 + 1) ^ 2) w := by
  have heq : damascusTerm 1 = fun t : ℝ ↦ (t - 1) / (t ^ 2 + 1) := by
    ext t
    exact damascusTerm_one_eq t
  rw [heq]
  have hden : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * w) w :=
    ((hasDerivAt_pow 2 w).add_const 1).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one])
  refine (((hasDerivAt_id w).sub_const 1).div hden (by positivity)).congr_deriv ?_
  change (1 * (w ^ 2 + 1) - (w - 1) * (2 * w)) / (w ^ 2 + 1) ^ 2 =
    (-w ^ 2 + 2 * w + 1) / (w ^ 2 + 1) ^ 2
  ring

private lemma hasDerivAt_deriv_damascusTerm_one (w : ℝ) :
    HasDerivAt (deriv (damascusTerm 1))
      (2 * (w ^ 3 - 3 * w ^ 2 - 3 * w + 1) / (w ^ 2 + 1) ^ 3) w := by
  have heq : deriv (damascusTerm 1) = fun t : ℝ ↦ (-t ^ 2 + 2 * t + 1) / (t ^ 2 + 1) ^ 2 := by
    ext t
    exact (hasDerivAt_damascusTerm_one t).deriv
  rw [heq]
  have hnum : HasDerivAt (fun t : ℝ ↦ -t ^ 2 + 2 * t + 1) (-2 * w + 2) w :=
    (((hasDerivAt_pow 2 w).neg.add ((hasDerivAt_id w).const_mul 2)).add_const 1).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]; ring)
  have hden : HasDerivAt (fun t : ℝ ↦ (t ^ 2 + 1) ^ 2) (4 * w * (w ^ 2 + 1)) w :=
    (((hasDerivAt_pow 2 w).add_const 1).pow 2).congr_deriv (by norm_num; ring)
  refine (hnum.div hden (by positivity)).congr_deriv ?_
  have hd : w ^ 2 + 1 ≠ 0 := by positivity
  field_simp [hd]
  ring

private lemma gaConcaveOn_damascusTerm_one :
    IsGAConcaveOn (Set.Ioo (127 / 100) (20000000 / 6145149)) (damascusTerm 1) := by
  have hs_geom : IsGeomConvexSet (Set.Ioo (127 / 100) (20000000 / 6145149)) :=
    isGeomConvexSet_of_ordConnected (fun _ hz ↦ lt_of_lt_of_le (by norm_num) hz.1.le)
      Set.ordConnected_Ioo
  refine isGAConcaveOn_of_deriv_add_mul_deriv_deriv_nonpos hs_geom
    (fun z _ ↦ (hasDerivAt_damascusTerm_one z).continuousAt.continuousWithinAt)
    (fun z _ ↦ (hasDerivAt_damascusTerm_one z).differentiableAt.differentiableWithinAt)
    (fun z _ ↦ (hasDerivAt_deriv_damascusTerm_one z).differentiableAt.differentiableWithinAt) ?_
  rw [interior_Ioo]
  intro w hw
  rw [(hasDerivAt_damascusTerm_one w).deriv, (hasDerivAt_deriv_damascusTerm_one w).deriv]
  have hcomb : (-w ^ 2 + 2 * w + 1) / (w ^ 2 + 1) ^ 2 +
      w * (2 * (w ^ 3 - 3 * w ^ 2 - 3 * w + 1) / (w ^ 2 + 1) ^ 3) =
      (w ^ 4 - 4 * w ^ 3 - 6 * w ^ 2 + 4 * w + 1) / (w ^ 2 + 1) ^ 3 := by
    have hd : w ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hd]
    ring
  rw [hcomb]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
  have hw1 : (127 / 100 : ℝ) < w := hw.1
  have hw2 : w < 20000000 / 6145149 := hw.2
  have hf1 : w ^ 2 - (241 / 50) * w - 1 < 0 := by nlinarith
  have hf2 : 0 < w ^ 2 + (41 / 50) * w - 1 := by nlinarith
  have hprod : (w ^ 2 - (241 / 50) * w - 1) * (w ^ 2 + (41 / 50) * w - 1) < 0 :=
    mul_neg_of_neg_of_pos hf1 hf2
  nlinarith [sq_nonneg w]

private lemma ga_jensen_four_bound {s w x y z : ℝ}
    (hs0 : 0 < s) (hprod : s * w * x * y * z = 1)
    (hw : w ∈ Set.Ioo (127 / 100) (20000000 / 6145149))
    (hx : x ∈ Set.Ioo (127 / 100) (20000000 / 6145149))
    (hy : y ∈ Set.Ioo (127 / 100) (20000000 / 6145149))
    (hz : z ∈ Set.Ioo (127 / 100) (20000000 / 6145149)) :
    damascusTerm 1 w + damascusTerm 1 x + damascusTerm 1 y + damascusTerm 1 z ≤
      4 * damascusTerm 1 ((s ^ (1 / 4 : ℝ))⁻¹) := by
  let α : Fin 4 → ℝ := ![w, x, y, z]
  have hα : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
      α i ∈ Set.Ioo (127 / 100) (20000000 / 6145149) := by
    intro i _
    fin_cases i <;> assumption
  have hj := gaConcaveOn_weighted_prod_le gaConcaveOn_damascusTerm_one Finset.univ
    (fun _ : Fin 4 ↦ (1 / 4 : ℝ)) α (fun _ _ ↦ by norm_num) (by norm_num) hα
  have hsum4 : ∑ i : Fin 4, (1 / 4 : ℝ) * damascusTerm 1 (α i) =
      (1 / 4 : ℝ) *
        (damascusTerm 1 w + damascusTerm 1 x + damascusTerm 1 y + damascusTerm 1 z) := by
    simp only [α, Fin.sum_univ_four]
    change (1 / 4 : ℝ) * damascusTerm 1 w + (1 / 4 : ℝ) * damascusTerm 1 x +
        (1 / 4 : ℝ) * damascusTerm 1 y + (1 / 4 : ℝ) * damascusTerm 1 z =
      (1 / 4 : ℝ) *
        (damascusTerm 1 w + damascusTerm 1 x + damascusTerm 1 y + damascusTerm 1 z)
    ring
  have hw0 : 0 < w := lt_of_lt_of_le (by norm_num) hw.1.le
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx.1.le
  have hy0 : 0 < y := lt_of_lt_of_le (by norm_num) hy.1.le
  have hz0 : 0 < z := lt_of_lt_of_le (by norm_num) hz.1.le
  have hprod4 : ∏ i : Fin 4, α i ^ (1 / 4 : ℝ) = (s ^ (1 / 4 : ℝ))⁻¹ := by
    simp only [α, Fin.prod_univ_four]
    change w ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) * y ^ (1 / 4 : ℝ) * z ^ (1 / 4 : ℝ) =
      (s ^ (1 / 4 : ℝ))⁻¹
    rw [← Real.mul_rpow hw0.le hx0.le, ← Real.mul_rpow (mul_pos hw0 hx0).le hy0.le,
      ← Real.mul_rpow (mul_pos (mul_pos hw0 hx0) hy0).le hz0.le]
    have hwxyz : w * x * y * z = s⁻¹ := by
      apply mul_left_cancel₀ hs0.ne'
      calc
        s * (w * x * y * z) = s * w * x * y * z := by ring
        _ = 1 := hprod
        _ = s * s⁻¹ := (mul_inv_cancel₀ hs0.ne').symm
    rw [hwxyz, Real.inv_rpow hs0.le]
  rw [hsum4, hprod4] at hj
  linarith

private lemma one_var_reduction_neg {s : ℝ} (hs1 : 3 / 20 < s) (hs2 : s < 117 / 500) :
    damascusTerm 1 s + 4 * damascusTerm 1 ((s ^ (1 / 4 : ℝ))⁻¹) < 0 := by
  have hs0 : 0 < s := by linarith
  set u : ℝ := s ^ (1 / 4 : ℝ)
  have hu0 : 0 < u := Real.rpow_pos_of_pos hs0 _
  have hu4 : u ^ 4 = s := by
    rw [← Real.rpow_natCast u 4, ← Real.rpow_mul hs0.le]
    norm_num
  have hu_gt : (31 / 50 : ℝ) < u := by
    by_contra hle
    push Not at hle
    have hpow : u ^ 4 ≤ (31 / 50 : ℝ) ^ 4 := pow_le_pow_left₀ hu0.le hle 4
    linarith [show (31 / 50 : ℝ) ^ 4 < 3 / 20 by norm_num]
  have hu_lt : u < 7 / 10 := by
    by_contra hge
    push Not at hge
    have hpow : (7 / 10 : ℝ) ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ (by norm_num) hge 4
    linarith [show (117 / 500 : ℝ) < (7 / 10 : ℝ) ^ 4 by norm_num]
  rw [← hu4, damascusTerm_one_eq, damascusTerm_one_eq]
  have hinv_term : ((u⁻¹ - 1) / ((u⁻¹) ^ 2 + 1)) = (u - u ^ 2) / (u ^ 2 + 1) := by
    have hd1 : (u⁻¹) ^ 2 + 1 ≠ 0 := by positivity
    have hd2 : u ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hu0.ne', hd1, hd2]
    ring
  rw [hinv_term, ← mul_div_assoc]
  have hd_u4 : 0 < (u ^ 4) ^ 2 + 1 := by positivity
  have hd_u2 : 0 < u ^ 2 + 1 := by positivity
  rw [div_add_div _ _ hd_u4.ne' hd_u2.ne']
  refine div_neg_of_neg_of_pos ?_ (mul_pos hd_u4 hd_u2)
  have hb1 : u ^ 4 - 1 < -7599 / 10000 := by
    have h4 : u ^ 4 < (7 / 10 : ℝ) ^ 4 := pow_lt_pow_left₀ hu_lt hu0.le (by norm_num)
    linarith [show (7 / 10 : ℝ) ^ 4 - 1 = -7599 / 10000 by norm_num]
  have hb2 : (3461 / 2500 : ℝ) < u ^ 2 + 1 := by nlinarith
  have hm1 : (u ^ 4 - 1) * (u ^ 2 + 1) < (-7599 / 10000) * (3461 / 2500) := by
    calc
      (u ^ 4 - 1) * (u ^ 2 + 1) < (-7599 / 10000) * (u ^ 2 + 1) :=
        mul_lt_mul_of_pos_right hb1 hd_u2
      _ < (-7599 / 10000) * (3461 / 2500) :=
        mul_lt_mul_of_neg_left hb2 (by norm_num)
  have hb3 : u - u ^ 2 < 589 / 2500 := by nlinarith
  have hb4 : (u ^ 4) ^ 2 + 1 < 105764801 / 100000000 := by
    have h8 : (u ^ 4) ^ 2 < ((7 / 10 : ℝ) ^ 4) ^ 2 := by
      have h4 : u ^ 4 < (7 / 10 : ℝ) ^ 4 := pow_lt_pow_left₀ hu_lt hu0.le (by norm_num)
      exact pow_lt_pow_left₀ h4 (by positivity) (by norm_num)
    linarith [show ((7 / 10 : ℝ) ^ 4) ^ 2 + 1 = 105764801 / 100000000 by norm_num]
  have hm2 : 4 * (u - u ^ 2) * ((u ^ 4) ^ 2 + 1) <
      4 * (589 / 2500) * (105764801 / 100000000) := by
    have hpos : 0 < 4 * (u - u ^ 2) := by nlinarith
    calc
      4 * (u - u ^ 2) * ((u ^ 4) ^ 2 + 1) < 4 * (u - u ^ 2) * (105764801 / 100000000) :=
        mul_lt_mul_of_pos_left hb4 hpos
      _ < 4 * (589 / 2500) * (105764801 / 100000000) := by nlinarith
  linarith

private lemma sorted_five_lt_zero {s w x y z : ℝ}
    (hs0 : 0 < s) (hsw : s ≤ w) (hwx : w ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hprod : s * w * x * y * z = 1) (hs_lt : s < 117 / 500) :
    damascusTerm 1 s + damascusTerm 1 w + damascusTerm 1 x +
      damascusTerm 1 y + damascusTerm 1 z < 0 := by
  have hw0 : 0 < w := lt_of_lt_of_le hs0 hsw
  have hx0 : 0 < x := lt_of_lt_of_le hw0 hwx
  have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
  have hz0 : 0 < z := lt_of_lt_of_le hy0 hyz
  have hmax_lt : (Real.sqrt 2 - 1) / 2 < 83 / 400 := by
    linarith [sqrt_two_lt_bound]
  have h_anchor : damascusTerm 1 (117 / 500) = -191500 / 263689 := by
    rw [damascusTerm_one_eq]
    norm_num
  have h_three_twentieths : damascusTerm 1 (3 / 20) = -340 / 409 := by
    rw [damascusTerm_one_eq]
    norm_num
  have h_one_twenty_seven : damascusTerm 1 (127 / 100) = 2700 / 26129 := by
    rw [damascusTerm_one_eq]
    norm_num
  have h_hs : damascusTerm 1 s < -191500 / 263689 := by
    rw [← h_anchor]
    exact strictMonoOn_damascusTerm_Ioc le_rfl ⟨hs0, by linarith⟩ ⟨by norm_num, by norm_num⟩ hs_lt
  have hz_ge : 117 / 500 ≤ z := by
    by_contra hz_lt
    push Not at hz_lt
    have h1 : s * w < 1 := by nlinarith
    have h2 : s * w * x < 1 := by nlinarith
    have h3 : s * w * x * y < 1 := by nlinarith
    have h4 : s * w * x * y * z < 1 := by nlinarith
    linarith
  rcases lt_or_ge y (117 / 500) with hy_lt | hy_ge
  · have hw_lt : w < 117 / 500 := lt_of_le_of_lt (hwx.trans hxy) hy_lt
    have hx_lt : x < 117 / 500 := lt_of_le_of_lt hxy hy_lt
    have h_hw : damascusTerm 1 w < -191500 / 263689 := by
      rw [← h_anchor]
      exact strictMonoOn_damascusTerm_Ioc le_rfl
        ⟨hw0, by linarith⟩ ⟨by norm_num, by norm_num⟩ hw_lt
    have h_hx : damascusTerm 1 x < -191500 / 263689 := by
      rw [← h_anchor]
      exact strictMonoOn_damascusTerm_Ioc le_rfl
        ⟨hx0, by linarith⟩ ⟨by norm_num, by norm_num⟩ hx_lt
    have h_hy : damascusTerm 1 y < -191500 / 263689 := by
      rw [← h_anchor]
      exact strictMonoOn_damascusTerm_Ioc le_rfl
        ⟨hy0, by linarith⟩ ⟨by norm_num, by norm_num⟩ hy_lt
    have h_hz : damascusTerm 1 z < 83 / 400 :=
      (damascusTerm_one_le_max z).trans_lt hmax_lt
    linarith
  · rcases lt_or_ge x (117 / 500) with hx_lt | hx_ge
    · have hw_lt : w < 117 / 500 := lt_of_le_of_lt hwx hx_lt
      have h_hw : damascusTerm 1 w < -191500 / 263689 := by
        rw [← h_anchor]
        exact strictMonoOn_damascusTerm_Ioc le_rfl
          ⟨hw0, by linarith⟩ ⟨by norm_num, by norm_num⟩ hw_lt
      have h_hx : damascusTerm 1 x < -191500 / 263689 := by
        rw [← h_anchor]
        exact strictMonoOn_damascusTerm_Ioc le_rfl
          ⟨hx0, by linarith⟩ ⟨by norm_num, by norm_num⟩ hx_lt
      have h_hy : damascusTerm 1 y < 83 / 400 :=
        (damascusTerm_one_le_max y).trans_lt hmax_lt
      have h_hz : damascusTerm 1 z < 83 / 400 :=
        (damascusTerm_one_le_max z).trans_lt hmax_lt
      linarith
    · rcases lt_or_ge w (117 / 500) with hw_lt | hw_ge
      · have h_hw : damascusTerm 1 w < -191500 / 263689 := by
          rw [← h_anchor]
          exact strictMonoOn_damascusTerm_Ioc le_rfl
            ⟨hw0, by linarith⟩ ⟨by norm_num, by norm_num⟩ hw_lt
        have h_hx : damascusTerm 1 x < 83 / 400 :=
          (damascusTerm_one_le_max x).trans_lt hmax_lt
        have h_hy : damascusTerm 1 y < 83 / 400 :=
          (damascusTerm_one_le_max y).trans_lt hmax_lt
        have h_hz : damascusTerm 1 z < 83 / 400 :=
          (damascusTerm_one_le_max z).trans_lt hmax_lt
        linarith
      · rcases le_or_gt s (3 / 20) with hs_small | hs_large
        · have h_hs' : damascusTerm 1 s ≤ -340 / 409 := by
            rw [← h_three_twentieths]
            exact (strictMonoOn_damascusTerm_Ioc le_rfl).monotoneOn
              ⟨hs0, by linarith⟩ ⟨by norm_num, by norm_num⟩ hs_small
          have h_hw : damascusTerm 1 w < 83 / 400 :=
            (damascusTerm_one_le_max w).trans_lt hmax_lt
          have h_hx : damascusTerm 1 x < 83 / 400 :=
            (damascusTerm_one_le_max x).trans_lt hmax_lt
          have h_hy : damascusTerm 1 y < 83 / 400 :=
            (damascusTerm_one_le_max y).trans_lt hmax_lt
          have h_hz : damascusTerm 1 z < 83 / 400 :=
            (damascusTerm_one_le_max z).trans_lt hmax_lt
          linarith
        · rcases le_or_gt w (127 / 100) with hw_small | hw_large
          · have h_hw' : damascusTerm 1 w ≤ 2700 / 26129 := by
              rw [← h_one_twenty_seven]
              exact damascusTerm_one_mono_Icc_two hw0.le hw_small (by norm_num)
            have h_hx : damascusTerm 1 x < 83 / 400 :=
              (damascusTerm_one_le_max x).trans_lt hmax_lt
            have h_hy : damascusTerm 1 y < 83 / 400 :=
              (damascusTerm_one_le_max y).trans_lt hmax_lt
            have h_hz : damascusTerm 1 z < 83 / 400 :=
              (damascusTerm_one_le_max z).trans_lt hmax_lt
            linarith
          · have hz_ub : z < 20000000 / 6145149 := by
              have hsw_gt : (3 / 20 : ℝ) * (127 / 100) < s * w := by nlinarith
              have hswx_gt : (3 / 20 : ℝ) * (127 / 100) * (127 / 100) < s * w * x := by nlinarith
              have hswxy_gt : (6145149 / 20000000 : ℝ) < s * w * x * y := by nlinarith
              have hlow : (6145149 / 20000000 : ℝ) * z < s * w * x * y * z := by nlinarith
              linarith
            have hw_mem : w ∈ Set.Ioo (127 / 100) (20000000 / 6145149) :=
              ⟨hw_large, (hwx.trans (hxy.trans hyz)).trans_lt hz_ub⟩
            have hx_mem : x ∈ Set.Ioo (127 / 100) (20000000 / 6145149) :=
              ⟨hw_large.trans_le hwx, (hxy.trans hyz).trans_lt hz_ub⟩
            have hy_mem : y ∈ Set.Ioo (127 / 100) (20000000 / 6145149) :=
              ⟨hw_large.trans_le (hwx.trans hxy), hyz.trans_lt hz_ub⟩
            have hz_mem : z ∈ Set.Ioo (127 / 100) (20000000 / 6145149) :=
              ⟨hw_large.trans_le (hwx.trans (hxy.trans hyz)), hz_ub⟩
            have hj := ga_jensen_four_bound hs0 hprod hw_mem hx_mem hy_mem hz_mem
            have h1v := one_var_reduction_neg hs_large hs_lt
            linarith

private lemma damascusSum_five_one_lt_zero_of_exists_lt {x : Fin 5 → ℝ}
    (hx : x ∈ constraintHypersurface 5) (hex : ∃ j, x j < 117 / 500) :
    damascusSum 5 1 x < 0 := by
  rcases mem_constraintHypersurface_iff.mp hx with ⟨hxpos, hprod⟩
  let l : List ℝ := [x 0, x 1, x 2, x 3, x 4]
  let l' : List ℝ := l.mergeSort (· ≤ ·)
  have hperm : l'.Perm l := List.mergeSort_perm l (· ≤ ·)
  have hpair : l'.Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) l
  have hlen : l'.length = 5 := by simp [l', l]
  rcases hl'_eq : l' with _ | ⟨s, _ | ⟨w, _ | ⟨a, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩⟩⟩
  all_goals rw [hl'_eq] at hlen; simp only [List.length_nil, List.length_cons] at hlen
  any_goals omega
  rw [hl'_eq] at hperm hpair
  have hpos_mem : ∀ u ∈ [s, w, a, y, z], 0 < u := by
    intro u hu
    have hul : u ∈ l := hperm.mem_iff.mp hu
    simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hul
    rcases hul with rfl | rfl | rfl | rfl | rfl <;> exact hxpos _
  have hs0 : 0 < s := hpos_mem s (by simp)
  have hsw : s ≤ w := (List.pairwise_cons.mp hpair).1 w (by simp)
  have hpair1 := (List.pairwise_cons.mp hpair).2
  have hwx : w ≤ a := (List.pairwise_cons.mp hpair1).1 a (by simp)
  have hpair2 := (List.pairwise_cons.mp hpair1).2
  have hxy : a ≤ y := (List.pairwise_cons.mp hpair2).1 y (by simp)
  have hpair3 := (List.pairwise_cons.mp hpair2).2
  have hyz : y ≤ z := (List.pairwise_cons.mp hpair3).1 z (by simp)
  have hprod_eq : s * w * a * y * z = 1 := by
    have hp := hperm.prod_eq
    simp only [l, List.prod_cons, List.prod_nil, mul_one] at hp
    have hfin : ∏ j : Fin 5, x j = x 0 * (x 1 * (x 2 * (x 3 * x 4))) := by
      rw [Fin.prod_univ_five]
      ring
    linarith [hprod, hfin]
  have hs_lt : s < 117 / 500 := by
    rcases hex with ⟨j, hj⟩
    have hjmem : x j ∈ [s, w, a, y, z] := by
      refine hperm.mem_iff.mpr ?_
      fin_cases j <;> simp [l]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hjmem
    rcases hjmem with rfl | rfl | rfl | rfl | rfl <;> linarith
  have hsum_eq : damascusSum 5 1 x =
      damascusTerm 1 s + damascusTerm 1 w + damascusTerm 1 a +
        damascusTerm 1 y + damascusTerm 1 z := by
    have hmap := (hperm.map (damascusTerm 1)).sum_eq
    simp only [l, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hmap
    have hfin : damascusSum 5 1 x =
        damascusTerm 1 (x 0) + (damascusTerm 1 (x 1) +
          (damascusTerm 1 (x 2) + (damascusTerm 1 (x 3) + damascusTerm 1 (x 4)))) := by
      rw [damascusSum_def, Fin.sum_univ_five]
      ring
    linarith
  rw [hsum_eq]
  exact sorted_five_lt_zero hs0 hsw hwx hxy hyz hprod_eq hs_lt

/-! ### Main theorems for `(m, n) = (5, 1)` and `(m, n) = (4, 1)` -/

/-- Theorem (`\label{m=5n=1}`, inequality): for every `x ∈ H_5`, `S_1^5(x) ≤ 0`. -/
theorem damascusSum_five_one_le_zero {x : Fin 5 → ℝ} (hx : x ∈ constraintHypersurface 5) :
    damascusSum 5 1 x ≤ 0 := by
  by_cases hall : ∀ j, 117 / 500 ≤ x j
  · exact damascusSum_five_one_le_zero_of_all_ge hx hall
  · push Not at hall
    exact (damascusSum_five_one_lt_zero_of_exists_lt hx hall).le

/-- Theorem (`\label{m=5n=1}`, equality case): for `x ∈ H_5`, `S_1^5(x) = 0` implies
`x = (1, 1, 1, 1, 1)`. -/
theorem eq_ones_of_damascusSum_five_one_eq_zero {x : Fin 5 → ℝ}
    (hx : x ∈ constraintHypersurface 5) (heq : damascusSum 5 1 x = 0) :
    x = fun _ ↦ 1 := by
  by_cases hall : ∀ j, 117 / 500 ≤ x j
  · exact eq_ones_of_damascusSum_five_one_eq_zero_of_all_ge hx hall heq
  · push Not at hall
    exact absurd heq (damascusSum_five_one_lt_zero_of_exists_lt hx hall).ne

/-- Corollary (Section 4, inequality for `(m, n) = (4, 1)`): for every `x ∈ H_4`,
`S_1^4(x) ≤ 0`. -/
theorem damascusSum_four_one_le_zero {x : Fin 4 → ℝ} (hx : x ∈ constraintHypersurface 4) :
    damascusSum 4 1 x ≤ 0 := by
  have hvec : vec4 (x 0) (x 1) (x 2) (x 3) = x := by
    ext i
    fin_cases i <;> rfl
  have hx4 := vec4_mem_constraintHypersurface_iff.mp (by rwa [hvec])
  have hy5 : vec5 (x 0) (x 1) (x 2) (x 3) 1 ∈ constraintHypersurface 5 := by
    rw [vec5_mem_constraintHypersurface_iff]
    exact ⟨hx4.1, hx4.2.1, hx4.2.2.1, hx4.2.2.2.1, zero_lt_one, by linarith [hx4.2.2.2.2]⟩
  have h4 : damascusSum 4 1 (vec4 (x 0) (x 1) (x 2) (x 3)) = damascusSum 4 1 x := by
    rw [hvec]
  rw [← h4, damascusSum_vec4]
  have h5 := damascusSum_five_one_le_zero hy5
  rw [damascusSum_vec5, damascusTerm_one, add_zero] at h5
  exact h5

/-- Corollary (Section 4, equality case for `(m, n) = (4, 1)`): for `x ∈ H_4`, `S_1^4(x) = 0`
implies `x = (1, 1, 1, 1)`. -/
theorem eq_ones_of_damascusSum_four_one_eq_zero {x : Fin 4 → ℝ}
    (hx : x ∈ constraintHypersurface 4) (heq : damascusSum 4 1 x = 0) :
    x = fun _ ↦ 1 := by
  have hvec : vec4 (x 0) (x 1) (x 2) (x 3) = x := by
    ext i
    fin_cases i <;> rfl
  have hx4 := vec4_mem_constraintHypersurface_iff.mp (by rwa [hvec])
  have hy5 : vec5 (x 0) (x 1) (x 2) (x 3) 1 ∈ constraintHypersurface 5 := by
    rw [vec5_mem_constraintHypersurface_iff]
    exact ⟨hx4.1, hx4.2.1, hx4.2.2.1, hx4.2.2.2.1, zero_lt_one, by linarith [hx4.2.2.2.2]⟩
  have h4 : damascusSum 4 1 (vec4 (x 0) (x 1) (x 2) (x 3)) = damascusSum 4 1 x := by
    rw [hvec]
  have heq5 : damascusSum 5 1 (vec5 (x 0) (x 1) (x 2) (x 3) 1) = 0 := by
    rw [damascusSum_vec5, damascusTerm_one, add_zero, ← damascusSum_vec4, h4]
    exact heq
  have h5 := eq_ones_of_damascusSum_five_one_eq_zero hy5 heq5
  ext i
  fin_cases i
  · exact congr_fun h5 0
  · exact congr_fun h5 1
  · exact congr_fun h5 2
  · exact congr_fun h5 3

end Papers.arxiv_2601_00916
