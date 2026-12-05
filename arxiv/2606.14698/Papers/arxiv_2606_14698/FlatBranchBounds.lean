module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvan Arulandu, "Resolving the Edge of a
   Quantum Pyramid", arXiv:2606.14698 (v1), https://arxiv.org/abs/2606.14698. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14698.CutoffDimension

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Flat Regime Scalar Branch Extremal Bounds

This module formalizes the three scalar branch extremal lemmas from Appendix A.2 of
`arXiv:2606.14698v1` (*Resolving the Edge of a Quantum Pyramid* by Alvan Arulandu), bounding the
two-negative right and left scalar branches and the single-negative scalar branch against
$2^{1-\alpha}$ and $d^{-\alpha}((d - 1)^\alpha + (d - 1)^{1-\alpha})$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_14698.flatRightBranch`, `flatRightBranch_ge_min`,
  `flatRightBranch_gt_min_of_mem_Ico`, `flatRightBranch_le_max`,
  `flatRightBranch_lt_max_of_mem_Ico`: right two-negative branch on $[2, d - 1]$ for $d \ge 4$.
- `Papers.arxiv_2606_14698.flatLeftBranch`, `flatLeftBranch_ge_min`,
  `flatLeftBranch_gt_min_of_mem_Ioo`, `csInf_flatLeftBranch_Icc`, `flatLeftBranch_le_max`,
  `flatLeftBranch_lt_max_of_mem_Ioo`, `csSup_flatLeftBranch_Icc`: left branch on $[1, d - 1]$.
- `Papers.arxiv_2606_14698.flatSingleNegBranch`, `flatSingleNegBranch_three_two`,
  `flatSingleNegBranch_ge_min`, `flatSingleNegBranch_gt_min_of_gt_one`,
  `csInf_flatSingleNegBranch_Ici`, `flatSingleNegBranch_eq_min_iff`, `flatSingleNegBranch_le_max`,
  `flatSingleNegBranch_lt_max_of_gt_one`, `csSup_flatSingleNegBranch_Ici`,
  `flatSingleNegBranch_eq_max_iff`: single-negative branch on $[1, \infty)$ for integer $d \ge 3$.

## Source correspondence

- `flat-x.tex`: `\label{lemma:m2-right-min}` (lines 118–155),
  `\label{lemma:m2-left-min}` (lines 157–192), `\label{lemma:m1-min}` (lines 194–486).

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2606_14698

open Filter Real Set
open scoped Topology

private lemma mk_hasDerivAt {f g : ℝ → ℝ} {g' f' x : ℝ} (hg : HasDerivAt g g' x)
    (hf : ∀ t, g t = f t) (hd : g' = f') : HasDerivAt f f' x := by
  rwa [show g = f from funext hf, hd] at hg
private lemma hd_rpow_id {t : ℝ} (ht : 0 < t) (p : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x ^ p) (p * t ^ (p - 1)) t :=
  mk_hasDerivAt ((hasDerivAt_id' t).rpow_const (p := p) (Or.inl ht.ne')) (fun _ ↦ rfl) (by ring)
private lemma hd_rpow_add (c : ℝ) {t : ℝ} (ht : 0 < c + t) (p : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (c + x) ^ p) (p * (c + t) ^ (p - 1)) t :=
  mk_hasDerivAt (((hasDerivAt_id' t).const_add c).rpow_const (p := p) (Or.inl ht.ne'))
    (fun _ ↦ rfl) (by ring)
private lemma hd_rpow_sub (c : ℝ) {t : ℝ} (ht : 0 < c - t) (p : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (c - x) ^ p) (-p * (c - t) ^ (p - 1)) t :=
  mk_hasDerivAt (((hasDerivAt_id' t).const_sub c).rpow_const (p := p) (Or.inl ht.ne'))
    (fun _ ↦ rfl) (by ring)
private lemma hd_rpow_lin (n : ℝ) {x : ℝ} (hx : 0 < 1 + n * x) (p : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (1 + n * y) ^ p) (p * n * (1 + n * x) ^ (p - 1)) x :=
  mk_hasDerivAt ((((hasDerivAt_id' x).const_mul n).const_add 1).rpow_const
    (p := p) (Or.inl hx.ne')) (fun _ ↦ rfl) (by ring)
private lemma hd_const_rpow {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ a ^ y) (Real.log a * a ^ x) x := by
  rw [show (fun y : ℝ ↦ a ^ y) = fun y : ℝ ↦ Real.exp (Real.log a * y) from
    funext fun _ ↦ Real.rpow_def_of_pos ha _]
  exact mk_hasDerivAt (((hasDerivAt_id' x).const_mul (Real.log a)).exp)
    (fun _ ↦ rfl) (by rw [← Real.rpow_def_of_pos ha]; ring)
private lemma tendsto_rpow_neg_atTop {p : ℝ} (hp : 0 < p) :
    Tendsto (fun t : ℝ ↦ t ^ (-p)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ ↦ x ^ p) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hp.ne'] using (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto
  refine (h0.comp tendsto_inv_atTop_zero).congr' (eventually_atTop.2 ⟨1, fun t ht ↦ ?_⟩)
  dsimp; rw [Real.inv_rpow (by linarith), ← Real.rpow_neg (by linarith)]

/-! ### 1. Right Two-Negative Branch (`lemma:m2-right-min`) -/

/-- Right two-negative scalar branch `d ^ (-α) * (t ^ (1 - α) * (d - t) ^ α + t ^ α)`. -/
def flatRightBranch (d α t : ℝ) : ℝ := d ^ (-α) * (t ^ (1 - α) * (d - t) ^ α + t ^ α)

/-- Unapplied definitional expansion of `flatRightBranch`. -/
theorem flatRightBranch_def :
    flatRightBranch = fun d α t ↦ d ^ (-α) * (t ^ (1 - α) * (d - t) ^ α + t ^ α) := by rfl

/-- Pointwise definitional expansion of `flatRightBranch`. -/
@[simp] theorem flatRightBranch_apply (d α t : ℝ) :
    flatRightBranch d α t = d ^ (-α) * (t ^ (1 - α) * (d - t) ^ α + t ^ α) := by rfl

/-- Evaluating `flatRightBranch d α` at `t = d - 1` yields `flatAsymBranch d α`. -/
theorem flatRightBranch_sub_one {d : ℝ} (_hd : 1 < d) (α : ℝ) :
    flatRightBranch d α (d - 1) = flatAsymBranch d α := by
  rw [flatRightBranch_apply, flatAsymBranch_eq, show d - (d - 1) = 1 by ring,
    Real.one_rpow, mul_one, add_comm]

private def rightBranchDeriv (d α t : ℝ) : ℝ :=
  d ^ (-α) * ((1 - α) * t ^ (-α) * (d - t) ^ α -
    α * t ^ (1 - α) * (d - t) ^ (α - 1) + α * t ^ (α - 1))
private def rightBranchPosSum (d α t : ℝ) : ℝ :=
  t ^ (-α - 1) * (d - t) ^ α + 2 * t ^ (-α) * (d - t) ^ (α - 1) +
    t ^ (1 - α) * (d - t) ^ (α - 2) + t ^ (α - 2)
private lemma hasDerivAt_flatRightBranch (d α t : ℝ) (ht0 : 0 < t) (htd : t < d) :
    HasDerivAt (flatRightBranch d α) (rightBranchDeriv d α t) t := by
  refine mk_hasDerivAt ((((hd_rpow_id ht0 (1 - α)).mul (hd_rpow_sub d (sub_pos.2 htd) α)).add
    (hd_rpow_id ht0 α)).const_mul (d ^ (-α))) (fun _ ↦ by simp [flatRightBranch_apply]) ?_
  rw [show 1 - α - 1 = -α by ring, rightBranchDeriv]; ring
private lemma hasDerivAt_rightBranchDeriv (d α t : ℝ) (ht0 : 0 < t) (htd : t < d) :
    HasDerivAt (rightBranchDeriv d α) (-α * (1 - α) * d ^ (-α) * rightBranchPosSum d α t) t := by
  have hsub : 0 < d - t := sub_pos.2 htd
  have h1 := ((hd_rpow_id ht0 (-α)).mul (hd_rpow_sub d hsub α)).const_mul (1 - α)
  have h2 := ((hd_rpow_id ht0 (1 - α)).mul (hd_rpow_sub d hsub (α - 1))).const_mul α
  refine mk_hasDerivAt (((h1.sub h2).add ((hd_rpow_id ht0 (α - 1)).const_mul α)).const_mul
    (d ^ (-α))) (fun _ ↦ by dsimp [rightBranchDeriv]; ring) ?_
  rw [show 1 - α - 1 = -α by ring, show α - 1 - 1 = α - 2 by ring, rightBranchPosSum]; ring
private lemma rightBranchPosSum_pos (d α t : ℝ) (ht0 : 0 < t) (htd : t < d) :
    0 < rightBranchPosSum d α t := by
  have hsub : 0 < d - t := sub_pos.2 htd; dsimp [rightBranchPosSum]; positivity
private lemma continuousOn_flatRightBranch (d α : ℝ) :
    ContinuousOn (flatRightBranch d α) (Icc 2 (d - 1)) := fun x hx ↦
  (hasDerivAt_flatRightBranch d α x (by linarith [hx.1])
    (by linarith [hx.2])).continuousAt.continuousWithinAt
private lemma flatRightBranch_two_cmp {d α : ℝ} (hd : 4 ≤ d) :
    (0 < α → α < 1 → 2 ^ (1 - α) < flatRightBranch d α 2) ∧
      (1 < α → flatRightBranch d α 2 < 2 ^ (1 - α)) := by
  have hd0 : 0 < d := by linarith
  let h : ℝ → ℝ := fun x ↦ x ^ α - (x - 2) ^ α
  have hdh : ∀ x : ℝ, 4 ≤ x → HasDerivAt h (α * x ^ (α - 1) - α * (x - 2) ^ (α - 1)) x :=
    fun x hx ↦ mk_hasDerivAt ((hd_rpow_id (by linarith) α).sub
      (mk_hasDerivAt (((hasDerivAt_id' x).sub_const 2).rpow_const (p := α)
        (Or.inl (by linarith))) (fun _ ↦ rfl) (by ring))) (fun _ ↦ rfl) rfl
  have h4_id : h 4 - 2 ^ (2 * α - 1) = 2 ^ (2 * α - 1) - 2 ^ α := by
    have h4 : (4 : ℝ) ^ α = 2 ^ (2 * α - 1) * 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
      nth_rw 1 [show 2 * α = (2 * α - 1) + 1 by ring]; exact Real.rpow_add_one two_ne_zero _
    dsimp [h]; norm_num; linarith
  have hdiff : flatRightBranch d α 2 - 2 ^ (1 - α) =
      d ^ (-α) * 2 ^ (1 - α) * (2 ^ (2 * α - 1) - h d) := by
    have e2 : (2 : ℝ) ^ α = 2 ^ (1 - α) * 2 ^ (2 * α - 1) := by
      rw [← Real.rpow_add zero_lt_two]; congr 1; ring
    have ed : d ^ (-α) * d ^ α = 1 := by rw [← Real.rpow_add hd0, neg_add_cancel, Real.rpow_zero]
    rw [flatRightBranch_apply, e2]; dsimp [h]; linear_combination 2 ^ (1 - α) * ed
  have hfac : 0 < d ^ (-α) * 2 ^ (1 - α) := by positivity
  refine ⟨fun hα0 hα1 ↦ sub_pos.1 (hdiff ▸ mul_pos hfac ?_),
    fun hα1 ↦ sub_neg.1 (hdiff ▸ mul_neg_of_pos_of_neg hfac ?_)⟩
  · have hanti : StrictAntiOn h (Ici 4) := strictAntiOn_of_hasDerivAt_neg (convex_Ici 4)
      (fun x (hx : 4 ≤ x) ↦ hdh x hx)
      fun x hx ↦ by
        rw [interior_Ici] at hx
        have hlt : x ^ (α - 1) < (x - 2) ^ (α - 1) :=
          Real.rpow_lt_rpow_of_neg (by linarith [hx.out] : 0 < x - 2) (by linarith)
            (by linarith : α - 1 < 0)
        nlinarith
    linarith [hanti.antitoneOn (le_rfl : (4 : ℝ) ≤ 4) hd hd, h4_id,
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith : 2 * α - 1 < α)]
  · have hmono : StrictMonoOn h (Ici 4) := strictMonoOn_of_hasDerivAt_pos (convex_Ici 4)
      (fun x (hx : 4 ≤ x) ↦ hdh x hx)
      fun x hx ↦ by
        rw [interior_Ici] at hx
        have hlt : (x - 2) ^ (α - 1) < x ^ (α - 1) :=
          Real.rpow_lt_rpow (by linarith [hx.out] : 0 ≤ x - 2) (by linarith)
            (by linarith : 0 < α - 1)
        nlinarith
    linarith [hmono.monotoneOn (le_rfl : (4 : ℝ) ≤ 4) hd hd, h4_id,
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith : α < 2 * α - 1)]

/-- Strict interior-and-left-endpoint lower bound on `flatRightBranch d α` over `[2, d - 1)` for
`4 ≤ d` and `α ∈ (1/2, 1)`. -/
theorem flatRightBranch_gt_min_of_mem_Ico {d α t : ℝ} (hd : 4 ≤ d) (hα : 1 / 2 < α)
    (hα1 : α < 1) (ht : t ∈ Ico 2 (d - 1)) :
    min (2 ^ (1 - α)) (flatAsymBranch d α) < flatRightBranch d α t := by
  have h2_gt := (flatRightBranch_two_cmp hd).1 (by linarith) hα1
  rcases eq_or_lt_of_le ht.1 with rfl | ht2
  · exact (min_le_left _ _).trans_lt h2_gt
  · have hanti : StrictAntiOn (rightBranchDeriv d α) (Icc 2 (d - 1)) :=
      strictAntiOn_of_hasDerivAt_neg (convex_Icc 2 (d - 1))
        (fun x hx ↦ hasDerivAt_rightBranchDeriv d α x (by linarith [hx.1]) (by linarith [hx.2]))
        fun x hx ↦ by
          rw [interior_Icc] at hx
          exact mul_neg_of_neg_of_pos
            (mul_neg_of_neg_of_pos (by nlinarith) (Real.rpow_pos_of_pos (by linarith) _))
            (rightBranchPosSum_pos d α x (by linarith [hx.1]) (by linarith [hx.2]))
    have hgt := (min_le_of_deriv_nonpos_persistent (by linarith : (2 : ℝ) < d - 1)
      (continuousOn_flatRightBranch d α) fun x hx hdx y hy ↦ by
        rw [(hasDerivAt_flatRightBranch d α x (by linarith [hx.1]) (by linarith [hx.2])).deriv]
          at hdx
        rw [(hasDerivAt_flatRightBranch d α y (by linarith [hx.1, hy.1])
          (by linarith [hy.2])).deriv]
        exact (hanti ⟨hx.1.le, hx.2.le⟩ ⟨(hx.1.trans hy.1).le, hy.2.le⟩ hy.1).trans_le hdx).2
      t ⟨ht2, ht.2⟩
    rw [flatRightBranch_sub_one (by linarith) α] at hgt
    exact (min_le_min_right _ h2_gt.le).trans_lt hgt

/-- Lower bound on `flatRightBranch d α` over `[2, d - 1]` for `4 ≤ d` and `α ∈ (1/2, 1)`
(`\label{lemma:m2-right-min}`, first part). -/
theorem flatRightBranch_ge_min {d α t : ℝ} (hd : 4 ≤ d) (hα : 1 / 2 < α) (hα1 : α < 1)
    (ht : t ∈ Icc 2 (d - 1)) :
    min (2 ^ (1 - α)) (flatAsymBranch d α) ≤ flatRightBranch d α t := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [flatRightBranch_sub_one (by linarith) α]; exact min_le_right _ _
  · exact (flatRightBranch_gt_min_of_mem_Ico hd hα hα1 ⟨ht.1, hlt⟩).le

/-- Strict interior-and-left-endpoint upper bound on `flatRightBranch d α` over `[2, d - 1)` for
`4 ≤ d` and `1 < α`. -/
theorem flatRightBranch_lt_max_of_mem_Ico {d α t : ℝ} (hd : 4 ≤ d) (hα1 : 1 < α)
    (ht : t ∈ Ico 2 (d - 1)) :
    flatRightBranch d α t < max (2 ^ (1 - α)) (flatAsymBranch d α) := by
  have h2_lt := (flatRightBranch_two_cmp hd).2 hα1
  rcases eq_or_lt_of_le ht.1 with rfl | ht2
  · exact h2_lt.trans_le (le_max_left _ _)
  · have hmono : StrictMonoOn (rightBranchDeriv d α) (Icc 2 (d - 1)) :=
      strictMonoOn_of_hasDerivAt_pos (convex_Icc 2 (d - 1))
        (fun x hx ↦ hasDerivAt_rightBranchDeriv d α x (by linarith [hx.1]) (by linarith [hx.2]))
        fun x hx ↦ by
          rw [interior_Icc] at hx
          exact mul_pos
            (mul_pos (by nlinarith) (Real.rpow_pos_of_pos (by linarith) _))
            (rightBranchPosSum_pos d α x (by linarith [hx.1]) (by linarith [hx.2]))
    have hlt := (le_max_of_deriv_nonneg_persistent (by linarith : (2 : ℝ) < d - 1)
      (continuousOn_flatRightBranch d α) fun x hx hdx y hy ↦ by
        rw [(hasDerivAt_flatRightBranch d α x (by linarith [hx.1]) (by linarith [hx.2])).deriv]
          at hdx
        rw [(hasDerivAt_flatRightBranch d α y (by linarith [hx.1, hy.1])
          (by linarith [hy.2])).deriv]
        exact hdx.trans_lt (hmono ⟨hx.1.le, hx.2.le⟩ ⟨(hx.1.trans hy.1).le, hy.2.le⟩ hy.1)).2
      t ⟨ht2, ht.2⟩
    rw [flatRightBranch_sub_one (by linarith) α] at hlt
    exact hlt.trans_le (max_le_max_right _ h2_lt.le)

/-- Upper bound on `flatRightBranch d α` over `[2, d - 1]` for `4 ≤ d` and `1 < α`
(`\label{lemma:m2-right-min}`, second part). -/
theorem flatRightBranch_le_max {d α t : ℝ} (hd : 4 ≤ d) (hα1 : 1 < α)
    (ht : t ∈ Icc 2 (d - 1)) :
    flatRightBranch d α t ≤ max (2 ^ (1 - α)) (flatAsymBranch d α) := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [flatRightBranch_sub_one (by linarith) α]; exact le_max_right _ _
  · exact (flatRightBranch_lt_max_of_mem_Ico hd hα1 ⟨ht.1, hlt⟩).le

/-! ### 2. Left Two-Negative Branch (`lemma:m2-left-min`) -/

/-- Left two-negative scalar branch `(t ^ α + t ^ (1 - α)) / (t + 1) ^ α`. -/
def flatLeftBranch (α t : ℝ) : ℝ := (t ^ α + t ^ (1 - α)) / (t + 1) ^ α

/-- Unapplied definitional expansion of `flatLeftBranch`. -/
theorem flatLeftBranch_def :
    flatLeftBranch = fun α t ↦ (t ^ α + t ^ (1 - α)) / (t + 1) ^ α := by rfl

/-- Pointwise definitional expansion of `flatLeftBranch`. -/
@[simp] theorem flatLeftBranch_apply (α t : ℝ) :
    flatLeftBranch α t = (t ^ α + t ^ (1 - α)) / (t + 1) ^ α := by rfl

/-- Evaluating `flatLeftBranch α` at `t = 1` yields `2 ^ (1 - α)`. -/
theorem flatLeftBranch_one (α : ℝ) : flatLeftBranch α 1 = 2 ^ (1 - α) := by
  rw [flatLeftBranch_apply]; norm_num
  rw [div_eq_mul_inv, ← Real.rpow_neg zero_le_two, mul_comm, ← Real.rpow_add_one two_ne_zero]
  ring_nf

/-- Evaluating `flatLeftBranch α` at `t = d - 1` (`1 < d`) yields `flatAsymBranch d α`. -/
theorem flatLeftBranch_sub_one {d : ℝ} (hd : 1 < d) (α : ℝ) :
    flatLeftBranch α (d - 1) = flatAsymBranch d α := by
  rw [flatLeftBranch_apply, flatAsymBranch_eq, show d - 1 + 1 = d by ring,
    div_eq_mul_inv, ← Real.rpow_neg (by linarith : 0 ≤ d), mul_comm]

private def leftDerivAux (α t : ℝ) : ℝ := α * t ^ (2 * α - 1) - (2 * α - 1) * t + (1 - α)
private lemma hasDerivAt_flatLeftBranch (α t : ℝ) (ht : 0 < t) :
    HasDerivAt (flatLeftBranch α) (t ^ (-α) * (t + 1) ^ (-α - 1) * leftDerivAux α t) t := by
  have ht1 : 0 < t + 1 := by linarith
  have hd2 : HasDerivAt (fun x : ℝ ↦ (x + 1) ^ (-α)) (-α * (t + 1) ^ (-α - 1)) t :=
    mk_hasDerivAt (((hasDerivAt_id' t).add_const 1).rpow_const (p := -α) (Or.inl ht1.ne'))
      (fun _ ↦ rfl) (by ring)
  have hprod : HasDerivAt (fun x : ℝ ↦ (x ^ α + x ^ (1 - α)) * (x + 1) ^ (-α))
      (t ^ (-α) * (t + 1) ^ (-α - 1) * leftDerivAux α t) t := by
    refine mk_hasDerivAt (((hd_rpow_id ht α).add (hd_rpow_id ht (1 - α))).mul hd2)
      (fun _ ↦ by simp) ?_
    simp only [Pi.add_apply]
    rw [show 1 - α - 1 = -α by ring, leftDerivAux,
      show (t + 1) ^ (-α) = (t + 1) ^ (-α - 1) * (t + 1) by
        nth_rw 1 [show -α = (-α - 1) + 1 by ring]; exact Real.rpow_add_one ht1.ne' _,
      show t ^ (α - 1) = t ^ (-α) * t ^ (2 * α - 1) by rw [← Real.rpow_add ht]; congr 1; ring,
      show t ^ α = t ^ (-α) * t ^ (2 * α - 1) * t by
        rw [← Real.rpow_add ht, ← Real.rpow_add_one ht.ne']; congr 1; ring,
      show t ^ (1 - α) = t ^ (-α) * t by rw [← Real.rpow_add_one ht.ne']; congr 1; ring]; ring
  refine hprod.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun x (hx : 0 < x) ↦ ?_)
  dsimp; rw [flatLeftBranch_apply, div_eq_mul_inv, Real.rpow_neg (by linarith : 0 ≤ x + 1)]
private lemma continuousOn_flatLeftBranch (d α : ℝ) :
    ContinuousOn (flatLeftBranch α) (Icc 1 (d - 1)) := fun x hx ↦
  (hasDerivAt_flatLeftBranch α x (by linarith [hx.1])).continuousAt.continuousWithinAt
private lemma hasDerivAt_leftDerivAux (α t : ℝ) (ht : 0 < t) :
    HasDerivAt (leftDerivAux α) ((2 * α - 1) * (α * t ^ (2 * α - 2) - 1)) t :=
  mk_hasDerivAt ((((hd_rpow_id ht (2 * α - 1)).const_mul α).sub
    ((hasDerivAt_id' t).const_mul (2 * α - 1))).add_const (1 - α))
    (fun _ ↦ by simp [leftDerivAux]) (by rw [show 2 * α - 1 - 1 = 2 * α - 2 by ring]; ring)
private lemma flatLeftBranch_min_both {d α : ℝ} (hd : 3 ≤ d) (hα : 1 / 2 < α) (hα1 : α < 1) :
    (∀ t ∈ Icc 1 (d - 1), min (2 ^ (1 - α)) (flatAsymBranch d α) ≤ flatLeftBranch α t) ∧
      (∀ t ∈ Ioo 1 (d - 1), min (2 ^ (1 - α)) (flatAsymBranch d α) < flatLeftBranch α t) := by
  have hanti : StrictAntiOn (leftDerivAux α) (Ici 1) :=
    strictAntiOn_of_hasDerivAt_neg (convex_Ici 1)
      (fun x (hx : 1 ≤ x) ↦ hasDerivAt_leftDerivAux α x (by linarith)) fun x hx ↦ by
        rw [interior_Ici] at hx
        have hp := Real.rpow_le_one_of_one_le_of_nonpos hx.out.le (by linarith : 2 * α - 2 ≤ 0)
        exact mul_neg_of_pos_of_neg (by linarith) (by nlinarith)
  have hmin := min_le_of_deriv_nonpos_persistent (by linarith : (1 : ℝ) < d - 1)
    (continuousOn_flatLeftBranch d α) fun x hx hdx y hy ↦ by
      have hx0 : 0 < x := by linarith [hx.1]
      have hy0 : 0 < y := by linarith [hx.1, hy.1]
      rw [(hasDerivAt_flatLeftBranch α x hx0).deriv] at hdx
      rw [(hasDerivAt_flatLeftBranch α y hy0).deriv]
      exact mul_neg_of_pos_of_neg (by positivity)
        ((hanti hx.1.le (hx.1.trans hy.1).le hy.1).trans_le
          (nonpos_of_mul_nonpos_right hdx (by positivity)))
  rwa [flatLeftBranch_one, flatLeftBranch_sub_one (by linarith) α] at hmin
private lemma flatLeftBranch_max_both {d α : ℝ} (hd : 3 ≤ d) (hα1 : 1 < α) :
    (∀ t ∈ Icc 1 (d - 1), flatLeftBranch α t ≤ max (2 ^ (1 - α)) (flatAsymBranch d α)) ∧
      (∀ t ∈ Ioo 1 (d - 1), flatLeftBranch α t < max (2 ^ (1 - α)) (flatAsymBranch d α)) := by
  have hmono : StrictMonoOn (leftDerivAux α) (Ici 1) :=
    strictMonoOn_of_hasDerivAt_pos (convex_Ici 1)
      (fun x (hx : 1 ≤ x) ↦ hasDerivAt_leftDerivAux α x (by linarith)) fun x hx ↦ by
        rw [interior_Ici] at hx
        have hp := Real.one_le_rpow hx.out.le (by linarith : 0 ≤ 2 * α - 2)
        exact mul_pos (by linarith) (by nlinarith)
  have hmax := le_max_of_deriv_nonneg_persistent (by linarith : (1 : ℝ) < d - 1)
    (continuousOn_flatLeftBranch d α) fun x hx hdx y hy ↦ by
      have hx0 : 0 < x := by linarith [hx.1]
      have hy0 : 0 < y := by linarith [hx.1, hy.1]
      rw [(hasDerivAt_flatLeftBranch α x hx0).deriv] at hdx
      rw [(hasDerivAt_flatLeftBranch α y hy0).deriv]
      exact mul_pos (by positivity) ((nonneg_of_mul_nonneg_right hdx (by positivity)).trans_lt
        (hmono hx.1.le (hx.1.trans hy.1).le hy.1))
  rwa [flatLeftBranch_one, flatLeftBranch_sub_one (by linarith) α] at hmax

/-- Lower bound on `flatLeftBranch α` over `[1, d - 1]` for `3 ≤ d` and `α ∈ (1/2, 1)`
(`\label{lemma:m2-left-min}`, first part). -/
theorem flatLeftBranch_ge_min {d α t : ℝ} (hd : 3 ≤ d) (hα : 1 / 2 < α) (hα1 : α < 1)
    (ht : t ∈ Icc 1 (d - 1)) : min (2 ^ (1 - α)) (flatAsymBranch d α) ≤ flatLeftBranch α t :=
  (flatLeftBranch_min_both hd hα hα1).1 t ht

/-- Strict interior lower bound on `flatLeftBranch α` over `(1, d - 1)` for `3 ≤ d` and
`α ∈ (1/2, 1)`. -/
theorem flatLeftBranch_gt_min_of_mem_Ioo {d α t : ℝ} (hd : 3 ≤ d) (hα : 1 / 2 < α)
    (hα1 : α < 1) (ht : t ∈ Ioo 1 (d - 1)) :
    min (2 ^ (1 - α)) (flatAsymBranch d α) < flatLeftBranch α t :=
  (flatLeftBranch_min_both hd hα hα1).2 t ht

/-- Exact infimum of `flatLeftBranch α` over `[1, d - 1]` for `3 ≤ d` and `α ∈ (1/2, 1)`
(`\label{lemma:m2-left-min}`, first equality). -/
theorem csInf_flatLeftBranch_Icc {d α : ℝ} (hd : 3 ≤ d) (hα : 1 / 2 < α) (hα1 : α < 1) :
    sInf (flatLeftBranch α '' Icc 1 (d - 1)) = min (2 ^ (1 - α)) (flatAsymBranch d α) := by
  have h1_mem : (1 : ℝ) ∈ Icc 1 (d - 1) := ⟨le_rfl, by linarith⟩
  have hlb : ∀ y ∈ flatLeftBranch α '' Icc 1 (d - 1),
      min (2 ^ (1 - α)) (flatAsymBranch d α) ≤ y :=
    fun _ ⟨t, ht, h⟩ ↦ h ▸ flatLeftBranch_ge_min hd hα hα1 ht
  exact le_antisymm (le_min (csInf_le ⟨_, hlb⟩ ⟨1, h1_mem, flatLeftBranch_one α⟩)
    (csInf_le ⟨_, hlb⟩ ⟨d - 1, ⟨by linarith, le_rfl⟩, flatLeftBranch_sub_one (by linarith) α⟩))
    (le_csInf ⟨_, ⟨1, h1_mem, rfl⟩⟩ hlb)

/-- Upper bound on `flatLeftBranch α` over `[1, d - 1]` for `3 ≤ d` and `1 < α`
(`\label{lemma:m2-left-min}`, second part). -/
theorem flatLeftBranch_le_max {d α t : ℝ} (hd : 3 ≤ d) (hα1 : 1 < α)
    (ht : t ∈ Icc 1 (d - 1)) : flatLeftBranch α t ≤ max (2 ^ (1 - α)) (flatAsymBranch d α) :=
  (flatLeftBranch_max_both hd hα1).1 t ht

/-- Strict interior upper bound on `flatLeftBranch α` over `(1, d - 1)` for `3 ≤ d` and
`1 < α`. -/
theorem flatLeftBranch_lt_max_of_mem_Ioo {d α t : ℝ} (hd : 3 ≤ d) (hα1 : 1 < α)
    (ht : t ∈ Ioo 1 (d - 1)) : flatLeftBranch α t < max (2 ^ (1 - α)) (flatAsymBranch d α) :=
  (flatLeftBranch_max_both hd hα1).2 t ht

/-- Exact supremum of `flatLeftBranch α` over `[1, d - 1]` for `3 ≤ d` and `1 < α`
(`\label{lemma:m2-left-min}`, second equality). -/
theorem csSup_flatLeftBranch_Icc {d α : ℝ} (hd : 3 ≤ d) (hα1 : 1 < α) :
    sSup (flatLeftBranch α '' Icc 1 (d - 1)) = max (2 ^ (1 - α)) (flatAsymBranch d α) := by
  have h1_mem : (1 : ℝ) ∈ Icc 1 (d - 1) := ⟨le_rfl, by linarith⟩
  have hub : ∀ y ∈ flatLeftBranch α '' Icc 1 (d - 1),
      y ≤ max (2 ^ (1 - α)) (flatAsymBranch d α) :=
    fun _ ⟨t, ht, h⟩ ↦ h ▸ flatLeftBranch_le_max hd hα1 ht
  exact le_antisymm (csSup_le ⟨_, ⟨1, h1_mem, rfl⟩⟩ hub)
    (max_le (le_csSup ⟨_, hub⟩ ⟨1, h1_mem, flatLeftBranch_one α⟩)
      (le_csSup ⟨_, hub⟩ ⟨d - 1, ⟨by linarith, le_rfl⟩, flatLeftBranch_sub_one (by linarith) α⟩))

/-! ### 3. Single-Negative Branch (`lemma:m1-min`) -/

/-- Single-negative scalar branch
`(((d - 2 + t) ^ (2 * α) + (d - 2) + t ^ (2 * α)) / ((d - 2 + t) ^ 2 + (d - 2) + t ^ 2) ^ α)`
for ambient dimension `d : ℕ`. -/
def flatSingleNegBranch (d : ℕ) (α t : ℝ) : ℝ :=
  (((d : ℝ) - 2 + t) ^ (2 * α) + ((d : ℝ) - 2) + t ^ (2 * α)) /
    (((d : ℝ) - 2 + t) ^ 2 + ((d : ℝ) - 2) + t ^ 2) ^ α

/-- Unapplied definitional expansion of `flatSingleNegBranch`. -/
theorem flatSingleNegBranch_def :
    flatSingleNegBranch = fun (d : ℕ) (α t : ℝ) ↦
      (((d : ℝ) - 2 + t) ^ (2 * α) + ((d : ℝ) - 2) + t ^ (2 * α)) /
        (((d : ℝ) - 2 + t) ^ 2 + ((d : ℝ) - 2) + t ^ 2) ^ α := by rfl

/-- Pointwise definitional expansion of `flatSingleNegBranch`. -/
@[simp] theorem flatSingleNegBranch_apply (d : ℕ) (α t : ℝ) :
    flatSingleNegBranch d α t =
      (((d : ℝ) - 2 + t) ^ (2 * α) + ((d : ℝ) - 2) + t ^ (2 * α)) /
        (((d : ℝ) - 2 + t) ^ 2 + ((d : ℝ) - 2) + t ^ 2) ^ α := by rfl

/-- At `t = 1` (`3 ≤ d`), `flatSingleNegBranch d α 1` equals `flatAsymBranch d α`. -/
theorem flatSingleNegBranch_one {d : ℕ} (hd : 3 ≤ d) (α : ℝ) :
    flatSingleNegBranch d α 1 = flatAsymBranch d α := by
  rw [flatSingleNegBranch_apply, flatAsymBranch_eq]
  have hd_cast : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.2 hd
  set x : ℝ := (d : ℝ) - 1; have hx0 : 0 < x := by dsimp [x]; linarith
  have hd0 : 0 < (d : ℝ) := by linarith
  have hnum : x ^ (2 * α) + ((d : ℝ) - 2) + 1 ^ (2 * α) = x ^ α * (x ^ α + x ^ (1 - α)) := by
    rw [Real.one_rpow, show x ^ (2 * α) + ((d : ℝ) - 2) + 1 = x ^ (2 * α) + x by dsimp [x]; ring]
    linarith [show x ^ α * x ^ α = x ^ (2 * α) by rw [← Real.rpow_add hx0]; congr 1; ring,
      show x ^ α * x ^ (1 - α) = x by
        rw [← Real.rpow_add hx0, show α + (1 - α) = 1 by ring, Real.rpow_one]]
  rw [show (d : ℝ) - 2 + 1 = x by dsimp [x]; ring, hnum,
    show (x ^ 2 + ((d : ℝ) - 2) + 1 ^ 2) ^ α = (d : ℝ) ^ α * x ^ α by
      rw [show x ^ 2 + ((d : ℝ) - 2) + 1 ^ 2 = (d : ℝ) * x by dsimp [x]; ring,
        Real.mul_rpow hd0.le hx0.le],
    mul_comm ((d : ℝ) ^ α) (x ^ α), mul_div_mul_left _ _ (Real.rpow_pos_of_pos hx0 α).ne',
    div_eq_mul_inv, ← Real.rpow_neg hd0.le, mul_comm]

/-- As `t → ∞` (`0 < α`), `flatSingleNegBranch d α t` converges to `2 ^ (1 - α)`. -/
theorem tendsto_flatSingleNegBranch (d : ℕ) {α : ℝ} (hα : 0 < α) :
    Tendsto (flatSingleNegBranch d α) atTop (𝓝 (2 ^ (1 - α))) := by
  let n : ℝ := (d : ℝ) - 2
  have hn_ge : -2 ≤ n := by dsimp [n]; linarith [Nat.cast_nonneg (α := ℝ) d]
  have hbase : Tendsto (fun t : ℝ ↦ 1 + n * t⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := n)).mul tendsto_inv_atTop_zero)
  have hnum : Tendsto (fun t : ℝ ↦ (1 + n * t⁻¹) ^ (2 * α) + n * t ^ (-(2 * α)) + 1)
      atTop (𝓝 2) := by
    simpa only [Real.one_rpow, mul_zero, add_zero, one_add_one_eq_two] using
      ((hbase.rpow_const (Or.inl one_ne_zero)).add
        ((tendsto_const_nhds (x := n)).mul (tendsto_rpow_neg_atTop (by positivity)))).add
      (tendsto_const_nhds (x := (1 : ℝ)))
  have hden_base : Tendsto (fun t : ℝ ↦ (1 + n * t⁻¹) ^ 2 + n * (t⁻¹) ^ 2 + 1) atTop (𝓝 2) := by
    simpa only [one_pow, zero_pow two_ne_zero, mul_zero, add_zero, one_add_one_eq_two] using
      ((hbase.pow 2).add ((tendsto_const_nhds (x := n)).mul (tendsto_inv_atTop_zero.pow 2))).add
      (tendsto_const_nhds (x := (1 : ℝ)))
  have hquot := hnum.div (hden_base.rpow_const (p := α) (Or.inl two_ne_zero))
    (Real.rpow_pos_of_pos zero_lt_two α).ne'
  rw [show (2 : ℝ) / 2 ^ α = 2 ^ (1 - α) by
    rw [div_eq_mul_inv, ← Real.rpow_neg zero_le_two, mul_comm,
      ← Real.rpow_add_one two_ne_zero]; ring_nf] at hquot
  refine hquot.congr' (eventually_atTop.2 ⟨3, fun t ht ↦ ?_⟩)
  dsimp; have ht0 : 0 < t := by linarith
  have ht_inv : t⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) ht
  have h1pos : 0 < 1 + n * t⁻¹ := by nlinarith [inv_nonneg.2 ht0.le]
  have hq_pos : 0 < (1 + n * t⁻¹) ^ 2 + n * (t⁻¹) ^ 2 + 1 := by
    have ht1 : 1 / 9 ≤ 1 := by norm_num
    have hns : (-2 : ℝ) * (t⁻¹) ^ 2 ≤ n * (t⁻¹) ^ 2 := by
      gcongr
    have hsq1 : (t⁻¹) ^ 2 ≤ 1 / 9 := by
      nlinarith [inv_nonneg.2 ht0.le]
    nlinarith [sq_nonneg (1 + n * t⁻¹)]
  have ht_canc : t ^ (2 * α) * t ^ (-(2 * α)) = 1 := by
    rw [← Real.rpow_add ht0, add_neg_cancel, Real.rpow_zero]
  rw [flatSingleNegBranch_apply, show (d : ℝ) - 2 = n from rfl,
    show (n + t) ^ 2 + n + t ^ 2 = t ^ 2 * ((1 + n * t⁻¹) ^ 2 + n * (t⁻¹) ^ 2 + 1) by
      field_simp [ht0.ne']; ring,
    show n + t = t * (1 + n * t⁻¹) by field_simp [ht0.ne']; ring,
    Real.mul_rpow ht0.le h1pos.le, Real.mul_rpow (sq_nonneg t) hq_pos.le,
    show (t ^ 2) ^ α = t ^ (2 * α) by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le]; norm_num,
    show t ^ (2 * α) * (1 + n * t⁻¹) ^ (2 * α) + n + t ^ (2 * α) =
      t ^ (2 * α) * ((1 + n * t⁻¹) ^ (2 * α) + n * t ^ (-(2 * α)) + 1) by
        linear_combination -n * ht_canc,
    mul_div_mul_left _ _ (Real.rpow_pos_of_pos ht0 (2 * α)).ne']

/-- Exceptional constancy at `(d, α) = (3, 2)`: `flatSingleNegBranch 3 2 t = 1 / 2` for
`1 ≤ t`. -/
theorem flatSingleNegBranch_three_two {t : ℝ} (_ht : 1 ≤ t) :
    flatSingleNegBranch 3 2 t = 1 / 2 := by
  rw [flatSingleNegBranch_apply, show (2 : ℝ) * 2 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    Real.rpow_natCast, Real.rpow_two,
    show (((3 : ℕ) : ℝ) - 2 + t) ^ 4 + (((3 : ℕ) : ℝ) - 2) + t ^ 4 =
      2 * (t ^ 2 + t + 1) ^ 2 by push_cast; ring,
    show ((((3 : ℕ) : ℝ) - 2 + t) ^ 2 + (((3 : ℕ) : ℝ) - 2) + t ^ 2) ^ 2 =
      4 * (t ^ 2 + t + 1) ^ 2 by push_cast; ring,
    mul_div_mul_right _ _ (pow_ne_zero 2 (by nlinarith))]; norm_num

private lemma flatAsymBranch_three_two : flatAsymBranch 3 2 = 1 / 2 := by
  rw [flatAsymBranch_eq]; norm_num
private def m1H (n β t : ℝ) : ℝ := (1 - t) * (n + t) ^ β + (n + t + 1) * t ^ β - (n + 2 * t)
private def m1J (n β x : ℝ) : ℝ :=
  1 + (n + 1) * x - (1 - x) * (1 + n * x) ^ β - (2 + n * x) * x ^ β
private def m1JDeriv (n β x : ℝ) : ℝ :=
  n + 1 + (1 + n * x) ^ β - β * n * (1 - x) * (1 + n * x) ^ (β - 1) -
    n * x ^ β - β * (2 + n * x) * x ^ (β - 1)
private def m1A (n β t : ℝ) : ℝ := (2 - n * (β - 1)) * t + n * (β + 1)
private def m1B (n β t : ℝ) : ℝ := 2 * (β - 1) * t + n * (β + 1)
private def m1K (n β t : ℝ) : ℝ := n * (n + t) ^ (β - 2) * m1A n β t - m1B n β t
private def m1L (n β t : ℝ) : ℝ := m1B n β t / (n * (n + t) ^ (β - 2) * m1A n β t)
private def m1M (n β t : ℝ) : ℝ :=
  2 * (β - 2) * (n * (β - 1) - 2) * t ^ 2 +
    n * (β + 1) * ((n - 2) * (β - 1) + 2) * t + n ^ 2 * (β + 1) * (n + 2 - β)
private def m1P (β t : ℝ) : ℝ := (1 + t) ^ (β - 3) * ((3 - β) * t + β - 1)

private lemma hasDerivAt_flatSingleNegBranch {d : ℕ} (hd : 3 ≤ d) (α t : ℝ) (ht : 0 < t) :
    HasDerivAt (flatSingleNegBranch d α)
      (2 * α * (((d : ℝ) - 2 + t) ^ 2 + ((d : ℝ) - 2) + t ^ 2) ^ (-α - 1) *
        ((d : ℝ) - 2) * m1H ((d : ℝ) - 2) (2 * α - 1) t) t := by
  let n : ℝ := (d : ℝ) - 2
  have hn1 : 1 ≤ n := by linarith [show (3 : ℝ) ≤ d from Nat.ofNat_le_cast.2 hd]
  have hnt : 0 < n + t := by linarith
  have hq : 0 < (n + t) ^ 2 + n + t ^ 2 := by positivity
  have hd_q : HasDerivAt (fun x : ℝ ↦ (n + x) ^ 2 + n + x ^ 2) (2 * (n + t) + 2 * t) t :=
    mk_hasDerivAt (((((hasDerivAt_id' t).const_add n).pow 2).add_const n).add
      ((hasDerivAt_id' t).pow 2)) (fun _ ↦ by simp) (by ring)
  have hprod : HasDerivAt
      (fun x : ℝ ↦ ((n + x) ^ (2 * α) + n + x ^ (2 * α)) * ((n + x) ^ 2 + n + x ^ 2) ^ (-α))
      (2 * α * ((n + t) ^ 2 + n + t ^ 2) ^ (-α - 1) * n * m1H n (2 * α - 1) t) t := by
    refine mk_hasDerivAt ((((hd_rpow_add n hnt (2 * α)).add_const n).add
      (hd_rpow_id ht (2 * α))).mul (hd_q.rpow_const (p := -α) (Or.inl hq.ne')))
      (fun _ ↦ by simp) ?_
    simp only [Pi.add_apply]
    have eq_q : ((n + t) ^ 2 + n + t ^ 2) ^ (-α) =
        ((n + t) ^ 2 + n + t ^ 2) ^ (-α - 1) * ((n + t) ^ 2 + n + t ^ 2) := by
      nth_rw 1 [show -α = (-α - 1) + 1 by ring]; exact Real.rpow_add_one hq.ne' _
    have eq_u : (n + t) ^ (2 * α) = (n + t) ^ (2 * α - 1) * (n + t) := by
      nth_rw 1 [show 2 * α = (2 * α - 1) + 1 by ring]; exact Real.rpow_add_one hnt.ne' _
    have eq_t : t ^ (2 * α) = t ^ (2 * α - 1) * t := by
      nth_rw 1 [show 2 * α = (2 * α - 1) + 1 by ring]; exact Real.rpow_add_one ht.ne' _
    rw [eq_q, eq_u, eq_t, m1H]; ring
  refine hprod.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun x (_hx : 0 < x) ↦ ?_)
  dsimp; rw [flatSingleNegBranch_apply, show (d : ℝ) - 2 = n from rfl, div_eq_mul_inv,
    Real.rpow_neg (by positivity : 0 ≤ (n + x) ^ 2 + n + x ^ 2)]
private lemma m1H_eq_rpow_mul_m1J (n β t : ℝ) (hn : 0 ≤ n) (ht : 0 < t) :
    m1H n β t = t ^ (β + 1) * m1J n β t⁻¹ := by
  have hexp2 : t ^ β * (t⁻¹) ^ β = 1 := by
    rw [Real.inv_rpow ht.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos ht β).ne']
  rw [m1H, m1J, show n + t = t * (1 + n * t⁻¹) by field_simp [ht.ne']; ring,
    Real.mul_rpow ht.le (by positivity), Real.rpow_add_one ht.ne' β]
  calc
    (1 - t) * (t ^ β * (1 + n * t⁻¹) ^ β) + (t * (1 + n * t⁻¹) + 1) * t ^ β - (n + 2 * t)
      = t ^ β * (t * (1 + (n + 1) * t⁻¹ - (1 - t⁻¹) * (1 + n * t⁻¹) ^ β)) -
          (2 * t + n) * (t ^ β * (t⁻¹) ^ β) := by rw [hexp2]; field_simp [ht.ne']; ring
    _ = t ^ β * t * (1 + (n + 1) * t⁻¹ - (1 - t⁻¹) * (1 + n * t⁻¹) ^ β -
          (2 + n * t⁻¹) * (t⁻¹) ^ β) := by field_simp [ht.ne']
private lemma continuousOn_m1J {n β : ℝ} (hβ : 0 < β) : ContinuousOn (m1J n β) (Icc 0 1) :=
  (((by fun_prop : Continuous fun x : ℝ ↦ 1 + (n + 1) * x).sub
    ((by fun_prop : Continuous fun x : ℝ ↦ 1 - x).mul
      ((by fun_prop : Continuous fun x : ℝ ↦ 1 + n * x).rpow_const fun _ ↦ Or.inr hβ.le))).sub
    ((by fun_prop : Continuous fun x : ℝ ↦ 2 + n * x).mul
      (continuous_id.rpow_const fun _ ↦ Or.inr hβ.le))).continuousOn
private lemma m1J_zero {n β : ℝ} (hβ : 0 < β) : m1J n β 0 = 0 := by
  simp [m1J, Real.zero_rpow hβ.ne']
private lemma m1J_one (n β : ℝ) : m1J n β 1 = 0 := by simp [m1J]; ring
private lemma hasDerivAt_m1J {n β x : ℝ} (hn : 0 ≤ n) (hx : 0 < x) :
    HasDerivAt (m1J n β) (m1JDeriv n β x) x :=
  mk_hasDerivAt (((((hasDerivAt_id' x).const_mul (n + 1)).const_add 1).sub
    (((hasDerivAt_id' x).const_sub 1).mul (hd_rpow_lin n (by positivity) β))).sub
    ((((hasDerivAt_id' x).const_mul n).const_add 2).mul (hd_rpow_id hx β)))
    (fun _ ↦ by simp [m1J]) (by simp [m1JDeriv]; ring)
private lemma hasDerivAt_m1JDeriv {n β x : ℝ} (hn : 0 ≤ n) (hx : 0 < x) :
    HasDerivAt (m1JDeriv n β) (β * x ^ (β - 1) * m1K n β x⁻¹) x := by
  have h1nx : 0 < 1 + n * x := by positivity
  have d1 := (hd_rpow_lin n h1nx β).const_add (n + 1)
  have d2 := (((hasDerivAt_id' x).const_sub 1).const_mul (β * n)).mul (hd_rpow_lin n h1nx (β - 1))
  have d4 := ((((hasDerivAt_id' x).const_mul n).const_add 2).const_mul β).mul
    (hd_rpow_id hx (β - 1))
  refine mk_hasDerivAt (((d1.sub d2).sub ((hd_rpow_id hx β).const_mul n)).sub d4)
    (fun _ ↦ by simp [m1JDeriv]) ?_
  set t : ℝ := x⁻¹; have hxt : x * t = 1 := mul_inv_cancel₀ hx.ne'
  have h1nx_eq : 1 + n * x = x * (n + t) := by linear_combination -hxt
  have e1 : (1 + n * x) ^ (β - 2) = x ^ (β - 2) * (n + t) ^ (β - 2) := by
    rw [h1nx_eq, Real.mul_rpow hx.le (by linarith [inv_pos.2 hx])]
  have e2 : (1 + n * x) ^ (β - 1) = x ^ (β - 2) * x * ((n + t) ^ (β - 2) * (n + t)) := by
    nth_rw 1 [show β - 1 = (β - 2) + 1 by ring]
    rw [Real.rpow_add_one h1nx.ne', e1, h1nx_eq]; ring
  have e3 : x ^ (β - 1) = x ^ (β - 2) * x := by
    nth_rw 1 [show β - 1 = (β - 2) + 1 by ring]; exact Real.rpow_add_one hx.ne' _
  rw [show β - 1 - 1 = β - 2 by ring, e2, e1, e3, show 1 - x = x * (t - 1) by
    linear_combination -hxt, show 2 + n * x = x * (2 * t + n) by linear_combination -2 * hxt,
    m1K, m1A, m1B]; ring
private lemma continuousOn_deriv_m1J {n β : ℝ} (hn : 0 ≤ n) :
    ContinuousOn (deriv (m1J n β)) (Ioo 0 1) :=
  (show ContinuousOn (m1JDeriv n β) (Ioo 0 1) from fun _ hx ↦
    (hasDerivAt_m1JDeriv hn hx.1).continuousAt.continuousWithinAt).congr
    fun _ hx ↦ (hasDerivAt_m1J hn hx.1).deriv
private lemma deriv2_m1J_atMostOne {n β : ℝ} (hn : 0 ≤ n) (hβ : 0 < β)
    (hk : ∀ t₁ ∈ Ioi 1, ∀ t₂ ∈ Ioi 1, m1K n β t₁ = 0 → m1K n β t₂ = 0 → t₁ = t₂) :
    ∀ x ∈ Ioo 0 1, ∀ y ∈ Ioo 0 1,
      deriv (deriv (m1J n β)) x = 0 → deriv (deriv (m1J n β)) y = 0 → x = y := by
  have hd2_eq : ∀ z ∈ Ioo 0 1, deriv (deriv (m1J n β)) z = β * z ^ (β - 1) * m1K n β z⁻¹ :=
    fun z hz ↦ ((hasDerivAt_m1JDeriv hn hz.1).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds hz.1 hz.2)
        fun _ hw ↦ (hasDerivAt_m1J hn hw.1).deriv)).deriv
  intro x hx y hy hdx hdy; rw [hd2_eq x hx] at hdx; rw [hd2_eq y hy] at hdy
  exact inv_inj.1 (hk x⁻¹ ((one_lt_inv₀ hx.1).2 hx.2) y⁻¹ ((one_lt_inv₀ hy.1).2 hy.2)
    ((mul_eq_zero.1 hdx).resolve_left (mul_ne_zero hβ.ne' (Real.rpow_pos_of_pos hx.1 _).ne'))
    ((mul_eq_zero.1 hdy).resolve_left (mul_ne_zero hβ.ne' (Real.rpow_pos_of_pos hy.1 _).ne')))
private lemma m1H_sign_excl {n β : ℝ} (hn : 0 ≤ n) (hβ : 0 < β)
    (hk : ∀ t₁ ∈ Ioi 1, ∀ t₂ ∈ Ioi 1, m1K n β t₁ = 0 → m1K n β t₂ = 0 → t₁ = t₂)
    {t₁ t₂ t₃ : ℝ} (ht₁ : 1 < t₁) (h12 : t₁ < t₂) (h23 : t₂ < t₃) :
    (m1H n β t₁ ≤ 0 → 0 ≤ m1H n β t₂ → m1H n β t₃ < 0 → False) ∧
      (0 ≤ m1H n β t₁ → m1H n β t₂ ≤ 0 → 0 < m1H n β t₃ → False) ∧
      (m1H n β t₁ < 0 → 0 ≤ m1H n β t₂ → m1H n β t₃ ≤ 0 → False) := by
  have ⟨hp1, hp2, hp3⟩ : 0 < t₁ ^ (β + 1) ∧ 0 < t₂ ^ (β + 1) ∧ 0 < t₃ ^ (β + 1) :=
    ⟨Real.rpow_pos_of_pos (by linarith) _, Real.rpow_pos_of_pos (by linarith) _,
      Real.rpow_pos_of_pos (by linarith) _⟩
  have e1 := m1H_eq_rpow_mul_m1J n β t₁ hn (by linarith)
  have e2 := m1H_eq_rpow_mul_m1J n β t₂ hn (by linarith)
  have e3 := m1H_eq_rpow_mul_m1J n β t₃ hn (by linarith)
  have hd2 := deriv2_m1J_atMostOne hn hβ hk
  have ⟨hi0, hi32, hi21, hi1⟩ : 0 < t₃⁻¹ ∧ t₃⁻¹ < t₂⁻¹ ∧ t₂⁻¹ < t₁⁻¹ ∧ t₁⁻¹ < 1 :=
    ⟨inv_pos.2 (by linarith), inv_strictAnti₀ (by linarith) h23,
      inv_strictAnti₀ (by linarith) h12, inv_lt_one_of_one_lt₀ ht₁⟩
  refine ⟨fun h₁ h₂ h₃ ↦ not_neg_nonneg_nonpos_of_atMostOne_secondDeriv (continuousOn_m1J hβ)
    (continuousOn_deriv_m1J hn) hd2 (m1J_zero hβ) (m1J_one n β) hi0 hi32 hi21 hi1
    (neg_of_mul_neg_right (e3 ▸ h₃) hp3.le) (nonneg_of_mul_nonneg_right (e2 ▸ h₂) hp2)
    (nonpos_of_mul_nonpos_right (e1 ▸ h₁) hp1), fun h₁ h₂ h₃ ↦ ?_,
    fun h₁ h₂ h₃ ↦ not_nonpos_nonneg_neg_of_atMostOne_secondDeriv (continuousOn_m1J hβ)
      (continuousOn_deriv_m1J hn) hd2 (m1J_zero hβ) (m1J_one n β) hi0 hi32 hi21 hi1
      (nonpos_of_mul_nonpos_right (e3 ▸ h₃) hp3) (nonneg_of_mul_nonneg_right (e2 ▸ h₂) hp2)
      (neg_of_mul_neg_right (e1 ▸ h₁) hp1.le)⟩
  have hd2_neg : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1,
      deriv (deriv (-m1J n β)) x = 0 → deriv (deriv (-m1J n β)) y = 0 → x = y := by
    intro x hx y hy hdx hdy
    have hfun : deriv (-m1J n β) = -deriv (m1J n β) := funext fun _ ↦ deriv.neg
    rw [hfun, deriv.neg, neg_eq_zero] at hdx hdy; exact hd2 x hx y hy hdx hdy
  exact not_neg_nonneg_nonpos_of_atMostOne_secondDeriv (continuousOn_m1J hβ).neg
    (by simpa [funext fun _ ↦ deriv.neg] using (continuousOn_deriv_m1J hn).neg)
    hd2_neg (by simp [m1J_zero hβ]) (by simp [m1J_one]) hi0 hi32 hi21 hi1
    (neg_lt_zero.2 (pos_of_mul_pos_right (e3 ▸ h₃) hp3.le))
    (neg_nonneg.2 (nonpos_of_mul_nonpos_right (e2 ▸ h₂) hp2))
    (neg_nonpos.2 (nonneg_of_mul_nonneg_right (e1 ▸ h₁) hp1))

private lemma hasDerivAt_m1L {n β t : ℝ} (hn : 0 < n) (hnt : 0 < n + t) (hA : m1A n β t ≠ 0) :
    HasDerivAt (m1L n β) ((n * (n + t) ^ (β - 3) * ((β - 1) * m1M n β t)) /
      (n * (n + t) ^ (β - 2) * m1A n β t) ^ 2) t := by
  have hdB : HasDerivAt (m1B n β) (2 * (β - 1)) t :=
    mk_hasDerivAt (((hasDerivAt_id' t).const_mul (2 * (β - 1))).add_const (n * (β + 1)))
      (fun _ ↦ by simp [m1B]) (by ring)
  have hdA : HasDerivAt (m1A n β) (2 - n * (β - 1)) t :=
    mk_hasDerivAt (((hasDerivAt_id' t).const_mul (2 - n * (β - 1))).add_const (n * (β + 1)))
      (fun _ ↦ by simp [m1A]) (by ring)
  have hV_ne : n * (n + t) ^ (β - 2) * m1A n β t ≠ 0 :=
    mul_ne_zero (mul_ne_zero hn.ne' (Real.rpow_pos_of_pos hnt _).ne') hA
  refine mk_hasDerivAt (hdB.div (((hd_rpow_add n hnt (β - 2)).const_mul n).mul hdA) hV_ne)
    (fun _ ↦ by simp [m1L]) ?_
  simp only [Pi.mul_apply]
  have hexp : (n + t) ^ (β - 2) = (n + t) ^ (β - 3) * (n + t) := by
    nth_rw 1 [show β - 2 = (β - 3) + 1 by ring]; exact Real.rpow_add_one hnt.ne' _
  rw [show β - 2 - 1 = β - 3 by ring]; congr 1; rw [hexp, m1M, m1A, m1B]; ring
private lemma m1K_atMostOne_of_m1M_pos {n β : ℝ} (hn : 1 ≤ n) (hβ1 : β ≠ 1)
    (hS_mem : ∀ t : ℝ, 1 < t → m1K n β t = 0 → 0 < m1A n β t)
    (hm_pos : ∀ t : ℝ, 1 < t → 0 < m1A n β t → 0 < m1M n β t) :
    ∀ t₁ ∈ Ioi 1, ∀ t₂ ∈ Ioi 1, m1K n β t₁ = 0 → m1K n β t₂ = 0 → t₁ = t₂ := by
  let S : Set ℝ := {t : ℝ | 1 < t ∧ 0 < m1A n β t}
  have hS_conv : Convex ℝ S := fun x hx y hy u v hu hv huv ↦ by
    simp only [smul_eq_mul] at hx hy ⊢
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · rw [zero_mul, zero_add, show v = 1 by linarith, one_mul]; exact hy
    · refine ⟨by nlinarith [hx.1, hy.1], ?_⟩
      rw [show m1A n β (u * x + v * y) = u * m1A n β x + v * m1A n β y by
        dsimp [m1A]; linear_combination (n * (β + 1)) * huv.symm]
      exact add_pos_of_pos_of_nonneg (mul_pos hu_pos hx.2) (mul_nonneg hv hy.2.le)
  have hS_open : IsOpen S := isOpen_Ioi.inter
    (isOpen_lt continuous_const (show Continuous (m1A n β) by unfold m1A; fun_prop))
  have hmono : StrictMonoOn (fun t ↦ (β - 1) * m1L n β t) S :=
    strictMonoOn_of_hasDerivAt_pos hS_conv
      (fun t ht ↦ (hasDerivAt_m1L (by linarith) (by linarith [ht.1]) ht.2.ne').const_mul (β - 1))
      fun t ht ↦ by
        rw [hS_open.interior_eq] at ht; have hnt : 0 < n + t := by linarith [ht.1]
        rw [mul_div_assoc', show (β - 1) * (n * (n + t) ^ (β - 3) * ((β - 1) * m1M n β t)) =
          n * (n + t) ^ (β - 3) * (β - 1) ^ 2 * m1M n β t by ring]
        exact div_pos (mul_pos (mul_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hnt _))
          (sq_pos_of_ne_zero (sub_ne_zero.2 hβ1))) (hm_pos t ht.1 ht.2))
          (sq_pos_of_ne_zero (mul_ne_zero
            (mul_ne_zero (by linarith) (Real.rpow_pos_of_pos hnt _).ne') ht.2.ne'))
  have hk_iff : ∀ t : ℝ, 1 < t → 0 < m1A n β t → (m1K n β t = 0 ↔ m1L n β t = 1) :=
    fun t ht hA ↦ (sub_eq_zero.trans eq_comm).trans (div_eq_one_iff_eq
      (mul_ne_zero (mul_ne_zero (by linarith) (Real.rpow_pos_of_pos (by linarith) _).ne')
        hA.ne')).symm
  intro t₁ ht₁ t₂ ht₂ hk₁ hk₂
  have hs₁ : t₁ ∈ S := ⟨ht₁, hS_mem t₁ ht₁ hk₁⟩; have hs₂ : t₂ ∈ S := ⟨ht₂, hS_mem t₂ ht₂ hk₂⟩
  rw [hk_iff t₁ ht₁ hs₁.2] at hk₁; rw [hk_iff t₂ ht₂ hs₂.2] at hk₂
  exact hmono.injOn hs₁ hs₂ (by rw [hk₁, hk₂])
private lemma m1K_atMostOne_of_lt_one {n β : ℝ} (hn : 1 ≤ n) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∀ t₁ ∈ Ioi 1, ∀ t₂ ∈ Ioi 1, m1K n β t₁ = 0 → m1K n β t₂ = 0 → t₁ = t₂ :=
  m1K_atMostOne_of_m1M_pos hn hβ1.ne
    (fun t ht _ ↦ by dsimp [m1A]; nlinarith [show 0 < 2 - n * (β - 1) by nlinarith,
      show 0 < n * (β + 1) by positivity])
    fun t _ _ ↦ by
      let a : ℝ := 2 * (β - 2) * (n * (β - 1) - 2); let c : ℝ := n ^ 2 * (β + 1) * (n + 2 - β)
      let b : ℝ := n * (β + 1) * ((n - 2) * (β - 1) + 2)
      have ha : 0 < a := mul_pos_of_neg_of_neg (by linarith) (by nlinarith)
      have hdisc_neg : b ^ 2 - 4 * a * c < 0 := by
        rw [show b ^ 2 - 4 * a * c = n ^ 2 * (β + 1) * (β - 3) * (β * (n + 2) - 5 * n - 4) *
          (β * (n + 2) - n - 4) by dsimp [a, b, c]; ring]
        exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
          (mul_neg_of_pos_of_neg (by positivity) (by linarith)) (by nlinarith)) (by nlinarith)
      have hsq : 4 * a * m1M n β t = (2 * a * t + b) ^ 2 - (b ^ 2 - 4 * a * c) := by
        dsimp [m1M, a, b, c]; ring
      nlinarith [sq_nonneg (2 * a * t + b)]
private lemma m1K_atMostOne_of_gt_one {n β : ℝ} (hn : 2 ≤ n) (hβ1 : 1 < β) :
    ∀ t₁ ∈ Ioi 1, ∀ t₂ ∈ Ioi 1, m1K n β t₁ = 0 → m1K n β t₂ = 0 → t₁ = t₂ :=
  m1K_atMostOne_of_m1M_pos (by linarith) hβ1.ne'
    (fun t ht hk ↦ by
      by_contra hle; push Not at hle
      have hB : 0 < m1B n β t := by dsimp [m1B]; nlinarith [show 0 < n * (β + 1) by positivity]
      have hterm := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith : 0 ≤ n)
        (Real.rpow_nonneg (by linarith : 0 ≤ n + t) (β - 2))) hle
      dsimp [m1K] at hk; linarith)
    fun t ht hA ↦ by
      rcases le_or_gt (n * (β - 1)) 2 with hnb | hnb
      · have hβ2 : β ≤ 2 := by nlinarith
        dsimp [m1M]; linarith [
          mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith : 2 * (β - 2) ≤ 0)
            (by linarith : n * (β - 1) - 2 ≤ 0)) (sq_nonneg t),
          mul_pos (mul_pos (by positivity : 0 < n * (β + 1))
            (by nlinarith : 0 < (n - 2) * (β - 1) + 2)) (by linarith : 0 < t),
          mul_pos (by positivity : 0 < n ^ 2 * (β + 1)) (by linarith : 0 < n + 2 - β)]
      · rcases le_or_gt 2 β with hβ2 | hβ2
        · rw [show m1M n β t = (n + 1) * (β * (n ^ 2 - 4) + n ^ 2 + 8) +
            (4 * (β - 2) * (n * (β - 1) - 2) + n * (β + 1) * ((n - 2) * (β - 1) + 2)) * (t - 1) +
            2 * (β - 2) * (n * (β - 1) - 2) * (t - 1) ^ 2 by dsimp [m1M]; ring]
          linarith [mul_pos (by linarith : 0 < n + 1)
            (by nlinarith [show 0 ≤ n ^ 2 - 4 by nlinarith] : 0 < β * (n ^ 2 - 4) + n ^ 2 + 8),
            mul_pos (add_pos_of_nonneg_of_pos
              (mul_nonneg (by linarith : 0 ≤ 4 * (β - 2)) (by linarith : 0 ≤ n * (β - 1) - 2))
              (mul_pos (by positivity : 0 < n * (β + 1))
                (by nlinarith : 0 < (n - 2) * (β - 1) + 2))) (by linarith : 0 < t - 1),
            mul_nonneg (mul_nonneg (by linarith : 0 ≤ 2 * (β - 2))
              (by linarith : 0 ≤ n * (β - 1) - 2)) (sq_nonneg (t - 1))]
        · let dA : ℝ := n * (β - 1) - 2; have hdA : 0 < dA := sub_pos.2 hnb
          let tA : ℝ := n * (β + 1) / dA; let a : ℝ := 2 * (β - 2) * dA
          have ht_lt : t < tA := (lt_div_iff₀ hdA).2 (by dsimp [m1A, dA] at hA ⊢; linarith)
          let θ : ℝ := (t - 1) / (tA - 1); have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
          have hθ1 : 0 < 1 - θ := sub_pos.2 ((div_lt_one (by linarith)).2 (by linarith))
          have hquad : m1M n β t =
              (1 - θ) * m1M n β 1 + θ * m1M n β tA - a * θ * (1 - θ) * (tA - 1) ^ 2 := by
            nth_rw 1 [show t = (1 - θ) * 1 + θ * tA by
              dsimp [θ]; field_simp [show tA - 1 ≠ 0 by linarith]; ring]; dsimp [m1M, a, dA]; ring
          have hm1 : 0 < m1M n β 1 := by
            rw [show m1M n β 1 = (n + 1) * (β * (n ^ 2 - 4) + n ^ 2 + 8) by dsimp [m1M]; ring]
            exact mul_pos (by linarith) (by nlinarith)
          have hmtA : 0 < m1M n β tA := by
            have hf : dA * m1M n β tA = n ^ 2 * (β + 1) * (n + 1) * (2 * (β - 1) + dA) := by
              dsimp [m1M, tA, dA]; field_simp [hdA.ne']; ring
            exact pos_of_mul_pos_right (hf ▸ mul_pos (by positivity) (by linarith)) hdA.le
          rw [hquad]; nlinarith [mul_pos hθ1 hm1, mul_pos hθ0 hmtA,
            mul_pos (mul_pos (mul_pos (neg_pos.2 (mul_neg_of_neg_of_pos (by linarith) hdA) :
              0 < -a) hθ0) hθ1) (sq_pos_of_pos (by linarith : 0 < tA - 1))]

private lemma m1K_one_one_props :
    (∀ β : ℝ, m1K 1 β 1 = (2 : ℝ) ^ β - 3 * β + 1) ∧
      (∀ β ∈ Ioo (1 : ℝ) 3, m1K 1 β 1 < 0) ∧ (∀ β : ℝ, 3 < β → 0 < m1K 1 β 1) := by
  let φ : ℝ → ℝ := fun β ↦ (2 : ℝ) ^ β - 3 * β + 1
  have hφ_eq : ∀ β : ℝ, m1K 1 β 1 = φ β := fun β ↦ by
    dsimp [m1K, m1A, m1B, φ]; norm_num
    linarith [show (2 : ℝ) ^ (β - 2) * 4 = 2 ^ β by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_add zero_lt_two]; congr 1; ring]
  have hdφ : ∀ β : ℝ, HasDerivAt φ (Real.log 2 * (2 : ℝ) ^ β - 3) β := fun β ↦
    mk_hasDerivAt (((hd_const_rpow zero_lt_two β).sub
      ((hasDerivAt_id' β).const_mul 3)).add_const 1) (fun _ ↦ by simp [φ]) (by ring)
  have hdφ'_mono : StrictMono (fun β : ℝ ↦ Real.log 2 * (2 : ℝ) ^ β - 3) := fun x y hxy ↦ by
    nlinarith [Real.rpow_lt_rpow_of_exponent_lt one_lt_two hxy, Real.log_pos one_lt_two]
  have ⟨hφ1, hφ3⟩ : φ 1 = 0 ∧ φ 3 = 0 := ⟨by dsimp [φ]; norm_num, by dsimp [φ]; norm_num⟩
  have hcont : ContinuousOn φ (Icc 1 3) := fun β _ ↦ (hdφ β).continuousAt.continuousWithinAt
  have hlt13 : ∀ β ∈ Ioo (1 : ℝ) 3, φ β < 0 := fun β hβ ↦ by
    have hmax := (le_max_of_deriv_nonneg_persistent (by norm_num : (1 : ℝ) < 3) hcont
      fun x _ hdx y hy ↦ by
        rw [(hdφ x).deriv] at hdx; rw [(hdφ y).deriv]; exact hdx.trans_lt (hdφ'_mono hy.1)).2 β hβ
    rwa [hφ1, hφ3, max_self] at hmax
  obtain ⟨c, hc_oo, hc_eq⟩ := exists_deriv_eq_zero (by norm_num : (1 : ℝ) < 3) hcont
    (hφ1.trans hφ3.symm)
  rw [(hdφ c).deriv] at hc_eq
  have hmono3 : StrictMonoOn φ (Ici 3) := strictMonoOn_of_hasDerivAt_pos (convex_Ici 3)
    (fun β _ ↦ hdφ β) fun β hβ ↦ by
      rw [interior_Ici] at hβ; exact hc_eq ▸ hdφ'_mono (hc_oo.2.trans hβ)
  exact ⟨hφ_eq, fun β hβ ↦ hφ_eq β ▸ hlt13 β hβ,
    fun β hβ ↦ hφ_eq β ▸ hφ3 ▸ hmono3 (le_rfl : (3 : ℝ) ≤ 3) hβ.le hβ⟩
private lemma hasDerivAt_m1K_one (β t : ℝ) (ht : 0 < t) :
    HasDerivAt (m1K 1 β) ((β - 1) * (m1P β t - 2)) t := by
  have h1t : 0 < 1 + t := by linarith
  have hdA : HasDerivAt (m1A 1 β) (3 - β) t :=
    mk_hasDerivAt (((hasDerivAt_id' t).const_mul (2 - 1 * (β - 1))).add_const (1 * (β + 1)))
      (fun _ ↦ by simp [m1A]) (by ring)
  have hdB : HasDerivAt (m1B 1 β) (2 * (β - 1)) t :=
    mk_hasDerivAt (((hasDerivAt_id' t).const_mul (2 * (β - 1))).add_const (1 * (β + 1)))
      (fun _ ↦ by simp [m1B]) (by ring)
  refine mk_hasDerivAt ((((hd_rpow_add 1 h1t (β - 2)).const_mul 1).mul hdA).sub hdB)
    (fun _ ↦ by simp [m1K]) ?_
  have hexp : (1 + t) ^ (β - 2) = (1 + t) ^ (β - 3) * (1 + t) := by
    nth_rw 1 [show β - 2 = (β - 3) + 1 by ring]; exact Real.rpow_add_one h1t.ne' _
  rw [show β - 2 - 1 = β - 3 by ring, hexp, m1P, m1A]; ring
private lemma hasDerivAt_m1P (β t : ℝ) (ht : 0 < t) :
    HasDerivAt (m1P β) (-(β - 3) * (β - 2) * (t - 1) * (1 + t) ^ (β - 4)) t := by
  have h1t : 0 < 1 + t := by linarith
  refine mk_hasDerivAt ((hd_rpow_add 1 h1t (β - 3)).mul
    (((hasDerivAt_id' t).const_mul (3 - β)).add_const (β - 1))) (fun _ ↦ by dsimp [m1P]; ring) ?_
  have hexp : (1 + t) ^ (β - 3) = (1 + t) ^ (β - 4) * (1 + t) := by
    nth_rw 1 [show β - 3 = (β - 4) + 1 by ring]; exact Real.rpow_add_one h1t.ne' _
  rw [show β - 3 - 1 = β - 4 by ring, hexp]; ring

private lemma atMostOne_root_of_deriv_strictMono_neg {f f' : ℝ → ℝ}
    (hf : ∀ t : ℝ, 1 ≤ t → HasDerivAt f (f' t) t) (hmono : StrictMonoOn f' (Ici 1))
    (hf1 : f 1 < 0) : ∀ t₁ ∈ Ioi 1, ∀ t₂ ∈ Ioi 1, f t₁ = 0 → f t₂ = 0 → t₁ = t₂ := by
  intro t₁ ht₁ t₂ ht₂ hk₁ hk₂; by_contra hne
  wlog hlt : t₁ < t₂ generalizing t₁ t₂
  · exact this t₂ ht₂ t₁ ht₁ hk₂ hk₁ (Ne.symm hne) ((ne_iff_lt_or_gt.1 hne).resolve_left hlt)
  have hcont : ∀ a b : ℝ, 1 ≤ a → ContinuousOn f (Icc a b) :=
    fun a b ha t ht ↦ (hf t (ha.trans ht.1)).continuousAt.continuousWithinAt
  obtain ⟨c₁, hc₁_oo, hc₁_eq⟩ := exists_deriv_eq_slope f ht₁ (hcont 1 t₁ le_rfl)
    (fun t ht ↦ (hf t ht.1.le).differentiableAt.differentiableWithinAt)
  obtain ⟨c₂, hc₂_oo, hc₂_eq⟩ := exists_deriv_eq_zero hlt (hcont t₁ t₂ ht₁.out.le)
    (hk₁.trans hk₂.symm)
  rw [(hf c₁ hc₁_oo.1.le).deriv, hk₁] at hc₁_eq
  rw [(hf c₂ (ht₁.out.trans hc₂_oo.1).le).deriv] at hc₂_eq
  have hc₁_pos : 0 < f' c₁ := hc₁_eq.symm ▸ div_pos (by linarith) (by linarith [ht₁.out])
  linarith [hmono hc₁_oo.1.le (hc₁_oo.1.trans (hc₁_oo.2.trans hc₂_oo.1)).le
    (hc₁_oo.2.trans hc₂_oo.1)]

private lemma m1K_one_atMostOne_of_ne_three {β : ℝ} (hβ1 : 1 < β) (hβ3 : β ≠ 3) :
    ∀ t₁ ∈ Ioi 1, ∀ t₂ ∈ Ioi 1, m1K 1 β t₁ = 0 → m1K 1 β t₂ = 0 → t₁ = t₂ := by
  have hp_anti_of : 0 < (β - 3) * (β - 2) → StrictAntiOn (m1P β) (Ici 1) := fun hprod ↦
    strictAntiOn_of_hasDerivAt_neg (convex_Ici 1)
      (fun x (hx : 1 ≤ x) ↦ hasDerivAt_m1P β x (by linarith)) fun x hx ↦ by
        rw [interior_Ici] at hx
        exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by nlinarith) (by linarith [hx.out]))
          (Real.rpow_pos_of_pos (by linarith [hx.out]) _)
  rcases le_or_gt β 2 with hβ2 | hβ2
  · have hp_lt2 : ∀ t : ℝ, 1 < t → m1P β t < 2 := fun t ht ↦ by
      rcases eq_or_lt_of_le hβ2 with rfl | hβ_lt2
      · dsimp [m1P]; rw [show (2 : ℝ) - 3 = -1 by norm_num, Real.rpow_neg_one,
          show (3 - (2 : ℝ)) * t + 2 - 1 = 1 + t by ring, inv_mul_cancel₀ (by linarith)]; norm_num
      · have hp1 : m1P β 1 ≤ 1 := by
          dsimp [m1P]; rw [show (1 + 1 : ℝ) = 2 by norm_num, show (3 - β) * 1 + β - 1 = 2 by ring,
            ← Real.rpow_add_one two_ne_zero, show β - 3 + 1 = β - 2 by ring]
          exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
        linarith [hp_anti_of (mul_pos_of_neg_of_neg (by linarith) (by linarith))
          (le_rfl : (1 : ℝ) ≤ 1) ht.le ht]
    have hk_anti : StrictAntiOn (m1K 1 β) (Ici 1) := strictAntiOn_of_hasDerivAt_neg (convex_Ici 1)
      (fun t (ht : 1 ≤ t) ↦ hasDerivAt_m1K_one β t (by linarith)) fun t ht ↦ by
        rw [interior_Ici] at ht; nlinarith [hp_lt2 t ht]
    exact fun t₁ ht₁ t₂ ht₂ hk₁ hk₂ ↦ hk_anti.injOn ht₁.out.le ht₂.out.le (hk₁.trans hk₂.symm)
  · rcases lt_or_gt_of_ne hβ3 with hβ_lt3 | hβ_gt3
    · have hp_mono : StrictMonoOn (m1P β) (Ici 1) := strictMonoOn_of_hasDerivAt_pos (convex_Ici 1)
        (fun t (ht : 1 ≤ t) ↦ hasDerivAt_m1P β t (by linarith)) fun t ht ↦ by
          rw [interior_Ici] at ht; exact mul_pos (mul_pos (by nlinarith) (by linarith [ht.out]))
            (Real.rpow_pos_of_pos (by linarith [ht.out]) _)
      exact atMostOne_root_of_deriv_strictMono_neg
        (fun t ht ↦ hasDerivAt_m1K_one β t (by linarith))
        (fun x hx y hy hxy ↦ by nlinarith [hp_mono hx hy hxy])
        (m1K_one_one_props.2.1 β ⟨hβ1, hβ_lt3⟩)
    · have hp_anti := hp_anti_of (mul_pos (by linarith) (by linarith))
      have hneg := atMostOne_root_of_deriv_strictMono_neg (f := -m1K 1 β)
        (f' := fun t ↦ -((β - 1) * (m1P β t - 2)))
        (fun t ht ↦ (hasDerivAt_m1K_one β t (by linarith)).neg)
        (fun x hx y hy hxy ↦ by nlinarith [hp_anti hx hy hxy])
        (neg_lt_zero.2 (m1K_one_one_props.2.2 β hβ_gt3))
      exact fun t₁ ht₁ t₂ ht₂ hk₁ hk₂ ↦ hneg t₁ ht₁ t₂ ht₂ (by simp [hk₁]) (by simp [hk₂])

private def m1U (n β x : ℝ) : ℝ := 1 + (n + 1) * x - (1 - x) * (1 + n * x) ^ β
private lemma tendsto_m1H_asymp (n β : ℝ) :
    (0 < β → β < 1 → Tendsto (fun t : ℝ ↦ m1H n β t / t ^ (1 : ℝ)) atTop (𝓝 (-2))) ∧
      (1 < β → Tendsto (fun t : ℝ ↦ m1H n β t / t ^ β) atTop (𝓝 ((1 - β) * n + 2))) := by
  have hdu0 : HasDerivAt (m1U n β) ((1 - β) * n + 2) 0 :=
    mk_hasDerivAt ((((hasDerivAt_id' 0).const_mul (n + 1)).const_add 1).sub
      (((hasDerivAt_id' 0).const_sub 1).mul (hd_rpow_lin n (by norm_num) β)))
      (fun _ ↦ by simp [m1U]) (by simp; ring)
  have hu_atTop : Tendsto (fun t : ℝ ↦ m1U n β t⁻¹ / t⁻¹) atTop (𝓝 ((1 - β) * n + 2)) :=
    ((hasDerivAt_iff_tendsto_slope.1 hdu0).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun t : ℝ ↦ t⁻¹)
        tendsto_inv_atTop_zero (eventually_atTop.2
          ⟨1, fun _ ht ↦ Set.mem_compl_singleton_iff.2 (inv_ne_zero (by linarith))⟩))).congr
      fun _ ↦ by simp [Function.comp_apply, slope_def_field, m1U]
  have hm1H_id : ∀ t : ℝ, 1 + |n| < t → m1H n β t = t ^ β * (m1U n β t⁻¹ / t⁻¹) - (2 * t + n) :=
    fun t ht ↦ by
      have ht0 : 0 < t := by linarith [abs_nonneg n]
      have habs : |n * t⁻¹| < 1 := by
        rw [abs_mul, abs_of_pos (inv_pos.2 ht0)]; exact (mul_inv_lt_iff₀ ht0).2 (by linarith)
      rw [m1H, m1U, show n + t = t * (1 + n * t⁻¹) by field_simp [ht0.ne']; ring,
        Real.mul_rpow ht0.le (by linarith [neg_abs_le (n * t⁻¹)])]; field_simp [ht0.ne']; ring
  refine ⟨fun _ hβ1 ↦ ?_, fun hβ1 ↦ ?_⟩
  · have hp : Tendsto (fun t : ℝ ↦ t ^ (β - 1)) atTop (𝓝 0) := by
      simpa using tendsto_rpow_neg_atTop (by linarith : 0 < 1 - β)
    have hlin : Tendsto (fun t : ℝ ↦ 2 + n * t⁻¹) atTop (𝓝 2) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).add
        ((tendsto_const_nhds (x := n)).mul tendsto_inv_atTop_zero)
    have hcomb := (hp.mul hu_atTop).sub hlin; rw [zero_mul, zero_sub] at hcomb
    refine hcomb.congr' (eventually_atTop.2 ⟨1 + |n| + 1, fun t ht ↦ ?_⟩)
    dsimp; have ht0 : 0 < t := by linarith [abs_nonneg n]
    have hexp : t ^ β = t ^ (β - 1) * t := by
      nth_rw 1 [show β = (β - 1) + 1 by ring]; exact Real.rpow_add_one ht0.ne' _
    rw [Real.rpow_one, hm1H_id t (by linarith), hexp]; field_simp [ht0.ne']
  · have hp1 : Tendsto (fun t : ℝ ↦ 2 * t ^ (1 - β)) atTop (𝓝 0) := by
      simpa [show -(β - 1) = 1 - β by ring] using
        (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_rpow_neg_atTop (by linarith : 0 < β - 1))
    have hp2 : Tendsto (fun t : ℝ ↦ n * t ^ (-β)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := n)).mul (tendsto_rpow_neg_atTop (by linarith : 0 < β))
    have hcomb := hu_atTop.sub (hp1.add hp2); rw [add_zero, sub_zero] at hcomb
    refine hcomb.congr' (eventually_atTop.2 ⟨1 + |n| + 1, fun t ht ↦ ?_⟩)
    dsimp; have ht0 : 0 < t := by linarith [abs_nonneg n]
    rw [hm1H_id t (by linarith), sub_div, add_div,
      mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos ht0 β).ne',
      show 2 * t / t ^ β = 2 * t ^ (1 - β) by
        rw [mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg ht0.le,
          ← Real.rpow_one_add' ht0.le (by linarith), show 1 + -β = 1 - β by ring],
      show n / t ^ β = n * t ^ (-β) by rw [div_eq_mul_inv, ← Real.rpow_neg ht0.le]]

private lemma exists_gt_of_tendsto_rpow_div {f : ℝ → ℝ} {p c : ℝ}
    (htend : Tendsto (fun t : ℝ ↦ f t / t ^ p) atTop (𝓝 c)) (y : ℝ) :
    (c < 0 → ∃ T > y, f T < 0) ∧ (0 < c → ∃ T > y, 0 < f T) := by
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · obtain ⟨T, hdiv, hTy⟩ := ((htend.eventually (gt_mem_nhds hc)).and
      (eventually_gt_atTop (max 1 y))).exists
    exact ⟨T, (le_max_right 1 y).trans_lt hTy, by
      simpa using (div_lt_iff₀ (Real.rpow_pos_of_pos (by linarith [le_max_left 1 y]) p)).1 hdiv⟩
  · obtain ⟨T, hdiv, hTy⟩ := ((htend.eventually (lt_mem_nhds hc)).and
      (eventually_gt_atTop (max 1 y))).exists
    exact ⟨T, (le_max_right 1 y).trans_lt hTy, by
      simpa using (lt_div_iff₀ (Real.rpow_pos_of_pos (by linarith [le_max_left 1 y]) p)).1 hdiv⟩
private lemma hasDerivAt_m1H_one {n β : ℝ} (hn : 1 ≤ n) :
    m1H n β 1 = 0 ∧ HasDerivAt (m1H n β) (β * (n + 2) - (n + 1) ^ β - 1) 1 :=
  ⟨by simp [m1H]; ring, mk_hasDerivAt (((((hasDerivAt_id' 1).const_sub 1).mul
    (hd_rpow_add n (by linarith) β)).add
      ((((hasDerivAt_id' 1).const_add n).add_const 1).mul (hd_rpow_id one_pos β))).sub
      (((hasDerivAt_id' 1).const_mul 2).const_add n)) (fun _ ↦ by simp [m1H]) (by simp; ring)⟩
private lemma exists_Ioo_neg_of_hasDerivAt_one {f : ℝ → ℝ} {d' b : ℝ} (hb : 1 < b)
    (hf1 : f 1 = 0) (hdf : HasDerivAt f d' 1) (hd_neg : d' < 0) : ∃ t₀ ∈ Ioo 1 b, f t₀ < 0 := by
  have hs := (hasDerivAt_iff_tendsto_slope.1 hdf).mono_left
    (nhdsWithin_mono 1 fun _ (hx : _ ∈ Ioi (1 : ℝ)) ↦ ne_of_gt hx)
  obtain ⟨t₀, ⟨hsl, htb⟩, ht1⟩ := (((hs.eventually (gt_mem_nhds hd_neg)).and
    (nhdsWithin_le_nhds (Iio_mem_nhds hb))).and self_mem_nhdsWithin).exists
  have ht1' : 1 < t₀ := ht1; rw [slope_def_field, hf1, sub_zero] at hsl
  exact ⟨t₀, ⟨ht1, htb⟩, by simpa using (div_lt_iff₀ (sub_pos.2 ht1')).1 hsl⟩

private lemma m1H_deriv_one_neg_of_ge_two {n β : ℝ}
    (hcase : (3 ≤ n ∧ 1 < β) ∨ (n = 2 ∧ 2 ≤ β)) : β * (n + 2) - (n + 1) ^ β - 1 < 0 := by
  have hlog2 : 5 / 8 < Real.log 2 := by
    have hexp1 : 7 / 8 < Real.exp (-1 / 8) := by
      linarith [Real.add_one_lt_exp (by norm_num : (-1 / 8 : ℝ) ≠ 0)]
    have hpow5 := pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num : 5 ≠ 0)
    rw [← Real.exp_nat_mul] at hpow5
    have hmul : Real.exp (5 / 8) * Real.exp ((5 : ℕ) * (-1 / 8 : ℝ)) = 1 := by
      rw [← Real.exp_add]; norm_num
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos (5 / 8))
      (by nlinarith [Real.exp_pos (5 / 8), show (1 : ℝ) < 2 * (7 / 8 : ℝ) ^ 5 by norm_num])
  let ψ : ℝ → ℝ := fun x ↦ x * (n + 2) - (n + 1) ^ x - 1
  have hn0 : 0 < n + 1 := by rcases hcase with ⟨hn, _⟩ | ⟨rfl, _⟩ <;> linarith
  have hdψ : ∀ x : ℝ, HasDerivAt ψ ((n + 2) - Real.log (n + 1) * (n + 1) ^ x) x := fun x ↦
    mk_hasDerivAt ((((hasDerivAt_id' x).mul_const (n + 2)).sub (hd_const_rpow hn0 x)).sub_const 1)
      (fun _ ↦ by simp [ψ]) (by ring)
  rcases hcase with ⟨hn3, hβ1⟩ | ⟨rfl, hβ2⟩
  · have hlog_n : 5 / 4 < Real.log (n + 1) :=
      (show 5 / 4 < Real.log 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith).trans_le
        (Real.log_le_log (by norm_num) (by linarith))
    have hanti : StrictAntiOn ψ (Ici 1) :=
      strictAntiOn_of_hasDerivAt_neg (convex_Ici 1) (fun x _ ↦ hdψ x) fun x hx ↦ by
        rw [interior_Ici] at hx
        have hpow : n + 1 < (n + 1) ^ x := by
          nth_rw 1 [← Real.rpow_one (n + 1)]
          exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) hx
        nlinarith
    exact (show ψ 1 = 0 by dsimp [ψ]; rw [Real.rpow_one]; ring) ▸
      hanti (le_rfl : (1 : ℝ) ≤ 1) hβ1.le hβ1
  · have hlog3 : 5 / 8 < Real.log 3 := hlog2.trans_le (Real.log_le_log zero_lt_two (by norm_num))
    have hanti : StrictAntiOn ψ (Ici 2) :=
      strictAntiOn_of_hasDerivAt_neg (convex_Ici 2) (fun x _ ↦ hdψ x) fun x hx ↦ by
        rw [interior_Ici] at hx
        have hpow : (9 : ℝ) ≤ (2 + 1) ^ x := by
          rw [show (2 + 1 : ℝ) = 3 by norm_num, show (9 : ℝ) = 3 ^ (2 : ℝ) by norm_num]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hx.out.le
        norm_num at hpow ⊢; nlinarith
    exact (hanti.antitoneOn (le_rfl : (2 : ℝ) ≤ 2) hβ2 hβ2).trans_lt
      (show ψ 2 < 0 by dsimp [ψ]; norm_num)

private lemma m1H_nonpos_persistent_of_lt_one {n β : ℝ} (hn : 1 ≤ n) (hβ0 : 0 < β)
    (hβ1 : β < 1) {x y : ℝ} (hx1 : 1 < x) (hxy : x < y) (hHx : m1H n β x ≤ 0) :
    m1H n β y < 0 := by
  by_contra hHy; push Not at hHy
  obtain ⟨T, hyT, hHT⟩ := (exists_gt_of_tendsto_rpow_div
    ((tendsto_m1H_asymp n β).1 hβ0 hβ1) y).1 (by norm_num)
  exact (m1H_sign_excl (by linarith) hβ0 (m1K_atMostOne_of_lt_one hn hβ0 hβ1)
    hx1 hxy hyT).1 hHx hHy hHT
private lemma m1H_nonneg_persistent_of_gt_one {d : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ1 : 1 < β)
    (hne : ¬ (d = 3 ∧ β = 3)) {x y : ℝ} (hx1 : 1 < x) (hxy : x < y)
    (hHx : 0 ≤ m1H ((d : ℝ) - 2) β x) : 0 < m1H ((d : ℝ) - 2) β y := by
  let n : ℝ := (d : ℝ) - 2; have hβ0 : 0 < β := by linarith
  rcases eq_or_lt_of_le hd with rfl | hd4
  · rw [show ((3 : ℕ) : ℝ) - 2 = 1 by norm_num] at hHx ⊢
    have hβ3 : β ≠ 3 := fun h3 ↦ hne ⟨rfl, h3⟩
    have hk_uniq := m1K_one_atMostOne_of_ne_three hβ1 hβ3
    obtain ⟨h1_0, hd1⟩ := hasDerivAt_m1H_one (n := 1) (β := β) le_rfl
    have hslope_id : β * (1 + 2) - (1 + 1) ^ β - 1 = -m1K 1 β 1 := by
      rw [m1K_one_one_props.1 β]; norm_num; ring
    rcases lt_or_gt_of_ne hβ3 with hβ_lt3 | hβ_gt3
    · by_contra hHy; push Not at hHy
      obtain ⟨t₀, ht₀_oo, hHt₀⟩ := exists_Ioo_neg_of_hasDerivAt_one (f := -m1H 1 β) hx1
        (by simp [h1_0]) hd1.neg (by linarith [m1K_one_one_props.2.1 β ⟨hβ1, hβ_lt3⟩])
      obtain ⟨T, hyT, hHT⟩ := (exists_gt_of_tendsto_rpow_div
        ((tendsto_m1H_asymp 1 β).2 hβ1) y).2 (by linarith)
      exact (m1H_sign_excl zero_le_one hβ0 hk_uniq ht₀_oo.1
        (ht₀_oo.2.trans hxy) hyT).2.1 (neg_lt_zero.1 hHt₀).le hHy hHT
    · exfalso
      obtain ⟨t₀, ht₀_oo, hHt₀⟩ := exists_Ioo_neg_of_hasDerivAt_one hx1 h1_0 hd1
        (by linarith [m1K_one_one_props.2.2 β hβ_gt3])
      obtain ⟨T, hxT, hHT⟩ := (exists_gt_of_tendsto_rpow_div
        ((tendsto_m1H_asymp 1 β).2 hβ1) x).1 (by linarith)
      exact (m1H_sign_excl zero_le_one hβ0 hk_uniq ht₀_oo.1 ht₀_oo.2 hxT).1 hHt₀.le hHx hHT
  · have hn2 : 2 ≤ n := by dsimp [n]; linarith [show (4 : ℝ) ≤ d from Nat.ofNat_le_cast.2 hd4]
    have hk_uniq := m1K_atMostOne_of_gt_one hn2 hβ1
    by_contra hHy; push Not at hHy
    by_cases hcase : (3 ≤ n ∧ 1 < β) ∨ (n = 2 ∧ 2 ≤ β)
    · obtain ⟨h1_0, hd1⟩ := hasDerivAt_m1H_one (n := n) (β := β) (by linarith)
      obtain ⟨t₀, ht₀_oo, hHt₀⟩ := exists_Ioo_neg_of_hasDerivAt_one hx1 h1_0 hd1
        (m1H_deriv_one_neg_of_ge_two hcase)
      exact (m1H_sign_excl (by linarith) hβ0 hk_uniq ht₀_oo.1 ht₀_oo.2 hxy).2.2 hHt₀ hHx hHy
    · have hd_eq4 : d = 4 := by_contra fun hne4 ↦ hcase (Or.inl ⟨by
        dsimp [n]; linarith [show (5 : ℝ) ≤ d from Nat.ofNat_le_cast.2 (by omega)], hβ1⟩)
      have hn_eq2 : n = 2 := by dsimp [n]; rw [hd_eq4]; norm_num
      have hβ_lt2 : β < 2 := by_contra fun hge2 ↦ hcase (Or.inr ⟨hn_eq2, not_lt.1 hge2⟩)
      obtain ⟨T, hyT, hHT⟩ := (exists_gt_of_tendsto_rpow_div
        ((tendsto_m1H_asymp n β).2 hβ1) y).2 (by rw [hn_eq2]; linarith)
      exact (m1H_sign_excl (by linarith) hβ0 hk_uniq hx1 hxy hyT).2.1 hHx hHy hHT
private lemma singleNegDerivFactor_pos {d : ℕ} (hd : 3 ≤ d) {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    0 < 2 * α * (((d : ℝ) - 2 + x) ^ 2 + ((d : ℝ) - 2) + x ^ 2) ^ (-α - 1) * ((d : ℝ) - 2) := by
  have hn1 : 1 ≤ (d : ℝ) - 2 := by linarith [show (3 : ℝ) ≤ (d : ℝ) from Nat.ofNat_le_cast.2 hd]
  exact mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) _)) (by linarith)
private lemma continuousOn_flatSingleNegBranch {d : ℕ} (hd : 3 ≤ d) (α a b : ℝ) (ha : 1 ≤ a) :
    ContinuousOn (flatSingleNegBranch d α) (Icc a b) := fun s hs ↦
  (hasDerivAt_flatSingleNegBranch hd α s (by linarith [hs.1])).continuousAt.continuousWithinAt

/-- Strict interior lower bound on `flatSingleNegBranch d α` over `(1, ∞)` for `3 ≤ d` and
`α ∈ (1/2, 1)`. -/
theorem flatSingleNegBranch_gt_min_of_gt_one {d : ℕ} {α t : ℝ} (hd : 3 ≤ d) (hα : 1 / 2 < α)
    (hα1 : α < 1) (ht : 1 < t) :
    min (2 ^ (1 - α)) (flatAsymBranch d α) < flatSingleNegBranch d α t := by
  have hn1 : 1 ≤ (d : ℝ) - 2 := by linarith [show (3 : ℝ) ≤ (d : ℝ) from Nat.ofNat_le_cast.2 hd]
  have hgt := min_limit_lt_of_forall_Ioo (tendsto_flatSingleNegBranch d (α := α) (by linarith))
    (fun a b ha hab ↦ ⟨continuousOn_flatSingleNegBranch hd α a b ha,
      (min_le_of_deriv_nonpos_persistent hab (continuousOn_flatSingleNegBranch hd α a b ha)
        fun x hx hdx y hy ↦ by
          rw [(hasDerivAt_flatSingleNegBranch hd α x (by linarith [hx.1])).deriv] at hdx
          rw [(hasDerivAt_flatSingleNegBranch hd α y (by linarith [hx.1, hy.1])).deriv]
          exact mul_neg_of_pos_of_neg (singleNegDerivFactor_pos hd (by linarith)
            (by linarith [hx.1, hy.1]))
            (m1H_nonpos_persistent_of_lt_one hn1 (by linarith) (by linarith) (ha.trans_lt hx.1)
              hy.1 (nonpos_of_mul_nonpos_right hdx
                (singleNegDerivFactor_pos hd (by linarith) (by linarith [hx.1]))))).2⟩) ht
  rwa [flatSingleNegBranch_one hd α] at hgt

/-- Lower bound on `flatSingleNegBranch d α` over `[1, ∞)` for `3 ≤ d` and `α ∈ (1/2, 1)`
(`\label{lemma:m1-min}`, first part). -/
theorem flatSingleNegBranch_ge_min {d : ℕ} {α t : ℝ} (hd : 3 ≤ d) (hα : 1 / 2 < α)
    (hα1 : α < 1) (ht : 1 ≤ t) :
    min (2 ^ (1 - α)) (flatAsymBranch d α) ≤ flatSingleNegBranch d α t := by
  rcases eq_or_lt_of_le ht with rfl | ht1
  · rw [flatSingleNegBranch_one hd α]; exact min_le_right _ _
  · exact (flatSingleNegBranch_gt_min_of_gt_one hd hα hα1 ht1).le

/-- Exact infimum of `flatSingleNegBranch d α` over `[1, ∞)` for `3 ≤ d` and `α ∈ (1/2, 1)`
(`\label{lemma:m1-min}`, first equality). -/
theorem csInf_flatSingleNegBranch_Ici {d : ℕ} {α : ℝ} (hd : 3 ≤ d) (hα : 1 / 2 < α)
    (hα1 : α < 1) :
    sInf (flatSingleNegBranch d α '' Ici 1) = min (2 ^ (1 - α)) (flatAsymBranch d α) := by
  have hlb : ∀ y ∈ flatSingleNegBranch d α '' Ici 1,
      min (2 ^ (1 - α)) (flatAsymBranch d α) ≤ y :=
    fun _ ⟨t, ht, h⟩ ↦ h ▸ flatSingleNegBranch_ge_min hd hα hα1 ht
  refine le_antisymm (le_min (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
    (csInf_le ⟨_, hlb⟩ ⟨1, le_rfl, flatSingleNegBranch_one hd α⟩))
    (le_csInf ⟨_, ⟨1, le_rfl, rfl⟩⟩ hlb)
  obtain ⟨T, hT_lt, hT1⟩ := (((tendsto_flatSingleNegBranch d (α := α) (by linarith)).eventually
    (gt_mem_nhds (lt_add_of_pos_right _ hε))).and (eventually_ge_atTop (1 : ℝ))).exists
  exact (csInf_le ⟨_, hlb⟩ ⟨T, hT1, rfl⟩).trans_lt hT_lt

/-- Equality characterization for `flatSingleNegBranch_ge_min` on `[1, ∞)`: equality holds iff
`t = 1` and `flatAsymBranch d α ≤ 2 ^ (1 - α)` (`2 ^ (1 - α)` is approached only as `t → ∞`). -/
theorem flatSingleNegBranch_eq_min_iff {d : ℕ} {α t : ℝ} (hd : 3 ≤ d) (hα : 1 / 2 < α)
    (hα1 : α < 1) (ht : 1 ≤ t) :
    flatSingleNegBranch d α t = min (2 ^ (1 - α)) (flatAsymBranch d α) ↔
      t = 1 ∧ flatAsymBranch d α ≤ 2 ^ (1 - α) := by
  refine ⟨fun heq ↦ ?_, fun ⟨ht1, hle⟩ ↦ by
    rw [ht1, flatSingleNegBranch_one hd α, min_eq_right hle]⟩
  rcases eq_or_lt_of_le ht with rfl | ht1
  · rw [flatSingleNegBranch_one hd α, eq_comm, min_eq_right_iff] at heq; exact ⟨rfl, heq⟩
  · exact absurd heq (flatSingleNegBranch_gt_min_of_gt_one hd hα hα1 ht1).ne'

/-- Strict interior upper bound on `flatSingleNegBranch d α` over `(1, ∞)` for `3 ≤ d`, `1 < α`,
and `(d, α) ≠ (3, 2)`. -/
theorem flatSingleNegBranch_lt_max_of_gt_one {d : ℕ} {α t : ℝ} (hd : 3 ≤ d) (hα1 : 1 < α)
    (hne : ¬ (d = 3 ∧ α = 2)) (ht : 1 < t) :
    flatSingleNegBranch d α t < max (2 ^ (1 - α)) (flatAsymBranch d α) := by
  have hne_β : ¬ (d = 3 ∧ 2 * α - 1 = 3) := fun ⟨hd3, hβ⟩ ↦ hne ⟨hd3, by linarith⟩
  have hlt := lt_max_limit_of_forall_Ioo (tendsto_flatSingleNegBranch d (α := α) (by linarith))
    (fun a b ha hab ↦ ⟨continuousOn_flatSingleNegBranch hd α a b ha,
      (le_max_of_deriv_nonneg_persistent hab (continuousOn_flatSingleNegBranch hd α a b ha)
        fun x hx hdx y hy ↦ by
          rw [(hasDerivAt_flatSingleNegBranch hd α x (by linarith [hx.1])).deriv] at hdx
          rw [(hasDerivAt_flatSingleNegBranch hd α y (by linarith [hx.1, hy.1])).deriv]
          exact mul_pos (singleNegDerivFactor_pos hd (by linarith) (by linarith [hx.1, hy.1]))
            (m1H_nonneg_persistent_of_gt_one hd (by linarith) hne_β (ha.trans_lt hx.1) hy.1
              (nonneg_of_mul_nonneg_right hdx
                (singleNegDerivFactor_pos hd (by linarith) (by linarith [hx.1]))))).2⟩) ht
  rwa [flatSingleNegBranch_one hd α] at hlt

/-- Upper bound on `flatSingleNegBranch d α` over `[1, ∞)` for `3 ≤ d` and `1 < α`
(`\label{lemma:m1-min}`, second part). -/
theorem flatSingleNegBranch_le_max {d : ℕ} {α t : ℝ} (hd : 3 ≤ d) (hα1 : 1 < α) (ht : 1 ≤ t) :
    flatSingleNegBranch d α t ≤ max (2 ^ (1 - α)) (flatAsymBranch d α) := by
  by_cases h32 : d = 3 ∧ α = 2
  · rcases h32 with ⟨rfl, rfl⟩
    rw [flatSingleNegBranch_three_two ht, show ((3 : ℕ) : ℝ) = 3 by norm_num,
      flatAsymBranch_three_two]; norm_num
  · rcases eq_or_lt_of_le ht with rfl | ht1
    · rw [flatSingleNegBranch_one hd α]; exact le_max_right _ _
    · exact (flatSingleNegBranch_lt_max_of_gt_one hd hα1 h32 ht1).le

/-- Exact supremum of `flatSingleNegBranch d α` over `[1, ∞)` for `3 ≤ d` and `1 < α`
(`\label{lemma:m1-min}`, second equality). -/
theorem csSup_flatSingleNegBranch_Ici {d : ℕ} {α : ℝ} (hd : 3 ≤ d) (hα1 : 1 < α) :
    sSup (flatSingleNegBranch d α '' Ici 1) = max (2 ^ (1 - α)) (flatAsymBranch d α) := by
  have hub : ∀ y ∈ flatSingleNegBranch d α '' Ici 1,
      y ≤ max (2 ^ (1 - α)) (flatAsymBranch d α) :=
    fun _ ⟨t, ht, h⟩ ↦ h ▸ flatSingleNegBranch_le_max hd hα1 ht
  refine le_antisymm (csSup_le ⟨_, ⟨1, le_rfl, rfl⟩⟩ hub)
    (max_le (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
      (le_csSup ⟨_, hub⟩ ⟨1, le_rfl, flatSingleNegBranch_one hd α⟩))
  obtain ⟨T, hT_gt, hT1⟩ := (((tendsto_flatSingleNegBranch d (α := α) (by linarith)).eventually
    (lt_mem_nhds (sub_lt_self _ hε))).and (eventually_ge_atTop (1 : ℝ))).exists
  linarith [le_csSup ⟨_, hub⟩ ⟨T, hT1, rfl⟩]

/-- Equality characterization for `flatSingleNegBranch_le_max` on `[1, ∞)` across both
`(d, α) = (3, 2)` and `(d, α) ≠ (3, 2)`. -/
theorem flatSingleNegBranch_eq_max_iff {d : ℕ} {α t : ℝ} (hd : 3 ≤ d) (hα1 : 1 < α)
    (ht : 1 ≤ t) :
    flatSingleNegBranch d α t = max (2 ^ (1 - α)) (flatAsymBranch d α) ↔
      (d = 3 ∧ α = 2) ∨ (t = 1 ∧ 2 ^ (1 - α) ≤ flatAsymBranch d α) := by
  by_cases h32 : d = 3 ∧ α = 2
  · rcases h32 with ⟨rfl, rfl⟩; simp only [true_and, true_or, iff_true]
    rw [flatSingleNegBranch_three_two ht, show ((3 : ℕ) : ℝ) = 3 by norm_num,
      flatAsymBranch_three_two]; norm_num
  · simp only [h32, false_or]
    refine ⟨fun heq ↦ ?_, fun ⟨ht1, hle⟩ ↦ by
      rw [ht1, flatSingleNegBranch_one hd α, max_eq_right hle]⟩
    rcases eq_or_lt_of_le ht with rfl | ht1
    · rw [flatSingleNegBranch_one hd α, eq_comm, max_eq_right_iff] at heq; exact ⟨rfl, heq⟩
    · exact absurd heq (flatSingleNegBranch_lt_max_of_gt_one hd hα1 h32 ht1).ne

end Papers.arxiv_2606_14698
end
end
