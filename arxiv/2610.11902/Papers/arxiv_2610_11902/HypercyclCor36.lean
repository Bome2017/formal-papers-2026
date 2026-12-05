module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "The differentiation and
   integration operator on weighted spaces of analytic functions in the weight sequence
   setting", arXiv:2610.11902, https://arxiv.org/abs/2610.11902. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.WeightedAnalytic.EntireSpace
public import PaperLib.Analysis.Complex.WeightedAnalytic.WeightSeq
public import PaperLib.Dynamics.LinearDynamics.Chaos.Hypercyclicity
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2610_11902.EntireGrowthEx
public import Papers.arxiv_2610_11902.WeightEssential

import Papers.arxiv_2610_11902.AssocFunTheory
import Papers.arxiv_2610_11902.EntireHypercycl
import Papers.arxiv_2610_11902.WeightBridgeMu
import Papers.arxiv_2610_11902.WeightSeqBasics

/-!
# Bonet's Corollary 36 and Theorem 39 in the Weight Sequence Setting (`arXiv:2610.11902`, §3.2)

Formalizes the second half of Section 3.2 (TeX lines 1220–1361) of Gerhard Schindl, *The
differentiation and integration operator on weighted spaces of analytic functions in the weight
sequence setting* (`arXiv:2610.11902`):
* The auxiliary function `sqrtExpNegFun` ($u(t) = t^{1/2} e^{-t}$), its failure to be an entire
  weight, its monotonicity on $[0, 1/2]$ and $[1/2, \infty)$, the explicit supremum sequence
  `halfShiftWeightSeq` ($N_p = (p + 1/2)^{p + 1/2} e^{-p - 1/2}$, `\eqref{Nauxdef}`,
  `\eqref{Nauxdef1}`), and its normalized entire weight counterpart `normSqrtExpNegWeight` ($u^n$,
  `\eqref{unvsuequ}`, `\eqref{MNuequ}`).
* The weight-sequence formulation of Bonet's Corollary 36: 5-way
  equivalence and non-hypercyclicity criterion in Part `(i)` (`hypercycl_cor36_part1_tfae`,
  `hypercycl_cor36_part1_not_hypercyclic`), and fixed-$\alpha$ bridges, 4-way equivalence, and
  $\alpha \ge 1$ hypercyclicity criterion in Part `(ii)` (`hypercycl_cor36_part2_fixed_alpha`,
  `hypercycl_cor36_part2_tfae`, `liminf_alphaWeightSeq_div_factorial_eq_zero`,
  `hypercycl_cor36_part2_hypercyclic`).
* Stirling lower-bound proof of non-hypercyclicity and threshold separation for `alphaWeightSeq`
  (`\label{hypercyclthmequrem1}`, `liminf_halfShiftWeightSeq_div_factorial_pos`,
  `exists_le_alphaWeightSeq_iff_seqPreceq_gevreyOne`, `alphaWeightSeq_threshold_separation`).
* Vanishing remark for $\omega_M$ (`\label{omegaMvanishingrem}`, `assocFun_pos_of_gt_quotSeq_one`)
  and the moderate-growth characterization of the `liminf > 0` variant of Bonet's Theorem 39
  quotient (`\label{Thm39Lemma}`, `thm39Quotient`, `thm39Quotient_eq_on_Ico`,
  `thm39_liminf_pos_iff_hasModerateGrowth`, `not_thm39_liminf_gt_one_of_not_hasModerateGrowth`).

## Source correspondence

* `\eqref{Nauxdef}`, `\eqref{Nauxdef1}`, `\eqref{unvsuequ}`, `\eqref{MNuequ}`:
  `sqrtExpNegFun`, `halfShiftWeightSeq`, `pow_mul_sqrtExpNegFun_le_halfShiftWeightSeq`,
  `iSup_pow_mul_sqrtExpNegFun_eq`, `assocWeightSeq_sqrtExpNegFun`,
  `isLogConvexSeq_halfShiftWeightSeq`, `normSqrtExpNegWeight`,
  `assocWeightSeq_eq_iSup_Ici_of_normalized`, `normSqrtExpNegWeight_two_sided_on_Ici`,
  `assocWeightSeq_normSqrtExpNeg_bounds`.
* `\label{hypercyclcor36}` (`\eqref{hypercyclcor36equ}`–`\eqref{hypercyclcor36equ8}`):
  `hypercycl_cor36_part1_tfae`, `hypercycl_cor36_part1_not_hypercyclic`,
  `witness_cor36_part1_not_hypercyclic`, `hypercycl_cor36_part2_fixed_alpha`,
  `hypercycl_cor36_part2_tfae`, `liminf_alphaWeightSeq_div_factorial_eq_zero`,
  `hypercycl_cor36_part2_hypercyclic`, `witness_cor36_part2_hypercyclic`.
* `\label{hypercyclthmequrem1}`: `liminf_halfShiftWeightSeq_div_factorial_pos`,
  `exists_le_alphaWeightSeq_iff_seqPreceq_gevreyOne`, `alphaWeightSeq_threshold_separation`.
* `\label{omegaMvanishingrem}`, `\label{Thm39Lemma}` (`\eqref{Thm39liminf}`,
  `\eqref{Thm39liminf0}`, `\eqref{Thm39Lemmaequ}`): `thm39Quotient`,
  `assocFun_pos_of_gt_quotSeq_one`, `thm39Quotient_eq_on_Ico`,
  `thm39_liminf_pos_iff_hasModerateGrowth`, `not_thm39_liminf_gt_one_of_not_hasModerateGrowth`,
  `witness_not_hasModerateGrowth_thm39`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_11902

open Complex.WeightedAnalytic Filter Finset Metric Set Topology

/-! ### Section 1: Auxiliary Function `u(t) = √t e^{-t}`, Sequence `N_p`, and Normalized `u^n` -/

/-- Auxiliary radial function `u(t) = √t * exp(-t)` from Bonet's Corollary 36 (TeX line 1220). -/
def sqrtExpNegFun (t : ℝ) : ℝ := Real.sqrt t * Real.exp (-t)

/-- Unfolding identity for `sqrtExpNegFun`. -/
lemma sqrtExpNegFun_def (t : ℝ) : sqrtExpNegFun t = Real.sqrt t * Real.exp (-t) := rfl

/-- Evaluation simp lemma for `sqrtExpNegFun`. -/
@[simp, grind =] lemma sqrtExpNegFun_apply (t : ℝ) :
    sqrtExpNegFun t = Real.sqrt t * Real.exp (-t) := rfl

private lemma sqrtExpNegFun_nonneg (t : ℝ) : 0 ≤ sqrtExpNegFun t :=
  mul_nonneg (Real.sqrt_nonneg t) (Real.exp_nonneg _)

private lemma sqrtExpNegFun_pos {t : ℝ} (ht : 0 < t) : 0 < sqrtExpNegFun t :=
  mul_pos (Real.sqrt_pos.mpr ht) (Real.exp_pos _)

private lemma sqrtExpNegFun_sq {t : ℝ} (ht : 0 ≤ t) :
    (sqrtExpNegFun t) ^ 2 = t * Real.exp (-2 * t) := by
  rw [sqrtExpNegFun_apply, mul_pow, Real.sq_sqrt ht, ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

/-- `sqrtExpNegFun` vanishes at `0`, is not antitone on `[0, ∞)`, and hence is not an entire
weight function (TeX line 1224). -/
theorem not_isEntireWeight_sqrtExpNegFun :
    sqrtExpNegFun 0 = 0 ∧ ¬ AntitoneOn sqrtExpNegFun (Set.Ici 0) ∧
      ¬ IsEntireWeight sqrtExpNegFun := by
  have h0 : sqrtExpNegFun 0 = 0 := by simp
  refine ⟨h0, fun hanti ↦ ?_, fun hw ↦ (hw.pos le_rfl).ne' h0⟩
  have h10 : sqrtExpNegFun 1 ≤ sqrtExpNegFun 0 :=
    hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_le_one
  exact (sqrtExpNegFun_pos zero_lt_one).not_ge (h0 ▸ h10)

/-- `sqrtExpNegFun` is monotone increasing on `[0, 1/2]`. -/
theorem monotoneOn_sqrtExpNegFun_Icc : MonotoneOn sqrtExpNegFun (Set.Icc 0 (1 / 2)) := by
  intro s hs t ht hst
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · simpa using sqrtExpNegFun_nonneg t
  · have ht0 : 0 < t := hs0.trans_le hst
    have hdiv_le : 2 * (t - s) ≤ (t - s) / t :=
      (le_div_iff₀ ht0).mpr (by nlinarith [ht.2])
    have hlog : Real.log (s / t) ≤ 2 * s - 2 * t := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hs0 ht0)
      have h2 : s / t - 1 = -((t - s) / t) := by field_simp [ht0.ne']; ring
      linarith
    have hexp : s / t ≤ Real.exp (2 * s - 2 * t) :=
      Real.exp_log (div_pos hs0 ht0) ▸ Real.exp_le_exp.mpr hlog
    have hsq : (sqrtExpNegFun s) ^ 2 ≤ (sqrtExpNegFun t) ^ 2 := by
      rw [sqrtExpNegFun_sq hs.1, sqrtExpNegFun_sq ht.1]
      have hmul := mul_le_mul_of_nonneg_right hexp (mul_nonneg ht0.le (Real.exp_nonneg (-2 * s)))
      have hL : s / t * (t * Real.exp (-2 * s)) = s * Real.exp (-2 * s) := by
        field_simp [ht0.ne']
      have hR : Real.exp (2 * s - 2 * t) * (t * Real.exp (-2 * s)) = t * Real.exp (-2 * t) := by
        calc Real.exp (2 * s - 2 * t) * (t * Real.exp (-2 * s))
            = t * (Real.exp (2 * s - 2 * t) * Real.exp (-2 * s)) := by ring
          _ = t * Real.exp (-2 * t) := by rw [← Real.exp_add]; congr 2; ring
      rwa [hL, hR] at hmul
    exact le_of_pow_le_pow_left₀ two_ne_zero (sqrtExpNegFun_nonneg t) hsq

/-- `sqrtExpNegFun` is antitone decreasing on `[1/2, ∞)`. -/
theorem antitoneOn_sqrtExpNegFun_Ici : AntitoneOn sqrtExpNegFun (Set.Ici (1 / 2)) := by
  intro s hs t ht hst
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hs
  have ht0 : 0 < t := hs0.trans_le hst
  have hdiv_le : (t - s) / s ≤ 2 * (t - s) :=
    (div_le_iff₀ hs0).mpr (by nlinarith [Set.mem_Ici.mp hs])
  have hlog : Real.log (t / s) ≤ 2 * t - 2 * s := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos ht0 hs0)
    have h2 : t / s - 1 = (t - s) / s := by field_simp [hs0.ne']
    linarith
  have hexp : t / s ≤ Real.exp (2 * t - 2 * s) :=
    Real.exp_log (div_pos ht0 hs0) ▸ Real.exp_le_exp.mpr hlog
  have hsq : (sqrtExpNegFun t) ^ 2 ≤ (sqrtExpNegFun s) ^ 2 := by
    rw [sqrtExpNegFun_sq ht0.le, sqrtExpNegFun_sq hs0.le]
    have hmul := mul_le_mul_of_nonneg_right hexp (mul_nonneg hs0.le (Real.exp_nonneg (-2 * t)))
    have hL : t / s * (s * Real.exp (-2 * t)) = t * Real.exp (-2 * t) := by
      field_simp [hs0.ne']
    have hR : Real.exp (2 * t - 2 * s) * (s * Real.exp (-2 * t)) = s * Real.exp (-2 * s) := by
      calc Real.exp (2 * t - 2 * s) * (s * Real.exp (-2 * t))
          = s * (Real.exp (2 * t - 2 * s) * Real.exp (-2 * t)) := by ring
        _ = s * Real.exp (-2 * s) := by rw [← Real.exp_add]; congr 2; ring
    rwa [hL, hR] at hmul
  exact le_of_pow_le_pow_left₀ two_ne_zero (sqrtExpNegFun_nonneg s) hsq

/-- Explicit auxiliary sequence `N_p = (p + 1/2)^{p + 1/2} * exp(-(p + 1/2))`
(`\eqref{Nauxdef}`, `\eqref{Nauxdef1}`). -/
def halfShiftWeightSeq (p : ℕ) : ℝ :=
  ((p : ℝ) + 1 / 2) ^ ((p : ℝ) + 1 / 2) * Real.exp (-((p : ℝ) + 1 / 2))

/-- Unfolding identity for `halfShiftWeightSeq`. -/
lemma halfShiftWeightSeq_def (p : ℕ) :
    halfShiftWeightSeq p =
      ((p : ℝ) + 1 / 2) ^ ((p : ℝ) + 1 / 2) * Real.exp (-((p : ℝ) + 1 / 2)) := rfl

/-- Evaluation simp lemma for `halfShiftWeightSeq`. -/
@[simp, grind =] lemma halfShiftWeightSeq_apply (p : ℕ) :
    halfShiftWeightSeq p =
      ((p : ℝ) + 1 / 2) ^ ((p : ℝ) + 1 / 2) * Real.exp (-((p : ℝ) + 1 / 2)) := rfl

private lemma halfShiftWeightSeq_pos (p : ℕ) : 0 < halfShiftWeightSeq p := by
  rw [halfShiftWeightSeq_apply]
  positivity

private lemma pow_mul_sqrtExpNegFun_eq_rpow (p : ℕ) {t : ℝ} (ht : 0 < t) :
    t ^ p * sqrtExpNegFun t = t ^ ((p : ℝ) + 1 / 2) * Real.exp (-t) := by
  rw [sqrtExpNegFun_apply, ← mul_assoc, ← Real.rpow_natCast t p, Real.sqrt_eq_rpow,
    ← Real.rpow_add ht]

/-- Attainment of `halfShiftWeightSeq p` at the critical point `t_p = p + 1/2`
(`\eqref{Nauxdef1}`). -/
theorem pow_mul_sqrtExpNegFun_at_crit (p : ℕ) :
    ((p : ℝ) + 1 / 2) ^ p * sqrtExpNegFun ((p : ℝ) + 1 / 2) = halfShiftWeightSeq p := by
  rw [pow_mul_sqrtExpNegFun_eq_rpow p (by positivity), halfShiftWeightSeq_apply]

/-- Pointwise bound `t ^ p * sqrtExpNegFun t ≤ halfShiftWeightSeq p` on `[0, ∞)`
(`\eqref{Nauxdef}`, `\eqref{Nauxdef1}`). -/
theorem pow_mul_sqrtExpNegFun_le_halfShiftWeightSeq (p : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    t ^ p * sqrtExpNegFun t ≤ halfShiftWeightSeq p := by
  rcases eq_or_lt_of_le ht with rfl | ht0
  · simp only [sqrtExpNegFun_apply, Real.sqrt_zero, zero_mul, mul_zero]
    exact (halfShiftWeightSeq_pos p).le
  · set s : ℝ := (p : ℝ) + 1 / 2
    have hs : 0 < s := by positivity
    have hts : 0 < t / s := div_pos ht0 hs
    have hlog : s * Real.log (t / s) ≤ t - s := by
      have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hts) hs.le
      have h2 : s * (t / s - 1) = t - s := by field_simp [hs.ne']
      exact h1.trans_eq h2
    have hrpow : (t / s) ^ s ≤ Real.exp (t - s) := by
      rw [Real.rpow_def_of_pos hts, mul_comm]
      exact Real.exp_le_exp.mpr hlog
    have hmul := mul_le_mul_of_nonneg_right hrpow
      (mul_nonneg (Real.rpow_nonneg hs.le s) (Real.exp_nonneg (-t)))
    have hL : (t / s) ^ s * (s ^ s * Real.exp (-t)) = t ^ p * sqrtExpNegFun t := by
      rw [pow_mul_sqrtExpNegFun_eq_rpow p ht0, ← mul_assoc, ← Real.mul_rpow hts.le hs.le,
        div_mul_cancel₀ t hs.ne']
    have hR : Real.exp (t - s) * (s ^ s * Real.exp (-t)) = halfShiftWeightSeq p := by
      calc Real.exp (t - s) * (s ^ s * Real.exp (-t))
          = s ^ s * (Real.exp (t - s) * Real.exp (-t)) := by ring
        _ = s ^ s * Real.exp (-s) := by rw [← Real.exp_add]; congr 2; ring
        _ = halfShiftWeightSeq p := rfl
    rwa [hL, hR] at hmul

/-- `\eqref{Nauxdef}` and TeX line 1230: for any `t₀ ∈ [0, 1/2]`, the supremum of
`t ^ p * sqrtExpNegFun t` over `t ≥ t₀` equals `halfShiftWeightSeq p`. -/
theorem iSup_pow_mul_sqrtExpNegFun_eq {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) (1 / 2)) (p : ℕ) :
    (⨆ t : Set.Ici t₀, (t : ℝ) ^ p * sqrtExpNegFun t) = halfShiftWeightSeq p := by
  have : Nonempty (Set.Ici t₀) := ⟨⟨t₀, le_rfl⟩⟩
  have hbdd : BddAbove (Set.range fun t : Set.Ici t₀ ↦ (t : ℝ) ^ p * sqrtExpNegFun t) :=
    ⟨halfShiftWeightSeq p, by
      rintro _ ⟨t, rfl⟩
      exact pow_mul_sqrtExpNegFun_le_halfShiftWeightSeq p (ht₀.1.trans t.2)⟩
  refine le_antisymm
    (ciSup_le fun t ↦ pow_mul_sqrtExpNegFun_le_halfShiftWeightSeq p (ht₀.1.trans t.2)) ?_
  have hcrit_mem : (p : ℝ) + 1 / 2 ∈ Set.Ici t₀ :=
    Set.mem_Ici.mpr (ht₀.2.trans (by linarith [Nat.cast_nonneg (α := ℝ) p]))
  exact (pow_mul_sqrtExpNegFun_at_crit p).symm.trans_le
    (le_ciSup hbdd ⟨(p : ℝ) + 1 / 2, hcrit_mem⟩)

/-- `\eqref{Nauxdef}`: `assocWeightSeq sqrtExpNegFun p = halfShiftWeightSeq p` for all `p : ℕ`. -/
theorem assocWeightSeq_sqrtExpNegFun (p : ℕ) :
    assocWeightSeq sqrtExpNegFun p = halfShiftWeightSeq p := by
  rw [assocWeightSeq_def]
  exact iSup_pow_mul_sqrtExpNegFun_eq ⟨le_rfl, by norm_num⟩ p

/-- `halfShiftWeightSeq` is logarithmically convex (TeX line 1238). -/
theorem isLogConvexSeq_halfShiftWeightSeq : IsLogConvexSeq halfShiftWeightSeq := by
  rw [isLogConvexSeq_iff]
  refine ⟨halfShiftWeightSeq_pos, fun p hp ↦ ?_⟩
  set t : ℝ := (p : ℝ) + 1 / 2
  have ht : 0 ≤ t := by positivity
  have hpow : (t ^ p) ^ 2 = t ^ (p - 1) * t ^ (p + 1) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  calc (halfShiftWeightSeq p) ^ 2
      = (t ^ p * sqrtExpNegFun t) ^ 2 := by rw [pow_mul_sqrtExpNegFun_at_crit]
    _ = (t ^ (p - 1) * sqrtExpNegFun t) * (t ^ (p + 1) * sqrtExpNegFun t) := by
        rw [mul_pow, hpow, sq]; ring
    _ ≤ halfShiftWeightSeq (p - 1) * halfShiftWeightSeq (p + 1) :=
        mul_le_mul (pow_mul_sqrtExpNegFun_le_halfShiftWeightSeq (p - 1) ht)
          (pow_mul_sqrtExpNegFun_le_halfShiftWeightSeq (p + 1) ht)
          (mul_nonneg (pow_nonneg ht _) (sqrtExpNegFun_nonneg t))
          (halfShiftWeightSeq_pos (p - 1)).le

/-- Explicit piecewise-affine normalized entire weight `u^n` coinciding with `sqrtExpNegFun` on
`[2, ∞)` (TeX lines 1231–1234). -/
def normSqrtExpNegWeight (t : ℝ) : ℝ :=
  if t ≤ 1 then 1
  else if t ≤ 2 then (2 - t) + (t - 1) * sqrtExpNegFun 2
  else sqrtExpNegFun t

/-- Unfolding identity for `normSqrtExpNegWeight`. -/
lemma normSqrtExpNegWeight_def (t : ℝ) :
    normSqrtExpNegWeight t =
      if t ≤ 1 then 1
      else if t ≤ 2 then (2 - t) + (t - 1) * sqrtExpNegFun 2
      else sqrtExpNegFun t := rfl

/-- `normSqrtExpNegWeight` coincides with `sqrtExpNegFun` for all `t ≥ 2`. -/
theorem normSqrtExpNegWeight_eq_of_ge_two {t : ℝ} (ht : 2 ≤ t) :
    normSqrtExpNegWeight t = sqrtExpNegFun t := by
  rw [normSqrtExpNegWeight_def]
  have hnot1 : ¬ t ≤ 1 := by linarith
  simp only [hnot1, ↓reduceIte]
  split_ifs with ht2
  · have heq : t = 2 := le_antisymm ht2 ht
    subst heq
    ring
  · rfl

private lemma sqrtExpNegFun_two_lt_one : sqrtExpNegFun 2 < 1 := by
  rw [sqrtExpNegFun_apply, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 2)]
  have hsq2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩
  have hexp2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  linarith

private lemma normSqrtExpNegWeight_eq_one_of_le_one {t : ℝ} (ht : t ≤ 1) :
    normSqrtExpNegWeight t = 1 := by
  rw [normSqrtExpNegWeight_def]
  simp [ht]

private lemma normSqrtExpNegWeight_eq_lin_on_Icc {t : ℝ} (ht : t ∈ Set.Icc (1 : ℝ) 2) :
    normSqrtExpNegWeight t = (2 - t) + (t - 1) * sqrtExpNegFun 2 := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht1
  · rw [normSqrtExpNegWeight_eq_one_of_le_one le_rfl]; ring
  · rw [normSqrtExpNegWeight_def]
    have hnot1 : ¬ t ≤ 1 := not_le.mpr ht1
    simp [hnot1, ht.2]

/-- `normSqrtExpNegWeight` is a normalized entire weight function (TeX line 1234). -/
theorem isNormalizedEntireWeight_normSqrtExpNegWeight :
    IsNormalizedEntireWeight normSqrtExpNegWeight := by
  have hu2_pos : 0 < sqrtExpNegFun 2 := sqrtExpNegFun_pos zero_lt_two
  have hu2_lt1 : sqrtExpNegFun 2 < 1 := sqrtExpNegFun_two_lt_one
  have hpos : ∀ t, 0 ≤ t → 0 < normSqrtExpNegWeight t := fun t _ ↦ by
    rcases le_or_gt t 1 with ht1 | ht1
    · rw [normSqrtExpNegWeight_eq_one_of_le_one ht1]; exact zero_lt_one
    · rcases le_or_gt t 2 with ht2 | ht2
      · rw [normSqrtExpNegWeight_eq_lin_on_Icc ⟨ht1.le, ht2⟩]
        nlinarith
      · rw [normSqrtExpNegWeight_eq_of_ge_two ht2.le]
        exact sqrtExpNegFun_pos (zero_lt_two.trans ht2)
  have hjoin : ∀ {a b : ℝ}, a ≤ b → Set.Ici a = Set.Icc a b ∪ Set.Ici b := fun {a b} hab ↦ by
    ext x; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc]
    exact ⟨fun hx ↦ (le_or_gt x b).imp (fun h ↦ ⟨hx, h⟩) le_of_lt,
      fun h ↦ h.elim And.left hab.trans⟩
  have hcont : ContinuousOn normSqrtExpNegWeight (Set.Ici 0) := by
    have hc1 : ContinuousOn normSqrtExpNegWeight (Set.Icc 0 1) :=
      (continuousOn_const (c := (1 : ℝ))).congr fun t ht ↦
        normSqrtExpNegWeight_eq_one_of_le_one ht.2
    have hc2 : ContinuousOn normSqrtExpNegWeight (Set.Icc 1 2) :=
      ((continuousOn_const.sub continuousOn_id).add
        ((continuousOn_id.sub continuousOn_const).mul continuousOn_const)).congr fun t ht ↦
          normSqrtExpNegWeight_eq_lin_on_Icc ht
    have hc3 : ContinuousOn normSqrtExpNegWeight (Set.Ici 2) :=
      (Real.continuous_sqrt.mul (Real.continuous_exp.comp continuous_neg)).continuousOn.congr
        fun t ht ↦ normSqrtExpNegWeight_eq_of_ge_two ht
    have hc23 : ContinuousOn normSqrtExpNegWeight (Set.Ici 1) := by
      rw [hjoin one_le_two]
      exact hc2.union_of_isClosed hc3 isClosed_Icc isClosed_Ici
    rw [hjoin zero_le_one]
    exact hc1.union_of_isClosed hc23 isClosed_Icc isClosed_Ici
  have hanti : AntitoneOn normSqrtExpNegWeight (Set.Ici 0) := by
    have hIcc : AntitoneOn normSqrtExpNegWeight (Set.Icc 1 2) := fun a ha b hb hab ↦ by
      rw [normSqrtExpNegWeight_eq_lin_on_Icc ha, normSqrtExpNegWeight_eq_lin_on_Icc hb]
      nlinarith
    intro a _ b _ hab
    rcases le_or_gt a 1 with ha1 | ha1
    · rw [normSqrtExpNegWeight_eq_one_of_le_one ha1]
      rcases le_or_gt b 1 with hb1 | hb1
      · rw [normSqrtExpNegWeight_eq_one_of_le_one hb1]
      · rcases le_or_gt b 2 with hb2 | hb2
        · rw [normSqrtExpNegWeight_eq_lin_on_Icc ⟨hb1.le, hb2⟩]; nlinarith
        · rw [normSqrtExpNegWeight_eq_of_ge_two hb2.le]
          exact (antitoneOn_sqrtExpNegFun_Ici (by norm_num : (1 / 2 : ℝ) ≤ 2)
            (by linarith : (1 / 2 : ℝ) ≤ b) hb2.le).trans hu2_lt1.le
    · rcases le_or_gt a 2 with ha2 | ha2
      · rcases le_or_gt b 2 with hb2 | hb2
        · exact hIcc ⟨ha1.le, ha2⟩ ⟨(ha1.trans_le hab).le, hb2⟩ hab
        · have h1 := hIcc ⟨ha1.le, ha2⟩ ⟨one_le_two, le_rfl⟩ ha2
          rw [normSqrtExpNegWeight_eq_of_ge_two le_rfl] at h1
          rw [normSqrtExpNegWeight_eq_of_ge_two hb2.le]
          exact (antitoneOn_sqrtExpNegFun_Ici (by norm_num : (1 / 2 : ℝ) ≤ 2)
            (by linarith : (1 / 2 : ℝ) ≤ b) hb2.le).trans h1
      · rw [normSqrtExpNegWeight_eq_of_ge_two ha2.le,
          normSqrtExpNegWeight_eq_of_ge_two (ha2.le.trans hab)]
        exact antitoneOn_sqrtExpNegFun_Ici (by linarith : (1 / 2 : ℝ) ≤ a)
          (by linarith : (1 / 2 : ℝ) ≤ b) hab
  have hrapid : ∀ k : ℕ, Tendsto (fun t : ℝ ↦ t ^ k * normSqrtExpNegWeight t) atTop (𝓝 0) :=
    fun k ↦ by
      have hexp :=
        (isLogConvexEntireWeight_expNegAlpha zero_lt_one).isEntireWeight.rapidlyDecreasing (k + 1)
      refine squeeze_zero'
        (eventually_atTop.mpr ⟨2, fun t ht ↦
          mul_nonneg (pow_nonneg (by linarith) k) (hpos t (by linarith)).le⟩)
        (eventually_atTop.mpr ⟨2, fun t ht ↦ ?_⟩) hexp
      rw [normSqrtExpNegWeight_eq_of_ge_two ht, sqrtExpNegFun_apply, expNegAlphaWeight_apply,
        neg_one_mul]
      have hsq_le : Real.sqrt t ≤ t := by
        have ht0 : 0 ≤ t := by linarith
        nlinarith [Real.sq_sqrt ht0, Real.sqrt_nonneg t]
      calc t ^ k * (Real.sqrt t * Real.exp (-t))
          ≤ t ^ k * (t * Real.exp (-t)) := by
            gcongr
        _ = t ^ (k + 1) * Real.exp (-t) := by rw [pow_succ]; ring
  exact (isNormalizedEntireWeight_iff _).mpr
    ⟨(isEntireWeight_iff _).mpr ⟨hpos, hcont, hanti, hrapid⟩,
      fun t ht ↦ normSqrtExpNegWeight_eq_one_of_le_one ht.2⟩

/-- The associated sequence `assocWeightSeq normSqrtExpNegWeight` belongs to `LC`
(TeX line 1238). -/
theorem isLCWeightSeq_assocWeightSeq_normSqrtExpNeg :
    IsLCWeightSeq (assocWeightSeq normSqrtExpNegWeight) :=
  isLCWeightSeq_assocWeightSeq isNormalizedEntireWeight_normSqrtExpNegWeight

/-- `\eqref{unvsuequ}`: for every `t₁ > 0`, `normSqrtExpNegWeight` and `sqrtExpNegFun` are
uniformly comparable up to a factor `A₂ ≥ 1` on `[t₁, ∞)`. -/
theorem normSqrtExpNegWeight_two_sided_on_Ici :
    ∀ t₁ > (0 : ℝ), ∃ A₂ ≥ (1 : ℝ), ∀ t ≥ t₁,
      A₂⁻¹ * sqrtExpNegFun t ≤ normSqrtExpNegWeight t ∧
        normSqrtExpNegWeight t ≤ A₂ * sqrtExpNegFun t := by
  intro t₁ ht₁
  have hnorm := isNormalizedEntireWeight_normSqrtExpNegWeight
  set R : ℝ := max t₁ 2
  have hu_cont : ContinuousOn sqrtExpNegFun (Set.Icc t₁ R) :=
    (Real.continuous_sqrt.mul (Real.continuous_exp.comp continuous_neg)).continuousOn
  have hun_cont : ContinuousOn normSqrtExpNegWeight (Set.Icc t₁ R) :=
    hnorm.isEntireWeight.continuousOn.mono fun t ht ↦ ht₁.le.trans ht.1
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc.image_of_continuousOn
    (hun_cont.div hu_cont fun t ht ↦ (sqrtExpNegFun_pos (ht₁.trans_le ht.1)).ne')).bddAbove
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc.image_of_continuousOn
    (hu_cont.div hun_cont fun t ht ↦ hnorm.isEntireWeight.ne_zero (ht₁.le.trans ht.1))).bddAbove
  set A₂ : ℝ := max (max M₁ M₂) 1
  have hA₂_ge : 1 ≤ A₂ := le_max_right _ 1
  have hA₂_pos : 0 < A₂ := zero_lt_one.trans_le hA₂_ge
  refine ⟨A₂, hA₂_ge, fun t ht ↦ ?_⟩
  have ht0 : 0 < t := ht₁.trans_le ht
  rcases le_or_gt t R with htR | htR
  · have h1 : normSqrtExpNegWeight t ≤ A₂ * sqrtExpNegFun t :=
      (div_le_iff₀ (sqrtExpNegFun_pos ht0)).mp
        ((hM₁ ⟨t, ⟨ht, htR⟩, rfl⟩).trans ((le_max_left M₁ M₂).trans (le_max_left _ 1)))
    have h2 : sqrtExpNegFun t ≤ A₂ * normSqrtExpNegWeight t :=
      (div_le_iff₀ (hnorm.isEntireWeight.pos ht0.le)).mp
        ((hM₂ ⟨t, ⟨ht, htR⟩, rfl⟩).trans ((le_max_right M₁ M₂).trans (le_max_left _ 1)))
    exact ⟨(inv_mul_le_iff₀ hA₂_pos).mpr h2, h1⟩
  · have ht2 : 2 ≤ t := (le_max_right t₁ 2).trans htR.le
    rw [normSqrtExpNegWeight_eq_of_ge_two ht2]
    exact ⟨(inv_mul_le_iff₀ hA₂_pos).mpr
        (le_mul_of_one_le_left (sqrtExpNegFun_nonneg t) hA₂_ge),
      le_mul_of_one_le_left (sqrtExpNegFun_nonneg t) hA₂_ge⟩

/-- For a normalized entire weight `v` and any `t₂ ∈ [0, 1]`, the supremum defining
`assocWeightSeq v p` may be restricted to `t ≥ t₂` (TeX line 1234). -/
theorem assocWeightSeq_eq_iSup_Ici_of_normalized {v : ℝ → ℝ} (hv : IsNormalizedEntireWeight v)
    {t₂ : ℝ} (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1) (p : ℕ) :
    assocWeightSeq v p = ⨆ t : Set.Ici t₂, (t : ℝ) ^ p * v t := by
  have : Nonempty (Set.Ici t₂) := ⟨⟨t₂, le_rfl⟩⟩
  have hbdd : BddAbove (Set.range fun t : Set.Ici t₂ ↦ (t : ℝ) ^ p * v t) :=
    ⟨assocWeightSeq v p, by
      rintro _ ⟨t, rfl⟩
      exact le_assocWeightSeq hv.isEntireWeight p (ht₂.1.trans t.2)⟩
  refine le_antisymm (assocWeightSeq_le v p fun t ht ↦ ?_)
    (ciSup_le fun t ↦ le_assocWeightSeq hv.isEntireWeight p (ht₂.1.trans t.2))
  rcases le_or_gt t₂ t with hge | hlt
  · exact le_ciSup hbdd ⟨t, hge⟩
  · have ht1 : t ≤ 1 := hlt.le.trans ht₂.2
    have hle1 : t ^ p * v t ≤ (1 : ℝ) ^ p * v 1 := by
      rw [hv.eq_one ⟨ht, ht1⟩, hv.eq_one ⟨zero_le_one, le_rfl⟩, one_pow, mul_one, mul_one]
      exact pow_le_one₀ ht ht1
    exact hle1.trans (le_ciSup hbdd ⟨1, ht₂.2⟩)

/-- `\eqref{MNuequ}`: uniform two-sided constant-factor comparison between `halfShiftWeightSeq`
and `assocWeightSeq normSqrtExpNegWeight`. -/
theorem assocWeightSeq_normSqrtExpNeg_bounds :
    ∃ A₂ ≥ (1 : ℝ), ∀ p : ℕ,
      A₂⁻¹ * halfShiftWeightSeq p ≤ assocWeightSeq normSqrtExpNegWeight p ∧
        assocWeightSeq normSqrtExpNegWeight p ≤ A₂ * halfShiftWeightSeq p := by
  have hnorm := isNormalizedEntireWeight_normSqrtExpNegWeight
  obtain ⟨A₂, hA₂, hbd⟩ := normSqrtExpNegWeight_two_sided_on_Ici (1 / 4) (by norm_num)
  have hA₂_pos : 0 < A₂ := zero_lt_one.trans_le hA₂
  refine ⟨A₂, hA₂, fun p ↦ ⟨?_, ?_⟩⟩
  · set t_p : ℝ := (p : ℝ) + 1 / 2
    have htp_ge : (1 / 4 : ℝ) ≤ t_p := by
      dsimp [t_p]
      linarith [Nat.cast_nonneg (α := ℝ) p]
    have htp0 : 0 ≤ t_p := by linarith
    calc A₂⁻¹ * halfShiftWeightSeq p
        = t_p ^ p * (A₂⁻¹ * sqrtExpNegFun t_p) := by
          rw [← pow_mul_sqrtExpNegFun_at_crit p]; ring
      _ ≤ t_p ^ p * normSqrtExpNegWeight t_p :=
          mul_le_mul_of_nonneg_left (hbd t_p htp_ge).1 (pow_nonneg htp0 p)
      _ ≤ assocWeightSeq normSqrtExpNegWeight p :=
          le_assocWeightSeq hnorm.isEntireWeight p htp0
  · refine assocWeightSeq_le normSqrtExpNegWeight p fun t ht ↦ ?_
    rcases le_or_gt (1 / 4 : ℝ) t with ht4 | ht4
    · calc t ^ p * normSqrtExpNegWeight t
          ≤ t ^ p * (A₂ * sqrtExpNegFun t) :=
            mul_le_mul_of_nonneg_left (hbd t ht4).2 (pow_nonneg ht p)
        _ = A₂ * (t ^ p * sqrtExpNegFun t) := by ring
        _ ≤ A₂ * halfShiftWeightSeq p :=
            mul_le_mul_of_nonneg_left (pow_mul_sqrtExpNegFun_le_halfShiftWeightSeq p ht) hA₂_pos.le
    · have ht1 : t ≤ 1 := by linarith
      calc t ^ p * normSqrtExpNegWeight t
          = t ^ p := by rw [normSqrtExpNegWeight_eq_one_of_le_one ht1, mul_one]
        _ ≤ 1 := pow_le_one₀ ht ht1
        _ = (1 : ℝ) ^ p * normSqrtExpNegWeight 1 := by
            rw [one_pow, normSqrtExpNegWeight_eq_one_of_le_one le_rfl, mul_one]
        _ ≤ A₂ * ((1 : ℝ) ^ p * sqrtExpNegFun 1) := by
            simpa using (hbd 1 (by norm_num)).2
        _ ≤ A₂ * halfShiftWeightSeq p :=
            mul_le_mul_of_nonneg_left
              (pow_mul_sqrtExpNegFun_le_halfShiftWeightSeq p zero_le_one) hA₂_pos.le

/-! ### Section 2: Stirling Lower Bound for `N_p / p!` (`\label{hypercyclthmequrem1}`, Part 1) -/

/-- `\label{hypercyclthmequrem1}` (first part, TeX lines 1314–1316): the Stirling lower minorant
`(√p / √e) * (p^p / (e^p * p!))` converges to `1 / √(2 * π * e)`, bounds `N_p / p!` from below
for all `p ≥ 1`, and forces `liminf_{p → ∞} N_p / p! ≥ 1 / √(2 * π * e) > 0`. -/
theorem liminf_halfShiftWeightSeq_div_factorial_pos :
    Tendsto (fun p : ℕ ↦
      Real.sqrt (p : ℝ) / Real.sqrt (Real.exp 1) *
        ((p : ℝ) ^ p / (Real.exp p * (p.factorial : ℝ))))
      atTop (𝓝 (1 / Real.sqrt (2 * Real.pi * Real.exp 1))) ∧
    (∀ p ≥ (1 : ℕ),
      Real.sqrt (p : ℝ) / Real.sqrt (Real.exp 1) *
        ((p : ℝ) ^ p / (Real.exp p * (p.factorial : ℝ))) ≤
        halfShiftWeightSeq p / (p.factorial : ℝ)) ∧
    ((1 / Real.sqrt (2 * Real.pi * Real.exp 1) : ℝ) : EReal) ≤
      Filter.liminf
        (fun p : ℕ ↦ ((halfShiftWeightSeq p / (p.factorial : ℝ) : ℝ) : EReal)) atTop ∧
    (0 : EReal) <
      Filter.liminf
        (fun p : ℕ ↦ ((halfShiftWeightSeq p / (p.factorial : ℝ) : ℝ) : EReal)) atTop ∧
    Filter.liminf
      (fun p : ℕ ↦ ((halfShiftWeightSeq p / (p.factorial : ℝ) : ℝ) : EReal)) atTop ≠ 0 := by
  let a : ℕ → ℝ := fun p ↦
    Real.sqrt (p : ℝ) / Real.sqrt (Real.exp 1) *
      ((p : ℝ) ^ p / (Real.exp p * (p.factorial : ℝ)))
  let c : ℝ := 1 / Real.sqrt (2 * Real.pi * Real.exp 1)
  have htend : Tendsto a atTop (𝓝 c) := by
    have hmul := tendsto_sqrt_mul_pow_self_div_exp_mul_factorial.const_mul
      ((Real.sqrt (Real.exp 1))⁻¹)
    have hlim_eq : (Real.sqrt (Real.exp 1))⁻¹ * (1 / Real.sqrt (2 * Real.pi)) = c := by
      dsimp only [c]
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      ring
    rw [hlim_eq] at hmul
    refine hmul.congr fun p ↦ ?_
    dsimp only [a]
    ring
  have hexp_half : Real.exp (-(1 / 2 : ℝ)) = (Real.sqrt (Real.exp 1))⁻¹ := by
    have hsq : (Real.exp (-(1 / 2 : ℝ))) ^ 2 = ((Real.sqrt (Real.exp 1))⁻¹) ^ 2 := by
      rw [inv_pow, Real.sq_sqrt (Real.exp_nonneg 1), ← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1
      norm_num
    exact le_antisymm
      (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq.le)
      (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq.ge)
  have hlow : ∀ p ≥ (1 : ℕ), a p ≤ halfShiftWeightSeq p / (p.factorial : ℝ) := fun p _ ↦ by
    rw [← pow_mul_sqrtExpNegFun_at_crit p, sqrtExpNegFun_apply]
    have hsq_le : Real.sqrt (p : ℝ) ≤ Real.sqrt ((p : ℝ) + 1 / 2) :=
      Real.sqrt_le_sqrt (by linarith)
    have hpow_le : (p : ℝ) ^ p ≤ ((p : ℝ) + 1 / 2) ^ p :=
      pow_le_pow_left₀ (Nat.cast_nonneg p) (by linarith) p
    have hexp_split : Real.exp (-((p : ℝ) + 1 / 2)) =
        Real.exp (-(p : ℝ)) * (Real.sqrt (Real.exp 1))⁻¹ := by
      rw [neg_add, Real.exp_add, hexp_half]
    rw [hexp_split, Real.exp_neg]
    dsimp only [a]
    have hnum : Real.sqrt (p : ℝ) * (p : ℝ) ^ p ≤
        Real.sqrt ((p : ℝ) + 1 / 2) * ((p : ℝ) + 1 / 2) ^ p :=
      mul_le_mul hsq_le hpow_le (pow_nonneg (Nat.cast_nonneg p) p) (Real.sqrt_nonneg _)
    have hden_nn : 0 ≤ (Real.sqrt (Real.exp 1))⁻¹ * (Real.exp (p : ℝ))⁻¹ / (p.factorial : ℝ) := by
      positivity
    calc Real.sqrt (p : ℝ) / Real.sqrt (Real.exp 1) *
            ((p : ℝ) ^ p / (Real.exp (p : ℝ) * (p.factorial : ℝ)))
        = (Real.sqrt (p : ℝ) * (p : ℝ) ^ p) *
            ((Real.sqrt (Real.exp 1))⁻¹ * (Real.exp (p : ℝ))⁻¹ / (p.factorial : ℝ)) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
          ring
      _ ≤ (Real.sqrt ((p : ℝ) + 1 / 2) * ((p : ℝ) + 1 / 2) ^ p) *
            ((Real.sqrt (Real.exp 1))⁻¹ * (Real.exp (p : ℝ))⁻¹ / (p.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right hnum hden_nn
      _ = ((p : ℝ) + 1 / 2) ^ p *
            (Real.sqrt ((p : ℝ) + 1 / 2) *
              ((Real.exp (p : ℝ))⁻¹ * (Real.sqrt (Real.exp 1))⁻¹)) / (p.factorial : ℝ) := by
          ring
  have hle_lim : ((c : ℝ) : EReal) ≤
      Filter.liminf
        (fun p : ℕ ↦ ((halfShiftWeightSeq p / (p.factorial : ℝ) : ℝ) : EReal)) atTop := by
    by_contra hlt
    push Not at hlt
    obtain ⟨r, hLr, hrc⟩ := EReal.exists_between_coe_real hlt
    obtain ⟨K, hK⟩ := eventually_atTop.mp
      (htend.eventually (Ioi_mem_nhds (EReal.coe_lt_coe_iff.mp hrc)))
    have hge : ((r : ℝ) : EReal) ≤
        Filter.liminf
          (fun p : ℕ ↦ ((halfShiftWeightSeq p / (p.factorial : ℝ) : ℝ) : EReal)) atTop :=
      Filter.le_liminf_of_le (h := eventually_atTop.mpr ⟨max K 1, fun p hp ↦
        EReal.coe_le_coe ((hK p ((le_max_left K 1).trans hp)).le.trans
          (hlow p ((le_max_right K 1).trans hp)))⟩)
    exact hLr.not_ge hge
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hpos_lim : (0 : EReal) <
      Filter.liminf
        (fun p : ℕ ↦ ((halfShiftWeightSeq p / (p.factorial : ℝ) : ℝ) : EReal)) atTop :=
    lt_of_lt_of_le (EReal.coe_pos.mpr hc_pos) hle_lim
  exact ⟨htend, hlow, hle_lim, hpos_lim, hpos_lim.ne'⟩

/-! ### Section 3: Theorem `\label{hypercyclcor36}` (Bonet's Corollary 36 for `v_M`) -/

/-- `\label{hypercyclcor36}` Part `(i)` (`\eqref{hypercyclcor36equ}`–`\eqref{hypercyclcor36equ4}`):
5-way equivalence of the weight and sequence lower bounds for a log-convex weight sequence `M`. -/
theorem hypercycl_cor36_part1_tfae {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M) :
    [ ∃ A > (0 : ℝ), ∀ t > (0 : ℝ), (seqWeight M t)⁻¹ ≤ A / sqrtExpNegFun t,
      ∀ t₀ > (0 : ℝ), ∃ A > (0 : ℝ), ∀ t ≥ t₀, (seqWeight M t)⁻¹ ≤ A / sqrtExpNegFun t,
      ∀ t₀ > (0 : ℝ), ∃ A > (0 : ℝ), ∀ t ≥ t₀,
        (seqWeight M t)⁻¹ ≤ A / normSqrtExpNegWeight t,
      ∃ A > (0 : ℝ), ∀ p : ℕ, halfShiftWeightSeq p ≤ A * M p,
      ∃ A > (0 : ℝ), ∀ p : ℕ, assocWeightSeq normSqrtExpNegWeight p ≤ A * M p ].TFAE := by
  have hnorm := isNormalizedEntireWeight_normSqrtExpNegWeight
  have hLC := isLCWeightSeq_assocWeightSeq_normSqrtExpNeg
  have h12 : (∃ A > (0 : ℝ), ∀ t > (0 : ℝ), (seqWeight M t)⁻¹ ≤ A / sqrtExpNegFun t) →
      (∀ t₀ > (0 : ℝ), ∃ A > (0 : ℝ), ∀ t ≥ t₀, (seqWeight M t)⁻¹ ≤ A / sqrtExpNegFun t) := by
    rintro ⟨A, hA, h⟩ t₀ ht₀
    exact ⟨A, hA, fun t ht ↦ h t (ht₀.trans_le ht)⟩
  have h21 : (∀ t₀ > (0 : ℝ), ∃ A > (0 : ℝ), ∀ t ≥ t₀, (seqWeight M t)⁻¹ ≤ A / sqrtExpNegFun t) →
      (∃ A > (0 : ℝ), ∀ t > (0 : ℝ), (seqWeight M t)⁻¹ ≤ A / sqrtExpNegFun t) := by
    intro h
    set t₀ : ℝ := min (quotSeq M 1) (1 / 2)
    have ht₀_pos : 0 < t₀ := lt_min (hM.quotSeq_pos 1) (by norm_num)
    obtain ⟨A, hA, hbd⟩ := h t₀ ht₀_pos
    refine ⟨A, hA, fun t ht ↦ ?_⟩
    rcases le_or_gt t₀ t with ht_ge | ht_lt
    · exact hbd t ht_ge
    · have ht_q1 : t ≤ quotSeq M 1 := ht_lt.le.trans (min_le_left _ _)
      have ht0_q1 : t₀ ≤ quotSeq M 1 := min_le_left _ _
      have hv_t : (seqWeight M t)⁻¹ = 1 := by
        rw [seqWeight_apply, hM.assocFun_eq_zero_of_le_quotOne ht_q1, neg_zero, Real.exp_zero,
          inv_one]
      have hv_t0 : (seqWeight M t₀)⁻¹ = 1 := by
        rw [seqWeight_apply, hM.assocFun_eq_zero_of_le_quotOne ht0_q1, neg_zero, Real.exp_zero,
          inv_one]
      have h1_le : 1 ≤ A / sqrtExpNegFun t₀ := hv_t0 ▸ hbd t₀ le_rfl
      have hmono : sqrtExpNegFun t ≤ sqrtExpNegFun t₀ :=
        monotoneOn_sqrtExpNegFun_Icc ⟨ht.le, ht_lt.le.trans (min_le_right _ _)⟩
          ⟨ht₀_pos.le, min_le_right _ _⟩ ht_lt.le
      rw [hv_t]
      exact h1_le.trans (div_le_div_of_nonneg_left hA.le (sqrtExpNegFun_pos ht) hmono)
  have h23 : (∀ t₀ > (0 : ℝ), ∃ A > (0 : ℝ), ∀ t ≥ t₀, (seqWeight M t)⁻¹ ≤ A / sqrtExpNegFun t) ↔
      (∀ t₀ > (0 : ℝ), ∃ A > (0 : ℝ), ∀ t ≥ t₀,
        (seqWeight M t)⁻¹ ≤ A / normSqrtExpNegWeight t) := by
    constructor
    · intro h t₀ ht₀
      obtain ⟨A, hA, hbd⟩ := h t₀ ht₀
      obtain ⟨A₂, hA₂, htw⟩ := normSqrtExpNegWeight_two_sided_on_Ici t₀ ht₀
      have hA₂_pos : 0 < A₂ := zero_lt_one.trans_le hA₂
      refine ⟨A * A₂, mul_pos hA hA₂_pos, fun t ht ↦ ?_⟩
      have ht_pos : 0 < t := ht₀.trans_le ht
      calc (seqWeight M t)⁻¹
          ≤ A / sqrtExpNegFun t := hbd t ht
        _ = (A * A₂) / (A₂ * sqrtExpNegFun t) := by field_simp [hA₂_pos.ne']
        _ ≤ (A * A₂) / normSqrtExpNegWeight t :=
            div_le_div_of_nonneg_left (mul_nonneg hA.le hA₂_pos.le)
              (hnorm.isEntireWeight.pos ht_pos.le) (htw t ht).2
    · intro h t₀ ht₀
      obtain ⟨A, hA, hbd⟩ := h t₀ ht₀
      obtain ⟨A₂, hA₂, htw⟩ := normSqrtExpNegWeight_two_sided_on_Ici t₀ ht₀
      have hA₂_pos : 0 < A₂ := zero_lt_one.trans_le hA₂
      refine ⟨A * A₂, mul_pos hA hA₂_pos, fun t ht ↦ ?_⟩
      have ht_pos : 0 < t := ht₀.trans_le ht
      have hle : sqrtExpNegFun t ≤ A₂ * normSqrtExpNegWeight t :=
        (inv_mul_le_iff₀ hA₂_pos).mp (htw t ht).1
      calc (seqWeight M t)⁻¹
          ≤ A / normSqrtExpNegWeight t := hbd t ht
        _ = (A * A₂) / (A₂ * normSqrtExpNegWeight t) := by field_simp [hA₂_pos.ne']
        _ ≤ (A * A₂) / sqrtExpNegFun t :=
            div_le_div_of_nonneg_left (mul_nonneg hA.le hA₂_pos.le) (sqrtExpNegFun_pos ht_pos) hle
  have h45 : (∃ A > (0 : ℝ), ∀ p : ℕ, halfShiftWeightSeq p ≤ A * M p) ↔
      (∃ A > (0 : ℝ), ∀ p : ℕ, assocWeightSeq normSqrtExpNegWeight p ≤ A * M p) := by
    obtain ⟨A₂, hA₂, hMN⟩ := assocWeightSeq_normSqrtExpNeg_bounds
    have hA₂_pos : 0 < A₂ := zero_lt_one.trans_le hA₂
    constructor
    · rintro ⟨A, hA, hbd⟩
      refine ⟨A₂ * A, mul_pos hA₂_pos hA, fun p ↦ ?_⟩
      calc assocWeightSeq normSqrtExpNegWeight p
          ≤ A₂ * halfShiftWeightSeq p := (hMN p).2
        _ ≤ A₂ * (A * M p) := mul_le_mul_of_nonneg_left (hbd p) hA₂_pos.le
        _ = (A₂ * A) * M p := by ring
    · rintro ⟨A, hA, hbd⟩
      refine ⟨A₂ * A, mul_pos hA₂_pos hA, fun p ↦ ?_⟩
      have hle : halfShiftWeightSeq p ≤ A₂ * assocWeightSeq normSqrtExpNegWeight p :=
        (inv_mul_le_iff₀ hA₂_pos).mp (hMN p).1
      calc halfShiftWeightSeq p
          ≤ A₂ * assocWeightSeq normSqrtExpNegWeight p := hle
        _ ≤ A₂ * (A * M p) := mul_le_mul_of_nonneg_left (hbd p) hA₂_pos.le
        _ = (A₂ * A) * M p := by ring
  have h35 : (∀ t₀ > (0 : ℝ), ∃ A > (0 : ℝ), ∀ t ≥ t₀,
        (seqWeight M t)⁻¹ ≤ A / normSqrtExpNegWeight t) →
      (∃ A > (0 : ℝ), ∀ p : ℕ, assocWeightSeq normSqrtExpNegWeight p ≤ A * M p) := by
    intro h
    obtain ⟨A, hA, hbd⟩ := h 1 zero_lt_one
    have hle_all : ∀ t : ℝ, 0 ≤ t → normSqrtExpNegWeight t ≤ A * seqWeight M t := fun t ht ↦ by
      rcases le_or_gt t 1 with ht1 | ht1
      · have h1 := hbd 1 le_rfl
        rw [normSqrtExpNegWeight_eq_one_of_le_one le_rfl, div_one,
          inv_le_iff_one_le_mul₀ (seqWeight_pos M 1)] at h1
        rw [normSqrtExpNegWeight_eq_one_of_le_one ht1]
        exact h1.trans (mul_le_mul_of_nonneg_left
          (hM.isWeightSeq.antitoneOn_seqWeight ht zero_le_one ht1) hA.le)
      · have hge := hbd t ht1.le
        have hv_pos := seqWeight_pos M t
        have hu_pos := hnorm.isEntireWeight.pos ht
        rw [le_div_iff₀ hu_pos] at hge
        have hmul := mul_le_mul_of_nonneg_left hge hv_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hv_pos.ne', one_mul, mul_comm] at hmul
    refine ⟨A, hA, fun p ↦ ?_⟩
    rw [← assocWeightSeq_seqWeight hM p]
    exact assocWeightSeq_mono_of_weightPreceq (isEntireWeight_seqWeight hM.isWeightSeq) hA.le
      hle_all p
  have h53 : (∃ A > (0 : ℝ), ∀ p : ℕ, assocWeightSeq normSqrtExpNegWeight p ≤ A * M p) →
      (∀ t₀ > (0 : ℝ), ∃ A > (0 : ℝ), ∀ t ≥ t₀,
        (seqWeight M t)⁻¹ ≤ A / normSqrtExpNegWeight t) := by
    rintro ⟨A, hA, hbd⟩
    have hpre : WeightPreceq (seqWeight M)
        (seqWeight (assocWeightSeq normSqrtExpNegWeight)) :=
      (weightPreceq_seqWeight_iff hM hLC.isLogConvexWeightSeq).mpr ⟨max A 1, le_max_right A 1,
        fun p ↦ (hbd p).trans (mul_le_mul_of_nonneg_right (le_max_left A 1) (hM.pos p).le)⟩
    obtain ⟨C, hC, hC_le⟩ := (weightPreceq_iff _ _).mp hpre
    have hC_pos : 0 < C := zero_lt_one.trans_le hC
    intro t₀ ht₀
    refine ⟨C, hC_pos, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := (ht₀.trans_le ht).le
    have hu_le : normSqrtExpNegWeight t ≤ C * seqWeight M t :=
      (le_seqWeight_assocWeightSeq hnorm.isEntireWeight
        (normSqrtExpNegWeight_eq_one_of_le_one zero_le_one) ht0).trans (hC_le t ht0)
    rw [le_div_iff₀ (hnorm.isEntireWeight.pos ht0)]
    have hmul := mul_le_mul_of_nonneg_left hu_le (inv_nonneg.mpr (seqWeight_pos M t).le)
    rwa [mul_left_comm, inv_mul_cancel₀ (seqWeight_pos M t).ne', mul_one] at hmul
  tfae_have 1 → 2 := h12
  tfae_have 2 → 1 := h21
  tfae_have 2 ↔ 3 := h23
  tfae_have 3 → 5 := h35
  tfae_have 5 → 3 := h53
  tfae_have 4 ↔ 5 := h45
  tfae_finish

/-- `\label{hypercyclcor36}` Part `(i)`, `(a) ⇒ (f)`: if `(seqWeight M t)⁻¹ ≤ A / sqrtExpNegFun t`
for all `t > 0` (hence under any of the 5 equivalent conditions in `hypercycl_cor36_part1_tfae`),
the continuous differentiation operator `D` on $H^0_{v_M}(\mathbb{C})$ is not hypercyclic. -/
theorem hypercycl_cor36_part1_not_hypercyclic {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M)
    (D : WeightedEntireZero (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq) →L[ℂ]
      WeightedEntireZero (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq))
    (hD : ∀ f z, D f z = deriv f z)
    (h : ∃ A > (0 : ℝ), ∀ t > (0 : ℝ), (seqWeight M t)⁻¹ ≤ A / sqrtExpNegFun t) :
    ¬ Dynamics.IsHypercyclic D := by
  obtain ⟨A, hA, hNM⟩ := ((hypercycl_cor36_part1_tfae hM).out 1 4).mp h
  intro hHc
  have hlim_M :
      Filter.liminf (fun p : ℕ ↦ ((M p / (p.factorial : ℝ) : ℝ) : EReal)) atTop = 0 :=
    ((hypercyclic_diff_seqWeight_tfae hM D hD).out 1 3).mp hHc
  have hfreq_M := (liminf_nonneg_eq_zero_iff fun p ↦
    div_nonneg (hM.pos p).le (Nat.cast_nonneg _)).mp hlim_M
  have hlim_N :
      Filter.liminf
        (fun p : ℕ ↦ ((halfShiftWeightSeq p / (p.factorial : ℝ) : ℝ) : EReal)) atTop = 0 := by
    refine (liminf_nonneg_eq_zero_iff fun p ↦
      div_nonneg (halfShiftWeightSeq_pos p).le (Nat.cast_nonneg _)).mpr fun ε hε K ↦ ?_
    obtain ⟨p, hpK, hlt⟩ := hfreq_M (ε / A) (div_pos hε hA) K
    refine ⟨p, hpK, ?_⟩
    have hle : halfShiftWeightSeq p / (p.factorial : ℝ) ≤ A * (M p / (p.factorial : ℝ)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hNM p) (Nat.cast_nonneg _)
    exact hle.trans_lt (by simpa [mul_div_cancel₀ _ hA.ne'] using mul_lt_mul_of_pos_left hlt hA)
  exact liminf_halfShiftWeightSeq_div_factorial_pos.2.2.2.2 hlim_N

/-- `\label{hypercyclcor36}` Part `(ii)` at fixed parameter `α > 0` (TeX lines 1300–1303):
parameter-preserving equivalences `(a)_α ↔ (b)_α` and `(c)_α ↔ (d)_α`, parameter-preserving
implication `(b)_α → (d)_α`, and halving implication `(d)_α → (a)_{α/2}`. -/
theorem hypercycl_cor36_part2_fixed_alpha {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M)
    {α : ℝ} (hα : 0 < α) :
    ((∃ B > (0 : ℝ), ∀ t ≥ (0 : ℝ), seqWeight M t ≤ B * expNegAlphaWeight α t) ↔
      (∃ B > (0 : ℝ), ∀ t ≥ (0 : ℝ), seqWeight M t ≤ B * normExpNegAlphaWeight α hα t)) ∧
    ((∃ B > (0 : ℝ), ∀ p : ℕ, M p ≤ B * alphaWeightSeq α p) ↔
      (∃ B > (0 : ℝ), ∀ p : ℕ, M p ≤ B * assocWeightSeq (normExpNegAlphaWeight α hα) p)) ∧
    ((∃ B > (0 : ℝ), ∀ t ≥ (0 : ℝ), seqWeight M t ≤ B * normExpNegAlphaWeight α hα t) →
      (∃ B > (0 : ℝ), ∀ p : ℕ, M p ≤ B * assocWeightSeq (normExpNegAlphaWeight α hα) p)) ∧
    ((∃ B > (0 : ℝ), ∀ p : ℕ, M p ≤ B * assocWeightSeq (normExpNegAlphaWeight α hα) p) →
      (∃ B > (0 : ℝ), ∀ t ≥ (0 : ℝ), seqWeight M t ≤ B * expNegAlphaWeight (α / 2) t)) := by
  obtain ⟨hu_norm, hu_lc, _, ⟨A₁, hA₁, htw⟩, ⟨A₂, hA₂, hseq⟩, hMu_lc, _⟩ :=
    normExpNegAlphaWeight_spec hα
  have hA₁_pos : 0 < A₁ := zero_lt_one.trans_le hA₁
  have hA₂_pos : 0 < A₂ := zero_lt_one.trans_le hA₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨B, hB, hle⟩
      refine ⟨B * A₁, mul_pos hB hA₁_pos, fun t ht ↦ ?_⟩
      have he_le : expNegAlphaWeight α t ≤ A₁ * normExpNegAlphaWeight α hα t :=
        (inv_mul_le_iff₀ hA₁_pos).mp (htw t ht).1
      calc seqWeight M t
          ≤ B * expNegAlphaWeight α t := hle t ht
        _ ≤ B * (A₁ * normExpNegAlphaWeight α hα t) := mul_le_mul_of_nonneg_left he_le hB.le
        _ = (B * A₁) * normExpNegAlphaWeight α hα t := by ring
    · rintro ⟨B, hB, hle⟩
      refine ⟨B * A₁, mul_pos hB hA₁_pos, fun t ht ↦ ?_⟩
      calc seqWeight M t
          ≤ B * normExpNegAlphaWeight α hα t := hle t ht
        _ ≤ B * (A₁ * expNegAlphaWeight α t) := mul_le_mul_of_nonneg_left (htw t ht).2 hB.le
        _ = (B * A₁) * expNegAlphaWeight α t := by ring
  · constructor
    · rintro ⟨B, hB, hle⟩
      refine ⟨B * A₂, mul_pos hB hA₂_pos, fun p ↦ ?_⟩
      have ha_le : alphaWeightSeq α p ≤ A₂ * assocWeightSeq (normExpNegAlphaWeight α hα) p :=
        (inv_mul_le_iff₀ hA₂_pos).mp (hseq p).1
      calc M p ≤ B * alphaWeightSeq α p := hle p
        _ ≤ B * (A₂ * assocWeightSeq (normExpNegAlphaWeight α hα) p) :=
            mul_le_mul_of_nonneg_left ha_le hB.le
        _ = (B * A₂) * assocWeightSeq (normExpNegAlphaWeight α hα) p := by ring
    · rintro ⟨B, hB, hle⟩
      refine ⟨B * A₂, mul_pos hB hA₂_pos, fun p ↦ ?_⟩
      calc M p ≤ B * assocWeightSeq (normExpNegAlphaWeight α hα) p := hle p
        _ ≤ B * (A₂ * alphaWeightSeq α p) := mul_le_mul_of_nonneg_left (hseq p).2 hB.le
        _ = (B * A₂) * alphaWeightSeq α p := by ring
  · rintro ⟨B, hB, hle⟩
    refine ⟨B, hB, fun p ↦ ?_⟩
    rw [← assocWeightSeq_seqWeight hM p]
    exact assocWeightSeq_mono_of_weightPreceq hu_norm.isEntireWeight hB.le hle p
  · rintro ⟨B, hB, hle⟩
    have hpre : WeightPreceq (seqWeight (assocWeightSeq (normExpNegAlphaWeight α hα)))
        (seqWeight M) :=
      (weightPreceq_seqWeight_iff hMu_lc.isLogConvexWeightSeq hM).mpr ⟨max B 1, le_max_right B 1,
        fun p ↦ (hle p).trans (mul_le_mul_of_nonneg_right (le_max_left B 1)
          (hMu_lc.isWeightSeq.pos p).le)⟩
    obtain ⟨C, hC, hC_le⟩ := (weightPreceq_iff _ _).mp hpre
    obtain ⟨A, hA, hsq⟩ := seqWeight_assocWeightSeq_sq_le hu_norm hu_lc
    have hC_pos : 0 < C := zero_lt_one.trans_le hC
    have hA_pos : 0 < A := zero_lt_one.trans_le hA
    refine ⟨C * Real.sqrt (A * A₁), by positivity, fun t ht ↦ ?_⟩
    have hv_sq : (seqWeight (assocWeightSeq (normExpNegAlphaWeight α hα)) t) ^ 2 ≤
        (A * A₁) * (expNegAlphaWeight (α / 2) t) ^ 2 := by
      have h1 : (seqWeight (assocWeightSeq (normExpNegAlphaWeight α hα)) t) ^ 2 ≤
          A * normExpNegAlphaWeight α hα t :=
        (inv_mul_le_iff₀ hA_pos).mp (hsq t ht).1
      have h2 := (htw t ht).2
      have hexp_sq : expNegAlphaWeight α t = (expNegAlphaWeight (α / 2) t) ^ 2 := by
        rw [expNegAlphaWeight_apply, expNegAlphaWeight_apply, ← Real.exp_nat_mul]
        congr 1; push_cast; ring
      calc (seqWeight (assocWeightSeq (normExpNegAlphaWeight α hα)) t) ^ 2
          ≤ A * normExpNegAlphaWeight α hα t := h1
        _ ≤ A * (A₁ * expNegAlphaWeight α t) := mul_le_mul_of_nonneg_left h2 hA_pos.le
        _ = (A * A₁) * (expNegAlphaWeight (α / 2) t) ^ 2 := by rw [hexp_sq]; ring
    have hv_sqrt : seqWeight (assocWeightSeq (normExpNegAlphaWeight α hα)) t ≤
        Real.sqrt (A * A₁) * expNegAlphaWeight (α / 2) t := by
      have hsr := Real.sqrt_le_sqrt hv_sq
      rwa [Real.sqrt_sq (seqWeight_pos _ t).le, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by rw [expNegAlphaWeight_apply]; exact Real.exp_nonneg _)] at hsr
    calc seqWeight M t
        ≤ C * seqWeight (assocWeightSeq (normExpNegAlphaWeight α hα)) t := hC_le t ht
      _ ≤ C * (Real.sqrt (A * A₁) * expNegAlphaWeight (α / 2) t) :=
          mul_le_mul_of_nonneg_left hv_sqrt hC_pos.le
      _ = (C * Real.sqrt (A * A₁)) * expNegAlphaWeight (α / 2) t := by ring

/-- `\label{hypercyclcor36}` Part `(ii)`
(`\eqref{hypercyclcor36equ5}`–`\eqref{hypercyclcor36equ8}`): 4-way equivalence of the exponential
upper bounds on `seqWeight M` and Gevrey-1 sequence upper bounds on `M`. -/
theorem hypercycl_cor36_part2_tfae {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M) :
    [ ∃ B > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t ≥ (0 : ℝ), seqWeight M t ≤ B * expNegAlphaWeight α t,
      ∃ B > (0 : ℝ), ∃ (α : ℝ) (hα : 0 < α), ∀ t ≥ (0 : ℝ),
        seqWeight M t ≤ B * normExpNegAlphaWeight α hα t,
      ∃ B > (0 : ℝ), ∃ α > (0 : ℝ), ∀ p : ℕ, M p ≤ B * alphaWeightSeq α p,
      ∃ B > (0 : ℝ), ∃ (α : ℝ) (hα : 0 < α), ∀ p : ℕ,
        M p ≤ B * assocWeightSeq (normExpNegAlphaWeight α hα) p ].TFAE := by
  have h12 : (∃ B > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t ≥ (0 : ℝ),
        seqWeight M t ≤ B * expNegAlphaWeight α t) ↔
      (∃ B > (0 : ℝ), ∃ (α : ℝ) (hα : 0 < α), ∀ t ≥ (0 : ℝ),
        seqWeight M t ≤ B * normExpNegAlphaWeight α hα t) := by
    constructor
    · rintro ⟨B, hB, α, hα, hbd⟩
      obtain ⟨B', hB', hbd'⟩ := (hypercycl_cor36_part2_fixed_alpha hM hα).1.mp ⟨B, hB, hbd⟩
      exact ⟨B', hB', α, hα, hbd'⟩
    · rintro ⟨B, hB, α, hα, hbd⟩
      obtain ⟨B', hB', hbd'⟩ := (hypercycl_cor36_part2_fixed_alpha hM hα).1.mpr ⟨B, hB, hbd⟩
      exact ⟨B', hB', α, hα, hbd'⟩
  have h34 : (∃ B > (0 : ℝ), ∃ α > (0 : ℝ), ∀ p : ℕ, M p ≤ B * alphaWeightSeq α p) ↔
      (∃ B > (0 : ℝ), ∃ (α : ℝ) (hα : 0 < α), ∀ p : ℕ,
        M p ≤ B * assocWeightSeq (normExpNegAlphaWeight α hα) p) := by
    constructor
    · rintro ⟨B, hB, α, hα, hbd⟩
      obtain ⟨B', hB', hbd'⟩ := (hypercycl_cor36_part2_fixed_alpha hM hα).2.1.mp ⟨B, hB, hbd⟩
      exact ⟨B', hB', α, hα, hbd'⟩
    · rintro ⟨B, hB, α, hα, hbd⟩
      obtain ⟨B', hB', hbd'⟩ := (hypercycl_cor36_part2_fixed_alpha hM hα).2.1.mpr ⟨B, hB, hbd⟩
      exact ⟨B', hB', α, hα, hbd'⟩
  have h24 : (∃ B > (0 : ℝ), ∃ (α : ℝ) (hα : 0 < α), ∀ t ≥ (0 : ℝ),
        seqWeight M t ≤ B * normExpNegAlphaWeight α hα t) →
      (∃ B > (0 : ℝ), ∃ (α : ℝ) (hα : 0 < α), ∀ p : ℕ,
        M p ≤ B * assocWeightSeq (normExpNegAlphaWeight α hα) p) := by
    rintro ⟨B, hB, α, hα, hbd⟩
    obtain ⟨B', hB', hbd'⟩ := (hypercycl_cor36_part2_fixed_alpha hM hα).2.2.1 ⟨B, hB, hbd⟩
    exact ⟨B', hB', α, hα, hbd'⟩
  have h41 : (∃ B > (0 : ℝ), ∃ (α : ℝ) (hα : 0 < α), ∀ p : ℕ,
        M p ≤ B * assocWeightSeq (normExpNegAlphaWeight α hα) p) →
      (∃ B > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t ≥ (0 : ℝ),
        seqWeight M t ≤ B * expNegAlphaWeight α t) := by
    rintro ⟨B, hB, α, hα, hbd⟩
    obtain ⟨B', hB', hbd'⟩ := (hypercycl_cor36_part2_fixed_alpha hM hα).2.2.2 ⟨B, hB, hbd⟩
    exact ⟨B', hB', α / 2, half_pos hα, hbd'⟩
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 → 4 := h24
  tfae_have 4 → 1 := h41
  tfae_have 3 ↔ 4 := h34
  tfae_finish

/-- For any `α ≥ 1`, `alphaWeightSeq α p / p! → 0` and in particular
`liminf_{p → ∞} alphaWeightSeq α p / p! = 0` (TeX lines 1304–1308). -/
theorem liminf_alphaWeightSeq_div_factorial_eq_zero {α : ℝ} (hα : 1 ≤ α) :
    Tendsto (fun p : ℕ ↦ alphaWeightSeq α p / (p.factorial : ℝ)) atTop (𝓝 0) ∧
      Filter.liminf (fun p : ℕ ↦
        ((alphaWeightSeq α p / (p.factorial : ℝ) : ℝ) : EReal)) atTop = 0 := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα
  have ha_nn : ∀ p : ℕ, 0 ≤ alphaWeightSeq α p / (p.factorial : ℝ) := fun p ↦
    div_nonneg ((isLogConvexWeightSeq_alphaWeightSeq hα0).pos p).le (Nat.cast_nonneg _)
  have htend : Tendsto (fun p : ℕ ↦ alphaWeightSeq α p / (p.factorial : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero ha_nn (fun p ↦ ?_) tendsto_pow_self_div_exp_mul_factorial
    have hpow_le : α⁻¹ ^ p ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hα0.le) (inv_le_one_of_one_le₀ hα)
    have hexp_p : (Real.exp 1) ^ p = Real.exp p := by rw [← Real.exp_nat_mul, mul_one]
    calc alphaWeightSeq α p / (p.factorial : ℝ)
        = ((p : ℝ) ^ p / (Real.exp p * (p.factorial : ℝ))) * α⁻¹ ^ p := by
          rw [alphaWeightSeq_apply, mul_inv, mul_pow, inv_pow, hexp_p]
          ring
      _ ≤ ((p : ℝ) ^ p / (Real.exp p * (p.factorial : ℝ))) * 1 :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (p : ℝ) ^ p / (Real.exp p * (p.factorial : ℝ)) := mul_one _
  refine ⟨htend, (liminf_nonneg_eq_zero_iff ha_nn).mpr fun ε hε N ↦ ?_⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds hε))
  exact ⟨max K N, le_max_right K N, hK (max K N) (le_max_left K N)⟩

/-- `\label{hypercyclcor36}` Part `(ii)`, `(a)/(b)/(c)/(d) ⇒ (e)` for `α ≥ 1`: if any of the four
conditions `(a)`–`(d)` in `\eqref{hypercyclcor36equ5}`–`\eqref{hypercyclcor36equ8}` holds with
parameter `α ≥ 1`, then the continuous differentiation operator `D` on $H^0_{v_M}(\mathbb{C})$ is
hypercyclic. -/
theorem hypercycl_cor36_part2_hypercyclic {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M)
    (D : WeightedEntireZero (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq) →L[ℂ]
      WeightedEntireZero (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq))
    (hD : ∀ f z, D f z = deriv f z)
    (h : (∃ B > (0 : ℝ), ∃ α ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ),
            seqWeight M t ≤ B * expNegAlphaWeight α t) ∨
         (∃ B > (0 : ℝ), ∃ (α : ℝ) (hα : 0 < α), 1 ≤ α ∧ ∀ t ≥ (0 : ℝ),
            seqWeight M t ≤ B * normExpNegAlphaWeight α hα t) ∨
         (∃ B > (0 : ℝ), ∃ α ≥ (1 : ℝ), ∀ p : ℕ,
            M p ≤ B * alphaWeightSeq α p) ∨
         (∃ B > (0 : ℝ), ∃ (α : ℝ) (hα : 0 < α), 1 ≤ α ∧ ∀ p : ℕ,
            M p ≤ B * assocWeightSeq (normExpNegAlphaWeight α hα) p)) :
    Dynamics.IsHypercyclic D := by
  have hc_only : ∃ B > (0 : ℝ), ∃ α ≥ (1 : ℝ), ∀ p : ℕ, M p ≤ B * alphaWeightSeq α p := by
    rcases h with ⟨B, hB, α, hα1, hbd⟩ | ⟨B, hB, α, hα0, hα1, hbd⟩ | hc |
        ⟨B, hB, α, hα0, hα1, hbd⟩
    · have hα0 : 0 < α := zero_lt_one.trans_le hα1
      have hfix := hypercycl_cor36_part2_fixed_alpha hM hα0
      obtain ⟨B₁, hB₁, hbd₁⟩ := hfix.1.mp ⟨B, hB, hbd⟩
      obtain ⟨B₂, hB₂, hbd₂⟩ := hfix.2.2.1 ⟨B₁, hB₁, hbd₁⟩
      obtain ⟨B₃, hB₃, hbd₃⟩ := hfix.2.1.mpr ⟨B₂, hB₂, hbd₂⟩
      exact ⟨B₃, hB₃, α, hα1, hbd₃⟩
    · have hfix := hypercycl_cor36_part2_fixed_alpha hM hα0
      obtain ⟨B₂, hB₂, hbd₂⟩ := hfix.2.2.1 ⟨B, hB, hbd⟩
      obtain ⟨B₃, hB₃, hbd₃⟩ := hfix.2.1.mpr ⟨B₂, hB₂, hbd₂⟩
      exact ⟨B₃, hB₃, α, hα1, hbd₃⟩
    · exact hc
    · obtain ⟨B₃, hB₃, hbd₃⟩ :=
        (hypercycl_cor36_part2_fixed_alpha hM hα0).2.1.mpr ⟨B, hB, hbd⟩
      exact ⟨B₃, hB₃, α, hα1, hbd₃⟩
  obtain ⟨B, hB, α, hα1, hbd⟩ := hc_only
  have ha_nn : ∀ p : ℕ, 0 ≤ M p / (p.factorial : ℝ) := fun p ↦
    div_nonneg (hM.pos p).le (Nat.cast_nonneg _)
  have htend : Tendsto (fun p : ℕ ↦ M p / (p.factorial : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun p : ℕ ↦ B * (alphaWeightSeq α p / (p.factorial : ℝ))) ha_nn
      (fun p ↦ ?_)
      (mul_zero B ▸ (liminf_alphaWeightSeq_div_factorial_eq_zero hα1).1.const_mul B)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hbd p) (Nat.cast_nonneg _)
  have hlim : Filter.liminf (fun p : ℕ ↦ ((M p / (p.factorial : ℝ) : ℝ) : EReal)) atTop = 0 := by
    refine (liminf_nonneg_eq_zero_iff ha_nn).mpr fun ε hε N ↦ ?_
    obtain ⟨K, hK⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds hε))
    exact ⟨max K N, le_max_right K N, hK (max K N) (le_max_left K N)⟩
  exact ((hypercyclic_diff_seqWeight_tfae hM D hD).out 1 3).mpr hlim

/-- Concrete non-vacuity witness for `\label{hypercyclcor36}` Part `(i)`: on
`M = assocWeightSeq normSqrtExpNegWeight`, differentiation `D` is continuous on
$H^0_{v_M}(\mathbb{C})$, condition `(a)` holds, and `D` is not hypercyclic. -/
theorem witness_cor36_part1_not_hypercyclic :
    let M := assocWeightSeq normSqrtExpNegWeight
    have hM : IsLogConvexWeightSeq M :=
      isLCWeightSeq_assocWeightSeq_normSqrtExpNeg.isLogConvexWeightSeq
    (∃ A > (0 : ℝ), ∀ t > (0 : ℝ), (seqWeight M t)⁻¹ ≤ A / sqrtExpNegFun t) ∧
    ∃ D : WeightedEntireZero (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq) →L[ℂ]
        WeightedEntireZero (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq),
      (∀ f z, D f z = deriv f z) ∧ ¬ Dynamics.IsHypercyclic D := by
  let M := assocWeightSeq normSqrtExpNegWeight
  have hM : IsLogConvexWeightSeq M :=
    isLCWeightSeq_assocWeightSeq_normSqrtExpNeg.isLogConvexWeightSeq
  have hnorm := isNormalizedEntireWeight_normSqrtExpNegWeight
  have ha_le2 : ∀ t ≥ (2 : ℝ), assocFun M t ≤ t := fun t ht ↦ by
    have hsq1 : (1 : ℝ) ≤ Real.sqrt t := by
      simpa using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ t)
    have h1 : Real.exp (-t) ≤ normSqrtExpNegWeight t := by
      rw [normSqrtExpNegWeight_eq_of_ge_two ht, sqrtExpNegFun_apply]
      exact le_mul_of_one_le_left (Real.exp_nonneg _) hsq1
    have h2 : Real.exp (-t) ≤ seqWeight M t :=
      h1.trans (le_seqWeight_assocWeightSeq hnorm.isEntireWeight
        (normSqrtExpNegWeight_eq_one_of_le_one zero_le_one) (by linarith))
    rw [seqWeight_apply, Real.exp_le_exp] at h2
    linarith
  have hO : ∃ C ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ), omegaOfWeight (seqWeight M) t ≤ C * t + C := by
    refine ⟨2, by norm_num, fun t ht ↦ ?_⟩
    rw [omegaOfWeight_apply, neg_log_seqWeight]
    rcases le_or_gt 2 t with ht2 | ht2
    · linarith [ha_le2 t ht2]
    · have hle2 : assocFun M t ≤ assocFun M 2 :=
        hM.isWeightSeq.monotoneOn_assocFun ht zero_le_two ht2.le
      linarith [ha_le2 2 le_rfl]
  obtain ⟨D, hD⟩ :=
    (isContinuousEntireDiff_of_omega_bigO (isLogConvexEntireWeight_seqWeight hM.isWeightSeq) hO).2
  have he : ∃ A > (0 : ℝ), ∀ p : ℕ, assocWeightSeq normSqrtExpNegWeight p ≤ A * M p :=
    ⟨1, zero_lt_one, fun p ↦ by simp [M]⟩
  have ha := ((hypercycl_cor36_part1_tfae hM).out 5 1).mp he
  exact ⟨ha, D, hD, hypercycl_cor36_part1_not_hypercyclic hM D hD ha⟩

/-- Concrete non-vacuity witness for `\label{hypercyclcor36}` Part `(ii)` at the sharp threshold
`α = 1`: on `M = alphaWeightSeq 1`, differentiation `D` is continuous and hypercyclic on
$H^0_{v_M}(\mathbb{C})$. -/
theorem witness_cor36_part2_hypercyclic :
    let M := alphaWeightSeq 1
    have hM : IsLogConvexWeightSeq M := isLogConvexWeightSeq_alphaWeightSeq zero_lt_one
    (∃ B > (0 : ℝ), ∃ α ≥ (1 : ℝ), ∀ p : ℕ, M p ≤ B * alphaWeightSeq α p) ∧
    ∃ D : WeightedEntireZero (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq) →L[ℂ]
        WeightedEntireZero (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq),
      (∀ f z, D f z = deriv f z) ∧ Dynamics.IsHypercyclic D := by
  let M := alphaWeightSeq 1
  have hM : IsLogConvexWeightSeq M := isLogConvexWeightSeq_alphaWeightSeq zero_lt_one
  have heq_M : assocWeightSeq (expNegAlphaWeight 1) = M :=
    funext (assocWeightSeq_expNegAlpha zero_lt_one)
  have hO : ∃ C ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ), omegaOfWeight (seqWeight M) t ≤ C * t + C := by
    refine ⟨1, le_rfl, fun t ht ↦ ?_⟩
    rw [omegaOfWeight_apply, neg_log_seqWeight]
    have hv : expNegAlphaWeight 1 t ≤ seqWeight M t := by
      rw [← heq_M]
      exact le_seqWeight_assocWeightSeq
        (isLogConvexEntireWeight_expNegAlpha zero_lt_one).isEntireWeight
        (by simp [expNegAlphaWeight_apply]) ht
    rw [expNegAlphaWeight_apply, neg_one_mul, seqWeight_apply, Real.exp_le_exp] at hv
    linarith
  obtain ⟨D, hD⟩ :=
    (isContinuousEntireDiff_of_omega_bigO (isLogConvexEntireWeight_seqWeight hM.isWeightSeq) hO).2
  have hc : ∃ B > (0 : ℝ), ∃ α ≥ (1 : ℝ), ∀ p : ℕ, M p ≤ B * alphaWeightSeq α p :=
    ⟨1, zero_lt_one, 1, le_rfl, fun p ↦ by simp [M]⟩
  exact ⟨hc, D, hD, hypercycl_cor36_part2_hypercyclic hM D hD (Or.inr (Or.inr (Or.inl hc)))⟩

/-! ### Section 4: Gevrey-1 Dominance and Parameter Threshold -/

/-- `\label{hypercyclthmequrem1}` (second part, TeX line 1318): condition
`\eqref{hypercyclcor36equ7}` holds for some `B > 0` and `α > 0` if and only if `M ⪯ G¹`
(`SeqPreceq M (gevreySeq 1)`). -/
theorem exists_le_alphaWeightSeq_iff_seqPreceq_gevreyOne {M : ℕ → ℝ}
    (hM : IsLogConvexWeightSeq M) :
    (∃ B > (0 : ℝ), ∃ α > (0 : ℝ), ∀ p : ℕ, M p ≤ B * alphaWeightSeq α p) ↔
      SeqPreceq M (gevreySeq 1) := by
  have hG1 := isLCWeightSeq_gevreyOne.isLogConvexWeightSeq
  rw [seqPreceq_iff_pow_le hM.pos hG1.pos hM.zero_eq hG1.zero_eq]
  constructor
  · rintro ⟨B, hB, α, hα, hbd⟩
    set h : ℝ := max B 1 * max α⁻¹ 1
    have hh1 : 1 ≤ h := one_le_mul_of_one_le_of_one_le (le_max_right B 1) (le_max_right α⁻¹ 1)
    refine ⟨h, hh1, fun p ↦ ?_⟩
    cases p with
    | zero => simp [hM.zero_eq]
    | succ n =>
      have hB_pow : B ≤ (max B 1) ^ (n + 1) :=
        (le_max_left B 1).trans (le_self_pow₀ (le_max_right B 1) (Nat.succ_ne_zero n))
      have hα_pow : α⁻¹ ^ (n + 1) ≤ (max α⁻¹ 1) ^ (n + 1) :=
        pow_le_pow_left₀ (inv_nonneg.mpr hα.le) (le_max_left α⁻¹ 1) (n + 1)
      calc M (n + 1)
          ≤ B * alphaWeightSeq α (n + 1) := hbd (n + 1)
        _ ≤ B * (α⁻¹ ^ (n + 1) * gevreySeq 1 (n + 1)) :=
            mul_le_mul_of_nonneg_left (alphaWeightSeq_gevreyOne_bounds hα (n + 1)).2 hB.le
        _ ≤ (max B 1) ^ (n + 1) * ((max α⁻¹ 1) ^ (n + 1) * gevreySeq 1 (n + 1)) :=
            mul_le_mul hB_pow
              (mul_le_mul_of_nonneg_right hα_pow (hG1.pos (n + 1)).le)
              (by positivity [hG1.pos (n + 1)]) (by positivity)
        _ = h ^ (n + 1) * gevreySeq 1 (n + 1) := by dsimp [h]; rw [mul_pow]; ring
  · rintro ⟨h, hh, hle⟩
    have hh_pos : 0 < h := zero_lt_one.trans_le hh
    set α : ℝ := (Real.exp 1 * h)⁻¹
    have hα : 0 < α := by dsimp [α]; positivity
    have hinv : (Real.exp 1 * α)⁻¹ = h := by
      dsimp [α]; field_simp [(Real.exp_pos 1).ne', hh_pos.ne']
    refine ⟨1, zero_lt_one, α, hα, fun p ↦ ?_⟩
    rw [one_mul]
    have hlow := (alphaWeightSeq_gevreyOne_bounds hα p).1
    rw [hinv] at hlow
    exact (hle p).trans hlow

/-- `\label{hypercyclthmequrem1}` (threshold separation, TeX lines 1318–1319): for `α₀, α > 0`,
`alphaWeightSeq α` is bounded by a constant multiple of `alphaWeightSeq α₀` if and only if
`α₀ ≤ α`, even though `alphaWeightSeq α ≈ alphaWeightSeq α₀` for all `α, α₀ > 0`. -/
theorem alphaWeightSeq_threshold_separation {α₀ α : ℝ} (hα₀ : 0 < α₀) (hα : 0 < α) :
    ((∃ B > (0 : ℝ), ∀ p : ℕ, alphaWeightSeq α p ≤ B * alphaWeightSeq α₀ p) ↔ α₀ ≤ α) ∧
      SeqEquiv (alphaWeightSeq α) (alphaWeightSeq α₀) := by
  refine ⟨?_, SeqEquiv.trans (seqEquiv_alphaWeightSeq_gevreyOne hα)
    (seqEquiv_alphaWeightSeq_gevreyOne hα₀).symm
    (isLogConvexWeightSeq_alphaWeightSeq hα).pos
    isLCWeightSeq_gevreyOne.isWeightSeq.pos
    (isLogConvexWeightSeq_alphaWeightSeq hα₀).pos⟩
  constructor
  · rintro ⟨B, _, hbd⟩
    by_contra hlt
    push Not at hlt
    have hrat_gt : 1 < α₀ / α := (one_lt_div hα).mpr hlt
    obtain ⟨p, hp⟩ := tendsto_atTop_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hrat_gt) (B + 1)
    have hpos_α₀ := (isLogConvexWeightSeq_alphaWeightSeq hα₀).pos p
    have hquot : alphaWeightSeq α p = (α₀ / α) ^ p * alphaWeightSeq α₀ p := by
      rw [alphaWeightSeq_apply, alphaWeightSeq_apply, div_pow, mul_inv, mul_inv, mul_pow, mul_pow,
        inv_pow, inv_pow, inv_pow]
      have he0 : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
      field_simp [he0, hα.ne', hα₀.ne']
    have hpow_le : (α₀ / α) ^ p ≤ B :=
      le_of_mul_le_mul_right (hquot ▸ hbd p) hpos_α₀
    linarith [hp p le_rfl]
  · intro hle
    refine ⟨1, zero_lt_one, fun p ↦ ?_⟩
    rw [one_mul, alphaWeightSeq_apply, alphaWeightSeq_apply]
    have hinv_le : (Real.exp 1 * α)⁻¹ ≤ (Real.exp 1 * α₀)⁻¹ :=
      (inv_le_inv₀ (mul_pos (Real.exp_pos 1) hα) (mul_pos (Real.exp_pos 1) hα₀)).mpr
        (mul_le_mul_of_nonneg_left hle (Real.exp_nonneg 1))
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hinv_le p) (pow_nonneg (Nat.cast_nonneg p) p)

/-! ### Section 5: Remark `\label{omegaMvanishingrem}` and Lemma `\label{Thm39Lemma}` -/

/-- Logarithmic right-derivative quotient `t * v_M(t) * (v_M⁻¹)'_+(t) / (-log(v_M(t)))` from
Bonet's Theorem 39 (`\eqref{Thm39liminf}`, `\eqref{Thm39liminf0}`). -/
def thm39Quotient (M : ℕ → ℝ) (t : ℝ) : ℝ :=
  t * seqWeight M t * derivWithin (fun s ↦ (seqWeight M s)⁻¹) (Set.Ioi t) t /
    (-Real.log (seqWeight M t))

/-- Unfolding identity for `thm39Quotient`. -/
lemma thm39Quotient_def (M : ℕ → ℝ) (t : ℝ) :
    thm39Quotient M t =
      t * seqWeight M t * derivWithin (fun s ↦ (seqWeight M s)⁻¹) (Set.Ioi t) t /
        (-Real.log (seqWeight M t)) := rfl

/-- Evaluation simp lemma for `thm39Quotient`. -/
@[simp, grind =] lemma thm39Quotient_apply (M : ℕ → ℝ) (t : ℝ) :
    thm39Quotient M t =
      t * seqWeight M t * derivWithin (fun s ↦ (seqWeight M s)⁻¹) (Set.Ioi t) t /
        (-Real.log (seqWeight M t)) := rfl

/-- `\label{omegaMvanishingrem}`: for a log-convex weight sequence `M` and `t > quotSeq M 1`,
`assocFun M t > 0` and `-Real.log (seqWeight M t) = assocFun M t` (whereas `assocFun M t = 0` on
`[0, quotSeq M 1]`). -/
theorem assocFun_pos_of_gt_quotSeq_one {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M) {t : ℝ}
    (ht : quotSeq M 1 < t) :
    0 < assocFun M t ∧ -Real.log (seqWeight M t) = assocFun M t := by
  have htpos : 0 < t := (hM.quotSeq_pos 1).trans ht
  have hq1 : quotSeq M 1 = M 1 := by simp [quotSeq_succ, hM.zero_eq]
  have h1_lt : 1 < M 0 * t ^ 1 / M 1 := by
    rw [hM.zero_eq, one_mul, pow_one, one_lt_div (hM.pos 1), ← hq1]
    exact ht
  exact ⟨(Real.log_pos h1_lt).trans_le (hM.isWeightSeq.le_assocFun htpos 1),
    neg_log_seqWeight M t⟩

/-- `\eqref{Thm39Lemmaequ}`: on `[quotSeq M p, quotSeq M (p + 1))` with `t > quotSeq M 1`
(`p ≥ 1`), `thm39Quotient M t` equals `p / assocFun M t = p / log(t ^ p / M p)`. -/
theorem thm39Quotient_eq_on_Ico {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M) {p : ℕ}
    (hp : 1 ≤ p) {t : ℝ} (ht1 : quotSeq M 1 < t) (hlo : quotSeq M p ≤ t)
    (hhi : t < quotSeq M (p + 1)) :
    thm39Quotient M t = (p : ℝ) / assocFun M t ∧
      (p : ℝ) / assocFun M t = (p : ℝ) / Real.log (t ^ p / M p) := by
  have htpos : 0 < t := (hM.quotSeq_pos 1).trans ht1
  rw [thm39Quotient_apply, neg_log_seqWeight, mul_assoc,
    seqWeight_mul_derivWithin_inv hM hp hlo hhi, mul_div_cancel₀ (p : ℝ) htpos.ne']
  refine ⟨rfl, ?_⟩
  rw [hM.assocFun_eq_log_of_mem_Icc hp hlo hhi.le, hM.zero_eq, one_mul]

private lemma exists_mem_Ico_quotSeq {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M) {t : ℝ}
    (ht : quotSeq M 1 ≤ t) :
    ∃ p : ℕ, 1 ≤ p ∧ quotSeq M p ≤ t ∧ t < quotSeq M (p + 1) := by
  classical
  have hex : ∃ m : ℕ, 1 ≤ m ∧ t < quotSeq M (m + 1) := by
    obtain ⟨Q, hQ⟩ := tendsto_atTop_atTop.mp hM.tendsto_quotSeq (t + 1)
    exact ⟨max Q 1, le_max_right Q 1, by linarith [hQ (max Q 1 + 1) (by omega)]⟩
  set p : ℕ := Nat.find hex
  obtain ⟨hp1, hhi⟩ := Nat.find_spec hex
  have hlo : quotSeq M p ≤ t := by
    by_cases heq : p = 1
    · rwa [heq]
    · have hnot : ¬ t < quotSeq M (p - 1 + 1) := fun h ↦
        Nat.find_min hex (show p - 1 < p by omega) ⟨by omega, h⟩
      rw [Nat.sub_add_cancel hp1] at hnot
      exact not_lt.mp hnot
  exact ⟨p, hp1, hlo, hhi⟩

/-- `\label{Thm39Lemma}`: for a log-convex weight sequence `M`, `\eqref{Thm39liminf0}`
(`liminf_{t → ∞} thm39Quotient M t > 0`) holds if and only if `M` has moderate growth (`(mg)`). -/
theorem thm39_liminf_pos_iff_hasModerateGrowth {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M) :
    (0 : EReal) < Filter.liminf (fun t : ℝ ↦ ((thm39Quotient M t : ℝ) : EReal)) atTop ↔
      HasModerateGrowth M := by
  constructor
  · intro hlim
    obtain ⟨ε, hε0, hε_lt⟩ := EReal.exists_between_coe_real hlim
    have hε : 0 < ε := EReal.coe_pos.mp hε0
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (Filter.eventually_lt_of_lt_liminf hε_lt)
    set R : ℝ := max R₀ (quotSeq M 1 + 1)
    obtain ⟨N₀, hN₀⟩ := tendsto_atTop_atTop.mp hM.tendsto_quotSeq R
    set p₀ : ℕ := max N₀ 1
    have hp₀_one : 1 ≤ p₀ := le_max_right N₀ 1
    have hjump : ∀ p ≥ p₀, quotSeq M p < quotSeq M (p + 1) →
        quotSeq M (p + 1) ≤ Real.exp (ε⁻¹) * (M p) ^ ((p : ℝ)⁻¹) := fun p hp hstrict ↦ by
      have hp1 : 1 ≤ p := hp₀_one.trans hp
      have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp1
      have hqp_R : R ≤ quotSeq M p := hN₀ p ((le_max_left N₀ 1).trans hp)
      have hstrict_Ico : ∀ t ∈ Set.Ico (quotSeq M p) (quotSeq M (p + 1)),
          t < Real.exp (ε⁻¹) * (M p) ^ ((p : ℝ)⁻¹) := fun t ⟨hlo, hhi⟩ ↦ by
        have htR : R ≤ t := hqp_R.trans hlo
        have ht1 : quotSeq M 1 < t :=
          (by linarith [le_max_right R₀ (quotSeq M 1 + 1)] : quotSeq M 1 < R).trans_le htR
        have htpos : 0 < t := (hM.quotSeq_pos 1).trans ht1
        have hgt_ε : ε < thm39Quotient M t :=
          EReal.coe_lt_coe_iff.mp (hR₀ t ((le_max_left R₀ _).trans htR))
        obtain ⟨heq1, _⟩ := thm39Quotient_eq_on_Ico hM hp1 ht1 hlo hhi
        have ha_pos : 0 < assocFun M t := (assocFun_pos_of_gt_quotSeq_one hM ht1).1
        rw [heq1] at hgt_ε
        have hlog_eq : assocFun M t = Real.log (t ^ p / M p) := by
          rw [hM.assocFun_eq_log_of_mem_Icc hp1 hlo hhi.le, hM.zero_eq, one_mul]
        have hlog_lt : Real.log (t ^ p / M p) < (p : ℝ) * ε⁻¹ := by
          have h1 : ε * assocFun M t < (p : ℝ) := (lt_div_iff₀ ha_pos).mp hgt_ε
          rw [← hlog_eq]
          exact (lt_div_iff₀' hε).mpr h1 |>.trans_eq (div_eq_mul_inv (p : ℝ) ε)
        have hdiv_lt : t ^ p / M p < (Real.exp (ε⁻¹)) ^ p := by
          have h1 := Real.exp_lt_exp.mpr hlog_lt
          rwa [Real.exp_log (div_pos (pow_pos htpos p) (hM.pos p)), Real.exp_nat_mul] at h1
        have hpow_lt : t ^ p < (Real.exp (ε⁻¹) * (M p) ^ ((p : ℝ)⁻¹)) ^ p := by
          rw [mul_pow, rpow_nat_inv_pow (hM.pos p).le hp1]
          exact (div_lt_iff₀ (hM.pos p)).mp hdiv_lt
        by_contra hge
        push Not at hge
        exact hpow_lt.not_ge
          (pow_le_pow_left₀ (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (hM.pos p).le _))
            hge p)
      by_contra hgt
      push Not at hgt
      let s : ℝ := max (quotSeq M p) (Real.exp (ε⁻¹) * (M p) ^ ((p : ℝ)⁻¹))
      have hs_mem : s ∈ Set.Ico (quotSeq M p) (quotSeq M (p + 1)) :=
        ⟨le_max_left _ _, max_lt hstrict hgt⟩
      exact (hstrict_Ico s hs_mem).not_ge (le_max_right _ _)
    obtain ⟨Q₀, hQ₀⟩ := tendsto_atTop_atTop.mp hM.tendsto_quotSeq (quotSeq M p₀ + 1)
    set q₀ : ℕ := max Q₀ (p₀ + 1)
    have htail : ∀ q ≥ q₀, quotSeq M q ≤ Real.exp (ε⁻¹) * (M q) ^ ((q : ℝ)⁻¹) := fun q hq ↦ by
      have hp₀_lt_q : p₀ < q := lt_of_lt_of_le (Nat.lt_succ_self p₀)
        ((le_max_right Q₀ (p₀ + 1)).trans hq)
      have hq_gt_p₀ : quotSeq M p₀ < quotSeq M q := by
        have h1 : quotSeq M p₀ + 1 ≤ quotSeq M q := hQ₀ q ((le_max_left Q₀ (p₀ + 1)).trans hq)
        linarith
      let S : Finset ℕ := (Finset.Ico p₀ q).filter (fun k ↦ quotSeq M k < quotSeq M q)
      have hp₀_mem : p₀ ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hp₀_lt_q⟩, hq_gt_p₀⟩
      have hSne : S.Nonempty := ⟨p₀, hp₀_mem⟩
      set p : ℕ := S.max' hSne
      obtain ⟨hp_Ico, hp_lt_q⟩ := Finset.mem_filter.mp (Finset.max'_mem S hSne)
      obtain ⟨hp_ge, hp_lt⟩ := Finset.mem_Ico.mp hp_Ico
      have hp1_le_q : p + 1 ≤ q := hp_lt
      have hp_one : 1 ≤ p := hp₀_one.trans hp_ge
      have hqp1_eq : quotSeq M (p + 1) = quotSeq M q := by
        have hle : quotSeq M (p + 1) ≤ quotSeq M q :=
          hM.monotoneOn_quotSeq (hp_one.trans (Nat.le_succ p))
            ((hp_one.trans (Nat.le_succ p)).trans hp1_le_q) hp1_le_q
        rcases eq_or_lt_of_le hle with heq | hlt
        · exact heq
        · have hp1_lt_q : p + 1 < q :=
            lt_of_le_of_ne hp1_le_q fun heq ↦ hlt.ne (congrArg (quotSeq M) heq)
          have hp1_mem : p + 1 ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp_ge.trans (Nat.le_succ p), hp1_lt_q⟩, hlt⟩
          have hbad : p + 1 ≤ p := Finset.le_max' S (p + 1) hp1_mem
          omega
      have hstrict : quotSeq M p < quotSeq M (p + 1) := hqp1_eq.symm ▸ hp_lt_q
      rw [← hqp1_eq]
      exact (hjump p hp_ge hstrict).trans
        (mul_le_mul_of_nonneg_left (root_mono hM.isLogConvexSeq hM.zero_eq hp_one hp_lt.le)
          (Real.exp_nonneg _))
    set A₀ : ℝ := max (Real.exp (ε⁻¹)) 1
    set A : ℝ := A₀ + ∑ k ∈ Finset.Ico 1 q₀, quotSeq M k / (M k) ^ ((k : ℝ)⁻¹)
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.Ico 1 q₀, quotSeq M k / (M k) ^ ((k : ℝ)⁻¹) :=
      Finset.sum_nonneg fun k _ ↦
        div_nonneg (hM.quotSeq_pos k).le (Real.rpow_nonneg (hM.pos k).le _)
    have hA1 : 1 ≤ A := by dsimp [A, A₀]; linarith [le_max_right (Real.exp (ε⁻¹)) 1]
    refine (hasModerateGrowth_iff_quot_le_root hM).mpr ⟨A, hA1, fun q hq1 ↦ ?_⟩
    rcases lt_or_ge q q₀ with hq_lt | hq_ge
    · have hmem : q ∈ Finset.Ico 1 q₀ := Finset.mem_Ico.mpr ⟨hq1, hq_lt⟩
      have hsingle := Finset.single_le_sum (f := fun k ↦ quotSeq M k / (M k) ^ ((k : ℝ)⁻¹))
        (fun k _ ↦ div_nonneg (hM.quotSeq_pos k).le (Real.rpow_nonneg (hM.pos k).le _)) hmem
      have hle_A : quotSeq M q / (M q) ^ ((q : ℝ)⁻¹) ≤ A := by
        dsimp [A, A₀]
        linarith [le_max_right (Real.exp (ε⁻¹)) 1]
      exact (div_le_iff₀ (Real.rpow_pos_of_pos (hM.pos q) _)).mp hle_A
    · refine (htail q hq_ge).trans
        (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hM.pos q).le _))
      dsimp [A, A₀]
      linarith [le_max_left (Real.exp (ε⁻¹)) 1]
  · intro hmg
    obtain ⟨A₀, _, hquot⟩ := (hasModerateGrowth_iff_quot_le_root hM).mp hmg
    set A : ℝ := max A₀ 2
    have hA_gt1 : 1 < A := lt_of_lt_of_le one_lt_two (le_max_right A₀ 2)
    have hA_pos : 0 < A := zero_lt_one.trans hA_gt1
    have hlogA_pos : 0 < Real.log A := Real.log_pos hA_gt1
    set c : ℝ := 1 / (2 * Real.log A)
    have hc_pos : 0 < c := by dsimp [c]; positivity
    have hlow : ∀ t ≥ quotSeq M 1 + 1, c ≤ thm39Quotient M t := fun t ht ↦ by
      have ht1 : quotSeq M 1 < t := by linarith
      obtain ⟨p, hp1, hlo, hhi⟩ := exists_mem_Ico_quotSeq hM ht1.le
      obtain ⟨heq1, _⟩ := thm39Quotient_eq_on_Ico hM hp1 ht1 hlo hhi
      have ha_pos : 0 < assocFun M t := (assocFun_pos_of_gt_quotSeq_one hM ht1).1
      have hmono_a : assocFun M t ≤ assocFun M (quotSeq M (p + 1)) :=
        hM.isWeightSeq.monotoneOn_assocFun ((hM.quotSeq_pos 1).le.trans ht1.le)
          (hM.quotSeq_pos (p + 1)).le hhi.le
      have hqp1_mem : quotSeq M (p + 1) ≤ quotSeq M (p + 2) :=
        hM.monotoneOn_quotSeq (Nat.succ_pos p) (Nat.succ_pos (p + 1)) (Nat.le_succ (p + 1))
      have ha_qp1 : assocFun M (quotSeq M (p + 1)) =
          Real.log ((quotSeq M (p + 1)) ^ (p + 1) / M (p + 1)) := by
        rw [hM.assocFun_eq_log_of_mem_Icc (Nat.succ_pos p) le_rfl hqp1_mem, hM.zero_eq, one_mul]
      have hqp1_le : quotSeq M (p + 1) ≤ A * (M (p + 1)) ^ (((p + 1 : ℕ) : ℝ)⁻¹) :=
        (hquot (p + 1) (Nat.succ_pos p)).trans
          (mul_le_mul_of_nonneg_right (le_max_left A₀ 2) (Real.rpow_nonneg (hM.pos (p + 1)).le _))
      have hpow_le : (quotSeq M (p + 1)) ^ (p + 1) / M (p + 1) ≤ A ^ (p + 1) := by
        rw [div_le_iff₀ (hM.pos (p + 1))]
        have h1 := pow_le_pow_left₀ (hM.quotSeq_pos (p + 1)).le hqp1_le (p + 1)
        rwa [mul_pow, rpow_nat_inv_pow (hM.pos (p + 1)).le (Nat.succ_pos p)] at h1
      have hlog_le : assocFun M (quotSeq M (p + 1)) ≤ ((p + 1 : ℕ) : ℝ) * Real.log A := by
        rw [ha_qp1]
        exact (Real.log_le_log (div_pos (pow_pos (hM.quotSeq_pos (p + 1)) _) (hM.pos (p + 1)))
          hpow_le).trans_eq (Real.log_pow A (p + 1))
      have ha_le : assocFun M t ≤ 2 * (p : ℝ) * Real.log A := by
        have h2p : ((p + 1 : ℕ) : ℝ) ≤ 2 * (p : ℝ) := by norm_cast; omega
        nlinarith [hmono_a, hlog_le]
      have hpR_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp1
      rw [heq1]
      calc c = (p : ℝ) / (2 * (p : ℝ) * Real.log A) := by
            dsimp [c]; field_simp [hpR_pos.ne', hlogA_pos.ne']
        _ ≤ (p : ℝ) / assocFun M t :=
            div_le_div_of_nonneg_left hpR_pos.le ha_pos ha_le
    have hle_lim : ((c : ℝ) : EReal) ≤
        Filter.liminf (fun t : ℝ ↦ ((thm39Quotient M t : ℝ) : EReal)) atTop :=
      Filter.le_liminf_of_le (h := eventually_atTop.mpr ⟨quotSeq M 1 + 1, fun t ht ↦
        EReal.coe_le_coe (hlow t ht)⟩)
    exact lt_of_lt_of_le (EReal.coe_pos.mpr hc_pos) hle_lim

/-- Failure of the sufficient condition `\eqref{Thm39liminf}` whenever `M` violates moderate growth
(`(mg)`, TeX line 1360). -/
theorem not_thm39_liminf_gt_one_of_not_hasModerateGrowth {M : ℕ → ℝ}
    (hM : IsLogConvexWeightSeq M) (hmg : ¬ HasModerateGrowth M) :
    ¬ (1 : EReal) < Filter.liminf (fun t : ℝ ↦ ((thm39Quotient M t : ℝ) : EReal)) atTop := by
  intro hgt1
  exact hmg ((thm39_liminf_pos_iff_hasModerateGrowth hM).mp (zero_lt_one.trans hgt1))

/-- Concrete non-vacuity witness for `\label{Thm39Lemma}` and
`not_thm39_liminf_gt_one_of_not_hasModerateGrowth`: `M_p = 2 ^ (p ^ 2)` is a log-convex weight
sequence violating moderate growth, so `liminf_{t → ∞} thm39Quotient M t ≤ 0` and
`¬ 1 < liminf_{t → ∞} thm39Quotient M t`. -/
theorem witness_not_hasModerateGrowth_thm39 :
    ∃ M : ℕ → ℝ, IsLogConvexWeightSeq M ∧ ¬ HasModerateGrowth M ∧
      Filter.liminf (fun t : ℝ ↦ ((thm39Quotient M t : ℝ) : EReal)) atTop ≤ 0 ∧
      ¬ (1 : EReal) < Filter.liminf (fun t : ℝ ↦ ((thm39Quotient M t : ℝ) : EReal)) atTop := by
  let M : ℕ → ℝ := fun p ↦ (2 : ℝ) ^ (p ^ 2)
  have hpos : ∀ p : ℕ, 0 < M p := fun p ↦ by dsimp [M]; positivity
  have h0 : M 0 = 1 := by simp [M]
  have hLC : IsLogConvexSeq M := by
    rw [isLogConvexSeq_iff]
    refine ⟨hpos, fun p hp ↦ ?_⟩
    dsimp only [M]
    rw [← pow_mul, ← pow_add]
    refine pow_le_pow_right₀ one_le_two ?_
    rcases p with _ | k
    · omega
    · simp only [Nat.add_sub_cancel]
      have hid : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
      have hid2 : (k + 1 + 1) ^ 2 = k ^ 2 + 4 * k + 4 := by ring
      omega
  have hquot_eq : ∀ p ≥ (1 : ℕ), quotSeq M p = (2 : ℝ) ^ (2 * p - 1) := fun p hp ↦ by
    cases p with
    | zero => omega
    | succ k =>
      rw [quotSeq_succ]
      dsimp only [M]
      have hexp : (k + 1) ^ 2 = k ^ 2 + (2 * (k + 1) - 1) := by
        have hid : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
        omega
      rw [hexp, pow_add]
      exact mul_div_cancel_left₀ _ (pow_ne_zero _ two_ne_zero)
  have hqt_top : Tendsto (quotSeq M) atTop atTop := by
    refine tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨1, fun p hp ↦ ?_⟩)
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    rw [hquot_eq p hp]
    exact pow_le_pow_right₀ one_le_two (by omega)
  have hM : IsLogConvexWeightSeq M := isLogConvexWeightSeq_of_tendsto_quotSeq hLC h0 hqt_top
  have hnot_mg : ¬ HasModerateGrowth M := by
    intro hmg
    obtain ⟨C, hC1, hbd⟩ := (hasModerateGrowth_iff_pow_add hpos h0).mp hmg
    obtain ⟨p, hp⟩ := tendsto_atTop_atTop.mp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two) (C + 1)
    set q : ℕ := max p 1
    have h1 := hbd q q
    dsimp only [M] at h1
    have hcancel : (2 : ℝ) ^ (2 * q ^ 2) ≤ C ^ (q + q) := by
      have hprod : (2 : ℝ) ^ (2 * q ^ 2) * (2 : ℝ) ^ (2 * q ^ 2) ≤
          C ^ (q + q) * (2 : ℝ) ^ (2 * q ^ 2) := by
        calc (2 : ℝ) ^ (2 * q ^ 2) * (2 : ℝ) ^ (2 * q ^ 2)
            = (2 : ℝ) ^ ((q + q) ^ 2) := by rw [← pow_add]; congr 1; ring
          _ ≤ C ^ (q + q) * (2 : ℝ) ^ (q ^ 2) * (2 : ℝ) ^ (q ^ 2) := h1
          _ = C ^ (q + q) * (2 : ℝ) ^ (2 * q ^ 2) := by rw [mul_assoc, ← pow_add, two_mul (q ^ 2)]
      exact le_of_mul_le_mul_right hprod (by positivity)
    have hq2_pos : 1 ≤ q + q := by have : 1 ≤ q := le_max_right p 1; omega
    have hroot := Real.rpow_le_rpow (by positivity) hcancel
      (by positivity : (0 : ℝ) ≤ ((q + q : ℕ) : ℝ)⁻¹)
    rw [show (2 * q ^ 2 : ℕ) = q * (q + q) by ring, pow_mul,
      rpow_inv_nat_pow (by positivity) hq2_pos,
      rpow_inv_nat_pow (zero_le_one.trans hC1) hq2_pos] at hroot
    linarith [hp q (le_max_left p 1)]
  have hle0 : Filter.liminf (fun t : ℝ ↦ ((thm39Quotient M t : ℝ) : EReal)) atTop ≤ 0 :=
    not_lt.mp (mt (thm39_liminf_pos_iff_hasModerateGrowth hM).mp hnot_mg)
  exact ⟨M, hM, hnot_mg, hle0, not_thm39_liminf_gt_one_of_not_hasModerateGrowth hM hnot_mg⟩

end Papers.arxiv_2610_11902
