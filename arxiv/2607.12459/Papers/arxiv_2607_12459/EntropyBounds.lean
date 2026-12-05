module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Luca Avena, Diego Garlaschelli, Rajat Subhra Hazra, Frank den Hollander, "Renormalisation of
   Inhomogeneous Random Graphs", arXiv:2607.12459 (v1, 2026-07-14),
   https://arxiv.org/abs/2607.12459. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2607_12459.RelativeEntropy

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Constructions

/-!
# Relative Entropy Upper Bounds and Perturbation Estimates

This module formalizes the scalar and graph-level upper bounds and perturbation estimates for the
edge and self-loop specific relative entropies of loopy inhomogeneous random graphs in terms of
their exponential connection intensities (`arXiv:2607.12459v1`, `RIHRG-final-14072026.tex`,
Sections 2.2–2.3). All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_12459.one_sub_mul_log_div_eq`,
  `Papers.arxiv_2607_12459.sub_le_one_sub_mul_log_div`,
  `Papers.arxiv_2607_12459.one_sub_mul_log_div_le`: two-sided logarithmic bounds `(\ast)`.
* `Papers.arxiv_2607_12459.entrbd1Kernel`, `Papers.arxiv_2607_12459.edgeEntrbd1`,
  `Papers.arxiv_2607_12459.loopEntrbd1`,
  `Papers.arxiv_2607_12459.toReal_binaryKL_expConnProb_le_entrbd1Kernel`,
  `Papers.arxiv_2607_12459.specificEdgeKL_le_edgeEntrbd1`,
  `Papers.arxiv_2607_12459.specificLoopKL_le_loopEntrbd1`: first relative entropy upper bound
  kernel `(\heartsuit_1)`, domination estimates, and specific relative entropy bounds.
* `Papers.arxiv_2607_12459.entrbd2Kernel`, `Papers.arxiv_2607_12459.edgeEntrbd2`,
  `Papers.arxiv_2607_12459.loopEntrbd2`,
  `Papers.arxiv_2607_12459.abs_toReal_binaryKL_expConnProb_sub_le_entrbd2Kernel`,
  `Papers.arxiv_2607_12459.abs_specificEdgeKL_sub_le_edgeEntrbd2`,
  `Papers.arxiv_2607_12459.abs_specificLoopKL_sub_le_loopEntrbd2`: repaired perturbation kernel
  `(\heartsuit_2)` (with `max` in the first term) and perturbation bounds for edge and self-loop
  specific relative entropies.
* `Papers.arxiv_2607_12459.entrbd2KernelMin`, `Papers.arxiv_2607_12459.edgeEntrbd2Min`,
  `Papers.arxiv_2607_12459.loopEntrbd2Min`,
  `Papers.arxiv_2607_12459.entrbd2KernelMin_counterexample`,
  `Papers.arxiv_2607_12459.edgeEntrbd2Min_counterexample`,
  `Papers.arxiv_2607_12459.loopEntrbd2Min_counterexample`: literal `min` (`\wedge`) kernel from
  the source text and explicit counterexamples on `Fin 2`.

## Source correspondence

* `RIHRG-final-14072026.tex` Section 2.2 (`ss.relentr`, display `(\ast)` and `lem:entrbd1`
  `(\heartsuit_1)`, lines 696–743) and Section 2.3 (`ss.pertrelentr`, `lem:entrbd2`
  `(\heartsuit_2)`, lines 747–785).

## Formalization Notes

* In `arXiv:2607.12459v1` (`RIHRG-final-14072026.tex`, Section 2.3, Lemma `lem:entrbd2`, display
  `(\heartsuit_2)` at line 763 and proof line 782), the first term of `\zeta(a, b, c)` is written
  with a minimum `\wedge` instead of a maximum `\vee`: passing from
  `-(V - \tilde{U})^2 / (1 - V) \le D \le (V - U)^2 / (1 - V)` to `|D|` requires `\max`, not
  `\min`. Taking `b = c = 2^{-13}` and `a = 1` makes the `\min` term vanish while
  `\chi(1, c) > 5 / 2 > 2 > \zeta_{\min}(1, c, c)` (`edgeEntrbd2Min_counterexample` and
  `loopEntrbd2Min_counterexample` on `Fin 2`). Replacing that single `\wedge` by `\max`
  (`entrbd2Kernel`) restores `lem:entrbd2` unconditionally and preserves all downstream proofs.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2607_12459

/-! ### Logarithmic and exponential estimates -/

section LogarithmicBounds

/-- Algebraic rewrite `(1 - U) * log ((1 - U) / (1 - V)) = (1 - U) * log (1 + (V - U) / (1 - V))`
for `V < 1`. -/
lemma one_sub_mul_log_div_eq {U V : ℝ} (hV : V < 1) :
    (1 - U) * Real.log ((1 - U) / (1 - V)) =
      (1 - U) * Real.log (1 + (V - U) / (1 - V)) := by
  congr 2; field_simp [sub_ne_zero.mpr hV.ne']; ring

/-- Lower logarithmic estimate `V - U ≤ (1 - U) * log ((1 - U) / (1 - V))` for `U ≤ 1, V < 1`. -/
theorem sub_le_one_sub_mul_log_div {U V : ℝ} (hU : U ≤ 1) (hV : V < 1) :
    V - U ≤ (1 - U) * Real.log ((1 - U) / (1 - V)) := by
  rcases eq_or_lt_of_le hU with rfl | hU_lt
  · simp [sub_nonpos.mpr hV.le]
  · have hx : 0 < 1 - U := sub_pos.mpr hU_lt
    have hy : 0 < 1 - V := sub_pos.mpr hV
    have hlog := Real.log_le_sub_one_of_pos (div_pos hy hx)
    have hneg : Real.log ((1 - U) / (1 - V)) = -Real.log ((1 - V) / (1 - U)) := by
      rw [Real.log_div hx.ne' hy.ne', Real.log_div hy.ne' hx.ne']; ring
    have hmul : (1 - U) * (1 - (1 - V) / (1 - U)) ≤
        (1 - U) * Real.log ((1 - U) / (1 - V)) :=
      mul_le_mul_of_nonneg_left (by linarith) hx.le
    have hlhs : (1 - U) * (1 - (1 - V) / (1 - U)) = V - U := by field_simp [hx.ne']; ring
    linarith

/-- Upper logarithmic estimate `(1 - U) * log ((1 - U) / (1 - V)) ≤ (1 - U) * ((V - U) / (1 - V))`
for `U ≤ 1, V < 1`. -/
theorem one_sub_mul_log_div_le {U V : ℝ} (hU : U ≤ 1) (hV : V < 1) :
    (1 - U) * Real.log ((1 - U) / (1 - V)) ≤ (1 - U) * ((V - U) / (1 - V)) := by
  rcases eq_or_lt_of_le hU with rfl | hU_lt
  · simp
  · have hx : 0 < 1 - U := sub_pos.mpr hU_lt
    have hy : 0 < 1 - V := sub_pos.mpr hV
    refine mul_le_mul_of_nonneg_left ?_ hx.le
    exact (Real.log_le_sub_one_of_pos (div_pos hx hy)).trans_eq (by field_simp [hy.ne']; ring)

private lemma exp_neg_div_one_sub_exp_neg_le_inv {b : ℝ} (hb : 0 < b) :
    Real.exp (-b) / (1 - Real.exp (-b)) ≤ 1 / b := by
  have hden : 0 < 1 - Real.exp (-b) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb))
  rw [div_le_div_iff₀ hden hb, one_mul]
  have hmul := mul_le_mul_of_nonneg_left (Real.add_one_le_exp b) (Real.exp_pos (-b)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  linarith

private lemma one_sub_exp_neg_le_min_one (d : ℝ) : 1 - Real.exp (-d) ≤ min 1 d :=
  le_min (by linarith [Real.exp_pos (-d)]) (by linarith [Real.add_one_le_exp (-d)])

/-- Lipschitz-type bound `|exp (-a) - exp (-b)| ≤ exp (-min a b) * min 1 |a - b|`. -/
lemma abs_exp_neg_sub_exp_neg_le (a b : ℝ) :
    |Real.exp (-a) - Real.exp (-b)| ≤ Real.exp (-min a b) * min 1 |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, min_comm a b, abs_sub_comm a b]; exact this b a (le_of_not_ge hab)
  have hexp_le : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (neg_le_neg hab)
  rw [abs_of_nonneg (sub_nonneg.mpr hexp_le), min_eq_left hab, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr hab),
    show Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (-(b - a))) by
      rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf]
  exact mul_le_mul_of_nonneg_left (one_sub_exp_neg_le_min_one (b - a)) (Real.exp_pos _).le

/-- Exact real binary-KL expression for exponential connection probabilities `expConnProb a` and
`expConnProb b` when `0 ≤ a` and `0 < b`. -/
theorem toReal_binaryKL_expConnProb {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (binaryKL (expConnProb a) (expConnProb b)).toReal =
      (1 - Real.exp (-a)) * Real.log ((1 - Real.exp (-a)) / (1 - Real.exp (-b))) +
        Real.exp (-a) * (b - a) := by
  rw [binaryKL_of_pos_of_lt_one (expConnProb a) (coe_expConnProb_pos_of_pos hb)
      (coe_expConnProb_lt_one b),
    coe_expConnProb_of_nonneg ha, coe_expConnProb_of_nonneg hb.le]
  have hlog : Real.log ((1 - (1 - Real.exp (-a))) / (1 - (1 - Real.exp (-b)))) = b - a := by
    have hdiv : (1 - (1 - Real.exp (-a))) / (1 - (1 - Real.exp (-b))) = Real.exp (b - a) := by
      rw [show 1 - (1 - Real.exp (-a)) = Real.exp (-a) by ring,
        show 1 - (1 - Real.exp (-b)) = Real.exp (-b) by ring, ← Real.exp_sub]
      ring_nf
    rw [hdiv, Real.log_exp]
  rw [hlog, show 1 - (1 - Real.exp (-a)) = Real.exp (-a) by ring]
  refine ENNReal.toReal_ofReal ?_
  have hlow := sub_le_one_sub_mul_log_div
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb))
  have hexp : Real.exp (-a) * (1 + (a - b)) ≤ Real.exp (-a) * Real.exp (a - b) :=
    mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (a - b)]) (Real.exp_pos _).le
  rw [← Real.exp_add, show -a + (a - b) = -b by ring] at hexp
  linarith

end LogarithmicBounds

/-! ### First relative entropy upper bound kernel and graph estimates -/

section FirstEntropyBound

/-- Pairwise intensity upper-bound kernel `ζ(a, b)`: `(min 1 (a - b)) ^ 2 / b` for `b < a`,
`exp (-a) * (b - a)` for `a < b`, and `0` on the diagonal. -/
def entrbd1Kernel (a b : ℝ) : ℝ :=
  if b < a then (min 1 (a - b)) ^ 2 / b
  else if a < b then Real.exp (-a) * (b - a)
  else 0

/-- Definitional unfolding of `entrbd1Kernel`. -/
lemma entrbd1Kernel_def (a b : ℝ) :
    entrbd1Kernel a b =
      if b < a then (min 1 (a - b)) ^ 2 / b
      else if a < b then Real.exp (-a) * (b - a)
      else 0 := (rfl)

/-- `entrbd1Kernel` vanishes on the diagonal. -/
@[simp, grind =]
lemma entrbd1Kernel_self (a : ℝ) : entrbd1Kernel a a = 0 := by simp [entrbd1Kernel_def]

/-- Evaluation of `entrbd1Kernel a b` when `b < a`. -/
lemma entrbd1Kernel_of_lt {a b : ℝ} (hba : b < a) :
    entrbd1Kernel a b = (min 1 (a - b)) ^ 2 / b := by
  rw [entrbd1Kernel_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hba)]

/-- Evaluation of `entrbd1Kernel a b` when `a < b`. -/
lemma entrbd1Kernel_of_gt {a b : ℝ} (hab : a < b) :
    entrbd1Kernel a b = Real.exp (-a) * (b - a) := by
  rw [entrbd1Kernel_def, ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt_of_ge hab.le h),
    ite_eq_left_iff.mpr fun h ↦ False.elim (h hab)]

/-- Branch-free representation of `entrbd1Kernel` via `min` and `max`. -/
lemma entrbd1Kernel_eq_add (a b : ℝ) :
    entrbd1Kernel a b =
      (min 1 (max 0 (a - b))) ^ 2 / b + Real.exp (-a) * max 0 (b - a) := by
  rcases lt_trichotomy b a with hba | rfl | hab
  · rw [entrbd1Kernel_of_lt hba, max_eq_right (sub_pos.mpr hba).le,
      max_eq_left (sub_nonpos.mpr hba.le), mul_zero, add_zero]
  · simp
  · rw [entrbd1Kernel_of_gt hab, max_eq_left (sub_nonpos.mpr hab.le), min_eq_right zero_le_one,
      zero_pow (by norm_num), zero_div, zero_add, max_eq_right (sub_pos.mpr hab).le]

/-- Nonnegativity of `entrbd1Kernel a b` for `0 ≤ b`. -/
lemma entrbd1Kernel_nonneg {a b : ℝ} (hb : 0 ≤ b) : 0 ≤ entrbd1Kernel a b := by
  rw [entrbd1Kernel_eq_add]
  exact add_nonneg (div_nonneg (sq_nonneg _) hb)
    (mul_nonneg (Real.exp_pos _).le (le_max_left 0 _))

/-- Continuity of `entrbd1Kernel` at every point `(a, b)` with `b ≠ 0`. -/
lemma continuousAt_entrbd1Kernel {p : ℝ × ℝ} (hb : p.2 ≠ 0) :
    ContinuousAt (fun q : ℝ × ℝ ↦ entrbd1Kernel q.1 q.2) p := by
  simp only [entrbd1Kernel_eq_add]
  have h1 : Continuous (fun q : ℝ × ℝ ↦ (min (1 : ℝ) (max 0 (q.1 - q.2))) ^ 2) := by fun_prop
  have h2 : Continuous (fun q : ℝ × ℝ ↦ Real.exp (-q.1) * max 0 (q.2 - q.1)) := by fun_prop
  exact (h1.continuousAt.div continuous_snd.continuousAt hb).add h2.continuousAt

/-- Joint measurability of `entrbd1Kernel` on `ℝ × ℝ`. -/
lemma measurable_entrbd1Kernel : Measurable (fun q : ℝ × ℝ ↦ entrbd1Kernel q.1 q.2) := by
  simp only [entrbd1Kernel_eq_add]; fun_prop

/-- Linear upper bound `entrbd1Kernel a b ≤ (1 / b + 1) * |a - b|` for `0 ≤ a` and `0 < b`. -/
theorem entrbd1Kernel_le_inv_add_one_mul_abs {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    entrbd1Kernel a b ≤ (1 / b + 1) * |a - b| := by
  rcases lt_trichotomy b a with hba | rfl | hab
  · rw [entrbd1Kernel_of_lt hba]
    have hd : 0 < a - b := sub_pos.mpr hba
    have hsq : (min 1 (a - b)) ^ 2 ≤ 1 * |a - b| := by
      rw [sq, abs_of_pos hd]
      exact mul_le_mul (min_le_left 1 _) (min_le_right 1 _) (le_min zero_le_one hd.le) zero_le_one
    exact (div_le_div_of_nonneg_right hsq hb.le).trans
      (by rw [show (1 * |a - b|) / b = (1 / b) * |a - b| by ring]
          exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  · simp
  · rw [entrbd1Kernel_of_gt hab]
    have hexp : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
    have h1 : Real.exp (-a) * (b - a) ≤ 1 * |a - b| := by
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hab)]
      exact mul_le_mul_of_nonneg_right hexp (sub_pos.mpr hab).le
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith [one_div_pos.mpr hb]) (abs_nonneg _))

/-- Bounded-difference upper bound `entrbd1Kernel a b ≤ (1 / b + max b 1) * min 1 |a - b|` for
`0 ≤ a` and `0 < b`. -/
theorem entrbd1Kernel_le_mul_min_abs {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    entrbd1Kernel a b ≤ (1 / b + max b 1) * min 1 |a - b| := by
  have hm_nn : 0 ≤ min (1 : ℝ) |a - b| := le_min zero_le_one (abs_nonneg _)
  rcases lt_trichotomy b a with hba | rfl | hab
  · rw [entrbd1Kernel_of_lt hba]
    have habs : |a - b| = a - b := abs_of_pos (sub_pos.mpr hba)
    have hsq : (min 1 (a - b)) ^ 2 ≤ min 1 |a - b| := by
      conv_lhs => rw [← habs, sq]
      exact mul_le_of_le_one_left hm_nn (min_le_left 1 |a - b|)
    exact (div_le_div_of_nonneg_right hsq hb.le).trans
      (by rw [← one_div_mul_eq_div]
          exact mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right (zero_le_one.trans (le_max_right b 1))) hm_nn)
  · simp
  · rw [entrbd1Kernel_of_gt hab]
    have habs : |a - b| = b - a := by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hab)]
    have hexp : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
    by_cases h1 : b - a ≤ 1
    · have hmin : min 1 |a - b| = b - a := by rw [habs, min_eq_right h1]
      exact (mul_le_mul_of_nonneg_right hexp (sub_pos.mpr hab).le).trans
        (by rw [← hmin]
            exact mul_le_mul_of_nonneg_right
              (by linarith [one_div_pos.mpr hb, le_max_right b 1]) hm_nn)
    · push Not at h1
      have hmin : min 1 |a - b| = 1 := by rw [habs, min_eq_left h1.le]
      have hprod : Real.exp (-a) * (b - a) ≤ 1 * b :=
        mul_le_mul hexp (by linarith) (sub_pos.mpr hab).le zero_le_one
      rw [hmin]; linarith [le_max_left b 1, one_div_pos.mpr hb]

/-- Ratio-plus-linear domination `entrbd1Kernel a b ≤ a / b + b` for `0 ≤ a` and `0 < b`. -/
theorem entrbd1Kernel_le_div_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    entrbd1Kernel a b ≤ a / b + b := by
  rcases lt_trichotomy b a with hba | rfl | hab
  · rw [entrbd1Kernel_of_lt hba]
    have hd : 0 < a - b := sub_pos.mpr hba
    have hsq : (min 1 (a - b)) ^ 2 ≤ a := by
      rw [sq]
      exact (mul_le_mul (min_le_left 1 _) (min_le_right 1 _) (le_min zero_le_one hd.le)
        zero_le_one).trans (by linarith)
    exact (div_le_div_of_nonneg_right hsq hb.le).trans (by linarith)
  · rw [entrbd1Kernel_self]; positivity
  · rw [entrbd1Kernel_of_gt hab]
    have hprod : Real.exp (-a) * (b - a) ≤ 1 * b :=
      mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)) (by linarith)
        (sub_pos.mpr hab).le zero_le_one
    linarith [div_nonneg ha hb.le]

/-- Tail estimate on `entrbd1Kernel a b` when `0 < b` and `|a - b| ≤ b / 4`. -/
theorem entrbd1Kernel_le_of_abs_sub_le_quarter {a b : ℝ} (hb : 0 < b)
    (hclose : |a - b| ≤ b / 4) :
    entrbd1Kernel a b ≤ 1 / b + Real.exp (-(3 * b / 4)) * (b / 4) := by
  have htail_nn : 0 ≤ Real.exp (-(3 * b / 4)) * (b / 4) :=
    mul_nonneg (Real.exp_pos _).le (by linarith)
  rcases lt_trichotomy b a with hba | rfl | hab
  · rw [entrbd1Kernel_of_lt hba]
    have hsq : (min 1 (a - b)) ^ 2 ≤ 1 := by
      nlinarith [min_le_left 1 (a - b), le_min zero_le_one (sub_pos.mpr hba).le]
    exact (div_le_div_of_nonneg_right hsq hb.le).trans (by linarith)
  · rw [entrbd1Kernel_self]; exact add_nonneg (one_div_pos.mpr hb).le htail_nn
  · rw [entrbd1Kernel_of_gt hab]
    have hsub : b - a ≤ b / 4 := by linarith [(abs_le.mp hclose).1]
    have hmul : Real.exp (-a) * (b - a) ≤ Real.exp (-(3 * b / 4)) * (b / 4) :=
      mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg (by linarith))) hsub
        (sub_pos.mpr hab).le (Real.exp_pos _).le
    linarith [one_div_pos.mpr hb]

/-- Scalar binary-KL upper bound `(binaryKL (expConnProb a) (expConnProb b)).toReal ≤
entrbd1Kernel a b` for `0 ≤ a` and `0 < b`. -/
theorem toReal_binaryKL_expConnProb_le_entrbd1Kernel {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (binaryKL (expConnProb a) (expConnProb b)).toReal ≤ entrbd1Kernel a b := by
  rcases lt_trichotomy b a with hba | rfl | hab
  · rw [toReal_binaryKL_expConnProb ha hb, entrbd1Kernel_of_lt hba]
    set U := Real.exp (-a); set V := Real.exp (-b)
    have hU : U ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
    have hV : V < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb)
    have h1V : 0 < 1 - V := sub_pos.mpr hV
    have hm_nn : 0 ≤ min 1 (a - b) := le_min zero_le_one (sub_pos.mpr hba).le
    have hVU : V - U ≤ V * min 1 (a - b) := by
      rw [show V - U = V * (1 - Real.exp (-(a - b))) by
        dsimp [U, V]; rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf]
      exact mul_le_mul_of_nonneg_left (one_sub_exp_neg_le_min_one (a - b)) (Real.exp_pos _).le
    have hlog := one_sub_mul_log_div_le hU hV
    have h1 : (1 - U) * ((V - U) / (1 - V)) ≤ min 1 (a - b) * ((1 - U) * V / (1 - V)) := by
      calc (1 - U) * ((V - U) / (1 - V)) = ((1 - U) / (1 - V)) * (V - U) := by ring
        _ ≤ ((1 - U) / (1 - V)) * (V * min 1 (a - b)) :=
            mul_le_mul_of_nonneg_left hVU (div_nonneg (sub_nonneg.mpr hU) h1V.le)
        _ = min 1 (a - b) * ((1 - U) * V / (1 - V)) := by ring
    have h2 : U * (b - a) ≤ -(U * min 1 (a - b)) := by
      linarith [mul_le_mul_of_nonneg_left (min_le_right 1 (a - b)) (Real.exp_pos (-a)).le]
    have hstep1 : (1 - U) * ((V - U) / (1 - V)) + U * (b - a) ≤
        min 1 (a - b) * ((V - U) / (1 - V)) := by
      have hid : (1 - U) * V / (1 - V) - U = (V - U) / (1 - V) := by field_simp [h1V.ne']; ring
      calc (1 - U) * ((V - U) / (1 - V)) + U * (b - a)
          ≤ min 1 (a - b) * ((1 - U) * V / (1 - V)) - U * min 1 (a - b) := by linarith
        _ = min 1 (a - b) * ((V - U) / (1 - V)) := by rw [← hid]; ring
    have hstep2 : min 1 (a - b) * ((V - U) / (1 - V)) ≤
        (min 1 (a - b)) ^ 2 * (V / (1 - V)) := by
      calc min 1 (a - b) * ((V - U) / (1 - V))
          ≤ min 1 (a - b) * ((V * min 1 (a - b)) / (1 - V)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hVU h1V.le) hm_nn
        _ = (min 1 (a - b)) ^ 2 * (V / (1 - V)) := by ring
    have hstep3 : (min 1 (a - b)) ^ 2 * (V / (1 - V)) ≤ (min 1 (a - b)) ^ 2 / b := by
      rw [show (min 1 (a - b)) ^ 2 / b = (min 1 (a - b)) ^ 2 * (1 / b) by ring]
      exact mul_le_mul_of_nonneg_left (exp_neg_div_one_sub_exp_neg_le_inv hb) (sq_nonneg _)
    linarith
  · simp [binaryKL_self]
  · rw [toReal_binaryKL_expConnProb ha hb, entrbd1Kernel_of_gt hab]
    have hU : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
    have hV : Real.exp (-b) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb)
    have hVU : Real.exp (-b) - Real.exp (-a) < 0 :=
      sub_lt_zero.mpr (Real.exp_lt_exp.mpr (neg_lt_neg hab))
    have hneg : (1 - Real.exp (-a)) * ((Real.exp (-b) - Real.exp (-a)) / (1 - Real.exp (-b))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hU)
        (div_nonpos_of_nonpos_of_nonneg hVU.le (sub_pos.mpr hV).le)
    linarith [one_sub_mul_log_div_le hU hV]

/-- Off-diagonal average `C(|V|, 2)⁻¹ * ∑_{e ∈ nonDiagPairs V} entrbd1Kernel (g e) (g' e)`. -/
def edgeEntrbd1 (V : Type*) [Fintype V] [DecidableEq V] (g g' : Sym2 V → ℝ) : ℝ :=
  ((Fintype.card V).choose 2 : ℝ)⁻¹ * ∑ e ∈ nonDiagPairs V, entrbd1Kernel (g e) (g' e)

/-- Definitional unfolding of `edgeEntrbd1`. -/
lemma edgeEntrbd1_def (V : Type*) [Fintype V] [DecidableEq V] (g g' : Sym2 V → ℝ) :
    edgeEntrbd1 V g g' =
      ((Fintype.card V).choose 2 : ℝ)⁻¹ * ∑ e ∈ nonDiagPairs V, entrbd1Kernel (g e) (g' e) :=
  (rfl)

/-- Diagonal average `|V|⁻¹ * ∑_{v : V} entrbd1Kernel (g s(v, v)) (g' s(v, v))`. -/
def loopEntrbd1 (V : Type*) [Fintype V] (g g' : Sym2 V → ℝ) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ v : V, entrbd1Kernel (g s(v, v)) (g' s(v, v))

/-- Definitional unfolding of `loopEntrbd1`. -/
lemma loopEntrbd1_def (V : Type*) [Fintype V] (g g' : Sym2 V → ℝ) :
    loopEntrbd1 V g g' =
      (Fintype.card V : ℝ)⁻¹ * ∑ v : V, entrbd1Kernel (g s(v, v)) (g' s(v, v)) := (rfl)

/-- `specificEdgeKL V p q` depends only on the values of `p` and `q` on off-diagonal pairs. -/
lemma specificEdgeKL_congr {V : Type*} [Fintype V] {p₁ p₂ q₁ q₂ : Sym2 V → unitInterval}
    (hp : ∀ e, ¬ e.IsDiag → p₁ e = p₂ e) (hq : ∀ e, ¬ e.IsDiag → q₁ e = q₂ e) :
    specificEdgeKL V p₁ q₁ = specificEdgeKL V p₂ q₂ := by
  classical
  rw [specificEdgeKL_def, specificEdgeKL_def, klDiv_edgeGraphLaw_eq_sum, klDiv_edgeGraphLaw_eq_sum]
  congr 2; refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [hp e (mem_nonDiagPairs_iff.mp he), hq e (mem_nonDiagPairs_iff.mp he)]

/-- `specificLoopKL V p q` depends only on the values of `p` and `q` on diagonal self-loops. -/
lemma specificLoopKL_congr {V : Type*} [Fintype V] {p₁ p₂ q₁ q₂ : Sym2 V → unitInterval}
    (hp : ∀ v : V, p₁ s(v, v) = p₂ s(v, v)) (hq : ∀ v : V, q₁ s(v, v) = q₂ s(v, v)) :
    specificLoopKL V p₁ q₁ = specificLoopKL V p₂ q₂ := by
  rw [specificLoopKL_def, specificLoopKL_def, klDiv_loopGraphLaw_eq_sum, klDiv_loopGraphLaw_eq_sum]
  congr 2; exact Finset.sum_congr rfl fun v _ ↦ by rw [hp v, hq v]

/-- **First specific relative entropy upper bound for off-diagonal edges**:
`specificEdgeKL V (expConnProb ∘ g) (expConnProb ∘ g') ≤ edgeEntrbd1 V g g'` whenever `0 ≤ g e`
and `0 < g' e` on off-diagonal pairs. -/
theorem specificEdgeKL_le_edgeEntrbd1 (V : Type*) [Fintype V] [DecidableEq V]
    {g g' : Sym2 V → ℝ} (hg : ∀ e, ¬ e.IsDiag → 0 ≤ g e)
    (hg' : ∀ e, ¬ e.IsDiag → 0 < g' e) :
    specificEdgeKL V (fun e ↦ expConnProb (g e)) (fun e ↦ expConnProb (g' e)) ≤
      edgeEntrbd1 V g g' := by
  rw [specificEdgeKL_eq_sum V _ _
    (fun e hne ↦ coe_expConnProb_mem_Ioo_of_pos (hg' e hne)), edgeEntrbd1_def]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e he ↦
    toReal_binaryKL_expConnProb_le_entrbd1Kernel
      (hg e (mem_nonDiagPairs_iff.mp he)) (hg' e (mem_nonDiagPairs_iff.mp he)))
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- **First specific relative entropy upper bound for diagonal self-loops**:
`specificLoopKL V (expConnProb ∘ g) (expConnProb ∘ g') ≤ loopEntrbd1 V g g'` whenever
`0 ≤ g s(v, v)` and `0 < g' s(v, v)` for all `v : V`. -/
theorem specificLoopKL_le_loopEntrbd1 (V : Type*) [Fintype V]
    {g g' : Sym2 V → ℝ} (hg : ∀ v : V, 0 ≤ g s(v, v))
    (hg' : ∀ v : V, 0 < g' s(v, v)) :
    specificLoopKL V (fun e ↦ expConnProb (g e)) (fun e ↦ expConnProb (g' e)) ≤
      loopEntrbd1 V g g' := by
  rw [specificLoopKL_eq_sum V _ _
    (fun v ↦ coe_expConnProb_mem_Ioo_of_pos (hg' v)), loopEntrbd1_def]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun v _ ↦ toReal_binaryKL_expConnProb_le_entrbd1Kernel (hg v) (hg' v))
    (inv_nonneg.mpr (Nat.cast_nonneg _))

end FirstEntropyBound

/-! ### Perturbation kernel and perturbation bounds for specific relative entropies -/

section SecondEntropyBound

/-- Repaired pairwise perturbation kernel for binary relative entropies with exponential
intensities (`max` in the first term). -/
def entrbd2Kernel (a b c : ℝ) : ℝ :=
  (1 / c) * max (Real.exp (-min a c) * min 1 |a - c|)
    (Real.exp (-min b c) * min 1 |b - c|) +
  Real.exp (-min a b) * (min 1 |a - b| + |a - c| + |b - c|)

/-- Definitional unfolding of `entrbd2Kernel`. -/
lemma entrbd2Kernel_def (a b c : ℝ) :
    entrbd2Kernel a b c =
      (1 / c) * max (Real.exp (-min a c) * min 1 |a - c|)
        (Real.exp (-min b c) * min 1 |b - c|) +
      Real.exp (-min a b) * (min 1 |a - b| + |a - c| + |b - c|) := (rfl)

private lemma entrbd2First_nonneg {a b c : ℝ} (hc : 0 ≤ c) :
    0 ≤ (1 / c) * max (Real.exp (-min a c) * min 1 |a - c|)
      (Real.exp (-min b c) * min 1 |b - c|) :=
  mul_nonneg (one_div_nonneg.mpr hc)
    ((mul_nonneg (Real.exp_pos _).le (le_min zero_le_one (abs_nonneg _))).trans (le_max_left _ _))

/-- Nonnegativity of `entrbd2Kernel a b c` for `0 ≤ c`. -/
lemma entrbd2Kernel_nonneg {a b c : ℝ} (hc : 0 ≤ c) : 0 ≤ entrbd2Kernel a b c := by
  rw [entrbd2Kernel_def]
  exact add_nonneg (entrbd2First_nonneg hc) (mul_nonneg (Real.exp_pos _).le
    (add_nonneg (add_nonneg (le_min zero_le_one (abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _)))

/-- Symmetry of `entrbd2Kernel` in its first two arguments. -/
lemma entrbd2Kernel_symm (a b c : ℝ) : entrbd2Kernel a b c = entrbd2Kernel b a c := by
  rw [entrbd2Kernel_def, entrbd2Kernel_def, max_comm, min_comm a b, abs_sub_comm a b]; ring

/-- `entrbd2Kernel` vanishes on the diagonal `(c, c, c)`. -/
@[simp, grind =]
lemma entrbd2Kernel_diag (c : ℝ) : entrbd2Kernel c c c = 0 := by simp [entrbd2Kernel_def]

/-- Continuity of `entrbd2Kernel` at every triple `(a, b, c)` with `c ≠ 0`. -/
lemma continuousAt_entrbd2Kernel {p : ℝ × ℝ × ℝ} (hc : p.2.2 ≠ 0) :
    ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ entrbd2Kernel q.1 q.2.1 q.2.2) p := by
  simp only [entrbd2Kernel_def]
  have hinv : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ 1 / q.2.2) p :=
    continuousAt_const.div (continuous_snd.comp continuous_snd).continuousAt hc
  have hmax : Continuous (fun q : ℝ × ℝ × ℝ ↦
      max (Real.exp (-min q.1 q.2.2) * min 1 |q.1 - q.2.2|)
        (Real.exp (-min q.2.1 q.2.2) * min 1 |q.2.1 - q.2.2|)) := by fun_prop
  have hrem : Continuous (fun q : ℝ × ℝ × ℝ ↦
      Real.exp (-min q.1 q.2.1) *
        (min 1 |q.1 - q.2.1| + |q.1 - q.2.2| + |q.2.1 - q.2.2|)) := by fun_prop
  exact (hinv.mul hmax.continuousAt).add hrem.continuousAt

/-- Joint measurability of `entrbd2Kernel` on `ℝ × ℝ × ℝ`. -/
lemma measurable_entrbd2Kernel :
    Measurable (fun q : ℝ × ℝ × ℝ ↦ entrbd2Kernel q.1 q.2.1 q.2.2) := by
  simp only [entrbd2Kernel_def]; fun_prop

/-- Uniform domination `entrbd2Kernel a b c ≤ 1 / c + (3 + |a - b| + 2 * c)` for `0 ≤ a`, `0 ≤ b`,
and `0 < c`. -/
theorem entrbd2Kernel_le_inv_add_linear {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) :
    entrbd2Kernel a b c ≤ 1 / c + (3 + |a - b| + 2 * c) := by
  rw [entrbd2Kernel_def]
  have h1 (x : ℝ) (hx : 0 ≤ x) : Real.exp (-min x c) * min 1 |x - c| ≤ 1 := by
    have hexp : Real.exp (-min x c) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_min hx hc.le))
    nlinarith [min_le_left 1 |x - c|, le_min zero_le_one (abs_nonneg (x - c))]
  have hfirst : (1 / c) * max (Real.exp (-min a c) * min 1 |a - c|)
      (Real.exp (-min b c) * min 1 |b - c|) ≤ 1 / c := by
    simpa using mul_le_mul_of_nonneg_left (max_le (h1 a ha) (h1 b hb)) (one_div_pos.mpr hc).le
  set m := min a b
  have hab_sum : a + b = 2 * m + |a - b| := by
    rcases le_total a b with h | h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]; linarith [min_eq_left h]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith [min_eq_right h]
  have hac : |a - c| ≤ a + c := abs_le.mpr ⟨by linarith, by linarith⟩
  have hbc : |b - c| ≤ b + c := abs_le.mpr ⟨by linarith, by linarith⟩
  have hm_exp : Real.exp (-m) * m ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp m) (Real.exp_pos (-m)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h; linarith [Real.exp_pos (-m)]
  have hexp_le1 : Real.exp (-m) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_min ha hb))
  have hsecond : Real.exp (-m) * (min 1 |a - b| + |a - c| + |b - c|) ≤ 3 + |a - b| + 2 * c := by
    calc Real.exp (-m) * (min 1 |a - b| + |a - c| + |b - c|)
        ≤ Real.exp (-m) * ((1 + |a - b| + 2 * c) + 2 * m) :=
          mul_le_mul_of_nonneg_left (by linarith [min_le_left 1 |a - b|]) (Real.exp_pos _).le
      _ = Real.exp (-m) * (1 + |a - b| + 2 * c) + 2 * (Real.exp (-m) * m) := by ring
      _ ≤ 1 * (1 + |a - b| + 2 * c) + 2 * 1 :=
          add_le_add (mul_le_mul_of_nonneg_right hexp_le1 (by positivity)) (by linarith)
      _ = 3 + |a - b| + 2 * c := by ring
  linarith

/-- Exponential decay bound on `entrbd2Kernel a b c` when `0 < c`, `|a - b| ≤ c / 4`, and
`|b - c| ≤ c / 4`. -/
theorem entrbd2Kernel_le_of_close {a b c : ℝ} (hc : 0 < c)
    (hab : |a - b| ≤ c / 4) (hbc : |b - c| ≤ c / 4) :
    entrbd2Kernel a b c ≤ 2 * (1 + c) * Real.exp (-(c / 2)) := by
  rw [entrbd2Kernel_def]
  have hac : |a - c| ≤ c / 2 := by
    calc |a - c| = |(a - b) + (b - c)| := by ring_nf
      _ ≤ |a - b| + |b - c| := abs_add_le _ _
      _ ≤ c / 2 := by linarith
  have ha_low : c / 2 ≤ a := by linarith [(abs_le.mp hac).1]
  have hb_low : c / 2 ≤ b := by linarith [(abs_le.mp hbc).1]
  have h1 {x : ℝ} (hx : c / 2 ≤ x) (hxc : |x - c| ≤ c / 2) :
      Real.exp (-min x c) * min 1 |x - c| ≤ Real.exp (-(c / 2)) * (c / 2) :=
    mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg (le_min hx (by linarith))))
      ((min_le_right 1 _).trans hxc) (le_min zero_le_one (abs_nonneg _)) (Real.exp_pos _).le
  have hfirst : (1 / c) * max (Real.exp (-min a c) * min 1 |a - c|)
      (Real.exp (-min b c) * min 1 |b - c|) ≤ (1 / 2) * Real.exp (-(c / 2)) := by
    calc (1 / c) * max _ _ ≤ (1 / c) * (Real.exp (-(c / 2)) * (c / 2)) :=
          mul_le_mul_of_nonneg_left (max_le (h1 ha_low hac) (h1 hb_low (by linarith)))
            (one_div_pos.mpr hc).le
      _ = (1 / 2) * Real.exp (-(c / 2)) := by field_simp [hc.ne']
  have hsecond : Real.exp (-min a b) * (min 1 |a - b| + |a - c| + |b - c|) ≤
      (1 + c) * Real.exp (-(c / 2)) := by
    rw [mul_comm (1 + c)]
    exact mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg (le_min ha_low hb_low)))
      (by linarith [min_le_left 1 |a - b|])
      (add_nonneg (add_nonneg (le_min zero_le_one (abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _))
      (Real.exp_pos _).le
  nlinarith [Real.exp_pos (-(c / 2))]

private def klRem (x c : ℝ) : ℝ :=
  (1 - Real.exp (-x)) * Real.log ((1 - Real.exp (-x)) / (1 - Real.exp (-c))) -
    (Real.exp (-c) - Real.exp (-x))

private lemma toReal_binaryKL_eq_klRem_add {x c : ℝ} (hx : 0 ≤ x) (hc : 0 < c) :
    (binaryKL (expConnProb x) (expConnProb c)).toReal =
      klRem x c + (Real.exp (-c) - Real.exp (-x)) + Real.exp (-x) * (c - x) := by
  rw [toReal_binaryKL_expConnProb hx hc, klRem]; ring

private lemma klRem_bounds_of_le {x c : ℝ} (hc : 0 < c) (hcx : c ≤ x) :
    0 ≤ klRem x c ∧ klRem x c ≤ (1 / c) * (Real.exp (-min x c) * min 1 |x - c|) := by
  set U := Real.exp (-x); set V := Real.exp (-c)
  have hU : U ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hc.le.trans hcx))
  have hV : V < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  have h1V : 0 < 1 - V := sub_pos.mpr hV
  have hVU_nn : 0 ≤ V - U := sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hcx))
  refine ⟨by have h := sub_le_one_sub_mul_log_div hU hV; dsimp [klRem, U, V] at h ⊢; linarith, ?_⟩
  have hup := one_sub_mul_log_div_le hU hV
  have hid : (1 - U) * ((V - U) / (1 - V)) - (V - U) = (V - U) ^ 2 / (1 - V) := by
    field_simp [h1V.ne']; ring
  have hkl_sq : klRem x c ≤ (V - U) ^ 2 / (1 - V) := by dsimp [klRem, U, V] at hup ⊢; linarith
  have hVU_lip : V - U ≤ Real.exp (-min x c) * min 1 |x - c| := by
    have h := abs_exp_neg_sub_exp_neg_le x c
    rwa [abs_sub_comm (Real.exp (-x)), abs_of_nonneg hVU_nn] at h
  have hsq : (V - U) ^ 2 ≤ V * (Real.exp (-min x c) * min 1 |x - c|) := by
    rw [sq]; exact mul_le_mul (sub_le_self V (Real.exp_pos (-x)).le) hVU_lip hVU_nn
      (Real.exp_pos (-c)).le
  exact hkl_sq.trans ((div_le_div_of_nonneg_right hsq h1V.le).trans
    (by rw [show (V * (Real.exp (-min x c) * min 1 |x - c|)) / (1 - V) =
          (V / (1 - V)) * (Real.exp (-min x c) * min 1 |x - c|) by ring]
        exact mul_le_mul_of_nonneg_right (exp_neg_div_one_sub_exp_neg_le_inv hc)
          (mul_nonneg (Real.exp_pos _).le (le_min zero_le_one (abs_nonneg _)))))

private lemma toReal_binaryKL_le_exp_mul_abs_of_le {x c : ℝ} (hx : 0 ≤ x) (hc : 0 < c)
    (hxc : x ≤ c) :
    (binaryKL (expConnProb x) (expConnProb c)).toReal ≤ Real.exp (-x) * |x - c| := by
  rcases eq_or_lt_of_le hxc with rfl | hlt
  · simp [binaryKL_self]
  · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt), ← entrbd1Kernel_of_gt hlt]
    exact toReal_binaryKL_expConnProb_le_entrbd1Kernel hx hc

private lemma abs_toReal_binaryKL_sub_le_of_le_of_ge {a b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 < c) (hbc : b ≤ c) (hca : c ≤ a) :
    |(binaryKL (expConnProb a) (expConnProb c)).toReal -
      (binaryKL (expConnProb b) (expConnProb c)).toReal| ≤ entrbd2Kernel a b c := by
  have ha : 0 ≤ a := hc.le.trans hca
  have hχb : (binaryKL (expConnProb b) (expConnProb c)).toReal ≤ entrbd2Kernel a b c := by
    have hb1 : (binaryKL (expConnProb b) (expConnProb c)).toReal ≤
        Real.exp (-min a b) * |b - c| := by
      rw [min_eq_right (hbc.trans hca)]; exact toReal_binaryKL_le_exp_mul_abs_of_le hb hc hbc
    rw [entrbd2Kernel_def]
    have hnn : 0 ≤ Real.exp (-min a b) * (min 1 |a - b| + |a - c|) :=
      mul_nonneg (Real.exp_pos _).le (add_nonneg (le_min zero_le_one (abs_nonneg _)) (abs_nonneg _))
    linarith [entrbd2First_nonneg (a := a) (b := b) hc.le]
  have hχa : (binaryKL (expConnProb a) (expConnProb c)).toReal ≤ entrbd2Kernel a b c := by
    rw [toReal_binaryKL_eq_klRem_add ha hc, entrbd2Kernel_def]
    have hrem_max : klRem a c ≤ (1 / c) * max (Real.exp (-min a c) * min 1 |a - c|)
        (Real.exp (-min b c) * min 1 |b - c|) :=
      (klRem_bounds_of_le hc hca).2.trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (one_div_pos.mpr hc).le)
    have hexp_diff : Real.exp (-c) - Real.exp (-a) ≤ Real.exp (-min a b) * min 1 |a - b| := by
      have hab : Real.exp (-a) ≤ Real.exp (-b) := Real.exp_le_exp.mpr (neg_le_neg (hbc.trans hca))
      have hlip := abs_exp_neg_sub_exp_neg_le a b
      rw [abs_sub_comm (Real.exp (-a)), abs_of_nonneg (sub_nonneg.mpr hab)] at hlip
      linarith [Real.exp_le_exp.mpr (neg_le_neg hbc)]
    have hneg_term : Real.exp (-a) * (c - a) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hca)
    have htail_nn : 0 ≤ Real.exp (-min a b) * (|a - c| + |b - c|) :=
      mul_nonneg (Real.exp_pos _).le (add_nonneg (abs_nonneg _) (abs_nonneg _))
    linarith
  have ha_nn : 0 ≤ (binaryKL (expConnProb a) (expConnProb c)).toReal := ENNReal.toReal_nonneg
  have hb_nn : 0 ≤ (binaryKL (expConnProb b) (expConnProb c)).toReal := ENNReal.toReal_nonneg
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Scalar binary-KL perturbation bound**: for all `0 ≤ a`, `0 ≤ b`, and `0 < c`,
`|(binaryKL (expConnProb a) (expConnProb c)).toReal -
  (binaryKL (expConnProb b) (expConnProb c)).toReal| ≤ entrbd2Kernel a b c`. -/
theorem abs_toReal_binaryKL_expConnProb_sub_le_entrbd2Kernel
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) :
    |(binaryKL (expConnProb a) (expConnProb c)).toReal -
      (binaryKL (expConnProb b) (expConnProb c)).toReal| ≤ entrbd2Kernel a b c := by
  by_cases hac : a ≤ c
  · by_cases hbc : b ≤ c
    · have hχa : (binaryKL (expConnProb a) (expConnProb c)).toReal ≤
          Real.exp (-min a b) * |a - c| :=
        (toReal_binaryKL_le_exp_mul_abs_of_le ha hc hac).trans
          (mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (neg_le_neg (min_le_left a b))) (abs_nonneg _))
      have hχb : (binaryKL (expConnProb b) (expConnProb c)).toReal ≤
          Real.exp (-min a b) * |b - c| :=
        (toReal_binaryKL_le_exp_mul_abs_of_le hb hc hbc).trans
          (mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (neg_le_neg (min_le_right a b))) (abs_nonneg _))
      have hm_nn : 0 ≤ Real.exp (-min a b) * min 1 |a - b| :=
        mul_nonneg (Real.exp_pos _).le (le_min zero_le_one (abs_nonneg _))
      have h1_nn := entrbd2First_nonneg (a := a) (b := b) hc.le
      have ha_nn : 0 ≤ (binaryKL (expConnProb a) (expConnProb c)).toReal := ENNReal.toReal_nonneg
      have hb_nn : 0 ≤ (binaryKL (expConnProb b) (expConnProb c)).toReal := ENNReal.toReal_nonneg
      rw [entrbd2Kernel_def, abs_le]
      exact ⟨by linarith, by linarith⟩
    · rw [abs_sub_comm, entrbd2Kernel_symm]
      exact abs_toReal_binaryKL_sub_le_of_le_of_ge ha hc hac (le_of_not_ge hbc)
  · by_cases hbc : b ≤ c
    · exact abs_toReal_binaryKL_sub_le_of_le_of_ge hb hc hbc (le_of_not_ge hac)
    · have hca : c ≤ a := le_of_not_ge hac; have hcb : c ≤ b := le_of_not_ge hbc
      rw [toReal_binaryKL_eq_klRem_add ha hc, toReal_binaryKL_eq_klRem_add hb hc,
        entrbd2Kernel_def,
        show (klRem a c + (Real.exp (-c) - Real.exp (-a)) + Real.exp (-a) * (c - a)) -
            (klRem b c + (Real.exp (-c) - Real.exp (-b)) + Real.exp (-b) * (c - b)) =
          (klRem a c - klRem b c) + ((Real.exp (-b) - Real.exp (-a)) + Real.exp (-a) * (c - a) +
            (-(Real.exp (-b) * (c - b)))) by ring]
      have hRa := klRem_bounds_of_le hc hca; have hRb := klRem_bounds_of_le hc hcb
      have hR_diff : |klRem a c - klRem b c| ≤
          (1 / c) * max (Real.exp (-min a c) * min 1 |a - c|)
            (Real.exp (-min b c) * min 1 |b - c|) := by
        have hma : klRem a c ≤ (1 / c) * max (Real.exp (-min a c) * min 1 |a - c|)
            (Real.exp (-min b c) * min 1 |b - c|) :=
          hRa.2.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (one_div_pos.mpr hc).le)
        have hmb : klRem b c ≤ (1 / c) * max (Real.exp (-min a c) * min 1 |a - c|)
            (Real.exp (-min b c) * min 1 |b - c|) :=
          hRb.2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (one_div_pos.mpr hc).le)
        exact abs_le.mpr ⟨by linarith [hRa.1], by linarith [hRb.1]⟩
      have hexp_ab : |Real.exp (-b) - Real.exp (-a)| ≤ Real.exp (-min a b) * min 1 |a - b| := by
        rw [abs_sub_comm]; exact abs_exp_neg_sub_exp_neg_le a b
      have hta : |Real.exp (-a) * (c - a)| ≤ Real.exp (-min a b) * |a - c| := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_sub_comm]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (neg_le_neg (min_le_left a b))) (abs_nonneg _)
      have htb : |-(Real.exp (-b) * (c - b))| ≤ Real.exp (-min a b) * |b - c| := by
        rw [abs_neg, abs_mul, abs_of_pos (Real.exp_pos _), abs_sub_comm]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (neg_le_neg (min_le_right a b))) (abs_nonneg _)
      have htri1 := abs_add_le (klRem a c - klRem b c)
        ((Real.exp (-b) - Real.exp (-a)) + Real.exp (-a) * (c - a) + (-(Real.exp (-b) * (c - b))))
      have htri2 := abs_add_le ((Real.exp (-b) - Real.exp (-a)) + Real.exp (-a) * (c - a))
        (-(Real.exp (-b) * (c - b)))
      have htri3 := abs_add_le (Real.exp (-b) - Real.exp (-a)) (Real.exp (-a) * (c - a))
      linarith

/-- Off-diagonal perturbation average
`C(|V|, 2)⁻¹ * ∑_{e ∈ nonDiagPairs V} entrbd2Kernel (g e) (gTilde e) (g' e)`. -/
def edgeEntrbd2 (V : Type*) [Fintype V] [DecidableEq V] (g gTilde g' : Sym2 V → ℝ) : ℝ :=
  ((Fintype.card V).choose 2 : ℝ)⁻¹ *
    ∑ e ∈ nonDiagPairs V, entrbd2Kernel (g e) (gTilde e) (g' e)

/-- Definitional unfolding of `edgeEntrbd2`. -/
lemma edgeEntrbd2_def (V : Type*) [Fintype V] [DecidableEq V] (g gTilde g' : Sym2 V → ℝ) :
    edgeEntrbd2 V g gTilde g' =
      ((Fintype.card V).choose 2 : ℝ)⁻¹ *
        ∑ e ∈ nonDiagPairs V, entrbd2Kernel (g e) (gTilde e) (g' e) := (rfl)

/-- Diagonal perturbation average
`|V|⁻¹ * ∑_{v : V} entrbd2Kernel (g s(v, v)) (gTilde s(v, v)) (g' s(v, v))`. -/
def loopEntrbd2 (V : Type*) [Fintype V] (g gTilde g' : Sym2 V → ℝ) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ *
    ∑ v : V, entrbd2Kernel (g s(v, v)) (gTilde s(v, v)) (g' s(v, v))

/-- Definitional unfolding of `loopEntrbd2`. -/
lemma loopEntrbd2_def (V : Type*) [Fintype V] (g gTilde g' : Sym2 V → ℝ) :
    loopEntrbd2 V g gTilde g' =
      (Fintype.card V : ℝ)⁻¹ *
        ∑ v : V, entrbd2Kernel (g s(v, v)) (gTilde s(v, v)) (g' s(v, v)) := (rfl)

/-- **Perturbation bound for off-diagonal edge specific relative entropy**. -/
theorem abs_specificEdgeKL_sub_le_edgeEntrbd2 (V : Type*) [Fintype V] [DecidableEq V]
    {g gTilde g' : Sym2 V → ℝ}
    (hg : ∀ e, ¬ e.IsDiag → 0 ≤ g e)
    (hgTilde : ∀ e, ¬ e.IsDiag → 0 ≤ gTilde e)
    (hg' : ∀ e, ¬ e.IsDiag → 0 < g' e) :
    |specificEdgeKL V (fun e ↦ expConnProb (g e)) (fun e ↦ expConnProb (g' e)) -
      specificEdgeKL V (fun e ↦ expConnProb (gTilde e)) (fun e ↦ expConnProb (g' e))| ≤
      edgeEntrbd2 V g gTilde g' := by
  have hq : ∀ e, ¬ e.IsDiag → (expConnProb (g' e) : ℝ) ∈ Set.Ioo 0 1 :=
    fun e hne ↦ coe_expConnProb_mem_Ioo_of_pos (hg' e hne)
  rw [specificEdgeKL_eq_sum V _ _ hq, specificEdgeKL_eq_sum V _ _ hq, edgeEntrbd2_def,
    ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he ↦ ?_)
  have hne := mem_nonDiagPairs_iff.mp he
  exact abs_toReal_binaryKL_expConnProb_sub_le_entrbd2Kernel (hg e hne) (hgTilde e hne) (hg' e hne)

/-- **Perturbation bound for diagonal self-loop specific relative entropy**. -/
theorem abs_specificLoopKL_sub_le_loopEntrbd2 (V : Type*) [Fintype V]
    {g gTilde g' : Sym2 V → ℝ}
    (hg : ∀ v : V, 0 ≤ g s(v, v))
    (hgTilde : ∀ v : V, 0 ≤ gTilde s(v, v))
    (hg' : ∀ v : V, 0 < g' s(v, v)) :
    |specificLoopKL V (fun e ↦ expConnProb (g e)) (fun e ↦ expConnProb (g' e)) -
      specificLoopKL V (fun e ↦ expConnProb (gTilde e)) (fun e ↦ expConnProb (g' e))| ≤
      loopEntrbd2 V g gTilde g' := by
  have hq : ∀ v : V, (expConnProb (g' s(v, v)) : ℝ) ∈ Set.Ioo 0 1 :=
    fun v ↦ coe_expConnProb_mem_Ioo_of_pos (hg' v)
  rw [specificLoopKL_eq_sum V _ _ hq, specificLoopKL_eq_sum V _ _ hq, loopEntrbd2_def,
    ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ ↦
      abs_toReal_binaryKL_expConnProb_sub_le_entrbd2Kernel (hg v) (hgTilde v) (hg' v)))
    (inv_nonneg.mpr (Nat.cast_nonneg _))

end SecondEntropyBound

/-! ### Counterexamples to the literal `min` perturbation kernel -/

section MinKernelCounterexample

/-- Literal perturbation kernel written with `min` in the first term. -/
def entrbd2KernelMin (a b c : ℝ) : ℝ :=
  (1 / c) * min (Real.exp (-min a c) * min 1 |a - c|)
    (Real.exp (-min b c) * min 1 |b - c|) +
  Real.exp (-min a b) * (min 1 |a - b| + |a - c| + |b - c|)

/-- Definitional unfolding of `entrbd2KernelMin`. -/
lemma entrbd2KernelMin_def (a b c : ℝ) :
    entrbd2KernelMin a b c =
      (1 / c) * min (Real.exp (-min a c) * min 1 |a - c|)
        (Real.exp (-min b c) * min 1 |b - c|) +
      Real.exp (-min a b) * (min 1 |a - b| + |a - c| + |b - c|) := (rfl)

/-- Off-diagonal average of `entrbd2KernelMin`. -/
def edgeEntrbd2Min (V : Type*) [Fintype V] [DecidableEq V] (g gTilde g' : Sym2 V → ℝ) : ℝ :=
  ((Fintype.card V).choose 2 : ℝ)⁻¹ *
    ∑ e ∈ nonDiagPairs V, entrbd2KernelMin (g e) (gTilde e) (g' e)

/-- Definitional unfolding of `edgeEntrbd2Min`. -/
lemma edgeEntrbd2Min_def (V : Type*) [Fintype V] [DecidableEq V] (g gTilde g' : Sym2 V → ℝ) :
    edgeEntrbd2Min V g gTilde g' =
      ((Fintype.card V).choose 2 : ℝ)⁻¹ *
        ∑ e ∈ nonDiagPairs V, entrbd2KernelMin (g e) (gTilde e) (g' e) := (rfl)

/-- Diagonal average of `entrbd2KernelMin`. -/
def loopEntrbd2Min (V : Type*) [Fintype V] (g gTilde g' : Sym2 V → ℝ) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ *
    ∑ v : V, entrbd2KernelMin (g s(v, v)) (gTilde s(v, v)) (g' s(v, v))

/-- Definitional unfolding of `loopEntrbd2Min`. -/
lemma loopEntrbd2Min_def (V : Type*) [Fintype V] (g gTilde g' : Sym2 V → ℝ) :
    loopEntrbd2Min V g gTilde g' =
      (Fintype.card V : ℝ)⁻¹ *
        ∑ v : V, entrbd2KernelMin (g s(v, v)) (gTilde s(v, v)) (g' s(v, v)) := (rfl)

private lemma entrbd2KernelMin_one_small :
    entrbd2KernelMin 1 ((2⁻¹ : ℝ) ^ 13) ((2⁻¹ : ℝ) ^ 13) < 2 ∧
      5 / 2 ≤ (binaryKL (expConnProb 1) (expConnProb ((2⁻¹ : ℝ) ^ 13))).toReal := by
  set c : ℝ := (2⁻¹ : ℝ) ^ 13
  have hc_pos : 0 < c := by positivity
  have hc_lt1 : c < 1 := by norm_num [c]
  refine ⟨?_, ?_⟩
  · rw [entrbd2KernelMin_def]
    have hmin0 : min (Real.exp (-min 1 c) * min 1 |1 - c|)
        (Real.exp (-min c c) * min 1 |c - c|) = 0 := by
      rw [sub_self, abs_zero, min_eq_right zero_le_one, mul_zero, min_eq_right]
      exact mul_nonneg (Real.exp_pos _).le (le_min zero_le_one (abs_nonneg _))
    rw [hmin0, mul_zero, zero_add, min_eq_right hc_lt1.le, abs_of_pos (sub_pos.mpr hc_lt1),
      min_eq_right (by linarith : 1 - c ≤ 1), sub_self, abs_zero, add_zero]
    nlinarith [Real.exp_pos (-c), Real.exp_le_one_iff.mpr (neg_nonpos.mpr hc_pos.le)]
  · rw [toReal_binaryKL_expConnProb zero_le_one hc_pos]
    have hexp1_inv : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      exact (inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)] :
        (2 : ℝ) ≤ Real.exp 1)).trans (by norm_num)
    have hc_den_pos : 0 < 1 - Real.exp (-c) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc_pos))
    have hquot : (2 : ℝ) ^ 12 ≤ (1 - Real.exp (-1)) / (1 - Real.exp (-c)) :=
      (show (2 : ℝ) ^ 12 = (1 / 2) / c by norm_num [c]).trans_le
        ((div_le_div_of_nonneg_left (by norm_num) hc_den_pos
          (by linarith [Real.add_one_le_exp (-c)])).trans
          (div_le_div_of_nonneg_right (by linarith) hc_den_pos.le))
    have hlog2 : 1 / 2 ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
      rw [Real.log_inv] at h; linarith
    have hle := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ 12) hquot
    rw [Real.log_pow] at hle; norm_num at hle
    have hlog_quot : 6 ≤ Real.log ((1 - Real.exp (-1)) / (1 - Real.exp (-c))) := by linarith
    nlinarith [Real.exp_pos (-1)]

private lemma pairIntensity_const_apply (r : ℝ) (e : Sym2 (Fin 2)) :
    pairIntensity (fun _ _ ↦ r) (fun _ _ ↦ rfl) (fun _ ↦ r) (fun _ : Fin 2 ↦ (1 : ℝ)) e = r := by
  induction e using Sym2.ind with | _ u v =>
  simp only [pairIntensity_mk]; split_ifs <;> ring

/-- **Scalar counterexample to `entrbd2KernelMin`**: at `a = 1` and `b = c = 2⁻¹ ^ 13 > 0`, the
perturbation of `binaryKL` strictly exceeds `entrbd2KernelMin a b c`. -/
theorem entrbd2KernelMin_counterexample :
    let c : ℝ := (2⁻¹ : ℝ) ^ 13
    entrbd2KernelMin 1 c c <
      |(binaryKL (expConnProb 1) (expConnProb c)).toReal -
        (binaryKL (expConnProb c) (expConnProb c)).toReal| := by
  intro c
  rw [binaryKL_self, ENNReal.toReal_zero, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  exact (entrbd2KernelMin_one_small.1.trans_le (by norm_num)).trans_le
    entrbd2KernelMin_one_small.2

/-- **Counterexample to the literal `min` edge perturbation bound on `Fin 2`**: there exist
strictly positive symmetric intensity functions and weights on `Fin 2` for which `edgeEntrbd2Min`
strictly underestimates the perturbation of `specificEdgeKL`. -/
theorem edgeEntrbd2Min_counterexample :
    let c : ℝ := (2⁻¹ : ℝ) ^ 13
    let g := pairIntensity (fun _ _ ↦ 1) (fun _ _ ↦ rfl) (fun _ ↦ 1) (fun _ : Fin 2 ↦ (1 : ℝ))
    let g' := pairIntensity (fun _ _ ↦ c) (fun _ _ ↦ rfl) (fun _ ↦ c) (fun _ : Fin 2 ↦ (1 : ℝ))
    (∀ e, 0 < g e) ∧ (∀ e, 0 < g' e) ∧
      edgeEntrbd2Min (Fin 2) g g' g' <
        |specificEdgeKL (Fin 2) (fun e ↦ expConnProb (g e)) (fun e ↦ expConnProb (g' e)) -
          specificEdgeKL (Fin 2) (fun e ↦ expConnProb (g' e)) (fun e ↦ expConnProb (g' e))| := by
  intro c g g'
  have hg_eq : ∀ e, g e = 1 := fun e ↦ pairIntensity_const_apply 1 e
  have hg'_eq : ∀ e, g' e = c := fun e ↦ pairIntensity_const_apply c e
  have hc_pos : 0 < c := by positivity
  refine ⟨fun e ↦ by rw [hg_eq]; norm_num, fun e ↦ by rw [hg'_eq]; exact hc_pos, ?_⟩
  have hq : ∀ e, ¬ e.IsDiag → (expConnProb (g' e) : ℝ) ∈ Set.Ioo 0 1 := fun e _ ↦ by
    rw [hg'_eq]; exact coe_expConnProb_mem_Ioo_of_pos hc_pos
  rw [specificEdgeKL_eq_sum (Fin 2) _ _ hq, specificEdgeKL_eq_sum (Fin 2) _ _ hq,
    edgeEntrbd2Min_def]
  have hcard : (Fintype.card (Fin 2)).choose 2 = 1 := by decide
  have hsum1 : ∑ e ∈ nonDiagPairs (Fin 2),
      (binaryKL (expConnProb (g e)) (expConnProb (g' e))).toReal =
      (binaryKL (expConnProb 1) (expConnProb c)).toReal := by
    rw [Finset.sum_congr rfl fun e _ ↦ by rw [hg_eq, hg'_eq], Finset.sum_const,
      card_nonDiagPairs, hcard, one_smul]
  have hsum3 : ∑ e ∈ nonDiagPairs (Fin 2), entrbd2KernelMin (g e) (g' e) (g' e) =
      entrbd2KernelMin 1 c c := by
    rw [Finset.sum_congr rfl fun e _ ↦ by rw [hg_eq, hg'_eq], Finset.sum_const,
      card_nonDiagPairs, hcard, one_smul]
  rw [hsum1, hsum3]
  simp only [binaryKL_self, ENNReal.toReal_zero, Finset.sum_const_zero, mul_zero, sub_zero, hcard,
    Nat.cast_one, inv_one, one_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact (entrbd2KernelMin_one_small.1.trans_le (by norm_num)).trans_le
    entrbd2KernelMin_one_small.2

/-- **Counterexample to the literal `min` self-loop perturbation bound on `Fin 2`**: for the same
strictly positive symmetric intensity functions and weights on `Fin 2`, `loopEntrbd2Min` strictly
underestimates the perturbation of `specificLoopKL`. -/
theorem loopEntrbd2Min_counterexample :
    let c : ℝ := (2⁻¹ : ℝ) ^ 13
    let g := pairIntensity (fun _ _ ↦ 1) (fun _ _ ↦ rfl) (fun _ ↦ 1) (fun _ : Fin 2 ↦ (1 : ℝ))
    let g' := pairIntensity (fun _ _ ↦ c) (fun _ _ ↦ rfl) (fun _ ↦ c) (fun _ : Fin 2 ↦ (1 : ℝ))
    (∀ e, 0 < g e) ∧ (∀ e, 0 < g' e) ∧
      loopEntrbd2Min (Fin 2) g g' g' <
        |specificLoopKL (Fin 2) (fun e ↦ expConnProb (g e)) (fun e ↦ expConnProb (g' e)) -
          specificLoopKL (Fin 2) (fun e ↦ expConnProb (g' e)) (fun e ↦ expConnProb (g' e))| := by
  intro c g g'
  have hg_eq : ∀ e, g e = 1 := fun e ↦ pairIntensity_const_apply 1 e
  have hg'_eq : ∀ e, g' e = c := fun e ↦ pairIntensity_const_apply c e
  have hc_pos : 0 < c := by positivity
  refine ⟨fun e ↦ by rw [hg_eq]; norm_num, fun e ↦ by rw [hg'_eq]; exact hc_pos, ?_⟩
  have hq : ∀ v : Fin 2, (expConnProb (g' s(v, v)) : ℝ) ∈ Set.Ioo 0 1 := fun v ↦ by
    rw [hg'_eq]; exact coe_expConnProb_mem_Ioo_of_pos hc_pos
  rw [specificLoopKL_eq_sum (Fin 2) _ _ hq, specificLoopKL_eq_sum (Fin 2) _ _ hq,
    loopEntrbd2Min_def]
  have hsum1 : ∑ v : Fin 2,
      (binaryKL (expConnProb (g s(v, v))) (expConnProb (g' s(v, v)))).toReal =
      2 * (binaryKL (expConnProb 1) (expConnProb c)).toReal := by
    rw [Finset.sum_congr rfl fun v _ ↦ by rw [hg_eq, hg'_eq], Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have hsum3 : ∑ v : Fin 2, entrbd2KernelMin (g s(v, v)) (g' s(v, v)) (g' s(v, v)) =
      2 * entrbd2KernelMin 1 c c := by
    rw [Finset.sum_congr rfl fun v _ ↦ by rw [hg_eq, hg'_eq], Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [hsum1, hsum3]
  simp only [binaryKL_self, ENNReal.toReal_zero, Finset.sum_const_zero, mul_zero, sub_zero,
    Fintype.card_fin, Nat.cast_ofNat]
  rw [show (2 : ℝ)⁻¹ * (2 * entrbd2KernelMin 1 c c) = entrbd2KernelMin 1 c c by ring,
    show (2 : ℝ)⁻¹ * (2 * (binaryKL (expConnProb 1) (expConnProb c)).toReal) =
      (binaryKL (expConnProb 1) (expConnProb c)).toReal by ring,
    abs_of_nonneg ENNReal.toReal_nonneg]
  exact (entrbd2KernelMin_one_small.1.trans_le (by norm_num)).trans_le
    entrbd2KernelMin_one_small.2

end MinKernelCounterexample

end Papers.arxiv_2607_12459
