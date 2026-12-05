module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Wu, "Approximate Counting for Mixed
   $p$-Spin Glasses in Weak External Fields via Cluster Expansion", arXiv:2610.37630,
   https://arxiv.org/abs/2610.37630v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_37630.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entropy Comparison, Second-Moment Threshold, Parameter Bounds, and Disorder Witnesses

Formalization under standard Lean axioms of Section 1.1–1.2 (`subsec:model`, `subsec:problem`) and
the subcritical comparison constants of Section 2.2 and 5.2 of Qiang Wu, *"Approximate Counting for
Mixed $p$-Spin Glasses in Weak External Fields via Cluster Expansion"* (`arXiv:2610.37630v1`):

- **Sign entropy and structure function**: continuity, derivatives, strict monotonicity on $[0, 1]$,
  and quadratic lower bound $x^2 / 2 \le I(x)$ on $[-1, 1]$ (`sq_div_two_le_signEntropy`);
  positivity and upper bound $\xi(x) \le x^2 \xi(1)$ of `structureFun`.
- **Second-moment threshold**: sandwich $0 < (2\xi(1))^{-1} \le \beta_{\mathrm f}^2 \le
  \log 2 / \xi(1)$, strict subcritical domination $\beta^2 \xi(x) < I(x)$ on $(0, 1]$
  (`sq_mul_structureFun_lt_signEntropy`), uniform tilted ratio bound $\beta_+^2 \xi(x) \le
  \lambda_+ I(x)$ on $[-1, 1]$, and exact SK threshold $\beta_{\mathrm f}^2 = 1$
  (`secondMomentThresholdSq_eq_one_of_isSK`).
- **Hyperbolic, logarithmic, and subcritical constant bounds**: `log_cosh_le_sq_div_two`,
  `abs_tanh_le_abs`, `abs_log_one_add_le_two_mul_abs`, `half_mul_le_log_one_add`,
  `abs_exp_div_sub_one_le_of_abs_sub_log_le`, and positivity/range bounds on $\beta_+$, $\theta$,
  $\lambda_+$, $C_+$, $s$, and $c$.
- **Intended-domain witnesses**: concrete SK (`skOrders`) and pure $3$-spin (`threeSpinOrders`)
  models together with standard Gaussian `IsIIDDisorder` + `InWeakFieldRegime` witnesses for all
  $N \ge P$.

## Main declarations

- `Papers.arxiv_2610_37630.sq_div_two_le_signEntropy`,
  `Papers.arxiv_2610_37630.strictMonoOn_signEntropy`,
  `Papers.arxiv_2610_37630.one_div_two_mul_structureFun_le_secondMomentThresholdSq`,
  `Papers.arxiv_2610_37630.secondMomentThresholdSq_le_log_two_div`,
  `Papers.arxiv_2610_37630.sq_mul_structureFun_lt_signEntropy`,
  `Papers.arxiv_2610_37630.sq_mul_structureFun_le_ratio_mul_signEntropy`,
  `Papers.arxiv_2610_37630.secondMomentThresholdSq_eq_one_of_isSK`,
  `Papers.arxiv_2610_37630.abs_exp_div_sub_one_le_of_abs_sub_log_le`,
  `Papers.arxiv_2610_37630.skOrders`, `Papers.arxiv_2610_37630.threeSpinOrders`,
  `Papers.arxiv_2610_37630.isSymmetricUnitVariance_gaussianReal`,
  `Papers.arxiv_2610_37630.isIIDDisorder_pi`.

## Source correspondence

- `main.tex` (`arXiv:2610.37630v1`):
  - Section 1.1 (`\label{subsec:model}`, L93–106): `sq_div_two_le_signEntropy`,
    `one_div_two_mul_structureFun_le_secondMomentThresholdSq`,
    `secondMomentThresholdSq_le_log_two_div`, `sq_mul_structureFun_lt_signEntropy`,
    `secondMomentThresholdSq_eq_one_of_isSK`.
  - Section 1.2 (`\label{subsec:problem}`, `\eqref{eq:log-to-relative}`):
    `abs_exp_div_sub_one_le_of_abs_sub_log_le`.
  - Section 2.2 & 5.2 (`\eqref{eq:algorithm-temperature-constants}`,
    `\eqref{eq:algorithm-mass-constant}`, `\eqref{eq:lower-tail-constants}`):
    `tempRatio_mem_Ioo`, `thresholdRatio_mem_Ioo`, `three_lt_massBoundConst`,
    `lowerTailExp_pos`, `lowerTailCutoff_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_37630

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators

section EntropyAndThreshold

@[simp]
lemma signEntropy_zero : signEntropy 0 = 0 := by
  simp [signEntropy_def]

lemma signEntropy_neg (x : ℝ) : signEntropy (-x) = signEntropy x := by
  rw [signEntropy_def, signEntropy_def]
  ring_nf

@[simp]
lemma signEntropy_one : signEntropy 1 = Real.log 2 := by
  rw [signEntropy_def]
  norm_num

@[simp]
lemma signEntropy_neg_one : signEntropy (-1) = Real.log 2 := by
  rw [signEntropy_neg, signEntropy_one]

lemma continuousOn_signEntropy : ContinuousOn signEntropy (Set.Icc (-1) 1) := by
  refine Continuous.continuousOn ?_
  have h1 : Continuous fun x : ℝ ↦ ((1 + x) / 2) * Real.log (1 + x) := by
    have hadd : Continuous fun x : ℝ ↦ 1 + x := continuous_const.add continuous_id
    refine ((Real.continuous_mul_log.comp hadd).div_const 2).congr fun x ↦ ?_
    simp only [Function.comp_apply]
    ring
  have h2 : Continuous fun x : ℝ ↦ ((1 - x) / 2) * Real.log (1 - x) := by
    have hsub : Continuous fun x : ℝ ↦ 1 - x := continuous_const.sub continuous_id
    refine ((Real.continuous_mul_log.comp hsub).div_const 2).congr fun x ↦ ?_
    simp only [Function.comp_apply]
    ring
  rw [show signEntropy = fun x : ℝ ↦ ((1 + x) / 2) * Real.log (1 + x) +
    ((1 - x) / 2) * Real.log (1 - x) from funext signEntropy_def]
  exact h1.add h2

lemma hasDerivAt_signEntropy {x : ℝ} (hx0 : -1 < x) (hx1 : x < 1) :
    HasDerivAt signEntropy ((Real.log (1 + x) - Real.log (1 - x)) / 2) x := by
  have h1p : 0 < 1 + x := by linarith
  have h1m : 0 < 1 - x := by linarith
  have d1 : HasDerivAt (fun t : ℝ ↦ (1 + t) / 2) (1 / 2) x := by
    simpa using ((hasDerivAt_id x).const_add 1).div_const 2
  have d2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) ((1 + x)⁻¹) x := by
    simpa using ((hasDerivAt_id x).const_add 1).log h1p.ne'
  have d3 : HasDerivAt (fun t : ℝ ↦ (1 - t) / 2) ((0 - 1) / 2) x :=
    ((hasDerivAt_const x 1).sub (hasDerivAt_id' x)).div_const 2
  have d4 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) ((0 - 1) / (1 - x)) x :=
    ((hasDerivAt_const x 1).sub (hasDerivAt_id' x)).log h1m.ne'
  have hsum := (d1.mul d2).add (d3.mul d4)
  have hval : (1 / 2) * Real.log (1 + x) + ((1 + x) / 2) * (1 + x)⁻¹ +
      (((0 - 1) / 2) * Real.log (1 - x) + ((1 - x) / 2) * ((0 - 1) / (1 - x))) =
      (Real.log (1 + x) - Real.log (1 - x)) / 2 := by
    field_simp [h1p.ne', h1m.ne']
    ring
  rw [show signEntropy = fun t : ℝ ↦ ((1 + t) / 2) * Real.log (1 + t) +
    ((1 - t) / 2) * Real.log (1 - t) from funext signEntropy_def, ← hval]
  exact hsum

private lemma hasDerivAt_signEntropy_deriv {x : ℝ} (hx0 : -1 < x) (hx1 : x < 1) :
    HasDerivAt (fun t : ℝ ↦ (Real.log (1 + t) - Real.log (1 - t)) / 2)
      (1 / (1 - x ^ 2)) x := by
  have h1p : 0 < 1 + x := by linarith
  have h1m : 0 < 1 - x := by linarith
  have h1mx : 1 - x ^ 2 ≠ 0 := by nlinarith
  have d1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) ((1 + x)⁻¹) x := by
    simpa using ((hasDerivAt_id x).const_add 1).log h1p.ne'
  have d2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) ((0 - 1) / (1 - x)) x :=
    ((hasDerivAt_const x 1).sub (hasDerivAt_id' x)).log h1m.ne'
  have hd := (d1.sub d2).div_const 2
  have hval : ((1 + x)⁻¹ - (0 - 1) / (1 - x)) / 2 = 1 / (1 - x ^ 2) := by
    field_simp [h1p.ne', h1m.ne', h1mx]
    ring
  rwa [hval] at hd

private lemma signEntropy_deriv_ge_self {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    x ≤ (Real.log (1 + x) - Real.log (1 - x)) / 2 := by
  let g : ℝ → ℝ := fun t ↦ (Real.log (1 + t) - Real.log (1 - t)) / 2 - t
  have hcont : ContinuousOn g (Set.Icc 0 x) := by
    refine ContinuousOn.sub ?_ continuousOn_id
    refine ContinuousOn.div_const (ContinuousOn.sub ?_ ?_) 2
    · exact ContinuousOn.log (by fun_prop) fun t ht ↦ by linarith [ht.1]
    · exact ContinuousOn.log (by fun_prop) fun t ht ↦ by linarith [ht.2]
  have hmono : MonotoneOn g (Set.Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hcont (fun t ht ↦ ?_) fun t ht ↦ ?_
    · rw [interior_Icc] at ht
      exact ((hasDerivAt_signEntropy_deriv (by linarith [ht.1])
        (by linarith [ht.2])).sub (hasDerivAt_id t)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      have hd : HasDerivAt g (1 / (1 - t ^ 2) - 1) t :=
        (hasDerivAt_signEntropy_deriv (by linarith [ht.1])
          (by linarith [ht.2])).sub (hasDerivAt_id t)
      rw [hd.deriv]
      have h1mt : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      rw [sub_nonneg, one_le_div h1mt]
      nlinarith [sq_nonneg t]
  have h0 : g 0 ≤ g x := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  simp only [g, add_zero, Real.log_one, sub_zero, sub_self, zero_div] at h0
  linarith

private lemma one_lt_two_mul_log_two : (1 : ℝ) < 2 * Real.log 2 := by
  have hhalf : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
    have h := Real.add_one_lt_exp (by norm_num : -(1 / 2 : ℝ) ≠ 0)
    linarith
  have hquarter : (1 / 4 : ℝ) < Real.exp (-1) := by
    have hsq : (1 / 2 : ℝ) ^ 2 < Real.exp (-(1 / 2 : ℝ)) ^ 2 :=
      pow_lt_pow_left₀ hhalf (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at hsq
    norm_num at hsq
    exact hsq
  have hexp1 : Real.exp 1 < 4 := by
    rw [Real.exp_neg] at hquarter
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    have hmul := mul_lt_mul_of_pos_right hquarter hpos
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    linarith
  have hlog4 : 1 < Real.log 4 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp1
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  linarith

/-- Quadratic lower bound $x^2 / 2 \le I(x)$ for all $x \in [-1, 1]$. -/
theorem sq_div_two_le_signEntropy {x : ℝ} (hx0 : -1 ≤ x) (hx1 : x ≤ 1) :
    x ^ 2 / 2 ≤ signEntropy x := by
  suffices h : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → y ^ 2 / 2 ≤ signEntropy y by
    rcases le_total 0 x with hx | hx
    · exact h x hx hx1
    · simpa [signEntropy_neg] using h (-x) (neg_nonneg.mpr hx) (neg_le.mpr hx0)
  intro y hy0 hy1
  rcases eq_or_lt_of_le hy1 with rfl | hy1_lt
  · rw [signEntropy_one]
    linarith [one_lt_two_mul_log_two]
  · let f : ℝ → ℝ := fun t ↦ signEntropy t - t ^ 2 / 2
    have hcont : ContinuousOn f (Set.Icc 0 y) :=
      (continuousOn_signEntropy.mono (Set.Icc_subset_Icc (by norm_num) hy1)).sub (by fun_prop)
    have hmono : MonotoneOn f (Set.Icc 0 y) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 y) hcont (fun t ht ↦ ?_) fun t ht ↦ ?_
      · rw [interior_Icc] at ht
        have hd : HasDerivAt f ((Real.log (1 + t) - Real.log (1 - t)) / 2 - t) t :=
          (hasDerivAt_signEntropy (by linarith [ht.1]) (by linarith [ht.2])).sub
            (by simpa using (hasDerivAt_pow 2 t).div_const 2)
        exact hd.differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at ht
        have hd : HasDerivAt f ((Real.log (1 + t) - Real.log (1 - t)) / 2 - t) t :=
          (hasDerivAt_signEntropy (by linarith [ht.1]) (by linarith [ht.2])).sub
            (by simpa using (hasDerivAt_pow 2 t).div_const 2)
        rw [hd.deriv]
        linarith [signEntropy_deriv_ge_self ht.1.le (by linarith [ht.2])]
    have h0 : f 0 ≤ f y := hmono ⟨le_rfl, hy0⟩ ⟨hy0, le_rfl⟩ hy0
    simp only [f, signEntropy_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, sub_self] at h0
    linarith

/-- Strict monotonicity of the sign entropy $I(x)$ on $[0, 1]$. -/
theorem strictMonoOn_signEntropy : StrictMonoOn signEntropy (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (continuousOn_signEntropy.mono (Set.Icc_subset_Icc (by norm_num) le_rfl)) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_signEntropy (by linarith [hx.1]) hx.2).deriv]
  have h1p : 0 < 1 + x := by linarith [hx.1]
  have h1m : 0 < 1 - x := by linarith [hx.2]
  have hlt : Real.log (1 - x) < Real.log (1 + x) :=
    Real.log_lt_log h1m (by linarith [hx.1])
  linarith

lemma signEntropy_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) : 0 < signEntropy x := by
  have h := strictMonoOn_signEntropy ⟨le_rfl, zero_le_one⟩ ⟨hx0.le, hx1⟩ hx0
  simpa using h

lemma signEntropy_nonneg {x : ℝ} (hx0 : -1 ≤ x) (hx1 : x ≤ 1) : 0 ≤ signEntropy x :=
  (by positivity : 0 ≤ x ^ 2 / 2).trans (sq_div_two_le_signEntropy hx0 hx1)

lemma signEntropy_le_log_two {x : ℝ} (hx0 : -1 ≤ x) (hx1 : x ≤ 1) :
    signEntropy x ≤ Real.log 2 := by
  have habs : |x| ≤ 1 := abs_le.mpr ⟨hx0, hx1⟩
  have heq : signEntropy x = signEntropy |x| := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, signEntropy_neg]
  rw [heq, ← signEntropy_one]
  rcases eq_or_lt_of_le habs with h1 | hlt
  · rw [h1]
  · exact (strictMonoOn_signEntropy ⟨abs_nonneg x, habs⟩ ⟨zero_le_one, le_rfl⟩ hlt).le

lemma structureFun_pos (M : MixedSpinOrders) {x : ℝ} (hx : 0 < x) :
    0 < structureFun M x := by
  rw [structureFun_def]
  exact Finset.sum_pos (fun p hp ↦ div_pos (mul_pos (sq_pos_of_pos (M.coeff_pos p hp))
    (pow_pos hx p)) (Nat.cast_pos.mpr (Nat.factorial_pos p))) M.orders_nonempty

lemma structureFun_nonneg (M : MixedSpinOrders) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ structureFun M x := by
  rw [structureFun_def]
  exact Finset.sum_nonneg fun p _ ↦ by positivity

@[simp]
lemma structureFun_zero (M : MixedSpinOrders) : structureFun M 0 = 0 := by
  rw [structureFun_def]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hp0 : p ≠ 0 := by have := M.two_le_order p hp; omega
  simp [zero_pow hp0]

lemma structureFun_le_sq_mul (M : MixedSpinOrders) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    structureFun M x ≤ x ^ 2 * structureFun M 1 := by
  rw [structureFun_def, structureFun_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hp2 : 2 ≤ p := M.two_le_order p hp
  have hxp : x ^ p ≤ x ^ 2 := pow_le_pow_of_le_one hx0 hx1 hp2
  have hcoef : 0 ≤ (M.coeff p) ^ 2 / (p.factorial : ℝ) := by positivity
  calc (M.coeff p) ^ 2 * x ^ p / (p.factorial : ℝ)
      = ((M.coeff p) ^ 2 / (p.factorial : ℝ)) * x ^ p := by ring
    _ ≤ ((M.coeff p) ^ 2 / (p.factorial : ℝ)) * x ^ 2 :=
        mul_le_mul_of_nonneg_left hxp hcoef
    _ = x ^ 2 * ((M.coeff p) ^ 2 * 1 ^ p / (p.factorial : ℝ)) := by ring

lemma structureFun_abs_ge (M : MixedSpinOrders) (x : ℝ) :
    structureFun M x ≤ structureFun M |x| := by
  rw [structureFun_def, structureFun_def]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_abs_self (x ^ p) |>.trans_eq (abs_pow x p)) (sq_nonneg _))
    (Nat.cast_nonneg _)

/-- Lower bound $\frac{1}{2\xi(1)} \le \beta_{\mathrm f}^2$ on the second-moment threshold. -/
theorem one_div_two_mul_structureFun_le_secondMomentThresholdSq (M : MixedSpinOrders) :
    1 / (2 * structureFun M 1) ≤ secondMomentThresholdSq M := by
  rw [secondMomentThresholdSq_def]
  refine le_csInf ⟨signEntropy 1 / structureFun M 1, 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩ ?_
  rintro _ ⟨x, ⟨hx0, hx1⟩, rfl⟩
  have hI : x ^ 2 / 2 ≤ signEntropy x := sq_div_two_le_signEntropy (by linarith) hx1
  have hxi_pos : 0 < structureFun M x := structureFun_pos M hx0
  have hxi1_pos : 0 < structureFun M 1 := structureFun_pos M zero_lt_one
  have hxi : structureFun M x ≤ x ^ 2 * structureFun M 1 := structureFun_le_sq_mul M hx0.le hx1
  rw [div_le_div_iff₀ (by positivity) hxi_pos]
  calc 1 * structureFun M x = structureFun M x := one_mul _
    _ ≤ x ^ 2 * structureFun M 1 := hxi
    _ = (x ^ 2 / 2) * (2 * structureFun M 1) := by ring
    _ ≤ signEntropy x * (2 * structureFun M 1) :=
        mul_le_mul_of_nonneg_right hI (by positivity)

/-- Strict positivity $0 < \beta_{\mathrm f}^2$ of the second-moment threshold. -/
theorem secondMomentThresholdSq_pos (M : MixedSpinOrders) :
    0 < secondMomentThresholdSq M := by
  have hxi1 : 0 < structureFun M 1 := structureFun_pos M zero_lt_one
  exact lt_of_lt_of_le (by positivity) (one_div_two_mul_structureFun_le_secondMomentThresholdSq M)

/-- Upper bound $\beta_{\mathrm f}^2 \le \frac{\log 2}{\xi(1)}$ on the second-moment threshold. -/
theorem secondMomentThresholdSq_le_log_two_div (M : MixedSpinOrders) :
    secondMomentThresholdSq M ≤ Real.log 2 / structureFun M 1 := by
  rw [secondMomentThresholdSq_def]
  have hbdd : BddBelow ((fun x : ℝ ↦ signEntropy x / structureFun M x) '' Set.Ioc 0 1) :=
    ⟨0, fun _ ⟨x, ⟨hx0, hx1⟩, hx⟩ ↦
      hx ▸ div_nonneg (signEntropy_nonneg (by linarith) hx1) (structureFun_nonneg M hx0.le)⟩
  calc sInf ((fun x : ℝ ↦ signEntropy x / structureFun M x) '' Set.Ioc 0 1)
      ≤ signEntropy 1 / structureFun M 1 :=
        csInf_le hbdd ⟨1, ⟨zero_lt_one, le_rfl⟩, rfl⟩
    _ = Real.log 2 / structureFun M 1 := by rw [signEntropy_one]

/-- Strict subcritical entropy comparison: for $\beta^2 < \beta_{\mathrm f}^2$ and $x \in (0, 1]$,
$\beta^2 \xi(x) < I(x)$. -/
theorem sq_mul_structureFun_lt_signEntropy (M : MixedSpinOrders) {β x : ℝ}
    (hβ : β ^ 2 < secondMomentThresholdSq M) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    β ^ 2 * structureFun M x < signEntropy x := by
  have hbdd : BddBelow ((fun y : ℝ ↦ signEntropy y / structureFun M y) '' Set.Ioc 0 1) :=
    ⟨0, fun _ ⟨y, ⟨hy0, hy1⟩, hy⟩ ↦
      hy ▸ div_nonneg (signEntropy_nonneg (by linarith) hy1) (structureFun_nonneg M hy0.le)⟩
  have hle : secondMomentThresholdSq M ≤ signEntropy x / structureFun M x := by
    rw [secondMomentThresholdSq_def]
    exact csInf_le hbdd ⟨x, ⟨hx0, hx1⟩, rfl⟩
  have hxi_pos : 0 < structureFun M x := structureFun_pos M hx0
  exact (lt_div_iff₀ hxi_pos).mp (hβ.trans_le hle)

/-- Uniform entropy comparison on $[-1, 1]$: for every $\beta_+ \in \mathbb R$,
$\beta_+^2 \xi(x) \le (\beta_+^2 / \beta_{\mathrm f}^2) I(x)$. -/
theorem sq_mul_structureFun_le_ratio_mul_signEntropy (M : MixedSpinOrders) (βp : ℝ)
    {x : ℝ} (hx0 : -1 ≤ x) (hx1 : x ≤ 1) :
    βp ^ 2 * structureFun M x ≤ (βp ^ 2 / secondMomentThresholdSq M) * signEntropy x := by
  have hbf_pos : 0 < secondMomentThresholdSq M := secondMomentThresholdSq_pos M
  have hbdd : BddBelow ((fun y : ℝ ↦ signEntropy y / structureFun M y) '' Set.Ioc 0 1) :=
    ⟨0, fun _ ⟨y, ⟨hy0, hy1⟩, hy⟩ ↦
      hy ▸ div_nonneg (signEntropy_nonneg (by linarith) hy1) (structureFun_nonneg M hy0.le)⟩
  have h_abs : structureFun M |x| ≤ signEntropy |x| / secondMomentThresholdSq M := by
    by_cases hx_zero : x = 0
    · subst hx_zero; simp
    · have habs_pos : 0 < |x| := abs_pos.mpr hx_zero
      have habs_le : |x| ≤ 1 := abs_le.mpr ⟨hx0, hx1⟩
      have hbf_le : secondMomentThresholdSq M ≤ signEntropy |x| / structureFun M |x| := by
        rw [secondMomentThresholdSq_def]
        exact csInf_le hbdd ⟨|x|, ⟨habs_pos, habs_le⟩, rfl⟩
      have hxi_pos : 0 < structureFun M |x| := structureFun_pos M habs_pos
      rw [le_div_iff₀ hxi_pos] at hbf_le
      rw [le_div_iff₀ hbf_pos, mul_comm]
      exact hbf_le
  have hxi_le : structureFun M x ≤ signEntropy x / secondMomentThresholdSq M := by
    calc structureFun M x ≤ structureFun M |x| := structureFun_abs_ge M x
      _ ≤ signEntropy |x| / secondMomentThresholdSq M := h_abs
      _ = signEntropy x / secondMomentThresholdSq M := by
          rcases le_total 0 x with hx | hx
          · rw [abs_of_nonneg hx]
          · rw [abs_of_nonpos hx, signEntropy_neg]
  calc βp ^ 2 * structureFun M x
      ≤ βp ^ 2 * (signEntropy x / secondMomentThresholdSq M) :=
        mul_le_mul_of_nonneg_left hxi_le (sq_nonneg βp)
    _ = (βp ^ 2 / secondMomentThresholdSq M) * signEntropy x := by ring

lemma structureFun_of_isSK {M : MixedSpinOrders} (hM : M.IsSK) (x : ℝ) :
    structureFun M x = x ^ 2 / 2 := by
  rw [MixedSpinOrders.isSK_iff] at hM
  rw [structureFun_def, hM.1, Finset.sum_singleton, hM.2]
  norm_num

private lemma signEntropy_le_sq_div_two_mul_one_sub_sq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    signEntropy x ≤ (x ^ 2 / 2) / (1 - x ^ 2) := by
  have h1mx : 0 < 1 - x ^ 2 := by nlinarith
  have hd_bound : ∀ t ∈ Set.Icc 0 x,
      (Real.log (1 + t) - Real.log (1 - t)) / 2 ≤ t / (1 - x ^ 2) := fun t ht ↦ by
    let g : ℝ → ℝ := fun u ↦ u / (1 - x ^ 2) - (Real.log (1 + u) - Real.log (1 - u)) / 2
    have hcont_g : ContinuousOn g (Set.Icc 0 t) := by
      refine ContinuousOn.sub (continuousOn_id.div_const _) ?_
      refine ContinuousOn.div_const (ContinuousOn.sub ?_ ?_) 2
      · exact ContinuousOn.log (by fun_prop) fun u hu ↦ by linarith [hu.1]
      · exact ContinuousOn.log (by fun_prop) fun u hu ↦ by linarith [hu.2, ht.2]
    have hd_g : ∀ u ∈ interior (Set.Icc 0 t),
        HasDerivAt g (1 / (1 - x ^ 2) - 1 / (1 - u ^ 2)) u := fun u hu ↦ by
      rw [interior_Icc] at hu
      have hdu : HasDerivAt (fun v : ℝ ↦ v / (1 - x ^ 2)) (1 / (1 - x ^ 2)) u := by
        simpa using (hasDerivAt_id' u).div_const (1 - x ^ 2)
      exact hdu.sub (hasDerivAt_signEntropy_deriv (by linarith [hu.1])
        (by linarith [hu.2, ht.2]))
    have hmono_g : MonotoneOn g (Set.Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont_g
        (fun u hu ↦ (hd_g u hu).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
      rw [(hd_g u hu).deriv]
      rw [interior_Icc] at hu
      have hle_den : 1 - x ^ 2 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2, ht.2]
      exact sub_nonneg.mpr (one_div_le_one_div_of_le h1mx hle_den)
    have h0 := hmono_g ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
    simp only [g, zero_div, add_zero, Real.log_one, sub_zero, sub_self] at h0
    linarith
  let F : ℝ → ℝ := fun t ↦ (t ^ 2 / 2) / (1 - x ^ 2) - signEntropy t
  have hcont_F : ContinuousOn F (Set.Icc 0 x) :=
    (Continuous.continuousOn (by fun_prop)).sub
      (continuousOn_signEntropy.mono (Set.Icc_subset_Icc (by norm_num) hx1.le))
  have hmono_F : MonotoneOn F (Set.Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hcont_F (fun t ht ↦ ?_) fun t ht ↦ ?_
    · rw [interior_Icc] at ht
      have hd : HasDerivAt F (t / (1 - x ^ 2) - (Real.log (1 + t) - Real.log (1 - t)) / 2) t :=
        ((by simpa using (hasDerivAt_pow 2 t).div_const 2 :
          HasDerivAt (fun u ↦ u ^ 2 / 2) t t).div_const (1 - x ^ 2)).sub
          (hasDerivAt_signEntropy (by linarith [ht.1]) (by linarith [ht.2]))
      exact hd.differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      have hd : HasDerivAt F (t / (1 - x ^ 2) - (Real.log (1 + t) - Real.log (1 - t)) / 2) t :=
        ((by simpa using (hasDerivAt_pow 2 t).div_const 2 :
          HasDerivAt (fun u ↦ u ^ 2 / 2) t t).div_const (1 - x ^ 2)).sub
          (hasDerivAt_signEntropy (by linarith [ht.1]) (by linarith [ht.2]))
      rw [hd.deriv]
      linarith [hd_bound t ⟨ht.1.le, ht.2.le⟩]
  have h0 := hmono_F ⟨le_rfl, hx0.le⟩ ⟨hx0.le, le_rfl⟩ hx0.le
  simp only [F, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    signEntropy_zero, sub_self] at h0
  linarith

/-- For the Sherrington–Kirkpatrick model ($\mathcal P = \{2\}$, $a_2 = 1$),
$\beta_{\mathrm f}^2 = 1$. -/
theorem secondMomentThresholdSq_eq_one_of_isSK {M : MixedSpinOrders} (hM : M.IsSK) :
    secondMomentThresholdSq M = 1 := by
  have hle : secondMomentThresholdSq M ≤ 1 := by
    have hbdd : BddBelow ((fun y : ℝ ↦ signEntropy y / structureFun M y) '' Set.Ioc 0 1) :=
      ⟨0, fun _ ⟨y, ⟨hy0, hy1⟩, hy⟩ ↦
        hy ▸ div_nonneg (signEntropy_nonneg (by linarith) hy1) (structureFun_nonneg M hy0.le)⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set x : ℝ := min (1 / 2 : ℝ) (Real.sqrt (ε / (1 + ε)))
    have hx_pos : 0 < x := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
    have hx12 : x ≤ 1 / 2 := min_le_left _ _
    have hx1_lt : x < 1 := hx12.trans_lt (by norm_num)
    have hinf : secondMomentThresholdSq M ≤ signEntropy x / structureFun M x := by
      rw [secondMomentThresholdSq_def]
      exact csInf_le hbdd ⟨x, ⟨hx_pos, hx1_lt.le⟩, rfl⟩
    have h1mx_pos : 0 < 1 - x ^ 2 := by nlinarith
    have hupper : signEntropy x / structureFun M x ≤ 1 / (1 - x ^ 2) := by
      rw [structureFun_of_isSK hM, div_le_div_iff₀ (by positivity : 0 < x ^ 2 / 2) h1mx_pos]
      have h :=
        (le_div_iff₀ h1mx_pos).mp (signEntropy_le_sq_div_two_mul_one_sub_sq hx_pos hx1_lt)
      linarith
    have hx_sq : x ^ 2 ≤ ε / (1 + ε) := by
      calc x ^ 2 ≤ Real.sqrt (ε / (1 + ε)) ^ 2 :=
            pow_le_pow_left₀ hx_pos.le (min_le_right _ _) 2
        _ = ε / (1 + ε) := Real.sq_sqrt (by positivity)
    have hbound : 1 / (1 - x ^ 2) ≤ 1 + ε := by
      rw [div_le_iff₀ h1mx_pos]
      have h1 : x ^ 2 * (1 + ε) ≤ ε := (le_div_iff₀ (by positivity)).mp hx_sq
      linarith
    exact hinf.trans (hupper.trans hbound)
  have hge : 1 ≤ secondMomentThresholdSq M := by
    rw [secondMomentThresholdSq_def]
    refine le_csInf ⟨signEntropy 1 / structureFun M 1, 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩ ?_
    rintro _ ⟨x, ⟨hx0, hx1⟩, rfl⟩
    change 1 ≤ signEntropy x / structureFun M x
    rw [structureFun_of_isSK hM, le_div_iff₀ (by positivity), one_mul]
    exact sq_div_two_le_signEntropy (by linarith) hx1
  exact le_antisymm hle hge

end EntropyAndThreshold

section ElementaryAndParameterBounds

/-- Relative-accuracy conversion (`\eqref{eq:log-to-relative}`): if $Z > 0$, $\eta > 0$, and
$|\widehat L_N - \log Z| \le \log(1 + \eta)$, then
$\frac{1}{1 + \eta} \le \frac{\exp(\widehat L_N)}{Z} \le 1 + \eta$ and
$\left|\frac{\exp(\widehat L_N)}{Z} - 1\right| \le \eta$. -/
theorem abs_exp_div_sub_one_le_of_abs_sub_log_le {Z L η : ℝ} (hZ : 0 < Z) (hη : 0 < η)
    (hL : |L - Real.log Z| ≤ Real.log (1 + η)) :
    (1 + η)⁻¹ ≤ Real.exp L / Z ∧ Real.exp L / Z ≤ 1 + η ∧ |Real.exp L / Z - 1| ≤ η := by
  have h1pη : 0 < 1 + η := by linarith
  obtain ⟨hlo, hhi⟩ := abs_le.mp hL
  have hratio_eq : Real.exp L / Z = Real.exp (L - Real.log Z) := by
    rw [Real.exp_sub, Real.exp_log hZ]
  have hlo' : (1 + η)⁻¹ ≤ Real.exp L / Z := by
    rw [hratio_eq, ← Real.exp_log (inv_pos.mpr h1pη)]
    exact Real.exp_le_exp.mpr (by rw [Real.log_inv]; linarith)
  have hhi' : Real.exp L / Z ≤ 1 + η := by
    rw [hratio_eq, ← Real.exp_log h1pη]
    exact Real.exp_le_exp.mpr hhi
  refine ⟨hlo', hhi', abs_le.mpr ⟨?_, by linarith⟩⟩
  have hinv : 1 - η ≤ (1 + η)⁻¹ := by
    rw [← one_div, le_div_iff₀ h1pη]
    nlinarith [sq_nonneg η]
  linarith

/-- For $|x| \le 1/2$, $|\log(1 + x)| \le 2|x|$. -/
lemma abs_log_one_add_le_two_mul_abs {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x)| ≤ 2 * |x| := by
  obtain ⟨hx_lo, hx_hi⟩ := abs_le.mp hx
  have h1px : 0 < 1 + x := by linarith
  rcases le_total 0 x with hx0 | hx0
  · rw [abs_of_nonneg (Real.log_nonneg (by linarith)), abs_of_nonneg hx0]
    linarith [Real.log_le_sub_one_of_pos h1px]
  · rw [abs_of_nonpos (Real.log_nonpos h1px.le (by linarith)), abs_of_nonpos hx0]
    suffices hexp : Real.exp (2 * x) ≤ 1 + x by
      have hlog := Real.log_le_log (Real.exp_pos _) hexp
      rw [Real.log_exp] at hlog
      linarith
    let φ : ℝ → ℝ := fun u ↦ Real.exp u - (1 + u + u ^ 2 / 2)
    have hd_φ : ∀ u : ℝ, HasDerivAt φ (Real.exp u - (1 + u)) u := fun u ↦ by
      have h1 := (hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id' u)
      have h2 := (hasDerivAt_pow 2 u).div_const 2
      have hq := (Real.hasDerivAt_exp u).sub (h1.add h2)
      have hval :
          Real.exp u - (0 + 1 + ((2 : ℕ) : ℝ) * u ^ (2 - 1) / 2) = Real.exp u - (1 + u) := by
        push_cast; ring
      rw [hval] at hq
      exact hq.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun t ↦ by simp [φ]))
    have hmono : MonotoneOn φ (Set.Icc (2 * x) 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc (2 * x) 0)
        (Continuous.continuousOn (by fun_prop))
        (fun u _ ↦ (hd_φ u).differentiableAt.differentiableWithinAt) fun u _ ↦ ?_
      rw [(hd_φ u).deriv]
      linarith [Real.add_one_le_exp u]
    have h2x_le : 2 * x ≤ 0 := by linarith
    have hle0 : φ (2 * x) ≤ φ 0 := hmono ⟨le_rfl, h2x_le⟩ ⟨h2x_le, le_rfl⟩ h2x_le
    dsimp [φ] at hle0
    rw [Real.exp_zero] at hle0
    nlinarith [hle0]

/-- For $\eta \in (0, 1)$, $\eta / 2 \le \log(1 + \eta)$ and $\log(1 + \eta) < 1$. -/
lemma half_mul_le_log_one_add {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    η / 2 ≤ Real.log (1 + η) ∧ Real.log (1 + η) < 1 := by
  refine ⟨?_, ?_⟩
  · have h1p : 0 < 1 + η := by linarith
    have hbound : 1 - (1 + η)⁻¹ ≤ Real.log (1 + η) := by
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1p)
      rw [Real.log_inv] at h; linarith
    have hrat : η / 2 ≤ 1 - (1 + η)⁻¹ := by
      rw [le_sub_iff_add_le, ← one_div]
      field_simp [h1p.ne']
      nlinarith
    exact hrat.trans hbound
  · have hlog2 : Real.log (1 + η) < Real.log 2 := Real.log_lt_log (by linarith) (by linarith)
    have h2lt : Real.log 2 < 1 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log two_pos (by linarith [Real.add_one_lt_exp one_ne_zero])
    exact hlog2.trans h2lt

private lemma hasDerivAt_cosh_real (x : ℝ) : HasDerivAt Real.cosh (Real.sinh x) x := by
  have hd := ((Real.hasDerivAt_exp x).add ((hasDerivAt_id' x).neg).exp).div_const 2
  have hval : (Real.exp x + Real.exp ((-fun x : ℝ ↦ x) x) * -1) / 2 = Real.sinh x := by
    simp only [Pi.neg_apply, Real.sinh_eq]; ring
  rw [hval] at hd
  exact hd.congr_of_eventuallyEq
    (Filter.EventuallyEq.of_eq (funext fun t ↦ by simp [Real.cosh_eq]))

private lemma hasDerivAt_sinh_real (x : ℝ) : HasDerivAt Real.sinh (Real.cosh x) x := by
  have hd := ((Real.hasDerivAt_exp x).sub ((hasDerivAt_id' x).neg).exp).div_const 2
  have hval : (Real.exp x - Real.exp ((-fun x : ℝ ↦ x) x) * -1) / 2 = Real.cosh x := by
    simp only [Pi.neg_apply, Real.cosh_eq]; ring
  rw [hval] at hd
  exact hd.congr_of_eventuallyEq
    (Filter.EventuallyEq.of_eq (funext fun t ↦ by simp [Real.sinh_eq]))

private lemma sinh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rw [Real.sinh_eq]
  have hle : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma tanh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (sinh_nonneg_of_nonneg hx) (Real.cosh_pos x).le

private lemma sinh_le_mul_cosh {u : ℝ} (hu : 0 ≤ u) : Real.sinh u ≤ u * Real.cosh u := by
  let h1 : ℝ → ℝ := fun s ↦ s * Real.cosh s - Real.sinh s
  have hd_h1 : ∀ s : ℝ, HasDerivAt h1 (s * Real.sinh s) s := fun s ↦ by
    have hs := ((hasDerivAt_id' s).mul (hasDerivAt_cosh_real s)).sub (hasDerivAt_sinh_real s)
    have hval : 1 * Real.cosh s + s * Real.sinh s - Real.cosh s = s * Real.sinh s := by ring
    rwa [hval] at hs
  have hm1 : MonotoneOn h1 (Set.Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (Continuous.continuousOn (by fun_prop))
      (fun s _ ↦ (hd_h1 s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rw [(hd_h1 s).deriv]
    exact mul_nonneg hs.1.le (sinh_nonneg_of_nonneg hs.1.le)
  have h0 := hm1 ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
  simp only [h1, zero_mul, Real.sinh_zero, sub_self] at h0
  linarith

/-- Sub-Gaussian cosh bound $\log \cosh y \le y^2 / 2$ for all $y \in \mathbb R$. -/
lemma log_cosh_le_sq_div_two (y : ℝ) : Real.log (Real.cosh y) ≤ y ^ 2 / 2 := by
  suffices h : ∀ u : ℝ, 0 ≤ u → Real.log (Real.cosh u) ≤ u ^ 2 / 2 by
    rcases le_total 0 y with hy | hy
    · exact h y hy
    · simpa [Real.cosh_neg] using h (-y) (neg_nonneg.mpr hy)
  intro u hu
  let f : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - Real.log (Real.cosh t)
  have hd_f : ∀ t : ℝ, HasDerivAt f (t - Real.tanh t) t := fun t ↦ by
    have hc : HasDerivAt (fun s ↦ Real.log (Real.cosh s)) (Real.tanh t) t := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact (hasDerivAt_cosh_real t).log (Real.cosh_pos t).ne'
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      simpa using (hasDerivAt_pow 2 t).div_const 2
    exact hp.sub hc
  have hmono : MonotoneOn f (Set.Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (Continuous.continuousOn (Continuous.sub (by fun_prop)
        (Real.continuous_cosh.log fun t ↦ (Real.cosh_pos t).ne')))
      (fun t _ ↦ (hd_f t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hd_f t).deriv, sub_nonneg, Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos t)]
    exact sinh_le_mul_cosh ht.1.le
  have h0 := hmono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
  simp only [f, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    Real.cosh_zero, Real.log_one, sub_self] at h0
  linarith

/-- Hyperbolic tangent bounds $|\tanh y| \le |y|$ and $|\tanh y| < 1$ for all $y \in \mathbb R$. -/
lemma abs_tanh_le_abs_and_lt_one (y : ℝ) : |Real.tanh y| ≤ |y| ∧ |Real.tanh y| < 1 := by
  refine ⟨?_, ?_⟩
  · suffices h : ∀ u : ℝ, 0 ≤ u → Real.tanh u ≤ u by
      rcases le_total 0 y with hy | hy
      · rw [abs_of_nonneg (tanh_nonneg_of_nonneg hy), abs_of_nonneg hy]
        exact h y hy
      · have hneg : 0 ≤ -y := neg_nonneg.mpr hy
        rw [← abs_neg, ← Real.tanh_neg, abs_of_nonneg (tanh_nonneg_of_nonneg hneg),
          abs_of_nonpos hy]
        exact h (-y) hneg
    intro u hu
    rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos u)]
    exact sinh_le_mul_cosh hu
  · rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos y),
      div_lt_one (Real.cosh_pos y)]
    rw [Real.sinh_eq, Real.cosh_eq, abs_lt]
    constructor <;> linarith [Real.exp_pos y, Real.exp_pos (-y)]

lemma tanh_realArctanh {y : ℝ} (hy0 : -1 < y) (hy1 : y < 1) :
    Real.tanh (realArctanh y) = y := by
  have h1p : 0 < 1 + y := by linarith
  have h1m : 0 < 1 - y := by linarith
  have hrat_pos : 0 < (1 + y) / (1 - y) := div_pos h1p h1m
  set s : ℝ := Real.sqrt ((1 + y) / (1 - y))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hrat_pos
  have h_art : realArctanh y = Real.log s := by
    rw [realArctanh_def]
    dsimp [s]
    rw [Real.log_sqrt hrat_pos.le]
  have hs_sq : s ^ 2 * (1 - y) = 1 + y := by
    dsimp [s]
    rw [Real.sq_sqrt hrat_pos.le, div_mul_cancel₀ _ h1m.ne']
  rw [h_art, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg,
    Real.exp_log hs_pos]
  field_simp [hs_pos.ne']
  nlinarith [hs_sq]

lemma compBeta_bounds {M : MixedSpinOrders} {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (hsq : β₀ ^ 2 < secondMomentThresholdSq M) :
    0 < compBeta M β₀ ∧ β₀ < compBeta M β₀ ∧ (compBeta M β₀) ^ 2 < secondMomentThresholdSq M := by
  have hbf_pos : 0 < secondMomentThresholdSq M := secondMomentThresholdSq_pos M
  have hlt : β₀ < Real.sqrt (secondMomentThresholdSq M) :=
    (Real.lt_sqrt hβ₀.le).mpr hsq
  have hc1 : β₀ < compBeta M β₀ := by rw [compBeta_def]; linarith
  have hc2 : compBeta M β₀ < Real.sqrt (secondMomentThresholdSq M) := by
    rw [compBeta_def]; linarith
  have hc0 : 0 < compBeta M β₀ := hβ₀.trans hc1
  refine ⟨hc0, hc1, ?_⟩
  calc (compBeta M β₀) ^ 2 < (Real.sqrt (secondMomentThresholdSq M)) ^ 2 :=
        pow_lt_pow_left₀ hc2 hc0.le (by norm_num)
    _ = secondMomentThresholdSq M := Real.sq_sqrt hbf_pos.le

/-- In the subcritical regime $0 < \beta_0^2 < \beta_{\mathrm f}^2$, the temperature ratio
$\theta = \beta_0 / \beta_+$ lies in $(0, 1)$. -/
lemma tempRatio_mem_Ioo {M : MixedSpinOrders} {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (hsq : β₀ ^ 2 < secondMomentThresholdSq M) :
    0 < tempRatio M β₀ ∧ tempRatio M β₀ < 1 := by
  obtain ⟨hc0, hc1, _⟩ := compBeta_bounds hβ₀ hsq
  rw [tempRatio_def]
  exact ⟨div_pos hβ₀ hc0, (div_lt_one hc0).mpr hc1⟩

/-- In the subcritical regime $0 < \beta_0^2 < \beta_{\mathrm f}^2$, the threshold ratio
$\lambda_+ = \beta_+^2 / \beta_{\mathrm f}^2$ lies in $(0, 1)$. -/
lemma thresholdRatio_mem_Ioo {M : MixedSpinOrders} {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (hsq : β₀ ^ 2 < secondMomentThresholdSq M) :
    0 < thresholdRatio M β₀ ∧ thresholdRatio M β₀ < 1 := by
  obtain ⟨hc0, _, hc_sq⟩ := compBeta_bounds hβ₀ hsq
  have hbf_pos : 0 < secondMomentThresholdSq M := secondMomentThresholdSq_pos M
  rw [thresholdRatio_def]
  exact ⟨div_pos (sq_pos_of_pos hc0) hbf_pos, (div_lt_one hbf_pos).mpr hc_sq⟩

/-- Strict lower bound $3 < C_+$ on the cluster-expansion mass constant in the subcritical
regime. -/
lemma three_lt_massBoundConst {M : MixedSpinOrders} {β₀ ρ₀ : ℝ} (hβ₀ : 0 < β₀)
    (hsq : β₀ ^ 2 < secondMomentThresholdSq M) :
    3 < massBoundConst M β₀ ρ₀ := by
  obtain ⟨hl0, hl1⟩ := thresholdRatio_mem_Ioo hβ₀ hsq
  have h1ml : 0 < 1 - thresholdRatio M β₀ := by linarith
  have hΔ_nn : 0 ≤ diagRemainder M := by
    rw [diagRemainder_def]
    exact Finset.sum_nonneg fun _ _ ↦ by positivity
  have hexp_ge : 1 ≤ Real.exp ((compBeta M β₀) ^ 2 * diagRemainder M +
      ((1 + thresholdRatio M β₀) / (2 * (1 - thresholdRatio M β₀))) * ρ₀ ^ 4) :=
    Real.one_le_exp (by positivity)
  have hfrac_gt : 3 < (3 + thresholdRatio M β₀) / (1 - thresholdRatio M β₀) := by
    rw [lt_div_iff₀ h1ml]; linarith
  rw [massBoundConst_def]
  nlinarith

/-- Strict positivity $0 < s = \theta^{-1/2} - 1$ of the lower-tail hypercontractive exponent
in the subcritical regime. -/
lemma lowerTailExp_pos {M : MixedSpinOrders} {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (hsq : β₀ ^ 2 < secondMomentThresholdSq M) :
    0 < lowerTailExp M β₀ := by
  obtain ⟨hθ0, hθ1⟩ := tempRatio_mem_Ioo hβ₀ hsq
  rw [lowerTailExp_def, sub_pos, Real.rpow_neg hθ0.le]
  exact (one_lt_inv₀ (Real.rpow_pos_of_pos hθ0 _)).mpr (Real.rpow_lt_one hθ0.le hθ1 (by norm_num))

/-- Strict positivity $0 < c$ of the bounded-coupling truncation cutoff in the subcritical
regime. -/
lemma lowerTailCutoff_pos {M : MixedSpinOrders} {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (hsq : β₀ ^ 2 < secondMomentThresholdSq M) :
    0 < lowerTailCutoff M β₀ := by
  obtain ⟨hθ0, hθ1⟩ := tempRatio_mem_Ioo hβ₀ hsq
  rw [lowerTailCutoff_def, realArctanh_def]
  have h1 : 1 < (1 + tempRatio M β₀ / 2) / (1 - tempRatio M β₀ / 2) := by
    rw [one_lt_div (by linarith)]; linarith
  exact div_pos (div_pos (Real.log_pos h1) two_pos) hβ₀

end ElementaryAndParameterBounds

section DisorderMomentsAndWitnesses

lemma IsSymmetricUnitVariance.integrable {μ : Measure ℝ} (hμ : IsSymmetricUnitVariance μ) :
    Integrable (fun x : ℝ ↦ x) μ := by
  have _ := hμ.isProb
  refine (hμ.sq_integrable.add (integrable_const (1 : ℝ))).mono'
    continuous_id.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  nlinarith [sq_abs x, sq_nonneg (|x| - 1)]

lemma IsSymmetricUnitVariance.first_moment {μ : Measure ℝ} (hμ : IsSymmetricUnitVariance μ) :
    ∫ x : ℝ, x ∂μ = 0 := by
  have hneg : ∫ x : ℝ, (-x) ∂μ = ∫ x : ℝ, x ∂μ := by
    calc ∫ x : ℝ, (-x) ∂μ
        = ∫ x : ℝ, x ∂(μ.map Neg.neg) :=
          (integral_map measurable_neg.aemeasurable continuous_id.aestronglyMeasurable).symm
      _ = ∫ x : ℝ, x ∂μ := by rw [hμ.symm]
  rw [integral_neg] at hneg
  linarith

/-- Concrete Sherrington–Kirkpatrick interaction model ($\mathcal P = \{2\}$, $a_2 = 1$). -/
def skOrders : MixedSpinOrders where
  orders := {2}
  orders_nonempty := Finset.singleton_nonempty 2
  two_le_order := fun p hp ↦ by rw [Finset.mem_singleton] at hp; omega
  coeff := fun _ ↦ 1
  coeff_pos := fun _ _ ↦ zero_lt_one

@[simp]
lemma skOrders_orders : skOrders.orders = {2} := by
  unfold skOrders; rfl

@[simp]
lemma skOrders_coeff (p : ℕ) : skOrders.coeff p = 1 := by
  unfold skOrders; rfl

lemma skOrders_isSK : skOrders.IsSK := by
  rw [MixedSpinOrders.isSK_iff]
  exact ⟨skOrders_orders, skOrders_coeff 2⟩

lemma skOrders_isSKOrHigherOrder : skOrders.IsSKOrHigherOrder :=
  (MixedSpinOrders.isSKOrHigherOrder_iff _).mpr (Or.inl skOrders_isSK)

lemma skOrders_secondMomentThresholdSq : secondMomentThresholdSq skOrders = 1 :=
  secondMomentThresholdSq_eq_one_of_isSK skOrders_isSK

/-- Concrete pure $3$-spin glass interaction model ($\mathcal P = \{3\}$, $a_3 = 1$). -/
def threeSpinOrders : MixedSpinOrders where
  orders := {3}
  orders_nonempty := Finset.singleton_nonempty 3
  two_le_order := fun p hp ↦ by rw [Finset.mem_singleton] at hp; omega
  coeff := fun _ ↦ 1
  coeff_pos := fun _ _ ↦ zero_lt_one

@[simp]
lemma threeSpinOrders_orders : threeSpinOrders.orders = {3} := by
  unfold threeSpinOrders; rfl

@[simp]
lemma threeSpinOrders_coeff (p : ℕ) : threeSpinOrders.coeff p = 1 := by
  unfold threeSpinOrders; rfl

lemma threeSpinOrders_isHigherOrder : threeSpinOrders.IsHigherOrder := by
  rw [MixedSpinOrders.isHigherOrder_iff, threeSpinOrders_orders]
  intro p hp
  rw [Finset.mem_singleton] at hp
  omega

lemma threeSpinOrders_isSKOrHigherOrder : threeSpinOrders.IsSKOrHigherOrder :=
  (MixedSpinOrders.isSKOrHigherOrder_iff _).mpr (Or.inr threeSpinOrders_isHigherOrder)

lemma threeSpinOrders_threshold_bounds :
    3 ≤ secondMomentThresholdSq threeSpinOrders ∧
      secondMomentThresholdSq threeSpinOrders ≤ 6 * Real.log 2 := by
  have hxi1 : structureFun threeSpinOrders 1 = 1 / 6 := by
    rw [structureFun_def, threeSpinOrders_orders, Finset.sum_singleton, threeSpinOrders_coeff]
    norm_num
  have hlo := one_div_two_mul_structureFun_le_secondMomentThresholdSq threeSpinOrders
  have hhi := secondMomentThresholdSq_le_log_two_div threeSpinOrders
  rw [hxi1] at hlo hhi
  exact ⟨by linarith, by linarith⟩

/-- Standard Gaussian distribution `gaussianReal 0 1` satisfies `IsSymmetricUnitVariance`. -/
lemma isSymmetricUnitVariance_gaussianReal :
    IsSymmetricUnitVariance (ProbabilityTheory.gaussianReal 0 1) where
  isProb := inferInstance
  symm := by simpa using ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1)
  sq_integrable := by
    have h := (ProbabilityTheory.memLp_id_gaussianReal' (μ := 0) (v := 1) 2
      ENNReal.ofNat_ne_top).integrable_norm_pow'
    simpa using h
  second_moment := by
    have hvar := ProbabilityTheory.variance_id_gaussianReal (μ := 0) (v := 1)
    rw [ProbabilityTheory.variance_eq_sub
      (ProbabilityTheory.memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top)] at hvar
    simp only [id_eq, Pi.pow_apply, ProbabilityTheory.integral_id_gaussianReal,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, NNReal.coe_one] at hvar
    exact hvar

/-- Product disorder measure `Measure.pi (fun _ ↦ μ)` satisfies `IsIIDDisorder` for any
`IsSymmetricUnitVariance μ`. -/
lemma isIIDDisorder_pi (M : MixedSpinOrders) (N : ℕ) {μ : Measure ℝ}
    (hμ : IsSymmetricUnitVariance μ) :
    IsIIDDisorder M N (Measure.pi (fun _ : Interaction M N ↦ μ)) μ (fun ω e ↦ ω e) := by
  have _ := hμ.isProb
  refine ⟨inferInstance, hμ, fun e ↦ measurable_pi_apply e, ?_, fun e ↦ ?_⟩
  · exact ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  · exact (MeasureTheory.measurePreserving_eval (fun _ : Interaction M N ↦ μ) e).map_eq

end DisorderMomentsAndWitnesses

end Papers.arxiv_2610_37630
