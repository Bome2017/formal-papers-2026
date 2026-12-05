module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning-An Lai, Cui Ren, Takiko Sasaki,
   Hiroyuki Takamura, "Lifespan estimate for one dimensional wave equation with semilinear terms
   of spatial derivative", arXiv:2605.07310, https://arxiv.org/abs/2605.07310. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2605_07310.BlowUpFunctional
public import Papers.arxiv_2605_07310.BlowUpTestFunction
public import Papers.arxiv_2605_07310.CriticalSlicingLemma
public import Papers.arxiv_2605_07310.LiZhouLemma
public import Papers.arxiv_2605_07310.LocalExistence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Source Discrepancy Counterexamples and Intended-Domain Non-Vacuity Checks

This module provides compiling Lean counterexamples documenting the statement discrepancies
recorded in `README.md#formalization-notes` on genuine continuous functions satisfying every
stated hypothesis of the compiled lemmas, together with intended-domain non-vacuity checks
verifying joint satisfiability of the hypotheses of Theorems 2.1, 2.2, and 2.3 on concrete
non-degenerate compactly supported $C_0^\infty(\mathbb{R})$ initial data.

## Main declarations

- `errata_lem3_counterexample_nonpos_denom`: counterexample to Lemma 3.2 when
  the unstated positivity $x + z + 1 + (c - b)(p - 1) > 0$ is omitted (with $z = 0 \ge 0$ and
  strictly negative denominator $x + z + 1 + (c - b)(p - 1) < 0$), exhibiting $H \in C([R, T])$
  with integrable integrands and $T$ strictly exceeding the stated upper bound.
- `errata_lem3_counterexample_neg_z`: counterexample to Lemma 3.2 when $z < 0$ is
  allowed even with $x + z + 1 + (c - b)(p - 1) = 1 > 0$ and $z + c p = 1000 \ge 0$, exhibiting
  $H \in C([R, T])$ with continuous, integrable inner and outer integrands on $[R, T]$, showing
  that $0 \le z$ cannot be omitted.
- `errata_liZhou_counterexample_small_threshold`,
  `errata_liZhou_counterexample_small_threshold_critical`: counterexamples to Lemma 4.1 in the
  subcritical ($a = 0$) and critical ($a = 1$) regimes showing that the
  omitted domain-shift lower thresholds ($2 l_\infty \max(E, 1)$ for $a < 1$ and
  $(2 \max(E, 1))^2$ for $a = 1$) cannot be dropped when $M_1$ is large relative to $E$.
- `sampleBump`: explicit $C_0^\infty(\mathbb{R})$ compactly supported bump function
  $\eta(x) = \mathrm{expNegInvGlue}(1 - x^2)$ supported on $[-1, 1]$.
- `nonvacuity_initial_data`: intended-domain non-vacuity showing `(sampleBump, 2 • sampleBump)`
  satisfies `HasCompactInitialData`, the positivity assumptions (`\eqref{fg1}`, `\eqref{fg2}`) of
  Theorem 2.1, and the exponential-weight integral sign assumptions (`\eqref{initial}`) of
  Theorem 2.2 simultaneously.

## Source correspondence

- `arXiv:2605.07310`, Section 3, Lemma 3.2 (`\label{lem3}`, `LRST_arXiv.tex:769-796`):
  `errata_lem3_counterexample_nonpos_denom`, `errata_lem3_counterexample_neg_z`.
- `arXiv:2605.07310`, Section 4, Lemma 4.1 (`\label{2lem1}`, `LRST_arXiv.tex:966-996`):
  `errata_liZhou_counterexample_small_threshold`,
  `errata_liZhou_counterexample_small_threshold_critical`.
- `arXiv:2605.07310`, Section 2: `sampleBump`, `nonvacuity_initial_data`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2605_07310

open Set Filter MeasureTheory intervalIntegral

/-! ### Counterexamples for Lemma 3.2 -/

private lemma lem3_exp_bound_ge_R {R U : ℝ} (hR : 1 < R) :
    R ≤ Real.exp (max (2 * Real.log (R * slicingLimitConst)) U) := by
  have hR_pos : 0 < R := lt_trans zero_lt_one hR
  have hRinf : R < R * slicingLimitConst :=
    lt_mul_of_one_lt_right hR_pos one_lt_slicingLimitConst
  have hlog1 : Real.log R ≤ Real.log (R * slicingLimitConst) :=
    Real.log_le_log hR_pos hRinf.le
  have hlog2 : 0 ≤ Real.log (R * slicingLimitConst) :=
    Real.log_nonneg (by linarith)
  calc R = Real.exp (Real.log R) := (Real.exp_log hR_pos).symm
    _ ≤ Real.exp (2 * Real.log (R * slicingLimitConst)) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ Real.exp (max (2 * Real.log (R * slicingLimitConst)) U) :=
        Real.exp_le_exp.mpr (le_max_left _ _)

private lemma integral_inv_log_rpow_eq {R s α : ℝ} (hR : 0 < R) (hs : R ≤ s) (hα : -1 < α) :
    ∫ r in R..s, r⁻¹ * (Real.log (r / R)) ^ α = (Real.log (s / R)) ^ (α + 1) / (α + 1) := by
  have hα1 : 0 < α + 1 := by linarith
  rcases eq_or_lt_of_le hs with rfl | hRs
  · rw [intervalIntegral.integral_same, div_self hR.ne', Real.log_one,
      Real.zero_rpow hα1.ne', zero_div]
  · have hlog_c : ContinuousOn (fun r : ℝ ↦ Real.log (r / R)) (Icc R s) :=
      ((continuousOn_id (s := Icc R s)).div_const R).log fun r hr ↦
        (div_pos (lt_of_lt_of_le hR hr.1) hR).ne'
    have hcont : ContinuousOn (fun r : ℝ ↦ (Real.log (r / R)) ^ (α + 1) / (α + 1)) (Icc R s) :=
      (hlog_c.rpow_const fun _ _ ↦ Or.inr hα1.le).div_const _
    have hderiv : ∀ r ∈ Ioo R s,
        HasDerivAt (fun τ : ℝ ↦ (Real.log (τ / R)) ^ (α + 1) / (α + 1))
          (r⁻¹ * (Real.log (r / R)) ^ α) r := fun r hr ↦ by
      have hr_pos : 0 < r := lt_trans hR hr.1
      have hlog_pos : 0 < Real.log (r / R) := Real.log_pos ((one_lt_div hR).mpr hr.1)
      have hlog_d : HasDerivAt (fun τ : ℝ ↦ Real.log (τ / R)) r⁻¹ r :=
        (((hasDerivAt_id' r).div_const R).log (div_pos hr_pos hR).ne').congr_deriv
          (by field_simp [hr_pos.ne', hR.ne'])
      exact ((hlog_d.rpow_const (p := α + 1) (Or.inl hlog_pos.ne')).div_const (α + 1)).congr_deriv
        (by rw [show α + 1 - 1 = α by ring]; field_simp [hα1.ne'])
    have hint : IntervalIntegrable (fun r : ℝ ↦ r⁻¹ * (Real.log (r / R)) ^ α) volume R s :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hRs.le).mpr
        (intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv fun r hr ↦
          mul_nonneg (inv_nonneg.mpr (lt_trans hR hr.1).le)
            (Real.rpow_nonneg (Real.log_nonneg ((one_le_div hR).mpr hr.1.le)) _))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hRs.le hcont hderiv hint
    rw [div_self hR.ne', Real.log_one, Real.zero_rpow hα1.ne', zero_div, sub_zero] at hftc
    exact hftc

private lemma slicingLimitConst_le_exp_one : slicingLimitConst ≤ Real.exp 1 := by
  have hsum : ∀ n : ℕ, ∑ k ∈ Finset.range n, (2 : ℝ)⁻¹ ^ (k + 1) = 1 - (2 : ℝ)⁻¹ ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  have hprod : ∀ n : ℕ, ∏ k ∈ Finset.range n, (1 + (2 : ℝ)⁻¹ ^ (k + 1)) ≤
      ∏ k ∈ Finset.range n, Real.exp ((2 : ℝ)⁻¹ ^ (k + 1)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      exact mul_le_mul ih (by linarith [Real.add_one_le_exp ((2 : ℝ)⁻¹ ^ (n + 1))])
        (by positivity) (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  have hfin : ∀ n : ℕ, ∏ k ∈ Finset.range n, (1 + (2 : ℝ)⁻¹ ^ (k + 1)) ≤ Real.exp 1 := by
    intro n
    have h1 := hprod n
    rw [← Real.exp_sum, hsum n] at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have hnn : 0 ≤ (2 : ℝ)⁻¹ ^ n := by positivity
    linarith
  have htend : Tendsto (fun n : ℕ ↦ ∏ k ∈ Finset.range n, (1 + (2 : ℝ)⁻¹ ^ (k + 1)))
      atTop (nhds slicingLimitConst) := by
    rw [slicingLimitConst_def]
    exact multipliable_slicingFactors.hasProd.tendsto_prod_nat
  exact le_of_tendsto htend (Eventually.of_forall hfin)

/-- Counterexample showing that Lemma 3.2 (`\label{lem3}`, `LRST_arXiv.tex:769-796`) fails without
requiring $x + z + 1 + (c - b)(p - 1) > 0$: taking $a = 1$, $b = 0$, $c = 0$, $x = -2$, $y = -3$,
$z = 0$, $p = 2$, $R = e$, $A = 1$, $B = 1$ satisfies every stated exponent condition of Lemma 3.2
with $z = 0 \ge 0$, yet $x + z + 1 + (c - b)(p - 1) = -1 < 0$. The continuous function
$H(t) = t \in C([e, T])$ satisfies both inequalities (`\eqref{seq*}`), with genuine continuous
integrands on $[e, T]$, for $T$ strictly exceeding the stated upper bound. -/
theorem errata_lem3_counterexample_nonpos_denom :
    ∃ (a b c x y z p A B R T : ℝ) (H : ℝ → ℝ),
      1 < p ∧ a ≤ 1 ∧ max 0 (x / (p - 1)) ≤ b ∧ y + p * a = -1 ∧
      0 ≤ z ∧ -1 < z + c * p ∧ c - 1 ≤ z + c * p ∧
      x + z + 1 + (c - b) * (p - 1) < 0 ∧
      0 < A ∧ 0 < B ∧ 1 < R ∧ R < T ∧
      ContinuousOn H (Icc R T) ∧
      (∀ s ∈ Icc R T, IntervalIntegrable
        (fun r : ℝ ↦ r ^ y * (Real.log (r / R)) ^ z * |H r| ^ p) volume R s) ∧
      (∀ t ∈ Icc R T, IntervalIntegrable
        (fun s : ℝ ↦ ∫ r in R..s, r ^ y * (Real.log (r / R)) ^ z * |H r| ^ p) volume R t) ∧
      (∀ t ∈ Icc R T, A * t ^ a * (Real.log t) ^ (-b) * (Real.log (t / R)) ^ c ≤ H t) ∧
      (∀ t ∈ Icc R T, B * (Real.log t) ^ x *
        ∫ s in R..t, ∫ r in R..s, r ^ y * (Real.log (r / R)) ^ z * |H r| ^ p ≤ H t) ∧
      Real.exp (max (2 * Real.log (R * slicingLimitConst))
        ((A⁻¹ * lem3Const B p c z) ^ ((p - 1) / (x + z + 1 + (c - b) * (p - 1))))) < T := by
  let R : ℝ := Real.exp 1
  have hR_gt1 : 1 < R := Real.one_lt_exp_iff.mpr zero_lt_one
  have hR_pos : 0 < R := Real.exp_pos 1
  let T : ℝ := Real.exp (max (2 * Real.log (R * slicingLimitConst))
    (((1 : ℝ)⁻¹ * lem3Const 1 2 0 0) ^ (((2 : ℝ) - 1) / (-2 + 0 + 1 + (0 - 0) * (2 - 1))))) + 1
  have hRT : R < T := by
    have h1 := lem3_exp_bound_ge_R (U := (((1 : ℝ)⁻¹ * lem3Const 1 2 0 0) ^
      (((2 : ℝ) - 1) / (-2 + 0 + 1 + (0 - 0) * (2 - 1))))) hR_gt1
    dsimp [T]; linarith
  let H : ℝ → ℝ := fun t ↦ t
  have hpt_inner : ∀ r : ℝ, R ≤ r →
      r ^ (-3 : ℝ) * (Real.log (r / R)) ^ (0 : ℝ) * |H r| ^ (2 : ℝ) =
        r⁻¹ * (Real.log (r / R)) ^ (0 : ℝ) := fun r hr ↦ by
    have hr_pos : 0 < r := lt_of_lt_of_le hR_pos hr
    dsimp [H]
    rw [abs_of_pos hr_pos, mul_right_comm, ← Real.rpow_add hr_pos,
      show (-3 : ℝ) + 2 = -1 by norm_num, Real.rpow_neg_one]
  have hinner_eq : ∀ s ∈ Icc R T,
      ∫ r in R..s, r ^ (-3 : ℝ) * (Real.log (r / R)) ^ (0 : ℝ) * |H r| ^ (2 : ℝ) =
        Real.log (s / R) := fun s hs ↦ by
    have hcongr : ∫ r in R..s, r ^ (-3 : ℝ) * (Real.log (r / R)) ^ (0 : ℝ) * |H r| ^ (2 : ℝ) =
        ∫ r in R..s, r⁻¹ * (Real.log (r / R)) ^ (0 : ℝ) :=
      intervalIntegral.integral_congr fun r hr ↦ by
        rw [uIcc_of_le hs.1] at hr; exact hpt_inner r hr.1
    rw [hcongr, integral_inv_log_rpow_eq hR_pos hs.1 (by norm_num)]
    norm_num
  refine ⟨1, 0, 0, -2, -3, 0, 2, 1, 1, R, T, H, ?_, ?_, ?_, ?_, le_rfl, ?_, ?_, ?_,
    zero_lt_one, zero_lt_one, hR_gt1, hRT, continuousOn_id, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro s hs
    have hcont : ContinuousOn (fun r : ℝ ↦ r⁻¹ * (Real.log (r / R)) ^ (0 : ℝ)) (Icc R s) := by
      simp_rw [Real.rpow_zero, mul_one]
      exact (continuousOn_id (s := Icc R s)).inv₀ fun r hr ↦ (lt_of_lt_of_le hR_pos hr.1).ne'
    have hcongr : ContinuousOn
        (fun r : ℝ ↦ r ^ (-3 : ℝ) * (Real.log (r / R)) ^ (0 : ℝ) * |H r| ^ (2 : ℝ)) (Icc R s) :=
      hcont.congr fun r hr ↦ hpt_inner r hr.1
    rw [← uIcc_of_le hs.1] at hcongr
    exact hcongr.intervalIntegrable
  · intro t ht
    have hcont : ContinuousOn (fun s : ℝ ↦ Real.log (s / R)) (Icc R t) :=
      ((continuousOn_id (s := Icc R t)).div_const R).log fun s hs ↦
        (div_pos (lt_of_lt_of_le hR_pos hs.1) hR_pos).ne'
    have hcongr : ContinuousOn
        (fun s : ℝ ↦ ∫ r in R..s, r ^ (-3 : ℝ) * (Real.log (r / R)) ^ (0 : ℝ) * |H r| ^ (2 : ℝ))
        (Icc R t) :=
      hcont.congr fun s hs ↦ hinner_eq s ⟨hs.1, hs.2.trans ht.2⟩
    rw [← uIcc_of_le ht.1] at hcongr
    exact hcongr.intervalIntegrable
  · intro t _
    simp only [H, one_mul, Real.rpow_one, neg_zero, Real.rpow_zero, mul_one, le_rfl]
  · intro t ht
    have hlogt_ge1 : 1 ≤ Real.log t := by
      have := Real.log_le_log hR_pos ht.1; rwa [Real.log_exp] at this
    have hlogt_pos : 0 < Real.log t := lt_of_lt_of_le zero_lt_one hlogt_ge1
    have houter_congr :
        ∫ s in R..t, ∫ r in R..s, r ^ (-3 : ℝ) * (Real.log (r / R)) ^ (0 : ℝ) * |H r| ^ (2 : ℝ) =
          ∫ s in R..t, Real.log (s / R) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht.1] at hs; exact hinner_eq s ⟨hs.1, hs.2.trans ht.2⟩
    rw [one_mul, houter_congr]
    have hcont : ContinuousOn (fun s : ℝ ↦ Real.log (s / R)) (Icc R t) :=
      ((continuousOn_id (s := Icc R t)).div_const R).log fun s hs ↦
        (div_pos (lt_of_lt_of_le hR_pos hs.1) hR_pos).ne'
    have hmono := intervalIntegral.integral_mono_on (μ := volume) ht.1
      (by rw [← uIcc_of_le ht.1] at hcont; exact hcont.intervalIntegrable)
      ((continuous_const : Continuous fun _ : ℝ ↦ Real.log t).intervalIntegrable R t) fun s hs ↦
        Real.log_le_log (div_pos (lt_of_lt_of_le hR_pos hs.1) hR_pos)
          ((div_le_self (lt_of_lt_of_le hR_pos hs.1).le hR_gt1.le).trans hs.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hpow_le : (Real.log t) ^ (-2 : ℝ) * Real.log t ≤ 1 := by
      have h1 : (Real.log t) ^ (-2 : ℝ) * Real.log t = (Real.log t) ^ (-1 : ℝ) := by
        calc (Real.log t) ^ (-2 : ℝ) * Real.log t
            = (Real.log t) ^ (-2 : ℝ) * (Real.log t) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (Real.log t) ^ (-1 : ℝ) := by rw [← Real.rpow_add hlogt_pos]; norm_num
      rw [h1, Real.rpow_neg_one]
      exact inv_le_one_of_one_le₀ hlogt_ge1
    have hmul := mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hlogt_pos.le (-2 : ℝ))
    have htr_nn : 0 ≤ t - R := sub_nonneg.mpr ht.1
    calc (Real.log t) ^ (-2 : ℝ) * ∫ s in R..t, Real.log (s / R)
        ≤ (Real.log t) ^ (-2 : ℝ) * ((t - R) * Real.log t) := hmul
      _ = (t - R) * ((Real.log t) ^ (-2 : ℝ) * Real.log t) := by ring
      _ ≤ (t - R) * 1 := mul_le_mul_of_nonneg_left hpow_le htr_nn
      _ ≤ t := by linarith
  · dsimp [T]; linarith

/-- Counterexample showing that Lemma 3.2 (`\label{lem3}`, `LRST_arXiv.tex:769-796`) fails when
$z < 0$ is allowed, even when $x + z + 1 + (c - b)(p - 1) > 0$ and $z + c p \ge 0$: taking
$a = 1$, $b = 0$, $c = 1000$, $x = 0$, $y = -3$, $z = -1000$, $p = 2$, $A = 1$, $B = 400$,
$R = e$, and $T = e^{50}$, every stated exponent condition holds together with
$x + z + 1 + (c - b)(p - 1) = 1 > 0$, yet $H(t) = t (\log(t / e))^{1000} \in C([e, e^{50}])$
satisfies both inequalities (`\eqref{seq*}`), with continuous integrable inner and outer
integrands on $[e, e^{50}]$, while the stated upper bound is $\exp(40.04) < e^{50}$. -/
theorem errata_lem3_counterexample_neg_z :
    ∃ (a b c x y z p A B R T : ℝ) (H : ℝ → ℝ),
      1 < p ∧ a ≤ 1 ∧ max 0 (x / (p - 1)) ≤ b ∧ y + p * a = -1 ∧
      z < 0 ∧ 0 ≤ z + c * p ∧ c - 1 ≤ z + c * p ∧
      0 < x + z + 1 + (c - b) * (p - 1) ∧
      0 < A ∧ 0 < B ∧ 1 < R ∧ R < T ∧
      ContinuousOn H (Icc R T) ∧
      (∀ s ∈ Icc R T, IntervalIntegrable
        (fun r : ℝ ↦ r ^ y * (Real.log (r / R)) ^ z * |H r| ^ p) volume R s) ∧
      (∀ t ∈ Icc R T, IntervalIntegrable
        (fun s : ℝ ↦ ∫ r in R..s, r ^ y * (Real.log (r / R)) ^ z * |H r| ^ p) volume R t) ∧
      (∀ t ∈ Icc R T, A * t ^ a * (Real.log t) ^ (-b) * (Real.log (t / R)) ^ c ≤ H t) ∧
      (∀ t ∈ Icc R T, B * (Real.log t) ^ x *
        ∫ s in R..t, ∫ r in R..s, r ^ y * (Real.log (r / R)) ^ z * |H r| ^ p ≤ H t) ∧
      Real.exp (max (2 * Real.log (R * slicingLimitConst))
        ((A⁻¹ * lem3Const B p c z) ^ ((p - 1) / (x + z + 1 + (c - b) * (p - 1))))) < T := by
  let R : ℝ := Real.exp 1
  let T : ℝ := Real.exp 50
  have hR_gt1 : 1 < R := Real.one_lt_exp_iff.mpr zero_lt_one
  have hR_pos : 0 < R := Real.exp_pos 1
  have hRT : R < T := Real.exp_lt_exp.mpr (by norm_num)
  let H : ℝ → ℝ := fun t ↦ t * (Real.log (t / R)) ^ (1000 : ℝ)
  have hpt_inner : ∀ r : ℝ, R ≤ r →
      r ^ (-3 : ℝ) * (Real.log (r / R)) ^ (-1000 : ℝ) * |H r| ^ (2 : ℝ) =
        r⁻¹ * (Real.log (r / R)) ^ (1000 : ℝ) := fun r hr ↦ by
    have hr_pos : 0 < r := lt_of_lt_of_le hR_pos hr
    have hlogr_nn : 0 ≤ Real.log (r / R) := Real.log_nonneg ((one_le_div hR_pos).mpr hr)
    have hHr_nn : 0 ≤ H r := mul_nonneg hr_pos.le (Real.rpow_nonneg hlogr_nn _)
    rw [abs_of_nonneg hHr_nn]
    dsimp [H]
    rw [Real.mul_rpow hr_pos.le (Real.rpow_nonneg hlogr_nn _), ← Real.rpow_mul hlogr_nn]
    rcases eq_or_lt_of_le hlogr_nn with h0 | hpos
    · rw [← h0, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
      ring
    · calc r ^ (-3 : ℝ) * (Real.log (r / R)) ^ (-1000 : ℝ) *
            (r ^ (2 : ℝ) * (Real.log (r / R)) ^ ((1000 : ℝ) * 2))
          = (r ^ (-3 : ℝ) * r ^ (2 : ℝ)) *
            ((Real.log (r / R)) ^ (-1000 : ℝ) *
              (Real.log (r / R)) ^ ((1000 : ℝ) * 2)) := by ring
        _ = r⁻¹ * (Real.log (r / R)) ^ (1000 : ℝ) := by
            rw [← Real.rpow_add hr_pos, ← Real.rpow_add hpos]
            norm_num [Real.rpow_neg_one]
  have hinner_eq : ∀ s ∈ Icc R T,
      ∫ r in R..s, r ^ (-3 : ℝ) * (Real.log (r / R)) ^ (-1000 : ℝ) * |H r| ^ (2 : ℝ) =
        (Real.log (s / R)) ^ (1001 : ℝ) / 1001 := fun s hs ↦ by
    have hcongr :
        ∫ r in R..s, r ^ (-3 : ℝ) * (Real.log (r / R)) ^ (-1000 : ℝ) * |H r| ^ (2 : ℝ) =
          ∫ r in R..s, r⁻¹ * (Real.log (r / R)) ^ (1000 : ℝ) :=
      intervalIntegral.integral_congr fun r hr ↦ by
        rw [uIcc_of_le hs.1] at hr; exact hpt_inner r hr.1
    rw [hcongr, integral_inv_log_rpow_eq hR_pos hs.1 (by norm_num)]
    norm_num
  refine ⟨1, 0, 1000, 0, -3, -1000, 2, 1, 400, R, T, H, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    zero_lt_one, by norm_num, hR_gt1, hRT, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · refine continuousOn_id.mul ?_
    have hlog_c : ContinuousOn (fun t : ℝ ↦ Real.log (t / R)) (Icc R T) :=
      ((continuousOn_id (s := Icc R T)).div_const R).log fun t ht ↦
        (div_pos (lt_of_lt_of_le hR_pos ht.1) hR_pos).ne'
    exact hlog_c.rpow_const fun _ _ ↦ Or.inr (by norm_num)
  · intro s hs
    have hlog_c : ContinuousOn (fun r : ℝ ↦ Real.log (r / R)) (Icc R s) :=
      ((continuousOn_id (s := Icc R s)).div_const R).log fun r hr ↦
        (div_pos (lt_of_lt_of_le hR_pos hr.1) hR_pos).ne'
    have hcont : ContinuousOn (fun r : ℝ ↦ r⁻¹ * (Real.log (r / R)) ^ (1000 : ℝ)) (Icc R s) :=
      ((continuousOn_id (s := Icc R s)).inv₀ fun r hr ↦
        (lt_of_lt_of_le hR_pos hr.1).ne').mul (hlog_c.rpow_const fun _ _ ↦ Or.inr (by norm_num))
    have hcongr : ContinuousOn
        (fun r : ℝ ↦ r ^ (-3 : ℝ) * (Real.log (r / R)) ^ (-1000 : ℝ) * |H r| ^ (2 : ℝ)) (Icc R s) :=
      hcont.congr fun r hr ↦ hpt_inner r hr.1
    rw [← uIcc_of_le hs.1] at hcongr
    exact hcongr.intervalIntegrable
  · intro t ht
    have hlog_c : ContinuousOn (fun s : ℝ ↦ Real.log (s / R)) (Icc R t) :=
      ((continuousOn_id (s := Icc R t)).div_const R).log fun s hs ↦
        (div_pos (lt_of_lt_of_le hR_pos hs.1) hR_pos).ne'
    have hcont : ContinuousOn (fun s : ℝ ↦ (Real.log (s / R)) ^ (1001 : ℝ) / 1001) (Icc R t) :=
      (hlog_c.rpow_const fun _ _ ↦ Or.inr (by norm_num)).div_const _
    have hcongr : ContinuousOn
        (fun s : ℝ ↦ ∫ r in R..s,
          r ^ (-3 : ℝ) * (Real.log (r / R)) ^ (-1000 : ℝ) * |H r| ^ (2 : ℝ)) (Icc R t) :=
      hcont.congr fun s hs ↦ hinner_eq s ⟨hs.1, hs.2.trans ht.2⟩
    rw [← uIcc_of_le ht.1] at hcongr
    exact hcongr.intervalIntegrable
  · intro t _
    simp only [H, one_mul, Real.rpow_one, neg_zero, Real.rpow_zero, mul_one, le_rfl]
  · intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hR_pos ht.1
    have hlogt_nn : 0 ≤ Real.log (t / R) := Real.log_nonneg ((one_le_div hR_pos).mpr ht.1)
    have hlogt_le : Real.log (t / R) ≤ 49 := by
      rw [Real.log_div ht_pos.ne' hR_pos.ne', show Real.log R = 1 from Real.log_exp 1]
      have hle : Real.log t ≤ 50 := by
        have h1 := Real.log_le_log ht_pos ht.2
        rwa [Real.log_exp] at h1
      linarith
    have houter_congr :
        ∫ s in R..t, ∫ r in R..s,
            r ^ (-3 : ℝ) * (Real.log (r / R)) ^ (-1000 : ℝ) * |H r| ^ (2 : ℝ) =
          ∫ s in R..t, (Real.log (s / R)) ^ (1001 : ℝ) / 1001 :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht.1] at hs; exact hinner_eq s ⟨hs.1, hs.2.trans ht.2⟩
    rw [Real.rpow_zero, mul_one, houter_congr]
    have hlog_c : ContinuousOn (fun s : ℝ ↦ Real.log (s / R)) (Icc R t) :=
      ((continuousOn_id (s := Icc R t)).div_const R).log fun s hs ↦
        (div_pos (lt_of_lt_of_le hR_pos hs.1) hR_pos).ne'
    have hcont_lhs : ContinuousOn (fun s : ℝ ↦ (Real.log (s / R)) ^ (1001 : ℝ) / 1001) (Icc R t) :=
      (hlog_c.rpow_const fun _ _ ↦ Or.inr (by norm_num)).div_const _
    have hcont_rhs : ContinuousOn
        (fun s : ℝ ↦ (t / 1001) * (s⁻¹ * (Real.log (s / R)) ^ (1001 : ℝ))) (Icc R t) :=
      continuousOn_const.mul
        (((continuousOn_id (s := Icc R t)).inv₀ fun s hs ↦
          (lt_of_lt_of_le hR_pos hs.1).ne').mul
          (hlog_c.rpow_const fun _ _ ↦ Or.inr (by norm_num)))
    have hmono := intervalIntegral.integral_mono_on (μ := volume) ht.1
      (by rw [← uIcc_of_le ht.1] at hcont_lhs; exact hcont_lhs.intervalIntegrable)
      (by rw [← uIcc_of_le ht.1] at hcont_rhs; exact hcont_rhs.intervalIntegrable)
      fun s hs ↦ by
        have hs_pos : 0 < s := lt_of_lt_of_le hR_pos hs.1
        have h1 : (1 : ℝ) ≤ t * s⁻¹ := by
          rw [← div_eq_mul_inv, one_le_div hs_pos]; exact hs.2
        have hnn : 0 ≤ (Real.log (s / R)) ^ (1001 : ℝ) / 1001 :=
          div_nonneg (Real.rpow_nonneg (Real.log_nonneg ((one_le_div hR_pos).mpr hs.1)) _)
            (by norm_num)
        calc (Real.log (s / R)) ^ (1001 : ℝ) / 1001
            = 1 * ((Real.log (s / R)) ^ (1001 : ℝ) / 1001) := (one_mul _).symm
          _ ≤ (t * s⁻¹) * ((Real.log (s / R)) ^ (1001 : ℝ) / 1001) :=
              mul_le_mul_of_nonneg_right h1 hnn
          _ = (t / 1001) * (s⁻¹ * (Real.log (s / R)) ^ (1001 : ℝ)) := by ring
    rw [intervalIntegral.integral_const_mul,
      integral_inv_log_rpow_eq hR_pos ht.1 (by norm_num)] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono (by norm_num : (0 : ℝ) ≤ 400)
    have hpow_split : (Real.log (t / R)) ^ ((1001 : ℝ) + 1) =
        (Real.log (t / R)) ^ 2 * (Real.log (t / R)) ^ (1000 : ℝ) := by
      rcases eq_or_lt_of_le hlogt_nn with h0 | hpos
      · rw [← h0, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), mul_zero]
      · rw [← Real.rpow_natCast (Real.log (t / R)) 2, ← Real.rpow_add hpos]; norm_num
    have hcoeff : 400 * (Real.log (t / R)) ^ 2 / (1001 * 1002) ≤ 1 := by
      have hsq : (Real.log (t / R)) ^ 2 ≤ 49 ^ 2 := by nlinarith
      nlinarith
    calc 400 * ∫ s in R..t, (Real.log (s / R)) ^ (1001 : ℝ) / 1001
        ≤ 400 * (t / 1001 * ((Real.log (t / R)) ^ ((1001 : ℝ) + 1) / ((1001 : ℝ) + 1))) := hmul
      _ = (400 * (Real.log (t / R)) ^ 2 / (1001 * 1002)) * H t := by
          rw [hpow_split]; dsimp [H]; ring
      _ ≤ 1 * H t :=
          mul_le_mul_of_nonneg_right hcoeff (mul_nonneg ht_pos.le (Real.rpow_nonneg hlogt_nn _))
      _ = H t := one_mul _
  · refine Real.exp_lt_exp.mpr (max_lt ?_ ?_)
    · have hprod : R * slicingLimitConst ≤ Real.exp 2 := by
        calc R * slicingLimitConst ≤ Real.exp 1 * Real.exp 1 :=
              mul_le_mul_of_nonneg_left slicingLimitConst_le_exp_one (Real.exp_pos 1).le
          _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
      have hlog : Real.log (R * slicingLimitConst) ≤ 2 := by
        have h1 := Real.log_le_log (mul_pos hR_pos slicingLimitConst_pos) hprod
        rwa [Real.log_exp] at h1
      linarith
    · rw [lem3Const_def]
      norm_num

/-! ### Counterexamples for Lemma 4.1 -/

/-- Counterexample showing that Lemma 4.1 (`\label{2lem1}`, `LRST_arXiv.tex:966-996`) cannot hold
without the domain-shift lower threshold $2 l_\infty \max(E, 1)$ when $M_1$ is large relative to
$E$: for $a = 0$, $p = 2$, $E = 1$, $M_2 = 1$, and any $n_0 \in \mathbb{N}$, choosing $M_1$ large
makes $(M M_1^{-1})^{(p-1)/(1-a)} < 1 + 1/4$, yet a constant function $G(t) \equiv M_1$ satisfies
both (`\eqref{2lem11}`) and (`\eqref{2lem12}`) on $[1, T)$ for a short interval
$T \in ((M M_1^{-1})^{(p-1)/(1-a)}, 1 + 1/4)$. -/
theorem errata_liZhou_counterexample_small_threshold (n₀ : ℕ) :
    ∃ (E M₁ M₂ T : ℝ) (G : ℝ → ℝ),
      0 < E ∧ 0 < M₁ ∧ 0 < M₂ ∧ E < T ∧
      ContinuousOn G (Ico E T) ∧
      (∀ t ∈ Ico E T, M₁ ≤ G t) ∧
      (∀ t ∈ Ico E T,
        M₂ * ∫ s in E..t, Real.exp (-2 * s) *
          ∫ r in E..s, Real.exp (2 * r) * |G r| ^ (2 : ℝ) / (1 + r) ^ (0 : ℝ) ≤ G t) ∧
      (liZhouConst M₂ 2 0 n₀ * M₁⁻¹) ^ (((2 : ℝ) - 1) / (1 - 0)) < T := by
  let M : ℝ := liZhouConst 1 2 0 n₀
  have hM_pos : 0 < M := liZhouConst_pos (by norm_num) zero_lt_one
  let M₁ : ℝ := max (2 * M) 1
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let δ : ℝ := min (1 / 2) (1 / (4 * M₁))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  refine ⟨1, M₁, 1, 1 + δ, fun _ ↦ M₁, zero_lt_one, hM₁_pos, zero_lt_one, by linarith,
    continuousOn_const, fun _ _ ↦ le_rfl, ?_, ?_⟩
  · intro t ht
    rw [one_mul]
    have hinner : ∀ s ∈ Icc (1 : ℝ) t,
        ∫ r in (1 : ℝ)..s, Real.exp (2 * r) * |M₁| ^ (2 : ℝ) / (1 + r) ^ (0 : ℝ) =
          M₁ ^ 2 * ((Real.exp (2 * s) - Real.exp 2) / 2) := by
      intro s _
      have heq : (fun r : ℝ ↦ Real.exp (2 * r) * |M₁| ^ (2 : ℝ) / (1 + r) ^ (0 : ℝ)) =
          fun r ↦ M₁ ^ 2 * Real.exp (2 * r) := by
        ext r
        rw [Real.rpow_zero, div_one, abs_of_pos hM₁_pos, Real.rpow_two, mul_comm]
      rw [heq, intervalIntegral.integral_const_mul]
      have hderiv : ∀ r ∈ uIcc (1 : ℝ) s,
          HasDerivAt (fun τ : ℝ ↦ Real.exp (2 * τ) / 2) (Real.exp (2 * r)) r := fun r _ ↦
        (((Real.hasDerivAt_exp (2 * r)).comp r
          ((hasDerivAt_id r).const_mul 2)).div_const 2).congr_deriv (by ring)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (((continuous_const.mul continuous_id).rexp).intervalIntegrable _ _)
      rw [hftc, mul_one, sub_div]
    have hstep : ∀ s ∈ Icc (1 : ℝ) t,
        Real.exp (-2 * s) *
          ∫ r in (1 : ℝ)..s, Real.exp (2 * r) * |M₁| ^ (2 : ℝ) / (1 + r) ^ (0 : ℝ) ≤
          M₁ ^ 2 := by
      intro s hs
      rw [hinner s hs]
      have hcancel : Real.exp (-2 * s) * Real.exp (2 * s) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      have h1 : Real.exp (-2 * s) * (M₁ ^ 2 * ((Real.exp (2 * s) - Real.exp 2) / 2)) ≤
          Real.exp (-2 * s) * (M₁ ^ 2 * Real.exp (2 * s)) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ?_ (sq_nonneg M₁)) (Real.exp_pos _).le
        linarith [Real.exp_pos (2 * s), Real.exp_pos 2]
      have h2 : Real.exp (-2 * s) * (M₁ ^ 2 * Real.exp (2 * s)) = M₁ ^ 2 := by
        calc Real.exp (-2 * s) * (M₁ ^ 2 * Real.exp (2 * s))
            = M₁ ^ 2 * (Real.exp (-2 * s) * Real.exp (2 * s)) := by ring
          _ = M₁ ^ 2 := by rw [hcancel, mul_one]
      linarith
    have hint_lhs : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-2 * s) *
        ∫ r in (1 : ℝ)..s, Real.exp (2 * r) * |M₁| ^ (2 : ℝ) / (1 + r) ^ (0 : ℝ)) volume 1 t := by
      have hcont : ContinuousOn (fun s : ℝ ↦ Real.exp (-2 * s) *
          (M₁ ^ 2 * ((Real.exp (2 * s) - Real.exp 2) / 2))) (Icc 1 t) :=
        ((continuous_const.mul continuous_id).rexp.mul
          (continuous_const.mul
            (((continuous_const.mul continuous_id).rexp.sub continuous_const).div_const
              2))).continuousOn
      have hcongr : ContinuousOn (fun s : ℝ ↦ Real.exp (-2 * s) *
          ∫ r in (1 : ℝ)..s, Real.exp (2 * r) * |M₁| ^ (2 : ℝ) / (1 + r) ^ (0 : ℝ)) (Icc 1 t) :=
        hcont.congr fun s hs ↦ by rw [hinner s hs]
      rw [← uIcc_of_le ht.1] at hcongr
      exact hcongr.intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on ht.1 hint_lhs
      (continuous_const.intervalIntegrable 1 t) hstep
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have ht_le : t - 1 ≤ δ := by linarith [ht.2]
    have hδ_le : δ ≤ 1 / (4 * M₁) := min_le_right _ _
    have hprod : (t - 1) * M₁ ^ 2 ≤ M₁ / 4 := by
      calc (t - 1) * M₁ ^ 2
          ≤ (1 / (4 * M₁)) * M₁ ^ 2 :=
            mul_le_mul_of_nonneg_right (ht_le.trans hδ_le) (sq_nonneg M₁)
        _ = M₁ / 4 := by field_simp [hM₁_pos.ne']
    linarith
  · have hexp1 : ((2 : ℝ) - 1) / (1 - 0) = 1 := by norm_num
    rw [hexp1, Real.rpow_one]
    have hM_le : M * M₁⁻¹ ≤ 1 / 2 := by
      rw [mul_inv_le_iff₀ hM₁_pos]
      have h2M : 2 * M ≤ M₁ := le_max_left _ _
      linarith
    change M * M₁⁻¹ < 1 + δ
    linarith

/-- Counterexample showing that Lemma 4.1 (`\label{2lem1}`, `LRST_arXiv.tex:966-996`, critical
case $a = 1$) cannot hold without the domain-shift lower threshold $(2 \max(E, 1))^2$ when $M_1$
is large relative to $E$: for $p = 2$, $E = 2$, $M_2 = 1$, and $M_1 = \max(2 M, 1)$, we have
$\exp((M_1^{-1} M)^{p - 1}) \le e^{1/2} \le 2 < 2 + \delta$, yet the constant function
$G(t) \equiv M_1$ satisfies both (`\eqref{2lem11}`) and (`\eqref{2lem12}`) on $[2, 2 + \delta)$. -/
theorem errata_liZhou_counterexample_small_threshold_critical :
    ∃ (E M₁ M₂ T : ℝ) (G : ℝ → ℝ),
      0 < E ∧ 0 < M₁ ∧ 0 < M₂ ∧ E < T ∧
      ContinuousOn G (Ico E T) ∧
      (∀ t ∈ Ico E T, M₁ ≤ G t) ∧
      (∀ t ∈ Ico E T,
        M₂ * ∫ s in E..t, Real.exp (-2 * s) *
          ∫ r in E..s, Real.exp (2 * r) * |G r| ^ (2 : ℝ) / (1 + r) ≤ G t) ∧
      Real.exp ((M₁⁻¹ * liZhouConst M₂ 2 1 0) ^ ((2 : ℝ) - 1)) < T := by
  let M : ℝ := liZhouConst 1 2 1 0
  have hM_pos : 0 < M := liZhouConst_pos (by norm_num) zero_lt_one
  let M₁ : ℝ := max (2 * M) 1
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let δ : ℝ := min (1 / 2) (1 / (4 * M₁))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  refine ⟨2, M₁, 1, 2 + δ, fun _ ↦ M₁, two_pos, hM₁_pos, zero_lt_one, by linarith,
    continuousOn_const, fun _ _ ↦ le_rfl, ?_, ?_⟩
  · intro t ht
    rw [one_mul]
    have hinner_cont : ContinuousOn
        (fun r : ℝ ↦ Real.exp (2 * r) * |M₁| ^ (2 : ℝ) / (1 + r)) (Icc 2 t) :=
      (((continuous_const.mul continuous_id).rexp.mul continuous_const).continuousOn).div
        (continuous_const.add continuous_id).continuousOn fun r hr ↦ by linarith [hr.1]
    have hinner_int : IntervalIntegrable
        (fun r : ℝ ↦ Real.exp (2 * r) * |M₁| ^ (2 : ℝ) / (1 + r)) volume 2 t := by
      rw [← uIcc_of_le ht.1] at hinner_cont; exact hinner_cont.intervalIntegrable
    have hstep : ∀ s ∈ Icc (2 : ℝ) t,
        Real.exp (-2 * s) *
          ∫ r in (2 : ℝ)..s, Real.exp (2 * r) * |M₁| ^ (2 : ℝ) / (1 + r) ≤ M₁ ^ 2 := by
      intro s hs
      have hs_int : IntervalIntegrable
          (fun r : ℝ ↦ Real.exp (2 * r) * |M₁| ^ (2 : ℝ) / (1 + r)) volume 2 s :=
        hinner_int.mono_set (by
          rw [uIcc_of_le hs.1, uIcc_of_le ht.1]; exact Icc_subset_Icc_right hs.2)
      have hle_int := intervalIntegral.integral_mono_on hs.1 hs_int
        ((continuous_const.mul ((continuous_const.mul continuous_id).rexp) :
          Continuous fun r : ℝ ↦ M₁ ^ 2 * Real.exp (2 * r)).intervalIntegrable 2 s)
        fun r hr ↦ by
          rw [abs_of_pos hM₁_pos, Real.rpow_two, mul_comm (Real.exp (2 * r)) (M₁ ^ 2)]
          exact div_le_self (mul_nonneg (sq_nonneg M₁) (Real.exp_pos _).le) (by linarith [hr.1])
      have hderiv : ∀ r ∈ uIcc (2 : ℝ) s,
          HasDerivAt (fun τ : ℝ ↦ Real.exp (2 * τ) / 2) (Real.exp (2 * r)) r := fun r _ ↦
        (((Real.hasDerivAt_exp (2 * r)).comp r
          ((hasDerivAt_id r).const_mul 2)).div_const 2).congr_deriv (by ring)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (((continuous_const.mul continuous_id).rexp).intervalIntegrable _ _)
      dsimp only [Pi.mul_apply] at hle_int
      rw [intervalIntegral.integral_const_mul, hftc] at hle_int
      have hcancel : Real.exp (-2 * s) * Real.exp (2 * s) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      have h1 : Real.exp (-2 * s) *
          (M₁ ^ 2 * (Real.exp (2 * s) - Real.exp (2 * 2)) / 2) ≤ M₁ ^ 2 := by
        have hpos_sub : (Real.exp (2 * s) - Real.exp (2 * 2)) / 2 ≤ Real.exp (2 * s) := by
          rw [div_le_iff₀ two_pos]
          linarith [Real.exp_pos (2 * s), Real.exp_pos ((2 : ℝ) * 2)]
        calc Real.exp (-2 * s) * (M₁ ^ 2 * (Real.exp (2 * s) - Real.exp (2 * 2)) / 2)
            = Real.exp (-2 * s) * (M₁ ^ 2 * ((Real.exp (2 * s) - Real.exp (2 * 2)) / 2)) := by
                ring
          _ ≤ Real.exp (-2 * s) * (M₁ ^ 2 * Real.exp (2 * s)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpos_sub (sq_nonneg M₁))
                (Real.exp_pos _).le
          _ = M₁ ^ 2 * (Real.exp (-2 * s) * Real.exp (2 * s)) := by ring
          _ = M₁ ^ 2 := by rw [hcancel, mul_one]
      have h2 := mul_le_mul_of_nonneg_left hle_int (Real.exp_pos (-2 * s)).le
      have hmul_eq : M₁ ^ 2 * (Real.exp (2 * s) / 2 - Real.exp (2 * 2) / 2) =
          M₁ ^ 2 * (Real.exp (2 * s) - Real.exp (2 * 2)) / 2 := by ring
      rw [hmul_eq] at h2
      exact h2.trans h1
    have hint_lhs : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-2 * s) *
        ∫ r in (2 : ℝ)..s, Real.exp (2 * r) * |M₁| ^ (2 : ℝ) / (1 + r)) volume 2 t := by
      have hinner_intOn : IntegrableOn
          (fun r : ℝ ↦ Real.exp (2 * r) * |M₁| ^ (2 : ℝ) / (1 + r)) (uIcc 2 t) volume := by
        rw [uIcc_of_le ht.1]; exact hinner_cont.integrableOn_Icc
      have hprim : ContinuousOn (fun s : ℝ ↦
          ∫ r in (2 : ℝ)..s, Real.exp (2 * r) * |M₁| ^ (2 : ℝ) / (1 + r)) (Icc 2 t) := by
        simpa [uIcc_of_le ht.1] using
          intervalIntegral.continuousOn_primitive_interval (μ := volume) hinner_intOn
      have hcont : ContinuousOn (fun s : ℝ ↦ Real.exp (-2 * s) *
          ∫ r in (2 : ℝ)..s, Real.exp (2 * r) * |M₁| ^ (2 : ℝ) / (1 + r)) (Icc 2 t) :=
        ((continuous_const.mul continuous_id).rexp.continuousOn).mul hprim
      rw [← uIcc_of_le ht.1] at hcont
      exact hcont.intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on ht.1 hint_lhs
      (continuous_const.intervalIntegrable 2 t) hstep
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have ht_le : t - 2 ≤ δ := by linarith [ht.2]
    have hδ_le : δ ≤ 1 / (4 * M₁) := min_le_right _ _
    have hprod : (t - 2) * M₁ ^ 2 ≤ M₁ / 4 := by
      calc (t - 2) * M₁ ^ 2
          ≤ (1 / (4 * M₁)) * M₁ ^ 2 :=
            mul_le_mul_of_nonneg_right (ht_le.trans hδ_le) (sq_nonneg M₁)
        _ = M₁ / 4 := by field_simp [hM₁_pos.ne']
    linarith
  · rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    have hM_le : M₁⁻¹ * M ≤ 1 / 2 := by
      rw [mul_comm, mul_inv_le_iff₀ hM₁_pos]
      have h2M : 2 * M ≤ M₁ := le_max_left _ _
      linarith
    have hneg : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
      linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    have hmul_exp : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by
      rw [← Real.exp_add]; norm_num
    have hexp_half : Real.exp (1 / 2) ≤ 2 := by
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hle : Real.exp (M₁⁻¹ * M) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hM_le
    change Real.exp (M₁⁻¹ * M) < 2 + δ
    linarith

/-! ### Intended-domain non-vacuity on concrete $C_0^\infty(\mathbb{R})$ bump data -/

/-- Explicit $C_0^\infty(\mathbb{R})$ compactly supported bump function
$\eta(x) = \mathrm{expNegInvGlue}(1 - x^2)$ supported on $[-1, 1]$ and strictly positive on
$(-1, 1)$. -/
noncomputable def sampleBump (x : ℝ) : ℝ :=
  expNegInvGlue (1 - x ^ 2)

private lemma sampleBump_eq (x : ℝ) : sampleBump x = expNegInvGlue (1 - x ^ 2) :=
  rfl

lemma sampleBump_nonneg (x : ℝ) : 0 ≤ sampleBump x :=
  expNegInvGlue.nonneg (1 - x ^ 2)

lemma sampleBump_pos_zero : 0 < sampleBump 0 := by
  rw [sampleBump_eq]
  exact expNegInvGlue.pos_of_pos (by norm_num)

lemma sampleBump_eq_zero_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) : sampleBump x = 0 := by
  rw [sampleBump_eq]
  refine expNegInvGlue.zero_of_nonpos ?_
  have hx2 : 1 ≤ x ^ 2 := by
    have h := sq_le_sq.mpr (show |1| ≤ |x| by simpa using hx)
    nlinarith
  linarith

lemma contDiff_sampleBump {n : ℕ∞} : ContDiff ℝ n sampleBump := by
  rw [show sampleBump = fun x : ℝ ↦ expNegInvGlue (1 - x ^ 2) from funext sampleBump_eq]
  exact expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

lemma tsupport_sampleBump_subset : tsupport sampleBump ⊆ Icc (-1 : ℝ) 1 := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_Icc
  by_contra hnot
  have hge : 1 ≤ |x| := by
    by_contra hlt
    push Not at hlt
    exact hnot (abs_le.mp hlt.le)
  exact hx (sampleBump_eq_zero_of_one_le_abs hge)

/-- Intended-domain non-vacuity check: the concrete compactly supported smooth pair
$(f, g) = (\eta, 2\eta)$ on $[-1, 1]$ jointly satisfies `HasCompactInitialData`, both positivity
assumptions (`\eqref{fg1}`, `\eqref{fg2}`) of Theorem 2.1, the exponential-weight sign assumptions
(`\eqref{initial}`) of Theorem 2.2, and the hypotheses of Theorem 2.3. -/
theorem nonvacuity_initial_data :
    let f : ℝ → ℝ := sampleBump
    let g : ℝ → ℝ := fun x ↦ 2 * sampleBump x
    HasCompactInitialData f g 1 ∧
      ((∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ g x) ∧ (∃ x₀, f x₀ ≠ 0) ∧ (∃ x₀, g x₀ ≠ 0)) ∧
      (0 ≤ ∫ x : ℝ, testPsi x * deriv f x) ∧
      (0 < ∫ x : ℝ, testPsi x * (deriv g x - deriv f x)) := by
  dsimp only
  have hsupp_g : tsupport (fun x ↦ 2 * sampleBump x) ⊆ Icc (-1 : ℝ) 1 := by
    refine closure_minimal (fun x hx ↦ ?_) isClosed_Icc
    exact tsupport_sampleBump_subset (subset_tsupport sampleBump (fun h0 ↦ hx (by simp [h0])))
  have hdata : HasCompactInitialData sampleBump (fun x ↦ 2 * sampleBump x) 1 :=
    { one_le_R := le_rfl
      contDiff_f := contDiff_sampleBump (n := 2)
      contDiff_g := contDiff_const.mul (contDiff_sampleBump (n := 1))
      supp_f := tsupport_sampleBump_subset
      supp_g := hsupp_g }
  have hpos_int : 0 < ∫ x : ℝ, testPhi x * sampleBump x := by
    have hcont : Continuous (fun x : ℝ ↦ testPhi x * sampleBump x) := by
      have hphi : Continuous testPhi := by
        rw [show testPhi = fun x : ℝ ↦ Real.exp x + Real.exp (-x) from funext testPhi_def]
        exact Real.continuous_exp.add (Real.continuous_exp.comp continuous_neg)
      exact hphi.mul (contDiff_sampleBump (n := 0)).continuous
    have heq : (∫ x : ℝ, testPhi x * sampleBump x) =
        ∫ x in (-2 : ℝ)..2, testPhi x * sampleBump x := by
      symm
      refine intervalIntegral.integral_eq_integral_of_support_subset fun x hx ↦ ?_
      have h1 : x ∈ Icc (-1 : ℝ) 1 := by
        by_contra hnot
        have hgt : 1 < |x| := by
          by_contra hle; push Not at hle; exact hnot (abs_le.mp hle)
        exact hx (by simp [hdata.f_eq_zero_of_abs_gt hgt])
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    rw [heq]
    have hpos_at0 : 0 < testPhi 0 * sampleBump 0 :=
      mul_pos (testPhi_pos 0) sampleBump_pos_zero
    exact intervalIntegral.integral_pos (by norm_num : (-2 : ℝ) < 2) hcont.continuousOn
      (fun x _ ↦ mul_nonneg (testPhi_pos x).le (sampleBump_nonneg x))
      ⟨0, ⟨by norm_num, by norm_num⟩, hpos_at0⟩
  have h_ibp_f : ∫ x : ℝ, testPsi x * deriv sampleBump x =
      ∫ x : ℝ, testPhi x * sampleBump x :=
    integral_testPsi_deriv_eq_integral_testPhi zero_le_one
      (contDiff_sampleBump (n := 1)) (fun _ hx ↦ hdata.f_eq_zero_of_abs_gt hx)
  have h_ibp_gf : ∫ x : ℝ, testPsi x * (deriv (fun x ↦ 2 * sampleBump x) x - deriv sampleBump x) =
      ∫ x : ℝ, testPhi x * sampleBump x := by
    have hderiv_eq : ∀ x, deriv (fun y ↦ 2 * sampleBump y) x - deriv sampleBump x =
        deriv sampleBump x := fun x ↦ by
      rw [deriv_const_mul _ ((contDiff_sampleBump (n := 1)).differentiable one_ne_zero x)]; ring
    simp_rw [hderiv_eq]
    exact h_ibp_f
  refine ⟨hdata, ⟨sampleBump_nonneg, fun x ↦ mul_nonneg two_pos.le (sampleBump_nonneg x),
    ⟨0, sampleBump_pos_zero.ne'⟩, ⟨0, (mul_pos two_pos sampleBump_pos_zero).ne'⟩⟩,
    h_ibp_f.symm ▸ hpos_int.le, h_ibp_gf.symm ▸ hpos_int⟩

end Papers.arxiv_2605_07310
