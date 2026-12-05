module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "RDT based upper bounds on
the largest average submatrix values", arXiv:2609.18312 (v1), https://arxiv.org/abs/2609.18312.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2609_18312.GaussianComparison
public import Papers.arxiv_2609_18312.LiftedCalculus
public import Papers.arxiv_2609_18312.PlainCalculus

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Tilted Binomial-Mode MGF Sandwich and Lifted Random Dual Limit

Asymptotic evaluation of the lifted Random Duality Theory (RDT) upper bound in the large-matrix
proportional regime, together with general rectangular lifted-versus-plain comparisons, channel
scaling and continuity of optimal lifted thresholds, and finite-dimensional moment-generating
function upper and tilted binomial-mode lower bounds.

## Main declarations

- **Rectangular lifted-versus-plain comparison (`Papers.arxiv_2609_18312`)**:
  `plainDualOmega_sub_half_c₃_le_liftedDualObjective`,
  `tendsto_liftedDualObjective_atZero`,
  `liftedRdtBound_le_plainRdtBound`.
- **Channel scaling, threshold optimality, and continuity (`Papers.arxiv_2609_18312`)**:
  `liftedDualIntegral_div_sqrt`,
  `liftedDualIntegral_mul_sqrt_div_one`,
  `isMinOn_liftedDualObjective_liftedOptNu`,
  `continuousAt_liftedOptNu`,
  `continuousOn_liftedOptNu`.
- **Finite-dimensional MGF sandwich and strict-inequality witness (`Papers.arxiv_2609_18312`)**:
  `integral_exp_mul_submatrixMaxLinear_le`,
  `strict_lt_mgf_submatrixMaxLinear_fin_two`,
  `tilted_binomial_le_log_integral_exp_submatrixMaxLinear`.
- **Proportional-regime lifted random dual limit (`Papers.arxiv_2609_18312`)**:
  `eventually_sqrt_mul_liftedRandomDual_le`,
  `tendsto_sqrt_mul_liftedRandomDual_of_plain`.

## Source correspondence

`submatub.tex` (`arXiv:2609.18312v1`, Section 4.1):
- `\label{eq:hlrd1}`–`\label{eq:hlrd4}`: `integral_exp_mul_submatrixMaxLinear_le`,
  `strict_lt_mgf_submatrixMaxLinear_fin_two`,
  `tilted_binomial_le_log_integral_exp_submatrixMaxLinear`.
- `\label{eq:hlrd5}`–`\label{eq:hlrd7}`,
  `\label{eq:thm6eq2}`: `plainDualOmega_sub_half_c₃_le_liftedDualObjective`,
  `tendsto_liftedDualObjective_atZero`, `liftedRdtBound_le_plainRdtBound`,
  `liftedDualIntegral_div_sqrt`, `liftedDualIntegral_mul_sqrt_div_one`,
  `isMinOn_liftedDualObjective_liftedOptNu`, `continuousAt_liftedOptNu`,
  `continuousOn_liftedOptNu`, `eventually_sqrt_mul_liftedRandomDual_le`,
  `tendsto_sqrt_mul_liftedRandomDual_of_plain`.

## Formalization Notes

In `\label{eq:hlrd2}` and `\label{eq:hlrd3}`, commuting the logarithm of the Gaussian expectation
with $\min_{\nu}$ is written with equality at finite dimension, whereas for finite $d \ge 2$ the
left-hand side is strictly smaller (`strict_lt_mgf_submatrixMaxLinear_fin_two`); equality is
recovered asymptotically in the proportional limit (`tendsto_sqrt_mul_liftedRandomDual_of_plain`)
via the tilted binomial-mode bound (`tilted_binomial_le_log_integral_exp_submatrixMaxLinear`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2609_18312

open Matrix ProbabilityTheory Real

/-! ### 1. Rectangular Lifted-vs-Plain Inequality and Small-$c_3$ Limit -/

private lemma exp_integral_le_integral_exp_prob {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ)
    (hexp : Integrable (fun x ↦ Real.exp (f x)) μ) :
    Real.exp (∫ x, f x ∂μ) ≤ ∫ x, Real.exp (f x) ∂μ := by
  let m₀ := ∫ x, f x ∂μ
  have hpt (x : α) : f x - m₀ + 1 ≤ Real.exp (-m₀) * Real.exp (f x) := by
    calc f x - m₀ + 1 ≤ Real.exp (f x - m₀) := Real.add_one_le_exp (f x - m₀)
      _ = Real.exp (-m₀) * Real.exp (f x) := by rw [← Real.exp_add]; ring_nf
  have hint_sub : Integrable (fun x ↦ f x - m₀) μ := hf.sub (integrable_const m₀)
  have hint_lhs : Integrable (fun x ↦ (f x - m₀) + 1) μ := hint_sub.add (integrable_const 1)
  have hle := integral_mono hint_lhs (hexp.const_mul (Real.exp (-m₀))) hpt
  have hlhs_eq : ∫ x, ((f x - m₀) + 1) ∂μ = 1 := by
    rw [integral_add hint_sub (integrable_const 1), integral_sub hf (integrable_const m₀)]
    simp [m₀]
  rw [hlhs_eq, integral_const_mul] at hle
  calc Real.exp m₀ = Real.exp m₀ * 1 := (mul_one _).symm
    _ ≤ Real.exp m₀ * (Real.exp (-m₀) * ∫ x, Real.exp (f x) ∂μ) :=
        mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = ∫ x, Real.exp (f x) ∂μ := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

private lemma neg_plainDualIntegral_le_log_liftedDualIntegral {β c₃ : ℝ}
    (hβ : 0 < β) (hc₃ : 0 < c₃) (ν : ℝ) :
    -(1 / √β) * plainDualIntegral ν ≤ (1 / c₃) * Real.log (liftedDualIntegral c₃ ν β) := by
  let f : ℝ → ℝ := fun z ↦ c₃ * (-(1 / √β) * min (z + ν) 0)
  have hf_eq : f = fun z ↦ (-(c₃ / √β)) * min (z + ν) 0 := by ext z; dsimp [f]; ring
  have hf_int : Integrable f (gaussianReal 0 1) := by
    rw [hf_eq]; exact (integrable_min_add_zero_gaussianReal ν).const_mul _
  have hint_f : ∫ z, f z ∂(gaussianReal 0 1) = -(c₃ / √β) * plainDualIntegral ν := by
    rw [hf_eq, integral_const_mul, integral_min_add_zero_gaussianReal]
  have hjensen := exp_integral_le_integral_exp_prob hf_int
    (integrable_exp_neg_min_gaussianReal hβ c₃ ν)
  rw [hint_f, integral_exp_neg_min_gaussianReal hβ c₃ ν] at hjensen
  have hlog := Real.log_le_log (Real.exp_pos _) hjensen
  rw [Real.log_exp] at hlog
  calc -(1 / √β) * plainDualIntegral ν
      = (1 / c₃) * (-(c₃ / √β) * plainDualIntegral ν) := by field_simp [hc₃.ne']
    _ ≤ (1 / c₃) * Real.log (liftedDualIntegral c₃ ν β) :=
        mul_le_mul_of_nonneg_left hlog (one_div_pos.mpr hc₃).le

/-- Jensen lower bound relating `liftedDualObjective` and the optimal value of `plainDualOmega`:
for $0 < \beta_1 < \alpha$, $0 < \beta_2 < 1$, $c_3 > 0$, and all $\nu_1, \nu_2 \in \mathbb{R}$,
$\omega(\hat{\nu}_1, \hat{\nu}_2) - c_3 / 2 \le
\mathrm{liftedDualObjective}\,\alpha\,\beta_1\,\beta_2\,c_3\,\nu_1\,\nu_2$. -/
theorem plainDualOmega_sub_half_c₃_le_liftedDualObjective {α β₁ β₂ c₃ : ℝ}
    (hβ₁ : 0 < β₁) (hβα : β₁ < α) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1) (hc₃ : 0 < c₃)
    (ν₁ ν₂ : ℝ) :
    plainDualOmega α β₁ β₂ (plainOptNu₁ α β₁) (plainOptNu₂ β₂) - c₃ / 2 ≤
      liftedDualObjective α β₁ β₂ c₃ ν₁ ν₂ := by
  have hα : 0 < α := hβ₁.trans hβα
  have hch₁ : -(α / √β₁) * plainDualIntegral ν₁ ≤
      (α / c₃) * Real.log (liftedDualIntegral c₃ ν₁ β₁) := by
    have h := mul_le_mul_of_nonneg_left
      (neg_plainDualIntegral_le_log_liftedDualIntegral hβ₁ hc₃ ν₁) hα.le
    calc -(α / √β₁) * plainDualIntegral ν₁
        = α * (-(1 / √β₁) * plainDualIntegral ν₁) := by ring
      _ ≤ α * ((1 / c₃) * Real.log (liftedDualIntegral c₃ ν₁ β₁)) := h
      _ = (α / c₃) * Real.log (liftedDualIntegral c₃ ν₁ β₁) := by ring
  have hch₂ := neg_plainDualIntegral_le_log_liftedDualIntegral hβ₂ hc₃ ν₂
  have hopt := plainDualOmega_plainOptNu_le hβ₁ hβα hβ₂ hβ₂1 ν₁ ν₂
  rw [plainDualOmega_def α β₁ β₂ ν₁ ν₂] at hopt
  rw [liftedDualObjective_def]
  linarith

private lemma tendsto_div_mul_log_liftedDualIntegral_atZero {β : ℝ} (hβ : 0 < β) (ν : ℝ) :
    Tendsto (fun c₃ ↦ (1 / c₃) * Real.log (liftedDualIntegral c₃ ν β)) (𝓝[>] (0 : ℝ))
      (𝓝 (-(1 / √β) * plainDualIntegral ν)) := by
  have hd_I : HasDerivAt (fun c ↦ liftedDualIntegral c ν β)
      (-(1 / √β) * plainDualIntegral ν) 0 := by
    refine (hasDerivAt_liftedDualIntegral_c₃ hβ 0 ν).congr_deriv ?_
    simp only [neg_zero, zero_mul, zero_div, Real.exp_zero, one_mul, sub_zero, zero_sub]
    have hrad : √(2 * β * Real.pi) = √β * √(2 * Real.pi) := by
      rw [show 2 * β * Real.pi = β * (2 * Real.pi) by ring, Real.sqrt_mul hβ.le]
    have harg : √2 * ν / 2 = ν / √2 := by
      rw [div_eq_div_iff two_ne_zero (Real.sqrt_pos.mpr two_pos).ne']
      linear_combination ν * Real.sq_sqrt zero_le_two
    rw [hrad, harg, plainDualIntegral_def]
    field_simp [(Real.sqrt_pos.mpr hβ).ne',
      (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)).ne']
    ring
  have hd_log : HasDerivAt (fun c ↦ Real.log (liftedDualIntegral c ν β))
      (-(1 / √β) * plainDualIntegral ν) 0 := by
    simpa only [liftedDualIntegral_zero_left, div_one] using
      hd_I.log (liftedDualIntegral_ne_zero 0 ν β)
  refine ((hasDerivAt_iff_tendsto_slope_left_right.mp hd_log).2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c _
  simp [slope, liftedDualIntegral_zero_left, one_div]

/-- Small-$c_3$ limit of `liftedDualObjective`: for $\beta_1, \beta_2 > 0$ and all
$\alpha, \nu_1, \nu_2 \in \mathbb{R}$, as $c_3 \to 0^+$,
`liftedDualObjective α β₁ β₂ c₃ ν₁ ν₂` converges to `plainDualOmega α β₁ β₂ ν₁ ν₂`. -/
theorem tendsto_liftedDualObjective_atZero {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (α ν₁ ν₂ : ℝ) :
    Tendsto (fun c₃ ↦ liftedDualObjective α β₁ β₂ c₃ ν₁ ν₂) (𝓝[>] (0 : ℝ))
      (𝓝 (plainDualOmega α β₁ β₂ ν₁ ν₂)) := by
  have h0 : Tendsto (fun c₃ : ℝ ↦ -c₃ / 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : (-0 / 2 : ℝ) = 0 := by ring
    exact ((continuous_id.neg.div_const 2).tendsto' 0 0 h).mono_left nhdsWithin_le_nhds
  have h1 := ((tendsto_div_mul_log_liftedDualIntegral_atZero hβ₁ ν₁).const_mul α).add
    (tendsto_const_nhds (x := ν₁ * √β₁))
  have h2 := (tendsto_div_mul_log_liftedDualIntegral_atZero hβ₂ ν₂).add
    (tendsto_const_nhds (x := ν₂ * √β₂))
  have hsum := (h0.add h1).add h2
  refine (hsum.congr fun c₃ ↦ ?_).trans_eq ?_
  · rw [liftedDualObjective_def]; ring
  · exact congr_arg 𝓝 (by rw [plainDualOmega_def]; ring)

/-- Asymptotic lifted-versus-plain RDT inequality in the general rectangular regime: for
$0 < \beta_1 < \alpha$ and $0 < \beta_2 < 1$,
`liftedRdtBound α β₁ β₂ ≤ plainRdtBound α β₁ β₂`. -/
theorem liftedRdtBound_le_plainRdtBound {α β₁ β₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβα : β₁ < α) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1) :
    liftedRdtBound α β₁ β₂ ≤ plainRdtBound α β₁ β₂ := by
  rw [← plainDualOmega_plainOptNu hβ₁ hβα hβ₂ hβ₂1]
  have hlim := (tendsto_liftedDualObjective_atZero hβ₁ hβ₂ α
    (plainOptNu₁ α β₁) (plainOptNu₂ β₂)).const_mul (1 / √(β₁ * β₂))
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with c₃ hc₃
  exact liftedRdtBound_le_of_pos hβ₁ hβα hβ₂ hβ₂1 hc₃ _ _

/-! ### 2. Rectangular Channel Scaling, Optimal Thresholds, and Continuity -/

private lemma liftedDualIntegral_eq_of_div_sqrt_eq {c₁ β₁ c₂ β₂ : ℝ} (ν : ℝ)
    (h : c₁ / √β₁ = c₂ / √β₂) :
    liftedDualIntegral c₁ ν β₁ = liftedDualIntegral c₂ ν β₂ := by
  have hexp (c β : ℝ) : -c * (2 * ν - c / √β) / (2 * √β) =
      -(c / √β) * (2 * ν - c / √β) / 2 := by ring
  rw [liftedDualIntegral_def, liftedDualIntegral_def, hexp, hexp, h]

/-- Channel scaling invariance of `liftedDualIntegral`: for $\alpha > 0$ and $\beta \ge 0$,
`liftedDualIntegral (c₃ / √α) ν (β / α) = liftedDualIntegral c₃ ν β`. -/
theorem liftedDualIntegral_div_sqrt {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (c₃ ν : ℝ) :
    liftedDualIntegral (c₃ / √α) ν (β / α) = liftedDualIntegral c₃ ν β := by
  refine liftedDualIntegral_eq_of_div_sqrt_eq ν ?_
  rw [Real.sqrt_div hβ, div_div_div_cancel_right₀ (Real.sqrt_pos.mpr hα).ne']

/-- Finite-ratio scaling identity for `liftedDualIntegral`: for $1 \le n$ and $1 \le k$,
`liftedDualIntegral (c₃ * √((n : ℝ) / (k : ℝ))) ν 1 = liftedDualIntegral c₃ ν (k / n)`. -/
theorem liftedDualIntegral_mul_sqrt_div_one {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (c₃ ν : ℝ) :
    liftedDualIntegral (c₃ * √((n : ℝ) / (k : ℝ))) ν 1 =
      liftedDualIntegral c₃ ν ((k : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  refine liftedDualIntegral_eq_of_div_sqrt_eq ν ?_
  rw [Real.sqrt_one, div_one, Real.sqrt_div hn_pos.le, Real.sqrt_div hk_pos.le]
  field_simp [(Real.sqrt_pos.mpr hn_pos).ne', (Real.sqrt_pos.mpr hk_pos).ne']

private lemma channel_term_eq_liftedSquareObjective {α β c₃ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hc₃ : c₃ ≠ 0) (ν : ℝ) :
    (α / c₃) * Real.log (liftedDualIntegral c₃ ν β) + ν * √β =
      (√α / 2) * (liftedSquareObjective (c₃ / √α) ν (β / α) + (c₃ / √α) / 2) := by
  have hsα : √α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  rw [liftedSquareObjective_def, liftedDualIntegral_div_sqrt hα hβ c₃ ν, Real.sqrt_div hβ]
  have h1 : (√α / 2) * (2 / (c₃ / √α)) = α / c₃ := by
    field_simp [hc₃, hsα]; exact Real.sq_sqrt hα.le
  have h2 : (√α / 2) * (2 * ν * (√β / √α)) = ν * √β := by field_simp [hsα]
  linear_combination Real.log (liftedDualIntegral c₃ ν β) * h1.symm + h2.symm

/-- Global minimization of `(ν₁, ν₂) ↦ liftedDualObjective α β₁ β₂ c₃ ν₁ ν₂` on
$\mathbb{R} \times \mathbb{R}$ at `(liftedOptNu (c₃ / √α) (β₁ / α), liftedOptNu c₃ β₂)` when
$0 < \beta_1 < \alpha$, $0 < \beta_2 < 1$, and $c_3 > 0$. -/
theorem isMinOn_liftedDualObjective_liftedOptNu {α β₁ β₂ c₃ : ℝ}
    (hβ₁ : 0 < β₁) (hβα : β₁ < α) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1) (hc₃ : 0 < c₃) :
    IsMinOn (fun p : ℝ × ℝ ↦ liftedDualObjective α β₁ β₂ c₃ p.1 p.2) Set.univ
      (liftedOptNu (c₃ / √α) (β₁ / α), liftedOptNu c₃ β₂) := by
  intro ⟨ν₁, ν₂⟩ _
  have hα : 0 < α := hβ₁.trans hβα
  have hc₃α : 0 < c₃ / √α := div_pos hc₃ (Real.sqrt_pos.mpr hα)
  have hβα0 : 0 < β₁ / α := div_pos hβ₁ hα
  have hβα1 : β₁ / α < 1 := (div_lt_one hα).mpr hβα
  have hmin₁ : liftedSquareObjective (c₃ / √α) (liftedOptNu (c₃ / √α) (β₁ / α)) (β₁ / α) ≤
      liftedSquareObjective (c₃ / √α) ν₁ (β₁ / α) :=
    isMinOn_liftedSquareObjective_liftedOptNu hc₃α hβα0 hβα1 (Set.mem_univ ν₁)
  have hmin₂ : liftedSquareObjective c₃ (liftedOptNu c₃ β₂) β₂ ≤
      liftedSquareObjective c₃ ν₂ β₂ :=
    isMinOn_liftedSquareObjective_liftedOptNu hc₃ hβ₂ hβ₂1 (Set.mem_univ ν₂)
  have hdecomp (u₁ u₂ : ℝ) : liftedDualObjective α β₁ β₂ c₃ u₁ u₂ =
      -c₃ / 2 +
        (√α / 2) * (liftedSquareObjective (c₃ / √α) u₁ (β₁ / α) + (c₃ / √α) / 2) +
        (1 / 2) * (liftedSquareObjective c₃ u₂ β₂ + c₃ / 2) := by
    have hch₁ := channel_term_eq_liftedSquareObjective hα hβ₁.le hc₃.ne' u₁
    have hch₂ := channel_term_eq_liftedSquareObjective zero_lt_one hβ₂.le hc₃.ne' u₂
    simp only [Real.sqrt_one, div_one] at hch₂
    rw [liftedDualObjective_def]; linarith
  change liftedDualObjective α β₁ β₂ c₃
      (liftedOptNu (c₃ / √α) (β₁ / α)) (liftedOptNu c₃ β₂) ≤
    liftedDualObjective α β₁ β₂ c₃ ν₁ ν₂
  rw [hdecomp, hdecomp]
  have hsα_nn : 0 ≤ √α / 2 := by positivity
  nlinarith

private def millsQuot (a ν : ℝ) : ℝ := millsRatio (ν - a) / millsRatio (-ν)

private lemma strictAnti_millsQuot (a : ℝ) : StrictAnti (millsQuot a) := by
  intro u v huv
  exact (div_lt_div_of_pos_right (strictAnti_millsRatio (by linarith))
    (millsRatio_pos (-v))).trans
    (div_lt_div_of_pos_left (millsRatio_pos (u - a)) (millsRatio_pos (-u))
      (strictAnti_millsRatio (by linarith)))

private lemma millsQuot_liftedOptNu {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (c : ℝ) :
    millsQuot (c / √β) (liftedOptNu c β) = β / (1 - β) :=
  (isLiftedStationaryPt_iff_millsRatio hβ₀ hβ₁ (liftedOptNu c β) c).mp
    (isLiftedStationaryPt_liftedOptNu hβ₀ hβ₁ c)

/-- Joint continuity of `(c, β) ↦ liftedOptNu c β` at every point `(c, β)` with
$0 < \beta < 1$. -/
theorem continuousAt_liftedOptNu {p : ℝ × ℝ} (hp₀ : 0 < p.2) (hp₁ : p.2 < 1) :
    ContinuousAt (fun q : ℝ × ℝ ↦ liftedOptNu q.1 q.2) p := by
  rw [ContinuousAt, tendsto_order]
  have hcont_rhs : ContinuousAt (fun q : ℝ × ℝ ↦ q.2 / (1 - q.2)) p :=
    continuousAt_snd.div (continuousAt_const.sub continuousAt_snd) (sub_pos.mpr hp₁).ne'
  have hcont_lhs (b : ℝ) : ContinuousAt (fun q : ℝ × ℝ ↦ millsQuot (q.1 / √q.2) b) p := by
    have hdiv : ContinuousAt (fun q : ℝ × ℝ ↦ b - q.1 / √q.2) p :=
      continuousAt_const.sub (continuousAt_fst.div
        (Real.continuous_sqrt.continuousAt.comp continuousAt_snd)
        (Real.sqrt_pos.mpr hp₀).ne')
    exact (continuous_millsRatio.continuousAt.comp hdiv).div_const (millsRatio (-b))
  have hmem_Ioo : ∀ᶠ q : ℝ × ℝ in 𝓝 p, 0 < q.2 ∧ q.2 < 1 :=
    (continuousAt_snd.eventually (Ioi_mem_nhds hp₀)).and
      (continuousAt_snd.eventually (Iio_mem_nhds hp₁))
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · have hlt : p.2 / (1 - p.2) < millsQuot (p.1 / √p.2) b := by
      rw [← millsQuot_liftedOptNu hp₀ hp₁ p.1]
      exact strictAnti_millsQuot (p.1 / √p.2) hb
    have hev := ((hcont_lhs b).sub hcont_rhs).eventually (Ioi_mem_nhds (sub_pos.mpr hlt))
    filter_upwards [hmem_Ioo, hev] with q ⟨hq₀, hq₁⟩ hq_lt
    have hq_ineq : millsQuot (q.1 / √q.2) (liftedOptNu q.1 q.2) < millsQuot (q.1 / √q.2) b := by
      rw [millsQuot_liftedOptNu hq₀ hq₁ q.1]; exact sub_pos.mp hq_lt
    by_contra hle
    exact hq_ineq.not_ge ((strictAnti_millsQuot (q.1 / √q.2)).antitone (not_lt.mp hle))
  · have hlt : millsQuot (p.1 / √p.2) b < p.2 / (1 - p.2) := by
      rw [← millsQuot_liftedOptNu hp₀ hp₁ p.1]
      exact strictAnti_millsQuot (p.1 / √p.2) hb
    have hev := (hcont_rhs.sub (hcont_lhs b)).eventually (Ioi_mem_nhds (sub_pos.mpr hlt))
    filter_upwards [hmem_Ioo, hev] with q ⟨hq₀, hq₁⟩ hq_lt
    have hq_ineq : millsQuot (q.1 / √q.2) b < millsQuot (q.1 / √q.2) (liftedOptNu q.1 q.2) := by
      rw [millsQuot_liftedOptNu hq₀ hq₁ q.1]; exact sub_pos.mp hq_lt
    by_contra hge
    exact hq_ineq.not_ge ((strictAnti_millsQuot (q.1 / √q.2)).antitone (not_lt.mp hge))

/-- Joint continuity of `(c, β) ↦ liftedOptNu c β` on $\mathbb{R} \times (0, 1)$. -/
theorem continuousOn_liftedOptNu :
    ContinuousOn (fun p : ℝ × ℝ ↦ liftedOptNu p.1 p.2) (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) :=
  fun _ hp ↦ (continuousAt_liftedOptNu hp.2.1 hp.2.2).continuousWithinAt

/-! ### 3. Finite-$d$ Moment-Generating Function Sandwich and Strict-Inequality Witness -/

private lemma measurePreserving_neg_pi_gaussianReal (d : ℕ) :
    MeasurePreserving (Neg.neg : (Fin d → ℝ) → (Fin d → ℝ))
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  have h1d : MeasurePreserving (Neg.neg : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) := by
    have hlaw : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
      { aemeasurable := measurable_id.aemeasurable, map_eq := Measure.map_id }
    have hneg := ProbabilityTheory.gaussianReal_neg hlaw
    simp only [neg_zero] at hneg
    exact ⟨measurable_neg, hneg.map_eq⟩
  exact measurePreserving_pi _ _ fun _ : Fin d ↦ h1d

private lemma integral_neg_pi_gaussianReal {d : ℕ} (F : (Fin d → ℝ) → ℝ) :
    ∫ h : Fin d → ℝ, F (-h) ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
      ∫ h : Fin d → ℝ, F h ∂(Measure.pi fun _ ↦ gaussianReal 0 1) :=
  (measurePreserving_neg_pi_gaussianReal d).integral_comp
    (Homeomorph.neg (Fin d → ℝ)).measurableEmbedding F

/-- Finite-dimensional upper bound on the standard Gaussian moment-generating function of
`submatrixMaxLinear`: for $1 \le k \le d$, $c \ge 0$, and $\nu \in \mathbb{R}$,
$\int \exp(c \cdot \mathrm{submatrixMaxLinear}\,k\,h)\,d\gamma^d(h) \le
I^{(2)}(c / \sqrt{k}, \nu; 1)^d \exp(c \nu \sqrt{k})$. -/
theorem integral_exp_mul_submatrixMaxLinear_le {d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d)
    {c : ℝ} (hc : 0 ≤ c) (ν : ℝ) :
    ∫ h : Fin d → ℝ, Real.exp (c * submatrixMaxLinear k h)
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) ≤
      (liftedDualIntegral (c / √(k : ℝ)) ν 1) ^ d * Real.exp (c * ν * √(k : ℝ)) := by
  let μ : Measure (Fin d → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let g : ℝ → ℝ := fun z ↦ Real.exp ((c / √(k : ℝ)) * (-(1 / √(1 : ℝ)) * min (z + ν) 0))
  rw [← integral_neg_pi_gaussianReal (fun h : Fin d → ℝ ↦ Real.exp (c * submatrixMaxLinear k h))]
  have hlhs_int : Integrable (fun h : Fin d → ℝ ↦ Real.exp (c * submatrixMaxLinear k (-h))) μ :=
    (measurePreserving_neg_pi_gaussianReal d).integrable_comp_of_integrable
      (integrable_exp_mul_submatrixMaxLinear_pi_gaussianReal k c)
  have hrhs_int : Integrable (fun h : Fin d → ℝ ↦ (∏ i : Fin d, g (h i)) *
      Real.exp (c * ν * √(k : ℝ))) μ :=
    (Integrable.fintype_prod fun _ : Fin d ↦
      integrable_exp_neg_min_gaussianReal zero_lt_one (c / √(k : ℝ)) ν).mul_const _
  have hmono : ∫ h : Fin d → ℝ, Real.exp (c * submatrixMaxLinear k (-h)) ∂μ ≤
      ∫ h : Fin d → ℝ, (∏ i : Fin d, g (h i)) * Real.exp (c * ν * √(k : ℝ)) ∂μ := by
    refine integral_mono hlhs_int hrhs_int fun h ↦ ?_
    rw [← Real.exp_sum, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hle := mul_le_mul_of_nonneg_left (submatrixMaxLinear_neg_le hk hkd h ν) hc
    have hsum : ∑ i : Fin d, (c / √(k : ℝ)) * (-(1 / √(1 : ℝ)) * min (h i + ν) 0) =
        c * (-(1 / √(k : ℝ)) * ∑ i : Fin d, min (h i + ν) 0) := by
      rw [Real.sqrt_one, div_one, ← mul_assoc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]; linarith
  refine hmono.trans_eq ?_
  rw [integral_mul_const, integral_fintype_prod_eq_pow g, Fintype.card_fin,
    integral_exp_neg_min_gaussianReal zero_lt_one (c / √(k : ℝ)) ν]

/-- Strict finite-dimensional gap at $d = 2$, $k = 1$, $c = 1$: the cumulant-generating value
$\log \int \exp(\mathrm{submatrixMaxLinear}\,1\,h)\,d\gamma^2(h)$ is strictly smaller than
$\inf_{\nu \in \mathbb{R}} (2 \log I^{(2)}(1, \nu; 1) + \nu)$. -/
theorem strict_lt_mgf_submatrixMaxLinear_fin_two :
    Real.log (∫ h : Fin 2 → ℝ, Real.exp (submatrixMaxLinear 1 h)
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) <
      sInf (Set.range fun ν : ℝ ↦ 2 * Real.log (liftedDualIntegral 1 ν 1) + ν) := by
  let μ : Measure (Fin 2 → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let ν₀ : ℝ := liftedOptNu (1 / √2) (1 / 2)
  have hscale (ν : ℝ) : 2 * Real.log (liftedDualIntegral 1 ν 1) + ν =
      (√2 / 2) * (liftedSquareObjective (1 / √2) ν (1 / 2) + (1 / √2) / 2) := by
    simpa using channel_term_eq_liftedSquareObjective two_pos zero_le_one one_ne_zero ν
  have hmin_ν₀ (ν : ℝ) : 2 * Real.log (liftedDualIntegral 1 ν₀ 1) + ν₀ ≤
      2 * Real.log (liftedDualIntegral 1 ν 1) + ν := by
    rw [hscale ν₀, hscale ν]
    have hmin : liftedSquareObjective (1 / √2) ν₀ (1 / 2) ≤
        liftedSquareObjective (1 / √2) ν (1 / 2) :=
      isMinOn_liftedSquareObjective_liftedOptNu
        (by positivity : (0 : ℝ) < 1 / √2) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) (Set.mem_univ ν)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hsInf : sInf (Set.range fun ν : ℝ ↦ 2 * Real.log (liftedDualIntegral 1 ν 1) + ν) =
      2 * Real.log (liftedDualIntegral 1 ν₀ 1) + ν₀ :=
    le_antisymm (csInf_le ⟨_, by rintro _ ⟨ν, rfl⟩; exact hmin_ν₀ ν⟩ ⟨ν₀, rfl⟩)
      (le_csInf (Set.range_nonempty _) (by rintro _ ⟨ν, rfl⟩; exact hmin_ν₀ ν))
  rw [hsInf]
  let F : (Fin 2 → ℝ) → ℝ := fun h ↦ Real.exp (1 * submatrixMaxLinear 1 (-h))
  let G : (Fin 2 → ℝ) → ℝ := fun h ↦
    (∏ i : Fin 2, Real.exp ((1 / √(1 : ℝ)) * (-(1 / √(1 : ℝ)) * min (h i + ν₀) 0))) *
      Real.exp (1 * ν₀ * √(1 : ℝ))
  have hF_int : Integrable F μ :=
    (measurePreserving_neg_pi_gaussianReal 2).integrable_comp_of_integrable
      (integrable_exp_mul_submatrixMaxLinear_pi_gaussianReal (m := 2) 1 1)
  have hG_int : Integrable G μ :=
    (Integrable.fintype_prod fun _ : Fin 2 ↦
      integrable_exp_neg_min_gaussianReal zero_lt_one (1 / √(1 : ℝ)) ν₀).mul_const _
  have hFG_le (h : Fin 2 → ℝ) : F h ≤ G h := by
    dsimp [F, G]
    rw [← Real.exp_sum, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hle := submatrixMaxLinear_neg_le (m := 2) (k := 1) le_rfl (by omega) h ν₀
    simp only [Nat.cast_one, Real.sqrt_one, div_one, mul_one, one_mul, Fin.sum_univ_two] at hle ⊢
    linarith
  have hdiff_pos : 0 < ∫ h : Fin 2 → ℝ, (G h - F h) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun h ↦ sub_nonneg.mpr (hFG_le h))
      (hG_int.sub hF_int)]
    let B : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 ↦ Set.Iic (-ν₀ - 1)
    have hB_sub : B ⊆ Function.support (fun h ↦ G h - F h) := by
      intro h hh
      have hh0 : h 0 ≤ -ν₀ - 1 := hh 0 trivial
      have hh1 : h 1 ≤ -ν₀ - 1 := hh 1 trivial
      rw [Function.mem_support, sub_ne_zero]
      refine (?_ : F h < G h).ne'
      dsimp [F, G]
      rw [← Real.exp_sum, ← Real.exp_add]
      refine Real.exp_lt_exp.mpr ?_
      rw [submatrixMaxLinear_eq_sup'_powersetCard le_rfl (by omega) (-h)]
      simp only [Nat.cast_one, Real.sqrt_one, div_one, one_mul, mul_one, Fin.sum_univ_two]
      rw [min_eq_left (by linarith), min_eq_left (by linarith)]
      have hsup : ((Finset.univ : Finset (Fin 2)).powersetCard 1).sup'
          (Finset.powersetCard_nonempty.mpr (by simp)) (fun S ↦ ∑ i ∈ S, (-h) i) ≤
          -h 0 - h 1 - ν₀ - 1 := by
        refine Finset.sup'_le _ _ fun S hS ↦ ?_
        obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hS).2
        fin_cases i <;> simp <;> linarith
      linarith
    have hB_pos : 0 < μ B := by
      rw [Measure.pi_pi, Fin.prod_univ_two, ← ProbabilityTheory.ofReal_cdf,
        ← show - -(-ν₀ - 1) = -ν₀ - 1 by ring, ← gaussianQ_eq_cdf_neg]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (gaussianQ_pos _)).ne'
        (ENNReal.ofReal_pos.mpr (gaussianQ_pos _)).ne'
    exact hB_pos.trans_le (measure_mono hB_sub)
  have hint_lt : ∫ h : Fin 2 → ℝ, Real.exp (submatrixMaxLinear 1 h) ∂μ <
      (liftedDualIntegral 1 ν₀ 1) ^ 2 * Real.exp ν₀ := by
    have hF_eq : ∫ h : Fin 2 → ℝ, Real.exp (submatrixMaxLinear 1 h) ∂μ = ∫ h, F h ∂μ := by
      simpa [F] using
        (integral_neg_pi_gaussianReal fun h : Fin 2 → ℝ ↦ Real.exp (submatrixMaxLinear 1 h)).symm
    have hG_eq : ∫ h, G h ∂μ = (liftedDualIntegral 1 ν₀ 1) ^ 2 * Real.exp ν₀ := by
      dsimp [G]
      rw [integral_mul_const,
        integral_fintype_prod_eq_pow (fun z : ℝ ↦
          Real.exp ((1 / √(1 : ℝ)) * (-(1 / √(1 : ℝ)) * min (z + ν₀) 0))),
        Fintype.card_fin, integral_exp_neg_min_gaussianReal zero_lt_one (1 / √(1 : ℝ)) ν₀,
        Real.sqrt_one, div_one, one_mul, mul_one]
    rw [integral_sub hG_int hF_int] at hdiff_pos
    linarith
  have hexp_rhs : (liftedDualIntegral 1 ν₀ 1) ^ 2 * Real.exp ν₀ =
      Real.exp (2 * Real.log (liftedDualIntegral 1 ν₀ 1) + ν₀) := by
    rw [Real.exp_add, show (2 : ℝ) * Real.log (liftedDualIntegral 1 ν₀ 1) =
        Real.log ((liftedDualIntegral 1 ν₀ 1) ^ 2) by rw [Real.log_pow]; norm_num,
      Real.exp_log (pow_pos (liftedDualIntegral_pos 1 ν₀ 1) 2)]
  rw [hexp_rhs] at hint_lt
  exact (Real.log_lt_log
    (by simpa using integral_exp_mul_submatrixMaxLinear_pi_gaussianReal_pos (m := 2) 1 1)
    hint_lt).trans_eq (Real.log_exp _)

private lemma nat_choose_mul_pow_le_mode {d k : ℕ} (hkd : k ≤ d) :
    ∀ j ≤ d, d.choose j * k ^ j * (d - k) ^ (d - j) ≤
      d.choose k * k ^ k * (d - k) ^ (d - k) := by
  let term (j : ℕ) : ℕ := d.choose j * k ^ j * (d - k) ^ (d - j)
  have hstep (j : ℕ) (hjd : j + 1 ≤ d) :
      term (j + 1) * (j + 1) =
        d.choose j * k ^ j * (d - k) ^ (d - (j + 1)) * ((d - j) * k) ∧
      term j * (j + 1) =
        d.choose j * k ^ j * (d - k) ^ (d - (j + 1)) * ((d - k) * (j + 1)) := by
    have hsub : d - j = d - (j + 1) + 1 := by omega
    refine ⟨?_, ?_⟩
    · dsimp [term]
      calc d.choose (j + 1) * k ^ (j + 1) * (d - k) ^ (d - (j + 1)) * (j + 1)
          = (d.choose (j + 1) * (j + 1)) * k ^ (j + 1) * (d - k) ^ (d - (j + 1)) := by ring
        _ = (d.choose j * (d - j)) * (k ^ j * k) * (d - k) ^ (d - (j + 1)) := by
            rw [Nat.choose_succ_right_eq, pow_succ]
        _ = d.choose j * k ^ j * (d - k) ^ (d - (j + 1)) * ((d - j) * k) := by ring
    · dsimp [term]
      rw [hsub, pow_succ]
      ring
  have hup (m : ℕ) : k + m ≤ d → term (k + m) ≤ term k := by
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      refine le_trans ?_ (ih (by omega))
      obtain ⟨hs1, hs0⟩ := hstep (k + m) (by omega)
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos (k + m))
      rw [show k + (m + 1) = k + m + 1 by omega, hs1, hs0]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
  have hdown (m : ℕ) : m ≤ k → term (k - m) ≤ term k := by
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      refine le_trans ?_ (ih (by omega))
      let j := k - (m + 1)
      have hj_succ : j + 1 = k - m := by omega
      obtain ⟨hs1, hs0⟩ := hstep j (by omega)
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos j)
      rw [← hj_succ, hs0, hs1]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
  intro j hjd
  by_cases hjk : j ≤ k
  · simpa [Nat.sub_sub_self hjk] using hdown (k - j) (Nat.sub_le k j)
  · simpa [Nat.add_sub_of_le (by omega : k ≤ j)] using hup (j - k) (by omega)

private lemma one_div_add_one_le_choose_mul_pow {d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) :
    let p : ℝ := (k : ℝ) / (d : ℝ)
    (1 : ℝ) / ((d : ℝ) + 1) ≤ (d.choose k : ℝ) * p ^ k * (1 - p) ^ (d - k) := by
  intro p
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (hk.trans hkd)
  have hsum_nat : d ^ d ≤ (d + 1) * (d.choose k * k ^ k * (d - k) ^ (d - k)) := by
    calc d ^ d = (k + (d - k)) ^ d := by rw [Nat.add_sub_of_le hkd]
      _ = ∑ j ∈ Finset.range (d + 1), k ^ j * (d - k) ^ (d - j) * d.choose j :=
          add_pow k (d - k) d
      _ ≤ ∑ _ ∈ Finset.range (d + 1), (d.choose k * k ^ k * (d - k) ^ (d - k)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [show k ^ j * (d - k) ^ (d - j) * d.choose j =
            d.choose j * k ^ j * (d - k) ^ (d - j) by ring]
          exact nat_choose_mul_pow_le_mode hkd j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      _ = (d + 1) * (d.choose k * k ^ k * (d - k) ^ (d - k)) := by simp
  have hcast : ((d : ℝ) ^ d) ≤
      ((d : ℝ) + 1) * ((d.choose k : ℝ) * (k : ℝ) ^ k * ((d - k : ℕ) : ℝ) ^ (d - k)) := by
    exact_mod_cast hsum_nat
  have h1p : 1 - p = ((d - k : ℕ) : ℝ) / (d : ℝ) := by
    dsimp [p]; rw [Nat.cast_sub hkd]; field_simp [hd_pos.ne']
  have hclear : ((d.choose k : ℝ) * p ^ k * (1 - p) ^ (d - k)) * (d : ℝ) ^ d =
      (d.choose k : ℝ) * (k : ℝ) ^ k * ((d - k : ℕ) : ℝ) ^ (d - k) := by
    rw [h1p]; dsimp [p]
    rw [div_pow, div_pow, show (d : ℝ) ^ d = (d : ℝ) ^ k * (d : ℝ) ^ (d - k) by
      rw [← pow_add, Nat.add_sub_of_le hkd]]
    field_simp [(pow_pos hd_pos k).ne', (pow_pos hd_pos (d - k)).ne']
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) + 1)]
  refine le_of_mul_le_mul_right ?_ (pow_pos hd_pos d)
  calc 1 * (d : ℝ) ^ d = (d : ℝ) ^ d := one_mul _
    _ ≤ ((d : ℝ) + 1) * ((d.choose k : ℝ) * (k : ℝ) ^ k * ((d - k : ℕ) : ℝ) ^ (d - k)) := hcast
    _ = (d.choose k : ℝ) * p ^ k * (1 - p) ^ (d - k) * ((d : ℝ) + 1) * (d : ℝ) ^ d := by
        rw [← hclear]; ring

/-- Tilted binomial-mode finite-dimensional lower bound on the Gaussian cumulant-generating
function of `submatrixMaxLinear`: for $1 \le k < d$ and $a > 0$, with $p = k / d$,
$c^* = a \sqrt{p}$, $\nu^* = \mathrm{liftedOptNu}\,c^*\,p$, and
$M = I^{(2)}(c^*, \nu^*; p)$,
$d \log M + a k \nu^* - \log(d + 1) \le
\log \int \exp(a \sqrt{k}\,\mathrm{submatrixMaxLinear}\,k\,h)\,d\gamma^d(h)$. -/
theorem tilted_binomial_le_log_integral_exp_submatrixMaxLinear {d k : ℕ}
    (hk : 1 ≤ k) (hkd : k < d) {a : ℝ} (ha : 0 < a) :
    let p : ℝ := (k : ℝ) / (d : ℝ)
    let c : ℝ := a * √p
    let ν : ℝ := liftedOptNu c p
    let M : ℝ := liftedDualIntegral c ν p
    (d : ℝ) * Real.log M + a * (k : ℝ) * ν - Real.log ((d : ℝ) + 1) ≤
      Real.log (∫ h : Fin d → ℝ, Real.exp (a * √(k : ℝ) * submatrixMaxLinear k h)
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) := by
  intro p c ν M
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (hk.trans hkd.le)
  have hp₀ : 0 < p := div_pos hk_pos hd_pos
  have hp₁ : p < 1 := (div_lt_one hd_pos).mpr (Nat.cast_lt.mpr hkd)
  have hc_div : c / √p = a := mul_div_cancel_right₀ a (Real.sqrt_pos.mpr hp₀).ne'
  let g : ℝ → ℝ := fun z ↦ Real.exp (c * (-(1 / √p) * min (z + ν) 0))
  have hg_eq (z : ℝ) : g z = Real.exp (-a * min (z + ν) 0) := by
    dsimp [g]; congr 1
    calc c * (-(1 / √p) * min (z + ν) 0) = -(c / √p) * min (z + ν) 0 := by ring
      _ = -a * min (z + ν) 0 := by rw [hc_div]
  have hg_int : Integrable g (gaussianReal 0 1) := integrable_exp_neg_min_gaussianReal hp₀ c ν
  have hg_total : ∫ z, g z ∂(gaussianReal 0 1) = M := integral_exp_neg_min_gaussianReal hp₀ c ν
  have hg_Ioi : ∫ z in Set.Ioi (-ν), g z ∂(gaussianReal 0 1) = (1 - p) * M := by
    have hcongr : Set.EqOn g (fun _ ↦ (1 : ℝ)) (Set.Ioi (-ν)) := fun z hz ↦ by
      rw [hg_eq, min_eq_right (by linarith [Set.mem_Ioi.mp hz]), mul_zero, Real.exp_zero]
    have hM_eq : M = gaussianQ (-ν) / (1 - p) := by
      dsimp [M, ν]
      rw [liftedDualIntegral_liftedOptNu hp₀ hp₁ c, ← erfc_neg_sqrt_two_mul_div_two]
      field_simp [(sub_pos.mpr hp₁).ne']
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_const, smul_eq_mul, mul_one,
      ← gaussianQ_eq_measureReal_Ioi, hM_eq, mul_div_cancel₀ _ (sub_pos.mpr hp₁).ne']
  have hg_Iic : ∫ z in Set.Iic (-ν), g z ∂(gaussianReal 0 1) = p * M := by
    have hadd := integral_add_compl (s := Set.Ioi (-ν)) measurableSet_Ioi hg_int
    rw [Set.compl_Ioi, hg_Ioi, hg_total] at hadd
    linarith
  let μ : Measure (Fin d → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let E (S : Finset (Fin d)) : Set (Fin d → ℝ) :=
    Set.univ.pi fun i : Fin d ↦ if i ∈ S then Set.Iic (-ν) else Set.Ioi (-ν)
  let P : Finset (Finset (Fin d)) := (Finset.univ : Finset (Fin d)).powersetCard k
  let F : (Fin d → ℝ) → ℝ := fun h ↦ Real.exp (a * √(k : ℝ) * submatrixMaxLinear k (-h))
  have hF_int : Integrable F μ :=
    (measurePreserving_neg_pi_gaussianReal d).integrable_comp_of_integrable
      (integrable_exp_mul_submatrixMaxLinear_pi_gaussianReal k (a * √(k : ℝ)))
  have hE_meas (S : Finset (Fin d)) : MeasurableSet (E S) :=
    MeasurableSet.univ_pi fun i ↦ by split_ifs; exacts [measurableSet_Iic, measurableSet_Ioi]
  have hE_disj : Set.Pairwise (↑P) (Function.onFun Disjoint E) := by
    intro S _ T _ hST
    rw [Function.onFun, Set.disjoint_left]
    intro h hhS hhT
    have hex : ∃ i : Fin d, (i ∈ S ∧ i ∉ T) ∨ (i ∉ S ∧ i ∈ T) := by
      by_contra hno
      refine hST (Finset.ext fun i ↦ ⟨fun hiS ↦ ?_, fun hiT ↦ ?_⟩)
      · by_contra hiT; exact hno ⟨i, Or.inl ⟨hiS, hiT⟩⟩
      · by_contra hiS; exact hno ⟨i, Or.inr ⟨hiS, hiT⟩⟩
    rcases hex with ⟨i, ⟨hiS, hiT⟩ | ⟨hiS, hiT⟩⟩
    · have h1 := hhS i trivial; have h2 := hhT i trivial
      simp only [hiS, hiT, ↓reduceIte, Set.mem_Iic, Set.mem_Ioi] at h1 h2; linarith
    · have h1 := hhS i trivial; have h2 := hhT i trivial
      simp only [hiS, hiT, ↓reduceIte, Set.mem_Iic, Set.mem_Ioi] at h1 h2; linarith
  have hE_int (S : Finset (Fin d)) (hS : S ∈ P) :
      p ^ k * (1 - p) ^ (d - k) * M ^ d * Real.exp (a * (k : ℝ) * ν) ≤
        ∫ h in E S, F h ∂μ := by
    have hS_card : S.card = k := (Finset.mem_powersetCard.mp hS).2
    have hprod_int : IntegrableOn (fun h : Fin d → ℝ ↦
        (∏ i : Fin d, g (h i)) * Real.exp (a * (k : ℝ) * ν)) (E S) μ :=
      ((Integrable.fintype_prod fun _ : Fin d ↦ hg_int).mul_const _).integrableOn
    have hpt : ∀ h ∈ E S, (∏ i : Fin d, g (h i)) * Real.exp (a * (k : ℝ) * ν) ≤ F h := by
      intro h hh
      dsimp [F]
      simp_rw [hg_eq]
      rw [← Real.exp_sum, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hite (i : Fin d) : -min (h i + ν) 0 = if i ∈ S then -h i - ν else 0 := by
        have hhi := hh i trivial
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceIte] at hhi ⊢
          rw [min_eq_left (by linarith [Set.mem_Iic.mp hhi])]; ring
        · simp only [hi, ↓reduceIte] at hhi ⊢
          rw [min_eq_right (by linarith [Set.mem_Ioi.mp hhi]), neg_zero]
      have hsum_min : ∑ i : Fin d, -min (h i + ν) 0 = (∑ i ∈ S, (-h) i) - (k : ℝ) * ν := by
        simp_rw [hite]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hS_card]
        rfl
      have hsup : ∑ i ∈ S, (-h) i ≤
          ((Finset.univ : Finset (Fin d)).powersetCard k).sup'
            (Finset.powersetCard_nonempty.mpr (by simpa using hkd.le))
            (fun T ↦ ∑ i ∈ T, (-h) i) :=
        Finset.le_sup' (fun T : Finset (Fin d) ↦ ∑ i ∈ T, (-h) i) hS
      rw [submatrixMaxLinear_eq_sup'_powersetCard hk hkd.le (-h)]
      have hsk_ne : √(k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
      have hcancel : a * √(k : ℝ) *
          (1 / √(k : ℝ) * ((Finset.univ : Finset (Fin d)).powersetCard k).sup'
            (Finset.powersetCard_nonempty.mpr (by simpa using hkd.le))
            (fun T ↦ ∑ i ∈ T, (-h) i)) =
          a * ((Finset.univ : Finset (Fin d)).powersetCard k).sup'
            (Finset.powersetCard_nonempty.mpr (by simpa using hkd.le))
            (fun T ↦ ∑ i ∈ T, (-h) i) := by field_simp [hsk_ne]
      rw [hcancel, show (∑ i : Fin d, -a * min (h i + ν) 0) =
        a * ∑ i : Fin d, -min (h i + ν) 0 by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        hsum_min]
      nlinarith [mul_le_mul_of_nonneg_left hsup ha.le]
    have hmono := setIntegral_mono_on hprod_int hF_int.integrableOn (hE_meas S) hpt
    refine le_trans (le_of_eq ?_) hmono
    rw [Measure.restrict_pi_pi, integral_mul_const,
      integral_fintype_prod_eq_prod (fun _ : Fin d ↦ g)]
    congr 1
    have hfactor (i : Fin d) :
        (∫ z, g z ∂(gaussianReal 0 1).restrict (if i ∈ S then Set.Iic (-ν) else Set.Ioi (-ν))) =
          if i ∈ S then p * M else (1 - p) * M := by
      split_ifs <;> simp [hg_Iic, hg_Ioi]
    simp_rw [hfactor]
    rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const,
      Finset.prod_const, hS_card]
    have hnot_card : (Finset.univ.filter fun x : Fin d ↦ x ∉ S).card = d - k := by
      rw [Finset.filter_not, Finset.card_sdiff, Finset.inter_univ, Finset.filter_mem_eq_inter,
        Finset.univ_inter, Finset.card_fin, hS_card]
    rw [hnot_card, mul_pow, mul_pow,
      show p ^ k * M ^ k * ((1 - p) ^ (d - k) * M ^ (d - k)) =
        p ^ k * (1 - p) ^ (d - k) * (M ^ k * M ^ (d - k)) by ring,
      ← pow_add, Nat.add_sub_of_le hkd.le]
  have hsum_le : ((d.choose k : ℝ) * p ^ k * (1 - p) ^ (d - k)) *
      (M ^ d * Real.exp (a * (k : ℝ) * ν)) ≤
      ∫ h : Fin d → ℝ, Real.exp (a * √(k : ℝ) * submatrixMaxLinear k h) ∂μ := by
    have hcard : P.card = d.choose k := by
      simp [P]
    calc ((d.choose k : ℝ) * p ^ k * (1 - p) ^ (d - k)) * (M ^ d * Real.exp (a * (k : ℝ) * ν))
        = ∑ _ ∈ P, (p ^ k * (1 - p) ^ (d - k) * M ^ d * Real.exp (a * (k : ℝ) * ν)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
      _ ≤ ∑ S ∈ P, ∫ h in E S, F h ∂μ := Finset.sum_le_sum hE_int
      _ = ∫ h in ⋃ S ∈ P, E S, F h ∂μ :=
          (integral_biUnion_finset P (fun S _ ↦ hE_meas S) hE_disj
            fun S _ ↦ hF_int.integrableOn).symm
      _ ≤ ∫ h, F h ∂μ := setIntegral_le_integral hF_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      _ = ∫ h : Fin d → ℝ, Real.exp (a * √(k : ℝ) * submatrixMaxLinear k h) ∂μ :=
          integral_neg_pi_gaussianReal
            (fun h : Fin d → ℝ ↦ Real.exp (a * √(k : ℝ) * submatrixMaxLinear k h))
  have hM_pos : 0 < M := liftedDualIntegral_pos c ν p
  have hmode := one_div_add_one_le_choose_mul_pow hk hkd.le
  have hcomb : (1 / ((d : ℝ) + 1)) * (M ^ d * Real.exp (a * (k : ℝ) * ν)) ≤
      ∫ h : Fin d → ℝ, Real.exp (a * √(k : ℝ) * submatrixMaxLinear k h) ∂μ :=
    (mul_le_mul_of_nonneg_right hmode (by positivity)).trans hsum_le
  have hlog := Real.log_le_log (by positivity) hcomb
  rwa [Real.log_mul (by positivity) (by positivity), one_div, Real.log_inv,
    Real.log_mul (pow_pos hM_pos d).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp,
    show -Real.log ((d : ℝ) + 1) + ((d : ℝ) * Real.log M + a * (k : ℝ) * ν) =
      (d : ℝ) * Real.log M + a * (k : ℝ) * ν - Real.log ((d : ℝ) + 1) by ring] at hlog

/-! ### 4. Proportional-Regime Lifted Random Dual Limit -/

private lemma eventually_bounds_of_proportional {m k₁ k₂ : ℕ → ℕ} {α β₁ β₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβα : β₁ < α) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 α))
    (hk₁ : Tendsto (fun n : ℕ ↦ (k₁ n : ℝ) / (n : ℝ)) atTop (𝓝 β₁))
    (hk₂ : Tendsto (fun n : ℕ ↦ (k₂ n : ℝ) / (n : ℝ)) atTop (𝓝 β₂)) :
    ∀ᶠ n in atTop, 1 ≤ n ∧ 1 ≤ k₁ n ∧ k₁ n < m n ∧ 1 ≤ k₂ n ∧ k₂ n < n := by
  have hev₁ := hk₁.eventually (Ioi_mem_nhds hβ₁)
  have hev_diff := (hm.sub hk₁).eventually (Ioi_mem_nhds (sub_pos.mpr hβα))
  have hev₂ := hk₂.eventually (Ioo_mem_nhds hβ₂ hβ₂1)
  filter_upwards [eventually_ge_atTop 1, hev₁, hev_diff, hev₂] with n hn h1 hdiff ⟨h20, h21⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk₁_pos : 0 < (k₁ n : ℝ) := (div_pos_iff_of_pos_right hn_pos).mp h1
  have hk₁m : (k₁ n : ℝ) < (m n : ℝ) := by
    rw [← sub_div] at hdiff
    exact sub_pos.mp ((div_pos_iff_of_pos_right hn_pos).mp hdiff)
  have hk₂_pos : 0 < (k₂ n : ℝ) := (div_pos_iff_of_pos_right hn_pos).mp h20
  have hk₂n : (k₂ n : ℝ) < (n : ℝ) := (div_lt_one hn_pos).mp h21
  exact ⟨hn, Nat.cast_pos.mp hk₁_pos, Nat.cast_lt.mp hk₁m,
    Nat.cast_pos.mp hk₂_pos, Nat.cast_lt.mp hk₂n⟩

private lemma div_sqrt_mul_liftedRandomDualObj_le {m n k₁ k₂ : ℕ}
    (hn : 1 ≤ n) (hk₁ : 1 ≤ k₁) (hk₁m : k₁ ≤ m) (hk₂ : 1 ≤ k₂) (hk₂n : k₂ ≤ n)
    {c₃ : ℝ} (hc₃ : 0 < c₃) (ν₁ ν₂ : ℝ) :
    (1 / √(n : ℝ)) * liftedRandomDualObj m n k₁ k₂ (c₃ * √(n : ℝ)) ≤
      liftedDualObjective ((m : ℝ) / n) ((k₁ : ℝ) / n) ((k₂ : ℝ) / n) c₃ ν₁ ν₂ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hch {d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) (ν : ℝ) :
      (1 / √(n : ℝ)) * ((1 / (c₃ * √(n : ℝ))) *
        Real.log (∫ h : Fin d → ℝ, Real.exp ((c₃ * √(n : ℝ)) * submatrixMaxLinear k h)
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1))) ≤
      (((d : ℝ) / n) / c₃) * Real.log (liftedDualIntegral c₃ ν ((k : ℝ) / n)) +
        ν * √((k : ℝ) / n) := by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hle := integral_exp_mul_submatrixMaxLinear_le hk hkd (mul_pos hc₃ hsn_pos).le ν
    have harg : (c₃ * √(n : ℝ)) / √(k : ℝ) = c₃ * √((n : ℝ) / (k : ℝ)) := by
      rw [Real.sqrt_div hn_pos.le, mul_div_assoc]
    rw [harg, liftedDualIntegral_mul_sqrt_div_one hn hk c₃ ν] at hle
    have hlog := Real.log_le_log
      (integral_exp_mul_submatrixMaxLinear_pi_gaussianReal_pos k (c₃ * √(n : ℝ))) hle
    rw [Real.log_mul (pow_pos (liftedDualIntegral_pos _ _ _) d).ne' (Real.exp_pos _).ne',
      Real.log_pow, Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog
      (by positivity : (0 : ℝ) ≤ (1 / √(n : ℝ)) * (1 / (c₃ * √(n : ℝ))))
    rw [mul_assoc] at hmul
    refine hmul.trans_eq ?_
    rw [Real.sqrt_div hk_pos.le]
    field_simp [hc₃.ne', hsn_pos.ne', hn_pos.ne']
    linear_combination (↑d * Real.log (liftedDualIntegral c₃ ν ((k : ℝ) / n))) *
      (Real.mul_self_sqrt hn_pos.le).symm
  rw [liftedRandomDualObj_def, liftedDualObjective_def, mul_add, mul_add]
  have h0 : (1 / √(n : ℝ)) * -(c₃ * √(n : ℝ) / 2) = -c₃ / 2 := by
    field_simp [hsn_pos.ne']
  have h1 := hch hk₁ hk₁m ν₁
  have h2 := hch hk₂ hk₂n ν₂
  rw [div_self hn_pos.ne'] at h2
  linarith

private lemma liftedDualObjective_sub_le_div_sqrt_mul_liftedRandomDualObj {m n k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₁m : k₁ < m) (hk₂ : 1 ≤ k₂) (hk₂n : k₂ < n) {c₃ : ℝ} (hc₃ : 0 < c₃) :
    let α' := (m : ℝ) / n
    let β₁' := (k₁ : ℝ) / n
    let β₂' := (k₂ : ℝ) / n
    liftedDualObjective α' β₁' β₂' c₃
        (liftedOptNu (c₃ / √α') (β₁' / α')) (liftedOptNu c₃ β₂') -
      (Real.log ((m : ℝ) + 1) + Real.log ((n : ℝ) + 1)) / ((n : ℝ) * c₃) ≤
      (1 / √(n : ℝ)) * liftedRandomDualObj m n k₁ k₂ (c₃ * √(n : ℝ)) := by
  intro α' β₁' β₂'
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hk₂.trans hk₂n.le)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (hk₁.trans hk₁m.le)
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hch {d k : ℕ} (hk : 1 ≤ k) (hkd : k < d) :
      let α_d := (d : ℝ) / n
      let β_d := (k : ℝ) / n
      let ν_d := liftedOptNu (c₃ / √α_d) (β_d / α_d)
      (α_d / c₃) * Real.log (liftedDualIntegral c₃ ν_d β_d) + ν_d * √β_d -
        Real.log ((d : ℝ) + 1) / ((n : ℝ) * c₃) ≤
      (1 / √(n : ℝ)) * ((1 / (c₃ * √(n : ℝ))) *
        Real.log (∫ h : Fin d → ℝ, Real.exp ((c₃ * √(n : ℝ)) * submatrixMaxLinear k h)
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1))) := by
    intro α_d β_d ν_d
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (hk.trans hkd.le)
    have hk_pos' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hαd_pos : 0 < α_d := div_pos hd_pos hn_pos
    let a : ℝ := c₃ * √(n : ℝ) / √(k : ℝ)
    have ha : 0 < a := div_pos (mul_pos hc₃ hsn_pos) (Real.sqrt_pos.mpr hk_pos')
    have hp_eq : (k : ℝ) / (d : ℝ) = β_d / α_d := by
      dsimp [β_d, α_d]; rw [div_div_div_cancel_right₀ hn_pos.ne']
    have hc_eq : a * √((k : ℝ) / (d : ℝ)) = c₃ / √α_d := by
      dsimp [a, α_d]
      rw [Real.sqrt_div hk_pos'.le, Real.sqrt_div hd_pos.le]
      field_simp [(Real.sqrt_pos.mpr hk_pos').ne', (Real.sqrt_pos.mpr hd_pos).ne', hsn_pos.ne']
    have hM_eq : liftedDualIntegral (c₃ / √α_d) ν_d (β_d / α_d) =
        liftedDualIntegral c₃ ν_d β_d :=
      liftedDualIntegral_div_sqrt hαd_pos (div_nonneg hk_pos'.le hn_pos.le) c₃ ν_d
    have hlb := tilted_binomial_le_log_integral_exp_submatrixMaxLinear hk hkd ha
    dsimp only at hlb
    have hak : a * √(k : ℝ) = c₃ * √(n : ℝ) :=
      div_mul_cancel₀ _ (Real.sqrt_pos.mpr hk_pos').ne'
    rw [hc_eq, hp_eq, show liftedOptNu (c₃ / √α_d) (β_d / α_d) = ν_d from rfl, hM_eq, hak] at hlb
    have hmul := mul_le_mul_of_nonneg_left hlb
      (by positivity : (0 : ℝ) ≤ (1 / √(n : ℝ)) * (1 / (c₃ * √(n : ℝ))))
    rw [mul_assoc (1 / √(n : ℝ)) (1 / (c₃ * √(n : ℝ))),
      mul_assoc (1 / √(n : ℝ)) (1 / (c₃ * √(n : ℝ)))] at hmul
    refine (le_of_eq ?_).trans hmul
    dsimp [a, α_d, β_d]
    rw [Real.sqrt_div hk_pos'.le]
    field_simp [hc₃.ne', hsn_pos.ne', hn_pos.ne', (Real.sqrt_pos.mpr hk_pos').ne']
    have h1 : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have h2 : √(k : ℝ) * √(k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos'.le
    linear_combination √(k : ℝ) * (↑d * Real.log (liftedDualIntegral c₃ ν_d ((k : ℝ) / n)) -
      Real.log ((d : ℝ) + 1)) * h1 + c₃ * (n : ℝ) * √(n : ℝ) * ν_d * h2
  have h1 := hch hk₁ hk₁m
  have h2 := hch hk₂ hk₂n
  dsimp only at h1 h2
  have hn_div : (n : ℝ) / n = 1 := div_self hn_pos.ne'
  rw [hn_div, Real.sqrt_one, div_one, div_one] at h2
  dsimp only [α', β₁', β₂']
  rw [liftedRandomDualObj_def, liftedDualObjective_def, mul_add, mul_add]
  have h0 : (1 / √(n : ℝ)) * -(c₃ * √(n : ℝ) / 2) = -c₃ / 2 := by
    field_simp [hsn_pos.ne']
  have herr : (Real.log ((m : ℝ) + 1) + Real.log ((n : ℝ) + 1)) / ((n : ℝ) * c₃) =
      Real.log ((m : ℝ) + 1) / ((n : ℝ) * c₃) + Real.log ((n : ℝ) + 1) / ((n : ℝ) * c₃) :=
    add_div _ _ _
  linarith

private lemma continuousAt_liftedDualIntegral {p : ℝ × ℝ × ℝ} (hp : 0 < p.2.2) :
    ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ liftedDualIntegral q.1 q.2.1 q.2.2) p := by
  rw [funext fun q : ℝ × ℝ × ℝ ↦ liftedDualIntegral_def q.1 q.2.1 q.2.2]
  have hsβ : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ √q.2.2) p :=
    Real.continuous_sqrt.continuousAt.comp (continuousAt_snd.comp continuousAt_snd)
  have hsβ_ne : √p.2.2 ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hc : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ q.1) p := continuousAt_fst
  have hν : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ q.2.1) p := continuousAt_fst.comp continuousAt_snd
  have h1 : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ TauCeti.Real.erfc (-√2 * q.2.1 / 2) / 2) p :=
    (TauCeti.Real.continuous_erfc.continuousAt.comp
      ((continuousAt_const.mul hν).div_const 2)).div_const 2
  have hshift : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ q.2.1 - q.1 / √q.2.2) p :=
    hν.sub (hc.div hsβ hsβ_ne)
  have hexp_arg : ContinuousAt
      (fun q : ℝ × ℝ × ℝ ↦ -q.1 * (2 * q.2.1 - q.1 / √q.2.2) / (2 * √q.2.2)) p :=
    (hc.neg.mul ((continuousAt_const.mul hν).sub (hc.div hsβ hsβ_ne))).div
      (continuousAt_const.mul hsβ) (mul_ne_zero two_ne_zero hsβ_ne)
  have h2 : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦
      Real.exp (-q.1 * (2 * q.2.1 - q.1 / √q.2.2) / (2 * √q.2.2)) *
        TauCeti.Real.erfc (√2 * (q.2.1 - q.1 / √q.2.2) / 2) / 2) p :=
    ((Real.continuous_exp.continuousAt.comp hexp_arg).mul
      (TauCeti.Real.continuous_erfc.continuousAt.comp
        ((continuousAt_const.mul hshift).div_const 2))).div_const 2
  exact h1.add h2

private lemma continuousAt_liftedDualObjective_fixed {q : ℝ × ℝ × ℝ}
    (hβ₁ : 0 < q.2.1) (hβ₂ : 0 < q.2.2) (c₃ ν₁ ν₂ : ℝ) :
    ContinuousAt
      (fun r : ℝ × ℝ × ℝ ↦ (1 / √(r.2.1 * r.2.2)) *
        liftedDualObjective r.1 r.2.1 r.2.2 c₃ ν₁ ν₂) q := by
  have hα : ContinuousAt (fun r : ℝ × ℝ × ℝ ↦ r.1) q := continuousAt_fst
  have hb₁ : ContinuousAt (fun r : ℝ × ℝ × ℝ ↦ r.2.1) q := continuousAt_fst.comp continuousAt_snd
  have hb₂ : ContinuousAt (fun r : ℝ × ℝ × ℝ ↦ r.2.2) q := continuousAt_snd.comp continuousAt_snd
  have hpref : ContinuousAt (fun r : ℝ × ℝ × ℝ ↦ 1 / √(r.2.1 * r.2.2)) q :=
    continuousAt_const.div (Real.continuous_sqrt.continuousAt.comp (hb₁.mul hb₂))
      (Real.sqrt_pos.mpr (mul_pos hβ₁ hβ₂)).ne'
  have harg₁ : ContinuousAt (fun r : ℝ × ℝ × ℝ ↦ (c₃, ν₁, r.2.1)) q :=
    continuousAt_const.prodMk_nhds (continuousAt_const.prodMk_nhds hb₁)
  have hI₁ : ContinuousAt (fun r : ℝ × ℝ × ℝ ↦ liftedDualIntegral c₃ ν₁ r.2.1) q :=
    (continuousAt_liftedDualIntegral (p := (c₃, ν₁, q.2.1)) hβ₁).tendsto.comp harg₁
  have harg₂ : ContinuousAt (fun r : ℝ × ℝ × ℝ ↦ (c₃, ν₂, r.2.2)) q :=
    continuousAt_const.prodMk_nhds (continuousAt_const.prodMk_nhds hb₂)
  have hI₂ : ContinuousAt (fun r : ℝ × ℝ × ℝ ↦ liftedDualIntegral c₃ ν₂ r.2.2) q :=
    (continuousAt_liftedDualIntegral (p := (c₃, ν₂, q.2.2)) hβ₂).tendsto.comp harg₂
  have hobj : ContinuousAt
      (fun r : ℝ × ℝ × ℝ ↦ liftedDualObjective r.1 r.2.1 r.2.2 c₃ ν₁ ν₂) q := by
    rw [funext fun r : ℝ × ℝ × ℝ ↦ liftedDualObjective_def r.1 r.2.1 r.2.2 c₃ ν₁ ν₂]
    exact ((((continuousAt_const.add ((hα.div_const c₃).mul
      (hI₁.log (liftedDualIntegral_ne_zero c₃ ν₁ q.2.1)))).add
      (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp hb₁))).add
      (continuousAt_const.mul (hI₂.log (liftedDualIntegral_ne_zero c₃ ν₂ q.2.2)))).add
      (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp hb₂)))
  exact hpref.mul hobj

/-- Proportional-regime asymptotic upper bound for `liftedRandomDual`: for $0 < \beta_1 < \alpha$,
$0 < \beta_2 < 1$, $(m_n / n, k_{1, n} / n, k_{2, n} / n) \to (\alpha, \beta_1, \beta_2)$, and
every $\varepsilon > 0$, eventually
$\sqrt{n}\,\mathrm{liftedRandomDual}\,m_n\,n\,k_{1, n}\,k_{2, n} \le
\mathrm{liftedRdtBound}\,\alpha\,\beta_1\,\beta_2 + \varepsilon$. -/
theorem eventually_sqrt_mul_liftedRandomDual_le {m k₁ k₂ : ℕ → ℕ} {α β₁ β₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβα : β₁ < α) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 α))
    (hk₁ : Tendsto (fun n : ℕ ↦ (k₁ n : ℝ) / (n : ℝ)) atTop (𝓝 β₁))
    (hk₂ : Tendsto (fun n : ℕ ↦ (k₂ n : ℝ) / (n : ℝ)) atTop (𝓝 β₂))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      √(n : ℝ) * liftedRandomDual (m n) n (k₁ n) (k₂ n) ≤ liftedRdtBound α β₁ β₂ + ε := by
  have hs_pos : 0 < √(β₁ * β₂) := Real.sqrt_pos.mpr (mul_pos hβ₁ hβ₂)
  let S := (fun p : ℝ × ℝ × ℝ ↦ liftedDualObjective α β₁ β₂ p.1 p.2.1 p.2.2) ''
    (Set.Ioi (0 : ℝ) ×ˢ Set.univ ×ˢ Set.univ)
  have hS_ne : S.Nonempty := ⟨_, ⟨(1, 0, 0), ⟨one_pos, trivial, trivial⟩, rfl⟩⟩
  obtain ⟨_, ⟨⟨c₃, ν₁, ν₂⟩, ⟨hc₃, -, -⟩, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right (sInf S) (mul_pos hs_pos hε))
  have hc₃_lt : (1 / √(β₁ * β₂)) * liftedDualObjective α β₁ β₂ c₃ ν₁ ν₂ <
      liftedRdtBound α β₁ β₂ + ε := by
    rw [liftedRdtBound_def]
    have hmul := mul_lt_mul_of_pos_left hlt (one_div_pos.mpr hs_pos)
    rwa [mul_add, ← mul_assoc (1 / √(β₁ * β₂)), one_div_mul_cancel hs_pos.ne', one_mul] at hmul
  have hp_lim : Tendsto (fun n : ℕ ↦ ((m n : ℝ) / n, (k₁ n : ℝ) / n, (k₂ n : ℝ) / n))
      atTop (𝓝 (α, β₁, β₂)) := hm.prodMk_nhds (hk₁.prodMk_nhds hk₂)
  have hu_lim :=
    (continuousAt_liftedDualObjective_fixed (q := (α, β₁, β₂)) hβ₁ hβ₂ c₃ ν₁ ν₂).tendsto.comp
      hp_lim
  filter_upwards [eventually_bounds_of_proportional hβ₁ hβα hβ₂ hβ₂1 hm hk₁ hk₂,
    hu_lim.eventually (Iio_mem_nhds hc₃_lt)] with n ⟨hn, hk₁n, hk₁mn, hk₂n, hk₂nn⟩ hu_n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hk₁_pos : (0 : ℝ) < k₁ n := Nat.cast_pos.mpr hk₁n
  have hk₂_pos : (0 : ℝ) < k₂ n := Nat.cast_pos.mpr hk₂n
  have hc₃n_pos : 0 < c₃ * √(n : ℝ) := mul_pos hc₃ hsn_pos
  have hinf_le : sInf (liftedRandomDualObj (m n) n (k₁ n) (k₂ n) '' Set.Ioi (0 : ℝ)) ≤
      liftedRandomDualObj (m n) n (k₁ n) (k₂ n) (c₃ * √(n : ℝ)) :=
    csInf_le (bddBelow_image_liftedRandomDualObj hk₁n hk₁mn.le hk₂n hk₂nn.le)
      ⟨c₃ * √(n : ℝ), hc₃n_pos, rfl⟩
  have hscale_factor : √(n : ℝ) * (1 / √((k₁ n : ℝ) * (k₂ n : ℝ))) =
      (1 / √(((k₁ n : ℝ) / n) * ((k₂ n : ℝ) / n))) * (1 / √(n : ℝ)) := by
    rw [show ((k₁ n : ℝ) / n) * ((k₂ n : ℝ) / n) =
        ((k₁ n : ℝ) * (k₂ n : ℝ)) / (n : ℝ) ^ 2 by ring,
      Real.sqrt_div (mul_nonneg hk₁_pos.le hk₂_pos.le), Real.sqrt_sq hn_pos.le]
    field_simp [(Real.sqrt_pos.mpr (mul_pos hk₁_pos hk₂_pos)).ne', hn_pos.ne', hsn_pos.ne']
    exact Real.sq_sqrt hn_pos.le
  calc √(n : ℝ) * liftedRandomDual (m n) n (k₁ n) (k₂ n)
      ≤ √(n : ℝ) * (1 / √((k₁ n : ℝ) * (k₂ n : ℝ))) *
          liftedRandomDualObj (m n) n (k₁ n) (k₂ n) (c₃ * √(n : ℝ)) := by
        rw [liftedRandomDual_def, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left hinf_le (by positivity)
    _ = (1 / √(((k₁ n : ℝ) / n) * ((k₂ n : ℝ) / n))) *
          ((1 / √(n : ℝ)) * liftedRandomDualObj (m n) n (k₁ n) (k₂ n) (c₃ * √(n : ℝ))) := by
        rw [hscale_factor, mul_assoc]
    _ ≤ (1 / √(((k₁ n : ℝ) / n) * ((k₂ n : ℝ) / n))) *
          liftedDualObjective ((m n : ℝ) / n) ((k₁ n : ℝ) / n) ((k₂ n : ℝ) / n) c₃ ν₁ ν₂ :=
        mul_le_mul_of_nonneg_left
          (div_sqrt_mul_liftedRandomDualObj_le hn hk₁n hk₁mn.le hk₂n hk₂nn.le hc₃ ν₁ ν₂)
          (by positivity)
    _ ≤ liftedRdtBound α β₁ β₂ + ε := (Set.mem_Iio.mp hu_n).le

private lemma tendsto_log_add_one_div_nat {m : ℕ → ℕ} {α : ℝ} (hα : 0 < α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 α)) :
    Tendsto (fun n : ℕ ↦ Real.log ((m n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
  have hlog_le_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * √x := by
    have hsx : 0 < √x := Real.sqrt_pos.mpr hx
    have hsq : Real.log x = 2 * Real.log √x := by
      rw [← Real.sq_sqrt hx.le, Real.log_pow]; norm_num
    linarith [Real.log_le_sub_one_of_pos hsx]
  have hupper : Tendsto (fun n : ℕ ↦ 2 * √(α + 2) / √(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [eventually_ge_atTop 1] with n _
    exact div_nonneg (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _)))
      (Nat.cast_nonneg n)
  · filter_upwards [eventually_ge_atTop 1,
      hm.eventually (Iio_mem_nhds (lt_add_one α))] with n hn hmn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hmn_le : (m n : ℝ) + 1 ≤ (α + 2) * (n : ℝ) := by
      have h1 : (m n : ℝ) < (α + 1) * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hmn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      linarith
    have hlog_le : Real.log ((m n : ℝ) + 1) ≤ 2 * √(α + 2) * √(n : ℝ) := by
      calc Real.log ((m n : ℝ) + 1)
          ≤ 2 * √((m n : ℝ) + 1) := hlog_le_sqrt (by positivity)
        _ ≤ 2 * √((α + 2) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmn_le) zero_le_two
        _ = 2 * √(α + 2) * √(n : ℝ) := by rw [Real.sqrt_mul (by positivity), mul_assoc]
    calc Real.log ((m n : ℝ) + 1) / (n : ℝ)
        ≤ (2 * √(α + 2) * √(n : ℝ)) / (√(n : ℝ) * √(n : ℝ)) := by
          rw [Real.mul_self_sqrt hn_pos.le]
          exact div_le_div_of_nonneg_right hlog_le hn_pos.le
      _ = 2 * √(α + 2) / √(n : ℝ) :=
          mul_div_mul_right _ _ (Real.sqrt_pos.mpr hn_pos).ne'

private lemma continuousAt_liftedProfile {q : (ℝ × ℝ × ℝ) × ℝ}
    (hβ₁ : 0 < q.1.2.1) (hβα : q.1.2.1 < q.1.1) (hβ₂ : 0 < q.1.2.2) (hβ₂1 : q.1.2.2 < 1)
    (hc₃ : 0 < q.2) :
    ContinuousAt (fun r : (ℝ × ℝ × ℝ) × ℝ ↦
      (1 / √(r.1.2.1 * r.1.2.2)) * liftedDualObjective r.1.1 r.1.2.1 r.1.2.2 r.2
        (liftedOptNu (r.2 / √r.1.1) (r.1.2.1 / r.1.1))
        (liftedOptNu r.2 r.1.2.2)) q := by
  have hα_pos : 0 < q.1.1 := hβ₁.trans hβα
  have hα : ContinuousAt (fun r : (ℝ × ℝ × ℝ) × ℝ ↦ r.1.1) q :=
    continuousAt_fst.comp continuousAt_fst
  have hb₁ : ContinuousAt (fun r : (ℝ × ℝ × ℝ) × ℝ ↦ r.1.2.1) q :=
    continuousAt_fst.comp (continuousAt_snd.comp continuousAt_fst)
  have hb₂ : ContinuousAt (fun r : (ℝ × ℝ × ℝ) × ℝ ↦ r.1.2.2) q :=
    continuousAt_snd.comp (continuousAt_snd.comp continuousAt_fst)
  have hc : ContinuousAt (fun r : (ℝ × ℝ × ℝ) × ℝ ↦ r.2) q := continuousAt_snd
  have hν₁ : ContinuousAt (fun r : (ℝ × ℝ × ℝ) × ℝ ↦
      liftedOptNu (r.2 / √r.1.1) (r.1.2.1 / r.1.1)) q := by
    have harg : ContinuousAt (fun r : (ℝ × ℝ × ℝ) × ℝ ↦ (r.2 / √r.1.1, r.1.2.1 / r.1.1)) q :=
      (hc.div (Real.continuous_sqrt.continuousAt.comp hα)
        (Real.sqrt_pos.mpr hα_pos).ne').prodMk_nhds (hb₁.div hα hα_pos.ne')
    exact (continuousAt_liftedOptNu (p := (q.2 / √q.1.1, q.1.2.1 / q.1.1))
      (div_pos hβ₁ hα_pos) ((div_lt_one hα_pos).mpr hβα)).tendsto.comp harg
  have hν₂ : ContinuousAt (fun r : (ℝ × ℝ × ℝ) × ℝ ↦ liftedOptNu r.2 r.1.2.2) q := by
    have harg : ContinuousAt (fun r : (ℝ × ℝ × ℝ) × ℝ ↦ (r.2, r.1.2.2)) q := hc.prodMk_nhds hb₂
    exact (continuousAt_liftedOptNu (p := (q.2, q.1.2.2)) hβ₂ hβ₂1).tendsto.comp harg
  have hpref : ContinuousAt (fun r : (ℝ × ℝ × ℝ) × ℝ ↦ 1 / √(r.1.2.1 * r.1.2.2)) q :=
    continuousAt_const.div (Real.continuous_sqrt.continuousAt.comp (hb₁.mul hb₂))
      (Real.sqrt_pos.mpr (mul_pos hβ₁ hβ₂)).ne'
  have hI₁ : ContinuousAt (fun r : (ℝ × ℝ × ℝ) × ℝ ↦
      liftedDualIntegral r.2 (liftedOptNu (r.2 / √r.1.1) (r.1.2.1 / r.1.1)) r.1.2.1) q := by
    have harg : ContinuousAt (fun r : (ℝ × ℝ × ℝ) × ℝ ↦
        (r.2, liftedOptNu (r.2 / √r.1.1) (r.1.2.1 / r.1.1), r.1.2.1)) q :=
      hc.prodMk_nhds (hν₁.prodMk_nhds hb₁)
    exact (continuousAt_liftedDualIntegral
      (p := (q.2, liftedOptNu (q.2 / √q.1.1) (q.1.2.1 / q.1.1), q.1.2.1)) hβ₁).tendsto.comp harg
  have hI₂ : ContinuousAt (fun r : (ℝ × ℝ × ℝ) × ℝ ↦
      liftedDualIntegral r.2 (liftedOptNu r.2 r.1.2.2) r.1.2.2) q := by
    have harg : ContinuousAt (fun r : (ℝ × ℝ × ℝ) × ℝ ↦
        (r.2, liftedOptNu r.2 r.1.2.2, r.1.2.2)) q :=
      hc.prodMk_nhds (hν₂.prodMk_nhds hb₂)
    exact (continuousAt_liftedDualIntegral
      (p := (q.2, liftedOptNu q.2 q.1.2.2, q.1.2.2)) hβ₂).tendsto.comp harg
  have hobj : ContinuousAt (fun r : (ℝ × ℝ × ℝ) × ℝ ↦
      liftedDualObjective r.1.1 r.1.2.1 r.1.2.2 r.2
        (liftedOptNu (r.2 / √r.1.1) (r.1.2.1 / r.1.1))
        (liftedOptNu r.2 r.1.2.2)) q := by
    rw [funext fun r : (ℝ × ℝ × ℝ) × ℝ ↦ liftedDualObjective_def r.1.1 r.1.2.1 r.1.2.2 r.2
      (liftedOptNu (r.2 / √r.1.1) (r.1.2.1 / r.1.1)) (liftedOptNu r.2 r.1.2.2)]
    exact (((((hc.neg.div_const 2).add ((hα.div hc hc₃.ne').mul
      (hI₁.log (liftedDualIntegral_ne_zero _ _ _)))).add
      (hν₁.mul (Real.continuous_sqrt.continuousAt.comp hb₁))).add
      ((continuousAt_const.div hc hc₃.ne').mul
        (hI₂.log (liftedDualIntegral_ne_zero _ _ _)))).add
      (hν₂.mul (Real.continuous_sqrt.continuousAt.comp hb₂)))
  exact hpref.mul hobj

/-- Proportional-regime asymptotic limit of the lifted random dual: if
$0 < \beta_1 < \alpha$, $0 < \beta_2 < 1$, $(m_n / n, k_{1, n} / n, k_{2, n} / n) \to
(\alpha, \beta_1, \beta_2)$, and $\sqrt{n}\,\mathrm{expectedPlainRandomDual}\,m_n\,n\,
k_{1, n}\,k_{2, n} \to \mathrm{plainRdtBound}\,\alpha\,\beta_1\,\beta_2$, then
$\sqrt{n}\,\mathrm{liftedRandomDual}\,m_n\,n\,k_{1, n}\,k_{2, n} \to
\mathrm{liftedRdtBound}\,\alpha\,\beta_1\,\beta_2$. -/
theorem tendsto_sqrt_mul_liftedRandomDual_of_plain {m k₁ k₂ : ℕ → ℕ} {α β₁ β₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβα : β₁ < α) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 α))
    (hk₁ : Tendsto (fun n : ℕ ↦ (k₁ n : ℝ) / (n : ℝ)) atTop (𝓝 β₁))
    (hk₂ : Tendsto (fun n : ℕ ↦ (k₂ n : ℝ) / (n : ℝ)) atTop (𝓝 β₂))
    (hplain : Tendsto (fun n : ℕ ↦ √(n : ℝ) * expectedPlainRandomDual (m n) n (k₁ n) (k₂ n))
      atTop (𝓝 (plainRdtBound α β₁ β₂))) :
    Tendsto (fun n : ℕ ↦ √(n : ℝ) * liftedRandomDual (m n) n (k₁ n) (k₂ n))
      atTop (𝓝 (liftedRdtBound α β₁ β₂)) := by
  let L := liftedRdtBound α β₁ β₂
  rw [tendsto_order]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · let ε : ℝ := (L - b) / 2
    have hε : 0 < ε := half_pos (sub_pos.mpr hb)
    let s : ℝ := √(β₁ * β₂)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos hβ₁ hβ₂)
    have hL_nn : 0 ≤ L := liftedRdtBound_nonneg hβ₁ hβα hβ₂ hβ₂1
    have hL_le_P : L ≤ plainRdtBound α β₁ β₂ := liftedRdtBound_le_plainRdtBound hβ₁ hβα hβ₂ hβ₂1
    let δ : ℝ := (ε / 2) * s
    have hδ_pos : 0 < δ := mul_pos (half_pos hε) hs_pos
    let C : ℝ := max (δ + 1) (4 * s * (L + 1))
    have hδC : δ ≤ C := (lt_add_one δ).le.trans (le_max_left _ _)
    let η₁ : ℝ := min (β₁ / 2) ((α - β₁) / 3)
    have hη₁ : 0 < η₁ := lt_min (half_pos hβ₁) (div_pos (sub_pos.mpr hβα) (by norm_num))
    let η₂ : ℝ := min (β₂ / 2) ((1 - β₂) / 2)
    have hη₂ : 0 < η₂ := lt_min (half_pos hβ₂) (half_pos (sub_pos.mpr hβ₂1))
    let K : Set (ℝ × ℝ × ℝ) := Set.Icc (α - η₁) (α + η₁) ×ˢ
      Set.Icc (β₁ - η₁) (β₁ + η₁) ×ˢ Set.Icc (β₂ - η₂) (β₂ + η₂)
    have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hp₀_mem : (α, β₁, β₂) ∈ K :=
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    let prof : (ℝ × ℝ × ℝ) × ℝ → ℝ := fun r ↦
      (1 / √(r.1.2.1 * r.1.2.2)) * liftedDualObjective r.1.1 r.1.2.1 r.1.2.2 r.2
        (liftedOptNu (r.2 / √r.1.1) (r.1.2.1 / r.1.1))
        (liftedOptNu r.2 r.1.2.2)
    have hprof_cont : ContinuousOn prof (K ×ˢ Set.Icc δ C) := by
      intro r ⟨⟨hαr, hb₁r, hb₂r⟩, hcr⟩
      have h1 : 0 < r.1.2.1 := by linarith [hb₁r.1, min_le_left (β₁ / 2) ((α - β₁) / 3)]
      have h2 : r.1.2.1 < r.1.1 := by
        linarith [hαr.1, hb₁r.2, min_le_right (β₁ / 2) ((α - β₁) / 3)]
      have h3 : 0 < r.1.2.2 := by linarith [hb₂r.1, min_le_left (β₂ / 2) ((1 - β₂) / 2)]
      have h4 : r.1.2.2 < 1 := by linarith [hb₂r.2, min_le_right (β₂ / 2) ((1 - β₂) / 2)]
      exact (continuousAt_liftedProfile h1 h2 h3 h4 (hδ_pos.trans_le hcr.1)).continuousWithinAt
    obtain ⟨r₀, hr₀_pos, huc⟩ := Metric.uniformContinuousOn_iff.mp
      ((hK_comp.prod isCompact_Icc).uniformContinuousOn_of_continuous hprof_cont)
      (ε / 2) (half_pos hε)
    have hp_lim : Tendsto (fun n : ℕ ↦ ((m n : ℝ) / n, (k₁ n : ℝ) / n, (k₂ n : ℝ) / n))
        atTop (𝓝 (α, β₁, β₂)) := hm.prodMk_nhds (hk₁.prodMk_nhds hk₂)
    have hK_nhds : K ∈ 𝓝 (α, β₁, β₂) :=
      prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
        (prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
          (Icc_mem_nhds (by linarith) (by linarith)))
    have hs_lim : Tendsto (fun n : ℕ ↦ √(((k₁ n : ℝ) / n) * ((k₂ n : ℝ) / n)))
        atTop (𝓝 s) := (Real.continuous_sqrt.continuousAt.tendsto).comp (hk₁.mul hk₂)
    have hn_id : Tendsto (fun n : ℕ ↦ (n : ℝ) / (n : ℝ)) atTop (𝓝 1) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop 1] with n hn
        exact (div_self (Nat.cast_pos.mpr hn).ne').symm)
    have herr_lim : Tendsto (fun n : ℕ ↦
        (Real.log ((m n : ℝ) + 1) / n + Real.log ((n : ℝ) + 1) / n) /
          (√(((k₁ n : ℝ) / n) * ((k₂ n : ℝ) / n)) * δ)) atTop (𝓝 0) := by
      have hnum := (tendsto_log_add_one_div_nat (hβ₁.trans hβα) hm).add
        (tendsto_log_add_one_div_nat one_pos hn_id)
      rw [add_zero] at hnum
      have hdiv := hnum.div (hs_lim.mul_const δ) (mul_pos hs_pos hδ_pos).ne'
      rw [zero_div] at hdiv
      exact hdiv
    filter_upwards [eventually_bounds_of_proportional hβ₁ hβα hβ₂ hβ₂1 hm hk₁ hk₂,
      hp_lim.eventually hK_nhds,
      hp_lim.eventually (Metric.ball_mem_nhds _ hr₀_pos),
      hs_lim.eventually (Ioo_mem_nhds (half_lt_self hs_pos) (by linarith : s < 2 * s)),
      hplain.eventually (Ioi_mem_nhds (sub_lt_self (plainRdtBound α β₁ β₂) (half_pos hε))),
      herr_lim.eventually (Iio_mem_nhds (half_pos hε))] with
      n ⟨hn, hk₁n, hk₁mn, hk₂n, hk₂nn⟩ hpn_K hpn_ball ⟨hsn_lo, hsn_hi⟩ hplain_n herr_n
    let sn : ℝ := √(((k₁ n : ℝ) / n) * ((k₂ n : ℝ) / n))
    have hsn_pos : 0 < sn := (half_pos hs_pos).trans hsn_lo
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsqrt_n_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hk₁_pos : (0 : ℝ) < k₁ n := Nat.cast_pos.mpr hk₁n
    have hk₂_pos : (0 : ℝ) < k₂ n := Nat.cast_pos.mpr hk₂n
    have hscale_factor : √(n : ℝ) * (1 / √((k₁ n : ℝ) * (k₂ n : ℝ))) =
        (1 / sn) * (1 / √(n : ℝ)) := by
      dsimp [sn]
      rw [show ((k₁ n : ℝ) / n) * ((k₂ n : ℝ) / n) =
          ((k₁ n : ℝ) * (k₂ n : ℝ)) / (n : ℝ) ^ 2 by ring,
        Real.sqrt_div (mul_nonneg hk₁_pos.le hk₂_pos.le), Real.sqrt_sq hn_pos.le]
      field_simp [(Real.sqrt_pos.mpr (mul_pos hk₁_pos hk₂_pos)).ne', hn_pos.ne', hsqrt_n_pos.ne']
      exact Real.sq_sqrt hn_pos.le
    have hlb_all : ∀ c' ∈ Set.Ioi (0 : ℝ),
        L - ε ≤ √(n : ℝ) * (1 / √((k₁ n : ℝ) * (k₂ n : ℝ))) *
          liftedRandomDualObj (m n) n (k₁ n) (k₂ n) c' := by
      intro c' hc'
      let c₃ : ℝ := c' / √(n : ℝ)
      have hc₃_pos : 0 < c₃ := div_pos hc' hsqrt_n_pos
      have hc'_eq : c' = c₃ * √(n : ℝ) := (div_mul_cancel₀ c' hsqrt_n_pos.ne').symm
      rw [hc'_eq]
      by_cases hc_lo : c₃ < δ
      · -- Region 1: 0 < c₃ < δ (Jensen lower bound against expectedPlainRandomDual)
        have hjensen_ch {d k : ℕ} :
            ∫ h : Fin d → ℝ, submatrixMaxLinear k h ∂(Measure.pi fun _ ↦ gaussianReal 0 1) ≤
              (1 / c') * Real.log (∫ h : Fin d → ℝ, Real.exp (c' * submatrixMaxLinear k h)
                ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) := by
          have hj := exp_integral_le_integral_exp_prob
            ((integrable_submatrixMaxLinear_pi_gaussianReal d k).const_mul c')
            (integrable_exp_mul_submatrixMaxLinear_pi_gaussianReal k c')
          rw [integral_const_mul] at hj
          have hlog := Real.log_le_log (Real.exp_pos _) hj
          rw [Real.log_exp] at hlog
          calc ∫ h : Fin d → ℝ, submatrixMaxLinear k h ∂(Measure.pi fun _ ↦ gaussianReal 0 1)
              = (1 / c') * (c' * ∫ h : Fin d → ℝ, submatrixMaxLinear k h
                  ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) := by field_simp [hc'.ne']
            _ ≤ _ := mul_le_mul_of_nonneg_left hlog (one_div_pos.mpr hc').le
        have hobj_ge : -(c' / 2) +
            (∫ h : Fin (m n) → ℝ, submatrixMaxLinear (k₁ n) h
              ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) +
            (∫ g : Fin n → ℝ, submatrixMaxLinear (k₂ n) g
              ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) ≤
            liftedRandomDualObj (m n) n (k₁ n) (k₂ n) c' := by
          rw [liftedRandomDualObj_def]
          linarith [@hjensen_ch (m n) (k₁ n), @hjensen_ch n (k₂ n)]
        rw [← hc'_eq]
        have hmul := mul_le_mul_of_nonneg_left hobj_ge
          (by positivity : (0 : ℝ) ≤ √(n : ℝ) * (1 / √((k₁ n : ℝ) * (k₂ n : ℝ))))
        have hsplit : √(n : ℝ) * (1 / √((k₁ n : ℝ) * (k₂ n : ℝ))) *
            (-(c' / 2) +
              (∫ h : Fin (m n) → ℝ, submatrixMaxLinear (k₁ n) h
                ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) +
              (∫ g : Fin n → ℝ, submatrixMaxLinear (k₂ n) g
                ∂(Measure.pi fun _ ↦ gaussianReal 0 1))) =
            -(c₃ / 2) / sn + √(n : ℝ) * expectedPlainRandomDual (m n) n (k₁ n) (k₂ n) := by
          rw [expectedPlainRandomDual_eq_add hk₁n hk₁mn.le hk₂n hk₂nn.le,
            show -(c' / 2) +
              (∫ h : Fin (m n) → ℝ, submatrixMaxLinear (k₁ n) h
                ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) +
              (∫ g : Fin n → ℝ, submatrixMaxLinear (k₂ n) g
                ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) =
              -(c' / 2) + ((∫ h : Fin (m n) → ℝ, submatrixMaxLinear (k₁ n) h
                ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) +
                (∫ g : Fin n → ℝ, submatrixMaxLinear (k₂ n) g
                ∂(Measure.pi fun _ ↦ gaussianReal 0 1))) by ring,
            mul_add, ← mul_assoc, hscale_factor, hc'_eq]
          congr 1
          field_simp [hsn_pos.ne', hsqrt_n_pos.ne']
        rw [hsplit] at hmul
        have hpen : -(ε / 2) ≤ -(c₃ / 2) / sn := by
          have h1 : (c₃ / 2) / sn ≤ (δ / 2) / (s / 2) :=
            div_le_div₀ (by positivity) (by linarith) (half_pos hs_pos) hsn_lo.le
          have h2 : (δ / 2) / (s / 2) = ε / 2 := by dsimp [δ]; field_simp [hs_pos.ne']
          rw [neg_div]; linarith
        linarith [Set.mem_Ioi.mp hplain_n]
      · by_cases hc_hi : C < c₃
        · -- Region 2: c₃ > C (linear coercivity lower bound)
          have hcoerc := half_c₃_le_liftedRandomDualObj hk₁n hk₁mn.le hk₂n hk₂nn.le
            (mul_pos hc₃_pos hsqrt_n_pos)
          have hmul := mul_le_mul_of_nonneg_left hcoerc
            (by positivity : (0 : ℝ) ≤ √(n : ℝ) * (1 / √((k₁ n : ℝ) * (k₂ n : ℝ))))
          have hlhs : √(n : ℝ) * (1 / √((k₁ n : ℝ) * (k₂ n : ℝ))) * (c₃ * √(n : ℝ) / 2) =
              (c₃ / 2) / sn := by
            rw [hscale_factor]; field_simp [hsn_pos.ne', hsqrt_n_pos.ne']
          rw [hlhs] at hmul
          have hC_ge : 4 * s * (L + 1) ≤ C := le_max_right _ _
          have hlarge : L + 1 ≤ (c₃ / 2) / sn := by
            rw [le_div_iff₀ hsn_pos]
            nlinarith
          linarith
        · -- Region 3: δ ≤ c₃ ≤ C (tilted binomial-mode lower bound + uniform continuity)
          have hc_mem : c₃ ∈ Set.Icc δ C := ⟨not_lt.mp hc_lo, not_lt.mp hc_hi⟩
          let pn : ℝ × ℝ × ℝ := ((m n : ℝ) / n, (k₁ n : ℝ) / n, (k₂ n : ℝ) / n)
          have hdist : dist (pn, c₃) ((α, β₁, β₂), c₃) < r₀ := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
            exact Metric.mem_ball.mp hpn_ball
          have huc_pt := huc (pn, c₃) ⟨hpn_K, hc_mem⟩ ((α, β₁, β₂), c₃) ⟨hp₀_mem, hc_mem⟩ hdist
          rw [Real.dist_eq] at huc_pt
          have hprof_lim_ge : L ≤ prof ((α, β₁, β₂), c₃) :=
            liftedRdtBound_le_of_pos hβ₁ hβα hβ₂ hβ₂1 hc₃_pos _ _
          have hprof_n_ge : L - ε / 2 ≤ prof (pn, c₃) := by
            linarith [(abs_lt.mp huc_pt).1]
          have hbinom := liftedDualObjective_sub_le_div_sqrt_mul_liftedRandomDualObj
            hk₁n hk₁mn hk₂n hk₂nn hc₃_pos
          have hmul := mul_le_mul_of_nonneg_left hbinom (one_div_pos.mpr hsn_pos).le
          rw [mul_sub, ← mul_assoc, ← hscale_factor] at hmul
          have herr_bound : (1 / sn) *
              ((Real.log ((m n : ℝ) + 1) + Real.log ((n : ℝ) + 1)) / ((n : ℝ) * c₃)) ≤
              (Real.log ((m n : ℝ) + 1) / n + Real.log ((n : ℝ) + 1) / n) / (sn * δ) := by
            have hnum_nn : 0 ≤ Real.log ((m n : ℝ) + 1) + Real.log ((n : ℝ) + 1) :=
              add_nonneg (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _)))
                (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _)))
            have h1 : (Real.log ((m n : ℝ) + 1) + Real.log ((n : ℝ) + 1)) / ((n : ℝ) * c₃) ≤
                (Real.log ((m n : ℝ) + 1) + Real.log ((n : ℝ) + 1)) / ((n : ℝ) * δ) :=
              div_le_div_of_nonneg_left hnum_nn (mul_pos hn_pos hδ_pos)
                (mul_le_mul_of_nonneg_left hc_mem.1 hn_pos.le)
            refine (mul_le_mul_of_nonneg_left h1 (one_div_pos.mpr hsn_pos).le).trans_eq ?_
            field_simp [hsn_pos.ne', hn_pos.ne', hδ_pos.ne']
          have herr_lt : (Real.log ((m n : ℝ) + 1) / n + Real.log ((n : ℝ) + 1) / n) /
              (sn * δ) < ε / 2 := Set.mem_Iio.mp herr_n
          change prof (pn, c₃) - _ ≤ _ at hmul
          linarith
    let fac : ℝ := √(n : ℝ) * (1 / √((k₁ n : ℝ) * (k₂ n : ℝ)))
    have hfac_pos : 0 < fac := by positivity
    have hsInf : (L - ε) / fac ≤
        sInf (liftedRandomDualObj (m n) n (k₁ n) (k₂ n) '' Set.Ioi (0 : ℝ)) := by
      refine le_csInf (Set.nonempty_Ioi.image _) ?_
      rintro _ ⟨c', hc', rfl⟩
      rw [div_le_iff₀ hfac_pos, mul_comm]
      exact hlb_all c' hc'
    have hge : L - ε ≤ √(n : ℝ) * liftedRandomDual (m n) n (k₁ n) (k₂ n) := by
      have hmul := mul_le_mul_of_nonneg_left hsInf hfac_pos.le
      rw [mul_div_cancel₀ _ hfac_pos.ne'] at hmul
      simpa only [liftedRandomDual_def, fac, mul_assoc] using hmul
    linarith [show b < L - ε by dsimp [ε]; linarith]
  · filter_upwards [eventually_sqrt_mul_liftedRandomDual_le hβ₁ hβα hβ₂ hβ₂1 hm hk₁ hk₂
      (half_pos (sub_pos.mpr hb))] with n hn
    linarith

end Papers.arxiv_2609_18312

end
