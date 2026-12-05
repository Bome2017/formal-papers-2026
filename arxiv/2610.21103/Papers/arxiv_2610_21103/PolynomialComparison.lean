module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanuka Eshima, Amedeo Roberto Esposito,
   Andrea Paudice, "A One-Sided McDiarmid-Type Inequality for Heavy Tails via Reverse KL
   Tensorization", arXiv:2610.21103, https://arxiv.org/abs/2610.21103. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.SampleMedian
public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2610_21103.HeavyTailMcDiarmid

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Polynomial-Tail Comparison, Stepwise Sharpness, and Strict Exponential Dominance

This module formalizes the polynomial-decay comparison for the empirical mean and its stepwise
sharpness and strict inferiority to the one-sided exponential concentration bound from
`arXiv:2610.21103`, proved in Lean under standard Lean axioms:

1. **Replacement moment inequality and `Bernoulli(ε)` optimality**: we prove
   `|a - b| ^ p ≤ a ^ p + b ^ p` for `a, b ≥ 0` and `p > 0`, deduce the coordinatewise and summed
   replacement-envelope bounds `∫ (|z - z'| / n) ^ p d(P_k × P_k) ≤ 2 M_{k,p} / n ^ p` and
   `∑_k ∫ H_k ^ p ≤ 2 V_n` (`V_n = (∑_k M_{k,p}) / n ^ p = n ^ (1 - p) M̄_n`), and verify on
   shifted `Bernoulli(ε)` distributions `b_k - c B_k` that both ratios equal `1 - ε → 1` as
   `ε → 0⁺`, so no universal constant `< 2` can replace `2`.
2. **Markov envelope tail step and sharpness**: we bound
   `∑_k P(H_k > z / (4 Q)) ≤ (4 Q) ^ p / z ^ p * ∑_k E[H_k ^ p] ≤ 2 (4 Q) ^ p V_n / z ^ p` for
   `z > 0, Q ≥ 1`, and prove on `c = n a (1 + δ)` (`a = z / (4 Q)`, `δ > 0`) that the two ratios
   equal `(1 + δ) ^ (-p) → 1` (`δ → 0⁺`) and `(1 - ε) (1 + δ) ^ (-p) → 1` (`(ε, δ) → (0⁺, 0⁺)`).
3. **Unconditional proof of the polynomial tail bounds**: we prove both the two-sided polynomial
   deviation bound `P(|sampleMean - E[sampleMean]| > z) ≤ polyTailTerm p M̄_n n z Q` and, via the
   inclusion `{sampleMean - E[sampleMean] ≥ t} ⊆ {|sampleMean - E[sampleMean]| > z}` as `z ↑ t`,
   the upper-tail bound `P(sampleMean - E[sampleMean] ≥ t) ≤ min 1 (polyTailTerm p M̄_n n t Q)` for
   all `Q ≥ 1`, prove continuity and coercivity in `Q` when `M̄_n > 0`, establish minimum
   attainment on `[1, ∞)`, and deduce the optimized bound over `Q ≥ 1`.
4. **Strict dominance of the one-sided exponential bound**: for `expScaledBound p r =
   exp (-(p - 1) / p * r ^ (1 / (p - 1)))` (`1 < p ≤ 2`), we prove
   `sup_{r > 0} r * expScaledBound p r = (p / e) ^ (p - 1) < 1` (attained at `r = p ^ (p - 1)`),
   deduce `expScaledBound p r < min 1 (1 / r)` for all `r > 0`, and conclude that for every
   `t > 0` and `M̄_n > 0` the one-sided exponential bound is strictly smaller than the optimized
   polynomial bound.

## Main declarations

* `Papers.arxiv_2610_21103.rpow_abs_sub_le_add_rpow`
* `Papers.arxiv_2610_21103.integrable_replacementEnvelope_rpow`,
  `Papers.arxiv_2610_21103.integral_replacementEnvelope_rpow_le`,
  `Papers.arxiv_2610_21103.sum_integral_replacementEnvelope_rpow_le`
* `Papers.arxiv_2610_21103.bernoulli_replacement_moments_sharpness`,
  `Papers.arxiv_2610_21103.not_exists_lt_two_replacement_moment_constant`
* `Papers.arxiv_2610_21103.sum_probReal_replacementEnvelope_gt_le`,
  `Papers.arxiv_2610_21103.bernoulli_markov_step_sharpness`
* `Papers.arxiv_2610_21103.polyTailTerm`,
  `Papers.arxiv_2610_21103.probReal_abs_sampleMean_sub_integral_gt_le`,
  `Papers.arxiv_2610_21103.probReal_ge_le_min_of_forall_Ioo_abs_gt_le`,
  `Papers.arxiv_2610_21103.probReal_sampleMean_sub_integral_ge_le_min_polyTailTerm`,
  `Papers.arxiv_2610_21103.isLeast_image_Ici_polyTailTerm`,
  `Papers.arxiv_2610_21103.probReal_sampleMean_sub_integral_ge_le_min_iInf_polyTailTerm`
* `Papers.arxiv_2610_21103.expScaledBound`,
  `Papers.arxiv_2610_21103.r_mul_expScaledBound_le`,
  `Papers.arxiv_2610_21103.iSup_mul_expScaledBound_eq_and_lt_one`,
  `Papers.arxiv_2610_21103.expScaledBound_lt_min_one_inv`,
  `Papers.arxiv_2610_21103.exp_mean_bound_lt_min_iInf_polyTailTerm`

## Source correspondence

* `main_arxiv.tex` (`arXiv:2610.21103`):
  `\label{rmk:empirical_comparison}`, and
  `\label{eq:polynomial}`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter Function
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2610_21103

/-! ### Replacement Moment Inequality and Shifted-Bernoulli Sharpness -/

section ReplacementMoments

/-- **Nonnegative difference power inequality**: for `a ≥ 0`, `b ≥ 0`, and `p > 0`,
`|a - b| ^ p ≤ a ^ p + b ^ p`. -/
theorem rpow_abs_sub_le_add_rpow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) :
    |a - b| ^ p ≤ a ^ p + b ^ p := by
  rcases le_total b a with hba | hab
  · have hnn : 0 ≤ a - b := sub_nonneg.2 hba
    rw [abs_of_nonneg hnn]
    exact (Real.rpow_le_rpow hnn (sub_le_self a hb) hp.le).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg hb p))
  · rw [abs_sub_comm]
    have hnn : 0 ≤ b - a := sub_nonneg.2 hab
    rw [abs_of_nonneg hnn]
    exact (Real.rpow_le_rpow hnn (sub_le_self b ha) hp.le).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg ha p))

/-- Integrability of the `p`-th power of the empirical-mean replacement envelope
`(z, z') ↦ (|z - z'| / n) ^ p` under `μ.prod μ` when `z ≤ b` a.e. and `(b - z) ^ p` is
integrable. -/
theorem integrable_replacementEnvelope_rpow (n : ℕ) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {b p : ℝ} (hp : 0 < p) (hb : ∀ᵐ z ∂μ, z ≤ b) (hM : Integrable (fun z ↦ (b - z) ^ p) μ) :
    Integrable (fun q : ℝ × ℝ ↦ (|q.1 - q.2| / (n : ℝ)) ^ p) (μ.prod μ) := by
  have hdom : Integrable (fun q : ℝ × ℝ ↦ ((b - q.1) ^ p + (b - q.2) ^ p) / (n : ℝ) ^ p)
      (μ.prod μ) := ((hM.comp_fst μ).add (hM.comp_snd μ)).div_const ((n : ℝ) ^ p)
  have hmeas : Measurable (fun q : ℝ × ℝ ↦ (|q.1 - q.2| / (n : ℝ)) ^ p) :=
    (((continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)).div_const
      (n : ℝ)).pow_const p)
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hb,
    Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hb] with q hq1 hq2
  have hn_nn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn_pow_nn : 0 ≤ (n : ℝ) ^ p := Real.rpow_nonneg hn_nn p
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hn_nn) p),
    Real.div_rpow (abs_nonneg _) hn_nn]
  refine div_le_div_of_nonneg_right ?_ hn_pow_nn
  have hdiff : |q.1 - q.2| = |(b - q.2) - (b - q.1)| := by ring_nf
  rw [hdiff, add_comm]
  exact rpow_abs_sub_le_add_rpow (sub_nonneg.2 hq2) (sub_nonneg.2 hq1) hp

/-- **Coordinatewise replacement-envelope moment bound**: for a probability measure `μ` on `ℝ`
supported on `(-∞, b]` with finite one-sided `p`-th moment `M = ∫ (b - z) ^ p dμ`,
`∫ (|q.1 - q.2| / n) ^ p d(μ × μ) = (∫ |(b - q.1) - (b - q.2)| ^ p d(μ × μ)) / n ^ p ≤
2 * M / n ^ p`. -/
theorem integral_replacementEnvelope_rpow_le (n : ℕ) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {b p : ℝ} (hp : 0 < p) (hb : ∀ᵐ z ∂μ, z ≤ b) (hM : Integrable (fun z ↦ (b - z) ^ p) μ) :
    ∫ q : ℝ × ℝ, (|q.1 - q.2| / (n : ℝ)) ^ p ∂(μ.prod μ) =
        (∫ q : ℝ × ℝ, |(b - q.1) - (b - q.2)| ^ p ∂(μ.prod μ)) / (n : ℝ) ^ p ∧
      ∫ q : ℝ × ℝ, (|q.1 - q.2| / (n : ℝ)) ^ p ∂(μ.prod μ) ≤
        2 * (∫ z, (b - z) ^ p ∂μ) / (n : ℝ) ^ p := by
  have hn_nn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hH_int := integrable_replacementEnvelope_rpow n hp hb hM
  have heq : ∫ q : ℝ × ℝ, (|q.1 - q.2| / (n : ℝ)) ^ p ∂(μ.prod μ) =
      (∫ q : ℝ × ℝ, |(b - q.1) - (b - q.2)| ^ p ∂(μ.prod μ)) / (n : ℝ) ^ p := by
    rw [← integral_div]
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    dsimp only
    rw [Real.div_rpow (abs_nonneg _) hn_nn]
    have hdiff : q.1 - q.2 = -((b - q.1) - (b - q.2)) := by ring
    rw [hdiff, abs_neg]
  refine ⟨heq, ?_⟩
  have hdom : Integrable (fun q : ℝ × ℝ ↦ ((b - q.1) ^ p + (b - q.2) ^ p) / (n : ℝ) ^ p)
      (μ.prod μ) := ((hM.comp_fst μ).add (hM.comp_snd μ)).div_const ((n : ℝ) ^ p)
  have hle_ae : ∀ᵐ q ∂(μ.prod μ),
      (|q.1 - q.2| / (n : ℝ)) ^ p ≤ ((b - q.1) ^ p + (b - q.2) ^ p) / (n : ℝ) ^ p := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hb,
      Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hb] with q hq1 hq2
    rw [Real.div_rpow (abs_nonneg _) hn_nn]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hn_nn p)
    have hdiff : |q.1 - q.2| = |(b - q.1) - (b - q.2)| := by
      have : q.1 - q.2 = -((b - q.1) - (b - q.2)) := by ring
      rw [this, abs_neg]
    rw [hdiff]
    exact rpow_abs_sub_le_add_rpow (sub_nonneg.2 hq1) (sub_nonneg.2 hq2) hp
  refine (integral_mono_ae hH_int hdom hle_ae).trans_eq ?_
  have hint_fst : ∫ q : ℝ × ℝ, (b - q.1) ^ p ∂(μ.prod μ) = ∫ z, (b - z) ^ p ∂μ := by
    rw [integral_prod _ (hM.comp_fst μ)]
    simp [integral_const]
  have hint_snd : ∫ q : ℝ × ℝ, (b - q.2) ^ p ∂(μ.prod μ) = ∫ z, (b - z) ^ p ∂μ := by
    rw [integral_prod _ (hM.comp_snd μ)]
    simp [integral_const]
  rw [integral_div, integral_add (hM.comp_fst μ) (hM.comp_snd μ), hint_fst, hint_snd, two_mul]

/-- **Summed replacement-envelope moment bound**: for independent coordinates
`P : Fin n → Measure ℝ` with `z ≤ b k` a.e. and `M_k = ∫ (b k - z) ^ p d(P k)`, the sum of
replacement moments is bounded by `2 * V_n`, where
`V_n = (∑ k, M_k) / n ^ p = n ^ (1 - p) * ((∑ k, M_k) / n)`. -/
theorem sum_integral_replacementEnvelope_rpow_le {n : ℕ} [NeZero n] (P : Fin n → Measure ℝ)
    [∀ k, IsProbabilityMeasure (P k)] {b : Fin n → ℝ} {p : ℝ} (hp : 0 < p)
    (hb : ∀ k, ∀ᵐ z ∂(P k), z ≤ b k)
    (hM : ∀ k, Integrable (fun z ↦ (b k - z) ^ p) (P k)) :
    (∑ k : Fin n, ∫ q : ℝ × ℝ, (|q.1 - q.2| / (n : ℝ)) ^ p ∂((P k).prod (P k))) ≤
        2 * ((∑ k : Fin n, ∫ z, (b k - z) ^ p ∂(P k)) / (n : ℝ) ^ p) ∧
      (∑ k : Fin n, ∫ z, (b k - z) ^ p ∂(P k)) / (n : ℝ) ^ p =
        (n : ℝ) ^ (1 - p) * ((∑ k : Fin n, ∫ z, (b k - z) ^ p ∂(P k)) / (n : ℝ)) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
  refine ⟨?_, ?_⟩
  · calc ∑ k : Fin n, ∫ q : ℝ × ℝ, (|q.1 - q.2| / (n : ℝ)) ^ p ∂((P k).prod (P k))
        ≤ ∑ k : Fin n, (2 * (∫ z, (b k - z) ^ p ∂(P k)) / (n : ℝ) ^ p) :=
          Finset.sum_le_sum fun k _ ↦ (integral_replacementEnvelope_rpow_le n hp (hb k) (hM k)).2
      _ = 2 * ((∑ k : Fin n, ∫ z, (b k - z) ^ p ∂(P k)) / (n : ℝ) ^ p) := by
          rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc]
  · have hpow : (n : ℝ) ^ (1 - p) / (n : ℝ) = ((n : ℝ) ^ p)⁻¹ := by
      have h1 : (n : ℝ) ^ (1 - p) / (n : ℝ) ^ (1 : ℝ) = (n : ℝ) ^ ((1 - p) - 1) :=
        (Real.rpow_sub hn_pos (1 - p) 1).symm
      rw [Real.rpow_one] at h1
      rw [h1, show (1 - p) - 1 = -p by ring, Real.rpow_neg hn_pos.le]
    calc (∑ k : Fin n, ∫ z, (b k - z) ^ p ∂(P k)) / (n : ℝ) ^ p
        = (∑ k : Fin n, ∫ z, (b k - z) ^ p ∂(P k)) * ((n : ℝ) ^ p)⁻¹ := div_eq_mul_inv _ _
      _ = (∑ k : Fin n, ∫ z, (b k - z) ^ p ∂(P k)) * ((n : ℝ) ^ (1 - p) / (n : ℝ)) := by rw [hpow]
      _ = (n : ℝ) ^ (1 - p) * ((∑ k : Fin n, ∫ z, (b k - z) ^ p ∂(P k)) / (n : ℝ)) := by ring

private lemma ae_bernoulliMeasure_eq_or (x y : ℝ) (q : I) :
    ∀ᵐ z ∂(bernoulliMeasure x y q), z = x ∨ z = y := by
  rw [ae_iff]
  have hset : {z : ℝ | ¬ (z = x ∨ z = y)} = ({x, y} : Set ℝ)ᶜ := by ext z; simp
  have hmeas : MeasurableSet (({x, y} : Set ℝ)ᶜ) :=
    ((measurableSet_singleton x).union (measurableSet_singleton y)).compl
  rw [hset]
  exact bernoulliMeasure_apply_of_notMem_of_notMem q hmeas (by simp) (by simp)

private lemma integral_prod_bernoulliMeasure (x y : ℝ) (q : I) {g : ℝ × ℝ → ℝ}
    (hg : Measurable g) :
    ∫ w, g w ∂((bernoulliMeasure x y q).prod (bernoulliMeasure x y q)) =
      (q : ℝ) ^ 2 * g (x, x) + (q : ℝ) * (1 - (q : ℝ)) * g (x, y) +
        (1 - (q : ℝ)) * (q : ℝ) * g (y, x) + (1 - (q : ℝ)) ^ 2 * g (y, y) := by
  let μ := bernoulliMeasure x y q
  let B : ℝ := max (max ‖g (x, x)‖ ‖g (x, y)‖) (max ‖g (y, x)‖ ‖g (y, y)‖)
  have hg_int : Integrable g (μ.prod μ) := by
    refine Integrable.of_bound hg.aestronglyMeasurable B ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually
        (ae_bernoulliMeasure_eq_or x y q),
      Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually
        (ae_bernoulliMeasure_eq_or x y q)] with w hw1 hw2
    rcases hw1 with h1 | h1 <;> rcases hw2 with h2 | h2
    · have hw : w = (x, x) := Prod.ext h1 h2
      rw [hw]; exact (le_max_left _ _).trans (le_max_left _ _)
    · have hw : w = (x, y) := Prod.ext h1 h2
      rw [hw]; exact (le_max_right _ _).trans (le_max_left _ _)
    · have hw : w = (y, x) := Prod.ext h1 h2
      rw [hw]; exact (le_max_left _ _).trans (le_max_right _ _)
    · have hw : w = (y, y) := Prod.ext h1 h2
      rw [hw]; exact (le_max_right _ _).trans (le_max_right _ _)
  rw [integral_prod g hg_int]
  simp_rw [μ, integral_bernoulliMeasure, smul_eq_mul]
  ring

/-- **Optimality of the factor `2` on shifted `Bernoulli(ε)` laws**: for `c > 0`,
`ε ∈ Ioo 0 1`, and `P_ε k = bernoulliMeasure (b k - c) (b k) ⟨ε, ...⟩` (the law of `b k - c B_k`
with `B_k ~ Bernoulli(ε)`), we have `z ≤ b k` a.e., `M_{k,p} = ε * c ^ p`,
`∫ H_k ^ p = 2 * ε * (1 - ε) * c ^ p / n ^ p`, both coordinatewise and summed ratios equal `1 - ε`,
and `1 - ε → 1` as `ε → 0⁺`. -/
theorem bernoulli_replacement_moments_sharpness {n : ℕ} [NeZero n] (b : Fin n → ℝ)
    {c p ε : ℝ} (hc : 0 < c) (hp : 0 < p) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    let q : I := ⟨ε, hε.1.le, hε.2.le⟩
    let P : Fin n → Measure ℝ := fun k ↦ bernoulliMeasure (b k - c) (b k) q
    (∀ k, ∀ᵐ z ∂(P k), z ≤ b k) ∧
      (∀ k, ∫ z, (b k - z) ^ p ∂(P k) = ε * c ^ p) ∧
      (∀ k, ∫ w : ℝ × ℝ, (|w.1 - w.2| / (n : ℝ)) ^ p ∂((P k).prod (P k)) =
        2 * ε * (1 - ε) * c ^ p / (n : ℝ) ^ p) ∧
      (∀ k, (∫ w : ℝ × ℝ, (|w.1 - w.2| / (n : ℝ)) ^ p ∂((P k).prod (P k))) /
          (2 * (∫ z, (b k - z) ^ p ∂(P k)) / (n : ℝ) ^ p) = 1 - ε) ∧
      (∑ k : Fin n, ∫ w : ℝ × ℝ, (|w.1 - w.2| / (n : ℝ)) ^ p ∂((P k).prod (P k))) /
          (2 * ((∑ k : Fin n, ∫ z, (b k - z) ^ p ∂(P k)) / (n : ℝ) ^ p)) = 1 - ε ∧
      Tendsto (fun u : ℝ ↦ 1 - u) (𝓝[>] 0) (𝓝 1) := by
  intro q P
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
  have hcp_pos : 0 < c ^ p := Real.rpow_pos_of_pos hc p
  have hnp_pos : 0 < (n : ℝ) ^ p := Real.rpow_pos_of_pos hn_pos p
  have hae : ∀ k, ∀ᵐ z ∂(P k), z ≤ b k := fun k ↦
    (ae_bernoulliMeasure_eq_or (b k - c) (b k) q).mono fun z hz ↦ by
      rcases hz with rfl | rfl <;> linarith
  have hMk : ∀ k, ∫ z, (b k - z) ^ p ∂(P k) = ε * c ^ p := fun k ↦ by
    simp only [P, integral_bernoulliMeasure, q, smul_eq_mul, sub_sub_cancel, sub_self,
      Real.zero_rpow hp.ne', mul_zero, add_zero]
  have hHk : ∀ k, ∫ w : ℝ × ℝ, (|w.1 - w.2| / (n : ℝ)) ^ p ∂((P k).prod (P k)) =
      2 * ε * (1 - ε) * c ^ p / (n : ℝ) ^ p := fun k ↦ by
    have hg_meas : Measurable (fun w : ℝ × ℝ ↦ (|w.1 - w.2| / (n : ℝ)) ^ p) :=
      (((continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)).div_const
        (n : ℝ)).pow_const p)
    rw [integral_prod_bernoulliMeasure (b k - c) (b k) q hg_meas]
    have h1 : |(b k - c) - b k| = c := by
      have : (b k - c) - b k = -c := by ring
      rw [this, abs_neg, abs_of_pos hc]
    have h2 : |b k - (b k - c)| = c := by
      have : b k - (b k - c) = c := by ring
      rw [this, abs_of_pos hc]
    simp only [q, sub_self, abs_zero, zero_div, Real.zero_rpow hp.ne', mul_zero, zero_add, add_zero,
      h1, h2, Real.div_rpow hc.le hn_pos.le]
    ring
  have hrat_k : ∀ k, (∫ w : ℝ × ℝ, (|w.1 - w.2| / (n : ℝ)) ^ p ∂((P k).prod (P k))) /
      (2 * (∫ z, (b k - z) ^ p ∂(P k)) / (n : ℝ) ^ p) = 1 - ε := fun k ↦ by
    rw [hHk k, hMk k]
    have hε_ne : ε ≠ 0 := hε.1.ne'
    have hcp_ne : c ^ p ≠ 0 := hcp_pos.ne'
    have hnp_ne : (n : ℝ) ^ p ≠ 0 := hnp_pos.ne'
    field_simp
  have hrat_sum : (∑ k : Fin n, ∫ w : ℝ × ℝ, (|w.1 - w.2| / (n : ℝ)) ^ p ∂((P k).prod (P k))) /
      (2 * ((∑ k : Fin n, ∫ z, (b k - z) ^ p ∂(P k)) / (n : ℝ) ^ p)) = 1 - ε := by
    simp_rw [hHk, hMk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hε_ne : ε ≠ 0 := hε.1.ne'
    have hcp_ne : c ^ p ≠ 0 := hcp_pos.ne'
    have hnp_ne : (n : ℝ) ^ p ≠ 0 := hnp_pos.ne'
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    field_simp
  have htend : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝 0) (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_id
    simpa only [sub_zero] using h0.mono_left nhdsWithin_le_nhds
  exact ⟨hae, hMk, hHk, hrat_k, hrat_sum, htend⟩

/-- **Impossibility of any universal constant `< 2` in the replacement-moment estimates**: for
every `[NeZero n]`, `p > 0`, and `C < 2`, there exist probability measures `P : Fin n → Measure ℝ`
and upper bounds `b : Fin n → ℝ` with `z ≤ b k` a.e. and integrable `(b k - z) ^ p` violating both
coordinatewise and summed replacement-moment bounds with constant `C`. -/
theorem not_exists_lt_two_replacement_moment_constant {n : ℕ} [NeZero n] {p C : ℝ}
    (hp : 0 < p) (hC : C < 2) :
    ∃ (P : Fin n → Measure ℝ) (_ : ∀ k, IsProbabilityMeasure (P k)) (b : Fin n → ℝ),
      (∀ k, ∀ᵐ z ∂(P k), z ≤ b k) ∧
      (∀ k, Integrable (fun z ↦ (b k - z) ^ p) (P k)) ∧
      C * (∫ z, (b ⟨0, NeZero.pos n⟩ - z) ^ p ∂(P ⟨0, NeZero.pos n⟩)) / (n : ℝ) ^ p <
        ∫ w : ℝ × ℝ, (|w.1 - w.2| / (n : ℝ)) ^ p
          ∂((P ⟨0, NeZero.pos n⟩).prod (P ⟨0, NeZero.pos n⟩)) ∧
      C * ((∑ k : Fin n, ∫ z, (b k - z) ^ p ∂(P k)) / (n : ℝ) ^ p) <
        ∑ k : Fin n, ∫ w : ℝ × ℝ, (|w.1 - w.2| / (n : ℝ)) ^ p ∂((P k).prod (P k)) := by
  let ε : ℝ := min (1 / 2) ((2 - C) / 4)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε_lt1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hε_le : ε ≤ (2 - C) / 4 := min_le_right _ _
  have hC_lt : C < 2 * (1 - ε) := by linarith
  let q : I := ⟨ε, hε_pos.le, hε_lt1.le⟩
  let b : Fin n → ℝ := fun _ ↦ 0
  let P : Fin n → Measure ℝ := fun k ↦ bernoulliMeasure (b k - 1) (b k) q
  obtain ⟨hae, hMk, hHk, _, _, _⟩ :=
    bernoulli_replacement_moments_sharpness b zero_lt_one hp ⟨hε_pos, hε_lt1⟩
  refine ⟨P, inferInstance, b, hae,
    fun k ↦ integrable_bernoulliMeasure _ _ _ _, ?_, ?_⟩
  · have hn_pos : 0 < (n : ℝ) ^ p := Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos n)) p
    have hM0 := hMk ⟨0, NeZero.pos n⟩
    have hH0 := hHk ⟨0, NeZero.pos n⟩
    rw [Real.one_rpow, mul_one] at hM0
    rw [Real.one_rpow, mul_one] at hH0
    dsimp only at hM0 hH0 ⊢
    rw [hM0, hH0]
    refine div_lt_div_of_pos_right ?_ hn_pos
    nlinarith
  · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
    have hnp_pos : 0 < (n : ℝ) ^ p := Real.rpow_pos_of_pos hn_pos p
    have hM_sum : (∑ k : Fin n, ∫ z, (b k - z) ^ p ∂(P k)) = (n : ℝ) * ε := by
      calc ∑ k : Fin n, ∫ z, (b k - z) ^ p ∂(P k)
          = ∑ _k : Fin n, (ε * (1 : ℝ) ^ p) := Finset.sum_congr rfl fun k _ ↦ hMk k
        _ = (n : ℝ) * ε := by simp [Real.one_rpow]
    have hH_sum : (∑ k : Fin n, ∫ w : ℝ × ℝ, (|w.1 - w.2| / (n : ℝ)) ^ p ∂((P k).prod (P k))) =
        (n : ℝ) * (2 * ε * (1 - ε) / (n : ℝ) ^ p) := by
      calc ∑ k : Fin n, ∫ w : ℝ × ℝ, (|w.1 - w.2| / (n : ℝ)) ^ p ∂((P k).prod (P k))
          = ∑ _k : Fin n, (2 * ε * (1 - ε) * (1 : ℝ) ^ p / (n : ℝ) ^ p) :=
            Finset.sum_congr rfl fun k _ ↦ hHk k
        _ = (n : ℝ) * (2 * ε * (1 - ε) / (n : ℝ) ^ p) := by simp [Real.one_rpow]
    rw [hM_sum, hH_sum, ← mul_div_assoc, ← mul_div_assoc]
    refine div_lt_div_of_pos_right ?_ hnp_pos
    calc C * ((n : ℝ) * ε) = ((n : ℝ) * ε) * C := by ring
      _ < ((n : ℝ) * ε) * (2 * (1 - ε)) :=
          mul_lt_mul_of_pos_left hC_lt (mul_pos hn_pos hε_pos)
      _ = (n : ℝ) * (2 * ε * (1 - ε)) := by ring

end ReplacementMoments

/-! ### Markov Envelope Tail Inequality and Stepwise Sharpness -/

section MarkovStep

/-- **Markov inequality for replacement envelopes**: for `[NeZero n]`, `p > 0`, `z > 0`, and
`Q ≥ 1`,
`∑_k P(H_k > z / (4 Q)) ≤ (4 Q) ^ p / z ^ p * ∑_k E[H_k ^ p] ≤ 2 * (4 Q) ^ p * V_n / z ^ p`. -/
theorem sum_probReal_replacementEnvelope_gt_le {n : ℕ} [NeZero n] (P : Fin n → Measure ℝ)
    [∀ k, IsProbabilityMeasure (P k)] {b : Fin n → ℝ} {p z Q : ℝ}
    (hp : 0 < p) (hb : ∀ k, ∀ᵐ u ∂(P k), u ≤ b k)
    (hM : ∀ k, Integrable (fun u ↦ (b k - u) ^ p) (P k))
    (hz : 0 < z) (hQ : 1 ≤ Q) :
    (∑ k : Fin n,
        (((P k).prod (P k)) {q : ℝ × ℝ | z / (4 * Q) < |q.1 - q.2| / (n : ℝ)}).toReal) ≤
      (4 * Q) ^ p / z ^ p *
        (∑ k : Fin n, ∫ q : ℝ × ℝ, (|q.1 - q.2| / (n : ℝ)) ^ p ∂((P k).prod (P k))) ∧
    (4 * Q) ^ p / z ^ p *
        (∑ k : Fin n, ∫ q : ℝ × ℝ, (|q.1 - q.2| / (n : ℝ)) ^ p ∂((P k).prod (P k))) ≤
      2 * (4 * Q) ^ p * (((∑ k : Fin n, ∫ u, (b k - u) ^ p ∂(P k)) / (n : ℝ) ^ p) / z ^ p) := by
  let a : ℝ := z / (4 * Q)
  have h4Q_pos : 0 < 4 * Q := by linarith
  have ha_pos : 0 < a := div_pos hz h4Q_pos
  have hap_pos : 0 < a ^ p := Real.rpow_pos_of_pos ha_pos p
  have hap_inv : (4 * Q) ^ p / z ^ p = (a ^ p)⁻¹ := by
    dsimp only [a]
    rw [Real.div_rpow hz.le h4Q_pos.le, inv_div]
  have hcoord : ∀ k : Fin n,
      (((P k).prod (P k)) {q : ℝ × ℝ | a < |q.1 - q.2| / (n : ℝ)}).toReal ≤
        (a ^ p)⁻¹ * ∫ q : ℝ × ℝ, (|q.1 - q.2| / (n : ℝ)) ^ p ∂((P k).prod (P k)) := by
    intro k
    let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | a < |q.1 - q.2| / (n : ℝ)}
    have hS_meas : MeasurableSet S :=
      measurableSet_lt measurable_const
        ((continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)).div_const (n : ℝ))
    have hH_int := integrable_replacementEnvelope_rpow n hp (hb k) (hM k)
    have hind_le : ∀ q : ℝ × ℝ,
        S.indicator (fun _ ↦ a ^ p) q ≤ (|q.1 - q.2| / (n : ℝ)) ^ p := fun q ↦ by
      by_cases hq : q ∈ S
      · simp only [hq, indicator_of_mem]
        exact Real.rpow_le_rpow ha_pos.le (le_of_lt hq) hp.le
      · simp only [hq, not_false_eq_true, indicator_of_notMem]
        exact Real.rpow_nonneg (div_nonneg (abs_nonneg _) (Nat.cast_nonneg n)) p
    have hint_le := integral_mono ((integrable_const _).indicator hS_meas) hH_int hind_le
    rw [integral_indicator_const _ hS_meas, Measure.real, smul_eq_mul, mul_comm] at hint_le
    exact (le_inv_mul_iff₀ hap_pos).2 hint_le
  refine ⟨?_, ?_⟩
  · rw [hap_inv, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ hcoord k
  · have hsum_le := (sum_integral_replacementEnvelope_rpow_le P hp hb hM).1
    have hcoef_nn : 0 ≤ (4 * Q) ^ p / z ^ p :=
      div_nonneg (Real.rpow_nonneg h4Q_pos.le p) (Real.rpow_pos_of_pos hz p).le
    calc (4 * Q) ^ p / z ^ p *
          (∑ k : Fin n, ∫ q : ℝ × ℝ, (|q.1 - q.2| / (n : ℝ)) ^ p ∂((P k).prod (P k)))
        ≤ (4 * Q) ^ p / z ^ p *
            (2 * ((∑ k : Fin n, ∫ u, (b k - u) ^ p ∂(P k)) / (n : ℝ) ^ p)) :=
          mul_le_mul_of_nonneg_left hsum_le hcoef_nn
      _ = 2 * (4 * Q) ^ p *
            (((∑ k : Fin n, ∫ u, (b k - u) ^ p ∂(P k)) / (n : ℝ) ^ p) / z ^ p) := by ring

/-- **Sharpness of the Markov envelope step**: for `a = z / (4 Q) > 0`, `δ > 0`,
`c = n a (1 + δ)`, and `P_ε k = bernoulliMeasure (b k - c) (b k) ⟨ε, ...⟩` (`ε ∈ Ioo 0 1`),
`P(H_k > a) = 2 ε (1 - ε)`, the Markov ratio equals `(1 + δ) ^ (-p) → 1` (`δ → 0⁺`), and the
combined ratio against `2 V_n / a ^ p` equals `(1 - ε) * (1 + δ) ^ (-p) → 1` as
`(ε, δ) → (0⁺, 0⁺)`. -/
theorem bernoulli_markov_step_sharpness {n : ℕ} [NeZero n] (b : Fin n → ℝ)
    {p z Q δ ε : ℝ} (hp : 0 < p) (hz : 0 < z) (hQ : 1 ≤ Q) (hδ : 0 < δ)
    (hε : ε ∈ Ioo (0 : ℝ) 1) :
    let a : ℝ := z / (4 * Q)
    let c : ℝ := (n : ℝ) * a * (1 + δ)
    let q : I := ⟨ε, hε.1.le, hε.2.le⟩
    let P : Fin n → Measure ℝ := fun k ↦ bernoulliMeasure (b k - c) (b k) q
    (∀ k, (((P k).prod (P k)) {w : ℝ × ℝ | a < |w.1 - w.2| / (n : ℝ)}).toReal =
        2 * ε * (1 - ε)) ∧
      (∑ k : Fin n, (((P k).prod (P k)) {w : ℝ × ℝ | a < |w.1 - w.2| / (n : ℝ)}).toReal) /
          (a ^ (-p) * ∑ k : Fin n,
            ∫ w : ℝ × ℝ, (|w.1 - w.2| / (n : ℝ)) ^ p ∂((P k).prod (P k))) =
        (1 + δ) ^ (-p) ∧
      (∑ k : Fin n, (((P k).prod (P k)) {w : ℝ × ℝ | a < |w.1 - w.2| / (n : ℝ)}).toReal) /
          (2 * ((∑ k : Fin n, ∫ u, (b k - u) ^ p ∂(P k)) / (n : ℝ) ^ p) / a ^ p) =
        (1 - ε) * (1 + δ) ^ (-p) ∧
      Tendsto (fun d : ℝ ↦ (1 + d) ^ (-p)) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun u : ℝ × ℝ ↦ (1 - u.1) * (1 + u.2) ^ (-p)) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 1) := by
  intro a c q P
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
  have ha_pos : 0 < a := div_pos hz (by linarith)
  have h1δ_pos : 0 < 1 + δ := by linarith
  have hc_pos : 0 < c := mul_pos (mul_pos hn_pos ha_pos) h1δ_pos
  obtain ⟨_, hMk, hHk, _, _, _⟩ :=
    bernoulli_replacement_moments_sharpness b hc_pos hp hε
  have hprob_k : ∀ k, (((P k).prod (P k)) {w : ℝ × ℝ | a < |w.1 - w.2| / (n : ℝ)}).toReal =
      2 * ε * (1 - ε) := fun k ↦ by
    let S : Set (ℝ × ℝ) := {w : ℝ × ℝ | a < |w.1 - w.2| / (n : ℝ)}
    have hS_meas : MeasurableSet S :=
      measurableSet_lt measurable_const
        ((continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)).div_const (n : ℝ))
    have hind_int := integral_indicator_one hS_meas (μ := (P k).prod (P k))
    rw [Measure.real] at hind_int
    rw [← hind_int,
      integral_prod_bernoulliMeasure (b k - c) (b k) q (measurable_one.indicator hS_meas)]
    have hmem_diag1 : ((b k - c, b k - c) : ℝ × ℝ) ∉ S := by
      simp [S, ha_pos.not_gt]
    have hmem_diag2 : ((b k, b k) : ℝ × ℝ) ∉ S := by
      simp [S, ha_pos.not_gt]
    have hoff_val : c / (n : ℝ) = a * (1 + δ) := by
      dsimp only [c]; field_simp
    have hmem_off1 : ((b k - c, b k) : ℝ × ℝ) ∈ S := by
      change a < |(b k - c) - b k| / (n : ℝ)
      have h1 : |(b k - c) - b k| = c := by
        have : (b k - c) - b k = -c := by ring
        rw [this, abs_neg, abs_of_pos hc_pos]
      rw [h1, hoff_val]
      nlinarith
    have hmem_off2 : ((b k, b k - c) : ℝ × ℝ) ∈ S := by
      change a < |b k - (b k - c)| / (n : ℝ)
      have h1 : |b k - (b k - c)| = c := by
        have : b k - (b k - c) = c := by ring
        rw [this, abs_of_pos hc_pos]
      rw [h1, hoff_val]
      nlinarith
    simp only [q, hmem_diag1, hmem_diag2, hmem_off1, hmem_off2, not_false_eq_true,
      indicator_of_notMem, indicator_of_mem, Pi.one_apply]
    ring
  have hc_div_n : c ^ p / (n : ℝ) ^ p = a ^ p * (1 + δ) ^ p := by
    rw [← Real.div_rpow hc_pos.le hn_pos.le]
    have : c / (n : ℝ) = a * (1 + δ) := by dsimp only [c]; field_simp
    rw [this, Real.mul_rpow ha_pos.le h1δ_pos.le]
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hε_ne : ε ≠ 0 := hε.1.ne'
  have h1ε_ne : 1 - ε ≠ 0 := sub_ne_zero.2 hε.2.ne'
  have hap_ne : a ^ p ≠ 0 := (Real.rpow_pos_of_pos ha_pos p).ne'
  have h1δp_ne : (1 + δ) ^ p ≠ 0 := (Real.rpow_pos_of_pos h1δ_pos p).ne'
  have hsum_prob :
      (∑ k : Fin n, (((P k).prod (P k)) {w : ℝ × ℝ | a < |w.1 - w.2| / (n : ℝ)}).toReal) =
        (n : ℝ) * (2 * ε * (1 - ε)) := by
    calc ∑ k : Fin n, (((P k).prod (P k)) {w : ℝ × ℝ | a < |w.1 - w.2| / (n : ℝ)}).toReal
        = ∑ _k : Fin n, (2 * ε * (1 - ε)) := Finset.sum_congr rfl fun k _ ↦ hprob_k k
      _ = (n : ℝ) * (2 * ε * (1 - ε)) := by simp
  have hsum_H :
      (∑ k : Fin n, ∫ w : ℝ × ℝ, (|w.1 - w.2| / (n : ℝ)) ^ p ∂((P k).prod (P k))) =
        (n : ℝ) * (2 * ε * (1 - ε) * (a ^ p * (1 + δ) ^ p)) := by
    calc ∑ k : Fin n, ∫ w : ℝ × ℝ, (|w.1 - w.2| / (n : ℝ)) ^ p ∂((P k).prod (P k))
        = ∑ _k : Fin n, (2 * ε * (1 - ε) * (c ^ p / (n : ℝ) ^ p)) :=
          Finset.sum_congr rfl fun k _ ↦ by dsimp only [P]; rw [hHk k, mul_div_assoc]
      _ = (n : ℝ) * (2 * ε * (1 - ε) * (a ^ p * (1 + δ) ^ p)) := by simp [hc_div_n]
  have hsum_M : (∑ k : Fin n, ∫ u, (b k - u) ^ p ∂(P k)) = (n : ℝ) * (ε * c ^ p) := by
    calc ∑ k : Fin n, ∫ u, (b k - u) ^ p ∂(P k)
        = ∑ _k : Fin n, (ε * c ^ p) := Finset.sum_congr rfl fun k _ ↦ hMk k
      _ = (n : ℝ) * (ε * c ^ p) := by simp
  have hrat1 :
      (∑ k : Fin n, (((P k).prod (P k)) {w : ℝ × ℝ | a < |w.1 - w.2| / (n : ℝ)}).toReal) /
        (a ^ (-p) * ∑ k : Fin n,
          ∫ w : ℝ × ℝ, (|w.1 - w.2| / (n : ℝ)) ^ p ∂((P k).prod (P k))) =
        (1 + δ) ^ (-p) := by
    rw [hsum_prob, hsum_H, Real.rpow_neg ha_pos.le, Real.rpow_neg h1δ_pos.le]
    field_simp
  have hrat2 :
      (∑ k : Fin n, (((P k).prod (P k)) {w : ℝ × ℝ | a < |w.1 - w.2| / (n : ℝ)}).toReal) /
        (2 * ((∑ k : Fin n, ∫ u, (b k - u) ^ p ∂(P k)) / (n : ℝ) ^ p) / a ^ p) =
        (1 - ε) * (1 + δ) ^ (-p) := by
    rw [hsum_prob, hsum_M]
    have hrew : (n : ℝ) * (ε * c ^ p) / (n : ℝ) ^ p = (n : ℝ) * ε * (c ^ p / (n : ℝ) ^ p) := by
      ring
    rw [hrew, hc_div_n, Real.rpow_neg h1δ_pos.le]
    field_simp
  have htend1 : Tendsto (fun d : ℝ ↦ (1 + d) ^ (-p)) (𝓝[>] 0) (𝓝 1) := by
    have hc0 : ContinuousAt (fun d : ℝ ↦ (1 + d) ^ (-p)) 0 :=
      (continuousAt_const.add continuousAt_id).rpow continuousAt_const (Or.inl (by norm_num))
    simpa using hc0.tendsto.mono_left nhdsWithin_le_nhds
  have htend2 : Tendsto (fun u : ℝ × ℝ ↦ (1 - u.1) * (1 + u.2) ^ (-p))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 1) := by
    have hf1 : Tendsto (fun u : ℝ × ℝ ↦ 1 - u.1) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 1) := by
      have h0 : Tendsto (fun d : ℝ ↦ 1 - d) (𝓝 0) (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub tendsto_id
      have h1 : Tendsto (fun d : ℝ ↦ 1 - d) (𝓝[>] 0) (𝓝 1) := by
        simpa only [sub_zero] using h0.mono_left nhdsWithin_le_nhds
      exact h1.comp tendsto_fst
    have hf2 : Tendsto (fun u : ℝ × ℝ ↦ (1 + u.2) ^ (-p)) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 1) :=
      htend1.comp tendsto_snd
    simpa using hf1.mul hf2
  exact ⟨hprob_k, hrat1, hrat2, htend1, htend2⟩

end MarkovStep

/-! ### Unconditional Proof of the Polynomial Tail Bounds and Minimum Attainment -/

section PolynomialTailBound

/-- The polynomial tail-bound expression at parameter `Q`:
`2 * (4 * Q) ^ p * (Mbar / (t ^ p * n ^ (p - 1))) +
 2 * (2 * exp 1 * 4 ^ p * Q ^ (p - 1) * (Mbar / (t ^ p * n ^ (p - 1)))) ^ Q`. -/
noncomputable def polyTailTerm (p Mbar : ℝ) (n : ℕ) (t Q : ℝ) : ℝ :=
  2 * (4 * Q) ^ p * (Mbar / (t ^ p * (n : ℝ) ^ (p - 1))) +
    2 * (2 * Real.exp 1 * 4 ^ p * Q ^ (p - 1) *
      (Mbar / (t ^ p * (n : ℝ) ^ (p - 1)))) ^ Q

/-- Unfolding lemma for `polyTailTerm`. -/
theorem polyTailTerm_def (p Mbar : ℝ) (n : ℕ) (t Q : ℝ) :
    polyTailTerm p Mbar n t Q =
      2 * (4 * Q) ^ p * (Mbar / (t ^ p * (n : ℝ) ^ (p - 1))) +
        2 * (2 * Real.exp 1 * 4 ^ p * Q ^ (p - 1) *
          (Mbar / (t ^ p * (n : ℝ) ^ (p - 1)))) ^ Q := by
  rfl

/-- Pointwise evaluation of `polyTailTerm`. -/
@[simp]
theorem polyTailTerm_apply (p Mbar : ℝ) (n : ℕ) (t Q : ℝ) :
    polyTailTerm p Mbar n t Q =
      2 * (4 * Q) ^ p * (Mbar / (t ^ p * (n : ℝ) ^ (p - 1))) +
        2 * (2 * Real.exp 1 * 4 ^ p * Q ^ (p - 1) *
          (Mbar / (t ^ p * (n : ℝ) ^ (p - 1)))) ^ Q := by
  rfl

private lemma exp_le_one_add_add_exp_div_rpow_mul_abs_rpow {p L s : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hL : 1 ≤ L) (hs : s ≤ L) :
    Real.exp s ≤ 1 + s + (Real.exp L / L ^ p) * |s| ^ p := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  rcases le_or_gt s 0 with hs0 | hs_pos
  · have hv_nn : 0 ≤ -s := neg_nonneg.2 hs0
    have hsc := exp_neg_le_one_sub_add_rpow_div hv_nn hp1 hp2
    rw [neg_neg, sub_neg_eq_add, ← abs_of_nonpos hs0] at hsc
    have hL_le_half : L ≤ Real.exp (L / 2) := by
      have h1 := add_one_le_exp (L / 2 - 1)
      have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hexp_split : Real.exp (L / 2) = Real.exp 1 * Real.exp (L / 2 - 1) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_split]
      nlinarith
    have hL2_le_exp : L ^ (2 : ℝ) ≤ Real.exp L := by
      rw [Real.rpow_two]
      have hsq : L ^ 2 ≤ Real.exp (L / 2) ^ 2 := pow_le_pow_left₀ hL_pos.le hL_le_half 2
      have hexp2 : Real.exp (L / 2) ^ 2 = Real.exp L := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rwa [hexp2] at hsq
    have hLp_le : L ^ p ≤ Real.exp L :=
      (Real.rpow_le_rpow_of_exponent_le hL hp2).trans hL2_le_exp
    have hcoef : 1 / p ≤ Real.exp L / L ^ p := by
      have h1 : 1 / p ≤ 1 := div_le_one_of_le₀ hp1.le hp0.le
      have h2 : 1 ≤ Real.exp L / L ^ p := (one_le_div (Real.rpow_pos_of_pos hL_pos p)).2 hLp_le
      exact h1.trans h2
    have hterm := mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (abs_nonneg s) p)
    have hrew : |s| ^ p / p = 1 / p * |s| ^ p := by ring
    linarith
  · rw [abs_of_pos hs_pos]
    have hη_nn : ∀ u : ℝ, 0 ≤ u → 0 ≤ (u - 2) * Real.exp u + u + 2 := by
      intro u hu
      rcases eq_or_lt_of_le hu with rfl | hu_pos
      · norm_num
      · let η : ℝ → ℝ := fun t ↦ (t - 2) * Real.exp t + t + 2
        let η' : ℝ → ℝ := fun t ↦ (t - 1) * Real.exp t + 1
        have hη0 : η 0 = 0 := by simp [η]
        have hcont : ContinuousOn η (Icc 0 u) := by fun_prop
        have hderiv : ∀ t ∈ Ioo 0 u, HasDerivAt η (η' t) t := fun t _ ↦ by
          have hd1 := ((hasDerivAt_id t).sub (hasDerivAt_const t (2 : ℝ))).mul
            (Real.hasDerivAt_exp t)
          have hd := (hd1.add (hasDerivAt_id t)).add (hasDerivAt_const t (2 : ℝ))
          exact hd.congr_of_eventuallyEq (EventuallyEq.of_eq (by ext y; simp [η]))
            |>.congr_deriv (by dsimp [η']; ring)
        obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope η η' hu_pos hcont hderiv
        have hη'c : 0 ≤ η' c := by
          dsimp only [η']
          have h1 := mul_le_mul_of_nonneg_right (add_one_le_exp (-c)) (Real.exp_pos c).le
          rw [add_mul, one_mul, Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos c).ne'] at h1
          linarith
        rw [hη0, sub_zero, sub_zero, eq_div_iff hu_pos.ne'] at hc
        have hηu : 0 ≤ η u := by nlinarith
        simpa only [η] using hηu
    have hψ_mono : (Real.exp s - 1 - s) / s ^ 2 ≤ (Real.exp L - 1 - L) / L ^ 2 := by
      rcases eq_or_lt_of_le hs with rfl | hsL
      · exact le_rfl
      · let ψ : ℝ → ℝ := fun t ↦ (Real.exp t - 1 - t) / t ^ 2
        let ψ' : ℝ → ℝ := fun t ↦ ((t - 2) * Real.exp t + t + 2) / t ^ 3
        have hcont : ContinuousOn ψ (Icc s L) :=
          ((Real.continuous_exp.sub continuous_const).sub continuous_id).continuousOn.div
            (continuous_id.pow 2).continuousOn
            (fun t ht ↦ pow_ne_zero 2 (lt_of_lt_of_le hs_pos ht.1).ne')
        have hderiv : ∀ t ∈ Ioo s L, HasDerivAt ψ (ψ' t) t := fun t ht ↦ by
          have ht_pos : 0 < t := lt_trans hs_pos ht.1
          have hnum : HasDerivAt (fun y : ℝ ↦ Real.exp y - 1 - y) (Real.exp t - 1) t :=
            (((Real.hasDerivAt_exp t).sub (hasDerivAt_const t (1 : ℝ))).sub (hasDerivAt_id t))
              |>.congr_of_eventuallyEq (EventuallyEq.of_eq (by ext y; simp))
              |>.congr_deriv (by ring)
          have hden : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * t) t := by
            simpa using (hasDerivAt_pow 2 t)
          exact (hnum.div hden (pow_ne_zero 2 ht_pos.ne')).congr_deriv (by
            dsimp only [ψ']; field_simp; ring)
        obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope ψ ψ' hsL hcont hderiv
        have hc_pos : 0 < c := lt_trans hs_pos hc_mem.1
        have hψ'c : 0 ≤ ψ' c := div_nonneg (hη_nn c hc_pos.le) (pow_nonneg hc_pos.le 3)
        rw [eq_div_iff (sub_pos.2 hsL).ne'] at hc_eq
        have hdiff : 0 ≤ ψ L - ψ s := by nlinarith [sub_pos.2 hsL]
        dsimp only [ψ] at hdiff
        linarith
    have h1 : Real.exp s - 1 - s ≤ Real.exp L * (s / L) ^ (2 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hψ_mono (sq_nonneg s)
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 hs_pos.ne')] at hmul
      have hlt : (Real.exp L - 1 - L) / L ^ 2 * s ^ 2 ≤ Real.exp L * (s / L) ^ (2 : ℝ) := by
        rw [Real.rpow_two, div_pow]
        have : (Real.exp L - 1 - L) / L ^ 2 * s ^ 2 = (Real.exp L - 1 - L) * (s ^ 2 / L ^ 2) := by
          ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (sq_nonneg s) (sq_nonneg L))
      exact hmul.trans hlt
    have hratio_pow : (s / L) ^ (2 : ℝ) ≤ (s / L) ^ p :=
      Real.rpow_le_rpow_of_exponent_ge (div_pos hs_pos hL_pos)
        ((div_le_one hL_pos).2 hs) hp2
    have h2 : Real.exp L * (s / L) ^ (2 : ℝ) ≤ (Real.exp L / L ^ p) * s ^ p := by
      calc Real.exp L * (s / L) ^ (2 : ℝ)
          ≤ Real.exp L * (s / L) ^ p :=
            mul_le_mul_of_nonneg_left hratio_pow (Real.exp_pos L).le
        _ = (Real.exp L / L ^ p) * s ^ p := by
            rw [Real.div_rpow hs_pos.le hL_pos.le]; ring
    linarith

private lemma toReal_measure_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s t : Set Ω} (hst : s ⊆ t) :
    (μ s).toReal ≤ (μ t).toReal :=
  ENNReal.toReal_mono (measure_ne_top μ t) (measure_mono hst)

private lemma toReal_measure_le_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (s : Set Ω) :
    (μ s).toReal ≤ 1 := by
  simpa using toReal_measure_mono (μ := μ) (subset_univ s)

private lemma integral_exp_min_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_int : Integrable g μ) (hg_mean : ∫ z, g z ∂μ = 0)
    {p W Q a : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hg_pow_int : Integrable (fun z ↦ |g z| ^ p) μ)
    (hW_pos : 0 < W) (hQ : 1 ≤ Q) (ha : 0 < a)
    (hL_gt1 : 1 < Real.log (Q * a ^ p / W)) :
    let L := Real.log (Q * a ^ p / W)
    ∫ z, Real.exp ((L / a) * min (g z) a) ∂μ ≤ Real.exp (Q / W * ∫ z, |g z| ^ p ∂μ) := by
  intro L
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hap_pos : 0 < a ^ p := Real.rpow_pos_of_pos ha p
  have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have hL_pos : 0 < L := lt_trans zero_lt_one hL_gt1
  have hexp_L : Real.exp L = Q * a ^ p / W :=
    Real.exp_log (div_pos (mul_pos hQ_pos hap_pos) hW_pos)
  let lam : ℝ := L / a
  have hlam_pos : 0 < lam := div_pos hL_pos ha
  have hlam_a : lam * a = L := div_mul_cancel₀ L ha.ne'
  let U : ℝ → ℝ := fun z ↦ min (g z) a
  have hU_meas : Measurable U := hg_meas.min measurable_const
  have hU_abs : ∀ z, |U z| ≤ |g z| := fun z ↦ by
    rcases le_total (g z) a with hle | hge
    · dsimp only [U]; rw [min_eq_left hle]
    · dsimp only [U]; rw [min_eq_right hge, abs_of_pos ha, abs_of_pos (lt_of_lt_of_le ha hge)]
      exact hge
  have hU_int : Integrable U μ := hg_int.norm.mono' hU_meas.aestronglyMeasurable
    (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact hU_abs z)
  have hU_mean_le : ∫ z, U z ∂μ ≤ 0 := by
    rw [← hg_mean]; exact integral_mono hU_int hg_int fun _ ↦ min_le_left _ _
  have hexp_int : Integrable (fun z ↦ Real.exp (lam * U z)) μ :=
    Integrable.of_bound (hU_meas.const_mul lam).exp.aestronglyMeasurable (Real.exp L)
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← hlam_a]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (min_le_right _ _) hlam_pos.le))
  have hpt : ∀ z, Real.exp (lam * U z) ≤ 1 + lam * U z + Q / W * |g z| ^ p := fun z ↦ by
    have hs_le : lam * U z ≤ L := by
      rw [← hlam_a]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) hlam_pos.le
    have hsc := exp_le_one_add_add_exp_div_rpow_mul_abs_rpow hp1 hp2 hL_gt1.le hs_le
    have hrew : (Real.exp L / L ^ p) * |lam * U z| ^ p = Q / W * |U z| ^ p := by
      rw [abs_mul, abs_of_pos hlam_pos, Real.mul_rpow hlam_pos.le (abs_nonneg _), hexp_L]
      have hlam_p : lam ^ p * a ^ p = L ^ p := by
        rw [← Real.mul_rpow hlam_pos.le ha.le, hlam_a]
      have hLp_ne : L ^ p ≠ 0 := (Real.rpow_pos_of_pos hL_pos p).ne'
      have hap_ne : a ^ p ≠ 0 := hap_pos.ne'
      have hW_ne : W ≠ 0 := hW_pos.ne'
      rw [show Q * a ^ p / W / L ^ p * (lam ^ p * |U z| ^ p) =
        Q * (lam ^ p * a ^ p) / (W * L ^ p) * |U z| ^ p by ring, hlam_p]
      field_simp
    rw [hrew] at hsc
    have hmon := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) (hU_abs z) hp0.le) (div_pos hQ_pos hW_pos).le
    linarith
  have h12_int : Integrable (fun z ↦ (1 : ℝ) + lam * U z) μ :=
    (integrable_const 1).add (hU_int.const_mul lam)
  have h3_int : Integrable (fun z ↦ Q / W * |g z| ^ p) μ := hg_pow_int.const_mul (Q / W)
  have hint_le := integral_mono hexp_int (h12_int.add h3_int) hpt
  have hsplit1 := integral_add h12_int h3_int
  have hsplit2 := integral_add (integrable_const (1 : ℝ)) (hU_int.const_mul lam)
  dsimp only [Pi.add_apply] at hint_le
  rw [hsplit1, hsplit2, integral_const, smul_eq_mul, probReal_univ, one_mul,
    integral_const_mul, integral_const_mul] at hint_le
  have hlam_int_nonpos : lam * ∫ z, U z ∂μ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hlam_pos.le hU_mean_le
  have h1 : ∫ z, Real.exp (lam * U z) ∂μ ≤ 1 + Q / W * ∫ z, |g z| ^ p ∂μ := by linarith
  exact h1.trans (by linarith [add_one_le_exp (Q / W * ∫ z, |g z| ^ p ∂μ)])

private lemma probReal_sum_min_ge_le_rpow {n : ℕ} (P : Fin n → Measure ℝ)
    [∀ k, IsProbabilityMeasure (P k)] {g : Fin n → ℝ → ℝ}
    (hg_meas : ∀ k, Measurable (g k))
    (hg_int : ∀ k, Integrable (g k) (P k))
    (hg_mean : ∀ k, ∫ z, g k z ∂(P k) = 0)
    {p W Q a : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hg_pow_int : ∀ k, Integrable (fun z ↦ |g k z| ^ p) (P k))
    (hW_pos : 0 < W) (hW_sum : (∑ k : Fin n, ∫ z, |g k z| ^ p ∂(P k)) ≤ W)
    (hQ : 1 ≤ Q) (ha : 0 < a) (hratio : Real.exp 1 * W / (Q * a ^ p) < 1) :
    ((Measure.pi P) {x : Fin n → ℝ | 4 * Q * a ≤ ∑ k : Fin n, min (g k (x k)) a}).toReal ≤
      (Real.exp 1 * W / (Q * a ^ p)) ^ Q := by
  have hap_pos : 0 < a ^ p := Real.rpow_pos_of_pos ha p
  have hQap_pos : 0 < Q * a ^ p := mul_pos (lt_of_lt_of_le zero_lt_one hQ) hap_pos
  have he_gt_ratio : Real.exp 1 < Q * a ^ p / W :=
    (lt_div_iff₀ hW_pos).2 ((div_lt_one hQap_pos).1 hratio)
  let L : ℝ := Real.log (Q * a ^ p / W)
  have hL_gt1 : 1 < L := by
    dsimp only [L]
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) he_gt_ratio
  have hL_pos : 0 < L := lt_trans zero_lt_one hL_gt1
  have hexp_L : Real.exp L = Q * a ^ p / W := Real.exp_log (div_pos hQap_pos hW_pos)
  let lam : ℝ := L / a
  have hlam_pos : 0 < lam := div_pos hL_pos ha
  have hlam_a : lam * a = L := div_mul_cancel₀ L ha.ne'
  let U : Fin n → ℝ → ℝ := fun k z ↦ min (g k z) a
  have hU_meas : ∀ k, Measurable (U k) := fun k ↦ (hg_meas k).min measurable_const
  let μ := Measure.pi P
  have hmgf_le : ∫ x : Fin n → ℝ, Real.exp (lam * ∑ k : Fin n, U k (x k)) ∂μ ≤ Real.exp Q := by
    have hfun : (fun x : Fin n → ℝ ↦ Real.exp (lam * ∑ k : Fin n, U k (x k))) =
        fun x ↦ ∏ k : Fin n, Real.exp (lam * U k (x k)) := by
      ext x; rw [Finset.mul_sum, Real.exp_sum]
    dsimp only [μ]
    rw [hfun, integral_fintype_prod_eq_prod (f := fun k z ↦ Real.exp (lam * U k z))]
    calc ∏ k : Fin n, ∫ z, Real.exp (lam * U k z) ∂(P k)
        ≤ ∏ k : Fin n, Real.exp (Q / W * ∫ z, |g k z| ^ p ∂(P k)) := by
            gcongr with k _
            exact integral_exp_min_le (hg_meas k) (hg_int k) (hg_mean k) hp1 hp2
              (hg_pow_int k) hW_pos hQ ha hL_gt1
      _ = Real.exp (∑ k : Fin n, Q / W * ∫ z, |g k z| ^ p ∂(P k)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp Q := by
          rw [← Finset.mul_sum]
          refine Real.exp_le_exp.2 ?_
          calc Q / W * ∑ k : Fin n, ∫ z, |g k z| ^ p ∂(P k)
              ≤ Q / W * W := mul_le_mul_of_nonneg_left hW_sum (div_nonneg (by linarith) hW_pos.le)
            _ = Q := div_mul_cancel₀ Q hW_pos.ne'
  let E : Set (Fin n → ℝ) := {x | 4 * Q * a ≤ ∑ k : Fin n, U k (x k)}
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const
      (Finset.measurable_sum Finset.univ fun k _ ↦ (hU_meas k).comp (measurable_pi_apply k))
  have hexp_sum_int : Integrable (fun x : Fin n → ℝ ↦ Real.exp (lam * ∑ k, U k (x k))) μ :=
    Integrable.of_bound
      ((Finset.measurable_sum Finset.univ fun k _ ↦
        (hU_meas k).comp (measurable_pi_apply k)).const_mul lam).exp.aestronglyMeasurable
      (Real.exp ((n : ℝ) * L)) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.2 ?_
        have hsum_le : ∑ k : Fin n, U k (x k) ≤ (n : ℝ) * a := by
          calc ∑ k : Fin n, U k (x k) ≤ ∑ _k : Fin n, a :=
                Finset.sum_le_sum fun k _ ↦ min_le_right _ _
            _ = (n : ℝ) * a := by simp
        calc lam * ∑ k : Fin n, U k (x k) ≤ lam * ((n : ℝ) * a) :=
              mul_le_mul_of_nonneg_left hsum_le hlam_pos.le
          _ = (n : ℝ) * (lam * a) := by ring
          _ = (n : ℝ) * L := by rw [hlam_a])
  have hmarkov : Real.exp (4 * Q * L) * (μ E).toReal ≤ Real.exp Q := by
    have hind : ∀ x : Fin n → ℝ,
        E.indicator (fun _ ↦ Real.exp (4 * Q * L)) x ≤ Real.exp (lam * ∑ k, U k (x k)) := by
      intro x
      by_cases hx : x ∈ E
      · simp only [hx, indicator_of_mem]
        refine Real.exp_le_exp.2 ?_
        have h1 := mul_le_mul_of_nonneg_left hx hlam_pos.le
        have h2 : lam * (4 * Q * a) = 4 * Q * (lam * a) := by ring
        rw [h2, hlam_a] at h1
        exact h1
      · simp only [hx, not_false_eq_true, indicator_of_notMem, (Real.exp_pos _).le]
    have hint := integral_mono ((integrable_const _).indicator hE_meas) hexp_sum_int hind
    rw [integral_indicator_const _ hE_meas, Measure.real, smul_eq_mul, mul_comm] at hint
    exact hint.trans hmgf_le
  have hprob_le : (μ E).toReal ≤ Real.exp (Q * (1 - 4 * L)) := by
    refine ((le_inv_mul_iff₀ (Real.exp_pos _)).2 hmarkov).trans_eq ?_
    rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  refine hprob_le.trans ?_
  have hr_pos : 0 < W / (Q * a ^ p) := div_pos hW_pos hQap_pos
  have hr_lt1 : W / (Q * a ^ p) < 1 := by
    have he1 : (1 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h1 := mul_lt_mul_of_pos_right he1 hr_pos
    have h2 : Real.exp 1 * (W / (Q * a ^ p)) = Real.exp 1 * W / (Q * a ^ p) := by ring
    linarith
  have hexp_base : Real.exp (1 - 4 * L) ≤ Real.exp 1 * W / (Q * a ^ p) := by
    have hexp_negL : Real.exp (-L) = W / (Q * a ^ p) := by
      rw [Real.exp_neg, hexp_L, inv_div]
    have hsplit : Real.exp (1 - 4 * L) = Real.exp 1 * (Real.exp (-L)) ^ 4 := by
      have h4 : Real.exp (4 * (-L)) = (Real.exp (-L)) ^ 4 := by
        simpa using Real.exp_nat_mul (-L) 4
      rw [show 1 - 4 * L = 1 + 4 * (-L) by ring, Real.exp_add, h4]
    rw [hsplit, hexp_negL]
    have hpow4 : (W / (Q * a ^ p)) ^ 4 ≤ W / (Q * a ^ p) :=
      pow_le_of_le_one hr_pos.le hr_lt1.le (by decide)
    calc Real.exp 1 * (W / (Q * a ^ p)) ^ 4
        ≤ Real.exp 1 * (W / (Q * a ^ p)) := mul_le_mul_of_nonneg_left hpow4 (Real.exp_pos 1).le
      _ = Real.exp 1 * W / (Q * a ^ p) := by ring
  rw [mul_comm Q, Real.exp_mul]
  exact Real.rpow_le_rpow (Real.exp_pos _).le hexp_base (by linarith)

private lemma two_sided_sum_tail_le_of_moment_bound {n : ℕ} (P : Fin n → Measure ℝ)
    [∀ k, IsProbabilityMeasure (P k)] {g : Fin n → ℝ → ℝ}
    (hg_meas : ∀ k, Measurable (g k))
    (hg_int : ∀ k, Integrable (g k) (P k))
    (hg_mean : ∀ k, ∫ u, g k u ∂(P k) = 0)
    {p W z Q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hg_pow_int : ∀ k, Integrable (fun u ↦ |g k u| ^ p) (P k))
    (hW_nn : 0 ≤ W) (hW_sum : (∑ k : Fin n, ∫ u, |g k u| ^ p ∂(P k)) ≤ W)
    (hz : 0 < z) (hQ : 1 ≤ Q) :
    ((Measure.pi P) {x : Fin n → ℝ | z < |∑ k : Fin n, g k (x k)|}).toReal ≤
      (4 * Q) ^ p * (W / z ^ p) +
        2 * (Real.exp 1 * 4 ^ p * Q ^ (p - 1) * (W / z ^ p)) ^ Q := by
  let μ := Measure.pi P
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have h4Q_pos : 0 < 4 * Q := by linarith
  let a : ℝ := z / (4 * Q)
  have ha_pos : 0 < a := div_pos hz h4Q_pos
  have hap_pos : 0 < a ^ p := Real.rpow_pos_of_pos ha_pos p
  have hrew1 : W / a ^ p = (4 * Q) ^ p * (W / z ^ p) := by
    dsimp only [a]; rw [Real.div_rpow hz.le h4Q_pos.le]; field_simp
  have hrew2 : Real.exp 1 * W / (Q * a ^ p) =
      Real.exp 1 * 4 ^ p * Q ^ (p - 1) * (W / z ^ p) := by
    dsimp only [a]
    rw [Real.div_rpow hz.le h4Q_pos.le, Real.mul_rpow (by norm_num) hQ_pos.le]
    have hQp : Q ^ (p - 1) * Q = Q ^ p := by
      rw [← Real.rpow_add_one hQ_pos.ne']; ring_nf
    have hzp_ne : z ^ p ≠ 0 := (Real.rpow_pos_of_pos hz p).ne'
    have hQp_ne : Q ^ p ≠ 0 := (Real.rpow_pos_of_pos hQ_pos p).ne'
    have h4p_ne : (4 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) p).ne'
    calc Real.exp 1 * W / (Q * (z ^ p / ((4 : ℝ) ^ p * Q ^ p)))
        = Real.exp 1 * (4 : ℝ) ^ p * (Q ^ p / Q) * (W / z ^ p) := by field_simp
      _ = Real.exp 1 * 4 ^ p * Q ^ (p - 1) * (W / z ^ p) := by
          rw [← hQp, mul_div_cancel_right₀ _ hQ_pos.ne']
  rw [← hrew1, ← hrew2]
  rcases eq_or_lt_of_le hW_nn with rfl | hW_pos
  · have hsum_nn : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ ∫ u, |g k u| ^ p ∂(P k) := fun k _ ↦
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    have hall0 : ∀ k : Fin n, ∫ u, |g k u| ^ p ∂(P k) = 0 := fun k ↦
      le_antisymm ((Finset.single_le_sum hsum_nn (Finset.mem_univ k)).trans hW_sum)
        (hsum_nn k (Finset.mem_univ k))
    have hg_ae0 : ∀ k : Fin n, ∀ᵐ u ∂(P k), g k u = 0 := fun k ↦ by
      have hae_pow0 := (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun u ↦ Real.rpow_nonneg (abs_nonneg _) p) (hg_pow_int k)).1 (hall0 k)
      filter_upwards [hae_pow0] with u hu
      by_contra hne
      exact (Real.rpow_pos_of_pos (abs_pos.2 hne) p).ne' hu
    have hsum_ae0 : ∀ᵐ x ∂μ, ∑ k : Fin n, g k (x k) = 0 := by
      filter_upwards [ae_all_iff.2 fun k ↦
        (Measure.quasiMeasurePreserving_eval P k).tendsto_ae.eventually (hg_ae0 k)] with x hx
      exact Finset.sum_eq_zero fun k _ ↦ hx k
    have hprob0 : μ {x : Fin n → ℝ | z < |∑ k : Fin n, g k (x k)|} = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 hsum_ae0)
      intro h0
      simp [h0, hz.not_gt] at hx
    dsimp only [μ] at hprob0
    rw [hprob0, ENNReal.toReal_zero, zero_div, mul_zero, zero_div, Real.zero_rpow hQ_pos.ne',
      mul_zero, add_zero]
  · rcases le_or_gt 1 (Real.exp 1 * W / (Q * a ^ p)) with hbig | hsmall
    · have h1 : (1 : ℝ) ≤ (Real.exp 1 * W / (Q * a ^ p)) ^ Q :=
        Real.one_le_rpow hbig hQ_pos.le
      have hprob_le1 : (μ {x : Fin n → ℝ | z < |∑ k : Fin n, g k (x k)|}).toReal ≤ 1 :=
        toReal_measure_le_one μ _
      have hdiv_nn : 0 ≤ W / a ^ p := div_nonneg hW_pos.le hap_pos.le
      dsimp only [μ] at hprob_le1
      linarith
    · let A : Set (Fin n → ℝ) := ⋃ k : Fin n, {x | a < |g k (x k)|}
      let Ep : Set (Fin n → ℝ) := {x | 4 * Q * a ≤ ∑ k : Fin n, min (g k (x k)) a}
      let Em : Set (Fin n → ℝ) := {x | 4 * Q * a ≤ ∑ k : Fin n, min (-g k (x k)) a}
      have hsub : {x : Fin n → ℝ | z < |∑ k : Fin n, g k (x k)|} ⊆ A ∪ (Ep ∪ Em) := by
        intro x hx
        by_cases hxA : x ∈ A
        · exact Or.inl hxA
        · right
          simp only [A, mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at hxA
          have hz_eq : z = 4 * Q * a := by dsimp only [a]; field_simp
          change z < |∑ k : Fin n, g k (x k)| at hx
          rw [hz_eq, lt_abs] at hx
          rcases hx with hpos | hneg
          · left
            change 4 * Q * a ≤ ∑ k : Fin n, min (g k (x k)) a
            have heq : ∑ k : Fin n, min (g k (x k)) a = ∑ k : Fin n, g k (x k) :=
              Finset.sum_congr rfl fun k _ ↦ min_eq_left (le_trans (le_abs_self _) (hxA k))
            rw [heq]; exact hpos.le
          · right
            change 4 * Q * a ≤ ∑ k : Fin n, min (-g k (x k)) a
            have heq : ∑ k : Fin n, min (-g k (x k)) a = -∑ k : Fin n, g k (x k) := by
              rw [← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun k _ ↦
                min_eq_left (le_trans (neg_le_abs _) (hxA k))
            rw [heq]; exact hneg.le
      have hA_le : (μ A).toReal ≤ W / a ^ p := by
        have hA_union : μ A ≤ ∑ k : Fin n, μ {x | a < |g k (x k)|} := measure_iUnion_fintype_le μ _
        have hA_real : (μ A).toReal ≤ ∑ k : Fin n, (μ {x | a < |g k (x k)|}).toReal := by
          refine (ENNReal.toReal_mono (ENNReal.sum_lt_top.2 fun k _ ↦ measure_lt_top _ _).ne
            hA_union).trans_eq ?_
          exact ENNReal.toReal_sum fun k _ ↦ measure_ne_top _ _
        have hcoord_le : ∀ k : Fin n,
            (μ {x | a < |g k (x k)|}).toReal ≤ (a ^ p)⁻¹ * ∫ u, |g k u| ^ p ∂(P k) := by
          intro k
          let Sk : Set ℝ := {u | a < |g k u|}
          have hSk_meas : MeasurableSet Sk :=
            measurableSet_lt measurable_const (continuous_abs.measurable.comp (hg_meas k))
          have hmp_eq : μ {x | a < |g k (x k)|} = (P k) Sk := by
            rw [← (measurePreserving_eval (μ := P) k).measure_preimage hSk_meas.nullMeasurableSet]
            rfl
          rw [hmp_eq]
          have hind : ∀ u : ℝ, Sk.indicator (fun _ ↦ a ^ p) u ≤ |g k u| ^ p := fun u ↦ by
            by_cases hu : u ∈ Sk
            · simp only [hu, indicator_of_mem]
              exact Real.rpow_le_rpow ha_pos.le (le_of_lt hu) hp0.le
            · simp only [hu, not_false_eq_true, indicator_of_notMem]
              exact Real.rpow_nonneg (abs_nonneg _) p
          have hint := integral_mono ((integrable_const _).indicator hSk_meas) (hg_pow_int k) hind
          rw [integral_indicator_const _ hSk_meas, Measure.real, smul_eq_mul, mul_comm] at hint
          exact (le_inv_mul_iff₀ hap_pos).2 hint
        calc (μ A).toReal
            ≤ ∑ k : Fin n, ((a ^ p)⁻¹ * ∫ u, |g k u| ^ p ∂(P k)) :=
              hA_real.trans (Finset.sum_le_sum fun k _ ↦ hcoord_le k)
          _ = (a ^ p)⁻¹ * ∑ k : Fin n, ∫ u, |g k u| ^ p ∂(P k) := (Finset.mul_sum _ _ _).symm
          _ ≤ (a ^ p)⁻¹ * W := mul_le_mul_of_nonneg_left hW_sum (inv_nonneg.2 hap_pos.le)
          _ = W / a ^ p := inv_mul_eq_div _ _
      have hEp_le := probReal_sum_min_ge_le_rpow P hg_meas hg_int hg_mean hp1 hp2
        hg_pow_int hW_pos hW_sum hQ ha_pos hsmall
      let gn : Fin n → ℝ → ℝ := fun k u ↦ -g k u
      have hEm_le : (μ Em).toReal ≤ (Real.exp 1 * W / (Q * a ^ p)) ^ Q :=
        probReal_sum_min_ge_le_rpow P (g := gn)
          (fun k ↦ (hg_meas k).neg) (fun k ↦ (hg_int k).neg)
          (fun k ↦ by dsimp only [gn]; rw [integral_neg, hg_mean k, neg_zero])
          hp1 hp2
          (fun k ↦ by dsimp only [gn]; simpa only [abs_neg] using hg_pow_int k)
          hW_pos (by dsimp only [gn]; simpa only [abs_neg] using hW_sum) hQ ha_pos hsmall
      have hunion_enn : μ {x : Fin n → ℝ | z < |∑ k : Fin n, g k (x k)|} ≤
          μ A + (μ Ep + μ Em) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add_right (measure_union_le _ _) _))
      have hunion_real : (μ {x : Fin n → ℝ | z < |∑ k : Fin n, g k (x k)|}).toReal ≤
          (μ A).toReal + ((μ Ep).toReal + (μ Em).toReal) := by
        refine (ENNReal.toReal_mono
          (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _,
            ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩⟩) hunion_enn).trans_eq ?_
        rw [ENNReal.toReal_add (measure_ne_top _ _)
          (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩),
          ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      dsimp only [μ, Ep] at hunion_real hEp_le ⊢
      linarith

private lemma integrable_id_and_centered_moment_le {n : ℕ} [NeZero n] (P : Fin n → Measure ℝ)
    [∀ k, IsProbabilityMeasure (P k)] {b : Fin n → ℝ} {p : ℝ} (hp1 : 1 < p)
    (hb : ∀ k, ∀ᵐ z ∂(P k), z ≤ b k)
    (hM : ∀ k, Integrable (fun z ↦ (b k - z) ^ p) (P k)) :
    (∀ k, Integrable (fun z : ℝ ↦ z) (P k)) ∧
      (∀ k, Integrable (fun z ↦ |(z - ∫ u, u ∂(P k)) / (n : ℝ)| ^ p) (P k)) ∧
      (∑ k : Fin n, ∫ z, |(z - ∫ u, u ∂(P k)) / (n : ℝ)| ^ p ∂(P k)) ≤
        2 * ((∑ k : Fin n, ∫ z, (b k - z) ^ p ∂(P k)) / (n : ℝ) ^ p) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
  have hbz_int : ∀ k, Integrable (fun z ↦ b k - z) (P k) := fun k ↦ by
    refine ((integrable_const (1 : ℝ)).add (hM k)).mono'
      (measurable_const.sub measurable_id).aestronglyMeasurable ?_
    filter_upwards [hb k] with z hz
    have hnn : 0 ≤ b k - z := sub_nonneg.2 hz
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    change b k - z ≤ 1 + (b k - z) ^ p
    rcases le_or_gt (b k - z) 1 with hle1 | hgt1
    · linarith [Real.rpow_nonneg hnn p]
    · have hpow : b k - z ≤ (b k - z) ^ p := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hgt1.le hp1.le
      linarith
  have hid_int : ∀ k, Integrable (fun z : ℝ ↦ z) (P k) := fun k ↦ by
    have : (fun z : ℝ ↦ z) = fun z ↦ b k - (b k - z) := by ext z; ring
    rw [this]
    exact (integrable_const (b k)).sub (hbz_int k)
  have hZ_pow_ae : ∀ k : Fin n, ∀ᵐ z ∂(P k),
      |(z - ∫ u, u ∂(P k)) / (n : ℝ)| ^ p ≤ ∫ u, (|z - u| / (n : ℝ)) ^ p ∂(P k) := by
    intro k
    have hH := integrable_replacementEnvelope_rpow n hp0 (hb k) (hM k)
    filter_upwards [hH.prod_right_ae] with z hpow_int
    have hsub_int : Integrable (fun u ↦ (z - u) / (n : ℝ)) (P k) :=
      ((integrable_const z).sub (hid_int k)).div_const (n : ℝ)
    have hint_eq : (z - ∫ u, u ∂(P k)) / (n : ℝ) = ∫ u, (z - u) / (n : ℝ) ∂(P k) := by
      rw [integral_div, integral_sub (integrable_const z) (hid_int k), integral_const,
        probReal_univ, smul_eq_mul, one_mul]
    have hnorm_le : |(z - ∫ u, u ∂(P k)) / (n : ℝ)| ≤ ∫ u, |z - u| / (n : ℝ) ∂(P k) := by
      rw [hint_eq, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans_eq
        (integral_congr_ae (ae_of_all _ fun u ↦ ?_))
      change ‖(z - u) / (n : ℝ)‖ = |z - u| / (n : ℝ)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hn_pos]
    have habs_int : Integrable (fun u ↦ |z - u| / (n : ℝ)) (P k) :=
      hsub_int.norm.congr (ae_of_all _ fun u ↦ by
        change ‖(z - u) / (n : ℝ)‖ = |z - u| / (n : ℝ)
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hn_pos])
    have hjensen := (convexOn_rpow hp1.le).map_integral_le
      (Real.continuous_rpow_const hp0.le).continuousOn isClosed_Ici
      (ae_of_all _ fun u ↦ div_nonneg (abs_nonneg (z - u)) hn_pos.le)
      habs_int hpow_int
    exact (Real.rpow_le_rpow (abs_nonneg _) hnorm_le hp0.le).trans hjensen
  have hZ_pow_int : ∀ k, Integrable (fun z ↦ |(z - ∫ u, u ∂(P k)) / (n : ℝ)| ^ p) (P k) := by
    intro k
    have hH := integrable_replacementEnvelope_rpow n hp0 (hb k) (hM k)
    have hZ_meas : Measurable (fun z : ℝ ↦ |(z - ∫ u, u ∂(P k)) / (n : ℝ)| ^ p) :=
      ((continuous_abs.measurable.comp
        ((measurable_id.sub measurable_const).div_const (n : ℝ))).pow_const p)
    refine hH.integral_prod_left.mono' hZ_meas.aestronglyMeasurable ?_
    filter_upwards [hZ_pow_ae k] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    exact hz
  refine ⟨hid_int, hZ_pow_int, ?_⟩
  calc ∑ k : Fin n, ∫ z, |(z - ∫ u, u ∂(P k)) / (n : ℝ)| ^ p ∂(P k)
      ≤ ∑ k : Fin n, ∫ q : ℝ × ℝ, (|q.1 - q.2| / (n : ℝ)) ^ p ∂((P k).prod (P k)) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hH := integrable_replacementEnvelope_rpow n hp0 (hb k) (hM k)
        rw [integral_prod _ hH]
        exact integral_mono_ae (hZ_pow_int k) hH.integral_prod_left (hZ_pow_ae k)
    _ ≤ 2 * ((∑ k : Fin n, ∫ z, (b k - z) ^ p ∂(P k)) / (n : ℝ) ^ p) :=
        (sum_integral_replacementEnvelope_rpow_le P hp0 hb hM).1

/-- **Unconditional two-sided polynomial tail bound for `sampleMean`**: for `[NeZero n]`,
`1 < p ≤ 2`, independent coordinates `P : Fin n → Measure ℝ` with `z ≤ b k` a.e. and integrable
`(b k - z) ^ p`, every `z > 0`, and every `Q ≥ 1`,
`((Measure.pi P) {x | z < |sampleMean x - ∫ sampleMean|}).toReal ≤
 polyTailTerm p ((∑ k, ∫ (b k - u) ^ p d(P k)) / n) n z Q`. -/
theorem probReal_abs_sampleMean_sub_integral_gt_le {n : ℕ} [NeZero n]
    (P : Fin n → Measure ℝ) [∀ k, IsProbabilityMeasure (P k)]
    {b : Fin n → ℝ} {p z Q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hb : ∀ k, ∀ᵐ u ∂(P k), u ≤ b k)
    (hM : ∀ k, Integrable (fun u ↦ (b k - u) ^ p) (P k))
    (hz : 0 < z) (hQ : 1 ≤ Q) :
    ((Measure.pi P)
        {x : Fin n → ℝ |
          z < |sampleMean x - ∫ y, sampleMean y ∂(Measure.pi P)|}).toReal ≤
      polyTailTerm p ((∑ k : Fin n, ∫ u, (b k - u) ^ p ∂(P k)) / (n : ℝ)) n z Q := by
  let μ := Measure.pi P
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
  obtain ⟨hid_int, hZ_pow_int, hZ_sum_le⟩ :=
    integrable_id_and_centered_moment_le P hp1 hb hM
  let g : Fin n → ℝ → ℝ := fun k u ↦ (u - ∫ v, v ∂(P k)) / (n : ℝ)
  have hg_meas : ∀ k, Measurable (g k) := fun k ↦
    (measurable_id.sub measurable_const).div_const (n : ℝ)
  have hg_int : ∀ k, Integrable (g k) (P k) := fun k ↦
    ((hid_int k).sub (integrable_const _)).div_const (n : ℝ)
  have hg_mean : ∀ k, ∫ u, g k u ∂(P k) = 0 := fun k ↦ by
    dsimp only [g]
    rw [integral_div, integral_sub (hid_int k) (integrable_const _), integral_const,
      probReal_univ, smul_eq_mul, one_mul, sub_self, zero_div]
  have hmean_eq : ∫ y : Fin n → ℝ, sampleMean y ∂μ =
      (∑ k : Fin n, ∫ u, u ∂(P k)) / (n : ℝ) := by
    simp_rw [sampleMean_apply, Fintype.card_fin]
    rw [integral_div, integral_finsetSum _ fun k _ ↦ integrable_comp_eval (μ := P) (hid_int k)]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact integral_eval (μ := P) (i := k)
  have hcentered_eq : ∀ x : Fin n → ℝ,
      sampleMean x - ∫ y, sampleMean y ∂μ = ∑ k : Fin n, g k (x k) := fun x ↦ by
    rw [sampleMean_apply, Fintype.card_fin, hmean_eq, ← sub_div, ← Finset.sum_sub_distrib,
      Finset.sum_div]
  let S_M : ℝ := ∑ k : Fin n, ∫ u, (b k - u) ^ p ∂(P k)
  have hS_M_nn : 0 ≤ S_M := Finset.sum_nonneg fun k _ ↦
    integral_nonneg_of_ae ((hb k).mono fun u hu ↦
      Real.rpow_nonneg (sub_nonneg.2 hu) p)
  let V : ℝ := S_M / (n : ℝ) ^ p
  have hW_nn : 0 ≤ 2 * V :=
    mul_nonneg zero_le_two (div_nonneg hS_M_nn (Real.rpow_pos_of_pos hn_pos p).le)
  have hmain := two_sided_sum_tail_le_of_moment_bound P hg_meas hg_int hg_mean hp1 hp2
    hZ_pow_int hW_nn hZ_sum_le hz hQ
  simp_rw [← hcentered_eq] at hmain
  refine hmain.trans_eq ?_
  rw [polyTailTerm_def]
  have hratio_eq : (S_M / (n : ℝ)) / (z ^ p * (n : ℝ) ^ (p - 1)) = V / z ^ p := by
    dsimp only [V]
    have hnp : (n : ℝ) * (n : ℝ) ^ (p - 1) = (n : ℝ) ^ p := by
      rw [mul_comm, ← Real.rpow_add_one hn_pos.ne']; ring_nf
    calc (S_M / (n : ℝ)) / (z ^ p * (n : ℝ) ^ (p - 1))
        = S_M / (z ^ p * ((n : ℝ) * (n : ℝ) ^ (p - 1))) := by ring
      _ = S_M / (z ^ p * (n : ℝ) ^ p) := by rw [hnp]
      _ = (S_M / (n : ℝ) ^ p) / z ^ p := by ring
  rw [hratio_eq]
  have h1 : (4 * Q) ^ p * (2 * V / z ^ p) = 2 * (4 * Q) ^ p * (V / z ^ p) := by ring
  have h2 : Real.exp 1 * 4 ^ p * Q ^ (p - 1) * (2 * V / z ^ p) =
      2 * Real.exp 1 * 4 ^ p * Q ^ (p - 1) * (V / z ^ p) := by ring
  rw [h1, h2]

/-- **Continuity-from-below transfer from two-sided strict deviations to one-sided non-strict
deviations**: if `(μ {ω | z < |g ω|}).toReal ≤ B z` for every `z ∈ Ioo 0 t` (`t > 0`) and
`B z → L` as `z → t⁻`, then `(μ {ω | t ≤ g ω}).toReal ≤ min 1 L`. -/
theorem probReal_ge_le_min_of_forall_Ioo_abs_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Ω → ℝ} {B : ℝ → ℝ} {t L : ℝ}
    (ht : 0 < t)
    (hB : ∀ z ∈ Ioo (0 : ℝ) t, (μ {ω | z < |g ω|}).toReal ≤ B z)
    (htend : Tendsto B (𝓝[<] t) (𝓝 L)) :
    (μ {ω | t ≤ g ω}).toReal ≤ min 1 L := by
  refine le_min (toReal_measure_le_one μ _) ?_
  have hle_ev : ∀ᶠ z in 𝓝[<] t, (μ {ω | t ≤ g ω}).toReal ≤ B z := by
    filter_upwards [Ioo_mem_nhdsLT ht] with z hz
    have hsub : {ω : Ω | t ≤ g ω} ⊆ {ω : Ω | z < |g ω|} := fun ω hω ↦
      lt_of_lt_of_le hz.2 (le_trans hω (le_abs_self (g ω)))
    exact (toReal_measure_mono hsub).trans (hB z hz)
  exact ge_of_tendsto htend hle_ev

private lemma continuousAt_polyTailTerm_threshold {p Mbar : ℝ} {n : ℕ} [NeZero n] {t Q : ℝ}
    (ht : 0 < t) (hQ : 1 ≤ Q) :
    ContinuousAt (fun z ↦ polyTailTerm p Mbar n z Q) t := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
  have hden_ne : t ^ p * (n : ℝ) ^ (p - 1) ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos ht p).ne' (Real.rpow_pos_of_pos hn_pos (p - 1)).ne'
  have hc : ContinuousAt (fun z : ℝ ↦ Mbar / (z ^ p * (n : ℝ) ^ (p - 1))) t :=
    continuousAt_const.div
      ((continuousAt_id.rpow continuousAt_const (Or.inl ht.ne')).mul continuousAt_const) hden_ne
  have hQ0 : 0 ≤ Q := le_trans zero_le_one hQ
  have h1 : ContinuousAt (fun z ↦ 2 * (4 * Q) ^ p * (Mbar / (z ^ p * (n : ℝ) ^ (p - 1)))) t :=
    continuousAt_const.mul hc
  have h2 : ContinuousAt (fun z ↦
      2 * (2 * Real.exp 1 * 4 ^ p * Q ^ (p - 1) *
        (Mbar / (z ^ p * (n : ℝ) ^ (p - 1)))) ^ Q) t :=
    continuousAt_const.mul
      ((Real.continuous_rpow_const hQ0).continuousAt.comp (continuousAt_const.mul hc))
  exact ContinuousAt.add h1 h2

/-- **Unconditional one-sided polynomial tail bound at fixed `Q ≥ 1`**: letting `z ↑ t` in the
two-sided polynomial tail bound yields
`((Measure.pi P) {x | t ≤ sampleMean x - ∫ sampleMean}).toReal ≤ min 1 (polyTailTerm ... t Q)`. -/
theorem probReal_sampleMean_sub_integral_ge_le_min_polyTailTerm {n : ℕ} [NeZero n]
    (P : Fin n → Measure ℝ) [∀ k, IsProbabilityMeasure (P k)]
    {b : Fin n → ℝ} {p t Q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hb : ∀ k, ∀ᵐ u ∂(P k), u ≤ b k)
    (hM : ∀ k, Integrable (fun u ↦ (b k - u) ^ p) (P k))
    (ht : 0 < t) (hQ : 1 ≤ Q) :
    ((Measure.pi P)
        {x : Fin n → ℝ |
          t ≤ sampleMean x - ∫ y, sampleMean y ∂(Measure.pi P)}).toReal ≤
      min 1 (polyTailTerm p ((∑ k : Fin n, ∫ u, (b k - u) ^ p ∂(P k)) / (n : ℝ)) n t Q) := by
  refine probReal_ge_le_min_of_forall_Ioo_abs_gt_le ht
    (fun z hz ↦ probReal_abs_sampleMean_sub_integral_gt_le P hp1 hp2 hb hM hz.1 hQ) ?_
  exact (continuousAt_polyTailTerm_threshold ht hQ).tendsto.mono_left nhdsWithin_le_nhds

/-- Continuity of `Q ↦ polyTailTerm p Mbar n t Q` on `[1, ∞)` when `Mbar > 0` and `t > 0`. -/
theorem continuousOn_polyTailTerm {p Mbar : ℝ} {n : ℕ} [NeZero n] {t : ℝ}
    (hMbar : 0 < Mbar) (ht : 0 < t) :
    ContinuousOn (polyTailTerm p Mbar n t) (Ici (1 : ℝ)) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
  let c : ℝ := Mbar / (t ^ p * (n : ℝ) ^ (p - 1))
  have hc_pos : 0 < c := div_pos hMbar
    (mul_pos (Real.rpow_pos_of_pos ht p) (Real.rpow_pos_of_pos hn_pos (p - 1)))
  let B : ℝ → ℝ := fun Q ↦ 2 * Real.exp 1 * 4 ^ p * Q ^ (p - 1) * c
  have hB_pos : ∀ Q ∈ Ici (1 : ℝ), 0 < B Q := fun Q hQ ↦ by
    have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
    exact mul_pos (mul_pos (mul_pos (mul_pos zero_lt_two (Real.exp_pos 1))
      (Real.rpow_pos_of_pos (by norm_num) p)) (Real.rpow_pos_of_pos hQ_pos (p - 1))) hc_pos
  have heq : EqOn (polyTailTerm p Mbar n t)
      (fun Q ↦ 2 * c * (4 * Q) ^ p + 2 * Real.exp (Q * Real.log (B Q))) (Ici (1 : ℝ)) :=
    fun Q hQ ↦ by
      change polyTailTerm p Mbar n t Q = 2 * c * (4 * Q) ^ p + 2 * Real.exp (Q * Real.log (B Q))
      rw [polyTailTerm_def]
      change 2 * (4 * Q) ^ p * c + 2 * B Q ^ Q =
        2 * c * (4 * Q) ^ p + 2 * Real.exp (Q * Real.log (B Q))
      rw [Real.rpow_def_of_pos (hB_pos Q hQ), mul_comm Q (Real.log _)]
      ring
  refine ContinuousOn.congr ?_ heq
  have hB_cont : ContinuousOn B (Ici (1 : ℝ)) :=
    ((ContinuousOn.rpow_const continuousOn_id fun Q hQ ↦
        Or.inl (lt_of_lt_of_le zero_lt_one hQ).ne').const_mul
      (2 * Real.exp 1 * 4 ^ p)).mul continuousOn_const
  have hterm1 : ContinuousOn (fun Q : ℝ ↦ 2 * c * (4 * Q) ^ p) (Ici (1 : ℝ)) :=
    continuousOn_const.mul
      (ContinuousOn.rpow_const (continuousOn_const.mul continuousOn_id) fun Q hQ ↦
        Or.inl (by dsimp; linarith [mem_Ici.1 hQ]))
  have hterm2 : ContinuousOn (fun Q : ℝ ↦ 2 * Real.exp (Q * Real.log (B Q))) (Ici (1 : ℝ)) :=
    continuousOn_const.mul (Real.continuous_exp.comp_continuousOn (continuousOn_id.mul
      (ContinuousOn.log hB_cont fun Q hQ ↦ (hB_pos Q hQ).ne')))
  exact hterm1.add hterm2

/-- Coercivity of `Q ↦ polyTailTerm p Mbar n t Q` as `Q → ∞` when `1 < p`, `Mbar > 0`, and
`t > 0`. -/
theorem tendsto_polyTailTerm_atTop {p Mbar : ℝ} {n : ℕ} [NeZero n] {t : ℝ}
    (hp1 : 1 < p) (hMbar : 0 < Mbar) (ht : 0 < t) :
    Tendsto (polyTailTerm p Mbar n t) atTop atTop := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
  let c : ℝ := Mbar / (t ^ p * (n : ℝ) ^ (p - 1))
  have hc_pos : 0 < c := div_pos hMbar
    (mul_pos (Real.rpow_pos_of_pos ht p) (Real.rpow_pos_of_pos hn_pos (p - 1)))
  have hlin : Tendsto (fun Q : ℝ ↦ (8 * c) * Q) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Q hQ
  have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have h4Q_ge1 : 1 ≤ 4 * Q := by linarith
  have hpow : 4 * Q ≤ (4 * Q) ^ p := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h4Q_ge1 hp1.le
  have hterm2_nn : 0 ≤ 2 * (2 * Real.exp 1 * 4 ^ p * Q ^ (p - 1) * c) ^ Q := by
    refine mul_nonneg zero_le_two (Real.rpow_nonneg ?_ Q)
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.exp_pos 1).le)
      (Real.rpow_nonneg (by norm_num) p)) (Real.rpow_nonneg hQ_pos.le (p - 1))) hc_pos.le
  rw [polyTailTerm_def]
  change 8 * c * Q ≤ 2 * (4 * Q) ^ p * c + 2 * (2 * Real.exp 1 * 4 ^ p * Q ^ (p - 1) * c) ^ Q
  nlinarith

/-- **Attainment of the minimum over `Q ∈ [1, ∞)`**: when `1 < p`, `Mbar > 0`, and `t > 0`,
`polyTailTerm p Mbar n t` attains its minimum on `Ici (1 : ℝ)`, and `⨅ Q : Ici 1, ...` is the
least element of `polyTailTerm p Mbar n t '' Ici 1`. -/
theorem isLeast_image_Ici_polyTailTerm {p Mbar : ℝ} {n : ℕ} [NeZero n] {t : ℝ}
    (hp1 : 1 < p) (hMbar : 0 < Mbar) (ht : 0 < t) :
    (∃ Q₀ ∈ Ici (1 : ℝ), IsMinOn (polyTailTerm p Mbar n t) (Ici (1 : ℝ)) Q₀) ∧
      IsLeast (polyTailTerm p Mbar n t '' Ici (1 : ℝ))
        (⨅ Q : Ici (1 : ℝ), polyTailTerm p Mbar n t Q.1) := by
  let f : ℝ → ℝ := polyTailTerm p Mbar n t
  have hcont := continuousOn_polyTailTerm (p := p) (n := n) hMbar ht
  have hcoerc := tendsto_polyTailTerm_atTop (n := n) hp1 hMbar ht
  obtain ⟨R, hR⟩ := (hcoerc.eventually (eventually_ge_atTop (f 1))).exists_forall_of_atTop
  let M : ℝ := max 1 R
  have h1M : (1 : ℝ) ≤ M := le_max_left 1 R
  obtain ⟨Q₀, hQ₀_mem, hQ₀_min_Icc⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 h1M) (hcont.mono Icc_subset_Ici_self)
  have hQ₀_Ici : Q₀ ∈ Ici (1 : ℝ) := hQ₀_mem.1
  have hQ₀_min : IsMinOn f (Ici (1 : ℝ)) Q₀ := by
    intro Q hQ
    rcases le_or_gt Q M with hQM | hQM
    · exact hQ₀_min_Icc ⟨hQ, hQM⟩
    · have h1_mem : (1 : ℝ) ∈ Icc 1 M := ⟨le_rfl, h1M⟩
      exact (hQ₀_min_Icc h1_mem).trans (hR Q ((le_max_right 1 R).trans hQM.le))
  refine ⟨⟨Q₀, hQ₀_Ici, hQ₀_min⟩, ?_⟩
  have hbdd : BddBelow (range fun Q : Ici (1 : ℝ) ↦ f Q.1) :=
    ⟨f Q₀, by rintro _ ⟨Q, rfl⟩; exact hQ₀_min Q.2⟩
  have : Nonempty (Ici (1 : ℝ)) := ⟨⟨1, le_rfl⟩⟩
  have hinf_eq : (⨅ Q : Ici (1 : ℝ), f Q.1) = f Q₀ :=
    le_antisymm (ciInf_le hbdd ⟨Q₀, hQ₀_Ici⟩) (le_ciInf fun Q ↦ hQ₀_min Q.2)
  rw [hinf_eq]
  exact ⟨⟨Q₀, hQ₀_Ici, rfl⟩, by rintro _ ⟨Q, hQ, rfl⟩; exact hQ₀_min hQ⟩

/-- **Optimized one-sided polynomial tail bound over `Q ≥ 1`**: for `[NeZero n]`, `1 < p ≤ 2`,
independent coordinates `P : Fin n → Measure ℝ` with `u ≤ b k` a.e. and integrable `(b k - u) ^ p`,
and every `t > 0`,
`((Measure.pi P) {x | t ≤ sampleMean x - ∫ sampleMean}).toReal ≤
 min 1 (⨅ Q : Ici (1 : ℝ), polyTailTerm p M̄_n n t Q.1)`. -/
theorem probReal_sampleMean_sub_integral_ge_le_min_iInf_polyTailTerm {n : ℕ} [NeZero n]
    (P : Fin n → Measure ℝ) [∀ k, IsProbabilityMeasure (P k)]
    {b : Fin n → ℝ} {p t : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hb : ∀ k, ∀ᵐ u ∂(P k), u ≤ b k)
    (hM : ∀ k, Integrable (fun u ↦ (b k - u) ^ p) (P k))
    (ht : 0 < t) :
    ((Measure.pi P)
        {x : Fin n → ℝ |
          t ≤ sampleMean x - ∫ y, sampleMean y ∂(Measure.pi P)}).toReal ≤
      min 1
        (⨅ Q : Ici (1 : ℝ),
          polyTailTerm p ((∑ k : Fin n, ∫ u, (b k - u) ^ p ∂(P k)) / (n : ℝ)) n t Q.1) := by
  let Mbar : ℝ := (∑ k : Fin n, ∫ u, (b k - u) ^ p ∂(P k)) / (n : ℝ)
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
  have hMbar_nn : 0 ≤ Mbar := div_nonneg
    (Finset.sum_nonneg fun k _ ↦ integral_nonneg_of_ae
      ((hb k).mono fun u hu ↦ Real.rpow_nonneg (sub_nonneg.2 hu) p))
    hn_pos.le
  have hbdd : BddBelow (range fun Q : Ici (1 : ℝ) ↦ polyTailTerm p Mbar n t Q.1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨Q, rfl⟩
    have hQ1 : (1 : ℝ) ≤ Q.1 := Q.2
    have hQ_pos : 0 < Q.1 := lt_of_lt_of_le zero_lt_one hQ1
    have hc_nn : 0 ≤ Mbar / (t ^ p * (n : ℝ) ^ (p - 1)) := div_nonneg hMbar_nn
      (mul_pos (Real.rpow_pos_of_pos ht p) (Real.rpow_pos_of_pos hn_pos (p - 1))).le
    dsimp only
    rw [polyTailTerm_def]
    refine add_nonneg
      (mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (by linarith) p)) hc_nn)
      (mul_nonneg zero_le_two (Real.rpow_nonneg ?_ Q.1))
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.exp_pos 1).le)
      (Real.rpow_nonneg (by norm_num) p)) (Real.rpow_nonneg hQ_pos.le (p - 1))) hc_nn
  have : Nonempty (Ici (1 : ℝ)) := ⟨⟨1, le_rfl⟩⟩
  exact le_min (toReal_measure_le_one (Measure.pi P) _) (le_ciInf fun Q ↦
    (le_min_iff.1
      (probReal_sampleMean_sub_integral_ge_le_min_polyTailTerm P hp1 hp2 hb hM ht Q.2)).2)

end PolynomialTailBound

/-! ### Strict Dominance of the Exponential Bound over the Optimized Polynomial Bound -/

section StrictExponentialDominance

/-- Scaled one-sided exponential tail bound `exp (-(p - 1) / p * r ^ (1 / (p - 1)))` in terms of
the dimensionless signal-to-moment ratio `r = t ^ p / V_n`. -/
noncomputable def expScaledBound (p r : ℝ) : ℝ :=
  Real.exp (-(p - 1) / p * r ^ (1 / (p - 1)))

/-- Unfolding lemma for `expScaledBound`. -/
theorem expScaledBound_def (p r : ℝ) :
    expScaledBound p r = Real.exp (-(p - 1) / p * r ^ (1 / (p - 1))) := by
  rfl

/-- Pointwise evaluation of `expScaledBound`. -/
@[simp]
theorem expScaledBound_apply (p r : ℝ) :
    expScaledBound p r = Real.exp (-(p - 1) / p * r ^ (1 / (p - 1))) := by
  rfl

/-- Pointwise upper bound `r * expScaledBound p r ≤ (p / e) ^ (p - 1)` for `1 < p` and `r > 0`. -/
theorem r_mul_expScaledBound_le {p r : ℝ} (hp1 : 1 < p) (hr : 0 < r) :
    r * expScaledBound p r ≤ (p / Real.exp 1) ^ (p - 1) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hp_sub : 0 < p - 1 := sub_pos.2 hp1
  let u : ℝ := r ^ (1 / (p - 1)) / p
  have hu_pos : 0 < u := div_pos (Real.rpow_pos_of_pos hr _) hp0
  have hr_eq : r = (p * u) ^ (p - 1) := by
    have hpu : p * u = r ^ (1 / (p - 1)) := mul_div_cancel₀ _ hp0.ne'
    rw [hpu, ← Real.rpow_mul hr.le, one_div_mul_cancel hp_sub.ne', Real.rpow_one]
  have hexp_eq : expScaledBound p r = (Real.exp (-u)) ^ (p - 1) := by
    rw [expScaledBound_def, ← Real.exp_mul]
    congr 1; dsimp only [u]; ring
  have hue : u * Real.exp (-u) ≤ (Real.exp 1)⁻¹ := by
    have hu_le : u ≤ Real.exp (u - 1) := by linarith [add_one_le_exp (u - 1)]
    have hmul := mul_le_mul_of_nonneg_right hu_le (Real.exp_pos (-u)).le
    have hsum : Real.exp (u - 1) * Real.exp (-u) = (Real.exp 1)⁻¹ := by
      rw [← Real.exp_add, ← Real.exp_neg]; congr 1; ring
    rwa [hsum] at hmul
  calc r * expScaledBound p r
      = (p * u) ^ (p - 1) * (Real.exp (-u)) ^ (p - 1) := by
          rw [hexp_eq]; conv_lhs => rw [hr_eq]
    _ = (p * (u * Real.exp (-u))) ^ (p - 1) := by
        rw [← Real.mul_rpow (mul_pos hp0 hu_pos).le (Real.exp_pos _).le, mul_assoc]
    _ ≤ (p / Real.exp 1) ^ (p - 1) := by
        refine Real.rpow_le_rpow (by positivity) ?_ hp_sub.le
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hue hp0.le

/-- Exact attainment of `(p / e) ^ (p - 1)` at `r = p ^ (p - 1)`. -/
theorem mul_expScaledBound_self_eq {p : ℝ} (hp1 : 1 < p) :
    p ^ (p - 1) * expScaledBound p (p ^ (p - 1)) = (p / Real.exp 1) ^ (p - 1) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hp_sub : 0 < p - 1 := sub_pos.2 hp1
  rw [expScaledBound_def, ← Real.rpow_mul hp0.le, mul_one_div_cancel hp_sub.ne', Real.rpow_one]
  have harg : -(p - 1) / p * p = (-1 : ℝ) * (p - 1) := by field_simp
  rw [harg, Real.exp_mul, ← Real.mul_rpow hp0.le (Real.exp_pos (-1)).le, Real.exp_neg,
    div_eq_mul_inv]

/-- **Exact supremum of `r * expScaledBound p r` on `(0, ∞)` and strict bound `< 1`**: for
`1 < p ≤ 2`, `⨆ r : Ioi (0 : ℝ), r.1 * expScaledBound p r.1 = (p / e) ^ (p - 1) < 1`. -/
theorem iSup_mul_expScaledBound_eq_and_lt_one {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    (⨆ r : Ioi (0 : ℝ), r.1 * expScaledBound p r.1) = (p / Real.exp 1) ^ (p - 1) ∧
      (p / Real.exp 1) ^ (p - 1) < 1 := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hp_sub : 0 < p - 1 := sub_pos.2 hp1
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, zero_lt_one⟩⟩
  have hbdd : BddAbove (range fun r : Ioi (0 : ℝ) ↦ r.1 * expScaledBound p r.1) :=
    ⟨(p / Real.exp 1) ^ (p - 1), by rintro _ ⟨r, rfl⟩; exact r_mul_expScaledBound_le hp1 r.2⟩
  let r₀ : Ioi (0 : ℝ) := ⟨p ^ (p - 1), Real.rpow_pos_of_pos hp0 (p - 1)⟩
  have hsup_eq : (⨆ r : Ioi (0 : ℝ), r.1 * expScaledBound p r.1) = (p / Real.exp 1) ^ (p - 1) :=
    le_antisymm (ciSup_le fun r ↦ r_mul_expScaledBound_le hp1 r.2)
      ((mul_expScaledBound_self_eq hp1).symm.trans_le (le_ciSup hbdd r₀))
  have hlt1 : (p / Real.exp 1) ^ (p - 1) < 1 := by
    have he_gt2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hdiv_lt1 : p / Real.exp 1 < 1 := (div_lt_one (Real.exp_pos 1)).2 (by linarith)
    exact Real.rpow_lt_one (div_pos hp0 (Real.exp_pos 1)).le hdiv_lt1 hp_sub
  exact ⟨hsup_eq, hlt1⟩

/-- Pointwise strict bound `expScaledBound p r < min 1 (1 / r)` for `1 < p ≤ 2` and `r > 0`. -/
theorem expScaledBound_lt_min_one_inv {p r : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hr : 0 < r) :
    expScaledBound p r < min 1 (1 / r) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hp_sub : 0 < p - 1 := sub_pos.2 hp1
  refine lt_min ?_ ?_
  · rw [expScaledBound_def, Real.exp_lt_one_iff]
    have hneg : -(p - 1) / p < 0 := by
      rw [neg_div, neg_lt_zero]; exact div_pos hp_sub hp0
    exact mul_neg_of_neg_of_pos hneg (Real.rpow_pos_of_pos hr _)
  · have hprod_lt1 : r * expScaledBound p r < 1 :=
      (r_mul_expScaledBound_le hp1 hr).trans_lt (iSup_mul_expScaledBound_eq_and_lt_one hp1 hp2).2
    rwa [lt_div_iff₀' hr]

/-- **Strict dominance of the one-sided exponential concentration bound over the optimized
polynomial bound**: for `[NeZero n]`, `1 < p ≤ 2`, `Mbar > 0`, and every threshold `t > 0`,
`exp (-(p - 1) / p * (n * t ^ (p / (p - 1)) / Mbar ^ (1 / (p - 1)))) <
 min 1 (⨅ Q : Ici (1 : ℝ), polyTailTerm p Mbar n t Q.1)`. -/
theorem exp_mean_bound_lt_min_iInf_polyTailTerm {n : ℕ} [NeZero n] {p Mbar t : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hMbar : 0 < Mbar) (ht : 0 < t) :
    Real.exp (-(p - 1) / p * ((n : ℝ) * t ^ (p / (p - 1)) / Mbar ^ (1 / (p - 1)))) <
      min 1 (⨅ Q : Ici (1 : ℝ), polyTailTerm p Mbar n t Q.1) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hp_sub : 0 < p - 1 := sub_pos.2 hp1
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
  let r : ℝ := t ^ p * (n : ℝ) ^ (p - 1) / Mbar
  have hr_pos : 0 < r := div_pos
    (mul_pos (Real.rpow_pos_of_pos ht p) (Real.rpow_pos_of_pos hn_pos (p - 1))) hMbar
  have hlhs_eq : Real.exp (-(p - 1) / p * ((n : ℝ) * t ^ (p / (p - 1)) / Mbar ^ (1 / (p - 1)))) =
      expScaledBound p r := by
    rw [expScaledBound_def]
    congr 2
    dsimp only [r]
    rw [Real.div_rpow
      (mul_pos (Real.rpow_pos_of_pos ht p) (Real.rpow_pos_of_pos hn_pos (p - 1))).le hMbar.le,
      Real.mul_rpow (Real.rpow_pos_of_pos ht p).le (Real.rpow_pos_of_pos hn_pos (p - 1)).le,
      ← Real.rpow_mul ht.le, ← Real.rpow_mul hn_pos.le, mul_one_div_cancel hp_sub.ne',
      Real.rpow_one, mul_one_div, mul_comm (t ^ (p / (p - 1))) (n : ℝ)]
  rw [hlhs_eq]
  refine (expScaledBound_lt_min_one_inv hp1 hp2 hr_pos).trans_le (min_le_min_left 1 ?_)
  have : Nonempty (Ici (1 : ℝ)) := ⟨⟨1, le_rfl⟩⟩
  refine le_ciInf fun Q ↦ ?_
  have hQ1 : (1 : ℝ) ≤ Q.1 := Q.2
  have hQ_pos : 0 < Q.1 := lt_of_lt_of_le zero_lt_one hQ1
  have h4Q_ge1 : (1 : ℝ) ≤ 4 * Q.1 := by linarith
  have hpow_ge1 : (1 : ℝ) ≤ (4 * Q.1) ^ p := Real.one_le_rpow h4Q_ge1 hp0.le
  have hc_eq : Mbar / (t ^ p * (n : ℝ) ^ (p - 1)) = 1 / r := by dsimp only [r]; rw [one_div_div]
  have hterm2_nn : 0 ≤ 2 * (2 * Real.exp 1 * 4 ^ p * Q.1 ^ (p - 1) * (1 / r)) ^ Q.1 := by
    refine mul_nonneg zero_le_two (Real.rpow_nonneg ?_ Q.1)
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.exp_pos 1).le)
      (Real.rpow_nonneg (by norm_num) p)) (Real.rpow_nonneg hQ_pos.le (p - 1)))
      (one_div_pos.2 hr_pos).le
  rw [polyTailTerm_def, hc_eq]
  have h1 : 1 / r ≤ 2 * (4 * Q.1) ^ p * (1 / r) := by
    have : (1 : ℝ) ≤ 2 * (4 * Q.1) ^ p := by linarith
    simpa only [one_mul] using mul_le_mul_of_nonneg_right this (one_div_pos.2 hr_pos).le
  linarith

end StrictExponentialDominance

end Papers.arxiv_2610_21103
