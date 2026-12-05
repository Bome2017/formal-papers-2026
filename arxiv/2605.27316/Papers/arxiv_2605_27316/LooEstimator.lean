module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kukyoung Jang, Taehyun Cho, Junrui Zhang,
   Ping Xu, Kyungjae Lee, "Probabilistic Smoothing with Ratio-Monotone Transforms for Global
   Optimization", arXiv:2605.27316 (v1), https://arxiv.org/abs/2605.27316. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_27316.BatchKernel

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Leave-One-Out Gradient Estimator, Fourth Score Moments, and Unbiasedness

This module establishes pointwise bounds and joint measurability for the regularized leave-one-out
baseline (`looBaseline`) and estimator (`looScoreEstimator`), the fourth-moment score integrability
bound `fourthScoreMoment`, positivity of the score second moment `μ_V`, and unbiasedness of
`looScoreEstimator` (`\label{lem:loo-unbiased}`) for `arXiv:2605.27316v1`. All results are proved
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2605.27316».fourthScoreMoment`: fourth score moment `∫ p(z) s(z)^4 dz`.
- `Papers.«arxiv-2605.27316».looBaseline_nonneg`,
  `Papers.«arxiv-2605.27316».looBaseline_le`,
  `Papers.«arxiv-2605.27316».measurable_looBaseline`,
  `Papers.«arxiv-2605.27316».measurable_looScoreEstimator`: nonnegativity, upper bound, and
  joint measurability of the leave-one-out baseline and estimator.
- `Papers.«arxiv-2605.27316».integrable_norm_pow_four_scoreVec_prodKernelMeasure`: fourth-moment
  bound on `‖scoreVec‖` under `prodKernelMeasure`.
- `Papers.«arxiv-2605.27316».integral_looScoreEstimator`,
  `Papers.«arxiv-2605.27316».lem_loo_unbiased`: unbiasedness of `looScoreEstimator` under
  `batchMeasure` for `2 ≤ B` and `0 < lam` (`\label{lem:loo-unbiased}`).

## Source correspondence

- `arXiv:2605.27316v1`, Section 3 (`\label{eq:loo-baseline}`, `\label{eq:loo-est}`), Section 4
  (`\label{lem:loo-unbiased}`), and Appendix B.5 (`\label{app:loo-unbiased}`).
-/

public section

namespace Papers.arxiv_2605_27316

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators RealInnerProductSpace Topology

section LooPrelims

/-- Fourth score moment `M₄(p) = ∫ p(z) s(z)⁴ dz`. -/
noncomputable def fourthScoreMoment (p : ℝ → ℝ) : ℝ :=
  ∫ z : ℝ, p z * (kernelScore p z) ^ 4

lemma fourthScoreMoment_def (p : ℝ → ℝ) :
    fourthScoreMoment p = ∫ z : ℝ, p z * (kernelScore p z) ^ 4 := by rfl

lemma fourthScoreMoment_nonneg {p : ℝ → ℝ} (hnn : ∀ z : ℝ, 0 ≤ p z) :
    0 ≤ fourthScoreMoment p := by
  rw [fourthScoreMoment_def]
  exact integral_nonneg fun z ↦ mul_nonneg (hnn z) (by positivity)

private lemma sq_sum_fin_le_mul_sum_sq {n : ℕ} (a : Fin n → ℝ) :
    (∑ i : Fin n, a i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, a i ^ 2 := by
  have h0 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : ∑ i : Fin n, ∑ j : Fin n, 2 * a i * a j = 2 * (∑ k : Fin n, a k) ^ 2 := by
    calc ∑ i : Fin n, ∑ j : Fin n, 2 * a i * a j
        = ∑ i : Fin n, (2 * a i) * ∑ j : Fin n, a j :=
            Finset.sum_congr rfl fun i _ ↦ by
              simp_rw [mul_assoc]; rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = (∑ i : Fin n, 2 * a i) * ∑ j : Fin n, a j := (Finset.sum_mul ..).symm
      _ = 2 * (∑ k : Fin n, a k) ^ 2 := by rw [← Finset.mul_sum, sq, mul_assoc]
  have hid : ∑ i : Fin n, ∑ j : Fin n, (a i - a j) ^ 2 =
      2 * ((n : ℝ) * ∑ i : Fin n, a i ^ 2 - (∑ i : Fin n, a i) ^ 2) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h2, ← Finset.mul_sum]
    ring
  linarith

/-- Finite Cauchy-Schwarz inequality `‖∑ k, Y k‖² ≤ n * ∑ k, ‖Y k‖²` in an inner product
space. -/
lemma norm_sum_fin_sq_le_mul_sum_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (Y : Fin n → E) :
    ‖∑ k : Fin n, Y k‖ ^ 2 ≤ (n : ℝ) * ∑ k : Fin n, ‖Y k‖ ^ 2 := by
  have h0 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ‖Y i - Y j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hrew : ∀ i j : Fin n, ‖Y i - Y j‖ ^ 2 = ‖Y i‖ ^ 2 - 2 * ⟪Y i, Y j⟫ + ‖Y j‖ ^ 2 :=
    fun i j ↦ norm_sub_sq_real (Y i) (Y j)
  have hnorm : ‖∑ k : Fin n, Y k‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, ⟪Y i, Y j⟫ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
  have h2 : ∑ i : Fin n, ∑ j : Fin n, 2 * ⟪Y i, Y j⟫ = 2 * ‖∑ k : Fin n, Y k‖ ^ 2 := by
    rw [hnorm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  have hid : ∑ i : Fin n, ∑ j : Fin n, ‖Y i - Y j‖ ^ 2 =
      2 * ((n : ℝ) * ∑ k : Fin n, ‖Y k‖ ^ 2 - ‖∑ k : Fin n, Y k‖ ^ 2) := by
    simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h2, ← Finset.mul_sum]
    ring
  linarith

/-- Joint measurability of `(μ, x) ↦ scoreVec d p μ σ x` for a Fisher-regular kernel. -/
lemma measurable_scoreVec_pair {d : ℕ} {p : ℝ → ℝ} {I K : ℝ}
    (hreg : IsFisherRegularKernel p I K) (σ : Fin d → ℝ) :
    Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      scoreVec d p q.1 σ q.2) := by
  have hr := isFisherRegularKernel_iff.mp hreg
  rw [show (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      scoreVec d p q.1 σ q.2) = fun q ↦ WithLp.toLp 2 fun i : Fin d ↦
        -((σ i)⁻¹ * (deriv p ((q.2 i - q.1 i) / σ i) / p ((q.2 i - q.1 i) / σ i))) from by
    funext q; rw [scoreVec_def]; simp_rw [kernelScore_def]]
  refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i ↦ ?_)
  have hcoord : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (q.2 i - q.1 i) / σ i) :=
    ((((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp continuous_snd).sub
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
        continuous_fst)).div_const _).measurable
  exact (continuous_neg.measurable.comp ((continuous_const_mul (σ i)⁻¹).measurable.comp
    (((measurable_deriv p).div hr.1.continuous.measurable).comp hcoord)))

/-- Strict positivity of `∫ ‖scoreVec‖²` when `1 ≤ d` and `0 < σ i`. -/
lemma integral_norm_sq_scoreVec_pos {d : ℕ} (hd : 1 ≤ d) {p : ℝ → ℝ} {I K : ℝ}
    (hreg : IsFisherRegularKernel p I K) (μ : EuclideanSpace ℝ (Fin d))
    {σ : Fin d → ℝ} (hσ : ∀ i : Fin d, 0 < σ i) :
    0 < ∫ x, ‖scoreVec d p μ σ x‖ ^ 2 ∂(prodKernelMeasure d p μ σ) := by
  have hI := fisherInfo_pos_of_fisherRegular hreg
  rw [integral_norm_sq_scoreVec_eq hreg μ hσ]
  have i0 : Fin d := ⟨0, hd⟩
  exact mul_pos hI (lt_of_lt_of_le (sq_pos_of_pos (inv_pos.mpr (hσ i0)))
    (Finset.single_le_sum (f := fun i : Fin d ↦ (σ i)⁻¹ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i0)))

lemma looBaseline_nonneg {d B : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {θ : ℝ}
    {σ : Fin d → ℝ} {μ : EuclideanSpace ℝ (Fin d)} {lam : ℝ} (hlam : 0 ≤ lam)
    (hg : ∀ x ∈ S, 0 ≤ g θ (f x)) (X : Fin B → EuclideanSpace ℝ (Fin d)) (k : Fin B) :
    0 ≤ looBaseline d B S f p g θ σ μ lam X k := by
  rw [looBaseline_def]
  refine div_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (truncObj_nonneg hg (X j)) (sq_nonneg _)))
    (add_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)) hlam)

lemma looBaseline_le {d B : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {θ gMax : ℝ}
    {σ : Fin d → ℝ} {μ : EuclideanSpace ℝ (Fin d)} {lam : ℝ} (hlam : 0 < lam)
    (hgMax : 0 ≤ gMax) (hg : ∀ x ∈ S, g θ (f x) ≤ gMax)
    (X : Fin B → EuclideanSpace ℝ (Fin d)) (k : Fin B) :
    looBaseline d B S f p g θ σ μ lam X k ≤ gMax := by
  rw [looBaseline_def]
  have hden_pos : 0 < ((B - 1 : ℕ) : ℝ)⁻¹ *
      ∑ j ∈ Finset.univ.erase k, ‖scoreVec d p μ σ (X j)‖ ^ 2 + lam :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)) hlam
  rw [div_le_iff₀ hden_pos]
  have hsum : ∑ j ∈ Finset.univ.erase k,
      truncObj S f g θ (X j) * ‖scoreVec d p μ σ (X j)‖ ^ 2 ≤
      gMax * ∑ j ∈ Finset.univ.erase k, ‖scoreVec d p μ σ (X j)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (truncObj_le hgMax hg (X j)) (sq_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg (B - 1)))
  nlinarith [mul_nonneg hgMax hlam.le]

lemma measurable_looBaseline {d B : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ : ℝ}
    {σ : Fin d → ℝ} (lam : ℝ) (hS : IsCompact S) (hf : ContinuousOn f S)
    (hreg : IsFisherRegularKernel p I K) (hg_mono : Monotone (g θ)) (k : Fin B) :
    Measurable (fun q : EuclideanSpace ℝ (Fin d) × (Fin B → EuclideanSpace ℝ (Fin d)) ↦
      looBaseline d B S f p g θ σ q.1 lam q.2 k) := by
  have htr := measurable_truncObj hS hf hg_mono
  have hsc := measurable_scoreVec_pair hreg σ
  have hrew : (fun q : EuclideanSpace ℝ (Fin d) × (Fin B → EuclideanSpace ℝ (Fin d)) ↦
      looBaseline d B S f p g θ σ q.1 lam q.2 k) = fun q ↦
      (((B - 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase k,
        truncObj S f g θ (q.2 j) * ‖scoreVec d p q.1 σ (q.2 j)‖ ^ 2) /
      (((B - 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase k,
        ‖scoreVec d p q.1 σ (q.2 j)‖ ^ 2 + lam) :=
    funext fun q ↦ looBaseline_def ..
  rw [hrew]
  refine Measurable.div ?_ ?_
  · refine (continuous_const_mul _).measurable.comp (Finset.measurable_sum _ fun j _ ↦ ?_)
    have hxj : Measurable (fun q : EuclideanSpace ℝ (Fin d) ×
        (Fin B → EuclideanSpace ℝ (Fin d)) ↦ q.2 j) :=
      (measurable_pi_apply j).comp measurable_snd
    exact (htr.comp hxj).mul ((hsc.comp (measurable_fst.prodMk hxj)).norm.pow_const 2)
  · refine ((continuous_const_mul _).measurable.comp (Finset.measurable_sum _ fun j _ ↦ ?_)).add
        measurable_const
    have hxj : Measurable (fun q : EuclideanSpace ℝ (Fin d) ×
        (Fin B → EuclideanSpace ℝ (Fin d)) ↦ q.2 j) :=
      (measurable_pi_apply j).comp measurable_snd
    exact (hsc.comp (measurable_fst.prodMk hxj)).norm.pow_const 2

/-- Joint measurability of `(μ, X) ↦ looScoreEstimator ... μ lam X`. -/
lemma measurable_looScoreEstimator {d B : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ lam : ℝ}
    {σ : Fin d → ℝ} (hS : IsCompact S) (hf : ContinuousOn f S)
    (hreg : IsFisherRegularKernel p I K) (hg_mono : Monotone (g θ)) :
    Measurable (fun q : EuclideanSpace ℝ (Fin d) × (Fin B → EuclideanSpace ℝ (Fin d)) ↦
      looScoreEstimator d B S f p g θ σ q.1 lam q.2) := by
  have htr := measurable_truncObj hS hf hg_mono
  have hsc := measurable_scoreVec_pair hreg σ
  rw [show (fun q : EuclideanSpace ℝ (Fin d) × (Fin B → EuclideanSpace ℝ (Fin d)) ↦
      looScoreEstimator d B S f p g θ σ q.1 lam q.2) = fun q ↦ (B : ℝ)⁻¹ • ∑ k : Fin B,
      (truncObj S f g θ (q.2 k) - looBaseline d B S f p g θ σ q.1 lam q.2 k) •
        scoreVec d p q.1 σ (q.2 k) from funext fun q ↦ looScoreEstimator_def ..]
  refine (continuous_const_smul (B : ℝ)⁻¹).measurable.comp
    (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
  have hxk : Measurable (fun q : EuclideanSpace ℝ (Fin d) ×
      (Fin B → EuclideanSpace ℝ (Fin d)) ↦ q.2 k) :=
    (measurable_pi_apply k).comp measurable_snd
  exact ((htr.comp hxk).sub (measurable_looBaseline lam hS hf hreg hg_mono k)).smul
    (hsc.comp (measurable_fst.prodMk hxk))

end LooPrelims

section FourthMoments

/-- Integrability and bound on the fourth moment of `‖scoreVec‖` under `prodKernelMeasure`. -/
lemma integrable_norm_pow_four_scoreVec_prodKernelMeasure {d : ℕ} {p : ℝ → ℝ} {I K : ℝ}
    (hreg : IsFisherRegularKernel p I K)
    (hM4 : Integrable (fun z : ℝ ↦ p z * (kernelScore p z) ^ 4) volume)
    (μ : EuclideanSpace ℝ (Fin d)) {σ : Fin d → ℝ} (hσ : ∀ i : Fin d, 0 < σ i) :
    Integrable (fun x ↦ ‖scoreVec d p μ σ x‖ ^ 4) (prodKernelMeasure d p μ σ) ∧
      ∫ x, ‖scoreVec d p μ σ x‖ ^ 4 ∂(prodKernelMeasure d p μ σ) ≤
        (d : ℝ) * fourthScoreMoment p * ∑ i : Fin d, (σ i)⁻¹ ^ 4 := by
  have hr := isFisherRegularKernel_iff.mp hreg
  have hterm : ∀ i : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ prodKernel d p μ σ x *
        ((σ i)⁻¹ ^ 4 * (kernelScore p ((x i - μ i) / σ i)) ^ 4)) volume ∧
      ∫ x : EuclideanSpace ℝ (Fin d), prodKernel d p μ σ x *
        ((σ i)⁻¹ ^ 4 * (kernelScore p ((x i - μ i) / σ i)) ^ 4) =
        fourthScoreMoment p * (σ i)⁻¹ ^ 4 := fun i ↦ by
    have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦ prodKernel d p μ σ x *
        ((σ i)⁻¹ ^ 4 * (kernelScore p ((x i - μ i) / σ i)) ^ 4)) =
        fun x ↦ ((σ i)⁻¹ ^ 4 * ((σ i)⁻¹ *
          (p ((x i - μ i) / σ i) * (kernelScore p ((x i - μ i) / σ i)) ^ 4))) *
          ∏ k ∈ Finset.univ.erase i, (σ k)⁻¹ * p ((x k - μ k) / σ k) := by
      funext x
      rw [prodKernel_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      ring
    have hψ : Integrable (fun t : ℝ ↦ (σ i)⁻¹ ^ 4 * ((σ i)⁻¹ *
        (p ((t - μ i) / σ i) * (kernelScore p ((t - μ i) / σ i)) ^ 4))) volume :=
      ((integrable_affine_scale hM4 (μ i) (σ i) (hσ i)).const_mul (σ i)⁻¹).const_mul _
    have hrep := prod_replace_one hr.2.2.1 hr.2.2.2.1 hψ μ hσ i
    rw [hfun]
    refine ⟨hrep.1, ?_⟩
    rw [hrep.2, integral_const_mul,
      integral_affine_scale (φ := fun z ↦ p z * (kernelScore p z) ^ 4) (μ i) (σ i) (hσ i),
      fourthScoreMoment_def, mul_comm]
  have hdom_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (d : ℝ) * ∑ i : Fin d, prodKernel d p μ σ x *
        ((σ i)⁻¹ ^ 4 * (kernelScore p ((x i - μ i) / σ i)) ^ 4)) volume :=
    (integrable_finsetSum Finset.univ fun i _ ↦ (hterm i).1).const_mul (d : ℝ)
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖scoreVec d p μ σ x‖ ^ 4 * prodKernel d p μ σ x ≤
        (d : ℝ) * ∑ i : Fin d, prodKernel d p μ σ x *
          ((σ i)⁻¹ ^ 4 * (kernelScore p ((x i - μ i) / σ i)) ^ 4) := fun x ↦ by
    have hsq : ‖scoreVec d p μ σ x‖ ^ 4 ≤
        (d : ℝ) * ∑ i : Fin d, (σ i)⁻¹ ^ 4 * (kernelScore p ((x i - μ i) / σ i)) ^ 4 := by
      rw [show ‖scoreVec d p μ σ x‖ ^ 4 = (‖scoreVec d p μ σ x‖ ^ 2) ^ 2 by ring,
        norm_sq_scoreVec]
      refine (sq_sum_fin_le_mul_sum_sq _).trans_eq ?_
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    calc ‖scoreVec d p μ σ x‖ ^ 4 * prodKernel d p μ σ x
        ≤ ((d : ℝ) * ∑ i : Fin d, (σ i)⁻¹ ^ 4 * (kernelScore p ((x i - μ i) / σ i)) ^ 4) *
            prodKernel d p μ σ x :=
          mul_le_mul_of_nonneg_right hsq (prodKernel_nonneg hr.2.1 μ hσ x)
      _ = (d : ℝ) * ∑ i : Fin d, prodKernel d p μ σ x *
            ((σ i)⁻¹ ^ 4 * (kernelScore p ((x i - μ i) / σ i)) ^ 4) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hdens_int : Integrable (fun x ↦ ‖scoreVec d p μ σ x‖ ^ 4 * prodKernel d p μ σ x)
      volume := by
    refine hdom_int.mono'
      (((measurable_scoreVec hreg μ σ).norm.pow_const 4).mul
        (continuous_prodKernel hr.1.continuous μ σ).measurable).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (pow_nonneg (norm_nonneg _) 4) (prodKernel_nonneg hr.2.1 μ hσ x))]
    exact hpt x
  have hint_prod : Integrable (fun x ↦ ‖scoreVec d p μ σ x‖ ^ 4) (prodKernelMeasure d p μ σ) := by
    rw [prodKernelMeasure_def,
      integrable_withDensity_iff (f := fun x ↦ ENNReal.ofReal (prodKernel d p μ σ x))
        (ENNReal.measurable_ofReal.comp
          (continuous_prodKernel hr.1.continuous μ σ).measurable)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hdens_int.congr (ae_of_all _ fun x ↦ ?_)
    simp [ENNReal.toReal_ofReal (prodKernel_nonneg hr.2.1 μ hσ x), mul_comm]
  refine ⟨hint_prod, ?_⟩
  rw [integral_prodKernelMeasure_eq hr.1.continuous hr.2.1 μ hσ]
  calc ∫ x : EuclideanSpace ℝ (Fin d), prodKernel d p μ σ x • ‖scoreVec d p μ σ x‖ ^ 4
      = ∫ x, ‖scoreVec d p μ σ x‖ ^ 4 * prodKernel d p μ σ x := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [smul_eq_mul, mul_comm])
    _ ≤ ∫ x, (d : ℝ) * ∑ i : Fin d, prodKernel d p μ σ x *
            ((σ i)⁻¹ ^ 4 * (kernelScore p ((x i - μ i) / σ i)) ^ 4) :=
          integral_mono hdens_int hdom_int hpt
    _ = (d : ℝ) * ∑ i : Fin d, ∫ x, prodKernel d p μ σ x *
            ((σ i)⁻¹ ^ 4 * (kernelScore p ((x i - μ i) / σ i)) ^ 4) := by
          rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ (hterm i).1]
    _ = (d : ℝ) * fourthScoreMoment p * ∑ i : Fin d, (σ i)⁻¹ ^ 4 := by
          simp_rw [(hterm _).2, ← Finset.mul_sum]; ring

end FourthMoments

section LooUnbiased

/-- Leave-one-out baseline evaluated on the remaining `s` batch vectors `y : Fin s → ℝ^d`. -/
noncomputable def looBaselineRest (d s : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (θ : ℝ)
    (σ : Fin d → ℝ) (μ : EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (y : Fin s → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((s : ℝ)⁻¹ * ∑ m : Fin s, truncObj S f g θ (y m) * ‖scoreVec d p μ σ (y m)‖ ^ 2) /
    ((s : ℝ)⁻¹ * ∑ m : Fin s, ‖scoreVec d p μ σ (y m)‖ ^ 2 + lam)

lemma looBaselineRest_def (d s : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (θ : ℝ)
    (σ : Fin d → ℝ) (μ : EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (y : Fin s → EuclideanSpace ℝ (Fin d)) :
    looBaselineRest d s S f p g θ σ μ lam y =
      ((s : ℝ)⁻¹ * ∑ m : Fin s, truncObj S f g θ (y m) * ‖scoreVec d p μ σ (y m)‖ ^ 2) /
        ((s : ℝ)⁻¹ * ∑ m : Fin s, ‖scoreVec d p μ σ (y m)‖ ^ 2 + lam) := by rfl

private lemma sum_erase_insertNth {E : Type*} {s : ℕ} (k : Fin (s + 1)) (x : E)
    (y : Fin s → E) (φ : E → ℝ) :
    ∑ j ∈ Finset.univ.erase k, φ (k.insertNth (α := fun _ ↦ E) x y j) = ∑ m : Fin s, φ (y m) := by
  have h1 : φ (k.insertNth (α := fun _ ↦ E) x y k) +
        ∑ j ∈ Finset.univ.erase k, φ (k.insertNth (α := fun _ ↦ E) x y j) =
      ∑ j : Fin (s + 1), φ (k.insertNth (α := fun _ ↦ E) x y j) :=
    Finset.add_sum_erase Finset.univ (fun j ↦ φ (k.insertNth (α := fun _ ↦ E) x y j))
      (Finset.mem_univ k)
  have h2 : ∑ j : Fin (s + 1), φ (k.insertNth (α := fun _ ↦ E) x y j) =
      φ (k.insertNth (α := fun _ ↦ E) x y k) +
        ∑ m : Fin s, φ (k.insertNth (α := fun _ ↦ E) x y (k.succAbove m)) :=
    Fin.sum_univ_succAbove (fun j ↦ φ (k.insertNth (α := fun _ ↦ E) x y j)) k
  have h3 : ∑ m : Fin s, φ (k.insertNth (α := fun _ ↦ E) x y (k.succAbove m)) =
      ∑ m : Fin s, φ (y m) :=
    Finset.sum_congr rfl fun m _ ↦ by rw [Fin.insertNth_apply_succAbove]
  linarith

lemma looBaseline_insertNth {d s : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (θ : ℝ)
    (σ : Fin d → ℝ) (μ : EuclideanSpace ℝ (Fin d)) (lam : ℝ) (k : Fin (s + 1))
    (x : EuclideanSpace ℝ (Fin d)) (y : Fin s → EuclideanSpace ℝ (Fin d)) :
    looBaseline d (s + 1) S f p g θ σ μ lam
        (k.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) x y) k =
      looBaselineRest d s S f p g θ σ μ lam y := by
  rw [looBaseline_def, looBaselineRest_def, Nat.add_sub_cancel]
  rw [sum_erase_insertNth k x y (fun z ↦ truncObj S f g θ z * ‖scoreVec d p μ σ z‖ ^ 2),
    sum_erase_insertNth k x y (fun z ↦ ‖scoreVec d p μ σ z‖ ^ 2)]

lemma looBaselineRest_nonneg_le {d s : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {θ gMax : ℝ}
    {σ : Fin d → ℝ} {μ : EuclideanSpace ℝ (Fin d)} {lam : ℝ} (hlam : 0 < lam)
    (hgMax : 0 ≤ gMax) (hg_bound : ∀ x ∈ S, 0 ≤ g θ (f x) ∧ g θ (f x) ≤ gMax)
    (y : Fin s → EuclideanSpace ℝ (Fin d)) :
    0 ≤ looBaselineRest d s S f p g θ σ μ lam y ∧
      looBaselineRest d s S f p g θ σ μ lam y ≤ gMax := by
  rw [looBaselineRest_def]
  have hden_pos : 0 < (s : ℝ)⁻¹ * ∑ m : Fin s, ‖scoreVec d p μ σ (y m)‖ ^ 2 + lam :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun m _ ↦ sq_nonneg _)) hlam
  constructor
  · refine div_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun m _ ↦ mul_nonneg (truncObj_nonneg (fun z hz ↦ (hg_bound z hz).1)
        (y m)) (sq_nonneg _))) hden_pos.le
  · rw [div_le_iff₀ hden_pos]
    have hsum : ∑ m : Fin s, truncObj S f g θ (y m) * ‖scoreVec d p μ σ (y m)‖ ^ 2 ≤
        gMax * ∑ m : Fin s, ‖scoreVec d p μ σ (y m)‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun m _ ↦
        mul_le_mul_of_nonneg_right (truncObj_le hgMax (fun z hz ↦ (hg_bound z hz).2) (y m))
          (sq_nonneg _)
    have h1 := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg s))
    nlinarith [mul_nonneg hgMax hlam.le]

lemma measurable_looBaselineRest {d s : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ : ℝ}
    (hS : IsCompact S) (hf : ContinuousOn f S) (hreg : IsFisherRegularKernel p I K)
    (hg_mono : Monotone (g θ)) (σ : Fin d → ℝ) (μ : EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    Measurable (looBaselineRest d s S f p g θ σ μ lam) := by
  have htr := measurable_truncObj hS hf hg_mono
  have hsc := measurable_scoreVec hreg μ σ
  rw [show looBaselineRest d s S f p g θ σ μ lam = fun y ↦
      ((s : ℝ)⁻¹ * ∑ m : Fin s, truncObj S f g θ (y m) * ‖scoreVec d p μ σ (y m)‖ ^ 2) /
      ((s : ℝ)⁻¹ * ∑ m : Fin s, ‖scoreVec d p μ σ (y m)‖ ^ 2 + lam) from
    funext fun _ ↦ looBaselineRest_def ..]
  refine Measurable.div ?_ ?_
  · exact (continuous_const_mul _).measurable.comp (Finset.measurable_sum _ fun m _ ↦
      (htr.comp (measurable_pi_apply m)).mul
        ((hsc.comp (measurable_pi_apply m)).norm.pow_const 2))
  · exact ((continuous_const_mul _).measurable.comp (Finset.measurable_sum _ fun m _ ↦
      (hsc.comp (measurable_pi_apply m)).norm.pow_const 2)).add measurable_const

lemma integrable_scoreVec_prodKernelMeasure {d : ℕ} {p : ℝ → ℝ} {I K : ℝ}
    (hreg : IsFisherRegularKernel p I K) (μ : EuclideanSpace ℝ (Fin d))
    {σ : Fin d → ℝ} (hσ : ∀ i : Fin d, 0 < σ i) :
    Integrable (scoreVec d p μ σ) (prodKernelMeasure d p μ σ) := by
  have := isProbabilityMeasure_prodKernelMeasure hreg μ hσ
  have hsq := integrable_norm_sq_scoreVec_prodKernelMeasure hreg μ hσ
  refine ((integrable_const (1 / 2 : ℝ)).add (hsq.const_mul (1 / 2))).mono'
    (measurable_scoreVec hreg μ σ).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Pi.add_apply]
  nlinarith [sq_nonneg (1 - ‖scoreVec d p μ σ x‖)]

/-- General unbiasedness of `looScoreEstimator` for bounded nonnegative `g θ`. -/
theorem integral_looScoreEstimator {d B : ℕ} (hB : 2 ≤ B)
    {S : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ gMax : ℝ} {σ : Fin d → ℝ}
    (hS : IsCompact S) (hf : ContinuousOn f S) (hreg : IsFisherRegularKernel p I K)
    (hg_mono : Monotone (g θ)) (hgMax : 0 ≤ gMax)
    (hg_bound : ∀ x ∈ S, 0 ≤ g θ (f x) ∧ g θ (f x) ≤ gMax)
    (hσ : ∀ i : Fin d, 0 < σ i) (μ : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (looScoreEstimator d B S f p g θ σ μ lam) (batchMeasure d B p μ σ) ∧
      ∫ X, looScoreEstimator d B S f p g θ σ μ lam X ∂(batchMeasure d B p μ σ) =
        smoothedGrad d S f p g θ σ μ := by
  obtain ⟨s, hs_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : B ≠ 0)
  rw [Nat.succ_eq_add_one] at hs_eq
  subst hs_eq
  have := isProbabilityMeasure_prodKernelMeasure hreg μ hσ
  set ν : Measure (EuclideanSpace ℝ (Fin d)) := prodKernelMeasure d p μ σ
  set νr : Measure (Fin s → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ : Fin s ↦ ν
  have hsc_int := integrable_scoreVec_prodKernelMeasure hreg μ hσ
  have hbr_meas := measurable_looBaselineRest (s := s) hS hf hreg hg_mono σ μ lam
  have hterm : ∀ k : Fin (s + 1),
      Integrable (fun X : Fin (s + 1) → EuclideanSpace ℝ (Fin d) ↦
        (truncObj S f g θ (X k) - looBaseline d (s + 1) S f p g θ σ μ lam X k) •
          scoreVec d p μ σ (X k)) (batchMeasure d (s + 1) p μ σ) ∧
      ∫ X : Fin (s + 1) → EuclideanSpace ℝ (Fin d),
        (truncObj S f g θ (X k) - looBaseline d (s + 1) S f p g θ σ μ lam X k) •
          scoreVec d p μ σ (X k) ∂(batchMeasure d (s + 1) p μ σ) =
        smoothedGrad d S f p g θ σ μ := fun k ↦ by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) ↦ EuclideanSpace ℝ (Fin d)) k
    have hmp : MeasurePreserving e (batchMeasure d (s + 1) p μ σ) (ν.prod νr) := by
      rw [batchMeasure_def]
      exact measurePreserving_piFinSuccAbove (fun _ : Fin (s + 1) ↦ ν) k
    have hmp_symm := hmp.symm
    let F : EuclideanSpace ℝ (Fin d) × (Fin s → EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin d) :=
      fun q ↦ (truncObj S f g θ q.1 - looBaselineRest d s S f p g θ σ μ lam q.2) •
        scoreVec d p μ σ q.1
    have hF_meas : Measurable F :=
      (((measurable_truncObj hS hf hg_mono).comp measurable_fst).sub
        (hbr_meas.comp measurable_snd)).smul ((measurable_scoreVec hreg μ σ).comp measurable_fst)
    have hF_int : Integrable F (ν.prod νr) := by
      refine ((hsc_int.norm.const_mul gMax).comp_fst νr).mono' hF_meas.aestronglyMeasurable
        (ae_of_all _ fun ⟨x, y⟩ ↦ ?_)
      have hx0 := truncObj_nonneg (fun z hz ↦ (hg_bound z hz).1) x
      have hxM := truncObj_le hgMax (fun z hz ↦ (hg_bound z hz).2) x
      have hyb := looBaselineRest_nonneg_le (d := d) (s := s) (S := S) (f := f) (p := p)
        (g := g) (θ := θ) (σ := σ) (μ := μ) hlam hgMax hg_bound y
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (norm_nonneg _)
    have hcomp_eq : (fun X : Fin (s + 1) → EuclideanSpace ℝ (Fin d) ↦
        (truncObj S f g θ (X k) - looBaseline d (s + 1) S f p g θ σ μ lam X k) •
          scoreVec d p μ σ (X k)) ∘ e.symm = F := by
      ext ⟨x, y⟩
      simp only [Function.comp_apply, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_apply, Fin.insertNth_apply_same, looBaseline_insertNth, F]
    have hcomp_symm_eq : F ∘ e = fun X : Fin (s + 1) → EuclideanSpace ℝ (Fin d) ↦
        (truncObj S f g θ (X k) - looBaseline d (s + 1) S f p g θ σ μ lam X k) •
          scoreVec d p μ σ (X k) := by
      rw [← hcomp_eq, Function.comp_assoc, e.symm_comp_self, Function.comp_id]
    have hX_int : Integrable (fun X : Fin (s + 1) → EuclideanSpace ℝ (Fin d) ↦
        (truncObj S f g θ (X k) - looBaseline d (s + 1) S f p g θ σ μ lam X k) •
          scoreVec d p μ σ (X k)) (batchMeasure d (s + 1) p μ σ) := by
      rw [← hcomp_symm_eq]
      exact (hmp.integrable_comp_emb e.measurableEmbedding).mpr hF_int
    refine ⟨hX_int, ?_⟩
    rw [← hmp_symm.integral_comp', show (fun x ↦
        (truncObj S f g θ (e.symm x k) - looBaseline d (s + 1) S f p g θ σ μ lam (e.symm x) k) •
          scoreVec d p μ σ (e.symm x k)) = F from hcomp_eq, integral_prod_symm _ hF_int]
    have hinner : ∀ y : Fin s → EuclideanSpace ℝ (Fin d),
        ∫ x, F (x, y) ∂ν = smoothedGrad d S f p g θ σ μ := fun y ↦ by
      have h1 : Integrable (fun x ↦ truncObj S f g θ x • scoreVec d p μ σ x) ν :=
        integrable_truncObj_smul_scoreVec hS hf hreg hg_mono hgMax hg_bound hσ μ
      have h2 : Integrable (fun x ↦ looBaselineRest d s S f p g θ σ μ lam y •
          scoreVec d p μ σ x) ν := hsc_int.smul (looBaselineRest d s S f p g θ σ μ lam y)
      have heq : (fun x ↦ F (x, y)) = fun x ↦
          truncObj S f g θ x • scoreVec d p μ σ x -
            looBaselineRest d s S f p g θ σ μ lam y • scoreVec d p μ σ x :=
        funext fun x ↦ sub_smul _ _ _
      rw [heq, integral_sub h1 h2, integral_smul, integral_scoreVec_eq_zero hreg μ hσ, smul_zero,
        sub_zero, integral_truncObj_smul_scoreVec_eq hS hreg hσ μ]
    simp_rw [hinner]
    rw [integral_const, probReal_univ, one_smul]
  have hest_eq : looScoreEstimator d (s + 1) S f p g θ σ μ lam = fun X ↦
      ((s + 1 : ℕ) : ℝ)⁻¹ • ∑ k : Fin (s + 1),
        (truncObj S f g θ (X k) - looBaseline d (s + 1) S f p g θ σ μ lam X k) •
          scoreVec d p μ σ (X k) := funext fun X ↦ looScoreEstimator_def ..
  rw [hest_eq]
  refine ⟨(integrable_finsetSum Finset.univ fun k _ ↦ (hterm k).1).smul ((s + 1 : ℕ) : ℝ)⁻¹, ?_⟩
  rw [integral_smul, integral_finsetSum Finset.univ fun k _ ↦ (hterm k).1]
  simp_rw [(hterm _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s)), one_smul]

/-- Unbiasedness of the ProMoT-loo gradient estimator (`\label{lem:loo-unbiased}`). -/
theorem lem_loo_unbiased {d B : ℕ} (hB : 2 ≤ B)
    {S : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ : ℝ} {σ : Fin d → ℝ}
    (hS : IsCompact S) (hf : ContinuousOn f S) (hreg : IsFisherRegularKernel p I K)
    (hg_mono : IsMonotoneTransform g) (hg_nn : IsNonnegTransform g) (hθ : 0 < θ)
    (hσ : ∀ i : Fin d, 0 < σ i) (μ : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (looScoreEstimator d B S f p g θ σ μ lam) (batchMeasure d B p μ σ) ∧
      ∫ X, looScoreEstimator d B S f p g θ σ μ lam X ∂(batchMeasure d B p μ σ) =
        smoothedGrad d S f p g θ σ μ := by
  have hb : ∃ gMax : ℝ, 0 ≤ gMax ∧ ∀ x ∈ S, 0 ≤ g θ (f x) ∧ g θ (f x) ≤ gMax := by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, le_rfl, fun _ hx ↦ False.elim hx⟩
    · obtain ⟨x₁, _, hx₁⟩ := hS.exists_isMaxOn hne hf
      exact ⟨g θ (f x₁), (isNonnegTransform_iff.mp hg_nn) θ hθ (f x₁), fun x hx ↦
        ⟨(isNonnegTransform_iff.mp hg_nn) θ hθ (f x),
          ((isMonotoneTransform_iff.mp hg_mono) θ hθ).monotone (hx₁ hx)⟩⟩
  obtain ⟨gMax, hgMax, hbound⟩ := hb
  exact integral_looScoreEstimator hB hS hf hreg
    ((isMonotoneTransform_iff.mp hg_mono) θ hθ).monotone hgMax hbound hσ μ hlam

end LooUnbiased

end Papers.arxiv_2605_27316
