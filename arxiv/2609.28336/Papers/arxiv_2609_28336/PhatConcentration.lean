module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyi Ma, Kabir A. Verchand, Chao Gao,
   Richard J. Samworth, "Adaptive confidence intervals with missing data", arXiv:2609.28336v1,
   https://arxiv.org/abs/2609.28336. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2609_28336.Basic
public import Papers.arxiv_2609_28336.RStarDkw
public import Papers.arxiv_2609_28336.SampleStats

import PaperLib.Probability.Concentration.Bennett
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Moments.SubGaussian

/-!
# Concentration Bounds for the Empirical Observation Proportion $\hat{p}_n$

This module provides the finite-sample concentration inequalities for $\hat{p}_n$ and
$\hat{p}_{n,\alpha}^-$ used throughout Sections 2–4 and Appendices B–G of Ma, Verchand, Gao, and
Samworth (`arXiv:2609.28336v1`):

- `bernstein_pHat_sub_ge`, `bernstein_pHat_ge_sub`, `bernstein_pHat_abs_ge`,
  `bernstein_pHat_abs_ge_coarse`, `pHat_lt_one_sub_bernstein`: Bernstein bounds for `pHat`
  including the extreme-coverage regime $p > 1 - 1/n$.
- `hoeffding_pHat_ge`, `hoeffding_pHat_le`, `hoeffding_pHat_abs_ge`: Hoeffding bounds for `pHat`.
- `chernoff_pHat_lower`, `chernoff_pHat_upper`, `chernoff_pHat_upper_of_le_one`,
  `pHat_mem_two_thirds_four_thirds`: multiplicative Chernoff bounds for `pHat`.
- `empirical_bernstein_pHat` (`Eq:E1`), `pHatMinus_le_of_good`, `sub_pHatMinus_le_of_good`:
  empirical Bernstein event $E_1$ and properties of $\hat{p}_{n,\alpha}^-$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2609_28336

section Helpers

private lemma ofReal_image_univ_compl :
    (RStar.ofReal '' Set.univ : Set RStar)ᶜ = {RStar.star} := by
  ext z; cases z <;> simp

private lemma isReal_indicator_eq (z : RStar) :
    (if z.isReal = true then (1 : ℝ) else 0) =
      (RStar.ofReal '' Set.univ).indicator (1 : RStar → ℝ) z := by
  cases z <;> simp

private lemma isStar_indicator_eq (z : RStar) :
    (if z = RStar.star then (1 : ℝ) else 0) =
      ({RStar.star} : Set RStar).indicator (1 : RStar → ℝ) z := by
  cases z <;> simp

private lemma isReal_measurable :
    Measurable (fun z : RStar ↦ if z.isReal = true then (1 : ℝ) else 0) := by
  rw [measurable_rStar_iff]
  simp only [RStar.isReal_ofReal, ↓reduceIte]
  exact measurable_const

private lemma isStar_measurable :
    Measurable (fun z : RStar ↦ if z = RStar.star then (1 : ℝ) else 0) := by
  rw [measurable_rStar_iff]
  simp only [RStar.ofReal_ne_star, ↓reduceIte]
  exact measurable_const

private lemma isReal_memLp (M : Measure RStar) [IsFiniteMeasure M] :
    MemLp (fun z : RStar ↦ if z.isReal = true then (1 : ℝ) else 0) 2 M :=
  MemLp.of_bound isReal_measurable.aestronglyMeasurable 1
    (ae_of_all _ fun z ↦ by cases z <;> simp)

private lemma integral_isReal_eq (M : Measure RStar) :
    ∫ z : RStar, (if z.isReal = true then (1 : ℝ) else 0) ∂M =
      M.real (RStar.ofReal '' Set.univ) := by
  have heq : (fun z : RStar ↦ if z.isReal = true then (1 : ℝ) else 0) =
      (RStar.ofReal '' Set.univ).indicator (1 : RStar → ℝ) := funext isReal_indicator_eq
  rw [heq, integral_indicator_one
    (RStar.measurableEmbedding_ofReal.measurableSet_image.mpr MeasurableSet.univ)]

private lemma integral_isStar_eq (M : Measure RStar) :
    ∫ z : RStar, (if z = RStar.star then (1 : ℝ) else 0) ∂M =
      M.real ({RStar.star} : Set RStar) := by
  have heq : (fun z : RStar ↦ if z = RStar.star then (1 : ℝ) else 0) =
      ({RStar.star} : Set RStar).indicator (1 : RStar → ℝ) := funext isStar_indicator_eq
  rw [heq, integral_indicator_one RStar.measurableSet_singleton_star]

private lemma measureReal_ofReal_univ_compl (M : Measure RStar) [IsProbabilityMeasure M] :
    M.real ({RStar.star} : Set RStar) = 1 - M.real (RStar.ofReal '' Set.univ) := by
  rw [← ofReal_image_univ_compl,
    measureReal_compl (RStar.measurableEmbedding_ofReal.measurableSet_image.mpr MeasurableSet.univ)]
  simp [measureReal_def]

private lemma integral_eval_isReal {n : ℕ} (M : Measure RStar) [IsProbabilityMeasure M]
    (i : Fin n) :
    ∫ z : Fin n → RStar, (if (z i).isReal = true then (1 : ℝ) else 0)
      ∂(Measure.pi fun _ : Fin n ↦ M) = M.real (RStar.ofReal '' Set.univ) := by
  have hm : MeasurableSet (RStar.ofReal '' Set.univ : Set RStar) :=
    RStar.measurableEmbedding_ofReal.measurableSet_image.mpr MeasurableSet.univ
  have heq : (fun z : Fin n → RStar ↦ if (z i).isReal = true then (1 : ℝ) else 0) =
      ((Function.eval i) ⁻¹' (RStar.ofReal '' Set.univ)).indicator (1 : (Fin n → RStar) → ℝ) := by
    ext z; cases hzi : z i <;> simp [hzi]
  rw [heq, integral_indicator_one (hm.preimage (measurable_pi_apply i)), measureReal_def,
    ← Measure.map_apply (measurable_pi_apply i) hm,
    (measurePreserving_eval (fun _ : Fin n ↦ M) i).map_eq, ← measureReal_def]

private lemma integral_eval_isStar {n : ℕ} (M : Measure RStar) [IsProbabilityMeasure M]
    (i : Fin n) :
    ∫ z : Fin n → RStar, (if z i = RStar.star then (1 : ℝ) else 0)
      ∂(Measure.pi fun _ : Fin n ↦ M) = M.real ({RStar.star} : Set RStar) := by
  have heq : (fun z : Fin n → RStar ↦ if z i = RStar.star then (1 : ℝ) else 0) =
      ((Function.eval i) ⁻¹' ({RStar.star} : Set RStar)).indicator (1 : (Fin n → RStar) → ℝ) := by
    ext z; cases hzi : z i <;> simp [hzi]
  rw [heq, integral_indicator_one
      (RStar.measurableSet_singleton_star.preimage (measurable_pi_apply i)),
    measureReal_def, ← Measure.map_apply (measurable_pi_apply i) RStar.measurableSet_singleton_star,
    (measurePreserving_eval (fun _ : Fin n ↦ M) i).map_eq, ← measureReal_def]

private lemma iIndepFun_eval_isReal {n : ℕ} (M : Measure RStar) [IsProbabilityMeasure M] :
    iIndepFun (fun (i : Fin n) (z : Fin n → RStar) ↦ if (z i).isReal = true then (1 : ℝ) else 0)
      (Measure.pi fun _ : Fin n ↦ M) :=
  (iIndepFun_pi (μ := fun _ : Fin n ↦ M) fun _ ↦ aemeasurable_id).comp
    (fun _ w ↦ if w.isReal = true then (1 : ℝ) else 0) fun _ ↦ isReal_measurable

private lemma iIndepFun_eval_isStar {n : ℕ} (M : Measure RStar) [IsProbabilityMeasure M] :
    iIndepFun (fun (i : Fin n) (z : Fin n → RStar) ↦ if z i = RStar.star then (1 : ℝ) else 0)
      (Measure.pi fun _ : Fin n ↦ M) :=
  (iIndepFun_pi (μ := fun _ : Fin n ↦ M) fun _ ↦ aemeasurable_id).comp
    (fun _ w ↦ if w = RStar.star then (1 : ℝ) else 0) fun _ ↦ isStar_measurable

private lemma sum_isReal_eq_n_mul_pHat {n : ℕ} (z : Fin n → RStar) :
    (∑ i : Fin n, if (z i).isReal = true then (1 : ℝ) else 0) = (n : ℝ) * pHat z := by
  rw [Finset.sum_boole]
  by_cases hn : n = 0
  · subst hn; rw [pHat_def, obsSet_def]; simp
  · rw [pHat_def, obsSet_def]
    field_simp [Nat.cast_ne_zero.mpr hn]

private lemma sum_isStar_eq_n_mul_one_sub_pHat {n : ℕ} (z : Fin n → RStar) :
    (∑ i : Fin n, if z i = RStar.star then (1 : ℝ) else 0) = (n : ℝ) * (1 - pHat z) := by
  have h1 : ∀ i : Fin n, (if z i = RStar.star then (1 : ℝ) else 0) =
      1 - (if (z i).isReal = true then (1 : ℝ) else 0) := fun i ↦ by cases z i <;> simp
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sum_isReal_eq_n_mul_pHat]
  ring

end Helpers

section PhatConcentration

private lemma bernstein_pHat_signed {n : ℕ} (hn : 1 ≤ n) (M : Measure RStar)
    [IsProbabilityMeasure M] {L : ℝ} (hL : 0 ≤ L) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    let p := M.real (RStar.ofReal '' Set.univ)
    let δ := L / (3 * n) + Real.sqrt ((L / (3 * n)) ^ 2 + 2 * p * (1 - p) * L / n)
    (Measure.pi fun _ : Fin n ↦ M).real {z | δ ≤ sgn * (pHat z - p)} ≤ Real.exp (-L) := by
  intro p δ
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := measureReal_le_one
  have hn_pos : (0 : ℝ) < n := by positivity
  have hδ0 : 0 ≤ δ := by positivity
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · simp only [neg_zero, Real.exp_zero]; exact measureReal_le_one
  · rcases eq_or_lt_of_le hp0 with hp_eq0 | hp_pos
    · have hM0 : M (RStar.ofReal '' Set.univ) = 0 :=
        (measureReal_eq_zero_iff (measure_ne_top M _)).mp hp_eq0.symm
      have hδ_pos : 0 < δ := by
        dsimp [δ]
        have : 0 < L / (3 * n) := by positivity
        linarith [Real.sqrt_nonneg ((L / (3 * n)) ^ 2 + 2 * p * (1 - p) * L / n)]
      have hsub : {z : Fin n → RStar | δ ≤ sgn * (pHat z - p)} ⊆
          ⋃ i : Fin n, (Function.eval i) ⁻¹' (RStar.ofReal '' Set.univ) := by
        intro z hz
        change δ ≤ sgn * (pHat z - p) at hz
        by_contra hnot
        simp only [Set.mem_iUnion, Set.mem_preimage, not_exists] at hnot
        have hobs0 : obsSet z = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro i hi
          apply hnot i
          cases hzi : z i with
          | ofReal x => exact ⟨x, trivial, hzi.symm⟩
          | star => rw [mem_obsSet, hzi] at hi; simp at hi
        have hpHat0 : pHat z = 0 := by rw [pHat_def, hobs0]; simp
        rw [hpHat0, ← hp_eq0, sub_zero, mul_zero] at hz
        linarith
      have hnull : (Measure.pi fun _ : Fin n ↦ M)
          (⋃ i : Fin n, (Function.eval i) ⁻¹' (RStar.ofReal '' Set.univ)) = 0 := by
        refine measure_iUnion_null fun i ↦ ?_
        rw [← Measure.map_apply (measurable_pi_apply i)
          (RStar.measurableEmbedding_ofReal.measurableSet_image.mpr MeasurableSet.univ),
          (measurePreserving_eval (fun _ : Fin n ↦ M) i).map_eq]
        exact hM0
      have h0 : (Measure.pi fun _ : Fin n ↦ M).real {z | δ ≤ sgn * (pHat z - p)} = 0 := by
        rw [measureReal_def, measure_mono_null hsub hnull, ENNReal.toReal_zero]
      rw [h0]; exact (Real.exp_pos _).le
    · rcases eq_or_lt_of_le hp1 with hp_eq1 | hp_lt1
      · have hM0 : M ({RStar.star} : Set RStar) = 0 := by
          rw [← measureReal_eq_zero_iff, measureReal_ofReal_univ_compl, ← hp_eq1, sub_self]
        have hδ_pos : 0 < δ := by
          dsimp [δ]
          have : 0 < L / (3 * n) := by positivity
          linarith [Real.sqrt_nonneg ((L / (3 * n)) ^ 2 + 2 * p * (1 - p) * L / n)]
        have hsub : {z : Fin n → RStar | δ ≤ sgn * (pHat z - p)} ⊆
            ⋃ i : Fin n, (Function.eval i) ⁻¹' ({RStar.star} : Set RStar) := by
          intro z hz
          change δ ≤ sgn * (pHat z - p) at hz
          by_contra hnot
          simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, not_exists] at hnot
          have hobs1 : obsSet z = Finset.univ := by
            ext i
            simp only [mem_obsSet, Finset.mem_univ, iff_true, RStar.isReal_eq_true_iff]
            exact hnot i
          have hpHat1 : pHat z = 1 := by
            rw [pHat_def, hobs1, Finset.card_univ, Fintype.card_fin, div_self hn_pos.ne']
          rw [hpHat1, hp_eq1, sub_self, mul_zero] at hz
          linarith
        have hnull : (Measure.pi fun _ : Fin n ↦ M)
            (⋃ i : Fin n, (Function.eval i) ⁻¹' ({RStar.star} : Set RStar)) = 0 := by
          refine measure_iUnion_null fun i ↦ ?_
          rw [← Measure.map_apply (measurable_pi_apply i) RStar.measurableSet_singleton_star,
            (measurePreserving_eval (fun _ : Fin n ↦ M) i).map_eq]
          exact hM0
        have h0 : (Measure.pi fun _ : Fin n ↦ M).real {z | δ ≤ sgn * (pHat z - p)} = 0 := by
          rw [measureReal_def, measure_mono_null hsub hnull, ENNReal.toReal_zero]
        rw [h0]; exact (Real.exp_pos _).le
      · let μ : Measure (Fin n → RStar) := Measure.pi fun _ : Fin n ↦ M
        let X : Fin n → (Fin n → RStar) → ℝ :=
          fun i z ↦ sgn * ((if (z i).isReal = true then (1 : ℝ) else 0) - p)
        have hX_meas : ∀ i : Fin n, Measurable (X i) := fun i ↦
          (measurable_const.mul (isReal_measurable.sub measurable_const)).comp
            (measurable_pi_apply i)
        have hX_indep : iIndepFun X μ :=
          (iIndepFun_eval_isReal M).comp (fun _ y ↦ sgn * (y - p))
            fun _ ↦ measurable_const.mul (measurable_id.sub measurable_const)
        have hX_memLp : ∀ i ∈ (Finset.univ : Finset (Fin n)), MemLp (X i) 2 μ := fun i _ ↦ by
          refine MemLp.of_bound (hX_meas i).aestronglyMeasurable 1 (ae_of_all _ fun z ↦ ?_)
          have hs1 : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
          change |sgn * ((if (z i).isReal = true then (1 : ℝ) else 0) - p)| ≤ 1
          rw [abs_mul, hs1, one_mul]
          cases z i with
          | ofReal x =>
            simp only [RStar.isReal_ofReal, ↓reduceIte]; rw [abs_le]; constructor <;> linarith
          | star =>
            simp only [RStar.isReal_star, Bool.false_eq_true, ↓reduceIte, zero_sub,
              abs_neg, abs_of_nonneg hp0]
            exact hp1
        have hX_mean : ∀ i ∈ (Finset.univ : Finset (Fin n)), μ[X i] = 0 := fun i _ ↦ by
          have hm0 : Integrable
              (fun z : Fin n → RStar ↦ if (z i).isReal = true then (1 : ℝ) else 0) μ :=
            ((isReal_memLp M).comp_measurePreserving (measurePreserving_eval _ i)).integrable
              one_le_two
          change ∫ z, sgn * ((if (z i).isReal = true then (1 : ℝ) else 0) - p) ∂μ = 0
          rw [integral_const_mul, integral_sub hm0 (integrable_const p), integral_eval_isReal M i,
            integral_const, smul_eq_mul]
          have hμ1 : μ.real Set.univ = 1 := by simp [measureReal_def]
          rw [hμ1, one_mul]
          dsimp [p]; ring
        have hX_le1 : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ z ∂μ, X i z ≤ 1 := fun i _ ↦
          ae_of_all _ fun z ↦ by
            have hs1 : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
            have h1 : |X i z| ≤ 1 := by
              dsimp [X]; rw [abs_mul, hs1, one_mul]
              cases z i with
              | ofReal x =>
                simp only [RStar.isReal_ofReal, ↓reduceIte]; rw [abs_le]; constructor <;> linarith
              | star =>
                simp only [RStar.isReal_star, Bool.false_eq_true, ↓reduceIte, zero_sub,
                  abs_neg, abs_of_nonneg hp0]
                exact hp1
            exact (le_abs_self _).trans h1
        have hX_var : ∀ i : Fin n, ∫ z, (X i z) ^ 2 ∂μ = p * (1 - p) := fun i ↦ by
          have hs2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
          have hsq : (fun z : Fin n → RStar ↦ (X i z) ^ 2) =
              fun z ↦ (if (z i).isReal = true then (1 : ℝ) else 0) * (1 - 2 * p) + p ^ 2 := by
            ext z; dsimp [X]; rw [mul_pow, hs2, one_mul]; cases z i <;> simp; ring
          have hm0 : Integrable
              (fun z : Fin n → RStar ↦ if (z i).isReal = true then (1 : ℝ) else 0) μ :=
            ((isReal_memLp M).comp_measurePreserving (measurePreserving_eval _ i)).integrable
              one_le_two
          rw [hsq, integral_add (hm0.mul_const _) (integrable_const _), integral_mul_const,
            integral_eval_isReal M i, integral_const, smul_eq_mul]
          have hμ1 : μ.real Set.univ = 1 := by simp [measureReal_def]
          rw [hμ1, one_mul]
          dsimp [p]; ring
        have hv_eq : (∑ i ∈ (Finset.univ : Finset (Fin n)), ∫ z, (X i z) ^ 2 ∂μ) =
            (n : ℝ) * p * (1 - p) := by
          simp_rw [hX_var, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        have hv_pos : 0 < ∑ i ∈ (Finset.univ : Finset (Fin n)), ∫ z, (X i z) ^ 2 ∂μ := by
          rw [hv_eq]; exact mul_pos (mul_pos hn_pos hp_pos) (sub_pos.mpr hp_lt1)
        have hsum_eq : ∀ z : Fin n → RStar,
            ∑ i ∈ (Finset.univ : Finset (Fin n)), X i z = (n : ℝ) * (sgn * (pHat z - p)) :=
          fun z ↦ by
            dsimp [X]
            rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_isReal_eq_n_mul_pHat,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
        have hset_eq : {z : Fin n → RStar | δ ≤ sgn * (pHat z - p)} =
            {z : Fin n → RStar | (n : ℝ) * δ ≤ ∑ i ∈ Finset.univ, X i z} := by
          ext z; simp only [Set.mem_ofPred_eq, hsum_eq z]; exact (mul_le_mul_iff_right₀ hn_pos).symm
        rw [hset_eq]
        have hben := hX_indep.measureReal_sum_ge_le_exp_bennettRate hX_memLp hX_mean hX_le1 one_pos
          hv_pos (mul_nonneg hn_pos.le hδ0)
        have hcomp :=
          exp_neg_bennettRate_le_exp_neg_bernstein one_pos hv_pos (mul_nonneg hn_pos.le hδ0)
        rw [hv_eq] at hben hcomp
        have halg : -((n : ℝ) * δ) ^ 2 / (2 * ((n : ℝ) * p * (1 - p) + 1 * ((n : ℝ) * δ) / 3)) =
            -L := by
          have hrad : 0 ≤ (L / (3 * n)) ^ 2 + 2 * p * (1 - p) * L / n := by
            have : 0 ≤ 2 * p * (1 - p) * L / n :=
              div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hp0) (sub_nonneg.mpr hp1))
                hL) hn_pos.le
            positivity
          have hsq : (δ - L / (3 * n)) ^ 2 = (L / (3 * n)) ^ 2 + 2 * p * (1 - p) * L / n := by
            dsimp [δ]; rw [add_sub_cancel_left]; exact Real.sq_sqrt hrad
          have hmul_3 : 2 * (L / (3 * n)) * δ = 2 * (L / n) * (δ / 3) := by ring
          have hmul_2 : 2 * p * (1 - p) * L / n = 2 * (L / n) * (p * (1 - p)) := by ring
          have hδ_quad : δ ^ 2 = 2 * (L / n) * (p * (1 - p) + δ / 3) := by
            nlinarith [show (δ - L / (3 * n)) ^ 2 - (L / (3 * n)) ^ 2 =
              δ ^ 2 - 2 * (L / (3 * n)) * δ by ring]
          have hden : 2 * ((n : ℝ) * p * (1 - p) + 1 * ((n : ℝ) * δ) / 3) ≠ 0 := by
            have : 0 < (n : ℝ) * p * (1 - p) := mul_pos (mul_pos hn_pos hp_pos) (sub_pos.mpr hp_lt1)
            linarith [mul_nonneg hn_pos.le hδ0]
          rw [div_eq_iff hden]
          have hmul :
              ((n : ℝ) * δ) ^ 2 = 2 * L * ((n : ℝ) * p * (1 - p) + 1 * ((n : ℝ) * δ) / 3) := by
            calc
              ((n : ℝ) * δ) ^ 2 = (n : ℝ) ^ 2 * δ ^ 2 := by ring
              _ = (n : ℝ) ^ 2 * (2 * (L / n) * (p * (1 - p) + δ / 3)) := by rw [hδ_quad]
              _ = 2 * L * ((n : ℝ) * p * (1 - p) + 1 * ((n : ℝ) * δ) / 3) := by
                  field_simp [hn_pos.ne']
          linarith
        exact hben.trans (hcomp.trans (by rw [halg]))

/-- Upper-tail Bernstein bound for `pHat z - p` (`1 ≤ n`, `0 ≤ L`). -/
lemma bernstein_pHat_sub_ge {n : ℕ} (hn : 1 ≤ n) (M : Measure RStar) [IsProbabilityMeasure M]
    {L : ℝ} (hL : 0 ≤ L) :
    let p := M.real (RStar.ofReal '' Set.univ)
    let δ := L / (3 * n) + Real.sqrt ((L / (3 * n)) ^ 2 + 2 * p * (1 - p) * L / n)
    (Measure.pi fun _ : Fin n ↦ M).real {z | δ ≤ pHat z - p} ≤ Real.exp (-L) := by
  simpa using bernstein_pHat_signed hn M hL 1 (Or.inl rfl)

/-- Lower-tail Bernstein bound for `p - pHat z` (`1 ≤ n`, `0 ≤ L`). -/
lemma bernstein_pHat_ge_sub {n : ℕ} (hn : 1 ≤ n) (M : Measure RStar) [IsProbabilityMeasure M]
    {L : ℝ} (hL : 0 ≤ L) :
    let p := M.real (RStar.ofReal '' Set.univ)
    let δ := L / (3 * n) + Real.sqrt ((L / (3 * n)) ^ 2 + 2 * p * (1 - p) * L / n)
    (Measure.pi fun _ : Fin n ↦ M).real {z | δ ≤ p - pHat z} ≤ Real.exp (-L) := by
  simpa [neg_sub] using bernstein_pHat_signed hn M hL (-1) (Or.inr rfl)

/-- Two-sided Bernstein bound for `|pHat z - p|` (`1 ≤ n`, `0 ≤ L`). -/
lemma bernstein_pHat_abs_ge {n : ℕ} (hn : 1 ≤ n) (M : Measure RStar) [IsProbabilityMeasure M]
    {L : ℝ} (hL : 0 ≤ L) :
    let p := M.real (RStar.ofReal '' Set.univ)
    let δ := L / (3 * n) + Real.sqrt ((L / (3 * n)) ^ 2 + 2 * p * (1 - p) * L / n)
    (Measure.pi fun _ : Fin n ↦ M).real {z | δ ≤ |pHat z - p|} ≤ 2 * Real.exp (-L) := by
  intro p δ
  have hsub : {z : Fin n → RStar | δ ≤ |pHat z - p|} ⊆
      {z | δ ≤ pHat z - p} ∪ {z | δ ≤ p - pHat z} := by
    intro z hz
    change δ ≤ |pHat z - p| at hz
    rcases le_abs.mp hz with h | h
    · exact Or.inl h
    · exact Or.inr (by change δ ≤ p - pHat z; linarith)
  calc
    (Measure.pi fun _ : Fin n ↦ M).real {z | δ ≤ |pHat z - p|}
      ≤ (Measure.pi fun _ : Fin n ↦ M).real ({z | δ ≤ pHat z - p} ∪ {z | δ ≤ p - pHat z}) :=
        measureReal_mono hsub
    _ ≤ (Measure.pi fun _ : Fin n ↦ M).real {z | δ ≤ pHat z - p} +
          (Measure.pi fun _ : Fin n ↦ M).real {z | δ ≤ p - pHat z} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-L) + Real.exp (-L) :=
        add_le_add (bernstein_pHat_sub_ge hn M hL) (bernstein_pHat_ge_sub hn M hL)
    _ = 2 * Real.exp (-L) := by ring

/-- Coarse additive form of the two-sided Bernstein bound (`2*L/(3*n) + √(2*p*(1-p)*L/n)`). -/
lemma bernstein_pHat_abs_ge_coarse {n : ℕ} (hn : 1 ≤ n) (M : Measure RStar)
    [IsProbabilityMeasure M] {L : ℝ} (hL : 0 ≤ L) :
    let p := M.real (RStar.ofReal '' Set.univ)
    let δ := Real.sqrt (2 * p * (1 - p) * L / n) + 2 * L / (3 * n)
    (Measure.pi fun _ : Fin n ↦ M).real {z | δ ≤ |pHat z - p|} ≤ 2 * Real.exp (-L) := by
  intro p δ
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := measureReal_le_one
  have hn0 : (0 : ℝ) < n := by positivity
  have hsq_le : Real.sqrt ((L / (3 * n)) ^ 2 + 2 * p * (1 - p) * L / n) ≤
      L / (3 * n) + Real.sqrt (2 * p * (1 - p) * L / n) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h1 : 0 ≤ (L / (3 * n)) := by positivity
    have h2 : 0 ≤ 2 * p * (1 - p) * L / n :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hp0) (sub_nonneg.mpr hp1)) hL)
        hn0.le
    rw [add_sq, Real.sq_sqrt h2]
    nlinarith [Real.sqrt_nonneg (2 * p * (1 - p) * L / n)]
  have hle : L / (3 * n) + Real.sqrt ((L / (3 * n)) ^ 2 + 2 * p * (1 - p) * L / n) ≤ δ := by
    dsimp [δ]
    linarith [show L / (3 * n) + L / (3 * n) = 2 * L / (3 * n) by ring]
  exact (measureReal_mono fun z hz ↦ hle.trans hz).trans (bernstein_pHat_abs_ge hn M hL)

/-- Small-missing-rate bound used in `prop:tail-adapt`: when `p > 1 - 1 / n` (`1 ≤ n`,
`α ∈ (0, 1]`), `P(pHat z < 1 - 3 * log(2 / α) / n) ≤ α / 2`. -/
lemma pHat_lt_one_sub_bernstein {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (M : Measure RStar) [IsProbabilityMeasure M]
    (hp : 1 - 1 / (n : ℝ) < M.real (RStar.ofReal '' Set.univ)) :
    (Measure.pi fun _ : Fin n ↦ M).real
        {z | pHat z < 1 - 3 * Real.log (2 / α) / n} ≤ α / 2 := by
  let L : ℝ := Real.log (2 / α)
  have h2α : 2 ≤ 2 / α := by rw [le_div_iff₀ hα0]; nlinarith
  have hL_ge : Real.log 2 ≤ L := Real.log_le_log two_pos h2α
  have hlog2_gt : (2 / 3 : ℝ) < Real.log 2 := by
    have hexp2 : Real.exp (2 : ℝ) < 8 := by
      have he : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
      calc
        Real.exp (2 : ℝ) = Real.exp ((2 : ℕ) * (1 : ℝ)) := by norm_num
        _ = (Real.exp 1) ^ 2 := Real.exp_nat_mul 1 2
        _ < 2.72 ^ 2 := by gcongr
        _ < 8 := by norm_num
    have hlt : (2 : ℝ) < Real.log 8 := by
      rwa [← Real.log_exp 2, Real.log_lt_log_iff (Real.exp_pos 2) (by norm_num)]
    have hlog8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith
  let u : ℝ := max 3 (3 * L)
  have hu3 : 3 ≤ u := le_max_left 3 (3 * L)
  have hu_pos : 0 < u := by linarith
  have hsub : {z : Fin n → RStar | pHat z < 1 - 3 * L / n} ⊆
      {z : Fin n → RStar | u ≤ ∑ i : Fin n, if z i = RStar.star then (1 : ℝ) else 0} := by
    intro z hz
    change pHat z < 1 - 3 * L / n at hz
    have hn_pos : (0 : ℝ) < n := by positivity
    have hcard : u ≤ (((Finset.univ.filter fun i : Fin n ↦ z i = RStar.star).card : ℕ) : ℝ) := by
      have hgt :
          3 * L < ((Finset.univ.filter fun i : Fin n ↦ z i = RStar.star).card : ℝ) := by
        have hsum : ((Finset.univ.filter fun i : Fin n ↦ z i = RStar.star).card : ℝ) =
            (n : ℝ) * (1 - pHat z) := by
          rw [← sum_isStar_eq_n_mul_one_sub_pHat, Finset.sum_boole]
        rw [hsum]
        have hmul : 3 * L / n < 1 - pHat z := by linarith
        calc
          3 * L = (n : ℝ) * (3 * L / n) := by field_simp [hn_pos.ne']
          _ < (n : ℝ) * (1 - pHat z) := mul_lt_mul_of_pos_left hmul hn_pos
      rcases le_or_gt L 1 with hL1 | hL1
      · have hu_eq : u = 3 := max_eq_left (by linarith)
        rw [hu_eq]
        have h2lt : (2 : ℝ) < 3 * L := by linarith
        have hk2 : 2 < (Finset.univ.filter fun i : Fin n ↦ z i = RStar.star).card := by
          exact_mod_cast h2lt.trans hgt
        exact_mod_cast hk2
      · have hu_eq : u = 3 * L := max_eq_right (by linarith)
        rw [hu_eq]; exact hgt.le
    change u ≤ ∑ i : Fin n, if z i = RStar.star then (1 : ℝ) else 0
    simpa [Finset.sum_boole] using hcard
  let μ : Measure (Fin n → RStar) := Measure.pi fun _ : Fin n ↦ M
  let Y : Fin n → (Fin n → RStar) → ℝ := fun i z ↦ if z i = RStar.star then (1 : ℝ) else 0
  have hY_indep : iIndepFun Y μ := iIndepFun_eval_isStar M
  have hY_meas : ∀ i ∈ (Finset.univ : Finset (Fin n)), AEMeasurable (Y i) μ := fun i _ ↦
    (isStar_measurable.comp (measurable_pi_apply i)).aemeasurable
  have hY_Icc : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ z ∂μ, Y i z ∈ Set.Icc (0 : ℝ) 1 :=
    fun i _ ↦ ae_of_all _ fun z ↦ by dsimp [Y]; split_ifs <;> norm_num
  have hmean : ∑ i ∈ (Finset.univ : Finset (Fin n)), μ[Y i] =
      (n : ℝ) * (1 - M.real (RStar.ofReal '' Set.univ)) := by
    have h1 : ∀ i : Fin n, μ[Y i] = 1 - M.real (RStar.ofReal '' Set.univ) := fun i ↦ by
      change ∫ z, (if z i = RStar.star then (1 : ℝ) else 0) ∂μ = _
      rw [integral_eval_isStar M i, measureReal_ofReal_univ_compl]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm_lt1 : (∑ i ∈ (Finset.univ : Finset (Fin n)), μ[Y i]) < 1 := by
    rw [hmean]
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlt : 1 - M.real (RStar.ofReal '' Set.univ) < 1 / (n : ℝ) := by linarith
    calc
      (n : ℝ) * (1 - M.real (RStar.ofReal '' Set.univ)) < (n : ℝ) * (1 / (n : ℝ)) :=
        mul_lt_mul_of_pos_left hlt hn_pos
      _ = 1 := mul_one_div_cancel hn_pos.ne'
  let t : ℝ := Real.log u
  have ht0 : 0 ≤ t := Real.log_nonneg (by linarith)
  have hint := hY_indep.integrable_exp_mul_sum_of_ae_mem_Icc (s := Finset.univ) hY_meas hY_Icc t
  have hmgf := hY_indep.mgf_sum_le_exp_mul_exp_sub_one (s := Finset.univ) hY_meas hY_Icc t
  have hexp_bound : -(t * u) + (∑ i ∈ Finset.univ, μ[Y i]) * (Real.exp t - 1) ≤ -L := by
    have hexpt : Real.exp t = u := Real.exp_log hu_pos
    rw [hexpt]
    have hu1 : 0 ≤ u - 1 := by linarith
    have hm_le : (∑ i ∈ Finset.univ, μ[Y i]) * (u - 1) ≤ 1 * (u - 1) :=
      mul_le_mul_of_nonneg_right hm_lt1.le hu1
    have hlog_ineq : L + u - 1 ≤ u * Real.log u := by
      rcases le_or_gt L 1 with hL1 | hL1
      · have hu_eq : u = 3 := max_eq_left (by linarith)
        rw [hu_eq]
        have hexp3 : Real.exp (3 : ℝ) < 27 := by
          have he : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
          calc
            Real.exp (3 : ℝ) = Real.exp ((3 : ℕ) * (1 : ℝ)) := by norm_num
            _ = (Real.exp 1) ^ 3 := Real.exp_nat_mul 1 3
            _ < 2.72 ^ 3 := by gcongr
            _ < 27 := by norm_num
        have h3_lt : (3 : ℝ) < Real.log 27 := by
          rwa [← Real.log_exp 3, Real.log_lt_log_iff (Real.exp_pos 3) (by norm_num)]
        have hlog27 : Real.log 27 = 3 * Real.log 3 := by
          rw [show (27 : ℝ) = 3 ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
        linarith
      · have hu_eq : u = 3 * L := max_eq_right (by linarith)
        rw [hu_eq]
        rcases le_or_gt L (4 / 3) with hL43 | hL43
        · have hexp13 : Real.exp (13 : ℝ) < 3 ^ 12 := by
            have he : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
            calc
              Real.exp (13 : ℝ) = Real.exp ((13 : ℕ) * (1 : ℝ)) := by norm_num
              _ = (Real.exp 1) ^ 13 := Real.exp_nat_mul 1 13
              _ < 2.72 ^ 13 := by gcongr
              _ < 3 ^ 12 := by norm_num
          have h13_lt : (13 : ℝ) < Real.log (3 ^ 12) := by
            rwa [← Real.log_exp 13, Real.log_lt_log_iff (Real.exp_pos 13) (by norm_num)]
          rw [Real.log_pow] at h13_lt
          norm_num at h13_lt
          have hlog3_gt : (13 / 12 : ℝ) < Real.log 3 := by linarith
          have hlog_le : Real.log 3 ≤ Real.log (3 * L) :=
            Real.log_le_log (by norm_num) (by linarith)
          have hmul : 4 * L - 1 ≤ 3 * L * Real.log 3 := by
            nlinarith [show (4 / 3 : ℝ) - L ≥ 0 by linarith, hlog3_gt]
          have hmul2 : 3 * L * Real.log 3 ≤ 3 * L * Real.log (3 * L) :=
            mul_le_mul_of_nonneg_left hlog_le (by linarith)
          linarith
        · have hexp4 : Real.exp (4 : ℝ) < 64 := by
            have he : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
            calc
              Real.exp (4 : ℝ) = Real.exp ((4 : ℕ) * (1 : ℝ)) := by norm_num
              _ = (Real.exp 1) ^ 4 := Real.exp_nat_mul 1 4
              _ < 2.72 ^ 4 := by gcongr
              _ < 64 := by norm_num
          have h4_lt : (4 : ℝ) < Real.log 64 := by
            rwa [← Real.log_exp 4, Real.log_lt_log_iff (Real.exp_pos 4) (by norm_num)]
          rw [show (64 : ℝ) = 4 ^ (3 : ℕ) by norm_num, Real.log_pow] at h4_lt
          norm_num at h4_lt
          have hlog_ge : (4 / 3 : ℝ) < Real.log (3 * L) := by
            have hle : Real.log 4 ≤ Real.log (3 * L) :=
              Real.log_le_log (by norm_num) (by linarith)
            linarith
          nlinarith
    dsimp [t] at *
    linarith
  have hexp_val : Real.exp (-L) = α / 2 := by
    dsimp [L]; rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  calc
    μ.real {z | pHat z < 1 - 3 * L / n}
      ≤ μ.real {z | u ≤ ∑ i ∈ Finset.univ, Y i z} := measureReal_mono hsub
    _ ≤ Real.exp (-t * u) * mgf (fun z ↦ ∑ i ∈ Finset.univ, Y i z) μ t :=
        measure_ge_le_exp_mul_mgf u ht0 hint
    _ ≤ Real.exp (-t * u) * Real.exp ((∑ i ∈ Finset.univ, μ[Y i]) * (Real.exp t - 1)) := by
        gcongr
    _ = Real.exp (-(t * u) + (∑ i ∈ Finset.univ, μ[Y i]) * (Real.exp t - 1)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-L) := Real.exp_le_exp.mpr hexp_bound
    _ = α / 2 := hexp_val

private lemma hoeffding_pHat_signed {n : ℕ} (hn : 1 ≤ n) (M : Measure RStar)
    [IsProbabilityMeasure M] {t : ℝ} (ht : 0 ≤ t) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    let p := M.real (RStar.ofReal '' Set.univ)
    (Measure.pi fun _ : Fin n ↦ M).real {z | t ≤ sgn * (pHat z - p)} ≤
      Real.exp (-2 * (n : ℝ) * t ^ 2) := by
  intro p
  let μ : Measure (Fin n → RStar) := Measure.pi fun _ : Fin n ↦ M
  let X : Fin n → (Fin n → RStar) → ℝ :=
    fun i z ↦ sgn * ((if (z i).isReal = true then (1 : ℝ) else 0) - p)
  have hX_indep : iIndepFun X μ :=
    (iIndepFun_eval_isReal M).comp (fun _ y ↦ sgn * (y - p))
      fun _ ↦ measurable_const.mul (measurable_id.sub measurable_const)
  have hsubg : ∀ i ∈ (Finset.univ : Finset (Fin n)), HasSubgaussianMGF (X i) (1 / 4 : ℝ≥0) μ := by
    intro i _
    let Y : (Fin n → RStar) → ℝ := fun z ↦ if (z i).isReal = true then (1 : ℝ) else 0
    have hmY : Measurable Y := isReal_measurable.comp (measurable_pi_apply i)
    have hmem : ∀ᵐ z ∂μ, Y z ∈ Set.Icc (0 : ℝ) 1 :=
      ae_of_all _ fun z ↦ by dsimp [Y]; split_ifs <;> norm_num
    have hsg := hasSubgaussianMGF_of_mem_Icc (a := (0 : ℝ)) (b := 1) (μ := μ) hmY.aemeasurable hmem
    have hnorm : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = (1 / 4 : ℝ≥0) := by ext; norm_num
    rw [integral_eval_isReal M i, hnorm] at hsg
    rcases hsgn with rfl | rfl
    · have hX_eq : X i = fun z ↦ Y z - p := by ext z; simp [X, Y]
      rwa [hX_eq]
    · have hX_eq : X i = fun z ↦ -(Y z - p) := by ext z; simp [X, Y]
      rw [hX_eq]; exact hsg.neg
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsum_eq : ∀ z,
      ∑ i ∈ (Finset.univ : Finset (Fin n)), X i z = (n : ℝ) * (sgn * (pHat z - p)) := fun z ↦ by
    dsimp [X]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_isReal_eq_n_mul_pHat, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hset_eq : {z : Fin n → RStar | t ≤ sgn * (pHat z - p)} =
      {z : Fin n → RStar | (n : ℝ) * t ≤ ∑ i ∈ Finset.univ, X i z} := by
    ext z; simp only [Set.mem_ofPred_eq, hsum_eq z]; exact (mul_le_mul_iff_right₀ hn_pos).symm
  rw [hset_eq]
  have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hX_indep hsubg
    (ε := (n : ℝ) * t) (mul_nonneg hn_pos.le ht)
  have hsum_c :
      (((∑ _i ∈ (Finset.univ : Finset (Fin n)), (1 / 4 : ℝ≥0)) : ℝ≥0) : ℝ) = (n : ℝ) / 4 := by
    push_cast; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hexp :
      -((n : ℝ) * t) ^ 2 /
        (2 * (((∑ _i ∈ (Finset.univ : Finset (Fin n)), (1 / 4 : ℝ≥0)) : ℝ≥0) : ℝ)) =
        -2 * (n : ℝ) * t ^ 2 := by
    rw [hsum_c]; field_simp [hn_pos.ne']; ring
  dsimp only [μ] at htail
  rw [← hexp]
  exact htail

/-- Hoeffding upper tail for `pHat` (`1 ≤ n`, `0 ≤ t`). -/
lemma hoeffding_pHat_ge {n : ℕ} (hn : 1 ≤ n) (M : Measure RStar) [IsProbabilityMeasure M]
    {t : ℝ} (ht : 0 ≤ t) :
    let p := M.real (RStar.ofReal '' Set.univ)
    (Measure.pi fun _ : Fin n ↦ M).real {z | p + t ≤ pHat z} ≤
      Real.exp (-2 * (n : ℝ) * t ^ 2) := by
  have h := hoeffding_pHat_signed hn M ht 1 (Or.inl rfl)
  simpa [le_sub_iff_add_le'] using h

/-- Hoeffding lower tail for `pHat` (`1 ≤ n`, `0 ≤ t`). -/
lemma hoeffding_pHat_le {n : ℕ} (hn : 1 ≤ n) (M : Measure RStar) [IsProbabilityMeasure M]
    {t : ℝ} (ht : 0 ≤ t) :
    let p := M.real (RStar.ofReal '' Set.univ)
    (Measure.pi fun _ : Fin n ↦ M).real {z | pHat z ≤ p - t} ≤
      Real.exp (-2 * (n : ℝ) * t ^ 2) := by
  have h := hoeffding_pHat_signed hn M ht (-1) (Or.inr rfl)
  simpa [neg_sub, le_sub_iff_add_le, add_comm] using h

/-- Two-sided Hoeffding bound for `pHat` (`1 ≤ n`, `0 ≤ t`). -/
lemma hoeffding_pHat_abs_ge {n : ℕ} (hn : 1 ≤ n) (M : Measure RStar) [IsProbabilityMeasure M]
    {t : ℝ} (ht : 0 ≤ t) :
    let p := M.real (RStar.ofReal '' Set.univ)
    (Measure.pi fun _ : Fin n ↦ M).real {z | t ≤ |pHat z - p|} ≤
      2 * Real.exp (-2 * (n : ℝ) * t ^ 2) := by
  intro p
  have hsub :
      {z : Fin n → RStar | t ≤ |pHat z - p|} ⊆ {z | p + t ≤ pHat z} ∪ {z | pHat z ≤ p - t} := by
    intro z hz
    change t ≤ |pHat z - p| at hz
    rcases le_abs.mp hz with h | h
    · exact Or.inl (by change p + t ≤ pHat z; linarith)
    · exact Or.inr (by change pHat z ≤ p - t; linarith)
  calc
    (Measure.pi fun _ : Fin n ↦ M).real {z | t ≤ |pHat z - p|}
      ≤ (Measure.pi fun _ : Fin n ↦ M).real ({z | p + t ≤ pHat z} ∪ {z | pHat z ≤ p - t}) :=
        measureReal_mono hsub
    _ ≤ (Measure.pi fun _ : Fin n ↦ M).real {z | p + t ≤ pHat z} +
          (Measure.pi fun _ : Fin n ↦ M).real {z | pHat z ≤ p - t} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-2 * (n : ℝ) * t ^ 2) + Real.exp (-2 * (n : ℝ) * t ^ 2) :=
        add_le_add (hoeffding_pHat_ge hn M ht) (hoeffding_pHat_le hn M ht)
    _ = 2 * Real.exp (-2 * (n : ℝ) * t ^ 2) := by ring

/-- Multiplicative Chernoff lower tail for `pHat` (`1 ≤ n`, `0 ≤ δ`). -/
lemma chernoff_pHat_lower {n : ℕ} (hn : 1 ≤ n) (M : Measure RStar) [IsProbabilityMeasure M]
    {δ : ℝ} (hδ : 0 ≤ δ) :
    let p := M.real (RStar.ofReal '' Set.univ)
    (Measure.pi fun _ : Fin n ↦ M).real {z | pHat z ≤ (1 - δ) * p} ≤
      Real.exp (-(n : ℝ) * p * δ ^ 2 / 2) := by
  intro p
  let μ : Measure (Fin n → RStar) := Measure.pi fun _ : Fin n ↦ M
  let Y : Fin n → (Fin n → RStar) → ℝ :=
    fun i z ↦ if (z i).isReal = true then (1 : ℝ) else 0
  have hY_indep : iIndepFun Y μ := iIndepFun_eval_isReal M
  have hY_meas : ∀ i ∈ (Finset.univ : Finset (Fin n)), AEMeasurable (Y i) μ := fun i _ ↦
    (isReal_measurable.comp (measurable_pi_apply i)).aemeasurable
  have hY_Icc : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ z ∂μ, Y i z ∈ Set.Icc (0 : ℝ) 1 :=
    fun i _ ↦ ae_of_all _ fun z ↦ by dsimp [Y]; split_ifs <;> norm_num
  have hmean : ∑ i ∈ (Finset.univ : Finset (Fin n)), μ[Y i] = (n : ℝ) * p := by
    have h1 : ∀ i : Fin n, μ[Y i] = p := fun i ↦ integral_eval_isReal M i
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_pos : (0 : ℝ) < n := by positivity
  have hset_eq : {z : Fin n → RStar | pHat z ≤ (1 - δ) * p} =
      {z : Fin n → RStar |
        ∑ i ∈ Finset.univ, Y i z ≤ (1 - δ) * (∑ i ∈ Finset.univ, μ[Y i])} := by
    ext z
    simp only [Set.mem_ofPred_eq, hmean]
    have hsz : ∑ i ∈ Finset.univ, Y i z = (n : ℝ) * pHat z := sum_isReal_eq_n_mul_pHat z
    rw [hsz, show (1 - δ) * ((n : ℝ) * p) = (n : ℝ) * ((1 - δ) * p) by ring]
    exact (mul_le_mul_iff_right₀ hn_pos).symm
  rw [hset_eq]
  have hch := hY_indep.measureReal_sum_le_one_sub_mul_le_exp hY_meas hY_Icc hδ
  dsimp only [μ] at *
  rw [hmean] at *
  refine hch.trans_eq ?_; congr 1; ring

/-- Multiplicative Chernoff upper tail for `pHat` (`1 ≤ n`, `0 ≤ δ`). -/
lemma chernoff_pHat_upper {n : ℕ} (hn : 1 ≤ n) (M : Measure RStar) [IsProbabilityMeasure M]
    {δ : ℝ} (hδ : 0 ≤ δ) :
    let p := M.real (RStar.ofReal '' Set.univ)
    (Measure.pi fun _ : Fin n ↦ M).real {z | (1 + δ) * p ≤ pHat z} ≤
      Real.exp (-(n : ℝ) * p * δ ^ 2 / (2 + 2 * δ / 3)) := by
  intro p
  let μ : Measure (Fin n → RStar) := Measure.pi fun _ : Fin n ↦ M
  let Y : Fin n → (Fin n → RStar) → ℝ :=
    fun i z ↦ if (z i).isReal = true then (1 : ℝ) else 0
  have hY_indep : iIndepFun Y μ := iIndepFun_eval_isReal M
  have hY_meas : ∀ i ∈ (Finset.univ : Finset (Fin n)), AEMeasurable (Y i) μ := fun i _ ↦
    (isReal_measurable.comp (measurable_pi_apply i)).aemeasurable
  have hY_Icc : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ z ∂μ, Y i z ∈ Set.Icc (0 : ℝ) 1 :=
    fun i _ ↦ ae_of_all _ fun z ↦ by dsimp [Y]; split_ifs <;> norm_num
  have hmean : ∑ i ∈ (Finset.univ : Finset (Fin n)), μ[Y i] = (n : ℝ) * p := by
    have h1 : ∀ i : Fin n, μ[Y i] = p := fun i ↦ integral_eval_isReal M i
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_pos : (0 : ℝ) < n := by positivity
  have hset_eq : {z : Fin n → RStar | (1 + δ) * p ≤ pHat z} =
      {z : Fin n → RStar |
        (1 + δ) * (∑ i ∈ Finset.univ, μ[Y i]) ≤ ∑ i ∈ Finset.univ, Y i z} := by
    ext z
    simp only [Set.mem_ofPred_eq, hmean]
    have hsz : ∑ i ∈ Finset.univ, Y i z = (n : ℝ) * pHat z := sum_isReal_eq_n_mul_pHat z
    rw [hsz, show (1 + δ) * ((n : ℝ) * p) = (n : ℝ) * ((1 + δ) * p) by ring]
    exact (mul_le_mul_iff_right₀ hn_pos).symm
  rw [hset_eq]
  have hch := hY_indep.measureReal_sum_ge_one_add_mul_le_exp hY_meas hY_Icc hδ
  dsimp only [μ] at *
  rw [hmean] at *
  refine hch.trans_eq ?_; congr 1; ring

/-- Multiplicative Chernoff upper tail for `pHat` with `δ ∈ [0, 1]` (`exp (-n*p*δ^2/3)`). -/
lemma chernoff_pHat_upper_of_le_one {n : ℕ} (hn : 1 ≤ n) (M : Measure RStar)
    [IsProbabilityMeasure M] {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    let p := M.real (RStar.ofReal '' Set.univ)
    (Measure.pi fun _ : Fin n ↦ M).real {z | (1 + δ) * p ≤ pHat z} ≤
      Real.exp (-(n : ℝ) * p * δ ^ 2 / 3) := by
  intro p
  refine (chernoff_pHat_upper hn M hδ0).trans ?_
  have hp0 : 0 ≤ p := measureReal_nonneg
  have h1 : (n : ℝ) * p * δ ^ 2 / 3 ≤ (n : ℝ) * p * δ ^ 2 / (2 + 2 * δ / 3) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  refine Real.exp_le_exp.mpr ?_
  linarith [show -((n : ℝ) * p * δ ^ 2 / 3) = -(n : ℝ) * p * δ ^ 2 / 3 by ring,
    show -((n : ℝ) * p * δ ^ 2 / (2 + 2 * δ / 3)) = -(n : ℝ) * p * δ ^ 2 / (2 + 2 * δ / 3) by ring]

/-- Two-sided Chernoff window `2*p/3 ≤ pHat ≤ 4*p/3` when `27 * log (c / α) / n ≤ p` and `α ≤ c`. -/
lemma pHat_mem_two_thirds_four_thirds {n : ℕ} (hn : 1 ≤ n) {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    (hcα : α ≤ c) (M : Measure RStar) [IsProbabilityMeasure M]
    (hp : 27 * Real.log (c / α) / n ≤ M.real (RStar.ofReal '' Set.univ)) :
    let p := M.real (RStar.ofReal '' Set.univ)
    (Measure.pi fun _ : Fin n ↦ M).real
        {z | pHat z < 2 * p / 3 ∨ 4 * p / 3 < pHat z} ≤ 2 * (α / c) := by
  intro p
  have hn_pos : (0 : ℝ) < n := by positivity
  have hL0 : 0 ≤ Real.log (c / α) := Real.log_nonneg ((one_le_div hα).mpr hcα)
  have hnp : 27 * Real.log (c / α) ≤ (n : ℝ) * p := by
    rw [div_le_iff₀ hn_pos] at hp; linarith
  have hsub : {z : Fin n → RStar | pHat z < 2 * p / 3 ∨ 4 * p / 3 < pHat z} ⊆
      {z | pHat z ≤ (1 - 1 / 3) * p} ∪ {z | (1 + 1 / 3) * p ≤ pHat z} := by
    rintro z (h | h)
    · left; change pHat z ≤ (1 - 1 / 3) * p; linarith
    · right; change (1 + 1 / 3) * p ≤ pHat z; linarith
  have hlo : (Measure.pi fun _ : Fin n ↦ M).real {z | pHat z ≤ (1 - 1 / 3) * p} ≤ α / c := by
    refine (chernoff_pHat_lower hn M (by norm_num)).trans ?_
    have hexp : -(n : ℝ) * p * (1 / 3 : ℝ) ^ 2 / 2 ≤ -Real.log (c / α) := by
      have hsq : (1 / 3 : ℝ) ^ 2 = 1 / 9 := by norm_num
      nlinarith
    calc
      Real.exp (-(n : ℝ) * p * (1 / 3 : ℝ) ^ 2 / 2) ≤ Real.exp (-Real.log (c / α)) :=
        Real.exp_le_exp.mpr hexp
      _ = α / c := by rw [Real.exp_neg, Real.exp_log (div_pos hc hα), inv_div]
  have hhi : (Measure.pi fun _ : Fin n ↦ M).real {z | (1 + 1 / 3) * p ≤ pHat z} ≤ α / c := by
    refine (chernoff_pHat_upper_of_le_one hn M (by norm_num) (by norm_num)).trans ?_
    have hexp : -(n : ℝ) * p * (1 / 3 : ℝ) ^ 2 / 3 ≤ -Real.log (c / α) := by
      have hsq : (1 / 3 : ℝ) ^ 2 = 1 / 9 := by norm_num
      nlinarith
    calc
      Real.exp (-(n : ℝ) * p * (1 / 3 : ℝ) ^ 2 / 3) ≤ Real.exp (-Real.log (c / α)) :=
        Real.exp_le_exp.mpr hexp
      _ = α / c := by rw [Real.exp_neg, Real.exp_log (div_pos hc hα), inv_div]
  calc
    (Measure.pi fun _ : Fin n ↦ M).real {z | pHat z < 2 * p / 3 ∨ 4 * p / 3 < pHat z}
      ≤ (Measure.pi fun _ : Fin n ↦ M).real
          ({z | pHat z ≤ (1 - 1 / 3) * p} ∪ {z | (1 + 1 / 3) * p ≤ pHat z}) :=
        measureReal_mono hsub
    _ ≤ (Measure.pi fun _ : Fin n ↦ M).real {z | pHat z ≤ (1 - 1 / 3) * p} +
          (Measure.pi fun _ : Fin n ↦ M).real {z | (1 + 1 / 3) * p ≤ pHat z} :=
        measureReal_union_le _ _
    _ ≤ α / c + α / c := add_le_add hlo hhi
    _ = 2 * (α / c) := by ring

/-- Algebraic consequence of the empirical Bernstein event `Eq:E1`:
`pHatMinus n α z ≤ p`. -/
lemma pHatMinus_le_of_good {n : ℕ} {α : ℝ} {z : Fin n → RStar} {p : ℝ} (hp : 0 ≤ p)
    (hgood : |pHat z - p| ≤
      Real.sqrt (2 * pHat z * (1 - pHat z) * Real.log (6 / α) / n) + 3 * Real.log (6 / α) / n) :
    pHatMinus n α z ≤ p := by
  rw [pHatMinus_def]
  refine max_le ?_ hp
  have := (abs_sub_le_iff.mp hgood).1
  linarith

/-- Algebraic gap bound on the empirical Bernstein event `Eq:E1`:
`p - pHatMinus n α z ≤ 2 * (√(2 pHat(1-pHat) log(6/α)/n) + 3 log(6/α)/n)`. -/
lemma sub_pHatMinus_le_of_good {n : ℕ} {α : ℝ} {z : Fin n → RStar} {p : ℝ}
    (hgood : |pHat z - p| ≤
      Real.sqrt (2 * pHat z * (1 - pHat z) * Real.log (6 / α) / n) + 3 * Real.log (6 / α) / n) :
    p - pHatMinus n α z ≤
      2 * (Real.sqrt (2 * pHat z * (1 - pHat z) * Real.log (6 / α) / n) +
        3 * Real.log (6 / α) / n) := by
  let r := Real.sqrt (2 * pHat z * (1 - pHat z) * Real.log (6 / α) / n) + 3 * Real.log (6 / α) / n
  have hr_ge : p - pHat z ≤ r := (abs_sub_le_iff.mp hgood).2
  rw [pHatMinus_def]
  rcases le_total (pHat z - Real.sqrt (2 * pHat z * (1 - pHat z) * Real.log (6 / α) / n) -
      3 * Real.log (6 / α) / n) 0 with hle | hge
  · rw [max_eq_right hle, sub_zero]
    linarith [show pHat z ≤ r by linarith]
  · rw [max_eq_left hge]
    linarith

/-- Empirical Bernstein inequality (`Eq:E1`): for `1 ≤ n` and `α ∈ (0, 1]`,
`P(|pHat - p| > √(2 pHat(1-pHat) log(6/α)/n) + 3 log(6/α)/n) ≤ α / 3` (hence `≤ α / 2`). -/
lemma empirical_bernstein_pHat {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (M : Measure RStar) [IsProbabilityMeasure M] :
    let p := M.real (RStar.ofReal '' Set.univ)
    (Measure.pi fun _ : Fin n ↦ M).real
        {z | Real.sqrt (2 * pHat z * (1 - pHat z) * Real.log (6 / α) / n) +
            3 * Real.log (6 / α) / n < |pHat z - p|} ≤ α / 3 := by
  intro p
  let L : ℝ := Real.log (6 / α)
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hα0]; nlinarith)
  let δ := L / (3 * n) + Real.sqrt ((L / (3 * n)) ^ 2 + 2 * p * (1 - p) * L / n)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsub : {z : Fin n → RStar |
      Real.sqrt (2 * pHat z * (1 - pHat z) * L / n) + 3 * L / n < |pHat z - p|} ⊆
      {z | δ ≤ |pHat z - p|} := by
    intro z hz
    change Real.sqrt (2 * pHat z * (1 - pHat z) * L / n) + 3 * L / n < |pHat z - p| at hz
    change δ ≤ |pHat z - p|
    by_contra hlt
    push Not at hlt
    set q := pHat z
    set d := L / n
    have hd0 : 0 ≤ d := div_nonneg hL0 hn_pos.le
    have hq0 : 0 ≤ q := pHat_nonneg z
    have hq1 : q ≤ 1 := pHat_le_one z
    have hp0 : 0 ≤ p := measureReal_nonneg
    have hp1 : p ≤ 1 := measureReal_le_one
    have hrad : 0 ≤ (L / (3 * n)) ^ 2 + 2 * p * (1 - p) * L / n := by
      have : 0 ≤ 2 * p * (1 - p) * L / n :=
        div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hp0) (sub_nonneg.mpr hp1)) hL0)
          hn_pos.le
      positivity
    have hδ_quad : δ ^ 2 - 2 * (L / (3 * n)) * δ = 2 * p * (1 - p) * d := by
      have hsq : (δ - L / (3 * n)) ^ 2 = (L / (3 * n)) ^ 2 + 2 * p * (1 - p) * L / n := by
        dsimp [δ]; rw [add_sub_cancel_left]; exact Real.sq_sqrt hrad
      nlinarith [show 2 * p * (1 - p) * L / n = 2 * p * (1 - p) * d by dsimp [d]; ring]
    have hpq_diff : p * (1 - p) - q * (1 - q) ≤ δ := by
      have hfac : p * (1 - p) - q * (1 - q) = (p - q) * (1 - p - q) := by ring
      have h1pq : |1 - p - q| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hpq_abs : |p - q| ≤ δ := by rw [abs_sub_comm]; exact hlt.le
      calc
        p * (1 - p) - q * (1 - q) ≤ |(p - q) * (1 - p - q)| := by rw [hfac]; exact le_abs_self _
        _ = |p - q| * |1 - p - q| := abs_mul _ _
        _ ≤ δ * 1 := mul_le_mul hpq_abs h1pq (abs_nonneg _) (by positivity)
        _ = δ := mul_one δ
    have hδ_le_q : (δ - 4 * d / 3) ^ 2 ≤ (Real.sqrt (2 * q * (1 - q) * d) + 4 * d / 3) ^ 2 := by
      have hq_prod : 0 ≤ 2 * q * (1 - q) * d :=
        mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hq0) (sub_nonneg.mpr hq1)) hd0
      have h1 : δ ^ 2 - 8 * d / 3 * δ ≤ 2 * q * (1 - q) * d := by
        have h1' : p * (1 - p) ≤ q * (1 - q) + δ := by linarith
        have hmul : 2 * (p * (1 - p)) * d ≤ 2 * (q * (1 - q) + δ) * d := by gcongr
        have hq1_eq : 2 * (p * (1 - p)) * d = δ ^ 2 - (2 * d / 3) * δ := by
          calc
            2 * (p * (1 - p)) * d = 2 * p * (1 - p) * d := by ring
            _ = δ ^ 2 - 2 * (L / (3 * n)) * δ := hδ_quad.symm
            _ = δ ^ 2 - (2 * d / 3) * δ := by dsimp [d]; ring
        have hq2_eq : 2 * (q * (1 - q) + δ) * d = 2 * q * (1 - q) * d + 2 * d * δ := by ring
        linarith [show 8 * d / 3 * δ = (2 * d / 3) * δ + 2 * d * δ by ring]
      rw [add_sq, Real.sq_sqrt hq_prod]
      have h2 : 0 ≤ (8 * d / 3) * Real.sqrt (2 * q * (1 - q) * d) := by positivity
      nlinarith
    have hδ_bound : δ ≤ Real.sqrt (2 * q * (1 - q) * d) + 8 * d / 3 := by
      have hrhs : 0 ≤ Real.sqrt (2 * q * (1 - q) * d) + 4 * d / 3 := by positivity
      have hsq_le := Real.sqrt_le_sqrt hδ_le_q
      rw [Real.sqrt_sq hrhs] at hsq_le
      have hle_abs := (le_abs_self (δ - 4 * d / 3)).trans ((Real.sqrt_sq_eq_abs _).symm ▸ hsq_le)
      linarith
    have h2q : 2 * q * (1 - q) * d = 2 * pHat z * (1 - pHat z) * L / n := by dsimp [q, d]; ring
    have h83 : 8 * d / 3 ≤ 3 * L / n := by
      dsimp [d]
      have hdiv : (8 * L / 3) / n ≤ 3 * L / n :=
        div_le_div_of_nonneg_right (by linarith) hn_pos.le
      linarith [show 8 * (L / n) / 3 = (8 * L / 3) / n by ring]
    have hδ_bound' : δ ≤ Real.sqrt (2 * pHat z * (1 - pHat z) * L / n) + 8 * d / 3 := by
      rwa [← h2q]
    linarith
  have hexp : 2 * Real.exp (-L) = α / 3 := by
    dsimp [L]; rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]; ring
  exact (measureReal_mono hsub).trans ((bernstein_pHat_abs_ge hn M hL0).trans_eq hexp)

end PhatConcentration

end Papers.arxiv_2609_28336
